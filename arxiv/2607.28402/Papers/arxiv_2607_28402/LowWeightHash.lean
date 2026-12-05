module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhong Nie, Wei Zi, "Nearly optimal
   quantum circuits for Boolean oracles", arXiv:2607.28402, https://arxiv.org/abs/2607.28402.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28402.KonigColoring
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Weight Linear Hashing Tradeoff (`arXiv:2607.28402`, §6.2)

This module formalizes Lemma `lem:hash_tradeoff_low_weight` (`main.tex:518-525`):

* `exists_lowWeightHash_circuit` — Nat-level circuit construction for row-weight-`≤ w` linear maps
* `lem_hash_tradeoff_low_weight` (`lem:hash_tradeoff_low_weight`, `main.tex:518-525`) — size
  `O(wt)` and depth `O(wt log₂ w / (w + m) + log₂ t)` with `m` clean ancillas
-/

public section

namespace Papers.arxiv_2607_28402

open Cslib.Quantum Finset

private theorem fin_ne_lw2 {N : ℕ} {a b : Fin N} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

/-- Helper: `∑ i, f i / D ≤ (∑ i, f i) / D` for `D > 0`. -/
private theorem sum_div_le_div_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) {D : ℕ} (hD : 0 < D) :
    (∑ i ∈ s, f i / D) ≤ (∑ i ∈ s, f i) / D := by
  classical
  have hmul : (∑ i ∈ s, f i / D) * D ≤ ∑ i ∈ s, f i := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self (f i) D
  exact (Nat.le_div_iff_mul_le hD).mpr hmul

/-- Helper: filtering an edge list `P` to edges whose target satisfies `pred` preserves the target
XOR parity on all targets satisfying `pred` and yields `false` elsewhere. -/
private theorem finXor_filter_target {N : ℕ} (P : List (Fin N × Fin N))
    (pred : Fin N → Prop) [DecidablePred pred]
    (idx : List (Fin P.length)) (Pf : List (Fin N × Fin N))
    (hidx : idx = (List.finRange P.length).filter fun k => decide (pred (P.get k).2))
    (hPf : Pf = idx.map P.get)
    (val : Fin N → Bool) (q : Fin N) :
    (finXor fun i : Fin Pf.length => if (Pf.get i).2 = q then val (Pf.get i).1 else false) =
      if pred q then
        finXor fun k : Fin P.length => if (P.get k).2 = q then val (P.get k).1 else false
      else false := by
  subst hidx; subst hPf
  have hlen : (((List.finRange P.length).filter fun k =>
      decide (pred (P.get k).2)).map P.get).length =
      ((List.finRange P.length).filter fun k => decide (pred (P.get k).2)).length :=
    List.length_map _
  let idx0 := (List.finRange P.length).filter fun k => decide (pred (P.get k).2)
  let Pf0 := idx0.map P.get
  have hget : ∀ i : Fin Pf0.length,
      Pf0.get i = P.get (idx0.get ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen⟩) := fun i => by
    simp only [Pf0, List.get_eq_getElem, List.getElem_map]
  apply boolZ2_injective
  by_cases hq : pred q
  · rw [ite_eq_left hq, boolZ2_finXor, boolZ2_finXor]
    have hfilt : (∑ k : Fin P.length,
          boolZ2 (if (P.get k).2 = q then val (P.get k).1 else false)) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin P.length => pred (P.get k).2),
          boolZ2 (if (P.get k).2 = q then val (P.get k).1 else false) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h2 : pred (P.get k).2
      · rw [ite_eq_left h2]
      · rw [ite_eq_right h2, ite_eq_right (fun (he : (P.get k).2 = q) => h2 (he ▸ hq)),
          boolZ2_false_eq]
    rw [hfilt]
    have hnd : idx0.Nodup := (List.nodup_finRange _).filter _
    refine Finset.sum_bij (fun i _ => idx0.get ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen⟩) ?_ ?_ ?_ ?_
    · intro i _
      have hm := List.get_mem idx0 ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, of_decide_eq_true (List.mem_filter.mp hm).2⟩
    · intro i1 _ i2 _ heq
      have h1 := (List.nodup_iff_injective_get.mp hnd) heq
      exact Fin.ext (congrArg (Fin.val (n := idx0.length)) h1)
    · intro k hk
      have hmem : k ∈ idx0 := List.mem_filter.mpr
        ⟨List.mem_finRange _, decide_eq_true (Finset.mem_filter.mp hk).2⟩
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
      exact ⟨⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen.symm⟩, Finset.mem_univ _, by simpa using hj⟩
    · intro i _; exact congrArg (fun p => boolZ2 (if p.2 = q then val p.1 else false)) (hget i)
  · rw [ite_eq_right hq, boolZ2_finXor, boolZ2_false_eq]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hm := List.get_mem idx0 ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen⟩
    have hpred : pred (P.get (idx0.get ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen⟩)).2 :=
      of_decide_eq_true (List.mem_filter.mp hm).2
    have hne : (Pf0.get i).2 ≠ q := fun he => hq (by rw [← he, hget i]; exact hpred)
    rw [ite_eq_right hne, boolZ2_false_eq]

/-- Helper: pointwise correctness of the middle 3 stages of `exists_lowWeightHash_circuit`
(`C_edges`, `C_R`, `C_edges_acc`) on wire `q`. Factored out to keep tactic contexts small. -/
private theorem lowWeightHash_eval_pointwise {l t m m₁ m₂ : ℕ} (hm : m = m₁ + m₂)
    (offL extraL : Fin l → ℕ) (hoffL : ∀ i, offL i + extraL i ≤ m₁)
    (offR extraR : Fin t → ℕ) (hoffR : ∀ j, offR j + extraR j ≤ m₂)
    (x : Fin l → Bool) (y hVal yOut : Fin t → Bool) (hyOut : yOut = fun j => xor (y j) (hVal j))
    (edgePar : Fin (l + t + m) → Bool)
    (fanL : (Fin t → Bool) → Fin (l + t + m) → Bool)
    (hfanL : ∀ y' r, fanL y' r =
      if h : ∃ i : Fin l, l + t + offL i ≤ r.val ∧ r.val < l + t + offL i + extraL i then
        x (Classical.choose h)
      else padZero (l + t) m (Fin.append x y') r)
    (w2 : Fin (l + t + m) → Bool)
    (hCombine : ∀ j : Fin t,
      xor (edgePar ⟨l + j.val, by have := j.isLt; omega⟩)
        (finXor fun p : Fin (extraR j) =>
          edgePar ⟨l + t + m₁ + offR j + p.val, by have := hoffR j; have := p.isLt; omega⟩) =
        hVal j)
    (hEdgeZero : ∀ q : Fin (l + t + m), ¬ (l + t + m₁ ≤ q.val) →
      ¬ (l ≤ q.val ∧ q.val < l + t) → edgePar q = false)
    (q : Fin (l + t + m))
    (hw2 : w2 q =
      if h : l ≤ q.val ∧ q.val < l + t then
        xor (xor (fanL y q) (edgePar q))
          (finXor fun p : Fin (extraR ⟨q.val - l, by omega⟩) =>
            xor (fanL y ⟨l + t + m₁ + offR ⟨q.val - l, by omega⟩ + p.val, by
              have := hoffR ⟨q.val - l, by omega⟩; have := p.isLt; omega⟩)
              (edgePar ⟨l + t + m₁ + offR ⟨q.val - l, by omega⟩ + p.val, by
                have := hoffR ⟨q.val - l, by omega⟩; have := p.isLt; omega⟩))
      else xor (fanL y q) (edgePar q)) :
    xor (w2 q) (if l + t + m₁ ≤ q.val then edgePar q else false) = fanL yOut q := by
  subst hyOut; rw [hw2]
  by_cases hq_acc : l + t + m₁ ≤ q.val
  · rw [ite_eq_left hq_acc, dite_eq_right (by omega), Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    rw [hfanL, hfanL]
    have hno : ¬ ∃ i : Fin l, l + t + offL i ≤ q.val ∧ q.val < l + t + offL i + extraL i := by
      rintro ⟨i, _, hlt⟩; have := hoffL i; omega
    rw [dite_eq_right hno, dite_eq_right hno]
    have hqeq : q = ⟨l + t + (q.val - (l + t)), by have := q.isLt; omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hqeq, padZero_append_anc x y ⟨q.val - (l + t), by have := q.isLt; omega⟩,
      padZero_append_anc x _ ⟨q.val - (l + t), by have := q.isLt; omega⟩]
  · rw [ite_eq_right hq_acc, Bool.xor_false]
    by_cases hmid : l ≤ q.val ∧ q.val < l + t
    · rw [dite_eq_left hmid]
      let j : Fin t := ⟨q.val - l, by omega⟩
      have hqeq : q = ⟨l + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      have hfanL_out : fanL y q = y j := by
        rw [hfanL, dite_eq_right (by rintro ⟨i, h1, _⟩; omega), hqeq, padZero_append_out x y j]
      have hfanL_out' : fanL (fun j => xor (y j) (hVal j)) q = xor (y j) (hVal j) := by
        rw [hfanL, dite_eq_right (by rintro ⟨i, h1, _⟩; omega), hqeq, padZero_append_out x _ j]
      have hfanL_acc : ∀ p : Fin (extraR j),
          fanL y ⟨l + t + m₁ + offR j + p.val, by have := hoffR j; have := p.isLt; omega⟩ =
            false := by
        intro p
        rw [hfanL, dite_eq_right (by
          rintro ⟨i, _, hlt⟩; dsimp only at hlt; have := hoffL i; omega)]
        have h1 := padZero_append_anc x y (m := m)
          ⟨m₁ + offR j + p.val, by have := hoffR j; have := p.isLt; omega⟩
        have heq : (⟨l + t + (m₁ + offR j + p.val), by have := hoffR j; have := p.isLt; omega⟩ :
            Fin (l + t + m)) =
            ⟨l + t + m₁ + offR j + p.val, by have := hoffR j; have := p.isLt; omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq] at h1; exact h1
      rw [hfanL_out, hfanL_out']
      have hacc_simp : (finXor fun p : Fin (extraR j) =>
          xor (fanL y ⟨l + t + m₁ + offR j + p.val, by have := hoffR j; have := p.isLt; omega⟩)
            (edgePar ⟨l + t + m₁ + offR j + p.val, by
              have := hoffR j; have := p.isLt; omega⟩)) =
          finXor fun p : Fin (extraR j) =>
            edgePar ⟨l + t + m₁ + offR j + p.val, by
              have := hoffR j; have := p.isLt; omega⟩ := by
        congr 1; funext p; rw [hfanL_acc p, Bool.false_xor]
      change xor (xor (y j) (edgePar q))
        (finXor fun p : Fin (extraR j) =>
          xor (fanL y ⟨l + t + m₁ + offR j + p.val, by have := hoffR j; have := p.isLt; omega⟩)
            (edgePar ⟨l + t + m₁ + offR j + p.val, by
              have := hoffR j; have := p.isLt; omega⟩)) = xor (y j) (hVal j)
      rw [hacc_simp, congrArg edgePar hqeq, Bool.xor_assoc, hCombine j]
    · rw [dite_eq_right hmid, hEdgeZero q hq_acc hmid, Bool.xor_false, hfanL, hfanL]
      by_cases hex : ∃ i : Fin l, l + t + offL i ≤ q.val ∧ q.val < l + t + offL i + extraL i
      · rw [dite_eq_left hex, dite_eq_left hex]
      · rw [dite_eq_right hex, dite_eq_right hex]
        by_cases hlt : q.val < l
        · rw [padZero_append_in x y ⟨q.val, hlt⟩, padZero_append_in x _ ⟨q.val, hlt⟩]
        · have hqeq : q = ⟨l + t + (q.val - (l + t)), by have := q.isLt; omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hqeq, padZero_append_anc x y ⟨q.val - (l + t), by have := q.isLt; omega⟩,
            padZero_append_anc x _ ⟨q.val - (l + t), by have := q.isLt; omega⟩]

/-- Factored stage-1 left fan-out circuit `C_L` for `exists_lowWeightHash_circuit`. -/
private theorem lowWeightHash_fanL_circuit {l t m m₁ E : ℕ} (hm1 : m₁ ≤ m)
    (offL extraL : Fin l → ℕ) (hoffL_bound : ∀ i, offL i + extraL i ≤ m₁)
    (hoffL_mono : ∀ {i1 i2 : Fin l}, i1 < i2 → offL i1 + extraL i1 ≤ offL i2)
    (htotL_le_E : ∑ i : Fin l, extraL i ≤ E) (hex_le : ∀ i, extraL i ≤ t) :
    ∃ C_L : Circuit (l + t + m),
      Circuit.IsOver nctGateSet C_L ∧
      (∀ (x : Fin l → Bool) (y : Fin t → Bool),
        Circuit.eval C_L (ket (padZero (l + t) m (Fin.append x y))) =
          ket (fun q =>
            if h : ∃ i : Fin l, l + t + offL i ≤ q.val ∧ q.val < l + t + offL i + extraL i then
              x (Classical.choose h)
            else padZero (l + t) m (Fin.append x y) q)) ∧
      C_L.length ≤ 2 * E ∧
      circuitDepth C_L ≤ 2 * Nat.clog 2 t + 1 := by
  let N := l + t + m
  let eFanL : ∀ i : Fin l, Fin (1 + extraL i) ↪ Fin N := fun i =>
    finEmb (fun p =>
      if hp : p.val = 0 then ⟨i.val, by have := i.isLt; omega⟩
      else ⟨l + t + offL i + (p.val - 1), by have := p.isLt; have := hoffL_bound i; omega⟩) (by
      intro a b hab
      by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
        simp only [ha, hb, ↓reduceDIte] at hab
      · exact Fin.ext (by omega)
      · have hv := congrArg Fin.val hab; dsimp at hv; have := i.isLt; omega
      · have hv := congrArg Fin.val hab; dsimp at hv; have := i.isLt; omega
      · have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega))
  let fanLBit : Fin l → Circuit N := fun i => Circuit.mapWires (eFanL i) (fanoutCircuit (extraL i))
  let C_L : Circuit N := (List.finRange l).flatMap fanLBit
  have hOverL : Circuit.IsOver nctGateSet C_L :=
    isOver_flatMap _ _ fun i _ => isOver_mapWires _ (isOver_fanoutCircuit _)
  refine ⟨C_L, hOverL, ?_, ?_, ?_⟩
  · have hFanL_bit : ∀ i : Fin l, ComputesClassical (fanLBit i)
        (fun w q =>
          if l + t + offL i ≤ q.val ∧ q.val < l + t + offL i + extraL i then
            xor (w q) (w ⟨i.val, by have := i.isLt; omega⟩)
          else w q) := fun i => by
      rw [computesClassical_iff]; intro w
      rw [(computesClassical_mapWires (eFanL i)
        (computesClassical_fanoutCircuit (extraL i))).eval w]
      congr 1; funext q
      by_cases hq : l + t + offL i ≤ q.val ∧ q.val < l + t + offL i + extraL i
      · have hqe : q = eFanL i ⟨q.val - (l + t + offL i) + 1, by omega⟩ := by
          ext; dsimp only [eFanL]; rw [finEmb_apply]; dsimp; omega
        have he0 : eFanL i ⟨0, by omega⟩ = ⟨i.val, by have := i.isLt; omega⟩ := by
          ext; dsimp only [eFanL]; rw [finEmb_apply]; rfl
        rw [ite_eq_left hq]
        conv_lhs => rw [hqe]; rw [glue_apply_emb]
        rw [ite_eq_right (show ¬ (⟨q.val - (l + t + offL i) + 1, by omega⟩ :
          Fin (1 + extraL i)).val = 0 by dsimp; omega)]
        simp only [Function.comp_apply, he0]; rw [← hqe]
      · rw [ite_eq_right hq]
        by_cases hmem : ∃ p, eFanL i p = q
        · rcases hmem with ⟨p, rfl⟩
          rw [glue_apply_emb]
          by_cases hp0 : p.val = 0
          · simp [hp0]
          · exfalso; apply hq
            have hv : (eFanL i p).val = l + t + offL i + (p.val - 1) := by
              dsimp only [eFanL]; rw [finEmb_apply]; rw [dite_eq_right hp0]
            have := p.isLt; omega
        · push Not at hmem; exact glue_of_not (eFanL i) _ w hmem
    have hFanL_list : ∀ (ls : List (Fin l)), ls.Nodup →
        ComputesClassical (ls.flatMap fanLBit)
          (fun w q =>
            if h : ∃ i ∈ ls, l + t + offL i ≤ q.val ∧ q.val < l + t + offL i + extraL i then
              xor (w q) (w ⟨(Classical.choose h).val, by omega⟩)
            else w q) := by
      intro ls hls
      induction ls with
      | nil =>
        rw [computesClassical_iff]; intro w
        have : (fun q : Fin N =>
            if h : ∃ i ∈ ([] : List (Fin l)),
              l + t + offL i ≤ q.val ∧ q.val < l + t + offL i + extraL i then
              xor (w q) (w ⟨(Classical.choose h).val, by omega⟩)
            else w q) = w := by funext q; simp
        rw [this]; exact computesClassical_nil.eval w
      | cons a ls ih =>
        obtain ⟨ha, hls'⟩ := List.nodup_cons.mp hls
        have hcomp := computesClassical_append (hFanL_bit a) (ih hls')
        rw [computesClassical_iff]; intro w
        rw [List.flatMap_cons, hcomp.eval w]; congr 1; funext q
        simp only [Function.comp_apply]
        have huniq : ∀ {i1 i2 : Fin l},
            l + t + offL i1 ≤ q.val → q.val < l + t + offL i1 + extraL i1 →
            l + t + offL i2 ≤ q.val → q.val < l + t + offL i2 + extraL i2 → i1 = i2 := by
          intro i1 i2 h1l h1r h2l h2r
          rcases lt_trichotomy i1 i2 with hlt | heq | hgt
          · have := hoffL_mono hlt; omega
          · exact heq
          · have := hoffL_mono hgt; omega
        by_cases hqa : l + t + offL a ≤ q.val ∧ q.val < l + t + offL a + extraL a
        · have hnotls : ¬ ∃ i ∈ ls, l + t + offL i ≤ q.val ∧
            q.val < l + t + offL i + extraL i := by
            rintro ⟨i, hi, h1, h2⟩; exact ha ((huniq hqa.1 hqa.2 h1 h2) ▸ hi)
          have hex : ∃ i ∈ a :: ls, l + t + offL i ≤ q.val ∧ q.val < l + t + offL i + extraL i :=
            ⟨a, List.mem_cons_self, hqa⟩
          rw [dite_eq_right hnotls, ite_eq_left hqa, dite_eq_left hex]
          have hch : Classical.choose hex = a :=
            huniq (Classical.choose_spec hex).2.1 (Classical.choose_spec hex).2.2 hqa.1 hqa.2
          have hfin : (⟨(Classical.choose hex).val, by omega⟩ : Fin N) =
              ⟨a.val, by omega⟩ := Fin.ext (by dsimp; exact congrArg Fin.val hch)
          rw [hfin]
        · by_cases hqls : ∃ i ∈ ls, l + t + offL i ≤ q.val ∧ q.val < l + t + offL i + extraL i
          · have hex : ∃ i ∈ a :: ls, l + t + offL i ≤ q.val ∧
              q.val < l + t + offL i + extraL i := by
              rcases hqls with ⟨i, hi, h1, h2⟩; exact ⟨i, List.mem_cons_of_mem _ hi, h1, h2⟩
            rw [dite_eq_left hqls, ite_eq_right hqa, dite_eq_left hex]
            have hch : Classical.choose hex = Classical.choose hqls :=
              huniq (Classical.choose_spec hex).2.1 (Classical.choose_spec hex).2.2
                (Classical.choose_spec hqls).2.1 (Classical.choose_spec hqls).2.2
            have hfin : (⟨(Classical.choose hex).val, by omega⟩ : Fin N) =
                ⟨(Classical.choose hqls).val, by omega⟩ :=
              Fin.ext (by dsimp; exact congrArg Fin.val hch)
            rw [hfin]
            have hch_lt : (⟨(Classical.choose hqls).val, by omega⟩ : Fin N).val < l + t +
                offL a := by have := (Classical.choose hqls).isLt; dsimp; omega
            rw [ite_eq_right (by omega)]
          · have hnot : ¬ ∃ i ∈ a :: ls, l + t + offL i ≤ q.val ∧
              q.val < l + t + offL i + extraL i := by
              rintro ⟨i, hi, h1, h2⟩
              rcases List.mem_cons.mp hi with rfl | hils
              · exact hqa ⟨h1, h2⟩
              · exact hqls ⟨i, hils, h1, h2⟩
            rw [dite_eq_right hqls, ite_eq_right hqa, dite_eq_right hnot]
    intro x y
    rw [(hFanL_list (List.finRange l) (List.nodup_finRange l)).eval _]
    congr 1; funext q
    have hiff : (∃ i ∈ List.finRange l,
        l + t + offL i ≤ q.val ∧ q.val < l + t + offL i + extraL i) ↔
        (∃ i : Fin l, l + t + offL i ≤ q.val ∧ q.val < l + t + offL i + extraL i) := by
      simp [List.mem_finRange]
    by_cases hex : ∃ i : Fin l, l + t + offL i ≤ q.val ∧ q.val < l + t + offL i + extraL i
    · have hex' := hiff.mpr hex
      rw [dite_eq_left hex', dite_eq_left hex]
      have hqge : l + t ≤ q.val := by rcases hex with ⟨i, h1, _⟩; omega
      have hanc : padZero (l + t) m (Fin.append x y) q = false := by
        have h1 := padZero_append_anc x y (m := m) ⟨q.val - (l + t), by have := q.isLt; omega⟩
        have heq : (⟨l + t + (q.val - (l + t)), by have := q.isLt; omega⟩ : Fin N) = q :=
          Fin.ext (by dsimp; omega)
        rw [heq] at h1; exact h1
      rw [hanc, Bool.false_xor, padZero_append_in x y]
      congr 1
      have h1 := Classical.choose_spec hex'
      have h2 := Classical.choose_spec hex
      rcases lt_trichotomy (Classical.choose hex') (Classical.choose hex) with hlt | heq | hgt
      · have := hoffL_mono hlt; omega
      · exact heq
      · have := hoffL_mono hgt; omega
    · rw [dite_eq_right (fun h => hex (hiff.mp h)), dite_eq_right hex]
  · have h1 : C_L.length = ∑ i : Fin l, (fanLBit i).length := by
      dsimp only [C_L]; rw [List.length_flatMap, ← Fin.sum_univ_def]
    rw [h1]
    calc ∑ i : Fin l, (fanLBit i).length
        ≤ ∑ i : Fin l, (2 * extraL i) := Finset.sum_le_sum fun i _ => by
          simpa [fanLBit, Circuit.mapWires] using (fanoutCircuit_resources (extraL i)).1
      _ = 2 * ∑ i : Fin l, extraL i := by rw [← Finset.mul_sum]
      _ ≤ 2 * E := Nat.mul_le_mul_left 2 htotL_le_E
  · refine circuitDepth_flatMap_le_of_pairwise_disjoint _ _ ?_ ?_
    · intro i _
      rw [circuitDepth_mapWires]
      have h1 := (fanoutCircuit_resources (extraL i)).2
      have h2 : Nat.clog 2 (extraL i) ≤ Nat.clog 2 t := Nat.clog_mono_right 2 (hex_le i)
      omega
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange l)
      intro i1 i2 _ _ hne
      rw [circuitsDisjoint_iff, Finset.disjoint_left]
      intro q hq1 hq2
      rcases Finset.mem_map.mp (circuitWires_mapWires_subset _ _ hq1) with ⟨a, _, ha⟩
      rcases Finset.mem_map.mp (circuitWires_mapWires_subset _ _ hq2) with ⟨b, _, hb⟩
      have hv := congrArg Fin.val (ha.trans hb.symm)
      dsimp only [eFanL] at hv; rw [finEmb_apply, finEmb_apply] at hv
      have ha_lt := a.isLt; have hb_lt := b.isLt; have hi1 := i1.isLt; have hi2 := i2.isLt
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0 <;>
        simp only [ha0, hb0, ↓reduceDIte] at hv
      · exact hne (Fin.ext hv)
      · omega
      · omega
      · rcases lt_trichotomy i1 i2 with hlt | heq | hgt
        · have := hoffL_mono hlt; omega
        · exact hne heq
        · have := hoffL_mono hgt; omega

/-- Factored stage-3 right fan-in circuit `C_R` for `exists_lowWeightHash_circuit`. -/
private theorem lowWeightHash_fanR_circuit {l t m m₁ m₂ w E : ℕ} (hm : m = m₁ + m₂)
    (offR extraR : Fin t → ℕ) (hoffR_bound : ∀ j, offR j + extraR j ≤ m₂)
    (hoffR_mono : ∀ {j1 j2 : Fin t}, j1 < j2 → offR j1 + extraR j1 ≤ offR j2)
    (htotR_le_E : ∑ j : Fin t, extraR j ≤ E) (hex_le : ∀ j, extraR j ≤ w) :
    ∃ C_R : Circuit (l + t + m),
      Circuit.IsOver nctGateSet C_R ∧
      ComputesClassical C_R (fun wv q =>
        if h : l ≤ q.val ∧ q.val < l + t then
          xor (wv q) (finXor fun p : Fin (extraR ⟨q.val - l, by omega⟩) =>
            wv ⟨l + t + m₁ + offR ⟨q.val - l, by omega⟩ + p.val, by
              have := hoffR_bound ⟨q.val - l, by omega⟩; have := p.isLt; omega⟩)
        else wv q) ∧
      C_R.length ≤ 2 * E ∧
      circuitDepth C_R ≤ 2 * Nat.clog 2 w + 1 := by
  let N := l + t + m
  let eFanR : ∀ j : Fin t, Fin (extraR j + 1) ↪ Fin N := fun j =>
    finEmb (fun p =>
      if hp : p.val < extraR j then
        ⟨l + t + m₁ + offR j + p.val, by have := hoffR_bound j; omega⟩
      else ⟨l + j.val, by have := j.isLt; omega⟩) (by
      intro a b hab
      by_cases ha : a.val < extraR j <;> by_cases hb : b.val < extraR j <;>
        simp only [ha, hb, ↓reduceDIte] at hab
      · have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)
      · have hv := congrArg Fin.val hab; dsimp at hv; have := j.isLt; omega
      · have hv := congrArg Fin.val hab; dsimp at hv; have := j.isLt; omega
      · exact Fin.ext (by have := a.isLt; have := b.isLt; omega))
  let fanRBit : Fin t → Circuit N := fun j => Circuit.mapWires (eFanR j) (faninCircuit (extraR j))
  let C_R : Circuit N := (List.finRange t).flatMap fanRBit
  have hOverR : Circuit.IsOver nctGateSet C_R :=
    isOver_flatMap _ _ fun j _ => isOver_mapWires _ (isOver_faninCircuit _)
  refine ⟨C_R, hOverR, ?_, ?_, ?_⟩
  · have hFanR_bit : ∀ j : Fin t, ComputesClassical (fanRBit j)
        (fun wv => Function.update wv ⟨l + j.val, by have := j.isLt; omega⟩
          (xor (wv ⟨l + j.val, by have := j.isLt; omega⟩)
            (finXor fun p : Fin (extraR j) =>
              wv ⟨l + t + m₁ + offR j + p.val, by
                have := hoffR_bound j; have := p.isLt; dsimp only [N]; omega⟩))) := by
      intro j
      rw [computesClassical_iff]; intro wv
      rw [(computesClassical_mapWires (eFanR j)
        (computesClassical_faninCircuit (extraR j))).eval wv]
      congr 1; funext q
      have helast : eFanR j ⟨extraR j, by omega⟩ = ⟨l + j.val, by have := j.isLt; omega⟩ := by
        ext; dsimp only [eFanR]; rw [finEmb_apply]
        dsimp; rw [dite_eq_right (show ¬ extraR j < extraR j by omega)]
      by_cases hq : q = ⟨l + j.val, by have := j.isLt; omega⟩
      · subst hq
        rw [← helast, glue_apply_emb, Function.update_self, Function.update_self]
        simp only [Function.comp_apply, helast]
        congr 1; congr 1; funext p; congr 1
        ext; dsimp only [eFanR]; rw [finEmb_apply]; dsimp; rw [dite_eq_left p.isLt]
      · rw [Function.update_of_ne hq]
        by_cases hmem : ∃ p, eFanR j p = q
        · rcases hmem with ⟨p, rfl⟩
          have hne : p ≠ ⟨extraR j, by omega⟩ := fun h => hq (by rw [h, helast])
          rw [glue_apply_emb, Function.update_of_ne hne]; rfl
        · push Not at hmem; exact glue_of_not (eFanR j) _ wv hmem
    let fFanR : List (Fin t) → (Fin N → Bool) → Fin N → Bool := fun js wv q =>
      if h : l ≤ q.val ∧ q.val < l + t then
        if (⟨q.val - l, by omega⟩ : Fin t) ∈ js then
          xor (wv q) (finXor fun p : Fin (extraR ⟨q.val - l, by omega⟩) =>
            wv ⟨l + t + m₁ + offR ⟨q.val - l, by omega⟩ + p.val, by
              have := hoffR_bound ⟨q.val - l, by omega⟩; have := p.isLt; omega⟩)
        else wv q
      else wv q
    have hFanR_list : ∀ (js : List (Fin t)), js.Nodup →
        ComputesClassical (js.flatMap fanRBit) (fFanR js) := by
      intro js hjs
      induction js with
      | nil =>
        rw [computesClassical_iff]; intro wv
        have : fFanR [] wv = wv := by
          funext q; dsimp only [fFanR]; by_cases h : l ≤ q.val ∧ q.val < l + t <;> simp [h]
        rw [this]; exact computesClassical_nil.eval wv
      | cons a js ih =>
        obtain ⟨ha, hjs'⟩ := List.nodup_cons.mp hjs
        have hcomp := computesClassical_append (hFanR_bit a) (ih hjs')
        rw [computesClassical_iff]; intro wv
        rw [List.flatMap_cons, hcomp.eval wv]; congr 1; funext q
        simp only [Function.comp_apply, fFanR]
        by_cases hmid : l ≤ q.val ∧ q.val < l + t
        · rw [dite_eq_left hmid, dite_eq_left hmid]
          let j : Fin t := ⟨q.val - l, by omega⟩
          by_cases hja : j = a
          · have hqeq : q = ⟨l + a.val, by have := a.isLt; omega⟩ := by
              ext; dsimp; have := congrArg Fin.val hja; dsimp [j] at this; omega
            have hnotjs : ¬ j ∈ js := by rw [hja]; exact ha
            have hmemc : j ∈ a :: js := List.mem_cons.mpr (Or.inl hja)
            rw [ite_eq_right hnotjs, ite_eq_left hmemc]
            have hupd : ∀ (x y : Fin N) (v : Bool), x = y → Function.update wv y v x = v :=
              fun _ _ _ h => h ▸ Function.update_self _ _ _
            have hfinXor_eq : ∀ {j₁ j₂ : Fin t} (_ : j₁ = j₂),
                (finXor fun p : Fin (extraR j₁) => wv ⟨l + t + m₁ + offR j₁ + p.val, by
                  have := hoffR_bound j₁; have := p.isLt; omega⟩) =
                (finXor fun p : Fin (extraR j₂) => wv ⟨l + t + m₁ + offR j₂ + p.val, by
                  have := hoffR_bound j₂; have := p.isLt; omega⟩) := by
              rintro j₁ _ rfl; rfl
            rw [hupd q _ _ hqeq, congrArg wv hqeq, hfinXor_eq hja.symm]
          · have hqne : q ≠ ⟨l + a.val, by have := a.isLt; omega⟩ :=
              fun h => hja (Fin.ext (by have := congrArg Fin.val h; dsimp [j] at *; omega))
            have hmem_iff : j ∈ a :: js ↔ j ∈ js := by
              simp only [List.mem_cons, or_iff_right_iff_imp]; intro h; exact absurd h hja
            by_cases hmj : j ∈ js
            · rw [ite_eq_left hmj, ite_eq_left (hmem_iff.mpr hmj), Function.update_of_ne hqne]
              congr 1; congr 1; funext p
              exact Function.update_of_ne (fin_ne_lw2 (by have := a.isLt; dsimp; omega)) _ _
            · rw [ite_eq_right hmj, ite_eq_right (fun h => hmj (hmem_iff.mp h)),
                Function.update_of_ne hqne]
        · rw [dite_eq_right hmid, dite_eq_right hmid]
          exact Function.update_of_ne (fin_ne_lw2 (by have := a.isLt; dsimp; omega)) _ _
    rw [computesClassical_iff]; intro wv
    rw [(hFanR_list (List.finRange t) (List.nodup_finRange t)).eval wv]
    congr 1; funext q; dsimp only [fFanR]
    by_cases hmid : l ≤ q.val ∧ q.val < l + t
    · rw [dite_eq_left hmid, dite_eq_left hmid, ite_eq_left (List.mem_finRange _)]
    · rw [dite_eq_right hmid, dite_eq_right hmid]
  · have h1 : C_R.length = ∑ j : Fin t, (fanRBit j).length := by
      dsimp only [C_R]; rw [List.length_flatMap, ← Fin.sum_univ_def]
    rw [h1]
    calc ∑ j : Fin t, (fanRBit j).length
        ≤ ∑ j : Fin t, (2 * extraR j) := Finset.sum_le_sum fun j _ => by
          simpa [fanRBit, Circuit.mapWires] using (faninCircuit_resources (extraR j)).1
      _ = 2 * ∑ j : Fin t, extraR j := by rw [← Finset.mul_sum]
      _ ≤ 2 * E := Nat.mul_le_mul_left 2 htotR_le_E
  · refine circuitDepth_flatMap_le_of_pairwise_disjoint _ _ ?_ ?_
    · intro j _
      rw [circuitDepth_mapWires]
      have h1 := (faninCircuit_resources (extraR j)).2
      have h2 : Nat.clog 2 (extraR j) ≤ Nat.clog 2 w := Nat.clog_mono_right 2 (hex_le j)
      omega
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange t)
      intro j1 j2 _ _ hne
      rw [circuitsDisjoint_iff, Finset.disjoint_left]
      intro q hq1 hq2
      rcases Finset.mem_map.mp (circuitWires_mapWires_subset _ _ hq1) with ⟨a, _, ha⟩
      rcases Finset.mem_map.mp (circuitWires_mapWires_subset _ _ hq2) with ⟨b, _, hb⟩
      have hv := congrArg Fin.val (ha.trans hb.symm)
      dsimp only [eFanR] at hv; rw [finEmb_apply, finEmb_apply] at hv
      have ha_lt := a.isLt; have hb_lt := b.isLt; have hj1 := j1.isLt; have hj2 := j2.isLt
      by_cases ha0 : a.val < extraR j1 <;> by_cases hb0 : b.val < extraR j2 <;>
        simp only [ha0, hb0, ↓reduceDIte] at hv
      · rcases lt_trichotomy j1 j2 with hlt | heq | hgt
        · have := hoffR_mono hlt; omega
        · exact hne heq
        · have := hoffR_mono hgt; omega
      · omega
      · omega
      · exact hne (Fin.ext (by omega))

private theorem list_countP_eq_card_filter {α : Type*} (L : List α) (p : α → Bool) :
    L.countP p = (Finset.univ.filter fun k : Fin L.length => p (L.get k) = true).card := by
  rw [List.countP_eq_length_filter]
  have hmap : L = (List.finRange L.length).map L.get := by rw [List.map_get_finRange]
  conv_lhs => rw [hmap, List.filter_map]
  rw [List.length_map]
  have hnd : ((List.finRange L.length).filter (p ∘ L.get)).Nodup := (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext k; simp

private theorem sum_card_fiber_eq {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (g : Fin N → α) : ∑ a : α, (Finset.univ.filter fun k : Fin N => g k = a).card = N := by
  rw [← Finset.card_biUnion]
  · have hunion : (Finset.univ : Finset α).biUnion
        (fun a => Finset.univ.filter fun k : Fin N => g k = a) = Finset.univ := by ext k; simp
    rw [hunion]; simp
  · intro a1 _ a2 _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro k h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

private theorem prefixSum_bound {n : ℕ} (f : Fin n → ℕ) {B : ℕ} (htot : ∑ i : Fin n, f i ≤ B)
    (i : Fin n) : (∑ i' ∈ Finset.univ.filter (fun x : Fin n => x < i), f i') + f i ≤ B := by
  have hdisj : Disjoint (Finset.univ.filter fun x : Fin n => x < i) {i} := by
    rw [Finset.disjoint_singleton_right]; simp
  calc (∑ i' ∈ Finset.univ.filter (fun x : Fin n => x < i), f i') + f i
      = ∑ i' ∈ (Finset.univ.filter fun x : Fin n => x < i) ∪ {i}, f i' := by
        rw [Finset.sum_union hdisj, Finset.sum_singleton]
    _ ≤ ∑ i' : Fin n, f i' := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ B := htot

private theorem prefixSum_mono {n : ℕ} (f : Fin n → ℕ) {i1 i2 : Fin n} (hlt : i1 < i2) :
    (∑ i' ∈ Finset.univ.filter (fun x : Fin n => x < i1), f i') + f i1 ≤
      ∑ i' ∈ Finset.univ.filter (fun x : Fin n => x < i2), f i' := by
  have hdisj : Disjoint (Finset.univ.filter fun x : Fin n => x < i1) {i1} := by
    rw [Finset.disjoint_singleton_right]; simp
  have hsub : (Finset.univ.filter fun x : Fin n => x < i1) ∪ {i1} ⊆
      Finset.univ.filter fun x : Fin n => x < i2 := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp h1).2 hlt⟩
    · rw [Finset.mem_singleton.mp h2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
  calc (∑ i' ∈ Finset.univ.filter (fun x : Fin n => x < i1), f i') + f i1
      = ∑ i' ∈ (Finset.univ.filter fun x : Fin n => x < i1) ∪ {i1}, f i' := by
        rw [Finset.sum_union hdisj, Finset.sum_singleton]
    _ ≤ ∑ i' ∈ Finset.univ.filter (fun x : Fin n => x < i2), f i' :=
        Finset.sum_le_sum_of_subset hsub

private theorem fiberRank_lt_card {α : Type*} [DecidableEq α] {N : ℕ} (g : Fin N → α) (k : Fin N) :
    (Finset.univ.filter fun k' : Fin N => k'.val < k.val ∧ g k' = g k).card <
      (Finset.univ.filter fun k' : Fin N => g k' = g k).card := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, by simp⟩
  · intro k' hk'; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk').2.2⟩

private theorem fiberRank_inj {α : Type*} [DecidableEq α] {N : ℕ} (g : Fin N → α)
    {k1 k2 : Fin N} (heq : g k1 = g k2)
    (hr : (Finset.univ.filter fun k' : Fin N => k'.val < k1.val ∧ g k' = g k1).card =
      (Finset.univ.filter fun k' : Fin N => k'.val < k2.val ∧ g k' = g k2).card) : k1 = k2 := by
  have hmono : ∀ {a b : Fin N}, a.val < b.val → g a = g b →
      (Finset.univ.filter fun k' : Fin N => k'.val < a.val ∧ g k' = g a).card <
        (Finset.univ.filter fun k' : Fin N => k'.val < b.val ∧ g k' = g b).card := by
    intro a b hab heab
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, heab⟩, by simp⟩
    · intro k' hk'
      have h1 := (Finset.mem_filter.mp hk').2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans h1.1 hab, h1.2.trans heab⟩
  rcases lt_trichotomy k1.val k2.val with hlt | he | hgt
  · exact absurd hr (ne_of_lt (hmono hlt heq))
  · exact Fin.ext he
  · exact absurd hr.symm (ne_of_lt (hmono hgt heq.symm))

/-- Concrete Nat-level circuit synthesis for any binary linear map `H : Fin t → Fin l → Bool`
whose rows all have Hamming weight `≤ w` (`1 ≤ w ≤ t`), with `m` clean ancillas. -/
theorem exists_lowWeightHash_circuit {l t w m : ℕ} (hw : 1 ≤ w) (hwt : w ≤ t)
    (H : Fin t → Fin l → Bool) (hrow : ∀ j : Fin t, rowWeight (H j) ≤ w) :
    ∃ C : Circuit (l + t + m),
      Circuit.IsOver nctGateSet C ∧
      ImplementsBooleanOracle (linearHash H) C ∧
      C.length ≤ 8 * w * t ∧
      circuitDepth C ≤
        (if m ≤ w then t
         else 4 * Nat.clog 2 t + 2 * Nat.clog 2 w + 3 + 2 * ((w * t) / (m / 2) + 1)) := by
  let N := l + t + m
  have ht : 1 ≤ t := le_trans hw hwt
  -- Build the list of all `(i, j)` edges where `H j i = true`.
  let edges : List (Fin l × Fin t) :=
    ((List.finRange t).flatMap fun j =>
      ((List.finRange l).filter fun i => H j i).map fun i => (i, j))
  have hedges_nodup : edges.Nodup := by
    dsimp only [edges]
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => ((List.nodup_finRange l).filter _).map
        (fun a b hab => by simpa using congrArg Prod.fst hab), ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange t)
    intro j1 j2 _ _ hne
    dsimp only [Function.onFun]; rw [List.disjoint_left]
    intro p hp1 hp2
    rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hp2 with ⟨_, _, h2⟩
    exact hne (congrArg Prod.snd h2).symm
  have hedges_mem : ∀ (i : Fin l) (j : Fin t), (i, j) ∈ edges ↔ H j i = true := by
    intro i j; simp [edges]
  have hedges_len : edges.length ≤ w * t := by
    dsimp only [edges]
    rw [List.length_flatMap, ← Fin.sum_univ_def]
    calc ∑ j : Fin t, (((List.finRange l).filter fun i => H j i).map fun i => (i, j)).length
        = ∑ j : Fin t, rowWeight (H j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [List.length_map]
          have hnd : ((List.finRange l).filter fun i => H j i).Nodup :=
            (List.nodup_finRange l).filter _
          rw [← List.toFinset_card_of_nodup hnd, rowWeight_eq]
          congr 1; ext i; simp
      _ ≤ ∑ _j : Fin t, w := Finset.sum_le_sum fun j _ => hrow j
      _ = t * w := by simp
      _ = w * t := mul_comm t w
  have hedges_degL : ∀ i : Fin l, (edges.countP fun e => decide (e.1 = i)) ≤ t := by
    intro i
    have h1 : (edges.filter fun e => decide (e.1 = i)).Nodup := hedges_nodup.filter _
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup h1]
    have hsub : (edges.filter fun e => decide (e.1 = i)).toFinset ⊆
        Finset.univ.image (fun j : Fin t => (i, j)) := by
      intro p hp
      have hp' := List.mem_filter.mp (List.mem_toFinset.mp hp)
      have h1 : p.1 = i := of_decide_eq_true hp'.2
      exact Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, Prod.ext h1.symm rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hedges_degR : ∀ j : Fin t, (edges.countP fun e => decide (e.2 = j)) ≤ w := by
    intro j
    have h1 : (edges.filter fun e => decide (e.2 = j)).Nodup := hedges_nodup.filter _
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup h1]
    have hsub : (edges.filter fun e => decide (e.2 = j)).toFinset ⊆
        (Finset.univ.filter fun i : Fin l => H j i = true).image (fun i => (i, j)) := by
      intro p hp
      have hp' := List.mem_filter.mp (List.mem_toFinset.mp hp)
      have h2 : p.2 = j := of_decide_eq_true hp'.2
      have hH : H j p.1 = true := (hedges_mem p.1 j).mp (by rw [← h2]; exact hp'.1)
      exact Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩,
        Prod.ext rfl h2.symm⟩
    have hr := hrow j; rw [rowWeight_eq] at hr
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hr)
  -- Parity of edges incident to `j` equals `linearHash H x j`.
  have hedges_parity : ∀ (x : Fin l → Bool) (j : Fin t),
      (finXor fun k : Fin edges.length =>
        if (edges.get k).2 = j then x (edges.get k).1 else false) = linearHash H x j := by
    intro x j
    apply boolZ2_injective
    rw [linearHash_apply, boolZ2_finXor, boolZ2_finXor]
    have hfilt : (∑ k : Fin edges.length,
          boolZ2 (if (edges.get k).2 = j then x (edges.get k).1 else false)) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin edges.length => (edges.get k).2 = j),
          boolZ2 (x (edges.get k).1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp [boolZ2_false_eq]
    rw [hfilt]
    have hbij : (∑ k ∈ Finset.univ.filter (fun k : Fin edges.length => (edges.get k).2 = j),
          boolZ2 (x (edges.get k).1)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin l => H j i = true), boolZ2 (x i) := by
      refine Finset.sum_bij (fun k _ => (edges.get k).1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro k hk
        have h2 : (edges.get k).2 = j := (Finset.mem_filter.mp hk).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hedges_mem _ j).mp ?_⟩
        have hmem := List.get_mem edges k
        rwa [← h2]
      · intro k1 hk1 k2 hk2 hfst
        have h21 : (edges.get k1).2 = j := (Finset.mem_filter.mp hk1).2
        have h22 : (edges.get k2).2 = j := (Finset.mem_filter.mp hk2).2
        have hprod : edges.get k1 = edges.get k2 := Prod.ext hfst (h21.trans h22.symm)
        exact (List.nodup_iff_injective_get.mp hedges_nodup) hprod
      · intro i hi
        have hmem : (i, j) ∈ edges := (hedges_mem i j).mpr (Finset.mem_filter.mp hi).2
        obtain ⟨k, hk⟩ := List.mem_iff_get.mp hmem
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hk]⟩, by rw [hk]⟩
    rw [hbij, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => by cases H j i <;> simp [boolZ2_false_eq]
  by_cases hmw : m ≤ w
  · -- Case 1: `m ≤ w ≤ t`. Apply Kőnig `t`-edge-coloring directly with `0` ancillas used!
    rw [ite_eq_left hmw]
    obtain ⟨col, hcol⟩ := exists_bipartite_edge_coloring (Δ := t) edges hedges_degL
      (fun j => (hedges_degR j).trans hwt)
    let P : List (Fin N × Fin N) :=
      edges.map fun e => (⟨e.1.val, by have := e.1.isLt; omega⟩,
        ⟨l + e.2.val, by have := e.2.isLt; omega⟩)
    have hPlen : P.length = edges.length := List.length_map _
    have hPget : ∀ k : Fin P.length, P.get k =
        (⟨(edges.get ⟨k.val, hPlen ▸ k.isLt⟩).1.val,
            by have := (edges.get ⟨k.val, hPlen ▸ k.isLt⟩).1.isLt; dsimp only [N]; omega⟩,
         ⟨l + (edges.get ⟨k.val, hPlen ▸ k.isLt⟩).2.val,
            by have := (edges.get ⟨k.val, hPlen ▸ k.isLt⟩).2.isLt; dsimp only [N]; omega⟩) :=
      fun k => by simp [P]
    have hst : ∀ p ∈ P, ∀ q ∈ P, p.1 ≠ q.2 := by
      intro p hp q hq heq
      rcases List.mem_map.mp hp with ⟨e1, _, rfl⟩
      rcases List.mem_map.mp hq with ⟨e2, _, rfl⟩
      have hv := congrArg Fin.val heq; dsimp at hv; have := e1.1.isLt; omega
    let colP : Fin P.length → Fin t := fun k => col ⟨k.val, hPlen ▸ k.isLt⟩
    have hcolP : ∀ i j : Fin P.length, i ≠ j →
        ((P.get i).1 = (P.get j).1 ∨ (P.get i).2 = (P.get j).2) → colP i ≠ colP j := by
      intro i j hij hadj
      have hij' : (⟨i.val, hPlen ▸ i.isLt⟩ : Fin edges.length) ≠ ⟨j.val, hPlen ▸ j.isLt⟩ :=
        fin_ne_lw2 (by dsimp; exact fun h => hij (Fin.ext h))
      refine hcol _ _ hij' ?_
      rw [hPget i, hPget j] at hadj
      rcases hadj with h1 | h2
      · left; exact Fin.ext (by have hv := congrArg Fin.val h1; dsimp only at hv; omega)
      · right; exact Fin.ext (by have hv := congrArg Fin.val h2; dsimp only at hv; omega)
    obtain ⟨C, hOver, hLen, hDep, hClass⟩ := exists_colored_cnot_circuit P hst colP hcolP
    refine ⟨C, hOver, ?_, by rw [hLen, hPlen]; nlinarith, hDep⟩
    rw [implementsBooleanOracle_iff]; intro x y
    rw [hClass.eval _]; congr 1; funext q
    by_cases h1 : q.val < l
    · have hzero : (finXor fun i : Fin P.length =>
          if (P.get i).2 = q then padZero (l + t) m (Fin.append x y) (P.get i).1 else false) =
          false := by
        apply boolZ2_injective
        rw [boolZ2_finXor, boolZ2_false_eq]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : (P.get i).2 ≠ q := by
          rw [hPget i]; exact fin_ne_lw2 (by dsimp; omega)
        rw [ite_eq_right hne, boolZ2_false_eq]
      rw [hzero, Bool.xor_false, padZero_append_in x y ⟨q.val, h1⟩,
        padZero_append_in x _ ⟨q.val, h1⟩]
    · by_cases h2 : q.val < l + t
      · let j : Fin t := ⟨q.val - l, by omega⟩
        have hqeq : q = ⟨l + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        have hpar : (finXor fun i : Fin P.length =>
            if (P.get i).2 = q then padZero (l + t) m (Fin.append x y) (P.get i).1 else false) =
            linearHash H x j := by
          rw [← hedges_parity x j]
          apply boolZ2_injective; rw [boolZ2_finXor, boolZ2_finXor]
          refine Finset.sum_bij (fun i _ => (⟨i.val, hPlen ▸ i.isLt⟩ : Fin edges.length))
            (fun _ _ => Finset.mem_univ _)
            (fun i1 _ i2 _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; exact hv))
            (fun k _ => ⟨⟨k.val, hPlen.symm ▸ k.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩) ?_
          intro i _
          rw [hPget i]
          have hqv : q.val = l + j.val := congrArg Fin.val hqeq
          by_cases he : (edges.get ⟨i.val, hPlen ▸ i.isLt⟩).2 = j
          · have hev : (edges.get ⟨i.val, hPlen ▸ i.isLt⟩).2.val = j.val := congrArg Fin.val he
            have he2 : (⟨l + (edges.get ⟨i.val, hPlen ▸ i.isLt⟩).2.val, by omega⟩ : Fin N) = q :=
              Fin.ext (by change l + (edges.get ⟨i.val, hPlen ▸ i.isLt⟩).2.val = q.val; omega)
            rw [ite_eq_left he2, ite_eq_left he, padZero_append_in x y]
          · have he2 : (⟨l + (edges.get ⟨i.val, hPlen ▸ i.isLt⟩).2.val, by omega⟩ : Fin N) ≠ q :=
              fun h => he (Fin.ext (by
                have hv : l + (edges.get ⟨i.val, hPlen ▸ i.isLt⟩).2.val = q.val :=
                  congrArg Fin.val h
                omega))
            rw [ite_eq_right he2, ite_eq_right he]
        rw [hpar, hqeq, padZero_append_out x y j, padZero_append_out x _ j]
      · have hzero : (finXor fun i : Fin P.length =>
            if (P.get i).2 = q then padZero (l + t) m (Fin.append x y) (P.get i).1 else false) =
            false := by
          apply boolZ2_injective; rw [boolZ2_finXor, boolZ2_false_eq]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hne : (P.get i).2 ≠ q := by
            rw [hPget i]
            exact fin_ne_lw2 (by
              have := (edges.get ⟨i.val, hPlen ▸ i.isLt⟩).2.isLt; dsimp; omega)
          rw [ite_eq_right hne, boolZ2_false_eq]
        rw [hzero, Bool.xor_false]
        have hqeq : q = ⟨l + t + (q.val - (l + t)), by have := q.isLt; omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hqeq, padZero_append_anc x y ⟨q.val - (l + t), by have := q.isLt; omega⟩,
          padZero_append_anc x _ ⟨q.val - (l + t), by have := q.isLt; omega⟩]
  · -- Case 2: `w < m` (so `2 ≤ m`, `m₁ = m / 2 ≥ 1`, `m₂ = m - m₁ ≥ 1`).
    rw [ite_eq_right hmw]
    let m₁ := m / 2
    let m₂ := m - m₁
    have hm1_pos : 1 ≤ m₁ := by omega
    have hm2_pos : 1 ≤ m₂ := by omega
    have hm1_le_m2 : m₁ ≤ m₂ := by omega
    let D_L := edges.length / m₁ + 1
    let D_R := edges.length / m₂ + 1
    let Δ := max D_L D_R
    have hDL_pos : 1 ≤ D_L := Nat.succ_le_succ (Nat.zero_le _)
    have hDR_pos : 1 ≤ D_R := Nat.succ_le_succ (Nat.zero_le _)
    have hΔ_pos : 1 ≤ Δ := le_trans hDL_pos (le_max_left _ _)
    have hΔ_le : Δ ≤ (w * t) / m₁ + 1 := by
      have h1 : D_L ≤ (w * t) / m₁ + 1 := Nat.succ_le_succ (Nat.div_le_div_right hedges_len)
      have h2 : D_R ≤ D_L := Nat.succ_le_succ (Nat.div_le_div_left hm1_le_m2 hm1_pos)
      exact max_le h1 (h2.trans h1)
    -- Per-vertex degrees, ranks, extra copies, and prefix offsets on left and right.
    let degL : Fin l → ℕ := fun i => edges.countP fun e => decide (e.1 = i)
    let degR : Fin t → ℕ := fun j => edges.countP fun e => decide (e.2 = j)
    have hdegL_eq : ∀ i : Fin l, degL i =
        (Finset.univ.filter fun k : Fin edges.length => (edges.get k).1 = i).card := fun i => by
      simpa [degL] using list_countP_eq_card_filter edges (fun e => decide (e.1 = i))
    have hsum_degL : ∑ i : Fin l, degL i = edges.length := by
      simp_rw [hdegL_eq]; exact sum_card_fiber_eq (fun k : Fin edges.length => (edges.get k).1)
    have hdegR_eq : ∀ j : Fin t, degR j =
        (Finset.univ.filter fun k : Fin edges.length => (edges.get k).2 = j).card := fun j => by
      simpa [degR] using list_countP_eq_card_filter edges (fun e => decide (e.2 = j))
    have hsum_degR : ∑ j : Fin t, degR j = edges.length := by
      simp_rw [hdegR_eq]; exact sum_card_fiber_eq (fun k : Fin edges.length => (edges.get k).2)
    let extraL : Fin l → ℕ := fun i => (degL i - 1) / D_L
    let extraR : Fin t → ℕ := fun j => (degR j - 1) / D_R
    have htotL_le : ∑ i : Fin l, extraL i ≤ m₁ := by
      have h1 : ∑ i : Fin l, extraL i ≤ ∑ i : Fin l, degL i / D_L :=
        Finset.sum_le_sum fun i _ => Nat.div_le_div_right (Nat.sub_le _ _)
      have h2 := sum_div_le_div_sum Finset.univ degL hDL_pos
      rw [hsum_degL] at h2
      have h3 : edges.length / D_L < m₁ := by
        rw [Nat.div_lt_iff_lt_mul hDL_pos]; dsimp only [D_L]
        have hdm := Nat.div_add_mod edges.length m₁
        have hlt := Nat.mod_lt edges.length hm1_pos; nlinarith
      omega
    have htotL_le_E : ∑ i : Fin l, extraL i ≤ edges.length :=
      (Finset.sum_le_sum fun i _ => (Nat.div_le_self _ _).trans (Nat.sub_le _ _)).trans_eq hsum_degL
    have htotR_le : ∑ j : Fin t, extraR j ≤ m₂ := by
      have h1 : ∑ j : Fin t, extraR j ≤ ∑ j : Fin t, degR j / D_R :=
        Finset.sum_le_sum fun j _ => Nat.div_le_div_right (Nat.sub_le _ _)
      have h2 := sum_div_le_div_sum Finset.univ degR hDR_pos
      rw [hsum_degR] at h2
      have h3 : edges.length / D_R < m₂ := by
        rw [Nat.div_lt_iff_lt_mul hDR_pos]; dsimp only [D_R]
        have hdm := Nat.div_add_mod edges.length m₂
        have hlt := Nat.mod_lt edges.length hm2_pos; nlinarith
      omega
    have htotR_le_E : ∑ j : Fin t, extraR j ≤ edges.length :=
      (Finset.sum_le_sum fun j _ => (Nat.div_le_self _ _).trans (Nat.sub_le _ _)).trans_eq hsum_degR
    let offL : Fin l → ℕ := fun i => ∑ i' ∈ Finset.univ.filter (fun x : Fin l => x < i), extraL i'
    let offR : Fin t → ℕ := fun j => ∑ j' ∈ Finset.univ.filter (fun x : Fin t => x < j), extraR j'
    have hoffL_bound : ∀ i : Fin l, offL i + extraL i ≤ m₁ := prefixSum_bound extraL htotL_le
    have hoffL_mono : ∀ {i1 i2 : Fin l}, i1 < i2 → offL i1 + extraL i1 ≤ offL i2 :=
      fun hlt => prefixSum_mono extraL hlt
    have hoffR_bound : ∀ j : Fin t, offR j + extraR j ≤ m₂ := prefixSum_bound extraR htotR_le
    have hoffR_mono : ∀ {j1 j2 : Fin t}, j1 < j2 → offR j1 + extraR j1 ≤ offR j2 :=
      fun hlt => prefixSum_mono extraR hlt
    -- Per-edge ranks among left and right incident edges.
    let rankL : Fin edges.length → ℕ := fun k =>
      (Finset.univ.filter fun k' : Fin edges.length =>
        k'.val < k.val ∧ (edges.get k').1 = (edges.get k).1).card
    let rankR : Fin edges.length → ℕ := fun k =>
      (Finset.univ.filter fun k' : Fin edges.length =>
        k'.val < k.val ∧ (edges.get k').2 = (edges.get k).2).card
    have hrankL_lt : ∀ k : Fin edges.length, rankL k < degL (edges.get k).1 := fun k => by
      rw [hdegL_eq]; exact fiberRank_lt_card (fun k' : Fin edges.length => (edges.get k').1) k
    have hrankR_lt : ∀ k : Fin edges.length, rankR k < degR (edges.get k).2 := fun k => by
      rw [hdegR_eq]; exact fiberRank_lt_card (fun k' : Fin edges.length => (edges.get k').2) k
    have hrankL_inj : ∀ {k1 k2 : Fin edges.length},
        (edges.get k1).1 = (edges.get k2).1 → rankL k1 = rankL k2 → k1 = k2 :=
      fiberRank_inj (fun k' : Fin edges.length => (edges.get k').1)
    have hrankR_inj : ∀ {k1 k2 : Fin edges.length},
        (edges.get k1).2 = (edges.get k2).2 → rankR k1 = rankR k2 → k1 = k2 :=
      fiberRank_inj (fun k' : Fin edges.length => (edges.get k').2)
    -- Split-vertex assignment for each edge `k : Fin edges.length`.
    let splitL : Fin edges.length → Fin (l + m₁) := fun k =>
      let i := (edges.get k).1
      let g := rankL k / D_L
      if hg : g = 0 then ⟨i.val, by have := i.isLt; omega⟩
      else ⟨l + offL i + (g - 1), by
        have hlt : rankL k < degL i := hrankL_lt k
        have hgle : g ≤ extraL i := Nat.div_le_div_right (by omega)
        have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero hg
        have hbd := hoffL_bound i
        omega⟩
    let splitR : Fin edges.length → Fin (t + m₂) := fun k =>
      let j := (edges.get k).2
      let g := rankR k / D_R
      if hg : g = 0 then ⟨j.val, by have := j.isLt; omega⟩
      else ⟨t + offR j + (g - 1), by
        have hlt : rankR k < degR j := hrankR_lt k
        have hgle : g ≤ extraR j := Nat.div_le_div_right (by omega)
        have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero hg
        have hbd := hoffR_bound j
        omega⟩
    -- Recover original vertex and group from `splitL` / `splitR`.
    have hsplitL_eq : ∀ {k1 k2 : Fin edges.length}, splitL k1 = splitL k2 →
        (edges.get k1).1 = (edges.get k2).1 ∧ rankL k1 / D_L = rankL k2 / D_L := by
      intro k1 k2 h
      have hv := congrArg Fin.val h
      dsimp only [splitL] at hv
      by_cases hg1 : rankL k1 / D_L = 0 <;> by_cases hg2 : rankL k2 / D_L = 0 <;>
        simp only [hg1, hg2, ↓reduceDIte] at hv
      · exact ⟨Fin.ext hv, by omega⟩
      · have := (edges.get k1).1.isLt; omega
      · have := (edges.get k2).1.isLt; omega
      · have hg1p : 1 ≤ rankL k1 / D_L := Nat.pos_of_ne_zero hg1
        have hg2p : 1 ≤ rankL k2 / D_L := Nat.pos_of_ne_zero hg2
        have hi : (edges.get k1).1 = (edges.get k2).1 := by
          have hlt1 := hrankL_lt k1; have hlt2 := hrankL_lt k2
          have hle1 : rankL k1 / D_L ≤ extraL (edges.get k1).1 := Nat.div_le_div_right (by omega)
          have hle2 : rankL k2 / D_L ≤ extraL (edges.get k2).1 := Nat.div_le_div_right (by omega)
          rcases lt_trichotomy (edges.get k1).1 (edges.get k2).1 with h12 | heq | h21
          · have := hoffL_mono h12; omega
          · exact heq
          · have := hoffL_mono h21; omega
        refine ⟨hi, ?_⟩
        rw [hi] at hv; omega
    have hsplitR_eq : ∀ {k1 k2 : Fin edges.length}, splitR k1 = splitR k2 →
        (edges.get k1).2 = (edges.get k2).2 ∧ rankR k1 / D_R = rankR k2 / D_R := by
      intro k1 k2 h
      have hv := congrArg Fin.val h
      dsimp only [splitR] at hv
      by_cases hg1 : rankR k1 / D_R = 0 <;> by_cases hg2 : rankR k2 / D_R = 0 <;>
        simp only [hg1, hg2, ↓reduceDIte] at hv
      · exact ⟨Fin.ext hv, by omega⟩
      · have := (edges.get k1).2.isLt; omega
      · have := (edges.get k2).2.isLt; omega
      · have hg1p : 1 ≤ rankR k1 / D_R := Nat.pos_of_ne_zero hg1
        have hg2p : 1 ≤ rankR k2 / D_R := Nat.pos_of_ne_zero hg2
        have hj : (edges.get k1).2 = (edges.get k2).2 := by
          have hlt1 := hrankR_lt k1; have hlt2 := hrankR_lt k2
          have hle1 : rankR k1 / D_R ≤ extraR (edges.get k1).2 := Nat.div_le_div_right (by omega)
          have hle2 : rankR k2 / D_R ≤ extraR (edges.get k2).2 := Nat.div_le_div_right (by omega)
          rcases lt_trichotomy (edges.get k1).2 (edges.get k2).2 with h12 | heq | h21
          · have := hoffR_mono h12; omega
          · exact heq
          · have := hoffR_mono h21; omega
        refine ⟨hj, ?_⟩
        rw [hj] at hv; omega
    -- Build split bipartite edge list of max degree `≤ Δ` and `Δ`-edge-color it!
    let splitEdges : List (Fin (l + m₁) × Fin (t + m₂)) :=
      (List.finRange edges.length).map fun k => (splitL k, splitR k)
    have hsp_len : splitEdges.length = edges.length := by simp [splitEdges]
    have hsp_degL : ∀ a : Fin (l + m₁), (splitEdges.countP fun e => decide (e.1 = a)) ≤ Δ := by
      intro a
      have hcnt : (splitEdges.countP fun e => decide (e.1 = a)) =
          (Finset.univ.filter fun k : Fin edges.length => splitL k = a).card := by
        dsimp only [splitEdges]
        rw [List.countP_eq_length_filter, List.filter_map, List.length_map]
        dsimp only [Function.comp_def]
        have hnd : ((List.finRange edges.length).filter fun k =>
            decide (splitL k = a)).Nodup := (List.nodup_finRange _).filter _
        rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext k; simp
      rw [hcnt]
      by_cases hemp : (Finset.univ.filter fun k : Fin edges.length => splitL k = a).Nonempty
      · obtain ⟨k0, hk0⟩ := hemp
        have hk0_eq : splitL k0 = a := (Finset.mem_filter.mp hk0).2
        have hcard_le : (Finset.univ.filter fun k : Fin edges.length => splitL k =
          a).card ≤ D_L := by
          have hinj : Set.InjOn (fun k => rankL k % D_L)
              (Finset.univ.filter fun k : Fin edges.length => splitL k = a : Set _) := by
            intro k1 hk1 k2 hk2 hmod
            have h1 := hsplitL_eq ((Finset.mem_filter.mp hk1).2.trans hk0_eq.symm)
            have h2 := hsplitL_eq ((Finset.mem_filter.mp hk2).2.trans hk0_eq.symm)
            have hq : rankL k1 / D_L = rankL k2 / D_L := h1.2.trans h2.2.symm
            have hmul : D_L * (rankL k1 / D_L) = D_L * (rankL k2 / D_L) := congrArg (D_L * ·) hq
            have hdm1 := Nat.div_add_mod (rankL k1) D_L
            have hdm2 := Nat.div_add_mod (rankL k2) D_L
            dsimp only at hmod
            exact hrankL_inj (h1.1.trans h2.1.symm) (by omega)
          have himg : ((Finset.univ.filter fun k : Fin edges.length => splitL k = a).image
              fun k => rankL k % D_L) ⊆ Finset.range D_L := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
            exact Finset.mem_range.mpr (Nat.mod_lt _ hDL_pos)
          calc (Finset.univ.filter fun k : Fin edges.length => splitL k = a).card
              = ((Finset.univ.filter fun k : Fin edges.length => splitL k = a).image
                  fun k => rankL k % D_L).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.range D_L).card := Finset.card_le_card himg
            _ = D_L := Finset.card_range D_L
        exact hcard_le.trans (le_max_left _ _)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]; omega
    have hsp_degR : ∀ b : Fin (t + m₂), (splitEdges.countP fun e => decide (e.2 = b)) ≤ Δ := by
      intro b
      have hcnt : (splitEdges.countP fun e => decide (e.2 = b)) =
          (Finset.univ.filter fun k : Fin edges.length => splitR k = b).card := by
        dsimp only [splitEdges]
        rw [List.countP_eq_length_filter, List.filter_map, List.length_map]
        dsimp only [Function.comp_def]
        have hnd : ((List.finRange edges.length).filter fun k =>
            decide (splitR k = b)).Nodup := (List.nodup_finRange _).filter _
        rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext k; simp
      rw [hcnt]
      by_cases hemp : (Finset.univ.filter fun k : Fin edges.length => splitR k = b).Nonempty
      · obtain ⟨k0, hk0⟩ := hemp
        have hk0_eq : splitR k0 = b := (Finset.mem_filter.mp hk0).2
        have hcard_le : (Finset.univ.filter fun k : Fin edges.length => splitR k =
          b).card ≤ D_R := by
          have hinj : Set.InjOn (fun k => rankR k % D_R)
              (Finset.univ.filter fun k : Fin edges.length => splitR k = b : Set _) := by
            intro k1 hk1 k2 hk2 hmod
            have h1 := hsplitR_eq ((Finset.mem_filter.mp hk1).2.trans hk0_eq.symm)
            have h2 := hsplitR_eq ((Finset.mem_filter.mp hk2).2.trans hk0_eq.symm)
            have hq : rankR k1 / D_R = rankR k2 / D_R := h1.2.trans h2.2.symm
            have hmul : D_R * (rankR k1 / D_R) = D_R * (rankR k2 / D_R) := congrArg (D_R * ·) hq
            have hdm1 := Nat.div_add_mod (rankR k1) D_R
            have hdm2 := Nat.div_add_mod (rankR k2) D_R
            dsimp only at hmod
            exact hrankR_inj (h1.1.trans h2.1.symm) (by omega)
          have himg : ((Finset.univ.filter fun k : Fin edges.length => splitR k = b).image
              fun k => rankR k % D_R) ⊆ Finset.range D_R := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
            exact Finset.mem_range.mpr (Nat.mod_lt _ hDR_pos)
          calc (Finset.univ.filter fun k : Fin edges.length => splitR k = b).card
              = ((Finset.univ.filter fun k : Fin edges.length => splitR k = b).image
                  fun k => rankR k % D_R).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.range D_R).card := Finset.card_le_card himg
            _ = D_R := Finset.card_range D_R
        exact hcard_le.trans (le_max_right _ _)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]; omega
    obtain ⟨col, hcol⟩ := exists_bipartite_edge_coloring (Δ := Δ) splitEdges hsp_degL hsp_degR
    -- Map split left/right vertices to physical qubit wires in `Fin N`.
    let wireL : Fin (l + m₁) → Fin N := fun a =>
      if h : a.val < l then ⟨a.val, by omega⟩
      else ⟨l + t + (a.val - l), by have := a.isLt; omega⟩
    let wireR : Fin (t + m₂) → Fin N := fun b =>
      if h : b.val < t then ⟨l + b.val, by omega⟩
      else ⟨l + t + m₁ + (b.val - t), by have := b.isLt; omega⟩
    have hwireL_inj : Function.Injective wireL := by
      intro a1 a2 h
      have hv := congrArg Fin.val h; dsimp only [wireL] at hv
      by_cases h1 : a1.val < l <;> by_cases h2 : a2.val < l <;>
        simp only [h1, h2, ↓reduceDIte] at hv <;> exact Fin.ext (by omega)
    have hwireR_inj : Function.Injective wireR := by
      intro b1 b2 h
      have hv := congrArg Fin.val h; dsimp only [wireR] at hv
      by_cases h1 : b1.val < t <;> by_cases h2 : b2.val < t <;>
        simp only [h1, h2, ↓reduceDIte] at hv <;> exact Fin.ext (by omega)
    have hwireLR_ne : ∀ a b, wireL a ≠ wireR b := fun a b heq => by
      have hv := congrArg Fin.val heq; dsimp only [wireL, wireR] at hv
      have ha := a.isLt; have hb := b.isLt
      by_cases h1 : a.val < l <;> by_cases h2 : b.val < t <;>
        simp only [h1, h2, ↓reduceDIte] at hv <;> omega
    -- Build `C_edges` (all edges) and `C_edges_acc` (edges targeting right ancillas `[l+t+m₁, N)`).
    let P_all : List (Fin N × Fin N) := splitEdges.map fun e => (wireL e.1, wireR e.2)
    have hPall_len : P_all.length = splitEdges.length := List.length_map _
    have hPall_get : ∀ k : Fin P_all.length, P_all.get k =
        (wireL (splitEdges.get ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hPall_len⟩).1,
         wireR (splitEdges.get ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hPall_len⟩).2) :=
      fun k => by simp [P_all]
    have hst_all : ∀ p ∈ P_all, ∀ q ∈ P_all, p.1 ≠ q.2 := by
      intro p hp q hq
      rcases List.mem_map.mp hp with ⟨e1, _, rfl⟩
      rcases List.mem_map.mp hq with ⟨e2, _, rfl⟩
      exact hwireLR_ne e1.1 e2.2
    let colAll : Fin P_all.length → Fin Δ :=
      fun k => col ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hPall_len⟩
    have hcolAll : ∀ i j : Fin P_all.length, i ≠ j →
        ((P_all.get i).1 = (P_all.get j).1 ∨ (P_all.get i).2 = (P_all.get j).2) →
        colAll i ≠ colAll j := by
      intro i j hij hadj
      rw [hPall_get i, hPall_get j] at hadj
      refine hcol _ _ (fin_ne_lw2 (by dsimp; exact fun h => hij (Fin.ext h))) ?_
      rcases hadj with h1 | h2
      · exact Or.inl (hwireL_inj h1)
      · exact Or.inr (hwireR_inj h2)
    obtain ⟨C_edges, hOverEdges, hLenEdges, hDepEdges, hActEdges⟩ :=
      exists_colored_cnot_circuit P_all hst_all colAll hcolAll
    -- Filtered list of edges targeting right ancillas (`l + t + m₁ ≤ dst.val`).
    let accIdx : List (Fin P_all.length) :=
      (List.finRange P_all.length).filter fun k => decide (l + t + m₁ ≤ (P_all.get k).2.val)
    let P_acc : List (Fin N × Fin N) := accIdx.map P_all.get
    have hPacc_len : P_acc.length = accIdx.length := List.length_map _
    have hPacc_mem : ∀ p ∈ P_acc, p ∈ P_all := by
      intro p hp; rcases List.mem_map.mp hp with ⟨k, _, rfl⟩; exact List.get_mem P_all k
    have hst_acc : ∀ p ∈ P_acc, ∀ q ∈ P_acc, p.1 ≠ q.2 :=
      fun p hp q hq => hst_all p (hPacc_mem p hp) q (hPacc_mem q hq)
    let colAcc : Fin P_acc.length → Fin Δ :=
      fun i => colAll (accIdx.get ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hPacc_len⟩)
    have hcolAcc : ∀ i j : Fin P_acc.length, i ≠ j →
        ((P_acc.get i).1 = (P_acc.get j).1 ∨ (P_acc.get i).2 = (P_acc.get j).2) →
        colAcc i ≠ colAcc j := by
      intro i j hij hadj
      have hnd : accIdx.Nodup := (List.nodup_finRange _).filter _
      have hne_idx : accIdx.get ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hPacc_len⟩ ≠
          accIdx.get ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hPacc_len⟩ := fun h =>
        hij (Fin.ext (by
          have hv := congrArg Fin.val ((List.nodup_iff_injective_get.mp hnd) h)
          dsimp at hv; exact hv))
      have hgi : P_acc.get i =
          P_all.get (accIdx.get ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hPacc_len⟩) := by
        simp [P_acc]
      have hgj : P_acc.get j =
          P_all.get (accIdx.get ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hPacc_len⟩) := by
        simp [P_acc]
      rw [hgi, hgj] at hadj
      exact hcolAll _ _ hne_idx hadj
    obtain ⟨C_edges_acc, hOverAcc, hLenAcc, hDepAcc, hActAcc⟩ :=
      exists_colored_cnot_circuit P_acc hst_acc colAcc hcolAcc
    -- Build `C_L` (parallel left fan-outs) and `C_R` (parallel right fan-ins) via factored helpers.
    obtain ⟨C_L, hOverL, hEvalL_all, hLenL, hDepL⟩ :=
      lowWeightHash_fanL_circuit (show m₁ ≤ m by omega) offL extraL hoffL_bound
        (fun h => hoffL_mono h) htotL_le_E
        (fun i => (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans (hedges_degL i)))
    obtain ⟨C_R, hOverR, hActR, hLenR, hDepR⟩ :=
      lowWeightHash_fanR_circuit (show m = m₁ + m₂ by dsimp only [m₁, m₂]; omega)
        offR extraR hoffR_bound (fun h => hoffR_mono h) htotR_le_E
        (fun j => (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans (hedges_degR j)))
    let C : Circuit N := C_L ++ C_edges ++ C_R ++ C_edges_acc ++ C_L.reverse
    refine ⟨C, isOver_append (isOver_append (isOver_append (isOver_append hOverL hOverEdges)
      hOverR) hOverAcc) (isOver_reverse hOverL), ?_, ?_, ?_⟩
    · -- Functional correctness of the 5-stage circuit.
      rw [implementsBooleanOracle_iff]; intro x y
      let yOut : Fin t → Bool := fun j => xor (y j) (linearHash H x j)
      let fanLState : (Fin t → Bool) → Fin N → Bool := fun y' q =>
        if h : ∃ i : Fin l, l + t + offL i ≤ q.val ∧ q.val < l + t + offL i + extraL i then
          x (Classical.choose h)
        else padZero (l + t) m (Fin.append x y') q
      have hEvalL : ∀ y' : Fin t → Bool,
          Circuit.eval C_L (ket (padZero (l + t) m (Fin.append x y'))) = ket (fanLState y') :=
        fun y' => hEvalL_all x y'
      -- On `fanLState y`, every split left wire `wireL (splitL k)` holds `x (edges.get k).1`!
      have hLeftVal : ∀ (k : Fin edges.length),
          fanLState y (wireL (splitL k)) = x (edges.get k).1 := fun k => by
        dsimp only [splitL, wireL, fanLState]
        by_cases hg : rankL k / D_L = 0
        · rw [dite_eq_left hg, dite_eq_left (edges.get k).1.isLt]
          rw [dite_eq_right (by
            rintro ⟨i, h1, _⟩; have hlt := (edges.get k).1.isLt; dsimp at h1; omega)]
          exact padZero_append_in x y (edges.get k).1
        · rw [dite_eq_right hg]
          have hg_pos : 1 ≤ rankL k / D_L := Nat.pos_of_ne_zero hg
          have hge : ¬ l + offL (edges.get k).1 + (rankL k / D_L - 1) < l := by omega
          rw [dite_eq_right hge]
          have hlt := hrankL_lt k
          have hgle : rankL k / D_L ≤ extraL (edges.get k).1 := Nat.div_le_div_right (by omega)
          have hex : ∃ i : Fin l,
              l + t + offL i ≤ l + t + (l + offL (edges.get k).1 + (rankL k / D_L - 1) - l) ∧
              l + t + (l + offL (edges.get k).1 + (rankL k / D_L - 1) - l) <
                l + t + offL i + extraL i :=
            ⟨(edges.get k).1, by omega, by omega⟩
          rw [dite_eq_left hex]; congr 1
          have hspec := Classical.choose_spec hex
          rcases lt_trichotomy (Classical.choose hex) (edges.get k).1 with h1 | h2 | h3
          · have := hoffL_mono h1; omega
          · exact h2
          · have := hoffL_mono h3; omega
      -- Value of `P_all` parity at any wire `q` on `fanLState y`.
      let edgePar : Fin N → Bool := fun q =>
        finXor fun k : Fin P_all.length =>
          if (P_all.get k).2 = q then fanLState y (P_all.get k).1 else false
      have hedgePar_out : ∀ j : Fin t,
          edgePar ⟨l + j.val, by have := j.isLt; omega⟩ =
            finXor fun k : Fin edges.length =>
              if (edges.get k).2 = j ∧ rankR k / D_R = 0 then x (edges.get k).1 else false := by
        intro j
        apply boolZ2_injective; dsimp only [edgePar]; rw [boolZ2_finXor, boolZ2_finXor]
        refine Finset.sum_bij (fun k _ => (⟨k.val,
          Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq k.isLt hPall_len) hsp_len⟩ : Fin edges.length))
          (fun _ _ => Finset.mem_univ _)
          (fun k1 _ k2 _ h => Fin.ext (congrArg (Fin.val (n := edges.length)) h))
          (fun k _ => ⟨⟨k.val, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq k.isLt hsp_len.symm)
            hPall_len.symm⟩, Finset.mem_univ _, Fin.ext rfl⟩) ?_
        intro k _
        let k' : Fin edges.length :=
          ⟨k.val, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq k.isLt hPall_len) hsp_len⟩
        have hget : P_all.get k = (wireL (splitL k'), wireR (splitR k')) := by
          rw [hPall_get k]; simp [splitEdges, k']
        rw [hget, hLeftVal k']
        have hiff : wireR (splitR k') = ⟨l + j.val, by have := j.isLt; omega⟩ ↔
            (edges.get k').2 = j ∧ rankR k' / D_R = 0 := by
          constructor
          · intro h
            have hv := congrArg Fin.val h; dsimp only [wireR, splitR] at hv
            by_cases hg : rankR k' / D_R = 0
            · rw [dite_eq_left hg, dite_eq_left (edges.get k').2.isLt] at hv
              have hv' : l + (edges.get k').2.val = l + j.val := hv
              exact ⟨Fin.ext (by omega), hg⟩
            · rw [dite_eq_right hg] at hv
              have hnot : ¬ t + offR (edges.get k').2 + (rankR k' / D_R - 1) < t := by omega
              rw [dite_eq_right hnot] at hv
              have := j.isLt; dsimp at hv; omega
          · rintro ⟨hj, hg⟩
            ext; dsimp only [wireR, splitR]
            rw [dite_eq_left hg, dite_eq_left (edges.get k').2.isLt]
            change l + (edges.get k').2.val = l + j.val
            rw [hj]
        by_cases hcond : (edges.get k').2 = j ∧ rankR k' / D_R = 0
        · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
        · rw [ite_eq_right (fun h => hcond (hiff.mp h)), ite_eq_right hcond]
      have hedgePar_acc : ∀ (j : Fin t) (p : Fin (extraR j)),
          edgePar ⟨l + t + m₁ + offR j + p.val, by have := hoffR_bound j; have := p.isLt; omega⟩ =
            finXor fun k : Fin edges.length =>
              if (edges.get k).2 = j ∧ rankR k / D_R = p.val + 1 then
                x (edges.get k).1
              else false := by
        intro j p
        apply boolZ2_injective; dsimp only [edgePar]; rw [boolZ2_finXor, boolZ2_finXor]
        refine Finset.sum_bij (fun k _ => (⟨k.val,
          Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq k.isLt hPall_len) hsp_len⟩ : Fin edges.length))
          (fun _ _ => Finset.mem_univ _)
          (fun k1 _ k2 _ h => Fin.ext (congrArg (Fin.val (n := edges.length)) h))
          (fun k _ => ⟨⟨k.val, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq k.isLt hsp_len.symm)
            hPall_len.symm⟩, Finset.mem_univ _, Fin.ext rfl⟩) ?_
        intro k _
        let k' : Fin edges.length :=
          ⟨k.val, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq k.isLt hPall_len) hsp_len⟩
        have hget : P_all.get k = (wireL (splitL k'), wireR (splitR k')) := by
          rw [hPall_get k]; simp [splitEdges, k']
        rw [hget, hLeftVal k']
        have hiff : wireR (splitR k') =
              ⟨l + t + m₁ + offR j + p.val, by have := hoffR_bound j; have := p.isLt; omega⟩ ↔
            (edges.get k').2 = j ∧ rankR k' / D_R = p.val + 1 := by
          constructor
          · intro h
            have hv := congrArg Fin.val h; dsimp only [wireR, splitR] at hv
            by_cases hg : rankR k' / D_R = 0
            · rw [dite_eq_left hg, dite_eq_left (edges.get k').2.isLt] at hv
              have := (edges.get k').2.isLt; dsimp at hv; omega
            · have hg_pos : 1 ≤ rankR k' / D_R := Nat.pos_of_ne_zero hg
              rw [dite_eq_right hg] at hv
              have hnot : ¬ t + offR (edges.get k').2 + (rankR k' / D_R - 1) < t := by omega
              rw [dite_eq_right hnot] at hv
              have hv' : l + t + m₁ + (t + offR (edges.get k').2 + (rankR k' / D_R - 1) - t) =
                  l + t + m₁ + offR j + p.val := hv
              have hj_eq : (edges.get k').2 = j := by
                have hlt := hrankR_lt k'
                have hgle : rankR k' / D_R ≤ extraR (edges.get k').2 :=
                  Nat.div_le_div_right (by omega)
                have hp := p.isLt
                rcases lt_trichotomy (edges.get k').2 j with h1 | h2 | h3
                · have := hoffR_mono h1; omega
                · exact h2
                · have := hoffR_mono h3; omega
              rw [hj_eq] at hv'; exact ⟨hj_eq, by omega⟩
          · rintro ⟨hj, hg⟩
            ext; dsimp only [wireR, splitR]
            rw [dite_eq_right (show rankR k' / D_R ≠ 0 by rw [hg]; exact Nat.succ_ne_zero _)]
            have hnot : ¬ t + offR (edges.get k').2 + (rankR k' / D_R - 1) < t := by omega
            rw [dite_eq_right hnot]
            change l + t + m₁ + (t + offR (edges.get k').2 + (rankR k' / D_R - 1) - t) =
              l + t + m₁ + offR j + p.val
            rw [hj, hg]; omega
        by_cases hcond : (edges.get k').2 = j ∧ rankR k' / D_R = p.val + 1
        · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
        · rw [ite_eq_right (fun h => hcond (hiff.mp h)), ite_eq_right hcond]
      -- Combine output group `0` and all ancilla groups `1 .. extraR j` to recover `linearHash H x
      -- j`.
      have hCombine : ∀ j : Fin t,
          xor (edgePar ⟨l + j.val, by have := j.isLt; omega⟩)
            (finXor fun p : Fin (extraR j) =>
              edgePar ⟨l + t + m₁ + offR j + p.val, by
                have := hoffR_bound j; have := p.isLt; omega⟩) =
          linearHash H x j := by
        intro j
        rw [hedgePar_out j, ← hedges_parity x j]
        apply boolZ2_injective
        rw [boolZ2_xor, boolZ2_finXor, boolZ2_finXor, boolZ2_finXor]
        simp_rw [hedgePar_acc j, boolZ2_finXor]
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hj : (edges.get k).2 = j
        · by_cases hg0 : rankR k / D_R = 0
          · have hsum0 : (∑ p : Fin (extraR j),
                boolZ2 (if (edges.get k).2 = j ∧ rankR k / D_R = p.val + 1 then
                  x (edges.get k).1 else false)) = 0 :=
              Finset.sum_eq_zero fun p _ => by
                rw [ite_eq_right (fun h => by omega), boolZ2_false_eq]
            rw [ite_eq_left ⟨hj, hg0⟩, ite_eq_left hj, hsum0, add_zero]
          · have hg_pos : 1 ≤ rankR k / D_R := Nat.pos_of_ne_zero hg0
            have hlt := hrankR_lt k
            have hgle : rankR k / D_R ≤ extraR j := by
              rw [← hj]; exact Nat.div_le_div_right (by omega)
            let p0 : Fin (extraR j) := ⟨rankR k / D_R - 1, by omega⟩
            have hsum1 : (∑ p : Fin (extraR j),
                boolZ2 (if (edges.get k).2 = j ∧ rankR k / D_R = p.val + 1 then
                  x (edges.get k).1 else false)) = boolZ2 (x (edges.get k).1) := by
              rw [Finset.sum_eq_single p0]
              · rw [ite_eq_left ⟨hj, by dsimp [p0]; omega⟩]
              · intro p _ hne
                have hne' : rankR k / D_R ≠ p.val + 1 := fun h =>
                  hne (Fin.ext (by dsimp [p0]; omega))
                rw [ite_eq_right (fun h => hne' h.2), boolZ2_false_eq]
              · intro h; exact absurd (Finset.mem_univ p0) h
            rw [ite_eq_right (fun h => hg0 h.2), ite_eq_left hj, hsum1, boolZ2_false_eq, zero_add]
        · have hsum0 : (∑ p : Fin (extraR j),
              boolZ2 (if (edges.get k).2 = j ∧ rankR k / D_R = p.val + 1 then
                x (edges.get k).1 else false)) = 0 :=
            Finset.sum_eq_zero fun p _ => by rw [ite_eq_right (fun h => hj h.1), boolZ2_false_eq]
          rw [ite_eq_right (fun h => hj h.1), ite_eq_right hj, hsum0, add_zero]
      -- Execute the 5 stages via named intermediate states `w1`, `w2` to keep terms small!
      let w1 : Fin N → Bool := fun r => xor (fanLState y r) (edgePar r)
      let w2 : Fin N → Bool := fun q =>
        if h : l ≤ q.val ∧ q.val < l + t then
          xor (w1 q) (finXor fun p : Fin (extraR ⟨q.val - l, by omega⟩) =>
            w1 ⟨l + t + m₁ + offR ⟨q.val - l, by omega⟩ + p.val, by
              have := hoffR_bound ⟨q.val - l, by omega⟩; have := p.isLt; omega⟩)
        else w1 q
      have hStage2 : Circuit.eval C_edges (ket (fanLState y)) = ket w1 := hActEdges.eval _
      have hStage3 : Circuit.eval C_R (ket w1) = ket w2 := hActR.eval w1
      simp only [C, Circuit.eval_append]
      rw [hEvalL y, hStage2, hStage3, hActAcc.eval w2]
      trans (Circuit.eval C_L.reverse (ket (fanLState yOut)))
      · refine congrArg (Circuit.eval C_L.reverse) (congrArg ket (funext fun q => ?_))
        have hsrc_ok : ∀ (p : Fin N × Fin N), p ∈ P_all →
            ¬ (l ≤ p.1.val ∧ p.1.val < l + t) ∧ edgePar p.1 = false := by
          intro p hp
          rcases List.mem_map.mp hp with ⟨e, _, rfl⟩
          refine ⟨?_, ?_⟩
          · dsimp only [wireL]; split_ifs <;> (dsimp; omega)
          · apply boolZ2_injective; dsimp only [edgePar]; rw [boolZ2_finXor, boolZ2_false_eq]
            refine Finset.sum_eq_zero fun k _ => ?_
            have hne : (P_all.get k).2 ≠ wireL e.1 :=
              Ne.symm (hst_all (wireL e.1, wireR e.2) hp (P_all.get k) (List.get_mem P_all k))
            rw [ite_eq_right hne, boolZ2_false_eq]
        have hPacc_eval : (finXor fun i : Fin P_acc.length =>
            if (P_acc.get i).2 = q then w2 (P_acc.get i).1 else false) =
            if l + t + m₁ ≤ q.val then edgePar q else false := by
          have hsimp : (fun i : Fin P_acc.length =>
              if (P_acc.get i).2 = q then w2 (P_acc.get i).1 else false) =
              fun i : Fin P_acc.length =>
                if (P_acc.get i).2 = q then fanLState y (P_acc.get i).1 else false := by
            funext i
            have hok := hsrc_ok (P_acc.get i) (hPacc_mem _ (List.get_mem P_acc i))
            dsimp only [w2, w1]
            rw [dite_eq_right hok.1, hok.2, Bool.xor_false]
          rw [hsimp]
          exact finXor_filter_target P_all (fun r : Fin N => l + t + m₁ ≤ r.val)
            accIdx P_acc rfl rfl (fanLState y) q
        rw [hPacc_eval]
        have hEdgeZero : ∀ r : Fin N, ¬ (l + t + m₁ ≤ r.val) →
            ¬ (l ≤ r.val ∧ r.val < l + t) → edgePar r = false := by
          intro r hr1 hr2
          apply boolZ2_injective; dsimp only [edgePar]; rw [boolZ2_finXor, boolZ2_false_eq]
          refine Finset.sum_eq_zero fun k _ => ?_
          have hne : (P_all.get k).2 ≠ r := by
            rcases List.mem_map.mp (List.get_mem P_all k) with ⟨e, _, he⟩
            rw [← he]; dsimp only [wireR]; split_ifs <;> exact fin_ne_lw2 (by dsimp; omega)
          rw [ite_eq_right hne, boolZ2_false_eq]
        exact lowWeightHash_eval_pointwise (show m = m₁ + m₂ by dsimp only [m₁, m₂]; omega)
          offL extraL hoffL_bound offR extraR hoffR_bound x y (linearHash H x) yOut rfl
          edgePar fanLState (fun _ _ => rfl) w2 hCombine hEdgeZero q
          (by dsimp only [w2, w1])
      · rw [← hEvalL yOut, eval_reverse_eval_of_isOver_nct hOverL]
    · -- Size bound: `≤ 8 * w * t`.
      have hLenAcc_le : C_edges_acc.length ≤ edges.length := by
        rw [hLenAcc, hPacc_len]
        have h1 : accIdx.length ≤ (List.finRange P_all.length).length := List.length_filter_le _ _
        simp only [List.length_finRange, hPall_len, hsp_len] at h1
        exact h1
      have hLenEdges_eq : C_edges.length = edges.length := by rw [hLenEdges, hPall_len, hsp_len]
      calc C.length
          = C_L.length + C_edges.length + C_R.length + C_edges_acc.length + C_L.length := by
            simp only [C, List.length_append, List.length_reverse]
        _ ≤ 2 * edges.length + edges.length + 2 * edges.length + edges.length +
            2 * edges.length :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hLenL
            hLenEdges_eq.le) hLenR) hLenAcc_le) hLenL
        _ = 8 * edges.length := by ring
        _ ≤ 8 * (w * t) := Nat.mul_le_mul_left 8 hedges_len
        _ = 8 * w * t := by ring
    · -- Depth bound.
      have hDepLrev : circuitDepth C_L.reverse = circuitDepth C_L :=
        circuitDepth_reverse C_L (arity_pos_of_isOver_nct hOverL)
      have hDepC : circuitDepth C ≤
          circuitDepth C_L + circuitDepth C_edges + circuitDepth C_R +
            circuitDepth C_edges_acc + circuitDepth C_L.reverse := by
        dsimp only [C]
        exact (circuitDepth_append_le _ _).trans (Nat.add_le_add_right
          ((circuitDepth_append_le _ _).trans (Nat.add_le_add_right
            ((circuitDepth_append_le _ _).trans (Nat.add_le_add_right
              (circuitDepth_append_le _ _) _)) _)) _)
      calc circuitDepth C
          ≤ circuitDepth C_L + circuitDepth C_edges + circuitDepth C_R +
              circuitDepth C_edges_acc + circuitDepth C_L.reverse := hDepC
        _ ≤ (2 * Nat.clog 2 t + 1) + Δ + (2 * Nat.clog 2 w + 1) + Δ + (2 * Nat.clog 2 t + 1) := by
          rw [hDepLrev]
          exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hDepL
            hDepEdges) hDepR) hDepAcc) hDepL
        _ = 4 * Nat.clog 2 t + 2 * Nat.clog 2 w + 3 + 2 * Δ := by ring
        _ ≤ 4 * Nat.clog 2 t + 2 * Nat.clog 2 w + 3 + 2 * ((w * t) / (m / 2) + 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 2 hΔ_le) _

/-- **Lemma (`lem:hash_tradeoff_low_weight`, `main.tex:518-525`)**:
For any linear map `H : 𝔽₂ˡ → 𝔽₂ᵗ` whose rows have Hamming weight `≤ w` (`2 ≤ w ≤ t`) and any
`m` clean ancillas, `|x, y⟩ ↦ |x, y ⊕ H(x)⟩` (in particular `|x, 0⟩ ↦ |x, H(x)⟩`) can be
implemented over `nctGateSet` in `O(wt)` size and `O(wt log₂ w / (w + m) + log₂ t)` depth. -/
theorem lem_hash_tradeoff_low_weight :
    ∃ C_s C_d : ℝ, 0 < C_s ∧ 0 < C_d ∧
      ∀ (l t w m : ℕ), 2 ≤ w → w ≤ t →
        ∀ H : Fin t → Fin l → Bool, (∀ j : Fin t, rowWeight (H j) ≤ w) →
          ∃ C : Circuit (l + t + m),
            Circuit.IsOver nctGateSet C ∧
            ImplementsBooleanOracle (linearHash H) C ∧
            (C.length : ℝ) ≤ C_s * ((w : ℝ) * (t : ℝ)) ∧
            (circuitDepth C : ℝ) ≤
              C_d * (((w : ℝ) * (t : ℝ) * Real.logb 2 (w : ℝ)) / ((w : ℝ) + (m : ℝ)) +
                Real.logb 2 (t : ℝ)) := by
  refine ⟨8, 18, by norm_num, by norm_num, fun l t w m hw hwt H hrow => ?_⟩
  obtain ⟨C, hOver, hImpl, hLen, hDep⟩ := exists_lowWeightHash_circuit (by omega) hwt H hrow
  refine ⟨C, hOver, hImpl, ?_, ?_⟩
  · have hR : (C.length : ℝ) ≤ 8 * (w : ℝ) * (t : ℝ) := by exact_mod_cast hLen
    linarith
  · have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have hlogw_ge1 : (1 : ℝ) ≤ Real.logb 2 (w : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hw_pos]; norm_num; exact_mod_cast hw
    have hlogt_ge1 : (1 : ℝ) ≤ Real.logb 2 (t : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) ht_pos]; norm_num
      exact_mod_cast (le_trans hw hwt)
    have hlogw_le_t : Real.logb 2 (w : ℝ) ≤ Real.logb 2 (t : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hw_pos (by exact_mod_cast hwt)
    by_cases hmw : m ≤ w
    · rw [ite_eq_left hmw] at hDep
      have hdepR : (circuitDepth C : ℝ) ≤ (t : ℝ) := by exact_mod_cast hDep
      have hwm : (w : ℝ) + (m : ℝ) ≤ 2 * (w : ℝ) := by
        have : (m : ℝ) ≤ (w : ℝ) := by exact_mod_cast hmw
        linarith
      have ht_le : (t : ℝ) ≤ 2 * (((w : ℝ) * (t : ℝ) * Real.logb 2 (w : ℝ)) /
          ((w : ℝ) + (m : ℝ))) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        have h1 : (t : ℝ) * ((w : ℝ) + (m : ℝ)) ≤ 2 * (w : ℝ) * (t : ℝ) := by nlinarith
        have h2 : 2 * (w : ℝ) * (t : ℝ) ≤ 2 * ((w : ℝ) * (t : ℝ) * Real.logb 2 (w : ℝ)) := by
          nlinarith [mul_le_mul_of_nonneg_left hlogw_ge1
            (by positivity : 0 ≤ (w : ℝ) * (t : ℝ))]
        linarith
      linarith
    · rw [ite_eq_right hmw] at hDep
      have hclog_le : ∀ k : ℕ, 2 ≤ k → (Nat.clog 2 k : ℝ) ≤ Real.logb 2 (k : ℝ) + 1 :=
        fun k hk => by
        have hgt : 0 < Nat.clog 2 k := Nat.clog_pos (by omega) (by omega)
        have hlt : 2 ^ (Nat.clog 2 k - 1) < k := by
          have hnot : ¬ k ≤ 2 ^ (Nat.clog 2 k - 1) :=
            (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).not.mp (by omega)
          omega
        have hR : ((2 : ℝ) ^ (Nat.clog 2 k - 1)) ≤ (k : ℝ) := by exact_mod_cast le_of_lt hlt
        have hlog : ((Nat.clog 2 k - 1 : ℕ) : ℝ) ≤ Real.logb 2 (k : ℝ) := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < k))]
          exact_mod_cast hR
        have hcast : ((Nat.clog 2 k - 1 : ℕ) : ℝ) = (Nat.clog 2 k : ℝ) - 1 := by
          rw [Nat.cast_sub hgt, Nat.cast_one]
        linarith
      have hclog_t : (Nat.clog 2 t : ℝ) ≤ 2 * Real.logb 2 (t : ℝ) := by
        linarith [hclog_le t (le_trans hw hwt)]
      have hclog_w : (Nat.clog 2 w : ℝ) ≤ 2 * Real.logb 2 (t : ℝ) := by
        linarith [hclog_le w hw]
      have hm_ge3 : 3 ≤ m := by omega
      have hm_half_lb : (w : ℝ) + (m : ℝ) ≤ 6 * ((m / 2 : ℕ) : ℝ) := by
        have h1 : w + m ≤ 6 * (m / 2) := by omega
        exact_mod_cast h1
      have hdiv_le : (((w * t) / (m / 2) : ℕ) : ℝ) ≤
          6 * (((w : ℝ) * (t : ℝ) * Real.logb 2 (w : ℝ)) / ((w : ℝ) + (m : ℝ))) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        have hmul_nat : (w * t) / (m / 2) * (m / 2) ≤ w * t := Nat.div_mul_le_self _ _
        have hmul_R : (((w * t) / (m / 2) : ℕ) : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ (w : ℝ) * (t : ℝ) := by
          exact_mod_cast hmul_nat
        have h1 : (((w * t) / (m / 2) : ℕ) : ℝ) * ((w : ℝ) + (m : ℝ)) ≤
            6 * (w : ℝ) * (t : ℝ) := by
          calc (((w * t) / (m / 2) : ℕ) : ℝ) * ((w : ℝ) + (m : ℝ))
              ≤ (((w * t) / (m / 2) : ℕ) : ℝ) * (6 * ((m / 2 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hm_half_lb (by positivity)
            _ = 6 * ((((w * t) / (m / 2) : ℕ) : ℝ) * ((m / 2 : ℕ) : ℝ)) := by ring
            _ ≤ 6 * ((w : ℝ) * (t : ℝ)) := mul_le_mul_of_nonneg_left hmul_R (by norm_num)
            _ = 6 * (w : ℝ) * (t : ℝ) := by ring
        nlinarith [mul_le_mul_of_nonneg_left hlogw_ge1
          (by positivity : 0 ≤ (w : ℝ) * (t : ℝ))]
      have hdepR : (circuitDepth C : ℝ) ≤
          4 * (Nat.clog 2 t : ℝ) + 2 * (Nat.clog 2 w : ℝ) + 3 +
            2 * ((((w * t) / (m / 2) : ℕ) : ℝ) + 1) := by
        exact_mod_cast hDep
      linarith

end Papers.arxiv_2607_28402
