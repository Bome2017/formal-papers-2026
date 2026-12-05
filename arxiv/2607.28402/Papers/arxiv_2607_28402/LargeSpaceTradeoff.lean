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

public import Papers.arxiv_2607_28402.Lupanov
public import Papers.arxiv_2607_28402.MultiToffoli
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-Space Depth–Ancilla Tradeoff for Boolean Oracles (`arXiv:2607.28402`, §4.3)

This module formalizes Section 4.3 of `arXiv:2607.28402`:

* `eval_controlled_conj` — clean conjugation `V ++ [Toffoli(g, b, t)] ++ V.reverse` for
  conditionally clean ancillas
* `implementsBooleanOracle_multi_of_single` — multi-bit Boolean oracle composition
* `lem_general_tradeoff_large_space` (`lem:general_tradeoff_large_space`, `main.tex:331-341`)
* `thm_general_tradeoff` (`thm:general_tradeoff`, `main.tex:71-73, 344-360`)
* `cor_reversible_tradeoff` (`cor:reversible_tradeoff`, `main.tex:76-78, 364-370`)
-/

public section

namespace Papers.arxiv_2607_28402

open Cslib.Quantum Finset

private theorem fin_ne'' {N : ℕ} {a b : Fin N} (h : a.val ≠ b.val) : a ≠ b :=
  fun hab => h (congrArg Fin.val hab)

/-! ### Reusable conjugation, multi-bit composition, and SWAP helpers -/

/-- Reversing a wire-mapped NCT circuit restores `u ∘ e` on `range e` while preserving untouched
wires (even after updating untouched wires outside `range e`). -/
theorem eval_mapWires_reverse_of_eval {m N : ℕ} (e : Fin m ↪ Fin N) {C : Circuit m}
    (hOver : Circuit.IsOver nctGateSet C) (u : Fin N → Bool) (y' : Fin m → Bool)
    (h : Circuit.eval C (ket (u ∘ e)) = ket y') (w : Fin N → Bool) (hw : w ∘ e = y') :
    Circuit.eval (Circuit.mapWires e C).reverse (ket w) = ket (glue e (u ∘ e) w) := by
  have hrev : (Circuit.mapWires e C).reverse = Circuit.mapWires e C.reverse := by
    simp [Circuit.mapWires, List.map_reverse]
  rw [hrev]
  refine eval_mapWires_ket e C.reverse w (u ∘ e) ?_
  rw [hw, ← h, eval_reverse_eval_of_isOver_nct hOver]

/-- A wire-mapped circuit produces zero amplitude on any basis state disagreeing with `u` on a wire
outside `range e`. -/
theorem eval_mapWires_ket_eq_zero_of_ne {m N : ℕ} (e : Fin m ↪ Fin N) (C : Circuit m)
    (u z : Fin N → Bool) (q : Fin N) (hq : ∀ i, e i ≠ q) (hne : z q ≠ u q) :
    Circuit.eval (Circuit.mapWires e C) (ket u) z = 0 := by
  rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires]
  have hnot : ¬ AgreeOff e z u := fun h => hne (h q hq)
  rw [ite_eq_right hnot]

/-- A Toffoli gate acts as the identity on any quantum state supported on `z c₁ = false`. -/
theorem eval_toffoli_eq_self_of_ctrl_false {N : ℕ} (c₁ c₂ t : Fin N)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t)
    (ψ : Qubits N) (hzero : ∀ z : Fin N → Bool, z c₁ = true → ψ z = 0) :
    Circuit.eval [toffoliGate c₁ c₂ t h₁₂ h₁t h₂t] ψ = ψ := by
  have hψ : ψ = ∑ z : Fin N → Bool, ψ z • ket z := by
    ext y
    simp [ket_apply]
  conv_lhs => rw [hψ]
  rw [map_sum]
  conv_rhs => rw [hψ]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul]
  by_cases hz : z c₁ = true
  · rw [hzero z hz, zero_smul, zero_smul]
  · have hzf : z c₁ = false := Bool.eq_false_iff.mpr hz
    rw [(computesClassical_toffoliGate c₁ c₂ t h₁₂ h₁t h₂t).eval z, hzf, Bool.false_and,
      Bool.xor_false, Function.update_eq_self]

/-- Master conditionally-clean conjugation lemma:
for any NCT subcircuit `V₀` mapped via `e : Fin m ↪ Fin N` avoiding guard `g` and target `t`,
with control `b = e i_b`:
- when `u g = false`, `V ++ [Toffoli(g, b, t)] ++ V.reverse` fixes `ket u` (even if `V₀` runs on
  arbitrary dirty values);
- when `u g = true` and `V₀` maps `ket (u ∘ e)` to `ket y'`, it maps `ket u` to
  `ket (Function.update u t (xor (u t) (y' i_b)))`. -/
theorem eval_controlled_conj {m N : ℕ} (e : Fin m ↪ Fin N) {V₀ : Circuit m}
    (hOver : Circuit.IsOver nctGateSet V₀) (g : Fin N) (i_b : Fin m) (t : Fin N)
    (hg : ∀ i, e i ≠ g) (ht : ∀ i, e i ≠ t) (hgt : g ≠ t) (u : Fin N → Bool) :
    let V := Circuit.mapWires e V₀
    let C := V ++ [toffoliGate g (e i_b) t (hg i_b).symm hgt (ht i_b)] ++ V.reverse
    (u g = false → Circuit.eval C (ket u) = ket u) ∧
    (∀ y' : Fin m → Bool, u g = true → Circuit.eval V₀ (ket (u ∘ e)) = ket y' →
      Circuit.eval C (ket u) = ket (Function.update u t (xor (u t) (y' i_b)))) := by
  intro V C
  constructor
  · intro hug
    simp only [C, Circuit.eval_append]
    rw [eval_toffoli_eq_self_of_ctrl_false g (e i_b) t (hg i_b).symm hgt (ht i_b)
      (Circuit.eval V (ket u)) fun z hzg =>
        eval_mapWires_ket_eq_zero_of_ne e V₀ u z g hg (by rw [hzg, hug]; decide)]
    exact eval_reverse_eval_of_isOver_nct (isOver_mapWires e hOver) (ket u)
  · intro y' hug hV₀
    simp only [C, Circuit.eval_append]
    rw [eval_mapWires_ket e V₀ u y' hV₀,
      (computesClassical_toffoliGate g (e i_b) t (hg i_b).symm hgt (ht i_b)).eval _]
    have h1 : glue e y' u g = true := by rw [glue_of_not e y' u hg, hug]
    have h2 : glue e y' u (e i_b) = y' i_b := glue_apply_emb e y' u i_b
    have h3 : glue e y' u t = u t := glue_of_not e y' u ht
    rw [h1, h2, h3, Bool.true_and]
    set w := Function.update (glue e y' u) t (xor (u t) (y' i_b))
    have hw_comp : w ∘ e = y' := by
      funext i
      simp only [Function.comp_apply, w, Function.update_of_ne (ht i), glue_apply_emb]
    rw [eval_mapWires_reverse_of_eval e hOver u y' hV₀ w hw_comp]
    congr 1; funext q
    by_cases hqt : q = t
    · subst hqt
      rw [glue_of_not e _ w ht, Function.update_self]; dsimp only [w]; rw [Function.update_self]
    · rw [Function.update_of_ne hqt]
      by_cases hmem : ∃ i, e i = q
      · rcases hmem with ⟨i, rfl⟩; rw [glue_apply_emb]; rfl
      · push Not at hmem
        rw [glue_of_not e _ w hmem]
        simp only [w, Function.update_of_ne hqt, glue_of_not e _ u hmem]

/-- Sequential composition of `b` single-bit Boolean oracles into a `b`-bit Boolean oracle
sharing the same `m` clean ancillas. -/
theorem implementsBooleanOracle_multi_of_single {n b m : ℕ}
    (f : (Fin n → Bool) → (Fin b → Bool))
    (Cs : Fin b → Circuit (n + 1 + m))
    (hOver : ∀ j : Fin b, Circuit.IsOver nctGateSet (Cs j))
    (hImpl : ∀ j : Fin b, ImplementsBooleanOracle (fun x (_ : Fin 1) => f x j) (Cs j)) :
    ∃ C : Circuit (n + b + m),
      Circuit.IsOver nctGateSet C ∧
      ImplementsBooleanOracle f C ∧
      C.length = ((List.finRange b).map fun j => (Cs j).length).sum ∧
      circuitDepth C ≤ ((List.finRange b).map fun j => circuitDepth (Cs j)).sum := by
  let N := n + b + m
  let emb : Fin b → Fin (n + 1 + m) ↪ Fin N := fun j =>
    finEmb (fun i =>
      if h1 : i.val < n then ⟨i.val, by omega⟩
      else if h2 : i.val = n then ⟨n + j.val, by have := j.isLt; omega⟩
      else ⟨n + b + (i.val - (n + 1)), by have := i.isLt; omega⟩) (by
      intro a b' hab
      split_ifs at hab <;>
        (have hv := congrArg Fin.val hab; dsimp at hv; have := j.isLt; exact Fin.ext (by omega)))
  let piece : Fin b → Circuit N := fun j => Circuit.mapWires (emb j) (Cs j)
  let C : Circuit N := (List.finRange b).flatMap piece
  have hPieceAct : ∀ (j : Fin b) (x : Fin n → Bool) (t : Fin b → Bool),
      Circuit.eval (piece j) (ket (padZero (n + b) m (Fin.append x t))) =
        ket (padZero (n + b) m (Fin.append x (Function.update t j (xor (t j) (f x j))))) := by
    intro j x t
    set w0 := padZero (n + b) m (Fin.append x t)
    let tj : Fin 1 → Bool := fun _ => t j
    have hcomp : w0 ∘ emb j = padZero (n + 1) m (Fin.append x tj) := by
      funext i
      by_cases h1 : i.val < n
      · have hi : emb j i = ⟨i.val, by omega⟩ := by
          ext; dsimp only [emb]; rw [finEmb_apply]; simp [h1]
        have hi' : i = ⟨i.val, by omega⟩ := rfl
        simp only [Function.comp_apply, hi, w0]
        conv_rhs => rw [hi']
        rw [padZero_append_in x t ⟨i.val, h1⟩, padZero_append_in x tj ⟨i.val, h1⟩]
      · by_cases h2 : i.val = n
        · have hi : emb j i = ⟨n + j.val, by omega⟩ := by
            ext; dsimp only [emb]; rw [finEmb_apply]; simp [h2]
          have hi' : i = ⟨n + (0 : Fin 1).val, by omega⟩ := Fin.ext (by dsimp; omega)
          simp only [Function.comp_apply, hi, w0]
          conv_rhs => rw [hi']
          rw [padZero_append_out x t j, padZero_append_out x tj 0]
        · have hi : emb j i = ⟨n + b + (i.val - (n + 1)), by have := i.isLt; omega⟩ := by
            ext; dsimp only [emb]; rw [finEmb_apply]; simp [h1, h2]
          have hi' : i = ⟨n + 1 + (i.val - (n + 1)), by have := i.isLt; omega⟩ :=
            Fin.ext (by dsimp; omega)
          simp only [Function.comp_apply, hi, w0]
          conv_rhs => rw [hi']
          rw [padZero_append_anc x t ⟨i.val - (n + 1), by have := i.isLt; omega⟩,
            padZero_append_anc x tj ⟨i.val - (n + 1), by have := i.isLt; omega⟩]
    have hsub := ((implementsBooleanOracle_iff _ _).mp (hImpl j)) x tj
    rw [← hcomp] at hsub
    rw [eval_mapWires_ket (emb j) (Cs j) w0 _ hsub]
    congr 1; funext q
    by_cases h1 : q.val < n
    · have hqe : q = emb j ⟨q.val, by omega⟩ := by
        ext; dsimp only [emb]; rw [finEmb_apply]; simp [h1]
      rw [hqe, glue_apply_emb]
      have hq1 : (⟨q.val, by omega⟩ : Fin (n + 1 + m)) = ⟨q.val, by omega⟩ := rfl
      rw [← hqe, padZero_append_in x _ ⟨q.val, h1⟩, padZero_append_in x _ ⟨q.val, h1⟩]
    · by_cases h2 : q.val < n + b
      · by_cases hqj : q.val = n + j.val
        · have hqe : q = emb j ⟨n, by omega⟩ := by
            ext; dsimp only [emb]; rw [finEmb_apply]; simp [hqj]
          rw [hqe, glue_apply_emb]
          have hqn : (⟨n, by omega⟩ : Fin (n + 1 + m)) = ⟨n + (0 : Fin 1).val, by omega⟩ :=
            Fin.ext (by simp)
          have hq' : emb j ⟨n, by omega⟩ = ⟨n + j.val, by omega⟩ := by
            ext; dsimp only [emb]; rw [finEmb_apply]; simp
          rw [hq', hqn, padZero_append_out x _ 0, padZero_append_out x _ j, Function.update_self]
        · have hnot : ∀ i, emb j i ≠ q := fun i hi => by
            have hv := congrArg Fin.val hi
            dsimp only [emb] at hv; rw [finEmb_apply] at hv
            split_ifs at hv <;> (dsimp at hv; omega)
          rw [glue_of_not (emb j) _ w0 hnot]
          have hq' : q = ⟨n + (q.val - n), by omega⟩ := Fin.ext (by dsimp; omega)
          dsimp only [w0]
          rw [hq', padZero_append_out x t ⟨q.val - n, by omega⟩,
            padZero_append_out x _ ⟨q.val - n, by omega⟩,
            Function.update_of_ne (fin_ne'' (by dsimp; omega))]
      · have hqe : q = emb j ⟨n + 1 + (q.val - (n + b)), by have := q.isLt; omega⟩ := by
          ext; dsimp only [emb]; rw [finEmb_apply]; dsimp
          split_ifs <;> (dsimp; omega)
        rw [hqe, glue_apply_emb]
        have hq' : emb j ⟨n + 1 + (q.val - (n + b)), by have := q.isLt; omega⟩ =
            ⟨n + b + (q.val - (n + b)), by have := q.isLt; omega⟩ := by
          ext; dsimp only [emb]; rw [finEmb_apply]; dsimp
          split_ifs <;> (dsimp; omega)
        rw [hq', padZero_append_anc x _ ⟨q.val - (n + b), by have := q.isLt; omega⟩,
          padZero_append_anc x _ ⟨q.val - (n + b), by have := q.isLt; omega⟩]
  refine ⟨C, isOver_flatMap _ _ fun j _ => isOver_mapWires _ (hOver j), ?_, ?_, ?_⟩
  · rw [implementsBooleanOracle_iff]; intro x t
    suffices hpref : ∀ (k : ℕ) (hk : k ≤ b),
        Circuit.eval ((List.finRange k).flatMap fun j => piece ⟨j.val, by omega⟩)
          (ket (padZero (n + b) m (Fin.append x t))) =
          ket (padZero (n + b) m (Fin.append x
            (fun j => if j.val < k then xor (t j) (f x j) else t j))) by
      have hCeq : C = (List.finRange b).flatMap fun j => piece ⟨j.val, j.isLt⟩ := rfl
      rw [hCeq, hpref b le_rfl]
      congr 1; congr 1; congr 1; funext j; simp [j.isLt]
    intro k hk
    induction k with
    | zero =>
      simp only [List.finRange_zero, List.flatMap_nil, Circuit.eval_nil]
      apply congrArg ket; apply congrArg (padZero (n + b) m); apply congrArg (Fin.append x)
      funext j; simp
    | succ k ih =>
      have hflat : ((List.finRange (k + 1)).flatMap fun j => piece ⟨j.val, by omega⟩) =
          ((List.finRange k).flatMap fun j => piece ⟨j.val, by omega⟩) ++
          piece ⟨k, by omega⟩ := by
        rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        congr 1; rw [List.flatMap_map]; rfl
      rw [hflat, Circuit.eval_append, ih (by omega), hPieceAct ⟨k, by omega⟩ x _]
      congr 1; congr 1; congr 1; funext j
      by_cases hjk : j = ⟨k, by omega⟩
      · subst hjk; simp
      · rw [Function.update_of_ne hjk]
        have hne : j.val ≠ k := fun h => hjk (Fin.ext h)
        by_cases hlt : j.val < k
        · simp [hlt, show j.val < k + 1 by omega]
        · simp [hlt, show ¬ (j.val < k + 1) by omega]
  · rw [List.length_flatMap]
    congr 1; refine List.map_congr_left fun j _ => ?_
    simp [piece, Circuit.mapWires]
  · refine (circuitDepth_flatMap_le_sum (List.finRange b) piece).trans ?_
    refine List.sum_le_sum fun j _ => ?_
    dsimp only [piece]; rw [circuitDepth_mapWires]

/-- Parallel register SWAP circuit on `2 * n` wires exchanging `0 .. n - 1` with `n .. 2 * n - 1`,
of size `3 * n` and depth `≤ 3`. -/
noncomputable def swapRegisterCircuit (n : ℕ) : Circuit (2 * n) :=
  (List.finRange n).flatMap fun i =>
    let a : Fin (2 * n) := ⟨i.val, by omega⟩
    let b : Fin (2 * n) := ⟨n + i.val, by omega⟩
    have hab : a ≠ b := fin_ne'' (by dsimp [a, b]; omega)
    [cnotGate a b hab, cnotGate b a hab.symm, cnotGate a b hab]

theorem isOver_swapRegisterCircuit (n : ℕ) :
    Circuit.IsOver nctGateSet (swapRegisterCircuit n) := by
  unfold swapRegisterCircuit
  refine isOver_flatMap _ _ fun i _ => ?_
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> exact cnotGate_mem_nctGateSet _ _ _

theorem swapRegisterCircuit_resources (n : ℕ) :
    (swapRegisterCircuit n).length = 3 * n ∧ circuitDepth (swapRegisterCircuit n) ≤ 3 := by
  unfold swapRegisterCircuit
  constructor
  · rw [List.length_flatMap]
    simp [Nat.mul_comm]
  · refine circuitDepth_flatMap_le_of_pairwise_disjoint (List.finRange n) _ ?_ ?_
    · intro i _; exact (circuitDepth_le_length _).trans (by simp)
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange n)
      intro i₁ i₂ _ _ hne
      rw [circuitsDisjoint_iff, Finset.disjoint_left]
      intro q hq1 hq2
      have hmem : ∀ i : Fin n, q ∈ circuitWires
          [cnotGate (N := 2 * n) ⟨i.val, by omega⟩ ⟨n + i.val, by omega⟩
              (fin_ne'' (by dsimp; omega)),
            cnotGate ⟨n + i.val, by omega⟩ ⟨i.val, by omega⟩ (fin_ne'' (by dsimp; omega)),
            cnotGate ⟨i.val, by omega⟩ ⟨n + i.val, by omega⟩ (fin_ne'' (by dsimp; omega))] →
          q.val = i.val ∨ q.val = n + i.val := by
        intro i hqi
        rcases mem_circuitWires.mp hqi with ⟨g, hg, hqg⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;>
          (rw [wireSet_cnotGate] at hqg
           simp only [Finset.mem_insert, Finset.mem_singleton] at hqg
           rcases hqg with rfl | rfl <;> simp)
      have hi1 := i₁.isLt; have hi2 := i₂.isLt
      rcases hmem i₁ hq1 with h1 | h1 <;> rcases hmem i₂ hq2 with h2 | h2 <;>
        exact hne (Fin.ext (by omega))

theorem computesClassical_swapRegisterCircuit (n : ℕ) :
    ComputesClassical (swapRegisterCircuit n)
      (fun w q => if h : q.val < n then w ⟨n + q.val, by omega⟩ else w ⟨q.val - n, by omega⟩) := by
  unfold swapRegisterCircuit
  let oneSwap : Fin n → Circuit (2 * n) := fun i =>
    let a : Fin (2 * n) := ⟨i.val, by omega⟩
    let b : Fin (2 * n) := ⟨n + i.val, by omega⟩
    have hab : a ≠ b := fin_ne'' (by dsimp [a, b]; omega)
    [cnotGate a b hab, cnotGate b a hab.symm, cnotGate a b hab]
  have hOne : ∀ i : Fin n, ComputesClassical (oneSwap i)
      (fun w q =>
        if q = ⟨i.val, by omega⟩ then w ⟨n + i.val, by omega⟩
        else if q = ⟨n + i.val, by omega⟩ then w ⟨i.val, by omega⟩
        else w q) := by
    intro i
    let a : Fin (2 * n) := ⟨i.val, by omega⟩
    let b : Fin (2 * n) := ⟨n + i.val, by omega⟩
    have hab : a ≠ b := fin_ne'' (by dsimp [a, b]; omega)
    have h1 := computesClassical_cnotGate a b hab
    have h2 := computesClassical_cnotGate b a hab.symm
    have h3 := computesClassical_cnotGate a b hab
    have hcomp := computesClassical_append (computesClassical_append h1 h2) h3
    rw [computesClassical_iff]; intro w
    have hact := hcomp.eval w
    change Circuit.eval (oneSwap i) (ket w) = _ at hact
    rw [hact]; congr 1; funext q
    simp only [Function.comp_apply]
    by_cases hqa : q = a
    · subst hqa; simp only [Function.update_of_ne hab, Function.update_self, a, b, ↓reduceIte]
      cases w ⟨i.val, by omega⟩ <;> cases w ⟨n + i.val, by omega⟩ <;> rfl
    · by_cases hqb : q = b
      · subst hqb
        simp only [Function.update_self, Function.update_of_ne hab.symm, Function.update_of_ne hab,
          ite_eq_right hab.symm, a, b, ↓reduceIte]
        cases w ⟨i.val, by omega⟩ <;> cases w ⟨n + i.val, by omega⟩ <;> rfl
      · simp only [Function.update_of_ne hqa, Function.update_of_ne hqb]
        rw [ite_eq_right hqa, ite_eq_right hqb]
  suffices hlist : ∀ (l : List (Fin n)), l.Nodup →
      ComputesClassical (l.flatMap oneSwap)
        (fun w q =>
          if h : q.val < n then
            if (⟨q.val, h⟩ : Fin n) ∈ l then w ⟨n + q.val, by omega⟩ else w q
          else
            if (⟨q.val - n, by have := q.isLt; omega⟩ : Fin n) ∈ l then
              w ⟨q.val - n, by omega⟩
            else w q) by
    rw [computesClassical_iff]; intro w
    rw [(hlist (List.finRange n) (List.nodup_finRange n)).eval w]
    congr 1; funext q
    by_cases h : q.val < n
    · simp [h, List.mem_finRange]
    · simp [h, List.mem_finRange]
  intro l hl
  induction l with
  | nil =>
    rw [computesClassical_iff]; intro w
    have : (fun q : Fin (2 * n) =>
        if h : q.val < n then
          if (⟨q.val, h⟩ : Fin n) ∈ ([] : List (Fin n)) then w ⟨n + q.val, by omega⟩ else w q
        else
          if (⟨q.val - n, by have := q.isLt; omega⟩ : Fin n) ∈ ([] : List (Fin n)) then
            w ⟨q.val - n, by omega⟩
          else w q) = w := by funext q; by_cases h : q.val < n <;> simp [h]
    rw [this]; exact computesClassical_nil.eval w
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    have hcomp := computesClassical_append (hOne a) (ih hl')
    rw [computesClassical_iff]; intro w
    rw [List.flatMap_cons, hcomp.eval w]; congr 1; funext q
    simp only [Function.comp_apply]
    have ha_lt := a.isLt
    by_cases hq : q.val < n
    · rw [dite_eq_left hq, dite_eq_left hq]
      by_cases hqa : (⟨q.val, hq⟩ : Fin n) = a
      · have hqval : q.val = a.val := congrArg (Fin.val (n := n)) hqa
        have hqeq : q = ⟨a.val, by omega⟩ := Fin.ext hqval
        rw [hqa, ite_eq_right ha, ite_eq_left List.mem_cons_self, ite_eq_left hqeq]
        congr 1; exact Fin.ext (by change n + a.val = n + q.val; omega)
      · have hne1 : q ≠ ⟨a.val, by omega⟩ :=
          fun h => hqa (Fin.ext (congrArg (Fin.val (n := 2 * n)) h))
        have hne2 : q ≠ ⟨n + a.val, by omega⟩ := fin_ne'' (by dsimp; omega)
        have hne3 : (⟨n + q.val, by omega⟩ : Fin (2 * n)) ≠ ⟨a.val, by omega⟩ :=
          fin_ne'' (by dsimp; omega)
        have hne4 : (⟨n + q.val, by omega⟩ : Fin (2 * n)) ≠ ⟨n + a.val, by omega⟩ :=
          fun h => hqa (Fin.ext (by
            have hv : n + q.val = n + a.val := congrArg (Fin.val (n := 2 * n)) h
            change q.val = a.val; omega))
        by_cases hm : (⟨q.val, hq⟩ : Fin n) ∈ l
        · simp [hm, List.mem_cons_of_mem a hm, hne3, hne4]
        · have hm' : ¬ (⟨q.val, hq⟩ : Fin n) ∈ a :: l :=
            fun h => (List.mem_cons.mp h).elim hqa hm
          simp [hm, hm', hne1, hne2]
    · rw [dite_eq_right hq, dite_eq_right hq]
      have hqlt := q.isLt
      by_cases hqa : (⟨q.val - n, by omega⟩ : Fin n) = a
      · have hqval : q.val - n = a.val := congrArg (Fin.val (n := n)) hqa
        have hqeq : q = ⟨n + a.val, by omega⟩ := Fin.ext (by dsimp; omega)
        have hne1 : q ≠ ⟨a.val, by omega⟩ := fin_ne'' (by dsimp; omega)
        rw [hqa, ite_eq_right ha, ite_eq_left List.mem_cons_self, ite_eq_right hne1,
          ite_eq_left hqeq]
        congr 1; exact Fin.ext (by dsimp; omega)
      · have hne1 : q ≠ ⟨a.val, by omega⟩ := fin_ne'' (by dsimp; omega)
        have hne2 : q ≠ ⟨n + a.val, by omega⟩ := fun h =>
          hqa (Fin.ext (by
            have hv : q.val = n + a.val := congrArg (Fin.val (n := 2 * n)) h
            change q.val - n = a.val; omega))
        have hne3 : (⟨q.val - n, by omega⟩ : Fin (2 * n)) ≠ ⟨a.val, by omega⟩ :=
          fun h => hqa (Fin.ext (by
            have hv : q.val - n = a.val := congrArg (Fin.val (n := 2 * n)) h; exact hv))
        have hne4 : (⟨q.val - n, by omega⟩ : Fin (2 * n)) ≠ ⟨n + a.val, by omega⟩ :=
          fin_ne'' (by dsimp; omega)
        by_cases hm : (⟨q.val - n, by omega⟩ : Fin n) ∈ l
        · simp [hm, List.mem_cons_of_mem a hm, hne3, hne4]
        · have hm' : ¬ (⟨q.val - n, by omega⟩ : Fin n) ∈ a :: l :=
            fun h => (List.mem_cons.mp h).elim hqa hm
          simp [hm, hm', hne1, hne2]

/-! ### Arithmetic helpers for `lupanovAncilla` -/

theorem lupanovAncilla_le_mul_div (r : ℕ) (hr : 1 ≤ r) :
    ((lupanovAncilla r + 5 : ℕ) : ℝ) ≤ 64 * ((2 : ℝ) ^ r / (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  rw [mul_div_assoc', le_div_iff₀ hr_pos]
  suffices hnat : (lupanovAncilla r + 5) * r ≤ 64 * 2 ^ r by
    exact_mod_cast hnat
  rw [lupanovAncilla_eq]
  have h1 : (4 * 2 ^ r / r) * r ≤ 4 * 2 ^ r := Nat.div_mul_le_self _ _
  have h2 : r * r * 2 ^ (r / 2) ≤ 50 * 2 ^ r := by
    by_cases hr18 : 18 ≤ r
    · have hhalf : ∀ k : ℕ, 9 ≤ k → (2 * k + 1) * (2 * k + 1) * 2 ^ k ≤ 2 ^ (2 * k) := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hk9 : 9 ≤ k
          · have hi := ih hk9
            have hpow1 : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by ring
            have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
            have hsq : (2 * (k + 1) + 1) * (2 * (k + 1) + 1) ≤
                2 * ((2 * k + 1) * (2 * k + 1)) := by nlinarith
            calc (2 * (k + 1) + 1) * (2 * (k + 1) + 1) * 2 ^ (k + 1)
                = (2 * (k + 1) + 1) * (2 * (k + 1) + 1) * (2 * 2 ^ k) := by rw [hpow2]
              _ ≤ 2 * ((2 * k + 1) * (2 * k + 1)) * (2 * 2 ^ k) :=
                  Nat.mul_le_mul_right _ hsq
              _ = 4 * ((2 * k + 1) * (2 * k + 1) * 2 ^ k) := by ring
              _ ≤ 4 * 2 ^ (2 * k) := Nat.mul_le_mul_left 4 hi
              _ = 2 ^ (2 * (k + 1)) := hpow1.symm
          · have hk8 : k = 8 := by omega
            subst hk8; norm_num
      have h9 : 9 ≤ r / 2 := by omega
      have hle : r ≤ 2 * (r / 2) + 1 := by omega
      have hpow : 2 ^ (2 * (r / 2)) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
      have hsq : r * r ≤ (2 * (r / 2) + 1) * (2 * (r / 2) + 1) := Nat.mul_le_mul hle hle
      have h3 := (Nat.mul_le_mul_right _ hsq).trans ((hhalf (r / 2) h9).trans hpow)
      omega
    · interval_cases r <;> norm_num
  have h3 : 5 * r ≤ 10 * 2 ^ r := by
    have : r < 2 ^ r := Nat.lt_two_pow_self; omega
  have h4 : (4 * 2 ^ r / r + r * 2 ^ (r / 2) + 5) * r =
      (4 * 2 ^ r / r) * r + r * r * 2 ^ (r / 2) + 5 * r := by ring
  omega

private theorem exists_max_lupanov_q (n B : ℕ) (hB1 : lupanovAncilla 1 ≤ B)
    (hBn : B < lupanovAncilla n) :
    ∃ q : ℕ, 1 ≤ q ∧ q < n ∧ lupanovAncilla q ≤ B ∧ B < lupanovAncilla (q + 1) := by
  have hex : ∃ q ∈ Finset.Icc 1 n, lupanovAncilla q ≤ B :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by
      by_contra h0
      have hn0 : n = 0 := by omega
      have hL0 : lupanovAncilla 0 = 0 := by rw [lupanovAncilla_eq]; norm_num
      rw [hn0, hL0] at hBn; omega⟩, hB1⟩
  let S := (Finset.Icc 1 n).filter fun q => lupanovAncilla q ≤ B
  have hSne : S.Nonempty := by
    rcases hex with ⟨q, hq, hle⟩; exact ⟨q, Finset.mem_filter.mpr ⟨hq, hle⟩⟩
  let q := S.max' hSne
  have hqmem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqmem.1).1
  have hqn : q ≤ n := (Finset.mem_Icc.mp hqmem.1).2
  have hqB : lupanovAncilla q ≤ B := hqmem.2
  have hqlt : q < n := by
    by_contra hge
    have hqn_eq : q = n := by omega
    rw [hqn_eq] at hqB; omega
  have hq1_gt : B < lupanovAncilla (q + 1) := by
    by_contra hle; push Not at hle
    have hmem' : q + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩
    have := Finset.le_max' S (q + 1) hmem'
    omega
  exact ⟨q, hq1, hqlt, hqB, hq1_gt⟩

theorem lupanovAncilla_ge_self (r : ℕ) : r ≤ lupanovAncilla r := by
  rw [lupanovAncilla_eq]
  have h1 : 1 ≤ 2 ^ (r / 2) := Nat.one_le_two_pow
  have h2 : r ≤ r * 2 ^ (r / 2) := Nat.le_mul_of_pos_right r (by omega)
  exact h2.trans (Nat.le_add_left _ _)

private theorem monomialBit_eq_true_iff_of_lt {n : ℕ} (x : Fin n → Bool) :
    ∀ (m : ℕ), m < 2 ^ n →
      (monomialBit n x m = true ↔ ∀ i : Fin n, m.testBit i.val = true → x i = true) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hm0 : m = 0
    · subst hm0; simp [monomialBit_zero]
    · let k := Nat.log 2 m
      have hk_lt : k < n := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hm
      have hpow_le : 2 ^ k ≤ m := Nat.pow_log_le_self 2 hm0
      have hlt_pow : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) m
      let r := m - 2 ^ k
      have hr_lt : r < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
      have hm_eq : m = 2 ^ k + r := by omega
      rw [hm_eq, monomialBit_two_pow_add hk_lt hr_lt x, Bool.and_eq_true,
        ih r (by omega) (lt_trans hr_lt (Nat.pow_lt_pow_right (by omega) hk_lt))]
      constructor
      · rintro ⟨hr_all, hxk⟩ i hi
        rw [testBit_two_pow_add hr_lt, Bool.or_eq_true, decide_eq_true_eq] at hi
        rcases hi with hik | hbit
        · have hi_eq : i = ⟨k, hk_lt⟩ := Fin.ext hik; rw [hi_eq]; exact hxk
        · exact hr_all i hbit
      · intro hall
        refine ⟨fun i hi => hall i ?_, hall ⟨k, hk_lt⟩ ?_⟩
        · rw [testBit_two_pow_add hr_lt, hi, Bool.or_true]
        · rw [testBit_two_pow_add hr_lt]; simp

/-! ### Lemma `lem:general_tradeoff_large_space` (`main.tex:331-341`) -/

/-- Single ANF term circuit for `lem_general_tradeoff_large_space`:
given `p + q = n`, `lupanovAncilla q + 2 ≤ m`, a prefix mask `S : Fin (2 ^ p)`, and a `q`-bit
function `fS`, toggles target wire `n` by `monomialBit p xPref S.val && fS xSuff` while restoring
all `m` clean ancillas (`n + 1 .. n + m`) to `false`. -/
private theorem exists_partial_term_circuit {n p q m : ℕ} (hpq : p + q = n) (hq1 : 1 ≤ q)
    (hm : lupanovAncilla q + 2 ≤ m) (S : Fin (2 ^ p)) (fS : (Fin q → Bool) → Bool)
    {C_L D_L : ℝ}
    (hLup : ∃ Cq : Circuit (q + 1 + lupanovAncilla q),
      Circuit.IsOver nctGateSet Cq ∧
      ImplementsBooleanOracle (fun y (_ : Fin 1) => fS y) Cq ∧
      (Cq.length : ℝ) ≤ C_L * ((2 : ℝ) ^ q / (q : ℝ)) ∧
      (circuitDepth Cq : ℝ) ≤ D_L * (q : ℝ)) :
    ∃ Cterm : Circuit (n + 1 + m),
      Circuit.IsOver nctGateSet Cterm ∧
      ImplementsBooleanOracle
        (fun x (_ : Fin 1) =>
          monomialBit p (fun i => x ⟨i.val, by omega⟩) S.val &&
            fS (fun j => x ⟨p + j.val, by omega⟩)) Cterm ∧
      (Cterm.length : ℝ) ≤ 320 * (p : ℝ) + 129 + 2 * C_L * ((2 : ℝ) ^ q / (q : ℝ)) ∧
      (circuitDepth Cterm : ℝ) ≤ 320 * (Nat.clog 2 (p + 2) : ℝ) + 129 + 2 * D_L * (q : ℝ) := by
  obtain ⟨Cq, hOverQ, hImplQ, hLenQ, hDepQ⟩ := hLup
  have hm3 : 3 ≤ m := by have := lupanovAncilla_ge_self q; omega
  let N := n + 1 + m
  let active : List (Fin p) := (List.finRange p).filter fun i => S.val.testBit i.val
  let k := active.length
  have hk_le : k ≤ p := (List.length_filter_le _ _).trans (by simp)
  obtain ⟨Ctof, hOverTof, hEvalTof, hLenTof, hDepTof⟩ := exists_toffoli_one_ancilla k
  let eTof : Fin (k + 2) ↪ Fin N :=
    finEmb (fun i =>
      if h1 : i.val < k then ⟨(active.get ⟨i.val, h1⟩).val, by
        have := (active.get ⟨i.val, h1⟩).isLt; omega⟩
      else if h2 : i.val = k then ⟨n + 1, by omega⟩
      else ⟨n + 2, by omega⟩) (by
      intro a b hab
      have hnd : active.Nodup := (List.nodup_finRange p).filter _
      by_cases ha1 : a.val < k <;> by_cases hb1 : b.val < k
      · simp only [ha1, hb1, ↓reduceDIte] at hab
        have hv : (active.get ⟨a.val, ha1⟩).val = (active.get ⟨b.val, hb1⟩).val :=
          congrArg (Fin.val (n := N)) hab
        have hidx := (List.nodup_iff_injective_get.mp hnd) (Fin.ext hv)
        exact Fin.ext (congrArg (Fin.val (n := k)) hidx)
      · simp only [ha1, hb1, ↓reduceDIte] at hab
        have ha_lt := (active.get ⟨a.val, ha1⟩).isLt
        split_ifs at hab <;>
          exact absurd (congrArg (Fin.val (n := N)) hab) (by dsimp; omega)
      · simp only [ha1, hb1, ↓reduceDIte] at hab
        have hb_lt := (active.get ⟨b.val, hb1⟩).isLt
        split_ifs at hab <;>
          exact absurd (congrArg (Fin.val (n := N)) hab) (by dsimp; omega)
      · simp only [ha1, hb1, ↓reduceDIte] at hab
        have ha_lt := a.isLt; have hb_lt := b.isLt
        split_ifs at hab <;>
          (have hv := congrArg (Fin.val (n := N)) hab; dsimp at hv; exact Fin.ext (by omega)))
  let eQ : Fin (q + 1 + lupanovAncilla q) ↪ Fin N :=
    finEmb (fun i =>
      if h1 : i.val < q then ⟨p + i.val, by omega⟩
      else if h2 : i.val = q then ⟨n + 2, by omega⟩
      else ⟨n + 3 + (i.val - (q + 1)), by have := i.isLt; omega⟩) (by
      intro a b hab
      split_ifs at hab <;>
        (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)))
  let C1 := Circuit.mapWires eTof Ctof
  let C2 := Circuit.mapWires eQ Cq
  let Ctrig : Circuit N :=
    [toffoliGate ⟨n + 1, by omega⟩ ⟨n + 2, by omega⟩ ⟨n, by omega⟩
      (fin_ne'' (by dsimp; omega)) (fin_ne'' (by dsimp; omega)) (fin_ne'' (by dsimp; omega))]
  let Cterm := C1 ++ C2 ++ Ctrig ++ C2.reverse ++ C1.reverse
  have hOver1 : Circuit.IsOver nctGateSet C1 := isOver_mapWires eTof hOverTof
  have hOver2 : Circuit.IsOver nctGateSet C2 := isOver_mapWires eQ hOverQ
  refine ⟨Cterm, isOver_append (isOver_append (isOver_append (isOver_append hOver1 hOver2)
      (isOver_toffoliGate _ _ _ _ _ _)) (isOver_reverse hOver2)) (isOver_reverse hOver1),
    ?_, ?_, ?_⟩
  · rw [implementsBooleanOracle_iff]; intro x t
    set w0 := padZero (n + 1) m (Fin.append x t)
    let xPref : Fin p → Bool := fun i => x ⟨i.val, by omega⟩
    let xSuff : Fin q → Bool := fun j => x ⟨p + j.val, by omega⟩
    let mBit := monomialBit p xPref S.val
    have heTof_k : eTof ⟨k, by omega⟩ = ⟨n + 1, by omega⟩ := by
      ext; dsimp only [eTof]; rw [finEmb_apply]; simp
    have heTof_k1 : eTof ⟨k + 1, by omega⟩ = ⟨n + 2, by omega⟩ := by
      ext; dsimp only [eTof]; rw [finEmb_apply]; simp
    have heTof_lt : ∀ i : Fin k, eTof ⟨i.val, by omega⟩ = ⟨(active.get i).val, by
        have := (active.get i).isLt; omega⟩ := fun i => by
      ext; dsimp only [eTof]; rw [finEmb_apply]; simp [i.isLt]
    have hEvalC1 : ∀ (u : Fin N → Bool),
        (∀ i : Fin p, u ⟨i.val, by omega⟩ = xPref i) →
        u ⟨n + 2, by omega⟩ = false →
        Circuit.eval C1 (ket u) =
          ket (Function.update u ⟨n + 1, by omega⟩ (xor (u ⟨n + 1, by omega⟩) mBit)) := by
      intro u hup hu2
      have hsub := hEvalTof (u ∘ eTof) (by simp only [Function.comp_apply, heTof_k1, hu2])
      rw [eval_mapWires_ket eTof Ctof u _ hsub]
      congr 1; funext r
      have hpref_eq : prefixAnd (u ∘ eTof) k (by omega) = mBit := by
        apply Bool.eq_iff_iff.mpr
        rw [prefixAnd_eq_true_iff]
        dsimp only [mBit]
        rw [monomialBit_eq_true_iff_of_lt xPref S.val S.isLt]
        constructor
        · intro h i hi
          have hmem : i ∈ active := List.mem_filter.mpr ⟨List.mem_finRange i, hi⟩
          obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem
          have h1 := h idx
          simp only [Function.comp_apply, heTof_lt idx, hidx, hup i] at h1
          exact h1
        · intro h idx
          have hmem := List.get_mem active idx
          have hbit : S.val.testBit (active.get idx).val = true := (List.mem_filter.mp hmem).2
          simp only [Function.comp_apply, heTof_lt idx, hup (active.get idx)]
          exact h (active.get idx) hbit
      by_cases hr : r = ⟨n + 1, by omega⟩
      · subst hr
        rw [← heTof_k, glue_apply_emb, Function.update_self, Function.update_self]
        simp only [Function.comp_apply, heTof_k, hpref_eq]
      · rw [Function.update_of_ne hr]
        by_cases hmem : ∃ i, eTof i = r
        · rcases hmem with ⟨i, rfl⟩
          have hne : i ≠ ⟨k, by omega⟩ := fun h => hr (by rw [h, heTof_k])
          rw [glue_apply_emb, Function.update_of_ne hne]; rfl
        · push Not at hmem; exact glue_of_not eTof _ u hmem
    have hEvalC2 : ∀ (u : Fin N → Bool),
        (∀ j : Fin q, u ⟨p + j.val, by omega⟩ = xSuff j) →
        (∀ a : Fin (lupanovAncilla q), u ⟨n + 3 + a.val, by have := a.isLt; omega⟩ = false) →
        Circuit.eval C2 (ket u) =
          ket (Function.update u ⟨n + 2, by omega⟩ (xor (u ⟨n + 2, by omega⟩) (fS xSuff))) := by
      intro u huS huA
      let t2 : Fin 1 → Bool := fun _ => u ⟨n + 2, by omega⟩
      have hcomp : u ∘ eQ = padZero (q + 1) (lupanovAncilla q) (Fin.append xSuff t2) := by
        funext i
        by_cases h1 : i.val < q
        · have hi : eQ i = ⟨p + i.val, by omega⟩ := by
            ext; dsimp only [eQ]; rw [finEmb_apply]; simp [h1]
          have hi' : i = ⟨i.val, by omega⟩ := rfl
          simp only [Function.comp_apply, hi]; conv_rhs => rw [hi']
          rw [huS ⟨i.val, h1⟩, padZero_append_in xSuff t2 ⟨i.val, h1⟩]
        · by_cases h2 : i.val = q
          · have hi : eQ i = ⟨n + 2, by omega⟩ := by
              ext; dsimp only [eQ]; rw [finEmb_apply]; simp [h2]
            have hi' : i = ⟨q + (0 : Fin 1).val, by omega⟩ := Fin.ext (by dsimp; omega)
            simp only [Function.comp_apply, hi]; conv_rhs => rw [hi']
            rw [padZero_append_out xSuff t2 0]
          · have hi : eQ i = ⟨n + 3 + (i.val - (q + 1)), by have := i.isLt; omega⟩ := by
              ext; dsimp only [eQ]; rw [finEmb_apply]; simp [h1, h2]
            have hi' : i = ⟨q + 1 + (i.val - (q + 1)), by have := i.isLt; omega⟩ :=
              Fin.ext (by dsimp; omega)
            simp only [Function.comp_apply, hi]; conv_rhs => rw [hi']
            rw [huA ⟨i.val - (q + 1), by have := i.isLt; omega⟩,
              padZero_append_anc xSuff t2 ⟨i.val - (q + 1), by have := i.isLt; omega⟩]
      have hsub := ((implementsBooleanOracle_iff _ _).mp hImplQ) xSuff t2
      rw [← hcomp] at hsub
      rw [eval_mapWires_ket eQ Cq u _ hsub]
      congr 1; funext r
      have heQ_q : eQ ⟨q, by omega⟩ = ⟨n + 2, by omega⟩ := by
        ext; dsimp only [eQ]; rw [finEmb_apply]; simp
      by_cases hr : r = ⟨n + 2, by omega⟩
      · subst hr
        rw [← heQ_q, glue_apply_emb, Function.update_self]
        have hq0 : (⟨q, by omega⟩ : Fin (q + 1 + lupanovAncilla q)) =
            ⟨q + (0 : Fin 1).val, by omega⟩ := Fin.ext (by simp)
        rw [hq0, padZero_append_out xSuff _ 0, ← hq0, heQ_q]
      · rw [Function.update_of_ne hr]
        by_cases hmem : ∃ i, eQ i = r
        · rcases hmem with ⟨i, rfl⟩
          rw [glue_apply_emb]
          have hne : i ≠ ⟨q, by omega⟩ := fun h => hr (by rw [h, heQ_q])
          have hval : i.val ≠ q := fun h => hne (Fin.ext h)
          by_cases h1 : i.val < q
          · have hi1 : eQ i = ⟨p + i.val, by omega⟩ := by
              ext; dsimp only [eQ]; rw [finEmb_apply]; simp [h1]
            have hi' : i = ⟨i.val, by omega⟩ := rfl
            rw [hi1, huS ⟨i.val, h1⟩]; conv_lhs => rw [hi']
            rw [padZero_append_in xSuff _ ⟨i.val, h1⟩]
          · have hi1 : eQ i = ⟨n + 3 + (i.val - (q + 1)), by have := i.isLt; omega⟩ := by
              ext; dsimp only [eQ]; rw [finEmb_apply]; simp [h1, hval]
            have hi' : i = ⟨q + 1 + (i.val - (q + 1)), by have := i.isLt; omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hi1, huA ⟨i.val - (q + 1), by have := i.isLt; omega⟩]
            conv_lhs => rw [hi']
            rw [padZero_append_anc xSuff _ ⟨i.val - (q + 1), by have := i.isLt; omega⟩]
        · push Not at hmem; exact glue_of_not eQ _ u hmem
    -- Run forward, trigger, then reverse!
    let t' : Fin 1 → Bool := fun _ => xor (t 0) (mBit && fS xSuff)
    set wFinal := padZero (n + 1) m (Fin.append x t')
    have hFwd : ∀ (t0 : Fin 1 → Bool),
        Circuit.eval (C1 ++ C2) (ket (padZero (n + 1) m (Fin.append x t0))) =
          ket (Function.update
            (Function.update (padZero (n + 1) m (Fin.append x t0)) ⟨n + 1, by omega⟩ mBit)
            ⟨n + 2, by omega⟩ (fS xSuff)) := by
      intro t0
      rw [Circuit.eval_append, hEvalC1 _ (fun i => padZero_append_in x t0 ⟨i.val, by omega⟩)
        (padZero_append_anc x t0 ⟨1, by omega⟩)]
      have h01 : padZero (n + 1) m (Fin.append x t0) ⟨n + 1, by omega⟩ = false :=
        padZero_append_anc x t0 ⟨0, by omega⟩
      rw [h01, Bool.false_xor]
      rw [hEvalC2 _ (fun j => by
          rw [Function.update_of_ne (fin_ne'' (by dsimp; omega))]
          exact padZero_append_in x t0 ⟨p + j.val, by omega⟩)
        (fun a => by
          rw [Function.update_of_ne (fin_ne'' (by dsimp; omega))]
          have ha2 : (⟨n + 3 + a.val, by have := a.isLt; omega⟩ : Fin N) =
              ⟨n + 1 + (2 + a.val), by have := a.isLt; omega⟩ := Fin.ext (by dsimp; omega)
          rw [ha2]
          exact padZero_append_anc x t0 ⟨2 + a.val, by have := a.isLt; omega⟩)]
      have h02 : padZero (n + 1) m (Fin.append x t0) ⟨n + 2, by omega⟩ = false := by
        have h : (⟨n + 2, by omega⟩ : Fin N) = ⟨n + 1 + (⟨1, by omega⟩ : Fin m).val, by omega⟩ :=
          Fin.ext rfl
        rw [h]; exact padZero_append_anc x t0 ⟨1, by omega⟩
      rw [Function.update_of_ne (fin_ne'' (by dsimp; omega)), h02, Bool.false_xor]
    have hCterm_eq : Cterm = (C1 ++ C2) ++ Ctrig ++ (C1 ++ C2).reverse := by
      simp [Cterm, List.append_assoc]
    rw [hCterm_eq, Circuit.eval_append, Circuit.eval_append, hFwd t,
      (computesClassical_toffoliGate (N := N) ⟨n + 1, by omega⟩ ⟨n + 2, by omega⟩ ⟨n, by omega⟩
        (fin_ne'' (by dsimp; omega)) (fin_ne'' (by dsimp; omega))
        (fin_ne'' (by dsimp; omega))).eval _]
    have hStateEq :
        Function.update
          (Function.update (Function.update (padZero (n + 1) m (Fin.append x t))
            ⟨n + 1, by omega⟩ mBit) ⟨n + 2, by omega⟩ (fS xSuff))
          ⟨n, by omega⟩
          (xor (Function.update (Function.update (padZero (n + 1) m (Fin.append x t))
            ⟨n + 1, by omega⟩ mBit) ⟨n + 2, by omega⟩ (fS xSuff) ⟨n, by omega⟩)
            (Function.update (Function.update (padZero (n + 1) m (Fin.append x t))
              ⟨n + 1, by omega⟩ mBit) ⟨n + 2, by omega⟩ (fS xSuff) ⟨n + 1, by omega⟩ &&
            Function.update (Function.update (padZero (n + 1) m (Fin.append x t))
              ⟨n + 1, by omega⟩ mBit) ⟨n + 2, by omega⟩ (fS xSuff) ⟨n + 2, by omega⟩)) =
        Function.update (Function.update wFinal ⟨n + 1, by omega⟩ mBit)
          ⟨n + 2, by omega⟩ (fS xSuff) := by
      have hne_2n : (⟨n + 2, by omega⟩ : Fin N) ≠ ⟨n, by omega⟩ := fin_ne'' (by dsimp; omega)
      have hne_1n : (⟨n + 1, by omega⟩ : Fin N) ≠ ⟨n, by omega⟩ := fin_ne'' (by dsimp; omega)
      have hne_12 : (⟨n + 1, by omega⟩ : Fin N) ≠ ⟨n + 2, by omega⟩ := fin_ne'' (by dsimp; omega)
      funext r
      by_cases hr2 : r = ⟨n + 2, by omega⟩
      · subst hr2; simp only [Function.update_of_ne hne_2n, Function.update_self]
      · by_cases hr1 : r = ⟨n + 1, by omega⟩
        · subst hr1
          simp only [Function.update_of_ne hne_1n, Function.update_of_ne hne_12,
            Function.update_self]
        · by_cases hrn : r = ⟨n, by omega⟩
          · subst hrn
            simp only [Function.update_self, Function.update_of_ne hne_2n.symm,
              Function.update_of_ne hne_1n.symm, Function.update_of_ne hne_12, wFinal]
            have hn0 : (⟨n, by omega⟩ : Fin N) = ⟨n + (0 : Fin 1).val, by omega⟩ :=
              Fin.ext (by simp)
            rw [hn0, padZero_append_out x t 0, padZero_append_out x t' 0]
          · simp only [Function.update_of_ne hrn, Function.update_of_ne hr2,
              Function.update_of_ne hr1, wFinal]
            by_cases hlt : r.val < n
            · rw [padZero_append_in x t ⟨r.val, hlt⟩, padZero_append_in x t' ⟨r.val, hlt⟩]
            · have hr' : r = ⟨n + 1 + (r.val - (n + 1)), by have := r.isLt; omega⟩ :=
                Fin.ext (by dsimp; have : r.val ≠ n := fun h => hrn (Fin.ext h); omega)
              rw [hr', padZero_append_anc x t ⟨r.val - (n + 1), by have := r.isLt; omega⟩,
                padZero_append_anc x t' ⟨r.val - (n + 1), by have := r.isLt; omega⟩]
    rw [hStateEq, ← hFwd t', eval_reverse_eval_of_isOver_nct (isOver_append hOver1 hOver2)]
    congr 1; funext r
    have ht_eq : (fun j : Fin 1 => xor (t j) (mBit && fS xSuff)) = t' := by
      funext j; fin_cases j; rfl
    rw [ht_eq]
  · have h1 : (C1.length : ℝ) ≤ 160 * (p : ℝ) + 64 := by
      have : C1.length ≤ 160 * p + 64 := by
        have := hLenTof; simp only [C1, Circuit.mapWires, List.length_map]; omega
      exact_mod_cast this
    have h2 : (C2.length : ℝ) ≤ C_L * ((2 : ℝ) ^ q / (q : ℝ)) := by
      simpa [C2, Circuit.mapWires] using hLenQ
    have hlen : (Cterm.length : ℝ) = 2 * C1.length + 2 * C2.length + 1 := by
      have : Cterm.length = 2 * C1.length + 2 * C2.length + 1 := by
        simp only [Cterm, Ctrig, List.length_append, List.length_reverse, List.length_singleton]
        omega
      exact_mod_cast this
    linarith
  · have h1 : (circuitDepth C1 : ℝ) ≤ 160 * (Nat.clog 2 (p + 2) : ℝ) + 64 := by
      have hclog : Nat.clog 2 (k + 2) ≤ Nat.clog 2 (p + 2) := Nat.clog_mono_right 2 (by omega)
      have : circuitDepth C1 ≤ 160 * Nat.clog 2 (p + 2) + 64 := by
        dsimp only [C1]; rw [circuitDepth_mapWires]; omega
      exact_mod_cast this
    have h2 : (circuitDepth C2 : ℝ) ≤ D_L * (q : ℝ) := by
      have : circuitDepth C2 = circuitDepth Cq := circuitDepth_mapWires eQ Cq
      rw [this]; exact hDepQ
    have hdep : (circuitDepth Cterm : ℝ) ≤ 2 * circuitDepth C1 + 2 * circuitDepth C2 + 1 := by
      have hr1 : circuitDepth C1.reverse = circuitDepth C1 :=
        circuitDepth_reverse C1 (arity_pos_of_isOver_nct hOver1)
      have hr2 : circuitDepth C2.reverse = circuitDepth C2 :=
        circuitDepth_reverse C2 (arity_pos_of_isOver_nct hOver2)
      have d1 := circuitDepth_append_le (C1 ++ C2 ++ Ctrig ++ C2.reverse) C1.reverse
      have d2 := circuitDepth_append_le (C1 ++ C2 ++ Ctrig) C2.reverse
      have d3 := circuitDepth_append_le (C1 ++ C2) Ctrig
      have d4 := circuitDepth_append_le C1 C2
      have dtr : circuitDepth Ctrig = 1 := circuitDepth_singleton _ (by simp)
      have : circuitDepth Cterm ≤ 2 * circuitDepth C1 + 2 * circuitDepth C2 + 1 := by
        dsimp only [Cterm]; omega
      exact_mod_cast this
    linarith

/-- Sequential XOR-folding of single-bit Boolean oracles over a finite index list. -/
theorem implementsBooleanOracle_fold_xor {n m K : ℕ}
    (gs : Fin K → (Fin n → Bool) → Bool)
    (Cs : Fin K → Circuit (n + 1 + m))
    (hImpl : ∀ i, ImplementsBooleanOracle (fun x (_ : Fin 1) => gs i x) (Cs i)) :
    ImplementsBooleanOracle (fun x (_ : Fin 1) => finXor fun i => gs i x)
      ((List.finRange K).flatMap Cs) := by
  rw [implementsBooleanOracle_iff]; intro x t
  suffices hpref : ∀ (r : ℕ) (hr : r ≤ K),
      Circuit.eval ((List.finRange r).flatMap fun i => Cs ⟨i.val, by omega⟩)
        (ket (padZero (n + 1) m (Fin.append x t))) =
        ket (padZero (n + 1) m (Fin.append x
          (fun j => xor (t j) (finXor fun i : Fin r => gs ⟨i.val, by omega⟩ x)))) by
    have hEq : (List.finRange K).flatMap Cs =
        (List.finRange K).flatMap fun i => Cs ⟨i.val, i.isLt⟩ := rfl
    rw [hEq, hpref K le_rfl]
  intro r hr
  induction r with
  | zero =>
    simp only [List.finRange_zero, List.flatMap_nil, Circuit.eval_nil, finXor_zero, Bool.xor_false]
  | succ r ih =>
    have hflat : ((List.finRange (r + 1)).flatMap fun i => Cs ⟨i.val, by omega⟩) =
        ((List.finRange r).flatMap fun i => Cs ⟨i.val, by omega⟩) ++ Cs ⟨r, by omega⟩ := by
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      congr 1; rw [List.flatMap_map]; rfl
    rw [hflat, Circuit.eval_append, ih (by omega),
      ((implementsBooleanOracle_iff _ _).mp (hImpl ⟨r, by omega⟩)) x _]
    congr 1; congr 1; congr 1; funext j
    rw [Bool.xor_assoc]
    congr 1
    apply boolZ2_injective
    rw [boolZ2_xor, boolZ2_finXor, boolZ2_finXor, Fin.sum_univ_castSucc]
    rfl

/-- **Lemma (`lem:general_tradeoff_large_space`, `main.tex:331-341`)**:
For any upper-bound constant `c_max > 0`, any Boolean function `f : (Fin n → Bool) → Bool`
(`n ≥ 2`) with `n ≤ m ≤ c_max · 2^n / n` clean ancillas can be implemented over `nctGateSet` in
`O(2^n / log₂ m)` size and `O(2^n / m)` depth. -/
theorem lem_general_tradeoff_large_space (c_max : ℝ) (hc : 0 < c_max) :
    ∃ C_s C_d : ℝ, 0 < C_s ∧ 0 < C_d ∧
      ∀ (n m : ℕ), 2 ≤ n → n ≤ m → (m : ℝ) ≤ c_max * ((2 : ℝ) ^ n / (n : ℝ)) →
        ∀ f : (Fin n → Bool) → Bool,
          ∃ C : Circuit (n + 1 + m),
            Circuit.IsOver nctGateSet C ∧
            ImplementsBooleanOracle (fun x (_ : Fin 1) => f x) C ∧
            (C.length : ℝ) ≤ C_s * ((2 : ℝ) ^ n / Real.logb 2 (m : ℝ)) ∧
            (circuitDepth C : ℝ) ≤ C_d * ((2 : ℝ) ^ n / (m : ℝ)) := by
  obtain ⟨C_L, D_L, hCL, hDL, hLup⟩ := thm_general_optimal_size
  obtain ⟨C_lim, D_lim, hClim, hDlim, hLim⟩ := thm_general_naive_limited
  let Lc : ℝ := 1 + max 0 (Real.logb 2 c_max)
  have hLc_pos : 0 < Lc := by positivity
  let C_A : ℝ := C_L * Lc
  let D_A : ℝ := D_L * c_max
  let C_sm : ℝ := C_lim * (20 + Lc)
  let D_sm : ℝ := D_lim * c_max * (2 : ℝ) ^ 20
  let C_B : ℝ := 8 * (320 * 128 + 129 + 2 * C_L)
  let D_B : ℝ := 128 * (320 * 10 + 129 + 2 * D_L)
  refine ⟨max (max C_A C_sm) C_B, max (max D_A D_sm) D_B,
    by positivity, by positivity, fun n m hn hnm hm_ub f => ?_⟩
  have hm_ge2 : 2 ≤ m := le_trans hn hnm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogm_ge1 : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hm_pos]; norm_num; exact_mod_cast hm_ge2
  have hlogm_pos : 0 < Real.logb 2 (m : ℝ) := lt_of_lt_of_le zero_lt_one hlogm_ge1
  have hlogm_le_n : Real.logb 2 (m : ℝ) ≤ Lc * (n : ℝ) := by
    have hm_le_pow : (m : ℝ) ≤ c_max * (2 : ℝ) ^ n := by
      refine hm_ub.trans (mul_le_mul_of_nonneg_left ?_ (le_of_lt hc))
      exact div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ n))
    calc Real.logb 2 (m : ℝ) ≤ Real.logb 2 (c_max * (2 : ℝ) ^ n) :=
          Real.logb_le_logb_of_le (by norm_num) hm_pos hm_le_pow
      _ = Real.logb 2 c_max + Real.logb 2 ((2 : ℝ) ^ n) :=
          Real.logb_mul (ne_of_gt hc) (by positivity)
      _ = Real.logb 2 c_max + (n : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ ≤ max 0 (Real.logb 2 c_max) * (n : ℝ) + (n : ℝ) := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          have h1 : Real.logb 2 c_max ≤ max 0 (Real.logb 2 c_max) * 1 := by simp
          have h2 : max 0 (Real.logb 2 c_max) * 1 ≤ max 0 (Real.logb 2 c_max) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hn1 (le_max_left _ _)
          linarith
      _ = Lc * (n : ℝ) := by dsimp only [Lc]; ring
  -- Case A: `lupanovAncilla n ≤ m` — invoke `thm_general_optimal_size` directly.
  by_cases hLupDirect : lupanovAncilla n ≤ m
  · obtain ⟨C0, hOver0, hImpl0, hLen0, hDep0⟩ := hLup n (by omega) f
    obtain ⟨C, hOver, hImpl, hLen, hDep⟩ :=
      implementsBooleanOracle_padAncilla hLupDirect hOver0 hImpl0
    refine ⟨C, hOver, hImpl, ?_, ?_⟩
    · rw [hLen]
      have hdiv : (2 : ℝ) ^ n / (n : ℝ) ≤ Lc * ((2 : ℝ) ^ n / Real.logb 2 (m : ℝ)) := by
        rw [mul_div_assoc', div_le_div_iff₀ hn_pos hlogm_pos]
        calc (2 : ℝ) ^ n * Real.logb 2 (m : ℝ) ≤ (2 : ℝ) ^ n * (Lc * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hlogm_le_n (by positivity)
          _ = Lc * (2 : ℝ) ^ n * (n : ℝ) := by ring
      have h1 : (C0.length : ℝ) ≤ C_A * ((2 : ℝ) ^ n / Real.logb 2 (m : ℝ)) := by
        calc (C0.length : ℝ) ≤ C_L * ((2 : ℝ) ^ n / (n : ℝ)) := hLen0
          _ ≤ C_L * (Lc * ((2 : ℝ) ^ n / Real.logb 2 (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hdiv (le_of_lt hCL)
          _ = C_A * ((2 : ℝ) ^ n / Real.logb 2 (m : ℝ)) := by dsimp only [C_A]; ring
      exact h1.trans (mul_le_mul_of_nonneg_right
        ((le_max_left C_A C_sm).trans (le_max_left _ _)) (by positivity))
    · rw [hDep]
      have hn_le : (n : ℝ) ≤ c_max * ((2 : ℝ) ^ n / (m : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hm_pos]
        have hm' : (m : ℝ) ≤ c_max * (2 : ℝ) ^ n / (n : ℝ) := by rwa [← mul_div_assoc']
        have := (le_div_iff₀ hn_pos).mp hm'
        linarith
      have h1 : (circuitDepth C0 : ℝ) ≤ D_A * ((2 : ℝ) ^ n / (m : ℝ)) := by
        calc (circuitDepth C0 : ℝ) ≤ D_L * (n : ℝ) := hDep0
          _ ≤ D_L * (c_max * ((2 : ℝ) ^ n / (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hn_le (le_of_lt hDL)
          _ = D_A * ((2 : ℝ) ^ n / (m : ℝ)) := by dsimp only [D_A]; ring
      exact h1.trans (mul_le_mul_of_nonneg_right
        ((le_max_left D_A D_sm).trans (le_max_left _ _)) (by positivity))
  -- Case Small: `n < 20`.
  · by_cases hn20 : n < 20
    · obtain ⟨C0, hOver0, hImpl0, hLen0, hDep0⟩ := hLim n f
      obtain ⟨C, hOver, hImpl, hLen, hDep⟩ :=
        implementsBooleanOracle_padAncilla hnm hOver0 hImpl0
      refine ⟨C, hOver, hImpl, ?_, ?_⟩
      · rw [hLen]
        have hlm : Real.logb 2 (m : ℝ) ≤ 20 + Lc := by
          have hm_lt : m < lupanovAncilla n := lt_of_not_ge hLupDirect
          have hmlt20 : (m : ℝ) < (2 : ℝ) ^ 20 := by
            have hnat : lupanovAncilla n < 2 ^ 20 := by
              rw [lupanovAncilla_eq]; interval_cases n <;> norm_num
            exact_mod_cast lt_trans hm_lt hnat
          have hlog20 : Real.logb 2 (m : ℝ) ≤ 20 := by
            rw [Real.logb_le_iff_le_rpow (by norm_num) hm_pos]; exact_mod_cast le_of_lt hmlt20
          linarith
        have h1 : C_lim * (2 : ℝ) ^ n ≤ C_sm * ((2 : ℝ) ^ n / Real.logb 2 (m : ℝ)) := by
          rw [mul_div_assoc', le_div_iff₀ hlogm_pos]
          calc C_lim * (2 : ℝ) ^ n * Real.logb 2 (m : ℝ)
              ≤ C_lim * (2 : ℝ) ^ n * (20 + Lc) :=
                mul_le_mul_of_nonneg_left hlm (by positivity)
            _ = C_sm * (2 : ℝ) ^ n := by dsimp only [C_sm]; ring
        exact hLen0.trans (h1.trans (mul_le_mul_of_nonneg_right
          ((le_max_right C_A C_sm).trans (le_max_left _ _)) (by positivity)))
      · rw [hDep]
        have h1 : D_lim * (2 : ℝ) ^ n ≤ D_sm * ((2 : ℝ) ^ n / (m : ℝ)) := by
          rw [mul_div_assoc', le_div_iff₀ hm_pos]
          have hm_le' : (m : ℝ) ≤ c_max * (2 : ℝ) ^ 20 := by
            refine hm_ub.trans (mul_le_mul_of_nonneg_left ?_ (le_of_lt hc))
            calc (2 : ℝ) ^ n / (n : ℝ) ≤ (2 : ℝ) ^ n :=
                  div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ n))
              _ ≤ (2 : ℝ) ^ 20 := by
                  exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : n ≤ 20)
          calc D_lim * (2 : ℝ) ^ n * (m : ℝ)
              ≤ D_lim * (2 : ℝ) ^ n * (c_max * (2 : ℝ) ^ 20) :=
                mul_le_mul_of_nonneg_left hm_le' (by positivity)
            _ = D_sm * (2 : ℝ) ^ n := by dsimp only [D_sm]; ring
        exact hDep0.trans (h1.trans (mul_le_mul_of_nonneg_right
          ((le_max_right D_A D_sm).trans (le_max_left _ _)) (by positivity)))
    -- Case B: `20 ≤ n` and `n ≤ m < lupanovAncilla n`.
    · have hm_lt : m < lupanovAncilla n := lt_of_not_ge hLupDirect
      have hB1 : lupanovAncilla 1 ≤ m - 2 := by
        have : lupanovAncilla 1 = 9 := by rw [lupanovAncilla_eq]; norm_num
        omega
      have hBn : m - 2 < lupanovAncilla n := by omega
      obtain ⟨q, hq1, hqn, hqB, hq1_gt⟩ := exists_max_lupanov_q n (m - 2) hB1 hBn
      let p := n - q
      have hpq : p + q = n := by omega
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      -- Key bound: `m ≤ 128 * (2^q / q)`.
      have hm_le_q : (m : ℝ) ≤ 128 * ((2 : ℝ) ^ q / (q : ℝ)) := by
        have hstep1 : (m : ℝ) ≤ ((lupanovAncilla (q + 1) + 5 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : m ≤ lupanovAncilla (q + 1) + 5)
        have hstep2 := lupanovAncilla_le_mul_div (q + 1) (by omega)
        have hstep3 : (2 : ℝ) ^ (q + 1) / ((q + 1 : ℕ) : ℝ) ≤ 2 * ((2 : ℝ) ^ q / (q : ℝ)) := by
          rw [pow_succ, mul_div_assoc', div_le_div_iff₀ (by positivity) hq_pos]
          have hqle : (q : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : q ≤ q + 1)
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) q]
        linarith
      -- Consequence 1: `log₂ m ≤ 8 * q` (since `m ≤ 128 * 2^q = 2^(q + 7)`).
      have hlogm_le_q : Real.logb 2 (m : ℝ) ≤ 8 * (q : ℝ) := by
        have hm_pow : (m : ℝ) ≤ (2 : ℝ) ^ (q + 7) := by
          have h1 : (2 : ℝ) ^ q / (q : ℝ) ≤ (2 : ℝ) ^ q :=
            div_le_self (by positivity) (by exact_mod_cast hq1)
          calc (m : ℝ) ≤ 128 * ((2 : ℝ) ^ q / (q : ℝ)) := hm_le_q
            _ ≤ 128 * (2 : ℝ) ^ q := mul_le_mul_of_nonneg_left h1 (by norm_num)
            _ = (2 : ℝ) ^ (q + 7) := by rw [pow_add]; norm_num; ring
        have h2 : Real.logb 2 (m : ℝ) ≤ (q + 7 : ℕ) := by
          rw [Real.logb_le_iff_le_rpow (by norm_num) hm_pos]; exact_mod_cast hm_pow
        have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        push_cast at h2; linarith
      -- Consequence 2: `p ≤ n ≤ m ≤ 128 * (2^q / q)` and `Nat.clog 2 (p + 2) ≤ 10 * q`.
      have hp_le_q : (p : ℝ) ≤ 128 * ((2 : ℝ) ^ q / (q : ℝ)) := by
        have hpn : (p : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : p ≤ m)
        exact hpn.trans hm_le_q
      have hclog_p : (Nat.clog 2 (p + 2) : ℝ) ≤ 10 * (q : ℝ) := by
        have h1 : p + 2 ≤ 2 ^ (q + 8) := by
          have hp2_le : (p + 2 : ℝ) ≤ (2 : ℝ) ^ (q + 8) := by
            have h1' : (2 : ℝ) ^ q / (q : ℝ) ≤ (2 : ℝ) ^ q :=
              div_le_self (by positivity) (by exact_mod_cast hq1)
            have h2q : (1 : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast Nat.one_le_two_pow (n := q)
            calc (p + 2 : ℝ) ≤ 128 * ((2 : ℝ) ^ q / (q : ℝ)) + 2 := by linarith
              _ ≤ 128 * (2 : ℝ) ^ q + 2 * (2 : ℝ) ^ q := by linarith
              _ ≤ 256 * (2 : ℝ) ^ q := by linarith
              _ = (2 : ℝ) ^ (q + 8) := by rw [pow_add]; norm_num; ring
          exact_mod_cast hp2_le
        have h2 : Nat.clog 2 (p + 2) ≤ q + 8 := (Nat.clog_le_iff_le_pow (by omega)).mpr h1
        have h2R : (Nat.clog 2 (p + 2) : ℝ) ≤ (q : ℝ) + 8 := by exact_mod_cast h2
        have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        linarith
      -- Consequence 3: `2^p * q ≤ 128 * (2^n / m)`.
      have h2p_mul_q : (2 : ℝ) ^ p * (q : ℝ) ≤ 128 * ((2 : ℝ) ^ n / (m : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hm_pos]
        have hmq : (m : ℝ) * (q : ℝ) ≤ 128 * (2 : ℝ) ^ q := by
          rwa [mul_div_assoc', le_div_iff₀ hq_pos] at hm_le_q
        calc (2 : ℝ) ^ p * (q : ℝ) * (m : ℝ) = (2 : ℝ) ^ p * ((m : ℝ) * (q : ℝ)) := by ring
          _ ≤ (2 : ℝ) ^ p * (128 * (2 : ℝ) ^ q) := mul_le_mul_of_nonneg_left hmq (by positivity)
          _ = 128 * ((2 : ℝ) ^ p * (2 : ℝ) ^ q) := by ring
          _ = 128 * (2 : ℝ) ^ n := by rw [← pow_add, hpq]
      -- Build the `2^p` term circuits via `exists_partial_term_circuit` and fold!
      let fS : Fin (2 ^ p) → (Fin q → Bool) → Bool := fun S y =>
        anfCoeffBit (fun xPref => f (fun i =>
          if hi : i.val < p then xPref ⟨i.val, hi⟩ else y ⟨i.val - p, by omega⟩)) S
      have hTerms : ∀ S : Fin (2 ^ p),
          ∃ Ct : Circuit (n + 1 + m),
            Circuit.IsOver nctGateSet Ct ∧
            ImplementsBooleanOracle
              (fun x (_ : Fin 1) =>
                monomialBit p (fun i => x ⟨i.val, by omega⟩) S.val &&
                  fS S (fun j => x ⟨p + j.val, by omega⟩)) Ct ∧
            (Ct.length : ℝ) ≤ 320 * (p : ℝ) + 129 + 2 * C_L * ((2 : ℝ) ^ q / (q : ℝ)) ∧
            (circuitDepth Ct : ℝ) ≤ 320 * (Nat.clog 2 (p + 2) : ℝ) + 129 + 2 * D_L * (q : ℝ) :=
        fun S => exists_partial_term_circuit hpq hq1 (by omega) S (fS S) (hLup q hq1 (fS S))
      choose Cs hOverS hImplS hLenS hDepS using hTerms
      let C := (List.finRange (2 ^ p)).flatMap Cs
      refine ⟨C, isOver_flatMap _ _ fun S _ => hOverS S, ?_, ?_, ?_⟩
      · have hfold := implementsBooleanOracle_fold_xor _ Cs hImplS
        rw [implementsBooleanOracle_iff] at hfold ⊢
        intro x t
        rw [hfold x t]
        congr 1; congr 1; congr 1; funext j
        congr 1
        let xPref : Fin p → Bool := fun i => x ⟨i.val, by omega⟩
        let xSuff : Fin q → Bool := fun j' => x ⟨p + j'.val, by omega⟩
        have hfx : f x = (fun xp => f (fun i =>
            if hi : i.val < p then xp ⟨i.val, hi⟩ else xSuff ⟨i.val - p, by omega⟩)) xPref := by
          congr 1; funext i; by_cases hi : i.val < p
          · simp [hi, xPref]
          · simp only [hi, ↓reduceDIte, xSuff]; congr 1; ext; dsimp; omega
        rw [hfx]
        dsimp only
        rw [eq_general_polynomial (fun xp => f (fun i =>
          if hi : i.val < p then xp ⟨i.val, hi⟩ else xSuff ⟨i.val - p, by omega⟩)) xPref]
        congr 1; funext S; exact Bool.and_comm _ _
      · have hsum : (C.length : ℝ) ≤ (2 : ℝ) ^ p *
            (320 * (p : ℝ) + 129 + 2 * C_L * ((2 : ℝ) ^ q / (q : ℝ))) := by
          have h1 : (C.length : ℝ) =
              ∑ S : Fin (2 ^ p), ((Cs S).length : ℝ) := by
            dsimp only [C]; rw [List.length_flatMap, Nat.cast_list_sum, List.map_map]
            rw [← Fin.sum_univ_def]; rfl
          rw [h1]
          calc ∑ S : Fin (2 ^ p), ((Cs S).length : ℝ)
              ≤ ∑ _S : Fin (2 ^ p), (320 * (p : ℝ) + 129 + 2 * C_L * ((2 : ℝ) ^ q / (q : ℝ))) :=
                Finset.sum_le_sum fun S _ => hLenS S
            _ = (2 : ℝ) ^ p * (320 * (p : ℝ) + 129 + 2 * C_L * ((2 : ℝ) ^ q / (q : ℝ))) := by
                simp; ring
        have h1_le_div : (1 : ℝ) ≤ (2 : ℝ) ^ q / (q : ℝ) := by
          rw [le_div_iff₀ hq_pos, one_mul]
          exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := q))
        have hper : 320 * (p : ℝ) + 129 + 2 * C_L * ((2 : ℝ) ^ q / (q : ℝ)) ≤
            (320 * 128 + 129 + 2 * C_L) * ((2 : ℝ) ^ q / (q : ℝ)) := by nlinarith
        have htot : (C.length : ℝ) ≤
            (320 * 128 + 129 + 2 * C_L) * ((2 : ℝ) ^ n / (q : ℝ)) := by
          calc (C.length : ℝ)
              ≤ (2 : ℝ) ^ p * ((320 * 128 + 129 + 2 * C_L) * ((2 : ℝ) ^ q / (q : ℝ))) :=
                hsum.trans (mul_le_mul_of_nonneg_left hper (by positivity))
            _ = (320 * 128 + 129 + 2 * C_L) * (((2 : ℝ) ^ p * (2 : ℝ) ^ q) / (q : ℝ)) := by ring
            _ = (320 * 128 + 129 + 2 * C_L) * ((2 : ℝ) ^ n / (q : ℝ)) := by rw [← pow_add, hpq]
        have hq_log : (2 : ℝ) ^ n / (q : ℝ) ≤ 8 * ((2 : ℝ) ^ n / Real.logb 2 (m : ℝ)) := by
          rw [mul_div_assoc', div_le_div_iff₀ hq_pos hlogm_pos]
          calc (2 : ℝ) ^ n * Real.logb 2 (m : ℝ) ≤ (2 : ℝ) ^ n * (8 * (q : ℝ)) :=
                mul_le_mul_of_nonneg_left hlogm_le_q (by positivity)
            _ = 8 * (2 : ℝ) ^ n * (q : ℝ) := by ring
        have hbound : (C.length : ℝ) ≤
            C_B * ((2 : ℝ) ^ n / Real.logb 2 (m : ℝ)) := by
          calc (C.length : ℝ) ≤ (320 * 128 + 129 + 2 * C_L) * ((2 : ℝ) ^ n / (q : ℝ)) := htot
            _ ≤ (320 * 128 + 129 + 2 * C_L) * (8 * ((2 : ℝ) ^ n / Real.logb 2 (m : ℝ))) :=
                mul_le_mul_of_nonneg_left hq_log (by positivity)
            _ = C_B * ((2 : ℝ) ^ n / Real.logb 2 (m : ℝ)) := by dsimp only [C_B]; ring
        exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      · have hsum : (circuitDepth C : ℝ) ≤ (2 : ℝ) ^ p *
            (320 * (Nat.clog 2 (p + 2) : ℝ) + 129 + 2 * D_L * (q : ℝ)) := by
          have h1 : (circuitDepth C : ℝ) ≤ ∑ S : Fin (2 ^ p), (circuitDepth (Cs S) : ℝ) := by
            have hd := circuitDepth_flatMap_le_sum (List.finRange (2 ^ p)) Cs
            have hR : (circuitDepth C : ℝ) ≤
                (((List.finRange (2 ^ p)).map fun S => circuitDepth (Cs S)).sum : ℕ) := by
              exact_mod_cast hd
            rw [Nat.cast_list_sum, List.map_map, ← Fin.sum_univ_def] at hR
            exact hR
          calc (circuitDepth C : ℝ) ≤ ∑ S : Fin (2 ^ p), (circuitDepth (Cs S) : ℝ) := h1
            _ ≤ ∑ _S : Fin (2 ^ p),
                  (320 * (Nat.clog 2 (p + 2) : ℝ) + 129 + 2 * D_L * (q : ℝ)) :=
                Finset.sum_le_sum fun S _ => hDepS S
            _ = (2 : ℝ) ^ p * (320 * (Nat.clog 2 (p + 2) : ℝ) + 129 + 2 * D_L * (q : ℝ)) := by
                simp; ring
        have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        have hper : 320 * (Nat.clog 2 (p + 2) : ℝ) + 129 + 2 * D_L * (q : ℝ) ≤
            (320 * 10 + 129 + 2 * D_L) * (q : ℝ) := by nlinarith
        have htot : (circuitDepth C : ℝ) ≤ D_B * ((2 : ℝ) ^ n / (m : ℝ)) := by
          calc (circuitDepth C : ℝ)
              ≤ (2 : ℝ) ^ p * ((320 * 10 + 129 + 2 * D_L) * (q : ℝ)) :=
                hsum.trans (mul_le_mul_of_nonneg_left hper (by positivity))
            _ = (320 * 10 + 129 + 2 * D_L) * ((2 : ℝ) ^ p * (q : ℝ)) := by ring
            _ ≤ (320 * 10 + 129 + 2 * D_L) * (128 * ((2 : ℝ) ^ n / (m : ℝ))) :=
                mul_le_mul_of_nonneg_left h2p_mul_q (by positivity)
            _ = D_B * ((2 : ℝ) ^ n / (m : ℝ)) := by dsimp only [D_B]; ring
        exact htot.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))


end Papers.arxiv_2607_28402
