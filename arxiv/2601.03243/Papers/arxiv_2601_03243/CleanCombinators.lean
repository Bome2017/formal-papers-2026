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

public import Papers.arxiv_2601_03243.Gadgets
public import Papers.arxiv_2601_03243.NekomataParity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clean Quantum Circuit Combinators

Reusable clean-circuit combinators over `QACGateSet` (disjunction over a clean family via fanout,
output negation, input negation, pairwise conjunction, and composition with disjoint `OR` buckets),
supporting `SymmetricAC0.lean` (`arXiv:2601.03243`, §3.2).

## Main results

* `Papers.arxiv_2601_03243.clean_or_of_clean_family`: clean disjunction of `L` clean circuits
  using a single clean fanout of degree `L - 1`.
* `Papers.arxiv_2601_03243.clean_not_output`: clean output negation.
* `Papers.arxiv_2601_03243.clean_neg_inputs`: clean input negation.
* `Papers.arxiv_2601_03243.clean_and_two`: clean conjunction of two clean circuits.
* `Papers.arxiv_2601_03243.clean_compose_disjoint_or`: clean composition with disjoint `OR`
  buckets.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Quantum Cslib.BitString Finset

/-- Helper: `concat (A ++ B)` evaluates sequentially. -/
private theorem concat_append_eval {N : ℕ} (A B : List (LayeredCircuit N)) (ψ : Qubits N) :
    (LayeredCircuit.concat (A ++ B)).eval ψ =
      (LayeredCircuit.concat B).eval ((LayeredCircuit.concat A).eval ψ) := by
  induction A generalizing ψ with
  | nil => simp
  | cons a A ih => simp [ih]

/-- Clean disjunction of a family of `L` cleanly computed functions `g : Fin L → BitString n → Bool`
using a clean fanout circuit `F` of degree `L - 1`. -/
theorem clean_or_of_clean_family {n L aF : ℕ}
    {g : Fin L → BitString n → Bool} {a : Fin L → ℕ}
    (C : ∀ j : Fin L, LayeredCircuit (n + a j + 1))
    (hCB : ∀ j, (C j).IsOver QACGateSet)
    (hCclean : ∀ j, CleanComputes (C j) (g j))
    (F : LayeredCircuit ((L - 1) + 1 + aF)) (hFB : F.IsOver QACGateSet)
    (hFclean : CleanFanout F) :
    ∃ (aTot : ℕ) (Ctop : LayeredCircuit (n + aTot + 1)),
      Ctop.IsOver QACGateSet ∧
      Ctop.depth ≤ 2 * (F.depth + Finset.univ.sup (fun j : Fin L => (C j).depth)) + 3 ∧
      Ctop.gateCount ≤ 2 * (n * F.gateCount + ∑ j : Fin L, (C j).gateCount) + 2 * L + 3 ∧
      aTot = n * (L - 1) + n * aF + (∑ j : Fin L, a j) + L ∧
      CleanComputes Ctop (fun x => decide (∃ j : Fin L, g j x = true)) := by
  by_cases hL0 : L = 0
  · subst hL0
    refine ⟨n * aF, LayeredCircuit.empty (n + n * aF + 1), LayeredCircuit.isOver_empty _, by simp,
      by simp, by simp, ?_⟩
    rw [cleanComputes_iff]; intro x b
    simp [LayeredCircuit.run_eq_eval_ket]
  have hL : 1 ≤ L := Nat.pos_of_ne_zero hL0
  let aOff (k : ℕ) : ℕ := ((List.finRange L).take k).foldr (fun j acc => a j + acc) 0
  let aSum : ℕ := aOff L
  have haOff_succ : ∀ j : Fin L, aOff (j.1 + 1) = aOff j.1 + a j := by
    intro j
    have hlt : j.1 < (List.finRange L).length := by simp [j.2]
    dsimp only [aOff]
    rw [List.take_succ_eq_append_getElem hlt, List.foldr_append]
    have hfold : ∀ (xs : List (Fin L)) (v : ℕ),
        xs.foldr (fun l acc => a l + acc) v = xs.foldr (fun l acc => a l + acc) 0 + v := by
      intro xs v; induction xs with
      | nil => simp
      | cons x xs ih => simp [ih]; omega
    simp only [List.foldr_cons, List.foldr_nil, add_zero, List.getElem_finRange]
    exact hfold _ _
  have haOff_mono : ∀ {i j : ℕ}, i ≤ j → aOff i ≤ aOff j := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | @step m _ ih =>
      by_cases hmL : m < L
      · have hs := haOff_succ ⟨m, hmL⟩
        change aOff (m + 1) = aOff m + a ⟨m, hmL⟩ at hs
        linarith
      · have h1 : (List.finRange L).length ≤ m := by rw [List.length_finRange]; omega
        have h2 : (List.finRange L).length ≤ m + 1 := by rw [List.length_finRange]; omega
        have heq : aOff (m + 1) = aOff m := by
          dsimp only [aOff]
          rw [List.take_of_length_le h2, List.take_of_length_le h1]
        linarith
  have haSum_eq : aSum = ∑ j : Fin L, a j := by
    have hgen : ∀ m (hm : m ≤ L),
        aOff m = ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.1 < m), a j := by
      intro m hm; induction m with
      | zero => simp [aOff]
      | succ m ihm =>
        rw [haOff_succ ⟨m, hm⟩, ihm (by omega)]
        have hfilt : Finset.univ.filter (fun j : Fin L => j.1 < m + 1) =
            insert ⟨m, hm⟩ (Finset.univ.filter fun j : Fin L => j.1 < m) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_insert (by simp), add_comm]
    have h := hgen L le_rfl
    have hall : Finset.univ.filter (fun j : Fin L => j.1 < L) = Finset.univ := by ext j; simp
    rwa [hall] at h
  let aTot : ℕ := n * (L - 1) + n * aF + aSum + L
  let N : ℕ := n + aTot + 1
  have hmul_lt : ∀ {a b c d : ℕ}, a < b → c < d → a * d + c < b * d := fun {a b c d} hab hcd => by
    have h1 := Nat.mul_le_mul_right d (show a + 1 ≤ b by omega)
    rw [add_mul, one_mul] at h1; omega
  let copyPos (j : Fin L) (i : Fin n) : Fin N :=
    if hj : j.1 = 0 then ⟨i.1, by dsimp only [N, aTot]; omega⟩
    else ⟨n + (j.1 - 1) * n + i.1, by
      have h1 := hmul_lt (by omega : j.1 - 1 < L - 1) i.2
      rw [mul_comm (L - 1) n] at h1; dsimp only [N, aTot]; omega⟩
  let eFan (i : Fin n) : Fin ((L - 1) + 1 + aF) ↪ Fin N :=
    ⟨fun s =>
      if h0 : s.1 = 0 then ⟨i.1, by dsimp only [N, aTot]; omega⟩
      else if h1 : s.1 < L then ⟨n + (s.1 - 1) * n + i.1, by
        have h2 := hmul_lt (by omega : s.1 - 1 < L - 1) i.2
        rw [mul_comm (L - 1) n] at h2; dsimp only [N, aTot]; omega⟩
      else ⟨n + n * (L - 1) + i.1 * aF + (s.1 - L), by
        have h2 := hmul_lt i.2 (by omega : s.1 - L < aF)
        dsimp only [N, aTot]; omega⟩,
     fun x1 x2 h => by
      have hv := congrArg Fin.val h; dsimp only at hv
      have hn : 0 < n := Nat.zero_lt_of_lt i.2
      by_cases ha0 : x1.1 = 0 <;> by_cases hb0 : x2.1 = 0
      · exact Fin.ext (by omega)
      · simp only [ha0, hb0, ↓reduceDIte] at hv
        by_cases hb1 : x2.1 < L <;> simp only [hb1, ↓reduceDIte] at hv <;> omega
      · simp only [ha0, hb0, ↓reduceDIte] at hv
        by_cases ha1 : x1.1 < L <;> simp only [ha1, ↓reduceDIte] at hv <;> omega
      · simp only [ha0, hb0, ↓reduceDIte] at hv
        by_cases ha1 : x1.1 < L <;> by_cases hb1 : x2.1 < L
        · simp only [ha1, hb1, ↓reduceDIte] at hv
          have heq' : n * (x1.1 - 1) + i.1 = n * (x2.1 - 1) + i.1 := by
            have h0 : (x1.1 - 1) * n + i.1 = (x2.1 - 1) * n + i.1 := by omega
            rw [mul_comm _ n, mul_comm _ n] at h0; exact h0
          have hq := congrArg (· / n) heq'
          rw [Nat.mul_add_div hn, Nat.mul_add_div hn, Nat.div_eq_of_lt i.2] at hq
          exact Fin.ext (by omega)
        · simp only [ha1, hb1, ↓reduceDIte] at hv
          have h2 := hmul_lt (by omega : x1.1 - 1 < L - 1) i.2
          rw [mul_comm (L - 1) n] at h2; omega
        · simp only [ha1, hb1, ↓reduceDIte] at hv
          have h2 := hmul_lt (by omega : x2.1 - 1 < L - 1) i.2
          rw [mul_comm (L - 1) n] at h2; omega
        · simp only [ha1, hb1, ↓reduceDIte] at hv
          exact Fin.ext (by omega)⟩
  let eChild (j : Fin L) : Fin (n + a j + 1) ↪ Fin N :=
    ⟨fun s =>
      if h1 : s.1 < n then copyPos j ⟨s.1, h1⟩
      else if h2 : s.1 < n + a j then ⟨n + n * (L - 1) + n * aF + aOff j.1 + (s.1 - n), by
        have hle := haOff_mono j.2; rw [haOff_succ j] at hle
        dsimp only [N, aTot]; omega⟩
      else ⟨n + n * (L - 1) + n * aF + aSum + j.1, by dsimp only [N, aTot]; omega⟩,
     fun x1 x2 h => by
      have hv := congrArg Fin.val h; dsimp only at hv
      have hle := haOff_mono j.2; rw [haOff_succ j] at hle
      by_cases ha1 : x1.1 < n <;> by_cases hb1 : x2.1 < n
      · simp only [ha1, hb1, ↓reduceDIte, copyPos] at hv
        by_cases hj0 : j.1 = 0 <;> simp only [hj0, ↓reduceDIte] at hv <;> exact Fin.ext (by omega)
      · simp only [ha1, hb1, ↓reduceDIte, copyPos] at hv
        by_cases hj0 : j.1 = 0
        · simp only [hj0, ↓reduceDIte] at hv
          by_cases hb2 : x2.1 < n + a j <;> simp only [hb2, ↓reduceDIte] at hv <;> omega
        · simp only [hj0, ↓reduceDIte] at hv
          have hlt : n + (j.1 - 1) * n + x1.1 < n + n * (L - 1) := by
            have h2 := hmul_lt (by omega : j.1 - 1 < L - 1) ha1
            rw [mul_comm (L - 1) n] at h2; omega
          by_cases hb2 : x2.1 < n + a j <;> simp only [hb2, ↓reduceDIte] at hv <;> omega
      · simp only [ha1, hb1, ↓reduceDIte, copyPos] at hv
        by_cases hj0 : j.1 = 0
        · simp only [hj0, ↓reduceDIte] at hv
          by_cases ha2 : x1.1 < n + a j <;> simp only [ha2, ↓reduceDIte] at hv <;> omega
        · simp only [hj0, ↓reduceDIte] at hv
          have hlt : n + (j.1 - 1) * n + x2.1 < n + n * (L - 1) := by
            have h2 := hmul_lt (by omega : j.1 - 1 < L - 1) hb1
            rw [mul_comm (L - 1) n] at h2; omega
          by_cases ha2 : x1.1 < n + a j <;> simp only [ha2, ↓reduceDIte] at hv <;> omega
      · simp only [ha1, hb1, ↓reduceDIte] at hv
        by_cases ha2 : x1.1 < n + a j <;> by_cases hb2 : x2.1 < n + a j <;>
          simp only [ha2, hb2, ↓reduceDIte] at hv
        · exact Fin.ext (by omega)
        · omega
        · omega
        · exact Fin.ext (by omega)⟩
  let eOR : Fin (L + 1) ↪ Fin N :=
    ⟨fun s =>
      if hs : s.1 < L then ⟨n + n * (L - 1) + n * aF + aSum + s.1, by dsimp only [N, aTot]; omega⟩
      else Fin.last (n + aTot),
     fun x1 x2 h => by
      have hv := congrArg Fin.val h; dsimp only at hv
      by_cases h1 : x1.1 < L <;> by_cases h2 : x2.1 < L <;> simp only [h1, h2, ↓reduceDIte] at hv
      · exact Fin.ext (by omega)
      · simp only [Fin.val_last] at hv; dsimp only [aTot] at hv; omega
      · simp only [Fin.val_last] at hv; dsimp only [aTot] at hv; omega
      · exact Fin.ext (by omega)⟩
  have heFan_apply : ∀ (i : Fin n) (s : Fin ((L - 1) + 1 + aF)),
      eFan i s =
        if h0 : s.1 = 0 then ⟨i.1, by dsimp only [N, aTot]; omega⟩
        else if h1 : s.1 < L then ⟨n + (s.1 - 1) * n + i.1, by
          have h2 := hmul_lt (by omega : s.1 - 1 < L - 1) i.2
          rw [mul_comm (L - 1) n] at h2; dsimp only [N, aTot]; omega⟩
        else ⟨n + n * (L - 1) + i.1 * aF + (s.1 - L), by
          have h2 := hmul_lt i.2 (by omega : s.1 - L < aF)
          dsimp only [N, aTot]; omega⟩ := fun _ _ => rfl
  have heChild_apply : ∀ (j : Fin L) (s : Fin (n + a j + 1)), eChild j s =
      if h1 : s.1 < n then copyPos j ⟨s.1, h1⟩
      else if h2 : s.1 < n + a j then
        ⟨n + n * (L - 1) + n * aF + aOff j.1 + (s.1 - n), by
          have hle := haOff_mono j.2; rw [haOff_succ j] at hle
          dsimp only [N, aTot]; omega⟩
      else ⟨n + n * (L - 1) + n * aF + aSum + j.1, by dsimp only [N, aTot]; omega⟩ :=
    fun _ _ => rfl
  have hFan_disj : ((List.finRange n).map fun i => F.mapWires (eFan i)).Pairwise
      (fun C₁ C₂ => ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂) := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange n).imp fun {i₁ i₂} hi =>
      LayeredCircuit.disjoint_mapWires_of_disjoint (fun x1 x2 heq => by
        have hv := congrArg Fin.val heq
        rw [heFan_apply, heFan_apply] at hv
        by_cases ha0 : x1.1 = 0 <;> by_cases hb0 : x2.1 = 0
        · rw [dite_eq_left ha0, dite_eq_left hb0] at hv; exact hi (Fin.ext hv)
        · rw [dite_eq_left ha0, dite_eq_right hb0] at hv
          by_cases hb1 : x2.1 < L
          · rw [dite_eq_left hb1] at hv; dsimp only at hv; omega
          · rw [dite_eq_right hb1] at hv; dsimp only at hv; omega
        · rw [dite_eq_right ha0, dite_eq_left hb0] at hv
          by_cases ha1 : x1.1 < L
          · rw [dite_eq_left ha1] at hv; dsimp only at hv; omega
          · rw [dite_eq_right ha1] at hv; dsimp only at hv; omega
        · rw [dite_eq_right ha0, dite_eq_right hb0] at hv
          by_cases ha1 : x1.1 < L <;> by_cases hb1 : x2.1 < L
          · rw [dite_eq_left ha1, dite_eq_left hb1] at hv; dsimp only at hv
            have hmod := congrArg (· % n)
              (show (x1.1 - 1) * n + i₁.1 = (x2.1 - 1) * n + i₂.1 by omega)
            rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
              Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i₂.2] at hmod
            exact hi (Fin.ext hmod)
          · rw [dite_eq_left ha1, dite_eq_right hb1] at hv; dsimp only at hv
            have h1 : (x1.1 - 1 + 1) * n ≤ (L - 1) * n := Nat.mul_le_mul_right n (by omega)
            rw [add_mul, one_mul, mul_comm (L - 1) n] at h1
            omega
          · rw [dite_eq_right ha1, dite_eq_left hb1] at hv; dsimp only at hv
            have h1 : (x2.1 - 1 + 1) * n ≤ (L - 1) * n := Nat.mul_le_mul_right n (by omega)
            rw [add_mul, one_mul, mul_comm (L - 1) n] at h1
            omega
          · rw [dite_eq_right ha1, dite_eq_right hb1] at hv; dsimp only at hv
            have ha' : x1.1 - L < aF := by omega
            have hb' : x2.1 - L < aF := by omega
            have haF_pos : 0 < aF := by omega
            have heq' : aF * i₁.1 + (x1.1 - L) = aF * i₂.1 + (x2.1 - L) := by
              have h0 : i₁.1 * aF + (x1.1 - L) = i₂.1 * aF + (x2.1 - L) := by omega
              rw [mul_comm i₁.1 aF, mul_comm i₂.1 aF] at h0
              exact h0
            have hq := congrArg (· / aF) heq'
            rw [Nat.mul_add_div haF_pos, Nat.mul_add_div haF_pos,
              Nat.div_eq_of_lt ha', Nat.div_eq_of_lt hb'] at hq
            exact hi (Fin.ext (by omega))) _ _
  have hCh_disj : ((List.finRange L).map fun j => (C j).mapWires (eChild j)).Pairwise
      (fun C₁ C₂ => ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂) := by
    rw [List.pairwise_map]
    have hlt_pw : (List.finRange L).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i₁ i₂ h₁ h₂ hlt; simp [Fin.lt_def, hlt]
    exact hlt_pw.imp fun {j₁ j₂} hj =>
      LayeredCircuit.disjoint_mapWires_of_disjoint (fun x1 x2 heq => by
        have hv := congrArg Fin.val heq
        rw [heChild_apply, heChild_apply] at hv
        have hjlt : j₁.1 < j₂.1 := hj
        have hle1 := haOff_mono j₁.2; rw [haOff_succ j₁] at hle1
        have hle2 := haOff_mono j₂.2; rw [haOff_succ j₂] at hle2
        have hlt12 : aOff (j₁.1 + 1) ≤ aOff j₂.1 := haOff_mono (by omega)
        rw [haOff_succ j₁] at hlt12
        by_cases ha1 : x1.1 < n <;> by_cases hb1 : x2.1 < n
        · rw [dite_eq_left ha1, dite_eq_left hb1] at hv
          dsimp only [copyPos] at hv
          have hn : 0 < n := by omega
          by_cases h1 : j₁.1 = 0 <;> by_cases h2 : j₂.1 = 0
          · omega
          · rw [dite_eq_left h1, dite_eq_right h2] at hv; dsimp at hv; omega
          · rw [dite_eq_right h1, dite_eq_left h2] at hv; dsimp at hv; omega
          · rw [dite_eq_right h1, dite_eq_right h2] at hv; dsimp at hv
            have heq' : n * (j₁.1 - 1) + x1.1 = n * (j₂.1 - 1) + x2.1 := by
              have h0 : (j₁.1 - 1) * n + x1.1 = (j₂.1 - 1) * n + x2.1 := by omega
              rw [mul_comm _ n, mul_comm _ n] at h0
              exact h0
            have hq := congrArg (· / n) heq'
            rw [Nat.mul_add_div hn, Nat.mul_add_div hn,
              Nat.div_eq_of_lt ha1, Nat.div_eq_of_lt hb1] at hq
            omega
        · rw [dite_eq_left ha1, dite_eq_right hb1] at hv
          have hlt : (copyPos j₁ ⟨x1.1, ha1⟩ : ℕ) < n + n * (L - 1) := by
            dsimp only [copyPos]
            by_cases hj0 : j₁.1 = 0
            · rw [dite_eq_left hj0]; dsimp; omega
            · rw [dite_eq_right hj0]; dsimp
              have h2 := hmul_lt (by omega : j₁.1 - 1 < L - 1) ha1
              rw [mul_comm (L - 1) n] at h2; omega
          by_cases hb2 : x2.1 < n + a j₂
          · rw [dite_eq_left hb2] at hv; dsimp at hv; omega
          · rw [dite_eq_right hb2] at hv; dsimp at hv; omega
        · rw [dite_eq_right ha1, dite_eq_left hb1] at hv
          have hlt : (copyPos j₂ ⟨x2.1, hb1⟩ : ℕ) < n + n * (L - 1) := by
            dsimp only [copyPos]
            by_cases hj0 : j₂.1 = 0
            · rw [dite_eq_left hj0]; dsimp; omega
            · rw [dite_eq_right hj0]; dsimp
              have h2 := hmul_lt (by omega : j₂.1 - 1 < L - 1) hb1
              rw [mul_comm (L - 1) n] at h2; omega
          by_cases ha2 : x1.1 < n + a j₁
          · rw [dite_eq_left ha2] at hv; dsimp at hv; omega
          · rw [dite_eq_right ha2] at hv; dsimp at hv; omega
        · rw [dite_eq_right ha1, dite_eq_right hb1] at hv
          by_cases ha2 : x1.1 < n + a j₁ <;> by_cases hb2 : x2.1 < n + a j₂
          · rw [dite_eq_left ha2, dite_eq_left hb2] at hv; dsimp at hv; omega
          · rw [dite_eq_left ha2, dite_eq_right hb2] at hv; dsimp at hv; omega
          · rw [dite_eq_right ha2, dite_eq_left hb2] at hv; dsimp at hv; omega
          · rw [dite_eq_right ha2, dite_eq_right hb2] at hv; dsimp at hv; omega) _ _
  let FanX : LayeredCircuit N :=
    LayeredCircuit.parallel ((List.finRange n).map fun i => F.mapWires (eFan i)) hFan_disj
  let ParC : LayeredCircuit N :=
    LayeredCircuit.parallel ((List.finRange L).map fun j => (C j).mapWires (eChild j)) hCh_disj
  let P : LayeredCircuit N := FanX.comp ParC
  let COR : LayeredCircuit N := (orCircuit L).mapWires eOR
  let Ctop : LayeredCircuit N := (P.comp COR).comp P.dagger
  have hPB : P.IsOver QACGateSet :=
    LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_parallel _ hFan_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨i, _, rfl⟩; exact LayeredCircuit.isOver_mapWires _ hFB)
      (LayeredCircuit.isOver_parallel _ hCh_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨j, _, rfl⟩; exact LayeredCircuit.isOver_mapWires _ (hCB j))
  refine ⟨aTot, Ctop,
    LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_comp hPB
        (LayeredCircuit.isOver_mapWires eOR (orCircuit_isOver subset_rfl L)))
      (LayeredCircuit.isOver_dagger gateSetInvClosed_QAC hPB), ?_, ?_, by rw [← haSum_eq], ?_⟩
  · have hFd : FanX.depth ≤ F.depth :=
      LayeredCircuit.depth_parallel_le _ hFan_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨i, _, rfl⟩; rw [LayeredCircuit.depth_mapWires]
    have hCd : ParC.depth ≤ Finset.univ.sup fun j : Fin L => (C j).depth :=
      LayeredCircuit.depth_parallel_le _ hCh_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨j, _, rfl⟩
        rw [LayeredCircuit.depth_mapWires]
        exact Finset.le_sup (f := fun j : Fin L => (C j).depth) (Finset.mem_univ j)
    simp only [Ctop, P, COR, LayeredCircuit.depth_comp, LayeredCircuit.depth_dagger,
      LayeredCircuit.depth_mapWires]
    linarith [orCircuit_depth_le L]
  · have hFg : FanX.gateCount = n * F.gateCount := by
      dsimp only [FanX]
      rw [LayeredCircuit.gateCount_parallel, List.map_map]
      have hmap :
          ((List.finRange n).map (LayeredCircuit.gateCount ∘ fun i => F.mapWires (eFan i))) =
          (List.finRange n).map fun _ => F.gateCount :=
        List.map_congr_left fun i _ => by simp [LayeredCircuit.gateCount_mapWires]
      rw [hmap]; simp
    have hCg : ParC.gateCount = ∑ j : Fin L, (C j).gateCount := by
      dsimp only [ParC]
      rw [LayeredCircuit.gateCount_parallel, List.map_map]
      have hmap :
          ((List.finRange L).map (LayeredCircuit.gateCount ∘ fun j => (C j).mapWires (eChild j))) =
          (List.finRange L).map fun j => (C j).gateCount :=
        List.map_congr_left fun j _ => by simp [LayeredCircuit.gateCount_mapWires]
      rw [hmap, Finset.sum_eq_multiset_sum]; rfl
    simp only [Ctop, P, COR, LayeredCircuit.gateCount_comp, LayeredCircuit.gateCount_dagger,
      LayeredCircuit.gateCount_mapWires, hFg, hCg]
    linarith [orCircuit_gateCount_le L]
  · rw [cleanComputes_iff]
    intro x b
    have hnpos_of_lt : ∀ k : ℕ, k < n + n * (L - 1) → 0 < n := fun k hk => by
      by_contra h
      have hn0 : n = 0 := by omega
      rw [hn0] at hk
      simp at hk
    let copied (c : Bool) : Fin N → Bool := fun q =>
      if h1 : q.1 < n + n * (L - 1) then x ⟨q.1 % n, Nat.mod_lt _ (hnpos_of_lt q.1 h1)⟩
      else if q = Fin.last (n + aTot) then c else false
    let evaled (c : Bool) : Fin N → Bool := fun q =>
      if h1 : q.1 < n + n * (L - 1) then x ⟨q.1 % n, Nat.mod_lt _ (hnpos_of_lt q.1 h1)⟩
      else if h2 : n + n * (L - 1) + n * aF + aSum ≤ q.1 ∧
          q.1 < n + n * (L - 1) + n * aF + aSum + L then
        g ⟨q.1 - (n + n * (L - 1) + n * aF + aSum), by omega⟩ x
      else if q = Fin.last (n + aTot) then c else false
    have hFanX_eval : ∀ c : Bool,
        FanX.eval (ket (Function.update (initBasis (a := aTot) x) (Fin.last (n + aTot)) c)) =
          ket (copied c) := by
      intro c
      let initC := Function.update (initBasis (a := aTot) x) (Fin.last (n + aTot)) c
      dsimp only [FanX]
      rw [LayeredCircuit.eval_parallel]
      have hstep : ∀ (l : ℕ) (hl : l ≤ n),
          (LayeredCircuit.concat (((List.finRange n).take l).map fun i =>
            F.mapWires (eFan i))).eval (ket initC) =
            ket (fun q : Fin N =>
              if h1 : q.1 < n + n * (L - 1) ∧ q.1 % n < l then
                x ⟨q.1 % n, Nat.mod_lt _ (hnpos_of_lt q.1 h1.1)⟩
              else initC q) := by
        intro l hl
        induction l with
        | zero =>
          simp only [List.take_zero, List.map_nil, LayeredCircuit.concat_nil,
            LayeredCircuit.eval_empty]
          congr 1; funext q; simp
        | succ l ihl =>
          have hn : 0 < n := by omega
          have hlt : l < (List.finRange n).length := by simp; omega
          rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton,
            concat_append_eval, ihl (by omega)]
          simp only [LayeredCircuit.concat_cons, LayeredCircuit.concat_nil,
            LayeredCircuit.eval_comp, LayeredCircuit.eval_empty, List.getElem_finRange]
          let i₀ : Fin n := ⟨l, hl⟩
          let y0 : Fin N → Bool := fun q =>
            if h1 : q.1 < n + n * (L - 1) ∧ q.1 % n < l then
              x ⟨q.1 % n, Nat.mod_lt _ (hnpos_of_lt q.1 h1.1)⟩
            else initC q
          have hcomp : y0 ∘ eFan i₀ =
              joinBits (Fin.cons (x i₀) (zeroStr (L - 1))) (zeroStr aF) := by
            funext s
            rw [Function.comp_apply, heFan_apply]
            dsimp only [i₀]
            by_cases hs0 : s.1 = 0
            · rw [dite_eq_left hs0]
              have hs' : s = Fin.castAdd aF 0 := Fin.ext (by simp [hs0])
              conv_rhs => rw [hs', joinBits_castAdd, Fin.cons_zero]
              have hnot : ¬(l < n + n * (L - 1) ∧ l % n < l) := by rw [Nat.mod_eq_of_lt hl]; omega
              have hneL : (⟨l, by dsimp only [N, aTot]; omega⟩ : Fin N) ≠ Fin.last (n + aTot) := by
                intro h; have hv := congrArg Fin.val h; simp only [Fin.val_last] at hv; omega
              dsimp only [y0]; rw [dite_eq_right hnot]
              dsimp only [initC]; rw [Function.update_of_ne hneL, initBasis_apply,
                dite_eq_left (by omega : l < n)]
            · rw [dite_eq_right hs0]
              by_cases hs1 : s.1 < L
              · rw [dite_eq_left hs1]
                have hs' : s = Fin.castAdd aF ⟨s.1, by omega⟩ := Fin.ext rfl
                have hss : (⟨s.1, by omega⟩ : Fin ((L - 1) + 1)) = Fin.succ ⟨s.1 - 1, by omega⟩ :=
                  Fin.ext (by simp; omega)
                conv_rhs => rw [hs', joinBits_castAdd, hss, Fin.cons_succ, zeroStr_apply]
                have hmod : (n + (s.1 - 1) * n + l) % n = l := by
                  rw [show n + (s.1 - 1) * n + l = (1 + (s.1 - 1)) * n + l by ring,
                    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hl]
                have hnot : ¬(n + (s.1 - 1) * n + l < n + n * (L - 1) ∧
                    (n + (s.1 - 1) * n + l) % n < l) := by rw [hmod]; omega
                have h2 := hmul_lt (by omega : s.1 - 1 < L - 1) hl
                rw [mul_comm (L - 1) n] at h2
                have hneL : (⟨n + (s.1 - 1) * n + l, by dsimp only [N, aTot]; omega⟩ :
                      Fin N) ≠ Fin.last (n + aTot) := by
                  intro h; have hv := congrArg Fin.val h; simp only [Fin.val_last] at hv
                  dsimp only [aTot] at hv; omega
                have hge : ¬(n + (s.1 - 1) * n + l < n) := by omega
                dsimp only [y0]; rw [dite_eq_right hnot]
                dsimp only [initC]; rw [Function.update_of_ne hneL, initBasis_apply,
                  dite_eq_right hge]
              · rw [dite_eq_right hs1]
                have hs' : s = Fin.natAdd ((L - 1) + 1) ⟨s.1 - L, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                conv_rhs => rw [hs', joinBits_natAdd, zeroStr_apply]
                have hnot1 : ¬(n + n * (L - 1) + l * aF + (s.1 - L) < n + n * (L - 1)) := by omega
                have hs_lt : s.1 - L < aF := by omega
                have h2 := hmul_lt hl hs_lt
                have hneL : (⟨n + n * (L - 1) + l * aF + (s.1 - L), by
                    dsimp only [N, aTot]; omega⟩ : Fin N) ≠ Fin.last (n + aTot) := by
                  intro h; have hv := congrArg Fin.val h; simp only [Fin.val_last] at hv
                  dsimp only [aTot] at hv; omega
                have hge : ¬(n + n * (L - 1) + l * aF + (s.1 - L) < n) := by omega
                have hnot : ¬(n + n * (L - 1) + l * aF + (s.1 - L) < n + n * (L - 1) ∧
                    (n + n * (L - 1) + l * aF + (s.1 - L)) % n < l) := fun hc => hnot1 hc.1
                dsimp only [y0]; rw [dite_eq_right hnot]
                dsimp only [initC]; rw [Function.update_of_ne hneL, initBasis_apply,
                  dite_eq_right hge]
          have hky : ket y0 = embedState (eFan i₀) y0
              (ket (joinBits (Fin.cons (x i₀) (zeroStr (L - 1))) (zeroStr aF))) := by
            rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl (eFan i₀) y0)]
          change (F.mapWires (eFan i₀)).eval (ket y0) = _
          rw [hky, LayeredCircuit.eval_mapWires_embedState,
            ← LayeredCircuit.run_eq_eval_ket, cleanFanout_iff.mp hFclean (x i₀) (zeroStr (L - 1)),
            embedState_ket]
          congr 1; funext q
          by_cases hmem : ∃ s : Fin ((L - 1) + 1 + aF), eFan i₀ s = q
          · obtain ⟨s, rfl⟩ := hmem
            rw [glue_apply_emb]
            by_cases hs0 : s.1 = 0
            · have hs' : s = Fin.castAdd aF 0 := Fin.ext (by simp [hs0])
              conv_lhs => rw [hs', joinBits_castAdd, Fin.cons_zero]
              have hval : (eFan i₀ s : ℕ) = l := by
                rw [heFan_apply, dite_eq_left hs0]
              have hcond : (eFan i₀ s : ℕ) < n + n * (L - 1) ∧ (eFan i₀ s : ℕ) % n < l + 1 := by
                rw [hval, Nat.mod_eq_of_lt hl]; omega
              rw [dite_eq_left hcond]
              congr 1; apply Fin.ext; dsimp only [i₀]; rw [hval, Nat.mod_eq_of_lt hl]
            · by_cases hs1 : s.1 < L
              · have hs' : s = Fin.castAdd aF ⟨s.1, by omega⟩ := Fin.ext rfl
                have hss : (⟨s.1, by omega⟩ : Fin ((L - 1) + 1)) = Fin.succ ⟨s.1 - 1, by omega⟩ :=
                  Fin.ext (by simp; omega)
                conv_lhs =>
                  rw [hs', joinBits_castAdd, hss, Fin.cons_succ, zeroStr_apply, Bool.false_xor]
                have hval : (eFan i₀ s : ℕ) = n + (s.1 - 1) * n + l := by
                  rw [heFan_apply, dite_eq_right hs0, dite_eq_left hs1]
                have hmod : (eFan i₀ s : ℕ) % n = l := by
                  rw [hval, show n + (s.1 - 1) * n + l = (1 + (s.1 - 1)) * n + l by ring,
                    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hl]
                have hlt_mr : (eFan i₀ s : ℕ) < n + n * (L - 1) := by
                  rw [hval]; have h2 := hmul_lt (by omega : s.1 - 1 < L - 1) hl
                  rw [mul_comm (L - 1) n] at h2; omega
                have hcond : (eFan i₀ s : ℕ) < n + n * (L - 1) ∧ (eFan i₀ s : ℕ) % n < l + 1 := by
                  rw [hmod]; omega
                rw [dite_eq_left hcond]
                congr 1; apply Fin.ext; exact hmod.symm
              · have hs' : s = Fin.natAdd ((L - 1) + 1) ⟨s.1 - L, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                conv_lhs => rw [hs', joinBits_natAdd, zeroStr_apply]
                have hval : (eFan i₀ s : ℕ) = n + n * (L - 1) + l * aF + (s.1 - L) := by
                  rw [heFan_apply, dite_eq_right hs0, dite_eq_right hs1]
                have hnot : ¬((eFan i₀ s : ℕ) < n + n * (L - 1) ∧ (eFan i₀ s : ℕ) % n < l + 1) := by
                  rw [hval]; omega
                have hs_lt : s.1 - L < aF := by omega
                have h2 := hmul_lt hl hs_lt
                have hneL : eFan i₀ s ≠ Fin.last (n + aTot) := fun h => by
                  have hv := congrArg Fin.val h; rw [hval, Fin.val_last] at hv
                  dsimp only [aTot] at hv; omega
                have hge : ¬((eFan i₀ s : ℕ) < n) := by rw [hval]; omega
                rw [dite_eq_right hnot]
                simp [initC, Function.update_of_ne hneL, hge]
          · rw [glue_of_not (eFan i₀) _ _ (forall_not_of_not_exists hmem)]
            have hne_mod : q.1 < n + n * (L - 1) → q.1 % n ≠ l := by
              intro hqmr hqm
              apply hmem
              by_cases hqn : q.1 < n
              · refine ⟨0, Fin.ext ?_⟩
                rw [heFan_apply, dite_eq_left (by simp)]
                change l = q.1
                rw [Nat.mod_eq_of_lt hqn] at hqm; exact hqm.symm
              · let copyIdx : ℕ := q.1 / n
                have hci1 : 1 ≤ copyIdx := Nat.div_pos (by omega) hn
                have hci2 : copyIdx < L := Nat.div_lt_of_lt_mul (show q.1 < n * L by
                  have : n + n * (L - 1) = n * L := by
                    cases L with | zero => omega | succ d => simp; ring
                  omega)
                refine ⟨⟨copyIdx, by omega⟩, Fin.ext ?_⟩
                have hnz : ¬(copyIdx = 0) := by omega
                rw [heFan_apply, dite_eq_right hnz, dite_eq_left hci2]
                dsimp only [i₀]
                have hdiv : n * copyIdx + q.1 % n = q.1 := Nat.div_add_mod q.1 n
                have hmul : n + (copyIdx - 1) * n = n * copyIdx := by
                  have h1 : copyIdx = (copyIdx - 1) + 1 := by omega
                  conv_rhs => rw [h1]
                  ring
                change n + (copyIdx - 1) * n + l = q.1
                rw [hmul]; omega
            dsimp only [y0]
            by_cases hq1 : q.1 < n + n * (L - 1) ∧ q.1 % n < l
            · have hq2 : q.1 < n + n * (L - 1) ∧ q.1 % n < l + 1 := ⟨hq1.1, by omega⟩
              rw [dite_eq_left hq1, dite_eq_left hq2]
            · have hq2 : ¬(q.1 < n + n * (L - 1) ∧ q.1 % n < l + 1) := by
                rintro ⟨h1, h2⟩; have := hne_mod h1; exact hq1 ⟨h1, by omega⟩
              rw [dite_eq_right hq1, dite_eq_right hq2]
      have h := hstep n le_rfl
      rw [List.take_of_length_le (by simp)] at h
      rw [h]; congr 1; funext q
      by_cases h1 : q.1 < n + n * (L - 1)
      · have hmod : q.1 % n < n := Nat.mod_lt _ (hnpos_of_lt q.1 h1)
        simp [copied, h1, hmod]
      · have hnot : ¬(q.1 < n + n * (L - 1) ∧ q.1 % n < n) := fun hc => h1 hc.1
        dsimp only [copied]
        rw [dite_eq_right hnot, dite_eq_right h1]
        by_cases hlast : q = Fin.last (n + aTot)
        · subst hlast; simp [initC]
        · have hge : ¬(q.1 < n) := by omega
          rw [ite_eq_right hlast]
          simp [initC, Function.update_of_ne hlast, hge]
    have hParC_eval : ∀ c : Bool, ParC.eval (ket (copied c)) = ket (evaled c) := by
      intro c
      dsimp only [ParC]
      rw [LayeredCircuit.eval_parallel]
      have hstep : ∀ (l : ℕ) (hl : l ≤ L),
          (LayeredCircuit.concat (((List.finRange L).take l).map fun j =>
            (C j).mapWires (eChild j))).eval (ket (copied c)) =
          ket (fun q : Fin N =>
            if h2 : n + n * (L - 1) + n * aF + aSum ≤ q.1 ∧
                q.1 < n + n * (L - 1) + n * aF + aSum + l then
              g ⟨q.1 - (n + n * (L - 1) + n * aF + aSum), by omega⟩ x
            else copied c q) := by
        intro l hl
        induction l with
        | zero =>
          simp only [List.take_zero, List.map_nil, LayeredCircuit.concat_nil,
            LayeredCircuit.eval_empty]
          congr 1; funext q; simp
        | succ l ihl =>
          have hlt : l < (List.finRange L).length := by simp; omega
          rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton,
            concat_append_eval, ihl (by omega)]
          simp only [LayeredCircuit.concat_cons, LayeredCircuit.concat_nil,
            LayeredCircuit.eval_comp, LayeredCircuit.eval_empty]
          let j₀ : Fin L := ⟨l, hl⟩
          let y0 : Fin N → Bool := fun q =>
            if h2 : n + n * (L - 1) + n * aF + aSum ≤ q.1 ∧
                q.1 < n + n * (L - 1) + n * aF + aSum + l then
              g ⟨q.1 - (n + n * (L - 1) + n * aF + aSum), by omega⟩ x
            else copied c q
          have hcomp : y0 ∘ eChild j₀ =
              Function.update (initBasis (a := a j₀) x) (Fin.last (n + a j₀)) false := by
            funext s
            rw [Function.comp_apply, heChild_apply]
            dsimp only [j₀]
            by_cases hs1 : s.1 < n
            · rw [dite_eq_left hs1]
              have hneL : s ≠ Fin.last (n + a j₀) := fun h => by
                have := congrArg Fin.val h; simp at this; omega
              rw [Function.update_of_ne hneL, initBasis_apply, dite_eq_left hs1]
              dsimp only [copyPos, y0]
              by_cases h0 : l = 0
              · rw [dite_eq_left h0]
                have hnot : ¬(n + n * (L - 1) + n * aF + aSum ≤ s.1 ∧
                    s.1 < n + n * (L - 1) + n * aF + aSum + l) := by omega
                rw [dite_eq_right hnot]
                dsimp only [copied]; rw [dite_eq_left (by omega)]
                congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt hs1
              · rw [dite_eq_right h0]
                have hlt' : n + (l - 1) * n + s.1 < n + n * (L - 1) := by
                  have h2 := hmul_lt (by omega : l - 1 < L - 1) hs1
                  rw [mul_comm (L - 1) n] at h2; omega
                have hnot : ¬(n + n * (L - 1) + n * aF + aSum ≤ n + (l - 1) * n + s.1 ∧
                    n + (l - 1) * n + s.1 < n + n * (L - 1) + n * aF + aSum + l) := by omega
                rw [dite_eq_right hnot]
                dsimp only [copied]; rw [dite_eq_left hlt']
                congr 1; apply Fin.ext; dsimp only
                rw [show n + (l - 1) * n + s.1 = (1 + (l - 1)) * n + s.1 by ring,
                  Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs1]
            · rw [dite_eq_right hs1]
              have hle := haOff_mono j₀.2; rw [haOff_succ j₀] at hle; dsimp only [j₀] at hle
              by_cases hs2 : s.1 < n + a j₀
              · rw [dite_eq_left hs2]
                have hs2' : s.1 < n + a ⟨l, hl⟩ := hs2
                have hneL : s ≠ Fin.last (n + a j₀) := fun h => by
                  have := congrArg Fin.val h; simp at this; omega
                rw [Function.update_of_ne hneL, initBasis_apply, dite_eq_right hs1]
                have hnot1 : ¬(n + n * (L - 1) + n * aF + aSum ≤
                    n + n * (L - 1) + n * aF + aOff l + (s.1 - n) ∧
                    n + n * (L - 1) + n * aF + aOff l + (s.1 - n) <
                      n + n * (L - 1) + n * aF + aSum + l) := by omega
                have hnot2 : ¬(n + n * (L - 1) + n * aF + aOff l + (s.1 - n) <
                    n + n * (L - 1)) := by omega
                have hneN : (⟨n + n * (L - 1) + n * aF + aOff l + (s.1 - n), by
                    dsimp only [N, aTot]; omega⟩ : Fin N) ≠ Fin.last (n + aTot) := fun h => by
                  have := congrArg Fin.val h; simp only [Fin.val_last] at this
                  dsimp only [aTot] at this; omega
                simp [y0, hnot1, copied, hnot2, hneN]
              · rw [dite_eq_right hs2]
                have hsL : s = Fin.last (n + a j₀) := Fin.ext (by simp; omega)
                rw [hsL, Function.update_self]
                have hnot1 : ¬(n + n * (L - 1) + n * aF + aSum ≤
                    n + n * (L - 1) + n * aF + aSum + l ∧
                    n + n * (L - 1) + n * aF + aSum + l <
                      n + n * (L - 1) + n * aF + aSum + l) := by omega
                have hnot2 : ¬(n + n * (L - 1) + n * aF + aSum + l < n + n * (L - 1)) := by omega
                have hneN : (⟨n + n * (L - 1) + n * aF + aSum + l, by
                    dsimp only [N, aTot]; omega⟩ : Fin N) ≠ Fin.last (n + aTot) := fun h => by
                  have := congrArg Fin.val h; simp only [Fin.val_last] at this
                  dsimp only [aTot] at this; omega
                simp [y0, copied, hnot2, hneN]
          have hky : ket y0 = embedState (eChild j₀) y0
              (ket (Function.update (initBasis (a := a j₀) x) (Fin.last (n + a j₀)) false)) := by
            rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl (eChild j₀) y0)]
          have hget : (List.finRange L)[l]'hlt = j₀ := by simp [j₀]
          rw [hget]
          change ((C j₀).mapWires (eChild j₀)).eval (ket y0) = _
          rw [hky, LayeredCircuit.eval_mapWires_embedState, ← LayeredCircuit.run_eq_eval_ket,
            (cleanComputes_iff _ _).mp (hCclean j₀) x false, Bool.false_xor, embedState_ket]
          congr 1; funext q
          by_cases hq : q = eChild j₀ (Fin.last (n + a j₀))
          · subst hq
            rw [glue_apply_emb, Function.update_self]
            have hval : (eChild j₀ (Fin.last (n + a j₀)) : ℕ) =
                n + n * (L - 1) + n * aF + aSum + l := by
              rw [heChild_apply, dite_eq_right (by simp), dite_eq_right (by simp)]
            have hcond : n + n * (L - 1) + n * aF + aSum ≤ (eChild j₀ (Fin.last (n + a j₀)) : ℕ) ∧
                (eChild j₀ (Fin.last (n + a j₀)) : ℕ) <
                  n + n * (L - 1) + n * aF + aSum + (l + 1) := by rw [hval]; omega
            rw [dite_eq_left hcond]
            congr 1; apply Fin.ext; dsimp only [j₀]; rw [hval]; omega
          · by_cases hmem : ∃ s : Fin (n + a j₀ + 1), eChild j₀ s = q
            · obtain ⟨s, rfl⟩ := hmem
              have hne : s ≠ Fin.last (n + a j₀) := fun h => hq (congrArg _ h)
              rw [glue_apply_emb, Function.update_of_ne hne]
              have hprev := congrFun hcomp s
              simp only [Function.comp_apply, Function.update_of_ne hne] at hprev
              rw [← hprev]
              have hne_val : (eChild j₀ s : ℕ) ≠ n + n * (L - 1) + n * aF + aSum + l := by
                intro heq; apply hq; apply Fin.ext
                have hv : (eChild j₀ (Fin.last (n + a j₀)) : ℕ) =
                    n + n * (L - 1) + n * aF + aSum + l := by
                  rw [heChild_apply, dite_eq_right (by simp), dite_eq_right (by simp)]
                omega
              dsimp only [y0]
              by_cases h1 : n + n * (L - 1) + n * aF + aSum ≤ (eChild j₀ s : ℕ) ∧
                  (eChild j₀ s : ℕ) < n + n * (L - 1) + n * aF + aSum + l
              · have h2 : n + n * (L - 1) + n * aF + aSum ≤ (eChild j₀ s : ℕ) ∧
                    (eChild j₀ s : ℕ) < n + n * (L - 1) + n * aF + aSum + (l + 1) :=
                  ⟨h1.1, by omega⟩
                simp [h1, h2]
              · have h2 : ¬(n + n * (L - 1) + n * aF + aSum ≤ (eChild j₀ s : ℕ) ∧
                    (eChild j₀ s : ℕ) < n + n * (L - 1) + n * aF + aSum + (l + 1)) := by
                  rintro ⟨ha, hb⟩; exact h1 ⟨ha, by omega⟩
                simp [h1, h2]
            · rw [glue_of_not (eChild j₀) _ _ (forall_not_of_not_exists hmem)]
              have hne_val : q.1 ≠ n + n * (L - 1) + n * aF + aSum + l := by
                intro heq; apply hq; apply Fin.ext
                have hv : (eChild j₀ (Fin.last (n + a j₀)) : ℕ) =
                    n + n * (L - 1) + n * aF + aSum + l := by
                  rw [heChild_apply, dite_eq_right (by simp), dite_eq_right (by simp)]
                omega
              dsimp only [y0]
              by_cases h1 : n + n * (L - 1) + n * aF + aSum ≤ q.1 ∧
                  q.1 < n + n * (L - 1) + n * aF + aSum + l
              · have h2 : n + n * (L - 1) + n * aF + aSum ≤ q.1 ∧
                    q.1 < n + n * (L - 1) + n * aF + aSum + (l + 1) := ⟨h1.1, by omega⟩
                simp [h1, h2]
              · have h2 : ¬(n + n * (L - 1) + n * aF + aSum ≤ q.1 ∧
                    q.1 < n + n * (L - 1) + n * aF + aSum + (l + 1)) := by
                  rintro ⟨ha, hb⟩; exact h1 ⟨ha, by omega⟩
                simp [h1, h2]
      have h := hstep L le_rfl
      rw [List.take_of_length_le (by simp)] at h
      rw [h]; congr 1; funext q
      dsimp only [evaled, copied]
      by_cases h1 : q.1 < n + n * (L - 1)
      · have hnot : ¬(n + n * (L - 1) + n * aF + aSum ≤ q.1 ∧
            q.1 < n + n * (L - 1) + n * aF + aSum + L) := by omega
        simp [h1, hnot]
      · simp [h1]
    have hP_eval : ∀ c : Bool,
        P.eval (ket (Function.update (initBasis (a := aTot) x) (Fin.last (n + aTot)) c)) =
          ket (evaled c) := fun c => by
      simp only [P, LayeredCircuit.eval_comp, hFanX_eval, hParC_eval]
    have hCOR_eval : COR.eval (ket (evaled b)) =
        ket (evaled (b ^^ decide (∃ j : Fin L, g j x = true))) := by
      have hk : ket (evaled b) = embedState eOR (evaled b) (ket (evaled b ∘ eOR)) := by
        rw [embedState_ket, glue_comp_of_agreeOff (AgreeOff.refl eOR _)]
      rw [hk]
      dsimp only [COR]
      rw [LayeredCircuit.eval_mapWires_embedState, orCircuit_eval_ket, embedState_ket]
      congr 1; funext q
      have heOR_apply : ∀ s : Fin (L + 1), eOR s =
          if hs : s.1 < L then
            ⟨n + n * (L - 1) + n * aF + aSum + s.1, by dsimp only [N, aTot]; omega⟩
          else Fin.last (n + aTot) := fun _ => rfl
      have heL : eOR (Fin.last L) = Fin.last (n + aTot) := by
        rw [heOR_apply, dite_eq_right (by simp)]
      by_cases hq : q = Fin.last (n + aTot)
      · subst hq
        rw [← heL, glue_apply_emb, Function.update_self]
        have hlast_val : (evaled b ∘ eOR) (Fin.last L) = b := by
          simp only [Function.comp_apply, heL, evaled]
          have h1 : ¬((Fin.last (n + aTot) : ℕ) < n + n * (L - 1)) := by
            simp only [Fin.val_last]; dsimp only [aTot]; omega
          have h2 : ¬(n + n * (L - 1) + n * aF + aSum ≤ (Fin.last (n + aTot) : ℕ) ∧
              (Fin.last (n + aTot) : ℕ) < n + n * (L - 1) + n * aF + aSum + L) := by
            simp only [Fin.val_last]; dsimp only [aTot]; omega
          rw [dite_eq_right h1, dite_eq_right h2, ite_true]
        have hbits : ∀ j : Fin L, (evaled b ∘ eOR) j.castSucc = g j x := fun j => by
          have hj : eOR j.castSucc = ⟨n + n * (L - 1) + n * aF + aSum + j.1,
              by dsimp only [N, aTot]; omega⟩ := by
            rw [heOR_apply, dite_eq_left (by simp : (j.castSucc : ℕ) < L)]; rfl
          rw [Function.comp_apply, hj]
          dsimp only [evaled]
          have h1 : ¬(n + n * (L - 1) + n * aF + aSum + j.1 < n + n * (L - 1)) := by omega
          have h2 : n + n * (L - 1) + n * aF + aSum ≤ n + n * (L - 1) + n * aF + aSum + j.1 ∧
              n + n * (L - 1) + n * aF + aSum + j.1 <
                n + n * (L - 1) + n * aF + aSum + L := by omega
          rw [dite_eq_right h1, dite_eq_left h2]
          congr 1; apply Fin.ext; dsimp; omega
        rw [hlast_val]; simp_rw [hbits]
        have h1 : ¬((Fin.last (n + aTot) : ℕ) < n + n * (L - 1)) := by
          simp only [Fin.val_last]; dsimp only [aTot]; omega
        have h2 : ¬(n + n * (L - 1) + n * aF + aSum ≤ (Fin.last (n + aTot) : ℕ) ∧
            (Fin.last (n + aTot) : ℕ) < n + n * (L - 1) + n * aF + aSum + L) := by
          simp only [Fin.val_last]; dsimp only [aTot]; omega
        rw [heL]; dsimp only [evaled]
        rw [dite_eq_right h1, dite_eq_right h2, ite_eq_left rfl]
      · by_cases hmem : ∃ s : Fin (L + 1), eOR s = q
        · obtain ⟨s, rfl⟩ := hmem
          have hne : s ≠ Fin.last L := fun h => hq (by rw [← heL, h])
          rw [glue_apply_emb, Function.update_of_ne hne, Function.comp_apply]
          dsimp only [evaled]; split_ifs <;> rfl
        · rw [glue_of_not eOR _ _ (forall_not_of_not_exists hmem)]
          dsimp only [evaled]; split_ifs <;> rfl
    rw [LayeredCircuit.run_eq_eval_ket]
    dsimp only [Ctop]
    rw [LayeredCircuit.eval_comp, LayeredCircuit.eval_comp, hP_eval b, hCOR_eval, ← hP_eval,
      LayeredCircuit.eval_dagger_eval]

/-! ### Elementary Clean Circuit Combinators -/

/-- Flipping the target qubit cleanly negates a cleanly computed Boolean function. -/
theorem clean_not_output {n a : ℕ} {f : BitString n → Bool}
    {C : LayeredCircuit (n + a + 1)} (hCB : C.IsOver QACGateSet)
    (hC : CleanComputes C f) :
    ∃ C' : LayeredCircuit (n + a + 1),
      C'.IsOver QACGateSet ∧ C'.depth ≤ C.depth + 1 ∧ C'.gateCount ≤ C.gateCount + 1 ∧
      CleanComputes C' (fun x => !f x) := by
  let gNot : LayeredCircuit (n + a + 1) := LayeredCircuit.ofGate (placedNot (Fin.last (n + a)))
  refine ⟨C.comp gNot,
    LayeredCircuit.isOver_comp hCB (LayeredCircuit.isOver_ofGate (placedNot_mem_QACGateSet _)),
    by simp [gNot], by simp [gNot], ?_⟩
  rw [cleanComputes_iff]
  intro x b
  rw [LayeredCircuit.run_eq_eval_ket, LayeredCircuit.eval_comp, ← LayeredCircuit.run_eq_eval_ket,
    (cleanComputes_iff C f).mp hC x b]
  dsimp only [gNot]
  rw [LayeredCircuit.eval_ofGate, placedNot_eval_ket, Function.update_self, Function.update_idem]
  congr 1; funext q
  by_cases hq : q = Fin.last (n + a)
  · subst hq; simp
  · simp [Function.update_of_ne hq]

/-- Conjugating the input register by `X^{⊗ n}` cleanly computes `x ↦ f (!x)`. -/
theorem clean_neg_inputs {n a : ℕ} {f : BitString n → Bool}
    {C : LayeredCircuit (n + a + 1)} (hCB : C.IsOver QACGateSet)
    (hC : CleanComputes C f) :
    ∃ C' : LayeredCircuit (n + a + 1),
      C'.IsOver QACGateSet ∧ C'.depth ≤ C.depth + 2 ∧ C'.gateCount ≤ C.gateCount + 2 * n ∧
      CleanComputes C' (fun x => f (fun i => !x i)) := by
  let eIn : Fin n ↪ Fin (n + a + 1) :=
    ⟨fun i => ⟨i.1, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let XIn : LayeredCircuit (n + a + 1) := (notAllLayer n).mapWires eIn
  refine ⟨(XIn.comp C).comp XIn,
    LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_comp
        (LayeredCircuit.isOver_mapWires eIn (notAllLayer_isOver subset_rfl n)) hCB)
      (LayeredCircuit.isOver_mapWires eIn (notAllLayer_isOver subset_rfl n)),
    by simp [XIn, notAllLayer_depth]; omega,
    by simp [XIn, notAllLayer_gateCount]; omega, ?_⟩
  rw [cleanComputes_iff]
  intro x b
  have hX_act : ∀ (u : BitString n) (c : Bool),
      XIn.eval (ket (Function.update (initBasis (a := a) u) (Fin.last (n + a)) c)) =
        ket (Function.update (initBasis (a := a) (fun i => !u i)) (Fin.last (n + a)) c) := by
    intro u c
    let y0 := Function.update (initBasis (a := a) u) (Fin.last (n + a)) c
    have hcomp : y0 ∘ eIn = u := by
      funext i
      have heIn_i : eIn i = ⟨i.1, by omega⟩ := rfl
      have hne : eIn i ≠ Fin.last (n + a) := fun h => by
        have := congrArg Fin.val h; change i.1 = n + a at this; omega
      rw [Function.comp_apply]; dsimp only [y0]
      rw [Function.update_of_ne hne, initBasis_apply, heIn_i, dite_eq_left i.2]
    have hk : ket y0 = embedState eIn y0 (ket u) := by
      rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl eIn y0)]
    change XIn.eval (ket y0) = _
    rw [hk]
    dsimp only [XIn]
    rw [LayeredCircuit.eval_mapWires_embedState, notAllLayer_eval_ket, embedState_ket]
    congr 1; funext q
    by_cases hqn : q.1 < n
    · have hmem : q = eIn ⟨q.1, hqn⟩ := Fin.ext rfl
      have hne : q ≠ Fin.last (n + a) := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      rw [hmem, glue_apply_emb, ← hmem, Function.update_of_ne hne, initBasis_apply,
        dite_eq_left hqn]
    · have hnot : ∀ i : Fin n, eIn i ≠ q := fun i hi => by
        have := congrArg Fin.val hi; change i.1 = q.1 at this; omega
      rw [glue_of_not eIn _ _ hnot]
      by_cases hL : q = Fin.last (n + a)
      · subst hL; simp [y0]
      · simp [y0, Function.update_of_ne hL, initBasis_apply, hqn]
  rw [LayeredCircuit.run_eq_eval_ket, LayeredCircuit.eval_comp, LayeredCircuit.eval_comp,
    hX_act x b, ← LayeredCircuit.run_eq_eval_ket, (cleanComputes_iff C f).mp hC (fun i => !x i) b,
    hX_act (fun i => !x i) (b ^^ f (fun i => !x i))]
  have hnn : (fun i : Fin n => !(!x i)) = x := funext fun i => Bool.not_not (x i)
  rw [hnn]

/-- Clean conjunction of two cleanly computed functions `f₁, f₂ : BitString n → Bool`. -/
theorem clean_and_two {n a₁ a₂ : ℕ} {f₁ f₂ : BitString n → Bool}
    {C₁ : LayeredCircuit (n + a₁ + 1)} {C₂ : LayeredCircuit (n + a₂ + 1)}
    (h1B : C₁.IsOver QACGateSet) (h2B : C₂.IsOver QACGateSet)
    (h1 : CleanComputes C₁ f₁) (h2 : CleanComputes C₂ f₂) :
    ∃ C : LayeredCircuit (n + (n + a₁ + a₂ + 2) + 1),
      C.IsOver QACGateSet ∧
      C.depth ≤ 2 * max C₁.depth C₂.depth + 3 ∧
      C.gateCount ≤ 2 * (C₁.gateCount + C₂.gateCount + n) + 1 ∧
      CleanComputes C (fun x => f₁ x && f₂ x) := by
  let aTot : ℕ := n + a₁ + a₂ + 2
  let N : ℕ := n + aTot + 1
  let eCnot (i : Fin n) : Fin 2 ↪ Fin N :=
    ⟨fun s => if s = 0 then ⟨i.1, by dsimp only [N, aTot]; omega⟩
      else ⟨n + i.1, by dsimp only [N, aTot]; omega⟩,
     fun s₁ s₂ h => by
      have hv := congrArg Fin.val h
      fin_cases s₁ <;> fin_cases s₂
      · rfl
      · change i.1 = n + i.1 at hv; omega
      · change n + i.1 = i.1 at hv; omega
      · rfl⟩
  let e1 : Fin (n + a₁ + 1) ↪ Fin N :=
    ⟨fun s =>
      if h1' : s.1 < n then ⟨s.1, by dsimp only [N, aTot]; omega⟩
      else if h2' : s.1 < n + a₁ then ⟨2 * n + (s.1 - n), by dsimp only [N, aTot]; omega⟩
      else ⟨2 * n + a₁ + a₂, by dsimp only [N, aTot]; omega⟩,
     fun s₁ s₂ h => by
      have hv := congrArg Fin.val h; dsimp only at hv
      by_cases ha1 : s₁.1 < n <;> by_cases hb1 : s₂.1 < n
      · simp only [ha1, hb1, ↓reduceDIte] at hv; exact Fin.ext hv
      · simp only [ha1, hb1, ↓reduceDIte] at hv
        by_cases hb2 : s₂.1 < n + a₁ <;> simp only [hb2, ↓reduceDIte] at hv <;> omega
      · simp only [ha1, hb1, ↓reduceDIte] at hv
        by_cases ha2 : s₁.1 < n + a₁ <;> simp only [ha2, ↓reduceDIte] at hv <;> omega
      · simp only [ha1, hb1, ↓reduceDIte] at hv
        by_cases ha2 : s₁.1 < n + a₁ <;> by_cases hb2 : s₂.1 < n + a₁ <;>
          simp only [ha2, hb2, ↓reduceDIte] at hv <;> exact Fin.ext (by omega)⟩
  let e2 : Fin (n + a₂ + 1) ↪ Fin N :=
    ⟨fun s =>
      if h1' : s.1 < n then ⟨n + s.1, by dsimp only [N, aTot]; omega⟩
      else if h2' : s.1 < n + a₂ then ⟨2 * n + a₁ + (s.1 - n), by dsimp only [N, aTot]; omega⟩
      else ⟨2 * n + a₁ + a₂ + 1, by dsimp only [N, aTot]; omega⟩,
     fun s₁ s₂ h => by
      have hv := congrArg Fin.val h; dsimp only at hv
      by_cases ha1 : s₁.1 < n <;> by_cases hb1 : s₂.1 < n
      · simp only [ha1, hb1, ↓reduceDIte] at hv; exact Fin.ext (by omega)
      · simp only [ha1, hb1, ↓reduceDIte] at hv
        by_cases hb2 : s₂.1 < n + a₂ <;> simp only [hb2, ↓reduceDIte] at hv <;> omega
      · simp only [ha1, hb1, ↓reduceDIte] at hv
        by_cases ha2 : s₁.1 < n + a₂ <;> simp only [ha2, ↓reduceDIte] at hv <;> omega
      · simp only [ha1, hb1, ↓reduceDIte] at hv
        by_cases ha2 : s₁.1 < n + a₂ <;> by_cases hb2 : s₂.1 < n + a₂ <;>
          simp only [ha2, hb2, ↓reduceDIte] at hv <;> exact Fin.ext (by omega)⟩
  let eTof : Fin 3 ↪ Fin N :=
    ⟨fun s =>
      if s = 0 then ⟨2 * n + a₁ + a₂, by dsimp only [N, aTot]; omega⟩
      else if s = 1 then ⟨2 * n + a₁ + a₂ + 1, by dsimp only [N, aTot]; omega⟩
      else Fin.last (n + aTot),
     fun s₁ s₂ h => by
      have hv := congrArg Fin.val h
      fin_cases s₁ <;> fin_cases s₂ <;> simp [aTot] at hv ⊢ <;> omega⟩
  have hCnot_disj : ((List.finRange n).map fun i =>
      (LayeredCircuit.ofGate (placedCNOT 0 1 (by decide))).mapWires (eCnot i)).Pairwise
      (fun A B => ∀ g₁ ∈ A.toCircuit, ∀ g₂ ∈ B.toCircuit, PlacedGateDisjoint g₁ g₂) := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange n).imp fun {i j} hij =>
      LayeredCircuit.disjoint_mapWires_of_disjoint (fun s₁ s₂ heq => by
        have hv := congrArg Fin.val heq
        fin_cases s₁ <;> fin_cases s₂
        · change i.1 = j.1 at hv; exact hij (Fin.ext hv)
        · change i.1 = n + j.1 at hv; omega
        · change n + i.1 = j.1 at hv; omega
        · change n + i.1 = n + j.1 at hv; exact hij (Fin.ext (by omega))) _ _
  have he1_apply : ∀ s : Fin (n + a₁ + 1), e1 s =
      if h1' : s.1 < n then ⟨s.1, by dsimp only [N, aTot]; omega⟩
      else if h2' : s.1 < n + a₁ then ⟨2 * n + (s.1 - n), by dsimp only [N, aTot]; omega⟩
      else ⟨2 * n + a₁ + a₂, by dsimp only [N, aTot]; omega⟩ := fun _ => rfl
  have he2_apply : ∀ s : Fin (n + a₂ + 1), e2 s =
      if h1' : s.1 < n then ⟨n + s.1, by dsimp only [N, aTot]; omega⟩
      else if h2' : s.1 < n + a₂ then ⟨2 * n + a₁ + (s.1 - n), by dsimp only [N, aTot]; omega⟩
      else ⟨2 * n + a₁ + a₂ + 1, by dsimp only [N, aTot]; omega⟩ := fun _ => rfl
  have heTof_apply : ∀ s : Fin 3, eTof s =
      if s = 0 then ⟨2 * n + a₁ + a₂, by dsimp only [N, aTot]; omega⟩
      else if s = 1 then ⟨2 * n + a₁ + a₂ + 1, by dsimp only [N, aTot]; omega⟩
      else Fin.last (n + aTot) := fun _ => rfl
  have h12_disj : ∀ (s₁ : Fin (n + a₁ + 1)) (s₂ : Fin (n + a₂ + 1)), e1 s₁ ≠ e2 s₂ := by
    intro s₁ s₂ h
    have hv := congrArg Fin.val h
    rw [he1_apply, he2_apply] at hv
    by_cases ha1 : s₁.1 < n <;> by_cases hb1 : s₂.1 < n
    · rw [dite_eq_left ha1, dite_eq_left hb1] at hv; dsimp at hv; omega
    · rw [dite_eq_left ha1, dite_eq_right hb1] at hv
      by_cases hb2 : s₂.1 < n + a₂
      · rw [dite_eq_left hb2] at hv; dsimp at hv; omega
      · rw [dite_eq_right hb2] at hv; dsimp at hv; omega
    · rw [dite_eq_right ha1, dite_eq_left hb1] at hv
      by_cases ha2 : s₁.1 < n + a₁
      · rw [dite_eq_left ha2] at hv; dsimp at hv; omega
      · rw [dite_eq_right ha2] at hv; dsimp at hv; omega
    · rw [dite_eq_right ha1, dite_eq_right hb1] at hv
      by_cases ha2 : s₁.1 < n + a₁ <;> by_cases hb2 : s₂.1 < n + a₂
      · rw [dite_eq_left ha2, dite_eq_left hb2] at hv; dsimp at hv; omega
      · rw [dite_eq_left ha2, dite_eq_right hb2] at hv; dsimp at hv; omega
      · rw [dite_eq_right ha2, dite_eq_left hb2] at hv; dsimp at hv; omega
      · rw [dite_eq_right ha2, dite_eq_right hb2] at hv; dsimp at hv; omega
  let Ccopy : LayeredCircuit N :=
    LayeredCircuit.parallel ((List.finRange n).map fun i =>
      (LayeredCircuit.ofGate (placedCNOT 0 1 (by decide))).mapWires (eCnot i)) hCnot_disj
  let Cpar : LayeredCircuit N :=
    (C₁.mapWires e1).parTwo (C₂.mapWires e2)
      (LayeredCircuit.disjoint_mapWires_of_disjoint h12_disj C₁ C₂)
  let P : LayeredCircuit N := Ccopy.comp Cpar
  let CTof : LayeredCircuit N := LayeredCircuit.ofGate (placedGenToffoli (k := 2) eTof)
  let C : LayeredCircuit N := (P.comp CTof).comp P.dagger
  have hCopyB : Ccopy.IsOver QACGateSet :=
    LayeredCircuit.isOver_parallel _ hCnot_disj fun D hD => by
      rcases List.mem_map.mp hD with ⟨i, _, rfl⟩
      exact LayeredCircuit.isOver_mapWires _
        (LayeredCircuit.isOver_ofGate (placedCNOT_mem_QACGateSet _ _ _))
  have hPB : P.IsOver QACGateSet :=
    LayeredCircuit.isOver_comp hCopyB
      (LayeredCircuit.isOver_parTwo _ (LayeredCircuit.isOver_mapWires e1 h1B)
        (LayeredCircuit.isOver_mapWires e2 h2B))
  refine ⟨C,
    LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_comp hPB
        (LayeredCircuit.isOver_ofGate (placedGenToffoli_mem_QACGateSet (by omega) eTof)))
      (LayeredCircuit.isOver_dagger gateSetInvClosed_QAC hPB), ?_, ?_, ?_⟩
  · have hCd : Ccopy.depth ≤ 1 :=
      LayeredCircuit.depth_parallel_le _ hCnot_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨i, _, rfl⟩
        rw [LayeredCircuit.depth_mapWires, LayeredCircuit.depth_ofGate]
    simp only [C, P, Cpar, CTof, LayeredCircuit.depth_comp, LayeredCircuit.depth_dagger,
      LayeredCircuit.depth_parTwo, LayeredCircuit.depth_mapWires, LayeredCircuit.depth_ofGate]
    omega
  · have hCg : Ccopy.gateCount = n := by
      dsimp only [Ccopy]
      rw [LayeredCircuit.gateCount_parallel, List.map_map]
      have hmap : ((List.finRange n).map (LayeredCircuit.gateCount ∘ fun i =>
          (LayeredCircuit.ofGate (placedCNOT 0 1 (by decide))).mapWires (eCnot i))) =
          (List.finRange n).map fun _ => 1 :=
        List.map_congr_left fun _ _ => by simp
      rw [hmap]; simp
    simp only [C, P, Cpar, CTof, LayeredCircuit.gateCount_comp, LayeredCircuit.gateCount_dagger,
      LayeredCircuit.gateCount_parTwo, LayeredCircuit.gateCount_mapWires,
      LayeredCircuit.gateCount_ofGate, hCg]
    omega
  · rw [cleanComputes_iff]
    intro x b
    let initC (c : Bool) : Fin N → Bool :=
      Function.update (initBasis (a := aTot) x) (Fin.last (n + aTot)) c
    let copied (c : Bool) : Fin N → Bool := fun q =>
      if h1' : q.1 < n then x ⟨q.1, h1'⟩
      else if h2' : q.1 < 2 * n then x ⟨q.1 - n, by omega⟩
      else if q = Fin.last (n + aTot) then c else false
    let after1 (c : Bool) : Fin N → Bool :=
      Function.update (copied c) ⟨2 * n + a₁ + a₂, by dsimp only [N, aTot]; omega⟩ (f₁ x)
    let after2 (c : Bool) : Fin N → Bool :=
      Function.update (after1 c) ⟨2 * n + a₁ + a₂ + 1, by dsimp only [N, aTot]; omega⟩ (f₂ x)
    have hCopy_eval : ∀ c : Bool, Ccopy.eval (ket (initC c)) = ket (copied c) := by
      intro c
      dsimp only [Ccopy]
      rw [LayeredCircuit.eval_parallel]
      have hstep : ∀ (l : ℕ) (hl : l ≤ n),
          (LayeredCircuit.concat (((List.finRange n).take l).map fun i =>
            (LayeredCircuit.ofGate (placedCNOT 0 1 (by decide))).mapWires (eCnot i))).eval
            (ket (initC c)) =
          ket (fun q : Fin N =>
            if h2' : n ≤ q.1 ∧ q.1 < n + l then x ⟨q.1 - n, by omega⟩ else initC c q) := by
        intro l hl
        induction l with
        | zero =>
          simp only [List.take_zero, List.map_nil, LayeredCircuit.concat_nil,
            LayeredCircuit.eval_empty]
          congr 1; funext q
          have hnot : ¬(n ≤ q.1 ∧ q.1 < n + 0) := by omega
          rw [dite_eq_right hnot]
        | succ l ihl =>
          have hlt : l < (List.finRange n).length := by simp; omega
          rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton,
            concat_append_eval, ihl (by omega)]
          simp only [LayeredCircuit.concat_cons, LayeredCircuit.concat_nil,
            LayeredCircuit.eval_comp, LayeredCircuit.eval_empty, List.getElem_finRange]
          let i₀ : Fin n := ⟨l, hl⟩
          let y0 : Fin N → Bool := fun q =>
            if h2' : n ≤ q.1 ∧ q.1 < n + l then x ⟨q.1 - n, by omega⟩ else initC c q
          have hk : ket y0 = embedState (eCnot i₀) y0 (ket (y0 ∘ eCnot i₀)) := by
            rw [embedState_ket, glue_comp_of_agreeOff (AgreeOff.refl (eCnot i₀) y0)]
          change ((LayeredCircuit.ofGate (placedCNOT 0 1 (by decide))).mapWires
            (eCnot i₀)).eval (ket y0) = _
          rw [hk, LayeredCircuit.eval_mapWires_embedState, LayeredCircuit.eval_ofGate,
            placedCNOT_eval_ket, embedState_ket]
          congr 1; funext q
          have h0_val : (y0 ∘ eCnot i₀) 0 = x i₀ := by
            have he0 : eCnot i₀ 0 = ⟨l, by dsimp only [N, aTot]; omega⟩ :=
              Fin.ext (by simp [eCnot, i₀])
            rw [Function.comp_apply, he0]
            have hnot : ¬(n ≤ l ∧ l < n + l) := by omega
            have hneL : (⟨l, by dsimp only [N, aTot]; omega⟩ : Fin N) ≠ Fin.last (n + aTot) :=
              fun h => by have := congrArg Fin.val h; simp only [Fin.val_last] at this
                          dsimp only [aTot] at this; omega
            dsimp only [y0]; rw [dite_eq_right hnot]
            dsimp only [initC]
            rw [Function.update_of_ne hneL, initBasis_apply, dite_eq_left (by omega : l < n)]
          have h1_val : (y0 ∘ eCnot i₀) 1 = false := by
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            have he1 : eCnot i₀ 1 = ⟨n + l, by dsimp only [N, aTot]; omega⟩ :=
              Fin.ext (by simp [eCnot, h10, i₀])
            rw [Function.comp_apply, he1]
            have hnot : ¬(n ≤ n + l ∧ n + l < n + l) := by omega
            have hneL : (⟨n + l, by dsimp only [N, aTot]; omega⟩ : Fin N) ≠ Fin.last (n + aTot) :=
              fun h => by have := congrArg Fin.val h; simp only [Fin.val_last] at this
                          dsimp only [aTot] at this; omega
            have hge : ¬(n + l < n) := by omega
            dsimp only [y0]; rw [dite_eq_right hnot]
            dsimp only [initC]; rw [Function.update_of_ne hneL, initBasis_apply, dite_eq_right hge]
          by_cases hq : q = eCnot i₀ 1
          · subst hq
            rw [glue_apply_emb, Function.update_self, h1_val, h0_val, Bool.false_xor]
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            have hv : (eCnot i₀ 1 : ℕ) = n + l := by simp [eCnot, h10, i₀]
            have hcond : n ≤ (eCnot i₀ 1 : ℕ) ∧ (eCnot i₀ 1 : ℕ) < n + (l + 1) := by rw [hv]; omega
            rw [dite_eq_left hcond]; congr 1; apply Fin.ext
            change l = (eCnot i₀ 1 : ℕ) - n; rw [hv]; omega
          · by_cases hmem : ∃ s : Fin 2, eCnot i₀ s = q
            · obtain ⟨s, rfl⟩ := hmem
              have hne : s ≠ 1 := fun h => hq (congrArg _ h)
              rw [glue_apply_emb, Function.update_of_ne hne, Function.comp_apply]
              have hs0 : s = 0 := Fin.ext (by
                have hs2 := s.2
                have hne1 : s.1 ≠ 1 := fun h => hne (Fin.ext h)
                omega)
              subst hs0
              have hv : (eCnot i₀ 0 : ℕ) = l := by simp [eCnot, i₀]
              have hnot1 : ¬(n ≤ (eCnot i₀ 0 : ℕ) ∧ (eCnot i₀ 0 : ℕ) < n + l) := by rw [hv]; omega
              have hnot2 : ¬(n ≤ (eCnot i₀ 0 : ℕ) ∧ (eCnot i₀ 0 : ℕ) < n + (l + 1)) := by
                rw [hv]; omega
              simp [y0, hnot1, hnot2]
            · rw [glue_of_not (eCnot i₀) _ _ (forall_not_of_not_exists hmem)]
              have h10 : (1 : Fin 2) ≠ 0 := by decide
              have hne_val : q.1 ≠ n + l := fun heq => hq (Fin.ext (by simp [eCnot, h10, i₀, heq]))
              dsimp only [y0]
              by_cases h1 : n ≤ q.1 ∧ q.1 < n + l
              · have h2 : n ≤ q.1 ∧ q.1 < n + (l + 1) := ⟨h1.1, by omega⟩
                simp [h1, h2]
              · have h2 : ¬(n ≤ q.1 ∧ q.1 < n + (l + 1)) := fun hc => h1 ⟨hc.1, by omega⟩
                simp [h1, h2]
      have h := hstep n le_rfl
      rw [List.take_of_length_le (by simp)] at h
      rw [h]; congr 1; funext q
      dsimp only [copied, initC]
      by_cases h1 : q.1 < n
      · have hnot : ¬(n ≤ q.1 ∧ q.1 < n + n) := by omega
        have hneL : q ≠ Fin.last (n + aTot) := fun h => by
          have := congrArg Fin.val h; simp only [Fin.val_last] at this
          dsimp only [aTot] at this; omega
        rw [dite_eq_right hnot, dite_eq_left h1, Function.update_of_ne hneL, initBasis_apply,
          dite_eq_left h1]
      · by_cases h2 : q.1 < 2 * n
        · have hc : n ≤ q.1 ∧ q.1 < n + n := by omega
          rw [dite_eq_left hc, dite_eq_right h1, dite_eq_left h2]
        · have hnot : ¬(n ≤ q.1 ∧ q.1 < n + n) := by omega
          rw [dite_eq_right hnot, dite_eq_right h1, dite_eq_right h2]
          by_cases hL : q = Fin.last (n + aTot)
          · subst hL; simp
          · rw [Function.update_of_ne hL, ite_eq_right hL, initBasis_apply, dite_eq_right h1]
    have hC1_eval : ∀ c : Bool, (C₁.mapWires e1).eval (ket (copied c)) = ket (after1 c) := by
      intro c
      have hcomp : copied c ∘ e1 =
          Function.update (initBasis (a := a₁) x) (Fin.last (n + a₁)) false := by
        funext s
        rw [Function.comp_apply, he1_apply]
        by_cases h1' : s.1 < n
        · have hneL : s ≠ Fin.last (n + a₁) := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          rw [dite_eq_left h1', Function.update_of_ne hneL, initBasis_apply, dite_eq_left h1']
          dsimp only [copied]; rw [dite_eq_left h1']
        · rw [dite_eq_right h1']
          by_cases h2' : s.1 < n + a₁
          · rw [dite_eq_left h2']
            have hneL : s ≠ Fin.last (n + a₁) := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            have hneN : (⟨2 * n + (s.1 - n), by dsimp only [N, aTot]; omega⟩ : Fin N) ≠
                Fin.last (n + aTot) := fun h => by
              have := congrArg Fin.val h; simp only [Fin.val_last] at this
              dsimp only [aTot] at this; omega
            rw [Function.update_of_ne hneL, initBasis_apply, dite_eq_right h1']
            dsimp only [copied]
            rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right hneN]
          · rw [dite_eq_right h2']
            have hsL : s = Fin.last (n + a₁) := Fin.ext (by simp; omega)
            have hneN : (⟨2 * n + a₁ + a₂, by dsimp only [N, aTot]; omega⟩ : Fin N) ≠
                Fin.last (n + aTot) := fun h => by
              have := congrArg Fin.val h; simp only [Fin.val_last] at this
              dsimp only [aTot] at this; omega
            rw [hsL, Function.update_self]
            dsimp only [copied]
            rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right hneN]
      have hk : ket (copied c) = embedState e1 (copied c)
          (ket (Function.update (initBasis (a := a₁) x) (Fin.last (n + a₁)) false)) := by
        rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl e1 (copied c))]
      rw [hk, LayeredCircuit.eval_mapWires_embedState, ← LayeredCircuit.run_eq_eval_ket,
        (cleanComputes_iff C₁ f₁).mp h1 x false, Bool.false_xor, embedState_ket]
      congr 1; funext q
      have heL : e1 (Fin.last (n + a₁)) = ⟨2 * n + a₁ + a₂, by dsimp only [N, aTot]; omega⟩ := by
        apply Fin.ext; rw [he1_apply]
        rw [dite_eq_right (by simp only [Fin.val_last]; omega),
          dite_eq_right (by simp only [Fin.val_last]; omega)]
      by_cases hq : q = ⟨2 * n + a₁ + a₂, by dsimp only [N, aTot]; omega⟩
      · subst hq; rw [← heL, glue_apply_emb, Function.update_self]; simp [after1, heL]
      · rw [show after1 c q = copied c q from Function.update_of_ne hq _ _]
        by_cases hmem : ∃ s, e1 s = q
        · obtain ⟨s, rfl⟩ := hmem
          have hne : s ≠ Fin.last (n + a₁) := fun h => hq (by rw [← heL, h])
          rw [glue_apply_emb, Function.update_of_ne hne]
          have hs := congrFun hcomp s
          simp only [Function.comp_apply, Function.update_of_ne hne] at hs
          exact hs.symm
        · rw [glue_of_not e1 _ _ (forall_not_of_not_exists hmem)]
    have hC2_eval : ∀ c : Bool, (C₂.mapWires e2).eval (ket (after1 c)) = ket (after2 c) := by
      intro c
      have hcomp : after1 c ∘ e2 =
          Function.update (initBasis (a := a₂) x) (Fin.last (n + a₂)) false := by
        funext s
        have hneO1 : e2 s ≠ ⟨2 * n + a₁ + a₂, by dsimp only [N, aTot]; omega⟩ := fun h => by
          have hv := congrArg Fin.val h
          rw [he2_apply] at hv
          by_cases ha1 : s.1 < n
          · rw [dite_eq_left ha1] at hv; dsimp at hv; omega
          · rw [dite_eq_right ha1] at hv
            by_cases ha2 : s.1 < n + a₂
            · rw [dite_eq_left ha2] at hv; dsimp at hv; omega
            · rw [dite_eq_right ha2] at hv; dsimp at hv; omega
        rw [Function.comp_apply]; dsimp only [after1]; rw [Function.update_of_ne hneO1, he2_apply]
        by_cases h1' : s.1 < n
        · rw [dite_eq_left h1']
          have hneL : s ≠ Fin.last (n + a₂) := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          rw [Function.update_of_ne hneL, initBasis_apply, dite_eq_left h1']
          dsimp only [copied]
          rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          congr 1; apply Fin.ext; dsimp; omega
        · rw [dite_eq_right h1']
          by_cases h2' : s.1 < n + a₂
          · rw [dite_eq_left h2']
            have hneL : s ≠ Fin.last (n + a₂) := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            have hneN : (⟨2 * n + a₁ + (s.1 - n), by dsimp only [N, aTot]; omega⟩ : Fin N) ≠
                Fin.last (n + aTot) := fun h => by
              have := congrArg Fin.val h; simp only [Fin.val_last] at this
              dsimp only [aTot] at this; omega
            rw [Function.update_of_ne hneL, initBasis_apply, dite_eq_right h1']
            dsimp only [copied]
            rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right hneN]
          · rw [dite_eq_right h2']
            have hsL : s = Fin.last (n + a₂) := Fin.ext (by simp; omega)
            have hneN : (⟨2 * n + a₁ + a₂ + 1, by dsimp only [N, aTot]; omega⟩ : Fin N) ≠
                Fin.last (n + aTot) := fun h => by
              have := congrArg Fin.val h; simp only [Fin.val_last] at this
              dsimp only [aTot] at this; omega
            rw [hsL, Function.update_self]
            dsimp only [copied]
            rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right hneN]
      have hk : ket (after1 c) = embedState e2 (after1 c)
          (ket (Function.update (initBasis (a := a₂) x) (Fin.last (n + a₂)) false)) := by
        rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl e2 (after1 c))]
      rw [hk, LayeredCircuit.eval_mapWires_embedState, ← LayeredCircuit.run_eq_eval_ket,
        (cleanComputes_iff C₂ f₂).mp h2 x false, Bool.false_xor, embedState_ket]
      congr 1; funext q
      have heL : e2 (Fin.last (n + a₂)) =
          ⟨2 * n + a₁ + a₂ + 1, by dsimp only [N, aTot]; omega⟩ := by
        apply Fin.ext; rw [he2_apply]
        rw [dite_eq_right (by simp only [Fin.val_last]; omega),
          dite_eq_right (by simp only [Fin.val_last]; omega)]
      by_cases hq : q = ⟨2 * n + a₁ + a₂ + 1, by dsimp only [N, aTot]; omega⟩
      · subst hq; rw [← heL, glue_apply_emb, Function.update_self]; simp [after2, heL]
      · rw [show after2 c q = after1 c q from Function.update_of_ne hq _ _]
        by_cases hmem : ∃ s, e2 s = q
        · obtain ⟨s, rfl⟩ := hmem
          have hne : s ≠ Fin.last (n + a₂) := fun h => hq (by rw [← heL, h])
          rw [glue_apply_emb, Function.update_of_ne hne]
          have hs := congrFun hcomp s
          simp only [Function.comp_apply, Function.update_of_ne hne] at hs
          exact hs.symm
        · rw [glue_of_not e2 _ _ (forall_not_of_not_exists hmem)]
    have hP_eval : ∀ c : Bool, P.eval (ket (initC c)) = ket (after2 c) := fun c => by
      simp only [P, Cpar, LayeredCircuit.eval_comp, LayeredCircuit.eval_parTwo, hCopy_eval,
        hC1_eval, hC2_eval]
    have hTof_eval : CTof.eval (ket (after2 b)) = ket (after2 (b ^^ (f₁ x && f₂ x))) := by
      dsimp only [CTof]
      rw [LayeredCircuit.eval_ofGate, placedGenToffoli_eval_ket]
      have hL_eq : eTof (Fin.last 2) = Fin.last (n + aTot) := by
        rw [heTof_apply, ite_eq_right (by decide), ite_eq_right (by decide)]
      have h0_eq : eTof (0 : Fin 2).castSucc =
          ⟨2 * n + a₁ + a₂, by dsimp only [N, aTot]; omega⟩ := by
        rw [heTof_apply, ite_eq_left (by decide)]
      have h1_eq : eTof (1 : Fin 2).castSucc =
          ⟨2 * n + a₁ + a₂ + 1, by dsimp only [N, aTot]; omega⟩ := by
        rw [heTof_apply, ite_eq_right (by decide), ite_eq_left (by decide)]
      have hdec : decide (∀ i : Fin 2, after2 b (eTof i.castSucc) = true) = (f₁ x && f₂ x) := by
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq, Fin.forall_fin_two, h0_eq, h1_eq, Bool.and_eq_true]
        simp [after2, after1]
      have hb_val : after2 b (Fin.last (n + aTot)) = b := by
        have hne1 : Fin.last (n + aTot) ≠
            (⟨2 * n + a₁ + a₂, by dsimp only [N, aTot]; omega⟩ : Fin N) := fun h => by
          have := congrArg Fin.val h; simp only [Fin.val_last] at this
          dsimp only [aTot] at this; omega
        have hne2 : Fin.last (n + aTot) ≠
            (⟨2 * n + a₁ + a₂ + 1, by dsimp only [N, aTot]; omega⟩ : Fin N) := fun h => by
          have := congrArg Fin.val h; simp only [Fin.val_last] at this
          dsimp only [aTot] at this; omega
        dsimp only [after2, after1]
        rw [Function.update_of_ne hne2, Function.update_of_ne hne1]
        dsimp only [copied]
        rw [dite_eq_right (by simp only [Fin.val_last]; dsimp only [aTot]; omega),
          dite_eq_right (by simp only [Fin.val_last]; dsimp only [aTot]; omega), ite_eq_left rfl]
      rw [hL_eq, hb_val, hdec]
      congr 1; funext q
      by_cases hq : q = Fin.last (n + aTot)
      · subst hq
        have hne1 : Fin.last (n + aTot) ≠
            (⟨2 * n + a₁ + a₂, by dsimp only [N, aTot]; omega⟩ : Fin N) := fun h => by
          have := congrArg Fin.val h; simp only [Fin.val_last] at this
          dsimp only [aTot] at this; omega
        have hne2 : Fin.last (n + aTot) ≠
            (⟨2 * n + a₁ + a₂ + 1, by dsimp only [N, aTot]; omega⟩ : Fin N) := fun h => by
          have := congrArg Fin.val h; simp only [Fin.val_last] at this
          dsimp only [aTot] at this; omega
        rw [Function.update_self]
        dsimp only [after2, after1]
        rw [Function.update_of_ne hne2, Function.update_of_ne hne1]
        dsimp only [copied]
        rw [dite_eq_right (by simp only [Fin.val_last]; dsimp only [aTot]; omega),
          dite_eq_right (by simp only [Fin.val_last]; dsimp only [aTot]; omega), ite_eq_left rfl]
      · rw [Function.update_of_ne hq]
        dsimp only [after2, after1]
        by_cases h2' : q = ⟨2 * n + a₁ + a₂ + 1, by dsimp only [N, aTot]; omega⟩
        · subst h2'; simp
        · rw [Function.update_of_ne h2', Function.update_of_ne h2']
          by_cases h1' : q = ⟨2 * n + a₁ + a₂, by dsimp only [N, aTot]; omega⟩
          · subst h1'; simp
          · rw [Function.update_of_ne h1', Function.update_of_ne h1']
            simp [copied, hq]
    rw [LayeredCircuit.run_eq_eval_ket]
    dsimp only [C]
    rw [LayeredCircuit.eval_comp, LayeredCircuit.eval_comp, hP_eval b, hTof_eval, ← hP_eval,
      LayeredCircuit.eval_dagger_eval]

end Papers.arxiv_2601_03243
