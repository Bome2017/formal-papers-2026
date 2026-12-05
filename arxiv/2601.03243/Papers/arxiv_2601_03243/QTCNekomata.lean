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

public import Papers.arxiv_2601_03243.QTCNekomataBase
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Constant-Depth Polynomial-Size $\mathsf{QTC}$ Nekomata

Proves `exact_qtc_nekomata` (Corollary `cor:exact_qtc0` of `arXiv:2601.03243`) by composing `M`
parallel copies of `qtc_middle_column`, block threshold gates, and row `OR` gates, then applying
exact amplitude amplification.

## Main results

* `Papers.arxiv_2601_03243.exact_qtc_nekomata`: constant-depth `O(n^4)`-size exact `QTC` nekomata.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Quantum Cslib.BitString Finset

/-- Parallel `M`-column + block-threshold + row-`OR` `QTC` circuit (`n ≥ 4`). -/
private theorem qtc_approx_circuit (n M : ℕ) (hn : 4 ≤ n)
    (Col : LayeredCircuit (2 * (4 * n ^ 2) + 1))
    (hColB : Col.IsOver QTCGateSet) (hColD : Col.depth ≤ 8)
    (hColG : Col.gateCount ≤ 4 * (4 * n ^ 2) + 6)
    (hColRun0 : ∀ z : Fin (2 * (4 * n ^ 2) + 1) → Bool,
      z (Fin.last (2 * (4 * n ^ 2))) ≠ false →
        (Col.run (zeroStr (2 * (4 * n ^ 2) + 1))).ofLp z = 0) :
    let k : ℕ := 4 * n; let m : ℕ := 4 * n ^ 2; let N : ℕ := 2 * m
    let mWork : ℕ := M * (N + 1) + M * n
    let blockWeight (i : Fin n) (y : BitString (2 * m)) : ℕ :=
      #{j : Fin (2 * k) | y ⟨i.1 * (2 * k) + j.1, by
        have h1 := Nat.mul_le_mul_right (2 * k) (show i.1 + 1 ≤ n by omega)
        rw [add_mul, one_mul] at h1
        have hN : n * (2 * k) = 2 * m := by dsimp only [m, k]; ring
        have := j.2; omega⟩ = true}
    ∃ (V : LayeredCircuit (n + mWork))
      (stateOfCols : (Fin M → BitString (2 * m)) → Fin (n + mWork) → Bool),
      V.IsOver QTCGateSet ∧ V.depth ≤ 12 ∧
      V.gateCount ≤ M * (4 * m + 6) + M * n + n * (2 * M + 3) ∧
      Function.Injective stateOfCols ∧
      (∀ (Y : Fin M → BitString (2 * m)) (i : Fin n),
        (splitBits (n := n) (m := mWork) (stateOfCols Y)).1 i =
          decide (∃ j : Fin M, k ≤ blockWeight i (Y j))) ∧
      V.run (zeroStr (n + mWork)) =
        ∑ Y : Fin M → BitString (2 * m),
          (∏ j : Fin M, (Col.run (zeroStr (N + 1))).ofLp
            (joinBits (Y j) (fun _ : Fin 1 => false))) • ket (stateOfCols Y) := by
  intro k m N mWork blockWeight
  have hN_eq : N = n * (2 * k) := by dsimp only [N, m, k]; ring
  have hmul_lt : ∀ {a b c d : ℕ}, a < b → c < d → a * d + c < b * d := fun {a b c d} hab hcd => by
    have h1 := Nat.mul_le_mul_right d (show a + 1 ≤ b by omega)
    rw [add_mul, one_mul] at h1; omega
  let totW : ℕ := n + mWork
  let eCol (j : Fin M) : Fin (N + 1) ↪ Fin totW :=
    ⟨fun s => ⟨n + j.1 * (N + 1) + s.1, by
      have := hmul_lt j.2 s.2; dsimp only [totW, mWork]; omega⟩,
     fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have heCol_apply : ∀ (j : Fin M) (s : Fin (N + 1)),
      eCol j s = ⟨n + j.1 * (N + 1) + s.1, by
        have := hmul_lt j.2 s.2; dsimp only [totW, mWork]; omega⟩ := fun _ _ => rfl
  let eBlk (p : Fin (M * n)) : Fin (2 * k + 1) ↪ Fin totW :=
    let j := p.1 / n
    let i := p.1 % n
    ⟨fun s =>
      if hs : s.1 < 2 * k then
        ⟨n + j * (N + 1) + (i * (2 * k) + s.1), by
          have hj : j < M :=
            Nat.div_lt_of_lt_mul (show p.1 < n * M by rw [mul_comm n M]; exact p.2)
          have hi : i < n := Nat.mod_lt p.1 (by omega)
          have hblk : i * (2 * k) + s.1 < N := by
            have := hmul_lt hi hs; rw [hN_eq]; omega
          have := hmul_lt hj (show i * (2 * k) + s.1 < N + 1 by omega)
          dsimp only [totW, mWork]; omega⟩
      else
        ⟨n + M * (N + 1) + p.1, by dsimp only [totW, mWork]; omega⟩,
     fun a b h => by
      have hv := congrArg Fin.val h; dsimp only at hv
      have hj : j < M := Nat.div_lt_of_lt_mul (show p.1 < n * M by rw [mul_comm n M]; exact p.2)
      have hi : i < n := Nat.mod_lt p.1 (by omega)
      by_cases ha : a.1 < 2 * k <;> by_cases hb : b.1 < 2 * k <;>
        simp only [ha, hb, ↓reduceDIte] at hv
      · exact Fin.ext (by omega)
      · have hblk : i * (2 * k) + a.1 < N := by have := hmul_lt hi ha; rw [hN_eq]; omega
        have := hmul_lt hj (show i * (2 * k) + a.1 < N + 1 by omega); omega
      · have hblk : i * (2 * k) + b.1 < N := by have := hmul_lt hi hb; rw [hN_eq]; omega
        have := hmul_lt hj (show i * (2 * k) + b.1 < N + 1 by omega); omega
      · exact Fin.ext (by omega)⟩
  have heBlk_apply : ∀ (p : Fin (M * n)) (s : Fin (2 * k + 1)),
      eBlk p s =
        if hs : s.1 < 2 * k then
          ⟨n + (p.1 / n) * (N + 1) + ((p.1 % n) * (2 * k) + s.1), by
            have hj : p.1 / n < M :=
              Nat.div_lt_of_lt_mul (show p.1 < n * M by rw [mul_comm n M]; exact p.2)
            have hi : p.1 % n < n := Nat.mod_lt p.1 (by omega)
            have hblk : (p.1 % n) * (2 * k) + s.1 < N := by
              have := hmul_lt hi hs; rw [hN_eq]; omega
            have := hmul_lt hj (show (p.1 % n) * (2 * k) + s.1 < N + 1 by omega)
            dsimp only [totW, mWork]; omega⟩
        else
          ⟨n + M * (N + 1) + p.1, by dsimp only [totW, mWork]; omega⟩ := fun _ _ => rfl
  let eOR (i : Fin n) : Fin (M + 1) ↪ Fin totW :=
    ⟨fun s =>
      if hs : s.1 < M then
        ⟨n + M * (N + 1) + (s.1 * n + i.1), by
          have := hmul_lt hs i.2; dsimp only [totW, mWork]; omega⟩
      else ⟨i.1, by dsimp only [totW, mWork]; omega⟩,
     fun a b h => by
      have hv := congrArg Fin.val h; dsimp only at hv
      by_cases ha : a.1 < M <;> by_cases hb : b.1 < M <;> simp only [ha, hb, ↓reduceDIte] at hv
      · have h0 : a.1 * n + i.1 = b.1 * n + i.1 := by omega
        rw [mul_comm a.1 n, mul_comm b.1 n] at h0
        have hdiv := congrArg (· / n) h0
        rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt i.2] at hdiv
        exact Fin.ext hdiv
      · omega
      · omega
      · exact Fin.ext (by omega)⟩
  have heOR_apply : ∀ (i : Fin n) (s : Fin (M + 1)),
      eOR i s =
        if hs : s.1 < M then
          ⟨n + M * (N + 1) + (s.1 * n + i.1), by
            have := hmul_lt hs i.2; dsimp only [totW, mWork]; omega⟩
        else ⟨i.1, by dsimp only [totW, mWork]; omega⟩ := fun _ _ => rfl
  have hCol_disj : ((List.finRange M).map fun j => Col.mapWires (eCol j)).Pairwise
      (fun A B => ∀ g₁ ∈ A.toCircuit, ∀ g₂ ∈ B.toCircuit, PlacedGateDisjoint g₁ g₂) := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange M).imp fun {j₁ j₂} hj =>
      LayeredCircuit.disjoint_mapWires_of_disjoint (fun a b heq => by
        have hv := congrArg Fin.val heq; rw [heCol_apply, heCol_apply] at hv; dsimp only at hv
        have h0 : j₁.1 * (N + 1) + a.1 = j₂.1 * (N + 1) + b.1 := by omega
        rw [mul_comm j₁.1 (N + 1), mul_comm j₂.1 (N + 1)] at h0
        have hq := congrArg (· / (N + 1)) h0
        rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt a.2, Nat.div_eq_of_lt b.2] at hq
        exact hj (Fin.ext (by omega))) _ _
  have hBlk_disj : ((List.finRange (M * n)).map fun p =>
      (LayeredCircuit.ofGate ⟨2 * k + 1, thresholdGate (2 * k) k,
        Function.Embedding.refl _⟩).mapWires (eBlk p)).Pairwise
      (fun A B => ∀ g₁ ∈ A.toCircuit, ∀ g₂ ∈ B.toCircuit, PlacedGateDisjoint g₁ g₂) := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange (M * n)).imp fun {p₁ p₂} hp =>
      LayeredCircuit.disjoint_mapWires_of_disjoint (fun a b heq => by
        have hv := congrArg Fin.val heq; rw [heBlk_apply, heBlk_apply] at hv
        have hj1 : p₁.1 / n < M :=
          Nat.div_lt_of_lt_mul (show p₁.1 < n * M by rw [mul_comm n M]; exact p₁.2)
        have hi1 : p₁.1 % n < n := Nat.mod_lt p₁.1 (by omega)
        have hj2 : p₂.1 / n < M :=
          Nat.div_lt_of_lt_mul (show p₂.1 < n * M by rw [mul_comm n M]; exact p₂.2)
        have hi2 : p₂.1 % n < n := Nat.mod_lt p₂.1 (by omega)
        by_cases ha : a.1 < 2 * k <;> by_cases hb : b.1 < 2 * k <;>
          simp only [ha, hb, ↓reduceDIte] at hv
        · have hblk1 : (p₁.1 % n) * (2 * k) + a.1 < N := by
            have := hmul_lt hi1 ha; rw [hN_eq]; omega
          have hblk2 : (p₂.1 % n) * (2 * k) + b.1 < N := by
            have := hmul_lt hi2 hb; rw [hN_eq]; omega
          have h0 : (p₁.1 / n) * (N + 1) + ((p₁.1 % n) * (2 * k) + a.1) =
              (p₂.1 / n) * (N + 1) + ((p₂.1 % n) * (2 * k) + b.1) := by omega
          rw [mul_comm (p₁.1 / n) (N + 1), mul_comm (p₂.1 / n) (N + 1)] at h0
          have hqj := congrArg (· / (N + 1)) h0
          rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt (show (p₁.1 % n) * (2 * k) + a.1 < N + 1 by omega),
            Nat.div_eq_of_lt (show (p₂.1 % n) * (2 * k) + b.1 < N + 1 by omega),
            add_zero, add_zero] at hqj
          have hrem : (p₁.1 % n) * (2 * k) + a.1 = (p₂.1 % n) * (2 * k) + b.1 := by
            rw [hqj] at hv; omega
          rw [mul_comm (p₁.1 % n) (2 * k), mul_comm (p₂.1 % n) (2 * k)] at hrem
          have hqi := congrArg (· / (2 * k)) hrem
          rw [Nat.mul_add_div (by dsimp only [k]; omega),
            Nat.mul_add_div (by dsimp only [k]; omega),
            Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, add_zero, add_zero] at hqi
          have hdiv1 := Nat.div_add_mod p₁.1 n
          have hdiv2 := Nat.div_add_mod p₂.1 n
          rw [hqj, hqi] at hdiv1
          exact hp (Fin.ext (by omega))
        · have hblk1 : (p₁.1 % n) * (2 * k) + a.1 < N := by
            have := hmul_lt hi1 ha; rw [hN_eq]; omega
          have := hmul_lt hj1 (show (p₁.1 % n) * (2 * k) + a.1 < N + 1 by omega); omega
        · have hblk2 : (p₂.1 % n) * (2 * k) + b.1 < N := by
            have := hmul_lt hi2 hb; rw [hN_eq]; omega
          have := hmul_lt hj2 (show (p₂.1 % n) * (2 * k) + b.1 < N + 1 by omega); omega
        · exact hp (Fin.ext (by omega))) _ _
  have hOR_disj : ((List.finRange n).map fun i => (orCircuit M).mapWires (eOR i)).Pairwise
      (fun A B => ∀ g₁ ∈ A.toCircuit, ∀ g₂ ∈ B.toCircuit, PlacedGateDisjoint g₁ g₂) := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange n).imp fun {i₁ i₂} hi =>
      LayeredCircuit.disjoint_mapWires_of_disjoint (fun a b heq => by
        have hv := congrArg Fin.val heq; rw [heOR_apply, heOR_apply] at hv
        by_cases ha : a.1 < M <;> by_cases hb : b.1 < M <;> simp only [ha, hb, ↓reduceDIte] at hv
        · have hmod := congrArg (· % n) (show a.1 * n + i₁.1 = b.1 * n + i₂.1 by omega)
          rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i₂.2] at hmod
          exact hi (Fin.ext hmod)
        · omega
        · omega
        · exact hi (Fin.ext hv)) _ _
  let ParCol : LayeredCircuit totW :=
    LayeredCircuit.parallel ((List.finRange M).map fun j => Col.mapWires (eCol j)) hCol_disj
  let ParBlk : LayeredCircuit totW :=
    LayeredCircuit.parallel ((List.finRange (M * n)).map fun p =>
      (LayeredCircuit.ofGate ⟨2 * k + 1, thresholdGate (2 * k) k,
        Function.Embedding.refl _⟩).mapWires (eBlk p)) hBlk_disj
  let ParOR : LayeredCircuit totW :=
    LayeredCircuit.parallel ((List.finRange n).map fun i => (orCircuit M).mapWires (eOR i))
      hOR_disj
  let V : LayeredCircuit (n + mWork) := (ParCol.comp ParBlk).comp ParOR
  have hVB : V.IsOver QTCGateSet :=
    LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_comp
        (LayeredCircuit.isOver_parallel _ hCol_disj fun D hD => by
          rcases List.mem_map.mp hD with ⟨j, _, rfl⟩
          exact LayeredCircuit.isOver_mapWires _ hColB)
        (LayeredCircuit.isOver_parallel _ hBlk_disj fun D hD => by
          rcases List.mem_map.mp hD with ⟨p, _, rfl⟩
          exact LayeredCircuit.isOver_mapWires _
            (LayeredCircuit.isOver_ofGate (threshold_mem_QTCGateSet (2 * k) k))))
      (LayeredCircuit.isOver_parallel _ hOR_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨i, _, rfl⟩
        exact LayeredCircuit.isOver_mapWires _ (orCircuit_isOver QACGateSet_subset_QTCGateSet M))
  have hVd : V.depth ≤ 12 := by
    have hd1 : ParCol.depth ≤ 8 :=
      LayeredCircuit.depth_parallel_le _ hCol_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨j, _, rfl⟩
        rw [LayeredCircuit.depth_mapWires]; exact hColD
    have hd2 : ParBlk.depth ≤ 1 :=
      LayeredCircuit.depth_parallel_le _ hBlk_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨p, _, rfl⟩
        rw [LayeredCircuit.depth_mapWires, LayeredCircuit.depth_ofGate]
    have hd3 : ParOR.depth ≤ 3 :=
      LayeredCircuit.depth_parallel_le _ hOR_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨i, _, rfl⟩
        rw [LayeredCircuit.depth_mapWires]; exact orCircuit_depth_le M
    simp only [V, LayeredCircuit.depth_comp]; omega
  have hVg : V.gateCount ≤ M * (4 * m + 6) + M * n + n * (2 * M + 3) := by
    have hg1 : ParCol.gateCount ≤ M * (4 * m + 6) := by
      rw [LayeredCircuit.gateCount_parallel, List.map_map]
      calc ((List.finRange M).map (LayeredCircuit.gateCount ∘ fun j => Col.mapWires (eCol j))).sum
          ≤ ((List.finRange M).map fun _ => 4 * m + 6).sum :=
            List.sum_le_sum fun _ _ => by simp only [Function.comp_apply,
              LayeredCircuit.gateCount_mapWires]; exact hColG
        _ = M * (4 * m + 6) := by simp
    have hg2 : ParBlk.gateCount = M * n := by
      rw [LayeredCircuit.gateCount_parallel, List.map_map]
      have hmap : ((List.finRange (M * n)).map (LayeredCircuit.gateCount ∘ fun p =>
          (LayeredCircuit.ofGate ⟨2 * k + 1, thresholdGate (2 * k) k,
            Function.Embedding.refl _⟩).mapWires (eBlk p))) =
          (List.finRange (M * n)).map fun _ => 1 :=
        List.map_congr_left fun _ _ => by simp
      rw [hmap]; simp
    have hg3 : ParOR.gateCount ≤ n * (2 * M + 3) := by
      rw [LayeredCircuit.gateCount_parallel, List.map_map]
      calc ((List.finRange n).map (LayeredCircuit.gateCount ∘ fun i =>
            (orCircuit M).mapWires (eOR i))).sum
          ≤ ((List.finRange n).map fun _ => 2 * M + 3).sum :=
            List.sum_le_sum fun _ _ => by simp only [Function.comp_apply,
              LayeredCircuit.gateCount_mapWires]; exact orCircuit_gateCount_le M
        _ = n * (2 * M + 3) := by simp
    simp only [V, LayeredCircuit.gateCount_comp]; omega
  -- Compute the exact action of `V` on `|0^{totW}⟩`:
  let colAmp (y : BitString (2 * m)) : ℂ :=
    (Col.run (zeroStr (N + 1))).ofLp (joinBits y (fun _ : Fin 1 => false))
  let stateOfCols (Y : Fin M → BitString (2 * m)) : Fin totW → Bool := fun q =>
    if h1 : q.1 < n then
      decide (∃ j : Fin M, k ≤ blockWeight ⟨q.1, h1⟩ (Y j))
    else if h2 : q.1 < n + M * (N + 1) then
      let off := q.1 - n
      let j : Fin M := ⟨off / (N + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩
      let s := off % (N + 1)
      if hs : s < N then Y j ⟨s, hs⟩ else false
    else
      let p := q.1 - (n + M * (N + 1))
      let j : Fin M := ⟨p / n, Nat.div_lt_of_lt_mul (by
        have : p < M * n := by dsimp only [totW, mWork] at q; omega
        rw [mul_comm]; exact this)⟩
      let i : Fin n := ⟨p % n, Nat.mod_lt p (by omega)⟩
      decide (k ≤ blockWeight i (Y j))
  have hstateOfCols_inj : Function.Injective stateOfCols := by
    intro Y₁ Y₂ heq
    funext j s
    have hq := congrFun heq (eCol j (Fin.castAdd 1 s))
    rw [heCol_apply] at hq
    simp only [stateOfCols, Fin.val_castAdd] at hq
    have h1 : ¬(n + j.1 * (N + 1) + s.1 < n) := by omega
    have h2 : n + j.1 * (N + 1) + s.1 < n + M * (N + 1) := by
      have := hmul_lt j.2 (show s.1 < N + 1 by omega); omega
    simp only [h1, h2, ↓reduceDIte] at hq
    have hdiv : (n + j.1 * (N + 1) + s.1 - n) / (N + 1) = j.1 := by
      rw [show n + j.1 * (N + 1) + s.1 - n = (N + 1) * j.1 + s.1 by rw [mul_comm]; omega,
        Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : (n + j.1 * (N + 1) + s.1 - n) % (N + 1) = s.1 := by
      rw [show n + j.1 * (N + 1) + s.1 - n = j.1 * (N + 1) + s.1 by omega,
        Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hsN : (n + j.1 * (N + 1) + s.1 - n) % (N + 1) < N := by rw [hmod]; exact s.2
    rw [dite_eq_left hsN, dite_eq_left hsN] at hq
    have hjeq : (⟨(n + j.1 * (N + 1) + s.1 - n) / (N + 1),
        Nat.div_lt_of_lt_mul (by rw [mul_comm (N + 1) M]; omega)⟩ : Fin M) = j := Fin.ext hdiv
    have hseq : (⟨(n + j.1 * (N + 1) + s.1 - n) % (N + 1), hsN⟩ : Fin N) = s := Fin.ext hmod
    rw [hjeq, hseq] at hq
    exact hq
  have hstateOfCols_fst : ∀ (Y : Fin M → BitString (2 * m)) (i : Fin n),
      (splitBits (n := n) (m := mWork) (stateOfCols Y)).1 i =
        decide (∃ j : Fin M, k ≤ blockWeight i (Y j)) := fun Y i => by
    simp only [splitBits_fst, stateOfCols, Fin.val_castAdd, i.2, ↓reduceDIte]
  refine ⟨V, stateOfCols, hVB, hVd, hVg, hstateOfCols_inj, hstateOfCols_fst, ?_⟩
  have hV_run_goal : V.run (zeroStr (n + mWork)) =
      ∑ Y : Fin M → BitString (2 * m),
        (∏ j : Fin M, colAmp (Y j)) • ket (stateOfCols Y) := by
    -- First: `ParCol |0^{totW}⟩ = ∑_Y (∏_j colAmp (Y j)) • ket (rawCols Y)`:
    let rawCols (Y : Fin M → BitString (2 * m)) : Fin totW → Bool := fun q =>
      if h1 : n ≤ q.1 ∧ q.1 < n + M * (N + 1) then
        let off := q.1 - n
        let j : Fin M := ⟨off / (N + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩
        let s := off % (N + 1)
        if hs : s < N then Y j ⟨s, hs⟩ else false
      else false
    have hParCol : ParCol.eval (ket (zeroStr totW)) =
        ∑ Y : Fin M → BitString (2 * m), (∏ j : Fin M, colAmp (Y j)) • ket (rawCols Y) := by
      dsimp only [ParCol]
      rw [LayeredCircuit.eval_parallel]
      have hstep : ∀ (l : ℕ) (hl : l ≤ M),
          (LayeredCircuit.concat
            (((List.finRange M).take l).map fun j => Col.mapWires (eCol j))).eval
            (ket (zeroStr totW)) =
          ∑ Y : Fin M → BitString (2 * m),
            (if ∀ j : Fin M, l ≤ j.1 → Y j = zeroStr N then
              ∏ j : Fin M, if j.1 < l then colAmp (Y j) else 1
            else 0) • ket (rawCols Y) := by
        intro l hl
        induction l with
        | zero =>
          simp only [List.take_zero, List.map_nil, LayeredCircuit.concat_nil,
            LayeredCircuit.eval_empty]
          rw [Finset.sum_eq_single (fun _ => zeroStr N)]
          · simp only [Nat.not_lt_zero, ↓reduceIte, implies_true, Finset.prod_const_one, one_smul]
            congr 1; funext q; simp [rawCols]
          · intro Y _ hY
            have hnot : ¬(∀ j : Fin M, 0 ≤ j.1 → Y j = zeroStr N) := fun h =>
              hY (funext fun j => h j (Nat.zero_le _))
            rw [ite_eq_right hnot, zero_smul]
          · intro h; exact absurd (Finset.mem_univ _) h
        | succ l ihl =>
          have hlt : l < (List.finRange M).length := by simp; omega
          rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton,
            qtc_concat_append_eval, ihl (by omega)]
          simp only [LayeredCircuit.concat_cons, LayeredCircuit.concat_nil,
            LayeredCircuit.eval_comp, LayeredCircuit.eval_empty, List.getElem_finRange, map_sum]
          let j₀ : Fin M := ⟨l, hl⟩
          have hCol_zero_sum : Col.run (zeroStr (N + 1)) =
              ∑ y : BitString N, colAmp y • ket (joinBits y (fun _ : Fin 1 => false)) := by
            ext z
            simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, ket_apply]
            by_cases hz : z (Fin.last N) = false
            · let y : BitString N := (splitBits (n := N) (m := 1) z).1
              have hzj : z = joinBits y (fun _ : Fin 1 => false) := by
                funext q; refine Fin.lastCases ?_ (fun i => ?_) q
                · rw [hz, show Fin.last N = Fin.natAdd N 0 from rfl, joinBits_natAdd]
                · simp [y, show i.castSucc = Fin.castAdd 1 i from rfl]
              rw [Finset.sum_eq_single y]
              · rw [ite_eq_left hzj, mul_one]; simp [colAmp, ← hzj]
              · intro y' _ hy'
                have hne : z ≠ joinBits y' (fun _ : Fin 1 => false) := fun h => by
                  apply hy'; funext i
                  have := congrFun (hzj.symm.trans h) (Fin.castAdd 1 i)
                  simpa only [joinBits_castAdd] using this.symm
                rw [ite_eq_right hne, mul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [hColRun0 z hz]; symm
              refine Finset.sum_eq_zero fun y _ => ?_
              have hne : z ≠ joinBits y (fun _ : Fin 1 => false) := fun h => by
                apply hz; rw [h, show Fin.last N = Fin.natAdd N 0 from rfl, joinBits_natAdd]
              rw [ite_eq_right hne, mul_zero]
          have hact : ∀ Y : Fin M → BitString N, (∀ j : Fin M, l ≤ j.1 → Y j = zeroStr N) →
              (Col.mapWires (eCol j₀)).eval (ket (rawCols Y)) =
                ∑ y : BitString N, colAmp y • ket (rawCols (Function.update Y j₀ y)) := by
            intro Y hY
            have hcomp : rawCols Y ∘ eCol j₀ = zeroStr (N + 1) := by
              funext s
              rw [Function.comp_apply, heCol_apply, zeroStr_apply]
              dsimp only [rawCols, j₀]
              have h1 : n ≤ n + l * (N + 1) + s.1 ∧
                  n + l * (N + 1) + s.1 < n + M * (N + 1) := by
                have := hmul_lt hl s.2; omega
              rw [dite_eq_left h1]
              have hdiv : (n + l * (N + 1) + s.1 - n) / (N + 1) = l := by
                rw [show n + l * (N + 1) + s.1 - n = (N + 1) * l + s.1 by rw [mul_comm]; omega,
                  Nat.mul_add_div (by omega), Nat.div_eq_of_lt s.2, add_zero]
              split_ifs with hs
              · have hYj : Y ⟨(n + l * (N + 1) + s.1 - n) / (N + 1),
                    Nat.div_lt_of_lt_mul (by rw [mul_comm (N + 1) M]; omega)⟩ = zeroStr N :=
                  hY ⟨(n + l * (N + 1) + s.1 - n) / (N + 1),
                    Nat.div_lt_of_lt_mul (by rw [mul_comm (N + 1) M]; omega)⟩ (by dsimp only; omega)
                rw [hYj, zeroStr_apply]
              · rfl
            have hk : ket (rawCols Y) =
              embedState (eCol j₀) (rawCols Y) (ket (zeroStr (N + 1))) := by
              rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl (eCol j₀) _)]
            rw [hk, LayeredCircuit.eval_mapWires_embedState, ← LayeredCircuit.run_eq_eval_ket,
              hCol_zero_sum, map_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [map_smul, embedState_ket]
            congr 2; funext q
            by_cases hmem : ∃ s : Fin (N + 1), eCol j₀ s = q
            · obtain ⟨s, rfl⟩ := hmem
              rw [glue_apply_emb, heCol_apply]
              dsimp only [rawCols, j₀]
              have h1 : n ≤ n + l * (N + 1) + s.1 ∧
                  n + l * (N + 1) + s.1 < n + M * (N + 1) := by
                have := hmul_lt hl s.2; omega
              rw [dite_eq_left h1]
              have hdiv : (n + l * (N + 1) + s.1 - n) / (N + 1) = l := by
                rw [show n + l * (N + 1) + s.1 - n = (N + 1) * l + s.1 by rw [mul_comm]; omega,
                  Nat.mul_add_div (by omega), Nat.div_eq_of_lt s.2, add_zero]
              have hmod : (n + l * (N + 1) + s.1 - n) % (N + 1) = s.1 := by
                rw [show n + l * (N + 1) + s.1 - n = l * (N + 1) + s.1 by omega,
                  Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt s.2]
              have hjeq : (⟨(n + l * (N + 1) + s.1 - n) / (N + 1),
                  Nat.div_lt_of_lt_mul (by rw [mul_comm (N + 1) M]; omega)⟩ : Fin M) = j₀ :=
                Fin.ext hdiv
              rw [hjeq, Function.update_self]
              by_cases hs : s.1 < N
              · have hs' : s = Fin.castAdd 1 ⟨s.1, hs⟩ := Fin.ext rfl
                simp only [hmod, hs, ↓reduceDIte]
                conv_lhs => rw [hs']
                rw [joinBits_castAdd]
              · have hs' : s = Fin.natAdd N 0 := Fin.ext (by simp; omega)
                simp only [hmod, hs, ↓reduceDIte]
                conv_lhs => rw [hs']
                rw [joinBits_natAdd]
            · rw [glue_of_not (eCol j₀) _ _ (forall_not_of_not_exists hmem)]
              dsimp only [rawCols]
              split_ifs with h1 hs
              · have hne : (⟨(q.1 - n) / (N + 1),
                    Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩ : Fin M) ≠ j₀ := by
                  intro heq; apply hmem
                  have hdiv : (q.1 - n) / (N + 1) = l := congrArg Fin.val heq
                  refine ⟨⟨(q.1 - n) % (N + 1), Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
                  rw [heCol_apply]; dsimp only [j₀]
                  have hdm := Nat.div_add_mod (q.1 - n) (N + 1)
                  rw [hdiv, mul_comm (N + 1) l] at hdm; omega
                rw [Function.update_of_ne hne]
              · rfl
              · rfl
          -- Collapse the double sum over `(Y, y)` back to a sum over `Y'`:
          have hrewrite : ∀ Y : Fin M → BitString N,
              (Col.mapWires (eCol j₀)).eval
                ((if ∀ j : Fin M, l ≤ j.1 → Y j = zeroStr N then
                  ∏ j : Fin M, if j.1 < l then colAmp (Y j) else 1 else 0) •
                  ket (rawCols Y)) =
              ∑ y : BitString N,
                ((if ∀ j : Fin M, l ≤ j.1 → Y j = zeroStr N then
                  ∏ j : Fin M, if j.1 < l then colAmp (Y j) else 1 else 0) * colAmp y) •
                  ket (rawCols (Function.update Y j₀ y)) := fun Y => by
            rw [map_smul]
            by_cases hY : ∀ j : Fin M, l ≤ j.1 → Y j = zeroStr N
            · rw [hact Y hY, Finset.smul_sum]
              refine Finset.sum_congr rfl fun y _ => by rw [smul_smul]
            · simp [hY]
          refine (Finset.sum_congr rfl fun Y _ => hrewrite Y).trans ?_
          rw [← Finset.sum_product']
          let proj (p : (Fin M → BitString N) × BitString N) : Fin M → BitString N :=
            Function.update p.1 j₀ p.2
          have hfiber : ∀ Y' : Fin M → BitString N,
              ∑ p ∈ Finset.univ.filter (fun p => proj p = Y'),
                ((if ∀ j : Fin M, l ≤ j.1 → p.1 j = zeroStr N then
                  ∏ j : Fin M, if j.1 < l then colAmp (p.1 j) else 1 else 0) * colAmp p.2) •
                  ket (rawCols (proj p)) =
              (if ∀ j : Fin M, l + 1 ≤ j.1 → Y' j = zeroStr N then
                ∏ j : Fin M, if j.1 < l + 1 then colAmp (Y' j) else 1 else 0) •
                ket (rawCols Y') := by
            intro Y'
            let Y0 : Fin M → BitString N := Function.update Y' j₀ (zeroStr N)
            by_cases hY' : ∀ j : Fin M, l + 1 ≤ j.1 → Y' j = zeroStr N
            · rw [ite_eq_left hY']
              rw [Finset.sum_eq_single (Y0, Y' j₀)]
              · have hY0 : ∀ j : Fin M, l ≤ j.1 → Y0 j = zeroStr N := fun j hj => by
                  by_cases hje : j = j₀
                  · subst hje; simp [Y0]
                  · have : j.1 ≠ l := fun h => hje (Fin.ext h)
                    dsimp only [Y0]; rw [Function.update_of_ne hje]; exact hY' j (by omega)
                have hproj : proj (Y0, Y' j₀) = Y' := by
                  dsimp only [proj, Y0]; simp
                rw [hproj, ite_eq_left hY0]
                congr 1
                have hprod_eq : (∏ j : Fin M, if j.1 < l then colAmp (Y0 j) else 1) *
                    colAmp (Y' j₀) = ∏ j : Fin M, if j.1 < l + 1 then colAmp (Y' j) else 1 := by
                  symm
                  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
                  have hj0lt : j₀.1 < l + 1 := by dsimp [j₀]; omega
                  rw [ite_eq_left hj0lt, mul_comm]
                  congr 1
                  symm
                  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
                  have hj0not : ¬(j₀.1 < l) := by dsimp [j₀]; omega
                  rw [ite_eq_right hj0not, one_mul]
                  refine Finset.prod_congr rfl fun j hj => ?_
                  have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
                  have hne1 : j.1 ≠ l := fun h => hne (Fin.ext h)
                  dsimp only [Y0]; rw [Function.update_of_ne hne]
                  refine if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl
                exact hprod_eq
              · intro p hp hne
                have hproj : proj p = Y' := (Finset.mem_filter.mp hp).2
                by_cases hp1 : ∀ j : Fin M, l ≤ j.1 → p.1 j = zeroStr N
                · exfalso; apply hne
                  apply Prod.ext
                  · funext j
                    by_cases hje : j = j₀
                    · subst hje; simp [Y0, hp1 j₀ le_rfl]
                    · dsimp only
                      rw [show Y0 j = Y' j from Function.update_of_ne hje _ _, ← hproj]
                      simp [proj, Function.update_of_ne hje]
                  · rw [← hproj]; simp [proj]
                · simp [hp1]
              · intro hnot
                exfalso; apply hnot
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                dsimp only [proj, Y0]; simp
            · rw [ite_eq_right hY', zero_smul]
              refine Finset.sum_eq_zero fun p hp => ?_
              have hproj : proj p = Y' := (Finset.mem_filter.mp hp).2
              have hnot1 : ¬(∀ j : Fin M, l ≤ j.1 → p.1 j = zeroStr N) := fun hp1 => by
                apply hY'; intro j hj
                have hne : j ≠ j₀ := fun h => by subst h; dsimp [j₀] at hj; omega
                rw [← hproj]; simp only [proj, Function.update_of_ne hne]
                exact hp1 j (by omega)
              simp [hnot1]
          have hbi := Finset.sum_fiberwise_of_maps_to
            (s := Finset.univ) (t := Finset.univ) (g := proj) (fun _ _ => Finset.mem_univ _)
            (f := fun p =>
              ((if ∀ j : Fin M, l ≤ j.1 → p.1 j = zeroStr N then
                ∏ j : Fin M, if j.1 < l then colAmp (p.1 j) else 1 else 0) * colAmp p.2) •
                ket (rawCols (proj p)))
          change ∑ p : (Fin M → BitString N) × BitString N,
              ((if ∀ j : Fin M, l ≤ j.1 → p.1 j = zeroStr N then
                ∏ j : Fin M, if j.1 < l then colAmp (p.1 j) else 1 else 0) * colAmp p.2) •
                ket (rawCols (proj p)) = _
          rw [← hbi]
          exact Finset.sum_congr rfl fun Y' _ => hfiber Y'
      have h := hstep M le_rfl
      rw [List.take_of_length_le (by simp)] at h
      rw [h]
      refine Finset.sum_congr rfl fun Y _ => ?_
      have hlt : ∀ j : Fin M, j.1 < M := fun j => j.2
      simp [hlt]
    -- Second: on each basis state `ket (rawCols Y)`, `ParBlk` followed by `ParOR` yields
    -- `ket (stateOfCols Y)`!
    let blkCols (Y : Fin M → BitString (2 * m)) : Fin totW → Bool := fun q =>
      if h1 : q.1 < n then false
      else stateOfCols Y q
    have hParBlk_ket : ∀ Y : Fin M → BitString (2 * m),
        ParBlk.eval (ket (rawCols Y)) = ket (blkCols Y) := by
      intro Y
      dsimp only [ParBlk]
      rw [LayeredCircuit.eval_parallel]
      have hstep : ∀ (l : ℕ) (hl : l ≤ M * n),
          (LayeredCircuit.concat (((List.finRange (M * n)).take l).map fun p =>
            (LayeredCircuit.ofGate ⟨2 * k + 1, thresholdGate (2 * k) k,
              Function.Embedding.refl _⟩).mapWires (eBlk p))).eval (ket (rawCols Y)) =
          ket (fun q : Fin totW =>
            if n + M * (N + 1) ≤ q.1 ∧ q.1 < n + M * (N + 1) + l then stateOfCols Y q
            else rawCols Y q) := by
        intro l hl
        induction l with
        | zero =>
          simp only [List.take_zero, List.map_nil, LayeredCircuit.concat_nil,
            LayeredCircuit.eval_empty]
          congr 1; funext q; simp
        | succ l ihl =>
          have hlt : l < (List.finRange (M * n)).length := by simp; omega
          rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton,
            qtc_concat_append_eval, ihl (by omega)]
          simp only [LayeredCircuit.concat_cons, LayeredCircuit.concat_nil,
            LayeredCircuit.eval_comp, LayeredCircuit.eval_empty, List.getElem_finRange]
          let p₀ : Fin (M * n) := ⟨l, hl⟩
          let st0 : Fin totW → Bool := fun q =>
            if n + M * (N + 1) ≤ q.1 ∧ q.1 < n + M * (N + 1) + l then stateOfCols Y q
            else rawCols Y q
          have hk : ket st0 = embedState (eBlk p₀) st0 (ket (st0 ∘ eBlk p₀)) := by
            rw [embedState_ket, glue_comp_of_agreeOff (AgreeOff.refl (eBlk p₀) st0)]
          change ((LayeredCircuit.ofGate ⟨2 * k + 1, thresholdGate (2 * k) k,
            Function.Embedding.refl _⟩).mapWires (eBlk p₀)).eval (ket st0) = _
          rw [hk, LayeredCircuit.eval_mapWires_embedState,
            LayeredCircuit.eval_ofGate, placedThresholdGate_eval_ket, embedState_ket]
          let j₀ : Fin M := ⟨l / n, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hl)⟩
          let i₀ : Fin n := ⟨l % n, Nat.mod_lt l (by omega)⟩
          have hbit : ∀ s : Fin (2 * k),
              (st0 ∘ eBlk p₀) s.castSucc =
                Y j₀ ⟨i₀.1 * (2 * k) + s.1, by
                  have h1 := hmul_lt i₀.2 s.2; have h2 : 2 * m = n * (2 * k) := hN_eq; omega⟩ := by
            intro s
            rw [Function.comp_apply, heBlk_apply, dite_eq_left (by simp [s.2])]
            dsimp only [st0, p₀, Fin.val_castSucc]
            have hblk : (l % n) * (2 * k) + s.1 < N := by
              rw [hN_eq]; exact hmul_lt (Nat.mod_lt l (by omega)) s.2
            have h1 : ¬(n + M * (N + 1) ≤ n + (l / n) * (N + 1) + ((l % n) * (2 * k) + s.1) ∧
                n + (l / n) * (N + 1) + ((l % n) * (2 * k) + s.1) < n + M * (N + 1) + l) := by
              have hlt' := hmul_lt j₀.2 (show (l % n) * (2 * k) + s.1 < N + 1 by omega)
              dsimp only [j₀] at hlt'; omega
            have h2 : n ≤ n + (l / n) * (N + 1) + ((l % n) * (2 * k) + s.1) ∧
                n + (l / n) * (N + 1) + ((l % n) * (2 * k) + s.1) < n + M * (N + 1) := by
              have hlt' := hmul_lt j₀.2 (show (l % n) * (2 * k) + s.1 < N + 1 by omega)
              dsimp only [j₀] at hlt'; omega
            rw [ite_eq_right h1]; dsimp only [rawCols]; rw [dite_eq_left h2]
            have hdiv : (n + (l / n) * (N + 1) + ((l % n) * (2 * k) + s.1) - n) / (N + 1) =
              l / n := by
              rw [show n + (l / n) * (N + 1) + ((l % n) * (2 * k) + s.1) - n =
                  (N + 1) * (l / n) + ((l % n) * (2 * k) + s.1) by
                    rw [mul_comm (l / n) (N + 1)]; omega,
                Nat.mul_add_div (by omega),
                Nat.div_eq_of_lt (show (l % n) * (2 * k) + s.1 < N + 1 by omega), add_zero]
            have hmod : (n + (l / n) * (N + 1) + ((l % n) * (2 * k) + s.1) - n) % (N + 1) =
                (l % n) * (2 * k) + s.1 := by
              rw [show n + (l / n) * (N + 1) + ((l % n) * (2 * k) + s.1) - n =
                  (l / n) * (N + 1) + ((l % n) * (2 * k) + s.1) by omega,
                Nat.mul_add_mod_self_right,
                Nat.mod_eq_of_lt (show (l % n) * (2 * k) + s.1 < N + 1 by omega)]
            rw [dite_eq_left (by rw [hmod]; exact hblk)]
            have hj_eq : (⟨(n + (l / n) * (N + 1) + ((l % n) * (2 * k) + s.1) - n) / (N + 1),
                Nat.div_lt_of_lt_mul (by rw [mul_comm (N + 1) M]; omega)⟩ : Fin M) = j₀ :=
              Fin.ext hdiv
            rw [hj_eq]; congr 1; exact Fin.ext hmod
          have hlast_f : (st0 ∘ eBlk p₀) (Fin.last (2 * k)) = false := by
            rw [Function.comp_apply, heBlk_apply, dite_eq_right (by simp)]
            dsimp only [st0, p₀]
            have h1 : ¬(n + M * (N + 1) ≤ n + M * (N + 1) + l ∧
                n + M * (N + 1) + l < n + M * (N + 1) + l) := by omega
            have h2 : ¬(n ≤ n + M * (N + 1) + l ∧ n + M * (N + 1) + l < n + M * (N + 1)) := by
              omega
            rw [ite_eq_right h1]; dsimp only [rawCols]; rw [dite_eq_right h2]
          have hthr_eq :
              Cslib.threshold (2 * k) k (fun s : Fin (2 * k) => (st0 ∘ eBlk p₀) s.castSucc) =
              decide (k ≤ blockWeight i₀ (Y j₀)) := by
            simp_rw [hbit]; rfl
          have heL : eBlk p₀ (Fin.last (2 * k)) = ⟨n + M * (N + 1) + l, by
              dsimp only [totW, mWork]; omega⟩ := by
            apply Fin.ext; simp [eBlk, p₀]
          congr 1; funext q
          by_cases hq : q = ⟨n + M * (N + 1) + l, by dsimp only [totW, mWork]; omega⟩
          · subst hq
            rw [← heL, glue_apply_emb, Function.Embedding.refl_apply, Function.update_self,
              hlast_f, Bool.false_xor]
            simp only [Function.Embedding.refl_apply]
            rw [hthr_eq]
            have hcond : n + M * (N + 1) ≤ (eBlk p₀ (Fin.last (2 * k)) : ℕ) ∧
                (eBlk p₀ (Fin.last (2 * k)) : ℕ) < n + M * (N + 1) + (l + 1) := by
              rw [heL]; dsimp only; omega
            rw [ite_eq_left hcond, heL]
            simp only [stateOfCols, show ¬(n + M * (N + 1) + l < n) by omega,
              show ¬(n + M * (N + 1) + l < n + M * (N + 1)) by omega, ↓reduceDIte]
            have hi_eq : (⟨(n + M * (N + 1) + l - (n + M * (N + 1))) % n,
                Nat.mod_lt _ (by omega)⟩ : Fin n) = i₀ :=
              Fin.ext (by dsimp only [i₀]; rw [Nat.add_sub_cancel_left])
            have hj_eq : (⟨(n + M * (N + 1) + l - (n + M * (N + 1))) / n,
                Nat.div_lt_of_lt_mul (by rw [mul_comm n M]; omega)⟩ : Fin M) = j₀ :=
              Fin.ext (by dsimp only [j₀]; rw [Nat.add_sub_cancel_left])
            rw [hi_eq, hj_eq]
          · by_cases hmem : ∃ s, eBlk p₀ s = q
            · obtain ⟨s, rfl⟩ := hmem
              have hne : s ≠ Fin.last (2 * k) := fun h => hq (by rw [← heL, h])
              rw [glue_apply_emb, Function.Embedding.refl_apply, Function.update_of_ne hne,
                Function.comp_apply]
              have hslt : s.1 < 2 * k := by
                have := s.2; have : s.1 ≠ 2 * k := fun h => hne (Fin.ext h); omega
              have hqlt : (eBlk p₀ s : ℕ) < n + M * (N + 1) := by
                rw [heBlk_apply, dite_eq_left hslt]; dsimp only [p₀]
                have hblk : (l % n) * (2 * k) + s.1 < N := by
                  rw [hN_eq]; exact hmul_lt (Nat.mod_lt l (by omega)) hslt
                have hlt' := hmul_lt j₀.2 (show (l % n) * (2 * k) + s.1 < N + 1 by omega)
                dsimp only [j₀] at hlt'; omega
              have hnot1 : ¬(n + M * (N + 1) ≤ (eBlk p₀ s : ℕ) ∧
                  (eBlk p₀ s : ℕ) < n + M * (N + 1) + l) := by omega
              have hnot2 : ¬(n + M * (N + 1) ≤ (eBlk p₀ s : ℕ) ∧
                  (eBlk p₀ s : ℕ) < n + M * (N + 1) + (l + 1)) := by omega
              simp [st0, hnot1, hnot2]
            · rw [glue_of_not (eBlk p₀) _ _ (forall_not_of_not_exists hmem)]
              have hne_val : q.1 ≠ n + M * (N + 1) + l := fun h => hq (Fin.ext h)
              dsimp only [st0]
              by_cases h1 : n + M * (N + 1) ≤ q.1 ∧ q.1 < n + M * (N + 1) + l
              · simp [h1, show n + M * (N + 1) ≤ q.1 ∧ q.1 < n + M * (N + 1) + (l + 1) by omega]
              · simp [h1, show ¬(n + M * (N + 1) ≤ q.1 ∧
                q.1 < n + M * (N + 1) + (l + 1)) by omega]
      have h := hstep (M * n) le_rfl
      rw [List.take_of_length_le (by simp)] at h
      rw [h]; congr 1; funext q
      dsimp only [blkCols, rawCols, stateOfCols]
      by_cases h1 : q.1 < n
      · simp [h1, show ¬(n + M * (N + 1) ≤ q.1 ∧ q.1 < n + M * (N + 1) + M * n) by omega,
          show ¬(n ≤ q.1 ∧ q.1 < n + M * (N + 1)) by omega]
      · by_cases h2 : q.1 < n + M * (N + 1)
        · simp [h1, h2, show ¬(n + M * (N + 1) ≤ q.1 ∧ q.1 < n + M * (N + 1) + M * n) by omega,
            show n ≤ q.1 ∧ q.1 < n + M * (N + 1) by omega]
        · have hlt : q.1 < n + M * (N + 1) + M * n := by dsimp only [totW, mWork] at q; omega
          simp [h1, h2, show n + M * (N + 1) ≤ q.1 ∧ q.1 < n + M * (N + 1) + M * n by omega]
    have hParOR_ket : ∀ Y : Fin M → BitString (2 * m),
        ParOR.eval (ket (blkCols Y)) = ket (stateOfCols Y) := by
      intro Y
      dsimp only [ParOR]
      rw [LayeredCircuit.eval_parallel]
      have hstep : ∀ (l : ℕ) (hl : l ≤ n),
          (LayeredCircuit.concat (((List.finRange n).take l).map fun i =>
            (orCircuit M).mapWires (eOR i))).eval (ket (blkCols Y)) =
          ket (fun q : Fin totW => if q.1 < l then stateOfCols Y q else blkCols Y q) := by
        intro l hl
        induction l with
        | zero =>
          simp only [List.take_zero, List.map_nil, LayeredCircuit.concat_nil,
            LayeredCircuit.eval_empty]
          congr 1
        | succ l ihl =>
          have hlt : l < (List.finRange n).length := by simp; omega
          rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton,
            qtc_concat_append_eval, ihl (by omega)]
          simp only [LayeredCircuit.concat_cons, LayeredCircuit.concat_nil,
            LayeredCircuit.eval_comp, LayeredCircuit.eval_empty, List.getElem_finRange]
          let i₀ : Fin n := ⟨l, hl⟩
          let st0 : Fin totW → Bool := fun q => if q.1 < l then stateOfCols Y q else blkCols Y q
          have hk : ket st0 = embedState (eOR i₀) st0 (ket (st0 ∘ eOR i₀)) := by
            rw [embedState_ket, glue_comp_of_agreeOff (AgreeOff.refl (eOR i₀) st0)]
          change ((orCircuit M).mapWires (eOR i₀)).eval (ket st0) = _
          rw [hk, LayeredCircuit.eval_mapWires_embedState, orCircuit_eval_ket,
            embedState_ket]
          have hlast_f : (st0 ∘ eOR i₀) (Fin.last M) = false := by
            simp [eOR, st0, blkCols, i₀, show l < n by omega]
          have hbit : ∀ j : Fin M, (st0 ∘ eOR i₀) j.castSucc =
            decide (k ≤ blockWeight i₀ (Y j)) := by
            intro j
            rw [Function.comp_apply, heOR_apply, dite_eq_left (by simp [j.2])]
            dsimp only [st0, blkCols, stateOfCols, Fin.val_castSucc]
            simp only [show ¬(n + M * (N + 1) + (j.1 * n + i₀.1) < l) by omega,
              show ¬(n + M * (N + 1) + (j.1 * n + i₀.1) < n) by omega,
              show ¬(n + M * (N + 1) + (j.1 * n + i₀.1) < n + M * (N + 1)) by omega,
              ↓reduceIte, ↓reduceDIte]
            have hdiv : (n + M * (N + 1) + (j.1 * n + i₀.1) - (n + M * (N + 1))) / n = j.1 := by
              rw [show n + M * (N + 1) + (j.1 * n + i₀.1) - (n + M * (N + 1)) = n * j.1 + i₀.1
                  by rw [mul_comm j.1 n]; omega, Nat.mul_add_div (by omega), Nat.div_eq_of_lt i₀.2,
                add_zero]
            have hmod : (n + M * (N + 1) + (j.1 * n + i₀.1) - (n + M * (N + 1))) % n = i₀.1 := by
              rw [show n + M * (N + 1) + (j.1 * n + i₀.1) - (n + M * (N + 1)) = j.1 * n + i₀.1
                  by omega, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i₀.2]
            have hi_eq : (⟨(n + M * (N + 1) + (j.1 * n + i₀.1) - (n + M * (N + 1))) % n,
                Nat.mod_lt _ (by omega)⟩ : Fin n) = i₀ := Fin.ext hmod
            have hj_eq : (⟨(n + M * (N + 1) + (j.1 * n + i₀.1) - (n + M * (N + 1))) / n,
                Nat.div_lt_of_lt_mul (by
                  have := hmul_lt j.2 i₀.2; rw [mul_comm n M]; omega)⟩ : Fin M) = j := Fin.ext hdiv
            rw [hi_eq, hj_eq]
          have hor_eq : decide (∃ j : Fin M, (st0 ∘ eOR i₀) j.castSucc = true) =
              decide (∃ j : Fin M, k ≤ blockWeight i₀ (Y j)) := by
            simp_rw [hbit]; simp
          have heL : eOR i₀ (Fin.last M) = ⟨l, by dsimp only [totW, mWork]; omega⟩ := by
            apply Fin.ext; simp [eOR, i₀]
          congr 1; funext q
          by_cases hq : q = ⟨l, by dsimp only [totW, mWork]; omega⟩
          · subst hq
            rw [← heL, glue_apply_emb, Function.update_self, hlast_f, Bool.false_xor, hor_eq,
              heL]
            simp [stateOfCols, show l < n by omega, i₀]
          · by_cases hmem : ∃ s, eOR i₀ s = q
            · obtain ⟨s, rfl⟩ := hmem
              have hne : s ≠ Fin.last M := fun h => hq (by rw [← heL, h])
              rw [glue_apply_emb, Function.update_of_ne hne, Function.comp_apply]
              have hslt : s.1 < M := by
                have := s.2; have : s.1 ≠ M := fun h => hne (Fin.ext h); omega
              have hge : n ≤ (eOR i₀ s : ℕ) := by
                rw [heOR_apply, dite_eq_left hslt]; dsimp only; omega
              simp [st0, show ¬((eOR i₀ s : ℕ) < l) by omega,
                show ¬((eOR i₀ s : ℕ) < l + 1) by omega]
            · rw [glue_of_not (eOR i₀) _ _ (forall_not_of_not_exists hmem)]
              have hne : q.1 ≠ l := fun h => hq (Fin.ext h)
              dsimp only [st0]
              by_cases h1 : q.1 < l
              · simp [h1, show q.1 < l + 1 by omega]
              · simp [h1, show ¬(q.1 < l + 1) by omega]
      have h := hstep n le_rfl
      rw [List.take_of_length_le (by simp)] at h
      rw [h]; congr 1; funext q
      by_cases hq : q.1 < n <;> simp [hq, blkCols]
    dsimp only [V]
    rw [LayeredCircuit.run_eq_eval_ket, LayeredCircuit.eval_comp, LayeredCircuit.eval_comp,
      hParCol, map_sum, map_sum]
    refine Finset.sum_congr rfl fun Y _ => by rw [map_smul, hParBlk_ket, map_smul, hParOR_ket]
  exact hV_run_goal

/-- **Exact Constant-Depth Polynomial-Size $\mathsf{QTC}$ Nekomata** (`arXiv:2601.03243`,
Corollary `cor:exact_qtc0`): there exist a constant depth `d` and a polynomially bounded size
function `s(n)` such that for every `n`, there is a depth-`≤ d`, size-`≤ s n` $\mathsf{QTC}$
circuit exactly preparing an `n`-qubit nekomata. -/
theorem exact_qtc_nekomata :
    ∃ (d : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
      ∀ n : ℕ, ∃ (m : ℕ) (U : LayeredCircuit (n + m)),
        U.IsOver QTCGateSet ∧ U.depth ≤ d ∧ U.size ≤ s n ∧
        IsNekomata n m (U.run (zeroStr (n + m))) := by
  -- Constant depth `≤ (2 * (max 12 6 + 5) + 6) * 8 + (max 12 6 + 5) = 337`,
  -- polynomial size `O(n^4)`!
  let sTop (n : ℕ) : ℕ := 2000 * (n + 1) ^ 4 + 1000
  have hsTop_poly : PolynomiallyBounded sTop :=
    ((PolynomiallyBounded.const 2000).mul
      ((PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)).pow 4)).add
      (PolynomiallyBounded.const 1000)
  refine ⟨340, sTop, hsTop_poly, fun n => ?_⟩
  by_cases hn4 : n < 4
  · obtain ⟨U, hUB, hUd, hUg, hUnek⟩ := small_qtc_cat_nekomata n
    refine ⟨1, U, hUB, by omega, ?_, hUnek⟩
    rw [LayeredCircuit.size_eq_gateCount_add]; dsimp only [sTop]
    have hUg1 : U.gateCount ≤ n + 1 := hUg; omega
  · have hn : 4 ≤ n := by omega
    let k : ℕ := 4 * n
    let m : ℕ := 4 * n ^ 2
    let N : ℕ := 2 * m
    have hN_eq : N = n * (2 * k) := by dsimp only [N, m, k]; ring
    let qm : ℝ := (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m
    have hqm_pos : 0 < qm := by
      dsimp only [qm]
      exact div_pos (by exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m)) (by positivity)
    have hqm_hi : qm ≤ 1 / 11 := by
      have hsq := centralBinom_div_four_pow_sq_le m
      have h2m1 : (121 : ℝ) ≤ 2 * (m : ℝ) + 1 := by
        have : 64 ≤ m := by dsimp only [m]; nlinarith
        have : (64 : ℝ) ≤ m := by exact_mod_cast this
        linarith
      have hle : qm ^ 2 ≤ (1 / 11 : ℝ) ^ 2 := by
        calc qm ^ 2 ≤ 1 / (2 * (m : ℝ) + 1) := hsq
          _ ≤ 1 / 121 := one_div_le_one_div_of_le (by norm_num) h2m1
          _ = (1 / 11 : ℝ) ^ 2 := by norm_num
      nlinarith [hqm_pos]
    have hqm_lo : 1 / (2 * (m : ℝ) + 1) ≤ qm := inv_le_centralBinom_div_four_pow m
    -- Choose `M = ⌊1 / (8 * qm)⌋ + 1` columns in parallel:
    let M : ℕ := Nat.floor (1 / (8 * qm)) + 1
    have hM_pos : 1 ≤ M := Nat.succ_pos _
    have hM_le : M ≤ n ^ 2 + 2 := by
      have hdiv : 1 / (8 * qm) ≤ (2 * (m : ℝ) + 1) / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * m + 1)).mp hqm_lo
        linarith
      have hleR : 1 / (8 * qm) ≤ ((n ^ 2 + 1 : ℕ) : ℝ) := by
        have hmR : (m : ℝ) = 4 * (n : ℝ) ^ 2 := by dsimp only [m]; push_cast; ring
        push_cast; linarith
      have hfl : Nat.floor (1 / (8 * qm)) ≤ n ^ 2 + 1 := Nat.floor_le_of_le hleR
      dsimp only [M]; omega
    have hMqm_lo : (1 / 8 : ℝ) ≤ (M : ℝ) * qm := by
      have hlt : 1 / (8 * qm) < (M : ℝ) := by
        dsimp only [M]; push_cast; exact Nat.lt_floor_add_one _
      have := mul_lt_mul_of_pos_right hlt hqm_pos
      have hsimp : 1 / (8 * qm) * qm = 1 / 8 := by field_simp [hqm_pos.ne']
      linarith
    have hMqm_hi : (M : ℝ) * qm ≤ 9 / 40 := by
      have hfl : (Nat.floor (1 / (8 * qm)) : ℝ) ≤ 1 / (8 * qm) :=
        Nat.floor_le (by positivity)
      have hM_eq : (M : ℝ) = (Nat.floor (1 / (8 * qm)) : ℝ) + 1 := by dsimp only [M]; push_cast; rfl
      have h1 : (Nat.floor (1 / (8 * qm)) : ℝ) * qm ≤ 1 / 8 := by
        calc (Nat.floor (1 / (8 * qm)) : ℝ) * qm
            ≤ (1 / (8 * qm)) * qm := mul_le_mul_of_nonneg_right hfl hqm_pos.le
          _ = 1 / 8 := by field_simp [hqm_pos.ne']
      rw [hM_eq, add_mul, one_mul]
      linarith
    -- Build the approximate nekomata circuit `V` on `n + mWork` qubits:
    obtain ⟨Col, hColB, hColD, hColG, hColRun⟩ := qtc_middle_column m
    let mWork : ℕ := M * (N + 1) + M * n
    let blockWeight (i : Fin n) (y : BitString (2 * m)) : ℕ :=
      #{j : Fin (2 * k) | y ⟨i.1 * (2 * k) + j.1, by
        have h1 := Nat.mul_le_mul_right (2 * k) (show i.1 + 1 ≤ n by omega)
        rw [add_mul, one_mul] at h1
        have hN : n * (2 * k) = 2 * m := by dsimp only [m, k]; ring
        have := j.2; omega⟩ = true}
    let colAmp (y : BitString (2 * m)) : ℂ :=
      (Col.run (zeroStr (N + 1))).ofLp (joinBits y (fun _ : Fin 1 => false))
    obtain ⟨V, stateOfCols, hVB, hVd, hVg, hstateOfCols_inj, hstateOfCols_fst, hV_run⟩ :=
      qtc_approx_circuit n M hn Col hColB hColD hColG (fun z hz => by
        rw [hColRun z, ite_eq_right hz])
    -- `a ≥ 11/20 ≥ sin(π/34)` and `b ≥ 1/10 ≥ sin(π/34)`!
    let u0 : Qubits mWork := WithLp.toLp 2 fun w =>
      (V.run (zeroStr (n + mWork))).ofLp (joinBits (zeroStr n) w)
    let u1 : Qubits mWork := WithLp.toLp 2 fun w =>
      (V.run (zeroStr (n + mWork))).ofLp (joinBits (oneStr n) w)
    let ω : Qubits (n + mWork) := WithLp.toLp 2 fun z =>
      if (splitBits z).1 = zeroStr n ∨ (splitBits z).1 = oneStr n then 0
      else (V.run (zeroStr (n + mWork))).ofLp z
    -- Amplitude at `Y = fun _ => zeroStr (2 * m)`:
    have h0_norm : (11 / 20 : ℝ) ≤ ‖u0‖ := by
      let Y0 : Fin M → BitString (2 * m) := fun _ => zeroStr N
      have hY0_first : (splitBits (n := n) (m := mWork) (stateOfCols Y0)).1 = zeroStr n := by
        funext i; rw [hstateOfCols_fst Y0 i, zeroStr_apply, decide_eq_false_iff_not]
        push Not; intro j
        change blockWeight i (Y0 j) < k
        have hbw0 : blockWeight i (zeroStr N) = 0 := by simp [blockWeight]
        rw [show Y0 j = zeroStr N from rfl, hbw0]; dsimp only [k]; omega
      let w0 : Fin mWork → Bool := (splitBits (n := n) (m := mWork) (stateOfCols Y0)).2
      have hval : u0.ofLp w0 = (((1 - 2 * qm) ^ M : ℝ) : ℂ) := by
        have hjoin : joinBits (zeroStr n) w0 = stateOfCols Y0 := by
          rw [← hY0_first, joinBits_splitBits]
        dsimp only [u0]; rw [WithLp.ofLp_toLp, hjoin, hV_run]
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          ket_apply]
        rw [Finset.sum_eq_single Y0]
        · rw [ite_eq_left rfl, mul_one]
          have he : ∀ j : Fin M, colAmp (Y0 j) = ((1 - 2 * qm : ℝ) : ℂ) := fun j => by
            dsimp only [colAmp, Y0, N]
            rw [hColRun]
            have hlast : joinBits (zeroStr (2 * m)) (fun _ : Fin 1 => false) (Fin.last (2 * m)) =
                false := by
              rw [show Fin.last (2 * m) = Fin.natAdd (2 * m) 0 from rfl, joinBits_natAdd]
            rw [ite_eq_left hlast]
            simp [qm]
          rw [Finset.prod_congr rfl fun j _ => he j, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
          push_cast; rfl
        · intro Y _ hY
          have hne : stateOfCols Y0 ≠ stateOfCols Y := fun h => hY (hstateOfCols_inj h).symm
          rw [ite_eq_right hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hge1 : ‖u0.ofLp w0‖ ≤ ‖u0‖ := by
        have hsq : ‖u0.ofLp w0‖ ^ 2 ≤ ‖u0‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.single_le_sum (f := fun w : Fin mWork → Bool => ‖u0.ofLp w‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ w0)
        nlinarith [norm_nonneg (u0.ofLp w0), norm_nonneg u0]
      have hbern : (11 / 20 : ℝ) ≤ (1 - 2 * qm) ^ M := by
        have h1 := one_add_mul_le_pow (a := -(2 * qm)) (by linarith) M
        have heq : 1 + -(2 * qm) = 1 - 2 * qm := by ring
        rw [heq] at h1
        linarith
      rw [hval, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by linarith) M)] at hge1
      linarith
    have h1_norm : (1 / 10 : ℝ) ≤ ‖u1‖ := by
      let G := Finset.univ.filter fun y : BitString (2 * m) => ∀ i : Fin n, k ≤ blockWeight i y
      have h0_notG : zeroStr (2 * m) ∉ G := by
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le]
        refine ⟨⟨0, by omega⟩, ?_⟩
        have : blockWeight ⟨0, by omega⟩ (zeroStr (2 * m)) = 0 := by simp [blockWeight]
        rw [this]; dsimp only [k]; omega
      -- Sum `‖u1.ofLp w‖^2` over the `M * #G` distinct pairs `(j*, y) ∈ Fin M × G` where column
      -- `j*`
      -- is `y` and all other columns are `0^N`:
      let mkY (p : Fin M × BitString (2 * m)) : Fin M → BitString (2 * m) :=
        Function.update (fun _ => zeroStr N) p.1 p.2
      have hmkY_inj : ∀ p₁ ∈ Finset.univ ×ˢ G, ∀ p₂ ∈ Finset.univ ×ˢ G,
          mkY p₁ = mkY p₂ → p₁ = p₂ := by
        intro p₁ hp₁ p₂ hp₂ heq
        have hy₁ : p₁.2 ≠ zeroStr N := fun h => h0_notG (h ▸ (Finset.mem_product.mp hp₁).2)
        have h1 : p₁.1 = p₂.1 := by
          by_contra hne
          have := congrFun heq p₁.1
          simp only [mkY, Function.update_self, Function.update_of_ne hne] at this
          exact hy₁ this
        apply Prod.ext h1
        have := congrFun heq p₁.1
        simp only [mkY, h1, Function.update_self] at this
        exact this
      have hmkY_one : ∀ p ∈ Finset.univ ×ˢ G,
          (splitBits (n := n) (m := mWork) (stateOfCols (mkY p))).1 = oneStr n := by
        intro p hp
        funext i
        rw [hstateOfCols_fst (mkY p) i, oneStr_apply, decide_eq_true_eq]
        refine ⟨p.1, ?_⟩
        simp only [mkY, Function.update_self]
        exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2 i
      have hmkY_amp : ∀ p ∈ Finset.univ ×ˢ G,
          ‖u1.ofLp (splitBits (n := n) (m := mWork) (stateOfCols (mkY p))).2‖ ^ 2 =
            ((1 - 2 * qm) ^ (M - 1)) ^ 2 * (4 * qm * middleFourierProb m p.2) := by
        intro p hp
        have hjoin : joinBits (oneStr n)
            (splitBits (n := n) (m := mWork) (stateOfCols (mkY p))).2 = stateOfCols (mkY p) := by
          rw [← hmkY_one p hp, joinBits_splitBits]
        have hu1_val : u1.ofLp (splitBits (n := n) (m := mWork) (stateOfCols (mkY p))).2 =
            ∏ j : Fin M, colAmp (mkY p j) := by
          dsimp only [u1]; rw [WithLp.ofLp_toLp, hjoin, hV_run]
          simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, ket_apply]
          rw [Finset.sum_eq_single (mkY p)]
          · rw [ite_eq_left rfl, mul_one]
          · intro Y _ hY
            have hne : stateOfCols (mkY p) ≠ stateOfCols Y := fun h =>
              hY (hstateOfCols_inj h).symm
            rw [ite_eq_right hne, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hu1_val, ← Finset.mul_prod_erase _ _ (Finset.mem_univ p.1)]
        have hother : ∏ j ∈ Finset.univ.erase p.1, colAmp (mkY p j) =
            (((1 - 2 * qm) ^ (M - 1) : ℝ) : ℂ) := by
          have he : ∀ j ∈ Finset.univ.erase p.1, colAmp (mkY p j) = ((1 - 2 * qm : ℝ) : ℂ) := by
            intro j hj
            have hne := Finset.ne_of_mem_erase hj
            dsimp only [colAmp, mkY, N]
            rw [Function.update_of_ne hne, hColRun]
            have hlast : joinBits (zeroStr (2 * m)) (fun _ : Fin 1 => false) (Fin.last (2 * m)) =
                false := by
              rw [show Fin.last (2 * m) = Fin.natAdd (2 * m) 0 from rfl, joinBits_natAdd]
            rw [ite_eq_left hlast]; simp [qm]
          rw [Finset.prod_congr rfl he, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ p.1), Finset.card_univ, Fintype.card_fin]
          push_cast; rfl
        have hmain : ‖colAmp (mkY p p.1)‖ ^ 2 = 4 * qm * middleFourierProb m p.2 := by
          dsimp only [colAmp, mkY, N]
          rw [Function.update_self, hColRun]
          have hlast : joinBits p.2 (fun _ : Fin 1 => false) (Fin.last (2 * m)) = false := by
            rw [show Fin.last (2 * m) = Fin.natAdd (2 * m) 0 from rfl, joinBits_natAdd]
          have hne0 : p.2 ≠ zeroStr (2 * m) := fun h => h0_notG (h ▸ (Finset.mem_product.mp hp).2)
          rw [ite_eq_left hlast, splitBits_joinBits, ite_eq_right hne0]
          simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
          dsimp only [qm]
          rw [middleFourierProb_eq]
          have hch_ne : (Nat.choose (2 * m) m : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.choose_pos (by omega : m ≤ 2 * m)).ne'
          have h4_ne : (4 : ℝ) ^ m ≠ 0 := by positivity
          field_simp [hch_ne, h4_ne]
          ring
        rw [hother, norm_mul, mul_pow, hmain, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm]
      have hsq_ge : (1 / 100 : ℝ) ≤ ‖u1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        let emb : Fin M × BitString (2 * m) → Fin mWork → Bool :=
          fun p => (splitBits (n := n) (m := mWork) (stateOfCols (mkY p))).2
        have hsum_le : ∑ p ∈ Finset.univ ×ˢ G, ‖u1.ofLp (emb p)‖ ^ 2 ≤
            ∑ w : Fin mWork → Bool, ‖u1.ofLp w‖ ^ 2 := by
          rw [← Finset.sum_image (f := fun w => ‖u1.ofLp w‖ ^ 2) (g :=
            emb) (fun p₁ hp₁ p₂ hp₂ heq => by
            have hs : stateOfCols (mkY p₁) = stateOfCols (mkY p₂) := by
              rw [← joinBits_splitBits (stateOfCols (mkY p₁)),
                ← joinBits_splitBits (stateOfCols (mkY p₂)),
                hmkY_one p₁ hp₁, hmkY_one p₂ hp₂]
              exact congrArg (joinBits (oneStr n)) heq
            exact hmkY_inj p₁ hp₁ p₂ hp₂ (hstateOfCols_inj hs))]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => sq_nonneg _
        have hsum_val : ∑ p ∈ Finset.univ ×ˢ G, ‖u1.ofLp (emb p)‖ ^ 2 =
            (M : ℝ) * ((1 - 2 * qm) ^ (M - 1)) ^ 2 * (4 * qm) *
              (∑ y ∈ G, middleFourierProb m y) := by
          rw [Finset.sum_congr rfl fun p hp => hmkY_amp p hp, Finset.sum_product]
          simp_rw [← Finset.mul_sum]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        have hbern : (11 / 20 : ℝ) ≤ (1 - 2 * qm) ^ (M - 1) := by
          have h1 := one_add_mul_le_pow (a := -(2 * qm)) (by linarith) (M - 1)
          have heq : 1 + -(2 * qm) = 1 - 2 * qm := by ring
          rw [heq] at h1
          have hM1 : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
          have h2 : ((M - 1 : ℕ) : ℝ) * (2 * qm) ≤ (M : ℝ) * (2 * qm) :=
            mul_le_mul_of_nonneg_right hM1 (by positivity)
          linarith
        have hG_ge := middleFourierProb_good_ge hn
        have hMqm4 : (1 / 2 : ℝ) ≤ (M : ℝ) * (4 * qm) := by linarith
        have hsq_b : (121 / 400 : ℝ) ≤ ((1 - 2 * qm) ^ (M - 1)) ^ 2 := by nlinarith
        have hprod1 : (1 / 2 : ℝ) * (121 / 400 : ℝ) ≤
            ((M : ℝ) * (4 * qm)) * ((1 - 2 * qm) ^ (M - 1)) ^ 2 :=
          mul_le_mul hMqm4 hsq_b (by norm_num) (by positivity)
        have hprod2 : (1 / 2 : ℝ) * (121 / 400 : ℝ) * (1 / 12 : ℝ) ≤
            ((M : ℝ) * (4 * qm) * ((1 - 2 * qm) ^ (M - 1)) ^ 2) *
              (∑ y ∈ G, middleFourierProb m y) :=
          mul_le_mul hprod1 hG_ge (by norm_num) (by positivity)
        have heq_rhs : (M : ℝ) * ((1 - 2 * qm) ^ (M - 1)) ^ 2 * (4 * qm) *
            (∑ y ∈ G, middleFourierProb m y) =
            ((M : ℝ) * (4 * qm) * ((1 - 2 * qm) ^ (M - 1)) ^ 2) *
              (∑ y ∈ G, middleFourierProb m y) := by ring
        linarith
      nlinarith [norm_nonneg u1]
    -- Apply `nekomata_of_approx_nekomata` with `k_amp = 8` (`sin (π / 34) ≤ π / 34 < 1 / 10`)!
    have hsin_le : Real.sin (Real.pi / (4 * (8 : ℕ) + 2)) ≤ 1 / 10 := by
      have hpos : 0 ≤ Real.pi / (4 * ((8 : ℕ) : ℝ) + 2) := by positivity
      have h1 : Real.sin (Real.pi / (4 * ((8 : ℕ) : ℝ) + 2)) ≤ Real.pi / 34 := by
        have := Real.sin_le hpos
        linarith
      have hpi := Real.pi_lt_d2
      linarith
    have h0_pos : 0 < ‖u0‖ := by linarith
    have h1_pos : 0 < ‖u1‖ := by linarith
    let φ₀ : Qubits mWork := ((‖u0‖ : ℂ)⁻¹) • u0
    let φ₁ : Qubits mWork := ((‖u1‖ : ℂ)⁻¹) • u1
    have hφ₀ : ‖φ₀‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ h0_pos.ne']
    have hφ₁ : ‖φ₁‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ h1_pos.ne']
    have hω : ∀ z : Fin (n + mWork) → Bool,
        (splitBits z).1 = zeroStr n ∨ (splitBits z).1 = oneStr n → ω.ofLp z = 0 := fun z hz => by
      simp [ω, hz]
    have hV_decomp : V.run (zeroStr (n + mWork)) =
        (‖u0‖ : ℂ) • tensorState (ket (zeroStr n)) φ₀ +
          (‖u1‖ : ℂ) • tensorState (ket (oneStr n)) φ₁ + ω := by
      ext z
      have h01 : zeroStr n ≠ oneStr n := fun h => by
        have := congrFun h ⟨0, by omega⟩; simp at this
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        tensorState_apply, ket_apply, ω, φ₀, φ₁]
      by_cases h0 : (splitBits z).1 = zeroStr n
      · have hjoin : joinBits (zeroStr n) (splitBits z).2 = z := by rw [← h0, joinBits_splitBits]
        have hu0_val : u0.ofLp (splitBits z).2 = (V.run (zeroStr (n + mWork))).ofLp z := by
          dsimp only [u0]; rw [WithLp.ofLp_toLp, hjoin]
        simp only [h0, h01, ↓reduceIte, one_mul, zero_mul, mul_zero, add_zero, true_or, hu0_val]
        have hne : (‖u0‖ : ℂ) ≠ 0 := by exact_mod_cast h0_pos.ne'
        field_simp [hne]
      · by_cases h1 : (splitBits z).1 = oneStr n
        · have hjoin : joinBits (oneStr n) (splitBits z).2 = z := by rw [← h1, joinBits_splitBits]
          have hu1_val : u1.ofLp (splitBits z).2 = (V.run (zeroStr (n + mWork))).ofLp z := by
            dsimp only [u1]; rw [WithLp.ofLp_toLp, hjoin]
          simp only [h1, h01.symm, ↓reduceIte, one_mul, zero_mul, mul_zero, zero_add, add_zero,
            or_true, hu1_val]
          have hne : (‖u1‖ : ℂ) ≠ 0 := by exact_mod_cast h1_pos.ne'
          field_simp [hne]
        · simp [h0, h1]
    obtain ⟨C, hCB, hCd, hCg, hCnek⟩ :=
      nekomata_of_approx_nekomata QACGateSet_subset_QTCGateSet gateSetInvClosed_QTC V hVB hφ₀ hφ₁
        hω hV_decomp 8 (hsin_le.trans (by linarith)) (hsin_le.trans h1_norm)
    refine ⟨mWork + 3, C, hCB, ?_, ?_, hCnek⟩
    · have : max V.depth 6 ≤ 12 := max_le hVd (by omega)
      omega
    · rw [LayeredCircuit.size_eq_gateCount_add]
      have hM_mul : M * m ≤ (n ^ 2 + 2) * (4 * n ^ 2) := Nat.mul_le_mul_right m hM_le
      have hM_n : M * n ≤ (n ^ 2 + 2) * n := Nat.mul_le_mul_right n hM_le
      have hN_le : N = 8 * n ^ 2 := by dsimp only [N, m]; ring
      have hM_N : M * (N + 1) ≤ (n ^ 2 + 2) * (8 * n ^ 2 + 1) := by
        rw [hN_le]; exact Nat.mul_le_mul_right _ hM_le
      have hn4_exp : (n + 1) ^ 4 = n ^ 4 + 4 * n ^ 3 + 6 * n ^ 2 + 4 * n + 1 := by ring
      have hn4_poly : (n ^ 2 + 2) * (8 * n ^ 2 + 1) ≤ 10 * (n + 1) ^ 4 := by
        have h1 : (n ^ 2 + 2) * (8 * n ^ 2 + 1) = 8 * n ^ 4 + 17 * n ^ 2 + 2 := by ring
        omega
      have hn4_poly1 : (n ^ 2 + 2) * (4 * n ^ 2) ≤ 6 * (n + 1) ^ 4 := by
        have h1 : (n ^ 2 + 2) * (4 * n ^ 2) = 4 * n ^ 4 + 8 * n ^ 2 := by ring
        omega
      have hn4_poly2 : (n ^ 2 + 2) * n ≤ (n + 1) ^ 4 := by
        have h1 : (n ^ 2 + 2) * n = n ^ 3 + 2 * n := by ring
        omega
      have hn4_M : M ≤ (n + 1) ^ 4 := by omega
      have hn4_n : n ≤ (n + 1) ^ 4 := by omega
      have hV1 : M * (4 * m + 6) = 4 * (M * m) + 6 * M := by ring
      have hV2 : n * (2 * M + 3) = 2 * (M * n) + 3 * n := by ring
      change V.gateCount ≤ M * (4 * m + 6) + M * n + n * (2 * M + 3) at hVg
      have hVg_bd : V.gateCount ≤ 40 * (n + 1) ^ 4 := by omega
      have hMN_eq : M * (2 * (4 * n ^ 2) + 1) = M * (N + 1) := rfl
      have hmWork_bd : mWork ≤ 11 * (n + 1) ^ 4 := by
        change M * (N + 1) + M * n ≤ 11 * (n + 1) ^ 4; omega
      dsimp only [sTop]
      omega

end Papers.arxiv_2601_03243
