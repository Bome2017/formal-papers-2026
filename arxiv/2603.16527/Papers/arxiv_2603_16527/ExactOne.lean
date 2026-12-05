module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Claudon, Alexis Lucas, Jean-Philip
   Piquemal, César Feniou, Julien Zylberman, "Logarithmic-depth quantum state preparation of
   polynomials", arXiv:2603.16527, https://arxiv.org/abs/2603.16527. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16527.CircuitDepth
public import Papers.arxiv_2603_16527.ClampedWeight
public import Papers.arxiv_2603_16527.ClassicalCircuit
public import Papers.arxiv_2603_16527.LinearOperator
public import Papers.arxiv_2603_16527.MCX

/-!
# Two-Ancilla Logarithmic-Depth EXACT-One Oracle `E_n` and Prepare Circuit `Ψ_n`

This module formalizes Proposition `E_n` (`main.tex` lines 736–833), Theorem 3 (`main.tex`
lines 159–168), and Corollary `Ψ_n` (`main.tex` lines 837–843) of `arXiv:2603.16527`:
1. The EXACT-one (one-hot) oracle `E_n` computing `f_n(x) = [∑ x_i = 1]` in `O(log n)` depth and
   `O(n)` size using only `2` zeroed ancillae via a 3-way partition and conditionally clean
   ancillae (`exists_whiteMCXLogDepth_on` + `exists_circuitG_on`).
2. The logarithmic-depth `PREPARE` unitary `Ψ_n` preparing `|ψ_n⟩|00⟩` from `|0⟩^{⊗(n+3)}` using
   `2` ancillae.

## Main definitions

* `Papers.arxiv_2603_16527.withZeroAnc`: tensor an `n`-qubit state with `k` zeroed ancillae.

## Main results

* `Papers.arxiv_2603_16527.prop_circuitEn`: Proposition `E_n` (`main.tex` lines 736–744).
* `Papers.arxiv_2603_16527.thm_exactOne`: Theorem 3 (`main.tex` lines 159–168).
* `Papers.arxiv_2603_16527.cor_circuitPsi`: Corollary `Ψ_n` (`main.tex` lines 837–843).
-/

public section

namespace Papers.arxiv_2603_16527

open Cslib.Quantum

/-! ### Conditionally-clean-ancilla block gadgets for `E_n` -/

/-- One-block conditionally-clean-ancilla gadget (`|B| ≥ 2`): given block `B`, remaining input
wires `O` with `2 * |B| - 3 + |B| % 2 ≤ |O|`, target `t`, and two clean ancillae `a1, a2`,
computes `t ↦ t ^^ (exactOne B && allZero O)` in `O(log n)` depth and `O(n)` size, restoring
all other wires unconditionally. -/
private theorem exists_blockExactOne {N : ℕ} (B O : List (Fin N)) (t a1 a2 : Fin N)
    (hB2 : 2 ≤ B.length)
    (hOlen : 2 * B.length - 3 + B.length % 2 ≤ O.length)
    (hnd : (B ++ O ++ [t, a1, a2]).Nodup) :
    ∃ C : ClassicalCircuit N,
      C.depth ≤ 36 * Nat.log 2 O.length + 20 * Nat.clog 2 B.length + 47 ∧
      C.size ≤ 28 * O.length + 32 * B.length + 21 ∧
      ∀ s : Fin N → Bool, s a1 = false → s a2 = false →
        C.run s = Function.update s t
          (s t ^^ (decide (listWeight B s = 1) && O.all fun q => !s q)) := by
  have hO1 : 1 ≤ O.length := by omega
  rcases O with _ | ⟨o0, Orest⟩
  · simp at hO1
  let ancNeed := 2 * (B.length - 2) + B.length % 2
  let ancs := Orest.take ancNeed
  have hancs_len : ancs.length = ancNeed := by
    simp only [ancs, List.length_take]; simp at hOlen; omega
  have hnd_w : ((o0 :: Orest) ++ [a1, a2]).Nodup := by
    have hsub : ((o0 :: Orest) ++ [a1, a2]).Sublist (B ++ (o0 :: Orest) ++ [t, a1, a2]) := by
      simp only [List.append_assoc]
      exact (List.nil_sublist B).append
        (List.Sublist.cons_cons o0
          (List.Sublist.append (List.Sublist.refl Orest)
            (List.Sublist.cons t (List.Sublist.refl [a1, a2]))))
    exact hnd.sublist hsub
  rcases exists_whiteMCXLogDepth_on (o0 :: Orest) a1 a2 hnd_w with
    ⟨W, hWd, hWs, hWw, hWrun⟩
  have hnd_g : (B ++ [a1, o0] ++ ancs).Nodup := by
    have hsub : (B ++ o0 :: ancs ++ [a1]).Sublist (B ++ (o0 :: Orest) ++ [t, a1, a2]) := by
      simp only [List.append_assoc]
      refine List.Sublist.append (List.Sublist.refl _) ?_
      exact List.Sublist.cons_cons o0
        (List.Sublist.append (List.take_sublist ancNeed Orest)
          (List.Sublist.cons t (List.Sublist.cons_cons a1 (List.Sublist.cons a2 .slnil))))
    have hperm : (B ++ [a1, o0] ++ ancs).Perm (B ++ o0 :: ancs ++ [a1]) := by
      have h1 : ([a1, o0] ++ ancs).Perm ((o0 :: ancs) ++ [a1]) := by
        change (a1 :: (o0 :: ancs)).Perm ((o0 :: ancs) ++ [a1])
        exact (List.perm_append_singleton a1 (o0 :: ancs)).symm
      simpa [List.append_assoc] using List.Perm.append_left B h1
    exact hperm.nodup_iff.mpr (hnd.sublist hsub)
  rcases exists_circuitG_on B a1 o0 ancs hB2 hancs_len hnd_g with
    ⟨G, hGd, hGs, hGw, hGrun⟩
  have hnd3 : ([t, a1, a2]).Nodup :=
    hnd.sublist ((List.nil_sublist (B ++ (o0 :: Orest))).append (List.Sublist.refl _))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd3
  have ha12 : a1 ≠ a2 := hnd3.2.1
  have ha1t : a1 ≠ t := Ne.symm hnd3.1.1
  have ha2t : a2 ≠ t := Ne.symm hnd3.1.2
  let tof : ClassicalGate N := .toffoli a1 a2 t ha12 ha1t ha2t
  let Fwd := W.append G
  let C := (Fwd.append (ClassicalCircuit.single tof)).append Fwd.reverse
  have ht_not_mem_BO : t ∉ B ++ (o0 :: Orest) := by
    rw [List.nodup_append] at hnd
    exact fun hm => hnd.2.2 t hm t (by simp) rfl
  have ha2_not_mem_BO : a2 ∉ B ++ (o0 :: Orest) := by
    rw [List.nodup_append] at hnd
    exact fun hm => hnd.2.2 a2 hm a2 (by simp) rfl
  have ht_not_Fwd : ∀ A ∈ Fwd.layers, ∀ g ∈ A.gates, t ∉ g.wireSet := by
    intro A hA g hg htmem
    simp only [Fwd, ClassicalCircuit.layers_append, List.mem_append] at hA
    rcases hA with hAW | hAG
    · rcases hWw A hAW g hg t htmem with hO | h | h
      · exact ht_not_mem_BO (List.mem_append_right _ hO)
      · exact ha1t h.symm
      · exact ha2t h.symm
    · rcases hGw A hAG g hg t htmem with hB | h | h | hA'
      · exact ht_not_mem_BO (List.mem_append_left _ hB)
      · exact ha1t h.symm
      · exact ht_not_mem_BO (List.mem_append_right _ (by simp [h]))
      · exact ht_not_mem_BO (List.mem_append_right _
          (List.mem_cons_of_mem o0 (List.mem_of_mem_take hA')))
  have ha2_not_G : ∀ A ∈ G.layers, ∀ g ∈ A.gates, g.target ≠ a2 := by
    intro A hA g hg heq
    rcases hGw A hA g hg g.target g.target_mem_wireSet with hB | h | h | hA'
    · exact ha2_not_mem_BO (List.mem_append_left _ (by rw [← heq]; exact hB))
    · exact ha12 (h.symm.trans heq)
    · exact ha2_not_mem_BO (List.mem_append_right _ (by rw [← heq]; simp [h]))
    · exact ha2_not_mem_BO (List.mem_append_right _
        (List.mem_cons_of_mem o0 (List.mem_of_mem_take (by rw [← heq]; exact hA'))))
  refine ⟨C, ?_, ?_, ?_⟩
  · simp only [C, Fwd, ClassicalCircuit.depth_append, ClassicalCircuit.depth_single,
      ClassicalCircuit.depth_reverse]
    omega
  · simp only [C, Fwd, ClassicalCircuit.size_append, ClassicalCircuit.size_single,
      ClassicalCircuit.size_reverse]
    omega
  · intro s ha1 ha2
    have ht_not_t : ∀ A ∈ Fwd.layers, ∀ g ∈ A.gates, g.target ≠ tof.target := by
      intro A hA g hg heq
      rw [ClassicalGate.target_toffoli] at heq
      exact ht_not_Fwd A hA g hg (by rw [← heq]; exact g.target_mem_wireSet)
    have htw : ∀ A ∈ Fwd.layers, ∀ g ∈ A.gates, tof.target ∉ g.wireSet := by
      rw [ClassicalGate.target_toffoli]; exact ht_not_Fwd
    have hsnd := ClassicalCircuit.run_sandwich_single Fwd tof ht_not_t htw s
    change ((Fwd.append (ClassicalCircuit.single tof)).append Fwd.reverse).run s = _
    rw [hsnd, ClassicalGate.target_toffoli, ClassicalGate.step_toffoli, Function.update_self]
    have hFwd_t : Fwd.run s t = s t := Fwd.run_of_not_target s fun A hA g hg heq =>
      ht_not_Fwd A hA g hg (by rw [← heq]; exact g.target_mem_wireSet)
    have hW_s : W.run s = Function.update s a2 ((o0 :: Orest).all fun q => !s q) := by
      rw [hWrun s ha1, ha2, Bool.false_xor]
    have hFwd_a2 : Fwd.run s a2 = (o0 :: Orest).all fun q => !s q := by
      simp only [Fwd, ClassicalCircuit.run_append]
      rw [G.run_of_not_target _ ha2_not_G, hW_s, Function.update_self]
    rw [hFwd_t, hFwd_a2]
    cases hall : (o0 :: Orest).all fun q => !s q
    · simp
    · simp only [Bool.and_true]
      have hall_zero : ∀ q ∈ (o0 :: Orest), s q = false := by
        intro q hq
        have := List.all_eq_true.mp hall q hq
        simpa using this
      have hWs_zero : ∀ q ∈ B ++ (o0 :: Orest), W.run s q = s q := fun q hq => by
        rw [hW_s, Function.update_of_ne (fun h => ha2_not_mem_BO (by rw [← h]; exact hq))]
      have hG_a1 : G.run (W.run s) a1 = decide (listWeight B s = 1) := by
        have hWa1 : W.run s a1 = false := by rw [hW_s, Function.update_of_ne ha12, ha1]
        have hWo0 : W.run s o0 = false := by
          rw [hWs_zero o0 (List.mem_append_right _ (by simp)), hall_zero o0 (by simp)]
        have hWancs : ∀ a ∈ ancs, W.run s a = false := fun a ha => by
          have haO : a ∈ o0 :: Orest := List.mem_cons_of_mem o0 (List.mem_of_mem_take ha)
          rw [hWs_zero a (List.mem_append_right _ haO), hall_zero a haO]
        rw [hGrun (W.run s) hWa1 hWo0 hWancs]
        have ha1_ne_o0 : a1 ≠ o0 := by
          have hnd_g' : ([a1, o0]).Nodup := by
            have hsub : ([a1, o0]).Sublist (B ++ [a1, o0] ++ ancs) := by
              rw [List.append_assoc]
              exact (List.nil_sublist B).append (List.sublist_append_left [a1, o0] ancs)
            exact hnd_g.sublist hsub
          simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true] at hnd_g'
          exact hnd_g'.1
        rw [Function.update_of_ne ha1_ne_o0, Function.update_self]
        have hcw : listClampedWeight B (W.run s) = listClampedWeight B s :=
          listClampedWeight_congr fun q hq => hWs_zero q (List.mem_append_left _ hq)
        rw [hcw, encodeWeightBit0_listClampedWeight]
      simp only [Fwd, ClassicalCircuit.run_append, hG_a1]

/-- Single-wire gadget (`|B| = 1`): given wire `q`, remaining wires `O`, target `t`, and two
clean ancillae `a1, a2`, flips `t` iff `s q = true` and all wires in `O` are `false`. -/
private theorem exists_singleWireExactOne {N : ℕ} (q : Fin N) (O : List (Fin N)) (t a1 a2 : Fin N)
    (hnd : (q :: O ++ [t, a1, a2]).Nodup) :
    ∃ C : ClassicalCircuit N,
      C.depth ≤ 36 * Nat.log 2 O.length + 25 ∧
      C.size ≤ 28 * O.length + 21 ∧
      ∀ s : Fin N → Bool, s a1 = false → s a2 = false →
        C.run s = Function.update s t (s t ^^ (s q && O.all fun w => !s w)) := by
  have hnd_w : (O ++ [a1, a2]).Nodup := by
    have hsub : (O ++ [a1, a2]).Sublist (q :: O ++ [t, a1, a2]) :=
      List.Sublist.cons q (List.Sublist.append (List.Sublist.refl _)
        (List.Sublist.cons t (List.Sublist.refl _)))
    exact hnd.sublist hsub
  rcases exists_whiteMCXLogDepth_on O a1 a2 hnd_w with ⟨W, hWd, hWs, hWw, hWrun⟩
  have hnd4 : ([q, t, a1, a2]).Nodup :=
    hnd.sublist (List.Sublist.cons_cons q
      ((List.nil_sublist O).append (List.Sublist.refl _)))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd4
  let tof : ClassicalGate N := .toffoli q a2 t hnd4.1.2.2 hnd4.1.1 (Ne.symm hnd4.2.1.2)
  let C := (W.append (ClassicalCircuit.single tof)).append W.reverse
  have ht_not_O : t ∉ O := by
    have hsub : (O ++ [t]).Sublist (q :: O ++ [t, a1, a2]) :=
      List.Sublist.cons q (List.Sublist.append (List.Sublist.refl _)
        (List.Sublist.cons_cons t (List.nil_sublist _)))
    have hnd_ot := hnd.sublist hsub
    rw [List.nodup_append] at hnd_ot
    exact fun hm => hnd_ot.2.2 t hm t (by simp) rfl
  have htw : ∀ A ∈ W.layers, ∀ g ∈ A.gates, tof.target ∉ g.wireSet := by
    rw [ClassicalGate.target_toffoli]
    intro A hA g hg hmem
    rcases hWw A hA g hg t hmem with hO | h | h
    · exact ht_not_O hO
    · exact hnd4.2.1.1 h
    · exact hnd4.2.1.2 h
  refine ⟨C, ?_, ?_, ?_⟩
  · simp only [C, ClassicalCircuit.depth_append, ClassicalCircuit.depth_single,
      ClassicalCircuit.depth_reverse]; omega
  · simp only [C, ClassicalCircuit.size_append, ClassicalCircuit.size_single,
      ClassicalCircuit.size_reverse]; omega
  · intro s ha1 ha2
    have ht_not_t : ∀ A ∈ W.layers, ∀ g ∈ A.gates, g.target ≠ tof.target := fun A hA g hg heq =>
      htw A hA g hg (by rw [← heq]; exact g.target_mem_wireSet)
    have hsnd := ClassicalCircuit.run_sandwich_single W tof ht_not_t htw s
    change ((W.append (ClassicalCircuit.single tof)).append W.reverse).run s = _
    rw [hsnd, ClassicalGate.target_toffoli, ClassicalGate.step_toffoli, Function.update_self,
      hWrun s ha1, ha2, Bool.false_xor]
    rw [Function.update_of_ne hnd4.2.1.2, Function.update_of_ne hnd4.1.2.2,
      Function.update_self]

/-- Unified block gadget for both `|B| = 1` and `|B| ≥ 2`. -/
private theorem exists_partExactOne {N : ℕ} (B O : List (Fin N)) (t a1 a2 : Fin N)
    (hB1 : 1 ≤ B.length)
    (hOlen : B.length = 1 ∨ 2 * B.length - 3 + B.length % 2 ≤ O.length)
    (hnd : (B ++ O ++ [t, a1, a2]).Nodup) :
    ∃ C : ClassicalCircuit N,
      C.depth ≤ 36 * Nat.log 2 O.length + 20 * Nat.clog 2 B.length + 47 ∧
      C.size ≤ 28 * O.length + 32 * B.length + 21 ∧
      ∀ s : Fin N → Bool, s a1 = false → s a2 = false →
        C.run s = Function.update s t
          (s t ^^ (decide (listWeight B s = 1) && O.all fun q => !s q)) := by
  by_cases h1 : B.length = 1
  · rcases B with _ | ⟨q, _ | _⟩ <;> simp at h1
    rcases exists_singleWireExactOne q O t a1 a2 hnd with ⟨C, hd, hs, hrun⟩
    refine ⟨C, by omega, by omega, fun s ha1 ha2 => ?_⟩
    rw [hrun s ha1 ha2]
    congr 2
    cases hsq : s q <;> simp [hsq]
  · have hB2 : 2 ≤ B.length := by omega
    have hO' : 2 * B.length - 3 + B.length % 2 ≤ O.length := by
      rcases hOlen with h | h
      · exact absurd h h1
      · exact h
    exact exists_blockExactOne B O t a1 a2 hB2 hO' hnd

/-- **Proposition `E_n` (`main.tex` lines 736–744) & Theorem 3 (`main.tex` lines 159–168)**:
For every `n : ℕ`, there exists a reversible classical circuit `E_n` on `n + 3` qubits (input
register `0..n-1`, target flag `n`, and `2` zeroed ancillae `n + 1, n + 2`) of depth
`≤ 170 * Nat.clog 2 n + 145` and size `≤ 110 * n + 100` satisfying
`E_n |x⟩|b⟩|00⟩ = |x⟩|b ⊕ f_n(x)⟩|00⟩`. -/
theorem prop_circuitEn (n : ℕ) :
    ∃ C : ClassicalCircuit (n + 3),
      C.depth ≤ 170 * Nat.clog 2 n + 145 ∧
      C.size ≤ 110 * n + 100 ∧
      ∀ s : Fin (n + 3) → Bool,
        s ⟨n + 1, by omega⟩ = false →
        s ⟨n + 2, by omega⟩ = false →
        C.run s = Function.update s ⟨n, by omega⟩
          (s ⟨n, by omega⟩ ^^ exactOne fun i : Fin n => s (Fin.castLE (by omega) i)) := by
  let t : Fin (n + 3) := ⟨n, by omega⟩
  let a1 : Fin (n + 3) := ⟨n + 1, by omega⟩
  let a2 : Fin (n + 3) := ⟨n + 2, by omega⟩
  let xs : List (Fin (n + 3)) := (List.finRange n).map (Fin.castLE (by omega))
  have hxs_len : xs.length = n := by simp [xs]
  have hnd_all : (xs ++ [t, a1, a2]).Nodup := by
    have hvals : (xs ++ [t, a1, a2]).map Fin.val = List.range (n + 3) := by
      have h1 : xs.map Fin.val = List.range n := by
        simp [xs, List.map_map, Function.comp_def]
      rw [List.map_append, h1]
      simp only [List.map_cons, List.map_nil, t, a1, a2]
      rw [show n + 3 = n + 2 + 1 from rfl, List.range_succ,
        show n + 2 = n + 1 + 1 from rfl, List.range_succ, List.range_succ]
      simp [List.append_assoc]
    exact List.Nodup.of_map Fin.val (hvals ▸ List.nodup_range)
  have hweight_eq : ∀ s : Fin (n + 3) → Bool,
      exactOne (fun i : Fin n => s (Fin.castLE (by omega) i)) = decide (listWeight xs s = 1) := by
    intro s
    rw [exactOne_eq_decide, listWeight_finRange]
  by_cases hn3 : n < 3
  · have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · refine ⟨ClassicalCircuit.empty 3, by simp, by simp, fun s _ _ => ?_⟩
      ext q
      rw [ClassicalCircuit.run_empty]
      by_cases hq : q = ⟨0, by omega⟩
      · subst hq
        rw [Function.update_self, exactOne_eq_decide, hammingWeight_eq_card]
        simp
      · rw [Function.update_of_ne hq]
    · refine ⟨ClassicalCircuit.single (.cnot (0 : Fin 4) (1 : Fin 4) (by decide)),
        by simp, by simp, fun s _ _ => ?_⟩
      ext q
      rw [ClassicalCircuit.run_single, ClassicalGate.step_cnot]
      have h1eq : (1 : Fin 4) = ⟨1, by omega⟩ := rfl
      by_cases hq : q = ⟨1, by omega⟩
      · subst hq
        rw [h1eq, Function.update_self, Function.update_self, hweight_eq s]
        cases h0 : s 0 <;> simp [h0, xs, List.finRange]
      · rw [h1eq, Function.update_of_ne hq, Function.update_of_ne hq]
    · let C : ClassicalCircuit 5 :=
        (ClassicalCircuit.single (.cnot (0 : Fin 5) (2 : Fin 5) (by decide))).append
          (ClassicalCircuit.single (.cnot (1 : Fin 5) (2 : Fin 5) (by decide)))
      refine ⟨C, by simp [C], by simp [C], fun s _ _ => ?_⟩
      ext q
      simp only [C, ClassicalCircuit.run_append, ClassicalCircuit.run_single,
        ClassicalGate.step_cnot]
      have h2eq : (2 : Fin 5) = ⟨2, by omega⟩ := rfl
      by_cases hq : q = ⟨2, by omega⟩
      · subst hq
        rw [h2eq, Function.update_self, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 5) ≠ ⟨2, by omega⟩),
          Function.update_self, hweight_eq s]
        cases h0 : s 0 <;> cases h1 : s 1 <;>
          simp [h0, h1, xs, List.finRange]
      · rw [h2eq, Function.update_of_ne hq, Function.update_of_ne hq, Function.update_of_ne hq]
  · -- General case `n ≥ 3`: 3-way split `n = 3k + r` with `k ≥ 1`, `r ∈ {0, 1, 2}`.
    have hn3' : 3 ≤ n := by omega
    let k := n / 3
    let r := n % 3
    let b0 := k
    let b1 := k + if 1 ≤ r then 1 else 0
    let b2 := k + if r = 2 then 1 else 0
    have hb0 : 1 ≤ b0 := by omega
    have hb1 : 1 ≤ b1 := by omega
    have hb2 : 1 ≤ b2 := by omega
    have hsum_b : b0 + b1 + b2 = n := by
      dsimp only [b0, b1, b2, k, r]; split_ifs <;> omega
    let B0 := xs.take b0
    let B1 := (xs.drop b0).take b1
    let B2 := (xs.drop b0).drop b1
    have hB0_len : B0.length = b0 := by simp [B0, hxs_len]; omega
    have hB1_len : B1.length = b1 := by simp [B1, hxs_len]; omega
    have hB2_len : B2.length = b2 := by simp [B2, hxs_len]; omega
    have hxs_split : xs = B0 ++ B1 ++ B2 := by
      rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
    have hnd0 : (B0 ++ (B1 ++ B2) ++ [t, a1, a2]).Nodup := by
      simpa [hxs_split, List.append_assoc] using hnd_all
    have hnd1 : (B1 ++ (B0 ++ B2) ++ [t, a1, a2]).Nodup := by
      have hp : (B1 ++ (B0 ++ B2) ++ [t, a1, a2]).Perm (B0 ++ B1 ++ B2 ++ [t, a1, a2]) := by
        simp only [List.append_assoc]
        exact List.perm_append_comm_assoc B1 B0 (B2 ++ [t, a1, a2])
      exact hp.nodup_iff.mpr (by simpa [hxs_split, List.append_assoc] using hnd_all)
    have hnd2 : (B2 ++ (B0 ++ B1) ++ [t, a1, a2]).Nodup := by
      have hp : (B2 ++ (B0 ++ B1) ++ [t, a1, a2]).Perm (B0 ++ B1 ++ B2 ++ [t, a1, a2]) :=
        (List.perm_append_comm (l₁ := B2) (l₂ := B0 ++ B1)).append_right [t, a1, a2]
      exact hp.nodup_iff.mpr (by simpa [hxs_split, List.append_assoc] using hnd_all)
    have hO0_len : B0.length = 1 ∨ 2 * B0.length - 3 + B0.length % 2 ≤ (B1 ++ B2).length := by
      simp only [List.length_append, hB0_len, hB1_len, hB2_len, b0, b1, b2, k, r]
      split_ifs <;> omega
    have hO1_len : B1.length = 1 ∨ 2 * B1.length - 3 + B1.length % 2 ≤ (B0 ++ B2).length := by
      simp only [List.length_append, hB0_len, hB1_len, hB2_len, b0, b1, b2, k, r]
      split_ifs <;> omega
    have hO2_len : B2.length = 1 ∨ 2 * B2.length - 3 + B2.length % 2 ≤ (B0 ++ B1).length := by
      simp only [List.length_append, hB0_len, hB1_len, hB2_len, b0, b1, b2, k, r]
      split_ifs <;> omega
    rcases exists_partExactOne B0 (B1 ++ B2) t a1 a2 (by omega) hO0_len hnd0 with
      ⟨C0, hd0, hs0, hrun0⟩
    rcases exists_partExactOne B1 (B0 ++ B2) t a1 a2 (by omega) hO1_len hnd1 with
      ⟨C1, hd1, hs1, hrun1⟩
    rcases exists_partExactOne B2 (B0 ++ B1) t a1 a2 (by omega) hO2_len hnd2 with
      ⟨C2, hd2, hs2, hrun2⟩
    let C := (C0.append C1).append C2
    have hlog_le_clog : ∀ m, m ≤ n → Nat.log 2 m ≤ Nat.clog 2 n := fun m hm =>
      le_trans (Nat.log_mono_right hm) (Nat.log_le_clog 2 n)
    have hclog_le : ∀ m, m ≤ n → Nat.clog 2 m ≤ Nat.clog 2 n := fun m hm =>
      Nat.clog_mono_right 2 hm
    refine ⟨C, ?_, ?_, ?_⟩
    · simp only [C, ClassicalCircuit.depth_append]
      have h1 : Nat.log 2 (B1 ++ B2).length ≤ Nat.clog 2 n :=
        hlog_le_clog _ (by simp [hB1_len, hB2_len]; omega)
      have h2 : Nat.log 2 (B0 ++ B2).length ≤ Nat.clog 2 n :=
        hlog_le_clog _ (by simp [hB0_len, hB2_len]; omega)
      have h3 : Nat.log 2 (B0 ++ B1).length ≤ Nat.clog 2 n :=
        hlog_le_clog _ (by simp [hB0_len, hB1_len]; omega)
      have h4 : Nat.clog 2 B0.length ≤ Nat.clog 2 n := hclog_le _ (by omega)
      have h5 : Nat.clog 2 B1.length ≤ Nat.clog 2 n := hclog_le _ (by omega)
      have h6 : Nat.clog 2 B2.length ≤ Nat.clog 2 n := hclog_le _ (by omega)
      omega
    · simp only [C, ClassicalCircuit.size_append]
      simp only [List.length_append, hB0_len, hB1_len, hB2_len] at hs0 hs1 hs2
      omega
    · intro s ha1 ha2
      have ht_ne_a1 : a1 ≠ t := by simp [t, a1, Fin.ext_iff]
      have ht_ne_a2 : a2 ≠ t := by simp [t, a2, Fin.ext_iff]
      have ht_not_xs : t ∉ xs := by
        rw [List.nodup_append] at hnd_all
        exact fun hm => hnd_all.2.2 t hm t (by simp) rfl
      have hupd_eq : ∀ (v : Bool) (l : List (Fin (n + 3))), (∀ q ∈ l, q ∈ xs) →
          (∀ q ∈ l, Function.update s t v q = s q) := fun v l hl q hq =>
        Function.update_of_ne (f := s) (a' := t) (fun heq =>
          ht_not_xs (by rw [← heq]; exact hl q hq)) v
      have hB0_sub : ∀ q ∈ B0, q ∈ xs := fun q hq => by rw [hxs_split]; simp [hq]
      have hB1_sub : ∀ q ∈ B1, q ∈ xs := fun q hq => by rw [hxs_split]; simp [hq]
      have hB2_sub : ∀ q ∈ B2, q ∈ xs := fun q hq => by rw [hxs_split]; simp [hq]
      simp only [C, ClassicalCircuit.run_append]
      rw [hrun0 s ha1 ha2]
      set b0v : Bool := decide (listWeight B0 s = 1) && (B1 ++ B2).all fun q => !s q
      set s1 := Function.update s t (s t ^^ b0v)
      have ha1_1 : s1 a1 = false := by
        simp only [s1, Function.update_of_ne ht_ne_a1]; exact ha1
      have ha2_1 : s1 a2 = false := by
        simp only [s1, Function.update_of_ne ht_ne_a2]; exact ha2
      rw [hrun1 s1 ha1_1 ha2_1]
      have hB1_s1 : listWeight B1 s1 = listWeight B1 s :=
        listWeight_congr (hupd_eq _ B1 hB1_sub)
      have hO1_s1 : ((B0 ++ B2).all fun q => !s1 q) = ((B0 ++ B2).all fun q => !s q) := by
        have hcongr : ∀ (l : List (Fin (n + 3))), (∀ q ∈ l, s1 q = s q) →
            (l.all fun q => !s1 q) = (l.all fun q => !s q) := fun l hl => by
          induction l with
          | nil => rfl
          | cons q l ih =>
            simp only [List.all_cons, hl q (List.mem_cons_self ..),
              ih (fun x hx => hl x (List.mem_cons_of_mem q hx))]
        exact hcongr (B0 ++ B2) (hupd_eq _ (B0 ++ B2) fun x hx => by
          rcases List.mem_append.mp hx with h | h
          · exact hB0_sub x h
          · exact hB2_sub x h)
      set b1v : Bool := decide (listWeight B1 s = 1) && (B0 ++ B2).all fun q => !s q
      have hs1_t : s1 t = (s t ^^ b0v) := Function.update_self ..
      rw [hB1_s1, hO1_s1, hs1_t]
      have hs1_upd : Function.update s1 t ((s t ^^ b0v) ^^ b1v) =
          Function.update s t ((s t ^^ b0v) ^^ b1v) := Function.update_idem ..
      rw [hs1_upd]
      set s2 := Function.update s t ((s t ^^ b0v) ^^ b1v)
      have ha1_2 : s2 a1 = false := by
        simp only [s2, Function.update_of_ne ht_ne_a1]; exact ha1
      have ha2_2 : s2 a2 = false := by
        simp only [s2, Function.update_of_ne ht_ne_a2]; exact ha2
      rw [hrun2 s2 ha1_2 ha2_2]
      have hB2_s2 : listWeight B2 s2 = listWeight B2 s :=
        listWeight_congr (hupd_eq _ B2 hB2_sub)
      have hO2_s2 : ((B0 ++ B1).all fun q => !s2 q) = ((B0 ++ B1).all fun q => !s q) := by
        have hcongr : ∀ (l : List (Fin (n + 3))), (∀ q ∈ l, s2 q = s q) →
            (l.all fun q => !s2 q) = (l.all fun q => !s q) := fun l hl => by
          induction l with
          | nil => rfl
          | cons q l ih =>
            simp only [List.all_cons, hl q (List.mem_cons_self ..),
              ih (fun x hx => hl x (List.mem_cons_of_mem q hx))]
        exact hcongr (B0 ++ B1) (hupd_eq _ (B0 ++ B1) fun x hx => by
          rcases List.mem_append.mp hx with h | h
          · exact hB0_sub x h
          · exact hB1_sub x h)
      set b2v : Bool := decide (listWeight B2 s = 1) && (B0 ++ B1).all fun q => !s q
      have hs2_t : s2 t = ((s t ^^ b0v) ^^ b1v) := Function.update_self ..
      rw [hB2_s2, hO2_s2, hs2_t]
      have hs2_upd : Function.update s2 t (((s t ^^ b0v) ^^ b1v) ^^ b2v) =
          Function.update s t (((s t ^^ b0v) ^^ b1v) ^^ b2v) := Function.update_idem ..
      rw [hs2_upd, hweight_eq s]
      have hxor : (((s t ^^ b0v) ^^ b1v) ^^ b2v) = (s t ^^ decide (listWeight xs s = 1)) := by
        have hsum_w : listWeight xs s = listWeight B0 s + listWeight B1 s + listWeight B2 s := by
          rw [hxs_split, listWeight_append, listWeight_append]
        have hz0 : ((B1 ++ B2).all fun q => !s q) =
            decide (listWeight B1 s + listWeight B2 s = 0) := by
          apply Bool.eq_iff_iff.mpr
          rw [← listWeight_eq_zero_iff, listWeight_append, decide_eq_true_eq]
        have hz1 : ((B0 ++ B2).all fun q => !s q) =
            decide (listWeight B0 s + listWeight B2 s = 0) := by
          apply Bool.eq_iff_iff.mpr
          rw [← listWeight_eq_zero_iff, listWeight_append, decide_eq_true_eq]
        have hz2 : ((B0 ++ B1).all fun q => !s q) =
            decide (listWeight B0 s + listWeight B1 s = 0) := by
          apply Bool.eq_iff_iff.mpr
          rw [← listWeight_eq_zero_iff, listWeight_append, decide_eq_true_eq]
        have hcomb_aux : ∀ w0 w1 w2 : ℕ,
            (((decide (w0 = 1) && decide (w1 + w2 = 0)) ^^
              (decide (w1 = 1) && decide (w0 + w2 = 0))) ^^
              (decide (w2 = 1) && decide (w0 + w1 = 0))) =
              decide (w0 + w1 + w2 = 1) := by
          intro w0 w1 w2
          by_cases h : w0 + w1 + w2 = 1
          · rw [decide_eq_true h]
            have hcases : (w0 = 1 ∧ w1 = 0 ∧ w2 = 0) ∨ (w0 = 0 ∧ w1 = 1 ∧ w2 = 0) ∨
                (w0 = 0 ∧ w1 = 0 ∧ w2 = 1) := by omega
            rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl
          · rw [decide_eq_false h]
            have hb0 : (decide (w0 = 1) && decide (w1 + w2 = 0)) = false := by
              rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
            have hb1 : (decide (w1 = 1) && decide (w0 + w2 = 0)) = false := by
              rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
            have hb2 : (decide (w2 = 1) && decide (w0 + w1 = 0)) = false := by
              rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
            rw [hb0, hb1, hb2]; rfl
        have hcomb : ((b0v ^^ b1v) ^^ b2v) = decide (listWeight xs s = 1) := by
          simp only [b0v, b1v, b2v, hz0, hz1, hz2, hsum_w]
          exact hcomb_aux _ _ _
        rw [Bool.xor_assoc, Bool.xor_assoc, ← Bool.xor_assoc b0v, hcomb]
      rw [hxor]

/-! ### Theorem 3 alias and Corollary `Ψ_n` -/

/-- **Theorem 3 (`main.tex` lines 159–168)**:
For every `n ≥ 1`, there exists a reversible circuit `O_n` of logarithmic depth
(`≤ 170 * Nat.clog 2 n + 145`) and linear size (`≤ 110 * n + 100`) using `2` ancillae that
implements the EXACT-one oracle `O_n |x⟩|0⟩|00⟩ = |x⟩|f_n(x)⟩|00⟩`. -/
theorem thm_exactOne (n : ℕ) (_hn : 1 ≤ n) :
    ∃ C : ClassicalCircuit (n + 3),
      C.depth ≤ 170 * Nat.clog 2 n + 145 ∧
      C.size ≤ 110 * n + 100 ∧
      ∀ s : Fin (n + 3) → Bool,
        s ⟨n, by omega⟩ = false →
        s ⟨n + 1, by omega⟩ = false →
        s ⟨n + 2, by omega⟩ = false →
        C.run s = Function.update s ⟨n, by omega⟩
          (exactOne fun i : Fin n => s (Fin.castLE (by omega) i)) := by
  rcases prop_circuitEn n with ⟨C, hd, hs, hrun⟩
  refine ⟨C, hd, hs, fun s ht ha1 ha2 => ?_⟩
  rw [hrun s ha1 ha2, ht, Bool.false_xor]

/-- Tensor an `n`-qubit state `ψ` with `k` zeroed ancilla qubits (indices `n, ..., n + k - 1`). -/
noncomputable def withZeroAnc {n : ℕ} (ψ : Qubits n) (k : ℕ) : Qubits (n + k) :=
  WithLp.toLp 2 fun y =>
    if ∀ j : Fin k, y ⟨n + j.val, by omega⟩ = false then
      ψ.ofLp (fun i : Fin n => y (Fin.castLE (by omega) i))
    else 0

theorem withZeroAnc_apply {n : ℕ} (ψ : Qubits n) (k : ℕ) (y : Fin (n + k) → Bool) :
    (withZeroAnc ψ k).ofLp y =
      if ∀ j : Fin k, y ⟨n + j.val, by omega⟩ = false then
        ψ.ofLp (fun i : Fin n => y (Fin.castLE (by omega) i))
      else 0 := by
  rfl

theorem norm_withZeroAnc {n : ℕ} (ψ : Qubits n) (k : ℕ) : ‖withZeroAnc ψ k‖ = ‖ψ‖ := by
  have hsq : ‖withZeroAnc ψ k‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let e : (Fin (n + k) → Bool) ≃ (Fin n → Bool) × (Fin k → Bool) :=
      { toFun := fun y => (fun i => y (Fin.castLE (by omega) i),
          fun j => y ⟨n + j.val, by omega⟩)
        invFun := fun p i =>
          if h : i.val < n then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - n, by omega⟩
        left_inv := fun y => by
          ext i
          by_cases h : i.val < n
          · simp [h, Fin.castLE]
          · simp [h, show n + (i.val - n) = i.val by omega]
        right_inv := fun p => by
          ext i
          · simp [Fin.castLE]
          · simp }
    rw [Fintype.sum_equiv e _
      (fun p : (Fin n → Bool) × (Fin k → Bool) => ‖(withZeroAnc ψ k).ofLp (e.symm p)‖ ^ 2)
      (fun y => by rw [e.symm_apply_apply])]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    have hterm : ∀ z : Fin k → Bool,
        ‖(withZeroAnc ψ k).ofLp (e.symm (x, z))‖ ^ 2 =
          if z = fun _ => false then ‖ψ.ofLp x‖ ^ 2 else 0 := by
      intro z
      rw [withZeroAnc_apply]
      have hcond : (∀ j : Fin k, e.symm (x, z) ⟨n + j.val, by omega⟩ = false) ↔
          z = fun _ => false := by
        constructor
        · intro hz; ext j
          have := hz j
          simpa [e] using this
        · intro hz j; subst hz; simp [e]
      have hfirst : (fun i : Fin n => e.symm (x, z) (Fin.castLE (by omega) i)) = x := by
        ext i; simp [e, Fin.castLE]
      by_cases hz : z = fun _ => false
      · rw [ite_eq_left (hcond.mpr hz), ite_eq_left hz, hfirst]
      · rw [ite_eq_right (mt hcond.mp hz), ite_eq_right hz]; simp
    simp_rw [hterm]
    simp
  nlinarith [norm_nonneg (withZeroAnc ψ k), norm_nonneg ψ]

/-- **Corollary `Ψ_n` (`main.tex` lines 837–843)**:
For every `n ≥ 1`, there exists a layered quantum circuit `Ψ_n` on `n + 3` qubits of depth
`≤ 170 * Nat.clog 2 n + 146` and size `≤ 111 * n + 100` using `2` ancillae that prepares
`Ψ_n |0⟩^{⊗(n+3)} = |ψ_n⟩|00⟩`. -/
theorem cor_circuitPsi (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : LayeredCircuit (n + 3),
      C.depth ≤ 170 * Nat.clog 2 n + 146 ∧
      C.size ≤ 111 * n + 100 ∧
      C.eval (ket (fun _ : Fin (n + 3) => false)) = withZeroAnc (psiState n) 2 := by
  rcases prop_circuitEn n with ⟨En, hEd, hEs, hErun⟩
  rcases prop_circuitAn n with ⟨hAnd, hAns, hAneval⟩
  let e : Fin n ↪ Fin (n + 3) := ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
  let CAn : LayeredCircuit (n + 3) := (circuitAn n).mapWires e
  let C := CAn.append En.toLayeredCircuit
  refine ⟨C, ?_, ?_, ?_⟩
  · simp only [C, CAn, LayeredCircuit.depth_append, LayeredCircuit.depth_mapWires,
      ClassicalCircuit.depth_toLayeredCircuit]
    omega
  · simp only [C, CAn, LayeredCircuit.size_append, LayeredCircuit.size_mapWires,
      ClassicalCircuit.size_toLayeredCircuit]
    omega
  · simp only [C, LayeredCircuit.eval_append]
    have hAn_state : CAn.eval (ket (fun _ : Fin (n + 3) => false)) =
        withZeroAnc (alphaState n) 3 := by
      ext y
      rw [LayeredCircuit.eval_eq_circuit_eval, Circuit.eval_ket_apply,
        ← LayeredCircuit.matrix_eq_circuit_matrix, LayeredCircuit.matrix_mapWires,
        withZeroAnc_apply]
      have hagree : AgreeOff e y (fun _ : Fin (n + 3) => false) ↔
          ∀ j : Fin 3, y ⟨n + j.val, by omega⟩ = false := by
        constructor
        · intro ha j
          apply ha ⟨n + j.val, by omega⟩
          intro i hi
          have : i.val = n + j.val := congrArg Fin.val hi
          omega
        · intro hj q hq
          have hqn : n ≤ q.val := by
            by_contra hlt
            push Not at hlt
            exact hq ⟨q.val, hlt⟩ (Fin.ext rfl)
          have hq_eq : (⟨n + (q.val - n), by omega⟩ : Fin (n + 3)) = q :=
            Fin.ext (by dsimp only; omega)
          simpa [hq_eq] using hj ⟨q.val - n, by omega⟩
      have hmat : ((circuitAn n).matrix : Matrix _ _ ℂ) (y ∘ e)
          ((fun _ : Fin (n + 3) => false) ∘ e) = (alphaState n).ofLp (y ∘ e) := by
        have h := congrArg (fun ψ : Qubits n => ψ.ofLp (y ∘ e)) hAneval
        simpa [LayeredCircuit.eval_eq_circuit_eval, Circuit.eval_ket_apply,
          LayeredCircuit.matrix_eq_circuit_matrix] using h
      by_cases hj : ∀ j : Fin 3, y ⟨n + j.val, by omega⟩ = false
      · rw [ite_eq_left (hagree.mpr hj), ite_eq_left hj, hmat]; rfl
      · rw [ite_eq_right (mt hagree.mp hj), ite_eq_right hj]
    rw [hAn_state]
    let pad0 : (Fin n → Bool) → (Fin (n + 3) → Bool) := fun x q =>
      if h : q.val < n then x ⟨q.val, h⟩ else false
    have hsum : withZeroAnc (alphaState n) 3 =
        ∑ x : Fin n → Bool, (alphaState n).ofLp x • ket (pad0 x) := by
      ext y
      rw [withZeroAnc_apply, WithLp.ofLp_sum, Finset.sum_apply]
      simp only [PiLp.smul_apply, smul_eq_mul, ket_apply]
      by_cases hj : ∀ j : Fin 3, y ⟨n + j.val, by omega⟩ = false
      · rw [ite_eq_left hj]
        let x0 : Fin n → Bool := fun i => y (Fin.castLE (by omega) i)
        rw [Finset.sum_eq_single x0]
        · have hy : y = pad0 x0 := by
            ext q
            by_cases hq : q.val < n
            · simp [pad0, x0, hq, Fin.castLE]
            · simp only [pad0, hq, dite_false]
              have hq_eq : (⟨n + (q.val - n), by omega⟩ : Fin (n + 3)) = q :=
                Fin.ext (by dsimp only; omega)
              simpa [hq_eq] using hj ⟨q.val - n, by omega⟩
          rw [← hy, ite_eq_left rfl, mul_one]
        · intro x _ hne
          have hne_y : y ≠ pad0 x := by
            intro hy; apply hne; ext i
            have := congrFun hy (Fin.castLE (by omega) i)
            simpa [pad0, x0, Fin.castLE] using this.symm
          simp [hne_y]
        · intro h; exact absurd (Finset.mem_univ x0) h
      · rw [ite_eq_right hj]
        symm
        apply Finset.sum_eq_zero
        intro x _
        have hne_y : y ≠ pad0 x := by
          intro hy; apply hj; intro j
          rw [hy]
          simp only [pad0, show ¬(n + j.val < n) by omega, dite_false]
        simp [hne_y]
    rw [hsum, map_sum]
    have hterm : ∀ x : Fin n → Bool,
        En.toLayeredCircuit.eval ((alphaState n).ofLp x • ket (pad0 x)) =
          (alphaState n).ofLp x •
            ket (Function.update (pad0 x) ⟨n, by omega⟩ (exactOne x)) := by
      intro x
      rw [map_smul, En.eval_toLayeredCircuit_ket]
      congr 2
      rw [hErun (pad0 x) (by simp [pad0]) (by simp [pad0])]
      have hpt : pad0 x ⟨n, by omega⟩ = false := by simp [pad0]
      have hpx : (fun i : Fin n => pad0 x (Fin.castLE (by omega) i)) = x := by
        ext i; simp [pad0, Fin.castLE]
      rw [hpt, Bool.false_xor, hpx]
    simp_rw [hterm]
    ext y
    rw [WithLp.ofLp_sum, Finset.sum_apply, withZeroAnc_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, ket_apply]
    by_cases hj : ∀ j : Fin 2, y ⟨n + 1 + j.val, by omega⟩ = false
    · rw [ite_eq_left hj, psiState_apply hn]
      let x0 : Fin n → Bool := fun i => y (Fin.castLE (by omega) i)
      have hcast_eq : (fun i : Fin (n + 1) => y (Fin.castLE (by omega) i)) ∘ Fin.castSucc = x0 := by
        ext i; rfl
      have hlast_eq : y (Fin.castLE (by omega) (Fin.last n)) = y ⟨n, by omega⟩ := rfl
      rw [hcast_eq, hlast_eq]
      rw [Finset.sum_eq_single x0]
      · by_cases hf : y ⟨n, by omega⟩ = exactOne x0
        · have hy : y = Function.update (pad0 x0) ⟨n, by omega⟩ (exactOne x0) := by
            ext q
            by_cases hqn : q.val < n
            · have hne : q ≠ ⟨n, by omega⟩ := by simp [Fin.ext_iff]; omega
              rw [Function.update_of_ne hne]; simp [pad0, x0, hqn, Fin.castLE]
            · by_cases hqe : q.val = n
              · have heq : q = ⟨n, by omega⟩ := Fin.ext hqe
                rw [heq, Function.update_self, hf]
              · have hne : q ≠ ⟨n, by omega⟩ := by simp [Fin.ext_iff]; omega
                rw [Function.update_of_ne hne]; simp only [pad0, hqn, dite_false]
                have hq_eq : (⟨n + 1 + (q.val - (n + 1)), by omega⟩ : Fin (n + 3)) = q :=
                  Fin.ext (by dsimp only; omega)
                simpa [hq_eq] using hj ⟨q.val - (n + 1), by omega⟩
          have hf' : y ⟨n, by omega⟩ = decide (hammingWeight x0 = 1) := by
            simpa [exactOne_eq_decide] using hf
          rw [ite_eq_left hy, mul_one, ite_eq_left hf']
        · have hne : y ≠ Function.update (pad0 x0) ⟨n, by omega⟩ (exactOne x0) := by
            intro hy; apply hf
            have := congrFun hy ⟨n, by omega⟩
            simpa using this
          have hf' : y ⟨n, by omega⟩ ≠ decide (hammingWeight x0 = 1) := by
            simpa [exactOne_eq_decide] using hf
          rw [ite_eq_right hne, mul_zero, ite_eq_right hf']
      · intro x _ hne
        have hne_y : y ≠ Function.update (pad0 x) ⟨n, by omega⟩ (exactOne x) := by
          intro hy; apply hne; ext i
          have := congrFun hy (Fin.castLE (by omega) i)
          have hne_n : (Fin.castLE (by omega) i : Fin (n + 3)) ≠ ⟨n, by omega⟩ := by
            simp [Fin.ext_iff]; omega
          rw [Function.update_of_ne hne_n] at this
          simpa [pad0, x0, Fin.castLE] using this.symm
        simp [hne_y]
      · intro h; exact absurd (Finset.mem_univ x0) h
    · rw [ite_eq_right hj]
      apply Finset.sum_eq_zero
      intro x _
      have hne_y : y ≠ Function.update (pad0 x) ⟨n, by omega⟩ (exactOne x) := by
        intro hy; apply hj; intro j
        rw [hy]
        have hne_n : (⟨n + 1 + j.val, by omega⟩ : Fin (n + 3)) ≠ ⟨n, by omega⟩ := by
          simp [Fin.ext_iff]; omega
        rw [Function.update_of_ne hne_n]
        simp only [pad0, show ¬(n + 1 + j.val < n) by omega, dite_false]
      simp [hne_y]

end Papers.arxiv_2603_16527
