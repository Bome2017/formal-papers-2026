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

public import Papers.arxiv_2603_16527.MCXPipeline
import Mathlib.Data.Nat.Log

/-!
# Logarithmic-Depth Multi-Controlled NOT (`MCX`) with One Clean Ancilla

This module proves unconditionally under standard Lean axioms an explicit logarithmic-depth,
linear-size `MCX` construction using only **one clean ancilla qubit** via pipelined
conditionally-clean-ancillae binary trees (as cited from Khattar & Gidney in
`arXiv:2603.16527`, Appendix B.2.2, line 753), together with `0`-controlled (white) `MCX`
and `0`-controlled multi-qubit phase gates for amplitude amplification.

## Main results

* `Papers.arxiv_2603_16527.exists_andTreeClean`: clean-ancilla binary AND-tree of depth
  `≤ Nat.clog 2 cs.length` and size `cs.length - 1`.
* `Papers.arxiv_2603_16527.exists_mcxLogDepth`: `m`-control `MCX` with `1` clean ancilla in
  depth `≤ 18 * Nat.log 2 m + 10` and size `≤ 12 * m + 10`.
* `Papers.arxiv_2603_16527.exists_mcxLogDepth_on`: arbitrary-wire-list embedding of
  `exists_mcxLogDepth`.
* `Papers.arxiv_2603_16527.exists_whiteMCXLogDepth_on`: `0`-controlled (white) `MCX` with
  `1` clean ancilla in `O(log m)` depth and `O(m)` size.
* `Papers.arxiv_2603_16527.exists_mcPhaseLogDepth`: `0`-controlled phase gate
  `I - (1 - exp(i φ)) |0...0⟩⟨0...0|` with `2` clean ancillae in `O(log n)` depth and
  `O(n)` size.
-/

public section

namespace Papers.arxiv_2603_16527

open Cslib.Quantum

/-! ### Clean-ancilla binary AND-tree (`exists_andTreeClean`) -/

private def pairGates {n : ℕ} :
    List (Fin n) → List (Fin n) → List (ClassicalGate n) × List (Fin n) × List (Fin n)
  | [], ws => ([], [], ws)
  | [c], ws => ([], [c], ws)
  | c₁ :: c₂ :: cs, w :: ws =>
    let (gs, out, rem) := pairGates cs ws
    if h : c₁ ≠ c₂ ∧ c₁ ≠ w ∧ c₂ ≠ w then
      (.toffoli c₁ c₂ w h.1 h.2.1 h.2.2 :: gs, w :: out, rem)
    else (gs, out, rem)
  | _ :: _ :: _, [] => ([], [], [])

private theorem pairGates_spec {n : ℕ} (cs ws : List (Fin n)) (hnd : (cs ++ ws).Nodup)
    (hlen : cs.length / 2 ≤ ws.length) :
    let res := pairGates cs ws
    res.1.Pairwise (fun a b => Disjoint a.wireSet b.wireSet) ∧
    res.1.length = cs.length / 2 ∧
    res.2.1.length = (cs.length + 1) / 2 ∧
    res.2.2.length = ws.length - cs.length / 2 ∧
    (∀ w ∈ res.2.2, w ∈ ws) ∧
    (∀ g ∈ res.1, g.target ∈ ws ∧ g.target ∉ res.2.2) ∧
    (∀ q ∈ res.2.1, q ∈ cs ∨ (q ∈ ws ∧ q ∉ res.2.2)) ∧
    (res.2.1 ++ res.2.2).Nodup ∧
    (∀ g ∈ res.1, ∀ q ∈ g.wireSet, q ∈ cs ∨ q ∈ ws) ∧
    (∀ (hdisj : res.1.Pairwise fun a b => Disjoint a.wireSet b.wireSet) (s : Fin n → Bool),
      (∀ w ∈ ws, s w = false) →
      allTrue res.2.1 (ClassicalLayer.mk res.1 hdisj |>.run s) = allTrue cs s ∧
      ∀ w ∈ res.2.2, (ClassicalLayer.mk res.1 hdisj |>.run s) w = false) := by
  induction cs using List.twoStepInduction generalizing ws with
  | nil =>
    refine ⟨List.Pairwise.nil, by simp [pairGates], by simp [pairGates], by simp [pairGates],
      fun _ h => h, by simp [pairGates], by simp [pairGates], hnd, by simp [pairGates], ?_⟩
    intro hdisj s hs
    have hrun : (ClassicalLayer.mk (pairGates [] ws).1 hdisj).run s = s := by
      have : (pairGates [] ws).1 = [] := rfl
      exact (ClassicalLayer.run_eq_of_gates_eq (L₂ := ⟨[], List.Pairwise.nil⟩) this s).trans
        (ClassicalLayer.run_nil List.Pairwise.nil s)
    rw [hrun]
    exact ⟨rfl, hs⟩
  | singleton c =>
    refine ⟨List.Pairwise.nil, by simp [pairGates], by simp [pairGates], by simp [pairGates],
      fun _ h => h, by simp [pairGates], by simp [pairGates], hnd, by simp [pairGates], ?_⟩
    intro hdisj s hs
    have hrun : (ClassicalLayer.mk (pairGates [c] ws).1 hdisj).run s = s := by
      have : (pairGates [c] ws).1 = [] := rfl
      exact (ClassicalLayer.run_eq_of_gates_eq (L₂ := ⟨[], List.Pairwise.nil⟩) this s).trans
        (ClassicalLayer.run_nil List.Pairwise.nil s)
    rw [hrun]
    exact ⟨rfl, hs⟩
  | cons_cons c₁ c₂ cs ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      have h12 : c₁ ≠ c₂ := by intro h; subst h; simp at hnd
      have h1w : c₁ ≠ w := by intro h; subst h; simp at hnd
      have h2w : c₂ ≠ w := by intro h; subst h; simp at hnd
      have hcond : c₁ ≠ c₂ ∧ c₁ ≠ w ∧ c₂ ≠ w := ⟨h12, h1w, h2w⟩
      have hsub_nd : (cs ++ ws).Nodup :=
        hnd.sublist (((List.Sublist.cons c₁ (List.Sublist.cons c₂ (List.Sublist.refl _)))).append
          (List.Sublist.cons w (List.Sublist.refl _)))
      have hsub_len : cs.length / 2 ≤ ws.length := by simp at hlen ⊢; omega
      rcases ih ws hsub_nd hsub_len with
        ⟨hp_rec, hg_len, hout_len, hrem_len, hrem_sub, htarg, hout_mem, hnd_out, hgw, hrun⟩
      set recRes := pairGates cs ws
      set g := ClassicalGate.toffoli c₁ c₂ w h12 h1w h2w
      have hres_eq : pairGates (c₁ :: c₂ :: cs) (w :: ws) =
          (g :: recRes.1, w :: recRes.2.1, recRes.2.2) := by
        simp [pairGates, hcond, g, recRes]
      have hg_disj : ∀ g' ∈ recRes.1, Disjoint g.wireSet g'.wireSet := by
        intro g' hg'
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        have hmem := hgw g' hg' q hq2
        simp only [g, ClassicalGate.wireSet_toffoli, Finset.mem_insert,
          Finset.mem_singleton] at hq1
        have hnd_orig := hnd
        simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons] at hnd
        rcases hq1 with rfl | rfl | rfl
        · rcases hmem with h | h
          · exact hnd.1 (Or.inr (Or.inl h))
          · exact hnd.1 (Or.inr (Or.inr (Or.inr h)))
        · rcases hmem with h | h
          · exact hnd.2.1 (Or.inl h)
          · exact hnd.2.1 (Or.inr (Or.inr h))
        · rcases hmem with h | h
          · rw [List.nodup_append] at hnd_orig
            exact hnd_orig.2.2 q (List.mem_cons_of_mem c₁ (List.mem_cons_of_mem c₂ h)) q
              (List.mem_cons_self ..) rfl
          · rw [List.nodup_append] at hnd_orig
            exact (List.nodup_cons.mp hnd_orig.2.1).1 h
      have hw_not_out : w ∉ recRes.2.1 := by
        intro hm
        rcases hout_mem w hm with h1 | ⟨h2, _⟩
        · rw [List.nodup_append] at hnd
          exact hnd.2.2 w (List.mem_cons_of_mem c₁ (List.mem_cons_of_mem c₂ h1)) w
            (List.mem_cons_self ..) rfl
        · rw [List.nodup_append] at hnd
          exact (List.nodup_cons.mp hnd.2.1).1 h2
      have hw_not_rem : w ∉ recRes.2.2 := by
        intro hm
        have hws := hrem_sub w hm
        rw [List.nodup_append] at hnd
        exact (List.nodup_cons.mp hnd.2.1).1 hws
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hres_eq]; exact List.pairwise_cons.mpr ⟨hg_disj, hp_rec⟩
      · rw [hres_eq]; simp [hg_len]; omega
      · rw [hres_eq]; simp [hout_len]; omega
      · rw [hres_eq]; simp [hrem_len]; omega
      · rw [hres_eq]; intro x hx; exact List.mem_cons_of_mem w (hrem_sub x hx)
      · rw [hres_eq]; intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact ⟨by simp [g], by simpa [g] using hw_not_rem⟩
        · rcases htarg a ha' with ⟨h1, h2⟩
          exact ⟨List.mem_cons_of_mem w h1, h2⟩
      · rw [hres_eq]; intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact Or.inr ⟨List.mem_cons_self .., hw_not_rem⟩
        · rcases hout_mem q hq' with h1 | ⟨h2, h3⟩
          · exact Or.inl (List.mem_cons_of_mem c₁ (List.mem_cons_of_mem c₂ h1))
          · exact Or.inr ⟨List.mem_cons_of_mem w h2, h3⟩
      · rw [hres_eq]
        simp only [List.cons_append, List.nodup_cons, List.mem_append]
        exact ⟨fun h => h.elim hw_not_out hw_not_rem, hnd_out⟩
      · rw [hres_eq]; intro a ha q hq
        rcases List.mem_cons.mp ha with rfl | ha'
        · simp only [g, ClassicalGate.wireSet_toffoli, Finset.mem_insert,
            Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> simp
        · rcases hgw a ha' q hq with h1 | h2
          · exact Or.inl (List.mem_cons_of_mem c₁ (List.mem_cons_of_mem c₂ h1))
          · exact Or.inr (List.mem_cons_of_mem w h2)
      · intro hdisj s hs
        let L : ClassicalLayer n := ⟨(pairGates (c₁ :: c₂ :: cs) (w :: ws)).1, hdisj⟩
        have hLgates : L.gates = g :: recRes.1 := by simp [L, hres_eq]
        have hs_tail : ∀ x ∈ ws, s x = false := fun x hx => hs x (List.mem_cons_of_mem w hx)
        let Lcons : ClassicalLayer n := ⟨g :: recRes.1, List.pairwise_cons.mpr ⟨hg_disj, hp_rec⟩⟩
        let Lrec : ClassicalLayer n := ⟨recRes.1, hp_rec⟩
        have hgs_eq : L.run s = Lrec.run (g.step s) :=
          (ClassicalLayer.run_eq_of_gates_eq (L₁ := L) (L₂ := Lcons) hLgates s).trans
            (ClassicalLayer.run_cons g recRes.1 (List.pairwise_cons.mpr ⟨hg_disj, hp_rec⟩) s)
        have hstep_ws : ∀ x ∈ ws, g.step s x = false := by
          intro x hx
          have hxw : x ≠ w := by
            intro h; subst h
            rw [List.nodup_append] at hnd
            exact (List.nodup_cons.mp hnd.2.1).1 hx
          rw [g.step_of_ne_target s (by simpa [g] using hxw)]
          exact hs_tail x hx
        have hstep_cs : allTrue cs (g.step s) = allTrue cs s := by
          apply allTrue_congr
          intro c hc
          have hcw : c ≠ w := by
            intro h; subst h
            rw [List.nodup_append] at hnd
            exact hnd.2.2 c (List.mem_cons_of_mem c₁ (List.mem_cons_of_mem c₂ hc)) c
              (List.mem_cons_self ..) rfl
          rw [g.step_of_ne_target s (by simpa [g] using hcw)]
        have hw_val : L.run s w = (s c₁ && s c₂) := by
          have hg_mem : g ∈ L.gates := by rw [hLgates]; exact List.mem_cons_self ..
          have h1 := L.run_target_of_mem s hg_mem
          simpa [g, hs w (List.mem_cons_self ..)] using h1
        rcases hrun hp_rec (g.step s) hstep_ws with ⟨hrec_all, hrec_rem⟩
        refine ⟨?_, fun x hx => ?_⟩
        · have hout_eq : (pairGates (c₁ :: c₂ :: cs) (w :: ws)).2.1 = w :: recRes.2.1 := by
            rw [hres_eq]
          rw [hout_eq, allTrue_cons, hw_val, hgs_eq, hrec_all, hstep_cs, allTrue_cons,
            allTrue_cons, Bool.and_assoc]
        · have hrem_eq : (pairGates (c₁ :: c₂ :: cs) (w :: ws)).2.2 = recRes.2.2 := by
            rw [hres_eq]
          rw [hrem_eq] at hx
          rw [hgs_eq]
          exact hrec_rem x hx

/-- Existence of a clean-ancilla binary AND-tree computing `allTrue cs s` into a single output
wire `out`, using `cs.length - 1` clean ancillae in depth `≤ Nat.clog 2 cs.length` and size
`cs.length - 1`. -/
theorem exists_andTreeClean {n : ℕ} (cs ws : List (Fin n)) (hnd : (cs ++ ws).Nodup)
    (hne : cs ≠ []) (hlen : cs.length - 1 ≤ ws.length) :
    ∃ (C : ClassicalCircuit n) (out : Fin n),
      C.depth ≤ Nat.clog 2 cs.length ∧
      C.size = cs.length - 1 ∧
      (∀ L ∈ C.layers, ∀ g ∈ L.gates, g.target ∈ ws) ∧
      (∀ L ∈ C.layers, ∀ g ∈ L.gates, ∀ q ∈ g.wireSet, q ∈ cs ∨ q ∈ ws) ∧
      (out ∈ cs ∨ out ∈ ws) ∧
      (∀ s : Fin n → Bool, (∀ w ∈ ws, s w = false) → C.run s out = allTrue cs s) := by
  suffices h : ∀ (fuel : ℕ) (cs ws : List (Fin n)),
      Nat.clog 2 cs.length ≤ fuel → (cs ++ ws).Nodup → cs ≠ [] → cs.length - 1 ≤ ws.length →
      ∃ (C : ClassicalCircuit n) (out : Fin n),
        C.depth ≤ fuel ∧
        C.size = cs.length - 1 ∧
        (∀ L ∈ C.layers, ∀ g ∈ L.gates, g.target ∈ ws) ∧
        (∀ L ∈ C.layers, ∀ g ∈ L.gates, ∀ q ∈ g.wireSet, q ∈ cs ∨ q ∈ ws) ∧
        (out ∈ cs ∨ out ∈ ws) ∧
        (∀ s : Fin n → Bool, (∀ w ∈ ws, s w = false) → C.run s out = allTrue cs s) by
    exact h (Nat.clog 2 cs.length) cs ws le_rfl hnd hne hlen
  intro fuel
  induction fuel with
  | zero =>
    intro cs ws hfuel hnd hne hlen
    have hcs_le : cs.length ≤ 1 := by
      have h0 : Nat.clog 2 cs.length = 0 := Nat.le_zero.mp hfuel
      by_contra hgt
      have h2 : 1 < cs.length := by omega
      have hpos : 0 < Nat.clog 2 cs.length := by
        rw [Nat.clog_of_one_lt (by omega) h2]; omega
      omega
    cases cs with
    | nil => exact (hne rfl).elim
    | cons c cs' =>
      cases cs' with
      | nil =>
        refine ⟨ClassicalCircuit.empty n, c, by simp, by simp, by simp, by simp,
          Or.inl (List.mem_cons_self ..), fun s _ => ?_⟩
        simp
      | cons _ _ => simp at hcs_le
  | succ fuel ih =>
    intro cs ws hfuel hnd hne hlen
    by_cases h1 : cs.length ≤ 1
    · cases cs with
      | nil => exact (hne rfl).elim
      | cons c cs' =>
        cases cs' with
        | nil =>
          refine ⟨ClassicalCircuit.empty n, c, by simp, by simp, by simp, by simp,
            Or.inl (List.mem_cons_self ..), fun s _ => ?_⟩
          simp
        | cons _ _ => simp at h1
    · have hge2 : 2 ≤ cs.length := by omega
      have hdiv_le : cs.length / 2 ≤ ws.length := by omega
      rcases pairGates_spec cs ws hnd hdiv_le with
        ⟨hp, hg_len, hout_len, hrem_len, hrem_sub, htarg, hout_mem, hnd_out, hgw, hrun⟩
      set pL := pairGates cs ws
      let L : ClassicalLayer n := ⟨pL.1, hp⟩
      have hout_ne : pL.2.1 ≠ [] := by
        intro h; rw [h] at hout_len; simp at hout_len; omega
      have hclog : Nat.clog 2 pL.2.1.length ≤ fuel := by
        rw [hout_len]
        have h := Nat.clog_of_one_lt (b := 2) (n := cs.length) (by omega) (by omega)
        have harg : (cs.length + 2 - 1) / 2 = (cs.length + 1) / 2 := by omega
        rw [harg] at h; omega
      have hrem_ge : pL.2.1.length - 1 ≤ pL.2.2.length := by omega
      rcases ih pL.2.1 pL.2.2 hclog hnd_out hout_ne hrem_ge with
        ⟨Crec, out, hd, hs, htarg', hgw', hout', hrun'⟩
      refine ⟨(ClassicalCircuit.ofLayer L).append Crec, out, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [ClassicalCircuit.depth_append, ClassicalCircuit.depth_ofLayer]; omega
      · simp only [ClassicalCircuit.size_append, ClassicalCircuit.size_ofLayer, L, hg_len, hs,
          hout_len]; omega
      · intro A hA g hg
        simp only [ClassicalCircuit.layers_append, ClassicalCircuit.layers_ofLayer,
          List.mem_append, List.mem_singleton] at hA
        rcases hA with rfl | hA'
        · exact (htarg g hg).1
        · exact hrem_sub g.target (htarg' A hA' g hg)
      · intro A hA g hg q hq
        simp only [ClassicalCircuit.layers_append, ClassicalCircuit.layers_ofLayer,
          List.mem_append, List.mem_singleton] at hA
        rcases hA with rfl | hA'
        · exact hgw g hg q hq
        · rcases hgw' A hA' g hg q hq with hq1 | hq2
          · rcases hout_mem q hq1 with h1' | ⟨h2', _⟩
            · exact Or.inl h1'
            · exact Or.inr h2'
          · exact Or.inr (hrem_sub q hq2)
      · rcases hout' with h1' | h2'
        · rcases hout_mem out h1' with hc | ⟨hw, _⟩
          · exact Or.inl hc
          · exact Or.inr hw
        · exact Or.inr (hrem_sub out h2')
      · intro s hs_ws
        simp only [ClassicalCircuit.run_append, ClassicalCircuit.run_ofLayer]
        rcases hrun hp s hs_ws with ⟨hpair_all, hpair_rem⟩
        rw [hrun' (L.run s) hpair_rem, hpair_all]

/-! ### Full `O(log m)`-depth, `O(m)`-size `MCX` with 1 clean ancilla -/

/-- The first `m` control wires `0, ..., m - 1` inside `Fin (m + 2)`. -/
def firstWires (m : ℕ) : List (Fin (m + 2)) :=
  (List.finRange m).map (Fin.castLE (by omega))

theorem allTrue_firstWires_iff (m : ℕ) (s : Fin (m + 2) → Bool) :
    allTrue (firstWires m) s = true ↔ ∀ q (hq : q < m), s ⟨q, by omega⟩ = true := by
  rw [allTrue_eq_true_iff]
  constructor
  · intro h q hq
    exact h ⟨q, by omega⟩ (List.mem_map.mpr ⟨⟨q, hq⟩, List.mem_finRange _, rfl⟩)
  · intro h w hw
    rcases List.mem_map.mp hw with ⟨⟨q, hq⟩, _, rfl⟩
    exact h q hq

/-- **Logarithmic-depth, linear-size `MCX` with one clean ancilla**:
For every `m : ℕ`, there exists a classical reversible circuit on `m + 2` qubits (controls
`0, ..., m - 1`, one clean ancilla `m`, target `m + 1`) of depth `≤ 18 * Nat.log 2 m + 10`
and size `≤ 12 * m + 10` that flips target `m + 1` iff all `m` controls are `true` (assuming
the ancilla starts at `false`), leaving all controls and the ancilla unchanged. -/
theorem exists_mcxLogDepth (m : ℕ) :
    ∃ C : ClassicalCircuit (m + 2),
      C.depth ≤ 18 * Nat.log 2 m + 10 ∧
      C.size ≤ 12 * m + 10 ∧
      ∀ s : Fin (m + 2) → Bool,
        s ⟨m, by omega⟩ = false →
        C.run s = Function.update s ⟨m + 1, by omega⟩
          (s ⟨m + 1, by omega⟩ ^^ allTrue (firstWires m) s) := by
  by_cases hm5 : m < 5
  · have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · refine ⟨ClassicalCircuit.single (.x (1 : Fin 2)), by simp, by simp, fun s _ => ?_⟩
      simp [firstWires]
    · refine ⟨ClassicalCircuit.single (.cnot (0 : Fin 3) (2 : Fin 3) (by decide)),
        by simp, by simp, fun s _ => ?_⟩
      simp [firstWires, List.finRange]
    · refine ⟨ClassicalCircuit.single (.toffoli (0 : Fin 4) (1 : Fin 4) (3 : Fin 4)
        (by decide) (by decide) (by decide)), by simp, by simp, fun s _ => ?_⟩
      simp [firstWires, List.finRange]
    · let g1 : ClassicalGate 5 := .toffoli (0 : Fin 5) (1 : Fin 5) (3 : Fin 5)
        (by decide) (by decide) (by decide)
      let g2 : ClassicalGate 5 := .toffoli (3 : Fin 5) (2 : Fin 5) (4 : Fin 5)
        (by decide) (by decide) (by decide)
      let C := ((ClassicalCircuit.single g1).append (ClassicalCircuit.single g2)).append
        (ClassicalCircuit.single g1).reverse
      refine ⟨C, by simp [C], by simp [C], fun s hanc => ?_⟩
      have hnd : ∀ L ∈ (ClassicalCircuit.single g1).layers, ∀ a ∈ L.gates,
          g2.target ∉ a.wireSet := by
        intro L hL a ha
        simp only [ClassicalCircuit.layers_single, List.mem_singleton] at hL
        subst hL
        simp only [ClassicalLayer.gates_single, List.mem_singleton] at ha
        subst ha; simp [g1, g2]
      have hsnd := ClassicalCircuit.run_sandwich_single (ClassicalCircuit.single g1) g2
        (fun L hL a ha heq => hnd L hL a ha (heq ▸ a.target_mem_wireSet)) hnd s
      rw [show C = ((ClassicalCircuit.single g1).append (ClassicalCircuit.single g2)).append
        (ClassicalCircuit.single g1).reverse from rfl, hsnd]
      ext q
      by_cases hq : q = (4 : Fin 5)
      · subst hq
        have hanc3 : s (3 : Fin 5) = false := hanc
        simp [g1, g2, hanc3, firstWires, List.finRange, Bool.and_assoc]
      · simp [g2, hq]
    · let g1 : ClassicalGate 6 := .toffoli (0 : Fin 6) (1 : Fin 6) (4 : Fin 6)
        (by decide) (by decide) (by decide)
      let mid : ClassicalCircuit 6 :=
        mcxDirty [(4 : Fin 6), (2 : Fin 6), (3 : Fin 6)] [(0 : Fin 6)] (5 : Fin 6)
      let C := ((ClassicalCircuit.single g1).append mid).append
        (ClassicalCircuit.single g1).reverse
      have hmid := mcxDirty_spec [(4 : Fin 6), (2 : Fin 6), (3 : Fin 6)]
        [(0 : Fin 6)] (5 : Fin 6) (by decide) (by simp)
      refine ⟨C, ?_, ?_, fun s hanc => ?_⟩
      · simp only [C, mid, ClassicalCircuit.depth_append, ClassicalCircuit.depth_single,
          ClassicalCircuit.depth_reverse]
        have : Nat.log 2 4 = 2 := by decide
        have hlen3 : ([(4 : Fin 6), (2 : Fin 6), (3 : Fin 6)]).length = 3 := rfl
        omega
      · simp only [C, mid, ClassicalCircuit.size_append, ClassicalCircuit.size_single,
          ClassicalCircuit.size_reverse]
        have hlen3 : ([(4 : Fin 6), (2 : Fin 6), (3 : Fin 6)]).length = 3 := rfl
        omega
      · have hnd : ∀ L ∈ (ClassicalCircuit.single g1).layers, ∀ a ∈ L.gates,
            (5 : Fin 6) ∉ a.wireSet := by
          intro L hL a ha
          simp only [ClassicalCircuit.layers_single, List.mem_singleton] at hL
          subst hL
          simp only [ClassicalLayer.gates_single, List.mem_singleton] at ha
          subst ha; simp [g1]
        have hsnd := ClassicalCircuit.run_sandwich_update (ClassicalCircuit.single g1) mid hnd s
          (g1.step s (5 : Fin 6) ^^
            allTrue [(4 : Fin 6), (2 : Fin 6), (3 : Fin 6)] (g1.step s))
          (by rw [ClassicalCircuit.run_single]; exact hmid.2.2 (g1.step s))
        rw [show C = ((ClassicalCircuit.single g1).append mid).append
          (ClassicalCircuit.single g1).reverse from rfl, hsnd]
        ext q
        by_cases hq : q = (5 : Fin 6)
        · subst hq
          have hanc4 : s (4 : Fin 6) = false := hanc
          simp [g1, hanc4, firstWires, List.finRange, Bool.and_assoc]
        · simp [hq]
  · rcases exists_mcxPipeline (by omega : 5 ≤ m) with
      ⟨L, P, roots, freeWires, rem, hL2, hL_log, hpowL_le, hPd, hPs, hR_nd, hF_nd, hRem_nd,
        hR_len, hF_len, hRem_le_pow, hRem_le_m, hR_lt, hF_lt, hRem_lt, hdisj_rf,
        hdisj_rem_free, hdisj_rem_roots, hP_not_top, hPspec⟩
    have hfwd : ∃ (Fwd : ClassicalCircuit (m + 2)) (allRoots : List (Fin (m + 2))),
        Fwd.depth ≤ 7 * L + 1 ∧
        Fwd.size ≤ 4 * m ∧
        allRoots.Nodup ∧
        allRoots.length ≤ L + 1 ∧
        (∀ q ∈ allRoots, q.val < m + 1) ∧
        (∀ A ∈ Fwd.layers, ∀ g ∈ A.gates, ⟨m + 1, by omega⟩ ∉ g.wireSet) ∧
        (∀ s : Fin (m + 2) → Bool, s ⟨m, by omega⟩ = false →
          allTrue allRoots (Fwd.run s) = allTrue (firstWires m) s) := by
      by_cases hrem_empty : rem = []
      · refine ⟨P, roots, by omega, by omega, hR_nd, by omega, hR_lt, hP_not_top, ?_⟩
        intro s hanc
        have hsp := (hPspec s hanc).2.2
        rw [hrem_empty, allTrue_nil, Bool.and_true] at hsp
        exact hsp
      · have hrem_free_nd : (rem ++ freeWires).Nodup :=
          List.nodup_append.mpr ⟨hRem_nd, hF_nd,
            fun a ha b hb heq => hdisj_rem_free a ha (heq ▸ hb)⟩
        have hlen_tree : rem.length - 1 ≤ freeWires.length := by omega
        rcases exists_andTreeClean rem freeWires hrem_free_nd hrem_empty hlen_tree with
          ⟨T, out, hTd, hTs, hTtarg, hTwires, hout_mem, hTrun⟩
        let Lx := ClassicalLayer.xLayer freeWires hF_nd
        let Fwd := (P.append (ClassicalCircuit.ofLayer Lx)).append T
        have hout_not_roots : out ∉ roots := by
          intro hm'
          rcases hout_mem with h1 | h2
          · exact hdisj_rem_roots out h1 hm'
          · exact hdisj_rf out hm' h2
        refine ⟨Fwd, out :: roots, ?_, ?_, List.nodup_cons.mpr ⟨hout_not_roots, hR_nd⟩,
          by simp [hR_len], ?_, ?_, ?_⟩
        · have hclog_le : Nat.clog 2 rem.length ≤ L :=
            (Nat.clog_le_iff_le_pow (by omega)).mpr hRem_le_pow
          simp only [Fwd, ClassicalCircuit.depth_append, ClassicalCircuit.depth_ofLayer]
          omega
        · simp only [Fwd, ClassicalCircuit.size_append, ClassicalCircuit.size_ofLayer,
            Lx, ClassicalLayer.gates_xLayer, List.length_map, hF_len, hTs]
          omega
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hqr
          · exact hout_mem.elim (hRem_lt _) (hF_lt _)
          · exact hR_lt q hqr
        · intro A hA g hg hmem
          simp only [Fwd, ClassicalCircuit.layers_append, ClassicalCircuit.layers_ofLayer,
            List.mem_append, List.mem_singleton] at hA
          rcases hA with (hAP | rfl) | hAT
          · exact hP_not_top A hAP g hg hmem
          · simp only [Lx, ClassicalLayer.gates_xLayer, List.mem_map] at hg
            rcases hg with ⟨q, hq, rfl⟩
            simp only [ClassicalGate.wireSet_x, Finset.mem_singleton] at hmem
            subst hmem
            have := hF_lt _ hq; simp at this
          · rcases hTwires A hAT g hg _ hmem with h1 | h2
            · have := hRem_lt _ h1; simp at this
            · have := hF_lt _ h2; simp at this
        · intro s hanc
          rcases hPspec s hanc with ⟨hrem_P, hfree_P, hconj_P⟩
          have hroots_unchanged : ∀ r ∈ roots, Fwd.run s r = P.run s r := by
            intro r hr
            simp only [Fwd, ClassicalCircuit.run_append, ClassicalCircuit.run_ofLayer]
            rw [T.run_of_not_target _ (fun A hA g hg heq =>
              hdisj_rf r hr (by rw [← heq]; exact hTtarg A hA g hg))]
            rw [ClassicalLayer.run_xLayer]; simp [hdisj_rf r hr]
          have hrem_unchanged : ∀ q ∈ rem, Lx.run (P.run s) q = s q := by
            intro q hq
            rw [ClassicalLayer.run_xLayer, ite_eq_right (hdisj_rem_free q hq)]
            exact hrem_P q hq
          rw [allTrue_cons, allTrue_congr hroots_unchanged, firstWires, ← hconj_P]
          cases hrt : allTrue roots (P.run s)
          · simp
          · have hclean : ∀ w ∈ freeWires, Lx.run (P.run s) w = false := by
              intro w hw
              rw [ClassicalLayer.run_xLayer, ite_eq_left hw, hfree_P hrt w hw]
              rfl
            have hout_val : Fwd.run s out = allTrue rem s := by
              simp only [Fwd, ClassicalCircuit.run_append, ClassicalCircuit.run_ofLayer]
              rw [hTrun _ hclean, allTrue_congr hrem_unchanged]
            simp [hout_val]
    rcases hfwd with ⟨Fwd, allRoots, hFd, hFs, hR_nd', hR_len', hR_lt', hF_not_top, hFrun⟩
    let pool : List (Fin (m + 2)) := (List.finRange (m + 1)).map (Fin.castLE (by omega))
    let dirty : List (Fin (m + 2)) := pool.filter (· ∉ allRoots)
    have hpool_nd : pool.Nodup :=
      (List.nodup_finRange (m + 1)).map (fun _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
    have hdirty_nd : dirty.Nodup := hpool_nd.filter _
    have hR_sub : ∀ q ∈ allRoots, q ∈ pool := fun q hq =>
      List.mem_map.mpr ⟨⟨q.val, hR_lt' q hq⟩, List.mem_finRange _, Fin.ext rfl⟩
    have hdirty_len : allRoots.length + dirty.length = m + 1 := by
      have hcount : ∀ l : List (Fin (m + 2)),
          (l.filter (· ∈ allRoots)).length + (l.filter (· ∉ allRoots)).length = l.length := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih =>
          by_cases hx : x ∈ allRoots
          · simp only [List.filter_cons, decide_eq_true hx, decide_eq_false (not_not.mpr hx),
              ite_true, Bool.false_eq_true, ite_false, List.length_cons]
            omega
          · simp only [List.filter_cons, decide_eq_false hx, decide_eq_true hx,
              ite_true, Bool.false_eq_true, ite_false, List.length_cons]
            omega
      have hperm : (pool.filter (· ∈ allRoots)).length = allRoots.length :=
        ((List.perm_ext_iff_of_nodup (hpool_nd.filter _) hR_nd').mpr fun x => by
          simp only [List.mem_filter, decide_eq_true_eq]
          exact ⟨fun h => h.2, fun h => ⟨hR_sub x h, h⟩⟩).length_eq
      have hpool_len : pool.length = m + 1 := by simp [pool]
      have hc := hcount pool
      change (pool.filter (· ∈ allRoots)).length + dirty.length = pool.length at hc
      omega
    have hlen_dirty : allRoots.length ≤ dirty.length + 2 := by
      have h2L : ∀ k, 2 ≤ k → 2 * k ≤ 2 ^ k := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ihk =>
          by_cases hk2 : k = 1
          · subst hk2; norm_num
          · have := ihk (by omega); rw [Nat.pow_succ]; omega
      have := h2L L hL2
      omega
    have hnd_all : (allRoots ++ dirty ++ [(⟨m + 1, by omega⟩ : Fin (m + 2))]).Nodup := by
      rw [List.nodup_append]
      refine ⟨?_, List.nodup_singleton _, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hR_nd', hdirty_nd, fun a ha b hb heq => ?_⟩
        subst heq
        have := (List.mem_filter.mp hb).2
        simp [ha] at this
      · intro a ha b hb heq
        simp only [List.mem_singleton] at hb
        subst hb; subst heq
        rw [List.mem_append] at ha
        rcases ha with h1 | h2
        · have := hR_lt' _ h1; simp at this
        · have hm' := (List.mem_filter.mp h2).1
          rcases List.mem_map.mp hm' with ⟨⟨k, hk⟩, _, heq'⟩
          simp [Fin.ext_iff] at heq'; omega
    let Mid := mcxDirty allRoots dirty ⟨m + 1, by omega⟩
    have hMid := mcxDirty_spec allRoots dirty ⟨m + 1, by omega⟩ hnd_all hlen_dirty
    let C := (Fwd.append Mid).append Fwd.reverse
    refine ⟨C, ?_, ?_, ?_⟩
    · simp only [C, Mid, ClassicalCircuit.depth_append, ClassicalCircuit.depth_reverse]; omega
    · simp only [C, Mid, ClassicalCircuit.size_append, ClassicalCircuit.size_reverse]
      have hL_le_m : L ≤ m := le_trans (Nat.le_of_lt Nat.lt_two_pow_self) hpowL_le
      omega
    · intro s hanc
      have htop_val : Fwd.run s ⟨m + 1, by omega⟩ = s ⟨m + 1, by omega⟩ :=
        Fwd.run_of_not_target s (fun A hA g hg heq =>
          hF_not_top A hA g hg (heq ▸ g.target_mem_wireSet))
      have hsnd := ClassicalCircuit.run_sandwich_update Fwd Mid hF_not_top s
        (Fwd.run s ⟨m + 1, by omega⟩ ^^ allTrue allRoots (Fwd.run s))
        (hMid.2.2 (Fwd.run s))
      rw [htop_val, hFrun s hanc] at hsnd
      exact hsnd

/-! ### Wire-embedded `MCX`, white `MCX`, and `0`-controlled multi-qubit phase gate -/

private def embedControlsAncTarget {N : ℕ} (cs : List (Fin N)) (anc target : Fin N)
    (hnd : (cs ++ [anc, target]).Nodup) :
    { f : Fin (cs.length + 2) → Fin N //
      Function.Injective f ∧
      (∀ i : Fin cs.length, f (Fin.castLE (by omega) i) = cs[i.val]) ∧
      f ⟨cs.length, by omega⟩ = anc ∧
      f ⟨cs.length + 1, by omega⟩ = target ∧
      ∀ i, f i ∈ cs ∨ f i = anc ∨ f i = target } := by
  let L := cs ++ [anc, target]
  have hlen : L.length = cs.length + 2 := by simp [L]
  let f : Fin (cs.length + 2) → Fin N := fun i => L[i.val]'(by omega)
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hget : L[i.val]'(by omega) = L[j.val]'(by omega) := hij
    have hfin := List.nodup_iff_injective_getElem.mp hnd
      (a₁ := ⟨i.val, by change i.val < L.length; omega⟩)
      (a₂ := ⟨j.val, by change j.val < L.length; omega⟩) hget
    exact Fin.ext (congrArg (fun x : Fin L.length => x.val) hfin)
  · intro i
    simp only [f, L, Fin.val_castLE]
    exact List.getElem_append_left i.isLt
  · simp only [f, L]
    rw [List.getElem_append_right le_rfl]; simp
  · simp only [f, L]
    rw [List.getElem_append_right (by omega : cs.length ≤ cs.length + 1)]
    have : cs.length + 1 - cs.length = 1 := by omega
    simp [this]
  · intro i
    have hmem : f i ∈ L := List.getElem_mem _
    simp only [L, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    exact hmem

/-- `O(log |cs|)`-depth, `O(|cs|)`-size `MCX` on an arbitrary duplicate-free list of controls `cs`,
one clean ancilla `anc`, and target `target`, touching only wires in `cs ++ [anc, target]`. -/
theorem exists_mcxLogDepth_on {N : ℕ} (cs : List (Fin N)) (anc target : Fin N)
    (hnd : (cs ++ [anc, target]).Nodup) :
    ∃ C : ClassicalCircuit N,
      C.depth ≤ 18 * Nat.log 2 cs.length + 10 ∧
      C.size ≤ 12 * cs.length + 10 ∧
      (∀ A ∈ C.layers, ∀ g ∈ A.gates, ∀ q ∈ g.wireSet, q ∈ cs ∨ q = anc ∨ q = target) ∧
      ∀ s : Fin N → Bool, s anc = false →
        C.run s = Function.update s target (s target ^^ allTrue cs s) := by
  rcases embedControlsAncTarget cs anc target hnd with ⟨f, hfinj, hfc, hfa, hft, hfmem⟩
  rcases exists_mcxLogDepth cs.length with ⟨C₀, hd₀, hs₀, hrun₀⟩
  let C := C₀.mapWires f hfinj
  refine ⟨C, by simpa [C] using hd₀, by simpa [C] using hs₀, ?_, ?_⟩
  · intro A hA g hg q hq
    rcases C₀.wireSet_mapWires_mem f hfinj hA hg hq with ⟨i, rfl⟩
    exact hfmem i
  · intro s hanc
    have hanc' : (s ∘ f) ⟨cs.length, by omega⟩ = false := by
      simp [Function.comp, hfa, hanc]
    have hall_eq : allTrue (firstWires cs.length) (s ∘ f) = allTrue cs s := by
      apply Bool.eq_iff_iff.mpr
      rw [allTrue_firstWires_iff, allTrue_eq_true_iff]
      constructor
      · intro h q hq
        rcases List.mem_iff_getElem.mp hq with ⟨i, hi, rfl⟩
        have h1 := h i hi
        have hfi : f ⟨i, by omega⟩ = cs[i] := hfc ⟨i, hi⟩
        simpa [Function.comp, hfi] using h1
      · intro h i hi
        have h1 := h (cs[i]) (List.getElem_mem hi)
        have hfi : f ⟨i, by omega⟩ = cs[i] := hfc ⟨i, hi⟩
        simpa [Function.comp, hfi] using h1
    ext q
    by_cases hrange : ∃ i, f i = q
    · rcases hrange with ⟨i, rfl⟩
      rw [C₀.run_mapWires_apply f hfinj s i, hrun₀ (s ∘ f) hanc', hall_eq]
      by_cases hi : i = ⟨cs.length + 1, by omega⟩
      · subst hi; simp [hft, Function.comp]
      · have hne : f i ≠ target := fun h => hi (hfinj (h.trans hft.symm))
        simp [hi, hne, Function.comp]
    · push Not at hrange
      rw [C₀.run_mapWires_of_not_range f hfinj s hrange]
      have hne : q ≠ target := fun h => hrange ⟨cs.length + 1, by omega⟩ (hft.trans h.symm)
      simp [hne]

/-- `O(log |cs|)`-depth, `O(|cs|)`-size `0`-controlled (white) `MCX` on controls `cs`, one clean
ancilla `anc`, and target `target`, flipping `target` iff every wire in `cs` is `false`. -/
theorem exists_whiteMCXLogDepth_on {N : ℕ} (cs : List (Fin N)) (anc target : Fin N)
    (hnd : (cs ++ [anc, target]).Nodup) :
    ∃ C : ClassicalCircuit N,
      C.depth ≤ 18 * Nat.log 2 cs.length + 12 ∧
      C.size ≤ 14 * cs.length + 10 ∧
      (∀ A ∈ C.layers, ∀ g ∈ A.gates, ∀ q ∈ g.wireSet, q ∈ cs ∨ q = anc ∨ q = target) ∧
      ∀ s : Fin N → Bool, s anc = false →
        C.run s = Function.update s target (s target ^^ cs.all fun q => !s q) := by
  have hcs_nd : cs.Nodup := hnd.sublist (List.sublist_append_left cs _)
  have hanc_not_cs : anc ∉ cs := by
    intro hm
    rw [List.nodup_append] at hnd
    exact hnd.2.2 anc hm anc (List.mem_cons_self ..) rfl
  have htarg_not_cs : target ∉ cs := by
    intro hm
    rw [List.nodup_append] at hnd
    exact hnd.2.2 target hm target (List.mem_cons_of_mem anc (List.mem_singleton.mpr rfl)) rfl
  rcases exists_mcxLogDepth_on cs anc target hnd with ⟨Cmcx, hd, hs, hwires, hrun⟩
  let Lx := ClassicalLayer.xLayer cs hcs_nd
  let C := ((ClassicalCircuit.ofLayer Lx).append Cmcx).append (ClassicalCircuit.ofLayer Lx)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · simp only [C, ClassicalCircuit.depth_append, ClassicalCircuit.depth_ofLayer]; omega
  · simp only [C, ClassicalCircuit.size_append, ClassicalCircuit.size_ofLayer,
      Lx, ClassicalLayer.gates_xLayer, List.length_map]; omega
  · intro A hA g hg q hq
    simp only [C, ClassicalCircuit.layers_append, ClassicalCircuit.layers_ofLayer,
      List.mem_append, List.mem_singleton] at hA
    rcases hA with (rfl | hAmcx) | rfl
    · simp only [Lx, ClassicalLayer.gates_xLayer, List.mem_map] at hg
      rcases hg with ⟨c, hc, rfl⟩
      simp only [ClassicalGate.wireSet_x, Finset.mem_singleton] at hq
      exact Or.inl (hq ▸ hc)
    · exact hwires A hAmcx g hg q hq
    · simp only [Lx, ClassicalLayer.gates_xLayer, List.mem_map] at hg
      rcases hg with ⟨c, hc, rfl⟩
      simp only [ClassicalGate.wireSet_x, Finset.mem_singleton] at hq
      exact Or.inl (hq ▸ hc)
  · intro s hanc
    simp only [C, ClassicalCircuit.run_append, ClassicalCircuit.run_ofLayer]
    have hanc1 : Lx.run s anc = false := by
      rw [ClassicalLayer.run_xLayer]; simp [hanc_not_cs, hanc]
    rw [hrun (Lx.run s) hanc1]
    have hall : allTrue cs (Lx.run s) = cs.all fun q => !s q := by
      have aux : ∀ l : List (Fin N), (∀ c ∈ l, c ∈ cs) →
          allTrue l (Lx.run s) = l.all fun q => !s q := by
        intro l; induction l with
        | nil => intro _; simp
        | cons c l ih =>
          intro hl
          rw [allTrue_cons, List.all_cons, ClassicalLayer.run_xLayer,
            ite_eq_left (hl c (List.mem_cons_self ..)),
            ih (fun x hx => hl x (List.mem_cons_of_mem c hx))]
      exact aux cs (fun _ h => h)
    have htarg1 : Lx.run s target = s target := by
      rw [ClassicalLayer.run_xLayer]; simp [htarg_not_cs]
    rw [hall, htarg1]
    ext q
    rw [ClassicalLayer.run_xLayer]
    by_cases hqt : q = target
    · subst hqt; simp [htarg_not_cs]
    · rw [Function.update_of_ne hqt, Function.update_of_ne hqt, ClassicalLayer.run_xLayer]
      by_cases hqcs : q ∈ cs <;> simp [hqcs]

/-- **Logarithmic-depth `0`-controlled multi-qubit phase gate**:
On `n + 2` qubits (data register `0..n-1`, two clean ancillae `n` and `n + 1`), implements
`|x⟩|0⟩|0⟩ ↦ exp(i φ) |x⟩|0⟩|0⟩` if `x = 0...0` and `|x⟩|0⟩|0⟩` otherwise, in depth
`≤ 36 * Nat.log 2 n + 25` and size `≤ 28 * n + 25`. -/
theorem exists_mcPhaseLogDepth (n : ℕ) (φ : ℝ) :
    ∃ C : LayeredCircuit (n + 2),
      C.depth ≤ 36 * Nat.log 2 n + 25 ∧
      C.size ≤ 28 * n + 25 ∧
      ∀ s : Fin (n + 2) → Bool,
        s ⟨n, by omega⟩ = false →
        s ⟨n + 1, by omega⟩ = false →
        C.eval (ket s) =
          (if ∀ i : Fin n, s (Fin.castLE (by omega) i) = false then
            Complex.exp (Complex.I * φ)
          else 1) • ket s := by
  let cs : List (Fin (n + 2)) := firstWires n
  have hnd : (cs ++ [(⟨n, by omega⟩ : Fin (n + 2)), ⟨n + 1, by omega⟩]).Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact (List.nodup_finRange n).map (fun _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
    · simp [Fin.ext_iff]
    · intro a ha b hb heq
      rcases List.mem_map.mp ha with ⟨⟨i, hi⟩, _, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> simp [Fin.ext_iff] at heq <;> omega
  rcases exists_whiteMCXLogDepth_on cs ⟨n, by omega⟩ ⟨n + 1, by omega⟩ hnd with
    ⟨Cw, hd, hs, _, hrun⟩
  have hcs_len : cs.length = n := by simp [cs, firstWires]
  let Pgate : LayeredCircuit (n + 2) :=
    LayeredCircuit.single (placedPhase φ (⟨n + 1, by omega⟩ : Fin (n + 2))) (by simp)
  let C := (Cw.toLayeredCircuit.append Pgate).append Cw.reverse.toLayeredCircuit
  refine ⟨C, ?_, ?_, ?_⟩
  · simp only [C, Pgate, LayeredCircuit.depth_append, ClassicalCircuit.depth_toLayeredCircuit,
      LayeredCircuit.depth_single, ClassicalCircuit.depth_reverse]
    rw [hcs_len] at hd; omega
  · simp only [C, Pgate, LayeredCircuit.size_append, ClassicalCircuit.size_toLayeredCircuit,
      LayeredCircuit.size_single, ClassicalCircuit.size_reverse]
    rw [hcs_len] at hs; omega
  · intro s hanc1 hanc2
    set b : Bool := cs.all fun q => !s q
    have hb_iff : b = true ↔ ∀ i : Fin n, s (Fin.castLE (by omega) i) = false := by
      simp only [b, List.all_eq_true, Bool.not_eq_true']
      constructor
      · intro h i
        exact h _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      · intro h q hq
        rcases List.mem_map.mp hq with ⟨i, _, rfl⟩
        exact h i
    have hrun_s : Cw.run s = Function.update s ⟨n + 1, by omega⟩ b := by
      rw [hrun s hanc1, hanc2, Bool.false_xor]
    simp only [C, LayeredCircuit.eval_append, Cw.eval_toLayeredCircuit_ket]
    have hP_eval : Pgate.eval (ket (Cw.run s)) =
        (if b = true then Complex.exp (Complex.I * φ) else 1) • ket (Cw.run s) := by
      simp only [Pgate, LayeredCircuit.eval_single, eval_placedPhase_ket, hrun_s,
        Function.update_self]
    rw [hP_eval, map_smul, Cw.reverse.eval_toLayeredCircuit_ket, Cw.run_reverse_run]
    by_cases h : ∀ i : Fin n, s (Fin.castLE (by omega) i) = false
    · rw [ite_eq_left (hb_iff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hb_iff.mp h), ite_eq_right h]

end Papers.arxiv_2603_16527
