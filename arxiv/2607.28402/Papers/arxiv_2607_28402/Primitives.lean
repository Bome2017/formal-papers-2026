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

public import Papers.arxiv_2607_28402.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Low-Depth Quantum Circuit Primitives (`arXiv:2607.28402`, §2.2)

This module proves the low-depth reversible quantum circuit primitives over `nctGateSet`:

* `fact_fan` (`fact:fan`, `main.tex:173-179`): quantum fan-out and fan-in gates in `O(n)` size,
  `O(log n)` depth, and `0` ancilla.
* `fact_toffoli_fanin` (`fact:Toffoli_fanin`, `main.tex:180-184`): Toffoli fan-in gate in `O(n)`
  size, `O(log n)` depth, and `0` ancilla.
-/

public section

namespace Papers.arxiv_2607_28402

open Cslib.Quantum Finset

/-! ### Boolean parity and conjunction over `Fin n` -/

/-- Parity (XOR) of all bits of `v : Fin n → Bool`. -/
def finXor : ∀ {n : ℕ}, (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, v => xor (v 0) (finXor (fun i => v i.succ))

/-- Conjunction (AND) of all bits of `v : Fin n → Bool`. -/
def finAll : ∀ {n : ℕ}, (Fin n → Bool) → Bool
  | 0, _ => true
  | _ + 1, v => v 0 && finAll (fun i => v i.succ)

/-- `finXor` on `Fin 0` is `false`. -/
@[simp] theorem finXor_zero (v : Fin 0 → Bool) : finXor v = false := by
  unfold finXor; rfl

/-- `finAll` on `Fin 0` is `true`. -/
@[simp] theorem finAll_zero (v : Fin 0 → Bool) : finAll v = true := by
  unfold finAll; rfl

/-- `finAll v = true` iff every bit of `v` is `true`. -/
theorem finAll_eq_true_iff {n : ℕ} (v : Fin n → Bool) :
    finAll v = true ↔ ∀ i : Fin n, v i = true := by
  induction n with
  | zero => simp [finAll]
  | succ n ih =>
    simp only [finAll, Bool.and_eq_true, ih, Fin.forall_fin_succ]

/-- `finXor` splits additively across `Fin (a + b)`. -/
theorem finXor_add {a b : ℕ} (v : Fin (a + b) → Bool) :
    finXor v = xor (finXor (fun i : Fin a => v (Fin.castAdd b i)))
      (finXor (fun j : Fin b => v (Fin.natAdd a j))) := by
  induction a with
  | zero =>
    simp only [finXor_zero, Bool.false_xor]
    have h0 : (0 + b) = b := Nat.zero_add b
    have hcast : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (u : Fin m₁ → Bool),
        finXor u = finXor (fun j : Fin m₂ => u (j.cast h.symm)) := by
      intro m₁ m₂ h u; subst h; rfl
    rw [hcast h0 v]
    congr 1; funext j; congr 1; ext; simp
  | succ a ih =>
    have hsucc : ∀ (v : Fin (a + 1 + b) → Bool),
        finXor v = xor (v 0) (finXor (fun k : Fin (a + b) =>
          v ⟨k.val + 1, by omega⟩)) := by
      intro w
      have hcast : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (u : Fin m₁ → Bool),
          finXor u = finXor (fun i : Fin m₂ => u (i.cast h.symm)) := by
        intro m₁ m₂ h u; subst h; rfl
      rw [hcast (show a + 1 + b = a + b + 1 by omega) w]
      rfl
    rw [hsucc v, ih (fun k : Fin (a + b) => v ⟨k.val + 1, by omega⟩)]
    simp only [finXor]
    have h1 : (fun i : Fin a => v ⟨(Fin.castAdd b i).val + 1, by omega⟩) =
        fun i : Fin a => v (Fin.castAdd b i.succ) := by
      funext i; congr 1
    have h2 : (fun j : Fin b => v ⟨(Fin.natAdd a j).val + 1, by omega⟩) =
        fun j : Fin b => v (Fin.natAdd (a + 1) j) := by
      funext j; congr 1; ext; simp [Fin.natAdd]; omega
    have h0 : v 0 = v (Fin.castAdd b 0) := by congr 1
    rw [h1, h2, h0, Bool.xor_assoc]

/-- `finXor` is additive under pointwise XOR. -/
theorem finXor_xor {n : ℕ} (u v : Fin n → Bool) :
    finXor (fun i => xor (u i) (v i)) = xor (finXor u) (finXor v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finXor, ih]
    cases u 0 <;> cases v 0 <;> cases finXor (fun i => u i.succ) <;>
      cases finXor (fun i => v i.succ) <;> rfl

/-- `finXor` is invariant under reindexing by a `Fin` equivalence (in particular `cast`). -/
theorem finXor_cast {n m : ℕ} (h : n = m) (v : Fin m → Bool) :
    finXor (fun i : Fin n => v (i.cast h)) = finXor v := by
  subst h; rfl

/-- `finXor` on a `Fin 1` vector is its single entry. -/
@[simp] theorem finXor_one (v : Fin 1 → Bool) : finXor v = v 0 := by
  simp [finXor]

/-- `finAll` is invariant under `Fin.cast`. -/
theorem finAll_cast {n m : ℕ} (h : n = m) (v : Fin m → Bool) :
    finAll (fun i : Fin n => v (i.cast h)) = finAll v := by
  subst h; rfl

/-- Updating a single coordinate `j` of `v` flips `finXor v` by `xor (v j) b`. -/
theorem finXor_update {n : ℕ} (v : Fin n → Bool) (j : Fin n) (b : Bool) :
    finXor (Function.update v j b) = xor (finXor v) (xor (v j) b) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [finXor, Function.update_self]
      have htail : (fun i : Fin n => Function.update v 0 b i.succ) = fun i => v i.succ := by
        funext i; exact Function.update_of_ne (Fin.succ_ne_zero i) _ _
      rw [htail]
      cases v 0 <;> cases b <;> cases finXor (fun i => v i.succ) <;> rfl
    · simp only [finXor, Function.update_of_ne (Fin.succ_ne_zero j').symm]
      have htail : (fun i : Fin n => Function.update v j'.succ b i.succ) =
          Function.update (fun i : Fin n => v i.succ) j' b := by
        funext i
        by_cases h : i = j'
        · subst h; simp
        · simp [Function.update_of_ne h, Function.update_of_ne (Fin.succ_injective _ |>.ne h)]
      rw [htail, ih (fun i => v i.succ) j']
      cases v 0 <;> cases finXor (fun i => v i.succ) <;> cases v j'.succ <;> cases b <;> rfl

/-- `finXor` of an all-`false` vector is `false`. -/
@[simp] theorem finXor_const_false (n : ℕ) : finXor (fun _ : Fin n => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finXor, ih]

/-- `finXor` is invariant under permutation of coordinates. -/
theorem finXor_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (v : Fin n → Bool) :
    finXor (v ∘ e) = finXor v := by
  suffices h : ∀ (m : ℕ) (u : Fin m → Bool),
      finXor u = decide ((Finset.univ.filter (fun i : Fin m => u i = true)).card % 2 = 1) by
    rw [h n (v ∘ e), h n v]
    congr 2; congr 1
    refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
    · intro i hi; simp_all
    · intro i₁ _ i₂ _ heq; exact e.injective heq
    · intro j hj; exact ⟨e.symm j, by simp_all, by simp⟩
  intro m u
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finXor, ih (fun i => u i.succ)]
    have hcard : (Finset.univ.filter (fun i : Fin (m + 1) => u i = true)).card =
        (if u 0 = true then 1 else 0) +
        (Finset.univ.filter (fun i : Fin m => u i.succ = true)).card := by
      have hsplit : Finset.univ.filter (fun i : Fin (m + 1) => u i = true) =
          (if u 0 = true then ({0} : Finset (Fin (m + 1))) else ∅) ∪
          (Finset.univ.filter (fun i : Fin m => u i.succ = true)).map
            ⟨Fin.succ, Fin.succ_injective m⟩ := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · split_ifs with h0 <;> simp [h0]
        · split_ifs with h0 <;> simp [Fin.succ_ne_zero]
      rw [hsplit, Finset.card_union_of_disjoint]
      · split_ifs <;> simp
      · split_ifs
        · simp [Fin.succ_ne_zero]
        · exact Finset.disjoint_empty_left _
    rw [hcard]
    set c := (Finset.univ.filter (fun i : Fin m => u i.succ = true)).card
    cases u 0
    · simp
    · simp only [↓reduceIte, Bool.true_xor]
      by_cases hc : c % 2 = 1
      · simp [hc, show (1 + c) % 2 ≠ 1 by omega]
      · simp [hc, show (1 + c) % 2 = 1 by omega]

/-! ### Helper embeddings on `Fin` -/

/-- Embedding of `Fin m` into `Fin n` starting at offset `o`. -/
def sliceEmb (o m n : ℕ) (h : o + m ≤ n) : Fin m ↪ Fin n :=
  ⟨fun i => ⟨o + i.val, by omega⟩, fun i j hij => Fin.ext (by
    have := congrArg Fin.val hij; dsimp at this; omega)⟩

@[simp] theorem sliceEmb_apply_val (o m n : ℕ) (h : o + m ≤ n) (i : Fin m) :
    (sliceEmb o m n h i).val = o + i.val := by
  unfold sliceEmb; rfl

/-- Two `sliceEmb` blocks are wire-disjoint when one ends before the other starts. -/
theorem disjoint_sliceEmb {o₁ m₁ o₂ m₂ N : ℕ} (h₁ : o₁ + m₁ ≤ N) (h₂ : o₂ + m₂ ≤ N)
    (hsep : o₁ + m₁ ≤ o₂) (C₁ : Circuit m₁) (C₂ : Circuit m₂) :
    CircuitsDisjoint (Circuit.mapWires (sliceEmb o₁ m₁ N h₁) C₁)
      (Circuit.mapWires (sliceEmb o₂ m₂ N h₂) C₂) := by
  rw [circuitsDisjoint_iff, Finset.disjoint_left]
  intro q hq₁ hq₂
  have h1 := circuitWires_mapWires_subset (sliceEmb o₁ m₁ N h₁) C₁ hq₁
  have h2 := circuitWires_mapWires_subset (sliceEmb o₂ m₂ N h₂) C₂ hq₂
  rw [Finset.mem_map] at h1 h2
  rcases h1 with ⟨i, _, hi⟩
  rcases h2 with ⟨j, _, hj⟩
  have hv := congrArg Fin.val (hi.trans hj.symm)
  simp only [sliceEmb_apply_val] at hv
  omega

/-- Embedding `Fin (1 + n)` by placing wire `0` at `c` and `1 + i` at `t i`. -/
def consEmb {n N : ℕ} (c : Fin N) (t : Fin n ↪ Fin N) (hc : ∀ i, t i ≠ c) :
    Fin (1 + n) ↪ Fin N :=
  ⟨fun k => if h : k.val = 0 then c else t ⟨k.val - 1, by omega⟩, by
    intro a b hab
    dsimp only at hab
    split_ifs at hab with ha hb hb
    · exact Fin.ext (ha.trans hb.symm)
    · exact absurd hab.symm (hc _)
    · exact absurd hab (hc _)
    · have hEq := t.injective hab
      exact Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega)⟩

/-- Embedding `Fin (n + 1)` by placing `i < n` at `s i` and `n` at `t`. -/
def snocEmb {n N : ℕ} (s : Fin n ↪ Fin N) (t : Fin N) (ht : ∀ i, s i ≠ t) :
    Fin (n + 1) ↪ Fin N :=
  ⟨fun k => if h : k.val < n then s ⟨k.val, h⟩ else t, by
    intro a b hab
    dsimp only at hab
    split_ifs at hab with ha hb hb
    · have hEq := s.injective hab
      exact Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega)
    · exact absurd hab (ht _)
    · exact absurd hab.symm (ht _)
    · exact Fin.ext (by omega)⟩

/-! ### Fact 1 (`fact:fan`, `main.tex:173-179`): Quantum fan-out and fan-in -/

/-- Binary-tree parity accumulator on `n` qubits (`n ≥ 1`): leaves `wire 0` holding `finXor x`. -/
noncomputable def parityTree : (n : ℕ) → Circuit n
  | 0 => []
  | 1 => []
  | n + 2 =>
    let N := n + 2
    let m := N / 2
    let k := N - m
    have hm : m < N := Nat.div_lt_self (by omega) (by omega)
    have hk : k < N := by omega
    have hmk : m + k ≤ N := by omega
    let eL : Fin m ↪ Fin N := sliceEmb 0 m N (by omega)
    let eR : Fin k ↪ Fin N := sliceEmb m k N hmk
    let cL := Circuit.mapWires eL (parityTree m)
    let cR := Circuit.mapWires eR (parityTree k)
    have hmpos : 0 < m := by omega
    have hmN : m < N := hm
    cL ++ cR ++ [cnotGate ⟨m, hmN⟩ ⟨0, by omega⟩ (by
      intro h; have := congrArg Fin.val h; dsimp at this; omega)]
termination_by n => n

/-- `parityTree n` lies over `nctGateSet`. -/
theorem isOver_parityTree (n : ℕ) : Circuit.IsOver nctGateSet (parityTree n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => unfold parityTree; exact isOver_nil _
    | 1 => unfold parityTree; exact isOver_nil _
    | n + 2 =>
      unfold parityTree
      have hm : (n + 2) / 2 < n + 2 := Nat.div_lt_self (by omega) (by omega)
      have hk : n + 2 - (n + 2) / 2 < n + 2 := by omega
      exact isOver_append
        (isOver_append (isOver_mapWires _ (ih _ hm)) (isOver_mapWires _ (ih _ hk)))
        (isOver_cnotGate _ _ _)

/-- Size and depth bounds for `parityTree n`. -/
theorem parityTree_resources (n : ℕ) :
    (parityTree n).length ≤ n - 1 ∧ circuitDepth (parityTree n) ≤ Nat.clog 2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [parityTree]
    | 1 => simp [parityTree]
    | n + 2 =>
      let N := n + 2
      let m := N / 2
      let k := N - m
      have hm : m < N := Nat.div_lt_self (by omega) (by omega)
      have hk : k < N := by omega
      have h1 := ih m hm
      have h2 := ih k hk
      have hN : parityTree N =
          Circuit.mapWires (sliceEmb 0 m N (by omega)) (parityTree m) ++
          Circuit.mapWires (sliceEmb m k N (by omega)) (parityTree k) ++
          [cnotGate ⟨m, hm⟩ ⟨0, by omega⟩ (by
            intro h; have := congrArg Fin.val h; dsimp at this; omega)] := by
        conv_lhs => unfold parityTree
      rw [hN]
      constructor
      · simp only [List.length_append, List.length_singleton, Circuit.mapWires, List.length_map]
        have : 1 ≤ m := by omega
        have : 1 ≤ k := by omega
        omega
      · have hdisj := disjoint_sliceEmb (o₁ := 0) (m₁ := m) (o₂ := m) (m₂ := k) (N := N)
          (by omega) (by omega) (by omega) (parityTree m) (parityTree k)
        have hd_cnot : circuitDepth [cnotGate (N := N) ⟨m, hm⟩ ⟨0, by omega⟩ (by
            intro h; have := congrArg Fin.val h; dsimp at this; omega)] = 1 :=
          circuitDepth_singleton _ (by simp)
        have hd_le : circuitDepth (Circuit.mapWires (sliceEmb 0 m N (by omega)) (parityTree m) ++
            Circuit.mapWires (sliceEmb m k N (by omega)) (parityTree k) ++
            [cnotGate ⟨m, hm⟩ ⟨0, by omega⟩ (by
              intro h; have := congrArg Fin.val h; dsimp at this; omega)]) ≤
            max (circuitDepth (parityTree m)) (circuitDepth (parityTree k)) + 1 := by
          calc circuitDepth _
              ≤ circuitDepth (Circuit.mapWires (sliceEmb 0 m N (by omega)) (parityTree m) ++
                  Circuit.mapWires (sliceEmb m k N (by omega)) (parityTree k)) + 1 := by
                rw [← hd_cnot]; exact circuitDepth_append_le _ _
            _ = max (circuitDepth (parityTree m)) (circuitDepth (parityTree k)) + 1 := by
                rw [circuitDepth_append_of_disjoint hdisj, circuitDepth_mapWires,
                  circuitDepth_mapWires]
        have hclog_m : Nat.clog 2 m + 1 ≤ Nat.clog 2 (n + 2) := by
          conv_rhs => rw [Nat.clog_of_one_lt (by omega) (by omega)]
          exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
        have hclog_k : Nat.clog 2 k + 1 ≤ Nat.clog 2 (n + 2) := by
          conv_rhs => rw [Nat.clog_of_one_lt (by omega) (by omega)]
          exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
        omega

/-- Classical action of `parityTree n` (`n ≥ 1`): places `finXor x` onto wire `0`. -/
theorem computesClassical_parityTree (n : ℕ) (hn : 0 < n) :
    ∃ φ : (Fin n → Bool) → Fin n → Bool,
      ComputesClassical (parityTree n) φ ∧ ∀ x, φ x ⟨0, hn⟩ = finXor x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      refine ⟨id, by unfold parityTree; exact computesClassical_nil, fun x => ?_⟩
      simp [finXor]
    | n + 2 =>
      let N := n + 2
      let m := N / 2
      let k := N - m
      have hm_lt : m < N := Nat.div_lt_self (by omega) (by omega)
      have hk_lt : k < N := by omega
      have hm_pos : 0 < m := by omega
      have hk_pos : 0 < k := by omega
      obtain ⟨φL, hCL, h0L⟩ := ih m hm_lt hm_pos
      obtain ⟨φR, hCR, h0R⟩ := ih k hk_lt hk_pos
      let eL : Fin m ↪ Fin N := sliceEmb 0 m N (by omega)
      let eR : Fin k ↪ Fin N := sliceEmb m k N (by omega)
      have hL := computesClassical_mapWires eL hCL
      have hR := computesClassical_mapWires eR hCR
      have hCnot := computesClassical_cnotGate (N := N) ⟨m, hm_lt⟩ ⟨0, by omega⟩ (by
        intro h; have := congrArg Fin.val h; dsimp at this; omega)
      have hAll := computesClassical_append (computesClassical_append hL hR) hCnot
      have hN : parityTree N =
          Circuit.mapWires eL (parityTree m) ++
          Circuit.mapWires eR (parityTree k) ++
          [cnotGate ⟨m, hm_lt⟩ ⟨0, by omega⟩ (by
            intro h; have := congrArg Fin.val h; dsimp at this; omega)] := by
        conv_lhs => unfold parityTree
      refine ⟨_, by rwa [hN], fun x => ?_⟩
      simp only [Function.comp_apply, Function.update_self]
      have heL0 : eL ⟨0, hm_pos⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [eL])
      have heR0 : eR ⟨0, hk_pos⟩ = ⟨m, hm_lt⟩ := Fin.ext (by simp [eR])
      have h0notR : ∀ i : Fin k, eR i ≠ ⟨0, by omega⟩ := fun i hi => by
        have := congrArg Fin.val hi; simp [eR] at this; omega
      have hR_comp : (glue eL (φL (x ∘ eL)) x) ∘ eR = x ∘ eR := by
        funext i
        refine glue_of_not eL _ x fun j hj => ?_
        have := congrArg Fin.val hj; simp [eL, eR] at this; omega
      have hval0 : glue eR (φR ((glue eL (φL (x ∘ eL)) x) ∘ eR))
          (glue eL (φL (x ∘ eL)) x) ⟨0, by omega⟩ = finXor (x ∘ eL) := by
        rw [glue_of_not eR _ _ h0notR, ← heL0, glue_apply_emb, h0L]
      have hvalm : glue eR (φR ((glue eL (φL (x ∘ eL)) x) ∘ eR))
          (glue eL (φL (x ∘ eL)) x) ⟨m, hm_lt⟩ = finXor (x ∘ eR) := by
        rw [← heR0, glue_apply_emb, hR_comp, h0R]
      rw [hval0, hvalm]
      have hsplit := finXor_add (a := m) (b := k) (fun i : Fin (m + k) => x (i.cast (by omega)))
      rw [finXor_cast (show m + k = N by omega) x] at hsplit
      rw [hsplit]
      congr 1; congr 1; funext i; exact congrArg x (Fin.ext (by simp [eL]))

/-- Binary-tree broadcast circuit on `n` qubits (`n ≥ 1`): turns flipping wire `0` into flipping
all `n` wires. -/
noncomputable def spreadTree : (n : ℕ) → Circuit n
  | 0 => []
  | 1 => []
  | n + 2 =>
    let N := n + 2
    let m := N / 2
    let k := N - m
    have hm : m < N := Nat.div_lt_self (by omega) (by omega)
    have hmk : m + k ≤ N := by omega
    let eL : Fin m ↪ Fin N := sliceEmb 0 m N (by omega)
    let eR : Fin k ↪ Fin N := sliceEmb m k N hmk
    [cnotGate ⟨0, by omega⟩ ⟨m, hm⟩ (by
      intro h; have := congrArg Fin.val h; dsimp at this; omega)] ++
      (Circuit.mapWires eL (spreadTree m) ++ Circuit.mapWires eR (spreadTree k))
termination_by n => n

/-- `spreadTree n` lies over `nctGateSet`. -/
theorem isOver_spreadTree (n : ℕ) : Circuit.IsOver nctGateSet (spreadTree n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => unfold spreadTree; exact isOver_nil _
    | 1 => unfold spreadTree; exact isOver_nil _
    | n + 2 =>
      unfold spreadTree
      have hm : (n + 2) / 2 < n + 2 := Nat.div_lt_self (by omega) (by omega)
      have hk : n + 2 - (n + 2) / 2 < n + 2 := by omega
      exact isOver_append (isOver_cnotGate _ _ _)
        (isOver_append (isOver_mapWires _ (ih _ hm)) (isOver_mapWires _ (ih _ hk)))

/-- Size and depth bounds for `spreadTree n`. -/
theorem spreadTree_resources (n : ℕ) :
    (spreadTree n).length ≤ n - 1 ∧ circuitDepth (spreadTree n) ≤ Nat.clog 2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [spreadTree]
    | 1 => simp [spreadTree]
    | n + 2 =>
      let N := n + 2
      let m := N / 2
      let k := N - m
      have hm : m < N := Nat.div_lt_self (by omega) (by omega)
      have hk : k < N := by omega
      have h1 := ih m hm
      have h2 := ih k hk
      have hN : spreadTree N =
          [cnotGate ⟨0, by omega⟩ ⟨m, hm⟩ (by
            intro h; have := congrArg Fin.val h; dsimp at this; omega)] ++
          (Circuit.mapWires (sliceEmb 0 m N (by omega)) (spreadTree m) ++
           Circuit.mapWires (sliceEmb m k N (by omega)) (spreadTree k)) := by
        conv_lhs => unfold spreadTree
      rw [hN]
      constructor
      · simp only [List.length_append, List.length_singleton, Circuit.mapWires, List.length_map]
        have : 1 ≤ m := by omega
        have : 1 ≤ k := by omega
        omega
      · have hdisj := disjoint_sliceEmb (o₁ := 0) (m₁ := m) (o₂ := m) (m₂ := k) (N := N)
          (by omega) (by omega) (by omega) (spreadTree m) (spreadTree k)
        have hd_cnot : circuitDepth [cnotGate (N := N) ⟨0, by omega⟩ ⟨m, hm⟩ (by
            intro h; have := congrArg Fin.val h; dsimp at this; omega)] = 1 :=
          circuitDepth_singleton _ (by simp)
        have hd_le : circuitDepth
            ([cnotGate (N := N) ⟨0, by omega⟩ ⟨m, hm⟩ (by
              intro h; have := congrArg Fin.val h; dsimp at this; omega)] ++
             (Circuit.mapWires (sliceEmb 0 m N (by omega)) (spreadTree m) ++
              Circuit.mapWires (sliceEmb m k N (by omega)) (spreadTree k))) ≤
            1 + max (circuitDepth (spreadTree m)) (circuitDepth (spreadTree k)) := by
          calc circuitDepth _
              ≤ 1 + circuitDepth (Circuit.mapWires (sliceEmb 0 m N (by omega)) (spreadTree m) ++
                  Circuit.mapWires (sliceEmb m k N (by omega)) (spreadTree k)) := by
                rw [← hd_cnot]; exact circuitDepth_append_le _ _
            _ = 1 + max (circuitDepth (spreadTree m)) (circuitDepth (spreadTree k)) := by
                rw [circuitDepth_append_of_disjoint hdisj, circuitDepth_mapWires,
                  circuitDepth_mapWires]
        have hclog_m : Nat.clog 2 m + 1 ≤ Nat.clog 2 (n + 2) := by
          conv_rhs => rw [Nat.clog_of_one_lt (by omega) (by omega)]
          exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
        have hclog_k : Nat.clog 2 k + 1 ≤ Nat.clog 2 (n + 2) := by
          conv_rhs => rw [Nat.clog_of_one_lt (by omega) (by omega)]
          exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
        omega

/-- Classical action of `spreadTree n` (`n ≥ 1`): flipping wire `0` flips all `n` outputs. -/
theorem computesClassical_spreadTree (n : ℕ) (hn : 0 < n) :
    ∃ ψ : (Fin n → Bool) → Fin n → Bool,
      ComputesClassical (spreadTree n) ψ ∧
      ∀ x, ψ (Function.update x ⟨0, hn⟩ (!x ⟨0, hn⟩)) = fun i => !ψ x i := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      refine ⟨id, by unfold spreadTree; exact computesClassical_nil, fun x => ?_⟩
      funext i; fin_cases i; simp
    | n + 2 =>
      let N := n + 2
      let m := N / 2
      let k := N - m
      have hm_lt : m < N := Nat.div_lt_self (by omega) (by omega)
      have hk_lt : k < N := by omega
      have hm_pos : 0 < m := by omega
      have hk_pos : 0 < k := by omega
      obtain ⟨ψL, hCL, hflipL⟩ := ih m hm_lt hm_pos
      obtain ⟨ψR, hCR, hflipR⟩ := ih k hk_lt hk_pos
      let eL : Fin m ↪ Fin N := sliceEmb 0 m N (by omega)
      let eR : Fin k ↪ Fin N := sliceEmb m k N (by omega)
      have hCnot := computesClassical_cnotGate (N := N) ⟨0, by omega⟩ ⟨m, hm_lt⟩ (by
        intro h; have := congrArg Fin.val h; dsimp at this; omega)
      have hL := computesClassical_mapWires eL hCL
      have hR := computesClassical_mapWires eR hCR
      have hAll := computesClassical_append hCnot (computesClassical_append hL hR)
      have hN : spreadTree N =
          [cnotGate ⟨0, by omega⟩ ⟨m, hm_lt⟩ (by
            intro h; have := congrArg Fin.val h; dsimp at this; omega)] ++
          (Circuit.mapWires eL (spreadTree m) ++ Circuit.mapWires eR (spreadTree k)) := by
        conv_lhs => unfold spreadTree
      refine ⟨_, by rwa [hN], fun x => ?_⟩
      let x0 := Function.update x ⟨0, by omega⟩ (!x ⟨0, by omega⟩)
      let step : (Fin N → Bool) → Fin N → Bool :=
        fun z => Function.update z ⟨m, hm_lt⟩ (xor (z ⟨m, hm_lt⟩) (z ⟨0, by omega⟩))
      have hstepL : step x0 ∘ eL =
          Function.update (step x ∘ eL) ⟨0, hm_pos⟩ (!((step x ∘ eL) ⟨0, hm_pos⟩)) := by
        funext i
        simp only [Function.comp_apply, step, x0]
        have hne_m : eL i ≠ ⟨m, hm_lt⟩ := by
          intro h; have := congrArg Fin.val h; simp [eL] at this; omega
        rw [Function.update_of_ne hne_m]
        by_cases hi : i = ⟨0, hm_pos⟩
        · subst hi
          have he0 : eL ⟨0, hm_pos⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [eL])
          have hne_m0 : eL ⟨0, hm_pos⟩ ≠ ⟨m, hm_lt⟩ := by
            rw [he0]; intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [Function.update_self, Function.update_of_ne hne_m0, he0, Function.update_self]
        · have hne0 : eL i ≠ ⟨0, by omega⟩ := by
            intro h; apply hi; ext; have := congrArg Fin.val h; simp [eL] at this; omega
          rw [Function.update_of_ne hi, Function.update_of_ne hne0, Function.comp_apply,
            Function.update_of_ne hne_m]
      have hstepR : step x0 ∘ eR =
          Function.update (step x ∘ eR) ⟨0, hk_pos⟩ (!((step x ∘ eR) ⟨0, hk_pos⟩)) := by
        funext i
        simp only [Function.comp_apply, step, x0]
        have hne0_m : (⟨m, hm_lt⟩ : Fin N) ≠ ⟨0, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        by_cases hi : i = ⟨0, hk_pos⟩
        · subst hi
          have hem : eR ⟨0, hk_pos⟩ = ⟨m, hm_lt⟩ := Fin.ext (by simp [eR])
          simp only [hem, Function.update_self, Function.update_of_ne hne0_m]
          cases x ⟨m, hm_lt⟩ <;> cases x ⟨0, by omega⟩ <;> rfl
        · have hne_m : eR i ≠ ⟨m, hm_lt⟩ := by
            intro h; apply hi; ext; have := congrArg Fin.val h; simp [eR] at this; omega
          have hne0 : eR i ≠ ⟨0, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp [eR] at this; omega
          rw [Function.update_of_ne hi, Function.update_of_ne hne_m, Function.update_of_ne hne0,
            Function.comp_apply, Function.update_of_ne hne_m]
      have hdisjLR : ∀ (i : Fin m) (j : Fin k), eL i ≠ eR j := fun i j h => by
        have := congrArg Fin.val h; simp [eL, eR] at this; omega
      have hcomp_glue : ∀ (z : Fin N → Bool),
          glue eL (ψL (z ∘ eL)) z ∘ eR = z ∘ eR := fun z => by
        funext j
        exact glue_of_not eL _ z fun i => hdisjLR i j
      funext q
      simp only [Function.comp_apply, hcomp_glue]
      by_cases hq : q.val < m
      · have hqeL : q = eL ⟨q.val, hq⟩ := Fin.ext (by simp [eL])
        have hnotR : ∀ j : Fin k, eR j ≠ q := fun j h =>
          (hdisjLR ⟨q.val, hq⟩ j) (hqeL.symm.trans h.symm)
        rw [glue_of_not eR _ _ hnotR, glue_of_not eR _ _ hnotR, hqeL, glue_apply_emb,
          glue_apply_emb, hstepL, hflipL]
      · have hqeR : q = eR ⟨q.val - m, by omega⟩ := Fin.ext (by simp [eR]; omega)
        rw [hqeR, glue_apply_emb, glue_apply_emb, hstepR, hflipR]

/-- Concrete fan-in circuit on `n + 1` qubits: `|x_0, ..., x_{n-1}, t⟩ ↦ |x, t ⊕ ⨁ x_i⟩`. -/
noncomputable def faninCircuit (n : ℕ) : Circuit (n + 1) :=
  match n with
  | 0 => []
  | m + 1 =>
    let eIn : Fin (m + 1) ↪ Fin (m + 1 + 1) := sliceEmb 0 (m + 1) (m + 1 + 1) (by omega)
    let P := Circuit.mapWires eIn (parityTree (m + 1))
    P ++ [cnotGate ⟨0, by omega⟩ ⟨m + 1, by omega⟩ (by
      intro h; have := congrArg Fin.val h; dsimp at this; omega)] ++ P.reverse

/-- `faninCircuit n` uses only gates from `nctGateSet`. -/
theorem isOver_faninCircuit (n : ℕ) : Circuit.IsOver nctGateSet (faninCircuit n) := by
  cases n with
  | zero => exact isOver_nil _
  | succ m =>
    unfold faninCircuit
    exact isOver_append
      (isOver_append (isOver_mapWires _ (isOver_parityTree (m + 1))) (isOver_cnotGate _ _ _))
      (isOver_reverse (isOver_mapWires _ (isOver_parityTree (m + 1))))

/-- Size and depth of `faninCircuit n` (`O(n)` size, `O(log n)` depth, `0` ancilla). -/
theorem faninCircuit_resources (n : ℕ) :
    (faninCircuit n).length ≤ 2 * n ∧ circuitDepth (faninCircuit n) ≤ 2 * Nat.clog 2 n + 1 := by
  cases n with
  | zero => simp [faninCircuit]
  | succ m =>
    unfold faninCircuit
    dsimp only
    have hP := parityTree_resources (m + 1)
    have hOverP : Circuit.IsOver nctGateSet
        (Circuit.mapWires (sliceEmb 0 (m + 1) (m + 1 + 1) (by omega)) (parityTree (m + 1))) :=
      isOver_mapWires _ (isOver_parityTree (m + 1))
    constructor
    · simp only [List.length_append, List.length_singleton, List.length_reverse,
        Circuit.mapWires, List.length_map]
      omega
    · have hd1 := circuitDepth_append_le
        (Circuit.mapWires (sliceEmb 0 (m + 1) (m + 1 + 1) (by omega)) (parityTree (m + 1)) ++
          [cnotGate ⟨0, by omega⟩ ⟨m + 1, by omega⟩ (by
            intro h; have := congrArg Fin.val h; dsimp at this; omega)])
        (Circuit.mapWires (sliceEmb 0 (m + 1) (m + 1 + 1) (by omega)) (parityTree (m + 1))).reverse
      have hd2 := circuitDepth_append_le
        (Circuit.mapWires (sliceEmb 0 (m + 1) (m + 1 + 1) (by omega)) (parityTree (m + 1)))
        [cnotGate ⟨0, by omega⟩ ⟨m + 1, by omega⟩ (by
          intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      have hd_cnot : circuitDepth [cnotGate (N := m + 1 + 1) ⟨0, by omega⟩ ⟨m + 1, by omega⟩ (by
          intro h; have := congrArg Fin.val h; dsimp at this; omega)] = 1 :=
        circuitDepth_singleton _ (by simp)
      have hd_rev := circuitDepth_reverse _ (arity_pos_of_isOver_nct hOverP)
      rw [hd_rev, circuitDepth_mapWires] at hd1
      rw [hd_cnot, circuitDepth_mapWires] at hd2
      omega

/-- **Fact 1 (Fan-in, `fact:fan`, `main.tex:176-178`)**:
`faninCircuit n` computes `|x_0, ..., x_{n-1}, t⟩ ↦ |x_0, ..., x_{n-1}, t ⊕ ⨁ x_i⟩` with `0`
ancilla. -/
theorem computesClassical_faninCircuit (n : ℕ) :
    ComputesClassical (faninCircuit n)
      (fun z => Function.update z ⟨n, by omega⟩
        (xor (z ⟨n, by omega⟩) (finXor (fun i : Fin n => z ⟨i.val, by omega⟩)))) := by
  cases n with
  | zero =>
    rw [computesClassical_iff]
    intro z
    simp [faninCircuit, finXor]
  | succ m =>
    let eIn : Fin (m + 1) ↪ Fin (m + 1 + 1) := sliceEmb 0 (m + 1) (m + 1 + 1) (by omega)
    obtain ⟨φ, hCφ, h0φ⟩ := computesClassical_parityTree (m + 1) (by omega)
    have hOverP := isOver_mapWires eIn (isOver_parityTree (m + 1))
    have hP := computesClassical_mapWires eIn hCφ
    obtain ⟨ψ, hleft, hright, hPrev⟩ := exists_computesClassical_reverse hOverP hP
    have hCnot := computesClassical_cnotGate (N := m + 1 + 1) ⟨0, by omega⟩ ⟨m + 1, by omega⟩ (by
      intro h; have := congrArg Fin.val h; dsimp at this; omega)
    have hAll := computesClassical_append (computesClassical_append hP hCnot) hPrev
    rw [computesClassical_iff]
    intro z
    have hstep := hAll.eval z
    change Circuit.eval (faninCircuit (m + 1)) (ket z) = _ at hstep
    rw [hstep]
    congr 1
    set y := glue eIn (φ (z ∘ eIn)) z
    have hy0 : y ⟨0, by omega⟩ = finXor (fun i : Fin (m + 1) => z ⟨i.val, by omega⟩) := by
      have he0 : eIn ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [eIn])
      dsimp only [y]
      rw [← he0, glue_apply_emb, h0φ]
      congr 1; funext i; exact congrArg z (Fin.ext (by simp [eIn]))
    have hym : y ⟨m + 1, by omega⟩ = z ⟨m + 1, by omega⟩ :=
      glue_of_not eIn _ z fun i hi => by
        have := congrArg Fin.val hi; simp [eIn] at this; omega
    let target := Function.update z ⟨m + 1, by omega⟩
      (xor (z ⟨m + 1, by omega⟩) (finXor (fun i : Fin (m + 1) => z ⟨i.val, by omega⟩)))
    have hglue_target : glue eIn (φ (target ∘ eIn)) target =
        Function.update y ⟨m + 1, by omega⟩ (xor (y ⟨m + 1, by omega⟩) (y ⟨0, by omega⟩)) := by
      have hcomp : target ∘ eIn = z ∘ eIn := by
        funext i
        have hne : eIn i ≠ ⟨m + 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; simp [eIn] at this; omega
        exact Function.update_of_ne hne _ _
      funext q
      by_cases hq : q = ⟨m + 1, by omega⟩
      · subst hq
        rw [glue_of_not eIn _ _ (fun i hi => by
          have := congrArg Fin.val hi; simp [eIn] at this; omega), Function.update_self,
          hy0, hym]
        simp [target]
      · have hqlt : q.val < m + 1 := by
          have := q.isLt
          have hne : q.val ≠ m + 1 := fun h => hq (Fin.ext h)
          omega
        have hqe : q = eIn ⟨q.val, hqlt⟩ := Fin.ext (by simp [eIn])
        rw [Function.update_of_ne hq, hqe, glue_apply_emb, hcomp]
        exact (glue_apply_emb eIn _ z _).symm
    have heq := hleft target
    rw [hglue_target] at heq
    exact heq

/-- Concrete fan-out circuit on `1 + n` qubits:
`|c, x_0, ..., x_{n-1}⟩ ↦ |c, x_0 ⊕ c, ..., x_{n-1} ⊕ c⟩`. -/
noncomputable def fanoutCircuit (n : ℕ) : Circuit (1 + n) :=
  match n with
  | 0 => []
  | m + 1 =>
    let eOut : Fin (m + 1) ↪ Fin (1 + (m + 1)) := sliceEmb 1 (m + 1) (1 + (m + 1)) (by omega)
    let S := Circuit.mapWires eOut (spreadTree (m + 1))
    S.reverse ++ [cnotGate ⟨0, by omega⟩ ⟨1, by omega⟩ (by
      intro h; have := congrArg Fin.val h; dsimp at this; omega)] ++ S

/-- `fanoutCircuit n` uses only gates from `nctGateSet`. -/
theorem isOver_fanoutCircuit (n : ℕ) : Circuit.IsOver nctGateSet (fanoutCircuit n) := by
  cases n with
  | zero => exact isOver_nil _
  | succ m =>
    unfold fanoutCircuit
    exact isOver_append
      (isOver_append (isOver_reverse (isOver_mapWires _ (isOver_spreadTree (m + 1))))
        (isOver_cnotGate _ _ _))
      (isOver_mapWires _ (isOver_spreadTree (m + 1)))

/-- Size and depth of `fanoutCircuit n` (`O(n)` size, `O(log n)` depth, `0` ancilla). -/
theorem fanoutCircuit_resources (n : ℕ) :
    (fanoutCircuit n).length ≤ 2 * n ∧ circuitDepth (fanoutCircuit n) ≤ 2 * Nat.clog 2 n + 1 := by
  cases n with
  | zero => simp [fanoutCircuit]
  | succ m =>
    unfold fanoutCircuit
    dsimp only
    have hS := spreadTree_resources (m + 1)
    have hOverS : Circuit.IsOver nctGateSet
        (Circuit.mapWires (sliceEmb 1 (m + 1) (1 + (m + 1)) (by omega)) (spreadTree (m + 1))) :=
      isOver_mapWires _ (isOver_spreadTree (m + 1))
    constructor
    · simp only [List.length_append, List.length_singleton, List.length_reverse,
        Circuit.mapWires, List.length_map]
      omega
    · have hd1 := circuitDepth_append_le
        ((Circuit.mapWires (sliceEmb 1 (m + 1) (1 + (m + 1)) (by omega))
            (spreadTree (m + 1))).reverse ++
          [cnotGate ⟨0, by omega⟩ ⟨1, by omega⟩ (by
            intro h; have := congrArg Fin.val h; dsimp at this; omega)])
        (Circuit.mapWires (sliceEmb 1 (m + 1) (1 + (m + 1)) (by omega)) (spreadTree (m + 1)))
      have hd2 := circuitDepth_append_le
        (Circuit.mapWires (sliceEmb 1 (m + 1) (1 + (m + 1)) (by omega))
          (spreadTree (m + 1))).reverse
        [cnotGate ⟨0, by omega⟩ ⟨1, by omega⟩ (by
          intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      have hd_cnot : circuitDepth [cnotGate (N := 1 + (m + 1)) ⟨0, by omega⟩ ⟨1, by omega⟩ (by
          intro h; have := congrArg Fin.val h; dsimp at this; omega)] = 1 :=
        circuitDepth_singleton _ (by simp)
      have hd_rev := circuitDepth_reverse _ (arity_pos_of_isOver_nct hOverS)
      rw [hd_rev, hd_cnot, circuitDepth_mapWires] at hd2
      rw [circuitDepth_mapWires] at hd1
      omega

/-- **Fact 1 (Fan-out, `fact:fan`, `main.tex:173-175`)**:
`fanoutCircuit n` computes `|c, x_0, ..., x_{n-1}⟩ ↦ |c, x_0 ⊕ c, ..., x_{n-1} ⊕ c⟩` with `0`
ancilla. -/
theorem computesClassical_fanoutCircuit (n : ℕ) :
    ComputesClassical (fanoutCircuit n)
      (fun z q => if q.val = 0 then z q else xor (z q) (z ⟨0, by omega⟩)) := by
  cases n with
  | zero =>
    rw [computesClassical_iff]
    intro z
    simp [fanoutCircuit]
  | succ m =>
    let eOut : Fin (m + 1) ↪ Fin (1 + (m + 1)) := sliceEmb 1 (m + 1) (1 + (m + 1)) (by omega)
    obtain ⟨ψ, hCψ, hflipψ⟩ := computesClassical_spreadTree (m + 1) (by omega)
    have hOverS := isOver_mapWires eOut (isOver_spreadTree (m + 1))
    have hS := computesClassical_mapWires eOut hCψ
    obtain ⟨ψinv, hleft, hright, hSrev⟩ := exists_computesClassical_reverse hOverS hS
    have hCnot := computesClassical_cnotGate (N := 1 + (m + 1)) ⟨0, by omega⟩ ⟨1, by omega⟩ (by
      intro h; have := congrArg Fin.val h; dsimp at this; omega)
    have hAll := computesClassical_append (computesClassical_append hSrev hCnot) hS
    rw [computesClassical_iff]
    intro z
    have hstep := hAll.eval z
    change Circuit.eval (fanoutCircuit (m + 1)) (ket z) = _ at hstep
    rw [hstep]
    congr 1
    set y := ψinv z
    have hy_eq : glue eOut (ψ (y ∘ eOut)) y = z := hright z
    have h0notOut : ∀ i : Fin (m + 1), eOut i ≠ ⟨0, by omega⟩ := fun i hi => by
      have := congrArg Fin.val hi; simp [eOut] at this
    have hy0 : y ⟨0, by omega⟩ = z ⟨0, by omega⟩ := by
      have := congrFun hy_eq ⟨0, by omega⟩
      rwa [glue_of_not eOut _ _ h0notOut] at this
    have he1 : eOut ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by simp [eOut])
    have hy_out : ∀ i : Fin (m + 1), ψ (y ∘ eOut) i = z (eOut i) := fun i => by
      have := congrFun hy_eq (eOut i)
      rwa [glue_apply_emb] at this
    funext q
    simp only [Function.comp_apply]
    by_cases hq0 : q.val = 0
    · have hq : q = ⟨0, by omega⟩ := Fin.ext hq0
      rw [hq]
      simp only [↓reduceIte]
      rw [glue_of_not eOut _ _ h0notOut,
        Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      exact hy0
    · simp only [hq0, ↓reduceIte]
      have hqe : q = eOut ⟨q.val - 1, by omega⟩ := Fin.ext (by simp [eOut]; omega)
      rw [hqe, glue_apply_emb]
      cases hzc : z ⟨0, by omega⟩
      · have hcnot_id : Function.update y ⟨1, by omega⟩
            (xor (y ⟨1, by omega⟩) (y ⟨0, by omega⟩)) = y := by
          rw [hy0, hzc, Bool.xor_false, Function.update_eq_self]
        rw [hcnot_id, hy_out, Bool.xor_false]
      · have hcomp : Function.update y ⟨1, by omega⟩
            (xor (y ⟨1, by omega⟩) (y ⟨0, by omega⟩)) ∘ eOut =
            Function.update (y ∘ eOut) ⟨0, by omega⟩ (!((y ∘ eOut) ⟨0, by omega⟩)) := by
          funext i
          simp only [Function.comp_apply, hy0, hzc, Bool.xor_true]
          by_cases hi : i = ⟨0, by omega⟩
          · subst hi
            rw [he1, Function.update_self, Function.update_self]
          · have hne : eOut i ≠ ⟨1, by omega⟩ := fun h => hi (eOut.injective (h.trans he1.symm))
            rw [Function.update_of_ne hne, Function.update_of_ne hi]
            rfl
        rw [hcomp, hflipψ]
        dsimp only
        rw [hy_out, Bool.xor_true]

/-! ### Fact 2 (`fact:Toffoli_fanin`, `main.tex:180-184`): Toffoli fan-in -/

/-- Helper: given `m` pairs `(x_i, y_i)`, `m` dirty ancillas `z_i`, and target `t` (total
`3m + 1` qubits), computes `t ↦ t ⊕ ⨁_{i=0}^{m-1} (x_i ∧ y_i)` with `0` clean ancilla. -/
noncomputable def toffoliFaninHalf (m : ℕ) : Circuit (3 * m + 1) :=
  let tofs : Circuit (3 * m + 1) :=
    (List.finRange m).map fun i =>
      toffoliGate ⟨i.val, by omega⟩ ⟨m + i.val, by omega⟩ ⟨2 * m + i.val, by omega⟩
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  let eFan : Fin (m + 1) ↪ Fin (3 * m + 1) := sliceEmb (2 * m) (m + 1) (3 * m + 1) (by omega)
  let fan := Circuit.mapWires eFan (faninCircuit m)
  tofs ++ fan ++ tofs ++ fan

/-- `toffoliFaninHalf m` uses only gates from `nctGateSet`. -/
theorem isOver_toffoliFaninHalf (m : ℕ) : Circuit.IsOver nctGateSet (toffoliFaninHalf m) := by
  unfold toffoliFaninHalf
  have htofs : Circuit.IsOver nctGateSet ((List.finRange m).map fun i =>
      toffoliGate (N := 3 * m + 1) ⟨i.val, by omega⟩ ⟨m + i.val, by omega⟩
        ⟨2 * m + i.val, by omega⟩
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)) := by
    intro g hg
    rcases List.mem_map.mp hg with ⟨_, _, rfl⟩
    exact toffoliGate_mem_nctGateSet _ _ _ _ _ _
  have hfan := isOver_mapWires (sliceEmb (2 * m) (m + 1) (3 * m + 1) (by omega))
    (isOver_faninCircuit m)
  exact isOver_append (isOver_append (isOver_append htofs hfan) htofs) hfan

/-- Size and depth of `toffoliFaninHalf m`. -/
theorem toffoliFaninHalf_resources (m : ℕ) :
    (toffoliFaninHalf m).length ≤ 6 * m ∧
    circuitDepth (toffoliFaninHalf m) ≤ 4 * Nat.clog 2 m + 4 := by
  unfold toffoliFaninHalf
  have hfan := faninCircuit_resources m
  set tofs : Circuit (3 * m + 1) :=
    (List.finRange m).map fun i =>
      toffoliGate ⟨i.val, by omega⟩ ⟨m + i.val, by omega⟩ ⟨2 * m + i.val, by omega⟩
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  have htofs_len : tofs.length = m := by simp [tofs]
  have htofs_depth : circuitDepth tofs ≤ 1 := by
    have hflat : tofs = (List.finRange m).flatMap fun i =>
        [toffoliGate (N := 3 * m + 1) ⟨i.val, by omega⟩ ⟨m + i.val, by omega⟩
          ⟨2 * m + i.val, by omega⟩
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)] := by
      dsimp only [tofs]
      induction List.finRange m with
      | nil => rfl
      | cons a l ih => simp [ih]
    rw [hflat]
    refine circuitDepth_flatMap_le_of_pairwise_disjoint (List.finRange m) _ ?_ ?_
    · intro i _; exact le_of_eq (circuitDepth_singleton _ (by simp))
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange m)
      intro a b _ _ hab
      rw [circuitsDisjoint_iff, Finset.disjoint_left]
      intro q hqa hqb
      rw [mem_circuitWires] at hqa hqb
      rcases hqa with ⟨g₁, hg₁, hqa⟩
      rcases hqb with ⟨g₂, hg₂, hqb⟩
      rw [List.mem_singleton] at hg₁ hg₂
      subst hg₁; subst hg₂
      rw [wireSet_toffoliGate] at hqa hqb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqa hqb
      rcases hqa with rfl | rfl | rfl <;> rcases hqb with h | h | h <;>
        (have hv := congrArg Fin.val h; dsimp at hv; exact hab (Fin.ext (by omega)))
  constructor
  · simp only [List.length_append, Circuit.mapWires, List.length_map, htofs_len]
    omega
  · set fan := Circuit.mapWires (sliceEmb (2 * m) (m + 1) (3 * m + 1) (by omega)) (faninCircuit m)
    have hfan_d : circuitDepth fan ≤ 2 * Nat.clog 2 m + 1 := by
      rw [circuitDepth_mapWires]; exact hfan.2
    calc circuitDepth (tofs ++ fan ++ tofs ++ fan)
        ≤ circuitDepth (tofs ++ fan ++ tofs) + circuitDepth fan := circuitDepth_append_le _ _
      _ ≤ (circuitDepth (tofs ++ fan) + circuitDepth tofs) + circuitDepth fan :=
          Nat.add_le_add_right (circuitDepth_append_le _ _) _
      _ ≤ ((circuitDepth tofs + circuitDepth fan) + circuitDepth tofs) + circuitDepth fan :=
          Nat.add_le_add_right (Nat.add_le_add_right (circuitDepth_append_le _ _) _) _
      _ ≤ 4 * Nat.clog 2 m + 4 := by omega

/-- Classical action of `toffoliFaninHalf m`. -/
theorem computesClassical_toffoliFaninHalf (m : ℕ) :
    ComputesClassical (toffoliFaninHalf m)
      (fun w => Function.update w ⟨3 * m, by omega⟩
        (xor (w ⟨3 * m, by omega⟩)
          (finXor (fun i : Fin m => w ⟨i.val, by omega⟩ && w ⟨m + i.val, by omega⟩)))) := by
  let tofs : Circuit (3 * m + 1) :=
    (List.finRange m).map fun i =>
      toffoliGate ⟨i.val, by omega⟩ ⟨m + i.val, by omega⟩ ⟨2 * m + i.val, by omega⟩
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  let φTofs : (Fin (3 * m + 1) → Bool) → Fin (3 * m + 1) → Bool := fun w q =>
    if h : 2 * m ≤ q.val ∧ q.val < 3 * m then
      xor (w q) (w ⟨q.val - 2 * m, by omega⟩ && w ⟨q.val - m, by omega⟩)
    else w q
  have htofs_act : ComputesClassical tofs φTofs := by
    suffices h : ∀ (l : List (Fin m)), l.Nodup →
        ComputesClassical (l.map fun i =>
          toffoliGate (N := 3 * m + 1) ⟨i.val, by omega⟩ ⟨m + i.val, by omega⟩
            ⟨2 * m + i.val, by omega⟩
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega))
          (fun w q =>
            if h : 2 * m ≤ q.val ∧ q.val < 3 * m then
              if (⟨q.val - 2 * m, by omega⟩ : Fin m) ∈ l then
                xor (w q) (w ⟨q.val - 2 * m, by omega⟩ && w ⟨q.val - m, by omega⟩)
              else w q
            else w q) by
      rw [computesClassical_iff]
      intro w
      rw [(h (List.finRange m) (List.nodup_finRange m)).eval w]
      congr 1; funext q
      by_cases hq : 2 * m ≤ q.val ∧ q.val < 3 * m
      · simp [φTofs, hq, List.mem_finRange]
      · simp [φTofs, hq]
    intro l hl
    induction l with
    | nil =>
      rw [computesClassical_iff]
      intro w
      have hnil : (fun q : Fin (3 * m + 1) =>
          if h : 2 * m ≤ q.val ∧ q.val < 3 * m then
            if (⟨q.val - 2 * m, by omega⟩ : Fin m) ∈ ([] : List (Fin m)) then
              xor (w q) (w ⟨q.val - 2 * m, by omega⟩ && w ⟨q.val - m, by omega⟩)
            else w q
          else w q) = w := by funext q; split_ifs <;> simp_all
      rw [hnil]; simp
    | cons a l ih =>
      obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
      have h1 := computesClassical_toffoliGate (N := 3 * m + 1)
        ⟨a.val, by omega⟩ ⟨m + a.val, by omega⟩ ⟨2 * m + a.val, by omega⟩
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      have h2 := ih hl'
      rw [computesClassical_iff]
      intro w
      have hcomp := (computesClassical_append h1 h2).eval w
      change Circuit.eval _ (ket w) = _ at hcomp
      rw [List.map_cons, ← List.singleton_append, hcomp]
      congr 1; funext q
      simp only [Function.comp_apply]
      by_cases hqa : q = ⟨2 * m + a.val, by omega⟩
      · subst hqa
        have hnot : ¬ (⟨2 * m + a.val - 2 * m, by omega⟩ : Fin m) ∈ l := by
          have : (⟨2 * m + a.val - 2 * m, by omega⟩ : Fin m) = a := Fin.ext (by dsimp; omega)
          rwa [this]
        have hlt : 2 * m ≤ 2 * m + a.val ∧ 2 * m + a.val < 3 * m := by omega
        have hmem : (⟨2 * m + a.val - 2 * m, by omega⟩ : Fin m) ∈ a :: l := by
          have : (⟨2 * m + a.val - 2 * m, by omega⟩ : Fin m) = a := Fin.ext (by dsimp; omega)
          rw [this]; exact List.mem_cons_self ..
        simp only [hlt, and_self, ↓reduceDIte, hnot, ↓reduceIte, Function.update_self, hmem]
        have h1 : (⟨2 * m + a.val - 2 * m, by omega⟩ : Fin (3 * m + 1)) = ⟨a.val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have h2 : (⟨2 * m + a.val - m, by omega⟩ : Fin (3 * m + 1)) = ⟨m + a.val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h1, h2]
      · have hneq_tgt : q ≠ ⟨2 * m + a.val, by omega⟩ := hqa
        by_cases hqr : 2 * m ≤ q.val ∧ q.val < 3 * m
        · by_cases hql : (⟨q.val - 2 * m, by omega⟩ : Fin m) ∈ l
          · have hmem : (⟨q.val - 2 * m, by omega⟩ : Fin m) ∈ a :: l :=
              List.mem_cons_of_mem a hql
            have hne1 : (⟨q.val - 2 * m, by omega⟩ : Fin (3 * m + 1)) ≠
                ⟨2 * m + a.val, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            have hne2 : (⟨q.val - m, by omega⟩ : Fin (3 * m + 1)) ≠
                ⟨2 * m + a.val, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            simp only [hqr, hql, hmem, ↓reduceIte,
              Function.update_of_ne hneq_tgt, Function.update_of_ne hne1,
              Function.update_of_ne hne2]
          · have hnot_cons : ¬ (⟨q.val - 2 * m, by omega⟩ : Fin m) ∈ a :: l := by
              intro hmem
              rcases List.mem_cons.mp hmem with heq | hml
              · apply hqa; ext; have hv := congrArg Fin.val heq; dsimp at hv ⊢; omega
              · exact hql hml
            simp only [hqr, hql, hnot_cons, ↓reduceIte, Function.update_of_ne hneq_tgt]
        · simp only [hqr, ↓reduceDIte, Function.update_of_ne hneq_tgt]
  let eFan : Fin (m + 1) ↪ Fin (3 * m + 1) := sliceEmb (2 * m) (m + 1) (3 * m + 1) (by omega)
  have hfan_act := computesClassical_mapWires eFan (computesClassical_faninCircuit m)
  have hAll := computesClassical_append
    (computesClassical_append (computesClassical_append htofs_act hfan_act) htofs_act) hfan_act
  rw [computesClassical_iff]
  intro w
  rw [toffoliFaninHalf, hAll.eval w]
  congr 1
  have hfan_simp : ∀ (u : Fin (3 * m + 1) → Bool),
      glue eFan (Function.update (u ∘ eFan) ⟨m, by omega⟩
        (xor ((u ∘ eFan) ⟨m, by omega⟩)
          (finXor (fun i : Fin m => (u ∘ eFan) ⟨i.val, by omega⟩)))) u =
      Function.update u ⟨3 * m, by omega⟩
        (xor (u ⟨3 * m, by omega⟩) (finXor (fun i : Fin m => u ⟨2 * m + i.val, by omega⟩))) := by
    intro u
    funext q
    by_cases hq : q = ⟨3 * m, by omega⟩
    · subst hq
      have hem : eFan ⟨m, by omega⟩ = ⟨3 * m, by omega⟩ := Fin.ext (by simp [eFan]; omega)
      rw [← hem, glue_apply_emb, Function.update_self, Function.update_self]
      simp only [Function.comp_apply, hem]
      rfl
    · rw [Function.update_of_ne hq]
      by_cases hqr : 2 * m ≤ q.val ∧ q.val < 3 * m
      · have hqe : q = eFan ⟨q.val - 2 * m, by omega⟩ := Fin.ext (by simp [eFan]; omega)
        have hne : (⟨q.val - 2 * m, by omega⟩ : Fin (m + 1)) ≠ ⟨m, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [hqe, glue_apply_emb, Function.update_of_ne hne]
        rfl
      · exact glue_of_not eFan _ u fun i hi => by
          have hv := congrArg Fin.val hi
          simp only [eFan, sliceEmb_apply_val] at hv
          have : q.val ≠ 3 * m := fun h => hq (Fin.ext h)
          omega
  change glue eFan (Function.update (φTofs (glue eFan (Function.update (φTofs w ∘ eFan)
      ⟨m, by omega⟩ (xor ((φTofs w ∘ eFan) ⟨m, by omega⟩)
        (finXor (fun i : Fin m => (φTofs w ∘ eFan) ⟨i.val, by omega⟩)))) (φTofs w)) ∘ eFan)
      ⟨m, by omega⟩ (xor ((φTofs (glue eFan (Function.update (φTofs w ∘ eFan)
        ⟨m, by omega⟩ (xor ((φTofs w ∘ eFan) ⟨m, by omega⟩)
          (finXor (fun i : Fin m => (φTofs w ∘ eFan) ⟨i.val, by omega⟩)))) (φTofs w)) ∘ eFan)
        ⟨m, by omega⟩)
        (finXor (fun i : Fin m => (φTofs (glue eFan (Function.update (φTofs w ∘ eFan)
          ⟨m, by omega⟩ (xor ((φTofs w ∘ eFan) ⟨m, by omega⟩)
            (finXor (fun i : Fin m => (φTofs w ∘ eFan) ⟨i.val, by omega⟩)))) (φTofs w)) ∘ eFan)
          ⟨i.val, by omega⟩))))
      (φTofs (glue eFan (Function.update (φTofs w ∘ eFan) ⟨m, by omega⟩
        (xor ((φTofs w ∘ eFan) ⟨m, by omega⟩)
          (finXor (fun i : Fin m => (φTofs w ∘ eFan) ⟨i.val, by omega⟩)))) (φTofs w))) = _
  rw [hfan_simp, hfan_simp]
  set w1 := φTofs w
  set w2 := Function.update w1 ⟨3 * m, by omega⟩
    (xor (w1 ⟨3 * m, by omega⟩) (finXor (fun i : Fin m => w1 ⟨2 * m + i.val, by omega⟩)))
  set w3 := φTofs w2
  have hw3_eq : w3 = Function.update w ⟨3 * m, by omega⟩ (w2 ⟨3 * m, by omega⟩) := by
    funext q
    by_cases hq : q = ⟨3 * m, by omega⟩
    · subst hq
      simp [w3, φTofs]
    · rw [Function.update_of_ne hq]
      by_cases hqr : 2 * m ≤ q.val ∧ q.val < 3 * m
      · have hne1 : (⟨q.val - 2 * m, by omega⟩ : Fin (3 * m + 1)) ≠ ⟨3 * m, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hne2 : (⟨q.val - m, by omega⟩ : Fin (3 * m + 1)) ≠ ⟨3 * m, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hnot1 : ¬ (2 * m ≤ q.val - 2 * m ∧ q.val - 2 * m < 3 * m) := by omega
        have hnot2 : ¬ (2 * m ≤ q.val - m ∧ q.val - m < 3 * m) := by omega
        simp only [w3, w2, w1, φTofs, hqr, ↓reduceDIte, Function.update_of_ne hq,
          Function.update_of_ne hne1, Function.update_of_ne hne2, hnot1, hnot2, and_self]
        cases w q <;> cases w ⟨q.val - 2 * m, by omega⟩ <;> cases w ⟨q.val - m, by omega⟩ <;> rfl
      · simp only [w3, w2, w1, φTofs, hqr, ↓reduceDIte, Function.update_of_ne hq]
  rw [hw3_eq]
  funext q
  by_cases hq : q = ⟨3 * m, by omega⟩
  · subst hq
    simp only [Function.update_self]
    have hw1_3 : w1 ⟨3 * m, by omega⟩ = w ⟨3 * m, by omega⟩ := by simp [w1, φTofs]
    have hw2_3 : w2 ⟨3 * m, by omega⟩ = xor (w ⟨3 * m, by omega⟩)
        (finXor (fun i : Fin m => xor (w ⟨2 * m + i.val, by omega⟩)
          (w ⟨i.val, by omega⟩ && w ⟨m + i.val, by omega⟩))) := by
      simp only [w2, Function.update_self, hw1_3]
      congr 1; congr 1; funext i
      have hi : 2 * m ≤ 2 * m + i.val ∧ 2 * m + i.val < 3 * m := by omega
      simp only [w1, φTofs, hi, and_self, ↓reduceDIte]
      have h1 : (⟨2 * m + i.val - 2 * m, by omega⟩ : Fin (3 * m + 1)) = ⟨i.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h2 : (⟨2 * m + i.val - m, by omega⟩ : Fin (3 * m + 1)) = ⟨m + i.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1, h2]
    have hfin_upd : (fun i : Fin m =>
        Function.update w ⟨3 * m, by omega⟩ (w2 ⟨3 * m, by omega⟩) ⟨2 * m + i.val, by omega⟩) =
        fun i : Fin m => w ⟨2 * m + i.val, by omega⟩ := by
      funext i
      exact Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega) _ _
    rw [hfin_upd, hw2_3, finXor_xor]
    cases w ⟨3 * m, by omega⟩ <;>
      cases finXor (fun i : Fin m => w ⟨2 * m + i.val, by omega⟩) <;>
      cases finXor (fun i : Fin m => w ⟨i.val, by omega⟩ && w ⟨m + i.val, by omega⟩) <;> rfl
  · simp [Function.update_of_ne hq]

/-- **Fact 2 (Toffoli fan-in, `fact:Toffoli_fanin`, `main.tex:180-184`)**:
Quantum circuit on `2n + 1` qubits (`x_0..x_{n-1}`, `y_0..y_{n-1}`, `t`) computing
`|x⟩|y⟩|t⟩ ↦ |x⟩|y⟩|t ⊕ ⨁ (x_i ∧ y_i)⟩` in `O(n)` size, `O(log n)` depth, and `0` ancilla. -/
noncomputable def toffoliFaninCircuit (n : ℕ) : Circuit (2 * n + 1) :=
  match n with
  | 0 => []
  | 1 => [toffoliGate ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      (by decide) (by decide) (by decide)]
  | n + 2 =>
    let N := n + 2
    let m := N / 2
    -- First half `0..m-1` uses `x_m .. x_{2m-1}` as `m` dirty ancillas;
    -- Second half `m..2m-1` uses `x_0 .. x_{m-1}` as `m` dirty ancillas;
    -- If `N` is odd (`2m < N`), one extra Toffoli handles index `2m`.
    let e1 : Fin (3 * m + 1) ↪ Fin (2 * N + 1) :=
      ⟨fun k =>
        if h1 : k.val < m then ⟨k.val, by omega⟩
        else if h2 : k.val < 2 * m then ⟨N + (k.val - m), by omega⟩
        else if h3 : k.val < 3 * m then ⟨m + (k.val - 2 * m), by omega⟩
        else ⟨2 * N, by omega⟩, by
        intro a b hab
        dsimp only at hab
        split_ifs at hab <;>
          (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega))⟩
    let e2 : Fin (3 * m + 1) ↪ Fin (2 * N + 1) :=
      ⟨fun k =>
        if h1 : k.val < m then ⟨m + k.val, by omega⟩
        else if h2 : k.val < 2 * m then ⟨N + m + (k.val - m), by omega⟩
        else if h3 : k.val < 3 * m then ⟨k.val - 2 * m, by omega⟩
        else ⟨2 * N, by omega⟩, by
        intro a b hab
        dsimp only at hab
        split_ifs at hab <;>
          (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega))⟩
    let c1 := Circuit.mapWires e1 (toffoliFaninHalf m)
    let c2 := Circuit.mapWires e2 (toffoliFaninHalf m)
    if hodd : 2 * m < N then
      c1 ++ c2 ++ [toffoliGate ⟨2 * m, by omega⟩ ⟨N + 2 * m, by omega⟩ ⟨2 * N, by omega⟩
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
    else c1 ++ c2

/-- `toffoliFaninCircuit n` uses only gates from `nctGateSet`. -/
theorem isOver_toffoliFaninCircuit (n : ℕ) :
    Circuit.IsOver nctGateSet (toffoliFaninCircuit n) := by
  match n with
  | 0 => exact isOver_nil _
  | 1 => exact isOver_toffoliGate _ _ _ _ _ _
  | n + 2 =>
    unfold toffoliFaninCircuit
    dsimp only
    split_ifs
    · exact isOver_append
        (isOver_append (isOver_mapWires _ (isOver_toffoliFaninHalf _))
          (isOver_mapWires _ (isOver_toffoliFaninHalf _)))
        (isOver_toffoliGate _ _ _ _ _ _)
    · exact isOver_append (isOver_mapWires _ (isOver_toffoliFaninHalf _))
        (isOver_mapWires _ (isOver_toffoliFaninHalf _))

/-- Size and depth of `toffoliFaninCircuit n`: `≤ 6n + 1` gates and `≤ 8 ⌈log₂ n⌉ + 9` depth. -/
theorem toffoliFaninCircuit_resources (n : ℕ) :
    (toffoliFaninCircuit n).length ≤ 6 * n + 1 ∧
    circuitDepth (toffoliFaninCircuit n) ≤ 8 * Nat.clog 2 n + 9 := by
  match n with
  | 0 => simp [toffoliFaninCircuit]
  | 1 =>
    refine ⟨by simp [toffoliFaninCircuit], ?_⟩
    rw [toffoliFaninCircuit, circuitDepth_singleton _ (by simp)]
    omega
  | n + 2 =>
    unfold toffoliFaninCircuit
    dsimp only
    have hm := toffoliFaninHalf_resources ((n + 2) / 2)
    have hclog : Nat.clog 2 ((n + 2) / 2) ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
    split_ifs with hodd
    · constructor
      · simp only [List.length_append, List.length_singleton, Circuit.mapWires, List.length_map]
        omega
      · refine (circuitDepth_append_le _ _).trans ?_
        have hd2 := circuitDepth_append_le (N := 2 * (n + 2) + 1)
        refine (Nat.add_le_add_right (hd2 _ _) _).trans ?_
        rw [circuitDepth_mapWires, circuitDepth_mapWires, circuitDepth_singleton _ (by simp)]
        omega
    · constructor
      · simp only [List.length_append, Circuit.mapWires, List.length_map]
        omega
      · refine (circuitDepth_append_le _ _).trans ?_
        rw [circuitDepth_mapWires, circuitDepth_mapWires]
        omega

/-- Classical action of `toffoliFaninCircuit n` (`fact:Toffoli_fanin`, `main.tex:180-184`). -/
theorem computesClassical_toffoliFaninCircuit (n : ℕ) :
    ComputesClassical (toffoliFaninCircuit n)
      (fun w => Function.update w ⟨2 * n, by omega⟩
        (xor (w ⟨2 * n, by omega⟩)
          (finXor (fun i : Fin n => w ⟨i.val, by omega⟩ && w ⟨n + i.val, by omega⟩)))) := by
  match n with
  | 0 =>
    rw [computesClassical_iff]
    intro w
    simp [toffoliFaninCircuit, finXor]
  | 1 =>
    rw [computesClassical_iff]
    intro w
    have h := (computesClassical_toffoliGate (N := 3) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      (by decide) (by decide) (by decide)).eval w
    simpa [toffoliFaninCircuit, finXor] using h
  | n + 2 =>
    let N := n + 2
    let m := N / 2
    let e1 : Fin (3 * m + 1) ↪ Fin (2 * N + 1) :=
      ⟨fun k =>
        if h1 : k.val < m then ⟨k.val, by omega⟩
        else if h2 : k.val < 2 * m then ⟨N + (k.val - m), by omega⟩
        else if h3 : k.val < 3 * m then ⟨m + (k.val - 2 * m), by omega⟩
        else ⟨2 * N, by omega⟩, by
        intro a b hab
        dsimp only at hab
        split_ifs at hab <;>
          (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega))⟩
    let e2 : Fin (3 * m + 1) ↪ Fin (2 * N + 1) :=
      ⟨fun k =>
        if h1 : k.val < m then ⟨m + k.val, by omega⟩
        else if h2 : k.val < 2 * m then ⟨N + m + (k.val - m), by omega⟩
        else if h3 : k.val < 3 * m then ⟨k.val - 2 * m, by omega⟩
        else ⟨2 * N, by omega⟩, by
        intro a b hab
        dsimp only at hab
        split_ifs at hab <;>
          (have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega))⟩
    have hglue_update : ∀ (e : Fin (3 * m + 1) ↪ Fin (2 * N + 1))
        (he_last : e ⟨3 * m, by omega⟩ = ⟨2 * N, by omega⟩)
        (w : Fin (2 * N + 1) → Bool) (b : Bool),
        glue e (Function.update (w ∘ e) ⟨3 * m, by omega⟩ b) w =
        Function.update w ⟨2 * N, by omega⟩ b := by
      intro e he_last w b
      funext q
      by_cases hq : q = ⟨2 * N, by omega⟩
      · subst hq; rw [← he_last, glue_apply_emb, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hq]
        by_cases hmem : ∃ i, e i = q
        · rcases hmem with ⟨i, rfl⟩
          have hne : i ≠ ⟨3 * m, by omega⟩ := fun h => hq (by rw [h, he_last])
          rw [glue_apply_emb, Function.update_of_ne hne]; rfl
        · push Not at hmem
          exact glue_of_not e _ w hmem
    have he1_last : e1 ⟨3 * m, by omega⟩ = ⟨2 * N, by omega⟩ := by
      ext; change (if h1 : 3 * m < m then _ else if h2 : 3 * m < 2 * m then _ else
        if h3 : 3 * m < 3 * m then _ else (⟨2 * N, by omega⟩ : Fin (2 * N + 1))).val = 2 * N
      split_ifs <;> first | rfl | omega
    have he2_last : e2 ⟨3 * m, by omega⟩ = ⟨2 * N, by omega⟩ := by
      ext; change (if h1 : 3 * m < m then _ else if h2 : 3 * m < 2 * m then _ else
        if h3 : 3 * m < 3 * m then _ else (⟨2 * N, by omega⟩ : Fin (2 * N + 1))).val = 2 * N
      split_ifs <;> first | rfl | omega
    have hc1 : ComputesClassical (Circuit.mapWires e1 (toffoliFaninHalf m))
        (fun w => Function.update w ⟨2 * N, by omega⟩
          (xor (w ⟨2 * N, by omega⟩)
            (finXor (fun i : Fin m => w ⟨i.val, by omega⟩ && w ⟨N + i.val, by omega⟩)))) := by
      rw [computesClassical_iff]
      intro w
      rw [(computesClassical_mapWires e1 (computesClassical_toffoliFaninHalf m)).eval w]
      congr 1
      rw [hglue_update e1 he1_last]
      congr 1; simp only [Function.comp_apply, he1_last]
      congr 1; congr 1; funext i
      have hi1 : e1 ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
        ext; change (if h1 : i.val < m then (⟨i.val, by omega⟩ : Fin (2 * N + 1)) else _).val = _
        simp only [i.isLt, ↓reduceDIte]
      have hi2 : e1 ⟨m + i.val, by omega⟩ = ⟨N + i.val, by omega⟩ := by
        ext
        change (if h1 : m + i.val < m then _
          else if h2 : m + i.val < 2 * m then
            (⟨N + (m + i.val - m), by omega⟩ : Fin (2 * N + 1))
          else _).val = N + i.val
        simp only [show ¬ m + i.val < m by omega, show m + i.val < 2 * m by omega, ↓reduceDIte]
        omega
      rw [hi1, hi2]
    have hc2 : ComputesClassical (Circuit.mapWires e2 (toffoliFaninHalf m))
        (fun w => Function.update w ⟨2 * N, by omega⟩
          (xor (w ⟨2 * N, by omega⟩)
            (finXor (fun i : Fin m =>
              w ⟨m + i.val, by omega⟩ && w ⟨N + m + i.val, by omega⟩)))) := by
      rw [computesClassical_iff]
      intro w
      rw [(computesClassical_mapWires e2 (computesClassical_toffoliFaninHalf m)).eval w]
      congr 1
      rw [hglue_update e2 he2_last]
      congr 1; simp only [Function.comp_apply, he2_last]
      congr 1; congr 1; funext i
      have hi1 : e2 ⟨i.val, by omega⟩ = ⟨m + i.val, by omega⟩ := by
        ext
        change (if h1 : i.val < m then (⟨m + i.val, by omega⟩ : Fin (2 * N + 1)) else _).val = _
        simp only [i.isLt, ↓reduceDIte]
      have hi2 : e2 ⟨m + i.val, by omega⟩ = ⟨N + m + i.val, by omega⟩ := by
        ext
        change (if h1 : m + i.val < m then _
          else if h2 : m + i.val < 2 * m then
            (⟨N + m + (m + i.val - m), by omega⟩ : Fin (2 * N + 1))
          else _).val = N + m + i.val
        simp only [show ¬ m + i.val < m by omega, show m + i.val < 2 * m by omega, ↓reduceDIte]
        omega
      rw [hi1, hi2]
    have h12 := computesClassical_append hc1 hc2
    rw [computesClassical_iff]
    intro w
    change Circuit.eval (toffoliFaninCircuit N) (ket w) =
      ket (Function.update w ⟨2 * N, by omega⟩
        (xor (w ⟨2 * N, by omega⟩)
          (finXor (fun i : Fin N => w ⟨i.val, by omega⟩ && w ⟨N + i.val, by omega⟩))))
    have hdef : toffoliFaninCircuit N =
        if hodd : 2 * m < N then
          Circuit.mapWires e1 (toffoliFaninHalf m) ++ Circuit.mapWires e2 (toffoliFaninHalf m) ++
            [toffoliGate ⟨2 * m, by omega⟩ ⟨N + 2 * m, by omega⟩ ⟨2 * N, by omega⟩
              (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
              (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
              (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        else
          Circuit.mapWires e1 (toffoliFaninHalf m) ++ Circuit.mapWires e2 (toffoliFaninHalf m) := by
      rfl
    rw [hdef]
    split_ifs with hodd
    · have h3 := computesClassical_toffoliGate (N := 2 * N + 1)
        ⟨2 * m, by omega⟩ ⟨N + 2 * m, by omega⟩ ⟨2 * N, by omega⟩
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      have h123 := (computesClassical_append h12 h3).eval w
      rw [h123]
      congr 1
      have hN_eq : m + (m + 1) = N := by omega
      have hsplit1 := finXor_add (a := m) (b := m + 1)
        (fun i : Fin (m + (m + 1)) =>
          w ⟨(i.cast hN_eq).val, by omega⟩ && w ⟨N + (i.cast hN_eq).val, by omega⟩)
      have hsplit2 := finXor_add (a := m) (b := 1)
        (fun j : Fin (m + 1) =>
          w ⟨m + j.val, by omega⟩ && w ⟨N + m + j.val, by omega⟩)
      have hcast : finXor (fun i : Fin N => w ⟨i.val, by omega⟩ && w ⟨N + i.val, by omega⟩) =
          xor (finXor (fun i : Fin m => w ⟨i.val, by omega⟩ && w ⟨N + i.val, by omega⟩))
            (xor (finXor (fun i : Fin m =>
                w ⟨m + i.val, by omega⟩ && w ⟨N + m + i.val, by omega⟩))
              (w ⟨2 * m, by omega⟩ && w ⟨N + 2 * m, by omega⟩)) := by
        rw [← finXor_cast hN_eq (fun i : Fin N => w ⟨i.val, by omega⟩ && w ⟨N + i.val, by omega⟩)]
        rw [hsplit1]
        congr 1
        have hright_eq : (fun j : Fin (m + 1) =>
            w ⟨((Fin.natAdd m j).cast hN_eq).val, by omega⟩ &&
              w ⟨N + ((Fin.natAdd m j).cast hN_eq).val, by omega⟩) =
            fun j : Fin (m + 1) => w ⟨m + j.val, by omega⟩ && w ⟨N + m + j.val, by omega⟩ := by
          funext j; congr 2; exact Fin.ext (by simp [Fin.natAdd]; omega)
        rw [hright_eq, hsplit2]
        congr 1
        simp only [finXor_one]
        congr 1 <;> exact congrArg w (Fin.ext (by simp [Fin.natAdd]; omega))
      funext q
      by_cases hq : q = ⟨2 * N, by omega⟩
      · subst hq
        simp only [Function.comp_apply, Function.update_self, hcast]
        have hne_a : ∀ i : Fin m, (⟨m + i.val, by omega⟩ : Fin (2 * N + 1)) ≠ ⟨2 * N, by omega⟩ :=
          fun i h => by have := congrArg Fin.val h; dsimp at this; omega
        have hne_b : ∀ i : Fin m,
            (⟨N + m + i.val, by omega⟩ : Fin (2 * N + 1)) ≠ ⟨2 * N, by omega⟩ :=
          fun i h => by have := congrArg Fin.val h; dsimp at this; omega
        have hne_c : (⟨2 * m, by omega⟩ : Fin (2 * N + 1)) ≠ ⟨2 * N, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hne_d : (⟨N + 2 * m, by omega⟩ : Fin (2 * N + 1)) ≠ ⟨2 * N, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp only [Function.update_of_ne (hne_a _), Function.update_of_ne (hne_b _),
          Function.update_of_ne hne_c, Function.update_of_ne hne_d]
        cases w ⟨2 * N, by omega⟩ <;>
          cases finXor (fun i : Fin m => w ⟨i.val, by omega⟩ && w ⟨N + i.val, by omega⟩) <;>
          cases finXor (fun i : Fin m =>
            w ⟨m + i.val, by omega⟩ && w ⟨N + m + i.val, by omega⟩) <;>
          cases (w ⟨2 * m, by omega⟩ && w ⟨N + 2 * m, by omega⟩) <;> rfl
      · simp [Function.comp_apply, Function.update_of_ne hq]
    · rw [h12.eval w]
      congr 1
      have hN_eq : m + m = N := by omega
      have hsplit := finXor_add (a := m) (b := m)
        (fun i : Fin (m + m) =>
          w ⟨(i.cast hN_eq).val, by omega⟩ && w ⟨N + (i.cast hN_eq).val, by omega⟩)
      have hcast : finXor (fun i : Fin N => w ⟨i.val, by omega⟩ && w ⟨N + i.val, by omega⟩) =
          xor (finXor (fun i : Fin m => w ⟨i.val, by omega⟩ && w ⟨N + i.val, by omega⟩))
            (finXor (fun i : Fin m =>
              w ⟨m + i.val, by omega⟩ && w ⟨N + m + i.val, by omega⟩)) := by
        rw [← finXor_cast hN_eq (fun i : Fin N => w ⟨i.val, by omega⟩ && w ⟨N + i.val, by omega⟩),
          hsplit]
        congr 1
        congr 1; funext j; congr 1; exact congrArg w (Fin.ext (by simp [Fin.natAdd]; omega))
      funext q
      by_cases hq : q = ⟨2 * N, by omega⟩
      · subst hq
        simp only [Function.comp_apply, Function.update_self, hcast]
        have hne_a : ∀ i : Fin m, (⟨m + i.val, by omega⟩ : Fin (2 * N + 1)) ≠ ⟨2 * N, by omega⟩ :=
          fun i h => by have := congrArg Fin.val h; dsimp at this; omega
        have hne_b : ∀ i : Fin m,
            (⟨N + m + i.val, by omega⟩ : Fin (2 * N + 1)) ≠ ⟨2 * N, by omega⟩ :=
          fun i h => by have := congrArg Fin.val h; dsimp at this; omega
        simp only [Function.update_of_ne (hne_a _), Function.update_of_ne (hne_b _)]
        cases w ⟨2 * N, by omega⟩ <;>
          cases finXor (fun i : Fin m => w ⟨i.val, by omega⟩ && w ⟨N + i.val, by omega⟩) <;>
          cases finXor (fun i : Fin m =>
            w ⟨m + i.val, by omega⟩ && w ⟨N + m + i.val, by omega⟩) <;> rfl
      · simp [Function.comp_apply, Function.update_of_ne hq]


/-! ### Asymptotic Paper Statements (Section 2.2) -/

/-- **Fact 1 (`fact:fan`, `main.tex:173-179`)**:
Both quantum fan-out and quantum fan-in on `n` qubits can be implemented over `nctGateSet` in
`O(n)` size, `O(log n)` depth, and `0` ancilla. -/
theorem fact_fan :
    ∃ C_s C_d : ℝ, 0 < C_s ∧ 0 < C_d ∧ ∀ n : ℕ, 2 ≤ n →
      (∃ C : Circuit (1 + n), Circuit.IsOver nctGateSet C ∧
        ComputesClassical C (fun z q => if q.val = 0 then z q else xor (z q) (z ⟨0, by omega⟩)) ∧
        (C.length : ℝ) ≤ C_s * n ∧ (circuitDepth C : ℝ) ≤ C_d * Real.logb 2 n) ∧
      (∃ C : Circuit (n + 1), Circuit.IsOver nctGateSet C ∧
        ComputesClassical C (fun z => Function.update z ⟨n, by omega⟩
          (xor (z ⟨n, by omega⟩) (finXor (fun i : Fin n => z ⟨i.val, by omega⟩)))) ∧
        (C.length : ℝ) ≤ C_s * n ∧ (circuitDepth C : ℝ) ≤ C_d * Real.logb 2 n) := by
  refine ⟨2, 5, by norm_num, by norm_num, fun n hn => ?_⟩
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    norm_num; exact_mod_cast hn
  have hclog : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 n + 1 := by
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
      have hpos : 0 < Nat.clog 2 n := by
        rw [Nat.lt_clog_iff_pow_lt (by omega)]; norm_num; omega
      have h1 : Nat.clog 2 n - 1 < Nat.clog 2 n := by omega
      exact (Nat.lt_clog_iff_pow_lt (by omega)).mp h1
    have hreal : (2 : ℝ) ^ (Nat.clog 2 n - 1) < (n : ℝ) := by exact_mod_cast hlt
    have hlog_gt : ((Nat.clog 2 n - 1 : ℕ) : ℝ) < Real.logb 2 n := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
      simpa [Real.rpow_natCast] using hreal
    have hpos : 1 ≤ Nat.clog 2 n := by
      have := (Nat.lt_clog_iff_pow_lt (by omega)).mpr (show 2 ^ 0 < n by norm_num; omega)
      omega
    have hcast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hpos
    linarith
  refine ⟨⟨fanoutCircuit n, isOver_fanoutCircuit n, computesClassical_fanoutCircuit n, ?_, ?_⟩,
          ⟨faninCircuit n, isOver_faninCircuit n, computesClassical_faninCircuit n, ?_, ?_⟩⟩
  · have := (fanoutCircuit_resources n).1; exact_mod_cast this
  · have h2 : (circuitDepth (fanoutCircuit n) : ℝ) ≤ 2 * (Nat.clog 2 n : ℝ) + 1 := by
      exact_mod_cast (fanoutCircuit_resources n).2
    linarith
  · have := (faninCircuit_resources n).1; exact_mod_cast this
  · have h2 : (circuitDepth (faninCircuit n) : ℝ) ≤ 2 * (Nat.clog 2 n : ℝ) + 1 := by
      exact_mod_cast (faninCircuit_resources n).2
    linarith

/-- **Fact 2 (`fact:Toffoli_fanin`, `main.tex:180-184`)**:
Toffoli fan-in on `2n + 1` qubits can be implemented over `nctGateSet` in `O(n)` size, `O(log n)`
depth, and `0` ancilla. -/
theorem fact_toffoli_fanin :
    ∃ C_s C_d : ℝ, 0 < C_s ∧ 0 < C_d ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ C : Circuit (2 * n + 1), Circuit.IsOver nctGateSet C ∧
        ComputesClassical C (fun w => Function.update w ⟨2 * n, by omega⟩
          (xor (w ⟨2 * n, by omega⟩)
            (finXor (fun i : Fin n => w ⟨i.val, by omega⟩ && w ⟨n + i.val, by omega⟩)))) ∧
        (C.length : ℝ) ≤ C_s * n ∧ (circuitDepth C : ℝ) ≤ C_d * Real.logb 2 n := by
  refine ⟨7, 25, by norm_num, by norm_num, fun n hn => ?_⟩
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    norm_num; exact_mod_cast hn
  have hclog : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 n + 1 := by
    have hpos : 1 ≤ Nat.clog 2 n := by
      have := (Nat.lt_clog_iff_pow_lt (by omega)).mpr (show 2 ^ 0 < n by norm_num; omega)
      omega
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
      (Nat.lt_clog_iff_pow_lt (by omega)).mp (by omega)
    have hreal : (2 : ℝ) ^ (Nat.clog 2 n - 1) < (n : ℝ) := by exact_mod_cast hlt
    have hlog_gt : ((Nat.clog 2 n - 1 : ℕ) : ℝ) < Real.logb 2 n := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
      simpa [Real.rpow_natCast] using hreal
    have hcast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hpos
    linarith
  refine ⟨toffoliFaninCircuit n, isOver_toffoliFaninCircuit n,
    computesClassical_toffoliFaninCircuit n, ?_, ?_⟩
  · have h1 : (toffoliFaninCircuit n).length ≤ 6 * n + 1 := (toffoliFaninCircuit_resources n).1
    have h2 : ((toffoliFaninCircuit n).length : ℝ) ≤ 6 * (n : ℝ) + 1 := by exact_mod_cast h1
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  · have h1 : (circuitDepth (toffoliFaninCircuit n) : ℝ) ≤ 8 * (Nat.clog 2 n : ℝ) + 9 := by
      exact_mod_cast (toffoliFaninCircuit_resources n).2
    linarith


end Papers.arxiv_2607_28402
