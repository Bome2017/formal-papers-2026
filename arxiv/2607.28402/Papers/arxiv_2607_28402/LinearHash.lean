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

public import Papers.arxiv_2607_28402.Monomials
public import CslibFrontier.Probability.BitString.LinearHash
import CslibFrontier.Probability.HashFamily.Collisions
import CslibFrontier.Probability.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Hashing, Circuit Tradeoffs, and Subset Separators (`arXiv:2607.28402`, §§5.1, 6.1)

This module formalizes the linear-hashing and subset-separator results from Sections 5.1 and 6.1
of `arXiv:2607.28402`:

* `linearHash` — binary linear map `𝔽₂ⁿ → 𝔽₂ᵗ` (reusing `Cslib.BitString.LinearHash.hash`)
* `lem_hash_distinct` (`lem:hash_distinct`, `main.tex:377-384`) — collision-free linear hash into
  `2 ⌈log₂ d⌉` bits
* `exists_linearHash_circuit` and `lem_hash_tradeoff` (`lem:hash_tradeoff`, `main.tex:393-400`) —
  depth–ancilla tradeoff for implementing `|x, y⟩ ↦ |x, y ⊕ h(x)⟩`
* `lem_hash_separator` (`lem:hash_separator`, `main.tex:448-455`) — `X`-separating family of
  `n + 1` linear maps into `⌈log₂ d⌉ + 1` bits
* `exists_good_binary_linear_code` — linear code `𝔽₂ⁿ → 𝔽₂⁵ⁿ` with distance `≥ (n + 1) / 2`
  (via `TauCeti.LinearCode.exists_linearCode_varshamov_gilbert`)
* `lem_hash_separator_improved` (`lem:hash_separator_improved`, `main.tex:458-467`) — low-weight
  `X`-separating family `h_j = H_j ∘ C` with row weight `O(log log d)`
-/

public section

namespace Papers.arxiv_2607_28402

open Cslib.Quantum Finset

private theorem fin_ne_lh {N : ℕ} {a b : Fin N} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

/-! ### Linear maps over `𝔽₂` -/

/-- Binary linear map `𝔽₂ⁿ → 𝔽₂ᵗ` given by its `t` row vectors, reusing
`Cslib.BitString.LinearHash.hash`. -/
abbrev linearHash {n t : ℕ} (A : Fin t → Fin n → Bool) (x : Fin n → Bool) : Fin t → Bool :=
  Cslib.BitString.LinearHash.hash A x

/-- Hamming weight of a Boolean row vector. -/
def rowWeight {n : ℕ} (r : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin n => r j = true).card

theorem rowWeight_eq {n : ℕ} (r : Fin n → Bool) :
    rowWeight r = (Finset.univ.filter fun j : Fin n => r j = true).card := by rfl

/-- Matrix product of Boolean matrices over `𝔽₂` (`(H * G) x = H (G x)`). -/
def boolMatMul {l n t : ℕ} (H : Fin t → Fin l → Bool) (G : Fin l → Fin n → Bool) :
    Fin t → Fin n → Bool :=
  fun i j => finXor fun k : Fin l => H i k && G k j

theorem boolZ2_false_eq : boolZ2 false = 0 := by
  simpa using boolZ2_finXor (N := 0) Fin.elim0

theorem boolZ2_true_eq : boolZ2 true = 1 := by
  have hne : boolZ2 true ≠ boolZ2 false := fun h => Bool.noConfusion (boolZ2_injective h)
  rw [boolZ2_false_eq] at hne
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hz (boolZ2 true) with h | h
  · exact absurd h hne
  · exact h

private theorem boolZ2_sum_bool {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    boolZ2 (∑ i ∈ s, f i) = ∑ i ∈ s, boolZ2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact boolZ2_false_eq
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change boolZ2 (xor (f a) (∑ i ∈ s, f i)) = _
    rw [boolZ2_xor, ih]

/-- Entrywise expansion of `linearHash A x` in terms of `finXor`. -/
theorem linearHash_apply {n t : ℕ} (A : Fin t → Fin n → Bool) (x : Fin n → Bool) (i : Fin t) :
    linearHash A x i = finXor fun j => A i j && x j := by
  apply boolZ2_injective
  rw [boolZ2_finXor]
  change boolZ2 (∑ j : Fin n, A i j * x j) = _
  rw [boolZ2_sum_bool]
  refine Finset.sum_congr rfl fun j _ => ?_
  change boolZ2 (A i j && x j) = _
  rfl

/-- `linearHash A` preserves pointwise XOR. -/
theorem linearHash_xor {n t : ℕ} (A : Fin t → Fin n → Bool) (x y : Fin n → Bool) :
    linearHash A (fun j => xor (x j) (y j)) =
      fun i => xor (linearHash A x i) (linearHash A y i) := by
  funext i
  apply boolZ2_injective
  rw [boolZ2_xor, linearHash_apply, linearHash_apply, linearHash_apply,
    boolZ2_finXor, boolZ2_finXor, boolZ2_finXor, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases A i j <;> cases x j <;> cases y j <;>
    simp only [Bool.false_and, Bool.true_and, Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true, boolZ2_false_eq, boolZ2_true_eq] <;> decide

/-- `linearHash A` maps the all-zero bitstring to the all-zero bitstring. -/
theorem linearHash_false {n t : ℕ} (A : Fin t → Fin n → Bool) :
    linearHash A (fun _ => false) = fun _ => false := by
  funext i
  apply boolZ2_injective
  rw [linearHash_apply, boolZ2_finXor, boolZ2_false_eq]
  simp [boolZ2_false_eq]

/-- `boolMatMul H G` implements composition of linear maps over `𝔽₂`. -/
theorem linearHash_boolMatMul {l n t : ℕ} (H : Fin t → Fin l → Bool) (G : Fin l → Fin n → Bool)
    (x : Fin n → Bool) :
    linearHash (boolMatMul H G) x = linearHash H (linearHash G x) := by
  funext i
  apply boolZ2_injective
  rw [linearHash_apply, linearHash_apply, boolZ2_finXor, boolZ2_finXor]
  simp_rw [boolZ2_and, linearHash_apply, boolZ2_finXor, boolMatMul, boolZ2_finXor, boolZ2_and,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-! ### Collision-free linear hashing (`lem:hash_distinct`, `main.tex:377-384`) -/

/-- **Lemma (`lem:hash_distinct`, `main.tex:377-384`)**:
For any subset `X ⊆ {0, 1}^n` of size `d = X.card`, setting `t = 2 ⌈log₂ d⌉`, there exists a
linear map `h : 𝔽₂ⁿ → 𝔽₂ᵗ` that is injective on `X`. -/
theorem lem_hash_distinct {n : ℕ} (X : Finset (Fin n → Bool)) :
    let t := 2 * Nat.clog 2 X.card
    ∃ A : Fin t → Fin n → Bool, Set.InjOn (linearHash A) X := by
  intro t
  have hcard : X.card ^ 2 ≤ Fintype.card (Cslib.BitString t) := by
    have h1 : X.card ≤ 2 ^ Nat.clog 2 X.card := Nat.le_pow_clog (by omega) X.card
    have h2 : X.card ^ 2 ≤ (2 ^ Nat.clog 2 X.card) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : (2 ^ Nat.clog 2 X.card) ^ 2 = 2 ^ t := by
      dsimp only [t]; rw [← pow_mul, mul_comm]
    have h4 : Fintype.card (Cslib.BitString t) = 2 ^ t := by
      simp [Cslib.BitString]
    omega
  have hle := (Cslib.BitString.LinearHash.isTwoUniversal n t).toOuterMeasure_not_injOn_le X hcard
  by_contra hnone
  push Not at hnone
  have huniv : {A : Fin t → Cslib.BitString n | ¬ Set.InjOn (linearHash A) (X : Set _)} =
      Set.univ := by
    ext A; exact ⟨fun _ => trivial, fun _ => hnone A⟩
  rw [huniv] at hle
  have hone : (Cslib.Probability.PMF.uniformOfFintype
      (Fin t → Cslib.BitString n)).toOuterMeasure Set.univ = 1 := by
    rw [PMF.toOuterMeasure_apply]
    simpa using (Cslib.Probability.PMF.uniformOfFintype (Fin t → Cslib.BitString n)).tsum_coe
  rw [hone] at hle
  have hlt : (2⁻¹ : ENNReal) < 1 := by
    rw [ENNReal.inv_lt_one]; norm_num
  exact not_lt_of_ge hle hlt

/-! ### Depth–ancilla tradeoff for linear hashing (`lem:hash_tradeoff`, `main.tex:393-400`) -/

/-- Row parity circuit on `n + 1` qubits computing `y ← y ⊕ (r · x)` from `x` on wires `0 .. n-1`
into wire `n`, with `0` ancilla, size `≤ 2 * rowWeight r`, depth `≤ 2 * clog₂(rowWeight r) + 1`. -/
noncomputable def rowParityCircuit {n : ℕ} (r : Fin n → Bool) : Circuit (n + 1) :=
  let active : List (Fin n) := (List.finRange n).filter fun j => r j
  let k := active.length
  let e : Fin (k + 1) ↪ Fin (n + 1) :=
    finEmb (fun i =>
      if h : i.val < k then ⟨(active.get ⟨i.val, h⟩).val, by omega⟩
      else ⟨n, by omega⟩) (by
      intro a b hab
      have hnd : active.Nodup := (List.nodup_finRange n).filter _
      by_cases ha : a.val < k <;> by_cases hb : b.val < k <;>
        simp only [ha, hb, ↓reduceDIte] at hab
      · have hv := congrArg Fin.val hab; dsimp at hv
        have hidx : (⟨a.val, ha⟩ : Fin k) = ⟨b.val, hb⟩ :=
          (List.nodup_iff_injective_get.mp hnd) (Fin.ext hv)
        have hv2 := congrArg Fin.val hidx; dsimp at hv2
        exact Fin.ext hv2
      · have hv := congrArg Fin.val hab; dsimp at hv
        have := (active.get ⟨a.val, ha⟩).isLt; omega
      · have hv := congrArg Fin.val hab; dsimp at hv
        have := (active.get ⟨b.val, hb⟩).isLt; omega
      · exact Fin.ext (by have := a.isLt; have := b.isLt; omega))
  Circuit.mapWires e (faninCircuit k)

theorem isOver_rowParityCircuit {n : ℕ} (r : Fin n → Bool) :
    Circuit.IsOver nctGateSet (rowParityCircuit r) := by
  unfold rowParityCircuit; exact isOver_mapWires _ (isOver_faninCircuit _)

theorem rowParityCircuit_resources {n : ℕ} (r : Fin n → Bool) :
    (rowParityCircuit r).length ≤ 2 * rowWeight r ∧
    circuitDepth (rowParityCircuit r) ≤ 2 * Nat.clog 2 (rowWeight r) + 1 := by
  unfold rowParityCircuit
  dsimp only
  let active : List (Fin n) := (List.finRange n).filter fun j => r j
  have hlen : active.length = rowWeight r := by
    have hnd : active.Nodup := (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnd, rowWeight]
    congr 1; ext j; simp [active]
  constructor
  · have h := (faninCircuit_resources active.length).1
    simp only [Circuit.mapWires, List.length_map]
    exact h.trans (by omega)
  · rw [circuitDepth_mapWires]
    have h := (faninCircuit_resources active.length).2
    rw [hlen] at h; exact h

theorem computesClassical_rowParityCircuit {n : ℕ} (r : Fin n → Bool) :
    ComputesClassical (rowParityCircuit r)
      (fun w => Function.update w ⟨n, by omega⟩
        (xor (w ⟨n, by omega⟩) (finXor fun j : Fin n => r j && w ⟨j.val, by omega⟩))) := by
  unfold rowParityCircuit
  dsimp only
  let active : List (Fin n) := (List.finRange n).filter fun j => r j
  let k := active.length
  let e : Fin (k + 1) ↪ Fin (n + 1) :=
    finEmb (fun i =>
      if h : i.val < k then ⟨(active.get ⟨i.val, h⟩).val, by omega⟩
      else ⟨n, by omega⟩) (by
      intro a b hab
      have hnd : active.Nodup := (List.nodup_finRange n).filter _
      by_cases ha : a.val < k <;> by_cases hb : b.val < k <;>
        simp only [ha, hb, ↓reduceDIte] at hab
      · have hv := congrArg Fin.val hab; dsimp at hv
        have hidx : (⟨a.val, ha⟩ : Fin k) = ⟨b.val, hb⟩ :=
          (List.nodup_iff_injective_get.mp hnd) (Fin.ext hv)
        have hv2 := congrArg Fin.val hidx; dsimp at hv2
        exact Fin.ext hv2
      · have hv := congrArg Fin.val hab; dsimp at hv
        have := (active.get ⟨a.val, ha⟩).isLt; omega
      · have hv := congrArg Fin.val hab; dsimp at hv
        have := (active.get ⟨b.val, hb⟩).isLt; omega
      · exact Fin.ext (by have := a.isLt; have := b.isLt; omega))
  rw [computesClassical_iff]; intro w
  rw [(computesClassical_mapWires e (computesClassical_faninCircuit k)).eval w]
  congr 1; funext q
  have helast : e ⟨k, by omega⟩ = ⟨n, by omega⟩ := by
    ext; dsimp only [e]; rw [finEmb_apply]
    dsimp; rw [dite_eq_right (show ¬ k < k by omega)]
  by_cases hq : q = ⟨n, by omega⟩
  · subst hq
    rw [← helast, glue_apply_emb, Function.update_self, Function.update_self]
    simp only [Function.comp_apply, helast]
    congr 1
    apply boolZ2_injective
    rw [boolZ2_finXor, boolZ2_finXor]
    have hnd : active.Nodup := (List.nodup_finRange n).filter _
    have hsum_get : (∑ i : Fin k, boolZ2 (w (e ⟨i.val, by omega⟩))) =
        ∑ j ∈ active.toFinset, boolZ2 (w ⟨j.val, by omega⟩) := by
      refine Finset.sum_bij (fun i _ => active.get i) ?_ ?_ ?_ ?_
      · intro i _; exact List.mem_toFinset.mpr (List.get_mem active i)
      · intro i₁ _ i₂ _ h; exact (List.nodup_iff_injective_get.mp hnd) h
      · intro j hj
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hj)
        exact ⟨i, Finset.mem_univ _, rfl⟩
      · intro i _
        have hei : e ⟨i.val, by omega⟩ = ⟨(active.get i).val, by omega⟩ := by
          ext; dsimp only [e]; rw [finEmb_apply]
          dsimp; rw [dite_eq_left i.isLt]
        rw [hei]
    rw [hsum_get]
    have hact : active.toFinset = Finset.univ.filter fun j : Fin n => r j = true := by
      ext j; simp [active]
    rw [hact, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases r j <;> simp [boolZ2_false_eq]
  · rw [Function.update_of_ne hq]
    by_cases hmem : ∃ i, e i = q
    · rcases hmem with ⟨i, rfl⟩
      have hne : i ≠ ⟨k, by omega⟩ := fun h => hq (by rw [h, helast])
      rw [glue_apply_emb, Function.update_of_ne hne]; rfl
    · push Not at hmem; exact glue_of_not e _ w hmem

/-- Concrete Nat-level circuit synthesis for any binary linear map `A : Fin t → Fin n → Bool`
with `m` clean ancillas (`1 ≤ n`, `1 ≤ t`). -/
theorem exists_linearHash_circuit {n t m : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    (A : Fin t → Fin n → Bool) :
    let B := min (m / n) (t - 1) + 1
    ∃ C : Circuit (n + t + m),
      Circuit.IsOver nctGateSet C ∧
      ImplementsBooleanOracle (linearHash A) C ∧
      C.length ≤ 6 * n * t ∧
      circuitDepth C ≤
        4 * Nat.clog 2 t + 2 + ((t + B - 1) / B) * (2 * Nat.clog 2 n + 1) := by
  intro B
  let c := min (m / n) (t - 1)
  have hB : B = c + 1 := rfl
  have hcn_le_m : c * n ≤ m := by
    have h1 : c ≤ m / n := min_le_left _ _
    exact (Nat.mul_le_mul_right n h1).trans (Nat.div_mul_le_self m n)
  have hc_lt_t : c ≤ t - 1 := min_le_right _ _
  have hB_pos : 1 ≤ B := Nat.succ_le_succ (Nat.zero_le _)
  have hB_le_t : B ≤ t := by
    have h1 : c ≤ t - 1 := hc_lt_t
    rw [hB]; omega
  let N := n + t + m
  -- Phase 1: parallel fan-out of each input bit `i : Fin n` to `c` ancilla copies.
  let eFan : Fin n → Fin (1 + c) ↪ Fin N := fun i =>
    finEmb (fun k =>
      if h : k.val = 0 then ⟨i.val, by have := i.isLt; omega⟩
      else ⟨n + t + (k.val - 1) * n + i.val, by
        have hk := k.isLt; have hi := i.isLt
        have hmul : (k.val - 1) * n + i.val < c * n := by
          have : (k.val - 1) * n + n ≤ c * n := by
            have hle : k.val ≤ c := by omega
            calc (k.val - 1) * n + n = k.val * n := by
                  cases hk' : k.val with
                  | zero => omega
                  | succ k' => simp [Nat.succ_mul]
              _ ≤ c * n := Nat.mul_le_mul_right n hle
          omega
        omega⟩) (by
      intro a b hab
      by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
        simp only [ha, hb, ↓reduceDIte] at hab
      · exact Fin.ext (by omega)
      · have hv := congrArg Fin.val hab; dsimp at hv; have := i.isLt; omega
      · have hv := congrArg Fin.val hab; dsimp at hv; have := i.isLt; omega
      · have hv := congrArg Fin.val hab; dsimp at hv
        have hmul : (a.val - 1) * n = (b.val - 1) * n := by omega
        have hsub := Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) hmul
        exact Fin.ext (by omega))
  let fanBit : Fin n → Circuit N := fun i => Circuit.mapWires (eFan i) (fanoutCircuit c)
  let Cfan : Circuit N := (List.finRange n).flatMap fanBit
  -- Phase 2: `R = (t + B - 1) / B` batches of up to `B` rows in parallel.
  let R := (t + B - 1) / B
  have hRB : t ≤ R * B := by
    have h1 := Nat.div_add_mod (t + B - 1) B
    have h2 : (t + B - 1) % B < B := Nat.mod_lt _ (by omega)
    have h3 : B * R = R * B := mul_comm B R
    dsimp only [R] at h3 ⊢; omega
  let eRow : Fin B → Fin t → Fin (n + 1) ↪ Fin N := fun copy row =>
    finEmb (fun p =>
      if hp : p.val < n then
        if h0 : copy.val = 0 then ⟨p.val, by omega⟩
        else ⟨n + t + (copy.val - 1) * n + p.val, by
          have hco := copy.isLt
          have hmul : (copy.val - 1) * n + p.val < c * n := by
            have : (copy.val - 1) * n + n ≤ c * n := by
              have hle : copy.val ≤ c := by omega
              calc (copy.val - 1) * n + n = copy.val * n := by
                    cases hc' : copy.val with
                    | zero => omega
                    | succ c' => simp [Nat.succ_mul]
                _ ≤ c * n := Nat.mul_le_mul_right n hle
            omega
          omega⟩
      else ⟨n + row.val, by have := row.isLt; omega⟩) (by
      intro a b hab
      by_cases ha : a.val < n <;> by_cases hb : b.val < n <;>
        simp only [ha, hb, ↓reduceDIte] at hab
      · by_cases h0 : copy.val = 0 <;> simp only [h0, ↓reduceDIte] at hab
        · have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext hv
        · have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)
      · by_cases h0 : copy.val = 0 <;> simp only [h0, ↓reduceDIte] at hab
        · have hv := congrArg Fin.val hab; dsimp at hv; omega
        · have hv := congrArg Fin.val hab; dsimp at hv; have := row.isLt; omega
      · by_cases h0 : copy.val = 0 <;> simp only [h0, ↓reduceDIte] at hab
        · have hv := congrArg Fin.val hab; dsimp at hv; omega
        · have hv := congrArg Fin.val hab; dsimp at hv; have := row.isLt; omega
      · exact Fin.ext (by have := a.isLt; have := b.isLt; omega))
  let rowCirc : Fin R → Fin B → Circuit N := fun r k =>
    if h : r.val * B + k.val < t then
      Circuit.mapWires (eRow k ⟨r.val * B + k.val, h⟩) (rowParityCircuit (A ⟨r.val * B + k.val, h⟩))
    else []
  let batchCirc : Fin R → Circuit N := fun r => (List.finRange B).flatMap (rowCirc r)
  let Cbatches : Circuit N := (List.finRange R).flatMap batchCirc
  let C : Circuit N := Cfan ++ Cbatches ++ Cfan.reverse
  have hOverFan : Circuit.IsOver nctGateSet Cfan :=
    isOver_flatMap _ _ fun i _ => isOver_mapWires _ (isOver_fanoutCircuit c)
  have hOverRow : ∀ r k, Circuit.IsOver nctGateSet (rowCirc r k) := fun r k => by
    dsimp only [rowCirc]
    split_ifs
    · exact isOver_mapWires _ (isOver_rowParityCircuit _)
    · intro g hg; cases hg
  have hOverBatches : Circuit.IsOver nctGateSet Cbatches :=
    isOver_flatMap _ _ fun r _ => isOver_flatMap _ _ fun k _ => hOverRow r k
  refine ⟨C, isOver_append (isOver_append hOverFan hOverBatches) (isOver_reverse hOverFan),
    ?_, ?_, ?_⟩
  · -- Functional correctness.
    -- Step 1: Classical action of `Cfan`.
    have hFanBit : ∀ i : Fin n, ComputesClassical (fanBit i)
        (fun w q =>
          if h : n + t ≤ q.val ∧ q.val < n + t + c * n ∧ (q.val - (n + t)) % n = i.val then
            xor (w q) (w ⟨i.val, by have := i.isLt; omega⟩)
          else w q) := fun i => by
      rw [computesClassical_iff]; intro w
      rw [(computesClassical_mapWires (eFan i) (computesClassical_fanoutCircuit c)).eval w]
      congr 1; funext q
      by_cases hq : n + t ≤ q.val ∧ q.val < n + t + c * n ∧ (q.val - (n + t)) % n = i.val
      · let kVal := (q.val - (n + t)) / n
        have hklt : kVal < c := by
          dsimp only [kVal]
          exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
        have hqe : q = eFan i ⟨kVal + 1, by omega⟩ := by
          ext; dsimp only [eFan]; rw [finEmb_apply]
          dsimp [kVal]
          have hdm := Nat.div_add_mod (q.val - (n + t)) n
          have hmul : (q.val - (n + t)) / n * n = n * ((q.val - (n + t)) / n) := mul_comm _ _
          omega
        have he0 : eFan i ⟨0, by omega⟩ = ⟨i.val, by have := i.isLt; omega⟩ := by
          ext; dsimp only [eFan]; rw [finEmb_apply]; rfl
        rw [dite_eq_left hq]
        conv_lhs => rw [hqe]; rw [glue_apply_emb]
        rw [ite_eq_right (show ¬ (⟨kVal + 1, by omega⟩ : Fin (1 + c)).val = 0 from
          Nat.succ_ne_zero kVal)]
        simp only [Function.comp_apply, he0]
        rw [← hqe]
      · rw [dite_eq_right hq]
        by_cases hmem : ∃ k, eFan i k = q
        · rcases hmem with ⟨k, rfl⟩
          rw [glue_apply_emb]
          by_cases hk0 : k.val = 0
          · simp [hk0]
          · exfalso; apply hq
            have heval : (eFan i k).val = n + t + (k.val - 1) * n + i.val := by
              dsimp only [eFan]; rw [finEmb_apply]; rw [dite_eq_right hk0]
            have hklt := k.isLt; have hilt := i.isLt
            have hmul : (k.val - 1) * n + i.val < c * n := by
              have hle : k.val ≤ c := by omega
              have h1 : (k.val - 1) * n + n = k.val * n := by
                cases hk' : k.val with | zero => omega | succ k' => simp [Nat.succ_mul]
              have h2 : k.val * n ≤ c * n := Nat.mul_le_mul_right n hle
              omega
            refine ⟨by omega, by omega, ?_⟩
            have hsub : (eFan i k).val - (n + t) = i.val + (k.val - 1) * n := by omega
            rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hilt]
        · push Not at hmem; exact glue_of_not (eFan i) _ w hmem
    have hFanList : ∀ (l : List (Fin n)), l.Nodup →
        ComputesClassical (l.flatMap fanBit)
          (fun w q =>
            if h : n + t ≤ q.val ∧ q.val < n + t + c * n ∧
                (⟨(q.val - (n + t)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ∈ l then
              xor (w q) (w ⟨(q.val - (n + t)) % n, by
                have := Nat.mod_lt (q.val - (n + t)) (by omega : 0 < n); omega⟩)
            else w q) := by
      intro l hl
      induction l with
      | nil =>
        rw [computesClassical_iff]; intro w
        have : (fun q : Fin N =>
            if h : n + t ≤ q.val ∧ q.val < n + t + c * n ∧
                (⟨(q.val - (n + t)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ∈ ([] : List (Fin n))
            then xor (w q) (w ⟨(q.val - (n + t)) % n, by
              have := Nat.mod_lt (q.val - (n + t)) (by omega : 0 < n); omega⟩)
            else w q) = w := by funext q; simp
        rw [this]; exact computesClassical_nil.eval w
      | cons a l ih =>
        obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
        have hcomp := computesClassical_append (hFanBit a) (ih hl')
        rw [computesClassical_iff]; intro w
        rw [List.flatMap_cons, hcomp.eval w]; congr 1; funext q
        simp only [Function.comp_apply]
        have hlt_a : (⟨a.val, by have := a.isLt; omega⟩ : Fin N).val < n + t := by
          have := a.isLt; dsimp; omega
        have hlt_mod : (⟨(q.val - (n + t)) % n, by
            have := Nat.mod_lt (q.val - (n + t)) (by omega : 0 < n); omega⟩ : Fin N).val < n + t :=
          by have := Nat.mod_lt (q.val - (n + t)) (by omega : 0 < n); dsimp; omega
        by_cases h1 : n + t ≤ q.val ∧ q.val < n + t + c * n
        · by_cases hma : (q.val - (n + t)) % n = a.val
          · have hmem_l : ¬ (⟨(q.val - (n + t)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ∈ l := by
              intro hmem; apply ha
              have : (⟨(q.val - (n + t)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = a := Fin.ext hma
              rwa [← this]
            have hmem_c : (⟨(q.val - (n + t)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ∈ a :: l :=
              List.mem_cons.mpr (Or.inl (Fin.ext hma))
            rw [dite_eq_right (by intro hh; exact hmem_l hh.2.2),
              dite_eq_left ⟨h1.1, h1.2, hma⟩, dite_eq_left ⟨h1.1, h1.2, hmem_c⟩]
            congr 2; exact Fin.ext hma.symm
          · have hmem_iff : (⟨(q.val - (n + t)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ∈ a :: l ↔
                (⟨(q.val - (n + t)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ∈ l := by
              simp only [List.mem_cons, or_iff_right_iff_imp]
              intro heq; exact absurd (congrArg Fin.val heq) hma
            by_cases hml : (⟨(q.val - (n + t)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ∈ l
            · rw [dite_eq_left ⟨h1.1, h1.2, hml⟩,
                dite_eq_right (by intro hh; exact hma hh.2.2),
                dite_eq_right (by intro hh; exact absurd hh.1 (not_le_of_gt hlt_mod)),
                dite_eq_left ⟨h1.1, h1.2, hmem_iff.mpr hml⟩]
            · rw [dite_eq_right (by intro hh; exact hml hh.2.2),
                dite_eq_right (by intro hh; exact hma hh.2.2),
                dite_eq_right (by intro hh; exact hml (hmem_iff.mp hh.2.2))]
        · rw [dite_eq_right (by intro hh; exact h1 ⟨hh.1, hh.2.1⟩),
            dite_eq_right (by intro hh; exact h1 ⟨hh.1, hh.2.1⟩),
            dite_eq_right (by intro hh; exact h1 ⟨hh.1, hh.2.1⟩)]
    have hFanAll : ComputesClassical Cfan
        (fun w q =>
          if h : n + t ≤ q.val ∧ q.val < n + t + c * n then
            xor (w q) (w ⟨(q.val - (n + t)) % n, by
              have := Nat.mod_lt (q.val - (n + t)) (by omega : 0 < n); omega⟩)
          else w q) := by
      rw [computesClassical_iff]; intro w
      rw [(hFanList (List.finRange n) (List.nodup_finRange n)).eval w]
      congr 1; funext q
      by_cases h : n + t ≤ q.val ∧ q.val < n + t + c * n
      · rw [dite_eq_left ⟨h.1, h.2, List.mem_finRange _⟩, dite_eq_left h]
      · rw [dite_eq_right (by intro hh; exact h ⟨hh.1, hh.2.1⟩), dite_eq_right h]
    -- Step 2: Action of a single `rowCirc r k` when ancilla copies match `x`.
    have hRowAct : ∀ (r : Fin R) (k : Fin B) (x : Fin n → Bool) (w : Fin N → Bool),
        (∀ i : Fin n, w ⟨i.val, by omega⟩ = x i) →
        (∀ (co : Fin c) (i : Fin n),
          w ⟨n + t + co.val * n + i.val, by
            have hco := co.isLt; have hi := i.isLt
            have hmul : co.val * n + i.val < c * n := by
              have h1 : co.val * n + n = (co.val + 1) * n := by ring
              have h2 : (co.val + 1) * n ≤ c * n := Nat.mul_le_mul_right n (by omega)
              omega
            omega⟩ = x i) →
        Circuit.eval (rowCirc r k) (ket w) =
          ket (if h : r.val * B + k.val < t then
            Function.update w ⟨n + (r.val * B + k.val), by omega⟩
              (xor (w ⟨n + (r.val * B + k.val), by omega⟩)
                (linearHash A x ⟨r.val * B + k.val, h⟩))
          else w) := by
      intro r k x w hxin hxcopy
      dsimp only [rowCirc]
      by_cases hlt : r.val * B + k.val < t
      · rw [dite_eq_left hlt, dite_eq_left hlt]
        let row : Fin t := ⟨r.val * B + k.val, hlt⟩
        rw [(computesClassical_mapWires (eRow k row)
          (computesClassical_rowParityCircuit (A row))).eval w]
        congr 1; funext q
        have helast : eRow k row ⟨n, by omega⟩ = ⟨n + row.val, by omega⟩ := by
          ext; dsimp only [eRow]; rw [finEmb_apply]
          dsimp; rw [dite_eq_right (show ¬ n < n by omega)]
        by_cases hq : q = ⟨n + row.val, by omega⟩
        · subst hq
          rw [← helast, glue_apply_emb, Function.update_self, Function.update_self]
          simp only [Function.comp_apply, helast]
          congr 1; rw [linearHash_apply]; congr 1; funext j; congr 1
          by_cases hk0 : k.val = 0
          · have hej : eRow k row ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩ := by
              ext; dsimp only [eRow]; rw [finEmb_apply]
              dsimp; rw [dite_eq_left j.isLt, dite_eq_left hk0]
            rw [hej, hxin j]
          · have hej : eRow k row ⟨j.val, by omega⟩ =
                ⟨n + t + (k.val - 1) * n + j.val, by
                  have hk := k.isLt; have hj := j.isLt
                  have h1 : (k.val - 1) * n + n = k.val * n := by
                    cases hk' : k.val with | zero => omega | succ k' => simp [Nat.succ_mul]
                  have h2 : k.val * n ≤ c * n := Nat.mul_le_mul_right n (by omega)
                  omega⟩ := by
              ext; dsimp only [eRow]; rw [finEmb_apply]
              dsimp; rw [dite_eq_left j.isLt, dite_eq_right hk0]
            rw [hej]
            exact hxcopy ⟨k.val - 1, by omega⟩ j
        · rw [Function.update_of_ne hq]
          by_cases hmem : ∃ p, eRow k row p = q
          · rcases hmem with ⟨p, rfl⟩
            have hne : p ≠ ⟨n, by omega⟩ := fun h => hq (by rw [h, helast])
            rw [glue_apply_emb, Function.update_of_ne hne]; rfl
          · push Not at hmem; exact glue_of_not (eRow k row) _ w hmem
      · rw [dite_eq_right hlt, dite_eq_right hlt, Circuit.eval_nil]
    -- Step 3: Compose all rows across batches and uncompute `Cfan`.
    rw [implementsBooleanOracle_iff]; intro x y
    let w0 := padZero (n + t) m (Fin.append x y)
    let w1 : Fin N → Bool := fun q =>
      if n + t ≤ q.val ∧ q.val < n + t + c * n then
        x ⟨(q.val - (n + t)) % n, Nat.mod_lt _ (by omega)⟩
      else w0 q
    have hw1_eval : ∀ (y' : Fin t → Bool),
        Circuit.eval Cfan (ket (padZero (n + t) m (Fin.append x y'))) =
          ket (fun q =>
            if n + t ≤ q.val ∧ q.val < n + t + c * n then
              x ⟨(q.val - (n + t)) % n, Nat.mod_lt _ (by omega)⟩
            else padZero (n + t) m (Fin.append x y') q) := fun y' => by
      rw [hFanAll.eval _]; congr 1; funext q
      by_cases h : n + t ≤ q.val ∧ q.val < n + t + c * n
      · rw [dite_eq_left h, ite_eq_left h]
        have hanc : padZero (n + t) m (Fin.append x y') q = false := by
          have h1 := padZero_append_anc x y' (m := m) ⟨q.val - (n + t), by omega⟩
          have heq : (⟨n + t + (q.val - (n + t)), by omega⟩ : Fin N) = q :=
            Fin.ext (by dsimp; omega)
          rw [heq] at h1; exact h1
        rw [hanc, Bool.false_xor]
        exact padZero_append_in x y' ⟨(q.val - (n + t)) % n, Nat.mod_lt _ (by omega)⟩
      · rw [dite_eq_right h, ite_eq_right h]
    let wState : ℕ → Fin N → Bool := fun limit q =>
      if h : n ≤ q.val ∧ q.val < n + t ∧ q.val - n < limit then
        xor (y ⟨q.val - n, by omega⟩) (linearHash A x ⟨q.val - n, by omega⟩)
      else w1 q
    have hwState_in : ∀ limit (i : Fin n), wState limit ⟨i.val, by omega⟩ = x i := fun limit i => by
      dsimp only [wState, w1, w0]
      rw [dite_eq_right (by have := i.isLt; omega),
        ite_eq_right (by have := i.isLt; omega)]
      exact padZero_append_in x y i
    have hwState_copy : ∀ limit (co : Fin c) (i : Fin n),
        wState limit ⟨n + t + co.val * n + i.val, by
          have hco := co.isLt; have hi := i.isLt
          have h1 : co.val * n + n = (co.val + 1) * n := by ring
          have h2 : (co.val + 1) * n ≤ c * n := Nat.mul_le_mul_right n (by omega)
          omega⟩ = x i := fun limit co i => by
      have hco := co.isLt; have hi := i.isLt
      have h1 : co.val * n + n = (co.val + 1) * n := by ring
      have h2 : (co.val + 1) * n ≤ c * n := Nat.mul_le_mul_right n (by omega)
      dsimp only [wState, w1]
      rw [dite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1; ext; dsimp
      have hsub : n + t + co.val * n + i.val - (n + t) = i.val + co.val * n := by omega
      rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    have hBatchStep : ∀ (r : Fin R),
        Circuit.eval (batchCirc r) (ket (wState (r.val * B))) =
          ket (wState ((r.val + 1) * B)) := fun r => by
      suffices hinner : ∀ (s : ℕ) (hs : s ≤ B),
          Circuit.eval ((List.finRange s).flatMap fun k => rowCirc r ⟨k.val, by omega⟩)
            (ket (wState (r.val * B))) =
            ket (wState (r.val * B + s)) by
        have hEq : batchCirc r = (List.finRange B).flatMap fun k => rowCirc r ⟨k.val, k.isLt⟩ := rfl
        rw [hEq, hinner B le_rfl]
        congr 2; ring
      intro s hs
      induction s with
      | zero => simp [List.finRange_zero]
      | succ s ih =>
        have hflat : ((List.finRange (s + 1)).flatMap fun k => rowCirc r ⟨k.val, by omega⟩) =
            ((List.finRange s).flatMap fun k => rowCirc r ⟨k.val, by omega⟩) ++
              rowCirc r ⟨s, by omega⟩ := by
          rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
          congr 1; rw [List.flatMap_map]; rfl
        rw [hflat, Circuit.eval_append, ih (by omega),
          hRowAct r ⟨s, by omega⟩ x _ (hwState_in _) (hwState_copy _)]
        congr 1; funext q
        by_cases hlt : r.val * B + s < t
        · rw [dite_eq_left hlt]
          by_cases hq : q = ⟨n + (r.val * B + s), by omega⟩
          · subst hq
            rw [Function.update_self]
            dsimp only [wState]
            rw [dite_eq_right (by omega), dite_eq_left (by omega)]
            dsimp only [w1, w0]
            rw [ite_eq_right (by omega)]
            have hout := padZero_append_out x y (m := m) ⟨r.val * B + s, hlt⟩
            rw [hout]
            congr 1
            · congr 1; ext; dsimp; omega
            · congr 1; ext; dsimp; omega
          · rw [Function.update_of_ne hq]
            have hqne : q.val ≠ n + (r.val * B + s) := fun h => hq (Fin.ext h)
            dsimp only [wState]
            by_cases h1 : n ≤ q.val ∧ q.val < n + t ∧ q.val - n < r.val * B + s
            · rw [dite_eq_left h1, dite_eq_left (by omega)]
            · rw [dite_eq_right h1, dite_eq_right (by omega)]
        · rw [dite_eq_right hlt]
          dsimp only [wState]
          by_cases h1 : n ≤ q.val ∧ q.val < n + t ∧ q.val - n < r.val * B + s
          · rw [dite_eq_left h1, dite_eq_left (by omega)]
          · rw [dite_eq_right h1, dite_eq_right (by omega)]
    have hAllBatches : ∀ (r : ℕ) (hr : r ≤ R),
        Circuit.eval ((List.finRange r).flatMap fun j => batchCirc ⟨j.val, by omega⟩)
          (ket (wState 0)) = ket (wState (r * B)) := by
      intro r hr
      induction r with
      | zero => simp [List.finRange_zero]
      | succ r ih =>
        have hflat : ((List.finRange (r + 1)).flatMap fun j => batchCirc ⟨j.val, by omega⟩) =
            ((List.finRange r).flatMap fun j => batchCirc ⟨j.val, by omega⟩) ++
              batchCirc ⟨r, by omega⟩ := by
          rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
          congr 1; rw [List.flatMap_map]; rfl
        rw [hflat, Circuit.eval_append, ih (by omega), hBatchStep ⟨r, by omega⟩]
    let yOut : Fin t → Bool := fun j => xor (y j) (linearHash A x j)
    have hw0_state : w1 = wState 0 := by
      funext q; dsimp only [wState]; rw [dite_eq_right (by omega)]
    have hwEnd : wState (R * B) = (fun q =>
        if n + t ≤ q.val ∧ q.val < n + t + c * n then
          x ⟨(q.val - (n + t)) % n, Nat.mod_lt _ (by omega)⟩
        else padZero (n + t) m (Fin.append x yOut) q) := by
      funext q
      by_cases hmid : n ≤ q.val ∧ q.val < n + t
      · dsimp only [wState]
        rw [dite_eq_left ⟨hmid.1, hmid.2, by omega⟩, ite_eq_right (by omega)]
        have hout := padZero_append_out x yOut (m := m) ⟨q.val - n, by omega⟩
        have heq : (⟨n + (q.val - n), by omega⟩ : Fin N) = q := Fin.ext (by dsimp; omega)
        rw [heq] at hout; rw [hout]
      · dsimp only [wState]
        rw [dite_eq_right (by intro hh; exact hmid ⟨hh.1, hh.2.1⟩)]
        dsimp only [w1, w0]
        by_cases hanc : n + t ≤ q.val ∧ q.val < n + t + c * n
        · rw [ite_eq_left hanc, ite_eq_left hanc]
        · rw [ite_eq_right hanc, ite_eq_right hanc]
          by_cases hlt : q.val < n
          · rw [padZero_append_in x y ⟨q.val, hlt⟩, padZero_append_in x yOut ⟨q.val, hlt⟩]
          · have hge : n + t ≤ q.val := by omega
            have h1 := padZero_append_anc x y (m := m) ⟨q.val - (n + t), by omega⟩
            have h2 := padZero_append_anc x yOut (m := m) ⟨q.val - (n + t), by omega⟩
            have heq : (⟨n + t + (q.val - (n + t)), by omega⟩ : Fin N) = q :=
              Fin.ext (by dsimp; omega)
            rw [heq] at h1 h2; rw [h1, h2]
    have hcb : Cbatches = (List.finRange R).flatMap fun j => batchCirc ⟨j.val, j.isLt⟩ := rfl
    simp only [C, Circuit.eval_append]
    rw [hw1_eval y]
    change Circuit.eval Cfan.reverse (Circuit.eval Cbatches (ket w1)) = _
    rw [hw0_state, hcb, hAllBatches R le_rfl, hwEnd, ← hw1_eval yOut,
      eval_reverse_eval_of_isOver_nct hOverFan]
  · -- Size bound: `≤ 6 * n * t`.
    have hLenFan : Cfan.length ≤ 2 * c * n := by
      have h1 : Cfan.length = ∑ i : Fin n, (fanBit i).length := by
        dsimp only [Cfan]; rw [List.length_flatMap, ← Fin.sum_univ_def]
      rw [h1]
      calc ∑ i : Fin n, (fanBit i).length
          ≤ ∑ _i : Fin n, (2 * c) := Finset.sum_le_sum fun i _ => by
            simpa [fanBit, Circuit.mapWires] using (fanoutCircuit_resources c).1
        _ = n * (2 * c) := by simp
        _ = 2 * c * n := by ring
    have hLenBatches : Cbatches.length ≤ 2 * n * t := by
      have hrow : ∀ r k, (rowCirc r k).length ≤ if r.val * B + k.val < t then 2 * n else 0 := by
        intro r k; dsimp only [rowCirc]
        split_ifs with h
        · have hr := (rowParityCircuit_resources (A ⟨r.val * B + k.val, h⟩)).1
          have hw : rowWeight (A ⟨r.val * B + k.val, h⟩) ≤ n := by
            unfold rowWeight
            exact (Finset.card_filter_le _ _).trans (by simp)
          simpa [Circuit.mapWires] using hr.trans (by omega)
        · simp
      have hsum : Cbatches.length = ∑ r : Fin R, ∑ k : Fin B, (rowCirc r k).length := by
        dsimp only [Cbatches, batchCirc]
        rw [List.length_flatMap, ← Fin.sum_univ_def]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [List.length_flatMap, ← Fin.sum_univ_def]
      rw [hsum]
      have hle1 : ∑ r : Fin R, ∑ k : Fin B, (rowCirc r k).length ≤
          ∑ r : Fin R, ∑ k : Fin B, if r.val * B + k.val < t then 2 * n else 0 :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun k _ => hrow r k
      have hcnt : (∑ r : Fin R, ∑ k : Fin B, if r.val * B + k.val < t then 1 else 0) = t := by
        rw [← Finset.sum_product']
        have hcard : ((Finset.univ : Finset (Fin R × Fin B)).filter
            fun p => p.1.val * B + p.2.val < t).card = t := by
          refine Finset.card_bij (fun p hp => (⟨p.1.val * B + p.2.val,
              (Finset.mem_filter.mp hp).2⟩ : Fin t))
            (fun _ _ => Finset.mem_univ _) ?_ ?_ |>.trans (by simp)
          · intro p1 _ p2 _ heq
            have hv := congrArg Fin.val heq; dsimp at hv
            have h1lt := p1.2.isLt; have h2lt := p2.2.isLt
            have hq : p1.1.val = p2.1.val := by
              have hdiv1 : (p1.1.val * B + p1.2.val) / B = p1.1.val := by
                rw [mul_comm p1.1.val B, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt h1lt, add_zero]
              have hdiv2 : (p2.1.val * B + p2.2.val) / B = p2.1.val := by
                rw [mul_comm p2.1.val B, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt h2lt, add_zero]
              rw [← hdiv1, ← hdiv2, hv]
            exact Prod.ext (Fin.ext hq) (Fin.ext (by rw [hq] at hv; omega))
          · intro j _
            have hj := j.isLt
            have hdiv : j.val / B < R := by
              by_contra hge
              have : R * B ≤ (j.val / B) * B := Nat.mul_le_mul_right B (by omega)
              have := Nat.div_mul_le_self j.val B
              omega
            refine ⟨(⟨j.val / B, hdiv⟩, ⟨j.val % B, Nat.mod_lt _ (by omega)⟩), ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hdm := Nat.div_add_mod j.val B
              have hmul : j.val / B * B = B * (j.val / B) := mul_comm _ _
              omega
            · ext; dsimp
              have hdm := Nat.div_add_mod j.val B
              have hmul : j.val / B * B = B * (j.val / B) := mul_comm _ _
              omega
        simpa [Finset.sum_boole] using hcard
      have hmul : (∑ r : Fin R, ∑ k : Fin B, if r.val * B + k.val < t then 2 * n else 0) =
          (2 * n) * t := by
        conv_rhs => rw [← hcnt]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
      omega
    have hcn_le_nt : c * n ≤ n * t := by
      have : c ≤ t := by omega
      calc c * n ≤ t * n := Nat.mul_le_mul_right n this
        _ = n * t := mul_comm t n
    have ha1 : 6 * n * t = 6 * (n * t) := by ring
    have ha2 : 2 * n * t = 2 * (n * t) := by ring
    have ha3 : 2 * c * n = 2 * (c * n) := by ring
    simp only [C, List.length_append, List.length_reverse]
    omega
  · -- Depth bound.
    have hDepFan : circuitDepth Cfan ≤ 2 * Nat.clog 2 t + 1 := by
      refine circuitDepth_flatMap_le_of_pairwise_disjoint _ _ ?_ ?_
      · intro i _
        rw [circuitDepth_mapWires]
        have h1 := (fanoutCircuit_resources c).2
        have h2 : Nat.clog 2 c ≤ Nat.clog 2 t := Nat.clog_mono_right 2 (by omega)
        omega
      · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange n)
        intro i₁ i₂ _ _ hne
        rw [circuitsDisjoint_iff, Finset.disjoint_left]
        intro q hq1 hq2
        rcases Finset.mem_map.mp (circuitWires_mapWires_subset _ _ hq1) with ⟨a, _, ha⟩
        rcases Finset.mem_map.mp (circuitWires_mapWires_subset _ _ hq2) with ⟨b, _, hb⟩
        have heq := ha.trans hb.symm
        have hv := congrArg Fin.val heq
        dsimp only [eFan] at hv; rw [finEmb_apply, finEmb_apply] at hv
        have hi1 := i₁.isLt; have hi2 := i₂.isLt
        by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0 <;>
          simp only [ha0, hb0, ↓reduceDIte] at hv
        · exact hne (Fin.ext hv)
        · omega
        · omega
        · have hmod : ((a.val - 1) * n + i₁.val) % n = ((b.val - 1) * n + i₂.val) % n := by
            congr 1; omega
          rw [add_comm ((a.val - 1) * n), Nat.add_mul_mod_self_right,
            add_comm ((b.val - 1) * n), Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hi2] at hmod
          exact hne (Fin.ext hmod)
    have hDepBatch : ∀ r : Fin R, circuitDepth (batchCirc r) ≤ 2 * Nat.clog 2 n + 1 := fun r => by
      refine circuitDepth_flatMap_le_of_pairwise_disjoint _ _ ?_ ?_
      · intro k _; dsimp only [rowCirc]
        split_ifs with h
        · rw [circuitDepth_mapWires]
          have h1 := (rowParityCircuit_resources (A ⟨r.val * B + k.val, h⟩)).2
          have hw : rowWeight (A ⟨r.val * B + k.val, h⟩) ≤ n := by
            unfold rowWeight; exact (Finset.card_filter_le _ _).trans (by simp)
          have h2 : Nat.clog 2 (rowWeight (A ⟨r.val * B + k.val, h⟩)) ≤ Nat.clog 2 n :=
            Nat.clog_mono_right 2 hw
          omega
        · rw [circuitDepth_nil]; omega
      · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange B)
        intro k₁ k₂ _ _ hne
        rw [circuitsDisjoint_iff, Finset.disjoint_left]
        intro q hq1 hq2
        dsimp only [rowCirc] at hq1 hq2
        split_ifs at hq1 with h1
        swap; · exact absurd hq1 (by simp [mem_circuitWires])
        split_ifs at hq2 with h2
        swap; · exact absurd hq2 (by simp [mem_circuitWires])
        rcases Finset.mem_map.mp (circuitWires_mapWires_subset _ _ hq1) with ⟨p₁, _, hp1⟩
        rcases Finset.mem_map.mp (circuitWires_mapWires_subset _ _ hq2) with ⟨p₂, _, hp2⟩
        have hv := congrArg Fin.val (hp1.trans hp2.symm)
        dsimp only [eRow] at hv; rw [finEmb_apply, finEmb_apply] at hv
        have hp1lt := p₁.isLt; have hp2lt := p₂.isLt
        by_cases hlt1 : p₁.val < n <;> by_cases hlt2 : p₂.val < n <;>
          simp only [hlt1, hlt2, ↓reduceDIte] at hv
        · by_cases hk1 : k₁.val = 0 <;> by_cases hk2 : k₂.val = 0 <;>
            simp only [hk1, hk2, ↓reduceDIte] at hv
          · exact hne (Fin.ext (by omega))
          · omega
          · omega
          · have hqdiv : ((k₁.val - 1) * n + p₁.val) / n = ((k₂.val - 1) * n + p₂.val) / n := by
              congr 1; omega
            rw [mul_comm (k₁.val - 1) n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt1,
              add_zero, mul_comm (k₂.val - 1) n, Nat.mul_add_div (by omega),
              Nat.div_eq_of_lt hlt2, add_zero] at hqdiv
            exact hne (Fin.ext (by omega))
        · by_cases hk1 : k₁.val = 0 <;> simp only [hk1, ↓reduceDIte] at hv <;> omega
        · by_cases hk2 : k₂.val = 0 <;> simp only [hk2, ↓reduceDIte] at hv <;> omega
        · exact hne (Fin.ext (by omega))
    have hDepBatches : circuitDepth Cbatches ≤ R * (2 * Nat.clog 2 n + 1) := by
      have hd := circuitDepth_flatMap_le_sum (List.finRange R) batchCirc
      calc circuitDepth Cbatches
          ≤ ((List.finRange R).map fun r => circuitDepth (batchCirc r)).sum := hd
        _ = ∑ r : Fin R, circuitDepth (batchCirc r) := by rw [← Fin.sum_univ_def]
        _ ≤ ∑ _r : Fin R, (2 * Nat.clog 2 n + 1) := Finset.sum_le_sum fun r _ => hDepBatch r
        _ = R * (2 * Nat.clog 2 n + 1) := by simp
    have hDepRev : circuitDepth Cfan.reverse = circuitDepth Cfan :=
      circuitDepth_reverse Cfan (arity_pos_of_isOver_nct hOverFan)
    have hd1 := circuitDepth_append_le (Cfan ++ Cbatches) Cfan.reverse
    have hd2 := circuitDepth_append_le Cfan Cbatches
    dsimp only [C, R] at hd1 hd2 hDepBatches ⊢; omega

/-- **Lemma (`lem:hash_tradeoff`, `main.tex:393-400`)**:
For any linear map `h : 𝔽₂ⁿ → 𝔽₂ᵗ` (`n ≥ 2`, `t ≥ 1`) and any `m` clean ancillas, the Boolean
oracle `|x, y⟩ ↦ |x, y ⊕ h(x)⟩` (in particular `|x, 0⟩ ↦ |x, h(x)⟩`) can be implemented over
`nctGateSet` in `O(nt)` size and `O(nt log₂ n / (n + m) + log₂(nt))` depth. -/
theorem lem_hash_tradeoff :
    ∃ C_s C_d : ℝ, 0 < C_s ∧ 0 < C_d ∧
      ∀ (n t m : ℕ), 2 ≤ n → 1 ≤ t → ∀ A : Fin t → Fin n → Bool,
        ∃ C : Circuit (n + t + m),
          Circuit.IsOver nctGateSet C ∧
          ImplementsBooleanOracle (linearHash A) C ∧
          (C.length : ℝ) ≤ C_s * ((n : ℝ) * (t : ℝ)) ∧
          (circuitDepth C : ℝ) ≤
            C_d * (((n : ℝ) * (t : ℝ) * Real.logb 2 (n : ℝ)) / ((n : ℝ) + (m : ℝ)) +
              Real.logb 2 ((n : ℝ) * (t : ℝ))) := by
  refine ⟨6, 20, by norm_num, by norm_num, fun n t m hn ht A => ?_⟩
  obtain ⟨C, hOver, hImpl, hLen, hDep⟩ := exists_linearHash_circuit (by omega) ht A
  refine ⟨C, hOver, hImpl, ?_, ?_⟩
  · have hR : (C.length : ℝ) ≤ 6 * (n : ℝ) * (t : ℝ) := by exact_mod_cast hLen
    linarith
  · let B := min (m / n) (t - 1) + 1
    let R := (t + B - 1) / B
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]; norm_num; exact_mod_cast hn
    have hlognt_ge1 : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) * (t : ℝ)) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      norm_num
      have hnt : 2 ≤ n * t := by
        calc 2 ≤ n * 1 := by omega
          _ ≤ n * t := Nat.mul_le_mul_left n ht
      exact_mod_cast hnt
    have hclog_le : ∀ k : ℕ, 1 ≤ k → (Nat.clog 2 k : ℝ) ≤ Real.logb 2 (k : ℝ) + 1 := fun k hk => by
      by_cases hk1 : k = 1
      · subst hk1; simp
      · have hgt : 0 < Nat.clog 2 k := Nat.clog_pos (by omega) (by omega)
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
    have hclog_n : (Nat.clog 2 n : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
      linarith [hclog_le n (by omega)]
    have hclog_t : (Nat.clog 2 t : ℝ) ≤ Real.logb 2 ((n : ℝ) * (t : ℝ)) + 1 := by
      have h1 := hclog_le t ht
      have h2 : Real.logb 2 (t : ℝ) ≤ Real.logb 2 ((n : ℝ) * (t : ℝ)) := by
        refine Real.logb_le_logb_of_le (by norm_num) ht_pos ?_
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith
      linarith
    have hdepR : (circuitDepth C : ℝ) ≤
        4 * (Nat.clog 2 t : ℝ) + 2 + (R : ℝ) * (2 * (Nat.clog 2 n : ℝ) + 1) := by
      exact_mod_cast hDep
    have h2cn : 2 * (Nat.clog 2 n : ℝ) + 1 ≤ 5 * Real.logb 2 (n : ℝ) := by linarith
    have h4ct : 4 * (Nat.clog 2 t : ℝ) + 2 ≤ 10 * Real.logb 2 ((n : ℝ) * (t : ℝ)) := by linarith
    by_cases hfull : t - 1 ≤ m / n
    · have hBeq : B = t := by dsimp only [B]; omega
      have hReq : R = 1 := by
        dsimp only [R]; rw [hBeq]
        have : t + t - 1 = t * 1 + (t - 1) := by omega
        rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      have hlogn_le : Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((n : ℝ) * (t : ℝ)) := by
        refine Real.logb_le_logb_of_le (by norm_num) hn_pos ?_
        have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        nlinarith
      have hterm_nonneg :
          0 ≤ ((n : ℝ) * (t : ℝ) * Real.logb 2 (n : ℝ)) / ((n : ℝ) + (m : ℝ)) := by positivity
      rw [hReq, Nat.cast_one, one_mul] at hdepR
      linarith
    · have hBeq : B = m / n + 1 := by dsimp only [B]; omega
      have hB_pos : 0 < B := Nat.succ_pos _
      have hB_le_t : B ≤ t := by
        have h1 : min (m / n) (t - 1) ≤ t - 1 := min_le_right _ _
        dsimp only [B]; omega
      have hR_le_nat : R * B ≤ 2 * t := by
        have h1 : R ≤ t / B + 1 := by
          dsimp only [R]
          have hdm2 := Nat.div_add_mod t B
          have hlt2 : t % B < B := Nat.mod_lt _ hB_pos
          have hmul1 : B * ((t + B - 1) / B) ≤ t + B - 1 := Nat.mul_div_le _ _
          by_contra hgt
          have h2 : B * (t / B + 2) ≤ B * ((t + B - 1) / B) :=
            Nat.mul_le_mul_left B (by omega)
          have h3 : B * (t / B + 2) = B * (t / B) + 2 * B := by ring
          omega
        calc R * B ≤ (t / B + 1) * B := Nat.mul_le_mul_right B h1
          _ = (t / B) * B + B := by ring
          _ ≤ t + B := Nat.add_le_add_right (Nat.div_mul_le_self t B) B
          _ ≤ 2 * t := by omega
      have hB_lb : ((n : ℝ) + (m : ℝ)) ≤ 2 * (n : ℝ) * (B : ℝ) := by
        have hdiv : m < n * (m / n + 1) := by
          have h1 := Nat.div_add_mod m n
          have h2 := Nat.mod_lt m (by omega : 0 < n)
          nlinarith
        have h1 : n + m ≤ 2 * n * B := by rw [hBeq]; nlinarith
        exact_mod_cast h1
      have hR_le : (R : ℝ) ≤ 4 * ((n : ℝ) * (t : ℝ)) / ((n : ℝ) + (m : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hRB_R : (R : ℝ) * (B : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hR_le_nat
        have hB_posR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
        nlinarith [mul_le_mul_of_nonneg_left hB_lb (by positivity : (0 : ℝ) ≤ (R : ℝ))]
      have hprod : (R : ℝ) * (2 * (Nat.clog 2 n : ℝ) + 1) ≤
          20 * (((n : ℝ) * (t : ℝ) * Real.logb 2 (n : ℝ)) / ((n : ℝ) + (m : ℝ))) := by
        calc (R : ℝ) * (2 * (Nat.clog 2 n : ℝ) + 1)
            ≤ (4 * ((n : ℝ) * (t : ℝ)) / ((n : ℝ) + (m : ℝ))) * (5 * Real.logb 2 (n : ℝ)) :=
              mul_le_mul hR_le h2cn (by positivity) (by positivity)
          _ = 20 * (((n : ℝ) * (t : ℝ) * Real.logb 2 (n : ℝ)) / ((n : ℝ) + (m : ℝ))) := by ring
      linarith

end Papers.arxiv_2607_28402
