module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Radu Curticapean, Petteri
   Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang, "Beyond Bilinear Complexity: What
   Works and What Breaks with Many Modes?", arXiv:2602.11975, https://arxiv.org/abs/2602.11975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11975.YatesAndMixed

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Generalized Yates's Theorem (`thm:yates`)

This module constructs two-stage Kronecker-power Yates DAGs and proves the asymptotic
Yates inequality `C̃(T) ≤ R̃(T)` and `η(T) ≤ ω(T)` (`thm:yates`) for concise tensors.
-/

public section

namespace Papers.arxiv_2602_11975

open scoped BigOperators Topology
open Finset Filter

/-! ### Two-stage Kronecker-power Yates DAG and Theorem 2.1 (`thm:yates`) -/

/-- Two-stage Kronecker-power Yates DAG for one mode: given `L₁ : Y₁ → X₁ → F` and
`L₂ : Y₂ → X₂ → F`, constructs a DAG on `X₁ × (Fin q → X₂)` of size
`≤ |X₁| * q * |X₂| * (max |X₂| |Y₂|)^q + |Y₁| * |Y₂|^q * |X₁|` computing all tensor-product
linear forms indexed by `Y₁ × (Fin q → Y₂)`. -/
theorem exists_kron_yates_linear_dag {F X₁ X₂ Y₁ Y₂ : Type*} [CommSemiring F]
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (L₁ : Y₁ → X₁ → F) (L₂ : Y₂ → X₂ → F) (q : ℕ) :
    ∃ (D : ArithDAG F (X₁ × (Fin q → X₂))) (out : Y₁ × (Fin q → Y₂) → Fin D.numGates),
      D.size ≤ Fintype.card X₁ * q * Fintype.card X₂ *
          (max (Fintype.card X₂) (Fintype.card Y₂)) ^ q +
        Fintype.card Y₁ * Fintype.card Y₂ ^ q * Fintype.card X₁ ∧
      ∀ (y₁ : Y₁) (y₂ : Fin q → Y₂),
        D.evalGate (out (y₁, y₂)) =
          ∑ x₁ : X₁, ∑ x₂ : Fin q → X₂,
            MvPolynomial.C (L₁ y₁ x₁ * ∏ t : Fin q, L₂ (y₂ t) (x₂ t)) *
              MvPolynomial.X (x₁, x₂) := by
  classical
  have hstep1 : ∀ (S : Finset X₁),
      ∃ (D₁ : ArithDAG F (X₁ × (Fin q → X₂)))
        (g₁ : ∀ x₁ ∈ S, (Fin q → Y₂) → Fin D₁.numGates),
        D₁.size ≤ S.card * (q * Fintype.card X₂ *
            (max (Fintype.card X₂) (Fintype.card Y₂)) ^ q) ∧
        ∀ (x₁ : X₁) (hx₁ : x₁ ∈ S) (y₂ : Fin q → Y₂),
          D₁.evalGate (g₁ x₁ hx₁ y₂) =
            ∑ x₂ : Fin q → X₂,
              MvPolynomial.C (∏ t : Fin q, L₂ (y₂ t) (x₂ t)) * MvPolynomial.X (x₁, x₂) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨⟨0, fun i => Fin.elim0 i⟩, fun _ hx _ => False.elim (Finset.notMem_empty _ hx),
        by simp [ArithDAG.size_eq_sum], fun _ hx _ => False.elim (Finset.notMem_empty _ hx)⟩
    | @insert a s ha ih =>
      obtain ⟨D_s, g_s, hsz_s, hev_s⟩ := ih
      obtain ⟨D_a, out_a, hsz_a, hev_a⟩ := exists_yates_linear_dag L₂ q
      let D_a' := D_a.mapVars (fun x₂ : Fin q → X₂ => (a, x₂))
      let D₁ := D_s.append D_a'
      refine ⟨D₁, fun x₁ hx₁ y₂ =>
        if hxa : x₁ = a then
          ⟨D_s.numGates + (out_a y₂).1, Nat.add_lt_add_left (out_a y₂).2 D_s.numGates⟩
        else
          have hxs : x₁ ∈ s := (Finset.mem_insert.mp hx₁).resolve_left hxa
          ⟨(g_s x₁ hxs y₂).1, Nat.lt_add_right D_a'.numGates (g_s x₁ hxs y₂).2⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem ha, Nat.succ_mul, ArithDAG.size_append,
          ArithDAG.size_mapVars]
        exact Nat.add_le_add hsz_s hsz_a
      · intro x₁ hx₁ y₂
        by_cases hxa : x₁ = a
        · subst hxa
          simp only [↓reduceDIte]
          have happ : D₁.evalGate ⟨D_s.numGates + (out_a y₂).1,
              Nat.add_lt_add_left (out_a y₂).2 D_s.numGates⟩ = D_a'.evalGate (out_a y₂) :=
            ArithDAG.evalGate_append_right D_s D_a' (out_a y₂)
          rw [happ, ArithDAG.evalGate_mapVars, hev_a, map_sum]
          refine Finset.sum_congr rfl fun x₂ _ => by simp
        · simp only [hxa, ↓reduceDIte]
          have hxs : x₁ ∈ s := (Finset.mem_insert.mp hx₁).resolve_left hxa
          have happ : D₁.evalGate ⟨(g_s x₁ hxs y₂).1,
              Nat.lt_add_right D_a'.numGates (g_s x₁ hxs y₂).2⟩ = D_s.evalGate (g_s x₁ hxs y₂) :=
            ArithDAG.evalGate_append_left D_s D_a' (g_s x₁ hxs y₂)
          rw [happ, hev_s x₁ hxs y₂]
  obtain ⟨D₁, g₁, hsz₁, hev₁⟩ := hstep1 Finset.univ
  let outs := Y₁ × (Fin q → Y₂)
  let eOut := Fintype.equivFin outs
  let m := Fintype.card outs
  let D : ArithDAG F (X₁ × (Fin q → X₂)) :=
    { numGates := D₁.numGates + m
      gates := fun idx =>
        if hlt : idx.1 < D₁.numGates then
          D₁.gates ⟨idx.1, hlt⟩
        else
          let p := eOut.symm ⟨idx.1 - D₁.numGates, by omega⟩
          .add ((Finset.univ : Finset X₁).toList.map fun x₁ =>
            (⟨(g₁ x₁ (Finset.mem_univ x₁) p.2).1,
              Nat.lt_of_lt_of_le (g₁ x₁ (Finset.mem_univ x₁) p.2).2 (by omega)⟩,
             L₁ p.1 x₁)) }
  refine ⟨D, fun p => ⟨D₁.numGates + (eOut p).1, Nat.add_lt_add_left (eOut p).2 D₁.numGates⟩,
    ?_, ?_⟩
  · have hsz : D.size = D₁.size + m * Fintype.card X₁ := by
      change (∑ idx : Fin (D₁.numGates + m), (D.gates idx).wireCount) = _
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => by simp [D, j.2]
      · have hterm : ∀ j : Fin m,
            (D.gates (Fin.natAdd D₁.numGates j)).wireCount = Fintype.card X₁ := by
          intro j
          have hnot : ¬ D₁.numGates + j.1 < D₁.numGates := by omega
          simp [D, hnot]
        simp_rw [hterm]
        simp
    have hm : m = Fintype.card Y₁ * Fintype.card Y₂ ^ q := by
      simp [m, outs, Fintype.card_prod, Fintype.card_fin]
    rw [hsz, hm]
    have hsz₁' : D₁.size ≤ Fintype.card X₁ * q * Fintype.card X₂ *
        (max (Fintype.card X₂) (Fintype.card Y₂)) ^ q := by
      simpa [Finset.card_univ, mul_assoc] using hsz₁
    exact Nat.add_le_add_right hsz₁' _
  · have hprev_eq : ∀ (j : ℕ) (hj : j < D₁.numGates),
        D.evalGate ⟨j, Nat.lt_add_right m hj⟩ = D₁.evalGate ⟨j, hj⟩ := by
      intro j
      induction j using Nat.strongRecOn with
      | ind j ihj =>
        intro hj
        have hgate : D.gates ⟨j, Nat.lt_add_right m hj⟩ = D₁.gates ⟨j, hj⟩ := by simp [D, hj]
        cases hg : D₁.gates ⟨j, hj⟩ with
        | input x =>
          rw [ArithDAG.evalGate_input _ _ (hgate.trans hg), ArithDAG.evalGate_input _ _ hg]
        | const c =>
          rw [ArithDAG.evalGate_const _ _ (hgate.trans hg), ArithDAG.evalGate_const _ _ hg]
        | add ws =>
          rw [ArithDAG.evalGate_add _ _ (hgate.trans hg), ArithDAG.evalGate_add _ _ hg]
          congr 1
          refine List.map_congr_left fun p _ =>
            congrArg (MvPolynomial.C p.2 * ·) (ihj p.1.1 p.1.2 (Nat.lt_trans p.1.2 hj))
        | mul ws =>
          rw [ArithDAG.evalGate_mul _ _ (hgate.trans hg), ArithDAG.evalGate_mul _ _ hg]
          congr 1
          refine List.map_congr_left fun p _ =>
            congrArg (MvPolynomial.C p.2 * ·) (ihj p.1.1 p.1.2 (Nat.lt_trans p.1.2 hj))
    intro y₁ y₂
    let curIdx : Fin D.numGates :=
      ⟨D₁.numGates + (eOut (y₁, y₂)).1, Nat.add_lt_add_left (eOut (y₁, y₂)).2 D₁.numGates⟩
    have hnot : ¬ D₁.numGates + (eOut (y₁, y₂)).1 < D₁.numGates := by omega
    have hp : eOut.symm ⟨D₁.numGates + (eOut (y₁, y₂)).1 - D₁.numGates, by omega⟩ = (y₁, y₂) := by
      have : (⟨D₁.numGates + (eOut (y₁, y₂)).1 - D₁.numGates, by omega⟩ : Fin m) =
          eOut (y₁, y₂) := Fin.ext (Nat.add_sub_cancel_left _ _)
      rw [this, Equiv.symm_apply_apply]
    have hgateCur : D.gates curIdx =
        .add ((Finset.univ : Finset X₁).toList.map fun x₁ =>
          (⟨(g₁ x₁ (Finset.mem_univ x₁) y₂).1,
            Nat.lt_of_lt_of_le (g₁ x₁ (Finset.mem_univ x₁) y₂).2 (Nat.le_add_right _ _)⟩,
           L₁ y₁ x₁)) := by
      simp only [D, curIdx, hnot, ↓reduceDIte, hp]
    rw [ArithDAG.evalGate_add D curIdx hgateCur, List.map_map]
    have hsumToList : ∀ f : X₁ → MvPolynomial (X₁ × (Fin q → X₂)) F,
        ((Finset.univ : Finset X₁).toList.map f).sum = ∑ x₁ : X₁, f x₁ := fun f => by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    dsimp only [Function.comp_def]
    rw [hsumToList]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [hprev_eq _ (g₁ x₁ (Finset.mem_univ x₁) y₂).2, hev₁ x₁ (Finset.mem_univ x₁) y₂,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => by rw [← mul_assoc, ← map_mul]

/-- Multi-mode two-stage Yates circuit bound for `A ⊗ B^{⊗ q}` given `HasRankLe A r₁` and
`HasRankLe B r₂`. -/
theorem yates_kron_pow_bound {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X₁ X₂ : ι → Type*} [∀ i, Fintype (X₁ i)] [∀ i, Fintype (X₂ i)]
    {A : Tensor F X₁} {B : Tensor F X₂} {r₁ r₂ : ℕ}
    (hA : HasRankLe A r₁) (hB : HasRankLe B r₂) (q : ℕ) :
    circuitComplexity (A.kron (B.kronPow q)) ≤
      (∑ i : ι, (Fintype.card (X₁ i) * q * Fintype.card (X₂ i) *
          (max (Fintype.card (X₂ i)) r₂) ^ q +
        r₁ * r₂ ^ q * Fintype.card (X₁ i))) +
      (Fintype.card ι + 1) * (r₁ * r₂ ^ q) := by
  classical
  rcases hA with ⟨c₁, u, hAeq⟩
  rcases hB with ⟨c₂, v, hBeq⟩
  have hmodes : ∀ S : Finset ι,
      ∃ (D : ArithDAG F (Σ i, X₁ i × (Fin q → X₂ i)))
        (out : ∀ i ∈ S, Fin r₁ × (Fin q → Fin r₂) → Fin D.numGates),
        D.size ≤ ∑ i ∈ S, (Fintype.card (X₁ i) * q * Fintype.card (X₂ i) *
            (max (Fintype.card (X₂ i)) r₂) ^ q +
          r₁ * r₂ ^ q * Fintype.card (X₁ i)) ∧
        ∀ (i : ι) (hi : i ∈ S) (a : Fin r₁) (b : Fin q → Fin r₂),
          D.evalGate (out i hi (a, b)) =
            ∑ x₁ : X₁ i, ∑ x₂ : Fin q → X₂ i,
              MvPolynomial.C (u a i x₁ * ∏ t : Fin q, v (b t) i (x₂ t)) *
                MvPolynomial.X ⟨i, (x₁, x₂)⟩ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨⟨0, fun i => Fin.elim0 i⟩, fun _ hi _ => False.elim (Finset.notMem_empty _ hi),
        by simp [ArithDAG.size_eq_sum], fun _ hi _ _ => False.elim (Finset.notMem_empty _ hi)⟩
    | @insert k s hk ih =>
      obtain ⟨D_s, out_s, hsz_s, hev_s⟩ := ih
      obtain ⟨D_k, out_k, hsz_k, hev_k⟩ :=
        exists_kron_yates_linear_dag (fun (a : Fin r₁) (x₁ : X₁ k) => u a k x₁)
          (fun (b : Fin r₂) (x₂ : X₂ k) => v b k x₂) q
      let D_k' := D_k.mapVars
        (fun p : X₁ k × (Fin q → X₂ k) => (⟨k, p⟩ : Σ i, X₁ i × (Fin q → X₂ i)))
      let D := D_s.append D_k'
      refine ⟨D, fun i hi ab =>
        if hik : i = k then
          ⟨D_s.numGates + (out_k ab).1, Nat.add_lt_add_left (out_k ab).2 D_s.numGates⟩
        else
          have his : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hik
          ⟨(out_s i his ab).1, Nat.lt_add_right D_k'.numGates (out_s i his ab).2⟩, ?_, ?_⟩
      · rw [Finset.sum_insert hk, ArithDAG.size_append, ArithDAG.size_mapVars, add_comm]
        simp only [Fintype.card_fin] at hsz_k
        exact Nat.add_le_add hsz_k hsz_s
      · intro i hi a b
        by_cases hik : i = k
        · subst hik
          simp only [↓reduceDIte]
          have happ := ArithDAG.evalGate_append_right D_s D_k' (out_k (a, b))
          rw [happ, ArithDAG.evalGate_mapVars, hev_k, map_sum]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun x₂ _ => by simp
        · simp only [hik, ↓reduceDIte]
          have his : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hik
          have happ := ArithDAG.evalGate_append_left D_s D_k' (out_s i his (a, b))
          rw [happ, hev_s i his a b]
  obtain ⟨D, out, hDsz, hDev⟩ := hmodes Finset.univ
  let idxType := Fin r₁ × (Fin q → Fin r₂)
  let m := r₁ * r₂ ^ q
  let eIdx : idxType ≃ Fin m :=
    (Fintype.equivFin idxType).trans (finCongr (by simp [idxType, m]))
  let n0 := D.numGates
  let C : ArithCircuit F (Σ i, X₁ i × (Fin q → X₂ i)) :=
    { numGates := n0 + m + 1
      gates := fun g =>
        if h1 : g.1 < n0 then
          D.gates ⟨g.1, h1⟩
        else if h2 : g.1 < n0 + m then
          let ab : idxType := eIdx.symm ⟨g.1 - n0, by omega⟩
          .mul ((Finset.univ : Finset ι).toList.map fun i =>
            (⟨(out i (Finset.mem_univ i) ab).1,
              Nat.lt_of_lt_of_le (out i (Finset.mem_univ i) ab).2 (by omega)⟩, 1))
        else
          .add ((Finset.univ : Finset (Fin m)).toList.map fun j =>
            let ab : idxType := eIdx.symm j
            (⟨n0 + j.1, by omega⟩, c₁ ab.1 * ∏ t : Fin q, c₂ (ab.2 t)))
      output := ⟨n0 + m, Nat.lt_succ_self _⟩ }
  have hC_lt_n0 : ∀ (j : ℕ) (hj : j < n0),
      C.evalGate ⟨j, Nat.lt_succ_of_lt (Nat.lt_add_right m hj)⟩ = D.evalGate ⟨j, hj⟩ := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ihj =>
      intro hj
      have hgate : C.gates ⟨j, Nat.lt_succ_of_lt (Nat.lt_add_right m hj)⟩ = D.gates ⟨j, hj⟩ := by
        simp [C, hj]
      cases hg : D.gates ⟨j, hj⟩ with
      | input x =>
        rw [ArithCircuit.evalGate_input _ _ (hgate.trans hg), ArithDAG.evalGate_input _ _ hg]
      | const a =>
        rw [ArithCircuit.evalGate_const _ _ (hgate.trans hg), ArithDAG.evalGate_const _ _ hg]
      | add ws =>
        rw [ArithCircuit.evalGate_add _ _ (hgate.trans hg), ArithDAG.evalGate_add _ _ hg]
        congr 1
        refine List.map_congr_left fun p _ =>
          congrArg (MvPolynomial.C p.2 * ·) (ihj p.1.1 p.1.2 (Nat.lt_trans p.1.2 hj))
      | mul ws =>
        rw [ArithCircuit.evalGate_mul _ _ (hgate.trans hg), ArithDAG.evalGate_mul _ _ hg]
        congr 1
        refine List.map_congr_left fun p _ =>
          congrArg (MvPolynomial.C p.2 * ·) (ihj p.1.1 p.1.2 (Nat.lt_trans p.1.2 hj))
  have hC_prod : ∀ j : Fin m,
      C.evalGate ⟨n0 + j.1, Nat.lt_succ_of_lt (Nat.add_lt_add_left j.2 n0)⟩ =
        ∏ i : ι, D.evalGate (out i (Finset.mem_univ i) (eIdx.symm j)) := by
    intro j
    have h1 : ¬ n0 + j.1 < n0 := by omega
    have h2 : n0 + j.1 < n0 + m := by omega
    have hsub : (⟨n0 + j.1 - n0, by omega⟩ : Fin m) = j := Fin.ext (Nat.add_sub_cancel_left _ _)
    have hg : C.gates ⟨n0 + j.1, Nat.lt_succ_of_lt (Nat.add_lt_add_left j.2 n0)⟩ =
        .mul ((Finset.univ : Finset ι).toList.map fun i =>
          (⟨(out i (Finset.mem_univ i) (eIdx.symm j)).1,
            Nat.lt_of_lt_of_le (out i (Finset.mem_univ i) (eIdx.symm j)).2
              (Nat.le_add_right n0 j.1)⟩,
           (1 : F))) := by
      simp only [C, h1, h2, ↓reduceDIte, hsub]
    rw [ArithCircuit.evalGate_mul _ _ hg, List.map_map]
    have hprodToList : ∀ f : ι → MvPolynomial (Σ i, X₁ i × (Fin q → X₂ i)) F,
        ((Finset.univ : Finset ι).toList.map f).prod = ∏ i : ι, f i := fun f => by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    dsimp only [Function.comp_def]
    rw [hprodToList]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_one, one_mul, hC_lt_n0 _ (out i (Finset.mem_univ i) (eIdx.symm j)).2]
  have hC_eval : C.eval = (A.kron (B.kronPow q)).toMvPolynomial := by
    change C.evalGate ⟨n0 + m, Nat.lt_succ_self _⟩ = _
    have h1 : ¬ n0 + m < n0 := by omega
    have h2 : ¬ n0 + m < n0 + m := by omega
    have hg : C.gates ⟨n0 + m, Nat.lt_succ_self _⟩ =
        .add ((Finset.univ : Finset (Fin m)).toList.map fun j =>
          (⟨n0 + j.1, Nat.add_lt_add_left j.2 n0⟩,
            c₁ (eIdx.symm j).1 * ∏ t : Fin q, c₂ ((eIdx.symm j).2 t))) := by
      simp only [C, h1, h2, ↓reduceDIte]
    rw [ArithCircuit.evalGate_add _ _ hg, List.map_map]
    have hsumToList : ∀ f : Fin m → MvPolynomial (Σ i, X₁ i × (Fin q → X₂ i)) F,
        ((Finset.univ : Finset (Fin m)).toList.map f).sum = ∑ j : Fin m, f j := fun f => by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    dsimp only [Function.comp_def]
    rw [hsumToList]
    simp_rw [hC_prod]
    have hmode_sum : ∀ (j : Fin m) (i : ι),
        D.evalGate (out i (Finset.mem_univ i) (eIdx.symm j)) =
          ∑ p : X₁ i × (Fin q → X₂ i),
            MvPolynomial.C (u (eIdx.symm j).1 i p.1 *
              ∏ t : Fin q, v ((eIdx.symm j).2 t) i (p.2 t)) * MvPolynomial.X ⟨i, p⟩ := by
      intro j i
      rw [hDev i (Finset.mem_univ i) (eIdx.symm j).1 (eIdx.symm j).2, ← Fintype.sum_prod_type']
    simp_rw [hmode_sum]
    have hexpand : ∀ j : Fin m,
        (∏ i : ι, ∑ p : X₁ i × (Fin q → X₂ i),
          MvPolynomial.C (u (eIdx.symm j).1 i p.1 *
            ∏ t : Fin q, v ((eIdx.symm j).2 t) i (p.2 t)) *
            MvPolynomial.X (⟨i, p⟩ : Σ s, X₁ s × (Fin q → X₂ s))) =
        ∑ w : (∀ i : ι, X₁ i × (Fin q → X₂ i)),
          MvPolynomial.C ((∏ i : ι, u (eIdx.symm j).1 i (w i).1) *
            ∏ t : Fin q, ∏ i : ι, v ((eIdx.symm j).2 t) i ((w i).2 t)) *
            ∏ i : ι, MvPolynomial.X (⟨i, w i⟩ : Σ s, X₁ s × (Fin q → X₂ s)) := by
      intro j
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_mul_distrib, Finset.prod_comm]
    simp_rw [hexpand, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp only [Tensor.toMvPolynomial_eq_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_mul, ← map_sum]
    congr 2
    rw [Tensor.kron_apply, Tensor.kronPow_apply]
    have hAw : A (fun i => (w i).1) = ∑ a : Fin r₁, c₁ a * ∏ i : ι, u a i (w i).1 := by
      rw [hAeq]; simp [Finset.sum_apply, Tensor.rankOne_apply]
    have hBw : ∀ t : Fin q, B (fun i => (w i).2 t) =
        ∑ b : Fin r₂, c₂ b * ∏ i : ι, v b i ((w i).2 t) := by
      intro t; rw [hBeq]; simp [Finset.sum_apply, Tensor.rankOne_apply]
    rw [hAw]
    simp_rw [hBw, Fintype.prod_sum]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv eIdx _ _ fun ⟨a, b⟩ => ?_).symm
    rw [Equiv.symm_apply_apply, Finset.prod_mul_distrib]
    ring
  have hC_size : C.size = D.size + (Fintype.card ι + 1) * m := by
    change (∑ g : Fin ((n0 + m) + 1), (C.gates g).wireCount) = _
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_add]
    have hpart1 : (∑ i : Fin n0, (C.gates (Fin.castAdd m i).castSucc).wireCount) = D.size := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [C, Fin.val_castSucc, Fin.val_castAdd, i.2, ↓reduceDIte, Fin.eta]
    have hpart2 : (∑ j : Fin m, (C.gates (Fin.natAdd n0 j).castSucc).wireCount) =
        m * Fintype.card ι := by
      have ht : ∀ j : Fin m,
          (C.gates (Fin.natAdd n0 j).castSucc).wireCount = Fintype.card ι := by
        intro j
        have h1 : ¬ n0 + j.1 < n0 := by omega
        have h2 : n0 + j.1 < n0 + m := by omega
        simp [C, h1, h2]
      simp_rw [ht]; simp
    have hpart3 : (C.gates (Fin.last (n0 + m))).wireCount = m := by
      have h1 : ¬ n0 + m < n0 := by omega
      simp [C, h1]
    rw [hpart1, hpart2, hpart3]
    ring
  calc circuitComplexity (A.kron (B.kronPow q))
      ≤ C.size := circuitComplexity_le_of_circuit C hC_eval
    _ = D.size + (Fintype.card ι + 1) * m := hC_size
    _ ≤ _ := Nat.add_le_add_right hDsz _

/-- Equivalence `T^{⊗ (p * q + j)} ≅ T^{⊗ j} ⊗ (T^{⊗ p})^{⊗ q}`. -/
theorem isEquiv_kronPow_mul_add {F : Type*} [CommSemiring F] {ι : Type*}
    {X : ι → Type*} (T : Tensor F X) (p q j : ℕ) :
    IsEquiv (T.kronPow (p * q + j)) ((T.kronPow j).kron ((T.kronPow p).kronPow q)) := by
  let eIdx : (Fin j ⊕ (Fin q × Fin p)) ≃ Fin (p * q + j) :=
    { toFun := fun s => match s with
        | .inl a => ⟨p * q + a.1, by omega⟩
        | .inr (t, s') => ⟨t.1 * p + s'.1, by
            have ht : t.1 + 1 ≤ q := t.2
            have hs : s'.1 < p := s'.2
            nlinarith⟩
      invFun := fun k =>
        if hk : k.1 < p * q then
          have hp : 0 < p := Nat.pos_of_ne_zero fun hp0 => by
            have : p * q = 0 := by rw [hp0, zero_mul]
            omega
          .inr (⟨k.1 / p, Nat.div_lt_of_lt_mul (by have := Nat.mul_comm p q; omega)⟩,
            ⟨k.1 % p, Nat.mod_lt _ hp⟩)
        else
          .inl ⟨k.1 - p * q, by omega⟩
      left_inv := fun s => by
        cases s with
        | inl a =>
          have hnot : ¬ p * q + a.1 < p * q := by omega
          simp [hnot]
        | inr ts =>
          rcases ts with ⟨t, s'⟩
          have hp : 0 < p := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 s')
          have hlt : t.1 * p + s'.1 < p * q := by
            have ht : t.1 + 1 ≤ q := t.2
            nlinarith [s'.2]
          simp only [hlt, ↓reduceDIte]
          congr 1
          refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
          · dsimp only; rw [mul_comm t.1 p, Nat.mul_add_div hp, Nat.div_eq_of_lt s'.2, add_zero]
          · dsimp only; rw [mul_comm t.1 p, Nat.mul_add_mod, Nat.mod_eq_of_lt s'.2]
      right_inv := fun k => by
        by_cases hk : k.1 < p * q
        · simp only [hk, ↓reduceDIte]
          ext
          dsimp only
          have h := Nat.div_add_mod k.1 p
          linarith
        · simp only [hk, ↓reduceDIte]
          ext
          dsimp only
          omega }
  let fMode : ∀ i : ι, ((Fin j → X i) × (Fin q → Fin p → X i)) ≃ (Fin (p * q + j) → X i) :=
    fun i =>
      { toFun := fun pair k => match eIdx.symm k with
          | .inl a => pair.1 a
          | .inr (t, s') => pair.2 t s'
        invFun := fun g => (fun a => g (eIdx (.inl a)), fun t s' => g (eIdx (.inr (t, s'))))
        left_inv := fun ⟨g₁, g₂⟩ => by
          refine Prod.ext (funext fun a => by simp) (funext fun t => funext fun s' => by simp)
        right_inv := fun g => by
          funext k
          cases h : eIdx.symm k with
          | inl a =>
            have hk : k = eIdx (.inl a) := eIdx.symm_apply_eq.mp h
            simp [hk]
          | inr ts =>
            have hk : k = eIdx (.inr ts) := eIdx.symm_apply_eq.mp h
            simp [hk] }
  refine ⟨Equiv.refl ι, fMode, fun idx => ?_⟩
  simp only [Tensor.kronPow_apply, Tensor.kron_apply, Equiv.refl_apply]
  have hprod :
      (∏ k : Fin (p * q + j), T (fun i => idx i k)) =
      (∏ a : Fin j, T (fun i => idx i (eIdx (.inl a)))) *
      (∏ t : Fin q, ∏ s' : Fin p, T (fun i => idx i (eIdx (.inr (t, s'))))) := by
    refine (Fintype.prod_equiv eIdx (fun z => T (fun i => idx i (eIdx z)))
      (fun k => T (fun i => idx i k)) (fun _ => rfl)).symm.trans ?_
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
  exact hprod

/-- If `T.kronPow p = 0` for some `p ≥ 1` over a field, then `T = 0`. -/
theorem eq_zero_of_kronPow_eq_zero {F : Type*} [Field F] {ι : Type*}
    {X : ι → Type*} {T : Tensor F X} {p : ℕ} (_hp : 1 ≤ p) (h0 : T.kronPow p = 0) :
    T = 0 := by
  funext idx
  have hv := congrFun h0 (fun i _ => idx i)
  simp only [Tensor.kronPow_apply, Pi.zero_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hv
  exact eq_zero_of_pow_eq_zero hv

/-- Generalized Yates asymptotic inequality: for any concise tensor `T : Tensor F X` over a field,
`C̃(T) ≤ R̃(T)`. -/
theorem asympCircuit_le_asympRank_of_isConcise {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    {T : Tensor F X} (hT : T.IsConcise) :
    asympCircuit T ≤ asympRank T := by
  have hp_bound : ∀ p : ℕ, 1 ≤ p →
      asympCircuit T ≤ (tensorRank (T.kronPow p) : ℝ) ^ (p : ℝ)⁻¹ := by
    intro p hp
    let r₂ : ℕ := tensorRank (T.kronPow p)
    by_cases hr0 : r₂ = 0
    · have hTp0 : T.kronPow p = 0 := by
        have hle := hasRankLe_tensorRank (T.kronPow p)
        rw [show tensorRank (T.kronPow p) = 0 from hr0] at hle
        rcases hle with ⟨c, v, hEq⟩
        simpa using hEq
      have hT0 : T = 0 := eq_zero_of_kronPow_eq_zero hp hTp0
      have hC0 : ∀ N : ℕ, 1 ≤ N → (circuitComplexity (T.kronPow N) : ℝ) ≤ 0 := by
        intro N hN
        have hTN : T.kronPow N = 0 := by
          funext idx
          rw [Tensor.kronPow_apply, hT0]
          exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hN⟩) rfl
        have hcc0 : circuitComplexity (T.kronPow N) = 0 := by
          refine Nat.eq_zero_of_le_zero ?_
          simpa [ArithCircuit.size_const] using
            circuitComplexity_le_of_circuit (T := T.kronPow N) (ArithCircuit.const 0)
              (by rw [ArithCircuit.eval_const, hTN, Tensor.toMvPolynomial_zero, map_zero])
        simp [hcc0]
      have hle0 : asympCircuit T ≤ 0 :=
        limsup_rpow_inv_le_of_linear_mul_pow (C := 0) (D := 0) (M := 0)
          (fun _ => Nat.cast_nonneg _) le_rfl (fun N hN => by simpa using hC0 N hN)
      exact hle0.trans (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · have hcard_le : ∀ i : ι, Fintype.card (Fin p → X i) ≤ r₂ := fun i =>
        card_le_tensorRank_of_isConcise (hT.kronPow p) i
      let R_max : ℕ := (Finset.range p).sup (fun j => tensorRank (T.kronPow j)) + 1
      let X_max : ℕ := (Finset.range p).sup (fun j => ∑ i : ι, Fintype.card (Fin j → X i)) + 1
      let P_max : ℕ := (∑ i : ι, Fintype.card (Fin p → X i)) + 1
      let C₀ : ℝ := (X_max : ℝ) * (P_max : ℝ)
      let D₀ : ℝ := ((X_max : ℝ) + (Fintype.card ι : ℝ) + 1) * (R_max : ℝ)
      have hN : ∀ N : ℕ, 1 ≤ N →
          (circuitComplexity (T.kronPow N) : ℝ) ≤
            (C₀ * (N : ℝ) + D₀) * ((r₂ : ℝ) ^ (p : ℝ)⁻¹) ^ N := by
        intro N hN1
        let q : ℕ := N / p
        let j : ℕ := N % p
        have hdecomp : p * q + j = N := Nat.div_add_mod N p
        have hj : j < p := Nat.mod_lt N (by omega)
        have heq_cc : circuitComplexity (T.kronPow N) =
            circuitComplexity ((T.kronPow j).kron ((T.kronPow p).kronPow q)) := by
          rw [← hdecomp]
          exact circuitComplexity_eq_of_isEquiv (isEquiv_kronPow_mul_add T p q j)
        have hy := yates_kron_pow_bound (hasRankLe_tensorRank (T.kronPow j))
          (hasRankLe_tensorRank (T.kronPow p)) q
        rw [← heq_cc] at hy
        have hmax_eq : ∀ i : ι,
            max (Fintype.card (Fin p → X i)) (tensorRank (T.kronPow p)) = r₂ :=
          fun i => max_eq_right (hcard_le i)
        simp_rw [hmax_eq] at hy
        change circuitComplexity (T.kronPow N) ≤
          (∑ i : ι, (Fintype.card (Fin j → X i) * q * Fintype.card (Fin p → X i) * r₂ ^ q +
            tensorRank (T.kronPow j) * r₂ ^ q * Fintype.card (Fin j → X i))) +
          (Fintype.card ι + 1) * (tensorRank (T.kronPow j) * r₂ ^ q) at hy
        have hr₁_le : tensorRank (T.kronPow j) ≤ R_max :=
          le_trans
            (Finset.le_sup (f := fun l => tensorRank (T.kronPow l)) (Finset.mem_range.mpr hj))
            (Nat.le_succ _)
        have hx₁_le : (∑ i : ι, Fintype.card (Fin j → X i)) ≤ X_max :=
          le_trans (Finset.le_sup (f := fun l => ∑ i : ι, Fintype.card (Fin l → X i))
            (Finset.mem_range.mpr hj)) (Nat.le_succ _)
        have hq_le : q ≤ N := Nat.div_le_self N p
        have hsum_le :
            (∑ i : ι, (Fintype.card (Fin j → X i) * q * Fintype.card (Fin p → X i) * r₂ ^ q +
              tensorRank (T.kronPow j) * r₂ ^ q * Fintype.card (Fin j → X i))) ≤
            (X_max * P_max * N + X_max * R_max) * r₂ ^ q := by
          calc (∑ i : ι, (Fintype.card (Fin j → X i) * q * Fintype.card (Fin p → X i) * r₂ ^ q +
                tensorRank (T.kronPow j) * r₂ ^ q * Fintype.card (Fin j → X i)))
              = (∑ i : ι, Fintype.card (Fin j → X i) * Fintype.card (Fin p → X i)) * q * r₂ ^ q +
                (∑ i : ι, Fintype.card (Fin j → X i)) * tensorRank (T.kronPow j) * r₂ ^ q := by
                rw [Finset.sum_add_distrib]
                congr 1
                · rw [Finset.sum_mul, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => by ring
                · rw [Finset.sum_mul, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => by ring
            _ ≤ (X_max * P_max) * N * r₂ ^ q + X_max * R_max * r₂ ^ q := by
                refine Nat.add_le_add ?_ ?_
                · refine Nat.mul_le_mul_right _ (Nat.mul_le_mul ?_ hq_le)
                  have hprod_sum :
                      (∑ i : ι, Fintype.card (Fin j → X i) * Fintype.card (Fin p → X i)) ≤
                      (∑ i : ι, Fintype.card (Fin j → X i)) *
                        (∑ i : ι, Fintype.card (Fin p → X i)) := by
                    rw [Finset.sum_mul]
                    refine Finset.sum_le_sum fun i _ =>
                      Nat.mul_le_mul_left _ (Finset.single_le_sum
                        (f := fun l => Fintype.card (Fin p → X l))
                        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
                  exact hprod_sum.trans (Nat.mul_le_mul hx₁_le (Nat.le_succ _))
                · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hx₁_le hr₁_le)
            _ = (X_max * P_max * N + X_max * R_max) * r₂ ^ q := by ring
        have htot : circuitComplexity (T.kronPow N) ≤
            (X_max * P_max * N + (X_max + Fintype.card ι + 1) * R_max) * r₂ ^ q := by
          calc circuitComplexity (T.kronPow N)
              ≤ (X_max * P_max * N + X_max * R_max) * r₂ ^ q +
                  (Fintype.card ι + 1) * (tensorRank (T.kronPow j) * r₂ ^ q) :=
                hy.trans (Nat.add_le_add_right hsum_le _)
            _ ≤ (X_max * P_max * N + X_max * R_max) * r₂ ^ q +
                  (Fintype.card ι + 1) * (R_max * r₂ ^ q) :=
                Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr₁_le)) _
            _ = (X_max * P_max * N + (X_max + Fintype.card ι + 1) * R_max) * r₂ ^ q := by ring
        have hr₂_pow : (r₂ : ℝ) ^ q ≤ ((r₂ : ℝ) ^ (p : ℝ)⁻¹) ^ N := by
          have hr1 : (1 : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hr0)
          have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          refine Real.rpow_le_rpow_of_exponent_le hr1 ?_
          rw [inv_mul_eq_div, le_div_iff₀ hppos]
          have hleN : p * q ≤ N := by omega
          exact_mod_cast (mul_comm q p ▸ hleN)
        have hreal : (circuitComplexity (T.kronPow N) : ℝ) ≤
            (C₀ * (N : ℝ) + D₀) * (r₂ : ℝ) ^ q := by
          dsimp only [C₀, D₀]
          exact_mod_cast htot
        exact hreal.trans (mul_le_mul_of_nonneg_left hr₂_pow (by positivity))
      exact limsup_rpow_inv_le_of_linear_mul_pow (fun _ => Nat.cast_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _) hN
  refine ge_of_tendsto (tendsto_asympRank T) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with p hp
  exact hp_bound p hp

/-- Theorem 2.1 (`thm:yates`, Yates's algorithm): for `d ≥ 2`, `n ≥ 2`, and concise
`T ∈ (F^n)^{⊗ d}`, we have `η(T) ≤ ω(T)` and `C̃(T) ≤ R̃(T)`. -/
theorem thm_yates {F : Type*} [Field F] {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    {T : UniformTensor F d n} (hT : T.IsConcise) :
    circuitExponent T ≤ rankExponent T ∧ asympCircuit T ≤ asympRank T := by
  have hAC : asympCircuit T ≤ asympRank T := asympCircuit_le_asympRank_of_isConcise hT
  have h1C : (1 : ℝ) ≤ asympCircuit T := by
    have h0 : Fin d := ⟨0, by omega⟩
    have hc := card_le_asympCircuit_of_isConcise (by simpa using hd) hT h0
    simp only [Fintype.card_fin] at hc
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    exact this.trans hc
  have h1R : (1 : ℝ) ≤ asympRank T := h1C.trans hAC
  refine ⟨?_, hAC⟩
  have hEqC := asympCircuit_eq_rpow_circuitExponent hn T h1C
  have hEqR := asympRank_eq_rpow_rankExponent hn T h1R
  rw [hEqC, hEqR] at hAC
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  exact (Real.rpow_le_rpow_left_iff hn1).mp hAC

end Papers.arxiv_2602_11975
