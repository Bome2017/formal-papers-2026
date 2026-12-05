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

public import Papers.arxiv_2602_11975.YatesTheorem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Mixed Rank–Circuit Complexity Bounds (`lem:rank_and_circuit`, `thm:circuit-and-rank`)

This module formalizes Lemma 6.1 and Theorem 1.5 (`C̃(U ⊗ T) ≤ R̃(T) · C̃(U)`).
-/

public section

namespace Papers.arxiv_2602_11975

open scoped BigOperators Topology
open Finset Filter

/-! ### Lemma 6.1 (`lem:rank_and_circuit`) and Theorem 1.5 (`thm:circuit-and-rank`) -/

/-- Lemma 6.1 (`lem:rank_and_circuit`): given `T : Tensor F X` with rank-`r` decomposition
`T = ∑_{a : Fin r} c a • rankOne (v a)` and per-mode linear DAGs `D_i` computing the entries
`∑ x : X i, v a i x * z^{(i)}_{y, x}` of `z^{(i)} · Λ^{(i)}`, we have
`C(U ⊗ T) ≤ r * (C(U) + 1) + ∑ i, D_i.size`
(hence also `≤ r * (C(U) + 1) + ∑ i, D_i.size + r * m * d`). -/
theorem lem_rank_and_circuit {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (U : Tensor F Y) {T : Tensor F X} {r : ℕ}
    (c : Fin r → F) (v : Fin r → ∀ i, X i → F)
    (hT : T = ∑ a : Fin r, c a • Tensor.rankOne (v a))
    (D : ∀ i : ι, ArithDAG F (Y i × X i))
    (out : ∀ i : ι, Y i → Fin r → Fin (D i).numGates)
    (hD : ∀ (i : ι) (y : Y i) (a : Fin r),
      (D i).evalGate (out i y a) =
        ∑ x : X i, MvPolynomial.C (v a i x) * MvPolynomial.X (y, x)) :
    circuitComplexity (U.kron T) ≤ r * (circuitComplexity U + 1) + ∑ i : ι, (D i).size := by
  classical
  -- Step 1: Combine the per-mode DAGs `D i` into one DAG `D_all` on `Σ i, Y i × X i`.
  have hall : ∀ S : Finset ι,
      ∃ (D_all : ArithDAG F (Σ i, Y i × X i))
        (out_all : ∀ i ∈ S, Y i → Fin r → Fin D_all.numGates),
        D_all.size = ∑ i ∈ S, (D i).size ∧
        ∀ (i : ι) (hi : i ∈ S) (y : Y i) (a : Fin r),
          D_all.evalGate (out_all i hi y a) =
            ∑ x : X i, MvPolynomial.C (v a i x) * MvPolynomial.X ⟨i, (y, x)⟩ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨⟨0, fun i => Fin.elim0 i⟩, fun _ hi _ _ => False.elim (Finset.notMem_empty _ hi),
        by simp [ArithDAG.size_eq_sum], fun _ hi _ _ => False.elim (Finset.notMem_empty _ hi)⟩
    | @insert k s hk ih =>
      obtain ⟨D_s, out_s, hsz_s, hev_s⟩ := ih
      let D_k' := (D k).mapVars (fun p : Y k × X k => (⟨k, p⟩ : Σ i, Y i × X i))
      let D_all := D_s.append D_k'
      refine ⟨D_all, fun i hi y a =>
        if hik : i = k then
          ⟨D_s.numGates + (out k (hik ▸ y) a).1,
            Nat.add_lt_add_left (out k (hik ▸ y) a).2 D_s.numGates⟩
        else
          have his : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hik
          ⟨(out_s i his y a).1, Nat.lt_add_right D_k'.numGates (out_s i his y a).2⟩, ?_, ?_⟩
      · rw [Finset.sum_insert hk, ArithDAG.size_append, ArithDAG.size_mapVars, hsz_s, add_comm]
      · intro i hi y a
        by_cases hik : i = k
        · subst hik
          simp only [↓reduceDIte]
          have happ := ArithDAG.evalGate_append_right D_s D_k' (out i y a)
          rw [happ, ArithDAG.evalGate_mapVars, hD i y a, map_sum]
          refine Finset.sum_congr rfl fun x _ => by simp
        · simp only [hik, ↓reduceDIte]
          have his : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hik
          have happ := ArithDAG.evalGate_append_left D_s D_k' (out_s i his y a)
          rw [happ, hev_s i his y a]
  obtain ⟨D_all, out_all, hDall_sz, hDall_ev⟩ := hall Finset.univ
  obtain ⟨C_U, hCU_eval, hCU_sz⟩ := exists_opt_arithCircuit U.toMvPolynomial
  -- Step 2: Attach `r` copies of `C_U` (redirecting inputs to `out_all i y a`) onto `D_all`,
  -- then 1 top `add` gate with weights `c a`!
  let n0 := D_all.numGates
  let mU := C_U.numGates
  let f : Fin r → (Σ i, Y i) → Fin n0 := fun a p => out_all p.1 (Finset.mem_univ p.1) p.2 a
  let red : Fin r → Fin mU → Fin (n0 + r * mU) := fun a k =>
    match C_U.gates k with
    | .input p => ⟨(f a p).1, Nat.lt_add_right (r * mU) (f a p).2⟩
    | _ => ⟨n0 + a.1 * mU + k.1, by
        have ha : a.1 + 1 ≤ r := a.2
        have hk : k.1 < mU := k.2
        nlinarith⟩
  let copyGate : ∀ (a : Fin r) (k : Fin mU), ArithGate F (Σ i, Y i × X i) (n0 + a.1 * mU + k.1) :=
    fun a k =>
      let redLt : Fin k.1 → Fin (n0 + a.1 * mU + k.1) := fun p =>
        match C_U.gates ⟨p.1, Nat.lt_trans p.2 k.2⟩ with
        | .input q => ⟨(f a q).1, Nat.lt_of_lt_of_le (f a q).2 (by omega)⟩
        | _ => ⟨n0 + a.1 * mU + p.1, by omega⟩
      match C_U.gates k with
      | .input _ => .const (0 : F)
      | .const x => .const x
      | .add ws => .add (ws.map fun p => (redLt p.1, p.2))
      | .mul ws => .mul (ws.map fun p => (redLt p.1, p.2))
  have hcopy_wc :
      ∀ (a : Fin r) (k : Fin mU), (copyGate a k).wireCount = (C_U.gates k).wireCount := by
    intro a k
    unfold copyGate
    cases C_U.gates k <;> simp
  let C : ArithCircuit F (Σ i, Y i × X i) :=
    { numGates := n0 + r * mU + 1
      gates := fun g =>
        if h1 : g.1 < n0 then
          D_all.gates ⟨g.1, h1⟩
        else if h2 : g.1 < n0 + r * mU then
          have hmU_pos : 0 < mU := Nat.pos_of_ne_zero fun hm0 => by
            have : r * mU = 0 := by rw [hm0, mul_zero]
            omega
          let a : Fin r := ⟨(g.1 - n0) / mU,
            Nat.div_lt_of_lt_mul (by have := Nat.mul_comm r mU; omega)⟩
          let k : Fin mU := ⟨(g.1 - n0) % mU, Nat.mod_lt _ hmU_pos⟩
          (copyGate a k).cast (by
            dsimp only [a, k]
            have hdm := Nat.div_add_mod (g.1 - n0) mU
            rw [mul_comm] at hdm
            omega)
        else
          .add ((Finset.univ : Finset (Fin r)).toList.map fun a =>
            (⟨(red a C_U.output).1, Nat.lt_of_lt_of_le (red a C_U.output).2 (by omega)⟩, c a))
      output := ⟨n0 + r * mU, Nat.lt_succ_self _⟩ }
  have hC_D : ∀ (j : ℕ) (hj : j < n0),
      C.evalGate ⟨j, Nat.lt_succ_of_lt (Nat.lt_add_right (r * mU) hj)⟩ =
        D_all.evalGate ⟨j, hj⟩ := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ihj =>
      intro hj
      have hgate : C.gates ⟨j, Nat.lt_succ_of_lt (Nat.lt_add_right (r * mU) hj)⟩ =
          D_all.gates ⟨j, hj⟩ := by simp [C, hj]
      cases hg : D_all.gates ⟨j, hj⟩ with
      | input x =>
        rw [ArithCircuit.evalGate_input _ _ (hgate.trans hg), ArithDAG.evalGate_input _ _ hg]
      | const x =>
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
  have hC_copy : ∀ (a : Fin r) (k : ℕ) (hk : k < mU),
      C.evalGate ⟨(red a ⟨k, hk⟩).1, Nat.lt_succ_of_lt (red a ⟨k, hk⟩).2⟩ =
        MvPolynomial.eval₂ MvPolynomial.C (fun p => D_all.evalGate (f a p))
          (C_U.evalGate ⟨k, hk⟩) := by
    intro a k
    induction k using Nat.strongRecOn with
    | ind k ihk =>
      intro hk
      let φ : MvPolynomial (Σ i, Y i) F →+* MvPolynomial (Σ i, Y i × X i) F :=
        MvPolynomial.eval₂Hom MvPolynomial.C (fun p => D_all.evalGate (f a p))
      change _ = φ (C_U.evalGate ⟨k, hk⟩)
      have hgate0 :
          C.gates ⟨n0 + a.1 * mU + k, by
            have ha : a.1 + 1 ≤ r := a.2
            have hlt : a.1 * mU + k < r * mU := by nlinarith
            dsimp [C]; omega⟩ = copyGate a ⟨k, hk⟩ := by
        have h1 : ¬ n0 + a.1 * mU + k < n0 := by omega
        have h2 : n0 + a.1 * mU + k < n0 + r * mU := by
          have ha : a.1 + 1 ≤ r := a.2; nlinarith
        simp only [C, h1, h2, ↓reduceDIte]
        have hmU_pos : 0 < mU := by omega
        have hsub : n0 + a.1 * mU + k - n0 = a.1 * mU + k := by omega
        have hdiv : (n0 + a.1 * mU + k - n0) / mU = a.1 := by
          rw [hsub, mul_comm a.1 mU, Nat.mul_add_div hmU_pos, Nat.div_eq_of_lt hk, add_zero]
        have hmod : (n0 + a.1 * mU + k - n0) % mU = k := by
          rw [hsub, mul_comm a.1 mU, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
        have hcast : ∀ (a' : Fin r) (k' : Fin mU) (_ : a' = a) (_ : k' = ⟨k, hk⟩)
            (hEq : n0 + a'.1 * mU + k'.1 = n0 + a.1 * mU + k),
            (copyGate a' k').cast hEq = copyGate a ⟨k, hk⟩ := by
          rintro _ _ rfl rfl _; rfl
        exact hcast _ _ (Fin.ext hdiv) (Fin.ext hmod) _
      cases hgk : C_U.gates ⟨k, hk⟩ with
      | input p =>
        rw [ArithCircuit.evalGate_input C_U _ hgk]
        simp only [red, hgk, φ, MvPolynomial.eval₂Hom_X']
        exact hC_D (f a p).1 (f a p).2
      | const x =>
        rw [ArithCircuit.evalGate_const C_U _ hgk]
        simp only [red, hgk, φ, MvPolynomial.eval₂Hom_C]
        simp only [copyGate, hgk] at hgate0
        exact ArithCircuit.evalGate_const C _ hgate0
      | add ws =>
        rw [ArithCircuit.evalGate_add C_U _ hgk]
        simp only [red, hgk]
        simp only [copyGate, hgk] at hgate0
        rw [ArithCircuit.evalGate_add C _ hgate0, map_list_sum, List.map_map, List.map_map]
        congr 1
        refine List.map_congr_left fun p _ => ?_
        simp only [Function.comp_apply, φ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_mul,
          MvPolynomial.eval₂_C]
        rw [← ihk p.1.1 p.1.2 (Nat.lt_trans p.1.2 hk)]
        congr 1
        refine congrArg C.evalGate (Fin.ext ?_)
        dsimp only [red]
        cases C_U.gates ⟨p.1.1, Nat.lt_trans p.1.2 hk⟩ <;> rfl
      | mul ws =>
        rw [ArithCircuit.evalGate_mul C_U _ hgk]
        simp only [red, hgk]
        simp only [copyGate, hgk] at hgate0
        rw [ArithCircuit.evalGate_mul C _ hgate0, map_list_prod, List.map_map, List.map_map]
        congr 1
        refine List.map_congr_left fun p _ => ?_
        simp only [Function.comp_apply, φ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_mul,
          MvPolynomial.eval₂_C]
        rw [← ihk p.1.1 p.1.2 (Nat.lt_trans p.1.2 hk)]
        congr 1
        refine congrArg C.evalGate (Fin.ext ?_)
        dsimp only [red]
        cases C_U.gates ⟨p.1.1, Nat.lt_trans p.1.2 hk⟩ <;> rfl
  have hC_eval : C.eval = (U.kron T).toMvPolynomial := by
    change C.evalGate ⟨n0 + r * mU, Nat.lt_succ_self _⟩ = _
    have h1 : ¬ n0 + r * mU < n0 := by omega
    have h2 : ¬ n0 + r * mU < n0 + r * mU := by omega
    have hg : C.gates ⟨n0 + r * mU, Nat.lt_succ_self _⟩ =
        .add ((Finset.univ : Finset (Fin r)).toList.map fun a => (red a C_U.output, c a)) := by
      simp only [C, h1, h2, ↓reduceDIte]
    rw [ArithCircuit.evalGate_add C _ hg, List.map_map]
    have hsumToList : ∀ g : Fin r → MvPolynomial (Σ i, Y i × X i) F,
        ((Finset.univ : Finset (Fin r)).toList.map g).sum = ∑ a : Fin r, g a := fun g => by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    dsimp only [Function.comp_def]
    rw [hsumToList]
    have hterm : ∀ a : Fin r,
        C.evalGate ⟨(red a C_U.output).1, Nat.lt_succ_of_lt (red a C_U.output).2⟩ =
        ∑ w : (∀ i : ι, Y i × X i),
          MvPolynomial.C (U (fun i => (w i).1) * ∏ i : ι, v a i (w i).2) *
            ∏ i : ι, MvPolynomial.X ⟨i, w i⟩ := by
      intro a
      rw [hC_copy a C_U.output.1 C_U.output.2, ← ArithCircuit.eval_eq_evalGate, hCU_eval,
        Tensor.toMvPolynomial_eq_sum, MvPolynomial.eval₂_sum]
      have htermU : ∀ y : (∀ i, Y i),
          MvPolynomial.eval₂ MvPolynomial.C (fun p => D_all.evalGate (f a p))
            (MvPolynomial.C (U y) * ∏ i : ι, MvPolynomial.X ⟨i, y i⟩) =
          ∑ x : (∀ i, X i),
            MvPolynomial.C (U y * ∏ i : ι, v a i (x i)) *
              ∏ i : ι, MvPolynomial.X ⟨i, (y i, x i)⟩ := by
        intro y
        simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_prod,
          MvPolynomial.eval₂_X, f, hDall_ev]
        rw [Fintype.prod_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.prod_mul_distrib, ← map_prod, ← mul_assoc, ← map_mul]
      simp_rw [htermU]
      rw [← Fintype.sum_prod_type']
      let eProd : ((∀ i, Y i) × (∀ i, X i)) ≃ (∀ i, Y i × X i) :=
        { toFun := fun p i => (p.1 i, p.2 i)
          invFun := fun w => (fun i => (w i).1, fun i => (w i).2)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      refine Fintype.sum_equiv eProd _ _ fun ⟨y, x⟩ => rfl
    simp_rw [hterm, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp only [Tensor.toMvPolynomial_eq_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_mul, ← map_sum]
    congr 2
    rw [Tensor.kron_apply, hT]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Tensor.rankOne_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hC_sz : C.size = r * (C_U.size + 1) + D_all.size := by
    change (∑ g : Fin ((n0 + r * mU) + 1), (C.gates g).wireCount) = _
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_add]
    have hp1 : (∑ j : Fin n0, (C.gates (Fin.castAdd (r * mU) j).castSucc).wireCount) =
        D_all.size := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [C, Fin.val_castSucc, Fin.val_castAdd, j.2, ↓reduceDIte, Fin.eta]
    have hp3 : (C.gates (Fin.last (n0 + r * mU))).wireCount = r := by
      have h1 : ¬ n0 + r * mU < n0 := by omega
      simp [C, h1]
    have hp2 : (∑ t : Fin (r * mU), (C.gates (Fin.natAdd n0 t).castSucc).wireCount) =
        r * C_U.size := by
      by_cases hmU0 : mU = 0
      · have h0 : r * mU = 0 := by rw [hmU0, mul_zero]
        have hC0 : C_U.size = 0 := by
          simp only [ArithCircuit.size_eq_sum]
          have : IsEmpty (Fin C_U.numGates) := by
            have : C_U.numGates = 0 := hmU0
            rw [this]; infer_instance
          simp
        rw [hC0, mul_zero]
        refine Finset.sum_eq_zero fun t _ => False.elim (by have := t.2; omega)
      · have hmU_pos : 0 < mU := Nat.pos_of_ne_zero hmU0
        let eRM : (Fin r × Fin mU) ≃ Fin (r * mU) := finProdFinEquiv
        refine (Fintype.sum_equiv eRM (fun ak : Fin r × Fin mU => (C_U.gates ak.2).wireCount)
          (fun t : Fin (r * mU) => (C.gates (Fin.natAdd n0 t).castSucc).wireCount)
          (fun ⟨a, k⟩ => ?_)).symm.trans ?_
        · have hval : (eRM (a, k)).1 = a.1 * mU + k.1 := by
            simp [eRM, finProdFinEquiv]; ring
          have h1 : ¬ n0 + (eRM (a, k)).1 < n0 := by omega
          have h2 : n0 + (eRM (a, k)).1 < n0 + r * mU := Nat.add_lt_add_left (eRM (a, k)).2 n0
          simp only [C, Fin.val_castSucc, Fin.val_natAdd, h1, h2, ↓reduceDIte,
            ArithGate.wireCount_cast, hcopy_wc]
          have hmod : (n0 + (eRM (a, k)).1 - n0) % mU = k.1 := by
            rw [Nat.add_sub_cancel_left, hval, mul_comm a.1 mU, Nat.mul_add_mod,
              Nat.mod_eq_of_lt k.2]
          exact (congrArg (fun x : Fin mU => (C_U.gates x).wireCount) (Fin.ext hmod)).symm
        · rw [Fintype.sum_prod_type]
          simp [ArithCircuit.size_eq_sum, Finset.sum_const, mU]
    rw [hp1, hp2, hp3]
    ring
  calc circuitComplexity (U.kron T)
      ≤ C.size := circuitComplexity_le_of_circuit C hC_eval
    _ = r * (C_U.size + 1) + D_all.size := hC_sz
    _ = r * (circuitComplexity U + 1) + ∑ i : ι, (D i).size := by rw [hCU_sz, hDall_sz]; rfl

/-- Theorem 1.5 (`thm:circuit-and-rank`, asymptotic form): for any `T : Tensor F X` and
`U : Tensor F Y` over a field with `|X i| ≤ R̃(T)` and `|Y i| ≤ C̃(U)` for all modes `i`
(in particular for any concise tensors with `d ≥ 2`), we have `C̃(U ⊗ T) ≤ R̃(T) · C̃(U)`. -/
theorem thm_circuit_and_rank_asymp {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    {T : Tensor F X} {U : Tensor F Y}
    (hT : ∀ i, (Fintype.card (X i) : ℝ) ≤ asympRank T)
    (hU : ∀ i, (Fintype.card (Y i) : ℝ) ≤ asympCircuit U)
    (hU1 : 1 ≤ asympCircuit U) :
    asympCircuit (U.kron T) ≤ asympRank T * asympCircuit U := by
  classical
  -- Fix `p ≥ 1` and `ε > 0`; prove `C̃(U ⊗ T) ≤ R(T^{⊗ p})^{1/p} * (C̃(U) + ε)`.
  have hpe : ∀ (p : ℕ) (_ : 1 ≤ p) (ε : ℝ) (_ : 0 < ε),
      asympCircuit (U.kron T) ≤
        (tensorRank (T.kronPow p) : ℝ) ^ (p : ℝ)⁻¹ * (asympCircuit U + ε) := by
    intro p hp ε hε
    let r₂ : ℕ := tensorRank (T.kronPow p)
    by_cases hr0 : r₂ = 0
    · have hTp0 : T.kronPow p = 0 := by
        have hle := hasRankLe_tensorRank (T.kronPow p)
        rw [show tensorRank (T.kronPow p) = 0 from hr0] at hle
        rcases hle with ⟨c, v, hEq⟩
        simpa using hEq
      have hT0 : T = 0 := eq_zero_of_kronPow_eq_zero hp hTp0
      have hUT0 : U.kron T = 0 := by funext idx; simp [Tensor.kron_apply, hT0]
      have hC0 : ∀ N : ℕ, 1 ≤ N → (circuitComplexity ((U.kron T).kronPow N) : ℝ) ≤ 0 := by
        intro N hN
        have hN0 : (U.kron T).kronPow N = 0 := by
          funext idx; rw [Tensor.kronPow_apply, hUT0]
          exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hN⟩) rfl
        have hcc0 : circuitComplexity ((U.kron T).kronPow N) = 0 := by
          refine Nat.eq_zero_of_le_zero ?_
          simpa [ArithCircuit.size_const] using
            circuitComplexity_le_of_circuit (T := (U.kron T).kronPow N) (ArithCircuit.const 0)
              (by rw [ArithCircuit.eval_const, hN0, Tensor.toMvPolynomial_zero, map_zero])
        simp [hcc0]
      have hle0 : asympCircuit (U.kron T) ≤ 0 :=
        limsup_rpow_inv_le_of_linear_mul_pow (C := 0) (D := 0) (M := 0)
          (fun _ => Nat.cast_nonneg _) le_rfl (fun N hN => by simpa using hC0 N hN)
      exact hle0.trans (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by linarith))
    · have hcard_le : ∀ i : ι, Fintype.card (Fin p → X i) ≤ r₂ := by
        intro i
        have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
        have h1 : (Fintype.card (X i) : ℝ) ≤ (r₂ : ℝ) ^ (p : ℝ)⁻¹ :=
          (hT i).trans (asympRank_le_rpow T (by omega))
        have h2 := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 hppos.le
        rw [← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ hppos.ne', Real.rpow_one,
          Real.rpow_natCast] at h2
        have : Fintype.card (X i) ^ p ≤ r₂ := by exact_mod_cast h2
        simpa using this
      have hltU : asympCircuit U < asympCircuit U + ε := by linarith
      have hevU := Filter.eventually_lt_of_limsup_lt hltU (isBoundedUnder_asympCircuit U)
      rw [Filter.eventually_atTop] at hevU
      rcases hevU with ⟨K, hK⟩
      let M_U : ℝ := asympCircuit U + ε
      have hMU1 : 1 ≤ M_U := by linarith
      let M_T : ℝ := (r₂ : ℝ) ^ (p : ℝ)⁻¹
      have hMT1 : 1 ≤ M_T := Real.one_le_rpow (by exact_mod_cast (Nat.pos_of_ne_zero hr0))
        (by positivity)
      let R_max : ℕ := (Finset.range p).sup (fun j => tensorRank (T.kronPow j)) + 1
      let X_max : ℕ := (Finset.range p).sup (fun j => ∑ i : ι, Fintype.card (Fin j → X i)) + 1
      let P_max : ℕ := (∑ i : ι, Fintype.card (Fin p → X i)) + 1
      let C_init : ℝ := (Finset.range (K + 1)).sup' ⟨0, by simp⟩
        (fun N => (circuitComplexity ((U.kron T).kronPow N) : ℝ)) + 1
      let C₀ : ℝ := (X_max : ℝ) * (P_max : ℝ)
      let D₀ : ℝ := max ((R_max : ℝ) * (2 + (X_max : ℝ))) C_init
      have hN : ∀ N : ℕ, 1 ≤ N →
          (circuitComplexity ((U.kron T).kronPow N) : ℝ) ≤
            (C₀ * (N : ℝ) + D₀) * (M_T * M_U) ^ N := by
        intro N hN1
        by_cases hNK : K ≤ N
        · let q : ℕ := N / p
          let j : ℕ := N % p
          have hdecomp : p * q + j = N := Nat.div_add_mod N p
          have hj : j < p := Nat.mod_lt N (by omega)
          -- `(U ⊗ T)^{⊗ N} ≅ U^{⊗ N} ⊗ (T^{⊗ j} ⊗ (T^{⊗ p})^{⊗ q})`.
          have hEqUT : circuitComplexity ((U.kron T).kronPow N) =
              circuitComplexity ((U.kronPow N).kron
                ((T.kronPow j).kron ((T.kronPow p).kronPow q))) := by
            have h1 : IsEquiv ((U.kron T).kronPow N) ((U.kronPow N).kron (T.kronPow N)) :=
              ⟨Equiv.refl ι, fun i =>
                { toFun := fun p t => (p.1 t, p.2 t)
                  invFun := fun g => (fun t => (g t).1, fun t => (g t).2)
                  left_inv := fun ⟨_, _⟩ => rfl
                  right_inv := fun _ => rfl },
                fun idx => by
                  simp only [Tensor.kronPow_apply, Tensor.kron_apply, Equiv.refl_apply,
                    Finset.prod_mul_distrib]
                  rfl⟩
            have h2 : IsEquiv ((U.kronPow N).kron (T.kronPow N))
                ((U.kronPow N).kron ((T.kronPow j).kron ((T.kronPow p).kronPow q))) := by
              let eIdx : (Fin j ⊕ (Fin q × Fin p)) ≃ Fin N :=
                { toFun := fun s => match s with
                    | .inl a => ⟨p * q + a.1, by omega⟩
                    | .inr (t, s') => ⟨t.1 * p + s'.1, by
                        have ht : t.1 + 1 ≤ q := t.2
                        have hs : s'.1 < p := s'.2
                        nlinarith⟩
                  invFun := fun k =>
                    if hk : k.1 < p * q then
                      .inr (⟨k.1 / p, Nat.div_lt_of_lt_mul (by have := Nat.mul_comm p q; omega)⟩,
                        ⟨k.1 % p, Nat.mod_lt _ (by omega)⟩)
                    else .inl ⟨k.1 - p * q, by omega⟩
                  left_inv := fun s => by
                    cases s with
                    | inl a => simp [show ¬ p * q + a.1 < p * q by omega]
                    | inr ts =>
                      rcases ts with ⟨t, s'⟩
                      have hlt : t.1 * p + s'.1 < p * q := by
                        have ht : t.1 + 1 ≤ q := t.2; nlinarith [s'.2]
                      simp only [hlt, ↓reduceDIte]
                      congr 1
                      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
                      · dsimp only
                        rw [mul_comm t.1 p, Nat.mul_add_div (by omega),
                          Nat.div_eq_of_lt s'.2, add_zero]
                      · dsimp only; rw [mul_comm t.1 p, Nat.mul_add_mod, Nat.mod_eq_of_lt s'.2]
                  right_inv := fun k => by
                    by_cases hk : k.1 < p * q
                    · simp only [hk, ↓reduceDIte]; ext; dsimp only
                      have h := Nat.div_add_mod k.1 p; linarith
                    · simp only [hk, ↓reduceDIte]; ext; dsimp only; omega }
              let fT : ∀ i : ι, ((Fin j → X i) × (Fin q → Fin p → X i)) ≃ (Fin N → X i) :=
                fun i =>
                  { toFun := fun pair k => match eIdx.symm k with
                      | .inl a => pair.1 a
                      | .inr (t, s') => pair.2 t s'
                    invFun := fun g =>
                      (fun a => g (eIdx (.inl a)), fun t s' => g (eIdx (.inr (t, s'))))
                    left_inv := fun ⟨_, _⟩ =>
                      Prod.ext (funext fun _ => by simp) (funext fun _ => funext fun _ => by simp)
                    right_inv := fun g => by
                      funext k
                      cases h : eIdx.symm k with
                      | inl a => simp [eIdx.symm_apply_eq.mp h]
                      | inr ts => simp [eIdx.symm_apply_eq.mp h] }
              refine ⟨Equiv.refl ι, fun i => Equiv.prodCongr (Equiv.refl _) (fT i), fun idx => ?_⟩
              simp only [Tensor.kron_apply, Tensor.kronPow_apply, Equiv.refl_apply,
                Equiv.prodCongr_symm,
                Equiv.refl_symm]
              congr 1
              refine (Fintype.prod_equiv eIdx (fun z => T (fun i => (idx i).2 (eIdx z)))
                (fun k => T (fun i => (idx i).2 k)) (fun _ => rfl)).symm.trans ?_
              rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
              rfl
            exact circuitComplexity_eq_of_isEquiv (h1.trans h2)
          -- Rank decomposition of `T^{⊗ j} ⊗ (T^{⊗ p})^{⊗ q}` of rank `r₁ * r₂^q`.
          let r₁ := tensorRank (T.kronPow j)
          obtain ⟨c₁, u₁, hTj⟩ := hasRankLe_tensorRank (T.kronPow j)
          obtain ⟨c₂, u₂, hTp⟩ := hasRankLe_tensorRank (T.kronPow p)
          let rTot := r₁ * r₂ ^ q
          let eR : (Fin r₁ × (Fin q → Fin r₂)) ≃ Fin rTot :=
            (Fintype.equivFin _).trans (finCongr (by simp [rTot]))
          let cTot : Fin rTot → F := fun a => c₁ (eR.symm a).1 * ∏ t : Fin q, c₂ ((eR.symm a).2 t)
          let vTot : Fin rTot → ∀ i : ι, (Fin j → X i) × (Fin q → Fin p → X i) → F :=
            fun a i px => u₁ (eR.symm a).1 i px.1 * ∏ t : Fin q, u₂ ((eR.symm a).2 t) i (px.2 t)
          have hTtot : (T.kronPow j).kron ((T.kronPow p).kronPow q) =
              ∑ a : Fin rTot, cTot a • Tensor.rankOne (vTot a) := by
            funext px
            have h1 : T.kronPow j (fun i => (px i).1) =
                ∑ a₁ : Fin r₁, c₁ a₁ * ∏ i : ι, u₁ a₁ i (px i).1 := by
              rw [hTj]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                Tensor.rankOne_apply]
              rfl
            have h2 : ∀ t : Fin q, T.kronPow p (fun i => (px i).2 t) =
                ∑ a₂ : Fin r₂, c₂ a₂ * ∏ i : ι, u₂ a₂ i ((px i).2 t) := by
              intro t; rw [hTp]
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Tensor.rankOne_apply]; rfl
            simp only [Tensor.kron_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Tensor.rankOne_apply, cTot, vTot]
            change T.kronPow j (fun i => (px i).1) *
                (∏ t : Fin q, T.kronPow p (fun i => (px i).2 t)) = _
            rw [h1]
            simp_rw [h2, Fintype.prod_sum]
            rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            rw [← Fintype.sum_prod_type']
            refine Fintype.sum_equiv eR _ _ fun ⟨a₁, a₂⟩ => ?_
            rw [Equiv.symm_apply_apply, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
              Finset.prod_comm]
            ring
          -- For each mode `i`, build a linear DAG across all `y : Fin N → Y i`.
          have hmodeDAG : ∀ i : ι,
              ∃ (Di : ArithDAG F ((Fin N → Y i) × ((Fin j → X i) × (Fin q → Fin p → X i))))
                (outi : (Fin N → Y i) → Fin rTot → Fin Di.numGates),
                Di.size ≤ Fintype.card (Fin N → Y i) *
                  (Fintype.card (Fin j → X i) * q * Fintype.card (Fin p → X i) * r₂ ^ q +
                    r₁ * r₂ ^ q * Fintype.card (Fin j → X i)) ∧
                ∀ (y : Fin N → Y i) (a : Fin rTot),
                  Di.evalGate (outi y a) =
                    ∑ px : (Fin j → X i) × (Fin q → Fin p → X i),
                      MvPolynomial.C (vTot a i px) * MvPolynomial.X (y, px) := by
            intro i
            have hrow : ∀ S : Finset (Fin N → Y i),
                ∃ (Ds : ArithDAG F ((Fin N → Y i) × ((Fin j → X i) × (Fin q → Fin p → X i))))
                  (outs : ∀ y ∈ S, Fin rTot → Fin Ds.numGates),
                  Ds.size ≤ S.card * (Fintype.card (Fin j → X i) * q * Fintype.card (Fin p → X i) *
                      r₂ ^ q + r₁ * r₂ ^ q * Fintype.card (Fin j → X i)) ∧
                  ∀ (y : Fin N → Y i) (hy : y ∈ S) (a : Fin rTot),
                    Ds.evalGate (outs y hy a) =
                      ∑ px : (Fin j → X i) × (Fin q → Fin p → X i),
                        MvPolynomial.C (vTot a i px) * MvPolynomial.X (y, px) := by
              intro S
              induction S using Finset.induction_on with
              | empty =>
                refine ⟨⟨0, fun k => Fin.elim0 k⟩,
                  fun _ hy _ => False.elim (Finset.notMem_empty _ hy),
                  by simp [ArithDAG.size_eq_sum],
                    fun _ hy _ => False.elim (Finset.notMem_empty _ hy)⟩
              | @insert y₀ s hy₀ ih =>
                obtain ⟨Ds, outs, hszs, hevs⟩ := ih
                obtain ⟨Dy, outy, hszy, hevy⟩ :=
                  exists_kron_yates_linear_dag (fun (a₁ : Fin r₁) (x₁ : Fin j → X i) => u₁ a₁ i x₁)
                    (fun (a₂ : Fin r₂) (x₂ : Fin p → X i) => u₂ a₂ i x₂) q
                let Dy' := Dy.mapVars (fun px => (y₀, px))
                let Dnew := Ds.append Dy'
                refine ⟨Dnew, fun y hy a =>
                  if hyy : y = y₀ then
                    ⟨Ds.numGates + (outy (eR.symm a)).1,
                      Nat.add_lt_add_left (outy (eR.symm a)).2 Ds.numGates⟩
                  else
                    have hys : y ∈ s := (Finset.mem_insert.mp hy).resolve_left hyy
                    ⟨(outs y hys a).1, Nat.lt_add_right Dy'.numGates (outs y hys a).2⟩, ?_, ?_⟩
                · rw [Finset.card_insert_of_notMem hy₀, Nat.succ_mul, ArithDAG.size_append,
                    ArithDAG.size_mapVars]
                  simp only [Fintype.card_fin] at hszy
                  have hmax : max (Fintype.card (Fin p → X i)) r₂ = r₂ := max_eq_right (hcard_le i)
                  rw [hmax] at hszy
                  exact Nat.add_le_add hszs hszy
                · intro y hy a
                  by_cases hyy : y = y₀
                  · subst hyy
                    simp only [↓reduceDIte]
                    have happ := ArithDAG.evalGate_append_right Ds Dy' (outy (eR.symm a))
                    rw [happ, ArithDAG.evalGate_mapVars, hevy, map_sum, Fintype.sum_prod_type]
                    refine Finset.sum_congr rfl fun x₁ _ => ?_
                    rw [map_sum]
                    refine Finset.sum_congr rfl fun x₂ _ => by simp [vTot]
                  · simp only [hyy, ↓reduceDIte]
                    have hys : y ∈ s := (Finset.mem_insert.mp hy).resolve_left hyy
                    have happ := ArithDAG.evalGate_append_left Ds Dy' (outs y hys a)
                    rw [happ, hevs y hys a]
            obtain ⟨Di, outi, hszi, hevi⟩ := hrow Finset.univ
            exact ⟨Di, fun y a => outi y (Finset.mem_univ y) a, hszi,
              fun y a => hevi y (Finset.mem_univ y) a⟩
          choose Dfam outFam hDsz hDev using hmodeDAG
          have hlem := lem_rank_and_circuit (U.kronPow N) cTot vTot hTtot Dfam outFam hDev
          rw [← hEqUT] at hlem
          -- Now bound all terms by `(C₀ * N + D₀) * (M_T * M_U)^N`.
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
          have hCU_le : (circuitComplexity (U.kronPow N) : ℝ) ≤ M_U ^ N := by
            have hlt_N := hK N hNK
            have := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlt_N.le hNpos.le
            rw [← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ hNpos.ne', Real.rpow_one,
              Real.rpow_natCast] at this
            exact this
          have hYi_le : ∀ i : ι, (Fintype.card (Fin N → Y i) : ℝ) ≤ M_U ^ N := fun i => by
            simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) ((hU i).trans (by linarith)) N
          have hr₂_pow : (r₂ : ℝ) ^ q ≤ M_T ^ N := by
            have hr1 : (1 : ℝ) ≤ (r₂ : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hr0)
            have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
            dsimp only [M_T]
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            refine Real.rpow_le_rpow_of_exponent_le hr1 ?_
            rw [inv_mul_eq_div, le_div_iff₀ hppos]
            have hleN : p * q ≤ N := by omega
            exact_mod_cast (mul_comm q p ▸ hleN)
          have hr₁_le : (r₁ : ℝ) ≤ (R_max : ℝ) := by
            exact_mod_cast (le_trans (Finset.le_sup (f := fun l => tensorRank (T.kronPow l))
              (Finset.mem_range.mpr hj)) (Nat.le_succ _))
          have hx₁_le : (∑ i : ι, (Fintype.card (Fin j → X i) : ℝ)) ≤ (X_max : ℝ) := by
            exact_mod_cast (le_trans (Finset.le_sup (f := fun l =>
              ∑ i : ι, Fintype.card (Fin l → X i)) (Finset.mem_range.mpr hj)) (Nat.le_succ _))
          have hq_le : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N p
          have hsum_D : (∑ i : ι, ((Dfam i).size : ℝ)) ≤
              ((X_max : ℝ) * (P_max : ℝ) * (N : ℝ) + (R_max : ℝ) * (X_max : ℝ)) *
                ((r₂ : ℝ) ^ q * M_U ^ N) := by
            calc (∑ i : ι, ((Dfam i).size : ℝ))
                ≤ ∑ i : ι, (Fintype.card (Fin N → Y i) : ℝ) *
                    ((Fintype.card (Fin j → X i) : ℝ) * (q : ℝ) *
                        (Fintype.card (Fin p → X i) : ℝ) * (r₂ : ℝ) ^ q +
                      (r₁ : ℝ) * (r₂ : ℝ) ^ q * (Fintype.card (Fin j → X i) : ℝ)) := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  exact_mod_cast hDsz i
              _ ≤ ∑ i : ι, M_U ^ N *
                    ((Fintype.card (Fin j → X i) : ℝ) * (q : ℝ) *
                        (Fintype.card (Fin p → X i) : ℝ) * (r₂ : ℝ) ^ q +
                      (r₁ : ℝ) * (r₂ : ℝ) ^ q * (Fintype.card (Fin j → X i) : ℝ)) :=
                  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hYi_le i) (by positivity)
              _ = ((∑ i : ι, (Fintype.card (Fin j → X i) : ℝ) * (Fintype.card (Fin p → X i) : ℝ)) *
                    (q : ℝ) + (r₁ : ℝ) * (∑ i : ι, (Fintype.card (Fin j → X i) : ℝ))) *
                    ((r₂ : ℝ) ^ q * M_U ^ N) := by
                  rw [← Finset.mul_sum, Finset.sum_add_distrib]
                  have hA : (∑ i : ι, (Fintype.card (Fin j → X i) : ℝ) * (q : ℝ) *
                      (Fintype.card (Fin p → X i) : ℝ) * (r₂ : ℝ) ^ q) =
                    (∑ i : ι, (Fintype.card (Fin j → X i) : ℝ) * (Fintype.card (Fin p → X i) : ℝ)) *
                      (q : ℝ) * (r₂ : ℝ) ^ q := by
                    rw [Finset.sum_mul, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun i _ => by ring
                  have hB : (∑ i : ι, (r₁ : ℝ) * (r₂ : ℝ) ^ q * (Fintype.card (Fin j → X i) : ℝ)) =
                    (r₁ : ℝ) * (∑ i : ι, (Fintype.card (Fin j → X i) : ℝ)) * (r₂ : ℝ) ^ q := by
                    rw [Finset.mul_sum, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun i _ => by ring
                  rw [hA, hB]; ring
              _ ≤ ((X_max : ℝ) * (P_max : ℝ) * (N : ℝ) + (R_max : ℝ) * (X_max : ℝ)) *
                    ((r₂ : ℝ) ^ q * M_U ^ N) := by
                  refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (by positivity)
                  · refine mul_le_mul ?_ hq_le (by positivity) (by positivity)
                    have hps : (∑ i : ι, (Fintype.card (Fin j → X i) : ℝ) *
                        (Fintype.card (Fin p → X i) : ℝ)) ≤
                      (∑ i : ι, (Fintype.card (Fin j → X i) : ℝ)) *
                        (∑ i : ι, (Fintype.card (Fin p → X i) : ℝ)) := by
                      rw [Finset.sum_mul]
                      refine Finset.sum_le_sum fun i _ =>
                        mul_le_mul_of_nonneg_left (Finset.single_le_sum
                          (f := fun k : ι => (Fintype.card (Fin p → X k) : ℝ))
                          (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)) (Nat.cast_nonneg _)
                    have hp_le : (∑ i : ι, (Fintype.card (Fin p → X i) : ℝ)) ≤ (P_max : ℝ) := by
                      dsimp only [P_max]; push_cast; linarith
                    exact hps.trans (mul_le_mul hx₁_le hp_le (by positivity) (by positivity))
                  · exact mul_le_mul hr₁_le hx₁_le (by positivity) (by positivity)
          have hlem_real : (circuitComplexity ((U.kron T).kronPow N) : ℝ) ≤
              (r₁ : ℝ) * (r₂ : ℝ) ^ q * ((circuitComplexity (U.kronPow N) : ℝ) + 1) +
                ∑ i : ι, ((Dfam i).size : ℝ) := by
            have : (rTot : ℝ) = (r₁ : ℝ) * (r₂ : ℝ) ^ q := by dsimp [rTot]; push_cast; rfl
            rw [← this]
            exact_mod_cast hlem
          have h1MU : (1 : ℝ) ≤ M_U ^ N := one_le_pow₀ hMU1
          have hpart1 : (r₁ : ℝ) * (r₂ : ℝ) ^ q * ((circuitComplexity (U.kronPow N) : ℝ) + 1) ≤
              2 * (R_max : ℝ) * ((r₂ : ℝ) ^ q * M_U ^ N) := by
            have hCU1 : (circuitComplexity (U.kronPow N) : ℝ) + 1 ≤ 2 * M_U ^ N := by linarith
            calc (r₁ : ℝ) * (r₂ : ℝ) ^ q * ((circuitComplexity (U.kronPow N) : ℝ) + 1)
                ≤ (R_max : ℝ) * (r₂ : ℝ) ^ q * (2 * M_U ^ N) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hr₁_le (by positivity)) hCU1
                    (by positivity) (by positivity)
              _ = 2 * (R_max : ℝ) * ((r₂ : ℝ) ^ q * M_U ^ N) := by ring
          have hpow_comb : (r₂ : ℝ) ^ q * M_U ^ N ≤ (M_T * M_U) ^ N := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right hr₂_pow (by positivity)
          have hD0_le : (R_max : ℝ) * (2 + (X_max : ℝ)) ≤ D₀ := le_max_left _ _
          calc (circuitComplexity ((U.kron T).kronPow N) : ℝ)
              ≤ 2 * (R_max : ℝ) * ((r₂ : ℝ) ^ q * M_U ^ N) +
                  ((X_max : ℝ) * (P_max : ℝ) * (N : ℝ) + (R_max : ℝ) * (X_max : ℝ)) *
                    ((r₂ : ℝ) ^ q * M_U ^ N) := hlem_real.trans (add_le_add hpart1 hsum_D)
            _ = (C₀ * (N : ℝ) + (R_max : ℝ) * (2 + (X_max : ℝ))) * ((r₂ : ℝ) ^ q * M_U ^ N) := by
                dsimp only [C₀]; ring
            _ ≤ (C₀ * (N : ℝ) + D₀) * (M_T * M_U) ^ N :=
                mul_le_mul (add_le_add_right hD0_le _) hpow_comb (by positivity) (by positivity)
        · have hNlt : N < K + 1 := by omega
          have hleC : (circuitComplexity ((U.kron T).kronPow N) : ℝ) ≤ C_init := by
            have := Finset.le_sup' (fun l => (circuitComplexity ((U.kron T).kronPow l) : ℝ))
              (Finset.mem_range.mpr hNlt)
            linarith
          have hpow1 : (1 : ℝ) ≤ (M_T * M_U) ^ N :=
            one_le_pow₀ (by nlinarith)
          have hD0 : C_init ≤ C₀ * (N : ℝ) + D₀ := by
            have hC0 : 0 ≤ C₀ * (N : ℝ) := by positivity
            have hleD : C_init ≤ D₀ := le_max_right _ _
            linarith
          calc (circuitComplexity ((U.kron T).kronPow N) : ℝ)
              ≤ C_init := hleC
            _ ≤ C₀ * (N : ℝ) + D₀ := hD0
            _ = (C₀ * (N : ℝ) + D₀) * 1 := (mul_one _).symm
            _ ≤ (C₀ * (N : ℝ) + D₀) * (M_T * M_U) ^ N :=
                mul_le_mul_of_nonneg_left hpow1 (by positivity)
      exact limsup_rpow_inv_le_of_linear_mul_pow (fun _ => Nat.cast_nonneg _) (by positivity) hN
  have hp_only : ∀ p : ℕ, 1 ≤ p →
      asympCircuit (U.kron T) ≤ (tensorRank (T.kronPow p) : ℝ) ^ (p : ℝ)⁻¹ * asympCircuit U := by
    intro p hp
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    let r₂ : ℝ := (tensorRank (T.kronPow p) : ℝ) ^ (p : ℝ)⁻¹
    let ε : ℝ := δ / (r₂ + 1)
    have hε : 0 < ε := div_pos hδ (by positivity)
    have h1 := hpe p hp ε hε
    have h2 : r₂ * ε ≤ δ := by
      dsimp only [ε]
      rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < r₂ + 1)]
      nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (tensorRank (T.kronPow p))) (p : ℝ)⁻¹]
    have h3 : r₂ * (asympCircuit U + ε) = r₂ * asympCircuit U + r₂ * ε := mul_add _ _ _
    linarith
  have hlim : Tendsto (fun p : ℕ => (tensorRank (T.kronPow p) : ℝ) ^ (p : ℝ)⁻¹ * asympCircuit U)
      Filter.atTop (𝓝 (asympRank T * asympCircuit U)) :=
    (tendsto_asympRank T).mul tendsto_const_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with p hp
  exact hp_only p hp

/-- Theorem 1.5 (`thm:circuit-and-rank`, uniform exponent form): given `T, U ∈ (F^n)^{⊗ d}` with
`n ≥ 2`, `1 ≤ ω(T)`, `1 ≤ η(U)`, `1 ≤ R̃(T)`, and `1 ≤ C̃(U)`, we have
`C̃(U ⊗ T) ≤ n ^ (ω(T) + η(U))`. -/
theorem thm_circuit_and_rank {F : Type*} [Field F] {d n : ℕ} (hn : 2 ≤ n)
    {T U : UniformTensor F d n}
    (hT1 : 1 ≤ asympRank T) (hU1 : 1 ≤ asympCircuit U)
    (hr : 1 ≤ rankExponent T) (hs : 1 ≤ circuitExponent U) :
    asympCircuit (U.kron T) ≤ (n : ℝ) ^ (rankExponent T + circuitExponent U) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hEqT := asympRank_eq_rpow_rankExponent hn T hT1
  have hEqU := asympCircuit_eq_rpow_circuitExponent hn U hU1
  have hcardT : ∀ i : Fin d, (Fintype.card (Fin n) : ℝ) ≤ asympRank T := fun _ => by
    rw [Fintype.card_fin, hEqT]
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1.le hr
  have hcardU : ∀ i : Fin d, (Fintype.card (Fin n) : ℝ) ≤ asympCircuit U := fun _ => by
    rw [Fintype.card_fin, hEqU]
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1.le hs
  calc asympCircuit (U.kron T)
      ≤ asympRank T * asympCircuit U := thm_circuit_and_rank_asymp hcardT hcardU hU1
    _ = (n : ℝ) ^ (rankExponent T) * (n : ℝ) ^ (circuitExponent U) := by rw [hEqT, hEqU]
    _ = (n : ℝ) ^ (rankExponent T + circuitExponent U) := (Real.rpow_add hn0 _ _).symm

end Papers.arxiv_2602_11975
