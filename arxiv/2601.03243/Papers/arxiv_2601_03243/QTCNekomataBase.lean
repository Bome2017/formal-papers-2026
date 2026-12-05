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

public import Papers.arxiv_2601_03243.AmplitudeAmp
public import Papers.arxiv_2601_03243.QTCFourier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Base Gadgets for Constant-Depth Polynomial-Size $\mathsf{QTC}$ Nekomatas

Helper circuits for the exact constant-depth polynomial-size $\mathsf{QTC}$ nekomata construction
(`arXiv:2601.03243`, Corollaries `cor:exact_qtc0` and `cor:qtc0_exact_intro`): small-`n` exact cat
states, circuit concatenation append evaluation, and the single-column middle-layer `QTC` gadget.

## Main results

* `Papers.arxiv_2601_03243.small_qtc_cat_nekomata`: exact cat-state preparation for small `n`.
* `Papers.arxiv_2601_03243.qtc_concat_append_eval`: evaluation law for appended circuit lists.
* `Papers.arxiv_2601_03243.qtc_middle_column`: single-column `QTC` middle-layer gadget.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Quantum Cslib.BitString Finset

/-- Exact cat state preparation on `n` qubits in `QACGateSet ⊆ QTCGateSet` with depth `≤ n + 1`
and gate count `≤ n + 1`, used for the base cases `n < 4`. -/
theorem small_qtc_cat_nekomata (n : ℕ) :
    ∃ U : LayeredCircuit (n + 1),
      U.IsOver QTCGateSet ∧ U.depth ≤ n + 1 ∧ U.gateCount ≤ n + 1 ∧
      IsNekomata n 1 (U.run (zeroStr (n + 1))) := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨LayeredCircuit.ofGate (placedH 0),
      LayeredCircuit.isOver_ofGate (QACGateSet_subset_QTCGateSet (placedH_mem_QACGateSet _)),
      by simp, by simp, ?_⟩
    rw [isNekomata_iff]
    refine ⟨ket (zeroStr 1), ket (oneStr 1), norm_ket _, norm_ket _, ?_⟩
    rw [LayeredCircuit.run_eq_eval_ket, LayeredCircuit.eval_ofGate, placedH_eval_ket]
    ext z
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      tensorState_apply, ket_apply, zeroStr_apply]
    have h0 : (splitBits (n := 0) (m := 1) z).1 = zeroStr 0 := funext fun i => Fin.elim0 i
    have h01 : zeroStr 0 = oneStr 0 := funext fun i => Fin.elim0 i
    have h0_iff : z = Function.update (zeroStr 1) 0 false ↔ (splitBits (n := 0) (m :=
      1) z).2 = zeroStr 1 := by
      constructor
      · rintro rfl; funext i; fin_cases i; simp
      · intro h; funext i; fin_cases i; simpa [splitBits_snd] using congrFun h 0
    have h1_iff : z = Function.update (zeroStr 1) 0 true ↔ (splitBits (n := 0) (m :=
      1) z).2 = oneStr 1 := by
      constructor
      · rintro rfl; funext i; fin_cases i; simp
      · intro h; funext i; fin_cases i; simpa [splitBits_snd] using congrFun h 0
    rw [h0, if_congr h0_iff rfl rfl, if_congr h1_iff rfl rfl]
    simp [h01]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    -- Apply `H` on qubit `0`, then `CNOT 0 j` for `j = 1, ..., n - 1`:
    let gH : LayeredCircuit (n + 1) := LayeredCircuit.ofGate (placedH ⟨0, by omega⟩)
    let cnots : List (LayeredCircuit (n + 1)) :=
      (List.finRange (n - 1)).map fun j =>
        LayeredCircuit.ofGate (placedCNOT ⟨0, by omega⟩ ⟨j.1 + 1, by omega⟩ (fun h => by
          have := congrArg Fin.val h; simp at this))
    let U : LayeredCircuit (n + 1) := gH.comp (LayeredCircuit.concat cnots)
    have hcnotsB : (LayeredCircuit.concat cnots).IsOver QTCGateSet :=
      LayeredCircuit.isOver_concat fun D hD => by
        rcases List.mem_map.mp hD with ⟨j, _, rfl⟩
        exact LayeredCircuit.isOver_ofGate
          (QACGateSet_subset_QTCGateSet (placedCNOT_mem_QACGateSet _ _ _))
    refine ⟨U,
      LayeredCircuit.isOver_comp
        (LayeredCircuit.isOver_ofGate (QACGateSet_subset_QTCGateSet (placedH_mem_QACGateSet _)))
        hcnotsB, ?_, ?_, ?_⟩
    · have hd : (LayeredCircuit.concat cnots).depth ≤ n - 1 := by
        rw [LayeredCircuit.depth_concat]
        have hmap : cnots.map LayeredCircuit.depth = (List.finRange (n - 1)).map fun _ => 1 := by
          dsimp only [cnots]; rw [List.map_map]
          exact List.map_congr_left fun _ _ => by simp
        rw [hmap]; simp
      simp only [U, gH, LayeredCircuit.depth_comp, LayeredCircuit.depth_ofGate]; omega
    · have hg : (LayeredCircuit.concat cnots).gateCount ≤ n - 1 := by
        rw [LayeredCircuit.gateCount_concat]
        have hmap : cnots.map LayeredCircuit.gateCount =
          (List.finRange (n - 1)).map fun _ => 1 := by
          dsimp only [cnots]; rw [List.map_map]
          exact List.map_congr_left fun _ _ => by simp
        rw [hmap]; simp
      simp only [U, gH, LayeredCircuit.gateCount_comp, LayeredCircuit.gateCount_ofGate]; omega
    · rw [isNekomata_iff]
      refine ⟨ket (zeroStr 1), ket (zeroStr 1), norm_ket _, norm_ket _, ?_⟩
      have hconcat_append : ∀ (A B : List (LayeredCircuit (n + 1))) (ψ : Qubits (n + 1)),
          (LayeredCircuit.concat (A ++ B)).eval ψ =
            (LayeredCircuit.concat B).eval ((LayeredCircuit.concat A).eval ψ) := by
        intro A B; induction A with
        | nil => intro ψ; simp
        | cons a A ih => intro ψ; simp [ih]
      have hstep : ∀ (b : Bool) (l : ℕ) (hl : l ≤ n - 1),
          (LayeredCircuit.concat (cnots.take l)).eval
            (ket (Function.update (zeroStr (n + 1)) ⟨0, by omega⟩ b)) =
          ket (fun q : Fin (n + 1) => if q.1 < l + 1 then b else false) := by
        intro b l hl
        induction l with
        | zero =>
          simp only [List.take_zero, LayeredCircuit.concat_nil, LayeredCircuit.eval_empty]
          congr 1; funext q
          by_cases hq : q = 0
          · subst hq; simp
          · have hge : ¬(q.1 < 0 + 1) := by
              have : q.1 ≠ 0 := fun h => hq (Fin.ext h); omega
            rw [show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from rfl, Function.update_of_ne hq,
              zeroStr_apply, ite_eq_right hge]
        | succ l ih =>
          have hlt : l < cnots.length := by simp [cnots]; omega
          rw [List.take_succ_eq_append_getElem hlt, hconcat_append, ih (by omega)]
          simp only [LayeredCircuit.concat_cons, LayeredCircuit.concat_nil,
            LayeredCircuit.eval_comp, LayeredCircuit.eval_empty]
          have hget : cnots[l]'hlt = LayeredCircuit.ofGate
              (placedCNOT ⟨0, by omega⟩ ⟨l + 1, by omega⟩ (fun h => by
                have := congrArg Fin.val h; simp at this)) := by
            simp [cnots]
          rw [hget, LayeredCircuit.eval_ofGate, placedCNOT_eval_ket]
          congr 1; funext q
          by_cases hq : q = ⟨l + 1, by omega⟩
          · subst hq; simp
          · rw [Function.update_of_ne hq]
            have hne : q.1 ≠ l + 1 := fun h => hq (Fin.ext h)
            by_cases h1 : q.1 < l + 1
            · simp [h1, show q.1 < l + 1 + 1 by omega]
            · simp [h1, show ¬(q.1 < l + 1 + 1) by omega]
      rw [LayeredCircuit.run_eq_eval_ket]
      dsimp only [U, gH]
      rw [LayeredCircuit.eval_comp, LayeredCircuit.eval_ofGate, placedH_eval_ket,
        zeroStr_apply, map_add, map_smul, map_smul]
      have h0 := hstep false (n - 1) le_rfl
      have h1 := hstep true (n - 1) le_rfl
      rw [List.take_of_length_le (by simp [cnots])] at h0 h1
      simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, one_mul, tensorState_ket]
      congr 2
      · congr 1; funext q
        by_cases hq : q.1 < n
        · have he : q = Fin.castAdd 1 ⟨q.1, hq⟩ := Fin.ext rfl
          rw [he, joinBits_castAdd]; simp [show q.1 < n - 1 + 1 by omega]
        · have he : q = Fin.natAdd n 0 := Fin.ext (by simp; omega)
          rw [he, joinBits_natAdd, zeroStr_apply]
          simp only [Fin.val_natAdd, Fin.val_zero, add_zero, show ¬(n < n - 1 + 1) by omega,
            ↓reduceIte]
      · congr 1; funext q
        by_cases hq : q.1 < n
        · have he : q = Fin.castAdd 1 ⟨q.1, hq⟩ := Fin.ext rfl
          rw [he, joinBits_castAdd]; simp [show q.1 < n - 1 + 1 by omega]
        · have he : q = Fin.natAdd n 0 := Fin.ext (by simp; omega)
          rw [he, joinBits_natAdd, zeroStr_apply]
          simp only [Fin.val_natAdd, Fin.val_zero, add_zero, show ¬(n < n - 1 + 1) by omega,
            ↓reduceIte]

/-- Helper: `concat (A ++ B)` evaluates sequentially. -/
theorem qtc_concat_append_eval {N : ℕ} (A B : List (LayeredCircuit N)) (ψ : Qubits N) :
    (LayeredCircuit.concat (A ++ B)).eval ψ =
      (LayeredCircuit.concat B).eval ((LayeredCircuit.concat A).eval ψ) := by
  induction A generalizing ψ with
  | nil => simp
  | cons a A ih => simp [ih]

/-- Single-column `QTC` gadget `Col = H^{⊗ 2m} · Phase(EX_m) · H^{⊗ 2m}` on `2m + 1` qubits:
depth `8`, gate count `4m + 6`, returning its single ancilla cleanly to `|0⟩` and preparing
`(1 - 2 q_m) |0^{2m}⟩ + ∑_{y ≠ 0} (-2 √q_m ⟨y | D⟩) |y⟩` on the first `2m` qubits. -/
theorem qtc_middle_column (m : ℕ) :
    ∃ Col : LayeredCircuit (2 * m + 1),
      Col.IsOver QTCGateSet ∧ Col.depth ≤ 8 ∧ Col.gateCount ≤ 4 * m + 6 ∧
      ∀ z : Fin (2 * m + 1) → Bool,
        (Col.run (zeroStr (2 * m + 1))).ofLp z =
          if z (Fin.last (2 * m)) = false then
            let y : BitString (2 * m) := (splitBits (n := 2 * m) (m := 1) z).1
            if y = zeroStr (2 * m) then
              ((1 - 2 * ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) : ℝ) : ℂ)
            else
              ((-2 / (4 : ℝ) ^ m *
                ∑ x ∈ Finset.univ.filter (fun x : BitString (2 * m) => weight x = m),
                  ∏ i : Fin (2 * m), if x i && y i then (-1 : ℝ) else 1 : ℝ) : ℂ)
          else 0 := by
  let N : ℕ := 2 * m
  let eH : Fin N ↪ Fin (N + 1) :=
    ⟨fun i => ⟨i.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let HL : LayeredCircuit (N + 1) := (hadamardAllLayer N).mapWires eH
  let gX : LayeredCircuit (N + 1) := LayeredCircuit.ofGate (placedNot (Fin.last N))
  let gH : LayeredCircuit (N + 1) := LayeredCircuit.ofGate (placedH (Fin.last N))
  let gTm : LayeredCircuit (N + 1) :=
    LayeredCircuit.ofGate ⟨N + 1, thresholdGate N m, Function.Embedding.refl _⟩
  let gTm1 : LayeredCircuit (N + 1) :=
    LayeredCircuit.ofGate ⟨N + 1, thresholdGate N (m + 1), Function.Embedding.refl _⟩
  let Col : LayeredCircuit (N + 1) :=
    ((((((HL.comp gX).comp gH).comp gTm).comp gTm1).comp gH).comp gX).comp HL
  have hColB : Col.IsOver QTCGateSet :=
    LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_comp
        (LayeredCircuit.isOver_comp
          (LayeredCircuit.isOver_comp
            (LayeredCircuit.isOver_comp
              (LayeredCircuit.isOver_comp
                (LayeredCircuit.isOver_comp
                  (LayeredCircuit.isOver_mapWires eH
                    (hadamardAllLayer_isOver QACGateSet_subset_QTCGateSet N))
                  (LayeredCircuit.isOver_ofGate
                    (QACGateSet_subset_QTCGateSet (placedNot_mem_QACGateSet _))))
                (LayeredCircuit.isOver_ofGate
                  (QACGateSet_subset_QTCGateSet (placedH_mem_QACGateSet _))))
              (LayeredCircuit.isOver_ofGate (threshold_mem_QTCGateSet N m)))
            (LayeredCircuit.isOver_ofGate (threshold_mem_QTCGateSet N (m + 1))))
          (LayeredCircuit.isOver_ofGate
            (QACGateSet_subset_QTCGateSet (placedH_mem_QACGateSet _))))
        (LayeredCircuit.isOver_ofGate
          (QACGateSet_subset_QTCGateSet (placedNot_mem_QACGateSet _))))
      (LayeredCircuit.isOver_mapWires eH
        (hadamardAllLayer_isOver QACGateSet_subset_QTCGateSet N))
  refine ⟨Col, hColB, ?_, ?_, ?_⟩
  · simp only [Col, HL, gX, gH, gTm, gTm1, LayeredCircuit.depth_comp, LayeredCircuit.depth_mapWires,
      LayeredCircuit.depth_ofGate, hadamardAllLayer_depth]
    omega
  · simp only [Col, HL, gX, gH, gTm, gTm1, LayeredCircuit.gateCount_comp,
      LayeredCircuit.gateCount_mapWires, LayeredCircuit.gateCount_ofGate,
      hadamardAllLayer_gateCount]
    dsimp only [N]; omega
  · -- Compute `Col |0^{N+1}⟩` step by step!
    have hHL_act : ∀ (u : BitString N) (b : Bool),
        HL.eval (ket (joinBits u (fun _ : Fin 1 => b))) =
          (((Real.sqrt 2 : ℂ) ^ N)⁻¹) •
            ∑ x : BitString N,
              (∏ i : Fin N, if u i && x i then (-1 : ℂ) else 1) •
                ket (joinBits x (fun _ : Fin 1 => b)) := by
      intro u b
      have hcomp : joinBits u (fun _ : Fin 1 => b) ∘ eH = u := funext fun i => by
        have he : eH i = Fin.castAdd 1 i := Fin.ext rfl
        rw [Function.comp_apply, he, joinBits_castAdd]
      have hk : ket (joinBits u (fun _ : Fin 1 => b)) =
          embedState eH (joinBits u (fun _ : Fin 1 => b)) (ket u) := by
        have hgl0 := glue_comp_of_agreeOff (AgreeOff.refl eH (joinBits u (fun _ : Fin 1 => b)))
        rw [hcomp] at hgl0
        rw [embedState_ket, hgl0]
      rw [hk]
      dsimp only [HL]
      rw [LayeredCircuit.eval_mapWires_embedState, embedState_eq_sum]
      have hgl : ∀ x : BitString N,
          glue eH x (joinBits u (fun _ : Fin 1 => b)) = joinBits x (fun _ : Fin 1 => b) := by
        intro x; funext q
        refine Fin.lastCases ?_ (fun i => ?_) q
        · have hnot : ∀ i : Fin N, eH i ≠ Fin.last N := fun i hi => by
            have := congrArg Fin.val hi; change i.1 = N at this; omega
          rw [glue_of_not eH _ _ hnot, show Fin.last N = Fin.natAdd N 0 from rfl,
            joinBits_natAdd, joinBits_natAdd]
        · have he : i.castSucc = eH i := Fin.ext rfl
          rw [he, glue_apply_emb, ← he, show i.castSucc = Fin.castAdd 1 i from rfl,
            joinBits_castAdd]
      simp_rw [hgl, hadamardAllLayer_eval_ket_apply]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [smul_smul, mul_comm]
      congr 1
      have hcomm : (∏ i : Fin N, if x i && u i then (-1 : ℂ) else 1) =
          ∏ i : Fin N, if u i && x i then (-1 : ℂ) else 1 :=
        Finset.prod_congr rfl fun i _ => by rw [Bool.and_comm]
      rw [hcomm, inv_pow]
    have hphase_act : ∀ x : BitString N,
        ((((((gX.comp gH).comp gTm).comp gTm1).comp gH).comp gX)).eval
            (ket (joinBits x (fun _ : Fin 1 => false))) =
          (if weight x = m then (-1 : ℂ) else 1) • ket (joinBits x (fun _ : Fin 1 => false)) := by
      intro x
      have hupd : ∀ (a b : Bool),
          Function.update (joinBits x (fun _ : Fin 1 => a)) (Fin.last N) b =
            joinBits x (fun _ : Fin 1 => b) := fun a b => by
        funext q
        refine Fin.lastCases ?_ (fun i => ?_) q
        · rw [Function.update_self, show Fin.last N = Fin.natAdd N 0 from rfl, joinBits_natAdd]
        · rw [Function.update_of_ne (Fin.castSucc_ne_last i),
            show i.castSucc = Fin.castAdd 1 i from rfl, joinBits_castAdd, joinBits_castAdd]
      have hlast : ∀ a : Bool, joinBits x (fun _ : Fin 1 => a) (Fin.last N) = a := fun a => by
        rw [show Fin.last N = Fin.natAdd N 0 from rfl, joinBits_natAdd]
      have hthr : ∀ (k : ℕ) (a : Bool),
          (LayeredCircuit.ofGate ⟨N + 1, thresholdGate N k, Function.Embedding.refl _⟩).eval
              (ket (joinBits x (fun _ : Fin 1 => a))) =
            ket (joinBits x (fun _ : Fin 1 => a ^^ Cslib.threshold N k x)) := fun k a => by
        rw [LayeredCircuit.eval_ofGate, placedThresholdGate_eval_ket]
        simp only [Function.Embedding.refl_apply, hlast, hupd]
        have hsub : (fun i : Fin N => joinBits x (fun _ : Fin 1 => a) i.castSucc) = x :=
          funext fun i => by rw [show i.castSucc = Fin.castAdd 1 i from rfl, joinBits_castAdd]
        rw [hsub]
      simp only [LayeredCircuit.eval_comp, gX, gH, gTm, gTm1, LayeredCircuit.eval_ofGate,
        placedNot_eval_ket, placedH_eval_ket, hlast, hupd, Bool.not_false, Bool.not_true,
        ↓reduceIte, map_add, map_smul, hthr]
      have hxor : (Cslib.threshold N m x ^^ Cslib.threshold N (m + 1) x) = decide (weight x =
        m) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Cslib.threshold_apply, decide_eq_true_eq]
        by_cases h1 : m ≤ weight x <;> by_cases h2 : m + 1 ≤ weight x <;> simp [h1, h2] <;> omega
      simp_rw [Bool.xor_assoc, hxor]
      have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      by_cases hwm : weight x = m
      · simp only [hwm, decide_true, Bool.false_xor, Bool.true_xor, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        simp only [neg_mul, mul_neg, hs2]
        module
      · simp only [hwm, decide_false, Bool.false_xor, Bool.true_xor, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        simp only [neg_mul, mul_neg, neg_neg, hs2]
        module
    have hrun : Col.run (zeroStr (N + 1)) =
        (((4 : ℂ) ^ m)⁻¹) •
          ∑ x : BitString N, (if weight x = m then (-1 : ℂ) else 1) •
            ∑ y : BitString N, (∏ i : Fin N, if x i && y i then (-1 : ℂ) else 1) •
              ket (joinBits y (fun _ : Fin 1 => false)) := by
      have hz : zeroStr (N + 1) = joinBits (zeroStr N) (fun _ : Fin 1 => false) := by
        funext q; refine Fin.lastCases ?_ (fun i => ?_) q
        · rw [zeroStr_apply, show Fin.last N = Fin.natAdd N 0 from rfl, joinBits_natAdd]
        · rw [zeroStr_apply, show i.castSucc = Fin.castAdd 1 i from rfl, joinBits_castAdd,
            zeroStr_apply]
      rw [LayeredCircuit.run_eq_eval_ket, hz]
      have hassoc : Col.eval (ket (joinBits (zeroStr N) (fun _ : Fin 1 => false))) =
          HL.eval ((((((gX.comp gH).comp gTm).comp gTm1).comp gH).comp gX).eval
            (HL.eval (ket (joinBits (zeroStr N) (fun _ : Fin 1 => false))))) := by
        simp [Col]
      rw [hassoc, hHL_act, map_smul, map_smul, map_sum, map_sum]
      have hinv4 : (((Real.sqrt 2 : ℂ) ^ N)⁻¹) * (((Real.sqrt 2 : ℂ) ^ N)⁻¹) = ((4 : ℂ) ^ m)⁻¹ := by
        rw [← mul_inv, ← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
        dsimp only [N]; rw [pow_mul]; norm_num
      have hstep1 : ∀ x : BitString N,
          HL.eval ((((((gX.comp gH).comp gTm).comp gTm1).comp gH).comp gX).eval
            ((∏ i : Fin N, if zeroStr N i && x i then (-1 : ℂ) else 1) •
              ket (joinBits x (fun _ : Fin 1 => false)))) =
          (((Real.sqrt 2 : ℂ) ^ N)⁻¹) •
            ((if weight x = m then (-1 : ℂ) else 1) •
              ∑ y : BitString N, (∏ i : Fin N, if x i && y i then (-1 : ℂ) else 1) •
                ket (joinBits y (fun _ : Fin 1 => false))) := by
        intro x
        simp only [zeroStr_apply, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Finset.prod_const_one, one_smul, hphase_act, map_smul, hHL_act]
        rw [smul_comm]
      simp_rw [hstep1, ← Finset.smul_sum, smul_smul, hinv4]
    intro z
    rw [hrun]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      ket_apply]
    by_cases hz : z (Fin.last N) = false
    · rw [ite_eq_left hz]
      let y : BitString N := (splitBits (n := N) (m := 1) z).1
      have hzj : z = joinBits y (fun _ : Fin 1 => false) := by
        funext q; refine Fin.lastCases ?_ (fun i => ?_) q
        · rw [hz, show Fin.last N = Fin.natAdd N 0 from rfl, joinBits_natAdd]
        · simp [y, show i.castSucc = Fin.castAdd 1 i from rfl]
      have hinner : ∀ x : BitString N,
          ∑ y' : BitString N,
            (∏ i : Fin N, if x i && y' i then (-1 : ℂ) else 1) *
              (if z = joinBits y' (fun _ : Fin 1 => false) then 1 else 0) =
          ∏ i : Fin N, if x i && y i then (-1 : ℂ) else 1 := by
        intro x
        rw [Finset.sum_eq_single y]
        · rw [ite_eq_left hzj, mul_one]
        · intro y' _ hy'
          have hne : z ≠ joinBits y' (fun _ : Fin 1 => false) := fun h => by
            apply hy'; funext i
            have := congrFun (hzj.symm.trans h) (Fin.castAdd 1 i)
            simpa only [joinBits_castAdd] using this.symm
          rw [ite_eq_right hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner]
      -- Split `(if weight x = m then -1 else 1) = 1 - 2 * (if weight x = m then 1 else 0)`:
      have hsplit_x : ∀ x : BitString N,
          (if weight x = m then (-1 : ℂ) else 1) *
            (∏ i : Fin N, if x i && y i then (-1 : ℂ) else 1) =
          (∏ i : Fin N, if x i && y i then (-1 : ℂ) else 1) -
            2 * (if weight x = m then ∏ i : Fin N, if x i && y i then (-1 : ℂ) else 1 else 0) := by
        intro x; by_cases hx : weight x = m <;> simp [hx]; ring
      simp_rw [hsplit_x, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
      have hwalsh_C : (∑ x : BitString N, ∏ i : Fin N, if x i && y i then (-1 : ℂ) else 1) =
          if y = zeroStr N then (4 : ℂ) ^ m else 0 := by
        have hR := sum_walsh_all y
        have hcast : (∑ x : BitString N, ∏ i : Fin N, if x i && y i then (-1 : ℂ) else 1) =
            ((∑ x : BitString N, ∏ i : Fin N, if y i && x i then (-1 : ℝ) else 1 : ℝ) : ℂ) := by
          push_cast
          refine Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun i _ => ?_
          rw [Bool.and_comm]; cases y i && x i <;> simp
        rw [hcast, hR]
        by_cases hy0 : y = zeroStr N
        · rw [ite_eq_left hy0, ite_eq_left hy0]; dsimp only [N]; rw [pow_mul]; push_cast; norm_num
        · rw [ite_eq_right hy0, ite_eq_right hy0, Complex.ofReal_zero]
      rw [hwalsh_C]
      have h4m_ne : (4 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      by_cases hy0 : y = zeroStr N
      · rw [ite_eq_left hy0, ite_eq_left hy0]
        have hcard : #(Finset.univ.filter fun x : BitString N => weight x = m) =
            Nat.choose (2 * m) m := by
          dsimp only [N]
          conv_rhs =>
            rw [← Fintype.card_fin (2 * m), ← Finset.card_univ,
              ← Finset.card_powersetCard m Finset.univ]
          refine Finset.card_bij (fun x _ => Finset.univ.filter fun i : Fin (2 * m) => x i = true)
            (fun x hx => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
              (Finset.mem_filter.mp hx).2⟩)
            (fun x₁ _ x₂ _ h => funext fun i => by
              have := Finset.ext_iff.mp h i; simp only [Finset.mem_filter, Finset.mem_univ,
                true_and] at this
              cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all)
            (fun T hT => ⟨fun i => decide (i ∈ T),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [weight]; have : (Finset.univ.filter fun i => decide (i ∈ T) = true) = T := by
                  ext i; simp
                rw [this]; exact (Finset.mem_powersetCard.mp hT).2⟩,
              by ext i; simp⟩)
        have hsum1 : (∑ x ∈ Finset.univ.filter (fun x : BitString N => weight x = m),
            ∏ i : Fin N, if x i && y i then (-1 : ℂ) else 1) = (Nat.choose (2 * m) m : ℂ) := by
          have he : ∀ x ∈ Finset.univ.filter (fun x : BitString N => weight x = m),
              (∏ i : Fin N, if x i && y i then (-1 : ℂ) else 1) = 1 := fun x _ => by
            rw [hy0]; simp
          rw [Finset.sum_congr rfl he, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
        rw [hsum1]; push_cast; field_simp [h4m_ne]
      · rw [ite_eq_right hy0, ite_eq_right hy0, zero_sub]
        have he : ∑ x ∈ Finset.univ.filter (fun x : BitString N => weight x = m),
            (∏ i : Fin N, if x i && y i then (-1 : ℂ) else 1) =
            ((∑ x ∈ Finset.univ.filter (fun x : BitString N => weight x = m),
              ∏ i : Fin N, if x i && y i then (-1 : ℝ) else 1 : ℝ) : ℂ) := by
          push_cast
          refine Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun i _ => ?_
          cases x i && y i <;> simp
        rw [he]
        dsimp only [N]
        push_cast
        ring
    · rw [ite_eq_right hz]
      have hzero : ∀ x : BitString N,
          (if weight x = m then (-1 : ℂ) else 1) *
            ∑ y : BitString N, (∏ i : Fin N, if x i && y i then (-1 : ℂ) else 1) *
              (if z = joinBits y (fun _ : Fin 1 => false) then 1 else 0) = 0 := fun x => by
        have hs0 : ∑ y : BitString N, (∏ i : Fin N, if x i && y i then (-1 : ℂ) else 1) *
            (if z = joinBits y (fun _ : Fin 1 => false) then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun y _ => ?_
          have hne : z ≠ joinBits y (fun _ : Fin 1 => false) := fun h => by
            apply hz; rw [h, show Fin.last N = Fin.natAdd N 0 from rfl, joinBits_natAdd]
          rw [ite_eq_right hne, mul_zero]
        rw [hs0, mul_zero]
      rw [Finset.sum_eq_zero fun x _ => hzero x, mul_zero]



end Papers.arxiv_2601_03243
