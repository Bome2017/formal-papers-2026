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


public import Papers.arxiv_2601_03243.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Depth $\mathsf{QAC}$ Gadget Circuits

This module constructs the constant-depth $\mathsf{QAC}$ primitive circuits used throughout the
formalization of `arXiv:2601.03243`: full-register `NOT` and Hadamard layers, generalized `OR`,
multi-qubit controlled-`Z`, reflection about $|0^m\rangle$, two-qubit controlled-phase, the
two-qubit state-preparation unitary $Q$, and the $\{0^m, 1^m\}$ flag oracle.

## Main definitions

* `Papers.arxiv_2601_03243.notAllLayer`, `hadamardAllLayer`, `orCircuit`, `czCircuit`,
  `reflectZeroCircuit`, `ctrlPhaseCircuit`, `twoQubitPrepQ`, `flagAllEqCircuit`.

## Main results

* `Papers.arxiv_2601_03243.orCircuit_eval_ket`, `czCircuit_eval_ket`,
  `reflectZeroCircuit_eval_ket`, `ctrlPhaseCircuit_eval_ket`, `twoQubitPrepQ_run_zero`,
  `flagAllEqCircuit_eval_ket`.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Quantum Cslib.BitString Finset


/-! ### Constant-Depth `QAC` Gadget Circuits -/

/-- Apply `NOT` to all `n` qubits in depth `1`. -/
noncomputable def notAllLayer (n : ℕ) : LayeredCircuit n :=
  singleLayer (fun _ => Gate.not)

theorem notAllLayer_depth (n : ℕ) : (notAllLayer n).depth = 1 :=
  singleLayer_depth _

theorem notAllLayer_gateCount (n : ℕ) : (notAllLayer n).gateCount = n :=
  singleLayer_gateCount _

theorem notAllLayer_isOver {B : Set (Σ k, Gate k)} (hB : QACGateSet ⊆ B) (n : ℕ) :
    (notAllLayer n).IsOver B :=
  singleLayer_isOver _ fun _ => hB (single_mem_QACGateSet _)

theorem notAllLayer_eval_ket (n : ℕ) (x : Fin n → Bool) :
    (notAllLayer n).eval (ket x) = ket (fun i => !x i) := by
  ext y
  rw [notAllLayer, singleLayer_eval_ket_apply, ket_apply]
  have hval (i : Fin n) :
      (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y i) (fun _ => x i) =
        if y i = !x i then 1 else 0 := by
    simp only [Gate.not, Gate.ofInvolutive, Gate.ofPerm_apply]
    exact if_congr ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩ rfl rfl
  simp_rw [hval]
  by_cases h : y = fun i => !x i
  · subst h; simp
  · rw [ite_eq_right h]
    have hex : ∃ i, y i ≠ !x i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Apply `H` to all `n` qubits in depth `1`. -/
noncomputable def hadamardAllLayer (n : ℕ) : LayeredCircuit n :=
  singleLayer (fun _ => Gate.hadamard)

theorem hadamardAllLayer_depth (n : ℕ) : (hadamardAllLayer n).depth = 1 :=
  singleLayer_depth _

theorem hadamardAllLayer_gateCount (n : ℕ) : (hadamardAllLayer n).gateCount = n :=
  singleLayer_gateCount _

theorem hadamardAllLayer_isOver {B : Set (Σ k, Gate k)} (hB : QACGateSet ⊆ B) (n : ℕ) :
    (hadamardAllLayer n).IsOver B :=
  singleLayer_isOver _ fun _ => hB (single_mem_QACGateSet _)

theorem hadamardAllLayer_eval_ket_apply (n : ℕ) (x y : Fin n → Bool) :
    ((hadamardAllLayer n).eval (ket x)).ofLp y =
      (∏ i : Fin n, if y i && x i then (-1 : ℂ) else 1) * ((Real.sqrt 2 : ℂ)⁻¹) ^ n := by
  rw [hadamardAllLayer, singleLayer_eval_ket_apply]
  simp_rw [Gate.hadamard_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp

theorem hadamardAllLayer_involutive (n : ℕ) (ψ : Qubits n) :
    (hadamardAllLayer n).eval ((hadamardAllLayer n).eval ψ) = ψ :=
  singleLayer_eval_eval_of_mul_self _ (fun _ => Gate.hadamard_mul_self) ψ

/-- Constant-depth `QAC` circuit computing the `(n + 1)`-qubit `OR` gate `U_{OR_n}`. -/
noncomputable def orCircuit : (n : ℕ) → LayeredCircuit (n + 1)
  | 0 => LayeredCircuit.empty 1
  | n + 1 =>
    let notInputs : LayeredCircuit (n + 2) :=
      singleLayer (fun i => if i = Fin.last (n + 1) then 1 else Gate.not)
    let toff : LayeredCircuit (n + 2) :=
      LayeredCircuit.ofGate (placedGenToffoli (Function.Embedding.refl (Fin (n + 2))))
    ((notAllLayer (n + 2)).comp toff).comp notInputs

theorem orCircuit_depth_le (n : ℕ) : (orCircuit n).depth ≤ 3 := by
  match n with
  | 0 => simp [orCircuit]
  | n + 1 => simp [orCircuit, notAllLayer_depth, singleLayer_depth]

theorem orCircuit_gateCount_le (n : ℕ) : (orCircuit n).gateCount ≤ 2 * n + 3 := by
  match n with
  | 0 => simp [orCircuit]
  | n + 1 => simp [orCircuit, notAllLayer_gateCount, singleLayer_gateCount]; omega

theorem orCircuit_isOver {B : Set (Σ k, Gate k)} (hB : QACGateSet ⊆ B) (n : ℕ) :
    (orCircuit n).IsOver B := by
  match n with
  | 0 => exact LayeredCircuit.isOver_empty B
  | n + 1 =>
    exact LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_comp (notAllLayer_isOver hB (n + 2))
        (LayeredCircuit.isOver_ofGate (hB (placedGenToffoli_mem_QACGateSet (by omega) _))))
      (singleLayer_isOver _ fun _ => hB (single_mem_QACGateSet _))

theorem orCircuit_eval_ket (n : ℕ) (x : Fin (n + 1) → Bool) :
    (orCircuit n).eval (ket x) =
      ket (Function.update x (Fin.last n)
        (x (Fin.last n) ^^ decide (∃ i : Fin n, x i.castSucc = true))) := by
  match n with
  | 0 =>
    simp only [orCircuit, LayeredCircuit.eval_empty, IsEmpty.exists_iff, decide_false,
      Bool.xor_false]
    congr 1; funext i; fin_cases i; simp
  | n + 1 =>
    simp only [orCircuit, LayeredCircuit.eval_comp, notAllLayer_eval_ket,
      LayeredCircuit.eval_ofGate, placedGenToffoli_eval_ket, Function.Embedding.refl_apply]
    let z : Fin (n + 2) → Bool :=
      Function.update (fun i => !x i) (Fin.last (n + 1))
        ((!x (Fin.last (n + 1))) ^^ decide (∀ i : Fin (n + 1), (!x i.castSucc) = true))
    ext y
    rw [singleLayer_eval_ket_apply, ket_apply]
    have hval (i : Fin ((n + 1) + 1)) :
        ((if i = Fin.last (n + 1) then (1 : Gate 1) else Gate.not : Gate 1) :
          Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y i) (fun _ => z i) =
          if y i = (if i = Fin.last (n + 1) then z i else !z i) then 1 else 0 := by
      by_cases hi : i = Fin.last (n + 1)
      · have hg : (if i = Fin.last (n + 1) then (1 : Gate 1) else Gate.not) = 1 := ite_eq_left hi
        rw [hg, ite_eq_left hi]
        simp only [OneMemClass.coe_one, Matrix.one_apply]
        exact if_congr ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩ rfl rfl
      · have hg : (if i = Fin.last (n + 1) then (1 : Gate 1) else Gate.not) = Gate.not :=
          ite_eq_right hi
        rw [hg, ite_eq_right hi]
        simp only [Gate.not, Gate.ofInvolutive, Gate.ofPerm_apply]
        exact if_congr ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩ rfl rfl
    rw [Finset.prod_congr rfl fun i _ => hval i]
    have htarget : (fun i : Fin (n + 2) => if i = Fin.last (n + 1) then z i else !z i) =
        Function.update x (Fin.last (n + 1))
          (x (Fin.last (n + 1)) ^^ decide (∃ i : Fin (n + 1), x i.castSucc = true)) := by
      funext i
      by_cases hi : i = Fin.last (n + 1)
      · subst hi
        simp only [↓reduceIte, z, Function.update_self]
        have hdeM : decide (∀ j : Fin (n + 1), (!x j.castSucc) = true) =
            !decide (∃ j : Fin (n + 1), x j.castSucc = true) := by
          by_cases hex : ∃ j : Fin (n + 1), x j.castSucc = true
          · obtain ⟨j, hj⟩ := hex
            have hnot : ¬∀ j : Fin (n + 1), (!x j.castSucc) = true := fun h => by
              have := h j; simp [hj] at this
            rw [decide_eq_false hnot, decide_eq_true ⟨j, hj⟩]; rfl
          · have hall : ∀ j : Fin (n + 1), (!x j.castSucc) = true := fun j => by
              cases hxj : x j.castSucc with
              | false => rfl
              | true => exact absurd ⟨j, hxj⟩ hex
            simp [hex, hall]
        rw [hdeM]
        cases x (Fin.last (n + 1)) <;> cases decide (∃ j : Fin (n + 1), x j.castSucc = true) <;> rfl
      · simp only [hi, ↓reduceIte, z, Function.update_of_ne hi, Bool.not_not]
    rw [← htarget]
    by_cases h : y = fun i => if i = Fin.last (n + 1) then z i else !z i
    · subst h; simp
    · rw [ite_eq_right h]
      have hex : ∃ i, y i ≠ (if i = Fin.last (n + 1) then z i else !z i) := by
        by_contra hall; push Not at hall; exact h (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Constant-depth `QAC` circuit computing the `m`-qubit controlled-`Z` gate
`CZ_m : |x⟩ ↦ (-1)^{∧_i x_i} |x⟩` for `m ≥ 1`. -/
noncomputable def czCircuit : (m : ℕ) → LayeredCircuit m
  | 0 => LayeredCircuit.empty 0
  | 1 => LayeredCircuit.ofGate (placedZ 0)
  | m + 2 =>
    let hLast : LayeredCircuit (m + 2) := LayeredCircuit.ofGate (placedH (Fin.last (m + 1)))
    let toff : LayeredCircuit (m + 2) :=
      LayeredCircuit.ofGate (placedGenToffoli (Function.Embedding.refl (Fin (m + 2))))
    (hLast.comp toff).comp hLast

theorem czCircuit_depth_le (m : ℕ) : (czCircuit m).depth ≤ 3 := by
  match m with
  | 0 => simp [czCircuit]
  | 1 => simp [czCircuit]
  | m + 2 => simp [czCircuit]

theorem czCircuit_gateCount_le (m : ℕ) : (czCircuit m).gateCount ≤ 3 := by
  match m with
  | 0 => simp [czCircuit]
  | 1 => simp [czCircuit]
  | m + 2 => simp [czCircuit]

theorem czCircuit_isOver {B : Set (Σ k, Gate k)} (hB : QACGateSet ⊆ B) (m : ℕ) :
    (czCircuit m).IsOver B := by
  match m with
  | 0 => exact LayeredCircuit.isOver_empty B
  | 1 => exact LayeredCircuit.isOver_ofGate (hB (placedZ_mem_QACGateSet 0))
  | m + 2 =>
    exact LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_comp
        (LayeredCircuit.isOver_ofGate (hB (placedH_mem_QACGateSet (Fin.last (m + 1)))))
        (LayeredCircuit.isOver_ofGate (hB (placedGenToffoli_mem_QACGateSet (by omega) _))))
      (LayeredCircuit.isOver_ofGate (hB (placedH_mem_QACGateSet (Fin.last (m + 1)))))

theorem czCircuit_eval_ket {m : ℕ} (hm : 1 ≤ m) (x : Fin m → Bool) :
    (czCircuit m).eval (ket x) = (if ∀ i, x i = true then (-1 : ℂ) else 1) • ket x := by
  match m, hm with
  | 1, _ =>
    simp only [czCircuit, LayeredCircuit.eval_ofGate, placedZ_eval_ket, Fin.forall_fin_one]
  | m + 2, _ =>
    let t : Fin (m + 2) := Fin.last (m + 1)
    let x0 : Fin (m + 2) → Bool := Function.update x t false
    let x1 : Fin (m + 2) → Bool := Function.update x t true
    have hH : (placedH t).eval (ket x) =
        ((Real.sqrt 2 : ℂ)⁻¹) • ket x0 +
          ((if x t then (-1 : ℂ) else 1) * (Real.sqrt 2 : ℂ)⁻¹) • ket x1 :=
      placedH_eval_ket t x
    have htoff (b : Bool) :
        (placedGenToffoli (Function.Embedding.refl (Fin (m + 2)))).eval
            (ket (Function.update x t b)) =
          ket (Function.update x t
            (b ^^ decide (∀ i : Fin (m + 1), x i.castSucc = true))) := by
      rw [placedGenToffoli_eval_ket]
      congr 1
      funext j
      by_cases hj : j = t
      · subst hj
        dsimp only [t]
        simp only [Function.Embedding.refl_apply, Function.update_self]
        congr 1
        refine decide_eq_decide.mpr (forall_congr' fun i => ?_)
        have hne : i.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last i
        rw [Function.update_of_ne hne]
      · have hj' : j ≠ Fin.last (m + 1) := hj
        simp [Function.update_of_ne hj, Function.update_of_ne hj']
    simp only [czCircuit, LayeredCircuit.eval_comp, LayeredCircuit.eval_ofGate]
    rw [hH, map_add, map_smul, map_smul, htoff false, htoff true]
    by_cases hall : ∀ i : Fin (m + 1), x i.castSucc = true
    · have htr : decide (∀ i : Fin (m + 1), x i.castSucc = true) = true := decide_eq_true hall
      simp only [htr, Bool.false_xor, Bool.true_xor, Bool.not_true]
      have hfactor : ((Real.sqrt 2 : ℂ)⁻¹) • ket x1 +
            ((if x t then (-1 : ℂ) else 1) * (Real.sqrt 2 : ℂ)⁻¹) • ket x0 =
          (if x t then (-1 : ℂ) else 1) • ((placedH t).eval (ket x)) := by
        rw [hH, smul_add, smul_smul, smul_smul]
        cases x t <;> simp [add_comm]
      rw [hfactor, map_smul, placedH_eval_eval]
      have hiff : (∀ i : Fin (m + 2), x i = true) ↔ x t = true := by
        constructor
        · intro h; exact h t
        · intro hxt i
          refine Fin.lastCases hxt (fun j => hall j) i
      rw [if_congr hiff rfl rfl]
    · have hfl : decide (∀ i : Fin (m + 1), x i.castSucc = true) = false := decide_eq_false hall
      simp only [hfl, Bool.xor_false]
      rw [← hH, placedH_eval_eval]
      have hnot : ¬∀ i : Fin (m + 2), x i = true := fun h => hall fun i => h i.castSucc
      simp [hnot]

/-- Constant-depth `QAC` circuit implementing the reflection `I - 2 |0^m⟩⟨0^m|` on `m ≥ 1`
qubits (arXiv:2601.03243, Appendix A). -/
noncomputable def reflectZeroCircuit (m : ℕ) : LayeredCircuit m :=
  ((notAllLayer m).comp (czCircuit m)).comp (notAllLayer m)

theorem reflectZeroCircuit_depth_le (m : ℕ) : (reflectZeroCircuit m).depth ≤ 5 := by
  simp only [reflectZeroCircuit, LayeredCircuit.depth_comp, notAllLayer_depth]
  have := czCircuit_depth_le m; omega

theorem reflectZeroCircuit_gateCount_le (m : ℕ) : (reflectZeroCircuit m).gateCount ≤ 2 * m + 3 := by
  simp only [reflectZeroCircuit, LayeredCircuit.gateCount_comp, notAllLayer_gateCount]
  have := czCircuit_gateCount_le m; omega

theorem reflectZeroCircuit_isOver {B : Set (Σ k, Gate k)} (hB : QACGateSet ⊆ B) (m : ℕ) :
    (reflectZeroCircuit m).IsOver B :=
  LayeredCircuit.isOver_comp
    (LayeredCircuit.isOver_comp (notAllLayer_isOver hB m) (czCircuit_isOver hB m))
    (notAllLayer_isOver hB m)

theorem reflectZeroCircuit_eval_ket {m : ℕ} (hm : 1 ≤ m) (x : Fin m → Bool) :
    (reflectZeroCircuit m).eval (ket x) =
      (if x = zeroStr m then (-1 : ℂ) else 1) • ket x := by
  simp only [reflectZeroCircuit, LayeredCircuit.eval_comp, notAllLayer_eval_ket,
    czCircuit_eval_ket hm, map_smul]
  have hnot : (fun i : Fin m => !!x i) = x := funext fun i => Bool.not_not (x i)
  have hiff : (∀ i : Fin m, (!x i) = true) ↔ x = zeroStr m := by
    constructor
    · intro h; funext i; cases hxi : x i with
      | false => simp
      | true => have := h i; simp [hxi] at this
    · rintro rfl i; simp
  rw [hnot, if_congr hiff rfl rfl]

theorem reflectZeroCircuit_eval_of_zero {m : ℕ} (hm : 1 ≤ m) (ψ : Qubits m)
    (hψ : ψ.ofLp (zeroStr m) = 0) :
    (reflectZeroCircuit m).eval ψ = ψ := by
  have hexpand : ψ = ∑ x : Fin m → Bool, ψ.ofLp x • ket x := by
    ext y
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_lhs => rw [hexpand]
  rw [map_sum]
  conv_rhs => rw [hexpand]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, reflectZeroCircuit_eval_ket hm]
  by_cases hx : x = zeroStr m
  · subst hx; simp [hψ]
  · simp [hx]

/-- Constant-depth `QAC` circuit implementing the two-qubit controlled-phase gate
`|a, b⟩ ↦ e^{i θ (a ∧ b)} |a, b⟩`. -/
noncomputable def ctrlPhaseCircuit (θ : ℝ) : LayeredCircuit 2 :=
  let h01 : (0 : Fin 2) ≠ 1 := by decide
  let l1 : LayeredCircuit 2 := singleLayer (fun _ => phaseGate (θ / 2))
  let l2 : LayeredCircuit 2 := LayeredCircuit.ofGate (placedCNOT 0 1 h01)
  let l3 : LayeredCircuit 2 := LayeredCircuit.ofGate (placedSingle (phaseGate (-(θ / 2))) 1)
  ((l1.comp l2).comp l3).comp l2

theorem ctrlPhaseCircuit_depth (θ : ℝ) : (ctrlPhaseCircuit θ).depth = 4 := by
  simp [ctrlPhaseCircuit, singleLayer_depth]

theorem ctrlPhaseCircuit_gateCount (θ : ℝ) : (ctrlPhaseCircuit θ).gateCount = 5 := by
  simp [ctrlPhaseCircuit, singleLayer_gateCount]

theorem ctrlPhaseCircuit_isOver {B : Set (Σ k, Gate k)} (hB : QACGateSet ⊆ B) (θ : ℝ) :
    (ctrlPhaseCircuit θ).IsOver B :=
  LayeredCircuit.isOver_comp
    (LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_comp
        (singleLayer_isOver _ fun _ => hB (single_mem_QACGateSet _))
        (LayeredCircuit.isOver_ofGate (hB (placedCNOT_mem_QACGateSet _ _ _))))
      (LayeredCircuit.isOver_ofGate (hB (placedSingle_mem_QACGateSet _ _))))
    (LayeredCircuit.isOver_ofGate (hB (placedCNOT_mem_QACGateSet _ _ _)))

theorem ctrlPhaseCircuit_eval_ket (θ : ℝ) (x : Fin 2 → Bool) :
    (ctrlPhaseCircuit θ).eval (ket x) =
      (if x 0 && x 1 then Complex.exp (θ * Complex.I) else 1) • ket x := by
  have hl1 : (singleLayer (fun _ : Fin 2 => phaseGate (θ / 2))).eval (ket x) =
      ((if x 0 then Complex.exp ((θ / 2 : ℝ) * Complex.I) else 1) *
       (if x 1 then Complex.exp ((θ / 2 : ℝ) * Complex.I) else 1)) • ket x := by
    ext y
    rw [singleLayer_eval_ket_apply, Fin.prod_univ_two]
    simp only [phaseGate_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    by_cases hyx : y = x
    · subst hyx; simp
    · rw [ite_eq_right hyx]
      have hex : y 0 ≠ x 0 ∨ y 1 ≠ x 1 := by
        by_contra h; push Not at h; apply hyx
        funext i; fin_cases i
        · exact h.1
        · exact h.2
      rcases hex with h0 | h1
      · simp [h0]
      · simp [h1]
  simp only [ctrlPhaseCircuit, LayeredCircuit.eval_comp, LayeredCircuit.eval_ofGate]
  rw [hl1, map_smul, map_smul, map_smul, placedCNOT_eval_ket, placedPhase_eval_ket,
    map_smul, placedCNOT_eval_ket, smul_smul]
  have hback : Function.update (Function.update x 1 (x 1 ^^ x 0)) 1
      (Function.update x 1 (x 1 ^^ x 0) 1 ^^ Function.update x 1 (x 1 ^^ x 0) 0) = x := by
    funext i; fin_cases i <;> simp [Function.update]
  rw [hback]
  congr 1
  have hadd : Complex.exp (Complex.I * ((θ : ℂ) / 2)) *
      Complex.exp (Complex.I * ((θ : ℂ) / 2)) = Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hsub : Complex.exp (Complex.I * ((θ : ℂ) / 2)) *
      Complex.exp (-(Complex.I * ((θ : ℂ) / 2))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  simp only [Function.update_self]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [mul_comm, hadd, hsub]

/-- Depth-6 `QAC` circuit on `2` qubits preparing
`p |00⟩ + q |11⟩ + √(1 - p^2 - q^2) |01⟩` from `|00⟩` for any `p^2 + q^2 ≤ 1`. -/
noncomputable def twoQubitPrepQ (p q : ℝ) : LayeredCircuit 2 :=
  let h01 : (0 : Fin 2) ≠ 1 := by decide
  let α : ℝ := Real.arcsin q
  let s : ℝ := Real.sqrt (1 - q ^ 2)
  let β : ℝ := if s = 0 then 0 else Real.arccos (p / s)
  let cnot : LayeredCircuit 2 := LayeredCircuit.ofGate (placedCNOT 0 1 h01)
  let r0 : LayeredCircuit 2 := LayeredCircuit.ofGate (placedSingle (rotYGate α) 0)
  let r1 : LayeredCircuit 2 := LayeredCircuit.ofGate (placedSingle (rotYGate (β / 2)) 1)
  ((((r0.comp cnot).comp r1).comp cnot).comp r1).comp cnot

theorem twoQubitPrepQ_depth (p q : ℝ) : (twoQubitPrepQ p q).depth = 6 := by
  simp [twoQubitPrepQ]

theorem twoQubitPrepQ_gateCount (p q : ℝ) : (twoQubitPrepQ p q).gateCount = 6 := by
  simp [twoQubitPrepQ]

theorem twoQubitPrepQ_isOver {B : Set (Σ k, Gate k)} (hB : QACGateSet ⊆ B) (p q : ℝ) :
    (twoQubitPrepQ p q).IsOver B :=
  LayeredCircuit.isOver_comp
    (LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_comp
        (LayeredCircuit.isOver_comp
          (LayeredCircuit.isOver_comp
            (LayeredCircuit.isOver_ofGate (hB (placedSingle_mem_QACGateSet _ _)))
            (LayeredCircuit.isOver_ofGate (hB (placedCNOT_mem_QACGateSet _ _ _))))
          (LayeredCircuit.isOver_ofGate (hB (placedSingle_mem_QACGateSet _ _))))
        (LayeredCircuit.isOver_ofGate (hB (placedCNOT_mem_QACGateSet _ _ _))))
      (LayeredCircuit.isOver_ofGate (hB (placedSingle_mem_QACGateSet _ _))))
    (LayeredCircuit.isOver_ofGate (hB (placedCNOT_mem_QACGateSet _ _ _)))

theorem twoQubitPrepQ_run_zero (p q : ℝ) (hpq : p ^ 2 + q ^ 2 ≤ 1) :
    (twoQubitPrepQ p q).run (zeroStr 2) =
      (p : ℂ) • ket (fun _ : Fin 2 => false) +
        (q : ℂ) • ket (fun _ : Fin 2 => true) +
        (Real.sqrt (1 - p ^ 2 - q ^ 2) : ℂ) • ket (fun i : Fin 2 => decide (i = 1)) := by
  let b00 : Fin 2 → Bool := fun _ => false
  let b01 : Fin 2 → Bool := fun i => decide (i = 1)
  let b10 : Fin 2 → Bool := fun i => decide (i = 0)
  let b11 : Fin 2 → Bool := fun _ => true
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  let α : ℝ := Real.arcsin q
  let s : ℝ := Real.sqrt (1 - q ^ 2)
  let β : ℝ := if s = 0 then 0 else Real.arccos (p / s)
  have hq_le : q ^ 2 ≤ 1 := by nlinarith [sq_nonneg p]
  have hq_mem : q ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [sq_nonneg (q + 1), sq_nonneg (q - 1)]
  have hsinα : Real.sin α = q := Real.sin_arcsin hq_mem.1 hq_mem.2
  have hcosα : Real.cos α = s := Real.cos_arcsin q
  have hupd00_0f : Function.update b00 0 false = b00 := by funext i; fin_cases i <;> rfl
  have hupd00_0t : Function.update b00 0 true = b10 := by funext i; fin_cases i <;> rfl
  have hupd00_1f : Function.update b00 1 false = b00 := by funext i; fin_cases i <;> rfl
  have hupd00_1t : Function.update b00 1 true = b01 := by funext i; fin_cases i <;> rfl
  have hupd01_1f : Function.update b01 1 false = b00 := by funext i; fin_cases i <;> rfl
  have hupd01_1t : Function.update b01 1 true = b01 := by funext i; fin_cases i <;> rfl
  have hupd10_1f : Function.update b10 1 false = b10 := by funext i; fin_cases i <;> rfl
  have hupd10_1t : Function.update b10 1 true = b11 := by funext i; fin_cases i <;> rfl
  have hupd11_1f : Function.update b11 1 false = b10 := by funext i; fin_cases i <;> rfl
  have hupd11_1t : Function.update b11 1 true = b11 := by funext i; fin_cases i <;> rfl
  have hcnot00 : (placedCNOT 0 1 h01).eval (ket b00) = ket b00 := by
    rw [placedCNOT_eval_ket]; exact congrArg ket (by funext i; fin_cases i <;> rfl)
  have hcnot01 : (placedCNOT 0 1 h01).eval (ket b01) = ket b01 := by
    rw [placedCNOT_eval_ket]; exact congrArg ket (by funext i; fin_cases i <;> rfl)
  have hcnot10 : (placedCNOT 0 1 h01).eval (ket b10) = ket b11 := by
    rw [placedCNOT_eval_ket]; exact congrArg ket (by funext i; fin_cases i <;> rfl)
  have hcnot11 : (placedCNOT 0 1 h01).eval (ket b11) = ket b10 := by
    rw [placedCNOT_eval_ket]; exact congrArg ket (by funext i; fin_cases i <;> rfl)
  have hstep12 :
      (placedCNOT 0 1 h01).eval ((placedSingle (rotYGate α) 0).eval (ket b00)) =
        (s : ℂ) • ket b00 + (q : ℂ) • ket b11 := by
    rw [placedRotY_eval_ket]
    simp only [b00, Bool.false_eq_true, ↓reduceIte, hcosα, hsinα, map_add, map_smul]
    change (s : ℂ) • (placedCNOT 0 1 h01).eval (ket (Function.update b00 0 false)) +
      (q : ℂ) • (placedCNOT 0 1 h01).eval (ket (Function.update b00 0 true)) = _
    rw [hupd00_0f, hupd00_0t, hcnot00, hcnot10]
  have hctrl_00 :
      (placedCNOT 0 1 h01).eval ((placedSingle (rotYGate (β / 2)) 1).eval
        ((placedCNOT 0 1 h01).eval ((placedSingle (rotYGate (β / 2)) 1).eval (ket b00)))) =
        (Real.cos β : ℂ) • ket b00 + (Real.sin β : ℂ) • ket b01 := by
    rw [placedRotY_eval_ket]
    simp only [show b00 1 = false from rfl, Bool.false_eq_true, ↓reduceIte, hupd00_1f, hupd00_1t,
      map_add, map_smul, hcnot00, hcnot01, placedRotY_eval_ket, show b01 1 = true from rfl,
      hupd01_1f, hupd01_1t]
    have hc : (Real.cos (β / 2) : ℂ) * (Real.cos (β / 2) : ℂ) -
        (Real.sin (β / 2) : ℂ) * (Real.sin (β / 2) : ℂ) = (Real.cos β : ℂ) := by
      exact_mod_cast (by
        have := Real.cos_two_mul (β / 2)
        rw [mul_div_cancel₀ _ two_ne_zero] at this
        nlinarith [Real.cos_sq_add_sin_sq (β / 2)] :
        Real.cos (β / 2) * Real.cos (β / 2) - Real.sin (β / 2) * Real.sin (β / 2) = Real.cos β)
    have hs : (Real.cos (β / 2) : ℂ) * (Real.sin (β / 2) : ℂ) +
        (Real.sin (β / 2) : ℂ) * (Real.cos (β / 2) : ℂ) = (Real.sin β : ℂ) := by
      exact_mod_cast (by
        have := Real.sin_two_mul (β / 2)
        rw [mul_div_cancel₀ _ two_ne_zero] at this
        linarith :
        Real.cos (β / 2) * Real.sin (β / 2) + Real.sin (β / 2) * Real.cos (β / 2) = Real.sin β)
    rw [← hc, ← hs]
    module
  have hctrl_11 :
      (placedCNOT 0 1 h01).eval ((placedSingle (rotYGate (β / 2)) 1).eval
        ((placedCNOT 0 1 h01).eval ((placedSingle (rotYGate (β / 2)) 1).eval (ket b11)))) =
        ket b11 := by
    rw [placedRotY_eval_ket]
    simp only [show b11 1 = true from rfl, ↓reduceIte, hupd11_1f, hupd11_1t,
      map_add, map_smul, hcnot10, hcnot11, placedRotY_eval_ket, show b10 1 = false from rfl,
      Bool.false_eq_true, hupd10_1f, hupd10_1t]
    have hsc : (Real.cos (β / 2) : ℂ) * (Real.cos (β / 2) : ℂ) +
        (Real.sin (β / 2) : ℂ) * (Real.sin (β / 2) : ℂ) = 1 := by
      exact_mod_cast (by nlinarith [Real.cos_sq_add_sin_sq (β / 2)] :
        Real.cos (β / 2) * Real.cos (β / 2) + Real.sin (β / 2) * Real.sin (β / 2) = 1)
    have h0 : -((Real.sin (β / 2) : ℂ) * (Real.cos (β / 2) : ℂ)) +
        (Real.cos (β / 2) : ℂ) * (Real.sin (β / 2) : ℂ) = 0 := by ring
    calc
      (-(Real.sin (β / 2) : ℂ)) • ((-(Real.sin (β / 2) : ℂ)) • ket b11 +
          (Real.cos (β / 2) : ℂ) • ket b10) +
        (Real.cos (β / 2) : ℂ) • ((Real.cos (β / 2) : ℂ) • ket b11 +
          (Real.sin (β / 2) : ℂ) • ket b10)
          = ((Real.cos (β / 2) : ℂ) * (Real.cos (β / 2) : ℂ) +
              (Real.sin (β / 2) : ℂ) * (Real.sin (β / 2) : ℂ)) • ket b11 +
            (-((Real.sin (β / 2) : ℂ) * (Real.cos (β / 2) : ℂ)) +
              (Real.cos (β / 2) : ℂ) * (Real.sin (β / 2) : ℂ)) • ket b10 := by module
      _ = ket b11 := by rw [hsc, h0, one_smul, zero_smul, add_zero]
  have hs_cos : s * Real.cos β = p := by
    by_cases hs0 : s = 0
    · have hq1 : 1 - q ^ 2 = 0 := by
        have hnn : 0 ≤ 1 - q ^ 2 := by linarith
        nlinarith [Real.sq_sqrt hnn, show Real.sqrt (1 - q ^ 2) = 0 from hs0]
      have hp0 : p = 0 := by nlinarith
      simp [hs0, hp0]
    · have hspos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
      have hssq : s ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (by linarith)
      have hdiv : -1 ≤ p / s ∧ p / s ≤ 1 := by
        rw [le_div_iff₀ hspos, div_le_iff₀ hspos]
        have hp2 : p ^ 2 ≤ s ^ 2 := by linarith
        constructor <;> nlinarith [sq_nonneg (p + s), sq_nonneg (p - s)]
      simp only [β, hs0, ↓reduceIte, Real.cos_arccos hdiv.1 hdiv.2]
      exact mul_div_cancel₀ p hs0
  have hs_sin : s * Real.sin β = Real.sqrt (1 - p ^ 2 - q ^ 2) := by
    by_cases hs0 : s = 0
    · have hq1 : 1 - q ^ 2 = 0 := by
        have hnn : 0 ≤ 1 - q ^ 2 := by linarith
        nlinarith [Real.sq_sqrt hnn, show Real.sqrt (1 - q ^ 2) = 0 from hs0]
      have hp0 : p = 0 := by nlinarith
      simp [hs0, hp0, hq1]
    · have hspos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
      have hssq : s ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (by linarith)
      simp only [β, hs0, ↓reduceIte, Real.sin_arccos]
      have heq : s ^ 2 * (1 - (p / s) ^ 2) = 1 - p ^ 2 - q ^ 2 := by
        field_simp [hs0]
        linarith
      calc s * Real.sqrt (1 - (p / s) ^ 2)
          = Real.sqrt (s ^ 2) * Real.sqrt (1 - (p / s) ^ 2) := by rw [Real.sqrt_sq hspos.le]
        _ = Real.sqrt (s ^ 2 * (1 - (p / s) ^ 2)) := (Real.sqrt_mul (sq_nonneg s) _).symm
        _ = Real.sqrt (1 - p ^ 2 - q ^ 2) := by rw [heq]
  have hb00 : zeroStr 2 = b00 := funext fun _ => by simp [b00]
  rw [LayeredCircuit.run_eq_eval_ket, hb00]
  simp only [twoQubitPrepQ, LayeredCircuit.eval_comp, LayeredCircuit.eval_ofGate]
  change (placedCNOT 0 1 h01).eval ((placedSingle (rotYGate (β / 2)) 1).eval
    ((placedCNOT 0 1 h01).eval ((placedSingle (rotYGate (β / 2)) 1).eval
      ((placedCNOT 0 1 h01).eval ((placedSingle (rotYGate α) 0).eval (ket b00)))))) = _
  rw [hstep12, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
    map_add, map_smul, map_smul, map_add, map_smul, map_smul, hctrl_00, hctrl_11]
  rw [smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hs_cos, hs_sin]
  abel

/-- Constant-depth `QAC` circuit on `m + 1` qubits (`m ≥ 1`) computing the flag function
`f(x) = false ↔ x ∈ {0^m, 1^m}` into the last qubit (arXiv:2601.03243, §3). -/
noncomputable def flagAllEqCircuit : (m : ℕ) → LayeredCircuit (m + 1)
  | 0 => LayeredCircuit.empty 1
  | m + 1 =>
    let notInputs : LayeredCircuit (m + 2) :=
      singleLayer (fun i => if i = Fin.last (m + 1) then 1 else Gate.not)
    let toff : LayeredCircuit (m + 2) :=
      LayeredCircuit.ofGate (placedGenToffoli (Function.Embedding.refl (Fin (m + 2))))
    let notLast : LayeredCircuit (m + 2) := LayeredCircuit.ofGate (placedNot (Fin.last (m + 1)))
    (((notInputs.comp toff).comp notInputs).comp toff).comp notLast

theorem flagAllEqCircuit_depth_le (m : ℕ) : (flagAllEqCircuit m).depth ≤ 5 := by
  match m with
  | 0 => simp [flagAllEqCircuit]
  | m + 1 => simp [flagAllEqCircuit, singleLayer_depth]

theorem flagAllEqCircuit_gateCount_le (m : ℕ) : (flagAllEqCircuit m).gateCount ≤ 2 * m + 5 := by
  match m with
  | 0 => simp [flagAllEqCircuit]
  | m + 1 => simp [flagAllEqCircuit, singleLayer_gateCount]; omega

theorem flagAllEqCircuit_isOver {B : Set (Σ k, Gate k)} (hB : QACGateSet ⊆ B) (m : ℕ) :
    (flagAllEqCircuit m).IsOver B := by
  match m with
  | 0 => exact LayeredCircuit.isOver_empty B
  | m + 1 =>
    exact LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_comp
        (LayeredCircuit.isOver_comp
          (LayeredCircuit.isOver_comp
            (singleLayer_isOver _ fun _ => hB (single_mem_QACGateSet _))
            (LayeredCircuit.isOver_ofGate (hB (placedGenToffoli_mem_QACGateSet (by omega) _))))
          (singleLayer_isOver _ fun _ => hB (single_mem_QACGateSet _)))
        (LayeredCircuit.isOver_ofGate (hB (placedGenToffoli_mem_QACGateSet (by omega) _))))
      (LayeredCircuit.isOver_ofGate (hB (placedNot_mem_QACGateSet (Fin.last (m + 1)))))

theorem flagAllEqCircuit_eval_ket {m : ℕ} (hm : 1 ≤ m) (x : Fin m → Bool) (b : Bool) :
    (flagAllEqCircuit m).eval (ket (joinBits x (fun _ : Fin 1 => b))) =
      ket (joinBits x (fun _ : Fin 1 =>
        b ^^ decide (x ≠ zeroStr m ∧ x ≠ oneStr m))) := by
  match m, hm with
  | k + 1, _ =>
    let notInputs : LayeredCircuit ((k + 1) + 1) :=
      singleLayer (fun i => if i = Fin.last (k + 1) then 1 else Gate.not)
    have hnotIn : ∀ (u : Fin (k + 1) → Bool) (c : Bool),
        notInputs.eval (ket (joinBits (n := k + 1) (m := 1) u (fun _ => c))) =
          ket (joinBits (n := k + 1) (m := 1) (fun i => !u i) (fun _ => c)) := by
      intro u c
      ext y
      dsimp only [notInputs]
      rw [singleLayer_eval_ket_apply, ket_apply]
      have hval (i : Fin ((k + 1) + 1)) :
          ((if i = Fin.last (k + 1) then (1 : Gate 1) else Gate.not : Gate 1) :
            Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ => y i) (fun _ => joinBits (n := k + 1) (m := 1) u (fun _ => c) i) =
            if y i = joinBits (n := k + 1) (m := 1) (fun j => !u j) (fun _ => c) i
            then 1 else 0 := by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · have hg : (if Fin.last (k + 1) = Fin.last (k + 1) then (1 : Gate 1) else Gate.not) = 1 :=
            ite_eq_left rfl
          rw [hg]
          simp only [OneMemClass.coe_one, Matrix.one_apply,
            show Fin.last (k + 1) = Fin.natAdd (k + 1) 0 from rfl, joinBits_natAdd]
          exact if_congr ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩ rfl rfl
        · have hne : j.castSucc ≠ Fin.last (k + 1) := Fin.castSucc_ne_last j
          have hg : (if j.castSucc = Fin.last (k + 1) then (1 : Gate 1) else Gate.not) = Gate.not :=
            ite_eq_right hne
          rw [hg]
          simp only [Gate.not, Gate.ofInvolutive, Gate.ofPerm_apply,
            show j.castSucc = Fin.castAdd 1 j from rfl, joinBits_castAdd]
          exact if_congr ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩ rfl rfl
      simp_rw [hval]
      by_cases hy : y = joinBits (n := k + 1) (m := 1) (fun j => !u j) (fun _ => c)
      · subst hy; simp
      · rw [ite_eq_right hy]
        have hex : ∃ i, y i ≠ joinBits (n := k + 1) (m := 1) (fun j => !u j) (fun _ => c) i := by
          by_contra h; push Not at h; exact hy (funext h)
        obtain ⟨i, hi⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    have htoff : ∀ (u : Fin (k + 1) → Bool) (c : Bool),
        (placedGenToffoli (Function.Embedding.refl (Fin ((k + 1) + 1)))).eval
            (ket (joinBits (n := k + 1) (m := 1) u (fun _ => c))) =
          ket (joinBits (n := k + 1) (m := 1) u (fun _ => c ^^ decide (u = oneStr (k + 1)))) := by
      intro u c
      rw [placedGenToffoli_eval_ket]
      congr 1
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Function.Embedding.refl_apply, Function.update_self,
          show Fin.last (k + 1) = Fin.natAdd (k + 1) 0 from rfl, joinBits_natAdd]
        congr 1
        have hiff : (∀ i : Fin (k + 1),
            joinBits (n := k + 1) (m := 1) u (fun _ => c) i.castSucc = true) ↔
            u = oneStr (k + 1) := by
          simp only [show ∀ i : Fin (k + 1), i.castSucc = Fin.castAdd 1 i from fun _ => rfl,
            joinBits_castAdd, funext_iff, oneStr_apply]
        exact decide_eq_decide.mpr hiff
      · have hne : i.castSucc ≠ Fin.last (k + 1) := Fin.castSucc_ne_last i
        rw [Function.Embedding.refl_apply, Function.update_of_ne hne]
        simp only [show i.castSucc = Fin.castAdd 1 i from rfl, joinBits_castAdd]
    simp only [flagAllEqCircuit, LayeredCircuit.eval_comp, LayeredCircuit.eval_ofGate]
    rw [hnotIn, htoff, hnotIn, htoff, placedNot_eval_ket]
    have hnotnot : (fun i : Fin (k + 1) => !!x i) = x := funext fun i => Bool.not_not (x i)
    have hzero : ((fun i : Fin (k + 1) => !x i) = oneStr (k + 1)) ↔ x = zeroStr (k + 1) := by
      constructor
      · intro h; funext i; have := congrFun h i; cases hxi : x i <;> simp [hxi] at this ⊢
      · rintro rfl; funext i; simp
    have hzo : zeroStr (k + 1) ≠ oneStr (k + 1) := fun h => by
      have := congrFun h 0; simp at this
    rw [hnotnot]
    congr 1
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Function.update_self, show Fin.last (k + 1) = Fin.natAdd (k + 1) 0 from rfl,
        joinBits_natAdd, decide_eq_decide.mpr hzero]
      by_cases hz : x = zeroStr (k + 1) <;> by_cases ho : x = oneStr (k + 1)
      · exact absurd (hz.symm.trans ho) hzo
      · cases b <;> simp [hz, hzo]
      · cases b <;> simp [ho, hzo.symm]
      · cases b <;> simp [hz, ho]
    · have hne : i.castSucc ≠ Fin.last (k + 1) := Fin.castSucc_ne_last i
      rw [Function.update_of_ne hne, show i.castSucc = Fin.castAdd 1 i from rfl,
        joinBits_castAdd, joinBits_castAdd]

/-! ### Exact Amplitude Amplification (`thm:flag_grover`) -/

end Papers.arxiv_2601_03243
