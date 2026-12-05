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

public import Papers.arxiv_2603_16527.AmpAmplification
public import Papers.arxiv_2603_16527.GQET
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clean-Subspace Controlled Walk Operator and Log-Depth GQET Circuit

This module constructs the concrete logarithmic-depth, linear-size, `(2n + 10)`-ancilla
`LayeredCircuit` realizing GQET on the exact amplitude-amplified linear SPUE of `(1 - ε) L_n`:

* `eval_ofLp_eq_mulVec`, `eval_mapWires_natAdd_stateProjIso`: wire-embedding action on the target
  register of `stateProjIso φ v`.
* `toCLM_mapWires_append`, `toCLM_mapWires_adjoint`, `toCLM_mapWires_mapWires`,
  `toCLM_mapWires_single_placed1`: functoriality of `LayeredCircuit.mapWires` on `toCLM`.
* `exists_gqet_circuit_linear_spue`: concrete log-depth `O((d + 1) log n)`, linear-size
  `O((d + 1) n)`, `(2n + 10)`-ancilla `LayeredCircuit` realizing `Polynomial.aeval ((1 - ε) L_n) υ`
  via the clean-subspace controlled walk operator and `exists_gqspCircuit_on_subspace`.
-/

open Cslib.Quantum Polynomial

namespace Papers.arxiv_2603_16527

public section

/-! ### Wire-Remapping Functoriality and `stateProjIso` Helpers -/

/-- Entrywise evaluation formula `(C.eval v).ofLp w = (C.matrix *ᵥ v.ofLp) w`. -/
theorem eval_ofLp_eq_mulVec {m : ℕ} (C : LayeredCircuit m) (v : Qubits m)
    (w : Fin m → Bool) :
    (C.eval v).ofLp w = (C.matrix : Matrix _ _ ℂ).mulVec v.ofLp w := by
  rw [← LayeredCircuit.toCLM_apply, C.toCLM_eq_matrixToCLM, matrixToCLM_apply]
  rfl

/-- Acting by `C.mapWires (Fin.natAddEmb a)` on `|φ⟩ ⊗ |v⟩` acts as `|φ⟩ ⊗ (C |v⟩)`. -/
theorem eval_mapWires_natAdd_stateProjIso {a m : ℕ} (C : LayeredCircuit m)
    (φ : Qubits a) (v : Qubits m) :
    (C.mapWires (Fin.natAddEmb a)).eval (stateProjIso φ v) =
      stateProjIso φ (C.eval v) := by
  ext w
  rw [eval_ofLp_eq_mulVec, stateProjIso_apply, eval_ofLp_eq_mulVec, Matrix.mulVec, dotProduct,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  let e := splitBitsEquiv a m
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hwa : ∀ (p : (Fin a → Bool) × (Fin m → Bool)),
      AgreeOff (Fin.natAddEmb a) w (e.symm p) ↔
        (fun i : Fin a => w (Fin.castAdd m i)) = p.1 := by
    intro ⟨u, s⟩
    constructor
    · intro h; ext i
      have hi := h (Fin.castAdd m i) (fun j hj => by
        have hv := congrArg Fin.val hj
        simp only [Fin.natAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at hv
        omega)
      simpa [e, splitBitsEquiv_symm_apply, Fin.append_left] using hi
    · intro hu q hq
      have hql : q.val < a := by
        by_contra hge; push Not at hge
        exact hq ⟨q.val - a, by omega⟩ (Fin.ext (by simp; omega))
      have hqeq : q = Fin.castAdd m ⟨q.val, hql⟩ := Fin.ext rfl
      rw [hqeq]
      change w (Fin.castAdd m ⟨q.val, hql⟩) = Fin.append u s (Fin.castAdd m ⟨q.val, hql⟩)
      rw [Fin.append_left]
      exact congrFun hu ⟨q.val, hql⟩
  let wL : Fin a → Bool := fun i => w (Fin.castAdd m i)
  rw [Finset.sum_eq_single wL]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [LayeredCircuit.matrix_mapWires, ite_eq_left ((hwa (wL, s)).mpr rfl), stateProjIso_apply]
    have hl : (fun i : Fin a => e.symm (wL, s) (Fin.castAdd m i)) = wL := by
      ext i; simp [e, splitBitsEquiv_symm_apply, Fin.append_left]
    have hr : (fun j : Fin m => e.symm (wL, s) (Fin.natAdd a j)) = s := by
      ext j; simp [e, splitBitsEquiv_symm_apply, Fin.append_right]
    have hcomp : e.symm (wL, s) ∘ Fin.natAddEmb a = s := by
      ext j; simp [e, splitBitsEquiv_symm_apply, Fin.append_right]
    have hwcomp : w ∘ Fin.natAddEmb a = fun j : Fin m => w (Fin.natAdd a j) := rfl
    rw [hl, hr, hcomp, hwcomp]
    ring
  · intro u _ hune
    apply Finset.sum_eq_zero; intro s _
    rw [LayeredCircuit.matrix_mapWires, ite_eq_right (by rw [hwa]; exact Ne.symm hune), zero_mul]
  · intro hm; exact (hm (Finset.mem_univ wL)).elim

/-- `mapWires` distributes over `append` at the operator level. -/
theorem toCLM_mapWires_append {m N : ℕ} (e : Fin m ↪ Fin N)
    (C₁ C₂ : LayeredCircuit m) :
    ((C₁.append C₂).mapWires e).toCLM =
      (C₂.mapWires e).toCLM ∘L (C₁.mapWires e).toCLM := by
  rw [LayeredCircuit.toCLM_eq_matrixToCLM, LayeredCircuit.toCLM_eq_matrixToCLM,
    LayeredCircuit.toCLM_eq_matrixToCLM, ← matrixToCLM_mul]
  congr 1; ext y x
  rw [LayeredCircuit.matrix_mapWires, LayeredCircuit.matrix_append, Submonoid.coe_mul,
    Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [LayeredCircuit.matrix_mapWires]
  by_cases ha : AgreeOff e y x
  · rw [ite_eq_left ha]
    symm
    refine Finset.sum_bij_ne_zero (fun z _ _ => z ∘ e) ?_ ?_ ?_ ?_
    · intro z _ _; exact Finset.mem_univ _
    · intro z₁ _ h1 z₂ _ h2 heq
      have ha1 : AgreeOff e z₁ x := by
        by_contra h; exact h1 (by rw [ite_eq_right h, mul_zero])
      have ha2 : AgreeOff e z₂ x := by
        by_contra h; exact h2 (by rw [ite_eq_right h, mul_zero])
      ext q
      by_cases hq : ∃ i, e i = q
      · rcases hq with ⟨i, rfl⟩; exact congrFun heq i
      · exact (ha1 q fun i hi => hq ⟨i, hi⟩).trans (ha2 q fun i hi => hq ⟨i, hi⟩).symm
    · intro z' _ hnz
      refine ⟨glue e z' x, Finset.mem_univ _, ?_, ?_⟩
      · have hax : AgreeOff e (glue e z' x) x := agreeOff_glue e z' x
        have hay : AgreeOff e y (glue e z' x) := fun q hq =>
          (ha q hq).trans (hax q hq).symm
        rw [ite_eq_left hay, ite_eq_left hax, glue_comp]
        exact hnz
      · exact glue_comp e z' x
    · intro z _ hnz
      have hax : AgreeOff e z x := by
        by_contra h; exact hnz (by rw [ite_eq_right h, mul_zero])
      have hay : AgreeOff e y z := fun q hq => (ha q hq).trans (hax q hq).symm
      rw [ite_eq_left hay, ite_eq_left hax]
  · rw [ite_eq_right ha]
    symm
    apply Finset.sum_eq_zero; intro z _
    by_cases h1 : AgreeOff e y z
    · have h2 : ¬AgreeOff e z x := fun hzx => ha fun q hq => (h1 q hq).trans (hzx q hq)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- `mapWires` commutes with `adjoint` at the operator level. -/
theorem toCLM_mapWires_adjoint {m N : ℕ} (e : Fin m ↪ Fin N) (C : LayeredCircuit m) :
    (C.adjoint.mapWires e).toCLM = (C.mapWires e).adjoint.toCLM := by
  have hcoe_inv : ∀ {k : ℕ} (U : Matrix.unitaryGroup (Fin k → Bool) ℂ),
      (↑U⁻¹ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) =
        Matrix.conjTranspose (↑U : Matrix _ _ ℂ) :=
    fun _ => rfl
  rw [LayeredCircuit.toCLM_eq_matrixToCLM, LayeredCircuit.toCLM_eq_matrixToCLM]
  congr 1; ext y x
  rw [LayeredCircuit.matrix_adjoint, hcoe_inv, Matrix.conjTranspose_apply,
    LayeredCircuit.matrix_mapWires, LayeredCircuit.matrix_mapWires,
    LayeredCircuit.matrix_adjoint, hcoe_inv, Matrix.conjTranspose_apply]
  have hiff : AgreeOff e y x ↔ AgreeOff e x y :=
    ⟨fun h q hq => (h q hq).symm, fun h q hq => (h q hq).symm⟩
  by_cases ha : AgreeOff e y x
  · rw [ite_eq_left ha, ite_eq_left (hiff.mp ha)]
  · rw [ite_eq_right ha, ite_eq_right (mt hiff.mpr ha), star_zero]

/-- Composition of two `mapWires` operations equals `mapWires (e₁.trans e₂)` at the operator
level. -/
theorem toCLM_mapWires_mapWires {m₁ m₂ N : ℕ} (e₁ : Fin m₁ ↪ Fin m₂)
    (e₂ : Fin m₂ ↪ Fin N) (C : LayeredCircuit m₁) :
    ((C.mapWires e₁).mapWires e₂).toCLM = (C.mapWires (e₁.trans e₂)).toCLM := by
  rw [LayeredCircuit.toCLM_eq_matrixToCLM, LayeredCircuit.toCLM_eq_matrixToCLM]
  congr 1; ext y x
  rw [LayeredCircuit.matrix_mapWires, LayeredCircuit.matrix_mapWires,
    LayeredCircuit.matrix_mapWires]
  have hiff : (AgreeOff e₂ y x ∧ AgreeOff e₁ (y ∘ e₂) (x ∘ e₂)) ↔
      AgreeOff (e₁.trans e₂) y x := by
    constructor
    · rintro ⟨h2, h1⟩ q hq
      by_cases hq2 : ∃ j, e₂ j = q
      · rcases hq2 with ⟨j, rfl⟩
        exact h1 j fun i hi => hq i (congrArg e₂ hi)
      · exact h2 q fun j hj => hq2 ⟨j, hj⟩
    · intro h
      refine ⟨fun q hq => h q fun i hi => hq (e₁ i) hi,
        fun j hj => h (e₂ j) fun i hi => hj i (e₂.injective hi)⟩
  by_cases h : AgreeOff (e₁.trans e₂) y x
  · have ⟨h2, h1⟩ := hiff.mpr h
    rw [ite_eq_left h2, ite_eq_left h1, ite_eq_left h]; rfl
  · rw [ite_eq_right h]
    by_cases h2 : AgreeOff e₂ y x
    · have h1 : ¬AgreeOff e₁ (y ∘ e₂) (x ∘ e₂) := fun h1 => h (hiff.mp ⟨h2, h1⟩)
      rw [ite_eq_left h2, ite_eq_right h1]
    · rw [ite_eq_right h2]

/-- Mapping a single `placed1 g q` circuit along `e` yields `placed1 g (e q)` at the operator
level. -/
theorem toCLM_mapWires_single_placed1 {m N : ℕ} (e : Fin m ↪ Fin N) (g : Gate 1) (q : Fin m) :
    ((LayeredCircuit.single (placed1 g q) (by simp)).mapWires e).toCLM =
      (LayeredCircuit.single (placed1 g (e q)) (by simp)).toCLM := by
  rw [LayeredCircuit.toCLM_eq_matrixToCLM, LayeredCircuit.toCLM_eq_matrixToCLM]
  congr 1; ext y x
  rw [LayeredCircuit.matrix_mapWires, LayeredCircuit.matrix_single, LayeredCircuit.matrix_single,
    placed1_matrix_apply, placed1_matrix_apply]
  have hiff : (AgreeOff e y x ∧ ∀ j : Fin m, j ≠ q → y (e j) = x (e j)) ↔
      ∀ k : Fin N, k ≠ e q → y k = x k := by
    constructor
    · rintro ⟨ha, h⟩ k hk
      by_cases hke : ∃ j, e j = k
      · rcases hke with ⟨j, rfl⟩
        exact h j fun hjeq => hk (congrArg e hjeq)
      · exact ha k fun j hj => hke ⟨j, hj⟩
    · intro h
      exact ⟨fun k hk => h k fun hkq => hk q hkq.symm,
        fun j hj => h (e j) fun heq => hj (e.injective heq)⟩
  simp only [Function.comp_apply]
  by_cases hall : ∀ k : Fin N, k ≠ e q → y k = x k
  · have ⟨ha, h⟩ := hiff.mpr hall
    rw [ite_eq_left ha, ite_eq_left h, ite_eq_left hall]
  · rw [ite_eq_right hall]
    by_cases ha : AgreeOff e y x
    · have hnot : ¬∀ j : Fin m, j ≠ q → y (e j) = x (e j) := fun h => hall (hiff.mp ⟨ha, h⟩)
      rw [ite_eq_left ha, ite_eq_right hnot]
    · rw [ite_eq_right ha]

/-! ### Clean Submodule and Modular Controlled Walk Construction -/

/-- Clean-ancilla predicate on `Fin ((1 + (((n + 1) + 4) + n) + 3) + n) → Bool`:
the `n` fanout ancillae (`n + 6 .. 2n + 5`) and the three extra ancillae (`tmp`, `r1`, `r2` at
indices `2n + 6`, `2n + 7`, `2n + 8`) are all `false`. -/
private def cleanPred (n : ℕ)
    (s : Fin (((1 + (((n + 1) + 4) + n)) + 3) + n) → Bool) : Prop :=
  (∀ j : Fin n, s ⟨1 + (n + 1 + 4) + j.val, by omega⟩ = false) ∧
    s ⟨1 + (((n + 1) + 4) + n), by omega⟩ = false ∧
    s ⟨1 + (((n + 1) + 4) + n) + 1, by omega⟩ = false ∧
    s ⟨1 + (((n + 1) + 4) + n) + 2, by omega⟩ = false

/-- Submodule of states supported on `cleanPred n` basis bitstrings. -/
private def cleanSubmodule (n : ℕ) :
    Submodule ℂ (Qubits (((1 + (((n + 1) + 4) + n)) + 3) + n)) where
  carrier := { v | ∀ s, ¬cleanPred n s → v.ofLp s = 0 }
  add_mem' := fun hu hv s hs => by simp [hu s hs, hv s hs]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ hv s hs => by simp [hv s hs]

private theorem ket_mem_cleanSubmodule {n : ℕ}
    {s : Fin (((1 + (((n + 1) + 4) + n)) + 3) + n) → Bool} (hs : cleanPred n s) :
    ket s ∈ cleanSubmodule n := by
  intro w hw
  rw [ket_apply, ite_eq_right (fun h : w = s => hw (h ▸ hs))]

private theorem stateProjIso_zeroKet_mem_cleanSubmodule {n : ℕ} (x : Qubits n) :
    stateProjIso (zeroKet ((1 + (((n + 1) + 4) + n)) + 3)) x ∈ cleanSubmodule n := by
  intro s hs
  rw [stateProjIso_apply, zeroKet_eq_ket, ket_apply]
  have hne : (fun i : Fin ((1 + (((n + 1) + 4) + n)) + 3) => s (Fin.castAdd n i)) ≠
      fun _ => false := by
    intro heq
    apply hs
    refine ⟨fun j => ?_, ?_, ?_, ?_⟩
    · exact congrFun heq ⟨1 + (n + 1 + 4) + j.val, by omega⟩
    · exact congrFun heq ⟨1 + (((n + 1) + 4) + n), by omega⟩
    · exact congrFun heq ⟨1 + (((n + 1) + 4) + n) + 1, by omega⟩
    · exact congrFun heq ⟨1 + (((n + 1) + 4) + n) + 2, by omega⟩
  rw [ite_eq_right hne, zero_mul]

private theorem eq_sum_clean_ket {n : ℕ}
    {v : Qubits (((1 + (((n + 1) + 4) + n)) + 3) + n)} (hv : v ∈ cleanSubmodule n) :
    v = ∑ s : Fin (((1 + (((n + 1) + 4) + n)) + 3) + n) → Bool,
      (if Classical.propDecidable (cleanPred n s) |>.decide then v.ofLp s else 0) • ket s := by
  rw [← sum_smul_ket v]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : cleanPred n s
  · simp [hs]
  · simp [hs, hv s hs]

private theorem mapWires_preserves_cleanSubmodule {n m : ℕ}
    (e : Fin m ↪ Fin (((1 + (((n + 1) + 4) + n)) + 3) + n))
    (hdisj : ∀ q : Fin m,
      (∀ j : Fin n, e q ≠ ⟨1 + (n + 1 + 4) + j.val, by omega⟩) ∧
      e q ≠ ⟨1 + (((n + 1) + 4) + n), by omega⟩ ∧
      e q ≠ ⟨1 + (((n + 1) + 4) + n) + 1, by omega⟩ ∧
      e q ≠ ⟨1 + (((n + 1) + 4) + n) + 2, by omega⟩)
    (C : LayeredCircuit m) {v : Qubits (((1 + (((n + 1) + 4) + n)) + 3) + n)}
    (hv : v ∈ cleanSubmodule n) :
    (C.mapWires e).eval v ∈ cleanSubmodule n := by
  intro w hw
  rw [eval_ofLp_eq_mulVec, Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero; intro s _
  rw [LayeredCircuit.matrix_mapWires]
  by_cases ha : AgreeOff e w s
  · have hns : ¬cleanPred n s := by
      intro hs; apply hw
      refine ⟨fun j => ?_, ?_, ?_, ?_⟩
      · rw [ha _ (fun q hq => (hdisj q).1 j hq)]; exact hs.1 j
      · rw [ha _ (fun q hq => (hdisj q).2.1 hq)]; exact hs.2.1
      · rw [ha _ (fun q hq => (hdisj q).2.2.1 hq)]; exact hs.2.2.1
      · rw [ha _ (fun q hq => (hdisj q).2.2.2 hq)]; exact hs.2.2.2
    rw [hv s hns, mul_zero]
  · rw [ite_eq_right ha, zero_mul]

private theorem inner_ket_eval_eq_matrix {m : ℕ} (C : LayeredCircuit m) (r c : Fin m → Bool) :
    inner ℂ (ket r) (C.eval (ket c)) = (C.matrix : Matrix _ _ ℂ) r c := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single r]
  · simp [ket_apply, LayeredCircuit.eval_ket_apply]
  · intro z _ hne; simp [ket_apply, hne]
  · intro hm; exact (hm (Finset.mem_univ r)).elim

/-- Part 1: Extended linear SPUE `U_ext` and its clean-subspace controlled circuit `C_ctrlU`. -/
private theorem exists_ext_linear_spue_and_ctrlU {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 - overlapProb n) :
    let Atot := (1 + (((n + 1) + 4) + n)) + 3
    ∃ (U_ext : LayeredCircuit (Atot + n)) (C_ctrlU : LayeredCircuit (1 + (Atot + n))),
      C_ctrlU.depth ≤ 1022 * Nat.clog 2 n + 72 * Nat.log 2 (n + 3) + 938 ∧
      C_ctrlU.size ≤ 725 * n + 827 ∧
      IsIsoSPUE U_ext.toCLM (stateProjIso (zeroKet Atot))
        (((1 - ε : ℝ) : ℂ) • matrixToCLM (linearOp n)) ∧
      (∀ v ∈ cleanSubmodule n, U_ext.toCLM v ∈ cleanSubmodule n) ∧
      (∀ v ∈ cleanSubmodule n,
        C_ctrlU.eval (stateProjIso (ket (fun _ : Fin 1 => false)) v) =
          stateProjIso (ket (fun _ : Fin 1 => false)) v) ∧
      (∀ v ∈ cleanSubmodule n,
        C_ctrlU.eval (stateProjIso (ket (fun _ : Fin 1 => true)) v) =
          stateProjIso (ket (fun _ : Fin 1 => true)) (U_ext.toCLM v)) := by
  intro Atot
  let a := ((n + 1) + 4) + n
  let Abase := 1 + a
  rcases exists_circuitPsiExact hn hε0 hε1 with ⟨Ψ, hΨd, hΨs, hΨeval⟩
  rcases prop_ctrlNegSelectOp hn with ⟨Cneg, hCneg_d, hCneg_s, hCneg_adj, hCneg_run⟩
  rcases prop_doublyCtrlNegSelectOp hn with ⟨Dneg, hDneg_d, hDneg_s, hDneg_run⟩
  have h1me0 : 0 ≤ 1 - ε := by linarith [overlapProb_nonneg n]
  have h1me1 : 1 - ε ≤ 1 := by linarith
  have hΨ' : Ψ.eval (zeroKet ((n + 1) + 4)) =
      withZeroAnc (((Real.sqrt (1 - ε) : ℝ) : ℂ) • withFlag (betaState n) true +
        ((Real.sqrt (1 - (1 - ε)) : ℝ) : ℂ) • withFlag (gammaState n) false) 4 := by
    rw [show 1 - (1 - ε) = ε by ring]; exact hΨeval
  have hSPUE_base := isIsoSPUE_linear_of_prep_cneg (k := 4) hn h1me0 h1me1 (norm_gammaState hn)
    Ψ hΨ' Cneg hCneg_adj hCneg_run
  let Cneg' : LayeredCircuit (Abase + n) := Cneg.mapWires (linearCnegEmb n 4)
  let Ψ' : LayeredCircuit (Abase + n) :=
    (Ψ.mapWires (linearPsiAncEmb n 4)).mapWires (Fin.castAddEmb n)
  let H0 : LayeredCircuit (Abase + n) :=
    LayeredCircuit.single (placed1 Gate.hadamard (0 : Fin (Abase + n))) (by simp)
  let U_lin : LayeredCircuit (Abase + n) :=
    (H0.append ((Ψ'.append Cneg').append Ψ'.adjoint)).append H0
  have hUlin_spue : IsIsoSPUE U_lin.toCLM (stateProjIso (zeroKet Abase))
      (((1 - ε : ℝ) : ℂ) • matrixToCLM (linearOp n)) := hSPUE_base.2
  let eBase : Fin (Abase + n) ↪ Fin (Atot + n) :=
    ⟨fun q => if h : q.val < Abase then ⟨q.val, by dsimp [Atot, Abase, a]; omega⟩
      else ⟨Atot + (q.val - Abase), by dsimp [Atot, Abase, a]; omega⟩,
     by
      intro x y hxy; dsimp only at hxy; have hv := congrArg Fin.val hxy
      split_ifs at hv <;> apply Fin.ext <;> dsimp only [Atot, Abase, a] at hv <;> omega⟩
  have heBase : ∀ q : Fin (Abase + n), eBase q =
      if h : q.val < Abase then ⟨q.val, by dsimp [Atot, Abase, a]; omega⟩
      else ⟨Atot + (q.val - Abase), by dsimp [Atot, Abase, a]; omega⟩ := fun _ => rfl
  let U_ext : LayeredCircuit (Atot + n) := U_lin.mapWires eBase
  let H0_ext : LayeredCircuit (Atot + n) := H0.mapWires eBase
  let Ψ_ext : LayeredCircuit (Atot + n) := Ψ'.mapWires eBase
  let Cneg_ext : LayeredCircuit (Atot + n) := Cneg'.mapWires eBase
  have hUext_toCLM : U_ext.toCLM =
      H0_ext.toCLM ∘L (Ψ_ext.adjoint.toCLM ∘L Cneg_ext.toCLM ∘L Ψ_ext.toCLM) ∘L H0_ext.toCLM := by
    dsimp only [U_ext, U_lin, H0_ext, Ψ_ext, Cneg_ext]
    rw [toCLM_mapWires_append, toCLM_mapWires_append, toCLM_mapWires_append,
      toCLM_mapWires_append, toCLM_mapWires_adjoint]
  have hUext_spue : IsIsoSPUE U_ext.toCLM (stateProjIso (zeroKet Atot))
      (((1 - ε : ℝ) : ℂ) • matrixToCLM (linearOp n)) := by
    have hUext_adj : ContinuousLinearMap.adjoint U_ext.toCLM = U_ext.toCLM :=
      LayeredCircuit.toCLM_mapWires_adjoint_self eBase U_lin hUlin_spue.1.2
    refine ⟨⟨⟨U_ext.toCLM_mem_unitary, isPartialIsometry_stateProjIso (norm_zeroKet Atot),
      isPartialIsometry_stateProjIso (norm_zeroKet Atot), ?_⟩, hUext_adj⟩,
      adjoint_stateProjIso_comp_self (norm_zeroKet Atot)⟩
    apply clm_ext_inner_ket; intro y x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
    have hbase := congrArg (fun T : Qubits n →L[ℂ] Qubits n => inner ℂ (ket y) (T (ket x)))
      hUlin_spue.1.1.2.2.2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right] at hbase
    rw [← hbase]
    simp only [zeroKet_eq_ket, stateProjIso_ket, LayeredCircuit.toCLM_apply]
    rw [inner_ket_eval_eq_matrix, inner_ket_eval_eq_matrix, LayeredCircuit.matrix_mapWires]
    have hagree : AgreeOff eBase (Fin.append (fun _ : Fin Atot => false) y)
        (Fin.append (fun _ : Fin Atot => false) x) := by
      intro q hq
      have hql : q.val < Atot := by
        by_contra hge; push Not at hge
        exact hq ⟨Abase + (q.val - Atot), by dsimp [Atot, Abase, a] at q ⊢; omega⟩
          (by apply Fin.ext; rw [heBase, dite_eq_right (by dsimp [Atot, Abase, a]; omega)]
              dsimp only; omega)
      have hqeq : q = Fin.castAdd n ⟨q.val, hql⟩ := Fin.ext rfl
      rw [hqeq, Fin.append_left, Fin.append_left]
    rw [ite_eq_left hagree]
    have hcomp : ∀ z : Fin n → Bool,
        Fin.append (fun _ : Fin Atot => false) z ∘ eBase =
          Fin.append (fun _ : Fin Abase => false) z := by
      intro z; ext q
      simp only [Function.comp_apply]; rw [heBase]
      by_cases hq : q.val < Abase
      · rw [dite_eq_left hq]
        have hq1 : (⟨q.val, by dsimp [Atot, Abase, a]; omega⟩ : Fin (Atot + n)) =
            Fin.castAdd n ⟨q.val, by dsimp [Atot, Abase, a]; omega⟩ := Fin.ext rfl
        have hq2 : q = Fin.castAdd n ⟨q.val, hq⟩ := Fin.ext rfl
        rw [hq1, Fin.append_left]
        conv_rhs => rw [hq2, Fin.append_left]
      · rw [dite_eq_right hq]
        have hq1 : (⟨Atot + (q.val - Abase), by dsimp [Atot, Abase, a]; omega⟩ : Fin (Atot + n)) =
            Fin.natAdd Atot ⟨q.val - Abase, by dsimp [Atot, Abase, a] at q ⊢; omega⟩ := Fin.ext rfl
        have hq2 : q = Fin.natAdd Abase ⟨q.val - Abase, by dsimp [Abase, a] at q ⊢; omega⟩ :=
          Fin.ext (by dsimp only [Fin.val_natAdd]; omega)
        rw [hq1, Fin.append_right]
        conv_rhs => rw [hq2, Fin.append_right]
    rw [hcomp y, hcomp x]
  have hH0_pres : ∀ v ∈ cleanSubmodule n, H0_ext.eval v ∈ cleanSubmodule n := by
    intro v hv
    let eH : Fin 1 ↪ Fin (Atot + n) :=
      ⟨fun _ => ⟨0, by dsimp [Atot, Abase, a]; omega⟩,
       fun x y _ => by fin_cases x; fin_cases y; rfl⟩
    have hHeq : H0_ext.toCLM =
        ((LayeredCircuit.single (placed1 Gate.hadamard (0 : Fin 1))
          (by simp)).mapWires eH).toCLM := by
      have he0 : eBase (0 : Fin (Abase + n)) = eH (0 : Fin 1) := by
        apply Fin.ext; rw [heBase, dite_eq_left (by dsimp [Abase, a]; omega)]; rfl
      have hcongr : ∀ q₁ q₂ : Fin (Atot + n), q₁ = q₂ →
          (LayeredCircuit.single (placed1 Gate.hadamard q₁) (by simp)).toCLM =
            (LayeredCircuit.single (placed1 Gate.hadamard q₂) (by simp)).toCLM := by
        rintro q₁ _ rfl; rfl
      dsimp only [H0_ext, H0]
      rw [toCLM_mapWires_single_placed1, toCLM_mapWires_single_placed1]
      exact hcongr _ _ he0
    rw [← LayeredCircuit.toCLM_apply, hHeq, LayeredCircuit.toCLM_apply]
    refine mapWires_preserves_cleanSubmodule eH (fun q => ?_) _ hv
    have heH0 : (eH q).val = 0 := rfl
    refine ⟨fun j h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      · have hv := congrArg Fin.val h; rw [heH0] at hv; dsimp only at hv; omega
  let eΨext : Fin ((n + 1) + 4) ↪ Fin (Atot + n) :=
    (linearPsiAncEmb n 4).trans ((Fin.castAddEmb n).trans eBase)
  have heΨext_val : ∀ q : Fin ((n + 1) + 4), (eΨext q).val = 1 + q.val := by
    intro q
    change (eBase (Fin.castAdd n ((linearPsiAncEmb n 4) q))).val = 1 + q.val
    have hlt : (Fin.castAdd n ((linearPsiAncEmb n 4) q)).val < Abase := by
      have hq := q.isLt
      change 1 + q.val < 1 + (((n + 1) + 4) + n); omega
    rw [heBase, dite_eq_left hlt]; rfl
  have hΨext_eq : Ψ_ext.toCLM = (Ψ.mapWires eΨext).toCLM := by
    dsimp only [Ψ_ext, Ψ', eΨext]
    rw [toCLM_mapWires_mapWires, toCLM_mapWires_mapWires]
  have hΨ_pres : ∀ v ∈ cleanSubmodule n, Ψ_ext.eval v ∈ cleanSubmodule n := by
    intro v hv
    rw [← LayeredCircuit.toCLM_apply, hΨext_eq, LayeredCircuit.toCLM_apply]
    refine mapWires_preserves_cleanSubmodule eΨext (fun q => ?_) Ψ hv
    refine ⟨fun j h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      · have hv := congrArg Fin.val h; rw [heΨext_val q] at hv; dsimp only at hv; omega
  have hΨadj_pres : ∀ v ∈ cleanSubmodule n, Ψ_ext.adjoint.eval v ∈ cleanSubmodule n := by
    intro v hv
    have hΨeq : Ψ_ext.adjoint.toCLM = (Ψ.adjoint.mapWires eΨext).toCLM := by
      rw [← LayeredCircuit.toCLM_adjoint, hΨext_eq, LayeredCircuit.toCLM_adjoint,
        ← toCLM_mapWires_adjoint]
    rw [← LayeredCircuit.toCLM_apply, hΨeq, LayeredCircuit.toCLM_apply]
    refine mapWires_preserves_cleanSubmodule eΨext (fun q => ?_) Ψ.adjoint hv
    refine ⟨fun j h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      · have hv := congrArg Fin.val h; rw [heΨext_val q] at hv; dsimp only at hv; omega
  have hCneg_ket : ∀ s : Fin (Atot + n) → Bool, cleanPred n s →
      Cneg_ext.eval (ket s) =
        (if s ⟨0, by dsimp [Atot, Abase, a]; omega⟩ then
          -selectPhase n (fun q =>
            if h : q.val < n + 1 then s ⟨1 + q.val, by dsimp [Atot, Abase, a]; omega⟩
            else s ⟨Atot + (q.val - (n + 1)), by dsimp [Atot, Abase, a]; omega⟩)
        else 1) • ket s := by
    intro s hs
    let eCext : Fin ((2 * n + 2) + n) ↪ Fin (Atot + n) := (linearCnegEmb n 4).trans eBase
    have hCeq : Cneg_ext.toCLM = (Cneg.mapWires eCext).toCLM := by
      dsimp only [Cneg_ext, Cneg', eCext]; rw [toCLM_mapWires_mapWires]
    have heCval : ∀ q : Fin ((2 * n + 2) + n), (eCext q).val =
        if q.val < n + 2 then q.val
        else if q.val < 2 * n + 2 then 1 + (n + 1 + 4) + (q.val - (n + 2))
        else Atot + (q.val - (2 * n + 2)) := by
      intro q
      change (eBase ((linearCnegEmb n 4) q)).val = _
      have hl : (linearCnegEmb n 4) q =
          if h1 : q.val < n + 2 then ⟨q.val, by omega⟩
          else if h2 : q.val < 2 * n + 2 then
            ⟨1 + (n + 1 + 4) + (q.val - (n + 2)), by omega⟩
          else ⟨Abase + (q.val - (2 * n + 2)), by dsimp [Abase, a]; omega⟩ := rfl
      rw [hl, heBase]
      by_cases h1 : q.val < n + 2
      · rw [dite_eq_left h1, ite_eq_left h1,
          dite_eq_left (by change q.val < 1 + (((n + 1) + 4) + n); omega)]
      · rw [dite_eq_right h1, ite_eq_right h1]
        by_cases h2 : q.val < 2 * n + 2
        · rw [dite_eq_left h2, ite_eq_left h2,
            dite_eq_left (by
              change 1 + (n + 1 + 4) + (q.val - (n + 2)) < 1 + (((n + 1) + 4) + n); omega)]
        · rw [dite_eq_right h2, ite_eq_right h2,
            dite_eq_right (by change ¬(Abase + (q.val - (2 * n + 2)) < Abase); omega)]
          dsimp only [Atot, Abase, a]; omega
    have hfan : ∀ j : Fin n, (s ∘ eCext) ⟨n + 2 + j.val, by omega⟩ = false := by
      intro j
      have hidx : eCext ⟨n + 2 + j.val, by omega⟩ =
          ⟨1 + (n + 1 + 4) + j.val, by dsimp [Atot, Abase, a]; omega⟩ := by
        apply Fin.ext; rw [heCval]
        simp [show ¬(n + 2 + j.val < n + 2) by omega, show n + 2 + j.val < 2 * n + 2 by omega]
      simp only [Function.comp_apply, hidx]; exact hs.1 j
    have hCr := hCneg_run (s ∘ eCext) hfan
    have hs0 : (s ∘ eCext) ⟨0, by omega⟩ = s ⟨0, by dsimp [Atot, Abase, a]; omega⟩ := by
      have hidx : eCext ⟨0, by omega⟩ = ⟨0, by dsimp [Atot, Abase, a]; omega⟩ := by
        apply Fin.ext; rw [heCval]; simp
      simp only [Function.comp_apply, hidx]
    have hph : selectPhase n (fun q =>
        if h : q.val < n + 1 then (s ∘ eCext) ⟨1 + q.val, by omega⟩
        else (s ∘ eCext) ⟨2 * n + 2 + (q.val - (n + 1)), by omega⟩) =
        selectPhase n (fun q =>
          if h : q.val < n + 1 then s ⟨1 + q.val, by dsimp [Atot, Abase, a]; omega⟩
          else s ⟨Atot + (q.val - (n + 1)), by dsimp [Atot, Abase, a]; omega⟩) := by
      congr 1; ext q
      by_cases hq : q.val < n + 1
      · rw [dite_eq_left hq, dite_eq_left hq]
        have hidx : eCext ⟨1 + q.val, by omega⟩ =
            ⟨1 + q.val, by dsimp [Atot, Abase, a]; omega⟩ := by
          apply Fin.ext; rw [heCval]; simp [show 1 + q.val < n + 2 by omega]
        simp only [Function.comp_apply, hidx]
      · rw [dite_eq_right hq, dite_eq_right hq]
        have hidx : eCext ⟨2 * n + 2 + (q.val - (n + 1)), by omega⟩ =
            ⟨Atot + (q.val - (n + 1)), by dsimp [Atot, Abase, a]; omega⟩ := by
          apply Fin.ext; rw [heCval]
          simp [show ¬(2 * n + 2 + (q.val - (n + 1)) < n + 2) by omega,
            show ¬(2 * n + 2 + (q.val - (n + 1)) < 2 * n + 2) by omega]
        simp only [Function.comp_apply, hidx]
    rw [hs0, hph] at hCr
    rw [← LayeredCircuit.toCLM_apply, hCeq, LayeredCircuit.toCLM_apply]
    ext w
    rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires, PiLp.smul_apply,
      smul_eq_mul, ket_apply]
    have hmat : ∀ z : Fin ((2 * n + 2) + n) → Bool,
        (Cneg.matrix : Matrix _ _ ℂ) z (s ∘ eCext) =
          if z = s ∘ eCext then
            (if s ⟨0, by dsimp [Atot, Abase, a]; omega⟩ then
              -selectPhase n (fun q =>
                if h : q.val < n + 1 then s ⟨1 + q.val, by dsimp [Atot, Abase, a]; omega⟩
                else s ⟨Atot + (q.val - (n + 1)), by dsimp [Atot, Abase, a]; omega⟩)
            else 1)
          else 0 := by
      intro z
      have := congrArg (fun u : Qubits _ => u.ofLp z) hCr
      rw [LayeredCircuit.eval_ket_apply, PiLp.smul_apply, smul_eq_mul, ket_apply] at this
      simpa [mul_ite] using this
    by_cases hws : w = s
    · subst hws
      have hrefl : AgreeOff eCext w w := fun _ _ => rfl
      rw [ite_eq_left hrefl, hmat (w ∘ eCext), ite_eq_left rfl, ite_eq_left rfl, mul_one]
    · rw [ite_eq_right hws, mul_zero]
      by_cases ha : AgreeOff eCext w s
      · rw [ite_eq_left ha, hmat (w ∘ eCext)]
        have hne : w ∘ eCext ≠ s ∘ eCext := fun hcomp => hws <| by
          ext q
          by_cases hq : ∃ i, eCext i = q
          · rcases hq with ⟨i, rfl⟩; exact congrFun hcomp i
          · exact ha q (fun i hi => hq ⟨i, hi⟩)
        rw [ite_eq_right hne]
      · rw [ite_eq_right ha]
  have hCneg_pres : ∀ v ∈ cleanSubmodule n, Cneg_ext.eval v ∈ cleanSubmodule n := by
    intro v hv
    rw [eq_sum_clean_ket hv, map_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [map_smul]
    by_cases hs : cleanPred n s
    · simp only [hs, decide_true, ↓reduceIte]
      rw [hCneg_ket s hs]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (ket_mem_cleanSubmodule hs))
    · simp [hs]
  have hUext_pres : ∀ v ∈ cleanSubmodule n, U_ext.toCLM v ∈ cleanSubmodule n := by
    intro v hv
    rw [hUext_toCLM]
    simp only [ContinuousLinearMap.comp_apply, LayeredCircuit.toCLM_apply]
    exact hH0_pres _ (hΨadj_pres _ (hCneg_pres _ (hΨ_pres _ (hH0_pres _ hv))))
  let eD : Fin ((2 * n + 4) + n) ↪ Fin (1 + (Atot + n)) :=
    ⟨fun q =>
      if h0 : q.val = 0 then ⟨0, by dsimp [Atot, Abase, a]; omega⟩
      else if h1 : q.val = 1 then ⟨1 + Abase, by dsimp [Atot, Abase, a]; omega⟩
      else if h2 : q.val < n + 4 then ⟨q.val - 1, by dsimp [Atot, Abase, a]; omega⟩
      else if h3 : q.val < 2 * n + 4 then
        ⟨1 + (1 + (n + 1 + 4)) + (q.val - (n + 4)), by dsimp [Atot, Abase, a]; omega⟩
      else ⟨1 + Atot + (q.val - (2 * n + 4)), by dsimp [Atot, Abase, a]; omega⟩,
     by
      intro x y hxy; dsimp only at hxy; have hv := congrArg Fin.val hxy
      split_ifs at hv <;> apply Fin.ext <;> dsimp only [Atot, Abase, a] at hv <;> omega⟩
  have heD : ∀ q : Fin ((2 * n + 4) + n), (eD q).val =
      if q.val = 0 then 0
      else if q.val = 1 then 1 + Abase
      else if q.val < n + 4 then q.val - 1
      else if q.val < 2 * n + 4 then 1 + (1 + (n + 1 + 4)) + (q.val - (n + 4))
      else 1 + Atot + (q.val - (2 * n + 4)) := by
    intro q
    change (if h0 : q.val = 0 then (⟨0, _⟩ : Fin (1 + (Atot + n)))
      else if h1 : q.val = 1 then ⟨1 + Abase, _⟩
      else if h2 : q.val < n + 4 then ⟨q.val - 1, _⟩
      else if h3 : q.val < 2 * n + 4 then ⟨1 + (1 + (n + 1 + 4)) + (q.val - (n + 4)), _⟩
      else ⟨1 + Atot + (q.val - (2 * n + 4)), _⟩).val = _
    split_ifs <;> rfl
  let Dneg_g : LayeredCircuit (1 + (Atot + n)) := Dneg.mapWires eD
  let H0_g : LayeredCircuit (1 + (Atot + n)) := H0_ext.mapWires (Fin.natAddEmb 1)
  let Ψ_g : LayeredCircuit (1 + (Atot + n)) := Ψ_ext.mapWires (Fin.natAddEmb 1)
  let C_ctrlU : LayeredCircuit (1 + (Atot + n)) :=
    (H0_g.append ((Ψ_g.append Dneg_g).append Ψ_g.adjoint)).append H0_g
  have hDneg_g_ket : ∀ (b : Bool) (s : Fin (Atot + n) → Bool), cleanPred n s →
      Dneg_g.eval (stateProjIso (ket (fun _ : Fin 1 => b)) (ket s)) =
        stateProjIso (ket (fun _ : Fin 1 => b))
          (if b then Cneg_ext.eval (ket s) else ket s) := by
    intro b s hs
    let bs : Fin (1 + (Atot + n)) → Bool := Fin.append (fun _ : Fin 1 => b) s
    have hsp : stateProjIso (ket (fun _ : Fin 1 => b)) (ket s) = ket bs := stateProjIso_ket _ _
    have htmp_f : (bs ∘ eD) ⟨1, by omega⟩ = false := by
      have hidx : eD ⟨1, by omega⟩ = Fin.natAdd 1 ⟨Abase, by dsimp [Atot, Abase, a]; omega⟩ := by
        apply Fin.ext; rw [heD]; simp
      simp only [Function.comp_apply, hidx, bs, Fin.append_right]; exact hs.2.1
    have hfan_f : ∀ j : Fin n, (bs ∘ eD) ⟨n + 4 + j.val, by omega⟩ = false := by
      intro j
      have hidx : eD ⟨n + 4 + j.val, by omega⟩ =
          Fin.natAdd 1 ⟨1 + (n + 1 + 4) + j.val, by dsimp [Atot, Abase, a]; omega⟩ := by
        apply Fin.ext; rw [heD]
        simp only [show n + 4 + j.val ≠ 0 by omega, show n + 4 + j.val ≠ 1 by omega,
          show ¬(n + 4 + j.val < n + 4) by omega, show n + 4 + j.val < 2 * n + 4 by omega,
          ↓reduceIte, Fin.val_natAdd]
        omega
      simp only [Function.comp_apply, hidx, bs, Fin.append_right]; exact hs.1 j
    have hDr := hDneg_run (bs ∘ eD) htmp_f hfan_f
    have hbg : (bs ∘ eD) ⟨0, by omega⟩ = b := by
      have hidx : eD ⟨0, by omega⟩ = Fin.castAdd (Atot + n) 0 := by
        apply Fin.ext; rw [heD]; simp
      simp only [Function.comp_apply, hidx, bs, Fin.append_left]
    have hbc0 : (bs ∘ eD) ⟨2, by omega⟩ = s ⟨0, by dsimp [Atot, Abase, a]; omega⟩ := by
      have hidx : eD ⟨2, by omega⟩ = Fin.natAdd 1 ⟨0, by dsimp [Atot, Abase, a]; omega⟩ := by
        apply Fin.ext; rw [heD]; simp [show 2 < n + 4 by omega]
      simp only [Function.comp_apply, hidx, bs, Fin.append_right]
    have hbph : selectPhase n (fun q =>
        if h : q.val < n + 1 then (bs ∘ eD) ⟨3 + q.val, by omega⟩
        else (bs ∘ eD) ⟨2 * n + 4 + (q.val - (n + 1)), by omega⟩) =
        selectPhase n (fun q =>
          if h : q.val < n + 1 then s ⟨1 + q.val, by dsimp [Atot, Abase, a]; omega⟩
          else s ⟨Atot + (q.val - (n + 1)), by dsimp [Atot, Abase, a]; omega⟩) := by
      congr 1; ext q
      by_cases hq : q.val < n + 1
      · rw [dite_eq_left hq, dite_eq_left hq]
        have hidx : eD ⟨3 + q.val, by omega⟩ =
            Fin.natAdd 1 ⟨1 + q.val, by dsimp [Atot, Abase, a]; omega⟩ := by
          apply Fin.ext; rw [heD]
          simp only [show 3 + q.val ≠ 0 by omega, show 3 + q.val ≠ 1 by omega,
            show 3 + q.val < n + 4 by omega, ↓reduceIte, Fin.val_natAdd]
          omega
        simp only [Function.comp_apply, hidx, bs, Fin.append_right]
      · rw [dite_eq_right hq, dite_eq_right hq]
        have hidx : eD ⟨2 * n + 4 + (q.val - (n + 1)), by omega⟩ =
            Fin.natAdd 1 ⟨Atot + (q.val - (n + 1)), by dsimp [Atot, Abase, a]; omega⟩ := by
          apply Fin.ext; rw [heD]
          simp only [show 2 * n + 4 + (q.val - (n + 1)) ≠ 0 by omega,
            show 2 * n + 4 + (q.val - (n + 1)) ≠ 1 by omega,
            show ¬(2 * n + 4 + (q.val - (n + 1)) < n + 4) by omega,
            show ¬(2 * n + 4 + (q.val - (n + 1)) < 2 * n + 4) by omega, ↓reduceIte, Fin.val_natAdd]
          omega
        simp only [Function.comp_apply, hidx, bs, Fin.append_right]
    rw [hbg, hbc0, hbph] at hDr
    rw [hsp]
    have hD_eval : Dneg_g.eval (ket bs) =
        (if b && s ⟨0, by dsimp [Atot, Abase, a]; omega⟩ then
          -selectPhase n (fun q =>
            if h : q.val < n + 1 then s ⟨1 + q.val, by dsimp [Atot, Abase, a]; omega⟩
            else s ⟨Atot + (q.val - (n + 1)), by dsimp [Atot, Abase, a]; omega⟩)
        else 1) • ket bs := by
      ext w
      rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires, PiLp.smul_apply,
        smul_eq_mul, ket_apply]
      have hmat : ∀ z : Fin ((2 * n + 4) + n) → Bool,
          (Dneg.matrix : Matrix _ _ ℂ) z (bs ∘ eD) =
            if z = bs ∘ eD then
              (if b && s ⟨0, by dsimp [Atot, Abase, a]; omega⟩ then
                -selectPhase n (fun q =>
                  if h : q.val < n + 1 then s ⟨1 + q.val, by dsimp [Atot, Abase, a]; omega⟩
                  else s ⟨Atot + (q.val - (n + 1)), by dsimp [Atot, Abase, a]; omega⟩)
              else 1)
            else 0 := by
        intro z
        have := congrArg (fun u : Qubits _ => u.ofLp z) hDr
        rw [LayeredCircuit.eval_ket_apply, PiLp.smul_apply, smul_eq_mul, ket_apply] at this
        simpa [mul_ite] using this
      by_cases hws : w = bs
      · subst hws
        have hrefl : AgreeOff eD bs bs := fun _ _ => rfl
        rw [ite_eq_left hrefl, hmat (bs ∘ eD), ite_eq_left rfl, ite_eq_left rfl, mul_one]
      · rw [ite_eq_right hws, mul_zero]
        by_cases ha : AgreeOff eD w bs
        · rw [ite_eq_left ha, hmat (w ∘ eD)]
          have hne : w ∘ eD ≠ bs ∘ eD := fun hcomp => hws <| by
            ext q
            by_cases hq : ∃ i, eD i = q
            · rcases hq with ⟨i, rfl⟩; exact congrFun hcomp i
            · exact ha q (fun i hi => hq ⟨i, hi⟩)
          rw [ite_eq_right hne]
        · rw [ite_eq_right ha]
    rw [hD_eval]
    cases b
    · simp [hsp]
    · simp only [Bool.true_and, ↓reduceIte, hCneg_ket s hs, map_smul, hsp]
  have hDneg_g_sub : ∀ (b : Bool) (v : Qubits (Atot + n)), v ∈ cleanSubmodule n →
      Dneg_g.eval (stateProjIso (ket (fun _ : Fin 1 => b)) v) =
        stateProjIso (ket (fun _ : Fin 1 => b)) (if b then Cneg_ext.eval v else v) := by
    intro b v hv
    rw [eq_sum_clean_ket hv, map_sum, map_sum]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, map_sum, map_smul]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : cleanPred n s
      · simp only [hs, decide_true, ↓reduceIte]
        simpa using congrArg (v.ofLp s • ·) (hDneg_g_ket false s hs)
      · simp [hs]
    · simp only [↓reduceIte, map_sum, map_smul]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : cleanPred n s
      · simp only [hs, decide_true, ↓reduceIte]
        simpa using congrArg (v.ofLp s • ·) (hDneg_g_ket true s hs)
      · simp [hs]
  have hΨg_adj_eval : ∀ (b : Bool) (v : Qubits (Atot + n)),
      Ψ_g.adjoint.eval (stateProjIso (ket (fun _ : Fin 1 => b)) v) =
        stateProjIso (ket (fun _ : Fin 1 => b)) (Ψ_ext.adjoint.eval v) := by
    intro b v
    rw [← LayeredCircuit.toCLM_apply, ← toCLM_mapWires_adjoint, LayeredCircuit.toCLM_apply]
    exact eval_mapWires_natAdd_stateProjIso Ψ_ext.adjoint _ v
  refine ⟨U_ext, C_ctrlU, ?_, ?_, hUext_spue, hUext_pres, ?_, ?_⟩
  · simp only [C_ctrlU, H0_g, Ψ_g, Dneg_g, H0_ext, Ψ_ext, H0, Ψ',
      LayeredCircuit.depth_append, LayeredCircuit.depth_mapWires, LayeredCircuit.depth_adjoint,
      LayeredCircuit.depth_single]
    omega
  · simp only [C_ctrlU, H0_g, Ψ_g, Dneg_g, H0_ext, Ψ_ext, H0, Ψ',
      LayeredCircuit.size_append, LayeredCircuit.size_mapWires, LayeredCircuit.size_adjoint,
      LayeredCircuit.size_single]
    omega
  · intro v hv
    simp only [C_ctrlU, LayeredCircuit.eval_append]
    rw [eval_mapWires_natAdd_stateProjIso, eval_mapWires_natAdd_stateProjIso,
      hDneg_g_sub false _ (hΨ_pres _ (hH0_pres v hv))]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hΨg_adj_eval, eval_mapWires_natAdd_stateProjIso]
    congr 1
    have hΨinv : Ψ_ext.adjoint.eval (Ψ_ext.eval (H0_ext.eval v)) = H0_ext.eval v := by
      simp
    have hH0inv : H0_ext.eval (H0_ext.eval v) = v := by
      have hH0_adj : ContinuousLinearMap.adjoint H0.toCLM = H0.toCLM := by
        rw [H0.toCLM_eq_matrixToCLM, matrixToCLM_adjoint]
        congr 1; ext y x
        rw [Matrix.conjTranspose_apply, LayeredCircuit.matrix_single,
          placed1_matrix_apply, placed1_matrix_apply]
        have hiff : (∀ j : Fin (Abase + n), j ≠ 0 → x j = y j) ↔
            ∀ j : Fin (Abase + n), j ≠ 0 → y j = x j :=
          ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
        by_cases hc : ∀ j : Fin (Abase + n), j ≠ 0 → y j = x j
        · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
          cases x 0 <;> cases y 0 <;> simp [Gate.hadamard_apply]
        · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc, star_zero]
      have hH0e_adj : ContinuousLinearMap.adjoint H0_ext.toCLM = H0_ext.toCLM :=
        LayeredCircuit.toCLM_mapWires_adjoint_self eBase H0 hH0_adj
      have hu := (Unitary.mem_iff.mp H0_ext.toCLM_mem_unitary).1
      rw [ContinuousLinearMap.star_eq_adjoint, hH0e_adj] at hu
      have h := congrArg (fun T : Qubits (Atot + n) →L[ℂ] Qubits (Atot + n) => T v) hu
      simpa [mul_apply_eq_comp, LayeredCircuit.toCLM_apply] using h
    rw [hΨinv, hH0inv]
  · intro v hv
    simp only [C_ctrlU, LayeredCircuit.eval_append]
    rw [eval_mapWires_natAdd_stateProjIso, eval_mapWires_natAdd_stateProjIso,
      hDneg_g_sub true _ (hΨ_pres _ (hH0_pres v hv))]
    simp only [↓reduceIte]
    rw [hΨg_adj_eval, eval_mapWires_natAdd_stateProjIso, hUext_toCLM]
    simp only [ContinuousLinearMap.comp_apply, LayeredCircuit.toCLM_apply]

/-- Part 2: Controlled reflection `C_ctrlR` realizing `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ (2 Π Π† - I)`
on `cleanSubmodule n`. -/
private theorem exists_ctrlReflect_clean (n : ℕ) :
    let Atot := (1 + (((n + 1) + 4) + n)) + 3
    let Pi_ext : Qubits n →L[ℂ] Qubits (Atot + n) := stateProjIso (zeroKet Atot)
    let R_ext : Qubits (Atot + n) →L[ℂ] Qubits (Atot + n) :=
      (2 : ℂ) • (Pi_ext ∘L ContinuousLinearMap.adjoint Pi_ext) - 1
    ∃ C_ctrlR : LayeredCircuit (1 + (Atot + n)),
      C_ctrlR.depth ≤ 36 * Nat.log 2 (2 * n + 7) + 28 ∧
      C_ctrlR.size ≤ 56 * n + 224 ∧
      (∀ v ∈ cleanSubmodule n, R_ext v ∈ cleanSubmodule n) ∧
      (∀ v ∈ cleanSubmodule n,
        C_ctrlR.eval (stateProjIso (ket (fun _ : Fin 1 => false)) v) =
          stateProjIso (ket (fun _ : Fin 1 => false)) v) ∧
      (∀ v ∈ cleanSubmodule n,
        C_ctrlR.eval (stateProjIso (ket (fun _ : Fin 1 => true)) v) =
          stateProjIso (ket (fun _ : Fin 1 => true)) (R_ext v)) := by
  intro Atot Pi_ext R_ext
  let a := ((n + 1) + 4) + n
  let Abase := 1 + a
  rcases exists_ctrlReflectZero Abase with ⟨Crefl, hCrefl_d, hCrefl_s, hCrefl_run⟩
  have hR_ket : ∀ s : Fin (Atot + n) → Bool,
      R_ext (ket s) =
        (if ∀ i : Fin Atot, s (Fin.castAdd n i) = false then (1 : ℂ) else -1) • ket s := by
    intro s
    have hP : (Pi_ext ∘L ContinuousLinearMap.adjoint Pi_ext) (ket s) =
        if ∀ i : Fin Atot, s (Fin.castAdd n i) = false then ket s else 0 := by
      ext w
      rw [ContinuousLinearMap.comp_apply]
      dsimp only [Pi_ext]
      rw [stateProjIso_apply, zeroKet_eq_ket, ket_apply]
      have hadj : ∀ x : Fin n → Bool,
          (ContinuousLinearMap.adjoint (stateProjIso (ket (fun _ : Fin Atot => false)))
            (ket s)).ofLp x =
            if (∀ i : Fin Atot, s (Fin.castAdd n i) = false) ∧
                (fun j : Fin n => s (Fin.natAdd Atot j)) = x then 1 else 0 := by
        intro x
        have hi : (ContinuousLinearMap.adjoint (stateProjIso (ket (fun _ : Fin Atot => false)))
            (ket s)).ofLp x =
            inner ℂ (ket x) (ContinuousLinearMap.adjoint
              (stateProjIso (ket (fun _ : Fin Atot => false))) (ket s)) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single x]
          · simp [ket_apply]
          · intro y _ hne; simp [ket_apply, hne]
          · intro hm; exact (hm (Finset.mem_univ x)).elim
        rw [hi, ContinuousLinearMap.adjoint_inner_right, stateProjIso_ket,
          EuclideanSpace.inner_eq_star_dotProduct]
        have hket_in : ∀ (a₁ a₂ : Fin (Atot + n) → Bool),
            dotProduct (ket a₂).ofLp (star (ket a₁).ofLp) = if a₁ = a₂ then 1 else 0 := by
          intro a₁ a₂
          rw [dotProduct, Finset.sum_eq_single a₁]
          · by_cases h : a₁ = a₂ <;> simp [ket_apply, h]
          · intro z _ hne; simp [ket_apply, hne]
          · intro hm; exact (hm (Finset.mem_univ a₁)).elim
        rw [hket_in]
        have heq_iff : Fin.append (fun _ : Fin Atot => false) x = s ↔
            (∀ i : Fin Atot, s (Fin.castAdd n i) = false) ∧
              (fun j : Fin n => s (Fin.natAdd Atot j)) = x := by
          constructor
          · intro h; subst h; exact ⟨fun _ => by simp [Fin.append_left],
              funext fun _ => by simp [Fin.append_right]⟩
          · rintro ⟨hL, hR⟩
            apply (splitBitsEquiv Atot n).injective
            exact Prod.ext
              (funext fun i => by simp [splitBitsEquiv_apply, Fin.append_left, hL i])
              (funext fun j => by
                simp only [splitBitsEquiv_apply, Fin.append_right]
                exact (congrFun hR j).symm)
        simp only [heq_iff]
      rw [hadj]
      by_cases h1 : ∀ i : Fin Atot, s (Fin.castAdd n i) = false
      · rw [ite_eq_left h1, ket_apply]
        by_cases h2 : (fun i : Fin Atot => w (Fin.castAdd n i)) = fun _ => false
        · rw [ite_eq_left h2, one_mul]
          have hiff : (fun j : Fin n => s (Fin.natAdd Atot j)) =
              (fun j : Fin n => w (Fin.natAdd Atot j)) ↔ w = s := by
            constructor
            · intro hr
              apply (splitBitsEquiv Atot n).injective
              exact Prod.ext
                (funext fun i => by
                  simp only [splitBitsEquiv_apply]
                  rw [congrFun h2 i, h1 i])
                (funext fun j => by
                  simp only [splitBitsEquiv_apply]
                  exact (congrFun hr j).symm)
            · intro h; rw [h]
          by_cases hws : w = s
          · simp [h1, hws]
          · simp [h1, hiff, hws]
        · rw [ite_eq_right h2, zero_mul]
          have hne : w ≠ s := fun h => h2 (funext fun i => by rw [h, h1 i])
          rw [ite_eq_right hne]
      · rw [ite_eq_right h1]; simp [h1]
    dsimp only [R_ext]
    rw [sub_apply, smul_apply, one_apply_eq_self, hP]
    by_cases h1 : ∀ i : Fin Atot, s (Fin.castAdd n i) = false
    · rw [ite_eq_left h1, ite_eq_left h1, two_smul, add_sub_cancel_right, one_smul]
    · rw [ite_eq_right h1, ite_eq_right h1, smul_zero, zero_sub, neg_one_smul]
  have hR_pres : ∀ v ∈ cleanSubmodule n, R_ext v ∈ cleanSubmodule n := by
    intro v hv
    rw [eq_sum_clean_ket hv, map_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [map_smul]
    by_cases hs : cleanPred n s
    · simp only [hs, decide_true, ↓reduceIte]
      rw [hR_ket s]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (ket_mem_cleanSubmodule hs))
    · simp [hs]
  let eR : Fin (1 + (Abase + 2)) ↪ Fin (1 + (Atot + n)) :=
    ⟨fun q =>
      if h : q.val < 1 + Abase then ⟨q.val, by dsimp [Atot, Abase, a]; omega⟩
      else ⟨1 + (Abase + 1) + (q.val - (1 + Abase)), by dsimp [Atot, Abase, a]; omega⟩,
     by
      intro x y hxy; dsimp only at hxy; have hv := congrArg Fin.val hxy
      split_ifs at hv <;> apply Fin.ext <;> dsimp only [Atot, Abase, a] at hv <;> omega⟩
  have heR : ∀ q : Fin (1 + (Abase + 2)), (eR q).val =
      if q.val < 1 + Abase then q.val
      else 1 + (Abase + 1) + (q.val - (1 + Abase)) := by
    intro q
    change (if h : q.val < 1 + Abase then (⟨q.val, _⟩ : Fin (1 + (Atot + n)))
      else ⟨1 + (Abase + 1) + (q.val - (1 + Abase)), _⟩).val = _
    split_ifs <;> rfl
  let C_ctrlR : LayeredCircuit (1 + (Atot + n)) := Crefl.mapWires eR
  have hCctrlR_ket : ∀ (b : Bool) (s : Fin (Atot + n) → Bool), cleanPred n s →
      C_ctrlR.eval (stateProjIso (ket (fun _ : Fin 1 => b)) (ket s)) =
        stateProjIso (ket (fun _ : Fin 1 => b)) (if b then R_ext (ket s) else ket s) := by
    intro b s hs
    let bs : Fin (1 + (Atot + n)) → Bool := Fin.append (fun _ : Fin 1 => b) s
    have hsp : stateProjIso (ket (fun _ : Fin 1 => b)) (ket s) = ket bs := stateProjIso_ket _ _
    have hr1 : (bs ∘ eR) ⟨Abase + 1, by omega⟩ = false := by
      have hidx : eR ⟨Abase + 1, by omega⟩ =
          Fin.natAdd 1 ⟨Abase + 1, by dsimp [Atot, Abase, a]; omega⟩ := by
        apply Fin.ext; rw [heR]; simp [show ¬(Abase + 1 < 1 + Abase) by omega]
      simp only [Function.comp_apply, hidx, bs, Fin.append_right]; exact hs.2.2.1
    have hr2 : (bs ∘ eR) ⟨Abase + 2, by omega⟩ = false := by
      have hidx : eR ⟨Abase + 2, by omega⟩ =
          Fin.natAdd 1 ⟨Abase + 2, by dsimp [Atot, Abase, a]; omega⟩ := by
        apply Fin.ext; rw [heR]; simp [show ¬(Abase + 2 < 1 + Abase) by omega]; omega
      simp only [Function.comp_apply, hidx, bs, Fin.append_right]; exact hs.2.2.2
    have hRr := hCrefl_run (bs ∘ eR) hr1 hr2
    have hb0 : (bs ∘ eR) ⟨0, by omega⟩ = b := by
      have hidx : eR ⟨0, by omega⟩ = Fin.castAdd (Atot + n) 0 := by
        apply Fin.ext; rw [heR]; simp
      simp only [Function.comp_apply, hidx, bs, Fin.append_left]
    have hall_iff : (∀ i : Fin Abase, (bs ∘ eR) ⟨1 + i.val, by omega⟩ = false) ↔
        ∀ i : Fin Atot, s (Fin.castAdd n i) = false := by
      have hstep_i : ∀ i : Fin Abase,
          (bs ∘ eR) ⟨1 + i.val, by omega⟩ =
            s (Fin.castAdd n ⟨i.val, by dsimp [Atot]; omega⟩) := by
        intro i
        have hidx : eR ⟨1 + i.val, by omega⟩ =
            Fin.natAdd 1 (Fin.castAdd n ⟨i.val, by dsimp [Atot]; omega⟩) := by
          apply Fin.ext; rw [heR]; simp [show 1 + i.val < 1 + Abase by omega]
        simp only [Function.comp_apply, hidx, bs, Fin.append_right]
      constructor
      · intro h i
        by_cases hi : i.val < Abase
        · have := h ⟨i.val, hi⟩; rw [hstep_i] at this; exact this
        · have hcase : i.val = Abase ∨ i.val = Abase + 1 ∨ i.val = Abase + 2 := by
            dsimp only [Atot] at i; omega
          rcases hcase with h0 | h1 | h2
          · have : Fin.castAdd n i = ⟨Abase, by dsimp [Atot, Abase, a]; omega⟩ := Fin.ext h0
            rw [this]; exact hs.2.1
          · have : Fin.castAdd n i = ⟨Abase + 1, by dsimp [Atot, Abase, a]; omega⟩ := Fin.ext h1
            rw [this]; exact hs.2.2.1
          · have : Fin.castAdd n i = ⟨Abase + 2, by dsimp [Atot, Abase, a]; omega⟩ := Fin.ext h2
            rw [this]; exact hs.2.2.2
      · intro h i; rw [hstep_i]; exact h ⟨i.val, by dsimp [Atot]; omega⟩
    simp only [hb0, hall_iff] at hRr
    rw [hsp]
    have hR_eval : C_ctrlR.eval (ket bs) =
        (if b then
          if ∀ i : Fin Atot, s (Fin.castAdd n i) = false then (1 : ℂ) else -1
        else 1) • ket bs := by
      ext w
      rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires, PiLp.smul_apply,
        smul_eq_mul, ket_apply]
      have hmat : ∀ z : Fin (1 + (Abase + 2)) → Bool,
          (Crefl.matrix : Matrix _ _ ℂ) z (bs ∘ eR) =
            if z = bs ∘ eR then
              (if b then
                if ∀ i : Fin Atot, s (Fin.castAdd n i) = false then (1 : ℂ) else -1
              else 1)
            else 0 := by
        intro z
        have := congrArg (fun u : Qubits _ => u.ofLp z) hRr
        rw [LayeredCircuit.eval_ket_apply, PiLp.smul_apply, smul_eq_mul, ket_apply] at this
        simpa [mul_ite] using this
      by_cases hws : w = bs
      · subst hws
        have hrefl : AgreeOff eR bs bs := fun _ _ => rfl
        rw [ite_eq_left hrefl, hmat (bs ∘ eR), ite_eq_left rfl, ite_eq_left rfl, mul_one]
      · rw [ite_eq_right hws, mul_zero]
        by_cases ha : AgreeOff eR w bs
        · rw [ite_eq_left ha, hmat (w ∘ eR)]
          have hne : w ∘ eR ≠ bs ∘ eR := fun hcomp => hws <| by
            ext q
            by_cases hq : ∃ i, eR i = q
            · rcases hq with ⟨i, rfl⟩; exact congrFun hcomp i
            · exact ha q (fun i hi => hq ⟨i, hi⟩)
          rw [ite_eq_right hne]
        · rw [ite_eq_right ha]
    rw [hR_eval]
    cases b
    · simp [hsp]
    · simp only [↓reduceIte, hR_ket s, map_smul, hsp]
  have hCctrlR_sub : ∀ (b : Bool) (v : Qubits (Atot + n)), v ∈ cleanSubmodule n →
      C_ctrlR.eval (stateProjIso (ket (fun _ : Fin 1 => b)) v) =
        stateProjIso (ket (fun _ : Fin 1 => b)) (if b then R_ext v else v) := by
    intro b v hv
    rw [eq_sum_clean_ket hv, map_sum, map_sum]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, map_sum, map_smul]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : cleanPred n s
      · simp only [hs, decide_true, ↓reduceIte]
        simpa using congrArg (v.ofLp s • ·) (hCctrlR_ket false s hs)
      · simp [hs]
    · simp only [↓reduceIte, map_sum, map_smul]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : cleanPred n s
      · simp only [hs, decide_true, ↓reduceIte]
        simpa using congrArg (v.ofLp s • ·) (hCctrlR_ket true s hs)
      · simp [hs]
  have hAbase_eq : Abase = 2 * n + 6 := by dsimp [Abase, a]; omega
  refine ⟨C_ctrlR, ?_, ?_, hR_pres,
    fun v hv => by simpa using hCctrlR_sub false v hv,
    fun v hv => by simpa using hCctrlR_sub true v hv⟩
  · rw [LayeredCircuit.depth_mapWires]
    rw [show Abase + 1 = 2 * n + 7 by omega] at hCrefl_d
    exact hCrefl_d
  · rw [LayeredCircuit.size_mapWires]; omega

/-- Concrete log-depth, linear-size, `(2n + 10)`-ancilla GQET circuit on the amplified linear SPUE
of `(1 - ε) L_n`: for any `n ≥ 1`, `ε ∈ [0, 1 - overlapProb n]`, and any polynomial `υ : ℂ[X]`
with `∀ θ, ‖(signalProcessingPoly υ).eval (e^{iθ})‖ ≤ 1`, there exists a `LayeredCircuit`
`G : LayeredCircuit ((2 * n + 10) + n)` of depth
`≤ υ.natDegree * (1022 * Nat.clog 2 n + 72 * Nat.log 2 (n + 3) + 36 * Nat.log 2 (2 * n + 7) + 969)`
`+ 1` and size `≤ υ.natDegree * (781 * n + 1054) + 1`, realizing a PUE
`(G, |0^{2n+10}⟩, |0^{2n+10}⟩)` of
`Polynomial.aeval (matrixToCLM (((1 - ε : ℝ) : ℂ) • linearOp n)) υ`. -/
theorem exists_gqet_circuit_linear_spue {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 - overlapProb n) (υ : ℂ[X])
    (hbound : ∀ θ : ℝ, ‖(signalProcessingPoly υ).eval (Complex.exp (Complex.I * θ))‖ ≤ 1) :
    ∃ G : LayeredCircuit ((2 * n + 10) + n),
      G.depth ≤ υ.natDegree *
        (1022 * Nat.clog 2 n + 72 * Nat.log 2 (n + 3) + 36 * Nat.log 2 (2 * n + 7) + 969) + 1 ∧
      G.size ≤ υ.natDegree * (781 * n + 1054) + 1 ∧
      IsPUE G.toCLM (stateProjIso (zeroKet (2 * n + 10))) (stateProjIso (zeroKet (2 * n + 10)))
        (Polynomial.aeval (matrixToCLM (((1 - ε : ℝ) : ℂ) • linearOp n)) υ) := by
  let Atot := (1 + (((n + 1) + 4) + n)) + 3
  let Pi_ext : Qubits n →L[ℂ] Qubits (Atot + n) := stateProjIso (zeroKet Atot)
  rcases exists_ext_linear_spue_and_ctrlU hn hε0 hε1 with
    ⟨U_ext, C_ctrlU, hUd, hUs, hUext_spue, hUext_pres, hCctrlU_0, hCctrlU_1⟩
  rcases exists_ctrlReflect_clean n with
    ⟨C_ctrlR, hRd, hRs, hR_pres, hCctrlR_0, hCctrlR_1⟩
  let W : Qubits (Atot + n) →L[ℂ] Qubits (Atot + n) := walkOp U_ext.toCLM Pi_ext
  have hW_pres : ∀ v ∈ cleanSubmodule n, W v ∈ cleanSubmodule n := by
    intro v hv
    rw [show W v = ((2 : ℂ) • (Pi_ext ∘L ContinuousLinearMap.adjoint Pi_ext) - 1) (U_ext.toCLM v)
      from walkOp_apply _ _ _]
    exact hR_pres _ (hUext_pres v hv)
  let C_ctrlW : LayeredCircuit (1 + (Atot + n)) := C_ctrlU.append C_ctrlR
  have hCctrlW_0 : ∀ v ∈ cleanSubmodule n,
      C_ctrlW.eval (stateProjIso (ket (fun _ : Fin 1 => false)) v) =
        stateProjIso (ket (fun _ : Fin 1 => false)) v := by
    intro v hv
    rw [LayeredCircuit.eval_append, hCctrlU_0 v hv, hCctrlR_0 v hv]
  have hCctrlW_1 : ∀ v ∈ cleanSubmodule n,
      C_ctrlW.eval (stateProjIso (ket (fun _ : Fin 1 => true)) v) =
        stateProjIso (ket (fun _ : Fin 1 => true)) (W v) := by
    intro v hv
    rw [LayeredCircuit.eval_append, hCctrlU_1 v hv, hCctrlR_1 _ (hUext_pres v hv),
      show W v = ((2 : ℂ) • (Pi_ext ∘L ContinuousLinearMap.adjoint Pi_ext) - 1) (U_ext.toCLM v)
        from walkOp_apply _ _ _]
  rcases exists_gqspCircuit_on_subspace W (cleanSubmodule n) hW_pres C_ctrlW hCctrlW_0 hCctrlW_1
      υ.natDegree (signalProcessingPoly υ) (natDegree_signalProcessingPoly_le υ) hbound with
    ⟨G0, hG0d, hG0s, hG0eval⟩
  have hdim : 1 + (Atot + n) = (2 * n + 10) + n := by dsimp [Atot]; omega
  let eCast : Fin (1 + (Atot + n)) ↪ Fin ((2 * n + 10) + n) := (finCongr hdim).toEmbedding
  let G : LayeredCircuit ((2 * n + 10) + n) := G0.mapWires eCast
  have hCctrlW_d : C_ctrlW.depth ≤
      1022 * Nat.clog 2 n + 72 * Nat.log 2 (n + 3) + 36 * Nat.log 2 (2 * n + 7) + 966 := by
    rw [LayeredCircuit.depth_append]; omega
  have hCctrlW_s : C_ctrlW.size ≤ 781 * n + 1051 := by
    rw [LayeredCircuit.size_append]; omega
  refine ⟨G, ?_, ?_, ?_⟩
  · rw [LayeredCircuit.depth_mapWires]
    exact hG0d.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1)
  · rw [LayeredCircuit.size_mapWires]
    exact hG0s.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1)
  · refine ⟨G.toCLM_mem_unitary, isPartialIsometry_stateProjIso (norm_zeroKet _),
      isPartialIsometry_stateProjIso (norm_zeroKet _), ?_⟩
    apply clm_ext_inner_ket; intro y x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
    have hgqet := adjoint_Pi_comp_aeval_walkOp_comp_Pi hUext_spue.1 υ
    rw [hUext_spue.2] at hgqet
    have h1 : (1 : Qubits n →L[ℂ] Qubits n) ∘L
        Polynomial.aeval (((1 - ε : ℝ) : ℂ) • matrixToCLM (linearOp n)) υ =
        Polynomial.aeval (matrixToCLM (((1 - ε : ℝ) : ℂ) • linearOp n)) υ := by
      rw [matrixToCLM_smul]; rfl
    rw [h1] at hgqet
    have hmem : Pi_ext (ket x) ∈ cleanSubmodule n :=
      stateProjIso_zeroKet_mem_cleanSubmodule (ket x)
    have hstep :
        Polynomial.aeval (matrixToCLM (((1 - ε : ℝ) : ℂ) • linearOp n)) υ (ket x) =
        ContinuousLinearMap.adjoint Pi_ext
          (ContinuousLinearMap.adjoint (stateProjIso (zeroKet 1))
            (G0.toCLM (stateProjIso (zeroKet 1) (Pi_ext (ket x))))) := by
      have h2 := congrArg (fun T : Qubits n →L[ℂ] Qubits n => T (ket x)) hgqet
      rw [← h2]
      change ContinuousLinearMap.adjoint Pi_ext
          (Polynomial.aeval W (signalProcessingPoly υ) (Pi_ext (ket x))) = _
      rw [hG0eval _ hmem]
    have hRHS : inner ℂ (ket y)
        (Polynomial.aeval (matrixToCLM (((1 - ε : ℝ) : ℂ) • linearOp n)) υ (ket x)) =
        inner ℂ (stateProjIso (zeroKet 1) (Pi_ext (ket y)))
          (G0.toCLM (stateProjIso (zeroKet 1) (Pi_ext (ket x)))) := by
      rw [hstep, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    rw [hRHS]
    dsimp only [Pi_ext]
    simp only [zeroKet_eq_ket, stateProjIso_ket, LayeredCircuit.toCLM_apply]
    rw [inner_ket_eval_eq_matrix, inner_ket_eval_eq_matrix, LayeredCircuit.matrix_mapWires]
    have hagree : AgreeOff eCast (Fin.append (fun _ : Fin (2 * n + 10) => false) y)
        (Fin.append (fun _ : Fin (2 * n + 10) => false) x) := by
      intro q hq
      exact (hq ((finCongr hdim).symm q) (by simp [eCast])).elim
    rw [ite_eq_left hagree]
    have hcomp : ∀ z : Fin n → Bool,
        Fin.append (fun _ : Fin (2 * n + 10) => false) z ∘ eCast =
          Fin.append (fun _ : Fin 1 => false) (Fin.append (fun _ : Fin Atot => false) z) := by
      intro z; ext q
      simp only [Function.comp_apply, eCast, Equiv.toEmbedding_apply, finCongr_apply]
      by_cases hq0 : q.val = 0
      · have hL : q = Fin.castAdd (Atot + n) ⟨0, by omega⟩ := Fin.ext hq0
        have hC : Fin.cast hdim q = Fin.castAdd n ⟨0, by omega⟩ := Fin.ext hq0
        rw [hC, Fin.append_left]
        conv_rhs => rw [hL, Fin.append_left]
      · by_cases hq1 : q.val < 1 + Atot
        · have hR : q = Fin.natAdd 1 (Fin.castAdd n ⟨q.val - 1, by omega⟩) :=
            Fin.ext (by simp; omega)
          have hC : Fin.cast hdim q =
              Fin.castAdd n ⟨q.val, by dsimp [Atot] at hq1; omega⟩ := Fin.ext rfl
          rw [hC, Fin.append_left]
          conv_rhs => rw [hR, Fin.append_right, Fin.append_left]
        · have hR : q = Fin.natAdd 1
              (Fin.natAdd Atot ⟨q.val - (1 + Atot), by dsimp [Atot] at q ⊢; omega⟩) :=
            Fin.ext (by simp; omega)
          have hC : Fin.cast hdim q =
              Fin.natAdd (2 * n + 10)
                ⟨q.val - (1 + Atot), by dsimp [Atot] at q ⊢; omega⟩ :=
            Fin.ext (by dsimp [Atot]; omega)
          rw [hC, Fin.append_right]
          conv_rhs => rw [hR, Fin.append_right, Fin.append_right]
    rw [hcomp y, hcomp x]

end

end Papers.arxiv_2603_16527
