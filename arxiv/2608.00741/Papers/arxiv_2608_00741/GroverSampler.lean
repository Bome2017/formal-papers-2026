module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshen Gao, Yongzhen Xu, Shenggen Zheng,
   Lvzhou Li, "Quantum Speedups for Testing Similar Means", arXiv:2608.00741,
   https://arxiv.org/abs/2608.00741. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00741.CayleyOperator
public import Papers.arxiv_2608_00741.CircuitCombinators

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oracle Tensor Post-Composition, Randomized Grover Sampling, and Quantum Quantile Search

This module provides the quantum quantile-search engine (Stage 2 of Kothari–O'Donnell, STOC 2023)
used in the proof of **Lemma 2.5** (`lem: mean estimation`) of Gao–Xu–Zheng–Li, *"Quantum Speedups
for Testing Similar Means"* (`arXiv:2608.00741`), unconditionally under standard Lean axioms:

- `QuantumOracleCircuit.exists_subst_tensor_post`: substitutes an oracle `(U ⊗ I) ∘_post R` (where
  `R` is a fixed ancilla unitary) into a `QuantumOracleCircuit (S × Aux) W` with zero extra queries.
- `hadamardBool`: the single-qubit Hadamard unitary on `EuclideanSpace ℂ Bool`.
- `groverSampleCircuit`: BBHT randomized-iteration Grover sampler with coin-flip damping `a = p/2`,
  satisfying both support preservation (`groverSampleCircuit_support`) and a `≥ 1/8` hit rate on
  the top half of any marked tail (`groverSampleCircuit_hit_ge`).
- `quantum_quantile_search`: fixed-budget `O(1/ε)`-query quantile finder returning `q ≥ 0` such
  that `Pr_p[|Y| > q] ≤ (ε / 100)²` and `q ≤ 192 * T_Q * √(E[Y²] / 17)` (via Belovs' hybrid
  bound), with total failure probability at most `3 / 64`.
-/

public section

namespace Papers.arxiv_2608_00741

open scoped BigOperators ComplexConjugate
open Cslib.Quantum Cslib.Probability.PMF

/-! ### Single-Qubit Hadamard and Zero-Overhead Tensor Post-Composition -/

/-- Single-qubit Hadamard unitary on `EuclideanSpace ℂ Bool`. -/
noncomputable def hadamardBool :
    EuclideanSpace ℂ Bool ≃ₗᵢ[ℂ] EuclideanSpace ℂ Bool :=
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let fwd : EuclideanSpace ℂ Bool → EuclideanSpace ℂ Bool := fun φ ↦
    WithLp.toLp 2 fun b ↦
      match b with
      | false => c * (φ.ofLp false + φ.ofLp true)
      | true => c * (φ.ofLp false - φ.ofLp true)
  have hc2 : c * c = (1 / 2 : ℂ) := by
    have h1 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    have h2 : c * c = (((1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) : ℝ) : ℂ) := by
      simp [c]
    rw [h2, h1]; push_cast; rfl
  have hinv : ∀ φ, fwd (fwd φ) = φ := fun φ ↦ by
    ext b
    cases b
    · change c * (c * (φ.ofLp false + φ.ofLp true) + c * (φ.ofLp false - φ.ofLp true)) =
        φ.ofLp false
      calc c * (c * (φ.ofLp false + φ.ofLp true) + c * (φ.ofLp false - φ.ofLp true))
          = (c * c) * (2 * φ.ofLp false) := by ring
        _ = φ.ofLp false := by rw [hc2]; ring
    · change c * (c * (φ.ofLp false + φ.ofLp true) - c * (φ.ofLp false - φ.ofLp true)) =
        φ.ofLp true
      calc c * (c * (φ.ofLp false + φ.ofLp true) - c * (φ.ofLp false - φ.ofLp true))
          = (c * c) * (2 * φ.ofLp true) := by ring
        _ = φ.ofLp true := by rw [hc2]; ring
  { toFun := fwd
    map_add' := fun φ ψ ↦ by
      ext b; cases b <;> simp only [fwd, PiLp.add_apply] <;> ring
    map_smul' := fun a φ ↦ by
      ext b; cases b <;> simp only [fwd, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring
    invFun := fwd
    left_inv := hinv
    right_inv := hinv
    norm_map' := fun φ ↦ by
      change ‖fwd φ‖ = ‖φ‖
      have hsq : ‖fwd φ‖ ^ 2 = ‖φ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_bool,
          Fintype.sum_bool]
        have hcn : ‖c‖ ^ 2 = (1 / 2 : ℝ) := by
          simp only [c, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hp := norm_add_sq (𝕜 := ℂ) (φ.ofLp false) (φ.ofLp true)
        have hm := norm_sub_sq (𝕜 := ℂ) (φ.ofLp false) (φ.ofLp true)
        change ‖c * (φ.ofLp false - φ.ofLp true)‖ ^ 2 +
            ‖c * (φ.ofLp false + φ.ofLp true)‖ ^ 2 = _
        rw [norm_mul, norm_mul, mul_pow, mul_pow, hcn]
        linarith
      nlinarith [norm_nonneg (fwd φ), norm_nonneg φ] }

/-- Action of `hadamardBool` on `ket false`. -/
theorem hadamardBool_ket_false (b : Bool) :
    (hadamardBool (ket false)).ofLp b = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  cases b <;> simp [hadamardBool, ket_apply]

/-- Zero-overhead substitution of a tensor-post-composed oracle `(U ⊗ I).trans R` into any
`QuantumOracleCircuit (S × Aux) W`: preserves the exact query count and output distribution
up to reassociating `(S × Aux) × OracleMode × W ≃ S × OracleMode × (Aux × W)`. -/
theorem QuantumOracleCircuit.exists_subst_tensor_post {S Aux W : Type*}
    [Fintype S] [Fintype Aux] [Fintype W]
    (C : QuantumOracleCircuit (S × Aux) W)
    (R : EuclideanSpace ℂ (S × Aux) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S × Aux)) :
    ∃ C' : QuantumOracleCircuit S (Aux × W),
      C'.queries = C.queries ∧
      ∀ U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S,
        C'.outputDist U =
          (C.outputDist ((tensorUnitary U (LinearIsometryEquiv.refl ℂ _)).trans R)).map
            (fun p ↦ (p.1.1, p.2.1, (p.1.2, p.2.2))) := by
  classical
  let eSA : ((S × Aux) × OracleMode × W) ≃ (S × OracleMode × (Aux × W)) :=
    { toFun := fun ⟨⟨s, a⟩, m, w⟩ ↦ (s, m, (a, w))
      invFun := fun ⟨s, m, ⟨a, w⟩⟩ ↦ ((s, a), m, w)
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, ⟨_, _⟩⟩ ↦ rfl }
  let eM : (S × OracleMode × (Aux × W)) ≃ (OracleMode × ((S × Aux) × W)) :=
    { toFun := fun ⟨s, m, ⟨a, w⟩⟩ ↦ (m, ((s, a), w))
      invFun := fun ⟨m, ⟨⟨s, a⟩, w⟩⟩ ↦ (s, m, (a, w))
      left_inv := fun ⟨_, _, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl }
  let ctrlModeR (target : OracleMode)
      (V : EuclideanSpace ℂ (S × Aux) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S × Aux)) :
      EuclideanSpace ℂ (S × OracleMode × (Aux × W)) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (S × OracleMode × (Aux × W)) :=
    (reindexUnitary eM).trans
      ((ctrlUnitary fun m ↦ if m = target
          then tensorUnitary V (LinearIsometryEquiv.refl ℂ _)
          else LinearIsometryEquiv.refl ℂ _).trans (reindexUnitary eM.symm))
  have hctrlModeR : ∀ (target : OracleMode)
      (V : EuclideanSpace ℂ (S × Aux) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (S × Aux))
      (φ : EuclideanSpace ℂ (S × Aux)) (m : OracleMode) (w : W),
      ctrlModeR target V (reindexUnitary eSA (prodState φ (ket (m, w)))) =
        reindexUnitary eSA (prodState (if m = target then V φ else φ) (ket (m, w))) := by
    intro target V φ m w
    have h1 : reindexUnitary eM (reindexUnitary eSA (prodState φ (ket (m, w)))) =
        prodState (ket m) (prodState φ (ket w)) := by
      ext ⟨m', ⟨s', a'⟩, w'⟩
      simp only [reindexUnitary_apply, prodState_apply, ket_apply, eM, eSA, Equiv.coe_fn_symm_mk,
        Prod.mk.injEq]
      by_cases hm : m' = m <;> by_cases hw : w' = w <;> simp [hm, hw]
    simp only [ctrlModeR, LinearIsometryEquiv.trans_apply, h1, ctrlUnitary_prodState_ket]
    by_cases hm : m = target
    · simp only [hm, ite_true, tensorUnitary_prodState, LinearIsometryEquiv.coe_refl, id_eq]
      ext ⟨s', m', ⟨a', w'⟩⟩
      simp only [reindexUnitary_apply, prodState_apply, ket_apply, eM, eSA, Equiv.symm_symm,
        Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Prod.mk.injEq]
      by_cases hm' : m' = target <;> by_cases hw' : w' = w <;> simp [hm', hw']
    · simp only [hm, ite_false, LinearIsometryEquiv.coe_refl, id_eq]
      ext ⟨s', m', ⟨a', w'⟩⟩
      simp only [reindexUnitary_apply, prodState_apply, ket_apply, eM, eSA, Equiv.symm_symm,
        Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Prod.mk.injEq]
      by_cases hm' : m' = m <;> by_cases hw' : w' = w <;> simp [hm', hw']
  have horacle_tensor : ∀ (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S)
      (φ : EuclideanSpace ℂ (S × Aux)) (m : OracleMode) (w : W),
      oracleCall U (reindexUnitary eSA (prodState φ (ket (m, w)))) =
        reindexUnitary eSA (prodState
          (match m with
            | OracleMode.id => φ
            | OracleMode.fwd => tensorUnitary U (LinearIsometryEquiv.refl ℂ _) φ
            | OracleMode.inv => tensorUnitary U.symm (LinearIsometryEquiv.refl ℂ _) φ)
          (ket (m, w))) := by
    intro U φ m w
    let fM (v : EuclideanSpace ℂ (S × Aux)) : EuclideanSpace ℂ (S × Aux) :=
      match m with
      | OracleMode.id => v
      | OracleMode.fwd => tensorUnitary U (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Aux)) v
      | OracleMode.inv => tensorUnitary U.symm (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Aux)) v
    change oracleCall U (reindexUnitary eSA (prodState φ (ket (m, w)))) =
      reindexUnitary eSA (prodState (fM φ) (ket (m, w)))
    have hbasis : ∀ (s : S) (a : Aux),
        oracleCall U (reindexUnitary eSA (prodState (ket (s, a)) (ket (m, w)))) =
          reindexUnitary eSA (prodState (fM (ket (s, a))) (ket (m, w))) := by
      intro s a
      have hL : reindexUnitary eSA (prodState (ket (s, a)) (ket (m, w))) =
          prodState (ket s) (ket (m, (a, w))) := by
        ext ⟨s', m', ⟨a', w'⟩⟩
        simp only [reindexUnitary_apply, prodState_apply, ket_apply, eSA, Equiv.coe_fn_symm_mk,
          Prod.mk.injEq]
        by_cases h1 : s' = s <;> by_cases h2 : a' = a <;> by_cases h3 : m' = m <;>
          by_cases h4 : w' = w <;> simp [h1, h2, h3, h4]
      rw [hL, oracleCall_prodState_ket]
      cases m
      · ext ⟨s', m', ⟨a', w'⟩⟩
        simp only [fM, reindexUnitary_apply, prodState_apply, ket_apply, eSA,
          Equiv.coe_fn_symm_mk, Prod.mk.injEq]
        by_cases h1 : s' = s <;> by_cases h2 : a' = a <;> by_cases h3 : m' = OracleMode.id <;>
          by_cases h4 : w' = w <;> simp [h1, h2, h3, h4]
      · have ht : fM (ket (s, a)) = prodState (U (ket s)) (ket a) := by
          dsimp only [fM]
          rw [← prodState_ket, tensorUnitary_prodState, LinearIsometryEquiv.coe_refl, id_eq]
        rw [ht]
        ext ⟨s', m', ⟨a', w'⟩⟩
        simp only [reindexUnitary_apply, prodState_apply, ket_apply, eSA, Equiv.coe_fn_symm_mk,
          Prod.mk.injEq]
        by_cases h2 : a' = a <;> by_cases h3 : m' = OracleMode.fwd <;> by_cases h4 : w' = w <;>
          simp [h2, h3, h4]
      · have ht : fM (ket (s, a)) = prodState (U.symm (ket s)) (ket a) := by
          dsimp only [fM]
          rw [← prodState_ket, tensorUnitary_prodState, LinearIsometryEquiv.coe_refl, id_eq]
        rw [ht]
        ext ⟨s', m', ⟨a', w'⟩⟩
        simp only [reindexUnitary_apply, prodState_apply, ket_apply, eSA, Equiv.coe_fn_symm_mk,
          Prod.mk.injEq]
        by_cases h2 : a' = a <;> by_cases h3 : m' = OracleMode.inv <;> by_cases h4 : w' = w <;>
          simp [h2, h3, h4]
    have hlinL : ∀ v : EuclideanSpace ℂ (S × Aux),
        oracleCall U (reindexUnitary eSA (prodState v (ket (m, w)))) =
          ∑ p : S × Aux, v.ofLp p •
            oracleCall U (reindexUnitary eSA (prodState (ket p) (ket (m, w)))) := fun v ↦ by
      conv_lhs => rw [← sum_smul_ket v]
      rw [prodState_sum_left, map_sum, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by rw [prodState_smul_left, map_smul, map_smul]
    have hlinR : ∀ v : EuclideanSpace ℂ (S × Aux),
        reindexUnitary eSA (prodState (fM v) (ket (m, w))) =
          ∑ p : S × Aux, v.ofLp p • reindexUnitary eSA (prodState (fM (ket p)) (ket (m, w))) :=
      fun v ↦ by
        have hfM : fM v = ∑ p : S × Aux, v.ofLp p • fM (ket p) := by
          cases m
          · exact (sum_smul_ket v).symm
          · dsimp only [fM]
            conv_lhs => rw [← sum_smul_ket v]
            simp only [map_sum, map_smul]
          · dsimp only [fM]
            conv_lhs => rw [← sum_smul_ket v]
            simp only [map_sum, map_smul]
        rw [hfM, prodState_sum_left, map_sum]
        refine Finset.sum_congr rfl fun p _ ↦ by rw [prodState_smul_left, map_smul]
    rw [hlinL φ, hlinR φ]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hbasis p.1 p.2]
  have hfactor : ∀ (U : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S)
      (ψ : EuclideanSpace ℂ ((S × Aux) × OracleMode × W)),
      ctrlModeR OracleMode.fwd R
          (oracleCall U (ctrlModeR OracleMode.inv R.symm (reindexUnitary eSA ψ))) =
        reindexUnitary eSA
          (oracleCall ((tensorUnitary U (LinearIsometryEquiv.refl ℂ _)).trans R) ψ) := by
    intro U ψ
    have hbasis : ∀ (sa : S × Aux) (m : OracleMode) (w : W),
        ctrlModeR OracleMode.fwd R
            (oracleCall U (ctrlModeR OracleMode.inv R.symm (reindexUnitary eSA (ket (sa, m, w))))) =
          reindexUnitary eSA
            (oracleCall ((tensorUnitary U (LinearIsometryEquiv.refl ℂ _)).trans R)
              (ket (sa, m, w))) := by
      intro sa m w
      rw [show ket (sa, m, w) = prodState (ket sa) (ket (m, w)) from (prodState_ket _ _).symm,
        hctrlModeR, horacle_tensor, hctrlModeR, oracleCall_prodState_ket]
      cases m
      · simp
      · simp [LinearIsometryEquiv.trans_apply]
      · simp only [ite_true, reduceCtorEq, ite_false]
        congr 2
        have hsymm : (tensorUnitary U (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Aux))).symm =
            tensorUnitary U.symm (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Aux)) := by
          ext v ⟨s'', a''⟩
          apply congrArg (fun f : EuclideanSpace ℂ (S × Aux) ↦ f.ofLp (s'', a''))
          have hcomp : tensorUnitary U (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Aux))
              (tensorUnitary U.symm (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Aux)) v) = v := by
            conv_lhs => rw [← sum_smul_ket v]
            simp only [map_sum, map_smul]
            conv_rhs => rw [← sum_smul_ket v]
            refine Finset.sum_congr rfl fun ⟨s0, a0⟩ _ ↦ ?_
            rw [← prodState_ket, tensorUnitary_prodState, tensorUnitary_prodState]
            simp
          have := congrArg
            (tensorUnitary U (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Aux))).symm hcomp
          simpa using this.symm
        change tensorUnitary U.symm (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Aux))
          (R.symm (ket sa)) =
          (tensorUnitary U (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Aux))).symm
            (R.symm (ket sa))
        rw [hsymm]
    conv_lhs => rw [← sum_smul_ket ψ]
    conv_rhs => rw [← sum_smul_ket ψ]
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun ⟨sa, m, w⟩ _ ↦ by rw [hbasis sa m w]
  let liftE (V : EuclideanSpace ℂ ((S × Aux) × OracleMode × W) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((S × Aux) × OracleMode × W)) :
      EuclideanSpace ℂ (S × OracleMode × (Aux × W)) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (S × OracleMode × (Aux × W)) :=
    (reindexUnitary eSA.symm).trans (V.trans (reindexUnitary eSA))
  have hliftE : ∀ V ψ, liftE V (reindexUnitary eSA ψ) = reindexUnitary eSA (V ψ) := fun V ψ ↦ by
    have hinv : reindexUnitary eSA.symm (reindexUnitary eSA ψ) = ψ := by
      ext x; simp [reindexUnitary_apply]
    simp only [liftE, LinearIsometryEquiv.trans_apply, hinv]
  by_cases hq0 : C.queries = 0
  · let C' : QuantumOracleCircuit S (Aux × W) :=
      { queries := C.queries
        init := reindexUnitary eSA C.init
        init_norm := by rw [LinearIsometryEquiv.norm_map, C.init_norm]
        step := fun idx ↦ absurd (by omega : idx.1 < 0) (Nat.not_lt_zero _)
        final := liftE C.final }
    refine ⟨C', rfl, fun U ↦ ?_⟩
    set U' := (tensorUnitary U (LinearIsometryEquiv.refl ℂ _)).trans R
    have hrun : C'.run U = reindexUnitary eSA (C.run U') := by
      rw [QuantumOracleCircuit.run_eq, QuantumOracleCircuit.run_eq,
        C'.runPrefix_congr U hq0 le_rfl (by omega), C.runPrefix_congr U' hq0 le_rfl (by omega),
        QuantumOracleCircuit.runPrefix_zero, QuantumOracleCircuit.runPrefix_zero]
      exact hliftE C.final C.init
    ext ⟨s, m, ⟨a, w⟩⟩
    rw [QuantumOracleCircuit.outputDist_apply, hrun, PMF.map_apply, tsum_fintype,
      Finset.sum_eq_single ((s, a), m, w)]
    · simp [QuantumOracleCircuit.outputDist_apply, reindexUnitary_apply, eSA]
    · intro p _ hp
      have hne : (s, m, (a, w)) ≠ (p.1.1, p.2.1, (p.1.2, p.2.2)) := by
        intro hEq; apply hp
        rcases p with ⟨⟨s', a'⟩, m', w'⟩
        simp only [Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl, rfl, rfl⟩; rfl
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hqpos : 1 ≤ C.queries := Nat.pos_of_ne_zero hq0
    let C' : QuantumOracleCircuit S (Aux × W) :=
      { queries := C.queries
        init := reindexUnitary eSA C.init
        init_norm := by rw [LinearIsometryEquiv.norm_map, C.init_norm]
        step := fun idx ↦
          if idx.1 = 0 then (liftE (C.step idx)).trans (ctrlModeR OracleMode.inv R.symm)
          else (ctrlModeR OracleMode.fwd R).trans
            ((liftE (C.step idx)).trans (ctrlModeR OracleMode.inv R.symm))
        final := (ctrlModeR OracleMode.fwd R).trans (liftE C.final) }
    refine ⟨C', rfl, fun U ↦ ?_⟩
    set U' := (tensorUnitary U (LinearIsometryEquiv.refl ℂ _)).trans R
    have hinv : ∀ (t : ℕ) (ht : t ≤ C.queries), 1 ≤ t →
        ctrlModeR OracleMode.fwd R (C'.runPrefix U t ht) =
          reindexUnitary eSA (C.runPrefix U' t ht) := by
      intro t
      induction t with
      | zero => intro _ h; omega
      | succ t ih =>
        intro ht _
        rw [QuantumOracleCircuit.runPrefix_succ, QuantumOracleCircuit.runPrefix_succ]
        by_cases ht0 : t = 0
        · subst ht0
          rw [QuantumOracleCircuit.runPrefix_zero, QuantumOracleCircuit.runPrefix_zero]
          have hst : C'.step ⟨0, ht⟩ =
              (liftE (C.step ⟨0, ht⟩)).trans (ctrlModeR OracleMode.inv R.symm) := by
            simp [C']
          rw [hst, LinearIsometryEquiv.trans_apply]
          change ctrlModeR OracleMode.fwd R
            (oracleCall U (ctrlModeR OracleMode.inv R.symm
              (liftE (C.step ⟨0, ht⟩) (reindexUnitary eSA C.init)))) = _
          rw [hliftE, hfactor]
        · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
          have hst : C'.step ⟨t, ht⟩ = (ctrlModeR OracleMode.fwd R).trans
              ((liftE (C.step ⟨t, ht⟩)).trans (ctrlModeR OracleMode.inv R.symm)) := by
            simp [C', ht0]
          rw [hst, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
          change ctrlModeR OracleMode.fwd R
            (oracleCall U (ctrlModeR OracleMode.inv R.symm
              (liftE (C.step ⟨t, ht⟩)
                (ctrlModeR OracleMode.fwd R (C'.runPrefix U t (Nat.le_of_succ_le ht)))))) = _
          rw [ih (Nat.le_of_succ_le ht) ht1, hliftE, hfactor]
    have hrun : C'.run U = reindexUnitary eSA (C.run U') := by
      rw [QuantumOracleCircuit.run_eq, QuantumOracleCircuit.run_eq]
      change liftE C.final (ctrlModeR OracleMode.fwd R (C'.runPrefix U C.queries le_rfl)) = _
      rw [hinv C.queries le_rfl hqpos, hliftE]
    ext ⟨s, m, ⟨a, w⟩⟩
    rw [QuantumOracleCircuit.outputDist_apply, hrun, PMF.map_apply, tsum_fintype,
      Finset.sum_eq_single ((s, a), m, w)]
    · simp [QuantumOracleCircuit.outputDist_apply, reindexUnitary_apply, eSA]
    · intro p _ hp
      have hne : (s, m, (a, w)) ≠ (p.1.1, p.2.1, (p.1.2, p.2.2)) := by
        intro hEq; apply hp
        rcases p with ⟨⟨s', a'⟩, m', w'⟩
        simp only [Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl, rfl, rfl⟩; rfl
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Randomized-Iteration BBHT Grover Sampler -/

/-- Trigonometric telescoping sum: for `sin (2 θ) ≠ 0`,
`∑_{k=0}^{B-1} sin²((2k+1) θ) = B / 2 - sin (4 B θ) / (4 sin (2 θ))`. -/
private theorem sum_sin_sq_odd_mul (B : ℕ) {θ : ℝ} (hsin : Real.sin (2 * θ) ≠ 0) :
    ∑ k : Fin B, Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 =
      (B : ℝ) / 2 - Real.sin (4 * (B : ℝ) * θ) / (4 * Real.sin (2 * θ)) := by
  have hcos : ∑ k : Fin B, Real.cos ((4 * (k : ℝ) + 2) * θ) * (2 * Real.sin (2 * θ)) =
      Real.sin (4 * (B : ℝ) * θ) := by
    induction B with
    | zero => simp
    | succ B ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      push_cast
      have hdiff : Real.sin (4 * ((B : ℝ) + 1) * θ) - Real.sin (4 * (B : ℝ) * θ) =
          Real.cos ((4 * (B : ℝ) + 2) * θ) * (2 * Real.sin (2 * θ)) := by
        have h1 : 4 * ((B : ℝ) + 1) * θ = (4 * (B : ℝ) + 2) * θ + 2 * θ := by ring
        have h2 : 4 * (B : ℝ) * θ = (4 * (B : ℝ) + 2) * θ - 2 * θ := by ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]
        ring
      linarith
  have hcos_div : ∑ k : Fin B, Real.cos ((4 * (k : ℝ) + 2) * θ) =
      Real.sin (4 * (B : ℝ) * θ) / (2 * Real.sin (2 * θ)) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hsin)]
    · rw [Finset.sum_mul]; exact hcos
  have hterm : ∀ k : Fin B,
      Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 =
        1 / 2 - Real.cos ((4 * (k : ℝ) + 2) * θ) / 2 := fun k ↦ by
    have h2 : (4 * (k : ℝ) + 2) * θ = 2 * ((2 * (k : ℝ) + 1) * θ) := by ring
    rw [h2, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq ((2 * (k : ℝ) + 1) * θ)]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_div, hcos_div]
  ring

/-- Oracle mode schedule for the randomized-iteration Grover sampler `groverSampleCore`. -/
private def groverModeAfter (B : ℕ) (t : ℕ) (k : Fin B) : OracleMode :=
  if t = 0 then OracleMode.id
  else if t = 1 then OracleMode.fwd
  else if t % 2 = 0 then
    if (t - 2) / 2 < k.1 then OracleMode.inv else OracleMode.id
  else
    if (t - 3) / 2 < k.1 then OracleMode.fwd else OracleMode.id

/-- Core randomized-iteration Grover circuit on `S' = (Ω × G) × Bool`: prepares a uniform
superposition over iteration counts `k ∈ Fin B` and applies `(groverIterate A s₀ P)^[k]` to
`A |s₀⟩`, making `2 * (B - 1) + 1` queries to `A`. -/
private noncomputable def groverSampleCore {S' : Type*} [Fintype S'] [DecidableEq S']
    (s₀ : S') (P : EuclideanSpace ℂ S' →L[ℂ] EuclideanSpace ℂ S') (hP : IsOrthogonalProj P)
    (B : ℕ) (hB : 1 ≤ B) : QuantumOracleCircuit S' (Fin B) :=
  let _ : NeZero B := ⟨by omega⟩
  let eK : (S' × OracleMode × Fin B) ≃ (Fin B × (S' × OracleMode)) :=
    { toFun := fun ⟨s, m, k⟩ ↦ (k, (s, m))
      invFun := fun ⟨k, s, m⟩ ↦ (s, m, k)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  let liftK (V : Fin B → (EuclideanSpace ℂ S' ≃ₗᵢ[ℂ] EuclideanSpace ℂ S'))
      (W : Fin B → (EuclideanSpace ℂ OracleMode ≃ₗᵢ[ℂ] EuclideanSpace ℂ OracleMode)) :
      EuclideanSpace ℂ (S' × OracleMode × Fin B) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (S' × OracleMode × Fin B) :=
    (reindexUnitary eK).trans
      ((ctrlUnitary fun k ↦ tensorUnitary (V k) (W k)).trans (reindexUnitary eK.symm))
  { queries := 2 * (B - 1) + 1
    init := ∑ k : Fin B, ((1 / Real.sqrt (B : ℝ) : ℝ) : ℂ) • ket (s₀, OracleMode.id, k)
    init_norm := by
      have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
      have hsq : ‖∑ k : Fin B,
          ((1 / Real.sqrt (B : ℝ) : ℝ) : ℂ) • ket (s₀, OracleMode.id, k)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hcoord : ∀ p : S' × OracleMode × Fin B,
            (∑ k : Fin B, ((1 / Real.sqrt (B : ℝ) : ℝ) : ℂ) •
              ket (s₀, OracleMode.id, k)).ofLp p =
              if p.1 = s₀ ∧ p.2.1 = OracleMode.id then ((1 / Real.sqrt (B : ℝ) : ℝ) : ℂ)
              else 0 := fun ⟨s, m, k⟩ ↦ by
          rw [ofLp_sum, Finset.sum_eq_single k]
          · simp only [ofLp_smul, ket_apply, Prod.mk.injEq, and_true]
            by_cases h : s = s₀ ∧ m = OracleMode.id <;> simp [h]
          · intro j _ hjk
            simp only [ofLp_smul, ket_apply, Prod.mk.injEq]
            have : ¬ (s = s₀ ∧ m = OracleMode.id ∧ k = j) := fun ⟨_, _, h⟩ ↦ hjk h.symm
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hcoord, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single s₀]
        · rw [Finset.sum_eq_single OracleMode.id]
          · simp only [true_and, ite_true, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
              one_pow, Real.sq_sqrt hBpos.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            field_simp
          · intro m _ hm; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro s _ hs
          exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hs]
        · intro h; exact absurd (Finset.mem_univ _) h
      nlinarith [norm_nonneg (∑ k : Fin B,
        ((1 / Real.sqrt (B : ℝ) : ℝ) : ℂ) • ket (s₀, OracleMode.id, k))]
    step := fun idx ↦
      if idx.1 = 0 then
        liftK (fun _ ↦ LinearIsometryEquiv.refl ℂ _)
          (fun k ↦ modeSwap (groverModeAfter B 0 k) (groverModeAfter B 1 k))
      else if idx.1 % 2 = 1 then
        let r := (idx.1 - 1) / 2
        liftK (fun k ↦ if r < k.1 then projRefl P hP else LinearIsometryEquiv.refl ℂ _)
          (fun k ↦ modeSwap (groverModeAfter B idx.1 k) (groverModeAfter B (idx.1 + 1) k))
      else
        let r := (idx.1 - 2) / 2
        liftK (fun k ↦ if r < k.1 then stateRefl (ket s₀) (norm_ket s₀)
            else LinearIsometryEquiv.refl ℂ _)
          (fun k ↦ modeSwap (groverModeAfter B idx.1 k) (groverModeAfter B (idx.1 + 1) k))
    final := liftK (fun _ ↦ LinearIsometryEquiv.refl ℂ _)
      (fun k ↦ modeSwap (groverModeAfter B (2 * (B - 1) + 1) k) OracleMode.id) }

/-- Final state of `groverSampleCore`: uniform superposition over `k : Fin B` of
`(groverIterate A s₀ P)^[k] (A |s₀⟩)`. -/
private theorem groverSampleCore_run {S' : Type*} [Fintype S'] [DecidableEq S']
    (s₀ : S') (P : EuclideanSpace ℂ S' →L[ℂ] EuclideanSpace ℂ S') (hP : IsOrthogonalProj P)
    (B : ℕ) (hB : 1 ≤ B) (A : EuclideanSpace ℂ S' ≃ₗᵢ[ℂ] EuclideanSpace ℂ S') :
    (groverSampleCore s₀ P hP B hB).run A =
      ∑ k : Fin B, ((1 / Real.sqrt (B : ℝ) : ℝ) : ℂ) •
        prodState ((groverIterate A s₀ P hP)^[k.1] (A (ket s₀))) (ket (OracleMode.id, k)) := by
  let _ : NeZero B := ⟨by omega⟩
  let eK : (S' × OracleMode × Fin B) ≃ (Fin B × (S' × OracleMode)) :=
    { toFun := fun ⟨s, m, k⟩ ↦ (k, (s, m))
      invFun := fun ⟨k, s, m⟩ ↦ (s, m, k)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  let liftK (V : Fin B → (EuclideanSpace ℂ S' ≃ₗᵢ[ℂ] EuclideanSpace ℂ S'))
      (W : Fin B → (EuclideanSpace ℂ OracleMode ≃ₗᵢ[ℂ] EuclideanSpace ℂ OracleMode)) :
      EuclideanSpace ℂ (S' × OracleMode × Fin B) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (S' × OracleMode × Fin B) :=
    (reindexUnitary eK).trans
      ((ctrlUnitary fun k ↦ tensorUnitary (V k) (W k)).trans (reindexUnitary eK.symm))
  have hliftK : ∀ V W (φ : EuclideanSpace ℂ S') (m : OracleMode) (k : Fin B),
      liftK V W (prodState φ (ket (m, k))) =
        prodState (V k φ) (prodState (W k (ket m)) (ket k)) := by
    intro V W φ m k
    simp only [liftK, LinearIsometryEquiv.trans_apply]
    have h1 : reindexUnitary eK (prodState φ (ket (m, k))) =
        prodState (ket k) (prodState φ (ket m)) := by
      ext ⟨k', s', m'⟩
      simp only [reindexUnitary_apply, prodState_apply, ket_apply, eK, Equiv.coe_fn_symm_mk,
        Prod.mk.injEq]
      by_cases hk : k' = k <;> by_cases hm : m' = m <;> simp [hk, hm]
    rw [h1, ctrlUnitary_prodState_ket, tensorUnitary_prodState]
    ext ⟨s', m', k'⟩
    simp only [reindexUnitary_apply, prodState_apply, ket_apply, eK, Equiv.symm_symm,
      Equiv.coe_fn_mk]
    ring
  have hq : (groverSampleCore s₀ P hP B hB).queries = 2 * (B - 1) + 1 := rfl
  have hloop : ∀ (r : ℕ) (hr : r ≤ B - 1),
      (groverSampleCore s₀ P hP B hB).runPrefix A (2 * r + 1) (by rw [hq]; omega) =
        ∑ k : Fin B, ((1 / Real.sqrt (B : ℝ) : ℝ) : ℂ) •
          prodState ((groverIterate A s₀ P hP)^[min r k.1] (A (ket s₀)))
            (ket (groverModeAfter B (2 * r + 1) k, k)) := by
    intro r
    induction r with
    | zero =>
      intro hr
      simp only [Nat.mul_zero, zero_add, Nat.zero_min, Function.iterate_zero_apply]
      rw [QuantumOracleCircuit.runPrefix_succ, QuantumOracleCircuit.runPrefix_zero]
      have hst : (groverSampleCore s₀ P hP B hB).step ⟨0, by rw [hq]; omega⟩ =
          liftK (fun _ ↦ LinearIsometryEquiv.refl ℂ _)
            (fun k ↦ modeSwap (groverModeAfter B 0 k) (groverModeAfter B 1 k)) := by
        simp [groverSampleCore, liftK, eK]
      rw [hst]
      change oracleCall A (liftK _ _
        (∑ k : Fin B, ((1 / Real.sqrt (B : ℝ) : ℝ) : ℂ) • ket (s₀, OracleMode.id, k))) = _
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      rw [show ket (s₀, OracleMode.id, k) = prodState (ket s₀) (ket (OracleMode.id, k))
        from (prodState_ket _ _).symm, hliftK, LinearIsometryEquiv.coe_refl, id_eq]
      have hm0 : groverModeAfter B 0 k = OracleMode.id := rfl
      have hm1 : groverModeAfter B 1 k = OracleMode.fwd := rfl
      rw [hm0, modeSwap_ket, hm1, prodState_ket, oracleCall_prodState_ket]
    | succ r ih =>
      intro hr
      have hr' : r ≤ B - 1 := by omega
      have hstep_eq : 2 * (r + 1) + 1 = (2 * r + 1 + 1) + 1 := by ring
      rw [(groverSampleCore s₀ P hP B hB).runPrefix_congr A hstep_eq (by rw [hq]; omega)
        (by rw [hq]; omega), QuantumOracleCircuit.runPrefix_succ,
        QuantumOracleCircuit.runPrefix_succ, ih hr']
      have hst1 : (groverSampleCore s₀ P hP B hB).step ⟨2 * r + 1, by rw [hq]; omega⟩ =
          liftK (fun k ↦ if r < k.1 then projRefl P hP else LinearIsometryEquiv.refl ℂ _)
            (fun k ↦ modeSwap (groverModeAfter B (2 * r + 1) k)
              (groverModeAfter B (2 * r + 2) k)) := by
        simp [groverSampleCore, liftK, eK, show (2 * r + 1) % 2 = 1 by omega]
      have hst2 : (groverSampleCore s₀ P hP B hB).step ⟨2 * r + 1 + 1, by rw [hq]; omega⟩ =
          liftK (fun k ↦ if r < k.1 then stateRefl (ket s₀) (norm_ket s₀)
              else LinearIsometryEquiv.refl ℂ _)
            (fun k ↦ modeSwap (groverModeAfter B (2 * r + 2) k)
              (groverModeAfter B (2 * r + 3) k)) := by
        simp [groverSampleCore, liftK, eK, show (2 * r + 1 + 1) % 2 ≠ 1 by omega]
      rw [hst1, hst2]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      rw [hliftK, modeSwap_ket, prodState_ket, oracleCall_prodState_ket,
        hliftK, modeSwap_ket, prodState_ket, oracleCall_prodState_ket]
      have hm2 : groverModeAfter B (2 * r + 2) k =
          if r < k.1 then OracleMode.inv else OracleMode.id := by
        simp [groverModeAfter, show 2 * r + 2 ≠ 1 by omega, show (2 * r + 2) % 2 = 0 by omega]
      have hm3 : groverModeAfter B (2 * r + 3) k =
          if r < k.1 then OracleMode.fwd else OracleMode.id := by
        simp [groverModeAfter, show 2 * r + 3 ≠ 1 by omega]
      rw [show 2 * (r + 1) + 1 = 2 * r + 3 by ring]
      by_cases hlt : r < k.1
      · simp only [hlt, ite_true, hm2, hm3]
        rw [Nat.min_eq_left hlt.le, Nat.min_eq_left hlt, Function.iterate_succ_apply',
          groverIterate_eq_comp]
      · simp only [hlt, ite_false, hm2, hm3, LinearIsometryEquiv.coe_refl, id_eq]
        rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
  rw [QuantumOracleCircuit.run_eq]
  change liftK (fun _ ↦ LinearIsometryEquiv.refl ℂ _)
      (fun k ↦ modeSwap (groverModeAfter B (2 * (B - 1) + 1) k) OracleMode.id)
      ((groverSampleCore s₀ P hP B hB).runPrefix A (2 * (B - 1) + 1) le_rfl) = _
  rw [hloop (B - 1) le_rfl, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, hliftK, LinearIsometryEquiv.coe_refl, id_eq, modeSwap_ket, prodState_ket,
    Nat.min_eq_right (by omega : k.1 ≤ B - 1)]

/-- **BBHT randomized-iteration Grover sampler** with coin-flip damping on `Ω × G`:
given a predicate `P : Ω → Prop` and budget `B ≥ 1`, produces a circuit using `2 * (B - 1) + 1`
queries to `U` whose outputs satisfy:
1. Support preservation: every output `(ω, g, m, b, k)` with nonzero probability
   satisfies `ω ∈ p.support`.
2. Hit-top-half guarantee: for any subset `S_top ⊆ {ω | P ω}` with `Pr_p[S_top] ≥ Pr_p[P] / 2`
   and `1 ≤ B * √(Pr_p[P])`, `Pr[ω ∈ S_top ∧ b = true] ≥ 1 / 8`. -/
theorem exists_groverSampleCircuit {Ω G : Type} [Fintype Ω] [DecidableEq Ω]
    [Fintype G] [DecidableEq G] (init : Ω × G) (P : Ω → Prop)
    (B : ℕ) (hB : 1 ≤ B) :
    ∃ C : QuantumOracleCircuit (Ω × G) (Bool × Fin B),
      C.queries = 2 * (B - 1) + 1 ∧
      (∀ (p : PMF Ω) (U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)),
        IsPurifiedOracle p init U →
        ∀ x : (Ω × G) × OracleMode × (Bool × Fin B),
          0 < (C.outputDist U x).toReal → x.1.1 ∈ p.support) ∧
      (∀ (p : PMF Ω) (U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)),
        IsPurifiedOracle p init U →
        ∀ (S_top : Ω → Prop),
          (∀ ω, S_top ω → P ω) →
          let pg := (p.toOuterMeasure {ω | P ω}).toReal
          0 < pg →
          pg / 2 ≤ (p.toOuterMeasure {ω | S_top ω}).toReal →
          1 ≤ (B : ℝ) * Real.sqrt pg →
          (1 / 8 : ℝ) ≤ ((C.outputDist U).toOuterMeasure
            {x | S_top x.1.1 ∧ x.2.2.1 = true}).toReal) := by
  classical
  let s₀ : (Ω × G) × Bool := (init, false)
  let Q : EuclideanSpace ℂ ((Ω × G) × Bool) →L[ℂ] EuclideanSpace ℂ ((Ω × G) × Bool) :=
    predProj (fun x : (Ω × G) × Bool ↦ decide (P x.1.1 ∧ x.2 = true))
  have hQ : IsOrthogonalProj Q := isOrthogonalProj_predProj _
  let core := groverSampleCore s₀ Q hQ B hB
  let R := tensorUnitary (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Ω × G))) hadamardBool
  obtain ⟨C, hq, hout⟩ := QuantumOracleCircuit.exists_subst_tensor_post core R
  refine ⟨C, hq, fun p U hU x hx ↦ ?_, fun p U hU S_top hsub hpg_pos htop hB_ge ↦ ?_⟩
  · -- Support preservation
    rcases isPurifiedOracle_iff.mp hU with ⟨φ, _, hU_eq⟩
    let A := (tensorUnitary U (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Bool))).trans R
    have hA_supp : ∀ ω : Ω, ω ∉ p.support → ∀ (g : G) (b : Bool),
        (A (ket s₀)).ofLp ((ω, g), b) = 0 := by
      intro ω hω g b
      have hp0 : (p ω).toReal = 0 := by
        have : p ω = 0 := by simpa [PMF.mem_support_iff] using hω
        simp [this]
      have hA_eq : A (ket s₀) = prodState (U (ket init)) (hadamardBool (ket false)) := by
        simp only [A, R, s₀, LinearIsometryEquiv.trans_apply, ← prodState_ket,
          tensorUnitary_prodState, LinearIsometryEquiv.coe_refl, id_eq]
      rw [hA_eq, prodState_apply, hU_eq, ofLp_sum, Finset.sum_eq_single ω]
      · simp [hp0]
      · intro ω' _ hne; simp [prodState_apply, ket_apply, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hG_pres : ∀ (k : ℕ) (ω : Ω), ω ∉ p.support → ∀ (g : G) (b : Bool),
        ((groverIterate A s₀ Q hQ)^[k] (A (ket s₀))).ofLp ((ω, g), b) = 0 := by
      intro k
      induction k with
      | zero => exact hA_supp
      | succ k ih =>
        intro ω hω g b
        rw [Function.iterate_succ_apply']
        set v := (groverIterate A s₀ Q hQ)^[k] (A (ket s₀))
        have h1 : (projRefl Q hQ v).ofLp ((ω, g), b) = 0 := by
          rw [projRefl_apply, PiLp.sub_apply, PiLp.smul_apply]
          have hQ0 : (Q v).ofLp ((ω, g), b) = 0 := by
            simp only [Q, predProj_apply, ih ω hω g b, ite_self]
          rw [ih ω hω g b, hQ0]; simp
        rw [groverIterate_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
          hA_supp ω hω g b, h1]
        simp
    -- Unpack `hx : 0 < (C.outputDist U x).toReal`
    by_contra hnot
    rcases x with ⟨⟨ω, g⟩, m, ⟨b, k⟩⟩
    have hzero : C.outputDist U ((ω, g), m, (b, k)) = 0 := by
      rw [hout U, PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : ((ω, g), m, (b, k)) = (y.1.1, y.2.1, (y.1.2, y.2.2))
      · rcases y with ⟨⟨⟨ω', g'⟩, b'⟩, m', k'⟩
        simp only [Prod.mk.injEq] at hy
        rcases hy with ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
        simp only [ite_true]
        rw [QuantumOracleCircuit.outputDist_apply, groverSampleCore_run]
        have hamp : (∑ j : Fin B, ((1 / Real.sqrt (B : ℝ) : ℝ) : ℂ) •
            prodState ((groverIterate A s₀ Q hQ)^[j.1] (A (ket s₀)))
              (ket (OracleMode.id, j))).ofLp (((ω, g), b), m, k) = 0 := by
          rw [ofLp_sum, Finset.sum_eq_single k]
          · simp only [ofLp_smul, prodState_apply]
            rw [hG_pres k.1 ω hnot g b, zero_mul, mul_zero]
          · intro j _ hjk; simp [prodState_apply, ket_apply, hjk.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hamp]; simp
      · simp [hy]
    rw [hzero] at hx
    simp at hx
  · -- Hit-top-half guarantee `≥ 1 / 8`
    set pg := (p.toOuterMeasure {ω | P ω}).toReal
    rcases isPurifiedOracle_iff.mp hU with ⟨φ, hφ_norm, hU_eq⟩
    let A := (tensorUnitary U (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ Bool))).trans R
    have hA_eq : A (ket s₀) = prodState (U (ket init)) (hadamardBool (ket false)) := by
      simp only [A, R, s₀, LinearIsometryEquiv.trans_apply, ← prodState_ket,
        tensorUnitary_prodState, LinearIsometryEquiv.coe_refl, id_eq]
    have hslice_sq : ∀ ω : Ω, ∑ g : G, ‖(U (ket init)).ofLp (ω, g)‖ ^ 2 = (p ω).toReal := by
      intro ω
      have hcoord : ∀ g : G, (U (ket init)).ofLp (ω, g) =
          ((Real.sqrt (p ω).toReal : ℝ) : ℂ) * (φ ω).ofLp g := fun g ↦ by
        rw [hU_eq, ofLp_sum, Finset.sum_eq_single ω]
        · simp [prodState_apply, ket_apply]
        · intro ω' _ hne; simp [prodState_apply, ket_apply, hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h1 : ∑ g : G, ‖(φ ω).ofLp g‖ ^ 2 = 1 := by
        have := congrArg (· ^ 2) (hφ_norm ω)
        rwa [EuclideanSpace.norm_sq_eq, one_pow] at this
      calc ∑ g : G, ‖(U (ket init)).ofLp (ω, g)‖ ^ 2
          = ∑ g : G, (p ω).toReal * ‖(φ ω).ofLp g‖ ^ 2 := by
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [hcoord g, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
              Real.sq_sqrt ENNReal.toReal_nonneg]
        _ = (p ω).toReal * ∑ g : G, ‖(φ ω).ofLp g‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = (p ω).toReal := by rw [h1, mul_one]
    have hpg_le1 : pg ≤ 1 := by
      have h1 : pg = ∑ ω : Ω, if P ω then (p ω).toReal else 0 := by
        rw [show pg = (p.toOuterMeasure {ω | P ω}).toReal from rfl,
          Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_congr rfl fun ω _ ↦ by by_cases h : P ω <;> simp [h]
      rw [h1]
      calc ∑ ω : Ω, (if P ω then (p ω).toReal else 0)
          ≤ ∑ ω : Ω, (p ω).toReal := Finset.sum_le_sum fun ω _ ↦ by
            split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
        _ = 1 := Cslib.Probability.PMF.sum_toReal p
    let a : ℝ := pg / 2
    have ha0 : 0 < a := by dsimp [a]; linarith
    have ha1 : a ≤ 1 / 2 := by dsimp [a]; linarith
    have hQA_norm : ‖Q (A (ket s₀))‖ = Real.sqrt a := by
      have hsq : ‖Q (A (ket s₀))‖ ^ 2 = a := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_bool, Fintype.sum_prod_type]
        have hfalse : ∀ ω : Ω, ∀ g : G, ‖(Q (A (ket s₀))).ofLp ((ω, g), false)‖ ^ 2 = 0 := by
          intro ω g; simp [Q, predProj_apply]
        simp_rw [hfalse, add_zero]
        have htrue : ∀ ω : Ω, ∑ g : G, ‖(Q (A (ket s₀))).ofLp ((ω, g), true)‖ ^ 2 =
            if P ω then (1 / 2 : ℝ) * (p ω).toReal else 0 := fun ω ↦ by
          by_cases hP : P ω
          · simp only [hP, ite_true]
            have h1 : ∀ g : G, ‖(Q (A (ket s₀))).ofLp ((ω, g), true)‖ ^ 2 =
                (1 / 2 : ℝ) * ‖(U (ket init)).ofLp (ω, g)‖ ^ 2 := fun g ↦ by
              simp only [Q, predProj_apply, hP, and_self, decide_true, ite_true, hA_eq,
                prodState_apply, hadamardBool_ket_false, norm_mul, mul_pow, Complex.norm_real,
                Real.norm_eq_abs, sq_abs, div_pow, one_pow,
                Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
              ring
            simp_rw [h1, ← Finset.mul_sum, hslice_sq ω]
          · simp only [hP, ite_false]
            exact Finset.sum_eq_zero fun g _ ↦ by simp [Q, predProj_apply, hP]
        simp_rw [htrue]
        have hpg_sum : pg = ∑ ω : Ω, if P ω then (p ω).toReal else 0 := by
          rw [show pg = (p.toOuterMeasure {ω | P ω}).toReal from rfl,
            Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
          refine Finset.sum_congr rfl fun ω _ ↦ by by_cases h : P ω <;> simp [h]
        dsimp [a]
        rw [hpg_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun ω _ ↦ by
          by_cases h : P ω
          · simp [h]; ring
          · simp [h]
      nlinarith [norm_nonneg (Q (A (ket s₀))), Real.sqrt_nonneg a, Real.sq_sqrt ha0.le]
    let θ : ℝ := Real.arcsin (Real.sqrt a)
    have hsinθ : Real.sin θ = Real.sqrt a :=
      Real.sin_arcsin (by nlinarith [Real.sqrt_nonneg a])
        (by
          have : Real.sqrt a ≤ 1 := by
            calc Real.sqrt a ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
              _ = 1 := Real.sqrt_one
          exact this)
    have hcosθ : Real.cos θ = Real.sqrt (1 - a) := by
      rw [Real.cos_arcsin, Real.sq_sqrt ha0.le]
    have hsin2θ : Real.sin (2 * θ) = 2 * Real.sqrt (a * (1 - a)) := by
      rw [Real.sin_two_mul, hsinθ, hcosθ, Real.sqrt_mul ha0.le]; ring
    have hsin2θ_ge : Real.sqrt pg ≤ Real.sin (2 * θ) := by
      rw [hsin2θ]
      have hsq : Real.sqrt pg ^ 2 ≤ (2 * Real.sqrt (a * (1 - a))) ^ 2 := by
        rw [Real.sq_sqrt hpg_pos.le, mul_pow, Real.sq_sqrt (by nlinarith : 0 ≤ a * (1 - a))]
        dsimp [a]; nlinarith
      nlinarith [Real.sqrt_nonneg pg, Real.sqrt_nonneg (a * (1 - a))]
    have hsin2θ_pos : 0 < Real.sin (2 * θ) := lt_of_lt_of_le (Real.sqrt_pos.mpr hpg_pos) hsin2θ_ge
    -- Unit good/bad decomposition for `groverIterate_pow_rotation`
    let u₁ : EuclideanSpace ℂ ((Ω × G) × Bool) := ((1 / Real.sqrt a : ℝ) : ℂ) • Q (A (ket s₀))
    let u₀ : EuclideanSpace ℂ ((Ω × G) × Bool) :=
      ((1 / Real.sqrt (1 - a) : ℝ) : ℂ) • (A (ket s₀) - Q (A (ket s₀)))
    have hsqrt_a : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
    have hsqrt_1a : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.mpr (by linarith)
    have hu₁_norm : ‖u₁‖ = 1 := by
      simp only [u₁, norm_smul, Complex.norm_real, Real.norm_eq_abs, hQA_norm,
        abs_of_pos (div_pos one_pos hsqrt_a)]
      field_simp
    have hu₀_norm : ‖u₀‖ = 1 := by
      have hcomp_sq : ‖A (ket s₀) - Q (A (ket s₀))‖ ^ 2 = 1 - a := by
        have h1 := norm_sq_proj_add_compl hQ (A (ket s₀))
        rw [A.norm_map, norm_ket, one_pow, hQA_norm, Real.sq_sqrt ha0.le] at h1
        linarith
      have hcomp : ‖A (ket s₀) - Q (A (ket s₀))‖ = Real.sqrt (1 - a) := by
        nlinarith [norm_nonneg (A (ket s₀) - Q (A (ket s₀))), hsqrt_1a.le,
          Real.sq_sqrt (show 0 ≤ 1 - a by linarith)]
      simp only [u₀, norm_smul, Complex.norm_real, Real.norm_eq_abs, hcomp,
        abs_of_pos (div_pos one_pos hsqrt_1a)]
      field_simp
    have hQu₁ : Q u₁ = u₁ := by simp only [u₁, map_smul, isOrthogonalProj_idem hQ]
    have hQu₀ : Q u₀ = 0 := by
      simp only [u₀, map_smul, map_sub, isOrthogonalProj_idem hQ, sub_self, smul_zero]
    have hdecomp : A (ket s₀) = ((Real.cos θ : ℝ) : ℂ) • u₀ + ((Real.sin θ : ℝ) : ℂ) • u₁ := by
      rw [hsinθ, hcosθ]
      simp only [u₀, u₁, smul_smul, ← Complex.ofReal_mul,
        mul_one_div_cancel hsqrt_a.ne', mul_one_div_cancel hsqrt_1a.ne', Complex.ofReal_one,
        one_smul]
      abel
    -- Pushforward probability equals average over `k : Fin B`
    have hprob_eq : ((C.outputDist U).toOuterMeasure
        {x | S_top x.1.1 ∧ x.2.2.1 = true}).toReal =
        ((1 / (B : ℝ)) * ∑ k : Fin B, Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2) *
          ((p.toOuterMeasure {ω | S_top ω}).toReal / pg) := by
      rw [hout U, pmf_map_toOuterMeasure_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      dsimp only [core]
      simp_rw [QuantumOracleCircuit.outputDist_apply, ENNReal.toReal_ofReal (sq_nonneg _),
        groverSampleCore_run]
      rw [Fintype.sum_prod_type]
      conv_lhs => arg 2; ext x; rw [Fintype.sum_prod_type]
      have hrearr : ∑ x : (Ω × G) × Bool, ∑ m : OracleMode, ∑ k : Fin B,
            (if (x, m, k) ∈ (fun p : ((Ω × G) × Bool) × OracleMode × Fin B ↦
                (p.1.1, p.2.1, (p.1.2, p.2.2))) ⁻¹' {z | S_top z.1.1 ∧ z.2.2.1 = true}
             then ‖(∑ j : Fin B, ((1 / Real.sqrt (B : ℝ) : ℝ) : ℂ) •
               prodState ((groverIterate A s₀ Q hQ)^[j.1] (A (ket s₀)))
                 (ket (OracleMode.id, j))).ofLp (x, m, k)‖ ^ 2 else 0) =
          ∑ k : Fin B, (1 / (B : ℝ)) * ∑ ω : Ω,
            if S_top ω then ∑ g : G,
              ‖((groverIterate A s₀ Q hQ)^[k.1] (A (ket s₀))).ofLp ((ω, g), true)‖ ^ 2
            else 0 := by
        conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_bool, Fintype.sum_prod_type]
        have hfalse : ∀ ω : Ω, ∀ g : G, ∑ m : OracleMode,
            (if (((ω, g), false), m, k) ∈ (fun p : ((Ω × G) × Bool) × OracleMode × Fin B ↦
                (p.1.1, p.2.1, (p.1.2, p.2.2))) ⁻¹' {z | S_top z.1.1 ∧ z.2.2.1 = true}
             then ‖(∑ j : Fin B, ((1 / Real.sqrt (B : ℝ) : ℝ) : ℂ) •
               prodState ((groverIterate A s₀ Q hQ)^[j.1] (A (ket s₀)))
                 (ket (OracleMode.id, j))).ofLp (((ω, g), false), m, k)‖ ^ 2 else 0) = 0 := by
          intro ω g; exact Finset.sum_eq_zero fun m _ ↦ by simp
        simp_rw [hfalse, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases hst : S_top ω
        · simp only [hst, ite_true, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [Finset.sum_eq_single OracleMode.id]
          · simp only [Set.mem_preimage, Set.mem_ofPred_eq, hst, and_self, ite_true, ofLp_sum]
            rw [Finset.sum_eq_single k]
            · simp only [ofLp_smul, prodState_apply, ket_apply, ite_true, mul_one,
                norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
                Real.sq_sqrt (Nat.cast_nonneg B)]
            · intro j _ hjk; simp [prodState_apply, ket_apply, hjk.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro m _ hm
            have h0 : (∑ j : Fin B, ((1 / Real.sqrt (B : ℝ) : ℝ) : ℂ) •
                prodState ((groverIterate A s₀ Q hQ)^[j.1] (A (ket s₀)))
                  (ket (OracleMode.id, j))).ofLp (((ω, g), true), m, k) = 0 := by
              rw [ofLp_sum]; exact Finset.sum_eq_zero fun j _ ↦ by
                simp [prodState_apply, ket_apply, hm]
            rw [h0]; simp
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hst, ite_false, mul_zero]
          exact Finset.sum_eq_zero fun g _ ↦ Finset.sum_eq_zero fun m _ ↦ by simp [hst]
      rw [hrearr]
      have hbranch : ∀ k : Fin B,
          ∑ ω : Ω, (if S_top ω then ∑ g : G,
              ‖((groverIterate A s₀ Q hQ)^[k.1] (A (ket s₀))).ofLp ((ω, g), true)‖ ^ 2 else 0) =
            Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 *
              ((p.toOuterMeasure {ω | S_top ω}).toReal / pg) := by
        intro k
        have hdecomp' : A (ket s₀) =
            ((Real.sin θ : ℝ) : ℂ) • u₁ + ((Real.cos θ : ℝ) : ℂ) • u₀ := by
          rw [hdecomp, add_comm]
        have hrot : (groverIterate A s₀ Q hQ)^[k.1] (A (ket s₀)) =
            ((Real.cos ((2 * (k : ℝ) + 1) * θ) : ℝ) : ℂ) • u₀ +
              ((Real.sin ((2 * (k : ℝ) + 1) * θ) : ℝ) : ℂ) • u₁ := by
          rw [hdecomp', groverIterate_pow_rotation A s₀ Q hQ hu₁_norm hu₀_norm hQu₁ hQu₀
            hdecomp' k.1 θ, add_comm]
          have hang : θ + 2 * (k.1 : ℝ) * θ = (2 * (k : ℝ) + 1) * θ := by ring
          rw [hang]
        rw [hrot]
        have hterm : ∀ ω : Ω, S_top ω → ∑ g : G,
            ‖(((Real.cos ((2 * (k : ℝ) + 1) * θ) : ℝ) : ℂ) • u₀ +
              ((Real.sin ((2 * (k : ℝ) + 1) * θ) : ℝ) : ℂ) • u₁).ofLp ((ω, g), true)‖ ^ 2 =
            Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 * ((p ω).toReal / pg) := by
          intro ω hω
          have hPω : P ω := hsub ω hω
          have hu0_zero : ∀ g : G, u₀.ofLp ((ω, g), true) = 0 := fun g ↦ by
            have := congrArg (fun v : EuclideanSpace ℂ ((Ω × G) × Bool) ↦ v.ofLp ((ω, g), true))
              hQu₀
            simpa [Q, predProj_apply, hPω] using this
          have hu1_eq : ∀ g : G, u₁.ofLp ((ω, g), true) =
              ((1 / Real.sqrt pg : ℝ) : ℂ) * (U (ket init)).ofLp (ω, g) := fun g ↦ by
            simp only [u₁, ofLp_smul, Q, predProj_apply, hPω, and_self, decide_true, ite_true,
              hA_eq, prodState_apply, hadamardBool_ket_false]
            rw [mul_comm ((U (ket init)).ofLp (ω, g)), ← mul_assoc, ← Complex.ofReal_mul]
            congr 2
            dsimp [a]
            rw [Real.sqrt_div hpg_pos.le, one_div_div, div_mul_div_comm, mul_one]
            field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
          have hsq_g : ∀ g : G,
              ‖(((Real.cos ((2 * (k : ℝ) + 1) * θ) : ℝ) : ℂ) • u₀ +
                ((Real.sin ((2 * (k : ℝ) + 1) * θ) : ℝ) : ℂ) • u₁).ofLp ((ω, g), true)‖ ^ 2 =
              (Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 / pg) *
                ‖(U (ket init)).ofLp (ω, g)‖ ^ 2 := fun g ↦ by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu0_zero g, mul_zero,
              zero_add, hu1_eq g, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
              div_pow, one_pow, Real.sq_sqrt hpg_pos.le]
            ring
          simp_rw [hsq_g, ← Finset.mul_sum, hslice_sq ω]
          ring
        have htop_sum : (p.toOuterMeasure {ω | S_top ω}).toReal =
            ∑ ω : Ω, if S_top ω then (p ω).toReal else 0 := by
          rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
          refine Finset.sum_congr rfl fun ω _ ↦ by by_cases h : S_top ω <;> simp [h]
        rw [htop_sum, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases hω : S_top ω
        · simp only [hω, ite_true, hterm ω hω]
        · simp [hω]
      simp_rw [hbranch, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [hprob_eq]
    have havg_ge : (1 / 4 : ℝ) ≤
      (1 / (B : ℝ)) * ∑ k : Fin B, Real.sin ((2 * (k : ℝ) + 1) * θ) ^ 2 := by
      rw [sum_sin_sq_odd_mul B hsin2θ_pos.ne']
      have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
      have hbound : Real.sin (4 * (B : ℝ) * θ) / (4 * Real.sin (2 * θ)) ≤ (B : ℝ) / 4 := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : Real.sin (4 * (B : ℝ) * θ) ≤ 1 := Real.sin_le_one _
        have h2 : 1 ≤ (B : ℝ) * Real.sin (2 * θ) :=
          hB_ge.trans (mul_le_mul_of_nonneg_left hsin2θ_ge hBpos.le)
        linarith
      have hdiv : (1 / (B : ℝ)) * (Real.sin (4 * (B : ℝ) * θ) / (4 * Real.sin (2 * θ))) ≤
          1 / 4 := by
        rw [one_div_mul_eq_div, div_le_iff₀ hBpos]; linarith
      have hhalf : (1 / (B : ℝ)) * ((B : ℝ) / 2) = 1 / 2 := by field_simp [hBpos.ne']
      linarith [mul_sub (1 / (B : ℝ)) ((B : ℝ) / 2)
        (Real.sin (4 * (B : ℝ) * θ) / (4 * Real.sin (2 * θ)))]
    have hratio : (1 / 2 : ℝ) ≤ (p.toOuterMeasure {ω | S_top ω}).toReal / pg := by
      rw [le_div_iff₀ hpg_pos]; linarith
    nlinarith


end Papers.arxiv_2608_00741
