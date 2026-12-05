module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Pocrnic, Danial Motlagh, "Improved
   constant factors for qubitized Hamiltonian simulation", arXiv:2608.02734,
   https://arxiv.org/abs/2608.02734. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02734.Defs
public import Papers.arxiv_2608_02734.MatrixPoly

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Generalized Quantum Signal Processing (GQSP) Circuit Realization

This module implements the $H$-independent unitary oracle circuit construction of Theorems 1 and 2
of `arXiv:2608.02734`: given any real even/odd polynomial pair $(p_{\mathrm{even}},
p_{\mathrm{odd}})$ of degree $\le d$ satisfying $p_{\mathrm{even}}(x)^2 + p_{\mathrm{odd}}(x)^2
\le 1$ on $[-1, 1]$, we construct an `OracleCircuit m 2` with `queryCount = d + 2` whose evaluation
$(\alpha, m, 0)$-block encoding $U_H$ of any $n$-qubit Hermitian Hamiltonian $H$ produces an exact
$(1, m + 2, 0)$-block encoding of $p_{\mathrm{even}}(H / \alpha) + i p_{\mathrm{odd}}(H / \alpha)$.

## Main results

* `exists_gqsp_circuit_of_parity_polys`: constructs the $H$-independent `OracleCircuit m 2` with
  `C.queryCount = d + 2` and proves that on every eigenbasis vector $v_k$ of $H$ with eigenvalue
  $\mu_k$ (so $\lambda_k = \mu_k / \alpha \in [-1, 1]$),
  `topLeftBlock (C.eval U_H).1 *ᵥ v_k = (pEven.eval λ_k + i * pOdd.eval λ_k) • v_k`.
* `exists_hamiltonian_sim_circuit_of_parity_polys`: converts the polynomial approximation bound
  on $[-1, 1]$ into a $(1, m + 2, \epsilon)$-block encoding of $\exp((-i t) \cdot H)$ in the
  spectral ($L^2$-operator) norm.
-/

public section

open Filter Set Polynomial
open scoped Real Topology Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2608_02734

/-! ### Two-Qubit Ancilla Indexing and State Packing -/

/-- Canonical equivalence `(Fin 2 → Bool) ≃ Fin 4` sending `zeroBits 2` to `0`. -/
def freshEquivFin4 : (Fin 2 → Bool) ≃ Fin 4 where
  toFun f := ⟨(if f 0 then 2 else 0) + (if f 1 then 1 else 0), by
    cases f 0 <;> cases f 1 <;> decide⟩
  invFun i j := if j = 0 then decide (2 ≤ i.1) else decide (i.1 % 2 = 1)
  left_inv f := by
    funext j
    fin_cases j <;> cases h0 : f 0 <;> cases h1 : f 1 <;> simp [h0, h1]
  right_inv i := by
    fin_cases i <;> decide

private theorem freshEquivFin4_zeroBits : freshEquivFin4 (zeroBits 2) = 0 := by
  ext; simp [freshEquivFin4, zeroBits_apply]

/-- Combined equivalence splitting `Fin (m + 2) → Bool` into `Fin 4 × (Fin m → Bool)`. -/
def split4 (m : ℕ) : (Fin (m + 2) → Bool) ≃ Fin 4 × (Fin m → Bool) :=
  (ancillaSplitEquiv m 2).trans (Equiv.prodCongr freshEquivFin4 (Equiv.refl _))

private theorem split4_zeroBits (m : ℕ) : split4 m (zeroBits (m + 2)) = (0, zeroBits m) := by
  simp [split4, ancillaSplitEquiv_zeroBits, freshEquivFin4_zeroBits]

/-- Pack a 4-tuple of $(m, n)$-register state vectors into a state vector on
`((Fin (m + 2) → Bool) × (Fin n → Bool))`. -/
private def packState {m n : ℕ} (f : Fin 4 → ((Fin m → Bool) × (Fin n → Bool) → ℂ)) :
    (Fin (m + 2) → Bool) × (Fin n → Bool) → ℂ :=
  fun p => f (split4 m p.1).1 ((split4 m p.1).2, p.2)

private theorem packState_add {m n : ℕ}
    (f g : Fin 4 → ((Fin m → Bool) × (Fin n → Bool) → ℂ)) :
    packState (fun i => f i + g i) = packState f + packState g := by
  funext p; rfl

private theorem packState_smul {m n : ℕ} (c : ℂ)
    (f : Fin 4 → ((Fin m → Bool) × (Fin n → Bool) → ℂ)) :
    packState (fun i => c • f i) = c • packState f := by
  funext p; rfl

/-- Reflection $R_\Pi \otimes I_{2^n} = (2 |0^m\rangle\langle 0^m| - I_{2^m}) \otimes I_{2^n}$
acting on a state vector on `(Fin m → Bool) × (Fin n → Bool)`. -/
private def reflVec {m n : ℕ} (w : (Fin m → Bool) × (Fin n → Bool) → ℂ) :
    (Fin m → Bool) × (Fin n → Bool) → ℂ :=
  fun q => (if q.1 = zeroBits m then (1 : ℂ) else -1) * w q

private theorem reflVec_smul {m n : ℕ} (c : ℂ) (w : (Fin m → Bool) × (Fin n → Bool) → ℂ) :
    reflVec (c • w) = c • reflVec w := by
  funext q; simp [reflVec]

private theorem reflVec_add {m n : ℕ} (w₁ w₂ : (Fin m → Bool) × (Fin n → Bool) → ℂ) :
    reflVec (w₁ + w₂) = reflVec w₁ + reflVec w₂ := by
  funext q; simp [reflVec, mul_add]

private theorem reflVec_sub {m n : ℕ} (w₁ w₂ : (Fin m → Bool) × (Fin n → Bool) → ℂ) :
    reflVec (w₁ - w₂) = reflVec w₁ - reflVec w₂ := by
  funext q; simp [reflVec, mul_sub]

/-! ### Elementary Ancilla Unitaries and Gate Action Lemmas -/

/-- Lift a unitary $R \in U(4)$ on the 2 fresh ancillas to $R \otimes I_{2^m}$ on all $m + 2$
ancilla qubits. -/
def liftFreshUnitary (m : ℕ) (R : Matrix.unitaryGroup (Fin 4) ℂ) :
    Matrix.unitaryGroup (Fin (m + 2) → Bool) ℂ :=
  ⟨Matrix.of fun a b =>
      if (split4 m a).2 = (split4 m b).2 then R.1 (split4 m a).1 (split4 m b).1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff']
    change _ᴴ * _ = 1
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [← (split4 m).symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type]
    have hsplit_eq : a = b ↔ (split4 m a).1 = (split4 m b).1 ∧ (split4 m a).2 = (split4 m b).2 := by
      rw [← Prod.ext_iff, (split4 m).apply_eq_iff_eq]
    by_cases h2 : (split4 m a).2 = (split4 m b).2
    · have hsum : ∑ i : Fin 4, ∑ x : Fin m → Bool,
          star (if x = (split4 m a).2 then R.1 i (split4 m a).1 else 0) *
            (if x = (split4 m b).2 then R.1 i (split4 m b).1 else 0) =
          (R.1ᴴ * R.1) (split4 m a).1 (split4 m b).1 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single (split4 m b).2]
        · simp [h2, Matrix.conjTranspose_apply]
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hRR : R.1ᴴ * R.1 = 1 := (Matrix.mem_unitaryGroup_iff').mp R.2
      rw [hsum, hRR, Matrix.one_apply]
      by_cases h1 : (split4 m a).1 = (split4 m b).1
      · have hab : a = b := hsplit_eq.mpr ⟨h1, h2⟩
        simp [hab]
      · have hab : a ≠ b := fun h => h1 (hsplit_eq.mp h).1
        simp [h1, hab]
    · have hab : a ≠ b := fun h => h2 (hsplit_eq.mp h).2
      simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : x = (split4 m a).2
      · simp [hx, h2]
      · simp [hx]⟩

/-- Controlled reflection on the $m$ base ancilla qubits conditioned on `ctrl : Fin 4 → Bool`. -/
def liftCtrlReflection (m : ℕ) (ctrl : Fin 4 → Bool) :
    Matrix.unitaryGroup (Fin (m + 2) → Bool) ℂ :=
  ⟨Matrix.diagonal fun a =>
      let p := split4 m a
      if ctrl p.1 then (if p.2 = zeroBits m then (1 : ℂ) else -1) else 1, by
    rw [Matrix.mem_unitaryGroup_iff']
    change (Matrix.diagonal _)ᴴ * Matrix.diagonal _ = 1
    ext a b
    simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply, Pi.star_apply, RCLike.star_def]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; split_ifs <;> simp
    · simp [hab]⟩

private theorem ancillaGateMatrix_liftFreshUnitary_mulVec {m n : ℕ}
    (R : Matrix.unitaryGroup (Fin 4) ℂ)
    (f : Fin 4 → ((Fin m → Bool) × (Fin n → Bool) → ℂ)) :
    ancillaGateMatrix (liftFreshUnitary m R).1 *ᵥ packState f =
      packState (fun i q => ∑ j : Fin 4, R.1 i j * f j q) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, ancillaGateMatrix_apply, liftFreshUnitary, Matrix.of_apply,
    packState]
  rw [Fintype.sum_prod_type]
  rw [← (split4 m).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (split4 m p.1).2]
  · rw [Finset.sum_eq_single p.2]
    · simp
    · intro s _ hs; simp [hs.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    refine Finset.sum_eq_zero fun s _ => ?_
    simp [hb.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem ancillaGateMatrix_liftFreshUnitary_mulVec_smul {m n : ℕ}
    (R : Matrix.unitaryGroup (Fin 4) ℂ) (u : Fin 4 → ℂ)
    (w : (Fin m → Bool) × (Fin n → Bool) → ℂ) :
    ancillaGateMatrix (liftFreshUnitary m R).1 *ᵥ packState (fun j => u j • w) =
      packState (fun i => (R.1 *ᵥ u) i • w) := by
  rw [ancillaGateMatrix_liftFreshUnitary_mulVec]
  funext p
  simp only [packState, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

private theorem ancillaGateMatrix_liftCtrlReflection_mulVec {m n : ℕ}
    (ctrl : Fin 4 → Bool)
    (f : Fin 4 → ((Fin m → Bool) × (Fin n → Bool) → ℂ)) :
    ancillaGateMatrix (liftCtrlReflection m ctrl).1 *ᵥ packState f =
      packState (fun i => if ctrl i then reflVec (f i) else f i) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, ancillaGateMatrix_apply, liftCtrlReflection,
    Matrix.diagonal_apply, packState]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · rw [Finset.sum_eq_single p.2]
    · simp only [↓reduceIte]
      cases ctrl (split4 m p.1).1 <;> simp [reflVec]
    · intro s _ hs; simp [hs.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun s _ => ?_
    simp [ha.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem controlledOracleMatrix_mulVec {m n : ℕ}
    (ctrl : Fin 4 → Bool)
    (U : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (f : Fin 4 → ((Fin m → Bool) × (Fin n → Bool) → ℂ)) :
    controlledOracleMatrix (ctrl ∘ freshEquivFin4) U *ᵥ packState f =
      packState (fun i => if ctrl i then U *ᵥ f i else f i) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, controlledOracleMatrix_apply, packState,
    Function.comp_apply, split4, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst,
    Prod.map_snd, Equiv.refl_apply]
  rw [Fintype.sum_prod_type]
  rw [← (ancillaSplitEquiv m 2).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (ancillaSplitEquiv m 2 p.1).1]
  · simp only [↓reduceIte]
    cases hc : ctrl (freshEquivFin4 (ancillaSplitEquiv m 2 p.1).1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_eq_single (ancillaSplitEquiv m 2 p.1).2]
      · rw [Finset.sum_eq_single p.2]
        · simp
        · intro s _ hs; simp [hs.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb
        refine Finset.sum_eq_zero fun s _ => ?_
        simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [↓reduceIte]
      exact (Fintype.sum_prod_type (f := fun q : (Fin m → Bool) × (Fin n → Bool) =>
        U ((ancillaSplitEquiv m 2 p.1).2, p.2) q *
          f (freshEquivFin4 (ancillaSplitEquiv m 2 p.1).1) q)).symm
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun s _ => ?_
    simp [ha.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### GQSP Circuit Construction (`d + 2` Queries) -/

private def ctrlLt (r : Fin 5) : Fin 4 → Bool := fun i => decide (i.1 < r.1)
private def ctrlGe (r : Fin 5) : Fin 4 → Bool := fun i => decide (r.1 ≤ i.1)
private def ctrl13 : Fin 4 → Bool := fun i => decide (i = 1 ∨ i = 3)
private def ctrl03 : Fin 4 → Bool := fun i => decide (i = 0 ∨ i = 3)
private def ctrl12 : Fin 4 → Bool := fun i => decide (i = 1 ∨ i = 2)

/-- Forward qubitization step (1 query to $U_H$). -/
def stepFwd (m : ℕ) (R : Matrix.unitaryGroup (Fin 4) ℂ) (r : Fin 5) : OracleCircuit m 2 :=
  [ .ancilla (liftCtrlReflection m (ctrlGe r)),
    .query (fun _ => true),
    .ancilla (liftCtrlReflection m (ctrlLt r)),
    .ancilla (liftFreshUnitary m R) ]

/-- Backward qubitization step (1 query to $U_H^\dagger$). -/
def stepBwd (m : ℕ) (R : Matrix.unitaryGroup (Fin 4) ℂ) (r : Fin 5) : OracleCircuit m 2 :=
  [ .ancilla (liftCtrlReflection m (ctrlGe r)),
    .queryAdj (fun _ => true),
    .ancilla (liftCtrlReflection m (ctrlLt r)),
    .ancilla (liftFreshUnitary m R) ]

/-- Alternating $d$-query middle circuit realizing `evalFactorization steps R₀`. -/
def middleCircuit (m : ℕ) (steps : List (Matrix.unitaryGroup (Fin 4) ℂ × Fin 5))
    (R₀ : Matrix.unitaryGroup (Fin 4) ℂ) : OracleCircuit m 2 :=
  match steps with
  | [] => [.ancilla (liftFreshUnitary m R₀)]
  | (R, r) :: rest =>
    middleCircuit m rest R₀ ++
      (if Even rest.length then stepFwd m R r else stepBwd m R r)

private noncomputable def hadamard4U : Matrix.unitaryGroup (Fin 4) ℂ :=
  ⟨hadamard4, hadamard4_mem_unitaryGroup⟩

/-- Complete $H$-independent GQSP circuit with `steps.length + 2` queries to $U_H$ or
$U_H^\dagger$. -/
noncomputable def gqspCircuit (m : ℕ) (steps : List (Matrix.unitaryGroup (Fin 4) ℂ × Fin 5))
    (R₀ : Matrix.unitaryGroup (Fin 4) ℂ) : OracleCircuit m 2 :=
  if Even steps.length then
    [ .ancilla (liftFreshUnitary m hadamard4U),
      .queryAdj (ctrl13 ∘ freshEquivFin4),
      .ancilla (liftCtrlReflection m ctrl13) ] ++
    middleCircuit m steps R₀ ++
    [ .ancilla (liftCtrlReflection m ctrl13),
      .query (ctrl13 ∘ freshEquivFin4),
      .ancilla (liftFreshUnitary m hadamard4U) ]
  else
    [ .ancilla (liftFreshUnitary m hadamard4U),
      .queryAdj (ctrl03 ∘ freshEquivFin4) ] ++
    middleCircuit m steps R₀ ++
    [ .queryAdj (ctrl12 ∘ freshEquivFin4),
      .ancilla (liftFreshUnitary m hadamard4U) ]

theorem middleCircuit_queryCount (m : ℕ)
    (steps : List (Matrix.unitaryGroup (Fin 4) ℂ × Fin 5))
    (R₀ : Matrix.unitaryGroup (Fin 4) ℂ) :
    OracleCircuit.queryCount (middleCircuit m steps R₀) = steps.length := by
  induction steps with
  | nil => simp [middleCircuit]
  | cons sr rest ih =>
    rcases sr with ⟨R, r⟩
    simp only [middleCircuit, OracleCircuit.queryCount_append, ih, List.length_cons]
    split_ifs <;> simp [stepFwd, stepBwd]

theorem gqspCircuit_queryCount (m : ℕ)
    (steps : List (Matrix.unitaryGroup (Fin 4) ℂ × Fin 5))
    (R₀ : Matrix.unitaryGroup (Fin 4) ℂ) :
    OracleCircuit.queryCount (gqspCircuit m steps R₀) = steps.length + 2 := by
  unfold gqspCircuit
  split_ifs <;>
    simp only [OracleCircuit.queryCount_append, OracleCircuit.queryCount_cons,
      OracleCircuit.queryCount_nil, OracleOp.isQuery_ancilla, OracleOp.isQuery_query,
      OracleOp.isQuery_queryAdj, ↓reduceIte, Bool.false_eq_true, middleCircuit_queryCount] <;>
    omega

/-! ### Action of `gqspCircuit` on Qubitization Subspaces -/

private structure QubitizationSubspace {m n : ℕ}
    (U_H : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (v : (Fin n → Bool) → ℂ) (z : ℂ) where
  p₁ : (Fin m → Bool) × (Fin n → Bool) → ℂ
  m₁ : (Fin m → Bool) × (Fin n → Bool) → ℂ
  p₂ : (Fin m → Bool) × (Fin n → Bool) → ℂ
  m₂ : (Fin m → Bool) × (Fin n → Bool) → ℂ
  refl_p₁ : reflVec p₁ = m₁
  refl_m₁ : reflVec m₁ = p₁
  refl_p₂ : reflVec p₂ = m₂
  refl_m₂ : reflVec m₂ = p₂
  U_p₁ : U_H.1 *ᵥ p₁ = z • p₂
  U_m₁ : U_H.1 *ᵥ m₁ = z⁻¹ • m₂
  Uadj_p₂ : U_H.1ᴴ *ᵥ p₂ = z⁻¹ • p₁
  Uadj_m₂ : U_H.1ᴴ *ᵥ m₂ = z • m₁
  a₀_eq : (fun q : (Fin m → Bool) × (Fin n → Bool) =>
      if q.1 = zeroBits m then v q.2 else 0) = (2 : ℂ)⁻¹ • (p₁ + m₁)
  Uadj_a₀ : U_H.1ᴴ *ᵥ (fun q : (Fin m → Bool) × (Fin n → Bool) =>
      if q.1 = zeroBits m then v q.2 else 0) = (2 : ℂ)⁻¹ • (z⁻¹ • p₁ + z • m₁)
  top_p₁ : ∀ s, p₁ (zeroBits m, s) = v s
  top_m₁ : ∀ s, m₁ (zeroBits m, s) = v s
  top_p₂ : ∀ s, p₂ (zeroBits m, s) = v s
  top_m₂ : ∀ s, m₂ (zeroBits m, s) = v s

private theorem eval_stepFwd_p₁ {m n : ℕ}
    {U_H : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    {v : (Fin n → Bool) → ℂ} {z : ℂ} (hz : z ≠ 0)
    (S : QubitizationSubspace U_H v z)
    (R : Matrix.unitaryGroup (Fin 4) ℂ) (r : Fin 5) (u : Fin 4 → ℂ) :
    ((stepFwd m R r).eval U_H).1 *ᵥ packState (fun i => u i • S.p₁) =
      packState (fun i => (z⁻¹ * ((R.1 * diagPhase4 r (z ^ 2)) *ᵥ u) i) • S.m₂) := by
  simp only [stepFwd, OracleCircuit.eval_cons, OracleCircuit.eval_nil, one_mul,
    Submonoid.coe_mul, OracleOp.eval_ancilla, OracleOp.eval_query, ← Matrix.mulVec_mulVec]
  rw [ancillaGateMatrix_liftCtrlReflection_mulVec]
  have hq : controlledOracleMatrix (fun _ => true) U_H.1 =
      controlledOracleMatrix ((fun _ : Fin 4 => true) ∘ freshEquivFin4) U_H.1 := rfl
  rw [hq, controlledOracleMatrix_mulVec, ancillaGateMatrix_liftCtrlReflection_mulVec]
  have hmid : (fun i : Fin 4 =>
      if ctrlLt r i then
        reflVec (if true then U_H.1 *ᵥ (if ctrlGe r i then reflVec (u i • S.p₁) else u i • S.p₁)
          else if ctrlGe r i then reflVec (u i • S.p₁) else u i • S.p₁)
      else
        if true then U_H.1 *ᵥ (if ctrlGe r i then reflVec (u i • S.p₁) else u i • S.p₁)
        else if ctrlGe r i then reflVec (u i • S.p₁) else u i • S.p₁) =
      fun i : Fin 4 => (z⁻¹ * (diagPhase4 r (z ^ 2) *ᵥ u) i) • S.m₂ := by
    funext i
    simp only [↓reduceIte, ctrlLt, ctrlGe, diagPhase4_mulVec]
    by_cases hi : i.1 < r.1
    · have hge : ¬ (r.1 ≤ i.1) := not_le.mpr hi
      simp only [hi, hge, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
        Matrix.mulVec_smul, S.U_p₁, reflVec_smul, S.refl_p₂, smul_smul]
      congr 1; field_simp [hz]
    · have hge : r.1 ≤ i.1 := not_lt.mp hi
      simp only [hi, hge, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
        reflVec_smul, S.refl_p₁, Matrix.mulVec_smul, S.U_m₁, smul_smul]
      congr 1; ring
  rw [hmid, ancillaGateMatrix_liftFreshUnitary_mulVec_smul]
  funext p
  simp only [packState, Pi.smul_apply, smul_eq_mul]
  change (R.1 *ᵥ (z⁻¹ • (diagPhase4 r (z ^ 2) *ᵥ u))) (split4 m p.1).1 * _ = _
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]; rfl

private theorem eval_stepFwd_m₁ {m n : ℕ}
    {U_H : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    {v : (Fin n → Bool) → ℂ} {z : ℂ} (hz : z ≠ 0)
    (S : QubitizationSubspace U_H v z)
    (R : Matrix.unitaryGroup (Fin 4) ℂ) (r : Fin 5) (u : Fin 4 → ℂ) :
    ((stepFwd m R r).eval U_H).1 *ᵥ packState (fun i => u i • S.m₁) =
      packState (fun i => (z * ((R.1 * diagPhase4 r ((z⁻¹) ^ 2)) *ᵥ u) i) • S.p₂) := by
  simp only [stepFwd, OracleCircuit.eval_cons, OracleCircuit.eval_nil, one_mul,
    Submonoid.coe_mul, OracleOp.eval_ancilla, OracleOp.eval_query, ← Matrix.mulVec_mulVec]
  rw [ancillaGateMatrix_liftCtrlReflection_mulVec]
  have hq : controlledOracleMatrix (fun _ => true) U_H.1 =
      controlledOracleMatrix ((fun _ : Fin 4 => true) ∘ freshEquivFin4) U_H.1 := rfl
  rw [hq, controlledOracleMatrix_mulVec, ancillaGateMatrix_liftCtrlReflection_mulVec]
  have hmid : (fun i : Fin 4 =>
      if ctrlLt r i then
        reflVec (if true then U_H.1 *ᵥ (if ctrlGe r i then reflVec (u i • S.m₁) else u i • S.m₁)
          else if ctrlGe r i then reflVec (u i • S.m₁) else u i • S.m₁)
      else
        if true then U_H.1 *ᵥ (if ctrlGe r i then reflVec (u i • S.m₁) else u i • S.m₁)
        else if ctrlGe r i then reflVec (u i • S.m₁) else u i • S.m₁) =
      fun i : Fin 4 => (z * (diagPhase4 r ((z⁻¹) ^ 2) *ᵥ u) i) • S.p₂ := by
    funext i
    simp only [↓reduceIte, ctrlLt, ctrlGe, diagPhase4_mulVec]
    by_cases hi : i.1 < r.1
    · have hge : ¬ (r.1 ≤ i.1) := not_le.mpr hi
      simp only [hi, hge, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
        Matrix.mulVec_smul, S.U_m₁, reflVec_smul, S.refl_m₂, smul_smul]
      congr 1; field_simp [hz]
    · have hge : r.1 ≤ i.1 := not_lt.mp hi
      simp only [hi, hge, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
        reflVec_smul, S.refl_m₁, Matrix.mulVec_smul, S.U_p₁, smul_smul]
      congr 1; ring
  rw [hmid, ancillaGateMatrix_liftFreshUnitary_mulVec_smul]
  funext p
  simp only [packState, Pi.smul_apply, smul_eq_mul]
  change (R.1 *ᵥ (z • (diagPhase4 r ((z⁻¹) ^ 2) *ᵥ u))) (split4 m p.1).1 * _ = _
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]; rfl

private theorem eval_stepBwd_m₂ {m n : ℕ}
    {U_H : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    {v : (Fin n → Bool) → ℂ} {z : ℂ} (hz : z ≠ 0)
    (S : QubitizationSubspace U_H v z)
    (R : Matrix.unitaryGroup (Fin 4) ℂ) (r : Fin 5) (u : Fin 4 → ℂ) :
    ((stepBwd m R r).eval U_H).1 *ᵥ packState (fun i => u i • S.m₂) =
      packState (fun i => (z⁻¹ * ((R.1 * diagPhase4 r (z ^ 2)) *ᵥ u) i) • S.p₁) := by
  simp only [stepBwd, OracleCircuit.eval_cons, OracleCircuit.eval_nil, one_mul,
    Submonoid.coe_mul, OracleOp.eval_ancilla, OracleOp.eval_queryAdj, ← Matrix.mulVec_mulVec]
  rw [ancillaGateMatrix_liftCtrlReflection_mulVec]
  have hq : controlledOracleMatrix (fun _ => true) U_H.1ᴴ =
      controlledOracleMatrix ((fun _ : Fin 4 => true) ∘ freshEquivFin4) U_H.1ᴴ := rfl
  rw [hq, controlledOracleMatrix_mulVec, ancillaGateMatrix_liftCtrlReflection_mulVec]
  have hmid : (fun i : Fin 4 =>
      if ctrlLt r i then
        reflVec (if true then U_H.1ᴴ *ᵥ (if ctrlGe r i then reflVec (u i • S.m₂) else u i • S.m₂)
          else if ctrlGe r i then reflVec (u i • S.m₂) else u i • S.m₂)
      else
        if true then U_H.1ᴴ *ᵥ (if ctrlGe r i then reflVec (u i • S.m₂) else u i • S.m₂)
        else if ctrlGe r i then reflVec (u i • S.m₂) else u i • S.m₂) =
      fun i : Fin 4 => (z⁻¹ * (diagPhase4 r (z ^ 2) *ᵥ u) i) • S.p₁ := by
    funext i
    simp only [↓reduceIte, ctrlLt, ctrlGe, diagPhase4_mulVec]
    by_cases hi : i.1 < r.1
    · have hge : ¬ (r.1 ≤ i.1) := not_le.mpr hi
      simp only [hi, hge, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
        Matrix.mulVec_smul, S.Uadj_m₂, reflVec_smul, S.refl_m₁, smul_smul]
      congr 1; field_simp [hz]
    · have hge : r.1 ≤ i.1 := not_lt.mp hi
      simp only [hi, hge, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
        reflVec_smul, S.refl_m₂, Matrix.mulVec_smul, S.Uadj_p₂, smul_smul]
      congr 1; ring
  rw [hmid, ancillaGateMatrix_liftFreshUnitary_mulVec_smul]
  funext p
  simp only [packState, Pi.smul_apply, smul_eq_mul]
  change (R.1 *ᵥ (z⁻¹ • (diagPhase4 r (z ^ 2) *ᵥ u))) (split4 m p.1).1 * _ = _
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]; rfl

private theorem eval_stepBwd_p₂ {m n : ℕ}
    {U_H : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    {v : (Fin n → Bool) → ℂ} {z : ℂ} (hz : z ≠ 0)
    (S : QubitizationSubspace U_H v z)
    (R : Matrix.unitaryGroup (Fin 4) ℂ) (r : Fin 5) (u : Fin 4 → ℂ) :
    ((stepBwd m R r).eval U_H).1 *ᵥ packState (fun i => u i • S.p₂) =
      packState (fun i => (z * ((R.1 * diagPhase4 r ((z⁻¹) ^ 2)) *ᵥ u) i) • S.m₁) := by
  simp only [stepBwd, OracleCircuit.eval_cons, OracleCircuit.eval_nil, one_mul,
    Submonoid.coe_mul, OracleOp.eval_ancilla, OracleOp.eval_queryAdj, ← Matrix.mulVec_mulVec]
  rw [ancillaGateMatrix_liftCtrlReflection_mulVec]
  have hq : controlledOracleMatrix (fun _ => true) U_H.1ᴴ =
      controlledOracleMatrix ((fun _ : Fin 4 => true) ∘ freshEquivFin4) U_H.1ᴴ := rfl
  rw [hq, controlledOracleMatrix_mulVec, ancillaGateMatrix_liftCtrlReflection_mulVec]
  have hmid : (fun i : Fin 4 =>
      if ctrlLt r i then
        reflVec (if true then U_H.1ᴴ *ᵥ (if ctrlGe r i then reflVec (u i • S.p₂) else u i • S.p₂)
          else if ctrlGe r i then reflVec (u i • S.p₂) else u i • S.p₂)
      else
        if true then U_H.1ᴴ *ᵥ (if ctrlGe r i then reflVec (u i • S.p₂) else u i • S.p₂)
        else if ctrlGe r i then reflVec (u i • S.p₂) else u i • S.p₂) =
      fun i : Fin 4 => (z * (diagPhase4 r ((z⁻¹) ^ 2) *ᵥ u) i) • S.m₁ := by
    funext i
    simp only [↓reduceIte, ctrlLt, ctrlGe, diagPhase4_mulVec]
    by_cases hi : i.1 < r.1
    · have hge : ¬ (r.1 ≤ i.1) := not_le.mpr hi
      simp only [hi, hge, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
        Matrix.mulVec_smul, S.Uadj_p₂, reflVec_smul, S.refl_p₁, smul_smul]
      congr 1; field_simp [hz]
    · have hge : r.1 ≤ i.1 := not_lt.mp hi
      simp only [hi, hge, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
        reflVec_smul, S.refl_p₂, Matrix.mulVec_smul, S.Uadj_m₂, smul_smul]
      congr 1; ring
  rw [hmid, ancillaGateMatrix_liftFreshUnitary_mulVec_smul]
  funext p
  simp only [packState, Pi.smul_apply, smul_eq_mul]
  change (R.1 *ᵥ (z • (diagPhase4 r ((z⁻¹) ^ 2) *ᵥ u))) (split4 m p.1).1 * _ = _
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]; rfl

private theorem eval_middleCircuit {m n : ℕ}
    {U_H : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    {v : (Fin n → Bool) → ℂ} {z : ℂ} (hz : z ≠ 0)
    (S : QubitizationSubspace U_H v z)
    (steps : List (Matrix.unitaryGroup (Fin 4) ℂ × Fin 5))
    (R₀ : Matrix.unitaryGroup (Fin 4) ℂ) (u : Fin 4 → ℂ) :
    (((middleCircuit m steps R₀).eval U_H).1 *ᵥ packState (fun i => u i • S.p₁) =
      packState (fun i =>
        (((z ^ steps.length)⁻¹ • evalFactorization steps R₀ (z ^ 2)) *ᵥ u) i •
          (if Even steps.length then S.p₁ else S.m₂))) ∧
    (((middleCircuit m steps R₀).eval U_H).1 *ᵥ packState (fun i => u i • S.m₁) =
      packState (fun i =>
        ((((z⁻¹) ^ steps.length)⁻¹ • evalFactorization steps R₀ ((z⁻¹) ^ 2)) *ᵥ u) i •
          (if Even steps.length then S.m₁ else S.p₂))) := by
  induction steps with
  | nil =>
    simp only [middleCircuit, OracleCircuit.eval_cons, OracleCircuit.eval_nil, one_mul,
      OracleOp.eval_ancilla, List.length_nil, pow_zero, inv_one, one_smul,
      evalFactorization_nil, Even.zero, ↓reduceIte]
    exact ⟨ancillaGateMatrix_liftFreshUnitary_mulVec_smul R₀ u S.p₁,
      ancillaGateMatrix_liftFreshUnitary_mulVec_smul R₀ u S.m₁⟩
  | cons sr rest ih =>
    rcases sr with ⟨R, r⟩
    rcases ih with ⟨ihp, ihm⟩
    simp only [middleCircuit, OracleCircuit.eval_append, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
      List.length_cons, evalFactorization_cons]
    by_cases he : Even rest.length
    · have hne : ¬Even (rest.length + 1) := by
        obtain ⟨k, hk⟩ := he; intro ⟨j, hj⟩; omega
      simp only [he, hne, ↓reduceIte] at ihp ihm ⊢
      constructor
      · rw [ihp, eval_stepFwd_p₁ hz S R r]
        funext p
        simp only [packState, Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec, Matrix.mulVec_smul,
          Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [pow_succ z rest.length, mul_inv]
        ring
      · rw [ihm, eval_stepFwd_m₁ hz S R r]
        funext p
        simp only [packState, Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec, Matrix.mulVec_smul,
          Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [pow_succ z⁻¹ rest.length, mul_inv, inv_inv]
        ring
    · have he1 : Even (rest.length + 1) := by
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he; exact ⟨k + 1, by omega⟩
      simp only [he, he1, ↓reduceIte] at ihp ihm ⊢
      constructor
      · rw [ihp, eval_stepBwd_m₂ hz S R r]
        funext p
        simp only [packState, Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec, Matrix.mulVec_smul,
          Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [pow_succ z rest.length, mul_inv]
        ring
      · rw [ihm, eval_stepBwd_p₂ hz S R r]
        funext p
        simp only [packState, Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec, Matrix.mulVec_smul,
          Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [pow_succ z⁻¹ rest.length, mul_inv, inv_inv]
        ring

private theorem eval_gqspCircuit_topLeft_apply {m n : ℕ}
    {U_H : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    {v : (Fin n → Bool) → ℂ} {z : ℂ} (hz : z ≠ 0)
    (S : QubitizationSubspace U_H v z)
    (steps : List (Matrix.unitaryGroup (Fin 4) ℂ × Fin 5))
    (R₀ : Matrix.unitaryGroup (Fin 4) ℂ) (s : Fin n → Bool) :
    let d := steps.length
    let U₀ : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun w =>
      if Even d then
        (diagEven w)⁻¹ * ((w ^ d)⁻¹ • evalFactorization steps R₀ (w ^ 2)) * diagEven w
      else
        (diagOddL w)⁻¹ * ((w ^ d)⁻¹ • evalFactorization steps R₀ (w ^ 2)) * (diagOddR w)⁻¹
    (topLeftBlock ((gqspCircuit m steps R₀).eval U_H).1 *ᵥ v) s =
      ((2 : ℂ)⁻¹ * ((hadamard4 * U₀ z * hadamard4) 0 0 +
        (hadamard4 * U₀ z⁻¹ * hadamard4) 0 0)) * v s := by
  intro d U₀
  set a₀ : (Fin m → Bool) × (Fin n → Bool) → ℂ := fun q => if q.1 = zeroBits m then v q.2 else 0
  set e₀ : Fin 4 → ℂ := fun i => if i = 0 then 1 else 0
  have htop_eq : (topLeftBlock ((gqspCircuit m steps R₀).eval U_H).1 *ᵥ v) s =
      (((gqspCircuit m steps R₀).eval U_H).1 *ᵥ packState (fun i => e₀ i • a₀))
        (zeroBits (m + 2), s) := by
    simp only [Matrix.mulVec, dotProduct, topLeftBlock_apply, packState]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (zeroBits (m + 2))]
    · refine Finset.sum_congr rfl fun t _ => ?_
      simp [split4_zeroBits, e₀, a₀]
    · intro a _ ha
      refine Finset.sum_eq_zero fun t _ => ?_
      have hne : split4 m a ≠ (0, zeroBits m) := by
        intro heq; rw [← split4_zeroBits m] at heq; exact ha ((split4 m).injective heq)
      by_cases h1 : (split4 m a).1 = 0
      · have h2 : (split4 m a).2 ≠ zeroBits m := fun h => hne (Prod.ext h1 h)
        simp [e₀, a₀, h1, h2]
      · simp [e₀, h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [htop_eq]
  set u₀ : Fin 4 → ℂ := hadamard4U.1 *ᵥ e₀
  have hu₀_eq : ∀ j : Fin 4, u₀ j = hadamard4 j 0 := fun j => by
    simp only [u₀, hadamard4U, Matrix.mulVec, dotProduct, e₀]
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have ha₀_eq : a₀ = (2 : ℂ)⁻¹ • (S.p₁ + S.m₁) := S.a₀_eq
  have hUadj_a₀ : U_H.1ᴴ *ᵥ a₀ = (2 : ℂ)⁻¹ • (z⁻¹ • S.p₁ + z • S.m₁) := S.Uadj_a₀
  have hM_eval := eval_middleCircuit hz S steps R₀
  unfold gqspCircuit
  by_cases hd_even : Even steps.length
  · simp only [hd_even, ↓reduceIte, OracleCircuit.eval_append, OracleCircuit.eval_cons,
      OracleCircuit.eval_nil, one_mul, Submonoid.coe_mul, OracleOp.eval_ancilla,
      OracleOp.eval_query, OracleOp.eval_queryAdj, ← Matrix.mulVec_mulVec]
    -- Step 1: Rightmost gates (hadamard4, controlled queryAdj on {1,3}, controlled refl on {1,3}).
    rw [ancillaGateMatrix_liftFreshUnitary_mulVec_smul hadamard4U e₀ a₀]
    rw [controlledOracleMatrix_mulVec, ancillaGateMatrix_liftCtrlReflection_mulVec]
    have hright : packState (fun i =>
        if ctrl13 i then reflVec (if ctrl13 i then U_H.1ᴴ *ᵥ (u₀ i • a₀) else u₀ i • a₀)
        else if ctrl13 i then U_H.1ᴴ *ᵥ (u₀ i • a₀) else u₀ i • a₀) =
        (2 : ℂ)⁻¹ • packState (fun i => (diagEven z *ᵥ u₀) i • S.p₁) +
          (2 : ℂ)⁻¹ • packState (fun i => (diagEven z⁻¹ *ᵥ u₀) i • S.m₁) := by
      rw [← packState_smul, ← packState_smul, ← packState_add]
      congr 1; funext i
      simp only [ctrl13, diagEven_mulVec]
      by_cases hi : i = 1 ∨ i = 3
      · simp only [hi, decide_true, ↓reduceIte, Matrix.mulVec_smul, hUadj_a₀, reflVec_smul,
          reflVec_add, S.refl_p₁, S.refl_m₁]
        funext q; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · simp only [hi, decide_false, ↓reduceIte, Bool.false_eq_true, ha₀_eq]
        funext q; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hright, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    -- Step 2: Middle circuit on both branches.
    have hp := (hM_eval (diagEven z *ᵥ u₀)).1
    have hm := (hM_eval (diagEven z⁻¹ *ᵥ u₀)).2
    simp only [hd_even, ↓reduceIte] at hp hm
    rw [hp, hm]
    set vp : Fin 4 → ℂ := ((z ^ d)⁻¹ • evalFactorization steps R₀ (z ^ 2)) *ᵥ (diagEven z *ᵥ u₀)
    set vm : Fin 4 → ℂ :=
      (((z⁻¹) ^ d)⁻¹ • evalFactorization steps R₀ ((z⁻¹) ^ 2)) *ᵥ (diagEven z⁻¹ *ᵥ u₀)
    -- Step 3: Leftmost gates (controlled refl on {1,3}, controlled query on {1,3}, hadamard4).
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    rw [ancillaGateMatrix_liftCtrlReflection_mulVec, ancillaGateMatrix_liftCtrlReflection_mulVec,
      controlledOracleMatrix_mulVec, controlledOracleMatrix_mulVec,
      ancillaGateMatrix_liftFreshUnitary_mulVec, ancillaGateMatrix_liftFreshUnitary_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, packState, split4_zeroBits]
    have hsum_p : (∑ j : Fin 4, hadamard4 0 j *
        (if ctrl13 j then U_H.1 *ᵥ (if ctrl13 j then reflVec (vp j • S.p₁) else vp j • S.p₁)
          else if ctrl13 j then reflVec (vp j • S.p₁) else vp j • S.p₁) (zeroBits m, s)) =
        (hadamard4 * U₀ z * hadamard4) 0 0 * v s := by
      have hterm : ∀ j : Fin 4,
          (if ctrl13 j then U_H.1 *ᵥ (if ctrl13 j then reflVec (vp j • S.p₁) else vp j • S.p₁)
            else if ctrl13 j then reflVec (vp j • S.p₁) else vp j • S.p₁) (zeroBits m, s) =
          ((diagEven z)⁻¹ *ᵥ vp) j * v s := fun j => by
        rw [diagEven_inv_mulVec hz]
        simp only [ctrl13]
        by_cases hj : j = 1 ∨ j = 3
        · simp only [hj, decide_true, ↓reduceIte, reflVec_smul, S.refl_p₁, Matrix.mulVec_smul,
            S.U_m₁, Pi.smul_apply, smul_eq_mul, S.top_m₂]; ring
        · simp only [hj, decide_false, ↓reduceIte, Bool.false_eq_true, Pi.smul_apply, smul_eq_mul,
            S.top_p₁, one_mul]
      simp_rw [hterm, ← mul_assoc, ← Finset.sum_mul]
      congr 1
      have hrow : ∑ j : Fin 4, hadamard4 0 j * ((diagEven z)⁻¹ *ᵥ vp) j =
          (hadamard4 * ((diagEven z)⁻¹ *
            ((z ^ d)⁻¹ • evalFactorization steps R₀ (z ^ 2)) * diagEven z) * hadamard4) 0 0 := by
        have h1 : (hadamard4 * ((diagEven z)⁻¹ *
            ((z ^ d)⁻¹ • evalFactorization steps R₀ (z ^ 2)) * diagEven z) * hadamard4) 0 0 =
            (hadamard4 *ᵥ ((diagEven z)⁻¹ *ᵥ vp)) 0 := by
          dsimp only [vp]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_apply]
          simp only [Matrix.mulVec, dotProduct, hu₀_eq, Matrix.mul_assoc]
        rw [h1]; rfl
      simpa only [U₀, d, hd_even, ↓reduceIte] using hrow
    have hsum_m : (∑ j : Fin 4, hadamard4 0 j *
        (if ctrl13 j then U_H.1 *ᵥ (if ctrl13 j then reflVec (vm j • S.m₁) else vm j • S.m₁)
          else if ctrl13 j then reflVec (vm j • S.m₁) else vm j • S.m₁) (zeroBits m, s)) =
        (hadamard4 * U₀ z⁻¹ * hadamard4) 0 0 * v s := by
      have hterm : ∀ j : Fin 4,
          (if ctrl13 j then U_H.1 *ᵥ (if ctrl13 j then reflVec (vm j • S.m₁) else vm j • S.m₁)
            else if ctrl13 j then reflVec (vm j • S.m₁) else vm j • S.m₁) (zeroBits m, s) =
          ((diagEven z⁻¹)⁻¹ *ᵥ vm) j * v s := fun j => by
        rw [diagEven_inv_mulVec (inv_ne_zero hz), inv_inv]
        simp only [ctrl13]
        by_cases hj : j = 1 ∨ j = 3
        · simp only [hj, decide_true, ↓reduceIte, reflVec_smul, S.refl_m₁, Matrix.mulVec_smul,
            S.U_p₁, Pi.smul_apply, smul_eq_mul, S.top_p₂]; ring
        · simp only [hj, decide_false, ↓reduceIte, Bool.false_eq_true, Pi.smul_apply, smul_eq_mul,
            S.top_m₁, one_mul]
      simp_rw [hterm, ← mul_assoc, ← Finset.sum_mul]
      congr 1
      have hrow : ∑ j : Fin 4, hadamard4 0 j * ((diagEven z⁻¹)⁻¹ *ᵥ vm) j =
          (hadamard4 * ((diagEven z⁻¹)⁻¹ *
            (((z⁻¹) ^ d)⁻¹ • evalFactorization steps R₀ ((z⁻¹) ^ 2)) * diagEven z⁻¹) *
            hadamard4) 0 0 := by
        have h1 : (hadamard4 * ((diagEven z⁻¹)⁻¹ *
            (((z⁻¹) ^ d)⁻¹ • evalFactorization steps R₀ ((z⁻¹) ^ 2)) * diagEven z⁻¹) *
            hadamard4) 0 0 =
            (hadamard4 *ᵥ ((diagEven z⁻¹)⁻¹ *ᵥ vm)) 0 := by
          dsimp only [vm]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_apply]
          simp only [Matrix.mulVec, dotProduct, hu₀_eq, Matrix.mul_assoc]
        rw [h1]; rfl
      simpa only [U₀, d, hd_even, ↓reduceIte] using hrow
    rw [show hadamard4U.1 = hadamard4 from rfl, hsum_p, hsum_m]
    ring
  · -- Odd d case.
    simp only [hd_even, ↓reduceIte, OracleCircuit.eval_append, OracleCircuit.eval_cons,
      OracleCircuit.eval_nil, one_mul, Submonoid.coe_mul, OracleOp.eval_ancilla,
      OracleOp.eval_queryAdj, ← Matrix.mulVec_mulVec]
    rw [ancillaGateMatrix_liftFreshUnitary_mulVec_smul hadamard4U e₀ a₀]
    rw [controlledOracleMatrix_mulVec]
    have hright : packState (fun i => if ctrl03 i then U_H.1ᴴ *ᵥ (u₀ i • a₀) else u₀ i • a₀) =
        (2 : ℂ)⁻¹ • packState (fun i => ((diagOddR z)⁻¹ *ᵥ u₀) i • S.p₁) +
          (2 : ℂ)⁻¹ • packState (fun i => ((diagOddR z⁻¹)⁻¹ *ᵥ u₀) i • S.m₁) := by
      rw [← packState_smul, ← packState_smul, ← packState_add]
      congr 1; funext i
      rw [diagOddR_inv_mulVec hz, diagOddR_inv_mulVec (inv_ne_zero hz), inv_inv]
      simp only [ctrl03]
      by_cases hi : i = 0 ∨ i = 3
      · simp only [hi, decide_true, ↓reduceIte, Matrix.mulVec_smul, hUadj_a₀]
        funext q; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · simp only [hi, decide_false, ↓reduceIte, Bool.false_eq_true, ha₀_eq]
        funext q; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hright, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have hp := (hM_eval ((diagOddR z)⁻¹ *ᵥ u₀)).1
    have hm := (hM_eval ((diagOddR z⁻¹)⁻¹ *ᵥ u₀)).2
    simp only [hd_even, ↓reduceIte] at hp hm
    rw [hp, hm]
    set vp : Fin 4 → ℂ :=
      ((z ^ d)⁻¹ • evalFactorization steps R₀ (z ^ 2)) *ᵥ ((diagOddR z)⁻¹ *ᵥ u₀)
    set vm : Fin 4 → ℂ :=
      (((z⁻¹) ^ d)⁻¹ • evalFactorization steps R₀ ((z⁻¹) ^ 2)) *ᵥ ((diagOddR z⁻¹)⁻¹ *ᵥ u₀)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    rw [controlledOracleMatrix_mulVec, controlledOracleMatrix_mulVec,
      ancillaGateMatrix_liftFreshUnitary_mulVec, ancillaGateMatrix_liftFreshUnitary_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, packState, split4_zeroBits]
    have hsum_p : (∑ j : Fin 4, hadamard4 0 j *
        (if ctrl12 j then U_H.1ᴴ *ᵥ (vp j • S.m₂) else vp j • S.m₂) (zeroBits m, s)) =
        (hadamard4 * U₀ z * hadamard4) 0 0 * v s := by
      have hterm : ∀ j : Fin 4,
          (if ctrl12 j then U_H.1ᴴ *ᵥ (vp j • S.m₂) else vp j • S.m₂) (zeroBits m, s) =
          ((diagOddL z)⁻¹ *ᵥ vp) j * v s := fun j => by
        rw [diagOddL_inv_mulVec hz]
        simp only [ctrl12]
        by_cases hj : j = 1 ∨ j = 2
        · simp only [hj, decide_true, ↓reduceIte, Matrix.mulVec_smul, S.Uadj_m₂,
            Pi.smul_apply, smul_eq_mul, S.top_m₁]; ring
        · simp only [hj, decide_false, ↓reduceIte, Bool.false_eq_true, Pi.smul_apply, smul_eq_mul,
            S.top_m₂, one_mul]
      simp_rw [hterm, ← mul_assoc, ← Finset.sum_mul]
      congr 1
      have hrow : ∑ j : Fin 4, hadamard4 0 j * ((diagOddL z)⁻¹ *ᵥ vp) j =
          (hadamard4 * ((diagOddL z)⁻¹ *
            ((z ^ d)⁻¹ • evalFactorization steps R₀ (z ^ 2)) * (diagOddR z)⁻¹) *
            hadamard4) 0 0 := by
        have h1 : (hadamard4 * ((diagOddL z)⁻¹ *
            ((z ^ d)⁻¹ • evalFactorization steps R₀ (z ^ 2)) * (diagOddR z)⁻¹) *
            hadamard4) 0 0 =
            (hadamard4 *ᵥ ((diagOddL z)⁻¹ *ᵥ vp)) 0 := by
          dsimp only [vp]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_apply]
          simp only [Matrix.mulVec, dotProduct, hu₀_eq, Matrix.mul_assoc]
        rw [h1]; rfl
      simpa only [U₀, d, hd_even, ↓reduceIte] using hrow
    have hsum_m : (∑ j : Fin 4, hadamard4 0 j *
        (if ctrl12 j then U_H.1ᴴ *ᵥ (vm j • S.p₂) else vm j • S.p₂) (zeroBits m, s)) =
        (hadamard4 * U₀ z⁻¹ * hadamard4) 0 0 * v s := by
      have hterm : ∀ j : Fin 4,
          (if ctrl12 j then U_H.1ᴴ *ᵥ (vm j • S.p₂) else vm j • S.p₂) (zeroBits m, s) =
          ((diagOddL z⁻¹)⁻¹ *ᵥ vm) j * v s := fun j => by
        rw [diagOddL_inv_mulVec (inv_ne_zero hz)]
        simp only [ctrl12]
        by_cases hj : j = 1 ∨ j = 2
        · simp only [hj, decide_true, ↓reduceIte, Matrix.mulVec_smul, S.Uadj_p₂,
            Pi.smul_apply, smul_eq_mul, S.top_p₁]; ring
        · simp only [hj, decide_false, ↓reduceIte, Bool.false_eq_true, Pi.smul_apply, smul_eq_mul,
            S.top_p₂, one_mul]
      simp_rw [hterm, ← mul_assoc, ← Finset.sum_mul]
      congr 1
      have hrow : ∑ j : Fin 4, hadamard4 0 j * ((diagOddL z⁻¹)⁻¹ *ᵥ vm) j =
          (hadamard4 * ((diagOddL z⁻¹)⁻¹ *
            (((z⁻¹) ^ d)⁻¹ • evalFactorization steps R₀ ((z⁻¹) ^ 2)) * (diagOddR z⁻¹)⁻¹) *
            hadamard4) 0 0 := by
        have h1 : (hadamard4 * ((diagOddL z⁻¹)⁻¹ *
            (((z⁻¹) ^ d)⁻¹ • evalFactorization steps R₀ ((z⁻¹) ^ 2)) * (diagOddR z⁻¹)⁻¹) *
            hadamard4) 0 0 =
            (hadamard4 *ᵥ ((diagOddL z⁻¹)⁻¹ *ᵥ vm)) 0 := by
          dsimp only [vm]
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_apply]
          simp only [Matrix.mulVec, dotProduct, hu₀_eq, Matrix.mul_assoc]
        rw [h1]; rfl
      simpa only [U₀, d, hd_even, ↓reduceIte] using hrow
    rw [show hadamard4U.1 = hadamard4 from rfl, hsum_p, hsum_m]
    ring

/-! ### Constructing Qubitization Subspaces for Every Eigenpair of $H / \alpha$ -/

private theorem eigenpair_norm_le_one {m n : ℕ} {α : ℝ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {U_H : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    (hblk : IsBlockEncoding α 0 U_H H)
    {v : (Fin n → Bool) → ℂ} {μ : ℝ} (hv : H *ᵥ v = (μ : ℂ) • v) (hv_ne : v ≠ 0) :
    μ / α ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨hα, htop⟩ := isBlockEncoding_zero_iff.mp hblk
  set a₀ : (Fin m → Bool) × (Fin n → Bool) → ℂ := fun q => if q.1 = zeroBits m then v q.2 else 0
  have hnorm_a₀ : ∑ q : (Fin m → Bool) × (Fin n → Bool), ‖a₀ q‖ ^ 2 = ∑ s, ‖v s‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (zeroBits m)]
    · refine Finset.sum_congr rfl fun s _ => by simp [a₀]
    · intro a _ ha; refine Finset.sum_eq_zero fun s _ => by simp [a₀, ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hunitary_norm : ∑ q, ‖(U_H.1 *ᵥ a₀) q‖ ^ 2 = ∑ q, ‖a₀ q‖ ^ 2 := by
    have hdot : (star (U_H.1 *ᵥ a₀)) ⬝ᵥ (U_H.1 *ᵥ a₀) = (star a₀) ⬝ᵥ a₀ := by
      have hUU : U_H.1ᴴ * U_H.1 = 1 := (Matrix.mem_unitaryGroup_iff').mp U_H.2
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        ← Matrix.dotProduct_mulVec, hUU, Matrix.one_mulVec]
    have hre := congrArg Complex.re hdot
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum] at hre
    have hterm : ∀ w : (Fin m → Bool) × (Fin n → Bool) → ℂ,
        ∑ q, (starRingEnd ℂ (w q) * w q).re = ∑ q, ‖w q‖ ^ 2 := fun w =>
      Finset.sum_congr rfl fun q _ => by
        rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hterm, hterm] at hre
    exact hre
  have htop_act : ∀ s, (U_H.1 *ᵥ a₀) (zeroBits m, s) = ((μ / α : ℝ) : ℂ) * v s := fun s => by
    have h1 : (U_H.1 *ᵥ a₀) (zeroBits m, s) = (topLeftBlock U_H.1 *ᵥ v) s := by
      simp only [Matrix.mulVec, dotProduct, topLeftBlock_apply]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (zeroBits m)]
      · refine Finset.sum_congr rfl fun t _ => by simp [a₀]
      · intro a _ ha; refine Finset.sum_eq_zero fun t _ => by simp [a₀, ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, htop, Matrix.smul_mulVec, hv, smul_smul, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  have hle_sum : ∑ s, ‖(U_H.1 *ᵥ a₀) (zeroBits m, s)‖ ^ 2 ≤ ∑ q, ‖(U_H.1 *ᵥ a₀) q‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun a => ∑ s, ‖(U_H.1 *ᵥ a₀) (a, s)‖ ^ 2)
      (fun a _ => Finset.sum_nonneg fun s _ => sq_nonneg _) (Finset.mem_univ (zeroBits m))
  have htop_sum : ∑ s, ‖(U_H.1 *ᵥ a₀) (zeroBits m, s)‖ ^ 2 = (μ / α) ^ 2 * ∑ s, ‖v s‖ ^ 2 := by
    simp_rw [htop_act, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      ← Finset.mul_sum]
  have hv_pos : 0 < ∑ s, ‖v s‖ ^ 2 := by
    obtain ⟨s, hs⟩ : ∃ s, v s ≠ 0 := by
      by_contra hall; push Not at hall; exact hv_ne (funext hall)
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨s, Finset.mem_univ s, sq_pos_of_pos (norm_pos_iff.mpr hs)⟩
  have hsq_le : (μ / α) ^ 2 ≤ 1 := by
    have h1 : (μ / α) ^ 2 * ∑ s, ‖v s‖ ^ 2 ≤ 1 * ∑ s, ‖v s‖ ^ 2 := by
      linarith [hnorm_a₀, hunitary_norm, hle_sum, htop_sum]
    exact le_of_mul_le_mul_right h1 hv_pos
  constructor <;> nlinarith [sq_nonneg (μ / α - 1), sq_nonneg (μ / α + 1)]

private noncomputable def buildQubitizationSubspace {m n : ℕ} {α : ℝ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian)
    {U_H : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    (hblk : IsBlockEncoding α 0 U_H H)
    {v : (Fin n → Bool) → ℂ} {μ : ℝ} (hv : H *ᵥ v = (μ : ℂ) • v) (hv_ne : v ≠ 0) :
    QubitizationSubspace U_H v (Complex.exp ((Real.arccos (μ / α) : ℂ) * Complex.I)) := by
  obtain ⟨hα, htop⟩ := isBlockEncoding_zero_iff.mp hblk
  have hmem : μ / α ∈ Icc (-1 : ℝ) 1 := eigenpair_norm_le_one hblk hv hv_ne
  set lam : ℝ := μ / α
  set θ : ℝ := Real.arccos lam
  set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hcos : Real.cos θ = lam := Real.cos_arccos hmem.1 hmem.2
  have hsin_sq : Real.sin θ ^ 2 + lam ^ 2 = 1 := by rw [← hcos]; exact Real.sin_sq_add_cos_sq θ
  have hz_eq : z = (lam : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    dsimp only [z]; rw [Complex.exp_ofReal_mul_I, hcos]
  have hz_inv : z⁻¹ = (lam : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    dsimp only [z]
    rw [← Complex.exp_neg,
      show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, hcos]
    push_cast; ring
  set a₀ : (Fin m → Bool) × (Fin n → Bool) → ℂ := fun q => if q.1 = zeroBits m then v q.2 else 0
  have hrefl_a₀ : reflVec a₀ = a₀ := by
    funext q; simp only [reflVec, a₀]; split_ifs <;> simp
  have htop_adj : topLeftBlock U_H.1ᴴ = ((α⁻¹ : ℝ) : ℂ) • H := by
    have h1 : topLeftBlock U_H.1ᴴ = (topLeftBlock U_H.1)ᴴ := by
      ext i j; simp [topLeftBlock_apply, Matrix.conjTranspose_apply]
    rw [h1, htop, Matrix.conjTranspose_smul, hH.eq, RCLike.star_def, Complex.conj_ofReal]
  have hU_a₀_top : ∀ s, (U_H.1 *ᵥ a₀) (zeroBits m, s) = (lam : ℂ) * v s := fun s => by
    have h1 : (U_H.1 *ᵥ a₀) (zeroBits m, s) = (topLeftBlock U_H.1 *ᵥ v) s := by
      simp only [Matrix.mulVec, dotProduct, topLeftBlock_apply]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (zeroBits m)]
      · refine Finset.sum_congr rfl fun t _ => by simp [a₀]
      · intro a _ ha; refine Finset.sum_eq_zero fun t _ => by simp [a₀, ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, htop, Matrix.smul_mulVec, hv, smul_smul, Pi.smul_apply, smul_eq_mul]
    dsimp only [lam]; push_cast; ring
  have hUadj_a₀_top : ∀ s, (U_H.1ᴴ *ᵥ a₀) (zeroBits m, s) = (lam : ℂ) * v s := fun s => by
    have h1 : (U_H.1ᴴ *ᵥ a₀) (zeroBits m, s) = (topLeftBlock U_H.1ᴴ *ᵥ v) s := by
      simp only [Matrix.mulVec, dotProduct, topLeftBlock_apply]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (zeroBits m)]
      · refine Finset.sum_congr rfl fun t _ => by simp [a₀]
      · intro a _ ha; refine Finset.sum_eq_zero fun t _ => by simp [a₀, ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, htop_adj, Matrix.smul_mulVec, hv, smul_smul, Pi.smul_apply, smul_eq_mul]
    dsimp only [lam]; push_cast; ring
  by_cases hsin0 : Real.sin θ = 0
  · -- Degenerate boundary case |λ| = 1: 1D invariant subspace spanned by a₀.
    have hlam_sq : lam ^ 2 = 1 := by nlinarith [hsin_sq, hsin0]
    have hz_lam : z = (lam : ℂ) := by rw [hz_eq, hsin0]; simp
    have hz_inv_lam : z⁻¹ = (lam : ℂ) := by rw [hz_inv, hsin0]; simp
    have hnorm_a₀ : ∑ q, ‖a₀ q‖ ^ 2 = ∑ s, ‖v s‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (zeroBits m)]
      · refine Finset.sum_congr rfl fun s _ => by simp [a₀]
      · intro a _ ha; refine Finset.sum_eq_zero fun s _ => by simp [a₀, ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hvanish : ∀ (W : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ),
        (∀ s, (W.1 *ᵥ a₀) (zeroBits m, s) = (lam : ℂ) * v s) →
        W.1 *ᵥ a₀ = (lam : ℂ) • a₀ := by
      intro W hWtop
      have hunit : ∑ q, ‖(W.1 *ᵥ a₀) q‖ ^ 2 = ∑ s, ‖v s‖ ^ 2 := by
        rw [← hnorm_a₀]
        have hdot : (star (W.1 *ᵥ a₀)) ⬝ᵥ (W.1 *ᵥ a₀) = (star a₀) ⬝ᵥ a₀ := by
          have hWW : W.1ᴴ * W.1 = 1 := (Matrix.mem_unitaryGroup_iff').mp W.2
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
            ← Matrix.dotProduct_mulVec, hWW, Matrix.one_mulVec]
        have hre := congrArg Complex.re hdot
        simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum] at hre
        have ht : ∀ w : (Fin m → Bool) × (Fin n → Bool) → ℂ,
            ∑ q, (starRingEnd ℂ (w q) * w q).re = ∑ q, ‖w q‖ ^ 2 := fun w =>
          Finset.sum_congr rfl fun q _ => by
            rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [ht, ht] at hre; exact hre
      have htop_sum : ∑ s, ‖(W.1 *ᵥ a₀) (zeroBits m, s)‖ ^ 2 = ∑ s, ‖v s‖ ^ 2 := by
        simp_rw [hWtop, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
          hlam_sq, one_mul]
      have hrest_zero : ∑ a ∈ Finset.univ.erase (zeroBits m),
          ∑ s, ‖(W.1 *ᵥ a₀) (a, s)‖ ^ 2 = 0 := by
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun a => ∑ s, ‖(W.1 *ᵥ a₀) (a, s)‖ ^ 2) (Finset.mem_univ (zeroBits m))
        have htot : ∑ a, ∑ s, ‖(W.1 *ᵥ a₀) (a, s)‖ ^ 2 = ∑ q, ‖(W.1 *ᵥ a₀) q‖ ^ 2 :=
          (Fintype.sum_prod_type (f := fun q => ‖(W.1 *ᵥ a₀) q‖ ^ 2)).symm
        linarith
      funext ⟨a, s⟩
      by_cases ha : a = zeroBits m
      · subst ha; simp [a₀, hWtop s]
      · simp only [Pi.smul_apply, smul_eq_mul, a₀, ha, ↓reduceIte, mul_zero]
        have hsum_a : ∑ t, ‖(W.1 *ᵥ a₀) (a, t)‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
            Finset.sum_nonneg fun t _ => sq_nonneg _).mp hrest_zero a
            (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩)
        have hsq0 : ‖(W.1 *ᵥ a₀) (a, s)‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg _).mp hsum_a s (Finset.mem_univ s)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hUa₀ : U_H.1 *ᵥ a₀ = (lam : ℂ) • a₀ := hvanish U_H hU_a₀_top
    have hUadja₀ : U_H.1ᴴ *ᵥ a₀ = (lam : ℂ) • a₀ := by
      let Uadj : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ := ⟨U_H.1ᴴ, by
        rw [Matrix.mem_unitaryGroup_iff']
        change (U_H.1ᴴ)ᴴ * U_H.1ᴴ = 1
        rw [Matrix.conjTranspose_conjTranspose]
        exact (Matrix.mem_unitaryGroup_iff).mp U_H.2⟩
      exact hvanish Uadj hUadj_a₀_top
    refine
      { p₁ := a₀, m₁ := a₀, p₂ := a₀, m₂ := a₀
        refl_p₁ := hrefl_a₀, refl_m₁ := hrefl_a₀, refl_p₂ := hrefl_a₀, refl_m₂ := hrefl_a₀
        U_p₁ := by rw [hz_lam]; exact hUa₀
        U_m₁ := by rw [hz_inv_lam]; exact hUa₀
        Uadj_p₂ := by rw [hz_inv_lam]; exact hUadja₀
        Uadj_m₂ := by rw [hz_lam]; exact hUadja₀
        a₀_eq := by funext q; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        Uadj_a₀ := by
          rw [hUadja₀, hz_inv_lam, hz_lam]
          funext q; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        top_p₁ := fun s => by simp [a₀]
        top_m₁ := fun s => by simp [a₀]
        top_p₂ := fun s => by simp [a₀]
        top_m₂ := fun s => by simp [a₀] }
  · -- Generic 2D invariant subspace |λ| < 1 (sin θ ≠ 0).
    have hsin_c : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin0
    set b₁ : (Fin m → Bool) × (Fin n → Bool) → ℂ :=
      ((Real.sin θ : ℂ)⁻¹) • (U_H.1ᴴ *ᵥ a₀ - (lam : ℂ) • a₀)
    set b₂ : (Fin m → Bool) × (Fin n → Bool) → ℂ :=
      ((Real.sin θ : ℂ)⁻¹) • (U_H.1 *ᵥ a₀ - (lam : ℂ) • a₀)
    have hb₁_top : ∀ s, b₁ (zeroBits m, s) = 0 := fun s => by
      simp [b₁, a₀, hUadj_a₀_top s]
    have hb₂_top : ∀ s, b₂ (zeroBits m, s) = 0 := fun s => by
      simp [b₂, a₀, hU_a₀_top s]
    have hrefl_b₁ : reflVec b₁ = -b₁ := by
      funext ⟨a, s⟩
      by_cases ha : a = zeroBits m
      · subst ha; simp [reflVec, hb₁_top s]
      · simp [reflVec, ha]
    have hrefl_b₂ : reflVec b₂ = -b₂ := by
      funext ⟨a, s⟩
      by_cases ha : a = zeroBits m
      · subst ha; simp [reflVec, hb₂_top s]
      · simp [reflVec, ha]
    have hU_a₀ : U_H.1 *ᵥ a₀ = (lam : ℂ) • a₀ + (Real.sin θ : ℂ) • b₂ := by
      dsimp only [b₂]; rw [smul_smul, mul_inv_cancel₀ hsin_c, one_smul]; abel
    have hUadj_a₀ : U_H.1ᴴ *ᵥ a₀ = (lam : ℂ) • a₀ + (Real.sin θ : ℂ) • b₁ := by
      dsimp only [b₁]; rw [smul_smul, mul_inv_cancel₀ hsin_c, one_smul]; abel
    have hU_b₁ : U_H.1 *ᵥ b₁ = (Real.sin θ : ℂ) • a₀ - (lam : ℂ) • b₂ := by
      have h1 : (Real.sin θ : ℂ) • (U_H.1 *ᵥ b₁) =
          (Real.sin θ : ℂ) • ((Real.sin θ : ℂ) • a₀ - (lam : ℂ) • b₂) := by
        have hUU : U_H.1 *ᵥ (U_H.1ᴴ *ᵥ a₀) = a₀ := by
          have hUU1 : U_H.1 * U_H.1ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp U_H.2
          rw [Matrix.mulVec_mulVec, hUU1, Matrix.one_mulVec]
        have hact := congrArg (U_H.1 *ᵥ ·) hUadj_a₀
        rw [hUU, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hU_a₀] at hact
        funext q
        have hq := congrFun hact q
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hq ⊢
        have hsqc : (Real.sin θ : ℂ) ^ 2 + (lam : ℂ) ^ 2 = 1 := by exact_mod_cast hsin_sq
        linear_combination -hq - a₀ q * hsqc
      exact smul_right_injective _ hsin_c h1
    have hUadj_b₂ : U_H.1ᴴ *ᵥ b₂ = (Real.sin θ : ℂ) • a₀ - (lam : ℂ) • b₁ := by
      have h1 : (Real.sin θ : ℂ) • (U_H.1ᴴ *ᵥ b₂) =
          (Real.sin θ : ℂ) • ((Real.sin θ : ℂ) • a₀ - (lam : ℂ) • b₁) := by
        have hUU : U_H.1ᴴ *ᵥ (U_H.1 *ᵥ a₀) = a₀ := by
          have hUU1 : U_H.1ᴴ * U_H.1 = 1 := (Matrix.mem_unitaryGroup_iff').mp U_H.2
          rw [Matrix.mulVec_mulVec, hUU1, Matrix.one_mulVec]
        have hact := congrArg (U_H.1ᴴ *ᵥ ·) hU_a₀
        rw [hUU, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hUadj_a₀] at hact
        funext q
        have hq := congrFun hact q
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hq ⊢
        have hsqc : (Real.sin θ : ℂ) ^ 2 + (lam : ℂ) ^ 2 = 1 := by exact_mod_cast hsin_sq
        linear_combination -hq - a₀ q * hsqc
      exact smul_right_injective _ hsin_c h1
    refine
      { p₁ := a₀ + Complex.I • b₁
        m₁ := a₀ - Complex.I • b₁
        p₂ := a₀ - Complex.I • b₂
        m₂ := a₀ + Complex.I • b₂
        refl_p₁ := by rw [reflVec_add, hrefl_a₀, reflVec_smul, hrefl_b₁, smul_neg, sub_eq_add_neg]
        refl_m₁ := by rw [reflVec_sub, hrefl_a₀, reflVec_smul, hrefl_b₁, smul_neg, sub_neg_eq_add]
        refl_p₂ := by rw [reflVec_sub, hrefl_a₀, reflVec_smul, hrefl_b₂, smul_neg, sub_neg_eq_add]
        refl_m₂ := by rw [reflVec_add, hrefl_a₀, reflVec_smul, hrefl_b₂, smul_neg, sub_eq_add_neg]
        U_p₁ := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, hU_a₀, hU_b₁, hz_eq]
          funext q; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring_nf; rw [Complex.I_sq]; ring
        U_m₁ := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hU_a₀, hU_b₁, hz_inv]
          funext q; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring_nf; rw [Complex.I_sq]; ring
        Uadj_p₂ := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hUadj_a₀, hUadj_b₂, hz_inv]
          funext q; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring_nf; rw [Complex.I_sq]; ring
        Uadj_m₂ := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, hUadj_a₀, hUadj_b₂, hz_eq]
          funext q; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring_nf; rw [Complex.I_sq]; ring
        a₀_eq := by
          funext q; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        Uadj_a₀ := by
          rw [hUadj_a₀, hz_inv, hz_eq]
          funext q; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring_nf; rw [Complex.I_sq]; ring
        top_p₁ := fun s => by simp [a₀, hb₁_top s]
        top_m₁ := fun s => by simp [a₀, hb₁_top s]
        top_p₂ := fun s => by simp [a₀, hb₂_top s]
        top_m₂ := fun s => by simp [a₀, hb₂_top s] }

/-! ### Main GQSP Block-Encoding Theorems -/

/-- Given real even/odd polynomials $(p_{\mathrm{even}}, p_{\mathrm{odd}})$ of degree $\le d$
satisfying $p_{\mathrm{even}}(x)^2 + p_{\mathrm{odd}}(x)^2 \le 1$ on $[-1, 1]$, constructs an
$H$-independent `OracleCircuit m 2` with `C.queryCount = d + 2` whose top-left block on any
$(\alpha, m, 0)$-block encoding $U_H$ of any $n$-qubit Hermitian $H$ acts on every eigenvector $v$
of $H$ with real eigenvalue $\mu$ as multiplication by
$p_{\mathrm{even}}(\mu / \alpha) + i p_{\mathrm{odd}}(\mu / \alpha)$. -/
theorem exists_gqsp_circuit_of_parity_polys (m d : ℕ) {pEven pOdd : Polynomial ℝ}
    (hdegE : pEven.natDegree ≤ d) (hdegO : pOdd.natDegree ≤ d)
    (heven : pEven.comp (-Polynomial.X) = pEven) (hodd : pOdd.comp (-Polynomial.X) = -pOdd)
    (hbdd : ∀ x ∈ Icc (-1 : ℝ) 1, pEven.eval x ^ 2 + pOdd.eval x ^ 2 ≤ 1) :
    ∃ C : OracleCircuit m 2,
      C.queryCount = d + 2 ∧
      ∀ {n : ℕ} {α : ℝ}
        {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ},
        H.IsHermitian →
        ∀ {U_H : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ},
          IsBlockEncoding α 0 U_H H →
          ∀ {v : (Fin n → Bool) → ℂ} {μ : ℝ},
            H *ᵥ v = (μ : ℂ) • v → v ≠ 0 →
            topLeftBlock (C.eval U_H).1 *ᵥ v =
              (Complex.ofReal (pEven.eval (μ / α)) +
                Complex.I * Complex.ofReal (pOdd.eval (μ / α))) • v := by
  obtain ⟨M, hM_u, hM_00⟩ := exists_unitary_matrix_poly_of_parity_polys hdegE hdegO heven hodd hbdd
  obtain ⟨steps, R₀, hlen, hfact⟩ := unitary_matrix_poly_factorization d M hM_u
  refine ⟨gqspCircuit m steps R₀, ?_, ?_⟩
  · rw [gqspCircuit_queryCount, hlen]
  · intro n α H hH U_H hblk v μ hv hv_ne
    have hmem : μ / α ∈ Icc (-1 : ℝ) 1 := eigenpair_norm_le_one hblk hv hv_ne
    set θ : ℝ := Real.arccos (μ / α)
    set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hcos : Real.cos θ = μ / α := Real.cos_arccos hmem.1 hmem.2
    have hcos_neg : Real.cos (-θ) = μ / α := by rw [Real.cos_neg, hcos]
    have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
    have hz_neg : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) = z⁻¹ := by
      dsimp only [z]; rw [← Complex.exp_neg]; congr 1; push_cast; ring
    let S := buildQubitizationSubspace hH hblk hv hv_ne
    funext s
    have happ := eval_gqspCircuit_topLeft_apply hz_ne S steps R₀ s
    have hpos_00 := hM_00 θ
    have hneg_00 := hM_00 (-θ)
    rw [hcos] at hpos_00
    rw [hcos_neg, hz_neg] at hneg_00
    have heq_f1 : evalFactorization steps R₀ (z ^ 2) = evalMatrixPoly d M (z ^ 2) :=
      (hfact (z ^ 2)).symm
    have heq_f2 : evalFactorization steps R₀ ((z⁻¹) ^ 2) = evalMatrixPoly d M ((z⁻¹) ^ 2) :=
      (hfact ((z⁻¹) ^ 2)).symm
    simp only [hlen, heq_f1, heq_f2] at happ
    rw [hpos_00, hneg_00] at happ
    rw [happ]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- End-to-end GQSP Hamiltonian simulation theorem: given real even/odd polynomials
$(p_{\mathrm{even}}, p_{\mathrm{odd}})$ of degree $\le d$ bounded in modulus by $1$ on $[-1, 1]$
and approximating $e^{-i (\alpha t) x}$ within $\epsilon$ on $[-1, 1]$, constructs an
$H$-independent `OracleCircuit m 2` with `C.queryCount = d + 2` that implements a
$(1, m + 2, \epsilon)$-block encoding of $e^{-i t H}$ for every $n$-qubit Hermitian $H$ and
every $(\alpha, m, 0)$-block encoding $U_H$ of $H$. -/
theorem exists_hamiltonian_sim_circuit_of_parity_polys (m d : ℕ) {α t ε : ℝ}
    (hε0 : 0 ≤ ε) {pEven pOdd : Polynomial ℝ}
    (hdegE : pEven.natDegree ≤ d) (hdegO : pOdd.natDegree ≤ d)
    (heven : pEven.comp (-Polynomial.X) = pEven) (hodd : pOdd.comp (-Polynomial.X) = -pOdd)
    (hbdd : ∀ x ∈ Icc (-1 : ℝ) 1, pEven.eval x ^ 2 + pOdd.eval x ^ 2 ≤ 1)
    (happrox : ∀ x ∈ Icc (-1 : ℝ) 1,
      ‖Complex.exp (-Complex.I * ((α * t : ℝ) : ℂ) * (x : ℂ)) -
          (Complex.ofReal (pEven.eval x) + Complex.I * Complex.ofReal (pOdd.eval x))‖ ≤ ε) :
    ∃ C : OracleCircuit m 2,
      C.queryCount = d + 2 ∧
      ∀ {n : ℕ}
        {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ},
        H.IsHermitian →
        ∀ {U_H : Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ},
          IsBlockEncoding α 0 U_H H →
          IsBlockEncoding 1 ε (C.eval U_H) (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) := by
  obtain ⟨C, hq, hact⟩ := exists_gqsp_circuit_of_parity_polys m d hdegE hdegO heven hodd hbdd
  refine ⟨C, hq, ?_⟩
  intro n H hH U_H hblk
  obtain ⟨hα, _⟩ := isBlockEncoding_zero_iff.mp hblk
  rw [isBlockEncoding_iff]
  refine ⟨zero_lt_one, hε0, ?_⟩
  simp only [Complex.ofReal_one, one_smul]
  -- Diagonalize both exp((-I * t) • H) and topLeftBlock (C.eval U_H).1 in H's eigenbasis.
  set V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := hH.eigenvectorUnitary.1
  have hV_u : V ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := hH.eigenvectorUnitary.2
  have hV_unit : IsUnit V :=
    ⟨⟨V, Vᴴ, (Matrix.mem_unitaryGroup_iff).mp hV_u, (Matrix.mem_unitaryGroup_iff').mp hV_u⟩, rfl⟩
  have hV_inv : V⁻¹ = Vᴴ := Matrix.inv_eq_right_inv ((Matrix.mem_unitaryGroup_iff).mp hV_u)
  have hH_spec : H = V * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * Vᴴ := by
    simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  have hexp_eq : NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) =
      V * Matrix.diagonal (fun k =>
        Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues k : ℂ))) * Vᴴ := by
    have hsmul : (-Complex.I * (t : ℂ)) • H =
        V * Matrix.diagonal (fun k => (-Complex.I * (t : ℂ)) * (hH.eigenvalues k : ℂ)) * V⁻¹ := by
      conv_lhs => rw [hH_spec]
      rw [hV_inv, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j
      simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hsmul, Matrix.exp_conj V _ hV_unit, Matrix.exp_diagonal, hV_inv]
    congr 2; ext i j
    simp only [Matrix.diagonal_apply, Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  have hblk_eq : topLeftBlock (C.eval U_H).1 =
      V * Matrix.diagonal (fun k =>
        Complex.ofReal (pEven.eval (hH.eigenvalues k / α)) +
          Complex.I * Complex.ofReal (pOdd.eval (hH.eigenvalues k / α))) * Vᴴ := by
    have hmul_V : topLeftBlock (C.eval U_H).1 * V =
        V * Matrix.diagonal (fun k =>
          Complex.ofReal (pEven.eval (hH.eigenvalues k / α)) +
            Complex.I * Complex.ofReal (pOdd.eval (hH.eigenvalues k / α))) := by
      ext s k
      have hcol : V *ᵥ Pi.single k (1 : ℂ) = ⇑(hH.eigenvectorBasis k) := by
        simp [V]
      have hne : (⇑(hH.eigenvectorBasis k) : (Fin n → Bool) → ℂ) ≠ 0 := by
        intro h0
        have hnorm := (hH.eigenvectorBasis.orthonormal.1 k)
        have : hH.eigenvectorBasis k = 0 := by
          ext x; exact congrFun h0 x
        rw [this, norm_zero] at hnorm
        norm_num at hnorm
      have heig : H *ᵥ ⇑(hH.eigenvectorBasis k) =
          (hH.eigenvalues k : ℂ) • ⇑(hH.eigenvectorBasis k) := by
        simpa using hH.mulVec_eigenvectorBasis k
      have hact_k := hact hH hblk heig hne
      have hLHS : (topLeftBlock (C.eval U_H).1 * V) s k =
          (topLeftBlock (C.eval U_H).1 *ᵥ ⇑(hH.eigenvectorBasis k)) s := by
        rw [← hcol, Matrix.mulVec_mulVec]
        simp [Matrix.mulVec_single]
      have hRHS : (V * Matrix.diagonal (fun j =>
          Complex.ofReal (pEven.eval (hH.eigenvalues j / α)) +
            Complex.I * Complex.ofReal (pOdd.eval (hH.eigenvalues j / α)))) s k =
          (Complex.ofReal (pEven.eval (hH.eigenvalues k / α)) +
            Complex.I * Complex.ofReal (pOdd.eval (hH.eigenvalues k / α))) *
            (hH.eigenvectorBasis k : (Fin n → Bool) → ℂ) s := by
        rw [Matrix.mul_diagonal, mul_comm]
        have hVk : V s k = (hH.eigenvectorBasis k : (Fin n → Bool) → ℂ) s :=
          hH.eigenvectorUnitary_apply s k
        rw [hVk]
      rw [hLHS, hact_k, hRHS, Pi.smul_apply, smul_eq_mul]
    calc
      topLeftBlock (C.eval U_H).1 = topLeftBlock (C.eval U_H).1 * (V * Vᴴ) := by
        have hVV : V * Vᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hV_u
        rw [hVV, Matrix.mul_one]
      _ = (topLeftBlock (C.eval U_H).1 * V) * Vᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = V * Matrix.diagonal _ * Vᴴ := by rw [hmul_V]
  -- Bound the L2-operator norm of the difference using unitary invariance + diagonal norm.
  have hdiff : NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) - topLeftBlock (C.eval U_H).1 =
      V * Matrix.diagonal (fun k =>
        Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues k : ℂ)) -
          (Complex.ofReal (pEven.eval (hH.eigenvalues k / α)) +
            Complex.I * Complex.ofReal (pOdd.eval (hH.eigenvalues k / α)))) * Vᴴ := by
    rw [hexp_eq, hblk_eq, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  rw [hdiff]
  have hV_norm : ‖V‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self V
    have hVV' : Vᴴ * V = 1 := (Matrix.mem_unitaryGroup_iff').mp hV_u
    rw [hVV'] at h
    have h1 : ‖(1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp
    nlinarith [norm_nonneg V]
  have hVh_norm : ‖Vᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hV_norm
  have hdiag_norm : ‖Matrix.diagonal (fun k =>
      Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues k : ℂ)) -
        (Complex.ofReal (pEven.eval (hH.eigenvalues k / α)) +
          Complex.I * Complex.ofReal (pOdd.eval (hH.eigenvalues k / α))))‖ ≤ ε := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hε0]
    intro k
    have hne : (⇑(hH.eigenvectorBasis k) : (Fin n → Bool) → ℂ) ≠ 0 := by
      intro h0
      have hnorm := hH.eigenvectorBasis.orthonormal.1 k
      have : hH.eigenvectorBasis k = 0 := by ext x; exact congrFun h0 x
      rw [this, norm_zero] at hnorm
      norm_num at hnorm
    have heig : H *ᵥ ⇑(hH.eigenvectorBasis k) =
        (hH.eigenvalues k : ℂ) • ⇑(hH.eigenvectorBasis k) := by
      simpa using hH.mulVec_eigenvectorBasis k
    have hmem : hH.eigenvalues k / α ∈ Icc (-1 : ℝ) 1 := eigenpair_norm_le_one hblk heig hne
    have harg : -Complex.I * (t : ℂ) * (hH.eigenvalues k : ℂ) =
        -Complex.I * ((α * t : ℝ) : ℂ) * ((hH.eigenvalues k / α : ℝ) : ℂ) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hα.ne']
    rw [harg]
    exact happrox (hH.eigenvalues k / α) hmem
  calc
    ‖V * Matrix.diagonal _ * Vᴴ‖
        ≤ ‖V * Matrix.diagonal _‖ * ‖Vᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖V‖ * ‖Matrix.diagonal _‖) * ‖Vᴴ‖ := by
        exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ε) * 1 := by
        gcongr
    _ = ε := by ring

end Papers.arxiv_2608_02734
