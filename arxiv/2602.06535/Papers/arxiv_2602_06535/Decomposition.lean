module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Belli, Michele Amoretti, "Algebraic
   Reduction to Improve an Optimally Bounded Quantum State Preparation Algorithm",
   arXiv:2602.06535, https://arxiv.org/abs/2602.06535. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06535.Gates
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Uniformly Controlled Gates, `Λ_n` Phase Operators, and the Single-`Λ` Reduction

This module formalizes the multi-qubit matrix decompositions of Sections 2 and 3 of Belli and
Amoretti (`arXiv:2602.06535`, `main.tex`):

- Register splitting `(Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool`, uniformly controlled gates
  `ucg V ∈ Cslib.Quantum.Gate (n + 1)` (`main.tex:105`, Figure 1), and the `MonoidHom` `ucgHom`.
- Diagonal phase operators `diagPhase` and the normalized `Λ_n` operator
  `Λ_n(θ) = diag(1, e^{iθ_1}, …, e^{iθ_{2^n - 1}})` (`main.tex:133`, Equation (2)).
- Equation (1) (`eqn:U_decomp_1`, `main.tex:109`): decomposition of an arbitrary `(n + 1)`-qubit
  UCG using `diag(e^{iα}) ⊗ I_1`, `F_{n+1}[R_z(β)]`, `I_n ⊗ (S H)`, `F_{n+1}[R_z(γ)]`,
  `I_n ⊗ (H S†)`, and `F_{n+1}[R_z(δ)]`.
- Equation (3) (`eqn:U_decomp_2`, `main.tex:137`): the SUN three-`Λ` decomposition with exact
  half-angle global phases `e^{i(α_0 - β_0/2)}`, `e^{-iγ_0/2}`, `e^{-iδ_0/2}` under standard
  `R_z(θ) = diag(e^{-iθ/2}, e^{iθ/2})`, together with a counterexample showing that unhalved phases
  `e^{-iγ_0}` fail for standard `R_z` (`not_ucgRotZ_eq_unhalved_phase_mul_lambda`) and the exact
  reconciliation under rescaled `R_z(2θ)`.
- OSUN single-`Λ` reduction (Figures 5–6, `main.tex:221-266`): every `R_y`-based UCG decomposes as
  `e^{-iγ_0/2} (I_n ⊗ S H) Λ_{n+1}(γ*) (I_n ⊗ H S†)` using a single `Λ`-type operator.

## Main definitions

- `Papers.arxiv_2602_06535.splitLastEquiv`, `lastWire`, `initWires`: register splitting and
  wire embeddings.
- `Papers.arxiv_2602_06535.ucg`, `ucgHom`, `ucgRotZ`, `ucgRotY`: uniformly controlled gates.
- `Papers.arxiv_2602_06535.diagPhase`, `lambdaOp`: diagonal phase unitaries and `Λ_n` operators.

## Main results

- `Papers.arxiv_2602_06535.ucg_eq_diag_rotZ_decomp`: Equation (1) (`main.tex:109`).
- `Papers.arxiv_2602_06535.ucg_eq_three_lambda`: Equation (3) with exact standard-`R_z` global
  phases (`main.tex:137`).
- `Papers.arxiv_2602_06535.not_ucgRotZ_eq_unhalved_phase_mul_lambda`: counterexample to the
  unhalved global-phase exponent under standard `R_z(θ) = diag(e^{-iθ/2}, e^{iθ/2})`.
- `Papers.arxiv_2602_06535.ucgRotY_eq_hadamard_rotZ`: Figure 5 (`main.tex:242`).
- `Papers.arxiv_2602_06535.ucgRotY_eq_single_lambda`: Figure 6 (`main.tex:258`).
-/

public section

namespace Papers.arxiv_2602_06535

open Matrix Complex Cslib.Quantum
open scoped Kronecker

/-- The all-zero computational basis string `|0⟩^{⊗ n}` on `n` qubits. -/
@[expose] def allZero (n : ℕ) : Fin n → Bool := fun _ => false

/-- Evaluation of `allZero`. -/
@[simp]
theorem allZero_apply (n : ℕ) (i : Fin n) : allZero n i = false := by
  rfl

/-- Splitting an `(n + 1)`-qubit bit string into its `n`-qubit control prefix and its target
(last) qubit. -/
def splitLastEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool where
  toFun x := (Fin.init x, x (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv x := Fin.snoc_init_self x
  right_inv p := by
    rcases p with ⟨u, b⟩
    exact Prod.ext (by simp) (by simp)

/-- First component of `splitLastEquiv`. -/
@[simp]
theorem splitLastEquiv_apply_fst (n : ℕ) (x : Fin (n + 1) → Bool) :
    (splitLastEquiv n x).1 = Fin.init x := by
  rfl

/-- Second component of `splitLastEquiv`. -/
@[simp]
theorem splitLastEquiv_apply_snd (n : ℕ) (x : Fin (n + 1) → Bool) :
    (splitLastEquiv n x).2 = x (Fin.last n) := by
  rfl

/-- Inverse evaluation of `splitLastEquiv`. -/
@[simp]
theorem splitLastEquiv_symm_apply (n : ℕ) (p : (Fin n → Bool) × Bool) :
    (splitLastEquiv n).symm p = Fin.snoc p.1 p.2 := by
  rfl

/-- Wire embedding selecting the last qubit of an `(n + 1)`-qubit register. -/
def lastWire (n : ℕ) : Fin 1 ↪ Fin (n + 1) :=
  ⟨fun _ => Fin.last n, fun a b _ => Subsingleton.elim a b⟩

/-- Wire embedding selecting the first `n` qubits of an `(n + 1)`-qubit register. -/
def initWires (n : ℕ) : Fin n ↪ Fin (n + 1) :=
  ⟨Fin.castSucc, Fin.castSucc_injective n⟩

/-- Evaluation of `lastWire`. -/
@[simp]
theorem lastWire_apply (n : ℕ) (i : Fin 1) : lastWire n i = Fin.last n := by
  rfl

/-- Evaluation of `initWires`. -/
@[simp]
theorem initWires_apply (n : ℕ) (i : Fin n) : initWires n i = Fin.castSucc i := by
  rfl

private lemma agree_off_lastWire_iff {n : ℕ} (y x : Fin (n + 1) → Bool) :
    (∀ j : Fin (n + 1), (¬ ∃ i : Fin 1, lastWire n i = j) → y j = x j) ↔
      Fin.init y = Fin.init x := by
  constructor
  · intro h
    funext k
    exact h (Fin.castSucc k) fun ⟨_, hk⟩ => Fin.castSucc_ne_last k hk.symm
  · intro h j hj
    revert hj
    refine Fin.lastCases ?_ ?_ j
    · intro hj; exfalso; exact hj ⟨0, rfl⟩
    · intro k _
      exact congrFun h k

private lemma agree_off_initWires_iff {n : ℕ} (y x : Fin (n + 1) → Bool) :
    (∀ j : Fin (n + 1), (¬ ∃ i : Fin n, initWires n i = j) → y j = x j) ↔
      y (Fin.last n) = x (Fin.last n) := by
  constructor
  · intro h
    exact h (Fin.last n) fun ⟨i, hi⟩ => Fin.castSucc_ne_last i hi
  · intro h j hj
    revert hj
    refine Fin.lastCases (fun _ => h) ?_ j
    intro k hj
    exfalso
    exact hj ⟨k, rfl⟩

/-- The `Bool`-indexed scalar-phase unitary `e^{iα} I_2`. -/
noncomputable def scalarPhaseUnitary (α : ℝ) : unitaryGroup Bool ℂ :=
  ⟨Complex.exp (I * (α : ℂ)) • (1 : Matrix Bool Bool ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    simp only [Matrix.mul_smul, star_smul, smul_smul, star_one, mul_one]
    have hexp : Complex.exp (I * (α : ℂ)) * star (Complex.exp (I * (α : ℂ))) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have h0 : I * (α : ℂ) + (starRingEnd ℂ) (I * (α : ℂ)) = 0 := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
      rw [h0, Complex.exp_zero]
    rw [mul_comm (star _), hexp, one_smul]⟩

/-- Entry evaluation of `scalarPhaseUnitary`. -/
@[simp]
theorem scalarPhaseUnitary_apply (α : ℝ) (b c : Bool) :
    (scalarPhaseUnitary α : Matrix Bool Bool ℂ) b c =
      if b = c then Complex.exp (I * (α : ℂ)) else 0 := by
  by_cases h : b = c <;> simp [scalarPhaseUnitary, h]

/-- **Uniformly controlled gate (UCG / multiplexor)** (`main.tex:105`, Figure 1):
block-diagonal `(n + 1)`-qubit unitary applying `V p ∈ U(2)` to the last qubit whenever the first
`n` control qubits are in basis state `p`. -/
noncomputable def ucg {n : ℕ} (V : (Fin n → Bool) → unitaryGroup Bool ℂ) : Gate (n + 1) :=
  ⟨Matrix.of fun y x =>
      if Fin.init y = Fin.init x then
        (V (Fin.init x) : Matrix Bool Bool ℂ) (y (Fin.last n)) (x (Fin.last n))
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    have hsum := Fintype.sum_equiv (splitLastEquiv n)
      (fun z : Fin (n + 1) → Bool =>
        (if Fin.init y = Fin.init z then
            (V (Fin.init z) : Matrix Bool Bool ℂ) (y (Fin.last n)) (z (Fin.last n)) else 0) *
          star (if Fin.init x = Fin.init z then
            (V (Fin.init z) : Matrix Bool Bool ℂ) (x (Fin.last n)) (z (Fin.last n)) else 0))
      (fun p : (Fin n → Bool) × Bool =>
        (if Fin.init y = p.1 then
            (V p.1 : Matrix Bool Bool ℂ) (y (Fin.last n)) p.2 else 0) *
          star (if Fin.init x = p.1 then
            (V p.1 : Matrix Bool Bool ℂ) (x (Fin.last n)) p.2 else 0))
      (fun z => rfl)
    rw [hsum, Fintype.sum_prod_type]
    by_cases hinit : Fin.init y = Fin.init x
    · have hcollapse :
          (∑ p : Fin n → Bool, ∑ b : Bool,
            (if Fin.init y = p then (V p : Matrix Bool Bool ℂ) (y (Fin.last n)) b else 0) *
              star (if Fin.init x = p then (V p : Matrix Bool Bool ℂ) (x (Fin.last n)) b else 0)) =
            ∑ b : Bool,
              (V (Fin.init x) : Matrix Bool Bool ℂ) (y (Fin.last n)) b *
                star ((V (Fin.init x) : Matrix Bool Bool ℂ) (x (Fin.last n)) b) := by
        rw [Finset.sum_eq_single (Fin.init x)]
        · simp [hinit]
        · intro p _ hp
          simp [Ne.symm hp]
        · intro hx; exact absurd (Finset.mem_univ _) hx
      rw [hcollapse]
      have hV := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (V (Fin.init x)).2)
        (y (Fin.last n))) (x (Fin.last n))
      rw [Matrix.mul_apply, Matrix.one_apply] at hV
      simp only [Matrix.star_apply] at hV
      rw [hV]
      have hyx : (y (Fin.last n) = x (Fin.last n)) ↔ y = x := by
        constructor
        · intro hlast
          rw [← Fin.snoc_init_self y, ← Fin.snoc_init_self x, hinit, hlast]
        · intro h; exact congrFun h (Fin.last n)
      exact if_congr hyx rfl rfl
    · have hne : y ≠ x := fun h => hinit (congrArg Fin.init h)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hy : Fin.init y = p
      · have hx : Fin.init x ≠ p := fun h => hinit (hy.trans h.symm)
        simp [hx]
      · simp [hy]⟩

/-- Entry evaluation of `ucg`. -/
@[simp]
theorem ucg_apply {n : ℕ} (V : (Fin n → Bool) → unitaryGroup Bool ℂ)
    (y x : Fin (n + 1) → Bool) :
    (ucg V : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) y x =
      if Fin.init y = Fin.init x then
        (V (Fin.init x) : Matrix Bool Bool ℂ) (y (Fin.last n)) (x (Fin.last n))
      else 0 := by
  rfl

/-- `ucg` as a group homomorphism from `(Fin n → Bool) → U(2)` into `Cslib.Quantum.Gate (n + 1)`. -/
noncomputable def ucgHom (n : ℕ) :
    ((Fin n → Bool) → unitaryGroup Bool ℂ) →* Gate (n + 1) where
  toFun := ucg
  map_one' := Subtype.ext <| by
    ext y x
    simp only [ucg_apply, Pi.one_apply, Submonoid.coe_one, Matrix.one_apply]
    by_cases hinit : Fin.init y = Fin.init x
    · have hyx : (y (Fin.last n) = x (Fin.last n)) ↔ y = x :=
        ⟨fun h => by rw [← Fin.snoc_init_self y, ← Fin.snoc_init_self x, hinit, h],
         fun h => congrFun h _⟩
      simp [hinit, hyx]
    · have hne : y ≠ x := fun h => hinit (congrArg Fin.init h)
      simp [hinit, hne]
  map_mul' A B := Subtype.ext <| by
    ext y x
    simp only [Submonoid.coe_mul, Matrix.mul_apply, ucg_apply, Pi.mul_apply]
    have hsum := Fintype.sum_equiv (splitLastEquiv n)
      (fun z : Fin (n + 1) → Bool =>
        (if Fin.init y = Fin.init z then
            (A (Fin.init z) : Matrix Bool Bool ℂ) (y (Fin.last n)) (z (Fin.last n)) else 0) *
          (if Fin.init z = Fin.init x then
            (B (Fin.init x) : Matrix Bool Bool ℂ) (z (Fin.last n)) (x (Fin.last n)) else 0))
      (fun p : (Fin n → Bool) × Bool =>
        (if Fin.init y = p.1 then (A p.1 : Matrix Bool Bool ℂ) (y (Fin.last n)) p.2 else 0) *
          (if p.1 = Fin.init x then (B (Fin.init x) : Matrix Bool Bool ℂ) p.2 (x (Fin.last n))
            else 0))
      (fun z => rfl)
    rw [hsum, Fintype.sum_prod_type]
    by_cases hinit : Fin.init y = Fin.init x
    · simp only [hinit, ↓reduceIte]
      rw [Finset.sum_eq_single (Fin.init x)]
      · simp only [↓reduceIte]
      · intro p _ hp; simp [hp]
      · intro hx; exact absurd (Finset.mem_univ _) hx
    · simp only [hinit, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro p _
      apply Finset.sum_eq_zero
      intro b _
      by_cases hy : Fin.init y = p
      · have hx : p ≠ Fin.init x := fun h => hinit (hy.trans h)
        simp [hx]
      · simp [hy]

/-- Product law for uniformly controlled gates: `ucg (A * B) = ucg A * ucg B`. -/
theorem ucg_mul {n : ℕ} (A B : (Fin n → Bool) → unitaryGroup Bool ℂ) :
    ucg (fun p => A p * B p) = ucg A * ucg B := by
  exact (ucgHom n).map_mul A B

/-- A constant UCG equals placing the single-qubit gate on the last wire (`I_n ⊗ U`). -/
theorem ucg_const {n : ℕ} (U : unitaryGroup Bool ℂ) :
    ucg (fun _ : Fin n → Bool => U) = place (lastWire n) (liftGate1 U) := by
  apply Subtype.ext
  ext y x
  rw [ucg_apply, place_apply, liftGate1_apply]
  exact if_congr (agree_off_lastWire_iff y x).symm rfl rfl

/-- Kronecker-product characterization of a constant UCG (`I_n ⊗ U` in `main.tex:109`). -/
theorem ucg_const_eq_kronecker {n : ℕ} (U : unitaryGroup Bool ℂ) :
    (ucg (fun _ : Fin n → Bool => U) : Matrix _ _ ℂ) =
      ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ (U : Matrix Bool Bool ℂ)).submatrix
        (splitLastEquiv n) (splitLastEquiv n) := by
  ext y x
  simp only [ucg_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    splitLastEquiv_apply_fst, splitLastEquiv_apply_snd, Matrix.one_apply]
  split_ifs <;> simp

/-- Diagonal phase unitary `diag(e^{i φ(x)})` on `n` qubits. -/
noncomputable def diagPhase {n : ℕ} (φ : (Fin n → Bool) → ℝ) : Gate n :=
  ⟨Matrix.diagonal fun x => Complex.exp (I * (φ x : ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte]
        rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        have h0 : I * (φ y : ℂ) + (starRingEnd ℂ) (I * (φ y : ℂ)) = 0 := by
          simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
        rw [h0, Complex.exp_zero]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hy; exact absurd (Finset.mem_univ _) hy
    · simp only [hyx, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hyk : y = k
      · subst hyk; simp [Ne.symm hyx]
      · simp [hyk]⟩

/-- Entry evaluation of `diagPhase`. -/
@[simp]
theorem diagPhase_apply {n : ℕ} (φ : (Fin n → Bool) → ℝ) (y x : Fin n → Bool) :
    (diagPhase φ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then Complex.exp (I * (φ x : ℂ)) else 0 := by
  simp only [diagPhase, Matrix.diagonal_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- A control-dependent scalar phase UCG equals `diag(e^{iα}) ⊗ I_1` placed on the first `n`
wires (`main.tex:109`). -/
theorem ucg_scalarPhase {n : ℕ} (α : (Fin n → Bool) → ℝ) :
    ucg (fun p => scalarPhaseUnitary (α p)) = place (initWires n) (diagPhase α) := by
  apply Subtype.ext
  ext y x
  rw [ucg_apply, place_apply, diagPhase_apply]
  simp only [scalarPhaseUnitary_apply]
  have hcomp_y : y ∘ initWires n = Fin.init y := rfl
  have hcomp_x : x ∘ initWires n = Fin.init x := rfl
  rw [hcomp_y, hcomp_x, if_congr (agree_off_initWires_iff y x) rfl rfl]
  by_cases hinit : Fin.init y = Fin.init x <;>
    by_cases hlast : y (Fin.last n) = x (Fin.last n) <;> simp [hinit, hlast]

/-- Kronecker-product characterization of `place (initWires n) (diagPhase α)` as
`diag(e^{iα}) ⊗ I_1` (`main.tex:109`). -/
theorem place_initWires_diagPhase_eq_kronecker {n : ℕ} (α : (Fin n → Bool) → ℝ) :
    (place (initWires n) (diagPhase α) : Matrix _ _ ℂ) =
      ((diagPhase α : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Bool Bool ℂ)).submatrix
        (splitLastEquiv n) (splitLastEquiv n) := by
  ext y x
  rw [← ucg_scalarPhase, ucg_apply]
  simp only [scalarPhaseUnitary_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    splitLastEquiv_apply_fst, splitLastEquiv_apply_snd, diagPhase_apply, Matrix.one_apply]
  by_cases hinit : Fin.init y = Fin.init x <;>
    by_cases hlast : y (Fin.last n) = x (Fin.last n) <;> simp [hinit, hlast]

/-- The block-diagonal `R_z`-UCG `F_{n+1}[R_z(θ)] = diag(R_z(θ_1), …, R_z(θ_{2^n}))`
(`main.tex:111`). -/
noncomputable def ucgRotZ {n : ℕ} (θ : (Fin n → Bool) → ℝ) : Gate (n + 1) :=
  ucg (fun p => rotZUnitary (θ p))

/-- The block-diagonal `R_y`-UCG `diag(R_y(γ_1), …, R_y(γ_{2^n}))` (`main.tex:221`). -/
noncomputable def ucgRotY {n : ℕ} (γ : (Fin n → Bool) → ℝ) : Gate (n + 1) :=
  ucg (fun p => rotYUnitary (γ p))

/-- Entry evaluation of `ucgRotZ`. -/
@[simp]
theorem ucgRotZ_apply {n : ℕ} (θ : (Fin n → Bool) → ℝ) (y x : Fin (n + 1) → Bool) :
    (ucgRotZ θ : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) y x =
      if y = x then
        if x (Fin.last n) then Complex.exp (I * ((θ (Fin.init x) / 2 : ℝ) : ℂ))
        else Complex.exp (I * ((-(θ (Fin.init x) / 2) : ℝ) : ℂ))
      else 0 := by
  rw [ucgRotZ, ucg_apply, coe_rotZUnitary, rotZ_apply]
  by_cases hinit : Fin.init y = Fin.init x
  · by_cases hlast : y (Fin.last n) = x (Fin.last n)
    · have hyx : y = x := by rw [← Fin.snoc_init_self y, ← Fin.snoc_init_self x, hinit, hlast]
      simp [hyx]
    · have hyx : y ≠ x := fun h => hlast (congrFun h (Fin.last n))
      simp [hinit, hlast, hyx]
  · have hyx : y ≠ x := fun h => hinit (congrArg Fin.init h)
    simp [hinit, hyx]

/-- Entry evaluation of `ucgRotY`. -/
@[simp]
theorem ucgRotY_apply {n : ℕ} (γ : (Fin n → Bool) → ℝ) (y x : Fin (n + 1) → Bool) :
    (ucgRotY γ : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) y x =
      if Fin.init y = Fin.init x then
        rotY (γ (Fin.init x)) (y (Fin.last n)) (x (Fin.last n))
      else 0 := by
  rw [ucgRotY, ucg_apply, coe_rotYUnitary]

/-- The number of nonzero `n`-qubit basis strings is `2^n - 1`, matching `θ ∈ ℝ^{2^n - 1}` in
Equation (2) (`main.tex:133`). -/
theorem card_nonzero_bitstrings (n : ℕ) :
    Fintype.card {x : Fin n → Bool // x ≠ allZero n} = 2 ^ n - 1 := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simp

/-- **Normalized diagonal phase operator `Λ_n(θ)`** (Equation (2), `main.tex:133`):
`Λ_n(θ) = diag(1, e^{iθ_1}, e^{iθ_2}, …, e^{iθ_{2^n - 1}}) ∈ U(2^n)`,
fixing `|0⟩^{⊗ n}` with phase `1` and applying `e^{iθ_x}` to every nonzero basis string `x`. -/
noncomputable def lambdaOp (n : ℕ) (θ : {x : Fin n → Bool // x ≠ allZero n} → ℝ) : Gate n :=
  diagPhase fun x => if hx : x = allZero n then 0 else θ ⟨x, hx⟩

/-- Entry evaluation of `lambdaOp`. -/
@[simp]
theorem lambdaOp_apply (n : ℕ) (θ : {x : Fin n → Bool // x ≠ allZero n} → ℝ)
    (y x : Fin n → Bool) :
    (lambdaOp n θ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then
        if hx : x = allZero n then 1 else Complex.exp (I * (θ ⟨x, hx⟩ : ℂ))
      else 0 := by
  rw [lambdaOp, diagPhase_apply]
  split_ifs with hyx hx
  · simp
  · rfl
  · rfl

/-- The `(0, 0)` diagonal entry of every `Λ_n(θ)` is `1` (Equation (2), `main.tex:133`). -/
theorem lambdaOp_apply_allZero (n : ℕ) (θ : {x : Fin n → Bool // x ≠ allZero n} → ℝ) :
    (lambdaOp n θ : Matrix _ _ ℂ) (allZero n) (allZero n) = 1 := by
  simp [lambdaOp_apply]

/-- **Global phase extraction for any diagonal phase unitary** (`main.tex:137, 269`):
`diag(e^{iφ(x)}) = e^{iφ(0)} Λ_n(φ - φ(0))`. -/
theorem diagPhase_eq_scalar_mul_lambdaOp {n : ℕ} (φ : (Fin n → Bool) → ℝ) :
    (diagPhase φ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      Complex.exp (I * (φ (allZero n) : ℂ)) •
        (lambdaOp n (fun x => φ x.1 - φ (allZero n)) :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  ext y x
  simp only [diagPhase_apply, Matrix.smul_apply, smul_eq_mul, lambdaOp_apply]
  by_cases hyx : y = x
  · subst hyx
    by_cases hx : y = allZero n
    · subst hx; simp
    · simp only [↓reduceIte, hx, ↓reduceDIte, ← Complex.exp_add]
      congr 1; push_cast; ring
  · simp [hyx]

/-- Explicit `Λ_{n+1}` phase parameters for `F_{n+1}[R_z(θ)]` after factoring out the global phase
`e^{-i θ(0)/2}` (`main.tex:137`). -/
noncomputable def rotZLambdaParams {n : ℕ} (θ : (Fin n → Bool) → ℝ) :
    {x : Fin (n + 1) → Bool // x ≠ allZero (n + 1)} → ℝ :=
  fun x =>
    (if x.1 (Fin.last n) then θ (Fin.init x.1) / 2 else -(θ (Fin.init x.1) / 2)) +
      θ (allZero n) / 2

/-- Entry evaluation of `rotZLambdaParams`. -/
@[simp]
theorem rotZLambdaParams_apply {n : ℕ} (θ : (Fin n → Bool) → ℝ)
    (x : {x : Fin (n + 1) → Bool // x ≠ allZero (n + 1)}) :
    rotZLambdaParams θ x =
      (if x.1 (Fin.last n) then θ (Fin.init x.1) / 2 else -(θ (Fin.init x.1) / 2)) +
        θ (allZero n) / 2 := by
  rfl

/-- Explicit `Λ_{n+1}` phase parameters for the merged diagonal operator
`[diag(e^{iα}) ⊗ I_1] · F_{n+1}[R_z(β)]` after factoring out `e^{i(α(0) - β(0)/2)}`
(`main.tex:111, 137`). -/
noncomputable def phaseRotZLambdaParams {n : ℕ} (α β : (Fin n → Bool) → ℝ) :
    {x : Fin (n + 1) → Bool // x ≠ allZero (n + 1)} → ℝ :=
  fun x =>
    α (Fin.init x.1) +
      (if x.1 (Fin.last n) then β (Fin.init x.1) / 2 else -(β (Fin.init x.1) / 2)) -
      (α (allZero n) - β (allZero n) / 2)

/-- Expressing `F_{n+1}[R_z(θ)]` as a global phase times a single `Λ_{n+1}` operator:
`F_{n+1}[R_z(θ)] = e^{-i θ(0)/2} Λ_{n+1}(θ*)`. -/
theorem ucgRotZ_eq_scalar_mul_lambdaOp {n : ℕ} (θ : (Fin n → Bool) → ℝ) :
    (ucgRotZ θ : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) =
      Complex.exp (I * ((-(θ (allZero n) / 2) : ℝ) : ℂ)) •
        (lambdaOp (n + 1) (rotZLambdaParams θ) :
          Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) := by
  have hdiag :
      ucgRotZ θ = diagPhase fun x : Fin (n + 1) → Bool =>
        if x (Fin.last n) then θ (Fin.init x) / 2 else -(θ (Fin.init x) / 2) := by
    apply Subtype.ext
    ext y x
    rw [ucgRotZ_apply, diagPhase_apply]
    by_cases hyx : y = x
    · subst hyx; cases y (Fin.last n) <;> simp
    · simp [hyx]
  rw [hdiag, diagPhase_eq_scalar_mul_lambdaOp]
  have hinit0 : Fin.init (allZero (n + 1)) = allZero n := rfl
  have hlast0 : allZero (n + 1) (Fin.last n) = false := rfl
  simp only [hlast0, Bool.false_eq_true, ↓reduceIte, hinit0]
  have hparams :
      (fun x : {x : Fin (n + 1) → Bool // x ≠ allZero (n + 1)} =>
        (if x.1 (Fin.last n) = true then θ (Fin.init x.1) / 2
          else -(θ (Fin.init x.1) / 2)) - -(θ (allZero n) / 2)) =
        rotZLambdaParams θ := by
    funext x
    simp only [rotZLambdaParams]
    ring
  rw [hparams]

/-- Expressing the merged diagonal operator `[diag(e^{iα}) ⊗ I_1] · F_{n+1}[R_z(β)]` as a global
phase times a single `Λ_{n+1}` operator (`main.tex:111, 137`). -/
theorem diagPhase_mul_ucgRotZ_eq_scalar_mul_lambdaOp {n : ℕ}
    (α β : (Fin n → Bool) → ℝ) :
    ((place (initWires n) (diagPhase α) * ucgRotZ β : Gate (n + 1)) :
        Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) =
      Complex.exp (I * ((α (allZero n) - β (allZero n) / 2 : ℝ) : ℂ)) •
        (lambdaOp (n + 1) (phaseRotZLambdaParams α β) :
          Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) := by
  have hprod :
      place (initWires n) (diagPhase α) * ucgRotZ β =
        diagPhase fun x : Fin (n + 1) → Bool =>
          α (Fin.init x) +
            (if x (Fin.last n) then β (Fin.init x) / 2 else -(β (Fin.init x) / 2)) := by
    apply Subtype.ext
    ext y x
    rw [Submonoid.coe_mul, Matrix.mul_apply, diagPhase_apply]
    have hdiag_left (z : Fin (n + 1) → Bool) :
        (place (initWires n) (diagPhase α) : Matrix _ _ ℂ) y z =
          if y = z then Complex.exp (I * (α (Fin.init z) : ℂ)) else 0 := by
      rw [← ucg_scalarPhase, ucg_apply, scalarPhaseUnitary_apply]
      by_cases hinit : Fin.init y = Fin.init z
      · by_cases hlast : y (Fin.last n) = z (Fin.last n)
        · have hyz : y = z := by rw [← Fin.snoc_init_self y, ← Fin.snoc_init_self z, hinit, hlast]
          simp [hyz]
        · have hyz : y ≠ z := fun h => hlast (congrFun h (Fin.last n))
          simp [hinit, hlast, hyz]
      · have hyz : y ≠ z := fun h => hinit (congrArg Fin.init h)
        simp [hinit, hyz]
    simp_rw [hdiag_left, ucgRotZ_apply]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single y]
      · cases y (Fin.last n) <;>
          simp [← Complex.exp_add, mul_add]
      · intro z _ hz; simp [Ne.symm hz]
      · intro hy; exact absurd (Finset.mem_univ _) hy
    · simp only [hyx, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hyz : y = z
      · subst hyz; simp [hyx]
      · simp [hyz]
  rw [hprod, diagPhase_eq_scalar_mul_lambdaOp]
  have hinit0 : Fin.init (allZero (n + 1)) = allZero n := rfl
  have hlast0 : allZero (n + 1) (Fin.last n) = false := rfl
  simp only [hlast0, Bool.false_eq_true, ↓reduceIte, hinit0]
  have hphase : α (allZero n) + -(β (allZero n) / 2) = α (allZero n) - β (allZero n) / 2 := by
    ring
  rw [hphase]
  rfl

/-- **Equation (1) (`eqn:U_decomp_1`, `main.tex:109`) — SUN diagonal-operator UCG decomposition**:
every `(n + 1)`-qubit uniformly controlled gate `U = ucg V` admits real parameter vectors
`α, β, γ, δ` such that
`U = [diag(e^{iα}) ⊗ I_1] · F_{n+1}[R_z(β)] · [I_n ⊗ (S H)] · F_{n+1}[R_z(γ)] ·`
`[I_n ⊗ (H S†)] · F_{n+1}[R_z(δ)]`. -/
theorem ucg_eq_diag_rotZ_decomp {n : ℕ} (V : (Fin n → Bool) → unitaryGroup Bool ℂ) :
    ∃ α β γ δ : (Fin n → Bool) → ℝ,
      ucg V =
        place (initWires n) (diagPhase α) *
          ucgRotZ β *
          place (lastWire n) (phaseSGate * Gate.hadamard) *
          ucgRotZ γ *
          place (lastWire n) (Gate.hadamard * phaseSDagGate) *
          ucgRotZ δ := by
  classical
  choose α β γ δ hV using fun p => exists_zyz_decomp (V p)
  refine ⟨α, β, γ, δ, ?_⟩
  have hpoint (p : Fin n → Bool) :
      V p =
        scalarPhaseUnitary (α p) *
          rotZUnitary (β p) *
          (phaseSUnitary * hadamardUnitary) *
          rotZUnitary (γ p) *
          (hadamardUnitary * phaseSDagUnitary) *
          rotZUnitary (δ p) := by
    apply Subtype.ext
    simp only [Submonoid.coe_mul, coe_rotZUnitary, coe_phaseSUnitary, coe_phaseSDagUnitary,
      coe_hadamardUnitary]
    have hsc : (scalarPhaseUnitary (α p) : Matrix Bool Bool ℂ) =
        Complex.exp (I * (α p : ℂ)) • (1 : Matrix Bool Bool ℂ) := by
      ext b c; by_cases h : b = c <;> simp [scalarPhaseUnitary_apply, h]
    rw [hsc, hV p, rotY_eq_phaseS_mul_hadamard_mul_rotZ (γ p)]
    simp only [Matrix.smul_mul, one_mul, Matrix.mul_assoc]
  have hfun :
      V = fun p =>
        scalarPhaseUnitary (α p) *
          rotZUnitary (β p) *
          (phaseSUnitary * hadamardUnitary) *
          rotZUnitary (γ p) *
          (hadamardUnitary * phaseSDagUnitary) *
          rotZUnitary (δ p) := funext hpoint
  rw [hfun]
  simp only [ucg_mul, ucg_scalarPhase, ucg_const, ucgRotZ, map_mul, liftGate1_phaseSUnitary,
    liftGate1_phaseSDagUnitary, liftGate1_hadamardUnitary]

/-- **Equation (3) (`eqn:U_decomp_2`, `main.tex:137`) — SUN three-`Λ` UCG decomposition**
(under standard `R_z(θ) = diag(e^{-iθ/2}, e^{iθ/2})`): every `(n + 1)`-qubit UCG `U = ucg V`
decomposes into three `Λ_{n+1}` operators interspersed with `I_n ⊗ (H S†)` and `I_n ⊗ (S H)` and
exact global phase factors `e^{i(α(0) - β(0)/2)}`, `e^{-i γ(0)/2}`, `e^{-i δ(0)/2}`. -/
theorem ucg_eq_three_lambda {n : ℕ} (V : (Fin n → Bool) → unitaryGroup Bool ℂ) :
    ∃ α β γ δ : (Fin n → Bool) → ℝ,
      (ucg V : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) =
        (Complex.exp (I * ((α (allZero n) - β (allZero n) / 2 : ℝ) : ℂ)) •
            (lambdaOp (n + 1) (phaseRotZLambdaParams α β) :
              Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ)) *
          (place (lastWire n) (phaseSGate * Gate.hadamard) :
            Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) *
          (Complex.exp (I * ((-(γ (allZero n) / 2) : ℝ) : ℂ)) •
            (lambdaOp (n + 1) (rotZLambdaParams γ) :
              Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ)) *
          (place (lastWire n) (Gate.hadamard * phaseSDagGate) :
            Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) *
          (Complex.exp (I * ((-(δ (allZero n) / 2) : ℝ) : ℂ)) •
            (lambdaOp (n + 1) (rotZLambdaParams δ) :
              Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ)) := by
  obtain ⟨α, β, γ, δ, h⟩ := ucg_eq_diag_rotZ_decomp V
  refine ⟨α, β, γ, δ, ?_⟩
  have h1 := diagPhase_mul_ucgRotZ_eq_scalar_mul_lambdaOp α β
  have h2 := ucgRotZ_eq_scalar_mul_lambdaOp γ
  have h3 := ucgRotZ_eq_scalar_mul_lambdaOp δ
  have hcoe := congrArg (fun (U : Gate (n + 1)) =>
    (U : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ)) h
  simp only [Submonoid.coe_mul] at hcoe h1
  rw [hcoe, h1, h2, h3]

/-- **Formalization Note 1 (counterexample to unhalved global-phase exponent in Equation (3),
`main.tex:137`)**: under the standard convention `R_z(θ) = diag(e^{-iθ/2}, e^{iθ/2})`, factoring
`F_1[R_z(γ)]` as `e^{-i γ_0} Λ_1(γ*)` fails (here at `n = 0`, `γ_0 = π`, where the `(0, 0)` entry
of `F_1[R_z(π)]` is `e^{-iπ/2} = -i ≠ -1 = e^{-iπ}`). -/
theorem not_ucgRotZ_eq_unhalved_phase_mul_lambda :
    ∃ γ : (Fin 0 → Bool) → ℝ, ∀ θ : {x : Fin 1 → Bool // x ≠ allZero 1} → ℝ,
      (ucgRotZ γ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) ≠
        Complex.exp (I * ((-(γ (allZero 0)) : ℝ) : ℂ)) •
          (lambdaOp 1 θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  refine ⟨fun _ => Real.pi, fun θ h => ?_⟩
  have h00 := congrFun (congrFun h (allZero 1)) (allZero 1)
  simp only [ucgRotZ_apply, Matrix.smul_apply, smul_eq_mul, lambdaOp_apply_allZero, mul_one,
    allZero, ↓reduceIte, Bool.false_eq_true] at h00
  have hlhs : Complex.exp (I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -I := by
    have heq : I * ((-(Real.pi / 2) : ℝ) : ℂ) = -((Real.pi / 2 : ℂ) * I) := by push_cast; ring
    rw [heq, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  have hrhs : Complex.exp (I * ((-Real.pi : ℝ) : ℂ)) = -1 := by
    have heq : I * ((-Real.pi : ℝ) : ℂ) = -(Real.pi * I) := by push_cast; ring
    rw [heq, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [hlhs, hrhs] at h00
  have hre := congrArg Complex.re h00
  simp at hre

/-- Under the rescaled angle convention `θ ↦ R_z(2 θ)` (half-angle absorbed into the parameters),
Equation (3) (`eqn:U_decomp_2`, `main.tex:137`) holds literally with global phases
`e^{i(α(0) - β(0))}`, `e^{-i γ(0)}`, and `e^{-i δ(0)}`. -/
theorem ucg_eq_three_lambda_halfAngle {n : ℕ} (V : (Fin n → Bool) → unitaryGroup Bool ℂ) :
    ∃ α β γ δ : (Fin n → Bool) → ℝ,
      (ucg V : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) =
        (Complex.exp (I * ((α (allZero n) - β (allZero n) : ℝ) : ℂ)) •
            (lambdaOp (n + 1) (phaseRotZLambdaParams α (fun p => 2 * β p)) :
              Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ)) *
          (place (lastWire n) (phaseSGate * Gate.hadamard) :
            Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) *
          (Complex.exp (I * ((-γ (allZero n) : ℝ) : ℂ)) •
            (lambdaOp (n + 1) (rotZLambdaParams (fun p => 2 * γ p)) :
              Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ)) *
          (place (lastWire n) (Gate.hadamard * phaseSDagGate) :
            Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) *
          (Complex.exp (I * ((-δ (allZero n) : ℝ) : ℂ)) •
            (lambdaOp (n + 1) (rotZLambdaParams (fun p => 2 * δ p)) :
              Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ)) := by
  obtain ⟨α, β, γ, δ, h⟩ := ucg_eq_three_lambda V
  refine ⟨α, fun p => β p / 2, fun p => γ p / 2, fun p => δ p / 2, ?_⟩
  have hβ : (fun p => 2 * (β p / 2)) = β := funext fun p => by ring
  have hγ : (fun p => 2 * (γ p / 2)) = γ := funext fun p => by ring
  have hδ : (fun p => 2 * (δ p / 2)) = δ := funext fun p => by ring
  rw [hβ, hγ, hδ]
  exact h

/-- **OSUN reduced `R_y`-UCG decomposition** (Figure 5, `fig:ucg_reduced`, `main.tex:221-246`):
an `R_y`-based uniformly controlled gate requires only a single `F_{n+1}[R_z(γ)]` diagonal block
conjugated by `I_n ⊗ (H S†)` and `I_n ⊗ (S H)`. -/
theorem ucgRotY_eq_hadamard_rotZ {n : ℕ} (γ : (Fin n → Bool) → ℝ) :
    ucgRotY γ =
      place (lastWire n) (phaseSGate * Gate.hadamard) *
        ucgRotZ γ *
        place (lastWire n) (Gate.hadamard * phaseSDagGate) := by
  have hpoint (p : Fin n → Bool) :
      rotYUnitary (γ p) =
        (phaseSUnitary * hadamardUnitary) *
          rotZUnitary (γ p) *
          (hadamardUnitary * phaseSDagUnitary) := by
    apply Subtype.ext
    simp only [Submonoid.coe_mul, coe_rotYUnitary, coe_rotZUnitary, coe_phaseSUnitary,
      coe_phaseSDagUnitary, coe_hadamardUnitary]
    exact rotY_eq_phaseS_mul_hadamard_mul_rotZ (γ p)
  have hfun :
      (fun p => rotYUnitary (γ p)) =
        fun p =>
          (phaseSUnitary * hadamardUnitary) *
            rotZUnitary (γ p) *
            (hadamardUnitary * phaseSDagUnitary) := funext hpoint
  rw [ucgRotY, hfun]
  simp only [ucg_mul, ucg_const, ucgRotZ, map_mul, liftGate1_phaseSUnitary,
    liftGate1_phaseSDagUnitary, liftGate1_hadamardUnitary]

/-- **OSUN single-`Λ` UCG reduction** (Figure 6, `fig:ucg_with_lambda2`, `main.tex:229-266`):
every `R_y`-based `(n + 1)`-qubit uniformly controlled gate is realized using a **single**
`Λ_{n+1}` operator (instead of the three in SUN) up to global phase `e^{-i γ(0)/2}`:
`ucgRotY γ = e^{-i γ(0)/2} · [I_n ⊗ (S H)] · Λ_{n+1}(γ*) · [I_n ⊗ (H S†)]`. -/
theorem ucgRotY_eq_single_lambda {n : ℕ} (γ : (Fin n → Bool) → ℝ) :
    (ucgRotY γ : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) =
      Complex.exp (I * ((-(γ (allZero n) / 2) : ℝ) : ℂ)) •
        ((place (lastWire n) (phaseSGate * Gate.hadamard) *
            lambdaOp (n + 1) (rotZLambdaParams γ) *
            place (lastWire n) (Gate.hadamard * phaseSDagGate) : Gate (n + 1)) :
          Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) := by
  have h := congrArg (fun (U : Gate (n + 1)) =>
    (U : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ)) (ucgRotY_eq_hadamard_rotZ γ)
  simp only [Submonoid.coe_mul] at h ⊢
  rw [h, ucgRotZ_eq_scalar_mul_lambdaOp γ, Matrix.mul_smul, Matrix.smul_mul]

end Papers.arxiv_2602_06535
