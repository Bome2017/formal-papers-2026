module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ata Keskin, "Comparative Evaluation of SDP,
   SOCP, and QC Convex Relaxations for Large-Scale Market-Based AC Optimal Power Flow",
   arXiv:2602.14136, https://arxiv.org/abs/2602.14136v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14136.ShorSDP

/-!
# Real-Valued Shor Semidefinite Relaxation and Exact Complex–Real Equivalence

This module formalizes under standard Lean axioms the `2n`-dimensional real-valued symmetric Shor
SDP reformulation of AC optimal power flow (ACOPF), spectral voltage reconstruction with exact
rank-one ACOPF recovery, and the exact bidirectional equivalence between complex Hermitian and real
symmetric Shor SDP relaxations, following Ata Keskin, *Comparative Evaluation of SDP, SOCP, and QC
Convex Relaxations for Large-Scale Market-Based AC Optimal Power Flow* (`arXiv:2602.14136v1`).

## Main declarations

- `Papers.arxiv_2602_14136.realBusEvenIdx`, `Papers.arxiv_2602_14136.realBusOddIdx`,
  `Papers.arxiv_2602_14136.finTwoMulEquiv`, `Papers.arxiv_2602_14136.realStackedVoltage`,
  `Papers.arxiv_2602_14136.realRankOneLift`, `Papers.arxiv_2602_14136.realWDelta`,
  `Papers.arxiv_2602_14136.realWRe`, `Papers.arxiv_2602_14136.realWIm`,
  `Papers.arxiv_2602_14136.IsRealShorFeasible`,
  `Papers.arxiv_2602_14136.realShorReconstructVoltage`,
  `Papers.arxiv_2602_14136.realShorReconstructVoltage_realRankOneLift`,
  `Papers.arxiv_2602_14136.isConservativeACOPFFeasible_of_rankOne_realShor`: `2n`-dimensional real
  Shor SDP relaxation, convexity, ACOPF relaxation validity, real spectral voltage reconstruction,
  and exact rank-one ACOPF recovery.
- `Papers.arxiv_2602_14136.realToComplexShorMatrix`,
  `Papers.arxiv_2602_14136.complexToRealShorMatrix`,
  `Papers.arxiv_2602_14136.IsRealShorFeasible.to_isComplexShorFeasible`,
  `Papers.arxiv_2602_14136.IsComplexShorFeasible.exists_isRealShorFeasible`,
  `Papers.arxiv_2602_14136.exists_isComplexShorFeasible_iff_exists_isRealShorFeasible`: exact
  bidirectional equivalence between complex Hermitian and real symmetric Shor SDP relaxations.

## Source correspondence

- Section 4.3 (`Shor's SDP Relaxation (Real-Valued Version)`, lines 293–395):
  - Rectangular `2n` stacking and real rank-one lift (`\label{W_rank1_real_def}`, lines
    297–360): `realBusEvenIdx`,
    `realBusOddIdx`, `realStackedVoltage`, `realRankOneLift`, `realWDelta`, `realWRe`, `realWIm`,
    `realShorActiveFlow_realRankOneLift`, `realShorReactiveFlow_realRankOneLift`.
  - Real Shor SDP constraints and equivalence (`\label{shor_real_p_vwt}`–`\label{shor_real_ref1}`,
    lines 333, 362–382): `IsRealShorFeasible`, `convex_isRealShorFeasible`,
    `IsConservativeACOPFFeasible.isRealShorFeasible`, `realToComplexShorMatrix`,
    `complexToRealShorMatrix`, `exists_isComplexShorFeasible_iff_exists_isRealShorFeasible`.
  - Real spectral voltage reconstruction and rank-one recovery (lines 383–395):
    `realSymmetrize`, `realShorDominantIndex`, `realShorUnrotatedVoltage`,
    `realShorReconstructVoltage`, `realShorReconstructVoltage_realRankOneLift_of_ne_zero`,
    `realShorReconstructVoltage_realRankOneLift`,
    `isConservativeACOPFFeasible_of_rankOne_realShor`.
-/

@[expose] public section

open Matrix SimpleGraph Unitary
open scoped ComplexOrder

namespace Papers.arxiv_2602_14136

/-! ### 3. Real-Valued Shor SDP Relaxation and Exact Complex–Real Equivalence -/

section RealShor

/-- Even stacked real index `2 i` corresponding to the real voltage component `V^d_v` of bus
`e i`. -/
def realBusEvenIdx {n : ℕ} (i : Fin n) : Fin (2 * n) :=
  ⟨2 * i.val, by omega⟩

/-- Definitional expansion of `realBusEvenIdx`. -/
lemma realBusEvenIdx_def {n : ℕ} (i : Fin n) :
    realBusEvenIdx i = ⟨2 * i.val, by omega⟩ := rfl

/-- Numeric value of `realBusEvenIdx`. -/
@[simp, grind =]
lemma realBusEvenIdx_val {n : ℕ} (i : Fin n) : (realBusEvenIdx i).val = 2 * i.val := rfl

/-- Odd stacked real index `2 i + 1` corresponding to the imaginary voltage component `V^q_v` of
bus `e i`. -/
def realBusOddIdx {n : ℕ} (i : Fin n) : Fin (2 * n) :=
  ⟨2 * i.val + 1, by omega⟩

/-- Definitional expansion of `realBusOddIdx`. -/
lemma realBusOddIdx_def {n : ℕ} (i : Fin n) :
    realBusOddIdx i = ⟨2 * i.val + 1, by omega⟩ := rfl

/-- Numeric value of `realBusOddIdx`. -/
@[simp, grind =]
lemma realBusOddIdx_val {n : ℕ} (i : Fin n) : (realBusOddIdx i).val = 2 * i.val + 1 := rfl

/-- Equivalence `Fin n ⊕ Fin n ≃ Fin (2 * n)` pairing `Sum.inl i` with `realBusEvenIdx i` (`2i`)
and `Sum.inr i` with `realBusOddIdx i` (`2i + 1`). -/
def finTwoMulEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun
    | .inl i => realBusEvenIdx i
    | .inr i => realBusOddIdx i
  invFun k :=
    if k.val % 2 = 0 then .inl ⟨k.val / 2, by omega⟩ else .inr ⟨k.val / 2, by omega⟩
  left_inv x := by
    rcases x with i | i
    · simp only [realBusEvenIdx_val, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ two_pos,
        Fin.eta]
    · have hmod : (2 * i.val + 1) % 2 = 1 := by omega
      simp only [realBusOddIdx_val, hmod, one_ne_zero, ↓reduceIte]
      congr 1; ext; dsimp; omega
  right_inv k := by
    by_cases hk : k.val % 2 = 0
    · simp only [hk, ↓reduceIte]; ext; dsimp; omega
    · simp only [hk, ↓reduceIte]; ext; dsimp; omega

@[simp]
lemma finTwoMulEquiv_inl {n : ℕ} (i : Fin n) :
    finTwoMulEquiv n (.inl i) = realBusEvenIdx i := rfl

@[simp]
lemma finTwoMulEquiv_inr {n : ℕ} (i : Fin n) :
    finTwoMulEquiv n (.inr i) = realBusOddIdx i := rfl

/-- Stacked `2n`-dimensional real voltage vector `Ṽ = (V^d_{v_0}, V^q_{v_0}, …, V^d_{v_{n-1}},
V^q_{v_{n-1}})ᵀ` constructed along bus enumeration `e : Fin n ≃ V`. -/
def realStackedVoltage {V : Type*} {n : ℕ} (e : Fin n ≃ V) (Vphasor : V → ℂ) :
    Fin (2 * n) → ℝ :=
  fun k ↦ if k.val % 2 = 0 then (Vphasor (e ⟨k.val / 2, by omega⟩)).re
    else (Vphasor (e ⟨k.val / 2, by omega⟩)).im

/-- Definitional expansion of `realStackedVoltage`. -/
lemma realStackedVoltage_def {V : Type*} {n : ℕ} (e : Fin n ≃ V) (Vphasor : V → ℂ) :
    realStackedVoltage e Vphasor = fun k ↦
      if k.val % 2 = 0 then (Vphasor (e ⟨k.val / 2, by omega⟩)).re
      else (Vphasor (e ⟨k.val / 2, by omega⟩)).im := rfl

private lemma fin_half_two_mul {n : ℕ} (i : Fin n) :
    (⟨(2 * i.val) / 2, by have := i.isLt; omega⟩ : Fin n) = i := by
  ext; exact Nat.mul_div_right i.val two_pos

private lemma fin_half_two_mul_add_one {n : ℕ} (i : Fin n) :
    (⟨(2 * i.val + 1) / 2, by have := i.isLt; omega⟩ : Fin n) = i := by
  ext; dsimp; omega

/-- Even coordinate of `realStackedVoltage e Vphasor` equals `(Vphasor (e i)).re`. -/
@[simp, grind =]
lemma realStackedVoltage_even {V : Type*} {n : ℕ} (e : Fin n ≃ V) (Vphasor : V → ℂ) (i : Fin n) :
    realStackedVoltage e Vphasor (realBusEvenIdx i) = (Vphasor (e i)).re := by
  simp only [realStackedVoltage, realBusEvenIdx_val, Nat.mul_mod_right, ↓reduceIte,
    fin_half_two_mul]

/-- Odd coordinate of `realStackedVoltage e Vphasor` equals `(Vphasor (e i)).im`. -/
@[simp, grind =]
lemma realStackedVoltage_odd {V : Type*} {n : ℕ} (e : Fin n ≃ V) (Vphasor : V → ℂ) (i : Fin n) :
    realStackedVoltage e Vphasor (realBusOddIdx i) = (Vphasor (e i)).im := by
  have hmod : (2 * i.val + 1) % 2 ≠ 0 := by omega
  simp only [realStackedVoltage, realBusOddIdx_val, ite_eq_right hmod, fin_half_two_mul_add_one]

/-- Real rank-one lifted matrix `W = Ṽ Ṽᵀ ∈ ℝ^{2n × 2n}`. -/
def realRankOneLift {V : Type*} {n : ℕ} (e : Fin n ≃ V) (Vphasor : V → ℂ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.vecMulVec (realStackedVoltage e Vphasor) (realStackedVoltage e Vphasor)

/-- Definitional expansion of `realRankOneLift`. -/
lemma realRankOneLift_def {V : Type*} {n : ℕ} (e : Fin n ≃ V) (Vphasor : V → ℂ) :
    realRankOneLift e Vphasor =
      Matrix.vecMulVec (realStackedVoltage e Vphasor) (realStackedVoltage e Vphasor) := rfl

/-- Entrywise evaluation of `realRankOneLift`. -/
@[simp, grind =]
lemma realRankOneLift_apply {V : Type*} {n : ℕ} (e : Fin n ≃ V) (Vphasor : V → ℂ)
    (a b : Fin (2 * n)) :
    realRankOneLift e Vphasor a b =
      realStackedVoltage e Vphasor a * realStackedVoltage e Vphasor b := rfl

/-- Every real rank-one lift `realRankOneLift e Vphasor` is symmetric. -/
theorem isSymm_realRankOneLift {V : Type*} {n : ℕ} (e : Fin n ≃ V) (Vphasor : V → ℂ) :
    (realRankOneLift e Vphasor).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ mul_comm _ _

/-- Every real rank-one lift `realRankOneLift e Vphasor` is positive semidefinite. -/
theorem posSemidef_realRankOneLift {V : Type*} {n : ℕ} (e : Fin n ≃ V) (Vphasor : V → ℂ) :
    (realRankOneLift e Vphasor).PosSemidef := by
  simpa only [realRankOneLift, star_trivial] using
    posSemidef_vecMulVec_self_star (realStackedVoltage e Vphasor)

/-- Diagonal block trace `W^Δ_v = W_{2v, 2v} + W_{2v+1, 2v+1}` representing `‖V_v‖^2`. -/
def realWDelta {V : Type*} {n : ℕ} (e : Fin n ≃ V)
    (W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (v : V) : ℝ :=
  W (realBusEvenIdx (e.symm v)) (realBusEvenIdx (e.symm v)) +
    W (realBusOddIdx (e.symm v)) (realBusOddIdx (e.symm v))

/-- Definitional expansion of `realWDelta`. -/
lemma realWDelta_def {V : Type*} {n : ℕ} (e : Fin n ≃ V)
    (W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (v : V) :
    realWDelta e W v = W (realBusEvenIdx (e.symm v)) (realBusEvenIdx (e.symm v)) +
      W (realBusOddIdx (e.symm v)) (realBusOddIdx (e.symm v)) := rfl

/-- Real difference shorthand `W^{Re}_{vw} = W^Δ_v - (W_{2v, 2w} + W_{2v+1, 2w+1})` representing
`‖V_v‖^2 - Re(V_v conj(V_w))`. -/
def realWRe {V : Type*} {n : ℕ} (e : Fin n ≃ V)
    (W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (v w : V) : ℝ :=
  realWDelta e W v - (W (realBusEvenIdx (e.symm v)) (realBusEvenIdx (e.symm w)) +
    W (realBusOddIdx (e.symm v)) (realBusOddIdx (e.symm w)))

/-- Definitional expansion of `realWRe`. -/
lemma realWRe_def {V : Type*} {n : ℕ} (e : Fin n ≃ V)
    (W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (v w : V) :
    realWRe e W v w = realWDelta e W v -
      (W (realBusEvenIdx (e.symm v)) (realBusEvenIdx (e.symm w)) +
        W (realBusOddIdx (e.symm v)) (realBusOddIdx (e.symm w))) := rfl

/-- Real skew-difference shorthand `W^{Im}_{vw} = W_{2v, 2w+1} - W_{2v+1, 2w}` representing
`-Im(V_v conj(V_w))`. -/
def realWIm {V : Type*} {n : ℕ} (e : Fin n ≃ V)
    (W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (v w : V) : ℝ :=
  W (realBusEvenIdx (e.symm v)) (realBusOddIdx (e.symm w)) -
    W (realBusOddIdx (e.symm v)) (realBusEvenIdx (e.symm w))

/-- Definitional expansion of `realWIm`. -/
lemma realWIm_def {V : Type*} {n : ℕ} (e : Fin n ≃ V)
    (W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (v w : V) :
    realWIm e W v w = W (realBusEvenIdx (e.symm v)) (realBusOddIdx (e.symm w)) -
      W (realBusOddIdx (e.symm v)) (realBusEvenIdx (e.symm w)) := rfl

@[simp]
lemma realWDelta_add {V : Type*} {n : ℕ} (e : Fin n ≃ V)
    (W₁ W₂ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (v : V) :
    realWDelta e (W₁ + W₂) v = realWDelta e W₁ v + realWDelta e W₂ v := by
  change (W₁ _ _ + W₂ _ _) + (W₁ _ _ + W₂ _ _) = _
  simp only [realWDelta]; ring

@[simp]
lemma realWDelta_smul {V : Type*} {n : ℕ} (e : Fin n ≃ V) (c : ℝ)
    (W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (v : V) :
    realWDelta e (c • W) v = c * realWDelta e W v := by
  change c * W _ _ + c * W _ _ = _
  simp only [realWDelta]; ring

@[simp]
lemma realWRe_add {V : Type*} {n : ℕ} (e : Fin n ≃ V)
    (W₁ W₂ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (v w : V) :
    realWRe e (W₁ + W₂) v w = realWRe e W₁ v w + realWRe e W₂ v w := by
  simp only [realWRe, realWDelta_add]
  change realWDelta e W₁ v + realWDelta e W₂ v - ((W₁ _ _ + W₂ _ _) + (W₁ _ _ + W₂ _ _)) = _
  ring

@[simp]
lemma realWRe_smul {V : Type*} {n : ℕ} (e : Fin n ≃ V) (c : ℝ)
    (W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (v w : V) :
    realWRe e (c • W) v w = c * realWRe e W v w := by
  simp only [realWRe, realWDelta_smul]
  change c * realWDelta e W v - (c * W _ _ + c * W _ _) = _
  ring

@[simp]
lemma realWIm_add {V : Type*} {n : ℕ} (e : Fin n ≃ V)
    (W₁ W₂ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (v w : V) :
    realWIm e (W₁ + W₂) v w = realWIm e W₁ v w + realWIm e W₂ v w := by
  change (W₁ _ _ + W₂ _ _) - (W₁ _ _ + W₂ _ _) = _
  simp only [realWIm]; ring

@[simp]
lemma realWIm_smul {V : Type*} {n : ℕ} (e : Fin n ≃ V) (c : ℝ)
    (W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (v w : V) :
    realWIm e (c • W) v w = c * realWIm e W v w := by
  change c * W _ _ - c * W _ _ = _
  simp only [realWIm]; ring

/-- On `realRankOneLift e Vphasor`, `realWDelta` evaluates to `‖Vphasor v‖ ^ 2`. -/
@[simp, grind =]
theorem realWDelta_realRankOneLift {V : Type*} {n : ℕ} (e : Fin n ≃ V) (Vphasor : V → ℂ)
    (v : V) :
    realWDelta e (realRankOneLift e Vphasor) v = ‖Vphasor v‖ ^ 2 := by
  rw [realWDelta_def, realRankOneLift_apply, realRankOneLift_apply, realStackedVoltage_even,
    realStackedVoltage_odd, e.apply_symm_apply, Complex.sq_norm, Complex.normSq_apply]

/-- On `realRankOneLift e Vphasor`, `realWRe` evaluates to `‖Vphasor v‖ ^ 2 -
(Vphasor v * star (Vphasor w)).re`. -/
theorem realWRe_realRankOneLift {V : Type*} {n : ℕ} (e : Fin n ≃ V) (Vphasor : V → ℂ)
    (v w : V) :
    realWRe e (realRankOneLift e Vphasor) v w =
      ‖Vphasor v‖ ^ 2 - (Vphasor v * star (Vphasor w)).re := by
  rw [realWRe_def, realWDelta_realRankOneLift, realRankOneLift_apply, realRankOneLift_apply,
    realStackedVoltage_even, realStackedVoltage_even, realStackedVoltage_odd,
    realStackedVoltage_odd, e.apply_symm_apply, e.apply_symm_apply, mul_conj_re]

/-- On `realRankOneLift e Vphasor`, `realWIm` evaluates to `-(Vphasor v * star (Vphasor w)).im`. -/
theorem realWIm_realRankOneLift {V : Type*} {n : ℕ} (e : Fin n ≃ V) (Vphasor : V → ℂ)
    (v w : V) :
    realWIm e (realRankOneLift e Vphasor) v w = -(Vphasor v * star (Vphasor w)).im := by
  rw [realWIm_def, realRankOneLift_apply, realRankOneLift_apply, realStackedVoltage_even,
    realStackedVoltage_odd, realStackedVoltage_odd, realStackedVoltage_even,
    e.apply_symm_apply, e.apply_symm_apply, mul_conj_im]
  ring

/-- Exact real active power flow identity on `realRankOneLift e Vphasor`:
`G * realWRe + B * realWIm = (acComplexPowerFlow ⟨G, B⟩ (Vphasor v) (Vphasor w)).re`. -/
theorem realShorActiveFlow_realRankOneLift {V : Type*} {n : ℕ} (e : Fin n ≃ V) (G B : ℝ)
    (Vphasor : V → ℂ) (v w : V) :
    G * realWRe e (realRankOneLift e Vphasor) v w +
        B * realWIm e (realRankOneLift e Vphasor) v w =
      (acComplexPowerFlow ⟨G, B⟩ (Vphasor v) (Vphasor w)).re := by
  rw [realWRe_realRankOneLift, realWIm_realRankOneLift, acComplexPowerFlow_rect_re]
  ring

/-- Exact real reactive power flow identity on `realRankOneLift e Vphasor`:
`-B * realWRe + G * realWIm = (acComplexPowerFlow ⟨G, B⟩ (Vphasor v) (Vphasor w)).im`. -/
theorem realShorReactiveFlow_realRankOneLift {V : Type*} {n : ℕ} (e : Fin n ≃ V) (G B : ℝ)
    (Vphasor : V → ℂ) (v w : V) :
    -B * realWRe e (realRankOneLift e Vphasor) v w +
        G * realWIm e (realRankOneLift e Vphasor) v w =
      (acComplexPowerFlow ⟨G, B⟩ (Vphasor v) (Vphasor w)).im := by
  rw [realWRe_realRankOneLift, realWIm_realRankOneLift, acComplexPowerFlow_rect_im]
  ring

/-- Real-valued symmetric `2n × 2n` Shor SDP network feasibility over `(W, pFlow, qFlow)` indexed
along bus enumeration `e : Fin n ≃ V`, encoding positive semidefiniteness, symmetry, rectangular
linear power flows, conservative SOCP thermal limits, squared voltage bounds, unit real reference
bus diagonal `W_{2r^*, 2r^*, t} = 1`, zero imaginary reference bus diagonal
`W_{2r^*+1, 2r^*+1, t} = 0`, and zero off-diagonal imaginary reference bus cross-terms. -/
def IsRealShorFeasible {V T : Type*} {n : ℕ} (e : Fin n ≃ V) (net : PowerNetwork V)
    (W : T → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (pFlow qFlow : V → V → T → ℝ) : Prop :=
  (∀ t : T, (W t).PosSemidef) ∧
  (∀ t : T, (W t).IsSymm) ∧
  (∀ (v w : V) (t : T), net.graph.Adj v w →
    pFlow v w t = net.gLine v w * realWRe e (W t) v w + net.bLine v w * realWIm e (W t) v w) ∧
  (∀ (v w : V) (t : T), net.graph.Adj v w →
    qFlow v w t = -net.bLine v w * realWRe e (W t) v w + net.gLine v w * realWIm e (W t) v w) ∧
  IsSOCPThermalBounded net pFlow qFlow ∧
  (∀ (v : V) (t : T), (net.vMin v) ^ 2 ≤ realWDelta e (W t) v ∧
    realWDelta e (W t) v ≤ (net.vMax v) ^ 2) ∧
  (∀ t : T, W t (realBusEvenIdx (e.symm net.refBus)) (realBusEvenIdx (e.symm net.refBus)) = 1) ∧
  (∀ t : T, W t (realBusOddIdx (e.symm net.refBus)) (realBusOddIdx (e.symm net.refBus)) = 0) ∧
  (∀ (v : V) (t : T),
    W t (realBusOddIdx (e.symm net.refBus)) (realBusEvenIdx (e.symm v)) = 0 ∧
    W t (realBusOddIdx (e.symm net.refBus)) (realBusOddIdx (e.symm v)) = 0 ∧
    W t (realBusEvenIdx (e.symm v)) (realBusOddIdx (e.symm net.refBus)) = 0 ∧
    W t (realBusOddIdx (e.symm v)) (realBusOddIdx (e.symm net.refBus)) = 0)

/-- Definitional expansion of `IsRealShorFeasible`. -/
lemma isRealShorFeasible_def {V T : Type*} {n : ℕ} (e : Fin n ≃ V) (net : PowerNetwork V)
    (W : T → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (pFlow qFlow : V → V → T → ℝ) :
    IsRealShorFeasible e net W pFlow qFlow ↔
      (∀ t : T, (W t).PosSemidef) ∧
      (∀ t : T, (W t).IsSymm) ∧
      (∀ (v w : V) (t : T), net.graph.Adj v w →
        pFlow v w t = net.gLine v w * realWRe e (W t) v w + net.bLine v w * realWIm e (W t) v w) ∧
      (∀ (v w : V) (t : T), net.graph.Adj v w →
        qFlow v w t =
          -net.bLine v w * realWRe e (W t) v w + net.gLine v w * realWIm e (W t) v w) ∧
      IsSOCPThermalBounded net pFlow qFlow ∧
      (∀ (v : V) (t : T), (net.vMin v) ^ 2 ≤ realWDelta e (W t) v ∧
        realWDelta e (W t) v ≤ (net.vMax v) ^ 2) ∧
      (∀ t : T,
        W t (realBusEvenIdx (e.symm net.refBus)) (realBusEvenIdx (e.symm net.refBus)) = 1) ∧
      (∀ t : T,
        W t (realBusOddIdx (e.symm net.refBus)) (realBusOddIdx (e.symm net.refBus)) = 0) ∧
      (∀ (v : V) (t : T),
        W t (realBusOddIdx (e.symm net.refBus)) (realBusEvenIdx (e.symm v)) = 0 ∧
        W t (realBusOddIdx (e.symm net.refBus)) (realBusOddIdx (e.symm v)) = 0 ∧
        W t (realBusEvenIdx (e.symm v)) (realBusOddIdx (e.symm net.refBus)) = 0 ∧
        W t (realBusOddIdx (e.symm v)) (realBusOddIdx (e.symm net.refBus)) = 0) := Iff.rfl

/-- Convexity of the real-valued `2n × 2n` Shor SDP feasible region over `(W, pFlow, qFlow)`. -/
theorem convex_isRealShorFeasible {V T : Type*} {n : ℕ} (e : Fin n ≃ V) (net : PowerNetwork V) :
    Convex ℝ {x : (T → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) × (V → V → T → ℝ) ×
        (V → V → T → ℝ) |
      IsRealShorFeasible e net x.1 x.2.1 x.2.2} := by
  rintro ⟨W₁, p₁, q₁⟩ ⟨hpsd₁, hsym₁, hp₁, hq₁, hsocp₁, hv₁, hre₁, him₁, href₁⟩
    ⟨W₂, p₂, q₂⟩ ⟨hpsd₂, hsym₂, hp₂, hq₂, hsocp₂, hv₂, hre₂, him₂, href₂⟩ a b ha hb hab
  refine ⟨fun t ↦ (hpsd₁ t).smul ha |>.add ((hpsd₂ t).smul hb),
    fun t ↦ ?_, fun v w t hadj ↦ ?_, fun v w t hadj ↦ ?_,
    isSOCPThermalBounded_convex_combo hsocp₁ hsocp₂ ha hb hab,
    fun v t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun v t ↦ ?_⟩
  · ext i j
    change a * W₁ t j i + b * W₂ t j i = a * W₁ t i j + b * W₂ t i j
    have h1 : W₁ t j i = W₁ t i j := (hsym₁ t).apply i j
    have h2 : W₂ t j i = W₂ t i j := (hsym₂ t).apply i j
    rw [h1, h2]
  · change a * p₁ v w t + b * p₂ v w t =
      net.gLine v w * realWRe e (a • W₁ t + b • W₂ t) v w +
        net.bLine v w * realWIm e (a • W₁ t + b • W₂ t) v w
    rw [realWRe_add, realWRe_smul, realWRe_smul, realWIm_add, realWIm_smul, realWIm_smul]
    have h1 := hp₁ v w t hadj; have h2 := hp₂ v w t hadj
    change p₁ v w t = _ at h1; change p₂ v w t = _ at h2
    rw [h1, h2]; ring
  · change a * q₁ v w t + b * q₂ v w t =
      -net.bLine v w * realWRe e (a • W₁ t + b • W₂ t) v w +
        net.gLine v w * realWIm e (a • W₁ t + b • W₂ t) v w
    rw [realWRe_add, realWRe_smul, realWRe_smul, realWIm_add, realWIm_smul, realWIm_smul]
    have h1 := hq₁ v w t hadj; have h2 := hq₂ v w t hadj
    change q₁ v w t = _ at h1; change q₂ v w t = _ at h2
    rw [h1, h2]; ring
  · change (net.vMin v) ^ 2 ≤ realWDelta e (a • W₁ t + b • W₂ t) v ∧
      realWDelta e (a • W₁ t + b • W₂ t) v ≤ (net.vMax v) ^ 2
    rw [realWDelta_add, realWDelta_smul, realWDelta_smul]
    exact real_interval_convex_combo (hv₁ v t) (hv₂ v t) ha hb hab
  · change a * W₁ t (realBusEvenIdx (e.symm net.refBus)) (realBusEvenIdx (e.symm net.refBus)) +
      b * W₂ t (realBusEvenIdx (e.symm net.refBus)) (realBusEvenIdx (e.symm net.refBus)) = 1
    have h1 := hre₁ t; have h2 := hre₂ t
    change W₁ t _ _ = 1 at h1; change W₂ t _ _ = 1 at h2
    rw [h1, h2]; linear_combination hab
  · change a * W₁ t (realBusOddIdx (e.symm net.refBus)) (realBusOddIdx (e.symm net.refBus)) +
      b * W₂ t (realBusOddIdx (e.symm net.refBus)) (realBusOddIdx (e.symm net.refBus)) = 0
    have h1 := him₁ t; have h2 := him₂ t
    change W₁ t _ _ = 0 at h1; change W₂ t _ _ = 0 at h2
    rw [h1, h2]; ring
  · rcases href₁ v t with ⟨h1a, h1b, h1c, h1d⟩
    rcases href₂ v t with ⟨h2a, h2b, h2c, h2d⟩
    change W₁ t _ _ = 0 at h1a; change W₁ t _ _ = 0 at h1b
    change W₁ t _ _ = 0 at h1c; change W₁ t _ _ = 0 at h1d
    change W₂ t _ _ = 0 at h2a; change W₂ t _ _ = 0 at h2b
    change W₂ t _ _ = 0 at h2c; change W₂ t _ _ = 0 at h2d
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · change a * W₁ t _ _ + b * W₂ t _ _ = 0
        first
        | (rw [h1a, h2a]; ring)
        | (rw [h1b, h2b]; ring)
        | (rw [h1c, h2c]; ring)
        | (rw [h1d, h2d]; ring)

/-- **Relaxation validity of Real Shor SDP**: lifting any conservatively feasible ACOPF solution
`(Vphasor, pFlow, qFlow)` via `realRankOneLift e (Vphasor · t)` satisfies all constraints of
`IsRealShorFeasible`, including all imaginary reference-bus zero rows and columns. -/
theorem IsConservativeACOPFFeasible.isRealShorFeasible {V T : Type*} {n : ℕ} (e : Fin n ≃ V)
    {net : PowerNetwork V} {Vphasor : V → T → ℂ} {pFlow qFlow : V → V → T → ℝ}
    (hvMin : ∀ v : V, 0 ≤ net.vMin v)
    (h : IsConservativeACOPFFeasible net Vphasor pFlow qFlow) :
    IsRealShorFeasible e net (fun t ↦ realRankOneLift e (Vphasor · t)) pFlow qFlow := by
  rcases h with ⟨hPF, hV, hSOCP, hRef⟩
  have hRefRe (t : T) : (Vphasor net.refBus t).re = 1 := by rw [hRef t, Complex.one_re]
  have hRefIm (t : T) : (Vphasor net.refBus t).im = 0 := by rw [hRef t, Complex.one_im]
  refine ⟨fun t ↦ posSemidef_realRankOneLift e _, fun t ↦ isSymm_realRankOneLift e _,
    fun v w t hadj ↦ ?_, fun v w t hadj ↦ ?_, hSOCP, fun v t ↦ ?_,
    fun t ↦ ?_, fun t ↦ ?_, fun v t ↦ ?_⟩
  · have hS := congrArg Complex.re (hPF v w t hadj)
    rw [complexFlow_re, PowerNetwork.seriesAdmittance_apply] at hS
    change pFlow v w t = (acComplexPowerFlow ⟨net.gLine v w, net.bLine v w⟩
      (Vphasor v t) (Vphasor w t)).re at hS
    exact hS.trans (realShorActiveFlow_realRankOneLift e _ _ (Vphasor · t) v w).symm
  · have hS := congrArg Complex.im (hPF v w t hadj)
    rw [complexFlow_im, PowerNetwork.seriesAdmittance_apply] at hS
    change qFlow v w t = (acComplexPowerFlow ⟨net.gLine v w, net.bLine v w⟩
      (Vphasor v t) (Vphasor w t)).im at hS
    exact hS.trans (realShorReactiveFlow_realRankOneLift e _ _ (Vphasor · t) v w).symm
  · rw [realWDelta_realRankOneLift]
    exact ⟨pow_le_pow_left₀ (hvMin v) (hV v t).1 2,
      pow_le_pow_left₀ (norm_nonneg _) (hV v t).2 2⟩
  · simp [hRefRe t]
  · simp [hRefIm t]
  · simp [hRefIm t]

/-- Real symmetric part `(1/2) (W + Wᵀ)` of a real `2n × 2n` matrix `W`. -/
noncomputable def realSymmetrize {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (2⁻¹ : ℝ) • (W + Wᵀ)

/-- Definitional expansion of `realSymmetrize`. -/
lemma realSymmetrize_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    realSymmetrize W = (2⁻¹ : ℝ) • (W + Wᵀ) := rfl

/-- `realSymmetrize W` is Hermitian (symmetric) for every real matrix `W`. -/
theorem isHermitian_realSymmetrize {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) :
    (realSymmetrize W).IsHermitian := by
  ext i j
  change 2⁻¹ * (W j i + W i j) = 2⁻¹ * (W i j + W j i)
  ring

/-- `realSymmetrize` fixes every symmetric real matrix. -/
@[simp]
theorem realSymmetrize_eq_self_of_isSymm {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W.IsSymm) : realSymmetrize W = W := by
  rw [realSymmetrize_def, hW.eq, ← two_smul ℝ W, smul_smul]; norm_num

/-- Dominant eigenvalue index of `realSymmetrize W` over `Fin (2 * n)` when `0 < n` (`[Nonempty
V]` via `e : Fin n ≃ V`). -/
noncomputable def realShorDominantIndex {V : Type*} {n : ℕ} (e : Fin n ≃ V) (refBus : V)
    (W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) : Fin (2 * n) :=
  (Finset.exists_max_image Finset.univ (isHermitian_realSymmetrize W).eigenvalues
    ⟨realBusEvenIdx (e.symm refBus), Finset.mem_univ _⟩).choose

/-- Maximality specification of `realShorDominantIndex`. -/
theorem realShorDominantIndex_spec {V : Type*} {n : ℕ} (e : Fin n ≃ V) (refBus : V)
    (W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (k : Fin (2 * n)) :
    (isHermitian_realSymmetrize W).eigenvalues k ≤
      (isHermitian_realSymmetrize W).eigenvalues (realShorDominantIndex e refBus W) :=
  (Finset.exists_max_image Finset.univ (isHermitian_realSymmetrize W).eigenvalues
    ⟨realBusEvenIdx (e.symm refBus), Finset.mem_univ _⟩).choose_spec.2 k (Finset.mem_univ k)

/-- Unrotated complex voltage vector `V̂'_v = V̂_{2v} + j V̂_{2v+1}` assembled from the dominant
eigenpair `√(max(0, λ₁)) u₁` of `realSymmetrize W`. -/
noncomputable def realShorUnrotatedVoltage {V : Type*} {n : ℕ} (e : Fin n ≃ V) (refBus : V)
    (W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (v : V) : ℂ :=
  let hH := isHermitian_realSymmetrize W
  let kMax := realShorDominantIndex e refBus W
  let scale : ℝ := Real.sqrt (max 0 (hH.eigenvalues kMax))
  ⟨scale * hH.eigenvectorBasis kMax (realBusEvenIdx (e.symm v)),
   scale * hH.eigenvectorBasis kMax (realBusOddIdx (e.symm v))⟩

/-- Real Shor SDP spectral voltage reconstruction `V_t = V̂'_t * unitPhaseAlign(V̂'_{r^* t})`
enforcing zero reference-bus phase angle. -/
noncomputable def realShorReconstructVoltage {V : Type*} {n : ℕ} (e : Fin n ≃ V) (refBus : V)
    (W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (v : V) : ℂ :=
  realShorUnrotatedVoltage e refBus W v *
    unitPhaseAlign (realShorUnrotatedVoltage e refBus W refBus)

/-- Definitional expansion of `realShorReconstructVoltage`. -/
lemma realShorReconstructVoltage_def {V : Type*} {n : ℕ} (e : Fin n ≃ V) (refBus : V)
    (W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    realShorReconstructVoltage e refBus W = fun v ↦
      realShorUnrotatedVoltage e refBus W v *
        unitPhaseAlign (realShorUnrotatedVoltage e refBus W refBus) := rfl

/-- Evaluation of `realShorReconstructVoltage` at `refBus` has zero imaginary part and nonnegative
real part. -/
@[simp, grind =]
theorem realShorReconstructVoltage_refBus_im {V : Type*} {n : ℕ} (e : Fin n ≃ V) (refBus : V)
    (W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    (realShorReconstructVoltage e refBus W refBus).im = 0 := by
  rw [realShorReconstructVoltage_def, mul_unitPhaseAlign_im]

/-- Evaluation of `realShorReconstructVoltage` at `refBus` has nonnegative real part. -/
theorem realShorReconstructVoltage_refBus_re_nonneg {V : Type*} {n : ℕ} (e : Fin n ≃ V)
    (refBus : V) (W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    0 ≤ (realShorReconstructVoltage e refBus W refBus).re := by
  rw [realShorReconstructVoltage_def, mul_unitPhaseAlign_re]
  exact norm_nonneg _

/-- At `refBus`, `realShorReconstructVoltage e refBus W` evaluates to the real nonnegative modulus
`(‖realShorUnrotatedVoltage e refBus W refBus‖ : ℂ)`. -/
theorem realShorReconstructVoltage_refBus {V : Type*} {n : ℕ} (e : Fin n ≃ V) (refBus : V)
    (W : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    realShorReconstructVoltage e refBus W refBus =
      (‖realShorUnrotatedVoltage e refBus W refBus‖ : ℂ) := by
  rw [realShorReconstructVoltage_def]
  exact mul_unitPhaseAlign _

/-- Matrix-vector product of `realRankOneLift e Vphasor` with any vector `y : Fin (2 * n) → ℝ`. -/
theorem realRankOneLift_mulVec {V : Type*} {n : ℕ} (e : Fin n ≃ V) (Vphasor : V → ℂ)
    (y : Fin (2 * n) → ℝ) :
    realRankOneLift e Vphasor *ᵥ y =
      (realStackedVoltage e Vphasor ⬝ᵥ y) • realStackedVoltage e Vphasor := by
  ext a
  simp only [mulVec, dotProduct, realRankOneLift_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Scaling every bus phasor by a real sign `s` with `s ^ 2 = 1` leaves `realRankOneLift`
invariant. -/
theorem realRankOneLift_mul_real_sign {V : Type*} {n : ℕ} (e : Fin n ≃ V) (Vphasor : V → ℂ)
    {s : ℝ} (hs : s ^ 2 = 1) :
    realRankOneLift e (fun v ↦ Vphasor v * (s : ℂ)) = realRankOneLift e Vphasor := by
  have hstack : ∀ k : Fin (2 * n),
      realStackedVoltage e (fun v ↦ Vphasor v * (s : ℂ)) k =
        realStackedVoltage e Vphasor k * s := by
    intro k
    dsimp only [realStackedVoltage]
    split_ifs <;> simp [Complex.mul_re, Complex.mul_im]
  ext a b
  rw [realRankOneLift_apply, realRankOneLift_apply, hstack a, hstack b]
  linear_combination realStackedVoltage e Vphasor a * realStackedVoltage e Vphasor b * hs

private lemma real_sum_sq_eigenvectorBasis {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hH : M.IsHermitian) (k : Fin m) :
    (∑ i : Fin m, (hH.eigenvectorBasis k i) ^ 2) = 1 := by
  let U := hH.eigenvectorUnitary
  have hU : (star (U : Matrix (Fin m) (Fin m) ℝ) * (U : Matrix (Fin m) (Fin m) ℝ)) k k = 1 := by
    rw [Unitary.coe_star_mul_self]; simp
  have hentry :
      (star (U : Matrix (Fin m) (Fin m) ℝ) * (U : Matrix (Fin m) (Fin m) ℝ)) k k =
        ∑ i : Fin m, (hH.eigenvectorBasis k i) ^ 2 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change star (hH.eigenvectorBasis k i) * hH.eigenvectorBasis k i = _
    rw [star_trivial, sq]
  rw [← hentry, hU]

private lemma real_exists_eigenvectorBasis_dotProduct_ne_zero {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hH : M.IsHermitian) {x₀ : Fin m → ℝ} (hx₀ : x₀ ≠ 0) :
    ∃ k : Fin m, (fun i ↦ hH.eigenvectorBasis k i) ⬝ᵥ x₀ ≠ 0 := by
  by_contra! hall
  apply hx₀
  let U : Matrix (Fin m) (Fin m) ℝ := hH.eigenvectorUnitary
  have hUt_x : star U *ᵥ x₀ = 0 := by
    ext k
    have hUki (i : Fin m) : (star U) k i = hH.eigenvectorBasis k i := by
      change star (hH.eigenvectorBasis k i) = _
      simp
    simp only [mulVec, dotProduct, hUki, Pi.zero_apply]
    exact hall k
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  calc x₀ = (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ x₀ := (one_mulVec x₀).symm
    _ = (U * star U) *ᵥ x₀ := by rw [hUU]
    _ = U *ᵥ (star U *ᵥ x₀) := (mulVec_mulVec x₀ U (star U)).symm
    _ = 0 := by rw [hUt_x, mulVec_zero]

/-- **Closed-form rank-one spectral recovery**: for any phasor profile `v₀ : V → ℂ` with nonzero
reference-bus voltage `v₀ refBus ≠ 0`, `realShorReconstructVoltage e refBus (realRankOneLift e v₀)`
equals the reference-phase-aligned profile `fun v ↦ v₀ v * unitPhaseAlign (v₀ refBus)`. -/
theorem realShorReconstructVoltage_realRankOneLift_of_ne_zero {V : Type*} {n : ℕ}
    (e : Fin n ≃ V) (refBus : V) {v₀ : V → ℂ} (hv₀ : v₀ refBus ≠ 0) :
    realShorReconstructVoltage e refBus (realRankOneLift e v₀) =
      fun v ↦ v₀ v * unitPhaseAlign (v₀ refBus) := by
  let x₀ : Fin (2 * n) → ℝ := realStackedVoltage e v₀
  set W := realRankOneLift e v₀
  have hSym : realSymmetrize W = W :=
    realSymmetrize_eq_self_of_isSymm (isSymm_realRankOneLift e v₀)
  let hH := isHermitian_realSymmetrize W
  have hPSD : (realSymmetrize W).PosSemidef := hSym.symm ▸ posSemidef_realRankOneLift e v₀
  let c : ℝ := x₀ ⬝ᵥ x₀
  have hc_eq : c = ∑ k : Fin (2 * n), (x₀ k) ^ 2 := by
    simp only [c, dotProduct, sq]
  have hc_sum_bus : c = ∑ i : Fin n, ‖v₀ (e i)‖ ^ 2 := by
    rw [hc_eq, ← Fintype.sum_equiv (finTwoMulEquiv n)
      (fun s ↦ (x₀ (finTwoMulEquiv n s)) ^ 2) (fun k ↦ (x₀ k) ^ 2) (fun _ ↦ rfl),
      Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [finTwoMulEquiv_inl, finTwoMulEquiv_inr, x₀, realStackedVoltage_even,
      realStackedVoltage_odd, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hc_pos : 0 < c := by
    have hnorm_pos : 0 < ‖v₀ refBus‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀)
    have hle : ‖v₀ refBus‖ ^ 2 ≤ c := by
      rw [hc_sum_bus]
      simpa only [e.apply_symm_apply] using
        Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖v₀ (e i)‖) (Finset.mem_univ (e.symm refBus))
    linarith
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have hc0 : c = 0 := by simp [c, h0]
    linarith
  have hMx₀ : realSymmetrize W *ᵥ x₀ = c • x₀ := by
    rw [hSym, realRankOneLift_mulVec]
  obtain ⟨k₀, hk₀⟩ := real_exists_eigenvectorBasis_dotProduct_ne_zero hH hx₀_ne
  have hlam_k₀ : hH.eigenvalues k₀ = c := by
    let u₀ : Fin (2 * n) → ℝ := fun i ↦ hH.eigenvectorBasis k₀ i
    have h1 : u₀ ⬝ᵥ (realSymmetrize W *ᵥ x₀) = c * (u₀ ⬝ᵥ x₀) := by
      rw [hMx₀, dotProduct_smul, smul_eq_mul]
    have h2 : u₀ ⬝ᵥ (realSymmetrize W *ᵥ x₀) = hH.eigenvalues k₀ * (u₀ ⬝ᵥ x₀) := by
      have hmv0 : realSymmetrize W *ᵥ u₀ = hH.eigenvalues k₀ • u₀ :=
        hH.mulVec_eigenvectorBasis k₀
      calc u₀ ⬝ᵥ (realSymmetrize W *ᵥ x₀)
          = star u₀ ⬝ᵥ (realSymmetrize W *ᵥ x₀) := by rw [star_trivial]
        _ = star (realSymmetrize W *ᵥ u₀) ⬝ᵥ x₀ := by
              rw [star_mulVec, hH.eq, dotProduct_mulVec]
        _ = (realSymmetrize W *ᵥ u₀) ⬝ᵥ x₀ := by rw [star_trivial]
        _ = (hH.eigenvalues k₀ • u₀) ⬝ᵥ x₀ := by rw [hmv0]
        _ = hH.eigenvalues k₀ * (u₀ ⬝ᵥ x₀) := by rw [smul_dotProduct, smul_eq_mul]
    have hsub : (hH.eigenvalues k₀ - c) * (u₀ ⬝ᵥ x₀) = 0 := by
      linear_combination h2.symm.trans h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hk₀)
  let kMax := realShorDominantIndex e refBus W
  have hsum_eig : (∑ k : Fin (2 * n), hH.eigenvalues k) = c := by
    have htr := hH.trace_eq_sum_eigenvalues
    have htrW : (realSymmetrize W).trace = c := by
      rw [hSym]
      simp only [Matrix.trace, Matrix.diag_apply, W, realRankOneLift_apply, c, dotProduct]
      rfl
    rw [htrW] at htr
    simpa using htr.symm
  have hlam_nonneg : ∀ k : Fin (2 * n), 0 ≤ hH.eigenvalues k := hPSD.eigenvalues_nonneg
  have hlam_max : hH.eigenvalues kMax = c := by
    apply le_antisymm
    · rw [← hsum_eig]
      exact Finset.single_le_sum (fun k _ ↦ hlam_nonneg k) (Finset.mem_univ kMax)
    · rw [← hlam_k₀]
      exact realShorDominantIndex_spec e refBus W k₀
  let uMax : Fin (2 * n) → ℝ := fun i ↦ hH.eigenvectorBasis kMax i
  let α : ℝ := (x₀ ⬝ᵥ uMax) / c
  have huMax_eq : ∀ k : Fin (2 * n), uMax k = α * x₀ k := by
    have heig : W *ᵥ uMax = c • uMax := by
      have hmv : realSymmetrize W *ᵥ uMax = hH.eigenvalues kMax • uMax :=
        hH.mulVec_eigenvectorBasis kMax
      rw [hlam_max] at hmv
      rwa [hSym] at hmv
    rw [realRankOneLift_mulVec] at heig
    intro k
    have hk := congrFun heig k
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    dsimp only [α, x₀] at hk ⊢
    rw [div_mul_eq_mul_div, eq_div_iff hc_pos.ne']
    linear_combination hk.symm
  have hα_sq : α ^ 2 * c = 1 := by
    have hu1 := real_sum_sq_eigenvectorBasis hH kMax
    have hsum_α : (∑ k : Fin (2 * n), (uMax k) ^ 2) = α ^ 2 * c := by
      rw [hc_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [huMax_eq k, mul_pow]
    linarith
  let s : ℝ := Real.sqrt c * α
  have hs_sq : s ^ 2 = 1 := by
    dsimp only [s]
    rw [mul_pow, Real.sq_sqrt hc_pos.le, mul_comm, hα_sq]
  have hs_abs : |s| = 1 := by
    refine (sq_eq_sq₀ (abs_nonneg s) zero_le_one).mp ?_
    rw [sq_abs, hs_sq, one_pow]
  have hs_ne : (s : ℂ) ≠ 0 := by
    intro hs0
    have : s = 0 := Complex.ofReal_eq_zero.mp hs0
    rw [this] at hs_sq
    norm_num at hs_sq
  have hvhat_eq : ∀ v : V, realShorUnrotatedVoltage e refBus W v = (s : ℂ) * v₀ v := by
    intro v
    dsimp only [realShorUnrotatedVoltage]
    change (⟨Real.sqrt (max 0 (hH.eigenvalues kMax)) * uMax (realBusEvenIdx (e.symm v)),
      Real.sqrt (max 0 (hH.eigenvalues kMax)) * uMax (realBusOddIdx (e.symm v))⟩ : ℂ) =
      (s : ℂ) * v₀ v
    rw [hlam_max, max_eq_right hc_pos.le, huMax_eq (realBusEvenIdx (e.symm v)),
      huMax_eq (realBusOddIdx (e.symm v))]
    apply Complex.ext
    · simp only [x₀, realStackedVoltage_even, e.apply_symm_apply, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, s]
      ring
    · simp only [x₀, realStackedVoltage_odd, e.apply_symm_apply, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, s]
      ring
  have halign_s : unitPhaseAlign ((s : ℂ) * v₀ refBus) = (s : ℂ) * unitPhaseAlign (v₀ refBus) := by
    have hmul_ne : (s : ℂ) * v₀ refBus ≠ 0 := mul_ne_zero hs_ne hv₀
    have hs_norm : ‖(s : ℂ)‖ = 1 := by rw [Complex.norm_real, Real.norm_eq_abs, hs_abs]
    rw [unitPhaseAlign_of_ne_zero hmul_ne, unitPhaseAlign_of_ne_zero hv₀, star_mul',
      RCLike.star_def, Complex.conj_ofReal, norm_mul, hs_norm, one_mul, mul_div_assoc]
  ext v
  rw [realShorReconstructVoltage_def]
  dsimp only
  rw [hvhat_eq v, hvhat_eq refBus, halign_s]
  calc (s : ℂ) * v₀ v * ((s : ℂ) * unitPhaseAlign (v₀ refBus))
      = ((s ^ 2 : ℝ) : ℂ) * (v₀ v * unitPhaseAlign (v₀ refBus)) := by push_cast; ring
    _ = v₀ v * unitPhaseAlign (v₀ refBus) := by rw [hs_sq, Complex.ofReal_one, one_mul]

/-- **Exact pointwise rank-one phasor recovery**: for any phasor profile `v₀ : V → ℂ` satisfying
the reference-bus gauge `v₀ refBus = 1`, reconstructing via `realShorReconstructVoltage e refBus`
on `realRankOneLift e v₀` recovers `v₀` identically at every bus. -/
theorem realShorReconstructVoltage_realRankOneLift {V : Type*} {n : ℕ}
    (e : Fin n ≃ V) (refBus : V) {v₀ : V → ℂ} (hv₀ : v₀ refBus = 1) :
    realShorReconstructVoltage e refBus (realRankOneLift e v₀) = v₀ := by
  have hv₀_ne : v₀ refBus ≠ 0 := by simp [hv₀]
  have halign1 : unitPhaseAlign 1 = 1 := by simpa using mul_unitPhaseAlign (1 : ℂ)
  rw [realShorReconstructVoltage_realRankOneLift_of_ne_zero e refBus hv₀_ne, hv₀, halign1]
  ext v
  exact mul_one (v₀ v)

/-- **Unit-modulus rank-one spectral recovery**: if
`realWDelta e (realRankOneLift e v₀) refBus = 1` (equivalently `‖v₀ refBus‖ = 1`),
`realShorReconstructVoltage` produces a unit reference-bus voltage `V_rec refBus = 1` whose complex
rank-one lift equals `complexRankOneLift v₀`. -/
theorem realShorReconstructVoltage_realRankOneLift_of_realWDelta_eq_one {V : Type*} {n : ℕ}
    (e : Fin n ≃ V) (refBus : V) {v₀ : V → ℂ}
    (href : realWDelta e (realRankOneLift e v₀) refBus = 1) :
    realShorReconstructVoltage e refBus (realRankOneLift e v₀) refBus = 1 ∧
      complexRankOneLift (realShorReconstructVoltage e refBus (realRankOneLift e v₀)) =
        complexRankOneLift v₀ := by
  rw [realWDelta_realRankOneLift] at href
  have hnorm : ‖v₀ refBus‖ = 1 := by nlinarith [norm_nonneg (v₀ refBus), href]
  have hv₀_ne : v₀ refBus ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
  have hrec := realShorReconstructVoltage_realRankOneLift_of_ne_zero e refBus hv₀_ne
  refine ⟨?_, ?_⟩
  · rw [congrFun hrec refBus, mul_unitPhaseAlign, hnorm, Complex.ofReal_one]
  · rw [hrec, complexRankOneLift_mul_unit v₀ (norm_unitPhaseAlign _)]

/-- **Real-gauge rank-one spectral recovery**: if `realWDelta e (realRankOneLift e v₀) refBus = 1`
and `(v₀ refBus).im = 0` (so `v₀ refBus ∈ {-1, 1}`), `realShorReconstructVoltage` produces a
voltage profile `V_rec` with `V_rec refBus = 1` and
`realRankOneLift e V_rec = realRankOneLift e v₀`. -/
theorem realShorReconstructVoltage_realRankOneLift_of_refBus_im_zero {V : Type*} {n : ℕ}
    (e : Fin n ≃ V) (refBus : V) {v₀ : V → ℂ}
    (href : realWDelta e (realRankOneLift e v₀) refBus = 1) (him : (v₀ refBus).im = 0) :
    realShorReconstructVoltage e refBus (realRankOneLift e v₀) refBus = 1 ∧
      realRankOneLift e (realShorReconstructVoltage e refBus (realRankOneLift e v₀)) =
        realRankOneLift e v₀ := by
  have hunit := realShorReconstructVoltage_realRankOneLift_of_realWDelta_eq_one e refBus href
  refine ⟨hunit.1, ?_⟩
  rw [realWDelta_realRankOneLift] at href
  have hnorm : ‖v₀ refBus‖ = 1 := by nlinarith [norm_nonneg (v₀ refBus), href]
  have hv₀_ne : v₀ refBus ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
  have hre_sq : (v₀ refBus).re ^ 2 = 1 := by
    have hsq : ‖v₀ refBus‖ ^ 2 = (v₀ refBus).re ^ 2 + (v₀ refBus).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    linarith [sq_eq_zero_iff.mpr him]
  have halign_re : unitPhaseAlign (v₀ refBus) = ((v₀ refBus).re : ℂ) := by
    rw [unitPhaseAlign_of_ne_zero hv₀_ne, hnorm, Complex.ofReal_one, div_one]
    apply Complex.ext <;> simp [him]
  rw [realShorReconstructVoltage_realRankOneLift_of_ne_zero e refBus hv₀_ne]
  simp only [halign_re]
  exact realRankOneLift_mul_real_sign e v₀ hre_sq

/-- **Exactness of Real Shor SDP under rank-one solutions**: if a feasible point `W` of
`IsRealShorFeasible e net W pFlow qFlow` is rank-one at each period
(`W t = realRankOneLift e v₀`), then `realShorReconstructVoltage` recovers an exact
`IsConservativeACOPFFeasible` voltage trajectory `V_rec` satisfying `V_rec net.refBus t = 1` and
`realRankOneLift e (V_rec · t) = W t` for every `t : T`. -/
theorem isConservativeACOPFFeasible_of_rankOne_realShor {V T : Type*} {n : ℕ} (e : Fin n ≃ V)
    {net : PowerNetwork V} {W : T → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    {pFlow qFlow : V → V → T → ℝ} (hvMin : ∀ v : V, 0 ≤ net.vMin v)
    (hvMax : ∀ v : V, 0 ≤ net.vMax v) (hShor : IsRealShorFeasible e net W pFlow qFlow)
    (hrank1 : ∀ t : T, ∃ v₀ : V → ℂ, W t = realRankOneLift e v₀) :
    let V_rec : V → T → ℂ := fun v t ↦ realShorReconstructVoltage e net.refBus (W t) v
    (∀ t : T, V_rec net.refBus t = 1) ∧
      (∀ t : T, realRankOneLift e (V_rec · t) = W t) ∧
      IsConservativeACOPFFeasible net V_rec pFlow qFlow := by
  intro V_rec
  rcases hShor with ⟨-, -, hp, hq, hSOCP, hvBounds, hrefRe, hrefIm, -⟩
  have hrec_spec (t : T) :
      V_rec net.refBus t = 1 ∧ realRankOneLift e (V_rec · t) = W t := by
    obtain ⟨v₀, hv₀⟩ := hrank1 t
    have hre1 : realRankOneLift e v₀ (realBusEvenIdx (e.symm net.refBus))
        (realBusEvenIdx (e.symm net.refBus)) = 1 := hv₀ ▸ hrefRe t
    have him0_sq : realRankOneLift e v₀ (realBusOddIdx (e.symm net.refBus))
        (realBusOddIdx (e.symm net.refBus)) = 0 := hv₀ ▸ hrefIm t
    have hdelta : realWDelta e (realRankOneLift e v₀) net.refBus = 1 := by
      rw [realWDelta_def, hre1, him0_sq, add_zero]
    have him0 : (v₀ net.refBus).im = 0 := by
      rw [realRankOneLift_apply, realStackedVoltage_odd, e.apply_symm_apply, ← sq] at him0_sq
      exact sq_eq_zero_iff.mp him0_sq
    obtain ⟨h1, h2⟩ :=
      realShorReconstructVoltage_realRankOneLift_of_refBus_im_zero e net.refBus hdelta him0
    refine ⟨?_, ?_⟩
    · change realShorReconstructVoltage e net.refBus (W t) net.refBus = 1
      rw [hv₀]; exact h1
    · change realRankOneLift e (realShorReconstructVoltage e net.refBus (W t)) = W t
      rw [hv₀]; exact h2
  refine ⟨fun t ↦ (hrec_spec t).1, fun t ↦ (hrec_spec t).2,
    ?_, ?_, hSOCP, fun t ↦ (hrec_spec t).1⟩
  · intro v w t hadj
    have hW := (hrec_spec t).2
    apply Complex.ext
    · rw [complexFlow_re, hp v w t hadj, ← hW, PowerNetwork.seriesAdmittance_apply,
        realShorActiveFlow_realRankOneLift]
    · rw [complexFlow_im, hq v w t hadj, ← hW, PowerNetwork.seriesAdmittance_apply,
        realShorReactiveFlow_realRankOneLift]
  · intro v t
    have hdiag : ‖V_rec v t‖ ^ 2 = realWDelta e (W t) v := by
      rw [← (hrec_spec t).2, realWDelta_realRankOneLift]
    rcases hvBounds v t with ⟨hlo, hhi⟩
    rw [← hdiag] at hlo hhi
    exact ⟨(sq_le_sq₀ (hvMin v) (norm_nonneg _)).mp hlo,
      (sq_le_sq₀ (norm_nonneg _) (hvMax v)).mp hhi⟩

/-- Map from a `2n × 2n` real matrix `W_R` to its `V × V` complex matrix counterpart with `(v, w)`
entry `(W_{2v, 2w} + W_{2v+1, 2w+1}) + j (W_{2v+1, 2w} - W_{2v, 2w+1})`, exact inverse to
lifting `V_v conj(V_w)`. -/
def realToComplexShorMatrix {V : Type*} {n : ℕ} (e : Fin n ≃ V)
    (W_R : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) : Matrix V V ℂ :=
  Matrix.of fun v w ↦
    ⟨W_R (realBusEvenIdx (e.symm v)) (realBusEvenIdx (e.symm w)) +
      W_R (realBusOddIdx (e.symm v)) (realBusOddIdx (e.symm w)),
     W_R (realBusOddIdx (e.symm v)) (realBusEvenIdx (e.symm w)) -
      W_R (realBusEvenIdx (e.symm v)) (realBusOddIdx (e.symm w))⟩

/-- Definitional expansion of `realToComplexShorMatrix`. -/
lemma realToComplexShorMatrix_def {V : Type*} {n : ℕ} (e : Fin n ≃ V)
    (W_R : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    realToComplexShorMatrix e W_R = Matrix.of fun v w ↦
      ⟨W_R (realBusEvenIdx (e.symm v)) (realBusEvenIdx (e.symm w)) +
        W_R (realBusOddIdx (e.symm v)) (realBusOddIdx (e.symm w)),
       W_R (realBusOddIdx (e.symm v)) (realBusEvenIdx (e.symm w)) -
        W_R (realBusEvenIdx (e.symm v)) (realBusOddIdx (e.symm w))⟩ := rfl

/-- Entrywise evaluation of `realToComplexShorMatrix`. -/
@[simp, grind =]
lemma realToComplexShorMatrix_apply {V : Type*} {n : ℕ} (e : Fin n ≃ V)
    (W_R : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (v w : V) :
    realToComplexShorMatrix e W_R v w =
      ⟨W_R (realBusEvenIdx (e.symm v)) (realBusEvenIdx (e.symm w)) +
        W_R (realBusOddIdx (e.symm v)) (realBusOddIdx (e.symm w)),
       W_R (realBusOddIdx (e.symm v)) (realBusEvenIdx (e.symm w)) -
        W_R (realBusEvenIdx (e.symm v)) (realBusOddIdx (e.symm w))⟩ := rfl

/-- Additivity of `realToComplexShorMatrix`. -/
@[simp]
lemma realToComplexShorMatrix_add {V : Type*} {n : ℕ} (e : Fin n ≃ V)
    (W₁ W₂ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    realToComplexShorMatrix e (W₁ + W₂) =
      realToComplexShorMatrix e W₁ + realToComplexShorMatrix e W₂ := by
  ext v w
  apply Complex.ext
  · simp only [realToComplexShorMatrix_apply, Matrix.add_apply, Complex.add_re]; ring
  · simp only [realToComplexShorMatrix_apply, Matrix.add_apply, Complex.add_im]; ring

/-- Applying `realToComplexShorMatrix` to a rank-one real lift `realRankOneLift e Vphasor` recovers
`complexRankOneLift Vphasor` identically. -/
@[simp]
theorem realToComplexShorMatrix_realRankOneLift {V : Type*} {n : ℕ} (e : Fin n ≃ V)
    (Vphasor : V → ℂ) :
    realToComplexShorMatrix e (realRankOneLift e Vphasor) = complexRankOneLift Vphasor := by
  ext v w
  apply Complex.ext
  · simp only [realToComplexShorMatrix_apply, realRankOneLift_apply, realStackedVoltage_even,
      realStackedVoltage_odd, e.apply_symm_apply, complexRankOneLift_apply, RCLike.star_def,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  · simp only [realToComplexShorMatrix_apply, realRankOneLift_apply, realStackedVoltage_even,
      realStackedVoltage_odd, e.apply_symm_apply, complexRankOneLift_apply, RCLike.star_def,
      Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

/-- Symmetry of `W_R` implies Hermitian symmetry of `realToComplexShorMatrix e W_R`. -/
theorem isHermitian_realToComplexShorMatrix {V : Type*} {n : ℕ} (e : Fin n ≃ V)
    {W_R : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hSym : W_R.IsSymm) :
    (realToComplexShorMatrix e W_R).IsHermitian := by
  ext v w
  apply Complex.ext
  · simp only [conjTranspose_apply, RCLike.star_def, Complex.conj_re,
      realToComplexShorMatrix_apply]
    rw [hSym.apply (realBusEvenIdx (e.symm w)) (realBusEvenIdx (e.symm v)),
      hSym.apply (realBusOddIdx (e.symm w)) (realBusOddIdx (e.symm v))]
  · simp only [conjTranspose_apply, RCLike.star_def, Complex.conj_im,
      realToComplexShorMatrix_apply]
    rw [hSym.apply (realBusOddIdx (e.symm w)) (realBusEvenIdx (e.symm v)),
      hSym.apply (realBusEvenIdx (e.symm w)) (realBusOddIdx (e.symm v))]
    ring

/-- Positive semidefiniteness of `W_R` implies positive semidefiniteness of
`realToComplexShorMatrix e W_R`. -/
theorem posSemidef_realToComplexShorMatrix {V : Type*} {n : ℕ} (e : Fin n ≃ V)
    {W_R : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hPSD : W_R.PosSemidef) :
    (realToComplexShorMatrix e W_R).PosSemidef := by
  let _ : Fintype V := Fintype.ofEquiv (Fin n) e
  have hherm : (realToComplexShorMatrix e W_R).IsHermitian :=
    isHermitian_realToComplexShorMatrix e hPSD.isHermitian.eq
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun z ↦ ?_
  let a : Fin (2 * n) → ℝ := fun k ↦
    if k.val % 2 = 0 then (z (e ⟨k.val / 2, by omega⟩)).re
    else (z (e ⟨k.val / 2, by omega⟩)).im
  let b : Fin (2 * n) → ℝ := fun k ↦
    if k.val % 2 = 0 then -(z (e ⟨k.val / 2, by omega⟩)).im
    else (z (e ⟨k.val / 2, by omega⟩)).re
  have ha_even (i : Fin n) : a (realBusEvenIdx i) = (z (e i)).re := by
    change (if (2 * i.val) % 2 = 0 then (z (e ⟨(2 * i.val) / 2, _⟩)).re else _) = _
    simp only [Nat.mul_mod_right, ↓reduceIte, fin_half_two_mul]
  have ha_odd (i : Fin n) : a (realBusOddIdx i) = (z (e i)).im := by
    have hmod : (2 * i.val + 1) % 2 ≠ 0 := by omega
    change (if (2 * i.val + 1) % 2 = 0 then _ else (z (e ⟨(2 * i.val + 1) / 2, _⟩)).im) = _
    rw [ite_eq_right hmod, fin_half_two_mul_add_one]
  have hb_even (i : Fin n) : b (realBusEvenIdx i) = -(z (e i)).im := by
    change (if (2 * i.val) % 2 = 0 then -(z (e ⟨(2 * i.val) / 2, _⟩)).im else _) = _
    simp only [Nat.mul_mod_right, ↓reduceIte, fin_half_two_mul]
  have hb_odd (i : Fin n) : b (realBusOddIdx i) = (z (e i)).re := by
    have hmod : (2 * i.val + 1) % 2 ≠ 0 := by omega
    change (if (2 * i.val + 1) % 2 = 0 then _ else (z (e ⟨(2 * i.val + 1) / 2, _⟩)).re) = _
    rw [ite_eq_right hmod, fin_half_two_mul_add_one]
  have hsum_split (f : Fin (2 * n) → ℝ) :
      (∑ k : Fin (2 * n), f k) = ∑ i : Fin n, (f (realBusEvenIdx i) + f (realBusOddIdx i)) := by
    rw [← Fintype.sum_equiv (finTwoMulEquiv n) (fun x ↦ f (finTwoMulEquiv n x)) f (fun _ ↦ rfl),
      Fintype.sum_sum_type, Finset.sum_add_distrib]
    rfl
  have hquad_re :
      (star z ⬝ᵥ (realToComplexShorMatrix e W_R *ᵥ z)).re =
        a ⬝ᵥ (W_R *ᵥ a) + b ⬝ᵥ (W_R *ᵥ b) := by
    let term : V → V → ℝ := fun v w ↦
      ((z v).re * (z w).re + (z v).im * (z w).im) *
        (W_R (realBusEvenIdx (e.symm v)) (realBusEvenIdx (e.symm w)) +
          W_R (realBusOddIdx (e.symm v)) (realBusOddIdx (e.symm w))) +
      ((z v).im * (z w).re - (z v).re * (z w).im) *
        (W_R (realBusOddIdx (e.symm v)) (realBusEvenIdx (e.symm w)) -
          W_R (realBusEvenIdx (e.symm v)) (realBusOddIdx (e.symm w)))
    have hLHS : (star z ⬝ᵥ (realToComplexShorMatrix e W_R *ᵥ z)).re =
        ∑ v : V, ∑ w : V, term v w := by
      simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum,
        Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        realToComplexShorMatrix_apply, Complex.mul_im]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      dsimp only [term]; ring
    have hRHS : a ⬝ᵥ (W_R *ᵥ a) + b ⬝ᵥ (W_R *ᵥ b) =
        ∑ i : Fin n, ∑ j : Fin n, term (e i) (e j) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      rw [hsum_split, hsum_split, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [hsum_split, Finset.sum_add_distrib, ha_even, ha_odd, hb_even, hb_odd]
      have hsub_add :
          ∀ f₁ f₂ f₃ f₄ : Fin n → ℝ,
            ((∑ x : Fin n, f₁ x + ∑ x : Fin n, f₂ x) +
              (∑ x : Fin n, f₃ x + ∑ x : Fin n, f₄ x)) =
              ∑ x : Fin n, (f₁ x + f₂ x + f₃ x + f₄ x) := by
        intro f₁ f₂ f₃ f₄
        simp only [Finset.sum_add_distrib, add_assoc]
      rw [hsub_add, hsub_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [term]
      rw [e.symm_apply_apply i, e.symm_apply_apply j]
      ring
    rw [hLHS, hRHS]
    exact (Fintype.sum_equiv e (fun i ↦ ∑ w : V, term (e i) w) (fun v ↦ ∑ w : V, term v w)
      (fun _ ↦ rfl)).symm.trans
      (Finset.sum_congr rfl fun i _ ↦
        (Fintype.sum_equiv e (fun j ↦ term (e i) (e j)) (fun w ↦ term (e i) w)
          (fun _ ↦ rfl)).symm)
  have hnonneg_re : 0 ≤ (star z ⬝ᵥ (realToComplexShorMatrix e W_R *ᵥ z)).re := by
    rw [hquad_re]
    exact add_nonneg (by simpa [star_trivial] using hPSD.dotProduct_mulVec_nonneg a)
      (by simpa [star_trivial] using hPSD.dotProduct_mulVec_nonneg b)
  have hzero_im : 0 = (star z ⬝ᵥ (realToComplexShorMatrix e W_R *ᵥ z)).im := by
    have hself := hherm.star_dotProduct_mulVec_comm z z
    have him := congrArg Complex.im hself
    simp only [RCLike.star_def, Complex.conj_im] at him
    linarith
  exact Complex.nonneg_iff.mpr ⟨hnonneg_re, hzero_im⟩

/-- **Real Shor → Complex Shor map**: projecting any real Shor feasible point `W_R` via
`realToComplexShorMatrix e` yields a complex Shor feasible point with identical `(pFlow, qFlow)`. -/
theorem IsRealShorFeasible.to_isComplexShorFeasible {V T : Type*} {n : ℕ} (e : Fin n ≃ V)
    {net : PowerNetwork V} {W_R : T → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    {pFlow qFlow : V → V → T → ℝ} (h : IsRealShorFeasible e net W_R pFlow qFlow) :
    IsComplexShorFeasible net (fun t ↦ realToComplexShorMatrix e (W_R t)) pFlow qFlow := by
  rcases h with ⟨hPSD, hSym, hp, hq, hSOCP, hv, hrefRe, hrefIm, _⟩
  refine ⟨fun t ↦ posSemidef_realToComplexShorMatrix e (hPSD t),
    fun t ↦ isHermitian_realToComplexShorMatrix e (hSym t),
    fun v w t hadj ↦ ?_, fun v w t hadj ↦ ?_, hSOCP, fun v t ↦ ?_, fun t ↦ ?_⟩
  · rw [hp v w t hadj, shorLiftedComplexFlow_apply, PowerNetwork.seriesAdmittance_apply]
    simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im, realToComplexShorMatrix_apply]
    have hsym_ev_odd :
        W_R t (realBusEvenIdx (e.symm v)) (realBusOddIdx (e.symm v)) =
          W_R t (realBusOddIdx (e.symm v)) (realBusEvenIdx (e.symm v)) :=
      (hSym t).apply _ _
    rw [realWRe_def, realWDelta_def, realWIm_def, hsym_ev_odd]; ring
  · rw [hq v w t hadj, shorLiftedComplexFlow_apply, PowerNetwork.seriesAdmittance_apply]
    simp only [RCLike.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im, realToComplexShorMatrix_apply]
    have hsym_ev_odd :
        W_R t (realBusEvenIdx (e.symm v)) (realBusOddIdx (e.symm v)) =
          W_R t (realBusOddIdx (e.symm v)) (realBusEvenIdx (e.symm v)) :=
      (hSym t).apply _ _
    rw [realWRe_def, realWDelta_def, realWIm_def, hsym_ev_odd]; ring
  · simpa [realWDelta_def] using hv v t
  · have hsym := hSym t
    have h01 := hsym.apply (realBusEvenIdx (e.symm net.refBus))
      (realBusOddIdx (e.symm net.refBus))
    apply Complex.ext
    · simp [hrefRe t, hrefIm t]
    · simp [h01]

/-- Canonical `2n × 2n` real matrix lifting a positive-semidefinite complex matrix `W_C`,
obtained by spectral decomposition of `W_C` into rank-one factors, unit-phase alignment at
`refBus` so every factor has zero imaginary part at `refBus`, and summation of real rank-one
lifts. -/
noncomputable def complexToRealShorMatrix {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (e : Fin n ≃ V) (refBus : V) (W_C : Matrix V V ℂ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  let hH := isHermitian_hermitianSymmetrize W_C
  ∑ k : V,
    let z_k : V → ℂ := fun v ↦ (Real.sqrt (max 0 (hH.eigenvalues k)) : ℂ) * hH.eigenvectorBasis k v
    let w_k : V → ℂ := fun v ↦ z_k v * unitPhaseAlign (z_k refBus)
    realRankOneLift e w_k

private lemma complexRankOneLift_spectral_sum {V : Type*} [Fintype V] [DecidableEq V]
    {W_C : Matrix V V ℂ} (hPSD : W_C.PosSemidef) :
    (∑ k : V, complexRankOneLift (fun v ↦
      (Real.sqrt (max 0 (hPSD.isHermitian.eigenvalues k)) : ℂ) *
        hPSD.isHermitian.eigenvectorBasis k v)) = W_C := by
  have hspec := hPSD.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  ext v w
  rw [Matrix.sum_apply]
  have hentry : W_C v w = ∑ k : V,
      ((Real.sqrt (max 0 (hPSD.isHermitian.eigenvalues k)) : ℂ) *
        hPSD.isHermitian.eigenvectorBasis k v) *
      star ((Real.sqrt (max 0 (hPSD.isHermitian.eigenvalues k)) : ℂ) *
        hPSD.isHermitian.eigenvectorBasis k w) := by
    conv_lhs => rw [hspec, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Function.comp_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlam : 0 ≤ hPSD.isHermitian.eigenvalues k := hPSD.eigenvalues_nonneg k
    have hU1 : (hPSD.isHermitian.eigenvectorUnitary : Matrix V V ℂ) v k =
        hPSD.isHermitian.eigenvectorBasis k v := rfl
    have hU2 : (star (hPSD.isHermitian.eigenvectorUnitary : Matrix V V ℂ)) k w =
        star (hPSD.isHermitian.eigenvectorBasis k w) := rfl
    rw [hU1, hU2, max_eq_right hlam, star_mul', RCLike.star_def, Complex.conj_ofReal]
    have hsq : (Real.sqrt (hPSD.isHermitian.eigenvalues k) : ℂ) *
        (Real.sqrt (hPSD.isHermitian.eigenvalues k) : ℂ) =
        (hPSD.isHermitian.eigenvalues k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hlam]
    change hPSD.isHermitian.eigenvectorBasis k v * (hPSD.isHermitian.eigenvalues k : ℂ) *
        (starRingEnd ℂ) (hPSD.isHermitian.eigenvectorBasis k w) =
      (Real.sqrt (hPSD.isHermitian.eigenvalues k) : ℂ) * hPSD.isHermitian.eigenvectorBasis k v *
        ((Real.sqrt (hPSD.isHermitian.eigenvalues k) : ℂ) *
          (starRingEnd ℂ) (hPSD.isHermitian.eigenvectorBasis k w))
    rw [← hsq]; ring
  exact hentry.symm

/-- For any positive-semidefinite complex matrix `W_C` with `W_C refBus refBus = 1`,
`complexToRealShorMatrix e refBus W_C` is symmetric, positive semidefinite, maps back to `W_C`
under `realToComplexShorMatrix e`, and satisfies all real Shor reference-bus constraints. -/
theorem complexToRealShorMatrix_spec {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (e : Fin n ≃ V) (refBus : V) {W_C : Matrix V V ℂ} (hPSD : W_C.PosSemidef)
    (href : W_C refBus refBus = 1) :
    let W_R := complexToRealShorMatrix e refBus W_C
    W_R.PosSemidef ∧ W_R.IsSymm ∧ realToComplexShorMatrix e W_R = W_C ∧
      W_R (realBusEvenIdx (e.symm refBus)) (realBusEvenIdx (e.symm refBus)) = 1 ∧
      W_R (realBusOddIdx (e.symm refBus)) (realBusOddIdx (e.symm refBus)) = 0 ∧
      (∀ v : V,
        W_R (realBusOddIdx (e.symm refBus)) (realBusEvenIdx (e.symm v)) = 0 ∧
        W_R (realBusOddIdx (e.symm refBus)) (realBusOddIdx (e.symm v)) = 0 ∧
        W_R (realBusEvenIdx (e.symm v)) (realBusOddIdx (e.symm refBus)) = 0 ∧
        W_R (realBusOddIdx (e.symm v)) (realBusOddIdx (e.symm refBus)) = 0) := by
  intro W_R
  have hSym_C : hermitianSymmetrize W_C = W_C :=
    hermitianSymmetrize_eq_self_of_isHermitian hPSD.isHermitian
  let hH := isHermitian_hermitianSymmetrize W_C
  let z_k : V → V → ℂ := fun k v ↦
    (Real.sqrt (max 0 (hH.eigenvalues k)) : ℂ) * hH.eigenvectorBasis k v
  let w_k : V → V → ℂ := fun k v ↦ z_k k v * unitPhaseAlign (z_k k refBus)
  have hw_im (k : V) : (w_k k refBus).im = 0 := mul_unitPhaseAlign_im _
  have hPSD_R : W_R.PosSemidef := by
    change (∑ k : V, realRankOneLift e (w_k k)).PosSemidef
    exact posSemidef_sum Finset.univ fun k _ ↦ posSemidef_realRankOneLift e (w_k k)
  have hSym_R : W_R.IsSymm := hPSD_R.isHermitian.eq
  have hmap : realToComplexShorMatrix e W_R = W_C := by
    have hsum : realToComplexShorMatrix e W_R =
        ∑ k : V, realToComplexShorMatrix e (realRankOneLift e (w_k k)) := by
      dsimp only [W_R, complexToRealShorMatrix]
      clear W_R hPSD_R hSym_R
      ext v w
      apply Complex.ext
      · simp only [realToComplexShorMatrix_apply, Matrix.sum_apply, Complex.re_sum]
        rw [← Finset.sum_add_distrib]
      · simp only [realToComplexShorMatrix_apply, Matrix.sum_apply, Complex.im_sum]
        rw [← Finset.sum_sub_distrib]
    rw [hsum]
    have hcomp :
        (∑ k : V, realToComplexShorMatrix e (realRankOneLift e (w_k k))) =
          ∑ k : V, complexRankOneLift (z_k k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [realToComplexShorMatrix_realRankOneLift,
        complexRankOneLift_mul_unit (z_k k) (norm_unitPhaseAlign _)]
    rw [hcomp]
    have hspec' :
        (∑ k : V, complexRankOneLift (z_k k)) = hermitianSymmetrize W_C := by
      have hPSD' : (hermitianSymmetrize W_C).PosSemidef := hSym_C.symm ▸ hPSD
      exact complexRankOneLift_spectral_sum hPSD'
    exact hspec'.trans hSym_C
  have href_odd_zero (v : V) :
      W_R (realBusOddIdx (e.symm refBus)) (realBusEvenIdx (e.symm v)) = 0 ∧
      W_R (realBusOddIdx (e.symm refBus)) (realBusOddIdx (e.symm v)) = 0 ∧
      W_R (realBusEvenIdx (e.symm v)) (realBusOddIdx (e.symm refBus)) = 0 ∧
      W_R (realBusOddIdx (e.symm v)) (realBusOddIdx (e.symm refBus)) = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · change (∑ k : V, realRankOneLift e (w_k k)) _ _ = 0
        rw [Matrix.sum_apply]
        exact Finset.sum_eq_zero fun k _ ↦ by simp [hw_im k]
  have hre1 : W_R (realBusEvenIdx (e.symm refBus)) (realBusEvenIdx (e.symm refBus)) = 1 := by
    have h00 := congrArg Complex.re (congrFun (congrFun hmap refBus) refBus)
    rw [href, Complex.one_re, realToComplexShorMatrix_apply] at h00
    have hodd0 : W_R (realBusOddIdx (e.symm refBus)) (realBusOddIdx (e.symm refBus)) = 0 :=
      (href_odd_zero refBus).2.2.2
    linarith
  exact ⟨hPSD_R, hSym_R, hmap, hre1, (href_odd_zero refBus).2.2.2, href_odd_zero⟩

/-- **Complex Shor → Real Shor existence**: for any complex Shor feasible point `W_C`, there
exists a real symmetric `2n × 2n` Shor feasible point `W_R` satisfying all real constraints
(including the reference-bus zero rows and columns) and lifting back to `W_C`. -/
theorem IsComplexShorFeasible.exists_isRealShorFeasible {V T : Type*} {n : ℕ} (e : Fin n ≃ V)
    {net : PowerNetwork V} {W_C : T → Matrix V V ℂ}
    {pFlow qFlow : V → V → T → ℝ} (h : IsComplexShorFeasible net W_C pFlow qFlow) :
    ∃ W_R : T → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ,
      IsRealShorFeasible e net W_R pFlow qFlow ∧
        (∀ t : T, realToComplexShorMatrix e (W_R t) = W_C t) := by
  classical
  let _ : Fintype V := Fintype.ofEquiv (Fin n) e
  rcases h with ⟨hPSD, -, hp, hq, hSOCP, hv, href⟩
  let W_R : T → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
    fun t ↦ complexToRealShorMatrix e net.refBus (W_C t)
  have hspec (t : T) := complexToRealShorMatrix_spec e net.refBus (hPSD t) (href t)
  refine ⟨W_R, ⟨fun t ↦ (hspec t).1, fun t ↦ (hspec t).2.1,
    fun v w t hadj ↦ ?_, fun v w t hadj ↦ ?_, hSOCP, fun v t ↦ ?_,
    fun t ↦ (hspec t).2.2.2.1, fun t ↦ (hspec t).2.2.2.2.1, fun v t ↦ (hspec t).2.2.2.2.2 v⟩,
    fun t ↦ (hspec t).2.2.1⟩
  · have hmap := (hspec t).2.2.1
    have hsym_ev_odd :
        W_R t (realBusEvenIdx (e.symm v)) (realBusOddIdx (e.symm v)) =
          W_R t (realBusOddIdx (e.symm v)) (realBusEvenIdx (e.symm v)) :=
      (hspec t).2.1.apply _ _
    rw [hp v w t hadj, ← hmap, shorLiftedComplexFlow_apply, PowerNetwork.seriesAdmittance_apply]
    simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im, realToComplexShorMatrix_apply]
    change _ = net.gLine v w * realWRe e (W_R t) v w + net.bLine v w * realWIm e (W_R t) v w
    rw [realWRe_def, realWDelta_def, realWIm_def]
    dsimp only [W_R] at hsym_ev_odd ⊢
    rw [hsym_ev_odd]; ring
  · have hmap := (hspec t).2.2.1
    have hsym_ev_odd :
        W_R t (realBusEvenIdx (e.symm v)) (realBusOddIdx (e.symm v)) =
          W_R t (realBusOddIdx (e.symm v)) (realBusEvenIdx (e.symm v)) :=
      (hspec t).2.1.apply _ _
    rw [hq v w t hadj, ← hmap, shorLiftedComplexFlow_apply, PowerNetwork.seriesAdmittance_apply]
    simp only [RCLike.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im, realToComplexShorMatrix_apply]
    change _ = -net.bLine v w * realWRe e (W_R t) v w + net.gLine v w * realWIm e (W_R t) v w
    rw [realWRe_def, realWDelta_def, realWIm_def]
    dsimp only [W_R] at hsym_ev_odd ⊢
    rw [hsym_ev_odd]; ring
  · have hmap := (hspec t).2.2.1
    have hdiag := congrArg Complex.re (congrFun (congrFun hmap v) v)
    rw [realToComplexShorMatrix_apply] at hdiag
    change (net.vMin v) ^ 2 ≤ realWDelta e (W_R t) v ∧ realWDelta e (W_R t) v ≤ (net.vMax v) ^ 2
    rw [realWDelta_def]
    dsimp only [W_R] at hdiag ⊢
    change (W_R t (realBusEvenIdx (e.symm v)) (realBusEvenIdx (e.symm v)) +
      W_R t (realBusOddIdx (e.symm v)) (realBusOddIdx (e.symm v))) = (W_C t v v).re at hdiag
    rw [hdiag]
    exact hv v t

/-- **Exact Complex–Real Shor SDP Equivalence**: a line-flow trajectory `(pFlow, qFlow)` is
feasible for the complex Hermitian Shor SDP relaxation if and only if it is feasible for the
`2n`-dimensional real symmetric Shor SDP relaxation. -/
theorem exists_isComplexShorFeasible_iff_exists_isRealShorFeasible {V T : Type*}
    {n : ℕ} (e : Fin n ≃ V) (net : PowerNetwork V) (pFlow qFlow : V → V → T → ℝ) :
    (∃ W_C : T → Matrix V V ℂ, IsComplexShorFeasible net W_C pFlow qFlow) ↔
      (∃ W_R : T → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ,
        IsRealShorFeasible e net W_R pFlow qFlow) :=
  ⟨fun ⟨_, h⟩ ↦ let ⟨W_R, hR, _⟩ := h.exists_isRealShorFeasible e; ⟨W_R, hR⟩,
   fun ⟨W_R, hR⟩ ↦ ⟨fun t ↦ realToComplexShorMatrix e (W_R t), hR.to_isComplexShorFeasible e⟩⟩

end RealShor

end Papers.arxiv_2602_14136
