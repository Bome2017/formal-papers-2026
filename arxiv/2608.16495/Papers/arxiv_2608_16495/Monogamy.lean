module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex May, Philip Verduyn Lunel, "Quantum
   gate lower bounds for loss-tolerant position verification", arXiv:2608.16495,
   https://arxiv.org/abs/2608.16495. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16495.BB84
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lossy monogamy-of-entanglement games (Section 3)

Formalization of Section 3 of Alex May and Philip Verduyn Lunel, *Quantum gate lower bounds for
loss-tolerant position verification* (`arXiv:2608.16495`), covering:

* Definition `def:lossyMoE` (`main.tex:557–564`, `614–621`): lossy BB84 monogamy-of-entanglement
  games and their joint-correctness and joint-loss operators `C̃_θ`, `L̃_θ`.
* Proposition (`main.tex:569–609`): the non-lossy (`L = 0`) BB84 monogamy bound `C ≤ cos²(π/8)`.
* Theorem `thm:optimal_lossy_bb84_bound` (`main.tex:625–697`): the tight analytic lossy BB84
  tradeoff `C + L / √2 ≤ cos²(π/8)`, valid without assuming the players' responses agree.
* Optimality (`main.tex:699–716`): explicit Breidbart/basis-guess strategy saturating
  `C + L / √2 = cos²(π/8)` at every loss value `L ∈ [0, 1/2]`.
* Remark "Arbitrary overlap" (`main.tex:719–732`): the general overlap bound
  `C + γ L ≤ (1 + γ) / 2` for arbitrary rank-one projective measurements with maximum overlap `γ`.
* The optimal-cost functional `Z^i` and `Z^i_opt` used in the reduction of Section 4.2
  (`main.tex:915–972`).

## Main results

* `arbitrary_overlap_lossy_moe_bound`, `arbitrary_overlap_lossy_moe_bound_max`: general overlap
  tradeoff `C + γ L ≤ (1 + γ) / 2`.
* `optimal_lossy_bb84_bound`: Theorem `thm:optimal_lossy_bb84_bound` (`C + L / √2 ≤ cos²(π/8)`).
* `nonlossy_bb84_moe_bound`: Proposition on `L = 0` BB84 MoE (`C ≤ cos²(π/8)`).
* `exists_optimal_lossy_bb84_strategy`: achievability of `C + L / √2 = cos²(π/8)` for every
  `p ∈ [0, 1]`.
* `two_mul_bb84SinSq_le_zOpt_add`: `2 sin²(π/8) ≤ Z⁰_opt(σ) + Z¹_opt(σ)`.
-/

public section

namespace Papers.arxiv_2608_16495

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Generalized arbitrary-overlap lossy MoE games (Remark, `main.tex:719–732`) -/

section GeneralOverlap

variable {ιQ ιA ιB X : Type*} [Fintype ιQ] [DecidableEq ιQ]
  [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype X]

/-- Joint correctness operator `∑_x V_x ⊗ A_x ⊗ B_x` for a general rank-one measurement family
`V` on `Q` and local lossy POVMs `A, B` with outcome alphabet `Option X` (`none` = `⊥`). -/
noncomputable def genCorrectOp (V : X → Matrix ιQ ιQ ℂ)
    (A : POVM (Option X) ιA) (B : POVM (Option X) ιB) :
    Matrix (ιQ × (ιA × ιB)) (ιQ × (ιA × ιB)) ℂ :=
  ∑ x : X, V x ⊗ₖ (A.effect (some x) ⊗ₖ B.effect (some x))

/-- Joint loss operator `𝟙_Q ⊗ A_⊥ ⊗ B_⊥` for local lossy POVMs `A, B` on `Option X`. -/
noncomputable def genLossOp (A : POVM (Option X) ιA) (B : POVM (Option X) ιB) :
    Matrix (ιQ × (ιA × ιB)) (ιQ × (ιA × ιB)) ℂ :=
  (1 : Matrix ιQ ιQ ℂ) ⊗ₖ (A.effect none ⊗ₖ B.effect none)

/-- Basis-specific correctness probability `Re Tr(ρ C̃)` for general rank-one projectors. -/
noncomputable def genCorrectProb (V : X → Matrix ιQ ιQ ℂ)
    (ρ : Matrix (ιQ × (ιA × ιB)) (ιQ × (ιA × ιB)) ℂ)
    (A : POVM (Option X) ιA) (B : POVM (Option X) ιB) : ℝ :=
  (genCorrectOp V A B * ρ).trace.re

/-- Basis-specific joint-loss probability `Re Tr(ρ L̃)` for general local lossy POVMs. -/
noncomputable def genLossProb (ρ : Matrix (ιQ × (ιA × ιB)) (ιQ × (ιA × ιB)) ℂ)
    (A : POVM (Option X) ιA) (B : POVM (Option X) ιB) : ℝ :=
  (genLossOp (ιQ := ιQ) A B * ρ).trace.re

private theorem kronecker_sum_left {α m n p q R : Type*} [NonUnitalNonAssocSemiring R]
    (s : Finset α) (f : α → Matrix m n R) (B : Matrix p q R) :
    (∑ a ∈ s, f a) ⊗ₖ B = ∑ a ∈ s, f a ⊗ₖ B := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

private theorem kronecker_sum_right {α m n p q R : Type*} [NonUnitalNonAssocSemiring R]
    (s : Finset α) (A : Matrix m n R) (f : α → Matrix p q R) :
    A ⊗ₖ (∑ a ∈ s, f a) = ∑ a ∈ s, A ⊗ₖ f a := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

private theorem kronecker_sub_right {m n p q R : Type*} [Ring R]
    (A : Matrix m n R) (B C : Matrix p q R) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.kroneckerMap_apply, mul_sub]

private theorem kronecker_sub_left {m n p q R : Type*} [Ring R]
    (A B : Matrix m n R) (C : Matrix p q R) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.kroneckerMap_apply, sub_mul]

private theorem kronecker_add_left {m n p q R : Type*} [NonUnitalNonAssocSemiring R]
    (A B : Matrix m n R) (C : Matrix p q R) :
    (A + B) ⊗ₖ C = A ⊗ₖ C + B ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.kroneckerMap_apply, add_mul]

private theorem kronecker_smul_left {m n p q : Type*} (c : ℂ)
    (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    (c • A) ⊗ₖ B = c • (A ⊗ₖ B) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.kroneckerMap_apply, mul_assoc]

/-- **Arbitrary-overlap lossy monogamy-of-entanglement bound** (`main.tex` Remark, lines 719–732):
for any two families of unit vectors `ψ₀, ψ₁ : X → ℂ^{ιQ}` with pairwise overlap at most `γ`
(`0 ≤ γ ≤ 1`), every tripartite density matrix `ρ_{QAB}` and local lossy POVMs `A^θ, B^θ`
satisfy `C + γ L ≤ (1 + γ) / 2`. -/
theorem arbitrary_overlap_lossy_moe_bound
    (ψ₀ ψ₁ : X → EuclideanSpace ℂ ιQ)
    (hψ₀ : ∀ a, ‖ψ₀ a‖ = 1) (hψ₁ : ∀ b, ‖ψ₁ b‖ = 1)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hγ : ∀ a b, ‖inner ℂ (ψ₀ a) (ψ₁ b)‖ ≤ γ)
    {ρ : Matrix (ιQ × (ιA × ιB)) (ιQ × (ιA × ιB)) ℂ} (hρ : IsDensityMatrix ρ)
    (A : Bool → POVM (Option X) ιA) (B : Bool → POVM (Option X) ιB) :
    (genCorrectProb (fun a => pureState (ψ₀ a)) ρ (A false) (B false) +
        genCorrectProb (fun b => pureState (ψ₁ b)) ρ (A true) (B true)) / 2 +
      γ * ((genLossProb ρ (A false) (B false) + genLossProb ρ (A true) (B true)) / 2) ≤
      (1 + γ) / 2 := by
  let V₀ : X → Matrix ιQ ιQ ℂ := fun a => pureState (ψ₀ a)
  let V₁ : X → Matrix ιQ ιQ ℂ := fun b => pureState (ψ₁ b)
  let K : Option X → Option X → Matrix ιQ ιQ ℂ
    | some a, some b => (2⁻¹ : ℂ) • (V₀ a + V₁ b)
    | some a, none => (2⁻¹ : ℂ) • (V₀ a + (γ : ℂ) • (1 : Matrix ιQ ιQ ℂ))
    | none, some b => (2⁻¹ : ℂ) • ((γ : ℂ) • (1 : Matrix ιQ ιQ ℂ) + V₁ b)
    | none, none => (γ : ℂ) • (1 : Matrix ιQ ιQ ℂ)
  -- Step 1: Every block `K a b` is bounded above by `((1 + γ) / 2) • 1`.
  have hK_le : ∀ a b : Option X,
      ((((1 + γ) / 2 : ℝ) : ℂ) • (1 : Matrix ιQ ιQ ℂ) - K a b).PosSemidef := by
    intro a b
    cases a with
    | some a =>
      cases b with
      | some b =>
        exact posSemidef_half_one_add_sub_avg_pureState (hψ₀ a) (hψ₁ b) (hγ a b)
      | none =>
        have hrew : ((((1 + γ) / 2 : ℝ) : ℂ) • (1 : Matrix ιQ ιQ ℂ) - K (some a) none) =
            (2⁻¹ : ℝ) • ((1 : Matrix ιQ ιQ ℂ) - pureState (ψ₀ a)) := by
          ext i j
          simp only [K, V₀, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
            Complex.real_smul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
            Complex.ofReal_ofNat, Complex.ofReal_inv]
          ring
        rw [hrew]
        exact (posSemidef_one_sub_pureState (hψ₀ a)).smul (by norm_num)
    | none =>
      cases b with
      | some b =>
        have hrew : ((((1 + γ) / 2 : ℝ) : ℂ) • (1 : Matrix ιQ ιQ ℂ) - K none (some b)) =
            (2⁻¹ : ℝ) • ((1 : Matrix ιQ ιQ ℂ) - pureState (ψ₁ b)) := by
          ext i j
          simp only [K, V₁, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
            Complex.real_smul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
            Complex.ofReal_ofNat, Complex.ofReal_inv]
          ring
        rw [hrew]
        exact (posSemidef_one_sub_pureState (hψ₁ b)).smul (by norm_num)
      | none =>
        have hrew : ((((1 + γ) / 2 : ℝ) : ℂ) • (1 : Matrix ιQ ιQ ℂ) - K none none) =
            ((1 - γ) / 2 : ℝ) • (1 : Matrix ιQ ιQ ℂ) := by
          ext i j
          simp only [K, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
            Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
            Complex.ofReal_ofNat]
          ring
        rw [hrew]
        exact Matrix.PosSemidef.one.smul (by linarith)
  -- Step 2: Define the weakened operator `T = ∑_{a, b} K a b ⊗ A⁰_a ⊗ B¹_b`.
  let T : Matrix (ιQ × (ιA × ιB)) (ιQ × (ιA × ιB)) ℂ :=
    ∑ a : Option X, ∑ b : Option X, K a b ⊗ₖ ((A false).effect a ⊗ₖ (B true).effect b)
  -- Step 3: `T ≤ ((1 + γ) / 2) • 1` by summing `hK_le` against `A⁰_a ⊗ B¹_b`.
  have hT_le : ((((1 + γ) / 2 : ℝ) : ℂ) • (1 : Matrix (ιQ × (ιA × ιB)) _ ℂ) - T).PosSemidef := by
    have h1 : ((((1 + γ) / 2 : ℝ) : ℂ) • (1 : Matrix (ιQ × (ιA × ιB)) _ ℂ)) =
        ∑ a : Option X, ∑ b : Option X,
          ((((1 + γ) / 2 : ℝ) : ℂ) • (1 : Matrix ιQ ιQ ℂ)) ⊗ₖ
            ((A false).effect a ⊗ₖ (B true).effect b) := by
      simp_rw [← kronecker_sum_right, ← kronecker_sum_left, (A false).sum_effect,
        (B true).sum_effect, kronecker_smul_left, Matrix.one_kronecker_one]
    have hsub : ((((1 + γ) / 2 : ℝ) : ℂ) • (1 : Matrix (ιQ × (ιA × ιB)) _ ℂ)) - T =
        ∑ a : Option X, ∑ b : Option X,
          ((((1 + γ) / 2 : ℝ) : ℂ) • (1 : Matrix ιQ ιQ ℂ) - K a b) ⊗ₖ
            ((A false).effect a ⊗ₖ (B true).effect b) := by
      rw [h1]
      dsimp only [T]
      simp_rw [← Finset.sum_sub_distrib, ← kronecker_sub_left]
    rw [hsub]
    exact Matrix.posSemidef_sum _ fun a _ => Matrix.posSemidef_sum _ fun b _ =>
      (hK_le a b).kronecker (((A false).posSemidef a).kronecker ((B true).posSemidef b))
  -- Step 4: Expand `T` into the four weakened operators.
  let P₀ : Matrix (ιQ × (ιA × ιB)) (ιQ × (ιA × ιB)) ℂ :=
    ∑ a : X, V₀ a ⊗ₖ ((A false).effect (some a) ⊗ₖ (1 : Matrix ιB ιB ℂ))
  let P₁ : Matrix (ιQ × (ιA × ιB)) (ιQ × (ιA × ιB)) ℂ :=
    ∑ b : X, V₁ b ⊗ₖ ((1 : Matrix ιA ιA ℂ) ⊗ₖ (B true).effect (some b))
  let Q₀ : Matrix (ιQ × (ιA × ιB)) (ιQ × (ιA × ιB)) ℂ :=
    (1 : Matrix ιQ ιQ ℂ) ⊗ₖ ((A false).effect none ⊗ₖ (1 : Matrix ιB ιB ℂ))
  let Q₁ : Matrix (ιQ × (ιA × ιB)) (ιQ × (ιA × ιB)) ℂ :=
    (1 : Matrix ιQ ιQ ℂ) ⊗ₖ ((1 : Matrix ιA ιA ℂ) ⊗ₖ (B true).effect none)
  have hT_eq : T = (2⁻¹ : ℂ) • (P₀ + P₁ + (γ : ℂ) • Q₀ + (γ : ℂ) • Q₁) := by
    let F₁ : Option X → Option X → Matrix (ιQ × (ιA × ιB)) (ιQ × (ιA × ιB)) ℂ := fun a b =>
      match a with
      | some x => V₀ x ⊗ₖ ((A false).effect (some x) ⊗ₖ (B true).effect b)
      | none => (γ : ℂ) • ((1 : Matrix ιQ ιQ ℂ) ⊗ₖ
          ((A false).effect none ⊗ₖ (B true).effect b))
    let F₂ : Option X → Option X → Matrix (ιQ × (ιA × ιB)) (ιQ × (ιA × ιB)) ℂ := fun a b =>
      match b with
      | some y => V₁ y ⊗ₖ ((A false).effect a ⊗ₖ (B true).effect (some y))
      | none => (γ : ℂ) • ((1 : Matrix ιQ ιQ ℂ) ⊗ₖ
          ((A false).effect a ⊗ₖ (B true).effect none))
    have hterm (a b : Option X) :
        K a b ⊗ₖ ((A false).effect a ⊗ₖ (B true).effect b) =
        (2⁻¹ : ℂ) • (F₁ a b + F₂ a b) := by
      cases a <;> cases b <;>
        simp only [K, F₁, F₂, kronecker_smul_left, kronecker_add_left]
      ext p q
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
    have hsum₁ : ∑ a : Option X, ∑ b : Option X, F₁ a b = P₀ + (γ : ℂ) • Q₀ := by
      rw [Fintype.sum_option]
      have hnone : ∑ b : Option X, F₁ none b = (γ : ℂ) • Q₀ := by
        dsimp only [F₁, Q₀]
        rw [← Finset.smul_sum, ← kronecker_sum_right, ← kronecker_sum_right, (B true).sum_effect]
      have hsome : ∑ x : X, ∑ b : Option X, F₁ (some x) b = P₀ := by
        dsimp only [F₁, P₀]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← kronecker_sum_right, ← kronecker_sum_right, (B true).sum_effect]
      rw [hnone, hsome, add_comm]
    have hsum₂ : ∑ a : Option X, ∑ b : Option X, F₂ a b = P₁ + (γ : ℂ) • Q₁ := by
      rw [Finset.sum_comm, Fintype.sum_option]
      have hnone : ∑ a : Option X, F₂ a none = (γ : ℂ) • Q₁ := by
        dsimp only [F₂, Q₁]
        rw [← Finset.smul_sum, ← kronecker_sum_right, ← kronecker_sum_left, (A false).sum_effect]
      have hsome : ∑ y : X, ∑ a : Option X, F₂ a (some y) = P₁ := by
        dsimp only [F₂, P₁]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← kronecker_sum_right, ← kronecker_sum_left, (A false).sum_effect]
      rw [hnone, hsome, add_comm]
    dsimp only [T]
    simp_rw [hterm, ← Finset.smul_sum, Finset.sum_add_distrib]
    rw [hsum₁, hsum₂]
    congr 1
    abel
  -- Step 5: Weakening inequalities `C̃₀ ≤ P₀`, `C̃₁ ≤ P₁`, `L̃₀ ≤ Q₀`, `L̃₁ ≤ Q₁`.
  have hC₀_le : (P₀ - genCorrectOp V₀ (A false) (B false)).PosSemidef := by
    have hsub : P₀ - genCorrectOp V₀ (A false) (B false) =
        ∑ a : X, V₀ a ⊗ₖ ((A false).effect (some a) ⊗ₖ (1 - (B false).effect (some a))) := by
      dsimp only [P₀, genCorrectOp]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [kronecker_sub_right, kronecker_sub_right]
    rw [hsub]
    exact Matrix.posSemidef_sum _ fun a _ =>
      (posSemidef_pureState (ψ₀ a)).kronecker
        (((A false).posSemidef (some a)).kronecker (posSemidef_one_sub_effect (B false) (some a)))
  have hC₁_le : (P₁ - genCorrectOp V₁ (A true) (B true)).PosSemidef := by
    have hsub : P₁ - genCorrectOp V₁ (A true) (B true) =
        ∑ b : X, V₁ b ⊗ₖ ((1 - (A true).effect (some b)) ⊗ₖ (B true).effect (some b)) := by
      dsimp only [P₁, genCorrectOp]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [kronecker_sub_left, kronecker_sub_right]
    rw [hsub]
    exact Matrix.posSemidef_sum _ fun b _ =>
      (posSemidef_pureState (ψ₁ b)).kronecker
        ((posSemidef_one_sub_effect (A true) (some b)).kronecker ((B true).posSemidef (some b)))
  have hL₀_le : (Q₀ - genLossOp (ιQ := ιQ) (A false) (B false)).PosSemidef := by
    have hsub : Q₀ - genLossOp (ιQ := ιQ) (A false) (B false) =
        (1 : Matrix ιQ ιQ ℂ) ⊗ₖ ((A false).effect none ⊗ₖ (1 - (B false).effect none)) := by
      dsimp only [Q₀, genLossOp]
      rw [kronecker_sub_right, kronecker_sub_right]
    rw [hsub]
    exact Matrix.PosSemidef.one.kronecker
      (((A false).posSemidef none).kronecker (posSemidef_one_sub_effect (B false) none))
  have hL₁_le : (Q₁ - genLossOp (ιQ := ιQ) (A true) (B true)).PosSemidef := by
    have hsub : Q₁ - genLossOp (ιQ := ιQ) (A true) (B true) =
        (1 : Matrix ιQ ιQ ℂ) ⊗ₖ ((1 - (A true).effect none) ⊗ₖ (B true).effect none) := by
      dsimp only [Q₁, genLossOp]
      rw [kronecker_sub_left, kronecker_sub_right]
    rw [hsub]
    exact Matrix.PosSemidef.one.kronecker
      ((posSemidef_one_sub_effect (A true) none).kronecker ((B true).posSemidef none))
  -- Step 6: Combine operator inequalities and pair with `ρ`.
  let M : Matrix (ιQ × (ιA × ιB)) (ιQ × (ιA × ιB)) ℂ :=
    (2⁻¹ : ℂ) • (genCorrectOp V₀ (A false) (B false) + genCorrectOp V₁ (A true) (B true) +
      (γ : ℂ) • genLossOp (ιQ := ιQ) (A false) (B false) +
      (γ : ℂ) • genLossOp (ιQ := ιQ) (A true) (B true))
  have hM_le_T : (T - M).PosSemidef := by
    have hrew : T - M = (2⁻¹ : ℝ) • ((P₀ - genCorrectOp V₀ (A false) (B false)) +
        (P₁ - genCorrectOp V₁ (A true) (B true)) +
        γ • (Q₀ - genLossOp (ιQ := ιQ) (A false) (B false)) +
        γ • (Q₁ - genLossOp (ιQ := ιQ) (A true) (B true))) := by
      rw [hT_eq]
      dsimp only [M]
      ext p q
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
      ring
    rw [hrew]
    exact (((hC₀_le.add hC₁_le).add (hL₀_le.smul hγ₀)).add (hL₁_le.smul hγ₀)).smul (by norm_num)
  have htr1 := re_trace_mul_le_of_sub_posSemidef hM_le_T hρ.posSemidef
  have htr2 := re_trace_mul_le_of_sub_posSemidef hT_le hρ.posSemidef
  have htr_M : (M * ρ).trace.re =
      (genCorrectProb V₀ ρ (A false) (B false) + genCorrectProb V₁ ρ (A true) (B true)) / 2 +
      γ * ((genLossProb ρ (A false) (B false) + genLossProb ρ (A true) (B true)) / 2) := by
    dsimp only [M, genCorrectProb, genLossProb]
    simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      show (2⁻¹ : ℂ).re = 2⁻¹ by norm_num, show (2⁻¹ : ℂ).im = 0 by norm_num]
    ring
  have htr_top : (((((1 + γ) / 2 : ℝ) : ℂ) • (1 : Matrix (ιQ × (ιA × ιB)) _ ℂ)) * ρ).trace.re =
      (1 + γ) / 2 := by
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, isDensityMatrix_re_trace_eq_one hρ]
    ring
  linarith

/-- Corollary of `arbitrary_overlap_lossy_moe_bound` setting `γ` directly to the maximum overlap
`max_{a, b} |⟨ψ⁰_a | ψ¹_b⟩|` (`main.tex:725–731`). -/
theorem arbitrary_overlap_lossy_moe_bound_max [Nonempty X]
    (ψ₀ ψ₁ : X → EuclideanSpace ℂ ιQ)
    (hψ₀ : ∀ a, ‖ψ₀ a‖ = 1) (hψ₁ : ∀ b, ‖ψ₁ b‖ = 1)
    {ρ : Matrix (ιQ × (ιA × ιB)) (ιQ × (ιA × ιB)) ℂ} (hρ : IsDensityMatrix ρ)
    (A : Bool → POVM (Option X) ιA) (B : Bool → POVM (Option X) ιB) :
    let γ : ℝ := Finset.univ.sup' Finset.univ_nonempty
      fun p : X × X => ‖inner ℂ (ψ₀ p.1) (ψ₁ p.2)‖
    (genCorrectProb (fun a => pureState (ψ₀ a)) ρ (A false) (B false) +
        genCorrectProb (fun b => pureState (ψ₁ b)) ρ (A true) (B true)) / 2 +
      γ * ((genLossProb ρ (A false) (B false) + genLossProb ρ (A true) (B true)) / 2) ≤
      (1 + γ) / 2 := by
  intro γ
  have hγ₀ : 0 ≤ γ := by
    obtain ⟨x⟩ := ‹Nonempty X›
    exact (norm_nonneg _).trans
      (Finset.le_sup' (f := fun p : X × X => ‖inner ℂ (ψ₀ p.1) (ψ₁ p.2)‖) (Finset.mem_univ (x, x)))
  have hγ₁ : γ ≤ 1 := by
    refine Finset.sup'_le _ _ fun p _ => ?_
    calc ‖inner ℂ (ψ₀ p.1) (ψ₁ p.2)‖ ≤ ‖ψ₀ p.1‖ * ‖ψ₁ p.2‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hψ₀, hψ₁, mul_one]
  have hγ : ∀ a b, ‖inner ℂ (ψ₀ a) (ψ₁ b)‖ ≤ γ := fun a b =>
    Finset.le_sup' (f := fun p : X × X => ‖inner ℂ (ψ₀ p.1) (ψ₁ p.2)‖) (Finset.mem_univ (a, b))
  exact arbitrary_overlap_lossy_moe_bound ψ₀ ψ₁ hψ₀ hψ₁ hγ₀ hγ₁ hγ hρ A B

end GeneralOverlap

/-! ### Lossy BB84 monogamy-of-entanglement game (Definition `def:lossyMoE`, Theorem 3) -/

section BB84MoE

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- Reindex a `LossyOutcome` POVM to an `Option Bool` POVM via `LossyOutcome.equivOptionBool`. -/
private noncomputable def toOptionPOVM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM LossyOutcome ι) : POVM (Option Bool) ι where
  effect o := M.effect (LossyOutcome.equivOptionBool.symm o)
  posSemidef o := M.posSemidef _
  sum_effect := by
    rw [LossyOutcome.equivOptionBool.symm.sum_comp M.effect]
    exact M.sum_effect

/-- Joint correctness operator `C̃_θ = ∑_z V^θ_z ⊗ A_z ⊗ B_z` (`main.tex:615`). -/
noncomputable def bb84CorrectOp (θ : Bool)
    (A : POVM LossyOutcome ιA) (B : POVM LossyOutcome ιB) :
    Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ :=
  ∑ z : Bool, bb84Proj θ z ⊗ₖ (A.effect (.bit z) ⊗ₖ B.effect (.bit z))

/-- Joint loss operator `L̃_θ = 𝟙_Q ⊗ A_⊥ ⊗ B_⊥` (`main.tex:616`). -/
noncomputable def bb84LossOp (A : POVM LossyOutcome ιA) (B : POVM LossyOutcome ιB) :
    Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ :=
  (1 : Matrix Bool Bool ℂ) ⊗ₖ (A.effect .loss ⊗ₖ B.effect .loss)

/-- Basis-specific correctness probability `C_θ = Tr(ρ C̃_θ)` (`main.tex:615`). -/
noncomputable def bb84CorrectProb (θ : Bool)
    (ρ : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ)
    (A : POVM LossyOutcome ιA) (B : POVM LossyOutcome ιB) : ℝ :=
  (bb84CorrectOp θ A B * ρ).trace.re

/-- Born-rule sum formula for `bb84CorrectProb`. -/
theorem bb84CorrectProb_eq_sum_trace (θ : Bool)
    (ρ : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ)
    (A : POVM LossyOutcome ιA) (B : POVM LossyOutcome ιB) :
    bb84CorrectProb θ ρ A B =
      ∑ z : Bool, ((bb84Proj θ z ⊗ₖ (A.effect (.bit z) ⊗ₖ B.effect (.bit z))) * ρ).trace.re := by
  dsimp only [bb84CorrectProb, bb84CorrectOp]
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

/-- Basis-specific loss probability `L_θ = Tr(ρ L̃_θ)` (`main.tex:616`). -/
noncomputable def bb84LossProb (ρ : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ)
    (A : POVM LossyOutcome ιA) (B : POVM LossyOutcome ιB) : ℝ :=
  (bb84LossOp A B * ρ).trace.re

/-- Born-rule trace formula for `bb84LossProb`. -/
theorem bb84LossProb_eq_trace (ρ : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ)
    (A : POVM LossyOutcome ιA) (B : POVM LossyOutcome ιB) :
    bb84LossProb ρ A B =
      (((1 : Matrix Bool Bool ℂ) ⊗ₖ (A.effect .loss ⊗ₖ B.effect .loss)) * ρ).trace.re := by
  rfl

/-- Basis-specific error probability `E_θ = 1 - C_θ - L_θ` (`main.tex:920`). -/
noncomputable def bb84ErrorProb (θ : Bool)
    (ρ : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ)
    (A : POVM LossyOutcome ιA) (B : POVM LossyOutcome ιB) : ℝ :=
  1 - bb84CorrectProb θ ρ A B - bb84LossProb ρ A B

/-- Conservation identity `E_θ + C_θ + L_θ = 1` (`main.tex:920`). -/
theorem bb84ErrorProb_add_correct_add_loss (θ : Bool)
    (ρ : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ)
    (A : POVM LossyOutcome ιA) (B : POVM LossyOutcome ιB) :
    bb84ErrorProb θ ρ A B + bb84CorrectProb θ ρ A B + bb84LossProb ρ A B = 1 := by
  dsimp only [bb84ErrorProb]
  ring

/-- Basis-averaged correctness probability `C = (C_0 + C_1) / 2` (`main.tex:620`). -/
noncomputable def bb84AvgCorrectProb
    (ρ : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ)
    (A : Bool → POVM LossyOutcome ιA) (B : Bool → POVM LossyOutcome ιB) : ℝ :=
  (bb84CorrectProb false ρ (A false) (B false) +
    bb84CorrectProb true ρ (A true) (B true)) / 2

/-- Basis-averaged joint-loss probability `L = (L_0 + L_1) / 2` (`main.tex:620`). -/
noncomputable def bb84AvgLossProb
    (ρ : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ)
    (A : Bool → POVM LossyOutcome ιA) (B : Bool → POVM LossyOutcome ιB) : ℝ :=
  (bb84LossProb ρ (A false) (B false) + bb84LossProb ρ (A true) (B true)) / 2

/-- `bb84CorrectProb` is nonnegative on positive semidefinite matrices. -/
theorem bb84CorrectProb_nonneg (θ : Bool)
    {ρ : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ} (hρ : ρ.PosSemidef)
    (A : POVM LossyOutcome ιA) (B : POVM LossyOutcome ιB) :
    0 ≤ bb84CorrectProb θ ρ A B := by
  refine re_trace_mul_nonneg ?_ hρ
  exact Matrix.posSemidef_sum _ fun z _ =>
    (bb84Proj_posSemidef θ z).kronecker ((A.posSemidef _).kronecker (B.posSemidef _))

/-- `bb84LossProb` is nonnegative on positive semidefinite matrices. -/
theorem bb84LossProb_nonneg
    {ρ : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ} (hρ : ρ.PosSemidef)
    (A : POVM LossyOutcome ιA) (B : POVM LossyOutcome ιB) :
    0 ≤ bb84LossProb ρ A B :=
  re_trace_mul_nonneg (Matrix.PosSemidef.one.kronecker ((A.posSemidef _).kronecker
    (B.posSemidef _))) hρ

/-- For any density matrix `ρ` and local lossy POVMs `A, B`, `C_θ + L_θ ≤ 1` (hence `0 ≤ E_θ`). -/
theorem bb84CorrectProb_add_lossProb_le_one (θ : Bool)
    {ρ : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ} (hρ : IsDensityMatrix ρ)
    (A : POVM LossyOutcome ιA) (B : POVM LossyOutcome ιB) :
    bb84CorrectProb θ ρ A B + bb84LossProb ρ A B ≤ 1 := by
  have h1 : (1 : Matrix (Bool × (ιA × ιB)) _ ℂ) =
      ∑ a : LossyOutcome, ∑ b : LossyOutcome,
        (1 : Matrix Bool Bool ℂ) ⊗ₖ (A.effect a ⊗ₖ B.effect b) := by
    simp_rw [← kronecker_sum_right, ← kronecker_sum_left, A.sum_effect, B.sum_effect,
      Matrix.one_kronecker_one]
  have hle : ((1 : Matrix (Bool × (ιA × ιB)) _ ℂ) -
      (bb84CorrectOp θ A B + bb84LossOp A B)).PosSemidef := by
    have hsplit : (1 : Matrix (Bool × (ιA × ιB)) _ ℂ) -
        (bb84CorrectOp θ A B + bb84LossOp A B) =
        (∑ z : Bool, ((1 : Matrix Bool Bool ℂ) - bb84Proj θ z) ⊗ₖ
          (A.effect (.bit z) ⊗ₖ B.effect (.bit z))) +
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ (A.effect (.bit false) ⊗ₖ B.effect (.bit true))) +
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ (A.effect (.bit false) ⊗ₖ B.effect .loss)) +
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ (A.effect (.bit true) ⊗ₖ B.effect (.bit false))) +
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ (A.effect (.bit true) ⊗ₖ B.effect .loss)) +
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ (A.effect .loss ⊗ₖ B.effect (.bit false))) +
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ (A.effect .loss ⊗ₖ B.effect (.bit true))) := by
      rw [h1]
      dsimp only [bb84CorrectOp, bb84LossOp]
      simp_rw [LossyOutcome.sum_univ, Fintype.sum_bool, kronecker_sub_left]
      abel
    rw [hsplit]
    have hbit : (∑ z : Bool, ((1 : Matrix Bool Bool ℂ) - bb84Proj θ z) ⊗ₖ
        (A.effect (.bit z) ⊗ₖ B.effect (.bit z))).PosSemidef :=
      Matrix.posSemidef_sum _ fun z _ =>
        (posSemidef_one_sub_bb84Proj θ z).kronecker
          ((A.posSemidef _).kronecker (B.posSemidef _))
    have hterm (a b : LossyOutcome) :
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ (A.effect a ⊗ₖ B.effect b)).PosSemidef :=
      Matrix.PosSemidef.one.kronecker ((A.posSemidef a).kronecker (B.posSemidef b))
    exact (((((hbit.add (hterm _ _)).add (hterm _ _)).add (hterm _ _)).add
      (hterm _ _)).add (hterm _ _)).add (hterm _ _)
  have htr := re_trace_mul_le_of_sub_posSemidef hle hρ.posSemidef
  rw [Matrix.one_mul, isDensityMatrix_re_trace_eq_one hρ, Matrix.add_mul, Matrix.trace_add,
    Complex.add_re] at htr
  exact htr

/-- `E_θ = 1 - C_θ - L_θ ≥ 0` on every density matrix. -/
theorem bb84ErrorProb_nonneg (θ : Bool)
    {ρ : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ} (hρ : IsDensityMatrix ρ)
    (A : POVM LossyOutcome ιA) (B : POVM LossyOutcome ιB) :
    0 ≤ bb84ErrorProb θ ρ A B := by
  unfold bb84ErrorProb
  linarith [bb84CorrectProb_add_lossProb_le_one θ hρ A B]

/-- **Theorem `thm:optimal_lossy_bb84_bound`** (`main.tex:625–697`): every tripartite density
matrix `ρ_{QAB}` and every collection of local three-outcome POVMs `{A^θ, B^θ}` satisfy
`C + L / √2 ≤ cos²(π/8)`. -/
theorem optimal_lossy_bb84_bound
    {ρ : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ} (hρ : IsDensityMatrix ρ)
    (A : Bool → POVM LossyOutcome ιA) (B : Bool → POVM LossyOutcome ιB) :
    bb84AvgCorrectProb ρ A B + bb84AvgLossProb ρ A B / Real.sqrt 2 ≤
      Real.cos (Real.pi / 8) ^ 2 := by
  have h := arbitrary_overlap_lossy_moe_bound
    (bb84Ket false) (bb84Ket true) (bb84Ket_norm false) (bb84Ket_norm true)
    (by positivity) inv_sqrt_two_le_one
    (fun a b => le_of_eq (norm_inner_bb84Ket a b))
    hρ (fun θ => toOptionPOVM (A θ)) (fun θ => toOptionPOVM (B θ))
  rw [← cos_sq_pi_div_eight] at h
  have hC : (genCorrectProb (fun a => pureState (bb84Ket false a)) ρ
        (toOptionPOVM (A false)) (toOptionPOVM (B false)) +
      genCorrectProb (fun b => pureState (bb84Ket true b)) ρ
        (toOptionPOVM (A true)) (toOptionPOVM (B true))) / 2 =
      bb84AvgCorrectProb ρ A B := by
    simp only [genCorrectProb, genCorrectOp, bb84AvgCorrectProb, bb84CorrectProb, bb84CorrectOp,
      toOptionPOVM, bb84Proj_eq_pureState, LossyOutcome.equivOptionBool_symm_some]
  have hL : (genLossProb ρ (toOptionPOVM (A false)) (toOptionPOVM (B false)) +
      genLossProb ρ (toOptionPOVM (A true)) (toOptionPOVM (B true))) / 2 =
      bb84AvgLossProb ρ A B := by
    simp only [genLossProb, genLossOp, bb84AvgLossProb, bb84LossProb, bb84LossOp,
      toOptionPOVM, LossyOutcome.equivOptionBool_symm_none]
  rw [hC, hL, ← div_eq_inv_mul] at h
  exact h

/-- Embed a two-outcome POVM into a three-outcome `LossyOutcome` POVM with zero loss effect. -/
private noncomputable def embedNonlossyPOVM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM Bool ι) : POVM LossyOutcome ι where
  effect
    | .bit b => M.effect b
    | .loss => 0
  posSemidef
    | .bit b => M.posSemidef b
    | .loss => Matrix.PosSemidef.zero
  sum_effect := by
    rw [LossyOutcome.sum_univ_bit_add_loss, add_zero]
    exact M.sum_effect

/-- **Proposition (non-lossy BB84 MoE bound)** (`main.tex:569–609`): in the non-lossy (`L = 0`)
BB84 monogamy-of-entanglement game with two-outcome local POVMs `A^θ, B^θ`, the average winning
probability satisfies `C ≤ cos²(π/8)`. -/
theorem nonlossy_bb84_moe_bound
    {ρ : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ} (hρ : IsDensityMatrix ρ)
    (A : Bool → POVM Bool ιA) (B : Bool → POVM Bool ιB) :
    ((∑ z : Bool, bb84Proj false z ⊗ₖ ((A false).effect z ⊗ₖ (B false).effect z) * ρ).trace.re +
     (∑ z : Bool, bb84Proj true z ⊗ₖ ((A true).effect z ⊗ₖ (B true).effect z) * ρ).trace.re) / 2 ≤
      Real.cos (Real.pi / 8) ^ 2 := by
  have h := optimal_lossy_bb84_bound hρ
    (fun θ => embedNonlossyPOVM (A θ)) (fun θ => embedNonlossyPOVM (B θ))
  have hL : bb84AvgLossProb ρ
      (fun θ => embedNonlossyPOVM (A θ)) (fun θ => embedNonlossyPOVM (B θ)) = 0 := by
    simp [bb84AvgLossProb, bb84LossProb, bb84LossOp, embedNonlossyPOVM]
  have hC : bb84AvgCorrectProb ρ
      (fun θ => embedNonlossyPOVM (A θ)) (fun θ => embedNonlossyPOVM (B θ)) =
      ((∑ z : Bool, bb84Proj false z ⊗ₖ ((A false).effect z ⊗ₖ (B false).effect z) * ρ).trace.re +
       (∑ z : Bool, bb84Proj true z ⊗ₖ ((A true).effect z ⊗ₖ (B true).effect z) * ρ).trace.re) /
        2 := by
    simp only [bb84AvgCorrectProb, bb84CorrectProb, bb84CorrectOp, embedNonlossyPOVM,
      Finset.sum_mul]
  rw [hL, zero_div, add_zero, hC] at h
  exact h

/-! ### Optimality / achievability of the lossy BB84 bound (`main.tex:699–716`) -/

/-- Classical flag indexing the six branches of the optimal lossy BB84 MoE strategy:
`none` = Breidbart measurement (with outcome `c : Bool`), `some th` = basis-guess measurement
in basis `th` (with outcome `c : Bool`). -/
abbrev OptimalFlag : Type := Option Bool × Bool

private noncomputable def optWeight (p : ℝ) : OptimalFlag → ℝ
  | (none, _) => p / 2
  | (some _, _) => (1 - p) / 4

private noncomputable def optQubitState : OptimalFlag → Matrix Bool Bool ℂ
  | (none, c) => pureState (breidbartKet c)
  | (some th, c) => bb84Proj th c

private def optResponse (θ : Bool) : OptimalFlag → LossyOutcome
  | (none, c) => .bit c
  | (some th, c) => if th = θ then .bit c else .loss

private noncomputable def optState (p : ℝ) :
    Matrix (Bool × (OptimalFlag × OptimalFlag)) (Bool × (OptimalFlag × OptimalFlag)) ℂ :=
  ∑ f : OptimalFlag, ((optWeight p f : ℝ) : ℂ) •
    (optQubitState f ⊗ₖ (Matrix.single f f (1 : ℂ) ⊗ₖ Matrix.single f f (1 : ℂ)))

private theorem posSemidef_single_one {ι : Type*} [Finite ι] [DecidableEq ι] (f : ι) :
    (Matrix.single f f (1 : ℂ)).PosSemidef := by
  have := Fintype.ofFinite ι
  have h : Matrix.single f f (1 : ℂ) =
      (Matrix.single f f (1 : ℂ))ᴴ * Matrix.single f f (1 : ℂ) := by
    rw [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, one_mul]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private noncomputable def optPOVM (θ : Bool) : POVM LossyOutcome OptimalFlag where
  effect o := ∑ f : OptimalFlag, if optResponse θ f = o then Matrix.single f f (1 : ℂ) else 0
  posSemidef o := by
    refine Matrix.posSemidef_sum _ fun f _ => ?_
    split_ifs
    · exact posSemidef_single_one f
    · exact Matrix.PosSemidef.zero
  sum_effect := by
    rw [Finset.sum_comm]
    have hinner (f : OptimalFlag) :
        (∑ o : LossyOutcome, if optResponse θ f = o then Matrix.single f f (1 : ℂ) else 0) =
          Matrix.single f f (1 : ℂ) := by
      rw [Finset.sum_eq_single (optResponse θ f)]
      · simp
      · intro o _ ho; simp [Ne.symm ho]
      · simp
    simp_rw [hinner]
    simpa only [POVM.basis_effect] using (POVM.basis (ι := OptimalFlag)).sum_effect

private theorem optState_isDensityMatrix {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsDensityMatrix (optState p) where
  posSemidef := by
    refine Matrix.posSemidef_sum _ fun f _ => ?_
    have hw : 0 ≤ optWeight p f := by
      rcases f with ⟨_ | _, _⟩ <;> simp only [optWeight] <;> linarith
    have hq : (optQubitState f).PosSemidef := by
      rcases f with ⟨_ | _, c⟩
      · exact posSemidef_pureState (breidbartKet c)
      · exact bb84Proj_posSemidef _ c
    have hs : (Matrix.single f f (1 : ℂ)).PosSemidef := posSemidef_single_one f
    exact posSemidef_ofReal_smul (hq.kronecker (hs.kronecker hs)) hw
  trace_eq_one := by
    dsimp only [optState]
    rw [Matrix.trace_sum]
    have hterm (f : OptimalFlag) :
        (((optWeight p f : ℝ) : ℂ) •
          (optQubitState f ⊗ₖ (Matrix.single f f (1 : ℂ) ⊗ₖ Matrix.single f f (1 : ℂ)))).trace =
        (optWeight p f : ℂ) := by
      rw [Matrix.trace_smul, Matrix.trace_kronecker, Matrix.trace_kronecker]
      have hq : (optQubitState f).trace = 1 := by
        rcases f with ⟨_ | _, c⟩
        · exact (isDensityMatrix_pureState (breidbartKet_norm c)).trace_eq_one
        · exact (bb84Proj_isDensityMatrix _ c).trace_eq_one
      have hs : (Matrix.single f f (1 : ℂ)).trace = 1 := by
        simp [Matrix.trace, Matrix.single]
      rw [hq, hs, mul_one, mul_one, smul_eq_mul, mul_one]
    simp_rw [hterm, ← Complex.ofReal_sum]
    have hsum : ∑ f : OptimalFlag, optWeight p f = 1 := by
      rw [Fintype.sum_prod_type, Fintype.sum_option]
      simp only [Fintype.sum_bool, optWeight]
      ring
    rw [hsum, Complex.ofReal_one]

private theorem re_trace_optState_effect (p : ℝ) (θ : Bool)
    (Q : Matrix Bool Bool ℂ) (o : LossyOutcome) :
    ((Q ⊗ₖ ((optPOVM θ).effect o ⊗ₖ (optPOVM θ).effect o)) * optState p).trace.re =
      ∑ f : OptimalFlag,
        if optResponse θ f = o then optWeight p f * (Q * optQubitState f).trace.re else 0 := by
  dsimp only [optState]
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Matrix.trace_kronecker]
  have hsingle (f : OptimalFlag) :
      ((optPOVM θ).effect o * Matrix.single f f (1 : ℂ)).trace =
        if optResponse θ f = o then 1 else 0 := by
    dsimp only [optPOVM]
    rw [Finset.sum_mul, Matrix.trace_sum]
    rw [Finset.sum_eq_single f]
    · split_ifs with h
      · rw [Matrix.trace_single_mul, one_smul, Matrix.single_apply_same]
      · simp
    · intro g _ hg
      split_ifs
      · rw [Matrix.trace_single_mul, one_smul]
        simp [Matrix.single, hg.symm]
      · simp
    · simp
  rw [hsingle f]
  split_ifs with h
  · simp [mul_one, Complex.mul_re]
  · simp

/-- **Optimality of Theorem `thm:optimal_lossy_bb84_bound`** (`main.tex:699–716`): for every
`p ∈ [0, 1]` (covering every loss `L = (1 - p)/2 ∈ [0, 1/2]`), there exists a tripartite density
matrix `ρ` and local three-outcome POVMs achieving `C = p cos²(π/8) + (1 - p)/2`,
`L = (1 - p)/2`, and saturating `C + L / √2 = cos²(π/8)`. -/
theorem exists_optimal_lossy_bb84_strategy {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ (ρ : Matrix (Bool × (OptimalFlag × OptimalFlag)) (Bool × (OptimalFlag × OptimalFlag)) ℂ)
      (A B : Bool → POVM LossyOutcome OptimalFlag),
      IsDensityMatrix ρ ∧
      bb84AvgCorrectProb ρ A B = p * Real.cos (Real.pi / 8) ^ 2 + (1 - p) / 2 ∧
      bb84AvgLossProb ρ A B = (1 - p) / 2 ∧
      bb84AvgCorrectProb ρ A B + bb84AvgLossProb ρ A B / Real.sqrt 2 =
        Real.cos (Real.pi / 8) ^ 2 := by
  have hC (θ : Bool) : bb84CorrectProb θ (optState p) (optPOVM θ) (optPOVM θ) =
      p * Real.cos (Real.pi / 8) ^ 2 + (1 - p) / 2 := by
    dsimp only [bb84CorrectProb, bb84CorrectOp]
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    simp_rw [re_trace_optState_effect]
    rw [Fintype.sum_bool]
    cases θ <;>
      simp only [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool, optResponse,
        optWeight, optQubitState, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        LossyOutcome.bit.injEq, reduceCtorEq, re_trace_bb84Proj_mul_breidbart,
        re_trace_bb84Proj_mul_self, bb84CosSq_eq] <;>
      ring
  have hL (θ : Bool) : bb84LossProb (optState p) (optPOVM θ) (optPOVM θ) = (1 - p) / 2 := by
    dsimp only [bb84LossProb, bb84LossOp]
    rw [re_trace_optState_effect]
    have htr (f : OptimalFlag) : ((1 : Matrix Bool Bool ℂ) * optQubitState f).trace.re = 1 := by
      rw [Matrix.one_mul]
      rcases f with ⟨_ | _, c⟩
      · exact isDensityMatrix_re_trace_eq_one (isDensityMatrix_pureState (breidbartKet_norm c))
      · exact isDensityMatrix_re_trace_eq_one (bb84Proj_isDensityMatrix _ c)
    simp only [htr, mul_one, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool,
      optResponse, optWeight]
    cases θ <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, reduceCtorEq] <;>
      ring
  have hCavg : bb84AvgCorrectProb (optState p) optPOVM optPOVM =
      p * Real.cos (Real.pi / 8) ^ 2 + (1 - p) / 2 := by
    dsimp only [bb84AvgCorrectProb]
    rw [hC false, hC true]
    ring
  have hLavg : bb84AvgLossProb (optState p) optPOVM optPOVM = (1 - p) / 2 := by
    dsimp only [bb84AvgLossProb]
    rw [hL false, hL true]
    ring
  refine ⟨optState p, optPOVM, optPOVM, optState_isDensityMatrix hp0 hp1, hCavg, hLavg, ?_⟩
  rw [hCavg, hLavg, cos_sq_pi_div_eight, inv_eq_one_div]
  ring

/-! ### The loss-weighted error functional `Z^i` and `Z^i_opt` (`main.tex:935–972`) -/

/-- The combined loss-and-error cost `Z^i(σ, A, B) = E^i(σ, A, B) + 2 sin²(π/8) · L^i(σ, A, B)`
(`main.tex:937`). -/
noncomputable def zVal (θ : Bool)
    (σ : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ)
    (A : POVM LossyOutcome ιA) (B : POVM LossyOutcome ιB) : ℝ :=
  bb84ErrorProb θ σ A B + 2 * bb84SinSq * bb84LossProb σ A B

/-- `Z^i(σ, A, B) = E^i(σ, A, B) + 2s L(σ, A, B)`. -/
theorem zVal_eq_error_add (θ : Bool)
    (σ : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ)
    (A : POVM LossyOutcome ιA) (B : POVM LossyOutcome ιB) :
    zVal θ σ A B = bb84ErrorProb θ σ A B + 2 * bb84SinSq * bb84LossProb σ A B := by rfl

/-- Affinity of `zVal` under finite mixtures `∑ k, w k • σ k` with `∑ k, w k = 1`
(`main.tex:988–999`). -/
theorem zVal_sum_smul {κ : Type*} [Fintype κ] (θ : Bool)
    (w : κ → ℝ) (hw : ∑ k : κ, w k = 1)
    (σ : κ → Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ)
    (A : POVM LossyOutcome ιA) (B : POVM LossyOutcome ιB) :
    zVal θ (∑ k : κ, ((w k : ℝ) : ℂ) • σ k) A B = ∑ k : κ, w k * zVal θ (σ k) A B := by
  have hlin (O : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ) :
      (O * ∑ k : κ, ((w k : ℝ) : ℂ) • σ k).trace.re =
        ∑ k : κ, w k * (O * σ k).trace.re := by
    simp_rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  dsimp only [zVal, bb84ErrorProb, bb84CorrectProb, bb84LossProb]
  rw [hlin, hlin]
  calc (1 - ∑ k : κ, w k * (bb84CorrectOp θ A B * σ k).trace.re -
          ∑ k : κ, w k * (bb84LossOp A B * σ k).trace.re) +
        2 * bb84SinSq * ∑ k : κ, w k * (bb84LossOp A B * σ k).trace.re
      = (∑ k : κ, w k * 1) - (∑ k : κ, w k * (bb84CorrectOp θ A B * σ k).trace.re) -
        (∑ k : κ, w k * (bb84LossOp A B * σ k).trace.re) +
        2 * bb84SinSq * ∑ k : κ, w k * (bb84LossOp A B * σ k).trace.re := by
          simp only [mul_one, hw]
    _ = ∑ k : κ, w k *
          ((1 - (bb84CorrectOp θ A B * σ k).trace.re - (bb84LossOp A B * σ k).trace.re) +
            2 * bb84SinSq * (bb84LossOp A B * σ k).trace.re) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring

/-- `Z^i(σ, A, B) ≥ 0` for every density matrix `σ` and local POVMs `A, B`. -/
theorem zVal_nonneg (θ : Bool)
    {σ : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ} (hσ : IsDensityMatrix σ)
    (A : POVM LossyOutcome ιA) (B : POVM LossyOutcome ιB) :
    0 ≤ zVal θ σ A B := by
  unfold zVal
  have hE := bb84ErrorProb_nonneg θ hσ A B
  have hL := bb84LossProb_nonneg hσ.posSemidef A B
  have hs := two_mul_bb84SinSq_pos
  nlinarith

/-- Always outputting `⊥` achieves `Z^i(σ, ⊥, ⊥) = 2 sin²(π/8)` (`main.tex:971`). -/
theorem zVal_const_loss (θ : Bool)
    {σ : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ} (hσ : IsDensityMatrix σ) :
    zVal θ σ (POVM.const .loss) (POVM.const .loss) = 2 * bb84SinSq := by
  have hC : bb84CorrectProb θ σ (POVM.const .loss) (POVM.const .loss) = 0 := by
    simp [bb84CorrectProb, bb84CorrectOp, POVM.const]
  have hL : bb84LossProb σ (POVM.const .loss) (POVM.const .loss) = 1 := by
    simp [bb84LossProb, bb84LossOp, POVM.const, isDensityMatrix_re_trace_eq_one hσ]
  unfold zVal bb84ErrorProb
  rw [hC, hL]
  ring

/-- **Monogamy bound in `Z^i` form** (`main.tex:939`): for every density matrix `σ` and any local
strategies `(A⁰, B⁰)` and `(A¹, B¹)`, `2 sin²(π/8) ≤ Z⁰(σ, A⁰, B⁰) + Z¹(σ, A¹, B¹)`. -/
theorem two_mul_bb84SinSq_le_zVal_add
    {σ : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ} (hσ : IsDensityMatrix σ)
    (A₀ : POVM LossyOutcome ιA) (B₀ : POVM LossyOutcome ιB)
    (A₁ : POVM LossyOutcome ιA) (B₁ : POVM LossyOutcome ιB) :
    2 * bb84SinSq ≤ zVal false σ A₀ B₀ + zVal true σ A₁ B₁ := by
  let A : Bool → POVM LossyOutcome ιA := fun b => if b then A₁ else A₀
  let B : Bool → POVM LossyOutcome ιB := fun b => if b then B₁ else B₀
  have h := optimal_lossy_bb84_bound hσ A B
  dsimp only [bb84AvgCorrectProb, bb84AvgLossProb, A, B] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  have hcos : Real.cos (Real.pi / 8) ^ 2 = 1 - bb84SinSq := by
    rw [← bb84CosSq_eq]
    exact bb84CosSq_eq_one_sub_bb84SinSq
  have hinv : (Real.sqrt 2)⁻¹ = 1 - 2 * bb84SinSq := inv_sqrt_two_eq_one_sub_two_mul_bb84SinSq
  rw [hcos, div_eq_mul_inv _ (Real.sqrt 2), hinv] at h
  unfold zVal bb84ErrorProb
  linarith

/-- The optimal local strategy cost `Z^i_opt(σ) = inf_{A, B} Z^i(σ, A, B)` (`main.tex:949`). -/
noncomputable def zOpt (θ : Bool)
    (σ : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ) : ℝ :=
  sInf { r : ℝ | ∃ (A : POVM LossyOutcome ιA) (B : POVM LossyOutcome ιB), zVal θ σ A B = r }

private theorem zOpt_set_nonempty (θ : Bool)
    (σ : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ) :
    ({ r : ℝ | ∃ (A : POVM LossyOutcome ιA) (B : POVM LossyOutcome ιB),
        zVal θ σ A B = r }).Nonempty :=
  ⟨_, POVM.const .loss, POVM.const .loss, rfl⟩

private theorem zOpt_set_bddBelow (θ : Bool)
    {σ : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ} (hσ : IsDensityMatrix σ) :
    BddBelow { r : ℝ | ∃ (A : POVM LossyOutcome ιA) (B : POVM LossyOutcome ιB),
      zVal θ σ A B = r } :=
  ⟨0, by rintro r ⟨A, B, rfl⟩; exact zVal_nonneg θ hσ A B⟩

/-- `0 ≤ Z^i_opt(σ)` for every density matrix `σ`. -/
theorem zOpt_nonneg (θ : Bool)
    {σ : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ} (hσ : IsDensityMatrix σ) :
    0 ≤ zOpt θ σ :=
  le_csInf (zOpt_set_nonempty θ σ) (by rintro r ⟨A, B, rfl⟩; exact zVal_nonneg θ hσ A B)

/-- `Z^i_opt(σ) ≤ Z^i(σ, A, B)` for every local strategy `(A, B)` (`main.tex:959`). -/
theorem zOpt_le_zVal (θ : Bool)
    {σ : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ} (hσ : IsDensityMatrix σ)
    (A : POVM LossyOutcome ιA) (B : POVM LossyOutcome ιB) :
    zOpt θ σ ≤ zVal θ σ A B :=
  csInf_le (zOpt_set_bddBelow θ hσ) ⟨A, B, rfl⟩

/-- `Z^i_opt(σ) ≤ 2 sin²(π/8)` by comparing to the always-loss strategy (`main.tex:971`). -/
theorem zOpt_le_two_mul_bb84SinSq (θ : Bool)
    {σ : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ} (hσ : IsDensityMatrix σ) :
    zOpt θ σ ≤ 2 * bb84SinSq :=
  (zOpt_le_zVal θ hσ (POVM.const .loss) (POVM.const .loss)).trans_eq (zVal_const_loss θ hσ)

/-- **Optimal-cost monogamy bound** (`main.tex:955`): `2 sin²(π/8) ≤ Z⁰_opt(σ) + Z¹_opt(σ)`. -/
theorem two_mul_bb84SinSq_le_zOpt_add
    {σ : Matrix (Bool × (ιA × ιB)) (Bool × (ιA × ιB)) ℂ} (hσ : IsDensityMatrix σ) :
    2 * bb84SinSq ≤ zOpt false σ + zOpt true σ := by
  have h1 : ∀ (A₁ : POVM LossyOutcome ιA) (B₁ : POVM LossyOutcome ιB),
      2 * bb84SinSq - zVal true σ A₁ B₁ ≤ zOpt false σ := fun A₁ B₁ => by
    refine le_csInf (zOpt_set_nonempty false σ) ?_
    rintro r ⟨A₀, B₀, rfl⟩
    linarith [two_mul_bb84SinSq_le_zVal_add hσ A₀ B₀ A₁ B₁]
  have h2 : 2 * bb84SinSq - zOpt false σ ≤ zOpt true σ := by
    refine le_csInf (zOpt_set_nonempty true σ) ?_
    rintro r ⟨A₁, B₁, rfl⟩
    linarith [h1 A₁ B₁]
  linarith

end BB84MoE

end Papers.arxiv_2608_16495
