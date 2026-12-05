module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincenzo Citro, Davide Palitta, "Residual
   Recombination Methods as Anderson-like Acceleration: An Algebraic Interpretation of
   BoostConv", arXiv:2603.20749 (v2), https://arxiv.org/abs/2603.20749. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20749.Defs

/-!
# Moore–Penrose and Generalized Broyden Reformulations of BoostConv

This module formalizes the Moore–Penrose and generalized Broyden reformulations in Section 3
(`sec:broyden`) of `arXiv:2603.20749v2`:

1. **Moore–Penrose & Broyden-type reformulation (`eq:fixedpoint_boostconv1`, `eq:def2W`,
   `eq:def2V`, `eq:fixedpoint_boostconv2`, `main.tex:417--459`)**:
   - `boostConv_xi_eq_add_pinv` and `boostConv_step_eq_fixedpoint1`:
     `ξ_k = r_k + W_k V_k† r_k` and
     `x_{k+1} = x_k + B (I + W_k V_k†) r_k = x_k - B (I + W_k V_k†) F(x_k)`.
   - `boostConvRun_V_eq_deltaF` and `boostConvRun_W_eq_ofCols`: inductive column characterization of
     `V_k` and `W_k` for `N > 0` and `k ≥ 1`.
   - `mul_boostConvRun_W` and `boostConv_step_eq_broyden`: fundamental secant relation
     `B W_k = ΔX_k - B ΔF_k` and Broyden-form update
     `x_{k+1} = x_k - B F(x_k) - (ΔX_k - B ΔF_k) ΔF_k† F(x_k)`.
2. **Generalized Broyden's method of the second kind (`main.tex:461--477`)**:
   - `broydenUpdate`: `B + (ΔX - B ΔF) ΔF†`.
   - `broydenUpdate_mul_right_of_injective`, `broydenUpdate_sub_mulVec_of_transpose_mulVec_eq_zero`,
     and `broydenUpdate_unique_of_injective`: multisecant condition `G ΔF = ΔX`, no-change
     condition `(G - B) q = 0` for `q ⊥ Range(ΔF)`, and uniqueness for full-column-rank `ΔF`.
   - `frobNorm_broydenUpdate_pythagoras`, `frobNorm_broydenUpdate_sub_le`, and
     `frobNorm_broydenUpdate_sub_eq_iff`: Frobenius Pythagoras identity and unique minimum-norm
     property `argmin_{G ΔF = ΔX} ‖G - B‖_F`.
   - `boostConv_step_eq_multisecant_of_isUnit`:
     `B`-independence when `ΔF` is square and nonsingular.
-/

public section

namespace Papers.arxiv_2603_20749

open Matrix
open scoped ComplexOrder InnerProductSpace

private lemma toEuclideanLin_add_apply {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    (A + B).toEuclideanLin v = A.toEuclideanLin v + B.toEuclideanLin v := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma toEuclideanLin_sub_apply {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    (A - B).toEuclideanLin v = A.toEuclideanLin v - B.toEuclideanLin v := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma toEuclideanLin_smul_apply {n m : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    (c • A).toEuclideanLin v = c • A.toEuclideanLin v := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma toEuclideanLin_mul_apply {l n m : ℕ} (A : Matrix (Fin l) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec_mulVec]

private lemma toEuclideanLin_one_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [Matrix.toEuclideanLin]

private lemma toEuclideanLin_zero_apply {n m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    (0 : Matrix (Fin n) (Fin m) ℝ).toEuclideanLin v = 0 := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [Matrix.toEuclideanLin]

/-! ### 1. Moore–Penrose and Broyden-form reformulations
(`eq:fixedpoint_boostconv1`--`eq:fixedpoint_boostconv2`) -/

section PlainReformulation

private lemma boostConvStep_eq_of_zero {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (s : BoostConvState n) :
    let xNext := s.x + B.toEuclideanLin s.xi
    boostConvStep F B 0 s =
      { step := s.step + 1
        colCount := 0
        x := xNext
        W := 0
        V := 0
        xi := residual F xNext } := by
  change (if (0 : ℕ) = 0 then _ else _) = _
  rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]

private lemma boostConvStep_eq_of_lt {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : N ≠ 0)
    {s : BoostConvState n} (hlt : s.colCount < N) :
    let xNext := s.x + B.toEuclideanLin s.xi
    let rCur := residual F s.x
    let rNext := residual F xNext
    let WNext := appendCol s.W (s.xi + rNext - rCur)
    let VNext := appendCol s.V (rCur - rNext)
    boostConvStep F B N s =
      { step := s.step + 1
        colCount := s.colCount + 1
        x := xNext
        W := WNext
        V := VNext
        xi := rNext + WNext.toEuclideanLin (VNext.pinv.toEuclideanLin rNext) } := by
  change (if N = 0 then _ else if s.colCount < N then _ else _) = _
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hN h),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt)]

private lemma boostConvStep_eq_of_not_lt {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : N ≠ 0)
    {s : BoostConvState n} (hlt : ¬ s.colCount < N) :
    let xNext := s.x + B.toEuclideanLin s.xi
    let rCur := residual F s.x
    let rNext := residual F xNext
    let WNext := appendCol (dropFirstCol s.W) (s.xi + rNext - rCur)
    let VNext := appendCol (dropFirstCol s.V) (rCur - rNext)
    boostConvStep F B N s =
      { step := s.step + 1
        colCount := (s.colCount - 1) + 1
        x := xNext
        W := WNext
        V := VNext
        xi := rNext + WNext.toEuclideanLin (VNext.pinv.toEuclideanLin rNext) } := by
  change (if N = 0 then _ else if s.colCount < N then _ else _) = _
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hN h),
    ite_eq_right_iff.mpr fun h ↦ False.elim (hlt h)]

/-- Recombined residual identity `ξ_k = r_k + W_k V_k† r_k` (`main.tex:422`), holding at every
step `k ≥ 0` (including `k = 0`, where `W₀ = 0` and `V₀ = 0`). -/
theorem boostConv_xi_eq_add_pinv {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let s := boostConvRun F B N x₀ k
    let r := residual F s.x
    s.xi = r + s.W.toEuclideanLin (s.V.pinv.toEuclideanLin r) := by
  cases k with
  | zero =>
    change residual F x₀ =
      residual F x₀ +
        (0 : Matrix (Fin n) (Fin 0) ℝ).toEuclideanLin
          ((0 : Matrix (Fin n) (Fin 0) ℝ).pinv.toEuclideanLin (residual F x₀))
    rw [toEuclideanLin_zero_apply, add_zero]
  | succ k =>
    change let s := boostConvStep F B N (boostConvRun F B N x₀ k)
      let r := residual F s.x
      s.xi = r + s.W.toEuclideanLin (s.V.pinv.toEuclideanLin r)
    rcases eq_or_ne N 0 with rfl | hN
    · rw [boostConvStep_eq_of_zero]
      dsimp only
      rw [toEuclideanLin_zero_apply, add_zero]
    · by_cases hlt : (boostConvRun F B N x₀ k).colCount < N
      · rw [boostConvStep_eq_of_lt F B hN hlt]
      · rw [boostConvStep_eq_of_not_lt F B hN hlt]

/-- First fixed-point reformulation `eq:fixedpoint_boostconv1` (`main.tex:426--428`):
`x_{k+1} = x_k + B (I + W_k V_k†) r_k = x_k - B (I + W_k V_k†) F(x_k)`. -/
theorem boostConv_step_eq_fixedpoint1 {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let s := boostConvRun F B N x₀ k
    let r := residual F s.x
    (boostConvRun F B N x₀ (k + 1)).x =
      s.x + (B * (1 + s.W * s.V.pinv)).toEuclideanLin r ∧
    (boostConvRun F B N x₀ (k + 1)).x =
      s.x - (B * (1 + s.W * s.V.pinv)).toEuclideanLin (F s.x) := by
  intro s r
  have hxi : s.xi = r + s.W.toEuclideanLin (s.V.pinv.toEuclideanLin r) :=
    boostConv_xi_eq_add_pinv F B N x₀ k
  have hmul :
      B.toEuclideanLin s.xi = (B * (1 + s.W * s.V.pinv)).toEuclideanLin r := by
    rw [hxi, map_add, Matrix.mul_add, Matrix.mul_one, toEuclideanLin_add_apply,
      ← Matrix.mul_assoc, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  have h1 : (boostConvRun F B N x₀ (k + 1)).x =
      s.x + (B * (1 + s.W * s.V.pinv)).toEuclideanLin r := by
    rw [boostConvRun_x_succ, hmul]
  refine ⟨h1, ?_⟩
  rw [h1]
  have hr : r = -F s.x := residual_def F s.x
  rw [hr, map_neg, sub_eq_add_neg]

private lemma boostConvStep_V_of_lt {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : 0 < N)
    {s : BoostConvState n} (hlt : s.colCount < N) :
    ∃ h : s.colCount + 1 = (boostConvStep F B N s).colCount,
      (boostConvStep F B N s).V =
        castCols h (appendCol s.V
          (residual F s.x - residual F (s.x + B.toEuclideanLin s.xi))) := by
  rw [boostConvStep_eq_of_lt F B hN.ne' hlt]
  exact ⟨rfl, (castCols_rfl _).symm⟩

private lemma boostConvStep_V_of_not_lt {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : 0 < N)
    {s : BoostConvState n} (hlt : ¬ s.colCount < N) :
    ∃ h : (s.colCount - 1) + 1 = (boostConvStep F B N s).colCount,
      (boostConvStep F B N s).V =
        castCols h (appendCol (dropFirstCol s.V)
          (residual F s.x - residual F (s.x + B.toEuclideanLin s.xi))) := by
  rw [boostConvStep_eq_of_not_lt F B hN.ne' hlt]
  exact ⟨rfl, (castCols_rfl _).symm⟩

private lemma boostConvStep_W_of_lt {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : 0 < N)
    {s : BoostConvState n} (hlt : s.colCount < N) :
    ∃ h : s.colCount + 1 = (boostConvStep F B N s).colCount,
      (boostConvStep F B N s).W =
        castCols h (appendCol s.W
          (s.xi + residual F (s.x + B.toEuclideanLin s.xi) - residual F s.x)) := by
  rw [boostConvStep_eq_of_lt F B hN.ne' hlt]
  exact ⟨rfl, (castCols_rfl _).symm⟩

private lemma boostConvStep_W_of_not_lt {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : 0 < N)
    {s : BoostConvState n} (hlt : ¬ s.colCount < N) :
    ∃ h : (s.colCount - 1) + 1 = (boostConvStep F B N s).colCount,
      (boostConvStep F B N s).W =
        castCols h (appendCol (dropFirstCol s.W)
          (s.xi + residual F (s.x + B.toEuclideanLin s.xi) - residual F s.x)) := by
  rw [boostConvStep_eq_of_not_lt F B hN.ne' hlt]
  exact ⟨rfl, (castCols_rfl _).symm⟩

private lemma castCols_eq_castCols_of_eq {n d₁ d₂ d₃ : ℕ} (h1 : d₁ = d₃) (h2 : d₂ = d₃)
    (A : Matrix (Fin n) (Fin d₁) ℝ) (B : Matrix (Fin n) (Fin d₂) ℝ)
    (h : castCols (h1.trans h2.symm) A = B) :
    castCols h1 A = castCols h2 B := by
  subst h1 h2 h
  simp

/-- Inductive column characterization of `V_k` (`eq:def2V`, `main.tex:441--443`):
for `N > 0` and `k ≥ 1`,
`V_k = ΔF_k = [F(x_{k - d + 1}) - F(x_{k - d}), ..., F(x_k) - F(x_{k - 1})]`
with `d = min N k`. -/
theorem boostConvRun_V_eq_deltaF {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : 0 < N)
    (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 1 ≤ k) :
    (boostConvRun F B N x₀ k).V =
      castCols (boostConvRun_colCount F B hN x₀ k).symm
        (deltaF F (fun j ↦ (boostConvRun F B N x₀ j).x) (k - min N k) (min N k)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨h1, hV1⟩ := boostConvStep_V_of_lt F B hN (s := boostConvInit F x₀)
      (by change (0 : ℕ) < N; exact hN)
    change (boostConvStep F B N (boostConvInit F x₀)).V = _
    rw [hV1]
    refine castCols_eq_castCols_of_eq h1 (boostConvRun_colCount F B hN x₀ 1).symm _ _ ?_
    ext i j
    have hj0 : j.1 = 0 := by omega
    have hjlast : Fin.cast (h1.trans (boostConvRun_colCount F B hN x₀ 1)).symm j =
        Fin.last (boostConvInit F x₀).colCount := by
      ext; exact hj0
    rw [castCols_apply, hjlast, appendCol_apply_last, deltaF_def, ofCols_apply]
    have hidx : 1 - min N 1 + j.1 = 0 := by omega
    rw [hidx]
    have hx0 : (boostConvRun F B N x₀ 0).x = x₀ := rfl
    have hx1 : (boostConvRun F B N x₀ 1).x = x₀ + B.toEuclideanLin (residual F x₀) := by
      rw [boostConvRun_x_succ]
      rfl
    rw [hx0, hx1]
    change (residual F x₀ - residual F (x₀ + B.toEuclideanLin (residual F x₀))).ofLp i =
      (F (x₀ + B.toEuclideanLin (residual F x₀)) - F x₀).ofLp i
    simp only [residual_def, WithLp.ofLp_sub, WithLp.ofLp_neg,
      Pi.sub_apply, Pi.neg_apply]
    ring
  | succ k hk ih =>
    set s := boostConvRun F B N x₀ k
    set x := fun m ↦ (boostConvRun F B N x₀ m).x
    have hscol : s.colCount = min N k := boostConvRun_colCount F B hN x₀ k
    have hxsucc : x (k + 1) = s.x + B.toEuclideanLin s.xi := boostConvRun_x_succ F B N x₀ k
    by_cases hlt : s.colCount < N
    · obtain ⟨h1, hV1⟩ := boostConvStep_V_of_lt F B hN hlt
      change (boostConvStep F B N s).V = _
      rw [hV1]
      refine castCols_eq_castCols_of_eq h1
        (boostConvRun_colCount F B hN x₀ (k + 1)).symm _ _ ?_
      ext i j
      rw [castCols_apply, deltaF_def, ofCols_apply]
      set idx := Fin.cast (h1.trans (boostConvRun_colCount F B hN x₀ (k + 1))).symm j
      have hidx_val : idx.1 = j.1 := rfl
      rcases Fin.lastCases (motive := fun idx' : Fin (s.colCount + 1) ↦
          appendCol s.V (residual F s.x - residual F (s.x + B.toEuclideanLin s.xi)) i idx' =
            (F (x (k + 1 - min N (k + 1) + idx'.1 + 1)) -
              F (x (k + 1 - min N (k + 1) + idx'.1))) i)
        (by
          rw [appendCol_apply_last, ← hxsucc]
          simp only [Fin.val_last]
          have hm : k + 1 - min N (k + 1) + s.colCount = k := by omega
          rw [hm]
          change (residual F (x k) - residual F (x (k + 1))) i =
            (F (x (k + 1)) - F (x k)) i
          simp only [residual_def, WithLp.ofLp_sub, WithLp.ofLp_neg, Pi.sub_apply, Pi.neg_apply]
          ring)
        (fun j' ↦ by
          rw [appendCol_apply_castSucc, ih, castCols_apply, deltaF_def, ofCols_apply]
          simp only [Fin.val_cast, Fin.val_castSucc]
          have hm : k + 1 - min N (k + 1) + j'.1 = k - min N k + j'.1 := by omega
          rw [hm])
        idx with hres
      simpa [hidx_val] using hres
    · obtain ⟨h1, hV1⟩ := boostConvStep_V_of_not_lt F B hN hlt
      change (boostConvStep F B N s).V = _
      rw [hV1]
      refine castCols_eq_castCols_of_eq h1
        (boostConvRun_colCount F B hN x₀ (k + 1)).symm _ _ ?_
      ext i j
      rw [castCols_apply, deltaF_def, ofCols_apply]
      set idx := Fin.cast (h1.trans (boostConvRun_colCount F B hN x₀ (k + 1))).symm j
      have hidx_val : idx.1 = j.1 := rfl
      rcases Fin.lastCases (motive := fun idx' : Fin ((s.colCount - 1) + 1) ↦
          appendCol (dropFirstCol s.V)
            (residual F s.x - residual F (s.x + B.toEuclideanLin s.xi)) i idx' =
            (F (x (k + 1 - min N (k + 1) + idx'.1 + 1)) -
              F (x (k + 1 - min N (k + 1) + idx'.1))) i)
        (by
          rw [appendCol_apply_last, ← hxsucc]
          simp only [Fin.val_last]
          have hm : k + 1 - min N (k + 1) + (s.colCount - 1) = k := by omega
          rw [hm]
          change (residual F (x k) - residual F (x (k + 1))) i =
            (F (x (k + 1)) - F (x k)) i
          simp only [residual_def, WithLp.ofLp_sub, WithLp.ofLp_neg, Pi.sub_apply, Pi.neg_apply]
          ring)
        (fun j' ↦ by
          rw [appendCol_apply_castSucc, dropFirstCol_apply, ih, castCols_apply,
            deltaF_def, ofCols_apply]
          simp only [Fin.val_cast, Fin.val_castSucc]
          have hm : k + 1 - min N (k + 1) + j'.1 = k - min N k + (j'.1 + 1) := by omega
          rw [hm])
        idx with hres
      simpa [hidx_val] using hres

/-- Inductive column characterization of `W_k` (`eq:def2W`, `main.tex:434--438`):
for `N > 0` and `k ≥ 1`, column `j` of `W_k` is `ξ_{k - d + j} - r_{k - d + j} + r_{k - d + j + 1}`
with `d = min N k`. -/
theorem boostConvRun_W_eq_ofCols {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : 0 < N)
    (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 1 ≤ k) :
    (boostConvRun F B N x₀ k).W =
      castCols (boostConvRun_colCount F B hN x₀ k).symm
        (ofCols fun j : Fin (min N k) ↦
          (boostConvRun F B N x₀ (k - min N k + j.1)).xi -
            residual F ((boostConvRun F B N x₀ (k - min N k + j.1)).x) +
            residual F ((boostConvRun F B N x₀ (k - min N k + j.1 + 1)).x)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨h1, hW1⟩ := boostConvStep_W_of_lt F B hN (s := boostConvInit F x₀)
      (by change (0 : ℕ) < N; exact hN)
    change (boostConvStep F B N (boostConvInit F x₀)).W = _
    rw [hW1]
    refine castCols_eq_castCols_of_eq h1 (boostConvRun_colCount F B hN x₀ 1).symm _ _ ?_
    ext i j
    have hj0 : j.1 = 0 := by omega
    have hjlast : Fin.cast (h1.trans (boostConvRun_colCount F B hN x₀ 1)).symm j =
        Fin.last (boostConvInit F x₀).colCount := by
      ext; exact hj0
    rw [castCols_apply, hjlast, appendCol_apply_last, ofCols_apply]
    have hidx : 1 - min N 1 + j.1 = 0 := by omega
    rw [hidx]
    have hs0 : boostConvRun F B N x₀ 0 = boostConvInit F x₀ := rfl
    have hs1x : (boostConvRun F B N x₀ 1).x = x₀ + B.toEuclideanLin (residual F x₀) := by
      rw [boostConvRun_x_succ]
      rfl
    rw [hs0, hs1x]
    change (residual F x₀ + residual F (x₀ + B.toEuclideanLin (residual F x₀)) -
        residual F x₀).ofLp i =
      (residual F x₀ - residual F x₀ +
        residual F (x₀ + B.toEuclideanLin (residual F x₀))).ofLp i
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply]
    ring
  | succ k hk ih =>
    set s := fun m ↦ boostConvRun F B N x₀ m
    have hscol : (s k).colCount = min N k := boostConvRun_colCount F B hN x₀ k
    have hxsucc : (s (k + 1)).x = (s k).x + B.toEuclideanLin (s k).xi :=
      boostConvRun_x_succ F B N x₀ k
    by_cases hlt : (s k).colCount < N
    · obtain ⟨h1, hW1⟩ := boostConvStep_W_of_lt F B hN hlt
      change (boostConvStep F B N (s k)).W = _
      rw [hW1]
      refine castCols_eq_castCols_of_eq h1
        (boostConvRun_colCount F B hN x₀ (k + 1)).symm _ _ ?_
      ext i j
      rw [castCols_apply, ofCols_apply]
      set idx := Fin.cast (h1.trans (boostConvRun_colCount F B hN x₀ (k + 1))).symm j
      have hidx_val : idx.1 = j.1 := rfl
      rcases Fin.lastCases (motive := fun idx' : Fin ((s k).colCount + 1) ↦
          appendCol (s k).W
            ((s k).xi + residual F ((s k).x + B.toEuclideanLin (s k).xi) -
              residual F (s k).x) i idx' =
            ((s (k + 1 - min N (k + 1) + idx'.1)).xi -
              residual F ((s (k + 1 - min N (k + 1) + idx'.1)).x) +
              residual F ((s (k + 1 - min N (k + 1) + idx'.1 + 1)).x)) i)
        (by
          rw [appendCol_apply_last, ← hxsucc]
          simp only [Fin.val_last]
          have hm : k + 1 - min N (k + 1) + (s k).colCount = k := by omega
          rw [hm]
          exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) (by abel))
        (fun j' ↦ by
          rw [appendCol_apply_castSucc, ih, castCols_apply, ofCols_apply]
          simp only [Fin.val_cast, Fin.val_castSucc]
          have hm : k + 1 - min N (k + 1) + j'.1 = k - min N k + j'.1 := by omega
          rw [hm])
        idx with hres
      simpa [hidx_val] using hres
    · obtain ⟨h1, hW1⟩ := boostConvStep_W_of_not_lt F B hN hlt
      change (boostConvStep F B N (s k)).W = _
      rw [hW1]
      refine castCols_eq_castCols_of_eq h1
        (boostConvRun_colCount F B hN x₀ (k + 1)).symm _ _ ?_
      ext i j
      rw [castCols_apply, ofCols_apply]
      set idx := Fin.cast (h1.trans (boostConvRun_colCount F B hN x₀ (k + 1))).symm j
      have hidx_val : idx.1 = j.1 := rfl
      rcases Fin.lastCases (motive := fun idx' : Fin (((s k).colCount - 1) + 1) ↦
          appendCol (dropFirstCol (s k).W)
            ((s k).xi + residual F ((s k).x + B.toEuclideanLin (s k).xi) -
              residual F (s k).x) i idx' =
            ((s (k + 1 - min N (k + 1) + idx'.1)).xi -
              residual F ((s (k + 1 - min N (k + 1) + idx'.1)).x) +
              residual F ((s (k + 1 - min N (k + 1) + idx'.1 + 1)).x)) i)
        (by
          rw [appendCol_apply_last, ← hxsucc]
          simp only [Fin.val_last]
          have hm : k + 1 - min N (k + 1) + ((s k).colCount - 1) = k := by omega
          rw [hm]
          exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) (by abel))
        (fun j' ↦ by
          rw [appendCol_apply_castSucc, dropFirstCol_apply, ih, castCols_apply, ofCols_apply]
          simp only [Fin.val_cast, Fin.val_castSucc]
          have hm : k + 1 - min N (k + 1) + j'.1 = k - min N k + (j'.1 + 1) := by omega
          rw [hm])
        idx with hres
      simpa [hidx_val] using hres

/-- Fundamental secant relation `B W_k = ΔX_k - B ΔF_k` (`main.tex:445--453`). -/
theorem mul_boostConvRun_W {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : 0 < N)
    (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 1 ≤ k) :
    let x := fun j ↦ (boostConvRun F B N x₀ j).x
    let hcol := (boostConvRun_colCount F B hN x₀ k).symm
    B * (boostConvRun F B N x₀ k).W =
      castCols hcol
        (deltaX x (k - min N k) (min N k) - B * deltaF F x (k - min N k) (min N k)) := by
  intro x hcol
  rw [boostConvRun_W_eq_ofCols F B hN x₀ hk, mul_castCols]
  congr 1
  rw [mul_ofCols, deltaX_def, deltaF_def, mul_ofCols]
  ext i j
  simp only [ofCols_apply, Matrix.sub_apply]
  set m := k - min N k + j.1
  have hstep : B.toEuclideanLin (boostConvRun F B N x₀ m).xi = x (m + 1) - x m := by
    have hx := boostConvRun_x_succ F B N x₀ m
    change x (m + 1) = x m + B.toEuclideanLin (boostConvRun F B N x₀ m).xi at hx
    rw [hx]
    abel
  have hcol_eq :
      B.toEuclideanLin
          ((boostConvRun F B N x₀ m).xi - residual F (x m) + residual F (x (m + 1))) =
        (x (m + 1) - x m) - B.toEuclideanLin (F (x (m + 1)) - F (x m)) := by
    rw [map_add, map_sub, hstep, residual_def, residual_def, map_neg, map_neg, map_sub]
    abel
  exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hcol_eq

private lemma castCols_mul_castCols_pinv {m n d d' : ℕ} (h : d = d')
    (M : Matrix (Fin m) (Fin d) ℝ) (A : Matrix (Fin n) (Fin d) ℝ) :
    castCols h M * (castCols h A).pinv = M * A.pinv := by
  subst h
  simp

/-- Broyden-form update `eq:fixedpoint_boostconv2` (`main.tex:457--459`): for every `N > 0` and
`k ≥ 0`, `x_{k+1} = x_k - B F(x_k) - (ΔX_k - B ΔF_k) ΔF_k† F(x_k)` where
`ΔX_k = deltaX x (k - min N k) (min N k)` and `ΔF_k = deltaF F x (k - min N k) (min N k)`. -/
theorem boostConv_step_eq_broyden {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : 0 < N)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let x := fun j ↦ (boostConvRun F B N x₀ j).x
    let d := min N k
    let ΔX := deltaX x (k - d) d
    let ΔF := deltaF F x (k - d) d
    (boostConvRun F B N x₀ (k + 1)).x =
      x k - B.toEuclideanLin (F (x k)) -
        (ΔX - B * ΔF).toEuclideanLin (ΔF.pinv.toEuclideanLin (F (x k))) := by
  intro x d ΔX ΔF
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hd0 : d = 0 := Nat.min_eq_right (Nat.zero_le N)
    have hΔ0 : ΔX - B * ΔF = 0 := by
      ext i j
      exact Fin.elim0 (hd0 ▸ j)
    rw [boostConvRun_x_succ, boostConvRun_zero, hΔ0]
    change x₀ + B.toEuclideanLin (residual F x₀) =
      x₀ - B.toEuclideanLin (F x₀) -
        (0 : Matrix (Fin n) (Fin d) ℝ).toEuclideanLin (ΔF.pinv.toEuclideanLin (F x₀))
    rw [toEuclideanLin_zero_apply, sub_zero, residual_def, map_neg, sub_eq_add_neg]
  · obtain ⟨_, hfp⟩ := boostConv_step_eq_fixedpoint1 F B N x₀ k
    set s := boostConvRun F B N x₀ k
    have hcol : d = s.colCount := (boostConvRun_colCount F B hN x₀ k).symm
    have hBW : B * s.W = castCols hcol (ΔX - B * ΔF) := mul_boostConvRun_W F B hN x₀ hk
    have hV : s.V = castCols hcol ΔF := boostConvRun_V_eq_deltaF F B hN x₀ hk
    have hprod : B * s.W * s.V.pinv = (ΔX - B * ΔF) * ΔF.pinv := by
      rw [hBW, hV, castCols_mul_castCols_pinv]
    rw [hfp, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hprod,
      toEuclideanLin_add_apply, toEuclideanLin_mul_apply]
    change x k - (B.toEuclideanLin (F (x k)) +
        (ΔX - B * ΔF).toEuclideanLin (ΔF.pinv.toEuclideanLin (F (x k)))) =
      x k - B.toEuclideanLin (F (x k)) -
        (ΔX - B * ΔF).toEuclideanLin (ΔF.pinv.toEuclideanLin (F (x k)))
    abel

end PlainReformulation

/-! ### 2. Generalized Broyden's method of the second kind (`main.tex:461--477`) -/

section GeneralizedBroyden

/-- Generalized Broyden update of the second kind `B + (ΔX - B ΔF) ΔF†` (`main.tex:463`). -/
@[expose] noncomputable def broydenUpdate {n d : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (ΔX ΔF : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  B + (ΔX - B * ΔF) * ΔF.pinv

/-- Definitional unfolding of `broydenUpdate`. -/
theorem broydenUpdate_def {n d : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (ΔX ΔF : Matrix (Fin n) (Fin d) ℝ) :
    broydenUpdate B ΔX ΔF = B + (ΔX - B * ΔF) * ΔF.pinv := rfl

/-- Action of `(broydenUpdate B ΔX ΔF).toEuclideanLin` on a vector `v`. -/
theorem broydenUpdate_toEuclideanLin {n d : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (ΔX ΔF : Matrix (Fin n) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    (broydenUpdate B ΔX ΔF).toEuclideanLin v =
      B.toEuclideanLin v + (ΔX - B * ΔF).toEuclideanLin (ΔF.pinv.toEuclideanLin v) := by
  rw [broydenUpdate_def, toEuclideanLin_add_apply, toEuclideanLin_mul_apply]

/-- Restates `boostConv_step_eq_broyden` in terms of `broydenUpdate`. -/
theorem boostConv_step_eq_broydenUpdate {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : 0 < N)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let x := fun j ↦ (boostConvRun F B N x₀ j).x
    let d := min N k
    let ΔX := deltaX x (k - d) d
    let ΔF := deltaF F x (k - d) d
    (boostConvRun F B N x₀ (k + 1)).x =
      x k - (broydenUpdate B ΔX ΔF).toEuclideanLin (F (x k)) := by
  intro x d ΔX ΔF
  rw [boostConv_step_eq_broyden F B hN x₀ k, broydenUpdate_toEuclideanLin]
  abel

/-- Left inverse identity `ΔF† ΔF = I` when `ΔF` has injective `mulVec` (full column rank). -/
theorem pinv_mul_self_of_injective {n d : ℕ} {ΔF : Matrix (Fin n) (Fin d) ℝ}
    (hΔF : Function.Injective ΔF.mulVec) :
    ΔF.pinv * ΔF = 1 := by
  rw [Matrix.pinv_eq_of_mulVec_injective hΔF, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_assoc]
  have hunit : IsUnit (ΔFᵀ * ΔF) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective ΔF).mpr hΔF
  have hdet : IsUnit (ΔFᵀ * ΔF).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  exact Matrix.nonsing_inv_mul _ hdet

/-- Multisecant property `broydenUpdate B ΔX ΔF * ΔF = ΔX` whenever `ΔX * ΔF† * ΔF = ΔX`. -/
theorem broydenUpdate_mul_right_of_pinv_mul_self {n d : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {ΔX ΔF : Matrix (Fin n) (Fin d) ℝ} (hcompat : ΔX * ΔF.pinv * ΔF = ΔX) :
    broydenUpdate B ΔX ΔF * ΔF = ΔX := by
  rw [broydenUpdate_def]
  simp only [Matrix.add_mul, Matrix.sub_mul]
  rw [Matrix.mul_assoc B ΔF ΔF.pinv, Matrix.mul_assoc B (ΔF * ΔF.pinv) ΔF,
    Matrix.mul_pinv_mul_self, hcompat]
  abel

/-- Multisecant condition `G ΔF = ΔX` (`main.tex:464`) for full-column-rank `ΔF`. -/
theorem broydenUpdate_mul_right_of_injective {n d : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (ΔX : Matrix (Fin n) (Fin d) ℝ) {ΔF : Matrix (Fin n) (Fin d) ℝ}
    (hΔF : Function.Injective ΔF.mulVec) :
    broydenUpdate B ΔX ΔF * ΔF = ΔX := by
  refine broydenUpdate_mul_right_of_pinv_mul_self B ?_
  rw [Matrix.mul_assoc, pinv_mul_self_of_injective hΔF, Matrix.mul_one]

/-- Any vector `q` orthogonal to the column space of `ΔF` (`ΔFᵀ q = 0`) lies in `ker(ΔF†)`. -/
theorem pinv_mulVec_eq_zero_of_transpose_mulVec_eq_zero {n d : ℕ}
    {ΔF : Matrix (Fin n) (Fin d) ℝ} {q : Fin n → ℝ} (hq : ΔFᵀ *ᵥ q = 0) :
    ΔF.pinv *ᵥ q = 0 := by
  have hherm : (ΔF * ΔF.pinv)ᵀ = ΔF * ΔF.pinv := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_mul_pinv ΔF).eq
  have hfact : ΔF.pinv = (ΔF.pinv * ΔF.pinvᵀ) * ΔFᵀ := by
    calc ΔF.pinv = ΔF.pinv * ΔF * ΔF.pinv := (Matrix.pinv_mul_self_mul_pinv ΔF).symm
      _ = ΔF.pinv * (ΔF * ΔF.pinv) := Matrix.mul_assoc _ _ _
      _ = ΔF.pinv * (ΔF * ΔF.pinv)ᵀ := by rw [hherm]
      _ = ΔF.pinv * (ΔF.pinvᵀ * ΔFᵀ) := by rw [Matrix.transpose_mul]
      _ = (ΔF.pinv * ΔF.pinvᵀ) * ΔFᵀ := (Matrix.mul_assoc _ _ _).symm
  rw [hfact, ← Matrix.mulVec_mulVec, hq, Matrix.mulVec_zero]

/-- No-change condition `(G - B) q = 0` for all `q ⊥ Range(ΔF)` (`main.tex:468`). -/
theorem broydenUpdate_sub_mulVec_of_transpose_mulVec_eq_zero {n d : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (ΔX ΔF : Matrix (Fin n) (Fin d) ℝ)
    {q : Fin n → ℝ} (hq : ΔFᵀ *ᵥ q = 0) :
    (broydenUpdate B ΔX ΔF - B) *ᵥ q = 0 := by
  have hsub : broydenUpdate B ΔX ΔF - B = (ΔX - B * ΔF) * ΔF.pinv := by
    rw [broydenUpdate_def]
    abel
  rw [hsub, ← Matrix.mulVec_mulVec,
    pinv_mulVec_eq_zero_of_transpose_mulVec_eq_zero hq, Matrix.mulVec_zero]

/-- Uniqueness of `broydenUpdate B ΔX ΔF` (`main.tex:461--468`): for full-column-rank `ΔF`,
`B + (ΔX - B ΔF) ΔF†` is the unique matrix `G` satisfying both `G ΔF = ΔX` and
`(G - B) q = 0` for every `q` with `ΔFᵀ q = 0`. -/
theorem broydenUpdate_unique_of_injective {n d : ℕ}
    {B G : Matrix (Fin n) (Fin n) ℝ} {ΔX ΔF : Matrix (Fin n) (Fin d) ℝ}
    (hΔF : Function.Injective ΔF.mulVec)
    (hsec : G * ΔF = ΔX)
    (hnochange : ∀ q : Fin n → ℝ, ΔFᵀ *ᵥ q = 0 → (G - B) *ᵥ q = 0) :
    G = broydenUpdate B ΔX ΔF := by
  ext i j
  suffices hvec : ∀ v : Fin n → ℝ, G *ᵥ v = broydenUpdate B ΔX ΔF *ᵥ v by
    have hsingle := congrFun (hvec (Pi.single j 1)) i
    simpa [Matrix.mulVec_single, mul_one] using hsingle
  intro v
  set p : Fin n → ℝ := ΔF *ᵥ (ΔF.pinv *ᵥ v)
  set q : Fin n → ℝ := v - p
  have hv : v = p + q := (add_sub_cancel p v).symm
  have hq_orth : ΔFᵀ *ᵥ q = 0 := by
    dsimp [q, p]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    have hnorm := Matrix.conjTranspose_mul_self_mulVec_pinv ΔF v
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hnorm
    rw [hnorm, sub_self]
  have hGq : G *ᵥ q = B *ᵥ q := by
    have h := hnochange q hq_orth
    rw [Matrix.sub_mulVec, sub_eq_zero] at h
    exact h
  have hBrq : broydenUpdate B ΔX ΔF *ᵥ q = B *ᵥ q := by
    have h := broydenUpdate_sub_mulVec_of_transpose_mulVec_eq_zero B ΔX ΔF hq_orth
    rw [Matrix.sub_mulVec, sub_eq_zero] at h
    exact h
  have hGp : G *ᵥ p = ΔX *ᵥ (ΔF.pinv *ᵥ v) := by
    dsimp [p]
    rw [Matrix.mulVec_mulVec, hsec]
  have hBrp : broydenUpdate B ΔX ΔF *ᵥ p = ΔX *ᵥ (ΔF.pinv *ᵥ v) := by
    dsimp [p]
    rw [Matrix.mulVec_mulVec, broydenUpdate_mul_right_of_injective B ΔX hΔF]
  rw [hv, Matrix.mulVec_add, Matrix.mulVec_add, hGp, hBrp, hGq, hBrq]

/-- Frobenius Pythagoras identity for any `G` satisfying `G * ΔF = ΔX`:
`‖broydenUpdate B ΔX ΔF - B‖_F² + ‖G - broydenUpdate B ΔX ΔF‖_F² = ‖G - B‖_F²`. -/
theorem frobNorm_broydenUpdate_pythagoras {n d : ℕ}
    (B G : Matrix (Fin n) (Fin n) ℝ) {ΔX ΔF : Matrix (Fin n) (Fin d) ℝ}
    (hsec : G * ΔF = ΔX) :
    (broydenUpdate B ΔX ΔF - B).frobNorm ^ 2 +
      (G - broydenUpdate B ΔX ΔF).frobNorm ^ 2 = (G - B).frobNorm ^ 2 := by
  set E := G - B
  set P := ΔF * ΔF.pinv
  have hBbr : broydenUpdate B ΔX ΔF - B = E * P := by
    rw [broydenUpdate_def]
    calc B + (ΔX - B * ΔF) * ΔF.pinv - B
        = (ΔX - B * ΔF) * ΔF.pinv := by abel
      _ = (G * ΔF - B * ΔF) * ΔF.pinv := by rw [hsec]
      _ = (G - B) * ΔF * ΔF.pinv := by rw [← Matrix.sub_mul]
      _ = E * P := Matrix.mul_assoc _ _ _
  have hGbr : G - broydenUpdate B ΔX ΔF = E * (1 - P) := by
    calc G - broydenUpdate B ΔX ΔF
        = (G - B) - (broydenUpdate B ΔX ΔF - B) := by abel
      _ = E - E * P := by rw [hBbr]
      _ = E * 1 - E * P := by rw [Matrix.mul_one]
      _ = E * (1 - P) := (Matrix.mul_sub _ _ _).symm
  have hPT : Pᵀ = P := by
    simpa [P, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_mul_pinv ΔF).eq
  have hPP : P * P = P := by
    dsimp [P]
    rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
  have htr1 : (Pᵀ * Eᵀ * E * P).trace = (Eᵀ * E * P).trace := by
    calc (Pᵀ * Eᵀ * E * P).trace
        = ((Pᵀ * Eᵀ * E) * P).trace := rfl
      _ = (P * (Pᵀ * Eᵀ * E)).trace := Matrix.trace_mul_comm _ _
      _ = ((P * P) * (Eᵀ * E)).trace := by
            rw [hPT]
            simp only [Matrix.mul_assoc]
      _ = (P * (Eᵀ * E)).trace := by rw [hPP]
      _ = (Eᵀ * E * P).trace := Matrix.trace_mul_comm _ _
  have htr2 : (Pᵀ * Eᵀ * E).trace = (Eᵀ * E * P).trace := by
    calc (Pᵀ * Eᵀ * E).trace
        = (P * (Eᵀ * E)).trace := by rw [hPT, Matrix.mul_assoc]
      _ = (Eᵀ * E * P).trace := Matrix.trace_mul_comm _ _
  rw [hBbr, hGbr, frobNorm_sq_eq_trace, frobNorm_sq_eq_trace, frobNorm_sq_eq_trace]
  have hexp :
      (E * (1 - P))ᵀ * (E * (1 - P)) =
        Eᵀ * E - Pᵀ * Eᵀ * E - Eᵀ * E * P + Pᵀ * Eᵀ * E * P := by
    calc (E * (1 - P))ᵀ * (E * (1 - P))
        = (1 - P)ᵀ * Eᵀ * (E * (1 - P)) := by rw [Matrix.transpose_mul]
      _ = (1 - Pᵀ) * Eᵀ * (E * (1 - P)) := by rw [Matrix.transpose_sub, Matrix.transpose_one]
      _ = (Eᵀ - Pᵀ * Eᵀ) * (E - E * P) := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
      _ = (Eᵀ - Pᵀ * Eᵀ) * E - (Eᵀ - Pᵀ * Eᵀ) * (E * P) := Matrix.mul_sub _ _ _
      _ = (Eᵀ * E - Pᵀ * Eᵀ * E) - ((Eᵀ * E) * P - (Pᵀ * Eᵀ * E) * P) := by
            rw [Matrix.sub_mul, Matrix.sub_mul]
            simp only [Matrix.mul_assoc]
      _ = Eᵀ * E - Pᵀ * Eᵀ * E - Eᵀ * E * P + Pᵀ * Eᵀ * E * P := by abel
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    ← Matrix.mul_assoc (E * P)ᵀ E P, Matrix.transpose_mul, htr1, htr2]
  ring

/-- Minimum Frobenius-norm property (`main.tex:471`): for every `G` satisfying `G * ΔF = ΔX`,
`‖broydenUpdate B ΔX ΔF - B‖_F ≤ ‖G - B‖_F`. -/
theorem frobNorm_broydenUpdate_sub_le {n d : ℕ}
    (B G : Matrix (Fin n) (Fin n) ℝ) {ΔX ΔF : Matrix (Fin n) (Fin d) ℝ}
    (hsec : G * ΔF = ΔX) :
    (broydenUpdate B ΔX ΔF - B).frobNorm ≤ (G - B).frobNorm := by
  refine (sq_le_sq₀ (PaperLib.Matrix.frobNorm_nonneg _) (PaperLib.Matrix.frobNorm_nonneg _)).mp ?_
  have hpyth := frobNorm_broydenUpdate_pythagoras B G hsec
  linarith [sq_nonneg ((G - broydenUpdate B ΔX ΔF).frobNorm)]

/-- Uniqueness of the Frobenius-norm minimizer (`main.tex:471`): when `G * ΔF = ΔX`, equality
`‖broydenUpdate B ΔX ΔF - B‖_F = ‖G - B‖_F` holds if and only if `G = broydenUpdate B ΔX ΔF`. -/
theorem frobNorm_broydenUpdate_sub_eq_iff {n d : ℕ}
    (B G : Matrix (Fin n) (Fin n) ℝ) {ΔX ΔF : Matrix (Fin n) (Fin d) ℝ}
    (hsec : G * ΔF = ΔX) :
    (broydenUpdate B ΔX ΔF - B).frobNorm = (G - B).frobNorm ↔
      G = broydenUpdate B ΔX ΔF := by
  constructor
  · intro heq
    have hpyth := frobNorm_broydenUpdate_pythagoras B G hsec
    have hsq0 : (G - broydenUpdate B ΔX ΔF).frobNorm ^ 2 = 0 := by
      rw [heq] at hpyth
      linarith
    rw [PaperLib.Matrix.frobNorm_sq_eq_sum_sq] at hsq0
    have hzero : G - broydenUpdate B ΔX ΔF = 0 := by
      ext i j
      have hi : (∑ j' : Fin n, (G - broydenUpdate B ΔX ΔF) i j' ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          sq_nonneg _).mp hsq0 i (Finset.mem_univ i)
      have hij : (G - broydenUpdate B ΔX ΔF) i j ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hij
    exact sub_eq_zero.mp hzero
  · intro hG
    rw [hG]

/-- When `min N k = n` and `ΔF_k` is square and nonsingular, `BoostConv` reduces to the
`B`-independent multisecant update `x_{k+1} = x_k - ΔX_k ΔF_k⁻¹ F(x_k)` (`main.tex:473--475`). -/
theorem boostConv_step_eq_multisecant_of_isUnit {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) {N : ℕ} (hN : 0 < N)
    (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hd : min N k = n)
    (hunit : IsUnit (castCols hd
      (deltaF F (fun j ↦ (boostConvRun F B N x₀ j).x) (k - min N k) (min N k)))) :
    let x := fun j ↦ (boostConvRun F B N x₀ j).x
    let ΔX := castCols hd (deltaX x (k - min N k) (min N k))
    let ΔF := castCols hd (deltaF F x (k - min N k) (min N k))
    (boostConvRun F B N x₀ (k + 1)).x =
      x k - (ΔX * ΔF⁻¹).toEuclideanLin (F (x k)) := by
  intro x ΔX ΔF
  have hbr := boostConv_step_eq_broydenUpdate F B hN x₀ k
  dsimp only at hbr
  have hcast :
      broydenUpdate B (deltaX x (k - min N k) (min N k)) (deltaF F x (k - min N k) (min N k)) =
        broydenUpdate B ΔX ΔF := by
    dsimp [ΔX, ΔF]
    have hd' : min N k = n := hd
    subst hd'
    simp
  have hdet : IsUnit ΔF.det := (Matrix.isUnit_iff_isUnit_det ΔF).mp hunit
  have hmat : broydenUpdate B ΔX ΔF = ΔX * ΔF⁻¹ := by
    rw [broydenUpdate_def, Matrix.IsUnit.pinv_eq_inv hunit, Matrix.sub_mul,
      Matrix.mul_assoc B ΔF ΔF⁻¹, Matrix.mul_nonsing_inv ΔF hdet, Matrix.mul_one]
    abel
  rw [hbr, hcast, hmat]

end GeneralizedBroyden

end Papers.arxiv_2603_20749

