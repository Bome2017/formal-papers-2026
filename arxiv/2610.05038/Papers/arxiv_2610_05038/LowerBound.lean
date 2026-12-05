module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, "Optimal Oracle Complexity for
   Finite-Sum Monotone Inclusions", arXiv:2610.05038, https://arxiv.org/abs/2610.05038. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05038.OracleModel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Block-Chain Hard Family and Expected-Budget Lower Bound

Shift and difference operators on `ℝᵐ`, the exact restricted-chain minimum (Lemma 8), the
block-chain hard instance family on `ℝ^{n m}`, support induction for zero-respecting
component-oracle algorithms, pathwise and expected-budget residual lower bounds, Theorem 2 (the
matching expected component-query complexity lower bound `M ≥ (1/64)(n + √n L R / ε)`), and the
average cocoercivity scaling remark for `arXiv:2610.05038` (Section 4 and Appendices C.3--C.6).

## Main declarations

- `Papers.arxiv_2610_05038.shiftOp`, `Papers.arxiv_2610_05038.diffOp`,
  `Papers.arxiv_2610_05038.norm_shiftOp_sq_le`,
  `Papers.arxiv_2610_05038.two_inner_diffOp_sub_norm_sq`,
  `Papers.arxiv_2610_05038.norm_diffOp_le`, `Papers.arxiv_2610_05038.onesVec`,
  `Papers.arxiv_2610_05038.diffOp_ones`
- `Papers.arxiv_2610_05038.chain_lower_bound`, `Papers.arxiv_2610_05038.chainAttainer`,
  `Papers.arxiv_2610_05038.chain_lower_bound_attained`
- `Papers.arxiv_2610_05038.extractBlock`, `Papers.arxiv_2610_05038.embedBlock`,
  `Papers.arxiv_2610_05038.IsAffineOperator`, `Papers.arxiv_2610_05038.blockChainOp`,
  `Papers.arxiv_2610_05038.mainAssumption_blockChainOp`,
  `Papers.arxiv_2610_05038.blockChainOp_mem_zeroSet_iff`,
  `Papers.arxiv_2610_05038.norm_blockChainOp_zero`
- `Papers.arxiv_2610_05038.zeroRespecting_blockChain_support`,
  `Papers.arxiv_2610_05038.pathwise_blockChain_lower`,
  `Papers.arxiv_2610_05038.expected_blockChain_lower`,
  `Papers.arxiv_2610_05038.theorem_lower_bound`,
  `Papers.arxiv_2610_05038.theorem_lower_bound_of_isLinearSpan`
- `Papers.arxiv_2610_05038.blockChainOp_component_cocoercive`,
  `Papers.arxiv_2610_05038.blockChainOp_avg_cocoercive`,
  `Papers.arxiv_2610_05038.blockChainOp_avg_cocoercive_attained`
-/

namespace Papers.arxiv_2610_05038

open MeasureTheory MonotoneOperator
open scoped BigOperators ENNReal RealInnerProductSpace

public section

private theorem single_ofLp {m : ℕ} (i j : Fin m) (a : ℝ) :
    (EuclideanSpace.single i a).ofLp j = if j = i then a else 0 := by
  simp [EuclideanSpace.single]

/-! ### Shift and difference operators on `ℝᵐ` (Appendix C.3) -/

/-- Right-shift operator `S_m(z_0, ..., z_{m-1}) = (0, z_0, ..., z_{m-2})` on `ℝᵐ`. -/
def shiftOp {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j : Fin m ↦ if h : j.1 = 0 then 0 else z.ofLp ⟨j.1 - 1, by omega⟩

theorem shiftOp_def {m : ℕ} :
    shiftOp (m := m) = fun z ↦
      WithLp.toLp 2 fun j : Fin m ↦ if h : j.1 = 0 then 0 else z.ofLp ⟨j.1 - 1, by omega⟩ := by
  funext z
  unfold shiftOp
  rfl

@[simp]
theorem shiftOp_ofLp {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (shiftOp z).ofLp j = if h : j.1 = 0 then 0 else z.ofLp ⟨j.1 - 1, by omega⟩ := by
  unfold shiftOp
  rfl

theorem shiftOp_ofLp_zero {m : ℕ} (hm : 0 < m) (z : EuclideanSpace ℝ (Fin m)) :
    (shiftOp z).ofLp ⟨0, hm⟩ = 0 := by
  simp

theorem shiftOp_ofLp_succ {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) {k : ℕ} (hk : k + 1 < m) :
    (shiftOp z).ofLp ⟨k + 1, hk⟩ = z.ofLp ⟨k, by omega⟩ := by
  simp

theorem shiftOp_add {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    shiftOp (u + v) = shiftOp u + shiftOp v := by
  ext j
  by_cases hj : j.1 = 0 <;> simp [hj]

theorem shiftOp_sub {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    shiftOp (u - v) = shiftOp u - shiftOp v := by
  ext j
  by_cases hj : j.1 = 0 <;> simp [hj]

theorem shiftOp_smul {m : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    shiftOp (c • u) = c • shiftOp u := by
  ext j
  by_cases hj : j.1 = 0 <;> simp [hj]

/-- Backward-difference operator `D = I - S_m` on `ℝᵐ`. -/
def diffOp {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  z - shiftOp z

theorem diffOp_def {m : ℕ} :
    diffOp (m := m) = fun z ↦ z - shiftOp z := by
  funext z
  unfold diffOp
  rfl

@[simp]
theorem diffOp_apply {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    diffOp z = z - shiftOp z := by
  unfold diffOp
  rfl

theorem diffOp_ofLp_zero {m : ℕ} (hm : 0 < m) (z : EuclideanSpace ℝ (Fin m)) :
    (diffOp z).ofLp ⟨0, hm⟩ = z.ofLp ⟨0, hm⟩ := by
  simp [diffOp_apply]

theorem diffOp_ofLp_succ {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) {k : ℕ} (hk : k + 1 < m) :
    (diffOp z).ofLp ⟨k + 1, hk⟩ = z.ofLp ⟨k + 1, hk⟩ - z.ofLp ⟨k, by omega⟩ := by
  simp [diffOp_apply]

theorem diffOp_add {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    diffOp (u + v) = diffOp u + diffOp v := by
  simp only [diffOp_apply, shiftOp_add]
  abel

theorem diffOp_sub {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    diffOp (u - v) = diffOp u - diffOp v := by
  simp only [diffOp_apply, shiftOp_sub]
  abel

theorem diffOp_smul {m : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    diffOp (c • u) = c • diffOp u := by
  simp only [diffOp_apply, shiftOp_smul, smul_sub]

/-- The right-shift operator is nonexpansive: `‖S_m z‖² ≤ ‖z‖²`. -/
theorem norm_shiftOp_sq_le {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    ‖shiftOp z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  cases m with
  | zero =>
    simp [EuclideanSpace.norm_sq_eq]
  | succ k =>
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : ‖(shiftOp z).ofLp 0‖ ^ 2 = 0 := by
      simp
    have htail :
        (∑ i : Fin k, ‖(shiftOp z).ofLp i.succ‖ ^ 2) =
          ∑ i : Fin k, ‖z.ofLp i.castSucc‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hidx : (⟨i.succ.1 - 1, by omega⟩ : Fin (k + 1)) = i.castSucc := by
        ext
        simp
      have hval : (shiftOp z).ofLp i.succ = z.ofLp i.castSucc := by
        rw [shiftOp_ofLp]
        simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
        exact congrArg z.ofLp hidx
      rw [hval]
    rw [h0, zero_add, htail]
    linarith [sq_nonneg ‖z.ofLp (Fin.last k)‖]

theorem norm_shiftOp_le {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    ‖shiftOp z‖ ≤ ‖z‖ := by
  have hsq := norm_shiftOp_sq_le z
  nlinarith [norm_nonneg (shiftOp z), norm_nonneg z]

/-- Exact cocoercivity identity for `D = I - S_m`:
`2 ⟪D z, z⟫ - ‖D z‖² = ‖z‖² - ‖S_m z‖²` (Appendix C.6). -/
theorem two_inner_diffOp_sub_norm_sq {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    2 * ⟪diffOp z, z⟫ - ‖diffOp z‖ ^ 2 = ‖z‖ ^ 2 - ‖shiftOp z‖ ^ 2 := by
  rw [diffOp_apply, inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real,
    real_inner_comm (shiftOp z) z]
  ring

theorem two_inner_diffOp_sub_norm_sq_nonneg {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    0 ≤ 2 * ⟪diffOp z, z⟫ - ‖diffOp z‖ ^ 2 := by
  rw [two_inner_diffOp_sub_norm_sq]
  linarith [norm_shiftOp_sq_le z]

theorem inner_diffOp_nonneg {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    0 ≤ ⟪diffOp z, z⟫ := by
  have h := two_inner_diffOp_sub_norm_sq_nonneg z
  nlinarith [sq_nonneg ‖diffOp z‖]

theorem norm_diffOp_le {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    ‖diffOp z‖ ≤ 2 * ‖z‖ := by
  rw [diffOp_apply]
  have h1 : ‖z - shiftOp z‖ ≤ ‖z‖ + ‖shiftOp z‖ := norm_sub_le z (shiftOp z)
  have h2 : ‖shiftOp z‖ ≤ ‖z‖ := norm_shiftOp_le z
  linarith

/-- Constant vector `a · 1_m ∈ ℝᵐ` with every coordinate equal to `a`. -/
def onesVec {m : ℕ} (a : ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun _ : Fin m ↦ a

theorem onesVec_def {m : ℕ} (a : ℝ) :
    onesVec (m := m) a = WithLp.toLp 2 fun _ : Fin m ↦ a := by
  unfold onesVec
  rfl

@[simp]
theorem onesVec_ofLp {m : ℕ} (a : ℝ) (j : Fin m) :
    (onesVec (m := m) a).ofLp j = a := by
  unfold onesVec
  rfl

theorem norm_onesVec_sq {m : ℕ} (a : ℝ) :
    ‖onesVec (m := m) a‖ ^ 2 = (m : ℝ) * a ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- `D (a · 1_m) = a · e_0` for `m > 0`. -/
theorem diffOp_ones {m : ℕ} (hm : 0 < m) (a : ℝ) :
    diffOp (onesVec (m := m) a) = a • EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ) := by
  ext j
  rw [diffOp_apply]
  by_cases hj : j.1 = 0
  · have hjeq : j = ⟨0, hm⟩ := Fin.ext hj
    subst hjeq
    simp
  · have hne : j ≠ ⟨0, hm⟩ := fun h ↦ hj (congrArg Fin.val h)
    simp [hj, hne]

/-- Uniqueness of solutions to `D z = a e_0`: any such `z` equals `a · 1_m`. -/
theorem eq_onesVec_of_diffOp_eq_single {m : ℕ} (hm : 0 < m) {a : ℝ}
    {z : EuclideanSpace ℝ (Fin m)}
    (h : diffOp z = a • EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)) :
    z = onesVec (m := m) a := by
  have hcoord : ∀ k : ℕ, (hk : k < m) → z.ofLp ⟨k, hk⟩ = a := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp ⟨0, hk⟩) h
      simpa [diffOp_ofLp_zero hk] using h0
    | succ k ih =>
      intro hk
      have hk' := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp ⟨k + 1, hk⟩) h
      have hne : (⟨k + 1, hk⟩ : Fin m) ≠ ⟨0, hm⟩ := by
        intro heq
        have hv : k + 1 = 0 := congrArg Fin.val heq
        omega
      rw [diffOp_ofLp_succ] at hk'
      simp only [PiLp.smul_apply, smul_eq_mul, single_ofLp, hne, ↓reduceIte, mul_zero] at hk'
      linarith [ih (by omega)]
  ext j
  simpa using hcoord j.1 j.2

/-! ### Lemma 8: Exact restricted-chain minimum (Appendix C.3) -/

private theorem sum_diffOp_sub_single {m : ℕ} (hm : 0 < m) (a : ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    ∀ r : ℕ, (hr : r < m) →
      (∑ k : Fin (r + 1),
        (diffOp z - a • EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)).ofLp ⟨k.1, by omega⟩) =
        z.ofLp ⟨r, hr⟩ - a
  | 0, hr => by
    simp [diffOp_apply]
  | r + 1, hr => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_diffOp_sub_single hm a z r (by omega)
    have hlast :
        (diffOp z - a • EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)).ofLp ⟨r + 1, hr⟩ =
          z.ofLp ⟨r + 1, hr⟩ - z.ofLp ⟨r, by omega⟩ := by
      have hne : (⟨r + 1, hr⟩ : Fin m) ≠ ⟨0, hm⟩ := by
        intro h
        have hv : r + 1 = 0 := congrArg Fin.val h
        omega
      simp [diffOp_apply, hne]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, hlast]
    ring

/-- Lemma 8 (`lem:chain`): if `z ∈ ℝᵐ` vanishes on coordinates `j ≥ q` with `q < m`, then
`‖D z - a e_0‖² ≥ a² / (q + 1)`. -/
theorem chain_lower_bound {m q : ℕ} (hm : 0 < m) (hq : q < m) (a : ℝ)
    (z : EuclideanSpace ℝ (Fin m)) (hsupp : ∀ j : Fin m, q ≤ j.1 → z.ofLp j = 0) :
    a ^ 2 / (q + 1 : ℝ) ≤
      ‖diffOp z - a • EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)‖ ^ 2 := by
  set w := diffOp z - a • EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)
  have htele : ∑ k : Fin (q + 1), w.ofLp ⟨k.1, by omega⟩ = -a := by
    rw [sum_diffOp_sub_single hm a z q hq, hsupp ⟨q, hq⟩ le_rfl, zero_sub]
  have hcs :
      a ^ 2 ≤ (q + 1 : ℝ) * ∑ k : Fin (q + 1), (w.ofLp ⟨k.1, by omega⟩) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin (q + 1))))
      (f := fun _ : Fin (q + 1) ↦ (1 : ℝ)) (g := fun k ↦ w.ofLp ⟨k.1, by omega⟩)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at h
    rw [htele, neg_sq] at h
    exact h
  have hsub :
      (∑ k : Fin (q + 1), (w.ofLp ⟨k.1, by omega⟩) ^ 2) ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    let emb : Fin (q + 1) ↪ Fin m :=
      ⟨fun k ↦ ⟨k.1, by omega⟩, fun k₁ k₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have himg :
        (∑ k : Fin (q + 1), (w.ofLp ⟨k.1, by omega⟩) ^ 2) =
          ∑ j ∈ Finset.univ.map emb, ‖w.ofLp j‖ ^ 2 := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (w.ofLp ⟨k.1, by omega⟩) ^ 2 = ‖w.ofLp ⟨k.1, by omega⟩‖ ^ 2
      rw [Real.norm_eq_abs, sq_abs]
    rw [himg]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hpos : (0 : ℝ) < (q + 1 : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  nlinarith

/-- Explicit attainer for Lemma 8: `z_j = a (q - j) / (q + 1)` for `j < q` and `0` for `j ≥ q`
(0-indexed equivalent of `a (q + 1 - j) / (q + 1)` for `1 ≤ j ≤ q`). -/
noncomputable def chainAttainer (m q : ℕ) (a : ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j : Fin m ↦
    if j.1 < q then a * ((q - j.1 : ℕ) : ℝ) / (q + 1 : ℝ) else 0

theorem chainAttainer_def (m q : ℕ) (a : ℝ) :
    chainAttainer m q a =
      WithLp.toLp 2 fun j : Fin m ↦
        if j.1 < q then a * ((q - j.1 : ℕ) : ℝ) / (q + 1 : ℝ) else 0 := by
  unfold chainAttainer
  rfl

@[simp]
theorem chainAttainer_ofLp (m q : ℕ) (a : ℝ) (j : Fin m) :
    (chainAttainer m q a).ofLp j =
      if j.1 < q then a * ((q - j.1 : ℕ) : ℝ) / (q + 1 : ℝ) else 0 := by
  unfold chainAttainer
  rfl

theorem chainAttainer_support (m q : ℕ) (a : ℝ) (j : Fin m) (hj : q ≤ j.1) :
    (chainAttainer m q a).ofLp j = 0 := by
  simp [not_lt.2 hj]

/-- Equality attainment in Lemma 8 (`lem:chain`). -/
theorem chain_lower_bound_attained {m q : ℕ} (hm : 0 < m) (hq : q < m) (a : ℝ) :
    ‖diffOp (chainAttainer m q a) - a • EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)‖ ^ 2 =
      a ^ 2 / (q + 1 : ℝ) := by
  set w := diffOp (chainAttainer m q a) - a • EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)
  have hpos : (q + 1 : ℝ) ≠ 0 := by positivity
  have hw : ∀ j : Fin m, w.ofLp j = if j.1 ≤ q then -a / (q + 1 : ℝ) else 0 := by
    intro j
    by_cases hj0 : j.1 = 0
    · have hjeq : j = ⟨0, hm⟩ := Fin.ext hj0
      subst hjeq
      have hw0 : w.ofLp ⟨0, hm⟩ = (chainAttainer m q a).ofLp ⟨0, hm⟩ - a := by
        simp [w, diffOp_apply]
      rw [hw0, chainAttainer_ofLp]
      simp only [Nat.zero_le, ↓reduceIte]
      by_cases hq0 : 0 < q
      · simp only [hq0, ↓reduceIte, Nat.sub_zero]
        field_simp [hpos]
        ring
      · have hqz : q = 0 := by omega
        subst hqz
        simp
    · have hne : j ≠ ⟨0, hm⟩ := fun h ↦ hj0 (congrArg Fin.val h)
      have hsub_eq :
          w.ofLp j =
            (chainAttainer m q a).ofLp j - (chainAttainer m q a).ofLp ⟨j.1 - 1, by omega⟩ := by
        simp [w, diffOp_apply, shiftOp_ofLp, hj0, hne]
      rw [hsub_eq, chainAttainer_ofLp, chainAttainer_ofLp]
      by_cases hlt : j.1 < q
      · have hlt1 : j.1 - 1 < q := by omega
        have hle : j.1 ≤ q := le_of_lt hlt
        simp only [hlt, hlt1, hle, ↓reduceIte]
        have hcast : ((q - (j.1 - 1) : ℕ) : ℝ) = ((q - j.1 : ℕ) : ℝ) + 1 := by
          have : q - (j.1 - 1) = (q - j.1) + 1 := by omega
          exact_mod_cast this
        rw [hcast]
        field_simp [hpos]
        ring
      · by_cases heq : j.1 = q
        · have hlt1 : j.1 - 1 < q := by omega
          have hle : j.1 ≤ q := le_of_eq heq
          simp only [hlt, hlt1, hle, ↓reduceIte]
          have hsub1 : q - (j.1 - 1) = 1 := by omega
          rw [hsub1, Nat.cast_one, mul_one, zero_sub]
          ring
        · have hnotlt1 : ¬ j.1 - 1 < q := by omega
          have hnotle : ¬ j.1 ≤ q := by omega
          simp [hlt, hnotlt1, hnotle]
  rw [EuclideanSpace.norm_sq_eq]
  have hsum :
      (∑ j : Fin m, ‖w.ofLp j‖ ^ 2) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ q), (-a / (q + 1 : ℝ)) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hw j]
    split_ifs
    · rw [Real.norm_eq_abs, sq_abs]
    · simp
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ q)).card = q + 1 := by
    let emb : Fin (q + 1) ↪ Fin m :=
      ⟨fun k ↦ ⟨k.1, by omega⟩, fun k₁ k₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hset : Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ q) = Finset.univ.map emb := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      constructor
      · intro hj
        exact ⟨⟨j.1, by omega⟩, Fin.ext rfl⟩
      · rintro ⟨k, rfl⟩
        exact Nat.lt_succ_iff.1 k.2
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [hcard, Nat.cast_add, Nat.cast_one]
  field_simp [hpos]

/-! ### Block decomposition and the block-chain hard family (Appendix C.3) -/

/-- Extract the `i`-th length-`m` block `u^{(i)} ∈ ℝᵐ` from `u ∈ ℝ^{n m}`. -/
def extractBlock {n m : ℕ} (i : Fin n) (u : EuclideanSpace ℝ (Fin (n * m))) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j : Fin m ↦ u.ofLp (finProdFinEquiv (i, j))

theorem extractBlock_def {n m : ℕ} (i : Fin n) :
    extractBlock (n := n) (m := m) i =
      fun u ↦ WithLp.toLp 2 fun j : Fin m ↦ u.ofLp (finProdFinEquiv (i, j)) := by
  funext u
  unfold extractBlock
  rfl

@[simp]
theorem extractBlock_ofLp {n m : ℕ} (i : Fin n) (u : EuclideanSpace ℝ (Fin (n * m))) (j : Fin m) :
    (extractBlock i u).ofLp j = u.ofLp (finProdFinEquiv (i, j)) := by
  unfold extractBlock
  rfl

theorem extractBlock_zero {n m : ℕ} (i : Fin n) :
    extractBlock i (0 : EuclideanSpace ℝ (Fin (n * m))) = 0 := by
  ext j
  simp

theorem extractBlock_add {n m : ℕ} (i : Fin n) (u v : EuclideanSpace ℝ (Fin (n * m))) :
    extractBlock i (u + v) = extractBlock i u + extractBlock i v := by
  ext j
  simp

theorem extractBlock_sub {n m : ℕ} (i : Fin n) (u v : EuclideanSpace ℝ (Fin (n * m))) :
    extractBlock i (u - v) = extractBlock i u - extractBlock i v := by
  ext j
  simp

theorem extractBlock_smul {n m : ℕ} (i : Fin n) (c : ℝ) (u : EuclideanSpace ℝ (Fin (n * m))) :
    extractBlock i (c • u) = c • extractBlock i u := by
  ext j
  simp

theorem extractBlock_sum {n m : ℕ} {ι : Type*} (s : Finset ι) (i : Fin n)
    (f : ι → EuclideanSpace ℝ (Fin (n * m))) :
    extractBlock i (∑ k ∈ s, f k) = ∑ k ∈ s, extractBlock i (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [extractBlock_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, extractBlock_add, ih]

/-- Embed a block vector `z ∈ ℝᵐ` into the `i`-th block of `ℝ^{n m}` (`E_i z`). -/
def embedBlock {n m : ℕ} (i : Fin n) (z : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (n * m)) :=
  WithLp.toLp 2 fun p : Fin (n * m) ↦
    if (finProdFinEquiv.symm p).1 = i then z.ofLp (finProdFinEquiv.symm p).2 else 0

theorem embedBlock_def {n m : ℕ} (i : Fin n) :
    embedBlock (n := n) (m := m) i =
      fun z ↦ WithLp.toLp 2 fun p : Fin (n * m) ↦
        if (finProdFinEquiv.symm p).1 = i then z.ofLp (finProdFinEquiv.symm p).2 else 0 := by
  funext z
  unfold embedBlock
  rfl

@[simp]
theorem embedBlock_ofLp {n m : ℕ} (i : Fin n) (z : EuclideanSpace ℝ (Fin m))
    (p : Fin (n * m)) :
    (embedBlock i z).ofLp p =
      if (finProdFinEquiv.symm p).1 = i then z.ofLp (finProdFinEquiv.symm p).2 else 0 := by
  unfold embedBlock
  rfl

theorem embedBlock_zero {n m : ℕ} (i : Fin n) :
    embedBlock (n := n) i (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  ext p
  simp

theorem embedBlock_add {n m : ℕ} (i : Fin n) (u v : EuclideanSpace ℝ (Fin m)) :
    embedBlock (n := n) i (u + v) = embedBlock i u + embedBlock i v := by
  ext p
  simp only [PiLp.add_apply, embedBlock_ofLp]
  split_ifs <;> simp

theorem embedBlock_sub {n m : ℕ} (i : Fin n) (u v : EuclideanSpace ℝ (Fin m)) :
    embedBlock (n := n) i (u - v) = embedBlock i u - embedBlock i v := by
  ext p
  simp only [PiLp.sub_apply, embedBlock_ofLp]
  split_ifs <;> simp

theorem embedBlock_smul {n m : ℕ} (i : Fin n) (c : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    embedBlock (n := n) i (c • z) = c • embedBlock i z := by
  ext p
  simp only [PiLp.smul_apply, embedBlock_ofLp, smul_eq_mul]
  split_ifs <;> simp

@[simp]
theorem extractBlock_embedBlock_self {n m : ℕ} (i : Fin n) (z : EuclideanSpace ℝ (Fin m)) :
    extractBlock i (embedBlock (n := n) i z) = z := by
  ext j
  simp

theorem extractBlock_embedBlock_ne {n m : ℕ} {i k : Fin n} (hik : k ≠ i)
    (z : EuclideanSpace ℝ (Fin m)) :
    extractBlock k (embedBlock (n := n) i z) = 0 := by
  ext j
  simp [hik]

theorem sum_norm_extractBlock_sq {n m : ℕ} (u : EuclideanSpace ℝ (Fin (n * m))) :
    ∑ i : Fin n, ‖extractBlock i u‖ ^ 2 = ‖u‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, extractBlock_ofLp]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv
    (fun p : Fin n × Fin m ↦ ‖u.ofLp (finProdFinEquiv p)‖ ^ 2)
    (fun q : Fin (n * m) ↦ ‖u.ofLp q‖ ^ 2)
    (fun _ ↦ rfl)

theorem norm_embedBlock_sq {n m : ℕ} (i : Fin n) (z : EuclideanSpace ℝ (Fin m)) :
    ‖embedBlock (n := n) i z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [← sum_norm_extractBlock_sq (embedBlock (n := n) i z)]
  rw [Finset.sum_eq_single i]
  · rw [extractBlock_embedBlock_self]
  · intro k _ hki
    rw [extractBlock_embedBlock_ne hki, norm_zero, zero_pow two_ne_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

theorem norm_embedBlock {n m : ℕ} (i : Fin n) (z : EuclideanSpace ℝ (Fin m)) :
    ‖embedBlock (n := n) i z‖ = ‖z‖ := by
  have hsq := norm_embedBlock_sq (n := n) i z
  nlinarith [norm_nonneg (embedBlock (n := n) i z), norm_nonneg z]

theorem inner_embedBlock {n m : ℕ} (i : Fin n) (z : EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin (n * m))) :
    ⟪embedBlock (n := n) i z, u⟫ = ⟪z, extractBlock i u⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hrew :
      (∑ p : Fin (n * m), ⟪(embedBlock (n := n) i z).ofLp p, u.ofLp p⟫) =
        ∑ q : Fin n × Fin m,
          ⟪(embedBlock (n := n) i z).ofLp (finProdFinEquiv q), u.ofLp (finProdFinEquiv q)⟫ :=
    (Fintype.sum_equiv finProdFinEquiv
      (fun q : Fin n × Fin m ↦
        ⟪(embedBlock (n := n) i z).ofLp (finProdFinEquiv q), u.ofLp (finProdFinEquiv q)⟫)
      (fun p : Fin (n * m) ↦ ⟪(embedBlock (n := n) i z).ofLp p, u.ofLp p⟫)
      (fun _ ↦ rfl)).symm
  rw [hrew, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  · intro k _ hki
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hki]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- An operator `T : ℝᵈ → ℝᵈ` is affine if `T(x) = A x + b` for a linear map `A` and vector `b`. -/
def IsAffineOperator {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)), ∀ x, T x = A x + b

theorem isAffineOperator_def {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsAffineOperator T =
      (∃ (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
        (b : EuclideanSpace ℝ (Fin d)), ∀ x, T x = A x + b) := by
  unfold IsAffineOperator
  rfl

@[simp]
theorem isAffineOperator_iff {d : ℕ}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsAffineOperator T ↔
      ∃ (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
        (b : EuclideanSpace ℝ (Fin d)), ∀ x, T x = A x + b := by
  unfold IsAffineOperator
  rfl

/-- Each component of the hidden-component family is affine. -/
theorem isAffineOperator_hiddenOp (n : ℕ) (L R : ℝ) (J : Fin n) (θ : Bool) (i : Fin n) :
    IsAffineOperator (hiddenOp n L R J θ i) := by
  refine ⟨L • LinearMap.id,
    -((if i = J then (n : ℝ) * L * (if θ then (1 : ℝ) else -1) * R else 0) •
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ)), fun x ↦ ?_⟩
  simp [hiddenOp_apply, sub_eq_add_neg]

/-- Each component of the hidden-component family is monotone (for `L ≥ 0`). -/
theorem isMonotoneOperator_hiddenOp (n : ℕ) {L : ℝ} (hL : 0 ≤ L) (R : ℝ)
    (J : Fin n) (θ : Bool) (i : Fin n) :
    IsMonotoneOperator (hiddenOp n L R J θ i) := by
  rw [isMonotoneOperator_iff]
  intro x y
  simp only [hiddenOp_apply, sub_sub_sub_cancel_right, ← smul_sub, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  exact mul_nonneg hL (sq_nonneg _)

/-- Block-chain hard family (`eq:chain`, Appendix C.3):
`F_i(u) = (√n L / 2) E_i (D u^{(i)} - (R / √(n m)) e_0)`. -/
noncomputable def blockChainOp (n m : ℕ) (L R : ℝ) (i : Fin n)
    (u : EuclideanSpace ℝ (Fin (n * m))) : EuclideanSpace ℝ (Fin (n * m)) :=
  if hm : 0 < m then
    embedBlock i
      ((Real.sqrt (n : ℝ) * L / 2) •
        (diffOp (extractBlock i u) -
          (R / Real.sqrt ((n * m : ℕ) : ℝ)) • EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)))
  else 0

theorem blockChainOp_def (n m : ℕ) (L R : ℝ) (i : Fin n) :
    blockChainOp n m L R i = fun u ↦
      if hm : 0 < m then
        embedBlock i
          ((Real.sqrt (n : ℝ) * L / 2) •
            (diffOp (extractBlock i u) -
              (R / Real.sqrt ((n * m : ℕ) : ℝ)) •
                EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)))
      else 0 := by
  funext u
  unfold blockChainOp
  rfl

theorem blockChainOp_apply {n m : ℕ} (hm : 0 < m) (L R : ℝ) (i : Fin n)
    (u : EuclideanSpace ℝ (Fin (n * m))) :
    blockChainOp n m L R i u =
      embedBlock i
        ((Real.sqrt (n : ℝ) * L / 2) •
          (diffOp (extractBlock i u) -
            (R / Real.sqrt ((n * m : ℕ) : ℝ)) •
              EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ))) := by
  unfold blockChainOp
  simp only [hm, ↓reduceDIte]

theorem extractBlock_blockChainOp_self {n m : ℕ} (hm : 0 < m) (L R : ℝ) (i : Fin n)
    (u : EuclideanSpace ℝ (Fin (n * m))) :
    extractBlock i (blockChainOp n m L R i u) =
      (Real.sqrt (n : ℝ) * L / 2) •
        (diffOp (extractBlock i u) -
          (R / Real.sqrt ((n * m : ℕ) : ℝ)) •
            EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)) := by
  rw [blockChainOp_apply hm, extractBlock_embedBlock_self]

theorem extractBlock_blockChainOp_ne {n m : ℕ} (L R : ℝ) {i k : Fin n} (hki : k ≠ i)
    (u : EuclideanSpace ℝ (Fin (n * m))) :
    extractBlock k (blockChainOp n m L R i u) = 0 := by
  by_cases hm : 0 < m
  · rw [blockChainOp_apply hm, extractBlock_embedBlock_ne hki]
  · unfold blockChainOp
    simp only [hm, ↓reduceDIte, extractBlock_zero]

theorem blockChainOp_sub {n m : ℕ} (hm : 0 < m) (L R : ℝ) (i : Fin n)
    (u v : EuclideanSpace ℝ (Fin (n * m))) :
    blockChainOp n m L R i u - blockChainOp n m L R i v =
      embedBlock i ((Real.sqrt (n : ℝ) * L / 2) • diffOp (extractBlock i (u - v))) := by
  rw [blockChainOp_apply hm, blockChainOp_apply hm, ← embedBlock_sub, ← smul_sub,
    sub_sub_sub_cancel_right, ← diffOp_sub, ← extractBlock_sub]

/-- Each block-chain component is affine. -/
theorem isAffineOperator_blockChainOp (n m : ℕ) (L R : ℝ) (i : Fin n) :
    IsAffineOperator (blockChainOp n m L R i) := by
  by_cases hm : 0 < m
  · let A : EuclideanSpace ℝ (Fin (n * m)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n * m)) :=
      { toFun := fun u ↦
          embedBlock i ((Real.sqrt (n : ℝ) * L / 2) • diffOp (extractBlock i u))
        map_add' := fun u v ↦ by
          rw [extractBlock_add, diffOp_add, smul_add, embedBlock_add]
        map_smul' := fun c u ↦ by
          rw [extractBlock_smul, diffOp_smul, smul_comm, embedBlock_smul]
          rfl }
    let b : EuclideanSpace ℝ (Fin (n * m)) :=
      embedBlock i
        (-((Real.sqrt (n : ℝ) * L / 2) •
          ((R / Real.sqrt ((n * m : ℕ) : ℝ)) • EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ))))
    refine ⟨A, b, fun u ↦ ?_⟩
    rw [blockChainOp_apply hm]
    change embedBlock i _ = embedBlock i _ + embedBlock i _
    rw [← embedBlock_add, smul_sub, sub_eq_add_neg]
  · refine ⟨0, 0, fun u ↦ ?_⟩
    unfold blockChainOp
    simp only [hm, ↓reduceDIte, LinearMap.zero_apply, add_zero]

/-- Each block-chain component is monotone (for `L ≥ 0`). -/
theorem isMonotoneOperator_blockChainOp (n m : ℕ) {L : ℝ} (hL : 0 ≤ L) (R : ℝ) (i : Fin n) :
    IsMonotoneOperator (blockChainOp n m L R i) := by
  rw [isMonotoneOperator_iff]
  intro u v
  by_cases hm : 0 < m
  · rw [blockChainOp_sub hm, inner_embedBlock, inner_smul_left, RCLike.conj_to_real]
    exact mul_nonneg (by positivity) (inner_diffOp_nonneg _)
  · unfold blockChainOp
    simp only [hm, ↓reduceDIte, sub_self, inner_zero_left, le_refl]

/-- The block-chain family with `G = 0` and `u₀ = 0` satisfies standing Assumption 1. -/
theorem mainAssumption_blockChainOp {n m : ℕ} {L R : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hL : 0 < L) (hR : 0 < R) :
    MainAssumption L R (blockChainOp n m L R) (fun _ ↦ {0}) 0 where
  hn := hn
  hL := hL
  hR := hR
  hF_mono := by
    rw [isMonotoneOperator_iff]
    intro u v
    have hsub : meanOp (blockChainOp n m L R) u - meanOp (blockChainOp n m L R) v =
        ((n : ℝ)⁻¹) • ∑ i : Fin n, (blockChainOp n m L R i u - blockChainOp n m L R i v) := by
      simp only [meanOp_apply, ← smul_sub, Finset.sum_sub_distrib]
    rw [hsub, inner_smul_left, RCLike.conj_to_real, sum_inner]
    refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ ?_)
    exact (isMonotoneOperator_iff.1 (isMonotoneOperator_blockChainOp n m hL.le R i)) u v
  hG_max := by
    have hG :
        (fun _ : EuclideanSpace ℝ (Fin (n * m)) ↦ ({0} : Set (EuclideanSpace ℝ (Fin (n * m))))) =
          ofFun (0 : EuclideanSpace ℝ (Fin (n * m)) → EuclideanSpace ℝ (Fin (n * m))) := by
      ext x u
      simp [ofFun_def]
    rw [hG]
    exact isMaximalMonotone_zero
  hF_msl := by
    rw [isMeanSquareLipschitz_iff]
    intro u v
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hα_nonneg : 0 ≤ Real.sqrt (n : ℝ) * L / 2 := by positivity
    have hterm : ∀ i : Fin n,
        ‖blockChainOp n m L R i u - blockChainOp n m L R i v‖ ^ 2 ≤
          ((n : ℝ) * L ^ 2) * ‖extractBlock i (u - v)‖ ^ 2 := by
      intro i
      rw [blockChainOp_sub hm, norm_embedBlock_sq, norm_smul, Real.norm_of_nonneg hα_nonneg,
        mul_pow]
      have hd : ‖diffOp (extractBlock i (u - v))‖ ^ 2 ≤ 4 * ‖extractBlock i (u - v)‖ ^ 2 := by
        have := norm_diffOp_le (extractBlock i (u - v))
        nlinarith [norm_nonneg (diffOp (extractBlock i (u - v))),
          norm_nonneg (extractBlock i (u - v))]
      have hα2 : (Real.sqrt (n : ℝ) * L / 2) ^ 2 * 4 = (n : ℝ) * L ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        ring
      nlinarith [sq_nonneg (Real.sqrt (n : ℝ) * L / 2)]
    calc ((n : ℝ)⁻¹) * ∑ i : Fin n, ‖blockChainOp n m L R i u - blockChainOp n m L R i v‖ ^ 2
        ≤ ((n : ℝ)⁻¹) * ∑ i : Fin n, ((n : ℝ) * L ^ 2) * ‖extractBlock i (u - v)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
              (inv_nonneg.2 hn_pos.le)
      _ = ((n : ℝ)⁻¹ * ((n : ℝ) * L ^ 2)) * ∑ i : Fin n, ‖extractBlock i (u - v)‖ ^ 2 := by
            rw [← Finset.mul_sum]
            ring
      _ = L ^ 2 * ‖u - v‖ ^ 2 := by
            rw [sum_norm_extractBlock_sq, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  hexists_zero := by
    let a : ℝ := R / Real.sqrt ((n * m : ℕ) : ℝ)
    let uStar : EuclideanSpace ℝ (Fin (n * m)) := onesVec a
    refine ⟨uStar, ?_, ?_⟩
    · rw [mem_zeroSet_iff, mem_opAdd_iff]
      refine ⟨0, ?_, 0, Set.mem_singleton 0, add_zero 0⟩
      rw [mem_ofFun_iff, meanOp_apply]
      have hzero_i : ∀ i : Fin n, blockChainOp n m L R i uStar = 0 := by
        intro i
        have hextr : extractBlock i uStar = onesVec (m := m) a := by
          ext j
          simp [uStar]
        rw [blockChainOp_apply hm, hextr, diffOp_ones hm a, sub_self, smul_zero, embedBlock_zero]
      simp [hzero_i]
    · have hnm_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos hn hm
      have hsq : ‖(0 : EuclideanSpace ℝ (Fin (n * m))) - uStar‖ ^ 2 = R ^ 2 := by
        rw [zero_sub, norm_neg, norm_onesVec_sq]
        simp only [a, div_pow, Real.sq_sqrt hnm_pos.le]
        field_simp [hnm_pos.ne']
      nlinarith [norm_nonneg ((0 : EuclideanSpace ℝ (Fin (n * m))) - uStar), hR]

/-- Uniqueness of the root of the block-chain family (Appendix C.3):
`u ∈ zer(meanOp (blockChainOp n m L R) + 0)` iff `u = (R / √(n m)) · 1_{n m}`. -/
theorem blockChainOp_mem_zeroSet_iff {n m : ℕ} {L R : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hL : 0 < L) (u : EuclideanSpace ℝ (Fin (n * m))) :
    u ∈ zeroSet (opAdd (ofFun (meanOp (blockChainOp n m L R))) (fun _ ↦ {0})) ↔
      u = onesVec (R / Real.sqrt ((n * m : ℕ) : ℝ)) := by
  let a : ℝ := R / Real.sqrt ((n * m : ℕ) : ℝ)
  constructor
  · intro hu
    rw [mem_zeroSet_iff, mem_opAdd_iff] at hu
    rcases hu with ⟨w, hw, g, hg, hwg⟩
    rw [mem_ofFun_iff] at hw
    rw [Set.mem_singleton_iff] at hg
    subst hg
    rw [add_zero] at hwg
    have hmean0 : meanOp (blockChainOp n m L R) u = 0 := hw.symm.trans hwg
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hscale_ne : (n : ℝ)⁻¹ * (Real.sqrt (n : ℝ) * L / 2) ≠ 0 := by positivity
    have hblock : ∀ i : Fin n, extractBlock i u = onesVec (m := m) a := by
      intro i
      have hextr0 : extractBlock i (meanOp (blockChainOp n m L R) u) = 0 := by
        rw [hmean0, extractBlock_zero]
      rw [meanOp_apply, extractBlock_smul, extractBlock_sum, Finset.sum_eq_single i] at hextr0
      · rw [extractBlock_blockChainOp_self hm, smul_smul] at hextr0
        rcases smul_eq_zero.1 hextr0 with hzero | hdiff
        · exact False.elim (hscale_ne hzero)
        · exact eq_onesVec_of_diffOp_eq_single hm (sub_eq_zero.1 hdiff)
      · intro k _ hki
        exact extractBlock_blockChainOp_ne L R (Ne.symm hki) u
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    ext p
    have hp : p = finProdFinEquiv (finProdFinEquiv.symm p) :=
      (finProdFinEquiv.apply_symm_apply p).symm
    rw [hp, ← extractBlock_ofLp, hblock, onesVec_ofLp, onesVec_ofLp]
  · intro hu
    subst hu
    rw [mem_zeroSet_iff, mem_opAdd_iff]
    refine ⟨0, ?_, 0, Set.mem_singleton 0, add_zero 0⟩
    rw [mem_ofFun_iff, meanOp_apply]
    have hzero_i : ∀ i : Fin n, blockChainOp n m L R i (onesVec a) = 0 := by
      intro i
      have hextr : extractBlock i (onesVec (m := n * m) a) = onesVec (m := m) a := by
        ext j
        simp
      rw [blockChainOp_apply hm, hextr, diffOp_ones hm a, sub_self, smul_zero, embedBlock_zero]
    rw [Finset.sum_eq_zero fun i _ ↦ hzero_i i, smul_zero]

/-- Norm of the unique root of the block-chain family equals `R` (Appendix C.3). -/
theorem norm_blockChainOp_zero {n m : ℕ} {R : ℝ} (hn : 0 < n) (hm : 0 < m) (hR : 0 ≤ R) :
    ‖onesVec (m := n * m) (R / Real.sqrt ((n * m : ℕ) : ℝ))‖ = R := by
  have hnm_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn hm
  have hsq : ‖onesVec (m := n * m) (R / Real.sqrt ((n * m : ℕ) : ℝ))‖ ^ 2 = R ^ 2 := by
    rw [norm_onesVec_sq, div_pow, Real.sq_sqrt hnm_pos.le]
    field_simp [hnm_pos.ne']
  nlinarith [norm_nonneg (onesVec (m := n * m) (R / Real.sqrt ((n * m : ℕ) : ℝ))), hR]

/-! ### Support induction and pathwise lower bound (Appendices C.3--C.4) -/

private theorem sum_countP_fst {n d : ℕ} (hist : List (Fin n × EuclideanSpace ℝ (Fin d))) :
    ∑ i : Fin n, hist.countP (fun p ↦ p.1 == i) = hist.length := by
  induction hist with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.countP_cons, List.length_cons]
    have hsplit :
        (∑ i : Fin n, ((tl.countP fun p ↦ p.1 == i) + if (hd.1 == i) = true then 1 else 0)) =
          (∑ i : Fin n, tl.countP fun p ↦ p.1 == i) +
            ∑ i : Fin n, (if hd.1 = i then 1 else 0) := by
      rw [Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    rw [hsplit, ih]
    simp

/-- Support induction on the block-chain family (Appendix C.3): for any zero-respecting
deterministic algorithm, every vector in the transcript after `t` steps has block-`i` coordinates
vanishing at all indices `j ≥ q_i`, where `q_i` is the number of queries to component `i`. -/
theorem zeroRespecting_blockChain_support {n m : ℕ} {L R : ℝ}
    (A : DetComponentAlg n (n * m)) (hzero : A.IsZeroRespecting) :
    ∀ {t : ℕ} {hist : List (Fin n × EuclideanSpace ℝ (Fin (n * m)))},
      A.runState (blockChainOp n m L R) t = Sum.inl hist →
        ∀ p ∈ hist, ∀ (i : Fin n) (j : Fin m),
          hist.countP (fun r ↦ r.1 == i) ≤ j.1 →
            (extractBlock i p.2).ofLp j = 0
  | 0, hist, h => by
    rw [DetComponentAlg.runState_zero] at h
    cases h
    intro p hp
    cases hp
  | t + 1, hist, h => by
    rw [DetComponentAlg.runState_succ] at h
    cases hprev : A.runState (blockChainOp n m L R) t with
    | inr res =>
      rw [hprev] at h
      cases h
    | inl hist' =>
      rw [hprev] at h
      dsimp only at h
      cases hstep : A.step hist' with
      | stop y =>
        rw [hstep] at h
        cases h
      | query k x =>
        rw [hstep] at h
        cases h
        have ih := zeroRespecting_blockChain_support A hzero hprev
        intro p hp i j hj
        have hcount_le :
            hist'.countP (fun r ↦ r.1 == i) ≤
              ((k, blockChainOp n m L R k x) :: hist').countP (fun r ↦ r.1 == i) := by
          simp only [List.countP_cons]
          omega
        rcases List.mem_cons.1 hp with rfl | hp'
        · by_cases hik : i = k
          · subst hik
            have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2
            have hcount_eq :
                ((i, blockChainOp n m L R i x) :: hist').countP (fun r ↦ r.1 == i) =
                  hist'.countP (fun r ↦ r.1 == i) + 1 := by
              simp
            rw [hcount_eq] at hj
            have hj_pos : j.1 ≠ 0 := by omega
            have hne0 : j ≠ ⟨0, hm⟩ := fun h ↦ hj_pos (congrArg Fin.val h)
            have hx_zero : ∀ j' : Fin m,
                hist'.countP (fun r ↦ r.1 == i) ≤ j'.1 → (extractBlock i x).ofLp j' = 0 := by
              intro j' hj'
              have hprev0 : ∀ r ∈ hist', r.2.ofLp (finProdFinEquiv (i, j')) = 0 := fun r hr ↦ by
                simpa [extractBlock_ofLp] using ih r hr i j' hj'
              have hzr := (DetComponentAlg.isZeroRespecting_iff.1 hzero) hist'
                (finProdFinEquiv (i, j')) hprev0
              rw [hstep] at hzr
              simpa [extractBlock_ofLp] using hzr
            have hj_ge : hist'.countP (fun r ↦ r.1 == i) ≤ j.1 := by omega
            have hj1_ge : hist'.countP (fun r ↦ r.1 == i) ≤ (⟨j.1 - 1, by omega⟩ : Fin m).1 := by
              change hist'.countP (fun r ↦ r.1 == i) ≤ j.1 - 1
              omega
            rw [extractBlock_blockChainOp_self hm]
            simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, diffOp_apply, shiftOp_ofLp,
              hj_pos, ↓reduceDIte, single_ofLp, hne0, ↓reduceIte, mul_zero, sub_zero]
            rw [hx_zero j hj_ge, hx_zero ⟨j.1 - 1, by omega⟩ hj1_ge, sub_self, mul_zero]
          · rw [extractBlock_blockChainOp_ne L R hik]
            rfl
        · exact ih p hp' i j (le_trans hcount_le hj)

/-- Output support bound upon termination of a zero-respecting algorithm on `blockChainOp`. -/
theorem zeroRespecting_blockChain_output_support {n m : ℕ} {L R : ℝ}
    (A : DetComponentAlg n (n * m)) (hzero : A.IsZeroRespecting)
    {t q : ℕ} {y : EuclideanSpace ℝ (Fin (n * m))}
    (hrun : A.runState (blockChainOp n m L R) t = Sum.inr (q, y)) :
    ∃ qBlock : Fin n → ℕ,
      (∑ i : Fin n, qBlock i = q) ∧
      ∀ (i : Fin n) (j : Fin m), qBlock i ≤ j.1 → (extractBlock i y).ofLp j = 0 := by
  rcases A.exists_inl_stop_of_runState_inr (blockChainOp n m L R) hrun with
    ⟨hist, hhist, hlen, hstop⟩
  refine ⟨fun i ↦ hist.countP (fun r ↦ r.1 == i), ?_, ?_⟩
  · rw [sum_countP_fst, hlen]
  · intro i j hj
    have hprev0 : ∀ r ∈ hist, r.2.ofLp (finProdFinEquiv (i, j)) = 0 := fun r hr ↦ by
      simpa [extractBlock_ofLp] using
        zeroRespecting_blockChain_support A hzero hhist r hr i j hj
    have hzr := (DetComponentAlg.isZeroRespecting_iff.1 hzero) hist
      (finProdFinEquiv (i, j)) hprev0
    rw [hstop] at hzr
    simpa [extractBlock_ofLp] using hzr

/-- Pathwise fixed-budget lower bound (`eq:fixed-lower`, Appendix C.4): for any deterministic
zero-respecting algorithm using at most `T` queries on `blockChainOp` with `m = ⌊2T/n⌋ + 1`,
`‖F(u_out)‖ ≥ √n L R / (2 √2 (2 T + n))`. -/
theorem pathwise_blockChain_lower {n m : ℕ} {L R T : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hR : 0 < R) (hT : 0 ≤ T)
    (hm_eq : m = Nat.floor (2 * T / (n : ℝ)) + 1)
    (A : DetComponentAlg n (n * m))
    (hzero : A.IsZeroRespecting)
    (hcost : ((A.queryCount (blockChainOp n m L R) : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal T) :
    Real.sqrt (n : ℝ) * L * R / (2 * Real.sqrt 2 * (2 * T + (n : ℝ))) ≤
      ‖meanOp (blockChainOp n m L R) (A.output (blockChainOp n m L R))‖ := by
  let F := blockChainOp n m L R
  have hm : 0 < m := by omega
  have hne_top : A.queryCount F ≠ ⊤ := by
    intro htop
    rw [htop] at hcost
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hcost)
  obtain ⟨q, hq_eq⟩ : ∃ q : ℕ, A.queryCount F = (q : ℕ∞) := by
    cases h : A.queryCount F with
    | top => exact False.elim (hne_top h)
    | coe q => exact ⟨q, rfl⟩
  have hq_le_T : (q : ℝ) ≤ T := by
    change ((A.queryCount F : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal T at hcost
    rw [hq_eq] at hcost
    have hcast : ((q : ℕ∞) : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) := by simp
    rw [hcast, ENNReal.ofReal_le_ofReal_iff hT] at hcost
    exact hcost
  let y := A.output F
  have hrun : A.runState F (q + 1) = Sum.inr (q, y) :=
    (A.runState_eq_inr_iff F q y).2 ⟨hq_eq, rfl⟩
  rcases zeroRespecting_blockChain_output_support A hzero hrun with ⟨qBlock, hsum_q, hsupp⟩
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ qBlock i < m
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hS_card : (n : ℝ) / 2 ≤ (S.card : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hcompl_card : (n : ℝ) / 2 < (Sᶜ.card : ℝ) := by
      have hsum_card : S.card + Sᶜ.card = n := by
        rw [Finset.card_add_card_compl, Fintype.card_fin]
      have hcast : (S.card : ℝ) + (Sᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_card
      linarith
    have hcompl_sum : Sᶜ.card * m ≤ q := by
      calc Sᶜ.card * m = ∑ _i ∈ Sᶜ, m := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ i ∈ Sᶜ, qBlock i := Finset.sum_le_sum fun i hi ↦ by
            have hnot : ¬ qBlock i < m := by
              simpa [S] using (Finset.mem_compl.1 hi)
            exact Nat.le_of_not_lt hnot
        _ ≤ ∑ i : Fin n, qBlock i := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = q := hsum_q
    have hcompl_real : (Sᶜ.card : ℝ) * (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast hcompl_sum
    have h2Tn_lt_m : 2 * T / (n : ℝ) < (m : ℝ) := by
      rw [hm_eq]
      push_cast
      exact Nat.lt_floor_add_one (2 * T / (n : ℝ))
    have hT_lt : T < (n : ℝ) / 2 * (m : ℝ) := by
      have h1 := mul_lt_mul_of_pos_left h2Tn_lt_m (by positivity : (0 : ℝ) < (n : ℝ) / 2)
      have h2 : (n : ℝ) / 2 * (2 * T / (n : ℝ)) = T := by
        field_simp [hn_pos.ne']
      linarith
    have hmul_lt : (n : ℝ) / 2 * (m : ℝ) < (Sᶜ.card : ℝ) * (m : ℝ) :=
      mul_lt_mul_of_pos_right hcompl_card hm_pos
    linarith
  -- Compute block-wise residual lower bound
  let α : ℝ := Real.sqrt (n : ℝ) * L / 2
  let a : ℝ := R / Real.sqrt ((n * m : ℕ) : ℝ)
  have hextr_mean : ∀ i : Fin n,
      extractBlock i (meanOp F y) =
        ((n : ℝ)⁻¹ * α) •
          (diffOp (extractBlock i y) - a • EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)) := by
    intro i
    rw [meanOp_apply, extractBlock_smul, extractBlock_sum, Finset.sum_eq_single i]
    · rw [extractBlock_blockChainOp_self hm, smul_smul]
    · intro k _ hki
      exact extractBlock_blockChainOp_ne L R (Ne.symm hki) y
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  have hnorm_sq_ge :
      L ^ 2 * R ^ 2 / (8 * (n : ℝ) * (m : ℝ) ^ 2) ≤ ‖meanOp F y‖ ^ 2 := by
    rw [← sum_norm_extractBlock_sq (meanOp F y)]
    have hsub :
        (∑ i ∈ S, ‖extractBlock i (meanOp F y)‖ ^ 2) ≤
          ∑ i : Fin n, ‖extractBlock i (meanOp F y)‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    refine le_trans ?_ hsub
    have hterm : ∀ i ∈ S,
        ((n : ℝ)⁻¹ * α) ^ 2 * (a ^ 2 / (m : ℝ)) ≤ ‖extractBlock i (meanOp F y)‖ ^ 2 := by
      intro i hi
      have hqi_lt : qBlock i < m := (Finset.mem_filter.1 hi).2
      have hchain := chain_lower_bound hm hqi_lt a (extractBlock i y) (hsupp i)
      have hq1_le_m : (qBlock i + 1 : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hqi_lt
      have hdiv_le : a ^ 2 / (m : ℝ) ≤ a ^ 2 / (qBlock i + 1 : ℝ) :=
        div_le_div_of_nonneg_left (sq_nonneg a) (by positivity) hq1_le_m
      rw [hextr_mean i, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc ((n : ℝ)⁻¹ * α) ^ 2 * (a ^ 2 / (m : ℝ))
          ≤ ((n : ℝ)⁻¹ * α) ^ 2 *
              ‖diffOp (extractBlock i y) -
                a • EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (le_trans hdiv_le hchain) (sq_nonneg _)
        _ = ((n : ℝ)⁻¹ * α *
              ‖diffOp (extractBlock i y) -
                a • EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)‖) ^ 2 :=
            (mul_pow _ _ 2).symm
    have hsum_ge :
        (S.card : ℝ) * (((n : ℝ)⁻¹ * α) ^ 2 * (a ^ 2 / (m : ℝ))) ≤
          ∑ i ∈ S, ‖extractBlock i (meanOp F y)‖ ^ 2 := by
      calc (S.card : ℝ) * (((n : ℝ)⁻¹ * α) ^ 2 * (a ^ 2 / (m : ℝ)))
          = ∑ _i ∈ S, (((n : ℝ)⁻¹ * α) ^ 2 * (a ^ 2 / (m : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ S, ‖extractBlock i (meanOp F y)‖ ^ 2 := Finset.sum_le_sum hterm
    refine le_trans ?_ hsum_ge
    have hnm_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn hm
    have ha2 : a ^ 2 = R ^ 2 / ((n : ℝ) * (m : ℝ)) := by
      simp only [a, div_pow]
      rw [Real.sq_sqrt hnm_pos.le, Nat.cast_mul]
    have hα2 : α ^ 2 = (n : ℝ) * L ^ 2 / 4 := by
      simp only [α, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
    have hconst :
        ((n : ℝ) / 2) * (((n : ℝ)⁻¹ * α) ^ 2 * (a ^ 2 / (m : ℝ))) =
          L ^ 2 * R ^ 2 / (8 * (n : ℝ) * (m : ℝ) ^ 2) := by
      rw [mul_pow, hα2, ha2]
      field_simp [hn_pos.ne', hm_pos.ne']
      ring
    rw [← hconst]
    exact mul_le_mul_of_nonneg_right hS_card (by positivity)
  -- Compare with `√n L R / (2 √2 (2 T + n))` via `n m ≤ 2 T + n`
  have hnm_le : (n : ℝ) * (m : ℝ) ≤ 2 * T + (n : ℝ) := by
    have hfl : (Nat.floor (2 * T / (n : ℝ)) : ℝ) ≤ 2 * T / (n : ℝ) :=
      Nat.floor_le (by positivity)
    have hm_le : (m : ℝ) ≤ 2 * T / (n : ℝ) + 1 := by
      rw [hm_eq]
      push_cast
      linarith
    have hmul := mul_le_mul_of_nonneg_left hm_le hn_pos.le
    have hrhs : (n : ℝ) * (2 * T / (n : ℝ) + 1) = 2 * T + (n : ℝ) := by
      field_simp [hn_pos.ne']
    linarith
  have hden_pos : 0 < 2 * T + (n : ℝ) := by linarith
  have hsq_final :
      (Real.sqrt (n : ℝ) * L * R / (2 * Real.sqrt 2 * (2 * T + (n : ℝ)))) ^ 2 ≤
        ‖meanOp F y‖ ^ 2 := by
    refine le_trans ?_ hnorm_sq_ge
    have hlhs :
        (Real.sqrt (n : ℝ) * L * R / (2 * Real.sqrt 2 * (2 * T + (n : ℝ)))) ^ 2 =
          (n : ℝ) * L ^ 2 * R ^ 2 / (8 * (2 * T + (n : ℝ)) ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [hlhs, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq_nm : ((n : ℝ) * (m : ℝ)) ^ 2 ≤ (2 * T + (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hnm_le 2
    have hmul := mul_le_mul_of_nonneg_left hsq_nm (by positivity : (0 : ℝ) ≤ 8 * L ^ 2 * R ^ 2)
    linarith
  have hlb_nonneg :
      (0 : ℝ) ≤ Real.sqrt (n : ℝ) * L * R / (2 * Real.sqrt 2 * (2 * T + (n : ℝ))) := by
    positivity
  nlinarith [norm_nonneg (meanOp F y), hlb_nonneg]

/-! ### Expected-budget lower bound and Theorem 2 (Section 4, Appendix C.5) -/

/-- Expected-budget block-chain lower bound (`eq:expected-chain`, Appendix C.5):
if expected cost is at most `M > 0`, then on the block-chain instance with `m = ⌊4M/n⌋ + 1`,
`E‖F(u_out)‖ ≥ √n L R / (4 √2 (4 M + n))`. -/
theorem expected_blockChain_lower {Ω : Type*} [MeasurableSpace Ω]
    {n m : ℕ} {L R M : ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hn : 0 < n) (hL : 0 < L) (hR : 0 < R) (hM : 0 < M)
    (hm_eq : m = Nat.floor (4 * M / (n : ℝ)) + 1)
    (Ralg : RandComponentAlg Ω n (n * m))
    (hzero : Ralg.IsZeroRespecting)
    (hcost : expectedCost μ Ralg (blockChainOp n m L R) ≤ ENNReal.ofReal M) :
    ENNReal.ofReal (Real.sqrt (n : ℝ) * L * R / (4 * Real.sqrt 2 * (4 * M + (n : ℝ)))) ≤
      expectedResidual μ Ralg (blockChainOp n m L R) := by
  let F := blockChainOp n m L R
  let Q : Ω → ℝ≥0∞ := fun ω ↦ (((Ralg.alg ω).queryCount F : ℕ∞) : ℝ≥0∞)
  have hQ_meas : Measurable Q := Ralg.measurable_queryCount F
  let E : Set Ω := {ω | Q ω ≤ ENNReal.ofReal (2 * M)}
  have hE_meas : MeasurableSet E := measurableSet_le hQ_meas measurable_const
  -- Markov's inequality: `μ(E) ≥ 1/2`
  have hmarkov : ENNReal.ofReal (2 * M) * μ Eᶜ ≤ ENNReal.ofReal M := by
    calc ENNReal.ofReal (2 * M) * μ Eᶜ
        = ∫⁻ _ω in Eᶜ, ENNReal.ofReal (2 * M) ∂μ := (setLIntegral_const Eᶜ _).symm
      _ ≤ ∫⁻ ω in Eᶜ, Q ω ∂μ := by
            refine setLIntegral_mono' hE_meas.compl fun ω hω ↦ ?_
            have hlt : ENNReal.ofReal (2 * M) < Q ω := not_le.1 hω
            exact hlt.le
      _ ≤ ∫⁻ ω, Q ω ∂μ := setLIntegral_le_lintegral Eᶜ Q
      _ = expectedCost μ Ralg F := (expectedCost_def μ Ralg F).symm
      _ ≤ ENNReal.ofReal M := hcost
  have hcompl_le : μ Eᶜ ≤ (2 : ℝ≥0∞)⁻¹ := by
    have h2M : ENNReal.ofReal (2 * M) = 2 * ENNReal.ofReal M := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    rw [h2M, mul_assoc] at hmarkov
    have hM_ne0 : ENNReal.ofReal M ≠ 0 := (ENNReal.ofReal_pos.2 hM).ne'
    have hM_top : ENNReal.ofReal M ≠ ⊤ := ENNReal.ofReal_ne_top
    have h2mul : 2 * μ Eᶜ ≤ 1 := by
      have hmul :
          (ENNReal.ofReal M)⁻¹ * (2 * (ENNReal.ofReal M * μ Eᶜ)) ≤
            (ENNReal.ofReal M)⁻¹ * ENNReal.ofReal M := by
        gcongr
      have hl : (ENNReal.ofReal M)⁻¹ * (2 * (ENNReal.ofReal M * μ Eᶜ)) = 2 * μ Eᶜ := by
        calc (ENNReal.ofReal M)⁻¹ * (2 * (ENNReal.ofReal M * μ Eᶜ))
            = 2 * (((ENNReal.ofReal M)⁻¹ * ENNReal.ofReal M) * μ Eᶜ) := by ring
          _ = 2 * μ Eᶜ := by rw [ENNReal.inv_mul_cancel hM_ne0 hM_top, one_mul]
      have hr : (ENNReal.ofReal M)⁻¹ * ENNReal.ofReal M = 1 :=
        ENNReal.inv_mul_cancel hM_ne0 hM_top
      rwa [hl, hr] at hmul
    calc μ Eᶜ = (2 : ℝ≥0∞)⁻¹ * (2 * μ Eᶜ) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ (2 : ℝ≥0∞)⁻¹ * 1 := by gcongr
      _ = (2 : ℝ≥0∞)⁻¹ := mul_one _
  have hE_ge : (2 : ℝ≥0∞)⁻¹ ≤ μ E := by
    have hsum : μ E + μ Eᶜ = 1 := by
      rw [measure_add_measure_compl hE_meas, measure_univ]
    have hhalf : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.inv_two_add_inv_two
    have hle : (2 : ℝ≥0∞)⁻¹ + μ Eᶜ ≤ μ E + μ Eᶜ := by
      calc (2 : ℝ≥0∞)⁻¹ + μ Eᶜ ≤ (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ := by gcongr
        _ = 1 := hhalf
        _ = μ E + μ Eᶜ := hsum.symm
    exact (ENNReal.add_le_add_iff_right (measure_ne_top μ Eᶜ)).1 hle
  -- Apply pathwise bound on event `E` with `T = 2 M`
  let c : ℝ := Real.sqrt (n : ℝ) * L * R / (2 * Real.sqrt 2 * (4 * M + (n : ℝ)))
  have hpath : ∀ ω ∈ E, ENNReal.ofReal c ≤
      ENNReal.ofReal ‖meanOp F ((Ralg.alg ω).output F)‖ := by
    intro ω hω
    apply ENNReal.ofReal_le_ofReal
    have hm_eq' : m = Nat.floor (2 * (2 * M) / (n : ℝ)) + 1 := by
      rw [hm_eq]
      ring_nf
    have h4M : 2 * (2 * M) + (n : ℝ) = 4 * M + (n : ℝ) := by ring
    have hbound := pathwise_blockChain_lower hn hL hR (by positivity : 0 ≤ 2 * M)
      hm_eq' (Ralg.alg ω) ((RandComponentAlg.isZeroRespecting_iff.1 hzero) ω) hω
    rwa [h4M] at hbound
  have hhalf_c :
      ENNReal.ofReal (Real.sqrt (n : ℝ) * L * R / (4 * Real.sqrt 2 * (4 * M + (n : ℝ)))) =
        ENNReal.ofReal c * (2 : ℝ≥0∞)⁻¹ := by
    have hden_ne : (2 * Real.sqrt 2 * (4 * M + (n : ℝ))) ≠ 0 := by positivity
    have hc_div :
        Real.sqrt (n : ℝ) * L * R / (4 * Real.sqrt 2 * (4 * M + (n : ℝ))) = c * (1 / 2 : ℝ) := by
      simp only [c]
      field_simp [hden_ne]
      ring
    rw [hc_div, ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [hhalf_c, expectedResidual_def]
  calc ENNReal.ofReal c * (2 : ℝ≥0∞)⁻¹
      ≤ ENNReal.ofReal c * μ E := by gcongr
    _ = ∫⁻ _ω in E, ENNReal.ofReal c ∂μ := (setLIntegral_const E _).symm
    _ ≤ ∫⁻ ω in E, ENNReal.ofReal ‖meanOp F ((Ralg.alg ω).output F)‖ ∂μ :=
          setLIntegral_mono' hE_meas hpath
    _ ≤ ∫⁻ ω, ENNReal.ofReal ‖meanOp F ((Ralg.alg ω).output F)‖ ∂μ :=
          setLIntegral_le_lintegral E _

/-- Theorem 2 (`thm:lower`, zero-respecting form): any randomized zero-respecting component-oracle
algorithm family achieving expected residual at most `eps ≤ L R / 2` and expected component cost
at most `M` on every affine monotone-component instance with `G = 0` satisfying Assumption 1 must
satisfy `M ≥ (1 / 64) (n + √n L R / eps)`. -/
theorem theorem_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {L R eps M : ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Ralg : ∀ d : ℕ, RandComponentAlg Ω n d)
    (hn : 0 < n) (hL : 0 < L) (hR : 0 < R) (heps : 0 < eps) (heps_le : eps ≤ L * R / 2)
    (hzero : ∀ d, (Ralg d).IsZeroRespecting)
    (hres : ∀ (d : ℕ) (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MainAssumption L R F (fun _ ↦ {0}) 0 →
      (∀ i, IsAffineOperator (F i)) →
      (∀ i, IsMonotoneOperator (F i)) →
      expectedResidual μ (Ralg d) F ≤ ENNReal.ofReal eps)
    (hcost : ∀ (d : ℕ) (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MainAssumption L R F (fun _ ↦ {0}) 0 →
      (∀ i, IsAffineOperator (F i)) →
      (∀ i, IsMonotoneOperator (F i)) →
      expectedCost μ (Ralg d) F ≤ ENNReal.ofReal M) :
    (1 / 64 : ℝ) * ((n : ℝ) + Real.sqrt (n : ℝ) * L * R / eps) ≤ M := by
  -- Step 1: additive information bound `M ≥ n / 4 > 0`
  have hM_n : (n : ℝ) / 4 ≤ M :=
    additive_lower_bound μ (Ralg 1) hn hL hR heps_le
      (fun J θ ↦ hres 1 (hiddenOp n L R J θ)
        (mainAssumption_hiddenOp hn hL hR J θ)
        (isAffineOperator_hiddenOp n L R J θ)
        (isMonotoneOperator_hiddenOp n hL.le R J θ))
      (fun J θ ↦ hcost 1 (hiddenOp n L R J θ)
        (mainAssumption_hiddenOp hn hL hR J θ)
        (isAffineOperator_hiddenOp n L R J θ)
        (isMonotoneOperator_hiddenOp n hL.le R J θ))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hM_pos : 0 < M := by linarith
  have hn_le_4M : (n : ℝ) ≤ 4 * M := by linarith
  -- Step 2: accuracy-dependent block-chain bound
  let m : ℕ := Nat.floor (4 * M / (n : ℝ)) + 1
  have hm : 0 < m := Nat.succ_pos _
  have hmain_bc := mainAssumption_blockChainOp (n := n) (m := m) hn hm hL hR
  have haff_bc := isAffineOperator_blockChainOp n m L R
  have hmono_bc := isMonotoneOperator_blockChainOp n m hL.le R
  have hlb := expected_blockChain_lower μ hn hL hR hM_pos (m := m) rfl (Ralg (n * m))
    (hzero (n * m)) (hcost (n * m) (blockChainOp n m L R) hmain_bc haff_bc hmono_bc)
  have hub := hres (n * m) (blockChainOp n m L R) hmain_bc haff_bc hmono_bc
  have hcomb :
      ENNReal.ofReal (Real.sqrt (n : ℝ) * L * R / (4 * Real.sqrt 2 * (4 * M + (n : ℝ)))) ≤
        ENNReal.ofReal eps := le_trans hlb hub
  rw [ENNReal.ofReal_le_ofReal_iff heps.le] at hcomb
  have hden_pos : 0 < 4 * Real.sqrt 2 * (4 * M + (n : ℝ)) := by positivity
  have hacc : Real.sqrt (n : ℝ) * L * R / eps ≤ 4 * Real.sqrt 2 * (4 * M + (n : ℝ)) := by
    rw [div_le_iff₀ heps]
    rw [div_le_iff₀ hden_pos] at hcomb
    linarith
  have hacc_M : Real.sqrt (n : ℝ) * L * R / eps ≤ 32 * Real.sqrt 2 * M := by
    have h4Mn : 4 * M + (n : ℝ) ≤ 8 * M := by linarith
    have hmul : 4 * Real.sqrt 2 * (4 * M + (n : ℝ)) ≤ 4 * Real.sqrt 2 * (8 * M) :=
      mul_le_mul_of_nonneg_left h4Mn (by positivity)
    linarith
  -- Step 3: combine using `4 + 32 √2 < 64`
  have hsqrt2_le : Real.sqrt 2 ≤ (15 / 8 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  nlinarith

/-- Theorem 2 (`thm:lower`, linear-span form): specialization of `theorem_lower_bound` to
randomized linear-span component-oracle algorithms. -/
theorem theorem_lower_bound_of_isLinearSpan {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {L R eps M : ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Ralg : ∀ d : ℕ, RandComponentAlg Ω n d)
    (hn : 0 < n) (hL : 0 < L) (hR : 0 < R) (heps : 0 < eps) (heps_le : eps ≤ L * R / 2)
    (hspan : ∀ d, (Ralg d).IsLinearSpan)
    (hres : ∀ (d : ℕ) (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MainAssumption L R F (fun _ ↦ {0}) 0 →
      (∀ i, IsAffineOperator (F i)) →
      (∀ i, IsMonotoneOperator (F i)) →
      expectedResidual μ (Ralg d) F ≤ ENNReal.ofReal eps)
    (hcost : ∀ (d : ℕ) (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MainAssumption L R F (fun _ ↦ {0}) 0 →
      (∀ i, IsAffineOperator (F i)) →
      (∀ i, IsMonotoneOperator (F i)) →
      expectedCost μ (Ralg d) F ≤ ENNReal.ofReal M) :
    (1 / 64 : ℝ) * ((n : ℝ) + Real.sqrt (n : ℝ) * L * R / eps) ≤ M :=
  theorem_lower_bound μ Ralg hn hL hR heps heps_le
    (fun d ↦ (hspan d).isZeroRespecting) hres hcost

/-! ### Average cocoercivity scaling remark (Appendix C.6) -/

/-- Each component of the block-chain family is `(1 / (√n L))`-cocoercive. -/
theorem blockChainOp_component_cocoercive {n m : ℕ} {L R : ℝ}
    (hm : 0 < m) (hL : 0 ≤ L) (i : Fin n) (u v : EuclideanSpace ℝ (Fin (n * m))) :
    ‖blockChainOp n m L R i u - blockChainOp n m L R i v‖ ^ 2 ≤
      (Real.sqrt (n : ℝ) * L) * ⟪blockChainOp n m L R i u - blockChainOp n m L R i v, u - v⟫ := by
  let α : ℝ := Real.sqrt (n : ℝ) * L / 2
  have hα_nonneg : 0 ≤ α := by positivity
  rw [blockChainOp_sub hm, norm_embedBlock_sq, norm_smul, Real.norm_of_nonneg hα_nonneg, mul_pow,
    inner_embedBlock, inner_smul_left, RCLike.conj_to_real]
  have h2α : Real.sqrt (n : ℝ) * L = 2 * α := by simp only [α]; ring
  rw [h2α]
  have hdiff := two_inner_diffOp_sub_norm_sq_nonneg (extractBlock i (u - v))
  nlinarith [sq_nonneg α]

/-- Average cocoercivity of the block-chain family with parameter `L_c = √n L` (Appendix C.6):
`(1/n) ∑ᵢ ‖Fᵢ(u) - Fᵢ(v)‖² ≤ (√n L) ⟪F(u) - F(v), u - v⟫`. -/
theorem blockChainOp_avg_cocoercive {n m : ℕ} {L R : ℝ}
    (hm : 0 < m) (hL : 0 ≤ L) (u v : EuclideanSpace ℝ (Fin (n * m))) :
    ((n : ℝ)⁻¹) * ∑ i : Fin n, ‖blockChainOp n m L R i u - blockChainOp n m L R i v‖ ^ 2 ≤
      (Real.sqrt (n : ℝ) * L) *
        ⟪meanOp (blockChainOp n m L R) u - meanOp (blockChainOp n m L R) v, u - v⟫ := by
  have hsub : meanOp (blockChainOp n m L R) u - meanOp (blockChainOp n m L R) v =
      ((n : ℝ)⁻¹) • ∑ i : Fin n, (blockChainOp n m L R i u - blockChainOp n m L R i v) := by
    simp only [meanOp_apply, ← smul_sub, Finset.sum_sub_distrib]
  rw [hsub, inner_smul_left, RCLike.conj_to_real, sum_inner, ← mul_assoc,
    mul_comm (Real.sqrt (n : ℝ) * L) ((n : ℝ)⁻¹), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) n))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ blockChainOp_component_cocoercive hm hL i u v

/-- Sharpness of the average cocoercivity constant `L_c = √n L` for `m ≥ 2` (Appendix C.6):
attained with nonzero difference at `u = E_0 e_0`, `v = 0`. -/
theorem blockChainOp_avg_cocoercive_attained {n m : ℕ} {L R : ℝ}
    (hn : 0 < n) (hm : 2 ≤ m) (hL : 0 < L) :
    let u : EuclideanSpace ℝ (Fin (n * m)) :=
      embedBlock ⟨0, hn⟩ (EuclideanSpace.single (⟨0, by omega⟩ : Fin m) (1 : ℝ))
    u ≠ 0 ∧
      ((n : ℝ)⁻¹) * ∑ i : Fin n, ‖blockChainOp n m L R i u - blockChainOp n m L R i 0‖ ^ 2 =
        (Real.sqrt (n : ℝ) * L) *
          ⟪meanOp (blockChainOp n m L R) u - meanOp (blockChainOp n m L R) 0, u - 0⟫ := by
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := by omega
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single (⟨0, hm0⟩ : Fin m) (1 : ℝ)
  let u : EuclideanSpace ℝ (Fin (n * m)) := embedBlock i₀ e₀
  change u ≠ 0 ∧
    ((n : ℝ)⁻¹) * ∑ i : Fin n, ‖blockChainOp n m L R i u - blockChainOp n m L R i 0‖ ^ 2 =
      (Real.sqrt (n : ℝ) * L) *
        ⟪meanOp (blockChainOp n m L R) u - meanOp (blockChainOp n m L R) 0, u - 0⟫
  refine ⟨?_, ?_⟩
  · intro hu0
    have hnorm : ‖u‖ = 1 := by
      simp [u, norm_embedBlock, e₀]
    rw [hu0, norm_zero] at hnorm
    norm_num at hnorm
  · have hshift_e0 : shiftOp e₀ = EuclideanSpace.single (⟨1, hm1⟩ : Fin m) (1 : ℝ) := by
      ext j
      by_cases hj0 : j.1 = 0
      · have hne : j ≠ ⟨1, hm1⟩ := fun h ↦ by
          have hv : j.1 = 1 := congrArg Fin.val h
          omega
        simp [shiftOp_ofLp, hj0, hne]
      · by_cases hj1 : j.1 = 1
        · have hjeq : j = ⟨1, hm1⟩ := Fin.ext hj1
          subst hjeq
          simp [shiftOp_ofLp, e₀]
        · have hne1 : j ≠ ⟨1, hm1⟩ := fun h ↦ hj1 (congrArg Fin.val h)
          have hne0 : (⟨j.1 - 1, by omega⟩ : Fin m) ≠ ⟨0, hm0⟩ := fun h ↦ by
            have hv : j.1 - 1 = 0 := congrArg Fin.val h
            omega
          simp [shiftOp_ofLp, hj0, e₀, hne1, hne0]
    have hnorm_eq : ‖shiftOp e₀‖ ^ 2 = ‖e₀‖ ^ 2 := by
      rw [hshift_e0]
      simp [e₀]
    have hsharp : ‖diffOp e₀‖ ^ 2 = 2 * ⟪diffOp e₀, e₀⟫ := by
      have hid := two_inner_diffOp_sub_norm_sq e₀
      rw [hnorm_eq, sub_self] at hid
      linarith
    have hsub : meanOp (blockChainOp n m L R) u - meanOp (blockChainOp n m L R) 0 =
        ((n : ℝ)⁻¹) • ∑ i : Fin n, (blockChainOp n m L R i u - blockChainOp n m L R i 0) := by
      simp only [meanOp_apply, ← smul_sub, Finset.sum_sub_distrib]
    rw [hsub, inner_smul_left, RCLike.conj_to_real, sum_inner, ← mul_assoc,
      mul_comm (Real.sqrt (n : ℝ) * L) ((n : ℝ)⁻¹), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let α : ℝ := Real.sqrt (n : ℝ) * L / 2
    have hα_nonneg : 0 ≤ α := by positivity
    rw [blockChainOp_sub hm0, sub_zero, norm_embedBlock_sq, norm_smul,
      Real.norm_of_nonneg hα_nonneg, mul_pow, inner_embedBlock, inner_smul_left,
      RCLike.conj_to_real]
    have h2α : Real.sqrt (n : ℝ) * L = 2 * α := by simp only [α]; ring
    rw [h2α]
    by_cases hi : i = i₀
    · subst hi
      rw [extractBlock_embedBlock_self, hsharp]
      ring
    · rw [extractBlock_embedBlock_ne hi]
      have hd0 : diffOp (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
        ext j
        by_cases hj : j.1 = 0 <;> simp [diffOp_apply, hj]
      rw [hd0, norm_zero, inner_zero_left]
      ring

end

end Papers.arxiv_2610_05038
