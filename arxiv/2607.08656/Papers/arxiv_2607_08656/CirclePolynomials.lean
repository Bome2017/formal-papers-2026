module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaume de Dios Pont, Lukas Liehr,
   Mitchell A. Taylor, "Cantor measures with odd base do not admit Fourier frames",
   arXiv:2607.08656, https://arxiv.org/abs/2607.08656. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2607_08656/README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Circle Polynomials and Trigonometric Estimates for Odd-Base Cantor Measures

Elementary trigonometric estimates, base-$b$ `{0, 1}`-digit expansions, and circle test
polynomials on $\mathbb{T} = \mathbb{R} / \mathbb{Z}$ (`AddCircle (1 : ℝ)`) used in the proof
that odd-base Cantor measures do not admit Fourier frames (`arXiv:2607.08656`).

## Main declarations

- **Trigonometric inequality**:
  - `Papers.arxiv_2607_08656.CantorFourier.abs_sin_nat_mul_le`: bound $|\sin(nt)| \le n |\sin t|$
    for $n \in \mathbb{N}$.
  - `Papers.arxiv_2607_08656.CantorFourier.cos_sq_ge_inv_sq_mul_sin_sq_mul_cos_sq_mul`:
    $\cos^2 x \ge b^{-2} \sin^2 x \cos^2(bx)$ for odd $b \in \mathbb{N}$.
  - `Papers.arxiv_2607_08656.CantorFourier.not_trig_ineq_two`: sharpness witness at $b = 2$
    (via $x = \pi/2$).
- **Base-$b$ `{0, 1}`-digit bijection**:
  - `Papers.arxiv_2607_08656.CantorFourier.digitWordToNat`,
    `Papers.arxiv_2607_08656.CantorFourier.digitSet`,
    `Papers.arxiv_2607_08656.CantorFourier.digitSet_zero`,
    `Papers.arxiv_2607_08656.CantorFourier.digitWordToNat_mem_digitSet`,
    `Papers.arxiv_2607_08656.CantorFourier.digitWordToNat_injective`,
    `Papers.arxiv_2607_08656.CantorFourier.card_digitSet`,
    `Papers.arxiv_2607_08656.CantorFourier.digitWordEquiv`,
    `Papers.arxiv_2607_08656.CantorFourier.digitWordToNat_digitWordEquiv_symm`.
  - `Papers.arxiv_2607_08656.CantorFourier.digitSet_succ_eq_union`,
    `Papers.arxiv_2607_08656.CantorFourier.disjoint_mul_digitSet_one_add_mul_digitSet`,
    `Papers.arxiv_2607_08656.CantorFourier.pow_mul_sum_two_mul_div_eq`.
- **Circle functions & test polynomials**:
  - `Papers.arxiv_2607_08656.CantorFourier.cosSqPi`,
    `Papers.arxiv_2607_08656.CantorFourier.cosSqPi_coe`,
    `Papers.arxiv_2607_08656.CantorFourier.cosSqPi_nonneg`,
    `Papers.arxiv_2607_08656.CantorFourier.cosSqPi_le_one`,
    `Papers.arxiv_2607_08656.CantorFourier.continuous_cosSqPi`,
    `Papers.arxiv_2607_08656.CantorFourier.four_mul_cosSqPi_eq_norm_sq`,
    `Papers.arxiv_2607_08656.CantorFourier.four_mul_cosSqPi_nsmul`.
  - `Papers.arxiv_2607_08656.CantorFourier.circleDigitPoly`,
    `Papers.arxiv_2607_08656.CantorFourier.circleDigitPoly_eq_prod`.
  - `Papers.arxiv_2607_08656.CantorFourier.testPoly`,
    `Papers.arxiv_2607_08656.CantorFourier.oneAddFourierNegMulTestPoly`,
    `Papers.arxiv_2607_08656.CantorFourier.testPolyLp`,
    `Papers.arxiv_2607_08656.CantorFourier.oneAddFourierNegMulTestPolyLp`,
    `Papers.arxiv_2607_08656.CantorFourier.testPolyCoeff`,
    `Papers.arxiv_2607_08656.CantorFourier.modulatedTestPolyCoeff`,
    `Papers.arxiv_2607_08656.CantorFourier.testPoly_eq_sum_digitSet`,
    `Papers.arxiv_2607_08656.CantorFourier.oneAddFourierNegMulTestPoly_eq_sum_digitSet`.
  - `Papers.arxiv_2607_08656.CantorFourier.norm_testPolyLp_sq`,
    `Papers.arxiv_2607_08656.CantorFourier.norm_testPolyLp`,
    `Papers.arxiv_2607_08656.CantorFourier.norm_oneAddFourierNegMulTestPolyLp_sq`,
    `Papers.arxiv_2607_08656.CantorFourier.norm_testPoly_sq_eq_prod`,
    `Papers.arxiv_2607_08656.CantorFourier.norm_testPoly_sq_le`.

## Source correspondence

From `paper.tex`:
- Section 3, Lemma 3.2 (`\label{lemma:trig}`, lines 356–360):
  `Papers.arxiv_2607_08656.CantorFourier.abs_sin_nat_mul_le`,
  `Papers.arxiv_2607_08656.CantorFourier.cos_sq_ge_inv_sq_mul_sin_sq_mul_cos_sq_mul`,
  and the even-base counterexample `Papers.arxiv_2607_08656.CantorFourier.not_trig_ineq_two`.
- Section 3, Lemma 3.4 (`\label{lma:q}`, lines 426–477):
  `Papers.arxiv_2607_08656.CantorFourier.digitWordToNat`,
  `Papers.arxiv_2607_08656.CantorFourier.digitSet`,
  `Papers.arxiv_2607_08656.CantorFourier.digitWordEquiv`,
  `Papers.arxiv_2607_08656.CantorFourier.card_digitSet`,
  `Papers.arxiv_2607_08656.CantorFourier.digitSet_succ_eq_union`,
  `Papers.arxiv_2607_08656.CantorFourier.disjoint_mul_digitSet_one_add_mul_digitSet`, and
  `Papers.arxiv_2607_08656.CantorFourier.pow_mul_sum_two_mul_div_eq`.
- Section 4, Proposition 4.1(1)–(2) (`\label{prop:test-polynomials}`, `\label{eq:pn-product}`,
  lines 622–699): `Papers.arxiv_2607_08656.CantorFourier.circleDigitPoly`,
  `Papers.arxiv_2607_08656.CantorFourier.circleDigitPoly_eq_prod`,
  `Papers.arxiv_2607_08656.CantorFourier.testPoly`,
  `Papers.arxiv_2607_08656.CantorFourier.oneAddFourierNegMulTestPoly`,
  `Papers.arxiv_2607_08656.CantorFourier.testPolyLp`,
  `Papers.arxiv_2607_08656.CantorFourier.oneAddFourierNegMulTestPolyLp`,
  `Papers.arxiv_2607_08656.CantorFourier.testPoly_eq_sum_digitSet`,
  `Papers.arxiv_2607_08656.CantorFourier.oneAddFourierNegMulTestPoly_eq_sum_digitSet`,
  `Papers.arxiv_2607_08656.CantorFourier.norm_testPolyLp_sq`,
  `Papers.arxiv_2607_08656.CantorFourier.norm_testPolyLp`,
  `Papers.arxiv_2607_08656.CantorFourier.norm_oneAddFourierNegMulTestPolyLp_sq`, and
  `Papers.arxiv_2607_08656.CantorFourier.norm_testPoly_sq_eq_prod`. (Equation `\label{eq:F-product}`
  depends on the Cantor measure Fourier transform and lies outside this module.)
-/

@[expose] public section

namespace Papers.arxiv_2607_08656.CantorFourier

section TrigInequality

private theorem sin_add_nat_mul_pi_sq (y : ℝ) (k : ℕ) :
    Real.sin (y + k * Real.pi) ^ 2 = Real.sin y ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.sin_add_pi, neg_sq, ih]

/-- For every natural number `n` and real number `t`, `|sin (n * t)| ≤ n * |sin t|`. -/
theorem abs_sin_nat_mul_le (n : ℕ) (t : ℝ) : |Real.sin (n * t)| ≤ n * |Real.sin t| := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
      calc
        |Real.sin (n * t) * Real.cos t + Real.cos (n * t) * Real.sin t|
          ≤ |Real.sin (n * t) * Real.cos t| + |Real.cos (n * t) * Real.sin t| := abs_add_le _ _
        _ = |Real.sin (n * t)| * |Real.cos t| + |Real.cos (n * t)| * |Real.sin t| := by
            rw [abs_mul, abs_mul]
        _ ≤ (n * |Real.sin t|) * 1 + 1 * |Real.sin t| := by
            gcongr
            · exact Real.abs_cos_le_one t
            · exact Real.abs_cos_le_one (n * t)
        _ = (n + 1 : ℝ) * |Real.sin t| := by ring

/-- For any odd natural number `b` and any real `x`,
`(b : ℝ)⁻¹ ^ 2 * sin x ^ 2 * cos (b * x) ^ 2 ≤ cos x ^ 2`. -/
theorem cos_sq_ge_inv_sq_mul_sin_sq_mul_cos_sq_mul {b : ℕ} (hb_odd : Odd b) (x : ℝ) :
    (b : ℝ)⁻¹ ^ 2 * Real.sin x ^ 2 * Real.cos (b * x) ^ 2 ≤ Real.cos x ^ 2 := by
  obtain ⟨k, rfl⟩ := hb_odd
  let t : ℝ := Real.pi / 2 - x
  have hcos_sq : Real.cos x ^ 2 = Real.sin t ^ 2 := by
    dsimp [t]
    rw [Real.sin_pi_div_two_sub]
  have hcos_mul_sq : Real.cos ((2 * k + 1 : ℕ) * x) ^ 2 = Real.sin ((2 * k + 1 : ℕ) * t) ^ 2 := by
    have hshift :
        (2 * k + 1 : ℕ) * t = (Real.pi / 2 - (2 * k + 1 : ℕ) * x) + (k : ℝ) * Real.pi := by
      dsimp [t]
      push_cast
      ring
    rw [hshift, sin_add_nat_mul_pi_sq, Real.sin_pi_div_two_sub]
  have hsin_bound :
      Real.sin ((2 * k + 1 : ℕ) * t) ^ 2 ≤ ((2 * k + 1 : ℕ) : ℝ) ^ 2 * Real.sin t ^ 2 := by
    have habs := abs_sin_nat_mul_le (2 * k + 1) t
    have hsq : |Real.sin ((2 * k + 1 : ℕ) * t)| ^ 2 ≤ (((2 * k + 1 : ℕ) : ℝ) * |Real.sin t|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    simpa [sq_abs, mul_pow] using hsq
  have hb_ne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hinv_bound :
      ((2 * k + 1 : ℕ) : ℝ)⁻¹ ^ 2 * Real.sin ((2 * k + 1 : ℕ) * t) ^ 2 ≤ Real.sin t ^ 2 := by
    calc
      ((2 * k + 1 : ℕ) : ℝ)⁻¹ ^ 2 * Real.sin ((2 * k + 1 : ℕ) * t) ^ 2
        ≤ ((2 * k + 1 : ℕ) : ℝ)⁻¹ ^ 2 * (((2 * k + 1 : ℕ) : ℝ) ^ 2 * Real.sin t ^ 2) := by
            gcongr
      _ = Real.sin t ^ 2 := by
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hb_ne, one_pow, one_mul]
  calc
    ((2 * k + 1 : ℕ) : ℝ)⁻¹ ^ 2 * Real.sin x ^ 2 * Real.cos ((2 * k + 1 : ℕ) * x) ^ 2
      = Real.sin x ^ 2 *
          (((2 * k + 1 : ℕ) : ℝ)⁻¹ ^ 2 * Real.sin ((2 * k + 1 : ℕ) * t) ^ 2) := by
          rw [hcos_mul_sq]; ring
    _ ≤ 1 * Real.sin t ^ 2 :=
          mul_le_mul (Real.sin_sq_le_one x) hinv_bound (by positivity) zero_le_one
    _ = Real.cos x ^ 2 := by rw [one_mul, hcos_sq]

/-- Sharpness witness for the oddness hypothesis: the trigonometric inequality fails at `b = 2`
(as witnessed by `x = π / 2`). -/
theorem not_trig_ineq_two :
    ¬ ∀ x : ℝ, (2 : ℝ)⁻¹ ^ 2 * Real.sin x ^ 2 * Real.cos (2 * x) ^ 2 ≤ Real.cos x ^ 2 := by
  intro h
  have hpi := h (Real.pi / 2)
  have htwo : 2 * (Real.pi / 2) = Real.pi := by ring
  rw [Real.sin_pi_div_two, Real.cos_pi_div_two, htwo, Real.cos_pi] at hpi
  norm_num at hpi

end TrigInequality

section BaseBDigits

/-- The natural number encoded by a `{0, 1}`-digit word `η : Fin m → Fin 2` in base `b`,
with most significant digit `η 0` and least significant digit `η (m - 1)`. -/
def digitWordToNat (b : ℕ) {m : ℕ} (η : Fin m → Fin 2) : ℕ :=
  ∑ j : Fin m, (η j : ℕ) * b ^ (m - 1 - j.1)

/-- Definitional unfolding of `digitWordToNat`. -/
theorem digitWordToNat_def (b : ℕ) {m : ℕ} (η : Fin m → Fin 2) :
    digitWordToNat b η = ∑ j : Fin m, (η j : ℕ) * b ^ (m - 1 - j.1) :=
  rfl

/-- `digitWordToNat` on the empty word evaluates to `0`. -/
@[simp]
theorem digitWordToNat_zero (b : ℕ) (η : Fin 0 → Fin 2) : digitWordToNat b η = 0 := by
  simp [digitWordToNat_def]

/-- Recurrence splitting off the least significant digit of `digitWordToNat`. -/
theorem digitWordToNat_succ (b m : ℕ) (η : Fin (m + 1) → Fin 2) :
    digitWordToNat b η =
      (η (Fin.last m) : ℕ) + b * digitWordToNat b (fun i : Fin m ↦ η i.castSucc) := by
  rw [digitWordToNat_def, Fin.sum_univ_castSucc, digitWordToNat_def, Finset.mul_sum]
  have hhead :
      ∑ i : Fin m, (η i.castSucc : ℕ) * b ^ (m + 1 - 1 - (i.castSucc : Fin (m + 1)).1) =
        ∑ i : Fin m, b * ((η i.castSucc : ℕ) * b ^ (m - 1 - i.1)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp : m + 1 - 1 - (i.castSucc : Fin (m + 1)).1 = (m - 1 - i.1) + 1 := by
      rw [Fin.val_castSucc]
      omega
    rw [hexp, pow_succ]
    ring
  have hlast : (η (Fin.last m) : ℕ) * b ^ (m + 1 - 1 - (Fin.last m).1) = (η (Fin.last m) : ℕ) := by
    simp
  rw [hhead, hlast, add_comm]

/-- Recurrence evaluating `digitWordToNat` on `Fin.snoc η d`. -/
@[simp]
theorem digitWordToNat_snoc (b m : ℕ) (η : Fin m → Fin 2) (d : Fin 2) :
    digitWordToNat b (Fin.snoc η d) = (d : ℕ) + b * digitWordToNat b η := by
  rw [digitWordToNat_succ]
  simp

/-- The finite set of natural numbers with `m` base-`b` digits in `{0, 1}`. -/
def digitSet (b m : ℕ) : Finset ℕ :=
  Finset.univ.image (digitWordToNat b (m := m))

/-- Definitional unfolding of `digitSet`. -/
theorem digitSet_def (b m : ℕ) :
    digitSet b m = Finset.univ.image (digitWordToNat b (m := m)) :=
  rfl

/-- At length `0`, `digitSet b 0` is `{0}`. -/
@[simp]
theorem digitSet_zero (b : ℕ) : digitSet b 0 = {0} := by
  ext q
  simp [digitSet_def]

/-- Every `digitWordToNat b η` belongs to `digitSet b m`. -/
theorem digitWordToNat_mem_digitSet {b m : ℕ} (η : Fin m → Fin 2) :
    digitWordToNat b η ∈ digitSet b m :=
  Finset.mem_image_of_mem _ (Finset.mem_univ η)

/-- Membership characterization for `digitSet b m`. -/
theorem mem_digitSet_iff {b m q : ℕ} :
    q ∈ digitSet b m ↔ ∃ η : Fin m → Fin 2, digitWordToNat b η = q := by
  simp [digitSet_def]

/-- For `1 < b`, `digitWordToNat b` is injective on `Fin m → Fin 2`. -/
theorem digitWordToNat_injective {b m : ℕ} (hb : 1 < b) :
    Function.Injective (digitWordToNat b (m := m)) := by
  induction m with
  | zero =>
      intro η₁ η₂ _
      exact funext fun j ↦ Fin.elim0 j
  | succ m ih =>
      intro η₁ η₂ h
      rw [digitWordToNat_succ, digitWordToNat_succ] at h
      have h1 : (η₁ (Fin.last m) : ℕ) < b := lt_of_lt_of_le (η₁ (Fin.last m)).isLt hb
      have h2 : (η₂ (Fin.last m) : ℕ) < b := lt_of_lt_of_le (η₂ (Fin.last m)).isLt hb
      have hmod := congrArg (· % b) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
      have hlast : η₁ (Fin.last m) = η₂ (Fin.last m) := Fin.ext hmod
      have hdiv := congrArg (· / b) h
      have hb_pos : 0 < b := lt_trans Nat.zero_lt_one hb
      simp only [Nat.add_mul_div_left _ _ hb_pos, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2,
        zero_add] at hdiv
      have hinit : (fun i : Fin m ↦ η₁ i.castSucc) = (fun i : Fin m ↦ η₂ i.castSucc) := ih hdiv
      funext j
      refine Fin.lastCases ?_ (fun i ↦ congrFun hinit i) j
      exact hlast

/-- For `1 < b`, `digitSet b m` has cardinality `2 ^ m`. -/
theorem card_digitSet {b : ℕ} (hb : 1 < b) (m : ℕ) : (digitSet b m).card = 2 ^ m := by
  rw [digitSet_def, Finset.card_image_of_injective _ (digitWordToNat_injective hb),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- For `1 < b`, `digitWordToNat b` induces a bijection from `Fin m → Fin 2` onto
`{q : ℕ // q ∈ digitSet b m}`. -/
noncomputable def digitWordEquiv (b : ℕ) (hb : 1 < b) (m : ℕ) :
    (Fin m → Fin 2) ≃ {q : ℕ // q ∈ digitSet b m} :=
  Equiv.ofBijective
    (fun η ↦ ⟨digitWordToNat b η, digitWordToNat_mem_digitSet η⟩)
    ⟨fun _ _ h ↦ digitWordToNat_injective hb (congrArg Subtype.val h),
     fun ⟨q, hq⟩ ↦ by
       rw [mem_digitSet_iff] at hq
       obtain ⟨η, rfl⟩ := hq
       exact ⟨η, rfl⟩⟩

/-- Forward evaluation of `digitWordEquiv`. -/
@[simp]
theorem digitWordEquiv_apply (b : ℕ) (hb : 1 < b) (m : ℕ) (η : Fin m → Fin 2) :
    digitWordEquiv b hb m η = ⟨digitWordToNat b η, digitWordToNat_mem_digitSet η⟩ :=
  rfl

/-- Inverse evaluation of `digitWordEquiv` recovers the target natural number. -/
@[simp]
theorem digitWordToNat_digitWordEquiv_symm (b : ℕ) (hb : 1 < b) (m : ℕ)
    (q : {q : ℕ // q ∈ digitSet b m}) :
    digitWordToNat b ((digitWordEquiv b hb m).symm q) = q.1 :=
  congrArg Subtype.val ((digitWordEquiv b hb m).apply_symm_apply q)

/-- Left inverse identity for `digitWordEquiv` on `digitWordToNat b η`. -/
@[simp]
theorem digitWordEquiv_symm_digitWordToNat (b : ℕ) (hb : 1 < b) (m : ℕ) (η : Fin m → Fin 2) :
    (digitWordEquiv b hb m).symm ⟨digitWordToNat b η, digitWordToNat_mem_digitSet η⟩ = η :=
  (digitWordEquiv b hb m).symm_apply_apply η

/-- Recursive decomposition `Q_{m+1} = b Q_m ∪ (1 + b Q_m)` for `digitSet`. -/
theorem digitSet_succ_eq_union (b m : ℕ) :
    digitSet b (m + 1) =
      (digitSet b m).image (fun q ↦ b * q) ∪ (digitSet b m).image (fun q ↦ 1 + b * q) := by
  ext q
  simp only [Finset.mem_union, Finset.mem_image, mem_digitSet_iff]
  constructor
  · rintro ⟨η, rfl⟩
    rw [digitWordToNat_succ]
    set q0 := digitWordToNat b (fun i : Fin m ↦ η i.castSucc)
    have hq0 : ∃ η0 : Fin m → Fin 2, digitWordToNat b η0 = q0 := ⟨_, rfl⟩
    have hval : (η (Fin.last m) : ℕ) = 0 ∨ (η (Fin.last m) : ℕ) = 1 := by omega
    rcases hval with h0 | h1
    · left
      exact ⟨q0, hq0, by simp [h0]⟩
    · right
      exact ⟨q0, hq0, by simp [h1]⟩
  · rintro (⟨q0, ⟨η0, rfl⟩, rfl⟩ | ⟨q0, ⟨η0, rfl⟩, rfl⟩)
    · refine ⟨Fin.snoc η0 0, ?_⟩
      simp
    · refine ⟨Fin.snoc η0 1, ?_⟩
      simp

/-- For `1 < b`, the images `(digitSet b m).image (b * ·)` and `(digitSet b m).image (1 + b * ·)`
are disjoint. -/
theorem disjoint_mul_digitSet_one_add_mul_digitSet {b : ℕ} (hb : 1 < b) (m : ℕ) :
    Disjoint ((digitSet b m).image (fun q ↦ b * q))
      ((digitSet b m).image (fun q ↦ 1 + b * q)) := by
  rw [Finset.disjoint_left]
  rintro x hx1 hx2
  rw [Finset.mem_image] at hx1 hx2
  obtain ⟨q1, -, rfl⟩ := hx1
  obtain ⟨q2, -, hEq⟩ := hx2
  have hmod := congrArg (· % b) hEq
  simp [Nat.mul_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb] at hmod

/-- Algebraic scaling identity connecting base-`b` cylinder endpoints `a_η` to `digitWordToNat`. -/
theorem pow_mul_sum_two_mul_div_eq (b : ℕ) (hb : b ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (η : Fin (n - 1) → Fin 2) :
    (b : ℝ) ^ n * (∑ j : Fin (n - 1), 2 * ((η j : ℕ) : ℝ) / (b : ℝ) ^ (j.1 + 1)) =
      2 * b * (digitWordToNat b η : ℝ) := by
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  rw [Finset.mul_sum, digitWordToNat_def, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : (b : ℝ) ^ n = (b : ℝ) * (b : ℝ) ^ (n - 1 - 1 - j.1) * (b : ℝ) ^ (j.1 + 1) := by
    rw [mul_assoc, ← pow_add, ← pow_succ']
    congr 1
    omega
  rw [hpow, Nat.cast_mul, Nat.cast_pow]
  have hden : (b : ℝ) ^ (j.1 + 1) ≠ 0 := pow_ne_zero _ hbR
  field_simp [hden]

end BaseBDigits

section CirclePolynomials

open MeasureTheory

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The circle function `z ↦ cos^2 (π z)` on `AddCircle (1 : ℝ)`. -/
noncomputable def cosSqPi (z : AddCircle (1 : ℝ)) : ℝ :=
  (1 + (fourier 1 z).re) / 2

/-- Definitional unfolding of `cosSqPi`. -/
theorem cosSqPi_def (z : AddCircle (1 : ℝ)) :
    cosSqPi z = (1 + (fourier 1 z).re) / 2 :=
  rfl

/-- Evaluation of `cosSqPi` on coerced real numbers. -/
@[simp]
theorem cosSqPi_coe (u : ℝ) : cosSqPi (u : AddCircle (1 : ℝ)) = Real.cos (Real.pi * u) ^ 2 := by
  rw [cosSqPi_def, fourier_coe_apply]
  have hexp :
      (2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑u / ↑(1 : ℝ) : ℂ) =
        ↑(2 * (Real.pi * u)) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, add_zero, Real.cos_sq]
  ring

/-- Nonnegativity of `cosSqPi`. -/
theorem cosSqPi_nonneg (z : AddCircle (1 : ℝ)) : 0 ≤ cosSqPi z := by
  induction z using QuotientAddGroup.induction_on
  rw [cosSqPi_coe]
  exact sq_nonneg _

/-- Upper bound `cosSqPi z ≤ 1`. -/
theorem cosSqPi_le_one (z : AddCircle (1 : ℝ)) : cosSqPi z ≤ 1 := by
  induction z using QuotientAddGroup.induction_on
  rw [cosSqPi_coe]
  exact Real.cos_sq_le_one _

/-- Continuity of `cosSqPi`. -/
@[fun_prop]
theorem continuous_cosSqPi : Continuous cosSqPi := by
  change Continuous fun z : AddCircle (1 : ℝ) ↦ (1 + (fourier 1 z).re) / 2
  fun_prop

/-- Identity `4 * cos^2 (π z) = ‖1 + e^{-2π i z}‖^2`. -/
theorem four_mul_cosSqPi_eq_norm_sq (z : AddCircle (1 : ℝ)) :
    4 * cosSqPi z = ‖1 + fourier (-1 : ℤ) z‖ ^ 2 := by
  induction z using QuotientAddGroup.induction_on with | _ u
  rw [cosSqPi_coe, fourier_coe_apply]
  have hexp :
      (2 * ↑Real.pi * Complex.I * ↑(-1 : ℤ) * ↑u / ↑(1 : ℝ) : ℂ) =
        ↑(-(2 * (Real.pi * u))) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, Complex.add_im, Complex.one_im, Complex.mul_im, zero_add]
  have hcos : Real.cos (-(2 * (Real.pi * u))) = Real.cos (2 * (Real.pi * u)) := Real.cos_neg _
  have hsin : Real.sin (-(2 * (Real.pi * u))) = -Real.sin (2 * (Real.pi * u)) := Real.sin_neg _
  rw [hcos, hsin, Real.cos_two_mul]
  have hcs := Real.sin_sq_add_cos_sq (2 * (Real.pi * u))
  rw [Real.cos_two_mul] at hcs
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi * u)]

private theorem fourier_neg_nat_eq_fourier_neg_one_nsmul (m : ℕ) (z : AddCircle (1 : ℝ)) :
    fourier (-(m : ℤ)) z = fourier (-1 : ℤ) (m • z) := by
  simp only [fourier_apply]
  rw [show (-(m : ℤ)) = (-1 : ℤ) * (m : ℤ) by ring, mul_smul, Nat.cast_smul_eq_nsmul]

/-- Scaled identity `4 * cos^2 (π m z) = ‖1 + e^{-2π i m z}‖^2`. -/
theorem four_mul_cosSqPi_nsmul (m : ℕ) (z : AddCircle (1 : ℝ)) :
    4 * cosSqPi (m • z) = ‖1 + fourier (-(m : ℤ)) z‖ ^ 2 := by
  rw [fourier_neg_nat_eq_fourier_neg_one_nsmul, four_mul_cosSqPi_eq_norm_sq]

/-- The digit exponential sum `D_m(z) = ∑ q ∈ digitSet b m, e^{-2π i q z}` as a continuous map
on `AddCircle (1 : ℝ)`. -/
noncomputable def circleDigitPoly (b m : ℕ) : C(AddCircle (1 : ℝ), ℂ) :=
  ∑ q ∈ digitSet b m, fourier (-(q : ℤ))

/-- Definitional unfolding of `circleDigitPoly`. -/
theorem circleDigitPoly_def (b m : ℕ) :
    circleDigitPoly b m = ∑ q ∈ digitSet b m, fourier (-(q : ℤ)) :=
  rfl

/-- Pointwise evaluation of `circleDigitPoly`. -/
@[simp]
theorem circleDigitPoly_apply (b m : ℕ) (z : AddCircle (1 : ℝ)) :
    circleDigitPoly b m z = ∑ q ∈ digitSet b m, fourier (-(q : ℤ)) z := by
  simp [circleDigitPoly]

private theorem fourier_neg_mul_eq_nsmul (b q : ℕ) (z : AddCircle (1 : ℝ)) :
    fourier (-((b * q : ℕ) : ℤ)) z = fourier (-(q : ℤ)) (b • z) := by
  simp only [fourier_apply]
  rw [show (-((b * q : ℕ) : ℤ)) = (-(q : ℤ)) * (b : ℤ) by push_cast; ring,
    mul_smul, Nat.cast_smul_eq_nsmul]

private theorem circleDigitPoly_succ {b : ℕ} (hb : 1 < b) (m : ℕ) (z : AddCircle (1 : ℝ)) :
    circleDigitPoly b (m + 1) z =
      (1 + fourier (-1 : ℤ) z) * circleDigitPoly b m (b • z) := by
  have hb_ne : b ≠ 0 := by omega
  have hinj1 : Function.Injective (fun q : ℕ ↦ b * q) := mul_right_injective₀ hb_ne
  have hinj2 : Function.Injective (fun q : ℕ ↦ 1 + b * q) := (add_right_injective 1).comp hinj1
  rw [circleDigitPoly_apply, digitSet_succ_eq_union,
    Finset.sum_union (disjoint_mul_digitSet_one_add_mul_digitSet hb m),
    Finset.sum_image (fun x _ y _ h ↦ hinj1 h),
    Finset.sum_image (fun x _ y _ h ↦ hinj2 h)]
  have h1 :
      ∑ q ∈ digitSet b m, fourier (-((b * q : ℕ) : ℤ)) z =
        circleDigitPoly b m (b • z) := by
    rw [circleDigitPoly_apply]
    refine Finset.sum_congr rfl fun q _ ↦ fourier_neg_mul_eq_nsmul b q z
  have h2 :
      ∑ q ∈ digitSet b m, fourier (-((1 + b * q : ℕ) : ℤ)) z =
        fourier (-1 : ℤ) z * circleDigitPoly b m (b • z) := by
    rw [circleDigitPoly_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hexp : (-((1 + b * q : ℕ) : ℤ)) = (-1 : ℤ) + (-((b * q : ℕ) : ℤ)) := by
      push_cast
      ring
    rw [hexp, fourier_add, fourier_neg_mul_eq_nsmul]
  rw [h1, h2, add_mul, one_mul]

/-- Product factorization of `circleDigitPoly` for `1 < b`. -/
theorem circleDigitPoly_eq_prod {b m : ℕ} (hb : 1 < b) (z : AddCircle (1 : ℝ)) :
    circleDigitPoly b m z =
      ∏ r ∈ Finset.range m, (1 + fourier (-((b ^ r : ℕ) : ℤ)) z) := by
  induction m generalizing z with
  | zero => simp [circleDigitPoly_apply]
  | succ m ih =>
      rw [circleDigitPoly_succ hb, ih (b • z), Finset.prod_range_succ', mul_comm]
      simp only [pow_zero, Nat.cast_one]
      congr 1
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hpow : b ^ (r + 1) = b * b ^ r := by ring
      rw [hpow, fourier_neg_mul_eq_nsmul]

/-- Normalized test polynomial `p_n(z) = 2^{-(n-2)/2} D_{n-2}(b z)` as a continuous function
on `AddCircle (1 : ℝ)`. -/
noncomputable def testPoly (b n : ℕ) : C(AddCircle (1 : ℝ), ℂ) :=
  (((Real.sqrt 2)⁻¹ ^ (n - 2) : ℝ) : ℂ) •
    (circleDigitPoly b (n - 2)).comp
      (ContinuousMap.mk (fun z : AddCircle (1 : ℝ) ↦ b • z) (continuous_nsmul b))

/-- Definitional unfolding of `testPoly`. -/
theorem testPoly_def (b n : ℕ) :
    testPoly b n =
      (((Real.sqrt 2)⁻¹ ^ (n - 2) : ℝ) : ℂ) •
        (circleDigitPoly b (n - 2)).comp
          (ContinuousMap.mk (fun z : AddCircle (1 : ℝ) ↦ b • z) (continuous_nsmul b)) :=
  rfl

/-- Pointwise evaluation of `testPoly`. -/
@[simp]
theorem testPoly_apply (b n : ℕ) (z : AddCircle (1 : ℝ)) :
    testPoly b n z = (((Real.sqrt 2)⁻¹ ^ (n - 2) : ℝ) : ℂ) * circleDigitPoly b (n - 2) (b • z) :=
  rfl

/-- Modulated test polynomial `(1 + e^{-2π i z}) p_n(z)` on `AddCircle (1 : ℝ)`. -/
noncomputable def oneAddFourierNegMulTestPoly (b n : ℕ) : C(AddCircle (1 : ℝ), ℂ) :=
  (1 + fourier (-1 : ℤ)) * testPoly b n

/-- Definitional unfolding of `oneAddFourierNegMulTestPoly`. -/
theorem oneAddFourierNegMulTestPoly_def (b n : ℕ) :
    oneAddFourierNegMulTestPoly b n = (1 + fourier (-1 : ℤ)) * testPoly b n :=
  rfl

/-- Pointwise evaluation of `oneAddFourierNegMulTestPoly`. -/
@[simp]
theorem oneAddFourierNegMulTestPoly_apply (b n : ℕ) (z : AddCircle (1 : ℝ)) :
    oneAddFourierNegMulTestPoly b n z = (1 + fourier (-1 : ℤ) z) * testPoly b n z :=
  rfl

/-- `testPoly b n` embedded into `L^2(AddCircle 1, haarAddCircle)`. -/
noncomputable def testPolyLp (b n : ℕ) :
    Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) :=
  ContinuousMap.toLp 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) ℂ (testPoly b n)

/-- Definitional unfolding of `testPolyLp`. -/
theorem testPolyLp_def (b n : ℕ) :
    testPolyLp b n =
      ContinuousMap.toLp 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) ℂ (testPoly b n) :=
  rfl

/-- `oneAddFourierNegMulTestPoly b n` embedded into `L^2(AddCircle 1, haarAddCircle)`. -/
noncomputable def oneAddFourierNegMulTestPolyLp (b n : ℕ) :
    Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) :=
  ContinuousMap.toLp 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) ℂ
    (oneAddFourierNegMulTestPoly b n)

/-- Definitional unfolding of `oneAddFourierNegMulTestPolyLp`. -/
theorem oneAddFourierNegMulTestPolyLp_def (b n : ℕ) :
    oneAddFourierNegMulTestPolyLp b n =
      ContinuousMap.toLp 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) ℂ
        (oneAddFourierNegMulTestPoly b n) :=
  rfl

/-- Coefficient of `e^{-2π i q z}` in the expansion of `testPoly b n` over `digitSet b (n - 1)`. -/
noncomputable def testPolyCoeff (b n : ℕ) (q : ℕ) : ℂ :=
  if q ∈ (digitSet b (n - 2)).image (fun r ↦ b * r) then
    (((Real.sqrt 2)⁻¹ ^ (n - 2) : ℝ) : ℂ)
  else
    0

/-- Definitional unfolding of `testPolyCoeff`. -/
theorem testPolyCoeff_def (b n q : ℕ) :
    testPolyCoeff b n q =
      if q ∈ (digitSet b (n - 2)).image (fun r ↦ b * r) then
        (((Real.sqrt 2)⁻¹ ^ (n - 2) : ℝ) : ℂ)
      else
        0 :=
  rfl

/-- Value of `testPolyCoeff` on the shifted digit set `(digitSet b (n - 2)).image (b * ·)`. -/
theorem testPolyCoeff_of_mem {b n q : ℕ}
    (hq : q ∈ (digitSet b (n - 2)).image (fun r ↦ b * r)) :
    testPolyCoeff b n q = (((Real.sqrt 2)⁻¹ ^ (n - 2) : ℝ) : ℂ) := by
  simp [testPolyCoeff_def, hq]

/-- Value of `testPolyCoeff` outside `(digitSet b (n - 2)).image (b * ·)`. -/
theorem testPolyCoeff_of_notMem {b n q : ℕ}
    (hq : q ∉ (digitSet b (n - 2)).image (fun r ↦ b * r)) :
    testPolyCoeff b n q = 0 := by
  simp [testPolyCoeff_def, hq]

/-- Coefficient of `e^{-2π i q z}` in the expansion of `oneAddFourierNegMulTestPoly b n`
over `digitSet b (n - 1)`. -/
noncomputable def modulatedTestPolyCoeff (b n : ℕ) (q : ℕ) : ℂ :=
  if q ∈ digitSet b (n - 1) then (((Real.sqrt 2)⁻¹ ^ (n - 2) : ℝ) : ℂ) else 0

/-- Definitional unfolding of `modulatedTestPolyCoeff`. -/
theorem modulatedTestPolyCoeff_def (b n q : ℕ) :
    modulatedTestPolyCoeff b n q =
      if q ∈ digitSet b (n - 1) then (((Real.sqrt 2)⁻¹ ^ (n - 2) : ℝ) : ℂ) else 0 :=
  rfl

/-- Value of `modulatedTestPolyCoeff` on `digitSet b (n - 1)`. -/
theorem modulatedTestPolyCoeff_of_mem {b n q : ℕ} (hq : q ∈ digitSet b (n - 1)) :
    modulatedTestPolyCoeff b n q = (((Real.sqrt 2)⁻¹ ^ (n - 2) : ℝ) : ℂ) := by
  simp [modulatedTestPolyCoeff_def, hq]

/-- Value of `modulatedTestPolyCoeff` outside `digitSet b (n - 1)`. -/
theorem modulatedTestPolyCoeff_of_notMem {b n q : ℕ} (hq : q ∉ digitSet b (n - 1)) :
    modulatedTestPolyCoeff b n q = 0 := by
  simp [modulatedTestPolyCoeff_def, hq]

/-- Frequency expansion of `testPoly b n` over `digitSet b (n - 1)`. -/
theorem testPoly_eq_sum_digitSet {b n : ℕ} (hb : 1 < b) (hn : 2 ≤ n) :
    testPoly b n =
      ∑ q ∈ digitSet b (n - 1), testPolyCoeff b n q • fourier (-(q : ℤ)) := by
  have hn1 : n - 1 = (n - 2) + 1 := by omega
  have hb_ne : b ≠ 0 := by omega
  have hinj : Function.Injective (fun r : ℕ ↦ b * r) := mul_right_injective₀ hb_ne
  ext z
  simp only [testPoly_apply, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [hn1, digitSet_succ_eq_union,
    Finset.sum_union (disjoint_mul_digitSet_one_add_mul_digitSet hb (n - 2))]
  have hzero :
      ∑ q ∈ (digitSet b (n - 2)).image (fun r ↦ 1 + b * r),
        testPolyCoeff b n q * fourier (-(q : ℤ)) z = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hdisj := Finset.disjoint_right.mp
      (disjoint_mul_digitSet_one_add_mul_digitSet hb (n - 2)) hq
    rw [testPolyCoeff_of_notMem hdisj, zero_mul]
  have hmain :
      ∑ q ∈ (digitSet b (n - 2)).image (fun r ↦ b * r),
        testPolyCoeff b n q * fourier (-(q : ℤ)) z =
          (((Real.sqrt 2)⁻¹ ^ (n - 2) : ℝ) : ℂ) * circleDigitPoly b (n - 2) (b • z) := by
    rw [Finset.sum_image (fun x _ y _ h ↦ hinj h), circleDigitPoly_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hmem : b * r ∈ (digitSet b (n - 2)).image (fun s ↦ b * s) :=
      Finset.mem_image_of_mem _ hr
    rw [testPolyCoeff_of_mem hmem, fourier_neg_mul_eq_nsmul]
  rw [hmain, hzero, add_zero]

/-- Frequency expansion of `oneAddFourierNegMulTestPoly b n` over `digitSet b (n - 1)`. -/
theorem oneAddFourierNegMulTestPoly_eq_sum_digitSet {b n : ℕ} (hb : 1 < b) (hn : 2 ≤ n) :
    oneAddFourierNegMulTestPoly b n =
      ∑ q ∈ digitSet b (n - 1), modulatedTestPolyCoeff b n q • fourier (-(q : ℤ)) := by
  have hn1 : n - 1 = (n - 2) + 1 := by omega
  ext z
  simp only [oneAddFourierNegMulTestPoly_apply, testPoly_apply, ContinuousMap.coe_sum,
    ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    (1 + fourier (-1 : ℤ) z) *
        ((((Real.sqrt 2)⁻¹ ^ (n - 2) : ℝ) : ℂ) * circleDigitPoly b (n - 2) (b • z))
      = (((Real.sqrt 2)⁻¹ ^ (n - 2) : ℝ) : ℂ) *
          ((1 + fourier (-1 : ℤ) z) * circleDigitPoly b (n - 2) (b • z)) := by ring
    _ = (((Real.sqrt 2)⁻¹ ^ (n - 2) : ℝ) : ℂ) * circleDigitPoly b (n - 1) z := by
          rw [hn1, circleDigitPoly_succ hb (n - 2) z]
    _ = ∑ q ∈ digitSet b (n - 1),
          modulatedTestPolyCoeff b n q * fourier (-(q : ℤ)) z := by
          rw [circleDigitPoly_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          rw [modulatedTestPolyCoeff_of_mem hq]

private theorem norm_sq_toLp_sum_fourier (s : Finset ℕ) (c : ℕ → ℂ) :
    ‖ContinuousMap.toLp 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) ℂ
        (∑ q ∈ s, c q • fourier (-(q : ℤ)))‖ ^ 2 =
      ∑ q ∈ s, ‖c q‖ ^ 2 := by
  have horth : Orthonormal ℂ (fun q : ℕ ↦ fourierLp (T := (1 : ℝ)) 2 (-(q : ℤ))) :=
    (orthonormal_fourier (T := (1 : ℝ))).comp (fun q : ℕ ↦ -(q : ℤ))
      (fun _ _ h ↦ by simpa using h)
  have htoLp :
      ContinuousMap.toLp 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) ℂ
          (∑ q ∈ s, c q • fourier (-(q : ℤ))) =
        ∑ q ∈ s, c q • fourierLp (T := (1 : ℝ)) 2 (-(q : ℤ)) := by
    simp [map_sum, map_smul, fourierLp]
  rw [htoLp, norm_sq_eq_re_inner (𝕜 := ℂ), horth.inner_sum c c s, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Complex.conj_mul']
  norm_cast

private theorem norm_inv_sqrt_two_pow_sq (m : ℕ) :
    ‖(((Real.sqrt 2)⁻¹ ^ m : ℝ) : ℂ)‖ ^ 2 = (2 : ℝ)⁻¹ ^ m := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← pow_mul, mul_comm m 2,
    pow_mul, inv_pow, Real.sq_sqrt (by norm_num)]

/-- The squared `L^2` norm of `testPolyLp b n` is `1` for `1 < b` and `2 ≤ n`. -/
theorem norm_testPolyLp_sq {b n : ℕ} (hb : 1 < b) (hn : 2 ≤ n) :
    ‖testPolyLp b n‖ ^ 2 = 1 := by
  rw [testPolyLp_def, testPoly_eq_sum_digitSet hb hn, norm_sq_toLp_sum_fourier]
  have hn1 : n - 1 = (n - 2) + 1 := by omega
  have hb_ne : b ≠ 0 := by omega
  have hinj : Function.Injective (fun r : ℕ ↦ b * r) := mul_right_injective₀ hb_ne
  rw [hn1, digitSet_succ_eq_union,
    Finset.sum_union (disjoint_mul_digitSet_one_add_mul_digitSet hb (n - 2))]
  have hzero :
      ∑ q ∈ (digitSet b (n - 2)).image (fun r ↦ 1 + b * r), ‖testPolyCoeff b n q‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hdisj := Finset.disjoint_right.mp
      (disjoint_mul_digitSet_one_add_mul_digitSet hb (n - 2)) hq
    rw [testPolyCoeff_of_notMem hdisj, norm_zero, sq, mul_zero]
  have hconst :
      ∑ q ∈ (digitSet b (n - 2)).image (fun r ↦ b * r), ‖testPolyCoeff b n q‖ ^ 2 =
        ((digitSet b (n - 2)).card : ℝ) * (2 : ℝ)⁻¹ ^ (n - 2) := by
    rw [Finset.sum_image (fun x _ y _ h ↦ hinj h)]
    have hterm : ∀ r ∈ digitSet b (n - 2),
        ‖testPolyCoeff b n (b * r)‖ ^ 2 = (2 : ℝ)⁻¹ ^ (n - 2) := by
      intro r hr
      have hmem : b * r ∈ (digitSet b (n - 2)).image (fun s ↦ b * s) :=
        Finset.mem_image_of_mem _ hr
      rw [testPolyCoeff_of_mem hmem, norm_inv_sqrt_two_pow_sq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [hconst, hzero, add_zero, card_digitSet hb, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
    mul_inv_cancel₀ (by norm_num), one_pow]

/-- The `L^2` norm of `testPolyLp b n` is `1` for `1 < b` and `2 ≤ n`. -/
theorem norm_testPolyLp {b n : ℕ} (hb : 1 < b) (hn : 2 ≤ n) : ‖testPolyLp b n‖ = 1 := by
  have hsq : ‖testPolyLp b n‖ ^ 2 = 1 := norm_testPolyLp_sq hb hn
  nlinarith [norm_nonneg (testPolyLp b n)]

/-- The squared `L^2` norm of `oneAddFourierNegMulTestPolyLp b n` is `2` for `1 < b` and
`2 ≤ n`. -/
theorem norm_oneAddFourierNegMulTestPolyLp_sq {b n : ℕ} (hb : 1 < b) (hn : 2 ≤ n) :
    ‖oneAddFourierNegMulTestPolyLp b n‖ ^ 2 = 2 := by
  rw [oneAddFourierNegMulTestPolyLp_def, oneAddFourierNegMulTestPoly_eq_sum_digitSet hb hn,
    norm_sq_toLp_sum_fourier]
  have hterm : ∀ q ∈ digitSet b (n - 1),
      ‖modulatedTestPolyCoeff b n q‖ ^ 2 = (2 : ℝ)⁻¹ ^ (n - 2) := by
    intro q hq
    rw [modulatedTestPolyCoeff_of_mem hq, norm_inv_sqrt_two_pow_sq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_digitSet hb,
    Nat.cast_pow, Nat.cast_ofNat]
  have hn1 : n - 1 = (n - 2) + 1 := by omega
  rw [hn1, pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]

/-- Product identity for `‖testPoly b n z‖ ^ 2` for `1 < b` (and any `n`, with both sides
reducing to `1` when `n < 2`). -/
theorem norm_testPoly_sq_eq_prod {b n : ℕ} (hb : 1 < b) (z : AddCircle (1 : ℝ)) :
    ‖testPoly b n z‖ ^ 2 =
      (2 : ℝ) ^ (n - 2) * ∏ r ∈ Finset.Icc 1 (n - 2), cosSqPi ((b ^ r : ℕ) • z) := by
  rw [testPoly_apply, norm_mul, mul_pow, norm_inv_sqrt_two_pow_sq,
    circleDigitPoly_eq_prod hb (b • z), norm_prod, ← Finset.prod_pow]
  have hprod :
      ∏ r ∈ Finset.range (n - 2), ‖1 + fourier (-((b ^ r : ℕ) : ℤ)) (b • z)‖ ^ 2 =
        ∏ r ∈ Finset.range (n - 2), (4 * cosSqPi ((b ^ (r + 1) : ℕ) • z)) := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hpow : b ^ (r + 1) = b * b ^ r := by ring
    rw [← fourier_neg_mul_eq_nsmul, ← hpow, four_mul_cosSqPi_nsmul]
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← mul_assoc,
    ← mul_pow]
  have htwo : (2 : ℝ)⁻¹ * 4 = 2 := by norm_num
  rw [htwo]
  congr 1
  have himg : Finset.Icc 1 (n - 2) = (Finset.range (n - 2)).image (fun r ↦ r + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hk1, hk2⟩
      exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨r, hr, rfl⟩
      omega
  rw [himg, Finset.prod_image (fun x _ y _ h ↦ by omega)]

/-- Pointwise bound `‖testPoly b n z‖ ^ 2 ≤ 2 ^ (n - 2)` for `1 < b`. -/
theorem norm_testPoly_sq_le {b n : ℕ} (hb : 1 < b) (z : AddCircle (1 : ℝ)) :
    ‖testPoly b n z‖ ^ 2 ≤ (2 : ℝ) ^ (n - 2) := by
  rw [norm_testPoly_sq_eq_prod hb z]
  have hprod : ∏ r ∈ Finset.Icc 1 (n - 2), cosSqPi ((b ^ r : ℕ) • z) ≤ 1 :=
    Finset.prod_le_one₀ (fun r _ ↦ cosSqPi_nonneg _) (fun r _ ↦ cosSqPi_le_one _)
  calc
    (2 : ℝ) ^ (n - 2) * ∏ r ∈ Finset.Icc 1 (n - 2), cosSqPi ((b ^ r : ℕ) • z)
      ≤ (2 : ℝ) ^ (n - 2) * 1 := by gcongr
    _ = (2 : ℝ) ^ (n - 2) := mul_one _

end CirclePolynomials

end Papers.arxiv_2607_08656.CantorFourier
