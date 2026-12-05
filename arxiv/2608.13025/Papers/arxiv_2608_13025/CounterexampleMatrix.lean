module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yair Lavi,
"A counterexample to the Foregger-Sinkhorn tie-point conjecture",
arXiv:2608.13025 (v1), https://arxiv.org/abs/2608.13025v1.
Original paper copyright (c) 2026 Yair Lavi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Permanent.Indecomposable
public import Papers.arxiv_2608_13025.CornerPolynomials
public import Papers.arxiv_2608_13025.FacePermanent

/-!
# The $8 \times 8$ Counterexample Matrix $A_\beta$, Face Minimization, and Cofactor Excess

This module constructs the explicit $8 \times 8$ doubly stochastic counterexample matrix $A_\beta$
(`Papers.arxiv_2608_13025.counterexampleMatrix8`), establishes its zero-pattern equivalence with
the support matrix $D_8$, proves that $A_\beta$ is the unique global minimizer of the permanent on
the closed face $\Omega_8(Z_8)$, and proves the exact quadratic formulas and strict inequality
comparing its $(0, 4)$ permanental cofactor with its permanent, from Sections 1.1, 3, 4, and 5 of
Yair Lavi, *A counterexample to the Foregger--Sinkhorn tie-point conjecture* (`arXiv:2608.13025v1`).

## Main declarations

* `Papers.arxiv_2608_13025.prescribedZeros8`,
  `Papers.arxiv_2608_13025.mem_prescribedZeros8_iff`,
  `Papers.arxiv_2608_13025.zero_four_mem_prescribedZeros8`: the prescribed zero set
  $Z_8 = Z(D_8)$ of the support $D_8$ and membership of $(0, 4)$ (row $1$, column $5$ in $1$-based
  indexing).
* `Papers.arxiv_2608_13025.mem_doublyStochasticFace_prescribedZeros8_iff`,
  `Papers.arxiv_2608_13025.permanent_faceMatrix8_eq_permInvariant8`: equivalence between the
  Birkhoff face `doublyStochasticFace ℝ (Fin 8) prescribedZeros8` and the six-parameter family
  `faceMatrix8`, together with the bridge from `Matrix.permanent` to
  `Papers.arxiv_2608_13025.permInvariant8`.
* `Papers.arxiv_2608_13025.counterexampleMatrix8`,
  `Papers.arxiv_2608_13025.counterexampleMatrix8_entries`,
  `Papers.arxiv_2608_13025.counterexampleMatrix8_mem_face`,
  `Papers.arxiv_2608_13025.counterexampleMatrix8_eq_zero_iff`,
  `Papers.arxiv_2608_13025.entrySupport_counterexampleMatrix8`: the explicit $8 \times 8$ matrix
  $A_\beta$, its $19$ positive entries, membership in $\Omega_8(Z_8)$, and exact support equality
  with $D_8$.
* `Papers.arxiv_2608_13025.minPermanent8`,
  `Papers.arxiv_2608_13025.permanent_counterexampleMatrix8_eq_minPermanent8`,
  `Papers.arxiv_2608_13025.permanent_counterexampleMatrix8`,
  `Papers.arxiv_2608_13025.permanent_counterexampleMatrix8_bounds`,
  `Papers.arxiv_2608_13025.counterexampleMatrix8_le_permanent_of_mem_face`,
  `Papers.arxiv_2608_13025.permanent_eq_counterexampleMatrix8_iff_of_mem_face`: exact permanent
  formula $m_8 = \mathrm{per}\,A_\beta = (13233\beta^2 - 10268\beta + 2536) / 67228$ and unique
  global minimization on the closed face $\Omega_8(Z_8)$.
* `Papers.arxiv_2608_13025.permanent_submatrixSuccAbove_counterexampleMatrix8`,
  `Papers.arxiv_2608_13025.permanent_submatrixSuccAbove_sub_permanent_counterexampleMatrix8`,
  `Papers.arxiv_2608_13025.two_thousand_forty_seven_lt_permanent_diff_counterexampleMatrix8`,
  `Papers.arxiv_2608_13025.permanent_counterexampleMatrix8_lt_submatrixSuccAbove`: exact
  $7 \times 7$ minor permanent at $(0, 4)$, quadratic formula for the cofactor excess, and strict
  cofactor inequality $\mathrm{per}\,A_\beta(1 \mid 5) > \mathrm{per}\,A_\beta$.

## Source correspondence

* Section 1.1, Theorem 1 (`c41-counterexample.tex`, lines 97--158):
  `Papers.arxiv_2608_13025.prescribedZeros8`,
  `Papers.arxiv_2608_13025.counterexampleMatrix8`,
  `Papers.arxiv_2608_13025.counterexampleMatrix8_entries`,
  `Papers.arxiv_2608_13025.permanent_counterexampleMatrix8`,
  `Papers.arxiv_2608_13025.permanent_submatrixSuccAbove_sub_permanent_counterexampleMatrix8`,
  `Papers.arxiv_2608_13025.two_thousand_forty_seven_lt_permanent_diff_counterexampleMatrix8`.
* Section 3 (`c41-counterexample.tex`, equations (3.1)--(3.5)):
  `Papers.arxiv_2608_13025.mem_doublyStochasticFace_prescribedZeros8_iff`,
  `Papers.arxiv_2608_13025.permanent_faceMatrix8_eq_permInvariant8`.
* Section 4 (`c41-counterexample.tex`, equations (4.9)--(4.10), lines 614--647):
  `Papers.arxiv_2608_13025.minPermanent8`,
  `Papers.arxiv_2608_13025.counterexampleMatrix8_le_permanent_of_mem_face`,
  `Papers.arxiv_2608_13025.permanent_eq_counterexampleMatrix8_iff_of_mem_face`.
* Section 5 (`c41-counterexample.tex`, equations (5.1)--(5.3), lines 651--681):
  `Papers.arxiv_2608_13025.permanent_submatrixSuccAbove_counterexampleMatrix8`,
  `Papers.arxiv_2608_13025.permanent_counterexampleMatrix8_lt_submatrixSuccAbove`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13025

open Matrix

/-! ### 1. Prescribed zero set $Z_8 = Z(D_8)$ and face parameterization bridge -/

/-- The prescribed zero set $Z_8 = Z(D_8)$ consisting of all index pairs $(i, j)$ where the
$8 \times 8$ support matrix `supportD8` vanishes. -/
def prescribedZeros8 : Set (Fin 8 × Fin 8) :=
  supportD8.zeroComplement

theorem prescribedZeros8_def : prescribedZeros8 = supportD8.zeroComplement := by
  rfl

@[simp, grind =]
theorem mem_prescribedZeros8_iff (p : Fin 8 × Fin 8) :
    p ∈ prescribedZeros8 ↔ supportD8 p.1 p.2 = 0 := by
  rw [prescribedZeros8_def, mem_zeroComplement_iff]

/-- Position $(0, 4)$ (row $1$, column $5$ in $1$-based indexing) belongs to the prescribed zero
set $Z_8$. -/
theorem zero_four_mem_prescribedZeros8 : ((0 : Fin 8), (4 : Fin 8)) ∈ prescribedZeros8 := by
  rw [mem_prescribedZeros8_iff]
  exact supportD8_zero_four

/-- An $8 \times 8$ real matrix belongs to the closed Birkhoff face
`doublyStochasticFace ℝ (Fin 8) prescribedZeros8` if and only if it arises from `faceMatrix8`
for nonnegative parameters $a, b, c, d, z, h$ satisfying $a + b = c + d \le 1$ and
$z + h = 1 - (a + b)$. -/
theorem mem_doublyStochasticFace_prescribedZeros8_iff (M : Matrix (Fin 8) (Fin 8) ℝ) :
    M ∈ doublyStochasticFace ℝ (Fin 8) prescribedZeros8 ↔
      ∃ a b c d z h : ℝ,
        0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ z ∧ 0 ≤ h ∧
        a + b = c + d ∧ z + h = 1 - (a + b) ∧ a + b ≤ 1 ∧
        M = faceMatrix8 a b c d z h := by
  rw [mem_doublyStochasticFace_iff, ← mem_doublyStochastic_and_support_le_supportD8_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h i j hij
    exact h (i, j) ((mem_prescribedZeros8_iff (i, j)).mpr hij)
  · rintro h ⟨i, j⟩ hp
    exact h i j ((mem_prescribedZeros8_iff (i, j)).mp hp)

/-- Whenever $a + b = t$, $c + d = t$, and $z + h = 1 - t$, the permanent of
`faceMatrix8 a b c d z h` equals the four-variable bundle invariant
`permInvariant8 t (a * b) (c * d) (z * h)`. -/
theorem permanent_faceMatrix8_eq_permInvariant8 {a b c d z h t : ℝ}
    (hab : a + b = t) (hcd : c + d = t) (hzh : z + h = 1 - t) :
    (faceMatrix8 a b c d z h).permanent = permInvariant8 t (a * b) (c * d) (z * h) := by
  rw [permanent_faceMatrix8 hab hcd hzh, permInvariant8_def, bundleF_def, bundleF_def,
    bundleG_def, bundleG_def, bundleG_def, bundleF_def]
  ring

/-! ### 2. The counterexample matrix $A_\beta$ and its support properties -/

/-- The explicit $8 \times 8$ counterexample matrix $A_\beta$, obtained by evaluating
`faceMatrix8` at $a = b = c = d = \beta / 2$ and $z = h = (1 - \beta) / 2$, where $\beta$ is the
unique real root of $7x^3 - 13x^2 + 12x - 4 = 0$. -/
noncomputable def counterexampleMatrix8 : Matrix (Fin 8) (Fin 8) ℝ :=
  faceMatrix8 (betaRoot / 2) (betaRoot / 2) (betaRoot / 2) (betaRoot / 2)
    ((1 - betaRoot) / 2) ((1 - betaRoot) / 2)

theorem counterexampleMatrix8_def :
    counterexampleMatrix8 =
      faceMatrix8 (betaRoot / 2) (betaRoot / 2) (betaRoot / 2) (betaRoot / 2)
        ((1 - betaRoot) / 2) ((1 - betaRoot) / 2) := by
  rfl

@[simp, grind =]
theorem counterexampleMatrix8_zero_apply (j : Fin 8) :
    counterexampleMatrix8 0 j =
      ![betaRoot / 2, betaRoot / 2, (1 - betaRoot) / 2, (1 - betaRoot) / 2, 0, 0, 0, 0] j := by
  rw [counterexampleMatrix8_def, faceMatrix8_zero_apply]

@[simp, grind =]
theorem counterexampleMatrix8_one_apply (j : Fin 8) :
    counterexampleMatrix8 1 j =
      ![1 - betaRoot / 2, 0, 0, 0, 0, 0, betaRoot / 2, 0] j := by
  rw [counterexampleMatrix8_def, faceMatrix8_one_apply]

@[simp, grind =]
theorem counterexampleMatrix8_two_apply (j : Fin 8) :
    counterexampleMatrix8 2 j =
      ![0, 1 - betaRoot / 2, 0, 0, 0, 0, betaRoot / 2, 0] j := by
  rw [counterexampleMatrix8_def, faceMatrix8_two_apply]

@[simp, grind =]
theorem counterexampleMatrix8_three_apply (j : Fin 8) :
    counterexampleMatrix8 3 j =
      ![0, 0, 0, 0, betaRoot / 2, betaRoot / 2, 1 - betaRoot, 0] j := by
  have h : 1 - (betaRoot / 2 + betaRoot / 2) = 1 - betaRoot := by ring
  rw [counterexampleMatrix8_def, faceMatrix8_three_apply, h]

@[simp, grind =]
theorem counterexampleMatrix8_four_apply (j : Fin 8) :
    counterexampleMatrix8 4 j =
      ![0, 0, (1 + betaRoot) / 2, 0, 0, 0, 0, (1 - betaRoot) / 2] j := by
  have h : 1 - (1 - betaRoot) / 2 = (1 + betaRoot) / 2 := by ring
  rw [counterexampleMatrix8_def, faceMatrix8_four_apply, h]

@[simp, grind =]
theorem counterexampleMatrix8_five_apply (j : Fin 8) :
    counterexampleMatrix8 5 j =
      ![0, 0, 0, (1 + betaRoot) / 2, 0, 0, 0, (1 - betaRoot) / 2] j := by
  have h : 1 - (1 - betaRoot) / 2 = (1 + betaRoot) / 2 := by ring
  rw [counterexampleMatrix8_def, faceMatrix8_five_apply, h]

@[simp, grind =]
theorem counterexampleMatrix8_six_apply (j : Fin 8) :
    counterexampleMatrix8 6 j =
      ![0, 0, 0, 0, 1 - betaRoot / 2, 0, 0, betaRoot / 2] j := by
  rw [counterexampleMatrix8_def, faceMatrix8_six_apply]

@[simp, grind =]
theorem counterexampleMatrix8_seven_apply (j : Fin 8) :
    counterexampleMatrix8 7 j =
      ![0, 0, 0, 0, 0, 1 - betaRoot / 2, 0, betaRoot / 2] j := by
  rw [counterexampleMatrix8_def, faceMatrix8_seven_apply]

/-- Explicit formulas for all $19$ nonzero entries of `counterexampleMatrix8` in terms of
`betaRoot`. -/
theorem counterexampleMatrix8_entries :
    counterexampleMatrix8 0 0 = betaRoot / 2 ∧
    counterexampleMatrix8 0 1 = betaRoot / 2 ∧
    counterexampleMatrix8 0 2 = (1 - betaRoot) / 2 ∧
    counterexampleMatrix8 0 3 = (1 - betaRoot) / 2 ∧
    counterexampleMatrix8 1 0 = 1 - betaRoot / 2 ∧
    counterexampleMatrix8 1 6 = betaRoot / 2 ∧
    counterexampleMatrix8 2 1 = 1 - betaRoot / 2 ∧
    counterexampleMatrix8 2 6 = betaRoot / 2 ∧
    counterexampleMatrix8 3 4 = betaRoot / 2 ∧
    counterexampleMatrix8 3 5 = betaRoot / 2 ∧
    counterexampleMatrix8 3 6 = 1 - betaRoot ∧
    counterexampleMatrix8 4 2 = (1 + betaRoot) / 2 ∧
    counterexampleMatrix8 4 7 = (1 - betaRoot) / 2 ∧
    counterexampleMatrix8 5 3 = (1 + betaRoot) / 2 ∧
    counterexampleMatrix8 5 7 = (1 - betaRoot) / 2 ∧
    counterexampleMatrix8 6 4 = 1 - betaRoot / 2 ∧
    counterexampleMatrix8 6 7 = betaRoot / 2 ∧
    counterexampleMatrix8 7 5 = 1 - betaRoot / 2 ∧
    counterexampleMatrix8 7 7 = betaRoot / 2 := by
  simp

/-- The matrix `counterexampleMatrix8` belongs to the closed face
`doublyStochasticFace ℝ (Fin 8) prescribedZeros8`. -/
theorem counterexampleMatrix8_mem_face :
    counterexampleMatrix8 ∈ doublyStochasticFace ℝ (Fin 8) prescribedZeros8 := by
  rw [mem_doublyStochasticFace_prescribedZeros8_iff]
  have h0 : 0 ≤ betaRoot / 2 := by linarith [betaRoot_gt]
  have h1 : 0 ≤ (1 - betaRoot) / 2 := by linarith [betaRoot_lt]
  exact ⟨betaRoot / 2, betaRoot / 2, betaRoot / 2, betaRoot / 2,
    (1 - betaRoot) / 2, (1 - betaRoot) / 2,
    h0, h0, h0, h0, h1, h1, rfl, by ring, by linarith [betaRoot_lt],
    counterexampleMatrix8_def⟩

/-- The matrix `counterexampleMatrix8` is doubly stochastic. -/
theorem counterexampleMatrix8_mem_doublyStochastic :
    counterexampleMatrix8 ∈ doublyStochastic ℝ (Fin 8) :=
  (mem_doublyStochasticFace_iff.mp counterexampleMatrix8_mem_face).1

/-- Every entry of `counterexampleMatrix8` is nonnegative. -/
theorem counterexampleMatrix8_nonneg (i j : Fin 8) : 0 ≤ counterexampleMatrix8 i j :=
  nonneg_of_mem_doublyStochastic counterexampleMatrix8_mem_doublyStochastic

/-- An entry of `counterexampleMatrix8` is strictly positive if and only if its position lies in
`supportD8Set`. -/
theorem counterexampleMatrix8_pos_iff (i j : Fin 8) :
    0 < counterexampleMatrix8 i j ↔ (i, j) ∈ supportD8Set := by
  rw [counterexampleMatrix8_def]
  exact faceMatrix8_pos_iff_mem_supportD8Set
    (by linarith [betaRoot_gt]) (by linarith [betaRoot_gt])
    (by linarith [betaRoot_gt]) (by linarith [betaRoot_gt])
    (by linarith [betaRoot_lt]) (by linarith [betaRoot_lt])
    (by linarith [betaRoot_lt]) (by linarith [betaRoot_lt])
    (by linarith [betaRoot_lt]) (by linarith [betaRoot_gt])
    (by linarith [betaRoot_gt])

/-- An entry of `counterexampleMatrix8` is nonzero if and only if its position lies in
`supportD8Set`. -/
theorem counterexampleMatrix8_ne_zero_iff (i j : Fin 8) :
    counterexampleMatrix8 i j ≠ 0 ↔ (i, j) ∈ supportD8Set := by
  rw [counterexampleMatrix8_def]
  exact faceMatrix8_ne_zero_iff_mem_supportD8Set
    (by linarith [betaRoot_gt]) (by linarith [betaRoot_gt])
    (by linarith [betaRoot_gt]) (by linarith [betaRoot_gt])
    (by linarith [betaRoot_lt]) (by linarith [betaRoot_lt])
    (by linarith [betaRoot_lt]) (by linarith [betaRoot_lt])
    (by linarith [betaRoot_lt]) (by linarith [betaRoot_gt])
    (by linarith [betaRoot_gt])

/-- Exact zero-pattern equivalence between `counterexampleMatrix8` and `supportD8`. -/
theorem counterexampleMatrix8_eq_zero_iff (i j : Fin 8) :
    counterexampleMatrix8 i j = 0 ↔ supportD8 i j = 0 := by
  rw [← not_iff_not, ← ne_eq, ← ne_eq, counterexampleMatrix8_ne_zero_iff, supportD8_ne_zero_iff]

/-- The entry support of `counterexampleMatrix8` coincides with that of `supportD8`. -/
theorem entrySupport_counterexampleMatrix8 :
    counterexampleMatrix8.entrySupport = supportD8.entrySupport := by
  ext ⟨i, j⟩
  simp only [mem_entrySupport, ne_eq, counterexampleMatrix8_eq_zero_iff]

/-- Entry $(0, 4)$ of `counterexampleMatrix8` (row $1$, column $5$ in $1$-based indexing) is
zero. -/
theorem counterexampleMatrix8_zero_four : counterexampleMatrix8 0 4 = 0 := by
  rw [counterexampleMatrix8_def, faceMatrix8_zero_four]

/-! ### 3. Exact permanent $m_8$ and unique global minimum on $\Omega_8(Z_8)$ -/

/-- Minimum permanent value $m_8 = q_8(\beta)$ on the closed face $\Omega_8(Z_8)$. -/
noncomputable def minPermanent8 : ℝ :=
  q8Poly betaRoot

theorem minPermanent8_def : minPermanent8 = q8Poly betaRoot := by
  rfl

/-- The permanent of `counterexampleMatrix8` equals `minPermanent8`. -/
theorem permanent_counterexampleMatrix8_eq_minPermanent8 :
    counterexampleMatrix8.permanent = minPermanent8 := by
  rw [counterexampleMatrix8_def, permanent_faceMatrix8_symm, minPermanent8_def,
    q8Poly_eq_factored]

/-- Quadratic formula $\mathrm{per}\,A_\beta = (13233\beta^2 - 10268\beta + 2536) / 67228$ for the
permanent of `counterexampleMatrix8`. -/
theorem permanent_counterexampleMatrix8 :
    counterexampleMatrix8.permanent =
      (13233 * betaRoot ^ 2 - 10268 * betaRoot + 2536) / 67228 := by
  rw [permanent_counterexampleMatrix8_eq_minPermanent8, minPermanent8_def, q8Poly_betaRoot_eq]

/-- Strict upper bound $\mathrm{per}\,A_\beta < 1 / 50$. -/
theorem permanent_counterexampleMatrix8_lt_one_div_fifty :
    counterexampleMatrix8.permanent < 1 / 50 := by
  rw [permanent_counterexampleMatrix8_eq_minPermanent8, minPermanent8_def]
  exact q8Poly_betaRoot_lt_one_div_fifty

/-- Rational enclosure $16 / 1000 < \mathrm{per}\,A_\beta < 17 / 1000$ derived from the isolating
interval $59 / 100 < \beta < 3 / 5$. -/
theorem permanent_counterexampleMatrix8_bounds :
    (16 : ℝ) / 1000 < counterexampleMatrix8.permanent ∧
      counterexampleMatrix8.permanent < 17 / 1000 := by
  rw [permanent_counterexampleMatrix8]
  have hgt := betaRoot_gt
  have hlt := betaRoot_lt
  constructor <;> nlinarith

/-- Strict positivity of the permanent of `counterexampleMatrix8`. -/
theorem permanent_counterexampleMatrix8_pos : 0 < counterexampleMatrix8.permanent :=
  lt_trans (by norm_num) permanent_counterexampleMatrix8_bounds.1

/-- Every matrix in the closed face `doublyStochasticFace ℝ (Fin 8) prescribedZeros8` has
permanent at least `counterexampleMatrix8.permanent`. -/
theorem counterexampleMatrix8_le_permanent_of_mem_face {M : Matrix (Fin 8) (Fin 8) ℝ}
    (hM : M ∈ doublyStochasticFace ℝ (Fin 8) prescribedZeros8) :
    counterexampleMatrix8.permanent ≤ M.permanent := by
  obtain ⟨a, b, c, d, z, h, ha, hb, hc, hd, hz, hh, hcd, hzh, hab1, rfl⟩ :=
    (mem_doublyStochasticFace_prescribedZeros8_iff M).mp hM
  let t := a + b
  have ht0 : 0 ≤ t := add_nonneg ha hb
  have ht1 : t ≤ 1 := hab1
  obtain ⟨hab0, hab_ub⟩ := mul_nonneg_and_le_sq_div_four ha hb (rfl : a + b = t)
  obtain ⟨hcd0, hcd_ub⟩ := mul_nonneg_and_le_sq_div_four hc hd hcd.symm
  obtain ⟨hzh0, hzh_ub⟩ := mul_nonneg_and_le_sq_div_four hz hh hzh
  rw [permanent_counterexampleMatrix8_eq_minPermanent8, minPermanent8_def,
    permanent_faceMatrix8_eq_permInvariant8 (rfl : a + b = t) hcd.symm hzh]
  exact q8Poly_betaRoot_le_permInvariant8 ht0 ht1 hab0 hab_ub hcd0 hcd_ub hzh0 hzh_ub

/-- Unique global minimizer characterization on the closed face $\Omega_8(Z_8)$: for any
$M \in \Omega_8(Z_8)$, $\mathrm{per}\,M = \mathrm{per}\,A_\beta$ holds if and only if
$M = A_\beta$. -/
theorem permanent_eq_counterexampleMatrix8_iff_of_mem_face {M : Matrix (Fin 8) (Fin 8) ℝ}
    (hM : M ∈ doublyStochasticFace ℝ (Fin 8) prescribedZeros8) :
    M.permanent = counterexampleMatrix8.permanent ↔ M = counterexampleMatrix8 := by
  constructor
  · intro hperm
    obtain ⟨a, b, c, d, z, h, ha, hb, hc, hd, hz, hh, hcd, hzh, hab1, rfl⟩ :=
      (mem_doublyStochasticFace_prescribedZeros8_iff M).mp hM
    let t := a + b
    have ht0 : 0 ≤ t := add_nonneg ha hb
    have ht1 : t ≤ 1 := hab1
    obtain ⟨hab0, hab_ub⟩ := mul_nonneg_and_le_sq_div_four ha hb (rfl : a + b = t)
    obtain ⟨hcd0, hcd_ub⟩ := mul_nonneg_and_le_sq_div_four hc hd hcd.symm
    obtain ⟨hzh0, hzh_ub⟩ := mul_nonneg_and_le_sq_div_four hz hh hzh
    rw [permanent_counterexampleMatrix8_eq_minPermanent8, minPermanent8_def,
      permanent_faceMatrix8_eq_permInvariant8 (rfl : a + b = t) hcd.symm hzh] at hperm
    obtain ⟨ht_eq, hab_eq, hcd_eq, hzh_eq⟩ :=
      (permInvariant8_eq_q8Poly_betaRoot_iff ht0 ht1 hab0 hab_ub hcd0 hcd_ub hzh0 hzh_ub).mp
        hperm
    obtain ⟨ha_eq, hb_eq⟩ := (mul_eq_sq_div_four_iff ht_eq).mp hab_eq
    obtain ⟨hc_eq, hd_eq⟩ := (mul_eq_sq_div_four_iff (hcd.symm.trans ht_eq)).mp hcd_eq
    have hzh_sum : z + h = 1 - betaRoot := by linarith
    obtain ⟨hz_eq, hh_eq⟩ := (mul_eq_sq_div_four_iff hzh_sum).mp hzh_eq
    rw [counterexampleMatrix8_def, ha_eq, hb_eq, hc_eq, hd_eq, hz_eq, hh_eq]
  · rintro rfl
    rfl

/-! ### 4. The $7 \times 7$ permanental cofactor at $(0, 4)$ and strict excess over $m_8$ -/

/-- Factored degree-seven formula
$\beta(\beta - 2)^3(\beta - 1)(\beta + 1)^2 / 64$ for the permanent of the $7 \times 7$ minor of
`counterexampleMatrix8` obtained by deleting row $0$ and column $4$. -/
theorem permanent_submatrixSuccAbove_counterexampleMatrix8 :
    (counterexampleMatrix8.submatrixSuccAbove 0 4).permanent =
      betaRoot * (betaRoot - 2) ^ 3 * (betaRoot - 1) * (betaRoot + 1) ^ 2 / 64 := by
  rw [counterexampleMatrix8_def, submatrixSuccAbove_def,
    permanent_submatrix_zero_four_faceMatrix8_symm]

/-- Expression of the $(0, 4)$ permanental cofactor excess via `cofactorDiffPoly betaRoot`. -/
theorem permanent_submatrixSuccAbove_sub_permanent_eq_cofactorDiffPoly :
    (counterexampleMatrix8.submatrixSuccAbove 0 4).permanent - counterexampleMatrix8.permanent =
      cofactorDiffPoly betaRoot := by
  rw [permanent_submatrixSuccAbove_counterexampleMatrix8,
    permanent_counterexampleMatrix8_eq_minPermanent8, minPermanent8_def,
    minorFormula_sub_q8Poly_betaRoot]

/-- Quadratic formula
$\mathrm{per}\,A_\beta(1 \mid 5) - \mathrm{per}\,A_\beta = (286 + 1599\beta - 3232\beta^2) / 9604$
for the permanental cofactor excess at $(0, 4)$. -/
theorem permanent_submatrixSuccAbove_sub_permanent_counterexampleMatrix8 :
    (counterexampleMatrix8.submatrixSuccAbove 0 4).permanent - counterexampleMatrix8.permanent =
      (286 + 1599 * betaRoot - 3232 * betaRoot ^ 2) / 9604 := by
  rw [permanent_submatrixSuccAbove_sub_permanent_eq_cofactorDiffPoly, cofactorDiffPoly_def]

/-- Strict rational lower bound
$2047 / 240100 < \mathrm{per}\,A_\beta(1 \mid 5) - \mathrm{per}\,A_\beta$. -/
theorem two_thousand_forty_seven_lt_permanent_diff_counterexampleMatrix8 :
    (2047 : ℝ) / 240100 <
      (counterexampleMatrix8.submatrixSuccAbove 0 4).permanent -
        counterexampleMatrix8.permanent := by
  rw [permanent_submatrixSuccAbove_sub_permanent_eq_cofactorDiffPoly]
  exact cofactorDiffPoly_betaRoot_gt

/-- At the prescribed zero $(0, 4)$, the permanental cofactor strictly exceeds the permanent of
`counterexampleMatrix8`. -/
theorem permanent_counterexampleMatrix8_lt_submatrixSuccAbove :
    counterexampleMatrix8.permanent <
      (counterexampleMatrix8.submatrixSuccAbove 0 4).permanent := by
  have hpos : 0 < (counterexampleMatrix8.submatrixSuccAbove 0 4).permanent -
      counterexampleMatrix8.permanent := by
    rw [permanent_submatrixSuccAbove_sub_permanent_eq_cofactorDiffPoly]
    exact cofactorDiffPoly_betaRoot_pos
  linarith

end Papers.arxiv_2608_13025
