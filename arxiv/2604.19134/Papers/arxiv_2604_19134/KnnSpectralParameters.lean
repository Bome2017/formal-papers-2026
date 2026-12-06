module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kubota, Kiyoto Yoshino, "Arc search in
   graphs via Szegedy walks", arXiv:2604.19134 (v1), https://arxiv.org/abs/2604.19134v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Spectral Parameters and Lemma 5.4 for $K_{n,n}$ Arc Search

Formalizes the scalar spectral quantities $\Delta(n)$, $\lambda(n)$, $\mu(n)$, $\theta(n)$,
and $t^*(n)$ for the complete bipartite graph $K_{n,n}$, together with positivity, discriminant,
and trigonometric identities and Lemma 5.4 (Section 5) from Sho Kubota and Kiyoto Yoshino,
*Arc search in graphs via Szegedy walks* (`arXiv:2604.19134v1`,
`main_02.tex`).

## Main declarations

- **Spectral quantities**: `knnDiscriminant` ($\Delta$), `knnLargestEigenvalue` ($\lambda$),
  `knnSecondEigenvalue` ($\mu$), `knnAngle` ($\theta$), `knnMeasurementTime` ($t^*$).
- **Discriminant, eigenvalue & angle identities**:
  `sq_add_one_lt_knnDiscriminant_and_lt_sq_add_two`,
  `add_one_lt_sqrt_knnDiscriminant_and_lt_add_two`, `knnSecondEigenvalue_pos`,
  `knnSecondEigenvalue_le_knnLargestEigenvalue`, `knnSecondEigenvalue_lt_knnLargestEigenvalue`,
  `cos_knnAngle`, `sin_knnAngle`, `knnDiscriminant_sub_mul_add_mul_sqrt`.
- **Lemma 5.4**: `knn_inv_sqrt_mul_sqrt_sub_gt`,
  `eventually_knn_inv_sqrt_mul_sqrt_sub_gt`.

## Source correspondence

- Section 5 (`main_02.tex`, lines 744–793, 826–835): Theorem 5.3 scalar parameters, lines
  774–775 remark, and Lemma 5.4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_19134

open Filter Topology

/-! ### 1. Scalar Spectral and Measurement-Time Quantities for $K_{n,n}$ -/

/-- The discriminant $\Delta(n) = n^2 + 4n - 4$ governing the non-zero eigenvalues of the twisted
discriminant matrix $T_{\sigma_a}$ on $K_{n,n}$. -/
@[nolint defsWithUnderscore]
def knnDiscriminant (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 + 4 * (n : ℝ) - 4

/-- Definitional expansion of `knnDiscriminant`. -/
theorem knnDiscriminant_def (n : ℕ) :
    knnDiscriminant n = (n : ℝ) ^ 2 + 4 * (n : ℝ) - 4 := by rfl

@[simp, grind =]
theorem knnDiscriminant_apply (n : ℕ) :
    knnDiscriminant n = (n : ℝ) ^ 2 + 4 * (n : ℝ) - 4 := by rfl

/-- The largest eigenvalue $\lambda(n) = \frac{n - 2 + \sqrt{\Delta(n)}}{2n}$ of the twisted
discriminant matrix $T_{\sigma_a}$ on $K_{n,n}$ with a single negatively signed arc. -/
@[nolint defsWithUnderscore]
noncomputable def knnLargestEigenvalue (n : ℕ) : ℝ :=
  ((n : ℝ) - 2 + Real.sqrt (knnDiscriminant n)) / (2 * (n : ℝ))

/-- Definitional expansion of `knnLargestEigenvalue`. -/
theorem knnLargestEigenvalue_def (n : ℕ) :
    knnLargestEigenvalue n = ((n : ℝ) - 2 + Real.sqrt (knnDiscriminant n)) / (2 * (n : ℝ)) := by
  rfl

@[simp, grind =]
theorem knnLargestEigenvalue_apply (n : ℕ) :
    knnLargestEigenvalue n = ((n : ℝ) - 2 + Real.sqrt (knnDiscriminant n)) / (2 * (n : ℝ)) := by
  rfl

/-- The second positive eigenvalue $\mu(n) = \frac{-(n - 2) + \sqrt{\Delta(n)}}{2n}$ of the twisted
discriminant matrix $T_{\sigma_a}$ on $K_{n,n}$ with a single negatively signed arc. -/
@[nolint defsWithUnderscore]
noncomputable def knnSecondEigenvalue (n : ℕ) : ℝ :=
  (-((n : ℝ) - 2) + Real.sqrt (knnDiscriminant n)) / (2 * (n : ℝ))

/-- Definitional expansion of `knnSecondEigenvalue`. -/
theorem knnSecondEigenvalue_def (n : ℕ) :
    knnSecondEigenvalue n = (-((n : ℝ) - 2) + Real.sqrt (knnDiscriminant n)) / (2 * (n : ℝ)) := by
  rfl

@[simp, grind =]
theorem knnSecondEigenvalue_apply (n : ℕ) :
    knnSecondEigenvalue n = (-((n : ℝ) - 2) + Real.sqrt (knnDiscriminant n)) / (2 * (n : ℝ)) := by
  rfl

/-- The spectral angle $\theta(n) = \arccos \lambda(n)$ associated with the largest eigenvalue
$\lambda(n)$ of $T_{\sigma_a}$ on $K_{n,n}$. -/
@[nolint defsWithUnderscore]
noncomputable def knnAngle (n : ℕ) : ℝ :=
  Real.arccos (knnLargestEigenvalue n)

/-- Definitional expansion of `knnAngle`. -/
theorem knnAngle_def (n : ℕ) :
    knnAngle n = Real.arccos (knnLargestEigenvalue n) := by rfl

@[simp, grind =]
theorem knnAngle_apply (n : ℕ) :
    knnAngle n = Real.arccos (knnLargestEigenvalue n) := by rfl

/-- The quantum walk measurement time $t^*(n) = \lfloor \frac{\pi}{2\theta(n)} \rfloor$ for arc
search on $K_{n,n}$. -/
@[nolint defsWithUnderscore]
noncomputable def knnMeasurementTime (n : ℕ) : ℕ :=
  ⌊Real.pi / (2 * knnAngle n)⌋₊

/-- Definitional expansion of `knnMeasurementTime`. -/
theorem knnMeasurementTime_def (n : ℕ) :
    knnMeasurementTime n = ⌊Real.pi / (2 * knnAngle n)⌋₊ := by rfl

@[simp, grind =]
theorem knnMeasurementTime_apply (n : ℕ) :
    knnMeasurementTime n = ⌊Real.pi / (2 * knnAngle n)⌋₊ := by rfl

/-! ### 2. Positivity, Discriminant Bounds, and Trigonometric Identities -/

/-- For $n \ge 2$, the discriminant $\Delta(n) = n^2 + 4n - 4$ strictly exceeds $n^2$. -/
theorem sq_lt_knnDiscriminant {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 < knnDiscriminant n := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  rw [knnDiscriminant_def]
  linarith

/-- For $n \ge 2$, the discriminant $\Delta(n)$ is strictly positive. -/
theorem knnDiscriminant_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < knnDiscriminant n :=
  lt_of_le_of_lt (sq_nonneg (n : ℝ)) (sq_lt_knnDiscriminant hn)

/-- For $n \ge 2$, $n < \sqrt{\Delta(n)}$. -/
theorem lt_sqrt_knnDiscriminant {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) < Real.sqrt (knnDiscriminant n) :=
  Real.lt_sqrt_of_sq_lt (sq_lt_knnDiscriminant hn)

/-- For every $n \in \mathbb{N}$, $\Delta(n) < (n + 2)^2$. -/
theorem knnDiscriminant_lt_sq_add_two (n : ℕ) :
    knnDiscriminant n < ((n : ℝ) + 2) ^ 2 := by
  rw [knnDiscriminant_def]
  linarith

/-- For every $n \in \mathbb{N}$, $\sqrt{\Delta(n)} < n + 2$. -/
theorem sqrt_knnDiscriminant_lt_add_two (n : ℕ) :
    Real.sqrt (knnDiscriminant n) < (n : ℝ) + 2 :=
  (Real.sqrt_lt' (by positivity)).mpr (knnDiscriminant_lt_sq_add_two n)

/-- For $n \ge 3$, $(n + 1)^2 < \Delta(n)$. -/
theorem sq_add_one_lt_knnDiscriminant {n : ℕ} (hn : 3 ≤ n) :
    ((n : ℝ) + 1) ^ 2 < knnDiscriminant n := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  rw [knnDiscriminant_def]
  linarith

/-- For $n \ge 3$, $n + 1 < \sqrt{\Delta(n)}$. -/
theorem add_one_lt_sqrt_knnDiscriminant {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) + 1 < Real.sqrt (knnDiscriminant n) :=
  Real.lt_sqrt_of_sq_lt (sq_add_one_lt_knnDiscriminant hn)

/-- For $n \ge 3$, the discriminant $\Delta(n)$ satisfies $(n + 1)^2 < \Delta(n) < (n + 2)^2$. -/
theorem sq_add_one_lt_knnDiscriminant_and_lt_sq_add_two {n : ℕ} (hn : 3 ≤ n) :
    ((n : ℝ) + 1) ^ 2 < knnDiscriminant n ∧ knnDiscriminant n < ((n : ℝ) + 2) ^ 2 :=
  ⟨sq_add_one_lt_knnDiscriminant hn, knnDiscriminant_lt_sq_add_two n⟩

/-- For $n \ge 3$, $\sqrt{\Delta(n)}$ satisfies $n + 1 < \sqrt{\Delta(n)} < n + 2$. -/
theorem add_one_lt_sqrt_knnDiscriminant_and_lt_add_two {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) + 1 < Real.sqrt (knnDiscriminant n) ∧ Real.sqrt (knnDiscriminant n) < (n : ℝ) + 2 :=
  ⟨add_one_lt_sqrt_knnDiscriminant hn, sqrt_knnDiscriminant_lt_add_two n⟩

/-- For $n \ge 2$, $\Delta(n) - n\sqrt{\Delta(n)} > 0$. -/
theorem knnDiscriminant_sub_mul_sqrt_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n) := by
  have hpos : 0 < knnDiscriminant n := knnDiscriminant_pos hn
  have hlt : (n : ℝ) < Real.sqrt (knnDiscriminant n) := lt_sqrt_knnDiscriminant hn
  have hsq : Real.sqrt (knnDiscriminant n) * Real.sqrt (knnDiscriminant n) = knnDiscriminant n :=
    Real.mul_self_sqrt hpos.le
  nlinarith [Real.sqrt_pos.mpr hpos]

/-- For $n \ge 2$, $n^2 - (n - 2)\sqrt{\Delta(n)} > 0$. -/
theorem sq_sub_sub_two_mul_sqrt_knnDiscriminant_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < (n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hlt : Real.sqrt (knnDiscriminant n) < (n : ℝ) + 2 := sqrt_knnDiscriminant_lt_add_two n
  nlinarith

/-- For $n \ge 2$, the largest eigenvalue $\lambda(n)$ is strictly positive. -/
theorem knnLargestEigenvalue_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < knnLargestEigenvalue n := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hsqrt : 0 < Real.sqrt (knnDiscriminant n) := Real.sqrt_pos.mpr (knnDiscriminant_pos hn)
  rw [knnLargestEigenvalue_def]
  exact div_pos (by linarith) (by linarith)

/-- For $n \ge 2$, the largest eigenvalue $\lambda(n)$ is strictly less than $1$. -/
theorem knnLargestEigenvalue_lt_one {n : ℕ} (hn : 2 ≤ n) :
    knnLargestEigenvalue n < 1 := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hlt : Real.sqrt (knnDiscriminant n) < (n : ℝ) + 2 := sqrt_knnDiscriminant_lt_add_two n
  rw [knnLargestEigenvalue_def, div_lt_one (by linarith)]
  linarith

/-- For $n \ge 2$, the second positive eigenvalue $\mu(n)$ is strictly positive. -/
theorem knnSecondEigenvalue_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < knnSecondEigenvalue n := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hlt : (n : ℝ) < Real.sqrt (knnDiscriminant n) := lt_sqrt_knnDiscriminant hn
  rw [knnSecondEigenvalue_def]
  exact div_pos (by linarith) (by linarith)

/-- For $n \ge 3$, $\mu(n) < \lambda(n)$, and for $n \ge 2$, $\mu(n) \le \lambda(n)$. -/
theorem knnSecondEigenvalue_le_knnLargestEigenvalue {n : ℕ} (hn : 2 ≤ n) :
    knnSecondEigenvalue n ≤ knnLargestEigenvalue n := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  rw [knnSecondEigenvalue_def, knnLargestEigenvalue_def]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- For $n \ge 3$, the second positive eigenvalue $\mu(n)$ is strictly smaller than $\lambda(n)$. -/
theorem knnSecondEigenvalue_lt_knnLargestEigenvalue {n : ℕ} (hn : 3 ≤ n) :
    knnSecondEigenvalue n < knnLargestEigenvalue n := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  rw [knnSecondEigenvalue_def, knnLargestEigenvalue_def]
  exact div_lt_div_of_pos_right (by linarith) (by linarith)

/-- For $n \ge 2$, the spectral angle $\theta(n) = \arccos \lambda(n)$ is strictly positive. -/
theorem knnAngle_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < knnAngle n := by
  rw [knnAngle_def]
  exact Real.arccos_pos.mpr (knnLargestEigenvalue_lt_one hn)

/-- For $n \ge 2$, the spectral angle $\theta(n) = \arccos \lambda(n)$ is strictly less than
$\pi / 2$. -/
theorem knnAngle_lt_pi_div_two {n : ℕ} (hn : 2 ≤ n) :
    knnAngle n < Real.pi / 2 := by
  rw [knnAngle_def]
  exact Real.arccos_lt_pi_div_two.mpr (knnLargestEigenvalue_pos hn)

/-- For $n \ge 2$, $\cos \theta(n) = \lambda(n)$. -/
theorem cos_knnAngle {n : ℕ} (hn : 2 ≤ n) :
    Real.cos (knnAngle n) = knnLargestEigenvalue n := by
  rw [knnAngle_def]
  exact Real.cos_arccos (by linarith [knnLargestEigenvalue_pos hn])
    (knnLargestEigenvalue_lt_one hn).le

/-- For $n \ge 2$, $\sin \theta(n) = \frac{\sqrt{n^2 - (n - 2)\sqrt{\Delta(n)}}}{\sqrt{2}\,n}$. -/
theorem sin_knnAngle {n : ℕ} (hn : 2 ≤ n) :
    Real.sin (knnAngle n) =
      Real.sqrt ((n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n)) /
        (Real.sqrt 2 * (n : ℝ)) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hpos : 0 < knnDiscriminant n := knnDiscriminant_pos hn
  have hsq : Real.sqrt (knnDiscriminant n) ^ 2 = (n : ℝ) ^ 2 + 4 * (n : ℝ) - 4 := by
    rw [Real.sq_sqrt hpos.le, knnDiscriminant_def]
  rw [knnAngle_def, Real.sin_arccos, knnLargestEigenvalue_def]
  have hrad :
      1 - (((n : ℝ) - 2 + Real.sqrt (knnDiscriminant n)) / (2 * (n : ℝ))) ^ 2 =
        ((n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n)) /
          (Real.sqrt 2 * (n : ℝ)) ^ 2 := by
    have h2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by positivity)
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    calc
      1 - (((n : ℝ) - 2 + Real.sqrt (knnDiscriminant n)) / (2 * (n : ℝ))) ^ 2
          = (4 * (n : ℝ) ^ 2 -
              (((n : ℝ) - 2) ^ 2 + 2 * ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n) +
                Real.sqrt (knnDiscriminant n) ^ 2)) / (4 * (n : ℝ) ^ 2) := by
            field_simp
            ring
      _ = (2 * ((n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n))) /
            (2 * (2 * (n : ℝ) ^ 2)) := by rw [hsq]; ring
      _ = ((n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n)) /
            (2 * (n : ℝ) ^ 2) := by rw [mul_div_mul_left _ _ (by norm_num)]
      _ = ((n : ℝ) ^ 2 - ((n : ℝ) - 2) * Real.sqrt (knnDiscriminant n)) /
            (Real.sqrt 2 * (n : ℝ)) ^ 2 := by rw [mul_pow, h2]
  rw [hrad, Real.sqrt_div (sq_sub_sub_two_mul_sqrt_knnDiscriminant_pos hn).le,
    Real.sqrt_sq (by positivity)]

/-! ### 3. Lemma 5.4: Lower Bound on the Eigenvector Normalization Factor -/

/-- Conjugate factorization
$(\Delta(n) - n\sqrt{\Delta(n)})(\Delta(n) + n\sqrt{\Delta(n)}) =
4(n^3 + 3n^2 - 8n + 4)$. -/
theorem knnDiscriminant_sub_mul_add_mul_sqrt {n : ℕ} (hn : 2 ≤ n) :
    (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)) *
      (knnDiscriminant n + (n : ℝ) * Real.sqrt (knnDiscriminant n)) =
        4 * ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 - 8 * (n : ℝ) + 4) := by
  have hsq : Real.sqrt (knnDiscriminant n) ^ 2 = (n : ℝ) ^ 2 + 4 * (n : ℝ) - 4 := by
    rw [Real.sq_sqrt (knnDiscriminant_pos hn).le, knnDiscriminant_def]
  calc
    (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)) *
        (knnDiscriminant n + (n : ℝ) * Real.sqrt (knnDiscriminant n))
        = knnDiscriminant n ^ 2 - (n : ℝ) ^ 2 * Real.sqrt (knnDiscriminant n) ^ 2 := by ring
    _ = ((n : ℝ) ^ 2 + 4 * (n : ℝ) - 4) ^ 2 -
          (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 + 4 * (n : ℝ) - 4) := by rw [hsq, knnDiscriminant_def]
    _ = 4 * ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 - 8 * (n : ℝ) + 4) := by ring

/-- For $n \ge 7$,
$\frac{\sqrt{2}(n + 1)}{2n(n + 2)} < \frac{1}{\sqrt{n}\sqrt{\Delta(n) - n\sqrt{\Delta(n)}}}$. -/
theorem knn_inv_sqrt_mul_sqrt_sub_gt {n : ℕ} (hn : 7 ≤ n) :
    Real.sqrt 2 * ((n : ℝ) + 1) / (2 * (n : ℝ) * ((n : ℝ) + 2)) <
      1 / (Real.sqrt (n : ℝ) *
        Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n))) := by
  have hn' : (7 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn2 : 2 ≤ n := by omega
  have hsub : 0 < knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n) :=
    knnDiscriminant_sub_mul_sqrt_pos hn2
  have hgt : (n : ℝ) + 1 < Real.sqrt (knnDiscriminant n) :=
    add_one_lt_sqrt_knnDiscriminant (by omega)
  have hprod := knnDiscriminant_sub_mul_add_mul_sqrt hn2
  have hnum : 2 * ((n : ℝ) + 1) ^ 2 <
      knnDiscriminant n + (n : ℝ) * Real.sqrt (knnDiscriminant n) := by
    have hmul : (n : ℝ) * ((n : ℝ) + 1) < (n : ℝ) * Real.sqrt (knnDiscriminant n) :=
      mul_lt_mul_of_pos_left hgt (by linarith)
    nth_rw 1 [knnDiscriminant_def]
    nlinarith
  have hden :
      (n : ℝ) * (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)) *
        (knnDiscriminant n + (n : ℝ) * Real.sqrt (knnDiscriminant n)) <
          4 * (n : ℝ) ^ 2 * ((n : ℝ) + 2) ^ 2 := by
    rw [mul_assoc, hprod]
    nlinarith
  have hkey :
      (n : ℝ) * (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)) *
        (2 * ((n : ℝ) + 1) ^ 2) <
          4 * (n : ℝ) ^ 2 * ((n : ℝ) + 2) ^ 2 :=
    lt_trans (mul_lt_mul_of_pos_left hnum (by positivity)) hden
  have hsq_lt :
      (Real.sqrt 2 * ((n : ℝ) + 1) / (2 * (n : ℝ) * ((n : ℝ) + 2))) ^ 2 <
        (1 / (Real.sqrt (n : ℝ) *
          Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n)))) ^ 2 := by
    simp only [div_pow, mul_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ)), Real.sq_sqrt hsub.le]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt

/-- For all sufficiently large $n$,
$\frac{\sqrt{2}(n + 1)}{2n(n + 2)} < \frac{1}{\sqrt{n}\sqrt{\Delta(n) - n\sqrt{\Delta(n)}}}$. -/
theorem eventually_knn_inv_sqrt_mul_sqrt_sub_gt :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.sqrt 2 * ((n : ℝ) + 1) / (2 * (n : ℝ) * ((n : ℝ) + 2)) <
        1 / (Real.sqrt (n : ℝ) *
          Real.sqrt (knnDiscriminant n - (n : ℝ) * Real.sqrt (knnDiscriminant n))) :=
  Filter.eventually_atTop.mpr ⟨7, fun _ hn ↦ knn_inv_sqrt_mul_sqrt_sub_gt hn⟩

end Papers.arxiv_2604_19134
