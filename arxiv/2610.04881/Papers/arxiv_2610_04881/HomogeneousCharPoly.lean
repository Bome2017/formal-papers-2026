module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thu Le-Anh, Tuan Phung-Duc,
   "Energy-performance tradeoffs in server farms with batch services and setup times",
   arXiv:2610.04881, https://arxiv.org/abs/2610.04881, DOI:
   https://doi.org/10.1016/j.peva.2025.102468. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thu Le-Anh, Tuan Phung-Duc,
"Energy-performance tradeoffs in server farms with batch services and setup times",
arXiv:2610.04881 (v1), https://arxiv.org/abs/2610.04881 (DOI: 10.1016/j.peva.2025.102468).
Original paper copyright (c) 2026 Thu Le-Anh, Tuan Phung-Duc, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2610_04881/README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Homogeneous Generator Blocks, Characteristic Polynomial, and Lemmas 1–2

This module formalizes the level-independent (homogeneous) generator blocks $Q_1, Q_0, Q_{-b}$,
the homogeneous rate-matrix equation Eq. (1), the diagonal characteristic polynomial Eq. (2),
the complex-analytic Rouché theorem proof of Lemma 1 for $i < c$ via `TauCeti.rouche`, the
boundary case $i = c$ under the stability condition $\lambda < c b \mu$, and the monotone
fixed-point iteration Eq. (4) of Lemma 2 from Section 4.1.1 and Appendices A.1–A.2 of
Thu Le-Anh and Tuan Phung-Duc, *"Energy-performance tradeoffs in server farms with batch services
and setup times"* (`arXiv:2610.04881v1`).

## Main declarations

* `Papers.arxiv_2610_04881.setBatchHomQ1`, `Papers.arxiv_2610_04881.setBatchHomQDown`,
  `Papers.arxiv_2610_04881.setBatchHomDiagLoss`, `Papers.arxiv_2610_04881.setBatchHomQ0`:
  homogeneous generator blocks $Q_1 = \lambda I$, $Q_{-b} = \mathrm{diag}(0, \mu, \ldots, c\mu)$,
  diagonal exit rates $q_j = \lambda + j\mu + (c - j)\alpha$, and intra-level block $Q_0$.
* `Papers.arxiv_2610_04881.IsSetBatchRateMatrix`: homogeneous rate-matrix equation
  $Q_1 + R Q_0 + R^{b+1} Q_{-b} = O$ (Eq. (1)).
* `Papers.arxiv_2610_04881.setBatchCharPoly`,
  `Papers.arxiv_2610_04881.setBatchCharPolyComplex`,
  `Papers.arxiv_2610_04881.setBatchFixedPointP`,
  `Papers.arxiv_2610_04881.setBatchFixedPointQ`: real and complex diagonal characteristic
  polynomials Eq. (2) and fixed-point coefficients $p, q$ in Eq. (3).
* `Papers.arxiv_2610_04881.rouche_norm_lt_on_unit_circle`,
  `Papers.arxiv_2610_04881.zeroCount_setBatchCharPolyComplex_unitBall_eq_one`,
  `Papers.arxiv_2610_04881.existsUnique_root_setBatchCharPolyComplex_unitBall`: Appendix A.1
  application of Rouché's theorem (`TauCeti.rouche`) showing a unique complex root in the open
  unit disk for $i < c$.
* `Papers.arxiv_2610_04881.rouche_eq_at_one_of_eq_c`,
  `Papers.arxiv_2610_04881.no_root_setBatchCharPoly_Ioo_of_ge_stability`: boundary erratum
  verification at $i = c$ showing $|f(1)| = |g(1)|$ on the unit circle and necessity of
  $\lambda < c b \mu$.
* `Papers.arxiv_2610_04881.existsUnique_root_setBatchCharPoly_Ioo_of_lt`,
  `Papers.arxiv_2610_04881.existsUnique_root_setBatchCharPoly_Ioo`,
  `Papers.arxiv_2610_04881.setBatchDiagRoot`: Lemma 1 across all $0 \le i \le c$.
* `Papers.arxiv_2610_04881.setBatchDiagSeq`,
  `Papers.arxiv_2610_04881.tendsto_setBatchDiagSeq`,
  `Papers.arxiv_2610_04881.lemma2_setBatchDiagSeq`: Eq. (4) iteration and Lemma 2.

## Source correspondence

* Homogeneous blocks $Q_1, Q_0, Q_{-b}$: Section 4.1, lines 210–224; Section 4.2, lines 395–409.
* Homogeneous rate-matrix equation `\label{eq:1}`: Section 4.1.1, Eq. (1), line 282.
* Diagonal characteristic equation `\label{eq:2}`: Section 4.1.1, Eq. (2), line 286.
* Root existence and uniqueness `\label{lem:1}`, `\label{Ad:1}`: Section 4.1.1, Lemma 1, line 290;
  Appendix A.1, lines 1025–1035.
* Fixed-point form `\label{eq:3}`, iteration `\label{eq:4}`, and monotone convergence
  `\label{lem:2}`, `\label{Ad:2}`: Section 4.1.1, lines 294–306; Appendix A.2, lines 1037–1058.

## Formalization Notes

* In Appendix A.1 (`\label{Ad:1}`, line 1032), the strict unit-circle Rouché inequality
  $|f(z)| < |g(z)|$ on $|z| = 1$ holds for $0 \le i < c$ (where $(c - i)\alpha > 0$), while at
  $i = c$ one has $f(1) = g(1) = \lambda + c\mu$ (`rouche_eq_at_one_of_eq_c`). For $i = c$, the
  unique root in $(0, 1)$ exists precisely under the standing stability condition
  $\lambda < c b \mu$ (Section 4.1, line 160; `no_root_setBatchCharPoly_Ioo_of_ge_stability`).
-/

public section

namespace Papers.arxiv_2610_04881

open Matrix Metric

/-! ### 1. Homogeneous Generator Blocks and Rate-Matrix Equation -/

/-- The homogeneous arrival transition block $Q_1 = \lambda I$ on `Fin (c + 1)`
(Section 4.1, line 212; Section 4.2, line 397). -/
def setBatchHomQ1 (c : ℕ) (lam : ℝ) : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ :=
  lam • (1 : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ)

theorem setBatchHomQ1_def (c : ℕ) (lam : ℝ) :
    setBatchHomQ1 c lam = lam • (1 : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) := by rfl

@[simp, grind =]
theorem setBatchHomQ1_apply (c : ℕ) (lam : ℝ) (j k : Fin (c + 1)) :
    setBatchHomQ1 c lam j k = if j = k then lam else 0 := by
  simp [setBatchHomQ1, Matrix.one_apply]

theorem setBatchHomQ1_apply_self (c : ℕ) (lam : ℝ) (j : Fin (c + 1)) :
    setBatchHomQ1 c lam j j = lam := by simp

theorem setBatchHomQ1_apply_of_ne {c : ℕ} {lam : ℝ} {j k : Fin (c + 1)} (h : j ≠ k) :
    setBatchHomQ1 c lam j k = 0 := by simp [h]

/-- The arrival generator block $Q_1 = \lambda I$ is upper-triangular. -/
theorem blockTriangular_setBatchHomQ1 (c : ℕ) (lam : ℝ) :
    (setBatchHomQ1 c lam).BlockTriangular id :=
  fun _ _ hkj ↦ setBatchHomQ1_apply_of_ne (ne_of_gt hkj)

/-- The homogeneous batch-service completion block
$Q_{-b} = \mathrm{diag}(0, \mu, \ldots, c\mu)$ on `Fin (c + 1)`
(Section 4.1, line 213; Section 4.2, line 398). -/
def setBatchHomQDown (c : ℕ) (mu : ℝ) : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ :=
  Matrix.diagonal fun j : Fin (c + 1) ↦ (j.1 : ℝ) * mu

theorem setBatchHomQDown_def (c : ℕ) (mu : ℝ) :
    setBatchHomQDown c mu = Matrix.diagonal fun j : Fin (c + 1) ↦ (j.1 : ℝ) * mu := by rfl

@[simp, grind =]
theorem setBatchHomQDown_apply (c : ℕ) (mu : ℝ) (j k : Fin (c + 1)) :
    setBatchHomQDown c mu j k = if j = k then (j.1 : ℝ) * mu else 0 := by
  simp [setBatchHomQDown, Matrix.diagonal_apply]

theorem setBatchHomQDown_apply_self (c : ℕ) (mu : ℝ) (j : Fin (c + 1)) :
    setBatchHomQDown c mu j j = (j.1 : ℝ) * mu := by simp

theorem setBatchHomQDown_apply_of_ne {c : ℕ} {mu : ℝ} {j k : Fin (c + 1)} (h : j ≠ k) :
    setBatchHomQDown c mu j k = 0 := by simp [h]

/-- The batch-service completion block $Q_{-b}$ is upper-triangular. -/
theorem blockTriangular_setBatchHomQDown (c : ℕ) (mu : ℝ) :
    (setBatchHomQDown c mu).BlockTriangular id :=
  fun _ _ hkj ↦ setBatchHomQDown_apply_of_ne (ne_of_gt hkj)

/-- The homogeneous diagonal total transition rate $q_j = \lambda + j\mu + (c - j)\alpha$
out of server state $j \in \{0, \ldots, c\}$ (Section 4.1, line 224; Section 4.2, line 409). -/
def setBatchHomDiagLoss (c : ℕ) (lam mu alpha : ℝ) (j : Fin (c + 1)) : ℝ :=
  lam + (j.1 : ℝ) * mu + ((c - j.1 : ℕ) : ℝ) * alpha

@[simp, grind =]
theorem setBatchHomDiagLoss_def (c : ℕ) (lam mu alpha : ℝ) (j : Fin (c + 1)) :
    setBatchHomDiagLoss c lam mu alpha j =
      lam + (j.1 : ℝ) * mu + ((c - j.1 : ℕ) : ℝ) * alpha := by rfl

/-- Under $\lambda > 0$ and $\mu, \alpha \ge 0$, the diagonal loss rate $q_j$ is positive. -/
theorem setBatchHomDiagLoss_pos {c : ℕ} {lam mu alpha : ℝ}
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (j : Fin (c + 1)) :
    0 < setBatchHomDiagLoss c lam mu alpha j := by
  unfold setBatchHomDiagLoss
  linarith [mul_nonneg (Nat.cast_nonneg j.1) hmu, mul_nonneg (Nat.cast_nonneg (c - j.1)) halpha]

/-- The homogeneous intra-level phase transition block $Q_0$ on `Fin (c + 1)` with diagonal
entries $-q_j$ and superdiagonal entries $(c - j)\alpha$ (Section 4.1, lines 216–224). -/
def setBatchHomQ0 (c : ℕ) (lam mu alpha : ℝ) : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ :=
  Matrix.of fun j k : Fin (c + 1) ↦
    if k.1 = j.1 then -setBatchHomDiagLoss c lam mu alpha j
    else if k.1 = j.1 + 1 then ((c - j.1 : ℕ) : ℝ) * alpha
    else 0

theorem setBatchHomQ0_def (c : ℕ) (lam mu alpha : ℝ) :
    setBatchHomQ0 c lam mu alpha =
      Matrix.of fun j k : Fin (c + 1) ↦
        if k.1 = j.1 then -setBatchHomDiagLoss c lam mu alpha j
        else if k.1 = j.1 + 1 then ((c - j.1 : ℕ) : ℝ) * alpha
        else 0 := by rfl

@[simp, grind =]
theorem setBatchHomQ0_apply (c : ℕ) (lam mu alpha : ℝ) (j k : Fin (c + 1)) :
    setBatchHomQ0 c lam mu alpha j k =
      if k.1 = j.1 then -setBatchHomDiagLoss c lam mu alpha j
      else if k.1 = j.1 + 1 then ((c - j.1 : ℕ) : ℝ) * alpha
      else 0 := by rfl

theorem setBatchHomQ0_apply_self (c : ℕ) (lam mu alpha : ℝ) (j : Fin (c + 1)) :
    setBatchHomQ0 c lam mu alpha j j = -setBatchHomDiagLoss c lam mu alpha j := by simp

theorem setBatchHomQ0_apply_of_lt {c : ℕ} {lam mu alpha : ℝ} {j k : Fin (c + 1)} (h : k < j) :
    setBatchHomQ0 c lam mu alpha j k = 0 := by
  have h1 : k.1 ≠ j.1 := Nat.ne_of_lt h
  have h2 : k.1 ≠ j.1 + 1 := by omega
  simp [h1, h2]

/-- The intra-level transition block $Q_0$ is upper-triangular. -/
theorem blockTriangular_setBatchHomQ0 (c : ℕ) (lam mu alpha : ℝ) :
    (setBatchHomQ0 c lam mu alpha).BlockTriangular id :=
  fun _ _ hkj ↦ setBatchHomQ0_apply_of_lt hkj

private lemma setBatchHomQ0_apply_split (c : ℕ) (lam mu alpha : ℝ) (j k : Fin (c + 1)) :
    setBatchHomQ0 c lam mu alpha j k =
      (if k = j then -setBatchHomDiagLoss c lam mu alpha j else 0) +
        (if k.1 = j.1 + 1 then ((c - j.1 : ℕ) : ℝ) * alpha else 0) := by
  rw [setBatchHomQ0_apply]
  by_cases hkj : k = j
  · subst hkj; simp
  · have hval : k.1 ≠ j.1 := fun h ↦ hkj (Fin.ext h)
    simp [hkj, hval]

/-- Every row $j$ of the intra-level generator block $Q_0$ sums to $-(\lambda + j\mu)$. -/
theorem sum_row_setBatchHomQ0 (c : ℕ) (lam mu alpha : ℝ) (j : Fin (c + 1)) :
    ∑ k : Fin (c + 1), setBatchHomQ0 c lam mu alpha j k = -(lam + (j.1 : ℝ) * mu) := by
  simp_rw [setBatchHomQ0_apply_split, Finset.sum_add_distrib]
  have hdiag :
      ∑ x : Fin (c + 1), (if x = j then -setBatchHomDiagLoss c lam mu alpha j else 0) =
        -setBatchHomDiagLoss c lam mu alpha j := by simp
  have hsup :
      ∑ x : Fin (c + 1), (if x.1 = j.1 + 1 then ((c - j.1 : ℕ) : ℝ) * alpha else 0) =
        ((c - j.1 : ℕ) : ℝ) * alpha := by
    by_cases hj : j.1 < c
    · let k1 : Fin (c + 1) := ⟨j.1 + 1, by omega⟩
      have hiff : ∀ x : Fin (c + 1), (x.1 = j.1 + 1) ↔ x = k1 :=
        fun x ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ by subst h; rfl⟩
      simp_rw [hiff]; simp
    · have hjc : c - j.1 = 0 := by omega
      simp [hjc]
  rw [hdiag, hsup, setBatchHomDiagLoss_def]; ring

/-- Row-sum conservativity of the homogeneous generator blocks:
$(Q_1 + Q_0 + Q_{-b}) \mathbf{e} = \mathbf{0}$. -/
theorem mulVec_one_setBatchHomGenerator (c : ℕ) (lam mu alpha : ℝ) :
    (setBatchHomQ1 c lam + setBatchHomQ0 c lam mu alpha + setBatchHomQDown c mu) *ᵥ
      (1 : Fin (c + 1) → ℝ) = 0 := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Pi.one_apply, mul_one,
    Pi.zero_apply, Finset.sum_add_distrib]
  have h1 : ∑ k : Fin (c + 1), setBatchHomQ1 c lam j k = lam := by simp [setBatchHomQ1_apply]
  have h2 : ∑ k : Fin (c + 1), setBatchHomQDown c mu j k = (j.1 : ℝ) * mu := by
    simp [setBatchHomQDown_apply]
  rw [sum_row_setBatchHomQ0, h1, h2]; ring

/-- The homogeneous rate-matrix equation $Q_1 + R Q_0 + R^{b+1} Q_{-b} = O$
(Section 4.1.1, Eq. (1), line 282). -/
def IsSetBatchRateMatrix (c b : ℕ) (lam mu alpha : ℝ)
    (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) : Prop :=
  setBatchHomQ1 c lam + R * setBatchHomQ0 c lam mu alpha +
    R ^ (b + 1) * setBatchHomQDown c mu = 0

@[simp, grind =]
theorem isSetBatchRateMatrix_iff (c b : ℕ) (lam mu alpha : ℝ)
    (R : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) :
    IsSetBatchRateMatrix c b lam mu alpha R ↔
      setBatchHomQ1 c lam + R * setBatchHomQ0 c lam mu alpha +
        R ^ (b + 1) * setBatchHomQDown c mu = 0 := Iff.rfl

/-! ### 2. Diagonal Characteristic Polynomial, Rouché Theorem, and Lemma 1 -/

/-- The scalar characteristic polynomial
$P_i(r) = \lambda - (\lambda + i\mu + (c - i)\alpha) r + i\mu r^{b+1}$ for $r_{i, i}$
(Section 4.1.1, Eq. (2), line 286). -/
def setBatchCharPoly (c b i : ℕ) (lam mu alpha r : ℝ) : ℝ :=
  lam - (lam + (i : ℝ) * mu + ((c - i : ℕ) : ℝ) * alpha) * r + (i : ℝ) * mu * r ^ (b + 1)

/-- Complex-valued diagonal characteristic polynomial
$h_i(z) = \lambda - (\lambda + i\mu + (c - i)\alpha) z + i\mu z^{b+1}$ used in Appendix A.1
(line 1032). -/
def setBatchCharPolyComplex (c b i : ℕ) (lam mu alpha : ℝ) (z : ℂ) : ℂ :=
  (lam : ℂ) + (i : ℂ) * (mu : ℂ) * z ^ (b + 1) -
    ((lam + (i : ℝ) * mu + ((c - i : ℕ) : ℝ) * alpha : ℝ) : ℂ) * z

@[grind =]
theorem setBatchCharPoly_def (c b i : ℕ) (lam mu alpha r : ℝ) :
    setBatchCharPoly c b i lam mu alpha r =
      lam - (lam + (i : ℝ) * mu + ((c - i : ℕ) : ℝ) * alpha) * r +
        (i : ℝ) * mu * r ^ (b + 1) := by rfl

@[grind =]
theorem setBatchCharPolyComplex_def (c b i : ℕ) (lam mu alpha : ℝ) (z : ℂ) :
    setBatchCharPolyComplex c b i lam mu alpha z =
      (lam : ℂ) + (i : ℂ) * (mu : ℂ) * z ^ (b + 1) -
        ((lam + (i : ℝ) * mu + ((c - i : ℕ) : ℝ) * alpha : ℝ) : ℂ) * z := by rfl

@[simp]
theorem setBatchCharPolyComplex_ofReal (c b i : ℕ) (lam mu alpha r : ℝ) :
    setBatchCharPolyComplex c b i lam mu alpha (r : ℂ) =
      (setBatchCharPoly c b i lam mu alpha r : ℂ) := by
  simp only [setBatchCharPolyComplex_def, setBatchCharPoly_def]
  push_cast
  ring

@[simp, grind =]
theorem setBatchCharPoly_zero (c b i : ℕ) (lam mu alpha : ℝ) :
    setBatchCharPoly c b i lam mu alpha 0 = lam := by simp [setBatchCharPoly]

@[simp, grind =]
theorem setBatchCharPoly_one (c b i : ℕ) (lam mu alpha : ℝ) :
    setBatchCharPoly c b i lam mu alpha 1 = -(((c - i : ℕ) : ℝ) * alpha) := by
  unfold setBatchCharPoly; ring

/-- The constant term $p = \frac{\lambda}{\lambda + i\mu + (c - i)\alpha}$ in Eq. (3)
(Section 4.1.1, line 298). -/
noncomputable def setBatchFixedPointP (c i : ℕ) (lam mu alpha : ℝ) : ℝ :=
  lam / (lam + (i : ℝ) * mu + ((c - i : ℕ) : ℝ) * alpha)

@[simp, grind =]
theorem setBatchFixedPointP_def (c i : ℕ) (lam mu alpha : ℝ) :
    setBatchFixedPointP c i lam mu alpha =
      lam / (lam + (i : ℝ) * mu + ((c - i : ℕ) : ℝ) * alpha) := by rfl

/-- The degree-$(b+1)$ coefficient $q = \frac{i\mu}{\lambda + i\mu + (c - i)\alpha}$ in Eq. (3)
(Section 4.1.1, line 298). -/
noncomputable def setBatchFixedPointQ (c i : ℕ) (lam mu alpha : ℝ) : ℝ :=
  ((i : ℝ) * mu) / (lam + (i : ℝ) * mu + ((c - i : ℕ) : ℝ) * alpha)

@[simp, grind =]
theorem setBatchFixedPointQ_def (c i : ℕ) (lam mu alpha : ℝ) :
    setBatchFixedPointQ c i lam mu alpha =
      ((i : ℝ) * mu) / (lam + (i : ℝ) * mu + ((c - i : ℕ) : ℝ) * alpha) := by rfl

/-- Equivalence between Eq. (2) and the fixed-point form $r = p + q r^{b+1}$ of
Eq. (3) (`\label{eq:3}`, line 296). -/
theorem setBatchCharPoly_eq_zero_iff_fixedPoint {c b i : ℕ} {lam mu alpha r : ℝ}
    (hdenom : 0 < lam + (i : ℝ) * mu + ((c - i : ℕ) : ℝ) * alpha) :
    setBatchCharPoly c b i lam mu alpha r = 0 ↔
      r = setBatchFixedPointP c i lam mu alpha +
        setBatchFixedPointQ c i lam mu alpha * r ^ (b + 1) := by
  let D := lam + (i : ℝ) * mu + ((c - i : ℕ) : ℝ) * alpha
  have hne : D ≠ 0 := ne_of_gt hdenom
  have hId :
      (setBatchFixedPointP c i lam mu alpha +
        setBatchFixedPointQ c i lam mu alpha * r ^ (b + 1) - r) * D =
        setBatchCharPoly c b i lam mu alpha r := by
    unfold setBatchFixedPointP setBatchFixedPointQ setBatchCharPoly
    change (lam / D + (i : ℝ) * mu / D * r ^ (b + 1) - r) * D =
      lam - D * r + (i : ℝ) * mu * r ^ (b + 1)
    calc
      (lam / D + (i : ℝ) * mu / D * r ^ (b + 1) - r) * D
        = lam / D * D + ((i : ℝ) * mu / D * D) * r ^ (b + 1) - D * r := by ring
      _ = lam - D * r + (i : ℝ) * mu * r ^ (b + 1) := by
        rw [div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne]; ring
  rw [← hId, mul_eq_zero, or_iff_left hne, sub_eq_zero, eq_comm]

/-- The strict Rouché inequality $|f(z)| < |g(z)|$ on $|z| = 1$ for
$f(z) = \lambda + i\mu z^{b+1}$ and $g(z) = (\lambda + i\mu + (c - i)\alpha) z$ when $i < c$
(Appendix A.1, lines 1032–1034). -/
theorem rouche_norm_lt_on_unit_circle {c b i : ℕ} {lam mu alpha : ℝ}
    (hi : i < c) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 < alpha)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(lam : ℂ) + (i : ℂ) * (mu : ℂ) * z ^ (b + 1)‖ <
      ‖((lam + (i : ℝ) * mu + ((c - i : ℕ) : ℝ) * alpha : ℝ) : ℂ) * z‖ := by
  have h1 := norm_add_le (lam : ℂ) ((i : ℂ) * (mu : ℂ) * z ^ (b + 1))
  have hlam_norm : ‖(lam : ℂ)‖ = lam := by rw [Complex.norm_real, Real.norm_of_nonneg hlam]
  have himu_nonneg : 0 ≤ (i : ℝ) * mu := mul_nonneg (Nat.cast_nonneg i) hmu
  have himu_norm : ‖(i : ℂ) * (mu : ℂ) * z ^ (b + 1)‖ = (i : ℝ) * mu := by
    have hcast : (i : ℂ) * (mu : ℂ) = (((i : ℝ) * mu : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, norm_mul, Complex.norm_real, Real.norm_of_nonneg himu_nonneg,
      norm_pow, hz, one_pow, mul_one]
  have hpos_alpha : 0 < ((c - i : ℕ) : ℝ) * alpha :=
    mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)) halpha
  have htot_nonneg : 0 ≤ lam + (i : ℝ) * mu + ((c - i : ℕ) : ℝ) * alpha := by linarith
  have hg_norm :
      ‖((lam + (i : ℝ) * mu + ((c - i : ℕ) : ℝ) * alpha : ℝ) : ℂ) * z‖ =
        lam + (i : ℝ) * mu + ((c - i : ℕ) : ℝ) * alpha := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg htot_nonneg, hz, mul_one]
  linarith

/-- Boundary-case counterexample to the literal strict Rouché inequality at $i = c$
(Appendix A.1, line 1032): at $z = 1$ on the unit circle, $f(1) = g(1) = \lambda + c\mu$, so
$\|f(1)\| = \|g(1)\|$ and $\|f(1)\| < \|g(1)\|$ fails. -/
theorem rouche_eq_at_one_of_eq_c (c b : ℕ) (lam mu alpha : ℝ) :
    ((lam : ℂ) + (c : ℂ) * (mu : ℂ) * (1 : ℂ) ^ (b + 1)) =
      ((lam + (c : ℝ) * mu + ((c - c : ℕ) : ℝ) * alpha : ℝ) : ℂ) * (1 : ℂ) ∧
    ¬ (‖(lam : ℂ) + (c : ℂ) * (mu : ℂ) * (1 : ℂ) ^ (b + 1)‖ <
      ‖((lam + (c : ℝ) * mu + ((c - c : ℕ) : ℝ) * alpha : ℝ) : ℂ) * (1 : ℂ)‖) := by
  have heq :
      ((lam : ℂ) + (c : ℂ) * (mu : ℂ) * (1 : ℂ) ^ (b + 1)) =
        ((lam + (c : ℝ) * mu + ((c - c : ℕ) : ℝ) * alpha : ℝ) : ℂ) * (1 : ℂ) := by
    simp
  exact ⟨heq, by rw [heq]; exact lt_irrefl _⟩

private lemma analyticAt_setBatchCharPolyComplex (c b i : ℕ) (lam mu alpha : ℝ) (z : ℂ) :
    AnalyticAt ℂ (setBatchCharPolyComplex c b i lam mu alpha) z := by
  have heq : setBatchCharPolyComplex c b i lam mu alpha =
      (fun w : ℂ ↦ (lam : ℂ) + (i : ℂ) * (mu : ℂ) * w ^ (b + 1) -
        ((lam + (i : ℝ) * mu + ((c - i : ℕ) : ℝ) * alpha : ℝ) : ℂ) * w) := by
    ext w; exact setBatchCharPolyComplex_def c b i lam mu alpha w
  rw [heq]
  exact (analyticAt_const.add ((analyticAt_const.mul analyticAt_const).mul
    (analyticAt_id.pow (b + 1)))).sub (analyticAt_const.mul analyticAt_id)

private lemma analyticOrderAt_setBatchCharPolyComplex_ne_top {c b i : ℕ} {lam mu alpha : ℝ}
    (hi : i < c) (halpha : 0 < alpha) (z : ℂ) :
    analyticOrderAt (setBatchCharPolyComplex c b i lam mu alpha) z ≠ ⊤ := by
  have hAn : AnalyticOnNhd ℂ (setBatchCharPolyComplex c b i lam mu alpha) Set.univ :=
    fun w _ ↦ analyticAt_setBatchCharPolyComplex c b i lam mu alpha w
  have h1_ne : setBatchCharPolyComplex c b i lam mu alpha 1 ≠ 0 := by
    have hval : setBatchCharPolyComplex c b i lam mu alpha 1 =
        (-(((c - i : ℕ) : ℝ) * alpha) : ℂ) := by
      have h := setBatchCharPolyComplex_ofReal c b i lam mu alpha 1
      rw [setBatchCharPoly_one] at h
      simpa using h
    rw [hval]
    have hpos : 0 < ((c - i : ℕ) : ℝ) * alpha :=
      mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)) halpha
    have hne : ((-(((c - i : ℕ) : ℝ) * alpha) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith)
    simpa using hne
  have hord1 : analyticOrderAt (setBatchCharPolyComplex c b i lam mu alpha) 1 ≠ ⊤ := by
    rw [(hAn 1 (Set.mem_univ 1)).analyticOrderAt_eq_zero.mpr h1_ne]
    exact WithTop.zero_ne_top
  exact hAn.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ 1) (Set.mem_univ z) hord1

/-- Application of Rouché's theorem (`TauCeti.rouche`, Appendix A.1, lines
1029–1034): for $0 \le i < c$ with $\lambda \ge 0$, $\mu \ge 0$, and $\alpha > 0$, the complex
characteristic polynomial `setBatchCharPolyComplex c b i lam mu alpha` has total zero
multiplicity `1` in the open unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem zeroCount_setBatchCharPolyComplex_unitBall_eq_one {c b i : ℕ} {lam mu alpha : ℝ}
    (hi : i < c) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 < alpha) :
    (∑ᶠ z ∈ ball (0 : ℂ) 1,
      analyticOrderNatAt (setBatchCharPolyComplex c b i lam mu alpha) z) = 1 := by
  let A : ℂ := ((lam + (i : ℝ) * mu + ((c - i : ℕ) : ℝ) * alpha : ℝ) : ℂ)
  let g : ℂ → ℂ := fun z ↦ A * z
  let h : ℂ → ℂ := fun z ↦ -setBatchCharPolyComplex c b i lam mu alpha z
  have hA_pos : 0 < lam + (i : ℝ) * mu + ((c - i : ℕ) : ℝ) * alpha := by
    have h1 : 0 ≤ (i : ℝ) * mu := mul_nonneg (Nat.cast_nonneg i) hmu
    have h2 : 0 < ((c - i : ℕ) : ℝ) * alpha :=
      mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)) halpha
    linarith
  have hA_ne : A ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hA_pos)
  have hg_an : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) 1) :=
    fun z _ ↦ analyticAt_const.mul analyticAt_id
  have hh_an : AnalyticOnNhd ℂ h (closedBall (0 : ℂ) 1) :=
    fun z _ ↦ (analyticAt_setBatchCharPolyComplex c b i lam mu alpha z).neg
  have hstrict : ∀ z ∈ sphere (0 : ℂ) 1, ‖g z - h z‖ < ‖g z‖ := by
    intro z hz
    have hzn : ‖z‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hz
    have hsub : g z - h z = (lam : ℂ) + (i : ℂ) * (mu : ℂ) * z ^ (b + 1) := by
      simp only [g, h, setBatchCharPolyComplex_def, A]
      ring
    rw [hsub]
    exact rouche_norm_lt_on_unit_circle hi hlam hmu halpha hzn
  have hrouche := TauCeti.rouche hg_an hh_an hstrict
  have hord_neg : ∀ z : ℂ,
      analyticOrderNatAt h z =
        analyticOrderNatAt (setBatchCharPolyComplex c b i lam mu alpha) z := by
    intro z
    have heq : h = (fun _ : ℂ ↦ (-1 : ℂ)) * setBatchCharPolyComplex c b i lam mu alpha := by
      ext w; simp [h]
    have hfa := analyticAt_setBatchCharPolyComplex c b i lam mu alpha z
    have hne_c : analyticOrderAt (fun _ : ℂ ↦ (-1 : ℂ)) z ≠ ⊤ := by
      rw [analyticAt_const.analyticOrderAt_eq_zero.mpr (by norm_num)]
      exact WithTop.zero_ne_top
    have hne_f := analyticOrderAt_setBatchCharPolyComplex_ne_top (b := b) (lam := lam) (mu := mu)
      hi halpha z
    rw [heq, analyticOrderNatAt_mul analyticAt_const hfa hne_c hne_f]
    have h0_ord : analyticOrderAt (fun _ : ℂ ↦ (-1 : ℂ)) z = 0 :=
      analyticAt_const.analyticOrderAt_eq_zero.mpr (by norm_num)
    have h0 : analyticOrderNatAt (fun _ : ℂ ↦ (-1 : ℂ)) z = 0 := by
      rw [analyticOrderNatAt, h0_ord]; rfl
    rw [h0, zero_add]
  have hord_g0 : analyticOrderNatAt g 0 = 1 := by
    have heq_g : g = (fun _ : ℂ ↦ A) * (id : ℂ → ℂ) := by ext z; rfl
    have hne_A : analyticOrderAt (fun _ : ℂ ↦ A) 0 ≠ ⊤ := by
      rw [analyticAt_const.analyticOrderAt_eq_zero.mpr hA_ne]
      exact WithTop.zero_ne_top
    have hid : analyticOrderAt (id : ℂ → ℂ) 0 = 1 := analyticOrderAt_id
    have hne_id : analyticOrderAt (id : ℂ → ℂ) 0 ≠ ⊤ := by
      rw [hid]; exact ENat.natCast_ne_top 1
    rw [heq_g, analyticOrderNatAt_mul analyticAt_const analyticAt_id hne_A hne_id]
    have hA0 : analyticOrderNatAt (fun _ : ℂ ↦ A) 0 = 0 := by
      simp [analyticOrderNatAt, analyticAt_const.analyticOrderAt_eq_zero.mpr hA_ne]
    have hid0 : analyticOrderNatAt (id : ℂ → ℂ) 0 = 1 := by
      simp [analyticOrderNatAt, hid]
    rw [hA0, hid0]
  have hord_g_ne : ∀ z : ℂ, z ≠ 0 → analyticOrderNatAt g z = 0 := by
    intro z hz
    have hgz : g z ≠ 0 := mul_ne_zero hA_ne hz
    have hgan : AnalyticAt ℂ g z := analyticAt_const.mul analyticAt_id
    simp [analyticOrderNatAt, hgan.analyticOrderAt_eq_zero.mpr hgz]
  have hsum_g : (∑ᶠ z ∈ ball (0 : ℂ) 1, analyticOrderNatAt g z) = 1 := by
    have h0 : (∑ᶠ (z : ℂ), ∑ᶠ (_ : z ∈ ball (0 : ℂ) 1), analyticOrderNatAt g z) =
        ∑ᶠ (_ : (0 : ℂ) ∈ ball (0 : ℂ) 1), analyticOrderNatAt g 0 := by
      refine finsum_eq_single _ (0 : ℂ) fun z hz ↦ ?_
      simp [hord_g_ne z hz]
    have hmem0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
    have : Unique ((0 : ℂ) ∈ ball (0 : ℂ) 1) := ⟨⟨hmem0⟩, fun _ ↦ rfl⟩
    rw [h0, finsum_unique, hord_g0]
  have hsum_h :
      (∑ᶠ z ∈ ball (0 : ℂ) 1, analyticOrderNatAt h z) =
        ∑ᶠ z ∈ ball (0 : ℂ) 1,
          analyticOrderNatAt (setBatchCharPolyComplex c b i lam mu alpha) z := by
    refine finsum_congr fun z ↦ ?_
    exact finsum_congr fun _ ↦ hord_neg z
  rw [← hsum_h, ← hrouche, hsum_g]

/-- The off-diagonal denominator
$\lambda + (c - j)\alpha + j\mu - j\mu \sum_{k=0}^b r_i^{b-k} r_j^k$
(Section 4.1.1, lines 320 and 325). -/
def setBatchOffDiagDenom (c b : ℕ) (lam mu alpha : ℝ) (ri rj : ℝ) (j : ℕ) : ℝ :=
  lam + ((c - j : ℕ) : ℝ) * alpha + (j : ℝ) * mu -
    (j : ℝ) * mu * ∑ k ∈ Finset.range (b + 1), ri ^ (b - k) * rj ^ k

@[simp, grind =]
theorem setBatchOffDiagDenom_def (c b : ℕ) (lam mu alpha : ℝ) (ri rj : ℝ) (j : ℕ) :
    setBatchOffDiagDenom c b lam mu alpha ri rj j =
      lam + ((c - j : ℕ) : ℝ) * alpha + (j : ℝ) * mu -
        (j : ℝ) * mu * ∑ k ∈ Finset.range (b + 1), ri ^ (b - k) * rj ^ k := by rfl

private lemma mul_sum_pow_sub_eq_pow_sub_pow (b : ℕ) (x y : ℝ) :
    (x - y) * ∑ k ∈ Finset.range (b + 1), x ^ (b - k) * y ^ k =
      x ^ (b + 1) - y ^ (b + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ]
    have hsum :
        ∑ k ∈ Finset.range (b + 1), x ^ (b + 1 - k) * y ^ k =
          x * ∑ k ∈ Finset.range (b + 1), x ^ (b - k) * y ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Nat.succ_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), pow_succ']; ring
    rw [hsum, Nat.sub_self, pow_zero, one_mul]
    calc
      (x - y) * (x * ∑ k ∈ Finset.range (b + 1), x ^ (b - k) * y ^ k + y ^ (b + 1))
        = x * ((x - y) * ∑ k ∈ Finset.range (b + 1), x ^ (b - k) * y ^ k) +
            (x - y) * y ^ (b + 1) := by ring
      _ = x * (x ^ (b + 1) - y ^ (b + 1)) + (x - y) * y ^ (b + 1) := by rw [ih]
      _ = x ^ (b + 2) - y ^ (b + 2) := by simp only [pow_succ']; ring

/-- Difference factorization of the diagonal characteristic polynomial:
$P_j(x) - P_j(y) = -(x - y)\,\mathrm{setBatchOffDiagDenom}(x, y, j)$. -/
theorem setBatchCharPoly_sub_setBatchCharPoly (c b j : ℕ) (lam mu alpha x y : ℝ) :
    setBatchCharPoly c b j lam mu alpha x - setBatchCharPoly c b j lam mu alpha y =
      -(x - y) * setBatchOffDiagDenom c b lam mu alpha x y j := by
  unfold setBatchCharPoly setBatchOffDiagDenom
  have hpow := (mul_sum_pow_sub_eq_pow_sub_pow b x y).symm
  calc
    lam - (lam + (j : ℝ) * mu + ((c - j : ℕ) : ℝ) * alpha) * x + (j : ℝ) * mu * x ^ (b + 1) -
        (lam - (lam + (j : ℝ) * mu + ((c - j : ℕ) : ℝ) * alpha) * y +
          (j : ℝ) * mu * y ^ (b + 1))
      = -(x - y) * (lam + (j : ℝ) * mu + ((c - j : ℕ) : ℝ) * alpha) +
          (j : ℝ) * mu * (x ^ (b + 1) - y ^ (b + 1)) := by ring
    _ = -(x - y) *
          (lam + ((c - j : ℕ) : ℝ) * alpha + (j : ℝ) * mu -
            (j : ℝ) * mu * ∑ k ∈ Finset.range (b + 1), x ^ (b - k) * y ^ k) := by
      rw [hpow]; ring

private lemma one_sub_mul_setBatchOffDiagDenom_one (c b j : ℕ) (lam mu alpha r : ℝ) :
    (1 - r) * setBatchOffDiagDenom c b lam mu alpha 1 r j =
      setBatchCharPoly c b j lam mu alpha r + ((c - j : ℕ) : ℝ) * alpha := by
  have h := setBatchCharPoly_sub_setBatchCharPoly c b j lam mu alpha 1 r
  rw [setBatchCharPoly_one] at h; linarith

private lemma setBatchOffDiagDenom_sub_one (c b j : ℕ) (lam mu alpha ri rj : ℝ) :
    setBatchOffDiagDenom c b lam mu alpha ri rj j -
      setBatchOffDiagDenom c b lam mu alpha 1 rj j =
      (j : ℝ) * mu * ∑ k ∈ Finset.range (b + 1), (1 - ri ^ (b - k)) * rj ^ k := by
  unfold setBatchOffDiagDenom
  have hsum :
      (∑ k ∈ Finset.range (b + 1), (1 : ℝ) ^ (b - k) * rj ^ k) -
        (∑ k ∈ Finset.range (b + 1), ri ^ (b - k) * rj ^ k) =
        ∑ k ∈ Finset.range (b + 1), (1 - ri ^ (b - k)) * rj ^ k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow]; ring
  calc
    lam + ((c - j : ℕ) : ℝ) * alpha + (j : ℝ) * mu -
        (j : ℝ) * mu * ∑ k ∈ Finset.range (b + 1), ri ^ (b - k) * rj ^ k -
        (lam + ((c - j : ℕ) : ℝ) * alpha + (j : ℝ) * mu -
          (j : ℝ) * mu * ∑ k ∈ Finset.range (b + 1), (1 : ℝ) ^ (b - k) * rj ^ k)
      = (j : ℝ) * mu *
          ((∑ k ∈ Finset.range (b + 1), (1 : ℝ) ^ (b - k) * rj ^ k) -
            (∑ k ∈ Finset.range (b + 1), ri ^ (b - k) * rj ^ k)) := by ring
    _ = (j : ℝ) * mu * ∑ k ∈ Finset.range (b + 1), (1 - ri ^ (b - k)) * rj ^ k := by rw [hsum]

/-- When $j < c$, $\mu \ge 0$, $\alpha > 0$, $r_i \in [0, 1]$, and $r_j \in [0, 1)$ is a root of
`setBatchCharPoly c b j lam mu alpha`, `setBatchOffDiagDenom c b lam mu alpha ri rj j > 0`. -/
theorem setBatchOffDiagDenom_pos_of_lt {c b j : ℕ} {lam mu alpha ri rj : ℝ}
    (hj : j < c) (hmu : 0 ≤ mu) (halpha : 0 < alpha)
    (hri0 : 0 ≤ ri) (hri1 : ri ≤ 1) (hrj0 : 0 ≤ rj) (hrj1 : rj < 1)
    (hroot : setBatchCharPoly c b j lam mu alpha rj = 0) :
    0 < setBatchOffDiagDenom c b lam mu alpha ri rj j := by
  have h1 := one_sub_mul_setBatchOffDiagDenom_one c b j lam mu alpha rj
  rw [hroot, zero_add] at h1
  have hpos_rhs : 0 < ((c - j : ℕ) : ℝ) * alpha :=
    mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hj)) halpha
  have h1_pos : 0 < setBatchOffDiagDenom c b lam mu alpha 1 rj j := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - rj) hle]
  have hdiff : 0 ≤ setBatchOffDiagDenom c b lam mu alpha ri rj j -
      setBatchOffDiagDenom c b lam mu alpha 1 rj j := by
    rw [setBatchOffDiagDenom_sub_one]
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg j) hmu) (Finset.sum_nonneg fun k _ ↦ ?_)
    exact mul_nonneg (by linarith [pow_le_one₀ hri0 hri1 (n := b - k)]) (pow_nonneg hrj0 k)
  linarith

/-- When $1 \le j$, $b \ge 1$, $\mu > 0$, $\alpha \ge 0$, $r_i \in [0, 1)$, and $r_j \in [0, 1)$ is
a root of `setBatchCharPoly c b j lam mu alpha`,
`setBatchOffDiagDenom c b lam mu alpha ri rj j > 0`. -/
theorem setBatchOffDiagDenom_pos {c b j : ℕ} {lam mu alpha ri rj : ℝ}
    (hj : 1 ≤ j) (hb : 0 < b) (hmu : 0 < mu) (halpha : 0 ≤ alpha)
    (hri0 : 0 ≤ ri) (hri1 : ri < 1) (hrj0 : 0 ≤ rj) (hrj1 : rj < 1)
    (hroot : setBatchCharPoly c b j lam mu alpha rj = 0) :
    0 < setBatchOffDiagDenom c b lam mu alpha ri rj j := by
  have h1 := one_sub_mul_setBatchOffDiagDenom_one c b j lam mu alpha rj
  rw [hroot, zero_add] at h1
  have hnonneg_rhs : 0 ≤ ((c - j : ℕ) : ℝ) * alpha := mul_nonneg (Nat.cast_nonneg _) halpha
  have h1_nonneg : 0 ≤ setBatchOffDiagDenom c b lam mu alpha 1 rj j := by
    by_contra hlt; push Not at hlt
    linarith [mul_neg_of_pos_of_neg (by linarith : 0 < 1 - rj) hlt]
  have hdiff : 0 < setBatchOffDiagDenom c b lam mu alpha ri rj j -
      setBatchOffDiagDenom c b lam mu alpha 1 rj j := by
    rw [setBatchOffDiagDenom_sub_one, Finset.sum_range_succ']
    refine mul_pos (mul_pos (Nat.cast_pos.mpr (by omega)) hmu) ?_
    have h0 : 0 < (1 - ri ^ (b - 0)) * rj ^ 0 := by
      simp only [Nat.sub_zero, pow_zero, mul_one]
      linarith [pow_lt_one₀ hri0 hri1 (Nat.ne_of_gt hb)]
    have hrest : 0 ≤ ∑ k ∈ Finset.range b, (1 - ri ^ (b - (k + 1))) * rj ^ (k + 1) :=
      Finset.sum_nonneg fun k _ ↦
        mul_nonneg (by linarith [pow_le_one₀ hri0 (le_of_lt hri1) (n := b - (k + 1))])
          (pow_nonneg hrj0 _)
    linarith
  linarith

/-- Necessity of the stability condition $\lambda < c b \mu$ at the boundary index $i = c$:
if $\lambda \ge c b \mu$ (with $c, b \ge 1$ and $\mu > 0$), then Eq. (2) at $i = c$ has no root
in $(0, 1)$. -/
theorem no_root_setBatchCharPoly_Ioo_of_ge_stability {c b : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hmu : 0 < mu) (hunstab : (c : ℝ) * (b : ℝ) * mu ≤ lam)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    setBatchCharPoly c b c lam mu alpha r ≠ 0 := by
  intro hroot
  have hfac := one_sub_mul_setBatchOffDiagDenom_one c b c lam mu alpha r
  rw [hroot, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero] at hfac
  have hden0 : setBatchOffDiagDenom c b lam mu alpha 1 r c = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (by linarith [hr.2])
  have hsum_lt : ∑ k ∈ Finset.range (b + 1), (1 : ℝ) ^ (b - k) * r ^ k < (b : ℝ) + 1 := by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, mul_one, one_pow, one_mul]
    have hlt_tail : ∑ k ∈ Finset.range b, r ^ (k + 1) < (b : ℝ) := by
      have h0_mem : (0 : ℕ) ∈ Finset.range b := Finset.mem_range.mpr hb
      have hlt_each : ∀ k ∈ Finset.range b, r ^ (k + 1) < (1 : ℝ) :=
        fun k _ ↦ pow_lt_one₀ (le_of_lt hr.1) hr.2 (Nat.succ_ne_zero k)
      have hcard : ((Finset.range b).card : ℝ) = (b : ℝ) := by simp
      calc
        ∑ k ∈ Finset.range b, r ^ (k + 1)
          < ∑ _k ∈ Finset.range b, (1 : ℝ) :=
            Finset.sum_lt_sum (fun k hk ↦ le_of_lt (hlt_each k hk))
              ⟨0, h0_mem, hlt_each 0 h0_mem⟩
        _ = (b : ℝ) := by simp
    linarith
  have hcm_pos : 0 < (c : ℝ) * mu := mul_pos (Nat.cast_pos.mpr hc) hmu
  have hden_pos : 0 < setBatchOffDiagDenom c b lam mu alpha 1 r c := by
    unfold setBatchOffDiagDenom
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    have hmul : (c : ℝ) * mu * ∑ k ∈ Finset.range (b + 1), (1 : ℝ) ^ (b - k) * r ^ k <
        (c : ℝ) * mu * ((b : ℝ) + 1) := mul_lt_mul_of_pos_left hsum_lt hcm_pos
    have hrew : (c : ℝ) * mu * ((b : ℝ) + 1) = (c : ℝ) * (b : ℝ) * mu + (c : ℝ) * mu := by ring
    linarith
  linarith

/-- Lemma 1 for $i < c$ (`\label{lem:1}`, line 290; Appendix A.1 `\label{Ad:1}`, lines 1025–1035):
when $i < c$, $\lambda > 0$, $\mu \ge 0$, and $\alpha > 0$, Eq. (2) has a unique root
$r_{i, i} \in (0, 1)$. -/
theorem existsUnique_root_setBatchCharPoly_Ioo_of_lt {c b i : ℕ} {lam mu alpha : ℝ}
    (hi : i < c) (hlam : 0 < lam) (hmu : 0 ≤ mu) (halpha : 0 < alpha) :
    ∃! r : ℝ, r ∈ Set.Ioo 0 1 ∧ setBatchCharPoly c b i lam mu alpha r = 0 := by
  have hcont : ContinuousOn (setBatchCharPoly c b i lam mu alpha) (Set.Icc 0 1) := by
    unfold setBatchCharPoly; fun_prop
  have h0 : 0 < setBatchCharPoly c b i lam mu alpha 0 := by simpa using hlam
  have h1 : setBatchCharPoly c b i lam mu alpha 1 < 0 := by
    rw [setBatchCharPoly_one]
    linarith [mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)) halpha]
  have hmem : (0 : ℝ) ∈ Set.Ioo (setBatchCharPoly c b i lam mu alpha 1)
      (setBatchCharPoly c b i lam mu alpha 0) := ⟨h1, h0⟩
  rcases intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1) hcont hmem with ⟨r, hrIoo, hr0⟩
  refine ⟨r, ⟨hrIoo, hr0⟩, ?_⟩
  rintro y ⟨hyIoo, hy0⟩
  have hsub := setBatchCharPoly_sub_setBatchCharPoly c b i lam mu alpha y r
  rw [hy0, hr0, sub_zero] at hsub
  have hden : 0 < setBatchOffDiagDenom c b lam mu alpha y r i :=
    setBatchOffDiagDenom_pos_of_lt hi hmu halpha (le_of_lt hyIoo.1) (le_of_lt hyIoo.2)
      (le_of_lt hrIoo.1) hrIoo.2 hr0
  nlinarith

/-- Complex-analytic uniqueness in the open unit disk via Rouché's theorem (Appendix A.1, lines
1029–1035): for $0 \le i < c$ with $\lambda > 0$, $\mu \ge 0$, and $\alpha > 0$,
`setBatchCharPolyComplex c b i lam mu alpha` has a unique complex root in `Metric.ball (0 : ℂ) 1`,
and it is real and lies in `(0, 1)`. -/
theorem existsUnique_root_setBatchCharPolyComplex_unitBall {c b i : ℕ} {lam mu alpha : ℝ}
    (hi : i < c) (hlam : 0 < lam) (hmu : 0 ≤ mu) (halpha : 0 < alpha) :
    ∃! z : ℂ, z ∈ ball (0 : ℂ) 1 ∧ setBatchCharPolyComplex c b i lam mu alpha z = 0 := by
  classical
  obtain ⟨r, ⟨hrIoo, hr0⟩, _⟩ :=
    existsUnique_root_setBatchCharPoly_Ioo_of_lt (b := b) hi hlam hmu halpha
  let h : ℂ → ℂ := setBatchCharPolyComplex c b i lam mu alpha
  have hcount : (∑ᶠ z ∈ ball (0 : ℂ) 1, analyticOrderNatAt h z) = 1 :=
    zeroCount_setBatchCharPolyComplex_unitBall_eq_one (b := b) hi (le_of_lt hlam) hmu halpha
  have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hrIoo.1)]
    exact hrIoo.2
  have hr_zero : h (r : ℂ) = 0 := by
    simp only [h, setBatchCharPolyComplex_ofReal, hr0, Complex.ofReal_zero]
  have hord_pos : ∀ z : ℂ, h z = 0 → 1 ≤ analyticOrderNatAt h z := by
    intro z hz0
    have hne_top : analyticOrderAt h z ≠ ⊤ :=
      analyticOrderAt_setBatchCharPolyComplex_ne_top (b := b) (lam := lam) (mu := mu) hi halpha z
    have hne_zero : analyticOrderAt h z ≠ 0 := fun h0 ↦
      ((analyticAt_setBatchCharPolyComplex c b i lam mu alpha z).analyticOrderAt_eq_zero.mp h0) hz0
    have hcast : (analyticOrderNatAt h z : ℕ∞) = analyticOrderAt h z :=
      Nat.cast_analyticOrderNatAt hne_top
    have hnat_ne : analyticOrderNatAt h z ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero] at hcast
      exact hne_zero hcast.symm
    omega
  let f : ℂ → ℕ := fun w ↦ if w ∈ ball (0 : ℂ) 1 then analyticOrderNatAt h w else 0
  have hf_sum : (∑ᶠ w : ℂ, f w) = 1 := by
    have hrew : (∑ᶠ w : ℂ, f w) = ∑ᶠ w ∈ ball (0 : ℂ) 1, analyticOrderNatAt h w := by
      refine finsum_congr fun w ↦ ?_
      by_cases hw : w ∈ ball (0 : ℂ) 1
      · have : Unique (w ∈ ball (0 : ℂ) 1) := ⟨⟨hw⟩, fun _ ↦ rfl⟩
        rw [finsum_unique]
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd hw hnot
      · have : IsEmpty (w ∈ ball (0 : ℂ) 1) := ⟨hw⟩
        rw [finsum_of_isEmpty]
        exact ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hw
    rw [hrew, hcount]
  have hfin : (Function.support f).Finite := by
    by_contra hinf
    have h0 : (∑ᶠ w : ℂ, f w) = 0 := finsum_of_infinite_support hinf
    omega
  refine ⟨(r : ℂ), ⟨hr_ball, hr_zero⟩, ?_⟩
  rintro z ⟨hz_ball, hz0⟩
  by_contra hne
  have h1 : 1 ≤ f z := by
    have hfz : f z = analyticOrderNatAt h z :=
      ite_eq_left_iff.mpr fun hnot ↦ absurd hz_ball hnot
    rw [hfz]
    exact hord_pos z hz0
  have h2 : 1 ≤ f (r : ℂ) := by
    have hfr : f (r : ℂ) = analyticOrderNatAt h (r : ℂ) :=
      ite_eq_left_iff.mpr fun hnot ↦ absurd hr_ball hnot
    rw [hfr]
    exact hord_pos (r : ℂ) hr_zero
  have hz_mem : z ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset, Function.mem_support]; omega
  have hr_mem : (r : ℂ) ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset, Function.mem_support]; omega
  have hsub : ({z, (r : ℂ)} : Finset ℂ) ⊆ hfin.toFinset := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hle : f z + f (r : ℂ) ≤ ∑ᶠ w : ℂ, f w := by
    rw [finsum_eq_sum _ hfin]
    calc
      f z + f (r : ℂ) = ∑ w ∈ ({z, (r : ℂ)} : Finset ℂ), f w := (Finset.sum_pair hne).symm
      _ ≤ ∑ w ∈ hfin.toFinset, f w := Finset.sum_le_sum_of_subset hsub
  omega

/-- Lemma 1 for all $0 \le i \le c$ under the system stability condition $\lambda < c b \mu$
(Section 4.1.1, line 290; Section 4.1, line 160):
Eq. (2) has a unique root $r_{i, i} \in (0, 1)$. -/
theorem existsUnique_root_setBatchCharPoly_Ioo {c b i : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hi : i ≤ c)
    (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b : ℝ) * mu) :
    ∃! r : ℝ, r ∈ Set.Ioo 0 1 ∧ setBatchCharPoly c b i lam mu alpha r = 0 := by
  rcases lt_or_eq_of_le hi with hilt | hic
  · exact existsUnique_root_setBatchCharPoly_Ioo_of_lt hilt hlam (le_of_lt hmu) halpha
  · subst i
    have hcont : ContinuousOn (fun r ↦ setBatchOffDiagDenom c b lam mu alpha 1 r c)
        (Set.Icc 0 1) := by unfold setBatchOffDiagDenom; fun_prop
    have h0 : 0 < setBatchOffDiagDenom c b lam mu alpha 1 0 c := by
      have hfac := one_sub_mul_setBatchOffDiagDenom_one c b c lam mu alpha 0
      rw [setBatchCharPoly_zero, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, sub_zero,
        one_mul] at hfac
      linarith
    have h1 : setBatchOffDiagDenom c b lam mu alpha 1 1 c < 0 := by
      unfold setBatchOffDiagDenom
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, one_pow, mul_one,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have hmul : (c : ℝ) * mu * ((b : ℝ) + 1) = (c : ℝ) * (b : ℝ) * mu + (c : ℝ) * mu := by ring
      linarith
    have hmem : (0 : ℝ) ∈ Set.Ioo (setBatchOffDiagDenom c b lam mu alpha 1 1 c)
        (setBatchOffDiagDenom c b lam mu alpha 1 0 c) := ⟨h1, h0⟩
    rcases intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1) hcont hmem with ⟨r, hrIoo, hrDen⟩
    dsimp only at hrDen
    have hr0 : setBatchCharPoly c b c lam mu alpha r = 0 := by
      have hfac := one_sub_mul_setBatchOffDiagDenom_one c b c lam mu alpha r
      rw [hrDen, mul_zero, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero] at hfac
      exact hfac.symm
    refine ⟨r, ⟨hrIoo, hr0⟩, ?_⟩
    rintro y ⟨hyIoo, hy0⟩
    have hsub := setBatchCharPoly_sub_setBatchCharPoly c b c lam mu alpha y r
    rw [hy0, hr0, sub_zero] at hsub
    have hden : 0 < setBatchOffDiagDenom c b lam mu alpha y r c :=
      setBatchOffDiagDenom_pos hc hb hmu (le_of_lt halpha) (le_of_lt hyIoo.1) hyIoo.2
        (le_of_lt hrIoo.1) hrIoo.2 hr0
    nlinarith

/-- The unique root $r_{i, i} \in (0, 1)$ of `setBatchCharPoly c b i lam mu alpha` when it exists,
and $0$ otherwise (Section 4.1.1, Lemma 1, line 290). -/
noncomputable def setBatchDiagRoot (c b i : ℕ) (lam mu alpha : ℝ) : ℝ := by
  classical
  exact if h : ∃ r : ℝ, r ∈ Set.Ioo 0 1 ∧ setBatchCharPoly c b i lam mu alpha r = 0
    then Classical.choose h else 0

theorem setBatchDiagRoot_def (c b i : ℕ) (lam mu alpha : ℝ) :
    setBatchDiagRoot c b i lam mu alpha =
      by
        classical
        exact if h : ∃ r : ℝ, r ∈ Set.Ioo 0 1 ∧ setBatchCharPoly c b i lam mu alpha r = 0
          then Classical.choose h else 0 := by rfl

private lemma setBatchDiagRoot_spec_of_exists {c b i : ℕ} {lam mu alpha : ℝ}
    (h : ∃ r : ℝ, r ∈ Set.Ioo 0 1 ∧ setBatchCharPoly c b i lam mu alpha r = 0) :
    setBatchDiagRoot c b i lam mu alpha ∈ Set.Ioo 0 1 ∧
      setBatchCharPoly c b i lam mu alpha (setBatchDiagRoot c b i lam mu alpha) = 0 := by
  unfold setBatchDiagRoot
  classical
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

/-- Under the standing hypotheses, `setBatchDiagRoot c b i lam mu alpha ∈ Set.Ioo 0 1`. -/
theorem setBatchDiagRoot_mem_Ioo {c b i : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hi : i ≤ c)
    (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b : ℝ) * mu) :
    setBatchDiagRoot c b i lam mu alpha ∈ Set.Ioo 0 1 := by
  obtain ⟨r, hr, _⟩ := existsUnique_root_setBatchCharPoly_Ioo hc hb hi hlam hmu halpha hstab
  exact (setBatchDiagRoot_spec_of_exists ⟨r, hr⟩).1

/-- Under the standing hypotheses, `0 < setBatchDiagRoot c b i lam mu alpha`. -/
theorem setBatchDiagRoot_pos {c b i : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hi : i ≤ c)
    (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b : ℝ) * mu) :
    0 < setBatchDiagRoot c b i lam mu alpha :=
  (setBatchDiagRoot_mem_Ioo hc hb hi hlam hmu halpha hstab).1

/-- Under the standing hypotheses, `setBatchDiagRoot c b i lam mu alpha < 1`. -/
theorem setBatchDiagRoot_lt_one {c b i : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hi : i ≤ c)
    (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b : ℝ) * mu) :
    setBatchDiagRoot c b i lam mu alpha < 1 :=
  (setBatchDiagRoot_mem_Ioo hc hb hi hlam hmu halpha hstab).2

/-- Under the standing hypotheses, `setBatchDiagRoot c b i lam mu alpha` is a root of
`setBatchCharPoly c b i lam mu alpha`. -/
@[simp, grind =]
theorem setBatchCharPoly_setBatchDiagRoot {c b i : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hi : i ≤ c)
    (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b : ℝ) * mu) :
    setBatchCharPoly c b i lam mu alpha (setBatchDiagRoot c b i lam mu alpha) = 0 := by
  obtain ⟨r, hr, _⟩ := existsUnique_root_setBatchCharPoly_Ioo hc hb hi hlam hmu halpha hstab
  exact (setBatchDiagRoot_spec_of_exists ⟨r, hr⟩).2

/-- Any root $r \in (0, 1)$ of `setBatchCharPoly c b i lam mu alpha` coincides with
`setBatchDiagRoot c b i lam mu alpha`. -/
theorem eq_setBatchDiagRoot_of_mem_Ioo {c b i : ℕ} {lam mu alpha r : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hi : i ≤ c)
    (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b : ℝ) * mu)
    (hrIoo : r ∈ Set.Ioo 0 1) (hr0 : setBatchCharPoly c b i lam mu alpha r = 0) :
    r = setBatchDiagRoot c b i lam mu alpha := by
  obtain ⟨r₀, hr₀, huniq⟩ :=
    existsUnique_root_setBatchCharPoly_Ioo hc hb hi hlam hmu halpha hstab
  exact (huniq r ⟨hrIoo, hr0⟩).trans (huniq _ (setBatchDiagRoot_spec_of_exists ⟨r₀, hr₀⟩)).symm

/-! ### 3. Fixed-Point Iteration and Monotone Convergence (Lemma 2) -/

/-- The recursive fixed-point sequence $x_0 = 0$, $x_{n+1} = p + q x_n^{b+1}$
(Section 4.1.1, Eq. (4), line 301). -/
noncomputable def setBatchDiagSeq (c b i : ℕ) (lam mu alpha : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
      setBatchFixedPointP c i lam mu alpha +
        setBatchFixedPointQ c i lam mu alpha * (setBatchDiagSeq c b i lam mu alpha n) ^ (b + 1)

@[simp, grind =]
theorem setBatchDiagSeq_zero (c b i : ℕ) (lam mu alpha : ℝ) :
    setBatchDiagSeq c b i lam mu alpha 0 = 0 := by rfl

@[simp, grind =]
theorem setBatchDiagSeq_succ (c b i : ℕ) (lam mu alpha : ℝ) (n : ℕ) :
    setBatchDiagSeq c b i lam mu alpha (n + 1) =
      setBatchFixedPointP c i lam mu alpha +
        setBatchFixedPointQ c i lam mu alpha *
          (setBatchDiagSeq c b i lam mu alpha n) ^ (b + 1) := by rfl

private lemma setBatchFixedPointP_nonneg {c i : ℕ} {lam mu alpha : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) :
    0 ≤ setBatchFixedPointP c i lam mu alpha := by
  unfold setBatchFixedPointP
  exact div_nonneg hlam (by
    linarith [mul_nonneg (Nat.cast_nonneg i) hmu, mul_nonneg (Nat.cast_nonneg (c - i)) halpha])

private lemma setBatchFixedPointP_pos {c i : ℕ} {lam mu alpha : ℝ}
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) :
    0 < setBatchFixedPointP c i lam mu alpha := by
  unfold setBatchFixedPointP
  exact div_pos hlam (by
    linarith [mul_nonneg (Nat.cast_nonneg i) hmu, mul_nonneg (Nat.cast_nonneg (c - i)) halpha])

private lemma setBatchFixedPointQ_nonneg {c i : ℕ} {lam mu alpha : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) :
    0 ≤ setBatchFixedPointQ c i lam mu alpha := by
  unfold setBatchFixedPointQ
  have h1 : 0 ≤ (i : ℝ) * mu := mul_nonneg (Nat.cast_nonneg i) hmu
  exact div_nonneg h1 (by linarith [mul_nonneg (Nat.cast_nonneg (c - i)) halpha])

private lemma setBatchFixedPointQ_pos {c i : ℕ} {lam mu alpha : ℝ}
    (hi : 1 ≤ i) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 ≤ alpha) :
    0 < setBatchFixedPointQ c i lam mu alpha := by
  unfold setBatchFixedPointQ
  have h1 : 0 < (i : ℝ) * mu :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))) hmu
  exact div_pos h1 (by linarith [mul_nonneg (Nat.cast_nonneg (c - i)) halpha])

/-- Every term of `setBatchDiagSeq` is nonnegative. -/
theorem setBatchDiagSeq_nonneg {c b i : ℕ} {lam mu alpha : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) (n : ℕ) :
    0 ≤ setBatchDiagSeq c b i lam mu alpha n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [setBatchDiagSeq_succ]
    exact add_nonneg (setBatchFixedPointP_nonneg hlam hmu halpha)
      (mul_nonneg (setBatchFixedPointQ_nonneg hlam hmu halpha) (pow_nonneg ih (b + 1)))

/-- The recursive fixed-point sequence `setBatchDiagSeq` is monotonically nondecreasing
(Section 4.1.1, Lemma 2, line 303; Appendix A.2 `\label{Ad:2}`). -/
theorem setBatchDiagSeq_mono {c b i : ℕ} {lam mu alpha : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (halpha : 0 ≤ alpha) :
    Monotone (setBatchDiagSeq c b i lam mu alpha) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => rw [setBatchDiagSeq_zero]; exact setBatchDiagSeq_nonneg hlam hmu halpha 1
  | succ n ih =>
    rw [setBatchDiagSeq_succ, setBatchDiagSeq_succ]
    have hq := setBatchFixedPointQ_nonneg (c := c) (i := i) hlam hmu halpha
    have hpow := pow_le_pow_left₀ (setBatchDiagSeq_nonneg hlam hmu halpha n) ih (b + 1)
    linarith [mul_le_mul_of_nonneg_left hpow hq]

/-- For active server states $1 \le i$, `setBatchDiagSeq` is strictly increasing
(Appendix A.2, lines 1039–1051). -/
theorem setBatchDiagSeq_strictMono {c b i : ℕ} {lam mu alpha : ℝ}
    (hi : 1 ≤ i) (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 ≤ alpha) :
    StrictMono (setBatchDiagSeq c b i lam mu alpha) := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero =>
    rw [setBatchDiagSeq_zero, setBatchDiagSeq_succ, setBatchDiagSeq_zero,
      zero_pow (by omega : b + 1 ≠ 0), mul_zero, add_zero]
    exact setBatchFixedPointP_pos hlam (le_of_lt hmu) halpha
  | succ n ih =>
    rw [setBatchDiagSeq_succ, setBatchDiagSeq_succ]
    have hq : 0 < setBatchFixedPointQ c i lam mu alpha :=
      setBatchFixedPointQ_pos hi hlam hmu halpha
    have hpow :
        (setBatchDiagSeq c b i lam mu alpha n) ^ (b + 1) <
          (setBatchDiagSeq c b i lam mu alpha (n + 1)) ^ (b + 1) :=
      pow_lt_pow_left₀ ih
        (setBatchDiagSeq_nonneg (le_of_lt hlam) (le_of_lt hmu) halpha n) (by omega)
    linarith [mul_lt_mul_of_pos_left hpow hq]

/-- Every iterate $x_n$ is bounded above by `setBatchDiagRoot`. -/
theorem setBatchDiagSeq_le_root {c b i : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hi : i ≤ c)
    (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b : ℝ) * mu) (n : ℕ) :
    setBatchDiagSeq c b i lam mu alpha n ≤ setBatchDiagRoot c b i lam mu alpha := by
  induction n with
  | zero =>
    rw [setBatchDiagSeq_zero]
    exact le_of_lt (setBatchDiagRoot_pos hc hb hi hlam hmu halpha hstab)
  | succ n ih =>
    have hden : 0 < lam + (i : ℝ) * mu + ((c - i : ℕ) : ℝ) * alpha := by
      linarith [mul_nonneg (Nat.cast_nonneg i) (le_of_lt hmu),
        mul_nonneg (Nat.cast_nonneg (c - i)) (le_of_lt halpha)]
    have hfp := (setBatchCharPoly_eq_zero_iff_fixedPoint hden).mp
      (setBatchCharPoly_setBatchDiagRoot hc hb hi hlam hmu halpha hstab)
    rw [setBatchDiagSeq_succ, hfp]
    have hq := setBatchFixedPointQ_nonneg (c := c) (i := i)
      (le_of_lt hlam) (le_of_lt hmu) (le_of_lt halpha)
    have hpow := pow_le_pow_left₀
      (setBatchDiagSeq_nonneg (le_of_lt hlam) (le_of_lt hmu) (le_of_lt halpha) n) ih (b + 1)
    linarith [mul_le_mul_of_nonneg_left hpow hq]

/-- For $1 \le i \le c$, every iterate $x_n$ is strictly below `setBatchDiagRoot`. -/
theorem setBatchDiagSeq_lt_root {c b i : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hi1 : 1 ≤ i) (hi : i ≤ c)
    (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b : ℝ) * mu) (n : ℕ) :
    setBatchDiagSeq c b i lam mu alpha n < setBatchDiagRoot c b i lam mu alpha :=
  lt_of_lt_of_le
    (setBatchDiagSeq_strictMono hi1 hlam hmu (le_of_lt halpha) (Nat.lt_succ_self n))
    (setBatchDiagSeq_le_root hc hb hi hlam hmu halpha hstab (n + 1))

/-- Every iterate $x_n$ is strictly bounded above by $1$
(Section 4.1.1, Lemma 2, line 304; Appendix A.2 `\label{Ad:2}`). -/
theorem setBatchDiagSeq_lt_one {c b i : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hi : i ≤ c)
    (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b : ℝ) * mu) (n : ℕ) :
    setBatchDiagSeq c b i lam mu alpha n < 1 :=
  lt_of_le_of_lt
    (setBatchDiagSeq_le_root hc hb hi hlam hmu halpha hstab n)
    (setBatchDiagRoot_lt_one hc hb hi hlam hmu halpha hstab)

/-- Lemma 2 (`\label{lem:2}`, line 304): the fixed-point iteration $x_n$ converges to the unique
root $r_{i, i} = \mathrm{setBatchDiagRoot}(c, b, i, \lambda, \mu, \alpha) \in (0, 1)$. -/
theorem tendsto_setBatchDiagSeq {c b i : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hi : i ≤ c)
    (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b : ℝ) * mu) :
    Filter.Tendsto (setBatchDiagSeq c b i lam mu alpha) Filter.atTop
      (nhds (setBatchDiagRoot c b i lam mu alpha)) := by
  let x := setBatchDiagSeq c b i lam mu alpha
  let r := setBatchDiagRoot c b i lam mu alpha
  have hmono : Monotone x :=
    setBatchDiagSeq_mono (le_of_lt hlam) (le_of_lt hmu) (le_of_lt halpha)
  have hbdd : BddAbove (Set.range x) :=
    ⟨r, by rintro _ ⟨n, rfl⟩; exact setBatchDiagSeq_le_root hc hb hi hlam hmu halpha hstab n⟩
  have htend : Filter.Tendsto x Filter.atTop (nhds (⨆ n, x n)) :=
    tendsto_atTop_ciSup hmono hbdd
  let L := ⨆ n, x n
  have hL_le : L ≤ r := ciSup_le (setBatchDiagSeq_le_root hc hb hi hlam hmu halpha hstab)
  have hx1_pos : 0 < x 1 := by
    change 0 < setBatchDiagSeq c b i lam mu alpha 1
    rw [setBatchDiagSeq_succ, setBatchDiagSeq_zero, zero_pow (by omega : b + 1 ≠ 0),
      mul_zero, add_zero]
    exact setBatchFixedPointP_pos hlam (le_of_lt hmu) (le_of_lt halpha)
  have hL_pos : 0 < L := lt_of_lt_of_le hx1_pos (le_ciSup hbdd 1)
  have hL_lt_one : L < 1 :=
    lt_of_le_of_lt hL_le (setBatchDiagRoot_lt_one hc hb hi hlam hmu halpha hstab)
  have htend_succ : Filter.Tendsto (fun n ↦ x (n + 1)) Filter.atTop (nhds L) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr htend
  have hcont : Continuous fun t : ℝ ↦
      setBatchFixedPointP c i lam mu alpha +
        setBatchFixedPointQ c i lam mu alpha * t ^ (b + 1) := by fun_prop
  have htend_rhs := (hcont.tendsto L).comp htend
  have hfp := tendsto_nhds_unique htend_succ htend_rhs
  have hden : 0 < lam + (i : ℝ) * mu + ((c - i : ℕ) : ℝ) * alpha := by
    linarith [mul_nonneg (Nat.cast_nonneg i) (le_of_lt hmu),
      mul_nonneg (Nat.cast_nonneg (c - i)) (le_of_lt halpha)]
  have hchar := (setBatchCharPoly_eq_zero_iff_fixedPoint hden).mpr hfp
  have hL_eq : L = r :=
    eq_setBatchDiagRoot_of_mem_Ioo hc hb hi hlam hmu halpha hstab ⟨hL_pos, hL_lt_one⟩ hchar
  simpa [L, r, hL_eq] using htend

/-- Combined statement of Lemma 2 (`\label{lem:2}`, Section 4.1.1, lines 303–305):
`setBatchDiagSeq` is monotonically nondecreasing, bounded above by `1`, and converges to
`setBatchDiagRoot`. -/
theorem lemma2_setBatchDiagSeq {c b i : ℕ} {lam mu alpha : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hi : i ≤ c)
    (hlam : 0 < lam) (hmu : 0 < mu) (halpha : 0 < alpha)
    (hstab : lam < (c : ℝ) * (b : ℝ) * mu) :
    Monotone (setBatchDiagSeq c b i lam mu alpha) ∧
      (∀ n : ℕ, setBatchDiagSeq c b i lam mu alpha n < 1) ∧
      Filter.Tendsto (setBatchDiagSeq c b i lam mu alpha) Filter.atTop
        (nhds (setBatchDiagRoot c b i lam mu alpha)) :=
  ⟨setBatchDiagSeq_mono (le_of_lt hlam) (le_of_lt hmu) (le_of_lt halpha),
    setBatchDiagSeq_lt_one hc hb hi hlam hmu halpha hstab,
    tendsto_setBatchDiagSeq hc hb hi hlam hmu halpha hstab⟩

end Papers.arxiv_2610_04881
