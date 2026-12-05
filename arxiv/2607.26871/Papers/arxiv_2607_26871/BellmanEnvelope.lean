module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjiang Wu, Lihua Feng, "Rigidity and
   stability for biased cross-intersecting families", arXiv:2607.26871,
   https://arxiv.org/abs/2607.26871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26871.Defs

/-!
# Piecewise Involutive Bellman Upper Envelope and Characteristic Roots

Formalization of the rational log-odds comparison envelope $h_K$, the characteristic roots
$0 < a \le b \le 1 / 2$ of $t h_K(t) = d_1$, and the piecewise decreasing involutive envelope
$\phi(t) = \min\{h_K(t), d_1 / t\}$ from `arXiv:2607.26871` (`arXiv:2607.26871v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_26871.bellmanUpper_strictAntiOn`,
  `Papers.arxiv_2607_26871.bellmanUpper_involutive`: strict antitonicity on $[0, \infty)$
  and involution identity $h_K(h_K(t)) = t$ on $[0, 1]$.
- `Papers.arxiv_2607_26871.bellmanRootA`, `Papers.arxiv_2607_26871.bellmanRootB`:
  characteristic roots $0 < a \le b \le 1 / 2$ of $t h_K(t) = d_1$, together with Vieta
  relations, strict upper bounds $a < 1 / 2$ and $a + b < 1$, and boundary sign inequality
  $2 b (a + b) - 1 < 0$.
- `Papers.arxiv_2607_26871.bellmanPhi`, `Papers.arxiv_2607_26871.bellmanPhi_antitoneOn`,
  `Papers.arxiv_2607_26871.bellmanPhi_involutive`: piecewise decreasing involutive envelope
  $\phi(t) = \min\{h_K(t), d_1 / t\}$ for $t > 0$ with $\phi(0) = 1$.

## Source correspondence

- `Rigidity_and_stability.tex` (`arXiv:2607.26871v1`):
  - Section 2.3,  (lines 1095–1340).
  - Section 2.5 closed-range boundary sign inequality ,
     (lines 2541–2723).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_26871

/-! ### Rational log-odds comparison envelope properties -/

private lemma bellmanUpper_denom_pos {K t : ℝ} (hK : 1 < K) (ht : 0 ≤ t) :
    0 < 1 + (K - 1) * t := by
  nlinarith

/-- Positivity of $h_K(t)$ on $[0, 1)$ for $K > 1$. -/
theorem bellmanUpper_pos {K t : ℝ} (hK : 1 < K) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 < bellmanUpper K t := by
  rw [bellmanUpper_def]; exact div_pos (by linarith) (bellmanUpper_denom_pos hK ht0)

/-- Nonnegativity of $h_K(t)$ on $[0, 1]$ for $K > 1$. -/
theorem bellmanUpper_nonneg {K t : ℝ} (hK : 1 < K) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ bellmanUpper K t := by
  rw [bellmanUpper_def]; exact div_nonneg (by linarith [ht.2]) (bellmanUpper_denom_pos hK ht.1).le

/-- Upper bound $h_K(t) \le 1$ on $[0, 1]$ for $K > 1$. -/
theorem bellmanUpper_le_one {K t : ℝ} (hK : 1 < K) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    bellmanUpper K t ≤ 1 := by
  rw [bellmanUpper_def, div_le_one (bellmanUpper_denom_pos hK ht.1)]; nlinarith [ht.1]

/-- Range invariance $h_K([0, 1]) \subseteq [0, 1]$ for $K > 1$. -/
theorem bellmanUpper_mem_Icc {K t : ℝ} (hK : 1 < K) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    bellmanUpper K t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨bellmanUpper_nonneg hK ht, bellmanUpper_le_one hK ht⟩

/-- Strict antitonicity of $h_K$ on $[0, \infty)$ for $K > 1$. -/
theorem bellmanUpper_strictAntiOn {K : ℝ} (hK : 1 < K) :
    StrictAntiOn (bellmanUpper K) (Set.Ici (0 : ℝ)) := by
  intro s hs t ht hst
  have hds : 0 < 1 + (K - 1) * s := bellmanUpper_denom_pos hK hs
  have hdt : 0 < 1 + (K - 1) * t := bellmanUpper_denom_pos hK ht
  have hsub : bellmanUpper K s - bellmanUpper K t =
      K * (t - s) / ((1 + (K - 1) * s) * (1 + (K - 1) * t)) := by
    rw [bellmanUpper_def, bellmanUpper_def, div_sub_div _ _ hds.ne' hdt.ne']; congr 1; ring
  have hpos : 0 < bellmanUpper K s - bellmanUpper K t := by
    rw [hsub]; exact div_pos (by nlinarith) (mul_pos hds hdt)
  linarith

/-- Antitonicity of $h_K$ on $[0, 1]$ for $K > 1$. -/
theorem bellmanUpper_antitoneOn {K : ℝ} (hK : 1 < K) :
    AntitoneOn (bellmanUpper K) (Set.Icc (0 : ℝ) 1) :=
  ((bellmanUpper_strictAntiOn hK).mono fun _ ht ↦ And.left ht).antitoneOn

/-- Involutive identity $h_K(h_K(t)) = t$ for $t \in [0, 1]$ and $K > 1$. -/
theorem bellmanUpper_involutive {K t : ℝ} (hK : 1 < K) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    bellmanUpper K (bellmanUpper K t) = t := by
  have hd1 : 1 + (K - 1) * t ≠ 0 := (bellmanUpper_denom_pos hK ht.1).ne'
  have hnum : 1 - bellmanUpper K t = K * t / (1 + (K - 1) * t) := by
    rw [bellmanUpper_def, one_sub_div hd1]; congr 1; ring
  have hden : 1 + (K - 1) * bellmanUpper K t = K / (1 + (K - 1) * t) := by
    rw [bellmanUpper_def, eq_div_iff hd1, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hd1]; ring
  rw [bellmanUpper_def, hnum, hden, div_div_div_cancel_right₀ hd1,
    mul_div_cancel_left₀ t (by linarith)]

/-! ### Characteristic roots $a \le b$ and parameter bounds -/

/-- Smaller root $a$ of $t h_K(t) = d_1$, i.e., of $t^2 - (1 - (K - 1) d_1) t + d_1 = 0$. -/
def bellmanRootA (K d₁ : ℝ) : ℝ :=
  (1 - (K - 1) * d₁ - Real.sqrt ((1 - (K - 1) * d₁) ^ 2 - 4 * d₁)) / 2

/-- Unfolded definition of `bellmanRootA`. -/
theorem bellmanRootA_def (K d₁ : ℝ) :
    bellmanRootA K d₁ =
      (1 - (K - 1) * d₁ - Real.sqrt ((1 - (K - 1) * d₁) ^ 2 - 4 * d₁)) / 2 := by rfl

/-- Larger root $b$ of $t h_K(t) = d_1$, i.e., of $t^2 - (1 - (K - 1) d_1) t + d_1 = 0$. -/
def bellmanRootB (K d₁ : ℝ) : ℝ :=
  (1 - (K - 1) * d₁ + Real.sqrt ((1 - (K - 1) * d₁) ^ 2 - 4 * d₁)) / 2

/-- Unfolded definition of `bellmanRootB`. -/
theorem bellmanRootB_def (K d₁ : ℝ) :
    bellmanRootB K d₁ =
      (1 - (K - 1) * d₁ + Real.sqrt ((1 - (K - 1) * d₁) ^ 2 - 4 * d₁)) / 2 := by rfl

/-- Positivity of $d_1$ under the lower range bound $\frac{1}{2(K+1)} \le d_1$ for $K > 1$. -/
theorem bellmanParam_pos {K d₁ : ℝ} (hK : 1 < K) (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) :
    0 < d₁ :=
  lt_of_lt_of_le (by positivity) hd_lo

private lemma one_lt_sqrt_of_one_lt {K : ℝ} (hK : 1 < K) : 1 < Real.sqrt K := by
  have hsK : Real.sqrt K ^ 2 = K := Real.sq_sqrt (by linarith)
  have h0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  nlinarith

/-- Strict upper bound $d_1 < 1 / 4$ when $d_1 \le \frac{1}{(1 + \sqrt{K})^2}$ and $K > 1$. -/
theorem bellmanParam_lt_quarter {K d₁ : ℝ} (hK : 1 < K)
    (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2) :
    d₁ < 1 / 4 := by
  have hr : 1 < Real.sqrt K := one_lt_sqrt_of_one_lt hK
  have hden : (4 : ℝ) < (1 + Real.sqrt K) ^ 2 := by nlinarith
  exact lt_of_le_of_lt hd_hi (one_div_lt_one_div_of_lt (by norm_num) hden)

private lemma one_add_sqrt_mul_sqrt_le_one {K d₁ : ℝ} (hK : 1 < K) (hd0 : 0 ≤ d₁)
    (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2) :
    (1 + Real.sqrt K) * Real.sqrt d₁ ≤ 1 := by
  have hr : 1 < Real.sqrt K := one_lt_sqrt_of_one_lt hK
  have hp : 0 < (1 + Real.sqrt K) ^ 2 := by positivity
  have hmul : d₁ * (1 + Real.sqrt K) ^ 2 ≤ 1 := (le_div_iff₀ hp).mp hd_hi
  have hsd : Real.sqrt d₁ ^ 2 = d₁ := Real.sq_sqrt hd0
  have hsq : ((1 + Real.sqrt K) * Real.sqrt d₁) ^ 2 ≤ 1 := by
    calc ((1 + Real.sqrt K) * Real.sqrt d₁) ^ 2
        = Real.sqrt d₁ ^ 2 * (1 + Real.sqrt K) ^ 2 := by ring
      _ = d₁ * (1 + Real.sqrt K) ^ 2 := by rw [hsd]
      _ ≤ 1 := hmul
  have hnn : 0 ≤ (1 + Real.sqrt K) * Real.sqrt d₁ := by positivity
  nlinarith

private lemma one_sub_two_sqrt_sub_nonneg {K d₁ : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2) :
    0 ≤ 1 - 2 * Real.sqrt d₁ - (K - 1) * d₁ := by
  have hd_pos : 0 < d₁ := bellmanParam_pos hK hd_lo
  have hr : 1 < Real.sqrt K := one_lt_sqrt_of_one_lt hK
  set rk := Real.sqrt K
  set rd := Real.sqrt d₁
  have hsK : rk ^ 2 = K := Real.sq_sqrt (by linarith)
  have hsd : rd ^ 2 = d₁ := Real.sq_sqrt hd_pos.le
  have hrd0 : 0 ≤ rd := Real.sqrt_nonneg d₁
  have hub : (1 + rk) * rd ≤ 1 := one_add_sqrt_mul_sqrt_le_one hK hd_pos.le hd_hi
  have hfac : 1 - 2 * rd - (K - 1) * d₁ = (1 - (1 + rk) * rd) * (1 + (rk - 1) * rd) := by
    rw [← hsK, ← hsd]; ring
  rw [hfac]
  exact mul_nonneg (by linarith) (by nlinarith)

/-- Nonnegativity of the quadratic discriminant $(1 - (K - 1) d_1)^2 - 4 d_1$. -/
theorem bellmanDiscr_nonneg {K d₁ : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2) :
    0 ≤ (1 - (K - 1) * d₁) ^ 2 - 4 * d₁ := by
  have hd_pos : 0 < d₁ := bellmanParam_pos hK hd_lo
  set rd := Real.sqrt d₁
  have hsd : rd ^ 2 = d₁ := Real.sq_sqrt hd_pos.le
  have hrd0 : 0 ≤ rd := Real.sqrt_nonneg d₁
  have hf1 : 0 ≤ 1 - 2 * rd - (K - 1) * d₁ := one_sub_two_sqrt_sub_nonneg hK hd_lo hd_hi
  have hf2 : 0 ≤ 1 + 2 * rd - (K - 1) * d₁ := by linarith
  have hdisc : (1 - (K - 1) * d₁) ^ 2 - 4 * d₁ =
      (1 - 2 * rd - (K - 1) * d₁) * (1 + 2 * rd - (K - 1) * d₁) := by
    rw [← hsd]; ring
  rw [hdisc]
  exact mul_nonneg hf1 hf2

/-- Vieta sum relation $a + b = 1 - (K - 1) d_1$. -/
theorem bellmanRootA_add_bellmanRootB (K d₁ : ℝ) :
    bellmanRootA K d₁ + bellmanRootB K d₁ = 1 - (K - 1) * d₁ := by
  rw [bellmanRootA_def, bellmanRootB_def]; ring

/-- Vieta product relation $a b = d_1$ across the admissible range of $d_1$. -/
theorem bellmanRootA_mul_bellmanRootB {K d₁ : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2) :
    bellmanRootA K d₁ * bellmanRootB K d₁ = d₁ := by
  have hΔ : 0 ≤ (1 - (K - 1) * d₁) ^ 2 - 4 * d₁ := bellmanDiscr_nonneg hK hd_lo hd_hi
  rw [bellmanRootA_def, bellmanRootB_def]
  have hsq : Real.sqrt ((1 - (K - 1) * d₁) ^ 2 - 4 * d₁) ^ 2 =
      (1 - (K - 1) * d₁) ^ 2 - 4 * d₁ := Real.sq_sqrt hΔ
  nlinarith

/-- Ordering $a \le b$ between the characteristic roots. -/
theorem bellmanRootA_le_bellmanRootB (K d₁ : ℝ) :
    bellmanRootA K d₁ ≤ bellmanRootB K d₁ := by
  rw [bellmanRootA_def, bellmanRootB_def]
  linarith [Real.sqrt_nonneg ((1 - (K - 1) * d₁) ^ 2 - 4 * d₁)]

/-- Positivity $0 < a$ of the smaller root across the admissible range of $d_1$. -/
theorem bellmanRootA_pos {K d₁ : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2) :
    0 < bellmanRootA K d₁ := by
  have hd_pos : 0 < d₁ := bellmanParam_pos hK hd_lo
  have hsd_pos : 0 < Real.sqrt d₁ := Real.sqrt_pos.mpr hd_pos
  have hf1 : 0 ≤ 1 - 2 * Real.sqrt d₁ - (K - 1) * d₁ :=
    one_sub_two_sqrt_sub_nonneg hK hd_lo hd_hi
  have hsum_pos : 0 < bellmanRootA K d₁ + bellmanRootB K d₁ := by
    rw [bellmanRootA_add_bellmanRootB]; linarith
  have hprod : bellmanRootA K d₁ * bellmanRootB K d₁ = d₁ :=
    bellmanRootA_mul_bellmanRootB hK hd_lo hd_hi
  by_contra ha
  push Not at ha
  have hb_pos : 0 < bellmanRootB K d₁ := by linarith
  nlinarith

/-- Positivity $0 < b$ of the larger root across the admissible range of $d_1$. -/
theorem bellmanRootB_pos {K d₁ : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2) :
    0 < bellmanRootB K d₁ :=
  lt_of_lt_of_le (bellmanRootA_pos hK hd_lo hd_hi) (bellmanRootA_le_bellmanRootB K d₁)

/-- Strict upper bound $a < 1 / 2$ on the smaller root across the closed range of $d_1$. -/
theorem bellmanRootA_lt_half {K d₁ : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2) :
    bellmanRootA K d₁ < 1 / 2 := by
  have ha_pos : 0 < bellmanRootA K d₁ := bellmanRootA_pos hK hd_lo hd_hi
  have hle : bellmanRootA K d₁ ≤ bellmanRootB K d₁ := bellmanRootA_le_bellmanRootB K d₁
  have hprod : bellmanRootA K d₁ * bellmanRootB K d₁ = d₁ :=
    bellmanRootA_mul_bellmanRootB hK hd_lo hd_hi
  have hd_lt : d₁ < 1 / 4 := bellmanParam_lt_quarter hK hd_hi
  nlinarith

/-- Upper bound $b \le 1 / 2$ on the larger root across the closed range of $d_1$. -/
theorem bellmanRootB_le_half {K d₁ : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2) :
    bellmanRootB K d₁ ≤ 1 / 2 := by
  have ha_lt : bellmanRootA K d₁ < 1 / 2 := bellmanRootA_lt_half hK hd_lo hd_hi
  have hsum := bellmanRootA_add_bellmanRootB K d₁
  have hprod := bellmanRootA_mul_bellmanRootB hK hd_lo hd_hi
  have hlo : 1 ≤ 2 * (K + 1) * d₁ := (div_le_iff₀' (by linarith)).mp hd_lo
  have hfac : (1 / 2 - bellmanRootA K d₁) * (1 / 2 - bellmanRootB K d₁) =
      (2 * (K + 1) * d₁ - 1) / 4 := by linear_combination -hsum / 2 + hprod
  nlinarith

/-- Strict upper bound $b < 1 / 2$ when the lower range inequality is strict. -/
theorem bellmanRootB_lt_half_of_lt {K d₁ : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) < d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2) :
    bellmanRootB K d₁ < 1 / 2 := by
  have ha_lt : bellmanRootA K d₁ < 1 / 2 := bellmanRootA_lt_half hK hd_lo.le hd_hi
  have hsum := bellmanRootA_add_bellmanRootB K d₁
  have hprod := bellmanRootA_mul_bellmanRootB hK hd_lo.le hd_hi
  have hlo : 1 < 2 * (K + 1) * d₁ := (div_lt_iff₀' (by linarith)).mp hd_lo
  have hfac : (1 / 2 - bellmanRootA K d₁) * (1 / 2 - bellmanRootB K d₁) =
      (2 * (K + 1) * d₁ - 1) / 4 := by linear_combination -hsum / 2 + hprod
  nlinarith

/-- Strict sum bound $a + b < 1$ across the closed range of $d_1$. -/
theorem bellmanRootA_add_bellmanRootB_lt_one {K d₁ : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2) :
    bellmanRootA K d₁ + bellmanRootB K d₁ < 1 := by
  linarith [bellmanRootA_lt_half hK hd_lo hd_hi, bellmanRootB_le_half hK hd_lo hd_hi]

/-- Strict boundary sign inequality $2 b (a + b) - 1 < 0$ across the closed range of $d_1$. -/
theorem bellmanRoot_boundary_sign {K d₁ : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2) :
    2 * bellmanRootB K d₁ * (bellmanRootA K d₁ + bellmanRootB K d₁) - 1 < 0 := by
  have hb_pos : 0 < bellmanRootB K d₁ := bellmanRootB_pos hK hd_lo hd_hi
  have hb_le : bellmanRootB K d₁ ≤ 1 / 2 := bellmanRootB_le_half hK hd_lo hd_hi
  have hsum_lt : bellmanRootA K d₁ + bellmanRootB K d₁ < 1 :=
    bellmanRootA_add_bellmanRootB_lt_one hK hd_lo hd_hi
  nlinarith

/-- Factored form of $d_1 - t h_K(t)$ in terms of the characteristic roots $a, b$. -/
theorem d1_sub_mul_bellmanUpper {K d₁ t : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2) (ht : 0 ≤ t) :
    d₁ - t * bellmanUpper K t =
      (t - bellmanRootA K d₁) * (t - bellmanRootB K d₁) / (1 + (K - 1) * t) := by
  have hd_ne : 1 + (K - 1) * t ≠ 0 := (bellmanUpper_denom_pos hK ht).ne'
  have hsum := bellmanRootA_add_bellmanRootB K d₁
  have hprod := bellmanRootA_mul_bellmanRootB hK hd_lo hd_hi
  rw [bellmanUpper_def, sub_eq_iff_eq_add]
  field_simp [hd_ne]
  linear_combination t * hsum - hprod

/-- Evaluation $h_K(a) = b$ at the smaller characteristic root. -/
theorem bellmanUpper_bellmanRootA {K d₁ : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2) :
    bellmanUpper K (bellmanRootA K d₁) = bellmanRootB K d₁ := by
  have ha_pos : 0 < bellmanRootA K d₁ := bellmanRootA_pos hK hd_lo hd_hi
  have h0 := d1_sub_mul_bellmanUpper hK hd_lo hd_hi ha_pos.le
  simp only [sub_self, zero_mul, zero_div] at h0
  have hprod := bellmanRootA_mul_bellmanRootB hK hd_lo hd_hi
  nlinarith

/-- Evaluation $h_K(b) = a$ at the larger characteristic root. -/
theorem bellmanUpper_bellmanRootB {K d₁ : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2) :
    bellmanUpper K (bellmanRootB K d₁) = bellmanRootA K d₁ := by
  have hb_pos : 0 < bellmanRootB K d₁ := bellmanRootB_pos hK hd_lo hd_hi
  have h0 := d1_sub_mul_bellmanUpper hK hd_lo hd_hi hb_pos.le
  simp only [sub_self, mul_zero, zero_div] at h0
  have hprod := bellmanRootA_mul_bellmanRootB hK hd_lo hd_hi
  nlinarith

/-! ### Piecewise decreasing involutive envelope $\phi$ -/

/-- Piecewise upper envelope $\phi(t) = \min\{h_K(t), d_1 / t\}$ for $t \ne 0$, and
$\phi(0) = 1$. -/
def bellmanPhi (K d₁ t : ℝ) : ℝ :=
  if t = 0 then 1 else min (bellmanUpper K t) (d₁ / t)

/-- Unfolded definition of `bellmanPhi`. -/
theorem bellmanPhi_def (K d₁ t : ℝ) :
    bellmanPhi K d₁ t = if t = 0 then 1 else min (bellmanUpper K t) (d₁ / t) := by rfl

/-- Evaluation $\phi(0) = 1$. -/
@[simp, grind =] theorem bellmanPhi_zero (K d₁ : ℝ) : bellmanPhi K d₁ 0 = 1 := by
  simp [bellmanPhi]

/-- Evaluation $\phi(t) = \min\{h_K(t), d_1 / t\}$ for $t > 0$. -/
theorem bellmanPhi_of_pos {K d₁ t : ℝ} (ht : 0 < t) :
    bellmanPhi K d₁ t = min (bellmanUpper K t) (d₁ / t) := by
  simp [bellmanPhi, ht.ne']

/-- Evaluation $\phi(1) = 0$ for $d_1 \ge 0$. -/
theorem bellmanPhi_one {K d₁ : ℝ} (hd : 0 ≤ d₁) : bellmanPhi K d₁ 1 = 0 := by
  rw [bellmanPhi_of_pos one_pos, bellmanUpper_one, div_one, min_eq_left hd]

/-- First branch $\phi(t) = h_K(t)$ on $[0, a]$. -/
theorem bellmanPhi_eq_bellmanUpper_of_le_rootA {K d₁ t : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2)
    (ht : t ∈ Set.Icc 0 (bellmanRootA K d₁)) :
    bellmanPhi K d₁ t = bellmanUpper K t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  · rw [bellmanPhi_of_pos ht_pos, min_eq_left_iff, le_div_iff₀' ht_pos]
    have hsub := d1_sub_mul_bellmanUpper hK hd_lo hd_hi ht.1
    have hle : bellmanRootA K d₁ ≤ bellmanRootB K d₁ := bellmanRootA_le_bellmanRootB K d₁
    have hnn : 0 ≤ (t - bellmanRootA K d₁) * (t - bellmanRootB K d₁) / (1 + (K - 1) * t) :=
      div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith [ht.2]) (by linarith [ht.2]))
        (bellmanUpper_denom_pos hK ht.1).le
    linarith

/-- Middle branch $\phi(t) = d_1 / t$ on $[a, b]$. -/
theorem bellmanPhi_eq_div_of_mem_Icc_roots {K d₁ t : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2)
    (ht : t ∈ Set.Icc (bellmanRootA K d₁) (bellmanRootB K d₁)) :
    bellmanPhi K d₁ t = d₁ / t := by
  have ha_pos : 0 < bellmanRootA K d₁ := bellmanRootA_pos hK hd_lo hd_hi
  have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
  rw [bellmanPhi_of_pos ht_pos, min_eq_right_iff, div_le_iff₀' ht_pos]
  have hsub := d1_sub_mul_bellmanUpper hK hd_lo hd_hi ht_pos.le
  have hnp : (t - bellmanRootA K d₁) * (t - bellmanRootB K d₁) / (1 + (K - 1) * t) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.1]) (by linarith [ht.2]))
      (bellmanUpper_denom_pos hK ht_pos.le).le
  linarith

/-- Third branch $\phi(t) = h_K(t)$ on $[b, 1]$. -/
theorem bellmanPhi_eq_bellmanUpper_of_rootB_le {K d₁ t : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2)
    (ht : t ∈ Set.Icc (bellmanRootB K d₁) 1) :
    bellmanPhi K d₁ t = bellmanUpper K t := by
  have hb_pos : 0 < bellmanRootB K d₁ := bellmanRootB_pos hK hd_lo hd_hi
  have ht_pos : 0 < t := lt_of_lt_of_le hb_pos ht.1
  rw [bellmanPhi_of_pos ht_pos, min_eq_left_iff, le_div_iff₀' ht_pos]
  have hsub := d1_sub_mul_bellmanUpper hK hd_lo hd_hi ht_pos.le
  have hle : bellmanRootA K d₁ ≤ bellmanRootB K d₁ := bellmanRootA_le_bellmanRootB K d₁
  have hnn : 0 ≤ (t - bellmanRootA K d₁) * (t - bellmanRootB K d₁) / (1 + (K - 1) * t) :=
    div_nonneg (mul_nonneg (by linarith [ht.1]) (by linarith [ht.1]))
      (bellmanUpper_denom_pos hK ht_pos.le).le
  linarith

/-- Evaluation $\phi(a) = b$ at the smaller root. -/
theorem bellmanPhi_bellmanRootA {K d₁ : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2) :
    bellmanPhi K d₁ (bellmanRootA K d₁) = bellmanRootB K d₁ := by
  rw [bellmanPhi_eq_bellmanUpper_of_le_rootA hK hd_lo hd_hi
    ⟨(bellmanRootA_pos hK hd_lo hd_hi).le, le_rfl⟩,
    bellmanUpper_bellmanRootA hK hd_lo hd_hi]

/-- Evaluation $\phi(b) = a$ at the larger root. -/
theorem bellmanPhi_bellmanRootB {K d₁ : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2) :
    bellmanPhi K d₁ (bellmanRootB K d₁) = bellmanRootA K d₁ := by
  rw [bellmanPhi_eq_bellmanUpper_of_rootB_le hK hd_lo hd_hi
    ⟨le_rfl, (bellmanRootB_le_half hK hd_lo hd_hi).trans (by norm_num)⟩,
    bellmanUpper_bellmanRootB hK hd_lo hd_hi]

/-- Range invariance $\phi([0, 1]) \subseteq [0, 1]$ across the closed range of $d_1$. -/
theorem bellmanPhi_mem_Icc {K d₁ t : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    bellmanPhi K d₁ t ∈ Set.Icc (0 : ℝ) 1 := by
  have hd_pos : 0 < d₁ := bellmanParam_pos hK hd_lo
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  · rw [bellmanPhi_of_pos ht_pos]
    exact ⟨le_min (bellmanUpper_nonneg hK ht) (div_pos hd_pos ht_pos).le,
      (min_le_left _ _).trans (bellmanUpper_le_one hK ht)⟩

/-- Antitonicity of $\phi$ on $[0, 1]$ across the closed range of $d_1$. -/
theorem bellmanPhi_antitoneOn {K d₁ : ℝ} (hK : 1 < K) (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) :
    AntitoneOn (bellmanPhi K d₁) (Set.Icc (0 : ℝ) 1) := by
  have hd_pos : 0 < d₁ := bellmanParam_pos hK hd_lo
  intro s hs t ht hst
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rw [bellmanPhi_zero]; exact (bellmanPhi_mem_Icc hK hd_lo ht).2
  · have ht_pos : 0 < t := lt_of_lt_of_le hs_pos hst
    rw [bellmanPhi_of_pos hs_pos, bellmanPhi_of_pos ht_pos]
    exact min_le_min (bellmanUpper_antitoneOn hK hs ht hst)
      (div_le_div_of_nonneg_left hd_pos.le hs_pos hst)

/-- Involutive identity $\phi(\phi(t)) = t$ on $[0, 1]$ across the closed range of $d_1$. -/
theorem bellmanPhi_involutive {K d₁ t : ℝ} (hK : 1 < K)
    (hd_lo : 1 / (2 * (K + 1)) ≤ d₁) (hd_hi : d₁ ≤ 1 / (1 + Real.sqrt K) ^ 2)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    bellmanPhi K d₁ (bellmanPhi K d₁ t) = t := by
  set a := bellmanRootA K d₁
  set b := bellmanRootB K d₁
  have ha_pos : 0 < a := bellmanRootA_pos hK hd_lo hd_hi
  have hb_le : b ≤ 1 / 2 := bellmanRootB_le_half hK hd_lo hd_hi
  have hab : a ≤ b := bellmanRootA_le_bellmanRootB K d₁
  have hprod : a * b = d₁ := bellmanRootA_mul_bellmanRootB hK hd_lo hd_hi
  have hbu_a : bellmanUpper K a = b := bellmanUpper_bellmanRootA hK hd_lo hd_hi
  have hbu_b : bellmanUpper K b = a := bellmanUpper_bellmanRootB hK hd_lo hd_hi
  by_cases hta : t ≤ a
  · rw [bellmanPhi_eq_bellmanUpper_of_le_rootA hK hd_lo hd_hi ⟨ht.1, hta⟩]
    have hbt : b ≤ bellmanUpper K t := by
      rw [← hbu_a]; exact bellmanUpper_antitoneOn hK ht ⟨ha_pos.le, by linarith⟩ hta
    rw [bellmanPhi_eq_bellmanUpper_of_rootB_le hK hd_lo hd_hi
      ⟨hbt, bellmanUpper_le_one hK ht⟩, bellmanUpper_involutive hK ht]
  · push Not at hta
    by_cases htb : t ≤ b
    · rw [bellmanPhi_eq_div_of_mem_Icc_roots hK hd_lo hd_hi ⟨hta.le, htb⟩]
      have ht_pos : 0 < t := lt_trans ha_pos hta
      have hdiv_lo : a ≤ d₁ / t := by
        rw [le_div_iff₀ ht_pos, ← hprod]; exact mul_le_mul_of_nonneg_left htb ha_pos.le
      have hdiv_hi : d₁ / t ≤ b := by
        rw [div_le_iff₀ ht_pos, ← hprod, mul_comm]
        exact mul_le_mul_of_nonneg_left hta.le (lt_of_lt_of_le ha_pos hab).le
      rw [bellmanPhi_eq_div_of_mem_Icc_roots hK hd_lo hd_hi ⟨hdiv_lo, hdiv_hi⟩,
        div_div_cancel₀ (bellmanParam_pos hK hd_lo).ne']
    · push Not at htb
      rw [bellmanPhi_eq_bellmanUpper_of_rootB_le hK hd_lo hd_hi ⟨htb.le, ht.2⟩]
      have hat : bellmanUpper K t ≤ a := by
        rw [← hbu_b]
        exact bellmanUpper_antitoneOn hK ⟨(lt_of_lt_of_le ha_pos hab).le, by linarith⟩ ht htb.le
      rw [bellmanPhi_eq_bellmanUpper_of_le_rootA hK hd_lo hd_hi
        ⟨bellmanUpper_nonneg hK ht, hat⟩, bellmanUpper_involutive hK ht]

end Papers.arxiv_2607_26871
end
