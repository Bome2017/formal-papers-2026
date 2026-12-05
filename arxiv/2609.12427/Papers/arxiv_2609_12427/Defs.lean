module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paata Ivanisvili,
"Polynomial growth of Bohnenblust--Hille constants on the Hamming cube",
arXiv:2609.12427 (v1), https://arxiv.org/abs/2609.12427.
Original paper copyright (c) 2026 Paata Ivanisvili, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.BooleanFunction.ComplexSpectral

/-!
# Bohnenblust–Hille Exponents, Coefficient Norms, and Weighted Square Functions

Core definitions and foundational reduction inequalities for Walsh–Fourier Bohnenblust–Hille
estimates on the Boolean hypercube, formalizing Section 1 and the opening and closing reductions
of Section 2 in Paata Ivanisvili, *"Polynomial growth of Bohnenblust--Hille constants on the
Hamming cube"* (`arXiv:2609.12427v1`, https://arxiv.org/abs/2609.12427), in Lean with standard
axioms.

## Main declarations

- **Bohnenblust–Hille exponent**:
  - `Papers.«arxiv-2609.12427».bhExponent`, `Papers.«arxiv-2609.12427».bhExponent_pos`,
    `Papers.«arxiv-2609.12427».one_le_bhExponent`, `Papers.«arxiv-2609.12427».one_lt_bhExponent`,
    `Papers.«arxiv-2609.12427».bhExponent_lt_two`, `Papers.«arxiv-2609.12427».bhExponent_le_two`,
    `Papers.«arxiv-2609.12427».one_div_bhExponent`,
    `Papers.«arxiv-2609.12427».one_div_bhExponent_eq_add`,
    `Papers.«arxiv-2609.12427».two_div_bhExponent`, `Papers.«arxiv-2609.12427».bhExponent_sub_one`,
    `Papers.«arxiv-2609.12427».bhExponent_mono`.
- **Homogeneous level coefficient norm $\mathcal{S}_r(f)$**:
  - `Papers.«arxiv-2609.12427».levelCoeffNorm`, `Papers.«arxiv-2609.12427».levelCoeffNorm_nonneg`,
    `Papers.«arxiv-2609.12427».levelCoeffNorm_smul`,
    `Papers.«arxiv-2609.12427».levelCoeffNorm_rpow`,
    `Papers.«arxiv-2609.12427».levelCoeffNorm_fourierLevelProjC`,
    `Papers.«arxiv-2609.12427».levelCoeffNorm_eq_zero_of_card_lt`,
    `Papers.«arxiv-2609.12427».levelCoeffNorm_comp_equiv`.
- **Full degree-$\le m$ coefficient norm and Bohnenblust–Hille constant $\mathsf{B}_m$**:
  - `Papers.«arxiv-2609.12427».bhCoeffNorm`, `Papers.«arxiv-2609.12427».bhCoeffNorm_nonneg`,
    `Papers.«arxiv-2609.12427».bhCoeffNorm_smul`, `Papers.«arxiv-2609.12427».bhCoeffNorm_rpow`,
    `Papers.«arxiv-2609.12427».bhCoeffNorm_const`,
    `Papers.«arxiv-2609.12427».bhCoeffNorm_comp_equiv`,
    `Papers.«arxiv-2609.12427».bhCoeffNorm_eq_literal`.
  - `Papers.«arxiv-2609.12427».bhRatioSet`, `Papers.«arxiv-2609.12427».bhConst`,
    `Papers.«arxiv-2609.12427».one_mem_bhRatioSet`, `Papers.«arxiv-2609.12427».nonempty_bhRatioSet`,
    `Papers.«arxiv-2609.12427».bhConst_nonneg`.
- **Weighted square function $S(f)$, low/high degree parts $H(f), T(f)$, and reductions**:
  - `Papers.«arxiv-2609.12427».weightedSquareFun`, `Papers.«arxiv-2609.12427».lowDegreeSquareFun`,
    `Papers.«arxiv-2609.12427».highDegreeSquareFun`,
    `Papers.«arxiv-2609.12427».weightedSquareFun_comp_equiv`,
    `Papers.«arxiv-2609.12427».lowDegreeSquareFun_comp_equiv`,
    `Papers.«arxiv-2609.12427».highDegreeSquareFun_comp_equiv`.
  - `Papers.«arxiv-2609.12427».weightedSquareFun_le_lowDegreeSquareFun`,
    `Papers.«arxiv-2609.12427».weightedSquareFun_le_add_low_high`,
    `Papers.«arxiv-2609.12427».bhCoeffNorm_le_norm_add_weightedSquareFun`,
    `Papers.«arxiv-2609.12427».nat_rpow_one_div_two_mul_le_two`.

## Source correspondence

- `mainV15.tex`:
  - Section 1 (`lines 57–67, 125–137`, `\label{eq:BH-intro}`, `\label{eq:weighted-intro}`):
    `Papers.«arxiv-2609.12427».bhExponent`, `Papers.«arxiv-2609.12427».one_div_bhExponent_eq_add`,
    `Papers.«arxiv-2609.12427».bhCoeffNorm`, `Papers.«arxiv-2609.12427».bhCoeffNorm_eq_literal`,
    `Papers.«arxiv-2609.12427».bhRatioSet`, `Papers.«arxiv-2609.12427».bhConst`,
    `Papers.«arxiv-2609.12427».levelCoeffNorm`, `Papers.«arxiv-2609.12427».weightedSquareFun`.
  - Section 2 (`lines 170–222`, `\label{eq:start}`, `\label{eq:headtail}`):
    `Papers.«arxiv-2609.12427».bhExponent_mono`,
    `Papers.«arxiv-2609.12427».levelCoeffNorm_eq_zero_of_card_lt`,
    `Papers.«arxiv-2609.12427».bhCoeffNorm_le_norm_add_weightedSquareFun`,
    `Papers.«arxiv-2609.12427».lowDegreeSquareFun`, `Papers.«arxiv-2609.12427».highDegreeSquareFun`,
    `Papers.«arxiv-2609.12427».weightedSquareFun_le_lowDegreeSquareFun`,
    `Papers.«arxiv-2609.12427».weightedSquareFun_le_add_low_high`.
  - Section 2 (`lines 624–635`, elementary bound $m^{1/(2m)} \le 2$):
    `Papers.«arxiv-2609.12427».nat_rpow_one_div_two_mul_le_two`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2609_12427

open BooleanFunction

open scoped BigOperators BooleanFunction

/-! ### Bohnenblust–Hille Exponent -/

section BHExponent

/-- The $r$-th Bohnenblust–Hille exponent $q_r := \frac{2r}{r + 1}$. -/
def bhExponent (r : ℕ) : ℝ := (2 * (r : ℝ)) / ((r : ℝ) + 1)

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».bhExponent`. -/
lemma bhExponent_def (r : ℕ) : bhExponent r = (2 * (r : ℝ)) / ((r : ℝ) + 1) := rfl

/-- At $r = 0$, the Bohnenblust–Hille exponent evaluates to $0$. -/
@[simp, grind =] lemma bhExponent_zero : bhExponent 0 = 0 := by
  simp [bhExponent_def]

/-- At $r = 1$, the Bohnenblust–Hille exponent evaluates to $1$. -/
@[simp, grind =] lemma bhExponent_one : bhExponent 1 = 1 := by
  norm_num [bhExponent_def]

private lemma bhExponent_nonneg (r : ℕ) : 0 ≤ bhExponent r := by
  rw [bhExponent_def]
  positivity

/-- For $r \ge 1$, the Bohnenblust–Hille exponent $q_r$ is strictly positive. -/
lemma bhExponent_pos {r : ℕ} (hr : 1 ≤ r) : 0 < bhExponent r := by
  have hr' : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [bhExponent_def]
  positivity

/-- For $r \ge 1$, the Bohnenblust–Hille exponent satisfies $1 \le q_r$. -/
lemma one_le_bhExponent {r : ℕ} (hr : 1 ≤ r) : 1 ≤ bhExponent r := by
  have hr' : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  rw [bhExponent_def, one_le_div (by positivity)]
  linarith

/-- For $r \ge 2$, the Bohnenblust–Hille exponent satisfies $1 < q_r$. -/
lemma one_lt_bhExponent {r : ℕ} (hr : 2 ≤ r) : 1 < bhExponent r := by
  have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  rw [bhExponent_def, one_lt_div (by positivity)]
  linarith

/-- For every $r \in \mathbb{N}$, the Bohnenblust–Hille exponent satisfies $q_r < 2$. -/
lemma bhExponent_lt_two (r : ℕ) : bhExponent r < 2 := by
  rw [bhExponent_def, div_lt_iff₀ (by positivity)]
  linarith

/-- For every $r \in \mathbb{N}$, the Bohnenblust–Hille exponent satisfies $q_r \le 2$. -/
lemma bhExponent_le_two (r : ℕ) : bhExponent r ≤ 2 :=
  (bhExponent_lt_two r).le

/-- Reciprocal formula $\frac{1}{q_r} = \frac{r + 1}{2r}$ for $r \ge 1$. -/
lemma one_div_bhExponent {r : ℕ} (hr : 1 ≤ r) :
    1 / bhExponent r = ((r : ℝ) + 1) / (2 * (r : ℝ)) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : (r : ℝ) + 1 ≠ 0 := by positivity
  rw [div_eq_iff (bhExponent_pos hr).ne', bhExponent_def]
  field_simp [hr0, hden]

/-- Decomposition $\frac{1}{q_r} = \frac{1}{2} + \frac{1}{2r}$ for $r \ge 1$. -/
lemma one_div_bhExponent_eq_add {r : ℕ} (hr : 1 ≤ r) :
    1 / bhExponent r = 1 / 2 + 1 / (2 * (r : ℝ)) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [one_div_bhExponent hr]
  field_simp [hr0]

/-- Ratio identity $\frac{2}{q_r} = 1 + \frac{1}{r}$ for $r \ge 1$. -/
lemma two_div_bhExponent {r : ℕ} (hr : 1 ≤ r) :
    2 / bhExponent r = 1 + 1 / (r : ℝ) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := one_div_bhExponent hr
  calc
    2 / bhExponent r = 2 * (1 / bhExponent r) := by ring
    _ = 2 * (((r : ℝ) + 1) / (2 * (r : ℝ))) := by rw [h1]
    _ = 1 + 1 / (r : ℝ) := by field_simp [hr0]

/-- Shifted exponent identity $q_r - 1 = \frac{r - 1}{r + 1}$. -/
lemma bhExponent_sub_one (r : ℕ) : bhExponent r - 1 = ((r : ℝ) - 1) / ((r : ℝ) + 1) := by
  have hden : (r : ℝ) + 1 ≠ 0 := by positivity
  rw [bhExponent_def]
  field_simp [hden]
  ring

/-- Monotonicity of `Papers.«arxiv-2609.12427».bhExponent`: $q_r \le q_m$ whenever $r \le m$. -/
theorem bhExponent_mono {r m : ℕ} (hrm : r ≤ m) : bhExponent r ≤ bhExponent m := by
  have hrm' : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrm
  rw [bhExponent_def, bhExponent_def, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end BHExponent

/-! ### Finite $\ell_p$ Helper Inequalities -/

private lemma eq_of_rpow_eq {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : p ≠ 0)
    (h : a ^ p = b ^ p) : a = b := by
  have h' : (a ^ p) ^ (1 / p) = (b ^ p) ^ (1 / p) :=
    congr_arg (fun t : ℝ ↦ t ^ (1 / p)) h
  rw [← Real.rpow_mul ha, ← Real.rpow_mul hb, mul_one_div_cancel hp,
    Real.rpow_one, Real.rpow_one] at h'
  exact h'

private lemma sum_rpow_le_rpow_sum {α : Type*} (s : Finset α) (z : α → ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i) {p : ℝ} (hp : 1 ≤ p) :
    ∑ i ∈ s, z i ^ p ≤ (∑ i ∈ s, z i) ^ p := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne']
  | @insert a s ha ih =>
    have hza : 0 ≤ z a := hz a (Finset.mem_insert_self a s)
    have hzs : ∀ i ∈ s, 0 ≤ z i := fun i hi ↦ hz i (Finset.mem_insert_of_mem hi)
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, z i := Finset.sum_nonneg hzs
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (add_le_add le_rfl (ih hzs)).trans (Real.add_rpow_le_rpow_add hza hsum_nonneg hp)

private lemma sum_rpow_le_of_le {α : Type*} (s : Finset α) (a : α → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    ∑ i ∈ s, a i ^ q ≤ ((∑ i ∈ s, a i ^ p) ^ (1 / p)) ^ q := by
  have hqp : 1 ≤ q / p := (one_le_div hp).mpr hpq
  have hrew : ∑ i ∈ s, a i ^ q = ∑ i ∈ s, (a i ^ p) ^ (q / p) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [← Real.rpow_mul (ha i hi), mul_div_cancel₀ q hp.ne']
  have hsum_nonneg : 0 ≤ ∑ i ∈ s, a i ^ p :=
    Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) p
  rw [hrew, ← Real.rpow_mul hsum_nonneg, one_div_mul_eq_div]
  exact sum_rpow_le_rpow_sum s (fun i ↦ a i ^ p)
    (fun i hi ↦ Real.rpow_nonneg (ha i hi) p) hqp

private lemma coeffSetLp_smul {ι : Type*} [Fintype ι] (A : Finset (Finset ι)) {q : ℝ}
    (hq : 0 < q) (c : ℂ) (f : (ι → Bool) → ℂ) :
    (∑ S ∈ A, ‖fourierCoeffC (fun x ↦ c * f x) S‖ ^ q) ^ (1 / q) =
      ‖c‖ * (∑ S ∈ A, ‖fourierCoeffC f S‖ ^ q) ^ (1 / q) := by
  have hterm : ∀ S ∈ A, ‖fourierCoeffC (fun x ↦ c * f x) S‖ ^ q =
      ‖c‖ ^ q * ‖fourierCoeffC f S‖ ^ q := fun S _ ↦ by
    rw [fourierCoeffC_smul, norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _)]
  have hsum_nonneg : 0 ≤ ∑ S ∈ A, ‖fourierCoeffC f S‖ ^ q :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) q) hsum_nonneg,
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hq.ne', Real.rpow_one]

/-! ### Homogeneous Level Coefficient Norm $\mathcal{S}_r(f)$ -/

section LevelCoeffNorm

variable {ι : Type*} [Fintype ι]

/-- Homogeneous degree-$r$ Walsh–Fourier coefficient $\ell_{q_r}$ norm
$\mathcal{S}_r(f) := \left(\sum_{|S| = r} \|\widehat{f}(S)\|^{q_r}\right)^{1/q_r}$. -/
def levelCoeffNorm (r : ℕ) (f : (ι → Bool) → ℂ) : ℝ :=
  (∑ S ∈ Finset.powersetCard r (Finset.univ : Finset ι),
    ‖fourierCoeffC f S‖ ^ bhExponent r) ^ (1 / bhExponent r)

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».levelCoeffNorm`. -/
lemma levelCoeffNorm_def (r : ℕ) (f : (ι → Bool) → ℂ) :
    levelCoeffNorm r f =
      (∑ S ∈ Finset.powersetCard r (Finset.univ : Finset ι),
        ‖fourierCoeffC f S‖ ^ bhExponent r) ^ (1 / bhExponent r) := rfl

/-- Nonnegativity of `Papers.«arxiv-2609.12427».levelCoeffNorm`. -/
lemma levelCoeffNorm_nonneg (r : ℕ) (f : (ι → Bool) → ℂ) : 0 ≤ levelCoeffNorm r f := by
  rw [levelCoeffNorm_def]
  exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- On the zero function, `Papers.«arxiv-2609.12427».levelCoeffNorm` vanishes for $r \ge 1$. -/
@[simp] lemma levelCoeffNorm_zero_fun {r : ℕ} (hr : 1 ≤ r) :
    levelCoeffNorm r (0 : (ι → Bool) → ℂ) = 0 := by
  have hq : 0 < bhExponent r := bhExponent_pos hr
  rw [levelCoeffNorm_def,
    Finset.sum_eq_zero fun _ _ ↦ by simp [Real.zero_rpow hq.ne'],
    Real.zero_rpow (one_div_ne_zero hq.ne')]

/-- Positive homogeneity $\mathcal{S}_r(c f) = \|c\|\,\mathcal{S}_r(f)$ for $r \ge 1$. -/
lemma levelCoeffNorm_smul {r : ℕ} (hr : 1 ≤ r) (c : ℂ) (f : (ι → Bool) → ℂ) :
    levelCoeffNorm r (fun x ↦ c * f x) = ‖c‖ * levelCoeffNorm r f := by
  rw [levelCoeffNorm_def, levelCoeffNorm_def]
  exact coeffSetLp_smul _ (bhExponent_pos hr) c f

/-- Power identity $\mathcal{S}_r(f)^{q_r} = \sum_{|S| = r} \|\widehat{f}(S)\|^{q_r}$ for
$r \ge 1$. -/
lemma levelCoeffNorm_rpow {r : ℕ} (hr : 1 ≤ r) (f : (ι → Bool) → ℂ) :
    levelCoeffNorm r f ^ bhExponent r =
      ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset ι),
        ‖fourierCoeffC f S‖ ^ bhExponent r := by
  have hq : 0 < bhExponent r := bhExponent_pos hr
  rw [levelCoeffNorm_def,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hq.ne', Real.rpow_one]

/-- Projecting onto homogeneous level $r \ge 1$ leaves $\mathcal{S}_r$ unchanged. -/
@[simp] theorem levelCoeffNorm_fourierLevelProjC {r : ℕ} (hr : 1 ≤ r) (f : (ι → Bool) → ℂ) :
    levelCoeffNorm r (fourierLevelProjC r f) = levelCoeffNorm r f := by
  refine eq_of_rpow_eq (levelCoeffNorm_nonneg _ _) (levelCoeffNorm_nonneg _ _)
    (bhExponent_pos hr).ne' ?_
  rw [levelCoeffNorm_rpow hr, levelCoeffNorm_rpow hr]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [fourierCoeffC_fourierLevelProjC]
  simp [(Finset.mem_powersetCard.mp hS).2]

/-- Above the ambient dimension ($|\iota| < r$), the level-$r$ coefficient norm vanishes. -/
theorem levelCoeffNorm_eq_zero_of_card_lt {r : ℕ} (hr : 1 ≤ r) (hcard : Fintype.card ι < r)
    (f : (ι → Bool) → ℂ) : levelCoeffNorm r f = 0 := by
  have hq : 0 < bhExponent r := bhExponent_pos hr
  have hemp : Finset.powersetCard r (Finset.univ : Finset ι) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro S hS
    have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
    have hSle : S.card ≤ Fintype.card ι := S.card_le_univ
    omega
  rw [levelCoeffNorm_def, hemp, Finset.sum_empty, Real.zero_rpow (one_div_ne_zero hq.ne')]

/-- Invariance of `Papers.«arxiv-2609.12427».levelCoeffNorm` under coordinate reindexing. -/
theorem levelCoeffNorm_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (r : ℕ)
    (f : (ι' → Bool) → ℂ) :
    levelCoeffNorm r (fun x : ι → Bool ↦ f (x ∘ e)) = levelCoeffNorm r f := by
  rw [levelCoeffNorm_def, levelCoeffNorm_def]
  congr 1
  refine Finset.sum_nbij (fun S : Finset ι ↦ S.map e.symm.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.subset_univ _, by simpa using hS.2⟩
  · intro S₁ _ S₂ _ hEq
    exact Finset.map_injective e.symm.toEmbedding hEq
  · intro T hT
    refine ⟨T.map e.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_powersetCard] at hT ⊢
      exact ⟨Finset.subset_univ _, by simpa using hT.2⟩
    · ext i
      simp
  · intro S _
    rw [fourierCoeffC_comp_equiv]

end LevelCoeffNorm

/-! ### Full Degree-$\le m$ Coefficient Norm and Bohnenblust–Hille Constant $\mathsf{B}_m$ -/

section BHCoeffNorm

variable {ι : Type*} [Fintype ι]

/-- Full degree-$\le m$ Walsh–Fourier coefficient $\ell_{q_m}$ norm
$\left(\sum_{|S| \le m} \|\widehat{f}(S)\|^{q_m}\right)^{1/q_m}$. -/
def bhCoeffNorm (m : ℕ) (f : (ι → Bool) → ℂ) : ℝ :=
  (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ m),
    ‖fourierCoeffC f S‖ ^ bhExponent m) ^ (1 / bhExponent m)

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».bhCoeffNorm`. -/
lemma bhCoeffNorm_def (m : ℕ) (f : (ι → Bool) → ℂ) :
    bhCoeffNorm m f =
      (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ m),
        ‖fourierCoeffC f S‖ ^ bhExponent m) ^ (1 / bhExponent m) := rfl

/-- Nonnegativity of `Papers.«arxiv-2609.12427».bhCoeffNorm`. -/
lemma bhCoeffNorm_nonneg (m : ℕ) (f : (ι → Bool) → ℂ) : 0 ≤ bhCoeffNorm m f := by
  rw [bhCoeffNorm_def]
  exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- On the zero function, `Papers.«arxiv-2609.12427».bhCoeffNorm` vanishes for $m \ge 1$. -/
@[simp] lemma bhCoeffNorm_zero_fun {m : ℕ} (hm : 1 ≤ m) :
    bhCoeffNorm m (0 : (ι → Bool) → ℂ) = 0 := by
  have hq : 0 < bhExponent m := bhExponent_pos hm
  rw [bhCoeffNorm_def,
    Finset.sum_eq_zero fun _ _ ↦ by simp [Real.zero_rpow hq.ne'],
    Real.zero_rpow (one_div_ne_zero hq.ne')]

/-- Positive homogeneity of `Papers.«arxiv-2609.12427».bhCoeffNorm` for $m \ge 1$. -/
lemma bhCoeffNorm_smul {m : ℕ} (hm : 1 ≤ m) (c : ℂ) (f : (ι → Bool) → ℂ) :
    bhCoeffNorm m (fun x ↦ c * f x) = ‖c‖ * bhCoeffNorm m f := by
  rw [bhCoeffNorm_def, bhCoeffNorm_def]
  exact coeffSetLp_smul _ (bhExponent_pos hm) c f

/-- Power identity raising `Papers.«arxiv-2609.12427».bhCoeffNorm` to $q_m$ for $m \ge 1$. -/
lemma bhCoeffNorm_rpow {m : ℕ} (hm : 1 ≤ m) (f : (ι → Bool) → ℂ) :
    bhCoeffNorm m f ^ bhExponent m =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ m),
        ‖fourierCoeffC f S‖ ^ bhExponent m := by
  have hq : 0 < bhExponent m := bhExponent_pos hm
  rw [bhCoeffNorm_def,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    one_div_mul_cancel hq.ne', Real.rpow_one]

/-- On any constant function $x \mapsto c$ and $m \ge 1$, `bhCoeffNorm m` equals $\|c\|$. -/
lemma bhCoeffNorm_const {m : ℕ} (hm : 1 ≤ m) (c : ℂ) :
    bhCoeffNorm m (fun _ : ι → Bool ↦ c) = ‖c‖ := by
  have hq : 0 < bhExponent m := bhExponent_pos hm
  have hsum : ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ m),
      ‖fourierCoeffC (fun _ : ι → Bool ↦ c) S‖ ^ bhExponent m = ‖c‖ ^ bhExponent m := by
    rw [Finset.sum_eq_single (∅ : Finset ι)]
    · simp
    · intro S _ hSne
      rw [fourierCoeffC_const]
      simp [Finset.nonempty_iff_ne_empty.mpr hSne, Real.zero_rpow hq.ne']
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (∅ : Finset ι), by simp⟩) hnot
  rw [bhCoeffNorm_def, hsum, ← Real.rpow_mul (norm_nonneg c),
    mul_one_div_cancel hq.ne', Real.rpow_one]

/-- Invariance of `Papers.«arxiv-2609.12427».bhCoeffNorm` under coordinate reindexing. -/
theorem bhCoeffNorm_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (m : ℕ)
    (f : (ι' → Bool) → ℂ) :
    bhCoeffNorm m (fun x : ι → Bool ↦ f (x ∘ e)) = bhCoeffNorm m f := by
  rw [bhCoeffNorm_def, bhCoeffNorm_def]
  congr 1
  refine Finset.sum_nbij (fun S : Finset ι ↦ S.map e.symm.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter] at hS ⊢
    exact ⟨Finset.mem_univ _, by simpa using hS.2⟩
  · intro S₁ _ S₂ _ hEq
    exact Finset.map_injective e.symm.toEmbedding hEq
  · intro T hT
    refine ⟨T.map e.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter] at hT ⊢
      exact ⟨Finset.mem_univ _, by simpa using hT.2⟩
    · ext i
      simp
  · intro S _
    rw [fourierCoeffC_comp_equiv]

/-- Explicit exponent presentation
$\left(\sum_{|S| \le m} \|\widehat{f}(S)\|^{2m/(m+1)}\right)^{(m+1)/(2m)}$ for $m \ge 1$. -/
lemma bhCoeffNorm_eq_literal {m : ℕ} (hm : 1 ≤ m) (f : (ι → Bool) → ℂ) :
    bhCoeffNorm m f =
      (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ m),
        ‖fourierCoeffC f S‖ ^ ((2 * (m : ℝ)) / ((m : ℝ) + 1))) ^
        (((m : ℝ) + 1) / (2 * (m : ℝ))) := by
  rw [bhCoeffNorm_def, one_div_bhExponent hm, bhExponent_def]

end BHCoeffNorm

section BHConst

/-- Set of ratios $\left(\sum_{|S| \le m} \|\widehat{f}(S)\|^{q_m}\right)^{1/q_m} / \|f\|_\infty$
ranging over all dimensions $n \in \mathbb{N}$ and nonzero complex functions
$f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{C}$ of Walsh–Fourier degree at most $m$. -/
def bhRatioSet (m : ℕ) : Set ℝ :=
  {c : ℝ | ∃ (n : ℕ) (f : (Fin n → Bool) → ℂ),
    HasFourierDegreeLEC m f ∧ f ≠ 0 ∧ c = bhCoeffNorm m f / ‖f‖}

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».bhRatioSet`. -/
lemma bhRatioSet_def (m : ℕ) :
    bhRatioSet m = {c : ℝ | ∃ (n : ℕ) (f : (Fin n → Bool) → ℂ),
      HasFourierDegreeLEC m f ∧ f ≠ 0 ∧ c = bhCoeffNorm m f / ‖f‖} := rfl

/-- Membership characterization of `Papers.«arxiv-2609.12427».bhRatioSet`. -/
@[simp, grind =] lemma mem_bhRatioSet_iff {m : ℕ} {c : ℝ} :
    c ∈ bhRatioSet m ↔ ∃ (n : ℕ) (f : (Fin n → Bool) → ℂ),
      HasFourierDegreeLEC m f ∧ f ≠ 0 ∧ c = bhCoeffNorm m f / ‖f‖ := Iff.rfl

/-- Dimension-independent Boolean Bohnenblust–Hille constant
$\mathsf{B}_m := \sup \mathrm{bhRatioSet}(m)$. -/
def bhConst (m : ℕ) : ℝ := sSup (bhRatioSet m)

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».bhConst`. -/
lemma bhConst_def (m : ℕ) : bhConst m = sSup (bhRatioSet m) := rfl

/-- For $m \ge 1$, the constant function $1$ on $\mathrm{Fin}\,m \to \mathrm{Bool}$ witnesses
$1 \in \mathrm{bhRatioSet}(m)$. -/
lemma one_mem_bhRatioSet {m : ℕ} (hm : 1 ≤ m) : (1 : ℝ) ∈ bhRatioSet m := by
  let f : (Fin m → Bool) → ℂ := fun _ ↦ 1
  have hf_deg : HasFourierDegreeLEC m f := hasFourierDegreeLEC_const m 1
  let x₀ : Fin m → Bool := fun _ ↦ false
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have hx := congr_fun h0 x₀
    simp [f] at hx
  have hnorm : ‖f‖ = 1 := by simp [f]
  refine ⟨m, f, hf_deg, hf_ne, ?_⟩
  rw [bhCoeffNorm_const hm 1, hnorm, norm_one, div_one]

/-- For $m \ge 1$, `Papers.«arxiv-2609.12427».bhRatioSet` is nonempty. -/
lemma nonempty_bhRatioSet {m : ℕ} (hm : 1 ≤ m) : (bhRatioSet m).Nonempty :=
  ⟨1, one_mem_bhRatioSet hm⟩

/-- Nonnegativity $0 \le \mathsf{B}_m$ of `Papers.«arxiv-2609.12427».bhConst` for every $m \in
\mathbb{N}$. -/
lemma bhConst_nonneg (m : ℕ) : 0 ≤ bhConst m := by
  rw [bhConst_def]
  refine Real.sSup_nonneg ?_
  rintro c ⟨n, f, -, -, rfl⟩
  exact div_nonneg (bhCoeffNorm_nonneg m f) (norm_nonneg f)

end BHConst

/-! ### Weighted Square Functions and Initial/Final Reductions -/

section WeightedSquareFun

variable {ι : Type*} [Fintype ι]

private lemma levelSquareSum_rpow_nonneg (s : Finset ℕ) (f : (ι → Bool) → ℂ) :
    0 ≤ (∑ r ∈ s, levelCoeffNorm r f ^ 2 / (r : ℝ) ^ 10) ^ ((1 : ℝ) / 2) :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _

private lemma levelSquareSum_rpow_sq (s : Finset ℕ) (f : (ι → Bool) → ℂ) :
    ((∑ r ∈ s, levelCoeffNorm r f ^ 2 / (r : ℝ) ^ 10) ^ ((1 : ℝ) / 2)) ^ 2 =
      ∑ r ∈ s, levelCoeffNorm r f ^ 2 / (r : ℝ) ^ 10 := by
  have hsum : 0 ≤ ∑ r ∈ s, levelCoeffNorm r f ^ 2 / (r : ℝ) ^ 10 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hsum]
  norm_num

private lemma levelSquareSum_rpow_zero (s : Finset ℕ) (hs : ∀ r ∈ s, 1 ≤ r) :
    (∑ r ∈ s, levelCoeffNorm r (0 : (ι → Bool) → ℂ) ^ 2 / (r : ℝ) ^ 10) ^ ((1 : ℝ) / 2) = 0 := by
  have hsum : ∑ r ∈ s, levelCoeffNorm r (0 : (ι → Bool) → ℂ) ^ 2 / (r : ℝ) ^ 10 = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by simp [levelCoeffNorm_zero_fun (hs r hr)]
  rw [hsum]
  norm_num

private lemma levelSquareSum_rpow_smul (s : Finset ℕ) (hs : ∀ r ∈ s, 1 ≤ r) (c : ℂ)
    (f : (ι → Bool) → ℂ) :
    (∑ r ∈ s, levelCoeffNorm r (fun x ↦ c * f x) ^ 2 / (r : ℝ) ^ 10) ^ ((1 : ℝ) / 2) =
      ‖c‖ * (∑ r ∈ s, levelCoeffNorm r f ^ 2 / (r : ℝ) ^ 10) ^ ((1 : ℝ) / 2) := by
  have hterm : ∀ r ∈ s, levelCoeffNorm r (fun x ↦ c * f x) ^ 2 / (r : ℝ) ^ 10 =
      ‖c‖ ^ 2 * (levelCoeffNorm r f ^ 2 / (r : ℝ) ^ 10) := fun r hr ↦ by
    rw [levelCoeffNorm_smul (hs r hr) c f]
    ring
  have hsum : 0 ≤ ∑ r ∈ s, levelCoeffNorm r f ^ 2 / (r : ℝ) ^ 10 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hc_sq : (‖c‖ ^ 2) ^ ((1 : ℝ) / 2) = ‖c‖ := by
    rw [← Real.rpow_natCast ‖c‖ 2, ← Real.rpow_mul (norm_nonneg c)]
    norm_num
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    Real.mul_rpow (sq_nonneg ‖c‖) hsum, hc_sq]

/-- Weighted square function
$S_m(f) := \left(\sum_{r = 1}^m \frac{\mathcal{S}_r(f)^2}{r^{10}}\right)^{1/2}$. -/
def weightedSquareFun (m : ℕ) (f : (ι → Bool) → ℂ) : ℝ :=
  (∑ r ∈ Finset.Icc 1 m, levelCoeffNorm r f ^ 2 / (r : ℝ) ^ 10) ^ ((1 : ℝ) / 2)

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».weightedSquareFun`. -/
lemma weightedSquareFun_def (m : ℕ) (f : (ι → Bool) → ℂ) :
    weightedSquareFun m f =
      (∑ r ∈ Finset.Icc 1 m, levelCoeffNorm r f ^ 2 / (r : ℝ) ^ 10) ^ ((1 : ℝ) / 2) := rfl

/-- Nonnegativity of `Papers.«arxiv-2609.12427».weightedSquareFun`. -/
lemma weightedSquareFun_nonneg (m : ℕ) (f : (ι → Bool) → ℂ) : 0 ≤ weightedSquareFun m f :=
  levelSquareSum_rpow_nonneg _ f

/-- Square identity $S_m(f)^2 = \sum_{r = 1}^m \frac{\mathcal{S}_r(f)^2}{r^{10}}$. -/
lemma weightedSquareFun_sq (m : ℕ) (f : (ι → Bool) → ℂ) :
    weightedSquareFun m f ^ 2 = ∑ r ∈ Finset.Icc 1 m, levelCoeffNorm r f ^ 2 / (r : ℝ) ^ 10 :=
  levelSquareSum_rpow_sq _ f

/-- On the zero function, `Papers.«arxiv-2609.12427».weightedSquareFun` vanishes. -/
@[simp, grind =] lemma weightedSquareFun_zero_fun (m : ℕ) :
    weightedSquareFun m (0 : (ι → Bool) → ℂ) = 0 :=
  levelSquareSum_rpow_zero _ fun _ hr ↦ (Finset.mem_Icc.mp hr).1

/-- Positive homogeneity $S_m(c f) = \|c\|\,S_m(f)$ of
`Papers.«arxiv-2609.12427».weightedSquareFun`. -/
lemma weightedSquareFun_smul (m : ℕ) (c : ℂ) (f : (ι → Bool) → ℂ) :
    weightedSquareFun m (fun x ↦ c * f x) = ‖c‖ * weightedSquareFun m f :=
  levelSquareSum_rpow_smul _ (fun _ hr ↦ (Finset.mem_Icc.mp hr).1) c f

/-- Invariance of `Papers.«arxiv-2609.12427».weightedSquareFun` under coordinate reindexing. -/
theorem weightedSquareFun_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (m : ℕ)
    (f : (ι' → Bool) → ℂ) :
    weightedSquareFun m (fun x : ι → Bool ↦ f (x ∘ e)) = weightedSquareFun m f := by
  simp_rw [weightedSquareFun_def, levelCoeffNorm_comp_equiv e]

/-- Low-degree head square function
$H(f) := \left(\sum_{r = 1}^{11} \frac{\mathcal{S}_r(f)^2}{r^{10}}\right)^{1/2}$. -/
def lowDegreeSquareFun (f : (ι → Bool) → ℂ) : ℝ :=
  (∑ r ∈ Finset.Icc 1 11, levelCoeffNorm r f ^ 2 / (r : ℝ) ^ 10) ^ ((1 : ℝ) / 2)

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».lowDegreeSquareFun`. -/
lemma lowDegreeSquareFun_def (f : (ι → Bool) → ℂ) :
    lowDegreeSquareFun f =
      (∑ r ∈ Finset.Icc 1 11, levelCoeffNorm r f ^ 2 / (r : ℝ) ^ 10) ^ ((1 : ℝ) / 2) := rfl

/-- Nonnegativity of `Papers.«arxiv-2609.12427».lowDegreeSquareFun`. -/
lemma lowDegreeSquareFun_nonneg (f : (ι → Bool) → ℂ) : 0 ≤ lowDegreeSquareFun f :=
  levelSquareSum_rpow_nonneg _ f

/-- Square identity $H(f)^2 = \sum_{r = 1}^{11} \frac{\mathcal{S}_r(f)^2}{r^{10}}$. -/
lemma lowDegreeSquareFun_sq (f : (ι → Bool) → ℂ) :
    lowDegreeSquareFun f ^ 2 = ∑ r ∈ Finset.Icc 1 11, levelCoeffNorm r f ^ 2 / (r : ℝ) ^ 10 :=
  levelSquareSum_rpow_sq _ f

/-- On the zero function, `Papers.«arxiv-2609.12427».lowDegreeSquareFun` vanishes. -/
@[simp, grind =] lemma lowDegreeSquareFun_zero_fun :
    lowDegreeSquareFun (0 : (ι → Bool) → ℂ) = 0 :=
  levelSquareSum_rpow_zero _ fun _ hr ↦ (Finset.mem_Icc.mp hr).1

/-- Positive homogeneity $H(c f) = \|c\|\,H(f)$ of `Papers.«arxiv-2609.12427».lowDegreeSquareFun`.
-/
lemma lowDegreeSquareFun_smul (c : ℂ) (f : (ι → Bool) → ℂ) :
    lowDegreeSquareFun (fun x ↦ c * f x) = ‖c‖ * lowDegreeSquareFun f :=
  levelSquareSum_rpow_smul _ (fun _ hr ↦ (Finset.mem_Icc.mp hr).1) c f

/-- Invariance of `Papers.«arxiv-2609.12427».lowDegreeSquareFun` under coordinate reindexing. -/
theorem lowDegreeSquareFun_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (f : (ι' → Bool) → ℂ) :
    lowDegreeSquareFun (fun x : ι → Bool ↦ f (x ∘ e)) = lowDegreeSquareFun f := by
  simp_rw [lowDegreeSquareFun_def, levelCoeffNorm_comp_equiv e]

/-- High-degree tail square function
$T_m(f) := \left(\sum_{r = 12}^m \frac{\mathcal{S}_r(f)^2}{r^{10}}\right)^{1/2}$. -/
def highDegreeSquareFun (m : ℕ) (f : (ι → Bool) → ℂ) : ℝ :=
  (∑ r ∈ Finset.Icc 12 m, levelCoeffNorm r f ^ 2 / (r : ℝ) ^ 10) ^ ((1 : ℝ) / 2)

/-- Definitional unfolding of `Papers.«arxiv-2609.12427».highDegreeSquareFun`. -/
lemma highDegreeSquareFun_def (m : ℕ) (f : (ι → Bool) → ℂ) :
    highDegreeSquareFun m f =
      (∑ r ∈ Finset.Icc 12 m, levelCoeffNorm r f ^ 2 / (r : ℝ) ^ 10) ^ ((1 : ℝ) / 2) := rfl

/-- Nonnegativity of `Papers.«arxiv-2609.12427».highDegreeSquareFun`. -/
lemma highDegreeSquareFun_nonneg (m : ℕ) (f : (ι → Bool) → ℂ) : 0 ≤ highDegreeSquareFun m f :=
  levelSquareSum_rpow_nonneg _ f

/-- Square identity $T_m(f)^2 = \sum_{r = 12}^m \frac{\mathcal{S}_r(f)^2}{r^{10}}$. -/
lemma highDegreeSquareFun_sq (m : ℕ) (f : (ι → Bool) → ℂ) :
    highDegreeSquareFun m f ^ 2 = ∑ r ∈ Finset.Icc 12 m, levelCoeffNorm r f ^ 2 / (r : ℝ) ^ 10 :=
  levelSquareSum_rpow_sq _ f

/-- On the zero function, `Papers.«arxiv-2609.12427».highDegreeSquareFun` vanishes. -/
@[simp, grind =] lemma highDegreeSquareFun_zero_fun (m : ℕ) :
    highDegreeSquareFun m (0 : (ι → Bool) → ℂ) = 0 :=
  levelSquareSum_rpow_zero _ fun _ hr ↦ by linarith [(Finset.mem_Icc.mp hr).1]

/-- Positive homogeneity $T_m(c f) = \|c\|\,T_m(f)$ of
`Papers.«arxiv-2609.12427».highDegreeSquareFun`. -/
lemma highDegreeSquareFun_smul (m : ℕ) (c : ℂ) (f : (ι → Bool) → ℂ) :
    highDegreeSquareFun m (fun x ↦ c * f x) = ‖c‖ * highDegreeSquareFun m f :=
  levelSquareSum_rpow_smul _ (fun _ hr ↦ by linarith [(Finset.mem_Icc.mp hr).1]) c f

/-- Invariance of `Papers.«arxiv-2609.12427».highDegreeSquareFun` under coordinate reindexing. -/
theorem highDegreeSquareFun_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (m : ℕ)
    (f : (ι' → Bool) → ℂ) :
    highDegreeSquareFun m (fun x : ι → Bool ↦ f (x ∘ e)) = highDegreeSquareFun m f := by
  simp_rw [highDegreeSquareFun_def, levelCoeffNorm_comp_equiv e]

/-- When $m \le 11$, the weighted square function $S_m(f)$ is bounded by the low-degree part
$H(f)$. -/
theorem weightedSquareFun_le_lowDegreeSquareFun {m : ℕ} (hm : m ≤ 11) (f : (ι → Bool) → ℂ) :
    weightedSquareFun m f ≤ lowDegreeSquareFun f := by
  rw [weightedSquareFun_def, lowDegreeSquareFun_def]
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) ?_ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hm)
    fun _ _ _ ↦ by positivity

/-- Head–tail decomposition $S_m(f) \le H(f) + T_m(f)$ splitting levels $1 \le r \le 11$ and
$12 \le r \le m$. -/
theorem weightedSquareFun_le_add_low_high (m : ℕ) (f : (ι → Bool) → ℂ) :
    weightedSquareFun m f ≤ lowDegreeSquareFun f + highDegreeSquareFun m f := by
  have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 11 ∪ Finset.Icc 12 m := fun r hr ↦ by
    rw [Finset.mem_Icc] at hr
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 11) (Finset.Icc 12 m) :=
    Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1 h2
      omega
  have hsum_le : weightedSquareFun m f ^ 2 ≤
      lowDegreeSquareFun f ^ 2 + highDegreeSquareFun m f ^ 2 := by
    rw [weightedSquareFun_sq, lowDegreeSquareFun_sq, highDegreeSquareFun_sq,
      ← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hsq : weightedSquareFun m f ^ 2 ≤
      (lowDegreeSquareFun f + highDegreeSquareFun m f) ^ 2 := by
    nlinarith [lowDegreeSquareFun_nonneg f, highDegreeSquareFun_nonneg m f]
  exact le_of_sq_le_sq hsq
    (add_nonneg (lowDegreeSquareFun_nonneg f) (highDegreeSquareFun_nonneg m f))

private lemma sum_filter_card_le_eq_empty_add_Icc (m : ℕ) (g : Finset ι → ℝ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ m), g S =
      g ∅ + ∑ r ∈ Finset.Icc 1 m,
        ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset ι), g S := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (fun S hS ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2))]
  have hfiber : ∀ r ∈ Finset.range (m + 1),
      ∑ S ∈ (Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ m)).filter
          (fun S : Finset ι ↦ S.card = r), g S =
        ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset ι), g S := fun r hr ↦ by
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hrm, h⟩⟩
  have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [Finset.sum_congr rfl hfiber, hrange, Finset.sum_insert (by simp),
    Finset.powersetCard_zero, Finset.sum_singleton]

private lemma lq_sum_le_mul_l2_sum {m : ℕ} (hm : 1 ≤ m) (a : ℕ → ℝ)
    (ha : ∀ r ∈ Finset.Icc 1 m, 0 ≤ a r) :
    (∑ r ∈ Finset.Icc 1 m, a r ^ bhExponent m) ^ (1 / bhExponent m) ≤
      (m : ℝ) ^ (1 / (2 * (m : ℝ))) *
        (∑ r ∈ Finset.Icc 1 m, a r ^ 2) ^ ((1 : ℝ) / 2) := by
  have hq : 0 < bhExponent m := bhExponent_pos hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hp : 1 ≤ 2 / bhExponent m := (one_le_div hq).mpr (bhExponent_le_two m)
  have hcard : (Finset.Icc 1 m).card = m := by simp
  have hw : ∑ _r ∈ Finset.Icc 1 m, (1 / (m : ℝ)) = 1 := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one_div_cancel hm_pos.ne']
  have hmean := Real.arith_mean_le_rpow_mean (Finset.Icc 1 m) (fun _ ↦ 1 / (m : ℝ))
    (fun r ↦ a r ^ bhExponent m) (fun _ _ ↦ by positivity) hw
    (fun r hr ↦ Real.rpow_nonneg (ha r hr) _) hp
  have hrhs_eq : (∑ r ∈ Finset.Icc 1 m,
        (1 / (m : ℝ)) * (a r ^ bhExponent m) ^ (2 / bhExponent m)) ^
        (1 / (2 / bhExponent m)) =
      ((1 / (m : ℝ)) * ∑ r ∈ Finset.Icc 1 m, a r ^ 2) ^ (bhExponent m / 2) := by
    have hinner : ∀ r ∈ Finset.Icc 1 m,
        (1 / (m : ℝ)) * (a r ^ bhExponent m) ^ (2 / bhExponent m) =
          (1 / (m : ℝ)) * a r ^ 2 := fun r hr ↦ by
      rw [← Real.rpow_mul (ha r hr), mul_div_cancel₀ 2 hq.ne', Real.rpow_two]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, one_div_div]
  have hsum_q : 0 ≤ ∑ r ∈ Finset.Icc 1 m, a r ^ bhExponent m :=
    Finset.sum_nonneg fun r hr ↦ Real.rpow_nonneg (ha r hr) _
  have hsum_2 : 0 ≤ ∑ r ∈ Finset.Icc 1 m, a r ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Finset.mul_sum, hrhs_eq] at hmean
  have hrpow := Real.rpow_le_rpow (mul_nonneg (by positivity) hsum_q) hmean
    (by positivity : 0 ≤ 1 / bhExponent m)
  have hlhs : ((1 / (m : ℝ)) * ∑ r ∈ Finset.Icc 1 m, a r ^ bhExponent m) ^ (1 / bhExponent m) =
      (1 / (m : ℝ)) ^ (1 / bhExponent m) *
        (∑ r ∈ Finset.Icc 1 m, a r ^ bhExponent m) ^ (1 / bhExponent m) :=
    Real.mul_rpow (by positivity) hsum_q
  have hrhs : (((1 / (m : ℝ)) * ∑ r ∈ Finset.Icc 1 m, a r ^ 2) ^ (bhExponent m / 2)) ^
        (1 / bhExponent m) =
      (1 / (m : ℝ)) ^ ((1 : ℝ) / 2) *
        (∑ r ∈ Finset.Icc 1 m, a r ^ 2) ^ ((1 : ℝ) / 2) := by
    have hbase : 0 ≤ (1 / (m : ℝ)) * ∑ r ∈ Finset.Icc 1 m, a r ^ 2 :=
      mul_nonneg (by positivity) hsum_2
    rw [← Real.rpow_mul hbase,
      show (bhExponent m / 2) * (1 / bhExponent m) = (1 : ℝ) / 2 by field_simp [hq.ne'],
      Real.mul_rpow (by positivity) hsum_2]
  rw [hlhs, hrhs] at hrpow
  have hmul := mul_le_mul_of_nonneg_left hrpow
    (Real.rpow_nonneg hm_pos.le (1 / bhExponent m))
  have hcancel : (m : ℝ) ^ (1 / bhExponent m) * (1 / (m : ℝ)) ^ (1 / bhExponent m) = 1 := by
    rw [← Real.mul_rpow hm_pos.le (by positivity), mul_one_div_cancel hm_pos.ne',
      Real.one_rpow]
  have hexp : (m : ℝ) ^ (1 / bhExponent m) * (1 / (m : ℝ)) ^ ((1 : ℝ) / 2) =
      (m : ℝ) ^ (1 / (2 * (m : ℝ))) := by
    rw [Real.div_rpow zero_le_one hm_pos.le, Real.one_rpow, ← div_eq_mul_one_div,
      ← Real.rpow_sub hm_pos, one_div_bhExponent_eq_add hm]
    congr 1
    ring
  calc
    (∑ r ∈ Finset.Icc 1 m, a r ^ bhExponent m) ^ (1 / bhExponent m)
      = ((m : ℝ) ^ (1 / bhExponent m) * (1 / (m : ℝ)) ^ (1 / bhExponent m)) *
          (∑ r ∈ Finset.Icc 1 m, a r ^ bhExponent m) ^ (1 / bhExponent m) := by
        rw [hcancel, one_mul]
    _ = (m : ℝ) ^ (1 / bhExponent m) * ((1 / (m : ℝ)) ^ (1 / bhExponent m) *
          (∑ r ∈ Finset.Icc 1 m, a r ^ bhExponent m) ^ (1 / bhExponent m)) := by ring
    _ ≤ (m : ℝ) ^ (1 / bhExponent m) * ((1 / (m : ℝ)) ^ ((1 : ℝ) / 2) *
          (∑ r ∈ Finset.Icc 1 m, a r ^ 2) ^ ((1 : ℝ) / 2)) := hmul
    _ = ((m : ℝ) ^ (1 / bhExponent m) * (1 / (m : ℝ)) ^ ((1 : ℝ) / 2)) *
          (∑ r ∈ Finset.Icc 1 m, a r ^ 2) ^ ((1 : ℝ) / 2) := by ring
    _ = (m : ℝ) ^ (1 / (2 * (m : ℝ))) *
          (∑ r ∈ Finset.Icc 1 m, a r ^ 2) ^ ((1 : ℝ) / 2) := by rw [hexp]

/-- Reduction inequality bounding the degree-$\le m$ Bohnenblust–Hille coefficient norm by
$\|f\|_\infty + m^{5 + 1/(2m)}\,S_m(f)$ for every $m \ge 1$. -/
theorem bhCoeffNorm_le_norm_add_weightedSquareFun {m : ℕ} (hm : 1 ≤ m)
    (f : (ι → Bool) → ℂ) :
    bhCoeffNorm m f ≤
      ‖f‖ + (m : ℝ) ^ ((5 : ℝ) + 1 / (2 * (m : ℝ))) * weightedSquareFun m f := by
  have hqm : 0 < bhExponent m := bhExponent_pos hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have h1qm_le : 1 / bhExponent m ≤ 1 :=
    (div_le_one hqm).mpr (one_le_bhExponent hm)
  have hsplit := sum_filter_card_le_eq_empty_add_Icc m
    (fun S : Finset ι ↦ ‖fourierCoeffC f S‖ ^ bhExponent m)
  have h0_le : ‖fourierCoeffC f ∅‖ ≤ ‖f‖ := by
    rw [fourierCoeffC_empty]
    exact (norm_cubeExpectC_le f).trans
      ((cubeExpect_mono fun x ↦ norm_le_pi_norm f x).trans_eq (cubeExpect_const ‖f‖))
  have hlvl : ∀ r ∈ Finset.Icc 1 m,
      ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset ι),
        ‖fourierCoeffC f S‖ ^ bhExponent m ≤ levelCoeffNorm r f ^ bhExponent m := by
    intro r hr
    obtain ⟨hr1, hrm⟩ := Finset.mem_Icc.mp hr
    rw [levelCoeffNorm_def]
    exact sum_rpow_le_of_le _ (fun S ↦ ‖fourierCoeffC f S‖) (fun _ _ ↦ norm_nonneg _)
      (bhExponent_pos hr1) (bhExponent_mono hrm)
  have hstep1 : bhCoeffNorm m f ≤
      ‖f‖ + (∑ r ∈ Finset.Icc 1 m, levelCoeffNorm r f ^ bhExponent m) ^
        (1 / bhExponent m) := by
    rw [bhCoeffNorm_def, hsplit]
    have ha : 0 ≤ ‖fourierCoeffC f ∅‖ ^ bhExponent m :=
      Real.rpow_nonneg (norm_nonneg _) _
    have hb : 0 ≤ ∑ r ∈ Finset.Icc 1 m,
        ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset ι),
          ‖fourierCoeffC f S‖ ^ bhExponent m :=
      Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hsubadd := Real.rpow_add_le_add_rpow ha hb (by positivity) h1qm_le
    have ha_eq : (‖fourierCoeffC f ∅‖ ^ bhExponent m) ^ (1 / bhExponent m) =
        ‖fourierCoeffC f ∅‖ := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hqm.ne', Real.rpow_one]
    have hb_le : (∑ r ∈ Finset.Icc 1 m,
          ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset ι),
            ‖fourierCoeffC f S‖ ^ bhExponent m) ^ (1 / bhExponent m) ≤
        (∑ r ∈ Finset.Icc 1 m, levelCoeffNorm r f ^ bhExponent m) ^ (1 / bhExponent m) :=
      Real.rpow_le_rpow hb (Finset.sum_le_sum hlvl) (by positivity)
    linarith [hsubadd, ha_eq, h0_le, hb_le]
  have hstep2 := lq_sum_le_mul_l2_sum hm (fun r ↦ levelCoeffNorm r f)
    (fun r _ ↦ levelCoeffNorm_nonneg r f)
  have hstep3 : (∑ r ∈ Finset.Icc 1 m, levelCoeffNorm r f ^ 2) ^ ((1 : ℝ) / 2) ≤
      (m : ℝ) ^ (5 : ℝ) * weightedSquareFun m f := by
    have hweight : ∑ r ∈ Finset.Icc 1 m, levelCoeffNorm r f ^ 2 ≤
        (m : ℝ) ^ 10 * ∑ r ∈ Finset.Icc 1 m, levelCoeffNorm r f ^ 2 / (r : ℝ) ^ 10 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      obtain ⟨hr1, hrm⟩ := Finset.mem_Icc.mp hr
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
      have hr10_le : (r : ℝ) ^ 10 ≤ (m : ℝ) ^ 10 :=
        pow_le_pow_left₀ hr_pos.le (Nat.cast_le.mpr hrm) 10
      calc
        levelCoeffNorm r f ^ 2
          = (r : ℝ) ^ 10 * (levelCoeffNorm r f ^ 2 / (r : ℝ) ^ 10) := by
            field_simp [hr_pos.ne']
        _ ≤ (m : ℝ) ^ 10 * (levelCoeffNorm r f ^ 2 / (r : ℝ) ^ 10) :=
            mul_le_mul_of_nonneg_right hr10_le (by positivity)
    have hrpow := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hweight
      (by positivity : 0 ≤ (1 : ℝ) / 2)
    have hm5 : ((m : ℝ) ^ 10) ^ ((1 : ℝ) / 2) = (m : ℝ) ^ (5 : ℝ) := by
      rw [← Real.rpow_natCast (m : ℝ) 10, ← Real.rpow_mul hm_pos.le]
      norm_num
    rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity), hm5,
      ← weightedSquareFun_def] at hrpow
    exact hrpow
  have hcomb : (m : ℝ) ^ (1 / (2 * (m : ℝ))) * ((m : ℝ) ^ (5 : ℝ) * weightedSquareFun m f) =
      (m : ℝ) ^ ((5 : ℝ) + 1 / (2 * (m : ℝ))) * weightedSquareFun m f := by
    rw [← mul_assoc, ← Real.rpow_add hm_pos, add_comm]
  calc
    bhCoeffNorm m f
      ≤ ‖f‖ + (∑ r ∈ Finset.Icc 1 m, levelCoeffNorm r f ^ bhExponent m) ^
          (1 / bhExponent m) := hstep1
    _ ≤ ‖f‖ + (m : ℝ) ^ (1 / (2 * (m : ℝ))) *
          (∑ r ∈ Finset.Icc 1 m, levelCoeffNorm r f ^ 2) ^ ((1 : ℝ) / 2) := by
        linarith
    _ ≤ ‖f‖ + (m : ℝ) ^ (1 / (2 * (m : ℝ))) * ((m : ℝ) ^ (5 : ℝ) * weightedSquareFun m f) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hstep3 (by positivity))
    _ = ‖f‖ + (m : ℝ) ^ ((5 : ℝ) + 1 / (2 * (m : ℝ))) * weightedSquareFun m f := by
        rw [hcomb]

end WeightedSquareFun

section NatRpowBound

private lemma nat_le_four_pow (m : ℕ) : m ≤ 4 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
    rw [pow_succ]
    omega

/-- Elementary bound $m^{1/(2m)} \le 2$ for every positive integer $m \ge 1$. -/
theorem nat_rpow_one_div_two_mul_le_two {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ (1 / (2 * (m : ℝ))) ≤ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hle : (m : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
    calc
      (m : ℝ) ≤ ((4 ^ m : ℕ) : ℝ) := Nat.cast_le.mpr (nat_le_four_pow m)
      _ = ((2 : ℝ) ^ 2) ^ m := by push_cast; norm_num
      _ = (2 : ℝ) ^ (2 * m) := (pow_mul (2 : ℝ) 2 m).symm
  have hrpow := Real.rpow_le_rpow hm_pos.le hle
    (by positivity : 0 ≤ 1 / (2 * (m : ℝ)))
  have hrhs : ((2 : ℝ) ^ (2 * m)) ^ (1 / (2 * (m : ℝ))) = 2 := by
    rw [← Real.rpow_natCast (2 : ℝ) (2 * m), ← Real.rpow_mul zero_le_two,
      Nat.cast_mul, Nat.cast_ofNat, mul_one_div_cancel (by positivity), Real.rpow_one]
  rwa [hrhs] at hrpow

end NatRpowBound

end Papers.arxiv_2609_12427
