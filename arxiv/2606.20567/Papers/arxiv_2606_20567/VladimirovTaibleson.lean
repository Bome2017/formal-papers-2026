module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra V. Antoniouk, Anatoly N.
   Kochubei, "Monotonicity Property of Non-Archimedean Heat Equation", arXiv:2606.20567,
   https://arxiv.org/abs/2606.20567. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LocalField.FourierPlancherel
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Ultrametric Balls, Vladimirov--Taibleson Operators, and Dirichlet Splitting

This module formalizes the foundational non-Archimedean differential operators from Sections 1
and 3 of Antoniouk--Kochubei (`arXiv:2606.20567v3`) over an arbitrary non-Archimedean local
field $K$ with residue cardinality $q = \lvert \kappa_K \rvert$, normalized absolute value
$\lvert \cdot \rvert_K$, and normalized additive Haar measure $\mu_K$ (`TauCeti.localAddHaar K`).

## Main declarations

* `Papers.«arxiv-2606.20567».residueCard`: the residue field cardinality
  $q = \lvert \kappa_K \rvert \ge 2$.
* `Papers.«arxiv-2606.20567».supAbsNorm`: the supremum ultrametric norm
  $\|x\|_{K^n} = \max_{1 \le j \le n} \lvert x_j \rvert_K$ on $K^n$ (`Fin n → K`), together with
  homogeneity, the ultrametric triangle inequality, and strict ultrametric equality.
* `Papers.«arxiv-2606.20567».ultrametricBall`, `Papers.«arxiv-2606.20567».prodLocalAddHaar`:
  the ultrametric ball $\Omega = \{x \in K^n \mid \|x\|_{K^n} \le q^N\}$, its identification with
  `TauCeti.localLatticeBox K n (-N)` and `TauCeti.valuationBall K (-N)` for $n = 1$, and the
  product Haar measure $\mu_K^{\otimes n}$ on $K^n$.
* `Papers.«arxiv-2606.20567».vtConst`, `Papers.«arxiv-2606.20567».dirichletExtend`,
  `Papers.«arxiv-2606.20567».vladimirovTaibleson`: the Vladimirov--Taibleson normalizing constant
  $c_{n,\alpha} = (q^\alpha - 1)/(1 - q^{-\alpha - n}) > 0$, zero-extension outside $\Omega$, and
  the fractional differentiation operator $D^{\alpha, n}$ on $K^n$.
* `Papers.«arxiv-2606.20567».localVladimirovTaibleson`,
  `Papers.«arxiv-2606.20567».dirichletBoundaryEigenvalue`,
  `Papers.«arxiv-2606.20567».vtConst_mul_setIntegral_compl_valuationBall`,
  `Papers.«arxiv-2606.20567».vladimirovTaibleson_one_eq_local_add_boundary`: the one-dimensional
  regional/local operator $\Delta_\Omega^\alpha$, the boundary eigenvalue
  $\lambda_N^{(\alpha)} = \frac{q-1}{q(1 - q^{-\alpha-1})} q^{-\alpha N} > 0$, exact spherical
  shell summation on $\Omega^c$, and the Dirichlet splitting identity
  $D^{\alpha, 1} u(x) = \Delta_\Omega^\alpha u(x) + \lambda_N^{(\alpha)} u(x)$.

## Source correspondence

* Section 1 (`monotone-4.tex`, Equation (1)):
  `supAbsNorm`, `ultrametricBall`, `vtConst`, `dirichletExtend`, `vladimirovTaibleson`.
* Section 3 (`monotone-4.tex`, Equations (4)--(5)):
  `localVladimirovTaibleson`, `dirichletBoundaryEigenvalue`,
  `vtConst_mul_setIntegral_compl_valuationBall`,
  `vladimirovTaibleson_one_eq_local_add_boundary`.
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNRat NNReal Pointwise WithZero

namespace Papers.arxiv_2606_20567

/-! ### Residue Cardinality and Ultrametric Norm on $K^n$ -/

section UltrametricNorm

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The residue field cardinality $q = \lvert \kappa_K \rvert$ of a non-Archimedean local
field $K$. -/
noncomputable def residueCard : ℕ := Nat.card 𝓀[K]

/-- Defining formula for `residueCard`. -/
theorem residueCard_def : residueCard K = Nat.card 𝓀[K] := rfl

/-- The residue field of a non-Archimedean local field has at least $2$ elements. -/
theorem two_le_residueCard : 2 ≤ residueCard K :=
  Nat.succ_le_of_lt (Finite.one_lt_card : 1 < Nat.card 𝓀[K])

/-- The residue field cardinality satisfies $1 < (q : \mathbb{R})$. -/
theorem one_lt_residueCard_real : (1 : ℝ) < (residueCard K : ℝ) := by
  exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])

/-- The supremum ultrametric norm $\|x\|_{K^n} = \max_{1 \le j \le n} \lvert x_j \rvert_K$ on
$K^n = (\mathrm{Fin}\,n \to K)$ (with $\|0\|_{K^0} = 0$ for $n = 0$). -/
noncomputable def supAbsNorm (n : ℕ) (x : Fin n → K) : ℝ :=
  ((Finset.univ.sup fun j : Fin n ↦ TauCeti.normalizedAbsoluteValue K (x j) : ℚ≥0) : ℝ)

/-- Defining formula for `supAbsNorm`. -/
theorem supAbsNorm_def (n : ℕ) (x : Fin n → K) :
    supAbsNorm K n x =
      ((Finset.univ.sup fun j : Fin n ↦ TauCeti.normalizedAbsoluteValue K (x j) : ℚ≥0) : ℝ) := rfl

variable {K}

/-- Nonnegativity of `supAbsNorm`. -/
theorem supAbsNorm_nonneg (n : ℕ) (x : Fin n → K) : 0 ≤ supAbsNorm K n x :=
  NNRat.cast_nonneg _

/-- The supremum ultrametric norm of $0 \in K^n$ is $0$. -/
@[simp, grind =]
theorem supAbsNorm_zero (n : ℕ) : supAbsNorm K n 0 = 0 := by
  simp [supAbsNorm]

/-- In dimension $n = 1$, $\|x\|_{K^1} = \lvert x_0 \rvert_K$. -/
@[simp, grind =]
theorem supAbsNorm_one (x : Fin 1 → K) :
    supAbsNorm K 1 x = (TauCeti.normalizedAbsoluteValue K (x 0) : ℝ) := by
  simp [supAbsNorm]

/-- Each coordinate's normalized absolute value is bounded above by `supAbsNorm`. -/
theorem apply_le_supAbsNorm (n : ℕ) (x : Fin n → K) (j : Fin n) :
    (TauCeti.normalizedAbsoluteValue K (x j) : ℝ) ≤ supAbsNorm K n x :=
  NNRat.cast_le.mpr
    (Finset.le_sup (f := fun i : Fin n ↦ TauCeti.normalizedAbsoluteValue K (x i))
      (Finset.mem_univ j))

/-- Characterization of `supAbsNorm K n x ≤ r` for nonnegative $r \in \mathbb{R}$. -/
theorem supAbsNorm_le_iff {n : ℕ} {x : Fin n → K} {r : ℝ} (hr : 0 ≤ r) :
    supAbsNorm K n x ≤ r ↔ ∀ j : Fin n, (TauCeti.normalizedAbsoluteValue K (x j) : ℝ) ≤ r := by
  refine ⟨fun h j ↦ (apply_le_supAbsNorm n x j).trans h, fun h ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · rw [supAbsNorm_def]
    simpa using hr
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ hne
      (fun i : Fin n ↦ TauCeti.normalizedAbsoluteValue K (x i))
    rw [supAbsNorm_def, hj]
    exact h j

/-- The supremum ultrametric norm vanishes if and only if $x = 0$. -/
@[simp, grind =]
theorem supAbsNorm_eq_zero_iff (n : ℕ) (x : Fin n → K) :
    supAbsNorm K n x = 0 ↔ x = 0 := by
  rw [le_antisymm_iff, and_iff_left (supAbsNorm_nonneg n x), supAbsNorm_le_iff le_rfl]
  simp [funext_iff]

/-- Positivity of `supAbsNorm` is equivalent to $x \ne 0$. -/
theorem supAbsNorm_pos_iff (n : ℕ) (x : Fin n → K) :
    0 < supAbsNorm K n x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (supAbsNorm_nonneg n x), ne_comm, ne_eq,
    supAbsNorm_eq_zero_iff]

private lemma normalizedAbsoluteValue_neg (z : K) :
    TauCeti.normalizedAbsoluteValue K (-z) = TauCeti.normalizedAbsoluteValue K z := by
  have hm1 : TauCeti.normalizedAbsoluteValue K (-1) = 1 := by
    have hsq : TauCeti.normalizedAbsoluteValue K (-1) ^ 2 = 1 ^ 2 := by
      rw [← map_pow, neg_one_sq, map_one, one_pow]
    exact (pow_left_inj₀ zero_le zero_le_one (by norm_num)).mp hsq
  rw [← neg_one_mul, map_mul, hm1, one_mul]

/-- Negation invariance of `supAbsNorm`. -/
@[simp, grind =]
theorem supAbsNorm_neg (n : ℕ) (x : Fin n → K) :
    supAbsNorm K n (-x) = supAbsNorm K n x := by
  simp only [supAbsNorm, Pi.neg_apply]
  congr 2
  ext j
  exact_mod_cast normalizedAbsoluteValue_neg (x j)

/-- Scalar homogeneity $\|a \cdot x\|_{K^n} = \lvert a \rvert_K \|x\|_{K^n}$. -/
theorem supAbsNorm_smul (n : ℕ) (a : K) (x : Fin n → K) :
    supAbsNorm K n (a • x) = (TauCeti.normalizedAbsoluteValue K a : ℝ) * supAbsNorm K n x := by
  apply le_antisymm
  · refine (supAbsNorm_le_iff (mul_nonneg (NNRat.cast_nonneg _) (supAbsNorm_nonneg n x))).mpr
      fun j ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, NNRat.cast_mul]
    exact mul_le_mul_of_nonneg_left (apply_le_supAbsNorm n x j) (NNRat.cast_nonneg _)
  · rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have ha_pos : (0 : ℝ) < (TauCeti.normalizedAbsoluteValue K a : ℝ) := by
        exact_mod_cast (TauCeti.normalizedAbsoluteValue K).pos ha
      rw [← le_div_iff₀' ha_pos]
      refine (supAbsNorm_le_iff (div_nonneg (supAbsNorm_nonneg n (a • x)) ha_pos.le)).mpr fun j ↦ ?_
      rw [le_div_iff₀' ha_pos]
      have hj := apply_le_supAbsNorm n (a • x) j
      simpa only [Pi.smul_apply, smul_eq_mul, map_mul, NNRat.cast_mul] using hj

/-- Ultrametric triangle inequality $\|x + y\|_{K^n} \le \max(\|x\|_{K^n}, \|y\|_{K^n})$. -/
theorem supAbsNorm_add_le (n : ℕ) (x y : Fin n → K) :
    supAbsNorm K n (x + y) ≤ max (supAbsNorm K n x) (supAbsNorm K n y) := by
  refine (supAbsNorm_le_iff (le_max_of_le_left (supAbsNorm_nonneg n x))).mpr fun j ↦ ?_
  have hj : (TauCeti.normalizedAbsoluteValue K (x j + y j) : ℝ) ≤
      max (TauCeti.normalizedAbsoluteValue K (x j) : ℝ)
        (TauCeti.normalizedAbsoluteValue K (y j) : ℝ) := by
    exact_mod_cast TauCeti.isNonarchimedean_normalizedAbsoluteValue (x j) (y j)
  exact hj.trans (max_le_max (apply_le_supAbsNorm n x j) (apply_le_supAbsNorm n y j))

/-- Ultrametric difference inequality $\|x - y\|_{K^n} \le \max(\|x\|_{K^n}, \|y\|_{K^n})$. -/
theorem supAbsNorm_sub_le (n : ℕ) (x y : Fin n → K) :
    supAbsNorm K n (x - y) ≤ max (supAbsNorm K n x) (supAbsNorm K n y) := by
  rw [sub_eq_add_neg, ← supAbsNorm_neg n y]
  exact supAbsNorm_add_le n x (-y)

/-- Strict ultrametric equality: if $\|y\|_{K^n} < \|x\|_{K^n}$, then
$\|x + y\|_{K^n} = \|x\|_{K^n}$. -/
theorem supAbsNorm_add_eq_left_of_lt {n : ℕ} {x y : Fin n → K}
    (h : supAbsNorm K n y < supAbsNorm K n x) :
    supAbsNorm K n (x + y) = supAbsNorm K n x := by
  apply le_antisymm
  · exact (supAbsNorm_add_le n x y).trans (max_le le_rfl h.le)
  · by_contra hlt
    push Not at hlt
    have hx : supAbsNorm K n x ≤ max (supAbsNorm K n (x + y)) (supAbsNorm K n (-y)) := by
      simpa using supAbsNorm_add_le n (x + y) (-y)
    rw [supAbsNorm_neg] at hx
    exact not_le_of_gt (max_lt hlt h) hx

/-- Strict ultrametric equality for differences: if $\|y\|_{K^n} < \|x\|_{K^n}$, then
$\|x - y\|_{K^n} = \|x\|_{K^n}$. -/
theorem supAbsNorm_sub_eq_left_of_lt {n : ℕ} {x y : Fin n → K}
    (h : supAbsNorm K n y < supAbsNorm K n x) :
    supAbsNorm K n (x - y) = supAbsNorm K n x := by
  rw [sub_eq_add_neg]
  exact supAbsNorm_add_eq_left_of_lt (by simpa using h)

/-- Strict ultrametric equality for differences: if $\|x\|_{K^n} < \|y\|_{K^n}$, then
$\|x - y\|_{K^n} = \|y\|_{K^n}$. -/
theorem supAbsNorm_sub_eq_right_of_lt {n : ℕ} {x y : Fin n → K}
    (h : supAbsNorm K n x < supAbsNorm K n y) :
    supAbsNorm K n (x - y) = supAbsNorm K n y := by
  rw [← supAbsNorm_neg, neg_sub]
  exact supAbsNorm_sub_eq_left_of_lt h

end UltrametricNorm

/-! ### Ultrametric Balls and Product Haar Measure on $K^n$ -/

section UltrametricBalls

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The ultrametric ball $\Omega = \{x \in K^n \mid \|x\|_{K^n} \le q^N\}$ of radius $q^N$. -/
def ultrametricBall (n : ℕ) (N : ℤ) : Set (Fin n → K) :=
  {x : Fin n → K | supAbsNorm K n x ≤ (Nat.card 𝓀[K] : ℝ) ^ N}

/-- Defining formula for `ultrametricBall`. -/
theorem ultrametricBall_def (n : ℕ) (N : ℤ) :
    ultrametricBall K n N = {x : Fin n → K | supAbsNorm K n x ≤ (Nat.card 𝓀[K] : ℝ) ^ N} := rfl

/-- Membership characterization of `ultrametricBall`. -/
@[simp, grind =]
theorem mem_ultrametricBall_iff {n : ℕ} {N : ℤ} {x : Fin n → K} :
    x ∈ ultrametricBall K n N ↔ supAbsNorm K n x ≤ (Nat.card 𝓀[K] : ℝ) ^ N := Iff.rfl

/-- The ultrametric ball $\Omega = \{x \in K^n \mid \|x\|_{K^n} \le q^N\}$ coincides with the
fractional coordinate lattice `TauCeti.localLatticeBox K n (-N)`. -/
theorem ultrametricBall_eq_localLatticeBox (n : ℕ) (N : ℤ) :
    ultrametricBall K n N = (TauCeti.localLatticeBox K n (-N) : Set (Fin n → K)) := by
  ext x
  have hpow_nonneg : (0 : ℝ) ≤ (Nat.card 𝓀[K] : ℝ) ^ N := zpow_nonneg (Nat.cast_nonneg _) N
  rw [mem_ultrametricBall_iff, SetLike.mem_coe, TauCeti.mem_localLatticeBox_iff,
    supAbsNorm_le_iff hpow_nonneg]
  refine forall_congr' fun j ↦ ?_
  rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_neg]
  have hcast : (((Nat.card 𝓀[K] : ℚ≥0) ^ N : ℚ≥0) : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ N := by
    rw [NNRat.cast_zpow, NNRat.cast_natCast]
  rw [← hcast, NNRat.cast_le]

/-- In dimension $n = 1$, $x \in \Omega$ if and only if $x_0 \in B_K(-N)$. -/
theorem mem_ultrametricBall_one_iff {N : ℤ} {x : Fin 1 → K} :
    x ∈ ultrametricBall K 1 N ↔ x 0 ∈ TauCeti.valuationBall K (-N) := by
  rw [ultrametricBall_eq_localLatticeBox, SetLike.mem_coe, TauCeti.mem_localLatticeBox_iff]
  exact ⟨fun h ↦ h 0, fun h j ↦ Subsingleton.elim j 0 ▸ h⟩

/-- Every ultrametric ball `ultrametricBall K n N` is open in $K^n$. -/
theorem isOpen_ultrametricBall (n : ℕ) (N : ℤ) : IsOpen (ultrametricBall K n N) := by
  rw [ultrametricBall_eq_localLatticeBox]
  exact TauCeti.isOpen_localLatticeBox n (-N)

/-- Every ultrametric ball `ultrametricBall K n N` is compact in $K^n$. -/
theorem isCompact_ultrametricBall (n : ℕ) (N : ℤ) : IsCompact (ultrametricBall K n N) := by
  rw [ultrametricBall_eq_localLatticeBox]
  exact TauCeti.isCompact_localLatticeBox n (-N)

/-- Product normalized additive Haar measure $\mu_K^{\otimes n}$ on
$K^n = (\mathrm{Fin}\,n \to K)$. -/
noncomputable def prodLocalAddHaar [MeasurableSpace K] [BorelSpace K] (n : ℕ) :
    Measure (Fin n → K) :=
  Measure.pi (fun _ : Fin n ↦ TauCeti.localAddHaar K)

/-- Defining formula for `prodLocalAddHaar`. -/
theorem prodLocalAddHaar_def [MeasurableSpace K] [BorelSpace K] (n : ℕ) :
    prodLocalAddHaar K n = Measure.pi (fun _ : Fin n ↦ TauCeti.localAddHaar K) := rfl

end UltrametricBalls

/-! ### Vladimirov--Taibleson Constant and Operator $D^{\alpha, n}$ -/

section VladimirovTaiblesonOperator

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The Vladimirov--Taibleson normalizing constant
$c_{n,\alpha} = \dfrac{q^\alpha - 1}{1 - q^{-\alpha - n}}$. -/
noncomputable def vtConst (n : ℕ) (α : ℝ) : ℝ :=
  ((Nat.card 𝓀[K] : ℝ) ^ α - 1) / (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - (n : ℝ)))

/-- Defining formula for `vtConst`. -/
theorem vtConst_def (n : ℕ) (α : ℝ) :
    vtConst K n α =
      ((Nat.card 𝓀[K] : ℝ) ^ α - 1) / (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - (n : ℝ))) := rfl

/-- Positivity of $c_{n,\alpha}$ for $n \ge 1$ and $\alpha > 0$. -/
theorem vtConst_pos {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) : 0 < vtConst K n α := by
  have hq : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := one_lt_residueCard_real K
  have hnum : 0 < (Nat.card 𝓀[K] : ℝ) ^ α - 1 :=
    sub_pos.mpr (Real.one_lt_rpow hq hα)
  have hexp : -α - (n : ℝ) < 0 := by
    have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hden : 0 < 1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - (n : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq hexp)
  exact div_pos hnum hden

/-- Homogeneous nonlocal Dirichlet zero-extension of $u : K^n \to \mathbb{C}$ outside the
ultrametric ball $\Omega = \{x \in K^n \mid \|x\|_{K^n} \le q^N\}$. -/
noncomputable def dirichletExtend (n : ℕ) (N : ℤ) (u : (Fin n → K) → ℂ) : (Fin n → K) → ℂ :=
  (ultrametricBall K n N).indicator u

/-- Defining formula for `dirichletExtend`. -/
theorem dirichletExtend_def (n : ℕ) (N : ℤ) (u : (Fin n → K) → ℂ) :
    dirichletExtend K n N u = (ultrametricBall K n N).indicator u := rfl

/-- The Vladimirov--Taibleson fractional differentiation operator of order $\alpha > 0$ on $K^n$
with homogeneous Dirichlet condition outside $\Omega = \{x \in K^n \mid \|x\|_{K^n} \le q^N\}$:
$$(D^{\alpha, n} u)(x) = c_{n,\alpha} \int_{K^n}
  \frac{\tilde{u}(x) - \tilde{u}(y)}{\|x - y\|_{K^n}^{n + \alpha}}\,dy.$$ -/
noncomputable def vladimirovTaibleson [MeasurableSpace K] [BorelSpace K]
    (n : ℕ) (N : ℤ) (α : ℝ) (u : (Fin n → K) → ℂ) (x : Fin n → K) : ℂ :=
  (vtConst K n α : ℂ) * ∫ y : Fin n → K,
    ((dirichletExtend K n N u x - dirichletExtend K n N u y) /
      ((supAbsNorm K n (x - y) : ℂ) ^ ((n : ℂ) + (α : ℂ)))) ∂(prodLocalAddHaar K n)

/-- Defining formula for `vladimirovTaibleson`. -/
theorem vladimirovTaibleson_def [MeasurableSpace K] [BorelSpace K]
    (n : ℕ) (N : ℤ) (α : ℝ) (u : (Fin n → K) → ℂ) (x : Fin n → K) :
    vladimirovTaibleson K n N α u x =
      (vtConst K n α : ℂ) * ∫ y : Fin n → K,
        ((dirichletExtend K n N u x - dirichletExtend K n N u y) /
          ((supAbsNorm K n (x - y) : ℂ) ^ ((n : ℂ) + (α : ℂ)))) ∂(prodLocalAddHaar K n) := rfl

end VladimirovTaiblesonOperator

/-! ### 1D Regional Operator $\Delta_\Omega^\alpha$, Boundary Eigenvalue, and Dirichlet Splitting -/

section RegionalOperatorAndSplitting

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The one-dimensional regional/local Vladimirov--Taibleson operator on
$\Omega = B_K(-N) = \{x \in K \mid \lvert x \rvert_K \le q^N\}$:
$$(\Delta_\Omega^\alpha u)(x) = c_{1,\alpha} \int_\Omega
  \frac{u(x) - u(y)}{\lvert x - y \rvert_K^{\alpha + 1}}\,dy.$$ -/
noncomputable def localVladimirovTaibleson [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) (α : ℝ) (u : K → ℂ) (x : K) : ℂ :=
  (vtConst K 1 α : ℂ) * ∫ y in TauCeti.valuationBall K (-N),
    ((u x - u y) /
      ((TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) ^ ((α : ℂ) + 1)))
    ∂(TauCeti.localAddHaar K)

/-- Defining formula for `localVladimirovTaibleson`. -/
theorem localVladimirovTaibleson_def [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) (α : ℝ) (u : K → ℂ) (x : K) :
    localVladimirovTaibleson K N α u x =
      (vtConst K 1 α : ℂ) * ∫ y in TauCeti.valuationBall K (-N),
        ((u x - u y) /
          ((TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) ^ ((α : ℂ) + 1)))
        ∂(TauCeti.localAddHaar K) := rfl

/-- The boundary eigenvalue $\lambda_N^{(\alpha)} =
\dfrac{q - 1}{q(1 - q^{-\alpha - 1})} q^{-\alpha N}$ arising from restricting $D^{\alpha, 1}$
to $\Omega = B_K(-N)$. -/
noncomputable def dirichletBoundaryEigenvalue (N : ℤ) (α : ℝ) : ℝ :=
  ((Nat.card 𝓀[K] : ℝ) - 1) /
    ((Nat.card 𝓀[K] : ℝ) * (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - 1))) *
    (Nat.card 𝓀[K] : ℝ) ^ (-α * (N : ℝ))

/-- Defining formula for `dirichletBoundaryEigenvalue`. -/
theorem dirichletBoundaryEigenvalue_def (N : ℤ) (α : ℝ) :
    dirichletBoundaryEigenvalue K N α =
      ((Nat.card 𝓀[K] : ℝ) - 1) /
        ((Nat.card 𝓀[K] : ℝ) * (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - 1))) *
        (Nat.card 𝓀[K] : ℝ) ^ (-α * (N : ℝ)) := rfl

/-- Positivity of $\lambda_N^{(\alpha)}$ for all $\alpha > 0$ and $N \in \mathbb{Z}$. -/
theorem dirichletBoundaryEigenvalue_pos (N : ℤ) {α : ℝ} (hα : 0 < α) :
    0 < dirichletBoundaryEigenvalue K N α := by
  have hq : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := one_lt_residueCard_real K
  have hq_pos : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := zero_lt_one.trans hq
  have hnum : 0 < (Nat.card 𝓀[K] : ℝ) - 1 := sub_pos.mpr hq
  have hden : 0 < 1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - 1) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith))
  have hpow : 0 < (Nat.card 𝓀[K] : ℝ) ^ (-α * (N : ℝ)) :=
    Real.rpow_pos_of_pos hq_pos _
  exact mul_pos (div_pos hnum (mul_pos hq_pos hden)) hpow

private lemma compl_valuationBall_eq_iUnion_valuationSphere (N : ℤ) :
    (TauCeti.valuationBall K (-N))ᶜ =
      ⋃ k : ℕ, TauCeti.valuationSphere K (-N - 1 - (k : ℤ)) := by
  ext y
  rcases eq_or_ne y 0 with rfl | hy
  · simp only [mem_compl_iff, TauCeti.zero_mem_valuationBall, not_true_eq_false, mem_iUnion,
      TauCeti.zero_notMem_valuationSphere, exists_false]
  · simp only [mem_compl_iff, TauCeti.mem_valuationBall_iff, mem_iUnion,
      TauCeti.mem_valuationSphere_iff]
    have hval : TauCeti.normalizedValuationWithZero K y =
        WithZero.exp (TauCeti.normalizedValuation K (Units.mk0 y hy)).toAdd := by
      have h := TauCeti.normalizedValuationWithZero_coe (Units.mk0 y hy)
      rw [Units.val_mk0] at h
      rw [h, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]
    simp only [hy, false_or, hval, WithZero.exp_le_exp, WithZero.exp_inj]
    set v : ℤ := (TauCeti.normalizedValuation K (Units.mk0 y hy)).toAdd
    refine ⟨fun hnot ↦ ?_, fun ⟨k, hk⟩ ↦ by omega⟩
    refine ⟨(-N - 1 - v).toNat, ?_⟩
    have hnonneg : 0 ≤ -N - 1 - v := by omega
    have hcast : ((-N - 1 - v).toNat : ℤ) = -N - 1 - v := Int.toNat_of_nonneg hnonneg
    omega

private lemma measurableSet_valuationSphere_local (n : ℤ) [MeasurableSpace K] [BorelSpace K] :
    MeasurableSet (TauCeti.valuationSphere K n) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  have hopen_ball (m : ℤ) : IsOpen (TauCeti.valuationBall K m) := by
    rw [TauCeti.valuationBall_eq_smul_integer hϖ m]
    exact Valuation.isOpen_integer.smul₀ ((ϖ ^ m : Kˣ).ne_zero)
  have hclosed_ball (m : ℤ) : IsClosed (TauCeti.valuationBall K m) := by
    rw [TauCeti.valuationBall_eq_smul_integer hϖ m]
    exact ((IsNonarchimedeanLocalField.isCompact_closedBall K 1).image
      (continuous_const_smul _)).isClosed
  rw [TauCeti.valuationSphere_eq_sdiff]
  exact ((hopen_ball n).sdiff (hclosed_ball (n + 1))).measurableSet

private lemma pairwiseDisjoint_compl_spheres (N : ℤ) :
    Pairwise (Function.onFun Disjoint
      fun k : ℕ ↦ TauCeti.valuationSphere K (-N - 1 - (k : ℤ))) := by
  intro i j hij
  refine disjoint_left.mpr fun y hyi hyj ↦ hij ?_
  rw [TauCeti.mem_valuationSphere_iff] at hyi hyj
  have heq := WithZero.exp_injective (hyi.symm.trans hyj)
  omega

private lemma toReal_residueCard_zpow (m : ℤ) :
    ((Nat.card 𝓀[K] : ℝ≥0∞) ^ m).toReal = (Nat.card 𝓀[K] : ℝ) ^ m := by
  have hq_nn : (Nat.card 𝓀[K] : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_zpow hq_nn, ENNReal.coe_toReal,
    NNReal.coe_zpow, NNReal.coe_natCast]

private lemma setIntegral_valuationSphere_rpow [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) (α : ℝ) (k : ℕ) :
    (∫ y in TauCeti.valuationSphere K (-N - 1 - (k : ℤ)),
      ((TauCeti.normalizedAbsoluteValue K y : ℝ) ^ (-α - 1)) ∂(TauCeti.localAddHaar K)) =
      ((1 - ((Nat.card 𝓀[K] : ℝ))⁻¹) * (Nat.card 𝓀[K] : ℝ) ^ (-α * ((N : ℝ) + 1))) *
        ((Nat.card 𝓀[K] : ℝ) ^ (-α)) ^ k := by
  set S : Set K := TauCeti.valuationSphere K (-N - 1 - (k : ℤ))
  have hS_meas : MeasurableSet S := measurableSet_valuationSphere_local K _
  have hq_pos : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := zero_lt_one.trans (one_lt_residueCard_real K)
  have hconst_on : EqOn (fun y : K ↦ (TauCeti.normalizedAbsoluteValue K y : ℝ) ^ (-α - 1))
      (fun _ : K ↦ ((Nat.card 𝓀[K] : ℝ) ^ (N + 1 + (k : ℤ))) ^ (-α - 1)) S := by
    intro y hy
    rw [TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq] at hy
    have hcast : (TauCeti.normalizedAbsoluteValue K y : ℝ) =
        (Nat.card 𝓀[K] : ℝ) ^ (N + 1 + (k : ℤ)) := by
      rw [hy, show -(-N - 1 - (k : ℤ)) = N + 1 + (k : ℤ) by ring,
        NNRat.cast_zpow, NNRat.cast_natCast]
    dsimp only
    rw [hcast]
  rw [setIntegral_congr_fun hS_meas hconst_on, setIntegral_const, smul_eq_mul]
  have hmeas_S : (TauCeti.localAddHaar K).real S =
      (1 - ((Nat.card 𝓀[K] : ℝ))⁻¹) * (Nat.card 𝓀[K] : ℝ) ^ (N + 1 + (k : ℤ)) := by
    rw [Measure.real, TauCeti.localAddHaar_valuationSphere,
      show -(-N - 1 - (k : ℤ)) = N + 1 + (k : ℤ) by ring]
    have hle : (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ ≤ 1 :=
      ENNReal.inv_le_one.mpr (by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K]).le)
    rw [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, toReal_residueCard_zpow]
  rw [hmeas_S]
  have hrpow1 : ((Nat.card 𝓀[K] : ℝ) ^ (N + 1 + (k : ℤ))) ^ (-α - 1) =
      (Nat.card 𝓀[K] : ℝ) ^ (((N + 1 + (k : ℤ) : ℤ) : ℝ) * (-α - 1)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul hq_pos.le]
  have hrpow2 : (Nat.card 𝓀[K] : ℝ) ^ (N + 1 + (k : ℤ)) =
      (Nat.card 𝓀[K] : ℝ) ^ ((N + 1 + (k : ℤ) : ℤ) : ℝ) :=
    (Real.rpow_intCast _ _).symm
  rw [hrpow1, hrpow2, mul_assoc, ← Real.rpow_add hq_pos]
  have hexp_eq : ((N + 1 + (k : ℤ) : ℤ) : ℝ) +
      ((N + 1 + (k : ℤ) : ℤ) : ℝ) * (-α - 1) =
      -α * ((N : ℝ) + 1) + (-α) * (k : ℕ) := by
    push_cast
    ring
  rw [hexp_eq, Real.rpow_add hq_pos, Real.rpow_mul hq_pos.le, Real.rpow_mul hq_pos.le,
    Real.rpow_natCast]
  ring

private lemma integrableOn_compl_valuationBall_rpow [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun y : K ↦ (TauCeti.normalizedAbsoluteValue K y : ℝ) ^ (-α - 1))
      (TauCeti.valuationBall K (-N))ᶜ (TauCeti.localAddHaar K) := by
  have hq : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := one_lt_residueCard_real K
  have hq_pos : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := zero_lt_one.trans hq
  have hr_nonneg : 0 ≤ (Nat.card 𝓀[K] : ℝ) ^ (-α) := Real.rpow_nonneg hq_pos.le _
  have hr_lt_one : (Nat.card 𝓀[K] : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hα)
  have hgeom : HasSum (fun k : ℕ ↦ ((Nat.card 𝓀[K] : ℝ) ^ (-α)) ^ k)
      ((1 - (Nat.card 𝓀[K] : ℝ) ^ (-α))⁻¹) :=
    hasSum_geometric_of_lt_one hr_nonneg hr_lt_one
  have hsum_shells : HasSum
      (fun k : ℕ ↦ ∫ y in TauCeti.valuationSphere K (-N - 1 - (k : ℤ)),
        ((TauCeti.normalizedAbsoluteValue K y : ℝ) ^ (-α - 1)) ∂(TauCeti.localAddHaar K))
      (((1 - ((Nat.card 𝓀[K] : ℝ))⁻¹) * (Nat.card 𝓀[K] : ℝ) ^ (-α * ((N : ℝ) + 1))) *
        (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α))⁻¹) := by
    simp_rw [setIntegral_valuationSphere_rpow K N α]
    exact hgeom.mul_left _
  rw [compl_valuationBall_eq_iUnion_valuationSphere]
  refine integrableOn_iUnion_of_summable_integral_norm (fun k ↦ ?_) ?_
  · have hmeas_ne_top : TauCeti.localAddHaar K
        (TauCeti.valuationSphere K (-N - 1 - (k : ℤ))) ≠ ⊤ := by
      rw [TauCeti.localAddHaar_valuationSphere]
      exact ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top)
        (ENNReal.zpow_ne_top (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (ENNReal.natCast_ne_top _) _)
    have hconst_on : EqOn (fun y : K ↦ (TauCeti.normalizedAbsoluteValue K y : ℝ) ^ (-α - 1))
        (fun _ : K ↦ ((Nat.card 𝓀[K] : ℝ) ^ (N + 1 + (k : ℤ))) ^ (-α - 1))
        (TauCeti.valuationSphere K (-N - 1 - (k : ℤ))) := by
      intro y hy
      rw [TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq] at hy
      have hcast : (TauCeti.normalizedAbsoluteValue K y : ℝ) =
          (Nat.card 𝓀[K] : ℝ) ^ (N + 1 + (k : ℤ)) := by
        rw [hy, show -(-N - 1 - (k : ℤ)) = N + 1 + (k : ℤ) by ring,
          NNRat.cast_zpow, NNRat.cast_natCast]
      dsimp only
      rw [hcast]
    exact (integrableOn_const hmeas_ne_top).congr_fun hconst_on.symm
      (measurableSet_valuationSphere_local K _)
  · convert hsum_shells.summable using 2 with k
    refine setIntegral_congr_fun (measurableSet_valuationSphere_local K _) fun y _ ↦ ?_
    exact Real.norm_of_nonneg (Real.rpow_nonneg (NNRat.cast_nonneg _) _)

/-- Exact exterior integral evaluation on $\Omega^c = \{y \in K \mid \lvert y \rvert_K > q^N\}$:
$$c_{1,\alpha} \int_{\lvert y \rvert_K > q^N} \frac{dy}{\lvert y \rvert_K^{\alpha + 1}}
  = \lambda_N^{(\alpha)}.$$ -/
theorem vtConst_mul_setIntegral_compl_valuationBall [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) {α : ℝ} (hα : 0 < α) :
    vtConst K 1 α * ∫ y in (TauCeti.valuationBall K (-N))ᶜ,
      ((TauCeti.normalizedAbsoluteValue K y : ℝ) ^ (-α - 1)) ∂(TauCeti.localAddHaar K) =
      dirichletBoundaryEigenvalue K N α := by
  have hq : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := one_lt_residueCard_real K
  have hq_pos : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := zero_lt_one.trans hq
  have hq0 : (Nat.card 𝓀[K] : ℝ) ≠ 0 := hq_pos.ne'
  have hr_nonneg : 0 ≤ (Nat.card 𝓀[K] : ℝ) ^ (-α) := Real.rpow_nonneg hq_pos.le _
  have hr_lt_one : (Nat.card 𝓀[K] : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hα)
  have hgeom : HasSum (fun k : ℕ ↦ ((Nat.card 𝓀[K] : ℝ) ^ (-α)) ^ k)
      ((1 - (Nat.card 𝓀[K] : ℝ) ^ (-α))⁻¹) :=
    hasSum_geometric_of_lt_one hr_nonneg hr_lt_one
  have hint := integrableOn_compl_valuationBall_rpow K N hα
  rw [compl_valuationBall_eq_iUnion_valuationSphere] at hint ⊢
  rw [integral_iUnion (fun k ↦ measurableSet_valuationSphere_local K _)
    (pairwiseDisjoint_compl_spheres K N) hint]
  have htsum : (∑' k : ℕ, ∫ y in TauCeti.valuationSphere K (-N - 1 - (k : ℤ)),
      ((TauCeti.normalizedAbsoluteValue K y : ℝ) ^ (-α - 1)) ∂(TauCeti.localAddHaar K)) =
      ((1 - ((Nat.card 𝓀[K] : ℝ))⁻¹) * (Nat.card 𝓀[K] : ℝ) ^ (-α * ((N : ℝ) + 1))) *
        (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α))⁻¹ := by
    simp_rw [setIntegral_valuationSphere_rpow K N α]
    rw [tsum_mul_left, hgeom.tsum_eq]
  rw [htsum, vtConst_def, dirichletBoundaryEigenvalue_def, Nat.cast_one]
  have hnum_factor : (Nat.card 𝓀[K] : ℝ) ^ α - 1 =
      (Nat.card 𝓀[K] : ℝ) ^ α * (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α)) := by
    rw [mul_sub, mul_one, ← Real.rpow_add hq_pos, add_neg_cancel, Real.rpow_zero]
  have hpow_combine : (Nat.card 𝓀[K] : ℝ) ^ α * (Nat.card 𝓀[K] : ℝ) ^ (-α * ((N : ℝ) + 1)) =
      (Nat.card 𝓀[K] : ℝ) ^ (-α * (N : ℝ)) := by
    rw [← Real.rpow_add hq_pos]
    congr 1
    ring
  have h1_sub_ne : 1 - (Nat.card 𝓀[K] : ℝ) ^ (-α) ≠ 0 := sub_ne_zero.mpr hr_lt_one.ne'
  rw [hnum_factor]
  calc ((Nat.card 𝓀[K] : ℝ) ^ α * (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α))) /
        (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - 1)) *
        (((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) * (Nat.card 𝓀[K] : ℝ) ^ (-α * ((N : ℝ) + 1))) *
          (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α))⁻¹)
    _ = ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) / (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - 1))) *
          ((Nat.card 𝓀[K] : ℝ) ^ α * (Nat.card 𝓀[K] : ℝ) ^ (-α * ((N : ℝ) + 1))) *
          ((1 - (Nat.card 𝓀[K] : ℝ) ^ (-α)) * (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α))⁻¹) := by
        ring
    _ = ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) / (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - 1))) *
          (Nat.card 𝓀[K] : ℝ) ^ (-α * (N : ℝ)) * 1 := by
        rw [hpow_combine, mul_inv_cancel₀ h1_sub_ne]
    _ = ((Nat.card 𝓀[K] : ℝ) - 1) /
          ((Nat.card 𝓀[K] : ℝ) * (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - 1))) *
          (Nat.card 𝓀[K] : ℝ) ^ (-α * (N : ℝ)) := by
        rw [mul_one, ← one_div, one_sub_div hq0, div_div]

private lemma exists_valuationBall_subset_of_mem_nhds_zero_local {U : Set K} (hU : U ∈ 𝓝 (0 : K)) :
    ∃ M : ℤ, TauCeti.valuationBall K M ⊆ U := by
  rw [(IsValuativeTopology.hasBasis_nhds_zero' K).mem_iff] at hU
  rcases hU with ⟨γ, hγ0, hγU⟩
  set iso := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  set M : ℤ := (WithZero.log (iso γ)).natAbs + 1
  refine ⟨M, fun y hy ↦ hγU ?_⟩
  change ValuativeRel.valuation K y < γ
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [zero_lt_iff, hγ0]
  · have hγ_ne : iso γ ≠ 0 := by simp [hγ0]
    rw [← map_lt_map_iff iso,
      show iso γ = WithZero.exp (WithZero.log (iso γ)) from (WithZero.exp_log hγ_ne).symm]
    have hval := TauCeti.valueGroupWithZeroIsoInt_valuation (Units.mk0 y hy0)
    rw [Units.val_mk0] at hval
    rw [hval, WithZero.exp_lt_exp]
    rw [TauCeti.mem_valuationBall_iff, or_iff_right hy0] at hy
    have hcoe := TauCeti.normalizedValuationWithZero_coe (Units.mk0 y hy0)
    rw [Units.val_mk0] at hcoe
    rw [hcoe, ← ofAdd_toAdd (TauCeti.normalizedValuation K (Units.mk0 y hy0)),
      ← WithZero.exp_eq_coe_ofAdd, WithZero.exp_le_exp] at hy
    have habs : WithZero.log (iso γ) ≤ ((WithZero.log (iso γ)).natAbs : ℤ) := Int.le_natAbs
    omega

private lemma integrable_vladimirovTaibleson_one_kernel [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) {α : ℝ} (hα : 0 < α) {u : K → ℂ} (hu_loc : IsLocallyConstant u)
    (hu_supp : ∀ y ∉ TauCeti.valuationBall K (-N), u y = 0)
    {x : K} (hx : x ∈ TauCeti.valuationBall K (-N)) :
    Integrable (fun y : K ↦ (u x - u y) /
      ((TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) ^ ((α : ℂ) + 1)))
      (TauCeti.localAddHaar K) := by
  set g : K → ℂ := fun y ↦ (u x - u y) /
    ((TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) ^ ((α : ℂ) + 1))
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  have hopen_ball (m : ℤ) : IsOpen (TauCeti.valuationBall K m) := by
    rw [TauCeti.valuationBall_eq_smul_integer hϖ m]
    exact Valuation.isOpen_integer.smul₀ ((ϖ ^ m : Kˣ).ne_zero)
  have hcompact_ball (m : ℤ) : IsCompact (TauCeti.valuationBall K m) := by
    rw [TauCeti.valuationBall_eq_smul_integer hϖ m]
    exact (IsNonarchimedeanLocalField.isCompact_closedBall K 1).image (continuous_const_smul _)
  -- Step 1: `g` is continuous on `K` (vanishing identically on an open ball around `x`).
  have hnhds : {z : K | u (x + z) = u x} ∈ 𝓝 (0 : K) := by
    have hcont : ContinuousAt (fun z : K ↦ x + z) 0 :=
      (continuous_const.add continuous_id).continuousAt
    rw [ContinuousAt, add_zero] at hcont
    exact hcont (hu_loc.eventually_eq x)
  obtain ⟨M, hM⟩ := exists_valuationBall_subset_of_mem_nhds_zero_local K hnhds
  let U : Set K := {y : K | y - x ∈ TauCeti.valuationBall K M}
  have hU_open : IsOpen U := (hopen_ball M).preimage (continuous_id.sub continuous_const)
  have hg_zero_U : ∀ y ∈ U, g y = 0 := by
    intro y hy
    have hyx : u y = u x := by
      have h := hM hy
      change u (x + (y - x)) = u x at h
      rwa [add_sub_cancel] at h
    simp [g, hyx]
  have habs_cont : Continuous (fun y : K ↦ (TauCeti.normalizedAbsoluteValue K (x - y) : ℝ)) := by
    refine continuous_iff_continuousAt.mpr fun y₀ ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (one_lt_residueCard_real K))
    let V : Set K := {y : K | y - y₀ ∈ TauCeti.valuationBall K (k : ℤ)}
    have hV_nhds : V ∈ 𝓝 y₀ :=
      ((hopen_ball (k : ℤ)).preimage (continuous_id.sub continuous_const)).mem_nhds (by
        change y₀ - y₀ ∈ TauCeti.valuationBall K (k : ℤ)
        rw [sub_self]
        exact TauCeti.zero_mem_valuationBall _)
    refine Filter.eventually_iff_exists_mem.mpr ⟨V, hV_nhds, fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    have htri1 : (TauCeti.normalizedAbsoluteValue K (x - y) : ℝ) ≤
        max (TauCeti.normalizedAbsoluteValue K (x - y₀) : ℝ)
          (TauCeti.normalizedAbsoluteValue K (y - y₀) : ℝ) := by
      have h1 := TauCeti.isNonarchimedean_normalizedAbsoluteValue (x - y₀) (-(y - y₀))
      rw [← sub_eq_add_neg, show (x - y₀) - (y - y₀) = x - y by ring,
        normalizedAbsoluteValue_neg] at h1
      exact_mod_cast h1
    have htri2 : (TauCeti.normalizedAbsoluteValue K (x - y₀) : ℝ) ≤
        max (TauCeti.normalizedAbsoluteValue K (x - y) : ℝ)
          (TauCeti.normalizedAbsoluteValue K (y - y₀) : ℝ) := by
      have h1 := TauCeti.isNonarchimedean_normalizedAbsoluteValue (x - y) (y - y₀)
      rw [show (x - y) + (y - y₀) = x - y₀ by ring] at h1
      exact_mod_cast h1
    have hy_bound : (TauCeti.normalizedAbsoluteValue K (y - y₀) : ℝ) ≤
        ((residueCard K : ℝ)⁻¹) ^ k := by
      change y - y₀ ∈ TauCeti.valuationBall K (k : ℤ) at hy
      rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le] at hy
      have hcast := (NNRat.cast_le (K := ℝ)).mpr hy
      simpa only [NNRat.cast_zpow, NNRat.cast_natCast, zpow_neg, zpow_natCast, inv_pow,
        ← residueCard_def, NNRat.cast_inv, NNRat.cast_pow] using hcast
    have h0_xy : (0 : ℝ) ≤ (TauCeti.normalizedAbsoluteValue K (x - y) : ℝ) :=
      NNRat.cast_nonneg _
    have h0_xy₀ : (0 : ℝ) ≤ (TauCeti.normalizedAbsoluteValue K (x - y₀) : ℝ) :=
      NNRat.cast_nonneg _
    rw [abs_lt]
    constructor
    · rcases le_max_iff.mp htri2 with h | h <;> linarith
    · rcases le_max_iff.mp htri1 with h | h <;> linarith
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro y₀
    by_cases hy₀ : y₀ ∈ U
    · exact (continuousAt_const (y := (0 : ℂ))).congr
        (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hy₀) fun y hy ↦ (hg_zero_U y hy).symm)
    · have hne_xy₀ : x - y₀ ≠ 0 := by
        intro h0
        apply hy₀
        change y₀ - x ∈ TauCeti.valuationBall K M
        rw [show y₀ - x = -(x - y₀) by ring, h0, neg_zero]
        exact TauCeti.zero_mem_valuationBall M
      have hden_ne : ((TauCeti.normalizedAbsoluteValue K (x - y₀) : ℂ) ^ ((α : ℂ) + 1)) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
        left
        have hpos : (0 : ℝ) < (TauCeti.normalizedAbsoluteValue K (x - y₀) : ℝ) := by
          exact_mod_cast (TauCeti.normalizedAbsoluteValue K).pos hne_xy₀
        exact_mod_cast hpos.ne'
      have hnum_cont : Continuous (fun y : K ↦ u x - u y) :=
        continuous_const.sub hu_loc.continuous
      have hden_cont : ContinuousAt
          (fun y : K ↦ (TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) ^ ((α : ℂ) + 1)) y₀ := by
        have h1 : ContinuousAt
            (fun y : K ↦ ((TauCeti.normalizedAbsoluteValue K (x - y) : ℝ) : ℂ)) y₀ :=
          (Complex.continuous_ofReal.comp habs_cont).continuousAt
        have hpos : (0 : ℝ) < (TauCeti.normalizedAbsoluteValue K (x - y₀) : ℝ) := by
          exact_mod_cast (TauCeti.normalizedAbsoluteValue K).pos hne_xy₀
        exact ContinuousAt.comp
          (g := fun z : ℂ ↦ z ^ ((α : ℂ) + 1))
          (f := fun y : K ↦ ((TauCeti.normalizedAbsoluteValue K (x - y) : ℝ) : ℂ))
          (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hpos)) h1
      exact hnum_cont.continuousAt.div hden_cont hden_ne
  -- Step 2: `IntegrableOn g B` by compactness of `B`, and `IntegrableOn g Bᶜ` by shell bound.
  have hint_B : IntegrableOn g (TauCeti.valuationBall K (-N)) (TauCeti.localAddHaar K) :=
    hg_cont.continuousOn.integrableOn_compact (hcompact_ball (-N))
  have hint_Bc : IntegrableOn g (TauCeti.valuationBall K (-N))ᶜ (TauCeti.localAddHaar K) := by
    have heq_on : EqOn g
        (fun y : K ↦ u x * (((TauCeti.normalizedAbsoluteValue K y : ℝ) ^ (-α - 1) : ℝ) : ℂ))
        (TauCeti.valuationBall K (-N))ᶜ := by
      intro y hy
      have huy : u y = 0 := hu_supp y hy
      have hx_le : (TauCeti.normalizedAbsoluteValue K x : ℝ) ≤ (Nat.card 𝓀[K] : ℝ) ^ N := by
        rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_neg] at hx
        have hx' := (NNRat.cast_le (K := ℝ)).mpr hx
        simpa only [NNRat.cast_zpow, NNRat.cast_natCast] using hx'
      have hy_gt : (Nat.card 𝓀[K] : ℝ) ^ N < (TauCeti.normalizedAbsoluteValue K y : ℝ) := by
        rw [mem_compl_iff, TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_neg] at hy
        push Not at hy
        have hy' := (NNRat.cast_lt (K := ℝ)).mpr hy
        simpa only [NNRat.cast_zpow, NNRat.cast_natCast] using hy'
      have hxy_abs : (TauCeti.normalizedAbsoluteValue K (x - y) : ℝ) =
          (TauCeti.normalizedAbsoluteValue K y : ℝ) := by
        have h1 := supAbsNorm_sub_eq_right_of_lt (x := fun _ : Fin 1 ↦ x) (y := fun _ : Fin 1 ↦ y)
          (by simpa [supAbsNorm_one] using hx_le.trans_lt hy_gt)
        simpa [supAbsNorm_one] using h1
      have hy_pos : (0 : ℝ) < (TauCeti.normalizedAbsoluteValue K y : ℝ) :=
        (zpow_nonneg (Nat.cast_nonneg _) N).trans_lt hy_gt
      dsimp only [g]
      rw [huy, sub_zero]
      have hden_eq : ((TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) ^ ((α : ℂ) + 1)) =
          (((TauCeti.normalizedAbsoluteValue K y : ℝ) ^ (α + 1) : ℝ) : ℂ) := by
        have hcast1 : (TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) =
            ((TauCeti.normalizedAbsoluteValue K y : ℝ) : ℂ) := by
          exact_mod_cast hxy_abs
        rw [hcast1, ← Complex.ofReal_one, ← Complex.ofReal_add,
          Complex.ofReal_cpow hy_pos.le]
      rw [hden_eq, div_eq_mul_inv, ← Complex.ofReal_inv, ← Real.rpow_neg hy_pos.le]
      congr 1; congr 1; congr 1; ring
    exact IntegrableOn.congr_fun
      ((integrableOn_compl_valuationBall_rpow K N hα).ofReal.const_mul (u x))
      heq_on.symm (hopen_ball (-N)).measurableSet.compl
  rw [← integrableOn_univ, ← Set.union_compl_self (TauCeti.valuationBall K (-N))]
  exact hint_B.union hint_Bc

/-- **Dirichlet splitting of the 1D Vladimirov--Taibleson operator** (Section 3, Equation (4)):
for any locally constant function $u : K \to \mathbb{C}$ vanishing outside $\Omega = B_K(-N)$,
$\alpha > 0$, and $x \in \Omega$,
$$(D^{\alpha, 1} u)(x) = (\Delta_\Omega^\alpha u)(x) + \lambda_N^{(\alpha)} u(x).$$ -/
theorem vladimirovTaibleson_one_eq_local_add_boundary [MeasurableSpace K] [BorelSpace K]
    (N : ℤ) {α : ℝ} (hα : 0 < α) {u : K → ℂ} (hu_loc : IsLocallyConstant u)
    (hu_supp : ∀ y ∉ TauCeti.valuationBall K (-N), u y = 0)
    {x : K} (hx : x ∈ TauCeti.valuationBall K (-N)) :
    vladimirovTaibleson K 1 N α (fun v ↦ u (v 0)) (fun _ ↦ x) =
      localVladimirovTaibleson K N α u x +
        (dirichletBoundaryEigenvalue K N α : ℂ) * u x := by
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) K)
      (prodLocalAddHaar K 1) (TauCeti.localAddHaar K) :=
    measurePreserving_funUnique (TauCeti.localAddHaar K) (Fin 1)
  have hdir_x : dirichletExtend K 1 N (fun v ↦ u (v 0)) (fun _ ↦ x) = u x := by
    rw [dirichletExtend_def, Set.indicator_of_mem ((mem_ultrametricBall_one_iff K).mpr hx)]
  have hdir_y (y : K) : dirichletExtend K 1 N (fun v ↦ u (v 0)) (fun _ ↦ y) = u y := by
    rw [dirichletExtend_def]
    by_cases hy : y ∈ TauCeti.valuationBall K (-N)
    · rw [Set.indicator_of_mem ((mem_ultrametricBall_one_iff K).mpr hy)]
    · rw [Set.indicator_of_notMem (mt (mem_ultrametricBall_one_iff K).mp hy), hu_supp y hy]
  have hpi_int :
      (∫ v : Fin 1 → K,
        ((dirichletExtend K 1 N (fun w ↦ u (w 0)) (fun _ ↦ x) -
            dirichletExtend K 1 N (fun w ↦ u (w 0)) v) /
          ((supAbsNorm K 1 ((fun _ ↦ x) - v) : ℂ) ^ (((1 : ℕ) : ℂ) + (α : ℂ))))
        ∂(prodLocalAddHaar K 1)) =
      (∫ y : K,
        ((u x - u y) /
          ((TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) ^ ((α : ℂ) + 1)))
        ∂(TauCeti.localAddHaar K)) := by
    have hre : (∫ v : Fin 1 → K,
        ((dirichletExtend K 1 N (fun w ↦ u (w 0)) (fun _ ↦ x) -
            dirichletExtend K 1 N (fun w ↦ u (w 0)) v) /
          ((supAbsNorm K 1 ((fun _ ↦ x) - v) : ℂ) ^ (((1 : ℕ) : ℂ) + (α : ℂ))))
        ∂(prodLocalAddHaar K 1)) =
      (∫ v : Fin 1 → K,
        ((u (MeasurableEquiv.funUnique (Fin 1) K (fun _ ↦ x)) -
            u (MeasurableEquiv.funUnique (Fin 1) K v)) /
          ((TauCeti.normalizedAbsoluteValue K
            (MeasurableEquiv.funUnique (Fin 1) K (fun _ ↦ x) -
              MeasurableEquiv.funUnique (Fin 1) K v) : ℂ) ^ ((α : ℂ) + 1)))
        ∂(prodLocalAddHaar K 1)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      have hv_eq : v = (fun _ : Fin 1 ↦ v 0) := funext fun j ↦ by rw [Subsingleton.elim j 0]
      dsimp only
      rw [hdir_x, hv_eq, hdir_y (v 0)]
      simp only [MeasurableEquiv.funUnique_apply, supAbsNorm_one, Pi.sub_apply, Nat.cast_one,
        add_comm (1 : ℂ)]
      congr 3
    rw [hre]
    exact hmp.integral_comp' (fun y : K ↦ (u x - u y) /
      ((TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) ^ ((α : ℂ) + 1)))
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  have hB_meas : MeasurableSet (TauCeti.valuationBall K (-N)) := by
    rw [TauCeti.valuationBall_eq_smul_integer hϖ (-N)]
    exact (Valuation.isOpen_integer.smul₀ ((ϖ ^ (-N) : Kˣ).ne_zero)).measurableSet
  have hint := integrable_vladimirovTaibleson_one_kernel K N hα hu_loc hu_supp hx
  rw [vladimirovTaibleson_def, hpi_int, ← integral_add_compl hB_meas hint, mul_add,
    ← localVladimirovTaibleson_def]
  congr 1
  have hcompl_eq :
      (∫ y in (TauCeti.valuationBall K (-N))ᶜ,
        ((u x - u y) /
          ((TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) ^ ((α : ℂ) + 1)))
        ∂(TauCeti.localAddHaar K)) =
      u x * ((∫ y in (TauCeti.valuationBall K (-N))ᶜ,
        ((TauCeti.normalizedAbsoluteValue K y : ℝ) ^ (-α - 1))
        ∂(TauCeti.localAddHaar K) : ℝ) : ℂ) := by
    have heq_on : EqOn
        (fun y : K ↦ (u x - u y) /
          ((TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) ^ ((α : ℂ) + 1)))
        (fun y : K ↦ u x *
          (((TauCeti.normalizedAbsoluteValue K y : ℝ) ^ (-α - 1) : ℝ) : ℂ))
        (TauCeti.valuationBall K (-N))ᶜ := by
      intro y hy
      have huy : u y = 0 := hu_supp y hy
      have hx_le : (TauCeti.normalizedAbsoluteValue K x : ℝ) ≤ (Nat.card 𝓀[K] : ℝ) ^ N := by
        rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_neg] at hx
        have hx' := (NNRat.cast_le (K := ℝ)).mpr hx
        simpa only [NNRat.cast_zpow, NNRat.cast_natCast] using hx'
      have hy_gt : (Nat.card 𝓀[K] : ℝ) ^ N < (TauCeti.normalizedAbsoluteValue K y : ℝ) := by
        rw [mem_compl_iff, TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_neg] at hy
        push Not at hy
        have hy' := (NNRat.cast_lt (K := ℝ)).mpr hy
        simpa only [NNRat.cast_zpow, NNRat.cast_natCast] using hy'
      have hxy_abs : (TauCeti.normalizedAbsoluteValue K (x - y) : ℝ) =
          (TauCeti.normalizedAbsoluteValue K y : ℝ) := by
        have h1 := supAbsNorm_sub_eq_right_of_lt (x := fun _ : Fin 1 ↦ x) (y := fun _ : Fin 1 ↦ y)
          (by simpa [supAbsNorm_one] using hx_le.trans_lt hy_gt)
        simpa [supAbsNorm_one] using h1
      have hy_pos : (0 : ℝ) < (TauCeti.normalizedAbsoluteValue K y : ℝ) :=
        (zpow_nonneg (Nat.cast_nonneg _) N).trans_lt hy_gt
      dsimp only
      rw [huy, sub_zero]
      have hden_eq : ((TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) ^ ((α : ℂ) + 1)) =
          (((TauCeti.normalizedAbsoluteValue K y : ℝ) ^ (α + 1) : ℝ) : ℂ) := by
        have hcast1 : (TauCeti.normalizedAbsoluteValue K (x - y) : ℂ) =
            ((TauCeti.normalizedAbsoluteValue K y : ℝ) : ℂ) := by
          exact_mod_cast hxy_abs
        rw [hcast1, ← Complex.ofReal_one, ← Complex.ofReal_add,
          Complex.ofReal_cpow hy_pos.le]
      rw [hden_eq, div_eq_mul_inv, ← Complex.ofReal_inv, ← Real.rpow_neg hy_pos.le]
      congr 1; congr 1; congr 1; ring
    rw [setIntegral_congr_fun hB_meas.compl heq_on, integral_const_mul]
    congr 1
    exact integral_ofReal
  rw [hcompl_eq, ← mul_assoc, mul_right_comm (vtConst K 1 α : ℂ) (u x),
    ← Complex.ofReal_mul, vtConst_mul_setIntegral_compl_valuationBall K N hα]

end RegionalOperatorAndSplitting

end Papers.arxiv_2606_20567
