module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, "Optimal Polynomial
   Tractability Exponents for the Inverse Star Discrepancy", arXiv:2607.23571,
   https://arxiv.org/abs/2607.23571. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BracketingCover.Discrepancy

/-!
# Anchored-Box Transfer and Tensor Step Functions on the Half-Open Unit Cube

This module formalizes the anchored-box discrepancy transfer lemma, the centered and
$L_2$-normalized one-dimensional step function $h(t) = (3 \mathbf{1}_{[0, 1/3)}(t) - 1) / \sqrt{2}$
on $[0, 1)$, coordinate-indicator monomial identities for anchored boxes $[0, y(U))$ with corners
$y(U)_j \in \{1/3, 1\}$, tensor-product step functions $\phi_S(x) = \prod_{j \in S} h(x_j)$ on the
half-open unit cube $[0, 1)^d$, their exact Lebesgue orthonormality (the continuous Gram matrix),
and the quantitative diagonal and off-diagonal empirical inner-product error bounds in terms of
normalized star discrepancy $D_N^*(P)$.

## Main declarations

* `abs_empiricalMean_sub_setIntegral_anchoredBox_le`,
  `abs_empiricalMean_sub_setIntegral_anchoredBox_fintype_le`:
  anchored-box transfer inequality bounding the integration error of affine combinations of
  anchored-box indicators by $D_N^*(P) \sum_\ell |c_\ell|$.
* `thirdIndicator`, `centredThirdStep`:
  one-dimensional indicator $\mathbf{1}_{[0, 1/3)}$ and centered step function
  $h(t) = (3 \mathbf{1}_{[0, 1/3)}(t) - 1) / \sqrt{2}$, together with pointwise evaluations,
  square expansion $h(t)^2 = \frac{3}{2} \mathbf{1}_{[0, 1/3)}(t) + \frac{1}{2}$, zero mean, and
  unit $L_2([0, 1))$ norm.
* `thirdBoxCorner`, `prod_thirdIndicator_eq_indicator_anchoredBox`,
  `exists_not_prod_thirdIndicator_eq_indicator_anchoredBox_outside_unitCube`:
  corner vector $y(U) \in [0, 1]^d$ with coordinates $1/3$ on $U$ and $1$ outside $U$, exact
  monomial-to-anchored-box identity on $[0, 1)^d$, and concrete counterexample outside $[0, 1)^2$.
* `tensorThirdStep`, `setIntegral_tensorThirdStep_unitCube`,
  `setIntegral_tensorThirdStep_sq_unitCube`, `setIntegral_tensorThirdStep_mul_unitCube`:
  tensor-product step functions $\phi_S(x) = \prod_{j \in S} h(x_j)$ and their continuous
  Gram-matrix orthonormality $\int_{[0, 1)^d} \phi_S(x) \phi_T(x)\, dx = \delta_{S, T}$.
* `abs_empiricalMean_tensorThirdStep_sq_sub_one_le`,
  `abs_empiricalMean_tensorThirdStep_mul_le`:
  diagonal error bound $|\frac{1}{N} \sum_{n=1}^N \phi_S(x_n)^2 - 1| \le 2^{|S|} D_N^*(P)$ and
  off-diagonal error bound $|\frac{1}{N} \sum_{n=1}^N \phi_S(x_n) \phi_T(x_n)| \le 8^m D_N^*(P)$
  for distinct $m$-element coordinate subsets $S \ne T$.

## Source correspondence

* `Inv_Star_rev1.tex`:
  - `\label{lem:transfer-short}`: `abs_empiricalMean_sub_setIntegral_anchoredBox_le`,
    `abs_empiricalMean_sub_setIntegral_anchoredBox_fintype_le`.
  - `\label{eq:h-short}`: `thirdIndicator`, `centredThirdStep`, `setIntegral_thirdIndicator_Ico`,
    `centredThirdStep_eq_linearComb`, `centredThirdStep_sq`, `setIntegral_centredThirdStep_Ico`,
    `setIntegral_centredThirdStep_sq_Ico`, `centredThirdStep_zero`, `centredThirdStep_one_third`,
    `thirdBoxCorner`, `prod_thirdIndicator_eq_indicator_anchoredBox`.
  - `\label{rem:continuous-gram}`: `tensorThirdStep`, `setIntegral_tensorThirdStep_unitCube`,
    `setIntegral_tensorThirdStep_sq_unitCube`, `setIntegral_tensorThirdStep_mul_unitCube`.
  - `\label{eq:diag-short}`: `abs_empiricalMean_tensorThirdStep_sq_sub_one_le`.
  - `\label{eq:offdiag-short}`: `abs_empiricalMean_tensorThirdStep_mul_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_23571

open MeasureTheory NumberTheory NumberTheory.BracketingCover PaperLib.MeasureTheory Set
open scoped BigOperators ENNReal

/-! ### 1. Anchored-Box Discrepancy Transfer -/

section AnchoredBoxTransfer

private lemma anchoredBox_subset_unitCube {d : ℕ} {y : Fin d → ℝ}
    (hy : y ∈ closedUnitCube d) : anchoredBox y ⊆ unitCube d := fun _ hx ↦
  mem_unitCube.mpr fun i ↦
    ⟨(mem_anchoredBox_iff.mp hx i).1,
      (mem_anchoredBox_iff.mp hx i).2.trans_le (mem_closedUnitCube_iff.mp hy i).2⟩

private lemma setIntegral_indicator_anchoredBox_unitCube {d : ℕ} {y : Fin d → ℝ}
    (hy : y ∈ closedUnitCube d) :
    ∫ x in unitCube d, (anchoredBox y).indicator (1 : (Fin d → ℝ) → ℝ) x =
      volume.real (anchoredBox y) := by
  rw [setIntegral_indicator (measurableSet_anchoredBox y),
    Set.inter_eq_right.mpr (anchoredBox_subset_unitCube hy)]
  change ∫ _ in anchoredBox y, (1 : ℝ) = volume.real (anchoredBox y)
  rw [setIntegral_const, smul_eq_mul, mul_one]

private lemma integrableOn_indicator_anchoredBox_unitCube {d : ℕ} (y : Fin d → ℝ) :
    IntegrableOn ((anchoredBox y).indicator (1 : (Fin d → ℝ) → ℝ)) (unitCube d) := by
  have hfin : volume (unitCube d) ≠ ⊤ := by rw [volume_unitCube]; exact ENNReal.one_ne_top
  exact (integrableOn_const hfin).indicator (measurableSet_anchoredBox y)

private lemma abs_empiricalMean_indicator_anchoredBox_sub_le {N d : ℕ} (hN : 1 ≤ N)
    (P : Fin N → Fin d → ℝ) {y : Fin d → ℝ} (hy : y ∈ closedUnitCube d) :
    |(1 / (N : ℝ)) * (∑ n : Fin N, (anchoredBox y).indicator 1 (P n)) -
      ∫ x in unitCube d, (anchoredBox y).indicator 1 x| ≤ starDiscrepancy P := by
  have hN0 : N ≠ 0 := Nat.pos_iff_ne_zero.mp hN
  rw [setIntegral_indicator_anchoredBox_unitCube hy,
    ← Discrepancy.cast_pointCount_eq_sum_indicator, one_div_mul_eq_div,
    ← neg_normLocalDiscrepancy_eq_sub P (anchoredBox y) hN0, abs_neg, starDiscrepancy_def]
  exact abs_normLocalDiscrepancy_le_discrepancy P (mem_anchoredBoxes_iff.mpr ⟨y, hy, rfl⟩)
    (bddAbove_image_anchoredBoxes P)

/-- For any nonempty point configuration $P : \mathrm{Fin}\,N \to \mathrm{Fin}\,d \to \mathbb{R}$
and any affine linear combination
$f(x) = c_0 + \sum_{\ell=1}^L c_\ell \mathbf{1}_{[0, y^{(\ell)})}(x)$ of anchored half-open box
indicators with corners $y^{(\ell)} \in [0, 1]^d$, the absolute difference between the empirical
mean $\frac{1}{N} \sum_{n=1}^N f(P_n)$ and the Lebesgue integral $\int_{[0, 1)^d} f(x)\, dx$ is at
most $D_N^*(P) \sum_{\ell=1}^L |c_\ell|$. -/
theorem abs_empiricalMean_sub_setIntegral_anchoredBox_le {N d L : ℕ} (hN : 1 ≤ N)
    (P : Fin N → Fin d → ℝ) (c₀ : ℝ) (c : Fin L → ℝ) (y : Fin L → Fin d → ℝ)
    (hy : ∀ ℓ, y ℓ ∈ closedUnitCube d) :
    |(1 / (N : ℝ)) * (∑ n : Fin N,
        (c₀ + ∑ ℓ : Fin L, c ℓ * (anchoredBox (y ℓ)).indicator 1 (P n))) -
      ∫ x in unitCube d,
        (c₀ + ∑ ℓ : Fin L, c ℓ * (anchoredBox (y ℓ)).indicator 1 x)| ≤
      starDiscrepancy P * ∑ ℓ : Fin L, |c ℓ| := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hfin : volume (unitCube d) ≠ ⊤ := by rw [volume_unitCube]; exact ENNReal.one_ne_top
  have hconst_int : IntegrableOn (fun _ : Fin d → ℝ ↦ c₀) (unitCube d) := integrableOn_const hfin
  have hterm_int : ∀ ℓ : Fin L,
      IntegrableOn (fun x ↦ c ℓ * (anchoredBox (y ℓ)).indicator 1 x) (unitCube d) :=
    fun ℓ ↦ (integrableOn_indicator_anchoredBox_unitCube (y ℓ)).const_mul (c ℓ)
  have hsum_int :
      IntegrableOn (fun x ↦ ∑ ℓ : Fin L, c ℓ * (anchoredBox (y ℓ)).indicator 1 x) (unitCube d) :=
    integrable_finsetSum Finset.univ fun ℓ _ ↦ hterm_int ℓ
  have hemp :
      (1 / (N : ℝ)) * (∑ n : Fin N,
          (c₀ + ∑ ℓ : Fin L, c ℓ * (anchoredBox (y ℓ)).indicator 1 (P n))) =
        c₀ + ∑ ℓ : Fin L, c ℓ * ((1 / (N : ℝ)) *
          ∑ n : Fin N, (anchoredBox (y ℓ)).indicator 1 (P n)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_comm, mul_add]
    congr 1
    · field_simp [hNr]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [← Finset.mul_sum]
      ring
  have hint :
      (∫ x in unitCube d,
          (c₀ + ∑ ℓ : Fin L, c ℓ * (anchoredBox (y ℓ)).indicator 1 x)) =
        c₀ + ∑ ℓ : Fin L, c ℓ * ∫ x in unitCube d, (anchoredBox (y ℓ)).indicator 1 x := by
    rw [integral_add hconst_int hsum_int, setIntegral_const, volume_real_unitCube, one_smul,
      integral_finsetSum Finset.univ fun ℓ _ ↦ hterm_int ℓ]
    congr 1
    exact Finset.sum_congr rfl fun ℓ _ ↦ integral_const_mul (c ℓ) _
  rw [hemp, hint, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  have hdiff :
      (∑ ℓ : Fin L, (c ℓ * ((1 / (N : ℝ)) * ∑ n : Fin N, (anchoredBox (y ℓ)).indicator 1 (P n)) -
          c ℓ * ∫ x in unitCube d, (anchoredBox (y ℓ)).indicator 1 x)) =
        ∑ ℓ : Fin L, c ℓ * (((1 / (N : ℝ)) * ∑ n : Fin N, (anchoredBox (y ℓ)).indicator 1 (P n)) -
          ∫ x in unitCube d, (anchoredBox (y ℓ)).indicator 1 x) :=
    Finset.sum_congr rfl fun ℓ _ ↦ (mul_sub _ _ _).symm
  rw [hdiff]
  calc
    |∑ ℓ : Fin L, c ℓ * (((1 / (N : ℝ)) * ∑ n : Fin N, (anchoredBox (y ℓ)).indicator 1 (P n)) -
        ∫ x in unitCube d, (anchoredBox (y ℓ)).indicator 1 x)|
      ≤ ∑ ℓ : Fin L, |c ℓ| * |((1 / (N : ℝ)) * ∑ n : Fin N, (anchoredBox (y ℓ)).indicator 1 (P n)) -
          ∫ x in unitCube d, (anchoredBox (y ℓ)).indicator 1 x| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun ℓ _ ↦ abs_mul _ _
    _ ≤ ∑ ℓ : Fin L, |c ℓ| * starDiscrepancy P :=
        Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left
          (abs_empiricalMean_indicator_anchoredBox_sub_le hN P (hy ℓ)) (abs_nonneg (c ℓ))
    _ = starDiscrepancy P * ∑ ℓ : Fin L, |c ℓ| := by
        rw [← Finset.sum_mul, mul_comm]

/-- Finite-index generalization of `abs_empiricalMean_sub_setIntegral_anchoredBox_le`: for any
finite index type `ι`, any nonempty configuration $P : \mathrm{Fin}\,N \to \mathrm{Fin}\,d \to
\mathbb{R}$, and corners $y_i \in [0, 1]^d$, the integration error of
$c_0 + \sum_{i \in \iota} c_i \mathbf{1}_{[0, y_i)}$ is bounded by
$D_N^*(P) \sum_{i \in \iota} |c_i|$. -/
theorem abs_empiricalMean_sub_setIntegral_anchoredBox_fintype_le {N d : ℕ} {ι : Type*} [Fintype ι]
    (hN : 1 ≤ N) (P : Fin N → Fin d → ℝ) (c₀ : ℝ) (c : ι → ℝ) (y : ι → Fin d → ℝ)
    (hy : ∀ i, y i ∈ closedUnitCube d) :
    |(1 / (N : ℝ)) * (∑ n : Fin N,
        (c₀ + ∑ i : ι, c i * (anchoredBox (y i)).indicator 1 (P n))) -
      ∫ x in unitCube d,
        (c₀ + ∑ i : ι, c i * (anchoredBox (y i)).indicator 1 x)| ≤
      starDiscrepancy P * ∑ i : ι, |c i| := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have h := abs_empiricalMean_sub_setIntegral_anchoredBox_le hN P c₀
    (fun k ↦ c (e k)) (fun k ↦ y (e k)) (fun k ↦ hy (e k))
  have hpt : ∀ x : Fin d → ℝ,
      c₀ + (∑ k : Fin (Fintype.card ι), c (e k) * (anchoredBox (y (e k))).indicator 1 x) =
        c₀ + ∑ i : ι, c i * (anchoredBox (y i)).indicator 1 x := fun x ↦
    congrArg (c₀ + ·) (e.sum_comp fun i ↦ c i * (anchoredBox (y i)).indicator 1 x)
  simpa only [hpt, e.sum_comp fun i ↦ |c i|] using h

end AnchoredBoxTransfer

/-! ### 2. One-Dimensional Step Function on `[0, 1)` -/

section OneDimStep

/-- Indicator function $\mathbf{1}_{[0, 1/3)} : \mathbb{R} \to \mathbb{R}$ of the half-open
interval $[0, 1/3)$. -/
noncomputable def thirdIndicator (t : ℝ) : ℝ := (Set.Ico (0 : ℝ) (1 / 3)).indicator 1 t

theorem thirdIndicator_def (t : ℝ) :
    thirdIndicator t = (Set.Ico (0 : ℝ) (1 / 3)).indicator 1 t := rfl

/-- On $[0, 1/3)$, `thirdIndicator` takes the value $1$. -/
theorem thirdIndicator_of_mem {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) (1 / 3)) :
    thirdIndicator t = 1 := by
  rw [thirdIndicator_def, Set.indicator_of_mem ht, Pi.one_apply]

/-- Outside $[0, 1/3)$, `thirdIndicator` takes the value $0$. -/
theorem thirdIndicator_of_notMem {t : ℝ} (ht : t ∉ Set.Ico (0 : ℝ) (1 / 3)) :
    thirdIndicator t = 0 := by
  rw [thirdIndicator_def, Set.indicator_of_notMem ht]

@[simp, grind =] theorem thirdIndicator_sq (t : ℝ) :
    (thirdIndicator t) ^ 2 = thirdIndicator t := by
  by_cases ht : t ∈ Set.Ico (0 : ℝ) (1 / 3)
  · rw [thirdIndicator_of_mem ht, one_pow]
  · rw [thirdIndicator_of_notMem ht, sq, mul_zero]

/-- `thirdIndicator` is Borel-measurable on $\mathbb{R}$. -/
@[fun_prop] theorem measurable_thirdIndicator : Measurable thirdIndicator :=
  measurable_const.indicator measurableSet_Ico

/-- `thirdIndicator` is Lebesgue-integrable on $[0, 1)$. -/
theorem integrableOn_thirdIndicator_Ico :
    IntegrableOn thirdIndicator (Set.Ico (0 : ℝ) 1) := by
  have hfin : volume (Set.Ico (0 : ℝ) 1) ≠ ⊤ := by rw [Real.volume_Ico]; simp
  exact (integrableOn_const hfin).indicator measurableSet_Ico

/-- The Lebesgue integral of `thirdIndicator` over $[0, 1)$ equals $1 / 3$. -/
theorem setIntegral_thirdIndicator_Ico :
    ∫ t in Set.Ico (0 : ℝ) 1, thirdIndicator t = 1 / 3 := by
  have hsub : Set.Ico (0 : ℝ) (1 / 3) ⊆ Set.Ico (0 : ℝ) 1 :=
    fun _ ht ↦ ⟨ht.1, ht.2.trans_le (by norm_num)⟩
  change ∫ t in Set.Ico (0 : ℝ) 1, (Set.Ico (0 : ℝ) (1 / 3)).indicator (1 : ℝ → ℝ) t = 1 / 3
  rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr hsub]
  change ∫ _ in Set.Ico (0 : ℝ) (1 / 3), (1 : ℝ) = 1 / 3
  rw [setIntegral_const, measureReal_def, Real.volume_Ico]
  norm_num

/-- Centered and $L_2([0, 1))$-normalized one-dimensional step function
$h(t) = \frac{3 \mathbf{1}_{[0, 1/3)}(t) - 1}{\sqrt{2}}$. -/
noncomputable def centredThirdStep (t : ℝ) : ℝ := (3 * thirdIndicator t - 1) / Real.sqrt 2

theorem centredThirdStep_def (t : ℝ) :
    centredThirdStep t = (3 * thirdIndicator t - 1) / Real.sqrt 2 := rfl

private lemma sqrt_two_ne_zero : Real.sqrt 2 ≠ 0 :=
  (Real.sqrt_pos.mpr (by norm_num)).ne'

private lemma sq_sqrt_two : (Real.sqrt 2) ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

/-- On $[0, 1/3)$, the step function `centredThirdStep` takes the value $\sqrt{2}$. -/
theorem centredThirdStep_of_mem {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) (1 / 3)) :
    centredThirdStep t = Real.sqrt 2 := by
  rw [centredThirdStep_def, thirdIndicator_of_mem ht]
  field_simp [sqrt_two_ne_zero]
  nlinarith [sq_sqrt_two]

/-- Outside $[0, 1/3)$, the step function `centredThirdStep` takes the value $-1 / \sqrt{2}$. -/
theorem centredThirdStep_of_notMem {t : ℝ} (ht : t ∉ Set.Ico (0 : ℝ) (1 / 3)) :
    centredThirdStep t = -1 / Real.sqrt 2 := by
  rw [centredThirdStep_def, thirdIndicator_of_notMem ht]
  ring

/-- Concrete benchmark at $t = 0 \in [0, 1/3)$: $h(0) = \sqrt{2}$. -/
@[simp] theorem centredThirdStep_zero : centredThirdStep 0 = Real.sqrt 2 :=
  centredThirdStep_of_mem ⟨le_rfl, by norm_num⟩

/-- Concrete boundary benchmark at the right endpoint $t = 1/3 \notin [0, 1/3)$:
$h(1/3) = -1 / \sqrt{2}$. -/
theorem centredThirdStep_one_third : centredThirdStep (1 / 3) = -1 / Real.sqrt 2 :=
  centredThirdStep_of_notMem (by simp)

/-- Affine decomposition
$h(t) = \frac{3}{\sqrt{2}} \mathbf{1}_{[0, 1/3)}(t) + \frac{-1}{\sqrt{2}}$. -/
theorem centredThirdStep_eq_linearComb (t : ℝ) :
    centredThirdStep t = (3 / Real.sqrt 2) * thirdIndicator t + (-1 / Real.sqrt 2) := by
  rw [centredThirdStep_def]
  ring

/-- Pointwise square expansion $h(t)^2 = \frac{3}{2} \mathbf{1}_{[0, 1/3)}(t) + \frac{1}{2}$. -/
theorem centredThirdStep_sq (t : ℝ) :
    (centredThirdStep t) ^ 2 = (3 / 2) * thirdIndicator t + 1 / 2 := by
  rw [centredThirdStep_def, div_pow, sq_sqrt_two]
  have hsq := thirdIndicator_sq t
  nlinarith

/-- `centredThirdStep` is Borel-measurable on $\mathbb{R}$. -/
@[fun_prop] theorem measurable_centredThirdStep : Measurable centredThirdStep :=
  ((measurable_const.mul measurable_thirdIndicator).sub measurable_const).div_const (Real.sqrt 2)

/-- `centredThirdStep` is Lebesgue-integrable on $[0, 1)$. -/
theorem integrableOn_centredThirdStep_Ico :
    IntegrableOn centredThirdStep (Set.Ico (0 : ℝ) 1) := by
  have hfin : volume (Set.Ico (0 : ℝ) 1) ≠ ⊤ := by rw [Real.volume_Ico]; simp
  have heq : centredThirdStep =
      fun t ↦ (3 / Real.sqrt 2) * thirdIndicator t + (-1 / Real.sqrt 2) :=
    funext centredThirdStep_eq_linearComb
  rw [heq]
  exact (integrableOn_thirdIndicator_Ico.const_mul _).add (integrableOn_const hfin)

/-- `centredThirdStep` has mean zero on $[0, 1)$: $\int_0^1 h(t)\, dt = 0$. -/
theorem setIntegral_centredThirdStep_Ico :
    ∫ t in Set.Ico (0 : ℝ) 1, centredThirdStep t = 0 := by
  have hfin : volume (Set.Ico (0 : ℝ) 1) ≠ ⊤ := by rw [Real.volume_Ico]; simp
  simp_rw [centredThirdStep_eq_linearComb]
  rw [integral_add (integrableOn_thirdIndicator_Ico.const_mul _) (integrableOn_const hfin),
    integral_const_mul, setIntegral_thirdIndicator_Ico, setIntegral_const, measureReal_def,
    Real.volume_Ico]
  norm_num
  ring

/-- `centredThirdStep` has unit $L_2$ norm on $[0, 1)$: $\int_0^1 h(t)^2\, dt = 1$. -/
theorem setIntegral_centredThirdStep_sq_Ico :
    ∫ t in Set.Ico (0 : ℝ) 1, (centredThirdStep t) ^ 2 = 1 := by
  have hfin : volume (Set.Ico (0 : ℝ) 1) ≠ ⊤ := by rw [Real.volume_Ico]; simp
  simp_rw [centredThirdStep_sq]
  rw [integral_add (integrableOn_thirdIndicator_Ico.const_mul _) (integrableOn_const hfin),
    integral_const_mul, setIntegral_thirdIndicator_Ico, setIntegral_const, measureReal_def,
    Real.volume_Ico]
  norm_num

end OneDimStep

/-! ### 3. Coordinate Indicator Monomials and Tensor Step Functions -/

section TensorStepFunctions

/-- Corner vector $y(U) \in [0, 1]^d$ associated with a coordinate subset
$U \subseteq \mathrm{Fin}\,d$, equal to $1/3$ on coordinates in $U$ and $1$ elsewhere. -/
noncomputable def thirdBoxCorner {d : ℕ} (U : Finset (Fin d)) : Fin d → ℝ :=
  fun j ↦ if j ∈ U then 1 / 3 else 1

theorem thirdBoxCorner_def {d : ℕ} (U : Finset (Fin d)) :
    thirdBoxCorner U = fun j ↦ if j ∈ U then 1 / 3 else 1 := rfl

@[simp, grind =] theorem thirdBoxCorner_apply {d : ℕ} (U : Finset (Fin d)) (j : Fin d) :
    thirdBoxCorner U j = if j ∈ U then 1 / 3 else 1 := rfl

/-- Every corner vector `thirdBoxCorner U` lies in the closed unit cube $[0, 1]^d$. -/
theorem thirdBoxCorner_mem_closedUnitCube {d : ℕ} (U : Finset (Fin d)) :
    thirdBoxCorner U ∈ closedUnitCube d := by
  rw [mem_closedUnitCube_iff]
  intro j
  by_cases hj : j ∈ U
  · simp only [thirdBoxCorner_apply, hj, ↓reduceIte]
    norm_num
  · simp only [thirdBoxCorner_apply, hj, ↓reduceIte]
    norm_num

/-- On the half-open unit cube $[0, 1)^d$, every product
$\prod_{j \in U} \mathbf{1}_{[0, 1/3)}(x_j)$ coincides with the anchored-box indicator
$\mathbf{1}_{[0, y(U))}(x)$. -/
theorem prod_thirdIndicator_eq_indicator_anchoredBox {d : ℕ} (U : Finset (Fin d))
    {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    ∏ j ∈ U, thirdIndicator (x j) = (anchoredBox (thirdBoxCorner U)).indicator 1 x := by
  by_cases hmem : x ∈ anchoredBox (thirdBoxCorner U)
  · rw [Set.indicator_of_mem hmem, Pi.one_apply]
    refine Finset.prod_eq_one fun j hj ↦ thirdIndicator_of_mem ?_
    have hxj := mem_anchoredBox_iff.mp hmem j
    simpa [thirdBoxCorner_apply, hj] using hxj
  · rw [Set.indicator_of_notMem hmem]
    rw [mem_anchoredBox_iff] at hmem
    push Not at hmem
    obtain ⟨j, hj_not⟩ := hmem
    have hxj := mem_unitCube.mp hx j
    have hjU : j ∈ U := by
      by_contra hjU
      have hlt : x j < thirdBoxCorner U j := by simpa [hjU] using hxj.2
      exact (hj_not hxj.1).not_gt hlt
    refine Finset.prod_eq_zero hjU (thirdIndicator_of_notMem fun hj_mem ↦ ?_)
    have hlt : x j < thirdBoxCorner U j := by simpa [hjU] using hj_mem.2
    exact (hj_not hj_mem.1).not_gt hlt

/-- Hypothesis-necessity witness for `prod_thirdIndicator_eq_indicator_anchoredBox`: outside the
half-open unit cube $[0, 1)^2$ (specifically at $x = (0, 2)$ and $U = \{0\}$), the coordinate
monomial $\prod_{j \in U} \mathbf{1}_{[0, 1/3)}(x_j)$ equals $1$ whereas the anchored-box indicator
$\mathbf{1}_{[0, y(U))}(x)$ vanishes because $x_1 = 2 \notin [0, 1)$. -/
theorem exists_not_prod_thirdIndicator_eq_indicator_anchoredBox_outside_unitCube :
    ∃ (x : Fin 2 → ℝ) (U : Finset (Fin 2)), x ∉ unitCube 2 ∧
      ∏ j ∈ U, thirdIndicator (x j) ≠ (anchoredBox (thirdBoxCorner U)).indicator 1 x := by
  refine ⟨![0, 2], {0}, ?_, ?_⟩
  · intro hmem
    have h1 := (mem_unitCube.mp hmem 1).2
    norm_num at h1
  · have hnot : (![0, 2] : Fin 2 → ℝ) ∉ anchoredBox (thirdBoxCorner ({0} : Finset (Fin 2))) := by
      intro hmem
      have h1 := (mem_anchoredBox_iff.mp hmem 1).2
      have hcorner : thirdBoxCorner ({0} : Finset (Fin 2)) 1 = 1 := by simp [thirdBoxCorner_apply]
      rw [hcorner] at h1
      norm_num at h1
    rw [Finset.prod_singleton, Set.indicator_of_notMem hnot]
    simp only [Matrix.cons_val_zero]
    rw [thirdIndicator_of_mem ⟨le_rfl, by norm_num⟩]
    exact one_ne_zero

/-- Tensor-product step function $\phi_S(x) = \prod_{j \in S} h(x_j)$ indexed by a coordinate
subset $S \subseteq \mathrm{Fin}\,d$. -/
noncomputable def tensorThirdStep {d : ℕ} (S : Finset (Fin d)) (x : Fin d → ℝ) : ℝ :=
  ∏ j ∈ S, centredThirdStep (x j)

theorem tensorThirdStep_def {d : ℕ} (S : Finset (Fin d)) (x : Fin d → ℝ) :
    tensorThirdStep S x = ∏ j ∈ S, centredThirdStep (x j) := rfl

@[simp, grind =] theorem tensorThirdStep_empty {d : ℕ} (x : Fin d → ℝ) :
    tensorThirdStep ∅ x = 1 := by
  simp [tensorThirdStep_def]

/-- Pointwise square identity $\phi_S(x)^2 = \prod_{j \in S} h(x_j)^2$. -/
theorem tensorThirdStep_sq {d : ℕ} (S : Finset (Fin d)) (x : Fin d → ℝ) :
    (tensorThirdStep S x) ^ 2 = ∏ j ∈ S, (centredThirdStep (x j)) ^ 2 := by
  rw [tensorThirdStep_def, Finset.prod_pow]

/-- `tensorThirdStep S` is Borel-measurable on $\mathbb{R}^d$. -/
@[fun_prop] theorem measurable_tensorThirdStep {d : ℕ} (S : Finset (Fin d)) :
    Measurable (tensorThirdStep S) :=
  S.measurable_prod fun j _ ↦ measurable_centredThirdStep.comp (measurable_pi_apply j)

private lemma setIntegral_unitCube_prod {d : ℕ} (f : Fin d → ℝ → ℝ) :
    (∫ x in unitCube d, ∏ j : Fin d, f j (x j)) =
      ∏ j : Fin d, ∫ t in Set.Ico (0 : ℝ) 1, f j t := by
  rw [unitCube_def, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

private lemma integrableOn_unitCube_prod {d : ℕ} {f : Fin d → ℝ → ℝ}
    (hf : ∀ j, IntegrableOn (f j) (Set.Ico (0 : ℝ) 1)) :
    IntegrableOn (fun x ↦ ∏ j : Fin d, f j (x j)) (unitCube d) := by
  rw [IntegrableOn, unitCube_def, volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod hf

/-- `tensorThirdStep S` is Lebesgue-integrable on the half-open unit cube $[0, 1)^d$. -/
theorem integrableOn_tensorThirdStep_unitCube {d : ℕ} (S : Finset (Fin d)) :
    IntegrableOn (tensorThirdStep S) (unitCube d) := by
  have hfin : volume (Set.Ico (0 : ℝ) 1) ≠ ⊤ := by rw [Real.volume_Ico]; simp
  let f : Fin d → ℝ → ℝ := fun j t ↦ if j ∈ S then centredThirdStep t else 1
  have heq : tensorThirdStep S = fun x ↦ ∏ j : Fin d, f j (x j) := by
    ext x
    simp [tensorThirdStep_def, f]
  rw [heq]
  refine integrableOn_unitCube_prod fun j ↦ ?_
  by_cases hj : j ∈ S
  · simpa [f, hj] using integrableOn_centredThirdStep_Ico
  · simp only [f, hj, ↓reduceIte]
    exact integrableOn_const hfin

/-- For every nonempty subset $S \subseteq \mathrm{Fin}\,d$, `tensorThirdStep S` has mean zero on
$[0, 1)^d$: $\int_{[0, 1)^d} \phi_S(x)\, dx = 0$. -/
theorem setIntegral_tensorThirdStep_unitCube {d : ℕ} {S : Finset (Fin d)} (hS : S.Nonempty) :
    ∫ x in unitCube d, tensorThirdStep S x = 0 := by
  let f : Fin d → ℝ → ℝ := fun j t ↦ if j ∈ S then centredThirdStep t else 1
  have heq : tensorThirdStep S = fun x ↦ ∏ j : Fin d, f j (x j) := by
    ext x
    simp [tensorThirdStep_def, f]
  rw [heq, setIntegral_unitCube_prod]
  obtain ⟨j₀, hj₀⟩ := hS
  refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
  simpa [f, hj₀] using setIntegral_centredThirdStep_Ico

/-- For every subset $S \subseteq \mathrm{Fin}\,d$, `tensorThirdStep S` has unit $L_2$ norm on
$[0, 1)^d$: $\int_{[0, 1)^d} \phi_S(x)^2\, dx = 1$. -/
theorem setIntegral_tensorThirdStep_sq_unitCube {d : ℕ} (S : Finset (Fin d)) :
    ∫ x in unitCube d, (tensorThirdStep S x) ^ 2 = 1 := by
  let f : Fin d → ℝ → ℝ := fun j t ↦ if j ∈ S then (centredThirdStep t) ^ 2 else 1
  have heq : (fun x ↦ (tensorThirdStep S x) ^ 2) = fun x ↦ ∏ j : Fin d, f j (x j) := by
    ext x
    rw [tensorThirdStep_sq]
    simp [f]
  rw [heq, setIntegral_unitCube_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  by_cases hj : j ∈ S
  · simpa [f, hj] using setIntegral_centredThirdStep_sq_Ico
  · simp [f, hj, measureReal_def, Real.volume_Ico]

/-- Continuous Gram-matrix orthonormality on $[0, 1)^d$: for all coordinate subsets
$S, T \subseteq \mathrm{Fin}\,d$, $\int_{[0, 1)^d} \phi_S(x) \phi_T(x)\, dx = \delta_{S, T}$. -/
theorem setIntegral_tensorThirdStep_mul_unitCube {d : ℕ} (S T : Finset (Fin d)) :
    (∫ x in unitCube d, tensorThirdStep S x * tensorThirdStep T x) =
      if S = T then 1 else 0 := by
  let f : Fin d → ℝ → ℝ := fun j t ↦
    (if j ∈ S then centredThirdStep t else 1) * (if j ∈ T then centredThirdStep t else 1)
  have heq : (fun x ↦ tensorThirdStep S x * tensorThirdStep T x) =
      fun x ↦ ∏ j : Fin d, f j (x j) := by
    ext x
    simp only [f, Finset.prod_mul_distrib]
    simp [tensorThirdStep_def]
  rw [heq, setIntegral_unitCube_prod]
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    by_cases hj : j ∈ S
    · simpa [f, hj, sq] using setIntegral_centredThirdStep_sq_Ico
    · simp [f, hj, measureReal_def, Real.volume_Ico]
  · simp only [hST, ↓reduceIte]
    have hdiff : ¬(S ⊆ T ∧ T ⊆ S) := fun ⟨h1, h2⟩ ↦ hST (Finset.Subset.antisymm h1 h2)
    push Not at hdiff
    by_cases hsub : S ⊆ T
    · obtain ⟨j₀, hj₀T, hj₀S⟩ := Finset.not_subset.mp (hdiff hsub)
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      simpa [f, hj₀S, hj₀T] using setIntegral_centredThirdStep_Ico
    · obtain ⟨j₀, hj₀S, hj₀T⟩ := Finset.not_subset.mp hsub
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      simpa [f, hj₀S, hj₀T] using setIntegral_centredThirdStep_Ico

end TensorStepFunctions

/-! ### 4. Diagonal and Off-Diagonal Empirical Inner-Product Error Bounds -/

section DiscrepancyErrorBounds

private lemma prod_affine_eq_sum_powerset {ι : Type*} [DecidableEq ι]
    (W : Finset ι) (a b u : ι → ℝ) :
    (∏ j ∈ W, (a j * u j + b j)) =
      ∑ U ∈ W.powerset, ((∏ j ∈ U, a j) * (∏ j ∈ W \ U, b j)) * (∏ j ∈ U, u j) := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  ring

private lemma sum_abs_powerset_prod_eq {ι : Type*} [DecidableEq ι]
    (W : Finset ι) (a b : ι → ℝ) :
    (∑ U ∈ W.powerset, |(∏ j ∈ U, a j) * (∏ j ∈ W \ U, b j)|) =
      ∏ j ∈ W, (|a j| + |b j|) := by
  simp_rw [abs_mul, Finset.abs_prod]
  exact (Finset.prod_add (fun j ↦ |a j|) (fun j ↦ |b j|) W).symm

private lemma sum_powerset_eq_empty_add_filter_nonempty {α : Type*}
    (W : Finset α) (q : Finset α → ℝ) :
    (∑ U ∈ W.powerset, q U) = q ∅ + ∑ U ∈ W.powerset with U.Nonempty, q U := by
  classical
  have hemp : W.powerset.filter (fun U ↦ ¬U.Nonempty) = {∅} := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
      Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Finset.empty_subset W, h⟩⟩
  rw [← Finset.sum_filter_add_sum_filter_not W.powerset Finset.Nonempty q, hemp,
    Finset.sum_singleton, add_comm]

private lemma abs_empiricalMean_sub_setIntegral_of_affine_prod_le {N d : ℕ} (hN : 1 ≤ N)
    {P : Fin N → Fin d → ℝ} (hP : ∀ n, P n ∈ unitCube d) (W : Finset (Fin d))
    (a b : Fin d → ℝ) {F : (Fin d → ℝ) → ℝ}
    (hF : ∀ x ∈ unitCube d, F x = ∏ j ∈ W, (a j * thirdIndicator (x j) + b j)) :
    |(1 / (N : ℝ)) * (∑ n : Fin N, F (P n)) - ∫ x in unitCube d, F x| ≤
      (∏ j ∈ W, (|a j| + |b j|)) * starDiscrepancy P := by
  classical
  let coeff : Finset (Fin d) → ℝ := fun U ↦ (∏ j ∈ U, a j) * (∏ j ∈ W \ U, b j)
  let K : Finset (Finset (Fin d)) := W.powerset.filter Finset.Nonempty
  let G : (Fin d → ℝ) → ℝ := fun x ↦
    coeff ∅ + ∑ U : {U // U ∈ K}, coeff U.1 *
      (anchoredBox (thirdBoxCorner U.1)).indicator (1 : (Fin d → ℝ) → ℝ) x
  have hFG : ∀ x ∈ unitCube d, F x = G x := fun x hx ↦ by
    rw [hF x hx, prod_affine_eq_sum_powerset]
    have hcongr : (∑ U ∈ W.powerset, coeff U * (∏ j ∈ U, thirdIndicator (x j))) =
        ∑ U ∈ W.powerset, coeff U *
          (anchoredBox (thirdBoxCorner U)).indicator (1 : (Fin d → ℝ) → ℝ) x :=
      Finset.sum_congr rfl fun U _ ↦ by rw [prod_thirdIndicator_eq_indicator_anchoredBox U hx]
    rw [hcongr, sum_powerset_eq_empty_add_filter_nonempty]
    have h0 : (anchoredBox (thirdBoxCorner (∅ : Finset (Fin d)))).indicator
        (1 : (Fin d → ℝ) → ℝ) x = 1 := by
      rw [← prod_thirdIndicator_eq_indicator_anchoredBox ∅ hx, Finset.prod_empty]
    rw [h0, mul_one]
    congr 1
    exact (K.sum_attach fun U ↦
      coeff U * (anchoredBox (thirdBoxCorner U)).indicator (1 : (Fin d → ℝ) → ℝ) x).symm
  have hemp : (∑ n : Fin N, F (P n)) = ∑ n : Fin N, G (P n) :=
    Finset.sum_congr rfl fun n _ ↦ hFG (P n) (hP n)
  have hint : (∫ x in unitCube d, F x) = ∫ x in unitCube d, G x :=
    setIntegral_congr_fun (measurableSet_unitCube d) hFG
  rw [hemp, hint]
  have htr := abs_empiricalMean_sub_setIntegral_anchoredBox_fintype_le hN P (coeff ∅)
    (fun U : {U // U ∈ K} ↦ coeff U.1) (fun U : {U // U ∈ K} ↦ thirdBoxCorner U.1)
    (fun U ↦ thirdBoxCorner_mem_closedUnitCube U.1)
  refine htr.trans ?_
  rw [mul_comm (starDiscrepancy P)]
  refine mul_le_mul_of_nonneg_right ?_ (starDiscrepancy_nonneg P)
  have hsub_sum : (∑ U : {U // U ∈ K}, |coeff U.1|) = ∑ U ∈ K, |coeff U| :=
    K.sum_attach fun U ↦ |coeff U|
  rw [hsub_sum, ← sum_abs_powerset_prod_eq W a b]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ abs_nonneg _

/-- Diagonal empirical Gram-matrix error bound: for every nonempty configuration
$P : \mathrm{Fin}\,N \to \mathrm{Fin}\,d \to \mathbb{R}$ in $[0, 1)^d$ and every coordinate subset
$S \subseteq \mathrm{Fin}\,d$,
$\left|\frac{1}{N} \sum_{n=1}^N \phi_S(P_n)^2 - 1\right| \le 2^{|S|} D_N^*(P)$. -/
theorem abs_empiricalMean_tensorThirdStep_sq_sub_one_le {N d : ℕ} (hN : 1 ≤ N)
    {P : Fin N → Fin d → ℝ} (hP : ∀ n, P n ∈ unitCube d) (S : Finset (Fin d)) :
    |(1 / (N : ℝ)) * (∑ n : Fin N, (tensorThirdStep S (P n)) ^ 2) - 1| ≤
      (2 : ℝ) ^ S.card * starDiscrepancy P := by
  have hbound := abs_empiricalMean_sub_setIntegral_of_affine_prod_le hN hP S
    (fun _ ↦ (3 / 2 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) (F := fun x ↦ (tensorThirdStep S x) ^ 2)
    (fun x _ ↦ by
      rw [tensorThirdStep_sq]
      exact Finset.prod_congr rfl fun j _ ↦ centredThirdStep_sq (x j))
  rw [setIntegral_tensorThirdStep_sq_unitCube S] at hbound
  refine hbound.trans_eq ?_
  congr 1
  rw [Finset.prod_const]
  norm_num

private lemma tensorThirdStep_mul_eq_prod_union {d : ℕ} (S T : Finset (Fin d)) (x : Fin d → ℝ) :
    tensorThirdStep S x * tensorThirdStep T x =
      ∏ j ∈ S ∪ T, if j ∈ S ∩ T then (centredThirdStep (x j)) ^ 2 else centredThirdStep (x j) := by
  classical
  let f : Fin d → ℝ := fun j ↦
    if j ∈ S ∩ T then (centredThirdStep (x j)) ^ 2 else centredThirdStep (x j)
  have hS : ∏ j ∈ S, centredThirdStep (x j) =
      (∏ j ∈ S ∩ T, centredThirdStep (x j)) * ∏ j ∈ S \ T, centredThirdStep (x j) :=
    (Finset.prod_inter_mul_prod_sdiff S T fun j ↦ centredThirdStep (x j)).symm
  have hT : ∏ j ∈ T, centredThirdStep (x j) =
      (∏ j ∈ S ∩ T, centredThirdStep (x j)) * ∏ j ∈ T \ S, centredThirdStep (x j) := by
    rw [Finset.inter_comm]
    exact (Finset.prod_inter_mul_prod_sdiff T S fun j ↦ centredThirdStep (x j)).symm
  have hunion : S ∪ T = (S ∩ T) ∪ ((S \ T) ∪ (T \ S)) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj₁ : Disjoint (S ∩ T) ((S \ T) ∪ (T \ S)) := by
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    rcases Finset.mem_union.mp hj₂ with hj₂ | hj₂
    · exact (Finset.mem_sdiff.mp hj₂).2 (Finset.mem_inter.mp hj₁).2
    · exact (Finset.mem_sdiff.mp hj₂).2 (Finset.mem_inter.mp hj₁).1
  have hdisj₂ : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
      (Finset.mem_sdiff.mp hj₁).2 (Finset.mem_sdiff.mp hj₂).1
  symm
  calc
    ∏ j ∈ S ∪ T, f j
      = (∏ j ∈ S ∩ T, f j) * ((∏ j ∈ S \ T, f j) * (∏ j ∈ T \ S, f j)) := by
        rw [hunion, Finset.prod_union hdisj₁, Finset.prod_union hdisj₂]
    _ = (∏ j ∈ S ∩ T, (centredThirdStep (x j)) ^ 2) *
          ((∏ j ∈ S \ T, centredThirdStep (x j)) * (∏ j ∈ T \ S, centredThirdStep (x j))) := by
        congr 1
        · exact Finset.prod_congr rfl fun j hj ↦ by simp only [f, hj, ↓reduceIte]
        · congr 1
          · exact Finset.prod_congr rfl fun j hj ↦ by
              have hni : j ∉ S ∩ T := fun hi ↦
                (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mp hi).2
              simp only [f, hni, ↓reduceIte]
          · exact Finset.prod_congr rfl fun j hj ↦ by
              have hni : j ∉ S ∩ T := fun hi ↦
                (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mp hi).1
              simp only [f, hni, ↓reduceIte]
    _ = tensorThirdStep S x * tensorThirdStep T x := by
        rw [tensorThirdStep_def, tensorThirdStep_def, hS, hT]
        have hsq : ∏ j ∈ S ∩ T, (centredThirdStep (x j)) ^ 2 =
            (∏ j ∈ S ∩ T, centredThirdStep (x j)) * ∏ j ∈ S ∩ T, centredThirdStep (x j) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ ↦ sq _
        rw [hsq]
        ring

private lemma abs_three_div_sqrt_two_add_abs_neg_one_div_sqrt_two :
    |3 / Real.sqrt 2| + |-1 / Real.sqrt 2| = 2 * Real.sqrt 2 := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [abs_of_pos (div_pos (by norm_num) hpos), abs_div, abs_neg, abs_one, abs_of_pos hpos]
  field_simp [hpos.ne']
  nlinarith [sq_sqrt_two]

/-- Off-diagonal empirical Gram-matrix error bound: for every nonempty configuration
$P : \mathrm{Fin}\,N \to \mathrm{Fin}\,d \to \mathbb{R}$ in $[0, 1)^d$ and any two distinct
$m$-element coordinate subsets $S, T \subseteq \mathrm{Fin}\,d$,
$\left|\frac{1}{N} \sum_{n=1}^N \phi_S(P_n) \phi_T(P_n)\right| \le 8^m D_N^*(P)$. -/
theorem abs_empiricalMean_tensorThirdStep_mul_le {N d m : ℕ} (hN : 1 ≤ N)
    {P : Fin N → Fin d → ℝ} (hP : ∀ n, P n ∈ unitCube d)
    {S T : Finset (Fin d)} (hS : S.card = m) (hT : T.card = m) (hST : S ≠ T) :
    |(1 / (N : ℝ)) * (∑ n : Fin N, tensorThirdStep S (P n) * tensorThirdStep T (P n))| ≤
      (8 : ℝ) ^ m * starDiscrepancy P := by
  classical
  have hint_zero : ∫ x in unitCube d, tensorThirdStep S x * tensorThirdStep T x = 0 := by
    rw [setIntegral_tensorThirdStep_mul_unitCube]
    simp [hST]
  rw [← sub_zero ((1 / (N : ℝ)) * ∑ n : Fin N, tensorThirdStep S (P n) * tensorThirdStep T (P n)),
    ← hint_zero]
  let a : Fin d → ℝ := fun j ↦ if j ∈ S ∩ T then 3 / 2 else 3 / Real.sqrt 2
  let b : Fin d → ℝ := fun j ↦ if j ∈ S ∩ T then 1 / 2 else -1 / Real.sqrt 2
  have hbound := abs_empiricalMean_sub_setIntegral_of_affine_prod_le hN hP (S ∪ T) a b
    (F := fun x ↦ tensorThirdStep S x * tensorThirdStep T x)
    (fun x _ ↦ by
      rw [tensorThirdStep_mul_eq_prod_union]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ S ∩ T
      · simp only [a, b, hj, ↓reduceIte, centredThirdStep_sq]
      · simp only [a, b, hj, ↓reduceIte, centredThirdStep_eq_linearComb])
  refine hbound.trans (mul_le_mul_of_nonneg_right ?_ (starDiscrepancy_nonneg P))
  have hcoord : ∀ j : Fin d, |a j| + |b j| = if j ∈ S ∩ T then 2 else 2 * Real.sqrt 2 := fun j ↦ by
    by_cases hj : j ∈ S ∩ T
    · simp only [a, b, hj, ↓reduceIte]
      norm_num
    · simp only [a, b, hj, ↓reduceIte]
      exact abs_three_div_sqrt_two_add_abs_neg_one_div_sqrt_two
  simp_rw [hcoord]
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter]
  have hinter : (S ∪ T) ∩ (S ∩ T) = S ∩ T := by
    ext j
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  have hcompl : (S ∪ T).filter (fun j ↦ j ∉ S ∩ T) = (S \ T) ∪ (T \ S) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
      (Finset.mem_sdiff.mp hj₁).2 (Finset.mem_sdiff.mp hj₂).1
  rw [hinter, hcompl, Finset.prod_const, Finset.prod_const, Finset.card_union_of_disjoint hdisj]
  have hdiff_eq : (S \ T).card = (T \ S).card := Finset.card_sdiff_comm (hS.trans hT.symm)
  have hsum_card : (S ∩ T).card + (T \ S).card = m := by
    rw [← hdiff_eq, Finset.card_inter_add_card_sdiff, hS]
  have hsqrt_sq : (2 * Real.sqrt 2) ^ 2 = (8 : ℝ) := by nlinarith [sq_sqrt_two]
  rw [hdiff_eq, ← two_mul, pow_mul, hsqrt_sq]
  calc
    (2 : ℝ) ^ (S ∩ T).card * (8 : ℝ) ^ (T \ S).card
      ≤ (8 : ℝ) ^ (S ∩ T).card * (8 : ℝ) ^ (T \ S).card := by gcongr; norm_num
    _ = (8 : ℝ) ^ m := by rw [← pow_add, hsum_card]

end DiscrepancyErrorBounds

end Papers.arxiv_2607_23571
