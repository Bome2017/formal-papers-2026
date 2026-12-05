module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aled Williams, "Mixed Minkowski-Covering
   Inequalities for Convex Bodies and Lattices", arXiv:2606.06291,
   https://arxiv.org/abs/2606.06291. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.MahlerTransference
public import Papers.arxiv_2606_06291.MainTheorem

import Mathlib.Algebra.Order.Round
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Sharpness Families, Examples, and Comparison with Jarník–Minkowski

Formalization of Section 1 (Examples 1–3) and Section 4 (Sharpness and Comparison) of
`arXiv:2606.06291` ("Mixed Minkowski-Covering Inequalities for Convex Bodies and Lattices" by
Aled Williams):

- **Section 1 Examples 1–3**: successive minima and covering radius of $[-1, 1]^n$ and $B_2^n$
  with respect to $\mathbb{Z}^n$.
- **Section 4.1 Endpoint Sharpness (`sharpness_endpoint_zero`, `sharpness_endpoint_finrank`)**:
  exact equality in Theorem 1 at $r = 0$ for $[-\frac{1}{2}, \frac{1}{2}]^n$ and at $r = n$ for
  the cross-polytope $\{x \in \mathbb{R}^n : \|x\|_1 \le 1\}$ with $\Lambda = \mathbb{Z}^n$.
- **Section 4.2 Sharp Intermediate Family (`sharpBody`, `sharpness_intermediate_family`,
  `sharpness_J_3_1_3`)**: for $0 < r < n$ and $T \ge 1$, the convex body
  $$J_{n, r, T} = \left\{(x, y) \in \mathbb{R}^r \times \mathbb{R}^{n-r} :
    \frac{\|x\|_1}{T} + \|y\|_\infty \le 1\right\}$$
  has $\lambda_1 = \cdots = \lambda_r = 1/T$, $\rho_{L_r} = 1/2$, and
  $\mathrm{vol}_n(J_{n, r, T}) = \frac{2^n T^r (n-r)!}{n!}$, achieving exact equality in
  Theorem 1 (illustrated in Figure 1 by $J_{3, 1, 3}$).
- **Section 4.3 Covering-Radius Form (`gauge_sharpBody`, `coveringRadius_sharpBody`,
  `tendsto_sharpBody_coveringRadius_ratio`)**: $\mu(J_{n, r, T}, \mathbb{Z}^n) =
  \frac{1}{2}(1 + r/T)$ and the ratio of the two sides of Corollary 2 equals
  $(1 + r/T)^{n-r} \to 1$ as $T \to \infty$.
- **Section 4.4 Comparison with Jarník–Minkowski (`jarnik_minkowski_bound`,
  `corollary_improves_jarnik_minkowski`)**: Corollary 2 improves the direct Jarník–Minkowski
  estimate by the factor $(n - r)!$.

## Main declarations

- `Papers.«arxiv-2606.06291».example_unitCube_successiveMin`
- `Papers.«arxiv-2606.06291».example_unitCube_coveringRadius`
- `Papers.«arxiv-2606.06291».example_unitBall_coveringRadius`
- `Papers.«arxiv-2606.06291».sharpness_endpoint_zero`
- `Papers.«arxiv-2606.06291».sharpness_endpoint_finrank`
- `Papers.«arxiv-2606.06291».sharpBody`
- `Papers.«arxiv-2606.06291».volume_real_sharpBody`
- `Papers.«arxiv-2606.06291».sharpness_intermediate_family`
- `Papers.«arxiv-2606.06291».sharpness_J_3_1_3`
- `Papers.«arxiv-2606.06291».coveringRadius_sharpBody`
- `Papers.«arxiv-2606.06291».tendsto_sharpBody_coveringRadius_ratio`
- `Papers.«arxiv-2606.06291».jarnik_minkowski_bound`
- `Papers.«arxiv-2606.06291».corollary_improves_jarnik_minkowski`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.06291`), Section 1
(Examples 1–3) and Section 4 (Subsections 4.1–4.4).
-/

public section

open Filter MeasureTheory Module Set Submodule
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2606_06291

section IntroExamplesAndEndpoints

private lemma covolume_stdEuclideanLattice (n : ℕ) :
    ZLattice.covolume (ZLattice.stdEuclideanLattice n) volume = 1 := by
  let o := EuclideanSpace.basisFun (Fin n) ℝ
  have hL : ZLattice.stdEuclideanLattice n = Submodule.span ℤ (Set.range o.toBasis) := by
    rw [ZLattice.stdEuclideanLattice_def, OrthonormalBasis.coe_toBasis]
  have hFD : IsAddFundamentalDomain (ZLattice.stdEuclideanLattice n)
      (ZSpan.fundamentalDomain o.toBasis) volume := by
    rw [hL]
    exact ZSpan.isAddFundamentalDomain o.toBasis volume
  rw [ZLattice.covolume_eq_measure_fundamentalDomain (ZLattice.stdEuclideanLattice n) volume hFD,
    measureReal_def, o.volume_fundamentalDomain, ENNReal.toReal_one]

private lemma single_mem_stdEuclideanLattice {n : ℕ} (i : Fin n) :
    (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) ∈
      ZLattice.stdEuclideanLattice n :=
  ZLattice.mem_stdEuclideanLattice_iff.2 fun j ↦ by
    by_cases hji : j = i
    · subst hji; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [hji]⟩

/-- **Example 1** (Section 1): all successive minima of `[-1, 1]^n` with respect to `ℤ^n`
equal `1`. -/
theorem example_unitCube_successiveMin (n : ℕ)
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    ZLattice.successiveMin (ZLattice.stdEuclideanLattice n)
      (ConvexBody.euclideanUnitCube n) i = 1 := by
  rw [ZLattice.stdEuclideanLattice_def, ZLattice.successiveMin_euclideanUnitCube]

/-- **Example 2** (Section 1): the covering radius of `[-1, 1]^n` with respect to `ℤ^n`
(`n ≥ 1`) equals `1 / 2`. -/
theorem example_unitCube_coveringRadius {n : ℕ} (hn : 0 < n) :
    ZLattice.coveringRadius (ZLattice.stdEuclideanLattice n)
      (ConvexBody.euclideanUnitCube n) = 1 / 2 :=
  ZLattice.coveringRadius_stdEuclideanLattice_euclideanUnitCube hn

/-- **Example 3** (Section 1): the covering radius of the unit Euclidean ball `B_2^n` with respect
to `ℤ^n` equals `√n / 2`. -/
theorem example_unitBall_coveringRadius (n : ℕ) :
    ZLattice.coveringRadius (ZLattice.stdEuclideanLattice n)
      (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 zero_le_one) = Real.sqrt n / 2 :=
  ZLattice.coveringRadius_stdEuclideanLattice_unitClosedBall n

/-- **Section 4.1 (`r = 0` endpoint sharpness)**: for `K = [-1/2, 1/2]^n` and `Λ = ℤ^n` (`n ≥ 1`),
`μ(K, ℤ^n) = 1`, `vol_n(K) = 1`, `det(ℤ^n) = 1`, and equality holds in Corollary 2 at `r = 0`. -/
theorem sharpness_endpoint_zero {n : ℕ} (hn : 0 < n) :
    let K : ConvexBody (EuclideanSpace ℝ (Fin n)) :=
      (1 / 2 : ℝ) • ConvexBody.euclideanUnitCube n
    let L := ZLattice.stdEuclideanLattice n
    ZLattice.coveringRadius L K = 1 ∧
    volume.real (K : Set (EuclideanSpace ℝ (Fin n))) = 1 ∧
    ZLattice.covolume L volume = 1 ∧
    ((2 : ℝ) ^ (0 : ℕ) * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 0).factorial : ℝ) /
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n))).factorial : ℝ)) *
      (ZLattice.covolume L volume / volume.real (K : Set (EuclideanSpace ℝ (Fin n)))) =
    (∏ j : Fin 0, ZLattice.successiveMin L K
        ⟨j, lt_of_lt_of_le j.isLt (Nat.zero_le _)⟩) *
      ZLattice.coveringRadius L K ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 0) := by
  intro K L
  have hcovR : ZLattice.coveringRadius L K = 1 := by
    dsimp [K, L]
    rw [ZLattice.coveringRadius_smul _ _ (by norm_num : (0 : ℝ) < 1 / 2),
      ZLattice.coveringRadius_stdEuclideanLattice_euclideanUnitCube hn]
    norm_num
  have hvol : volume.real (K : Set (EuclideanSpace ℝ (Fin n))) = 1 := by
    rw [ConvexBody.coe_smul, measureReal_def,
      Measure.addHaar_smul_of_nonneg volume (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def,
      ConvexBody.volume_real_euclideanUnitCube, finrank_euclideanSpace_fin, ← mul_pow]
    norm_num
  have hdet : ZLattice.covolume L volume = 1 := covolume_stdEuclideanLattice n
  refine ⟨hcovR, hvol, hdet, ?_⟩
  simp only [finrank_euclideanSpace_fin, Nat.sub_zero, pow_zero, one_mul, Finset.univ_eq_empty,
    Finset.prod_empty, hcovR, hvol, hdet, div_one, one_pow, mul_one]
  have hfact : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact div_self hfact

/-- **Section 4.1 (`r = n` endpoint sharpness)**: for the cross-polytope
`K = {x ∈ ℝ^n : ‖x‖_1 ≤ 1}` and `Λ = ℤ^n`, `λ_i(K, ℤ^n) = 1` for all `i`,
`vol_n(K) = 2^n / n!`, `det(ℤ^n) = 1`, and equality holds in Theorem 1 at `r = n`. -/
theorem sharpness_endpoint_finrank (n : ℕ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    let K := ConvexBody.euclideanUnitCrosspolytope n
    let L := ZLattice.stdEuclideanLattice n
    let d := Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
    (∀ i : Fin d, ZLattice.successiveMin L K i = 1) ∧
    volume.real (K : Set (EuclideanSpace ℝ (Fin n))) = (2 : ℝ) ^ n / n.factorial ∧
    ZLattice.covolume L volume = 1 ∧
    ((2 : ℝ) ^ d * ((d - d).factorial : ℝ) / (d.factorial : ℝ)) *
      (ZLattice.covolume L volume / volume.real (K : Set (EuclideanSpace ℝ (Fin n)))) =
    (∏ j : Fin d, ZLattice.successiveMin L K j) *
      quotientCoveringRadius L K V ^ (d - d) := by
  intro K L d
  have hmin : ∀ i : Fin d, ZLattice.successiveMin L K i = 1 := fun i ↦ by
    dsimp [K, L]
    rw [ZLattice.stdEuclideanLattice_def, ZLattice.successiveMin_euclideanUnitCrosspolytope]
  have hvol : volume.real (K : Set (EuclideanSpace ℝ (Fin n))) = (2 : ℝ) ^ n / n.factorial :=
    ConvexBody.volume_real_euclideanUnitCrosspolytope n
  have hdet : ZLattice.covolume L volume = 1 := covolume_stdEuclideanLattice n
  have hd : d = n := finrank_euclideanSpace_fin
  have h2_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hfact_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  refine ⟨hmin, hvol, hdet, ?_⟩
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero, hmin,
    Finset.prod_const_one, hdet, hvol]
  rw [hd]
  field_simp [h2_ne, hfact_ne]

end IntroExamplesAndEndpoints

section IntermediateSharpnessFamily

/-- The $\ell_\infty$-norm of the trailing $n - r$ coordinates of $x \in \mathbb{R}^n$ for
`r < n`. -/
def yInfNorm (n r : ℕ) (hrn : r < n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    fun j : Fin (n - r) ↦ |x ⟨r + j, by omega⟩|

lemma yInfNorm_nonneg (n r : ℕ) (hrn : r < n) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ yInfNorm n r hrn x :=
  (abs_nonneg _).trans (Finset.le_sup' (fun j : Fin (n - r) ↦ |x ⟨r + j, by omega⟩|)
    (Finset.mem_univ ⟨0, by omega⟩))

lemma abs_tail_le_yInfNorm (n r : ℕ) (hrn : r < n) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin (n - r)) : |x ⟨r + j, by omega⟩| ≤ yInfNorm n r hrn x :=
  Finset.le_sup' (fun j : Fin (n - r) ↦ |x ⟨r + j, by omega⟩|) (Finset.mem_univ j)

lemma yInfNorm_le_iff {n r : ℕ} {hrn : r < n} {x : EuclideanSpace ℝ (Fin n)} {c : ℝ} :
    yInfNorm n r hrn x ≤ c ↔ ∀ j : Fin (n - r), |x ⟨r + j, by omega⟩| ≤ c :=
  ⟨fun h j ↦ (Finset.sup'_le_iff _ _).1 h j (Finset.mem_univ j),
    fun h ↦ (Finset.sup'_le_iff _ _).2 fun j _ ↦ h j⟩

@[simp]
lemma yInfNorm_zero (n r : ℕ) (hrn : r < n) : yInfNorm n r hrn 0 = 0 :=
  le_antisymm (yInfNorm_le_iff.2 fun _ ↦ by simp) (yInfNorm_nonneg n r hrn 0)

@[simp]
lemma yInfNorm_neg (n r : ℕ) (hrn : r < n) (x : EuclideanSpace ℝ (Fin n)) :
    yInfNorm n r hrn (-x) = yInfNorm n r hrn x := by
  simp [yInfNorm]

lemma yInfNorm_add_le (n r : ℕ) (hrn : r < n) (x y : EuclideanSpace ℝ (Fin n)) :
    yInfNorm n r hrn (x + y) ≤ yInfNorm n r hrn x + yInfNorm n r hrn y := by
  refine yInfNorm_le_iff.2 fun j ↦ ?_
  calc |(x + y) ⟨r + j, by omega⟩|
      = |x ⟨r + j, by omega⟩ + y ⟨r + j, by omega⟩| := rfl
    _ ≤ |x ⟨r + j, by omega⟩| + |y ⟨r + j, by omega⟩| := abs_add_le _ _
    _ ≤ yInfNorm n r hrn x + yInfNorm n r hrn y :=
        add_le_add (abs_tail_le_yInfNorm n r hrn x j) (abs_tail_le_yInfNorm n r hrn y j)

lemma yInfNorm_smul_of_nonneg (n r : ℕ) (hrn : r < n) {c : ℝ} (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ (Fin n)) :
    yInfNorm n r hrn (c • x) = c * yInfNorm n r hrn x := by
  refine le_antisymm (yInfNorm_le_iff.2 fun j ↦ ?_) ?_
  · calc |(c • x) ⟨r + j, by omega⟩|
        = c * |x ⟨r + j, by omega⟩| := by
            rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
      _ ≤ c * yInfNorm n r hrn x :=
            mul_le_mul_of_nonneg_left (abs_tail_le_yInfNorm n r hrn x j) hc
  · rcases hc.eq_or_lt with rfl | hc_pos
    · simp
    · rw [← le_div_iff₀' hc_pos]
      refine yInfNorm_le_iff.2 fun j ↦ ?_
      rw [le_div_iff₀' hc_pos]
      have h := abs_tail_le_yInfNorm n r hrn (c • x) j
      simpa [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc] using h

/-- The radial functional $\Phi_{n, r, T}(x, y) = \frac{\|x\|_1}{T} + \|y\|_\infty$ defining
the intermediate sharpness family $J_{n, r, T}$. -/
noncomputable def sharpFunctional (n r : ℕ) (hrn : r < n) (T : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin r, |x ⟨i, lt_trans i.isLt hrn⟩|) / T + yInfNorm n r hrn x

lemma sharpFunctional_nonneg {n r : ℕ} {hrn : r < n} {T : ℝ} (hT : 0 < T)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ sharpFunctional n r hrn T x :=
  add_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hT.le)
    (yInfNorm_nonneg n r hrn x)

@[simp]
lemma sharpFunctional_zero (n r : ℕ) (hrn : r < n) (T : ℝ) :
    sharpFunctional n r hrn T 0 = 0 := by
  simp [sharpFunctional]

@[simp]
lemma sharpFunctional_neg (n r : ℕ) (hrn : r < n) (T : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sharpFunctional n r hrn T (-x) = sharpFunctional n r hrn T x := by
  simp [sharpFunctional]

lemma sharpFunctional_add_le {n r : ℕ} {hrn : r < n} {T : ℝ} (hT : 0 < T)
    (x y : EuclideanSpace ℝ (Fin n)) :
    sharpFunctional n r hrn T (x + y) ≤
      sharpFunctional n r hrn T x + sharpFunctional n r hrn T y := by
  have hsum : ∑ i : Fin r, |(x + y) ⟨i, lt_trans i.isLt hrn⟩| ≤
      (∑ i : Fin r, |x ⟨i, lt_trans i.isLt hrn⟩|) +
        ∑ i : Fin r, |y ⟨i, lt_trans i.isLt hrn⟩| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ abs_add_le _ _
  have hdiv : (∑ i : Fin r, |(x + y) ⟨i, lt_trans i.isLt hrn⟩|) / T ≤
      (∑ i : Fin r, |x ⟨i, lt_trans i.isLt hrn⟩|) / T +
        (∑ i : Fin r, |y ⟨i, lt_trans i.isLt hrn⟩|) / T := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hsum hT.le
  exact (add_le_add hdiv (yInfNorm_add_le n r hrn x y)).trans_eq
    (by dsimp [sharpFunctional]; ring)

lemma sharpFunctional_smul_of_nonneg {n r : ℕ} {hrn : r < n} {T : ℝ} {c : ℝ} (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ (Fin n)) :
    sharpFunctional n r hrn T (c • x) = c * sharpFunctional n r hrn T x := by
  have hsum : ∑ i : Fin r, |(c • x) ⟨i, lt_trans i.isLt hrn⟩| =
      c * ∑ i : Fin r, |x ⟨i, lt_trans i.isLt hrn⟩| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
  change (∑ i : Fin r, |(c • x) ⟨i, lt_trans i.isLt hrn⟩|) / T + yInfNorm n r hrn (c • x) =
    c * ((∑ i : Fin r, |x ⟨i, lt_trans i.isLt hrn⟩|) / T + yInfNorm n r hrn x)
  rw [hsum, yInfNorm_smul_of_nonneg n r hrn hc, mul_div_assoc, mul_add]

lemma continuous_sharpFunctional (n r : ℕ) (hrn : r < n) (T : ℝ) :
    Continuous (sharpFunctional n r hrn T) := by
  have hsum_cont : ∀ s : Finset (Fin r),
      Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
        ∑ i ∈ s, |x ⟨i, lt_trans i.isLt hrn⟩| := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ))
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      refine (continuous_abs.comp
        ((EuclideanSpace.proj (⟨a, lt_trans a.isLt hrn⟩ : Fin n)).continuous)).add ih
  have : Nonempty (Fin (n - r)) := ⟨⟨0, by omega⟩⟩
  have hsup_cont : ∀ (s : Finset (Fin (n - r))) (hs : s.Nonempty),
      Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
        s.sup' hs fun j ↦ |x ⟨r + j, by omega⟩| := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton j =>
      exact continuous_abs.comp
        ((EuclideanSpace.proj (⟨r + j, by omega⟩ : Fin n)).continuous)
    | @cons j s hj hs ih =>
      have hcons : ∀ x : EuclideanSpace ℝ (Fin n),
          (s.cons j hj).sup' (Finset.cons_nonempty hj) (fun m ↦ |x ⟨r + m, by omega⟩|) =
          |x ⟨r + j, by omega⟩| ⊔ s.sup' hs (fun m ↦ |x ⟨r + m, by omega⟩|) :=
        fun x ↦ Finset.sup'_cons hs _
      simp_rw [hcons]
      exact (continuous_abs.comp
        ((EuclideanSpace.proj (⟨r + j, by omega⟩ : Fin n)).continuous)).max ih
  exact (Continuous.div_const (hsum_cont Finset.univ) T).add
    (hsup_cont Finset.univ Finset.univ_nonempty)

/-- **The sharp intermediate convex body** $J_{n, r, T} = \{(x, y) \in \mathbb{R}^r \times
\mathbb{R}^{n-r} : \frac{\|x\|_1}{T} + \|y\|_\infty \le 1\}$ for $0 < r < n$ and $T \ge 1$
(Section 4.2). -/
noncomputable def sharpBody (n r : ℕ) (hrn : r < n) (T : ℝ) (hT : 1 ≤ T) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) where
  carrier := {z : EuclideanSpace ℝ (Fin n) | sharpFunctional n r hrn T z ≤ 1}
  convex' := by
    intro x hx y hy a b ha hb hab
    rw [mem_ofPred_eq] at hx hy ⊢
    calc sharpFunctional n r hrn T (a • x + b • y)
        ≤ sharpFunctional n r hrn T (a • x) + sharpFunctional n r hrn T (b • y) :=
            sharpFunctional_add_le (by linarith) _ _
      _ = a * sharpFunctional n r hrn T x + b * sharpFunctional n r hrn T y := by
            rw [sharpFunctional_smul_of_nonneg ha, sharpFunctional_smul_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by nlinarith
      _ = 1 := by linarith
  isCompact' := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (continuous_sharpFunctional n r hrn T) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
      (r := (n : ℝ) * T)).subset fun z hz ↦ ?_
    rw [mem_ofPred_eq] at hz
    dsimp [sharpFunctional] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have hT_pos : 0 < T := by linarith
    have hcoord : ∀ k : Fin n, |z k| ≤ T := by
      intro k
      by_cases hk : (k : ℕ) < r
      · have hzk_eq : z k = z ⟨(⟨k, hk⟩ : Fin r), lt_trans (⟨k, hk⟩ : Fin r).isLt hrn⟩ := rfl
        have hle : |z k| ≤ ∑ i : Fin r, |z ⟨i, lt_trans i.isLt hrn⟩| := by
          rw [hzk_eq]
          exact Finset.single_le_sum (f := fun i : Fin r ↦ |z ⟨i, lt_trans i.isLt hrn⟩|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (⟨k, hk⟩ : Fin r))
        have hdiv : (∑ i : Fin r, |z ⟨i, lt_trans i.isLt hrn⟩|) / T ≤ 1 := by
          linarith [yInfNorm_nonneg n r hrn z]
        rw [div_le_one hT_pos] at hdiv
        exact hle.trans hdiv
      · have hk_eq : (⟨r + ((k : ℕ) - r), by omega⟩ : Fin n) = k :=
          Fin.ext (by dsimp only; omega)
        have hle : |z k| ≤ yInfNorm n r hrn z := by
          rw [← hk_eq]
          exact abs_tail_le_yInfNorm n r hrn z ⟨(k : ℕ) - r, by omega⟩
        have hy1 : yInfNorm n r hrn z ≤ 1 := by
          have hsum_nn : 0 ≤ (∑ i : Fin r, |z ⟨i, lt_trans i.isLt hrn⟩|) / T :=
            div_nonneg (Finset.sum_nonneg (f := fun i : Fin r ↦
              |z ⟨i, lt_trans i.isLt hrn⟩|) fun _ _ ↦ abs_nonneg _) hT_pos.le
          linarith
        exact hle.trans (hy1.trans hT)
    rw [EuclideanSpace.norm_eq]
    have hsum_sq : ∑ k : Fin n, ‖z k‖ ^ 2 ≤ ((n : ℝ) * T) ^ 2 := by
      calc ∑ k : Fin n, ‖z k‖ ^ 2
          ≤ ∑ _k : Fin n, T ^ 2 := Finset.sum_le_sum fun k _ ↦ by
              rw [Real.norm_eq_abs]
              exact sq_le_sq' (by linarith [abs_nonneg (z k), hcoord k]) (hcoord k)
        _ = (n : ℝ) * T ^ 2 := by simp
        _ ≤ ((n : ℝ) * T) ^ 2 := by
              have hn1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
                have : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
                exact_mod_cast this
              nlinarith [sq_nonneg T]
    exact (Real.sqrt_le_sqrt hsum_sq).trans_eq (Real.sqrt_sq (by positivity))
  nonempty' := ⟨0, by simp⟩

@[simp, grind =]
lemma mem_sharpBody_iff {n r : ℕ} {hrn : r < n} {T : ℝ} {hT : 1 ≤ T}
    {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ sharpBody n r hrn T hT ↔ sharpFunctional n r hrn T z ≤ 1 := Iff.rfl

lemma sharpBody_symm {n r : ℕ} {hrn : r < n} {T : ℝ} {hT : 1 ≤ T}
    (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ sharpBody n r hrn T hT) :
    -z ∈ sharpBody n r hrn T hT := by
  simpa using hz

lemma zero_mem_interior_sharpBody (n r : ℕ) (hrn : r < n) (T : ℝ) (hT : 1 ≤ T) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (sharpBody n r hrn T hT : Set _) := by
  refine mem_interior.2 ⟨{z | sharpFunctional n r hrn T z < 1},
    fun z hz ↦ mem_sharpBody_iff.2 (le_of_lt hz),
    isOpen_lt (continuous_sharpFunctional n r hrn T) continuous_const, by simp⟩

/-- **Exact gauge of `J_{n, r, T}`** (Section 4.3):
$\|(\boldsymbol{x}, \boldsymbol{y})\|_{J_{n,r,T}} = \frac{\|\boldsymbol{x}\|_1}{T} +
\|\boldsymbol{y}\|_\infty$. -/
theorem gauge_sharpBody (n r : ℕ) (hrn : r < n) (T : ℝ) (hT : 1 ≤ T)
    (z : EuclideanSpace ℝ (Fin n)) :
    gauge (sharpBody n r hrn T hT : Set (EuclideanSpace ℝ (Fin n))) z =
      sharpFunctional n r hrn T z := by
  have hT_pos : 0 < T := by linarith
  have h0J := zero_mem_interior_sharpBody n r hrn T hT
  refine le_antisymm ?_ ?_
  · rcases (sharpFunctional_nonneg hT_pos z).eq_or_lt with h0 | hpos
    · have hz0 : z = 0 := by
        ext k
        by_cases hk : (k : ℕ) < r
        · have hzk_eq : z k = z ⟨(⟨k, hk⟩ : Fin r), lt_trans (⟨k, hk⟩ : Fin r).isLt hrn⟩ := rfl
          have hle : |z k| ≤ ∑ i : Fin r, |z ⟨i, lt_trans i.isLt hrn⟩| := by
            rw [hzk_eq]
            exact Finset.single_le_sum (f := fun i : Fin r ↦ |z ⟨i, lt_trans i.isLt hrn⟩|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (⟨k, hk⟩ : Fin r))
          have hdiv : (∑ i : Fin r, |z ⟨i, lt_trans i.isLt hrn⟩|) / T ≤ 0 := by
            have := yInfNorm_nonneg n r hrn z
            dsimp [sharpFunctional] at h0
            linarith
          have hsum0 : ∑ i : Fin r, |z ⟨i, lt_trans i.isLt hrn⟩| ≤ 0 := by
            rw [div_le_iff₀ hT_pos, zero_mul] at hdiv
            exact hdiv
          simp [abs_nonpos_iff.1 (hle.trans hsum0)]
        · have hk_eq : (⟨r + ((k : ℕ) - r), by omega⟩ : Fin n) = k :=
            Fin.ext (by dsimp only; omega)
          have hle : |z k| ≤ yInfNorm n r hrn z := by
            rw [← hk_eq]
            exact abs_tail_le_yInfNorm n r hrn z ⟨(k : ℕ) - r, by omega⟩
          have hy0 : yInfNorm n r hrn z ≤ 0 := by
            have := div_nonneg (Finset.sum_nonneg (s := (Finset.univ : Finset (Fin r)))
              fun i _ ↦ abs_nonneg (z ⟨i, lt_trans i.isLt hrn⟩)) hT_pos.le
            dsimp [sharpFunctional] at h0
            linarith
          simp [abs_nonpos_iff.1 (hle.trans hy0)]
      rw [← h0, hz0, gauge_zero]
    · refine (ConvexBody.gauge_le_iff_mem_smul h0J hpos).2 ?_
      refine mem_smul_set.2 ⟨(sharpFunctional n r hrn T z)⁻¹ • z, ?_,
        by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]⟩
      rw [SetLike.mem_coe, mem_sharpBody_iff,
        sharpFunctional_smul_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
  · have hnn : 0 ≤ sharpFunctional n r hrn T z := sharpFunctional_nonneg hT_pos z
    refine le_csInf ⟨1 + sharpFunctional n r hrn T z, by linarith, ?_⟩ ?_
    · have hden : 0 < 1 + sharpFunctional n r hrn T z := by linarith
      refine mem_smul_set.2 ⟨(1 + sharpFunctional n r hrn T z)⁻¹ • z, ?_,
        by rw [smul_smul, mul_inv_cancel₀ hden.ne', one_smul]⟩
      rw [SetLike.mem_coe, mem_sharpBody_iff,
        sharpFunctional_smul_of_nonneg (inv_nonneg.2 hden.le), inv_mul_le_one₀ hden]
      linarith
    · rintro c ⟨hc_pos, u, huJ, hcu⟩
      rw [SetLike.mem_coe, mem_sharpBody_iff] at huJ
      rw [← hcu, sharpFunctional_smul_of_nonneg hc_pos.le]
      nlinarith

/-- **First `r` successive minima of `J_{n, r, T}`** (Section 4.2):
$\lambda_1(J_{n, r, T}, \mathbb{Z}^n) = \cdots = \lambda_r(J_{n, r, T}, \mathbb{Z}^n) = 1 / T$. -/
theorem sharpBody_successiveMin_eq_inv {n r : ℕ} (hr0 : 0 < r) (hrn : r < n)
    {T : ℝ} (hT : 1 ≤ T) (j : Fin r) :
    ZLattice.successiveMin (ZLattice.stdEuclideanLattice n) (sharpBody n r hrn T hT)
      ⟨j, by rw [finrank_euclideanSpace_fin]; exact lt_trans j.isLt hrn⟩ = T⁻¹ := by
  have hT_pos : 0 < T := by linarith
  have h0J := zero_mem_interior_sharpBody n r hrn T hT
  let L := ZLattice.stdEuclideanLattice n
  let K := sharpBody n r hrn T hT
  set jE : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨j, by rw [finrank_euclideanSpace_fin]; exact lt_trans j.isLt hrn⟩
  refine le_antisymm ?_ ?_
  · let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let idx : Fin (j.val + 1) → Fin n := fun k ↦ ⟨k, by omega⟩
    let w : Fin (j.val + 1) → EuclideanSpace ℝ (Fin n) := fun k ↦ b (idx k)
    have hw_eq : ∀ k : Fin (j.val + 1),
        w k = EuclideanSpace.single (idx k) (1 : ℝ) := fun k ↦ by
      simp [w, b, EuclideanSpace.basisFun_apply]
    have hw_li : LinearIndependent ℝ w :=
      b.linearIndependent.comp idx fun k₁ k₂ h ↦ Fin.ext (Fin.mk.inj h)
    have hwL : ∀ k, w k ∈ L := fun k ↦ by
      rw [hw_eq]
      exact single_mem_stdEuclideanLattice _
    have hwK : ∀ k, w k ∈ T⁻¹ • (K : Set (EuclideanSpace ℝ (Fin n))) := by
      intro k
      refine mem_smul_set.2 ⟨T • w k, ?_, ?_⟩
      · rw [SetLike.mem_coe, mem_sharpBody_iff, sharpFunctional_smul_of_nonneg hT_pos.le, hw_eq]
        have hwk_val :
            sharpFunctional n r hrn T (EuclideanSpace.single (idx k) (1 : ℝ)) = T⁻¹ := by
          have hsum : ∑ i : Fin r, |(EuclideanSpace.single (idx k) (1 : ℝ))
              ⟨i, lt_trans i.isLt hrn⟩| = 1 := by
            rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin r)]
            · simp [idx]
            · intro i _ hne
              have hne' : (⟨i, lt_trans i.isLt hrn⟩ : Fin n) ≠ idx k := by
                intro heq; exact hne (Fin.ext (Fin.mk.inj heq))
              simp [hne']
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
          have hy : yInfNorm n r hrn (EuclideanSpace.single (idx k) (1 : ℝ)) = 0 := by
            refine le_antisymm (yInfNorm_le_iff.2 fun m ↦ ?_) (yInfNorm_nonneg _ _ _ _)
            have hne' : (⟨r + m, by omega⟩ : Fin n) ≠ idx k := by
              intro heq; have := Fin.mk.inj heq; omega
            simp [hne']
          change (∑ i : Fin r, |(EuclideanSpace.single (idx k) (1 : ℝ))
              ⟨i, lt_trans i.isLt hrn⟩|) / T +
            yInfNorm n r hrn (EuclideanSpace.single (idx k) (1 : ℝ)) = T⁻¹
          rw [hsum, hy, one_div, add_zero]
        rw [hwk_val, mul_inv_cancel₀ hT_pos.ne']
      · rw [smul_smul, inv_mul_cancel₀ hT_pos.ne', one_smul]
    exact ZLattice.successiveMin_le (inv_nonneg.2 hT_pos.le) hw_li hwL hwK
  · have hmono : ZLattice.successiveMin L K
        ⟨0, by rw [finrank_euclideanSpace_fin]; omega⟩ ≤ ZLattice.successiveMin L K jE :=
      ZLattice.monotone_successiveMin L h0J (Fin.mk_le_mk.2 (Nat.zero_le _))
    refine le_trans ?_ hmono
    by_contra hlt
    push Not at hlt
    set lam0 := ZLattice.successiveMin L K ⟨0, by rw [finrank_euclideanSpace_fin]; omega⟩
    have hlam0_nn : 0 ≤ lam0 := ZLattice.successiveMin_nonneg L K _
    obtain ⟨a, ha_li, ha⟩ := ZLattice.exists_linearIndependent_gauge_eq_successiveMin L h0J
    let i0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨0, by rw [finrank_euclideanSpace_fin]; omega⟩
    have ha0_ne : a i0 ≠ 0 := ha_li.ne_zero i0
    have ha0_gauge : sharpFunctional n r hrn T (a i0) < T⁻¹ := by
      rw [← gauge_sharpBody n r hrn T hT, (ha i0).2]
      exact hlt
    have ha0_zero : a i0 = 0 := by
      ext k
      obtain ⟨zk, hzk⟩ := ZLattice.mem_stdEuclideanLattice_iff.1 (ha i0).1 k
      have habs_lt : |a i0 k| < 1 := by
        by_cases hk : (k : ℕ) < r
        · have ha_eq : a i0 k =
              a i0 ⟨(⟨k, hk⟩ : Fin r), lt_trans (⟨k, hk⟩ : Fin r).isLt hrn⟩ := rfl
          have hle : |a i0 k| ≤ ∑ i : Fin r, |a i0 ⟨i, lt_trans i.isLt hrn⟩| := by
            rw [ha_eq]
            exact Finset.single_le_sum (f := fun i : Fin r ↦ |a i0 ⟨i, lt_trans i.isLt hrn⟩|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (⟨k, hk⟩ : Fin r))
          have hdiv : (∑ i : Fin r, |a i0 ⟨i, lt_trans i.isLt hrn⟩|) / T < T⁻¹ := by
            have h1 := ha0_gauge
            dsimp [sharpFunctional] at h1
            linarith [yInfNorm_nonneg n r hrn (a i0)]
          rw [div_lt_iff₀ hT_pos, inv_mul_cancel₀ hT_pos.ne'] at hdiv
          exact hle.trans_lt hdiv
        · have hk_eq : (⟨r + ((k : ℕ) - r), by omega⟩ : Fin n) = k :=
            Fin.ext (by dsimp only; omega)
          have hle : |a i0 k| ≤ yInfNorm n r hrn (a i0) := by
            rw [← hk_eq]
            exact abs_tail_le_yInfNorm n r hrn (a i0) ⟨(k : ℕ) - r, by omega⟩
          have hy_lt : yInfNorm n r hrn (a i0) < T⁻¹ := by
            have h1 := ha0_gauge
            dsimp [sharpFunctional] at h1
            have hsum_nn : 0 ≤ (∑ i : Fin r, |a i0 ⟨i, lt_trans i.isLt hrn⟩|) / T :=
              div_nonneg (Finset.sum_nonneg (f := fun i : Fin r ↦
                |a i0 ⟨i, lt_trans i.isLt hrn⟩|) fun _ _ ↦ abs_nonneg _) hT_pos.le
            linarith
          exact hle.trans_lt (hy_lt.trans_le (inv_le_one_of_one_le₀ hT))
      rw [hzk, ← Int.cast_abs] at habs_lt
      have hzk_abs_lt : |zk| < 1 := by exact_mod_cast habs_lt
      have hzk0 : zk = 0 := by
        rcases le_or_gt zk 0 with hzk_le | hzk_gt
        · rw [abs_of_nonpos hzk_le] at hzk_abs_lt; omega
        · rw [abs_of_pos hzk_gt] at hzk_abs_lt; omega
      simp [hzk, hzk0]
    exact ha0_ne ha0_zero

/-- The `r`-dimensional coordinate subspace $L_r = \mathbb{R}^r \times \{0\} \subset \mathbb{R}^n$
spanned by the first `r` standard basis vectors. -/
noncomputable def sharpSubspace (n r : ℕ) (hrn : r < n) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (Set.range fun j : Fin r ↦
    EuclideanSpace.single ⟨j, lt_trans j.isLt hrn⟩ (1 : ℝ))

lemma mem_sharpSubspace_iff {n r : ℕ} {hrn : r < n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sharpSubspace n r hrn ↔ ∀ k : Fin n, r ≤ (k : ℕ) → x k = 0 := by
  constructor
  · intro hx
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb k hk ↦ by simp [ha k hk, hb k hk])
      (fun c a _ ha k hk ↦ by simp [ha k hk]) hx
    rintro _ ⟨j, rfl⟩ k hk
    have hne : k ≠ ⟨j, lt_trans j.isLt hrn⟩ := by
      intro heq; have := Fin.mk.inj heq; omega
    simp [hne]
  · intro hx
    have hsum_apply : ∀ (s : Finset (Fin r)) (k : Fin n),
        (∑ j ∈ s, x ⟨j, lt_trans j.isLt hrn⟩ •
          EuclideanSpace.single ⟨j, lt_trans j.isLt hrn⟩ (1 : ℝ)) k =
        ∑ j ∈ s, (x ⟨j, lt_trans j.isLt hrn⟩ •
          EuclideanSpace.single ⟨j, lt_trans j.isLt hrn⟩ (1 : ℝ)) k := by
      intro s k
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
    have hxeq : x = ∑ j : Fin r, x ⟨j, lt_trans j.isLt hrn⟩ •
        EuclideanSpace.single ⟨j, lt_trans j.isLt hrn⟩ (1 : ℝ) := by
      ext k
      rw [hsum_apply]
      by_cases hk : (k : ℕ) < r
      · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin r)]
        · simp
        · intro j _ hne
          have hne' : k ≠ ⟨j, lt_trans j.isLt hrn⟩ := by
            intro heq; exact hne (Fin.ext (Fin.mk.inj heq.symm))
          simp [hne']
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · rw [hx k (by omega)]
        refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
        have hne' : k ≠ ⟨j, lt_trans j.isLt hrn⟩ := by
          intro heq; have := Fin.mk.inj heq; omega
        simp [hne']
    rw [hxeq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

lemma mem_sharpSubspace_orthogonal_iff {n r : ℕ} {hrn : r < n}
    {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ (sharpSubspace n r hrn)ᗮ ↔ ∀ k : Fin n, (k : ℕ) < r → y k = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hy k hk
    have hmem : EuclideanSpace.single k (1 : ℝ) ∈ sharpSubspace n r hrn :=
      Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    have h0 := hy _ hmem
    rw [EuclideanSpace.inner_single_left] at h0
    simpa using h0
  · intro hy x hx
    rw [mem_sharpSubspace_iff] at hx
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, conj_trivial]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : (k : ℕ) < r
    · simp [hy k hk]
    · simp [hx k (by omega)]

/-- Linear isometric equivalence between `(sharpSubspace n r hrn)ᗮ` and
`EuclideanSpace ℝ (Fin (n - r))`. -/
noncomputable def sharpOrthogonalEquiv (n r : ℕ) (hrn : r < n) :
    (sharpSubspace n r hrn)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - r)) where
  toFun y := WithLp.toLp 2 fun j : Fin (n - r) ↦ (y : EuclideanSpace ℝ (Fin n)) ⟨r + j, by omega⟩
  invFun u := ⟨WithLp.toLp 2 fun k : Fin n ↦
      if hk : (k : ℕ) < r then 0 else u ⟨(k : ℕ) - r, by omega⟩,
    mem_sharpSubspace_orthogonal_iff.2 fun k hk ↦ by simp [hk]⟩
  left_inv y := by
    ext k
    by_cases hk : (k : ℕ) < r
    · simp [hk, mem_sharpSubspace_orthogonal_iff.1 y.2 k hk]
    · have hk_eq : (⟨r + ((k : ℕ) - r), by omega⟩ : Fin n) = k :=
        Fin.ext (by dsimp only; omega)
      simp [hk, hk_eq]
  right_inv u := by
    ext j
    have hj_not : ¬ (r + (j : ℕ) < r) := by omega
    simp [hj_not]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' y := by
    change ‖WithLp.toLp 2 (fun j : Fin (n - r) ↦
        (y : EuclideanSpace ℝ (Fin n)) ⟨r + j, by omega⟩)‖ =
      ‖(y : EuclideanSpace ℝ (Fin n))‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    let emb : Fin (n - r) ↪ Fin n :=
      ⟨fun j ↦ ⟨r + j, by omega⟩,
        fun j₁ j₂ h ↦ Fin.ext (by have hval : r + (j₁ : ℕ) = r + (j₂ : ℕ) := Fin.mk.inj h; omega)⟩
    change ∑ j : Fin (n - r), ‖(y : EuclideanSpace ℝ (Fin n)) (emb j)‖ ^ 2 =
      ∑ k : Fin n, ‖(y : EuclideanSpace ℝ (Fin n)) k‖ ^ 2
    rw [← Finset.sum_map Finset.univ emb (fun k : Fin n ↦ ‖(y : EuclideanSpace ℝ (Fin n)) k‖ ^ 2)]
    refine Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) fun k _ hk ↦ ?_
    have hk_lt : (k : ℕ) < r := by
      by_contra hge
      exact hk (Finset.mem_map.2 ⟨⟨(k : ℕ) - r, by omega⟩, Finset.mem_univ _,
        Fin.ext (by change r + ((k : ℕ) - r) = (k : ℕ); omega)⟩)
    simp [mem_sharpSubspace_orthogonal_iff.1 y.2 k hk_lt]

/-- Linear isometric equivalence between `sharpSubspace n r hrn` and
`EuclideanSpace ℝ (Fin r)`. -/
noncomputable def sharpSubspaceEquiv (n r : ℕ) (hrn : r < n) :
    sharpSubspace n r hrn ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) where
  toFun x := WithLp.toLp 2 fun i : Fin r ↦ (x : EuclideanSpace ℝ (Fin n)) ⟨i, lt_trans i.isLt hrn⟩
  invFun u := ⟨WithLp.toLp 2 fun k : Fin n ↦
      if hk : (k : ℕ) < r then u ⟨k, hk⟩ else 0,
    mem_sharpSubspace_iff.2 fun k hk ↦ by simp [show ¬ ((k : ℕ) < r) by omega]⟩
  left_inv x := by
    ext k
    by_cases hk : (k : ℕ) < r
    · simp [hk]
    · simp [hk, mem_sharpSubspace_iff.1 x.2 k (by omega)]
  right_inv u := by
    ext i
    simp [i.isLt]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun i : Fin r ↦
        (x : EuclideanSpace ℝ (Fin n)) ⟨i, lt_trans i.isLt hrn⟩)‖ =
      ‖(x : EuclideanSpace ℝ (Fin n))‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    let emb : Fin r ↪ Fin n :=
      ⟨fun i ↦ ⟨i, lt_trans i.isLt hrn⟩, fun i₁ i₂ h ↦ Fin.ext (Fin.mk.inj h)⟩
    change ∑ i : Fin r, ‖(x : EuclideanSpace ℝ (Fin n)) (emb i)‖ ^ 2 =
      ∑ k : Fin n, ‖(x : EuclideanSpace ℝ (Fin n)) k‖ ^ 2
    rw [← Finset.sum_map Finset.univ emb (fun k : Fin n ↦ ‖(x : EuclideanSpace ℝ (Fin n)) k‖ ^ 2)]
    refine Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) fun k _ hk ↦ ?_
    have hk_ge : r ≤ (k : ℕ) := by
      by_contra hlt
      exact hk (Finset.mem_map.2 ⟨⟨k, by omega⟩, Finset.mem_univ _, rfl⟩)
    simp [mem_sharpSubspace_iff.1 x.2 k hk_ge]

/-- **Quotient covering radius of `J_{n, r, T}`** (Section 4.2):
$\rho_{L_r} = \mu(\pi_{L_r^\perp}(J_{n,r,T}), \pi_{L_r^\perp}(\mathbb{Z}^n)) = \frac{1}{2}$. -/
theorem sharpBody_quotientCoveringRadius {n r : ℕ} (hrn : r < n) {T : ℝ} (hT : 1 ≤ T) :
    quotientCoveringRadius (ZLattice.stdEuclideanLattice n)
      (sharpBody n r hrn T hT) (sharpSubspace n r hrn) = 1 / 2 := by
  let e := sharpOrthogonalEquiv n r hrn
  have hproj_body : ∀ y : (sharpSubspace n r hrn)ᗮ,
      y ∈ projectedBody (sharpBody n r hrn T hT) (sharpSubspace n r hrn) ↔
        e y ∈ ConvexBody.euclideanUnitCube (n - r) := by
    intro y
    rw [mem_projectedBody_iff, ConvexBody.mem_euclideanUnitCube]
    constructor
    · rintro ⟨z, hzJ, rfl⟩ j
      rw [mem_sharpBody_iff] at hzJ
      have hcoord : (e ((sharpSubspace n r hrn)ᗮ.orthogonalProjectionOnto z)) j =
          z ⟨r + j, by omega⟩ := by
        change ((sharpSubspace n r hrn)ᗮ.orthogonalProjectionOnto z : EuclideanSpace ℝ (Fin n))
          ⟨r + j, by omega⟩ = z ⟨r + j, by omega⟩
        have horth : z - ((sharpSubspace n r hrn)ᗮ.orthogonalProjectionOnto z :
            EuclideanSpace ℝ (Fin n)) ∈ (sharpSubspace n r hrn)ᗮᗮ :=
          Submodule.sub_starProjection_mem_orthogonal z
        rw [Submodule.orthogonal_orthogonal, mem_sharpSubspace_iff] at horth
        have h0 := horth ⟨r + j, by omega⟩ (by dsimp only; omega)
        simp only [PiLp.sub_apply, sub_eq_zero] at h0
        exact h0.symm
      rw [hcoord]
      have hT_pos : 0 < T := by linarith
      have hsum_nn : 0 ≤ (∑ i : Fin r, |z ⟨i, lt_trans i.isLt hrn⟩|) / T :=
        div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hT_pos.le
      have hy1 : yInfNorm n r hrn z ≤ 1 := by
        dsimp [sharpFunctional] at hzJ
        linarith
      exact (abs_tail_le_yInfNorm n r hrn z j).trans hy1
    · intro hy
      refine ⟨(y : EuclideanSpace ℝ (Fin n)), ?_,
        Subtype.ext (Submodule.starProjection_eq_self_iff.2 y.2)⟩
      rw [mem_sharpBody_iff]
      dsimp [sharpFunctional]
      have hsum0 : ∑ i : Fin r, |(y : EuclideanSpace ℝ (Fin n)) ⟨i, lt_trans i.isLt hrn⟩| = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          simp [mem_sharpSubspace_orthogonal_iff.1 y.2 ⟨i, lt_trans i.isLt hrn⟩ i.isLt]
      have hy_le : yInfNorm n r hrn (y : EuclideanSpace ℝ (Fin n)) ≤ 1 :=
        yInfNorm_le_iff.2 fun j ↦ hy j
      rw [hsum0, zero_div, zero_add]
      exact hy_le
  have hproj_lat : ∀ y : (sharpSubspace n r hrn)ᗮ,
      y ∈ projectedLattice (ZLattice.stdEuclideanLattice n) (sharpSubspace n r hrn) ↔
        e y ∈ ZLattice.stdEuclideanLattice (n - r) := by
    intro y
    rw [mem_projectedLattice_iff, ZLattice.mem_stdEuclideanLattice_iff]
    constructor
    · rintro ⟨z, hzL, rfl⟩ j
      obtain ⟨m, hm⟩ := ZLattice.mem_stdEuclideanLattice_iff.1 hzL ⟨r + j, by omega⟩
      refine ⟨m, ?_⟩
      change ((sharpSubspace n r hrn)ᗮ.orthogonalProjectionOnto z : EuclideanSpace ℝ (Fin n))
        ⟨r + j, by omega⟩ = m
      have horth : z - ((sharpSubspace n r hrn)ᗮ.orthogonalProjectionOnto z :
          EuclideanSpace ℝ (Fin n)) ∈ (sharpSubspace n r hrn)ᗮᗮ :=
        Submodule.sub_starProjection_mem_orthogonal z
      rw [Submodule.orthogonal_orthogonal, mem_sharpSubspace_iff] at horth
      have h0 := horth ⟨r + j, by omega⟩ (by dsimp only; omega)
      simp only [PiLp.sub_apply, sub_eq_zero] at h0
      rw [← h0, hm]
    · intro hy
      refine ⟨(y : EuclideanSpace ℝ (Fin n)),
        ZLattice.mem_stdEuclideanLattice_iff.2 fun k ↦ ?_,
        Subtype.ext (Submodule.starProjection_eq_self_iff.2 y.2)⟩
      by_cases hk : (k : ℕ) < r
      · exact ⟨0, by simp [mem_sharpSubspace_orthogonal_iff.1 y.2 k hk]⟩
      · obtain ⟨m, hm⟩ := hy ⟨(k : ℕ) - r, by omega⟩
        have hk_eq : (⟨r + ((k : ℕ) - r), by omega⟩ : Fin n) = k :=
          Fin.ext (by dsimp only; omega)
        refine ⟨m, ?_⟩
        rw [← hk_eq]
        exact hm
  have hcov_eq :
      quotientCoveringRadius (ZLattice.stdEuclideanLattice n)
          (sharpBody n r hrn T hT) (sharpSubspace n r hrn) =
        ZLattice.coveringRadius (ZLattice.stdEuclideanLattice (n - r))
          (ConvexBody.euclideanUnitCube (n - r)) := by
    rw [quotientCoveringRadius_def, ZLattice.coveringRadius_def, ZLattice.coveringRadius_def]
    congr 1; ext t
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro _
    constructor
    · intro h u
      obtain ⟨w, hwL, hwK⟩ := h (e.symm u)
      obtain ⟨v, hvK, hv_eq⟩ := mem_smul_set.1 hwK
      refine ⟨e w, (hproj_lat w).1 hwL, mem_smul_set.2 ⟨e v, (hproj_body v).1 hvK, ?_⟩⟩
      rw [← map_smul, hv_eq, map_sub, e.apply_symm_apply]
    · intro h y
      obtain ⟨u, huL, huK⟩ := h (e y)
      obtain ⟨v, hvK, hv_eq⟩ := mem_smul_set.1 huK
      refine ⟨e.symm u, (hproj_lat (e.symm u)).2 (by simpa using huL),
        mem_smul_set.2 ⟨e.symm v, (hproj_body (e.symm v)).2 (by simpa using hvK), ?_⟩⟩
      apply e.injective
      rw [map_sub, e.apply_symm_apply, map_smul, e.apply_symm_apply]
      exact hv_eq
  rw [hcov_eq]
  exact ZLattice.coveringRadius_stdEuclideanLattice_euclideanUnitCube (by omega)

/-- **Exact volume of `J_{n, r, T}`** (Section 4.2):
$\mathrm{vol}_n(J_{n, r, T}) = \frac{2^n T^r (n-r)!}{n!}$ for $0 < r < n$ and $T \ge 1$. -/
theorem volume_real_sharpBody {n r : ℕ} (hr0 : 0 < r) (hrn : r < n) {T : ℝ} (hT : 1 ≤ T) :
    volume.real (sharpBody n r hrn T hT : Set (EuclideanSpace ℝ (Fin n))) =
      (2 : ℝ) ^ n * T ^ r * ((n - r).factorial : ℝ) / (n.factorial : ℝ) := by
  have hT_pos : 0 < T := by linarith
  let V := sharpSubspace n r hrn
  let eV := sharpSubspaceEquiv n r hrn
  let eO := sharpOrthogonalEquiv n r hrn
  let K := sharpBody n r hrn T hT
  have hK_meas : MeasurableSet (K : Set (EuclideanSpace ℝ (Fin n))) := K.isClosed.measurableSet
  let Q := ConvexBody.euclideanUnitCube (n - r)
  let C := ConvexBody.euclideanUnitCrosspolytope r
  have h0Q := ConvexBody.zero_mem_interior_euclideanUnitCube (n - r)
  have hQ_nhds : (Q : Set (EuclideanSpace ℝ (Fin (n - r)))) ∈ 𝓝 0 :=
    mem_interior_iff_mem_nhds.mp h0Q
  have hgaugeQ : ∀ u : EuclideanSpace ℝ (Fin (n - r)),
      gauge (Q : Set (EuclideanSpace ℝ (Fin (n - r)))) u =
        Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j : Fin (n - r) ↦ |u j| := by
    intro u
    set g := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j : Fin (n - r) ↦ |u j|
    have hg_nn : 0 ≤ g :=
      (abs_nonneg _).trans (Finset.le_sup' (fun j : Fin (n - r) ↦ |u j|)
        (Finset.mem_univ ⟨0, by omega⟩))
    refine le_antisymm ?_ ?_
    · rcases hg_nn.eq_or_lt with h0 | hpos
      · have hu0 : u = 0 := by
          ext j
          have hj : |u j| ≤ 0 := h0 ▸ Finset.le_sup' (fun j ↦ |u j|) (Finset.mem_univ j)
          simp [abs_nonpos_iff.1 hj]
        rw [← h0, hu0, gauge_zero]
      · refine (ConvexBody.gauge_le_iff_mem_smul h0Q hpos).2 ?_
        refine mem_smul_set.2 ⟨g⁻¹ • u, ?_, by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]⟩
        rw [SetLike.mem_coe, ConvexBody.mem_euclideanUnitCube]
        intro j
        rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 hpos.le),
          inv_mul_le_one₀ hpos]
        exact Finset.le_sup' (fun j ↦ |u j|) (Finset.mem_univ j)
    · have hden : 0 < 1 + g := by linarith
      refine le_csInf ⟨1 + g, hden, ?_⟩ ?_
      · refine mem_smul_set.2 ⟨(1 + g)⁻¹ • u, ?_,
          by rw [smul_smul, mul_inv_cancel₀ hden.ne', one_smul]⟩
        rw [SetLike.mem_coe, ConvexBody.mem_euclideanUnitCube]
        intro j
        rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 hden.le),
          inv_mul_le_one₀ hden]
        exact (Finset.le_sup' (fun j ↦ |u j|) (Finset.mem_univ j)).trans (by linarith)
      · rintro c ⟨hc, w, hwQ, hcw⟩
        rw [SetLike.mem_coe, ConvexBody.mem_euclideanUnitCube] at hwQ
        refine (Finset.sup'_le_iff _ _).2 fun j _ ↦ ?_
        have h1 : u j = c * w j := by
          have := congr_fun (congr_arg WithLp.ofLp hcw) j
          simpa using this.symm
        calc |u j| = c * |w j| := by rw [h1, abs_mul, abs_of_nonneg hc.le]
          _ ≤ c * 1 := mul_le_mul_of_nonneg_left (hwQ j) hc.le
          _ = c := mul_one c
  have hmem_add : ∀ (y : Vᗮ) (x : V),
      ((x : EuclideanSpace ℝ (Fin n)) + (y : EuclideanSpace ℝ (Fin n)) ∈
        (K : Set (EuclideanSpace ℝ (Fin n)))) ↔
        (eO y ∈ (Q : Set (EuclideanSpace ℝ (Fin (n - r)))) ∧
          eV x ∈ (T * (1 - gauge (Q : Set (EuclideanSpace ℝ (Fin (n - r)))) (eO y))) •
            (C : Set (EuclideanSpace ℝ (Fin r)))) := by
    intro y x
    change (∑ i : Fin r, |((x : EuclideanSpace ℝ (Fin n)) + (y : EuclideanSpace ℝ (Fin n)))
      ⟨i, lt_trans i.isLt hrn⟩|) / T +
      yInfNorm n r hrn ((x : EuclideanSpace ℝ (Fin n)) + (y : EuclideanSpace ℝ (Fin n))) ≤ 1 ↔ _
    have hsum_coord :
        ∑ i : Fin r, |((x : EuclideanSpace ℝ (Fin n)) + (y : EuclideanSpace ℝ (Fin n)))
          ⟨i, lt_trans i.isLt hrn⟩| = ∑ i : Fin r, |eV x i| := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hy0 : (y : EuclideanSpace ℝ (Fin n)) ⟨i, lt_trans i.isLt hrn⟩ = 0 :=
        mem_sharpSubspace_orthogonal_iff.1 y.2 ⟨i, lt_trans i.isLt hrn⟩ i.isLt
      change |((x : EuclideanSpace ℝ (Fin n)) ⟨i, lt_trans i.isLt hrn⟩) +
        (y : EuclideanSpace ℝ (Fin n)) ⟨i, lt_trans i.isLt hrn⟩| = |eV x i|
      rw [hy0, add_zero]
      rfl
    have hy_norm :
        yInfNorm n r hrn ((x : EuclideanSpace ℝ (Fin n)) + (y : EuclideanSpace ℝ (Fin n))) =
          gauge (Q : Set (EuclideanSpace ℝ (Fin (n - r)))) (eO y) := by
      rw [hgaugeQ]
      unfold yInfNorm
      congr 1
      ext j
      have hx0 : (x : EuclideanSpace ℝ (Fin n)) ⟨r + j, by omega⟩ = 0 :=
        mem_sharpSubspace_iff.1 x.2 ⟨r + j, by omega⟩ (by dsimp only; omega)
      change |((x : EuclideanSpace ℝ (Fin n)) ⟨r + j, by omega⟩) +
        (y : EuclideanSpace ℝ (Fin n)) ⟨r + j, by omega⟩| = |eO y j|
      rw [hx0, zero_add]
      rfl
    rw [hsum_coord, hy_norm]
    set gQ := gauge (Q : Set (EuclideanSpace ℝ (Fin (n - r)))) (eO y)
    have hQ_mem_iff : eO y ∈ (Q : Set (EuclideanSpace ℝ (Fin (n - r)))) ↔ gQ ≤ 1 := by
      rw [SetLike.mem_coe, ConvexBody.mem_euclideanUnitCube]
      have hsup_eq : gQ =
          Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j : Fin (n - r) ↦ |eO y j| :=
        hgaugeQ (eO y)
      rw [hsup_eq]
      exact ⟨fun h ↦ (Finset.sup'_le_iff _ _).2 fun j _ ↦ h j,
        fun h j ↦ (Finset.sup'_le_iff _ _).1 h j (Finset.mem_univ j)⟩
    rw [hQ_mem_iff]
    constructor
    · intro hle
      have hsum_nn : 0 ≤ (∑ i : Fin r, |eV x i|) / T :=
        div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hT_pos.le
      have hgQ1 : gQ ≤ 1 := by linarith
      refine ⟨hgQ1, ?_⟩
      set s := T * (1 - gQ)
      have hs_nn : 0 ≤ s := mul_nonneg hT_pos.le (sub_nonneg.2 hgQ1)
      have hdiv_le : (∑ i : Fin r, |eV x i|) / T ≤ 1 - gQ := by linarith
      have hsum_le_s : ∑ i : Fin r, |eV x i| ≤ s := by
        have h1 := (div_le_iff₀ hT_pos).1 hdiv_le
        dsimp [s]
        linarith
      rcases hs_nn.eq_or_lt with hs0 | hs_pos
      · rw [← hs0, zero_smul_set C.nonempty, Set.mem_zero]
        ext i
        have hi0 : |eV x i| ≤ 0 := by
          have := Finset.single_le_sum (f := fun i : Fin r ↦ |eV x i|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
          linarith
        simp [abs_nonpos_iff.1 hi0]
      · refine mem_smul_set.2 ⟨s⁻¹ • eV x, ?_,
          by rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]⟩
        rw [SetLike.mem_coe, ConvexBody.mem_euclideanUnitCrosspolytope]
        have hmul : ∑ i : Fin r, |(s⁻¹ • eV x) i| = s⁻¹ * ∑ i : Fin r, |eV x i| := by
          simp_rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 hs_pos.le)]
          rw [← Finset.mul_sum]
        rw [hmul, inv_mul_le_one₀ hs_pos]
        exact hsum_le_s
    · rintro ⟨hgQ1, w, hwC, hsw⟩
      rw [SetLike.mem_coe, ConvexBody.mem_euclideanUnitCrosspolytope] at hwC
      set s := T * (1 - gQ)
      have hs_nn : 0 ≤ s := mul_nonneg hT_pos.le (sub_nonneg.2 hgQ1)
      have hsum_eq : ∑ i : Fin r, |eV x i| = s * ∑ i : Fin r, |w i| := by
        have hcoord : ∀ i : Fin r, eV x i = s * w i := fun i ↦ by
          have := congr_fun (congr_arg WithLp.ofLp hsw) i
          simpa using this.symm
        simp_rw [hcoord, abs_mul, abs_of_nonneg hs_nn]
        rw [← Finset.mul_sum]
      have hsum_le : ∑ i : Fin r, |eV x i| ≤ s := by
        rw [hsum_eq]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hwC hs_nn
      have hdiv_le : (∑ i : Fin r, |eV x i|) / T ≤ 1 - gQ :=
        (div_le_iff₀ hT_pos).2 (by dsimp [s] at hsum_le; linarith)
      linarith
  have hinner : ∀ y : Vᗮ,
      (∫⁻ x : V, (K : Set (EuclideanSpace ℝ (Fin n))).indicator 1
        ((x : EuclideanSpace ℝ (Fin n)) + (y : EuclideanSpace ℝ (Fin n))) ∂volume) =
        (Q : Set (EuclideanSpace ℝ (Fin (n - r)))).indicator
          (fun u ↦ ENNReal.ofReal ((T * (1 - gauge (Q : Set _) u)) ^ r) *
            volume (C : Set (EuclideanSpace ℝ (Fin r)))) (eO y) := by
    intro y
    by_cases hyQ : eO y ∈ (Q : Set (EuclideanSpace ℝ (Fin (n - r))))
    · rw [Set.indicator_of_mem hyQ]
      set s := T * (1 - gauge (Q : Set (EuclideanSpace ℝ (Fin (n - r)))) (eO y))
      have hs_nn : 0 ≤ s := by
        refine mul_nonneg hT_pos.le (sub_nonneg.2 ?_)
        rw [SetLike.mem_coe, ConvexBody.mem_euclideanUnitCube] at hyQ
        rw [hgaugeQ]
        exact (Finset.sup'_le_iff _ _).2 fun j _ ↦ hyQ j
      have hpre : {x : V | (x : EuclideanSpace ℝ (Fin n)) + (y : EuclideanSpace ℝ (Fin n)) ∈
          (K : Set (EuclideanSpace ℝ (Fin n)))} =
          eV ⁻¹' (s • (C : Set (EuclideanSpace ℝ (Fin r)))) := by
        ext x
        rw [Set.mem_ofPred_eq, mem_preimage, hmem_add]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hyQ, h⟩⟩
      have hind_pt : ∀ x : V, (K : Set (EuclideanSpace ℝ (Fin n))).indicator
          (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
          ((x : EuclideanSpace ℝ (Fin n)) + (y : EuclideanSpace ℝ (Fin n))) =
          ({x : V | (x : EuclideanSpace ℝ (Fin n)) + (y : EuclideanSpace ℝ (Fin n)) ∈
            (K : Set (EuclideanSpace ℝ (Fin n)))}).indicator 1 x := by
        intro x
        by_cases hx : (x : EuclideanSpace ℝ (Fin n)) + (y : EuclideanSpace ℝ (Fin n)) ∈
            (K : Set (EuclideanSpace ℝ (Fin n)))
        · have hx' : x ∈ {x : V | (x : EuclideanSpace ℝ (Fin n)) + (y : EuclideanSpace ℝ (Fin n)) ∈
              (K : Set (EuclideanSpace ℝ (Fin n)))} := hx
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']; rfl
        · have hx' : x ∉ {x : V | (x : EuclideanSpace ℝ (Fin n)) + (y : EuclideanSpace ℝ (Fin n)) ∈
              (K : Set (EuclideanSpace ℝ (Fin n)))} := hx
          rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
      have hmeas_sC : MeasurableSet (s • (C : Set (EuclideanSpace ℝ (Fin r)))) :=
        (C.isCompact.smul s).isClosed.measurableSet
      have hmeas_V : MeasurableSet {x : V | (x : EuclideanSpace ℝ (Fin n)) +
          (y : EuclideanSpace ℝ (Fin n)) ∈ (K : Set (EuclideanSpace ℝ (Fin n)))} := by
        rw [hpre]
        exact eV.continuous.measurable hmeas_sC
      simp_rw [hind_pt]
      rw [lintegral_indicator hmeas_V]
      simp only [Pi.one_apply, setLIntegral_one]
      rw [hpre, eV.measurePreserving.measure_preimage hmeas_sC.nullMeasurableSet,
        Measure.addHaar_smul_of_nonneg volume hs_nn (C : Set (EuclideanSpace ℝ (Fin r))),
        finrank_euclideanSpace_fin]
    · rw [Set.indicator_of_notMem hyQ]
      have hind0 : (fun x : V ↦ (K : Set (EuclideanSpace ℝ (Fin n))).indicator
          (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
          ((x : EuclideanSpace ℝ (Fin n)) + (y : EuclideanSpace ℝ (Fin n)))) = 0 := by
        ext x
        have hnot : ¬ ((x : EuclideanSpace ℝ (Fin n)) + (y : EuclideanSpace ℝ (Fin n)) ∈
            (K : Set (EuclideanSpace ℝ (Fin n)))) := fun h ↦ hyQ (hmem_add y x |>.1 h).1
        simp [Set.indicator_of_notMem hnot]
      rw [hind0]
      exact lintegral_zero
  have houter :
      (∫⁻ y : Vᗮ, (Q : Set (EuclideanSpace ℝ (Fin (n - r)))).indicator
        (fun u ↦ ENNReal.ofReal ((T * (1 - gauge (Q : Set _) u)) ^ r) *
          volume (C : Set (EuclideanSpace ℝ (Fin r)))) (eO y) ∂volume) =
      (∫⁻ u in (Q : Set (EuclideanSpace ℝ (Fin (n - r)))),
        ENNReal.ofReal ((T * (1 - gauge (Q : Set _) u)) ^ r) ∂volume) *
        volume (C : Set (EuclideanSpace ℝ (Fin r))) := by
    rw [eO.measurePreserving.lintegral_comp_emb eO.toHomeomorph.measurableEmbedding,
      lintegral_indicator Q.isClosed.measurableSet, lintegral_mul_const']
    exact C.isCompact.measure_lt_top.ne
  have hvol_eq : volume.real (K : Set (EuclideanSpace ℝ (Fin n))) =
      (∫ u in (Q : Set (EuclideanSpace ℝ (Fin (n - r)))),
        (T * (1 - gauge (Q : Set _) u)) ^ r) *
        volume.real (C : Set (EuclideanSpace ℝ (Fin r))) := by
    have hinner' : ∀ y : ↥Vᗮ,
        ∫⁻ x : ↥V, (K : Set (EuclideanSpace ℝ (Fin n))).indicator 1 ((y : _) + (x : _)) =
          (Q : Set (EuclideanSpace ℝ (Fin (n - r)))).indicator
            (fun u ↦ ENNReal.ofReal ((T * (1 - gauge (Q : Set _) u)) ^ r) *
              volume (C : Set (EuclideanSpace ℝ (Fin r)))) (eO y) :=
      fun y ↦ by simpa only [add_comm] using hinner y
    have hslice : ∫⁻ a : EuclideanSpace ℝ (Fin n),
        (K : Set (EuclideanSpace ℝ (Fin n))).indicator 1 a =
        ∫⁻ (w : ↥Vᗮ) (a : ↥V),
          (K : Set (EuclideanSpace ℝ (Fin n))).indicator 1 ((w : _) + (a : _)) :=
      V.lintegral_eq_lintegral_lintegral_add (measurable_const.indicator hK_meas).aemeasurable
    rw [measureReal_def, ← lintegral_indicator_one hK_meas, hslice,
      lintegral_congr hinner', houter, ENNReal.toReal_mul, ← measureReal_def]
    congr 1
    have hcont : Continuous fun u : EuclideanSpace ℝ (Fin (n - r)) ↦
        (T * (1 - gauge (Q : Set _) u)) ^ r :=
      (continuous_const.mul (continuous_const.sub (continuous_gauge Q.convex hQ_nhds))).pow r
    have hint_Q : IntegrableOn (fun u ↦ (T * (1 - gauge (Q : Set _) u)) ^ r)
        (Q : Set (EuclideanSpace ℝ (Fin (n - r)))) volume :=
      hcont.continuousOn.integrableOn_compact Q.isCompact
    have hQ_meas : MeasurableSet (Q : Set (EuclideanSpace ℝ (Fin (n - r)))) :=
      Q.isClosed.measurableSet
    have hnn_Q : 0 ≤ᵐ[volume.restrict (Q : Set (EuclideanSpace ℝ (Fin (n - r))))] fun u ↦
        (T * (1 - gauge (Q : Set _) u)) ^ r :=
      ae_restrict_of_forall_mem hQ_meas fun u hu ↦
        pow_nonneg (mul_nonneg hT_pos.le (sub_nonneg.2 (gauge_le_one_of_mem hu))) r
    rw [integral_eq_lintegral_of_nonneg_ae hnn_Q hint_Q.aestronglyMeasurable]
  have hint_eval :
      (∫ u in (Q : Set (EuclideanSpace ℝ (Fin (n - r)))),
        (T * (1 - gauge (Q : Set _) u)) ^ r) =
      T ^ r * ((2 : ℝ) ^ (n - r) / (Nat.choose n r : ℝ)) := by
    have hpow_fn : (fun u : EuclideanSpace ℝ (Fin (n - r)) ↦
        (T * (1 - gauge (Q : Set _) u)) ^ r) =
        fun u ↦ T ^ r * (1 - gauge (Q : Set _) u) ^ r := funext fun u ↦ mul_pow _ _ _
    have hpull : (∫ u in (Q : Set (EuclideanSpace ℝ (Fin (n - r)))),
        (T * (1 - gauge (Q : Set _) u)) ^ r) =
      T ^ r * ∫ u in (Q : Set (EuclideanSpace ℝ (Fin (n - r)))),
        (1 - gauge (Q : Set _) u) ^ r := by
      rw [hpow_fn]
      exact integral_const_mul _ _
    rw [hpull, setIntegral_one_sub_gauge_pow_general Q.convex Q.isCompact h0Q hr0.ne',
      finrank_euclideanSpace_fin, Nat.add_sub_cancel' hrn.le,
      ConvexBody.volume_real_euclideanUnitCube]
  rw [hvol_eq, hint_eval, ConvexBody.volume_real_euclideanUnitCrosspolytope]
  have hchoose : (Nat.choose n r : ℝ) =
      (n.factorial : ℝ) / ((r.factorial : ℝ) * ((n - r).factorial : ℝ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hrn.le
    have hreal : (Nat.choose n r : ℝ) * (r.factorial : ℝ) * ((n - r).factorial : ℝ) =
        (n.factorial : ℝ) := by exact_mod_cast hnat
    have hrf_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hnrf_ne : ((n - r).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - r))
    rw [eq_div_iff (mul_ne_zero hrf_ne hnrf_ne)]
    linarith
  have hrf_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hnrf_ne : ((n - r).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - r))
  have hnf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2pow : (2 : ℝ) ^ (n - r) * (2 : ℝ) ^ r = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hrn.le]
  rw [hchoose]
  field_simp [hrf_ne, hnrf_ne, hnf_ne]
  rw [← h2pow]

/-- **Intermediate sharpness of Theorem 1** (Section 4.2): for every $0 < r < n$ and $T \ge 1$,
with $K = J_{n, r, T}$, $\Lambda = \mathbb{Z}^n$, and $L_r = \mathbb{R}^r \times \{0\}$, both
sides of Theorem 1 equal $\frac{1}{T^r 2^{n - r}}$. -/
theorem sharpness_intermediate_family {n r : ℕ} (hr0 : 0 < r) (hrn : r < n) {T : ℝ} (hT : 1 ≤ T) :
    let L := ZLattice.stdEuclideanLattice n
    let K := sharpBody n r hrn T hT
    let V := sharpSubspace n r hrn
    (∏ j : Fin r, ZLattice.successiveMin L K
        ⟨j, by rw [finrank_euclideanSpace_fin]; exact lt_trans j.isLt hrn⟩) *
      quotientCoveringRadius L K V ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - r) =
      (1 / T) ^ r * (1 / 2) ^ (n - r) ∧
    ((2 : ℝ) ^ r * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - r).factorial : ℝ) /
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n))).factorial : ℝ)) *
      (ZLattice.covolume L volume / volume.real (K : Set (EuclideanSpace ℝ (Fin n)))) =
      (1 / T) ^ r * (1 / 2) ^ (n - r) := by
  intro L K V
  have hT_pos : 0 < T := by linarith
  have hT_ne : T ≠ 0 := hT_pos.ne'
  have hcov : ZLattice.covolume L volume = 1 := covolume_stdEuclideanLattice n
  have hvol := volume_real_sharpBody hr0 hrn hT
  have hrho := sharpBody_quotientCoveringRadius hrn hT
  have hlam : ∀ j : Fin r,
      ZLattice.successiveMin L K
        ⟨j, by rw [finrank_euclideanSpace_fin]; exact lt_trans j.isLt hrn⟩ = 1 / T := by
    intro j
    simpa [one_div] using sharpBody_successiveMin_eq_inv hr0 hrn hT j
  constructor
  · simp only [hlam, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      finrank_euclideanSpace_fin]
    rw [hrho]
  · rw [finrank_euclideanSpace_fin, hcov, hvol]
    have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hTr_ne : T ^ r ≠ 0 := by positivity
    have hnrf_ne : ((n - r).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - r))
    have hnf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h2pow : (2 : ℝ) ^ r * (2 : ℝ) ^ (n - r) = (2 : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hrn.le]
    have hTT : T ^ r * (1 / T) ^ r = 1 := by
      rw [← mul_pow, mul_one_div_cancel hT_ne, one_pow]
    have h2half : (2 : ℝ) ^ (n - r) * (1 / 2 : ℝ) ^ (n - r) = 1 := by
      rw [← mul_pow]
      norm_num
    rw [← h2pow]
    field_simp [hT_ne, h2n_ne, hTr_ne, hnrf_ne, hnf_ne]
    calc (1 : ℝ)
        = 1 * 1 := (mul_one 1).symm
      _ = (2 : ℝ) ^ (n - r) * (1 / 2 : ℝ) ^ (n - r) * (T ^ r * (1 / T) ^ r) := by
          rw [h2half, hTT]
      _ = (2 : ℝ) ^ (n - r) * T ^ r * (1 / T) ^ r * (1 / 2) ^ (n - r) := by ring

/-- **Concrete Figure 1 instance $J_{3, 1, 3}$** (Section 4.2, Figure `fig:J313`): for $n = 3$,
$r = 1$, $T = 3$, both sides of Theorem 1 equal $1 / 12$. -/
theorem sharpness_J_3_1_3 :
    let L := ZLattice.stdEuclideanLattice 3
    let K := sharpBody 3 1 (by omega) 3 (by norm_num)
    let V := sharpSubspace 3 1 (by omega)
    (∏ j : Fin 1, ZLattice.successiveMin L K
        ⟨j, by rw [finrank_euclideanSpace_fin]; omega⟩) *
      quotientCoveringRadius L K V ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) =
      1 / 12 ∧
    ((2 : ℝ) ^ 1 * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1).factorial : ℝ) /
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))).factorial : ℝ)) *
      (ZLattice.covolume L volume / volume.real (K : Set (EuclideanSpace ℝ (Fin 3)))) =
      1 / 12 := by
  have h := sharpness_intermediate_family (n := 3) (r := 1) (by omega) (by omega)
    (T := 3) (by norm_num)
  norm_num at h
  simp only [finrank_euclideanSpace_fin, Fin.prod_univ_one]
  norm_num
  exact h

/-- **Ambient covering radius of $J_{n, r, T}$** (Section 4.3): for $0 < r < n$ and $T \ge 1$,
$\mu(J_{n, r, T}, \mathbb{Z}^n) = \frac{1}{2}\left(1 + \frac{r}{T}\right)$. -/
theorem coveringRadius_sharpBody {n r : ℕ} (hr0 : 0 < r) (hrn : r < n) {T : ℝ} (hT : 1 ≤ T) :
    ZLattice.coveringRadius (ZLattice.stdEuclideanLattice n) (sharpBody n r hrn T hT) =
      1 / 2 * (1 + (r : ℝ) / T) := by
  have hT_pos : 0 < T := by linarith
  let L := ZLattice.stdEuclideanLattice n
  let K := sharpBody n r hrn T hT
  have h0K := zero_mem_interior_sharpBody n r hrn T hT
  set target : ℝ := 1 / 2 * (1 + (r : ℝ) / T)
  have htarget_pos : 0 < target := by positivity
  refine le_antisymm ?_ ?_
  · rw [ZLattice.coveringRadius_def]
    refine csInf_le ⟨0, fun t ht ↦ ht.1⟩ ⟨htarget_pos.le, fun x ↦ ?_⟩
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k : Fin n ↦ (round (x k) : ℝ)
    have hwL : w ∈ L := ZLattice.mem_stdEuclideanLattice_iff.2 fun k ↦ ⟨round (x k), rfl⟩
    refine ⟨w, hwL, mem_smul_set.2 ⟨target⁻¹ • (x - w), ?_,
      by rw [smul_smul, mul_inv_cancel₀ htarget_pos.ne', one_smul]⟩⟩
    rw [SetLike.mem_coe, mem_sharpBody_iff]
    change (∑ i : Fin r, |(target⁻¹ • (x - w)) ⟨i, lt_trans i.isLt hrn⟩|) / T +
      yInfNorm n r hrn (target⁻¹ • (x - w)) ≤ 1
    have hcoord_le : ∀ k : Fin n, |(x - w) k| ≤ 1 / 2 := fun k ↦ by
      simpa [w] using abs_sub_round (x k)
    have hsum_le : (∑ i : Fin r, |(x - w) ⟨i, lt_trans i.isLt hrn⟩|) / T ≤
        1 / 2 * ((r : ℝ) / T) := by
      calc (∑ i : Fin r, |(x - w) ⟨i, lt_trans i.isLt hrn⟩|) / T
          ≤ (∑ _i : Fin r, (1 / 2 : ℝ)) / T :=
              div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hcoord_le _) hT_pos.le
        _ = 1 / 2 * ((r : ℝ) / T) := by simp; ring
    have hy_le : yInfNorm n r hrn (x - w) ≤ 1 / 2 :=
      yInfNorm_le_iff.2 fun j ↦ hcoord_le _
    have hsmul_val :
        (∑ i : Fin r, |(target⁻¹ • (x - w)) ⟨i, lt_trans i.isLt hrn⟩|) / T +
          yInfNorm n r hrn (target⁻¹ • (x - w)) =
        target⁻¹ * ((∑ i : Fin r, |(x - w) ⟨i, lt_trans i.isLt hrn⟩|) / T +
          yInfNorm n r hrn (x - w)) := by
      simp_rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 htarget_pos.le)]
      rw [← Finset.mul_sum, mul_div_assoc,
        yInfNorm_smul_of_nonneg n r hrn (inv_nonneg.2 htarget_pos.le) (x - w), mul_add]
    rw [hsmul_val, inv_mul_le_one₀ htarget_pos]
    change (∑ i : Fin r, |(x - w) ⟨i, lt_trans i.isLt hrn⟩|) / T +
      yInfNorm n r hrn (x - w) ≤ target
    simp only [PiLp.sub_apply] at hsum_le ⊢
    dsimp [target]
    linarith
  · let x0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ (1 / 2 : ℝ)
    obtain ⟨w, hwL, hxw⟩ := ZLattice.exists_mem_sub_mem_coveringRadius_smul L h0K x0
    have hgauge_le : gauge (K : Set (EuclideanSpace ℝ (Fin n))) (x0 - w) ≤
        ZLattice.coveringRadius L K := by
      rcases (ZLattice.coveringRadius_nonneg L K).eq_or_lt with h0 | hpos
      · rw [← h0, Set.zero_smul_set K.nonempty, Set.mem_zero] at hxw
        rw [← h0, hxw, gauge_zero]
      · exact (ConvexBody.gauge_le_iff_mem_smul h0K hpos).2 hxw
    rw [gauge_sharpBody] at hgauge_le
    have hcoord_ge : ∀ k : Fin n, 1 / 2 ≤ |(x0 - w) k| := fun k ↦ by
      obtain ⟨zk, hzk⟩ := ZLattice.mem_stdEuclideanLattice_iff.1 hwL k
      have hval : (x0 - w) k = ((1 - 2 * zk : ℤ) : ℝ) / 2 := by
        simp only [PiLp.sub_apply, x0, hzk]
        push_cast
        ring
      rw [hval, abs_div, abs_two, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), div_mul_cancel₀ _
        (by norm_num : (2 : ℝ) ≠ 0), ← Int.cast_abs]
      have hodd : (1 : ℤ) ≤ |1 - 2 * zk| := by
        rcases le_or_gt zk 0 with hzk_le | hzk_gt
        · rw [abs_of_nonneg (by omega)]; omega
        · rw [abs_of_neg (by omega)]; omega
      exact_mod_cast hodd
    have hsum_ge : 1 / 2 * ((r : ℝ) / T) ≤
        (∑ i : Fin r, |(x0 - w) ⟨i, lt_trans i.isLt hrn⟩|) / T := by
      calc 1 / 2 * ((r : ℝ) / T)
          = (∑ _i : Fin r, (1 / 2 : ℝ)) / T := by simp; ring
        _ ≤ (∑ i : Fin r, |(x0 - w) ⟨i, lt_trans i.isLt hrn⟩|) / T :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hcoord_ge _) hT_pos.le
    have hy_ge : 1 / 2 ≤ yInfNorm n r hrn (x0 - w) :=
      (hcoord_ge ⟨r + 0, by omega⟩).trans
        (Finset.le_sup' (fun j : Fin (n - r) ↦ |(x0 - w) ⟨r + j, by omega⟩|)
          (Finset.mem_univ ⟨0, by omega⟩))
    have hlower : target ≤ sharpFunctional n r hrn T (x0 - w) := by
      change target ≤ (∑ i : Fin r, |(x0 - w) ⟨i, lt_trans i.isLt hrn⟩|) / T +
        yInfNorm n r hrn (x0 - w)
      simp only [PiLp.sub_apply] at hsum_ge ⊢
      dsimp [target]
      linarith
    exact hlower.trans hgauge_le

/-- **Ratio of the two sides of Corollary 2 on $J_{n, r, T}$** (Section 4.3): for $0 < r < n$ and
$T \ge 1$, the left-hand side divided by the right-hand side of Corollary 2 equals
$(1 + r / T)^{n - r}$. -/
theorem sharpBody_coveringRadius_ratio {n r : ℕ} (hr0 : 0 < r) (hrn : r < n) {T : ℝ} (hT : 1 ≤ T) :
    let L := ZLattice.stdEuclideanLattice n
    let K := sharpBody n r hrn T hT
    ((∏ j : Fin r, ZLattice.successiveMin L K
          ⟨j, by rw [finrank_euclideanSpace_fin]; exact lt_trans j.isLt hrn⟩) *
        ZLattice.coveringRadius L K ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - r)) /
      (((2 : ℝ) ^ r * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - r).factorial : ℝ) /
          ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n))).factorial : ℝ)) *
        (ZLattice.covolume L volume / volume.real (K : Set (EuclideanSpace ℝ (Fin n))))) =
      (1 + (r : ℝ) / T) ^ (n - r) := by
  intro L K
  have hT_pos : 0 < T := by linarith
  have hT_ne : T ≠ 0 := hT_pos.ne'
  have hcov : ZLattice.covolume L volume = 1 := covolume_stdEuclideanLattice n
  have hvol := volume_real_sharpBody hr0 hrn hT
  have hmu := coveringRadius_sharpBody hr0 hrn hT
  have hlam : ∀ j : Fin r,
      ZLattice.successiveMin L K
        ⟨j, by rw [finrank_euclideanSpace_fin]; exact lt_trans j.isLt hrn⟩ = 1 / T := by
    intro j
    simpa [one_div] using sharpBody_successiveMin_eq_inv hr0 hrn hT j
  simp only [hlam, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    finrank_euclideanSpace_fin, hcov]
  rw [hmu, hvol]
  have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h2nr_ne : (2 : ℝ) ^ (n - r) ≠ 0 := by positivity
  have hTr_ne : T ^ r ≠ 0 := by positivity
  have hnrf_ne : ((n - r).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - r))
  have hnf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2pow : (2 : ℝ) ^ r * (2 : ℝ) ^ (n - r) = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hrn.le]
  have hTT : (1 / T) ^ r * T ^ r = 1 := by
    rw [← mul_pow, one_div_mul_cancel hT_ne, one_pow]
  have h2half : (1 / 2 : ℝ) ^ (n - r) * (2 : ℝ) ^ (n - r) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [mul_pow, ← h2pow]
  field_simp [hT_ne, h2n_ne, h2nr_ne, hTr_ne, hnrf_ne, hnf_ne]
  calc (1 / T) ^ r * (1 / 2 : ℝ) ^ (n - r) * (2 : ℝ) ^ (n - r) * T ^ r
      = ((1 / T) ^ r * T ^ r) * ((1 / 2 : ℝ) ^ (n - r) * (2 : ℝ) ^ (n - r)) := by ring
    _ = 1 := by rw [hTT, h2half, mul_one]

/-- **Asymptotic sharpness of Corollary 2** (Section 4.3): as $T \to \infty$, the ratio
$(1 + r / T)^{n - r}$ on $J_{n, r, T}$ converges to $1$. -/
theorem tendsto_sharpBody_coveringRadius_ratio (n r : ℕ) :
    Filter.Tendsto
      (fun T : ℝ ↦ (1 + (r : ℝ) / T) ^ (n - r))
      Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun T : ℝ ↦ 1 + (r : ℝ) / T) Filter.atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)
  rw [add_zero] at h1
  simpa using h1.pow (n - r)

section JarnikComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Direct Jarník–Minkowski bound** (Section 4.4): combining Jarník's transference inequality
$\mu(K, \Lambda) \ge \frac{1}{2} \lambda_n(K, \Lambda)$ with the lower bound in Minkowski's
second theorem yields
$$\left(\prod_{j=0}^{r-1} \lambda_j(K, \Lambda)\right) \mu(K, \Lambda)^{\,n - r}
  \ge \frac{2^r}{n!} \frac{\det(\Lambda)}{\mathrm{vol}_n(K)}.$$ -/
theorem jarnik_minkowski_bound
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {K : ConvexBody E}
    (hsymm : ∀ x ∈ K, -x ∈ K) (hint : (interior (K : Set E)).Nonempty)
    {r : ℕ} (hr : r ≤ Module.finrank ℝ E) :
    ((2 : ℝ) ^ r / ((Module.finrank ℝ E).factorial : ℝ)) *
      (ZLattice.covolume L volume / volume.real (K : Set E)) ≤
    (∏ j : Fin r, ZLattice.successiveMin L K ⟨j, lt_of_lt_of_le j.isLt hr⟩) *
      ZLattice.coveringRadius L K ^ (Module.finrank ℝ E - r) := by
  set n : ℕ := Module.finrank ℝ E
  have h0K := zero_mem_interior_of_symm hsymm hint
  have hmink := prod_successiveMin_ge_minkowski_lower L hsymm hint
  have hsplit :
      ∏ i : Fin n, ZLattice.successiveMin L K i =
        (∏ j : Fin r, ZLattice.successiveMin L K ⟨j, lt_of_lt_of_le j.isLt hr⟩) *
          (∏ k : Fin (n - r), ZLattice.successiveMin L K ⟨r + k, by omega⟩) := by
    let e : Fin r ⊕ Fin (n - r) ≃ Fin n :=
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hr)))
    rw [← e.prod_comp, Fintype.prod_sum_type]
    congr 1
  have htail_le :
      (∏ k : Fin (n - r), ZLattice.successiveMin L K ⟨r + k, by omega⟩) ≤
        ((2 : ℝ) * ZLattice.coveringRadius L K) ^ (n - r) := by
    have hpt : ∀ k : Fin (n - r),
        ZLattice.successiveMin L K ⟨r + k, by omega⟩ ≤
          (2 : ℝ) * ZLattice.coveringRadius L K := by
      intro k
      have hlast : r + (k : ℕ) ≤ n - 1 := by omega
      have hmono := ZLattice.monotone_successiveMin L h0K
        (Fin.mk_le_mk.2 hlast : (⟨r + k, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩)
      have hjarnik := ZLattice.half_successiveMin_le_coveringRadius L h0K hsymm
        (⟨n - 1, by omega⟩ : Fin n)
      linarith
    calc ∏ k : Fin (n - r), ZLattice.successiveMin L K ⟨r + k, by omega⟩
        ≤ ∏ _k : Fin (n - r), ((2 : ℝ) * ZLattice.coveringRadius L K) := by
          suffices hsub : ∀ s : Finset (Fin (n - r)),
              ∏ k ∈ s, ZLattice.successiveMin L K ⟨r + k, by omega⟩ ≤
                ∏ _k ∈ s, ((2 : ℝ) * ZLattice.coveringRadius L K) from hsub Finset.univ
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hpt a) ih
              (Finset.prod_nonneg fun k _ ↦ ZLattice.successiveMin_nonneg L K _)
              (by positivity [ZLattice.coveringRadius_nonneg L K])
      _ = ((2 : ℝ) * ZLattice.coveringRadius L K) ^ (n - r) := by
          simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hPr_nn : 0 ≤ ∏ j : Fin r, ZLattice.successiveMin L K ⟨j, lt_of_lt_of_le j.isLt hr⟩ :=
    Finset.prod_nonneg fun j _ ↦ ZLattice.successiveMin_nonneg L K _
  have hcomb :
      ((2 : ℝ) ^ n / (n.factorial : ℝ)) *
        (ZLattice.covolume L volume / volume.real (K : Set E)) ≤
      (∏ j : Fin r, ZLattice.successiveMin L K ⟨j, lt_of_lt_of_le j.isLt hr⟩) *
        ((2 : ℝ) * ZLattice.coveringRadius L K) ^ (n - r) := by
    calc ((2 : ℝ) ^ n / (n.factorial : ℝ)) *
          (ZLattice.covolume L volume / volume.real (K : Set E))
        ≤ ∏ i : Fin n, ZLattice.successiveMin L K i := hmink
      _ = (∏ j : Fin r, ZLattice.successiveMin L K ⟨j, lt_of_lt_of_le j.isLt hr⟩) *
            (∏ k : Fin (n - r), ZLattice.successiveMin L K ⟨r + k, by omega⟩) := hsplit
      _ ≤ (∏ j : Fin r, ZLattice.successiveMin L K ⟨j, lt_of_lt_of_le j.isLt hr⟩) *
            ((2 : ℝ) * ZLattice.coveringRadius L K) ^ (n - r) :=
          mul_le_mul_of_nonneg_left htail_le hPr_nn
  rw [mul_pow] at hcomb
  have h2pow : (2 : ℝ) ^ n = (2 : ℝ) ^ r * (2 : ℝ) ^ (n - r) := by
    rw [← pow_add, Nat.add_sub_cancel' hr]
  have h2nr_pos : (0 : ℝ) < (2 : ℝ) ^ (n - r) := by positivity
  rw [h2pow] at hcomb
  have hcancel :
      (2 : ℝ) ^ (n - r) * (((2 : ℝ) ^ r / (n.factorial : ℝ)) *
        (ZLattice.covolume L volume / volume.real (K : Set E))) ≤
      (2 : ℝ) ^ (n - r) *
        ((∏ j : Fin r, ZLattice.successiveMin L K ⟨j, lt_of_lt_of_le j.isLt hr⟩) *
          ZLattice.coveringRadius L K ^ (n - r)) := by
    linarith [show ((2 : ℝ) ^ r * (2 : ℝ) ^ (n - r) / (n.factorial : ℝ)) *
        (ZLattice.covolume L volume / volume.real (K : Set E)) =
      (2 : ℝ) ^ (n - r) * (((2 : ℝ) ^ r / (n.factorial : ℝ)) *
        (ZLattice.covolume L volume / volume.real (K : Set E))) by ring,
      show (∏ j : Fin r, ZLattice.successiveMin L K ⟨j, lt_of_lt_of_le j.isLt hr⟩) *
        ((2 : ℝ) ^ (n - r) * ZLattice.coveringRadius L K ^ (n - r)) =
      (2 : ℝ) ^ (n - r) *
        ((∏ j : Fin r, ZLattice.successiveMin L K ⟨j, lt_of_lt_of_le j.isLt hr⟩) *
          ZLattice.coveringRadius L K ^ (n - r)) by ring]
  exact le_of_mul_le_mul_left hcancel h2nr_pos

/-- **Strict improvement of Corollary 2 over Jarník–Minkowski** (Section 4.4): whenever
$n - r \ge 2$, the lower bound in Corollary 2 exceeds the direct Jarník–Minkowski lower bound
by the nontrivial factor $(n - r)! > 1$. -/
theorem corollary_improves_jarnik_minkowski
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {K : ConvexBody E}
    (hsymm : ∀ x ∈ K, -x ∈ K) (hint : (interior (K : Set E)).Nonempty)
    {r : ℕ} (hr : r + 2 ≤ Module.finrank ℝ E) :
    ((2 : ℝ) ^ r / ((Module.finrank ℝ E).factorial : ℝ)) *
      (ZLattice.covolume L volume / volume.real (K : Set E)) <
    ((2 : ℝ) ^ r * ((Module.finrank ℝ E - r).factorial : ℝ) /
        ((Module.finrank ℝ E).factorial : ℝ)) *
      (ZLattice.covolume L volume / volume.real (K : Set E)) := by
  have hcov_pos : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  have hvol_pos : 0 < volume.real (K : Set E) := volumeReal_pos_of_symm hsymm hint
  have hratio_pos : 0 < ZLattice.covolume L volume / volume.real (K : Set E) :=
    div_pos hcov_pos hvol_pos
  have hfact_gt : (1 : ℝ) < ((Module.finrank ℝ E - r).factorial : ℝ) := by
    have hnat : 1 < (Module.finrank ℝ E - r).factorial :=
      Nat.one_lt_factorial.2 (by omega)
    exact_mod_cast hnat
  have hbase_pos : 0 < ((2 : ℝ) ^ r / ((Module.finrank ℝ E).factorial : ℝ)) *
      (ZLattice.covolume L volume / volume.real (K : Set E)) := by
    have : (0 : ℝ) < ((Module.finrank ℝ E).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hrewrite :
      ((2 : ℝ) ^ r * ((Module.finrank ℝ E - r).factorial : ℝ) /
          ((Module.finrank ℝ E).factorial : ℝ)) *
        (ZLattice.covolume L volume / volume.real (K : Set E)) =
      (((2 : ℝ) ^ r / ((Module.finrank ℝ E).factorial : ℝ)) *
        (ZLattice.covolume L volume / volume.real (K : Set E))) *
        ((Module.finrank ℝ E - r).factorial : ℝ) := by
    ring
  rw [hrewrite]
  exact lt_mul_of_one_lt_right hbase_pos hfact_gt

end JarnikComparison

end IntermediateSharpnessFamily

end Papers.arxiv_2606_06291

end
