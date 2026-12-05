module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Fulton, Christopher Fulton, Arvind
   Sharma, Aleksandar Tomic, "Retrospective Orthogonal Design: Response-Surface Reconstruction
   from Observational Data", arXiv:2607.26219 (v1), https://arxiv.org/abs/2607.26219v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26219.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Statistics.OptimalDesign.KOptimality
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import PaperLib.Statistics.LinearModel.PartitionedOLS
public import PaperLib.Statistics.GoodnessOfFit.VarianceAccountedFor

/-!
# Retrospective Orthogonal Design: Reference Orthogonality and SS Invariance

This module constructs explicit 1D orthonormal contrast bases (Helmert contrasts and
linear-trend-first orthonormal bases via Euclidean extension) and formalizes Theorem 1
(Reference-Lattice Orthogonality, including positive definiteness and Euclidean condition number
`1`), joint weighted least squares (WLS) with intercept, genuine weighted OLS residual-SS
reductions for Type I / II / III sums of squares, and Corollary 1 (Specification and SS
Invariance) from Lawrence V. Fulton, Christopher P. Fulton, Arvind Sharma, and Aleksandar Tomić,
*Retrospective Orthogonal Design: Response-Surface Reconstruction from Observational Data*
(`arXiv:2607.26219v1`).

## Main declarations

* `Papers.arxiv_2607_26219.helmertContrast`,
  `Papers.arxiv_2607_26219.helmertContrastBasis1D`,
  `Papers.arxiv_2607_26219.linearFirstContrastBasis1D`,
  `Papers.arxiv_2607_26219.linearFirstContrastBasis1D_three`: explicit 1D orthonormal contrast
  bases, including general $L \ge 2$ and closed-form $L = 3$ linear-trend-first bases.
* `Papers.arxiv_2607_26219.rod_reference_lattice_orthogonality`: Theorem 1 establishing
  $\mathbf{W} = n^* \mathbf{I}$, $\mathbf{X}^\top \mathbf{W} \mathbf{X} = c \mathbf{I}$,
  $c > 0$, positive definiteness, and $\kappa_2(\mathbf{X}^\top \mathbf{W} \mathbf{X}) = 1$.
* `Papers.arxiv_2607_26219.augContrastMatrix`,
  `Papers.arxiv_2607_26219.weightedOlsRSSWithIntercept`,
  `Papers.arxiv_2607_26219.rodBlockEstimator`, `Papers.arxiv_2607_26219.rodModelSS`,
  `Papers.arxiv_2607_26219.rodBlockSS`, `Papers.arxiv_2607_26219.rodTypeISS`,
  `Papers.arxiv_2607_26219.rodTypeIISS`, `Papers.arxiv_2607_26219.rodTypeIIISS`: joint
  intercept-augmented WLS formulation and genuine Type I, II, and III weighted OLS RSS reductions.
* `Papers.arxiv_2607_26219.rod_specification_and_ss_invariance`: Corollary 1 unifying joint WLS
  identification, specification invariance, intercept invariance, and Type I / II / III SS
  equality.

## Source correspondence

* `arXiv:2607.26219v1`, Section 3:
  - Theorem 1: `rod_reference_lattice_orthogonality`.
  - Corollary 1: `rod_specification_and_ss_invariance`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators InnerProductSpace Matrix
open ProbabilityTheory Statistics

namespace Papers.arxiv_2607_26219

/-! ### Explicit 1D Orthonormal Contrast Bases -/

private def helmertRawNat (m i : ℕ) : ℝ :=
  if i < m then 1 else if i = m then -(m : ℝ) else 0

private theorem helmertRawNat_of_gt {m i : ℕ} (h : m < i) : helmertRawNat m i = 0 := by
  have h1 : ¬ i < m := by omega
  have h2 : i ≠ m := by omega
  simp [helmertRawNat, h1, h2]

private theorem sum_helmertRawNat_range (m L : ℕ) (hmL : m < L) :
    ∑ i ∈ Finset.range L, helmertRawNat m i = 0 := by
  have hsub : Finset.range (m + 1) ⊆ Finset.range L := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_range_succ]
    have hlt : ∑ i ∈ Finset.range m, helmertRawNat m i = (m : ℝ) := by
      have h1 : ∑ i ∈ Finset.range m, helmertRawNat m i = ∑ _i ∈ Finset.range m, (1 : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [Finset.mem_range] at hi; simp [helmertRawNat, hi]
      simpa using h1
    have heq : helmertRawNat m m = -(m : ℝ) := by simp [helmertRawNat]
    linarith
  · intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    exact helmertRawNat_of_gt hi

private theorem helmertRawNat_mul_of_lt {m₁ m₂ : ℕ} (h : m₁ < m₂) (i : ℕ) :
    helmertRawNat m₁ i * helmertRawNat m₂ i = helmertRawNat m₁ i := by
  by_cases hi1 : i < m₁
  · simp [helmertRawNat, hi1, lt_trans hi1 h]
  · by_cases hi2 : i = m₁
    · subst hi2; simp [helmertRawNat, h]
    · simp [helmertRawNat_of_gt (by omega : m₁ < i)]

private theorem sum_helmertRawNat_sq_range (m L : ℕ) (hmL : m < L) :
    ∑ i ∈ Finset.range L, helmertRawNat m i * helmertRawNat m i = (m : ℝ) * ((m : ℝ) + 1) := by
  have hsub : Finset.range (m + 1) ⊆ Finset.range L := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_range_succ]
    have hlt : ∑ i ∈ Finset.range m, helmertRawNat m i * helmertRawNat m i = (m : ℝ) := by
      have h1 : ∑ i ∈ Finset.range m, helmertRawNat m i * helmertRawNat m i =
          ∑ _i ∈ Finset.range m, (1 : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [Finset.mem_range] at hi; simp [helmertRawNat, hi]
      simpa using h1
    have heq : helmertRawNat m m * helmertRawNat m m = (m : ℝ) * (m : ℝ) := by
      simp [helmertRawNat]
    rw [hlt, heq]; ring
  · intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    rw [helmertRawNat_of_gt hi, zero_mul]

/-- Normalized 1D Helmert contrast on `Fin L` for level $a \in \{1, \ldots, L - 1\}$:
$$u_a(x) = \frac{1}{\sqrt{a(a+1)}} (\mathbf{1}_{x < a} - a \mathbf{1}_{x = a}).$$ -/
noncomputable def helmertContrast {L : ℕ} (a : NonZeroLevel L) (x : Fin L) : ℝ :=
  helmertRawNat a.1.val x.val / Real.sqrt ((a.1.val : ℝ) * ((a.1.val : ℝ) + 1))

theorem helmertContrast_def {L : ℕ} :
    (helmertContrast (L := L)) = fun a x ↦
      (if x.val < a.1.val then 1 else if x.val = a.1.val then -(a.1.val : ℝ) else 0) /
        Real.sqrt ((a.1.val : ℝ) * ((a.1.val : ℝ) + 1)) := by
  rfl

@[simp, grind =]
theorem helmertContrast_apply {L : ℕ} (a : NonZeroLevel L) (x : Fin L) :
    helmertContrast a x =
      (if x.val < a.1.val then 1 else if x.val = a.1.val then -(a.1.val : ℝ) else 0) /
        Real.sqrt ((a.1.val : ℝ) * ((a.1.val : ℝ) + 1)) := by
  rfl

/-- Explicit normalized Helmert contrast basis on `Fin L` for any lattice resolution
$L \in \mathbb{N}$, witnessing that `OrthonormalContrastBasis1D L` is inhabited for all $L$. -/
noncomputable def helmertContrastBasis1D (L : ℕ) : OrthonormalContrastBasis1D L where
  contrast := helmertContrast
  sum_eq_zero a := by
    simp only [helmertContrast, div_eq_mul_inv, ← Finset.sum_mul]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ helmertRawNat a.1.val i),
      sum_helmertRawNat_range a.1.val L a.1.isLt, zero_mul]
  orthonormal a b := by
    let sa : ℝ := Real.sqrt ((a.1.val : ℝ) * ((a.1.val : ℝ) + 1))
    let sb : ℝ := Real.sqrt ((b.1.val : ℝ) * ((b.1.val : ℝ) + 1))
    have hrewrite :
        (∑ x : Fin L, helmertContrast a x * helmertContrast b x) =
          (∑ i ∈ Finset.range L, helmertRawNat a.1.val i * helmertRawNat b.1.val i) /
            (sa * sb) := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun i ↦ helmertRawNat a.1.val i * helmertRawNat b.1.val i),
        div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change (helmertRawNat a.1.val x.val / sa) * (helmertRawNat b.1.val x.val / sb) = _
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    rw [hrewrite]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      rw [sum_helmertRawNat_sq_range a.1.val L a.1.isLt]
      have hpos : 0 < (a.1.val : ℝ) * ((a.1.val : ℝ) + 1) := by
        have ha : (0 : ℝ) < a.1.val := Nat.cast_pos.mpr (Nat.pos_of_ne_zero a.2)
        positivity
      rw [Real.mul_self_sqrt hpos.le, div_self hpos.ne']
    · simp only [hab, ↓reduceIte]
      have hval : a.1.val ≠ b.1.val := fun h ↦ hab (Subtype.ext (Fin.ext h))
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · simp only [helmertRawNat_mul_of_lt hlt, sum_helmertRawNat_range a.1.val L a.1.isLt,
          zero_div]
      · have hcomm : ∑ i ∈ Finset.range L, helmertRawNat a.1.val i * helmertRawNat b.1.val i =
            ∑ i ∈ Finset.range L, helmertRawNat b.1.val i * helmertRawNat a.1.val i :=
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [hcomm]
        simp only [helmertRawNat_mul_of_lt hgt, sum_helmertRawNat_range b.1.val L b.1.isLt,
          zero_div]

noncomputable instance instInhabitedOrthonormalContrastBasis1D (L : ℕ) :
    Inhabited (OrthonormalContrastBasis1D L) :=
  ⟨helmertContrastBasis1D L⟩

private theorem sum_centered_fin (L : ℕ) :
    ∑ x : Fin L, ((x : ℝ) - ((L : ℝ) - 1) / 2) = 0 := by
  cases L with
  | zero => simp
  | succ n =>
    let f : Fin (n + 1) → ℝ := fun x ↦ (x : ℝ) - ((↑(n + 1) : ℝ) - 1) / 2
    have hrev : ∑ x, f x = ∑ x, f (Fin.rev x) := (Equiv.sum_comp Fin.revPerm f).symm
    have hadd : ∑ x, (f x + f (Fin.rev x)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hval : ((Fin.rev x : Fin (n + 1)) : ℝ) = (↑(n + 1) : ℝ) - 1 - (x : ℝ) := by
        rw [Fin.val_rev, Nat.cast_sub x.isLt]; push_cast; ring
      dsimp only [f]; rw [hval]; ring
    rw [Finset.sum_add_distrib, ← hrev] at hadd
    linarith

private theorem sum_centered_fin_sq_pos {L : ℕ} (hL : 2 ≤ L) :
    0 < ∑ t : Fin L, ((t : ℝ) - ((L : ℝ) - 1) / 2) ^ 2 := by
  let t₀ : Fin L := ⟨0, by omega⟩
  have hsingle : ((t₀ : ℝ) - ((L : ℝ) - 1) / 2) ^ 2 ≤
      ∑ t : Fin L, ((t : ℝ) - ((L : ℝ) - 1) / 2) ^ 2 :=
    Finset.single_le_sum (f := fun t : Fin L ↦ ((t : ℝ) - ((L : ℝ) - 1) / 2) ^ 2)
      (fun t _ ↦ sq_nonneg _) (Finset.mem_univ t₀)
  have hne : (t₀ : ℝ) - ((L : ℝ) - 1) / 2 ≠ 0 := by
    have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    simp only [t₀, Nat.cast_zero]; linarith
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hne) hsingle

private noncomputable def linearFirstVec0 (L : ℕ) : EuclideanSpace ℝ (Fin L) :=
  WithLp.toLp 2 (fun _ : Fin L ↦ 1 / Real.sqrt L)

private noncomputable def linearFirstVec1 (L : ℕ) : EuclideanSpace ℝ (Fin L) :=
  WithLp.toLp 2 (fun x : Fin L ↦
    ((x : ℝ) - ((L : ℝ) - 1) / 2) / Real.sqrt (∑ t : Fin L, ((t : ℝ) - ((L : ℝ) - 1) / 2) ^ 2))

private noncomputable def linearFirstSeed (L : ℕ) (a : Fin L) : EuclideanSpace ℝ (Fin L) :=
  if a.val = 0 then linearFirstVec0 L else if a.val = 1 then linearFirstVec1 L else 0

private theorem inner_linearFirstVec0_vec1 (L : ℕ) :
    ⟪linearFirstVec0 L, linearFirstVec1 L⟫_ℝ = 0 := by
  simp only [linearFirstVec0, linearFirstVec1, EuclideanSpace.inner_toLp_toLp, dotProduct,
    star_trivial]
  let d := Real.sqrt (∑ t : Fin L, ((t : ℝ) - ((L : ℝ) - 1) / 2) ^ 2) * Real.sqrt L
  have hfactor : (∑ x : Fin L, (((x : ℝ) - ((L : ℝ) - 1) / 2) /
      Real.sqrt (∑ t : Fin L, ((t : ℝ) - ((L : ℝ) - 1) / 2) ^ 2)) * (1 / Real.sqrt L)) =
      (1 / d) * ∑ x : Fin L, ((x : ℝ) - ((L : ℝ) - 1) / 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_; dsimp only [d]; ring
  rw [hfactor, sum_centered_fin, mul_zero]

private theorem orthonormal_linearFirstSeed {L : ℕ} (hL : 2 ≤ L) :
    Orthonormal ℝ (({a : Fin L | a.val < 2} : Set (Fin L)).domRestrict (linearFirstSeed L)) := by
  rw [orthonormal_iff_ite]
  intro ⟨i, hi⟩ ⟨j, hj⟩
  have hi2 : i.val = 0 ∨ i.val = 1 := by simp only [Set.mem_ofPred_eq] at hi; omega
  have hj2 : j.val = 0 ∨ j.val = 1 := by simp only [Set.mem_ofPred_eq] at hj; omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hSpos : 0 < ∑ t : Fin L, ((t : ℝ) - ((L : ℝ) - 1) / 2) ^ 2 := sum_centered_fin_sq_pos hL
  simp only [Set.domRestrict_apply, linearFirstSeed]
  rcases hi2 with hi0 | hi1 <;> rcases hj2 with hj0 | hj1
  · have hij : (⟨i, hi⟩ : {a : Fin L | a.val < 2}) = ⟨j, hj⟩ :=
      Subtype.ext (Fin.ext (hi0.trans hj0.symm))
    simp only [hi0, hj0, hij, ↓reduceIte, linearFirstVec0, EuclideanSpace.inner_toLp_toLp,
      dotProduct, star_trivial, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hLpos.le, mul_div_cancel₀ _ hLpos.ne']
  · have hij : (⟨i, hi⟩ : {a : Fin L | a.val < 2}) ≠ ⟨j, hj⟩ := fun h ↦ by cases h; omega
    simp only [hi0, hj1, hij, ↓reduceIte, Nat.one_ne_zero, inner_linearFirstVec0_vec1]
  · have hij : (⟨i, hi⟩ : {a : Fin L | a.val < 2}) ≠ ⟨j, hj⟩ := fun h ↦ by cases h; omega
    simp only [hi1, hj0, hij, ↓reduceIte, Nat.one_ne_zero]
    rw [real_inner_comm, inner_linearFirstVec0_vec1]
  · have hij : (⟨i, hi⟩ : {a : Fin L | a.val < 2}) = ⟨j, hj⟩ :=
      Subtype.ext (Fin.ext (hi1.trans hj1.symm))
    simp only [hi1, hj1, hij, ↓reduceIte, Nat.one_ne_zero, linearFirstVec1,
      EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial, ← sq, div_pow,
      ← Finset.sum_div]
    rw [Real.sq_sqrt hSpos.le, div_self hSpos.ne']

private noncomputable def linearFirstExtendedBasis {L : ℕ} (hL : 2 ≤ L) :
    OrthonormalBasis (Fin L) ℝ (EuclideanSpace ℝ (Fin L)) :=
  Classical.choose
    ((orthonormal_linearFirstSeed hL).exists_orthonormalBasis_extension_of_card_eq
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin L)))

private theorem linearFirstExtendedBasis_spec {L : ℕ} (hL : 2 ≤ L) (a : Fin L) (ha : a.val < 2) :
    linearFirstExtendedBasis hL a = linearFirstSeed L a :=
  Classical.choose_spec
    ((orthonormal_linearFirstSeed hL).exists_orthonormalBasis_extension_of_card_eq
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin L)))
    a ha

/-- 1D orthonormal contrast basis for any resolution $L \ge 2$ whose index-$1$ contrast is the
normalized centered linear trend $x \mapsto (x - (L - 1)/2) / \|\cdot\|_2$, extended to a full
orthonormal basis of `EuclideanSpace ℝ (Fin L)`. -/
noncomputable def linearFirstContrastBasis1D {L : ℕ} (hL : 2 ≤ L) :
    OrthonormalContrastBasis1D L where
  contrast a x := (linearFirstExtendedBasis hL a.1).ofLp x
  sum_eq_zero a := by
    let a0 : Fin L := ⟨0, by omega⟩
    have ha0 : a0 ≠ a.1 := fun h ↦ a.2 (by rw [← h])
    have horth : ⟪linearFirstExtendedBasis hL a0, linearFirstExtendedBasis hL a.1⟫_ℝ = 0 :=
      (linearFirstExtendedBasis hL).inner_eq_zero ha0
    have ha0_eq : linearFirstExtendedBasis hL a0 = linearFirstVec0 L := by
      rw [linearFirstExtendedBasis_spec hL a0 (by simp [a0])]; simp [linearFirstSeed, a0]
    rw [ha0_eq, EuclideanSpace.inner_eq_star_dotProduct] at horth
    have hLpos : (0 : ℝ) < Real.sqrt L := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < L))
    have hsum : (∑ x : Fin L, (linearFirstExtendedBasis hL a.1).ofLp x) * (1 / Real.sqrt L) =
        0 := by
      simpa [dotProduct, star_trivial, linearFirstVec0, Finset.sum_mul] using horth
    exact (mul_eq_zero.mp hsum).resolve_right (one_div_ne_zero hLpos.ne')
  orthonormal a b := by
    have h := (linearFirstExtendedBasis hL).inner_eq_ite a.1 b.1
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    have hcomm : (∑ x : Fin L, (linearFirstExtendedBasis hL a.1).ofLp x *
        (linearFirstExtendedBasis hL b.1).ofLp x) = (linearFirstExtendedBasis hL b.1).ofLp ⬝ᵥ
        star ((linearFirstExtendedBasis hL a.1).ofLp) := by
      simp only [dotProduct, star_trivial]
      exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    rw [hcomm, h]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : a.1 ≠ b.1 := fun heq ↦ hab (Subtype.ext heq)
      simp [hab, hne]

/-- The extended basis `linearFirstContrastBasis1D hL` satisfies `IsLinearTrendFirst`. -/
theorem linearFirstContrastBasis1D_isLinearTrendFirst {L : ℕ} (hL : 2 ≤ L) :
    IsLinearTrendFirst hL (linearFirstContrastBasis1D hL) := by
  rw [isLinearTrendFirst_iff]
  let S : ℝ := ∑ t : Fin L, ((t : ℝ) - ((L : ℝ) - 1) / 2) ^ 2
  refine ⟨1 / Real.sqrt S, one_div_pos.mpr (Real.sqrt_pos.mpr (sum_centered_fin_sq_pos hL)),
    fun x ↦ ?_⟩
  let a1 : Fin L := ⟨1, by omega⟩
  have ha1_eq : linearFirstExtendedBasis hL a1 = linearFirstVec1 L := by
    rw [linearFirstExtendedBasis_spec hL a1 (by simp [a1])]; simp [linearFirstSeed, a1]
  change (linearFirstExtendedBasis hL a1).ofLp x = _
  rw [ha1_eq]; simp only [linearFirstVec1, WithLp.ofLp_toLp]; ring

/-- Explicit closed-form 1D orthonormal contrast basis at resolution $L = 3$ placing the linear
trend $(-1/\sqrt{2}, 0, 1/\sqrt{2})$ at index $1$ and the quadratic contrast
$(1/\sqrt{6}, -2/\sqrt{6}, 1/\sqrt{6})$ at index $2$. -/
noncomputable def linearFirstContrastBasis1D_three : OrthonormalContrastBasis1D 3 where
  contrast a x :=
    if a.1.val = 1 then ![-1 / Real.sqrt 2, 0, 1 / Real.sqrt 2] x
    else ![1 / Real.sqrt 6, -2 / Real.sqrt 6, 1 / Real.sqrt 6] x
  sum_eq_zero a := by
    have ha : a.1.val = 1 ∨ a.1.val = 2 := by have := a.1.isLt; have := a.2; omega
    rw [Fin.sum_univ_three]
    rcases ha with h1 | h2
    · simp only [h1, ↓reduceIte, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    · simp only [h2, OfNat.ofNat_ne_one, ↓reduceIte, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; ring
  orthonormal a b := by
    have ha : a.1.val = 1 ∨ a.1.val = 2 := by have := a.1.isLt; have := a.2; omega
    have hb : b.1.val = 1 ∨ b.1.val = 2 := by have := b.1.isLt; have := b.2; omega
    rw [Fin.sum_univ_three]
    rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
    · have hab : a = b := Subtype.ext (Fin.ext (ha1.trans hb1.symm))
      simp only [hb1, hab, ↓reduceIte, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp; linarith
    · have hab : a ≠ b := fun h ↦ by
        have := congrArg (fun z : NonZeroLevel 3 ↦ z.1.val) h; omega
      simp only [ha1, hb2, hab, OfNat.ofNat_ne_one, ↓reduceIte, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · have hab : a ≠ b := fun h ↦ by
        have := congrArg (fun z : NonZeroLevel 3 ↦ z.1.val) h; omega
      simp only [ha2, hb1, hab, OfNat.ofNat_ne_one, ↓reduceIte, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · have hab : a = b := Subtype.ext (Fin.ext (ha2.trans hb2.symm))
      simp only [hb2, hab, OfNat.ofNat_ne_one, ↓reduceIte, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      field_simp; linarith

@[simp, grind =]
theorem linearFirstContrastBasis1D_three_contrast (a : NonZeroLevel 3) (x : Fin 3) :
    linearFirstContrastBasis1D_three.contrast a x =
      if a.1.val = 1 then ![-1 / Real.sqrt 2, 0, 1 / Real.sqrt 2] x
      else ![1 / Real.sqrt 6, -2 / Real.sqrt 6, 1 / Real.sqrt 6] x := by
  rfl

/-- The explicit $L = 3$ contrast basis `linearFirstContrastBasis1D_three` satisfies
`IsLinearTrendFirst`. -/
theorem linearFirstContrastBasis1D_three_isLinearTrendFirst :
    IsLinearTrendFirst (by decide : 2 ≤ 3) linearFirstContrastBasis1D_three := by
  rw [isLinearTrendFirst_iff]
  refine ⟨1 / Real.sqrt 2, by positivity, fun x ↦ ?_⟩
  fin_cases x <;> simp <;> ring

/-! ### Theorem 1: Reference-Lattice Orthogonality -/

/-- Every nonintercept tensor-product contrast column sums to zero across the full $L^k$
lattice. -/
theorem sum_unscaledContrast_eq_zero {k L : ℕ} (B : OrthonormalContrastBasis1D L)
    (m : NonInterceptContrast k L) :
    ∑ g : LatticeCell k L, unscaledContrast B m.val g = 0 := by
  simp only [unscaledContrast_def]
  rw [← Fintype.prod_sum]
  rcases m.2 with ⟨j, hj⟩
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp [B.sum_factor1D (m.val j), hj]

/-- Tensor-product inner product identity across the $L^k$ reference lattice. -/
theorem sum_unscaledContrast_mul_unscaledContrast {k L : ℕ} (B : OrthonormalContrastBasis1D L)
    (m m' : Fin k → Fin L) :
    ∑ g : LatticeCell k L, unscaledContrast B m g * unscaledContrast B m' g =
      if m = m' then (L : ℝ) ^ (k - interactionOrder m) else 0 := by
  have hprod : (∑ g : LatticeCell k L, unscaledContrast B m g * unscaledContrast B m' g) =
      ∏ j : Fin k, ∑ x : Fin L, B.factor1D (m j) x * B.factor1D (m' j) x := by
    simp_rw [unscaledContrast_def, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun j x ↦ B.factor1D (m j) x * B.factor1D (m' j) x).symm
  rw [hprod]
  by_cases hmm : m = m'
  · subst hmm
    simp only [↓reduceIte, B.sum_factor1D_mul_factor1D]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, card_zero_coords]
  · simp only [hmm, ↓reduceIte]
    obtain ⟨j, hj⟩ : ∃ j : Fin k, m j ≠ m' j := Function.ne_iff.mp hmm
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [B.sum_factor1D_mul_factor1D, hj]

/-- Unscaled squared norm $\sum_g U_{\mathbf{m}}(g)^2 = L^{k - d(\mathbf{m})}$. -/
theorem unscaledContrast_norm_sq {k L : ℕ} (B : OrthonormalContrastBasis1D L)
    (m : Fin k → Fin L) :
    ∑ g : LatticeCell k L, unscaledContrast B m g ^ 2 = (L : ℝ) ^ (k - interactionOrder m) := by
  simpa [sq] using sum_unscaledContrast_mul_unscaledContrast B m m

/-- Unweighted Gram matrix identity
$\mathbf{X}^\top \mathbf{X} = L^{k - 1} \mathbf{I}_{L^k - 1}$. -/
theorem rodContrastMatrix_transpose_mul_self {k L : ℕ} (B : OrthonormalContrastBasis1D L) :
    (rodContrastMatrix B).transpose * rodContrastMatrix B =
      (L : ℝ) ^ (k - 1) •
        (1 : Matrix (NonInterceptContrast k L) (NonInterceptContrast k L) ℝ) := by
  ext m₁ m₂
  rw [Matrix.mul_apply]
  have hsum :
      (∑ g : LatticeCell k L, (rodContrastMatrix B).transpose m₁ g * rodContrastMatrix B g m₂) =
        (interactionScale L (interactionOrder m₁.val) *
          interactionScale L (interactionOrder m₂.val)) *
          ∑ g : LatticeCell k L, unscaledContrast B m₁.val g * unscaledContrast B m₂.val g := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp only [Matrix.transpose_apply, rodContrastMatrix_apply]; ring
  rw [hsum, sum_unscaledContrast_mul_unscaledContrast]
  by_cases hm : m₁ = m₂
  · subst hm
    simp only [↓reduceIte, ← sq,
      interactionScale_sq_mul_unscaled_norm (one_le_interactionOrder m₁)
        (interactionOrder_le k L m₁.val)]
    simp
  · have hne : m₁.val ≠ m₂.val := fun h ↦ hm (Subtype.ext h)
    simp [hm, hne]

/-- Weighted Gram identity $\mathbf{X}^\top \mathbf{W} \mathbf{X} = c \mathbf{I}$. -/
theorem rodContrastMatrix_transpose_weight_mul_self {k L : ℕ}
    (B : OrthonormalContrastBasis1D L) (nStar : ℝ) :
    (rodContrastMatrix B).transpose * rodWeightMatrix k L nStar * rodContrastMatrix B =
      rodGramScalar k L nStar •
        (1 : Matrix (NonInterceptContrast k L) (NonInterceptContrast k L) ℝ) := by
  rw [rodWeightMatrix_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    rodContrastMatrix_transpose_mul_self, smul_smul, rodGramScalar_def]

/-- Every column of `rodContrastMatrix B` is $\mathbf{W}$-orthogonal to constant vectors. -/
theorem rodContrastMatrix_transpose_weight_mulVec_const {k L : ℕ}
    (B : OrthonormalContrastBasis1D L) (nStar β₀ : ℝ) :
    ((rodContrastMatrix B).transpose * rodWeightMatrix k L nStar).mulVec (fun _ ↦ β₀) = 0 := by
  rw [rodWeightMatrix_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec]
  ext m
  simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    rodContrastMatrix_apply, smul_eq_mul, Pi.zero_apply]
  have hsum :
      (∑ g : LatticeCell k L,
          interactionScale L (interactionOrder m.val) * unscaledContrast B m.val g * β₀) =
        (β₀ * interactionScale L (interactionOrder m.val)) *
          ∑ g : LatticeCell k L, unscaledContrast B m.val g := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ ↦ by ring
  rw [hsum, sum_unscaledContrast_eq_zero, mul_zero, mul_zero]

/-- Gram identity form of Reference-Lattice Orthogonality for $k \ge 0$, $L \ge 1$, $n^* > 0$. -/
theorem rod_reference_lattice_orthogonality_gram {k L : ℕ} (B : OrthonormalContrastBasis1D L)
    (nStar : ℝ) (hL : 1 ≤ L) (hn : 0 < nStar) :
    rodWeightMatrix k L nStar = nStar • (1 : Matrix (LatticeCell k L) (LatticeCell k L) ℝ) ∧
      (rodContrastMatrix B).transpose * rodWeightMatrix k L nStar * rodContrastMatrix B =
        rodGramScalar k L nStar •
          (1 : Matrix (NonInterceptContrast k L) (NonInterceptContrast k L) ℝ) ∧
      0 < rodGramScalar k L nStar :=
  ⟨rodWeightMatrix_eq_smul_one k L nStar,
    rodContrastMatrix_transpose_weight_mul_self B nStar, rodGramScalar_pos hL hn⟩

/-- Reference-Lattice Orthogonality (Theorem 1): on a full, balanced $L^k$ lattice ($k \ge 1$,
$L \ge 2$, $n^* > 0$), $\mathbf{W} = n^* \mathbf{I}_{L^k}$,
$\mathbf{X}^\top \mathbf{W} \mathbf{X} = n^* L^{k - 1} \mathbf{I} = c \mathbf{I}$ with $c > 0$,
$\mathbf{X}^\top \mathbf{W} \mathbf{X}$ is positive definite, and $\kappa_2 = 1$. -/
theorem rod_reference_lattice_orthogonality {k L : ℕ} (B : OrthonormalContrastBasis1D L)
    (nStar : ℝ) (hk : 1 ≤ k) (hL : 2 ≤ L) (hn : 0 < nStar) :
    rodWeightMatrix k L nStar = nStar • (1 : Matrix (LatticeCell k L) (LatticeCell k L) ℝ) ∧
      (rodContrastMatrix B).transpose * rodWeightMatrix k L nStar * rodContrastMatrix B =
        rodGramScalar k L nStar •
          (1 : Matrix (NonInterceptContrast k L) (NonInterceptContrast k L) ℝ) ∧
      0 < rodGramScalar k L nStar ∧
      ((rodContrastMatrix B).transpose * rodWeightMatrix k L nStar * rodContrastMatrix B).PosDef ∧
      ((rodContrastMatrix B).transpose * rodWeightMatrix k L nStar *
        rodContrastMatrix B).l2CondNumber = 1 := by
  have _ : Nonempty (NonInterceptContrast k L) :=
    ⟨⟨fun _ ↦ ⟨1, by omega⟩, ⟨⟨0, by omega⟩, by simp⟩⟩⟩
  have hgram := rodContrastMatrix_transpose_weight_mul_self (k := k) B nStar
  have hpos : 0 < rodGramScalar k L nStar := rodGramScalar_pos (k := k) (by omega) hn
  have hposdef : ((rodContrastMatrix B).transpose * rodWeightMatrix k L nStar *
      rodContrastMatrix B).PosDef := hgram ▸ Matrix.PosDef.one.smul hpos
  have hcond : ((rodContrastMatrix B).transpose * rodWeightMatrix k L nStar *
      rodContrastMatrix B).l2CondNumber = 1 :=
    (ProbabilityTheory.l2CondNumber_eq_one_iff hposdef).mpr ⟨rodGramScalar k L nStar, hpos, hgram⟩
  exact ⟨rodWeightMatrix_eq_smul_one k L nStar, hgram, hpos, hposdef, hcond⟩

/-! ### Retained Blocks, Joint WLS With Intercept, and Corollary 1 -/

private theorem retainedBlockMatrix_transpose_mul_apply {k L : ℕ}
    (B : OrthonormalContrastBasis1D L) (J₁ J₂ : Finset (NonInterceptContrast k L))
    (m₁ : J₁) (m₂ : J₂) :
    ∑ g : LatticeCell k L,
        (retainedBlockMatrix B J₁).transpose m₁ g * retainedBlockMatrix B J₂ g m₂ =
      if m₁.val = m₂.val then (L : ℝ) ^ (k - 1) else 0 := by
  have h := congrFun (congrFun (rodContrastMatrix_transpose_mul_self B) m₁.val) m₂.val
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, retainedBlockMatrix_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] using h

/-- Inherited block orthogonality:
$\mathbf{X}_J^\top \mathbf{W} \mathbf{X}_J = c \mathbf{I}_{|J|}$. -/
theorem retainedBlockMatrix_transpose_weight_mul_self {k L : ℕ}
    (B : OrthonormalContrastBasis1D L) (nStar : ℝ) (J : Finset (NonInterceptContrast k L)) :
    (retainedBlockMatrix B J).transpose * rodWeightMatrix k L nStar * retainedBlockMatrix B J =
      rodGramScalar k L nStar • (1 : Matrix J J ℝ) := by
  rw [rodWeightMatrix_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  ext m₁ m₂
  rw [Matrix.smul_apply, Matrix.mul_apply, retainedBlockMatrix_transpose_mul_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, smul_eq_mul, rodGramScalar_def]
  by_cases h : m₁ = m₂
  · subst h; simp
  · have hne : m₁.val ≠ m₂.val := fun hv ↦ h (Subtype.ext hv)
    simp [h, hne]

/-- Cross-block $\mathbf{W}$-orthogonality for disjoint retained blocks $J_1, J_2$. -/
theorem retainedBlockMatrix_transpose_weight_mul_of_disjoint {k L : ℕ}
    (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    {J₁ J₂ : Finset (NonInterceptContrast k L)} (hdisj : Disjoint J₁ J₂) :
    (retainedBlockMatrix B J₁).transpose * rodWeightMatrix k L nStar * retainedBlockMatrix B J₂ =
      0 := by
  rw [rodWeightMatrix_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  ext m₁ m₂
  rw [Matrix.smul_apply, Matrix.mul_apply, retainedBlockMatrix_transpose_mul_apply]
  have hne : m₁.val ≠ m₂.val := fun h ↦ Finset.disjoint_left.mp hdisj m₁.prop (h ▸ m₂.prop)
  simp [hne]

/-- Full weighted contrast projection vector $\mathbf{X}^\top \mathbf{W} \mathbf{y}$. -/
noncomputable def rodWeightedProj {k L : ℕ} (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    (y : LatticeCell k L → ℝ) : NonInterceptContrast k L → ℝ :=
  ((rodContrastMatrix B).transpose * rodWeightMatrix k L nStar).mulVec y

theorem rodWeightedProj_def {k L : ℕ} (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    (y : LatticeCell k L → ℝ) :
    rodWeightedProj B nStar y =
      ((rodContrastMatrix B).transpose * rodWeightMatrix k L nStar).mulVec y := by
  rfl

@[simp, grind =]
theorem retainedBlockMatrix_transpose_weight_mulVec_apply {k L : ℕ}
    (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    (J : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) (m : J) :
    ((retainedBlockMatrix B J).transpose * rodWeightMatrix k L nStar).mulVec y m =
      rodWeightedProj B nStar y m.val := by
  simp only [rodWeightedProj_def, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply, retainedBlockMatrix_apply]

/-- Every retained block $\mathbf{X}_J$ is $\mathbf{W}$-orthogonal to constant vectors. -/
theorem retainedBlockMatrix_transpose_weight_mulVec_const {k L : ℕ}
    (B : OrthonormalContrastBasis1D L) (nStar β₀ : ℝ)
    (J : Finset (NonInterceptContrast k L)) :
    ((retainedBlockMatrix B J).transpose *
      rodWeightMatrix k L nStar).mulVec (fun _ ↦ β₀) = 0 := by
  ext m
  rw [retainedBlockMatrix_transpose_weight_mulVec_apply, rodWeightedProj_def,
    rodContrastMatrix_transpose_weight_mulVec_const, Pi.zero_apply, Pi.zero_apply]

/-- Weighted least-squares contrast estimator
$\widehat{\boldsymbol{\beta}}_J = c^{-1} \mathbf{X}_J^\top \mathbf{W} \mathbf{y}$. -/
noncomputable def rodBlockEstimator {k L : ℕ} (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    (J : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) : J → ℝ :=
  (rodGramScalar k L nStar)⁻¹ •
    ((retainedBlockMatrix B J).transpose * rodWeightMatrix k L nStar).mulVec y

theorem rodBlockEstimator_def {k L : ℕ} (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    (J : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) :
    rodBlockEstimator B nStar J y =
      (rodGramScalar k L nStar)⁻¹ •
        ((retainedBlockMatrix B J).transpose * rodWeightMatrix k L nStar).mulVec y := by
  rfl

@[simp, grind =]
theorem rodBlockEstimator_apply {k L : ℕ} (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    (J : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) (m : J) :
    rodBlockEstimator B nStar J y m =
      (rodGramScalar k L nStar)⁻¹ * rodWeightedProj B nStar y m.val := by
  rw [rodBlockEstimator_def, Pi.smul_apply, smul_eq_mul,
    retainedBlockMatrix_transpose_weight_mulVec_apply]

/-- Unique solution characterization of `rodBlockEstimator` via the weighted normal equations. -/
theorem rodBlockEstimator_eq_iff_normalEquations {k L : ℕ}
    (B : OrthonormalContrastBasis1D L) (nStar : ℝ) (hL : 1 ≤ L) (hn : nStar ≠ 0)
    (S : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) (β : S → ℝ) :
    ((retainedBlockMatrix B S).transpose * rodWeightMatrix k L nStar *
        retainedBlockMatrix B S).mulVec β =
      ((retainedBlockMatrix B S).transpose * rodWeightMatrix k L nStar).mulVec y ↔
      β = rodBlockEstimator B nStar S y := by
  have hc : rodGramScalar k L nStar ≠ 0 := rodGramScalar_ne_zero hL hn
  rw [retainedBlockMatrix_transpose_weight_mul_self, Matrix.smul_mulVec, Matrix.one_mulVec]
  constructor
  · intro h
    ext m
    have hm := congrFun h m
    simp only [Pi.smul_apply, smul_eq_mul,
      retainedBlockMatrix_transpose_weight_mulVec_apply] at hm
    rw [rodBlockEstimator_apply, ← hm, inv_mul_cancel_left₀ hc]
  · rintro rfl; ext m; simp [mul_inv_cancel_left₀ hc]

/-- Specification invariance of `rodBlockEstimator` under `J ⊆ S`. -/
theorem rodBlockEstimator_restrict {k L : ℕ} (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    {J S : Finset (NonInterceptContrast k L)} (hJS : J ⊆ S) (y : LatticeCell k L → ℝ) (m : J) :
    rodBlockEstimator B nStar S y ⟨m.val, hJS m.prop⟩ = rodBlockEstimator B nStar J y m := by
  simp

/-- Intercept subtraction invariance of `rodBlockEstimator`. -/
theorem rodBlockEstimator_sub_const {k L : ℕ} (B : OrthonormalContrastBasis1D L)
    (nStar β₀ : ℝ) (J : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) :
    rodBlockEstimator B nStar J (fun g ↦ y g - β₀) = rodBlockEstimator B nStar J y := by
  have hsub : (fun g : LatticeCell k L ↦ y g - β₀) = y - fun _ ↦ β₀ := rfl
  rw [rodBlockEstimator_def, rodBlockEstimator_def, hsub, Matrix.mulVec_sub,
    retainedBlockMatrix_transpose_weight_mulVec_const, sub_zero]

/-- Fitted cell-mean contrast contribution $\widehat{\mathbf{y}}_A =
\mathbf{X}_A \widehat{\boldsymbol{\beta}}_A$. -/
noncomputable def rodFittedVector {k L : ℕ} (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    (A : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) : LatticeCell k L → ℝ :=
  (retainedBlockMatrix B A).mulVec (rodBlockEstimator B nStar A y)

theorem rodFittedVector_def {k L : ℕ} (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    (A : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) :
    rodFittedVector B nStar A y =
      (retainedBlockMatrix B A).mulVec (rodBlockEstimator B nStar A y) := by
  rfl

/-- Weighted regression sum of squares $SS(A) = \widehat{\mathbf{y}}_A^\top \mathbf{W}
\widehat{\mathbf{y}}_A$. -/
noncomputable def rodModelSS {k L : ℕ} (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    (A : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) : ℝ :=
  dotProduct (rodFittedVector B nStar A y)
    ((rodWeightMatrix k L nStar).mulVec (rodFittedVector B nStar A y))

theorem rodModelSS_def {k L : ℕ} (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    (A : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) :
    rodModelSS B nStar A y =
      dotProduct (rodFittedVector B nStar A y)
        ((rodWeightMatrix k L nStar).mulVec (rodFittedVector B nStar A y)) := by
  rfl

/-- Direct block sum of squares
$SS_J = c^{-1} \|\mathbf{X}_J^\top \mathbf{W} \mathbf{y}\|_2^2$. -/
noncomputable def rodBlockSS {k L : ℕ} (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    (J : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) : ℝ :=
  (rodGramScalar k L nStar)⁻¹ *
    ∑ m : J, (((retainedBlockMatrix B J).transpose * rodWeightMatrix k L nStar).mulVec y m) ^ 2

theorem rodBlockSS_def {k L : ℕ} (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    (J : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) :
    rodBlockSS B nStar J y =
      (rodGramScalar k L nStar)⁻¹ *
        ∑ m : J,
          (((retainedBlockMatrix B J).transpose * rodWeightMatrix k L nStar).mulVec y m) ^ 2 := by
  rfl

/-- Finset-sum representation $SS_J = c^{-1} \sum_{m \in J} (\mathbf{X}^\top \mathbf{W}
\mathbf{y})_m^2$. -/
theorem rodBlockSS_eq_sum {k L : ℕ} (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    (J : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) :
    rodBlockSS B nStar J y =
      (rodGramScalar k L nStar)⁻¹ * ∑ m ∈ J, rodWeightedProj B nStar y m ^ 2 := by
  rw [rodBlockSS_def]
  congr 1
  simp only [retainedBlockMatrix_transpose_weight_mulVec_apply]
  exact Finset.sum_coe_sort J (fun m ↦ rodWeightedProj B nStar y m ^ 2)

/-- Equivalent quadratic-form expression $SS_J = c \|\widehat{\boldsymbol{\beta}}_J\|_2^2$. -/
theorem rodBlockSS_eq_gramScalar_mul_norm_sq {k L : ℕ} (B : OrthonormalContrastBasis1D L)
    (nStar : ℝ) (hL : 1 ≤ L) (hn : nStar ≠ 0)
    (J : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) :
    rodBlockSS B nStar J y =
      rodGramScalar k L nStar * ∑ m : J, rodBlockEstimator B nStar J y m ^ 2 := by
  have hc : rodGramScalar k L nStar ≠ 0 := rodGramScalar_ne_zero hL hn
  rw [rodBlockSS_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [rodBlockEstimator_apply, retainedBlockMatrix_transpose_weight_mulVec_apply]
  field_simp [hc]

/-- Equality $SS(A) = SS_A$ for any retained contrast subset $A$. -/
theorem rodModelSS_eq_rodBlockSS {k L : ℕ} (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    (hL : 1 ≤ L) (hn : nStar ≠ 0)
    (A : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) :
    rodModelSS B nStar A y = rodBlockSS B nStar A y := by
  have hc : rodGramScalar k L nStar ≠ 0 := rodGramScalar_ne_zero hL hn
  rw [rodModelSS_def, rodFittedVector_def, Matrix.dotProduct_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
    Matrix.vecMul_vecMul, ← Matrix.mul_assoc, retainedBlockMatrix_transpose_weight_mul_self,
    Matrix.vecMul_smul, Matrix.vecMul_one, dotProduct]
  calc
    ∑ m : A, (rodGramScalar k L nStar • rodBlockEstimator B nStar A y) m *
        rodBlockEstimator B nStar A y m =
      (rodGramScalar k L nStar)⁻¹ * ∑ m : A,
        (((retainedBlockMatrix B A).transpose * rodWeightMatrix k L nStar).mulVec y m) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, rodBlockEstimator_apply,
        retainedBlockMatrix_transpose_weight_mulVec_apply]
      field_simp [hc]
    _ = rodBlockSS B nStar A y := by rfl

/-- Exhaustive additive SS decomposition
$\sum_{b \in \mathcal{B}} SS_{J_b} = SS(\bigsqcup_b J_b)$. -/
theorem sum_rodBlockSS_biUnion {k L : ℕ} {α : Type*}
    (B : OrthonormalContrastBasis1D L) (nStar : ℝ) (hL : 1 ≤ L) (hn : nStar ≠ 0)
    (blocks : Finset α) (J : α → Finset (NonInterceptContrast k L))
    (hdisj : (blocks : Set α).PairwiseDisjoint J) (y : LatticeCell k L → ℝ) :
    ∑ b ∈ blocks, rodBlockSS B nStar (J b) y = rodModelSS B nStar (blocks.biUnion J) y := by
  rw [rodModelSS_eq_rodBlockSS B nStar hL hn (blocks.biUnion J), rodBlockSS_eq_sum]
  simp only [rodBlockSS_eq_sum, ← Finset.mul_sum]
  rw [Finset.sum_biUnion hdisj]

/-- Nonnegativity of `rodBlockSS` for $L \ge 1$ and $n^* > 0$. -/
theorem rodBlockSS_nonneg {k L : ℕ} (B : OrthonormalContrastBasis1D L) {nStar : ℝ}
    (hL : 1 ≤ L) (hn : 0 < nStar) (A : Finset (NonInterceptContrast k L))
    (y : LatticeCell k L → ℝ) : 0 ≤ rodBlockSS B nStar A y := by
  rw [rodBlockSS_def]
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt (rodGramScalar_pos hL hn)))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `rodModelSS` for $L \ge 1$ and $n^* > 0$. -/
theorem rodModelSS_nonneg {k L : ℕ} (B : OrthonormalContrastBasis1D L) {nStar : ℝ}
    (hL : 1 ≤ L) (hn : 0 < nStar) (S : Finset (NonInterceptContrast k L))
    (y : LatticeCell k L → ℝ) : 0 ≤ rodModelSS B nStar S y := by
  rw [rodModelSS_eq_rodBlockSS B nStar hL (ne_of_gt hn)]
  exact rodBlockSS_nonneg B hL hn S y

/-- Bridge connecting Reference-Lattice Orthogonality to `IsAdmissibleOrthogonalLattice`. -/
theorem isAdmissibleOrthogonalLattice_rodContrastMatrix {k L : ℕ}
    (B : OrthonormalContrastBasis1D L) {nStar : ℝ} (hL : 1 ≤ L) (hn : 0 < nStar) :
    IsAdmissibleOrthogonalLattice (rodContrastMatrix B) (rodWeightMatrix k L nStar)
      (rodGramScalar k L nStar) := by
  rw [isAdmissibleOrthogonalLattice_iff]
  exact ⟨rodGramScalar_ne_zero hL (ne_of_gt hn),
    rodContrastMatrix_transpose_weight_mul_self B nStar⟩

/-- Bridge connecting any retained contrast block `retainedBlockMatrix B J` to
`IsAdmissibleOrthogonalLattice`. -/
theorem isAdmissibleOrthogonalLattice_retainedBlockMatrix {k L : ℕ}
    (B : OrthonormalContrastBasis1D L) {nStar : ℝ} (hL : 1 ≤ L) (hn : 0 < nStar)
    (J : Finset (NonInterceptContrast k L)) :
    IsAdmissibleOrthogonalLattice (retainedBlockMatrix B J) (rodWeightMatrix k L nStar)
      (rodGramScalar k L nStar) := by
  rw [isAdmissibleOrthogonalLattice_iff]
  exact ⟨rodGramScalar_ne_zero hL (ne_of_gt hn),
    retainedBlockMatrix_transpose_weight_mul_self B nStar J⟩

/-! #### Joint Weighted Least Squares With Intercept -/

/-- Intercept-augmented ROD design matrix $[\mathbf{1}_{L^k} \mid \mathbf{X}_S]$. -/
noncomputable def augContrastMatrix {k L : ℕ} (B : OrthonormalContrastBasis1D L)
    (S : Finset (NonInterceptContrast k L)) : Matrix (LatticeCell k L) (Unit ⊕ S) ℝ :=
  Matrix.fromCols (ProbabilityTheory.singleCol (fun _ : LatticeCell k L ↦ (1 : ℝ)))
    (retainedBlockMatrix B S)

theorem augContrastMatrix_def {k L : ℕ} (B : OrthonormalContrastBasis1D L)
    (S : Finset (NonInterceptContrast k L)) :
    augContrastMatrix B S =
      Matrix.fromCols (ProbabilityTheory.singleCol (fun _ : LatticeCell k L ↦ (1 : ℝ)))
        (retainedBlockMatrix B S) := by
  rfl

@[simp, grind =]
theorem augContrastMatrix_apply_inl {k L : ℕ} (B : OrthonormalContrastBasis1D L)
    (S : Finset (NonInterceptContrast k L)) (g : LatticeCell k L) (u : Unit) :
    augContrastMatrix B S g (Sum.inl u) = 1 := by
  rfl

theorem augContrastMatrix_apply_inr {k L : ℕ} (B : OrthonormalContrastBasis1D L)
    (S : Finset (NonInterceptContrast k L)) (g : LatticeCell k L) (m : S) :
    augContrastMatrix B S g (Sum.inr m) = retainedBlockMatrix B S g m := by
  rfl

theorem augContrastMatrix_mulVec {k L : ℕ} (B : OrthonormalContrastBasis1D L)
    (S : Finset (NonInterceptContrast k L)) (β₀ : ℝ) (β : S → ℝ) (g : LatticeCell k L) :
    (augContrastMatrix B S *ᵥ Sum.elim (fun _ ↦ β₀) β) g =
      β₀ + (retainedBlockMatrix B S *ᵥ β) g := by
  rw [augContrastMatrix_def, Matrix.fromCols_mulVec_sumElim, Pi.add_apply,
    ProbabilityTheory.singleCol_mulVec, Pi.smul_apply, smul_eq_mul, mul_one]

/-- Block-diagonal Gram matrix identity:
$[\mathbf{1} \mid \mathbf{X}_S]^\top [\mathbf{1} \mid \mathbf{X}_S] =
\mathrm{diag}(L^k, L^{k-1}, \ldots, L^{k-1})$. -/
theorem gramMatrix_augContrastMatrix {k L : ℕ} (B : OrthonormalContrastBasis1D L)
    (S : Finset (NonInterceptContrast k L)) :
    ProbabilityTheory.gramMatrix (augContrastMatrix B S) =
      Matrix.diagonal
        (Sum.elim (fun _ : Unit ↦ (L : ℝ) ^ k) (fun _ : S ↦ (L : ℝ) ^ (k - 1))) := by
  ext (u₁ | m₁) (u₂ | m₂)
  · simp [ProbabilityTheory.gramMatrix_apply]
  · rw [ProbabilityTheory.gramMatrix_apply, Matrix.diagonal_apply_ne _ (by simp)]
    have hsum : (∑ g : LatticeCell k L,
          augContrastMatrix B S g (Sum.inl u₁) * augContrastMatrix B S g (Sum.inr m₂)) =
        interactionScale L (interactionOrder m₂.1.val) *
          ∑ g : LatticeCell k L, unscaledContrast B m₂.1.val g := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [augContrastMatrix_apply_inl, augContrastMatrix_apply_inr, retainedBlockMatrix_apply,
        rodContrastMatrix_apply, one_mul]
    rw [hsum, sum_unscaledContrast_eq_zero B m₂.1, mul_zero]
  · rw [ProbabilityTheory.gramMatrix_apply, Matrix.diagonal_apply_ne _ (by simp)]
    have hsum : (∑ g : LatticeCell k L,
          augContrastMatrix B S g (Sum.inr m₁) * augContrastMatrix B S g (Sum.inl u₂)) =
        interactionScale L (interactionOrder m₁.1.val) *
          ∑ g : LatticeCell k L, unscaledContrast B m₁.1.val g := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [augContrastMatrix_apply_inl, augContrastMatrix_apply_inr, retainedBlockMatrix_apply,
        rodContrastMatrix_apply, mul_one]
    rw [hsum, sum_unscaledContrast_eq_zero B m₁.1, mul_zero]
  · rw [ProbabilityTheory.gramMatrix_apply]
    simp only [augContrastMatrix_apply_inr]
    have h := retainedBlockMatrix_transpose_mul_apply B S S m₁ m₂
    by_cases hm : m₁ = m₂
    · subst hm; simpa [Matrix.diagonal_apply_eq] using h
    · have hne : m₁.val ≠ m₂.val := fun hv ↦ hm (Subtype.ext hv)
      simpa [Matrix.diagonal_apply_ne _ (fun h' ↦ hm (Sum.inr.inj h')), hne] using h

/-- For $L \ge 1$, the Gram matrix of `augContrastMatrix B S` has invertible determinant. -/
theorem isUnit_det_gramMatrix_augContrastMatrix {k L : ℕ} (B : OrthonormalContrastBasis1D L)
    (hL : 1 ≤ L) (S : Finset (NonInterceptContrast k L)) :
    IsUnit (ProbabilityTheory.gramMatrix (augContrastMatrix B S)).det := by
  rw [gramMatrix_augContrastMatrix, Matrix.det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  rintro (u | m) _
  · exact pow_ne_zero k hLpos.ne'
  · exact pow_ne_zero (k - 1) hLpos.ne'

private theorem rodBlockEstimator_eq_inv_pow_mulVec {k L : ℕ}
    (B : OrthonormalContrastBasis1D L) {nStar : ℝ} (hn : nStar ≠ 0)
    (S : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) (m : S) :
    rodBlockEstimator B nStar S y m =
      ((L : ℝ) ^ (k - 1))⁻¹ * ((retainedBlockMatrix B S).transpose *ᵥ y) m := by
  rw [rodBlockEstimator_def, Pi.smul_apply, smul_eq_mul, rodWeightMatrix_eq_smul_one,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    rodGramScalar_def, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hn, one_mul]

private theorem multipleOlsEstimate_augContrastMatrix_eq_sumElim {k L : ℕ}
    (B : OrthonormalContrastBasis1D L) {nStar : ℝ} (hL : 1 ≤ L) (hn : nStar ≠ 0)
    (S : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) :
    ProbabilityTheory.multipleOlsEstimate (augContrastMatrix B S) y =
      Sum.elim (fun _ ↦ Statistics.sampleMean y) (rodBlockEstimator B nStar S y) := by
  have hunit := isUnit_det_gramMatrix_augContrastMatrix B hL S
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hnorm : ProbabilityTheory.gramMatrix (augContrastMatrix B S) *ᵥ
        Sum.elim (fun _ ↦ Statistics.sampleMean y) (rodBlockEstimator B nStar S y) =
      (augContrastMatrix B S).transpose *ᵥ y := by
    rw [gramMatrix_augContrastMatrix]
    ext (u | m)
    · rw [Matrix.mulVec_diagonal]
      simp only [Sum.elim_inl, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        augContrastMatrix_apply_inl, one_mul, Statistics.sampleMean_def, card_latticeCell,
        Nat.cast_pow]
      exact mul_div_cancel₀ _ (pow_ne_zero k hLpos.ne')
    · rw [Matrix.mulVec_diagonal]
      simp only [Sum.elim_inr]
      rw [rodBlockEstimator_eq_inv_pow_mulVec B hn,
        mul_inv_cancel_left₀ (pow_ne_zero (k - 1) hLpos.ne')]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, augContrastMatrix_apply_inr]
  exact ((ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate hunit y _).mp
    ((ProbabilityTheory.isMinOn_olsObjective_iff_normalEq _ y _).mpr hnorm)).symm

/-- Joint OLS estimate of the intercept in $[\mathbf{1} \mid \mathbf{X}_S]$ equals
`Statistics.sampleMean y`. -/
theorem multipleOlsEstimate_augContrastMatrix_inl {k L : ℕ}
    (B : OrthonormalContrastBasis1D L) (hL : 1 ≤ L)
    (S : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) :
    ProbabilityTheory.multipleOlsEstimate (augContrastMatrix B S) y (Sum.inl ()) =
      Statistics.sampleMean y := by
  have heq := multipleOlsEstimate_augContrastMatrix_eq_sumElim B (nStar := 1) hL one_ne_zero S y
  simpa using congrFun heq (Sum.inl ())

/-- Exact intercept recovery in $[\mathbf{1} \mid \mathbf{X}_S]$ when
$\mathbf{y} = \beta_0 \mathbf{1} + \mathbf{X}_S \boldsymbol{\beta}_S$. -/
theorem multipleOlsEstimate_augContrastMatrix_inl_of_eq {k L : ℕ}
    (B : OrthonormalContrastBasis1D L) (hL : 1 ≤ L)
    (S : Finset (NonInterceptContrast k L)) (β₀ : ℝ) (β_S : S → ℝ) :
    ProbabilityTheory.multipleOlsEstimate (augContrastMatrix B S)
        ((fun _ ↦ β₀) + retainedBlockMatrix B S *ᵥ β_S) (Sum.inl ()) = β₀ := by
  have hunit := isUnit_det_gramMatrix_augContrastMatrix B hL S
  have hy : (fun _ : LatticeCell k L ↦ β₀) + retainedBlockMatrix B S *ᵥ β_S =
      augContrastMatrix B S *ᵥ Sum.elim (fun _ ↦ β₀) β_S := by
    ext g; exact (augContrastMatrix_mulVec B S β₀ β_S g).symm
  rw [hy, ProbabilityTheory.multipleOlsEstimate_mulVec hunit]; rfl

/-- Joint OLS estimates of the contrast slopes in $[\mathbf{1} \mid \mathbf{X}_S]$ coincide with
`rodBlockEstimator`. -/
theorem multipleOlsEstimate_augContrastMatrix_inr {k L : ℕ}
    (B : OrthonormalContrastBasis1D L) {nStar : ℝ} (hL : 1 ≤ L) (hn : nStar ≠ 0)
    (S : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) (m : S) :
    ProbabilityTheory.multipleOlsEstimate (augContrastMatrix B S) y (Sum.inr m) =
      rodBlockEstimator B nStar S y m := by
  have heq := multipleOlsEstimate_augContrastMatrix_eq_sumElim B hL hn S y
  simpa using congrFun heq (Sum.inr m)

/-- Variational optimality: $(\bar{y}, \widehat{\boldsymbol{\beta}}_S)$ is the unique global
minimizer of the weighted sum of squared residuals
$\sum_g n^* (y_g - \beta_0 - (\mathbf{X}_S \boldsymbol{\beta})_g)^2$. -/
theorem weightedOlsWithIntercept_isMin_iff {k L : ℕ}
    (B : OrthonormalContrastBasis1D L) {nStar : ℝ} (hL : 1 ≤ L) (hn : 0 < nStar)
    (S : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ)
    (β₀ : ℝ) (β : S → ℝ) :
    IsMinOn (fun p : ℝ × (S → ℝ) ↦
        ∑ g : LatticeCell k L, nStar * (y g - (p.1 + (retainedBlockMatrix B S *ᵥ p.2) g)) ^ 2)
      Set.univ (β₀, β) ↔ β₀ = Statistics.sampleMean y ∧ β = rodBlockEstimator B nStar S y := by
  have hunit := isUnit_det_gramMatrix_augContrastMatrix B hL S
  have heq_obj : ∀ p : ℝ × (S → ℝ),
      (∑ g : LatticeCell k L, nStar * (y g - (p.1 + (retainedBlockMatrix B S *ᵥ p.2) g)) ^ 2) =
        nStar * ProbabilityTheory.olsObjective (augContrastMatrix B S) y
          (Sum.elim (fun _ ↦ p.1) p.2) := fun p ↦ by
    rw [ProbabilityTheory.olsObjective_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_; rw [augContrastMatrix_mulVec]
  have hmin_iff :
      IsMinOn (fun p : ℝ × (S → ℝ) ↦
          ∑ g : LatticeCell k L, nStar * (y g - (p.1 + (retainedBlockMatrix B S *ᵥ p.2) g)) ^ 2)
        Set.univ (β₀, β) ↔
        IsMinOn (ProbabilityTheory.olsObjective (augContrastMatrix B S) y)
          Set.univ (Sum.elim (fun _ ↦ β₀) β) := by
    constructor
    · intro h w _
      let p : ℝ × (S → ℝ) := (w (Sum.inl ()), w ∘ Sum.inr)
      have hw : Sum.elim (fun _ ↦ p.1) p.2 = w := by ext (u | m) <;> rfl
      have hle : (∑ g : LatticeCell k L, nStar * (y g - ((β₀, β).1 +
            (retainedBlockMatrix B S *ᵥ (β₀, β).2) g)) ^ 2) ≤
          ∑ g : LatticeCell k L, nStar * (y g - (p.1 + (retainedBlockMatrix B S *ᵥ p.2) g)) ^ 2 :=
        h (Set.mem_univ p)
      rw [heq_obj (β₀, β), heq_obj p, hw] at hle
      exact le_of_mul_le_mul_left hle hn
    · intro h p _
      change (∑ g : LatticeCell k L,
          nStar * (y g - (β₀ + (retainedBlockMatrix B S *ᵥ β) g)) ^ 2) ≤
        ∑ g : LatticeCell k L, nStar * (y g - (p.1 + (retainedBlockMatrix B S *ᵥ p.2) g)) ^ 2
      rw [heq_obj (β₀, β), heq_obj p]
      exact mul_le_mul_of_nonneg_left (h (Set.mem_univ _)) hn.le
  rw [hmin_iff, ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate hunit y,
    multipleOlsEstimate_augContrastMatrix_eq_sumElim B hL hn.ne' S y]
  constructor
  · intro h
    refine ⟨by simpa using congrFun h (Sum.inl ()), by ext m; simpa using congrFun h (Sum.inr m)⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Weighted OLS residual sum of squares with intercept:
$\mathrm{RSS}_{\mathbf{W}}([\mathbf{1} \mid \mathbf{X}], \mathbf{y}) =
n^* \, \mathrm{RSS}([\mathbf{1} \mid \mathbf{X}], \mathbf{y})$. -/
noncomputable def weightedOlsRSSWithIntercept {G J : Type*} [Fintype G] [Fintype J]
    [DecidableEq J] (X : Matrix G J ℝ) (nStar : ℝ) (y : G → ℝ) : ℝ :=
  nStar * ProbabilityTheory.multipleOlsRSS
    (Matrix.fromCols (ProbabilityTheory.singleCol (fun _ : G ↦ (1 : ℝ))) X) y

theorem weightedOlsRSSWithIntercept_def {G J : Type*} [Fintype G] [Fintype J]
    [DecidableEq J] (X : Matrix G J ℝ) (nStar : ℝ) (y : G → ℝ) :
    weightedOlsRSSWithIntercept X nStar y =
      nStar * ProbabilityTheory.multipleOlsRSS
        (Matrix.fromCols (ProbabilityTheory.singleCol (fun _ : G ↦ (1 : ℝ))) X) y := by
  rfl

/-- Exact weighted OLS RSS decomposition:
$\mathrm{RSS}_{\mathbf{W}}([\mathbf{1} \mid \mathbf{X}_A], \mathbf{y}) =
n^* \, \mathrm{TSS}(\mathbf{y}) - SS(A)$. -/
theorem weightedOlsRSSWithIntercept_eq_tss_sub_rodModelSS {k L : ℕ}
    (B : OrthonormalContrastBasis1D L) {nStar : ℝ} (hL : 1 ≤ L) (hn : nStar ≠ 0)
    (A : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) :
    weightedOlsRSSWithIntercept (retainedBlockMatrix B A) nStar y =
      nStar * Statistics.totalSumSquares y - rodModelSS B nStar A y := by
  rw [weightedOlsRSSWithIntercept_def, ← augContrastMatrix_def]
  have hunit := isUnit_det_gramMatrix_augContrastMatrix B hL A
  set μ := Statistics.sampleMean y
  set f := rodFittedVector B nStar A y
  set r := ProbabilityTheory.multipleOlsResidual (augContrastMatrix B A) y
  have hfit_eq :
      augContrastMatrix B A *ᵥ ProbabilityTheory.multipleOlsEstimate (augContrastMatrix B A) y =
        fun g ↦ μ + f g := by
    rw [multipleOlsEstimate_augContrastMatrix_eq_sumElim B hL hn A y]
    ext g; dsimp only [f]; rw [augContrastMatrix_mulVec, rodFittedVector_def]
  have hr_eq : ∀ g : LatticeCell k L, y g - μ = f g + r g := fun g ↦ by
    have hrg : r g = y g - (μ + f g) := by
      dsimp only [r]; rw [ProbabilityTheory.multipleOlsResidual_apply, hfit_eq]
    linarith
  have horth : f ⬝ᵥ r = 0 := by
    have htr := ProbabilityTheory.transpose_mulVec_multipleOlsResidual hunit y
    have htr_inr : (retainedBlockMatrix B A).transpose *ᵥ r = 0 := by
      ext m; have hm := congrFun htr (Sum.inr m)
      simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        augContrastMatrix_apply_inr, Pi.zero_apply] using hm
    dsimp only [f]
    rw [rodFittedVector_def, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, htr_inr,
      dotProduct_zero]
  have htss : Statistics.totalSumSquares y = (∑ g : LatticeCell k L, f g ^ 2) +
      ProbabilityTheory.multipleOlsRSS (augContrastMatrix B A) y := by
    rw [Statistics.totalSumSquares_def, ProbabilityTheory.multipleOlsRSS_def]
    have hsq : ∀ g : LatticeCell k L, (y g - μ) ^ 2 = f g ^ 2 + r g ^ 2 + 2 * (f g * r g) :=
      fun g ↦ by rw [hr_eq g]; ring
    change ∑ g : LatticeCell k L, (y g - μ) ^ 2 = _
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
    have horth' : ∑ g : LatticeCell k L, f g * r g = 0 := horth
    rw [horth', mul_zero, add_zero]
  have hmodel : rodModelSS B nStar A y = nStar * ∑ g : LatticeCell k L, f g ^ 2 := by
    rw [rodModelSS_def, rodWeightMatrix_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, dotProduct]
    congr 1; exact Finset.sum_congr rfl fun g _ ↦ (sq (f g)).symm
  rw [htss, hmodel]; ring

/-! #### Type I, Type II, and Type III Weighted OLS RSS Reductions and Corollary 1 -/

/-- Type I (sequential) sum of squares of block $t$ as the weighted OLS RSS reduction upon adding
`blocks t` after $\bigcup_{s < t} \text{blocks}(s)$. -/
noncomputable def rodTypeISS {k L m : ℕ} (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    (blocks : Fin m → Finset (NonInterceptContrast k L)) (t : Fin m)
    (y : LatticeCell k L → ℝ) : ℝ :=
  weightedOlsRSSWithIntercept
      (retainedBlockMatrix B ((Finset.univ.filter (· < t)).biUnion blocks)) nStar y -
    weightedOlsRSSWithIntercept
      (retainedBlockMatrix B (((Finset.univ.filter (· < t)).biUnion blocks) ∪ blocks t))
      nStar y

theorem rodTypeISS_def {k L m : ℕ} (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    (blocks : Fin m → Finset (NonInterceptContrast k L)) (t : Fin m)
    (y : LatticeCell k L → ℝ) :
    rodTypeISS B nStar blocks t y =
      weightedOlsRSSWithIntercept
          (retainedBlockMatrix B ((Finset.univ.filter (· < t)).biUnion blocks)) nStar y -
        weightedOlsRSSWithIntercept
          (retainedBlockMatrix B (((Finset.univ.filter (· < t)).biUnion blocks) ∪ blocks t))
          nStar y := by
  rfl

/-- Factor-effect block $J_T \subseteq S$ consisting of contrasts with `activeFactors m.1 = T`. -/
def factorEffectBlock {k L : ℕ} (S : Finset (NonInterceptContrast k L)) (T : Finset (Fin k)) :
    Finset (NonInterceptContrast k L) :=
  S.filter (fun m ↦ activeFactors m.1 = T)

theorem factorEffectBlock_def {k L : ℕ} (S : Finset (NonInterceptContrast k L))
    (T : Finset (Fin k)) :
    factorEffectBlock S T = S.filter (fun m ↦ activeFactors m.1 = T) := by
  rfl

@[simp, grind =]
theorem mem_factorEffectBlock {k L : ℕ} (S : Finset (NonInterceptContrast k L))
    (T : Finset (Fin k)) (m : NonInterceptContrast k L) :
    m ∈ factorEffectBlock S T ↔ m ∈ S ∧ activeFactors m.1 = T := by
  simp [factorEffectBlock_def]

/-- Marginal background $A_{\mathrm{hier}}(S, T)$ for Type II SS: contrasts in $S$ whose active
factor set does not contain $T$. -/
def marginalBackground {k L : ℕ} (S : Finset (NonInterceptContrast k L)) (T : Finset (Fin k)) :
    Finset (NonInterceptContrast k L) :=
  S.filter (fun m ↦ ¬ T ⊆ activeFactors m.1)

theorem marginalBackground_def {k L : ℕ} (S : Finset (NonInterceptContrast k L))
    (T : Finset (Fin k)) :
    marginalBackground S T = S.filter (fun m ↦ ¬ T ⊆ activeFactors m.1) := by
  rfl

@[simp, grind =]
theorem mem_marginalBackground {k L : ℕ} (S : Finset (NonInterceptContrast k L))
    (T : Finset (Fin k)) (m : NonInterceptContrast k L) :
    m ∈ marginalBackground S T ↔ m ∈ S ∧ ¬ T ⊆ activeFactors m.1 := by
  simp [marginalBackground_def]

theorem disjoint_factorEffectBlock_marginalBackground {k L : ℕ}
    (S : Finset (NonInterceptContrast k L)) (T : Finset (Fin k)) :
    Disjoint (factorEffectBlock S T) (marginalBackground S T) := by
  rw [Finset.disjoint_left]
  intro m hm₁ hm₂
  rw [mem_factorEffectBlock] at hm₁; rw [mem_marginalBackground] at hm₂
  exact hm₂.2 (hm₁.2 ▸ Finset.Subset.refl T)

/-- Type II (hierarchical / marginality-respecting) sum of squares of effect $T$ in $S$. -/
noncomputable def rodTypeIISS {k L : ℕ} (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    (S : Finset (NonInterceptContrast k L)) (T : Finset (Fin k))
    (y : LatticeCell k L → ℝ) : ℝ :=
  weightedOlsRSSWithIntercept (retainedBlockMatrix B (marginalBackground S T)) nStar y -
    weightedOlsRSSWithIntercept
      (retainedBlockMatrix B (marginalBackground S T ∪ factorEffectBlock S T)) nStar y

theorem rodTypeIISS_def {k L : ℕ} (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    (S : Finset (NonInterceptContrast k L)) (T : Finset (Fin k))
    (y : LatticeCell k L → ℝ) :
    rodTypeIISS B nStar S T y =
      weightedOlsRSSWithIntercept (retainedBlockMatrix B (marginalBackground S T)) nStar y -
        weightedOlsRSSWithIntercept
          (retainedBlockMatrix B (marginalBackground S T ∪ factorEffectBlock S T)) nStar y := by
  rfl

/-- Type III (marginal / full-model) sum of squares of block $J$ in ambient specification $S$. -/
noncomputable def rodTypeIIISS {k L : ℕ} (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    (J S : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) : ℝ :=
  weightedOlsRSSWithIntercept (retainedBlockMatrix B (S \ J)) nStar y -
    weightedOlsRSSWithIntercept (retainedBlockMatrix B ((S \ J) ∪ J)) nStar y

theorem rodTypeIIISS_def {k L : ℕ} (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    (J S : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) :
    rodTypeIIISS B nStar J S y =
      weightedOlsRSSWithIntercept (retainedBlockMatrix B (S \ J)) nStar y -
        weightedOlsRSSWithIntercept (retainedBlockMatrix B ((S \ J) ∪ J)) nStar y := by
  rfl

/-- Incremental (extra) sum of squares $SS(J \mid A) = SS(A \cup J) - SS(A)$. -/
noncomputable def rodIncrementalSS {k L : ℕ} (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    (J A : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) : ℝ :=
  rodModelSS B nStar (A ∪ J) y - rodModelSS B nStar A y

theorem rodIncrementalSS_def {k L : ℕ} (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    (J A : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) :
    rodIncrementalSS B nStar J A y = rodModelSS B nStar (A ∪ J) y - rodModelSS B nStar A y := by
  rfl

/-- Bridge expressing `rodIncrementalSS` as a difference of intercept-augmented weighted OLS
RSS. -/
theorem rodIncrementalSS_eq_weightedOlsRSSWithIntercept_sub {k L : ℕ}
    (B : OrthonormalContrastBasis1D L) {nStar : ℝ} (hL : 1 ≤ L) (hn : nStar ≠ 0)
    (J A : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) :
    rodIncrementalSS B nStar J A y =
      weightedOlsRSSWithIntercept (retainedBlockMatrix B A) nStar y -
        weightedOlsRSSWithIntercept (retainedBlockMatrix B (A ∪ J)) nStar y := by
  rw [rodIncrementalSS_def,
    weightedOlsRSSWithIntercept_eq_tss_sub_rodModelSS B hL hn A y,
    weightedOlsRSSWithIntercept_eq_tss_sub_rodModelSS B hL hn (A ∪ J) y]
  ring

/-- Order and adjustment invariance of incremental SS: $SS(J \mid A) = SS_J$ for disjoint
$J, A$. -/
theorem rodIncrementalSS_eq_rodBlockSS {k L : ℕ} (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    (hL : 1 ≤ L) (hn : nStar ≠ 0)
    {J A : Finset (NonInterceptContrast k L)} (hdisj : Disjoint J A)
    (y : LatticeCell k L → ℝ) :
    rodIncrementalSS B nStar J A y = rodBlockSS B nStar J y := by
  rw [rodIncrementalSS_def, rodModelSS_eq_rodBlockSS B nStar hL hn (A ∪ J),
    rodModelSS_eq_rodBlockSS B nStar hL hn A, rodBlockSS_eq_sum, rodBlockSS_eq_sum,
    rodBlockSS_eq_sum, Finset.sum_union hdisj.symm]
  ring

/-- Type I sum of squares equals `rodBlockSS` whenever `blocks t` is disjoint from preceding
blocks $\bigcup_{s < t} \text{blocks}(s)$. -/
theorem rodTypeISS_eq_rodBlockSS {k L m : ℕ} (B : OrthonormalContrastBasis1D L) {nStar : ℝ}
    (hL : 1 ≤ L) (hn : nStar ≠ 0)
    (blocks : Fin m → Finset (NonInterceptContrast k L)) (t : Fin m)
    (hdisj : Disjoint (blocks t) ((Finset.univ.filter (· < t)).biUnion blocks))
    (y : LatticeCell k L → ℝ) :
    rodTypeISS B nStar blocks t y = rodBlockSS B nStar (blocks t) y := by
  rw [rodTypeISS_def, ← rodIncrementalSS_eq_weightedOlsRSSWithIntercept_sub B hL hn,
    rodIncrementalSS_eq_rodBlockSS B nStar hL hn hdisj]

/-- Entry-order permutation invariance of Type I SS for pairwise-disjoint contrast blocks. -/
theorem rodTypeISS_perm {k L m : ℕ} (B : OrthonormalContrastBasis1D L) {nStar : ℝ}
    (hL : 1 ≤ L) (hn : nStar ≠ 0)
    (blocks : Fin m → Finset (NonInterceptContrast k L))
    (hdisj : (Set.univ : Set (Fin m)).PairwiseDisjoint blocks)
    (σ : Equiv.Perm (Fin m)) (t : Fin m) (y : LatticeCell k L → ℝ) :
    rodTypeISS B nStar (blocks ∘ σ) (σ.symm t) y = rodTypeISS B nStar blocks t y := by
  have hdisj_t : Disjoint (blocks t) ((Finset.univ.filter (· < t)).biUnion blocks) := by
    rw [Finset.disjoint_biUnion_right]
    intro s hs
    exact hdisj (Set.mem_univ t) (Set.mem_univ s) (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs; exact hs.ne')
  have hdisj_perm : Disjoint ((blocks ∘ σ) (σ.symm t))
      ((Finset.univ.filter (· < σ.symm t)).biUnion (blocks ∘ σ)) := by
    rw [Finset.disjoint_biUnion_right]
    intro s hs
    have hne_s : σ.symm t ≠ s := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs; exact hs.ne'
    exact hdisj (Set.mem_univ _) (Set.mem_univ _) (fun h ↦ hne_s (σ.injective h))
  rw [rodTypeISS_eq_rodBlockSS B hL hn (blocks ∘ σ) (σ.symm t) hdisj_perm y,
    rodTypeISS_eq_rodBlockSS B hL hn blocks t hdisj_t y, Function.comp_apply,
    Equiv.apply_symm_apply]

/-- Type II sum of squares equals `rodBlockSS B nStar (factorEffectBlock S T) y`. -/
theorem rodTypeIISS_eq_rodBlockSS {k L : ℕ} (B : OrthonormalContrastBasis1D L) {nStar : ℝ}
    (hL : 1 ≤ L) (hn : nStar ≠ 0)
    (S : Finset (NonInterceptContrast k L)) (T : Finset (Fin k))
    (y : LatticeCell k L → ℝ) :
    rodTypeIISS B nStar S T y = rodBlockSS B nStar (factorEffectBlock S T) y := by
  rw [rodTypeIISS_def, ← rodIncrementalSS_eq_weightedOlsRSSWithIntercept_sub B hL hn,
    rodIncrementalSS_eq_rodBlockSS B nStar hL hn
      (disjoint_factorEffectBlock_marginalBackground S T)]

/-- Type III sum of squares equals `rodBlockSS B nStar J y`. -/
theorem rodTypeIIISS_eq_rodBlockSS {k L : ℕ} (B : OrthonormalContrastBasis1D L) {nStar : ℝ}
    (hL : 1 ≤ L) (hn : nStar ≠ 0)
    (J S : Finset (NonInterceptContrast k L)) (y : LatticeCell k L → ℝ) :
    rodTypeIIISS B nStar J S y = rodBlockSS B nStar J y := by
  rw [rodTypeIIISS_def, ← rodIncrementalSS_eq_weightedOlsRSSWithIntercept_sub B hL hn,
    rodIncrementalSS_eq_rodBlockSS B nStar hL hn disjoint_sdiff_self_right]

/-- Specification and SS Invariance (Corollary 1): under Reference-Lattice Orthogonality, in the
joint intercept-augmented WLS regression on $[\mathbf{1} \mid \mathbf{X}_S]$, the fitted intercept
is the lattice sample mean and the fitted contrast slopes equal
$\widehat{\boldsymbol{\beta}}_S = c^{-1} \mathbf{X}_S^\top \mathbf{W} \mathbf{y}$. For any
retained block $J \subseteq S$, $\widehat{\boldsymbol{\beta}}_J$ is invariant to the remaining
retained contrasts in $S$ and to subtracting any constant $\beta_0 \mathbf{1}$, and its Type I,
Type II, and Type III weighted OLS RSS reductions all coincide with
$SS_J = c^{-1} \|\mathbf{X}_J^\top \mathbf{W} \mathbf{y}\|_2^2$. -/
theorem rod_specification_and_ss_invariance {k L : ℕ} (B : OrthonormalContrastBasis1D L)
    (nStar β₀ : ℝ) (hL : 1 ≤ L) (hn : 0 < nStar)
    {J S : Finset (NonInterceptContrast k L)} (hJS : J ⊆ S) (y : LatticeCell k L → ℝ) :
    ProbabilityTheory.multipleOlsEstimate (augContrastMatrix B S) y (Sum.inl ()) =
        Statistics.sampleMean y ∧
      (∀ m : S,
        ProbabilityTheory.multipleOlsEstimate (augContrastMatrix B S) y (Sum.inr m) =
          rodBlockEstimator B nStar S y m) ∧
      (∀ m : J,
        rodBlockEstimator B nStar S y ⟨m.val, hJS m.prop⟩ = rodBlockEstimator B nStar J y m) ∧
      rodBlockEstimator B nStar J (fun g ↦ y g - β₀) = rodBlockEstimator B nStar J y ∧
      (∀ {m : ℕ} (blocks : Fin m → Finset (NonInterceptContrast k L)) (t : Fin m),
        Disjoint (blocks t) ((Finset.univ.filter (· < t)).biUnion blocks) →
          blocks t = J → rodTypeISS B nStar blocks t y = rodBlockSS B nStar J y) ∧
      (∀ T : Finset (Fin k),
        J = factorEffectBlock S T → rodTypeIISS B nStar S T y = rodBlockSS B nStar J y) ∧
      rodTypeIIISS B nStar J S y = rodBlockSS B nStar J y := by
  have hne : nStar ≠ 0 := ne_of_gt hn
  refine ⟨multipleOlsEstimate_augContrastMatrix_inl B hL S y,
    multipleOlsEstimate_augContrastMatrix_inr B hL hne S y,
    rodBlockEstimator_restrict B nStar hJS y,
    rodBlockEstimator_sub_const B nStar β₀ J y,
    fun blocks t hdisj ht ↦ ?_,
    fun T hT ↦ ?_,
    rodTypeIIISS_eq_rodBlockSS B hL hne J S y⟩
  · rw [rodTypeISS_eq_rodBlockSS B hL hne blocks t hdisj y, ht]
  · rw [rodTypeIISS_eq_rodBlockSS B hL hne S T y, ← hT]

end Papers.arxiv_2607_26219
