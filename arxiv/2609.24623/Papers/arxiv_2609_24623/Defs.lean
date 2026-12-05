module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Jurga, Dmytro Karvatskyi, "From
   Dimension Drop to Aperiodic Order", arXiv:2609.24623 (v1), https://arxiv.org/abs/2609.24623v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.AchievementSet.Basic
public import PaperLib.Dynamics.IteratedFunctionSystem.ExponentialSeparation

/-!
# Core Bi-Geometric Family `E(x, y)`, Self-Similar and Subsum Representations, and Multigeometric
Lemmas

This module establishes the core real-analytic definitions and representations for the parametrised
family $E(x, y)$ from Natalia Jurga and Dmytro Karvatskyi, *"From Dimension Drop to Aperiodic
Order"* (`arXiv:2609.24623v1`), inside `namespace Papers.arxiv_2609_24623`:

1. **Bi-geometric digits, IFS, and evaluation (`biGeomDigits`, `biGeomIFS`, `biGeomEval`,
   `biGeomSet`, `biGeomTerms`, `shiftedBiGeomSet`, `varRatioBiGeomSet`)**:
   the four quaternary translation digits $(0, x, y, x + y)$, the homogeneous iterated function
   system $\mathcal{F}_{x,y} = (f_0, f_x, f_y, f_{x+y})$ with $f_d(z) = (z + d)/4$ and similarity
   dimension $1$, the series evaluation map, the alternating bi-geometric sequence
   $y/4, x/4, y/4^2, x/4^2, \dots$, the digit-shifted family $E_\nu(x, y)$, and the variable-ratio
   family $E_q(x, y)$.
2. **Self-similar and achievement-set representations**:
   identification of `biGeomSet x y` as the unique compact attractor of `biGeomIFS x y`
   (`biGeomSet_eq_attractor`, `biGeomSet_eq_iUnion_biGeomIFS`) and as the achievement set of
   `biGeomTerms x y` (`biGeomSet_eq_achievementSet`), together with compactness, interval bounds,
   parameter symmetry, and scaling equivariance.
3. **Multigeometric series propagation lemmas (`multigeomTerm`, `multigeom_mono_step`,
   `multigeom_strict_mono_step`, `multigeom_tail_step`, `multigeom_strict_tail_step`)**:
   Lemmas 2.1 and 2.2 propagating adjacent-term and term-vs-tail
   inequalities across periodic blocks of multigeometric series.

## Main declarations

- `Papers.arxiv_2609_24623.biGeomDigits`, `Papers.arxiv_2609_24623.biGeomIFS`,
  `Papers.arxiv_2609_24623.isContractingSimilarity_biGeomIFS`,
  `Papers.arxiv_2609_24623.isHyperbolicIFSWith_biGeomIFS`,
  `Papers.arxiv_2609_24623.similarityDim_biGeomIFS`
- `Papers.arxiv_2609_24623.biGeomEval`, `Papers.arxiv_2609_24623.biGeomSet`,
  `Papers.arxiv_2609_24623.biGeomTerms`, `Papers.arxiv_2609_24623.tsum_biGeomTerms`,
  `Papers.arxiv_2609_24623.shiftedBiGeomSet`,
  `Papers.arxiv_2609_24623.shiftedBiGeomSet_eq_vadd`,
  `Papers.arxiv_2609_24623.varRatioBiGeomSet`
- `Papers.arxiv_2609_24623.biGeomSet_eq_attractor`,
  `Papers.arxiv_2609_24623.biGeomSet_eq_iUnion_biGeomIFS`,
  `Papers.arxiv_2609_24623.biGeomSet_eq_achievementSet`,
  `Papers.arxiv_2609_24623.biGeomSet_eq_varRatioBiGeomSet`,
  `Papers.arxiv_2609_24623.isCompact_biGeomSet`, `Papers.arxiv_2609_24623.biGeomSet_comm`,
  `Papers.arxiv_2609_24623.biGeomSet_smul`
- `Papers.arxiv_2609_24623.multigeomTerm`, `Papers.arxiv_2609_24623.multigeom_mono_step`,
  `Papers.arxiv_2609_24623.multigeom_strict_mono_step`,
  `Papers.arxiv_2609_24623.multigeom_tail_step`,
  `Papers.arxiv_2609_24623.multigeom_strict_tail_step`

## Source correspondence

- `aperiodic3.tex` (`arXiv:2609.24623v1`):
  - Section 2.1–2.2: `biGeomDigits`, `biGeomIFS`, `similarityDim_biGeomIFS`,
    `biGeomEval`, `biGeomSet`, `biGeomTerms`, `biGeomSet_eq_attractor`,
    `biGeomSet_eq_iUnion_biGeomIFS`, `biGeomSet_eq_achievementSet`.
  - Lemma 2.1: `multigeom_mono_step`, `multigeom_strict_mono_step`.
  - Lemma 2.2: `multigeom_tail_step`, `multigeom_strict_tail_step`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_24623

open Real PaperLib.Real
open scoped NNReal Pointwise

/-! ### Bi-geometric family `E(x, y)` and IFS / achievement-set representations -/

section BiGeometricFamily

/-- The four quaternary translation digits `(0, x, y, x + y)` associated with parameters `(x, y)`.
-/
def biGeomDigits (x y : ℝ) : Fin 4 → ℝ
  | 0 => 0
  | 1 => x
  | 2 => y
  | 3 => x + y

/-- Definitional unfolding of `biGeomDigits`. -/
lemma biGeomDigits_def (x y : ℝ) :
    biGeomDigits x y = ![0, x, y, x + y] := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] lemma biGeomDigits_zero (x y : ℝ) : biGeomDigits x y 0 = 0 := by rfl
@[simp, grind =] lemma biGeomDigits_one (x y : ℝ) : biGeomDigits x y 1 = x := by rfl
@[simp, grind =] lemma biGeomDigits_two (x y : ℝ) : biGeomDigits x y 2 = y := by rfl
@[simp, grind =] lemma biGeomDigits_three (x y : ℝ) : biGeomDigits x y 3 = x + y := by rfl

/-- Nonnegativity of `biGeomDigits x y i` for `0 ≤ x` and `0 ≤ y`. -/
lemma biGeomDigits_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (i : Fin 4) :
    0 ≤ biGeomDigits x y i := by
  fin_cases i <;> simp [hx, hy, add_nonneg hx hy]

/-- Upper bound `biGeomDigits x y i ≤ x + y` for `0 ≤ x` and `0 ≤ y`. -/
lemma biGeomDigits_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (i : Fin 4) :
    biGeomDigits x y i ≤ x + y := by
  fin_cases i <;> simp <;> linarith

/-- The four-branch affine iterated function system `f_d(z) = (z + d) / 4` for
`d ∈ {0, x, y, x + y}`. -/
noncomputable def biGeomIFS (x y : ℝ) : Fin 4 → ℝ → ℝ :=
  Dynamics.affineSimIFS (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) (fun i ↦ biGeomDigits x y i / 4)

/-- Definitional unfolding of `biGeomIFS`. -/
lemma biGeomIFS_def (x y : ℝ) :
    biGeomIFS x y =
      Dynamics.affineSimIFS (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) (fun i ↦ biGeomDigits x y i / 4) := by
  rfl

@[simp, grind =] lemma biGeomIFS_apply (x y : ℝ) (i : Fin 4) (z : ℝ) :
    biGeomIFS x y i z = (1 / 4 : ℝ) * z + biGeomDigits x y i / 4 := by
  simp [biGeomIFS_def, Dynamics.affineSimIFS_apply]

/-- Alternate formula `(z + d_i) / 4` matching display `(z + d) / 4` in Section 2.1. -/
lemma biGeomIFS_eq_add_div (x y : ℝ) (i : Fin 4) (z : ℝ) :
    biGeomIFS x y i z = (z + biGeomDigits x y i) / 4 := by
  rw [biGeomIFS_apply]; ring

/-- Each branch of `biGeomIFS x y` is a contracting similarity of contraction ratio `1 / 4`. -/
theorem isContractingSimilarity_biGeomIFS (x y : ℝ) (i : Fin 4) :
    Dynamics.IsContractingSimilarity (1 / 4) (biGeomIFS x y i) :=
  Dynamics.isContractingSimilarity_affineSimIFS
    (r := fun _ : Fin 4 ↦ (1 / 4 : ℝ)) (t := fun i ↦ biGeomDigits x y i / 4)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) i

/-- `biGeomIFS x y` is a hyperbolic IFS with contraction factor `1 / 4 : ℝ≥0`. -/
theorem isHyperbolicIFSWith_biGeomIFS (x y : ℝ) :
    Dynamics.IsHyperbolicIFSWith (1 / 4 : ℝ≥0) (biGeomIFS x y) := by
  refine ⟨by norm_num, fun i ↦ LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
  rw [(isContractingSimilarity_biGeomIFS x y i).dist_eq a b]
  norm_cast

/-- The similarity dimension of the four-map homogeneous contraction system of ratio `1 / 4` is `1`.
-/
theorem similarityDim_biGeomIFS :
    Dynamics.similarityDim (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) = 1 := by
  rw [Dynamics.similarityDim_const (by norm_num) (by norm_num)]
  have hlog : -Real.log (1 / 4 : ℝ) = Real.log 4 := by
    rw [one_div, Real.log_inv, neg_neg]
  have hne : Real.log (4 : ℝ) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  rw [Fintype.card_fin, Nat.cast_ofNat, hlog, div_self hne]

/-- Series evaluation map $\sum_{n=0}^{\infty} d_n / 4^{n+1}$ for digits
$d_n \in \{0, x, y, x + y\}$. -/
noncomputable def biGeomEval (x y : ℝ) (d : ℕ → Fin 4) : ℝ :=
  ∑' n : ℕ, biGeomDigits x y (d n) / 4 ^ (n + 1)

/-- Definitional unfolding of `biGeomEval`. -/
lemma biGeomEval_def (x y : ℝ) (d : ℕ → Fin 4) :
    biGeomEval x y d = ∑' n : ℕ, biGeomDigits x y (d n) / 4 ^ (n + 1) := by rfl

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

/-- Summability of the quaternary digit series defining `biGeomEval x y d`. -/
lemma summable_biGeomEval (x y : ℝ) (d : ℕ → Fin 4) :
    Summable (fun n : ℕ ↦ biGeomDigits x y (d n) / 4 ^ (n + 1)) := by
  let M : ℝ := max (|x|) (|y|) + (|x| + |y|)
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left M)
    fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (n + 1)),
      div_eq_mul_inv, ← inv_pow, ← one_div, pow_succ', mul_left_comm]
  have hbound : |biGeomDigits x y (d n)| ≤ M := by
    have h1 : |biGeomDigits x y (d n)| ≤ |x| + |y| := by
      rcases fin4_cases (d n) with h | h | h | h <;> rw [h]
      · simp only [Fin.isValue, biGeomDigits_zero, abs_zero]; positivity
      · simp
      · simp
      · simpa using abs_add_le x y
    linarith [le_max_left (|x|) (|y|), abs_nonneg x, abs_nonneg y]
  have hpow : 0 ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := by positivity
  calc (1 / 4 : ℝ) * (|biGeomDigits x y (d n)| * (1 / 4 : ℝ) ^ n)
      = |biGeomDigits x y (d n)| * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n) := by ring
    _ ≤ M * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n) := mul_le_mul_of_nonneg_right hbound hpow
    _ ≤ M * (1 / 4 : ℝ) ^ n := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_of_le_one_left (pow_nonneg (by norm_num) n) (by norm_num)

/-- The parameter self-similar set `E(x, y) ⊆ ℝ`. -/
noncomputable def biGeomSet (x y : ℝ) : Set ℝ :=
  Set.range (biGeomEval x y)

/-- Definitional unfolding of `biGeomSet`. -/
lemma biGeomSet_def (x y : ℝ) : biGeomSet x y = Set.range (biGeomEval x y) := by rfl

/-- Membership characterization of `biGeomSet`. -/
@[simp, grind =] lemma mem_biGeomSet_iff {x y z : ℝ} :
    z ∈ biGeomSet x y ↔ ∃ d : ℕ → Fin 4, biGeomEval x y d = z := Iff.rfl

/-- The alternating bi-geometric sequence $y/4, x/4, y/4^2, x/4^2, \dots$. -/
noncomputable def biGeomTerms (x y : ℝ) (n : ℕ) : ℝ :=
  if Even n then y / 4 ^ (n / 2 + 1) else x / 4 ^ (n / 2 + 1)

/-- Definitional unfolding of `biGeomTerms`. -/
lemma biGeomTerms_def (x y : ℝ) (n : ℕ) :
    biGeomTerms x y n = if Even n then y / 4 ^ (n / 2 + 1) else x / 4 ^ (n / 2 + 1) := by rfl

@[simp, grind =] lemma biGeomTerms_two_mul (x y : ℝ) (k : ℕ) :
    biGeomTerms x y (2 * k) = y / 4 ^ (k + 1) := by
  simp [biGeomTerms_def]

@[simp, grind =] lemma biGeomTerms_two_mul_add_one (x y : ℝ) (k : ℕ) :
    biGeomTerms x y (2 * k + 1) = x / 4 ^ (k + 1) := by
  have hodd : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [biGeomTerms_def, hodd, hdiv]

/-- Nonnegativity of `biGeomTerms x y n` for `0 ≤ x` and `0 ≤ y`. -/
lemma biGeomTerms_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    0 ≤ biGeomTerms x y n := by
  rw [biGeomTerms_def]; split_ifs <;> positivity

/-- Strict positivity of `biGeomTerms x y n` for `0 < x` and `0 < y`. -/
lemma biGeomTerms_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (n : ℕ) :
    0 < biGeomTerms x y n := by
  rw [biGeomTerms_def]; split_ifs <;> positivity

private lemma summable_const_div_four_pow (c : ℝ) :
    Summable (fun k : ℕ ↦ c / 4 ^ (k + 1)) := by
  have h : (fun k : ℕ ↦ c / 4 ^ (k + 1)) = fun k ↦ (c / 4) * (1 / 4 : ℝ) ^ k := by
    ext k; rw [pow_succ']; simp only [one_div, inv_pow]; ring
  rw [h]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (c / 4)

private lemma tsum_const_div_four_pow (c : ℝ) :
    (∑' k : ℕ, c / 4 ^ (k + 1)) = c / 3 := by
  have h : (fun k : ℕ ↦ c / 4 ^ (k + 1)) = fun k ↦ (c / 4) * (1 / 4 : ℝ) ^ k := by
    ext k; rw [pow_succ']; simp only [one_div, inv_pow]; ring
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num; ring

/-- Summability of the alternating bi-geometric sequence `biGeomTerms x y`. -/
lemma summable_biGeomTerms (x y : ℝ) : Summable (biGeomTerms x y) := by
  refine Summable.even_add_odd ?_ ?_
  · simpa [biGeomTerms_two_mul] using summable_const_div_four_pow y
  · simpa [biGeomTerms_two_mul_add_one] using summable_const_div_four_pow x

/-- Total sum of the alternating bi-geometric series: `(∑' n, biGeomTerms x y n) = (x + y) / 3`. -/
theorem tsum_biGeomTerms (x y : ℝ) : (∑' n : ℕ, biGeomTerms x y n) = (x + y) / 3 := by
  rw [← tsum_even_add_odd
    (by simpa [biGeomTerms_two_mul] using summable_const_div_four_pow y)
    (by simpa [biGeomTerms_two_mul_add_one] using summable_const_div_four_pow x)]
  simp only [biGeomTerms_two_mul, biGeomTerms_two_mul_add_one, tsum_const_div_four_pow]
  ring

/-- Shifted bi-geometric set $E_\nu(x, y)$ using digits $\{\nu, x + \nu, y + \nu, x + y + \nu\}$
over $4^{n+1}$. -/
noncomputable def shiftedBiGeomSet (ν x y : ℝ) : Set ℝ :=
  Set.range fun d : ℕ → Fin 4 ↦ ∑' n : ℕ, (biGeomDigits x y (d n) + ν) / 4 ^ (n + 1)

/-- Definitional unfolding of `shiftedBiGeomSet`. -/
lemma shiftedBiGeomSet_def (ν x y : ℝ) :
    shiftedBiGeomSet ν x y =
      Set.range fun d : ℕ → Fin 4 ↦ ∑' n : ℕ, (biGeomDigits x y (d n) + ν) / 4 ^ (n + 1) := by rfl

@[simp, grind =] lemma mem_shiftedBiGeomSet_iff {ν x y z : ℝ} :
    z ∈ shiftedBiGeomSet ν x y ↔
      ∃ d : ℕ → Fin 4, (∑' n : ℕ, (biGeomDigits x y (d n) + ν) / 4 ^ (n + 1)) = z := Iff.rfl

/-- `shiftedBiGeomSet ν x y` equals the translate `(ν / 3) +ᵥ biGeomSet x y`. -/
theorem shiftedBiGeomSet_eq_vadd (ν x y : ℝ) :
    shiftedBiGeomSet ν x y = (ν / 3) +ᵥ biGeomSet x y := by
  ext z
  simp only [mem_shiftedBiGeomSet_iff, Set.mem_vadd_set, vadd_eq_add, mem_biGeomSet_iff]
  have hsplit : ∀ d : ℕ → Fin 4,
      (∑' n : ℕ, (biGeomDigits x y (d n) + ν) / 4 ^ (n + 1)) =
        ν / 3 + biGeomEval x y d := fun d ↦ by
    have hfun : (fun n : ℕ ↦ (biGeomDigits x y (d n) + ν) / 4 ^ (n + 1)) =
        fun n ↦ biGeomDigits x y (d n) / 4 ^ (n + 1) + ν / 4 ^ (n + 1) := by
      ext n; ring
    rw [hfun, (summable_biGeomEval x y d).tsum_add (summable_const_div_four_pow ν),
      tsum_const_div_four_pow ν, add_comm, biGeomEval_def]
  constructor
  · rintro ⟨d, rfl⟩; exact ⟨biGeomEval x y d, ⟨d, rfl⟩, (hsplit d).symm⟩
  · rintro ⟨_, ⟨d, rfl⟩, rfl⟩; exact ⟨d, hsplit d⟩

/-- Variable-ratio bi-geometric set $E_q(x, y)$ with contraction ratio `q`: range of
`∑' n, biGeomDigits x y (d n) * q ^ (n + 1)` over `d : ℕ → Fin 4`. -/
noncomputable def varRatioBiGeomSet (q x y : ℝ) : Set ℝ :=
  Set.range fun d : ℕ → Fin 4 ↦ ∑' n : ℕ, biGeomDigits x y (d n) * q ^ (n + 1)

/-- Definitional unfolding of `varRatioBiGeomSet`. -/
lemma varRatioBiGeomSet_def (q x y : ℝ) :
    varRatioBiGeomSet q x y =
      Set.range fun d : ℕ → Fin 4 ↦ ∑' n : ℕ, biGeomDigits x y (d n) * q ^ (n + 1) := by rfl

@[simp, grind =] lemma mem_varRatioBiGeomSet_iff {q x y z : ℝ} :
    z ∈ varRatioBiGeomSet q x y ↔
      ∃ d : ℕ → Fin 4, (∑' n : ℕ, biGeomDigits x y (d n) * q ^ (n + 1)) = z := Iff.rfl

private lemma biGeomEval_eq_affineSimCodingMap (x y : ℝ) :
    biGeomEval x y =
      Dynamics.affineSimCodingMap (fun _ : Fin 4 ↦ (1 / 4 : ℝ))
        (fun i ↦ biGeomDigits x y i / 4) := by
  ext d
  simp only [biGeomEval_def, Dynamics.affineSimCodingMap_def, Finset.prod_const,
    Finset.card_range]
  congr 1; ext n; rw [pow_succ']; simp only [one_div, inv_pow]; ring

/-- Representation 1a: `biGeomSet x y` is the unique compact attractor of `biGeomIFS x y`. -/
theorem biGeomSet_eq_attractor (x y : ℝ) :
    biGeomSet x y = ((isHyperbolicIFSWith_biGeomIFS x y).attractor : Set ℝ) := by
  have hcomp : IsCompact (biGeomSet x y) := by
    rw [biGeomSet_def, biGeomEval_eq_affineSimCodingMap]
    exact Dynamics.isCompact_range_affineSimCodingMap (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  have hfix : (⋃ i : Fin 4, biGeomIFS x y i '' biGeomSet x y) = biGeomSet x y := by
    rw [biGeomSet_def, biGeomEval_eq_affineSimCodingMap, biGeomIFS_def]
    exact Dynamics.iUnion_image_range_affineSimCodingMap
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  let B : TopologicalSpace.NonemptyCompacts ℝ :=
    ⟨⟨biGeomSet x y, hcomp⟩, ⟨biGeomEval x y (fun _ ↦ 0), Set.mem_range_self _⟩⟩
  have hB : B = (isHyperbolicIFSWith_biGeomIFS x y).isHyperbolicIFS.attractor :=
    Dynamics.eq_attractor_of_iUnion_image_eq
      (isHyperbolicIFSWith_biGeomIFS x y).isHyperbolicIFS (B := B) hfix
  rw [(isHyperbolicIFSWith_biGeomIFS x y).attractor_eq]
  exact congr_arg SetLike.coe hB

/-- Self-similarity equation `E(x, y) = ⋃_{i=0}^3 f_i(E(x, y))` under `biGeomIFS x y`. -/
theorem biGeomSet_eq_iUnion_biGeomIFS (x y : ℝ) :
    biGeomSet x y = ⋃ i : Fin 4, biGeomIFS x y i '' biGeomSet x y := by
  rw [biGeomSet_def, biGeomEval_eq_affineSimCodingMap, biGeomIFS_def]
  exact (Dynamics.iUnion_image_range_affineSimCodingMap
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)).symm

private lemma summable_ite_const_div_four_pow (p : ℕ → Bool) (c : ℝ) :
    Summable (fun k : ℕ ↦ if p k then c / 4 ^ (k + 1) else 0) :=
  Summable.of_norm_bounded (summable_const_div_four_pow |c|) fun k ↦ by
    cases p k
    · simp only [Bool.false_eq_true, ↓reduceIte, norm_zero]; positivity
    · simp [Real.norm_eq_abs]

/-- Representation 2: `biGeomSet x y` equals the achievement set of `biGeomTerms x y`. -/
theorem biGeomSet_eq_achievementSet (x y : ℝ) :
    biGeomSet x y = achievementSet (biGeomTerms x y) := by
  ext z; simp only [mem_biGeomSet_iff, mem_achievementSet_iff]
  have heval_split : ∀ ε : ℕ → Bool,
      achievementMap (biGeomTerms x y) ε =
        (∑' k : ℕ, if ε (2 * k) then y / 4 ^ (k + 1) else 0) +
          ∑' k : ℕ, if ε (2 * k + 1) then x / 4 ^ (k + 1) else 0 := fun ε ↦ by
    have hsum : Summable (fun n ↦ if ε n then biGeomTerms x y n else 0) :=
      Summable.of_norm_bounded (summable_biGeomTerms x y).abs fun n ↦ by cases ε n <;> simp
    have hs_ev : Summable (fun k ↦ if ε (2 * k) then biGeomTerms x y (2 * k) else 0) :=
      hsum.comp_injective (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0))
    have hs_od : Summable (fun k ↦ if ε (2 * k + 1) then biGeomTerms x y (2 * k + 1) else 0) :=
      hsum.comp_injective fun a b hab ↦ by omega
    rw [achievementMap_def, ← tsum_even_add_odd hs_ev hs_od]
    simp [biGeomTerms_two_mul, biGeomTerms_two_mul_add_one]
  constructor
  · rintro ⟨d, rfl⟩
    let ε : ℕ → Bool := fun n ↦
      if Even n then decide (d (n / 2) = 2 ∨ d (n / 2) = 3)
      else decide (d (n / 2) = 1 ∨ d (n / 2) = 3)
    refine ⟨ε, ?_⟩
    rw [heval_split, biGeomEval_def,
      ← (summable_ite_const_div_four_pow (fun k ↦ ε (2 * k)) y).tsum_add
        (summable_ite_const_div_four_pow (fun k ↦ ε (2 * k + 1)) x)]
    congr 1; ext k
    have hdiv : (2 * k + 1) / 2 = k := by omega
    have hodd : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
    simp only [ε, even_two_mul, ↓reduceIte, Nat.mul_div_right k (by decide : 0 < 2), hodd, hdiv]
    rcases fin4_cases (d k) with h | h | h | h <;> simp [h]; ring
  · rintro ⟨ε, rfl⟩
    let d : ℕ → Fin 4 := fun k ↦
      match ε (2 * k + 1), ε (2 * k) with
      | false, false => 0
      | true, false => 1
      | false, true => 2
      | true, true => 3
    refine ⟨d, ?_⟩
    rw [heval_split, biGeomEval_def,
      ← (summable_ite_const_div_four_pow (fun k ↦ ε (2 * k)) y).tsum_add
        (summable_ite_const_div_four_pow (fun k ↦ ε (2 * k + 1)) x)]
    congr 1; ext k
    cases h0 : ε (2 * k) <;> cases h1 : ε (2 * k + 1) <;> simp [d, h0, h1]; ring

/-- Agreement of `biGeomSet x y` with `varRatioBiGeomSet (1 / 4) x y`. -/
theorem biGeomSet_eq_varRatioBiGeomSet (x y : ℝ) :
    biGeomSet x y = varRatioBiGeomSet (1 / 4) x y := by
  ext z; simp only [mem_biGeomSet_iff, mem_varRatioBiGeomSet_iff, biGeomEval_def]
  have hfun : ∀ d : ℕ → Fin 4,
      (fun n : ℕ ↦ biGeomDigits x y (d n) / 4 ^ (n + 1)) =
        fun n ↦ biGeomDigits x y (d n) * (1 / 4 : ℝ) ^ (n + 1) := fun d ↦ by
    ext n; rw [one_div, inv_pow, div_eq_mul_inv]
  constructor
  · rintro ⟨d, rfl⟩; exact ⟨d, by rw [← hfun d]⟩
  · rintro ⟨d, rfl⟩; exact ⟨d, by rw [hfun d]⟩

/-- `0` always belongs to `biGeomSet x y`. -/
theorem zero_mem_biGeomSet (x y : ℝ) : 0 ∈ biGeomSet x y := by
  rw [biGeomSet_eq_achievementSet]; exact zero_mem_achievementSet _

/-- `(x + y) / 3` always belongs to `biGeomSet x y`. -/
theorem add_div_three_mem_biGeomSet (x y : ℝ) : (x + y) / 3 ∈ biGeomSet x y := by
  rw [biGeomSet_eq_achievementSet, ← tsum_biGeomTerms x y]
  exact tsum_mem_achievementSet (summable_biGeomTerms x y)

/-- `biGeomSet x y` is always compact. -/
theorem isCompact_biGeomSet (x y : ℝ) : IsCompact (biGeomSet x y) := by
  rw [biGeomSet_eq_achievementSet]; exact isCompact_achievementSet (summable_biGeomTerms x y)

/-- `biGeomSet x y` is always closed. -/
theorem isClosed_biGeomSet (x y : ℝ) : IsClosed (biGeomSet x y) :=
  (isCompact_biGeomSet x y).isClosed

/-- `biGeomSet x y` is always nonempty. -/
theorem nonempty_biGeomSet (x y : ℝ) : (biGeomSet x y).Nonempty :=
  ⟨0, zero_mem_biGeomSet x y⟩

/-- For nonnegative parameters `0 ≤ x, 0 ≤ y`, `biGeomSet x y ⊆ Set.Icc 0 ((x + y) / 3)`. -/
theorem biGeomSet_subset_Icc {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    biGeomSet x y ⊆ Set.Icc 0 ((x + y) / 3) := by
  rw [biGeomSet_eq_achievementSet, ← tsum_biGeomTerms x y]
  exact achievementSet_subset_Icc (biGeomTerms_nonneg hx hy) (summable_biGeomTerms x y)

/-- Parameter symmetry: `biGeomSet x y = biGeomSet y x`. -/
theorem biGeomSet_comm (x y : ℝ) : biGeomSet x y = biGeomSet y x := by
  let sw : Fin 4 → Fin 4
    | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3
  have hdig : ∀ a b : ℝ, ∀ i : Fin 4, biGeomDigits a b (sw i) = biGeomDigits b a i :=
    fun a b i ↦ by fin_cases i <;> simp [sw, add_comm]
  ext z; simp only [mem_biGeomSet_iff, biGeomEval_def]
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨fun n ↦ sw (d n), congrArg tsum (funext fun n ↦ by rw [hdig y x (d n)])⟩
  · rintro ⟨d, rfl⟩
    exact ⟨fun n ↦ sw (d n), congrArg tsum (funext fun n ↦ by rw [hdig x y (d n)])⟩

/-- Scaling equivariance: `biGeomSet (η * x) (η * y) = (η * ·) '' biGeomSet x y`. -/
theorem biGeomSet_smul (η x y : ℝ) :
    biGeomSet (η * x) (η * y) = (η * ·) '' biGeomSet x y := by
  have heval : ∀ d : ℕ → Fin 4, biGeomEval (η * x) (η * y) d = η * biGeomEval x y d := fun d ↦ by
    rw [biGeomEval_def, biGeomEval_def, ← tsum_mul_left]
    congr 1; ext n
    have hdig : biGeomDigits (η * x) (η * y) (d n) = η * biGeomDigits x y (d n) := by
      generalize hj : d n = j
      fin_cases j <;> simp [mul_add]
    rw [hdig, mul_div_assoc]
  ext z; simp only [mem_biGeomSet_iff, Set.mem_image]
  constructor
  · rintro ⟨d, rfl⟩; exact ⟨biGeomEval x y d, ⟨d, rfl⟩, (heval d).symm⟩
  · rintro ⟨_, ⟨d, rfl⟩, rfl⟩; exact ⟨d, heval d⟩

end BiGeometricFamily

/-! ### Multigeometric series propagation lemmas (`L1` and `L2`) -/

section MultigeometricSeries

/-- The `n`-th term of the `m`-periodic multigeometric series with base parameters
`k : Fin m → ℝ` and ratio `q : ℝ`, given by $k_{n \bmod m} \cdot q^{\lfloor n / m \rfloor + 1}$. -/
def multigeomTerm {m : ℕ} [NeZero m] (k : Fin m → ℝ) (q : ℝ) (n : ℕ) : ℝ :=
  k (Fin.ofNat m n) * q ^ (n / m + 1)

/-- Definitional unfolding of `multigeomTerm`. -/
lemma multigeomTerm_def {m : ℕ} [NeZero m] (k : Fin m → ℝ) (q : ℝ) (n : ℕ) :
    multigeomTerm k q n = k (Fin.ofNat m n) * q ^ (n / m + 1) := by rfl

@[simp, grind =] lemma multigeomTerm_apply {m : ℕ} [NeZero m] (k : Fin m → ℝ) (q : ℝ) (n : ℕ) :
    multigeomTerm k q n = k (Fin.ofNat m n) * q ^ (n / m + 1) := by rfl

/-- Agreement of `biGeomTerms x y` with the `2`-periodic `multigeomTerm ![y, x] (1 / 4)`. -/
theorem biGeomTerms_eq_multigeomTerm (x y : ℝ) (n : ℕ) :
    biGeomTerms x y n = multigeomTerm ![y, x] (1 / 4) n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hmod : Fin.ofNat 2 (2 * k) = 0 := by apply Fin.ext; simp
    rw [biGeomTerms_two_mul, multigeomTerm_apply, hmod, Nat.mul_div_right k (by decide : 0 < 2)]
    simp [inv_pow, div_eq_mul_inv]
  · have hmod : Fin.ofNat 2 (2 * k + 1) = 1 := by apply Fin.ext; simp [Nat.add_mod]
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [biGeomTerms_two_mul_add_one, multigeomTerm_apply, hmod, hdiv]
    simp [inv_pow, div_eq_mul_inv]

/-- Periodicity scaling of `multigeomTerm`: shifting the index by `i * m` multiplies the term by
`q ^ i`. -/
theorem multigeomTerm_add_mul {m : ℕ} [NeZero m] (k : Fin m → ℝ) (q : ℝ) (n i : ℕ) :
    multigeomTerm k q (n + i * m) = q ^ i * multigeomTerm k q n := by
  have hm : 0 < m := NeZero.pos m
  have hmod : Fin.ofNat m (n + i * m) = Fin.ofNat m n := by
    apply Fin.ext; simp [Nat.add_mul_mod_self_right]
  have hdiv : (n + i * m) / m + 1 = i + (n / m + 1) := by
    rw [Nat.add_mul_div_right n i hm]; omega
  rw [multigeomTerm_def, multigeomTerm_def, hmod, hdiv, pow_add]
  ring

/-- Every multigeometric series `multigeomTerm k q` with `0 ≤ q < 1` is summable. -/
theorem summable_multigeomTerm {m : ℕ} [NeZero m] (k : Fin m → ℝ) {q : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    Summable (multigeomTerm k q) := by
  let M : ℝ := ∑ j : Fin m, |k j|
  have hm_pos : 0 < m := NeZero.pos m
  have hle : ∀ n : ℕ, ‖multigeomTerm k q n‖ ≤ M * q ^ (n / m) := fun n ↦ by
    rw [multigeomTerm_def, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg hq₀ (n / m + 1))]
    have hk : |k (Fin.ofNat m n)| ≤ M :=
      Finset.single_le_sum (fun j _ ↦ abs_nonneg (k j)) (Finset.mem_univ _)
    have hp : q ^ (n / m + 1) ≤ q ^ (n / m) := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq₀ _) hq₁.le
    exact mul_le_mul hk hp (pow_nonneg hq₀ _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hqpow : Summable (fun n : ℕ ↦ q ^ (n / m)) := by
    have hbij : Function.Bijective (fun p : ℕ × Fin m ↦ p.1 * m + p.2.1) := by
      refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ ?_, fun n ↦ ⟨⟨n / m, ⟨n % m, Nat.mod_lt n hm_pos⟩⟩, ?_⟩⟩
      · have h1 : (a₁ * m + b₁.1) / m = a₁ := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt b₁.isLt,
            Nat.zero_add]
        have h2 : (a₂ * m + b₂.1) / m = a₂ := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt b₂.isLt,
            Nat.zero_add]
        have ha : a₁ = a₂ := h1.symm.trans ((congrArg (· / m) h).trans h2)
        subst ha
        exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel h))
      · dsimp only; exact Nat.div_add_mod' n m
    rw [← (Equiv.ofBijective _ hbij).summable_iff]
    change Summable (fun p : ℕ × Fin m ↦ q ^ ((p.1 * m + p.2.1) / m))
    have hcomp : (fun p : ℕ × Fin m ↦ q ^ ((p.1 * m + p.2.1) / m)) =
        fun p ↦ q ^ p.1 := by
      ext ⟨i, j⟩
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    rw [hcomp]
    exact (Equiv.prodComm (Fin m) ℕ).summable_iff.mp <|
      (summable_prod_of_nonneg (f := fun p : Fin m × ℕ ↦ q ^ p.2) fun _ ↦ pow_nonneg hq₀ _).mpr
        ⟨fun _ ↦ summable_geometric_of_lt_one hq₀ hq₁, Summable.of_finite⟩
  exact Summable.of_norm_bounded (hqpow.mul_left M) hle

/-- Periodicity scaling of `Real.seriesTail (multigeomTerm k q)` under `0 ≤ q < 1`. -/
theorem seriesTail_multigeomTerm_add_mul {m : ℕ} [NeZero m] (k : Fin m → ℝ) {q : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) (n i : ℕ) :
    seriesTail (multigeomTerm k q) (n + i * m) = q ^ i * seriesTail (multigeomTerm k q) n := by
  have hs : Summable (fun r : ℕ ↦ multigeomTerm k q (n + 1 + r)) := by
    rw [show (fun r : ℕ ↦ multigeomTerm k q (n + 1 + r)) =
        fun r ↦ multigeomTerm k q (r + (n + 1)) from funext fun r ↦ congrArg _ (Nat.add_comm _ _)]
    exact (summable_nat_add_iff (n + 1)).2 (summable_multigeomTerm k hq₀ hq₁)
  rw [seriesTail_def, seriesTail_def, ← (hs.hasSum.mul_left (q ^ i)).tsum_eq]
  congr 1; ext r
  rw [show n + i * m + 1 + r = (n + 1 + r) + i * m by omega, multigeomTerm_add_mul]

/-- Lemma 2.1 (`\label{L1}`, non-strict): for `0 < q`, shifting by `i * m` preserves
`z_j ≥ z_{j+1}`. -/
theorem multigeom_mono_step {m : ℕ} [NeZero m] {k : Fin m → ℝ} {q : ℝ} (hq : 0 < q)
    (j i : ℕ) (h : multigeomTerm k q j ≥ multigeomTerm k q (j + 1)) :
    multigeomTerm k q (j + i * m) ≥ multigeomTerm k q (j + 1 + i * m) := by
  rw [multigeomTerm_add_mul, multigeomTerm_add_mul]
  exact mul_le_mul_of_nonneg_left h (pow_pos hq i).le

/-- Lemma 2.1 (`\label{L1}`, strict): for `0 < q`, shifting by `i * m` preserves
`z_j < z_{j+1}`. -/
theorem multigeom_strict_mono_step {m : ℕ} [NeZero m] {k : Fin m → ℝ} {q : ℝ} (hq : 0 < q)
    (j i : ℕ) (h : multigeomTerm k q j < multigeomTerm k q (j + 1)) :
    multigeomTerm k q (j + i * m) < multigeomTerm k q (j + 1 + i * m) := by
  rw [multigeomTerm_add_mul, multigeomTerm_add_mul]
  exact mul_lt_mul_of_pos_left h (pow_pos hq i)

/-- Lemma 2.2 (`\label{L2}`, non-strict): for `0 < q < 1`, shifting by `i * m` preserves
`z_j ≤ Z_j`. -/
theorem multigeom_tail_step {m : ℕ} [NeZero m] {k : Fin m → ℝ} {q : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (j i : ℕ)
    (h : multigeomTerm k q j ≤ seriesTail (multigeomTerm k q) j) :
    multigeomTerm k q (j + i * m) ≤ seriesTail (multigeomTerm k q) (j + i * m) := by
  rw [multigeomTerm_add_mul, seriesTail_multigeomTerm_add_mul k hq₀.le hq₁]
  exact mul_le_mul_of_nonneg_left h (pow_pos hq₀ i).le

/-- Lemma 2.2 (`\label{L2}`, strict): for `0 < q < 1`, shifting by `i * m` preserves
`z_j > Z_j`. -/
theorem multigeom_strict_tail_step {m : ℕ} [NeZero m] {k : Fin m → ℝ} {q : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (j i : ℕ)
    (h : seriesTail (multigeomTerm k q) j < multigeomTerm k q j) :
    seriesTail (multigeomTerm k q) (j + i * m) < multigeomTerm k q (j + i * m) := by
  rw [multigeomTerm_add_mul, seriesTail_multigeomTerm_add_mul k hq₀.le hq₁]
  exact mul_lt_mul_of_pos_left h (pow_pos hq₀ i)

end MultigeometricSeries

end Papers.arxiv_2609_24623
