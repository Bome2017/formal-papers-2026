module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sicheng Zhou and Kai Zhang,
"Binary Expansion Group Intersection Network", arXiv:2603.24763 (v1),
https://arxiv.org/abs/2603.24763v1. Original paper copyright (c) 2026 Sicheng Zhou and Kai Zhang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.GraphicalModel.Graphoid
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.Probability.Martingale.Convergence

/-!
# Dyadic Approximation of Conditional Independence for General Random Vectors

Formalization of Section 3 and Theorem 3.1 of
Sicheng Zhou and Kai Zhang, *Binary Expansion Group Intersection Network* (`arXiv:2603.24763v1`).

## Main declarations

- `Papers.arxiv_2603_24763.dyadicQuantize`, `Papers.arxiv_2603_24763.dyadicQuantizeVec`,
  `Papers.arxiv_2603_24763.abs_dyadicQuantize_sub_le`,
  `Papers.arxiv_2603_24763.dist_le_of_dyadicQuantizeVec_eq`,
  `Papers.arxiv_2603_24763.norm_toLp_sub_le_of_dyadicQuantizeVec_eq`,
  `Papers.arxiv_2603_24763.dyadicRefineStep`, `Papers.arxiv_2603_24763.dyadicRefineVec`,
  `Papers.arxiv_2603_24763.dyadicGridFinset`, `Papers.arxiv_2603_24763.dyadicVecGridFinset`
- `Papers.arxiv_2603_24763.dyadicSigma`, `Papers.arxiv_2603_24763.dyadicSigma_le`,
  `Papers.arxiv_2603_24763.dyadicSigma_mono`, `Papers.arxiv_2603_24763.iSup_dyadicSigma_eq`
- `Papers.arxiv_2603_24763.subsigmaCondIndep_of_forall_dyadic`,
  `Papers.arxiv_2603_24763.condIndepFun_of_forall_dyadic`
- `Papers.arxiv_2603_24763.abs_measureReal_sub_le_half_tvDist`,
  `Papers.arxiv_2603_24763.dyadicCondIndepDiscrepancy`,
  `Papers.arxiv_2603_24763.dyadicCondIndepDiscrepancy_le`,
  `Papers.arxiv_2603_24763.tendsto_dyadicCondIndepDiscrepancy`

## Source correspondence

`BEGIN2026.tex` (`arXiv:2603.24763v1`), Section 3:
- Equation (unnumbered, lines 278–281): `dyadicQuantize`, `dyadicQuantizeVec`,
  `abs_dyadicQuantize_sub_le`, `dist_le_of_dyadicQuantizeVec_eq`,
  `norm_toLp_sub_le_of_dyadicQuantizeVec_eq`, `dyadicRefineStep`, `dyadicRefineVec`,
  `dyadicGridFinset`, `dyadicVecGridFinset`.
- Theorem 3.1, equation (lines 286–292): `dyadicSigma`, `dyadicSigma_le`,
  `dyadicSigma_mono`, `iSup_dyadicSigma_eq`.
- Theorem 3.1(a) (line 295): `subsigmaCondIndep_of_forall_dyadic`, `condIndepFun_of_forall_dyadic`.
- Theorem 3.1(b) (lines 297–318): `abs_measureReal_sub_le_half_tvDist`,
  `dyadicCondIndepDiscrepancy`, `dyadicCondIndepDiscrepancy_le`,
  `tendsto_dyadicCondIndepDiscrepancy`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2603_24763

/-! ### 1. Dyadic Quantizer, Refinement, and Finite Range -/

/-- The $d$-bit dyadic quantizer $Q_d(x) = -1 + 2^{-d} + 2^{1-d}\lfloor 2^{d-1}(x+1)\rfloor$. -/
noncomputable def dyadicQuantize (d : ℕ) (x : ℝ) : ℝ :=
  -1 + (2 : ℝ) ^ (-(d : ℤ)) + (2 : ℝ) ^ (1 - (d : ℤ)) * ⌊(2 : ℝ) ^ ((d : ℤ) - 1) * (x + 1)⌋

/-- Definitional equality for `dyadicQuantize`. -/
lemma dyadicQuantize_def (d : ℕ) (x : ℝ) :
    dyadicQuantize d x =
      -1 + (2 : ℝ) ^ (-(d : ℤ)) +
        (2 : ℝ) ^ (1 - (d : ℤ)) * ⌊(2 : ℝ) ^ ((d : ℤ) - 1) * (x + 1)⌋ := rfl

/-- Componentwise $d$-bit dyadic quantizer on $\mathbb{R}^p$. -/
noncomputable def dyadicQuantizeVec (d : ℕ) {p : ℕ} (x : Fin p → ℝ) : Fin p → ℝ :=
  fun j ↦ dyadicQuantize d (x j)

/-- Definitional equality for `dyadicQuantizeVec`. -/
lemma dyadicQuantizeVec_def (d : ℕ) {p : ℕ} (x : Fin p → ℝ) :
    dyadicQuantizeVec d x = fun j ↦ dyadicQuantize d (x j) := rfl

/-- Coordinate evaluation of `dyadicQuantizeVec`. -/
@[simp] lemma dyadicQuantizeVec_apply (d : ℕ) {p : ℕ} (x : Fin p → ℝ) (j : Fin p) :
    dyadicQuantizeVec d x j = dyadicQuantize d (x j) := rfl

private lemma measurable_intFloor : Measurable (Int.floor : ℝ → ℤ) := by
  intro s _
  have hs : s = ⋃ z ∈ s, ({z} : Set ℤ) := (Set.biUnion_of_singleton s).symm
  rw [hs, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun z _ ↦ ?_
  have hpre : (Int.floor : ℝ → ℤ) ⁻¹' {z} = Set.Ico (z : ℝ) ((z : ℝ) + 1) := by
    ext x; simp
  rw [hpre]
  exact measurableSet_Ico

/-- The scalar dyadic quantizer `dyadicQuantize d` is Borel measurable. -/
lemma measurable_dyadicQuantize (d : ℕ) : Measurable (dyadicQuantize d) := by
  unfold dyadicQuantize
  have hfl : Measurable fun x : ℝ ↦ (⌊(2 : ℝ) ^ ((d : ℤ) - 1) * (x + 1)⌋ : ℝ) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      (measurable_intFloor.comp (measurable_const.mul (measurable_id.add measurable_const)))
  exact measurable_const.add (measurable_const.mul hfl)

/-- The vector dyadic quantizer `dyadicQuantizeVec d` is Borel measurable. -/
lemma measurable_dyadicQuantizeVec (d p : ℕ) : Measurable (dyadicQuantizeVec d (p := p)) :=
  Measurable.of_eval fun j ↦ (measurable_dyadicQuantize d).comp (measurable_pi_apply j)

/-- Uniform approximation error of the $d$-bit dyadic quantizer: $|Q_d(x) - x| \le 2^{-d}$. -/
theorem abs_dyadicQuantize_sub_le (d : ℕ) (x : ℝ) :
    |dyadicQuantize d x - x| ≤ (2 : ℝ) ^ (-(d : ℤ)) := by
  set u : ℝ := (2 : ℝ) ^ ((d : ℤ) - 1) * (x + 1)
  have hpow1 : (2 : ℝ) ^ (1 - (d : ℤ)) * (2 : ℝ) ^ ((d : ℤ) - 1) = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : (1 - (d : ℤ)) + ((d : ℤ) - 1) = 0 := by ring
    rw [hexp, zpow_zero]
  have hpow2 : (2 : ℝ) ^ (1 - (d : ℤ)) * (2 : ℝ) ^ (-(1 : ℤ)) = (2 : ℝ) ^ (-(d : ℤ)) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; ring
  have hpos : 0 ≤ (2 : ℝ) ^ (1 - (d : ℤ)) := by positivity
  have hdiff : dyadicQuantize d x - x =
      (2 : ℝ) ^ (1 - (d : ℤ)) * ((⌊u⌋ : ℝ) - u + (2 : ℝ) ^ (-(1 : ℤ))) := by
    rw [dyadicQuantize_def]
    have hx : x + 1 = (2 : ℝ) ^ (1 - (d : ℤ)) * u := by
      dsimp [u]
      rw [← mul_assoc, hpow1, one_mul]
    calc
      -1 + (2 : ℝ) ^ (-(d : ℤ)) + (2 : ℝ) ^ (1 - (d : ℤ)) * (⌊u⌋ : ℝ) - x
          = (2 : ℝ) ^ (-(d : ℤ)) + (2 : ℝ) ^ (1 - (d : ℤ)) * (⌊u⌋ : ℝ) - (x + 1) := by ring
      _ = (2 : ℝ) ^ (1 - (d : ℤ)) * ((⌊u⌋ : ℝ) - u + (2 : ℝ) ^ (-(1 : ℤ))) := by
          rw [hx, ← hpow2]; ring
  rw [hdiff, abs_mul, abs_of_nonneg hpos, ← hpow2]
  refine mul_le_mul_of_nonneg_left ?_ hpos
  have hfl1 : (⌊u⌋ : ℝ) ≤ u := Int.floor_le u
  have hfl2 : u - 1 < (⌊u⌋ : ℝ) := Int.sub_one_lt_floor u
  have hhalf : (2 : ℝ) ^ (-(1 : ℤ)) = 1 / 2 := by norm_num
  rw [hhalf, abs_le]
  constructor <;> linarith

/-- Two real numbers with the same $d$-bit quantization differ by at most $2^{1-d}$. -/
theorem abs_sub_le_of_dyadicQuantize_eq {d : ℕ} {x x' : ℝ}
    (h : dyadicQuantize d x = dyadicQuantize d x') :
    |x - x'| ≤ (2 : ℝ) ^ (1 - (d : ℤ)) := by
  have h1 := abs_dyadicQuantize_sub_le d x
  have h2 := abs_dyadicQuantize_sub_le d x'
  have hsplit : x - x' = (x - dyadicQuantize d x) + (dyadicQuantize d x' - x') := by
    rw [h]; ring
  have hsum : (2 : ℝ) ^ (-(d : ℤ)) + (2 : ℝ) ^ (-(d : ℤ)) = (2 : ℝ) ^ (1 - (d : ℤ)) := by
    have : (2 : ℝ) ^ (1 - (d : ℤ)) = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-(d : ℤ)) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
    rw [this, zpow_one]; ring
  calc
    |x - x'| ≤ |x - dyadicQuantize d x| + |dyadicQuantize d x' - x'| := by
      rw [hsplit]; exact abs_add_le _ _
    _ = |dyadicQuantize d x - x| + |dyadicQuantize d x' - x'| := by rw [abs_sub_comm]
    _ ≤ (2 : ℝ) ^ (-(d : ℤ)) + (2 : ℝ) ^ (-(d : ℤ)) := add_le_add h1 h2
    _ = (2 : ℝ) ^ (1 - (d : ℤ)) := hsum

/-- Coordinatewise $\ell^\infty$ bound on a dyadic quantization cell. -/
theorem dist_le_of_dyadicQuantizeVec_eq {d s : ℕ} {v v' : Fin s → ℝ}
    (h : dyadicQuantizeVec d v = dyadicQuantizeVec d v') (j : Fin s) :
    |v j - v' j| ≤ (2 : ℝ) ^ (1 - (d : ℤ)) :=
  abs_sub_le_of_dyadicQuantize_eq (congr_fun h j)

/-- Euclidean $L^2$ diameter bound on a dyadic quantization cell in $\mathbb{R}^s$. -/
theorem norm_toLp_sub_le_of_dyadicQuantizeVec_eq {d s : ℕ} {v v' : Fin s → ℝ}
    (h : dyadicQuantizeVec d v = dyadicQuantizeVec d v') :
    ‖WithLp.toLp 2 v - WithLp.toLp 2 v'‖ ≤ Real.sqrt s * (2 : ℝ) ^ (1 - (d : ℤ)) := by
  have hnonneg : 0 ≤ Real.sqrt s * (2 : ℝ) ^ (1 - (d : ℤ)) := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) hnonneg, EuclideanSpace.norm_sq_eq]
  have hterm : ∀ j : Fin s,
      ‖(WithLp.toLp 2 v - WithLp.toLp 2 v') j‖ ^ 2 ≤ ((2 : ℝ) ^ (1 - (d : ℤ))) ^ 2 := by
    intro j
    rw [Real.norm_eq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (dist_le_of_dyadicQuantizeVec_eq h j)
  calc
    ∑ j : Fin s, ‖(WithLp.toLp 2 v - WithLp.toLp 2 v') j‖ ^ 2
        ≤ ∑ _j : Fin s, ((2 : ℝ) ^ (1 - (d : ℤ))) ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (s : ℝ) * ((2 : ℝ) ^ (1 - (d : ℤ))) ^ 2 := by simp
    _ = (Real.sqrt s * (2 : ℝ) ^ (1 - (d : ℤ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg s)]

/-- Coarsening map projecting a $d$-bit quantized value to precision $d' \le d$. -/
noncomputable def dyadicRefineStep (d d' : ℕ) (q : ℝ) : ℝ :=
  -1 + (2 : ℝ) ^ (-(d' : ℤ)) +
    (2 : ℝ) ^ (1 - (d' : ℤ)) * ⌊(2 : ℝ) ^ ((d' : ℤ) - 1) * (q + 1 - (2 : ℝ) ^ (-(d : ℤ)))⌋

/-- Definitional equality for `dyadicRefineStep`. -/
lemma dyadicRefineStep_def (d d' : ℕ) (q : ℝ) :
    dyadicRefineStep d d' q =
      -1 + (2 : ℝ) ^ (-(d' : ℤ)) +
        (2 : ℝ) ^ (1 - (d' : ℤ)) *
          ⌊(2 : ℝ) ^ ((d' : ℤ) - 1) * (q + 1 - (2 : ℝ) ^ (-(d : ℤ)))⌋ := rfl

/-- Componentwise coarsening map projecting $d$-bit quantized vectors to precision $d' \le d$. -/
noncomputable def dyadicRefineVec (d d' : ℕ) {p : ℕ} (v : Fin p → ℝ) : Fin p → ℝ :=
  fun j ↦ dyadicRefineStep d d' (v j)

/-- Definitional equality for `dyadicRefineVec`. -/
lemma dyadicRefineVec_def (d d' : ℕ) {p : ℕ} (v : Fin p → ℝ) :
    dyadicRefineVec d d' v = fun j ↦ dyadicRefineStep d d' (v j) := rfl

/-- Measurability of `dyadicRefineStep d d'`. -/
lemma measurable_dyadicRefineStep (d d' : ℕ) : Measurable (dyadicRefineStep d d') := by
  unfold dyadicRefineStep
  have hfl : Measurable fun q : ℝ ↦
      (⌊(2 : ℝ) ^ ((d' : ℤ) - 1) * (q + 1 - (2 : ℝ) ^ (-(d : ℤ)))⌋ : ℝ) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      (measurable_intFloor.comp
        (measurable_const.mul ((measurable_id.add measurable_const).sub measurable_const)))
  exact measurable_const.add (measurable_const.mul hfl)

/-- Measurability of `dyadicRefineVec d d'`. -/
lemma measurable_dyadicRefineVec (d d' p : ℕ) : Measurable (dyadicRefineVec d d' (p := p)) :=
  Measurable.of_eval fun j ↦ (measurable_dyadicRefineStep d d').comp (measurable_pi_apply j)

/-- For $d' \le d$, $Q_{d'}(x)$ is a deterministic function of $Q_d(x)$. -/
theorem dyadicRefineStep_dyadicQuantize {d' d : ℕ} (hle : d' ≤ d) (x : ℝ) :
    dyadicRefineStep d d' (dyadicQuantize d x) = dyadicQuantize d' x := by
  rw [dyadicRefineStep_def, dyadicQuantize_def, dyadicQuantize_def]
  congr 2
  set m : ℤ := ⌊(2 : ℝ) ^ ((d : ℤ) - 1) * (x + 1)⌋
  set k : ℕ := d - d'
  have hdk : (d : ℤ) = (d' : ℤ) + (k : ℤ) := by omega
  have hinner : (2 : ℝ) ^ ((d' : ℤ) - 1) *
      (-1 + (2 : ℝ) ^ (-(d : ℤ)) + (2 : ℝ) ^ (1 - (d : ℤ)) * (m : ℝ) + 1 -
        (2 : ℝ) ^ (-(d : ℤ))) = (m : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
    have hsimp : -1 + (2 : ℝ) ^ (-(d : ℤ)) + (2 : ℝ) ^ (1 - (d : ℤ)) * (m : ℝ) + 1 -
        (2 : ℝ) ^ (-(d : ℤ)) = (2 : ℝ) ^ (1 - (d : ℤ)) * (m : ℝ) := by ring
    rw [hsimp, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : ((d' : ℤ) - 1) + (1 - (d : ℤ)) = -(k : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast, div_eq_inv_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hinner]
  have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have h2k_int_pos : (0 : ℤ) < ((2 ^ k : ℕ) : ℤ) := by positivity
  have hscale : (2 : ℝ) ^ ((d : ℤ) - 1) * (x + 1) =
      ((2 ^ k : ℕ) : ℝ) * ((2 : ℝ) ^ ((d' : ℤ) - 1) * (x + 1)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← mul_assoc,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 2; omega
  have hm_le : (m : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) * ((2 : ℝ) ^ ((d' : ℤ) - 1) * (x + 1)) := by
    rw [← hscale]; exact Int.floor_le _
  have hm_gt : ((2 ^ k : ℕ) : ℝ) * ((2 : ℝ) ^ ((d' : ℤ) - 1) * (x + 1)) < (m : ℝ) + 1 := by
    rw [← hscale]; exact Int.lt_floor_add_one _
  have hdiv_le : (((m / ((2 ^ k : ℕ) : ℤ)) * ((2 ^ k : ℕ) : ℤ) : ℤ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Int.ediv_mul_le m h2k_int_pos.ne'
  rw [Int.cast_mul, Int.cast_natCast] at hdiv_le
  have hlt_div : (m : ℝ) + 1 ≤
      ((((m / ((2 ^ k : ℕ) : ℤ)) + 1) * ((2 ^ k : ℕ) : ℤ) : ℤ) : ℝ) := by
    have h1 : m < ((m / ((2 ^ k : ℕ) : ℤ)) + 1) * ((2 ^ k : ℕ) : ℤ) := by
      linarith [Int.lt_mul_ediv_self_add (x := m) h2k_int_pos]
    exact_mod_cast Int.add_one_le_iff.mpr h1
  rw [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast] at hlt_div
  have hfl1 : ⌊(m : ℝ) / ((2 ^ k : ℕ) : ℝ)⌋ = m / ((2 ^ k : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, le_div_iff₀ h2k_pos, div_lt_iff₀ h2k_pos]
    constructor <;> nlinarith
  have hfl2 : ⌊(2 : ℝ) ^ ((d' : ℤ) - 1) * (x + 1)⌋ = m / ((2 ^ k : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor <;> nlinarith
  rw [hfl1, hfl2]

/-- Vector version of `dyadicRefineStep_dyadicQuantize`. -/
theorem dyadicRefineVec_dyadicQuantizeVec {d' d p : ℕ} (hle : d' ≤ d) (x : Fin p → ℝ) :
    dyadicRefineVec d d' (dyadicQuantizeVec d x) = dyadicQuantizeVec d' x := by
  ext j
  exact dyadicRefineStep_dyadicQuantize hle (x j)

/-- Finite grid of dyadic quantization levels on $[-1, 1]$ at precision $d$ (at most $2^d + 1$
values). -/
noncomputable def dyadicGridFinset (d : ℕ) : Finset ℝ :=
  (Finset.range (2 ^ d + 1)).image fun k : ℕ ↦
    -1 + (2 : ℝ) ^ (-(d : ℤ)) + (2 : ℝ) ^ (1 - (d : ℤ)) * (k : ℝ)

/-- `dyadicGridFinset d` has cardinality at most $2^d + 1$. -/
lemma card_dyadicGridFinset_le (d : ℕ) : (dyadicGridFinset d).card ≤ 2 ^ d + 1 :=
  (Finset.card_image_le).trans (by simp)

/-- Every $x \in [-1, 1]$ quantizes into `dyadicGridFinset d`. -/
lemma dyadicQuantize_mem_dyadicGridFinset (d : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    dyadicQuantize d x ∈ dyadicGridFinset d := by
  rw [dyadicGridFinset, Finset.mem_image]
  set u : ℝ := (2 : ℝ) ^ ((d : ℤ) - 1) * (x + 1)
  have hu0 : 0 ≤ u := by
    have : 0 ≤ x + 1 := by linarith [hx.1]
    positivity
  have hu_le : u ≤ ((2 ^ d : ℕ) : ℝ) := by
    have hx2 : x + 1 ≤ (2 : ℝ) ^ (1 : ℤ) := by norm_num; linarith [hx.2]
    have hpow_nonneg : 0 ≤ (2 : ℝ) ^ ((d : ℤ) - 1) := by positivity
    calc
      u ≤ (2 : ℝ) ^ ((d : ℤ) - 1) * (2 : ℝ) ^ (1 : ℤ) :=
        mul_le_mul_of_nonneg_left hx2 hpow_nonneg
      _ = (2 : ℝ) ^ (d : ℤ) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; ring
      _ = ((2 ^ d : ℕ) : ℝ) := by rw [zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have hm0 : 0 ≤ ⌊u⌋ := Int.floor_nonneg.mpr hu0
  have hu_lt : u < ((2 ^ d + 1 : ℕ) : ℝ) := by
    have hlt : ((2 ^ d : ℕ) : ℝ) < ((2 ^ d + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (Nat.lt_succ_self _)
    exact lt_of_le_of_lt hu_le hlt
  have hm_le : ⌊u⌋ ≤ (2 ^ d : ℕ) := Int.floor_le_iff.mpr (by push_cast at hu_lt ⊢; exact hu_lt)
  refine ⟨⌊u⌋.toNat, Finset.mem_range.mpr ?_, ?_⟩
  · omega
  · have hcast : ((⌊u⌋.toNat : ℕ) : ℝ) = (⌊u⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hm0
    rw [hcast, dyadicQuantize_def]

/-- Finite grid of $d$-bit quantized vectors in $[-1, 1]^p$. -/
noncomputable def dyadicVecGridFinset (d p : ℕ) : Finset (Fin p → ℝ) :=
  Fintype.piFinset fun _ : Fin p ↦ dyadicGridFinset d

/-- Every vector in $[-1, 1]^p$ quantizes into `dyadicVecGridFinset d p`. -/
lemma dyadicQuantizeVec_mem_dyadicVecGridFinset (d : ℕ) {p : ℕ} {x : Fin p → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) :
    dyadicQuantizeVec d x ∈ dyadicVecGridFinset d p := by
  rw [dyadicVecGridFinset, Fintype.mem_piFinset]
  intro j
  exact dyadicQuantize_mem_dyadicGridFinset d (hx j)

/-! ### 2. Dyadic Sub-$\sigma$-Algebras and Theorem 3.1(a) -/

/-- The sub-$\sigma$-algebra $\sigma(Q_d(\mathbf{X}))$ generated by the $d$-bit dyadic
quantization of $\mathbf{X}$. -/
@[instance_reducible] noncomputable def dyadicSigma {Ω : Type*} {p : ℕ} (d : ℕ)
    (X : Ω → Fin p → ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (dyadicQuantizeVec d ∘ X) inferInstance

/-- Definitional equality for `dyadicSigma`. -/
lemma dyadicSigma_def {Ω : Type*} {p : ℕ} (d : ℕ) (X : Ω → Fin p → ℝ) :
    dyadicSigma d X = MeasurableSpace.comap (dyadicQuantizeVec d ∘ X) inferInstance := rfl

/-- Each dyadic sub-$\sigma$-algebra $\sigma(Q_d(\mathbf{X}))$ is contained in
$\sigma(\mathbf{X})$. -/
theorem dyadicSigma_le {Ω : Type*} {p : ℕ} (d : ℕ) (X : Ω → Fin p → ℝ) :
    dyadicSigma d X ≤ MeasurableSpace.comap X inferInstance := by
  rw [dyadicSigma_def, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_dyadicQuantizeVec d p).comap_le

/-- Monotonicity of dyadic sub-$\sigma$-algebras:
$d' \le d \implies \sigma(Q_{d'}(\mathbf{X})) \le \sigma(Q_d(\mathbf{X}))$. -/
theorem dyadicSigma_mono {Ω : Type*} {p : ℕ} {d' d : ℕ} (hle : d' ≤ d) (X : Ω → Fin p → ℝ) :
    dyadicSigma d' X ≤ dyadicSigma d X := by
  have hfn : dyadicQuantizeVec d' ∘ X = dyadicRefineVec d d' ∘ (dyadicQuantizeVec d ∘ X) :=
    funext fun ω ↦ (dyadicRefineVec_dyadicQuantizeVec hle (X ω)).symm
  rw [dyadicSigma_def, dyadicSigma_def, hfn, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_dyadicRefineVec d d' p).comap_le

/-- The supremum of the dyadic sub-$\sigma$-algebras recovers $\sigma(\mathbf{X})$:
$\bigvee_{d \ge 1} \sigma(Q_d(\mathbf{X})) = \sigma(\mathbf{X})$. -/
theorem iSup_dyadicSigma_eq {Ω : Type*} {p : ℕ} (X : Ω → Fin p → ℝ) :
    ⨆ d : ℕ, dyadicSigma (d + 1) X = MeasurableSpace.comap X inferInstance := by
  refine le_antisymm (iSup_le fun d ↦ dyadicSigma_le (d + 1) X) ?_
  let mSup : MeasurableSpace Ω := ⨆ d : ℕ, dyadicSigma (d + 1) X
  change MeasurableSpace.comap X inferInstance ≤ mSup
  rw [← measurable_iff_comap_le]
  refine measurable_of_tendsto_metrizable
    (f := fun d ω ↦ (dyadicQuantizeVec (d + 1) ∘ X) ω)
    (fun d ↦ (@Measurable.of_comap_le _ _ (dyadicSigma (d + 1) X) _ _ le_rfl).mono
      (le_iSup (fun n ↦ dyadicSigma (n + 1) X) d) le_rfl) ?_
  change Tendsto (fun d ω ↦ (dyadicQuantizeVec (d + 1) ∘ X) ω) atTop (𝓝 X)
  rw [tendsto_pi_nhds]
  intro ω
  rw [tendsto_pi_nhds]
  intro j
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ d : ℕ, ‖(dyadicQuantizeVec (d + 1) ∘ X) ω j - X ω j‖ ≤
      ((1 / 2 : ℝ) ^ (d + 1)) := by
    intro d
    rw [Function.comp_apply, dyadicQuantizeVec_apply, Real.norm_eq_abs]
    calc
      |dyadicQuantize (d + 1) (X ω j) - X ω j| ≤ (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) :=
        abs_dyadicQuantize_sub_le (d + 1) (X ω j)
      _ = ((1 / 2 : ℝ) ^ (d + 1)) := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, one_div]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_add_atTop_nat 1)

private noncomputable def dyadicFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] {p : ℕ}
    (X : Ω → Fin p → ℝ) (hX : Measurable X) : Filtration ℕ mΩ where
  seq d := dyadicSigma (d + 1) X
  mono' _ _ h := dyadicSigma_mono (Nat.add_le_add_right h 1) X
  le' d := (dyadicSigma_le (d + 1) X).trans hX.comap_le

private lemma subsigmaCondIndep_iSup_of_generators {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {r s t : ℕ}
    {U : Ω → Fin r → ℝ} {V : Ω → Fin s → ℝ} {W : Ω → Fin t → ℝ}
    (hV : Measurable V)
    (hCI : ∀ d : ℕ, 1 ≤ d →
      SubsigmaCondIndep (dyadicSigma d V) (dyadicSigma d U) (dyadicSigma d W) P)
    {m n : ℕ} {S T : Set Ω}
    (hS : MeasurableSet[dyadicSigma (m + 1) U] S)
    (hT : MeasurableSet[dyadicSigma (n + 1) W] T) :
    P[(S ∩ T).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap V inferInstance] =ᵐ[P]
      P[S.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap V inferInstance] *
        P[T.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap V inferInstance] := by
  let ℱV := dyadicFiltration V hV
  have hsupV : ⨆ d, ℱV d = MeasurableSpace.comap V inferInstance := iSup_dyadicSigma_eq V
  rw [← hsupV]
  have h1 := tendsto_ae_condExp (μ := P) (ℱ := ℱV) ((S ∩ T).indicator (fun _ ↦ (1 : ℝ)))
  have h2 := tendsto_ae_condExp (μ := P) (ℱ := ℱV) (S.indicator (fun _ ↦ (1 : ℝ)))
  have h3 := tendsto_ae_condExp (μ := P) (ℱ := ℱV) (T.indicator (fun _ ↦ (1 : ℝ)))
  have hev : ∀ k : ℕ, ∀ᵐ ω ∂P, max m n ≤ k →
      P[(S ∩ T).indicator (fun _ ↦ (1 : ℝ)) | ℱV k] ω =
        P[S.indicator (fun _ ↦ (1 : ℝ)) | ℱV k] ω *
          P[T.indicator (fun _ ↦ (1 : ℝ)) | ℱV k] ω := by
    intro k
    by_cases hk : max m n ≤ k
    · have hSk : MeasurableSet[dyadicSigma (k + 1) U] S :=
        dyadicSigma_mono (Nat.add_le_add_right ((le_max_left m n).trans hk) 1) U _ hS
      have hTk : MeasurableSet[dyadicSigma (k + 1) W] T :=
        dyadicSigma_mono (Nat.add_le_add_right ((le_max_right m n).trans hk) 1) W _ hT
      filter_upwards [hCI (k + 1) (by omega) hSk hTk] with ω hω _
      exact hω
    · exact Eventually.of_forall fun _ h ↦ (hk h).elim
  rw [← ae_all_iff] at hev
  filter_upwards [h1, h2, h3, hev] with ω ht1 ht2 ht3 hω
  have hprod : Tendsto
      (fun k ↦ P[S.indicator (fun _ ↦ (1 : ℝ)) | ℱV k] ω *
        P[T.indicator (fun _ ↦ (1 : ℝ)) | ℱV k] ω)
      atTop
      (𝓝 (P[S.indicator (fun _ ↦ (1 : ℝ)) | ⨆ d, ℱV d] ω *
        P[T.indicator (fun _ ↦ (1 : ℝ)) | ⨆ d, ℱV d] ω)) := ht2.mul ht3
  have ht1' : Tendsto
      (fun k ↦ P[S.indicator (fun _ ↦ (1 : ℝ)) | ℱV k] ω *
        P[T.indicator (fun _ ↦ (1 : ℝ)) | ℱV k] ω)
      atTop
      (𝓝 (P[(S ∩ T).indicator (fun _ ↦ (1 : ℝ)) | ⨆ d, ℱV d] ω)) := by
    refine ht1.congr' ?_
    filter_upwards [eventually_ge_atTop (max m n)] with k hk
    exact hω k hk
  exact tendsto_nhds_unique ht1' hprod

private lemma subsigmaCondIndep_lambda_extension {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {mV mU : MeasurableSpace Ω}
    (hmV : mV ≤ mΩ) (hmU : mU ≤ mΩ) {πU : Set (Set Ω)}
    (hgen : mU = MeasurableSpace.generateFrom πU) (hpi : IsPiSystem πU)
    {T : Set Ω} (hT : MeasurableSet[mΩ] T)
    (hbase : ∀ S ∈ πU,
      P[(S ∩ T).indicator (fun _ ↦ (1 : ℝ)) | mV] =ᵐ[P]
        P[S.indicator (fun _ ↦ (1 : ℝ)) | mV] * P[T.indicator (fun _ ↦ (1 : ℝ)) | mV]) :
    ∀ ⦃S⦄, MeasurableSet[mU] S →
      P[(S ∩ T).indicator (fun _ ↦ (1 : ℝ)) | mV] =ᵐ[P]
        P[S.indicator (fun _ ↦ (1 : ℝ)) | mV] * P[T.indicator (fun _ ↦ (1 : ℝ)) | mV] := by
  intro S hS
  induction S, hS using MeasurableSpace.induction_on_inter hgen hpi with
  | empty =>
    have h0 : P[(0 : Ω → ℝ) | mV] = 0 := condExp_zero
    simp only [Set.empty_inter, Set.indicator_empty]
    filter_upwards with ω
    change P[(0 : Ω → ℝ) | mV] ω = P[(0 : Ω → ℝ) | mV] ω * _
    simp [h0]
  | basic S hS => exact hbase S hS
  | compl S hSm ih =>
    have hS_amb : MeasurableSet[mΩ] S := hmU _ hSm
    have hST_eq : (Sᶜ ∩ T).indicator (fun _ ↦ (1 : ℝ)) =
        T.indicator (fun _ ↦ (1 : ℝ)) - (S ∩ T).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases hωT : ω ∈ T <;> by_cases hωS : ω ∈ S <;> simp [hωT, hωS]
    have hSc_eq : Sᶜ.indicator (fun _ ↦ (1 : ℝ)) =
        (fun _ ↦ (1 : ℝ)) - S.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases hωS : ω ∈ S <;> simp [hωS]
    have hce1 := condExp_sub (μ := P) (m := mV)
      ((integrable_const (1 : ℝ)).indicator hT)
      ((integrable_const (1 : ℝ)).indicator (hS_amb.inter hT))
    have hce2 := condExp_sub (μ := P) (m := mV)
      (integrable_const (1 : ℝ))
      ((integrable_const (1 : ℝ)).indicator hS_amb)
    have hce_one : P[(fun _ : Ω ↦ (1 : ℝ)) | mV] = fun _ ↦ (1 : ℝ) := condExp_const hmV (1 : ℝ)
    rw [hST_eq, hSc_eq]
    filter_upwards [hce1, hce2, ih] with ω h1 h2 h3
    simp only [Pi.mul_apply, Pi.sub_apply] at h1 h2 h3 ⊢
    rw [h1, h2, hce_one, h3]
    ring
  | iUnion f hdisj hfm ih =>
    have hf_amb : ∀ i, MeasurableSet[mΩ] (f i) := fun i ↦ hmU _ (hfm i)
    let gT : Ω → ℝ := P[T.indicator (fun _ ↦ (1 : ℝ)) | mV]
    let lhs : Ω → ℝ := P[((⋃ i, f i) ∩ T).indicator (fun _ ↦ (1 : ℝ)) | mV]
    let rhs : Ω → ℝ := P[(⋃ i, f i).indicator (fun _ ↦ (1 : ℝ)) | mV] * gT
    have hlhs_int : Integrable lhs P := integrable_condExp
    have hgT_bdd : ∀ᵐ ω ∂P, ‖gT ω‖ ≤ 1 := by
      filter_upwards [condExp_nonneg (μ := P) (m := mV) (f := T.indicator (fun _ ↦ (1 : ℝ)))
          (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω),
        condExp_mono (μ := P) (m := mV) ((integrable_const (1 : ℝ)).indicator hT)
          (integrable_const (1 : ℝ))
          (Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ T <;> simp [hω])] with ω h0 h1
      rw [condExp_const hmV (1 : ℝ)] at h1
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1
    have hrhs_int : Integrable rhs P := by
      have hcomm : rhs = gT * P[(⋃ i, f i).indicator (fun _ ↦ (1 : ℝ)) | mV] := mul_comm _ _
      rw [hcomm]
      exact integrable_condExp.bdd_mul
        (integrable_condExp (μ := P) (m := mV)
          (f := T.indicator (fun _ ↦ (1 : ℝ)))).aestronglyMeasurable hgT_bdd
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hmV
      (fun _ _ _ ↦ hlhs_int.integrableOn) (fun _ _ _ ↦ hrhs_int.integrableOn)
      (fun E hE _ ↦ ?_)
      stronglyMeasurable_condExp.aestronglyMeasurable
      (stronglyMeasurable_condExp.mul stronglyMeasurable_condExp).aestronglyMeasurable
    have hE_amb : MeasurableSet[mΩ] E := hmV _ hE
    have hdisjT : Pairwise (Function.onFun Disjoint fun i ↦ f i ∩ T) :=
      fun i j hij ↦ (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
    have hLHS_sum : HasSum
        (fun i ↦ ∫ ω in E, P[(f i ∩ T).indicator (fun _ ↦ (1 : ℝ)) | mV] ω ∂P)
        (∫ ω in E, lhs ω ∂P) := by
      have hterm : ∀ i,
          ∫ ω in E, P[(f i ∩ T).indicator (fun _ ↦ (1 : ℝ)) | mV] ω ∂P =
            ∫ ω in E ∩ (f i ∩ T), (1 : ℝ) ∂P := by
        intro i
        rw [setIntegral_condExp hmV ((integrable_const 1).indicator ((hf_amb i).inter hT)) hE,
          integral_indicator_const _ ((hf_amb i).inter hT),
          measureReal_restrict_apply ((hf_amb i).inter hT), Set.inter_comm,
          setIntegral_const]
      simp_rw [hterm]
      rw [setIntegral_condExp hmV
          ((integrable_const 1).indicator ((MeasurableSet.iUnion hf_amb).inter hT)) hE,
        integral_indicator_const _ ((MeasurableSet.iUnion hf_amb).inter hT),
        measureReal_restrict_apply ((MeasurableSet.iUnion hf_amb).inter hT), Set.inter_comm]
      have hunion_eq : E ∩ ((⋃ i, f i) ∩ T) = ⋃ i, (E ∩ (f i ∩ T)) := by
        ext ω; simp
      rw [hunion_eq]
      have hsum_int : HasSum (fun i ↦ ∫ ω in E ∩ (f i ∩ T), (1 : ℝ) ∂P)
          (∫ ω in ⋃ i, (E ∩ (f i ∩ T)), (1 : ℝ) ∂P) :=
        hasSum_integral_iUnion (μ := P) (fun i ↦ hE_amb.inter ((hf_amb i).inter hT))
          (fun i j hij ↦ (hdisjT hij).mono Set.inter_subset_right Set.inter_subset_right)
          (integrable_const (1 : ℝ)).integrableOn
      simpa only [setIntegral_const] using hsum_int
    have hRHS_sum : HasSum
        (fun i ↦ ∫ ω in E, (P[(f i).indicator (fun _ ↦ (1 : ℝ)) | mV] * gT) ω ∂P)
        (∫ ω in E, rhs ω ∂P) := by
      have hseries : HasSum
          (fun i ↦ ∫ ω in E, ((f i).indicator (fun _ ↦ (1 : ℝ)) * gT) ω ∂P)
          (∫ ω in E, ((⋃ i, f i).indicator (fun _ ↦ (1 : ℝ)) * gT) ω ∂P) := by
        have h_int_series : HasSum
            (fun i ↦ ∫ ω in E ∩ f i, gT ω ∂P)
            (∫ ω in E ∩ ⋃ i, f i, gT ω ∂P) := by
          have hunionE : E ∩ ⋃ i, f i = ⋃ i, (E ∩ f i) := Set.inter_iUnion E f
          rw [hunionE]
          exact hasSum_integral_iUnion (fun i ↦ hE_amb.inter (hf_amb i))
            (fun i j hij ↦ (hdisj hij).mono Set.inter_subset_right Set.inter_subset_right)
            (integrable_condExp.integrableOn)
        convert h_int_series using 1
        · ext i
          have hmul : (f i).indicator (fun _ ↦ (1 : ℝ)) * gT = (f i).indicator gT := by
            ext ω; by_cases hω : ω ∈ f i <;> simp [hω]
          rw [hmul, setIntegral_indicator (hf_amb i)]
        · have hmul : (⋃ i, f i).indicator (fun _ ↦ (1 : ℝ)) * gT =
              (⋃ i, f i).indicator gT := by
            ext ω; by_cases hω : ω ∈ ⋃ i, f i <;> simp [hω]
          rw [hmul, setIntegral_indicator (MeasurableSet.iUnion hf_amb)]
      have hset_eq : ∀ {B : Set Ω}, MeasurableSet[mΩ] B →
          ∫ ω in E, (P[B.indicator (fun _ ↦ (1 : ℝ)) | mV] * gT) ω ∂P =
            ∫ ω in E, (B.indicator (fun _ ↦ (1 : ℝ)) * gT) ω ∂P := by
        intro B hB
        have hint_B : Integrable (B.indicator (fun _ ↦ (1 : ℝ)) * gT) P := by
          have hmul : B.indicator (fun _ ↦ (1 : ℝ)) * gT = B.indicator gT := by
            ext ω; by_cases hω : ω ∈ B <;> simp [hω]
          rw [hmul]
          exact integrable_condExp.indicator hB
        have hpull := condExp_mul_of_stronglyMeasurable_right
          (stronglyMeasurable_condExp (μ := P) (m := mV) (f := T.indicator (fun _ ↦ (1 : ℝ))))
          hint_B ((integrable_const 1).indicator hB)
        rw [← setIntegral_condExp hmV hint_B hE]
        refine setIntegral_congr_ae hE_amb ?_
        filter_upwards [hpull] with ω hω _
        exact hω.symm
      rw [hset_eq (MeasurableSet.iUnion hf_amb)]
      simpa only [fun i ↦ hset_eq (hf_amb i)] using hseries
    have h_eq_terms :
        (fun i ↦ ∫ ω in E, P[(f i ∩ T).indicator (fun _ ↦ (1 : ℝ)) | mV] ω ∂P) =
          (fun i ↦ ∫ ω in E, (P[(f i).indicator (fun _ ↦ (1 : ℝ)) | mV] * gT) ω ∂P) := by
      ext i
      refine setIntegral_congr_ae hE_amb ?_
      filter_upwards [ih i] with ω hω _
      exact hω
    exact hLHS_sum.unique (h_eq_terms ▸ hRHS_sum)

/-- **Theorem 3.1(a)**: If the $d$-bit dyadic quantizations satisfy
$\sigma(Q_d(\mathbf{U})) \perp\!\!\!\perp \sigma(Q_d(\mathbf{W})) \mid \sigma(Q_d(\mathbf{V}))$
for every resolution $d \ge 1$, then $\mathbf{U}$ and $\mathbf{W}$ are conditionally independent
given $\mathbf{V}$ in the sub-$\sigma$-algebra sense. -/
theorem subsigmaCondIndep_of_forall_dyadic {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {r s t : ℕ}
    {U : Ω → Fin r → ℝ} {V : Ω → Fin s → ℝ} {W : Ω → Fin t → ℝ}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (hCI : ∀ d : ℕ, 1 ≤ d →
      SubsigmaCondIndep (dyadicSigma d V) (dyadicSigma d U) (dyadicSigma d W) P) :
    SubsigmaCondIndep (MeasurableSpace.comap V inferInstance)
      (MeasurableSpace.comap U inferInstance)
      (MeasurableSpace.comap W inferInstance) P := by
  let ℱU := dyadicFiltration U hU
  let ℱW := dyadicFiltration W hW
  let πU : Set (Set Ω) := {S : Set Ω | ∃ m, MeasurableSet[ℱU m] S}
  let πW : Set (Set Ω) := {T : Set Ω | ∃ n, MeasurableSet[ℱW n] T}
  have hpiU : IsPiSystem πU := by
    have : πU = ⋃ m, {S | MeasurableSet[ℱU m] S} := by ext S; simp [πU]
    rw [this]
    exact isPiSystem_iUnion_of_monotone _ (fun m ↦ (ℱU m).isPiSystem_measurableSet)
      fun _ _ ↦ ℱU.mono
  have hpiW : IsPiSystem πW := by
    have : πW = ⋃ n, {T | MeasurableSet[ℱW n] T} := by ext T; simp [πW]
    rw [this]
    exact isPiSystem_iUnion_of_monotone _ (fun n ↦ (ℱW n).isPiSystem_measurableSet)
      fun _ _ ↦ ℱW.mono
  have hgenU : MeasurableSpace.comap U inferInstance = MeasurableSpace.generateFrom πU := by
    rw [← iSup_dyadicSigma_eq U]
    exact MeasurableSpace.measurableSpace_iSup_eq ℱU
  have hgenW : MeasurableSpace.comap W inferInstance = MeasurableSpace.generateFrom πW := by
    rw [← iSup_dyadicSigma_eq W]
    exact MeasurableSpace.measurableSpace_iSup_eq ℱW
  have h_step1 : ∀ {T}, T ∈ πW → ∀ ⦃S⦄, MeasurableSet[MeasurableSpace.comap U inferInstance] S →
      P[(S ∩ T).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap V inferInstance] =ᵐ[P]
        P[S.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap V inferInstance] *
          P[T.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap V inferInstance] := by
    rintro T ⟨n, hn⟩
    exact subsigmaCondIndep_lambda_extension hV.comap_le hU.comap_le hgenU hpiU
      (ℱW.le n _ hn) fun S ⟨m, hm⟩ ↦ subsigmaCondIndep_iSup_of_generators hV hCI hm hn
  intro S hS T hT
  have hsym := subsigmaCondIndep_lambda_extension hV.comap_le hW.comap_le hgenW hpiW
    (hU.comap_le _ hS) (fun T' hT' ↦ by
      rw [Set.inter_comm]
      exact (h_step1 hT' hS).trans (EventuallyEq.of_eq (mul_comm _ _))) hT
  rw [Set.inter_comm]
  exact hsym.trans (EventuallyEq.of_eq (mul_comm _ _))

/-- **Theorem 3.1(a)** on a standard Borel space, expressed via Mathlib's
`ProbabilityTheory.CondIndepFun`. -/
theorem condIndepFun_of_forall_dyadic {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {r s t : ℕ}
    {U : Ω → Fin r → ℝ} {V : Ω → Fin s → ℝ} {W : Ω → Fin t → ℝ}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (hCI : ∀ d : ℕ, 1 ≤ d →
      SubsigmaCondIndep (dyadicSigma d V) (dyadicSigma d U) (dyadicSigma d W) P) :
    CondIndepFun (MeasurableSpace.comap V inferInstance) hV.comap_le U W P := by
  rw [condIndepFun_iff_condIndep,
    ← subsigmaCondIndep_iff_condIndep hV.comap_le hU.comap_le hW.comap_le]
  exact subsigmaCondIndep_of_forall_dyadic hU hV hW hCI

/-! ### 3. Total-Variation Bridge, Grüss Covariance Bound, and Theorem 3.1(b) -/

private lemma finset_sup_measurableSet_val {𝓧 : Type*} [MeasurableSpace 𝓧]
    (S : Finset (Subtype (MeasurableSet (α := 𝓧)))) :
    ((S.sup id : Subtype (MeasurableSet (α := 𝓧))) : Set 𝓧) = ⋃ p ∈ S, (p : Set 𝓧) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sup_insert, id_eq, Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
    change (a : Set 𝓧) ∪ ((s.sup id : Subtype _) : Set 𝓧) = _
    rw [ih]

/-- Total-variation bridge lemma: in Mathlib `MeasureTheory.tvDist μ ν = 2 * sup_A |μ(A) - ν(A)|`,
so for probability measures `μ` and `ν` and every measurable set `A`,
$|μ(A) - ν(A)| \le \frac{1}{2}\mathrm{tvDist}(μ, ν)$. -/
theorem abs_measureReal_sub_le_half_tvDist {𝓧 : Type*} [MeasurableSpace 𝓧]
    (μ ν : Measure 𝓧) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set 𝓧} (hA : MeasurableSet A) :
    |μ.real A - ν.real A| ≤ (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν := by
  by_cases hA_empty : A = ∅
  · subst hA_empty; simp [MeasureTheory.tvDist_nonneg]
  by_cases hA_univ : A = Set.univ
  · subst hA_univ; simp [MeasureTheory.tvDist_nonneg]
  have hprob_compl : ∀ (ρ : Measure 𝓧) [IsProbabilityMeasure ρ], ρ.real Aᶜ = 1 - ρ.real A := by
    intro ρ _
    have hsum := measureReal_add_measureReal_compl (μ := ρ) hA
    rw [probReal_univ] at hsum
    linarith
  have hcompl : |μ.real Aᶜ - ν.real Aᶜ| = |μ.real A - ν.real A| := by
    rw [hprob_compl μ, hprob_compl ν]
    have : (1 - μ.real A) - (1 - ν.real A) = -(μ.real A - ν.real A) := by ring
    rw [this, abs_neg]
  let top : Subtype (MeasurableSet (α := 𝓧)) := ⟨Set.univ, MeasurableSet.univ⟩
  let sA : Subtype (MeasurableSet (α := 𝓧)) := ⟨A, hA⟩
  let sAc : Subtype (MeasurableSet (α := 𝓧)) := ⟨Aᶜ, hA.compl⟩
  have hsA_bot : sA ≠ ⊥ := fun h ↦ hA_empty (congrArg Subtype.val h)
  have hsAc_bot : sAc ≠ ⊥ := fun h ↦ hA_univ (Set.compl_empty_iff.mp (congrArg Subtype.val h))
  have hs_ne : sA ≠ sAc := fun h ↦ by
    have hAAc : A = Aᶜ := congrArg Subtype.val h
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hA_empty
    have hxAc : x ∈ Aᶜ := hAAc ▸ hx
    exact hxAc hx
  let P : Finpartition top :=
    { parts := {sA, sAc}
      sup_parts := by
        ext x
        simp [top, sA, sAc]
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · change Disjoint sA sAc
          rw [disjoint_iff]
          ext z
          simp [sA, sAc]
        · change Disjoint sAc sA
          rw [disjoint_iff]
          ext z
          simp [sA, sAc]
        · exact (hxy rfl).elim
      bot_notMem := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hsA_bot.symm, hsAc_bot.symm⟩ }
  have hsum_le : ∑ p ∈ P.parts, |μ.real p - ν.real p| ≤ MeasureTheory.tvDist μ ν := by
    rw [MeasureTheory.tvDist_eq_iSup_finPartition_abs]
    refine le_ciSup (f := fun Q : Finpartition top ↦ ∑ p ∈ Q.parts, |μ.real p - ν.real p|)
      ⟨2, ?_⟩ P
    rintro _ ⟨Q, rfl⟩
    calc
      ∑ p ∈ Q.parts, |μ.real p - ν.real p|
          ≤ ∑ p ∈ Q.parts, (μ.real p + ν.real p) :=
        Finset.sum_le_sum fun p _ ↦
          (abs_sub _ _).trans (by
            rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg])
      _ = ∑ p ∈ Q.parts, μ.real p + ∑ p ∈ Q.parts, ν.real p := Finset.sum_add_distrib
      _ = μ.real Set.univ + ν.real Set.univ := by
        have hpart : ∀ ρ : Measure 𝓧, [IsProbabilityMeasure ρ] →
            ∑ p ∈ Q.parts, ρ.real p = ρ.real Set.univ := by
          intro ρ _
          have hunion : (⋃ p ∈ Q.parts, (p : Set 𝓧)) = Set.univ := by
            rw [← finset_sup_measurableSet_val Q.parts, Q.sup_parts]
          have hdisjQ : (Q.parts : Set (Subtype (MeasurableSet (α := 𝓧)))).PairwiseDisjoint
              Subtype.val := by
            intro p hp q hq hpq
            have hdisj_sub : Disjoint p q := Q.disjoint hp hq hpq
            change Disjoint (p : Set 𝓧) (q : Set 𝓧)
            rw [Set.disjoint_left]
            intro x hxp hxq
            have hmem : x ∈ ((p ⊓ q : Subtype (MeasurableSet (α := 𝓧))) : Set 𝓧) := ⟨hxp, hxq⟩
            rw [disjoint_iff.mp hdisj_sub] at hmem
            exact hmem
          rw [← hunion, measureReal_biUnion_finset hdisjQ (fun p _ ↦ p.2)]
        rw [hpart μ, hpart ν]
      _ = 2 := by simp; norm_num
  have hsum_eq : ∑ p ∈ P.parts, |μ.real p - ν.real p| = 2 * |μ.real A - ν.real A| := by
    change ∑ p ∈ ({sA, sAc} : Finset _), |μ.real p - ν.real p| = _
    rw [Finset.sum_pair hs_ne]
    dsimp [sA, sAc]
    linarith
  linarith

/-- Grüss-type covariance bound on a measurable cell $E$: if $g_U$ and $g_W$ have oscillations
at most $\delta_U$ and $\delta_W$ on $E$, then
$\left|\int_E g_U g_W \, dP - P(E) \bar{g}_{U,E} \bar{g}_{W,E}\right| \le
\frac{1}{4}\delta_U\delta_W P(E)$. -/
private lemma gruss_cell_covariance_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω} (hE : MeasurableSet E)
    {gU gW : Ω → ℝ} (hgU_meas : Measurable gU) (hgW_meas : Measurable gW)
    (hgU_bdd : ∀ ω, gU ω ∈ Set.Icc (0 : ℝ) 1) (hgW_bdd : ∀ ω, gW ω ∈ Set.Icc (0 : ℝ) 1)
    {δU δW : ℝ} (hδU : 0 ≤ δU) (hδW : 0 ≤ δW)
    (hoscU : ∀ ω ∈ E, ∀ ω' ∈ E, |gU ω - gU ω'| ≤ δU)
    (hoscW : ∀ ω ∈ E, ∀ ω' ∈ E, |gW ω - gW ω'| ≤ δW) :
    |∫ ω in E, gU ω * gW ω ∂P -
      P.real E * (((P.real E)⁻¹ * ∫ ω in E, gU ω ∂P) *
        ((P.real E)⁻¹ * ∫ ω in E, gW ω ∂P))| ≤
      P.real E * ((1 / 4 : ℝ) * δU * δW) := by
  by_cases hPE0 : P.real E = 0
  · have hPE_zero : P E = 0 := (measureReal_eq_zero_iff).mp hPE0
    simp [hPE0, setIntegral_measure_zero _ hPE_zero]
  have hPE_pos : 0 < P.real E := lt_of_le_of_ne measureReal_nonneg (Ne.symm hPE0)
  have hE_ne : E.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h] at hPE0
  let μU : ℝ := (P.real E)⁻¹ * ∫ ω in E, gU ω ∂P
  let μW : ℝ := (P.real E)⁻¹ * ∫ ω in E, gW ω ∂P
  have hIntU : IntegrableOn gU E P :=
    IntegrableOn.of_bound (measure_lt_top P E) hgU_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hgU_bdd ω).1]; exact (hgU_bdd ω).2)
  have hIntW : IntegrableOn gW E P :=
    IntegrableOn.of_bound (measure_lt_top P E) hgW_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hgW_bdd ω).1]; exact (hgW_bdd ω).2)
  have hIntUW : IntegrableOn (fun ω ↦ gU ω * gW ω) E P :=
    IntegrableOn.of_bound (measure_lt_top P E)
      (hgU_meas.mul hgW_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hgU_bdd ω).1 (hgW_bdd ω).1)]
        exact (mul_le_mul (hgU_bdd ω).2 (hgW_bdd ω).2 (hgW_bdd ω).1 zero_le_one).trans_eq
          (one_mul 1))
  have hcenter : ∀ {g : Ω → ℝ} {δ : ℝ},
      (∀ ω, g ω ∈ Set.Icc (0 : ℝ) 1) →
      (∀ ω ∈ E, ∀ ω' ∈ E, |g ω - g ω'| ≤ δ) →
      ∃ c : ℝ, ∀ ω ∈ E, |g ω - c| ≤ δ / 2 := by
    intro g δ hbdd hosc
    have himg_ne : (g '' E).Nonempty := hE_ne.image g
    have himg_bddU : BddAbove (g '' E) := ⟨1, by rintro _ ⟨ω, _, rfl⟩; exact (hbdd ω).2⟩
    have himg_bddL : BddBelow (g '' E) := ⟨0, by rintro _ ⟨ω, _, rfl⟩; exact (hbdd ω).1⟩
    let m := sInf (g '' E)
    let M := sSup (g '' E)
    refine ⟨(m + M) / 2, fun ω hω ↦ ?_⟩
    have hm_le : m ≤ g ω := csInf_le himg_bddL ⟨ω, hω, rfl⟩
    have hM_ge : g ω ≤ M := le_csSup himg_bddU ⟨ω, hω, rfl⟩
    have hM_sub_m : M - m ≤ δ := by
      dsimp [M, m]
      rw [sub_le_iff_le_add']
      refine csSup_le himg_ne ?_
      rintro _ ⟨ω₁, hω₁, rfl⟩
      have hle : g ω₁ - δ ≤ sInf (g '' E) := by
        refine le_csInf himg_ne ?_
        rintro _ ⟨ω₂, hω₂, rfl⟩
        have := (abs_le.mp (hosc ω₁ hω₁ ω₂ hω₂)).2
        linarith
      linarith
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨cU, hcU⟩ := hcenter hgU_bdd hoscU
  obtain ⟨cW, hcW⟩ := hcenter hgW_bdd hoscW
  have hvar_bound : ∀ {g : Ω → ℝ} {c δ : ℝ},
      Measurable g → IntegrableOn g E P →
      (∀ ω ∈ E, |g ω - c| ≤ δ / 2) →
      ∫ ω in E, (g ω - ((P.real E)⁻¹ * ∫ x in E, g x ∂P)) ^ 2 ∂P ≤ P.real E * (δ / 2) ^ 2 := by
    intro g c δ hg_meas hg_int hc
    set μg : ℝ := (P.real E)⁻¹ * ∫ x in E, g x ∂P
    have hg_sq_int : IntegrableOn (fun ω ↦ (g ω - c) ^ 2) E P :=
      IntegrableOn.of_bound (measure_lt_top P E)
        ((hg_meas.sub measurable_const).pow_const 2).aestronglyMeasurable ((δ / 2) ^ 2)
        (ae_restrict_of_forall_mem hE fun ω hω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have habs := abs_le.mp (hc ω hω)
          nlinarith)
    have hdecomp : ∫ ω in E, (g ω - c) ^ 2 ∂P =
        ∫ ω in E, (g ω - μg) ^ 2 ∂P + P.real E * (μg - c) ^ 2 := by
      have hid : ∀ ω, (g ω - c) ^ 2 =
          (g ω - μg) ^ 2 + 2 * (μg - c) * (g ω - μg) + (μg - c) ^ 2 := fun ω ↦ by ring
      have hgm_sq_int : IntegrableOn (fun ω ↦ (g ω - μg) ^ 2) E P := by
        have : (fun ω ↦ (g ω - μg) ^ 2) =
            fun ω ↦ (g ω - c) ^ 2 - 2 * (μg - c) * (g ω - c) + (μg - c) ^ 2 := by
          ext ω; ring
        rw [this]
        exact (hg_sq_int.sub
          ((hg_int.sub (integrableOn_const (hs := (measure_lt_top P E).ne))).const_mul _)).add
          (integrableOn_const (hs := (measure_lt_top P E).ne))
      have hcross_int : IntegrableOn (fun ω ↦ 2 * (μg - c) * (g ω - μg)) E P :=
        (hg_int.sub (integrableOn_const (hs := (measure_lt_top P E).ne))).const_mul _
      have hadd1 : IntegrableOn (fun ω ↦ (g ω - μg) ^ 2 + 2 * (μg - c) * (g ω - μg)) E P :=
        hgm_sq_int.add hcross_int
      simp_rw [hid]
      rw [integral_add hadd1 (integrableOn_const (hs := (measure_lt_top P E).ne)),
        integral_add hgm_sq_int hcross_int, integral_const_mul,
        integral_sub hg_int (integrableOn_const (hs := (measure_lt_top P E).ne))]
      simp only [smul_eq_mul, setIntegral_const]
      have hzero : ∫ x in E, g x ∂P - P.real E * μg = 0 := by
        dsimp [μg]
        rw [← mul_assoc, mul_inv_cancel₀ hPE0, one_mul, sub_self]
      rw [hzero, mul_zero, add_zero, add_comm]
    have hsq_le : ∫ ω in E, (g ω - c) ^ 2 ∂P ≤ P.real E * (δ / 2) ^ 2 := by
      calc
        ∫ ω in E, (g ω - c) ^ 2 ∂P ≤ ∫ _ω in E, (δ / 2) ^ 2 ∂P := by
          refine setIntegral_mono_on hg_sq_int
            (integrableOn_const (hs := (measure_lt_top P E).ne)) hE fun ω hω ↦ ?_
          have habs := abs_le.mp (hc ω hω)
          nlinarith
        _ = P.real E * (δ / 2) ^ 2 := by simp
    have hnonneg_shift : 0 ≤ P.real E * (μg - c) ^ 2 := mul_nonneg measureReal_nonneg (sq_nonneg _)
    linarith
  have hvarU := hvar_bound hgU_meas hIntU hcU
  have hvarW := hvar_bound hgW_meas hIntW hcW
  have hcov_id : ∫ ω in E, gU ω * gW ω ∂P - P.real E * (μU * μW) =
      ∫ ω in E, (gU ω - μU) * (gW ω - μW) ∂P := by
    have hid : ∀ ω, (gU ω - μU) * (gW ω - μW) =
        gU ω * gW ω - μW * gU ω - μU * gW ω + μU * μW := fun ω ↦ by ring
    have hsub1 : IntegrableOn (fun ω ↦ gU ω * gW ω - μW * gU ω) E P :=
      hIntUW.sub (hIntU.const_mul μW)
    have hsub2 : IntegrableOn (fun ω ↦ gU ω * gW ω - μW * gU ω - μU * gW ω) E P :=
      hsub1.sub (hIntW.const_mul μU)
    simp_rw [hid]
    rw [integral_add hsub2 (integrableOn_const (hs := (measure_lt_top P E).ne)),
      integral_sub hsub1 (hIntW.const_mul μU),
      integral_sub hIntUW (hIntU.const_mul μW),
      integral_const_mul, integral_const_mul]
    simp only [setIntegral_const, smul_eq_mul]
    have hU_eq : ∫ x in E, gU x ∂P = P.real E * μU := by
      dsimp [μU]; rw [← mul_assoc, mul_inv_cancel₀ hPE0, one_mul]
    have hW_eq : ∫ x in E, gW x ∂P = P.real E * μW := by
      dsimp [μW]; rw [← mul_assoc, mul_inv_cancel₀ hPE0, one_mul]
    rw [hU_eq, hW_eq]; ring
  rw [hcov_id]
  have hconst_of_zero : ∀ {g : Ω → ℝ} {c δ : ℝ}, δ = 0 →
      (∀ ω ∈ E, |g ω - c| ≤ δ / 2) →
      ∀ ω ∈ E, g ω = (P.real E)⁻¹ * ∫ x in E, g x ∂P := by
    intro g c δ hδ0 hc ω hω_in
    have hc0 : ∀ ω' ∈ E, g ω' = c := fun ω' hω' ↦ by
      have := hc ω' hω'; rw [hδ0] at this; linarith [abs_nonneg (g ω' - c), abs_le.mp this]
    rw [setIntegral_congr_fun hE hc0]
    simp only [setIntegral_const, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hPE0, one_mul, hc0 ω hω_in]
  by_cases hδU0 : δU = 0
  · have hconstU := hconst_of_zero hδU0 hcU
    have hzero_int : ∫ ω in E, (gU ω - μU) * (gW ω - μW) ∂P = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ by dsimp [μU]; simp [hconstU ω hω]
    rw [hzero_int, abs_zero, hδU0]; simp
  by_cases hδW0 : δW = 0
  · have hconstW := hconst_of_zero hδW0 hcW
    have hzero_int : ∫ ω in E, (gU ω - μU) * (gW ω - μW) ∂P = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ by dsimp [μW]; simp [hconstW ω hω]
    rw [hzero_int, abs_zero, hδW0]; simp
  have hδU_pos : 0 < δU := lt_of_le_of_ne hδU (Ne.symm hδU0)
  have hδW_pos : 0 < δW := lt_of_le_of_ne hδW (Ne.symm hδW0)
  have hInt_prod : IntegrableOn (fun ω ↦ (gU ω - μU) * (gW ω - μW)) E P := by
    have : (fun ω ↦ (gU ω - μU) * (gW ω - μW)) =
        fun ω ↦ gU ω * gW ω - μW * gU ω - μU * gW ω + μU * μW := by ext ω; ring
    rw [this]
    exact ((hIntUW.sub (hIntU.const_mul μW)).sub (hIntW.const_mul μU)).add
      (integrableOn_const (hs := (measure_lt_top P E).ne))
  have hInt_sq : ∀ {g : Ω → ℝ} (μg : ℝ), Measurable g → IntegrableOn g E P →
      (∀ ω, g ω ∈ Set.Icc (0 : ℝ) 1) → IntegrableOn (fun ω ↦ (g ω - μg) ^ 2) E P := by
    intro g μg hg_meas hg_int hg_bdd
    have : (fun ω ↦ (g ω - μg) ^ 2) = fun ω ↦ g ω * g ω - 2 * μg * g ω + μg ^ 2 := by ext ω; ring
    rw [this]
    have hgg : IntegrableOn (fun ω ↦ g ω * g ω) E P :=
      IntegrableOn.of_bound (measure_lt_top P E) (hg_meas.mul hg_meas).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg_bdd ω).1 (hg_bdd ω).1)]
          exact (mul_le_mul (hg_bdd ω).2 (hg_bdd ω).2 (hg_bdd ω).1 zero_le_one).trans_eq
            (one_mul 1))
    exact (hgg.sub (hg_int.const_mul _)).add (integrableOn_const (hs := (measure_lt_top P E).ne))
  have hInt_sqU := hInt_sq μU hgU_meas hIntU hgU_bdd
  have hInt_sqW := hInt_sq μW hgW_meas hIntW hgW_bdd
  have hInt_rhs : IntegrableOn
      (fun ω ↦ (1 / 2 : ℝ) * ((δW / δU) * (gU ω - μU) ^ 2 + (δU / δW) * (gW ω - μW) ^ 2)) E P := by
    have h1 : IntegrableOn (fun ω ↦ (δW / δU) * (gU ω - μU) ^ 2) E P := hInt_sqU.const_mul _
    have h2 : IntegrableOn (fun ω ↦ (δU / δW) * (gW ω - μW) ^ 2) E P := hInt_sqW.const_mul _
    exact (h1.add h2).const_mul _
  have hamgm : ∀ ω, |(gU ω - μU) * (gW ω - μW)| ≤
      (1 / 2 : ℝ) * ((δW / δU) * (gU ω - μU) ^ 2 + (δU / δW) * (gW ω - μW) ^ 2) := by
    intro ω
    rw [abs_mul]
    have hsq : 0 ≤ (Real.sqrt (δW / δU) * |gU ω - μU| - Real.sqrt (δU / δW) * |gW ω - μW|) ^ 2 :=
      sq_nonneg _
    have h1 : (Real.sqrt (δW / δU) * |gU ω - μU|) ^ 2 = (δW / δU) * (gU ω - μU) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hδW hδU), sq_abs]
    have h2 : (Real.sqrt (δU / δW) * |gW ω - μW|) ^ 2 = (δU / δW) * (gW ω - μW) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hδU hδW), sq_abs]
    have h3 : Real.sqrt (δW / δU) * Real.sqrt (δU / δW) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg hδW hδU), div_mul_div_cancel₀ hδU_pos.ne',
        div_self hδW_pos.ne', Real.sqrt_one]
    nlinarith
  calc
    |∫ ω in E, (gU ω - μU) * (gW ω - μW) ∂P|
        ≤ ∫ ω in E, |(gU ω - μU) * (gW ω - μW)| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω in E, (1 / 2 : ℝ) * ((δW / δU) * (gU ω - μU) ^ 2 + (δU / δW) * (gW ω - μW) ^ 2) ∂P :=
        setIntegral_mono_on hInt_prod.abs hInt_rhs hE fun ω _ ↦ hamgm ω
    _ = (1 / 2 : ℝ) * ((δW / δU) * ∫ ω in E, (gU ω - μU) ^ 2 ∂P +
          (δU / δW) * ∫ ω in E, (gW ω - μW) ^ 2 ∂P) := by
        rw [integral_const_mul, integral_add (hInt_sqU.const_mul _) (hInt_sqW.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ (1 / 2 : ℝ) * ((δW / δU) * (P.real E * (δU / 2) ^ 2) +
          (δU / δW) * (P.real E * (δW / 2) ^ 2)) := by
        gcongr
    _ = P.real E * ((1 / 4 : ℝ) * δU * δW) := by
        field_simp [hδU_pos.ne', hδW_pos.ne']
        ring

private lemma measurable_finset_ite {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [DecidableEq α] (G : Finset α) (c : α → ℝ) :
    Measurable fun q ↦ if q ∈ G then c q else 0 := by
  have heq : (fun q ↦ if q ∈ G then c q else 0) =
      fun x ↦ ∑ q ∈ G, ({q} : Set α).indicator (fun _ ↦ c q) x := by
    ext x
    by_cases hx : x ∈ G
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim, Finset.sum_eq_single x]
      · simp
      · intro y _ hyx
        simp [Set.indicator_of_notMem, Ne.symm hyx]
      · intro hxG
        exact (hxG hx).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
      symm
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hne : x ≠ y := fun h ↦ hx (h ▸ hy)
      exact Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hne) _
  rw [heq]
  exact Finset.measurable_fun_sum G fun q _ ↦
    measurable_const.indicator (measurableSet_singleton q)

private lemma condExp_dyadicSigma_ae_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {s : ℕ}
    {V : Ω → Fin s → ℝ} (hV : Measurable V)
    (hV_mem : ∀ ω j, V ω j ∈ Set.Icc (-1 : ℝ) 1)
    (d : ℕ) {f : Ω → ℝ} (hf : Integrable f P) :
    P[f | dyadicSigma d V] =ᵐ[P]
      fun ω ↦ (P.real ((dyadicQuantizeVec d ∘ V) ⁻¹' {(dyadicQuantizeVec d ∘ V) ω}))⁻¹ *
        ∫ x in (dyadicQuantizeVec d ∘ V) ⁻¹' {(dyadicQuantizeVec d ∘ V) ω}, f x ∂P := by
  let Y : Ω → Fin s → ℝ := dyadicQuantizeVec d ∘ V
  let G : Finset (Fin s → ℝ) := dyadicVecGridFinset d s
  let φ : (Fin s → ℝ) → ℝ := fun q ↦
    if q ∈ G then (P.real (Y ⁻¹' {q}))⁻¹ * ∫ x in Y ⁻¹' {q}, f x ∂P else 0
  have hY : Measurable Y := (measurable_dyadicQuantizeVec d s).comp hV
  have hφ : Measurable φ := by simpa only [φ] using measurable_finset_ite G _
  have hY_mem : ∀ ω, Y ω ∈ G := fun ω ↦
    dyadicQuantizeVec_mem_dyadicVecGridFinset d (hV_mem ω)
  have hg_eq : (fun ω ↦ (P.real (Y ⁻¹' {Y ω}))⁻¹ * ∫ x in Y ⁻¹' {Y ω}, f x ∂P) = φ ∘ Y := by
    ext ω
    simp [φ, hY_mem ω]
  rw [hg_eq]
  have hmVd : dyadicSigma d V = MeasurableSpace.comap Y inferInstance := rfl
  rw [hmVd]
  have hfiber_int : ∀ q : Fin s → ℝ,
      ∫ ω in Y ⁻¹' {q}, (φ ∘ Y) ω ∂P = ∫ ω in Y ⁻¹' {q}, f ω ∂P := by
    intro q
    have hconst : ∀ ω ∈ Y ⁻¹' {q}, (φ ∘ Y) ω = φ q := fun ω hω ↦ by
      change φ (Y ω) = φ q
      rw [Set.mem_preimage.mp hω]
    rw [setIntegral_congr_fun (hY (measurableSet_singleton q)) hconst,
      setIntegral_const, smul_eq_mul]
    by_cases hqG : q ∈ G
    · dsimp [φ]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hqG).elim]
      by_cases hPq : P.real (Y ⁻¹' {q}) = 0
      · have hPq0 : P (Y ⁻¹' {q}) = 0 := (measureReal_eq_zero_iff).mp hPq
        rw [hPq, zero_mul, setIntegral_measure_zero _ hPq0]
      · rw [← mul_assoc, mul_inv_cancel₀ hPq, one_mul]
    · have hempty : Y ⁻¹' {q} = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        rintro rfl
        exact hqG (hY_mem ω)
      simp [hempty]
  have hg_int : Integrable (φ ∘ Y) P := by
    have huniv : (Set.univ : Set Ω) = ⋃ q ∈ G, Y ⁻¹' {q} := by
      ext ω
      simp [hY_mem ω]
    have hdisj : (G : Set (Fin s → ℝ)).PairwiseDisjoint fun q ↦ Y ⁻¹' {q} :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
        hne ((Set.mem_preimage.mp h1).symm.trans (Set.mem_preimage.mp h2))
    rw [← integrableOn_univ, huniv, integrableOn_finset_iUnion]
    intro q _
    have hconst : ∀ ω ∈ Y ⁻¹' {q}, (φ ∘ Y) ω = φ q := fun ω hω ↦ by
      change φ (Y ω) = φ q
      rw [Set.mem_preimage.mp hω]
    exact (integrableOn_const (hs := (measure_lt_top P _).ne)).congr_fun
      (fun ω hω ↦ (hconst ω hω).symm) (hY (measurableSet_singleton q))
  refine (ae_eq_condExp_of_forall_setIntegral_eq hY.comap_le hf
    (fun _ _ _ ↦ hg_int.integrableOn) ?_
    (hφ.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable.aestronglyMeasurable).symm
  rintro E ⟨B, hB, rfl⟩ _
  classical
  let GB : Finset (Fin s → ℝ) := G.filter (· ∈ B)
  have hEB : Y ⁻¹' B = ⋃ q ∈ GB, Y ⁻¹' {q} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
    exact ⟨fun hBω ↦ ⟨Y ω, Finset.mem_filter.mpr ⟨hY_mem ω, hBω⟩, rfl⟩,
      fun ⟨q, hqGB, hYq⟩ ↦ hYq ▸ (Finset.mem_filter.mp hqGB).2⟩
  have hdisjB : (GB : Set (Fin s → ℝ)).PairwiseDisjoint fun q ↦ Y ⁻¹' {q} :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
      hne ((Set.mem_preimage.mp h1).symm.trans (Set.mem_preimage.mp h2))
  rw [hEB,
    integral_biUnion_finset GB (fun q _ ↦ hY (measurableSet_singleton q)) hdisjB
      (fun _ _ ↦ hg_int.integrableOn),
    integral_biUnion_finset GB (fun q _ ↦ hY (measurableSet_singleton q)) hdisjB
      (fun _ _ ↦ hf.integrableOn)]
  exact Finset.sum_congr rfl fun q _ ↦ hfiber_int q

/-- The $d$-bit dyadic conditional independence discrepancy
$$\Delta_d := \sup_{S \in \mathcal{U}_d,\, T \in \mathcal{W}_d}
\mathbb{E}\bigl[|\mathbb{P}(S \cap T \mid \mathcal{V}_d) -
\mathbb{P}(S \mid \mathcal{V}_d)\mathbb{P}(T \mid \mathcal{V}_d)|\bigr].$$ -/
noncomputable def dyadicCondIndepDiscrepancy {Ω : Type*} [MeasurableSpace Ω]
    {r s t : ℕ} (P : Measure Ω) (U : Ω → Fin r → ℝ) (V : Ω → Fin s → ℝ)
    (W : Ω → Fin t → ℝ) (d : ℕ) : ℝ :=
  ⨆ (S : {S : Set Ω // MeasurableSet[dyadicSigma d U] S})
    (T : {T : Set Ω // MeasurableSet[dyadicSigma d W] T}),
    ∫ ω, |P[(S.1 ∩ T.1).indicator (fun _ ↦ (1 : ℝ)) | dyadicSigma d V] ω -
      P[S.1.indicator (fun _ ↦ (1 : ℝ)) | dyadicSigma d V] ω *
      P[T.1.indicator (fun _ ↦ (1 : ℝ)) | dyadicSigma d V] ω| ∂P

/-- Definitional equality for `dyadicCondIndepDiscrepancy`. -/
lemma dyadicCondIndepDiscrepancy_def {Ω : Type*} [MeasurableSpace Ω]
    {r s t : ℕ} (P : Measure Ω) (U : Ω → Fin r → ℝ) (V : Ω → Fin s → ℝ)
    (W : Ω → Fin t → ℝ) (d : ℕ) :
    dyadicCondIndepDiscrepancy P U V W d =
      ⨆ (S : {S : Set Ω // MeasurableSet[dyadicSigma d U] S})
        (T : {T : Set Ω // MeasurableSet[dyadicSigma d W] T}),
        ∫ ω, |P[(S.1 ∩ T.1).indicator (fun _ ↦ (1 : ℝ)) | dyadicSigma d V] ω -
          P[S.1.indicator (fun _ ↦ (1 : ℝ)) | dyadicSigma d V] ω *
          P[T.1.indicator (fun _ ↦ (1 : ℝ)) | dyadicSigma d V] ω| ∂P := rfl

/-- Nonnegativity of `dyadicCondIndepDiscrepancy P U V W d` on a finite measure space. -/
theorem dyadicCondIndepDiscrepancy_nonneg {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {r s t : ℕ}
    (U : Ω → Fin r → ℝ) (V : Ω → Fin s → ℝ) (W : Ω → Fin t → ℝ) (d : ℕ) :
    0 ≤ dyadicCondIndepDiscrepancy P U V W d := by
  let S0 : {S : Set Ω // MeasurableSet[dyadicSigma d U] S} :=
    ⟨∅, @MeasurableSet.empty Ω (dyadicSigma d U)⟩
  let T0 : {T : Set Ω // MeasurableSet[dyadicSigma d W] T} :=
    ⟨∅, @MeasurableSet.empty Ω (dyadicSigma d W)⟩
  let fST (S : {S : Set Ω // MeasurableSet[dyadicSigma d U] S})
      (T : {T : Set Ω // MeasurableSet[dyadicSigma d W] T}) : ℝ :=
    ∫ ω, |P[(S.1 ∩ T.1).indicator (fun _ ↦ (1 : ℝ)) | dyadicSigma d V] ω -
      P[S.1.indicator (fun _ ↦ (1 : ℝ)) | dyadicSigma d V] ω *
      P[T.1.indicator (fun _ ↦ (1 : ℝ)) | dyadicSigma d V] ω| ∂P
  let fS (S : {S : Set Ω // MeasurableSet[dyadicSigma d U] S}) : ℝ := ⨆ T, fST S T
  have hzero : fST S0 T0 = 0 := by
    have hc : P[(0 : Ω → ℝ) | dyadicSigma d V] = 0 := condExp_zero
    dsimp [fST, S0, T0]
    simp only [Set.empty_inter, Set.indicator_empty]
    change ∫ ω, |P[(0 : Ω → ℝ) | dyadicSigma d V] ω -
      P[(0 : Ω → ℝ) | dyadicSigma d V] ω * P[(0 : Ω → ℝ) | dyadicSigma d V] ω| ∂P = 0
    have hfn : (fun ω ↦ |P[(0 : Ω → ℝ) | dyadicSigma d V] ω -
        P[(0 : Ω → ℝ) | dyadicSigma d V] ω * P[(0 : Ω → ℝ) | dyadicSigma d V] ω|) = 0 := by
      ext ω; simp [hc]
    rw [hfn]
    simp
  have hbound_ST : ∀ S T, fST S T ≤ 2 * P.real Set.univ := by
    intro S T
    by_cases hVle : dyadicSigma d V ≤ mΩ
    · have h01 : ∀ E : Set Ω, ∀ᵐ ω ∂P,
          0 ≤ P[E.indicator (fun _ ↦ (1 : ℝ)) | dyadicSigma d V] ω ∧
            P[E.indicator (fun _ ↦ (1 : ℝ)) | dyadicSigma d V] ω ≤ 1 := by
        intro E
        by_cases hInt : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) P
        · filter_upwards [condExp_nonneg (μ := P) (m := dyadicSigma d V)
              (f := E.indicator (fun _ ↦ (1 : ℝ)))
              (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω),
            condExp_mono (μ := P) (m := dyadicSigma d V)
              (f := E.indicator (fun _ ↦ (1 : ℝ))) (g := fun _ : Ω ↦ (1 : ℝ))
              hInt (integrable_const (1 : ℝ))
              (Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ E <;> simp [hω])] with ω h0 h1
          rw [condExp_const hVle (1 : ℝ)] at h1
          exact ⟨h0, h1⟩
        · rw [condExp_of_not_integrable hInt]
          exact Eventually.of_forall fun _ ↦ ⟨le_rfl, zero_le_one⟩
      have hint : Integrable (fun ω ↦
          |P[(S.1 ∩ T.1).indicator (fun _ ↦ (1 : ℝ)) | dyadicSigma d V] ω -
            P[S.1.indicator (fun _ ↦ (1 : ℝ)) | dyadicSigma d V] ω *
            P[T.1.indicator (fun _ ↦ (1 : ℝ)) | dyadicSigma d V] ω|) P := by
        refine Integrable.abs (integrable_condExp.sub ?_)
        have hS_meas : AEStronglyMeasurable
            (P[S.1.indicator (fun _ ↦ (1 : ℝ)) | dyadicSigma d V]) P :=
          (stronglyMeasurable_condExp.mono hVle).aestronglyMeasurable
        refine Integrable.bdd_mul (c := (1 : ℝ)) integrable_condExp hS_meas ?_
        filter_upwards [h01 S.1] with ω ⟨h0, h1⟩
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        exact h1
      have hae : ∀ᵐ ω ∂P,
          |P[(S.1 ∩ T.1).indicator (fun _ ↦ (1 : ℝ)) | dyadicSigma d V] ω -
            P[S.1.indicator (fun _ ↦ (1 : ℝ)) | dyadicSigma d V] ω *
            P[T.1.indicator (fun _ ↦ (1 : ℝ)) | dyadicSigma d V] ω| ≤ 2 := by
        filter_upwards [h01 (S.1 ∩ T.1), h01 S.1, h01 T.1] with ω ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ ⟨h3a, h3b⟩
        rw [abs_le]
        constructor <;> nlinarith
      calc
        fST S T ≤ ∫ _ω, (2 : ℝ) ∂P := integral_mono_ae hint (integrable_const 2) hae
        _ = 2 * P.real Set.univ := by simp [mul_comm]
    · have h0 : fST S T = 0 := by
        dsimp [fST]
        simp [condExp_of_not_le hVle]
      rw [h0]
      positivity
  have hbdd : ∀ S, BddAbove (Set.range (fST S)) := fun S ↦
    ⟨2 * P.real Set.univ, by rintro _ ⟨T, rfl⟩; exact hbound_ST S T⟩
  rw [dyadicCondIndepDiscrepancy_def]
  change 0 ≤ ⨆ S, fS S
  calc
    (0 : ℝ) = fST S0 T0 := hzero.symm
    _ ≤ fS S0 := le_ciSup (hbdd S0) T0
    _ ≤ ⨆ S, fS S := by
        refine le_ciSup (f := fS) ⟨2 * P.real Set.univ, ?_⟩ S0
        rintro _ ⟨S, rfl⟩
        exact ciSup_le fun T ↦ hbound_ST S T

/-- **Theorem 3.1(b)**: Under population conditional independence
$\mathbf{U} \perp\!\!\!\perp \mathbf{W} \mid \mathbf{V}$ and $\alpha$-Hölder continuity of the
regular conditional laws $\mathcal{L}(\mathbf{U} \mid \mathbf{V}=\mathbf{v})$ and
$\mathcal{L}(\mathbf{W} \mid \mathbf{V}=\mathbf{v})$ on $[-1, 1]^s$ with respect to Euclidean
$L^2$ distance, the $d$-bit dyadic conditional independence discrepancy satisfies
$$\Delta_d \le L_{\mathbf{U}} L_{\mathbf{W}} s^\alpha 2^{2\alpha(1 - d) - 2}$$
for every $d \ge 1$.

Note on total-variation normalization: Mathlib's `MeasureTheory.tvDist μ ν` equals
$2 \sup_S |\mu(S) - \nu(S)|$, so `(1 / 2) * MeasureTheory.tvDist` matches the paper's convention
$\mathrm{TV}(P, Q) := \sup_S |P(S) - Q(S)|$. -/
theorem dyadicCondIndepDiscrepancy_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r s t : ℕ}
    {U : Ω → Fin r → ℝ} {V : Ω → Fin s → ℝ} {W : Ω → Fin t → ℝ}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (hCI : SubsigmaCondIndep (MeasurableSpace.comap V inferInstance)
      (MeasurableSpace.comap U inferInstance)
      (MeasurableSpace.comap W inferInstance) P)
    (_hU_mem : ∀ ω j, U ω j ∈ Set.Icc (-1 : ℝ) 1)
    (hV_mem : ∀ ω j, V ω j ∈ Set.Icc (-1 : ℝ) 1)
    (_hW_mem : ∀ ω j, W ω j ∈ Set.Icc (-1 : ℝ) 1)
    {α LU LW : ℝ} (hα₀ : 0 < α) (hLU : 0 ≤ LU) (hLW : 0 ≤ LW)
    (hHolderU : ∀ v v' : Fin s → ℝ,
      v ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1) →
      v' ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1) →
      (1 / 2 : ℝ) * MeasureTheory.tvDist (condDistrib U V P v) (condDistrib U V P v') ≤
        LU * ‖WithLp.toLp 2 v - WithLp.toLp 2 v'‖ ^ α)
    (hHolderW : ∀ v v' : Fin s → ℝ,
      v ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1) →
      v' ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1) →
      (1 / 2 : ℝ) * MeasureTheory.tvDist (condDistrib W V P v) (condDistrib W V P v') ≤
        LW * ‖WithLp.toLp 2 v - WithLp.toLp 2 v'‖ ^ α)
    {d : ℕ} (_hd : 1 ≤ d) :
    dyadicCondIndepDiscrepancy P U V W d ≤
      LU * LW * (s : ℝ) ^ α * (2 : ℝ) ^ (2 * α * (1 - (d : ℝ)) - 2) := by
  let δ : ℝ := (Real.sqrt s * (2 : ℝ) ^ (1 - (d : ℤ))) ^ α
  let δU : ℝ := LU * δ
  let δW : ℝ := LW * δ
  have hδ_nonneg : 0 ≤ δ := Real.rpow_nonneg (by positivity) α
  have hδU_nonneg : 0 ≤ δU := mul_nonneg hLU hδ_nonneg
  have hδW_nonneg : 0 ≤ δW := mul_nonneg hLW hδ_nonneg
  have hrhs_eq : (1 / 4 : ℝ) * δU * δW =
      LU * LW * (s : ℝ) ^ α * (2 : ℝ) ^ (2 * α * (1 - (d : ℝ)) - 2) := by
    have hsqrt_sq : (Real.sqrt s ^ α) ^ 2 = (s : ℝ) ^ α := by
      rw [← Real.rpow_natCast (Real.sqrt s ^ α) 2, ← Real.rpow_mul (Real.sqrt_nonneg s),
        Nat.cast_ofNat, mul_comm α (2 : ℝ), Real.rpow_mul (Real.sqrt_nonneg s),
        ← Nat.cast_ofNat (n := 2), Real.rpow_natCast, Real.sq_sqrt (Nat.cast_nonneg s)]
    have htwo_sq : (((2 : ℝ) ^ (1 - (d : ℤ))) ^ α) ^ 2 = (2 : ℝ) ^ (2 * α * (1 - (d : ℝ))) := by
      have hz : (2 : ℝ) ^ (1 - (d : ℤ)) = (2 : ℝ) ^ ((1 - (d : ℝ)) : ℝ) := by
        rw [← Real.rpow_intCast]; norm_cast
      rw [hz, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast ((2 : ℝ) ^ ((1 - (d : ℝ)) * α)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    have hδ_sq : δ ^ 2 = (s : ℝ) ^ α * (2 : ℝ) ^ (2 * α * (1 - (d : ℝ))) := by
      dsimp [δ]
      rw [Real.mul_rpow (Real.sqrt_nonneg s) (by positivity), mul_pow, hsqrt_sq, htwo_sq]
    have hquarter : (1 / 4 : ℝ) * (2 : ℝ) ^ (2 * α * (1 - (d : ℝ))) =
        (2 : ℝ) ^ (2 * α * (1 - (d : ℝ)) - 2) := by
      have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ ((-2 : ℝ)) := by norm_num
      rw [h4, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    calc
      (1 / 4 : ℝ) * δU * δW = LU * LW * ((1 / 4 : ℝ) * δ ^ 2) := by dsimp [δU, δW]; ring
      _ = LU * LW * ((s : ℝ) ^ α * ((1 / 4 : ℝ) * (2 : ℝ) ^ (2 * α * (1 - (d : ℝ))))) := by
        rw [hδ_sq]; ring
      _ = LU * LW * (s : ℝ) ^ α * (2 : ℝ) ^ (2 * α * (1 - (d : ℝ)) - 2) := by
        rw [hquarter]; ring
  rw [← hrhs_eq, dyadicCondIndepDiscrepancy_def]
  refine ciSup_le fun S ↦ ciSup_le fun T ↦ ?_
  obtain ⟨A, hA, hSA⟩ : ∃ A : Set (Fin r → ℝ), MeasurableSet A ∧ U ⁻¹' A = S.1 :=
    dyadicSigma_le d U _ S.2
  obtain ⟨C, hC, hTC⟩ : ∃ C : Set (Fin t → ℝ), MeasurableSet C ∧ W ⁻¹' C = T.1 :=
    dyadicSigma_le d W _ T.2
  let pU : (Fin s → ℝ) → ℝ := fun v ↦ (condDistrib U V P v).real A
  let pW : (Fin s → ℝ) → ℝ := fun v ↦ (condDistrib W V P v).real C
  let gU : Ω → ℝ := pU ∘ V
  let gW : Ω → ℝ := pW ∘ V
  have hpU_meas : Measurable pU := (Kernel.measurable_coe _ hA).ennreal_toReal
  have hpW_meas : Measurable pW := (Kernel.measurable_coe _ hC).ennreal_toReal
  have hgU_meas : Measurable gU := hpU_meas.comp hV
  have hgW_meas : Measurable gW := hpW_meas.comp hV
  have hgU_bdd : ∀ ω, gU ω ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦
    ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  have hgW_bdd : ∀ ω, gW ω ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦
    ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  have hgU_ae : gU =ᵐ[P]
      P[S.1.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap V inferInstance] := by
    rw [← hSA]; exact condDistrib_ae_eq_condExp hV hU hA
  have hgW_ae : gW =ᵐ[P]
      P[T.1.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap V inferInstance] := by
    rw [← hTC]; exact condDistrib_ae_eq_condExp hV hW hC
  have hgUW_ae : (fun ω ↦ gU ω * gW ω) =ᵐ[P]
      P[(S.1 ∩ T.1).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap V inferInstance] := by
    have hST_ci := hCI (dyadicSigma_le d U _ S.2) (dyadicSigma_le d W _ T.2)
    filter_upwards [hgU_ae, hgW_ae, hST_ci] with ω h1 h2 h3
    rw [h3, Pi.mul_apply, ← h1, ← h2]
  have hceU : P[S.1.indicator (fun _ ↦ (1 : ℝ)) | dyadicSigma d V] =ᵐ[P]
      P[gU | dyadicSigma d V] :=
    (condExp_condExp_of_le (dyadicSigma_le d V) hV.comap_le).symm.trans
      (condExp_congr_ae hgU_ae.symm)
  have hceW : P[T.1.indicator (fun _ ↦ (1 : ℝ)) | dyadicSigma d V] =ᵐ[P]
      P[gW | dyadicSigma d V] :=
    (condExp_condExp_of_le (dyadicSigma_le d V) hV.comap_le).symm.trans
      (condExp_congr_ae hgW_ae.symm)
  have hceUW : P[(S.1 ∩ T.1).indicator (fun _ ↦ (1 : ℝ)) | dyadicSigma d V] =ᵐ[P]
      P[fun ω ↦ gU ω * gW ω | dyadicSigma d V] :=
    (condExp_condExp_of_le (dyadicSigma_le d V) hV.comap_le).symm.trans
      (condExp_congr_ae hgUW_ae.symm)
  have hgU_int : Integrable gU P :=
    Integrable.of_bound hgU_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hgU_bdd ω).1]; exact (hgU_bdd ω).2)
  have hgW_int : Integrable gW P :=
    Integrable.of_bound hgW_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hgW_bdd ω).1]; exact (hgW_bdd ω).2)
  have hgUW_int : Integrable (fun ω ↦ gU ω * gW ω) P :=
    Integrable.of_bound (hgU_meas.mul hgW_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hgU_bdd ω).1 (hgW_bdd ω).1)]
        exact (mul_le_mul (hgU_bdd ω).2 (hgW_bdd ω).2 (hgW_bdd ω).1 zero_le_one).trans_eq
          (one_mul 1))
  let Y : Ω → Fin s → ℝ := dyadicQuantizeVec d ∘ V
  have hY : Measurable Y := (measurable_dyadicQuantizeVec d s).comp hV
  have hfibU := condExp_dyadicSigma_ae_eq hV hV_mem d hgU_int
  have hfibW := condExp_dyadicSigma_ae_eq hV hV_mem d hgW_int
  have hfibUW := condExp_dyadicSigma_ae_eq hV hV_mem d hgUW_int
  have hint_congr :
      ∫ ω, |P[(S.1 ∩ T.1).indicator (fun _ ↦ (1 : ℝ)) | dyadicSigma d V] ω -
        P[S.1.indicator (fun _ ↦ (1 : ℝ)) | dyadicSigma d V] ω *
        P[T.1.indicator (fun _ ↦ (1 : ℝ)) | dyadicSigma d V] ω| ∂P =
      ∫ ω, |(P.real (Y ⁻¹' {Y ω}))⁻¹ * ∫ x in Y ⁻¹' {Y ω}, gU x * gW x ∂P -
        ((P.real (Y ⁻¹' {Y ω}))⁻¹ * ∫ x in Y ⁻¹' {Y ω}, gU x ∂P) *
        ((P.real (Y ⁻¹' {Y ω}))⁻¹ * ∫ x in Y ⁻¹' {Y ω}, gW x ∂P)| ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hceUW, hceU, hceW, hfibUW, hfibU, hfibW] with ω h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, h4, h5, h6]
  rw [hint_congr]
  let G : Finset (Fin s → ℝ) := dyadicVecGridFinset d s
  have hY_mem : ∀ ω, Y ω ∈ G := fun ω ↦ dyadicQuantizeVec_mem_dyadicVecGridFinset d (hV_mem ω)
  have huniv : (Set.univ : Set Ω) = ⋃ q ∈ G, Y ⁻¹' {q} := by
    ext ω; simp [hY_mem ω]
  have hdisj : (G : Set (Fin s → ℝ)).PairwiseDisjoint fun q ↦ Y ⁻¹' {q} :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
      hne ((Set.mem_preimage.mp h1).symm.trans (Set.mem_preimage.mp h2))
  let F : Ω → ℝ := fun ω ↦
    |(P.real (Y ⁻¹' {Y ω}))⁻¹ * ∫ x in Y ⁻¹' {Y ω}, gU x * gW x ∂P -
      ((P.real (Y ⁻¹' {Y ω}))⁻¹ * ∫ x in Y ⁻¹' {Y ω}, gU x ∂P) *
      ((P.real (Y ⁻¹' {Y ω}))⁻¹ * ∫ x in Y ⁻¹' {Y ω}, gW x ∂P)|
  have hF_meas : Measurable F := by
    let ψ : (Fin s → ℝ) → ℝ := fun q ↦
      if q ∈ G then
        |(P.real (Y ⁻¹' {q}))⁻¹ * ∫ x in Y ⁻¹' {q}, gU x * gW x ∂P -
          ((P.real (Y ⁻¹' {q}))⁻¹ * ∫ x in Y ⁻¹' {q}, gU x ∂P) *
          ((P.real (Y ⁻¹' {q}))⁻¹ * ∫ x in Y ⁻¹' {q}, gW x ∂P)|
      else 0
    have hψ : Measurable ψ := by simpa only [ψ] using measurable_finset_ite G _
    have hF_eq : F = ψ ∘ Y := by ext ω; simp [F, ψ, hY_mem ω]
    rw [hF_eq]
    exact hψ.comp hY
  have hF_int : Integrable F P := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 2 (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    have havg_bdd : ∀ {g : Ω → ℝ}, Integrable g P → (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) →
        0 ≤ (P.real (Y ⁻¹' {Y ω}))⁻¹ * ∫ x in Y ⁻¹' {Y ω}, g x ∂P ∧
          (P.real (Y ⁻¹' {Y ω}))⁻¹ * ∫ x in Y ⁻¹' {Y ω}, g x ∂P ≤ 1 := by
      intro g hg_int hg
      by_cases hP0 : P.real (Y ⁻¹' {Y ω}) = 0
      · simp [hP0]
      · have hP_pos : 0 < P.real (Y ⁻¹' {Y ω}) :=
          lt_of_le_of_ne measureReal_nonneg (Ne.symm hP0)
        refine ⟨mul_nonneg (inv_nonneg.mpr hP_pos.le)
            (setIntegral_nonneg (hY (measurableSet_singleton _)) fun x _ ↦ (hg x).1), ?_⟩
        have hle1 : ∫ x in Y ⁻¹' {Y ω}, g x ∂P ≤ ∫ _x in Y ⁻¹' {Y ω}, (1 : ℝ) ∂P :=
          setIntegral_mono_on hg_int.integrableOn
            (integrableOn_const (hs := (measure_lt_top P _).ne))
            (hY (measurableSet_singleton _)) fun x _ ↦ (hg x).2
        calc
          (P.real (Y ⁻¹' {Y ω}))⁻¹ * ∫ x in Y ⁻¹' {Y ω}, g x ∂P
              ≤ (P.real (Y ⁻¹' {Y ω}))⁻¹ * ∫ _x in Y ⁻¹' {Y ω}, (1 : ℝ) ∂P :=
            mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hP_pos.le)
          _ = 1 := by
            simp only [setIntegral_const, smul_eq_mul, mul_one]
            exact inv_mul_cancel₀ hP0
    have h1 := havg_bdd hgUW_int fun x ↦ ⟨mul_nonneg (hgU_bdd x).1 (hgW_bdd x).1,
      (mul_le_mul (hgU_bdd x).2 (hgW_bdd x).2 (hgW_bdd x).1 zero_le_one).trans_eq (one_mul 1)⟩
    have h2 := havg_bdd hgU_int hgU_bdd
    have h3 := havg_bdd hgW_int hgW_bdd
    change |(P.real (Y ⁻¹' {Y ω}))⁻¹ * ∫ x in Y ⁻¹' {Y ω}, gU x * gW x ∂P -
      ((P.real (Y ⁻¹' {Y ω}))⁻¹ * ∫ x in Y ⁻¹' {Y ω}, gU x ∂P) *
      ((P.real (Y ⁻¹' {Y ω}))⁻¹ * ∫ x in Y ⁻¹' {Y ω}, gW x ∂P)| ≤ 2
    rw [abs_le]
    constructor <;> nlinarith
  change ∫ ω, F ω ∂P ≤ (1 / 4 : ℝ) * δU * δW
  rw [← setIntegral_univ, huniv,
    integral_biUnion_finset G (fun q _ ↦ hY (measurableSet_singleton q)) hdisj
      (fun _ _ ↦ hF_int.integrableOn)]
  have hfiber_bound : ∀ q ∈ G,
      ∫ ω in Y ⁻¹' {q}, F ω ∂P ≤ P.real (Y ⁻¹' {q}) * ((1 / 4 : ℝ) * δU * δW) := by
    intro q _
    let E : Set Ω := Y ⁻¹' {q}
    have hE : MeasurableSet E := hY (measurableSet_singleton q)
    have hconst : ∀ ω ∈ E, F ω =
        |(P.real E)⁻¹ * ∫ x in E, gU x * gW x ∂P -
          ((P.real E)⁻¹ * ∫ x in E, gU x ∂P) *
          ((P.real E)⁻¹ * ∫ x in E, gW x ∂P)| := by
      intro ω hω
      dsimp [F, E]
      rw [Set.mem_preimage.mp hω]
    rw [setIntegral_congr_fun hE hconst, setIntegral_const, smul_eq_mul]
    by_cases hPE0 : P.real E = 0
    · rw [show Y ⁻¹' {q} = E from rfl, hPE0]
      simp
    · have hPE_pos : 0 < P.real E := lt_of_le_of_ne measureReal_nonneg (Ne.symm hPE0)
      have hoscU : ∀ ω ∈ E, ∀ ω' ∈ E, |gU ω - gU ω'| ≤ δU := by
        intro ω hω ω' hω'
        have hYq : dyadicQuantizeVec d (V ω) = dyadicQuantizeVec d (V ω') :=
          (Set.mem_preimage.mp hω).trans (Set.mem_preimage.mp hω').symm
        calc
          |gU ω - gU ω'| ≤ (1 / 2 : ℝ) *
              MeasureTheory.tvDist (condDistrib U V P (V ω)) (condDistrib U V P (V ω')) :=
            abs_measureReal_sub_le_half_tvDist _ _ hA
          _ ≤ LU * ‖WithLp.toLp 2 (V ω) - WithLp.toLp 2 (V ω')‖ ^ α :=
            hHolderU (V ω) (V ω') (fun j _ ↦ hV_mem ω j) (fun j _ ↦ hV_mem ω' j)
          _ ≤ LU * δ := by
            gcongr
            exact Real.rpow_le_rpow (norm_nonneg _)
              (norm_toLp_sub_le_of_dyadicQuantizeVec_eq hYq) hα₀.le
      have hoscW : ∀ ω ∈ E, ∀ ω' ∈ E, |gW ω - gW ω'| ≤ δW := by
        intro ω hω ω' hω'
        have hYq : dyadicQuantizeVec d (V ω) = dyadicQuantizeVec d (V ω') :=
          (Set.mem_preimage.mp hω).trans (Set.mem_preimage.mp hω').symm
        calc
          |gW ω - gW ω'| ≤ (1 / 2 : ℝ) *
              MeasureTheory.tvDist (condDistrib W V P (V ω)) (condDistrib W V P (V ω')) :=
            abs_measureReal_sub_le_half_tvDist _ _ hC
          _ ≤ LW * ‖WithLp.toLp 2 (V ω) - WithLp.toLp 2 (V ω')‖ ^ α :=
            hHolderW (V ω) (V ω') (fun j _ ↦ hV_mem ω j) (fun j _ ↦ hV_mem ω' j)
          _ ≤ LW * δ := by
            gcongr
            exact Real.rpow_le_rpow (norm_nonneg _)
              (norm_toLp_sub_le_of_dyadicQuantizeVec_eq hYq) hα₀.le
      have hgruss := gruss_cell_covariance_bound (P := P) hE hgU_meas hgW_meas
        hgU_bdd hgW_bdd hδU_nonneg hδW_nonneg hoscU hoscW
      have hpull_pe : P.real E *
          |(P.real E)⁻¹ * ∫ x in E, gU x * gW x ∂P -
            ((P.real E)⁻¹ * ∫ x in E, gU x ∂P) *
            ((P.real E)⁻¹ * ∫ x in E, gW x ∂P)| =
          |∫ x in E, gU x * gW x ∂P -
            P.real E * (((P.real E)⁻¹ * ∫ x in E, gU x ∂P) *
              ((P.real E)⁻¹ * ∫ x in E, gW x ∂P))| := by
        rw [← abs_of_pos hPE_pos, ← abs_mul]
        congr 1
        rw [abs_of_pos hPE_pos, mul_sub, ← mul_assoc, mul_inv_cancel₀ hPE0, one_mul]
      rw [hpull_pe]
      exact hgruss
  calc
    ∑ q ∈ G, ∫ ω in Y ⁻¹' {q}, F ω ∂P
        ≤ ∑ q ∈ G, P.real (Y ⁻¹' {q}) * ((1 / 4 : ℝ) * δU * δW) :=
      Finset.sum_le_sum hfiber_bound
    _ = (∑ q ∈ G, P.real (Y ⁻¹' {q})) * ((1 / 4 : ℝ) * δU * δW) :=
      (Finset.sum_mul G _ _).symm
    _ = P.real (⋃ q ∈ G, Y ⁻¹' {q}) * ((1 / 4 : ℝ) * δU * δW) := by
      rw [measureReal_biUnion_finset hdisj (fun q _ ↦ hY (measurableSet_singleton q))]
    _ = (1 / 4 : ℝ) * δU * δW := by
      rw [← huniv, probReal_univ, one_mul]

/-- **Theorem 3.1(b), asymptotic limit**: under the Hölder regularity
assumptions of `dyadicCondIndepDiscrepancy_le`, $\Delta_d \to 0$ as $d \to \infty$. -/
theorem tendsto_dyadicCondIndepDiscrepancy {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r s t : ℕ}
    {U : Ω → Fin r → ℝ} {V : Ω → Fin s → ℝ} {W : Ω → Fin t → ℝ}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (hCI : SubsigmaCondIndep (MeasurableSpace.comap V inferInstance)
      (MeasurableSpace.comap U inferInstance)
      (MeasurableSpace.comap W inferInstance) P)
    (hU_mem : ∀ ω j, U ω j ∈ Set.Icc (-1 : ℝ) 1)
    (hV_mem : ∀ ω j, V ω j ∈ Set.Icc (-1 : ℝ) 1)
    (hW_mem : ∀ ω j, W ω j ∈ Set.Icc (-1 : ℝ) 1)
    {α LU LW : ℝ} (hα₀ : 0 < α) (hLU : 0 ≤ LU) (hLW : 0 ≤ LW)
    (hHolderU : ∀ v v' : Fin s → ℝ,
      v ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1) →
      v' ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1) →
      (1 / 2 : ℝ) * MeasureTheory.tvDist (condDistrib U V P v) (condDistrib U V P v') ≤
        LU * ‖WithLp.toLp 2 v - WithLp.toLp 2 v'‖ ^ α)
    (hHolderW : ∀ v v' : Fin s → ℝ,
      v ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1) →
      v' ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1) →
      (1 / 2 : ℝ) * MeasureTheory.tvDist (condDistrib W V P v) (condDistrib W V P v') ≤
        LW * ‖WithLp.toLp 2 v - WithLp.toLp 2 v'‖ ^ α) :
    Tendsto (dyadicCondIndepDiscrepancy P U V W) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun d ↦ dyadicCondIndepDiscrepancy_nonneg U V W d)
    (by
      filter_upwards [eventually_ge_atTop 1] with d hd
      exact dyadicCondIndepDiscrepancy_le hU hV hW hCI hU_mem hV_mem hW_mem
        hα₀ hLU hLW hHolderU hHolderW hd)
  let q : ℝ := (2 : ℝ) ^ (-2 * α)
  have hq_nonneg : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq_lt_one : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hpow_eq : (fun d : ℕ ↦ (2 : ℝ) ^ (2 * α * (1 - (d : ℝ)) - 2)) =
      fun d : ℕ ↦ (2 : ℝ) ^ (2 * α - 2) * q ^ d := by
    ext d
    have hexp : 2 * α * (1 - (d : ℝ)) - 2 = (2 * α - 2) + (-2 * α) * (d : ℝ) := by ring
    rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  simp_rw [congr_fun hpow_eq]
  have hq_zero : Tendsto (fun d : ℕ ↦ q ^ d) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one
  simpa [mul_assoc] using (hq_zero.const_mul ((2 : ℝ) ^ (2 * α - 2))).const_mul
    (LU * LW * (s : ℝ) ^ α)

end Papers.arxiv_2603_24763
