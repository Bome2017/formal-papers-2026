module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. M. Emmerich, Mahboubeh
   Nezhadmoghaddam, Jesús Guillermo Falcón Cardona, "Exact Uniform L1 Spacing for
   Solow-Polasky Diversity on Lines and Ordered Pareto Fronts", arXiv:2605.21922,
   https://arxiv.org/abs/2605.21922v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.MetricMagnitude.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Rat

/-!
# Uniqueness of the Exponential Kernel from Adjacent-Gap Additivity

Formalization of Section 2.2 (`sec:exponential-kernel-uniqueness`), Proposition 1
(`prop:converse-exponential-kernel`), and Appendix B (`app:converse-details`) of Emmerich,
Nezhadmoghaddam, and Falcón Cardona (*Exact Uniform L1 Spacing for Solow--Polasky Diversity on
Lines and Ordered Pareto Fronts*, `arXiv:2605.21922v1`).

All results are proved under standard Lean axioms on canonical `Matrix` and `Finset ℝ` carriers
from `PaperLib.Geometry.MetricMagnitude.Basic`.

## Main declarations

* `Papers.arxiv_2605_21922.kernelSimilarityMatrix`,
  `Papers.arxiv_2605_21922.kernelDiversity`,
  `Papers.arxiv_2605_21922.excessKernelDiversity`: pairwise kernel similarity matrix
  $(Z_K(S))_{x,y} = K(|x - y|)$, Solow--Polasky diversity $D_K(S)$, and baseline-corrected
  excess diversity $E_K(S) = D_K(S) - 1$.
* `Papers.arxiv_2605_21922.baseline_correction_forced`: proof that $b \downarrow 0$ in the
  three-point gap identity forces the singleton baseline subtraction $c = 1$.
* `Papers.arxiv_2605_21922.kernelDiversity_pair`,
  `Papers.arxiv_2605_21922.excessKernelDiversity_pair`: closed-form two-point diversity
  $D_K(\{0, t\}) = 2 / (1 + K(t))$ and excess diversity $E_K(\{0, t\}) = (1 - K(t)) / (1 + K(t))$
  (Appendix B, Step 1).
* `Papers.arxiv_2605_21922.excessKernelDiversity_triple`,
  `Papers.arxiv_2605_21922.kernel_multiplicative_of_threePoint_additivity`: explicit three-point
  excess diversity formula and deduction of $K(a + b) = K(a) K(b)$ via branch elimination under
  monotonicity (Appendix B, Step 2).
* `Papers.arxiv_2605_21922.continuous_cauchy_nonneg`: linear characterization $f(t) = t f(1)$ of
  continuous additive functions on $[0, \infty)$ (Appendix B, Step 3).
* `Papers.arxiv_2605_21922.converse_exponential_kernel`,
  `Papers.arxiv_2605_21922.excessKernelDiversity_exp_threePoint_add`: Proposition 1, proving
  that adjacent-gap additivity forces $K(t) = e^{-\beta t}$ with unique rate
  $\beta = -\log K(1) > 0$, together with verification that every exponential kernel ($\beta > 0$)
  satisfies three-point excess diversity additivity.
-/

public section

namespace Papers.arxiv_2605_21922

open Matrix

/-! ### Kernel similarity matrix, diversity, and baseline-corrected excess diversity -/

/-- The pairwise kernel similarity matrix `(Z_K(S))_{x,y} = K(|x - y|)` for a kernel `K : ℝ → ℝ`
and a finite subset `S : Finset ℝ`. -/
@[expose] def kernelSimilarityMatrix (K : ℝ → ℝ) (S : Finset ℝ) : Matrix ↥S ↥S ℝ :=
  Matrix.of fun x y ↦ K |x.1 - y.1|

lemma kernelSimilarityMatrix_def (K : ℝ → ℝ) (S : Finset ℝ) :
    kernelSimilarityMatrix K S = Matrix.of fun x y ↦ K |x.1 - y.1| := rfl

@[simp] lemma kernelSimilarityMatrix_apply (K : ℝ → ℝ) (S : Finset ℝ) (x y : ↥S) :
    kernelSimilarityMatrix K S x y = K |x.1 - y.1| := rfl

/-- The kernel similarity matrix `Z_K(S)` is symmetric for every kernel `K` and finite set `S`. -/
theorem kernelSimilarityMatrix_isSymm (K : ℝ → ℝ) (S : Finset ℝ) :
    (kernelSimilarityMatrix K S).IsSymm := by
  ext x y
  simp [abs_sub_comm]

/-- Solow--Polasky kernel diversity `D_K(S)`, defined as the matrix magnitude of `Z_K(S)`. -/
@[expose] noncomputable def kernelDiversity (K : ℝ → ℝ) (S : Finset ℝ) : ℝ :=
  (kernelSimilarityMatrix K S).magnitude

lemma kernelDiversity_def (K : ℝ → ℝ) (S : Finset ℝ) :
    kernelDiversity K S = (kernelSimilarityMatrix K S).magnitude := rfl

/-- Baseline-corrected excess kernel diversity `E_K(S) := D_K(S) - 1`. -/
@[expose] noncomputable def excessKernelDiversity (K : ℝ → ℝ) (S : Finset ℝ) : ℝ :=
  kernelDiversity K S - 1

lemma excessKernelDiversity_def (K : ℝ → ℝ) (S : Finset ℝ) :
    excessKernelDiversity K S = kernelDiversity K S - 1 := rfl

/-- Whenever `Z_K(S)` is nonsingular, `D_K(S) = 𝟏ᵀ Z_K(S)⁻¹ 𝟏` equals the sum of all entries of
`Z_K(S)⁻¹`. -/
theorem kernelDiversity_eq_sum_inv_of_isUnit {K : ℝ → ℝ} {S : Finset ℝ}
    (hS : IsUnit (kernelSimilarityMatrix K S)) :
    kernelDiversity K S = ∑ x : ↥S, ∑ y : ↥S, (kernelSimilarityMatrix K S)⁻¹ x y :=
  Matrix.magnitude_eq_sum_inv_of_isUnit hS

/-- For any kernel normalized by `K 0 = 1`, the singleton diversity is `D_K({x}) = 1`. -/
theorem kernelDiversity_singleton {K : ℝ → ℝ} (hK0 : K 0 = 1) (x : ℝ) :
    kernelDiversity K {x} = 1 := by
  have hw : (kernelSimilarityMatrix K {x}).IsWeighting (fun _ ↦ 1) := by
    rw [Matrix.isWeighting_iff_sum]
    intro a
    have hsub : ∀ b : ↥({x} : Finset ℝ), b = a := fun b ↦
      Subtype.ext ((Finset.mem_singleton.mp b.2).trans (Finset.mem_singleton.mp a.2).symm)
    rw [Fintype.sum_eq_single a (fun b hb ↦ absurd (hsub b) hb)]
    simp [hK0]
  rw [kernelDiversity_def, (kernelSimilarityMatrix_isSymm K {x}).magnitude_eq_sum hw]
  simp

/-- For any kernel normalized by `K 0 = 1`, the singleton excess diversity is `E_K({x}) = 0`. -/
theorem excessKernelDiversity_singleton {K : ℝ → ℝ} (hK0 : K 0 = 1) (x : ℝ) :
    excessKernelDiversity K {x} = 0 := by
  rw [excessKernelDiversity_def, kernelDiversity_singleton hK0 x, sub_self]

/-! ### Appendix B, Step 1: Two-point diversity and excess diversity -/

private lemma sum_pair_sub {x y : ℝ} (hxy : x ≠ y) (f : ↥({x, y} : Finset ℝ) → ℝ) :
    ∑ b : ↥({x, y} : Finset ℝ), f b = f ⟨x, by simp⟩ + f ⟨y, by simp⟩ := by
  have huniv : (Finset.univ : Finset ↥({x, y} : Finset ℝ)) =
      {⟨x, by simp⟩, ⟨y, by simp⟩} := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact (Finset.mem_insert.mp z.2).imp Subtype.ext
      (fun h ↦ Subtype.ext (Finset.mem_singleton.mp h))
  change ∑ b ∈ (Finset.univ : Finset ↥({x, y} : Finset ℝ)), f b = _
  rw [huniv, Finset.sum_pair (fun h ↦ hxy (congrArg Subtype.val h))]

/-- Closed-form two-point diversity `D_K({0, t}) = 2 / (1 + K(t))` (Appendix B, Step 1). -/
theorem kernelDiversity_pair {K : ℝ → ℝ} (hK0 : K 0 = 1) {t : ℝ} (ht : 0 < t)
    (hKt : 0 < K t) :
    kernelDiversity K {0, t} = 2 / (1 + K t) := by
  have h0t : (0 : ℝ) ≠ t := ht.ne
  have hden : 1 + K t ≠ 0 := by positivity
  let w : ↥({0, t} : Finset ℝ) → ℝ := fun _ ↦ (1 + K t)⁻¹
  have hw : (kernelSimilarityMatrix K {0, t}).IsWeighting w := by
    rw [Matrix.isWeighting_iff_sum]
    intro a
    rw [sum_pair_sub h0t]
    rcases Finset.mem_insert.mp a.2 with ha0 | hat
    · obtain rfl : a = ⟨0, by simp⟩ := Subtype.ext ha0
      simp only [kernelSimilarityMatrix_apply, sub_self, abs_zero, hK0, zero_sub, abs_neg,
        abs_of_pos ht, w]
      field_simp [hden]
    · obtain rfl : a = ⟨t, by simp⟩ := Subtype.ext (Finset.mem_singleton.mp hat)
      simp only [kernelSimilarityMatrix_apply, sub_zero, abs_of_pos ht, sub_self, abs_zero,
        hK0, w]
      field_simp [hden]
      ring
  rw [kernelDiversity_def, (kernelSimilarityMatrix_isSymm K {0, t}).magnitude_eq_sum hw,
    sum_pair_sub h0t]
  dsimp [w]
  ring

/-- Closed-form two-point excess diversity `E_K({0, t}) = (1 - K(t)) / (1 + K(t))`
(Appendix B, Step 1). -/
theorem excessKernelDiversity_pair {K : ℝ → ℝ} (hK0 : K 0 = 1) {t : ℝ} (ht : 0 < t)
    (hKt : 0 < K t) :
    excessKernelDiversity K {0, t} = (1 - K t) / (1 + K t) := by
  have hden : 1 + K t ≠ 0 := by positivity
  rw [excessKernelDiversity_def, kernelDiversity_pair hK0 ht hKt]
  field_simp [hden]
  ring

/-- **Baseline correction forced**: if `K(0) = 1`, `K` is continuous at `0` with `0 < K(t) < 1`
for `t > 0`, and `D_K({0, a, a + b}) = D_K({0, a}) + D_K({0, b}) - c` holds for `b > 0` with
`D_K({0, a, a + b}) → D_K({0, a})` as `b ↓ 0`, then necessarily `c = 1`. -/
theorem baseline_correction_forced {K : ℝ → ℝ} (hK0 : K 0 = 1) (hK_cont : ContinuousAt K 0)
    (hK_pos : ∀ t : ℝ, 0 < t → 0 < K t ∧ K t < 1) {a c : ℝ}
    (hlim : Filter.Tendsto (fun b ↦ kernelDiversity K {0, a, a + b})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (kernelDiversity K {0, a})))
    (hadd : ∀ b : ℝ, 0 < b →
      kernelDiversity K {0, a, a + b} =
        kernelDiversity K {0, a} + kernelDiversity K {0, b} - c) :
    c = 1 := by
  have hK_tend : Filter.Tendsto K (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    rw [← hK0]
    exact hK_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hdiv_tend : Filter.Tendsto (fun b ↦ 2 / (1 + K b))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h1 : Filter.Tendsto (fun b ↦ 2 / (1 + K b))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / (1 + 1))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add hK_tend) (by norm_num)
    rwa [show (2 : ℝ) / (1 + 1) = 1 by norm_num] at h1
  have hpair_tend : Filter.Tendsto (fun b ↦ kernelDiversity K {0, b})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    refine hdiv_tend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact (kernelDiversity_pair hK0 hb (hK_pos b hb).1).symm
  have hrhs_tend : Filter.Tendsto
      (fun b ↦ kernelDiversity K {0, a} + kernelDiversity K {0, b} - c)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (kernelDiversity K {0, a} + 1 - c)) :=
    (tendsto_const_nhds.add hpair_tend).sub tendsto_const_nhds
  have hlhs_eq : Filter.Tendsto (fun b ↦ kernelDiversity K {0, a, a + b})
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (kernelDiversity K {0, a} + 1 - c)) := by
    refine hrhs_tend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact (hadd b hb).symm
  have heq := tendsto_nhds_unique hlim hlhs_eq
  linarith

/-! ### Appendix B, Step 2: Three-point excess diversity and multiplicativity -/

private lemma sum_triple_sub {x y z : ℝ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (f : ↥({x, y, z} : Finset ℝ) → ℝ) :
    ∑ b : ↥({x, y, z} : Finset ℝ), f b =
      f ⟨x, by simp⟩ + f ⟨y, by simp⟩ + f ⟨z, by simp⟩ := by
  have h_not_mem_yz : (⟨x, by simp⟩ : ↥({x, y, z} : Finset ℝ)) ∉
      ({⟨y, by simp⟩, ⟨z, by simp⟩} : Finset ↥({x, y, z} : Finset ℝ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, not_or]
    exact ⟨hxy, hxz⟩
  have huniv : (Finset.univ : Finset ↥({x, y, z} : Finset ℝ)) =
      insert ⟨x, by simp⟩ {⟨y, by simp⟩, ⟨z, by simp⟩} := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Finset.mem_insert.mp w.2 with h1 | h2
    · exact Or.inl (Subtype.ext h1)
    · rcases Finset.mem_insert.mp h2 with h2' | h3
      · exact Or.inr (Or.inl (Subtype.ext h2'))
      · exact Or.inr (Or.inr (Subtype.ext (Finset.mem_singleton.mp h3)))
  change ∑ b ∈ (Finset.univ : Finset ↥({x, y, z} : Finset ℝ)), f b = _
  rw [huniv, Finset.sum_insert h_not_mem_yz,
    Finset.sum_pair (fun h ↦ hyz (congrArg Subtype.val h))]
  ring

private lemma mulVec_eq_zero_of_isUnit {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : IsUnit A) {x : α → ℝ} (hx : A *ᵥ x = 0) : x = 0 := by
  have h1 : (A⁻¹ * A) *ᵥ x = 0 := by rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  rwa [Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.one_mulVec] at h1

private lemma det_triple_ne_zero_of_isUnit {K : ℝ → ℝ} (hK0 : K 0 = 1) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu : IsUnit (kernelSimilarityMatrix K {0, a, a + b})) :
    1 + 2 * K a * K b * K (a + b) - K a ^ 2 - K b ^ 2 - K (a + b) ^ 2 ≠ 0 := by
  intro hΔ
  have h0a : (0 : ℝ) ≠ a := ha.ne
  have h0ab : (0 : ℝ) ≠ a + b := by linarith
  have haab : a ≠ a + b := by linarith
  have ha0 : a ≠ 0 := Ne.symm h0a
  have hab0 : a + b ≠ 0 := Ne.symm h0ab
  have haba : a + b ≠ a := Ne.symm haab
  have hab_pos : 0 < a + b := by linarith
  set u := K a
  set v := K b
  set w := K (a + b)
  let c : ↥({0, a, a + b} : Finset ℝ) → ℝ := fun z ↦
    if z.1 = 0 then 1 - v ^ 2
    else if z.1 = a then v * w - u
    else u * v - w
  have hc : (kernelSimilarityMatrix K {0, a, a + b}) *ᵥ c = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [sum_triple_sub h0a h0ab haab]
    rcases Finset.mem_insert.mp i.2 with hi0 | hi'
    · obtain rfl : i = ⟨0, by simp⟩ := Subtype.ext hi0
      simp only [kernelSimilarityMatrix_apply, sub_self, abs_zero, hK0, zero_sub, abs_neg,
        abs_of_pos ha, abs_of_pos hab_pos, c, ↓reduceIte, ha0, hab0, haba]
      change (1 * (1 - v ^ 2) + u * (v * w - u)) + w * (u * v - w) = 0
      linarith
    · rcases Finset.mem_insert.mp hi' with hia | hiab
      · obtain rfl : i = ⟨a, by simp⟩ := Subtype.ext hia
        have hab_sub : |a - (a + b)| = b := by
          rw [show a - (a + b) = -b by ring, abs_neg, abs_of_pos hb]
        simp only [kernelSimilarityMatrix_apply, sub_zero, abs_of_pos ha, sub_self, abs_zero,
          hK0, hab_sub, c, ↓reduceIte, ha0, hab0, haba]
        change (u * (1 - v ^ 2) + 1 * (v * w - u)) + v * (u * v - w) = 0
        ring
      · obtain rfl : i = ⟨a + b, by simp⟩ := Subtype.ext (Finset.mem_singleton.mp hiab)
        have hba_sub : |(a + b) - a| = b := by
          rw [show (a + b) - a = b by ring, abs_of_pos hb]
        simp only [kernelSimilarityMatrix_apply, sub_zero, abs_of_pos hab_pos,
          hba_sub, sub_self, abs_zero, hK0, c, ↓reduceIte, ha0, hab0, haba]
        change (w * (1 - v ^ 2) + v * (v * w - u)) + 1 * (u * v - w) = 0
        ring
  have hc0 := mulVec_eq_zero_of_isUnit hu hc
  have hv1 : 1 - v ^ 2 = 0 := by
    have := congrFun hc0 ⟨0, by simp⟩
    simpa [c] using this
  have hw_uv : u * v - w = 0 := by
    have := congrFun hc0 ⟨a + b, by simp⟩
    simpa [c, hab0, haba] using this
  let x' : ↥({0, a, a + b} : Finset ℝ) → ℝ := fun z ↦
    if z.1 = 0 then 0 else if z.1 = a then 1 else -v
  have hx' : (kernelSimilarityMatrix K {0, a, a + b}) *ᵥ x' = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [sum_triple_sub h0a h0ab haab]
    rcases Finset.mem_insert.mp i.2 with hi0 | hi'
    · obtain rfl : i = ⟨0, by simp⟩ := Subtype.ext hi0
      simp only [kernelSimilarityMatrix_apply, sub_self, abs_zero, hK0, zero_sub, abs_neg,
        abs_of_pos ha, abs_of_pos hab_pos, x', ↓reduceIte, ha0, hab0, haba]
      change (1 * 0 + u * 1) + w * -v = 0
      linear_combination u * hv1 + v * hw_uv
    · rcases Finset.mem_insert.mp hi' with hia | hiab
      · obtain rfl : i = ⟨a, by simp⟩ := Subtype.ext hia
        have hab_sub : |a - (a + b)| = b := by
          rw [show a - (a + b) = -b by ring, abs_neg, abs_of_pos hb]
        simp only [kernelSimilarityMatrix_apply, sub_zero, abs_of_pos ha, sub_self, abs_zero,
          hK0, hab_sub, x', ↓reduceIte, ha0, hab0, haba]
        change (u * 0 + 1 * 1) + v * -v = 0
        linarith
      · obtain rfl : i = ⟨a + b, by simp⟩ := Subtype.ext (Finset.mem_singleton.mp hiab)
        have hba_sub : |(a + b) - a| = b := by
          rw [show (a + b) - a = b by ring, abs_of_pos hb]
        simp only [kernelSimilarityMatrix_apply, sub_zero, abs_of_pos hab_pos,
          hba_sub, sub_self, abs_zero, hK0, x', ↓reduceIte, ha0, hab0, haba]
        change (w * 0 + v * 1) + 1 * -v = 0
        ring
  have hx'0 := mulVec_eq_zero_of_isUnit hu hx'
  have h10 : (1 : ℝ) = 0 := by
    have := congrFun hx'0 ⟨a, by simp⟩
    simp [x', ha0] at this
  norm_num at h10

/-- Closed-form three-point excess diversity formula when `Δ = det Z_K({0, a, a + b}) ≠ 0`
(Appendix B, Step 2). -/
theorem excessKernelDiversity_triple_of_det_ne_zero {K : ℝ → ℝ} (hK0 : K 0 = 1) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hΔ : 1 + 2 * K a * K b * K (a + b) - K a ^ 2 - K b ^ 2 - K (a + b) ^ 2 ≠ 0) :
    excessKernelDiversity K {0, a, a + b} =
      2 * (1 - K a) * (1 - K b) * (1 - K (a + b)) /
        (1 + 2 * K a * K b * K (a + b) - K a ^ 2 - K b ^ 2 - K (a + b) ^ 2) := by
  have h0a : (0 : ℝ) ≠ a := ha.ne
  have h0ab : (0 : ℝ) ≠ a + b := by linarith
  have haab : a ≠ a + b := by linarith
  have ha0 : a ≠ 0 := Ne.symm h0a
  have hab0 : a + b ≠ 0 := Ne.symm h0ab
  have haba : a + b ≠ a := Ne.symm haab
  have hab_pos : 0 < a + b := by linarith
  set u := K a
  set v := K b
  set w := K (a + b)
  set Δ := 1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2
  let y : ↥({0, a, a + b} : Finset ℝ) → ℝ := fun z ↦
    if z.1 = 0 then (1 - v) * (1 + v - u - w)
    else if z.1 = a then (1 - w) * (1 + w - u - v)
    else (1 - u) * (1 + u - v - w)
  let wt : ↥({0, a, a + b} : Finset ℝ) → ℝ := fun z ↦ y z / Δ
  have hwt : (kernelSimilarityMatrix K {0, a, a + b}).IsWeighting wt := by
    rw [Matrix.isWeighting_iff_sum]
    intro i
    rw [sum_triple_sub h0a h0ab haab]
    rcases Finset.mem_insert.mp i.2 with hi0 | hi'
    · obtain rfl : i = ⟨0, by simp⟩ := Subtype.ext hi0
      simp only [kernelSimilarityMatrix_apply, sub_self, abs_zero, hK0, zero_sub, abs_neg,
        abs_of_pos ha, abs_of_pos hab_pos, wt, y, ↓reduceIte, ha0, hab0, haba]
      change (1 * ((1 - v) * (1 + v - u - w) / Δ) + u * ((1 - w) * (1 + w - u - v) / Δ)) +
        w * ((1 - u) * (1 + u - v - w) / Δ) = 1
      field_simp [hΔ]
      dsimp [Δ]
      ring
    · rcases Finset.mem_insert.mp hi' with hia | hiab
      · obtain rfl : i = ⟨a, by simp⟩ := Subtype.ext hia
        have hab_sub : |a - (a + b)| = b := by
          rw [show a - (a + b) = -b by ring, abs_neg, abs_of_pos hb]
        simp only [kernelSimilarityMatrix_apply, sub_zero, abs_of_pos ha, sub_self, abs_zero,
          hK0, hab_sub, wt, y, ↓reduceIte, ha0, hab0, haba]
        change (u * ((1 - v) * (1 + v - u - w) / Δ) + 1 * ((1 - w) * (1 + w - u - v) / Δ)) +
          v * ((1 - u) * (1 + u - v - w) / Δ) = 1
        field_simp [hΔ]
        dsimp [Δ]
        ring
      · obtain rfl : i = ⟨a + b, by simp⟩ := Subtype.ext (Finset.mem_singleton.mp hiab)
        have hba_sub : |(a + b) - a| = b := by
          rw [show (a + b) - a = b by ring, abs_of_pos hb]
        simp only [kernelSimilarityMatrix_apply, sub_zero, abs_of_pos hab_pos,
          hba_sub, sub_self, abs_zero, hK0, wt, y, ↓reduceIte, ha0, hab0, haba]
        change (w * ((1 - v) * (1 + v - u - w) / Δ) + v * ((1 - w) * (1 + w - u - v) / Δ)) +
          1 * ((1 - u) * (1 + u - v - w) / Δ) = 1
        field_simp [hΔ]
        dsimp [Δ]
        ring
  rw [excessKernelDiversity_def, kernelDiversity_def,
    (kernelSimilarityMatrix_isSymm K {0, a, a + b}).magnitude_eq_sum hwt,
    sum_triple_sub h0a h0ab haab]
  simp only [wt, y, ↓reduceIte, ha0, hab0, haba]
  change ((1 - v) * (1 + v - u - w) / Δ + (1 - w) * (1 + w - u - v) / Δ +
    (1 - u) * (1 + u - v - w) / Δ) - 1 = 2 * (1 - u) * (1 - v) * (1 - w) / Δ
  field_simp [hΔ]
  dsimp [Δ]
  ring

/-- Closed-form three-point excess diversity formula when `Z_K({0, a, a + b})` is invertible
(Appendix B, Step 2). -/
theorem excessKernelDiversity_triple {K : ℝ → ℝ} (hK0 : K 0 = 1) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu : IsUnit (kernelSimilarityMatrix K {0, a, a + b})) :
    excessKernelDiversity K {0, a, a + b} =
      2 * (1 - K a) * (1 - K b) * (1 - K (a + b)) /
        (1 + 2 * K a * K b * K (a + b) - K a ^ 2 - K b ^ 2 - K (a + b) ^ 2) :=
  excessKernelDiversity_triple_of_det_ne_zero hK0 ha hb
    (det_triple_ne_zero_of_isUnit hK0 ha hb hu)

private lemma impossible_second_branch {u v w : ℝ} (hv_pos : 0 < v) (hvu : v ≤ u)
    (hu_lt : u < 1) (hwv : w ≤ v)
    (hbranch : u ^ 2 - u * v * w - u * v + v ^ 2 + w - 1 = 0) : False := by
  have huv_lt : u * v < 1 := by nlinarith
  have hprod : (w - v) * (1 - u * v) = (1 - u) * (u + 1 - v - v ^ 2) := by
    linear_combination hbranch
  have hpos1 : 0 < 1 - u := by linarith
  have hpos2 : 0 < u + 1 - v - v ^ 2 := by nlinarith
  have hrhs_pos : 0 < (1 - u) * (u + 1 - v - v ^ 2) := mul_pos hpos1 hpos2
  have hlhs_nonpos : (w - v) * (1 - u * v) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

/-- Three-point excess diversity additivity together with monotonicity forces the kernel
multiplicative identity `K(a + b) = K(a) * K(b)` for all `a, b ≥ 0` (Appendix B, Step 2). -/
theorem kernel_multiplicative_of_threePoint_additivity {K : ℝ → ℝ}
    (hK0 : K 0 = 1)
    (hK_anti : AntitoneOn K (Set.Ici 0))
    (hK_pos : ∀ t : ℝ, 0 < t → 0 < K t ∧ K t < 1)
    (hK_unit : ∀ a b : ℝ, 0 < a → 0 < b → IsUnit (kernelSimilarityMatrix K {0, a, a + b}))
    (hK_add : ∀ a b : ℝ, 0 < a → 0 < b →
      excessKernelDiversity K {0, a, a + b} =
        excessKernelDiversity K {0, a} + excessKernelDiversity K {0, b}) :
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → K (a + b) = K a * K b := by
  have hpos_pair : ∀ a b : ℝ, 0 < a → 0 < b → K (a + b) = K a * K b := by
    intro a b ha hb
    set u := K a
    set v := K b
    set w := K (a + b)
    set Δ := 1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2
    have hu_bounds := hK_pos a ha
    have hv_bounds := hK_pos b hb
    have hΔ : Δ ≠ 0 := det_triple_ne_zero_of_isUnit hK0 ha hb (hK_unit a b ha hb)
    have h1u : 1 + u ≠ 0 := by linarith [hu_bounds.1]
    have h1v : 1 + v ≠ 0 := by linarith [hv_bounds.1]
    have heq := hK_add a b ha hb
    rw [excessKernelDiversity_triple hK0 ha hb (hK_unit a b ha hb),
      excessKernelDiversity_pair hK0 ha hu_bounds.1,
      excessKernelDiversity_pair hK0 hb hv_bounds.1] at heq
    change 2 * (1 - u) * (1 - v) * (1 - w) / Δ = (1 - u) / (1 + u) + (1 - v) / (1 + v) at heq
    have hcross : 2 * (1 - u) * (1 - v) * (1 - w) * (1 + u) * (1 + v) =
        ((1 - u) * (1 + v) + (1 - v) * (1 + u)) * Δ := by
      field_simp [hΔ, h1u, h1v] at heq
      linarith
    have hfac : (u * v - w) * (u ^ 2 - u * v * w - u * v + v ^ 2 + w - 1) = 0 := by
      have hid : 2 * (1 - u) * (1 - v) * (1 - w) * (1 + u) * (1 + v) -
          ((1 - u) * (1 + v) + (1 - v) * (1 + u)) * Δ =
          -2 * ((u * v - w) * (u ^ 2 - u * v * w - u * v + v ^ 2 + w - 1)) := by
        dsimp [Δ]
        ring
      linarith
    rcases mul_eq_zero.mp hfac with hmul | hbranch
    · linarith
    · exfalso
      rcases le_total v u with hvu | huv
      · have hwv : w ≤ v :=
          hK_anti (show (0 : ℝ) ≤ b by linarith) (show (0 : ℝ) ≤ a + b by linarith)
            (by linarith)
        exact impossible_second_branch hv_bounds.1 hvu hu_bounds.2 hwv hbranch
      · have hwu : w ≤ u :=
          hK_anti (show (0 : ℝ) ≤ a by linarith) (show (0 : ℝ) ≤ a + b by linarith)
            (by linarith)
        have hbranch' : v ^ 2 - v * u * w - v * u + u ^ 2 + w - 1 = 0 := by
          linear_combination hbranch
        exact impossible_second_branch hu_bounds.1 huv hv_bounds.2 hwu hbranch'
  intro a b ha hb
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [hK0]
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · simp [hK0]
    · exact hpos_pair a b ha' hb'

/-! ### Appendix B, Step 3: Continuous Cauchy equation on `[0, ∞)` -/

private lemma mem_closure_nonneg_rat {t : ℝ} (ht : 0 ≤ t) :
    t ∈ closure {x : ℝ | ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = x} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact ⟨0, ⟨0, le_rfl, Rat.cast_zero⟩, by simpa using hε⟩
  · set δ := min (t / 2) (ε / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    obtain ⟨q, hq_lt, hq_gt⟩ := exists_rat_btwn (sub_lt_self t hδ)
    have hq_nonneg : (0 : ℚ) ≤ q := by
      have : (0 : ℝ) ≤ (q : ℝ) := by
        have : δ ≤ t / 2 := min_le_left _ _
        linarith
      exact Rat.cast_nonneg.mp this
    refine ⟨(q : ℝ), ⟨q, hq_nonneg, rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq_gt)]
    have : δ ≤ ε / 2 := min_le_right _ _
    linarith

/-- **Continuous Cauchy equation on `[0, ∞)`** (Appendix B, Step 3): every function `f : ℝ → ℝ`
continuous and additive on `[0, ∞)` satisfies `f(t) = t * f(1)` for all `t ≥ 0`. -/
theorem continuous_cauchy_nonneg {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → f (a + b) = f a + f b) :
    ∀ t : ℝ, 0 ≤ t → f t = t * f 1 := by
  have h0 : f 0 = 0 := by
    have := hf_add 0 0 le_rfl le_rfl
    rw [add_zero] at this
    linarith
  have hnat_mul : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → f (n * t) = n * f t := by
    intro n
    induction n with
    | zero =>
      intro t _
      simp [h0]
    | succ n ih =>
      intro t ht
      push_cast
      rw [add_mul, one_mul, hf_add _ _ (by positivity) ht, ih t ht]
      ring
  have hnat : ∀ n : ℕ, f n = n * f 1 := fun n ↦ by
    simpa using hnat_mul n 1 zero_le_one
  have hrat : ∀ q : ℚ, 0 ≤ q → f (q : ℝ) = (q : ℝ) * f 1 := by
    intro q hq
    have hnum_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hq
    have hden_pos : 0 < q.den := q.den_pos
    have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
    have hq_cast : (q : ℝ) = (q.num.toNat : ℝ) / (q.den : ℝ) := by
      have h1 : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
      have h2 : ((q.num.toNat : ℤ) : ℝ) = (q.num : ℝ) := by
        rw [Int.toNat_of_nonneg hnum_nonneg]
      simpa using h1.trans (by rw [← h2]; rfl)
    rw [hq_cast]
    have hmul_eq : (q.den : ℝ) * ((q.num.toNat : ℝ) / (q.den : ℝ)) = (q.num.toNat : ℝ) :=
      mul_div_cancel₀ _ hden_ne
    have hstep := hnat_mul q.den ((q.num.toNat : ℝ) / (q.den : ℝ)) (by positivity)
    rw [hmul_eq, hnat q.num.toNat] at hstep
    apply mul_left_cancel₀ hden_ne
    calc
      (q.den : ℝ) * f ((q.num.toNat : ℝ) / (q.den : ℝ)) = (q.num.toNat : ℝ) * f 1 := hstep.symm
      _ = ((q.den : ℝ) * ((q.num.toNat : ℝ) / (q.den : ℝ))) * f 1 := by rw [hmul_eq]
      _ = (q.den : ℝ) * (((q.num.toNat : ℝ) / (q.den : ℝ)) * f 1) := by ring
  let D : Set ℝ := {x : ℝ | ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = x}
  have hD_sub : D ⊆ Set.Ici (0 : ℝ) := by
    rintro x ⟨q, hq, rfl⟩
    exact Rat.cast_nonneg.mpr hq
  have heq_on : Set.EqOn f (fun x ↦ x * f 1) D := by
    rintro x ⟨q, hq, rfl⟩
    exact hrat q hq
  have hlin_cont : ContinuousOn (fun x : ℝ ↦ x * f 1) (Set.Ici 0) :=
    (continuous_id.mul continuous_const).continuousOn
  intro t ht
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨δ₁, hδ₁, hcont₁⟩ := Metric.continuousOn_iff.mp hf_cont t ht (ε / 2) (by linarith)
  obtain ⟨δ₂, hδ₂, hcont₂⟩ := Metric.continuousOn_iff.mp hlin_cont t ht (ε / 2) (by linarith)
  obtain ⟨x, hxD, hxt⟩ := Metric.mem_closure_iff.mp (mem_closure_nonneg_rat ht)
    (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  rw [dist_comm] at hxt
  have h1 : dist (f x) (f t) < ε / 2 :=
    hcont₁ x (hD_sub hxD) (lt_of_lt_of_le hxt (min_le_left _ _))
  have h2 : dist (x * f 1) (t * f 1) < ε / 2 :=
    hcont₂ x (hD_sub hxD) (lt_of_lt_of_le hxt (min_le_right _ _))
  have hfx : f x = x * f 1 := heq_on hxD
  have htri : dist (f t) (t * f 1) ≤ dist (f t) (f x) + dist (x * f 1) (t * f 1) := by
    simpa [hfx] using dist_triangle (f t) (f x) (t * f 1)
  rw [dist_comm (f t) (f x)] at htri
  linarith

/-! ### Proposition 1: Exponential kernel uniqueness characterization -/

/-- **Proposition 1** (`prop:converse-exponential-kernel`): Any continuous, non-increasing,
normalized positive kernel on `[0, ∞)` with `K(t) < 1` for `t > 0` whose excess diversity
`E_K(S) = D_K(S) - 1` is additive in adjacent gaps on three-point sets `{0, a, a + b}` has the
exponential form `K(t) = exp (-β * t)` for all `t ≥ 0`, with unique rate parameter
`β = -Real.log (K 1) > 0`. -/
theorem converse_exponential_kernel {K : ℝ → ℝ}
    (hK_cont : ContinuousOn K (Set.Ici 0))
    (hK_anti : AntitoneOn K (Set.Ici 0))
    (hK0 : K 0 = 1)
    (hK_pos : ∀ t : ℝ, 0 < t → 0 < K t ∧ K t < 1)
    (hK_unit : ∀ a b : ℝ, 0 < a → 0 < b → IsUnit (kernelSimilarityMatrix K {0, a, a + b}))
    (hK_add : ∀ a b : ℝ, 0 < a → 0 < b →
      excessKernelDiversity K {0, a, a + b} =
        excessKernelDiversity K {0, a} + excessKernelDiversity K {0, b}) :
    0 < -Real.log (K 1) ∧
      (∀ t : ℝ, 0 ≤ t → K t = Real.exp (-(-Real.log (K 1)) * t)) ∧
      ∀ β : ℝ, (∀ t : ℝ, 0 ≤ t → K t = Real.exp (-β * t)) → β = -Real.log (K 1) := by
  have hK_pos_nonneg : ∀ t : ℝ, 0 ≤ t → 0 < K t := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht'
    · rw [hK0]
      exact zero_lt_one
    · exact (hK_pos t ht').1
  have hK1_bounds := hK_pos 1 zero_lt_one
  have hβ_pos : 0 < -Real.log (K 1) :=
    neg_pos.mpr (Real.log_neg hK1_bounds.1 hK1_bounds.2)
  have hmul := kernel_multiplicative_of_threePoint_additivity hK0 hK_anti hK_pos hK_unit hK_add
  let f : ℝ → ℝ := fun t ↦ -Real.log (K t)
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    (hK_cont.log fun t ht ↦ (hK_pos_nonneg t ht).ne').neg
  have hf_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → f (a + b) = f a + f b := by
    intro a b ha hb
    dsimp [f]
    rw [hmul a b ha hb, Real.log_mul (hK_pos_nonneg a ha).ne' (hK_pos_nonneg b hb).ne']
    ring
  have hf_lin := continuous_cauchy_nonneg hf_cont hf_add
  refine ⟨hβ_pos, fun t ht ↦ ?_, fun β hβ ↦ ?_⟩
  · have hlog : Real.log (K t) = -(-Real.log (K 1)) * t := by
      have hft := hf_lin t ht
      dsimp [f] at hft
      linarith
    rw [← Real.exp_log (hK_pos_nonneg t ht), hlog]
  · have h1 := hβ 1 zero_le_one
    rw [mul_one] at h1
    have hlog1 : Real.log (K 1) = -β := by
      rw [h1, Real.log_exp]
    linarith

/-- For every exponential kernel `K(t) = exp (-β * t)` with `β > 0`, excess diversity is
additive on all three-point sets `{0, a, a + b}` (`a, b > 0`), confirming non-vacuity of the
hypotheses of `converse_exponential_kernel`. -/
theorem excessKernelDiversity_exp_threePoint_add {β a b : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (hb : 0 < b) :
    excessKernelDiversity (fun t ↦ Real.exp (-β * t)) {0, a, a + b} =
      excessKernelDiversity (fun t ↦ Real.exp (-β * t)) {0, a} +
        excessKernelDiversity (fun t ↦ Real.exp (-β * t)) {0, b} := by
  let K : ℝ → ℝ := fun t ↦ Real.exp (-β * t)
  have hK0 : K 0 = 1 := by simp [K]
  set u := K a
  set v := K b
  set w := K (a + b)
  have hu_pos : 0 < u := Real.exp_pos _
  have hv_pos : 0 < v := Real.exp_pos _
  have hu_lt : u < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hv_lt : v < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hw_eq : w = u * v := by
    dsimp [w, u, v, K]
    rw [← Real.exp_add]
    congr 1
    ring
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
  have h1v2 : 0 < 1 - v ^ 2 := by nlinarith
  have hΔ_eq : 1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2 = (1 - u ^ 2) * (1 - v ^ 2) := by
    rw [hw_eq]
    ring
  have hΔ : 1 + 2 * K a * K b * K (a + b) - K a ^ 2 - K b ^ 2 - K (a + b) ^ 2 ≠ 0 := by
    change 1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2 ≠ 0
    rw [hΔ_eq]
    exact mul_ne_zero h1u2.ne' h1v2.ne'
  rw [excessKernelDiversity_triple_of_det_ne_zero hK0 ha hb hΔ,
    excessKernelDiversity_pair hK0 ha hu_pos,
    excessKernelDiversity_pair hK0 hb hv_pos]
  change 2 * (1 - u) * (1 - v) * (1 - w) /
    (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2) = (1 - u) / (1 + u) + (1 - v) / (1 + v)
  rw [hΔ_eq, hw_eq]
  have h1u : 1 + u ≠ 0 := by linarith
  have h1v : 1 + v ≠ 0 := by linarith
  field_simp [h1u2.ne', h1v2.ne', h1u, h1v]
  ring

end Papers.arxiv_2605_21922
