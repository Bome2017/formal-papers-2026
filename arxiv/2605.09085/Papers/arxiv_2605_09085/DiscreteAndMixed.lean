module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijun Zeng, Yixuan Jiang, Pipi Hu,
   Zuoqiang Shi, "Constant-Target Energy Matching: A Unified Framework for Continuous and
   Discrete Density Estimation", arXiv:2605.09085 (v1), https://arxiv.org/abs/2605.09085v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2605_09085.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Constant-Target Energy Matching: Discrete Kernels, Denoised Objectives, and Mixed Spaces

This module formalizes the discrete product-space comparison kernels, noise-conditional discrete
CTEM objectives, and mixed continuous-discrete product-space setup and losses from
arXiv:2605.09085v1.

## Main declarations

- `Papers.arxiv_2605_09085.hammingOneWeight` and
  `Papers.arxiv_2605_09085.uniformCorruptionKernel`: local Hamming-one and global uniform
  corruption kernels on `Fin L → V`, with symmetry, row-sum, positivity, and reachability proofs.
- `Papers.arxiv_2605_09085.empiricalDiscreteLoss`: mini-batch Monte Carlo discrete CTEM loss.
- `Papers.arxiv_2605_09085.IsMarkovMatrix`,
  `Papers.arxiv_2605_09085.IsSymmetricMarkovKernel`,
  `Papers.arxiv_2605_09085.corruptedMarginal`, and
  `Papers.arxiv_2605_09085.denoisedDiscreteLoss`: noise-conditional discrete CTEM formulation,
  equivalence with `sampleObjective` under counting measure, schedule-averaged loss, and
  zero-noise reduction to clean discrete CTEM.
- `Papers.arxiv_2605_09085.mixedRingMean`, `Papers.arxiv_2605_09085.normalizedLabelPrior`,
  `Papers.arxiv_2605_09085.mixedJointDensity`, `Papers.arxiv_2605_09085.mixedJointShift`,
  `Papers.arxiv_2605_09085.mixedJointShiftKernel`, and
  `Papers.arxiv_2605_09085.empiricalMixedLoss`: mixed product space
  `EuclideanSpace ℝ (Fin 2) × Fin K`, normalization of the joint Gaussian-mixture density,
  symmetric joint shift kernel, and empirical mixed training loss.

## Source correspondence

- `ctem.tex`, `subsec:training-loss-disc` (`eq:omega-discrete-examples`,
  `eq:disc-training-loss`): Hamming-one and uniform corruption kernels on `V^L` and mini-batch
  discrete CTEM loss.
- `ctem.tex`, `app:denoised`
  (`eq:appendix-corrupted-marginal`–`eq:appendix-denoised-loss-expectation`): corrupted marginal
  distribution, symmetric Markov comparison kernels, noise-conditional discrete objective, Monte
  Carlo estimator, schedule-averaged objective, and zero-noise identity limit.
- `ctem.tex`, `subsec:exp-mixed` and `app:exp-mixed-setup`
  (`eq:app-mixed-density`–`eq:app-mixed-loss`): ring-arranged Gaussian mixture on
  `ℝ² × {0, ..., K - 1}`, normalized label prior, joint shift comparison kernel, and empirical
  mixed CTEM loss.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_09085

open MeasureTheory

section DiscreteProduct

variable {L : ℕ} {V : Type*}

/-- Local Hamming-one comparison weight on `Fin L → V`, equal to `1` iff `hammingDist z z' = 1`. -/
noncomputable def hammingOneWeight [DecidableEq V] (z z' : Fin L → V) : ℝ :=
  if hammingDist z z' = 1 then 1 else 0
@[simp] lemma hammingOneWeight_apply [DecidableEq V] (z z' : Fin L → V) :
    hammingOneWeight z z' = if hammingDist z z' = 1 then 1 else 0 := by unfold hammingOneWeight; rfl

/-- The Hamming-one comparison weight is everywhere non-negative. -/
theorem hammingOneWeight_nonneg [DecidableEq V] (z z' : Fin L → V) : 0 ≤ hammingOneWeight z z' := by
  rw [hammingOneWeight_apply]; split_ifs <;> norm_num

/-- The Hamming-one comparison weight is symmetric. -/
theorem hammingOneWeight_symm [DecidableEq V] (z z' : Fin L → V) :
    hammingOneWeight z' z = hammingOneWeight z z' := by
  simp only [hammingOneWeight_apply, hammingDist_comm]
theorem hammingOneWeight_self [DecidableEq V] (z : Fin L → V) :
    hammingOneWeight z z = 0 := by simp [hammingOneWeight_apply]

private lemma hammingDist_update_self [DecidableEq V] (z : Fin L → V) (i : Fin L) {v : V}
    (hv : v ≠ z i) : hammingDist z (Function.update z i v) = 1 := by
  have hfilt : Finset.univ.filter (fun j ↦ z j ≠ Function.update z i v j) = {i} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hji : j = i
    · subst hji; simp [hv.symm]
    · simp [hji]
  rw [hammingDist, hfilt, Finset.card_singleton]

private noncomputable def hammingOneNeighborEquiv [DecidableEq V] (z : Fin L → V) :
    (Σ i : Fin L, {v : V // v ≠ z i}) ≃ {z' : Fin L → V // hammingDist z z' = 1} :=
  Equiv.ofBijective
    (fun p ↦ ⟨Function.update z p.1 p.2.1, hammingDist_update_self z p.1 p.2.2⟩)
    ⟨by
      rintro ⟨i₁, v₁, hv₁⟩ ⟨i₂, v₂, hv₂⟩ h
      have hfun : Function.update z i₁ v₁ = Function.update z i₂ v₂ := congrArg Subtype.val h
      have hi : i₁ = i₂ := by
        by_contra hne
        have heval := congrFun hfun i₁
        rw [Function.update_self, Function.update_of_ne hne] at heval; exact hv₁ heval
      subst hi; cases (by simpa using congrFun hfun i₁ : v₁ = v₂); rfl,
    by
      rintro ⟨z', hz'⟩
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hz'
      have hzi : z' i ≠ z i := by
        have hmem : i ∈ Finset.univ.filter (fun j ↦ z j ≠ z' j) := by simp [hi]
        exact ((Finset.mem_filter.mp hmem).2).symm
      refine ⟨⟨i, ⟨z' i, hzi⟩⟩, Subtype.ext ?_⟩
      ext j; dsimp only
      by_cases hji : j = i
      · subst hji; simp
      · have hnotmem : j ∉ Finset.univ.filter (fun k ↦ z k ≠ z' k) := by simp [hi, hji]
        rw [Function.update_of_ne hji]; exact not_ne_iff.mp (by simpa using hnotmem)⟩

/-- Each state in `Fin L → V` has `L * (|V| - 1)` Hamming-one neighbors. -/
theorem sum_hammingOneWeight_eq [Fintype V] [DecidableEq V] [Nonempty V] (z : Fin L → V) :
    ∑ z' : Fin L → V, hammingOneWeight z z' = (L : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  have hsum : ∑ z' : Fin L → V, hammingOneWeight z z' =
      ((Finset.univ.filter (fun z' ↦ hammingDist z z' = 1)).card : ℝ) := by
    simp [hammingOneWeight_apply, Finset.sum_boole]
  have hcard_ne : ∀ i : Fin L, Fintype.card {v : V // v ≠ z i} = Fintype.card V - 1 := by
    intro i; simp [Fintype.card_subtype_compl]
  rw [hsum, ← Fintype.card_subtype, ← Fintype.card_congr (hammingOneNeighborEquiv z),
    Fintype.card_sigma]
  simp only [hcard_ne, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.cast_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- Every pair of states in `Fin L → V` is connected by a finite chain of Hamming-one steps. -/
theorem hammingOne_reachable_all [DecidableEq V] (z z' : Fin L → V) :
    Relation.ReflTransGen (fun a b ↦ 0 < hammingOneWeight a b) z z' := by
  suffices h : ∀ k : ℕ, ∀ a : Fin L → V, hammingDist a z' = k →
      Relation.ReflTransGen (fun u v ↦ 0 < hammingOneWeight u v) a z' from
    h (hammingDist z z') z rfl
  intro k; induction k with
  | zero => intro a ha; rw [hammingDist_eq_zero.mp ha]
  | succ k ih =>
    intro a ha
    have hpos : 0 < (Finset.univ.filter (fun j ↦ a j ≠ z' j)).card := by
      rw [← hammingDist, ha]; exact Nat.succ_pos k
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    have hne : z' i ≠ a i := ((Finset.mem_filter.mp hi).2).symm
    let w : Fin L → V := Function.update a i (z' i)
    have hstep : 0 < hammingOneWeight a w := by
      rw [hammingOneWeight_apply, hammingDist_update_self a i hne]; norm_num
    have hdist : hammingDist w z' = k := by
      have hfilt : Finset.univ.filter (fun j ↦ w j ≠ z' j) =
          (Finset.univ.filter (fun j ↦ a j ≠ z' j)).erase i := by
        ext j; simp only [w, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      rw [hammingDist, hfilt, Finset.card_erase_of_mem hi, ← hammingDist, ha]; simp
    exact Relation.ReflTransGen.head hstep (ih w hdist)

/-- Global uniform corruption kernel `(1 - α) * 1_{z' = z} + α * |V|^{-L}` on `Fin L → V`. -/
noncomputable def uniformCorruptionKernel [Fintype V] [DecidableEq V]
    (α : ℝ) (z z' : Fin L → V) : ℝ :=
  (1 - α) * (if z' = z then 1 else 0) + α * ((Fintype.card V : ℝ) ^ L)⁻¹
@[simp] lemma uniformCorruptionKernel_apply [Fintype V] [DecidableEq V] (α : ℝ) (z z' : Fin L → V) :
    uniformCorruptionKernel α z z' =
      (1 - α) * (if z' = z then 1 else 0) + α * ((Fintype.card V : ℝ) ^ L)⁻¹ := by
  unfold uniformCorruptionKernel; rfl

/-- For `α ∈ [0, 1]`, the uniform corruption kernel is everywhere non-negative. -/
theorem uniformCorruptionKernel_nonneg [Fintype V] [DecidableEq V] {α : ℝ}
    (hα : α ∈ Set.Icc 0 1) (z z' : Fin L → V) : 0 ≤ uniformCorruptionKernel α z z' := by
  rw [uniformCorruptionKernel_apply]
  have h1 : 0 ≤ (1 - α) * (if z' = z then (1 : ℝ) else 0) := by
    apply mul_nonneg (sub_nonneg.mpr hα.2); split_ifs <;> norm_num
  exact add_nonneg h1 (mul_nonneg hα.1 (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)))

/-- The uniform corruption kernel is symmetric in `(z, z')`. -/
theorem uniformCorruptionKernel_symm [Fintype V] [DecidableEq V] (α : ℝ) (z z' : Fin L → V) :
    uniformCorruptionKernel α z' z = uniformCorruptionKernel α z z' := by
  simp only [uniformCorruptionKernel_apply, eq_comm]

/-- On a non-empty alphabet `V`, the rows of `uniformCorruptionKernel α` sum to `1`. -/
theorem sum_uniformCorruptionKernel_eq_one [Fintype V] [DecidableEq V] [Nonempty V]
    (α : ℝ) (z : Fin L → V) : ∑ z' : Fin L → V, uniformCorruptionKernel α z z' = 1 := by
  simp only [uniformCorruptionKernel_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  have hne : ((Fintype.card V : ℝ) ^ L) ≠ 0 :=
    pow_ne_zero L (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [mul_inv_cancel₀ hne, mul_one]; ring

/-- For `α ∈ (0, 1]`, the uniform corruption kernel is strictly positive on every pair. -/
theorem uniformCorruptionKernel_pos [Fintype V] [DecidableEq V] {α : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (z z' : Fin L → V) : 0 < uniformCorruptionKernel α z z' := by
  rw [uniformCorruptionKernel_apply]
  have h1 : 0 ≤ (1 - α) * (if z' = z then (1 : ℝ) else 0) := by
    apply mul_nonneg (sub_nonneg.mpr hα.2); split_ifs <;> norm_num
  have hpow : 0 < (Fintype.card V : ℝ) ^ L := by
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · norm_num
    · have : Nonempty V := ⟨z ⟨0, hL⟩⟩; exact pow_pos (Nat.cast_pos.mpr Fintype.card_pos) L
  have h2 : 0 < α * ((Fintype.card V : ℝ) ^ L)⁻¹ := mul_pos hα.1 (inv_pos.mpr hpow)
  linarith

/-- Mini-batch Monte Carlo training loss `(B * M)⁻¹ * ∑_b ∑_m (T_f(z_b, zTilde_{b,m}) - 1)^2`. -/
noncomputable def empiricalDiscreteLoss {Z : Type*} {B M : ℕ} (f : Z → ℝ)
    (z : Fin B → Z) (zTilde : Fin B → Fin M → Z) : ℝ :=
  ((B : ℝ) * (M : ℝ))⁻¹ * ∑ b : Fin B, ∑ m : Fin M, ctemPointwiseLoss f (z b) (zTilde b m)
@[simp] lemma empiricalDiscreteLoss_apply {Z : Type*} {B M : ℕ} (f : Z → ℝ)
    (z : Fin B → Z) (zTilde : Fin B → Fin M → Z) :
    empiricalDiscreteLoss f z zTilde =
      ((B : ℝ) * (M : ℝ))⁻¹ * ∑ b : Fin B, ∑ m : Fin M, ctemPointwiseLoss f (z b) (zTilde b m) := by
  unfold empiricalDiscreteLoss; rfl

/-- The empirical discrete CTEM loss is always non-negative. -/
theorem empiricalDiscreteLoss_nonneg {Z : Type*} {B M : ℕ} (f : Z → ℝ)
    (z : Fin B → Z) (zTilde : Fin B → Fin M → Z) : 0 ≤ empiricalDiscreteLoss f z zTilde := by
  rw [empiricalDiscreteLoss_apply]
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg B) (Nat.cast_nonneg M)))
    (Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun m _ ↦ ctemPointwiseLoss_nonneg _ _ _)

/-- The empirical discrete CTEM loss is bounded above by `4`. -/
theorem empiricalDiscreteLoss_le_four {Z : Type*} {B M : ℕ} (f : Z → ℝ)
    (z : Fin B → Z) (zTilde : Fin B → Fin M → Z) : empiricalDiscreteLoss f z zTilde ≤ 4 := by
  rw [empiricalDiscreteLoss_apply]
  have hsum : ∑ b : Fin B, ∑ m : Fin M, ctemPointwiseLoss f (z b) (zTilde b m) ≤
      (B : ℝ) * (M : ℝ) * 4 := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin B))) fun b _ ↦
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) fun m _ ↦
        ctemPointwiseLoss_le_four f (z b) (zTilde b m)
    simpa [mul_assoc] using h1
  refine (mul_le_mul_of_nonneg_left hsum
    (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg B) (Nat.cast_nonneg M)))).trans ?_
  rcases eq_or_ne ((B : ℝ) * (M : ℝ)) 0 with h0 | hne
  · simp [h0]
  · rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

end DiscreteProduct

section DenoisedDiscrete

variable {Z S : Type*}

/-- Row-stochastic transition matrix `q : Z → Z → ℝ` on a finite state space. -/
def IsMarkovMatrix [Fintype Z] (q : Z → Z → ℝ) : Prop :=
  (∀ i j, 0 ≤ q i j) ∧ (∀ i, ∑ j, q i j = 1)

@[simp] lemma isMarkovMatrix_iff [Fintype Z] (q : Z → Z → ℝ) :
    IsMarkovMatrix q ↔ (∀ i j, 0 ≤ q i j) ∧ (∀ i, ∑ j, q i j = 1) := Iff.rfl

/-- Symmetric Markov comparison kernel `ω : Z → Z → ℝ` on a finite state space. -/
def IsSymmetricMarkovKernel [Fintype Z] (ω : Z → Z → ℝ) : Prop :=
  (∀ i j, ω i j = ω j i) ∧ IsMarkovMatrix ω

@[simp] lemma isSymmetricMarkovKernel_iff [Fintype Z] (ω : Z → Z → ℝ) :
    IsSymmetricMarkovKernel ω ↔ (∀ i j, ω i j = ω j i) ∧ IsMarkovMatrix ω := Iff.rfl

/-- For `α ∈ [0, 1]` and non-empty `V`, `uniformCorruptionKernel α` is a symmetric Markov
kernel on `Fin L → V`. -/
theorem isSymmetricMarkovKernel_uniformCorruptionKernel {L : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    IsSymmetricMarkovKernel (uniformCorruptionKernel α : (Fin L → V) → (Fin L → V) → ℝ) :=
  ⟨fun i j ↦ uniformCorruptionKernel_symm α j i,
    ⟨uniformCorruptionKernel_nonneg hα, sum_uniformCorruptionKernel_eq_one α⟩⟩

/-- Corrupted marginal probability mass `P_σ(z) = ∑_{z₀} p(z₀) q(z₀, z)`. -/
def corruptedMarginal [Fintype Z] (p : Z → ℝ) (q : Z → Z → ℝ) (z : Z) : ℝ :=
  ∑ z₀, p z₀ * q z₀ z

@[simp] lemma corruptedMarginal_apply [Fintype Z] (p : Z → ℝ) (q : Z → Z → ℝ) (z : Z) :
    corruptedMarginal p q z = ∑ z₀, p z₀ * q z₀ z := by unfold corruptedMarginal; rfl

/-- Pushing a non-negative mass vector through a Markov matrix preserves non-negativity. -/
theorem corruptedMarginal_nonneg [Fintype Z] {p : Z → ℝ} {q : Z → Z → ℝ}
    (hp : ∀ z₀, 0 ≤ p z₀) (hq : IsMarkovMatrix q) (z : Z) : 0 ≤ corruptedMarginal p q z :=
  Finset.sum_nonneg fun z₀ _ ↦ mul_nonneg (hp z₀) (hq.1 z₀ z)

/-- Pushing a normalized distribution through a Markov matrix preserves total mass `1`. -/
theorem sum_corruptedMarginal_eq_one [Fintype Z] {p : Z → ℝ} {q : Z → Z → ℝ}
    (hp : ∑ z₀, p z₀ = 1) (hq : IsMarkovMatrix q) : ∑ z, corruptedMarginal p q z = 1 := by
  simp only [corruptedMarginal_apply]; rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hq.2, mul_one, hp]

/-- If `p` is strictly positive everywhere and every state `z` is reachable with positive
transition probability from at least one `z₀`, then `corruptedMarginal p q` is strictly positive. -/
theorem corruptedMarginal_pos [Fintype Z] {p : Z → ℝ} {q : Z → Z → ℝ}
    (hp : ∀ z₀, 0 < p z₀) (hq : IsMarkovMatrix q) (hreach : ∀ z, ∃ z₀, 0 < q z₀ z) (z : Z) :
    0 < corruptedMarginal p q z := by
  obtain ⟨z₀, hq₀⟩ := hreach z
  exact Finset.sum_pos' (fun x _ ↦ mul_nonneg (hp x).le (hq.1 x z))
    ⟨z₀, Finset.mem_univ z₀, mul_pos (hp z₀) hq₀⟩

/-- If `q` is the identity kernel `q z₀ z = 1_{z = z₀}`, then `corruptedMarginal p q = p`. -/
theorem corruptedMarginal_eq_self_of_dirac [Fintype Z] [DecidableEq Z] (p : Z → ℝ)
    {q : Z → Z → ℝ} (hq : ∀ z₀ z, q z₀ z = if z = z₀ then 1 else 0) :
    corruptedMarginal p q = p := by
  ext z; simp [corruptedMarginal_apply, hq]

/-- Fixed-noise discrete CTEM objective `L_s(f)` evaluated on `corruptedMarginal p (q s)`. -/
noncomputable def denoisedDiscreteLoss [Fintype Z] (p : Z → ℝ) (q : S → Z → Z → ℝ)
    (ω : Z → Z → ℝ) (f : Z → S → ℝ) (s : S) : ℝ :=
  ∑ z, ∑ z', corruptedMarginal p (q s) z * ω z z' * ctemPointwiseLoss (fun x ↦ f x s) z z'

@[simp] lemma denoisedDiscreteLoss_apply [Fintype Z] (p : Z → ℝ) (q : S → Z → Z → ℝ)
    (ω : Z → Z → ℝ) (f : Z → S → ℝ) (s : S) :
    denoisedDiscreteLoss p q ω f s =
      ∑ z, ∑ z', corruptedMarginal p (q s) z * ω z z' * ctemPointwiseLoss (fun x ↦ f x s) z z' := by
  unfold denoisedDiscreteLoss; rfl

/-- The noise-conditional discrete CTEM objective is non-negative when `p ≥ 0`, `q s` is a Markov
matrix, and `ω ≥ 0`. -/
theorem denoisedDiscreteLoss_nonneg [Fintype Z] {p : Z → ℝ} {q : S → Z → Z → ℝ} {ω : Z → Z → ℝ}
    (f : Z → S → ℝ) (s : S) (hp : ∀ z₀, 0 ≤ p z₀) (hq : IsMarkovMatrix (q s))
    (hω : ∀ z z', 0 ≤ ω z z') : 0 ≤ denoisedDiscreteLoss p q ω f s :=
  Finset.sum_nonneg fun z _ ↦ Finset.sum_nonneg fun z' _ ↦
    mul_nonneg (mul_nonneg (corruptedMarginal_nonneg hp hq z) (hω z z'))
      (ctemPointwiseLoss_nonneg _ z z')

/-- Under counting measure on a finite state space `Z`, `denoisedDiscreteLoss p q ω f s` coincides
with `sampleObjective Measure.count (corruptedMarginal p (q s)) ω (fun x ↦ f x s)`. -/
theorem denoisedDiscreteLoss_eq_sampleObjective [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (p : Z → ℝ) (q : S → Z → Z → ℝ) (ω : Z → Z → ℝ)
    (f : Z → S → ℝ) (s : S) :
    denoisedDiscreteLoss p q ω f s =
      sampleObjective Measure.count (corruptedMarginal p (q s)) ω (fun x ↦ f x s) := by
  rw [sampleObjective_def, integral_prod _ (Integrable.of_finite)]
  simp only [integral_count, denoisedDiscreteLoss_apply, sampleIntegrand_apply]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun z' _ ↦ ?_; ring

/-- When `q s₀ z₀ z = 1_{z = z₀}`, the denoised discrete objective reduces to the clean discrete
CTEM objective `sampleObjective Measure.count p ω (fun x ↦ f x s₀)`. -/
theorem denoisedDiscreteLoss_zero_eq_clean [Fintype Z] [DecidableEq Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (p : Z → ℝ) (q : S → Z → Z → ℝ) (ω : Z → Z → ℝ)
    (f : Z → S → ℝ) (s₀ : S) (hq : ∀ z₀ z, q s₀ z₀ z = if z = z₀ then 1 else 0) :
    denoisedDiscreteLoss p q ω f s₀ = sampleObjective Measure.count p ω (fun x ↦ f x s₀) := by
  rw [denoisedDiscreteLoss_eq_sampleObjective, corruptedMarginal_eq_self_of_dirac p hq]

/-- Unbiased mini-batch Monte Carlo estimator for fixed-noise discrete CTEM at noise level `s`. -/
noncomputable def empiricalDenoisedLoss {B M : ℕ} (f : Z → S → ℝ) (s : S)
    (zNoisy : Fin B → Z) (zTilde : Fin B → Fin M → Z) : ℝ :=
  ((B : ℝ) * (M : ℝ))⁻¹ * ∑ b : Fin B, ∑ m : Fin M,
    ctemPointwiseLoss (fun x ↦ f x s) (zNoisy b) (zTilde b m)

@[simp] lemma empiricalDenoisedLoss_apply {B M : ℕ} (f : Z → S → ℝ) (s : S)
    (zNoisy : Fin B → Z) (zTilde : Fin B → Fin M → Z) :
    empiricalDenoisedLoss f s zNoisy zTilde =
      ((B : ℝ) * (M : ℝ))⁻¹ * ∑ b : Fin B, ∑ m : Fin M,
        ctemPointwiseLoss (fun x ↦ f x s) (zNoisy b) (zTilde b m) := by
  unfold empiricalDenoisedLoss; rfl

/-- At fixed noise `s`, `empiricalDenoisedLoss` equals `empiricalDiscreteLoss (fun x ↦ f x s)`. -/
theorem empiricalDenoisedLoss_eq_empiricalDiscreteLoss {B M : ℕ} (f : Z → S → ℝ) (s : S)
    (zNoisy : Fin B → Z) (zTilde : Fin B → Fin M → Z) :
    empiricalDenoisedLoss f s zNoisy zTilde =
      empiricalDiscreteLoss (fun x ↦ f x s) zNoisy zTilde := by
  rw [empiricalDenoisedLoss_apply, empiricalDiscreteLoss_apply]

/-- Noise-schedule-averaged denoised CTEM objective `∑_s π(s) L_s(f)`. -/
noncomputable def scheduleAveragedDenoisedLoss [Fintype Z] [Fintype S] (π : S → ℝ) (p : Z → ℝ)
    (q : S → Z → Z → ℝ) (ω : Z → Z → ℝ) (f : Z → S → ℝ) : ℝ :=
  ∑ s : S, π s * denoisedDiscreteLoss p q ω f s

@[simp] lemma scheduleAveragedDenoisedLoss_apply [Fintype Z] [Fintype S] (π : S → ℝ) (p : Z → ℝ)
    (q : S → Z → Z → ℝ) (ω : Z → Z → ℝ) (f : Z → S → ℝ) :
    scheduleAveragedDenoisedLoss π p q ω f = ∑ s : S, π s * denoisedDiscreteLoss p q ω f s := by
  unfold scheduleAveragedDenoisedLoss; rfl

/-- The schedule-averaged denoised CTEM objective is non-negative under non-negative weights and
Markov forward kernels. -/
theorem scheduleAveragedDenoisedLoss_nonneg [Fintype Z] [Fintype S] {π : S → ℝ} {p : Z → ℝ}
    {q : S → Z → Z → ℝ} {ω : Z → Z → ℝ} (f : Z → S → ℝ) (hπ : ∀ s, 0 ≤ π s)
    (hp : ∀ z₀, 0 ≤ p z₀) (hq : ∀ s, IsMarkovMatrix (q s)) (hω : ∀ z z', 0 ≤ ω z z') :
    0 ≤ scheduleAveragedDenoisedLoss π p q ω f :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg (hπ s) (denoisedDiscreteLoss_nonneg f s hp (hq s) hω)

end DenoisedDiscrete

section MixedSpace

variable {K : ℕ}

/-- Component mean `μ_y = (R * cos(2π y / K), R * sin(2π y / K))` on a ring of radius `R` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def mixedRingMean (K : ℕ) (R : ℝ) (y : Fin K) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![R * Real.cos (2 * Real.pi * (y : ℝ) / K),
    R * Real.sin (2 * Real.pi * (y : ℝ) / K)]

@[simp] lemma mixedRingMean_apply_zero (R : ℝ) (y : Fin K) :
    mixedRingMean K R y 0 = R * Real.cos (2 * Real.pi * (y : ℝ) / K) := by unfold mixedRingMean; rfl

@[simp] lemma mixedRingMean_apply_one (R : ℝ) (y : Fin K) :
    mixedRingMean K R y 1 = R * Real.sin (2 * Real.pi * (y : ℝ) / K) := by unfold mixedRingMean; rfl

/-- Every ring mean `mixedRingMean K R y` has squared Euclidean norm `R ^ 2`. -/
theorem norm_mixedRingMean_sq (R : ℝ) (y : Fin K) : ‖mixedRingMean K R y‖ ^ 2 = R ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, mixedRingMean_apply_zero, mixedRingMean_apply_one]
  set θ := 2 * Real.pi * (y : ℝ) / K
  calc (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2
      = R ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Normalized discrete label prior `π_y = w_y / ∑_{j=0}^{K-1} w_j`. -/
noncomputable def normalizedLabelPrior (w : Fin K → ℝ) (y : Fin K) : ℝ := w y / ∑ j, w j

@[simp] lemma normalizedLabelPrior_apply (w : Fin K → ℝ) (y : Fin K) :
    normalizedLabelPrior w y = w y / ∑ j, w j := by unfold normalizedLabelPrior; rfl

/-- When all unnormalized weights `w_j` are strictly positive, `normalizedLabelPrior w y > 0`. -/
theorem normalizedLabelPrior_pos {w : Fin K → ℝ} (hw : ∀ j, 0 < w j) (y : Fin K) :
    0 < normalizedLabelPrior w y :=
  div_pos (hw y) (Finset.sum_pos (fun j _ ↦ hw j) ⟨y, Finset.mem_univ y⟩)

/-- Whenever `∑ j, w j ≠ 0`, the normalized label prior sums to `1`. -/
theorem sum_normalizedLabelPrior_eq_one {w : Fin K → ℝ} (hw : ∑ j, w j ≠ 0) :
    ∑ y, normalizedLabelPrior w y = 1 := by
  simp only [normalizedLabelPrior_apply, ← Finset.sum_div, div_self hw]

/-- Joint density `p(x, y) = π_y * N(x; μ_y, σ^2 I_2)` on `EuclideanSpace ℝ (Fin 2) × Fin K`. -/
noncomputable def mixedJointDensity (π : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin 2))
    (σ : ℝ) (z : EuclideanSpace ℝ (Fin 2) × Fin K) : ℝ :=
  π z.2 * ((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-‖z.1 - μ z.2‖ ^ 2 / (2 * σ ^ 2)))

@[simp] lemma mixedJointDensity_apply (π : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin 2))
    (σ : ℝ) (z : EuclideanSpace ℝ (Fin 2) × Fin K) :
    mixedJointDensity π μ σ z =
      π z.2 * ((2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-‖z.1 - μ z.2‖ ^ 2 / (2 * σ ^ 2))) := by
  unfold mixedJointDensity; rfl

/-- For `σ > 0` and strictly positive label weights `π y > 0`, `mixedJointDensity` is strictly
positive everywhere. -/
theorem mixedJointDensity_pos {π : Fin K → ℝ} (μ : Fin K → EuclideanSpace ℝ (Fin 2)) {σ : ℝ}
    (hσ : 0 < σ) (hπ : ∀ y, 0 < π y) (z : EuclideanSpace ℝ (Fin 2) × Fin K) :
    0 < mixedJointDensity π μ σ z := by
  rw [mixedJointDensity_apply]
  have hnorm : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  exact mul_pos (hπ z.2) (mul_pos (inv_pos.mpr hnorm) (Real.exp_pos _))

private lemma gaussian2D_eq_prod_coord {σ : ℝ} (u : Fin 2 → ℝ) :
    Real.exp (-‖WithLp.toLp 2 u‖ ^ 2 / (2 * σ ^ 2)) =
      Real.exp (-(2 * σ ^ 2)⁻¹ * (u 0) ^ 2) * Real.exp (-(2 * σ ^ 2)⁻¹ * (u 1) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, ← Real.exp_add]; congr 1; ring

private lemma integrable_gaussian2D (m : EuclideanSpace ℝ (Fin 2)) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-‖x - m‖ ^ 2 / (2 * σ ^ 2))) volume := by
  have hb : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  have h1d := integrable_exp_neg_mul_sq hb
  have hfin2 : Integrable (fun u : Fin 2 → ℝ ↦
      Real.exp (-‖WithLp.toLp 2 u‖ ^ 2 / (2 * σ ^ 2))) volume := by
    refine ((volume_preserving_finTwoArrow ℝ).integrable_comp_emb
      MeasurableEquiv.finTwoArrow.measurableEmbedding |>.mpr (h1d.mul_prod h1d)).congr
      (Filter.Eventually.of_forall fun u ↦ ?_)
    simpa using (gaussian2D_eq_prod_coord u).symm
  have hl2 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2))) volume :=
    ((PiLp.volume_preserving_toLp (Fin 2)).integrable_comp_emb
      (g := fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2)))
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding).mp hfin2
  exact (hl2.comp_sub_right m).const_mul _

private lemma integral_gaussian2D (m : EuclideanSpace ℝ (Fin 2)) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
      (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-‖x - m‖ ^ 2 / (2 * σ ^ 2)) = 1 := by
  rw [integral_const_mul, integral_sub_right_eq_self (fun x : EuclideanSpace ℝ (Fin 2) ↦
    Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2))) m,
    ← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding]
  simp only [gaussian2D_eq_prod_coord]
  have hfin := (volume_preserving_finTwoArrow ℝ).integral_comp' (fun p : ℝ × ℝ ↦
    Real.exp (-(2 * σ ^ 2)⁻¹ * p.1 ^ 2) * Real.exp (-(2 * σ ^ 2)⁻¹ * p.2 ^ 2))
  simp only [MeasurableEquiv.finTwoArrow_apply] at hfin
  rw [hfin, Measure.volume_eq_prod,
    integral_prod_mul (fun x : ℝ ↦ Real.exp (-(2 * σ ^ 2)⁻¹ * x ^ 2))
      (fun y : ℝ ↦ Real.exp (-(2 * σ ^ 2)⁻¹ * y ^ 2)),
    integral_gaussian ((2 * σ ^ 2)⁻¹), div_inv_eq_mul, Real.mul_self_sqrt (by positivity)]
  have hne : 2 * Real.pi * σ ^ 2 ≠ 0 := by positivity
  have heq : (2 * Real.pi * σ ^ 2)⁻¹ * (Real.pi * (2 * σ ^ 2)) =
      (2 * Real.pi * σ ^ 2)⁻¹ * (2 * Real.pi * σ ^ 2) := by ring
  rw [heq, inv_mul_cancel₀ hne]

/-- With respect to `(volume : Measure (EuclideanSpace ℝ (Fin 2))).prod Measure.count`, the joint
density `mixedJointDensity π μ σ` integrates to `1` whenever `σ > 0` and `∑ y, π y = 1`. -/
theorem mixedJointDensity_integral_eq_one {π : Fin K → ℝ} (μ : Fin K → EuclideanSpace ℝ (Fin 2))
    {σ : ℝ} (hσ : 0 < σ) (hπ : ∑ y, π y = 1) :
    ∫ z : EuclideanSpace ℝ (Fin 2) × Fin K, mixedJointDensity π μ σ z
      ∂((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (Measure.count : Measure (Fin K))) =
      1 := by
  have hint : Integrable (mixedJointDensity π μ σ)
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (Measure.count : Measure (Fin K))) := by
    rw [integrable_prod_iff' (by unfold mixedJointDensity; fun_prop)]
    refine ⟨Filter.Eventually.of_forall fun y ↦ (integrable_gaussian2D (μ y) hσ).const_mul (π y),
      Integrable.of_finite⟩
  rw [integral_prod_symm _ hint]
  simp only [integral_count, mixedJointDensity_apply, integral_const_mul,
    integral_gaussian2D _ hσ, mul_one, hπ]

/-- Deterministic mixed-space perturbation `(x, y) ↦ (x - (2 * ε) • u, y + δ)` combining a
continuous shift `-2 ε u` and a cyclic discrete shift `(y + δ) mod K`. -/
def mixedJointShift (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2) × Fin K)
    (u : EuclideanSpace ℝ (Fin 2)) (δ : Fin K) : EuclideanSpace ℝ (Fin 2) × Fin K :=
  (z.1 - (2 * ε) • u, z.2 + δ)

@[simp] lemma mixedJointShift_apply (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2) × Fin K)
    (u : EuclideanSpace ℝ (Fin 2)) (δ : Fin K) :
    mixedJointShift ε z u δ = (z.1 - (2 * ε) • u, z.2 + δ) := by unfold mixedJointShift; rfl

/-- Symmetric joint comparison kernel on `EuclideanSpace ℝ (Fin 2) × Fin K` coupling a Gaussian
radial continuous perturbation of scale `2 ε` with a uniform nonzero cyclic label shift. -/
noncomputable def mixedJointShiftKernel (ε : ℝ) (z z' : EuclideanSpace ℝ (Fin 2) × Fin K) : ℝ :=
  ((2 * Real.pi * (2 * ε) ^ 2)⁻¹ * Real.exp (-‖z.1 - z'.1‖ ^ 2 / (2 * (2 * ε) ^ 2))) *
    (if z'.2 ≠ z.2 then ((K : ℝ) - 1)⁻¹ else 0)

@[simp] lemma mixedJointShiftKernel_apply (ε : ℝ) (z z' : EuclideanSpace ℝ (Fin 2) × Fin K) :
    mixedJointShiftKernel ε z z' =
      ((2 * Real.pi * (2 * ε) ^ 2)⁻¹ * Real.exp (-‖z.1 - z'.1‖ ^ 2 / (2 * (2 * ε) ^ 2))) *
        (if z'.2 ≠ z.2 then ((K : ℝ) - 1)⁻¹ else 0) := by unfold mixedJointShiftKernel; rfl

/-- For `1 ≤ K`, the mixed joint shift kernel is everywhere non-negative. -/
theorem mixedJointShiftKernel_nonneg (hK : 1 ≤ K) (ε : ℝ)
    (z z' : EuclideanSpace ℝ (Fin 2) × Fin K) : 0 ≤ mixedJointShiftKernel ε z z' := by
  rw [mixedJointShiftKernel_apply]
  have h1 : 0 ≤ (2 * Real.pi * (2 * ε) ^ 2)⁻¹ *
      Real.exp (-‖z.1 - z'.1‖ ^ 2 / (2 * (2 * ε) ^ 2)) := by positivity
  have h2 : 0 ≤ if z'.2 ≠ z.2 then ((K : ℝ) - 1)⁻¹ else 0 := by
    split_ifs
    · exact inv_nonneg.mpr (sub_nonneg.mpr (Nat.one_le_cast.mpr hK))
    · exact le_rfl
  exact mul_nonneg h1 h2

/-- The mixed joint shift kernel is symmetric in `(z, z')`. -/
theorem mixedJointShiftKernel_symm (ε : ℝ) (z z' : EuclideanSpace ℝ (Fin 2) × Fin K) :
    mixedJointShiftKernel ε z' z = mixedJointShiftKernel ε z z' := by
  simp only [mixedJointShiftKernel_apply, norm_sub_rev, ne_comm]

/-- For `ε > 0` and `2 ≤ K`, `mixedJointShiftKernel ε z` integrates to `1` over `z'` against
`volume.prod Measure.count`. -/
theorem mixedJointShiftKernel_integral_eq_one (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin 2) × Fin K) :
    ∫ z' : EuclideanSpace ℝ (Fin 2) × Fin K, mixedJointShiftKernel ε z z'
      ∂((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (Measure.count : Measure (Fin K))) =
      1 := by
  have h2ε : 0 < 2 * ε := by positivity
  have hnorm_symm : ∀ x' : EuclideanSpace ℝ (Fin 2), ‖z.1 - x'‖ = ‖x' - z.1‖ :=
    fun x' ↦ norm_sub_rev z.1 x'
  have haesm : AEStronglyMeasurable (fun z' : EuclideanSpace ℝ (Fin 2) × Fin K ↦
      mixedJointShiftKernel ε z z')
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (Measure.count : Measure (Fin K))) := by
    unfold mixedJointShiftKernel
    have hm1 : Measurable (fun z' : EuclideanSpace ℝ (Fin 2) × Fin K ↦
        (2 * Real.pi * (2 * ε) ^ 2)⁻¹ * Real.exp (-‖z.1 - z'.1‖ ^ 2 / (2 * (2 * ε) ^ 2))) := by
      fun_prop
    exact (hm1.mul ((Measurable.of_discrete (f := fun y' : Fin K ↦
      if y' ≠ z.2 then ((K : ℝ) - 1)⁻¹ else 0)).comp measurable_snd)).aestronglyMeasurable
  have hslice : ∀ y' : Fin K, Integrable (fun x' : EuclideanSpace ℝ (Fin 2) ↦
      mixedJointShiftKernel ε z (x', y')) volume := fun y' ↦
    ((integrable_gaussian2D z.1 h2ε).mul_const
      (if y' ≠ z.2 then ((K : ℝ) - 1)⁻¹ else 0)).congr
      (Filter.Eventually.of_forall fun x' ↦ by simp [mixedJointShiftKernel_apply, hnorm_symm])
  have hint : Integrable (fun z' : EuclideanSpace ℝ (Fin 2) × Fin K ↦
      mixedJointShiftKernel ε z z')
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (Measure.count : Measure (Fin K))) := by
    rw [integrable_prod_iff' haesm]
    exact ⟨Filter.Eventually.of_forall hslice, Integrable.of_finite⟩
  rw [integral_prod_symm _ hint]
  simp only [integral_count, mixedJointShiftKernel_apply, hnorm_symm]
  have hterm : ∀ y : Fin K, ∫ x : EuclideanSpace ℝ (Fin 2),
      ((2 * Real.pi * (2 * ε) ^ 2)⁻¹ * Real.exp (-‖x - z.1‖ ^ 2 / (2 * (2 * ε) ^ 2))) *
        (if y ≠ z.2 then ((K : ℝ) - 1)⁻¹ else 0) =
      if y ≠ z.2 then ((K : ℝ) - 1)⁻¹ else 0 := fun y ↦ by
    rw [integral_mul_const, integral_gaussian2D z.1 h2ε, one_mul]
  simp only [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
  have hcard : (Finset.univ.filter (fun y' : Fin K ↦ y' ≠ z.2)).card = K - 1 := by
    have hfilt : Finset.univ.filter (fun y' : Fin K ↦ y' ≠ z.2) = Finset.univ.erase z.2 := by
      ext y'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ z.2), Finset.card_univ, Fintype.card_fin]
  have hne : (K : ℝ) - 1 ≠ 0 := by have hK2 : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK; linarith
  rw [hcard, Nat.cast_sub (le_trans (by decide : 1 ≤ 2) hK), Nat.cast_one, mul_inv_cancel₀ hne]

/-- Mini-batch empirical CTEM loss `B⁻¹ * ∑_b (T_f(z_b, zTilde_b) - 1)^2` on the mixed
product space `EuclideanSpace ℝ (Fin 2) × Fin K`. -/
noncomputable def empiricalMixedLoss {B : ℕ} (f : EuclideanSpace ℝ (Fin 2) × Fin K → ℝ)
    (z zTilde : Fin B → EuclideanSpace ℝ (Fin 2) × Fin K) : ℝ :=
  (B : ℝ)⁻¹ * ∑ b : Fin B, ctemPointwiseLoss f (z b) (zTilde b)

@[simp] lemma empiricalMixedLoss_apply {B : ℕ} (f : EuclideanSpace ℝ (Fin 2) × Fin K → ℝ)
    (z zTilde : Fin B → EuclideanSpace ℝ (Fin 2) × Fin K) :
    empiricalMixedLoss f z zTilde =
      (B : ℝ)⁻¹ * ∑ b : Fin B, ctemPointwiseLoss f (z b) (zTilde b) := by
  unfold empiricalMixedLoss; rfl

/-- The empirical mixed CTEM loss is always non-negative. -/
theorem empiricalMixedLoss_nonneg {B : ℕ} (f : EuclideanSpace ℝ (Fin 2) × Fin K → ℝ)
    (z zTilde : Fin B → EuclideanSpace ℝ (Fin 2) × Fin K) : 0 ≤ empiricalMixedLoss f z zTilde := by
  rw [empiricalMixedLoss_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg B))
    (Finset.sum_nonneg fun b _ ↦ ctemPointwiseLoss_nonneg _ _ _)

/-- The empirical mixed CTEM loss is bounded above by `4`. -/
theorem empiricalMixedLoss_le_four {B : ℕ} (f : EuclideanSpace ℝ (Fin 2) × Fin K → ℝ)
    (z zTilde : Fin B → EuclideanSpace ℝ (Fin 2) × Fin K) : empiricalMixedLoss f z zTilde ≤ 4 := by
  rw [empiricalMixedLoss_apply]
  have hsum : ∑ b : Fin B, ctemPointwiseLoss f (z b) (zTilde b) ≤ (B : ℝ) * 4 := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin B))) fun b _ ↦
      ctemPointwiseLoss_le_four f (z b) (zTilde b)
    simpa using h1
  refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg B))).trans ?_
  rcases eq_or_ne (B : ℝ) 0 with h0 | hne
  · simp [h0]
  · rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

end MixedSpace

end Papers.arxiv_2605_09085
