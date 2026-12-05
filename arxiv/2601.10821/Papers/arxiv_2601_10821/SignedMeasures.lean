module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "Universality results for
   random matrices over finite local rings", arXiv:2601.10821 (v2),
   https://arxiv.org/abs/2601.10821. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Signed Measures on Finite Sets, $\ell^1$/$\ell^2$/$\ell^\infty$ Geometry, and Total Variation

This module develops the real inner-product geometry of discrete signed measures on finite sets,
pushforwards along maps, $\ell^1$/$\ell^2$/$\ell^\infty$ norms, product $\ell^2$ multiplicativity,
and the discrete total variation distance `pmfTvDist` bridged to Mathlib's
`MeasureTheory.tvDist`.

## Main declarations

- `uniformOfFinite`: uniform probability mass function on a nonempty finite type.
- `signedInner`, `signedL1Norm`, `signedL2Norm`,
  `signedLinfNorm`, `signedTotalMass`,
  `signedEuclideanEquiv`: Euclidean inner product, $\ell^1$, $\ell^2$, and
  $\ell^\infty$ norms, total mass, and linear equivalence with `EuclideanSpace ℝ X`.
- `signedPushforward`: fiberwise pushforward of signed measures with total-mass
  preservation, $\ell^1$ contraction, $\ell^2$ monotonicity on nonnegative measures and
  pushforwards of PMFs, orthogonality of zero-mass measures to uniform, and product $\ell^2$
  multiplicativity.
- `pmfTvDist`: discrete unnormalized $\ell^1$ total variation distance bridged to
  `MeasureTheory.tvDist`.

## Source correspondence

Source files: `decompositionone.tex` and
`Main_File.tex` (lines 340–425, 838–929, 2596–2646):

- `\label{eqn:innerproduct}` (`decompositionone.tex`): `signedInner`,
  `signedEuclideanEquiv`, `inner_signedEuclideanEquiv`,
  `norm_signedEuclideanEquiv`.
- `\label{eqn:chizero}`, pushforward $\ell^2$ monotonicity, product $\ell^2$ multiplicativity, and
  discrete total variation (`Main_File.tex` lines 340–425, 838–929, 2596–2646):
  `uniformOfFinite`, `pmfTvDist`,
  `pmfTvDist_eq_tvDist_toMeasure`,
  `signedL2Norm_toProbDist_le_map`,
  `signedL2Norm_sub_uniformOfFinite_le`,
  `signedL2Norm_pi_const_prod`.

## Formalization notes

None in the sections formalized in this file.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2601_10821

/-- The uniform probability mass function on a nonempty finite type $X$, assigning probability
$(\mathrm{Nat.card}\,X)^{-1}$ to each element. -/
noncomputable def uniformOfFinite (X : Type*) [Nonempty X] [Finite X] : PMF X :=
  let _ := Fintype.ofFinite X
  PMF.uniformFintype X

/-- Evaluating `uniformOfFinite X` at any $x \in X$ returns
$(\mathrm{Nat.card}\,X)^{-1}$. -/
@[simp, grind =]
lemma uniformOfFinite_apply (X : Type*) [Nonempty X] [Finite X] (x : X) :
    uniformOfFinite X x = (Nat.card X : ℝ≥0∞)⁻¹ := by
  let _ := Fintype.ofFinite X
  rw [uniformOfFinite, PMF.uniformFintype_apply, Nat.card_eq_fintype_card]

/-- Unfolding formula for `uniformOfFinite`. -/
lemma uniformOfFinite_def (X : Type*) [Nonempty X] [Finite X] :
    (uniformOfFinite X : X → ℝ≥0∞) = fun _ ↦ (Nat.card X : ℝ≥0∞)⁻¹ := by
  ext x; rw [uniformOfFinite_apply]

/-- Real point-mass evaluation of `uniformOfFinite X`. -/
@[grind =]
lemma toProbDist_uniformOfFinite {X : Type*} [Nonempty X] [Finite X] (x : X) :
    (uniformOfFinite X).toProbDist x = (Nat.card X : ℝ)⁻¹ := by
  rw [PMF.toProbDist_apply, uniformOfFinite_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Two probability mass functions are equal whenever their real point-mass functions coincide. -/
lemma toProbDist_injective {X : Type*} : Function.Injective (PMF.toProbDist (X := X)) := by
  intro P Q h
  ext x
  have hx : P.toProbDist x = Q.toProbDist x := congr_fun h x
  rw [PMF.toProbDist_apply, PMF.toProbDist_apply] at hx
  exact (ENNReal.toReal_eq_toReal_iff' (P.apply_ne_top x) (Q.apply_ne_top x)).mp hx

/-- The real point-mass function of any probability mass function is summable. -/
lemma summable_toProbDist {X : Type*} (P : PMF X) : Summable P.toProbDist :=
  (ENNReal.summable_toReal P.tsum_coe_ne_top).congr fun x ↦ (PMF.toProbDist_apply P x).symm

section SignedInnerAndNorms

variable {X Y Z : Type*}

/-- The Euclidean inner product $\langle \mu, \nu \rangle = \sum_{x \in X} \mu(x)\nu(x)$. -/
noncomputable def signedInner (μ ν : X → ℝ) : ℝ := ∑' x : X, μ x * ν x

lemma signedInner_def (μ ν : X → ℝ) : signedInner μ ν = ∑' x : X, μ x * ν x := rfl

lemma signedInner_eq_sum [Fintype X] (μ ν : X → ℝ) : signedInner μ ν = ∑ x : X, μ x * ν x :=
  tsum_fintype _

lemma signedInner_comm (μ ν : X → ℝ) : signedInner μ ν = signedInner ν μ :=
  tsum_congr fun x ↦ mul_comm (μ x) (ν x)

@[simp, grind =] lemma signedInner_zero_left (ν : X → ℝ) : signedInner (0 : X → ℝ) ν = 0 := by
  simp [signedInner_def]

@[simp, grind =] lemma signedInner_zero_right (μ : X → ℝ) : signedInner μ (0 : X → ℝ) = 0 := by
  simp [signedInner_def]

lemma signedInner_add_left [Finite X] (μ₁ μ₂ ν : X → ℝ) :
    signedInner (μ₁ + μ₂) ν = signedInner μ₁ ν + signedInner μ₂ ν := by
  cases nonempty_fintype X
  simp_rw [signedInner_eq_sum, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma signedInner_add_right [Finite X] (μ ν₁ ν₂ : X → ℝ) :
    signedInner μ (ν₁ + ν₂) = signedInner μ ν₁ + signedInner μ ν₂ := by
  rw [signedInner_comm, signedInner_add_left, signedInner_comm μ ν₁, signedInner_comm μ ν₂]

@[simp, grind =] lemma signedInner_smul_left (c : ℝ) (μ ν : X → ℝ) :
    signedInner (c • μ) ν = c * signedInner μ ν := by
  simp_rw [signedInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

@[simp, grind =] lemma signedInner_smul_right (c : ℝ) (μ ν : X → ℝ) :
    signedInner μ (c • ν) = c * signedInner μ ν := by
  rw [signedInner_comm, signedInner_smul_left, signedInner_comm]

@[simp, grind =] lemma signedInner_neg_left (μ ν : X → ℝ) :
    signedInner (-μ) ν = -signedInner μ ν := by
  simpa using signedInner_smul_left (-1 : ℝ) μ ν

@[simp, grind =] lemma signedInner_neg_right (μ ν : X → ℝ) :
    signedInner μ (-ν) = -signedInner μ ν := by
  simpa using signedInner_smul_right (-1 : ℝ) μ ν

lemma signedInner_sub_left [Finite X] (μ₁ μ₂ ν : X → ℝ) :
    signedInner (μ₁ - μ₂) ν = signedInner μ₁ ν - signedInner μ₂ ν := by
  rw [sub_eq_add_neg, signedInner_add_left, signedInner_neg_left, sub_eq_add_neg]

lemma signedInner_sub_right [Finite X] (μ ν₁ ν₂ : X → ℝ) :
    signedInner μ (ν₁ - ν₂) = signedInner μ ν₁ - signedInner μ ν₂ := by
  rw [sub_eq_add_neg, signedInner_add_right, signedInner_neg_right, sub_eq_add_neg]

lemma signedInner_sum_left [Finite X] {ι : Type*} (s : Finset ι) (f : ι → X → ℝ) (ν : X → ℝ) :
    signedInner (∑ i ∈ s, f i) ν = ∑ i ∈ s, signedInner (f i) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, signedInner_add_left, ih]

lemma signedInner_sum_right [Finite X] {ι : Type*} (s : Finset ι) (μ : X → ℝ) (f : ι → X → ℝ) :
    signedInner μ (∑ i ∈ s, f i) = ∑ i ∈ s, signedInner μ (f i) := by
  rw [signedInner_comm, signedInner_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ signedInner_comm (f i) μ

lemma signedInner_self_nonneg (ν : X → ℝ) : 0 ≤ signedInner ν ν :=
  tsum_nonneg fun x ↦ mul_self_nonneg (ν x)

@[simp, grind =] lemma signedInner_self_eq_zero_iff [Finite X] {ν : X → ℝ} :
    signedInner ν ν = 0 ↔ ν = 0 := by
  cases nonempty_fintype X
  rw [signedInner_eq_sum, Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ mul_self_nonneg (ν x)]
  refine ⟨fun h ↦ funext fun x ↦ mul_self_eq_zero.mp (h x (Finset.mem_univ x)), fun h ↦ ?_⟩
  subst h; simp

/-- The $\ell^1$ norm $\|\nu\|_1 = \sum_{x \in X} |\nu(x)|$. -/
noncomputable def signedL1Norm (ν : X → ℝ) : ℝ := ∑' x : X, |ν x|

lemma signedL1Norm_def (ν : X → ℝ) : signedL1Norm ν = ∑' x : X, |ν x| := rfl
lemma signedL1Norm_eq_sum [Fintype X] (ν : X → ℝ) :
    signedL1Norm ν = ∑ x : X, |ν x| := tsum_fintype _
lemma signedL1Norm_nonneg (ν : X → ℝ) : 0 ≤ signedL1Norm ν := tsum_nonneg fun x ↦ abs_nonneg (ν x)
@[simp, grind =] lemma signedL1Norm_zero :
    signedL1Norm (0 : X → ℝ) = 0 := by simp [signedL1Norm_def]
@[simp, grind =] lemma signedL1Norm_neg (ν : X → ℝ) : signedL1Norm (-ν) = signedL1Norm ν := by
  simp [signedL1Norm_def]
@[simp, grind =] lemma signedL1Norm_smul (c : ℝ) (ν : X → ℝ) :
    signedL1Norm (c • ν) = |c| * signedL1Norm ν := by
  simp_rw [signedL1Norm_def, Pi.smul_apply, smul_eq_mul, abs_mul, tsum_mul_left]

lemma signedL1Norm_add_le [Finite X] (μ ν : X → ℝ) :
    signedL1Norm (μ + ν) ≤ signedL1Norm μ + signedL1Norm ν := by
  cases nonempty_fintype X
  simp_rw [signedL1Norm_eq_sum, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ ↦ abs_add_le (μ x) (ν x)

lemma signedL1Norm_sum_le [Finite X] {ι : Type*} (s : Finset ι) (f : ι → X → ℝ) :
    signedL1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, signedL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (signedL1Norm_add_le _ _).trans (add_le_add_right ih _)

@[simp, grind =] lemma signedL1Norm_eq_zero_iff [Finite X] {ν : X → ℝ} :
    signedL1Norm ν = 0 ↔ ν = 0 := by
  cases nonempty_fintype X
  rw [signedL1Norm_eq_sum, Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ abs_nonneg (ν x)]
  refine ⟨fun h ↦ funext fun x ↦ abs_eq_zero.mp (h x (Finset.mem_univ x)), fun h ↦ ?_⟩
  subst h; simp

/-- The $\ell^2$ norm $\|\nu\|_2 = \sqrt{\sum_{x \in X} \nu(x)^2}$. -/
noncomputable def signedL2Norm (ν : X → ℝ) : ℝ := Real.sqrt (∑' x : X, (ν x) ^ 2)

lemma signedL2Norm_def (ν : X → ℝ) : signedL2Norm ν = Real.sqrt (∑' x : X, (ν x) ^ 2) := rfl
lemma signedL2Norm_eq_sqrt_signedInner (ν : X → ℝ) :
    signedL2Norm ν = Real.sqrt (signedInner ν ν) := by
  simp_rw [signedL2Norm_def, signedInner_def, sq]
lemma signedL2Norm_nonneg (ν : X → ℝ) : 0 ≤ signedL2Norm ν := Real.sqrt_nonneg _
@[simp, grind =] lemma signedL2Norm_zero :
    signedL2Norm (0 : X → ℝ) = 0 := by simp [signedL2Norm_def]
@[simp, grind =] lemma signedL2Norm_neg (ν : X → ℝ) : signedL2Norm (-ν) = signedL2Norm ν := by
  simp [signedL2Norm_def]
@[simp, grind =] lemma signedL2Norm_smul (c : ℝ) (ν : X → ℝ) :
    signedL2Norm (c • ν) = |c| * signedL2Norm ν := by
  rw [signedL2Norm_eq_sqrt_signedInner, signedInner_smul_left, signedInner_smul_right,
    ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← signedL2Norm_eq_sqrt_signedInner]
@[simp, grind =] lemma signedL2Norm_sq (ν : X → ℝ) :
    signedL2Norm ν ^ 2 = signedInner ν ν := by
  rw [signedL2Norm_eq_sqrt_signedInner, Real.sq_sqrt (signedInner_self_nonneg ν)]
@[simp, grind =] lemma signedL2Norm_eq_zero_iff [Finite X] {ν : X → ℝ} :
    signedL2Norm ν = 0 ↔ ν = 0 := by
  rw [← sq_eq_zero_iff, signedL2Norm_sq, signedInner_self_eq_zero_iff]

/-- The $\ell^\infty$ norm $\|\nu\|_\infty = \sup (\{0\} \cup \{|\nu(x)| : x \in X\})$. -/
noncomputable def signedLinfNorm (ν : X → ℝ) : ℝ :=
  sSup (insert 0 (Set.range fun x : X ↦ |ν x|))

lemma signedLinfNorm_def (ν : X → ℝ) :
    signedLinfNorm ν = sSup (insert 0 (Set.range fun x : X ↦ |ν x|)) := rfl
lemma signedLinfNorm_nonneg [Finite X] (ν : X → ℝ) : 0 ≤ signedLinfNorm ν :=
  le_csSup ((Set.finite_range _).insert 0).bddAbove (Set.mem_insert 0 _)
lemma abs_le_signedLinfNorm [Finite X] (ν : X → ℝ) (x : X) : |ν x| ≤ signedLinfNorm ν :=
  le_csSup ((Set.finite_range _).insert 0).bddAbove (Set.mem_insert_of_mem 0 ⟨x, rfl⟩)
lemma signedLinfNorm_le_iff [Finite X] {ν : X → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    signedLinfNorm ν ≤ c ↔ ∀ x : X, |ν x| ≤ c := by
  refine ⟨fun h x ↦ (abs_le_signedLinfNorm ν x).trans h,
    fun h ↦ csSup_le (Set.insert_nonempty _ _) ?_⟩
  rintro _ (rfl | ⟨x, rfl⟩); exacts [hc, h x]
@[simp, grind =] lemma signedLinfNorm_zero : signedLinfNorm (0 : X → ℝ) = 0 := by
  apply le_antisymm
  · refine csSup_le (Set.insert_nonempty _ _) ?_; rintro _ (rfl | ⟨x, rfl⟩) <;> simp
  · exact le_csSup ⟨0, by rintro _ (rfl | ⟨x, rfl⟩) <;> simp⟩ (Set.mem_insert 0 _)

/-- The total signed mass $\sum_{x \in X} \nu(x)$. -/
noncomputable def signedTotalMass (ν : X → ℝ) : ℝ := ∑' x : X, ν x

lemma signedTotalMass_def (ν : X → ℝ) : signedTotalMass ν = ∑' x : X, ν x := rfl
lemma signedTotalMass_eq_sum [Fintype X] (ν : X → ℝ) :
    signedTotalMass ν = ∑ x : X, ν x := tsum_fintype _
@[simp, grind =] lemma signedTotalMass_zero : signedTotalMass (0 : X → ℝ) = 0 := by
  simp [signedTotalMass_def]
lemma signedTotalMass_add [Finite X] (μ ν : X → ℝ) :
    signedTotalMass (μ + ν) = signedTotalMass μ + signedTotalMass ν := by
  cases nonempty_fintype X; simp_rw [signedTotalMass_eq_sum, Pi.add_apply, Finset.sum_add_distrib]
@[simp, grind =] lemma signedTotalMass_smul (c : ℝ) (ν : X → ℝ) :
    signedTotalMass (c • ν) = c * signedTotalMass ν := by
  simp_rw [signedTotalMass_def, Pi.smul_apply, smul_eq_mul, tsum_mul_left]
@[simp, grind =] lemma signedTotalMass_neg (ν : X → ℝ) :
    signedTotalMass (-ν) = -signedTotalMass ν := by
  simpa using signedTotalMass_smul (-1 : ℝ) ν
lemma signedTotalMass_sub [Finite X] (μ ν : X → ℝ) :
    signedTotalMass (μ - ν) = signedTotalMass μ - signedTotalMass ν := by
  rw [sub_eq_add_neg, signedTotalMass_add, signedTotalMass_neg, sub_eq_add_neg]

/-- Canonical $\mathbb{R}$-linear equivalence between $X \to \mathbb{R}$ and
`EuclideanSpace ℝ X`. -/
noncomputable def signedEuclideanEquiv (X : Type*) : (X → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ X :=
  (WithLp.linearEquiv 2 ℝ (X → ℝ)).symm

lemma signedEuclideanEquiv_def (X : Type*) :
    signedEuclideanEquiv X = (WithLp.linearEquiv 2 ℝ (X → ℝ)).symm := rfl
@[simp, grind =] lemma signedEuclideanEquiv_apply (ν : X → ℝ) (x : X) :
    (signedEuclideanEquiv X ν).ofLp x = ν x := rfl
@[simp, grind =] lemma signedEuclideanEquiv_symm_apply (w : EuclideanSpace ℝ X) (x : X) :
    (signedEuclideanEquiv X).symm w x = w.ofLp x := rfl

@[simp, grind =]
theorem inner_signedEuclideanEquiv [Fintype X] (μ ν : X → ℝ) :
    inner ℝ (signedEuclideanEquiv X μ) (signedEuclideanEquiv X ν) = signedInner μ ν := by
  rw [PiLp.inner_apply, signedInner_eq_sum]
  exact Finset.sum_congr rfl fun x _ ↦ mul_comm (ν x) (μ x)

@[simp, grind =]
theorem norm_signedEuclideanEquiv [Fintype X] (ν : X → ℝ) :
    ‖signedEuclideanEquiv X ν‖ = signedL2Norm ν := by
  rw [EuclideanSpace.norm_eq, signedL2Norm_def, tsum_fintype]
  exact congr_arg Real.sqrt (Finset.sum_congr rfl fun x _ ↦ by simp [Real.norm_eq_abs, sq_abs])

/-- On a finite type, the $\ell^2$ norm of any signed measure is at most its $\ell^1$ norm. -/
theorem signedL2Norm_le_signedL1Norm [Finite X] (ν : X → ℝ) :
    signedL2Norm ν ≤ signedL1Norm ν := by
  cases nonempty_fintype X
  rw [← sq_le_sq₀ (signedL2Norm_nonneg ν) (signedL1Norm_nonneg ν), signedL2Norm_sq,
    signedInner_eq_sum, signedL1Norm_eq_sum]
  have hsq : ∀ s : Finset X, (∑ x ∈ s, ν x * ν x) ≤ (∑ x ∈ s, |ν x|) ^ 2 := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
      have hprod : 0 ≤ 2 * |ν a| * ∑ x ∈ s, |ν x| :=
        mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
          (Finset.sum_nonneg fun x _ ↦ abs_nonneg _)
      have ha2 : |ν a| ^ 2 = ν a * ν a := by rw [sq_abs, sq]
      linarith
  exact hsq Finset.univ

/-- Cauchy–Schwarz inequality for `signedInner` and `signedL2Norm`. -/
theorem abs_signedInner_le_signedL2Norm_mul [Finite X] (μ ν : X → ℝ) :
    |signedInner μ ν| ≤ signedL2Norm μ * signedL2Norm ν := by
  cases nonempty_fintype X
  rw [← inner_signedEuclideanEquiv, ← norm_signedEuclideanEquiv, ← norm_signedEuclideanEquiv]
  exact abs_real_inner_le_norm _ _

/-- Cauchy–Schwarz upper bound $\|\nu\|_1 \le \sqrt{\mathrm{Nat.card}\,X}\,\|\nu\|_2$. -/
theorem signedL1Norm_le_sqrt_card_mul_signedL2Norm [Finite X] (ν : X → ℝ) :
    signedL1Norm ν ≤ Real.sqrt (Nat.card X : ℝ) * signedL2Norm ν := by
  have hcs := abs_signedInner_le_signedL2Norm_mul (fun _ : X ↦ (1 : ℝ)) (fun x ↦ |ν x|)
  have hin : signedInner (fun _ : X ↦ (1 : ℝ)) (fun x ↦ |ν x|) = signedL1Norm ν := by
    simp [signedInner_def, signedL1Norm_def]
  have h1 : signedL2Norm (fun _ : X ↦ (1 : ℝ)) = Real.sqrt (Nat.card X : ℝ) := by
    cases nonempty_fintype X
    simp [signedL2Norm_def, tsum_fintype, Nat.card_eq_fintype_card]
  have h2 : signedL2Norm (fun x : X ↦ |ν x|) = signedL2Norm ν := by
    simp_rw [signedL2Norm_def, sq_abs]
  rw [hin, abs_of_nonneg (signedL1Norm_nonneg ν), h1, h2] at hcs
  exact hcs

/-- Triangle inequality for `signedL2Norm` on a finite type. -/
theorem signedL2Norm_add_le [Finite X] (μ ν : X → ℝ) :
    signedL2Norm (μ + ν) ≤ signedL2Norm μ + signedL2Norm ν := by
  cases nonempty_fintype X
  rw [← norm_signedEuclideanEquiv, ← norm_signedEuclideanEquiv, ← norm_signedEuclideanEquiv,
    map_add]
  exact norm_add_le _ _

/-- Pythagorean identity for orthogonal signed measures on a finite type. -/
theorem signedL2Norm_add_sq_of_signedInner_eq_zero [Finite X] {μ ν : X → ℝ}
    (h : signedInner μ ν = 0) :
    signedL2Norm (μ + ν) ^ 2 = signedL2Norm μ ^ 2 + signedL2Norm ν ^ 2 := by
  rw [signedL2Norm_sq, signedL2Norm_sq, signedL2Norm_sq, signedInner_add_left,
    signedInner_add_right, signedInner_add_right, signedInner_comm ν μ, h]
  ring

end SignedInnerAndNorms

section PushforwardAndPMF

variable {X Y Z : Type*}

/-- Pushforward $f_* \nu : Y \to \mathbb{R}$ of a signed measure along $f : X \to Y$. -/
noncomputable def signedPushforward (f : X → Y) (ν : X → ℝ) (y : Y) : ℝ :=
  ∑' x : {x : X // f x = y}, ν x.1

lemma signedPushforward_def (f : X → Y) (ν : X → ℝ) :
    signedPushforward f ν = fun y ↦ ∑' x : {x : X // f x = y}, ν x.1 := rfl
@[simp, grind =] lemma signedPushforward_apply (f : X → Y) (ν : X → ℝ) (y : Y) :
    signedPushforward f ν y = ∑' x : {x : X // f x = y}, ν x.1 := rfl

lemma tsum_fiber_eq [Finite X] (f : X → Y) (h : X → ℝ) :
    (∑' y : Y, ∑' x : {x : X // f x = y}, h x.1) = ∑' x : X, h x := by
  have hfin : Finite (Σ y : Y, {x : X // f x = y}) :=
    Finite.of_equiv X (Equiv.sigmaFiberEquiv f).symm
  have hsum : Summable (fun p : (Σ y : Y, {x : X // f x = y}) ↦ h p.2.1) := by
    cases nonempty_fintype (Σ y : Y, {x : X // f x = y})
    exact (hasSum_fintype _).summable
  rw [← hsum.tsum_sigma]
  exact (Equiv.sigmaFiberEquiv f).tsum_eq h

@[simp, grind =] lemma signedPushforward_zero (f : X → Y) :
    signedPushforward f (0 : X → ℝ) = 0 := by
  ext y; rw [signedPushforward_apply]; simp

lemma signedPushforward_add [Finite X] (f : X → Y) (μ ν : X → ℝ) :
    signedPushforward f (μ + ν) = signedPushforward f μ + signedPushforward f ν := by
  ext y; cases nonempty_fintype {x : X // f x = y}
  rw [Pi.add_apply, signedPushforward_apply, signedPushforward_apply, signedPushforward_apply,
    tsum_fintype, tsum_fintype, tsum_fintype, ← Finset.sum_add_distrib]
  rfl

@[simp, grind =] lemma signedPushforward_smul (f : X → Y) (c : ℝ) (ν : X → ℝ) :
    signedPushforward f (c • ν) = c • signedPushforward f ν := by
  ext y
  rw [Pi.smul_apply, signedPushforward_apply, signedPushforward_apply, smul_eq_mul,
    ← tsum_mul_left]
  exact tsum_congr fun x ↦ rfl

@[simp, grind =] lemma signedPushforward_neg (f : X → Y) (ν : X → ℝ) :
    signedPushforward f (-ν) = -signedPushforward f ν := by
  ext y
  rw [Pi.neg_apply, signedPushforward_apply, signedPushforward_apply, ← tsum_neg]
  rfl

lemma signedPushforward_sub [Finite X] (f : X → Y) (μ ν : X → ℝ) :
    signedPushforward f (μ - ν) = signedPushforward f μ - signedPushforward f ν := by
  rw [sub_eq_add_neg, signedPushforward_add, signedPushforward_neg, sub_eq_add_neg]

@[simp, grind =] lemma signedPushforward_id (ν : X → ℝ) : signedPushforward id ν = ν := by
  ext x
  have huniq : Unique {x' : X // id x' = x} := ⟨⟨⟨x, rfl⟩⟩, fun ⟨_, hx'⟩ ↦ Subtype.ext hx'⟩
  rw [signedPushforward_apply, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  have hdef : (default : {x' : X // id x' = x}).1 = x :=
    (default : {x' : X // id x' = x}).2
  rw [hdef]

/-- Pushforward preserves total signed mass on any finite source space. -/
@[simp, grind =]
theorem signedTotalMass_signedPushforward [Finite X] (f : X → Y) (ν : X → ℝ) :
    signedTotalMass (signedPushforward f ν) = signedTotalMass ν := tsum_fiber_eq f ν

/-- Functoriality of pushforward under map composition on a finite source space. -/
theorem signedPushforward_comp [Finite X] (g : Y → Z) (f : X → Y) (ν : X → ℝ) :
    signedPushforward (g ∘ f) ν = signedPushforward g (signedPushforward f ν) := by
  ext z; simp only [signedPushforward_apply, Function.comp_apply]
  let e : (Σ y : {y : Y // g y = z}, {x : X // f x = y.1}) ≃ {x : X // g (f x) = z} :=
    { toFun := fun ⟨y, x⟩ ↦ ⟨x.1, x.2.symm ▸ y.2⟩
      invFun := fun x ↦ ⟨⟨f x.1, x.2⟩, ⟨x.1, rfl⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hfin : Finite (Σ y : {y : Y // g y = z}, {x : X // f x = y.1}) :=
    Finite.of_equiv {x : X // g (f x) = z} e.symm
  have hsum : Summable (fun p : (Σ y : {y : Y // g y = z}, {x : X // f x = y.1}) ↦ ν p.2.1) := by
    cases nonempty_fintype (Σ y : {y : Y // g y = z}, {x : X // f x = y.1})
    exact (hasSum_fintype _).summable
  rw [← hsum.tsum_sigma]
  exact (e.tsum_eq fun x : {x : X // g (f x) = z} ↦ ν x.1).symm

/-- Adjointness of `signedPushforward` and pullback `(· ∘ f)` with respect to
`signedInner` on a finite source space. -/
theorem signedInner_signedPushforward_left [Finite X] (f : X → Y) (ν : X → ℝ) (μ : Y → ℝ) :
    signedInner (signedPushforward f ν) μ = signedInner ν (μ ∘ f) := by
  rw [signedInner_def, signedInner_def]
  have hcongr : ∀ y : Y, signedPushforward f ν y * μ y =
      ∑' x : {x : X // f x = y}, ν x.1 * μ (f x.1) := fun y ↦ by
    rw [signedPushforward_apply, ← tsum_mul_right]
    exact tsum_congr fun x ↦ by rw [x.2]
  simp_rw [hcongr, Function.comp_apply]
  exact tsum_fiber_eq f fun x ↦ ν x * μ (f x)

/-- Pushforward is a contraction in the $\ell^1$ norm on any finite source space. -/
theorem signedL1Norm_signedPushforward_le [Finite X] (f : X → Y) (ν : X → ℝ) :
    signedL1Norm (signedPushforward f ν) ≤ signedL1Norm ν := by
  rw [signedL1Norm_def, signedL1Norm_def, ← tsum_fiber_eq f (fun x ↦ |ν x|)]
  have hsupp₁ : (Function.support fun y : Y ↦ |signedPushforward f ν y|).Finite := by
    refine (Set.finite_range f).subset fun y hy ↦ ?_
    by_contra hyr; apply hy
    have hemp : IsEmpty {x : X // f x = y} := ⟨fun ⟨x, hx⟩ ↦ hyr ⟨x, hx⟩⟩
    simp [signedPushforward_apply]
  have hsupp₂ : (Function.support fun y : Y ↦ ∑' x : {x : X // f x = y}, |ν x.1|).Finite := by
    refine (Set.finite_range f).subset fun y hy ↦ ?_
    by_contra hyr; apply hy
    have hemp : IsEmpty {x : X // f x = y} := ⟨fun ⟨x, hx⟩ ↦ hyr ⟨x, hx⟩⟩
    simp
  refine Summable.tsum_le_tsum (fun y ↦ ?_) (summable_of_hasFiniteSupport hsupp₁)
    (summable_of_hasFiniteSupport hsupp₂)
  cases nonempty_fintype {x : X // f x = y}
  rw [signedPushforward_apply, tsum_fintype, tsum_fintype]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Pushforward of a pointwise nonnegative signed measure cannot decrease its $\ell^2$ norm. -/
theorem signedL2Norm_le_signedPushforward_of_nonneg [Finite X] (f : X → Y) {ν : X → ℝ}
    (hν : ∀ x, 0 ≤ ν x) :
    signedL2Norm ν ≤ signedL2Norm (signedPushforward f ν) := by
  rw [signedL2Norm_def, signedL2Norm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [← tsum_fiber_eq f (fun x ↦ (ν x) ^ 2)]
  have hsupp₁ : (Function.support fun y : Y ↦ ∑' x : {x : X // f x = y}, (ν x.1) ^ 2).Finite := by
    refine (Set.finite_range f).subset fun y hy ↦ ?_
    by_contra hyr; apply hy
    have hemp : IsEmpty {x : X // f x = y} := ⟨fun ⟨x, hx⟩ ↦ hyr ⟨x, hx⟩⟩
    simp
  have hsupp₂ : (Function.support fun y : Y ↦ (signedPushforward f ν y) ^ 2).Finite := by
    refine (Set.finite_range f).subset fun y hy ↦ ?_
    by_contra hyr; apply hy
    have hemp : IsEmpty {x : X // f x = y} := ⟨fun ⟨x, hx⟩ ↦ hyr ⟨x, hx⟩⟩
    simp [signedPushforward_apply]
  refine Summable.tsum_le_tsum (fun y ↦ ?_) (summable_of_hasFiniteSupport hsupp₁)
    (summable_of_hasFiniteSupport hsupp₂)
  have hle := signedL2Norm_le_signedL1Norm (fun x : {x : X // f x = y} ↦ ν x.1)
  have hsq := (sq_le_sq₀ (signedL2Norm_nonneg _) (signedL1Norm_nonneg _)).mpr hle
  rw [signedL2Norm_sq, signedInner_def] at hsq
  simp_rw [← sq] at hsq
  have hl1 : signedL1Norm (fun x : {x : X // f x = y} ↦ ν x.1) = signedPushforward f ν y := by
    rw [signedL1Norm_def, signedPushforward_apply]
    exact tsum_congr fun x ↦ abs_of_nonneg (hν x.1)
  rwa [hl1] at hsq

@[simp, grind =]
theorem toProbDist_map (f : X → Y) (P : PMF X) :
    (P.map f).toProbDist = signedPushforward f P.toProbDist := by
  classical
  ext y
  rw [PMF.toProbDist_apply, PMF.map_apply, signedPushforward_apply]
  have hind : (∑' x : X, if y = f x then P x else 0) = ∑' x : {x : X // f x = y}, P x.1 := by
    have h1 := tsum_subtype {x : X | f x = y} P
    simp only [Set.indicator_apply, Set.mem_ofPred_eq] at h1
    calc
      (∑' x : X, if y = f x then P x else 0) = ∑' x : X, if f x = y then P x else 0 :=
        tsum_congr fun x ↦ by simp [eq_comm]
      _ = ∑' x : {x : X // f x = y}, P x.1 := h1.symm
  rw [hind]
  rw [ENNReal.tsum_toReal_eq (f := fun x : {x : X // f x = y} ↦ P x.1) fun x ↦ P.apply_ne_top x.1]
  exact tsum_congr fun x ↦ (PMF.toProbDist_apply P x.1).symm

@[simp, grind =]
theorem signedL1Norm_toProbDist (P : PMF X) : signedL1Norm P.toProbDist = 1 := by
  rw [signedL1Norm_def]
  have hpos : ∀ x : X, |P.toProbDist x| = (P x).toReal := fun x ↦ by
    rw [abs_of_nonneg (P.toProbDist_nonneg x), PMF.toProbDist_apply]
  simp_rw [hpos, ← ENNReal.tsum_toReal_eq fun x ↦ P.apply_ne_top x, P.tsum_coe, ENNReal.toReal_one]

@[simp, grind =]
theorem signedTotalMass_toProbDist (P : PMF X) : signedTotalMass P.toProbDist = 1 := by
  rw [signedTotalMass_def]
  simp_rw [PMF.toProbDist_apply, ← ENNReal.tsum_toReal_eq fun x ↦ P.apply_ne_top x, P.tsum_coe,
    ENNReal.toReal_one]

theorem signedL2Norm_toProbDist_le_one [Finite X] (P : PMF X) : signedL2Norm P.toProbDist ≤ 1 :=
  (signedL2Norm_le_signedL1Norm P.toProbDist).trans_eq (signedL1Norm_toProbDist P)

theorem signedL2Norm_toProbDist_le_map [Finite X] (f : X → Y) (P : PMF X) :
    signedL2Norm P.toProbDist ≤ signedL2Norm (P.map f).toProbDist := by
  rw [toProbDist_map]
  exact signedL2Norm_le_signedPushforward_of_nonneg f P.toProbDist_nonneg

theorem signedInner_uniformOfFinite_eq_zero_of_signedTotalMass_eq_zero [Nonempty X] [Finite X]
    {ν : X → ℝ} (hν : signedTotalMass ν = 0) :
    signedInner ν (uniformOfFinite X).toProbDist = 0 := by
  rw [signedInner_def]
  simp_rw [toProbDist_uniformOfFinite]
  rw [tsum_mul_right, ← signedTotalMass_def, hν, zero_mul]

theorem signedInner_sub_uniformOfFinite_eq_zero [Nonempty X] [Finite X] (P : PMF X) :
    signedInner (P.toProbDist - (uniformOfFinite X).toProbDist)
      (uniformOfFinite X).toProbDist = 0 := by
  apply signedInner_uniformOfFinite_eq_zero_of_signedTotalMass_eq_zero
  rw [signedTotalMass_sub, signedTotalMass_toProbDist, signedTotalMass_toProbDist, sub_self]

theorem signedL2Norm_sub_uniformOfFinite_le [Nonempty X] [Finite X] (P : PMF X) :
    signedL2Norm (P.toProbDist - (uniformOfFinite X).toProbDist) ≤
      signedL2Norm P.toProbDist := by
  let u := (uniformOfFinite X).toProbDist
  have horth : signedInner (P.toProbDist - u) u = 0 := signedInner_sub_uniformOfFinite_eq_zero P
  have hpyth := signedL2Norm_add_sq_of_signedInner_eq_zero horth
  rw [sub_add_cancel] at hpyth
  rw [← sq_le_sq₀ (signedL2Norm_nonneg _) (signedL2Norm_nonneg _), hpyth]
  linarith [sq_nonneg (signedL2Norm u)]

private lemma sqrt_prod_eq_prod_sqrt {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    Real.sqrt (∏ i ∈ s, a i) = ∏ i ∈ s, Real.sqrt (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.sqrt_mul (ha i (Finset.mem_insert_self i s)),
      ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)]

theorem signedL2Norm_pi_prod [Finite X] (n : ℕ) (μ : Fin n → X → ℝ) :
    signedL2Norm (fun v : Fin n → X ↦ ∏ i : Fin n, μ i (v i)) =
      ∏ i : Fin n, signedL2Norm (μ i) := by
  cases nonempty_fintype X
  simp_rw [signedL2Norm_def, tsum_fintype, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (i : Fin n) (x : X) ↦ μ i x ^ 2)]
  exact sqrt_prod_eq_prod_sqrt Finset.univ _ fun i _ ↦
    Finset.sum_nonneg fun x _ ↦ sq_nonneg (μ i x)

theorem signedL2Norm_pi_const_prod [Finite X] (n : ℕ) (ν : X → ℝ) :
    signedL2Norm (fun v : Fin n → X ↦ ∏ i : Fin n, ν (v i)) = signedL2Norm ν ^ n := by
  rw [signedL2Norm_pi_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem signedL2Norm_toProbDist_prodPMF {ι : Type*} {Θ : ι → Type*} [Fintype ι]
    [∀ i, Fintype (Θ i)] (P : ∀ i, PMF (Θ i)) :
    signedL2Norm (ProbabilityTheory.prodPMF P).toProbDist =
      ∏ i : ι, signedL2Norm (P i).toProbDist := by
  classical
  rw [ProbabilityTheory.toProbDist_prodPMF]
  simp_rw [signedL2Norm_def, ProbabilityTheory.prodTypeDist_apply, tsum_fintype, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (i : ι) (x : Θ i) ↦ (P i).toProbDist x ^ 2)]
  exact sqrt_prod_eq_prod_sqrt Finset.univ _ fun i _ ↦
    Finset.sum_nonneg fun x _ ↦ sq_nonneg ((P i).toProbDist x)

theorem signedL2Norm_toProbDist_prodPMF_fin [Fintype X] (n : ℕ) (P : PMF X) :
    signedL2Norm (ProbabilityTheory.prodPMF fun _ : Fin n ↦ P).toProbDist =
      signedL2Norm P.toProbDist ^ n := by
  rw [signedL2Norm_toProbDist_prodPMF, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end PushforwardAndPMF

section TotalVariation

/-- Discrete total variation distance $d_{\mathrm{TV}}(P, Q) = \sum_{x \in X} |P(x) - Q(x)|$
(unnormalized $\ell^1$ distance, matching Mathlib's `MeasureTheory.tvDist`). -/
noncomputable def pmfTvDist {X : Type*} (P Q : PMF X) : ℝ :=
  signedL1Norm (P.toProbDist - Q.toProbDist)

lemma pmfTvDist_def {X : Type*} (P Q : PMF X) :
    pmfTvDist P Q = signedL1Norm (P.toProbDist - Q.toProbDist) := rfl
lemma pmfTvDist_apply {X : Type*} (P Q : PMF X) :
    pmfTvDist P Q = ∑' x : X, |P.toProbDist x - Q.toProbDist x| := rfl
lemma pmfTvDist_nonneg {X : Type*} (P Q : PMF X) : 0 ≤ pmfTvDist P Q :=
  signedL1Norm_nonneg _
@[simp, grind =] lemma pmfTvDist_self {X : Type*} (P : PMF X) : pmfTvDist P P = 0 := by
  simp [pmfTvDist_def]
lemma pmfTvDist_comm {X : Type*} (P Q : PMF X) : pmfTvDist P Q = pmfTvDist Q P := by
  rw [pmfTvDist_def, pmfTvDist_def, ← signedL1Norm_neg, neg_sub]

theorem pmfTvDist_triangle {X : Type*} [Finite X] (P Q R : PMF X) :
    pmfTvDist P R ≤ pmfTvDist P Q + pmfTvDist Q R := by
  rw [pmfTvDist_def, pmfTvDist_def, pmfTvDist_def]
  have h : P.toProbDist - R.toProbDist =
      (P.toProbDist - Q.toProbDist) + (Q.toProbDist - R.toProbDist) := by abel
  rw [h]; exact signedL1Norm_add_le _ _

theorem pmfTvDist_le_two {X : Type*} [Finite X] (P Q : PMF X) : pmfTvDist P Q ≤ 2 := by
  rw [pmfTvDist_def, sub_eq_add_neg]
  refine (signedL1Norm_add_le _ _).trans ?_
  rw [signedL1Norm_neg, signedL1Norm_toProbDist,
    signedL1Norm_toProbDist]
  norm_num

theorem pmfTvDist_map_le {X Y : Type*} [Finite X] (f : X → Y) (P Q : PMF X) :
    pmfTvDist (P.map f) (Q.map f) ≤ pmfTvDist P Q := by
  rw [pmfTvDist_def, pmfTvDist_def, toProbDist_map, toProbDist_map,
    ← signedPushforward_sub]
  exact signedL1Norm_signedPushforward_le f _

theorem pmfTvDist_eq_tvDist_toMeasure {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P Q : PMF X) :
    pmfTvDist P Q = MeasureTheory.tvDist P.toMeasure Q.toMeasure := by
  rw [pmfTvDist_apply, MeasureTheory.tvDist_eq_tsum_abs_singleton]
  refine tsum_congr fun x ↦ ?_
  rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
    P.toMeasure_apply_singleton x (measurableSet_singleton x),
    Q.toMeasure_apply_singleton x (measurableSet_singleton x),
    PMF.toProbDist_apply, PMF.toProbDist_apply]

end TotalVariation

section IidVecPMF

/-- The i.i.d. product PMF on `Fin n → R` with marginals equal to `μ : PMF R`. -/
noncomputable def iidVecPMF {R : Type*} : (n : ℕ) → PMF R → PMF (Fin n → R)
  | 0, _ => PMF.pure Fin.elim0
  | n + 1, μ => μ.bind fun r ↦ (iidVecPMF n μ).map fun v ↦ Fin.cons r v

@[simp]
lemma iidVecPMF_zero {R : Type*} (μ : PMF R) : iidVecPMF 0 μ = PMF.pure Fin.elim0 := rfl

lemma iidVecPMF_succ {R : Type*} (n : ℕ) (μ : PMF R) :
    iidVecPMF (n + 1) μ = μ.bind fun r ↦ (iidVecPMF n μ).map fun v ↦ Fin.cons r v := rfl

@[simp, grind =]
lemma iidVecPMF_apply {R : Type*} (n : ℕ) (μ : PMF R) (v : Fin n → R) :
    iidVecPMF n μ v = ∏ i : Fin n, μ (v i) := by
  classical
  induction n with
  | zero =>
      have hv : v = Fin.elim0 := Subsingleton.elim v Fin.elim0
      subst hv; simp [iidVecPMF]
  | succ n ih =>
      rw [iidVecPMF, PMF.bind_apply, Fin.prod_univ_succ]
      have hconst : ∀ r : R, ((iidVecPMF n μ).map (Fin.cons r)) v =
          if r = v 0 then iidVecPMF n μ (Fin.tail v) else 0 := fun r ↦ by
        rw [PMF.map_apply]
        by_cases hr : r = v 0
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hr).elim), tsum_eq_single (Fin.tail v)]
          · simp [hr]
          · intro w hw
            have hne : v ≠ Fin.cons r w :=
              fun heq ↦ hw (by simpa using (congr_arg Fin.tail heq).symm)
            simp [hne]
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hr h).elim), tsum_eq_zero_iff.mpr]
          intro w
          have hne : v ≠ Fin.cons r w := fun heq ↦ hr (by simpa using (congr_fun heq 0).symm)
          simp [hne]
      simp_rw [hconst, mul_ite, mul_zero, tsum_ite_eq, ih, Fin.tail_def]

@[grind =]
lemma toProbDist_iidVecPMF {R : Type*} (n : ℕ) (μ : PMF R) (v : Fin n → R) :
    (iidVecPMF n μ).toProbDist v = ∏ i : Fin n, μ.toProbDist (v i) := by
  rw [PMF.toProbDist_apply, iidVecPMF_apply, ENNReal.toReal_prod]; rfl

lemma mem_support_iidVecPMF {R : Type*} (n : ℕ) (μ : PMF R) (v : Fin n → R) :
    v ∈ (iidVecPMF n μ).support ↔ ∀ i : Fin n, v i ∈ μ.support := by
  simp [PMF.mem_support_iff, iidVecPMF_apply, Finset.prod_ne_zero_iff]

end IidVecPMF

end Papers.arxiv_2601_10821
