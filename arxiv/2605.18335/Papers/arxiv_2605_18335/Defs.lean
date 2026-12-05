module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "A Note on Second-Order
   Expected Maximum-Load Bounds for Binary Linear Hashing", arXiv:2605.18335,
   https://arxiv.org/abs/2605.18335. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Core Definitions for Binary Linear Hashing Maximum-Load Bounds

This module defines the basic mathematical objects used throughout the formalization of
Nader H. Bshouty, *A Note on Second-Order Expected Maximum-Load Bounds for Binary Linear Hashing*
(`arXiv:2605.18335`):

- Bucket loads `bucketLoad` ($\mathrm{load}_h(y) = |h^{-1}(y) \cap S|$) and maximum load
  `maxLoad` ($\mathsf{M}(S, h) = \max_{y \in \mathbb{F}_2^\ell} \mathrm{load}_h(y)$) for linear
  maps $h : \mathbb{F}_2^u \to \mathbb{F}_2^\ell$.
- Uniform probability distributions `uniformLinearMap` on all linear maps
  $\mathbb{F}_2^u \to \mathbb{F}_2^\ell$ and `uniformSurjectiveLinearMap` on surjective linear maps
  $\mathbb{F}_2^U \to \mathbb{F}_2^\ell$ ($U \ge \ell$).
- The Euler constant $\gamma = \prod_{j=1}^{\infty}(1 - 2^{-j})$ (`eulerProd`) together with its
  convergence, positivity, and finite-product bounds.
- Partial subspace flags `SubspaceFlag` ($V_0 \le V_1 \le \cdots \le V_k \le \mathbb{F}_2^U$ with
  $\dim V_i = i$), partial coset loads `partialLoad`, exponential potentials `potential`
  ($\Phi_i = \mathbb{E}_{x \in \mathbb{F}_2^U}[b^{S_i(x)}]$), and the uniform flag distribution
  `uniformFlag`.
-/

public section

namespace Papers.arxiv_2605_18335

open scoped BigOperators ENNReal

/-! ### Bucket load and maximum load -/

/-- The load of bucket `y ∈ 𝔽₂^ℓ` under a linear hash map `h : 𝔽₂^u → 𝔽₂^ℓ` on key set `S`,
defined as `|h⁻¹(y) ∩ S|`. -/
def bucketLoad {u ℓ : ℕ} (S : Finset (Fin u → ZMod 2))
    (h : (Fin u → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) (y : Fin ℓ → ZMod 2) : ℕ :=
  (S.filter fun x ↦ h x = y).card

/-- Characterization of `bucketLoad S h y` as the cardinality of the filtered key set. -/
theorem bucketLoad_eq_card_filter {u ℓ : ℕ} (S : Finset (Fin u → ZMod 2))
    (h : (Fin u → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) (y : Fin ℓ → ZMod 2) :
    bucketLoad S h y = (S.filter fun x ↦ h x = y).card := by rfl

/-- The maximum bucket load `M(S, h) = max_{y ∈ 𝔽₂^ℓ} load_h(y)` of a linear hash map `h` on
key set `S`. -/
def maxLoad {u ℓ : ℕ} (S : Finset (Fin u → ZMod 2))
    (h : (Fin u → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) : ℕ :=
  Finset.univ.sup (bucketLoad S h)

/-- Every bucket load is bounded above by the maximum load. -/
theorem bucketLoad_le_maxLoad {u ℓ : ℕ} (S : Finset (Fin u → ZMod 2))
    (h : (Fin u → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) (y : Fin ℓ → ZMod 2) :
    bucketLoad S h y ≤ maxLoad S h :=
  Finset.le_sup (f := bucketLoad S h) (Finset.mem_univ y)

/-- There exists a bin attaining the maximum load. -/
theorem exists_bucketLoad_eq_maxLoad {u ℓ : ℕ} (S : Finset (Fin u → ZMod 2))
    (h : (Fin u → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) :
    ∃ y : Fin ℓ → ZMod 2, bucketLoad S h y = maxLoad S h := by
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (bucketLoad S h)
  exact ⟨y, hy.symm⟩

/-- `maxLoad S h ≤ k` if and only if every bucket has load at most `k`. -/
theorem maxLoad_le_iff {u ℓ : ℕ} (S : Finset (Fin u → ZMod 2))
    (h : (Fin u → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) (k : ℕ) :
    maxLoad S h ≤ k ↔ ∀ y : Fin ℓ → ZMod 2, bucketLoad S h y ≤ k := by
  simp [maxLoad]

/-- `T ≤ maxLoad S h` (in `ℝ`) if and only if some bin has load at least `T`. -/
theorem real_le_maxLoad_iff {u ℓ : ℕ} (S : Finset (Fin u → ZMod 2))
    (h : (Fin u → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) (T : ℝ) :
    T ≤ (maxLoad S h : ℝ) ↔ ∃ y : Fin ℓ → ZMod 2, T ≤ (bucketLoad S h y : ℝ) := by
  constructor
  · intro hT
    obtain ⟨y, hy⟩ := exists_bucketLoad_eq_maxLoad S h
    exact ⟨y, hy.symm ▸ hT⟩
  · rintro ⟨y, hy⟩
    exact hy.trans (Nat.cast_le.mpr (bucketLoad_le_maxLoad S h y))

/-- The empty key set has bucket load `0` everywhere. -/
@[simp]
theorem bucketLoad_empty {u ℓ : ℕ}
    (h : (Fin u → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) (y : Fin ℓ → ZMod 2) :
    bucketLoad (∅ : Finset (Fin u → ZMod 2)) h y = 0 := by
  simp [bucketLoad]

/-- The empty key set has maximum load `0`. -/
@[simp]
theorem maxLoad_empty {u ℓ : ℕ}
    (h : (Fin u → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) :
    maxLoad (∅ : Finset (Fin u → ZMod 2)) h = 0 := by
  simp [maxLoad]

/-- Every bucket load is at most `|S|`. -/
theorem bucketLoad_le_card {u ℓ : ℕ} (S : Finset (Fin u → ZMod 2))
    (h : (Fin u → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) (y : Fin ℓ → ZMod 2) :
    bucketLoad S h y ≤ S.card :=
  Finset.card_filter_le S _

/-- The maximum load is at most `|S|`. -/
theorem maxLoad_le_card {u ℓ : ℕ} (S : Finset (Fin u → ZMod 2))
    (h : (Fin u → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) :
    maxLoad S h ≤ S.card :=
  (maxLoad_le_iff S h S.card).mpr fun y ↦ bucketLoad_le_card S h y

/-- Pushing a key set along an injective linear map preserves bucket loads when composing with
a linear hash map. -/
theorem bucketLoad_image_comp {u U ℓ : ℕ} (S : Finset (Fin u → ZMod 2))
    (f : (Fin u → ZMod 2) →ₗ[ZMod 2] (Fin U → ZMod 2)) (hf : Function.Injective f)
    (H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) (y : Fin ℓ → ZMod 2) :
    bucketLoad (S.image f) H y = bucketLoad S (H.comp f) y := by
  classical
  simp only [bucketLoad, Finset.filter_image]
  exact Finset.card_image_of_injective _ hf

/-- Pushing a key set along an injective linear map preserves the maximum load. -/
theorem maxLoad_image_comp {u U ℓ : ℕ} (S : Finset (Fin u → ZMod 2))
    (f : (Fin u → ZMod 2) →ₗ[ZMod 2] (Fin U → ZMod 2)) (hf : Function.Injective f)
    (H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) :
    maxLoad (S.image f) H = maxLoad S (H.comp f) := by
  simp only [maxLoad]
  congr 1
  ext y
  exact bucketLoad_image_comp S f hf H y

/-- Monotonicity of `bucketLoad` under subset inclusion. -/
@[gcongr]
theorem bucketLoad_mono {u ℓ : ℕ} {S T : Finset (Fin u → ZMod 2)} (hST : S ⊆ T)
    (h : (Fin u → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) (y : Fin ℓ → ZMod 2) :
    bucketLoad S h y ≤ bucketLoad T h y :=
  Finset.card_le_card (Finset.filter_subset_filter _ hST)

/-! ### Uniform distributions on binary linear maps -/

/-- The uniform probability mass function on all `𝔽₂`-linear maps `𝔽₂^u → 𝔽₂^ℓ`, defined by
transporting the uniform distribution on `ℓ × u` binary matrices along `Matrix.toLin'`. -/
noncomputable def uniformLinearMap (u ℓ : ℕ) :
    PMF ((Fin u → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) :=
  (Cslib.Probability.PMF.uniformOfFintype (Matrix (Fin ℓ) (Fin u) (ZMod 2))).map Matrix.toLin'

/-- Characterization of `uniformLinearMap` as the pushforward of the uniform matrix law along
`Matrix.toLin'`. -/
theorem uniformLinearMap_eq_map_toLin' (u ℓ : ℕ) :
    uniformLinearMap u ℓ =
      (Cslib.Probability.PMF.uniformOfFintype (Matrix (Fin ℓ) (Fin u) (ZMod 2))).map
        Matrix.toLin' := by rfl

/-- Every linear map `h : 𝔽₂^u → 𝔽₂^ℓ` has mass `2^{-(ℓ * u)}` under `uniformLinearMap u ℓ`. -/
theorem uniformLinearMap_apply (u ℓ : ℕ)
    (h : (Fin u → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) :
    uniformLinearMap u ℓ h = ((2 : ℝ≥0∞) ^ (ℓ * u))⁻¹ := by
  classical
  have hcard : Fintype.card (Matrix (Fin ℓ) (Fin u) (ZMod 2)) = 2 ^ (ℓ * u) := by
    change Fintype.card (Fin ℓ → Fin u → ZMod 2) = 2 ^ (ℓ * u)
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul, mul_comm]
  rw [uniformLinearMap, PMF.map_apply]
  have huniq : ∀ A : Matrix (Fin ℓ) (Fin u) (ZMod 2),
      A ≠ Matrix.toLin'.symm h →
      (if h = Matrix.toLin' A then
        Cslib.Probability.PMF.uniformOfFintype (Matrix (Fin ℓ) (Fin u) (ZMod 2)) A else 0) = 0 := by
    intro A hA
    have hne : h ≠ Matrix.toLin' A := by
      intro heq
      apply hA
      exact (Matrix.toLin'.symm_apply_eq.mpr heq).symm
    simp [hne]
  rw [tsum_eq_single (Matrix.toLin'.symm h) huniq]
  simp [Cslib.Probability.PMF.uniformOfFintype_apply, hcard]

/-- Every linear map lies in the support of `uniformLinearMap u ℓ`. -/
theorem mem_support_uniformLinearMap (u ℓ : ℕ)
    (h : (Fin u → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) :
    h ∈ (uniformLinearMap u ℓ).support := by
  rw [PMF.mem_support_iff, uniformLinearMap_apply]
  simp [ENNReal.inv_eq_zero, ENNReal.pow_eq_top_iff]

/-- The real probability mass of any linear map under `uniformLinearMap u ℓ`. -/
theorem uniformLinearMap_apply_toReal (u ℓ : ℕ)
    (h : (Fin u → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) :
    (uniformLinearMap u ℓ h).toReal = ((2 : ℝ) ^ (ℓ * u))⁻¹ := by
  rw [uniformLinearMap_apply, ENNReal.toReal_inv, ENNReal.toReal_pow]
  norm_num

/-- Coordinate projection `𝔽₂^U → 𝔽₂^ℓ` keeping the first `ℓ` coordinates when `ℓ ≤ U`. -/
def coordProj {U ℓ : ℕ} (hℓU : ℓ ≤ U) :
    (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) where
  toFun x i := x (Fin.castLE hℓU i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate projection `coordProj hℓU` is surjective whenever `ℓ ≤ U`. -/
theorem coordProj_surjective {U ℓ : ℕ} (hℓU : ℓ ≤ U) :
    Function.Surjective (coordProj hℓU) := by
  intro y
  refine ⟨fun j ↦ if hj : j.val < ℓ then y ⟨j.val, hj⟩ else 0, ?_⟩
  ext i
  simp [coordProj, i.isLt]

/-- Zero-padding coordinate embedding `𝔽₂^u → 𝔽₂^U`. -/
def coordEmbed (u U : ℕ) :
    (Fin u → ZMod 2) →ₗ[ZMod 2] (Fin U → ZMod 2) where
  toFun x i := if hi : i.val < u then x ⟨i.val, hi⟩ else 0
  map_add' x y := by
    ext i
    by_cases hi : i.val < u <;> simp [hi]
  map_smul' c x := by
    ext i
    by_cases hi : i.val < u <;> simp [hi]

/-- Coordinatewise evaluation of `coordEmbed u U`. -/
theorem coordEmbed_apply (u U : ℕ) (x : Fin u → ZMod 2) (i : Fin U) :
    coordEmbed u U x i = if hi : i.val < u then x ⟨i.val, hi⟩ else 0 := by rfl

/-- Zero-padding `coordEmbed u U` is injective whenever `u ≤ U`. -/
theorem coordEmbed_injective {u U : ℕ} (huU : u ≤ U) :
    Function.Injective (coordEmbed u U) := by
  intro x y hxy
  ext i
  have h := congr_fun hxy (Fin.castLE huU i)
  simpa [coordEmbed, i.isLt] using h

/-- There exists a surjective linear map in the support of `uniformLinearMap U ℓ` when `ℓ ≤ U`. -/
theorem exists_surjective_mem_support {U ℓ : ℕ} (hℓU : ℓ ≤ U) :
    ∃ H ∈ {H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) | Function.Surjective H},
      H ∈ (uniformLinearMap U ℓ).support :=
  ⟨coordProj hℓU, coordProj_surjective hℓU, mem_support_uniformLinearMap U ℓ _⟩

/-- The uniform probability mass function on surjective `𝔽₂`-linear maps `𝔽₂^U → 𝔽₂^ℓ` (for
`ℓ ≤ U`), obtained by conditioning `uniformLinearMap U ℓ` on surjectivity. -/
noncomputable def uniformSurjectiveLinearMap (U ℓ : ℕ) (hℓU : ℓ ≤ U) :
    PMF ((Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) :=
  (uniformLinearMap U ℓ).filter {H | Function.Surjective H} (exists_surjective_mem_support hℓU)

/-- Characterization of `uniformSurjectiveLinearMap` as `uniformLinearMap` conditioned on
surjectivity. -/
theorem uniformSurjectiveLinearMap_eq_filter {U ℓ : ℕ} (hℓU : ℓ ≤ U) :
    uniformSurjectiveLinearMap U ℓ hℓU =
      (uniformLinearMap U ℓ).filter {H | Function.Surjective H}
        (exists_surjective_mem_support hℓU) := by rfl

/-- Law-of-total-probability decomposition separating non-surjective maps from surjective maps. -/
theorem uniformLinearMap_toOuterMeasure_le_nonSurj_add_surj {U ℓ : ℕ} (hℓU : ℓ ≤ U)
    (E : Set ((Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2))) :
    ((uniformLinearMap U ℓ).toOuterMeasure E).toReal ≤
      ((uniformLinearMap U ℓ).toOuterMeasure {H | ¬ Function.Surjective H}).toReal +
        ((uniformSurjectiveLinearMap U ℓ hℓU).toOuterMeasure E).toReal := by
  classical
  let p := uniformLinearMap U ℓ
  let S : Set ((Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) := {H | Function.Surjective H}
  have hS_pos : 0 < (p.toOuterMeasure S).toReal :=
    (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff p S).mpr
      (exists_surjective_mem_support hℓU)
  have hS_le : (p.toOuterMeasure S).toReal ≤ 1 := by
    have h1 := Cslib.Probability.PMF.toOuterMeasure_le_one p S
    exact (ENNReal.toReal_le_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top p S)
      ENNReal.one_ne_top).mpr h1
  have hfinite : Finite ((Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) :=
    Finite.of_equiv (Matrix (Fin ℓ) (Fin U) (ZMod 2)) Matrix.toLin'.toEquiv
  let _ : Fintype ((Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) := Fintype.ofFinite _
  have hreal_split : (p.toOuterMeasure E).toReal ≤
      (p.toOuterMeasure Sᶜ).toReal + (p.toOuterMeasure (E ∩ S)).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal p E,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal p Sᶜ,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal p (E ∩ S),
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun H _ ↦ ?_
    by_cases hE : H ∈ E <;> by_cases hS : H ∈ S
    · have hES : H ∈ E ∩ S := ⟨hE, hS⟩
      have hSc : H ∉ Sᶜ := fun h ↦ h hS
      simp [hE, hES, hSc]
    · have hES : H ∉ E ∩ S := fun h ↦ hS h.2
      have hSc : H ∈ Sᶜ := hS
      simp [hE, hES, hSc]
    · have hES : H ∉ E ∩ S := fun h ↦ hE h.1
      have hSc : H ∉ Sᶜ := fun h ↦ h hS
      simp [hE, hES, hSc]
    · have hES : H ∉ E ∩ S := fun h ↦ hE h.1
      have hSc : H ∈ Sᶜ := hS
      simp only [hE, hES, hSc, ↓reduceIte, add_zero]
      exact ENNReal.toReal_nonneg
  have hcond : (p.toOuterMeasure (E ∩ S)).toReal =
      (p.toOuterMeasure S).toReal *
        ((uniformSurjectiveLinearMap U ℓ hℓU).toOuterMeasure E).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal p (E ∩ S),
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal (uniformSurjectiveLinearMap U ℓ hℓU) E,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    have hfilt :=
      Cslib.Probability.PMF.filter_apply_toReal p S (exists_surjective_mem_support hℓU) H
    by_cases hE : H ∈ E <;> by_cases hS : H ∈ S
    · have hES : H ∈ E ∩ S := ⟨hE, hS⟩
      simp only [hES, hE, ↓reduceIte]
      unfold uniformSurjectiveLinearMap
      change (p H).toReal = (p.toOuterMeasure S).toReal *
        ((p.filter S (exists_surjective_mem_support hℓU)) H).toReal
      rw [hfilt]
      simp only [hS, ↓reduceIte, mul_div_cancel₀ _ hS_pos.ne']
    · have hES : H ∉ E ∩ S := fun h ↦ hS h.2
      simp only [hES, hE, ↓reduceIte]
      unfold uniformSurjectiveLinearMap
      change (0 : ℝ) = (p.toOuterMeasure S).toReal *
        ((p.filter S (exists_surjective_mem_support hℓU)) H).toReal
      rw [hfilt]
      simp only [hS, ↓reduceIte, mul_zero]
    · have hES : H ∉ E ∩ S := fun h ↦ hE h.1
      simp only [hES, hE, ↓reduceIte, mul_zero]
    · have hES : H ∉ E ∩ S := fun h ↦ hE h.1
      simp only [hES, hE, ↓reduceIte, mul_zero]
  have hcond_le : (p.toOuterMeasure (E ∩ S)).toReal ≤
      ((uniformSurjectiveLinearMap U ℓ hℓU).toOuterMeasure E).toReal := by
    rw [hcond]
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg hS_le
  have hSc : Sᶜ = {H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) | ¬ Function.Surjective H} :=
    rfl
  calc (p.toOuterMeasure E).toReal
      ≤ (p.toOuterMeasure Sᶜ).toReal + (p.toOuterMeasure (E ∩ S)).toReal := hreal_split
    _ ≤ (p.toOuterMeasure Sᶜ).toReal +
          ((uniformSurjectiveLinearMap U ℓ hℓU).toOuterMeasure E).toReal := by linarith
    _ = ((uniformLinearMap U ℓ).toOuterMeasure {H | ¬ Function.Surjective H}).toReal +
          ((uniformSurjectiveLinearMap U ℓ hℓU).toOuterMeasure E).toReal := by rw [hSc]

/-! ### The Euler constant `γ = ∏_{j=1}^∞ (1 - 2^{-j})` -/

/-- The Euler product constant `γ = ∏_{j=1}^∞ (1 - 2^{-j})`. -/
noncomputable def eulerProd : ℝ :=
  ∏' j : ℕ, (1 - (1 / 2 : ℝ) ^ (j + 1))

/-- Elementary Weierstrass product lower bound: for `0 ≤ x_i ≤ 1`,
`1 - ∑ x_i ≤ ∏ (1 - x_i)`. -/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a t)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a t)
    have iht := ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))
    have hsum_nonneg : 0 ≤ ∑ i ∈ t, f i :=
      Finset.sum_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have h1 : (1 - f a) * (1 - ∑ i ∈ t, f i) ≤ (1 - f a) * ∏ i ∈ t, (1 - f i) :=
      mul_le_mul_of_nonneg_left iht (by linarith)
    nlinarith

/-- Lower bound for partial products of `eulerProd`: `1 / 4 ≤ ∏_{j=0}^{N-1} (1 - 2^{-(j+1)})`. -/
theorem quarter_le_prod_one_sub_half_pow (N : ℕ) :
    (1 / 4 : ℝ) ≤ ∏ j ∈ Finset.range N, (1 - (1 / 2 : ℝ) ^ (j + 1)) := by
  cases N with
  | zero => norm_num
  | succ m =>
    rw [Finset.prod_range_succ']
    have hfirst : (1 : ℝ) - (1 / 2 : ℝ) ^ (0 + 1) = 1 / 2 := by norm_num
    rw [hfirst]
    have hsum : ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 1 + 1) ≤ 1 / 2 := by
      have hgeom : ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 1 + 1) =
          (1 / 4 : ℝ) * ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hgeom, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
      have hrewrite : (1 / 4 : ℝ) * (((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1)) =
          1 / 2 - (1 / 2) * (1 / 2 : ℝ) ^ m := by ring
      linarith
    have hprod := one_sub_sum_le_prod_one_sub (Finset.range m)
      (f := fun k ↦ (1 / 2 : ℝ) ^ (k + 1 + 1))
      (fun _ _ ↦ by positivity)
      (fun k _ ↦ pow_le_one₀ (by positivity) (by norm_num))
    linarith

/-- The infinite product defining `eulerProd` is multipliable. -/
theorem multipliable_eulerProd :
    Multipliable (fun j : ℕ ↦ (1 : ℝ) - (1 / 2 : ℝ) ^ (j + 1)) := by
  have hlog_summable : Summable (fun j : ℕ ↦ Real.log (1 - (1 / 2 : ℝ) ^ (j + 1))) := by
    refine Summable.of_norm_bounded (g := fun j : ℕ ↦ (2 : ℝ) * (1 / 2 : ℝ) ^ (j + 1)) ?_ ?_
    · exact ((summable_geometric_two.comp_injective Nat.succ_injective).mul_left 2)
    · intro j
      set x : ℝ := (1 / 2 : ℝ) ^ (j + 1)
      have hx_pos : 0 < x := by positivity
      have hx_le : x ≤ 1 / 2 := by
        simpa [x] using pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) (Nat.succ_le_succ (Nat.zero_le j))
      have h1x_pos : 0 < 1 - x := by linarith
      have hlog_neg : Real.log (1 - x) ≤ 0 := Real.log_nonpos h1x_pos.le (by linarith)
      rw [Real.norm_eq_abs, abs_of_nonpos hlog_neg]
      have hmul : 1 ≤ (1 + 2 * x) * (1 - x) := by nlinarith
      have hinv : (1 - x)⁻¹ ≤ 1 + 2 * x := by
        rw [inv_le_iff_one_le_mul₀ h1x_pos]
        exact hmul
      calc -Real.log (1 - x) = Real.log (1 - x)⁻¹ := (Real.log_inv (1 - x)).symm
        _ ≤ Real.log (1 + 2 * x) := Real.log_le_log (inv_pos.mpr h1x_pos) hinv
        _ ≤ (1 + 2 * x) - 1 := Real.log_le_sub_one_of_pos (by linarith)
        _ = 2 * x := by ring
  have hprod := hlog_summable.hasSum.rexp
  have hfun : (Real.exp ∘ fun j : ℕ ↦ Real.log (1 - (1 / 2 : ℝ) ^ (j + 1))) =
      (fun j : ℕ ↦ (1 : ℝ) - (1 / 2 : ℝ) ^ (j + 1)) := by
    ext j
    have hx_le : (1 / 2 : ℝ) ^ (j + 1) ≤ 1 / 2 := by
      simpa using pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (Nat.succ_le_succ (Nat.zero_le j))
    exact Real.exp_log (by linarith)
  rw [hfun] at hprod
  exact hprod.multipliable

/-- The partial products `∏_{j=0}^{N-1} (1 - 2^{-(j+1)})` converge to `eulerProd`. -/
theorem tendsto_prod_eulerProd :
    Filter.Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range N, (1 - (1 / 2 : ℝ) ^ (j + 1)))
      Filter.atTop (nhds eulerProd) :=
  multipliable_eulerProd.hasProd.tendsto_prod_nat

/-- `eulerProd` is bounded below by `1 / 4`. -/
theorem quarter_le_eulerProd : (1 / 4 : ℝ) ≤ eulerProd :=
  ge_of_tendsto tendsto_prod_eulerProd
    (Filter.Eventually.of_forall quarter_le_prod_one_sub_half_pow)

/-- `eulerProd` is strictly positive. -/
theorem eulerProd_pos : 0 < eulerProd := by
  linarith [quarter_le_eulerProd]

/-- Every finite prefix product `∏_{j=0}^{N-1} (1 - 2^{-(j+1)})` is at least `eulerProd`. -/
theorem eulerProd_le_prod_range (N : ℕ) :
    eulerProd ≤ ∏ j ∈ Finset.range N, (1 - (1 / 2 : ℝ) ^ (j + 1)) := by
  have hanti : Antitone (fun n : ℕ ↦ ∏ j ∈ Finset.range n, (1 - (1 / 2 : ℝ) ^ (j + 1))) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    rw [Finset.prod_range_succ]
    have hnonneg : 0 ≤ ∏ j ∈ Finset.range n, (1 - (1 / 2 : ℝ) ^ (j + 1)) := by
      linarith [quarter_le_prod_one_sub_half_pow n]
    have hle1 : 1 - (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := by
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
      linarith
    exact mul_le_of_le_one_right hnonneg hle1
  exact le_of_tendsto tendsto_prod_eulerProd
    (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ hanti hn⟩)

/-- `eulerProd ≤ 1`. -/
theorem eulerProd_le_one : eulerProd ≤ 1 := by
  simpa using eulerProd_le_prod_range 0

/-! ### Partial subspace flags and exponential potential -/

/-- A partial flag `V 0 ≤ V 1 ≤ ⋯ ≤ V k` of subspaces of `𝔽₂^U` with `dim (V i) = i`. -/
@[ext]
structure SubspaceFlag (U k : ℕ) where
  /-- The `i`-dimensional subspace at step `i` of the flag. -/
  subspace : Fin (k + 1) → Submodule (ZMod 2) (Fin U → ZMod 2)
  /-- Successive subspaces are nested: `V i ≤ V (i + 1)`. -/
  mono : ∀ i : Fin k, subspace i.castSucc ≤ subspace i.succ
  /-- The `i`-th subspace has `𝔽₂`-dimension `i`. -/
  finrank_eq : ∀ i : Fin (k + 1), Module.finrank (ZMod 2) (subspace i) = i.val

/-- Every `SubspaceFlag U k` is finite as a type. -/
instance instFiniteSubspaceFlag (U k : ℕ) : Finite (SubspaceFlag U k) := by
  refine Finite.of_injective (fun V : SubspaceFlag U k ↦ V.subspace) ?_
  intro V₁ V₂ h
  exact SubspaceFlag.ext h

/-- The discrete measurable space on `SubspaceFlag U k`. -/
instance instMeasurableSpaceSubspaceFlag (U k : ℕ) : MeasurableSpace (SubspaceFlag U k) := ⊤

/-- `SubspaceFlag U k` carries the discrete measurable space. -/
instance instDiscreteMeasurableSpaceSubspaceFlag (U k : ℕ) :
    DiscreteMeasurableSpace (SubspaceFlag U k) := ⟨fun _ ↦ trivial⟩

/-- Monotonicity of subspaces across arbitrary indices in a flag. -/
theorem SubspaceFlag.subspace_mono {U k : ℕ} (V : SubspaceFlag U k) {i j : Fin (k + 1)}
    (hij : i ≤ j) : V.subspace i ≤ V.subspace j := by
  have h : ∀ (b : ℕ) (hb : b < k + 1), i.val ≤ b → V.subspace i ≤ V.subspace ⟨b, hb⟩ := by
    intro b
    induction b with
    | zero =>
      intro hb hi0
      have hi : i = ⟨0, hb⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi0)
      exact hi ▸ le_rfl
    | succ b ih =>
      intro hb hib
      rcases Nat.eq_or_lt_of_le hib with heq | hlt
      · have hi : i = ⟨b + 1, hb⟩ := Fin.ext heq
        exact hi ▸ le_rfl
      · have hle : i.val ≤ b := Nat.lt_succ_iff.mp hlt
        have hb' : b < k + 1 := Nat.lt_of_succ_lt hb
        have hbk : b < k := Nat.lt_of_succ_lt_succ hb
        have hstep := V.mono ⟨b, hbk⟩
        exact (ih hb' hle).trans hstep
  exact h j.val j.isLt hij

/-- The bottom subspace `V 0` of any flag is `⊥`. -/
theorem SubspaceFlag.subspace_zero {U k : ℕ} (V : SubspaceFlag U k) :
    V.subspace 0 = ⊥ := by
  exact Submodule.finrank_eq_zero.mp (V.finrank_eq 0)

/-- The standard coordinate subspace of `𝔽₂^U` spanned by the first `i` coordinates. -/
def coordSubspace (U i : ℕ) : Submodule (ZMod 2) (Fin U → ZMod 2) where
  carrier := {x | ∀ j : Fin U, i ≤ j.val → x j = 0}
  add_mem' hx hy j hj := by simp [hx j hj, hy j hj]
  zero_mem' _ _ := rfl
  smul_mem' c _ hx j hj := by simp [hx j hj]

/-- Membership criterion for `coordSubspace U i`. -/
theorem mem_coordSubspace_iff {U i : ℕ} {x : Fin U → ZMod 2} :
    x ∈ coordSubspace U i ↔ ∀ j : Fin U, i ≤ j.val → x j = 0 := by rfl

/-- The standard coordinate subspace `coordSubspace U i` has dimension `i` when `i ≤ U`. -/
theorem finrank_coordSubspace {U i : ℕ} (hiU : i ≤ U) :
    Module.finrank (ZMod 2) (coordSubspace U i) = i := by
  let e : (Fin i → ZMod 2) ≃ₗ[ZMod 2] coordSubspace U i :=
    { toFun := fun v ↦ ⟨coordEmbed i U v, fun j hj ↦ by
        simp [coordEmbed, Nat.not_lt.mpr hj]⟩
      invFun := fun x j ↦ x.val (Fin.castLE hiU j)
      map_add' := fun x y ↦ by
        ext j
        by_cases hj : j.val < i <;> simp [coordEmbed, hj]
      map_smul' := fun c x ↦ by
        ext j
        by_cases hj : j.val < i <;> simp [coordEmbed, hj]
      left_inv := fun v ↦ by ext j; simp [coordEmbed, j.isLt]
      right_inv := fun x ↦ by
        ext j
        by_cases hj : j.val < i
        · simp [coordEmbed, hj]
        · simp [coordEmbed, hj, x.property j (Nat.not_lt.mp hj)] }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

/-- `SubspaceFlag U k` is nonempty whenever `k ≤ U`. -/
theorem nonempty_subspaceFlag {U k : ℕ} (hkU : k ≤ U) : Nonempty (SubspaceFlag U k) := by
  refine ⟨⟨fun i ↦ coordSubspace U i.val, ?_, ?_⟩⟩
  · intro i x hx j hj
    have hstep : i.castSucc.val ≤ j.val := by
      simp only [Fin.val_castSucc]
      have : i.val + 1 ≤ j.val := by simpa [Fin.val_succ] using hj
      omega
    exact hx j hstep
  · intro i
    exact finrank_coordSubspace (by omega)

/-- The uniform probability mass function on all partial flags `SubspaceFlag U k` (`k ≤ U`). -/
noncomputable def uniformFlag (U k : ℕ) (hkU : k ≤ U) : PMF (SubspaceFlag U k) :=
  let _ : Fintype (SubspaceFlag U k) := Fintype.ofFinite _
  let _ : Nonempty (SubspaceFlag U k) := nonempty_subspaceFlag hkU
  Cslib.Probability.PMF.uniformOfFintype (SubspaceFlag U k)

/-- Every flag has mass `(Nat.card (SubspaceFlag U k))⁻¹` under `uniformFlag`. -/
theorem uniformFlag_apply {U k : ℕ} (hkU : k ≤ U) (V : SubspaceFlag U k) :
    uniformFlag U k hkU V = (Nat.card (SubspaceFlag U k) : ℝ≥0∞)⁻¹ := by
  simp only [uniformFlag, Cslib.Probability.PMF.uniformOfFintype_apply]
  congr 2
  let _ : Fintype (SubspaceFlag U k) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]

/-- Partial bucket load `S_i(x) = |(x + V) ∩ S|` of a coset of a subspace `V ≤ 𝔽₂^U`. -/
noncomputable def partialLoad {U : ℕ} (S : Finset (Fin U → ZMod 2))
    (V : Submodule (ZMod 2) (Fin U → ZMod 2)) (x : Fin U → ZMod 2) : ℕ := by
  classical
  exact (S.filter fun z ↦ z - x ∈ V).card

/-- Characterization of `partialLoad S V x` as the cardinality of the filtered key set. -/
theorem partialLoad_eq_card_filter {U : ℕ} (S : Finset (Fin U → ZMod 2))
    (V : Submodule (ZMod 2) (Fin U → ZMod 2)) (x : Fin U → ZMod 2)
    [DecidablePred fun z : Fin U → ZMod 2 ↦ z - x ∈ V] :
    partialLoad S V x = (S.filter fun z ↦ z - x ∈ V).card := by
  unfold partialLoad
  congr 1
  ext z
  simp

/-- The partial load `S_i(x)` depends only on the coset `x + V`. -/
theorem partialLoad_eq_of_sub_mem {U : ℕ} (S : Finset (Fin U → ZMod 2))
    (V : Submodule (ZMod 2) (Fin U → ZMod 2)) {x y : Fin U → ZMod 2} (hxy : y - x ∈ V) :
    partialLoad S V y = partialLoad S V x := by
  classical
  simp only [partialLoad]
  congr 1
  ext z
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  constructor
  · intro hzy
    have hsum : (z - y) + (y - x) = z - x := by abel
    rw [← hsum]
    exact V.add_mem hzy hxy
  · intro hzx
    have hdiff : (z - x) - (y - x) = z - y := by abel
    rw [← hdiff]
    exact V.sub_mem hzx hxy

/-- At `V = ⊥`, the partial load `partialLoad S ⊥ x` is the indicator of `x ∈ S`. -/
theorem partialLoad_bot {U : ℕ} (S : Finset (Fin U → ZMod 2)) (x : Fin U → ZMod 2) :
    partialLoad S ⊥ x = if x ∈ S then 1 else 0 := by
  classical
  simp only [partialLoad, Submodule.mem_bot, sub_eq_zero]
  by_cases hx : x ∈ S
  · have hfilt : S.filter (fun z ↦ z = x) = {x} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hx, h⟩⟩
    simp [hx, hfilt]
  · have hfilt : S.filter (fun z ↦ z = x) = ∅ := by
      ext z
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hz hzx
      exact hx (hzx ▸ hz)
    simp [hx, hfilt]

/-- For a linear map `H`, the partial load of `x + ker H` equals the bucket load of `H x`. -/
theorem partialLoad_ker {U ℓ : ℕ} (S : Finset (Fin U → ZMod 2))
    (H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) (x : Fin U → ZMod 2) :
    partialLoad S (LinearMap.ker H) x = bucketLoad S H (H x) := by
  classical
  simp only [partialLoad, bucketLoad, LinearMap.mem_ker, map_sub, sub_eq_zero]

/-- The exponential potential `Φ_V(S, b) = (1 / 2^U) ∑_{x ∈ 𝔽₂^U} b^{|(x + V) ∩ S|}` of a
subspace `V ≤ 𝔽₂^U`. -/
noncomputable def subspacePotential {U : ℕ} (S : Finset (Fin U → ZMod 2)) (b : ℝ)
    (V : Submodule (ZMod 2) (Fin U → ZMod 2)) : ℝ :=
  ((2 : ℝ) ^ U)⁻¹ * ∑ x : Fin U → ZMod 2, b ^ (partialLoad S V x)

/-- Formula for `subspacePotential` as the uniform average over `𝔽₂^U`. -/
theorem subspacePotential_eq {U : ℕ} (S : Finset (Fin U → ZMod 2)) (b : ℝ)
    (V : Submodule (ZMod 2) (Fin U → ZMod 2)) :
    subspacePotential S b V = ((2 : ℝ) ^ U)⁻¹ * ∑ x : Fin U → ZMod 2, b ^ (partialLoad S V x) := by
  rfl

/-- The step-`i` exponential potential `Φ_i` along a partial flag `V : SubspaceFlag U k`. -/
noncomputable def potential {U k : ℕ} (S : Finset (Fin U → ZMod 2)) (b : ℝ)
    (i : Fin (k + 1)) (V : SubspaceFlag U k) : ℝ :=
  subspacePotential S b (V.subspace i)

/-- The step-`i` potential equals the subspace potential of `V.subspace i`. -/
theorem potential_eq {U k : ℕ} (S : Finset (Fin U → ZMod 2)) (b : ℝ)
    (i : Fin (k + 1)) (V : SubspaceFlag U k) :
    potential S b i V = subspacePotential S b (V.subspace i) := by rfl

/-- The exponential potential is always nonnegative for `b ≥ 0`. -/
theorem subspacePotential_nonneg {U : ℕ} (S : Finset (Fin U → ZMod 2)) {b : ℝ} (hb : 0 ≤ b)
    (V : Submodule (ZMod 2) (Fin U → ZMod 2)) :
    0 ≤ subspacePotential S b V := by
  unfold subspacePotential
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hb _)

/-- The step-`i` potential is always nonnegative for `b ≥ 0`. -/
theorem potential_nonneg {U k : ℕ} (S : Finset (Fin U → ZMod 2)) {b : ℝ} (hb : 0 ≤ b)
    (i : Fin (k + 1)) (V : SubspaceFlag U k) :
    0 ≤ potential S b i V :=
  subspacePotential_nonneg S hb (V.subspace i)

/-- Initial potential identity `Φ_0 = 1 + (|S| / 2^U) (b - 1)`. -/
theorem potential_zero_eq {U k : ℕ} (S : Finset (Fin U → ZMod 2)) (b : ℝ)
    (V : SubspaceFlag U k) :
    potential S b 0 V = 1 + (S.card : ℝ) / (2 : ℝ) ^ U * (b - 1) := by
  classical
  unfold potential subspacePotential
  rw [V.subspace_zero]
  have hsum : ∑ x : Fin U → ZMod 2, b ^ partialLoad S ⊥ x =
      ((2 : ℝ) ^ U - S.card) + S.card * b := by
    have hcard : (Finset.univ : Finset (Fin U → ZMod 2)).card = 2 ^ U := by
      simp [ZMod.card]
    have hsplit : ∑ x : Fin U → ZMod 2, b ^ partialLoad S ⊥ x =
        ∑ x : Fin U → ZMod 2, (if x ∈ S then b else 1) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [partialLoad_bot]
      split_ifs <;> simp
    rw [hsplit, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      mul_one]
    have hS : (Finset.univ.filter (fun x : Fin U → ZMod 2 ↦ x ∈ S)) = S := by
      ext x; simp
    have hSc : (Finset.univ.filter (fun x : Fin U → ZMod 2 ↦ x ∉ S)).card = 2 ^ U - S.card := by
      have hcompl := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin U → ZMod 2))) (p := fun x ↦ x ∈ S)
      rw [hS, hcard] at hcompl
      omega
    have hle : S.card ≤ 2 ^ U := by
      rw [← hcard]
      exact Finset.card_le_univ S
    rw [hS, hSc, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [hsum]
  have hpow_ne : ((2 : ℝ) ^ U) ≠ 0 := by positivity
  field_simp [hpow_ne]
  ring

end Papers.arxiv_2605_18335
