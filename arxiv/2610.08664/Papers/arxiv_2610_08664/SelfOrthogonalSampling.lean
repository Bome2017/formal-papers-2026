module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin R. Albrecht, Benjamin Benčina,
   Russell W. F. Lai, "Algorithms for Sampling Self-Orthogonal and Totally Self-Orthogonal Codes
   in Odd Characteristic", arXiv:2610.08664 (v1), https://arxiv.org/abs/2610.08664. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_08664.RegularPlanes
public import Papers.arxiv_2610_08664.SampleLCD

import Mathlib.Tactic.Ring

/-!
# Self-Orthogonal Vector Sampling and Hollow-Code Extension Uniformity

Formalizes Sections 3.3.3 (`def:algo:sso`, `fig:algo:sso`, `lem:algo:sso`) and 3.3.4
(`lem:hollow:unif`) of Albrecht–Benčina–Lai (`arXiv:2610.08664v1`, plus `hollow.py` L135–190)
under standard Lean axioms:

1. **Variety and hull finsets**: `soVarietyFinset`, `hullFinset`, and rejection/conditioning
   helpers reusing `retryPMF` and `condSomePMF` from `Papers.«arxiv-2610.08664».SampleLCD`.
2. **`SampleSelfOrthogonal` (`lem:algo:sso`)**: given a full-row-rank matrix `A` with
   `2 ≤ (A * Aᵀ).rank`, runs `findPlaneH` on the last two rows. On `none` (anisotropic
   codimension-2 case), samples uniformly from `hullFinset A.generatedBy`; on `some G`, samples
   prefixes `c : Fin (k - 2) → K`, accepts with probability `|rs| / (2q - 1)`, and draws from
   the affine conic solutions `ssoConicSolutions`, up to `n` trials (`retryPMF`). Proves support
   soundness, exact failure-probability upper bounds `≤ (q / (2q - 1)) ^ n < 2 ^ (-n / 2)`, and
   exact uniformity on `soVarietyFinset A.generatedBy`.
3. **One-step hollow-code uniformity (`lem:hollow:unif`)**: defines `dualSoDiffHullFinset`,
   proves the exact code-independent fiber cardinality and empty-fiber criterion, defines
   `extendHollowMatStep`, and proves `extendHollowMatStep ... = typedHollowMatPMF ...`.

## Source correspondence

* `self-orthogonal.tex` (`arXiv:2610.08664v1`), `hollow.py`:
  `\label{def:algo:sso}`, `\label{fig:algo:sso}`, `\label{lem:algo:sso}`, `\label{lem:hollow:unif}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_08664

open Matrix Submodule
open scoped Matrix BigOperators ENNReal NNReal

/-! ### 1. Variety, Hull Finsets, and PMF Helpers -/

section VarietyAndHullFinsets

/-- The finite set of self-orthogonal vectors in a linear code `C ≤ (Fin n → K)`. -/
def soVarietyFinset {K : Type*} [CommRing K] [Fintype K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : Finset (Fin n → K) := by
  classical exact Finset.univ.filter fun v ↦ v ∈ soVariety C

/-- Definitional expansion of `soVarietyFinset`. -/
theorem soVarietyFinset_def {K : Type*} [CommRing K] [Fintype K] {n : ℕ}
    (C : Submodule K (Fin n → K)) :
    soVarietyFinset C = by classical exact Finset.univ.filter fun v ↦ v ∈ soVariety C := by
  classical exact soVarietyFinset.eq_def C

/-- Membership characterization for `soVarietyFinset`. -/
@[simp, grind =] theorem mem_soVarietyFinset {K : Type*} [CommRing K] [Fintype K] {n : ℕ}
    {C : Submodule K (Fin n → K)} {v : Fin n → K} :
    v ∈ soVarietyFinset C ↔ v ∈ soVariety C := by classical simp [soVarietyFinset_def]

/-- `0` always belongs to `soVarietyFinset C`. -/
theorem zero_mem_soVarietyFinset {K : Type*} [CommRing K] [Fintype K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : (0 : Fin n → K) ∈ soVarietyFinset C :=
  mem_soVarietyFinset.mpr (zero_mem_soVariety C)

/-- `soVarietyFinset C` is always nonempty. -/
theorem nonempty_soVarietyFinset {K : Type*} [CommRing K] [Fintype K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : (soVarietyFinset C).Nonempty :=
  ⟨0, zero_mem_soVarietyFinset C⟩

/-- The finite set of vectors in the Euclidean hull `C.euclideanHull`. -/
def hullFinset {K : Type*} [CommRing K] [Fintype K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : Finset (Fin n → K) := by
  classical exact Finset.univ.filter fun v ↦ v ∈ C.euclideanHull

/-- Definitional expansion of `hullFinset`. -/
theorem hullFinset_def {K : Type*} [CommRing K] [Fintype K] {n : ℕ}
    (C : Submodule K (Fin n → K)) :
    hullFinset C = by classical exact Finset.univ.filter fun v ↦ v ∈ C.euclideanHull := by
  classical exact hullFinset.eq_def C

/-- Membership characterization for `hullFinset`. -/
@[simp, grind =] theorem mem_hullFinset {K : Type*} [CommRing K] [Fintype K] {n : ℕ}
    {C : Submodule K (Fin n → K)} {v : Fin n → K} :
    v ∈ hullFinset C ↔ v ∈ C.euclideanHull := by classical simp [hullFinset_def]

/-- `0` always belongs to `hullFinset C`. -/
theorem zero_mem_hullFinset {K : Type*} [CommRing K] [Fintype K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : (0 : Fin n → K) ∈ hullFinset C :=
  mem_hullFinset.mpr C.euclideanHull.zero_mem

/-- `hullFinset C` is always nonempty. -/
theorem nonempty_hullFinset {K : Type*} [CommRing K] [Fintype K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : (hullFinset C).Nonempty :=
  ⟨0, zero_mem_hullFinset C⟩

/-- Every element of `hullFinset C` lies in `soVarietyFinset C`. -/
theorem hullFinset_subset_soVarietyFinset {K : Type*} [CommRing K] [Fintype K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : hullFinset C ⊆ soVarietyFinset C := fun v hv ↦ by
  rw [mem_hullFinset, Submodule.mem_euclideanHull] at hv
  exact mem_soVarietyFinset.mpr
    (mem_soVariety.mpr ⟨hv.1, Submodule.mem_euclideanDual.mp hv.2 v hv.1⟩)

/-- Bernoulli `PMF Bool` taking `true` with probability `p ≤ 1` and `false` with `1 - p`. -/
def bernoulliBoolPMF (p : ℝ≥0∞) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then p else 1 - p) (by simp [add_tsub_cancel_of_le hp])

/-- `bernoulliBoolPMF p hp true = p`. -/
@[simp] theorem bernoulliBoolPMF_true {p : ℝ≥0∞} (hp : p ≤ 1) :
    bernoulliBoolPMF p hp true = p := by rw [bernoulliBoolPMF.eq_def]; rfl

/-- `bernoulliBoolPMF p hp false = 1 - p`. -/
@[simp] theorem bernoulliBoolPMF_false {p : ℝ≥0∞} (hp : p ≤ 1) :
    bernoulliBoolPMF p hp false = 1 - p := by rw [bernoulliBoolPMF.eq_def]; rfl

private lemma tsum_some_eq_one_sub_none {α : Type*} (μ : PMF (Option α)) :
    ∑' a : α, μ (some a) = 1 - μ none := by
  have hsplit := tsum_eq_add_tsum_ite (f := μ) none
  rw [μ.tsum_coe] at hsplit
  let g : Option α → ℝ≥0∞ := fun x ↦ @ite ℝ≥0∞ (x = none) (Classical.propDecidable _) 0 (μ x)
  have hinj : (∑' a : α, g (some a)) = ∑' x : Option α, g x :=
    Function.Injective.tsum_eq (Option.some_injective α)
      (by rintro (_ | a) hx <;> [simp [g] at hx; exact ⟨a, rfl⟩])
  exact ENNReal.eq_sub_of_add_eq (μ.apply_ne_top none)
    (by rw [add_comm, show (∑' a : α, μ (some a)) = ∑' a : α, g (some a) by simp [g],
      hinj]; exact hsplit.symm)

private lemma condSomePMF_eq_uniformFinset_of_const {α : Type*} (μ : PMF (Option α))
    (S : Finset α) (hSne : S.Nonempty) (c : ℝ≥0∞) (hc0 : c ≠ 0) (hctop : c ≠ ∞)
    (hmem : ∀ a ∈ S, μ (some a) = c) (hnot : ∀ a ∉ S, μ (some a) = 0) (h : μ none ≠ 1) :
    condSomePMF μ h = PMF.uniformFinset S hSne := by
  have hsum : 1 - μ none = (S.card : ℝ≥0∞) * c := by
    rw [← tsum_some_eq_one_sub_none, tsum_eq_sum (s := S) hnot,
      Finset.sum_congr rfl hmem, Finset.sum_const, nsmul_eq_mul]
  ext a; rw [condSomePMF_apply, hsum]
  by_cases ha : a ∈ S
  · rw [hmem a ha, PMF.uniformFinset_apply_of_mem hSne ha, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inr hctop) (Or.inr hc0), mul_left_comm,
      ENNReal.mul_inv_cancel hc0 hctop, mul_one]
  · rw [hnot a ha, PMF.uniformFinset_apply_of_notMem hSne ha, ENNReal.zero_div]

private lemma condSomePMF_map_some {α : Type*} (μ : PMF α)
    (h : (μ.map some) none ≠ 1) : condSomePMF (μ.map some) h = μ := by
  have hnone : (μ.map some) none = 0 := by simp [PMF.map_apply]
  ext a; rw [condSomePMF_apply, hnone, tsub_zero, div_one, PMF.map_apply,
    tsum_eq_single a fun b hb ↦ by simp [Option.some.injEq, hb.symm]]; simp

private lemma condSomePMF_congr {α : Type*} {μ₁ μ₂ : PMF (Option α)} (heq : μ₁ = μ₂)
    (h1 : μ₁ none ≠ 1) (h2 : μ₂ none ≠ 1) : condSomePMF μ₁ h1 = condSomePMF μ₂ h2 := by
  subst heq; rfl

end VarietyAndHullFinsets

/-! ### 2. `SampleSelfOrthogonal` and `lem:algo:sso` (§3.3.3) -/

section SampleSelfOrthogonalAlgorithm

/-- If `2 ≤ (A * Aᵀ).rank` for a `k × n` matrix `A`, then `2 ≤ k`. -/
theorem two_le_of_rank_mul_transpose {K : Type*} [Field K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) (hrank : 2 ≤ (A * Aᵀ).rank) : 2 ≤ k := by
  have hle : (A * Aᵀ).rank ≤ k := by simpa using Matrix.rank_le_card_height (A * Aᵀ)
  omega

private lemma le_of_linearIndependent_row {K : Type*} [Field K] {k n : ℕ}
    {A : Matrix (Fin k) (Fin n) K} (hli : LinearIndependent K A.row) : k ≤ n := by
  have h := hli.fintype_card_le_finrank; rwa [Fintype.card_fin, Module.finrank_fin_fun] at h

/-- Combine a `(k - 2)`-prefix `c` and two scalar coordinates `(x, y)` into a vector in
`Fin k → K` placing `x, y` at indices `k - 2` and `k - 1`. -/
def combineVec {K : Type*} {k : ℕ} (c : Fin (k - 2) → K) (x y : K) : Fin k → K :=
  fun i ↦ if hi : i.1 < k - 2 then c ⟨i.1, hi⟩ else if i.1 = k - 2 then x else y

/-- Definitional expansion of `combineVec`. -/
theorem combineVec_def {K : Type*} {k : ℕ} (c : Fin (k - 2) → K) (x y : K) :
    combineVec c x y = fun i ↦
      if hi : i.1 < k - 2 then c ⟨i.1, hi⟩ else if i.1 = k - 2 then x else y :=
  funext fun i ↦ combineVec.eq_def c x y i

private lemma combineVec_lt {K : Type*} {k : ℕ} (hk : 2 ≤ k) (c : Fin (k - 2) → K) (x y : K)
    (j : Fin (k - 2)) : combineVec c x y ⟨j.1, by omega⟩ = c j := by rw [combineVec_def]; simp [j.2]

private lemma combineVec_sub_two {K : Type*} {k : ℕ} (hk : 2 ≤ k) (c : Fin (k - 2) → K)
    (x y : K) : combineVec c x y ⟨k - 2, by omega⟩ = x := by rw [combineVec_def]; simp

private lemma combineVec_sub_one {K : Type*} {k : ℕ} (hk : 2 ≤ k) (c : Fin (k - 2) → K)
    (x y : K) : combineVec c x y ⟨k - 1, by omega⟩ = y := by
  rw [combineVec_def]; simp [show ¬ (k - 1 < k - 2) by omega, show k - 1 ≠ k - 2 by omega]

/-- Injectivity of `combineVec` for `2 ≤ k`. -/
theorem combineVec_injective_iff {K : Type*} {k : ℕ} (hk : 2 ≤ k)
    {c₁ c₂ : Fin (k - 2) → K} {x₁ y₁ x₂ y₂ : K} :
    combineVec c₁ x₁ y₁ = combineVec c₂ x₂ y₂ ↔ c₁ = c₂ ∧ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ⟨funext fun j ↦ ?_, ?_, ?_⟩, ?_⟩
  · simpa [combineVec_lt hk] using congrFun h ⟨j.1, by omega⟩
  · simpa [combineVec_sub_two hk] using congrFun h ⟨k - 2, by omega⟩
  · simpa [combineVec_sub_one hk] using congrFun h ⟨k - 1, by omega⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- The linear combination of the first `k - 2` rows of `G` with coefficients `c`. -/
def ssoPrefixVec {K : Type*} [CommRing K] {k n : ℕ} (hk : 2 ≤ k)
    (G : Matrix (Fin k) (Fin n) K) (c : Fin (k - 2) → K) : Fin n → K :=
  ∑ j : Fin (k - 2), c j • G.row ⟨j.1, by omega⟩

/-- Definitional expansion of `ssoPrefixVec`. -/
theorem ssoPrefixVec_def {K : Type*} [CommRing K] {k n : ℕ} (hk : 2 ≤ k)
    (G : Matrix (Fin k) (Fin n) K) (c : Fin (k - 2) → K) :
    ssoPrefixVec hk G c = ∑ j : Fin (k - 2), c j • G.row ⟨j.1, by omega⟩ :=
  ssoPrefixVec.eq_def hk G c

/-- Vector-matrix product expansion of `combineVec c x y ᵥ* G`. -/
theorem combineVec_vecMul_eq {K : Type*} [CommRing K] {k n : ℕ} (hk : 2 ≤ k)
    (G : Matrix (Fin k) (Fin n) K) (c : Fin (k - 2) → K) (x y : K) :
    combineVec c x y ᵥ* G =
      ssoPrefixVec hk G c + x • G.row ⟨k - 2, by omega⟩ + y • G.row ⟨k - 1, by omega⟩ := by
  let e : Fin (k - 2) ⊕ Fin 2 ≃ Fin k :=
    finSumFinEquiv.trans (Fin.castOrderIso (by omega : k - 2 + 2 = k)).toEquiv
  have he_inl : ∀ j : Fin (k - 2), e (Sum.inl j) = ⟨j.1, by omega⟩ := fun _ ↦ rfl
  have he_0 : e (Sum.inr 0) = ⟨k - 2, by omega⟩ := Fin.ext (by simp [e])
  have he_1 : e (Sum.inr 1) = ⟨k - 1, by omega⟩ := Fin.ext (by simp [e]; omega)
  rw [Matrix.vecMul_eq_sum]
  change ∑ i : Fin k, combineVec c x y i • G.row i = _
  rw [← e.sum_comp (fun i ↦ combineVec c x y i • G.row i), Fintype.sum_sum_type,
    Fin.sum_univ_two, he_0, he_1, ssoPrefixVec_def]
  simp_rw [he_inl, combineVec_lt hk, combineVec_sub_two hk, combineVec_sub_one hk, add_assoc]

/-- The six affine conic coefficients `(a, b, c₂, d, e, f)` for the last two rows of `G` given
prefix `c : Fin (k - 2) → K`. -/
def ssoConicCoeffs {K : Type*} [CommRing K] {k n : ℕ} (hk : 2 ≤ k)
    (G : Matrix (Fin k) (Fin n) K) (c : Fin (k - 2) → K) : K × K × K × K × K × K :=
  let v₁ := G.row ⟨k - 2, by omega⟩
  let v₂ := G.row ⟨k - 1, by omega⟩
  let u₀ := ssoPrefixVec hk G c
  (v₁ ⬝ᵥ v₁, 2 * (v₁ ⬝ᵥ v₂), v₂ ⬝ᵥ v₂, 2 * (u₀ ⬝ᵥ v₁), 2 * (u₀ ⬝ᵥ v₂), u₀ ⬝ᵥ u₀)

/-- Definitional expansion of `ssoConicCoeffs`. -/
theorem ssoConicCoeffs_def {K : Type*} [CommRing K] {k n : ℕ} (hk : 2 ≤ k)
    (G : Matrix (Fin k) (Fin n) K) (c : Fin (k - 2) → K) :
    ssoConicCoeffs hk G c =
      let v₁ := G.row ⟨k - 2, by omega⟩
      let v₂ := G.row ⟨k - 1, by omega⟩
      let u₀ := ssoPrefixVec hk G c
      (v₁ ⬝ᵥ v₁, 2 * (v₁ ⬝ᵥ v₂), v₂ ⬝ᵥ v₂, 2 * (u₀ ⬝ᵥ v₁), 2 * (u₀ ⬝ᵥ v₂), u₀ ⬝ᵥ u₀) :=
  ssoConicCoeffs.eq_def hk G c

/-- Self-pairing of `combineVec c x y ᵥ* G` expressed as `FiniteField.conicEval`. -/
theorem dotProduct_combineVec_vecMul_eq_conicEval {K : Type*} [CommRing K] {k n : ℕ} (hk : 2 ≤ k)
    (G : Matrix (Fin k) (Fin n) K) (c : Fin (k - 2) → K) (x y : K) :
    (combineVec c x y ᵥ* G) ⬝ᵥ (combineVec c x y ᵥ* G) =
      let cf := ssoConicCoeffs hk G c
      FiniteField.conicEval cf.1 cf.2.1 cf.2.2.1 cf.2.2.2.1 cf.2.2.2.2.1 cf.2.2.2.2.2 (x, y) := by
  rw [combineVec_vecMul_eq hk G c x y, ssoConicCoeffs_def, FiniteField.conicEval_apply]
  dsimp only
  set u₀ := ssoPrefixVec hk G c
  set v₁ := G.row ⟨k - 2, by omega⟩
  set v₂ := G.row ⟨k - 1, by omega⟩
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm v₁ u₀, dotProduct_comm v₂ u₀, dotProduct_comm v₂ v₁]; ring

/-- Solution finset of the affine conic `ssoConicCoeffs hk G c` over `K × K`. -/
def ssoConicSolutions {K : Type*} [CommRing K] [Fintype K] {k n : ℕ} (hk : 2 ≤ k)
    (G : Matrix (Fin k) (Fin n) K) (c : Fin (k - 2) → K) : Finset (K × K) := by
  classical
  let cf := ssoConicCoeffs hk G c
  exact Finset.univ.filter fun p ↦
    FiniteField.conicEval cf.1 cf.2.1 cf.2.2.1 cf.2.2.2.1 cf.2.2.2.2.1 cf.2.2.2.2.2 p = 0

/-- Definitional expansion of `ssoConicSolutions`. -/
theorem ssoConicSolutions_def {K : Type*} [CommRing K] [Fintype K] {k n : ℕ} (hk : 2 ≤ k)
    (G : Matrix (Fin k) (Fin n) K) (c : Fin (k - 2) → K) :
    ssoConicSolutions hk G c = by
      classical
      let cf := ssoConicCoeffs hk G c
      exact Finset.univ.filter fun p ↦
        FiniteField.conicEval cf.1 cf.2.1 cf.2.2.1 cf.2.2.2.1 cf.2.2.2.2.1 cf.2.2.2.2.2 p = 0 := by
  classical exact ssoConicSolutions.eq_def hk G c

/-- Membership characterization for `ssoConicSolutions`. -/
@[simp, grind =] theorem mem_ssoConicSolutions {K : Type*} [CommRing K] [Fintype K] {k n : ℕ}
    (hk : 2 ≤ k) (G : Matrix (Fin k) (Fin n) K) (c : Fin (k - 2) → K) (p : K × K) :
    p ∈ ssoConicSolutions hk G c ↔
      let cf := ssoConicCoeffs hk G c
      FiniteField.conicEval cf.1 cf.2.1 cf.2.2.1 cf.2.2.2.1 cf.2.2.2.2.1 cf.2.2.2.2.2 p = 0 := by
  classical simp [ssoConicSolutions_def]

/-- `(x, y) ∈ ssoConicSolutions hk G c` iff `combineVec c x y ᵥ* G ∈ soVariety G.generatedBy`. -/
theorem mem_ssoConicSolutions_iff_mem_soVariety {K : Type*} [Field K] [Fintype K] {k n : ℕ}
    (hk : 2 ≤ k) (G : Matrix (Fin k) (Fin n) K) (c : Fin (k - 2) → K) (x y : K) :
    (x, y) ∈ ssoConicSolutions hk G c ↔ combineVec c x y ᵥ* G ∈ soVariety G.generatedBy := by
  rw [mem_ssoConicSolutions]
  have hdot := dotProduct_combineVec_vecMul_eq_conicEval hk G c x y
  dsimp only at hdot ⊢
  rw [← hdot, mem_soVariety]
  exact (and_iff_right (Matrix.mem_generatedBy_iff.mpr ⟨combineVec c x y, rfl⟩)).symm

private lemma card_ssoConicSolutions_eq_natCard {K : Type*} [CommRing K] [Fintype K] {k n : ℕ}
    (hk : 2 ≤ k) (G : Matrix (Fin k) (Fin n) K) (c : Fin (k - 2) → K) :
    (ssoConicSolutions hk G c).card =
      let cf := ssoConicCoeffs hk G c
      Nat.card {p : K × K //
        FiniteField.conicEval cf.1 cf.2.1 cf.2.2.1 cf.2.2.2.1 cf.2.2.2.2.1 cf.2.2.2.2.2 p = 0} := by
  classical
  rw [ssoConicSolutions_def, Finset.filter_congr_decidable, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- Under hyperbolic-plane discriminant conditions, every conic `ssoConicSolutions hk G c` has
cardinality either `q - 1` or `2 * q - 1`. -/
theorem card_ssoConicSolutions_eq_cases {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {k n : ℕ} (hk : 2 ≤ k) (G : Matrix (Fin k) (Fin n) K)
    (hdisc : FiniteField.conicDiscr (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 2, by omega⟩)
      (2 * (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩))
      (G.row ⟨k - 1, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩) ≠ 0)
    (hchar : quadraticChar K (FiniteField.conicDiscr
      (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 2, by omega⟩)
      (2 * (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩))
      (G.row ⟨k - 1, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩)) = 1)
    (c : Fin (k - 2) → K) :
    (ssoConicSolutions hk G c).card = Nat.card K - 1 ∨
      (ssoConicSolutions hk G c).card = 2 * Nat.card K - 1 := by
  rw [card_ssoConicSolutions_eq_natCard hk G c]
  have hD : FiniteField.conicDiscr (ssoConicCoeffs hk G c).1 (ssoConicCoeffs hk G c).2.1
      (ssoConicCoeffs hk G c).2.2.1 ≠ 0 := by
    simpa only [ssoConicCoeffs_def] using hdisc
  have hχ : quadraticChar K (FiniteField.conicDiscr (ssoConicCoeffs hk G c).1
      (ssoConicCoeffs hk G c).2.1 (ssoConicCoeffs hk G c).2.2.1) = 1 := by
    simpa only [ssoConicCoeffs_def] using hchar
  rw [prop_conic _ _ _ _ _ _ hD]
  simp only [hχ, ↓reduceIte]
  split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- Under nonzero conic discriminant, `ssoConicSolutions hk G c` has at most `2 * q - 1` points. -/
theorem card_ssoConicSolutions_le_two_mul_sub_one {K : Type*} [Field K] [Fintype K]
    [Invertible (2 : K)] {k n : ℕ} (hk : 2 ≤ k) (G : Matrix (Fin k) (Fin n) K)
    (hdisc : FiniteField.conicDiscr (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 2, by omega⟩)
      (2 * (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩))
      (G.row ⟨k - 1, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩) ≠ 0)
    (c : Fin (k - 2) → K) : (ssoConicSolutions hk G c).card ≤ 2 * Nat.card K - 1 := by
  rw [card_ssoConicSolutions_eq_natCard hk G c]
  exact natCard_conic_le_two_mul_sub_one _ _ _ _ _ _
    (by simpa only [ssoConicCoeffs_def] using hdisc)

/-- Under hyperbolic-plane discriminant conditions, `ssoConicSolutions hk G c` has at least `q - 1`
points. -/
theorem card_ssoConicSolutions_ge_sub_one {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {k n : ℕ} (hk : 2 ≤ k) (G : Matrix (Fin k) (Fin n) K)
    (hdisc : FiniteField.conicDiscr (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 2, by omega⟩)
      (2 * (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩))
      (G.row ⟨k - 1, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩) ≠ 0)
    (hchar : quadraticChar K (FiniteField.conicDiscr
      (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 2, by omega⟩)
      (2 * (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩))
      (G.row ⟨k - 1, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩)) = 1)
    (c : Fin (k - 2) → K) : Nat.card K - 1 ≤ (ssoConicSolutions hk G c).card := by
  have hq3 := FiniteField.three_le_natCard (K := K)
  rcases card_ssoConicSolutions_eq_cases hk G hdisc hchar c with h | h <;> omega

/-- Under nonzero conic discriminant, `ssoConicSolutions hk G c` is nonempty. -/
theorem nonempty_ssoConicSolutions {K : Type*} [Field K] [Fintype K] [Invertible (2 : K)]
    {k n : ℕ} (hk : 2 ≤ k) (G : Matrix (Fin k) (Fin n) K)
    (hdisc : FiniteField.conicDiscr (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 2, by omega⟩)
      (2 * (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩))
      (G.row ⟨k - 1, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩) ≠ 0)
    (c : Fin (k - 2) → K) : (ssoConicSolutions hk G c).Nonempty := by
  rw [← Finset.card_pos, card_ssoConicSolutions_eq_natCard hk G c]
  have _ := conic_nonempty_of_discr_ne_zero (ssoConicCoeffs hk G c).1 (ssoConicCoeffs hk G c).2.1
    (ssoConicCoeffs hk G c).2.2.1 (ssoConicCoeffs hk G c).2.2.2.1
    (ssoConicCoeffs hk G c).2.2.2.2.1 (ssoConicCoeffs hk G c).2.2.2.2.2
    (by simpa only [ssoConicCoeffs_def] using hdisc)
  exact Nat.card_pos

/-- Single rejection-sampling trial of `SampleSelfOrthogonal` on a matrix `G` whose last two rows
have nonzero conic discriminant. -/
def sampleSSOTrial {K : Type*} [Field K] [Fintype K] [Invertible (2 : K)] {k n : ℕ}
    (hk : 2 ≤ k) (G : Matrix (Fin k) (Fin n) K)
    (hdisc : FiniteField.conicDiscr (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 2, by omega⟩)
      (2 * (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩))
      (G.row ⟨k - 1, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩) ≠ 0) :
    PMF (Option (Fin n → K)) :=
  (PMF.uniformFintype (Fin (k - 2) → K)).bind fun c ↦
    let rs := ssoConicSolutions hk G c
    let hrs := nonempty_ssoConicSolutions hk G hdisc c
    let hle := card_ssoConicSolutions_le_two_mul_sub_one hk G hdisc c
    (bernoulliBoolPMF ((rs.card : ℝ≥0∞) / ((2 * Nat.card K - 1 : ℕ) : ℝ≥0∞))
      (ENNReal.div_le_of_le_mul (by rw [one_mul]; exact_mod_cast hle))).bind fun b ↦
      if b then (PMF.uniformFinset rs hrs).map fun p ↦ some (combineVec c p.1 p.2 ᵥ* G)
      else PMF.pure none

/-- Definitional expansion of `sampleSSOTrial`. -/
theorem sampleSSOTrial_def {K : Type*} [Field K] [Fintype K] [Invertible (2 : K)] {k n : ℕ}
    (hk : 2 ≤ k) (G : Matrix (Fin k) (Fin n) K)
    (hdisc : FiniteField.conicDiscr (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 2, by omega⟩)
      (2 * (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩))
      (G.row ⟨k - 1, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩) ≠ 0) :
    sampleSSOTrial hk G hdisc =
      (PMF.uniformFintype (Fin (k - 2) → K)).bind fun c ↦
        let rs := ssoConicSolutions hk G c
        let hrs := nonempty_ssoConicSolutions hk G hdisc c
        let hle := card_ssoConicSolutions_le_two_mul_sub_one hk G hdisc c
        (bernoulliBoolPMF ((rs.card : ℝ≥0∞) / ((2 * Nat.card K - 1 : ℕ) : ℝ≥0∞))
          (ENNReal.div_le_of_le_mul (by rw [one_mul]; exact_mod_cast hle))).bind fun b ↦
          if b then (PMF.uniformFinset rs hrs).map fun p ↦ some (combineVec c p.1 p.2 ᵥ* G)
          else PMF.pure none :=
  sampleSSOTrial.eq_def hk G hdisc

private lemma two_mul_natCard_sub_one_cast_eq {K : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] :
    ((2 * Nat.card K - 1 : ℕ) : ℝ≥0∞) = 2 * (Nat.card K : ℝ≥0∞) - 1 := by
  have hq3 := FiniteField.three_le_natCard (K := K)
  refine ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top ?_
  exact_mod_cast (by omega : (2 * Nat.card K - 1) + 1 = 2 * Nat.card K)

private lemma sampleSSOTrial_some_apply {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {k n : ℕ} (hk : 2 ≤ k) (G : Matrix (Fin k) (Fin n) K)
    (hli : LinearIndependent K G.row)
    (hdisc : FiniteField.conicDiscr (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 2, by omega⟩)
      (2 * (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩))
      (G.row ⟨k - 1, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩) ≠ 0)
    (v : Fin n → K) :
    sampleSSOTrial hk G hdisc (some v) =
      if v ∈ soVarietyFinset G.generatedBy then
        (Nat.card K : ℝ≥0∞)⁻¹ ^ (k - 2) * (2 * (Nat.card K : ℝ≥0∞) - 1)⁻¹
      else 0 := by
  classical
  have hcard_fn : (Fintype.card (Fin (k - 2) → K) : ℝ≥0∞)⁻¹ =
      (Nat.card K : ℝ≥0∞)⁻¹ ^ (k - 2) := by
    rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      Nat.cast_pow, ENNReal.inv_pow]
  have hmap : ∀ c : Fin (k - 2) → K,
      ((PMF.uniformFinset (ssoConicSolutions hk G c)
          (nonempty_ssoConicSolutions hk G hdisc c)).map
        fun p ↦ some (combineVec c p.1 p.2 ᵥ* G)) (some v) =
      if ∃ p ∈ ssoConicSolutions hk G c, combineVec c p.1 p.2 ᵥ* G = v then
        ((ssoConicSolutions hk G c).card : ℝ≥0∞)⁻¹ else 0 := fun c ↦ by
    rw [PMF.map_apply]
    split_ifs with hex
    · obtain ⟨p₀, hp₀, rfl⟩ := hex
      rw [tsum_eq_single p₀]
      · simp [PMF.uniformFinset_apply_of_mem _ hp₀]
      · intro p hp; split_ifs with heq
        · obtain ⟨_, hx, hy⟩ := (combineVec_injective_iff hk).mp
            (Matrix.vecMul_injective_iff.mpr hli (Option.some.inj heq))
          exact (hp (Prod.ext hx.symm hy.symm)).elim
        · rfl
    · rw [tsum_fintype]; refine Finset.sum_eq_zero fun p _ ↦ ?_
      by_cases hp : p ∈ ssoConicSolutions hk G c
      · simp [show some v ≠ some (combineVec c p.1 p.2 ᵥ* G) from
          fun h ↦ hex ⟨p, hp, (Option.some.inj h).symm⟩]
      · simp [PMF.uniformFinset_apply_of_notMem _ hp]
  have hinner : ∀ c : Fin (k - 2) → K,
      ((bernoulliBoolPMF (((ssoConicSolutions hk G c).card : ℝ≥0∞) /
            ((2 * Nat.card K - 1 : ℕ) : ℝ≥0∞))
          (ENNReal.div_le_of_le_mul (by rw [one_mul]; exact_mod_cast
            card_ssoConicSolutions_le_two_mul_sub_one hk G hdisc c))).bind fun b ↦
        if b then (PMF.uniformFinset (ssoConicSolutions hk G c)
            (nonempty_ssoConicSolutions hk G hdisc c)).map
          fun p ↦ some (combineVec c p.1 p.2 ᵥ* G) else PMF.pure none) (some v) =
      if ∃ p ∈ ssoConicSolutions hk G c, combineVec c p.1 p.2 ᵥ* G = v then
        ((2 * Nat.card K - 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := fun c ↦ by
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [bernoulliBoolPMF_true, bernoulliBoolPMF_false, PMF.pure_apply_of_ne _ _ (by simp),
      mul_zero, add_zero, hmap c]
    have hrs0 : ((ssoConicSolutions hk G c).card : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (nonempty_ssoConicSolutions hk G hdisc c)).ne'
    split_ifs
    · rw [div_eq_mul_inv, mul_assoc, mul_left_comm,
        ENNReal.mul_inv_cancel hrs0 (ENNReal.natCast_ne_top _), mul_one]
    · rw [mul_zero]
  rw [sampleSSOTrial_def, PMF.bind_apply, tsum_fintype]; simp_rw [hinner]
  split_ifs with hv
  · rw [mem_soVarietyFinset, mem_soVariety] at hv
    obtain ⟨x₀, hx₀⟩ := Matrix.mem_generatedBy_iff.mp hv.1
    let c₀ : Fin (k - 2) → K := fun j ↦ x₀ ⟨j.1, by omega⟩
    let p₀ : K × K := (x₀ ⟨k - 2, by omega⟩, x₀ ⟨k - 1, by omega⟩)
    have hcomb : combineVec c₀ p₀.1 p₀.2 = x₀ := funext fun i ↦ by
      rw [combineVec_def]; dsimp only; split_ifs with h1 h2
      · rfl
      · exact congrArg x₀ (Fin.ext h2.symm)
      · exact congrArg x₀ (Fin.ext (by change k - 1 = i.1; have := i.isLt; omega))
    have hp₀ : p₀ ∈ ssoConicSolutions hk G c₀ :=
      (mem_ssoConicSolutions_iff_mem_soVariety hk G c₀ p₀.1 p₀.2).mpr
        (by rw [hcomb, hx₀]; exact mem_soVariety.mpr hv)
    rw [Finset.sum_eq_single c₀]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨p₀, hp₀, by rw [hcomb, hx₀]⟩ h,
        PMF.uniformFintype_apply, hcard_fn, two_mul_natCard_sub_one_cast_eq]
    · intro c _ hc
      have hno : ¬ ∃ p ∈ ssoConicSolutions hk G c, combineVec c p.1 p.2 ᵥ* G = v := by
        rintro ⟨p, _, hpv⟩
        have hinj := Matrix.vecMul_injective_iff.mpr hli (hpv.trans hx₀.symm)
        rw [← hcomb, combineVec_injective_iff hk] at hinj; exact hc hinj.1
      rw [ite_eq_right_iff.mpr fun h ↦ (hno h).elim, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ c₀)).elim
  · refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hno : ¬ ∃ p ∈ ssoConicSolutions hk G c, combineVec c p.1 p.2 ᵥ* G = v := by
      rintro ⟨p, hp, rfl⟩
      exact hv (mem_soVarietyFinset.mpr
        ((mem_ssoConicSolutions_iff_mem_soVariety hk G c p.1 p.2).mp hp))
    rw [ite_eq_right_iff.mpr fun h ↦ (hno h).elim, mul_zero]

/-- Single-trial failure probability of `sampleSSOTrial` is at most `q / (2 * q - 1)`. -/
theorem sampleSSOTrial_none_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {k n : ℕ} (hk : 2 ≤ k) (G : Matrix (Fin k) (Fin n) K)
    (hdisc : FiniteField.conicDiscr (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 2, by omega⟩)
      (2 * (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩))
      (G.row ⟨k - 1, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩) ≠ 0)
    (hchar : quadraticChar K (FiniteField.conicDiscr
      (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 2, by omega⟩)
      (2 * (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩))
      (G.row ⟨k - 1, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩)) = 1) :
    (sampleSSOTrial hk G hdisc none).toReal ≤
      (Nat.card K : ℝ) / (2 * (Nat.card K : ℝ) - 1) := by
  have hq3 := FiniteField.three_le_natCard (K := K)
  have hM0 : ((2 * Nat.card K - 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hMtop : ((2 * Nat.card K - 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have henn : sampleSSOTrial hk G hdisc none ≤
      (Nat.card K : ℝ≥0∞) / ((2 * Nat.card K - 1 : ℕ) : ℝ≥0∞) := by
    rw [sampleSSOTrial_def, PMF.bind_apply, tsum_fintype]
    have hinner : ∀ c : Fin (k - 2) → K,
        ((bernoulliBoolPMF (((ssoConicSolutions hk G c).card : ℝ≥0∞) /
              ((2 * Nat.card K - 1 : ℕ) : ℝ≥0∞))
            (ENNReal.div_le_of_le_mul (by rw [one_mul]; exact_mod_cast
              card_ssoConicSolutions_le_two_mul_sub_one hk G hdisc c))).bind fun b ↦
          if b then (PMF.uniformFinset (ssoConicSolutions hk G c)
              (nonempty_ssoConicSolutions hk G hdisc c)).map
            fun p ↦ some (combineVec c p.1 p.2 ᵥ* G) else PMF.pure none) none ≤
        (Nat.card K : ℝ≥0∞) / ((2 * Nat.card K - 1 : ℕ) : ℝ≥0∞) := fun c ↦ by
      rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, bernoulliBoolPMF_true, bernoulliBoolPMF_false,
        PMF.pure_apply_self, mul_one]
      have hmap0 : ((PMF.uniformFinset (ssoConicSolutions hk G c)
          (nonempty_ssoConicSolutions hk G hdisc c)).map
          fun p ↦ some (combineVec c p.1 p.2 ᵥ* G)) none = 0 := by
        rw [PMF.map_apply, tsum_fintype]; exact Finset.sum_eq_zero fun _ _ ↦ by simp
      have hadd : ((Nat.card K - 1 : ℕ) : ℝ≥0∞) / ((2 * Nat.card K - 1 : ℕ) : ℝ≥0∞) +
          (Nat.card K : ℝ≥0∞) / ((2 * Nat.card K - 1 : ℕ) : ℝ≥0∞) = 1 := by
        rw [← ENNReal.add_div, ← Nat.cast_add,
          show Nat.card K - 1 + Nat.card K = 2 * Nat.card K - 1 by omega,
          ENNReal.div_self hM0 hMtop]
      have hsub := (ENNReal.eq_sub_of_add_eq
        (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hM0) (by rw [add_comm, hadd])).symm
      rw [hmap0, mul_zero, zero_add]
      exact (tsub_le_tsub_left (ENNReal.div_le_div_right
        (by exact_mod_cast card_ssoConicSolutions_ge_sub_one hk G hdisc hchar c) _) 1).trans_eq
        hsub
    calc ∑ c : Fin (k - 2) → K, PMF.uniformFintype (Fin (k - 2) → K) c * _
        ≤ ∑ c : Fin (k - 2) → K, PMF.uniformFintype (Fin (k - 2) → K) c *
            ((Nat.card K : ℝ≥0∞) / ((2 * Nat.card K - 1 : ℕ) : ℝ≥0∞)) :=
          Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hinner c) bot_le
      _ = (Nat.card K : ℝ≥0∞) / ((2 * Nat.card K - 1 : ℕ) : ℝ≥0∞) := by
          rw [← Finset.sum_mul]
          simp only [PMF.uniformFintype_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
            (ENNReal.natCast_ne_top _), one_mul]
  have hreal := ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hM0) henn
  rwa [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hreal

private lemma natCard_div_two_mul_sub_one_lt_rpow {K : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] :
    (Nat.card K : ℝ) / (2 * (Nat.card K : ℝ) - 1) < (2 : ℝ) ^ (-1 / 2 : ℝ) := by
  have hq3 : (3 : ℝ) ≤ Nat.card K := by exact_mod_cast FiniteField.three_le_natCard (K := K)
  have hL0 : 0 ≤ (Nat.card K : ℝ) / (2 * (Nat.card K : ℝ) - 1) :=
    div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hR0 : 0 ≤ (2 : ℝ) ^ (-1 / 2 : ℝ) := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hsq : ((Nat.card K : ℝ) / (2 * (Nat.card K : ℝ) - 1)) ^ 2 <
      ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 := by
    rw [← Real.rpow_two ((2 : ℝ) ^ (-1 / 2 : ℝ)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (-1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one, inv_eq_one_div, div_pow,
      div_lt_div_iff₀ (sq_pos_of_ne_zero (by linarith)) (by norm_num)]
    nlinarith
  exact (sq_lt_sq₀ hL0 hR0).mp hsq

/-- `sampleSSOTrial` fails with probability strictly less than `1`. -/
theorem sampleSSOTrial_none_lt_one {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {k n : ℕ} (hk : 2 ≤ k) (G : Matrix (Fin k) (Fin n) K)
    (hdisc : FiniteField.conicDiscr (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 2, by omega⟩)
      (2 * (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩))
      (G.row ⟨k - 1, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩) ≠ 0)
    (hchar : quadraticChar K (FiniteField.conicDiscr
      (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 2, by omega⟩)
      (2 * (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩))
      (G.row ⟨k - 1, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩)) = 1) :
    sampleSSOTrial hk G hdisc none < 1 := by
  have h1 : (2 : ℝ) ^ (-1 / 2 : ℝ) < 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt
      (by norm_num : (1 : ℝ) < 2) (by norm_num : (-1 / 2 : ℝ) < 0)
  have hlt : (sampleSSOTrial hk G hdisc none).toReal < 1 :=
    (sampleSSOTrial_none_le hk G hdisc hchar).trans_lt
      (natCard_div_two_mul_sub_one_lt_rpow.trans h1)
  exact (ENNReal.toReal_lt_toReal ((sampleSSOTrial hk G hdisc).apply_ne_top none)
    ENNReal.one_ne_top).mp (by simpa using hlt)

/-- Algorithm `SampleSelfOrthogonal(A)` (`def:algo:sso`, `fig:algo:sso`): calls `findPlaneH` on the
last two rows of `A`; if `none` (anisotropic codimension-2 case), samples uniformly from
`hullFinset A.generatedBy`; if `some G`, executes up to `n` trials of `sampleSSOTrial`. -/
def sampleSelfOrthogonal {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Invertible (2 : K)]
    {k n : ℕ} (A : Matrix (Fin k) (Fin n) K) (hli : LinearIndependent K A.row)
    (hrank : 2 ≤ (A * Aᵀ).rank) : PMF (Option (Fin n → K)) :=
  have hk2 : 2 ≤ k := two_le_of_rank_mul_transpose A hrank
  let i1 : Fin k := ⟨k - 2, by omega⟩
  let i2 : Fin k := ⟨k - 1, by omega⟩
  have hi12 : i1 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  if hnone : (findPlaneH A i1 i2 hi12 hli hrank).isNone then
    (PMF.uniformFinset (hullFinset A.generatedBy) (nonempty_hullFinset A.generatedBy)).map some
  else
    let G := (findPlaneH A i1 i2 hi12 hli hrank).get
      (by cases h : findPlaneH A i1 i2 hi12 hli hrank <;> simp_all)
    have hfp : findPlaneH A i1 i2 hi12 hli hrank = some G := (Option.some_get _).symm
    have hdisc := ((lem_algo_findplane_hyper A i1 i2 hi12 hli hrank).2 G hfp).2.2.2.1
    retryPMF n (sampleSSOTrial hk2 G hdisc)

/-- `sampleSelfOrthogonal` on the `none` branch of `findPlaneH`. -/
theorem sampleSelfOrthogonal_none {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K) (hli : LinearIndependent K A.row)
    (hrank : 2 ≤ (A * Aᵀ).rank)
    (hnone : have hk2 : 2 ≤ k := two_le_of_rank_mul_transpose A hrank
      findPlaneH A ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) hli hrank = none) :
    sampleSelfOrthogonal A hli hrank =
      (PMF.uniformFinset (hullFinset A.generatedBy) (nonempty_hullFinset A.generatedBy)).map
        some := by
  rw [sampleSelfOrthogonal.eq_def]; dsimp only; split_ifs with h
  · rfl
  · exact absurd (Option.isNone_iff_eq_none.mpr hnone) h

private lemma sampleSSOTrial_get_eq {K : Type*} [Field K] [Fintype K] [Invertible (2 : K)]
    {k n : ℕ} (hk : 2 ≤ k) (G : Matrix (Fin k) (Fin n) K) :
    ∀ (o : Option (Matrix (Fin k) (Fin n) K)) (h : o.isSome)
      (_ : o = some G) (hdisc₁ hdisc₂),
      sampleSSOTrial hk (o.get h) hdisc₁ = sampleSSOTrial hk G hdisc₂ := by
  rintro _ h rfl _ _; rfl

/-- `sampleSelfOrthogonal` on the `some G` branch of `findPlaneH`. -/
theorem sampleSelfOrthogonal_some {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K) (hli : LinearIndependent K A.row)
    (hrank : 2 ≤ (A * Aᵀ).rank) (G : Matrix (Fin k) (Fin n) K)
    (hG : have hk2 : 2 ≤ k := two_le_of_rank_mul_transpose A hrank
      findPlaneH A ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) hli hrank = some G) :
    have hk2 : 2 ≤ k := two_le_of_rank_mul_transpose A hrank
    have hdisc := ((lem_algo_findplane_hyper A ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) hli hrank).2 G hG).2.2.2.1
    sampleSelfOrthogonal A hli hrank = retryPMF n (sampleSSOTrial hk2 G hdisc) := by
  have hk2 := two_le_of_rank_mul_transpose A hrank
  rw [sampleSelfOrthogonal.eq_def]; dsimp only; split_ifs with h
  · rw [hG] at h; simp at h
  · congr 1; exact sampleSSOTrial_get_eq hk2 G _ _ hG _ _

/-- When `findPlaneH` returns `none`, `A.generatedBy` contains no hyperbolic plane
(`lem:hollow:plane`) and all self-orthogonal vectors of `A.generatedBy` lie in its hull. -/
theorem soVarietyFinset_eq_hullFinset_of_findPlaneH_isNone {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Invertible (2 : K)] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K)
    (hli : LinearIndependent K A.row) (hrank : 2 ≤ (A * Aᵀ).rank)
    (hnone : have hk2 : 2 ≤ k := two_le_of_rank_mul_transpose A hrank
      (findPlaneH A ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) hli hrank).isNone) :
    soVarietyFinset A.generatedBy = hullFinset A.generatedBy := by
  have hk2 := two_le_of_rank_mul_transpose A hrank
  obtain ⟨hcodim, hne⟩ := (findPlaneH_isNone_iff A ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩
    (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) hli hrank).mp hnone
  have hno_hyp : ¬ ∃ P ≤ A.generatedBy, IsHyperbolicPlane P := by
    rw [(lem_hollow_plane A.generatedBy).2]; push Not; exact ⟨by omega, fun _ ↦ hne⟩
  refine Finset.Subset.antisymm (fun v hv ↦ ?_) (hullFinset_subset_soVarietyFinset A.generatedBy)
  rw [mem_soVarietyFinset, mem_soVariety] at hv; rw [mem_hullFinset]; by_contra hvH
  obtain ⟨T, hT⟩ := Submodule.exists_isLCDComplement A.generatedBy
  obtain ⟨u, hu, t, ht, hvt⟩ := Submodule.mem_sup.mp (hT.sup_eq.symm ▸ hv.1)
  have hu_dual : u ∈ A.generatedBy.euclideanDual := (Submodule.mem_euclideanHull.mp hu).2
  have hut : u ⬝ᵥ t = 0 := Submodule.mem_euclideanDual'.mp hu_dual t (hT.le ht)
  have huu : u ⬝ᵥ u = 0 :=
    Submodule.mem_euclideanDual.mp hu_dual u (A.generatedBy.euclideanHull_le_self hu)
  have htt : t ⬝ᵥ t = 0 := by
    have hvv := hv.2; rw [← hvt, add_dotProduct, dotProduct_add, dotProduct_add, huu, hut,
      dotProduct_comm t u, hut, zero_add, zero_add, zero_add] at hvv; exact hvv
  have ht0 : t ≠ 0 := fun h0 ↦ hvH (by rw [← hvt, h0, add_zero]; exact hu)
  exact hno_hyp ⟨T, hT.le, (prop_plane_hyper ((isRegularPlane_iff T).mpr
    ⟨hT.isLCD, hT.finrank_eq.trans hcodim⟩)).mp ⟨t, ht, ht0, htt⟩⟩

/-- Support soundness (`lem:algo:sso`, part 1): every vector returned by `sampleSelfOrthogonal`
belongs to `soVariety A.generatedBy`. -/
theorem sampleSelfOrthogonal_support_spec {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K) (hli : LinearIndependent K A.row)
    (hrank : 2 ≤ (A * Aᵀ).rank) {v : Fin n → K}
    (hv : some v ∈ (sampleSelfOrthogonal A hli hrank).support) : v ∈ soVariety A.generatedBy := by
  have hk2 := two_le_of_rank_mul_transpose A hrank
  let i1 : Fin k := ⟨k - 2, by omega⟩; let i2 : Fin k := ⟨k - 1, by omega⟩
  have hi12 : i1 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  cases hfp : findPlaneH A i1 i2 hi12 hli hrank with
  | none =>
      rw [sampleSelfOrthogonal_none A hli hrank hfp, PMF.mem_support_map_iff] at hv
      obtain ⟨w, hw, hweq⟩ := hv; obtain rfl := Option.some.inj hweq
      rw [PMF.support_uniformFinset, Finset.mem_coe] at hw
      exact mem_soVarietyFinset.mp (hullFinset_subset_soVarietyFinset A.generatedBy hw)
  | some G =>
      rw [sampleSelfOrthogonal_some A hli hrank G hfp] at hv
      have hsup := retryPMF_support_some hv
      have hG := (lem_algo_findplane_hyper A i1 i2 hi12 hli hrank).2 G hfp
      rw [PMF.mem_support_iff, sampleSSOTrial_some_apply hk2 G hG.2.1 hG.2.2.2.1] at hsup
      split_ifs at hsup with hmem
      · rw [← hG.1]; exact mem_soVarietyFinset.mp hmem
      · exact (hsup rfl).elim

/-- Failure-probability upper bound (`lem:algo:sso`, part 2a):
`(sampleSelfOrthogonal A hli hrank none).toReal ≤ (q / (2 * q - 1)) ^ n`. -/
theorem sampleSelfOrthogonal_none_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K) (hli : LinearIndependent K A.row)
    (hrank : 2 ≤ (A * Aᵀ).rank) :
    (sampleSelfOrthogonal A hli hrank none).toReal ≤
      ((Nat.card K : ℝ) / (2 * (Nat.card K : ℝ) - 1)) ^ n := by
  have hk2 := two_le_of_rank_mul_transpose A hrank
  let i1 : Fin k := ⟨k - 2, by omega⟩; let i2 : Fin k := ⟨k - 1, by omega⟩
  have hi12 : i1 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  have hq3 : (3 : ℝ) ≤ Nat.card K := by exact_mod_cast FiniteField.three_le_natCard (K := K)
  cases hfp : findPlaneH A i1 i2 hi12 hli hrank with
  | none =>
      rw [sampleSelfOrthogonal_none A hli hrank hfp]
      have h0 : ((PMF.uniformFinset (hullFinset A.generatedBy)
          (nonempty_hullFinset A.generatedBy)).map some) none = 0 := by
        rw [PMF.map_apply, tsum_fintype]; exact Finset.sum_eq_zero fun _ _ ↦ by simp
      rw [h0, ENNReal.toReal_zero]
      exact pow_nonneg (div_nonneg (Nat.cast_nonneg _) (by linarith)) n
  | some G =>
      have hG := (lem_algo_findplane_hyper A i1 i2 hi12 hli hrank).2 G hfp
      rw [sampleSelfOrthogonal_some A hli hrank G hfp, retryPMF_none, ENNReal.toReal_pow]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg
        (sampleSSOTrial_none_le hk2 G hG.2.2.2.1 hG.2.2.2.2) n

/-- Strict exponential failure bound (`lem:algo:sso`, part 2b): for `1 ≤ n`,
`(sampleSelfOrthogonal A hli hrank none).toReal < 2 ^ (-n / 2)`. -/
theorem sampleSelfOrthogonal_none_lt_rpow {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K) (hli : LinearIndependent K A.row)
    (hrank : 2 ≤ (A * Aᵀ).rank) (hn : 1 ≤ n) :
    (sampleSelfOrthogonal A hli hrank none).toReal < (2 : ℝ) ^ (-(n : ℝ) / 2) := by
  have hq3 : (3 : ℝ) ≤ Nat.card K := by exact_mod_cast FiniteField.three_le_natCard (K := K)
  have hlt := pow_lt_pow_left₀ (natCard_div_two_mul_sub_one_lt_rpow (K := K))
    (div_nonneg (Nat.cast_nonneg _) (by linarith)) (by omega : n ≠ 0)
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-1 / 2 : ℝ)),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (-1 / 2 : ℝ) * (n : ℝ) = -(n : ℝ) / 2 by ring] at hlt
  exact (sampleSelfOrthogonal_none_le A hli hrank).trans_lt hlt

/-- `sampleSelfOrthogonal` aborts with probability strictly less than `1`. -/
theorem sampleSelfOrthogonal_none_lt_one {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K) (hli : LinearIndependent K A.row)
    (hrank : 2 ≤ (A * Aᵀ).rank) :
    sampleSelfOrthogonal A hli hrank none < 1 := by
  have hk2 := two_le_of_rank_mul_transpose A hrank
  have hkn := le_of_linearIndependent_row hli
  have hr1 : (2 : ℝ) ^ (-(n : ℝ) / 2) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (by linarith [Nat.cast_nonneg (α := ℝ) n] : -(n : ℝ) / 2 ≤ 0)
  have hlt := (sampleSelfOrthogonal_none_lt_rpow A hli hrank (by omega)).trans_le hr1
  exact (ENNReal.toReal_lt_toReal ((sampleSelfOrthogonal A hli hrank).apply_ne_top none)
    ENNReal.one_ne_top).mp (by simpa using hlt)

/-- Exact uniformity (`lem:algo:sso`, part 3): conditioned on not aborting,
`sampleSelfOrthogonal A hli hrank` is distributed uniformly over `soVarietyFinset A.generatedBy`. -/
theorem condSomePMF_sampleSelfOrthogonal {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K) (hli : LinearIndependent K A.row)
    (hrank : 2 ≤ (A * Aᵀ).rank) (h : sampleSelfOrthogonal A hli hrank none ≠ 1) :
    condSomePMF (sampleSelfOrthogonal A hli hrank) h =
      PMF.uniformFinset (soVarietyFinset A.generatedBy)
        (nonempty_soVarietyFinset A.generatedBy) := by
  have hk2 := two_le_of_rank_mul_transpose A hrank
  have hkn := le_of_linearIndependent_row hli; have hn1 : 1 ≤ n := by omega
  let i1 : Fin k := ⟨k - 2, by omega⟩; let i2 : Fin k := ⟨k - 1, by omega⟩
  have hi12 : i1 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  cases hfp : findPlaneH A i1 i2 hi12 hli hrank with
  | none =>
      have heq := sampleSelfOrthogonal_none A hli hrank hfp
      have h' : ((PMF.uniformFinset (hullFinset A.generatedBy)
          (nonempty_hullFinset A.generatedBy)).map some) none ≠ 1 := by simpa only [heq] using h
      have hS := soVarietyFinset_eq_hullFinset_of_findPlaneH_isNone A hli hrank
        (by dsimp only; exact Option.isNone_iff_eq_none.mpr hfp)
      rw [condSomePMF_congr heq h h', condSomePMF_map_some]; ext v
      simp_rw [PMF.uniformFinset_apply, hS]
  | some G =>
      have hG := (lem_algo_findplane_hyper A i1 i2 hi12 hli hrank).2 G hfp
      have heq := sampleSelfOrthogonal_some A hli hrank G hfp
      have h' : retryPMF n (sampleSSOTrial hk2 G hG.2.2.2.1) none ≠ 1 := by
        simpa only [heq] using h
      have htrial := (sampleSSOTrial_none_lt_one hk2 G hG.2.2.2.1 hG.2.2.2.2).ne
      rw [condSomePMF_congr heq h h',
        condSomePMF_retryPMF hn1 (sampleSSOTrial hk2 G hG.2.2.2.1) h' htrial]
      have hq3 := FiniteField.three_le_natCard (K := K)
      let c₀ : ℝ≥0∞ := (Nat.card K : ℝ≥0∞)⁻¹ ^ (k - 2) * (2 * (Nat.card K : ℝ≥0∞) - 1)⁻¹
      have hc0 : c₀ ≠ 0 := mul_ne_zero
        (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)))
        (ENNReal.inv_ne_zero.mpr
          (by rw [← two_mul_natCard_sub_one_cast_eq]; exact ENNReal.natCast_ne_top _))
      have hctop : c₀ ≠ ∞ := ENNReal.mul_ne_top
        (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega))))
        (ENNReal.inv_ne_top.mpr
          (by rw [← two_mul_natCard_sub_one_cast_eq]; exact Nat.cast_ne_zero.mpr (by omega)))
      have hconst := condSomePMF_eq_uniformFinset_of_const (sampleSSOTrial hk2 G hG.2.2.2.1)
        (soVarietyFinset G.generatedBy) (nonempty_soVarietyFinset G.generatedBy) c₀ hc0 hctop
        (fun v hv ↦ by simp [sampleSSOTrial_some_apply hk2 G hG.2.1 hG.2.2.2.1 v, hv, c₀])
        (fun v hv ↦ by simp [sampleSSOTrial_some_apply hk2 G hG.2.1 hG.2.2.2.1 v, hv]) htrial
      rw [hconst]; ext v; simp_rw [PMF.uniformFinset_apply, hG.1]

private lemma linearIndependent_one_row (k : ℕ) (K : Type*) [Field K] :
    LinearIndependent K (1 : Matrix (Fin k) (Fin k) K).row := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  simpa [Matrix.row_apply, Matrix.one_apply] using congrFun hc i

/-- Concrete non-vacuity check over `ZMod 3` for both branches of `sampleSelfOrthogonal`:
`1 : Matrix (Fin 2) (Fin 2) (ZMod 3)` triggers the `none` branch with abort probability `0`,
while `1 : Matrix (Fin 3) (Fin 3) (ZMod 3)` triggers the `some` branch with `< 2 ^ (-3 / 2)`
abort probability, and both yield uniform distributions on `soVarietyFinset`. -/
theorem witness_sampleSelfOrthogonal_zmod_three :
    let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
    let A₂ : Matrix (Fin 2) (Fin 2) (ZMod 3) := 1
    let A₃ : Matrix (Fin 3) (Fin 3) (ZMod 3) := 1
    ∃ (hli₂ : LinearIndependent (ZMod 3) A₂.row) (hrank₂ : 2 ≤ (A₂ * A₂ᵀ).rank)
      (hli₃ : LinearIndependent (ZMod 3) A₃.row) (hrank₃ : 2 ≤ (A₃ * A₃ᵀ).rank)
      (G₃ : Matrix (Fin 3) (Fin 3) (ZMod 3))
      (hne₂ : sampleSelfOrthogonal A₂ hli₂ hrank₂ none ≠ 1)
      (hne₃ : sampleSelfOrthogonal A₃ hli₃ hrank₃ none ≠ 1),
      findPlaneH A₂ ⟨2 - 2, by omega⟩ ⟨2 - 1, by omega⟩ (by decide) hli₂ hrank₂ = none ∧
      sampleSelfOrthogonal A₂ hli₂ hrank₂ none = 0 ∧
      condSomePMF (sampleSelfOrthogonal A₂ hli₂ hrank₂) hne₂ =
        PMF.uniformFinset (soVarietyFinset A₂.generatedBy)
          (nonempty_soVarietyFinset A₂.generatedBy) ∧
      findPlaneH A₃ ⟨3 - 2, by omega⟩ ⟨3 - 1, by omega⟩ (by decide) hli₃ hrank₃ = some G₃ ∧
      (sampleSelfOrthogonal A₃ hli₃ hrank₃ none).toReal < (2 : ℝ) ^ (-(3 : ℝ) / 2) ∧
      condSomePMF (sampleSelfOrthogonal A₃ hli₃ hrank₃) hne₃ =
        PMF.uniformFinset (soVarietyFinset A₃.generatedBy)
          (nonempty_soVarietyFinset A₃.generatedBy) := by
  let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩; dsimp only
  let A₂ : Matrix (Fin 2) (Fin 2) (ZMod 3) := 1
  let A₃ : Matrix (Fin 3) (Fin 3) (ZMod 3) := 1
  have hli₂ := linearIndependent_one_row 2 (ZMod 3)
  have hrank₂ : 2 ≤ (A₂ * A₂ᵀ).rank := by simp [A₂, Matrix.rank_one, Fintype.card_fin]
  have hli₃ := linearIndependent_one_row 3 (ZMod 3)
  have hrank₃ : 2 ≤ (A₃ * A₃ᵀ).rank := by simp [A₃, Matrix.rank_one, Fintype.card_fin]
  have hnone₂ : findPlaneH A₂ ⟨2 - 2, by omega⟩ ⟨2 - 1, by omega⟩
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) hli₂ hrank₂ = none :=
    witness_findPlaneH_none_zmod_three.2.2 hli₂ hrank₂
  have hsso₂0 : sampleSelfOrthogonal A₂ hli₂ hrank₂ none = 0 := by
    rw [sampleSelfOrthogonal_none A₂ hli₂ hrank₂ hnone₂, PMF.map_apply, tsum_fintype]
    exact Finset.sum_eq_zero fun _ _ ↦ by simp
  have hne₂ : sampleSelfOrthogonal A₂ hli₂ hrank₂ none ≠ 1 := hsso₂0 ▸ zero_ne_one
  have hnot_none₃ : ¬ (findPlaneH A₃ ⟨3 - 2, by omega⟩ ⟨3 - 1, by omega⟩
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) hli₃ hrank₃).isNone := by
    rw [findPlaneH_isNone_iff]; intro h
    have hLCD₃ := (Matrix.generatedBy_isLCD_iff_isUnit_mul_transpose hli₃).mpr (by simp)
    have hc := h.1; rw [hLCD₃.euclideanHull_eq_bot, finrank_bot, A₃.generatedBy_eq_span_rows,
      finrank_span_eq_card hli₃, Fintype.card_fin] at hc; omega
  obtain ⟨G₃, hG₃⟩ := Option.ne_none_iff_exists'.mp (mt Option.isNone_iff_eq_none.mpr hnot_none₃)
  have hne₃ := (sampleSelfOrthogonal_none_lt_one A₃ hli₃ hrank₃).ne
  exact ⟨hli₂, hrank₂, hli₃, hrank₃, G₃, hne₂, hne₃, hnone₂, hsso₂0,
    condSomePMF_sampleSelfOrthogonal A₂ hli₂ hrank₂ hne₂, hG₃,
    sampleSelfOrthogonal_none_lt_rpow A₃ hli₃ hrank₃ (by omega),
    condSomePMF_sampleSelfOrthogonal A₃ hli₃ hrank₃ hne₃⟩

end SampleSelfOrthogonalAlgorithm

/-! ### 3. One-Step Hollow-Code Extension Uniformity (`lem:hollow:unif`, §3.3.4) -/

section HollowExtensionUniformity

/-- The finite set of self-orthogonal vectors in `C.euclideanDual \ C.euclideanHull`. -/
def dualSoDiffHullFinset {K : Type*} [CommRing K] [Fintype K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : Finset (Fin n → K) := by
  classical
  exact Finset.univ.filter fun y ↦ y ∈ C.euclideanDual ∧ y ⬝ᵥ y = 0 ∧ y ∉ C.euclideanHull

/-- Definitional expansion of `dualSoDiffHullFinset`. -/
theorem dualSoDiffHullFinset_def {K : Type*} [CommRing K] [Fintype K] {n : ℕ}
    (C : Submodule K (Fin n → K)) :
    dualSoDiffHullFinset C = by
      classical
      exact Finset.univ.filter fun y ↦ y ∈ C.euclideanDual ∧ y ⬝ᵥ y = 0 ∧ y ∉ C.euclideanHull := by
  classical exact dualSoDiffHullFinset.eq_def C

/-- Membership characterization for `dualSoDiffHullFinset`. -/
@[simp, grind =] theorem mem_dualSoDiffHullFinset {K : Type*} [CommRing K] [Fintype K] {n : ℕ}
    {C : Submodule K (Fin n → K)} {y : Fin n → K} :
    y ∈ dualSoDiffHullFinset C ↔ y ∈ C.euclideanDual ∧ y ⬝ᵥ y = 0 ∧ y ∉ C.euclideanHull := by
  classical simp [dualSoDiffHullFinset_def]

private lemma card_dualSoDiffHullFinset_eq_natCard {K : Type*} [CommRing K] [Fintype K] {n : ℕ}
    (C : Submodule K (Fin n → K)) :
    (dualSoDiffHullFinset C).card =
      Nat.card {y : Fin n → K // y ∈ C.euclideanDual ∧ y ⬝ᵥ y = 0 ∧ y ∉ C.euclideanHull} := by
  classical
  rw [dualSoDiffHullFinset_def, Finset.filter_congr_decidable,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Code-independent exact cardinality (in `ℤ`) of `dualSoDiffHullFinset C` for every
`C ∈ TypedHollowCodeSet K n k h χ`. -/
theorem card_dualSoDiffHullFinset_cast_int {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} {χ : ℤ} {C : Submodule K (Fin n → K)}
    (hC : C ∈ TypedHollowCodeSet K n k h χ) :
    ((dualSoDiffHullFinset C).card : ℤ) =
      (Nat.card K : ℤ) ^ h *
        Submodule.lcdNonzeroIsotropicCount (Nat.card K) (quadraticChar K (-1))
          (χ * quadraticChar K (-1) ^ h) (n - k - h) := by
  rcases mem_typedHollowCodeSet.mp hC with ⟨hCk, hCh, hCχ⟩
  have hdim_d : Module.finrank K C.euclideanDual = n - k := by
    have hsum := C.finrank_add_finrank_euclideanDual; rw [Fintype.card_fin, hCk] at hsum; omega
  have h := Submodule.natCard_selfOrthogonal_diff_euclideanHull C.euclideanDual
  rw [Submodule.euclideanHull_euclideanDual, Submodule.euclideanSquareClass_euclideanDual,
    hCh, hCχ, hdim_d] at h
  rwa [card_dualSoDiffHullFinset_eq_natCard]

/-- Code-independent exact cardinality (in `ℕ`) of `dualSoDiffHullFinset C` for every
`C ∈ TypedHollowCodeSet K n k h χ`. -/
theorem card_dualSoDiffHullFinset_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} {χ : ℤ} {C : Submodule K (Fin n → K)}
    (hC : C ∈ TypedHollowCodeSet K n k h χ) :
    (dualSoDiffHullFinset C).card =
      ((Nat.card K : ℤ) ^ h *
        Submodule.lcdNonzeroIsotropicCount (Nat.card K) (quadraticChar K (-1))
          (χ * quadraticChar K (-1) ^ h) (n - k - h)).toNat := by
  rw [← card_dualSoDiffHullFinset_cast_int hC, Int.toNat_natCast]

private lemma finrank_generatedBy_of_li {K : Type*} [Field K] {n k : ℕ}
    {A : Matrix (Fin k) (Fin n) K} (hli : LinearIndependent K A.row) :
    Module.finrank K A.generatedBy = k := by
  rw [A.generatedBy_eq_span_rows, finrank_span_eq_card hli, Fintype.card_fin]

/-- Adjoin `y : Fin n → K` as the last row of `A : Matrix (Fin k) (Fin n) K`. -/
def appendRow {K : Type*} {k n : ℕ} (A : Matrix (Fin k) (Fin n) K) (y : Fin n → K) :
    Matrix (Fin (k + 1)) (Fin n) K :=
  (Matrix.fromRows A (Matrix.of ![y])).submatrix finSumFinEquiv.symm id

/-- Definitional expansion of `appendRow`. -/
theorem appendRow_def {K : Type*} {k n : ℕ} (A : Matrix (Fin k) (Fin n) K) (y : Fin n → K) :
    appendRow A y = (Matrix.fromRows A (Matrix.of ![y])).submatrix finSumFinEquiv.symm id :=
  appendRow.eq_def A y

private lemma generatedBy_single_row {K : Type*} [Field K] {n : ℕ} (y : Fin n → K) :
    (Matrix.of ![y]).generatedBy = K ∙ y := by
  rw [Matrix.generatedBy_eq_span_rows]; congr 1; ext x
  simp only [Set.mem_range, Matrix.row_of, Set.mem_singleton_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi.symm, fun h ↦ ⟨0, h.symm⟩⟩

/-- Code generated by `appendRow A y` equals `A.generatedBy ⊔ K ∙ y`. -/
@[simp] theorem appendRow_generatedBy {K : Type*} [Field K] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) K) (y : Fin n → K) :
    (appendRow A y).generatedBy = A.generatedBy ⊔ K ∙ y := by
  rw [appendRow_def, Matrix.generatedBy_submatrix_rows_eq_of_surjective _ _
      finSumFinEquiv.symm.surjective, Matrix.generatedBy_fromRows, generatedBy_single_row]

/-- Appending a vector `y ∉ A.generatedBy` preserves linear independence of the rows. -/
theorem linearIndependent_appendRow {K : Type*} [Field K] {k n : ℕ}
    {A : Matrix (Fin k) (Fin n) K} (hli : LinearIndependent K A.row) {y : Fin n → K}
    (hy : y ∉ A.generatedBy) : LinearIndependent K (appendRow A y).row := by
  rw [appendRow_def, Fintype.linearIndependent_iff]; intro c hc
  let M' := (Matrix.fromRows A (Matrix.of ![y])).submatrix finSumFinEquiv.symm id
  have hstep : ∀ x, M'.row (finSumFinEquiv x) = (Matrix.fromRows A (Matrix.of ![y])).row x :=
    fun x ↦ by ext j; simp [M', Matrix.row_apply]
  have hrow_inl : ∀ i, (Matrix.fromRows A (Matrix.of ![y])).row (Sum.inl i) = A.row i :=
    fun i ↦ by ext j; simp
  have hrow_inr : (Matrix.fromRows A (Matrix.of ![y])).row (Sum.inr 0) = y := by ext j; simp
  have hsum : (∑ i : Fin k, c (Fin.castAdd 1 i) • A.row i) + c (Fin.natAdd k 0) • y = 0 := by
    have hcomp := (finSumFinEquiv.sum_comp fun i ↦ c i • M'.row i).trans hc
    simp_rw [hstep] at hcomp; rw [Fintype.sum_sum_type, Fin.sum_univ_one] at hcomp
    simpa [hrow_inl, hrow_inr] using hcomp
  have hmem : (∑ i : Fin k, c (Fin.castAdd 1 i) • A.row i) ∈ A.generatedBy :=
    A.generatedBy_eq_span_rows ▸
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hc1 : c (Fin.natAdd k 0) = 0 := by
    by_contra h0
    have hneg : -(c (Fin.natAdd k 0) • y) ∈ A.generatedBy := by
      rwa [← eq_neg_of_add_eq_zero_left hsum]
    have hsm := A.generatedBy.smul_mem (c (Fin.natAdd k 0))⁻¹ (neg_mem hneg)
    rw [neg_neg, smul_smul, inv_mul_cancel₀ h0, one_smul] at hsm; exact hy hsm
  rw [hc1, zero_smul, add_zero] at hsum
  have hc0 := Fintype.linearIndependent_iff.mp hli _ hsum
  intro i; obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  rcases x with i | j
  · simpa using hc0 i
  · fin_cases j; simpa using hc1

private lemma appendRow_mem_typedHollowMatFinset {K : Type*} [Field K] [Fintype K]
    [Invertible (2 : K)] {n k h : ℕ} {χ : ℤ} {A : Matrix (Fin k) (Fin n) K}
    (hA : A ∈ typedHollowMatFinset K n k h χ) {y : Fin n → K}
    (hy : y ∈ dualSoDiffHullFinset A.generatedBy) :
    appendRow A y ∈ typedHollowMatFinset K n (k + 1) (h + 1) χ := by
  rcases mem_typedHollowMatFinset.mp hA with ⟨hli, hh, hχ⟩
  rcases mem_dualSoDiffHullFinset.mp hy with ⟨hyCd, hyy, hyH⟩
  have hyA : y ∉ A.generatedBy := fun hmem ↦ hyH (Submodule.mem_euclideanHull.mpr ⟨hmem, hyCd⟩)
  refine mem_typedHollowMatFinset.mpr ⟨linearIndependent_appendRow hli hyA, ?_, ?_⟩
  · rw [appendRow_generatedBy, Submodule.euclideanHull_sup_span_singleton hyCd hyy,
      Submodule.finrank_sup_span_singleton hyH, hh]
  · rw [appendRow_generatedBy, Submodule.euclideanSquareClass_sup_span_singleton hyCd hyy hyH, hχ]

/-- If `TypedHollowMatSet K n (k + 1) (h + 1) χ` is nonempty and `h ≤ k`, then the count of
nonzero isotropic directions in the LCD part of `C^\perp` is strictly positive. -/
theorem pos_lcdNonzeroIsotropicCount_of_nonempty_typedHollowMatSet_succ {K : Type*} [Field K]
    [Fintype K] [DecidableEq K] [Invertible (2 : K)] {n k h : ℕ} (hhk : h ≤ k) {χ : ℤ}
    (hneSucc : Nonempty (TypedHollowMatSet K n (k + 1) (h + 1) χ)) :
    0 < Submodule.lcdNonzeroIsotropicCount (Nat.card K) (quadraticChar K (-1))
      (χ * quadraticChar K (-1) ^ h) (n - k - h) := by
  have hq3 := FiniteField.three_le_natCard (K := K)
  have hrec := Submodule.natCard_typedHollow_succ_mul_eq (K := K) (ι := Fin n) hhk (χ := χ)
  rw [Fintype.card_fin] at hrec
  obtain ⟨A', hli', hh', hχ'⟩ := hneSucc
  have hne_code : Nonempty {C : Submodule K (Fin n → K) // Module.finrank K C = k + 1 ∧
      Module.finrank K C.euclideanHull = h + 1 ∧ C.euclideanSquareClass = χ} :=
    ⟨⟨A'.generatedBy, finrank_generatedBy_of_li hli', hh', hχ'⟩⟩
  have hS1_pos : (0 : ℤ) < Nat.card {C : Submodule K (Fin n → K) //
      Module.finrank K C = k + 1 ∧ Module.finrank K C.euclideanHull = h + 1 ∧
        C.euclideanSquareClass = χ} := by exact_mod_cast Nat.card_pos
  have hqh1 : (1 : ℤ) < (Nat.card K : ℤ) ^ (h + 1) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 1 < 3)
      (le_trans (Nat.pow_le_pow_left hq3 1) (Nat.pow_le_pow_right (by omega) (by omega)))
  have hrhs_pos := (mul_pos hS1_pos (mul_pos (by omega :
    (0 : ℤ) < (Nat.card K : ℤ) ^ (h + 1) - 1) (pow_pos (by omega) k))).trans_eq hrec
  rcases mul_pos_iff.mp hrhs_pos with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact (mul_pos_iff_of_pos_left (pow_pos (by omega) h)).mp h2
  · exact absurd h1 (not_lt.mpr (Int.natCast_nonneg _))

private lemma dualSoDiffHullFinset_nonempty_of_pos {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Invertible (2 : K)] {n k h : ℕ} {χ : ℤ} {A : Matrix (Fin k) (Fin n) K}
    (hA : A ∈ typedHollowMatFinset K n k h χ)
    (hpos : 0 < Submodule.lcdNonzeroIsotropicCount (Nat.card K) (quadraticChar K (-1))
      (χ * quadraticChar K (-1) ^ h) (n - k - h)) :
    (dualSoDiffHullFinset A.generatedBy).Nonempty := by
  rcases mem_typedHollowMatFinset.mp hA with ⟨hli, hh, hχ⟩
  have hC : A.generatedBy ∈ TypedHollowCodeSet K n k h χ :=
    mem_typedHollowCodeSet.mpr ⟨finrank_generatedBy_of_li hli, hh, hχ⟩
  have hq0 := Nat.card_pos (α := K)
  have hcard : (0 : ℤ) < (dualSoDiffHullFinset A.generatedBy).card := by
    rw [card_dualSoDiffHullFinset_cast_int hC]; exact mul_pos (pow_pos (by omega) h) hpos
  exact Finset.card_pos.mp (by omega)

/-- Under `h ≤ k` and `Nonempty (TypedHollowMatSet K n (k + 1) (h + 1) χ)`, the dual isotropic
extension set `dualSoDiffHullFinset A.generatedBy` is nonempty for every
`A ∈ typedHollowMatFinset K n k h χ`. -/
theorem nonempty_dualSoDiffHullFinset_of_mem {K : Type*} [Field K] [Fintype K] [Invertible (2 : K)]
    {n k h : ℕ} {χ : ℤ} (hhk : h ≤ k)
    (hneSucc : Nonempty (TypedHollowMatSet K n (k + 1) (h + 1) χ))
    {A : Matrix (Fin k) (Fin n) K} (hA : A ∈ typedHollowMatFinset K n k h χ) :
    (dualSoDiffHullFinset A.generatedBy).Nonempty := by
  classical
  exact dualSoDiffHullFinset_nonempty_of_pos hA
    (pos_lcdNonzeroIsotropicCount_of_nonempty_typedHollowMatSet_succ hhk hneSucc)

/-- Empty-fiber equivalence (`lem:hollow:unif`): assuming `h ≤ k` and
`Nonempty (TypedHollowMatSet K n k h χ)`, `TypedHollowMatSet K n (k + 1) (h + 1) χ` is nonempty
if and only if `0 < lcdNonzeroIsotropicCount q ε (χ * ε ^ h) (n - k - h)`. -/
theorem nonempty_typedHollowMatSet_succ_iff {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} (hhk : h ≤ k) {χ : ℤ}
    (hne : Nonempty (TypedHollowMatSet K n k h χ)) :
    Nonempty (TypedHollowMatSet K n (k + 1) (h + 1) χ) ↔
      0 < Submodule.lcdNonzeroIsotropicCount (Nat.card K) (quadraticChar K (-1))
        (χ * quadraticChar K (-1) ^ h) (n - k - h) := by
  refine ⟨pos_lcdNonzeroIsotropicCount_of_nonempty_typedHollowMatSet_succ hhk, fun hpos ↦ ?_⟩
  obtain ⟨A, hli, hh, hχ⟩ := hne
  have hA : A ∈ typedHollowMatFinset K n k h χ := mem_typedHollowMatFinset.mpr ⟨hli, hh, hχ⟩
  obtain ⟨y, hy⟩ := dualSoDiffHullFinset_nonempty_of_pos hA hpos
  exact ⟨⟨appendRow A y, mem_typedHollowMatFinset.mp (appendRow_mem_typedHollowMatFinset hA hy)⟩⟩

private lemma row_mul_eq_vecMul {K : Type*} [CommRing K] {k m n : ℕ}
    (M : Matrix (Fin k) (Fin m) K) (G : Matrix (Fin m) (Fin n) K) (i : Fin k) :
    (M * G).row i = M.row i ᵥ* G := by
  ext j; simp [Matrix.row, Matrix.mul_apply, Matrix.vecMul_eq_sum]

private lemma changeBasis_mul {K : Type*} [Field K] {n k : ℕ} {C : Submodule K (Fin n → K)}
    (G G' : Matrix (Fin k) (Fin n) K) (hG : G.generatedBy = C) (hliG : LinearIndependent K G.row)
    (hG' : ∀ i, G'.row i ∈ C) :
    let e := ((TauCeti.LinearCode.isGeneratorMatrix_def C G).mpr hG).encodingEquiv hliG
    (Matrix.of fun i ↦ (e.symm ⟨G'.row i, hG' i⟩ : Fin k → K)) * G = G' := by
  intro e; ext i j
  have hv := ((TauCeti.LinearCode.isGeneratorMatrix_def C G).mpr hG).coe_encodingEquiv_apply hliG
    (e.symm ⟨G'.row i, hG' i⟩)
  change (e (e.symm ⟨G'.row i, hG' i⟩) : Fin n → K) = _ at hv
  simpa [Matrix.mul_apply, Matrix.vecMul_eq_sum] using (congrFun hv j).symm

private lemma gl_mul_injective {K : Type*} [Field K] {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) K} (hM : LinearIndependent K M.row) :
    Function.Injective fun U : GL (Fin m) K ↦ (U : Matrix (Fin m) (Fin m) K) * M := by
  intro U₁ U₂ h; apply Units.ext; ext i j
  have hi := congrArg (fun X : Matrix (Fin m) (Fin n) K ↦ X.row i) h
  rw [row_mul_eq_vecMul, row_mul_eq_vecMul] at hi
  exact congrFun (Matrix.vecMul_injective_iff.mpr hM hi) j

private lemma exists_gl_mul_eq {K : Type*} [Field K] {m n : ℕ}
    {M A' : Matrix (Fin m) (Fin n) K} (hM : LinearIndependent K M.row)
    (hA' : LinearIndependent K A'.row) (hgen : A'.generatedBy = M.generatedBy) :
    ∃ U : GL (Fin m) K, (U : Matrix (Fin m) (Fin m) K) * M = A' := by
  let eM := ((TauCeti.LinearCode.isGeneratorMatrix_def M.generatedBy M).mpr rfl).encodingEquiv hM
  let eA' :=
    ((TauCeti.LinearCode.isGeneratorMatrix_def M.generatedBy A').mpr hgen).encodingEquiv hA'
  have hmemM : ∀ i, M.row i ∈ M.generatedBy := Matrix.row_mem_generatedBy M
  have hmemA' : ∀ i, A'.row i ∈ M.generatedBy := fun i ↦ hgen ▸ Matrix.row_mem_generatedBy A' i
  let U := Matrix.of fun i ↦ (eM.symm ⟨A'.row i, hmemA' i⟩ : Fin m → K)
  let V := Matrix.of fun i ↦ (eA'.symm ⟨M.row i, hmemM i⟩ : Fin m → K)
  have hUM : U * M = A' := changeBasis_mul M A' rfl hM hmemA'
  have hVA' : V * A' = M := changeBasis_mul A' M hgen hA' hmemM
  have hcancel : ∀ {G : Matrix (Fin m) (Fin n) K} (_ : LinearIndependent K G.row)
      {X Y : Matrix (Fin m) (Fin m) K}, X * G = Y * G → X = Y := fun hli X Y hXY ↦ by
    ext i j; have hi := congrArg (fun Z : Matrix (Fin m) (Fin n) K ↦ Z.row i) hXY
    rw [row_mul_eq_vecMul, row_mul_eq_vecMul] at hi
    exact congrFun (Matrix.vecMul_injective_iff.mpr hli hi) j
  refine ⟨⟨U, V, hcancel hA' (by rw [Matrix.mul_assoc, hVA', hUM, Matrix.one_mul]),
    hcancel hM (by rw [Matrix.mul_assoc, hUM, hVA', Matrix.one_mul])⟩, hUM⟩

private lemma map_gl_mul_apply_of_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K] {m n : ℕ}
    {M A' : Matrix (Fin m) (Fin n) K} (hM : LinearIndependent K M.row)
    (hA' : LinearIndependent K A'.row) (hgen : A'.generatedBy = M.generatedBy) :
    ((PMF.uniformFintype (GL (Fin m) K)).map fun U : GL (Fin m) K ↦
        (U : Matrix (Fin m) (Fin m) K) * M) A' = (Nat.card (GL (Fin m) K) : ℝ≥0∞)⁻¹ := by
  classical
  obtain ⟨U₀, hU₀⟩ := exists_gl_mul_eq hM hA' hgen
  rw [PMF.map_apply, tsum_eq_single U₀]
  · split_ifs with hEq
    · rw [PMF.uniformFintype_apply, ← Nat.card_eq_fintype_card]
    · exact absurd hU₀.symm hEq
  · intro U hU; split_ifs with hEq
    · exact (hU (gl_mul_injective hM (hEq.symm.trans hU₀.symm))).elim
    · rfl

private lemma map_gl_mul_apply_of_ne {K : Type*} [Field K] [Fintype K] [DecidableEq K] {m n : ℕ}
    {M A' : Matrix (Fin m) (Fin n) K} (hM : LinearIndependent K M.row)
    (hne : ¬ (LinearIndependent K A'.row ∧ A'.generatedBy = M.generatedBy)) :
    ((PMF.uniformFintype (GL (Fin m) K)).map fun U : GL (Fin m) K ↦
        (U : Matrix (Fin m) (Fin m) K) * M) A' = 0 := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  refine Finset.sum_eq_zero fun U _ ↦ ?_
  split_ifs with hEq
  · exfalso; apply hne; rw [hEq]
    refine ⟨Matrix.vecMul_injective_iff.mp fun a b hab ↦ ?_,
      Matrix.generatedBy_mul_eq_of_isUnit _ _ ⟨U, rfl⟩⟩
    have h1 : (a ᵥ* (U : Matrix (Fin m) (Fin m) K)) ᵥ* M =
        (b ᵥ* (U : Matrix (Fin m) (Fin m) K)) ᵥ* M := by simpa [Matrix.vecMul_vecMul] using hab
    simpa [Matrix.vecMul_vecMul] using congrArg
      (· ᵥ* ((U⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))
      (Matrix.vecMul_injective_iff.mpr hM h1)
  · rfl

private lemma card_subcode_extension_fiber {K : Type*} [Field K] [Finite K] {n k h : ℕ}
    (hhk : h ≤ k) (C' : Submodule K (Fin n → K)) (hC'k : Module.finrank K C' = k + 1)
    (hC'h : Module.finrank K C'.euclideanHull = h + 1) :
    Nat.card (Σ C : {C : Submodule K (Fin n → K) //
        C ≤ C' ∧ Module.finrank K C = k ∧ Module.finrank K ↥(C ⊓ C'.euclideanHull) = h},
      {y : Fin n → K // y ∈ C'.euclideanHull ∧ y ∉ C.1}) =
      (Nat.card K ^ (h + 1) - 1) * Nat.card K ^ k := by
  classical
  let Tsub := {C : Submodule K (Fin n → K) //
    C ≤ C' ∧ Module.finrank K C = k ∧ Module.finrank K ↥(C ⊓ C'.euclideanHull) = h}
  have : Fintype Tsub := Fintype.ofFinite Tsub
  rw [Nat.card_sigma]
  have hinner : ∀ C : Tsub, Nat.card {y : Fin n → K // y ∈ C'.euclideanHull ∧ y ∉ C.1} =
      Nat.card K ^ h * (Nat.card K - 1) := fun C ↦ by
    have hsplit : Nat.card {y : C'.euclideanHull // y.1 ∈ C.1} +
        Nat.card {y : C'.euclideanHull // y.1 ∉ C.1} = Nat.card C'.euclideanHull := by
      rw [← Nat.card_sum]; exact Nat.card_congr (Equiv.sumCompl _)
    have heq1 : {y : C'.euclideanHull // y.1 ∈ C.1} ≃ ↥(C.1 ⊓ C'.euclideanHull) :=
      ⟨fun y ↦ ⟨y.1.1, y.2, y.1.2⟩, fun y ↦ ⟨⟨y.1, y.2.2⟩, y.2.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have heq2 : {y : C'.euclideanHull // y.1 ∉ C.1} ≃
        {y : Fin n → K // y ∈ C'.euclideanHull ∧ y ∉ C.1} :=
      ⟨fun y ↦ ⟨y.1.1, y.1.2, y.2⟩, fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr heq1, Nat.card_congr heq2,
      Module.natCard_eq_pow_finrank (K := K) (V := ↥(C.1 ⊓ C'.euclideanHull)),
      Module.natCard_eq_pow_finrank (K := K) (V := ↥C'.euclideanHull), C.2.2.2, hC'h] at hsplit
    have hq1 : 1 ≤ Nat.card K := Nat.card_pos
    rw [pow_succ, Nat.mul_sub_left_distrib, mul_one] at *; omega
  let H₀ : Submodule K C' := C'.euclideanHull.comap C'.subtype
  have hHle : C'.euclideanHull ≤ C' := C'.euclideanHull_le_self
  have heqT : Tsub ≃ {b : Submodule K C' //
      Module.finrank K b = k ∧ Module.finrank K ↥(b ⊓ H₀) = h} :=
    { toFun := fun C ↦ ⟨C.1.comap C'.subtype,
        (Submodule.comapSubtypeEquivOfLe C.2.1).finrank_eq.trans C.2.2.1, by
          have hmap : ((C.1.comap C'.subtype) ⊓ H₀).map C'.subtype = C.1 ⊓ C'.euclideanHull := by
            rw [Submodule.map_inf _ C'.injective_subtype,
              Submodule.map_comap_eq_self (C'.range_subtype.symm ▸ C.2.1),
              Submodule.map_comap_eq_self (C'.range_subtype.symm ▸ hHle)]
          rw [← Submodule.finrank_map_subtype_eq C', hmap, C.2.2.2]⟩
      invFun := fun b ↦ ⟨b.1.map C'.subtype, Submodule.map_subtype_le C' b.1,
        (Submodule.finrank_map_subtype_eq C' b.1).trans b.2.1, by
          have hmap : (b.1 ⊓ H₀).map C'.subtype = b.1.map C'.subtype ⊓ C'.euclideanHull := by
            rw [Submodule.map_inf _ C'.injective_subtype,
              Submodule.map_comap_eq_self (C'.range_subtype.symm ▸ hHle)]
          rw [← hmap, Submodule.finrank_map_subtype_eq, b.2.2]⟩
      left_inv := fun C ↦ Subtype.ext (Submodule.map_comap_eq_self (C'.range_subtype.symm ▸ C.2.1))
      right_inv := fun b ↦ Subtype.ext (Submodule.comap_map_eq_self (by simp)) }
  have hTsub : Nat.card Tsub = qBinom (Nat.card K) (h + 1) h * Nat.card K ^ (k - h) := by
    rw [Nat.card_congr heqT, Submodule.natCard_finrank_eq_and_finrank_inf_eq H₀ hhk,
      (Submodule.comapSubtypeEquivOfLe hHle).finrank_eq, hC'k, hC'h,
      show k + 1 - (h + 1) = k - h by omega, qBinom_self, mul_one,
      show h + 1 - h = 1 by omega, one_mul]
  rw [Finset.sum_congr rfl fun C _ ↦ hinner C, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.cast_id, ← Nat.card_eq_fintype_card, hTsub]
  have hring : qBinom (Nat.card K) (h + 1) h * Nat.card K ^ (k - h) *
      (Nat.card K ^ h * (Nat.card K - 1)) =
      (qBinom (Nat.card K) (h + 1) h * (Nat.card K - 1)) *
        (Nat.card K ^ (k - h) * Nat.card K ^ h) := by ring
  rw [hring, qBinom_succ_self_mul_sub_one, ← pow_add, Nat.sub_add_cancel hhk]

private lemma card_mat_extension_fiber {K : Type*} [Field K] [Fintype K] [Invertible (2 : K)]
    {n k h : ℕ} (hhk : h ≤ k) {χ : ℤ} {C' : Submodule K (Fin n → K)}
    (hC'k : Module.finrank K C' = k + 1) (hC'h : Module.finrank K C'.euclideanHull = h + 1)
    (hC'χ : C'.euclideanSquareClass = χ) :
    (∑ A ∈ typedHollowMatFinset K n k h χ,
      ∑ y ∈ dualSoDiffHullFinset A.generatedBy,
        if A.generatedBy ⊔ K ∙ y = C' then 1 else 0) =
      Nat.card (GL (Fin k) K) * ((Nat.card K ^ (h + 1) - 1) * Nat.card K ^ k) := by
  classical
  let S_mat := {A : Matrix (Fin k) (Fin n) K // A ∈ typedHollowMatFinset K n k h χ}
  let L_mat := Σ A : S_mat,
    {y : Fin n → K // y ∈ dualSoDiffHullFinset A.1.generatedBy ∧ A.1.generatedBy ⊔ K ∙ y = C'}
  have hsum_card : (∑ A ∈ typedHollowMatFinset K n k h χ,
      ∑ y ∈ dualSoDiffHullFinset A.generatedBy,
        if A.generatedBy ⊔ K ∙ y = C' then 1 else 0) = Nat.card L_mat := by
    simp_rw [← Finset.card_filter, ← Finset.card_sigma]
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun p ↦ ⟨⟨p.1.1, (Finset.mem_sigma.mp p.2).1⟩,
          ⟨p.1.2, Finset.mem_filter.mp (Finset.mem_sigma.mp p.2).2⟩⟩
        invFun := fun q ↦
          ⟨⟨q.1.1, q.2.1⟩, Finset.mem_sigma.mpr ⟨q.1.2, Finset.mem_filter.mpr q.2.2⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  let S_code := {C : Submodule K (Fin n → K) // C ∈ TypedHollowCodeSet K n k h χ}
  let R_code := Σ C : S_code, {y : Fin n → K // y ∈ dualSoDiffHullFinset C.1 ∧ C.1 ⊔ K ∙ y = C'}
  let Mid := Σ C : S_code, {A : FullRankMat K n k // A.1.generatedBy = C.1} ×
    {y : Fin n → K // y ∈ dualSoDiffHullFinset C.1 ∧ C.1 ⊔ K ∙ y = C'}
  have e_left : L_mat ≃ Mid :=
    { toFun := fun ⟨⟨A, hA⟩, ⟨y, hy⟩⟩ ↦ have hAm := mem_typedHollowMatFinset.mp hA
        ⟨⟨A.generatedBy, mem_typedHollowCodeSet.mpr ⟨finrank_generatedBy_of_li hAm.1, hAm.2⟩⟩,
          ⟨⟨A, hAm.1⟩, rfl⟩, ⟨y, hy⟩⟩
      invFun := fun ⟨⟨C, hC⟩, ⟨⟨A, hli⟩, hAC⟩, ⟨y, hy⟩⟩ ↦ have hCm := mem_typedHollowCodeSet.mp hC
        ⟨⟨A, mem_typedHollowMatFinset.mpr ⟨hli, hAC ▸ hCm.2⟩⟩, ⟨y, by simpa only [hAC] using hy⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨C, _⟩, ⟨⟨A, _⟩, hAC⟩, ⟨_, _⟩⟩ ↦ by
        have h' : A.generatedBy = C := hAC; subst h'; rfl }
  have e_mid : Mid ≃ GL (Fin k) K × R_code :=
    { toFun := fun ⟨C, A, y⟩ ↦ ((fiberEquivGL C.1 (mem_typedHollowCodeSet.mp C.2).1).symm A, ⟨C, y⟩)
      invFun := fun ⟨U, ⟨C, y⟩⟩ ↦ ⟨C, (fiberEquivGL C.1 (mem_typedHollowCodeSet.mp C.2).1) U, y⟩
      left_inv := fun ⟨_, _, _⟩ ↦ by simp, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ by simp }
  let Tsub := {C : Submodule K (Fin n → K) //
    C ≤ C' ∧ Module.finrank K C = k ∧ Module.finrank K ↥(C ⊓ C'.euclideanHull) = h}
  let R_sub := Σ C : Tsub, {y : Fin n → K // y ∈ C'.euclideanHull ∧ y ∉ C.1}
  have hcode_eqv : R_code ≃ R_sub :=
    { toFun := fun ⟨⟨C, hC⟩, ⟨y, hy, hsup⟩⟩ ↦
        have hCm := mem_typedHollowCodeSet.mp hC
        have hym := mem_dualSoDiffHullFinset.mp hy
        have hyC : y ∉ C := fun hmem ↦ hym.2.2 (Submodule.mem_euclideanHull.mpr ⟨hmem, hym.1⟩)
        have hChull : C'.euclideanHull = C.euclideanHull ⊔ K ∙ y :=
          hsup ▸ Submodule.euclideanHull_sup_span_singleton hym.1 hym.2.1
        have hinf : C ⊓ C'.euclideanHull = C.euclideanHull := by
          rw [hChull]; refine le_antisymm ?_ (le_inf C.euclideanHull_le_self le_sup_left)
          rintro x ⟨hxC, hx_sup⟩
          obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hx_sup
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
          have ha0 : a = 0 := by
            by_contra ha
            have hay : a • y ∈ C := by simpa using sub_mem hxC (C.euclideanHull_le_self hu)
            exact hyC (by simpa [smul_smul, inv_mul_cancel₀ ha] using smul_mem C a⁻¹ hay)
          simpa [ha0] using hu
        ⟨⟨C, hsup ▸ le_sup_left, hCm.1, by rw [hinf, hCm.2.1]⟩,
          ⟨y, hChull.symm ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self y), hyC⟩⟩
      invFun := fun ⟨⟨C, hCC', hCk, hinfdim⟩, ⟨y, hyH', hyC⟩⟩ ↦
        have hyCd : y ∈ C.euclideanDual :=
          Submodule.euclideanDual_antitone hCC' (Submodule.mem_euclideanHull.mp hyH').2
        have hyy : y ⬝ᵥ y = 0 := Submodule.mem_euclideanDual.mp
          (Submodule.mem_euclideanHull.mp hyH').2 y (Submodule.mem_euclideanHull.mp hyH').1
        have hsup : C ⊔ K ∙ y = C' := Submodule.sup_span_singleton_eq_of_le_of_finrank_eq hCC'
          (C'.euclideanHull_le_self hyH') hyC (by omega)
        have hChull : C.euclideanHull = C ⊓ C'.euclideanHull := by
          have h1 := Submodule.euclideanHull_sup_span_singleton hyCd hyy; rw [hsup] at h1
          refine le_antisymm (by rw [h1]; exact le_inf C.euclideanHull_le_self le_sup_left) ?_
          intro x ⟨hxC, hxH'⟩; exact Submodule.mem_euclideanHull.mpr
            ⟨hxC, Submodule.euclideanDual_antitone hCC' (Submodule.mem_euclideanHull.mp hxH').2⟩
        have hyH : y ∉ C.euclideanHull := fun hmem ↦ hyC (C.euclideanHull_le_self hmem)
        ⟨⟨C, mem_typedHollowCodeSet.mpr ⟨hCk, by rw [hChull, hinfdim],
            by rw [← Submodule.euclideanSquareClass_sup_span_singleton hyCd hyy hyH, hsup, hC'χ]⟩⟩,
          ⟨y, mem_dualSoDiffHullFinset.mpr ⟨hyCd, hyy, hyH⟩, hsup⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [hsum_card, Nat.card_congr (e_left.trans e_mid), Nat.card_prod, Nat.card_congr hcode_eqv,
    card_subcode_extension_fiber hhk C' hC'k hC'h]

/-- One-step hollow-code extension distribution (`lem:hollow:unif`): sample
`A ← typedHollowMatPMF K n k h χ hne`, `y ← Unif(dualSoDiffHullFinset A.generatedBy)`,
`U ← Unif(GL_{k+1}(K))`, and return `U * appendRow A y`. -/
def extendHollowMatStep {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Invertible (2 : K)]
    (n k h : ℕ) (χ : ℤ) (hhk : h ≤ k)
    (hne : Nonempty (TypedHollowMatSet K n k h χ))
    (hneSucc : Nonempty (TypedHollowMatSet K n (k + 1) (h + 1) χ)) :
    PMF (Matrix (Fin (k + 1)) (Fin n) K) :=
  (typedHollowMatPMF K n k h χ hne).bind fun A ↦
    if hA : A ∈ typedHollowMatFinset K n k h χ then
      (PMF.uniformFinset (dualSoDiffHullFinset A.generatedBy)
        (nonempty_dualSoDiffHullFinset_of_mem hhk hneSucc hA)).bind fun y ↦
        (PMF.uniformFintype (GL (Fin (k + 1)) K)).map fun U : GL (Fin (k + 1)) K ↦
          (U : Matrix (Fin (k + 1)) (Fin (k + 1)) K) * appendRow A y
    else PMF.pure 0

/-- Definitional expansion of `extendHollowMatStep`. -/
theorem extendHollowMatStep_def {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] (n k h : ℕ) (χ : ℤ) (hhk : h ≤ k)
    (hne : Nonempty (TypedHollowMatSet K n k h χ))
    (hneSucc : Nonempty (TypedHollowMatSet K n (k + 1) (h + 1) χ)) :
    extendHollowMatStep n k h χ hhk hne hneSucc =
      (typedHollowMatPMF K n k h χ hne).bind fun A ↦
        if hA : A ∈ typedHollowMatFinset K n k h χ then
          (PMF.uniformFinset (dualSoDiffHullFinset A.generatedBy)
            (nonempty_dualSoDiffHullFinset_of_mem hhk hneSucc hA)).bind fun y ↦
            (PMF.uniformFintype (GL (Fin (k + 1)) K)).map fun U : GL (Fin (k + 1)) K ↦
              (U : Matrix (Fin (k + 1)) (Fin (k + 1)) K) * appendRow A y
        else PMF.pure 0 :=
  extendHollowMatStep.eq_def n k h χ hhk hne hneSucc

/-- Exact one-step uniformity (`lem:hollow:unif`): `extendHollowMatStep` equals
`typedHollowMatPMF K n (k + 1) (h + 1) χ hneSucc`. -/
theorem lem_hollow_unif {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Invertible (2 : K)]
    (n k h : ℕ) (χ : ℤ) (hhk : h ≤ k)
    (hne : Nonempty (TypedHollowMatSet K n k h χ))
    (hneSucc : Nonempty (TypedHollowMatSet K n (k + 1) (h + 1) χ)) :
    extendHollowMatStep n k h χ hhk hne hneSucc =
      typedHollowMatPMF K n (k + 1) (h + 1) χ hneSucc := by
  classical
  let d : ℕ := ((Nat.card K : ℤ) ^ h *
    Submodule.lcdNonzeroIsotropicCount (Nat.card K) (quadraticChar K (-1))
      (χ * quadraticChar K (-1) ^ h) (n - k - h)).toNat
  have hmul : (0 : ℤ) < (Nat.card K : ℤ) ^ h *
      Submodule.lcdNonzeroIsotropicCount (Nat.card K) (quadraticChar K (-1))
        (χ * quadraticChar K (-1) ^ h) (n - k - h) :=
    mul_pos (pow_pos (by exact_mod_cast (Nat.card_pos (α := K))) h)
      (pos_lcdNonzeroIsotropicCount_of_nonempty_typedHollowMatSet_succ hhk hneSucc)
  have hd_pos : 0 < d := Int.lt_toNat.mpr hmul
  have hd_int : (d : ℤ) = (Nat.card K : ℤ) ^ h *
      Submodule.lcdNonzeroIsotropicCount (Nat.card K) (quadraticChar K (-1))
        (χ * quadraticChar K (-1) ^ h) (n - k - h) := Int.toNat_of_nonneg hmul.le
  ext A'
  rw [extendHollowMatStep_def, PMF.bind_apply, tsum_eq_sum (s := typedHollowMatFinset K n k h χ)
    fun A hA ↦ by simp [typedHollowMatPMF_apply_of_notMem hne (mt mem_typedHollowMatFinset.mpr hA)]]
  by_cases hA' : A' ∈ typedHollowMatFinset K n (k + 1) (h + 1) χ
  · have hA'm := mem_typedHollowMatFinset.mp hA'
    rw [typedHollowMatPMF_apply_of_mem hneSucc hA'm]
    let m₀ := (typedHollowMatFinset K n k h χ).card
    let m₁ := (typedHollowMatFinset K n (k + 1) (h + 1) χ).card
    let s₀ := (TypedHollowCodeSet K n k h χ).card
    let s₁ := (TypedHollowCodeSet K n (k + 1) (h + 1) χ).card
    let g₀ := Nat.card (GL (Fin k) K); let g₁ := Nat.card (GL (Fin (k + 1)) K)
    let f := (Nat.card K ^ (h + 1) - 1) * Nat.card K ^ k
    have hstep : ∀ A ∈ typedHollowMatFinset K n k h χ,
        typedHollowMatPMF K n k h χ hne A *
          (if hA : A ∈ typedHollowMatFinset K n k h χ then
            (PMF.uniformFinset (dualSoDiffHullFinset A.generatedBy)
              (nonempty_dualSoDiffHullFinset_of_mem hhk hneSucc hA)).bind fun y ↦
              (PMF.uniformFintype (GL (Fin (k + 1)) K)).map fun U : GL (Fin (k + 1)) K ↦
                (U : Matrix (Fin (k + 1)) (Fin (k + 1)) K) * appendRow A y
          else PMF.pure 0) A' =
        ∑ y ∈ dualSoDiffHullFinset A.generatedBy,
          (if A.generatedBy ⊔ K ∙ y = A'.generatedBy then 1 else 0 : ℕ) *
            ((m₀ : ℝ≥0∞)⁻¹ * (d : ℝ≥0∞)⁻¹ * (g₁ : ℝ≥0∞)⁻¹) := fun A hA ↦ by
      have hAm := mem_typedHollowMatFinset.mp hA
      have hC : A.generatedBy ∈ TypedHollowCodeSet K n k h χ :=
        mem_typedHollowCodeSet.mpr ⟨finrank_generatedBy_of_li hAm.1, hAm.2⟩
      rw [typedHollowMatPMF_apply_of_mem hne hAm]; split_ifs
      rw [PMF.bind_apply, tsum_eq_sum (s := dualSoDiffHullFinset A.generatedBy) fun y hy ↦
        by simp [PMF.uniformFinset_apply_of_notMem _ hy], Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hAy_li := (mem_typedHollowMatFinset.mp (appendRow_mem_typedHollowMatFinset hA hy)).1
      rw [PMF.uniformFinset_apply_of_mem _ hy, card_dualSoDiffHullFinset_eq hC]
      by_cases hgen : A.generatedBy ⊔ K ∙ y = A'.generatedBy
      · rw [map_gl_mul_apply_of_eq hAy_li hA'm.1 (by rw [appendRow_generatedBy, hgen])]
        simp only [hgen, ↓reduceIte, Nat.cast_one, one_mul, mul_assoc]; rfl
      · rw [map_gl_mul_apply_of_ne hAy_li fun p ↦ hgen (by rw [← appendRow_generatedBy, ← p.2])]
        simp only [hgen, ↓reduceIte, Nat.cast_zero, zero_mul, mul_zero]
    rw [Finset.sum_congr rfl hstep]; simp_rw [← Finset.sum_mul, ← Nat.cast_sum]
    have hfib := card_mat_extension_fiber hhk (finrank_generatedBy_of_li hA'm.1) hA'm.2.1 hA'm.2.2
    have hm₀_eq : m₀ = s₀ * g₀ := by
      dsimp only [m₀, s₀, g₀]; rw [card_typedHollowMatFinset_eq_natCard,
        natCard_typedHollowMatSet_eq_card_typedHollowCodeSet_mul_card_GL]
    have hm₁_eq : m₁ = s₁ * g₁ := by
      dsimp only [m₁, s₁, g₁]; rw [card_typedHollowMatFinset_eq_natCard,
        natCard_typedHollowMatSet_eq_card_typedHollowCodeSet_mul_card_GL]
    have hrec_nat : s₁ * f = s₀ * d := by
      have hrec := Submodule.natCard_typedHollow_succ_mul_eq (K := K) (ι := Fin n) hhk (χ := χ)
      rw [Fintype.card_fin, ← card_typedHollowCodeSet_eq_natCard,
        ← card_typedHollowCodeSet_eq_natCard, ← hd_int] at hrec
      have hf_int : (f : ℤ) = ((Nat.card K : ℤ) ^ (h + 1) - 1) * (Nat.card K : ℤ) ^ k := by
        dsimp only [f]; rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ Nat.card_pos),
          Nat.cast_pow, Nat.cast_pow, Nat.cast_one]
      rw [← hf_int] at hrec; exact_mod_cast hrec
    have hnat_mul : m₀ * d * g₁ = m₁ * (g₀ * f) := by
      calc m₀ * d * g₁ = (s₀ * d) * g₀ * g₁ := by rw [hm₀_eq]; ring
        _ = (s₁ * f) * g₀ * g₁ := by rw [hrec_nat]
        _ = m₁ * (g₀ * f) := by rw [hm₁_eq]; ring
    have hm₀0 : (m₀ : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (nonempty_typedHollowMatFinset hne)).ne'
    have hm₁0 : (m₁ : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (nonempty_typedHollowMatFinset hneSucc)).ne'
    have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hf0 : (f : ℝ≥0∞) ≠ 0 := by
      have hq3 := FiniteField.three_le_natCard (K := K)
      have h1 : 1 < Nat.card K ^ (h + 1) := lt_of_lt_of_le (by decide : 1 < 3)
        (le_trans (Nat.pow_le_pow_left hq3 1) (Nat.pow_le_pow_right (by omega) (by omega)))
      exact Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.sub_pos_of_lt h1) (pow_pos Nat.card_pos _)).ne'
    have hg₀f_0 : ((g₀ * f : ℕ) : ℝ≥0∞) ≠ 0 := by
      rw [Nat.cast_mul]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := GL (Fin k) K)).ne') hf0
    have hinv_eq : (m₀ : ℝ≥0∞)⁻¹ * (d : ℝ≥0∞)⁻¹ * (g₁ : ℝ≥0∞)⁻¹ = ((m₀ * d * g₁ : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [Nat.cast_mul, Nat.cast_mul, ENNReal.mul_inv (Or.inl (mul_ne_zero hm₀0 hd0))
        (Or.inl (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))),
        ENNReal.mul_inv (Or.inl hm₀0) (Or.inl (ENNReal.natCast_ne_top _))]
    rw [show (∑ A ∈ typedHollowMatFinset K n k h χ, ∑ y ∈ dualSoDiffHullFinset A.generatedBy,
        if A.generatedBy ⊔ K ∙ y = A'.generatedBy then 1 else 0) = g₀ * f from hfib,
      hinv_eq, hnat_mul, Nat.cast_mul m₁ (g₀ * f),
      ENNReal.mul_inv (Or.inl hm₁0) (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc,
      mul_comm ((g₀ * f : ℕ) : ℝ≥0∞) _, mul_assoc,
      ENNReal.mul_inv_cancel hg₀f_0 (ENNReal.natCast_ne_top _), mul_one]
  · rw [typedHollowMatPMF_apply_of_notMem hneSucc (mt mem_typedHollowMatFinset.mpr hA')]
    refine Finset.sum_eq_zero fun A hA ↦ ?_; split_ifs
    rw [PMF.bind_apply, tsum_eq_sum (s := dualSoDiffHullFinset A.generatedBy) fun y hy ↦
      by simp [PMF.uniformFinset_apply_of_notMem _ hy]]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y hy ↦ mul_eq_zero_of_right _ ?_)
    have hAy := mem_typedHollowMatFinset.mp (appendRow_mem_typedHollowMatFinset hA hy)
    exact map_gl_mul_apply_of_ne hAy.1 fun p ↦
      hA' (mem_typedHollowMatFinset.mpr ⟨p.1, p.2.symm ▸ hAy.2⟩)

/-- Concrete `ZMod 3` non-vacuity witness for `lem_hollow_unif` at `(n, k, h, χ) = (4, 1, 1, 1)`
extending the 1-dimensional self-orthogonal code `⟨[1, 1, 1, 0]⟩` to a uniform 2-dimensional
self-dual code generator matrix over `ZMod 3`. -/
theorem witness_extendHollowMatStep_zmod_three :
    let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
    let A₁ : Matrix (Fin 1) (Fin 4) (ZMod 3) := ![![1, 1, 1, 0]]
    let y₀ : Fin 4 → ZMod 3 := ![1, 2, 0, 1]
    ∃ (hne₁ : Nonempty (TypedHollowMatSet (ZMod 3) 4 1 1 1))
      (hne₂ : Nonempty (TypedHollowMatSet (ZMod 3) 4 2 2 1)),
      A₁ ∈ typedHollowMatFinset (ZMod 3) 4 1 1 1 ∧
      y₀ ∈ dualSoDiffHullFinset A₁.generatedBy ∧
      (dualSoDiffHullFinset A₁.generatedBy).card = 12 ∧
      extendHollowMatStep 4 1 1 1 (le_refl 1) hne₁ hne₂ =
        typedHollowMatPMF (ZMod 3) 4 2 2 1 hne₂ := by
  let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩; dsimp only
  let A₁ : Matrix (Fin 1) (Fin 4) (ZMod 3) := ![![1, 1, 1, 0]]
  let y₀ : Fin 4 → ZMod 3 := ![1, 2, 0, 1]
  have hli₁ : LinearIndependent (ZMod 3) A₁.row := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    have h0 := congrFun hc 0; simp [A₁] at h0; exact h0.resolve_right (by decide)
  have hso₁ : A₁.generatedBy.IsSelfOrthogonal :=
    Submodule.isSelfOrthogonal_iff.mpr fun u hu v hv ↦ by
      obtain ⟨cu, rfl⟩ := Matrix.mem_generatedBy_iff.mp hu
      obtain ⟨cv, rfl⟩ := Matrix.mem_generatedBy_iff.mp hv
      rw [Matrix.vecMul_eq_sum, Fin.sum_univ_one, Matrix.vecMul_eq_sum, Fin.sum_univ_one,
        smul_dotProduct, dotProduct_smul, show A₁ 0 ⬝ᵥ A₁ 0 = 0 by decide, smul_zero, smul_zero]
  have hh₁ : Module.finrank (ZMod 3) A₁.generatedBy.euclideanHull = 1 := by
    rw [Submodule.euclideanHull_eq_self_iff_isSelfOrthogonal.mpr hso₁,
      finrank_generatedBy_of_li hli₁]
  have hχ₁ := Submodule.euclideanSquareClass_of_isSelfOrthogonal hso₁
  have hA₁ : A₁ ∈ typedHollowMatFinset (ZMod 3) 4 1 1 1 :=
    mem_typedHollowMatFinset.mpr ⟨hli₁, hh₁, hχ₁⟩
  have hy₀_dual : y₀ ∈ A₁.generatedBy.euclideanDual := by
    rw [Submodule.mem_euclideanDual]; intro x hx
    obtain ⟨c, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
    rw [Matrix.vecMul_eq_sum, Fin.sum_univ_one, smul_dotProduct, smul_eq_mul,
      show A₁ 0 ⬝ᵥ y₀ = 0 by decide, mul_zero]
  have hy₀_notHull : y₀ ∉ A₁.generatedBy.euclideanHull := by
    intro hyH
    obtain ⟨c, hc⟩ := Matrix.mem_generatedBy_iff.mp (A₁.generatedBy.euclideanHull_le_self hyH)
    have hmul3 : (c ᵥ* A₁) 3 = 0 := by rw [Matrix.vecMul_eq_sum, Fin.sum_univ_one]; simp [A₁]
    exact one_ne_zero (by rw [← show y₀ 3 = 1 by decide, (congrFun hc 3).symm, hmul3])
  have hy₀ : y₀ ∈ dualSoDiffHullFinset A₁.generatedBy :=
    mem_dualSoDiffHullFinset.mpr ⟨hy₀_dual, by decide, hy₀_notHull⟩
  have hne₁ : Nonempty (TypedHollowMatSet (ZMod 3) 4 1 1 1) := ⟨⟨A₁, hli₁, hh₁, hχ₁⟩⟩
  have hne₂ : Nonempty (TypedHollowMatSet (ZMod 3) 4 2 2 1) :=
    ⟨⟨appendRow A₁ y₀, mem_typedHollowMatFinset.mp (appendRow_mem_typedHollowMatFinset hA₁ hy₀)⟩⟩
  have hcard : (dualSoDiffHullFinset A₁.generatedBy).card = 12 := by
    have hz := card_dualSoDiffHullFinset_cast_int
      (mem_typedHollowCodeSet.mpr ⟨finrank_generatedBy_of_li hli₁, hh₁, hχ₁⟩)
    rw [Nat.card_zmod, show quadraticChar (ZMod 3) (-1) = -1 by decide,
      Submodule.lcdNonzeroIsotropicCount_def] at hz
    norm_num at hz; exact_mod_cast hz
  exact ⟨hne₁, hne₂, hA₁, hy₀, hcard, lem_hollow_unif 4 1 1 1 (le_refl 1) hne₁ hne₂⟩

end HollowExtensionUniformity

end Papers.arxiv_2610_08664

end
