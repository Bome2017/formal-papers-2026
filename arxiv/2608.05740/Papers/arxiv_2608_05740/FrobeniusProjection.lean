module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Bansal, Jiahui Liu, "Online learning
   of quantum states under structure", arXiv:2608.05740, https://arxiv.org/abs/2608.05740.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2608_05740.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Frobenius Projection onto Density Matrices, Water-Filling, and Update Complexity

Formalizes Section 3.1 (`fact:FrobeniusProjection`, `lemma:quadOverSimplex`), Observation 1, and
Appendix B (`apd:ComplexityOGD`) of Bansal and Liu, *Online learning of quantum states under
structure* (`arXiv:2608.05740`).

## Main definitions

* `Papers.arxiv_2608_05740.probSimplex`: the probability simplex `Δ_ι ⊆ EuclideanSpace ℝ ι`.
* `Papers.arxiv_2608_05740.simplexProj`: Euclidean projection onto `probSimplex ι`.
* `Papers.arxiv_2608_05740.waterFillingThreshold`: explicit sorted-prefix water-filling
  threshold `μ` solving `∑ i, max (λ i - μ) 0 = 1`.
* `Papers.arxiv_2608_05740.posPart`: spectral positive part `P_+ = cfc (max · 0) P`.
* `Papers.arxiv_2608_05740.opSupport`: operator support `range (A.mulVecLin)`.

## Main results

* `Papers.arxiv_2608_05740.sum_max_sub_waterFillingThreshold`,
  `Papers.arxiv_2608_05740.existsUnique_waterFillingThreshold`: correctness and uniqueness of the
  water-filling threshold.
* `Papers.arxiv_2608_05740.simplexProj_eq_max_sub`: KKT formula for Euclidean simplex projection.
* `Papers.arxiv_2608_05740.stateProj_eq_spectral_simplexProj` (`lemma:quadOverSimplex`): the
  Frobenius projection of a Hermitian operator `P = ∑_i λ_i |ψ_i⟩⟨ψ_i|` onto `D(X)` is
  `∑_i z*_i |ψ_i⟩⟨ψ_i|` where `z* = Π_{Δ}(λ)` is given by `z*_i = max (λ_i - μ) 0`.
* `Papers.arxiv_2608_05740.claim_frobeniusProjection_false`: disproof of the literal support
  equality `supp(P_+) = supp(Π_{D(X)}(P))` of Claim `fact:FrobeniusProjection` in both directions
  (`tr(P_+) > 1` and `tr(P_+) < 1`), paired with sharp repairs `stateProj_commute`,
  `supportLE_stateProj_posPart_of_threshold_nonneg`,
  `supportLE_posPart_stateProj_of_threshold_nonpos`, and `opSupport_posPart_eq_stateProj_iff`.
* `Papers.arxiv_2608_05740.ogd_update_complexity_isBigO` (Observation 1 & Appendix B): for any
  matrix multiplication exponent `ω ≥ 2`, the combined diagonalization, water-filling, and linear
  update cost is `O(d^ω)`.
-/

public section

namespace Papers.arxiv_2608_05740

open Matrix Finset Cslib Cslib.Quantum
open scoped Matrix.Norms.Frobenius ComplexOrder RealInnerProductSpace

section WaterFilling

/-- The probability simplex `Δ_ι = {z ∈ ℝ^ι | ∀ i, 0 ≤ z_i ∧ ∑_i z_i = 1}` inside
`EuclideanSpace ℝ ι`. -/
@[expose] def probSimplex (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι) :=
  {z | (∀ i, 0 ≤ z.ofLp i) ∧ ∑ i, z.ofLp i = 1}

/-- The Euclidean projection onto `probSimplex ι`. -/
noncomputable def simplexProj (ι : Type*) [Fintype ι] (v : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  metricProjection (probSimplex ι) v

variable {ι : Type*} [Fintype ι]

/-- The probability simplex is nonempty whenever `ι` is nonempty. -/
theorem probSimplex_nonempty [Nonempty ι] : (probSimplex ι).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹), fun _ ↦ by positivity, ?_⟩
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [hcard]

/-- The probability simplex is convex. -/
theorem convex_probSimplex : Convex ℝ (probSimplex ι) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hxi := hx.1 i
    have hyi := hy.1 i
    change 0 ≤ a * x.ofLp i + b * y.ofLp i
    positivity
  · change ∑ i, (a * x.ofLp i + b * y.ofLp i) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2, hy.2]
    linarith

/-- The probability simplex is closed in `EuclideanSpace ℝ ι`. -/
theorem isClosed_probSimplex : IsClosed (probSimplex ι) := by
  have heq : probSimplex ι =
      (⋂ i : ι, {z : EuclideanSpace ℝ ι | 0 ≤ z.ofLp i}) ∩
        {z : EuclideanSpace ℝ ι | ∑ i, z.ofLp i = 1} := by
    ext z
    simp [probSimplex]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ ?_) ?_
  · exact isClosed_le continuous_const ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))
  · refine isClosed_eq ?_ continuous_const
    fun_prop

/-- The probability simplex is compact in `EuclideanSpace ℝ ι`. -/
theorem isCompact_probSimplex : IsCompact (probSimplex ι) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_probSimplex ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hle1 : ∀ i, z.ofLp i ≤ 1 := fun i ↦ by
    rw [← hz.2]
    exact Finset.single_le_sum (fun j _ ↦ hz.1 j) (Finset.mem_univ i)
  have hsq : ‖z‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i, ‖z.ofLp i‖ ^ 2
        = ∑ i, z.ofLp i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
          rw [Real.norm_of_nonneg (hz.1 i)]
      _ ≤ ∑ i, z.ofLp i := Finset.sum_le_sum fun i _ ↦ by nlinarith [hz.1 i, hle1 i]
      _ = 1 := hz.2
  nlinarith [norm_nonneg z]

/-- The probability simplex is complete in `EuclideanSpace ℝ ι`. -/
theorem isComplete_probSimplex : IsComplete (probSimplex ι) :=
  isCompact_probSimplex.isComplete

/-- Helper: water-filling prefix threshold `((∑_{j ≤ k} a_j) - 1) / (k + 1)` on a sorted vector. -/
private noncomputable def sortedPrefixThresh {d : ℕ} (a : Fin d → ℝ) (k : Fin d) : ℝ :=
  ((∑ j ∈ Finset.Iic k, a j) - 1) / ((k.val + 1 : ℕ) : ℝ)

/-- Active index set `{k | sortedPrefixThresh a k < a k}` in the water-filling scan. -/
private noncomputable def waterFillingActiveSet {d : ℕ} (a : Fin d → ℝ) : Finset (Fin d) :=
  @Finset.filter (Fin d) (fun k ↦ sortedPrefixThresh a k < a k) (Classical.decPred _) Finset.univ

private theorem mem_waterFillingActiveSet_iff {d : ℕ} (a : Fin d → ℝ) (k : Fin d) :
    k ∈ waterFillingActiveSet a ↔ sortedPrefixThresh a k < a k := by
  classical
  simp [waterFillingActiveSet]

private theorem zero_mem_waterFillingActiveSet {d : ℕ} (hd : 0 < d) (a : Fin d → ℝ) :
    (⟨0, hd⟩ : Fin d) ∈ waterFillingActiveSet a := by
  rw [mem_waterFillingActiveSet_iff]
  dsimp only [sortedPrefixThresh]
  have hIic : Finset.Iic (⟨0, hd⟩ : Fin d) = {⟨0, hd⟩} := by
    ext j
    simp [Fin.le_iff_val_le_val, Fin.ext_iff]
  rw [hIic, Finset.sum_singleton]
  norm_num

/-- Explicit water-filling threshold for an antitone vector `a : Fin d → ℝ` (`d > 0`). -/
private noncomputable def waterFillingSorted {d : ℕ} (hd : 0 < d) (a : Fin d → ℝ) : ℝ :=
  sortedPrefixThresh a
    ((waterFillingActiveSet a).max' ⟨⟨0, hd⟩, zero_mem_waterFillingActiveSet hd a⟩)

private theorem sum_max_sub_waterFillingSorted {d : ℕ} (hd : 0 < d) {a : Fin d → ℝ}
    (ha : Antitone a) :
    ∑ j : Fin d, max (a j - waterFillingSorted hd a) 0 = 1 := by
  classical
  set S := waterFillingActiveSet a
  have hSne : S.Nonempty := ⟨⟨0, hd⟩, zero_mem_waterFillingActiveSet hd a⟩
  set kStar := S.max' hSne
  set μ := sortedPrefixThresh a kStar
  have hkStar_mem : kStar ∈ S := Finset.max'_mem S hSne
  have hkStar_lt : μ < a kStar := (mem_waterFillingActiveSet_iff a kStar).mp hkStar_mem
  have hle_split : ∑ j : Fin d, max (a j - μ) 0 =
      (∑ j ∈ Finset.Iic kStar, max (a j - μ) 0) +
        ∑ j ∈ Finset.Ioi kStar, max (a j - μ) 0 := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [Finset.mem_Iic, Finset.mem_Ioi] at hj1 hj2
      exact not_lt.mpr hj1 hj2)]
    congr 1
    ext j
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iic, Finset.mem_Ioi, true_iff]
    exact le_or_gt j kStar
  have hpart1 : ∑ j ∈ Finset.Iic kStar, max (a j - μ) 0 = 1 := by
    have hpos : ∀ j ∈ Finset.Iic kStar, max (a j - μ) 0 = a j - μ := fun j hj ↦ by
      have hge : a kStar ≤ a j := ha (Finset.mem_Iic.mp hj)
      exact max_eq_left (by linarith)
    rw [Finset.sum_congr rfl hpos, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.Iic kStar).card = kStar.val + 1 := by
      have himg : (Finset.Iic kStar).image Fin.val = Finset.range (kStar.val + 1) := by
        ext m
        simp only [Finset.mem_image, Finset.mem_Iic, Fin.le_iff_val_le_val, Finset.mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩; omega
        · intro hm
          exact ⟨⟨m, lt_of_lt_of_le hm (Nat.succ_le_of_lt kStar.isLt)⟩,
            Nat.le_of_lt_succ hm, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
    rw [hcard]
    have hden : ((kStar.val + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    dsimp only [μ, sortedPrefixThresh]
    field_simp [hden]
    ring
  have hpart2 : ∑ j ∈ Finset.Ioi kStar, max (a j - μ) 0 = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjgt : kStar < j := Finset.mem_Ioi.mp hj
    have hk'lt : kStar.val + 1 < d := by omega
    let k' : Fin d := ⟨kStar.val + 1, hk'lt⟩
    have hk'gt : kStar < k' := by
      rw [Fin.lt_def]
      exact Nat.lt_succ_self _
    have hk'not : k' ∉ S := fun hmem ↦ not_le.mpr hk'gt (Finset.le_max' S k' hmem)
    have hk'le : a k' ≤ sortedPrefixThresh a k' :=
      not_lt.mp ((mem_waterFillingActiveSet_iff a k').not.mp hk'not)
    have hIic_succ : Finset.Iic k' = insert k' (Finset.Iic kStar) := by
      ext m
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff]
      dsimp only [k']
      omega
    have hk'notmem : k' ∉ Finset.Iic kStar := by
      simp only [Finset.mem_Iic, Fin.le_iff_val_le_val, not_le]
      exact Nat.lt_succ_self _
    have hsum_k' : ∑ m ∈ Finset.Iic k', a m = (∑ m ∈ Finset.Iic kStar, a m) + a k' := by
      rw [hIic_succ, Finset.sum_insert hk'notmem, add_comm]
    have hpos1 : (0 : ℝ) < (kStar.val + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hpos2 : (0 : ℝ) < (k'.val + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hmul : a k' * ((k'.val + 1 : ℕ) : ℝ) ≤ (∑ m ∈ Finset.Iic kStar, a m) + a k' - 1 := by
      have h := (le_div_iff₀ hpos2).mp hk'le
      rw [hsum_k'] at h
      exact h
    have hstep : a k' * ((kStar.val + 1 : ℕ) : ℝ) ≤ (∑ m ∈ Finset.Iic kStar, a m) - 1 := by
      have hval : ((k'.val + 1 : ℕ) : ℝ) = ((kStar.val + 1 : ℕ) : ℝ) + 1 := by
        dsimp only [k']
        push_cast
        ring
      rw [hval] at hmul
      linarith
    have hak'le : a k' ≤ μ := (le_div_iff₀ hpos1).mpr hstep
    have hajle : a j ≤ a k' := ha (by rw [Fin.le_iff_val_le_val]; dsimp only [k']; omega)
    exact max_eq_right (by linarith)
  rw [show waterFillingSorted hd a = μ from rfl, hle_split, hpart1, hpart2, add_zero]

/-- Explicit sorted-prefix water-filling threshold `μ` for a vector `v : ι → ℝ` on a nonempty
finite index type `ι`. -/
noncomputable def waterFillingThreshold [Nonempty ι] (v : ι → ℝ) : ℝ :=
  let e₀ := Fintype.equivFin ι
  let σ := Tuple.sort fun k : Fin (Fintype.card ι) ↦ OrderDual.toDual (v (e₀.symm k))
  waterFillingSorted Fintype.card_pos fun k ↦ v (e₀.symm (σ k))

/-- The water-filling threshold satisfies `∑ i, max (v i - μ) 0 = 1`. -/
theorem sum_max_sub_waterFillingThreshold [Nonempty ι] (v : ι → ℝ) :
    ∑ i : ι, max (v i - waterFillingThreshold v) 0 = 1 := by
  let e₀ := Fintype.equivFin ι
  let σ := Tuple.sort fun k : Fin (Fintype.card ι) ↦ OrderDual.toDual (v (e₀.symm k))
  let a : Fin (Fintype.card ι) → ℝ := fun k ↦ v (e₀.symm (σ k))
  have ha : Antitone a := fun i j hij ↦ by
    have hmono := Tuple.monotone_sort
      (fun k : Fin (Fintype.card ι) ↦ OrderDual.toDual (v (e₀.symm k))) hij
    exact OrderDual.ofDual_le_ofDual.mp hmono
  have hsum := sum_max_sub_waterFillingSorted Fintype.card_pos ha
  have hequiv : ∑ k : Fin (Fintype.card ι), max (a k - waterFillingThreshold v) 0 =
      ∑ i : ι, max (v i - waterFillingThreshold v) 0 :=
    Fintype.sum_equiv (σ.trans e₀.symm) _ _ fun _ ↦ rfl
  rw [← hequiv]
  exact hsum

/-- Uniqueness of the water-filling threshold: if two scalars `μ₁, μ₂` both satisfy
`∑ i, max (v i - μ) 0 = 1`, then `μ₁ = μ₂`. -/
theorem eq_of_sum_max_sub_eq_one {v : ι → ℝ} {μ₁ μ₂ : ℝ}
    (h₁ : ∑ i : ι, max (v i - μ₁) 0 = 1) (h₂ : ∑ i : ι, max (v i - μ₂) 0 = 1) :
    μ₁ = μ₂ := by
  have hlt_absurd : ∀ a b : ℝ, a < b →
      ∑ i : ι, max (v i - a) 0 = 1 → ∑ i : ι, max (v i - b) 0 = 1 → False := by
    intro a b hab ha hb
    have hne : ∃ i : ι, 0 < max (v i - b) 0 := by
      by_contra hall
      push Not at hall
      have hzero : ∑ i : ι, max (v i - b) 0 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (le_max_right _ _)
      linarith
    obtain ⟨i₀, hi₀⟩ := hne
    have hvi₀ : b < v i₀ := by
      by_contra hle
      have : max (v i₀ - b) 0 = 0 := max_eq_right (by linarith)
      linarith
    have hstrict : max (v i₀ - b) 0 < max (v i₀ - a) 0 := by
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      linarith
    have hle : ∀ i ∈ (Finset.univ : Finset ι), max (v i - b) 0 ≤ max (v i - a) 0 := fun i _ ↦
      max_le_max_right 0 (by linarith)
    have hsum_lt : ∑ i : ι, max (v i - b) 0 < ∑ i : ι, max (v i - a) 0 :=
      Finset.sum_lt_sum hle ⟨i₀, Finset.mem_univ i₀, hstrict⟩
    linarith
  rcases lt_trichotomy μ₁ μ₂ with hlt | rfl | hgt
  · exact (hlt_absurd μ₁ μ₂ hlt h₁ h₂).elim
  · rfl
  · exact (hlt_absurd μ₂ μ₁ hgt h₂ h₁).elim

/-- There exists a unique real threshold `μ` with `∑ i, max (v i - μ) 0 = 1`. -/
theorem existsUnique_waterFillingThreshold [Nonempty ι] (v : ι → ℝ) :
    ∃! μ : ℝ, ∑ i : ι, max (v i - μ) 0 = 1 :=
  ⟨waterFillingThreshold v, sum_max_sub_waterFillingThreshold v,
    fun _ hμ ↦ eq_of_sum_max_sub_eq_one hμ (sum_max_sub_waterFillingThreshold v)⟩

/-- KKT characterization of Euclidean projection onto the probability simplex: if
`∑ i, max (v i - μ) 0 = 1`, then `simplexProj ι v` has coordinates `max (v i - μ) 0`. -/
theorem simplexProj_eq_max_sub {v : EuclideanSpace ℝ ι} {μ : ℝ}
    (hμ : ∑ i : ι, max (v.ofLp i - μ) 0 = 1) :
    simplexProj ι v = WithLp.toLp 2 fun i ↦ max (v.ofLp i - μ) 0 := by
  let zStar : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ max (v.ofLp i - μ) 0
  have hzStar_mem : zStar ∈ probSimplex ι := ⟨fun i ↦ le_max_right _ _, hμ⟩
  rw [simplexProj, metricProjection_eq_iff isComplete_probSimplex convex_probSimplex hzStar_mem]
  intro z hz
  have hinner : ⟪v - zStar, z - zStar⟫ =
      ∑ i : ι, (v.ofLp i - zStar.ofLp i) * (z.ofLp i - zStar.ofLp i) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, PiLp.sub_apply]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hinner]
  have hterm : ∀ i : ι,
      (v.ofLp i - zStar.ofLp i) * (z.ofLp i - zStar.ofLp i) ≤ μ * (z.ofLp i - zStar.ofLp i) := by
    intro i
    dsimp only [zStar, WithLp.ofLp_toLp]
    by_cases h : μ ≤ v.ofLp i
    · rw [max_eq_left (sub_nonneg.mpr h)]
      have : v.ofLp i - (v.ofLp i - μ) = μ := by ring
      rw [this]
    · push Not at h
      rw [max_eq_right (by linarith), sub_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right h.le (hz.1 i)
  calc ∑ i : ι, (v.ofLp i - zStar.ofLp i) * (z.ofLp i - zStar.ofLp i)
      ≤ ∑ i : ι, μ * (z.ofLp i - zStar.ofLp i) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = μ * (∑ i : ι, z.ofLp i - ∑ i : ι, zStar.ofLp i) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    _ = 0 := by rw [hz.2, hzStar_mem.2, sub_self, mul_zero]

/-- Coordinate formula for `simplexProj ι v` using `waterFillingThreshold`. -/
theorem simplexProj_apply [Nonempty ι] (v : EuclideanSpace ℝ ι) (i : ι) :
    (simplexProj ι v).ofLp i = max (v.ofLp i - waterFillingThreshold v.ofLp) 0 := by
  rw [simplexProj_eq_max_sub (sum_max_sub_waterFillingThreshold v.ofLp)]

end WaterFilling

section SpectralProjection

variable {ι : Type*} [Fintype ι]

/-- Unitary matrix whose columns are the vectors of an orthonormal basis `ψ` of `ℂ^ι`. -/
private noncomputable def basisUnitary (ψ : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) :
    Matrix ι ι ℂ :=
  Matrix.of fun a i ↦ (ψ i).ofLp a

private theorem basisUnitary_mem_unitaryGroup [DecidableEq ι]
    (ψ : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) :
    basisUnitary ψ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have horth : inner ℂ (ψ i) (ψ j) = if i = j then 1 else 0 := by
    rw [orthonormal_iff_ite.mp ψ.orthonormal, eq_comm]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at horth
  simpa [basisUnitary, Matrix.conjTranspose_apply, mul_comm] using horth

private theorem basisUnitary_mul_diagonal_mul_conjTranspose [DecidableEq ι]
    (ψ : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (c : ι → ℝ) :
    basisUnitary ψ * diagonal (fun i ↦ (c i : ℂ)) * (basisUnitary ψ)ᴴ =
      ∑ i : ι, (c i : ℂ) • pureState (ψ i) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, pureState_apply, basisUnitary, Matrix.of_apply, Matrix.conjTranspose_apply]
  have hinner : ∀ x : ι,
      (∑ i : ι, (ψ i).ofLp a * if i = x then (c i : ℂ) else 0) =
        (ψ x).ofLp a * (c x : ℂ) := fun x ↦ by
    rw [Finset.sum_eq_single x]
    · simp
    · intro i _ hix; simp [hix]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Lemma `lemma:quadOverSimplex`**: For any Hermitian operator `P = ∑_i λ_i |ψ_i⟩⟨ψ_i|`
(in any orthonormal eigenbasis `ψ` of `ℂ^ι`, `ι` nonempty), the Frobenius-norm projection onto
`D(X)` is `Π_{D(X)}(P) = ∑_i z*_i |ψ_i⟩⟨ψ_i|`, where `z* = Π_{Δ}(λ)` is the Euclidean projection
of `λ` onto the probability simplex, given by `z*_i = max (λ_i - μ) 0` with
`∑_i max (λ_i - μ) 0 = 1`. -/
theorem stateProj_eq_spectral_simplexProj [Nonempty ι] {P : Matrix ι ι ℂ}
    (ψ : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (lam : ι → ℝ)
    (hP : P = ∑ i : ι, (lam i : ℂ) • pureState (ψ i)) :
    let zStar := simplexProj ι (WithLp.toLp 2 lam)
    stateProj ι P = ∑ i : ι, (zStar.ofLp i : ℂ) • pureState (ψ i) ∧
      ∃ μ : ℝ, (∑ i : ι, max (lam i - μ) 0 = 1) ∧
        ∀ i : ι, zStar.ofLp i = max (lam i - μ) 0 := by
  classical
  intro zStar
  set μ := waterFillingThreshold lam
  have hμ : ∑ i : ι, max (lam i - μ) 0 = 1 := sum_max_sub_waterFillingThreshold lam
  have hzStar : ∀ i : ι, zStar.ofLp i = max (lam i - μ) 0 := fun i ↦
    simplexProj_apply (WithLp.toLp 2 lam) i
  refine ⟨?_, μ, hμ, hzStar⟩
  set U : Matrix ι ι ℂ := basisUnitary ψ
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := basisUnitary_mem_unitaryGroup ψ
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  set Dlam : Matrix ι ι ℂ := diagonal fun i ↦ (lam i : ℂ)
  set Dz : Matrix ι ι ℂ := diagonal fun i ↦ (zStar.ofLp i : ℂ)
  set XStar : Matrix ι ι ℂ := ∑ i : ι, (zStar.ofLp i : ℂ) • pureState (ψ i)
  have hP_diag : P = U * Dlam * Uᴴ := by
    rw [hP, basisUnitary_mul_diagonal_mul_conjTranspose]
  have hX_diag : XStar = U * Dz * Uᴴ := by
    rw [basisUnitary_mul_diagonal_mul_conjTranspose]
  have hDz_dens : IsDensityMatrix Dz := by
    refine ⟨?_, ?_⟩
    · refine Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_
      rw [Complex.nonneg_iff]
      exact ⟨by simp [hzStar i], by simp⟩
    · rw [Matrix.trace_diagonal]
      have hsum : ∑ i : ι, zStar.ofLp i = 1 := by
        simp_rw [hzStar]
        exact hμ
      exact_mod_cast hsum
  have hX_dens : IsDensityMatrix XStar := by
    rw [hX_diag]
    exact hDz_dens.conj_unitary hU
  rw [stateProj_eq_iff hX_dens]
  intro Y hY
  set Y' : Matrix ι ι ℂ := Uᴴ * Y * U
  have hU'_mem : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact hU'U
  have hY'_dens : IsDensityMatrix Y' := by
    have hconj := hY.conj_unitary hU'_mem
    simpa only [Matrix.conjTranspose_conjTranspose] using hconj
  have hP_herm : P.IsHermitian := by
    rw [hP_diag]
    have hDlam_herm : Dlam.IsHermitian :=
      Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hDlam_herm.eq, Matrix.mul_assoc]
  have hdiff_herm : (P - XStar).IsHermitian := hP_herm.sub hX_dens.posSemidef.isHermitian
  have hdiff_diag : P - XStar = U * (Dlam - Dz) * Uᴴ := by
    rw [hP_diag, hX_diag, Matrix.mul_sub, Matrix.sub_mul]
  have hY_eq : Y = U * Y' * Uᴴ := by
    calc Y = 1 * Y * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (U * Uᴴ) * Y * (U * Uᴴ) := by rw [hUU]
      _ = U * Y' * Uᴴ := by simp only [Y', Matrix.mul_assoc]
  have htrace : ((P - XStar)ᴴ * (Y - XStar)).trace =
      ((Dlam - Dz) * (Y' - Dz)).trace := by
    rw [hdiff_herm.eq, hdiff_diag, hY_eq, hX_diag]
    have hsub : U * Y' * Uᴴ - U * Dz * Uᴴ = U * (Y' - Dz) * Uᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub]
    calc (U * (Dlam - Dz) * Uᴴ * (U * (Y' - Dz) * Uᴴ)).trace
        = (U * ((Dlam - Dz) * (Uᴴ * U) * (Y' - Dz)) * Uᴴ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (U * ((Dlam - Dz) * (Y' - Dz)))).trace := by
          rw [hU'U, Matrix.mul_one, Matrix.trace_mul_comm]
      _ = ((Dlam - Dz) * (Y' - Dz)).trace := by
          rw [← Matrix.mul_assoc Uᴴ U, hU'U, Matrix.one_mul]
  rw [htrace]
  have htr_re : ((Dlam - Dz) * (Y' - Dz)).trace.re =
      ∑ i : ι, (lam i - zStar.ofLp i) * ((Y' i i).re - zStar.ofLp i) := by
    have hDsub : Dlam - Dz = diagonal fun i ↦ ((lam i - zStar.ofLp i : ℝ) : ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [Dlam, Dz, hij]
    rw [hDsub, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.sub_apply, Dz,
      Matrix.diagonal_apply_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.sub_re]
  rw [htr_re]
  have hY'diag_nn : ∀ i : ι, 0 ≤ (Y' i i).re := fun i ↦ by
    have h := hY'_dens.posSemidef.diag_nonneg (i := i)
    exact (Complex.nonneg_iff.mp h).1
  have hY'tr : ∑ i : ι, (Y' i i).re = 1 := by
    have ht : Y'.trace.re = 1 := by rw [hY'_dens.trace_eq_one, Complex.one_re]
    simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using ht
  have hterm : ∀ i : ι,
      (lam i - zStar.ofLp i) * ((Y' i i).re - zStar.ofLp i) ≤
        μ * ((Y' i i).re - zStar.ofLp i) := fun i ↦ by
    rw [hzStar i]
    by_cases h : μ ≤ lam i
    · rw [max_eq_left (sub_nonneg.mpr h)]
      have : lam i - (lam i - μ) = μ := by ring
      rw [this]
    · push Not at h
      rw [max_eq_right (by linarith), sub_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right h.le (hY'diag_nn i)
  calc ∑ i : ι, (lam i - zStar.ofLp i) * ((Y' i i).re - zStar.ofLp i)
      ≤ ∑ i : ι, μ * ((Y' i i).re - zStar.ofLp i) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = μ * (∑ i : ι, (Y' i i).re - ∑ i : ι, zStar.ofLp i) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    _ = 0 := by
        have hzsum : ∑ i : ι, zStar.ofLp i = 1 := by simp_rw [hzStar]; exact hμ
        rw [hY'tr, hzsum, sub_self, mul_zero]

/-- Diagonal-unitary form of Lemma `lemma:quadOverSimplex` using Mathlib's canonical
`Matrix.IsHermitian.eigenvectorUnitary` and `Matrix.IsHermitian.eigenvalues`. -/
theorem stateProj_eq_eigenvectorUnitary_diagonal [DecidableEq ι] [Nonempty ι] {P : Matrix ι ι ℂ}
    (hP : P.IsHermitian) :
    stateProj ι P =
      (hP.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (fun i ↦ ((max (hP.eigenvalues i - waterFillingThreshold hP.eigenvalues) 0 :
          ℝ) : ℂ)) *
        (hP.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  let ψ := hP.eigenvectorBasis
  have hUeq : basisUnitary ψ = (hP.eigenvectorUnitary : Matrix ι ι ℂ) := by
    ext a i
    rfl
  have hPsum : P = ∑ i : ι, (hP.eigenvalues i : ℂ) • pureState (ψ i) := by
    rw [← basisUnitary_mul_diagonal_mul_conjTranspose, hUeq]
    exact hP.spectral_theorem
  have hspec := (stateProj_eq_spectral_simplexProj ψ hP.eigenvalues hPsum).1
  rw [hspec, ← basisUnitary_mul_diagonal_mul_conjTranspose, hUeq]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, simplexProj_apply]
  · simp [hij]

/-- Diagonal specialization: the Frobenius projection of a real diagonal matrix is diagonal
with water-filled entries. -/
theorem stateProj_diagonal [DecidableEq ι] [Nonempty ι] (d : ι → ℝ) :
    stateProj ι (diagonal fun i ↦ (d i : ℂ)) =
      diagonal fun i ↦ ((max (d i - waterFillingThreshold d) 0 : ℝ) : ℂ) := by
  let ψ : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) := EuclideanSpace.basisFun ι ℂ
  have hU : basisUnitary ψ = 1 := by
    ext a i
    simp [basisUnitary, ψ, EuclideanSpace.basisFun_apply, Matrix.one_apply]
  have hPsum : diagonal (fun i ↦ (d i : ℂ)) = ∑ i : ι, (d i : ℂ) • pureState (ψ i) := by
    rw [← basisUnitary_mul_diagonal_mul_conjTranspose, hU, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one]
  have hspec := (stateProj_eq_spectral_simplexProj ψ d hPsum).1
  rw [hspec, ← basisUnitary_mul_diagonal_mul_conjTranspose, hU, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, simplexProj_apply]
  · simp [hij]

end SpectralProjection

section ClaimFrobeniusProjection

variable {ι : Type*} [Fintype ι]

/-- The spectral positive part `P_+ = cfc (fun x : ℝ ↦ max x 0) P` of a Hermitian operator `P`. -/
noncomputable def posPart [DecidableEq ι] (P : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ ↦ max x 0) P

/-- The operator support (column space / image of `mulVecLin`), which for Hermitian matrices
equals the orthogonal complement of the kernel. -/
def opSupport (A : Matrix ι ι ℂ) : Submodule ℂ (ι → ℂ) :=
  LinearMap.range A.mulVecLin

/-- Spectral diagonalization of `posPart P` for a Hermitian matrix `P`. -/
theorem posPart_eq_eigenvectorUnitary_diagonal [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : P.IsHermitian) :
    posPart P =
      (hP.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (fun i ↦ ((max (hP.eigenvalues i) 0 : ℝ) : ℂ)) *
        (hP.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  rw [posPart, hP.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

/-- For a real diagonal matrix, `posPart` replaces each diagonal entry `d i` by `max (d i) 0`. -/
theorem posPart_diagonal [DecidableEq ι] (d : ι → ℝ) :
    posPart (diagonal fun i ↦ (d i : ℂ)) = diagonal fun i ↦ ((max (d i) 0 : ℝ) : ℂ) := by
  let D : Matrix ι ι ℂ := diagonal fun i ↦ (d i : ℂ)
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  rw [show posPart (diagonal fun i ↦ (d i : ℂ)) = posPart D from rfl,
    posPart_eq_eigenvectorUnitary_diagonal hD]
  let U : Matrix ι ι ℂ := hD.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := Unitary.coe_star_mul_self hD.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hD.eigenvectorUnitary
  have hDspec : D = U * diagonal (fun i ↦ (hD.eigenvalues i : ℂ)) * Uᴴ := hD.spectral_theorem
  have hDU : D * U = U * diagonal fun i ↦ (hD.eigenvalues i : ℂ) := by
    calc D * U = (U * diagonal (fun i ↦ (hD.eigenvalues i : ℂ)) * Uᴴ) * U := by
          rw [← hDspec]
      _ = U * diagonal (fun i ↦ (hD.eigenvalues i : ℂ)) * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i ↦ (hD.eigenvalues i : ℂ)) := by rw [hU'U, Matrix.mul_one]
  have hterm : ∀ a j : ι,
      U a j * ((max (hD.eigenvalues j) 0 : ℝ) : ℂ) = ((max (d a) 0 : ℝ) : ℂ) * U a j := by
    intro a j
    by_cases hUaj : U a j = 0
    · simp [hUaj]
    · have hentry := congrFun (congrFun hDU a) j
      simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal] at hentry
      have heqC : (d a : ℂ) = (hD.eigenvalues j : ℂ) :=
        mul_right_cancel₀ hUaj (by simpa [mul_comm] using hentry)
      have heqR : d a = hD.eigenvalues j := Complex.ofReal_injective heqC
      rw [heqR, mul_comm]
  ext a b
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hmul : ∑ j : ι, U a j * (diagonal (fun i ↦ ((max (hD.eigenvalues i) 0 : ℝ) : ℂ)) * Uᴴ) j b =
      ((max (d a) 0 : ℝ) : ℂ) * (U * Uᴴ) a b := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.diagonal_mul, ← mul_assoc, hterm a j, mul_assoc]
  rw [hmul, hUU', Matrix.one_apply, Matrix.diagonal_apply]
  by_cases hab : a = b <;> simp [hab]

/-- **Sharp repair 1 for Claim `fact:FrobeniusProjection`**: the Frobenius projection
`Π_{D(X)}(P)` of any Hermitian operator `P` commutes with `P`. -/
theorem stateProj_commute [Nonempty ι] {P : Matrix ι ι ℂ} (hP : P.IsHermitian) :
    Commute P (stateProj ι P) := by
  classical
  rw [Commute, SemiconjBy, stateProj_eq_eigenvectorUnitary_diagonal hP]
  let U : Matrix ι ι ℂ := hP.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := Unitary.coe_star_mul_self hP.eigenvectorUnitary
  let D1 : Matrix ι ι ℂ := diagonal fun i ↦ (hP.eigenvalues i : ℂ)
  let D2 : Matrix ι ι ℂ :=
    diagonal fun i ↦ ((max (hP.eigenvalues i - waterFillingThreshold hP.eigenvalues) 0 : ℝ) : ℂ)
  have hspec : P = U * D1 * Uᴴ := hP.spectral_theorem
  change P * (U * D2 * Uᴴ) = (U * D2 * Uᴴ) * P
  rw [hspec]
  have hl : (U * D1 * Uᴴ) * (U * D2 * Uᴴ) = U * (D1 * D2) * Uᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU'U, Matrix.one_mul]
  have hr : (U * D2 * Uᴴ) * (U * D1 * Uᴴ) = U * (D2 * D1) * Uᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU'U, Matrix.one_mul]
  rw [hl, hr]
  congr 2
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_comm]
  · simp [hij]

private theorem supportLE_conj_diagonal_iff [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (a b : ι → ℝ) :
    SupportLE (U * diagonal (fun i ↦ (a i : ℂ)) * Uᴴ)
      (U * diagonal (fun i ↦ (b i : ℂ)) * Uᴴ) ↔
      ∀ i : ι, b i = 0 → a i = 0 := by
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  let Da : Matrix ι ι ℂ := diagonal fun i ↦ (a i : ℂ)
  let Db : Matrix ι ι ℂ := diagonal fun i ↦ (b i : ℂ)
  constructor
  · intro h i hbi
    have hker : (U * Db * Uᴴ) *ᵥ (U *ᵥ Pi.single i 1) = 0 := by
      have hprod : (U * Db * Uᴴ) * U = U * Db := by
        rw [Matrix.mul_assoc (U * Db), hU'U, Matrix.mul_one]
      rw [Matrix.mulVec_mulVec, hprod, ← Matrix.mulVec_mulVec]
      have hdiag : Db *ᵥ Pi.single i 1 = 0 := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [Db, hbi]
        · simp [Db, hji]
      rw [hdiag, Matrix.mulVec_zero]
    have hzero := h (U *ᵥ Pi.single i 1) hker
    have hprodA : Uᴴ * (U * Da * Uᴴ) * U = Da := by
      calc Uᴴ * (U * Da * Uᴴ) * U
          = (Uᴴ * U) * Da * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = Da := by rw [hU'U, Matrix.one_mul, Matrix.mul_one]
    have hzero' : Uᴴ *ᵥ ((U * Da * Uᴴ) *ᵥ (U *ᵥ Pi.single i 1)) = 0 := by
      rw [hzero, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hprodA] at hzero'
    have hi := congrFun hzero' i
    simp only [Da, Matrix.mulVec_diagonal, Pi.single_eq_same, mul_one, Pi.zero_apply,
      Complex.ofReal_eq_zero] at hi
    exact hi
  · intro himp v hv
    set w := Uᴴ *ᵥ v
    have hDw : Db *ᵥ w = 0 := by
      have h1 : Uᴴ *ᵥ ((U * Db * Uᴴ) *ᵥ v) = 0 := by rw [hv, Matrix.mulVec_zero]
      have hprod : Uᴴ * (U * Db * Uᴴ) = Db * Uᴴ := by
        rw [Matrix.mul_assoc U Db, ← Matrix.mul_assoc Uᴴ U, hU'U, Matrix.one_mul]
      rw [Matrix.mulVec_mulVec, hprod, ← Matrix.mulVec_mulVec] at h1
      exact h1
    have hAw : Da *ᵥ w = 0 := by
      ext i
      have hbi := congrFun hDw i
      simp only [Db, Da, Matrix.mulVec_diagonal, Pi.zero_apply, mul_eq_zero,
        Complex.ofReal_eq_zero] at hbi ⊢
      rcases hbi with hbi0 | hwi0
      · exact Or.inl (himp i hbi0)
      · exact Or.inr hwi0
    rw [Matrix.mul_assoc U Da, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change U *ᵥ (Da *ᵥ w) = 0
    rw [hAw, Matrix.mulVec_zero]

/-- **Sharp repair 2 for Claim `fact:FrobeniusProjection`**: when the water-filling threshold is
nonnegative (equivalently `tr(P_+) ≥ 1`), `supp(Π_{D(X)}(P)) ⊆ supp(P_+)`. -/
theorem supportLE_stateProj_posPart_of_threshold_nonneg [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (hμ : 0 ≤ waterFillingThreshold hP.eigenvalues) :
    SupportLE (stateProj ι P) (posPart P) := by
  rw [stateProj_eq_eigenvectorUnitary_diagonal hP, posPart_eq_eigenvectorUnitary_diagonal hP,
    supportLE_conj_diagonal_iff _ hP.eigenvectorUnitary.2]
  intro i hi
  have hle : hP.eigenvalues i ≤ 0 := by
    by_contra hgt
    push Not at hgt
    rw [max_eq_left hgt.le] at hi
    linarith
  exact max_eq_right (by linarith)

/-- **Sharp repair 3 for Claim `fact:FrobeniusProjection`**: when the water-filling threshold is
nonpositive (equivalently `tr(P_+) ≤ 1`), `supp(P_+) ⊆ supp(Π_{D(X)}(P))`. -/
theorem supportLE_posPart_stateProj_of_threshold_nonpos [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (hμ : waterFillingThreshold hP.eigenvalues ≤ 0) :
    SupportLE (posPart P) (stateProj ι P) := by
  rw [stateProj_eq_eigenvectorUnitary_diagonal hP, posPart_eq_eigenvectorUnitary_diagonal hP,
    supportLE_conj_diagonal_iff _ hP.eigenvectorUnitary.2]
  intro i hi
  have hle : hP.eigenvalues i ≤ waterFillingThreshold hP.eigenvalues := by
    by_contra hgt
    push Not at hgt
    rw [max_eq_left (by linarith)] at hi
    linarith
  exact max_eq_right (by linarith)

private theorem opSupport_conj_diagonal_eq_iff [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (a b : ι → ℝ) :
    opSupport (U * diagonal (fun i ↦ (a i : ℂ)) * Uᴴ) =
      opSupport (U * diagonal (fun i ↦ (b i : ℂ)) * Uᴴ) ↔
      ∀ i : ι, (a i ≠ 0 ↔ b i ≠ 0) := by
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hmem (c : ι → ℝ) (v : ι → ℂ) :
      v ∈ opSupport (U * diagonal (fun i ↦ (c i : ℂ)) * Uᴴ) ↔
        ∀ i : ι, c i = 0 → (Uᴴ *ᵥ v) i = 0 := by
    let Dc : Matrix ι ι ℂ := diagonal fun i ↦ (c i : ℂ)
    constructor
    · rintro ⟨x, rfl⟩ i hci
      have hprod : Uᴴ * (U * Dc * Uᴴ) = Dc * Uᴴ := by
        rw [Matrix.mul_assoc U Dc, ← Matrix.mul_assoc Uᴴ U, hU'U, Matrix.one_mul]
      change (Uᴴ *ᵥ ((U * Dc * Uᴴ) *ᵥ x)) i = 0
      rw [Matrix.mulVec_mulVec, hprod, ← Matrix.mulVec_mulVec,
        show Dc = diagonal (fun j ↦ (c j : ℂ)) from rfl, Matrix.mulVec_diagonal, hci,
        Complex.ofReal_zero, zero_mul]
    · intro h
      refine ⟨U *ᵥ (fun i ↦ if c i = 0 then 0 else ((c i : ℝ)⁻¹ : ℂ) * (Uᴴ *ᵥ v) i), ?_⟩
      change (U * Dc * Uᴴ) *ᵥ (U *ᵥ _) = v
      have hprod : (U * Dc * Uᴴ) * U = U * Dc := by
        rw [Matrix.mul_assoc (U * Dc), hU'U, Matrix.mul_one]
      rw [Matrix.mulVec_mulVec, hprod, ← Matrix.mulVec_mulVec]
      have hdiag : Dc *ᵥ
          (fun i ↦ if c i = 0 then 0 else ((c i : ℝ)⁻¹ : ℂ) * (Uᴴ *ᵥ v) i) = Uᴴ *ᵥ v := by
        ext i
        rw [show Dc = diagonal (fun j ↦ (c j : ℂ)) from rfl, Matrix.mulVec_diagonal]
        by_cases hci : c i = 0
        · simp [hci, h i hci]
        · simp only [hci, ↓reduceIte, ← mul_assoc]
          rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hci), one_mul]
      rw [hdiag, Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec]
  constructor
  · intro heq i
    constructor
    · intro hai hbi
      have hvec : U *ᵥ Pi.single i 1 ∈
          opSupport (U * diagonal (fun j ↦ (a j : ℂ)) * Uᴴ) := by
        rw [hmem]
        intro j hja
        rw [Matrix.mulVec_mulVec, hU'U, Matrix.one_mulVec, Pi.single_apply]
        have hji : j ≠ i := fun h ↦ hai (h ▸ hja)
        simp [hji]
      rw [heq, hmem] at hvec
      have h1 := hvec i hbi
      rw [Matrix.mulVec_mulVec, hU'U, Matrix.one_mulVec, Pi.single_eq_same] at h1
      exact one_ne_zero h1
    · intro hbi hai
      have hvec : U *ᵥ Pi.single i 1 ∈
          opSupport (U * diagonal (fun j ↦ (b j : ℂ)) * Uᴴ) := by
        rw [hmem]
        intro j hjb
        rw [Matrix.mulVec_mulVec, hU'U, Matrix.one_mulVec, Pi.single_apply]
        have hji : j ≠ i := fun h ↦ hbi (h ▸ hjb)
        simp [hji]
      rw [← heq, hmem] at hvec
      have h1 := hvec i hai
      rw [Matrix.mulVec_mulVec, hU'U, Matrix.one_mulVec, Pi.single_eq_same] at h1
      exact one_ne_zero h1
  · intro hiff
    ext v
    rw [hmem, hmem]
    constructor <;> intro hv i hi
    · exact hv i (by_contra fun h ↦ ((hiff i).mp h) hi)
    · exact hv i (by_contra fun h ↦ ((hiff i).mpr h) hi)

/-- **Exact support-equality criterion (sharp repair 4 for Claim `fact:FrobeniusProjection`)**:
`supp(P_+) = supp(Π_{D(X)}(P))` holds iff an eigenvalue is strictly positive precisely when it
strictly exceeds the water-filling threshold `μ`. -/
theorem opSupport_posPart_eq_stateProj_iff [DecidableEq ι] [Nonempty ι] {P : Matrix ι ι ℂ}
    (hP : P.IsHermitian) :
    opSupport (posPart P) = opSupport (stateProj ι P) ↔
      ∀ i : ι, (0 < hP.eigenvalues i ↔
        waterFillingThreshold hP.eigenvalues < hP.eigenvalues i) := by
  rw [posPart_eq_eigenvectorUnitary_diagonal hP, stateProj_eq_eigenvectorUnitary_diagonal hP,
    opSupport_conj_diagonal_eq_iff _ hP.eigenvectorUnitary.2]
  refine forall_congr' fun i ↦ ?_
  have h1 : max (hP.eigenvalues i) 0 ≠ 0 ↔ 0 < hP.eigenvalues i := by
    constructor
    · intro h
      by_contra hle
      push Not at hle
      exact h (max_eq_right hle)
    · intro h
      rw [max_eq_left h.le]
      exact h.ne'
  have h2 : max (hP.eigenvalues i - waterFillingThreshold hP.eigenvalues) 0 ≠ 0 ↔
      waterFillingThreshold hP.eigenvalues < hP.eigenvalues i := by
    constructor
    · intro h
      by_contra hle
      push Not at hle
      exact h (max_eq_right (by linarith))
    · intro h
      rw [max_eq_left (by linarith)]
      linarith
  rw [h1, h2]

/-- **Counterexample 1 to Claim `fact:FrobeniusProjection` (`tr(P_+) > 1`, strict shrinkage)**:
For the positive definite single-qubit Hermitian operator `P = diag(3, 1)`, `P_+ = P` has full
support `ℂ^2`, whereas `Π_{D(ℂ^2)}(P) = diag(1, 0)` has rank-1 support. -/
theorem counterexample_frobeniusProjection_shrink :
    let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 1
    let P : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ (d i : ℂ)
    P.IsHermitian ∧
      stateProj (Fin 2) P = diagonal (fun i ↦ (((if i = 0 then (1 : ℝ) else 0) : ℝ) : ℂ)) ∧
      opSupport (posPart P) ≠ opSupport (stateProj (Fin 2) P) := by
  intro d P
  have hP_herm : P.IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  have hμ : waterFillingThreshold d = 2 := by
    refine eq_of_sum_max_sub_eq_one (sum_max_sub_waterFillingThreshold d) ?_
    rw [Fin.sum_univ_two]
    norm_num [d]
  have hproj : stateProj (Fin 2) P =
      diagonal fun i ↦ (((if i = 0 then (1 : ℝ) else 0) : ℝ) : ℂ) := by
    rw [show P = diagonal fun i ↦ (d i : ℂ) from rfl, stateProj_diagonal d, hμ]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [d]
  have hpos : posPart P = P := by
    rw [show P = diagonal fun i ↦ (d i : ℂ) from rfl, posPart_diagonal d]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [d]
  refine ⟨hP_herm, hproj, fun heq ↦ ?_⟩
  have hmem : (Pi.single 1 1 : Fin 2 → ℂ) ∈ opSupport (posPart P) := by
    rw [hpos]
    refine ⟨Pi.single 1 1, ?_⟩
    ext i
    fin_cases i <;> simp [P, d, Matrix.mulVec_diagonal]
  rw [heq, hproj] at hmem
  rcases hmem with ⟨x, hx⟩
  have h1 := congrFun hx 1
  simp [Matrix.mulVec_diagonal] at h1

/-- **Counterexample 2 to Claim `fact:FrobeniusProjection` (`tr(P_+) < 1`, strict expansion)**:
For the single-qubit Hermitian operator `P = diag(1/2, 0)`, `P_+ = diag(1/2, 0)` has rank-1
support, whereas `Π_{D(ℂ^2)}(P) = diag(3/4, 1/4)` has full support `ℂ^2`. -/
theorem counterexample_frobeniusProjection_expand :
    let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 0
    let P : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun i ↦ (d i : ℂ)
    P.IsHermitian ∧
      stateProj (Fin 2) P =
        diagonal (fun i ↦ (((if i = 0 then (3 / 4 : ℝ) else 1 / 4) : ℝ) : ℂ)) ∧
      opSupport (posPart P) ≠ opSupport (stateProj (Fin 2) P) := by
  intro d P
  have hP_herm : P.IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  have hμ : waterFillingThreshold d = -(1 / 4 : ℝ) := by
    refine eq_of_sum_max_sub_eq_one (sum_max_sub_waterFillingThreshold d) ?_
    rw [Fin.sum_univ_two]
    norm_num [d]
  have hproj : stateProj (Fin 2) P =
      diagonal fun i ↦ (((if i = 0 then (3 / 4 : ℝ) else 1 / 4) : ℝ) : ℂ) := by
    rw [show P = diagonal fun i ↦ (d i : ℂ) from rfl, stateProj_diagonal d, hμ]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [d]
  have hpos : posPart P = P := by
    rw [show P = diagonal fun i ↦ (d i : ℂ) from rfl, posPart_diagonal d]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [d]
  refine ⟨hP_herm, hproj, fun heq ↦ ?_⟩
  have hmem : (Pi.single 1 1 : Fin 2 → ℂ) ∈ opSupport (stateProj (Fin 2) P) := by
    rw [hproj]
    refine ⟨Pi.single 1 4, ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec_diagonal]
  rw [← heq, hpos] at hmem
  rcases hmem with ⟨x, hx⟩
  have h1 := congrFun hx 1
  simp [P, d, Matrix.mulVec_diagonal] at h1

/-- **Disproof of literal Claim `fact:FrobeniusProjection`**: it is false that
`supp(P_+) = supp(Π_{D(X)}(P))` holds for every Hermitian operator `P ∈ Herm(ℂ^2)`. -/
theorem claim_frobeniusProjection_false :
    ¬ ∀ P : Matrix (Fin 2) (Fin 2) ℂ, P.IsHermitian →
      opSupport (posPart P) = opSupport (stateProj (Fin 2) P) := by
  intro hall
  obtain ⟨hP, _, hne⟩ := counterexample_frobeniusProjection_shrink
  exact hne (hall _ hP)

end ClaimFrobeniusProjection

section ComplexityObservation

/-- **Observation 1 & Appendix B (`apd:ComplexityOGD`)**: For any matrix multiplication exponent
`ω ≥ 2` (in particular `2 ≤ ω ≤ 2.37`) and nonnegative per-stage cost coefficients `c_diag`
(diagonalization & reconstruction `O(d^ω)`), `c_wf` (water-filling `O(d log d)`), and `c_lin`
(matrix gradient formation & subtraction `O(d^2)`), the total classical complexity of one
Projected OGD update on `d × d` matrices is `O(d^ω)`. -/
theorem ogd_update_complexity_isBigO {ω c_diag c_wf c_lin : ℝ}
    (hω : 2 ≤ ω) (hdiag : 0 ≤ c_diag) (hwf : 0 ≤ c_wf) (hlin : 0 ≤ c_lin) :
    Asymptotics.IsBigO Filter.atTop
      (fun d : ℕ ↦ c_diag * (d : ℝ) ^ ω + c_wf * ((d : ℝ) * Real.log (d : ℝ)) +
        c_lin * (d : ℝ) ^ (2 : ℝ))
      (fun d : ℕ ↦ (d : ℝ) ^ ω) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨c_diag + c_wf + c_lin, Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd_ge1
  have hlog_le : Real.log (d : ℝ) ≤ (d : ℝ) :=
    (Real.log_le_sub_one_of_pos hd_pos).trans (by linarith)
  have hd2_le : (d : ℝ) ^ (2 : ℝ) ≤ (d : ℝ) ^ ω := Real.rpow_le_rpow_of_exponent_le hd_ge1 hω
  have hdlog_le : (d : ℝ) * Real.log (d : ℝ) ≤ (d : ℝ) ^ ω := by
    calc (d : ℝ) * Real.log (d : ℝ)
        ≤ (d : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_left hlog_le hd_pos.le
      _ = (d : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
      _ ≤ (d : ℝ) ^ ω := hd2_le
  have hpow_nn : 0 ≤ (d : ℝ) ^ ω := Real.rpow_nonneg hd_pos.le ω
  have h2_nn : 0 ≤ (d : ℝ) ^ (2 : ℝ) := Real.rpow_nonneg hd_pos.le 2
  have hlhs_nn : 0 ≤ c_diag * (d : ℝ) ^ ω + c_wf * ((d : ℝ) * Real.log (d : ℝ)) +
      c_lin * (d : ℝ) ^ (2 : ℝ) := by positivity
  rw [Real.norm_of_nonneg hlhs_nn, Real.norm_of_nonneg hpow_nn]
  have h1 : c_wf * ((d : ℝ) * Real.log (d : ℝ)) ≤ c_wf * (d : ℝ) ^ ω :=
    mul_le_mul_of_nonneg_left hdlog_le hwf
  have h2 : c_lin * (d : ℝ) ^ (2 : ℝ) ≤ c_lin * (d : ℝ) ^ ω :=
    mul_le_mul_of_nonneg_left hd2_le hlin
  linarith

end ComplexityObservation

end Papers.arxiv_2608_05740
