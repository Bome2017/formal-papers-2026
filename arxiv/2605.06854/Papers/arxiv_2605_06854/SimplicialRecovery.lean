module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Simplicial
   Regularizability of the Pseudo-Moment Cone and Carathéodory-Type Atomic Decomposition of
   Moment Matrices", arXiv:2605.06854, https://arxiv.org/abs/2605.06854. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06854.RankOneAtoms
public import Papers.arxiv_2605_06854.RayDecomposition

/-!
# Simplicial Recovery, Exact Peeling, Homogenization Equivariance, and Corollary 1

This module formalizes Lemma 11 (`\label{lem:ray:simplicial-hit}`), exact simplicial step-size
and single-atom peeling (`sections/raydecomp.tex`), monomial norm and planted-atom trace
identities, isometric homogenization equivariance of Algorithm 1, and Corollary 1
(`\label{cor:ray:recover}`, spectral weight and atom recovery) of Kang and Yang
(`arXiv:2605.06854v1`, Section 5.2) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.06854».trace_pos_of_linearIndependent_psd`,
  `Papers.«arxiv-2605.06854».traceOneSlice_hull_eq_convexHull`,
  `Papers.«arxiv-2605.06854».extremePoints_traceOneSlice_hull_eq_range`,
  `Papers.«arxiv-2605.06854».ae_simplicialCone_argmin_eq_singleton`,
  `Papers.«arxiv-2605.06854».ae_rayDecompMinimizerSet_simplicial_eq_singleton`,
  `Papers.«arxiv-2605.06854».ae_simplicialCone_argmin_eq_singleton_fin`:
  simplicial trace-one slice geometry and Lemma 11 (`\label{lem:ray:simplicial-hit}`).
- `Papers.«arxiv-2605.06854».simplicialStepSet_eq_Icc`,
  `Papers.«arxiv-2605.06854».rayDecompStepSize_simplicial_peel`,
  `Papers.«arxiv-2605.06854».sum_smul_ne_zero_of_pos_of_linearIndependent`:
  exact step size and single-atom peeling for simplicial minimal faces.
- `Papers.«arxiv-2605.06854».norm_sq_inhomogMonomialVecLp_pos`,
  `Papers.«arxiv-2605.06854».norm_sq_homogMonomialVecLp_prependOne`,
  `Papers.«arxiv-2605.06854».trace_outerSelf_eq_norm_sq`,
  `Papers.«arxiv-2605.06854».trace_plantedAtomMatrix`,
  `Papers.«arxiv-2605.06854».homogenizeSymmMatrixIsometry`,
  `Papers.«arxiv-2605.06854».measurePreserving_homogenizeSymmMatrixEquiv`,
  `Papers.«arxiv-2605.06854».rayDecomp_homogenizeSymmMatrixEquiv_of_unique`,
  `Papers.«arxiv-2605.06854».rayDecompState_homogenizeSymmMatrixEquiv`,
  `Papers.«arxiv-2605.06854».rayDecompRay_homogenizeSymmMatrixEquiv`,
  `Papers.«arxiv-2605.06854».rayDecompWeight_homogenizeSymmMatrixEquiv`,
  `Papers.«arxiv-2605.06854».rayDecompLength_homogenizeSymmMatrixEquiv`:
  monomial norm identities, atom trace identities, and homogenization equivariance of Algorithm 1.
- `Papers.«arxiv-2605.06854».recover_weights_and_atoms_from_rayDecomp`,
  `Papers.«arxiv-2605.06854».recoverUnitEigenvector`,
  `Papers.«arxiv-2605.06854».recoverWeightSq`, `Papers.«arxiv-2605.06854».recoverAtom`,
  `Papers.«arxiv-2605.06854».recoverWeightSq_eq`, `Papers.«arxiv-2605.06854».recoverAtom_eq`:
  Corollary 1 (`\label{cor:ray:recover}`) spectral recovery of weights and atoms.

## Source correspondence

- `sections/raydecomp.tex`: `\label{lem:ray:simplicial-hit}`, inductive peeling step in
  `\label{thm:ray:atomic-decomp}`, and `\label{cor:ray:recover}`.

-/

@[expose] public section

namespace Papers.arxiv_2605_06854

open MeasureTheory
open scoped Matrix Topology

/-! ### Section A: Simplicial trace-one slice and Lemma 11 (`\label{lem:ray:simplicial-hit}`) -/

section SimplicialTraceOneSlice

private lemma mem_hull_range_iff_exists_nonneg_sum {ι κ : Type*} [Fintype κ]
    {H : κ → Matrix.SymmFrobenius ι} {Y : Matrix.SymmFrobenius ι} :
    Y ∈ PointedCone.hull ℝ (Set.range H) ↔
      ∃ c : κ → ℝ, (∀ i, 0 ≤ c i) ∧ Y = ∑ i, c i • H i := by
  rw [← Set.image_univ, PointedCone.mem_hull_image_iff_linearCombination]
  constructor
  · rintro ⟨c, -, hc0, rfl⟩
    refine ⟨fun i ↦ c i, hc0, ?_⟩
    rw [Finsupp.linearCombination_apply]
    exact Finsupp.sum_fintype c (fun i a ↦ a • H i) (fun _ ↦ zero_smul ℝ _)
  · rintro ⟨c, hc0, rfl⟩
    refine ⟨Finsupp.equivFunOnFinite.symm c, ?_, hc0, ?_⟩
    · rw [Finsupp.supported_univ]; exact Submodule.mem_top
    · rw [Finsupp.linearCombination_apply]
      exact Finsupp.sum_fintype (Finsupp.equivFunOnFinite.symm c)
        (fun i a ↦ a • H i) (fun _ ↦ zero_smul ℝ _)

private lemma mem_convexHull_range_iff_exists_sum {E κ : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype κ] {v : κ → E} {Y : E} :
    Y ∈ convexHull ℝ (Set.range v) ↔
      ∃ μ : κ → ℝ, (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧ Y = ∑ i, μ i • v i := by
  classical
  rw [convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s, w, hw0, hw1, rfl⟩
    let μ : κ → ℝ := fun i ↦ if i ∈ s then w i else 0
    refine ⟨μ, fun i ↦ by dsimp only [μ]; split_ifs with hi <;> [exact hw0 i hi; exact le_rfl],
      ?_, ?_⟩
    · simp only [μ, Finset.sum_ite_mem, Finset.univ_inter, hw1]
    · rw [affineCombination_eq_centerMass hw1, s.centerMass_eq_of_sum_1 v hw1]
      symm
      calc ∑ i : κ, μ i • v i
          = ∑ i : κ, if i ∈ s then w i • v i else 0 :=
              Finset.sum_congr rfl fun i _ ↦ by dsimp only [μ]; split_ifs <;> simp
        _ = ∑ i ∈ s, w i • v i := by simp only [Finset.sum_ite_mem, Finset.univ_inter]
  · rintro ⟨μ, hμ0, hμ1, rfl⟩
    refine ⟨Finset.univ, μ, fun i _ ↦ hμ0 i, hμ1, ?_⟩
    rw [affineCombination_eq_centerMass hμ1, Finset.univ.centerMass_eq_of_sum_1 v hμ1]

private lemma sum_smul_eq_iff_of_linearIndependent {E κ : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype κ] {v : κ → E} (hv : LinearIndependent ℝ v) {c d : κ → ℝ} :
    (∑ i, c i • v i = ∑ i, d i • v i) ↔ c = d := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hlc : Finsupp.linearCombination ℝ v (Finsupp.equivFunOnFinite.symm c) =
      Finsupp.linearCombination ℝ v (Finsupp.equivFunOnFinite.symm d) := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype (Finsupp.equivFunOnFinite.symm c) (fun i a ↦ a • v i)
        (fun _ ↦ zero_smul ℝ _),
      Finsupp.sum_fintype (Finsupp.equivFunOnFinite.symm d) (fun i a ↦ a • v i)
        (fun _ ↦ zero_smul ℝ _)]
    exact h
  have hfun := hv.finsuppLinearCombination_injective hlc
  funext i
  exact DFunLike.congr_fun hfun i

/-- Every member of a linearly independent family of positive semidefinite symmetric matrices has
strictly positive trace. -/
theorem trace_pos_of_linearIndependent_psd {ι κ : Type*} [Fintype ι]
    {H : κ → Matrix.SymmFrobenius ι} (hli : LinearIndependent ℝ H)
    (hpsd : ∀ i, H i ∈ ProperCone.psdCone ι) (i : κ) :
    0 < (H i).toMatrix.trace :=
  trace_pos_of_posSemidef_ne_zero (ProperCone.mem_psdCone_iff.mp (hpsd i)) (hli.ne_zero i)

/-- The trace-one slice of the conic hull of a linearly independent finite family of PSD matrices
equals the convex hull of their trace-normalized generators `H_i / tr(H_i)`. -/
theorem traceOneSlice_hull_eq_convexHull {ι κ : Type*} [Fintype ι] [Finite κ]
    {H : κ → Matrix.SymmFrobenius ι} (hli : LinearIndependent ℝ H)
    (hpsd : ∀ i, H i ∈ ProperCone.psdCone ι) :
    traceOneSlice (PointedCone.hull ℝ (Set.range H)) =
      convexHull ℝ (Set.range fun i ↦ ((H i).toMatrix.trace)⁻¹ • H i) := by
  let _ := Fintype.ofFinite κ
  have htr : ∀ i, 0 < (H i).toMatrix.trace := trace_pos_of_linearIndependent_psd hli hpsd
  ext Y
  rw [mem_traceOneSlice_iff, mem_hull_range_iff_exists_nonneg_sum,
    mem_convexHull_range_iff_exists_sum]
  constructor
  · rintro ⟨⟨c, hc0, rfl⟩, htrY⟩
    refine ⟨fun i ↦ c i * (H i).toMatrix.trace, fun i ↦ mul_nonneg (hc0 i) (htr i).le, ?_, ?_⟩
    · rw [map_sum, Matrix.trace_sum] at htrY
      simpa only [map_smul, Matrix.trace_smul, smul_eq_mul] using htrY
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, mul_inv_cancel_right₀ (htr i).ne']
  · rintro ⟨μ, hμ0, hμ1, rfl⟩
    refine ⟨⟨fun i ↦ μ i * ((H i).toMatrix.trace)⁻¹,
      fun i ↦ mul_nonneg (hμ0 i) (inv_nonneg.mpr (htr i).le),
      Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]⟩, ?_⟩
    rw [map_sum, Matrix.trace_sum]
    calc ∑ i : κ, (μ i • ((H i).toMatrix.trace)⁻¹ • H i).toMatrix.trace
        = ∑ i : κ, μ i := Finset.sum_congr rfl fun i _ ↦ by
            rw [map_smul, map_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
              inv_mul_cancel₀ (htr i).ne', mul_one]
      _ = 1 := hμ1

/-- The extreme points of the trace-one slice of `PointedCone.hull ℝ (Set.range H)` for a linearly
independent finite PSD family `H` are precisely the trace-normalized generators `H_i / tr(H_i)`. -/
theorem extremePoints_traceOneSlice_hull_eq_range {ι κ : Type*} [Fintype ι] [Finite κ]
    {H : κ → Matrix.SymmFrobenius ι} (hli : LinearIndependent ℝ H)
    (hpsd : ∀ i, H i ∈ ProperCone.psdCone ι) :
    (traceOneSlice (PointedCone.hull ℝ (Set.range H))).extremePoints ℝ =
      Set.range fun i ↦ ((H i).toMatrix.trace)⁻¹ • H i := by
  classical
  let _ := Fintype.ofFinite κ
  have htr : ∀ i, 0 < (H i).toMatrix.trace := trace_pos_of_linearIndependent_psd hli hpsd
  let H' : κ → Matrix.SymmFrobenius ι := fun i ↦ ((H i).toMatrix.trace)⁻¹ • H i
  have hli' : LinearIndependent ℝ H' :=
    hli.units_smul fun i ↦ Units.mk0 ((H i).toMatrix.trace)⁻¹ (inv_ne_zero (htr i).ne')
  have hslice : traceOneSlice (PointedCone.hull ℝ (Set.range H)) =
      convexHull ℝ (Set.range H') := traceOneSlice_hull_eq_convexHull hli hpsd
  rw [hslice]
  ext Y
  rw [mem_extremePoints_iff_left]
  constructor
  · rintro ⟨hYmem, hYext⟩
    obtain ⟨μ, hμ0, hμ1, rfl⟩ := mem_convexHull_range_iff_exists_sum.mp hYmem
    have hex_pos : ∃ i₀ : κ, 0 < μ i₀ := by
      by_contra! hall
      have h0 : ∑ i : κ, μ i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hμ0 i)
      linarith
    obtain ⟨i₀, hi₀⟩ := hex_pos
    have hμ_le_one : μ i₀ ≤ 1 := by
      rw [← hμ1]
      exact Finset.single_le_sum (fun i _ ↦ hμ0 i) (Finset.mem_univ i₀)
    rcases eq_or_lt_of_le hμ_le_one with h1 | hlt
    · have hrest : ∑ i ∈ Finset.univ.erase i₀, μ i = 0 := by
        have hsplit := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ i₀)
        linarith
      have hzero : ∀ i : κ, i ≠ i₀ → μ i = 0 := fun i hi ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hμ0 j).mp hrest i
          (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      refine ⟨i₀, ?_⟩
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [hzero i hi, zero_smul])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i₀))), h1, one_smul]
    · have h1sub : 0 < 1 - μ i₀ := sub_pos.mpr hlt
      let ν : κ → ℝ := fun i ↦ if i = i₀ then 0 else (1 - μ i₀)⁻¹ * μ i
      let Z : Matrix.SymmFrobenius ι := ∑ i, ν i • H' i
      have hZmem : Z ∈ convexHull ℝ (Set.range H') := by
        refine mem_convexHull_range_iff_exists_sum.mpr ⟨ν, fun i ↦ ?_, ?_, rfl⟩
        · dsimp only [ν]; split_ifs
          · exact le_rfl
          · exact mul_nonneg (inv_nonneg.mpr h1sub.le) (hμ0 i)
        · have hsplit := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ i₀)
          have hsum_er : ∑ i ∈ Finset.univ.erase i₀, μ i = 1 - μ i₀ := by linarith
          calc ∑ i : κ, ν i
              = ν i₀ + ∑ i ∈ Finset.univ.erase i₀, ν i :=
                  (Finset.add_sum_erase Finset.univ ν (Finset.mem_univ i₀)).symm
            _ = 0 + ∑ i ∈ Finset.univ.erase i₀, (1 - μ i₀)⁻¹ * μ i := by
                  simp only [ν, ↓reduceIte]
                  congr 1
                  refine Finset.sum_congr rfl fun i hi ↦ ?_
                  simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte]
            _ = (1 - μ i₀)⁻¹ * ∑ i ∈ Finset.univ.erase i₀, μ i := by
                  rw [zero_add, ← Finset.mul_sum]
            _ = 1 := by rw [hsum_er, inv_mul_cancel₀ h1sub.ne']
      have hseg : (∑ i, μ i • H' i) ∈ openSegment ℝ (H' i₀) Z := by
        refine ⟨μ i₀, 1 - μ i₀, hi₀, h1sub, by ring, ?_⟩
        dsimp only [Z]
        rw [Finset.smul_sum, ← Finset.add_sum_erase Finset.univ (fun i ↦ μ i • H' i)
          (Finset.mem_univ i₀), ← Finset.add_sum_erase Finset.univ
          (fun i ↦ (1 - μ i₀) • (ν i • H' i)) (Finset.mem_univ i₀)]
        have hzero_i₀ : (1 - μ i₀) • (ν i₀ • H' i₀) = 0 := by simp [ν]
        rw [hzero_i₀, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        simp only [ν, hne, ↓reduceIte, smul_smul, mul_inv_cancel_left₀ h1sub.ne']
      exact ⟨i₀, hYext (H' i₀) (subset_convexHull ℝ _ ⟨i₀, rfl⟩) Z hZmem hseg⟩
  · rintro ⟨i₀, rfl⟩
    refine ⟨subset_convexHull ℝ _ ⟨i₀, rfl⟩, fun Y₁ hY₁ Y₂ hY₂ ⟨a, b, ha, hb, _, hcomb⟩ ↦ ?_⟩
    obtain ⟨μ₁, hμ₁0, hμ₁1, rfl⟩ := mem_convexHull_range_iff_exists_sum.mp hY₁
    obtain ⟨μ₂, hμ₂0, hμ₂1, rfl⟩ := mem_convexHull_range_iff_exists_sum.mp hY₂
    let e : κ → ℝ := fun i ↦ if i = i₀ then 1 else 0
    have he_sum : ∑ i : κ, e i • H' i = H' i₀ := by
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [e, hi])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i₀)))]
      simp [e]
    have hcomb' : a • (∑ i, μ₁ i • H' i) + b • (∑ i, μ₂ i • H' i) = H' i₀ := hcomb
    have hlin : ∑ i : κ, (a * μ₁ i + b * μ₂ i) • H' i = ∑ i : κ, e i • H' i := by
      rw [he_sum, ← hcomb', Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [add_smul, mul_smul, mul_smul]
    have hcoeff := (sum_smul_eq_iff_of_linearIndependent hli').mp hlin
    have hμ₁_eq : ∀ i, i ≠ i₀ → μ₁ i = 0 := fun i hi ↦ by
      have hi_eq := congrFun hcoeff i
      simp only [e, hi, ↓reduceIte] at hi_eq
      have h1 : a * μ₁ i = 0 :=
        ((add_eq_zero_iff_of_nonneg (mul_nonneg ha.le (hμ₁0 i))
          (mul_nonneg hb.le (hμ₂0 i))).mp hi_eq).1
      exact (mul_eq_zero.mp h1).resolve_left ha.ne'
    have hμ₁_i₀ : μ₁ i₀ = 1 := by
      have hsum := hμ₁1
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ hμ₁_eq i hi)
        (fun hi ↦ False.elim (hi (Finset.mem_univ i₀)))] at hsum
      exact hsum
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [hμ₁_eq i hi, zero_smul])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i₀))), hμ₁_i₀, one_smul]

-- Lemma 11 (`\label{lem:ray:simplicial-hit}`)
-- Source: \label{lem:ray:simplicial-hit}
/-- **Random linear minimization on a simplicial PSD cone**: for a nonempty finite linearly
independent
family `H: κ → Matrix.SymmFrobenius ι` of positive semidefinite matrices and a random symmetric
matrix `B: Ω → Matrix.SymmFrobenius ι` whose law is absolutely continuous with respect to
Lebesgue/Haar measure `volume`, `P`-almost surely the linear minimizer set
`argmin_{Y ∈ traceOneSlice (PointedCone.hull ℝ (Set.range H))} ⟪B ω, Y⟫` is a singleton
`{((H i).toMatrix.trace)⁻¹ • H i}` for some `i: κ`. -/
theorem ae_simplicialCone_argmin_eq_singleton {ι κ Ω : Type*} [Fintype ι] [Finite κ]
    [Nonempty κ] [MeasurableSpace Ω] {P : Measure Ω}
    {H : κ → Matrix.SymmFrobenius ι} (hli : LinearIndependent ℝ H)
    (hpsd : ∀ i, H i ∈ ProperCone.psdCone ι)
    {B : Ω → Matrix.SymmFrobenius ι} (hB_meas : Measurable B)
    (hB_ac : Measure.map B P ≪ (volume : Measure (Matrix.SymmFrobenius ι))) :
    let G := traceOneSlice (PointedCone.hull ℝ (Set.range H))
    ∀ᵐ ω ∂P, ∃ i : κ,
      {Y ∈ G | ∀ Z ∈ G, inner ℝ (B ω) Y ≤ inner ℝ (B ω) Z} =
        {((H i).toMatrix.trace)⁻¹ • H i} := by
  dsimp only
  let G := traceOneSlice (PointedCone.hull ℝ (Set.range H))
  let H' : κ → Matrix.SymmFrobenius ι := fun i ↦ ((H i).toMatrix.trace)⁻¹ • H i
  have hG_eq : G = convexHull ℝ (Set.range H') := traceOneSlice_hull_eq_convexHull hli hpsd
  have hG_ne : G.Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty κ›
    rw [hG_eq]
    exact ⟨H' i₀, subset_convexHull ℝ _ ⟨i₀, rfl⟩⟩
  have hG_comp : IsCompact G := by
    rw [hG_eq]
    exact (Set.finite_range H').isCompact_convexHull (𝕜 := ℝ)
  have hae_vol := ae_unique_argmin_mem_extremePoints hG_ne hG_comp
    (μ := (volume : Measure (Matrix.SymmFrobenius ι)))
  have hae_map : ∀ᵐ c ∂Measure.map B P, ∃ x ∈ G ∩ G.extremePoints ℝ,
      {Y ∈ G | ∀ Z ∈ G, inner ℝ c Y ≤ inner ℝ c Z} = {x} := hB_ac.ae_le hae_vol
  have hae_P := ae_of_ae_map hB_meas.aemeasurable hae_map
  filter_upwards [hae_P] with ω ⟨x, ⟨_, hx_ext⟩, huniq⟩
  have hx_range : x ∈ Set.range H' := by
    rwa [← extremePoints_traceOneSlice_hull_eq_range hli hpsd]
  obtain ⟨i, rfl⟩ := hx_range
  exact ⟨i, huniq⟩

/-- Specialization of simplicial generator selection to `rayDecompMinimizerSet` and
`rayDecompMinimizer`: when
`(C.minFace X: PointedCone ℝ _) = PointedCone.hull ℝ (Set.range H)` for a nonempty finite
linearly independent PSD family `H`, `P`-almost surely `rayDecompMinimizerSet C X (B ω)` is a
singleton `{((H i).toMatrix.trace)⁻¹ • H i}` and `rayDecompMinimizer C X (B ω)` equals that
trace-normalized generator. -/
theorem ae_rayDecompMinimizerSet_simplicial_eq_singleton {ι κ Ω : Type*} [Fintype ι] [Finite κ]
    [Nonempty κ] [MeasurableSpace Ω] {P : Measure Ω}
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} {X : Matrix.SymmFrobenius ι}
    {H : κ → Matrix.SymmFrobenius ι} (hli : LinearIndependent ℝ H)
    (hpsd : ∀ i, H i ∈ ProperCone.psdCone ι)
    (hface : (C.minFace X : PointedCone ℝ (Matrix.SymmFrobenius ι)) =
      PointedCone.hull ℝ (Set.range H))
    {B : Ω → Matrix.SymmFrobenius ι} (hB_meas : Measurable B)
    (hB_ac : Measure.map B P ≪ (volume : Measure (Matrix.SymmFrobenius ι))) :
    ∀ᵐ ω ∂P, ∃ i : κ,
      rayDecompMinimizerSet C X (B ω) = {((H i).toMatrix.trace)⁻¹ • H i} ∧
      rayDecompMinimizer C X (B ω) = ((H i).toMatrix.trace)⁻¹ • H i := by
  filter_upwards [ae_simplicialCone_argmin_eq_singleton hli hpsd hB_meas hB_ac] with ω ⟨i, hi⟩
  have hset : rayDecompMinimizerSet C X (B ω) = {((H i).toMatrix.trace)⁻¹ • H i} := by
    rw [rayDecompMinimizerSet_def, hface]
    exact hi
  exact ⟨i, hset, rayDecompMinimizer_eq_of_singleton hset⟩

-- Source: \label{lem:ray:simplicial-hit}
/-- `Fin s` specialization of `ae_simplicialCone_argmin_eq_singleton` for `1 ≤ s`. -/
theorem ae_simplicialCone_argmin_eq_singleton_fin {ι Ω : Type*} [Fintype ι] {s : ℕ} (hs : 1 ≤ s)
    [MeasurableSpace Ω] {P : Measure Ω}
    {H : Fin s → Matrix.SymmFrobenius ι} (hli : LinearIndependent ℝ H)
    (hpsd : ∀ i, H i ∈ ProperCone.psdCone ι)
    {B : Ω → Matrix.SymmFrobenius ι} (hB_meas : Measurable B)
    (hB_ac : Measure.map B P ≪ (volume : Measure (Matrix.SymmFrobenius ι))) :
    let G := traceOneSlice (PointedCone.hull ℝ (Set.range H))
    ∀ᵐ ω ∂P, ∃ i : Fin s,
      {Y ∈ G | ∀ Z ∈ G, inner ℝ (B ω) Y ≤ inner ℝ (B ω) Z} =
        {((H i).toMatrix.trace)⁻¹ • H i} := by
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  exact ae_simplicialCone_argmin_eq_singleton hli hpsd hB_meas hB_ac

end SimplicialTraceOneSlice

/-! ### Section B: Exact simplicial step-size and single-atom peeling -/

section SimplicialPeeling

/-- Exact feasible step-size interval along a trace-normalized generator `H i₀ / tr(H i₀)` inside a
simplicial cone `PointedCone.hull ℝ (Set.range H)`: when `X = ∑ i, c i • H i` with `0 ≤ c i`,
`{t ≥ 0 | X - t • (tr(H i₀)⁻¹ • H i₀) ∈ hull (range H)} = [0, c i₀ * tr(H i₀)]`. -/
theorem simplicialStepSet_eq_Icc {ι κ : Type*} [Fintype ι] [Fintype κ]
    {H : κ → Matrix.SymmFrobenius ι} (hli : LinearIndependent ℝ H)
    (hpsd : ∀ i, H i ∈ ProperCone.psdCone ι)
    {c : κ → ℝ} (hc : ∀ i, 0 ≤ c i) (i₀ : κ) :
    let X : Matrix.SymmFrobenius ι := ∑ i, c i • H i
    let M : Matrix.SymmFrobenius ι := ((H i₀).toMatrix.trace)⁻¹ • H i₀
    {t : ℝ | 0 ≤ t ∧ X - t • M ∈ PointedCone.hull ℝ (Set.range H)} =
      Set.Icc 0 (c i₀ * (H i₀).toMatrix.trace) := by
  classical
  dsimp only
  have htr : 0 < (H i₀).toMatrix.trace := trace_pos_of_linearIndependent_psd hli hpsd i₀
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, mem_hull_range_iff_exists_nonneg_sum]
  refine and_congr_right fun ht0 ↦ ?_
  let d : κ → ℝ := fun i ↦ if i = i₀ then c i₀ - t * ((H i₀).toMatrix.trace)⁻¹ else c i
  have hsub_eq : (∑ i, c i • H i) - t • (((H i₀).toMatrix.trace)⁻¹ • H i₀) = ∑ i, d i • H i := by
    have hsplit_c := Finset.add_sum_erase Finset.univ (fun i ↦ c i • H i) (Finset.mem_univ i₀)
    have hsplit_d := Finset.add_sum_erase Finset.univ (fun i ↦ d i • H i) (Finset.mem_univ i₀)
    have hrest : ∑ i ∈ Finset.univ.erase i₀, d i • H i = ∑ i ∈ Finset.univ.erase i₀, c i • H i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [d, (Finset.mem_erase.mp hi).1]
    rw [← hsplit_c, ← hsplit_d, hrest]
    simp only [d, ↓reduceIte, sub_smul, smul_smul]
    abel
  constructor
  · rintro ⟨a, ha0, hsum⟩
    have ha_eq : a = d := (sum_smul_eq_iff_of_linearIndependent hli).mp (hsum.symm.trans hsub_eq)
    have hdi₀ : 0 ≤ d i₀ := ha_eq ▸ ha0 i₀
    simp only [d, ↓reduceIte, sub_nonneg] at hdi₀
    calc t = (t * ((H i₀).toMatrix.trace)⁻¹) * (H i₀).toMatrix.trace :=
            (inv_mul_cancel_right₀ htr.ne' t).symm
      _ ≤ c i₀ * (H i₀).toMatrix.trace := mul_le_mul_of_nonneg_right hdi₀ htr.le
  · intro htle
    refine ⟨d, fun i ↦ ?_, hsub_eq⟩
    dsimp only [d]
    split_ifs with hi
    · rw [sub_nonneg]
      calc t * ((H i₀).toMatrix.trace)⁻¹
          ≤ (c i₀ * (H i₀).toMatrix.trace) * ((H i₀).toMatrix.trace)⁻¹ :=
              mul_le_mul_of_nonneg_right htle (inv_nonneg.mpr htr.le)
        _ = c i₀ := mul_inv_cancel_right₀ htr.ne' (c i₀)
    · exact hc i

/-- Exact step size and single-atom peeling for the randomized extreme-ray decomposition step:
when `C.minFace X = hull (range H)`
with `H` linearly independent and PSD, `X = ∑ i, c i • H i` (`0 ≤ c i`), and
`M = tr(H i₀)⁻¹ • H i₀`, the step size equals `c i₀ * tr(H i₀)` and the residual matrix peels off
atom `i₀`: `X - rayDecompStepSize C X M • M = ∑ i ∈ Finset.univ.erase i₀, c i • H i`. -/
theorem rayDecompStepSize_simplicial_peel {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} {H : κ → Matrix.SymmFrobenius ι}
    (hli : LinearIndependent ℝ H) (hpsd : ∀ i, H i ∈ ProperCone.psdCone ι)
    {c : κ → ℝ} (hc : ∀ i, 0 ≤ c i) (i₀ : κ)
    (hface : (C.minFace (∑ i, c i • H i) : PointedCone ℝ (Matrix.SymmFrobenius ι)) =
      PointedCone.hull ℝ (Set.range H)) :
    let X : Matrix.SymmFrobenius ι := ∑ i, c i • H i
    let M : Matrix.SymmFrobenius ι := ((H i₀).toMatrix.trace)⁻¹ • H i₀
    rayDecompStepSize C X M = c i₀ * (H i₀).toMatrix.trace ∧
      X - rayDecompStepSize C X M • M = ∑ i ∈ Finset.univ.erase i₀, c i • H i := by
  dsimp only
  let X : Matrix.SymmFrobenius ι := ∑ i, c i • H i
  let M : Matrix.SymmFrobenius ι := ((H i₀).toMatrix.trace)⁻¹ • H i₀
  have htr : 0 < (H i₀).toMatrix.trace := trace_pos_of_linearIndependent_psd hli hpsd i₀
  have hstep_eq : rayDecompStepSize C X M = c i₀ * (H i₀).toMatrix.trace := by
    rw [rayDecompStepSize_def]
    have hset : {t : ℝ | 0 ≤ t ∧ X - t • M ∈ C.minFace X} =
        Set.Icc 0 (c i₀ * (H i₀).toMatrix.trace) := by
      have hmem : ∀ t : ℝ, (X - t • M ∈ C.minFace X) ↔
          (X - t • M ∈ PointedCone.hull ℝ (Set.range H)) := fun t ↦ by
        rw [← PointedCone.Face.mem_toPointedCone, hface]
      simp_rw [hmem]
      exact simplicialStepSet_eq_Icc hli hpsd hc i₀
    rw [hset, csSup_Icc (mul_nonneg (hc i₀) htr.le)]
  refine ⟨hstep_eq, ?_⟩
  rw [hstep_eq]
  have hterm : (c i₀ * (H i₀).toMatrix.trace) • M = c i₀ • H i₀ := by
    dsimp only [M]
    rw [smul_smul, mul_inv_cancel_right₀ htr.ne']
  rw [hterm]
  have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ c i • H i) (Finset.mem_univ i₀)
  change (∑ i, c i • H i) - c i₀ • H i₀ = ∑ i ∈ Finset.univ.erase i₀, c i • H i
  rw [← hsplit, add_sub_cancel_left]

/-- A strictly positive linear combination of a nonempty finite linearly independent family is
nonzero. -/
theorem sum_smul_ne_zero_of_pos_of_linearIndependent {E κ : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype κ] [Nonempty κ] {H : κ → E} (hli : LinearIndependent ℝ H)
    {c : κ → ℝ} (hc : ∀ i, 0 < c i) :
    (∑ i, c i • H i) ≠ 0 := by
  intro h0
  have hzero : ∑ i, (0 : ℝ) • H i = 0 := by simp
  have hc0 : c = 0 := (sum_smul_eq_iff_of_linearIndependent hli).mp (h0.trans hzero.symm)
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  exact (hc i₀).ne' (congrFun hc0 i₀)

end SimplicialPeeling

/-! ### Section C: Monomial norms, planted atom traces, and homogenization equivariance -/

section MonomialNormsAndHomogenization

/-- For every vector `v : EuclideanSpace ℝ ι`, the trace of `outerSelf v` equals `‖v‖ ^ 2`. -/
@[scoped simp] theorem trace_outerSelf_eq_norm_sq {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) :
    (Matrix.SymmFrobenius.outerSelf v).toMatrix.trace = ‖v‖ ^ 2 := by
  rw [Matrix.trace, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply, Real.norm_eq_abs, sq_abs,
    sq]

/-- Every inhomogeneous monomial vector `inhomogMonomialVecLp d z` has strictly positive squared
Euclidean norm (`1 ≤ ‖m_d(z)‖^2`, hence `0 < ‖m_d(z)‖^2`). -/
theorem norm_sq_inhomogMonomialVecLp_pos {n : ℕ} (d : ℕ) (z : Fin n → ℝ) :
    0 < ‖inhomogMonomialVecLp d z‖ ^ 2 :=
  sq_pos_of_pos (norm_pos_iff.mpr (inhomogMonomialVecLp_ne_zero d z))

/-- The squared Euclidean norm of `v_d([1; z])` equals that of `m_d(z)`. -/
@[simp] theorem norm_sq_homogMonomialVecLp_prependOne {n : ℕ} (d : ℕ) (z : Fin n → ℝ) :
    ‖homogMonomialVecLp d (prependOne z)‖ ^ 2 = ‖inhomogMonomialVecLp d z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  symm
  refine Fintype.sum_equiv homogenizeIndex _ _ fun α ↦ ?_
  rw [inhomogMonomialVecLp_apply, homogMonomialVecLp_apply, ← inhomogMonomialVec_apply,
    ← homogMonomialVec_apply, homogMonomialVec_prependOne]

/-- The trace of a planted atom matrix `plantedAtomMatrix d z` equals
`‖inhomogMonomialVecLp d z‖ ^ 2`. -/
@[simp] theorem trace_plantedAtomMatrix {n : ℕ} (d : ℕ) (z : Fin n → ℝ) :
    (plantedAtomMatrix d z).toMatrix.trace = ‖inhomogMonomialVecLp d z‖ ^ 2 := by
  rw [plantedAtomMatrix_def, trace_outerSelf_eq_norm_sq, norm_sq_homogMonomialVecLp_prependOne]

/-- The homogenization linear equivalence `homogenizeSymmMatrixEquiv n d` upgraded to a real linear
isometry equivalence. -/
noncomputable def homogenizeSymmMatrixIsometry (n d : ℕ) :
    Matrix.SymmFrobenius (BoundedMultiIndex n d) ≃ₗᵢ[ℝ]
      Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d) :=
  (homogenizeSymmMatrixEquiv n d).isometryOfInner (inner_homogenizeSymmMatrixEquiv n d)

@[simp] theorem coe_homogenizeSymmMatrixIsometry (n d : ℕ) :
    (homogenizeSymmMatrixIsometry n d :
      Matrix.SymmFrobenius (BoundedMultiIndex n d) →
        Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d)) =
      homogenizeSymmMatrixEquiv n d := rfl

@[simp] theorem coe_homogenizeSymmMatrixIsometry_symm (n d : ℕ) :
    ((homogenizeSymmMatrixIsometry n d).symm :
      Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d) →
        Matrix.SymmFrobenius (BoundedMultiIndex n d)) =
      (homogenizeSymmMatrixEquiv n d).symm := rfl

/-- `homogenizeSymmMatrixEquiv n d` preserves canonical Lebesgue/Haar measure `volume` on
`Matrix.SymmFrobenius`. -/
theorem measurePreserving_homogenizeSymmMatrixEquiv (n d : ℕ) :
    MeasurePreserving (homogenizeSymmMatrixEquiv n d)
      (volume : Measure (Matrix.SymmFrobenius (BoundedMultiIndex n d)))
      (volume : Measure (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d))) :=
  (homogenizeSymmMatrixIsometry n d).measurePreserving

/-- `(homogenizeSymmMatrixEquiv n d).symm` preserves canonical Lebesgue/Haar measure `volume` on
`Matrix.SymmFrobenius`. -/
theorem measurePreserving_homogenizeSymmMatrixEquiv_symm (n d : ℕ) :
    MeasurePreserving (homogenizeSymmMatrixEquiv n d).symm
      (volume : Measure (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d)))
      (volume : Measure (Matrix.SymmFrobenius (BoundedMultiIndex n d))) :=
  (homogenizeSymmMatrixIsometry n d).symm.measurePreserving

private lemma minFace_eq_self_of_notMem {M : Type*} [AddCommGroup M] [Module ℝ M]
    (K : PointedCone ℝ M) {x : M} (hx : x ∉ K) :
    (K.minFace x : PointedCone ℝ M) = K := by
  refine le_antisymm (K.isFaceOf_minFace x).le fun y hy ↦ ?_
  change y ∈ K ⊓ sInf {P : PointedCone ℝ M | ∃ G : K.Face, x ∈ G ∧ G.1 = P}
  refine ⟨hy, ?_⟩
  rw [SetLike.mem_coe, Submodule.mem_sInf]
  rintro _ ⟨G, hxG, rfl⟩
  exact False.elim (hx (G.isFaceOf.le hxG))

/-- Minimal faces are intertwined by any linear equivalence between ambient modules. -/
theorem minFace_map_linearEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) (C : PointedCone ℝ E) (X : E) :
    ((C.map e.toLinearMap).minFace (e X) : PointedCone ℝ F) =
      (C.minFace X : PointedCone ℝ E).map e.toLinearMap := by
  by_cases hXC : X ∈ C
  · have hiff : ∀ G : PointedCone ℝ E,
        (G.map e.toLinearMap).IsFaceOf (C.map e.toLinearMap) ↔ G.IsFaceOf C :=
      fun _ ↦ PointedCone.isFaceOf_map_iff e.injective
    refine le_antisymm ?_ ?_
    · let Fimg : (C.map e.toLinearMap).Face :=
        ⟨(C.minFace X : PointedCone ℝ E).map e.toLinearMap,
          (hiff _).mpr (C.isFaceOf_minFace X)⟩
      exact (PointedCone.minFace_le_iff (PointedCone.mem_map.mpr ⟨X, hXC, rfl⟩)
        (F := Fimg)).mpr (PointedCone.mem_map.mpr ⟨X, PointedCone.mem_minFace hXC, rfl⟩)
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := PointedCone.mem_map.mp hy
      have hface_comap : (((C.map e.toLinearMap).minFace (e X) : PointedCone ℝ F).comap
          e.toLinearMap).IsFaceOf C := by
        have h1 := ((C.map e.toLinearMap).isFaceOf_minFace (e X)).comap e.toLinearMap
        have hcomp : (C.map e.toLinearMap).comap e.toLinearMap = C := by
          ext z; simp only [PointedCone.mem_comap, PointedCone.mem_map, LinearEquiv.coe_coe]
          exact ⟨fun ⟨w, hw, hwz⟩ ↦ e.injective hwz ▸ hw, fun hz ↦ ⟨z, hz, rfl⟩⟩
        exact PointedCone.IsFaceOf.mk (fun z hz ↦ hcomp ▸ h1.le hz) fun hxC hyC ha hxy ↦
          h1.mem_of_smul_add_mem (hcomp.symm ▸ hxC) (hcomp.symm ▸ hyC) ha hxy
      let Gpre : C.Face := ⟨_, hface_comap⟩
      have hle : C.minFace X ≤ Gpre := (PointedCone.minFace_le_iff hXC (F := Gpre)).mpr
        (PointedCone.mem_minFace (PointedCone.mem_map.mpr ⟨X, hXC, rfl⟩))
      exact hle hx
  · have hnot : e X ∉ C.map e.toLinearMap := by
      rintro ⟨Y, hYC, hYX⟩; exact hXC (e.injective hYX ▸ hYC)
    rw [minFace_eq_self_of_notMem (C.map e.toLinearMap) hnot, minFace_eq_self_of_notMem C hXC]

/-- `homogenizeSymmMatrixEquiv n d` preserves `traceOneSlice`. -/
theorem traceOneSlice_map_homogenizeSymmMatrixEquiv (n d : ℕ)
    (C : PointedCone ℝ (Matrix.SymmFrobenius (BoundedMultiIndex n d))) :
    traceOneSlice (C.map (homogenizeSymmMatrixEquiv n d).toLinearMap) =
      homogenizeSymmMatrixEquiv n d '' traceOneSlice C := by
  ext Y
  rw [mem_traceOneSlice_iff, PointedCone.mem_map, Set.mem_image]
  constructor
  · rintro ⟨⟨X, hXC, rfl⟩, htr⟩
    refine ⟨X, ⟨hXC, ?_⟩, rfl⟩
    simpa only [LinearEquiv.coe_coe, trace_homogenizeSymmMatrixEquiv] using htr
  · rintro ⟨X, ⟨hXC, htr⟩, rfl⟩
    exact ⟨⟨X, hXC, rfl⟩, by rw [trace_homogenizeSymmMatrixEquiv, htr]⟩

/-- `homogenizeSymmMatrixEquiv n d` intertwines `rayDecompMinimizerSet`. -/
theorem rayDecompMinimizerSet_homogenizeSymmMatrixEquiv (n d : ℕ)
    (C : PointedCone ℝ (Matrix.SymmFrobenius (BoundedMultiIndex n d)))
    (X B₀ : Matrix.SymmFrobenius (BoundedMultiIndex n d)) :
    rayDecompMinimizerSet (C.map (homogenizeSymmMatrixEquiv n d).toLinearMap)
        (homogenizeSymmMatrixEquiv n d X) (homogenizeSymmMatrixEquiv n d B₀) =
      homogenizeSymmMatrixEquiv n d '' rayDecompMinimizerSet C X B₀ := by
  let e := homogenizeSymmMatrixEquiv n d
  ext Y
  rw [mem_rayDecompMinimizerSet_iff, minFace_map_linearEquiv e C X,
    traceOneSlice_map_homogenizeSymmMatrixEquiv, Set.mem_image]
  constructor
  · rintro ⟨⟨M, hMsl, rfl⟩, hmin⟩
    refine ⟨M, ⟨hMsl, fun Z hZsl ↦ ?_⟩, rfl⟩
    have hle := hmin (e Z) ⟨Z, hZsl, rfl⟩
    rwa [inner_homogenizeSymmMatrixEquiv, inner_homogenizeSymmMatrixEquiv] at hle
  · rintro ⟨M, ⟨hMsl, hmin⟩, rfl⟩
    refine ⟨⟨M, hMsl, rfl⟩, ?_⟩
    rintro _ ⟨Z, hZsl, rfl⟩
    rw [inner_homogenizeSymmMatrixEquiv, inner_homogenizeSymmMatrixEquiv]
    exact hmin Z hZsl

/-- `homogenizeSymmMatrixEquiv n d` intertwines `rayDecompStepSize`. -/
theorem rayDecompStepSize_homogenizeSymmMatrixEquiv (n d : ℕ)
    (C : PointedCone ℝ (Matrix.SymmFrobenius (BoundedMultiIndex n d)))
    (X M : Matrix.SymmFrobenius (BoundedMultiIndex n d)) :
    rayDecompStepSize (C.map (homogenizeSymmMatrixEquiv n d).toLinearMap)
        (homogenizeSymmMatrixEquiv n d X) (homogenizeSymmMatrixEquiv n d M) =
      rayDecompStepSize C X M := by
  let e := homogenizeSymmMatrixEquiv n d
  rw [rayDecompStepSize_def, rayDecompStepSize_def]
  congr 1
  ext t
  refine and_congr_right fun _ ↦ ?_
  rw [← PointedCone.Face.mem_toPointedCone, minFace_map_linearEquiv e C X,
    PointedCone.mem_map, ← map_smul, ← map_sub]
  exact ⟨fun ⟨Z, hZ, hZe⟩ ↦ e.injective hZe ▸ hZ, fun h ↦ ⟨X - t • M, h, rfl⟩⟩

/-- When every active minimizer along a probe sequence `B` is a singleton,
`homogenizeSymmMatrixEquiv` intertwines `rayDecompState`, `rayDecompRay`, `rayDecompWeight`, and
`rayDecompLength` verbatim. -/
theorem rayDecomp_homogenizeSymmMatrixEquiv_of_unique (n d : ℕ)
    {C : PointedCone ℝ (Matrix.SymmFrobenius (BoundedMultiIndex n d))}
    {X : Matrix.SymmFrobenius (BoundedMultiIndex n d)}
    {B : ℕ → Matrix.SymmFrobenius (BoundedMultiIndex n d)}
    (huniq : ∀ k : ℕ, rayDecompState C X B k ≠ 0 →
      ∃ M, rayDecompMinimizerSet C (rayDecompState C X B k) (B k) = {M}) :
    let e := homogenizeSymmMatrixEquiv n d
    let C' := C.map e.toLinearMap
    let B' := fun k ↦ e (B k)
    (∀ k, rayDecompState C' (e X) B' k = e (rayDecompState C X B k)) ∧
    (∀ k, rayDecompRay C' (e X) B' k = e (rayDecompRay C X B k)) ∧
    (∀ k, rayDecompWeight C' (e X) B' k = rayDecompWeight C X B k) ∧
    rayDecompLength C' (e X) B' = rayDecompLength C X B := by
  classical
  dsimp only
  let e := homogenizeSymmMatrixEquiv n d
  let C' := C.map e.toLinearMap
  let B' := fun k ↦ e (B k)
  have hstate : ∀ k, rayDecompState C' (e X) B' k = e (rayDecompState C X B k) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      by_cases h0 : rayDecompState C X B k = 0
      · have he0 : rayDecompState C' (e X) B' k = 0 := by rw [ih, h0, map_zero]
        rw [rayDecompState_eq_zero_of_le he0 (Nat.le_succ k),
          rayDecompState_eq_zero_of_le h0 (Nat.le_succ k), map_zero]
      · rw [rayDecompState_succ, rayDecompState_succ]
        have he_ne : rayDecompState C' (e X) B' k ≠ 0 := by
          rw [ih]; exact (map_ne_zero_iff e e.injective).mpr h0
        obtain ⟨M, hM⟩ := huniq k h0
        have hM' : rayDecompMinimizerSet C' (e (rayDecompState C X B k)) (B' k) = {e M} := by
          rw [rayDecompMinimizerSet_homogenizeSymmMatrixEquiv, hM, Set.image_singleton]
        have hray : rayDecompRay C X B k = M :=
          (rayDecompRay_of_ne_zero h0).trans (rayDecompMinimizer_eq_of_singleton hM)
        have hray' : rayDecompRay C' (e X) B' k = e M :=
          (rayDecompRay_of_ne_zero he_ne).trans (by
            rw [ih]; exact rayDecompMinimizer_eq_of_singleton hM')
        have hw : rayDecompWeight C X B k = rayDecompStepSize C (rayDecompState C X B k) M := by
          rw [rayDecompWeight_of_ne_zero h0, rayDecompMinimizer_eq_of_singleton hM]
        have hw' : rayDecompWeight C' (e X) B' k =
            rayDecompStepSize C (rayDecompState C X B k) M := by
          rw [rayDecompWeight_of_ne_zero he_ne, ih, rayDecompMinimizer_eq_of_singleton hM',
            rayDecompStepSize_homogenizeSymmMatrixEquiv]
        rw [ih, hray, hray', hw, hw', map_sub, map_smul]
  have hray_all : ∀ k, rayDecompRay C' (e X) B' k = e (rayDecompRay C X B k) := fun k ↦ by
    by_cases h0 : rayDecompState C X B k = 0
    · have h0' : rayDecompState C' (e X) B' k = 0 := by rw [hstate k, h0, map_zero]
      change (if rayDecompState C' (e X) B' k = 0 then 0 else _) =
        e (if rayDecompState C X B k = 0 then 0 else _)
      rw [h0', h0]; simp
    · have h0' : rayDecompState C' (e X) B' k ≠ 0 := by
        rw [hstate k]; exact (map_ne_zero_iff e e.injective).mpr h0
      obtain ⟨M, hM⟩ := huniq k h0
      have hM' : rayDecompMinimizerSet C' (e (rayDecompState C X B k)) (B' k) = {e M} := by
        rw [rayDecompMinimizerSet_homogenizeSymmMatrixEquiv, hM, Set.image_singleton]
      rw [rayDecompRay_of_ne_zero h0', rayDecompRay_of_ne_zero h0, hstate k,
        rayDecompMinimizer_eq_of_singleton hM', rayDecompMinimizer_eq_of_singleton hM]
  have hweight_all : ∀ k, rayDecompWeight C' (e X) B' k = rayDecompWeight C X B k := fun k ↦ by
    by_cases h0 : rayDecompState C X B k = 0
    · have h0' : rayDecompState C' (e X) B' k = 0 := by rw [hstate k, h0, map_zero]
      change (if rayDecompState C' (e X) B' k = 0 then 0 else _) =
        (if rayDecompState C X B k = 0 then 0 else _)
      rw [h0', h0]; simp
    · have h0' : rayDecompState C' (e X) B' k ≠ 0 := by
        rw [hstate k]; exact (map_ne_zero_iff e e.injective).mpr h0
      obtain ⟨M, hM⟩ := huniq k h0
      have hM' : rayDecompMinimizerSet C' (e (rayDecompState C X B k)) (B' k) = {e M} := by
        rw [rayDecompMinimizerSet_homogenizeSymmMatrixEquiv, hM, Set.image_singleton]
      rw [rayDecompWeight_of_ne_zero h0', rayDecompWeight_of_ne_zero h0, hstate k,
        rayDecompMinimizer_eq_of_singleton hM', rayDecompMinimizer_eq_of_singleton hM,
        rayDecompStepSize_homogenizeSymmMatrixEquiv]
  have hlen : rayDecompLength C' (e X) B' = rayDecompLength C X B := by
    have hiff : ∀ r : ℕ, rayDecompState C' (e X) B' r = 0 ↔ rayDecompState C X B r = 0 := fun r ↦ by
      rw [hstate r, map_eq_zero_iff e e.injective]
    change (if h : ∃ r, rayDecompState C' (e X) B' r = 0 then Nat.find h else 0) =
      (if h : ∃ r, rayDecompState C X B r = 0 then Nat.find h else 0)
    by_cases hex : ∃ r, rayDecompState C X B r = 0
    · have hex' : ∃ r, rayDecompState C' (e X) B' r = 0 := by
        obtain ⟨r, hr⟩ := hex; exact ⟨r, (hiff r).mpr hr⟩
      rw [dite_eq_left hex', dite_eq_left hex]
      exact Nat.find_congr' (hiff _)
    · have hex' : ¬ ∃ r, rayDecompState C' (e X) B' r = 0 := fun ⟨r, hr⟩ ↦ hex ⟨r, (hiff r).mp hr⟩
      rw [dite_eq_right hex', dite_eq_right hex]
  exact ⟨hstate, hray_all, hweight_all, hlen⟩

/-- `homogenizeSymmMatrixEquiv` commutes with `rayDecompState` whenever active minimizers are
singletons. -/
theorem rayDecompState_homogenizeSymmMatrixEquiv (n d : ℕ)
    {C : PointedCone ℝ (Matrix.SymmFrobenius (BoundedMultiIndex n d))}
    {X : Matrix.SymmFrobenius (BoundedMultiIndex n d)}
    {B : ℕ → Matrix.SymmFrobenius (BoundedMultiIndex n d)}
    (huniq : ∀ k : ℕ, rayDecompState C X B k ≠ 0 →
      ∃ M, rayDecompMinimizerSet C (rayDecompState C X B k) (B k) = {M}) (k : ℕ) :
    rayDecompState (C.map (homogenizeSymmMatrixEquiv n d).toLinearMap)
        (homogenizeSymmMatrixEquiv n d X) (fun j ↦ homogenizeSymmMatrixEquiv n d (B j)) k =
      homogenizeSymmMatrixEquiv n d (rayDecompState C X B k) :=
  (rayDecomp_homogenizeSymmMatrixEquiv_of_unique n d huniq).1 k

/-- `homogenizeSymmMatrixEquiv` commutes with `rayDecompRay` whenever active minimizers are
singletons. -/
theorem rayDecompRay_homogenizeSymmMatrixEquiv (n d : ℕ)
    {C : PointedCone ℝ (Matrix.SymmFrobenius (BoundedMultiIndex n d))}
    {X : Matrix.SymmFrobenius (BoundedMultiIndex n d)}
    {B : ℕ → Matrix.SymmFrobenius (BoundedMultiIndex n d)}
    (huniq : ∀ k : ℕ, rayDecompState C X B k ≠ 0 →
      ∃ M, rayDecompMinimizerSet C (rayDecompState C X B k) (B k) = {M}) (k : ℕ) :
    rayDecompRay (C.map (homogenizeSymmMatrixEquiv n d).toLinearMap)
        (homogenizeSymmMatrixEquiv n d X) (fun j ↦ homogenizeSymmMatrixEquiv n d (B j)) k =
      homogenizeSymmMatrixEquiv n d (rayDecompRay C X B k) :=
  (rayDecomp_homogenizeSymmMatrixEquiv_of_unique n d huniq).2.1 k

/-- `homogenizeSymmMatrixEquiv` preserves `rayDecompWeight` whenever active minimizers are
singletons. -/
theorem rayDecompWeight_homogenizeSymmMatrixEquiv (n d : ℕ)
    {C : PointedCone ℝ (Matrix.SymmFrobenius (BoundedMultiIndex n d))}
    {X : Matrix.SymmFrobenius (BoundedMultiIndex n d)}
    {B : ℕ → Matrix.SymmFrobenius (BoundedMultiIndex n d)}
    (huniq : ∀ k : ℕ, rayDecompState C X B k ≠ 0 →
      ∃ M, rayDecompMinimizerSet C (rayDecompState C X B k) (B k) = {M}) (k : ℕ) :
    rayDecompWeight (C.map (homogenizeSymmMatrixEquiv n d).toLinearMap)
        (homogenizeSymmMatrixEquiv n d X) (fun j ↦ homogenizeSymmMatrixEquiv n d (B j)) k =
      rayDecompWeight C X B k :=
  (rayDecomp_homogenizeSymmMatrixEquiv_of_unique n d huniq).2.2.1 k

/-- `homogenizeSymmMatrixEquiv` preserves `rayDecompLength` whenever active minimizers are
singletons. -/
theorem rayDecompLength_homogenizeSymmMatrixEquiv (n d : ℕ)
    {C : PointedCone ℝ (Matrix.SymmFrobenius (BoundedMultiIndex n d))}
    {X : Matrix.SymmFrobenius (BoundedMultiIndex n d)}
    {B : ℕ → Matrix.SymmFrobenius (BoundedMultiIndex n d)}
    (huniq : ∀ k : ℕ, rayDecompState C X B k ≠ 0 →
      ∃ M, rayDecompMinimizerSet C (rayDecompState C X B k) (B k) = {M}) :
    rayDecompLength (C.map (homogenizeSymmMatrixEquiv n d).toLinearMap)
        (homogenizeSymmMatrixEquiv n d X) (fun j ↦ homogenizeSymmMatrixEquiv n d (B j)) =
      rayDecompLength C X B :=
  (rayDecomp_homogenizeSymmMatrixEquiv_of_unique n d huniq).2.2.2

end MonomialNormsAndHomogenization

/-! ### Section D: Corollary 1 (`\label{cor:ray:recover}`) spectral weight and atom recovery -/

section SpectralRecovery

private lemma mulVec_outerSelf_vec {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) (x : ι → ℝ) :
    (Matrix.SymmFrobenius.outerSelf v).toMatrix *ᵥ x = (v.ofLp ⬝ᵥ x) • v.ofLp := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_ofLp_self {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [dotProduct, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

private lemma rank_unitOuterSelf {ι : Type*} [Fintype ι] {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    ((‖v‖ ^ 2)⁻¹ • Matrix.SymmFrobenius.outerSelf v).toMatrix.rank = 1 := by
  have hnv : ‖v‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hv)).ne'
  have hv_lp : v.ofLp ≠ 0 := fun h0 ↦ hv ((WithLp.ofLp_eq_zero 2).mp h0)
  have hdot_ne : v.ofLp ⬝ᵥ v.ofLp ≠ 0 := by rw [dotProduct_ofLp_self]; exact hnv
  have hrange : LinearMap.range (Matrix.SymmFrobenius.outerSelf v).toMatrix.mulVecLin =
      Submodule.span ℝ {v.ofLp} := le_antisymm
    (by rintro _ ⟨x, rfl⟩; rw [Matrix.mulVecLin_apply, mulVec_outerSelf_vec]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨(v.ofLp ⬝ᵥ v.ofLp)⁻¹ • v.ofLp, by
      rw [Matrix.mulVecLin_apply, mulVec_outerSelf_vec, dotProduct_smul, smul_eq_mul,
        inv_mul_cancel₀ hdot_ne, one_smul]⟩)
  rw [map_smul, Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hnv)), Matrix.rank, hrange,
    finrank_span_singleton hv_lp]

/-- Spectral properties of a normalized rank-one symmetric outer product
`M = (‖v‖ ^ 2)⁻¹ • outerSelf v` for any nonzero `v : EuclideanSpace ℝ ι`: `M` is rank-one, PSD,
trace-one, has unique nonzero eigenvalue `1`, and every unit eigenvector of eigenvalue `1` equals
`± ‖v‖⁻¹ • v`. -/
theorem unitOuterSelf_spectral_props {ι : Type*} [Fintype ι] {v : EuclideanSpace ℝ ι}
    (hv : v ≠ 0) :
    let M : Matrix.SymmFrobenius ι := (‖v‖ ^ 2)⁻¹ • Matrix.SymmFrobenius.outerSelf v
    M.toMatrix.rank = 1 ∧
      M.toMatrix.PosSemidef ∧
      M.toMatrix.trace = 1 ∧
      M.toMatrix.mulVec (‖v‖⁻¹ • v.ofLp) = ‖v‖⁻¹ • v.ofLp ∧
      (∀ μ : ℝ, μ ≠ 0 →
        ((∃ u : ι → ℝ, u ≠ 0 ∧ M.toMatrix.mulVec u = μ • u) ↔ μ = 1)) ∧
      ∀ h : EuclideanSpace ℝ ι, ‖h‖ = 1 → M.toMatrix.mulVec h.ofLp = h.ofLp →
        h = ‖v‖⁻¹ • v ∨ h = -(‖v‖⁻¹ • v) := by
  dsimp only
  let M : Matrix.SymmFrobenius ι := (‖v‖ ^ 2)⁻¹ • Matrix.SymmFrobenius.outerSelf v
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hnv
  have hmul : ∀ u : ι → ℝ, M.toMatrix.mulVec u = ((‖v‖ ^ 2)⁻¹ * (v.ofLp ⬝ᵥ u)) • v.ofLp :=
    fun u ↦ by
      dsimp only [M]
      rw [map_smul, Matrix.smul_mulVec, mulVec_outerSelf_vec, smul_smul]
  have heig_v : M.toMatrix.mulVec (‖v‖⁻¹ • v.ofLp) = ‖v‖⁻¹ • v.ofLp := by
    rw [hmul, dotProduct_smul, smul_eq_mul, dotProduct_ofLp_self]
    congr 1
    field_simp
  refine ⟨rank_unitOuterSelf hv, ?_, ?_, heig_v, fun μ hμ ↦ ⟨?_, ?_⟩, fun h hh_norm hh_eig ↦ ?_⟩
  · rw [map_smul]
    exact (Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf v).smul (inv_nonneg.mpr hnv2.le)
  · rw [map_smul, Matrix.trace_smul, trace_outerSelf_eq_norm_sq, smul_eq_mul,
      inv_mul_cancel₀ hnv2.ne']
  · rintro ⟨u, hu_ne, hu_eig⟩
    rw [hmul] at hu_eig
    have hdot_ne : v.ofLp ⬝ᵥ u ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero, zero_smul] at hu_eig
      exact hu_ne ((smul_eq_zero.mp hu_eig.symm).resolve_left hμ)
    have hdot_eq := congrArg (fun w ↦ v.ofLp ⬝ᵥ w) hu_eig
    simp only [dotProduct_smul, smul_eq_mul, dotProduct_ofLp_self] at hdot_eq
    have h1 : (‖v‖ ^ 2)⁻¹ * (v.ofLp ⬝ᵥ u) * ‖v‖ ^ 2 = v.ofLp ⬝ᵥ u := by field_simp
    rw [h1] at hdot_eq
    exact mul_right_cancel₀ hdot_ne (by linarith)
  · rintro rfl
    refine ⟨‖v‖⁻¹ • v.ofLp, smul_ne_zero (inv_ne_zero hnv.ne')
      (fun h0 ↦ hv ((WithLp.ofLp_eq_zero 2).mp h0)), ?_⟩
    rw [one_smul]
    exact heig_v
  · rw [hmul] at hh_eig
    let c : ℝ := (‖v‖ ^ 2)⁻¹ * (v.ofLp ⬝ᵥ h.ofLp)
    have hh_eq : h = c • v := by
      ext i
      exact (congrFun hh_eig i).symm
    have hc_sq : c ^ 2 = (‖v‖⁻¹) ^ 2 := by
      have hn : ‖c • v‖ = 1 := hh_eq ▸ hh_norm
      rw [norm_smul, Real.norm_eq_abs] at hn
      have habs : |c| = ‖v‖⁻¹ := by
        calc |c| = |c| * ‖v‖ * ‖v‖⁻¹ := by field_simp
          _ = 1 * ‖v‖⁻¹ := by rw [hn]
          _ = ‖v‖⁻¹ := one_mul _
      rw [← sq_abs c, habs]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc_sq with hc1 | hc2
    · exact Or.inl (by rw [hh_eq, hc1])
    · exact Or.inr (by rw [hh_eq, hc2, neg_smul])

-- Corollary 1 (`\label{cor:ray:recover}`)
-- Source: \label{cor:ray:recover}, \eqref{eq:ray:atomic-tk-Mk}
/-- **Spectral recovery of weights and atoms**: given `1 ≤ d` and decomposition pairs `(t k, M k)`
matching the rank-one moment ray decomposition up to a permutation `σ: Equiv.Perm (Fin s)`, each
`M k`
is rank-one PSD of trace `1` with unique nonzero eigenvalue `1`, and every unit eigenvector
`h: EuclideanSpace ℝ (BoundedMultiIndex n d)` of `M k` with eigenvalue `1` has nonzero degree-zero
entry and recovers the full monomial vector `m_d(z (σ k))`, every atom coordinate `z (σ k) j`, and
the squared weight `(w (σ k)) ^ 2 = t k * (h.ofLp (zeroBoundedMultiIndex n d)) ^ 2`. -/
theorem recover_weights_and_atoms_from_rayDecomp {n d s : ℕ} (hd : 1 ≤ d)
    {w : Fin s → ℝ} {z : Fin s → Fin n → ℝ}
    {t : Fin s → ℝ} {M : Fin s → Matrix.SymmFrobenius (BoundedMultiIndex n d)}
    {σ : Equiv.Perm (Fin s)}
    (hspec : ∀ k : Fin s,
      t k = (w (σ k)) ^ 2 * ‖inhomogMonomialVecLp d (z (σ k))‖ ^ 2 ∧
      M k = (‖inhomogMonomialVecLp d (z (σ k))‖ ^ 2)⁻¹ •
        Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (z (σ k))))
    (k : Fin s) :
    (M k).toMatrix.rank = 1 ∧
      (M k).toMatrix.PosSemidef ∧
      (M k).toMatrix.trace = 1 ∧
      (M k).toMatrix.mulVec ((‖inhomogMonomialVecLp d (z (σ k))‖)⁻¹ •
          inhomogMonomialVec d (z (σ k))) =
        (‖inhomogMonomialVecLp d (z (σ k))‖)⁻¹ • inhomogMonomialVec d (z (σ k)) ∧
      (∀ μ : ℝ, μ ≠ 0 →
        ((∃ v : BoundedMultiIndex n d → ℝ, v ≠ 0 ∧ (M k).toMatrix.mulVec v = μ • v) ↔ μ = 1)) ∧
      ∀ h : EuclideanSpace ℝ (BoundedMultiIndex n d),
        ‖h‖ = 1 → (M k).toMatrix.mulVec h.ofLp = h.ofLp →
          h.ofLp (zeroBoundedMultiIndex n d) ≠ 0 ∧
          (h.ofLp (zeroBoundedMultiIndex n d))⁻¹ • h.ofLp = inhomogMonomialVec d (z (σ k)) ∧
          (∀ j : Fin n,
            (h.ofLp (zeroBoundedMultiIndex n d))⁻¹ * h.ofLp (unitBoundedMultiIndex hd j) =
              z (σ k) j) ∧
          t k * (h.ofLp (zeroBoundedMultiIndex n d)) ^ 2 = (w (σ k)) ^ 2 := by
  let v := inhomogMonomialVecLp d (z (σ k))
  have hv_ne : v ≠ 0 := inhomogMonomialVecLp_ne_zero d (z (σ k))
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  obtain ⟨htk, hMk⟩ := hspec k
  obtain ⟨hrank, hpsd, htr, heig_v, huniq_eig, heig_vec⟩ := unitOuterSelf_spectral_props hv_ne
  rw [← hMk] at hrank hpsd htr heig_v huniq_eig heig_vec
  refine ⟨hrank, hpsd, htr, heig_v, huniq_eig, fun h hh_norm hh_eig ↦ ?_⟩
  have hv0 : v.ofLp (zeroBoundedMultiIndex n d) = 1 := inhomogMonomialVec_zeroBoundedMultiIndex d _
  have hcases := heig_vec h hh_norm hh_eig
  have hrecover : ∀ ε : ℝ, ε ^ 2 = 1 → h = (ε * ‖v‖⁻¹) • v →
      h.ofLp (zeroBoundedMultiIndex n d) ≠ 0 ∧
      (h.ofLp (zeroBoundedMultiIndex n d))⁻¹ • h.ofLp = inhomogMonomialVec d (z (σ k)) ∧
      (∀ j : Fin n,
        (h.ofLp (zeroBoundedMultiIndex n d))⁻¹ * h.ofLp (unitBoundedMultiIndex hd j) =
          z (σ k) j) ∧
      t k * (h.ofLp (zeroBoundedMultiIndex n d)) ^ 2 = (w (σ k)) ^ 2 := by
    intro ε hε2 hheq
    have hε_ne : ε ≠ 0 := fun h0 ↦ by rw [h0] at hε2; norm_num at hε2
    have hh0 : h.ofLp (zeroBoundedMultiIndex n d) = ε * ‖v‖⁻¹ := by
      rw [hheq, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hv0, mul_one]
    have hh0_ne : h.ofLp (zeroBoundedMultiIndex n d) ≠ 0 := by
      rw [hh0]; exact mul_ne_zero hε_ne (inv_ne_zero hnv.ne')
    have hvec : (h.ofLp (zeroBoundedMultiIndex n d))⁻¹ • h.ofLp =
        inhomogMonomialVec d (z (σ k)) := by
      rw [hh0, hheq, WithLp.ofLp_smul, smul_smul,
        inv_mul_cancel₀ (mul_ne_zero hε_ne (inv_ne_zero hnv.ne')), one_smul]
      rfl
    refine ⟨hh0_ne, hvec, fun j ↦ ?_, ?_⟩
    · have hj := congrFun hvec (unitBoundedMultiIndex hd j)
      simpa only [Pi.smul_apply, smul_eq_mul, inhomogMonomialVec_unitBoundedMultiIndex] using hj
    · rw [htk, hh0]
      calc (w (σ k)) ^ 2 * ‖v‖ ^ 2 * (ε * ‖v‖⁻¹) ^ 2
          = (w (σ k)) ^ 2 * ε ^ 2 * (‖v‖ ^ 2 * (‖v‖ ^ 2)⁻¹) := by ring
        _ = (w (σ k)) ^ 2 := by rw [hε2, mul_inv_cancel₀ (sq_pos_of_pos hnv).ne']; ring
  rcases hcases with hpos | hneg
  · exact hrecover 1 (by norm_num) (by simpa only [one_mul] using hpos)
  · exact hrecover (-1) (by norm_num) (by rw [hneg, neg_one_mul, neg_smul])

/-- Concrete unit eigenvector selected from `M.isHermitian_toMatrix.eigenvectorBasis` at an index
attaining `maxEigenvalue M.toMatrix M.isHermitian_toMatrix` (returns `0` if the index type is
empty). -/
noncomputable def recoverUnitEigenvector {ι : Type*} [Fintype ι]
    (M : Matrix.SymmFrobenius ι) : EuclideanSpace ℝ ι := by
  classical
  exact if hne : Nonempty ι then
    let hM := M.isHermitian_toMatrix
    have hex : ∃ i : ι, hM.eigenvalues i = maxEigenvalue M.toMatrix hM := by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr hne)
        hM.eigenvalues
      refine ⟨i, hi.symm.trans ?_⟩
      change Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hne) hM.eigenvalues =
        (if h : Nonempty ι then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr h) hM.eigenvalues
          else 0)
      rw [dite_eq_left hne]
    hM.eigenvectorBasis hex.choose
  else 0

/-- Concrete recovered squared weight `t_k * (h_k)_0 ^ 2` from unit-eigenvector normalization. -/
noncomputable def recoverWeightSq {n d : ℕ} (t : ℝ)
    (M : Matrix.SymmFrobenius (BoundedMultiIndex n d)) : ℝ :=
  t * ((recoverUnitEigenvector M).ofLp (zeroBoundedMultiIndex n d)) ^ 2

/-- Definitional formula for `recoverWeightSq`. -/
lemma recoverWeightSq_def {n d : ℕ} (t : ℝ)
    (M : Matrix.SymmFrobenius (BoundedMultiIndex n d)) :
    recoverWeightSq t M =
      t * ((recoverUnitEigenvector M).ofLp (zeroBoundedMultiIndex n d)) ^ 2 := rfl

/-- Concrete recovered atom vector `z_k ∈ ℝ^n` from the degree-one entries of
`(h_k)_0⁻¹ • h_k`. -/
noncomputable def recoverAtom {n d : ℕ} (hd : 1 ≤ d)
    (M : Matrix.SymmFrobenius (BoundedMultiIndex n d)) : Fin n → ℝ :=
  fun j ↦ ((recoverUnitEigenvector M).ofLp (zeroBoundedMultiIndex n d))⁻¹ *
    (recoverUnitEigenvector M).ofLp (unitBoundedMultiIndex hd j)

/-- Definitional formula for `recoverAtom`. -/
lemma recoverAtom_def {n d : ℕ} (hd : 1 ≤ d)
    (M : Matrix.SymmFrobenius (BoundedMultiIndex n d)) :
    recoverAtom hd M = fun j ↦ ((recoverUnitEigenvector M).ofLp (zeroBoundedMultiIndex n d))⁻¹ *
      (recoverUnitEigenvector M).ofLp (unitBoundedMultiIndex hd j) := rfl

/-- On any normalized rank-one symmetric outer product `M = (‖v‖^2)⁻¹ • outerSelf v` (`v ≠ 0`),
`recoverUnitEigenvector M` has unit Euclidean norm and satisfies `M.toMatrix *ᵥ h = h`. -/
theorem recoverUnitEigenvector_spec_of_unitOuterSelf {ι : Type*} [Fintype ι]
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    let M : Matrix.SymmFrobenius ι := (‖v‖ ^ 2)⁻¹ • Matrix.SymmFrobenius.outerSelf v
    ‖recoverUnitEigenvector M‖ = 1 ∧
      M.toMatrix.mulVec (recoverUnitEigenvector M).ofLp = (recoverUnitEigenvector M).ofLp := by
  classical
  dsimp only
  let M : Matrix.SymmFrobenius ι := (‖v‖ ^ 2)⁻¹ • Matrix.SymmFrobenius.outerSelf v
  have hne : Nonempty ι := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hv (Subsingleton.elim v 0)
  let hM := M.isHermitian_toMatrix
  have hex : ∃ i : ι, hM.eigenvalues i = maxEigenvalue M.toMatrix hM := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr hne)
      hM.eigenvalues
    refine ⟨i, hi.symm.trans ?_⟩
    change Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hne) hM.eigenvalues =
      (if h : Nonempty ι then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr h) hM.eigenvalues
        else 0)
    rw [dite_eq_left hne]
  have hrec : recoverUnitEigenvector M = hM.eigenvectorBasis hex.choose := by
    change (if h : Nonempty ι then _ else 0) = _
    rw [dite_eq_left hne]
  rw [hrec]
  let i₀ : ι := hex.choose
  have hi₀ : hM.eigenvalues i₀ = maxEigenvalue M.toMatrix hM := hex.choose_spec
  have hnorm : ‖hM.eigenvectorBasis i₀‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i₀
  have hmax_eq_one : maxEigenvalue M.toMatrix hM = 1 := by
    obtain ⟨-, hpsd, htr, -, huniq_eig, -⟩ := unitOuterSelf_spectral_props hv
    have heig_nn : ∀ i : ι, 0 ≤ hM.eigenvalues i := hpsd.eigenvalues_nonneg
    have hlam_ge : ∃ i : ι, hM.eigenvalues i ≠ 0 := by
      by_contra! hall
      have htr0 : M.toMatrix.trace = 0 := by
        rw [show M.toMatrix.trace = ∑ i, hM.eigenvalues i by
          simpa using hM.trace_eq_sum_eigenvalues]
        exact Finset.sum_eq_zero fun i _ ↦ hall i
      linarith
    obtain ⟨i₁, hi₁⟩ := hlam_ge
    have hi₁_pos : 0 < hM.eigenvalues i₁ := lt_of_le_of_ne (heig_nn i₁) hi₁.symm
    have hmax_pos : 0 < maxEigenvalue M.toMatrix hM := by
      have hle : hM.eigenvalues i₁ ≤ maxEigenvalue M.toMatrix hM := by
        change hM.eigenvalues i₁ ≤ (if h : Nonempty ι then
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr h) hM.eigenvalues else 0)
        rw [dite_eq_left hne]
        exact Finset.le_sup' hM.eigenvalues (Finset.mem_univ i₁)
      exact hi₁_pos.trans_le hle
    have hbi_ne : (hM.eigenvectorBasis i₀).ofLp ≠ 0 := fun h0 ↦ by
      have h1 := hnorm
      rw [(WithLp.ofLp_eq_zero 2).mp h0, norm_zero] at h1
      exact zero_ne_one h1
    exact (huniq_eig (maxEigenvalue M.toMatrix hM) hmax_pos.ne').mp
      ⟨(hM.eigenvectorBasis i₀).ofLp, hbi_ne, by rw [hM.mulVec_eigenvectorBasis, hi₀]⟩
  have hi₀_one : hM.eigenvalues i₀ = 1 := hi₀.trans hmax_eq_one
  refine ⟨hnorm, ?_⟩
  change M.toMatrix.mulVec (hM.eigenvectorBasis i₀).ofLp = (hM.eigenvectorBasis i₀).ofLp
  rw [hM.mulVec_eigenvectorBasis, hi₀_one, one_smul]

/-- Exact squared-weight recovery by `recoverWeightSq` under the hypotheses from unit-eigenvector
normalization. -/
theorem recoverWeightSq_eq {n d s : ℕ} (hd : 1 ≤ d)
    {w : Fin s → ℝ} {z : Fin s → Fin n → ℝ}
    {t : Fin s → ℝ} {M : Fin s → Matrix.SymmFrobenius (BoundedMultiIndex n d)}
    {σ : Equiv.Perm (Fin s)}
    (hspec : ∀ k : Fin s,
      t k = (w (σ k)) ^ 2 * ‖inhomogMonomialVecLp d (z (σ k))‖ ^ 2 ∧
      M k = (‖inhomogMonomialVecLp d (z (σ k))‖ ^ 2)⁻¹ •
        Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (z (σ k))))
    (k : Fin s) :
    recoverWeightSq (t k) (M k) = (w (σ k)) ^ 2 := by
  have hrec := recoverUnitEigenvector_spec_of_unitOuterSelf
    (inhomogMonomialVecLp_ne_zero d (z (σ k)))
  rw [← (hspec k).2] at hrec
  exact ((recover_weights_and_atoms_from_rayDecomp hd hspec k).2.2.2.2.2
    (recoverUnitEigenvector (M k)) hrec.1 hrec.2).2.2.2

/-- Exact atom recovery by `recoverAtom` under the hypotheses from unit-eigenvector normalization.
-/
theorem recoverAtom_eq {n d s : ℕ} (hd : 1 ≤ d)
    {w : Fin s → ℝ} {z : Fin s → Fin n → ℝ}
    {t : Fin s → ℝ} {M : Fin s → Matrix.SymmFrobenius (BoundedMultiIndex n d)}
    {σ : Equiv.Perm (Fin s)}
    (hspec : ∀ k : Fin s,
      t k = (w (σ k)) ^ 2 * ‖inhomogMonomialVecLp d (z (σ k))‖ ^ 2 ∧
      M k = (‖inhomogMonomialVecLp d (z (σ k))‖ ^ 2)⁻¹ •
        Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (z (σ k))))
    (k : Fin s) :
    recoverAtom hd (M k) = z (σ k) := by
  have hrec := recoverUnitEigenvector_spec_of_unitOuterSelf
    (inhomogMonomialVecLp_ne_zero d (z (σ k)))
  rw [← (hspec k).2] at hrec
  funext j
  exact ((recover_weights_and_atoms_from_rayDecomp hd hspec k).2.2.2.2.2
    (recoverUnitEigenvector (M k)) hrec.1 hrec.2).2.2.1 j

end SpectralRecovery

end Papers.arxiv_2605_06854
