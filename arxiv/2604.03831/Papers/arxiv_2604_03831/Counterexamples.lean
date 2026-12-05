module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravindran Kannan, Kijun Shin, David
   Woodruff, "SVD Provably Denoises Nearest Neighbor Data", arXiv:2604.03831,
   https://arxiv.org/abs/2604.03831. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2604_03831.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2604_03831.LowerBounds
import Papers.arxiv_2604_03831.SubspaceMeasurability
import Papers.arxiv_2604_03831.TermLemmas

/-!
# Swapped-Half Counterexample and Shared Counterexample Helpers (`arXiv:2604.03831`)

Provides public, unconditional proofs under standard Lean axioms of:

* Shared Gaussian-shift Pinsker (`measureReal_pi_shift_sub_le`), coordinate-subspace rank and
  singular-value lower bounds (`coordSubspace`, `rank_eq_and_kthSingVal_ge_of_lower_bound`), and
  row-permutation symmetry bounds (`prob_proj_single_ge_le_of_row_symm`) reused by
  `LargeEpsCounterexample.lean` and `Witnesses.lean`.
* **Swapped-half counterexample** (`corollary_sigma_limit_literal_counterexample`): disproves the
  literal statement of Corollary 2.8 (`main.tex:268`, paired with Lemma 2.1 at
  `main.tex:188,193`) in `arXiv:2604.03831`, where `s_k(B^{(1)})` appears in the noise threshold
  for estimating first-half distances using `U^{(2)}`.
-/

public section

namespace Papers.arxiv_2604_03831

open MeasureTheory ProbabilityTheory InformationTheory Matrix.OrderedSVD Real Set Filter
open scoped ENNReal NNReal Matrix RealInnerProductSpace

/-! ### Section 1: Shared KL Shift, Coordinate-Subspace, and Row-Symmetry Infrastructure -/

section SharedInfrastructure

private theorem toEuclideanLin_mul_ce {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin r)) :
    Matrix.toEuclideanLin (A * B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private theorem toEuclideanLin_one_ce {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin p) (Fin p) ℝ) x = x := by
  ext i
  simp [Matrix.toEuclideanLin]

private theorem toEuclideanLin_single_apply_ce {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (j : Fin q) (i : Fin p) :
    (Matrix.toEuclideanLin M (EuclideanSpace.single j (1 : ℝ))).ofLp i = M i j := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    EuclideanSpace.single, PiLp.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl; simp [hl]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem norm_toEuclideanLin_unitary_ce {p : ℕ} (U : Matrix.unitaryGroup (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    ‖Matrix.toEuclideanLin (U : Matrix (Fin p) (Fin p) ℝ) x‖ = ‖x‖ := by
  have hU : (U : Matrix (Fin p) (Fin p) ℝ)ᴴ * (U : Matrix (Fin p) (Fin p) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  have hsq : ‖Matrix.toEuclideanLin (U : Matrix (Fin p) (Fin p) ℝ) x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have h1 : ∑ i : Fin p, ‖(Matrix.toEuclideanLin (U : Matrix (Fin p) (Fin p) ℝ) x).ofLp i‖ ^ 2 =
        ∑ j : Fin p, ∑ l : Fin p,
          ((U : Matrix (Fin p) (Fin p) ℝ)ᴴ * (U : Matrix (Fin p) (Fin p) ℝ)) j l *
            (x.ofLp j * x.ofLp l) := by
      let M : Matrix (Fin p) (Fin p) ℝ := U
      change ∑ i : Fin p, ‖(M *ᵥ x.ofLp) i‖ ^ 2 =
        ∑ j : Fin p, ∑ l : Fin p, (Mᴴ * M) j l * (x.ofLp j * x.ofLp l)
      calc ∑ i : Fin p, ‖(M *ᵥ x.ofLp) i‖ ^ 2
          = ∑ i : Fin p, (∑ j : Fin p, M i j * x.ofLp j) * (∑ l : Fin p, M i l * x.ofLp l) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs, sq]; rfl
        _ = ∑ i : Fin p, ∑ j : Fin p, ∑ l : Fin p, (M i j * M i l) * (x.ofLp j * x.ofLp l) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
        _ = ∑ j : Fin p, ∑ l : Fin p, ∑ i : Fin p, (M i j * M i l) * (x.ofLp j * x.ofLp l) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        _ = ∑ j : Fin p, ∑ l : Fin p, (Mᴴ * M) j l * (x.ofLp j * x.ofLp l) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            rw [← Finset.sum_mul, Matrix.mul_apply]
            congr 1
    rw [h1, hU]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp [Real.norm_eq_abs, sq]
    · intro l _ hl; simp [hl.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (U : Matrix (Fin p) (Fin p) ℝ) x), norm_nonneg x]

/-- KL-divergence + Pinsker bound for shifting an i.i.d. `N(0, v)` product Gaussian vector by a
deterministic offset `m : ι → ℝ`. -/
theorem measureReal_pi_shift_sub_le {ι : Type*} [Fintype ι]
    (m : ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0) {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    |(Measure.pi fun _ : ι ↦ gaussianReal 0 v).real {f | (fun i ↦ f i + m i) ∈ S} -
      (Measure.pi fun _ : ι ↦ gaussianReal 0 v).real S| ≤
      √((∑ i : ι, m i ^ 2) / (4 * (v : ℝ))) := by
  let μ₀ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 v
  let μ₁ : Measure (ι → ℝ) := Measure.pi fun i : ι ↦ gaussianReal (m i) v
  have hshift_meas : Measurable (fun (f : ι → ℝ) (i : ι) ↦ f i + m i) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).add measurable_const
  have hmap_shift : μ₀.map (fun (f : ι → ℝ) (i : ι) ↦ f i + m i) = μ₁ := by
    have h1d : ∀ i : ι, (gaussianReal 0 v).map (fun x : ℝ ↦ x + m i) = gaussianReal (m i) v :=
      fun i ↦ by simpa using gaussianReal_map_add_const (μ := 0) (v := v) (m i)
    have hsf : ∀ i : ι, SigmaFinite ((gaussianReal 0 v).map (fun x : ℝ ↦ x + m i)) :=
      fun i ↦ by rw [h1d i]; infer_instance
    rw [Measure.pi_map_pi (f := fun i (x : ℝ) ↦ x + m i)
      (fun i ↦ (measurable_id.add measurable_const).aemeasurable)]
    congr 1; funext i; exact h1d i
  have hreal_eq : μ₀.real {f | (fun i ↦ f i + m i) ∈ S} = μ₁.real S := by
    rw [Measure.real_def, Measure.real_def, ← hmap_shift, Measure.map_apply hshift_meas hS]
    rfl
  rw [hreal_eq]
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let me : (ι → ℝ) ≃ᵐ (Fin (Fintype.card ι) → ℝ) := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e
  have hkl_eq_map : klDiv μ₁ μ₀ = klDiv (μ₁.map me) (μ₀.map me) := by
    refine le_antisymm ?_ (klDiv_map_le μ₁ μ₀ me.measurable)
    have h := klDiv_map_le (μ₁.map me) (μ₀.map me) me.symm.measurable
    rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h
  have hmp₁ : μ₁.map me =
      Measure.pi fun j : Fin (Fintype.card ι) ↦ gaussianReal (m (e.symm j)) v := by
    have h := MeasureTheory.measurePreserving_piCongrLeft
      (fun j : Fin (Fintype.card ι) ↦ gaussianReal (m (e.symm j)) v) e
    have hsrc : (Measure.pi fun i : ι ↦ gaussianReal (m (e.symm (e i))) v) = μ₁ := by
      congr 1; funext i; simp
    rw [← hsrc]
    exact h.map_eq
  have hmp₀ : μ₀.map me = Measure.pi fun _ : Fin (Fintype.card ι) ↦ gaussianReal 0 v :=
    (MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin (Fintype.card ι) ↦ gaussianReal 0 v) e).map_eq
  have hvp : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsum_eq : ∑ j : Fin (Fintype.card ι), (m (e.symm j) - 0) ^ 2 = ∑ i : ι, m i ^ 2 := by
    simpa only [sub_zero] using Fintype.sum_equiv e.symm (fun j ↦ m (e.symm j) ^ 2)
      (fun i ↦ m i ^ 2) fun _ ↦ rfl
  have hkl : klDiv μ₁ μ₀ = ENNReal.ofReal ((∑ i : ι, m i ^ 2) / (2 * (v : ℝ))) := by
    rw [hkl_eq_map, hmp₁, hmp₀,
      klDiv_pi_gaussianReal (fun j ↦ m (e.symm j)) (fun _ ↦ 0) hv hv,
      div_self hvp.ne', Real.log_one, hsum_eq]
    simp
  have hD_nn : 0 ≤ (∑ i : ι, m i ^ 2) / (2 * (v : ℝ)) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hacc := (hypothesis_test_accuracy_le_of_klDiv μ₁ μ₀ hD_nn hkl.le hS).1
  refine hacc.trans_eq ?_
  congr 1; ring

/-- Trace identity for orthogonal projections onto finite-dimensional subspaces of `ℝ^d`:
`∑ i : Fin d, ‖U.starProjection e_i‖² = finrank ℝ U`. -/
private theorem sum_sq_norm_starProjection_single_eq_finrank {d : ℕ}
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    ∑ i : Fin d, ‖U.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 =
      (Module.finrank ℝ U : ℝ) := by
  let b := stdOrthonormalBasis ℝ U
  have hnorm_b : ∀ r : Fin (Module.finrank ℝ U), ‖(b r : EuclideanSpace ℝ (Fin d))‖ = 1 :=
    fun r ↦ b.orthonormal.1 r
  have hproj : ∀ i : Fin d,
      ‖U.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 =
        ∑ r : Fin (Module.finrank ℝ U), ((b r : EuclideanSpace ℝ (Fin d)).ofLp i) ^ 2 := by
    intro i
    have hsum : U.starProjection (EuclideanSpace.single i (1 : ℝ)) =
        ∑ r : Fin (Module.finrank ℝ U),
          ((b r : EuclideanSpace ℝ (Fin d)).ofLp i) • (b r : EuclideanSpace ℝ (Fin d)) := by
      have hr := congrArg (fun f ↦ f (EuclideanSpace.single i (1 : ℝ)))
        (OrthonormalBasis.starProjection_eq_sum_rankOne b)
      rw [sum_apply] at hr
      rw [hr]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_right]
    rw [hsum, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single r]
    · rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq, hnorm_b r, one_pow, mul_one, sq]
    · intro s _ hsr
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
      have h0 : ⟪(b r : EuclideanSpace ℝ (Fin d)), (b s : EuclideanSpace ℝ (Fin d))⟫ = 0 :=
        b.orthonormal.2 hsr.symm
      rw [h0, mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hproj]
  rw [Finset.sum_comm]
  have hunit : ∀ r : Fin (Module.finrank ℝ U),
      ∑ i : Fin d, ((b r : EuclideanSpace ℝ (Fin d)).ofLp i) ^ 2 = 1 := by
    intro r
    have h1 : ‖(b r : EuclideanSpace ℝ (Fin d))‖ ^ 2 = 1 := by rw [hnorm_b r, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa only [Real.norm_eq_abs, sq_abs] using h1
  simp [hunit]

/-- Coordinate subspace `span {e_0, ..., e_{k-1}} ⊆ ℝ^d`, characterized by vanishing in all
coordinates `i ≥ k`. -/
def coordSubspace (d k : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) where
  carrier := {v | ∀ i : Fin d, k ≤ i.1 → v.ofLp i = 0}
  add_mem' {a b} ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' i _ := rfl
  smul_mem' c {a} ha i hi := by simp [ha i hi]

theorem mem_coordSubspace {d k : ℕ} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ coordSubspace d k ↔ ∀ i : Fin d, k ≤ i.1 → v.ofLp i = 0 := Iff.rfl

theorem finrank_coordSubspace {d k : ℕ} (hkd : k ≤ d) :
    Module.finrank ℝ (coordSubspace d k) = k := by
  let e : coordSubspace d k ≃ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun v j ↦ v.1.ofLp ⟨j.1, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨WithLp.toLp 2 fun i ↦ if h : i.1 < k then f ⟨i.1, h⟩ else 0, by
        intro i hi; simp [show ¬ i.1 < k by omega]⟩
      left_inv := fun v ↦ by
        apply Subtype.ext; ext i
        by_cases hi : i.1 < k
        · simp [hi]
        · have hv0 : v.1.ofLp i = 0 := v.2 i (by omega)
          simp [hi, hv0]
      right_inv := fun f ↦ by ext j; simp [j.2] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

/-- General rank and `k`-th singular value lower bound on `coordSubspace d k`:
if all columns of `M` lie in `coordSubspace d k` and `s * ‖u‖ ≤ ‖Mᴴ u‖` for all
`u ∈ coordSubspace d k` (`s > 0`), then `M.rank = k` and `s ≤ kthSingVal M k`. -/
theorem rank_eq_and_kthSingVal_ge_of_lower_bound {d m k : ℕ} (hk1 : 1 ≤ k)
    (hkm : k ≤ min d m) {s : ℝ} (hs : 0 < s) (M : Matrix (Fin d) (Fin m) ℝ)
    (hcols : ∀ j : Fin m, WithLp.toLp 2 (fun i ↦ M i j) ∈ coordSubspace d k)
    (hlb : ∀ u ∈ coordSubspace d k, s * ‖u‖ ≤ ‖Matrix.toEuclideanLin Mᴴ u‖) :
    M.rank = k ∧ s ≤ kthSingVal M k := by
  have hkd : k ≤ d := le_trans hkm (Nat.min_le_left d m)
  have hrange_le : LinearMap.range (Matrix.toEuclideanLin M) ≤ coordSubspace d k := by
    rintro _ ⟨x, rfl⟩; exact mem_of_cols_mem hcols x
  have hdim_range : ∀ {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ),
      Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin A)) = A.rank := by
    intro p q A
    have h1 : LinearMap.range (Matrix.toEuclideanLin A) =
        (LinearMap.range (Matrix.mulVecLin A)).map
          (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toLinearMap := by
      ext y; simp only [LinearMap.mem_range, Submodule.mem_map]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨Matrix.mulVec A x.ofLp, ⟨x.ofLp, rfl⟩, hx⟩,
        fun ⟨_, ⟨x, rfl⟩, hy⟩ ↦ ⟨WithLp.toLp 2 x, hy⟩⟩
    rw [h1, LinearEquiv.finrank_map_eq]; rfl
  have hrank_le : M.rank ≤ k := by
    rw [← hdim_range M]
    exact (Submodule.finrank_mono hrange_le).trans_eq (finrank_coordSubspace hkd)
  have hinj : Function.Injective ((Matrix.toEuclideanLin Mᴴ).domRestrict (coordSubspace d k)) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h0 : Matrix.toEuclideanLin Mᴴ u.1 = 0 := hu
    have hle := hlb u.1 u.2
    rw [h0, norm_zero] at hle
    exact Subtype.ext (norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _)))
  have hrank_ge : k ≤ M.rank := by
    have h1 : k ≤ Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin Mᴴ)) := by
      rw [← finrank_coordSubspace hkd, ← LinearMap.finrank_range_of_inj hinj]
      refine Submodule.finrank_mono ?_
      rintro _ ⟨u, rfl⟩; exact ⟨u.1, rfl⟩
    rw [hdim_range Mᴴ, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.rank_transpose] at h1
    exact h1
  have hrank : M.rank = k := le_antisymm hrank_le hrank_ge
  refine ⟨hrank, ?_⟩
  obtain ⟨U_M, V_M, hsvd⟩ := exists_svd_factorization M
  have hsvd' : M = (U_M : Matrix (Fin d) (Fin d) ℝ) * rectDiag d m (singVal M) *
      (V_M : Matrix (Fin m) (Fin m) ℝ)ᴴ := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hsvd
  have hU_unit : (U_M : Matrix (Fin d) (Fin d) ℝ)ᴴ * (U_M : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U_M.2
  have hV_unit : (V_M : Matrix (Fin m) (Fin m) ℝ)ᴴ * (V_M : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp V_M.2
  let ek_d : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨k - 1, by omega⟩ (1 : ℝ)
  let ek_m : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨k - 1, by omega⟩ (1 : ℝ)
  let uk : EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanLin (U_M : Matrix (Fin d) (Fin d) ℝ) ek_d
  let vk : EuclideanSpace ℝ (Fin m) :=
    Matrix.toEuclideanLin (V_M : Matrix (Fin m) (Fin m) ℝ) ek_m
  have hsk_pos : 0 < kthSingVal M k := (kthSingVal_pos_iff M hk1).mpr hrank.ge
  have hsk_eq : kthSingVal M k = singVal M ⟨k - 1, by omega⟩ := kthSingVal_eq_singVal M hk1 hkm
  have hMvk : Matrix.toEuclideanLin M vk = kthSingVal M k • uk := by
    rw [hsk_eq]
    conv_lhs => rw [hsvd']
    rw [toEuclideanLin_mul_ce, toEuclideanLin_mul_ce]
    have hVv : Matrix.toEuclideanLin (V_M : Matrix (Fin m) (Fin m) ℝ)ᴴ vk = ek_m := by
      dsimp only [vk]
      rw [← toEuclideanLin_mul_ce, hV_unit, toEuclideanLin_one_ce]
    rw [hVv]
    have hDek : Matrix.toEuclideanLin (rectDiag d m (singVal M)) ek_m =
        singVal M ⟨k - 1, by omega⟩ • ek_d := by
      ext i
      dsimp only [ek_m]
      rw [toEuclideanLin_single_apply_ce]
      simp only [ek_d, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
      by_cases hi : i = ⟨k - 1, by omega⟩
      · subst hi
        rw [rectDiag_apply_of_eq d m (singVal M) rfl]; simp
      · have hne : i.1 ≠ (⟨k - 1, by omega⟩ : Fin m).1 := fun h ↦ hi (Fin.ext h)
        rw [rectDiag_apply_of_ne d m (singVal M) hne]; simp [hi]
    rw [hDek, map_smul]
  have huk_mem : uk ∈ coordSubspace d k := by
    have hmem_Mvk : Matrix.toEuclideanLin M vk ∈ coordSubspace d k := hrange_le ⟨vk, rfl⟩
    rw [hMvk] at hmem_Mvk
    have hsm := (coordSubspace d k).smul_mem (kthSingVal M k)⁻¹ hmem_Mvk
    rwa [smul_smul, inv_mul_cancel₀ hsk_pos.ne', one_smul] at hsm
  have huk_norm : ‖uk‖ = 1 := by
    dsimp only [uk]; rw [norm_toEuclideanLin_unitary_ce]
    simp [ek_d]
  have hMhuk : Matrix.toEuclideanLin Mᴴ uk = kthSingVal M k • vk := by
    have hMh : Mᴴ = (V_M : Matrix (Fin m) (Fin m) ℝ) *
        (rectDiag d m (singVal M))ᴴ * (U_M : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
      conv_lhs => rw [hsvd']
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hMh, toEuclideanLin_mul_ce, toEuclideanLin_mul_ce, hsk_eq]
    have hUu : Matrix.toEuclideanLin (U_M : Matrix (Fin d) (Fin d) ℝ)ᴴ uk = ek_d := by
      dsimp only [uk]
      rw [← toEuclideanLin_mul_ce, hU_unit, toEuclideanLin_one_ce]
    rw [hUu]
    have hDhek : Matrix.toEuclideanLin (rectDiag d m (singVal M))ᴴ ek_d =
        singVal M ⟨k - 1, by omega⟩ • ek_m := by
      ext j
      dsimp only [ek_d]
      rw [toEuclideanLin_single_apply_ce]
      simp only [ek_m, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
        Matrix.conjTranspose_apply, star_trivial]
      by_cases hj : j = ⟨k - 1, by omega⟩
      · subst hj
        rw [rectDiag_apply_of_eq d m (singVal M) rfl]; simp
      · have hne : (⟨k - 1, by omega⟩ : Fin d).1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
        rw [rectDiag_apply_of_ne d m (singVal M) hne]; simp [hj]
    rw [hDhek, map_smul]
  have hMhuk_norm : ‖Matrix.toEuclideanLin Mᴴ uk‖ = kthSingVal M k := by
    rw [hMhuk, norm_smul, Real.norm_eq_abs, abs_of_pos hsk_pos, norm_toEuclideanLin_unitary_ce]
    simp [ek_m]
  have hbound := hlb uk huk_mem
  rw [huk_norm, mul_one, hMhuk_norm] at hbound
  exact hbound

private def swapPermMat {d : ℕ} (a b : Fin d) : Matrix.unitaryGroup (Fin d) ℝ :=
  ⟨Matrix.of fun i j ↦ if Equiv.swap a b i = j then (1 : ℝ) else 0, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [Finset.sum_eq_single (Equiv.swap a b i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro r _ hr
      have hne : Equiv.swap a b r ≠ i := fun h ↦ hr (by rw [← h, Equiv.swap_apply_self])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

private theorem swapPermMat_mul_apply {d m : ℕ} (a b : Fin d) (A : Matrix (Fin d) (Fin m) ℝ)
    (i : Fin d) (j : Fin m) :
    ((swapPermMat a b : Matrix (Fin d) (Fin d) ℝ) * A) i j = A (Equiv.swap a b i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap a b i)]
  · simp [swapPermMat]
  · intro r _ hr; simp [swapPermMat, hr.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Shared row-permutation symmetry + indicator-sum Markov bound:
if `B₀ : Matrix (Fin d) (Fin m) ℝ` vanishes on all rows in a nonempty finset `I ⊆ Fin d`, then
under i.i.d. `N(0, σ²)` noise `E`, for any `i₀ ∈ I` and `τ > 0`,
`Pr[τ ≤ ‖P_{U(B₀ + E)} e_{i₀}‖²] ≤ k / (τ * |I|)`. -/
theorem prob_proj_single_ge_le_of_row_symm {d m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ min d m)
    {σ : ℝ} (hσ : 0 < σ) (B₀ : Matrix (Fin d) (Fin m) ℝ)
    (I : Finset (Fin d)) (hI_ne : I.Nonempty)
    (hB₀_zero : ∀ i ∈ I, ∀ j : Fin m, B₀ i j = 0)
    {i₀ : Fin d} (hi₀ : i₀ ∈ I) {τ : ℝ} (hτ : 0 < τ) :
    (Measure.pi fun _ : Fin d × Fin m ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real
      {f | τ ≤ ‖(topLeftSingularSubspace
          (B₀ + Matrix.of fun i j ↦ f (i, j)) k hkm).starProjection
        (EuclideanSpace.single i₀ (1 : ℝ))‖ ^ 2} ≤
      (k : ℝ) / (τ * (I.card : ℝ)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have : (v : ℝ) = 0 := congrArg NNReal.toReal h
    change σ ^ 2 = 0 at this
    nlinarith
  let μ : Measure (Fin d × Fin m → ℝ) := Measure.pi fun _ : Fin d × Fin m ↦ gaussianReal 0 v
  let A_of : (Fin d × Fin m → ℝ) → Matrix (Fin d) (Fin m) ℝ :=
    fun f ↦ B₀ + Matrix.of fun i j ↦ f (i, j)
  have hm_A : Measurable A_of := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    measurable_const.add (measurable_pi_apply ((i, j) : Fin d × Fin m))
  let S : Fin d → Set (Fin d × Fin m → ℝ) := fun i ↦
    {f | τ ≤ ‖Matrix.toEuclideanLin (topLeftProjMeas k hkm (A_of f))
      (EuclideanSpace.single i (1 : ℝ))‖ ^ 2}
  have hm_S : ∀ i : Fin d, MeasurableSet (S i) := fun i ↦ by
    have hm_vec : Measurable (fun f : Fin d × Fin m → ℝ ↦
        Matrix.toEuclideanLin (topLeftProjMeas k hkm (A_of f))
          (EuclideanSpace.single i (1 : ℝ))) := by
      refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun r ↦ ?_)
      have hcoord : (fun f : Fin d × Fin m → ℝ ↦
          (Matrix.toEuclideanLin (topLeftProjMeas k hkm (A_of f))
            (EuclideanSpace.single i (1 : ℝ))).ofLp r) =
          fun f ↦ topLeftProjMeas k hkm (A_of f) r i := funext fun f ↦ by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      change Measurable (fun f : Fin d × Fin m → ℝ ↦
        (Matrix.toEuclideanLin (topLeftProjMeas k hkm (A_of f))
          (EuclideanSpace.single i (1 : ℝ))).ofLp r)
      rw [hcoord]
      exact (measurable_pi_apply i).comp ((measurable_pi_apply r).comp
        ((measurable_topLeftProjMeas hkm).comp hm_A))
    exact measurableSet_le measurable_const (hm_vec.norm.pow_const 2)
  let N_bad : Set (Fin d × Fin m → ℝ) :=
    {f | ¬ kthSingVal (A_of f) (k + 1) < kthSingVal (A_of f) k}
  have hN_zero : μ N_bad = 0 := ae_kthSingVal_lt hk1 hkm B₀ hv
  have hsub_orig :
      {f | τ ≤ ‖(topLeftSingularSubspace (A_of f) k hkm).starProjection
        (EuclideanSpace.single i₀ (1 : ℝ))‖ ^ 2} ⊆ S i₀ ∪ N_bad := by
    intro f hf
    by_cases hgap : f ∈ N_bad
    · exact Or.inr hgap
    · left
      have hlt : kthSingVal (A_of f) (k + 1) < kthSingVal (A_of f) k := by
        simpa only [N_bad, Set.mem_ofPred_eq, not_not] using hgap
      simp only [S, Set.mem_ofPred_eq, topLeftProjMeas_of_lt hkm hlt, topLeftProj_eq,
        toEuclideanLin_orthProjMatrix, ContinuousLinearMap.coe_coe]
      exact hf
  have horig_le : μ.real {f | τ ≤ ‖(topLeftSingularSubspace (A_of f) k hkm).starProjection
        (EuclideanSpace.single i₀ (1 : ℝ))‖ ^ 2} ≤ μ.real (S i₀) := by
    have hunion : μ.real (S i₀ ∪ N_bad) ≤ μ.real (S i₀) := by
      have h1 := measureReal_union_le (μ := μ) (S i₀) N_bad
      have h2 : μ.real N_bad = 0 := by rw [Measure.real_def, hN_zero, ENNReal.toReal_zero]
      linarith
    exact (measureReal_mono hsub_orig).trans hunion
  have hsymm : ∀ i ∈ I, μ.real (S i) = μ.real (S i₀) := by
    intro i hi
    let sw := Equiv.swap i₀ i
    let Pmat := swapPermMat i₀ i
    let e_idx : Fin d × Fin m ≃ Fin d × Fin m := Equiv.prodCongr sw (Equiv.refl (Fin m))
    let swapF : (Fin d × Fin m → ℝ) ≃ᵐ (Fin d × Fin m → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e_idx
    have hmp : MeasurePreserving swapF μ μ :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ gaussianReal 0 v) e_idx
    have hA_swap : ∀ f : Fin d × Fin m → ℝ,
        A_of (swapF f) = (Pmat : Matrix (Fin d) (Fin d) ℝ) * A_of f := by
      intro f; ext r c
      rw [swapPermMat_mul_apply]
      change B₀ r c + swapF f (r, c) = B₀ (sw r) c + f (sw r, c)
      have hB_eq : B₀ r c = B₀ (sw r) c := by
        by_cases hr0 : r = i₀
        · rw [hr0]; simp [sw, hB₀_zero i₀ hi₀ c, hB₀_zero i hi c]
        · by_cases hri : r = i
          · rw [hri]; simp [sw, hB₀_zero i₀ hi₀ c, hB₀_zero i hi c]
          · simp [sw, Equiv.swap_apply_of_ne_of_ne hr0 hri]
      have hf_eq : swapF f (r, c) = f (sw r, c) := by
        have h1 : (r, c) = e_idx (sw r, c) := by simp [e_idx, sw]
        conv_lhs => rw [h1]
        exact Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) e_idx f (sw r, c)
      rw [hB_eq, hf_eq]
    have hae_eq : ∀ f : Fin d × Fin m → ℝ, f ∉ N_bad → (swapF f ∈ S i₀ ↔ f ∈ S i) := by
      intro f hf_gap
      have hlt : kthSingVal (A_of f) (k + 1) < kthSingVal (A_of f) k := by
        simpa only [N_bad, Set.mem_ofPred_eq, not_not] using hf_gap
      have hsing_eq : ∀ q, 0 < q → kthSingVal ((Pmat : Matrix (Fin d) (Fin d) ℝ) * A_of f) q =
          kthSingVal (A_of f) q := fun q hq0 ↦ by
        by_cases hq : q ≤ min d m
        · rw [kthSingVal_eq_singVal _ hq0 hq, kthSingVal_eq_singVal _ hq0 hq]
          exact singVal_unitary_mul (A_of f) Pmat ⟨q - 1, by omega⟩
        · rw [kthSingVal_eq_zero_of_gt _ (by omega), kthSingVal_eq_zero_of_gt _ (by omega)]
      have hlt' : kthSingVal (A_of (swapF f)) (k + 1) < kthSingVal (A_of (swapF f)) k := by
        rw [hA_swap f, hsing_eq (k + 1) (by omega), hsing_eq k (by omega)]; exact hlt
      have hP_sym : (Pmat : Matrix (Fin d) (Fin d) ℝ)ᴴ = (Pmat : Matrix (Fin d) (Fin d) ℝ) := by
        ext r c
        simp only [Pmat, swapPermMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
        by_cases h1 : Equiv.swap i₀ i c = r
        · have h2 : Equiv.swap i₀ i r = c := by rw [← h1, Equiv.swap_apply_self]
          simp [h1, h2]
        · have h2 : Equiv.swap i₀ i r ≠ c := fun hc ↦ h1 (by rw [← hc, Equiv.swap_apply_self])
          simp [h1, h2]
      have hP_sq : (Pmat : Matrix (Fin d) (Fin d) ℝ) * (Pmat : Matrix (Fin d) (Fin d) ℝ) = 1 := by
        have h : (Pmat : Matrix (Fin d) (Fin d) ℝ)ᴴ * (Pmat : Matrix (Fin d) (Fin d) ℝ) = 1 :=
          Matrix.mem_unitaryGroup_iff'.mp Pmat.2
        rwa [hP_sym] at h
      have hP_norm : ∀ x : EuclideanSpace ℝ (Fin d),
          ‖Matrix.toEuclideanLin (Pmat : Matrix (Fin d) (Fin d) ℝ) x‖ = ‖x‖ :=
        norm_toEuclideanLin_unitary_ce Pmat
      let eP : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
        { toLinearEquiv := LinearEquiv.ofLinearMap
            (Matrix.toEuclideanLin (Pmat : Matrix (Fin d) (Fin d) ℝ))
            (Matrix.toEuclideanLin (Pmat : Matrix (Fin d) (Fin d) ℝ))
            (by ext x; rw [LinearMap.comp_apply, ← toEuclideanLin_mul_ce, hP_sq,
              toEuclideanLin_one_ce, LinearMap.id_apply])
            (by ext x; rw [LinearMap.comp_apply, ← toEuclideanLin_mul_ce, hP_sq,
              toEuclideanLin_one_ce, LinearMap.id_apply])
          norm_map' := hP_norm }
      have heP_app : ∀ x, eP x = Matrix.toEuclideanLin (Pmat : Matrix (Fin d) (Fin d) ℝ) x :=
        fun _ ↦ rfl
      have heP_lm : ∀ x, eP.toLinearMap x = eP x := fun _ ↦ rfl
      set U := topLeftSingularSubspace (A_of f) k hkm
      set W := topRightSingularSubspace (A_of f) k hkm
      have hspec := topSingularSubspacePair_spec (A_of f) hkm
      have hpair_map : IsTopSingularSubspacePair
          ((Pmat : Matrix (Fin d) (Fin d) ℝ) * A_of f) k (U.map eP.toLinearMap) W := by
        refine ⟨?_, ?_, hspec.2.2.1, ?_, ?_, ?_, ?_⟩
        · rw [isSingularSubspacePair_iff]
          have hsp := (isSingularSubspacePair_iff _ _ _).mp hspec.1
          refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
          · rw [toEuclideanLin_mul_ce]
            exact ⟨Matrix.toEuclideanLin (A_of f) x, hsp.1 x hx, rfl⟩
          · obtain ⟨u, hu, rfl⟩ := hy
            rw [Matrix.conjTranspose_mul, hP_sym, toEuclideanLin_mul_ce, heP_lm, ← heP_app]
            have hee : eP (eP u) = u := eP.toLinearEquiv.left_inv u
            rw [hee]; exact hsp.2 u hu
        · rw [LinearEquiv.finrank_map_eq, hspec.2.1]
        · intro x hx
          rw [hsing_eq k (by omega), toEuclideanLin_mul_ce, hP_norm]
          exact hspec.2.2.2.1 x hx
        · rintro _ ⟨u, hu, rfl⟩
          rw [hsing_eq k (by omega), Matrix.conjTranspose_mul, hP_sym, toEuclideanLin_mul_ce,
            heP_lm, ← heP_app]
          have hee : eP (eP u) = u := eP.toLinearEquiv.left_inv u
          rw [hee, eP.norm_map]
          exact hspec.2.2.2.2.1 u hu
        · intro x hx
          rw [hsing_eq (k + 1) (by omega), toEuclideanLin_mul_ce, hP_norm]
          exact hspec.2.2.2.2.2.1 x hx
        · intro y hy
          rw [hsing_eq (k + 1) (by omega), Matrix.conjTranspose_mul, hP_sym, toEuclideanLin_mul_ce,
            ← heP_app]
          have hey_orth : eP y ∈ Uᗮ := by
            rw [Submodule.mem_orthogonal]
            intro u hu
            have h0 := (Submodule.mem_orthogonal _ _).mp hy (eP u) ⟨u, hu, rfl⟩
            have hee : eP (eP u) = u := eP.toLinearEquiv.left_inv u
            rw [← eP.inner_map_map, hee] at h0
            exact h0
          have hbd := hspec.2.2.2.2.2.2 (eP y) hey_orth
          rwa [eP.norm_map] at hbd
      have hU_eq : topLeftSingularSubspace (A_of (swapF f)) k hkm = U.map eP.toLinearMap := by
        rw [hA_swap f]
        exact (isTopSingularSubspacePair_unique_of_gap
          (topSingularSubspacePair_spec ((Pmat : Matrix (Fin d) (Fin d) ℝ) * A_of f) hkm)
          hpair_map (by rw [hsing_eq (k + 1) (by omega), hsing_eq k (by omega)]; exact hlt)).1
      have heP_ei : eP (EuclideanSpace.single i₀ (1 : ℝ)) = EuclideanSpace.single i (1 : ℝ) := by
        ext r
        rw [heP_app, toEuclideanLin_single_apply_ce]
        simp only [Pmat, swapPermMat, Matrix.of_apply, EuclideanSpace.single, PiLp.single_apply]
        by_cases hr : r = i
        · subst hr; simp
        · have hne : Equiv.swap i₀ i r ≠ i₀ := fun h ↦ hr (by
            have := congrArg (Equiv.swap i₀ i) h; simpa using this)
          simp [hne, hr]
      have hproj_eq : (U.map eP.toLinearMap).starProjection (EuclideanSpace.single i₀ (1 : ℝ)) =
          eP (U.starProjection (EuclideanSpace.single i (1 : ℝ))) := by
        have hmem : eP (U.starProjection (EuclideanSpace.single i (1 : ℝ))) ∈
            U.map eP.toLinearMap := ⟨_, U.starProjection_apply_mem _, rfl⟩
        have horth : ∀ z ∈ U.map eP.toLinearMap,
            ⟪EuclideanSpace.single i₀ (1 : ℝ) -
              eP (U.starProjection (EuclideanSpace.single i (1 : ℝ))), z⟫ = 0 := by
          rintro _ ⟨u, hu, rfl⟩
          have hee : eP (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single i₀ (1 : ℝ) := by
            rw [← heP_ei]; exact eP.toLinearEquiv.left_inv _
          rw [heP_lm, ← hee, ← map_sub, eP.inner_map_map]
          exact (Submodule.mem_orthogonal' U _).mp (U.sub_starProjection_mem_orthogonal _) u hu
        have hdiff_mem : (U.map eP.toLinearMap).starProjection (EuclideanSpace.single i₀ (1 : ℝ)) -
            eP (U.starProjection (EuclideanSpace.single i (1 : ℝ))) ∈ U.map eP.toLinearMap :=
          Submodule.sub_mem _ ((U.map eP.toLinearMap).starProjection_apply_mem _) hmem
        have h0 : ⟪(U.map eP.toLinearMap).starProjection (EuclideanSpace.single i₀ (1 : ℝ)) -
              eP (U.starProjection (EuclideanSpace.single i (1 : ℝ))),
            (U.map eP.toLinearMap).starProjection (EuclideanSpace.single i₀ (1 : ℝ)) -
              eP (U.starProjection (EuclideanSpace.single i (1 : ℝ)))⟫ = 0 := by
          have h1 := (Submodule.mem_orthogonal' _ _).mp
            ((U.map eP.toLinearMap).sub_starProjection_mem_orthogonal
              (EuclideanSpace.single i₀ (1 : ℝ))) _ hdiff_mem
          have h2 := horth _ hdiff_mem
          have hd_eq : (EuclideanSpace.single i₀ (1 : ℝ) -
                eP (U.starProjection (EuclideanSpace.single i (1 : ℝ)))) -
              (EuclideanSpace.single i₀ (1 : ℝ) -
                (U.map eP.toLinearMap).starProjection (EuclideanSpace.single i₀ (1 : ℝ))) =
              (U.map eP.toLinearMap).starProjection (EuclideanSpace.single i₀ (1 : ℝ)) -
                eP (U.starProjection (EuclideanSpace.single i (1 : ℝ))) := by abel
          calc ⟪_, _⟫
              = ⟪(EuclideanSpace.single i₀ (1 : ℝ) -
                    eP (U.starProjection (EuclideanSpace.single i (1 : ℝ)))) -
                  (EuclideanSpace.single i₀ (1 : ℝ) -
                    (U.map eP.toLinearMap).starProjection (EuclideanSpace.single i₀ (1 : ℝ))),
                  _⟫ := by rw [hd_eq]
            _ = _ - _ := inner_sub_left _ _ _
            _ = 0 := by rw [h2, h1, sub_self]
        exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
      simp only [S, Set.mem_ofPred_eq, topLeftProjMeas_of_lt hkm hlt',
        topLeftProjMeas_of_lt hkm hlt, topLeftProj_eq, toEuclideanLin_orthProjMatrix,
        ContinuousLinearMap.coe_coe, hU_eq, hproj_eq, eP.norm_map]
      rfl
    have hpre : μ.real (swapF ⁻¹' S i₀) = μ.real (S i₀) := by
      rw [Measure.real_def, Measure.real_def, hmp.measure_preimage (hm_S i₀).nullMeasurableSet]
    rw [← hpre]
    have hae_set : (swapF ⁻¹' S i₀ : Set _) =ᵐ[μ] S i := by
      rw [MeasureTheory.ae_eq_set]
      have hsub1 : (swapF ⁻¹' S i₀) \ S i ⊆ N_bad := fun f hf ↦ by
        by_contra hn; exact hf.2 ((hae_eq f hn).mp hf.1)
      have hsub2 : S i \ (swapF ⁻¹' S i₀) ⊆ N_bad := fun f hf ↦ by
        by_contra hn; exact hf.2 ((hae_eq f hn).mpr hf.1)
      exact ⟨measure_mono_null hsub1 hN_zero, measure_mono_null hsub2 hN_zero⟩
    rw [Measure.real_def, Measure.real_def, measure_congr hae_set]
  have hpt : ∀ f : Fin d × Fin m → ℝ,
      ∑ i ∈ I, (S i).indicator (fun _ ↦ (1 : ℝ)) f ≤ (k : ℝ) / τ := by
    intro f
    obtain ⟨U, hdimU, hUeq⟩ := exists_subspace_eq_topLeftProjMeas hkm (A_of f)
    have hmul_le : τ * (∑ i ∈ I, (S i).indicator (fun _ ↦ (1 : ℝ)) f) ≤ (k : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ i ∈ I, τ * (S i).indicator (fun _ ↦ (1 : ℝ)) f
          ≤ ∑ i ∈ I, ‖U.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            by_cases hfi : f ∈ S i
            · simp only [Set.indicator_of_mem hfi, mul_one]
              simpa only [S, Set.mem_ofPred_eq, hUeq, toEuclideanLin_orthProjMatrix,
                ContinuousLinearMap.coe_coe] using hfi
            · simp only [Set.indicator_of_notMem hfi, mul_zero]; positivity
        _ ≤ ∑ i : Fin d, ‖U.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        _ = (k : ℝ) := by rw [sum_sq_norm_starProjection_single_eq_finrank, hdimU]
    rw [le_div_iff₀ hτ, mul_comm]; exact hmul_le
  have hint_ind : ∀ i ∈ I, Integrable ((S i).indicator (fun _ ↦ (1 : ℝ))) μ := fun i _ ↦
    (integrable_const (1 : ℝ)).indicator (hm_S i)
  have hcard_mul : (I.card : ℝ) * μ.real (S i₀) ≤ (k : ℝ) / τ := by
    calc (I.card : ℝ) * μ.real (S i₀)
        = ∑ i ∈ I, μ.real (S i) := by
          rw [Finset.sum_congr rfl hsymm, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i ∈ I, ∫ f, (S i).indicator (fun _ ↦ (1 : ℝ)) f ∂μ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_indicator_const (1 : ℝ) (hm_S i), smul_eq_mul, mul_one]
      _ = ∫ f, (∑ i ∈ I, (S i).indicator (fun _ ↦ (1 : ℝ)) f) ∂μ :=
          (MeasureTheory.integral_finsetSum I hint_ind).symm
      _ ≤ ∫ _f, ((k : ℝ) / τ) ∂μ :=
          integral_mono (MeasureTheory.integrable_finsetSum I hint_ind) (integrable_const _) hpt
      _ = (k : ℝ) / τ := by simp
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI_ne.card_pos
  have hfinal : μ.real (S i₀) ≤ (k : ℝ) / (τ * (I.card : ℝ)) := by
    rw [le_div_iff₀ (mul_pos hτ hcard_pos)]
    have hmul := (le_div_iff₀ hτ).mp hcard_mul
    linarith
  exact horig_le.trans hfinal

end SharedInfrastructure

/-! ### Section 2: Counterexample to Literal Swapped-Half Corollary 2.8 (`main.tex:188,193,268`) -/

section SwappedHalfCounterexample

private def ce1Matrix (δ : ℝ) : Matrix (Fin 16) (Fin (2 * 8 + 1)) ℝ :=
  Matrix.of fun i j ↦
    if j.1 < 3 then (if i.1 = j.1 then 1 else 0)
    else if j.1 < 8 then (if i.1 = 0 then 1 else 0)
    else if j.1 < 11 then (if i.1 = j.1 - 8 then δ else 0)
    else 0

private theorem ce1Matrix_cols_mem (δ : ℝ) (j : Fin (2 * 8 + 1)) :
    WithLp.toLp 2 (fun i ↦ ce1Matrix δ i j) ∈ coordSubspace 16 3 := by
  intro i hi
  change ce1Matrix δ i j = 0
  simp only [ce1Matrix, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

private theorem ce1Matrix_firstHalf_spec (δ : ℝ) :
    (firstHalfData (ce1Matrix δ)).rank = 3 ∧
      (1 : ℝ) ≤ kthSingVal (firstHalfData (ce1Matrix δ)) 3 := by
  refine rank_eq_and_kthSingVal_ge_of_lower_bound (by omega) (by omega) zero_lt_one
    (firstHalfData (ce1Matrix δ)) (cols_mem_firstHalfData (ce1Matrix_cols_mem δ)) ?_
  intro u hu
  have hsq : ‖u‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (firstHalfData (ce1Matrix δ))ᴴ u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hcol : ∀ r : Fin 3,
        (Matrix.toEuclideanLin (firstHalfData (ce1Matrix δ))ᴴ u).ofLp ⟨r.1, by omega⟩ =
          u.ofLp ⟨r.1, by omega⟩ := fun r ↦ by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.conjTranspose_apply, star_trivial, firstHalfData_apply, ce1Matrix, Matrix.of_apply]
      rw [Finset.sum_eq_single (⟨r.1, by omega⟩ : Fin 16)]
      · simp [r.2]
      · intro i _ hi
        have hne : i.1 ≠ r.1 := fun h ↦ hi (Fin.ext h)
        simp [r.2, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hu_sum : ∑ i : Fin 16, ‖u.ofLp i‖ ^ 2 = ∑ r : Fin 3, ‖u.ofLp ⟨r.1, by omega⟩‖ ^ 2 := by
      have hcast : (16 : ℕ) = 3 + 13 := rfl
      trans ∑ i : Fin (3 + 13), ‖u.ofLp ⟨i.1, by omega⟩‖ ^ 2
      · exact Fintype.sum_equiv (finCongr hcast) _ _ fun _ ↦ rfl
      · rw [Fin.sum_univ_add]
        have h0 : ∑ i : Fin 13, ‖u.ofLp ⟨(Fin.natAdd 3 i).1, by omega⟩‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [hu ⟨(Fin.natAdd 3 i).1, by omega⟩ (by simp [Fin.val_natAdd])]; simp
        rw [h0, add_zero]; rfl
    have hrhs_ge : ∑ r : Fin 3, ‖u.ofLp ⟨r.1, by omega⟩‖ ^ 2 ≤
        ∑ j : Fin 8, ‖(Matrix.toEuclideanLin (firstHalfData (ce1Matrix δ))ᴴ u).ofLp j‖ ^ 2 := by
      have hcast : (8 : ℕ) = 3 + 5 := rfl
      have hsplit : ∑ j : Fin 8,
            ‖(Matrix.toEuclideanLin (firstHalfData (ce1Matrix δ))ᴴ u).ofLp j‖ ^ 2 =
          (∑ r : Fin 3,
            ‖(Matrix.toEuclideanLin (firstHalfData (ce1Matrix δ))ᴴ u).ofLp ⟨r.1, by omega⟩‖ ^ 2) +
          (∑ r : Fin 5,
            ‖(Matrix.toEuclideanLin (firstHalfData (ce1Matrix δ))ᴴ u).ofLp
              ⟨3 + r.1, by omega⟩‖ ^ 2) := by
        trans ∑ j : Fin (3 + 5),
            ‖(Matrix.toEuclideanLin (firstHalfData (ce1Matrix δ))ᴴ u).ofLp ⟨j.1, by omega⟩‖ ^ 2
        · exact Fintype.sum_equiv (finCongr hcast) _ _ fun _ ↦ rfl
        · rw [Fin.sum_univ_add]; rfl
      rw [hsplit]
      have hnn : 0 ≤ ∑ r : Fin 5,
          ‖(Matrix.toEuclideanLin (firstHalfData (ce1Matrix δ))ᴴ u).ofLp
            ⟨3 + r.1, by omega⟩‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have heq : ∑ r : Fin 3,
            ‖(Matrix.toEuclideanLin (firstHalfData (ce1Matrix δ))ᴴ u).ofLp ⟨r.1, by omega⟩‖ ^ 2 =
          ∑ r : Fin 3, ‖u.ofLp ⟨r.1, by omega⟩‖ ^ 2 :=
        Finset.sum_congr rfl fun r _ ↦ by rw [hcol r]
      linarith
    linarith
  nlinarith [norm_nonneg u, norm_nonneg (Matrix.toEuclideanLin (firstHalfData (ce1Matrix δ))ᴴ u)]

private theorem ce1Matrix_secondHalf_rank {δ : ℝ} (hδ : 0 < δ) :
    (secondHalfData (ce1Matrix δ)).rank = 3 := by
  refine (rank_eq_and_kthSingVal_ge_of_lower_bound (by omega) (by omega) hδ
    (secondHalfData (ce1Matrix δ)) (cols_mem_secondHalfData (ce1Matrix_cols_mem δ)) ?_).1
  intro u hu
  have hsq : (δ * ‖u‖) ^ 2 ≤ ‖Matrix.toEuclideanLin (secondHalfData (ce1Matrix δ))ᴴ u‖ ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    have hcol : ∀ r : Fin 3,
        (Matrix.toEuclideanLin (secondHalfData (ce1Matrix δ))ᴴ u).ofLp ⟨r.1, by omega⟩ =
          δ * u.ofLp ⟨r.1, by omega⟩ := fun r ↦ by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.conjTranspose_apply, star_trivial, secondHalfData_apply, ce1Matrix, Matrix.of_apply]
      rw [Finset.sum_eq_single (⟨r.1, by omega⟩ : Fin 16)]
      · have h0 : ¬ r.1 + 8 < 3 ∧ ¬ r.1 + 8 < 8 ∧ r.1 + 8 < 11 := by omega
        simp [h0]
      · intro i _ hi
        have h0 : ¬ r.1 + 8 < 3 ∧ ¬ r.1 + 8 < 8 ∧ r.1 + 8 < 11 := by omega
        have hne : i.1 ≠ r.1 := fun h ↦ hi (Fin.ext h)
        simp [h0, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hu_sum : ∑ i : Fin 16, δ ^ 2 * ‖u.ofLp i‖ ^ 2 =
        ∑ r : Fin 3, δ ^ 2 * ‖u.ofLp ⟨r.1, by omega⟩‖ ^ 2 := by
      have hcast : (16 : ℕ) = 3 + 13 := rfl
      trans ∑ i : Fin (3 + 13), δ ^ 2 * ‖u.ofLp ⟨i.1, by omega⟩‖ ^ 2
      · exact Fintype.sum_equiv (finCongr hcast) _ _ fun _ ↦ rfl
      · rw [Fin.sum_univ_add]
        have h0 : ∑ i : Fin 13, δ ^ 2 * ‖u.ofLp ⟨(Fin.natAdd 3 i).1, by omega⟩‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [hu ⟨(Fin.natAdd 3 i).1, by omega⟩ (by simp [Fin.val_natAdd])]; simp
        rw [h0, add_zero]; rfl
    have hrhs_ge : ∑ r : Fin 3, δ ^ 2 * ‖u.ofLp ⟨r.1, by omega⟩‖ ^ 2 ≤
        ∑ j : Fin 8, ‖(Matrix.toEuclideanLin (secondHalfData (ce1Matrix δ))ᴴ u).ofLp j‖ ^ 2 := by
      have hcast : (8 : ℕ) = 3 + 5 := rfl
      have hsplit : ∑ j : Fin 8,
            ‖(Matrix.toEuclideanLin (secondHalfData (ce1Matrix δ))ᴴ u).ofLp j‖ ^ 2 =
          (∑ r : Fin 3,
            ‖(Matrix.toEuclideanLin (secondHalfData (ce1Matrix δ))ᴴ u).ofLp ⟨r.1, by omega⟩‖ ^ 2) +
          (∑ r : Fin 5,
            ‖(Matrix.toEuclideanLin (secondHalfData (ce1Matrix δ))ᴴ u).ofLp
              ⟨3 + r.1, by omega⟩‖ ^ 2) := by
        trans ∑ j : Fin (3 + 5),
            ‖(Matrix.toEuclideanLin (secondHalfData (ce1Matrix δ))ᴴ u).ofLp ⟨j.1, by omega⟩‖ ^ 2
        · exact Fintype.sum_equiv (finCongr hcast) _ _ fun _ ↦ rfl
        · rw [Fin.sum_univ_add]; rfl
      rw [hsplit]
      have hnn : 0 ≤ ∑ r : Fin 5,
          ‖(Matrix.toEuclideanLin (secondHalfData (ce1Matrix δ))ᴴ u).ofLp
            ⟨3 + r.1, by omega⟩‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have heq : ∑ r : Fin 3,
            ‖(Matrix.toEuclideanLin (secondHalfData (ce1Matrix δ))ᴴ u).ofLp ⟨r.1, by omega⟩‖ ^ 2 =
          ∑ r : Fin 3, δ ^ 2 * ‖u.ofLp ⟨r.1, by omega⟩‖ ^ 2 :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [hcol r, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs, sq_abs,
            Real.norm_eq_abs, sq_abs]
      linarith
    linarith
  nlinarith [mul_nonneg hδ.le (norm_nonneg u),
    norm_nonneg (Matrix.toEuclideanLin (secondHalfData (ce1Matrix δ))ᴴ u)]

/-- **Public Disproof of Literal Corollary 2.8 (`main.tex:268`, paired with Lemma 2.1 at
`main.tex:188,193`)**:
there exists a non-degenerate instance (`n = 16`, `d = 16`, `k = 3 ≥ ln 16`, `ε = 1`, `σ = 1 / 300`,
both data halves of exact rank `3`, all columns in a `3`-dimensional subspace `V`) satisfying the
literal noise threshold of `main.tex:268` with `s_k(B^{(1)})`, for which the claimed
`[(1 - ε/3) ‖B^{(1)} x_j‖², (1 + ε/3) ‖B^{(1)} x_j‖²]` event holds with probability strictly less
than `1 - 1 / (2 n)` (in fact `< 1 / 2 < 31 / 32`). -/
theorem corollary_sigma_limit_literal_counterexample :
    ∃ (d m k : ℕ) (hkm : k ≤ min d m)
      (ε σ : ℝ)
      (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
      (B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ),
      2 ≤ m ∧ d ≤ 2 * m ∧ 1 ≤ k ∧ 0 < ε ∧ 0 < σ ∧
      Real.log ((2 * m : ℕ) : ℝ) ≤ (k : ℝ) ∧
      Module.finrank ℝ V = k ∧
      (∀ j : Fin (2 * m + 1), WithLp.toLp 2 (fun i ↦ B i j) ∈ V) ∧
      (firstHalfData B).rank = k ∧
      (secondHalfData B).rank = k ∧
      (∀ j : Fin m,
        σ ≤ min
          (√(ε / 240) * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ /
            ((k : ℝ) * Real.log ((2 * m : ℕ) : ℝ)) ^ (1 / 4 : ℝ))
          (min
            (ε * kthSingVal (firstHalfData B) k / (75 * √((2 * m : ℕ) : ℝ)))
            (ε * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ /
              (36 * √(Real.log ((2 * m : ℕ) : ℝ)))))) ∧
      HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
        (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P ∧
      P.real {w | ∀ j : Fin m,
        (1 - ε / 3) * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ ^ 2 ≤
          ‖(topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
            (Matrix.toEuclideanLin (firstHalf (B + C w)) (diffVec m j))‖ ^ 2 -
          2 * (k : ℝ) * σ ^ 2 ∧
        ‖(topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
          (Matrix.toEuclideanLin (firstHalf (B + C w)) (diffVec m j))‖ ^ 2 -
          2 * (k : ℝ) * σ ^ 2 ≤
          (1 + ε / 3) * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ ^ 2} <
        1 - 1 / (2 * ((2 * m : ℕ) : ℝ)) := by
  let δ : ℝ := 1 / 10000
  let σ : ℝ := 1 / 300
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hσ : (0 : ℝ) < σ := by norm_num [σ]
  have hv : v ≠ 0 := by
    intro h
    have : (v : ℝ) = 0 := congrArg NNReal.toReal h
    change σ ^ 2 = 0 at this
    nlinarith
  let B : Matrix (Fin 16) (Fin (2 * 8 + 1)) ℝ := ce1Matrix δ
  let B₀ : Matrix (Fin 16) (Fin (2 * 8 + 1)) ℝ := ce1Matrix 0
  let Ω := Fin 16 × Fin (2 * 8 + 1) → ℝ
  let P : Measure Ω := Measure.pi fun _ : Fin 16 × Fin (2 * 8 + 1) ↦ gaussianReal 0 v
  let C : Ω → Matrix (Fin 16) (Fin (2 * 8 + 1)) ℝ := fun w ↦ Matrix.of fun i j ↦ w (i, j)
  have hC : HasLaw (fun w (p : Fin 16 × Fin (2 * 8 + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin 16 × Fin (2 * 8 + 1) ↦ gaussianReal 0 v) P :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hlog16_le : Real.log ((2 * 8 : ℕ) : ℝ) ≤ (3 : ℕ) := by
    have h16 : Real.log ((2 * 8 : ℕ) : ℝ) = 4 * Real.log 2 := by
      rw [show ((2 * 8 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [h16]; norm_num; linarith [Real.log_two_lt_d9]
  refine ⟨16, 8, 3, by omega, 1, σ, coordSubspace 16 3, B, Ω, inferInstance, P, C,
    by omega, by omega, by omega, zero_lt_one, hσ, hlog16_le, finrank_coordSubspace (by omega),
    ce1Matrix_cols_mem δ, (ce1Matrix_firstHalf_spec δ).1,
    ce1Matrix_secondHalf_rank (by norm_num [δ]), ?_, hC, ?_⟩
  · have hs3 : (1 : ℝ) ≤ kthSingVal (firstHalfData B) 3 := (ce1Matrix_firstHalf_spec δ).2
    have hnorm1 : ∀ j : Fin 8, ‖Matrix.toEuclideanLin (firstHalf B) (diffVec 8 j)‖ = 1 := by
      intro j
      have hvec : Matrix.toEuclideanLin (firstHalf B) (diffVec 8 j) =
          EuclideanSpace.single (if h : j.1 < 3 then (⟨j.1, by omega⟩ : Fin 16) else 0) (1 : ℝ) :=
        by
        ext i
        rw [toEuclideanLin_firstHalf_diffVec_apply]
        simp only [B, ce1Matrix, Matrix.of_apply, EuclideanSpace.single, PiLp.single_apply]
        have hq : ¬ (2 * 8 < 3) ∧ ¬ (2 * 8 < 8) ∧ ¬ (2 * 8 < 11) := by omega
        simp only [hq, ↓reduceIte, sub_zero, j.2]
        by_cases hj : j.1 < 3
        · simp only [hj, ↓reduceIte, ↓reduceDIte]
          by_cases hij : i = ⟨j.1, by omega⟩
          · subst hij; simp
          · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
            simp [hij, hne]
        · simp only [hj, ↓reduceIte, ↓reduceDIte]
          by_cases hi0 : i = 0
          · subst hi0; simp
          · have hne : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
            simp [hi0, hne]
      rw [hvec]; simp
    have hlog16_pos : 0 < Real.log ((2 * 8 : ℕ) : ℝ) := Real.log_pos (by norm_num)
    intro j
    rw [hnorm1 j]
    refine le_min ?_ (le_min ?_ ?_)
    · have hden_pos : 0 < (((3 : ℕ) : ℝ) * Real.log ((2 * 8 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_pos_of_pos (by positivity) _
      rw [mul_one, le_div_iff₀ hden_pos]
      have hr4 : ((((3 : ℕ) : ℝ) * Real.log ((2 * 8 : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) =
          ((3 : ℕ) : ℝ) * Real.log ((2 * 8 : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have h4 : (σ * (((3 : ℕ) : ℝ) * Real.log ((2 * 8 : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤
          (√(1 / 240 : ℝ)) ^ (4 : ℕ) := by
        rw [mul_pow, hr4]
        have hsq : (√(1 / 240 : ℝ)) ^ (4 : ℕ) = (1 / 240 : ℝ) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]
        rw [hsq]
        have hσ4 : σ ^ 4 = (1 / 300 : ℝ) ^ 4 := rfl
        have hl3 : Real.log ((2 * 8 : ℕ) : ℝ) ≤ 3 := by simpa using hlog16_le
        have h3 : ((3 : ℕ) : ℝ) * Real.log ((2 * 8 : ℕ) : ℝ) ≤ 9 := by
          rw [Nat.cast_ofNat]; linarith
        rw [hσ4]
        calc (1 / 300 : ℝ) ^ 4 * (((3 : ℕ) : ℝ) * Real.log ((2 * 8 : ℕ) : ℝ))
            ≤ (1 / 300 : ℝ) ^ 4 * 9 := mul_le_mul_of_nonneg_left h3 (by norm_num)
          _ ≤ (1 / 240 : ℝ) ^ 2 := by norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (Real.sqrt_nonneg _) h4
    · have hsqrt16 : √((2 * 8 : ℕ) : ℝ) = 4 := by
        rw [show ((2 * 8 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsqrt16, one_mul, le_div_iff₀ (by norm_num : (0 : ℝ) < 75 * 4)]
      dsimp only [σ]; linarith
    · rw [mul_one, le_div_iff₀ (by positivity : (0 : ℝ) < 36 * √(Real.log ((2 * 8 : ℕ) : ℝ)))]
      have hl3 : Real.log ((2 * 8 : ℕ) : ℝ) ≤ 3 := by simpa using hlog16_le
      have hsq : √(Real.log ((2 * 8 : ℕ) : ℝ)) ≤ 2 :=
        (Real.sqrt_le_sqrt (by linarith : Real.log ((2 * 8 : ℕ) : ℝ) ≤ 2 ^ 2)).trans_eq
          (Real.sqrt_sq (by norm_num))
      calc σ * (36 * √(Real.log ((2 * 8 : ℕ) : ℝ)))
          ≤ σ * (36 * 2) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsq (by norm_num)) hσ.le
        _ ≤ 1 := by norm_num [σ]
  · have h16_eq : ((2 * 8 : ℕ) : ℝ) = 16 := by norm_num
    have hBe0 : Matrix.toEuclideanLin (firstHalf B) (diffVec 8 ⟨0, by omega⟩) =
        EuclideanSpace.single (0 : Fin 16) (1 : ℝ) := by
      ext i
      rw [toEuclideanLin_firstHalf_diffVec_apply]
      simp only [B, ce1Matrix, Matrix.of_apply, EuclideanSpace.single, PiLp.single_apply]
      have hq : ¬ (2 * 8 < 3) ∧ ¬ (2 * 8 < 8) ∧ ¬ (2 * 8 < 11) := by omega
      simp only [hq, ↓reduceIte, sub_zero, show (0 : ℕ) < 3 by omega]
      by_cases hi : i = 0
      · subst hi; simp
      · have hne : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp [hi, hne]
    let E_meas : Set Ω :=
      {w | (2 / 3 : ℝ) ≤
        ‖Matrix.toEuclideanLin (topLeftProjMeas 3 (by omega : 3 ≤ min 16 8)
            (secondHalfData (B₀ + C w)))
          (EuclideanSpace.single (0 : Fin 16) (1 : ℝ) +
            Matrix.toEuclideanLin (firstHalf (C w)) (diffVec 8 ⟨0, by omega⟩))‖ ^ 2 -
        2 * (3 : ℝ) * σ ^ 2}
    have hm_E : MeasurableSet E_meas := by
      have hm_A2 : Measurable (fun w : Ω ↦ secondHalfData (B₀ + C w)) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
          have hfun : (fun w : Ω ↦ secondHalfData (B₀ + C w) i j) =
              fun w ↦ B₀ i ⟨j.1 + 8, by omega⟩ + w (i, ⟨j.1 + 8, by omega⟩) :=
            funext fun w ↦ by rw [secondHalfData_apply]; rfl
          rw [hfun]
          exact measurable_const.add
            (measurable_pi_apply ((i, ⟨j.1 + 8, by omega⟩) : Fin 16 × Fin (2 * 8 + 1)))
      have hm_z : Measurable (fun w : Ω ↦
          EuclideanSpace.single (0 : Fin 16) (1 : ℝ) +
            Matrix.toEuclideanLin (firstHalf (C w)) (diffVec 8 ⟨0, by omega⟩)) := by
        refine measurable_const.add
          ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_))
        have hcoord : (fun w : Ω ↦ (Matrix.toEuclideanLin (firstHalf (C w))
            (diffVec 8 ⟨0, by omega⟩)).ofLp i) =
            fun w ↦ w (i, ⟨0, by omega⟩) - w (i, ⟨2 * 8, by omega⟩) := funext fun w ↦ by
          rw [toEuclideanLin_firstHalf_diffVec_apply]; rfl
        change Measurable (fun w : Ω ↦ (Matrix.toEuclideanLin (firstHalf (C w))
          (diffVec 8 ⟨0, by omega⟩)).ofLp i)
        rw [hcoord]
        exact (measurable_pi_apply ((i, ⟨0, by omega⟩) : Fin 16 × Fin (2 * 8 + 1))).sub
          (measurable_pi_apply ((i, ⟨2 * 8, by omega⟩) : Fin 16 × Fin (2 * 8 + 1)))
      have hm_vec : Measurable (fun w : Ω ↦
          Matrix.toEuclideanLin (topLeftProjMeas 3 (by omega : 3 ≤ min 16 8)
              (secondHalfData (B₀ + C w)))
            (EuclideanSpace.single (0 : Fin 16) (1 : ℝ) +
              Matrix.toEuclideanLin (firstHalf (C w)) (diffVec 8 ⟨0, by omega⟩))) := by
        refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
        have hsum : (fun w : Ω ↦
            (Matrix.toEuclideanLin (topLeftProjMeas 3 (by omega : 3 ≤ min 16 8)
                (secondHalfData (B₀ + C w)))
              (EuclideanSpace.single (0 : Fin 16) (1 : ℝ) +
                Matrix.toEuclideanLin (firstHalf (C w))
                  (diffVec 8 ⟨0, by omega⟩))).ofLp i) =
            fun w ↦ ∑ r : Fin 16,
              topLeftProjMeas 3 (by omega : 3 ≤ min 16 8) (secondHalfData (B₀ + C w)) i r *
                (EuclideanSpace.single (0 : Fin 16) (1 : ℝ) +
                  Matrix.toEuclideanLin (firstHalf (C w))
                    (diffVec 8 ⟨0, by omega⟩)).ofLp r := by
          ext w; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Pi.single_apply]
        change Measurable (fun w : Ω ↦
          (Matrix.toEuclideanLin (topLeftProjMeas 3 (by omega : 3 ≤ min 16 8)
              (secondHalfData (B₀ + C w)))
            (EuclideanSpace.single (0 : Fin 16) (1 : ℝ) +
              Matrix.toEuclideanLin (firstHalf (C w)) (diffVec 8 ⟨0, by omega⟩))).ofLp i)
        rw [hsum]
        exact Finset.measurable_sum Finset.univ fun r _ ↦
          ((measurable_pi_apply r).comp ((measurable_pi_apply i).comp
            ((measurable_topLeftProjMeas (by omega)).comp hm_A2))).mul
          ((measurable_pi_apply r).comp ((PiLp.continuous_ofLp 2 _).measurable.comp hm_z))
      exact measurableSet_le measurable_const ((hm_vec.norm.pow_const 2).sub measurable_const)
    let shift : Fin 16 × Fin (2 * 8 + 1) → ℝ := fun p ↦ B p.1 p.2 - B₀ p.1 p.2
    have hshift_eq : ∀ w : Ω,
        secondHalfData (B + C w) = secondHalfData (B₀ + C (fun p ↦ w p + shift p)) ∧
        firstHalf (C w) = firstHalf (C (fun p ↦ w p + shift p)) := fun w ↦ by
      constructor
      · ext i j
        rw [secondHalfData_apply, secondHalfData_apply, Matrix.add_apply, Matrix.add_apply]
        change B i ⟨j.1 + 8, by omega⟩ + w (i, ⟨j.1 + 8, by omega⟩) =
          B₀ i ⟨j.1 + 8, by omega⟩ + (w (i, ⟨j.1 + 8, by omega⟩) +
            (B i ⟨j.1 + 8, by omega⟩ - B₀ i ⟨j.1 + 8, by omega⟩))
        ring
      · ext i j
        rw [firstHalf_apply, firstHalf_apply]
        by_cases hj : j.1 < 8
        · simp only [hj, ↓reduceDIte, C, Matrix.of_apply]
          have h0 : shift (i, ⟨j.1, by omega⟩) = 0 := by
            simp only [shift, B, B₀, ce1Matrix, Matrix.of_apply, hj, ↓reduceIte]
            split_ifs <;> ring
          rw [h0, add_zero]
        · simp only [hj, ↓reduceDIte, C, Matrix.of_apply, shift, B, B₀, ce1Matrix]
          have hq : ¬ (2 * 8 < 3) ∧ ¬ (2 * 8 < 8) ∧ ¬ (2 * 8 < 11) := by omega
          simp [hq]
    let N_B : Set Ω := {w | ¬ kthSingVal (secondHalfData (B + C w)) 4 <
      kthSingVal (secondHalfData (B + C w)) 3}
    have hNB_zero : P N_B = 0 := by
      let S_bad : Set (Fin 16 × Fin 8 → ℝ) :=
        {f | ¬ kthSingVal (secondHalfData B + Matrix.of fun i j ↦ f (i, j)) 4 <
          kthSingVal (secondHalfData B + Matrix.of fun i j ↦ f (i, j)) 3}
      have hm_S : MeasurableSet S_bad := by
        have hcont : Continuous (fun f : Fin 16 × Fin 8 → ℝ ↦
            secondHalfData B + Matrix.of fun i j ↦ f (i, j)) :=
          continuous_const.add
            (continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j))
        exact ((isOpen_kthSingVal_gap 16 8 3).preimage hcont).measurableSet.compl
      have hpre : N_B =
          (fun w (p : Fin 16 × Fin 8) ↦ secondHalfData (C w) p.1 p.2) ⁻¹' S_bad := by
        ext w; simp only [N_B, S_bad, Set.mem_preimage, Set.mem_ofPred_eq]
        have heq : secondHalfData (B + C w) =
            secondHalfData B + Matrix.of fun i j ↦ secondHalfData (C w) i j := by
          ext i j; simp [secondHalfData_apply]
        rw [heq]
      rw [hpre, ← Measure.map_apply_of_aemeasurable (hasLaw_secondHalfData hC).aemeasurable hm_S,
        (hasLaw_secondHalfData hC).map_eq]
      exact ae_kthSingVal_lt (by omega) (by omega) (secondHalfData B) hv
    have hsub_E :
        {w | ∀ j : Fin 8,
          (1 - (1 : ℝ) / 3) * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec 8 j)‖ ^ 2 ≤
            ‖(topLeftSingularSubspace (secondHalfData (B + C w)) 3 (by omega)).starProjection
              (Matrix.toEuclideanLin (firstHalf (B + C w)) (diffVec 8 j))‖ ^ 2 -
            2 * (3 : ℝ) * σ ^ 2 ∧
          ‖(topLeftSingularSubspace (secondHalfData (B + C w)) 3 (by omega)).starProjection
            (Matrix.toEuclideanLin (firstHalf (B + C w)) (diffVec 8 j))‖ ^ 2 -
            2 * (3 : ℝ) * σ ^ 2 ≤
            (1 + (1 : ℝ) / 3) * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec 8 j)‖ ^ 2} ⊆
        {w | (fun p ↦ w p + shift p) ∈ E_meas} ∪ N_B := by
      intro w hw
      by_cases hgap : w ∈ N_B
      · exact Or.inr hgap
      · left
        have hlt : kthSingVal (secondHalfData (B + C w)) 4 <
            kthSingVal (secondHalfData (B + C w)) 3 := by
          simpa only [N_B, Set.mem_ofPred_eq, not_not] using hgap
        have h0 := (hw ⟨0, by omega⟩).1
        have hBe0_norm : ‖Matrix.toEuclideanLin (firstHalf B) (diffVec 8 ⟨0, by omega⟩)‖ = 1 := by
          rw [hBe0]; simp
        rw [hBe0_norm, one_pow, mul_one] at h0
        have hadd : Matrix.toEuclideanLin (firstHalf (B + C w)) (diffVec 8 ⟨0, by omega⟩) =
            EuclideanSpace.single (0 : Fin 16) (1 : ℝ) +
              Matrix.toEuclideanLin (firstHalf (C w)) (diffVec 8 ⟨0, by omega⟩) := by
          rw [firstHalf_add, map_add, LinearMap.add_apply, hBe0]
        rw [hadd] at h0
        change (2 / 3 : ℝ) ≤
          ‖Matrix.toEuclideanLin (topLeftProjMeas 3 (by omega : 3 ≤ min 16 8)
              (secondHalfData (B₀ + C (fun p ↦ w p + shift p))))
            (EuclideanSpace.single (0 : Fin 16) (1 : ℝ) +
              Matrix.toEuclideanLin (firstHalf (C (fun p ↦ w p + shift p)))
                (diffVec 8 ⟨0, by omega⟩))‖ ^ 2 -
          2 * (3 : ℝ) * σ ^ 2
        rw [← (hshift_eq w).1, ← (hshift_eq w).2, topLeftProjMeas_of_lt (by omega) hlt,
          topLeftProj_eq, toEuclideanLin_orthProjMatrix]
        dsimp only [ContinuousLinearMap.coe_coe]
        linarith
    have hshift_sum : ∑ p : Fin 16 × Fin (2 * 8 + 1), shift p ^ 2 ≤ 3 * δ ^ 2 := by
      have hterm : ∀ p : Fin 16 × Fin (2 * 8 + 1),
          shift p ^ 2 ≤ if p.2.1 = 8 ∨ p.2.1 = 9 ∨ p.2.1 = 10 then
            (if p.1.1 = p.2.1 - 8 then δ ^ 2 else 0) else 0 := fun ⟨i, j⟩ ↦ by
        simp only [shift, B, B₀, ce1Matrix, Matrix.of_apply]
        split_ifs <;> first | omega | norm_num [δ]
      refine (Finset.sum_le_sum fun p _ ↦ hterm p).trans_eq ?_
      rw [Fintype.sum_prod_type]
      have hrow : ∀ i : Fin 16,
          ∑ j : Fin (2 * 8 + 1), (if j.1 = 8 ∨ j.1 = 9 ∨ j.1 = 10 then
              if i.1 = j.1 - 8 then δ ^ 2 else 0 else 0) =
            if i.1 < 3 then δ ^ 2 else 0 := fun i ↦ by
        by_cases hi : i.1 < 3
        · rw [Finset.sum_eq_single (⟨i.1 + 8, by omega⟩ : Fin (2 * 8 + 1))]
          · have hcases : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
            rcases hcases with h | h | h <;> simp [h]
          · intro j _ hj
            split_ifs with h1 h2
            · exfalso; apply hj; apply Fin.ext; dsimp only; omega
            · rfl
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hi, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with h1 h2
          · omega
          · rfl
          · rfl
      simp_rw [hrow]
      have hcast : (16 : ℕ) = 3 + 13 := rfl
      trans ∑ i : Fin (3 + 13), if i.1 < 3 then δ ^ 2 else 0
      · exact Fintype.sum_equiv (finCongr hcast) _ _ fun _ ↦ rfl
      · rw [Fin.sum_univ_add]
        have h1 : ∑ i : Fin 3, (if (Fin.castAdd 13 i).1 < 3 then δ ^ 2 else 0) = 3 * δ ^ 2 := by
          simp [Fin.val_castAdd]
        have h2 : ∑ i : Fin 13, (if (Fin.natAdd 3 i).1 < 3 then δ ^ 2 else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            have : ¬ (3 + i.1 < 3) := by omega
            simp [Fin.val_natAdd, this]
        rw [h1, h2, add_zero]
    have hshift_bd : P.real {w | (fun p ↦ w p + shift p) ∈ E_meas} ≤ P.real E_meas + 1 / 20 := by
      have hpin := (abs_le.mp (measureReal_pi_shift_sub_le shift hv hm_E)).2
      have hsqrt :
          √((∑ p : Fin 16 × Fin (2 * 8 + 1), shift p ^ 2) / (4 * (v : ℝ))) ≤ 1 / 20 := by
        have hsq :
            (∑ p : Fin 16 × Fin (2 * 8 + 1), shift p ^ 2) / (4 * (v : ℝ)) ≤ (1 / 20 : ℝ) ^ 2 := by
          have hv_eq : (v : ℝ) = σ ^ 2 := rfl
          rw [hv_eq, div_le_iff₀ (by positivity : 0 < 4 * σ ^ 2)]
          have h3 : 3 * δ ^ 2 ≤ (1 / 20 : ℝ) ^ 2 * (4 * σ ^ 2) := by norm_num [δ, σ]
          exact hshift_sum.trans h3
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))
      linarith
    have hB0_sec : secondHalfData B₀ = 0 := by
      ext i j; rw [secondHalfData_apply]
      simp only [B₀, ce1Matrix, Matrix.of_apply, Matrix.zero_apply]
      split_ifs <;> first | rfl | omega
    let N_B0 : Set Ω := {w | ¬ kthSingVal (secondHalfData (B₀ + C w)) 4 <
      kthSingVal (secondHalfData (B₀ + C w)) 3}
    have hNB0_zero : P N_B0 = 0 := by
      let S_bad : Set (Fin 16 × Fin 8 → ℝ) :=
        {f | ¬ kthSingVal (secondHalfData B₀ + Matrix.of fun i j ↦ f (i, j)) 4 <
          kthSingVal (secondHalfData B₀ + Matrix.of fun i j ↦ f (i, j)) 3}
      have hm_S : MeasurableSet S_bad := by
        have hcont : Continuous (fun f : Fin 16 × Fin 8 → ℝ ↦
            secondHalfData B₀ + Matrix.of fun i j ↦ f (i, j)) :=
          continuous_const.add
            (continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j))
        exact ((isOpen_kthSingVal_gap 16 8 3).preimage hcont).measurableSet.compl
      have hpre : N_B0 =
          (fun w (p : Fin 16 × Fin 8) ↦ secondHalfData (C w) p.1 p.2) ⁻¹' S_bad := by
        ext w; simp only [N_B0, S_bad, Set.mem_preimage, Set.mem_ofPred_eq]
        have heq : secondHalfData (B₀ + C w) =
            secondHalfData B₀ + Matrix.of fun i j ↦ secondHalfData (C w) i j := by
          ext i j; simp [secondHalfData_apply]
        rw [heq]
      rw [hpre, ← Measure.map_apply_of_aemeasurable (hasLaw_secondHalfData hC).aemeasurable hm_S,
        (hasLaw_secondHalfData hC).map_eq]
      exact ae_kthSingVal_lt (by omega) (by omega) (secondHalfData B₀) hv
    let E_sig : Set Ω := {w | (1 / 2 : ℝ) ≤
      ‖(topLeftSingularSubspace (secondHalfData (B₀ + C w)) 3 (by omega)).starProjection
        (EuclideanSpace.single (0 : Fin 16) (1 : ℝ))‖ ^ 2}
    let E_noise : Set Ω := {w | 4 * σ ^ 2 * (√((3 : ℝ) * 6) + 6) <
      |‖(topLeftSingularSubspace (secondHalfData (B₀ + C w)) 3 (by omega)).starProjection
          (Matrix.toEuclideanLin (firstHalf (C w)) (diffVec 8 ⟨0, by omega⟩))‖ ^ 2 -
        2 * (3 : ℝ) * σ ^ 2|}
    have hE0_sub : E_meas ⊆ E_sig ∪ (E_noise ∪ N_B0) := by
      intro w hw
      by_cases hgap : w ∈ N_B0
      · exact Or.inr (Or.inr hgap)
      · by_cases hsig : w ∈ E_sig
        · exact Or.inl hsig
        · by_cases hnoi : w ∈ E_noise
          · exact Or.inr (Or.inl hnoi)
          · exfalso
            have hlt : kthSingVal (secondHalfData (B₀ + C w)) 4 <
                kthSingVal (secondHalfData (B₀ + C w)) 3 := by
              simpa only [N_B0, Set.mem_ofPred_eq, not_not] using hgap
            simp only [E_meas, Set.mem_ofPred_eq, topLeftProjMeas_of_lt (by omega) hlt,
              topLeftProj_eq, toEuclideanLin_orthProjMatrix, ContinuousLinearMap.coe_coe] at hw
            simp only [E_sig, E_noise, Set.mem_ofPred_eq, not_le, not_lt] at hsig hnoi
            set U := topLeftSingularSubspace (secondHalfData (B₀ + C w)) 3 (by omega)
            set a := U.starProjection (EuclideanSpace.single (0 : Fin 16) (1 : ℝ))
            set b := U.starProjection
              (Matrix.toEuclideanLin (firstHalf (C w)) (diffVec 8 ⟨0, by omega⟩))
            have htri : ‖U.starProjection (EuclideanSpace.single (0 : Fin 16) (1 : ℝ) +
                Matrix.toEuclideanLin (firstHalf (C w)) (diffVec 8 ⟨0, by omega⟩))‖ ≤
                ‖a‖ + ‖b‖ := by
              rw [map_add]; exact norm_add_le a b
            have ha_le : ‖a‖ ≤ 71 / 100 := by
              have : (1 / 2 : ℝ) ≤ (71 / 100 : ℝ) ^ 2 := by norm_num
              nlinarith [norm_nonneg a]
            have hsqrt18 : √((3 : ℝ) * 6) ≤ 5 :=
              (Real.sqrt_le_sqrt (by norm_num : (3 : ℝ) * 6 ≤ 5 ^ 2)).trans_eq
                (Real.sqrt_sq (by norm_num))
            have hb_sq : ‖b‖ ^ 2 ≤ 50 * σ ^ 2 := by
              have h1 := (abs_le.mp hnoi).2
              have h2 : 4 * σ ^ 2 * (√((3 : ℝ) * 6) + 6) ≤ 44 * σ ^ 2 := by
                have : 0 ≤ σ ^ 2 := sq_nonneg σ; nlinarith
              linarith
            have hb_le : ‖b‖ ≤ 1 / 20 := by
              have h50 : 50 * σ ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by norm_num [σ]
              have hle : ‖b‖ ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := hb_sq.trans h50
              nlinarith [norm_nonneg b]
            have hsum_sq : ‖U.starProjection (EuclideanSpace.single (0 : Fin 16) (1 : ℝ) +
                Matrix.toEuclideanLin (firstHalf (C w)) (diffVec 8 ⟨0, by omega⟩))‖ ^ 2 ≤
                (76 / 100 : ℝ) ^ 2 := by
              have h1 : ‖U.starProjection (EuclideanSpace.single (0 : Fin 16) (1 : ℝ) +
                  Matrix.toEuclideanLin (firstHalf (C w)) (diffVec 8 ⟨0, by omega⟩))‖ ≤
                  76 / 100 := by linarith
              nlinarith [norm_nonneg (U.starProjection (EuclideanSpace.single (0 : Fin 16) (1 : ℝ) +
                Matrix.toEuclideanLin (firstHalf (C w)) (diffVec 8 ⟨0, by omega⟩)))]
            have hσ2 : 0 ≤ 2 * (3 : ℝ) * σ ^ 2 := by positivity
            linarith
    have hPsig : P.real E_sig ≤ 3 / 8 := by
      let S₂ : Set (Fin 16 × Fin 8 → ℝ) :=
        {f | (1 / 2 : ℝ) ≤ ‖(topLeftSingularSubspace
            (secondHalfData B₀ + Matrix.of fun i j ↦ f (i, j)) 3 (by omega)).starProjection
          (EuclideanSpace.single (0 : Fin 16) (1 : ℝ))‖ ^ 2}
      have hpre : E_sig =
          (fun w (p : Fin 16 × Fin 8) ↦ secondHalfData (C w) p.1 p.2) ⁻¹' S₂ := by
        ext w; simp only [E_sig, S₂, Set.mem_preimage, Set.mem_ofPred_eq]
        have heq : secondHalfData (B₀ + C w) =
            secondHalfData B₀ + Matrix.of fun i j ↦ secondHalfData (C w) i j := by
          ext i j; simp [secondHalfData_apply]
        rw [heq]
      let μ₂ := Measure.pi fun _ : Fin 16 × Fin 8 ↦ gaussianReal 0 v
      let T₂ := toMeasurable μ₂ S₂
      have hmT₂ : MeasurableSet T₂ := measurableSet_toMeasurable μ₂ S₂
      have hsubT : E_sig ⊆ (fun w (p : Fin 16 × Fin 8) ↦ secondHalfData (C w) p.1 p.2) ⁻¹' T₂ :=
        hpre ▸ Set.preimage_mono (subset_toMeasurable μ₂ S₂)
      have hP_le : P.real E_sig ≤ μ₂.real S₂ := by
        calc P.real E_sig
            ≤ P.real ((fun w (p : Fin 16 × Fin 8) ↦ secondHalfData (C w) p.1 p.2) ⁻¹' T₂) :=
              measureReal_mono hsubT
          _ = μ₂.real T₂ := by
              rw [Measure.real_def, Measure.real_def,
                ← Measure.map_apply_of_aemeasurable (hasLaw_secondHalfData hC).aemeasurable hmT₂,
                (hasLaw_secondHalfData hC).map_eq]
          _ = μ₂.real S₂ := by rw [Measure.real_def, Measure.real_def, measure_toMeasurable S₂]
      refine hP_le.trans ?_
      have hsym := prob_proj_single_ge_le_of_row_symm (by omega : 1 ≤ 3)
        (by omega : 3 ≤ min 16 8) hσ (secondHalfData B₀) Finset.univ Finset.univ_nonempty
        (fun i _ j ↦ by rw [hB0_sec]; rfl) (Finset.mem_univ (0 : Fin 16))
        (by norm_num : (0 : ℝ) < 1 / 2)
      refine hsym.trans_eq ?_
      simp; norm_num
    have hPnoise : P.real E_noise ≤ 1 / 100 := by
      refine (prob_firstHalf_proj_noise_norm_sq_single_bad_le (by omega : 1 ≤ 3)
        (by omega : 3 ≤ min 16 8) hσ B₀ hC ⟨0, by omega⟩ (by norm_num : (0 : ℝ) ≤ 6)).trans ?_
      have hexp6 : Real.exp (-6 : ℝ) ≤ 1 / 200 := by
        rw [Real.exp_neg, inv_eq_one_div,
          div_le_div_iff₀ (Real.exp_pos 6) (by norm_num : (0 : ℝ) < 200)]
        have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have he6 : (5 / 2 : ℝ) ^ (6 : ℕ) ≤ Real.exp 6 := by
          rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) he1 6
        norm_num at he6; linarith
      linarith
    have hPE0 : P.real E_meas ≤ 3 / 8 + 1 / 100 := by
      have hN0_r : P.real N_B0 = 0 := by rw [Measure.real_def, hNB0_zero, ENNReal.toReal_zero]
      calc P.real E_meas
          ≤ P.real (E_sig ∪ (E_noise ∪ N_B0)) := measureReal_mono hE0_sub
        _ ≤ P.real E_sig + P.real (E_noise ∪ N_B0) := measureReal_union_le _ _
        _ ≤ P.real E_sig + (P.real E_noise + P.real N_B0) :=
            add_le_add le_rfl (measureReal_union_le _ _)
        _ ≤ 3 / 8 + 1 / 100 := by linarith
    have hNB_r : P.real N_B = 0 := by rw [Measure.real_def, hNB_zero, ENNReal.toReal_zero]
    have hfinal : P.real {w | ∀ j : Fin 8,
          (1 - (1 : ℝ) / 3) * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec 8 j)‖ ^ 2 ≤
            ‖(topLeftSingularSubspace (secondHalfData (B + C w)) 3 (by omega)).starProjection
              (Matrix.toEuclideanLin (firstHalf (B + C w)) (diffVec 8 j))‖ ^ 2 -
            2 * (3 : ℝ) * σ ^ 2 ∧
          ‖(topLeftSingularSubspace (secondHalfData (B + C w)) 3 (by omega)).starProjection
            (Matrix.toEuclideanLin (firstHalf (B + C w)) (diffVec 8 j))‖ ^ 2 -
            2 * (3 : ℝ) * σ ^ 2 ≤
            (1 + (1 : ℝ) / 3) * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec 8 j)‖ ^ 2} ≤
        3 / 8 + 1 / 100 + 1 / 20 := by
      calc P.real _
          ≤ P.real ({w | (fun p ↦ w p + shift p) ∈ E_meas} ∪ N_B) := measureReal_mono hsub_E
        _ ≤ P.real {w | (fun p ↦ w p + shift p) ∈ E_meas} + P.real N_B :=
            measureReal_union_le _ _
        _ ≤ 3 / 8 + 1 / 100 + 1 / 20 := by linarith
    rw [h16_eq]
    linarith

end SwappedHalfCounterexample

end Papers.arxiv_2604_03831
