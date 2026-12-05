module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucia Scardia, Edoardo Giovanni Tolotti,
   "Read--Shockley formula for a general Bravais lattice in two dimensions", arXiv:2604.20287,
   https://arxiv.org/abs/2604.20287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20287.CurlFree
public import Papers.arxiv_2604_20287.CurveFTC

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Admissibility Verification `(H1)`--`(H3)` and Quantized Circulation

This module completes the admissibility verification (`\mathcal{C}_\varepsilon(\Omega)`) for
the piecewise constant dislocation strain `dislocationStrainGen` (and `dislocationStrain`) of
Scardia and Tolotti (`arXiv:2604.20287`, Section 2.3):
- `hasQuantizedCirculation_dislocationStrainGen`: verification of `(H2)`
  (`HasQuantizedCirculation`) along every simple closed Lipschitz curve in
  `\Omega \setminus \overline{B_{\lambda\varepsilon}(S)}` via connectedness off `\partial C`,
  uniform Lebesgue-number subdivision across the three overlapping open strips, and telescopic
  summation of integer lattice jumps;
- `hasSymmetricBC_dislocationStrainGen`: verification of `(H3)` (`HasSymmetricBC`);
- `isAdmissible_dislocationStrainGen`, `isAdmissible_dislocationStrain`, `isAdmissible_remark3`:
  full admissibility `(\beta, S) \in \mathcal{C}_\varepsilon(\Omega)`;
- `exists_not_isCurlFreeOff`: non-vacuity witness showing `S = \emptyset` fails `(H1)` whenever
  `\sin\theta \neq 0`.

## Main declarations

* `hasQuantizedCirculation_dislocationStrainGen`: verification of `(H2)`.
* `hasSymmetricBC_dislocationStrainGen`: verification of `(H3)`.
* `isAdmissible_dislocationStrainGen`, `isAdmissible_dislocationStrain`, `isAdmissible_remark3`:
  complete admissibility theorems for `\mathcal{C}_\varepsilon(\Omega)`.
* `exists_not_isCurlFreeOff`: non-vacuity witness for `S \neq \emptyset`.

## Source correspondence

* `main.tex`, Section 2.3 (Eq. (13), Remark 2).
-/

public section

namespace Papers.arxiv_2604_20287

open MeasureTheory Set Filter
open scoped ENNReal Matrix Topology ContDiff

/-! ### Constant-Matrix Curve Integral and Uniform Open-Cover Subdivision -/

private lemma intervalIntegral_const_mat_deriv
    (A : Matrix (Fin 2) (Fin 2) ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {Kγ : NNReal}
    (hγ : LipschitzWith Kγ γ) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b,
      mkVec
        (A 0 0 * deriv γ t 0 + A 0 1 * deriv γ t 1)
        (A 1 0 * deriv γ t 0 + A 1 1 * deriv γ t 1)) =
      matMulVec A (γ b) - matMulVec A (γ a) :=
  intervalIntegral_matMulVec_deriv_eq_sub_of_finite_closed_cover hγ hab
    (s := {()}) (P := fun _ ↦ univ) (A := fun _ ↦ A) (c := fun _ ↦ 0)
    (u := fun x ↦ matMulVec A x) (β := fun _ ↦ A)
    (fun _ _ ↦ isClosed_univ)
    (fun _ _ _ _ _ ↦ by simp)
    (fun _ _ ↦ ⟨(), Finset.mem_singleton_self (), mem_univ _, rfl⟩)

private lemma exists_uniform_subdivision_open_cover {U : Fin 3 → Set ℝ}
    (hopen : ∀ s : Fin 3, IsOpen (U s))
    (hcov : Icc (0 : ℝ) 1 ⊆ U 0 ∪ U 1 ∪ U 2) :
    ∃ (M : ℕ) (s : ℕ → Fin 3), 1 ≤ M ∧
      ∀ m < M, Icc ((m : ℝ) / M) (((m + 1 : ℕ) : ℝ) / M) ⊆ U (s m) := by
  classical
  have hex : ∀ t ∈ Icc (0 : ℝ) 1, ∃ (r : ℝ) (idx : Fin 3), 0 < r ∧ Icc (t - r) (t + r) ⊆ U idx := by
    intro t ht
    have hmem := hcov ht
    simp only [mem_union] at hmem
    rcases hmem with (h0 | h1) | h2
    · rcases Metric.isOpen_iff.mp (hopen 0) t h0 with ⟨δ, hδ, hball⟩
      refine ⟨δ / 2, 0, half_pos hδ, fun y hy ↦ hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
    · rcases Metric.isOpen_iff.mp (hopen 1) t h1 with ⟨δ, hδ, hball⟩
      refine ⟨δ / 2, 1, half_pos hδ, fun y hy ↦ hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
    · rcases Metric.isOpen_iff.mp (hopen 2) t h2 with ⟨δ, hδ, hball⟩
      refine ⟨δ / 2, 2, half_pos hδ, fun y hy ↦ hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
  choose! r idx hr_pos hr_sub using hex
  have hioo_cov : Icc (0 : ℝ) 1 ⊆ ⋃ t ∈ Icc (0 : ℝ) 1, Ioo (t - r t / 2) (t + r t / 2) := fun t ht ↦
    mem_iUnion₂.mpr ⟨t, ht, ⟨by linarith [hr_pos t ht], by linarith [hr_pos t ht]⟩⟩
  rcases isCompact_Icc.elim_finite_subcover_image (fun t _ ↦ isOpen_Ioo) hioo_cov with
    ⟨F, hFIcc, hFin, hFcov⟩
  let Fs : Finset ℝ := hFin.toFinset
  have hFs_sub : ∀ t ∈ Fs, t ∈ Icc (0 : ℝ) 1 := fun t ht ↦ hFIcc (hFin.mem_toFinset.mp ht)
  have hFs_ne : Fs.Nonempty := by
    rcases mem_iUnion₂.mp (hFcov ⟨zero_le_one, le_rfl⟩) with ⟨t, htF, _⟩
    exact ⟨t, hFin.mem_toFinset.mpr htF⟩
  let rMin : ℝ := Fs.inf' hFs_ne r
  have hrMin_pos : 0 < rMin := (Finset.lt_inf'_iff hFs_ne).mpr fun t ht ↦ hr_pos t (hFs_sub t ht)
  let M : ℕ := Nat.floor (1 / rMin) + 1
  have hM_pos : 1 ≤ M := Nat.le_add_left 1 _
  have hM_real : (0 : ℝ) < (M : ℝ) := by positivity
  have hinv_lt : (1 : ℝ) / (M : ℝ) < rMin := by
    have hlt : 1 / rMin < (M : ℝ) := by
      dsimp [M]; push_cast; exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hM_real]
    have h1 : 1 < (M : ℝ) * rMin := (div_lt_iff₀ hrMin_pos).mp hlt
    linarith
  have hmid_idx : ∀ m < M, ∃ t ∈ Fs,
      ((m : ℝ) + 1 / 2) / (M : ℝ) ∈ Ioo (t - r t / 2) (t + r t / 2) := by
    intro m hm
    have hm_le : (m : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hm
    have hmid_mem : ((m : ℝ) + 1 / 2) / (M : ℝ) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by positivity) (le_of_lt hM_real), ?_⟩
      rw [div_le_one hM_real]; linarith
    rcases mem_iUnion₂.mp (hFcov hmid_mem) with ⟨t, htF, hmid_t⟩
    exact ⟨t, hFin.mem_toFinset.mpr htF, hmid_t⟩
  choose! tOf htOf_mem htOf_ioo using hmid_idx
  refine ⟨M, fun m ↦ idx (tOf m), hM_pos, fun m hm u hu ↦ ?_⟩
  have htFs := htOf_mem m hm
  have hioo := htOf_ioo m hm
  have hrMin_le : rMin ≤ r (tOf m) := Finset.inf'_le r htFs
  have hu1 : (m : ℝ) / (M : ℝ) ≤ u := hu.1
  have hu2 : u ≤ ((m : ℝ) + 1) / (M : ℝ) := by simpa [Nat.cast_add_one] using hu.2
  have hdiff_lo : -(1 / (2 * (M : ℝ))) ≤ u - ((m : ℝ) + 1 / 2) / (M : ℝ) := by
    have hsub : (m : ℝ) / (M : ℝ) - ((m : ℝ) + 1 / 2) / (M : ℝ) = -(1 / (2 * (M : ℝ))) := by
      field_simp [ne_of_gt hM_real]; ring
    linarith
  have hdiff_hi : u - ((m : ℝ) + 1 / 2) / (M : ℝ) ≤ 1 / (2 * (M : ℝ)) := by
    have hsub : ((m : ℝ) + 1) / (M : ℝ) - ((m : ℝ) + 1 / 2) / (M : ℝ) = 1 / (2 * (M : ℝ)) := by
      field_simp [ne_of_gt hM_real]; ring
    linarith
  have hhalf_lt : 1 / (2 * (M : ℝ)) < rMin / 2 := by
    have h1 : 1 / (2 * (M : ℝ)) = (1 / (M : ℝ)) / 2 := by ring
    linarith
  refine hr_sub (tOf m) (hFs_sub (tOf m) htFs) ⟨?_, ?_⟩
  · linarith [hioo.1, hdiff_lo, hrMin_le, hhalf_lt]
  · linarith [hioo.2, hdiff_hi, hrMin_le, hhalf_lt]

/-! ### Condition `(H2)`: Quantized Circulation -/

/-- Condition `(H2)`: for every simple closed Lipschitz curve `\gamma` in
`\Omega \setminus \overline{B_{\lambda\varepsilon}(S)}`, the tangent circulation
`\int_0^1 \beta(\gamma(s)) \dot\gamma(s)\,ds` lies in `\tau\varepsilon \mathcal{B}`. -/
theorem hasQuantizedCirculation_dislocationStrainGen {L τ lam eps θ r₁ r₂ : ℝ}
    {b₁ b₂ : EuclideanSpace ℝ (Fin 2)}
    (hL : 0 < L) (hcore : 0 < lam * eps)
    (hle₁ : 2 * lam * eps ≤ r₁) (hle₂ : 2 * lam * eps ≤ r₂)
    (hcompat : (τ * eps / r₁) • b₁ + (τ * eps / r₂) • b₂ = (4 * Real.sin θ) • e₁) :
    HasQuantizedCirculation L τ lam eps b₁ b₂
      (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂)
      (singularSetGen L lam eps r₁ r₂) := by
  classical
  intro γ ⟨Kγ, hγ_lip, hγ_closed, _, hγ_mem⟩
  obtain ⟨hr01_pos, h2r01⟩ := adjCoreRadiusOf_pos_and_two_mul_le hcore hle₁
  obtain ⟨hr02_pos, h2r02⟩ := adjCoreRadiusOf_pos_and_two_mul_le hcore hle₂
  let β := dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂
  let C := coreUnionGen L lam eps r₁ r₂
  let S := singularSetGen L lam eps r₁ r₂
  have hC_closed : IsClosed C := isClosed_coreUnionGen L lam eps r₁ r₂
  have hS_sub : S ⊆ closure (Metric.thickening (lam * eps) S) :=
    (Metric.self_subset_thickening hcore S).trans subset_closure
  have hγ_not_fr : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ frontier C := by
    intro t ht hfr
    have hraw := frontier_coreUnionGen_subset_rawSingularSetGen L lam eps r₁ r₂ hfr
    have hmemS : γ t ∈ S := mem_singularSetGen_iff.mpr ⟨(hγ_mem t ht).1, hraw⟩
    exact (hγ_mem t ht).2 (hS_sub hmemS)
  have himg_conn : IsConnected (γ '' Icc (0 : ℝ) 1) :=
    (isConnected_Icc zero_le_one).image γ hγ_lip.continuous.continuousOn
  have himg_cov : γ '' Icc (0 : ℝ) 1 ⊆ interior C ∪ Cᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases hxC : γ t ∈ C
    · rw [← hC_closed.closure_eq, closure_eq_interior_union_frontier] at hxC
      rcases hxC with hxint | hxfr
      · exact Or.inl hxint
      · exact False.elim (hγ_not_fr t ht hxfr)
    · exact Or.inr hxC
  rcases himg_conn.2.subset_or_subset isOpen_interior hC_closed.isOpen_compl
      (Set.disjoint_left.mpr fun _ hx hnot ↦ hnot (interior_subset (s := C) hx)) himg_cov with
    hsub_int | hsub_compl
  · refine ⟨0, 0, ?_⟩
    simp only [zero_smul, add_zero, smul_zero]
    have hcongr :
        (∫ s in (0 : ℝ)..1,
          mkVec
            (β (γ s) 0 0 * deriv γ s 0 + β (γ s) 0 1 * deriv γ s 1)
            (β (γ s) 1 0 * deriv γ s 0 + β (γ s) 1 1 * deriv γ s 1)) =
        ∫ s in (0 : ℝ)..1,
          mkVec
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * deriv γ s 0 +
              (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * deriv γ s 1)
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * deriv γ s 0 +
              (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * deriv γ s 1) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hsI : s ∈ Icc (0 : ℝ) 1 := uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs
      have hsC : γ s ∈ C := interior_subset (hsub_int (mem_image_of_mem γ hsI))
      dsimp only [β]
      rw [dislocationStrainGen_on_coreUnionGen hcore hle₁ hle₂ hsC]
    rw [hcongr, intervalIntegral_const_mat_deriv 1 hγ_lip zero_le_one, hγ_closed, sub_self]
  · have hγ_notC : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ C := fun t ht ↦
      hsub_compl (mem_image_of_mem γ ht)
    let V : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) := fun s ↦
      match s with
      | 0 => {x | x 0 < -r₁ + adjCoreRadiusOf r₁ lam eps} \ C
      | 1 => {x | -r₁ < x 0 ∧ x 0 < r₂} \ C
      | 2 => {x | r₂ - adjCoreRadiusOf r₂ lam eps < x 0} \ C
    have hV_open : ∀ s : Fin 3, IsOpen (V s) := by
      intro s
      fin_cases s
      · exact (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).sdiff
          hC_closed
      · exact ((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const)).sdiff
          hC_closed
      · exact (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).sdiff
          hC_closed
    let uPot : Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun s x ↦
      match s with
      | 0 => matMulVec (rotMat (-θ)) x
      | 1 => globalDeformGen L τ lam eps θ r₁ r₂ b₁ b₂ x
      | 2 => matMulVec (rotMat θ) x
    have hseg_ftc : ∀ (s : Fin 3) {a b : ℝ}, a ≤ b → Icc a b ⊆ Icc (0 : ℝ) 1 →
        (∀ t ∈ Icc a b, γ t ∈ V s) →
        (∫ t in a..b,
          mkVec
            (β (γ t) 0 0 * deriv γ t 0 + β (γ t) 0 1 * deriv γ t 1)
            (β (γ t) 1 0 * deriv γ t 0 + β (γ t) 1 1 * deriv γ t 1)) =
          uPot s (γ b) - uPot s (γ a) := by
      intro s a b hab hsubI hseg
      fin_cases s
      · have hcongr :
            (∫ t in a..b,
              mkVec
                (β (γ t) 0 0 * deriv γ t 0 + β (γ t) 0 1 * deriv γ t 1)
                (β (γ t) 1 0 * deriv γ t 0 + β (γ t) 1 1 * deriv γ t 1)) =
            ∫ t in a..b,
              mkVec
                (rotMat (-θ) 0 0 * deriv γ t 0 + rotMat (-θ) 0 1 * deriv γ t 1)
                (rotMat (-θ) 1 0 * deriv γ t 0 + rotMat (-θ) 1 1 * deriv γ t 1) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          have htI : t ∈ Icc a b := uIcc_of_le hab ▸ ht
          have hL_mem : γ t ∈ leftStripGen L lam eps r₁ r₂ :=
            mem_leftStripGen_iff.mpr
              ⟨(hγ_mem t (hsubI htI)).1, (hseg t htI).1, (hseg t htI).2⟩
          dsimp only [β]
          rw [(leftStripGen_strain_eq hL hcore hle₁ hL_mem).1]
        rw [hcongr, intervalIntegral_const_mat_deriv (rotMat (-θ)) hγ_lip hab]
      · refine intervalIntegral_dislocationStrainGen_on_middleStrip hL hcore hle₁ hle₂ hcompat
          hγ_lip hab fun t ht ↦ ?_
        exact mem_middleStripGen_iff.mpr
          ⟨(hγ_mem t (hsubI ht)).1, (hseg t ht).1.1, (hseg t ht).1.2, (hseg t ht).2⟩
      · have hcongr :
            (∫ t in a..b,
              mkVec
                (β (γ t) 0 0 * deriv γ t 0 + β (γ t) 0 1 * deriv γ t 1)
                (β (γ t) 1 0 * deriv γ t 0 + β (γ t) 1 1 * deriv γ t 1)) =
            ∫ t in a..b,
              mkVec
                (rotMat θ 0 0 * deriv γ t 0 + rotMat θ 0 1 * deriv γ t 1)
                (rotMat θ 1 0 * deriv γ t 0 + rotMat θ 1 1 * deriv γ t 1) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          have htI : t ∈ Icc a b := uIcc_of_le hab ▸ ht
          have hR_mem : γ t ∈ rightStripGen L lam eps r₁ r₂ :=
            mem_rightStripGen_iff.mpr
              ⟨(hγ_mem t (hsubI htI)).1, (hseg t htI).1, (hseg t htI).2⟩
          dsimp only [β]
          rw [(rightStripGen_strain_eq hL hcore (by linarith) hle₂ hR_mem).1]
        rw [hcongr, intervalIntegral_const_mat_deriv (rotMat θ) hγ_lip hab]
    have hoverlap : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ s₁ s₂ : Fin 3,
        γ t ∈ V s₁ → γ t ∈ V s₂ →
        ∃ z₁ z₂ : ℤ, uPot s₁ (γ t) - uPot s₂ (γ t) = (τ * eps) • (z₁ • b₁ + z₂ • b₂) := by
      intro t ht s₁ s₂ hv₁ hv₂
      fin_cases s₁ <;> fin_cases s₂
      · exact ⟨0, 0, by simp⟩
      · have hL_mem : γ t ∈ leftStripGen L lam eps r₁ r₂ :=
          mem_leftStripGen_iff.mpr ⟨(hγ_mem t ht).1, hv₁.1, hv₁.2⟩
        rcases (leftStripGen_strain_eq hL hcore hle₁ hL_mem).2 with ⟨z₁, hz₁⟩
        refine ⟨-z₁, 0, ?_⟩
        have hneg : uPot 0 (γ t) - uPot 1 (γ t) = -(uPot 1 (γ t) - uPot 0 (γ t)) :=
          (neg_sub _ _).symm
        rw [hneg, hz₁]
        simp [neg_smul]
      · exfalso
        simp only [V, Set.mem_sdiff, Set.mem_ofPred_eq] at hv₁ hv₂
        linarith [hv₁.1, hv₂.1, h2r01, hr01_pos, h2r02, hr02_pos]
      · have hL_mem : γ t ∈ leftStripGen L lam eps r₁ r₂ :=
          mem_leftStripGen_iff.mpr ⟨(hγ_mem t ht).1, hv₂.1, hv₂.2⟩
        rcases (leftStripGen_strain_eq hL hcore hle₁ hL_mem).2 with ⟨z₁, hz₁⟩
        refine ⟨z₁, 0, ?_⟩
        rw [hz₁]; simp
      · exact ⟨0, 0, by simp⟩
      · have hR_mem : γ t ∈ rightStripGen L lam eps r₁ r₂ :=
          mem_rightStripGen_iff.mpr ⟨(hγ_mem t ht).1, hv₂.1, hv₂.2⟩
        rcases (rightStripGen_strain_eq hL hcore (by linarith) hle₂ hR_mem).2 with ⟨z₂, hz₂⟩
        refine ⟨0, z₂, ?_⟩
        rw [hz₂]; simp
      · exfalso
        simp only [V, Set.mem_sdiff, Set.mem_ofPred_eq] at hv₁ hv₂
        linarith [hv₁.1, hv₂.1, h2r01, hr01_pos, h2r02, hr02_pos]
      · have hR_mem : γ t ∈ rightStripGen L lam eps r₁ r₂ :=
          mem_rightStripGen_iff.mpr ⟨(hγ_mem t ht).1, hv₁.1, hv₁.2⟩
        rcases (rightStripGen_strain_eq hL hcore (by linarith) hle₂ hR_mem).2 with ⟨z₂, hz₂⟩
        refine ⟨0, -z₂, ?_⟩
        have hneg : uPot 2 (γ t) - uPot 1 (γ t) = -(uPot 1 (γ t) - uPot 2 (γ t)) :=
          (neg_sub _ _).symm
        rw [hneg, hz₂]
        simp [neg_smul]
      · exact ⟨0, 0, by simp⟩
    have hcov_U : Icc (0 : ℝ) 1 ⊆ (γ ⁻¹' V 0) ∪ (γ ⁻¹' V 1) ∪ (γ ⁻¹' V 2) := by
      intro t ht
      have hnotC := hγ_notC t ht
      by_cases h0 : γ t 0 < -r₁ + adjCoreRadiusOf r₁ lam eps
      · exact Or.inl (Or.inl ⟨h0, hnotC⟩)
      · by_cases h2 : r₂ - adjCoreRadiusOf r₂ lam eps < γ t 0
        · exact Or.inr ⟨h2, hnotC⟩
        · exact Or.inl (Or.inr ⟨⟨by linarith, by linarith⟩, hnotC⟩)
    obtain ⟨M, s, hM_pos, hsub_M⟩ := exists_uniform_subdivision_open_cover
      (fun j : Fin 3 ↦ (hV_open j).preimage hγ_lip.continuous) hcov_U
    have hM_real : (0 : ℝ) < (M : ℝ) := by positivity
    let pts : ℕ → ℝ := fun m ↦ (m : ℝ) / (M : ℝ)
    have hpts_sub : ∀ m < M, Icc (pts m) (pts (m + 1)) ⊆ Icc (0 : ℝ) 1 := by
      intro m hm t ht
      have hm_le : (m : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hm
      refine ⟨le_trans (div_nonneg (Nat.cast_nonneg m) (le_of_lt hM_real)) ht.1,
        le_trans ht.2 ?_⟩
      dsimp [pts]; push_cast; rw [div_le_one hM_real]; exact hm_le
    have hpts_le : ∀ m : ℕ, pts m ≤ pts (m + 1) := fun m ↦ by
      dsimp [pts]; push_cast; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hM_real)
    have hsum_eq :
        (∫ t in (0 : ℝ)..1,
          mkVec
            (β (γ t) 0 0 * deriv γ t 0 + β (γ t) 0 1 * deriv γ t 1)
            (β (γ t) 1 0 * deriv γ t 0 + β (γ t) 1 1 * deriv γ t 1)) =
        ∑ m ∈ Finset.range M,
          (uPot (s m) (γ (pts (m + 1))) - uPot (s m) (γ (pts m))) := by
      have h0 : pts 0 = 0 := by simp [pts]
      have hM1 : pts M = 1 := by simp [pts, div_self (ne_of_gt hM_real)]
      rw [← h0, ← hM1, ← intervalIntegral.sum_integral_adjacent_intervals]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm' := Finset.mem_range.mp hm
        exact hseg_ftc (s m) (hpts_le m) (hpts_sub m hm') (hsub_M m hm')
      · intro m hm
        have hsub := hsub_M m hm
        have hsubI := hpts_sub m hm
        have hle := hpts_le m
        generalize hsm : s m = idx
        fin_cases idx
        · have hcongr :
              EqOn
                (fun t ↦ mkVec
                  (β (γ t) 0 0 * deriv γ t 0 + β (γ t) 0 1 * deriv γ t 1)
                  (β (γ t) 1 0 * deriv γ t 0 + β (γ t) 1 1 * deriv γ t 1))
                (fun t ↦ mkVec
                  (rotMat (-θ) 0 0 * deriv γ t 0 + rotMat (-θ) 0 1 * deriv γ t 1)
                  (rotMat (-θ) 1 0 * deriv γ t 0 + rotMat (-θ) 1 1 * deriv γ t 1))
                (uIcc (pts m) (pts (m + 1))) := by
            intro t ht
            have htI : t ∈ Icc (pts m) (pts (m + 1)) := uIcc_of_le hle ▸ ht
            have hvt : γ t ∈ V 0 := by
              have h := hsub htI
              rw [mem_preimage, hsm] at h
              exact h
            have hL_mem : γ t ∈ leftStripGen L lam eps r₁ r₂ :=
              mem_leftStripGen_iff.mpr ⟨(hγ_mem t (hsubI htI)).1, hvt.1, hvt.2⟩
            dsimp only [β]
            rw [(leftStripGen_strain_eq hL hcore hle₁ hL_mem).1]
          refine (intervalIntegrable_matMulVec_deriv_of_finite_closed_cover hγ_lip hle
            (s := {()}) (P := fun _ ↦ univ) (A := fun _ ↦ rotMat (-θ)) (c := fun _ ↦ 0)
            (u := fun x ↦ matMulVec (rotMat (-θ)) x) (β := fun _ ↦ rotMat (-θ))
            (fun _ _ ↦ isClosed_univ) (fun _ _ _ _ _ ↦ by simp)
            (fun _ _ ↦ ⟨(), Finset.mem_singleton_self (), mem_univ _, rfl⟩)).congr
            (fun t ht ↦ (hcongr (uIoc_subset_uIcc ht)).symm)
        · exact intervalIntegrable_dislocationStrainGen_on_middleStrip hL hcore hle₁ hle₂ hcompat
            hγ_lip hle fun t ht ↦ mem_middleStripGen_iff.mpr
              ⟨(hγ_mem t (hsubI ht)).1, (hsm ▸ hsub ht).1.1, (hsm ▸ hsub ht).1.2,
                (hsm ▸ hsub ht).2⟩
        · have hcongr :
              EqOn
                (fun t ↦ mkVec
                  (β (γ t) 0 0 * deriv γ t 0 + β (γ t) 0 1 * deriv γ t 1)
                  (β (γ t) 1 0 * deriv γ t 0 + β (γ t) 1 1 * deriv γ t 1))
                (fun t ↦ mkVec
                  (rotMat θ 0 0 * deriv γ t 0 + rotMat θ 0 1 * deriv γ t 1)
                  (rotMat θ 1 0 * deriv γ t 0 + rotMat θ 1 1 * deriv γ t 1))
                (uIcc (pts m) (pts (m + 1))) := by
            intro t ht
            have htI : t ∈ Icc (pts m) (pts (m + 1)) := uIcc_of_le hle ▸ ht
            have hvt : γ t ∈ V 2 := by
              have h := hsub htI
              rw [mem_preimage, hsm] at h
              exact h
            have hR_mem : γ t ∈ rightStripGen L lam eps r₁ r₂ :=
              mem_rightStripGen_iff.mpr ⟨(hγ_mem t (hsubI htI)).1, hvt.1, hvt.2⟩
            dsimp only [β]
            rw [(rightStripGen_strain_eq hL hcore (by linarith) hle₂ hR_mem).1]
          refine (intervalIntegrable_matMulVec_deriv_of_finite_closed_cover hγ_lip hle
            (s := {()}) (P := fun _ ↦ univ) (A := fun _ ↦ rotMat θ) (c := fun _ ↦ 0)
            (u := fun x ↦ matMulVec (rotMat θ) x) (β := fun _ ↦ rotMat θ)
            (fun _ _ ↦ isClosed_univ) (fun _ _ _ _ _ ↦ by simp)
            (fun _ _ ↦ ⟨(), Finset.mem_singleton_self (), mem_univ _, rfl⟩)).congr
            (fun t ht ↦ (hcongr (uIoc_subset_uIcc ht)).symm)
    have htele : ∀ k : ℕ, 1 ≤ k → k ≤ M →
        ∃ z₁ z₂ : ℤ,
          (∑ m ∈ Finset.range k, (uPot (s m) (γ (pts (m + 1))) - uPot (s m) (γ (pts m)))) =
            (uPot (s (k - 1)) (γ (pts k)) - uPot (s 0) (γ (pts 0))) +
              (τ * eps) • (z₁ • b₁ + z₂ • b₂) := by
      intro k
      induction k with
      | zero => intro h0; omega
      | succ n ih =>
        intro _ hnM
        by_cases hn0 : n = 0
        · subst hn0
          refine ⟨0, 0, ?_⟩
          simp
        · obtain ⟨z₁, z₂, hih⟩ := ih (by omega) (by omega)
          have hpt_mem : pts n ∈ Icc (0 : ℝ) 1 :=
            hpts_sub n (by omega) ⟨le_rfl, hpts_le n⟩
          have hv_prev : γ (pts n) ∈ V (s (n - 1)) := by
            have hsub := hsub_M (n - 1) (by omega) ⟨hpts_le (n - 1), le_rfl⟩
            rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hsub
          have hv_curr : γ (pts n) ∈ V (s n) :=
            hsub_M n (by omega) ⟨le_rfl, hpts_le n⟩
          obtain ⟨w₁, w₂, hw⟩ := hoverlap hpt_mem (s (n - 1)) (s n) hv_prev hv_curr
          refine ⟨z₁ + w₁, z₂ + w₂, ?_⟩
          rw [Finset.sum_range_succ, hih, Nat.add_sub_cancel]
          have hvec :
              (uPot (s (n - 1)) (γ (pts n)) - uPot (s 0) (γ (pts 0))) +
                (τ * eps) • (z₁ • b₁ + z₂ • b₂) +
                (uPot (s n) (γ (pts (n + 1))) - uPot (s n) (γ (pts n))) =
              (uPot (s n) (γ (pts (n + 1))) - uPot (s 0) (γ (pts 0))) +
                ((τ * eps) • (z₁ • b₁ + z₂ • b₂) +
                  (uPot (s (n - 1)) (γ (pts n)) - uPot (s n) (γ (pts n)))) := by
            abel
          rw [hvec, hw, ← smul_add]
          congr 2
          ext <;> simp <;> ring
    obtain ⟨z₁, z₂, hM_eq⟩ := htele M hM_pos le_rfl
    have hpt0 : pts 0 = 0 := by simp [pts]
    have hptM : pts M = 1 := by simp [pts, div_self (ne_of_gt hM_real)]
    have hv0 : γ 0 ∈ V (s 0) := by
      have h : pts 0 ∈ γ ⁻¹' V (s 0) := hsub_M 0 hM_pos ⟨le_rfl, hpts_le 0⟩
      rw [hpt0] at h
      exact h
    have hvLast : γ 1 ∈ V (s (M - 1)) := by
      have h : pts (M - 1 + 1) ∈ γ ⁻¹' V (s (M - 1)) :=
        hsub_M (M - 1) (by omega) ⟨hpts_le (M - 1), le_rfl⟩
      rw [Nat.sub_add_cancel hM_pos, hptM] at h
      exact h
    obtain ⟨w₁, w₂, hw0⟩ := hoverlap ⟨zero_le_one, le_rfl⟩ (s (M - 1)) (s 0) hvLast
      (hγ_closed ▸ hv0)
    refine ⟨w₁ + z₁, w₂ + z₂, ?_⟩
    rw [hsum_eq, hM_eq, hpt0, hptM, hγ_closed, hw0, ← smul_add]
    congr 1
    ext <;> simp <;> ring

/-! ### Condition `(H3)`: Symmetric Boundary Conditions -/

/-- Condition `(H3)`: `dislocationStrainGen` satisfies symmetric boundary conditions
`\beta = R_{-\theta}` on `[-L, -L+l] \times [-2L, 0]` and `\beta = R_\theta` on
`[L-l, L] \times [-2L, 0]` whenever `0 \le r_1, r_2` and `l < L - 2 \max\{r_1, r_2\}`. -/
theorem hasSymmetricBC_dislocationStrainGen {L l τ lam eps θ r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (_hr₂ : 0 ≤ r₂) (hl₁ : l < L - 2 * r₁) (hl₂ : l < L - 2 * r₂)
    (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) :
    HasSymmetricBC L l θ (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂) := by
  refine ⟨fun x hx0 _ ↦ ?_, fun x hx0 _ ↦ ?_⟩
  · rcases mem_Icc.mp hx0 with ⟨_, hx0R⟩
    have hlt : x 0 < -2 * r₁ := by
      calc
        x 0 ≤ -L + l := hx0R
        _ < -L + (L - 2 * r₁) := by linarith
        _ = -2 * r₁ := by ring
    simp only [dislocationStrainGen_eval, hlt, ↓reduceIte]
  · rcases mem_Icc.mp hx0 with ⟨hx0L, _⟩
    have h1 : ¬ x 0 < -2 * r₁ := by linarith
    have h2 : ¬ x 0 ≤ 0 := by linarith
    have h3 : ¬ x 0 ≤ 2 * r₂ := by linarith
    simp only [dislocationStrainGen_eval, h1, h2, h3, ↓reduceIte]

/-! ### Full Admissibility Theorems (`\mathcal{C}_\varepsilon(\Omega)`) -/

/-- Complete admissibility theorem for `dislocationStrainGen` and `singularSetGen`:
`(\beta, S) \in \mathcal{C}_\varepsilon(\Omega)` whenever `2\lambda\varepsilon \le r_i < L`,
`l < L - 2 r_i`, and the rank-one compatibility condition Eq. (13) holds. -/
theorem isAdmissible_dislocationStrainGen {L l τ lam eps θ r₁ r₂ : ℝ}
    {b₁ b₂ : EuclideanSpace ℝ (Fin 2)}
    (hL : 0 < L) (hcore : 0 < lam * eps)
    (hle₁ : 2 * lam * eps ≤ r₁) (hle₂ : 2 * lam * eps ≤ r₂)
    (_hr₁L : r₁ < L) (_hr₂L : r₂ < L)
    (hl₁ : l < L - 2 * r₁) (hl₂ : l < L - 2 * r₂)
    (hcompat : (τ * eps / r₁) • b₁ + (τ * eps / r₂) • b₂ = (4 * Real.sin θ) • e₁) :
    IsAdmissible L l τ lam eps θ b₁ b₂
      (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂)
      (singularSetGen L lam eps r₁ r₂) :=
  ⟨memLp_dislocationStrainGen hcore hle₁ hle₂ b₁ b₂ 1 Subset.rfl,
   isClosed_singularSetGen L lam eps r₁ r₂,
   singularSetGen_subset_crystalDomain L lam eps r₁ r₂,
   isCurlFreeOff_dislocationStrainGen hL hcore hle₁ hle₂ hcompat,
   hasQuantizedCirculation_dislocationStrainGen hL hcore hle₁ hle₂ hcompat,
   hasSymmetricBC_dislocationStrainGen (by linarith) (by linarith) hl₁ hl₂ b₁ b₂⟩

/-- Admissibility of the general Bravais lattice strain `dislocationStrain` and singular set
`singularSet` (Section 2.3 of `arXiv:2604.20287`). -/
theorem isAdmissible_dislocationStrain {L l τ lam eps θ φ η : ℝ}
    (hL : 0 < L) (hτ : 0 < τ) (hlam : 0 < lam) (heps : 0 < eps)
    (hsinθ : 0 < Real.sin θ) (hsin_diff : 0 < Real.sin (φ - η))
    (hsinφ : 0 < Real.sin φ) (hsinη : Real.sin η < 0)
    (hle₁ : 2 * lam * eps ≤ rTarget τ eps θ φ η 0)
    (hle₂ : 2 * lam * eps ≤ rTarget τ eps θ φ η 1)
    (hr₁L : rTarget τ eps θ φ η 0 < L) (hr₂L : rTarget τ eps θ φ η 1 < L)
    (hl₁ : l < L - 2 * rTarget τ eps θ φ η 0)
    (hl₂ : l < L - 2 * rTarget τ eps θ φ η 1) :
    IsAdmissible L l τ lam eps θ (unitDir φ) (unitDir η)
      (dislocationStrain L τ lam eps θ φ η (unitDir φ) (unitDir η))
      (singularSet L τ lam eps θ φ η) := by
  have hβ_eq : dislocationStrain L τ lam eps θ φ η (unitDir φ) (unitDir η) =
      dislocationStrainGen L τ lam eps θ
        (rTarget τ eps θ φ η 0) (rTarget τ eps θ φ η 1) (unitDir φ) (unitDir η) :=
    funext fun x ↦ dislocationStrain_def _ _ _ _ _ _ _ _ _ x
  rw [hβ_eq, singularSet_def]
  exact isAdmissible_dislocationStrainGen hL (mul_pos hlam heps) hle₁ hle₂ hr₁L hr₂L hl₁ hl₂
    (rankOneCompatibility_at_rTarget (ne_of_gt hτ) (ne_of_gt heps)
      (ne_of_gt hsinθ) (ne_of_gt hsin_diff) (ne_of_gt hsinφ) (ne_of_lt hsinη))

/-- Admissibility of the Remark 2 construction (`b_1 = b_2 = e_1` with
`r = \tau\varepsilon / (2\sin\theta)`). -/
theorem isAdmissible_remark3 {L l τ lam eps θ : ℝ}
    (hL : 0 < L) (hτ : 0 < τ) (hlam : 0 < lam) (heps : 0 < eps)
    (hsinθ : 0 < Real.sin θ)
    (hle : 2 * lam * eps ≤ τ * eps / (2 * Real.sin θ))
    (hrL : τ * eps / (2 * Real.sin θ) < L)
    (hl : l < L - 2 * (τ * eps / (2 * Real.sin θ))) :
    let r := τ * eps / (2 * Real.sin θ)
    IsAdmissible L l τ lam eps θ e₁ e₁
      (dislocationStrainGen L τ lam eps θ r r e₁ e₁)
      (singularSetGen L lam eps r r) :=
  isAdmissible_dislocationStrainGen hL (mul_pos hlam heps) hle hle hrL hrL hl hl
    (remark3_twoStrip_compatibility (ne_of_gt hτ) (ne_of_gt heps) (ne_of_gt hsinθ))

/-! ### Non-Vacuity Witness: `S = \emptyset` is Not Curl-Free for `dislocationStrainGen` -/

private noncomputable def prodMeasEquiv : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma prodMeasEquiv_apply (p : ℝ × ℝ) : prodMeasEquiv p = mkVec p.1 p.2 := by
  ext <;> rfl

private lemma measurePreserving_prod_mkVec :
    MeasurePreserving (fun p : ℝ × ℝ ↦ mkVec p.1 p.2) (volume.prod volume) volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 2)
  have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
      (volume.prod volume) volume :=
    (MeasureTheory.volume_preserving_finTwoArrow (α := ℝ)).symm
  have heq : (fun p : ℝ × ℝ ↦ mkVec p.1 p.2) = prodMeasEquiv :=
    funext fun p ↦ (prodMeasEquiv_apply p).symm
  rw [heq]
  exact h1.comp h2

private lemma integral_euclidean_eq_prod_real (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), f x = ∫ p : ℝ × ℝ, f (mkVec p.1 p.2) ∂(volume.prod volume) := by
  have heq : (fun p : ℝ × ℝ ↦ f (mkVec p.1 p.2)) = fun p ↦ f (prodMeasEquiv p) :=
    funext fun p ↦ by rw [prodMeasEquiv_apply]
  have hmp : MeasurePreserving prodMeasEquiv (volume.prod volume) volume := by
    convert measurePreserving_prod_mkVec using 1
    funext p; exact prodMeasEquiv_apply p
  rw [heq]
  exact (hmp.integral_comp prodMeasEquiv.measurableEmbedding f).symm

private lemma integrable_euclidean_iff_prod_real {f : EuclideanSpace ℝ (Fin 2) → ℝ} :
    Integrable f volume ↔ Integrable (fun p : ℝ × ℝ ↦ f (mkVec p.1 p.2)) (volume.prod volume) := by
  have heq : (fun p : ℝ × ℝ ↦ f (mkVec p.1 p.2)) = f ∘ prodMeasEquiv :=
    funext fun p ↦ by dsimp [Function.comp]; rw [prodMeasEquiv_apply]
  have hmp : MeasurePreserving prodMeasEquiv (volume.prod volume) volume := by
    convert measurePreserving_prod_mkVec using 1
    funext p; exact prodMeasEquiv_apply p
  rw [heq]
  exact (hmp.integrable_comp_emb prodMeasEquiv.measurableEmbedding).symm

private lemma contDiff_partial_zero_real {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun x ↦ fderiv ℝ φ x e₁) :=
  (hφ.fderiv_right le_rfl).clm_apply contDiff_const

private lemma contDiff_partial_one_real {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun x ↦ fderiv ℝ φ x e₂) :=
  (hφ.fderiv_right le_rfl).clm_apply contDiff_const

private lemma hasDerivAt_line_zero_real {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContDiff ℝ ∞ g) (x₀ x₁ : ℝ) :
    HasDerivAt (fun t ↦ g (mkVec t x₁)) (fderiv ℝ g (mkVec x₀ x₁) e₁) x₀ := by
  have hline : HasDerivAt (fun t : ℝ ↦ mkVec t x₁) e₁ x₀ := by
    have heq : (fun t : ℝ ↦ mkVec t x₁) = fun t ↦ t • e₁ + mkVec 0 x₁ := by
      funext t; ext <;> simp
    rw [heq]
    simpa using ((hasDerivAt_id x₀).smul_const e₁).add_const (mkVec 0 x₁)
  exact (hg.differentiable (by simp) (mkVec x₀ x₁)).hasFDerivAt.comp_hasDerivAt x₀ hline

private lemma hasDerivAt_line_one_real {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContDiff ℝ ∞ g) (x₀ x₁ : ℝ) :
    HasDerivAt (fun t ↦ g (mkVec x₀ t)) (fderiv ℝ g (mkVec x₀ x₁) e₂) x₁ := by
  have hline : HasDerivAt (fun t : ℝ ↦ mkVec x₀ t) e₂ x₁ := by
    have heq : (fun t : ℝ ↦ mkVec x₀ t) = fun t ↦ t • e₂ + mkVec x₀ 0 := by
      funext t; ext <;> simp
    rw [heq]
    simpa using ((hasDerivAt_id x₁).smul_const e₂).add_const (mkVec x₀ 0)
  exact (hg.differentiable (by simp) (mkVec x₀ x₁)).hasFDerivAt.comp_hasDerivAt x₁ hline

/-- When `\sin\theta \neq 0`, `dislocationStrainGen` is not curl-free off `\emptyset`, confirming
that a nonempty singular set `S` is genuinely necessary for `(H1)`. -/
theorem exists_not_isCurlFreeOff {L τ lam eps θ r₁ r₂ : ℝ}
    (hL : 0 < L) (hcore : 0 < lam * eps)
    (hle₁ : 2 * lam * eps ≤ r₁) (hle₂ : 2 * lam * eps ≤ r₂)
    (hr₁L : 2 * r₁ < L) (_hr₂L : 2 * r₂ < L) (hsinθ : Real.sin θ ≠ 0)
    (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsCurlFreeOff L lam eps (dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂) ∅ := by
  intro ⟨_, hcurl⟩
  obtain ⟨hr01_pos, h2r01⟩ := adjCoreRadiusOf_pos_and_two_mul_le hcore hle₁
  obtain ⟨hr02_pos, h2r02⟩ := adjCoreRadiusOf_pos_and_two_mul_le hcore hle₂
  have hr₁_pos : 0 < r₁ := by linarith
  have hk0 : 0 < stripCount L r₁ := Nat.ceil_pos.mpr (div_pos hL hr₁_pos)
  let ρ : ℝ := min (adjCoreRadiusOf r₁ lam eps) (L - 2 * r₁) / 8
  let p : EuclideanSpace ℝ (Fin 2) := mkVec (-r₁ - adjCoreRadiusOf r₁ lam eps - ρ / 4) (-r₁)
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ1 : 8 * ρ ≤ adjCoreRadiusOf r₁ lam eps := by
    dsimp [ρ]; linarith [min_le_left (adjCoreRadiusOf r₁ lam eps) (L - 2 * r₁)]
  have hρ2 : 8 * ρ ≤ L - 2 * r₁ := by
    dsimp [ρ]; linarith [min_le_right (adjCoreRadiusOf r₁ lam eps) (L - 2 * r₁)]
  let b : ContDiffBump p := ⟨ρ / 2, ρ, half_pos hρ_pos, half_lt_self hρ_pos⟩
  have htsupp : tsupport (b : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ interior (crystalDomain L) \ ∅ := by
    rw [sdiff_empty]
    refine (b.tsupport_eq ▸ Metric.closedBall_subset_ball (by linarith : ρ < 2 * ρ)).trans ?_
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hx0 : |x 0 - p 0| < 2 * ρ :=
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - p) (0 : Fin 2)) hx
    have hx1 : |x 1 - p 1| < 2 * ρ :=
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - p) (1 : Fin 2)) hx
    rw [abs_lt] at hx0 hx1
    simp only [p, mkVec_apply_zero, mkVec_apply_one] at hx0 hx1
    have hc0 : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 :=
      (continuous_apply (0 : Fin 2)).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
    have hc1 : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 :=
      (continuous_apply (1 : Fin 2)).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
    have hmem_nhds : ({z : EuclideanSpace ℝ (Fin 2) | -L < z 0} ∩
        ({z | z 0 < L} ∩ ({z | -2 * L < z 1} ∩ {z | z 1 < 0}))) ∈ 𝓝 x :=
      Filter.inter_mem
        ((isOpen_lt continuous_const hc0).mem_nhds (by dsimp; linarith))
        (Filter.inter_mem
          ((isOpen_lt hc0 continuous_const).mem_nhds (by dsimp; linarith))
          (Filter.inter_mem
            ((isOpen_lt continuous_const hc1).mem_nhds (by dsimp; linarith))
            ((isOpen_lt hc1 continuous_const).mem_nhds (by dsimp; linarith))))
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hmem_nhds fun z hz ↦
      mem_crystalDomain_iff.mpr
        ⟨le_of_lt hz.1, le_of_lt hz.2.1, le_of_lt hz.2.2.1, le_of_lt hz.2.2.2⟩)
  have hzero := hcurl 0 b b.contDiff b.hasCompactSupport htsupp
  let β := dislocationStrainGen L τ lam eps θ r₁ r₂ b₁ b₂
  have hβ00 : ∀ x ∈ Metric.closedBall p ρ,
      β x 0 0 = if x 0 < -r₁ - adjCoreRadiusOf r₁ lam eps then Real.cos θ else 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have hx0 : |x 0 - p 0| ≤ ρ :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - p) (0 : Fin 2)) hx
    have hx1 : |x 1 - p 1| ≤ ρ :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - p) (1 : Fin 2)) hx
    rw [abs_le] at hx0 hx1
    simp only [p, mkVec_apply_zero, mkVec_apply_one] at hx0 hx1
    split_ifs with hlt
    · have hleft : x ∈ leftStripGen L lam eps r₁ r₂ := by
        refine mem_leftStripGen_iff.mpr ⟨mem_crystalDomain_iff.mpr
          ⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith, ?_⟩
        rw [mem_coreUnionGen_iff]
        rintro (⟨k, _, hsq⟩ | ⟨k, _, hsq⟩)
        · have h := (mem_coreSquare_iff.mp hsq).1
          simp only [PiLp.sub_apply, transVec_apply_zero, sideSign_zero, neg_one_mul] at h
          linarith
        · have h := (mem_coreSquare_iff.mp hsq).1
          simp only [PiLp.sub_apply, transVec_apply_zero, sideSign_one] at h
          linarith
      dsimp only [β]
      rw [(leftStripGen_strain_eq hL hcore hle₁ hleft).1, rotMat_zero_zero, Real.cos_neg]
    · have hcore_mem : x ∈ coreUnionGen L lam eps r₁ r₂ := by
        refine mem_coreUnionGen_iff.mpr (Or.inl ⟨0, hk0, mem_coreSquare_iff.mpr ?_⟩)
        simp only [PiLp.sub_apply, transVec_apply_zero, transVec_apply_one, sideSign_zero,
          Nat.cast_zero, mul_zero, zero_add]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      dsimp only [β]
      rw [dislocationStrainGen_on_coreUnionGen hcore hle₁ hle₂ hcore_mem]
      rfl
  have hβ01 : ∀ x ∈ Metric.closedBall p ρ,
      β x 0 1 = if x 0 < -r₁ - adjCoreRadiusOf r₁ lam eps then Real.sin θ else 0 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have hx0 : |x 0 - p 0| ≤ ρ :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - p) (0 : Fin 2)) hx
    have hx1 : |x 1 - p 1| ≤ ρ :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - p) (1 : Fin 2)) hx
    rw [abs_le] at hx0 hx1
    simp only [p, mkVec_apply_zero, mkVec_apply_one] at hx0 hx1
    split_ifs with hlt
    · have hleft : x ∈ leftStripGen L lam eps r₁ r₂ := by
        refine mem_leftStripGen_iff.mpr ⟨mem_crystalDomain_iff.mpr
          ⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith, ?_⟩
        rw [mem_coreUnionGen_iff]
        rintro (⟨k, _, hsq⟩ | ⟨k, _, hsq⟩)
        · have h := (mem_coreSquare_iff.mp hsq).1
          simp only [PiLp.sub_apply, transVec_apply_zero, sideSign_zero, neg_one_mul] at h
          linarith
        · have h := (mem_coreSquare_iff.mp hsq).1
          simp only [PiLp.sub_apply, transVec_apply_zero, sideSign_one] at h
          linarith
      dsimp only [β]
      rw [(leftStripGen_strain_eq hL hcore hle₁ hleft).1, rotMat_zero_one, Real.sin_neg, neg_neg]
    · have hcore_mem : x ∈ coreUnionGen L lam eps r₁ r₂ := by
        refine mem_coreUnionGen_iff.mpr (Or.inl ⟨0, hk0, mem_coreSquare_iff.mpr ?_⟩)
        simp only [PiLp.sub_apply, transVec_apply_zero, transVec_apply_one, sideSign_zero,
          Nat.cast_zero, mul_zero, zero_add]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      dsimp only [β]
      rw [dislocationStrainGen_on_coreUnionGen hcore hle₁ hle₂ hcore_mem]
      rfl
  have hsub_Ω : tsupport (b : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ crystalDomain L :=
    (htsupp.trans sdiff_subset).trans interior_subset
  have hzero_out : ∀ x ∉ crystalDomain L,
      β x 0 0 * fderiv ℝ b x e₂ - β x 0 1 * fderiv ℝ b x e₁ = 0 := by
    intro x hx
    have hev : (b : EuclideanSpace ℝ (Fin 2) → ℝ) =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hsub_Ω h)
    have hfd : fderiv ℝ (b : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq hev]; simp
    simp [hfd]
  rw [← integral_indicator (isClosed_crystalDomain L).measurableSet,
    Set.indicator_eq_self.mpr (fun x hx ↦ by_contra fun hnot ↦ hx (hzero_out x hnot)),
    integral_euclidean_eq_prod_real] at hzero
  let g1 : ℝ × ℝ → ℝ := fun q ↦
    (if q.1 < -r₁ - adjCoreRadiusOf r₁ lam eps then Real.cos θ else 1) *
      fderiv ℝ b (mkVec q.1 q.2) e₂
  let g2 : ℝ × ℝ → ℝ := fun q ↦
    (if q.1 < -r₁ - adjCoreRadiusOf r₁ lam eps then Real.sin θ else 0) *
      fderiv ℝ b (mkVec q.1 q.2) e₁
  have heq_integrand : ∀ q : ℝ × ℝ,
      β (mkVec q.1 q.2) 0 0 * fderiv ℝ b (mkVec q.1 q.2) e₂ -
        β (mkVec q.1 q.2) 0 1 * fderiv ℝ b (mkVec q.1 q.2) e₁ = g1 q - g2 q := by
    intro q
    by_cases hmem : mkVec q.1 q.2 ∈ Metric.closedBall p ρ
    · dsimp only [g1, g2]
      rw [hβ00 _ hmem, hβ01 _ hmem]
      rfl
    · have hnot_ts : mkVec q.1 q.2 ∉ tsupport (b : EuclideanSpace ℝ (Fin 2) → ℝ) := by
        rw [b.tsupport_eq]; exact hmem
      have hev : (b : EuclideanSpace ℝ (Fin 2) → ℝ) =ᶠ[𝓝 (mkVec q.1 q.2)] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp hnot_ts
      have hfd : fderiv ℝ (b : EuclideanSpace ℝ (Fin 2) → ℝ) (mkVec q.1 q.2) = 0 := by
        rw [Filter.EventuallyEq.fderiv_eq hev]; simp
      simp [g1, g2, hfd]
  simp_rw [heq_integrand] at hzero
  have hd2_cont : Continuous fun x ↦ fderiv ℝ (b : EuclideanSpace ℝ (Fin 2) → ℝ) x e₂ :=
    (contDiff_partial_one_real b.contDiff).continuous
  have hd1_cont : Continuous fun x ↦ fderiv ℝ (b : EuclideanSpace ℝ (Fin 2) → ℝ) x e₁ :=
    (contDiff_partial_zero_real b.contDiff).continuous
  have hmk_left : ∀ y : ℝ, Continuous fun t : ℝ ↦ mkVec t y := fun y ↦ by
    have heq : (fun t : ℝ ↦ mkVec t y) = fun t ↦ t • e₁ + mkVec 0 y := by
      funext t; ext <;> simp
    rw [heq]; fun_prop
  have hmk_right : ∀ x₀ : ℝ, Continuous fun t : ℝ ↦ mkVec x₀ t := fun x₀ ↦ by
    have heq : (fun t : ℝ ↦ mkVec x₀ t) = fun t ↦ t • e₂ + mkVec x₀ 0 := by
      funext t; ext <;> simp
    rw [heq]; fun_prop
  have hg1_int : Integrable g1 (volume.prod volume) := by
    have hmeas : Measurable
        (fun q : ℝ × ℝ ↦ if q.1 < -r₁ - adjCoreRadiusOf r₁ lam eps then Real.cos θ else 1) :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const
        measurable_const
    have hb2_int : Integrable (fun q : ℝ × ℝ ↦ fderiv ℝ b (mkVec q.1 q.2) e₂)
        (volume.prod volume) := by
      rw [← integrable_euclidean_iff_prod_real (f := fun x ↦ fderiv ℝ b x e₂)]
      exact hd2_cont.integrable_of_hasCompactSupport (b.hasCompactSupport.mono' fun x hx ↦ by
        by_contra hnot
        have hfd : fderiv ℝ (b : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := by
          rw [Filter.EventuallyEq.fderiv_eq (notMem_tsupport_iff_eventuallyEq.mp hnot)]; simp
        exact hx (by simp [hfd]))
    refine hb2_int.bdd_mul (c := 1) hmeas.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    split_ifs <;> simp [Real.abs_cos_le_one]
  have hg2_int : Integrable g2 (volume.prod volume) := by
    have hmeas : Measurable
        (fun q : ℝ × ℝ ↦ if q.1 < -r₁ - adjCoreRadiusOf r₁ lam eps then Real.sin θ else 0) :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const
        measurable_const
    have hb1_int : Integrable (fun q : ℝ × ℝ ↦ fderiv ℝ b (mkVec q.1 q.2) e₁)
        (volume.prod volume) := by
      rw [← integrable_euclidean_iff_prod_real (f := fun x ↦ fderiv ℝ b x e₁)]
      exact hd1_cont.integrable_of_hasCompactSupport (b.hasCompactSupport.mono' fun x hx ↦ by
        by_contra hnot
        have hfd : fderiv ℝ (b : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := by
          rw [Filter.EventuallyEq.fderiv_eq (notMem_tsupport_iff_eventuallyEq.mp hnot)]; simp
        exact hx (by simp [hfd]))
    refine hb1_int.bdd_mul (c := 1) hmeas.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    split_ifs <;> simp [Real.abs_sin_le_one]
  rw [integral_sub hg1_int hg2_int, integral_prod _ hg1_int, integral_prod_symm _ hg2_int] at hzero
  have h1_zero : (∫ x₀ : ℝ, ∫ x₁ : ℝ, g1 (x₀, x₁)) = 0 := by
    have hinner : ∀ x₀ : ℝ, (∫ x₁ : ℝ, g1 (x₀, x₁)) = 0 := by
      intro x₀
      dsimp only [g1]
      rw [integral_const_mul (r := if x₀ < -r₁ - adjCoreRadiusOf r₁ lam eps then Real.cos θ else 1)]
      have hvanish : ∀ x₁ : ℝ, x₁ ∉ Icc (-2 * L) 0 → b (mkVec x₀ x₁) = 0 := by
        intro x₁ hx₁
        by_contra hne
        have hΩ := mem_crystalDomain_iff.mp
          (hsub_Ω (subset_tsupport _ (Function.mem_support.mpr hne)))
        simp only [mkVec_apply_one] at hΩ
        exact hx₁ ⟨hΩ.2.2.1, hΩ.2.2.2⟩
      have hsupp_sub : Function.support (fun x₁ ↦ fderiv ℝ b (mkVec x₀ x₁) e₂) ⊆
          Ioc (-2 * L - 1) 1 := by
        intro x₁ hx₁
        by_contra hnot
        have hnot2 : x₁ ∉ Icc (-2 * L) 0 := fun h ↦ hnot ⟨by linarith [h.1], by linarith [h.2]⟩
        have hev : (fun t ↦ b (mkVec x₀ t)) =ᶠ[𝓝 x₁] (fun _ ↦ (0 : ℝ)) := by
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hnot2] with t ht
          exact hvanish t ht
        have hd : deriv (fun t ↦ b (mkVec x₀ t)) x₁ = 0 := by
          rw [Filter.EventuallyEq.deriv_eq hev]; simp
        rw [(hasDerivAt_line_one_real b.contDiff x₀ x₁).deriv] at hd
        exact hx₁ hd
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x₁ hx₁ ↦ Function.notMem_support.mp fun h ↦ hx₁ (hsupp_sub h)),
        ← intervalIntegral.integral_of_le (by linarith)]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ b (mkVec x₀ t))
        (f' := fun t ↦ fderiv ℝ b (mkVec x₀ t) e₂)
        (a := -2 * L - 1) (b := 1)
        (fun t _ ↦ hasDerivAt_line_one_real b.contDiff x₀ t)
        ((hd2_cont.comp (hmk_right x₀)).intervalIntegrable _ _)
      rw [hftc, hvanish 1 (by simp), hvanish (-2 * L - 1) (by simp)]
      ring
    simp [hinner]
  have h2_val : (∫ x₁ : ℝ, ∫ x₀ : ℝ, g2 (x₀, x₁)) =
      Real.sin θ * ∫ x₁ : ℝ, b (mkVec (-r₁ - adjCoreRadiusOf r₁ lam eps) x₁) := by
    have hinner : ∀ x₁ : ℝ,
        (∫ x₀ : ℝ, g2 (x₀, x₁)) =
          Real.sin θ * b (mkVec (-r₁ - adjCoreRadiusOf r₁ lam eps) x₁) := by
      intro x₁
      have hvanish : ∀ x₀ : ℝ, x₀ ∉ Icc (-L) L → b (mkVec x₀ x₁) = 0 := by
        intro x₀ hx₀
        by_contra hne
        have hΩ := mem_crystalDomain_iff.mp
          (hsub_Ω (subset_tsupport _ (Function.mem_support.mpr hne)))
        simp only [mkVec_apply_zero] at hΩ
        exact hx₀ ⟨hΩ.1, hΩ.2.1⟩
      have hsupp_sub : Function.support (fun x₀ ↦ g2 (x₀, x₁)) ⊆
          Ioc (-L - 1) (-r₁ - adjCoreRadiusOf r₁ lam eps) := by
        intro x₀ hx₀
        dsimp only [g2] at hx₀
        rw [Function.mem_support] at hx₀
        have hlt : x₀ < -r₁ - adjCoreRadiusOf r₁ lam eps := by
          by_contra hge; simp [hge] at hx₀
        refine ⟨?_, le_of_lt hlt⟩
        by_contra hle
        have hnot2 : x₀ ∉ Icc (-L) L := fun h ↦ hle (by linarith [h.1])
        have hev : (fun t ↦ b (mkVec t x₁)) =ᶠ[𝓝 x₀] (fun _ ↦ (0 : ℝ)) := by
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hnot2] with t ht
          exact hvanish t ht
        have hd : deriv (fun t ↦ b (mkVec t x₁)) x₀ = 0 := by
          rw [Filter.EventuallyEq.deriv_eq hev]; simp
        rw [(hasDerivAt_line_zero_real b.contDiff x₀ x₁).deriv] at hd
        simp [hd] at hx₀
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x₀ hx₀ ↦ Function.notMem_support.mp fun h ↦ hx₀ (hsupp_sub h)),
        ← intervalIntegral.integral_of_le (by linarith)]
      have hne_ae : ∀ᵐ x₀ : ℝ, x₀ ≠ -r₁ - adjCoreRadiusOf r₁ lam eps := by
        rw [ae_iff]
        have hset : {a : ℝ | ¬ a ≠ -r₁ - adjCoreRadiusOf r₁ lam eps} =
            {-r₁ - adjCoreRadiusOf r₁ lam eps} := by ext a; simp
        rw [hset]
        exact measure_singleton _
      have hcongr : (∫ x₀ in (-L - 1)..(-r₁ - adjCoreRadiusOf r₁ lam eps), g2 (x₀, x₁)) =
          ∫ x₀ in (-L - 1)..(-r₁ - adjCoreRadiusOf r₁ lam eps),
            Real.sin θ * fderiv ℝ b (mkVec x₀ x₁) e₁ := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hne_ae] with x₀ hx₀_ne hx₀
        rw [uIoc_of_le (by linarith)] at hx₀
        have hlt : x₀ < -r₁ - adjCoreRadiusOf r₁ lam eps := lt_of_le_of_ne hx₀.2 hx₀_ne
        simp [g2, hlt]
      rw [hcongr, intervalIntegral.integral_const_mul]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ b (mkVec t x₁))
        (f' := fun t ↦ fderiv ℝ b (mkVec t x₁) e₁)
        (a := -L - 1) (b := -r₁ - adjCoreRadiusOf r₁ lam eps)
        (fun t _ ↦ hasDerivAt_line_zero_real b.contDiff t x₁)
        ((hd1_cont.comp (hmk_left x₁)).intervalIntegrable _ _)
      rw [hftc, hvanish (-L - 1) (by simp), sub_zero]
    simp_rw [hinner, integral_const_mul]
  rw [h1_zero, zero_sub, h2_val, neg_eq_zero, mul_eq_zero] at hzero
  rcases hzero with hsin0 | hint0
  · exact hsinθ hsin0
  · have hcont_line : Continuous fun x₁ : ℝ ↦ b (mkVec (-r₁ - adjCoreRadiusOf r₁ lam eps) x₁) :=
      b.continuous.comp (hmk_right (-r₁ - adjCoreRadiusOf r₁ lam eps))
    have hsupp_line :
        Function.support (fun x₁ : ℝ ↦ b (mkVec (-r₁ - adjCoreRadiusOf r₁ lam eps) x₁)) ⊆
          Icc (-2 * L - 1) 1 := by
      intro x₁ hx₁
      have hΩ := mem_crystalDomain_iff.mp
        (hsub_Ω (subset_tsupport _ (Function.mem_support.mpr hx₁)))
      simp only [mkVec_apply_one] at hΩ
      exact ⟨by linarith [hΩ.2.2.1], by linarith [hΩ.2.2.2]⟩
    have hint_line :
        Integrable (fun x₁ : ℝ ↦ b (mkVec (-r₁ - adjCoreRadiusOf r₁ lam eps) x₁)) volume :=
      hcont_line.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp_line)
    have hpos_at : 0 < b (mkVec (-r₁ - adjCoreRadiusOf r₁ lam eps) (-r₁)) := by
      have hmem_p : mkVec (-r₁ - adjCoreRadiusOf r₁ lam eps) (-r₁) ∈
          Metric.closedBall p (ρ / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsq : ‖mkVec (-r₁ - adjCoreRadiusOf r₁ lam eps) (-r₁) - p‖ ^ 2 = (ρ / 4) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [p, Real.norm_eq_abs, abs_of_pos hρ_pos]
        nlinarith [norm_nonneg (mkVec (-r₁ - adjCoreRadiusOf r₁ lam eps) (-r₁) - p)]
      rw [b.one_of_mem_closedBall hmem_p]
      norm_num
    have hnonneg :
        ∀ x₁ : ℝ, 0 ≤ b (mkVec (-r₁ - adjCoreRadiusOf r₁ lam eps) x₁) := fun _ ↦ b.nonneg
    have hline_zero := (integral_eq_zero_iff_of_nonneg hnonneg hint_line).mp hint0
    have hzero_at := congr_fun
      ((hcont_line.ae_eq_iff_eq (μ := volume) continuous_const).mp hline_zero) (-r₁)
    change b (mkVec (-r₁ - adjCoreRadiusOf r₁ lam eps) (-r₁)) = 0 at hzero_at
    linarith

end Papers.arxiv_2604_20287
