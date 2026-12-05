module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Cheng, Baixiang Wu, Jun Xian, "Stable
   phase retrieval from short-time linear canonical transforms of signals in Gaussian
   shift-invariant spaces", arXiv:2605.07842, https://arxiv.org/abs/2605.07842. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07842.Algorithm

/-!
# Robustness of the Discrete STLCT Reconstruction Algorithm

This module formalizes the conditioning factor `κ_{f, γ}` (`condFactor`), the main robustness
theorem for Algorithm 1 (Theorem 5.4), the noiseless refinement
(Remark 5.5, constant `33 / 16`), the Gabor STFT specialization (Remark 5.6), and a constructive
non-degenerate parameter witness (`exists_algorithm_robustness_witness`, `A = !![2, 3; 1, 2]`)
from Subsections 5.3--5.4 of `arXiv:2605.07842`.

## Main declarations

* `condFactor`, `condFactor_def`
* `algorithm_robustness`, `algorithm_robustness_noiseless`, `algorithm_robustness_gabor`
* `exists_algorithm_robustness_witness`

## Source correspondence

Corresponds to Subsections 5.3--5.4 (`\label{kappa-def.eq}`,
Remarks 5.5--5.6, and Subsection 5.4) of `stlct_pr_arXiv.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform Real InnerProductSpace ComplexConjugate MatrixGroups

namespace Papers.arxiv_2605_07842

/-! ### Subsection 5.3: Conditioning Factor and Robustness of Algorithm 1 (Theorem 5.4) -/

/-- Conditioning factor `κ_{f, γ} := max {1, ‖f‖_{L^∞(I)}} / min {γ, γ²}`
(Eq. (5.11)). -/
def condFactor (I : Set ℝ) (f : ℝ → ℂ) (γ : ℝ) : ℝ :=
  max 1 (linftyNormOn I f) / min γ (γ ^ 2)

theorem condFactor_def (I : Set ℝ) (f : ℝ → ℂ) (γ : ℝ) :
    condFactor I f γ = max 1 (linftyNormOn I f) / min γ (γ ^ 2) := by rfl

private lemma anchor_count_sub_two_le {r s : ℝ} (hr : 0 < r) {J : ℕ} (hJ3 : 3 ≤ J)
    {p : Fin J → ℝ} (hp : StrictMono p) (hp0 : p ⟨0, by omega⟩ = -s)
    (hpJ : p ⟨J - 1, by omega⟩ = s)
    (hsep : ∀ j : ℕ, (hj : j + 2 < J) → r ≤ p ⟨j + 2, hj⟩ - p ⟨j, by omega⟩) :
    ((J - 2 : ℕ) : ℝ) ≤ 4 * s / r := by
  have hsum_ge : ((J - 2 : ℕ) : ℝ) * r ≤
      ∑ j ∈ Finset.range (J - 2),
        (p ⟨if h : j + 2 < J then j + 2 else 0, by split_ifs <;> omega⟩ -
          p ⟨if h : j < J then j else 0, by split_ifs <;> omega⟩) := by
    calc ((J - 2 : ℕ) : ℝ) * r = ∑ _ ∈ Finset.range (J - 2), r := by simp
      _ ≤ _ := Finset.sum_le_sum fun j hj ↦ by
          rw [Finset.mem_range] at hj
          have hj2 : j + 2 < J := by omega
          have hj0 : j < J := by omega
          simp only [hj2, hj0, ↓reduceDIte]
          exact hsep j hj2
  have htel :
      (∑ j ∈ Finset.range (J - 2),
        (p ⟨if h : j + 2 < J then j + 2 else 0, by split_ifs <;> omega⟩ -
          p ⟨if h : j < J then j else 0, by split_ifs <;> omega⟩)) =
      (p ⟨J - 1, by omega⟩ + p ⟨J - 2, by omega⟩) -
        (p ⟨1, by omega⟩ + p ⟨0, by omega⟩) := by
    let g : ℕ → ℝ := fun k ↦ p ⟨if h : k < J then k else 0, by split_ifs <;> omega⟩
    have hstep (m : ℕ) :
        (∑ j ∈ Finset.range m, (g (j + 2) - g j)) =
          (g (m + 1) + g m) - (g 1 + g 0) := by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    have heq : (∑ j ∈ Finset.range (J - 2),
        (p ⟨if h : j + 2 < J then j + 2 else 0, by split_ifs <;> omega⟩ -
          p ⟨if h : j < J then j else 0, by split_ifs <;> omega⟩)) =
        ∑ j ∈ Finset.range (J - 2), (g (j + 2) - g j) := rfl
    rw [heq, hstep (J - 2)]
    have h1 : J - 2 + 1 = J - 1 := by omega
    have hJ1 : J - 1 < J := by omega
    have hJ2 : J - 2 < J := by omega
    have h01 : 1 < J := by omega
    have h00 : 0 < J := by omega
    dsimp only [g]
    simp only [h1, hJ1, hJ2, h01, h00, ↓reduceDIte]
  rw [htel] at hsum_ge
  have hp1_gt : -s < p ⟨1, by omega⟩ := by
    rw [← hp0]; exact hp (by simp [Fin.lt_def])
  have hpJ2_lt : p ⟨J - 2, by omega⟩ < s := by
    rw [← hpJ]; exact hp (by simp only [Fin.lt_def]; omega)
  have hsum_le : (p ⟨J - 1, by omega⟩ + p ⟨J - 2, by omega⟩) -
      (p ⟨1, by omega⟩ + p ⟨0, by omega⟩) ≤ 4 * s := by
    rw [hp0, hpJ]; linarith
  exact (le_div_iff₀ hr).mpr (by linarith)

private lemma mem_Icc_anchor_partition {J : ℕ} (hJ : 2 ≤ J) {p : Fin J → ℝ} (hp : StrictMono p)
    {t : ℝ} (ht : t ∈ Set.Icc (p ⟨0, by omega⟩) (p ⟨J - 1, by omega⟩)) :
    let μ₀ : ℕ := (J - 1) / 2
    t ∈ Set.Icc (p ⟨μ₀, by omega⟩) (p ⟨μ₀ + 1, by omega⟩) ∨
      (∃ j : Fin (J - 1), j.1 < μ₀ ∧
        t ∈ Set.Ico (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩)) ∨
      (∃ j : Fin (J - 1), μ₀ < j.1 ∧
        t ∈ Set.Ioc (p ⟨j.1, by omega⟩) (p ⟨j.1 + 1, by omega⟩)) := by
  intro μ₀
  by_cases hmid : t ∈ Set.Icc (p ⟨μ₀, by omega⟩) (p ⟨μ₀ + 1, by omega⟩)
  · exact Or.inl hmid
  · by_cases hlt_μ : t < p ⟨μ₀, by omega⟩
    · right; left
      let S : Finset (Fin (J - 1)) :=
        Finset.univ.filter (fun j : Fin (J - 1) ↦ p ⟨j.1, by omega⟩ ≤ t)
      have h0_mem : (⟨0, by omega⟩ : Fin (J - 1)) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1⟩
      let j := S.max' ⟨⟨0, by omega⟩, h0_mem⟩
      have hj_le : p ⟨j.1, by omega⟩ ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S _)).2
      have hj_lt_μ : j.1 < μ₀ := by
        by_contra hge
        have hle : p ⟨μ₀, by omega⟩ ≤ p ⟨j.1, by omega⟩ :=
          hp.monotone (by simp only [Fin.le_def]; omega)
        linarith
      have ht_lt_next : t < p ⟨j.1 + 1, by omega⟩ := by
        by_contra hge
        push Not at hge
        have h1_lt : j.1 + 1 < J - 1 := by omega
        have hmem : (⟨j.1 + 1, h1_lt⟩ : Fin (J - 1)) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
        have hmax := Finset.le_max' S ⟨j.1 + 1, h1_lt⟩ hmem
        simp only [Fin.le_def] at hmax; omega
      exact ⟨j, hj_lt_μ, hj_le, ht_lt_next⟩
    · push Not at hlt_μ
      have hgt_μ1 : p ⟨μ₀ + 1, by omega⟩ < t := by
        by_contra hle; push Not at hle
        exact hmid ⟨hlt_μ, hle⟩
      right; right
      let S : Finset (Fin (J - 1)) :=
        Finset.univ.filter (fun j : Fin (J - 1) ↦ t ≤ p ⟨j.1 + 1, by omega⟩)
      have hlast_lt : J - 2 < J - 1 := by omega
      have hlast_mem : (⟨J - 2, hlast_lt⟩ : Fin (J - 1)) ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have heq : (⟨(J - 2) + 1, by omega⟩ : Fin J) = ⟨J - 1, by omega⟩ := by
          ext; dsimp only; omega
        simpa [heq] using ht.2
      let j := S.min' ⟨⟨J - 2, hlast_lt⟩, hlast_mem⟩
      have ht_le_next : t ≤ p ⟨j.1 + 1, by omega⟩ :=
        (Finset.mem_filter.mp (Finset.min'_mem S _)).2
      have hμ_lt_j : μ₀ < j.1 := by
        by_contra hle
        have hp_le : p ⟨j.1 + 1, by omega⟩ ≤ p ⟨μ₀ + 1, by omega⟩ :=
          hp.monotone (by simp only [Fin.le_def]; omega)
        linarith
      have hp_lt_t : p ⟨j.1, by omega⟩ < t := by
        by_contra hle; push Not at hle
        have hj_pos : 0 < j.1 := by omega
        have hprev_lt : j.1 - 1 < J - 1 := by omega
        have hmem : (⟨j.1 - 1, hprev_lt⟩ : Fin (J - 1)) ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have heq : (⟨(j.1 - 1) + 1, by omega⟩ : Fin J) = ⟨j.1, by omega⟩ := by
            ext; dsimp only; omega
          simpa [heq] using hle
        have hmin := Finset.min'_le S ⟨j.1 - 1, hprev_lt⟩ hmem
        simp only [Fin.le_def] at hmin; omega
      exact ⟨j, hμ_lt_j, hp_lt_t, ht_le_next⟩

/-- Core deterministic propagation theorem from local discretization control
`E_j(ξ) ≤ r ε₀ / (4 s)`: proves both Theorem 5.4 (`ε₀ = ε`) and Remark 5.5 (`ε₀ = (3 / 4) ε`). -/
private theorem algorithm_robustness_of_localDiscError_le {A : SL(2, ℝ)} {σ β h r γ s ε₀ : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hr : 0 < r) (hγ : 0 < γ) (hs : 0 < s) (hrs : r ≤ 2 * s)
    {f : ℝ → ℂ} (hf : MemShiftInvariantInfty σ β f) {N H : ℕ} {Y : ℤ → ℤ → ℝ}
    (hε₀_pos : 0 < ε₀)
    (hε₀_le : ε₀ ≤ min (γ ^ 2) (γ ^ 3 / linftyNormOn (Set.Icc (-s) s) f))
    {J : ℕ} {p : Fin J → ℝ}
    (hanchor : IsValidAnchorSelection σ β h N H Y r ((3 / 2) * γ ^ 2) s p)
    (hE_le : ∀ j : Fin J, ∀ ξ ∈ Set.Icc 0 r,
      localDiscError A σ β h N H f Y p j ξ ≤ r * ε₀ / (4 * s)) :
    let I := Set.Icc (-s) s
    SatisfiesConditionP f p γ ∧ (∀ k : Fin (J - 1), ‖phaseTransition A σ β h N H Y p k‖ = 1 ∧
      localRecon A σ β h N H Y p ⟨k.1, by omega⟩ (p ⟨k.1 + 1, by omega⟩ - p ⟨k.1, by omega⟩) ≠ 0) ∧
      phaseDistOn I f (stlctReconstruct A σ β h N H Y p) ≤ (11 / 4) * ε₀ * condFactor I f γ := by
  intro I
  obtain ⟨hJ, hp_mono, hp0, hpJ, hA_ge, hp_adj, hp_sep⟩ :=
    isValidAnchorSelection_iff.mp hanchor
  have hf_cont := continuous_of_memShiftInvariantInfty hσ hβ hf
  let B_loc : ℝ := r * ε₀ / (4 * s)
  have hBloc_pos : 0 < B_loc := by dsimp only [B_loc]; positivity
  have hBloc_le_half : B_loc ≤ ε₀ / 2 := by
    dsimp only [B_loc]
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    nlinarith
  have hε₀_γ2 : ε₀ ≤ γ ^ 2 := hε₀_le.trans (min_le_left _ _)
  -- Step 1: Verify Condition (P)
  have hf_anchor (j : Fin J) : γ ≤ ‖f (p j)‖ := by
    have hE0 : |‖f (p j)‖ ^ 2 - anchorMag σ β h N H Y p j| ≤ γ ^ 2 / 2 := by
      rw [← localDiscError_zero_eq A]
      exact (hE_le j 0 ⟨le_rfl, hr.le⟩).trans (hBloc_le_half.trans (by linarith))
    have hAj : (3 / 2) * γ ^ 2 ≤ anchorMag σ β h N H Y p j := by
      rw [anchorMag_apply]; exact hA_ge j
    have hsq_ge : γ ^ 2 ≤ ‖f (p j)‖ ^ 2 := by linarith [(abs_le.mp hE0).1]
    nlinarith [norm_nonneg (f (p j))]
  have hCondP : SatisfiesConditionP f p γ :=
    satisfiesConditionP_iff.mpr ⟨hJ, hp_mono, hγ, hf_anchor⟩
  have hI_nondeg : -s < s := by linarith
  have hnorm_I_pos : 0 < linftyNormOn I f := by
    have h0_in : p ⟨0, by omega⟩ ∈ I := by rw [hp0]; exact ⟨le_rfl, by linarith⟩
    exact hγ.trans_le ((hf_anchor ⟨0, by omega⟩).trans
      (norm_le_linftyNormOn_Icc hI_nondeg hf_cont h0_in))
  have hε₀_f_le : ε₀ * linftyNormOn I f ≤ γ ^ 3 :=
    (le_div_iff₀ hnorm_I_pos).mp (hε₀_le.trans (min_le_right _ _))
  -- Anchor unit phases `u j := f (p j) / ‖f (p j)‖`
  have hf_ne (j : Fin J) : f (p j) ≠ 0 := by
    intro h0; have := hf_anchor j; rw [h0, norm_zero] at this; linarith
  let u : Fin J → ℂ := fun j ↦ f (p j) / (‖f (p j)‖ : ℂ)
  have hu_norm (j : Fin J) : ‖u j‖ = 1 := by
    dsimp only [u]
    have hpos : 0 < ‖f (p j)‖ := hγ.trans_le (hf_anchor j)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
  -- Local reconstruction error at anchor `j` for `ξ ∈ [0, r]` with `p j + ξ ∈ I` (Eq. (5.20))
  have hlocal_err (j : Fin J) {ξ : ℝ} (hξ : ξ ∈ Set.Icc 0 r) (ht_in : p j + ξ ∈ I) :
      ‖f (p j + ξ) - u j * localRecon A σ β h N H Y p j ξ‖ ≤
        (localDiscError A σ β h N H f Y p j 0 / (2 * γ ^ 2)) * linftyNormOn I f +
          localDiscError A σ β h N H f Y p j ξ / γ := by
    let Aj : ℝ := anchorMag σ β h N H Y p j
    have hAj_ge : (3 / 2) * γ ^ 2 ≤ Aj := by
      dsimp only [Aj]; rw [anchorMag_apply]; exact hA_ge j
    have hrtA_ge : γ ≤ Real.sqrt Aj := by
      have h1 : γ ^ 2 ≤ Aj := by linarith [sq_pos_of_pos hγ]
      exact (Real.sqrt_sq hγ.le).symm.trans_le (Real.sqrt_le_sqrt h1)
    have hrtA_pos : 0 < Real.sqrt Aj := hγ.trans_le hrtA_ge
    have hfp_pos : 0 < ‖f (p j)‖ := hγ.trans_le (hf_anchor j)
    have hnorm_su : ‖star (u j)‖ = 1 := by rw [norm_star, hu_norm]
    have hsu_mul : star (u j) * u j = 1 := by
      dsimp only [u]
      rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_div_comm,
        Complex.conj_mul', ← sq, ← Complex.ofReal_pow,
        div_self (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hfp_pos).ne')]
    have hlhs_eq :
        ‖f (p j + ξ) - u j * localRecon A σ β h N H Y p j ξ‖ =
          ‖star (u j) * f (p j + ξ) - localRecon A σ β h N H Y p j ξ‖ := by
      calc ‖f (p j + ξ) - u j * localRecon A σ β h N H Y p j ξ‖
          = ‖star (u j) * (f (p j + ξ) - u j * localRecon A σ β h N H Y p j ξ)‖ := by
            rw [norm_mul, hnorm_su, one_mul]
        _ = ‖star (u j) * f (p j + ξ) - localRecon A σ β h N H Y p j ξ‖ := by
            rw [mul_sub, ← mul_assoc, hsu_mul, one_mul]
    rw [hlhs_eq]
    let mid_term : ℂ := (star (f (p j)) / (Real.sqrt Aj : ℂ)) * f (p j + ξ)
    have hterm1 :
        ‖star (u j) * f (p j + ξ) - mid_term‖ ≤
          (localDiscError A σ β h N H f Y p j 0 / (2 * γ ^ 2)) * linftyNormOn I f := by
      have hfactor :
          star (u j) * f (p j + ξ) - mid_term =
            (star (f (p j)) * (((‖f (p j)‖ : ℂ)⁻¹) - ((Real.sqrt Aj : ℂ)⁻¹))) *
              f (p j + ξ) := by
        dsimp only [u, mid_term]
        rw [Complex.star_def, map_div₀, Complex.conj_ofReal, ← Complex.star_def]
        ring
      have hcoeff :
          ‖star (f (p j)) * (((‖f (p j)‖ : ℂ)⁻¹) - ((Real.sqrt Aj : ℂ)⁻¹))‖ =
            localDiscError A σ β h N H f Y p j 0 /
              (Real.sqrt Aj * (‖f (p j)‖ + Real.sqrt Aj)) := by
        rw [norm_mul, norm_star, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          inv_sub_inv hfp_pos.ne' hrtA_pos.ne', abs_div,
          abs_of_pos (mul_pos hfp_pos hrtA_pos)]
        have hdiv1 : ‖f (p j)‖ * (|Real.sqrt Aj - ‖f (p j)‖| / (‖f (p j)‖ * Real.sqrt Aj)) =
            |‖f (p j)‖ - Real.sqrt Aj| / Real.sqrt Aj := by
          rw [abs_sub_comm]; field_simp [hfp_pos.ne', hrtA_pos.ne']
        have hdiff_sq :
            |‖f (p j)‖ - Real.sqrt Aj| =
              |‖f (p j)‖ ^ 2 - Aj| / (‖f (p j)‖ + Real.sqrt Aj) := by
          have hpos_sum : 0 < ‖f (p j)‖ + Real.sqrt Aj := add_pos hfp_pos hrtA_pos
          have hAj_nn : 0 ≤ Aj := by linarith [sq_pos_of_pos hγ, hAj_ge]
          have hsq_eq : ‖f (p j)‖ ^ 2 - Aj =
              (‖f (p j)‖ - Real.sqrt Aj) * (‖f (p j)‖ + Real.sqrt Aj) := by
            calc ‖f (p j)‖ ^ 2 - Aj = ‖f (p j)‖ ^ 2 - (Real.sqrt Aj) ^ 2 := by
                  rw [Real.sq_sqrt hAj_nn]
              _ = (‖f (p j)‖ - Real.sqrt Aj) * (‖f (p j)‖ + Real.sqrt Aj) := by ring
          rw [hsq_eq, abs_mul, abs_of_pos hpos_sum, mul_div_cancel_right₀ _ hpos_sum.ne']
        rw [hdiv1, hdiff_sq, div_div, localDiscError_zero_eq A]
        dsimp only [Aj]; ring
      have hden_ge : 2 * γ ^ 2 ≤ Real.sqrt Aj * (‖f (p j)‖ + Real.sqrt Aj) := by
        have hsum_ge : 2 * γ ≤ ‖f (p j)‖ + Real.sqrt Aj := by linarith [hf_anchor j]
        calc 2 * γ ^ 2 = γ * (2 * γ) := by ring
          _ ≤ Real.sqrt Aj * (‖f (p j)‖ + Real.sqrt Aj) :=
              mul_le_mul hrtA_ge hsum_ge (by positivity) hrtA_pos.le
      rw [hfactor, norm_mul, hcoeff]
      exact mul_le_mul
        (div_le_div_of_nonneg_left (localDiscError_nonneg A σ β h N H f Y p j 0)
          (by positivity) hden_ge)
        (norm_le_linftyNormOn_Icc hI_nondeg hf_cont ht_in)
        (norm_nonneg _)
        (div_nonneg (localDiscError_nonneg A σ β h N H f Y p j 0) (by positivity))
    have hterm2 :
        ‖mid_term - localRecon A σ β h N H Y p j ξ‖ ≤
          localDiscError A σ β h N H f Y p j ξ / γ := by
      have htp : star (tensorProd f ξ (p j + ξ)) = star (f (p j)) * f (p j + ξ) := by
        rw [tensorProd_apply, add_sub_cancel_right, star_mul', star_star, mul_comm]
      have hmid_eq : mid_term = star (tensorProd f ξ (p j + ξ)) / (Real.sqrt Aj : ℂ) := by
        dsimp only [mid_term]; rw [htp]; ring
      rw [hmid_eq, localRecon_eq_star_localDiscApprox_div A, ← sub_div, ← star_sub,
        norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hrtA_pos.le,
        ← localDiscError_def]
      exact div_le_div_of_nonneg_left (localDiscError_nonneg A σ β h N H f Y p j ξ) hγ hrtA_ge
    exact (norm_sub_le_norm_sub_add_norm_sub _ mid_term _).trans (add_le_add hterm1 hterm2)
  -- Step 2: Phase transition factors `ρ_k` are well-defined and unimodular
  have hp_in_I (j : Fin J) : p j ∈ I := by
    refine ⟨?_, ?_⟩
    · rw [← hp0]; exact hp_mono.monotone (by simp [Fin.le_def])
    · rw [← hpJ]; exact hp_mono.monotone (by simp only [Fin.le_def]; omega)
  have hrho_well (k : Fin (J - 1)) :
      ‖phaseTransition A σ β h N H Y p k‖ = 1 ∧
        localRecon A σ β h N H Y p ⟨k.1, by omega⟩
          (p ⟨k.1 + 1, by omega⟩ - p ⟨k.1, by omega⟩) ≠ 0 := by
    let j0 : Fin J := ⟨k.1, by omega⟩
    let j1 : Fin J := ⟨k.1 + 1, by omega⟩
    let Δp : ℝ := p j1 - p j0
    have hΔp_pos : 0 < Δp := sub_pos.mpr (hp_mono (by simp only [Fin.lt_def, j0, j1]; omega))
    have hΔp_le : Δp ≤ r := hp_adj k.1 (by omega)
    have ht_eq : p j0 + Δp = p j1 := by dsimp only [Δp]; ring
    have herr := hlocal_err j0 ⟨hΔp_pos.le, hΔp_le⟩ (ht_eq ▸ hp_in_I j1)
    rw [ht_eq] at herr
    have hE0_le : localDiscError A σ β h N H f Y p j0 0 ≤ ε₀ / 2 :=
      (hE_le j0 0 ⟨le_rfl, hr.le⟩).trans hBloc_le_half
    have hEΔ_le : localDiscError A σ β h N H f Y p j0 Δp ≤ ε₀ / 2 :=
      (hE_le j0 Δp ⟨hΔp_pos.le, hΔp_le⟩).trans hBloc_le_half
    have herr_34 : ‖f (p j1) - u j0 * localRecon A σ β h N H Y p j0 Δp‖ ≤ 3 * γ / 4 := by
      have h1 : (localDiscError A σ β h N H f Y p j0 0 / (2 * γ ^ 2)) * linftyNormOn I f ≤
          γ / 4 := by
        calc (localDiscError A σ β h N H f Y p j0 0 / (2 * γ ^ 2)) * linftyNormOn I f
            ≤ ((ε₀ / 2) / (2 * γ ^ 2)) * linftyNormOn I f :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hE0_le (by positivity)) hnorm_I_pos.le
          _ = (ε₀ * linftyNormOn I f) / (4 * γ ^ 2) := by ring
          _ ≤ γ ^ 3 / (4 * γ ^ 2) :=
              div_le_div_of_nonneg_right hε₀_f_le (by positivity)
          _ = γ / 4 := by field_simp [hγ.ne']
      have h2 : localDiscError A σ β h N H f Y p j0 Δp / γ ≤ γ / 2 := by
        calc localDiscError A σ β h N H f Y p j0 Δp / γ
            ≤ (ε₀ / 2) / γ := div_le_div_of_nonneg_right hEΔ_le hγ.le
          _ ≤ (γ ^ 2 / 2) / γ := by gcongr
          _ = γ / 2 := by field_simp [hγ.ne']
      linarith [herr]
    have hnorm_R_ge : γ / 4 ≤ ‖localRecon A σ β h N H Y p j0 Δp‖ := by
      have htri : ‖f (p j1)‖ ≤
          ‖u j0 * localRecon A σ β h N H Y p j0 Δp‖ +
            ‖f (p j1) - u j0 * localRecon A σ β h N H Y p j0 Δp‖ :=
        norm_le_insert' _ _
      rw [norm_mul, hu_norm, one_mul] at htri
      linarith [hf_anchor j1]
    have hR_pos : 0 < ‖localRecon A σ β h N H Y p j0 Δp‖ :=
      (by positivity : 0 < γ / 4).trans_le hnorm_R_ge
    have hR_ne : localRecon A σ β h N H Y p j0 Δp ≠ 0 := norm_pos_iff.mp hR_pos
    refine ⟨?_, hR_ne⟩
    rw [phaseTransition_def]
    dsimp only
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, div_self hR_pos.ne']
  -- Single-step phase error `‖ρ_k - star (u k) * u (k + 1)‖ ≤ 2 B_loc / γ²`
  have hrho_step (k : Fin (J - 1)) :
      ‖phaseTransition A σ β h N H Y p k -
          star (u ⟨k.1, by omega⟩) * u ⟨k.1 + 1, by omega⟩‖ ≤
        2 * B_loc / γ ^ 2 := by
    let j0 : Fin J := ⟨k.1, by omega⟩
    let j1 : Fin J := ⟨k.1 + 1, by omega⟩
    let Δp : ℝ := p j1 - p j0
    have hΔp_pos : 0 < Δp := sub_pos.mpr (hp_mono (by simp only [Fin.lt_def, j0, j1]; omega))
    have hΔp_le : Δp ≤ r := hp_adj k.1 (by omega)
    let z₁ : ℂ := star (f (p j0)) * f (p j1)
    let z₂ : ℂ := star (localDiscApprox A σ β h N H Y (p j0) Δp)
    have hz₁_ne : z₁ ≠ 0 := mul_ne_zero (star_ne_zero.mpr (hf_ne j0)) (hf_ne j1)
    have hAj_pos : 0 < Real.sqrt (anchorMag σ β h N H Y p j0) :=
      Real.sqrt_pos.mpr (by rw [anchorMag_apply]; linarith [hA_ge j0, sq_pos_of_pos hγ])
    have hR_eq : localRecon A σ β h N H Y p j0 Δp =
        z₂ / (Real.sqrt (anchorMag σ β h N H Y p j0) : ℂ) :=
      localRecon_eq_star_localDiscApprox_div A σ β h N H Y p j0 Δp
    have hz₂_ne : z₂ ≠ 0 := by
      intro h0
      have := (hrho_well k).2
      change localRecon A σ β h N H Y p j0 Δp ≠ 0 at this
      rw [hR_eq, h0, zero_div] at this
      exact this rfl
    have hrho_z2 : phaseTransition A σ β h N H Y p k = z₂ / (‖z₂‖ : ℂ) := by
      rw [phaseTransition_def]
      change localRecon A σ β h N H Y p j0 Δp /
          (‖localRecon A σ β h N H Y p j0 Δp‖ : ℂ) = _
      rw [hR_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hAj_pos.le,
        Complex.ofReal_div, div_div_div_comm,
        div_self (Complex.ofReal_ne_zero.mpr hAj_pos.ne'), div_one]
    have hu_z1 : star (u j0) * u j1 = z₁ / (‖z₁‖ : ℂ) := by
      dsimp only [u, z₁]
      rw [Complex.star_def, map_div₀, Complex.conj_ofReal, ← Complex.star_def, norm_mul,
        norm_star, Complex.ofReal_mul, div_mul_div_comm]
    have hdiff_z : ‖z₁ - z₂‖ = localDiscError A σ β h N H f Y p j0 Δp := by
      dsimp only [z₁, z₂]
      have htp : star (tensorProd f Δp (p j0 + Δp)) = star (f (p j0)) * f (p j1) := by
        have ht : p j0 + Δp = p j1 := by dsimp only [Δp]; ring
        rw [tensorProd_apply, add_sub_cancel_right, ht, star_mul', star_star, mul_comm]
      rw [← htp, ← star_sub, norm_star, localDiscError_def]
    have hz₁_ge : γ ^ 2 ≤ ‖z₁‖ := by
      dsimp only [z₁]; rw [norm_mul, norm_star, sq]
      exact mul_le_mul (hf_anchor j0) (hf_anchor j1) hγ.le (norm_nonneg _)
    rw [hrho_z2, hu_z1, norm_sub_rev]
    calc ‖z₁ / (‖z₁‖ : ℂ) - z₂ / (‖z₂‖ : ℂ)‖
        ≤ 2 * ‖z₁ - z₂‖ / ‖z₁‖ := norm_unitPhase_sub_le hz₁_ne hz₂_ne
      _ = 2 * localDiscError A σ β h N H f Y p j0 Δp / ‖z₁‖ := by rw [hdiff_z]
      _ ≤ 2 * B_loc / ‖z₁‖ :=
          div_le_div_of_nonneg_right (by linarith [hE_le j0 Δp ⟨hΔp_pos.le, hΔp_le⟩])
            (norm_nonneg z₁)
      _ ≤ 2 * B_loc / γ ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hγ) hz₁_ge
  -- Step 3: Global reconstruction bound on `I = [-s, s]`
  let μ₀ : ℕ := (J - 1) / 2
  let τ_μ : ℂ := u ⟨μ₀, by omega⟩
  have hτ_norm : ‖τ_μ‖ = 1 := hu_norm ⟨μ₀, by omega⟩
  -- Right phase product bound: for `μ₀ ≤ m < J`, `‖τ_μ * Π_R(m) - u m‖ ≤ (m - μ₀) * (2 B_loc / γ²)`
  have hright_chain (d : ℕ) (hd : μ₀ + d < J) :
      ‖τ_μ * (∏ k ∈ Finset.univ.filter (fun k : Fin (J - 1) ↦ μ₀ ≤ k.1 ∧ k.1 < μ₀ + d),
          phaseTransition A σ β h N H Y p k) - u ⟨μ₀ + d, hd⟩‖ ≤
        (d : ℝ) * (2 * B_loc / γ ^ 2) := by
    induction d with
    | zero =>
      have hempty : Finset.univ.filter (fun k : Fin (J - 1) ↦ μ₀ ≤ k.1 ∧ k.1 < μ₀ + 0) = ∅ := by
        ext k; simp
      rw [hempty, Finset.prod_empty, mul_one]
      simp [τ_μ]
    | succ d ih =>
      have hd_prev : μ₀ + d < J := by omega
      let k_step : Fin (J - 1) := ⟨μ₀ + d, by omega⟩
      have hfilt :
          Finset.univ.filter (fun k : Fin (J - 1) ↦ μ₀ ≤ k.1 ∧ k.1 < μ₀ + (d + 1)) =
            insert k_step
              (Finset.univ.filter (fun k : Fin (J - 1) ↦ μ₀ ≤ k.1 ∧ k.1 < μ₀ + d)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hk
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk.2) with heq | hlt
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr ⟨hk.1, hlt⟩
        · rintro (rfl | hk)
          · exact ⟨by simp [k_step], by simp [k_step]⟩
          · exact ⟨hk.1, by omega⟩
      have hnot_mem :
          k_step ∉ Finset.univ.filter (fun k : Fin (J - 1) ↦ μ₀ ≤ k.1 ∧ k.1 < μ₀ + d) := by
        simp [k_step]
      let P_prev : ℂ := ∏ k ∈ Finset.univ.filter (fun k : Fin (J - 1) ↦ μ₀ ≤ k.1 ∧ k.1 < μ₀ + d),
        phaseTransition A σ β h N H Y p k
      rw [hfilt, Finset.prod_insert hnot_mem]
      change ‖τ_μ * (phaseTransition A σ β h N H Y p k_step * P_prev) -
          u ⟨μ₀ + (d + 1), hd⟩‖ ≤ _
      have hcomm : τ_μ * (phaseTransition A σ β h N H Y p k_step * P_prev) -
          u ⟨μ₀ + (d + 1), hd⟩ =
          (τ_μ * P_prev - u ⟨μ₀ + d, hd_prev⟩) * phaseTransition A σ β h N H Y p k_step +
            (u ⟨μ₀ + d, hd_prev⟩ * phaseTransition A σ β h N H Y p k_step -
              u ⟨μ₀ + (d + 1), hd⟩) := by ring
      have hstep_eq :
          ‖u ⟨μ₀ + d, hd_prev⟩ * phaseTransition A σ β h N H Y p k_step -
              u ⟨μ₀ + (d + 1), hd⟩‖ =
            ‖phaseTransition A σ β h N H Y p k_step -
              star (u ⟨μ₀ + d, hd_prev⟩) * u ⟨μ₀ + (d + 1), hd⟩‖ := by
        have hsu : star (u ⟨μ₀ + d, hd_prev⟩) * u ⟨μ₀ + d, hd_prev⟩ = 1 := by
          dsimp only [u]
          have hpos : 0 < ‖f (p ⟨μ₀ + d, hd_prev⟩)‖ := hγ.trans_le (hf_anchor _)
          rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_div_comm,
            Complex.conj_mul', ← sq, ← Complex.ofReal_pow,
            div_self (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hpos).ne')]
        calc ‖u ⟨μ₀ + d, hd_prev⟩ * phaseTransition A σ β h N H Y p k_step -
              u ⟨μ₀ + (d + 1), hd⟩‖
            = ‖star (u ⟨μ₀ + d, hd_prev⟩) *
                (u ⟨μ₀ + d, hd_prev⟩ * phaseTransition A σ β h N H Y p k_step -
                  u ⟨μ₀ + (d + 1), hd⟩)‖ := by
              rw [norm_mul, norm_star, hu_norm, one_mul]
          _ = _ := by rw [mul_sub, ← mul_assoc, hsu, one_mul]
      rw [hcomm]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, (hrho_well k_step).1, mul_one, hstep_eq, Nat.cast_add, Nat.cast_one, add_mul,
        one_mul]
      exact add_le_add (ih hd_prev) (hrho_step k_step)
  -- Left phase product bound: for `d ≤ μ₀`, `‖τ_μ * star Π_L(μ₀ - d) - u (μ₀ - d)‖ ≤ d * (...)`
  have hleft_chain (d : ℕ) (hd : d ≤ μ₀) :
      ‖τ_μ * star (∏ k ∈ Finset.univ.filter (fun k : Fin (J - 1) ↦ μ₀ - d ≤ k.1 ∧ k.1 < μ₀),
          phaseTransition A σ β h N H Y p k) - u ⟨μ₀ - d, by omega⟩‖ ≤
        (d : ℝ) * (2 * B_loc / γ ^ 2) := by
    induction d with
    | zero =>
      have hempty : Finset.univ.filter (fun k : Fin (J - 1) ↦ μ₀ - 0 ≤ k.1 ∧ k.1 < μ₀) = ∅ := by
        ext k; simp
      rw [hempty, Finset.prod_empty, star_one, mul_one]
      simp [τ_μ]
    | succ d ih =>
      have hd_prev : d ≤ μ₀ := by omega
      let k_step : Fin (J - 1) := ⟨μ₀ - (d + 1), by omega⟩
      have hfilt :
          Finset.univ.filter (fun k : Fin (J - 1) ↦ μ₀ - (d + 1) ≤ k.1 ∧ k.1 < μ₀) =
            insert k_step
              (Finset.univ.filter (fun k : Fin (J - 1) ↦ μ₀ - d ≤ k.1 ∧ k.1 < μ₀)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hk
          rcases eq_or_lt_of_le hk.1 with heq | hlt
          · exact Or.inl (Fin.ext heq.symm)
          · exact Or.inr ⟨by omega, hk.2⟩
        · rintro (rfl | hk)
          · exact ⟨by simp [k_step], by simp only [k_step]; omega⟩
          · exact ⟨by omega, hk.2⟩
      have hnot_mem :
          k_step ∉ Finset.univ.filter (fun k : Fin (J - 1) ↦ μ₀ - d ≤ k.1 ∧ k.1 < μ₀) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, k_step]; omega
      let P_prev : ℂ := ∏ k ∈ Finset.univ.filter (fun k : Fin (J - 1) ↦ μ₀ - d ≤ k.1 ∧ k.1 < μ₀),
        phaseTransition A σ β h N H Y p k
      rw [hfilt, Finset.prod_insert hnot_mem, star_mul]
      change ‖τ_μ * (star P_prev * star (phaseTransition A σ β h N H Y p k_step)) -
          u ⟨μ₀ - (d + 1), by omega⟩‖ ≤ _
      have hsplit :
          τ_μ * (star P_prev * star (phaseTransition A σ β h N H Y p k_step)) -
              u ⟨μ₀ - (d + 1), by omega⟩ =
            (τ_μ * star P_prev - u ⟨μ₀ - d, by omega⟩) *
                star (phaseTransition A σ β h N H Y p k_step) +
              (u ⟨μ₀ - d, by omega⟩ * star (phaseTransition A σ β h N H Y p k_step) -
                u ⟨μ₀ - (d + 1), by omega⟩) := by ring
      have hstep_eq :
          ‖u ⟨μ₀ - d, by omega⟩ * star (phaseTransition A σ β h N H Y p k_step) -
              u ⟨μ₀ - (d + 1), by omega⟩‖ =
            ‖phaseTransition A σ β h N H Y p k_step -
              star (u ⟨k_step.1, by omega⟩) * u ⟨k_step.1 + 1, by omega⟩‖ := by
        have hidx1 : (⟨k_step.1, by have := k_step.2; omega⟩ : Fin J) =
            ⟨μ₀ - (d + 1), by omega⟩ := rfl
        have hidx2 : (⟨k_step.1 + 1, by have := k_step.2; omega⟩ : Fin J) =
            ⟨μ₀ - d, by omega⟩ := by
          ext; dsimp only [k_step]; omega
        rw [hidx1, hidx2]
        have hrho_mul : star (phaseTransition A σ β h N H Y p k_step) *
            phaseTransition A σ β h N H Y p k_step = 1 := by
          rw [Complex.star_def, Complex.conj_mul', (hrho_well k_step).1, Complex.ofReal_one,
            one_pow]
        have hu_mul : u ⟨μ₀ - (d + 1), by omega⟩ * star (u ⟨μ₀ - (d + 1), by omega⟩) = 1 := by
          dsimp only [u]
          have hpos : 0 < ‖f (p ⟨μ₀ - (d + 1), by omega⟩)‖ := hγ.trans_le (hf_anchor _)
          rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_div_comm, mul_comm (f _),
            Complex.conj_mul', ← sq, ← Complex.ofReal_pow,
            div_self (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hpos).ne')]
        calc ‖u ⟨μ₀ - d, by omega⟩ * star (phaseTransition A σ β h N H Y p k_step) -
              u ⟨μ₀ - (d + 1), by omega⟩‖
            = ‖(u ⟨μ₀ - d, by omega⟩ * star (phaseTransition A σ β h N H Y p k_step) -
                u ⟨μ₀ - (d + 1), by omega⟩) * phaseTransition A σ β h N H Y p k_step *
                star (u ⟨μ₀ - (d + 1), by omega⟩)‖ := by
              rw [norm_mul, norm_mul, norm_star, (hrho_well k_step).1, hu_norm, mul_one, mul_one]
          _ = ‖star (u ⟨μ₀ - (d + 1), by omega⟩) * u ⟨μ₀ - d, by omega⟩ -
                phaseTransition A σ β h N H Y p k_step‖ := by
              congr 1
              calc (u ⟨μ₀ - d, by omega⟩ * star (phaseTransition A σ β h N H Y p k_step) -
                    u ⟨μ₀ - (d + 1), by omega⟩) * phaseTransition A σ β h N H Y p k_step *
                    star (u ⟨μ₀ - (d + 1), by omega⟩)
                  = u ⟨μ₀ - d, by omega⟩ *
                      (star (phaseTransition A σ β h N H Y p k_step) *
                        phaseTransition A σ β h N H Y p k_step) *
                      star (u ⟨μ₀ - (d + 1), by omega⟩) -
                    (u ⟨μ₀ - (d + 1), by omega⟩ * star (u ⟨μ₀ - (d + 1), by omega⟩)) *
                      phaseTransition A σ β h N H Y p k_step := by ring
                _ = _ := by rw [hrho_mul, hu_mul]; ring
          _ = _ := norm_sub_rev _ _
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_star, (hrho_well k_step).1, mul_one, hstep_eq, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul]
      exact add_le_add (ih hd_prev) (hrho_step k_step)
  -- Pointwise bound on `‖f t - τ_μ * ℛ(t)‖` across all `t ∈ I = [-s, s]`
  have hpt_global (t : ℝ) (ht : t ∈ I) :
      ‖f t - τ_μ * stlctReconstruct A σ β h N H Y p t‖ ≤ (11 / 4) * ε₀ * condFactor I f γ := by
    have ht_anc : t ∈ Set.Icc (p ⟨0, by omega⟩) (p ⟨J - 1, by omega⟩) := by rwa [hp0, hpJ]
    have h94_le_cond :
        (9 * ε₀ / (4 * γ ^ 2)) * linftyNormOn I f + ε₀ / (2 * γ) ≤
          (11 / 4) * ε₀ * condFactor I f γ := by
      rw [condFactor_def]
      have hmγ_pos : 0 < min γ (γ ^ 2) := lt_min hγ (sq_pos_of_pos hγ)
      have hf_le_M : linftyNormOn I f ≤ max 1 (linftyNormOn I f) := le_max_right 1 _
      have h1_le_M : 1 ≤ max 1 (linftyNormOn I f) := le_max_left 1 _
      have hinv1 : (γ ^ 2)⁻¹ ≤ (min γ (γ ^ 2))⁻¹ :=
        inv_anti₀ hmγ_pos (min_le_right γ (γ ^ 2))
      have hinv2 : γ⁻¹ ≤ (min γ (γ ^ 2))⁻¹ :=
        inv_anti₀ hmγ_pos (min_le_left γ (γ ^ 2))
      have ht1 : (9 * ε₀ / (4 * γ ^ 2)) * linftyNormOn I f ≤
          (9 / 4) * ε₀ * (max 1 (linftyNormOn I f) / min γ (γ ^ 2)) := by
        rw [show (9 * ε₀ / (4 * γ ^ 2)) * linftyNormOn I f =
            (9 / 4) * ε₀ * (linftyNormOn I f * (γ ^ 2)⁻¹) by ring,
          div_eq_mul_inv (max 1 _)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hf_le_M hinv1 (by positivity) (by positivity)) (by positivity)
      have ht2 : ε₀ / (2 * γ) ≤
          (2 / 4) * ε₀ * (max 1 (linftyNormOn I f) / min γ (γ ^ 2)) := by
        rw [show ε₀ / (2 * γ) = (2 / 4) * ε₀ * (1 * γ⁻¹) by ring, div_eq_mul_inv (max 1 _)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul h1_le_M hinv2 (by positivity) (by positivity)) (by positivity)
      linarith
    rcases mem_Icc_anchor_partition hJ hp_mono ht_anc with hmid | ⟨j, hjL, htL⟩ | ⟨j, hjR, htR⟩
    · -- Middle interval `[p_{μ₀}, p_{μ₀ + 1}]`
      rw [stlctReconstruct_middle A σ β h N H Y hJ p hmid]
      let ξ : ℝ := t - p ⟨μ₀, by omega⟩
      have hξ_in : ξ ∈ Set.Icc 0 r := by
        refine ⟨by dsimp only [ξ]; linarith [hmid.1], ?_⟩
        have hgap := hp_adj μ₀ (by omega)
        dsimp only [ξ]; linarith [hmid.2]
      have ht_eq : p ⟨μ₀, by omega⟩ + ξ = t := by dsimp only [ξ]; ring
      have herr := hlocal_err ⟨μ₀, by omega⟩ hξ_in (ht_eq ▸ ht)
      rw [ht_eq] at herr
      have hE0_le : localDiscError A σ β h N H f Y p ⟨μ₀, by omega⟩ 0 ≤ ε₀ / 2 :=
        (hE_le ⟨μ₀, by omega⟩ 0 ⟨le_rfl, hr.le⟩).trans hBloc_le_half
      have hEξ_le : localDiscError A σ β h N H f Y p ⟨μ₀, by omega⟩ ξ ≤ ε₀ / 2 :=
        (hE_le ⟨μ₀, by omega⟩ ξ hξ_in).trans hBloc_le_half
      have hmid_bound :
          ‖f t - τ_μ * localRecon A σ β h N H Y p ⟨μ₀, by omega⟩ ξ‖ ≤
            (ε₀ / (4 * γ ^ 2)) * linftyNormOn I f + ε₀ / (2 * γ) := by
        refine herr.trans (add_le_add ?_
          ((div_le_div_of_nonneg_right hEξ_le hγ.le).trans_eq (div_div ε₀ 2 γ)))
        calc (localDiscError A σ β h N H f Y p ⟨μ₀, by omega⟩ 0 / (2 * γ ^ 2)) *
              linftyNormOn I f
            ≤ ((ε₀ / 2) / (2 * γ ^ 2)) * linftyNormOn I f :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hE0_le (by positivity)) hnorm_I_pos.le
          _ = (ε₀ / (4 * γ ^ 2)) * linftyNormOn I f := by ring
      have hle_94 : (ε₀ / (4 * γ ^ 2)) * linftyNormOn I f + ε₀ / (2 * γ) ≤
          (9 * ε₀ / (4 * γ ^ 2)) * linftyNormOn I f + ε₀ / (2 * γ) := by
        have hdiff : (9 * ε₀ / (4 * γ ^ 2)) * linftyNormOn I f -
            (ε₀ / (4 * γ ^ 2)) * linftyNormOn I f =
            (2 * ε₀ / γ ^ 2) * linftyNormOn I f := by ring
        have hnn : 0 ≤ (2 * ε₀ / γ ^ 2) * linftyNormOn I f := by positivity
        linarith
      exact hmid_bound.trans (hle_94.trans h94_le_cond)
    · -- Left interval `[p_j, p_{j+1})` with `j < μ₀` (so automatically `3 ≤ J`)
      have hJ3 : 3 ≤ J := by omega
      rw [stlctReconstruct_left A σ β h N H Y hJ hp_mono j hjL htL]
      let P_L : ℂ := ∏ k ∈ Finset.univ.filter (fun k : Fin (J - 1) ↦ j.1 ≤ k.1 ∧ k.1 < μ₀),
        phaseTransition A σ β h N H Y p k
      let z_L : ℂ := τ_μ * star P_L
      have hzL_norm : ‖z_L‖ = 1 := by
        dsimp only [z_L, P_L]
        rw [norm_mul, hτ_norm, one_mul, norm_star, norm_prod]
        exact Finset.prod_eq_one fun k _ ↦ (hrho_well k).1
      have hzL_mul : star z_L * z_L = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hzL_norm, Complex.ofReal_one, one_pow]
      let ξ : ℝ := t - p ⟨j.1, by omega⟩
      have hξ_in : ξ ∈ Set.Icc 0 r :=
        ⟨by dsimp only [ξ]; linarith [htL.1],
          by have := hp_adj j.1 (by omega); dsimp only [ξ]; linarith [htL.2]⟩
      have ht_eq : p ⟨j.1, by omega⟩ + ξ = t := by dsimp only [ξ]; ring
      have htri :
          ‖f t - τ_μ * (star P_L * localRecon A σ β h N H Y p ⟨j.1, by omega⟩ ξ)‖ ≤
            ‖z_L - u ⟨j.1, by omega⟩‖ * linftyNormOn I f +
              ‖f t - u ⟨j.1, by omega⟩ * localRecon A σ β h N H Y p ⟨j.1, by omega⟩ ξ‖ := by
        have h1 :
            ‖f t - z_L * localRecon A σ β h N H Y p ⟨j.1, by omega⟩ ξ‖ =
              ‖star z_L * f t - localRecon A σ β h N H Y p ⟨j.1, by omega⟩ ξ‖ := by
          calc ‖f t - z_L * localRecon A σ β h N H Y p ⟨j.1, by omega⟩ ξ‖
              = ‖star z_L * (f t - z_L * localRecon A σ β h N H Y p ⟨j.1, by omega⟩ ξ)‖ := by
                rw [norm_mul, norm_star, hzL_norm, one_mul]
            _ = _ := by rw [mul_sub, ← mul_assoc, hzL_mul, one_mul]
        have h2 :
            ‖star (u ⟨j.1, by omega⟩) * f t -
                localRecon A σ β h N H Y p ⟨j.1, by omega⟩ ξ‖ =
              ‖f t - u ⟨j.1, by omega⟩ * localRecon A σ β h N H Y p ⟨j.1, by omega⟩ ξ‖ := by
          have hsu : star (u ⟨j.1, by omega⟩) * u ⟨j.1, by omega⟩ = 1 := by
            dsimp only [u]
            have hpos : 0 < ‖f (p ⟨j.1, by omega⟩)‖ := hγ.trans_le (hf_anchor _)
            rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_div_comm,
              Complex.conj_mul', ← sq, ← Complex.ofReal_pow,
              div_self (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hpos).ne')]
          calc ‖star (u ⟨j.1, by omega⟩) * f t -
                localRecon A σ β h N H Y p ⟨j.1, by omega⟩ ξ‖
              = ‖star (u ⟨j.1, by omega⟩) *
                  (f t - u ⟨j.1, by omega⟩ *
                    localRecon A σ β h N H Y p ⟨j.1, by omega⟩ ξ)‖ := by
                rw [mul_sub, ← mul_assoc, hsu, one_mul]
            _ = _ := by rw [norm_mul, norm_star, hu_norm, one_mul]
        rw [← mul_assoc τ_μ, h1, ← h2]
        refine (norm_sub_le_norm_sub_add_norm_sub _ (star (u ⟨j.1, by omega⟩) * f t) _).trans ?_
        rw [← sub_mul, ← star_sub, norm_mul, norm_star]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (norm_le_linftyNormOn_Icc hI_nondeg hf_cont ht)
            (norm_nonneg _)) le_rfl
      let d : ℕ := μ₀ - j.1
      have hd_le_μ : d ≤ μ₀ := Nat.sub_le μ₀ j.1
      have hphase_d : ‖z_L - u ⟨j.1, by omega⟩‖ ≤ (d : ℝ) * (2 * B_loc / γ ^ 2) := by
        have hch := hleft_chain d hd_le_μ
        have hsub : μ₀ - d = j.1 := by dsimp only [d]; omega
        simpa only [z_L, P_L, hsub] using hch
      have hJ_bound := anchor_count_sub_two_le hr hJ3 hp_mono hp0 hpJ hp_sep
      have hd_2 : 2 * (d : ℝ) ≤ (J - 1 : ℝ) := by
        have : 2 * d ≤ J - 1 := by dsimp only [d, μ₀]; omega
        have hc : ((2 * d : ℕ) : ℝ) ≤ ((J - 1 : ℕ) : ℝ) := by exact_mod_cast this
        have hJ1 : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        push_cast at hc; linarith
      have hBloc_J : B_loc ≤ ε₀ / ((J - 2 : ℕ) : ℝ) := by
        have hJ2_pos : (0 : ℝ) < ((J - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < J - 2)
        rw [le_div_iff₀ hJ2_pos]
        dsimp only [B_loc]
        calc (r * ε₀ / (4 * s)) * ((J - 2 : ℕ) : ℝ)
            ≤ (r * ε₀ / (4 * s)) * (4 * s / r) :=
              mul_le_mul_of_nonneg_left hJ_bound (by positivity)
          _ = ε₀ := by field_simp [hr.ne', hs.ne']
      have hphase_2 : ‖z_L - u ⟨j.1, by omega⟩‖ ≤ 2 * ε₀ / γ ^ 2 := by
        have hJ2_pos : (0 : ℝ) < ((J - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < J - 2)
        have hratio : ((J : ℝ) - 1) / ((J - 2 : ℕ) : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hJ2_pos, Nat.cast_sub (by omega)]; push_cast
          have : (3 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ3
          linarith
        calc ‖z_L - u ⟨j.1, by omega⟩‖
            ≤ (d : ℝ) * (2 * B_loc / γ ^ 2) := hphase_d
          _ = (2 * (d : ℝ)) * B_loc / γ ^ 2 := by ring
          _ ≤ ((J : ℝ) - 1) * (ε₀ / ((J - 2 : ℕ) : ℝ)) / γ ^ 2 := by
              refine div_le_div_of_nonneg_right ?_ (sq_pos_of_pos hγ).le
              exact mul_le_mul hd_2 hBloc_J hBloc_pos.le
                (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ J)))
          _ = (((J : ℝ) - 1) / ((J - 2 : ℕ) : ℝ)) * (ε₀ / γ ^ 2) := by ring
          _ ≤ 2 * (ε₀ / γ ^ 2) := mul_le_mul_of_nonneg_right hratio (by positivity)
          _ = 2 * ε₀ / γ ^ 2 := by ring
      have herr := hlocal_err ⟨j.1, by omega⟩ hξ_in (ht_eq ▸ ht)
      rw [ht_eq] at herr
      have hE0_le : localDiscError A σ β h N H f Y p ⟨j.1, by omega⟩ 0 ≤ ε₀ / 2 :=
        (hE_le ⟨j.1, by omega⟩ 0 ⟨le_rfl, hr.le⟩).trans hBloc_le_half
      have hEξ_le : localDiscError A σ β h N H f Y p ⟨j.1, by omega⟩ ξ ≤ ε₀ / 2 :=
        (hE_le ⟨j.1, by omega⟩ ξ hξ_in).trans hBloc_le_half
      have hloc_bound :
          ‖f t - u ⟨j.1, by omega⟩ * localRecon A σ β h N H Y p ⟨j.1, by omega⟩ ξ‖ ≤
            (ε₀ / (4 * γ ^ 2)) * linftyNormOn I f + ε₀ / (2 * γ) := by
        refine herr.trans (add_le_add ?_
          ((div_le_div_of_nonneg_right hEξ_le hγ.le).trans_eq (div_div ε₀ 2 γ)))
        calc (localDiscError A σ β h N H f Y p ⟨j.1, by omega⟩ 0 / (2 * γ ^ 2)) *
              linftyNormOn I f
            ≤ ((ε₀ / 2) / (2 * γ ^ 2)) * linftyNormOn I f :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hE0_le (by positivity)) hnorm_I_pos.le
          _ = (ε₀ / (4 * γ ^ 2)) * linftyNormOn I f := by ring
      have hcomb :
          ‖z_L - u ⟨j.1, by omega⟩‖ * linftyNormOn I f +
              ‖f t - u ⟨j.1, by omega⟩ * localRecon A σ β h N H Y p ⟨j.1, by omega⟩ ξ‖ ≤
            (9 * ε₀ / (4 * γ ^ 2)) * linftyNormOn I f + ε₀ / (2 * γ) := by
        have h1 := mul_le_mul_of_nonneg_right hphase_2 hnorm_I_pos.le
        have hsum_eq : (2 * ε₀ / γ ^ 2) * linftyNormOn I f +
            (ε₀ / (4 * γ ^ 2)) * linftyNormOn I f =
            (9 * ε₀ / (4 * γ ^ 2)) * linftyNormOn I f := by ring
        linarith [hloc_bound]
      exact htri.trans (hcomb.trans h94_le_cond)
    · -- Right interval `(p_j, p_{j+1}]` with `μ₀ < j < J - 1` (so automatically `3 ≤ J`)
      have hJ3 : 3 ≤ J := by have := j.2; omega
      rw [stlctReconstruct_right A σ β h N H Y hJ hp_mono j hjR htR]
      let P_R : ℂ := ∏ k ∈ Finset.univ.filter (fun k : Fin (J - 1) ↦ μ₀ ≤ k.1 ∧ k.1 < j.1),
        phaseTransition A σ β h N H Y p k
      let z_R : ℂ := τ_μ * P_R
      have hzR_norm : ‖z_R‖ = 1 := by
        dsimp only [z_R, P_R]
        rw [norm_mul, hτ_norm, one_mul, norm_prod]
        exact Finset.prod_eq_one fun k _ ↦ (hrho_well k).1
      have hzR_mul : star z_R * z_R = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hzR_norm, Complex.ofReal_one, one_pow]
      let ξ : ℝ := t - p ⟨j.1, by omega⟩
      have hξ_in : ξ ∈ Set.Icc 0 r :=
        ⟨by dsimp only [ξ]; linarith [htR.1],
          by have := hp_adj j.1 (by omega); dsimp only [ξ]; linarith [htR.2]⟩
      have ht_eq : p ⟨j.1, by omega⟩ + ξ = t := by dsimp only [ξ]; ring
      have htri :
          ‖f t - τ_μ * (P_R * localRecon A σ β h N H Y p ⟨j.1, by omega⟩ ξ)‖ ≤
            ‖z_R - u ⟨j.1, by omega⟩‖ * linftyNormOn I f +
              ‖f t - u ⟨j.1, by omega⟩ * localRecon A σ β h N H Y p ⟨j.1, by omega⟩ ξ‖ := by
        have h1 :
            ‖f t - z_R * localRecon A σ β h N H Y p ⟨j.1, by omega⟩ ξ‖ =
              ‖star z_R * f t - localRecon A σ β h N H Y p ⟨j.1, by omega⟩ ξ‖ := by
          calc ‖f t - z_R * localRecon A σ β h N H Y p ⟨j.1, by omega⟩ ξ‖
              = ‖star z_R * (f t - z_R * localRecon A σ β h N H Y p ⟨j.1, by omega⟩ ξ)‖ := by
                rw [norm_mul, norm_star, hzR_norm, one_mul]
            _ = _ := by rw [mul_sub, ← mul_assoc, hzR_mul, one_mul]
        have h2 :
            ‖star (u ⟨j.1, by omega⟩) * f t -
                localRecon A σ β h N H Y p ⟨j.1, by omega⟩ ξ‖ =
              ‖f t - u ⟨j.1, by omega⟩ * localRecon A σ β h N H Y p ⟨j.1, by omega⟩ ξ‖ := by
          have hsu : star (u ⟨j.1, by omega⟩) * u ⟨j.1, by omega⟩ = 1 := by
            dsimp only [u]
            have hpos : 0 < ‖f (p ⟨j.1, by omega⟩)‖ := hγ.trans_le (hf_anchor _)
            rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_div_comm,
              Complex.conj_mul', ← sq, ← Complex.ofReal_pow,
              div_self (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hpos).ne')]
          calc ‖star (u ⟨j.1, by omega⟩) * f t -
                localRecon A σ β h N H Y p ⟨j.1, by omega⟩ ξ‖
              = ‖star (u ⟨j.1, by omega⟩) *
                  (f t - u ⟨j.1, by omega⟩ *
                    localRecon A σ β h N H Y p ⟨j.1, by omega⟩ ξ)‖ := by
                rw [mul_sub, ← mul_assoc, hsu, one_mul]
            _ = _ := by rw [norm_mul, norm_star, hu_norm, one_mul]
        rw [← mul_assoc τ_μ, h1, ← h2]
        refine (norm_sub_le_norm_sub_add_norm_sub _ (star (u ⟨j.1, by omega⟩) * f t) _).trans ?_
        rw [← sub_mul, ← star_sub, norm_mul, norm_star]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (norm_le_linftyNormOn_Icc hI_nondeg hf_cont ht)
            (norm_nonneg _)) le_rfl
      let d : ℕ := j.1 - μ₀
      have hd_lt : μ₀ + d < J := by have := j.2; dsimp only [d]; omega
      have hphase_d : ‖z_R - u ⟨j.1, by omega⟩‖ ≤ (d : ℝ) * (2 * B_loc / γ ^ 2) := by
        have hch := hright_chain d hd_lt
        have hadd : μ₀ + d = j.1 := by dsimp only [d]; omega
        simpa only [z_R, P_R, hadd] using hch
      have hJ_bound := anchor_count_sub_two_le hr hJ3 hp_mono hp0 hpJ hp_sep
      have hd_2 : 2 * (d : ℝ) ≤ (J : ℝ) - 1 := by
        have : 2 * d ≤ J - 1 := by have := j.2; dsimp only [d, μ₀]; omega
        have hc : ((2 * d : ℕ) : ℝ) ≤ ((J - 1 : ℕ) : ℝ) := by exact_mod_cast this
        rw [Nat.cast_sub (by omega), Nat.cast_one] at hc
        push_cast at hc; exact hc
      have hBloc_J : B_loc ≤ ε₀ / ((J - 2 : ℕ) : ℝ) := by
        have hJ2_pos : (0 : ℝ) < ((J - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < J - 2)
        rw [le_div_iff₀ hJ2_pos]
        dsimp only [B_loc]
        calc (r * ε₀ / (4 * s)) * ((J - 2 : ℕ) : ℝ)
            ≤ (r * ε₀ / (4 * s)) * (4 * s / r) :=
              mul_le_mul_of_nonneg_left hJ_bound (by positivity)
          _ = ε₀ := by field_simp [hr.ne', hs.ne']
      have hphase_2 : ‖z_R - u ⟨j.1, by omega⟩‖ ≤ 2 * ε₀ / γ ^ 2 := by
        have hJ2_pos : (0 : ℝ) < ((J - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < J - 2)
        have hratio : ((J : ℝ) - 1) / ((J - 2 : ℕ) : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hJ2_pos, Nat.cast_sub (by omega)]; push_cast
          have : (3 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ3
          linarith
        calc ‖z_R - u ⟨j.1, by omega⟩‖
            ≤ (d : ℝ) * (2 * B_loc / γ ^ 2) := hphase_d
          _ = (2 * (d : ℝ)) * B_loc / γ ^ 2 := by ring
          _ ≤ ((J : ℝ) - 1) * (ε₀ / ((J - 2 : ℕ) : ℝ)) / γ ^ 2 := by
              refine div_le_div_of_nonneg_right ?_ (sq_pos_of_pos hγ).le
              exact mul_le_mul hd_2 hBloc_J hBloc_pos.le
                (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ J)))
          _ = (((J : ℝ) - 1) / ((J - 2 : ℕ) : ℝ)) * (ε₀ / γ ^ 2) := by ring
          _ ≤ 2 * (ε₀ / γ ^ 2) := mul_le_mul_of_nonneg_right hratio (by positivity)
          _ = 2 * ε₀ / γ ^ 2 := by ring
      have herr := hlocal_err ⟨j.1, by omega⟩ hξ_in (ht_eq ▸ ht)
      rw [ht_eq] at herr
      have hE0_le : localDiscError A σ β h N H f Y p ⟨j.1, by omega⟩ 0 ≤ ε₀ / 2 :=
        (hE_le ⟨j.1, by omega⟩ 0 ⟨le_rfl, hr.le⟩).trans hBloc_le_half
      have hEξ_le : localDiscError A σ β h N H f Y p ⟨j.1, by omega⟩ ξ ≤ ε₀ / 2 :=
        (hE_le ⟨j.1, by omega⟩ ξ hξ_in).trans hBloc_le_half
      have hloc_bound :
          ‖f t - u ⟨j.1, by omega⟩ * localRecon A σ β h N H Y p ⟨j.1, by omega⟩ ξ‖ ≤
            (ε₀ / (4 * γ ^ 2)) * linftyNormOn I f + ε₀ / (2 * γ) := by
        refine herr.trans (add_le_add ?_
          ((div_le_div_of_nonneg_right hEξ_le hγ.le).trans_eq (div_div ε₀ 2 γ)))
        calc (localDiscError A σ β h N H f Y p ⟨j.1, by omega⟩ 0 / (2 * γ ^ 2)) *
              linftyNormOn I f
            ≤ ((ε₀ / 2) / (2 * γ ^ 2)) * linftyNormOn I f :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hE0_le (by positivity)) hnorm_I_pos.le
          _ = (ε₀ / (4 * γ ^ 2)) * linftyNormOn I f := by ring
      have hcomb :
          ‖z_R - u ⟨j.1, by omega⟩‖ * linftyNormOn I f +
              ‖f t - u ⟨j.1, by omega⟩ * localRecon A σ β h N H Y p ⟨j.1, by omega⟩ ξ‖ ≤
            (9 * ε₀ / (4 * γ ^ 2)) * linftyNormOn I f + ε₀ / (2 * γ) := by
        have h1 := mul_le_mul_of_nonneg_right hphase_2 hnorm_I_pos.le
        have hsum_eq : (2 * ε₀ / γ ^ 2) * linftyNormOn I f +
            (ε₀ / (4 * γ ^ 2)) * linftyNormOn I f =
            (9 * ε₀ / (4 * γ ^ 2)) * linftyNormOn I f := by ring
        linarith [hloc_bound]
      exact htri.trans (hcomb.trans h94_le_cond)
  have hcond_nn : 0 ≤ (11 / 4) * ε₀ * condFactor I f γ := by
    rw [condFactor_def]
    have hmγ_pos : 0 < min γ (γ ^ 2) := lt_min hγ (sq_pos_of_pos hγ)
    have hM_nn : 0 ≤ max 1 (linftyNormOn I f) := zero_le_one.trans (le_max_left 1 _)
    positivity
  refine ⟨hCondP, hrho_well, ?_⟩
  exact (phaseDistOn_le_of_norm_eq_one I f _ hτ_norm).trans
    (linftyNormOn_le_of_forall_le measurableSet_Icc hcond_nn hpt_global)

private lemma sampling_terms_le_sixteenth {A : SL(2, ℝ)} (hb : 0 < A 0 1)
    {σ β s r h ε : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hs : 0 < s) (hr : 0 < r) (hh : 0 < h)
    (hε : 0 < ε) {c : ℤ → ℂ} {N H : ℕ}
    (hN : (⌈(2 / β) * (s + r / 2)⌉ : ℝ) +
        (2 / (dualDecayRate σ β * β)) *
          Real.log (16 * s * discConstD1 σ β r * seqSupNorm c ^ 2 / (r * ε)) ≤ (N : ℝ))
    (hh_cond : (σ / A 0 1) *
        Real.log (16 * s * discConstD2 σ β r * seqSupNorm c ^ 2 / (r * ε) + 1) ≤ 1 / h)
    (hH : (⌈|A 0 0| * β * (N : ℝ) / (2 * h)⌉ : ℝ) +
        (A 0 1 / (Real.sqrt 2 * Real.pi * σ * h)) *
          Real.sqrt (Real.log (16 * s * discConstD3 σ β r * seqSupNorm c ^ 2 / (r * ε))) ≤
        (H : ℝ)) :
    ∃ q : ℕ, ⌈|A 0 0| * β * (N : ℝ) / (2 * h)⌉ + (q : ℤ) ≤ (H : ℤ) ∧
      discConstD1 σ β r * seqSupNorm c ^ 2 *
          Real.exp (-(dualDecayRate σ β * β / 2) *
            (((N : ℤ) - ⌈(2 / β) * (s + r / 2)⌉ : ℤ) : ℝ)) ≤ r * ε / (16 * s) ∧
      discConstD2 σ β r * seqSupNorm c ^ 2 * (1 / (Real.exp (A 0 1 / (σ * h)) - 1)) ≤
          r * ε / (16 * s) ∧
      discConstD3 σ β r * seqSupNorm c ^ 2 *
          Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 * (q : ℝ) ^ 2 / (A 0 1) ^ 2) ≤
          r * ε / (16 * s) := by
  have hν := dualDecayRate_pos hσ hβ
  have hD1 := discConstD1_pos hσ hβ r
  have hD2 := discConstD2_pos hσ hβ r
  have hD3 := discConstD3_pos hσ hβ r
  -- Construct `q : ℕ` from `hH`
  let H₀ : ℤ := ⌈|A 0 0| * β * (N : ℝ) / (2 * h)⌉
  have hH0_nn : 0 ≤ H₀ := Int.ceil_nonneg (by positivity)
  have hrad_nn : 0 ≤ (A 0 1 / (Real.sqrt 2 * Real.pi * σ * h)) *
      Real.sqrt (Real.log (16 * s * discConstD3 σ β r * seqSupNorm c ^ 2 / (r * ε))) := by
    positivity
  have hH0_le_H : H₀ ≤ (H : ℤ) := by
    have : (H₀ : ℝ) ≤ (H : ℝ) := by dsimp only [H₀]; linarith
    exact_mod_cast this
  let q : ℕ := ((H : ℤ) - H₀).toNat
  have hq_int : (q : ℤ) = (H : ℤ) - H₀ := Int.toNat_of_nonneg (by omega)
  have hH_ceil : H₀ + (q : ℤ) ≤ (H : ℤ) := by omega
  have hq_ge : (A 0 1 / (Real.sqrt 2 * Real.pi * σ * h)) *
      Real.sqrt (Real.log (16 * s * discConstD3 σ β r * seqSupNorm c ^ 2 / (r * ε))) ≤
      (q : ℝ) := by
    have hqr : (q : ℝ) = (H : ℝ) - (H₀ : ℝ) := by
      have : ((q : ℤ) : ℝ) = (((H : ℤ) - H₀ : ℤ) : ℝ) := by exact_mod_cast hq_int
      push_cast at this; exact this
    rw [hqr]; dsimp only [H₀]; linarith
  refine ⟨q, hH_ceil, ?_, ?_, ?_⟩
  · -- Term 1 (`Ξ₁`)
    by_cases hc0 : seqSupNorm c = 0
    · rw [hc0, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul]; positivity
    · have hc_pos : 0 < seqSupNorm c :=
        lt_of_le_of_ne (seqSupNorm_nonneg c) (Ne.symm hc0)
      let X₁ : ℝ := 16 * s * discConstD1 σ β r * seqSupNorm c ^ 2 / (r * ε)
      have hX1_pos : 0 < X₁ := by dsimp only [X₁]; positivity
      let m : ℤ := (N : ℤ) - ⌈(2 / β) * (s + r / 2)⌉
      have hm_r : (m : ℝ) = (N : ℝ) - (⌈(2 / β) * (s + r / 2)⌉ : ℝ) := by
        dsimp only [m]; push_cast; ring
      have hm_ge : (2 / (dualDecayRate σ β * β)) * Real.log X₁ ≤ (m : ℝ) := by
        rw [hm_r]; dsimp only [X₁]; linarith
      have hexp_arg : -(dualDecayRate σ β * β / 2) * (m : ℝ) ≤ Real.log (X₁⁻¹) := by
        have hmul := mul_le_mul_of_nonneg_left hm_ge (by positivity : 0 ≤ dualDecayRate σ β * β / 2)
        have hsimp : (dualDecayRate σ β * β / 2) *
            ((2 / (dualDecayRate σ β * β)) * Real.log X₁) = Real.log X₁ := by
          field_simp [hν.ne', hβ.ne']
        rw [hsimp] at hmul
        rw [Real.log_inv]
        linarith
      have hexp_le : Real.exp (-(dualDecayRate σ β * β / 2) * (m : ℝ)) ≤ X₁⁻¹ :=
        (Real.exp_le_exp.mpr hexp_arg).trans_eq (Real.exp_log (inv_pos.mpr hX1_pos))
      calc discConstD1 σ β r * seqSupNorm c ^ 2 *
            Real.exp (-(dualDecayRate σ β * β / 2) * (m : ℝ))
          ≤ discConstD1 σ β r * seqSupNorm c ^ 2 * X₁⁻¹ :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = r * ε / (16 * s) := by
            dsimp only [X₁]
            field_simp [hD1.ne', hc_pos.ne', hs.ne', hr.ne', hε.ne']
  · -- Term 2 (`Ξ₂`)
    let X₂ : ℝ := 16 * s * discConstD2 σ β r * seqSupNorm c ^ 2 / (r * ε)
    have hX2_nn : 0 ≤ X₂ := by dsimp only [X₂]; positivity
    have harg_ge : Real.log (X₂ + 1) ≤ A 0 1 / (σ * h) := by
      have hm := mul_le_mul_of_nonneg_left hh_cond (div_pos hb hσ).le
      have hl : (A 0 1 / σ) * ((σ / A 0 1) * Real.log (X₂ + 1)) = Real.log (X₂ + 1) := by
        field_simp [hb.ne', hσ.ne']
      have hr' : (A 0 1 / σ) * (1 / h) = A 0 1 / (σ * h) := by ring
      dsimp only [X₂] at hl hm
      rwa [hl, hr'] at hm
    have hexp_ge : X₂ ≤ Real.exp (A 0 1 / (σ * h)) - 1 := by
      have := (Real.exp_log (by linarith : 0 < X₂ + 1)).symm.trans_le (Real.exp_le_exp.mpr harg_ge)
      linarith
    have hden_pos : 0 < Real.exp (A 0 1 / (σ * h)) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    by_cases hc0 : seqSupNorm c = 0
    · rw [hc0, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul]; positivity
    · have hc_pos : 0 < seqSupNorm c :=
        lt_of_le_of_ne (seqSupNorm_nonneg c) (Ne.symm hc0)
      have hX2_pos : 0 < X₂ := by dsimp only [X₂]; positivity
      have hinv : 1 / (Real.exp (A 0 1 / (σ * h)) - 1) ≤ 1 / X₂ :=
        one_div_le_one_div_of_le hX2_pos hexp_ge
      calc discConstD2 σ β r * seqSupNorm c ^ 2 * (1 / (Real.exp (A 0 1 / (σ * h)) - 1))
          ≤ discConstD2 σ β r * seqSupNorm c ^ 2 * (1 / X₂) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = r * ε / (16 * s) := by
            dsimp only [X₂]
            field_simp [hD2.ne', hc_pos.ne', hs.ne', hr.ne', hε.ne']
  · -- Term 3 (`Ξ₃`)
    let X₃ : ℝ := 16 * s * discConstD3 σ β r * seqSupNorm c ^ 2 / (r * ε)
    by_cases hX3_le1 : X₃ ≤ 1
    · have hcoeff : discConstD3 σ β r * seqSupNorm c ^ 2 ≤ r * ε / (16 * s) := by
        have hm := mul_le_mul_of_nonneg_right hX3_le1 (by positivity : 0 ≤ r * ε / (16 * s))
        have hl : X₃ * (r * ε / (16 * s)) = discConstD3 σ β r * seqSupNorm c ^ 2 := by
          dsimp only [X₃]; field_simp [hs.ne', hr.ne', hε.ne']
        rwa [hl, one_mul] at hm
      have hexp_le1 : Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 * (q : ℝ) ^ 2 / (A 0 1) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg
            (by nlinarith [sq_nonneg (Real.pi * σ * h * (q : ℝ))]) (sq_nonneg _))
      exact (mul_le_of_le_one_right (by positivity) hexp_le1).trans hcoeff
    · push Not at hX3_le1
      have hX3_pos : 0 < X₃ := zero_lt_one.trans hX3_le1
      have hlog_pos : 0 < Real.log X₃ := Real.log_pos hX3_le1
      have hsq_q :
          ((A 0 1 / (Real.sqrt 2 * Real.pi * σ * h)) * Real.sqrt (Real.log X₃)) ^ 2 ≤
            (q : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hq_ge 2
      have hsq_lhs :
          ((A 0 1 / (Real.sqrt 2 * Real.pi * σ * h)) * Real.sqrt (Real.log X₃)) ^ 2 =
            ((A 0 1) ^ 2 / (2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2)) * Real.log X₃ := by
        rw [mul_pow, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
          Real.sq_sqrt hlog_pos.le]
      rw [hsq_lhs] at hsq_q
      have hexp_arg :
          -2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 * (q : ℝ) ^ 2 / (A 0 1) ^ 2 ≤ Real.log (X₃⁻¹) := by
        have hm := mul_le_mul_of_nonneg_left hsq_q
          (by positivity : 0 ≤ 2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 / (A 0 1) ^ 2)
        have hl : (2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 / (A 0 1) ^ 2) *
            (((A 0 1) ^ 2 / (2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2)) * Real.log X₃) = Real.log X₃ := by
          field_simp [hb.ne', hσ.ne', hh.ne', Real.pi_pos.ne']
        rw [hl] at hm
        rw [Real.log_inv]
        have hr' : (2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 / (A 0 1) ^ 2) * (q : ℝ) ^ 2 =
            2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 * (q : ℝ) ^ 2 / (A 0 1) ^ 2 := by ring
        have hneg : -2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 * (q : ℝ) ^ 2 / (A 0 1) ^ 2 =
            -(2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 * (q : ℝ) ^ 2 / (A 0 1) ^ 2) := by ring
        rw [hr'] at hm
        rw [hneg]; linarith
      have hexp_le :
          Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 * (q : ℝ) ^ 2 / (A 0 1) ^ 2) ≤ X₃⁻¹ :=
        (Real.exp_le_exp.mpr hexp_arg).trans_eq (Real.exp_log (inv_pos.mpr hX3_pos))
      have hc_ne : seqSupNorm c ≠ 0 := by
        intro hc0; dsimp only [X₃] at hX3_pos; rw [hc0] at hX3_pos; norm_num at hX3_pos
      calc discConstD3 σ β r * seqSupNorm c ^ 2 *
            Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * h ^ 2 * (q : ℝ) ^ 2 / (A 0 1) ^ 2)
          ≤ discConstD3 σ β r * seqSupNorm c ^ 2 * X₃⁻¹ :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = r * ε / (16 * s) := by
            dsimp only [X₃]
            field_simp [hD3.ne', hc_ne, hs.ne', hr.ne', hε.ne']

/-- **Robustness of Algorithm 1 (Theorem 5.4)**:
under sampling conditions Eq. (5.14)--(5.16) (`\label{cond.N}`--`\label{cond.H}`) and noise bound
Eq. (5.17), for any anchor points `-s = p_0 < ⋯ < p_{J-1} = s` selected in
Step 2 of Algorithm 1 with `γ̃ = (3 / 2) γ²`:
1. `f` satisfies Condition `(P)` at `p_0, …, p_{J-1}` with lower bound `γ`,
2. every phase transition factor `ρ_k` (`k : Fin (J - 1)`) has nonzero denominator and unit
   modulus, and
3. `min_{τ ∈ 𝕋} ‖f - τ ℛ‖_{L^∞([-s, s])} ≤ (11 / 4) ε κ_{f, γ}`. -/
theorem algorithm_robustness {A : SL(2, ℝ)} (hb : 0 < A 0 1) {σ β r γ s h ε : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hr : 0 < r) (hγ : 0 < γ) (hs : 0 < s) (hrs : r ≤ 2 * s)
    (hh : 0 < h) {c : ℤ → ℂ} (hc : Memℓp c ⊤) (η : ℤ → ℤ → ℝ) {N H : ℕ}
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ min (γ ^ 2)
      (γ ^ 3 / linftyNormOn (Set.Icc (-s) s)
        (shiftInvariantSeries (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) β c)))
    (hN : (⌈(2 / β) * (s + r / 2)⌉ : ℝ) +
        (2 / (dualDecayRate σ β * β)) *
          Real.log (16 * s * discConstD1 σ β r * seqSupNorm c ^ 2 / (r * ε)) ≤ (N : ℝ))
    (hh_cond : (σ / A 0 1) *
        Real.log (16 * s * discConstD2 σ β r * seqSupNorm c ^ 2 / (r * ε) + 1) ≤ 1 / h)
    (hH : (⌈|A 0 0| * β * (N : ℝ) / (2 * h)⌉ : ℝ) +
        (A 0 1 / (Real.sqrt 2 * Real.pi * σ * h)) *
          Real.sqrt (Real.log (16 * s * discConstD3 σ β r * seqSupNorm c ^ 2 / (r * ε))) ≤ (H : ℝ))
    (hη : sampleMatrixInfNorm N H η ≤ r * ε / (16 * s * h * discConstD4 σ β r))
    {J : ℕ} {p : Fin J → ℝ}
    (hanchor : IsValidAnchorSelection σ β h N H
      (noisyStlctSamples A σ β h
        (shiftInvariantSeries (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) β c) η)
      r ((3 / 2) * γ ^ 2) s p) :
    let f := shiftInvariantSeries (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) β c
    let Y := noisyStlctSamples A σ β h f η
    let I := Set.Icc (-s) s
    SatisfiesConditionP f p γ ∧ (∀ k : Fin (J - 1), ‖phaseTransition A σ β h N H Y p k‖ = 1 ∧
      localRecon A σ β h N H Y p ⟨k.1, by omega⟩ (p ⟨k.1 + 1, by omega⟩ - p ⟨k.1, by omega⟩) ≠ 0) ∧
      phaseDistOn I f (stlctReconstruct A σ β h N H Y p) ≤ (11 / 4) * ε * condFactor I f γ := by
  intro f Y I
  have hf_mem : MemShiftInvariantInfty σ β f :=
    memShiftInvariantInfty_shiftInvariantSeries hσ hβ hc
  obtain ⟨q, hH_ceil, hΞ1, hΞ2, hΞ3⟩ :=
    sampling_terms_le_sixteenth hb hσ hβ hs hr hh hε_pos hN hh_cond hH
  have hD4 := discConstD4_pos hσ hβ r
  have hΞ4 : discConstD4 σ β r * h * sampleMatrixInfNorm N H η ≤ r * ε / (16 * s) := by
    have hm := mul_le_mul_of_nonneg_left hη (mul_pos hD4 hh).le
    refine hm.trans_eq ?_
    field_simp [hs.ne', hh.ne', hD4.ne']
  obtain ⟨hJ, hp_mono, hp0, hpJ, _, _, _⟩ := isValidAnchorSelection_iff.mp hanchor
  have hp_in (j : Fin J) : p j ∈ Set.Icc (-s) s := by
    refine ⟨?_, ?_⟩
    · rw [← hp0]; exact hp_mono.monotone (by simp [Fin.le_def])
    · rw [← hpJ]; exact hp_mono.monotone (by simp only [Fin.le_def]; omega)
  refine algorithm_robustness_of_localDiscError_le (A := A) hσ hβ hr hγ hs hrs hf_mem hε_pos hε_le
    hanchor fun j ξ hξ ↦ ?_
  have hξ_r : ξ ∈ Set.Icc (-r) r := ⟨by linarith [hξ.1, hr], hξ.2⟩
  have hpt := localDiscError_le_sum_discConst hb hσ hβ hs hr hh hc η N H q hH_ceil j (hp_in j) hξ_r
  dsimp only at hpt
  have h4 : 4 * (r * ε / (16 * s)) = r * ε / (4 * s) := by ring
  linarith [hpt, hΞ1, hΞ2, hΞ3, hΞ4, h4]

/-- **Noiseless Reconstruction Refinement (Remark 5.5)**:
when `η = 0`, the noise condition is vacuous and the global phase-aligned `L^∞([-s, s])` error
improves from `(11 / 4) ε κ_{f, γ}` to `(33 / 16) ε κ_{f, γ}`. -/
theorem algorithm_robustness_noiseless {A : SL(2, ℝ)} (hb : 0 < A 0 1) {σ β r γ s h ε : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hr : 0 < r) (hγ : 0 < γ) (hs : 0 < s) (hrs : r ≤ 2 * s)
    (hh : 0 < h) {c : ℤ → ℂ} (hc : Memℓp c ⊤) {N H : ℕ}
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ min (γ ^ 2)
      (γ ^ 3 / linftyNormOn (Set.Icc (-s) s)
        (shiftInvariantSeries (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) β c)))
    (hN : (⌈(2 / β) * (s + r / 2)⌉ : ℝ) +
        (2 / (dualDecayRate σ β * β)) *
          Real.log (16 * s * discConstD1 σ β r * seqSupNorm c ^ 2 / (r * ε)) ≤ (N : ℝ))
    (hh_cond : (σ / A 0 1) *
        Real.log (16 * s * discConstD2 σ β r * seqSupNorm c ^ 2 / (r * ε) + 1) ≤ 1 / h)
    (hH : (⌈|A 0 0| * β * (N : ℝ) / (2 * h)⌉ : ℝ) +
        (A 0 1 / (Real.sqrt 2 * Real.pi * σ * h)) *
          Real.sqrt (Real.log (16 * s * discConstD3 σ β r * seqSupNorm c ^ 2 / (r * ε))) ≤ (H : ℝ))
    {J : ℕ} {p : Fin J → ℝ}
    (hanchor : IsValidAnchorSelection σ β h N H
      (noisyStlctSamples A σ β h
        (shiftInvariantSeries (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) β c) (fun _ _ ↦ 0))
      r ((3 / 2) * γ ^ 2) s p) :
    let f := shiftInvariantSeries (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) β c
    let Y := noisyStlctSamples A σ β h f (fun _ _ ↦ 0)
    let I := Set.Icc (-s) s
    SatisfiesConditionP f p γ ∧ (∀ k : Fin (J - 1), ‖phaseTransition A σ β h N H Y p k‖ = 1 ∧
      localRecon A σ β h N H Y p ⟨k.1, by omega⟩ (p ⟨k.1 + 1, by omega⟩ - p ⟨k.1, by omega⟩) ≠ 0) ∧
      phaseDistOn I f (stlctReconstruct A σ β h N H Y p) ≤ (33 / 16) * ε * condFactor I f γ := by
  intro f Y I
  have hf_mem : MemShiftInvariantInfty σ β f :=
    memShiftInvariantInfty_shiftInvariantSeries hσ hβ hc
  obtain ⟨q, hH_ceil, hΞ1, hΞ2, hΞ3⟩ :=
    sampling_terms_le_sixteenth hb hσ hβ hs hr hh hε_pos hN hh_cond hH
  obtain ⟨hJ, hp_mono, hp0, hpJ, _, _, _⟩ := isValidAnchorSelection_iff.mp hanchor
  have hp_in (j : Fin J) : p j ∈ Set.Icc (-s) s := by
    refine ⟨?_, ?_⟩
    · rw [← hp0]; exact hp_mono.monotone (by simp [Fin.le_def])
    · rw [← hpJ]; exact hp_mono.monotone (by simp only [Fin.le_def]; omega)
  let ε₀ : ℝ := (3 / 4) * ε
  have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; positivity
  have hε₀_le : ε₀ ≤ min (γ ^ 2) (γ ^ 3 / linftyNormOn I f) :=
    (by dsimp only [ε₀]; linarith : ε₀ ≤ ε).trans hε_le
  have hcore := algorithm_robustness_of_localDiscError_le (A := A) hσ hβ hr hγ hs hrs hf_mem
    hε₀_pos hε₀_le hanchor fun j ξ hξ ↦ by
      have hξ_r : ξ ∈ Set.Icc (-r) r := ⟨by linarith [hξ.1, hr], hξ.2⟩
      have hpt := localDiscError_le_sum_discConst hb hσ hβ hs hr hh hc (fun _ _ ↦ 0) N H q
        hH_ceil j (hp_in j) hξ_r
      dsimp only at hpt
      rw [sampleMatrixInfNorm_zero, mul_zero, add_zero] at hpt
      have h3 : 3 * (r * ε / (16 * s)) = r * ((3 / 4) * ε) / (4 * s) := by ring
      dsimp only [ε₀]
      linarith [hpt, hΞ1, hΞ2, hΞ3, h3]
  refine ⟨hcore.1, hcore.2.1, hcore.2.2.trans_eq ?_⟩
  dsimp only [ε₀]; ring

/-- **Gabor STFT Specialization of Theorem 5.4 (Remark 5.6)**:
for `A = Matrix.SpecialLinearGroup.fourierMatrix` (`a = 0`, `b = 1`), noisy phaseless Gabor STFT
samples `Y_{n,k} = ‖V_φ f((β/2) n, h k)‖² + η_{n,k}` yield the linear-in-`ε` and linear-in-`κ`
reconstruction guarantee of Theorem 5.4 with vanishing shear shift `⌈|a| β N / (2 h)⌉ = 0`. -/
theorem algorithm_robustness_gabor {σ β r γ s h ε : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hr : 0 < r) (hγ : 0 < γ) (hs : 0 < s) (hrs : r ≤ 2 * s)
    (hh : 0 < h) {c : ℤ → ℂ} (hc : Memℓp c ⊤) (η : ℤ → ℤ → ℝ) {N H : ℕ}
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ min (γ ^ 2)
      (γ ^ 3 / linftyNormOn (Set.Icc (-s) s)
        (shiftInvariantSeries (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) β c)))
    (hN : (⌈(2 / β) * (s + r / 2)⌉ : ℝ) +
        (2 / (dualDecayRate σ β * β)) *
          Real.log (16 * s * discConstD1 σ β r * seqSupNorm c ^ 2 / (r * ε)) ≤ (N : ℝ))
    (hh_cond : σ *
        Real.log (16 * s * discConstD2 σ β r * seqSupNorm c ^ 2 / (r * ε) + 1) ≤ 1 / h)
    (hH : (1 / (Real.sqrt 2 * Real.pi * σ * h)) *
        Real.sqrt (Real.log (16 * s * discConstD3 σ β r * seqSupNorm c ^ 2 / (r * ε))) ≤ (H : ℝ))
    (hη : sampleMatrixInfNorm N H η ≤ r * ε / (16 * s * h * discConstD4 σ β r))
    {J : ℕ} {p : Fin J → ℝ}
    (hanchor : IsValidAnchorSelection σ β h N H
      (fun n k ↦ ‖Gabor.stftFun (fun u : ℝ ↦ (gaussianGen σ u : ℂ))
        (shiftInvariantSeries (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) β c)
        ((β / 2) * (n : ℝ)) (h * (k : ℝ))‖ ^ 2 + η n k)
      r ((3 / 2) * γ ^ 2) s p) :
    let A := Matrix.SpecialLinearGroup.fourierMatrix
    let f := shiftInvariantSeries (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) β c
    let Y := fun n k : ℤ ↦
      ‖Gabor.stftFun (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) f ((β / 2) * (n : ℝ)) (h * (k : ℝ))‖ ^ 2 +
        η n k
    let I := Set.Icc (-s) s
    SatisfiesConditionP f p γ ∧ (∀ k : Fin (J - 1), ‖phaseTransition A σ β h N H Y p k‖ = 1 ∧
      localRecon A σ β h N H Y p ⟨k.1, by omega⟩ (p ⟨k.1 + 1, by omega⟩ - p ⟨k.1, by omega⟩) ≠ 0) ∧
      phaseDistOn I f (stlctReconstruct A σ β h N H Y p) ≤ (11 / 4) * ε * condFactor I f γ := by
  intro A f Y I
  have hb : (0 : ℝ) < A 0 1 := by simp [A]
  have ha0 : (A 0 0 : ℝ) = 0 := by simp [A]
  have hb1 : (A 0 1 : ℝ) = 1 := by simp [A]
  have hY_eq : Y = noisyStlctSamples A σ β h f η := by
    funext n k
    dsimp only [Y, A]
    rw [noisyStlctSamples_apply, stlctMag_apply, chirpMod_fourierMatrix, stlct_gabor_norm]
  change IsValidAnchorSelection σ β h N H Y r ((3 / 2) * γ ^ 2) s p at hanchor
  rw [hY_eq] at hanchor ⊢
  refine algorithm_robustness hb hσ hβ hr hγ hs hrs hh hc η hε_pos hε_le hN ?_ ?_ hη hanchor
  · simpa [hb1] using hh_cond
  · simpa [ha0, hb1] using hH

/-- **Joint Non-Vacuity Witness for Theorem 5.4 (`exists_algorithm_robustness_witness`)**:
exhibits the non-degenerate STLCT matrix `A = !![2, 3; 1, 2]` (`a = 2 ≠ 0`, `b = 3 > 0`, matching
Section 5.4), a nonzero signal `f ∈ V_β^∞(φ)`, three anchor points `p = ![-1, 0, 1]` (`J = 3`), and
valid lattice parameters `(N, h, H, ε)` jointly satisfying every hypothesis of
`algorithm_robustness`. -/
theorem exists_algorithm_robustness_witness :
    ∃ (A : SL(2, ℝ)) (σ β r γ s h ε : ℝ) (c : ℤ → ℂ) (η : ℤ → ℤ → ℝ) (N H : ℕ)
      (p : Fin 3 → ℝ),
      A 0 0 ≠ 0 ∧ 0 < A 0 1 ∧
      0 < σ ∧ 0 < β ∧ 0 < r ∧ 0 < γ ∧ 0 < s ∧ r ≤ 2 * s ∧ 0 < h ∧
      Memℓp c ⊤ ∧ 0 < ε ∧
      ε ≤ min (γ ^ 2)
        (γ ^ 3 / linftyNormOn (Set.Icc (-s) s)
          (shiftInvariantSeries (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) β c)) ∧
      (⌈(2 / β) * (s + r / 2)⌉ : ℝ) +
          (2 / (dualDecayRate σ β * β)) *
            Real.log (16 * s * discConstD1 σ β r * seqSupNorm c ^ 2 / (r * ε)) ≤ (N : ℝ) ∧
      (σ / A 0 1) *
          Real.log (16 * s * discConstD2 σ β r * seqSupNorm c ^ 2 / (r * ε) + 1) ≤ 1 / h ∧
      (⌈|A 0 0| * β * (N : ℝ) / (2 * h)⌉ : ℝ) +
          (A 0 1 / (Real.sqrt 2 * Real.pi * σ * h)) *
            Real.sqrt (Real.log (16 * s * discConstD3 σ β r * seqSupNorm c ^ 2 / (r * ε))) ≤
          (H : ℝ) ∧
      sampleMatrixInfNorm N H η ≤ r * ε / (16 * s * h * discConstD4 σ β r) ∧
      IsValidAnchorSelection σ β h N H
        (noisyStlctSamples A σ β h
          (shiftInvariantSeries (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) β c) η)
        r ((3 / 2) * γ ^ 2) s p := by
  let A : SL(2, ℝ) := ⟨!![(2 : ℝ), 3; 1, 2], by norm_num [Matrix.det_fin_two_of]⟩
  have ha_ne : (A 0 0 : ℝ) ≠ 0 := by norm_num [A]
  have hb_pos : (0 : ℝ) < A 0 1 := by norm_num [A]
  let σ : ℝ := 1
  let β : ℝ := 1
  let r : ℝ := 1
  let γ : ℝ := 2
  let s : ℝ := 1
  have hσ : 0 < σ := zero_lt_one
  have hβ : 0 < β := zero_lt_one
  have hr : 0 < r := zero_lt_one
  have hγ : 0 < γ := zero_lt_two
  have hs : 0 < s := zero_lt_one
  have hrs : r ≤ 2 * s := by norm_num [r, s]
  let c₀ : ℝ := 4 * Real.exp (1 / 2)
  have hc0_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  let c : ℤ → ℂ := fun n ↦ if n = 0 then (c₀ : ℂ) else 0
  have hc_mem : Memℓp c ⊤ := by
    rw [memℓp_infty_iff]
    refine ⟨c₀, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only [c]
    split_ifs <;> simp [abs_of_pos hc0_pos, hc0_pos.le]
  let f : ℝ → ℂ := shiftInvariantSeries (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) β c
  have hf_eq (t : ℝ) : f t = ((c₀ * gaussianGen 1 t : ℝ) : ℂ) := by
    dsimp only [f, σ, β]
    rw [shiftInvariantSeries_apply, tsum_eq_single 0]
    · simp [c]
    · intro k hk; simp [c, hk]
  have hf_mem : MemShiftInvariantInfty σ β f :=
    memShiftInvariantInfty_shiftInvariantSeries hσ hβ hc_mem
  have hf_cont := continuous_of_memShiftInvariantInfty hσ hβ hf_mem
  let I : Set ℝ := Set.Icc (-s) s
  have hnorm_I_pos : 0 < linftyNormOn I f := by
    have h0_in : (0 : ℝ) ∈ I := ⟨by norm_num [s], by norm_num [s]⟩
    have hf0 : ‖f 0‖ = c₀ := by
      rw [hf_eq 0, gaussianGen_apply, Complex.norm_real]
      simp [Real.norm_of_nonneg hc0_pos.le]
    exact hc0_pos.trans_le (hf0.symm.trans_le
      (norm_le_linftyNormOn_Icc (by norm_num [s] : -s < s) hf_cont h0_in))
  let ε : ℝ := (1 / 2) * min (γ ^ 2) (γ ^ 3 / linftyNormOn I f)
  have hm_pos : 0 < min (γ ^ 2) (γ ^ 3 / linftyNormOn I f) :=
    lt_min (by positivity) (div_pos (by positivity) hnorm_I_pos)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_le : ε ≤ min (γ ^ 2) (γ ^ 3 / linftyNormOn I f) := by
    dsimp only [ε]; linarith
  let B_N : ℝ := (⌈(2 / β) * (s + r / 2)⌉ : ℝ) +
    (2 / (dualDecayRate σ β * β)) *
      Real.log (16 * s * discConstD1 σ β r * seqSupNorm c ^ 2 / (r * ε))
  obtain ⟨N, hN⟩ := exists_nat_ge B_N
  let B_h : ℝ := max 1 ((σ / A 0 1) *
    Real.log (16 * s * discConstD2 σ β r * seqSupNorm c ^ 2 / (r * ε) + 1))
  have hBh_pos : 0 < B_h := zero_lt_one.trans_le (le_max_left 1 _)
  let h : ℝ := 1 / B_h
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hh_cond : (σ / A 0 1) *
      Real.log (16 * s * discConstD2 σ β r * seqSupNorm c ^ 2 / (r * ε) + 1) ≤ 1 / h := by
    rw [show 1 / h = B_h by dsimp only [h]; field_simp [hBh_pos.ne']]
    exact le_max_right 1 _
  let B_H : ℝ := (⌈|A 0 0| * β * (N : ℝ) / (2 * h)⌉ : ℝ) +
    (A 0 1 / (Real.sqrt 2 * Real.pi * σ * h)) *
      Real.sqrt (Real.log (16 * s * discConstD3 σ β r * seqSupNorm c ^ 2 / (r * ε)))
  obtain ⟨H, hH⟩ := exists_nat_ge B_H
  let η : ℤ → ℤ → ℝ := fun _ _ ↦ 0
  have hη : sampleMatrixInfNorm N H η ≤ r * ε / (16 * s * h * discConstD4 σ β r) := by
    dsimp only [η]
    rw [sampleMatrixInfNorm_zero]
    have hD4 := discConstD4_pos hσ hβ r
    positivity
  let p : Fin 3 → ℝ := ![-1, 0, 1]
  have hp_mono : StrictMono p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
  have hp_in (j : Fin 3) : p j ∈ Set.Icc (-s) s := by
    fin_cases j <;> norm_num [p, s]
  have hf_pj_ge (j : Fin 3) : 4 ≤ ‖f (p j)‖ := by
    rw [hf_eq (p j), Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hc0_pos.le (by rw [gaussianGen_apply]; positivity)),
      gaussianGen_apply]
    dsimp only [c₀]
    rw [mul_assoc, ← Real.exp_add]
    have hsq : (p j) ^ 2 ≤ 1 := by fin_cases j <;> norm_num [p]
    have hexp_ge : 1 ≤ Real.exp (1 / 2 + -(p j) ^ 2 / (2 * 1 ^ 2)) :=
      Real.one_le_exp (by linarith)
    nlinarith
  obtain ⟨q, hH_ceil, hΞ1, hΞ2, hΞ3⟩ :=
    sampling_terms_le_sixteenth hb_pos hσ hβ hs hr hh_pos hε_pos hN hh_cond hH
  have hanchor : IsValidAnchorSelection σ β h N H (noisyStlctSamples A σ β h f η)
      r ((3 / 2) * γ ^ 2) s p := by
    refine isValidAnchorSelection_iff.mpr
      ⟨by decide, hp_mono, by norm_num [p, s], by norm_num [p, s], ?_, ?_, ?_⟩
    · intro j
      have hE0 : |‖f (p j)‖ ^ 2 - anchorDetector σ β h N H (noisyStlctSamples A σ β h f η) (p j)| ≤
          γ ^ 2 / 2 := by
        rw [← anchorMag_apply, ← localDiscError_zero_eq A]
        have hpt := localDiscError_le_sum_discConst hb_pos hσ hβ hs hr hh_pos hc_mem η N H q
          hH_ceil j (hp_in j) ⟨by linarith, hr.le⟩
        dsimp only at hpt
        have hη0 : discConstD4 σ β r * h * sampleMatrixInfNorm N H η = 0 := by
          dsimp only [η]; rw [sampleMatrixInfNorm_zero, mul_zero]
        have hle_ep : localDiscError A σ β h N H f (noisyStlctSamples A σ β h f η) p j 0 ≤
            3 * r * ε / (16 * s) := by
          dsimp only [r, s] at hpt hΞ1 hΞ2 hΞ3 ⊢
          linarith [hpt, hΞ1, hΞ2, hΞ3, hη0]
        have hε_γ2 : ε ≤ γ ^ 2 := hε_le.trans (min_le_left _ _)
        dsimp only [r, s] at hle_ep
        linarith
      have hfp2 : 16 ≤ ‖f (p j)‖ ^ 2 := by nlinarith [hf_pj_ge j]
      have h2 := (abs_le.mp hE0).2
      dsimp only [γ] at h2 ⊢
      linarith
    · intro j hj
      match j, hj with
      | 0, _ => norm_num [p, r]
      | 1, _ => norm_num [p, r]
      | _ + 2, hj => omega
    · intro j hj
      match j, hj with
      | 0, _ => norm_num [p, r]
      | _ + 1, hj => omega
  exact ⟨A, σ, β, r, γ, s, h, ε, c, η, N, H, p, ha_ne, hb_pos, hσ, hβ, hr, hγ, hs, hrs, hh_pos,
    hc_mem, hε_pos, hε_le, hN, hh_cond, hH, hη, hanchor⟩

end Papers.arxiv_2605_07842
