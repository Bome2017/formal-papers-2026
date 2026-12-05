module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel P. Langlois, Akwum Onwunta,
   Jérôme Darbon, "Continuous-time analysis and algorithms for linear and convex quadratic
   programs via exactly solvable differential inclusions", arXiv:2610.30300,
   https://arxiv.org/abs/2610.30300. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30300.NNLSDirection

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shared Continuous Finite-Accumulation Alignment Tools

Formalization of the continuous driven-integral bound, alignment hierarchy, and eventual
vanishing/nonvanishing sign dichotomy from Appendix B.2.1 (`\label{app:shared_objects}`,
lines 151–229) of Gabriel P. Langlois, Akwum Onwunta, and Jérôme Darbon,
*"Continuous-time analysis and algorithms for linear and convex quadratic programs via exactly
solvable differential inclusions"* (`arXiv:2610.30300`).

## Main declarations

- `lem_driven_shared`.
- `lem_alignment_shared`.
- `lem_sign_shared`.

## Source correspondence

Read against `sections/B_appendix_proofs.tex`
(lines 151–229, `arXiv:2610.30300`):
- `\label{lem:driven_shared}`,
  `\label{eq:fullann_shared}`: `lem_driven_shared`.
- `\label{lem:alignment_shared}`, `\label{eq:levelrig_shared}`: `lem_alignment_shared`.
- `\label{lem:sign_shared}`: `lem_sign_shared`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2610_30300

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped BigOperators ENNReal Interval Matrix NNReal Pointwise RealInnerProductSpace Topology

/-! ### Private piecewise-integrability and interval helpers -/

private lemma strictMono_lt_tendsto {τSeq : ℕ → ℝ} {tauBar : ℝ} (hmono : StrictMono τSeq)
    (hlim : Tendsto τSeq atTop (𝓝 tauBar)) (k : ℕ) : τSeq k < tauBar := by
  have hle : τSeq (k + 1) ≤ tauBar :=
    ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨k + 1, fun j hj ↦ hmono.monotone hj⟩)
  exact (hmono (Nat.lt_succ_self k)).trans_le hle

private lemma exists_piece_of_mem_Ico {τSeq : ℕ → ℝ} {tauBar : ℝ}
    (hlim : Tendsto τSeq atTop (𝓝 tauBar)) {τ : ℝ} (hlo : τSeq 0 ≤ τ) (hhi : τ < tauBar) :
    ∃ k : ℕ, τ ∈ Ico (τSeq k) (τSeq (k + 1)) := by
  classical
  have hex : ∃ k : ℕ, τ < τSeq (k + 1) := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).1 τ hhi)
    exact ⟨N, hN (N + 1) (Nat.le_succ N)⟩
  let k := Nat.find hex
  have hk_gt : τ < τSeq (k + 1) := Nat.find_spec hex
  have hk_le : τSeq k ≤ τ := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · exact hk0 ▸ hlo
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
      have hm_lt : m < k := by rw [hm]; exact Nat.lt_succ_self m
      rw [hm]
      exact not_lt.mp (Nat.find_min hex hm_lt)
  exact ⟨k, hk_le, hk_gt⟩

private lemma intervalIntegrable_antitoneOn_nonneg_Ico {s : ℝ → ℝ} {a b c d : ℝ}
    (hs_pos : ∀ τ ∈ Ico a d, 0 < s τ) (hs_anti : AntitoneOn s (Ico a d))
    (hac : a ≤ c) (hcd : c ≤ b) (hbd : b ≤ d) : IntervalIntegrable s volume c b := by
  classical
  let s' : ℝ → ℝ := fun ρ ↦ if ρ < d then s ρ else 0
  have hs'_anti : AntitoneOn s' (uIcc c b) := by
    rw [uIcc_of_le hcd]
    intro x hx y hy hxy
    by_cases hyd : y < d
    · have hxd : x < d := hxy.trans_lt hyd
      simp only [s', hxd, hyd, ↓reduceIte]
      exact hs_anti ⟨hac.trans hx.1, hxd⟩ ⟨hac.trans hy.1, hyd⟩ hxy
    · by_cases hxd : x < d
      · simp only [s', hxd, hyd, ↓reduceIte]
        exact (hs_pos x ⟨hac.trans hx.1, hxd⟩).le
      · simp [s', hxd, hyd]
  have hae : EqOn s' s (Ioo c b) := fun ρ hρ ↦ by
    have hρd : ρ < d := hρ.2.trans_le hbd
    simp [s', hρd]
  have hae_uIoc : ∀ᵐ ρ ∂volume, ρ ∈ Ι c b → s' ρ = s ρ := by
    rw [uIoc_of_le hcd]
    have hsing : volume ({b} : Set ℝ) = 0 := Real.volume_singleton
    filter_upwards [compl_mem_ae_iff.mpr hsing] with ρ hρ hmem
    have hρlt : ρ < b := lt_of_le_of_ne hmem.2 (Set.mem_compl_singleton_iff.mp hρ)
    exact hae ⟨hmem.1, hρlt⟩
  exact hs'_anti.intervalIntegrable.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae_uIoc)

private lemma aestronglyMeasurable_antitoneOn_Ico {s : ℝ → ℝ} {τSeq : ℕ → ℝ} {d : ℝ}
    (hmono : StrictMono τSeq) (hlim : Tendsto τSeq atTop (𝓝 d))
    (hs_pos : ∀ τ ∈ Ico (τSeq 0) d, 0 < s τ)
    (hs_anti : AntitoneOn s (Ico (τSeq 0) d)) :
    AEStronglyMeasurable s (volume.restrict (Ico (τSeq 0) d)) := by
  have h1 : volume.restrict (Ico (τSeq 0) d) = volume.restrict (Ioo (τSeq 0) d) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ico.symm
  have hU : Ioo (τSeq 0) d = ⋃ k : ℕ, Ioo (τSeq 0) (τSeq k) := by
    ext ρ; simp only [mem_Ioo, mem_iUnion]
    refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun ⟨k, hlo, hhi⟩ ↦ ⟨hlo, hhi.trans (strictMono_lt_tendsto
      hmono hlim k)⟩⟩
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).1 ρ hhi)
    exact ⟨k, hlo, hk k le_rfl⟩
  rw [h1, hU, aestronglyMeasurable_iUnion_iff]
  intro k
  have hle : τSeq 0 ≤ τSeq k := hmono.monotone (Nat.zero_le k)
  have hlt : τSeq k ≤ d := (strictMono_lt_tendsto hmono hlim k).le
  have hint := intervalIntegrable_antitoneOn_nonneg_Ico hs_pos hs_anti le_rfl hle hlt
  have hae : AEStronglyMeasurable s (volume.restrict (Ioc (τSeq 0) (τSeq k))) := by
    simpa [uIoc_of_le hle] using hint.1.aestronglyMeasurable
  exact hae.mono_measure (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)

private lemma intervalIntegrable_piecewise_Ico {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    {d c b : ℝ} {τSeq : ℕ → ℝ} (hmono : StrictMono τSeq)
    (hlim : Tendsto τSeq atTop (𝓝 d)) (hac : τSeq 0 ≤ c) (hcd : c ≤ b) (hbd : b ≤ d)
    {JFun : ℝ → Finset (Fin m)}
    (hJ_piece : ∀ k, ∀ ρ ∈ Ico (τSeq k) (τSeq (k + 1)), JFun ρ = JFun (τSeq k))
    {g : Finset (Fin m) → ℝ → E}
    (hg_bdd : ∀ J', ∃ M : ℝ, ∀ ρ ∈ Ico (τSeq 0) d, ‖g J' ρ‖ ≤ M)
    (hg_meas : ∀ J', AEStronglyMeasurable (g J') (volume.restrict (Ico (τSeq 0) d))) :
    IntervalIntegrable (fun ρ ↦ g (JFun ρ) ρ) volume c b := by
  classical
  let a := τSeq 0
  let S : Finset (Fin m) → Set ℝ := fun J' ↦ {ρ ∈ Ico a d | JFun ρ = J'}
  have hS_meas : ∀ J', MeasurableSet (S J') := fun J' ↦ by
    have heq : S J' = ⋃ k ∈ {k : ℕ | JFun (τSeq k) = J'}, Ico (τSeq k) (τSeq (k + 1)) := by
      ext ρ; simp only [S, mem_ofPred_eq, mem_iUnion, exists_prop]
      refine ⟨fun ⟨⟨hlo, hhi⟩, hJ⟩ ↦ ?_, fun ⟨k, hk, hρk⟩ ↦ ?_⟩
      · obtain ⟨k, hρk⟩ := exists_piece_of_mem_Ico hlim hlo hhi
        exact ⟨k, by rw [← hJ_piece k ρ hρk, hJ], hρk⟩
      · have hle_k : a ≤ τSeq k := hmono.monotone (Nat.zero_le k)
        have hlt_d : τSeq (k + 1) ≤ d := (strictMono_lt_tendsto hmono hlim (k + 1)).le
        exact ⟨⟨hle_k.trans hρk.1, hρk.2.trans_le hlt_d⟩, by rw [hJ_piece k ρ hρk, hk]⟩
    rw [heq]
    exact MeasurableSet.biUnion (Set.to_countable _) fun _ _ ↦ measurableSet_Ico
  have hIoc_le : volume.restrict (Ι c b) ≤ volume.restrict (Ico a d) := by
    have h1 : (Ioc c b : Set ℝ) =ᵐ[volume] Ioo c b :=
      (Ioo_ae_eq_Ioc (μ := volume) (a := c) (b := b)).symm
    rw [uIoc_of_le hcd, Measure.restrict_congr_set h1]
    exact Measure.restrict_mono (s := Ioo c b) (s' := Ico a d)
      (fun ρ h ↦ ⟨hac.trans h.1.le, h.2.trans_le hbd⟩) le_rfl
  let F : ℝ → E := fun ρ ↦ ∑ J' : Finset (Fin m), (S J').indicator (g J') ρ
  have hF_eq_sum : F = ∑ J' : Finset (Fin m), (S J').indicator (g J') :=
    funext fun ρ ↦ (Finset.sum_apply ρ Finset.univ _).symm
  have hF_int : IntervalIntegrable F volume c b := by
    rw [hF_eq_sum]
    refine IntervalIntegrable.sum Finset.univ fun J' _ ↦ ?_
    obtain ⟨M, hM⟩ := hg_bdd J'
    have hconst : IntervalIntegrable (fun _ : ℝ ↦ max M 0) volume c b := intervalIntegrable_const
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
    have hmeas : AEStronglyMeasurable ((S J').indicator (g J')) (volume.restrict (Ioc c b)) := by
      rw [← uIoc_of_le hcd]
      exact ((hg_meas J').mono_measure hIoc_le).indicator (hS_meas J')
    refine (hconst.1).mono' hmeas (Eventually.of_forall fun ρ ↦ ?_)
    by_cases hρ : ρ ∈ S J'
    · rw [Set.indicator_of_mem hρ]; exact (hM ρ hρ.1).trans (le_max_left M 0)
    · rw [Set.indicator_of_notMem hρ, norm_zero]; exact le_max_right M 0
  have hF_ae : ∀ᵐ ρ ∂volume, ρ ∈ Ι c b → F ρ = g (JFun ρ) ρ := by
    rw [uIoc_of_le hcd]
    have hsing : volume ({b} : Set ℝ) = 0 := Real.volume_singleton
    filter_upwards [compl_mem_ae_iff.mpr hsing] with ρ hρ hmem
    have hρlt : ρ < b := lt_of_le_of_ne hmem.2 (Set.mem_compl_singleton_iff.mp hρ)
    have hρ_Ico : ρ ∈ Ico a d := ⟨hac.trans hmem.1.le, hρlt.trans_le hbd⟩
    dsimp [F]
    rw [Finset.sum_eq_single (JFun ρ)]
    · exact Set.indicator_of_mem (show ρ ∈ S (JFun ρ) from ⟨hρ_Ico, rfl⟩) _
    · intro J' _ hne
      exact Set.indicator_of_notMem (fun (h : ρ ∈ S J') ↦ hne (show JFun ρ = J' from h.2).symm) _
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  exact hF_int.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hF_ae)

private lemma intervalIntegral_pow_sub_factorial (tauBar τ : ℝ) (r : ℕ) :
    ∫ ρ in τ..tauBar, (tauBar - ρ) ^ r / (r.factorial : ℝ) =
      (tauBar - τ) ^ (r + 1) / ((r + 1).factorial : ℝ) := by
  let F : ℝ → ℝ := fun ρ ↦ -((tauBar - ρ) ^ (r + 1) / ((r + 1).factorial : ℝ))
  have hderiv : ∀ ρ ∈ uIcc τ tauBar,
      HasDerivAt F ((tauBar - ρ) ^ r / (r.factorial : ℝ)) ρ := fun ρ _ ↦ by
    have hsub : HasDerivAt (fun x ↦ tauBar - x) (-1) ρ := by
      simpa using (hasDerivAt_const ρ tauBar).fun_sub (hasDerivAt_id ρ)
    have hpow := (hasDerivAt_pow (r + 1) (tauBar - ρ)).comp ρ hsub
    have hdiv := (hpow.div_const (((r + 1).factorial : ℝ))).neg
    refine hdiv.congr_deriv ?_
    have hfac : ((r + 1).factorial : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    rw [Nat.add_sub_cancel, hfac]; field_simp [hr1]
  have hint : IntervalIntegrable (fun ρ ↦ (tauBar - ρ) ^ r / (r.factorial : ℝ)) volume τ tauBar :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

private lemma inner_nullProj_apply_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin m)) (h v : EuclideanSpace ℝ (Fin n)) :
    ⟪(nullProj A J).toEuclideanLin h, v⟫_ℝ = ⟪h, (nullProj A J).toEuclideanLin v⟫_ℝ := by
  have hadj : LinearMap.adjoint (nullProj A J).toEuclideanLin = (nullProj A J).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_nullProj A J).eq]
  nth_rw 1 [← hadj]; rw [LinearMap.adjoint_inner_left]

private lemma nullProj_comp_nullProj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin m)) (h : EuclideanSpace ℝ (Fin n)) :
    (nullProj A J).toEuclideanLin ((nullProj A J).toEuclideanLin h) =
      (nullProj A J).toEuclideanLin h := by
  apply WithLp.ofLp_injective 2
  rw [toEuclideanLin_apply_coord, toEuclideanLin_apply_coord, Matrix.mulVec_mulVec,
    nullProj_mul_self]

/-! ### Continuous Driven Bound, Alignment Hierarchy, and Sign Dichotomy -/

section ContinuousSharedTools
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}

/-- Continuous driven-integral bound and common drift vector along pieces accumulating at
`tauBar`. -/
theorem lem_driven_shared (hQ : Q.PosSemidef)
    {τSeq : ℕ → ℝ} {tauBar : ℝ} (hmono : StrictMono τSeq)
    (hlim : Tendsto τSeq atTop (𝓝 tauBar)) {JFun : ℝ → Finset (Fin m)}
    (hJ_piece : ∀ k, ∀ ρ ∈ Ico (τSeq k) (τSeq (k + 1)), JFun ρ = JFun (τSeq k))
    (hJ_rec : ∀ k₀ : ℕ, ∃ᶠ k in atTop, JFun (τSeq k) = JFun (τSeq k₀))
    {s : ℝ → ℝ} (hs_pos : ∀ τ ∈ Ico (τSeq 0) tauBar, 0 < s τ)
    (hs_anti : AntitoneOn s (Ico (τSeq 0) tauBar)) (h : EuclideanSpace ℝ (Fin n))
    {ω : ℝ → EuclideanSpace ℝ (Fin n)}
    (hω_bdd : ∃ M : ℝ, ∀ τ ∈ Ico (τSeq 0) tauBar, ‖ω τ‖ ≤ M)
    (hω_meas : AEStronglyMeasurable ω (volume.restrict (Ico (τSeq 0) tauBar)))
    (hω_eq : ∀ τ ∈ Ico (τSeq 0) tauBar,
      ω τ = -∫ ρ in τ..tauBar,
        s ρ • (nullProj A (JFun ρ)).toEuclideanLin h -
          (compressedHessian Q A (JFun ρ)).toEuclideanLin (ω ρ))
    (hω_ker : ∀ τ ∈ Ico (τSeq 0) tauBar, ∀ i ∈ JFun τ, (A *ᵥ (ω τ).ofLp) i = 0) :
    let u : Finset (Fin m) → EuclideanSpace ℝ (Fin n) := fun J' ↦ (nullProj A J').toEuclideanLin h
    let uMax : ℝ := sSup (Set.range fun k : ℕ ↦ ‖u (JFun (τSeq k))‖)
    (∀ τ ∈ Ico (τSeq 0) tauBar, opNormMat Q * (tauBar - τ) ≤ 1 / 2 →
      ‖ω τ‖ ≤ 2 * uMax * (∫ ρ in τ..tauBar, s ρ)) ∧
    ∃ uCom : EuclideanSpace ℝ (Fin n),
      (∀ τ ∈ Ico (τSeq 0) tauBar, u (JFun τ) = uCom) ∧
      (∀ τ ∈ Ico (τSeq 0) tauBar, ∀ i ∈ JFun τ, (A *ᵥ uCom.ofLp) i = 0) := by
  classical
  intro u uMax
  let 𝓙 : Finset (Finset (Fin m)) := Finset.univ.filter fun J' ↦ ∃ k, JFun (τSeq k) = J'
  have h𝓙_ne : 𝓙.Nonempty := ⟨JFun (τSeq 0), Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, 0, rfl⟩⟩
  have huMax_eq : uMax = 𝓙.sup' h𝓙_ne fun J' ↦ ‖u J'‖ := by
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (Finset.sup'_le _ _ fun J' hJ' ↦ ?_)
    · rintro _ ⟨k, rfl⟩
      exact Finset.le_sup' (fun J' ↦ ‖u J'‖)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, rfl⟩)
    · obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hJ').2
      have hbd_u : BddAbove (Set.range fun k : ℕ ↦ ‖u (JFun (τSeq k))‖) :=
        ⟨‖h‖, by rintro _ ⟨j, rfl⟩; exact norm_nullProj_apply_le A _ h⟩
      exact le_csSup hbd_u ⟨k, rfl⟩
  rw [huMax_eq]
  set uMax' : ℝ := 𝓙.sup' h𝓙_ne fun J' ↦ ‖u J'‖
  obtain ⟨Mω, hMω⟩ := hω_bdd
  have h𝓙_mem : ∀ τ ∈ Ico (τSeq 0) tauBar, JFun τ ∈ 𝓙 := fun τ hτ ↦ by
    obtain ⟨k, hk⟩ := exists_piece_of_mem_Ico hlim hτ.1 hτ.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, (hJ_piece k τ hk).symm⟩
  have hu_le : ∀ τ ∈ Ico (τSeq 0) tauBar, ‖u (JFun τ)‖ ≤ uMax' := fun τ hτ ↦
    Finset.le_sup' (fun J' ↦ ‖u J'‖) (h𝓙_mem τ hτ)
  have hs_aemeas : AEStronglyMeasurable s (volume.restrict (Ico (τSeq 0) tauBar)) :=
    aestronglyMeasurable_antitoneOn_Ico hmono hlim hs_pos hs_anti
  let integrand : Finset (Fin m) → ℝ → EuclideanSpace ℝ (Fin n) := fun J' ρ ↦
    s ρ • u J' - (compressedHessian Q A J').toEuclideanLin (ω ρ)
  have hint_piece : ∀ {c b : ℝ}, τSeq 0 ≤ c → c ≤ b → b ≤ tauBar →
      IntervalIntegrable (fun ρ ↦ integrand (JFun ρ) ρ) volume c b := fun hac hcd hbd ↦ by
    refine intervalIntegrable_piecewise_Ico hmono hlim hac hcd hbd hJ_piece (fun J' ↦ ?_)
      (fun J' ↦ ?_)
    · refine ⟨s (τSeq 0) * ‖h‖ + opNormMat Q * max Mω 0, fun ρ hρ ↦ ?_⟩
      have hsρ_pos : 0 ≤ s ρ := (hs_pos ρ hρ).le
      have hsρ_le : s ρ ≤ s (τSeq 0) := hs_anti ⟨le_rfl, strictMono_lt_tendsto hmono hlim 0⟩
        hρ hρ.1
      have h1 : ‖s ρ • u J'‖ ≤ s (τSeq 0) * ‖h‖ := by
        rw [norm_smul, Real.norm_of_nonneg hsρ_pos]
        exact mul_le_mul hsρ_le (norm_nullProj_apply_le A J' h) (norm_nonneg _)
          (hs_pos (τSeq 0) ⟨le_rfl, strictMono_lt_tendsto hmono hlim 0⟩).le
      have h2 : ‖(compressedHessian Q A J').toEuclideanLin (ω ρ)‖ ≤ opNormMat Q * max Mω 0 :=
        (norm_compressedHessian_apply_le Q A J' _).trans
          (mul_le_mul_of_nonneg_left ((hMω ρ hρ).trans (le_max_left _ _)) (opNormMat_nonneg Q))
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    · have h1 : AEStronglyMeasurable (fun ρ ↦ s ρ • u J') (volume.restrict (Ico (τSeq 0) tauBar)) :=
        hs_aemeas.smul_const (u J')
      have h2 : AEStronglyMeasurable (fun ρ ↦ (compressedHessian Q A J').toEuclideanLin (ω ρ))
          (volume.restrict (Ico (τSeq 0) tauBar)) :=
        ((compressedHessian Q A J').toEuclideanLin.toContinuousLinearMap.continuous
          ).comp_aestronglyMeasurable hω_meas
      exact h1.sub h2
  have hs_int : ∀ {c b : ℝ}, τSeq 0 ≤ c → c ≤ b → b ≤ tauBar →
      IntervalIntegrable s volume c b := fun hac hcd hbd ↦
    intervalIntegrable_antitoneOn_nonneg_Ico hs_pos hs_anti hac hcd hbd
  have hpart1 : ∀ τ ∈ Ico (τSeq 0) tauBar, opNormMat Q * (tauBar - τ) ≤ 1 / 2 →
      ‖ω τ‖ ≤ 2 * uMax' * (∫ ρ in τ..tauBar, s ρ) := by
    intro τ hτ hQσ
    let Sτ : Set ℝ := (fun ρ ↦ ‖ω ρ‖) '' Ico τ tauBar
    have hSτ_ne : Sτ.Nonempty := ⟨‖ω τ‖, τ, ⟨le_rfl, hτ.2⟩, rfl⟩
    have hSτ_bdd : BddAbove Sτ :=
      ⟨Mω, by rintro _ ⟨ρ, hρ, rfl⟩; exact hMω ρ ⟨hτ.1.trans hρ.1, hρ.2⟩⟩
    let Ω : ℝ := sSup Sτ
    have hΩ_nonneg : 0 ≤ Ω := (norm_nonneg (ω τ)).trans (le_csSup hSτ_bdd ⟨τ, ⟨le_rfl, hτ.2⟩, rfl⟩)
    have hΛ_int : IntervalIntegrable s volume τ tauBar := hs_int hτ.1 hτ.2.le le_rfl
    have huMax_nonneg : 0 ≤ uMax' := (norm_nonneg _).trans (hu_le τ hτ)
    have hbd_all : ∀ ρ ∈ Ico τ tauBar,
        ‖ω ρ‖ ≤ uMax' * (∫ r in τ..tauBar, s r) + (1 / 2 : ℝ) * Ω := by
      intro ρ hρ
      have hρ_Ico : ρ ∈ Ico (τSeq 0) tauBar := ⟨hτ.1.trans hρ.1, hρ.2⟩
      have hint_ρ : IntervalIntegrable (fun r ↦ integrand (JFun r) r) volume ρ tauBar :=
        hint_piece hρ_Ico.1 hρ.2.le le_rfl
      have hs_ρ : IntervalIntegrable s volume ρ tauBar := hs_int hρ_Ico.1 hρ.2.le le_rfl
      have hnorm_int : ‖ω ρ‖ ≤ ∫ r in ρ..tauBar, ‖integrand (JFun r) r‖ := by
        rw [hω_eq ρ hρ_Ico, norm_neg]
        exact intervalIntegral.norm_integral_le_integral_norm hρ.2.le
      have hmaj_int : ∫ r in ρ..tauBar, ‖integrand (JFun r) r‖ ≤
          ∫ r in ρ..tauBar, (uMax' * s r + opNormMat Q * Ω) := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hρ.2.le hint_ρ.norm
          ((hs_ρ.const_mul uMax').add intervalIntegrable_const) fun r hr ↦ ?_
        have hr_Ico0 : r ∈ Ico (τSeq 0) tauBar := ⟨hρ_Ico.1.trans hr.1.le, hr.2⟩
        have hr_Icoτ : r ∈ Ico τ tauBar := ⟨hρ.1.trans hr.1.le, hr.2⟩
        have h1 : ‖s r • u (JFun r)‖ ≤ uMax' * s r := by
          rw [norm_smul, Real.norm_of_nonneg (hs_pos r hr_Ico0).le, mul_comm]
          exact mul_le_mul_of_nonneg_right (hu_le r hr_Ico0) (hs_pos r hr_Ico0).le
        have h2 : ‖(compressedHessian Q A (JFun r)).toEuclideanLin (ω r)‖ ≤ opNormMat Q * Ω :=
          (norm_compressedHessian_apply_le Q A (JFun r) (ω r)).trans
            (mul_le_mul_of_nonneg_left (le_csSup hSτ_bdd ⟨r, hr_Icoτ, rfl⟩)
              (opNormMat_nonneg Q))
        exact (norm_sub_le _ _).trans (add_le_add h1 h2)
      have hrhs : ∫ r in ρ..tauBar, (uMax' * s r + opNormMat Q * Ω) =
          uMax' * (∫ r in ρ..tauBar, s r) + opNormMat Q * (tauBar - ρ) * Ω := by
        rw [intervalIntegral.integral_add (hs_ρ.const_mul uMax') intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
        ring
      have hΛ_le : ∫ r in ρ..tauBar, s r ≤ ∫ r in τ..tauBar, s r := by
        have hs_τρ : IntervalIntegrable s volume τ ρ := hs_int hτ.1 hρ.1 hρ.2.le
        have hs_nonneg : 0 ≤ ∫ r in τ..ρ, s r := by
          refine intervalIntegral.integral_nonneg hρ.1 fun r hr ↦ ?_
          exact (hs_pos r ⟨hτ.1.trans hr.1, hr.2.trans_lt hρ.2⟩).le
        have hadj := intervalIntegral.integral_add_adjacent_intervals hs_τρ hs_ρ
        linarith
      have hhalf : opNormMat Q * (tauBar - ρ) * Ω ≤ (1 / 2 : ℝ) * Ω :=
        mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (by linarith [hρ.1]) (opNormMat_nonneg Q)).trans hQσ)
          hΩ_nonneg
      have h1 : uMax' * (∫ r in ρ..tauBar, s r) ≤ uMax' * (∫ r in τ..tauBar, s r) :=
        mul_le_mul_of_nonneg_left hΛ_le huMax_nonneg
      linarith
    have hΩ_le : Ω ≤ uMax' * (∫ r in τ..tauBar, s r) + (1 / 2 : ℝ) * Ω :=
      csSup_le hSτ_ne (by rintro _ ⟨ρ, hρ, rfl⟩; exact hbd_all ρ hρ)
    have hω_le_Ω : ‖ω τ‖ ≤ Ω := le_csSup hSτ_bdd ⟨τ, ⟨le_rfl, hτ.2⟩, rfl⟩
    linarith
  obtain ⟨JTilde, hJTilde_mem, hJTilde_min⟩ :=
    Finset.exists_min_image 𝓙 (fun J' ↦ ‖u J'‖) h𝓙_ne
  obtain ⟨kTilde, hkTilde_eq⟩ := (Finset.mem_filter.mp hJTilde_mem).2
  let uCom := u JTilde
  let qCom := h - uCom
  have hqCom_test : ∀ J' : Finset (Fin m), J' ∈ 𝓙 → (1 / 2 : ℝ) * ‖u J' - uCom‖ ^ 2 ≤
      ⟪qCom, u J'⟫_ℝ := fun J' hJ' ↦ by
    have hmin : ‖uCom‖ ^ 2 ≤ ‖u J'‖ ^ 2 := by
      have hm := hJTilde_min J' hJ'
      nlinarith [norm_nonneg uCom, norm_nonneg (u J')]
    have horth : ⟪h, u J'⟫_ℝ = ‖u J'‖ ^ 2 := by
      have h1 : ⟪u J', h⟫_ℝ = ⟪(nullProj A J').toEuclideanLin (u J'), h⟫_ℝ := by
        rw [show (nullProj A J').toEuclideanLin (u J') = u J' from nullProj_comp_nullProj A J' h]
      rw [real_inner_comm, h1, inner_nullProj_apply_self, real_inner_self_eq_norm_sq]
    have hinner : ⟪qCom, u J'⟫_ℝ = ‖u J'‖ ^ 2 - ⟪u J', uCom⟫_ℝ := by
      dsimp [qCom]; rw [inner_sub_left, horth, real_inner_comm uCom (u J')]
    have hsq : ‖u J' - uCom‖ ^ 2 = ‖u J'‖ ^ 2 - 2 * ⟪u J', uCom⟫_ℝ + ‖uCom‖ ^ 2 :=
      norm_sub_sq_real (u J') uCom
    linarith
  have hqCom_ann : ∀ J' : Finset (Fin m), u J' = uCom →
      ∀ v : EuclideanSpace ℝ (Fin n), ⟪qCom, (compressedHessian Q A J').toEuclideanLin v⟫_ℝ = 0 :=
    fun J' hu_eq v ↦ by
      have hsym : (compressedHessian Q A J').IsSymm :=
        isSymm_compressedHessian (isSymm_of_posSemidef hQ) A J'
      have hS_q : (compressedHessian Q A J').toEuclideanLin qCom = 0 := by
        have hPq : (nullProj A J').toEuclideanLin qCom = 0 := by
          dsimp [qCom]; rw [map_sub, ← hu_eq]
          change u J' - (nullProj A J').toEuclideanLin (u J') = 0
          rw [nullProj_comp_nullProj, sub_self]
        have hPq_vec : nullProj A J' *ᵥ qCom.ofLp = 0 := by
          rw [← toEuclideanLin_apply_coord, hPq]; rfl
        apply WithLp.ofLp_injective 2
        rw [compressedHessian_def, toEuclideanLin_apply_coord, Matrix.mul_assoc,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPq_vec,
          Matrix.mulVec_zero, Matrix.mulVec_zero]; rfl
      rw [← inner_transpose_toEuclideanLin, hsym.eq, hS_q, inner_zero_left]
  have hqCom_ker : ∀ v : EuclideanSpace ℝ (Fin n),
      (∀ i ∈ JTilde, (A *ᵥ v.ofLp) i = 0) → ⟪qCom, v⟫_ℝ = 0 := fun v hv ↦ by
    dsimp [qCom, uCom, u]
    rw [inner_sub_left, inner_nullProj_apply_self, nullProj_apply_eq_self hv, sub_self]
  have hall_eq : ∀ J' ∈ 𝓙, u J' = uCom := by
    by_contra hnot
    push Not at hnot
    let 𝓙Bad : Finset (Finset (Fin m)) := 𝓙.filter (fun J' ↦ u J' ≠ uCom)
    obtain ⟨JBad, hJBad_mem, hJBad_ne⟩ := hnot
    have h𝓙Bad_ne : 𝓙Bad.Nonempty := ⟨JBad, Finset.mem_filter.mpr ⟨hJBad_mem, hJBad_ne⟩⟩
    obtain ⟨kBad, hkBad_eq⟩ := (Finset.mem_filter.mp hJBad_mem).2
    let β : ℝ := (1 / 2 : ℝ) * 𝓙Bad.inf' h𝓙Bad_ne fun J' ↦ ‖u J' - uCom‖ ^ 2
    have hβ_pos : 0 < β := by
      refine mul_pos (by norm_num) ((Finset.lt_inf'_iff h𝓙Bad_ne).mpr fun J' hJ' ↦ ?_)
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hJ').2))
    have huMax_nonneg : 0 ≤ uMax' := (norm_nonneg _).trans
      (hu_le (τSeq 0) ⟨le_rfl, strictMono_lt_tendsto hmono hlim 0⟩)
    let C₁ : ℝ := 2 * uMax' * opNormMat Q * ‖qCom‖
    have hC₁_nonneg : 0 ≤ C₁ := by positivity [opNormMat_nonneg Q]
    have hσ_lim : Tendsto (fun k ↦ tauBar - τSeq k) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := tauBar)).sub hlim
    have hQσ_lim : Tendsto (fun k ↦ opNormMat Q * (tauBar - τSeq k)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hσ_lim.const_mul (opNormMat Q)
    have hC₁σ_lim : Tendsto (fun k ↦ C₁ * (tauBar - τSeq k)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hσ_lim.const_mul C₁
    obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp
      (hQσ_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp
      (hC₁σ_lim.eventually (Iio_mem_nhds hβ_pos))
    obtain ⟨k₀, hk₀_ge, hk₀_eq⟩ :=
      (Filter.frequently_atTop.mp (hJ_rec kTilde)) (max K₁ K₂)
    have hk₀_Tilde : JFun (τSeq k₀) = JTilde := hk₀_eq.trans hkTilde_eq
    have hk₀_K₁ : opNormMat Q * (tauBar - τSeq k₀) ≤ 1 / 2 :=
      hK₁ k₀ ((le_max_left K₁ K₂).trans hk₀_ge)
    have hk₀_K₂ : C₁ * (tauBar - τSeq k₀) < β :=
      hK₂ k₀ ((le_max_right K₁ K₂).trans hk₀_ge)
    let τ₀ : ℝ := τSeq k₀
    have hτ₀_Ico : τ₀ ∈ Ico (τSeq 0) tauBar :=
      ⟨hmono.monotone (Nat.zero_le k₀), strictMono_lt_tendsto hmono hlim k₀⟩
    have hint_τ₀ : IntervalIntegrable (fun ρ ↦ integrand (JFun ρ) ρ) volume τ₀ tauBar :=
      hint_piece hτ₀_Ico.1 hτ₀_Ico.2.le le_rfl
    let T : ℝ → ℝ := fun ρ ↦ ⟪qCom, integrand (JFun ρ) ρ⟫_ℝ
    have hT_int : ∀ {c b : ℝ}, τ₀ ≤ c → c ≤ b → b ≤ tauBar → IntervalIntegrable T volume c b :=
      fun hτc hcb hbd ↦
        let h := hint_piece (hτ₀_Ico.1.trans hτc) hcb hbd
        ⟨(innerSL ℝ qCom).integrable_comp h.1, (innerSL ℝ qCom).integrable_comp h.2⟩
    have hT_zero : ∫ ρ in τ₀..tauBar, T ρ = 0 := by
      have hcomm := (innerSL ℝ qCom).intervalIntegral_comp_comm hint_τ₀
      have hω_q : ⟪qCom, ω τ₀⟫_ℝ = 0 :=
        hqCom_ker (ω τ₀) fun i hi ↦ hω_ker τ₀ hτ₀_Ico i (by rwa [hk₀_Tilde])
      have h1 : (innerSL ℝ qCom) (∫ ρ in τ₀..tauBar, integrand (JFun ρ) ρ) = 0 := by
        have heq := congrArg (fun z ↦ ⟪qCom, z⟫_ℝ) (hω_eq τ₀ hτ₀_Ico)
        change ⟪qCom, ω τ₀⟫_ℝ = ⟪qCom, -∫ ρ in τ₀..tauBar, integrand (JFun ρ) ρ⟫_ℝ at heq
        rw [hω_q, inner_neg_right] at heq
        change ⟪qCom, ∫ ρ in τ₀..tauBar, integrand (JFun ρ) ρ⟫_ℝ = 0; linarith
      simpa [T] using hcomm.trans h1
    let β' : ℝ := β - C₁ * (tauBar - τ₀)
    have hβ'_pos : 0 < β' := sub_pos.mpr hk₀_K₂
    have hT_lower : ∀ ρ ∈ Ico τ₀ tauBar, u (JFun ρ) ≠ uCom → β' * s ρ ≤ T ρ := by
      intro ρ hρ hu_ne
      have hρ_Ico : ρ ∈ Ico (τSeq 0) tauBar := ⟨hτ₀_Ico.1.trans hρ.1, hρ.2⟩
      have hJ_bad : JFun ρ ∈ 𝓙Bad := Finset.mem_filter.mpr ⟨h𝓙_mem ρ hρ_Ico, hu_ne⟩
      have hβ_le : β ≤ ⟪qCom, u (JFun ρ)⟫_ℝ := by
        have hinf := Finset.inf'_le (fun J' ↦ ‖u J' - uCom‖ ^ 2) hJ_bad
        have h1 : β ≤ (1 / 2 : ℝ) * ‖u (JFun ρ) - uCom‖ ^ 2 := by dsimp [β]; gcongr
        exact h1.trans (hqCom_test (JFun ρ) (h𝓙_mem ρ hρ_Ico))
      have hsρ_pos : 0 < s ρ := hs_pos ρ hρ_Ico
      have h1 : β * s ρ ≤ ⟪qCom, s ρ • u (JFun ρ)⟫_ℝ := by
        rw [inner_smul_right, mul_comm β (s ρ)]
        exact mul_le_mul_of_nonneg_left hβ_le hsρ_pos.le
      have hQσ_ρ : opNormMat Q * (tauBar - ρ) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (by linarith [hρ.1]) (opNormMat_nonneg Q)).trans hk₀_K₁
      have hω_bd_ρ := hpart1 ρ hρ_Ico hQσ_ρ
      have hs_int_ρ : IntervalIntegrable s volume ρ tauBar := hs_int hρ_Ico.1 hρ.2.le le_rfl
      have hΛ_le_ρ : ∫ r in ρ..tauBar, s r ≤ (tauBar - τ₀) * s ρ := by
        have hm := intervalIntegral.integral_mono_on_of_le_Ioo hρ.2.le hs_int_ρ
          intervalIntegrable_const fun r hr ↦ hs_anti hρ_Ico ⟨hρ_Ico.1.trans hr.1.le, hr.2⟩ hr.1.le
        rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        exact hm.trans (mul_le_mul_of_nonneg_right (by linarith [hρ.1]) hsρ_pos.le)
      have h2_abs : |⟪qCom, (compressedHessian Q A (JFun ρ)).toEuclideanLin (ω ρ)⟫_ℝ| ≤
          C₁ * (tauBar - τ₀) * s ρ := by
        calc |⟪qCom, (compressedHessian Q A (JFun ρ)).toEuclideanLin (ω ρ)⟫_ℝ|
            ≤ ‖qCom‖ * ‖(compressedHessian Q A (JFun ρ)).toEuclideanLin (ω ρ)‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ‖qCom‖ * (opNormMat Q * ‖ω ρ‖) :=
              mul_le_mul_of_nonneg_left (norm_compressedHessian_apply_le Q A _ _) (norm_nonneg _)
          _ ≤ ‖qCom‖ * (opNormMat Q * (2 * uMax' * (∫ r in ρ..tauBar, s r))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hω_bd_ρ (opNormMat_nonneg Q))
                (norm_nonneg _)
          _ ≤ ‖qCom‖ * (opNormMat Q * (2 * uMax' * ((tauBar - τ₀) * s ρ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hΛ_le_ρ (by positivity)) (opNormMat_nonneg Q))
                (norm_nonneg _)
          _ = C₁ * (tauBar - τ₀) * s ρ := by dsimp [C₁]; ring
      have hT_eq : T ρ = ⟪qCom, s ρ • u (JFun ρ)⟫_ℝ -
          ⟪qCom, (compressedHessian Q A (JFun ρ)).toEuclideanLin (ω ρ)⟫_ℝ := by
        dsimp [T, integrand]; rw [inner_sub_right]
      linarith [(abs_le.mp h2_abs).2, show β' * s ρ = β * s ρ - C₁ * (tauBar - τ₀) * s ρ by
        dsimp [β']; ring]
    have hT_nonneg : ∀ ρ ∈ Ico τ₀ tauBar, 0 ≤ T ρ := fun ρ hρ ↦ by
      by_cases hu_eq : u (JFun ρ) = uCom
      · have h1 : ⟪qCom, s ρ • u (JFun ρ)⟫_ℝ = 0 := by
          rw [inner_smul_right, hu_eq]; dsimp [qCom]; rw [inner_sub_left]
          have hnorm : ⟪h, uCom⟫_ℝ = ‖uCom‖ ^ 2 := by
            have h' : ⟪uCom, h⟫_ℝ = ⟪(nullProj A JTilde).toEuclideanLin uCom, h⟫_ℝ := by
              rw [nullProj_comp_nullProj]
            rw [real_inner_comm, h', inner_nullProj_apply_self, real_inner_self_eq_norm_sq]
          rw [hnorm, real_inner_self_eq_norm_sq, sub_self, mul_zero]
        have h2 := hqCom_ann (JFun ρ) hu_eq (ω ρ)
        dsimp [T, integrand]; rw [inner_sub_right, h1, h2, sub_zero]
      · exact (mul_pos hβ'_pos (hs_pos ρ ⟨hτ₀_Ico.1.trans hρ.1, hρ.2⟩)).le.trans
          (hT_lower ρ hρ hu_eq)
    obtain ⟨m₀, hm₀_ge, hm₀_eq⟩ := (Filter.frequently_atTop.mp (hJ_rec kBad)) k₀
    have hm₀_Bad : JFun (τSeq m₀) = JBad := hm₀_eq.trans hkBad_eq
    have hle_m₀ : τ₀ ≤ τSeq m₀ := hmono.monotone hm₀_ge
    have hlt_m₀1 : τSeq m₀ < τSeq (m₀ + 1) := hmono (Nat.lt_succ_self m₀)
    have hlt_bar : τSeq (m₀ + 1) < tauBar := strictMono_lt_tendsto hmono hlim (m₀ + 1)
    have hpos_piece : 0 < ∫ ρ in τSeq m₀..τSeq (m₀ + 1), T ρ := by
      have hs_m1 : 0 < β' * s (τSeq (m₀ + 1)) :=
        mul_pos hβ'_pos (hs_pos (τSeq (m₀ + 1)) ⟨hmono.monotone (Nat.zero_le _), hlt_bar⟩)
      have hlow : ∫ _ in τSeq m₀..τSeq (m₀ + 1), (β' * s (τSeq (m₀ + 1))) ≤
          ∫ ρ in τSeq m₀..τSeq (m₀ + 1), T ρ := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hlt_m₀1.le intervalIntegrable_const
          (hT_int hle_m₀ hlt_m₀1.le hlt_bar.le) fun ρ hρ ↦ ?_
        have hρ_piece : ρ ∈ Ico (τSeq m₀) (τSeq (m₀ + 1)) := ⟨hρ.1.le, hρ.2⟩
        have hJ_ρ : JFun ρ = JBad := (hJ_piece m₀ ρ hρ_piece).trans hm₀_Bad
        have hs_le : s (τSeq (m₀ + 1)) ≤ s ρ := hs_anti
          ⟨hτ₀_Ico.1.trans (hle_m₀.trans hρ.1.le), hρ.2.trans hlt_bar⟩
          ⟨hmono.monotone (Nat.zero_le _), hlt_bar⟩ hρ.2.le
        have h1 : β' * s (τSeq (m₀ + 1)) ≤ β' * s ρ :=
          mul_le_mul_of_nonneg_left hs_le hβ'_pos.le
        exact h1.trans (hT_lower ρ ⟨hle_m₀.trans hρ.1.le, hρ.2.trans hlt_bar⟩
          (by rw [hJ_ρ]; exact hJBad_ne))
      have hconst_pos : 0 < ∫ _ in τSeq m₀..τSeq (m₀ + 1), (β' * s (τSeq (m₀ + 1))) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        exact mul_pos (sub_pos.mpr hlt_m₀1) hs_m1
      exact hconst_pos.trans_le hlow
    have hnonneg_1 : 0 ≤ ∫ ρ in τ₀..τSeq m₀, T ρ :=
      intervalIntegral.integral_nonneg hle_m₀ fun ρ hρ ↦
        hT_nonneg ρ ⟨hρ.1, hρ.2.trans_lt (hlt_m₀1.trans hlt_bar)⟩
    have hnonneg_3 : 0 ≤ ∫ ρ in τSeq (m₀ + 1)..tauBar, T ρ := by
      have h0 := intervalIntegral.integral_mono_on_of_le_Ioo hlt_bar.le
        (intervalIntegrable_const (c := (0 : ℝ)))
        (hT_int (hle_m₀.trans hlt_m₀1.le) hlt_bar.le le_rfl) fun ρ hρ ↦
          hT_nonneg ρ ⟨hle_m₀.trans (hlt_m₀1.le.trans hρ.1.le), hρ.2⟩
      simpa using h0
    have hadj1 := intervalIntegral.integral_add_adjacent_intervals
      (hT_int le_rfl hle_m₀ (hlt_m₀1.trans hlt_bar).le)
      (hT_int hle_m₀ hlt_m₀1.le hlt_bar.le)
    have hadj2 := intervalIntegral.integral_add_adjacent_intervals
      (hT_int le_rfl (hle_m₀.trans hlt_m₀1.le) hlt_bar.le)
      (hT_int (hle_m₀.trans hlt_m₀1.le) hlt_bar.le le_rfl)
    linarith
  refine ⟨hpart1, uCom, fun τ hτ ↦ hall_eq (JFun τ) (h𝓙_mem τ hτ), fun τ hτ i hi ↦ ?_⟩
  rw [← hall_eq (JFun τ) (h𝓙_mem τ hτ)]; exact mulVec_nullProj_apply_of_mem hi

/-- Alignment hierarchy for a
continuous bounded deviation `ζ` on pieces accumulating at `tauBar`. -/
theorem lem_alignment_shared (hQ : Q.PosSemidef)
    {τSeq : ℕ → ℝ} {tauBar : ℝ} (hmono : StrictMono τSeq)
    (hlim : Tendsto τSeq atTop (𝓝 tauBar)) {JFun : ℝ → Finset (Fin m)}
    (hJ_piece : ∀ k, ∀ ρ ∈ Ico (τSeq k) (τSeq (k + 1)), JFun ρ = JFun (τSeq k))
    (hJ_rec : ∀ k₀ : ℕ, ∃ᶠ k in atTop, JFun (τSeq k) = JFun (τSeq k₀))
    {vBar : EuclideanSpace ℝ (Fin n)}
    (hvBar_ker : ∀ τ ∈ Ico (τSeq 0) tauBar, ∀ i ∈ JFun τ, (A *ᵥ vBar.ofLp) i = 0)
    {ζ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hζ_bdd : ∃ M : ℝ, ∀ τ ∈ Ico (τSeq 0) tauBar, ‖ζ τ‖ ≤ M)
    (hζ_meas : AEStronglyMeasurable ζ (volume.restrict (Ico (τSeq 0) tauBar)))
    (hζ_eq : ∀ τ ∈ Ico (τSeq 0) tauBar,
      ζ τ = -∫ ρ in τ..tauBar,
        (tauBar - ρ) • (nullProj A (JFun ρ)).toEuclideanLin (Q.toEuclideanLin vBar) -
          (compressedHessian Q A (JFun ρ)).toEuclideanLin (ζ ρ))
    (hζ_ker : ∀ τ ∈ Ico (τSeq 0) tauBar, ∀ i ∈ JFun τ, (A *ᵥ (ζ τ).ofLp) i = 0) :
    ∃ uSeq : ℕ → EuclideanSpace ℝ (Fin n), uSeq 0 = vBar ∧
      (∀ τ ∈ Ico (τSeq 0) tauBar, ∀ j : ℕ,
        (compressedHessian Q A (JFun τ)).toEuclideanLin (uSeq j) = uSeq (j + 1) ∧
        ∀ i ∈ JFun τ, (A *ᵥ (uSeq (j + 1)).ofLp) i = 0) ∧
      ∀ r : ℕ, ∀ τ ∈ Ico (τSeq 0) tauBar, opNormMat Q * (tauBar - τ) ≤ 1 / 2 →
        ‖ζ τ + ∑ j ∈ Finset.range r,
            ((tauBar - τ) ^ (j + 2) / ((j + 2).factorial : ℝ)) • uSeq (j + 1)‖ ≤
          2 * ‖uSeq (r + 1)‖ * ((tauBar - τ) ^ (r + 2) / ((r + 2).factorial : ℝ)) := by
  let uSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦
    ((compressedHessian Q A (JFun (τSeq 0))).toEuclideanLin)^[j] vBar
  let ω : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun r τ ↦
    ζ τ + ∑ j ∈ Finset.range r,
      ((tauBar - τ) ^ (j + 2) / ((j + 2).factorial : ℝ)) • uSeq (j + 1)
  have hω_step : ∀ r τ,
      ω (r + 1) τ = ω r τ + ((tauBar - τ) ^ (r + 2) / ((r + 2).factorial : ℝ)) • uSeq (r + 1) :=
    fun r τ ↦ by dsimp [ω]; rw [Finset.sum_range_succ, ← add_assoc]
  have hσ_pos : ∀ r : ℕ, ∀ τ ∈ Ico (τSeq 0) tauBar,
      0 < (tauBar - τ) ^ (r + 1) / ((r + 1).factorial : ℝ) := fun r τ hτ ↦
    div_pos (pow_pos (sub_pos.mpr hτ.2) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hσ_anti : ∀ r : ℕ, AntitoneOn
      (fun τ ↦ (tauBar - τ) ^ (r + 1) / ((r + 1).factorial : ℝ)) (Ico (τSeq 0) tauBar) :=
    fun r x hx y hy hxy ↦ div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr hy.2.le) (by linarith) _)
      (Nat.cast_nonneg _)
  have hτ0_Ico : τSeq 0 ∈ Ico (τSeq 0) tauBar := ⟨le_rfl, strictMono_lt_tendsto hmono hlim 0⟩
  have hinv_P : ∀ r : ℕ,
      (∀ τ ∈ Ico (τSeq 0) tauBar, ∀ i ∈ JFun τ, (A *ᵥ (uSeq r).ofLp) i = 0) ∧
      (∃ M : ℝ, ∀ τ ∈ Ico (τSeq 0) tauBar, ‖ω r τ‖ ≤ M) ∧
      AEStronglyMeasurable (ω r) (volume.restrict (Ico (τSeq 0) tauBar)) ∧
      (∀ τ ∈ Ico (τSeq 0) tauBar, ∀ i ∈ JFun τ, (A *ᵥ (ω r τ).ofLp) i = 0) ∧
      (∀ τ ∈ Ico (τSeq 0) tauBar, ω r τ = -∫ ρ in τ..tauBar,
        ((tauBar - ρ) ^ (r + 1) / ((r + 1).factorial : ℝ)) •
            (nullProj A (JFun ρ)).toEuclideanLin (Q.toEuclideanLin (uSeq r)) -
          (compressedHessian Q A (JFun ρ)).toEuclideanLin (ω r ρ)) := by
    intro r; induction r with
    | zero =>
      have hω0 : ω 0 = ζ := funext fun _ ↦ by simp [ω]
      refine ⟨hvBar_ker, hω0 ▸ hζ_bdd, hω0 ▸ hζ_meas, fun τ hτ ↦ by rw [hω0]; exact hζ_ker τ hτ,
        fun τ hτ ↦ ?_⟩
      simpa [ω, uSeq] using hζ_eq τ hτ
    | succ r ih =>
      obtain ⟨hu_ker, hM, hω_meas, hω_ker, hω_eq⟩ := ih
      obtain ⟨_, uCom, hu_eq, huCom_ker⟩ := lem_driven_shared hQ hmono hlim hJ_piece hJ_rec
        (hσ_pos r) (hσ_anti r) (Q.toEuclideanLin (uSeq r)) hM hω_meas hω_eq hω_ker
      have huCom_eq : uCom = uSeq (r + 1) := by
        have h0 := hu_eq (τSeq 0) hτ0_Ico
        dsimp only at h0
        rw [← compressedHessian_apply_of_mem_ker (hu_ker (τSeq 0) hτ0_Ico)] at h0
        simpa [uSeq, Function.iterate_succ_apply'] using h0.symm
      subst huCom_eq
      obtain ⟨Mr, hMr⟩ := hM
      have hterm_cont : Continuous fun τ : ℝ ↦
          ((tauBar - τ) ^ (r + 2) / ((r + 2).factorial : ℝ)) • uSeq (r + 1) := by
        fun_prop
      have hM_succ : ∃ M : ℝ, ∀ τ ∈ Ico (τSeq 0) tauBar, ‖ω (r + 1) τ‖ ≤ M := by
        let B : ℝ := (tauBar - τSeq 0) ^ (r + 2) / ((r + 2).factorial : ℝ) * ‖uSeq (r + 1)‖
        refine ⟨Mr + B, fun τ hτ ↦ ?_⟩
        rw [hω_step]
        have hle1 : (tauBar - τ) ^ (r + 2) / ((r + 2).factorial : ℝ) ≤
            (tauBar - τSeq 0) ^ (r + 2) / ((r + 2).factorial : ℝ) :=
          hσ_anti (r + 1) hτ0_Ico hτ hτ.1
        have h0 : 0 ≤ (tauBar - τ) ^ (r + 2) / ((r + 2).factorial : ℝ) :=
          (hσ_pos (r + 1) τ hτ).le
        have hbd : ‖((tauBar - τ) ^ (r + 2) / ((r + 2).factorial : ℝ)) • uSeq (r + 1)‖ ≤ B := by
          rw [norm_smul, Real.norm_of_nonneg h0]
          exact mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
        exact (norm_add_le _ _).trans (add_le_add (hMr τ hτ) hbd)
      have hω_succ_meas :
          AEStronglyMeasurable (ω (r + 1)) (volume.restrict (Ico (τSeq 0) tauBar)) := by
        have heq : ω (r + 1) = fun τ ↦
            ω r τ + ((tauBar - τ) ^ (r + 2) / ((r + 2).factorial : ℝ)) • uSeq (r + 1) :=
          funext (hω_step r)
        rw [heq]; exact hω_meas.add hterm_cont.aestronglyMeasurable
      have hω_succ_ker : ∀ τ ∈ Ico (τSeq 0) tauBar, ∀ i ∈ JFun τ,
          (A *ᵥ (ω (r + 1) τ).ofLp) i = 0 := fun τ hτ i hi ↦ by
        rw [hω_step, WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, hω_ker τ hτ i hi,
          huCom_ker τ hτ i hi, mul_zero, add_zero]
      refine ⟨huCom_ker, hM_succ, hω_succ_meas, hω_succ_ker, fun τ hτ ↦ ?_⟩
      have h_eq1 : ∀ ρ ∈ Ico (τSeq 0) tauBar,
          ((tauBar - ρ) ^ (r + 1) / ((r + 1).factorial : ℝ)) •
              (nullProj A (JFun ρ)).toEuclideanLin (Q.toEuclideanLin (uSeq r)) -
            (compressedHessian Q A (JFun ρ)).toEuclideanLin (ω r ρ) =
          ((tauBar - ρ) ^ (r + 1) / ((r + 1).factorial : ℝ)) • uSeq (r + 1) -
            (compressedHessian Q A (JFun ρ)).toEuclideanLin (ω r ρ) := fun ρ hρ ↦ by
        have hρ_eq := hu_eq ρ hρ
        dsimp only at hρ_eq
        rw [hρ_eq]
      let gOld : Finset (Fin m) → ℝ → EuclideanSpace ℝ (Fin n) := fun J' ρ ↦
        ((tauBar - ρ) ^ (r + 1) / ((r + 1).factorial : ℝ)) •
            (nullProj A J').toEuclideanLin (Q.toEuclideanLin (uSeq r)) -
          (compressedHessian Q A J').toEuclideanLin (ω r ρ)
      have hint_old : IntervalIntegrable (fun ρ ↦ gOld (JFun ρ) ρ) volume τ tauBar := by
        refine intervalIntegrable_piecewise_Ico hmono hlim hτ.1 hτ.2.le le_rfl hJ_piece
          (g := gOld) (fun J' ↦ ?_) (fun J' ↦ ?_)
        · refine ⟨((tauBar - τSeq 0) ^ (r + 1) / ((r + 1).factorial : ℝ)) *
              ‖Q.toEuclideanLin (uSeq r)‖ + opNormMat Q * max Mr 0, fun ρ hρ ↦ ?_⟩
          have h1 : ‖((tauBar - ρ) ^ (r + 1) / ((r + 1).factorial : ℝ)) •
                (nullProj A J').toEuclideanLin (Q.toEuclideanLin (uSeq r))‖ ≤
              ((tauBar - τSeq 0) ^ (r + 1) / ((r + 1).factorial : ℝ)) *
                ‖Q.toEuclideanLin (uSeq r)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (hσ_pos r ρ hρ).le]
            exact mul_le_mul (hσ_anti r hτ0_Ico hρ hρ.1) (norm_nullProj_apply_le A J' _)
              (norm_nonneg _) (hσ_pos r (τSeq 0) hτ0_Ico).le
          have h2 : ‖(compressedHessian Q A J').toEuclideanLin (ω r ρ)‖ ≤ opNormMat Q * max Mr 0 :=
            (norm_compressedHessian_apply_le Q A J' _).trans
              (mul_le_mul_of_nonneg_left ((hMr ρ hρ).trans (le_max_left _ _)) (opNormMat_nonneg Q))
          exact (norm_sub_le _ _).trans (add_le_add h1 h2)
        · have h1 : AEStronglyMeasurable (fun ρ ↦
              ((tauBar - ρ) ^ (r + 1) / ((r + 1).factorial : ℝ)) •
                (nullProj A J').toEuclideanLin (Q.toEuclideanLin (uSeq r)))
              (volume.restrict (Ico (τSeq 0) tauBar)) := by fun_prop
          have h2 : AEStronglyMeasurable (fun ρ ↦ (compressedHessian Q A J').toEuclideanLin (ω r ρ))
              (volume.restrict (Ico (τSeq 0) tauBar)) :=
            ((compressedHessian Q A J').toEuclideanLin.toContinuousLinearMap.continuous
              ).comp_aestronglyMeasurable hω_meas
          exact h1.sub h2
      have hint_term : IntervalIntegrable
          (fun ρ ↦ ((tauBar - ρ) ^ (r + 1) / ((r + 1).factorial : ℝ)) • uSeq (r + 1))
          volume τ tauBar := Continuous.intervalIntegrable (by fun_prop) _ _
      have hterm_int_eq : ((tauBar - τ) ^ (r + 2) / ((r + 2).factorial : ℝ)) • uSeq (r + 1) =
          ∫ ρ in τ..tauBar,
            ((tauBar - ρ) ^ (r + 1) / ((r + 1).factorial : ℝ)) • uSeq (r + 1) := by
        rw [intervalIntegral.integral_smul_const, intervalIntegral_pow_sub_factorial]
      rw [hω_step, hω_eq τ hτ, hterm_int_eq, ← sub_eq_neg_add,
        ← intervalIntegral.integral_sub hint_term hint_old, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hτ.2.le]
      have hsing : volume ({tauBar} : Set ℝ) = 0 := Real.volume_singleton
      filter_upwards [compl_mem_ae_iff.mpr hsing] with ρ hρ hmem
      have hρ_lt : ρ < tauBar := lt_of_le_of_ne hmem.2 (Set.mem_compl_singleton_iff.mp hρ)
      have hρ_Ico : ρ ∈ Ico (τSeq 0) tauBar := ⟨hτ.1.trans hmem.1.le, hρ_lt⟩
      dsimp only [gOld]
      rw [h_eq1 ρ hρ_Ico, sub_sub_cancel, neg_sub]
      have hr_eq : ω r ρ = ω (r + 1) ρ -
          ((tauBar - ρ) ^ (r + 2) / ((r + 2).factorial : ℝ)) • uSeq (r + 1) := by
        rw [hω_step]; abel
      have hS_step : (compressedHessian Q A (JFun ρ)).toEuclideanLin (uSeq (r + 1)) =
          (nullProj A (JFun ρ)).toEuclideanLin (Q.toEuclideanLin (uSeq (r + 1))) :=
        compressedHessian_apply_of_mem_ker (huCom_ker ρ hρ_Ico)
      rw [hr_eq, map_sub, map_smul, hS_step]
  have halign : ∀ r : ℕ,
      (∀ τ ∈ Ico (τSeq 0) tauBar,
        (compressedHessian Q A (JFun τ)).toEuclideanLin (uSeq r) = uSeq (r + 1) ∧
        ∀ i ∈ JFun τ, (A *ᵥ (uSeq (r + 1)).ofLp) i = 0) ∧
      (∀ τ ∈ Ico (τSeq 0) tauBar, opNormMat Q * (tauBar - τ) ≤ 1 / 2 →
        ‖ω r τ‖ ≤ 2 * ‖uSeq (r + 1)‖ * ((tauBar - τ) ^ (r + 2) / ((r + 2).factorial : ℝ))) := by
    intro r
    obtain ⟨hu_ker, hM, hω_meas, hω_ker, hω_eq⟩ := hinv_P r
    obtain ⟨hbd, uCom, hu_eq, huCom_ker⟩ := lem_driven_shared hQ hmono hlim hJ_piece hJ_rec
      (hσ_pos r) (hσ_anti r) (Q.toEuclideanLin (uSeq r)) hM hω_meas hω_eq hω_ker
    have huCom_eq : uCom = uSeq (r + 1) := by
      have h0 := hu_eq (τSeq 0) hτ0_Ico
      dsimp only at h0
      rw [← compressedHessian_apply_of_mem_ker (hu_ker (τSeq 0) hτ0_Ico)] at h0
      simpa [uSeq, Function.iterate_succ_apply'] using h0.symm
    subst huCom_eq
    refine ⟨fun τ hτ ↦ ?_, fun τ hτ hQσ ↦ ?_⟩
    · rw [compressedHessian_apply_of_mem_ker (hu_ker τ hτ)]; exact ⟨hu_eq τ hτ, huCom_ker τ hτ⟩
    · have huMax_eq : (sSup (Set.range fun k : ℕ ↦
          ‖(nullProj A (JFun (τSeq k))).toEuclideanLin (Q.toEuclideanLin (uSeq r))‖)) =
          ‖uSeq (r + 1)‖ := by
        have hbd_range : BddAbove (Set.range fun k : ℕ ↦
            ‖(nullProj A (JFun (τSeq k))).toEuclideanLin (Q.toEuclideanLin (uSeq r))‖) :=
          ⟨‖Q.toEuclideanLin (uSeq r)‖, by rintro _ ⟨k, rfl⟩; exact norm_nullProj_apply_le A _ _⟩
        refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (le_csSup hbd_range ⟨0, ?_⟩)
        · rintro _ ⟨k, rfl⟩
          have hk := hu_eq (τSeq k)
            ⟨hmono.monotone (Nat.zero_le _), strictMono_lt_tendsto hmono hlim k⟩
          dsimp only at hk; dsimp only; rw [hk]
        · have h0 := hu_eq (τSeq 0) hτ0_Ico
          dsimp only at h0; dsimp only; rw [h0]
      have h1 := hbd τ hτ hQσ
      dsimp only at h1
      rwa [huMax_eq, intervalIntegral_pow_sub_factorial] at h1
  exact ⟨uSeq, rfl, fun τ hτ j ↦ (halign j).1 τ hτ, fun r τ hτ hQσ ↦ (halign r).2 τ hτ hQσ⟩

/-- Eventual sign dichotomy: in the setting of `lem_alignment_shared`,
every direction `a` admits a time `τ_a ∈ [τSeq 0, tauBar)` on `[τ_a, tauBar)` where `⟪a, ζ ·⟫`
either vanishes identically or has no zeros. -/
theorem lem_sign_shared (hQ : Q.PosSemidef)
    {τSeq : ℕ → ℝ} {tauBar : ℝ} (hmono : StrictMono τSeq)
    (hlim : Tendsto τSeq atTop (𝓝 tauBar)) {JFun : ℝ → Finset (Fin m)}
    (hJ_piece : ∀ k, ∀ ρ ∈ Ico (τSeq k) (τSeq (k + 1)), JFun ρ = JFun (τSeq k))
    (hJ_rec : ∀ k₀ : ℕ, ∃ᶠ k in atTop, JFun (τSeq k) = JFun (τSeq k₀))
    {vBar : EuclideanSpace ℝ (Fin n)}
    (hvBar_ker : ∀ τ ∈ Ico (τSeq 0) tauBar, ∀ i ∈ JFun τ, (A *ᵥ vBar.ofLp) i = 0)
    {ζ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hζ_bdd : ∃ M : ℝ, ∀ τ ∈ Ico (τSeq 0) tauBar, ‖ζ τ‖ ≤ M)
    (hζ_meas : AEStronglyMeasurable ζ (volume.restrict (Ico (τSeq 0) tauBar)))
    (hζ_eq : ∀ τ ∈ Ico (τSeq 0) tauBar,
      ζ τ = -∫ ρ in τ..tauBar,
        (tauBar - ρ) • (nullProj A (JFun ρ)).toEuclideanLin (Q.toEuclideanLin vBar) -
          (compressedHessian Q A (JFun ρ)).toEuclideanLin (ζ ρ))
    (hζ_ker : ∀ τ ∈ Ico (τSeq 0) tauBar, ∀ i ∈ JFun τ, (A *ᵥ (ζ τ).ofLp) i = 0)
    (a : EuclideanSpace ℝ (Fin n)) :
    ∃ τ_a ∈ Ico (τSeq 0) tauBar,
      (∀ τ ∈ Ico τ_a tauBar, ⟪a, ζ τ⟫_ℝ = 0) ∨ (∀ τ ∈ Ico τ_a tauBar, ⟪a, ζ τ⟫_ℝ ≠ 0) := by
  classical
  obtain ⟨uSeq, hu0, hu_step, hbd⟩ := lem_alignment_shared hQ hmono hlim hJ_piece hJ_rec
    hvBar_ker hζ_bdd hζ_meas hζ_eq hζ_ker
  have hτ0_lt : τSeq 0 < tauBar := strictMono_lt_tendsto hmono hlim 0
  have hu_norm_le : ∀ j : ℕ, ‖uSeq j‖ ≤ (opNormMat Q) ^ j * ‖vBar‖ := fun j ↦ by
    induction j with
    | zero => simp [hu0]
    | succ j ih =>
      rw [← (hu_step (τSeq 0) ⟨le_rfl, hτ0_lt⟩ j).1, pow_succ']
      exact (norm_compressedHessian_apply_le Q A _ _).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih (opNormMat_nonneg Q))
  let τ' : ℝ := max (τSeq 0) (tauBar - 1 / (2 * (opNormMat Q + 1)))
  have hτ'_Ico : τ' ∈ Ico (τSeq 0) tauBar :=
    ⟨le_max_left _ _, max_lt hτ0_lt (sub_lt_self _ (by positivity [opNormMat_nonneg Q]))⟩
  have hQσ' : ∀ τ ∈ Ico τ' tauBar, opNormMat Q * (tauBar - τ) ≤ 1 / 2 := fun τ hτ ↦ by
    have hσ_le : tauBar - τ ≤ 1 / (2 * (opNormMat Q + 1)) := by
      have h1 : tauBar - 1 / (2 * (opNormMat Q + 1)) ≤ τ := (le_max_right _ _).trans hτ.1
      linarith
    have hpos : 0 < opNormMat Q + 1 := by linarith [opNormMat_nonneg Q]
    calc opNormMat Q * (tauBar - τ)
        ≤ opNormMat Q * (1 / (2 * (opNormMat Q + 1))) :=
          mul_le_mul_of_nonneg_left hσ_le (opNormMat_nonneg Q)
      _ = (opNormMat Q / (opNormMat Q + 1)) * (1 / 2) := by field_simp [hpos.ne']
      _ ≤ 1 * (1 / 2) := mul_le_mul_of_nonneg_right
          ((div_le_one hpos).mpr (by linarith)) (by norm_num)
      _ = 1 / 2 := one_mul _
  by_cases hall_zero : ∀ j : ℕ, ⟪a, uSeq (j + 1)⟫_ℝ = 0
  · refine ⟨τ', hτ'_Ico, Or.inl fun τ hτ ↦ ?_⟩
    have hτ_Ico : τ ∈ Ico (τSeq 0) tauBar := ⟨hτ'_Ico.1.trans hτ.1, hτ.2⟩
    have hbd_r : ∀ r : ℕ, |⟪a, ζ τ⟫_ℝ| ≤
        2 * ‖a‖ * ‖vBar‖ * (tauBar - τ) * (1 / 2 : ℝ) ^ (r + 1) := fun r ↦ by
      have hω_inner : ⟪a, ζ τ + ∑ j ∈ Finset.range r,
          ((tauBar - τ) ^ (j + 2) / ((j + 2).factorial : ℝ)) • uSeq (j + 1)⟫_ℝ =
          ⟪a, ζ τ⟫_ℝ := by
        rw [inner_add_right, inner_sum]; simp [inner_smul_right, hall_zero]
      have h1 : |⟪a, ζ τ⟫_ℝ| ≤ ‖a‖ * ‖ζ τ + ∑ j ∈ Finset.range r,
          ((tauBar - τ) ^ (j + 2) / ((j + 2).factorial : ℝ)) • uSeq (j + 1)‖ := by
        rw [← hω_inner]; exact abs_real_inner_le_norm _ _
      have h2 := hbd r τ hτ_Ico (hQσ' τ hτ)
      have h3 := hu_norm_le (r + 1)
      have hfac1 : (1 : ℝ) ≤ ((r + 2).factorial : ℝ) :=
        Nat.one_le_cast.mpr (Nat.factorial_pos _)
      have hσ0 : 0 ≤ tauBar - τ := (sub_pos.mpr hτ.2).le
      have hpow_div : (tauBar - τ) ^ (r + 2) / ((r + 2).factorial : ℝ) ≤
          (tauBar - τ) ^ (r + 2) := div_le_self (pow_nonneg hσ0 _) hfac1
      have hQσ_pow : (opNormMat Q * (tauBar - τ)) ^ (r + 1) ≤ (1 / 2 : ℝ) ^ (r + 1) :=
        pow_le_pow_left₀ (mul_nonneg (opNormMat_nonneg Q) hσ0) (hQσ' τ hτ) _
      calc |⟪a, ζ τ⟫_ℝ|
          ≤ ‖a‖ * (2 * ‖uSeq (r + 1)‖ * ((tauBar - τ) ^ (r + 2) / ((r + 2).factorial : ℝ))) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg a))
        _ ≤ ‖a‖ * (2 * ((opNormMat Q) ^ (r + 1) * ‖vBar‖) * (tauBar - τ) ^ (r + 2)) := by
            have h0 : 0 ≤ 2 * ((opNormMat Q) ^ (r + 1) * ‖vBar‖) := by
              positivity [opNormMat_nonneg Q]
            refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left h3 zero_le_two)
              hpow_div (by positivity) h0) (norm_nonneg a)
        _ = 2 * ‖a‖ * ‖vBar‖ * (tauBar - τ) * (opNormMat Q * (tauBar - τ)) ^ (r + 1) := by
            rw [mul_pow, show r + 2 = 1 + (r + 1) by omega, pow_add, pow_one]; ring
        _ ≤ 2 * ‖a‖ * ‖vBar‖ * (tauBar - τ) * (1 / 2 : ℝ) ^ (r + 1) := by gcongr
    have hlim0 : Tendsto (fun r : ℕ ↦ 2 * ‖a‖ * ‖vBar‖ * (tauBar - τ) * (1 / 2 : ℝ) ^ (r + 1))
        atTop (𝓝 0) := by
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
      simpa using ((ht.comp (tendsto_add_atTop_nat 1)).const_mul
        (2 * ‖a‖ * ‖vBar‖ * (tauBar - τ)))
    exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto hlim0 (Eventually.of_forall hbd_r))
      (abs_nonneg _))
  · push Not at hall_zero
    let r₀ := Nat.find hall_zero
    have hr₀_lt : ∀ j < r₀, ⟪a, uSeq (j + 1)⟫_ℝ = 0 := fun j hj ↦
      not_ne_iff.mp (Nat.find_min hall_zero hj)
    have hα_pos : 0 < |⟪a, uSeq (r₀ + 1)⟫_ℝ| := abs_pos.mpr (Nat.find_spec hall_zero)
    let denom : ℝ := 4 * (‖a‖ * ‖uSeq (r₀ + 2)‖ + 1)
    have hdenom_pos : 0 < denom := by positivity
    let τ_a : ℝ := max τ' (tauBar - |⟪a, uSeq (r₀ + 1)⟫_ℝ| / denom)
    have hτ_a_Ico : τ_a ∈ Ico (τSeq 0) tauBar :=
      ⟨hτ'_Ico.1.trans (le_max_left _ _), max_lt hτ'_Ico.2 (sub_lt_self _ (div_pos hα_pos
        hdenom_pos))⟩
    refine ⟨τ_a, hτ_a_Ico, Or.inr fun τ hτ ↦ ?_⟩
    have hτ_Ico : τ ∈ Ico (τSeq 0) tauBar := ⟨hτ_a_Ico.1.trans hτ.1, hτ.2⟩
    have hτ'_le : τ ∈ Ico τ' tauBar := ⟨(le_max_left _ _).trans hτ.1, hτ.2⟩
    have hσ_pos_τ : 0 < tauBar - τ := sub_pos.mpr hτ.2
    let ωr : EuclideanSpace ℝ (Fin n) := ζ τ + ∑ j ∈ Finset.range (r₀ + 1),
      ((tauBar - τ) ^ (j + 2) / ((j + 2).factorial : ℝ)) • uSeq (j + 1)
    have hω_inner : ⟪a, ωr⟫_ℝ = ⟪a, ζ τ⟫_ℝ +
        ((tauBar - τ) ^ (r₀ + 2) / ((r₀ + 2).factorial : ℝ)) * ⟪a, uSeq (r₀ + 1)⟫_ℝ := by
      dsimp [ωr]
      rw [inner_add_right, inner_sum, Finset.sum_range_succ, Finset.sum_eq_zero fun j hj ↦ by
        rw [inner_smul_right, hr₀_lt j (Finset.mem_range.mp hj), mul_zero], zero_add,
        inner_smul_right]
    have hω_bd : |⟪a, ωr⟫_ℝ| ≤ 2 * ‖a‖ * ‖uSeq (r₀ + 2)‖ * (tauBar - τ) *
        ((tauBar - τ) ^ (r₀ + 2) / ((r₀ + 2).factorial : ℝ)) := by
      have h2 := hbd (r₀ + 1) τ hτ_Ico (hQσ' τ hτ'_le)
      have hfac : (((r₀ + 2).factorial : ℝ)) ≤ ((r₀ + 3).factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ _))
      have hdiv : (tauBar - τ) ^ (r₀ + 3) / ((r₀ + 3).factorial : ℝ) ≤
          (tauBar - τ) * ((tauBar - τ) ^ (r₀ + 2) / ((r₀ + 2).factorial : ℝ)) := by
        rw [show r₀ + 3 = (r₀ + 2) + 1 by omega, pow_succ', mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (pow_nonneg hσ_pos_τ.le _)
            (Nat.cast_pos.mpr (Nat.factorial_pos _)) hfac) hσ_pos_τ.le
      calc |⟪a, ωr⟫_ℝ| ≤ ‖a‖ * ‖ωr‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖a‖ * (2 * ‖uSeq (r₀ + 2)‖ *
              ((tauBar - τ) ^ (r₀ + 3) / ((r₀ + 3).factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left h2 (norm_nonneg a)
        _ ≤ ‖a‖ * (2 * ‖uSeq (r₀ + 2)‖ *
              ((tauBar - τ) * ((tauBar - τ) ^ (r₀ + 2) / ((r₀ + 2).factorial : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv (by positivity))
              (norm_nonneg a)
        _ = 2 * ‖a‖ * ‖uSeq (r₀ + 2)‖ * (tauBar - τ) *
              ((tauBar - τ) ^ (r₀ + 2) / ((r₀ + 2).factorial : ℝ)) := by ring
    have hcoeff_pos : 0 < (tauBar - τ) ^ (r₀ + 2) / ((r₀ + 2).factorial : ℝ) :=
      div_pos (pow_pos hσ_pos_τ _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    have hgap : 2 * ‖a‖ * ‖uSeq (r₀ + 2)‖ * (tauBar - τ) < |⟪a, uSeq (r₀ + 1)⟫_ℝ| := by
      have hσ_le : tauBar - τ ≤ |⟪a, uSeq (r₀ + 1)⟫_ℝ| / denom := by
        have h1 : tauBar - |⟪a, uSeq (r₀ + 1)⟫_ℝ| / denom ≤ τ := (le_max_right _ _).trans hτ.1
        linarith
      have hlt_denom : 2 * ‖a‖ * ‖uSeq (r₀ + 2)‖ < denom := by
        dsimp [denom]; linarith [mul_nonneg (norm_nonneg a) (norm_nonneg (uSeq (r₀ + 2)))]
      calc 2 * ‖a‖ * ‖uSeq (r₀ + 2)‖ * (tauBar - τ)
          ≤ 2 * ‖a‖ * ‖uSeq (r₀ + 2)‖ * (|⟪a, uSeq (r₀ + 1)⟫_ℝ| / denom) :=
            mul_le_mul_of_nonneg_left hσ_le (by positivity)
        _ < denom * (|⟪a, uSeq (r₀ + 1)⟫_ℝ| / denom) :=
            mul_lt_mul_of_pos_right hlt_denom (div_pos hα_pos hdenom_pos)
        _ = |⟪a, uSeq (r₀ + 1)⟫_ℝ| := mul_div_cancel₀ _ hdenom_pos.ne'
    have htri : ((tauBar - τ) ^ (r₀ + 2) / ((r₀ + 2).factorial : ℝ)) * |⟪a, uSeq (r₀ + 1)⟫_ℝ| ≤
        |⟪a, ζ τ⟫_ℝ| + |⟪a, ωr⟫_ℝ| := by
      rw [← abs_of_pos hcoeff_pos, ← abs_mul,
        show ((tauBar - τ) ^ (r₀ + 2) / ((r₀ + 2).factorial : ℝ)) * ⟪a, uSeq (r₀ + 1)⟫_ℝ =
          ⟪a, ωr⟫_ℝ - ⟪a, ζ τ⟫_ℝ by linarith]
      exact (abs_sub _ _).trans (by rw [add_comm])
    exact abs_pos.mp (lt_of_lt_of_le (mul_pos hcoeff_pos (sub_pos.mpr hgap)) (by linarith))

end ContinuousSharedTools

end Papers.arxiv_2610_30300
