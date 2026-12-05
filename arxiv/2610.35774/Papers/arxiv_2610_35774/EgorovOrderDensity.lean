module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Blecher, Ikhan Choi, "A solution
   to Haagerup's problem: Normality of weights is commutatively determined", arXiv:2610.35774,
   https://arxiv.org/abs/2610.35774. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Hereditary
public import Papers.arxiv_2610_35774.Defs

import PaperLib.Analysis.OperatorAlgebraClassification.CornerFactor
import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection
import PaperLib.Analysis.VonNeumannAlgebra.PredualExt
import PaperLib.Analysis.VonNeumannAlgebra.TracialSubadditivity
import PaperLib.Analysis.VonNeumannAlgebra.Weights
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Non-Commutative Egorov Theorem and Order-Density of Hereditary Subalgebras

Formalization of the non-commutative Egorov theorem (ultraweak-limit and GLB forms, with Vigier
bridges) and non-commutative order-density for ultraweakly dense hereditary $C^*$-subalgebras.

## Main declarations

* `Papers.«arxiv-2610.35774».tendsto_ultraweak_zero_of_isGLB`
* `Papers.«arxiv-2610.35774».isGLB_zero_of_tendsto_ultraweak`
* `Papers.«arxiv-2610.35774».isGLB_zero_iff_tendsto_ultraweak`
* `Papers.«arxiv-2610.35774».noncommutative_egorov_of_tendsto_ultraweak`
* `Papers.«arxiv-2610.35774».noncommutative_egorov`
* `Papers.«arxiv-2610.35774».noncommutative_order_density`

## Source correspondence

* `cnw.tex` (`arXiv:2610.35774`): `Lemma: Non-commutative Egorov
  theorem` (`cnw.tex:359-373`) and `Lemma: Non-commutative order-density` (`cnw.tex:376-386`).
-/

public section
universe u
open Filter Set Topology VonNeumannAlgebra
open scoped ComplexOrder ComplexStarModule CStarAlgebra InnerProduct InnerProductSpace NNReal lp

namespace Papers.arxiv_2610_35774

private lemma re_inner_self {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ξ : H) :
    (⟪ξ, ξ⟫_ℂ).re = ‖ξ‖ ^ 2 := by rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]

section Helpers
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isClosed_nonneg (M : VonNeumannAlgebra H) : IsClosed {x : M | 0 ≤ x} :=
  (isClosed_ultraweak_nonneg M).preimage (continuous_ultraweak_ofElem M)

private lemma norm_eq_re_of_nonneg {z : ℂ} (hz : 0 ≤ z) : ‖z‖ = z.re := by
  have ⟨h1, h2⟩ := Complex.nonneg_iff.mp hz
  conv_lhs => rw [show z = (z.re : ℂ) from Complex.ext (Complex.ofReal_re _).symm h2.symm]
  rw [Complex.norm_real, Real.norm_of_nonneg h1]

private lemma re_apply_le_of_le {M : VonNeumannAlgebra H} (ω : NormalPositiveFunctional M)
    {a b : M} (hab : a ≤ b) : (ω a).re ≤ (ω b).re := by
  have h := ω.re_apply_nonneg (sub_nonneg.mpr hab); rwa [map_sub, Complex.sub_re, sub_nonneg] at h

private lemma sa_conj_nonneg {M : VonNeumannAlgebra H} {p x : M} (hp : IsSelfAdjoint p)
    (hx : 0 ≤ x) : 0 ≤ p * x * p := by simpa [hp.star_eq] using star_left_conjugate_nonneg hx p

private lemma sa_conj_mono {M : VonNeumannAlgebra H} {p a b : M}
    (hp : IsSelfAdjoint p) (hab : a ≤ b) : p * a * p ≤ p * b * p := by
  simpa [hp.star_eq] using star_left_conjugate_le_conjugate hab p

private lemma exists_unit_mem_range {M : VonNeumannAlgebra H} {r : M}
    (hr : IsStarProjection r) (hr0 : r ≠ 0) : ∃ ξ : H, ‖ξ‖ = 1 ∧ (r : H →L[ℂ] H) ξ = ξ := by
  obtain ⟨v, hv⟩ : ∃ v : H, (r : H →L[ℂ] H) v ≠ 0 := by
    by_contra! h; exact hr0 (Subtype.ext (ContinuousLinearMap.ext h))
  let w : H := (r : H →L[ℂ] H) v
  have hrw : (r : H →L[ℂ] H) w = w := by
    change ((r * r : M) : H →L[ℂ] H) v = _; rw [hr.isIdempotentElem.eq]
  exact ⟨‖w‖⁻¹ • w, by rw [norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)], by rw [← Complex.coe_smul, map_smul, hrw]⟩

private lemma projLe_spectralProjGt_of_le {M : VonNeumannAlgebra H} {x : M} (hx : 0 ≤ x) {t₁ t₂ : ℝ}
    (hle : t₁ ≤ t₂) : StarProjection.ProjLe (spectralProjGt x hx t₂) (spectralProjGt x hx t₁) := by
  have h12 : spectralProjLe x hx t₁ * spectralProjLe x hx t₂ = spectralProjLe x hx t₁ := by
    apply Subtype.ext; let a : H →L[ℂ] H := x
    let _ : IsStarNormal a := (Subtype.coe_le_coe.mpr hx).isSelfAdjoint.isStarNormal
    change (spectralProjLe x hx t₁ : H →L[ℂ] H) * (spectralProjLe x hx t₂ : H →L[ℂ] H) = _
    rw [spectralProjLe_def, spectralProjLe_def, a.spectralPVM.proj_inter]
    exact a.spectralPVM.proj_congr (Set.inter_eq_left.mpr fun z hz ↦ ⟨hz.1, hz.2.trans hle⟩ :
      spectralSetLe a t₁ ∩ spectralSetLe a t₂ = spectralSetLe a t₁) _ _
  have h21 : spectralProjLe x hx t₂ * spectralProjLe x hx t₁ = spectralProjLe x hx t₁ := by
    simpa [star_mul, (isStarProjection_spectralProjLe x hx t₁).isSelfAdjoint.star_eq,
      (isStarProjection_spectralProjLe x hx t₂).isSelfAdjoint.star_eq] using congrArg star h12
  rw [StarProjection.projLe_iff, spectralProjGt_def, spectralProjGt_def, mul_sub, mul_one,
    sub_mul, one_mul, h21]; abel
end Helpers

section UltraweakBridges
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An antitone sequence `x : ℕ → M` of positive operators with greatest lower bound `0`
converges ultraweakly to `0` via Vigier's theorem applied to `n ↦ x 0 - x n`. -/
theorem tendsto_ultraweak_zero_of_isGLB {M : VonNeumannAlgebra H} {x : ℕ → M} (hx_nn : ∀ n, 0 ≤ x n)
    (hx_anti : Antitone x) (hx_glb : IsGLB (Set.range x) 0) :
    Tendsto (fun n ↦ Ultraweak.ofElem (x n)) atTop (𝓝 0) := by
  have hsub := (tendsto_const_nhds (x := Ultraweak.ofElem (x 0))).sub
    (tendsto_ultraweak_of_isLUB_range_of_monotone (fun n ↦ x 0 - x n) (x 0)
      (fun n ↦ (hx_nn 0).isSelfAdjoint.sub (hx_nn n).isSelfAdjoint)
      (fun _ _ hmn ↦ sub_le_sub_left (hx_anti hmn) (x 0))
      ⟨by rintro _ ⟨n, rfl⟩; exact sub_le_self _ (hx_nn n), fun b hb ↦ sub_nonpos.mp
        (hx_glb.2 fun a ⟨n, ha⟩ ↦ ha ▸ sub_le_comm.mp (hb (Set.mem_range_self n)))⟩)
  rw [sub_self] at hsub; exact hsub.congr fun n ↦ Ultraweak.ext (by simp)

/-- If a sequence `x : ℕ → M` of positive operators converges ultraweakly to `0`, then `0` is the
greatest lower bound of `Set.range x` in `M`. -/
theorem isGLB_zero_of_tendsto_ultraweak {M : VonNeumannAlgebra H} {x : ℕ → M} (hx_nn : ∀ n, 0 ≤ x n)
    (hx_tend : Tendsto (fun n ↦ Ultraweak.ofElem (x n)) atTop (𝓝 0)) :
    IsGLB (Set.range x) 0 := by
  refine ⟨by rintro _ ⟨n, rfl⟩; exact hx_nn n, fun b hb ↦ neg_nonneg.mp ?_⟩
  have hsub := hx_tend.sub (tendsto_const_nhds (x := Ultraweak.ofElem b))
  rw [zero_sub, show -Ultraweak.ofElem b = Ultraweak.ofElem (-b) from Ultraweak.ext rfl] at hsub
  exact (isClosed_ultraweak_nonneg M).mem_of_tendsto (hsub.congr fun _ ↦ Ultraweak.ext rfl)
    (Eventually.of_forall fun n ↦ sub_nonneg.mpr (hb (Set.mem_range_self n)))

/-- Equivalence between `IsGLB (Set.range x) 0` and ultraweak convergence to `0` for antitone
nonnegative sequences `x : ℕ → M`. -/
theorem isGLB_zero_iff_tendsto_ultraweak {M : VonNeumannAlgebra H} {x : ℕ → M}
    (hx_nn : ∀ n, 0 ≤ x n) (hx_anti : Antitone x) :
    IsGLB (Set.range x) 0 ↔ Tendsto (fun n ↦ Ultraweak.ofElem (x n)) atTop (𝓝 0) :=
  ⟨tendsto_ultraweak_zero_of_isGLB hx_nn hx_anti, isGLB_zero_of_tendsto_ultraweak hx_nn⟩
end UltraweakBridges

section NoncommutativeEgorovHelpers
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma egorov_step {M : VonNeumannAlgebra H} (ω : NormalPositiveFunctional M) {x : ℕ → M}
    (hx_nn : ∀ n, 0 ≤ x n) (hx_tend : Tendsto (fun n ↦ Ultraweak.ofElem (x n)) atTop (𝓝 0))
    (k nPrev : ℕ) {pPrev : M} (hpPrev : IsStarProjection pPrev) :
    ∃ (nNext : ℕ) (pNext : M), nPrev < nNext ∧ IsStarProjection pNext ∧
      StarProjection.ProjLe pNext pPrev ∧ (ω (pPrev - pNext)).re ≤ (2 : ℝ) ^ (-(k + 1 : ℤ) - 1) ∧
      pNext * x nNext * pNext ≤ ((2 : ℝ) ^ (-(k + 1 : ℤ))) • pNext := by
  have hψ : Tendsto (fun n ↦ ((ω.conj pPrev) (x n)).re) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((Complex.continuous_re.comp (ω.conj pPrev).isUltraweakContinuous).tendsto 0).comp hx_tend
  let eps : ℝ := (2 : ℝ) ^ (-(2 * ((k : ℤ) + 1) + 1)); let lam : ℝ := (2 : ℝ) ^ (-(k + 1 : ℤ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hψ (Iio_mem_nhds (by positivity : 0 < eps)))
  let nNext := max (nPrev + 1) N; let a := pPrev * x nNext * pPrev
  have ha : 0 ≤ a := sa_conj_nonneg hpPrev.isSelfAdjoint (hx_nn nNext)
  let e := spectralProjLe a ha lam; have he := isStarProjection_spectralProjLe a ha lam
  have hcomm : Commute pPrev e := commute_spectralProjLe_of_commute ha (by
    change pPrev * a = a * pPrev; dsimp [a]; simp only [← mul_assoc, hpPrev.isIdempotentElem.eq]
    simp only [mul_assoc, hpPrev.isIdempotentElem.eq]) lam
  let pNext := pPrev * e; have hpNext := hpPrev.mul he hcomm
  have hpNext_le : StarProjection.ProjLe pNext pPrev := StarProjection.projLe_iff.mpr <| by
    dsimp [pNext]; rw [hcomm.eq, mul_assoc, hpPrev.isIdempotentElem.eq]
  have hdiff_le : pPrev - pNext ≤ 1 - e := by
    have hc := sa_conj_mono he.one_sub.isSelfAdjoint (sub_nonneg.mp hpPrev.one_sub.nonneg)
    rwa [mul_one, he.one_sub.isIdempotentElem.eq, ((Commute.one_right pPrev).sub_right
      hcomm).symm.eq, mul_assoc, he.one_sub.isIdempotentElem.eq, mul_sub, mul_one] at hc
  have hgt_le_a : (1 - e) * a * (1 - e) ≤ a := sub_nonneg.mp <| by
    have hce := commute_spectralProjLe a ha lam
    have hsub : a - (1 - e) * a * (1 - e) = e * a * e := by
      rw [((Commute.one_right a).sub_right hce).symm.eq, mul_assoc, he.one_sub.isIdempotentElem.eq,
        mul_sub, mul_one, sub_sub_cancel]
      conv_lhs => rw [← he.isIdempotentElem.eq, ← mul_assoc, hce.eq]
    exact hsub ▸ sa_conj_nonneg he.isSelfAdjoint ha
  have hω_re_le : (ω (pPrev - pNext)).re ≤ (2 : ℝ) ^ (-(k + 1 : ℤ) - 1) := by
    have hlam : 0 < lam := by positivity
    have ha_lt : (ω a).re < eps := by
      simpa [a, hpPrev.isSelfAdjoint.star_eq] using hN nNext (le_max_right _ _)
    have h0 := le_spectralProjGt_mul a ha lam; rw [spectralProjGt_def, Complex.coe_smul] at h0
    have hle := re_apply_le_of_le ω
      ((smul_le_smul_of_nonneg_left hdiff_le hlam.le).trans (h0.trans hgt_le_a))
    rw [← Complex.coe_smul, map_smul, smul_eq_mul, Complex.re_ofReal_mul] at hle
    exact ((le_div_iff₀' hlam).mpr hle).trans ((div_le_div_iff_of_pos_right hlam).mpr ha_lt.le
      |>.trans_eq (by dsimp [eps, lam]; rw [← zpow_sub₀ two_ne_zero]; congr 1; omega))
  have hcomp_le : pNext * x nNext * pNext ≤ lam • pNext := by
    have hpNe : pNext * e = pNext := by dsimp [pNext]; rw [mul_assoc, he.isIdempotentElem.eq]
    have h1 : pPrev * pNext = pNext := by
      dsimp [pNext]; rw [← mul_assoc, hpPrev.isIdempotentElem.eq]
    have h2 : e * pNext = pNext := by
      dsimp [pNext]; rw [hcomm.eq, ← mul_assoc, he.isIdempotentElem.eq]
    have hmid : pNext * x nNext * pNext = pNext * (e * a * e) * pNext := by
      calc _ = (pNext * pPrev) * x nNext * (pPrev * pNext) := by rw [hpNext_le.mul_eq, h1]
        _ = (pNext * e) * a * (e * pNext) := by simp only [a, hpNe, h2, mul_assoc]
        _ = _ := by simp only [mul_assoc]
    have hc := sa_conj_mono hpNext.isSelfAdjoint (spectralProjLe_mul_le a ha lam)
    rw [Complex.coe_smul, mul_smul_comm, smul_mul_assoc, hpNe,
      hpNext.isIdempotentElem.eq] at hc; exact hmid ▸ hc
  exact ⟨nNext, pNext, lt_of_lt_of_le (Nat.lt_succ_self nPrev) (le_max_left _ _),
    hpNext, hpNext_le, hω_re_le, hcomp_le⟩
end NoncommutativeEgorovHelpers

/-- **Non-commutative Egorov theorem (ultraweak limit version)**: if `x : ℕ → M` is an antitone
sequence of positive operators in a von Neumann algebra `M` on a nontrivial Hilbert space `H`
converging ultraweakly to `0`, then there exists a nonzero $*$-projection `p ∈ M` such that
`‖(p * x n * p : H →L[ℂ] H)‖` decreases monotonically to `0`. -/
theorem noncommutative_egorov_of_tendsto_ultraweak {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] (M : VonNeumannAlgebra H) {x : ℕ → M}
    (hx_nn : ∀ n, 0 ≤ x n) (hx_anti : Antitone x)
    (hx_tend : Tendsto (fun n ↦ Ultraweak.ofElem (x n)) atTop (𝓝 0)) :
    ∃ p : M, IsStarProjection p ∧ p ≠ 0 ∧ Antitone (fun n ↦ ‖(p * x n * p : H →L[ℂ] H)‖) ∧
      Tendsto (fun n ↦ ‖(p * x n * p : H →L[ℂ] H)‖) atTop (𝓝 0) := by
  classical
  obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : H); let ξ : H := ‖ξ₀‖⁻¹ • ξ₀
  have hξ_norm : ‖ξ‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ₀)]
  let ω := NormalPositiveFunctional.vectorFunctional M ξ
  have hω1 : (ω 1).re = 1 := by simp [ω, hξ_norm]
  let nxt (k : ℕ) (st : {st : ℕ × M // IsStarProjection st.2}) :
      {st : ℕ × M // IsStarProjection st.2} :=
    let h := egorov_step ω hx_nn hx_tend k st.1.1 st.2
    ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec.2.1⟩
  let seq := Nat.rec (motive := fun _ ↦ {st : ℕ × M // IsStarProjection st.2}) ⟨(0, 1), .one M⟩ nxt
  let nSeq : ℕ → ℕ := fun k ↦ (seq k).1.1; let pSeq : ℕ → M := fun k ↦ (seq k).1.2
  have hpSeq (k : ℕ) : IsStarProjection (pSeq k) := (seq k).2
  have hstep (k : ℕ) : StarProjection.ProjLe (pSeq (k + 1)) (pSeq k) ∧
      (ω (pSeq k - pSeq (k + 1))).re ≤ (2 : ℝ) ^ (-(k + 1 : ℤ) - 1) ∧
      pSeq (k + 1) * x (nSeq (k + 1)) * pSeq (k + 1) ≤ ((2 : ℝ) ^ (-(k + 1 : ℤ))) • pSeq (k + 1) :=
    let hs := (egorov_step ω hx_nn hx_tend k (seq k).1.1 (seq k).2).choose_spec.choose_spec
    ⟨hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
  have hp_anti {i j : ℕ} (hij : i ≤ j) : StarProjection.ProjLe (pSeq j) (pSeq i) := by
    induction hij with
    | refl => exact StarProjection.projLe_refl (hpSeq i)
    | @step m _ ih => exact (hstep m).1.trans ih
  let p : M := projInfFamily pSeq; have hp := isStarProjection_projInfFamily pSeq
  let q : ℕ → M := fun k ↦ pSeq k - pSeq (k + 1)
  have hq (k : ℕ) := (hstep k).1.isStarProjection_sub (hpSeq (k + 1)) (hpSeq k)
  have hq_orth : ∀ i j, i ≠ j → q i * q j = 0 := by
    have hlt {i j : ℕ} (hij : i < j) : q i * q j = 0 := by
      dsimp [q]; rw [mul_sub, sub_mul, sub_mul, (hp_anti hij.le).mul_eq_right (hpSeq j) (hpSeq i),
        (hp_anti hij).mul_eq_right (hpSeq j) (hpSeq (i + 1)),
        (hp_anti (hij.le.trans (Nat.le_succ j))).mul_eq_right (hpSeq (j + 1)) (hpSeq i),
        (hp_anti (Nat.succ_le_succ hij.le)).mul_eq_right (hpSeq (j + 1)) (hpSeq (i + 1)),
        sub_self, sub_self, sub_zero]
    exact fun i j hij ↦ (lt_or_gt_of_ne hij).elim hlt fun h ↦
      StarProjection.mul_eq_zero_symm_of_isStarProjection (hq j) (hq i) (hlt h)
  have hone_sub_p : 1 - p = projSupFamily q := by
    have h1 := one_sub_projInfFamily pSeq hpSeq
    refine StarProjection.ProjLe.antisymm hp.one_sub (isStarProjection_projSupFamily q) ?_ ?_
    · rw [h1]; refine projSupFamily_projLe (fun k ↦ (hpSeq k).one_sub)
        (isStarProjection_projSupFamily q) fun m ↦ ?_
      have htel : 1 - pSeq m = ∑ k ∈ Finset.range m, q k := by
        induction m with
        | zero => simp [pSeq, seq]
        | succ m ih => rw [Finset.sum_range_succ, ← ih]; dsimp [q]; abel
      rw [StarProjection.projLe_iff, htel, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ (projLe_projSupFamily q hq k).mul_eq
    · refine projSupFamily_projLe hq hp.one_sub fun k ↦ StarProjection.ProjLe.trans ?_
        (h1 ▸ projLe_projSupFamily (fun m ↦ 1 - pSeq m) (fun m ↦ (hpSeq m).one_sub) (k + 1))
      rw [StarProjection.projLe_iff]; dsimp [q]; simp only [mul_sub, sub_mul, mul_one,
        (hpSeq (k + 1)).isIdempotentElem.eq, (hstep k).1.mul_eq_right (hpSeq (k + 1)) (hpSeq k),
        sub_self, sub_zero]
  have hsum_q : HasSum (fun k ↦ (ω (q k)).re) (ω (1 - p)).re := by
    rw [hone_sub_p]; simpa only [NormalPositiveFunctional.coe_toPositiveLinearMap] using
      IsCompletelyAdditiveOnProj.hasSum ω.isCompletelyAdditiveOnProj q hq hq_orth
  have hgeom : HasSum (fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) (1 / 2 : ℝ) := by
    convert (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      (1 / 4 : ℝ); norm_num
  have hω_sub_le : (ω (1 - p)).re ≤ 1 / 2 := hasSum_le (fun k ↦ ((hstep k).2.1).trans_eq <| by
    rw [show -(k + 1 : ℤ) - 1 = (-2 : ℤ) + -(k : ℤ) by omega, zpow_add₀ two_ne_zero]
    norm_num [zpow_neg, zpow_natCast, ← inv_pow, one_div]) hsum_q hgeom
  have hp0 : p ≠ 0 := fun h0 ↦ by rw [h0, sub_zero, hω1] at hω_sub_le; norm_num at hω_sub_le
  have hanti : Antitone (fun n ↦ ‖(p * x n * p : H →L[ℂ] H)‖) := fun m n hmn ↦
    CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (Subtype.coe_le_coe.mpr (sa_conj_mono hp.isSelfAdjoint (hx_anti hmn)))
      (Subtype.coe_le_coe.mpr (sa_conj_nonneg hp.isSelfAdjoint (hx_nn n)))
  have hsub_decay (k : ℕ) : ‖(p * x (nSeq (k + 1)) * p : H →L[ℂ] H)‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    have hpp := projLe_projInfFamily pSeq hpSeq (k + 1)
    have hc := sa_conj_mono hp.isSelfAdjoint (hstep k).2.2
    rw [mul_smul_comm, smul_mul_assoc, hpp.mul_eq, hp.isIdempotentElem.eq, ← mul_assoc p,
      ← mul_assoc p, hpp.mul_eq, mul_assoc (p * _), hpp.mul_eq_right hp (hpSeq (k + 1))] at hc
    have hce : (2 : ℝ) ^ (-(k + 1 : ℤ)) = (1 / 2 : ℝ) ^ (k + 1) := by
      rw [← Nat.cast_succ, zpow_neg, zpow_natCast, ← inv_pow, one_div]
    refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg (Subtype.coe_le_coe.mpr (hce ▸ hc.trans
      (smul_le_smul_of_nonneg_left (sub_nonneg.mp hp.one_sub.nonneg) (by positivity))))
      (Subtype.coe_le_coe.mpr (sa_conj_nonneg hp.isSelfAdjoint (hx_nn _)))).trans ?_
    change ‖(1 / 2 : ℝ) ^ (k + 1) • (1 : M)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (IsStarProjection.norm_le (1 : M) (.one M))
  have htend : Tendsto (fun n ↦ ‖(p * x n * p : H →L[ℂ] H)‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ := eventually_atTop.mp (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1/2 : ℝ) < 1)).mul_const (1/2 : ℝ)) (Iio_mem_nhds (by simpa using hε)))
    refine ⟨nSeq (K + 1), fun n hn ↦ ?_⟩; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact ((hanti hn).trans (hsub_decay K)).trans_lt (by rw [pow_succ]; exact hK K le_rfl)
  exact ⟨p, hp, hp0, hanti, htend⟩

/-- **Non-commutative Egorov theorem**: if `x : ℕ → M` is an antitone sequence of positive
operators in a von Neumann algebra `M` on a nontrivial Hilbert space `H` with greatest lower bound
`0`, then some nonzero $*$-projection `p ∈ M` has `‖(p * x n * p : H →L[ℂ] H)‖` tending to `0`. -/
theorem noncommutative_egorov {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] (M : VonNeumannAlgebra H)
    {x : ℕ → M} (hx_nn : ∀ n, 0 ≤ x n) (hx_anti : Antitone x) (hx_glb : IsGLB (Set.range x) 0) :
    ∃ p : M, IsStarProjection p ∧ p ≠ 0 ∧ Antitone (fun n ↦ ‖(p * x n * p : H →L[ℂ] H)‖) ∧
      Tendsto (fun n ↦ ‖(p * x n * p : H →L[ℂ] H)‖) atTop (𝓝 0) :=
  noncommutative_egorov_of_tendsto_ultraweak M hx_nn hx_anti
    (tendsto_ultraweak_zero_of_isGLB hx_nn hx_anti hx_glb)

section OrderDensityHelpers
open TauCeti (ContinuousLinearMapUltraweak)
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma nonneg_compressOp {p T : H →L[ℂ] H} (hT : 0 ≤ T) : 0 ≤ compressOp p T := by
  have hp := ContinuousLinearMap.nonneg_iff_isPositive.mp hT
  refine ContinuousLinearMap.nonneg_iff_isPositive.mpr (ContinuousLinearMap.isPositive_def'.mpr
    ⟨?_, fun v ↦ ?_⟩)
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, compressOp_def,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      Submodule.adjoint_subtypeL, Submodule.adjoint_orthogonalProjectionOnto,
      ← ContinuousLinearMap.star_eq_adjoint, hp.isSelfAdjoint.star_eq,
      ContinuousLinearMap.comp_assoc]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, ← Complex.conj_re,
      inner_conj_symm, compressOp_apply]
    change 0 ≤ (⟪v, (cornerSubspace p).orthogonalProjectionOnto (T v.1)⟫_ℂ).re
    rw [← Submodule.adjoint_subtypeL, ContinuousLinearMap.adjoint_inner_right]
    simpa [RCLike.re_to_complex] using hp.re_inner_nonneg_right v.1

private lemma mul_one_sub_eq_zero_of_approxUnit_le {M : VonNeumannAlgebra H}
    {A : NonUnitalStarSubalgebra ℂ M} (hA_closed : IsClosed (A : Set M))
    {u : M} (hu1 : u ≤ 1) (hle_u : ∀ e : M, e ∈ A → 0 ≤ e → ‖e‖ ≤ 1 → e ≤ u)
    {a : M} (ha : a ∈ A) : a * (1 - u) = 0 := by
  have : StarOrderedRing A := Subtype.starOrderedRing A (hs := hA_closed)
  let a' : A := ⟨a, ha⟩; let hl := CStarAlgebra.increasingApproximateUnit A; have := hl.neBot
  have hlim : Tendsto (fun e : A ↦ ‖(a - a * (e : M)) * star a‖)
      (CStarAlgebra.approximateUnit A) (𝓝 0) := by
    have hm := (continuous_subtype_val.tendsto a').comp (hl.tendsto_mul_left a')
    simpa [a', sub_self, zero_mul] using
      (((tendsto_const_nhds (x := a)).sub hm).mul (tendsto_const_nhds (x := star a))).norm
  have heq0 : a * (1 - u) * star a = 0 := norm_eq_zero.mp <| le_antisymm (ge_of_tendsto hlim <| by
    filter_upwards [hl.eventually_nonneg, hl.eventually_norm] with e he0 he1
    have hc := star_left_conjugate_le_conjugate
      (sub_le_sub_left (hle_u e.1 e.2 (Subtype.coe_le_coe.mpr he0) he1) 1) (star a)
    rw [star_star, mul_sub a 1 (e : M), mul_one] at hc
    have h0 := star_left_conjugate_nonneg (sub_nonneg.mpr hu1) (star a); rw [star_star] at h0
    exact CStarAlgebra.norm_le_norm_of_le_of_nonneg (Subtype.coe_le_coe.mpr hc)
      (Subtype.coe_le_coe.mpr h0)) (norm_nonneg _)
  let r := CFC.sqrt (1 - u); have hr := CFC.sqrt_mul_sqrt_self (1 - u) (sub_nonneg.mpr hu1)
  have has0 : a * r = 0 := mul_star_self_eq_zero.mp <| by
    rw [star_mul, (CFC.sqrt_nonneg (1 - u)).isSelfAdjoint.star_eq, mul_assoc a _ (_ * star a),
      ← mul_assoc r, hr, ← mul_assoc, heq0]
  rw [← hr, ← mul_assoc, has0, zero_mul]

private lemma exists_approxUnit_seq_tendsto_one {M : VonNeumannAlgebra H}
    {A : NonUnitalStarSubalgebra ℂ M} (hA_her : A.IsHereditary)
    (hA_dense : M.IsUltraweakDense (A : Set M)) (ω : NormalPositiveFunctional M)
    (hω1 : (ω 1).re = 1) : ∃ h : ℕ → M, (∀ n, h n ∈ A) ∧ (∀ n, 0 ≤ h n) ∧ (∀ n, ‖h n‖ ≤ 1) ∧
      Tendsto (fun n ↦ (ω (h n)).re) atTop (𝓝 1) := by
  have := hA_her.isClosed; have : StarOrderedRing A := Subtype.starOrderedRing A
  let S : Set M := Subtype.val '' ({x : A | 0 ≤ x} ∩ Metric.ball 0 1)
  have hS_ne : S.Nonempty := ⟨0, 0, ⟨Set.mem_ofPred_eq.mpr le_rfl, by simp⟩, rfl⟩
  have hS_prop {s : M} (hs : s ∈ S) : s ∈ A ∧ 0 ≤ s ∧ ‖s‖ ≤ 1 := let ⟨x, hx, he⟩ := hs
    he ▸ ⟨x.2, Subtype.coe_le_coe.mpr (Set.mem_ofPred_eq.mp hx.1), (mem_ball_zero_iff.mp hx.2).le⟩
  have hS_nn : ∀ s ∈ S, 0 ≤ s := fun s hs ↦ (hS_prop hs).2.1
  have hS_dir : DirectedOn (· ≤ ·) S := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hxz, hyz⟩ := CStarAlgebra.directedOn_nonneg_ball x hx y hy
    exact ⟨z, ⟨z, hz, rfl⟩, Subtype.coe_le_coe.mpr hxz, Subtype.coe_le_coe.mpr hyz⟩
  have hS_ub1 : ∀ s ∈ S, s ≤ 1 := fun s hs ↦
    (CStarAlgebra.norm_le_one_iff_of_nonneg s (hS_nn s hs)).mp (hS_prop hs).2.2
  obtain ⟨u, hu_lub, _⟩ :=
    exists_isLUB_of_directedOn_of_bddAbove_nonneg hS_ne hS_nn hS_dir ⟨1, hS_ub1⟩
  have hlo : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
    simpa [one_div] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hle_u : ∀ e : M, e ∈ A → 0 ≤ e → ‖e‖ ≤ 1 → e ≤ u := fun e heA he0 he1 ↦ by
    have hlim : Tendsto (fun n : ℕ ↦ u - (1 - ((n : ℝ) + 1)⁻¹) • e) atTop (𝓝 (u - e)) := by
      simpa only [one_smul] using
        (tendsto_const_nhds (x := u)).sub (hlo.smul (tendsto_const_nhds (x := e)))
    refine sub_nonneg.mp ((isClosed_nonneg M).mem_of_tendsto hlim <| .of_forall fun n ↦ ?_)
    have ht0 : 0 ≤ (1 : ℝ) - ((n : ℝ) + 1)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
    refine sub_nonneg.mpr (hu_lub.1 ⟨(1 - ((n : ℝ) + 1)⁻¹) • (⟨e, heA⟩ : A),
      ⟨Set.mem_ofPred_eq.mpr (Subtype.coe_le_coe.mp (smul_nonneg ht0 he0)), ?_⟩, rfl⟩)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht0]
    exact (mul_le_of_le_one_right ht0 he1).trans_lt (sub_lt_self 1 (by positivity))
  have hu_eq_one : u = 1 := by
    have hd : (1 : Ultraweak M) ∈ closure (Ultraweak.toElem ⁻¹' (A : Set M)) := by
      rw [(isUltraweakDense_iff.mp hA_dense).closure_eq]; trivial
    have hsub : Ultraweak.toElem ⁻¹' (A : Set M) ⊆
        {x : Ultraweak M | x * Ultraweak.ofElem (1 - u) = 0} := fun _ hx ↦ Ultraweak.ext
      (mul_one_sub_eq_zero_of_approxUnit_le hA_her.isClosed (hu_lub.2 hS_ub1) hle_u hx)
    have h1 : (1 : Ultraweak M) ∈ {x : Ultraweak M | x * Ultraweak.ofElem (1 - u) = 0} :=
      (isClosed_eq (continuous_mul_const _) continuous_const).closure_subset (closure_mono hsub hd)
    change (1 : Ultraweak M) * Ultraweak.ofElem (1 - u) = 0 at h1; rw [one_mul] at h1
    exact (sub_eq_zero.mp (congrArg Ultraweak.toElem h1)).symm
  have hS_lub : IsLUB S (1 : M) := hu_eq_one ▸ hu_lub; have : Nonempty ↥S := hS_ne.coe_sort
  have hbdd : BddAbove (Set.range fun s : ↥S ↦ (ω s.1).re) :=
    ⟨1, by rintro _ ⟨s, rfl⟩; exact hω1 ▸ re_apply_le_of_le ω (hS_lub.1 s.2)⟩
  choose s hs using fun n : ℕ ↦ (lt_ciSup_iff hbdd).mp (by
    rw [← (hω1 ▸ ω.map_isLUB_of_directedOn hS_ne hS_nn hS_dir hS_lub : 1 = ⨆ s : ↥S, (ω s.1).re)]
    exact sub_lt_self 1 (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹))
  exact ⟨fun n ↦ (s n).1, fun n ↦ (hS_prop (s n).2).1, fun n ↦ (hS_prop (s n).2).2.1,
    fun n ↦ (hS_prop (s n).2).2.2, tendsto_of_tendsto_of_tendsto_of_le_of_le hlo
      tendsto_const_nhds (fun n ↦ (hs n).le) (fun n ↦ hω1 ▸ re_apply_le_of_le ω (hS_lub.1 (s n).2))⟩

private lemma exists_tsum_nonneg_le_mem {M : VonNeumannAlgebra H} {A : NonUnitalStarSubalgebra ℂ M}
    (hA_closed : IsClosed (A : Set M)) {hSeq : ℕ → M} (hh_mem : ∀ n, hSeq n ∈ A)
    (hh_nn : ∀ n, 0 ≤ hSeq n) (hh_norm : ∀ n, ‖hSeq n‖ ≤ 1) :
    ∃ h : M, h ∈ A ∧ 0 ≤ h ∧ h ≤ 1 ∧ ∀ n, (2 : ℝ)⁻¹ ^ (n + 1) • hSeq n ≤ h := by
  let w : ℕ → M := fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1) • hSeq n
  have hpow : HasSum (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) 1 := by
    simpa [pow_succ, show (1 - (2 : ℝ)⁻¹)⁻¹ * (2 : ℝ)⁻¹ = 1 by norm_num] using
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_right (2 : ℝ)⁻¹
  have hw_sum : Summable w := Summable.of_norm_bounded hpow.summable fun n ↦ by
    dsimp [w]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (hh_norm n)
  have hw_nn (n : ℕ) : 0 ≤ w n := smul_nonneg (by positivity) (hh_nn n)
  have hpart (N : ℕ) : ∑ n ∈ Finset.range N, w n ≤ 1 := ((Finset.sum_le_sum fun n _ ↦
    smul_le_smul_of_nonneg_left ((CStarAlgebra.norm_le_one_iff_of_nonneg (hSeq n) (hh_nn n)).mp
      (hh_norm n)) (by positivity)).trans_eq (Finset.sum_smul.symm)).trans
    ((smul_le_smul_of_nonneg_right (hpow.tsum_eq ▸ hpow.summable.sum_le_tsum (Finset.range N)
      (fun _ _ ↦ by positivity)) zero_le_one).trans_eq (one_smul _ _))
  let ht := hw_sum.hasSum.tendsto_sum_nat
  exact ⟨tsum w, hA_closed.mem_of_tendsto ht (Eventually.of_forall fun _ ↦ A.sum_mem fun n _ ↦ by
      dsimp [w]; rw [← Complex.coe_smul]; exact A.smul_mem _ (hh_mem n)),
    (isClosed_nonneg M).mem_of_tendsto ht (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hw_nn _),
    sub_nonneg.mp ((isClosed_nonneg M).mem_of_tendsto (tendsto_const_nhds.sub ht)
      (Eventually.of_forall fun N ↦ sub_nonneg.mpr (hpart N))),
    fun n ↦ sub_nonneg.mp ((isClosed_nonneg M).mem_of_tendsto (ht.sub tendsto_const_nhds)
      (eventually_atTop.mpr ⟨n + 1, fun N hN ↦
        sub_nonneg.mpr <| Finset.single_le_sum (fun _ _ ↦ hw_nn _) (Finset.mem_range.mpr hN)⟩))⟩

private lemma one_sub_compress_omega_eq_one {M : VonNeumannAlgebra H}
    (ω : NormalPositiveFunctional M) (hω1 : (ω 1).re = 1)
    {hSeq : ℕ → M} (hhSeq_nn : ∀ n, 0 ≤ hSeq n) (hhSeq_norm : ∀ n, ‖hSeq n‖ ≤ 1)
    (hω_tend : Tendsto (fun n ↦ (ω (hSeq n)).re) atTop (𝓝 1))
    {h : M} (hh_nn : 0 ≤ h) (hh_le : ∀ n, (2 : ℝ)⁻¹ ^ (n + 1) • hSeq n ≤ h) :
    (ω (projSupFamily (fun m : ℕ ↦ spectralProjGt h hh_nn ((m : ℝ) + 1)⁻¹))).re = 1 := by
  let e : ℕ → M := fun m ↦ spectralProjGt h hh_nn ((m : ℝ) + 1)⁻¹
  have he_proj (m : ℕ) := isStarProjection_spectralProjGt h hh_nn ((m : ℝ) + 1)⁻¹
  have hs_proj := isStarProjection_projSupFamily e
  refine le_antisymm ((re_apply_le_of_le ω (sub_nonneg.mp hs_proj.one_sub.nonneg)).trans_eq hω1)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hω_tend (Ioi_mem_nhds (by linarith : 1 - ε / 2 < 1)))
  let C : ℝ := (2 : ℝ) ^ (n + 1); have hC : 0 < C := by positivity
  let m : ℕ := Nat.ceil (16 * C / ε ^ 2)
  have hm_lt : 2 * Real.sqrt (C / ((m : ℝ) + 1)) < ε / 2 := by
    have hm_gt := (div_lt_iff₀ (sq_pos_of_pos hε)).mp
      ((Nat.le_ceil (16 * C / ε ^ 2)).trans_lt (lt_add_one _))
    have hdiv : (ε / 4) ^ 2 * ((m : ℝ) + 1) = ((m : ℝ) + 1) * ε ^ 2 / 16 := by ring
    have hrt : Real.sqrt (C / ((m : ℝ) + 1)) < ε / 4 :=
      (Real.sqrt_lt' (by positivity)).mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith))
    linarith
  have h1e_sa : star (1 - e m) = 1 - e m := (he_proj m).one_sub.isSelfAdjoint.star_eq
  have he_sa : star (e m) = e m := (he_proj m).isSelfAdjoint.star_eq
  have hhn_le1 := (CStarAlgebra.norm_le_one_iff_of_nonneg (hSeq n) (hhSeq_nn n)).mp (hhSeq_norm n)
  have hω_sand : ‖ω ((1 - e m) * hSeq n * (1 - e m))‖ ≤ C / ((m : ℝ) + 1) := by
    have hspec : (1 - e m) * h * (1 - e m) ≤ ((m : ℝ) + 1)⁻¹ • (1 : M) := by
      rw [show 1 - e m = spectralProjLe h hh_nn ((m : ℝ) + 1)⁻¹ by
        dsimp [e]; rw [spectralProjGt_def, sub_sub_cancel]]
      have hle := spectralProjLe_mul_le h hh_nn ((m : ℝ) + 1)⁻¹; rw [Complex.coe_smul] at hle
      exact hle.trans (smul_le_smul_of_nonneg_left
        (sub_nonneg.mp (isStarProjection_spectralProjLe h hh_nn _).one_sub.nonneg) (by positivity))
    have hc := sa_conj_mono (he_proj m).one_sub.isSelfAdjoint (show hSeq n ≤ C • h by
      simpa [C, inv_pow, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ (n + 1) ≠ 0)] using
        smul_le_smul_of_nonneg_left (hh_le n) hC.le)
    rw [mul_smul_comm, smul_mul_assoc] at hc
    have hre := ω.re_apply_nonneg (sub_nonneg.mpr <| hc.trans
      ((smul_le_smul_of_nonneg_left hspec hC.le).trans_eq (by rw [smul_smul, ← div_eq_mul_inv])))
    rw [map_sub, ← Complex.coe_smul, map_smul, smul_eq_mul, Complex.sub_re,
      Complex.re_ofReal_mul, hω1, mul_one, sub_nonneg] at hre
    exact (norm_eq_re_of_nonneg (ω.apply_nonneg
      (sa_conj_nonneg (he_proj m).one_sub.isSelfAdjoint (hhSeq_nn n)))).symm ▸ hre
  have hcs_right (u : M) (hu_sa : star u = u) (hu_nn : 0 ≤ u * hSeq n * u)
      (hu_le : u * hSeq n * u ≤ 1) :
      ‖ω (u * hSeq n * (1 - e m))‖ ≤ Real.sqrt (C / ((m : ℝ) + 1)) := by
    let rn := CFC.sqrt (hSeq n); have hrn_sa := (CFC.sqrt_nonneg (hSeq n)).isSelfAdjoint.star_eq
    have hcs := PositiveLinearMap.norm_map_mul_star_sq_le ω (u * rn) ((1 - e m) * rn)
    have hm {x y : M} (hy : star y = y) : (x * rn) * star (y * rn) = x * hSeq n * y := by
      rw [star_mul, hrn_sa, hy, mul_assoc x, ← mul_assoc rn, CFC.sqrt_mul_sqrt_self _ (hhSeq_nn n),
        mul_assoc]
    rw [hm h1e_sa, hm hu_sa, hm h1e_sa] at hcs
    have h1 : ‖ω (u * hSeq n * u)‖ ≤ 1 :=
      (norm_eq_re_of_nonneg (ω.apply_nonneg hu_nn)).symm ▸ (hω1 ▸ re_apply_le_of_le ω hu_le)
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp <| hcs.trans
      ((mul_le_mul h1 hω_sand (norm_nonneg _) zero_le_one).trans_eq
        (by rw [one_mul, Real.sq_sqrt (div_nonneg hC.le (by positivity))]))
  have hcs1 : ‖ω ((1 - e m) * hSeq n)‖ ≤ Real.sqrt (C / ((m : ℝ) + 1)) := by
    rw [show ‖ω ((1 - e m) * hSeq n)‖ = ‖ω (1 * hSeq n * (1 - e m))‖ by rw [one_mul,
      show (1 - e m) * hSeq n = star (hSeq n * (1 - e m)) by
        rw [star_mul, h1e_sa, (hhSeq_nn n).isSelfAdjoint.star_eq], ω.apply_star, norm_star]]
    exact hcs_right 1 (star_one M) (by simpa using hhSeq_nn n) (by simpa using hhn_le1)
  have hle_e : e m * hSeq n * e m ≤ e m := by
    simpa [he_sa, (he_proj m).isIdempotentElem.eq] using
      sa_conj_mono (he_proj m).isSelfAdjoint hhn_le1
  have hcs2 := hcs_right (e m) he_sa (sa_conj_nonneg (he_proj m).isSelfAdjoint (hhSeq_nn n))
    (hle_e.trans (sub_nonneg.mp (he_proj m).one_sub.nonneg))
  have hsub : (ω (hSeq n)).re - (ω (e m * hSeq n * e m)).re =
      (ω ((1 - e m) * hSeq n)).re + (ω (e m * hSeq n * (1 - e m))).re := by
    rw [← Complex.sub_re, ← map_sub, show hSeq n - e m * hSeq n * e m =
      (1 - e m) * hSeq n + e m * hSeq n * (1 - e m) by noncomm_ring, map_add, Complex.add_re]
  linarith [Set.mem_Ioi.mp (hn n le_rfl), re_apply_le_of_le ω hle_e,
    re_apply_le_of_le ω (sub_nonneg.mp
      ((projLe_projSupFamily e he_proj m).isStarProjection_sub (he_proj m) hs_proj).nonneg),
    Complex.re_le_norm (ω ((1 - e m) * hSeq n)), Complex.re_le_norm (ω (e m * hSeq n * (1 - e m)))]

private lemma exists_support_proj_of_range {M : VonNeumannAlgebra H} {r : M}
    (hr : IsStarProjection r) (hr0 : r ≠ 0) :
    ∃ (ξ : H) (r' : M), ‖ξ‖ = 1 ∧
      let ω := NormalPositiveFunctional.vectorFunctional M ξ
      (ω 1).re = 1 ∧ IsStarProjection r' ∧ r' ≠ 0 ∧ StarProjection.ProjLe r' r ∧
      ∀ q : M, IsStarProjection q → (ω (1 - q)).re = 0 → StarProjection.ProjLe r' q := by
  obtain ⟨ξ, hξ_norm, hrξ⟩ := exists_unit_mem_range hr hr0
  let ω := NormalPositiveFunctional.vectorFunctional M ξ
  have hω1 : (ω 1).re = 1 := by simp [ω, hξ_norm]
  have hωr : (ω r).re = 1 := by
    rw [NormalPositiveFunctional.vectorFunctional_apply, hrξ, re_inner_self, hξ_norm, one_pow]
  let Q₀ := {q : M // IsStarProjection q ∧ (ω q).re = 0}
  let K : M := projSupFamily (Subtype.val : Q₀ → M)
  have hK := isStarProjection_projSupFamily (Subtype.val : Q₀ → M)
  let r' : M := 1 - K; have hr' := hK.one_sub
  have hKξ : (K : H →L[ℂ] H) ξ = 0 := by
    let U₀ : Submodule ℂ H := ⨆ q : Q₀, (q.1 : H →L[ℂ] H).range.topologicalClosure
    have hcl : IsClosed (LinearMap.ker (innerSL ℂ ξ).toLinearMap : Set H) :=
      isClosed_singleton.preimage (innerSL ℂ ξ).continuous
    have hker : U₀.topologicalClosure ≤ LinearMap.ker (innerSL ℂ ξ).toLinearMap :=
      Submodule.topologicalClosure_minimal _ (iSup_le fun q ↦ Submodule.topologicalClosure_minimal
        _ (by rintro _ ⟨w, rfl⟩; let T : H →L[ℂ] H := q.1
              have hT_sa : T.adjoint = T := (ContinuousLinearMap.star_eq_adjoint T).symm.trans
                (congrArg Subtype.val q.2.1.isSelfAdjoint.star_eq)
              have hTξ : T ξ = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
                have h1 : (⟪ξ, T ξ⟫_ℂ).re = 0 := by simpa [ω] using q.2.2
                have hT_idem : T * T = T := congrArg Subtype.val q.2.1.isIdempotentElem.eq
                have h2 : ⟪ξ, T ξ⟫_ℂ = ⟪T ξ, T ξ⟫_ℂ := by
                  conv_lhs => rw [← hT_idem]
                  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
                    ← ContinuousLinearMap.adjoint_inner_left, hT_sa]
                rwa [h2, re_inner_self] at h1
              change ⟪ξ, T w⟫_ℂ = 0
              rw [← ContinuousLinearMap.adjoint_inner_left, hT_sa, hTξ, inner_zero_left]) hcl) hcl
    have horth := Submodule.starProjection_eq_self_iff.mpr <|
      (Submodule.mem_orthogonal' U₀.topologicalClosure ξ).mpr fun u hu ↦ hker hu
    rw [Submodule.starProjection_orthogonal', sub_apply, one_apply_eq_self, sub_eq_self] at horth
    change (K : H →L[ℂ] H) ξ = 0; rwa [projSupFamily_def]
  have hωr' : (ω r').re = 1 := by
    dsimp [r']; rw [map_sub, Complex.sub_re, hω1, show (ω K).re = 0 by simp [ω, hKξ], sub_zero]
  have hr'0 : r' ≠ 0 := fun h0 ↦ by rw [h0, map_zero, Complex.zero_re] at hωr'; norm_num at hωr'
  have hr'_le : ∀ q : M, IsStarProjection q → (ω (1 - q)).re = 0 →
      StarProjection.ProjLe r' q := fun q hq hω1q ↦ by
    have hK_1q := (projLe_projSupFamily (Subtype.val : Q₀ → M) (fun s ↦ s.2.1)
      ⟨1 - q, hq.one_sub, hω1q⟩).mul_eq_right hq.one_sub hK
    have h0 : r' * (1 - q) = 0 := by dsimp [r']; rw [sub_mul, one_mul, hK_1q, sub_self]
    rw [StarProjection.projLe_iff]; rw [mul_sub, mul_one, sub_eq_zero] at h0; exact h0.symm
  exact ⟨ξ, r', hξ_norm, hω1, hr', hr'0,
    hr'_le r hr (by rw [map_sub, Complex.sub_re, hω1, hωr, sub_self]), hr'_le⟩

private lemma spectralProjGt_inv_mem {M : VonNeumannAlgebra H} {A : NonUnitalStarSubalgebra ℂ M}
    (hA_her : A.IsHereditary) {h : M} (hh_mem : h ∈ A) (hh_nn : 0 ≤ h) (m : ℕ) :
    spectralProjGt h hh_nn ((m : ℝ) + 1)⁻¹ ∈ A := by
  let em := spectralProjGt h hh_nn ((m : ℝ) + 1)⁻¹
  have hem := isStarProjection_spectralProjGt h hh_nn ((m : ℝ) + 1)⁻¹
  have hcomm : Commute h em := (Commute.one_right h).sub_right (commute_spectralProjLe h hh_nn _)
  have hsub : h - em * h * em = (1 - em) * h * (1 - em) := by
    rw [mul_assoc em h em, hcomm.eq, ← mul_assoc, hem.isIdempotentElem.eq, mul_assoc,
      ((Commute.one_right h).sub_right hcomm).eq, ← mul_assoc,
      hem.one_sub.isIdempotentElem.eq, sub_mul, one_mul]
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hlow := Complex.coe_smul ((m : ℝ) + 1)⁻¹ em ▸ (le_spectralProjGt_mul h hh_nn _).trans
    (sub_nonneg.mp (hsub ▸ sa_conj_nonneg hem.one_sub.isSelfAdjoint hh_nn))
  have he_le := smul_le_smul_of_nonneg_left hlow hm.le
  rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul, ← Complex.coe_smul] at he_le
  exact hA_her.mem_of_nonneg_of_le (A.smul_mem (((m : ℝ) + 1 : ℝ) : ℂ) hh_mem) hem.nonneg he_le

private lemma isLUB_projSupFamily_of_projLe_succ {M : VonNeumannAlgebra H} (e : ℕ → M)
    (he : ∀ m, IsStarProjection (e m)) (he_step : ∀ m, StarProjection.ProjLe (e m) (e (m + 1))) :
    IsLUB (Set.range e) (projSupFamily e) := by
  have he_le {a b : ℕ} (hab : a ≤ b) : StarProjection.ProjLe (e a) (e b) := by
    induction hab with
    | refl => exact StarProjection.projLe_refl (he a)
    | @step m _ ih => exact ih.trans (he_step m)
  let s : M := projSupFamily e; have hs := isStarProjection_projSupFamily e
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨m, rfl⟩
    exact sub_nonneg.mp ((projLe_projSupFamily e he m).isStarProjection_sub (he m) hs).nonneg
  have hb_sa : IsSelfAdjoint (b : H →L[ℂ] H) := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (Subtype.coe_le_coe.mpr ((he 0).nonneg.trans (hb (Set.mem_range_self 0))))).isSelfAdjoint
  rw [← Subtype.coe_le_coe, ← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_def']
  refine ⟨hb_sa.sub (congrArg Subtype.val hs.isSelfAdjoint.star_eq), fun v ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, ← Complex.conj_re,
    inner_conj_symm, sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg]
  let U : ℕ → Submodule ℂ H := fun m ↦ (e m : H →L[ℂ] H).range.topologicalClosure
  have (m : ℕ) : (U m).HasOrthogonalProjection :=
    have : CompleteSpace (U m) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    Submodule.HasOrthogonalProjection.ofCompleteSpace (U m)
  have hU_mono : Monotone U := fun m n hmn ↦ Submodule.topologicalClosure_mono <| by
    rintro _ ⟨w, rfl⟩; exact ⟨(e m : H →L[ℂ] H) w,
      congrArg (fun T : M ↦ (T : H →L[ℂ] H) w) ((he_le hmn).mul_eq_right (he m) (he n))⟩
  have hU_proj (m : ℕ) : (U m).starProjection = (e m : H →L[ℂ] H) := by
    let E := (e m : H →L[ℂ] H); have hE := isStarProjection_coe (he m)
    ext x; refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (u := x)
      (Submodule.le_topologicalClosure _ ⟨x, rfl⟩) fun z hz ↦ (Submodule.topologicalClosure_minimal
        _ (by rintro _ ⟨w, rfl⟩; change ⟪x - E x, E w⟫_ℂ = 0
              rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
                hE.isSelfAdjoint.star_eq, map_sub, ← ContinuousLinearMap.comp_apply,
                ← ContinuousLinearMap.mul_def, hE.isIdempotentElem.eq, sub_self, inner_zero_left])
        (isClosed_singleton.preimage (innerSL ℂ _).continuous) :
          U m ≤ LinearMap.ker (innerSL ℂ (x - E x)).toLinearMap) hz
  have hlim : Tendsto (fun m ↦ (e m : H →L[ℂ] H) v) atTop (𝓝 ((s : H →L[ℂ] H) v)) := by
    have ht := Submodule.starProjection_tendsto_closure_iSup U hU_mono v; simp_rw [hU_proj] at ht
    rwa [← projSupFamily_def e] at ht
  refine le_of_tendsto ((Complex.continuous_re.comp
    (continuous_const.inner continuous_id)).tendsto _ |>.comp hlim) <| .of_forall fun m ↦ ?_
  have hsub := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (Subtype.coe_le_coe.mpr (sub_nonneg.mpr (hb (Set.mem_range_self m))))).re_inner_nonneg_right v
  rwa [RCLike.re_to_complex, AddSubgroupClass.coe_sub, sub_apply, inner_sub_right,
    Complex.sub_re, sub_nonneg] at hsub

private lemma tendsto_proj_mul_proj_of_norm_one_sub_sand_tendsto {M : VonNeumannAlgebra H}
    {e : ℕ → M} (he : ∀ m, IsStarProjection (e m)) {p : M} (hp : IsStarProjection p)
    (htend : Tendsto (fun m ↦ ‖(p * (1 - e m) * p : M)‖) atTop (𝓝 0)) :
    Tendsto (fun m ↦ e m * p * e m) atTop (𝓝 p) := by
  have h1ep : Tendsto (fun m ↦ ‖(1 - e m) * p‖) atTop (𝓝 0) := by
    have hsq (m : ℕ) : ‖(1 - e m) * p‖ = Real.sqrt ‖p * (1 - e m) * p‖ := by
      have hs : star ((1 - e m) * p) * ((1 - e m) * p) = p * (1 - e m) * p := by
        rw [star_mul, hp.isSelfAdjoint.star_eq, (he m).one_sub.isSelfAdjoint.star_eq, mul_assoc p,
          ← mul_assoc (1 - e m), (he m).one_sub.isIdempotentElem.eq, ← mul_assoc]
      rw [← hs, CStarRing.norm_star_mul_self, ← sq, Real.sqrt_sq (norm_nonneg _)]
    simpa [hsq, Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp htend
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (by simpa using h1ep.const_mul 2)
  have hp1e : ‖p * (1 - e m)‖ = ‖(1 - e m) * p‖ := by rw [← norm_star (p * (1 - e m)),
    star_mul, (he m).one_sub.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq]
  rw [show e m * p * e m - p = -((1 - e m) * p + e m * (p * (1 - e m))) by noncomm_ring,
    norm_neg, two_mul]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_mul_le _ _).trans ?_))
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsStarProjection.norm_le _ (he m))).trans_eq hp1e

private lemma exists_subproj_mem_of_tendsto_ultraweak {M : VonNeumannAlgebra H}
    {A : NonUnitalStarSubalgebra ℂ M} (hA_her : A.IsHereditary) {r' : M}
    (hr' : IsStarProjection r') (hr'0 : r' ≠ 0) {e : ℕ → M} (he_proj : ∀ m, IsStarProjection (e m))
    (he_mono : Monotone e) (he_mem : ∀ m, e m ∈ A)
    (h1e_uw : Tendsto (fun m ↦ Ultraweak.ofElem (r' * (1 - e m) * r')) atTop (𝓝 0)) :
    ∃ p : M, IsStarProjection p ∧ p ≠ 0 ∧ StarProjection.ProjLe p r' ∧ p ∈ A := by
  let r0 : H →L[ℂ] H := r'; let V := cornerSubspace r0
  let f : ℕ → H →L[ℂ] H := fun m ↦ ((1 - e m : M) : H →L[ℂ] H)
  have : Nontrivial V := let ⟨v, _, hrv⟩ := exists_unit_mem_range hr' hr'0
    ⟨⟨⟨v, mem_cornerSubspace_iff.mpr hrv⟩, 0, fun h0 ↦ absurd (congrArg (‖·.1‖) h0) (by simp_all)⟩⟩
  let hr'_coe := isStarProjection_coe hr'; let C := cornerVonNeumannAlgebra M r'.2 hr'_coe
  let xC : ℕ → C := fun m ↦
    ⟨compressOp r0 (f m), compressOp_mem_cornerVonNeumannAlgebra r'.2 hr'_coe (1 - e m).2⟩
  have hxC_nn (m : ℕ) : 0 ≤ xC m :=
    Subtype.coe_le_coe.mp (nonneg_compressOp (Subtype.coe_le_coe.mpr (he_proj m).one_sub.nonneg))
  have hxC_anti : Antitone xC := fun m₁ m₂ hm ↦ sub_nonneg.mp <| Subtype.coe_le_coe.mp <| by
    change (0 : V →L[ℂ] V) ≤ (xC m₁).1 - (xC m₂).1
    rw [show (xC m₁).1 - (xC m₂).1 = compressOp r0 ((e m₂ - e m₁ : M) : H →L[ℂ] H) by
      ext v; simp [xC, f, compressOp_apply]]
    exact nonneg_compressOp (Subtype.coe_le_coe.mpr (sub_nonneg.mpr (he_mono hm)))
  have hcomp_cont : Continuous fun B : ContinuousLinearMapUltraweak ℂ H H ↦
      ContinuousLinearMapUltraweak.ofCLM (compressOp r0 B.toCLM) := by
    refine ContinuousLinearMapUltraweak.continuous_of_continuous_inner_ampliation_apply fun ξ η ↦
      (ContinuousLinearMapUltraweak.continuous_inner_ampliation_apply
        (lp.ampliation ℕ 2 V.subtypeL ξ) (lp.ampliation ℕ 2 V.subtypeL η)).congr fun B ↦ ?_
    rw [lp.inner_ampliation_apply, lp.inner_ampliation_apply]; refine tsum_congr fun n ↦ ?_
    rw [lp.ampliation_apply_apply, lp.ampliation_apply_apply]
    change ⟪V.subtypeL (η n), B.toCLM (V.subtypeL (ξ n))⟫_ℂ =
      ⟪η n, V.orthogonalProjectionOnto (B.toCLM (V.subtypeL (ξ n)))⟫_ℂ
    rw [← Submodule.adjoint_subtypeL, ContinuousLinearMap.adjoint_inner_right]
  have hxC_uw : Tendsto (fun m ↦ Ultraweak.ofElem (xC m)) atTop (𝓝 0) := by
    rw [Ultraweak.isInducing_toUltraweakCLM.tendsto_nhds_iff]
    have h0 : ContinuousLinearMapUltraweak.ofCLM
        (compressOp r0 (0 : ContinuousLinearMapUltraweak ℂ H H).toCLM) =
        Ultraweak.toUltraweakCLM C 0 := by simp [compressOp_def]
    refine (h0 ▸ (hcomp_cont.tendsto 0).comp (Ultraweak.isInducing_toUltraweakCLM.continuous.tendsto
      0 |>.comp h1e_uw)).congr fun m ↦ congrArg ContinuousLinearMapUltraweak.ofCLM ?_
    change compressOp r0 (r0 * f m * r0) = _
    rw [← liftCornerOp_compressOp hr'_coe, compressOp_liftCornerOp]
  obtain ⟨pC, hpC, hpC0, _, htendC⟩ :=
    noncommutative_egorov_of_tendsto_ultraweak C hxC_nn hxC_anti hxC_uw
  let ι := cornerEmbed M r'.2 hr'_coe; let p : M := ι pC; have hp := hpC.map ι
  have hp0 : p ≠ 0 := fun h0 ↦
    hpC0 (cornerEmbed_injective M r'.2 hr'_coe (h0.trans (map_zero ι).symm))
  have hnorm_le (m : ℕ) : ‖(p * (1 - e m) * p : M)‖ ≤ ‖pC.1 * compressOp r0 (f m) * pC.1‖ := by
    have heq : (p * (1 - e m) * p : H →L[ℂ] H) =
        liftCornerOp r0 (pC.1 * compressOp r0 (f m) * pC.1) := by
      let L := liftCornerOp r0 pC.1; have ⟨h1, h2⟩ := mul_liftCornerOp_eq hr'_coe pC.1
      rw [liftCornerOp_mul, liftCornerOp_mul, liftCornerOp_compressOp hr'_coe]
      change L * f m * L = _
      calc L * _ * L = (L * r0) * f m * (r0 * L) := by rw [h1, h2]
        _ = _ := by dsimp only [L, r0]; simp only [mul_assoc]
    change ‖(p * (1 - e m) * p : H →L[ℂ] H)‖ ≤ _; rw [heq]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦
      ((pC.1 * compressOp r0 (f m) * pC.1).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (by simpa using V.norm_orthogonalProjectionOnto_apply_le y)
          (norm_nonneg _))
  exact ⟨p, hp, hp0, Subtype.ext (mul_liftCornerOp_eq hr'_coe pC.1).2,
    hA_her.isClosed.mem_of_tendsto (tendsto_proj_mul_proj_of_norm_one_sub_sand_tendsto he_proj hp
      (squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le htendC))
      (.of_forall fun m ↦ hA_her.mul_mem_sandwich (he_mem m) (he_mem m) p)⟩

private lemma order_density_from_sup {M : VonNeumannAlgebra H} {A : NonUnitalStarSubalgebra ℂ M}
    (hA_her : A.IsHereditary) (ω : NormalPositiveFunctional M) (hω1 : (ω 1).re = 1) {r' : M}
    (hr' : IsStarProjection r') (hr'0 : r' ≠ 0) {h : M} (hh_mem : h ∈ A) (hh_nn : 0 ≤ h)
    (hr'_le : ∀ q : M, IsStarProjection q → (ω (1 - q)).re = 0 → StarProjection.ProjLe r' q)
    (hωs : (ω (projSupFamily (fun m : ℕ ↦ spectralProjGt h hh_nn ((m : ℝ) + 1)⁻¹))).re = 1) :
    ∃ p : M, IsStarProjection p ∧ p ≠ 0 ∧ StarProjection.ProjLe p r' ∧ p ∈ A := by
  let e : ℕ → M := fun m ↦ spectralProjGt h hh_nn ((m : ℝ) + 1)⁻¹
  have he_proj (m : ℕ) := isStarProjection_spectralProjGt h hh_nn ((m : ℝ) + 1)⁻¹
  have he_step (m : ℕ) : StarProjection.ProjLe (e m) (e (m + 1)) :=
    projLe_spectralProjGt_of_le hh_nn (inv_anti₀ (by positivity) (by push_cast; linarith))
  have he_mono : Monotone e := monotone_nat_of_le_succ fun m ↦
    sub_nonneg.mp ((he_step m).isStarProjection_sub (he_proj m) (he_proj (m + 1))).nonneg
  let s : M := projSupFamily e
  have hr'_1s : r' * (1 - s) * r' = 0 := by
    have hle := hr'_le s (isStarProjection_projSupFamily e)
      (by rw [map_sub, Complex.sub_re, hω1, hωs, sub_self])
    rw [mul_sub r' 1 s, mul_one, hle.mul_eq, sub_self, zero_mul]
  have he_uw := tendsto_ultraweak_of_isLUB_range_of_monotone e s
    (fun m ↦ (he_proj m).nonneg.isSelfAdjoint) he_mono
    (isLUB_projSupFamily_of_projLe_succ e he_proj he_step)
  have h1e_uw : Tendsto (fun m ↦ Ultraweak.ofElem (r' * (1 - e m) * r')) atTop (𝓝 0) := by
    let g : Ultraweak M → Ultraweak M := fun z ↦ Ultraweak.ofElem r' * (1 - z) * Ultraweak.ofElem r'
    have hg_cont : Continuous g := (continuous_mul_const (Ultraweak.ofElem r')).comp
      ((continuous_const_mul (Ultraweak.ofElem r')).comp (continuous_const.sub continuous_id))
    exact ((Ultraweak.ext hr'_1s : g (Ultraweak.ofElem s) = 0) ▸
      (hg_cont.tendsto (Ultraweak.ofElem s)).comp he_uw).congr fun _ ↦ Ultraweak.ext rfl
  exact exists_subproj_mem_of_tendsto_ultraweak hA_her hr' hr'0 he_proj he_mono
    (fun m ↦ spectralProjGt_inv_mem hA_her hh_mem hh_nn m) h1e_uw
end OrderDensityHelpers

/-- **Non-commutative order-density**: if `A` is an ultraweakly ($\sigma$-weakly) dense
hereditary $C^*$-subalgebra of a concrete von Neumann algebra `M`, then every nonzero
$*$-projection `r ∈ M` dominates a nonzero $*$-projection `p ∈ A` (`StarProjection.ProjLe p r`). -/
theorem noncommutative_order_density {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} {A : NonUnitalStarSubalgebra ℂ M}
    (hA_her : A.IsHereditary) (hA_dense : M.IsUltraweakDense (A : Set M)) {r : M}
    (hr : IsStarProjection r) (hr0 : r ≠ 0) :
    ∃ p : M, IsStarProjection p ∧ p ≠ 0 ∧ StarProjection.ProjLe p r ∧ p ∈ A := by
  obtain ⟨ξ, r', _, hω1, hr', hr'0, hr'_le_r, hr'_le⟩ := exists_support_proj_of_range hr hr0
  let ω := NormalPositiveFunctional.vectorFunctional M ξ
  obtain ⟨hSeq, hh_mem, hh_nn, hh_norm, hω_tend⟩ :=
    exists_approxUnit_seq_tendsto_one hA_her hA_dense ω hω1
  obtain ⟨h, hhA, hh0, _, hh_le⟩ := exists_tsum_nonneg_le_mem hA_her.isClosed hh_mem hh_nn hh_norm
  obtain ⟨p, hp, hp0, hp_le, hpA⟩ := order_density_from_sup hA_her ω hω1 hr' hr'0 hhA hh0 hr'_le
    (one_sub_compress_omega_eq_one ω hω1 hh_nn hh_norm hω_tend hh0 hh_le)
  exact ⟨p, hp, hp0, hp_le.trans hr'_le_r, hpA⟩
end Papers.arxiv_2610_35774
