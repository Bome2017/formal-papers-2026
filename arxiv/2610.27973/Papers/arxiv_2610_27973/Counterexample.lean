module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesa Julin, Giampiero Palatucci, "A
   counterexample to the fractional Michael-Simon inequality", arXiv:2610.27973,
   https://arxiv.org/abs/2610.27973. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27973.InnerCurvature
public import Papers.arxiv_2610_27973.PerimeterEstimates

import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fractional Mean Curvature Bounds on Maximizers and Counterexample to Fractional Michael–Simon

This module formalizes in Lean with standard Lean axioms Step 2, Step 3, and Theorem 2.1 of Julin
and Palatucci: nonnegativity of the fractional mean curvature $H_s^{A_{N,R}} \ge 0$ on $\partial
A_{N,R}$, the dilation identity computing the outer-sphere value $C_{N,R} > 0$, the exact $L^p$
identity for $\|H_s^{A_{N,R}}\|_{L^p(\partial A_{N,R})}^p$, blowup of the perimeter-to-curvature
ratio along the sequence $A_{2k+4,1}$ for $0 < s < (n - 1)/(np)$, and refutation of the fractional
Michael–Simon–Allard inequalities $(\widetilde{\mathrm{MS}})^s_p$ and $(\mathrm{MS})^s_p$.

## Main declarations

* `Papers.arxiv_2610_27973.maximizer_outerCurvature_dilation_eq`: Step 2 outer-sphere constant
  $C_{N,R} > 0$, global boundary nonnegativity $H_s^{A_{N,R}} \ge 0$, and dilation identity
  `n ω_n R^n C_{N,R} = (n - s) P_s(A_{N,R})`.
* `Papers.arxiv_2610_27973.maximizer_fractionalMeanCurvature_lp_eq`: Step 2 exact formula for
  $\int_{\partial A_{N,R}} |H_s^{A_{N,R}}|^p \, d\mathcal{H}^{n-1}$.
* `Papers.arxiv_2610_27973.maximizerConfig`,
  `Papers.arxiv_2610_27973.counterexampleSeq`,
  `Papers.arxiv_2610_27973.counterexample_sequence_blowup`: Theorem 2.1.
* `Papers.arxiv_2610_27973.HasFractionalMSAConstant`,
  `Papers.arxiv_2610_27973.HasFractionalMSA`,
  `Papers.arxiv_2610_27973.HasFractionalMSA.hasFractionalMSAConstant`,
  `Papers.arxiv_2610_27973.not_exists_hasFractionalMSAConstant`,
  `Papers.arxiv_2610_27973.not_exists_hasFractionalMSA`: definitions of
  $(\widetilde{\mathrm{MS}})^s_p$ and $(\mathrm{MS})^s_p$, testing with $u \equiv 1$, and
  non-existence of a uniform constant
  for $0 < s < (n - 1)/(np)$.
* `Papers.arxiv_2610_27973.nonvacuity_counterexample_unit_const`: explicit non-vacuity witness at
  `n = 2`, `p = 1`, `s = 1 / 4` refuting `HasFractionalMSAConstant 2 (1 / 4) 1 1`.

## Source correspondence

* `Julin-Palatucci_MS-fractional.tex`:
  * `\label{fractional_MSA}`, `\label{theMSA2}` (lines 99--134)
  * `\label{teo_controesempio}`, `\label{eq_contro}` (lines 152--166)
  * Step 2: `\label{flow2}`, `\label{eq_compli}` (lines 447--483)
  * Step 3: completion of Theorem 2.1 (lines 485--506)

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_27973

open Bornology Filter MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace NNReal Pointwise Topology

section Counterexample

variable {n : ℕ}

private theorem nontrivial_euclid_cx (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ ?_⟩
  have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) h
  simp at this

private theorem unitBall_volumeReal_pos_cx :
    0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hne : (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty := ⟨0, by simp⟩
  have hpos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isOpen_ball.measure_pos volume hne
  exact ENNReal.toReal_pos hpos.ne' measure_ball_lt_top.ne

private theorem volume_sphere_eq_zero_cx (hn : 1 ≤ n) (ρ : ℝ) :
    volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ) = 0 := by
  have := nontrivial_euclid_cx hn
  have hae := (volume : Measure (EuclideanSpace ℝ (Fin n))).addHaar_closedBall_ae_eq_ball 0 ρ
  have hsub : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ ⊆
      Metric.closedBall 0 ρ \ Metric.ball 0 ρ := fun x hx ↦ ⟨hx.le, not_lt_of_ge hx.ge⟩
  exact measure_mono_null hsub (ae_eq_set.mp hae).1

private theorem integrable_finset_sum_measure_cx {α ι : Type*} [MeasurableSpace α]
    {s : Finset ι} {μ : ι → Measure α} {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_measure_cx {α ι : Type*} [MeasurableSpace α]
    {s : Finset ι} {μ : ι → Measure α} {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : Integrable f (μ a) := hf a (Finset.mem_insert_self a t)
    have hfs : ∀ i ∈ t, Integrable f (μ i) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [MeasureTheory.integral_add_measure hfa (integrable_finset_sum_measure_cx hfs), ih hfs]

private theorem surfaceMeasure_sphere_toReal (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) :
    ((μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (Metric.sphere 0 ρ) Set.univ).toReal =
      (n : ℝ) * ρ ^ (n - 1) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  let E := EuclideanSpace ℝ (Fin n)
  have heq : ((μHE[n - 1] : Measure E).restrict (Metric.sphere 0 ρ)) Set.univ =
      (TauCeti.PDE.surfaceMeasure (Metric.closedBall (0 : E) ρ)) Set.univ := by
    rw [TauCeti.PDE.surfaceMeasure_def,
      TauCeti.PDE.frontier_closedBall_eq_sphere (by omega) 0 hρ]
  rw [heq, TauCeti.PDE.surfaceMeasure_closedBall hn (0 : E) hρ, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hρ.le, Measure.real_def]

private theorem sphere_measure_lt_top_of_sum (hn : 2 ≤ n) {m : ℕ} {ρ : Fin m → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : TauCeti.PDE.IsSmoothBoundedDomain A)
    (hsm_A : TauCeti.PDE.surfaceMeasure A =
      ∑ j : Fin m, (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (Metric.sphere 0 (ρ j)))
    (k : Fin m) :
    ((μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (Metric.sphere 0 (ρ k))) Set.univ < ⊤ := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Fin m → Measure E := fun j ↦
    (μHE[n - 1] : Measure E).restrict (Metric.sphere 0 (ρ j))
  have hsm_lt : TauCeti.PDE.surfaceMeasure A Set.univ < ⊤ :=
    TauCeti.PDE.surfaceMeasure_lt_top hn hA
  have hsum_apply : ∀ s : Finset (Fin m), (∑ i ∈ s, μ i) Set.univ = ∑ i ∈ s, μ i Set.univ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg₂ (· + ·) rfl ih
  rw [hsm_A] at hsm_lt
  change (∑ i : Fin m, μ i) Set.univ < ⊤ at hsm_lt
  rw [hsum_apply] at hsm_lt
  exact lt_of_le_of_lt
    (Finset.single_le_sum (f := fun i : Fin m ↦ μ i Set.univ) (fun _ _ ↦ bot_le)
      (Finset.mem_univ k))
    hsm_lt

/-! ### Step 2: Outer-Sphere Nonlocal Curvature, Nonnegativity, and $L^p$ Identity -/

/-- **Step 2 (Dilation Identity and Boundary Nonnegativity)**: for
`2 ≤ n`, `0 < s < 1`, `4 ≤ N` even, `0 < R`, and any maximizer `r ∈ radialSimplex N R`, the
fractional mean curvature of `A = openSmoothRep r` takes a single strictly positive value `C_NR`
on `Metric.sphere 0 R`, satisfies `0 ≤ H_s^A(x)` at every point `x ∈ frontier A`, and obeys
`n ω_n R^n C_NR = (n - s) P_s(A)`. -/
theorem maximizer_outerCurvature_dilation_eq (hn : 2 ≤ n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {N : ℕ} (hN : 4 ≤ N) (hEven : Even N)
    {R : ℝ} (hR : 0 < R) {r : Fin N → ℝ} (hr : r ∈ radialSimplex N R)
    (hmax : IsMaxOn
      (fun t : Fin N → ℝ ↦
        (MeasureTheory.nonlocalInteraction s (annularSet (n := n) t) (annularSet t)ᶜ).toReal)
      (radialSimplex N R) r) :
    let A : Set (EuclideanSpace ℝ (Fin n)) := openSmoothRep (n := n) r
    let ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    ∃ C_NR : ℝ,
      0 < C_NR ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R,
        TauCeti.PDE.fractionalMeanCurvature s A x = C_NR) ∧
      (∀ x ∈ frontier A, 0 ≤ TauCeti.PDE.fractionalMeanCurvature s A x) ∧
      ((n : ℝ) * ω * R ^ n) * C_NR =
        ((n : ℝ) - s) * (MeasureTheory.nonlocalInteraction s A Aᶜ).toReal := by
  intro A ω
  let E := EuclideanSpace ℝ (Fin n)
  let Ω : Set E := closure A
  obtain ⟨hΩ, hA, hintΩ⟩ := isCompactSmoothDomain_closure_openSmoothRep (n := n) hn hr
  obtain ⟨m, ρ, ε, hm_pos, _, hρ_mono, hρ_pos, _, hρ_last, _, _, hε_last, hfr_A, _, _,
    hsm_A, hnorm_A⟩ :=
    exists_concentricSpheres_of_isMaxOn_radialSimplex (n := n) hn hs0 hs1 (by omega : 2 ≤ N)
      hEven hR hr hmax
  let kLast : Fin m := ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩
  have hρ_kLast : ρ kLast = R := hρ_last hm_pos
  have hε_kLast : ε kLast = 1 := hε_last hm_pos
  let x₀ : E := R • EuclideanSpace.single ⟨0, by omega⟩ 1
  have hx₀_sph : x₀ ∈ Metric.sphere (0 : E) R := by
    have he0 : ‖(EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) : E)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
      simp
    simp [x₀, norm_smul, Real.norm_of_nonneg hR.le, he0]
  let C_NR : ℝ := TauCeti.PDE.fractionalMeanCurvature s A x₀
  have hCNR_sph : ∀ x ∈ Metric.sphere (0 : E) R,
      TauCeti.PDE.fractionalMeanCurvature s A x = C_NR := fun x hx ↦
    TauCeti.PDE.fractionalMeanCurvature_eq_on_sphere_of_radial s
      (fun y z ↦ openSmoothRep_radial (n := n) r) hx hx₀_sph
  have hinner_zero : ∀ j : Fin m, j ≠ kLast → ∀ x ∈ Metric.sphere (0 : E) (ρ j),
      TauCeti.PDE.fractionalMeanCurvature s A x = 0 := by
    intro j hj x hx
    have hj_lt : j < kLast := by
      rw [Fin.lt_def]
      have hne : j.1 ≠ m - 1 := fun h ↦ hj (Fin.ext h)
      have hlt_m : j.1 < m := j.2
      change j.1 < m - 1
      omega
    have hx_fr : x ∈ frontier A := by
      rw [hfr_A, mem_iUnion]
      exact ⟨j, hx⟩
    have hx_ball : x ∈ Metric.ball (0 : E) R := by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hx, ← hρ_kLast]
      exact hρ_mono hj_lt
    exact fractionalMeanCurvature_maximizer_innerSphere_eq_zero hn hs0 hs1 hN hEven hR hr hmax
      ⟨hx_fr, hx_ball⟩
  have hsm_Ω : TauCeti.PDE.surfaceMeasure Ω = TauCeti.PDE.surfaceMeasure A := by
    change TauCeti.PDE.surfaceMeasure Ω = TauCeti.PDE.surfaceMeasure (openSmoothRep (n := n) r)
    rw [← hintΩ, hΩ.surfaceMeasure_interior]
  have hnorm_Ω : TauCeti.PDE.boundaryOutwardUnitNormal Ω =
      TauCeti.PDE.boundaryOutwardUnitNormal A := by
    change TauCeti.PDE.boundaryOutwardUnitNormal Ω =
      TauCeti.PDE.boundaryOutwardUnitNormal (openSmoothRep (n := n) r)
    rw [← hintΩ, TauCeti.PDE.boundaryOutwardUnitNormal_interior]
  have hΩ_ae_A : Ω =ᵐ[volume] A := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · have hsub : Ω \ A ⊆ frontier A := by
        rw [(isOpen_openSmoothRep r).frontier_eq]
      rw [hfr_A] at hsub
      exact measure_mono_null hsub
        (measure_iUnion_null fun k ↦ volume_sphere_eq_zero_cx (by omega) (ρ k))
    · rw [sdiff_eq_empty.mpr subset_closure, measure_empty]
  have hH_Ω_eq_A : (fun y : E ↦ TauCeti.PDE.fractionalMeanCurvature s Ω y) =
      (fun y : E ↦ TauCeti.PDE.fractionalMeanCurvature s A y) :=
    funext fun y ↦ TauCeti.PDE.fractionalMeanCurvature_congr_ae s hΩ_ae_A y
  have hE_Ω_eq_A : (MeasureTheory.nonlocalInteraction s Ω Ωᶜ).toReal =
      (MeasureTheory.nonlocalInteraction s A Aᶜ).toReal :=
    congrArg ENNReal.toReal (MeasureTheory.nonlocalInteraction_congr_ae s hΩ_ae_A hΩ_ae_A.compl)
  have hdil_A : (∫ x, TauCeti.PDE.fractionalMeanCurvature s A x *
      ⟪x, TauCeti.PDE.boundaryOutwardUnitNormal A x⟫_ℝ ∂TauCeti.PDE.surfaceMeasure A) =
      ((n : ℝ) - s) * (MeasureTheory.nonlocalInteraction s A Aᶜ).toReal := by
    have hdil_Ω : (∫ x, (fun y : E ↦ TauCeti.PDE.fractionalMeanCurvature s Ω y) x *
        ⟪x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ ∂TauCeti.PDE.surfaceMeasure Ω) =
        ((n : ℝ) - s) * (MeasureTheory.nonlocalInteraction s Ω Ωᶜ).toReal :=
      TauCeti.PDE.integral_fractionalMeanCurvature_mul_inner_self hn hs0 hs1 hΩ
    rw [hH_Ω_eq_A, hsm_Ω, hnorm_Ω, hE_Ω_eq_A] at hdil_Ω
    exact hdil_Ω
  let μ : Fin m → Measure E := fun j ↦
    (μHE[n - 1] : Measure E).restrict (Metric.sphere 0 (ρ j))
  let F : E → ℝ := fun x ↦
    TauCeti.PDE.fractionalMeanCurvature s A x * ⟪x, TauCeti.PDE.boundaryOutwardUnitNormal A x⟫_ℝ
  have hF_sphere : ∀ j : Fin m, ∀ x ∈ Metric.sphere (0 : E) (ρ j),
      F x = if j = kLast then C_NR * R else 0 := by
    intro j x hx
    dsimp [F]
    split_ifs with hj
    · subst hj
      have hxR : x ∈ Metric.sphere (0 : E) R := hρ_kLast ▸ hx
      rw [hCNR_sph x hxR, hnorm_A kLast x hx, hε_kLast, hρ_kLast, one_mul, inner_smul_right,
        real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hxR]
      have hcalc : R⁻¹ * R ^ 2 = R := by field_simp [hR.ne']
      rw [hcalc]
    · rw [hinner_zero j hj x hx, zero_mul]
  have hF_int : ∀ j : Fin m, Integrable F (μ j) := by
    intro j
    have hμ_fin : IsFiniteMeasure (μ j) := ⟨sphere_measure_lt_top_of_sum hn hA hsm_A j⟩
    have hae : F =ᵐ[μ j] fun _ ↦ if j = kLast then C_NR * R else 0 := by
      filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with x hx
      exact hF_sphere j x hx
    exact (integrable_const _).congr hae.symm
  have hμ_int : ∀ j : Fin m,
      ∫ x, F x ∂(μ j) = if j = kLast then (μ kLast Set.univ).toReal * (C_NR * R) else 0 := by
    intro j
    have hae : F =ᵐ[μ j] fun _ ↦ if j = kLast then C_NR * R else 0 := by
      filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with x hx
      exact hF_sphere j x hx
    rw [integral_congr_ae hae, integral_const, smul_eq_mul]
    split_ifs with hj
    · subst hj; rfl
    · simp
  have hint_eval : ∫ x, F x ∂TauCeti.PDE.surfaceMeasure A =
      ((n : ℝ) * ω * R ^ n) * C_NR := by
    rw [hsm_A, integral_finset_sum_measure_cx fun j _ ↦ hF_int j,
      Finset.sum_eq_single kLast]
    · simp only [hμ_int kLast, ↓reduceIte]
      have harea : (μ kLast Set.univ).toReal = (n : ℝ) * R ^ (n - 1) * ω := by
        dsimp [μ, ω]
        rw [hρ_kLast]
        exact surfaceMeasure_sphere_toReal hn hR
      rw [harea]
      have hRn : R ^ (n - 1) * R = R ^ n := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      calc
        ((n : ℝ) * R ^ (n - 1) * ω) * (C_NR * R)
          = ((n : ℝ) * ω * (R ^ (n - 1) * R)) * C_NR := by ring
        _ = ((n : ℝ) * ω * R ^ n) * C_NR := by rw [hRn]
    · intro j _ hj
      simp [hμ_int j, hj]
    · intro hk
      exact False.elim (hk (Finset.mem_univ kLast))
  have hdil_eq : ((n : ℝ) * ω * R ^ n) * C_NR =
      ((n : ℝ) - s) * (MeasureTheory.nonlocalInteraction s A Aᶜ).toReal :=
    hint_eval.symm.trans hdil_A
  have hω_pos : 0 < ω := unitBall_volumeReal_pos_cx
  have hE_pos : 0 < (MeasureTheory.nonlocalInteraction s A Aᶜ).toReal := by
    obtain ⟨hpos_ball, hge_ball⟩ :=
      ball_energy_le_of_isMaxOn_radialSimplex (n := n) hn hs0 hs1 (by omega : 2 ≤ N) hEven hR hmax
    have heq : (MeasureTheory.nonlocalInteraction s A Aᶜ).toReal =
        (MeasureTheory.nonlocalInteraction s (annularSet (n := n) r) (annularSet r)ᶜ).toReal :=
      congrArg ENNReal.toReal (nonlocalInteraction_openSmoothRep_eq (by omega) s hr)
    rw [heq]
    exact hpos_ball.trans_le hge_ball
  have hns_pos : 0 < (n : ℝ) - s := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hCNR_pos : 0 < C_NR := by
    have hcoeff_pos : 0 < (n : ℝ) * ω * R ^ n := by positivity
    have hrhs_pos : 0 < ((n : ℝ) - s) * (MeasureTheory.nonlocalInteraction s A Aᶜ).toReal :=
      mul_pos hns_pos hE_pos
    by_contra hle
    push Not at hle
    have hnonpos : ((n : ℝ) * ω * R ^ n) * C_NR ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoeff_pos.le hle
    linarith
  have hH_nonneg : ∀ x ∈ frontier A, 0 ≤ TauCeti.PDE.fractionalMeanCurvature s A x := by
    intro x hx
    rw [hfr_A, mem_iUnion] at hx
    rcases hx with ⟨j, hxj⟩
    by_cases hj : j = kLast
    · subst hj
      rw [hCNR_sph x (hρ_kLast ▸ hxj)]
      exact hCNR_pos.le
    · rw [hinner_zero j hj x hxj]
  exact ⟨C_NR, hCNR_pos, hCNR_sph, hH_nonneg, hdil_eq⟩

/-- **Step 2 ($L^p$ Curvature Identity)**: for `2 ≤ n`, `0 < s < 1`,
`4 ≤ N` even, `0 < R`, any maximizer `r ∈ radialSimplex N R`, and `1 ≤ p`,
`∫ x, |H_s^A(x)|^p dσ = ((n - s)^p / ((n ω_n)^{p - 1} R^{n(p - 1) + 1})) P_s(A)^p`. -/
theorem maximizer_fractionalMeanCurvature_lp_eq (hn : 2 ≤ n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {N : ℕ} (hN : 4 ≤ N) (hEven : Even N)
    {R : ℝ} (hR : 0 < R) {r : Fin N → ℝ} (hr : r ∈ radialSimplex N R)
    (hmax : IsMaxOn
      (fun t : Fin N → ℝ ↦
        (MeasureTheory.nonlocalInteraction s (annularSet (n := n) t) (annularSet t)ᶜ).toReal)
      (radialSimplex N R) r)
    {p : ℝ} (hp : 1 ≤ p) :
    let A : Set (EuclideanSpace ℝ (Fin n)) := openSmoothRep (n := n) r
    let ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    ∫ x, |TauCeti.PDE.fractionalMeanCurvature s A x| ^ p ∂TauCeti.PDE.surfaceMeasure A =
      (((n : ℝ) - s) ^ p /
        (((n : ℝ) * ω) ^ (p - 1) * R ^ ((n : ℝ) * (p - 1) + 1))) *
        (MeasureTheory.nonlocalInteraction s A Aᶜ).toReal ^ p := by
  intro A ω
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨_, hA, _⟩ := isCompactSmoothDomain_closure_openSmoothRep (n := n) hn hr
  obtain ⟨C_NR, hCNR_pos, hCNR_sph, _, hdil⟩ :=
    maximizer_outerCurvature_dilation_eq hn hs0 hs1 hN hEven hR hr hmax
  obtain ⟨m, ρ, _, hm_pos, _, hρ_mono, _, _, hρ_last, _, _, _, hfr_A, _, _, hsm_A, _⟩ :=
    exists_concentricSpheres_of_isMaxOn_radialSimplex (n := n) hn hs0 hs1 (by omega : 2 ≤ N)
      hEven hR hr hmax
  let kLast : Fin m := ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩
  have hρ_kLast : ρ kLast = R := hρ_last hm_pos
  have hinner_zero : ∀ j : Fin m, j ≠ kLast → ∀ x ∈ Metric.sphere (0 : E) (ρ j),
      TauCeti.PDE.fractionalMeanCurvature s A x = 0 := by
    intro j hj x hx
    have hj_lt : j < kLast := by
      rw [Fin.lt_def]
      have hne : j.1 ≠ m - 1 := fun h ↦ hj (Fin.ext h)
      have hlt_m : j.1 < m := j.2
      change j.1 < m - 1
      omega
    have hx_fr : x ∈ frontier A := by
      rw [hfr_A, mem_iUnion]
      exact ⟨j, hx⟩
    have hx_ball : x ∈ Metric.ball (0 : E) R := by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hx, ← hρ_kLast]
      exact hρ_mono hj_lt
    exact fractionalMeanCurvature_maximizer_innerSphere_eq_zero hn hs0 hs1 hN hEven hR hr hmax
      ⟨hx_fr, hx_ball⟩
  let μ : Fin m → Measure E := fun j ↦
    (μHE[n - 1] : Measure E).restrict (Metric.sphere 0 (ρ j))
  let G : E → ℝ := fun x ↦ |TauCeti.PDE.fractionalMeanCurvature s A x| ^ p
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hG_sphere : ∀ j : Fin m, ∀ x ∈ Metric.sphere (0 : E) (ρ j),
      G x = if j = kLast then C_NR ^ p else 0 := by
    intro j x hx
    dsimp [G]
    split_ifs with hj
    · subst hj
      rw [hCNR_sph x (hρ_kLast ▸ hx), abs_of_pos hCNR_pos]
    · rw [hinner_zero j hj x hx, abs_zero, Real.zero_rpow hp_pos.ne']
  have hG_int : ∀ j : Fin m, Integrable G (μ j) := by
    intro j
    have hμ_fin : IsFiniteMeasure (μ j) := ⟨sphere_measure_lt_top_of_sum hn hA hsm_A j⟩
    have hae : G =ᵐ[μ j] fun _ ↦ if j = kLast then C_NR ^ p else 0 := by
      filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with x hx
      exact hG_sphere j x hx
    exact (integrable_const _).congr hae.symm
  have hμ_int : ∀ j : Fin m,
      ∫ x, G x ∂(μ j) = if j = kLast then (μ kLast Set.univ).toReal * C_NR ^ p else 0 := by
    intro j
    have hae : G =ᵐ[μ j] fun _ ↦ if j = kLast then C_NR ^ p else 0 := by
      filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with x hx
      exact hG_sphere j x hx
    rw [integral_congr_ae hae, integral_const, smul_eq_mul]
    split_ifs with hj
    · subst hj; rfl
    · simp
  have hint_G : ∫ x, G x ∂TauCeti.PDE.surfaceMeasure A =
      ((n : ℝ) * R ^ (n - 1) * ω) * C_NR ^ p := by
    rw [hsm_A, integral_finset_sum_measure_cx fun j _ ↦ hG_int j,
      Finset.sum_eq_single kLast]
    · simp only [hμ_int kLast, ↓reduceIte]
      have harea : (μ kLast Set.univ).toReal = (n : ℝ) * R ^ (n - 1) * ω := by
        dsimp [μ, ω]
        rw [hρ_kLast]
        exact surfaceMeasure_sphere_toReal hn hR
      rw [harea]
    · intro j _ hj
      simp [hμ_int j, hj]
    · intro hk
      exact False.elim (hk (Finset.mem_univ kLast))
  rw [hint_G]
  have hω_pos : 0 < ω := unitBall_volumeReal_pos_cx
  have ha_pos : 0 < (n : ℝ) * ω := by positivity
  have hns_pos : 0 < (n : ℝ) - s := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let Ps : ℝ := (MeasureTheory.nonlocalInteraction s A Aᶜ).toReal
  have hPs_nonneg : 0 ≤ Ps := ENNReal.toReal_nonneg
  have hdenom_pos : 0 < (n : ℝ) * ω * R ^ n := by positivity
  have hCNR_eq : C_NR = (((n : ℝ) - s) * Ps) / ((n : ℝ) * ω * R ^ n) :=
    (eq_div_iff hdenom_pos.ne').mpr (by linarith [hdil])
  have hCNR_pow : C_NR ^ p =
      (((n : ℝ) - s) ^ p * Ps ^ p) / (((n : ℝ) * ω) ^ p * (R ^ n) ^ p) := by
    rw [hCNR_eq, Real.div_rpow (mul_nonneg hns_pos.le hPs_nonneg) hdenom_pos.le,
      Real.mul_rpow hns_pos.le hPs_nonneg, Real.mul_rpow ha_pos.le (pow_nonneg hR.le n)]
  have ha_split : ((n : ℝ) * ω) ^ p = ((n : ℝ) * ω) ^ (p - 1) * ((n : ℝ) * ω) := by
    have hp_eq : p = (p - 1) + 1 := by ring
    conv_lhs => rw [hp_eq]
    rw [Real.rpow_add ha_pos, Real.rpow_one]
  have hR_split : (R ^ n) ^ p = R ^ (n - 1) * R ^ ((n : ℝ) * (p - 1) + 1) := by
    rw [← Real.rpow_natCast R n, ← Real.rpow_natCast R (n - 1), ← Real.rpow_mul hR.le,
      ← Real.rpow_add hR]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  rw [hCNR_pow, ha_split, hR_split]
  dsimp [Ps]
  have hne1 : ((n : ℝ) * ω) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
  have hne2 : (n : ℝ) * ω ≠ 0 := ha_pos.ne'
  have hne3 : R ^ (n - 1) ≠ 0 := (pow_pos hR _).ne'
  have hne4 : R ^ ((n : ℝ) * (p - 1) + 1) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  field_simp [hne1, hne2, hne3, hne4]

/-! ### Step 3 & Theorem 2.1: Blowup Sequence `A_{2k+4, 1}` -/

/-- Canonical choice of fractional-perimeter maximizer configuration in `radialSimplex N R`
when `2 ≤ n`, `0 < s < 1`, `2 ≤ N` even, and `0 < R` (falling back to `singleBallConfig N R`
outside the valid parameter regime). -/
@[expose] def maximizerConfig (n : ℕ) (s : ℝ) (N : ℕ) (R : ℝ) : Fin N → ℝ :=
  if h : 2 ≤ n ∧ 0 < s ∧ s < 1 ∧ 2 ≤ N ∧ Even N ∧ 0 < R then
    Classical.choose
      (exists_maximizer_radialSimplex (n := n) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
        h.2.2.2.2.2)
  else
    singleBallConfig N R

/-- Unfolding identity for `maximizerConfig`. -/
theorem maximizerConfig_def (n : ℕ) (s : ℝ) (N : ℕ) (R : ℝ) :
    maximizerConfig n s N R =
      if h : 2 ≤ n ∧ 0 < s ∧ s < 1 ∧ 2 ≤ N ∧ Even N ∧ 0 < R then
        Classical.choose
          (exists_maximizer_radialSimplex (n := n) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
            h.2.2.2.2.2)
      else
        singleBallConfig N R :=
  rfl

/-- `maximizerConfig n s N R` belongs to `radialSimplex N R` in the valid parameter range. -/
theorem maximizerConfig_mem_radialSimplex {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {N : ℕ} (hN : 2 ≤ N) (hEven : Even N) {R : ℝ} (hR : 0 < R) :
    maximizerConfig n s N R ∈ radialSimplex N R := by
  have hcond : 2 ≤ n ∧ 0 < s ∧ s < 1 ∧ 2 ≤ N ∧ Even N ∧ 0 < R :=
    ⟨hn, hs0, hs1, hN, hEven, hR⟩
  rw [maximizerConfig_def, dite_eq_left hcond]
  exact (Classical.choose_spec
    (exists_maximizer_radialSimplex (n := n) hn hs0 hs1 hN hEven hR)).1

/-- `maximizerConfig n s N R` maximizes the fractional perimeter on `radialSimplex N R`. -/
theorem maximizerConfig_isMaxOn {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {N : ℕ} (hN : 2 ≤ N) (hEven : Even N) {R : ℝ} (hR : 0 < R) :
    IsMaxOn
      (fun t : Fin N → ℝ ↦
        (MeasureTheory.nonlocalInteraction s (annularSet (n := n) t) (annularSet t)ᶜ).toReal)
      (radialSimplex N R) (maximizerConfig n s N R) := by
  have hcond : 2 ≤ n ∧ 0 < s ∧ s < 1 ∧ 2 ≤ N ∧ Even N ∧ 0 < R :=
    ⟨hn, hs0, hs1, hN, hEven, hR⟩
  rw [maximizerConfig_def, dite_eq_left hcond]
  exact (Classical.choose_spec
    (exists_maximizer_radialSimplex (n := n) hn hs0 hs1 hN hEven hR)).2.1

/-- Counterexample sequence `A_k = A_{2k+4, 1} ⊆ B_1` indexed by `k : ℕ` (corresponding to
even `N = 2k + 4 ≥ 4` at outer radius `R = 1`). -/
@[expose] def counterexampleSeq (n : ℕ) (s : ℝ) (k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  openSmoothRep (n := n) (maximizerConfig n s (2 * k + 4) 1)

/-- Unfolding identity for `counterexampleSeq`. -/
theorem counterexampleSeq_def (n : ℕ) (s : ℝ) (k : ℕ) :
    counterexampleSeq n s k = openSmoothRep (n := n) (maximizerConfig n s (2 * k + 4) 1) :=
  rfl

@[simp]
theorem counterexampleSeq_apply (n : ℕ) (s : ℝ) (k : ℕ) :
    counterexampleSeq n s k = openSmoothRep (n := n) (maximizerConfig n s (2 * k + 4) 1) :=
  rfl

/-- **Theorem 2.1**: for `2 ≤ n`, `1 ≤ p`, and
`0 < s < (n - 1) / (n p)`, the sets `A_k = counterexampleSeq n s k` (`N = 2k + 4`) are smooth
bounded open subsets of `Metric.ball 0 1` whose boundaries consist of at most `2k + 4` concentric
spheres with `H_s^{A_k} ≥ 0` everywhere on `frontier A_k`, strictly positive curvature $L^p$
integral, and `P(A_k)^{(n - 1 - s p)/(n - 1)} / ∫ |H_s^{A_k}|^p dσ → +∞` as `k → ∞`. -/
theorem counterexample_sequence_blowup (hn : 2 ≤ n) {s p : ℝ}
    (hp : 1 ≤ p) (hs0 : 0 < s) (hs_lt : s < ((n : ℝ) - 1) / ((n : ℝ) * p)) :
    (∀ k : ℕ, IsOpen (counterexampleSeq n s k)) ∧
    (∀ k : ℕ, counterexampleSeq n s k ⊆ Metric.ball 0 1) ∧
    (∀ k : ℕ, TauCeti.PDE.IsSmoothBoundedDomain (counterexampleSeq n s k)) ∧
    (∀ k : ℕ, ∃ (m : ℕ) (ρ : Fin m → ℝ),
      m ≤ 2 * k + 4 ∧ StrictMono ρ ∧ (∀ j, 0 < ρ j) ∧
      frontier (counterexampleSeq n s k) = ⋃ j : Fin m, Metric.sphere 0 (ρ j)) ∧
    (∀ k : ℕ, ∀ x ∈ frontier (counterexampleSeq n s k),
      0 ≤ TauCeti.PDE.fractionalMeanCurvature s (counterexampleSeq n s k) x) ∧
    (∀ k : ℕ, 0 < ∫ x, |TauCeti.PDE.fractionalMeanCurvature s (counterexampleSeq n s k) x| ^ p
      ∂TauCeti.PDE.surfaceMeasure (counterexampleSeq n s k)) ∧
    Filter.Tendsto
      (fun k : ℕ ↦
        (TauCeti.perimeter volume ⊤ (counterexampleSeq n s k)).toReal ^
          (((n : ℝ) - 1 - s * p) / ((n : ℝ) - 1)) /
        ∫ x, |TauCeti.PDE.fractionalMeanCurvature s (counterexampleSeq n s k) x| ^ p
          ∂TauCeti.PDE.surfaceMeasure (counterexampleSeq n s k))
      Filter.atTop Filter.atTop := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnp_pos : 0 < (n : ℝ) * p := by positivity
  have hnsp_lt : (n : ℝ) * (s * p) < (n : ℝ) - 1 := by
    have h1 := (lt_div_iff₀ hnp_pos).mp hs_lt
    linarith
  have hsp_lt : s * p < (n : ℝ) - 1 := by
    have hle : 1 * (s * p) ≤ (n : ℝ) * (s * p) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hs0.le (by linarith))
    linarith
  have hs1 : s < 1 := by
    have hle : s * 1 ≤ s * p := mul_le_mul_of_nonneg_left hp hs0.le
    have hns : (n : ℝ) * s < (n : ℝ) - 1 := by nlinarith
    nlinarith
  have hN_ge : ∀ k : ℕ, 4 ≤ 2 * k + 4 := fun k ↦ by omega
  have hN_even : ∀ k : ℕ, Even (2 * k + 4) := fun k ↦ ⟨k + 2, by omega⟩
  have hr_mem : ∀ k : ℕ, maximizerConfig n s (2 * k + 4) 1 ∈ radialSimplex (2 * k + 4) 1 :=
    fun k ↦ maximizerConfig_mem_radialSimplex hn hs0 hs1 (by omega) (hN_even k) zero_lt_one
  have hr_max : ∀ k : ℕ, IsMaxOn
      (fun t : Fin (2 * k + 4) → ℝ ↦
        (MeasureTheory.nonlocalInteraction s (annularSet (n := n) t) (annularSet t)ᶜ).toReal)
      (radialSimplex (2 * k + 4) 1) (maximizerConfig n s (2 * k + 4) 1) :=
    fun k ↦ maximizerConfig_isMaxOn hn hs0 hs1 (by omega) (hN_even k) zero_lt_one
  obtain ⟨c_E, C_E, c_P, hcE_pos, hCE_pos, hcP_pos, hbounds⟩ :=
    exists_maximizer_fractional_and_classical_perimeter_bounds (n := n) hn hs0 hs1
  let ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_pos : 0 < ω := unitBall_volumeReal_pos_cx
  have hns_pos : 0 < (n : ℝ) - s := by linarith
  let K_curv : ℝ := ((n : ℝ) - s) ^ p /
    (((n : ℝ) * ω) ^ (p - 1) * (1 : ℝ) ^ ((n : ℝ) * (p - 1) + 1))
  have hK_pos : 0 < K_curv := by
    dsimp [K_curv]
    rw [Real.one_rpow, mul_one]
    positivity
  have hcurv_eq : ∀ k : ℕ,
      ∫ x, |TauCeti.PDE.fractionalMeanCurvature s (counterexampleSeq n s k) x| ^ p
        ∂TauCeti.PDE.surfaceMeasure (counterexampleSeq n s k) =
      K_curv *
        (MeasureTheory.nonlocalInteraction s (counterexampleSeq n s k)
          (counterexampleSeq n s k)ᶜ).toReal ^ p := by
    intro k
    simpa [counterexampleSeq_def, K_curv, ω] using
      maximizer_fractionalMeanCurvature_lp_eq hn hs0 hs1 (hN_ge k) (hN_even k) zero_lt_one
        (hr_mem k) (hr_max k) hp
  have hcurv_pos : ∀ k : ℕ,
      0 < ∫ x, |TauCeti.PDE.fractionalMeanCurvature s (counterexampleSeq n s k) x| ^ p
        ∂TauCeti.PDE.surfaceMeasure (counterexampleSeq n s k) := by
    intro k
    obtain ⟨hE_lo, _, _, _⟩ :=
      hbounds (hN_ge k) (hN_even k) zero_lt_one (hr_mem k) (hr_max k)
    rw [Real.one_rpow, mul_one] at hE_lo
    have hNk_pos : (0 : ℝ) < (2 * k + 4 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hE_pos : 0 < (MeasureTheory.nonlocalInteraction s (counterexampleSeq n s k)
        (counterexampleSeq n s k)ᶜ).toReal :=
      lt_of_lt_of_le (by positivity) hE_lo
    rw [hcurv_eq k]
    exact mul_pos hK_pos (Real.rpow_pos_of_pos hE_pos p)
  refine ⟨fun k ↦ isOpen_openSmoothRep _, fun k ↦ openSmoothRep_subset_ball (by omega) (hr_mem k),
    fun k ↦ (isCompactSmoothDomain_closure_openSmoothRep (n := n) hn (hr_mem k)).2.1,
    fun k ↦ ?_, fun k ↦ ?_, hcurv_pos, ?_⟩
  · obtain ⟨m, ρ, _, _, hm_le, hρ_mono, hρ_pos, _, _, _, _, _, hfr, _, _, _, _⟩ :=
      exists_concentricSpheres_of_isMaxOn_radialSimplex (n := n) hn hs0 hs1 (by omega)
        (hN_even k) zero_lt_one (hr_mem k) (hr_max k)
    exact ⟨m, ρ, hm_le, hρ_mono, hρ_pos, hfr⟩
  · obtain ⟨_, _, _, hH_nn, _⟩ :=
      maximizer_outerCurvature_dilation_eq hn hs0 hs1 (hN_ge k) (hN_even k) zero_lt_one
        (hr_mem k) (hr_max k)
    exact hH_nn
  · let α : ℝ := ((n : ℝ) - 1 - s * p) / ((n : ℝ) - 1)
    have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
    let γ : ℝ := α - s * p
    have hγ_pos : 0 < γ := by
      have heq : γ = ((n : ℝ) - 1 - (n : ℝ) * (s * p)) / ((n : ℝ) - 1) := by
        dsimp [γ, α]
        field_simp [(by linarith : (n : ℝ) - 1 ≠ 0)]
        ring
      rw [heq]
      exact div_pos (by linarith) (by linarith)
    let C₀ : ℝ := c_P ^ α / (K_curv * C_E ^ p)
    have hC₀_pos : 0 < C₀ := by
      dsimp [C₀]
      positivity
    have hlower : ∀ k : ℕ,
        C₀ * ((2 * k + 4 : ℕ) : ℝ) ^ γ ≤
          (TauCeti.perimeter volume ⊤ (counterexampleSeq n s k)).toReal ^ α /
            ∫ x, |TauCeti.PDE.fractionalMeanCurvature s (counterexampleSeq n s k) x| ^ p
              ∂TauCeti.PDE.surfaceMeasure (counterexampleSeq n s k) := by
      intro k
      obtain ⟨_, hE_hi, hP_lo, _⟩ :=
        hbounds (hN_ge k) (hN_even k) zero_lt_one (hr_mem k) (hr_max k)
      rw [Real.one_rpow, mul_one] at hE_hi
      rw [one_pow, mul_one] at hP_lo
      let Nk : ℝ := ((2 * k + 4 : ℕ) : ℝ)
      have hNk_pos : 0 < Nk := Nat.cast_pos.mpr (by omega)
      have hnum : c_P ^ α * Nk ^ α ≤
          (TauCeti.perimeter volume ⊤ (counterexampleSeq n s k)).toReal ^ α := by
        calc
          c_P ^ α * Nk ^ α = (c_P * Nk) ^ α :=
            (Real.mul_rpow hcP_pos.le hNk_pos.le).symm
          _ ≤ (TauCeti.perimeter volume ⊤ (counterexampleSeq n s k)).toReal ^ α :=
            Real.rpow_le_rpow (by positivity) hP_lo hα_pos.le
      have hden_le : ∫ x, |TauCeti.PDE.fractionalMeanCurvature s (counterexampleSeq n s k) x| ^ p
          ∂TauCeti.PDE.surfaceMeasure (counterexampleSeq n s k) ≤
          (K_curv * C_E ^ p) * Nk ^ (s * p) := by
        rw [hcurv_eq k]
        have hE_nonneg : 0 ≤ (MeasureTheory.nonlocalInteraction s (counterexampleSeq n s k)
            (counterexampleSeq n s k)ᶜ).toReal := ENNReal.toReal_nonneg
        have hEp : (MeasureTheory.nonlocalInteraction s (counterexampleSeq n s k)
            (counterexampleSeq n s k)ᶜ).toReal ^ p ≤ C_E ^ p * Nk ^ (s * p) := by
          calc
            (MeasureTheory.nonlocalInteraction s (counterexampleSeq n s k)
                (counterexampleSeq n s k)ᶜ).toReal ^ p
              ≤ (C_E * Nk ^ s) ^ p :=
                Real.rpow_le_rpow hE_nonneg hE_hi (by linarith)
            _ = C_E ^ p * (Nk ^ s) ^ p :=
                Real.mul_rpow hCE_pos.le (Real.rpow_nonneg hNk_pos.le s)
            _ = C_E ^ p * Nk ^ (s * p) := by
                rw [← Real.rpow_mul hNk_pos.le]
        calc
          K_curv * (MeasureTheory.nonlocalInteraction s (counterexampleSeq n s k)
              (counterexampleSeq n s k)ᶜ).toReal ^ p
            ≤ K_curv * (C_E ^ p * Nk ^ (s * p)) :=
              mul_le_mul_of_nonneg_left hEp hK_pos.le
          _ = (K_curv * C_E ^ p) * Nk ^ (s * p) := by ring
      have hden_pos :
          0 < ∫ x, |TauCeti.PDE.fractionalMeanCurvature s (counterexampleSeq n s k) x| ^ p
            ∂TauCeti.PDE.surfaceMeasure (counterexampleSeq n s k) := hcurv_pos k
      have hdiv_le : (c_P ^ α * Nk ^ α) / ((K_curv * C_E ^ p) * Nk ^ (s * p)) ≤
          (TauCeti.perimeter volume ⊤ (counterexampleSeq n s k)).toReal ^ α /
            ∫ x, |TauCeti.PDE.fractionalMeanCurvature s (counterexampleSeq n s k) x| ^ p
              ∂TauCeti.PDE.surfaceMeasure (counterexampleSeq n s k) :=
        div_le_div₀ (by positivity) hnum hden_pos hden_le
      have hgamma_eq : C₀ * Nk ^ γ =
          (c_P ^ α * Nk ^ α) / ((K_curv * C_E ^ p) * Nk ^ (s * p)) := by
        have hNk_split : Nk ^ α = Nk ^ γ * Nk ^ (s * p) := by
          rw [← Real.rpow_add hNk_pos]
          congr 1
          dsimp [γ]
          ring
        dsimp [C₀]
        rw [hNk_split]
        have hne_sp : Nk ^ (s * p) ≠ 0 := (Real.rpow_pos_of_pos hNk_pos _).ne'
        have hne_KC : K_curv * C_E ^ p ≠ 0 := by positivity
        field_simp [hne_sp, hne_KC]
      exact hgamma_eq ▸ hdiv_le
    have hNk_tendsto : Filter.Tendsto (fun k : ℕ ↦ ((2 * k + 4 : ℕ) : ℝ))
        Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
    have hpow_tendsto : Filter.Tendsto (fun k : ℕ ↦ C₀ * ((2 * k + 4 : ℕ) : ℝ) ^ γ)
        Filter.atTop Filter.atTop :=
      ((tendsto_rpow_atTop hγ_pos).comp hNk_tendsto).const_mul_atTop hC₀_pos
    exact tendsto_atTop_mono hlower hpow_tendsto

/-! ### Fractional Michael–Simon–Allard Inequalities and Refutation -/

/-- The constant-function consequence `(\widetilde{\mathrm{MS}})^s_p` of the
fractional Michael–Simon–Allard inequality with constant `C`:
`P(E)^{(n - 1 - s p)/(n - 1)} ≤ C ∫_{\partial E} |H_s^E|^p d\mathcal{H}^{n-1}` for every
smooth bounded open set `E ⊆ ℝⁿ` with nonempty boundary and `H_s^E ≥ 0` on `frontier E`. -/
def HasFractionalMSAConstant (n : ℕ) (s p C : ℝ) : Prop :=
  ∀ E : Set (EuclideanSpace ℝ (Fin n)),
    TauCeti.PDE.IsSmoothBoundedDomain E →
    (frontier E).Nonempty →
    (∀ x ∈ frontier E, 0 ≤ TauCeti.PDE.fractionalMeanCurvature s E x) →
    (TauCeti.perimeter volume ⊤ E).toReal ^ (((n : ℝ) - 1 - s * p) / ((n : ℝ) - 1)) ≤
      C * ∫ x, |TauCeti.PDE.fractionalMeanCurvature s E x| ^ p ∂TauCeti.PDE.surfaceMeasure E

/-- Unfolding identity for `HasFractionalMSAConstant`. -/
theorem hasFractionalMSAConstant_def (n : ℕ) (s p C : ℝ) :
    HasFractionalMSAConstant n s p C ↔
      ∀ E : Set (EuclideanSpace ℝ (Fin n)),
        TauCeti.PDE.IsSmoothBoundedDomain E →
        (frontier E).Nonempty →
        (∀ x ∈ frontier E, 0 ≤ TauCeti.PDE.fractionalMeanCurvature s E x) →
        (TauCeti.perimeter volume ⊤ E).toReal ^ (((n : ℝ) - 1 - s * p) / ((n : ℝ) - 1)) ≤
          C * ∫ x, |TauCeti.PDE.fractionalMeanCurvature s E x| ^ p ∂TauCeti.PDE.surfaceMeasure E :=
  Iff.rfl

/-- The fractional Michael–Simon–Allard inequality `(\mathrm{MS})^s_p`
with constant `C` across all smooth bounded open sets `E ⊆ ℝⁿ` with nonempty boundary and
`H_s^E ≥ 0` on `frontier E`, and all smooth ambient test functions `u ∈ C^∞(ℝⁿ, ℝ)`. -/
def HasFractionalMSA (n : ℕ) (s p C : ℝ) : Prop :=
  ∀ (E : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ),
    TauCeti.PDE.IsSmoothBoundedDomain E →
    (frontier E).Nonempty →
    (∀ x ∈ frontier E, 0 ≤ TauCeti.PDE.fractionalMeanCurvature s E x) →
    ContDiff ℝ (⊤ : ℕ∞) u →
    (∫ x, |u x| ^ (((n : ℝ) - 1) * p / ((n : ℝ) - 1 - s * p))
        ∂TauCeti.PDE.surfaceMeasure E) ^
      ((1 : ℝ) / (((n : ℝ) - 1) * p / ((n : ℝ) - 1 - s * p))) ≤
    C *
      (∫ x, ∫ y, |u x - u y| ^ p / ‖x - y‖ ^ ((n : ℝ) - 1 + s * p)
          ∂TauCeti.PDE.surfaceMeasure E ∂TauCeti.PDE.surfaceMeasure E +
        ∫ x, |TauCeti.PDE.fractionalMeanCurvature s E x| ^ p * |u x| ^ p
          ∂TauCeti.PDE.surfaceMeasure E) ^ ((1 : ℝ) / p)

/-- Unfolding identity for `HasFractionalMSA`. -/
theorem hasFractionalMSA_def (n : ℕ) (s p C : ℝ) :
    HasFractionalMSA n s p C ↔
      ∀ (E : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ),
        TauCeti.PDE.IsSmoothBoundedDomain E →
        (frontier E).Nonempty →
        (∀ x ∈ frontier E, 0 ≤ TauCeti.PDE.fractionalMeanCurvature s E x) →
        ContDiff ℝ (⊤ : ℕ∞) u →
        (∫ x, |u x| ^ (((n : ℝ) - 1) * p / ((n : ℝ) - 1 - s * p))
            ∂TauCeti.PDE.surfaceMeasure E) ^
          ((1 : ℝ) / (((n : ℝ) - 1) * p / ((n : ℝ) - 1 - s * p))) ≤
        C *
          (∫ x, ∫ y, |u x - u y| ^ p / ‖x - y‖ ^ ((n : ℝ) - 1 + s * p)
              ∂TauCeti.PDE.surfaceMeasure E ∂TauCeti.PDE.surfaceMeasure E +
            ∫ x, |TauCeti.PDE.fractionalMeanCurvature s E x| ^ p * |u x| ^ p
              ∂TauCeti.PDE.surfaceMeasure E) ^ ((1 : ℝ) / p) :=
  Iff.rfl

private theorem interior_closure_of_isSmoothBoundedDomain_cx
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : TauCeti.PDE.IsSmoothBoundedDomain U) :
    interior (closure U) = U := by
  rcases TauCeti.PDE.isSmoothBoundedDomain_iff.mp hU with ⟨hUopen, _, hcharts⟩
  refine Subset.antisymm (fun x hx ↦ ?_) (interior_maximal subset_closure hUopen)
  by_contra hxU
  have hxfr : x ∈ frontier U := ⟨interior_subset hx, by rwa [hUopen.interior_eq]⟩
  obtain ⟨V, φ, hV, hxV, hφ, hφx, hgrad, hchart⟩ := hcharts x hxfr
  have hgrad_at : HasGradientAt φ (gradient φ x) x :=
    (hφ.differentiable (by simp) x).hasGradientAt
  have hd : HasDerivAt (fun t : ℝ ↦ φ (x + t • gradient φ x)) (‖gradient φ x‖ ^ 2) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • gradient φ x) (gradient φ x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (gradient φ x)).const_add x
    have hφ_at : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x))
        (x + (0 : ℝ) • gradient φ x) := by
      simpa using hasGradientAt_iff_hasFDerivAt.mp hgrad_at
    have hcomp : HasDerivAt (fun t : ℝ ↦ φ (x + t • gradient φ x))
        (InnerProductSpace.toDual ℝ _ (gradient φ x) (gradient φ x)) 0 :=
      hφ_at.comp_hasDerivAt 0 hline
    simpa only [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq] using hcomp
  have hpos : 0 < ‖gradient φ x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgrad)
  have hev_open : ∀ᶠ t : ℝ in 𝓝 0, x + t • gradient φ x ∈ V ∩ interior (closure U) := by
    have hcont : Continuous (fun t : ℝ ↦ x + t • gradient φ x) := by fun_prop
    have hxmem : (fun t : ℝ ↦ x + t • gradient φ x) 0 ∈ V ∩ interior (closure U) := by
      simpa using ⟨hxV, hx⟩
    exact hcont.continuousAt.preimage_mem_nhds ((hV.inter isOpen_interior).mem_nhds hxmem)
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), φ x < φ (x + t • gradient φ x) := by
    filter_upwards [hd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hpos),
      self_mem_nhdsWithin] with t ht ht_pos
    rw [mem_Ioi] at ht_pos
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at ht
    have hdiff_pos : 0 < φ (x + t • gradient φ x) - φ x := by
      have hmul := mul_pos ht_pos ht
      rwa [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
    linarith
  have hev_both : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (x + t • gradient φ x ∈ V ∩ interior (closure U)) ∧
      φ x < φ (x + t • gradient φ x) :=
    (hev_open.filter_mono nhdsWithin_le_nhds).and hev_pos
  obtain ⟨t, ⟨⟨htV, ht_int⟩, ht_φ⟩, _⟩ := (hev_both.and self_mem_nhdsWithin).exists
  rw [hφx] at ht_φ
  have hW : IsOpen (V ∩ {y | 0 < φ y}) :=
    hV.inter (isOpen_lt continuous_const hφ.continuous)
  obtain ⟨z, ⟨hzV, hzφ⟩, hzU⟩ := mem_closure_iff.mp (interior_subset ht_int) _ hW ⟨htV, ht_φ⟩
  have hzφ' : φ z < 0 := (Set.ext_iff.mp hchart z |>.mp ⟨hzV, hzU⟩).2
  change 0 < φ z at hzφ
  linarith

/-- Testing `(\mathrm{MS})^s_p` (`HasFractionalMSA n s p C`) with the constant function `u ≡ 1`
yields `(\widetilde{\mathrm{MS}})^s_p` (`HasFractionalMSAConstant n s p (C ^ p)`). -/
theorem HasFractionalMSA.hasFractionalMSAConstant {n : ℕ} (hn : 2 ≤ n)
    {s p C : ℝ} (hp : 1 ≤ p) (hsp : s * p < (n : ℝ) - 1) (hC : 0 ≤ C)
    (h : HasFractionalMSA n s p C) :
    HasFractionalMSAConstant n s p (C ^ p) := by
  intro E hE hfr_ne hH_nn
  let Ω : Set (EuclideanSpace ℝ (Fin n)) := closure E
  have hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω :=
    TauCeti.PDE.IsCompactSmoothDomain.of_isSmoothBoundedDomain hE
  have hintΩ : interior Ω = E :=
    interior_closure_of_isSmoothBoundedDomain_cx hE
  have hvol_fr : volume (frontier E) = 0 := by
    have hlt : μHE[n - 1] (frontier E) < ⊤ := by
      simpa [TauCeti.PDE.surfaceMeasure_def] using TauCeti.PDE.surfaceMeasure_lt_top hn hE
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume n]
    exact (Measure.euclideanHausdorffMeasure_zero_or_top (by omega : n - 1 < n) (frontier E))
      |>.resolve_right hlt.ne
  have hE_ae_Ω : E =ᵐ[volume] Ω := by
    rw [ae_eq_set]
    refine ⟨by rw [sdiff_eq_empty.mpr subset_closure, measure_empty], ?_⟩
    have hsub : Ω \ E ⊆ frontier E := by
      rw [hE.isOpen.frontier_eq]
    exact measure_mono_null hsub hvol_fr
  have hper_eq : (TauCeti.perimeter volume ⊤ E).toReal =
      ((TauCeti.PDE.surfaceMeasure E) Set.univ).toReal := by
    have h1 : TauCeti.perimeter volume ⊤ E = TauCeti.perimeter volume ⊤ Ω :=
      TauCeti.perimeter_congr_ae (ae_restrict_of_ae hE_ae_Ω)
    rw [h1, TauCeti.PDE.perimeter_eq_surfaceMeasure hn hΩ, hintΩ]
  have htest := h E (fun _ ↦ 1) hE hfr_ne hH_nn contDiff_const
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hn1_pos : 0 < (n : ℝ) - 1 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hdenom_pos : 0 < (n : ℝ) - 1 - s * p := by linarith
  let q : ℝ := ((n : ℝ) - 1) * p / ((n : ℝ) - 1 - s * p)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hlhs_eq : (∫ x, |(1 : ℝ)| ^ q ∂TauCeti.PDE.surfaceMeasure E) ^ ((1 : ℝ) / q) =
      (TauCeti.perimeter volume ⊤ E).toReal ^ ((1 : ℝ) / q) := by
    simp [abs_one, Real.one_rpow, Measure.real_def, hper_eq]
  have hdouble_zero :
      (∫ x, ∫ y, |(1 : ℝ) - 1| ^ p / ‖x - y‖ ^ ((n : ℝ) - 1 + s * p)
        ∂TauCeti.PDE.surfaceMeasure E ∂TauCeti.PDE.surfaceMeasure E) = 0 := by
    simp [abs_zero, Real.zero_rpow hp_pos.ne']
  have hsing_eq :
      (∫ x, |TauCeti.PDE.fractionalMeanCurvature s E x| ^ p * |(1 : ℝ)| ^ p
        ∂TauCeti.PDE.surfaceMeasure E) =
      ∫ x, |TauCeti.PDE.fractionalMeanCurvature s E x| ^ p ∂TauCeti.PDE.surfaceMeasure E := by
    simp [abs_one, Real.one_rpow]
  rw [hlhs_eq, hdouble_zero, zero_add, hsing_eq] at htest
  let Pval : ℝ := (TauCeti.perimeter volume ⊤ E).toReal
  let Ival : ℝ :=
    ∫ x, |TauCeti.PDE.fractionalMeanCurvature s E x| ^ p ∂TauCeti.PDE.surfaceMeasure E
  have hP_nn : 0 ≤ Pval := ENNReal.toReal_nonneg
  have hI_nn : 0 ≤ Ival := integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hP_nn _) htest hp_pos.le
  rw [← Real.rpow_mul hP_nn,
    Real.mul_rpow hC (Real.rpow_nonneg hI_nn _),
    ← Real.rpow_mul hI_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hrpow
  have hexp_eq : (1 : ℝ) / q * p = ((n : ℝ) - 1 - s * p) / ((n : ℝ) - 1) := by
    dsimp [q]
    field_simp [hn1_pos.ne', hp_pos.ne', hdenom_pos.ne']
  rwa [hexp_eq] at hrpow

/-- Refutation of `(\widetilde{\mathrm{MS}})^s_p`: for `2 ≤ n`, `1 ≤ p`, and
`0 < s < (n - 1) / (n p)`, there is no constant `C : ℝ` for which `HasFractionalMSAConstant n s p C`
holds across all smooth bounded open sets with `H_s^E ≥ 0`. -/
theorem not_exists_hasFractionalMSAConstant {n : ℕ} (hn : 2 ≤ n) {s p : ℝ}
    (hp : 1 ≤ p) (hs0 : 0 < s) (hs_lt : s < ((n : ℝ) - 1) / ((n : ℝ) * p)) :
    ¬ ∃ C : ℝ, HasFractionalMSAConstant n s p C := by
  rintro ⟨C, hC⟩
  obtain ⟨_, _, hsmooth, _, hH_nn, hI_pos, htendsto⟩ :=
    counterexample_sequence_blowup hn hp hs0 hs_lt
  have hle_C : ∀ k : ℕ,
      (TauCeti.perimeter volume ⊤ (counterexampleSeq n s k)).toReal ^
        (((n : ℝ) - 1 - s * p) / ((n : ℝ) - 1)) /
      ∫ x, |TauCeti.PDE.fractionalMeanCurvature s (counterexampleSeq n s k) x| ^ p
        ∂TauCeti.PDE.surfaceMeasure (counterexampleSeq n s k) ≤ C := by
    intro k
    have hfr_ne : (frontier (counterexampleSeq n s k)).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      have hsm0 : TauCeti.PDE.surfaceMeasure (counterexampleSeq n s k) = 0 := by
        rw [TauCeti.PDE.surfaceMeasure_def, hemp, Measure.restrict_empty]
      have hI0 := hI_pos k
      rw [hsm0, integral_zero_measure] at hI0
      exact lt_irrefl 0 hI0
    exact (div_le_iff₀ (hI_pos k)).mpr (hC _ (hsmooth k) hfr_ne (hH_nn k))
  obtain ⟨k, hk⟩ := (htendsto.eventually (eventually_gt_atTop C)).exists
  exact not_lt_of_ge (hle_C k) hk

/-- Refutation of the fractional Michael–Simon–Allard inequality `(\mathrm{MS})^s_p`: for `2 ≤
n`, `1 ≤ p`, and `0 < s < (n - 1) / (n p)`, there is no
constant `C : ℝ` for which `HasFractionalMSA n s p C` holds across all smooth bounded open sets
with `H_s^E ≥ 0`. -/
theorem not_exists_hasFractionalMSA {n : ℕ} (hn : 2 ≤ n) {s p : ℝ}
    (hp : 1 ≤ p) (hs0 : 0 < s) (hs_lt : s < ((n : ℝ) - 1) / ((n : ℝ) * p)) :
    ¬ ∃ C : ℝ, HasFractionalMSA n s p C := by
  rintro ⟨C, hC⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnp_pos : 0 < (n : ℝ) * p := by positivity
  have hnsp_lt : (n : ℝ) * (s * p) < (n : ℝ) - 1 := by
    have h1 := (lt_div_iff₀ hnp_pos).mp hs_lt
    linarith
  have hsp : s * p < (n : ℝ) - 1 := by
    have hle : 1 * (s * p) ≤ (n : ℝ) * (s * p) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hs0.le (by linarith))
    linarith
  have hC_nn : HasFractionalMSA n s p (max C 0) := by
    intro E u hE hfr hH hu
    refine (hC E u hE hfr hH hu).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg
      (add_nonneg
        (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
          div_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (norm_nonneg _) _))
        (integral_nonneg fun _ ↦
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) p)))
      _)
  exact not_exists_hasFractionalMSAConstant hn hp hs0 hs_lt
    ⟨(max C 0) ^ p, hC_nn.hasFractionalMSAConstant hn hp hsp (le_max_right C 0)⟩

/-- Explicit non-vacuity witness at `n = 2`, `p = 1`, `s = 1 / 4`: there exists `k : ℕ` for which
`E = counterexampleSeq 2 (1 / 4) k` is a smooth bounded open subset of `Metric.ball 0 1` with
nonempty boundary and `0 ≤ H_{1/4}^E` everywhere on `frontier E`, violating
`HasFractionalMSAConstant 2 (1 / 4) 1 1`. -/
theorem nonvacuity_counterexample_unit_const :
    ∃ k : ℕ,
      let E := counterexampleSeq 2 (1 / 4) k
      TauCeti.PDE.IsSmoothBoundedDomain E ∧
      E ⊆ Metric.ball 0 1 ∧
      (frontier E).Nonempty ∧
      (∀ x ∈ frontier E, 0 ≤ TauCeti.PDE.fractionalMeanCurvature (1 / 4) E x) ∧
      (1 : ℝ) *
        ∫ x, |TauCeti.PDE.fractionalMeanCurvature (1 / 4) E x| ^ (1 : ℝ)
          ∂TauCeti.PDE.surfaceMeasure E <
      (TauCeti.perimeter volume ⊤ E).toReal ^
        (((2 : ℝ) - 1 - (1 / 4 : ℝ) * 1) / ((2 : ℝ) - 1)) := by
  have hs_lt : (1 / 4 : ℝ) < ((2 : ℝ) - 1) / ((2 : ℝ) * 1) := by norm_num
  obtain ⟨_, hsub, hsmooth, _, hH_nn, hI_pos, htendsto⟩ :=
    counterexample_sequence_blowup (n := 2) (by norm_num) (p := 1) le_rfl (by norm_num) hs_lt
  obtain ⟨k, hk⟩ := (htendsto.eventually (eventually_gt_atTop (1 : ℝ))).exists
  refine ⟨k, hsmooth k, hsub k, ?_, hH_nn k, ?_⟩
  · by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hsm0 : TauCeti.PDE.surfaceMeasure (counterexampleSeq 2 (1 / 4) k) = 0 := by
      rw [TauCeti.PDE.surfaceMeasure_def, hemp, Measure.restrict_empty]
    have hI0 := hI_pos k
    rw [hsm0, integral_zero_measure] at hI0
    exact lt_irrefl 0 hI0
  · simpa using (lt_div_iff₀ (hI_pos k)).mp hk

end Counterexample

end arxiv_2610_27973

end Papers
