module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Pabon, Johannes Köhler, Revant
   Kasichainula, Marco Pavone, "Full-Order Safety for Nonlinear Reduced-Order MPC",
   arXiv:2610.19250 (v1), https://arxiv.org/abs/2610.19250v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19250.ErrorCertificate

import Mathlib.Analysis.ODE.Gronwall

/-!
# Radius-Dependent CoRE Certificates

Formalizes Corollary 2 of Luis Pabon, Johannes Köhler, Revant Kasichainula,
and Marco Pavone, *Full-Order Safety for Nonlinear Reduced-Order MPC* (`arXiv:2610.19250v1`):
radius-dependent comparison certificates under uniform local Lipschitz regularity on compact
$\mathcal{Z} \times \mathcal{U}$ (`core_certificate_radius_dependent_of_nonneg`,
`core_certificate_radius_dependent`, and `core_certificate_radius_dependent_of_locallyLipschitzOn`).

## Main declarations

* `Papers.arxiv_2610_19250.core_certificate_radius_dependent_of_nonneg`,
  `Papers.arxiv_2610_19250.core_certificate_radius_dependent`,
  `Papers.arxiv_2610_19250.core_certificate_radius_dependent_of_locallyLipschitzOn`.

## Source correspondence

* `arxiv_source.tex` (`arXiv:2610.19250v1`), Section III-B
  `\label{sec:core_cert}` (Corollary 2 `\label{cor:radius}`).

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2610_19250
open Matrix Set
open scoped InnerProductSpace NNReal

/-! ### 1. Radius-Dependent Comparison Certificates -/
section RadiusDependentCertificate

variable {X Z U : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [InnerProductSpace ℝ Z] in
private lemma exists_rateMatrix_abs_bound_of_isCompact [TopologicalSpace U]
    {ZSet : Set Z} {USet : Set U} {D : Set (Fin 2 → ℝ)} (R : ℝ)
    {μParR γParPerpR γPerpParR μPerpR : Z → U → (Fin 2 → ℝ) → ℝ}
    (hZ : IsCompact ZSet) (hU : IsCompact USet) (hD : IsClosed D)
    (hμPar : ContinuousOn (fun p : (Z × U) × (Fin 2 → ℝ) ↦ μParR p.1.1 p.1.2 p.2)
      ((ZSet ×ˢ USet) ×ˢ D))
    (hγParPerp : ContinuousOn (fun p : (Z × U) × (Fin 2 → ℝ) ↦ γParPerpR p.1.1 p.1.2 p.2)
      ((ZSet ×ˢ USet) ×ˢ D))
    (hγPerpPar : ContinuousOn (fun p : (Z × U) × (Fin 2 → ℝ) ↦ γPerpParR p.1.1 p.1.2 p.2)
      ((ZSet ×ˢ USet) ×ˢ D))
    (hμPerp : ContinuousOn (fun p : (Z × U) × (Fin 2 → ℝ) ↦ μPerpR p.1.1 p.1.2 p.2)
      ((ZSet ×ˢ USet) ×ˢ D)) :
    ∃ B ≥ 0, ∀ z ∈ ZSet, ∀ u ∈ USet, ∀ w ∈ D ∩ Metric.closedBall (0 : Fin 2 → ℝ) R, ∀ i j,
      |rateMatrix (fun z' u' ↦ μParR z' u' w) (fun z' u' ↦ γParPerpR z' u' w)
        (fun z' u' ↦ γPerpParR z' u' w) (fun z' u' ↦ μPerpR z' u' w) z u i j| ≤ B := by
  let S : Set (Fin 2 → ℝ) := D ∩ Metric.closedBall (0 : Fin 2 → ℝ) R
  let K : Set ((Z × U) × (Fin 2 → ℝ)) := (ZSet ×ˢ USet) ×ˢ S
  have hK : IsCompact K :=
    (hZ.prod hU).prod ((isCompact_closedBall (0 : Fin 2 → ℝ) R).inter_left hD)
  have hKsub : K ⊆ (ZSet ×ˢ USet) ×ˢ D := Set.prod_mono Subset.rfl Set.inter_subset_left
  let g : (Z × U) × (Fin 2 → ℝ) → ℝ := fun p ↦ |μParR p.1.1 p.1.2 p.2| +
    |γParPerpR p.1.1 p.1.2 p.2| + |γPerpParR p.1.1 p.1.2 p.2| + |μPerpR p.1.1 p.1.2 p.2|
  have hg : ContinuousOn g K :=
    (((continuous_abs.comp_continuousOn (hμPar.mono hKsub)).add
      (continuous_abs.comp_continuousOn (hγParPerp.mono hKsub))).add
      (continuous_abs.comp_continuousOn (hγPerpPar.mono hKsub))).add
      (continuous_abs.comp_continuousOn (hμPerp.mono hKsub))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg
  refine ⟨max C 0, le_max_right C 0, fun z hz u hu w hw i j ↦ ?_⟩
  have hle : g ((z, u), w) ≤ max C 0 :=
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hC ((z, u), w) ⟨⟨hz, hu⟩, hw⟩).trans
      (le_max_left C 0))
  dsimp only [g] at hle
  have h00 := abs_nonneg (μParR z u w); have h01 := abs_nonneg (γParPerpR z u w)
  have h10 := abs_nonneg (γPerpParR z u w); have h11 := abs_nonneg (μPerpR z u w)
  fin_cases i <;> fin_cases j
  · change |μParR z u w| ≤ max C 0; linarith
  · change |γParPerpR z u w| ≤ max C 0; linarith
  · change |γPerpParR z u w| ≤ max C 0; linarith
  · change |μPerpR z u w| ≤ max C 0; linarith

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [InnerProductSpace ℝ Z] in
private lemma exists_comparisonRHS_lipschitz_of_domain [TopologicalSpace U]
    {ZSet : Set Z} {USet : Set U} {D : Set (Fin 2 → ℝ)} {R : ℝ} (hR : 0 ≤ R)
    {μParR γParPerpR γPerpParR μPerpR bParR bPerpR : Z → U → (Fin 2 → ℝ) → ℝ}
    (hZ : IsCompact ZSet) (hU : IsCompact USet) (hD : IsClosed D)
    (hμPar_cont : ContinuousOn (fun p : (Z × U) × (Fin 2 → ℝ) ↦ μParR p.1.1 p.1.2 p.2)
      ((ZSet ×ˢ USet) ×ˢ D))
    (hγParPerp_cont : ContinuousOn (fun p : (Z × U) × (Fin 2 → ℝ) ↦ γParPerpR p.1.1 p.1.2 p.2)
      ((ZSet ×ˢ USet) ×ˢ D))
    (hγPerpPar_cont : ContinuousOn (fun p : (Z × U) × (Fin 2 → ℝ) ↦ γPerpParR p.1.1 p.1.2 p.2)
      ((ZSet ×ˢ USet) ×ˢ D))
    (hμPerp_cont : ContinuousOn (fun p : (Z × U) × (Fin 2 → ℝ) ↦ μPerpR p.1.1 p.1.2 p.2)
      ((ZSet ×ˢ USet) ×ˢ D))
    (hμPar_lip : ∃ L : ℝ≥0, ∀ z ∈ ZSet, ∀ u ∈ USet,
      LipschitzOnWith L (μParR z u) (D ∩ Metric.closedBall (0 : Fin 2 → ℝ) R))
    (hγParPerp_lip : ∃ L : ℝ≥0, ∀ z ∈ ZSet, ∀ u ∈ USet,
      LipschitzOnWith L (γParPerpR z u) (D ∩ Metric.closedBall (0 : Fin 2 → ℝ) R))
    (hγPerpPar_lip : ∃ L : ℝ≥0, ∀ z ∈ ZSet, ∀ u ∈ USet,
      LipschitzOnWith L (γPerpParR z u) (D ∩ Metric.closedBall (0 : Fin 2 → ℝ) R))
    (hμPerp_lip : ∃ L : ℝ≥0, ∀ z ∈ ZSet, ∀ u ∈ USet,
      LipschitzOnWith L (μPerpR z u) (D ∩ Metric.closedBall (0 : Fin 2 → ℝ) R))
    (hbPar_lip : ∃ L : ℝ≥0, ∀ z ∈ ZSet, ∀ u ∈ USet,
      LipschitzOnWith L (bParR z u) (D ∩ Metric.closedBall (0 : Fin 2 → ℝ) R))
    (hbPerp_lip : ∃ L : ℝ≥0, ∀ z ∈ ZSet, ∀ u ∈ USet,
      LipschitzOnWith L (bPerpR z u) (D ∩ Metric.closedBall (0 : Fin 2 → ℝ) R)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ ZSet, ∀ u ∈ USet,
      ∀ w ∈ D ∩ Metric.closedBall (0 : Fin 2 → ℝ) R,
      ∀ w' ∈ D ∩ Metric.closedBall (0 : Fin 2 → ℝ) R, w ≤ w' → ∀ i,
        (rateMatrix (fun z' u' ↦ μParR z' u' w') (fun z' u' ↦ γParPerpR z' u' w')
            (fun z' u' ↦ γPerpParR z' u' w') (fun z' u' ↦ μPerpR z' u' w') z u *ᵥ w' +
          forcingVec (fun z' u' ↦ bParR z' u' w') (fun z' u' ↦ bPerpR z' u' w') z u) i -
        (rateMatrix (fun z' u' ↦ μParR z' u' w) (fun z' u' ↦ γParPerpR z' u' w)
            (fun z' u' ↦ γPerpParR z' u' w) (fun z' u' ↦ μPerpR z' u' w) z u *ᵥ w +
          forcingVec (fun z' u' ↦ bParR z' u' w) (fun z' u' ↦ bPerpR z' u' w) z u) i ≤
        L * ∑ j, (w' j - w j) := by
  obtain ⟨B, hB, hBbdd⟩ := exists_rateMatrix_abs_bound_of_isCompact R hZ hU hD
    hμPar_cont hγParPerp_cont hγPerpPar_cont hμPerp_cont
  obtain ⟨L00, hL00⟩ := hμPar_lip; obtain ⟨L01, hL01⟩ := hγParPerp_lip
  obtain ⟨L10, hL10⟩ := hγPerpPar_lip; obtain ⟨L11, hL11⟩ := hμPerp_lip
  obtain ⟨Lb0, hLb0⟩ := hbPar_lip; obtain ⟨Lb1, hLb1⟩ := hbPerp_lip
  let LM : ℝ := max (max (L00 : ℝ) L01) (max (L10 : ℝ) L11)
  let Lb : ℝ := max (Lb0 : ℝ) Lb1
  have hLM_nn : 0 ≤ LM :=
    le_trans (NNReal.coe_nonneg L00) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hLb_nn : 0 ≤ Lb := le_trans (NNReal.coe_nonneg Lb0) (le_max_left _ _)
  refine ⟨2 * LM * R + 2 * B + Lb, by positivity, fun z hz u hu w hw w' hw' hle i ↦ ?_⟩
  let sumD : ℝ := ∑ k : Fin 2, (w' k - w k)
  have hsumD_nn : 0 ≤ sumD := Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (hle k)
  have hdist_le : dist w' w ≤ sumD := by
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hsumD_nn]
    intro k
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hle k))]
    exact Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr (hle j)) (Finset.mem_univ k)
  have hcomp_le {f : (Fin 2 → ℝ) → ℝ} {Lf : ℝ≥0}
      (hf : LipschitzOnWith Lf f (D ∩ Metric.closedBall (0 : Fin 2 → ℝ) R)) :
      |f w' - f w| ≤ (Lf : ℝ) * sumD := by
    rw [← Real.dist_eq]
    exact (hf.dist_le_mul w' hw' w hw).trans
      (mul_le_mul_of_nonneg_left hdist_le (NNReal.coe_nonneg _))
  have hMdiff : ∀ j, |rateMatrix (fun z' u' ↦ μParR z' u' w') (fun z' u' ↦ γParPerpR z' u' w')
      (fun z' u' ↦ γPerpParR z' u' w') (fun z' u' ↦ μPerpR z' u' w') z u i j -
      rateMatrix (fun z' u' ↦ μParR z' u' w) (fun z' u' ↦ γParPerpR z' u' w)
      (fun z' u' ↦ γPerpParR z' u' w) (fun z' u' ↦ μPerpR z' u' w) z u i j| ≤ LM * sumD := by
    intro j
    fin_cases i <;> fin_cases j
    · exact (hcomp_le (hL00 z hz u hu)).trans (mul_le_mul_of_nonneg_right
        (show (L00 : ℝ) ≤ LM from (le_max_left _ _).trans (le_max_left _ _)) hsumD_nn)
    · exact (hcomp_le (hL01 z hz u hu)).trans (mul_le_mul_of_nonneg_right
        (show (L01 : ℝ) ≤ LM from (le_max_right _ _).trans (le_max_left _ _)) hsumD_nn)
    · exact (hcomp_le (hL10 z hz u hu)).trans (mul_le_mul_of_nonneg_right
        (show (L10 : ℝ) ≤ LM from (le_max_left _ _).trans (le_max_right _ _)) hsumD_nn)
    · exact (hcomp_le (hL11 z hz u hu)).trans (mul_le_mul_of_nonneg_right
        (show (L11 : ℝ) ≤ LM from (le_max_right _ _).trans (le_max_right _ _)) hsumD_nn)
  have hbdiff : |forcingVec (fun z' u' ↦ bParR z' u' w') (fun z' u' ↦ bPerpR z' u' w') z u i -
      forcingVec (fun z' u' ↦ bParR z' u' w) (fun z' u' ↦ bPerpR z' u' w) z u i| ≤ Lb * sumD := by
    fin_cases i
    · exact (hcomp_le (hLb0 z hz u hu)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hsumD_nn)
    · exact (hcomp_le (hLb1 z hz u hu)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hsumD_nn)
  have hw'_bd : ∀ j, |w' j| ≤ R := fun j ↦ by
    have hw'_ball : ‖w'‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hw'.2
    exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm w' j).trans hw'_ball
  have hterm : ∀ j, rateMatrix (fun z' u' ↦ μParR z' u' w') (fun z' u' ↦ γParPerpR z' u' w')
        (fun z' u' ↦ γPerpParR z' u' w') (fun z' u' ↦ μPerpR z' u' w') z u i j * w' j -
      rateMatrix (fun z' u' ↦ μParR z' u' w) (fun z' u' ↦ γParPerpR z' u' w)
        (fun z' u' ↦ γPerpParR z' u' w) (fun z' u' ↦ μPerpR z' u' w) z u i j * w j ≤
      (LM * R + B) * sumD := by
    intro j
    have hsplit : rateMatrix (fun z' u' ↦ μParR z' u' w') (fun z' u' ↦ γParPerpR z' u' w')
          (fun z' u' ↦ γPerpParR z' u' w') (fun z' u' ↦ μPerpR z' u' w') z u i j * w' j -
        rateMatrix (fun z' u' ↦ μParR z' u' w) (fun z' u' ↦ γParPerpR z' u' w)
          (fun z' u' ↦ γPerpParR z' u' w) (fun z' u' ↦ μPerpR z' u' w) z u i j * w j =
        (rateMatrix (fun z' u' ↦ μParR z' u' w') (fun z' u' ↦ γParPerpR z' u' w')
          (fun z' u' ↦ γPerpParR z' u' w') (fun z' u' ↦ μPerpR z' u' w') z u i j -
         rateMatrix (fun z' u' ↦ μParR z' u' w) (fun z' u' ↦ γParPerpR z' u' w)
          (fun z' u' ↦ γPerpParR z' u' w) (fun z' u' ↦ μPerpR z' u' w) z u i j) * w' j +
        rateMatrix (fun z' u' ↦ μParR z' u' w) (fun z' u' ↦ γParPerpR z' u' w)
          (fun z' u' ↦ γPerpParR z' u' w) (fun z' u' ↦ μPerpR z' u' w) z u i j * (w' j - w j) := by
      ring
    have h1 : (rateMatrix (fun z' u' ↦ μParR z' u' w') (fun z' u' ↦ γParPerpR z' u' w')
          (fun z' u' ↦ γPerpParR z' u' w') (fun z' u' ↦ μPerpR z' u' w') z u i j -
        rateMatrix (fun z' u' ↦ μParR z' u' w) (fun z' u' ↦ γParPerpR z' u' w)
          (fun z' u' ↦ γPerpParR z' u' w) (fun z' u' ↦ μPerpR z' u' w) z u i j) * w' j ≤
        LM * R * sumD :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le
        ((mul_le_mul (hMdiff j) (hw'_bd j) (abs_nonneg _) (mul_nonneg hLM_nn hsumD_nn)).trans_eq
          (by ring)))
    have h2 : rateMatrix (fun z' u' ↦ μParR z' u' w) (fun z' u' ↦ γParPerpR z' u' w)
          (fun z' u' ↦ γPerpParR z' u' w) (fun z' u' ↦ μPerpR z' u' w) z u i j * (w' j - w j) ≤
        B * sumD :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le (by
        rw [abs_of_nonneg (sub_nonneg.mpr (hle j))]
        exact mul_le_mul (hBbdd z hz u hu w hw i j)
          (Finset.single_le_sum (fun k _ ↦ sub_nonneg.mpr (hle k)) (Finset.mem_univ j))
          (sub_nonneg.mpr (hle j)) hB))
    linarith
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  have hsum_le : ∑ j : Fin 2,
      (rateMatrix (fun z' u' ↦ μParR z' u' w') (fun z' u' ↦ γParPerpR z' u' w')
          (fun z' u' ↦ γPerpParR z' u' w') (fun z' u' ↦ μPerpR z' u' w') z u i j * w' j -
        rateMatrix (fun z' u' ↦ μParR z' u' w) (fun z' u' ↦ γParPerpR z' u' w)
          (fun z' u' ↦ γPerpParR z' u' w) (fun z' u' ↦ μPerpR z' u' w) z u i j * w j) ≤
      2 * (LM * R + B) * sumD := by
    have h2 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) ↦ hterm j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at h2
    exact h2.trans_eq (mul_assoc 2 (LM * R + B) sumD).symm
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
  exact (add_le_add hsum_le ((le_abs_self _).trans hbdiff)).trans_eq (by dsimp only [sumD]; ring)

/-- **Radius-dependent CoRE certificate on the nonnegative orthant**: when $\rho(t) \ge 0$ is
already satisfied on $[t_0, t_1)$, continuity of $M$, uniform-in-$(z, u) \in \mathcal{Z} \times
\mathcal{U}$ Lipschitz continuity on bounded nonnegative boxes, componentwise monotonicity on
$w \ge 0$, and `SatisfiesErrorBoundsAt` for all $w \ge 0$ ensure $(\|e_\parallel(t)\|,
\|e_\perp(t)\|) \le \rho(t)$ on $[t_0, t_1]$. -/
theorem core_certificate_radius_dependent_of_nonneg [TopologicalSpace U]
    {P : X →L[ℝ] Z} {Φ : Z → X} {F : X → U → X} {R : Z → U → Z} (hPΦ : IsLeftInverseLifting P Φ)
    {ZSet : Set Z} {USet : Set U} {dBar t₀ t₁ : ℝ}
    {μParR γParPerpR γPerpParR μPerpR bParR bPerpR : Z → U → (Fin 2 → ℝ) → ℝ}
    {x : ℝ → X} {z : ℝ → Z} {u : ℝ → U} {d : ℝ → X} {ρ : ℝ → (Fin 2 → ℝ)}
    (hZ : IsCompact ZSet) (hU : IsCompact USet)
    (hμPar_cont : ContinuousOn (fun p : (Z × U) × (Fin 2 → ℝ) ↦ μParR p.1.1 p.1.2 p.2)
      ((ZSet ×ˢ USet) ×ˢ {w : Fin 2 → ℝ | 0 ≤ w}))
    (hγParPerp_cont : ContinuousOn (fun p : (Z × U) × (Fin 2 → ℝ) ↦ γParPerpR p.1.1 p.1.2 p.2)
      ((ZSet ×ˢ USet) ×ˢ {w : Fin 2 → ℝ | 0 ≤ w}))
    (hγPerpPar_cont : ContinuousOn (fun p : (Z × U) × (Fin 2 → ℝ) ↦ γPerpParR p.1.1 p.1.2 p.2)
      ((ZSet ×ˢ USet) ×ˢ {w : Fin 2 → ℝ | 0 ≤ w}))
    (hμPerp_cont : ContinuousOn (fun p : (Z × U) × (Fin 2 → ℝ) ↦ μPerpR p.1.1 p.1.2 p.2)
      ((ZSet ×ˢ USet) ×ˢ {w : Fin 2 → ℝ | 0 ≤ w}))
    (hμPar_lip : ∀ Rad ≥ 0, ∃ L : ℝ≥0, ∀ z ∈ ZSet, ∀ u ∈ USet,
      LipschitzOnWith L (μParR z u) ({w : Fin 2 → ℝ | 0 ≤ w} ∩ Metric.closedBall 0 Rad))
    (hγParPerp_lip : ∀ Rad ≥ 0, ∃ L : ℝ≥0, ∀ z ∈ ZSet, ∀ u ∈ USet,
      LipschitzOnWith L (γParPerpR z u) ({w : Fin 2 → ℝ | 0 ≤ w} ∩ Metric.closedBall 0 Rad))
    (hγPerpPar_lip : ∀ Rad ≥ 0, ∃ L : ℝ≥0, ∀ z ∈ ZSet, ∀ u ∈ USet,
      LipschitzOnWith L (γPerpParR z u) ({w : Fin 2 → ℝ | 0 ≤ w} ∩ Metric.closedBall 0 Rad))
    (hμPerp_lip : ∀ Rad ≥ 0, ∃ L : ℝ≥0, ∀ z ∈ ZSet, ∀ u ∈ USet,
      LipschitzOnWith L (μPerpR z u) ({w : Fin 2 → ℝ | 0 ≤ w} ∩ Metric.closedBall 0 Rad))
    (hbPar_lip : ∀ Rad ≥ 0, ∃ L : ℝ≥0, ∀ z ∈ ZSet, ∀ u ∈ USet,
      LipschitzOnWith L (bParR z u) ({w : Fin 2 → ℝ | 0 ≤ w} ∩ Metric.closedBall 0 Rad))
    (hbPerp_lip : ∀ Rad ≥ 0, ∃ L : ℝ≥0, ∀ z ∈ ZSet, ∀ u ∈ USet,
      LipschitzOnWith L (bPerpR z u) ({w : Fin 2 → ℝ | 0 ≤ w} ∩ Metric.closedBall 0 Rad))
    (hz : IsROMTrajectory R u t₀ t₁ z) (hx : IsFOMTrajectory F u d dBar t₀ t₁ x)
    (hΦ_diff : ∀ t ∈ Icc t₀ t₁, DifferentiableAt ℝ Φ (P (x t)))
    (hzu : ∀ t ∈ Ico t₀ t₁, z t ∈ ZSet ∧ u t ∈ USet)
    (hBounds : ∀ z' ∈ ZSet, ∀ u' ∈ USet, ∀ w : Fin 2 → ℝ, 0 ≤ w →
      SatisfiesErrorBoundsAt P Φ F R dBar w
        (fun z'' u'' ↦ μParR z'' u'' w) (fun z'' u'' ↦ γParPerpR z'' u'' w)
        (fun z'' u'' ↦ γPerpParR z'' u'' w) (fun z'' u'' ↦ μPerpR z'' u'' w)
        (fun z'' u'' ↦ bParR z'' u'' w) (fun z'' u'' ↦ bPerpR z'' u'' w) z' u')
    (hM_mono : ∀ z' ∈ ZSet, ∀ u' ∈ USet, ∀ ⦃w w' : Fin 2 → ℝ⦄, 0 ≤ w → w ≤ w' → ∀ i j,
      rateMatrix (fun z'' u'' ↦ μParR z'' u'' w) (fun z'' u'' ↦ γParPerpR z'' u'' w)
        (fun z'' u'' ↦ γPerpParR z'' u'' w) (fun z'' u'' ↦ μPerpR z'' u'' w) z' u' i j ≤
      rateMatrix (fun z'' u'' ↦ μParR z'' u'' w') (fun z'' u'' ↦ γParPerpR z'' u'' w')
        (fun z'' u'' ↦ γPerpParR z'' u'' w') (fun z'' u'' ↦ μPerpR z'' u'' w') z' u' i j)
    (hb_mono : ∀ z' ∈ ZSet, ∀ u' ∈ USet, ∀ ⦃w w' : Fin 2 → ℝ⦄, 0 ≤ w → w ≤ w' →
      forcingVec (fun z'' u'' ↦ bParR z'' u'' w) (fun z'' u'' ↦ bPerpR z'' u'' w) z' u' ≤
      forcingVec (fun z'' u'' ↦ bParR z'' u'' w') (fun z'' u'' ↦ bPerpR z'' u'' w') z' u')
    (hρ_nn : ∀ t ∈ Ico t₀ t₁, 0 ≤ ρ t)
    (hρ_cont : ∀ i, ContinuousOn (fun t ↦ ρ t i) (Icc t₀ t₁))
    (hρ_deriv : ∀ t ∈ Ico t₀ t₁, ∀ i,
      HasDerivWithinAt (fun s ↦ ρ s i)
        ((rateMatrix (fun z' u' ↦ μParR z' u' (ρ t)) (fun z' u' ↦ γParPerpR z' u' (ρ t))
            (fun z' u' ↦ γPerpParR z' u' (ρ t)) (fun z' u' ↦ μPerpR z' u' (ρ t))
            (z t) (u t) *ᵥ ρ t + forcingVec (fun z' u' ↦ bParR z' u' (ρ t))
            (fun z' u' ↦ bPerpR z' u' (ρ t)) (z t) (u t)) i) (Ici t) t)
    (hinit : errorNormVec P Φ (x t₀) (z t₀) ≤ ρ t₀) :
    ∀ t ∈ Icc t₀ t₁, errorNormVec P Φ (x t) (z t) ≤ ρ t := by
  by_cases ht₀₁ : t₀ ≤ t₁
  · let v : ℝ → (Fin 2 → ℝ) := fun t ↦ errorNormVec P Φ (x t) (z t)
    let G : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun t w ↦
      rateMatrix (fun z' u' ↦ μParR z' u' w) (fun z' u' ↦ γParPerpR z' u' w)
        (fun z' u' ↦ γPerpParR z' u' w) (fun z' u' ↦ μPerpR z' u' w) (z t) (u t) *ᵥ w +
      forcingVec (fun z' u' ↦ bParR z' u' w) (fun z' u' ↦ bPerpR z' u' w) (z t) (u t)
    have hv_cont : ContinuousOn v (Icc t₀ t₁) :=
      continuousOn_pi.mpr (continuousOn_errorNormVec P Φ hx.continuousOn hz.continuousOn hΦ_diff)
    obtain ⟨Cv, hCv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont
    obtain ⟨Cρ, hCρ⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_pi.mpr hρ_cont)
    let Rad : ℝ := max 0 (max Cv Cρ)
    have hRad : 0 ≤ Rad := le_max_left 0 _
    have hD_closed : IsClosed {w : Fin 2 → ℝ | 0 ≤ w} := by
      rw [show {w : Fin 2 → ℝ | 0 ≤ w} = ⋂ i : Fin 2, {w : Fin 2 → ℝ | (0 : ℝ) ≤ w i} by
        ext w; simp [Pi.le_def]]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    obtain ⟨L, hL, hG_lip⟩ := exists_comparisonRHS_lipschitz_of_domain hRad hZ hU hD_closed
      hμPar_cont hγParPerp_cont hγPerpPar_cont hμPerp_cont
      (hμPar_lip Rad hRad) (hγParPerp_lip Rad hRad) (hγPerpPar_lip Rad hRad)
      (hμPerp_lip Rad hRad) (hbPar_lip Rad hRad) (hbPerp_lip Rad hRad)
    have hmem_ball {t : ℝ} (ht : t ∈ Icc t₀ t₁) {w : Fin 2 → ℝ} (hw0 : 0 ≤ w)
        (hw_max : ∀ i, w i ≤ max (v t i) (ρ t i)) :
        w ∈ {w : Fin 2 → ℝ | 0 ≤ w} ∩ Metric.closedBall (0 : Fin 2 → ℝ) Rad := by
      refine ⟨hw0, Metric.mem_closedBall.mpr ?_⟩
      rw [dist_zero_right, pi_norm_le_iff_of_nonneg hRad]
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (hw0 i)]
      have hvi : v t i ≤ Rad :=
        (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (v t) i).trans
          ((hCv t ht).trans ((le_max_left _ _).trans (le_max_right 0 _))))
      have hρi : ρ t i ≤ Rad :=
        (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (ρ t) i).trans
          ((hCρ t ht).trans ((le_max_right _ _).trans (le_max_right 0 _))))
      exact (hw_max i).trans (max_le hvi hρi)
    let S : ℝ → Set (Fin 2 → ℝ) := fun t ↦ {w | 0 ≤ w ∧ ∀ i, w i ≤ max (v t i) (ρ t i)}
    exact ODE.quasimonotone_comparison_le_of_le (S := S) (G := G) (v := v) (ρ := ρ)
      (v' := fun t ↦ errorNormDerivVec P Φ F R (x t) (z t) (u t) (d t))
      (ρ' := fun t ↦ G t (ρ t))
      hL (continuousOn_errorNormVec P Φ hx.continuousOn hz.continuousOn hΦ_diff) hρ_cont
      (fun t ht ↦ hasDerivWithinAt_errorNormVec P Φ F R
        (hx.hasDerivWithinAt ht) (hz.hasDerivWithinAt ht) (hΦ_diff t (Ico_subset_Icc_self ht)))
      hρ_deriv (fun t _ ↦ ⟨errorNormVec_nonneg P Φ (x t) (z t), fun i ↦ le_max_left _ _⟩)
      (fun t ht ↦ ⟨hρ_nn t ht, fun i ↦ le_max_right _ _⟩)
      (fun t _ ↦ ⟨fun i ↦ (errorNormVec_nonneg P Φ (x t) (z t) i).trans (le_max_left _ _),
        fun _ ↦ le_rfl⟩)
      (fun t ht ↦ ODE.isQuasimonotoneNondecreasingOn_param_mulVec_add
        (fun _ hw ↦ hw.1)
        (fun w hw ↦ (hBounds (z t) (hzu t ht).1 (u t) (hzu t ht).2 w hw.1).isMetzler_rateMatrix)
        (fun _ _ hw _ hle ↦ hM_mono (z t) (hzu t ht).1 (u t) (hzu t ht).2 hw.1 hle)
        (fun _ _ hw _ hle ↦ hb_mono (z t) (hzu t ht).1 (u t) (hzu t ht).2 hw.1 hle))
      (fun t ht w w' hw hw' hle i ↦ by
        dsimp only [G]
        exact hG_lip (z t) (hzu t ht).1 (u t) (hzu t ht).2
          w (hmem_ball (Ico_subset_Icc_self ht) hw.1 hw.2)
          w' (hmem_ball (Ico_subset_Icc_self ht) hw'.1 hw'.2) hle i)
      (fun t ht ↦ errorNormDerivVec_le_comparisonRHS hPΦ
        (hx.norm_disturbance_le (Ico_subset_Icc_self ht))
        (hBounds (z t) (hzu t ht).1 (u t) (hzu t ht).2 (v t)
          (errorNormVec_nonneg P Φ (x t) (z t))) le_rfl)
      (fun _ _ _ ↦ le_rfl) hinit
  · exact fun _ ht ↦ absurd (ht.1.trans ht.2) ht₀₁

/-- **Radius-dependent coupled reduction-error certificate (Corollary 2)**: if $\mathcal{Z},
\mathcal{U}$ are compact, $M(z, u, \rho)$ is continuous on $(\mathcal{Z} \times \mathcal{U})
\times \mathbb{R}^2$, all entries of $(M, b)$ are uniformly-in-$(z, u) \in \mathcal{Z} \times
\mathcal{U}$ Lipschitz on closed $\rho$-balls, $(M, b)$ are entrywise nondecreasing in $w \ge 0$,
and `SatisfiesErrorBoundsAt` holds on $\mathcal{E}_w$ for every $w \ge 0$, then $\dot{\rho} =
M(z, u, \rho)\rho + b(z, u, \rho)$ with $(\|e_\parallel(t_0)\|, \|e_\perp(t_0)\|) \le \rho(t_0)$
ensures $(\|e_\parallel(t)\|, \|e_\perp(t)\|) \le \rho(t)$ on $[t_0, t_1]$ without any barrier
restriction $\rho < \bar{\rho}$ (including automatic forward nonnegativity $\rho(t) \ge 0$). -/
theorem core_certificate_radius_dependent [TopologicalSpace U]
    {P : X →L[ℝ] Z} {Φ : Z → X} {F : X → U → X} {R : Z → U → Z} (hPΦ : IsLeftInverseLifting P Φ)
    {ZSet : Set Z} {USet : Set U} {dBar t₀ t₁ : ℝ}
    {μParR γParPerpR γPerpParR μPerpR bParR bPerpR : Z → U → (Fin 2 → ℝ) → ℝ}
    {x : ℝ → X} {z : ℝ → Z} {u : ℝ → U} {d : ℝ → X} {ρ : ℝ → (Fin 2 → ℝ)}
    (hZ : IsCompact ZSet) (hU : IsCompact USet)
    (hμPar_cont : ContinuousOn (fun p : (Z × U) × (Fin 2 → ℝ) ↦ μParR p.1.1 p.1.2 p.2)
      ((ZSet ×ˢ USet) ×ˢ univ))
    (hγParPerp_cont : ContinuousOn (fun p : (Z × U) × (Fin 2 → ℝ) ↦ γParPerpR p.1.1 p.1.2 p.2)
      ((ZSet ×ˢ USet) ×ˢ univ))
    (hγPerpPar_cont : ContinuousOn (fun p : (Z × U) × (Fin 2 → ℝ) ↦ γPerpParR p.1.1 p.1.2 p.2)
      ((ZSet ×ˢ USet) ×ˢ univ))
    (hμPerp_cont : ContinuousOn (fun p : (Z × U) × (Fin 2 → ℝ) ↦ μPerpR p.1.1 p.1.2 p.2)
      ((ZSet ×ˢ USet) ×ˢ univ))
    (hμPar_lip : ∀ Rad ≥ 0, ∃ L : ℝ≥0, ∀ z ∈ ZSet, ∀ u ∈ USet,
      LipschitzOnWith L (μParR z u) (Metric.closedBall 0 Rad))
    (hγParPerp_lip : ∀ Rad ≥ 0, ∃ L : ℝ≥0, ∀ z ∈ ZSet, ∀ u ∈ USet,
      LipschitzOnWith L (γParPerpR z u) (Metric.closedBall 0 Rad))
    (hγPerpPar_lip : ∀ Rad ≥ 0, ∃ L : ℝ≥0, ∀ z ∈ ZSet, ∀ u ∈ USet,
      LipschitzOnWith L (γPerpParR z u) (Metric.closedBall 0 Rad))
    (hμPerp_lip : ∀ Rad ≥ 0, ∃ L : ℝ≥0, ∀ z ∈ ZSet, ∀ u ∈ USet,
      LipschitzOnWith L (μPerpR z u) (Metric.closedBall 0 Rad))
    (hbPar_lip : ∀ Rad ≥ 0, ∃ L : ℝ≥0, ∀ z ∈ ZSet, ∀ u ∈ USet,
      LipschitzOnWith L (bParR z u) (Metric.closedBall 0 Rad))
    (hbPerp_lip : ∀ Rad ≥ 0, ∃ L : ℝ≥0, ∀ z ∈ ZSet, ∀ u ∈ USet,
      LipschitzOnWith L (bPerpR z u) (Metric.closedBall 0 Rad))
    (hz : IsROMTrajectory R u t₀ t₁ z) (hx : IsFOMTrajectory F u d dBar t₀ t₁ x)
    (hΦ_diff : ∀ t ∈ Icc t₀ t₁, DifferentiableAt ℝ Φ (P (x t)))
    (hzu : ∀ t ∈ Ico t₀ t₁, z t ∈ ZSet ∧ u t ∈ USet)
    (hBounds : ∀ z' ∈ ZSet, ∀ u' ∈ USet, ∀ w : Fin 2 → ℝ, 0 ≤ w →
      SatisfiesErrorBoundsAt P Φ F R dBar w
        (fun z'' u'' ↦ μParR z'' u'' w) (fun z'' u'' ↦ γParPerpR z'' u'' w)
        (fun z'' u'' ↦ γPerpParR z'' u'' w) (fun z'' u'' ↦ μPerpR z'' u'' w)
        (fun z'' u'' ↦ bParR z'' u'' w) (fun z'' u'' ↦ bPerpR z'' u'' w) z' u')
    (hM_mono : ∀ z' ∈ ZSet, ∀ u' ∈ USet, ∀ ⦃w w' : Fin 2 → ℝ⦄, 0 ≤ w → w ≤ w' → ∀ i j,
      rateMatrix (fun z'' u'' ↦ μParR z'' u'' w) (fun z'' u'' ↦ γParPerpR z'' u'' w)
        (fun z'' u'' ↦ γPerpParR z'' u'' w) (fun z'' u'' ↦ μPerpR z'' u'' w) z' u' i j ≤
      rateMatrix (fun z'' u'' ↦ μParR z'' u'' w') (fun z'' u'' ↦ γParPerpR z'' u'' w')
        (fun z'' u'' ↦ γPerpParR z'' u'' w') (fun z'' u'' ↦ μPerpR z'' u'' w') z' u' i j)
    (hb_mono : ∀ z' ∈ ZSet, ∀ u' ∈ USet, ∀ ⦃w w' : Fin 2 → ℝ⦄, 0 ≤ w → w ≤ w' →
      forcingVec (fun z'' u'' ↦ bParR z'' u'' w) (fun z'' u'' ↦ bPerpR z'' u'' w) z' u' ≤
      forcingVec (fun z'' u'' ↦ bParR z'' u'' w') (fun z'' u'' ↦ bPerpR z'' u'' w') z' u')
    (hρ_cont : ∀ i, ContinuousOn (fun t ↦ ρ t i) (Icc t₀ t₁))
    (hρ_deriv : ∀ t ∈ Ico t₀ t₁, ∀ i,
      HasDerivWithinAt (fun s ↦ ρ s i)
        ((rateMatrix (fun z' u' ↦ μParR z' u' (ρ t)) (fun z' u' ↦ γParPerpR z' u' (ρ t))
            (fun z' u' ↦ γPerpParR z' u' (ρ t)) (fun z' u' ↦ μPerpR z' u' (ρ t))
            (z t) (u t) *ᵥ ρ t + forcingVec (fun z' u' ↦ bParR z' u' (ρ t))
            (fun z' u' ↦ bPerpR z' u' (ρ t)) (z t) (u t)) i) (Ici t) t)
    (hinit : errorNormVec P Φ (x t₀) (z t₀) ≤ ρ t₀) :
    ∀ t ∈ Icc t₀ t₁, errorNormVec P Φ (x t) (z t) ≤ ρ t := by
  by_cases ht₀₁ : t₀ ≤ t₁
  · have hρ_nonneg : ∀ t ∈ Ico t₀ t₁, 0 ≤ ρ t := by
      let G : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun t w ↦
        rateMatrix (fun z' u' ↦ μParR z' u' w) (fun z' u' ↦ γParPerpR z' u' w)
          (fun z' u' ↦ γPerpParR z' u' w) (fun z' u' ↦ μPerpR z' u' w) (z t) (u t) *ᵥ w +
        forcingVec (fun z' u' ↦ bParR z' u' w) (fun z' u' ↦ bPerpR z' u' w) (z t) (u t)
      obtain ⟨Cρ, hCρ⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_pi.mpr hρ_cont)
      let Rad : ℝ := max 0 Cρ
      have hRad : 0 ≤ Rad := le_max_left 0 Cρ
      have huniv_inter (f : (Fin 2 → ℝ) → ℝ) (L : ℝ≥0)
          (hf : LipschitzOnWith L f (Metric.closedBall 0 Rad)) :
          LipschitzOnWith L f (univ ∩ Metric.closedBall 0 Rad) := by simpa using hf
      obtain ⟨L, hL, hG_lip⟩ := exists_comparisonRHS_lipschitz_of_domain hRad hZ hU isClosed_univ
        hμPar_cont hγParPerp_cont hγPerpPar_cont hμPerp_cont
        (let ⟨L, h⟩ := hμPar_lip Rad hRad; ⟨L, fun z hz u hu ↦ huniv_inter _ _ (h z hz u hu)⟩)
        (let ⟨L, h⟩ := hγParPerp_lip Rad hRad; ⟨L, fun z hz u hu ↦ huniv_inter _ _ (h z hz u hu)⟩)
        (let ⟨L, h⟩ := hγPerpPar_lip Rad hRad; ⟨L, fun z hz u hu ↦ huniv_inter _ _ (h z hz u hu)⟩)
        (let ⟨L, h⟩ := hμPerp_lip Rad hRad; ⟨L, fun z hz u hu ↦ huniv_inter _ _ (h z hz u hu)⟩)
        (let ⟨L, h⟩ := hbPar_lip Rad hRad; ⟨L, fun z hz u hu ↦ huniv_inter _ _ (h z hz u hu)⟩)
        (let ⟨L, h⟩ := hbPerp_lip Rad hRad; ⟨L, fun z hz u hu ↦ huniv_inter _ _ (h z hz u hu)⟩)
      let fn : ℝ → ℝ := fun t ↦ ∑ i : Fin 2, max (-ρ t i) 0
      let fn' : ℝ → ℝ := fun t ↦ ∑ i : Fin 2,
        if -ρ t i < 0 then 0 else if 0 < -ρ t i then -G t (ρ t) i else max (-G t (ρ t) i) 0
      have hfn_cont : ContinuousOn fn (Icc t₀ t₁) := by
        have hterm (i : Fin 2) : ContinuousOn (fun t ↦ max (-ρ t i) 0) (Icc t₀ t₁) :=
          continuous_max.comp_continuousOn ((hρ_cont i).neg.prodMk continuousOn_const)
        have hfn_eq : fn = fun t ↦ max (-ρ t 0) 0 + max (-ρ t 1) 0 := by
          ext t; simp [fn, Fin.sum_univ_two]
        rw [hfn_eq]
        exact (hterm 0).add (hterm 1)
      have hfn_deriv : ∀ t ∈ Ico t₀ t₁, HasDerivWithinAt fn (fn' t) (Ici t) t := fun t ht ↦
        HasDerivWithinAt.fun_sum fun i _ ↦ ODE.hasDerivWithinAt_max_zero_Ici ((hρ_deriv t ht i).neg)
      have hfn_nn : ∀ t, 0 ≤ fn t := fun t ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
      have hfn_t0 : fn t₀ ≤ 0 := Finset.sum_nonpos fun i _ ↦
        max_le (neg_nonpos.mpr ((errorNormVec_nonneg P Φ (x t₀) (z t₀) i).trans (hinit i))) le_rfl
      have hfn_le : ∀ t ∈ Ico t₀ t₁, fn' t ≤ (2 * L) * fn t + 0 := by
        intro t ht
        have h2L : (∑ _i : Fin 2, L * fn t) = (2 * L) * fn t + 0 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring
        rw [← h2L]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hLfn : 0 ≤ L * fn t := mul_nonneg hL (hfn_nn t)
        have hcase (hρle : ρ t i ≤ 0) : -G t (ρ t) i ≤ L * fn t := by
          let w' : Fin 2 → ℝ := fun j ↦ max (ρ t j) 0
          have hw'_nn : 0 ≤ w' := fun _ ↦ le_max_right _ _
          have hw'_i : w' i = 0 := max_eq_right hρle
          have hBw' := hBounds (z t) (hzu t ht).1 (u t) (hzu t ht).2 w' hw'_nn
          have hGw'_nn : 0 ≤ G t w' i := by
            fin_cases i
            · change w' 0 = 0 at hw'_i
              change 0 ≤ comparisonRHS _ _ (z t) (u t) w' 0
              simp only [comparisonRHS_rateMatrix_zero, hw'_i, mul_zero, zero_add]
              exact add_nonneg (mul_nonneg hBw'.1 (hw'_nn 1)) hBw'.2.2.1
            · change w' 1 = 0 at hw'_i
              change 0 ≤ comparisonRHS _ _ (z t) (u t) w' 1
              simp only [comparisonRHS_rateMatrix_one, hw'_i, mul_zero, add_zero]
              exact add_nonneg (mul_nonneg hBw'.2.1 (hw'_nn 0)) hBw'.2.2.2.1
          have hsum_eq : (∑ j : Fin 2, (w' j - ρ t j)) = fn t := Finset.sum_congr rfl fun j _ ↦ by
            dsimp [w']; rw [← max_sub_sub_right, sub_self, zero_sub, max_comm]
          have hρ_ball : ρ t ∈ univ ∩ Metric.closedBall (0 : Fin 2 → ℝ) Rad := by
            refine ⟨trivial, Metric.mem_closedBall.mpr ?_⟩
            rw [dist_zero_right]
            exact (hCρ t (Ico_subset_Icc_self ht)).trans (le_max_right 0 Cρ)
          have hw'_ball : w' ∈ univ ∩ Metric.closedBall (0 : Fin 2 → ℝ) Rad := by
            refine ⟨trivial, Metric.mem_closedBall.mpr ?_⟩
            rw [dist_zero_right, pi_norm_le_iff_of_nonneg hRad]
            intro j
            rw [Real.norm_eq_abs]
            have hρj : |ρ t j| ≤ Rad := (Real.norm_eq_abs _ ▸ norm_le_pi_norm (ρ t) j).trans
              ((hCρ t (Ico_subset_Icc_self ht)).trans (le_max_right 0 Cρ))
            exact abs_le.mpr ⟨by linarith [le_max_right (ρ t j) 0],
              max_le ((le_abs_self _).trans hρj) hRad⟩
          have hlip : G t w' i - G t (ρ t) i ≤ L * ∑ j : Fin 2, (w' j - ρ t j) := by
            dsimp only [G]
            exact hG_lip (z t) (hzu t ht).1 (u t) (hzu t ht).2
              (ρ t) hρ_ball w' hw'_ball (fun _ ↦ le_max_left _ _) i
          rw [hsum_eq] at hlip; linarith
        split_ifs with hneg hpos
        · exact hLfn
        · exact hcase (by linarith)
        · exact max_le (hcase (by linarith)) hLfn
      have hgron := le_gronwallBound_of_liminf_deriv_right_le hfn_cont
        (fun s hs _ hr ↦ (hfn_deriv s hs).liminf_right_slope_le hr) hfn_t0 hfn_le
      intro t ht i
      have hft : fn t ≤ 0 := by
        simpa only [gronwallBound_ε0_δ0] using hgron t (Ico_subset_Icc_self ht)
      have hi : max (-ρ t i) 0 ≤ fn t :=
        Finset.single_le_sum (fun j _ ↦ le_max_right (-ρ t j) 0) (Finset.mem_univ i)
      exact neg_nonpos.mp ((le_max_left _ _).trans (hi.trans hft))
    have hsub : ((ZSet ×ˢ USet) ×ˢ {w : Fin 2 → ℝ | 0 ≤ w}) ⊆ (ZSet ×ˢ USet) ×ˢ univ :=
      Set.prod_mono Subset.rfl (Set.subset_univ _)
    have hinter_sub (f : Z → U → (Fin 2 → ℝ) → ℝ)
        (h : ∀ Rad ≥ 0, ∃ L : ℝ≥0, ∀ z ∈ ZSet, ∀ u ∈ USet,
          LipschitzOnWith L (f z u) (Metric.closedBall 0 Rad)) (Rad : ℝ) (hR : 0 ≤ Rad) :
        ∃ L : ℝ≥0, ∀ z ∈ ZSet, ∀ u ∈ USet,
          LipschitzOnWith L (f z u) ({w : Fin 2 → ℝ | 0 ≤ w} ∩ Metric.closedBall 0 Rad) :=
      let ⟨L, hL⟩ := h Rad hR
      ⟨L, fun z hz u hu ↦ (hL z hz u hu).mono Set.inter_subset_right⟩
    exact core_certificate_radius_dependent_of_nonneg hPΦ hZ hU
      (hμPar_cont.mono hsub) (hγParPerp_cont.mono hsub) (hγPerpPar_cont.mono hsub)
      (hμPerp_cont.mono hsub)
      (fun Rad hR ↦ hinter_sub _ hμPar_lip Rad hR)
      (fun Rad hR ↦ hinter_sub _ hγParPerp_lip Rad hR)
      (fun Rad hR ↦ hinter_sub _ hγPerpPar_lip Rad hR)
      (fun Rad hR ↦ hinter_sub _ hμPerp_lip Rad hR)
      (fun Rad hR ↦ hinter_sub _ hbPar_lip Rad hR)
      (fun Rad hR ↦ hinter_sub _ hbPerp_lip Rad hR)
      hz hx hΦ_diff hzu hBounds hM_mono hb_mono hρ_nonneg hρ_cont hρ_deriv hinit
  · exact fun _ ht ↦ absurd (ht.1.trans ht.2) ht₀₁

/-- **Jointly locally Lipschitz formulation of `core_certificate_radius_dependent`**: if $U$ is
a pseudometric space, $\mathcal{Z}, \mathcal{U}$ are compact, and all six functions $\mu_\parallel,
\gamma_{\parallel\perp}, \gamma_{\perp\parallel}, \mu_\perp, b_\parallel, b_\perp$ are jointly
`LocallyLipschitzOn` on $(\mathcal{Z} \times \mathcal{U}) \times \mathbb{R}^2$, then
`core_certificate_radius_dependent` holds without any explicit uniform ball-Lipschitz hypothesis. -/
theorem core_certificate_radius_dependent_of_locallyLipschitzOn [PseudoMetricSpace U]
    {P : X →L[ℝ] Z} {Φ : Z → X} {F : X → U → X} {R : Z → U → Z} (hPΦ : IsLeftInverseLifting P Φ)
    {ZSet : Set Z} {USet : Set U} {dBar t₀ t₁ : ℝ}
    {μParR γParPerpR γPerpParR μPerpR bParR bPerpR : Z → U → (Fin 2 → ℝ) → ℝ}
    {x : ℝ → X} {z : ℝ → Z} {u : ℝ → U} {d : ℝ → X} {ρ : ℝ → (Fin 2 → ℝ)}
    (hZ : IsCompact ZSet) (hU : IsCompact USet)
    (hμPar_loc : LocallyLipschitzOn ((ZSet ×ˢ USet) ×ˢ univ)
      (fun p : (Z × U) × (Fin 2 → ℝ) ↦ μParR p.1.1 p.1.2 p.2))
    (hγParPerp_loc : LocallyLipschitzOn ((ZSet ×ˢ USet) ×ˢ univ)
      (fun p : (Z × U) × (Fin 2 → ℝ) ↦ γParPerpR p.1.1 p.1.2 p.2))
    (hγPerpPar_loc : LocallyLipschitzOn ((ZSet ×ˢ USet) ×ˢ univ)
      (fun p : (Z × U) × (Fin 2 → ℝ) ↦ γPerpParR p.1.1 p.1.2 p.2))
    (hμPerp_loc : LocallyLipschitzOn ((ZSet ×ˢ USet) ×ˢ univ)
      (fun p : (Z × U) × (Fin 2 → ℝ) ↦ μPerpR p.1.1 p.1.2 p.2))
    (hbPar_loc : LocallyLipschitzOn ((ZSet ×ˢ USet) ×ˢ univ)
      (fun p : (Z × U) × (Fin 2 → ℝ) ↦ bParR p.1.1 p.1.2 p.2))
    (hbPerp_loc : LocallyLipschitzOn ((ZSet ×ˢ USet) ×ˢ univ)
      (fun p : (Z × U) × (Fin 2 → ℝ) ↦ bPerpR p.1.1 p.1.2 p.2))
    (hz : IsROMTrajectory R u t₀ t₁ z) (hx : IsFOMTrajectory F u d dBar t₀ t₁ x)
    (hΦ_diff : ∀ t ∈ Icc t₀ t₁, DifferentiableAt ℝ Φ (P (x t)))
    (hzu : ∀ t ∈ Ico t₀ t₁, z t ∈ ZSet ∧ u t ∈ USet)
    (hBounds : ∀ z' ∈ ZSet, ∀ u' ∈ USet, ∀ w : Fin 2 → ℝ, 0 ≤ w →
      SatisfiesErrorBoundsAt P Φ F R dBar w
        (fun z'' u'' ↦ μParR z'' u'' w) (fun z'' u'' ↦ γParPerpR z'' u'' w)
        (fun z'' u'' ↦ γPerpParR z'' u'' w) (fun z'' u'' ↦ μPerpR z'' u'' w)
        (fun z'' u'' ↦ bParR z'' u'' w) (fun z'' u'' ↦ bPerpR z'' u'' w) z' u')
    (hM_mono : ∀ z' ∈ ZSet, ∀ u' ∈ USet, ∀ ⦃w w' : Fin 2 → ℝ⦄, 0 ≤ w → w ≤ w' → ∀ i j,
      rateMatrix (fun z'' u'' ↦ μParR z'' u'' w) (fun z'' u'' ↦ γParPerpR z'' u'' w)
        (fun z'' u'' ↦ γPerpParR z'' u'' w) (fun z'' u'' ↦ μPerpR z'' u'' w) z' u' i j ≤
      rateMatrix (fun z'' u'' ↦ μParR z'' u'' w') (fun z'' u'' ↦ γParPerpR z'' u'' w')
        (fun z'' u'' ↦ γPerpParR z'' u'' w') (fun z'' u'' ↦ μPerpR z'' u'' w') z' u' i j)
    (hb_mono : ∀ z' ∈ ZSet, ∀ u' ∈ USet, ∀ ⦃w w' : Fin 2 → ℝ⦄, 0 ≤ w → w ≤ w' →
      forcingVec (fun z'' u'' ↦ bParR z'' u'' w) (fun z'' u'' ↦ bPerpR z'' u'' w) z' u' ≤
      forcingVec (fun z'' u'' ↦ bParR z'' u'' w') (fun z'' u'' ↦ bPerpR z'' u'' w') z' u')
    (hρ_cont : ∀ i, ContinuousOn (fun t ↦ ρ t i) (Icc t₀ t₁))
    (hρ_deriv : ∀ t ∈ Ico t₀ t₁, ∀ i,
      HasDerivWithinAt (fun s ↦ ρ s i)
        ((rateMatrix (fun z' u' ↦ μParR z' u' (ρ t)) (fun z' u' ↦ γParPerpR z' u' (ρ t))
            (fun z' u' ↦ γPerpParR z' u' (ρ t)) (fun z' u' ↦ μPerpR z' u' (ρ t))
            (z t) (u t) *ᵥ ρ t + forcingVec (fun z' u' ↦ bParR z' u' (ρ t))
            (fun z' u' ↦ bPerpR z' u' (ρ t)) (z t) (u t)) i) (Ici t) t)
    (hinit : errorNormVec P Φ (x t₀) (z t₀) ≤ ρ t₀) :
    ∀ t ∈ Icc t₀ t₁, errorNormVec P Φ (x t) (z t) ≤ ρ t := by
  have toBallLip {f : Z → U → (Fin 2 → ℝ) → ℝ}
      (hf : LocallyLipschitzOn ((ZSet ×ˢ USet) ×ˢ univ)
        (fun p : (Z × U) × (Fin 2 → ℝ) ↦ f p.1.1 p.1.2 p.2)) :
      ∀ Rad ≥ 0, ∃ L : ℝ≥0, ∀ z ∈ ZSet, ∀ u ∈ USet,
        LipschitzOnWith L (f z u) (Metric.closedBall 0 Rad) := by
    intro Rad _
    have hK : IsCompact ((ZSet ×ˢ USet) ×ˢ Metric.closedBall (0 : Fin 2 → ℝ) Rad) :=
      (hZ.prod hU).prod (isCompact_closedBall (0 : Fin 2 → ℝ) Rad)
    obtain ⟨L, hL⟩ :=
      (hf.mono (Set.prod_mono Subset.rfl (Set.subset_univ _))).exists_lipschitzOnWith_of_compact hK
    refine ⟨L, fun z hz u hu w hw w' hw' ↦ ?_⟩
    exact (hL (x := ((z, u), w)) ⟨⟨hz, hu⟩, hw⟩ (y := ((z, u), w')) ⟨⟨hz, hu⟩, hw'⟩).trans_eq
      (by simp [Prod.edist_eq])
  exact core_certificate_radius_dependent hPΦ hZ hU
    hμPar_loc.continuousOn hγParPerp_loc.continuousOn hγPerpPar_loc.continuousOn
    hμPerp_loc.continuousOn (toBallLip hμPar_loc) (toBallLip hγParPerp_loc)
    (toBallLip hγPerpPar_loc) (toBallLip hμPerp_loc) (toBallLip hbPar_loc) (toBallLip hbPerp_loc)
    hz hx hΦ_diff hzu hBounds hM_mono hb_mono hρ_cont hρ_deriv hinit

end RadiusDependentCertificate

end Papers.arxiv_2610_19250
