module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ester Beatriz, Everaldo M. Bonotto,
   Phillipo Lappicy, "The Bianchi IX attractor in modified gravity", arXiv:2603.13104,
   https://arxiv.org/abs/2603.13104, DOI: https://doi.org/10.1063/5.0333743. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_13104/README.md.
-/

public import Papers.arxiv_2603_13104.BianchiII

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Bianchi Type VI₀ Geometry, Global Existence, and Subcritical/Critical Limit Sets

Compact trapping, global two-sided existence and uniqueness, monotone `Σ₊` evolution, and
complete forward/backward limit-set classification in the subcritical and critical regimes
`v ∈ (0, 1/2]` for Bianchi Type `VI₀` vacuum models in Hořava gravity
(`main.tex`), proved under standard Lean axioms. The supercritical
regime `v ∈ (1/2, 1)` resides in `Papers.arxiv_2603_13104.BianchiVI0Super`.

## Main declarations

* **Trapping & global existence**: `bianchiVI0Slot1Five_sq_sum_lt_one`,
  `bianchiVI0Slot1Five_subset_closedBall`, `mem_bianchiVI0Five_iff_cycle5`,
  `mem_bianchiVI0Slot1Five_iff_negN5`, `bianchiVI0Five_subset_closedBall`,
  `isCompact_closure_bianchiVI0Five`, `existsUnique_global_bianchiVI0Five`, `vi0Closure5`.
* **Monotone `Σ₊` formula & invariants**: `bianchi5VF_apply_zero_of_mem_bianchiVI0Slot1Five`,
  `two_mul_sigmaPlus_add_one_eq_mul_exp`, `sigmaPlus_eq_neg_inv_two_mul_of_isSolution5On`,
  `kasnerArc2_inter_kasnerArc3_half`.
* **Subcritical & critical limit sets**: `bianchiVI0PosNeg1_limitSets_subcritical_and_critical`,
  `bianchiVI0Slot1_limitSets_subcritical_and_critical`,
  `bianchiVI0Five_limitSets_subcritical_and_critical`.

## Source correspondence

* `main.tex`: `\label{lem:genVIalpha}`, `\label{p_VI}`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2603_13104

/-! ### Bianchi Type `VI₀` Trapping, Invariants, and Subcritical/Critical Limit Sets -/

section BianchiTypeVI0

/-- Strict norm bound on `BianchiVI0Slot1Five`. -/
theorem bianchiVI0Slot1Five_sq_sum_lt_one {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ BianchiVI0Slot1Five) : y 0 ^ 2 + y 1 ^ 2 + y 3 ^ 2 + y 4 ^ 2 < 1 := by
  rcases mem_bianchiVI0Slot1Five_iff.mp hy with ⟨hcon, h2, h34⟩
  rw [constraint5_def, sigmaSq5_def, omegaK5_def, h2] at hcon; linarith

/-- `BianchiVI0Slot1Five` is contained in `Metric.closedBall 0 1`. -/
theorem bianchiVI0Slot1Five_subset_closedBall :
    BianchiVI0Slot1Five ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 5)) 1 := fun y hy ↦
  norm_le_one_of_sq_sum_le_one
    (by rw [hy.2.1]; linarith [bianchiVI0Slot1Five_sq_sum_lt_one hy])

/-- `D₃` cyclic decomposition of `BianchiVI0Five`. -/
theorem mem_bianchiVI0Five_iff_cycle5 {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ BianchiVI0Five ↔
      y ∈ BianchiVI0Slot1Five ∨ cycle5 y ∈ BianchiVI0Slot1Five ∨
        cycle5.symm y ∈ BianchiVI0Slot1Five := by
  simp only [mem_bianchiVI0Five_iff, mem_bianchiVI0Slot1Five_iff, constraint5_cycle5,
    constraint5_cycle5_symm, cycle5_apply, cycle5_symm_apply, Matrix.cons_val]; tauto

/-- `ℤ₂` sign decomposition of `BianchiVI0Slot1Five`. -/
theorem mem_bianchiVI0Slot1Five_iff_negN5 {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ BianchiVI0Slot1Five ↔ y ∈ BianchiVI0PosNeg1Five ∨ negN5 y ∈ BianchiVI0PosNeg1Five := by
  simp only [mem_bianchiVI0Slot1Five_iff, mem_bianchiVI0PosNeg1Five_iff, constraint5_negN5,
    negN5_apply, Matrix.cons_val, neg_eq_zero, neg_pos, neg_lt_zero, mul_neg_iff]; tauto

/-- `BianchiVI0Five` is contained in `Metric.closedBall 0 1`. -/
theorem bianchiVI0Five_subset_closedBall :
    BianchiVI0Five ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 5)) 1 := by
  intro y hy
  rcases mem_bianchiVI0Five_iff.mp hy with ⟨hcon, ⟨h2, hp⟩ | ⟨h3, hp⟩ | ⟨h4, hp⟩⟩ <;>
    (refine norm_le_one_of_sq_sum_le_one ?_;
      rw [constraint5_def, sigmaSq5_def, omegaK5_def] at hcon; simp_all; linarith)

/-- Compactness of `closure BianchiVI0Five`. -/
theorem isCompact_closure_bianchiVI0Five : IsCompact (closure BianchiVI0Five) :=
  (isCompact_closedBall 0 1).of_isClosed_subset isClosed_closure
    (closure_minimal bianchiVI0Five_subset_closedBall (isCompact_closedBall 0 1).isClosed)

/-- Global two-sided existence and uniqueness on `BianchiVI0Five`. -/
theorem existsUnique_global_bianchiVI0Five (v : ℝ) {y₀ : EuclideanSpace ℝ (Fin 5)}
    (hy₀ : y₀ ∈ BianchiVI0Five) :
    ∃! γ : ℝ → EuclideanSpace ℝ (Fin 5), γ 0 = y₀ ∧ IsSolution5On v γ univ :=
  existsUnique_global_of_invariant_subset_closedBall (S := BianchiVI0Five) v (fun _ h ↦ h.1)
    bianchiVI0Five_subset_closedBall (@mem_bianchiVI0Five_of_isSolution5On v) hy₀

theorem one_sub_sigmaSq5_of_n1_zero {y : EuclideanSpace ℝ (Fin 5)}
    (hcon : constraint5 y = 0) (hy2 : y 2 = 0) : 1 - sigmaSq5 y = (y 3 - y 4) ^ 2 := by
  rw [constraint5_def, omegaK5_def, hy2] at hcon; linear_combination hcon

theorem bianchi5VF_zero_of_n1_zero {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)}
    (hcon : constraint5 y = 0) (hy2 : y 2 = 0) :
    bianchi5VF v y 0 = 2 * (1 - sigmaSq5 y) * (2 * v * y 0 + 1) := by
  have h1 := one_sub_sigmaSq5_of_n1_zero hcon hy2
  simp only [bianchi5VF_apply, Matrix.cons_val, shearForcePlus5_def, hy2]
  linear_combination -2 * h1

/-- Monotone `Σ₊` formula on `BianchiVI0Slot1Five`: `Σ₊' = 2 (1 - Σ²)(2 v Σ₊ + 1)`. -/
theorem bianchi5VF_apply_zero_of_mem_bianchiVI0Slot1Five {v : ℝ} {y : EuclideanSpace ℝ (Fin 5)}
    (hy : y ∈ BianchiVI0Slot1Five) :
    bianchi5VF v y 0 = 2 * (1 - sigmaSq5 y) * (2 * v * y 0 + 1) :=
  bianchi5VF_zero_of_n1_zero hy.1 hy.2.1

theorem two_mul_sigmaPlus_add_one_eq_mul_exp {v : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ) (hn1 : γ 0 2 = 0)
    (t : ℝ) :
    2 * v * γ t 0 + 1 =
      (2 * v * γ 0 0 + 1) * Real.exp (∫ τ in (0 : ℝ)..t, 4 * v * (1 - sigmaSq5 (γ τ))) := by
  have hn1_all := n1_eq_zero_of_isODE5On convex_univ (mem_univ 0) hγ.isODE5On hn1
  have hcont : ContinuousOn (fun τ ↦ 4 * v * (1 - sigmaSq5 (γ τ))) univ :=
    continuousOn_const.mul
      (continuousOn_const.sub (continuousOn_sigmaSq5_of_isODE5On hγ.isODE5On))
  exact eq_mul_exp_of_hasDerivWithinAt convex_univ (mem_univ 0)
    (a := fun τ ↦ 4 * v * (1 - sigmaSq5 (γ τ))) (u := fun τ ↦ 2 * v * γ τ 0 + 1)
    hcont (fun s _ ↦ by
      have hd0 := ((hasDerivWithinAt_euclidean_iff.mp (hγ s (mem_univ s)).1) 0).const_mul (2 * v)
      refine (hd0.add (hasDerivWithinAt_const s univ 1)).congr_deriv ?_
      have h0 :=
        bianchi5VF_zero_of_n1_zero (v := v) (hγ s (mem_univ s)).2 (hn1_all s (mem_univ s))
      simp only [bianchi5VF_apply, Matrix.cons_val] at h0 ⊢; rw [h0]; ring) t (mem_univ t)

/-- Flow invariance of `Σ₊ = -1 / (2 v)` on `{constraint5 = 0, N₁ = 0}`. -/
theorem sigmaPlus_eq_neg_inv_two_mul_of_isSolution5On {v : ℝ} (hv : v ≠ 0)
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hγ : IsSolution5On v γ I) (hn1 : γ t₀ 2 = 0) (h0 : γ t₀ 0 = -1 / (2 * v)) :
    ∀ t ∈ I, γ t 0 = -1 / (2 * v) := fun t ht ↦ by
  have hn1_all := n1_eq_zero_of_isODE5On hI ht₀ hγ.isODE5On hn1
  have hcont : ContinuousOn (fun τ ↦ 4 * v * (1 - sigmaSq5 (γ τ))) I :=
    continuousOn_const.mul
      (continuousOn_const.sub (continuousOn_sigmaSq5_of_isODE5On hγ.isODE5On))
  have hz := eq_zero_of_hasDerivWithinAt_mul hI ht₀
    (a := fun τ ↦ 4 * v * (1 - sigmaSq5 (γ τ))) (u := fun τ ↦ 2 * v * γ τ 0 + 1) hcont
    (fun s hs ↦ by
      have hd0 := ((hasDerivWithinAt_euclidean_iff.mp (hγ s hs).1) 0).const_mul (2 * v)
      refine (hd0.add (hasDerivWithinAt_const s I 1)).congr_deriv ?_
      have h0' := bianchi5VF_zero_of_n1_zero (v := v) (hγ s hs).2 (hn1_all s hs)
      simp only [bianchi5VF_apply, Matrix.cons_val] at h0' ⊢; rw [h0']; ring)
    (by dsimp; rw [h0]; field_simp [hv]; ring) t ht
  dsimp at hz; field_simp [hv]; linarith

/-- In the critical case `v = 1 / 2`, `A₂ ∩ A₃` reduces to `{taubPoint1}`. -/
theorem kasnerArc2_inter_kasnerArc3_half :
    kasnerArc2 (1 / 2) ∩ kasnerArc3 (1 / 2) = {taubPoint1} := by
  ext y; simp only [mem_inter_iff, mem_kasnerArc2_iff, mem_kasnerArc3_iff, mem_singleton_iff]
  refine ⟨fun ⟨⟨⟨h2, h3, h4, hsq⟩, ha2⟩, ⟨_, ha3⟩⟩ ↦ ?_, fun h ↦
    h ▸ ⟨⟨taubPoint1_mem_kasnerCircle5, by simp⟩, ⟨taubPoint1_mem_kasnerCircle5, by simp⟩⟩⟩
  have hy0_le : y 0 ≤ -1 := by linarith
  have hy0 : y 0 = -1 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 0 + 1)]
  exact euclidean_fin5_ext hy0 (sq_eq_zero_iff.mp (by rw [hy0] at hsq; linarith)) h2 h3 h4

/-- Compact closure `{constraint5 = 0, N₁ = 0, N₂ ≥ 0, N₃ ≤ 0}` of `BianchiVI0PosNeg1Five`. -/
def vi0Closure5 : Set (EuclideanSpace ℝ (Fin 5)) :=
  {y | constraint5 y = 0 ∧ y 2 = 0 ∧ 0 ≤ y 3 ∧ y 4 ≤ 0}
theorem vi0Closure5_def :
    vi0Closure5 = {y | constraint5 y = 0 ∧ y 2 = 0 ∧ 0 ≤ y 3 ∧ y 4 ≤ 0} := by rfl
@[simp, grind =] theorem mem_vi0Closure5_iff {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ vi0Closure5 ↔ constraint5 y = 0 ∧ y 2 = 0 ∧ 0 ≤ y 3 ∧ y 4 ≤ 0 := by rfl

theorem isCompact_vi0Closure5 : IsCompact vi0Closure5 := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have c := PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ)
    have hsig : Continuous sigmaSq5 := ((c 0).pow 2).add ((c 1).pow 2)
    have homk : Continuous omegaK5 :=
      (((((c 2).pow 2).add ((c 3).pow 2)).add ((c 4).pow 2)).sub
        ((continuous_const.mul (c 2)).mul (c 3))).sub
        ((continuous_const.mul (c 3)).mul (c 4)) |>.sub
        ((continuous_const.mul (c 4)).mul (c 2))
    exact (isClosed_eq ((continuous_const.sub hsig).sub homk) continuous_const).inter
      ((isClosed_eq (c 2) continuous_const).inter
        ((isClosed_le continuous_const (c 3)).inter (isClosed_le (c 4) continuous_const)))
  · have hB : Bornology.IsBounded (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
      Metric.isBounded_closedBall
    exact hB.subset fun y ⟨hcon, h2, h3, h4⟩ ↦ norm_le_one_of_sq_sum_le_one (by
      have hprod : y 3 * y 4 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h3 h4
      rw [constraint5_def, sigmaSq5_def, omegaK5_def, h2] at hcon; rw [h2]; linarith)

theorem finite_kasnerCircle5_coord0 (c : ℝ) : {y ∈ kasnerCircle5 | y 0 = c}.Finite := by
  let q1 : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![c, Real.sqrt (1 - c ^ 2), 0, 0, 0]
  let q2 : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![c, -Real.sqrt (1 - c ^ 2), 0, 0, 0]
  refine ({q1, q2} : Set (EuclideanSpace ℝ (Fin 5))).toFinite.subset fun y ⟨hyK, hy0⟩ ↦ ?_
  have h1sq : y 1 ^ 2 = Real.sqrt (1 - c ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (by rw [← hy0]; linarith [hyK.2.2.2, sq_nonneg (y 1)]), ← hy0]
    linarith [hyK.2.2.2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1sq with h1 | h1
  · exact Or.inl (euclidean_fin5_ext hy0 h1 hyK.1 hyK.2.1 hyK.2.2.1)
  · exact Or.inr (mem_singleton_iff.mpr (euclidean_fin5_ext hy0 h1 hyK.1 hyK.2.1 hyK.2.2.1))

theorem mem_kasnerStableSetVIVII5_of_tendsto_atTop {v : ℝ}
    {η : ℝ → EuclideanSpace ℝ (Fin 5)} (hη : ∀ t : ℝ, HasDerivAt η (bianchi5VF v (η t)) t)
    (hn2 : η 0 3 ≠ 0) (hn3 : η 0 4 ≠ 0) {p : EuclideanSpace ℝ (Fin 5)}
    (hp : p ∈ kasnerCircle5) (hlim : Tendsto η atTop (𝓝 p)) :
    p ∈ kasnerStableSetVIVII5 v := by
  have hc_lim := tendsto_euclidean_iff.mp hlim
  have hsig : Tendsto (fun t ↦ sigmaSq5 (η t)) atTop (𝓝 1) := by
    rw [← hp.2.2.2]; exact ((hc_lim 0).pow 2).add ((hc_lim 1).pow 2)
  have hη_cont : Continuous η := continuous_iff_continuousAt.mpr fun t ↦ (hη t).continuousAt
  let c0 := PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ)
  have hs_cont : Continuous (fun t ↦ sigmaSq5 (η t)) :=
    (((c0 0).comp hη_cont).pow 2).add (((c0 1).comp hη_cont).pow 2)
  have h2_le : -2 * (2 * v * 1 + p 0 + Real.sqrt 3 * p 1) ≤ 0 :=
    nonpos_limit_of_mul_tendsto_zero
      (c := fun t ↦ -2 * (2 * v * sigmaSq5 (η t) + η t 0 + Real.sqrt 3 * η t 1))
      (continuous_const.mul (((continuous_const.mul hs_cont).add ((c0 0).comp hη_cont)).add
        (continuous_const.mul ((c0 1).comp hη_cont))))
      (fun t ↦ ((hasDerivAt_euclidean_iff.mp (hη t)) 3).congr_deriv
        (by simp [bianchi5VF_apply, Matrix.cons_val]))
      hn2 (tendsto_const_nhds.mul (((tendsto_const_nhds.mul hsig).add (hc_lim 0)).add
        (tendsto_const_nhds.mul (hc_lim 1)))) (by simpa [hp.2.1] using hc_lim 3)
  have h3_le : -2 * (2 * v * 1 + p 0 - Real.sqrt 3 * p 1) ≤ 0 :=
    nonpos_limit_of_mul_tendsto_zero
      (c := fun t ↦ -2 * (2 * v * sigmaSq5 (η t) + η t 0 - Real.sqrt 3 * η t 1))
      (continuous_const.mul (((continuous_const.mul hs_cont).add ((c0 0).comp hη_cont)).sub
        (continuous_const.mul ((c0 1).comp hη_cont))))
      (fun t ↦ ((hasDerivAt_euclidean_iff.mp (hη t)) 4).congr_deriv
        (by simp [bianchi5VF_apply, Matrix.cons_val]))
      hn3 (tendsto_const_nhds.mul (((tendsto_const_nhds.mul hsig).add (hc_lim 0)).sub
        (tendsto_const_nhds.mul (hc_lim 1)))) (by simpa [hp.2.2.1] using hc_lim 4)
  exact mem_kasnerStableSetVIVII5_iff.mpr ⟨hp, by linarith, by linarith⟩

private theorem mem_kasnerArc2_inter_kasnerArc3_of_tendsto_atBot {v : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (hn2 : γ 0 3 ≠ 0) (hn3 : γ 0 4 ≠ 0) {p : EuclideanSpace ℝ (Fin 5)}
    (hp : p ∈ kasnerCircle5) (hlim : Tendsto γ atBot (𝓝 p)) :
    p ∈ kasnerArc2 v ∩ kasnerArc3 v := by
  let δ : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ γ (-t)
  have hδ_deriv : ∀ t : ℝ, HasDerivAt δ (-bianchi5VF v (δ t)) t := fun t ↦ by
    have hd := (hγ (-t) (mem_univ _)).1; rw [hasDerivWithinAt_univ] at hd
    exact hasDerivAt_comp_neg hd
  have hlim_δ : Tendsto δ atTop (𝓝 p) := hlim.comp tendsto_neg_atTop_atBot
  have hc_lim := tendsto_euclidean_iff.mp hlim_δ
  have hsig : Tendsto (fun t ↦ sigmaSq5 (δ t)) atTop (𝓝 1) := by
    rw [← hp.2.2.2]; exact ((hc_lim 0).pow 2).add ((hc_lim 1).pow 2)
  let c0 := PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ)
  have hδ_cont : Continuous δ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hδ_deriv t).continuousAt
  have hs_cont : Continuous (fun t ↦ sigmaSq5 (δ t)) :=
    (((c0 0).comp hδ_cont).pow 2).add (((c0 1).comp hδ_cont).pow 2)
  have h2_le : 2 * (2 * v * 1 + p 0 + Real.sqrt 3 * p 1) ≤ 0 :=
    nonpos_limit_of_mul_tendsto_zero
      (c := fun t ↦ 2 * (2 * v * sigmaSq5 (δ t) + δ t 0 + Real.sqrt 3 * δ t 1))
      (continuous_const.mul (((continuous_const.mul hs_cont).add ((c0 0).comp hδ_cont)).add
        (continuous_const.mul ((c0 1).comp hδ_cont))))
      (fun t ↦ ((hasDerivAt_euclidean_iff.mp (hδ_deriv t)) 3).congr_deriv
        (by simp only [PiLp.neg_apply, bianchi5VF_apply, Matrix.cons_val]; ring))
      (by simpa [δ] using hn2)
      (tendsto_const_nhds.mul (((tendsto_const_nhds.mul hsig).add (hc_lim 0)).add
        (tendsto_const_nhds.mul (hc_lim 1)))) (by simpa [hp.2.1] using hc_lim 3)
  have h3_le : 2 * (2 * v * 1 + p 0 - Real.sqrt 3 * p 1) ≤ 0 :=
    nonpos_limit_of_mul_tendsto_zero
      (c := fun t ↦ 2 * (2 * v * sigmaSq5 (δ t) + δ t 0 - Real.sqrt 3 * δ t 1))
      (continuous_const.mul (((continuous_const.mul hs_cont).add ((c0 0).comp hδ_cont)).sub
        (continuous_const.mul ((c0 1).comp hδ_cont))))
      (fun t ↦ ((hasDerivAt_euclidean_iff.mp (hδ_deriv t)) 4).congr_deriv
        (by simp only [PiLp.neg_apply, bianchi5VF_apply, Matrix.cons_val]; ring))
      (by simpa [δ] using hn3)
      (tendsto_const_nhds.mul (((tendsto_const_nhds.mul hsig).add (hc_lim 0)).sub
        (tendsto_const_nhds.mul (hc_lim 1)))) (by simpa [hp.2.2.1] using hc_lim 4)
  exact ⟨⟨hp, by linarith⟩, ⟨hp, by linarith⟩⟩

private theorem tendsto_kasner_of_monotone_coord0 {s : ℝ} (hs : s ≠ 0)
    {K : Set (EuclideanSpace ℝ (Fin 5))} (hK : IsCompact K)
    {η : ℝ → EuclideanSpace ℝ (Fin 5)}
    {vf : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5)} (hvf : Continuous vf)
    (hη : ∀ t ≥ (0 : ℝ), η t ∈ K ∧ HasDerivWithinAt η (vf (η t)) (Ici 0) t)
    {W : EuclideanSpace ℝ (Fin 5) → ℝ} (hW_cont : ContinuousOn W K)
    (hW_nn : ∀ y ∈ K, 0 ≤ W y)
    {vd : ℝ → ℝ} (hVd : ∀ t ≥ (0 : ℝ), HasDerivWithinAt (fun τ ↦ s * η τ 0) (vd t) (Ici t) t)
    (hVd_le : ∀ t ≥ (0 : ℝ), vd t ≤ -W (η t))
    (hzero : ∀ y ∈ ODE.omegaLimitSet η, W y = 0 → y ∈ kasnerCircle5) :
    ∃ p ∈ kasnerCircle5, Tendsto η atTop (𝓝 p) ∧ ODE.omegaLimitSet η = {p} := by
  let c0 := PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ)
  obtain ⟨hω_sub, c_ω, _, hω_V⟩ := ODE.omegaLimitSet_subset_zeroSet_of_isCompact
    hK hη hvf.continuousOn (V := fun y ↦ s * y 0)
    (continuous_const.mul (c0 0)).continuousOn hW_cont hW_nn hVd hVd_le
  have hω_fin : ODE.omegaLimitSet η ⊆ {y ∈ kasnerCircle5 | y 0 = c_ω / s} := fun y hy ↦
    ⟨hzero y hy (hω_sub hy).2, eq_div_of_mul_eq hs (by rw [mul_comm]; exact hω_V y hy)⟩
  obtain ⟨p, hp, hlim⟩ := ODE.exists_tendsto_atTop_of_omegaLimitSet_subset_finite
    hK (fun t ht ↦ (hη t ht).2.continuousWithinAt)
    (fun t ht ↦ (hη t ht).1) (finite_kasnerCircle5_coord0 (c_ω / s)) hω_fin
  exact ⟨p, hp.1, hlim, ODE.omegaLimitSet_eq_singleton_of_tendsto hlim⟩

/-- Proposition `lem:genVIalpha` (i) on `BianchiVI0PosNeg1Five`. -/
theorem bianchiVI0PosNeg1_limitSets_subcritical_and_critical {v : ℝ} (hv : v ∈ Ioc 0 (1 / 2))
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (h0 : γ 0 ∈ BianchiVI0PosNeg1Five) :
    (∃ p_ω ∈ kasnerStableSetVIVII5 v,
        Tendsto γ atTop (𝓝 p_ω) ∧ ODE.omegaLimitSet γ = {p_ω}) ∧
      (∃ p_α ∈ kasnerArc2 v ∩ kasnerArc3 v,
        Tendsto γ atBot (𝓝 p_α) ∧ ODE.alphaLimitSet γ = {p_α}) := by
  have hall := mem_bianchiVI0PosNeg1Five_of_isSolution5On convex_univ (mem_univ 0) hγ h0
  have hK_mem : ∀ t : ℝ, γ t ∈ vi0Closure5 := fun t ↦
    ⟨(hall t (mem_univ t)).1, (hall t (mem_univ t)).2.1,
      (hall t (mem_univ t)).2.2.1.le, (hall t (mem_univ t)).2.2.2.le⟩
  let c0 := PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ)
  let W : EuclideanSpace ℝ (Fin 5) → ℝ := fun y ↦ 2 * (1 - sigmaSq5 y) * (2 * v * y 0 + 1)
  have hW_cont : ContinuousOn W vi0Closure5 :=
    ((continuous_const.mul (continuous_const.sub (((c0 0).pow 2).add ((c0 1).pow 2)))).mul
      ((continuous_const.mul (c0 0)).add continuous_const)).continuousOn
  have hW_nn : ∀ y ∈ vi0Closure5, 0 ≤ W y := fun y hy ↦ by
    have h1 := one_sub_sigmaSq5_of_n1_zero hy.1 hy.2.1
    have hy0_sq : y 0 ^ 2 ≤ 1 := by
      rw [sigmaSq5_def] at h1; nlinarith [sq_nonneg (y 1), sq_nonneg (y 3 - y 4)]
    have hy0_ge : -1 ≤ y 0 := by nlinarith [sq_nonneg (y 0 + 1)]
    exact mul_nonneg (mul_nonneg (by norm_num) (h1 ▸ sq_nonneg _)) (by nlinarith [hv.1, hv.2])
  have hzero : ∀ y ∈ vi0Closure5, W y = 0 → y ∈ kasnerCircle5 := fun y hy hWy ↦ by
    have h1 := one_sub_sigmaSq5_of_n1_zero hy.1 hy.2.1
    have hdiff0 : (y 3 - y 4) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hWy with hleft | hright
      · linarith
      · have hy0_sq : 1 ≤ y 0 ^ 2 := by
          have heq : (2 * v * y 0) ^ 2 = 1 := by linear_combination (2 * v * y 0 - 1) * hright
          have hv2 : (2 * v) ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
          have hv_pos : 0 < (2 * v) ^ 2 := sq_pos_of_pos (by linarith [hv.1])
          nlinarith
        rw [sigmaSq5_def] at h1; nlinarith [sq_nonneg (y 1), sq_nonneg (y 3 - y 4)]
    have h34 : y 3 - y 4 = 0 := sq_eq_zero_iff.mp hdiff0
    exact ⟨hy.2.1, by linarith [hy.2.2.1, hy.2.2.2], by linarith [hy.2.2.1, hy.2.2.2],
      by rw [sigmaSq5_def] at h1; linarith⟩
  constructor
  · obtain ⟨p_ω, hp_ω, hlim, hω⟩ := tendsto_kasner_of_monotone_coord0 (s := -1) (by norm_num)
      isCompact_vi0Closure5 (contDiff_bianchi5VF v).continuous
      (fun t _ ↦ ⟨hK_mem t, (hγ t (mem_univ t)).1.mono (subset_univ _)⟩)
      hW_cont hW_nn (vd := fun t ↦ -bianchi5VF v (γ t) 0)
      (fun t _ ↦
        (((hasDerivWithinAt_euclidean_iff.mp (hγ t (mem_univ t)).1) 0).const_mul (-1)).mono
          (subset_univ _) |>.congr_deriv (by ring))
      (fun t _ ↦ by
        rw [bianchi5VF_zero_of_n1_zero (hall t (mem_univ t)).1 (hall t (mem_univ t)).2.1])
      fun y hy hWy ↦ hzero y (ODE.omegaLimitSet_subset_of_isCompact isCompact_vi0Closure5
        (t₀ := 0) (fun t _ ↦ hK_mem t) hy) hWy
    exact ⟨p_ω, mem_kasnerStableSetVIVII5_of_tendsto_atTop
      (fun t ↦ by have hd := (hγ t (mem_univ t)).1; rwa [hasDerivWithinAt_univ] at hd)
      h0.2.2.1.ne' h0.2.2.2.ne hp_ω hlim, hlim, hω⟩
  · let δ : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ γ (-t)
    have hδ_deriv : ∀ t : ℝ, HasDerivAt δ (-bianchi5VF v (δ t)) t := fun t ↦ by
      have hd := (hγ (-t) (mem_univ _)).1; rw [hasDerivWithinAt_univ] at hd
      exact hasDerivAt_comp_neg hd
    obtain ⟨p_α, hp_α, hlim_δ, _⟩ := tendsto_kasner_of_monotone_coord0 (s := 1) one_ne_zero
      isCompact_vi0Closure5 (contDiff_bianchi5VF v).neg.continuous
      (fun t _ ↦ ⟨hK_mem (-t), (hδ_deriv t).hasDerivWithinAt⟩)
      hW_cont hW_nn (vd := fun t ↦ -bianchi5VF v (γ (-t)) 0)
      (fun t _ ↦ ((hasDerivAt_euclidean_iff.mp (hδ_deriv t)) 0).const_mul 1
        |>.hasDerivWithinAt.congr_deriv (by simp [δ]))
      (fun t _ ↦ by
        dsimp only [δ, W]; rw [bianchi5VF_zero_of_n1_zero (hall (-t) (mem_univ _)).1
          (hall (-t) (mem_univ _)).2.1])
      fun y hy hWy ↦ hzero y (ODE.omegaLimitSet_subset_of_isCompact isCompact_vi0Closure5
        (t₀ := 0) (fun t _ ↦ hK_mem (-t)) hy) hWy
    have hlim_bot : Tendsto γ atBot (𝓝 p_α) := by
      simpa [δ, Function.comp_def] using hlim_δ.comp tendsto_neg_atBot_atTop
    exact ⟨p_α, mem_kasnerArc2_inter_kasnerArc3_of_tendsto_atBot hγ h0.2.2.1.ne' h0.2.2.2.ne
      hp_α hlim_bot, hlim_bot, ODE.alphaLimitSet_eq_singleton_of_tendsto hlim_bot⟩

theorem negN5_eq_self_of_mem_kasnerCircle5 {p : EuclideanSpace ℝ (Fin 5)}
    (hp : p ∈ kasnerCircle5) : negN5 p = p :=
  euclidean_fin5_ext rfl rfl (by simp [hp.1]) (by simp [hp.2.1]) (by simp [hp.2.2.1])

/-- Proposition `lem:genVIalpha` (i) on `BianchiVI0Slot1Five`. -/
theorem bianchiVI0Slot1_limitSets_subcritical_and_critical {v : ℝ} (hv : v ∈ Ioc 0 (1 / 2))
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (h0 : γ 0 ∈ BianchiVI0Slot1Five) :
    (∃ p_ω ∈ kasnerStableSetVIVII5 v,
        Tendsto γ atTop (𝓝 p_ω) ∧ ODE.omegaLimitSet γ = {p_ω}) ∧
      (∃ p_α ∈ kasnerArc2 v ∩ kasnerArc3 v,
        Tendsto γ atBot (𝓝 p_α) ∧ ODE.alphaLimitSet γ = {p_α}) ∧
      (v = 1 / 2 → Tendsto γ atBot (𝓝 taubPoint1) ∧ ODE.alphaLimitSet γ = {taubPoint1}) := by
  have hmain : (∃ p_ω ∈ kasnerStableSetVIVII5 v,
        Tendsto γ atTop (𝓝 p_ω) ∧ ODE.omegaLimitSet γ = {p_ω}) ∧
      (∃ p_α ∈ kasnerArc2 v ∩ kasnerArc3 v,
        Tendsto γ atBot (𝓝 p_α) ∧ ODE.alphaLimitSet γ = {p_α}) := by
    rcases mem_bianchiVI0Slot1Five_iff_negN5.mp h0 with hpos | hneg
    · exact bianchiVI0PosNeg1_limitSets_subcritical_and_critical hv hγ hpos
    · obtain ⟨⟨p_ω, hp_ω, hl_ω, _⟩, ⟨p_α, hp_α, hl_α, _⟩⟩ :=
        bianchiVI0PosNeg1_limitSets_subcritical_and_critical hv
          (isSolution5On_comp_negN5_iff.mpr hγ) hneg
      have hl_ω' := (tendsto_comp_equiv_iff negN5 (f := id) (p := p_ω)).mp
        (by simpa [Function.comp_def, negN5_eq_self_of_mem_kasnerCircle5 hp_ω.1] using hl_ω)
      have hl_α' := (tendsto_comp_equiv_iff negN5 (f := id) (p := p_α)).mp
        (by simpa [Function.comp_def, negN5_eq_self_of_mem_kasnerCircle5 hp_α.1.1] using hl_α)
      exact ⟨⟨p_ω, hp_ω, hl_ω', ODE.omegaLimitSet_eq_singleton_of_tendsto hl_ω'⟩,
        ⟨p_α, hp_α, hl_α', ODE.alphaLimitSet_eq_singleton_of_tendsto hl_α'⟩⟩
  refine ⟨hmain.1, hmain.2, fun hv_half ↦ ?_⟩
  obtain ⟨p_α, hp_α, hl_α, hα⟩ := hmain.2
  rw [hv_half, kasnerArc2_inter_kasnerArc3_half, mem_singleton_iff] at hp_α
  exact hp_α ▸ ⟨hl_α, hα⟩

theorem cycle5_symm_mem_kasnerStable_union {v : ℝ} {q : EuclideanSpace ℝ (Fin 5)}
    (hq : q ∈ kasnerStableSetVIVII5 v) :
    cycle5.symm q ∈ kasnerStableSetVIVII5 v ∪
      (kasnerCircle5 \ (kasnerArcInt3 v ∪ kasnerArcInt1 v)) ∪
      (kasnerCircle5 \ (kasnerArcInt1 v ∪ kasnerArcInt2 v)) :=
  Or.inl (Or.inr ⟨mem_kasnerCircle5_cycle5_symm_iff.mpr hq.1, fun ha ↦ by
    rcases ha with ha | ha
    · exact hq.2
        (Or.inl (by rwa [← mem_kasnerArcInt2_cycle5_iff, cycle5.apply_symm_apply] at ha))
    · exact hq.2
        (Or.inr (by rwa [← mem_kasnerArcInt3_cycle5_iff, cycle5.apply_symm_apply] at ha))⟩)

theorem cycle5_mem_kasnerStable_union {v : ℝ} {q : EuclideanSpace ℝ (Fin 5)}
    (hq : q ∈ kasnerStableSetVIVII5 v) :
    cycle5 q ∈ kasnerStableSetVIVII5 v ∪
      (kasnerCircle5 \ (kasnerArcInt3 v ∪ kasnerArcInt1 v)) ∪
      (kasnerCircle5 \ (kasnerArcInt1 v ∪ kasnerArcInt2 v)) :=
  Or.inr ⟨mem_kasnerCircle5_cycle5_iff.mpr hq.1, fun ha ↦ by
    rcases ha with ha | ha
    · exact hq.2 (Or.inl (mem_kasnerArcInt1_cycle5_iff.mp ha))
    · exact hq.2 (Or.inr (mem_kasnerArcInt2_cycle5_iff.mp ha))⟩

/-- Full `D₃`-equivariant Proposition `lem:genVIalpha` (i) on all of `BianchiVI0Five`. -/
theorem bianchiVI0Five_limitSets_subcritical_and_critical {v : ℝ} (hv : v ∈ Ioc 0 (1 / 2))
    {γ : ℝ → EuclideanSpace ℝ (Fin 5)} (hγ : IsSolution5On v γ univ)
    (h0 : γ 0 ∈ BianchiVI0Five) :
    (∃ p_ω ∈ kasnerStableSetVIVII5 v ∪
          (kasnerCircle5 \ (kasnerArcInt3 v ∪ kasnerArcInt1 v)) ∪
          (kasnerCircle5 \ (kasnerArcInt1 v ∪ kasnerArcInt2 v)),
        Tendsto γ atTop (𝓝 p_ω) ∧ ODE.omegaLimitSet γ = {p_ω}) ∧
      (∃ p_α ∈ (kasnerArc2 v ∩ kasnerArc3 v) ∪ (kasnerArc3 v ∩ kasnerArc1 v) ∪
          (kasnerArc1 v ∩ kasnerArc2 v),
        Tendsto γ atBot (𝓝 p_α) ∧ ODE.alphaLimitSet γ = {p_α}) ∧
      (v = 1 / 2 → ∃ p_T ∈ ({taubPoint1, taubPoint2, taubPoint3} : Set _),
        Tendsto γ atBot (𝓝 p_T) ∧ ODE.alphaLimitSet γ = {p_T}) := by
  rcases mem_bianchiVI0Five_iff_cycle5.mp h0 with h1 | h2 | h3
  · obtain ⟨⟨p_ω, hp_ω, hl_ω, hω⟩, ⟨p_α, hp_α, hl_α, hα⟩, hhalf⟩ :=
      bianchiVI0Slot1_limitSets_subcritical_and_critical hv hγ h1
    exact ⟨⟨p_ω, Or.inl (Or.inl hp_ω), hl_ω, hω⟩, ⟨p_α, Or.inl (Or.inl hp_α), hl_α, hα⟩,
      fun hv2 ↦ ⟨taubPoint1, Or.inl rfl, hhalf hv2⟩⟩
  · obtain ⟨⟨q_ω, hq_ω, hl_ω, _⟩, ⟨q_α, hq_α, hl_α, _⟩, hhalf⟩ :=
      bianchiVI0Slot1_limitSets_subcritical_and_critical hv
        (isSolution5On_comp_cycle5_iff.mpr hγ) h2
    have hl_ω' := (tendsto_comp_equiv_iff cycle5 (f := id) (p := cycle5.symm q_ω)).mp
      (by simpa [Function.comp_def, cycle5.apply_symm_apply] using hl_ω)
    have hl_α' := (tendsto_comp_equiv_iff cycle5 (f := id) (p := cycle5.symm q_α)).mp
      (by simpa [Function.comp_def, cycle5.apply_symm_apply] using hl_α)
    refine ⟨⟨cycle5.symm q_ω, cycle5_symm_mem_kasnerStable_union hq_ω, hl_ω',
        ODE.omegaLimitSet_eq_singleton_of_tendsto hl_ω'⟩,
      ⟨cycle5.symm q_α, Or.inl (Or.inr
        ⟨mem_kasnerArc3_cycle5_symm_iff.mpr hq_α.1,
         mem_kasnerArc1_cycle5_symm_iff.mpr hq_α.2⟩),
        hl_α', ODE.alphaLimitSet_eq_singleton_of_tendsto hl_α'⟩,
      fun hv2 ↦ ⟨taubPoint2, Or.inr (Or.inl rfl), ?_⟩⟩
    have ht2 : cycle5.symm taubPoint1 = taubPoint2 :=
      euclidean_fin5_ext (by simp) (by simp) rfl rfl rfl
    have hl_t2 : Tendsto γ atBot (𝓝 taubPoint2) := by
      rw [← ht2]; simpa [Function.comp_def] using
        cycle5.symm.continuous.tendsto taubPoint1 |>.comp (hhalf hv2).1
    exact ⟨hl_t2, ODE.alphaLimitSet_eq_singleton_of_tendsto hl_t2⟩
  · obtain ⟨⟨q_ω, hq_ω, hl_ω, _⟩, ⟨q_α, hq_α, hl_α, _⟩, hhalf⟩ :=
      bianchiVI0Slot1_limitSets_subcritical_and_critical hv
        (isSolution5On_comp_cycle5_symm_iff.mpr hγ) h3
    have hl_ω' := (tendsto_comp_equiv_iff cycle5.symm (f := id) (p := cycle5 q_ω)).mp
      (by simpa [Function.comp_def, cycle5.symm_apply_apply] using hl_ω)
    have hl_α' := (tendsto_comp_equiv_iff cycle5.symm (f := id) (p := cycle5 q_α)).mp
      (by simpa [Function.comp_def, cycle5.symm_apply_apply] using hl_α)
    refine ⟨⟨cycle5 q_ω, cycle5_mem_kasnerStable_union hq_ω, hl_ω',
        ODE.omegaLimitSet_eq_singleton_of_tendsto hl_ω'⟩,
      ⟨cycle5 q_α, Or.inr
        ⟨mem_kasnerArc1_cycle5_iff.mpr hq_α.1,
         mem_kasnerArc2_cycle5_iff.mpr hq_α.2⟩,
        hl_α', ODE.alphaLimitSet_eq_singleton_of_tendsto hl_α'⟩,
      fun hv2 ↦ ⟨taubPoint3, Or.inr (Or.inr (mem_singleton_iff.mpr rfl)), ?_⟩⟩
    have ht3 : cycle5 taubPoint1 = taubPoint3 :=
      euclidean_fin5_ext (by simp) (by simp) rfl rfl rfl
    have hl_t3 : Tendsto γ atBot (𝓝 taubPoint3) := by
      rw [← ht3]; simpa [Function.comp_def] using
        cycle5.continuous.tendsto taubPoint1 |>.comp (hhalf hv2).1
    exact ⟨hl_t3, ODE.alphaLimitSet_eq_singleton_of_tendsto hl_t3⟩

end BianchiTypeVI0

end Papers.arxiv_2603_13104
