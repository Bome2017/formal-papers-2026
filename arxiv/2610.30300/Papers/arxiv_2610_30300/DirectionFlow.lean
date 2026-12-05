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

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Directional Stabilization of the Piecewise Linear ODE Flow

Formalization of Lemma B.14 from Appendix B.2.5 of Gabriel P. Langlois, Akwum Onwunta, and
Jérôme Darbon,
*"Continuous-time analysis and algorithms for linear and convex quadratic programs via exactly
solvable differential inclusions"* (`arXiv:2610.30300`): spectral stabilization of normalized
directions `θ(τ) = ξ(τ) / ‖ξ(τ)‖`, projection-deflation ODE for `ξ⁺ = ξ / ⟪ξ, θBar⟫ - θBar`,
and zero-propagation for piecewise linear flows (`eq_zero_of_piecewise_ode_vanishes`).

## Main declarations

- Subspaces and orthogonal projections onto `W ∩ ker(A_J)`:
  `kerSub`, `subWKer`, `projWKer`, `projWKer_top_apply`.
- Zero propagation across linear pieces: `eq_zero_of_piecewise_ode_vanishes`.
- Spectral stabilization & deflation:
  `lem_direction_flow`.

## Source correspondence

Read against `sections/B_appendix_proofs.tex`
(lines 466–530 and 543–544, `arXiv:2610.30300`):
- `\label{lem:direction_flow}`, `\label{eq:sym_flow}`: `lem_direction_flow`.
- Vanishing propagation along piecewise linear ODEs (line 543):
  `eq_zero_of_piecewise_ode_vanishes`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2610_30300

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped BigOperators Interval Matrix NNReal Pointwise RealInnerProductSpace Topology

section SubspaceProjections
variable {m n : ℕ}

/-- Kernel subspace `ker(A_J) = {v ∈ ℝⁿ : A_J v = 0}`. -/
def kerSub (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.ker (submatrixRows A J).toEuclideanLin

theorem kerSub_def (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m)) :
    kerSub A J = LinearMap.ker (submatrixRows A J).toEuclideanLin := by rfl

@[simp, grind =] theorem mem_kerSub_iff {A : Matrix (Fin m) (Fin n) ℝ} {J : Finset (Fin m)}
    {v : EuclideanSpace ℝ (Fin n)} : v ∈ kerSub A J ↔ ∀ i ∈ J, (A *ᵥ v.ofLp) i = 0 := by
  rw [kerSub_def, LinearMap.mem_ker]
  refine ⟨fun hv i hi ↦ ?_, fun hv ↦ ?_⟩
  · have h := congrFun (congrArg WithLp.ofLp hv) ⟨i, hi⟩
    simpa [Matrix.toEuclideanLin] using h
  · apply WithLp.ofLp_injective 2; ext j
    simpa [Matrix.toEuclideanLin] using hv j.1 j.2

/-- Intersection subspace `W ∩ ker(A_J)`. -/
def subWKer (A : Matrix (Fin m) (Fin n) ℝ) (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (J : Finset (Fin m)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  W ⊓ kerSub A J

theorem subWKer_def (A : Matrix (Fin m) (Fin n) ℝ) (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (J : Finset (Fin m)) : subWKer A W J = W ⊓ kerSub A J := by rfl

@[simp, grind =] theorem mem_subWKer_iff {A : Matrix (Fin m) (Fin n) ℝ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {J : Finset (Fin m)}
    {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ subWKer A W J ↔ v ∈ W ∧ ∀ i ∈ J, (A *ᵥ v.ofLp) i = 0 := by
  rw [subWKer_def, Submodule.mem_inf, mem_kerSub_iff]

/-- Orthogonal projection `P^W_J` onto `W ∩ ker(A_J)`. -/
def projWKer (A : Matrix (Fin m) (Fin n) ℝ) (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (J : Finset (Fin m)) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (subWKer A W J).starProjection

theorem projWKer_def (A : Matrix (Fin m) (Fin n) ℝ) (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (J : Finset (Fin m)) : projWKer A W J = (subWKer A W J).starProjection := by rfl

theorem projWKer_apply_mem (A : Matrix (Fin m) (Fin n) ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (J : Finset (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) : projWKer A W J v ∈ subWKer A W J := by
  rw [projWKer_def]; exact Submodule.starProjection_apply_mem _ v

theorem projWKer_apply_of_mem {A : Matrix (Fin m) (Fin n) ℝ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {J : Finset (Fin m)}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ subWKer A W J) :
    projWKer A W J v = v := by
  rw [projWKer_def]; exact Submodule.starProjection_eq_self_iff.mpr hv

theorem inner_projWKer_left (A : Matrix (Fin m) (Fin n) ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (J : Finset (Fin m))
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪projWKer A W J u, v⟫_ℝ = ⟪u, projWKer A W J v⟫_ℝ := by
  rw [projWKer_def]; exact Submodule.inner_starProjection_left_eq_right _ u v

theorem norm_projWKer_apply_le (A : Matrix (Fin m) (Fin n) ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (J : Finset (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) : ‖projWKer A W J v‖ ≤ ‖v‖ := by
  rw [projWKer_def]; exact Submodule.norm_starProjection_apply_le _ v

/-- For `W = ⊤`, `projWKer A ⊤ J` coincides with the null-space projection `(nullProj A J)`. -/
theorem projWKer_top_apply (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) :
    projWKer A ⊤ J v = (nullProj A J).toEuclideanLin v := by
  rw [projWKer_def]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := subWKer A ⊤ J) ?_ fun w hw ↦ ?_
  · rw [mem_subWKer_iff]
    exact ⟨Submodule.mem_top, fun i hi ↦ mulVec_nullProj_apply_of_mem hi⟩
  · rw [mem_subWKer_iff] at hw
    rw [inner_sub_left, ← isSymm_toEuclideanLin (isSymm_nullProj A J),
      nullProj_apply_eq_self hw.2, sub_self]

end SubspaceProjections

/-! ### Private Piecewise Calculus, Spectral-Gap, and Convergence Helpers -/

section PrivateHelpers

private lemma exists_piece_of_Ici {τSeq : ℕ → ℝ}
    (hlim : Tendsto τSeq atTop atTop) {τ : ℝ} (hτ : τSeq 0 ≤ τ) :
    ∃ k : ℕ, τ ∈ Ico (τSeq k) (τSeq (k + 1)) := by
  classical
  have hex : ∃ k : ℕ, τ < τSeq (k + 1) := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (Filter.eventually_gt_atTop τ))
    exact ⟨N, hN (N + 1) (Nat.le_succ N)⟩
  let k := Nat.find hex
  refine ⟨k, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · rw [hk0]; exact hτ
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
    have hm_lt : m < k := by rw [hm]; exact Nat.lt_succ_self m
    have hle := not_lt.mp (Nat.find_min hex hm_lt)
    rwa [hm]

private def pieceIdxInf (τSeq : ℕ → ℝ) (τ : ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, τ ∈ Ico (τSeq k) (τSeq (k + 1)) then Nat.find h else 0

private lemma pieceIdxInf_eq {τSeq : ℕ → ℝ} (hmono : StrictMono τSeq) (k : ℕ) {τ : ℝ}
    (hτ : τ ∈ Ico (τSeq k) (τSeq (k + 1))) : pieceIdxInf τSeq τ = k := by
  classical
  have hex : ∃ j : ℕ, τ ∈ Ico (τSeq j) (τSeq (j + 1)) := ⟨k, hτ⟩
  dsimp only [pieceIdxInf]
  split_ifs
  refine le_antisymm (Nat.find_min' hex hτ) ?_
  by_contra! hlt
  exact (Nat.find_spec hex).2.not_ge ((hmono.monotone (Nat.succ_le_of_lt hlt)).trans hτ.1)

private lemma antitoneOn_Ici_of_piecewise_jump {τSeq : ℕ → ℝ} (hmono : StrictMono τSeq)
    (hlim : Tendsto τSeq atTop atTop) {f : ℝ → ℝ}
    (hpiece : ∀ k : ℕ, ∀ u v : ℝ, τSeq k ≤ u → u ≤ v → v < τSeq (k + 1) → f v ≤ f u)
    (hjump : ∀ k : ℕ, ∀ u : ℝ, τSeq k ≤ u → u < τSeq (k + 1) → f (τSeq (k + 1)) ≤ f u) :
    AntitoneOn f (Ici (τSeq 0)) := by
  have hstep : ∀ d k : ℕ, ∀ u : ℝ, τSeq k ≤ u → u < τSeq (k + 1) →
      f (τSeq (k + d + 1)) ≤ f u := fun d ↦ by
    induction d with
    | zero => intro k u hu1 hu2; exact hjump k u hu1 hu2
    | succ d ih =>
      intro k u hu1 hu2
      have hmid := ih k u hu1 hu2
      have hlast := hjump (k + d + 1) (τSeq (k + d + 1)) le_rfl (hmono (Nat.lt_succ_self _))
      rw [show k + (d + 1) + 1 = k + d + 1 + 1 by omega]
      exact hlast.trans hmid
  intro u hu v hv huv
  obtain ⟨ku, hku⟩ := exists_piece_of_Ici hlim hu
  obtain ⟨kv, hkv⟩ := exists_piece_of_Ici hlim hv
  rcases Nat.lt_trichotomy ku kv with hlt | rfl | hgt
  · have hv_kv := hpiece kv (τSeq kv) v le_rfl hkv.1 hkv.2
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    have hkv_u := hstep d ku u hku.1 hku.2
    rw [show ku + d + 1 = kv by omega] at hkv_u
    exact hv_kv.trans hkv_u
  · exact hpiece ku u v hku.1 huv hkv.2
  · exfalso
    exact (hkv.2.trans_le ((hmono.monotone (Nat.succ_le_of_lt hgt)).trans hku.1)).not_ge huv

private lemma antitoneOn_Ici_of_piecewise {τSeq : ℕ → ℝ} (hmono : StrictMono τSeq)
    (hlim : Tendsto τSeq atTop atTop) {f : ℝ → ℝ}
    (hpiece : ∀ k : ℕ, AntitoneOn f (Icc (τSeq k) (τSeq (k + 1)))) :
    AntitoneOn f (Ici (τSeq 0)) :=
  antitoneOn_Ici_of_piecewise_jump hmono hlim
    (fun k _ _ hu1 huv hv2 ↦ hpiece k ⟨hu1, (huv.trans_lt hv2).le⟩ ⟨hu1.trans huv, hv2.le⟩ huv)
    (fun k _ hu1 hu2 ↦ hpiece k ⟨hu1, hu2.le⟩ ⟨(hmono (Nat.lt_succ_self k)).le, le_rfl⟩ hu2.le)

private lemma symOp_isSymmetric {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsSymm) (J : Finset (Fin m)) :
    ((projWKer A W J ∘L H.toEuclideanLin.toContinuousLinearMap ∘L
      projWKer A W J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric := fun u v ↦ by
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap']
  rw [inner_projWKer_left, ← isSymm_toEuclideanLin hH, ← inner_projWKer_left]

private lemma norm_symOp_apply_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (H : Matrix (Fin n) (Fin n) ℝ)
    (J : Finset (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ‖projWKer A W J (H.toEuclideanLin (projWKer A W J v))‖ ≤ opNormMat H * ‖v‖ := by
  calc ‖projWKer A W J (H.toEuclideanLin (projWKer A W J v))‖
      ≤ ‖H.toEuclideanLin (projWKer A W J v)‖ := norm_projWKer_apply_le A W J _
    _ ≤ opNormMat H * ‖projWKer A W J v‖ := norm_toEuclideanLin_le_opNormMat H _
    _ ≤ opNormMat H * ‖v‖ :=
        mul_le_mul_of_nonneg_left (norm_projWKer_apply_le A W J v) (opNormMat_nonneg H)

private lemma mem_subWKer_endpoint {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {τSeq : ℕ → ℝ} (hmono : StrictMono τSeq)
    {JSeq : ℕ → Finset (Fin m)} {ξ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn ξ (Ici (τSeq 0)))
    (hmem : ∀ k : ℕ, ∀ τ ∈ Ico (τSeq k) (τSeq (k + 1)), ξ τ ∈ subWKer A W (JSeq k))
    (k : ℕ) : ξ (τSeq (k + 1)) ∈ subWKer A W (JSeq k) := by
  have hcl : IsClosed (subWKer A W (JSeq k) : Set (EuclideanSpace ℝ (Fin n))) :=
    (subWKer A W (JSeq k)).isClosed_of_finiteDimensional
  have hlim : Tendsto ξ (𝓝[<] τSeq (k + 1)) (𝓝 (ξ (τSeq (k + 1)))) := by
    have hpos : τSeq 0 < τSeq (k + 1) := hmono (Nat.succ_pos k)
    refine (hcont (τSeq (k + 1)) hpos.le).tendsto.mono_left ?_
    exact nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsLT hpos) fun _ h ↦ h.1.le)
  have hev : ∀ᶠ τ in 𝓝[<] τSeq (k + 1),
      ξ τ ∈ (subWKer A W (JSeq k) : Set (EuclideanSpace ℝ (Fin n))) := by
    filter_upwards [Ico_mem_nhdsLT (hmono (Nat.lt_succ_self k))] with τ hτ
    exact hmem k τ hτ
  exact hcl.mem_of_tendsto hlim hev

private lemma hasDerivWithinAt_Ici_of_hasDerivAt_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f g : ℝ → E} {a b : ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Icc a b)) (hg_cont : ContinuousOn g (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t) :
    HasDerivWithinAt f (g a) (Ici a) a := by
  let g' : ℝ → E := fun t ↦ g (max a (min b t))
  have hg'_map : MapsTo (fun t : ℝ ↦ max a (min b t)) univ (Icc a b) := fun t _ ↦
    ⟨le_max_left a _, max_le hab.le (min_le_left b t)⟩
  have hg'_cont : Continuous g' := hg_cont.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) fun t ↦ hg'_map (mem_univ t)
  have hg'_eq : ∀ t ∈ Icc a b, g' t = g t := fun t ht ↦ by
    simp [g', min_eq_right ht.2, max_eq_right ht.1]
  have hF_deriv : HasDerivWithinAt (fun t ↦ f a + ∫ s in a..t, g' s) (g' a) (Ici a) a :=
    (intervalIntegral.integral_hasDerivWithinAt_right
      (IntervalIntegrable.refl (a := a)) (hg'_cont.stronglyMeasurableAtFilter _ _)
      hg'_cont.continuousAt.continuousWithinAt).const_add (f a)
  rw [hg'_eq a ⟨le_rfl, hab.le⟩] at hF_deriv
  have heq : ∀ t ∈ Icc a b, f a + ∫ s in a..t, g' s = f t := fun t ht ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hf_cont.mono (Icc_subset_Icc_right ht.2))
      (fun x hx ↦ hderiv x ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩)
      ((hg_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    have hint_eq : ∫ s in a..t, g' s = ∫ s in a..t, g s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs
        exact hg'_eq s ⟨hs.1, hs.2.trans ht.2⟩
    rw [hint_eq, hftc]; abel
  have hev : (fun t ↦ f a + ∫ s in a..t, g' s) =ᶠ[𝓝[Ici a] a] f := by
    filter_upwards [Ico_mem_nhdsGE hab] with t ht
    exact heq t ⟨ht.1, ht.2.le⟩
  exact hF_deriv.congr_of_eventuallyEq hev.symm (heq a ⟨le_rfl, hab.le⟩).symm

end PrivateHelpers

/-! ### Vanishing Propagation and `lem_direction_flow` -/

section DirectionFlow
variable {m n : ℕ}

/-- If a continuous piecewise-linear solution of the projected linear ODE vanishes at some time
`τ₁ ≥ τSeq 0`, then it vanishes identically for all `τ ≥ τ₁`. -/
theorem eq_zero_of_piecewise_ode_vanishes (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    {τSeq : ℕ → ℝ} (hmono : StrictMono τSeq) (hlim : Tendsto τSeq atTop atTop)
    {JSeq : ℕ → Finset (Fin m)} {ξ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn ξ (Ici (τSeq 0)))
    (hmem : ∀ k : ℕ, ∀ τ ∈ Ico (τSeq k) (τSeq (k + 1)), ξ τ ∈ subWKer A W (JSeq k))
    (hderiv : ∀ k : ℕ, ∀ τ ∈ Ioo (τSeq k) (τSeq (k + 1)),
      HasDerivAt ξ (-(projWKer A W (JSeq k) (H.toEuclideanLin (ξ τ)))) τ)
    {τ₁ : ℝ} (hτ₁ : τSeq 0 ≤ τ₁) (hzero : ξ τ₁ = 0) :
    ∀ τ ≥ τ₁, ξ τ = 0 := by
  let L : ℝ := 2 * opNormMat H
  let energy : ℝ → ℝ := fun τ ↦ Real.exp (-L * τ) * ‖ξ τ‖ ^ 2
  have henergy_cont : ContinuousOn energy (Ici (τSeq 0)) :=
    ((continuous_const.mul continuous_id).rexp.continuousOn).mul (hcont.norm.pow 2)
  have henergy_anti : AntitoneOn energy (Ici (τSeq 0)) := by
    refine antitoneOn_Ici_of_piecewise hmono hlim fun k ↦ ?_
    have hIcc_sub : Icc (τSeq k) (τSeq (k + 1)) ⊆ Ici (τSeq 0) := fun _ h ↦
      (hmono.monotone (Nat.zero_le k)).trans h.1
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (henergy_cont.mono hIcc_sub) ?_ ?_
    · rw [interior_Icc]
      intro τ hτ
      have hderiv_τ := hderiv k τ hτ
      have hExp : HasDerivAt (fun s ↦ Real.exp (-L * s)) (Real.exp (-L * τ) * (-L)) τ := by
        simpa [Function.comp_def, mul_comm] using
          (hasDerivAt_id τ |>.const_mul (-L)).exp
      exact (hExp.mul hderiv_τ.norm_sq).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro τ hτ
      have hderiv_τ := hderiv k τ hτ
      have hExp : HasDerivAt (fun s ↦ Real.exp (-L * s)) (Real.exp (-L * τ) * (-L)) τ := by
        simpa [Function.comp_def, mul_comm] using
          (hasDerivAt_id τ |>.const_mul (-L)).exp
      have hN : HasDerivAt energy (Real.exp (-L * τ) *
          (2 * ⟪ξ τ, -(projWKer A W (JSeq k) (H.toEuclideanLin (ξ τ)))⟫_ℝ -
            L * ‖ξ τ‖ ^ 2)) τ := by
        exact (hExp.mul hderiv_τ.norm_sq).congr_deriv (by ring)
      rw [hN.deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      have hPξ : projWKer A W (JSeq k) (ξ τ) = ξ τ :=
        projWKer_apply_of_mem (hmem k τ ⟨hτ.1.le, hτ.2⟩)
      have hbd : -⟪ξ τ, H.toEuclideanLin (ξ τ)⟫_ℝ ≤ opNormMat H * ‖ξ τ‖ ^ 2 := by
        have h1 : |⟪ξ τ, H.toEuclideanLin (ξ τ)⟫_ℝ| ≤ opNormMat H * ‖ξ τ‖ ^ 2 := by
          calc |⟪ξ τ, H.toEuclideanLin (ξ τ)⟫_ℝ|
              ≤ ‖ξ τ‖ * ‖H.toEuclideanLin (ξ τ)‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖ξ τ‖ * (opNormMat H * ‖ξ τ‖) :=
                mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_opNormMat H _) (norm_nonneg _)
            _ = opNormMat H * ‖ξ τ‖ ^ 2 := by ring
        exact (neg_le_abs _).trans h1
      have hinner : ⟪ξ τ, -(projWKer A W (JSeq k) (H.toEuclideanLin (ξ τ)))⟫_ℝ =
          -⟪ξ τ, H.toEuclideanLin (ξ τ)⟫_ℝ := by
        rw [inner_neg_right, ← inner_projWKer_left, hPξ]
      rw [hinner]
      dsimp only [L]
      linarith
  intro τ hτ
  have hle : energy τ ≤ energy τ₁ := henergy_anti hτ₁ (hτ₁.trans hτ) hτ
  have hzero_e : energy τ₁ = 0 := by simp [energy, hzero]
  have hnn : 0 ≤ energy τ := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hEq : energy τ = 0 := le_antisymm (hle.trans_eq hzero_e) hnn
  have hnorm_sq : ‖ξ τ‖ ^ 2 = 0 := by
    rcases mul_eq_zero.mp hEq with hexp | hsq
    · exact absurd hexp (Real.exp_ne_zero _)
    · exact hsq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)

/-- Spectral stabilization and projection-deflation hierarchy for a
nonvanishing continuous piecewise-linear ODE flow `ξ` satisfying breakpoint nonincrease:
`(i)` the unit direction `θ(τ) = ‖ξ(τ)‖⁻¹ • ξ(τ)` converges to a unit vector `θBar` belonging to
`W ∩ ker(A_J)` and satisfying `P^W_J H θBar = μ θBar` for some `μ ∈ ℝ` and every recurring `J`;
`(ii)` eventually `γ(τ) = ⟪ξ(τ), θBar⟫ > 0`, and `ξ⁺(τ) = (γ(τ))⁻¹ • ξ(τ) - θBar` tends to `0`,
lies in `W⁺ ∩ ker(A_J)`, and satisfies the same projected ODE and breakpoint nonincrease with
`W⁺ = W ∩ {θBar}ᗮ` and `H - μ I`. -/
theorem lem_direction_flow (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (A : Matrix (Fin m) (Fin n) ℝ)
    {τSeq : ℕ → ℝ} (hmono : StrictMono τSeq) (hlim : Tendsto τSeq atTop atTop)
    {JSeq : ℕ → Finset (Fin m)} (hrec : ∀ k : ℕ, ∃ᶠ j in atTop, JSeq j = JSeq k)
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn ξ (Ici (τSeq 0)))
    (hnz : ∀ τ ≥ τSeq 0, ξ τ ≠ 0)
    (hmem : ∀ k : ℕ, ∀ τ ∈ Ico (τSeq k) (τSeq (k + 1)), ξ τ ∈ subWKer A W (JSeq k))
    (hderiv : ∀ k : ℕ, ∀ τ ∈ Ioo (τSeq k) (τSeq (k + 1)),
      HasDerivAt ξ (-(projWKer A W (JSeq k) (H.toEuclideanLin (ξ τ)))) τ)
    (hjump : ∀ k : ℕ,
      ‖projWKer A W (JSeq (k + 1)) (H.toEuclideanLin (ξ (τSeq (k + 1))))‖ ≤
        ‖projWKer A W (JSeq k) (H.toEuclideanLin (ξ (τSeq (k + 1))))‖) :
    ∃ (θBar : EuclideanSpace ℝ (Fin n)) (μ : ℝ),
      ‖θBar‖ = 1 ∧
      Tendsto (fun τ ↦ ‖ξ τ‖⁻¹ • ξ τ) atTop (𝓝 θBar) ∧
      (∀ J : Finset (Fin m), (∃ᶠ k in atTop, JSeq k = J) →
        θBar ∈ subWKer A W J ∧ projWKer A W J (H.toEuclideanLin θBar) = μ • θBar) ∧
      ∃ K₁ : ℕ,
        let γ : ℝ → ℝ := fun τ ↦ ⟪ξ τ, θBar⟫_ℝ
        let ξPlus : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ (γ τ)⁻¹ • ξ τ - θBar
        let WPlus : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := W ⊓ (ℝ ∙ θBar)ᗮ
        let HMinus : Matrix (Fin n) (Fin n) ℝ := H - μ • (1 : Matrix (Fin n) (Fin n) ℝ)
        (∀ τ ≥ τSeq K₁, 0 < γ τ) ∧
        ContinuousOn ξPlus (Ici (τSeq K₁)) ∧
        Tendsto ξPlus atTop (𝓝 0) ∧
        (∀ k : ℕ, ∀ τ ∈ Ico (τSeq (K₁ + k)) (τSeq (K₁ + k + 1)),
          ξPlus τ ∈ subWKer A WPlus (JSeq (K₁ + k))) ∧
        (∀ k : ℕ, ∀ τ ∈ Ioo (τSeq (K₁ + k)) (τSeq (K₁ + k + 1)),
          HasDerivAt ξPlus
            (-(projWKer A WPlus (JSeq (K₁ + k)) (HMinus.toEuclideanLin (ξPlus τ)))) τ) ∧
        (∀ k : ℕ, ∀ τ ∈ Ico (τSeq (K₁ + k)) (τSeq (K₁ + k + 1)),
          HasDerivWithinAt ξPlus
            (-(projWKer A WPlus (JSeq (K₁ + k)) (HMinus.toEuclideanLin (ξPlus τ))))
            (Ici τ) τ) ∧
        (∀ k : ℕ,
          ‖projWKer A WPlus (JSeq (K₁ + k + 1))
              (HMinus.toEuclideanLin (ξPlus (τSeq (K₁ + k + 1))))‖ ≤
            ‖projWKer A WPlus (JSeq (K₁ + k))
              (HMinus.toEuclideanLin (ξPlus (τSeq (K₁ + k + 1))))‖) := by
  classical
  let θ : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ ‖ξ τ‖⁻¹ • ξ τ
  let ϱ : ℝ → ℝ := fun τ ↦ ⟪θ τ, H.toEuclideanLin (θ τ)⟫_ℝ
  let S : Finset (Fin m) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun J ↦ projWKer A W J ∘L H.toEuclideanLin.toContinuousLinearMap ∘L projWKer A W J
  let psiPiece : Finset (Fin m) → ℝ → ℝ := fun J τ ↦ ‖S J (θ τ)‖ ^ 2 - (ϱ τ) ^ 2
  let psi : ℝ → ℝ := fun τ ↦ psiPiece (JSeq (pieceIdxInf τSeq τ)) τ
  have hθ_norm : ∀ τ ≥ τSeq 0, ‖θ τ‖ = 1 := fun τ hτ ↦ by
    dsimp only [θ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hnz τ hτ))),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hnz τ hτ))]
  have hθ_cont : ContinuousOn θ (Ici (τSeq 0)) :=
    (hcont.norm.inv₀ fun τ hτ ↦ norm_ne_zero_iff.mpr (hnz τ hτ)).smul hcont
  have hϱ_cont : ContinuousOn ϱ (Ici (τSeq 0)) :=
    hθ_cont.inner (H.toEuclideanLin.toContinuousLinearMap.continuous.comp_continuousOn hθ_cont)
  have hϱ_bd : ∀ τ ≥ τSeq 0, |ϱ τ| ≤ opNormMat H := fun τ hτ ↦ by
    calc |⟪θ τ, H.toEuclideanLin (θ τ)⟫_ℝ|
        ≤ ‖θ τ‖ * ‖H.toEuclideanLin (θ τ)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖θ τ‖ * (opNormMat H * ‖θ τ‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_opNormMat H _) (norm_nonneg _)
      _ = opNormMat H := by rw [hθ_norm τ hτ]; ring
  have hθ_mem_Icc : ∀ k : ℕ, ∀ τ ∈ Icc (τSeq k) (τSeq (k + 1)), θ τ ∈ subWKer A W (JSeq k) :=
    fun k τ hτ ↦ by
      refine Submodule.smul_mem _ _ ?_
      rcases hτ.2.eq_or_lt with rfl | hlt
      · exact mem_subWKer_endpoint hmono hcont hmem k
      · exact hmem k τ ⟨hτ.1, hlt⟩
  have hS_θ_eq : ∀ k : ℕ, ∀ τ ∈ Icc (τSeq k) (τSeq (k + 1)),
      S (JSeq k) (θ τ) = projWKer A W (JSeq k) (H.toEuclideanLin (θ τ)) := fun k τ hτ ↦ by
    simp only [S, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
    rw [projWKer_apply_of_mem (hθ_mem_Icc k τ hτ)]
  have hinner_S_θ : ∀ k : ℕ, ∀ τ ∈ Icc (τSeq k) (τSeq (k + 1)),
      ⟪θ τ, S (JSeq k) (θ τ)⟫_ℝ = ϱ τ := fun k τ hτ ↦ by
    rw [hS_θ_eq k τ hτ, ← inner_projWKer_left, projWKer_apply_of_mem (hθ_mem_Icc k τ hτ)]
  have hθ_deriv : ∀ k : ℕ, ∀ τ ∈ Ioo (τSeq k) (τSeq (k + 1)),
      HasDerivAt θ (-(S (JSeq k) (θ τ)) + ϱ τ • θ τ) τ := fun k τ hτ ↦ by
    have hτ_ge : τSeq 0 ≤ τ := (hmono.monotone (Nat.zero_le k)).trans hτ.1.le
    have hξ_ne : ξ τ ≠ 0 := hnz τ hτ_ge
    have hnorm_pos : 0 < ‖ξ τ‖ := norm_pos_iff.mpr hξ_ne
    have hξ_d := hderiv k τ hτ
    have hnorm_sq : HasDerivAt (fun s ↦ ‖ξ s‖ ^ 2)
        (2 * ⟪ξ τ, -(projWKer A W (JSeq k) (H.toEuclideanLin (ξ τ)))⟫_ℝ) τ := hξ_d.norm_sq
    have hnorm : HasDerivAt (fun s ↦ ‖ξ s‖)
        (⟪θ τ, -(projWKer A W (JSeq k) (H.toEuclideanLin (ξ τ)))⟫_ℝ) τ := by
      have hsq_eq : (fun s ↦ Real.sqrt (‖ξ s‖ ^ 2)) = fun s ↦ ‖ξ s‖ :=
        funext fun s ↦ Real.sqrt_sq (norm_nonneg _)
      have hs := hnorm_sq.sqrt (pow_ne_zero 2 hnorm_pos.ne')
      rw [hsq_eq] at hs
      refine hs.congr_deriv ?_
      rw [Real.sqrt_sq hnorm_pos.le, show θ τ = ‖ξ τ‖⁻¹ • ξ τ from rfl, inner_smul_left]
      simp only [conj_trivial]
      field_simp [hnorm_pos.ne']
    have hinv : HasDerivAt (fun s ↦ ‖ξ s‖⁻¹)
        ((-⟪θ τ, -(projWKer A W (JSeq k) (H.toEuclideanLin (ξ τ)))⟫_ℝ) / ‖ξ τ‖ ^ 2) τ :=
      hnorm.inv hnorm_pos.ne'
    refine (hinv.smul hξ_d).congr_deriv ?_
    have hPξ : projWKer A W (JSeq k) (ξ τ) = ξ τ :=
      projWKer_apply_of_mem (hmem k τ ⟨hτ.1.le, hτ.2⟩)
    have hSξ : S (JSeq k) (ξ τ) = projWKer A W (JSeq k) (H.toEuclideanLin (ξ τ)) := by
      simp only [S, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', hPξ]
    have h1 : ‖ξ τ‖⁻¹ • -(projWKer A W (JSeq k) (H.toEuclideanLin (ξ τ))) =
        -(S (JSeq k) (θ τ)) := by
      simp only [smul_neg, ← map_smul, show ‖ξ τ‖⁻¹ • ξ τ = θ τ from rfl, hS_θ_eq k τ
        ⟨hτ.1.le, hτ.2.le⟩]
    have h2 : ((-⟪θ τ, -(projWKer A W (JSeq k) (H.toEuclideanLin (ξ τ)))⟫_ℝ) / ‖ξ τ‖ ^ 2) •
        ξ τ = ϱ τ • θ τ := by
      rw [inner_neg_right, neg_neg, ← inner_projWKer_left,
        projWKer_apply_of_mem (hθ_mem_Icc k τ ⟨hτ.1.le, hτ.2.le⟩)]
      have hξ_eq : ξ τ = ‖ξ τ‖ • θ τ := by
        dsimp only [θ]; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      have hinner_eq : ⟪θ τ, H.toEuclideanLin (ξ τ)⟫_ℝ = ‖ξ τ‖ * ϱ τ := by
        conv_lhs => rw [hξ_eq, map_smul, real_inner_smul_right]
      rw [hinner_eq]
      conv_lhs => rhs; rw [hξ_eq]
      rw [smul_smul]
      congr 1; field_simp [hnorm_pos.ne']
    rw [h1, h2]
  have hθ_deriv_norm_sq : ∀ k : ℕ, ∀ τ ∈ Ioo (τSeq k) (τSeq (k + 1)),
      ‖-(S (JSeq k) (θ τ)) + ϱ τ • θ τ‖ ^ 2 = psiPiece (JSeq k) τ ∧
      ⟪θ τ, -(S (JSeq k) (θ τ)) + ϱ τ • θ τ⟫_ℝ = 0 := fun k τ hτ ↦ by
    have hτ_ge : τSeq 0 ≤ τ := (hmono.monotone (Nat.zero_le k)).trans hτ.1.le
    have hθ_1 : ‖θ τ‖ = 1 := hθ_norm τ hτ_ge
    have hinner_S := hinner_S_θ k τ ⟨hτ.1.le, hτ.2.le⟩
    have hS_norm_inner : ⟪S (JSeq k) (θ τ), S (JSeq k) (θ τ)⟫_ℝ = ‖S (JSeq k) (θ τ)‖ ^ 2 :=
      real_inner_self_eq_norm_sq _
    have hθ_norm_inner : ⟪θ τ, θ τ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hθ_1, one_pow]
    have hcomm_S : ⟪S (JSeq k) (θ τ), θ τ⟫_ℝ = ϱ τ := by rw [real_inner_comm, hinner_S]
    refine ⟨?_, ?_⟩
    · rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
        real_inner_smul_left, real_inner_smul_right, hS_norm_inner, hθ_norm_inner, hinner_S,
        hcomm_S]
      dsimp only [psiPiece]
      ring
    · rw [inner_add_right, inner_neg_right, real_inner_smul_right, hinner_S, hθ_norm_inner]
      ring
  have hϱ_deriv : ∀ k : ℕ, ∀ τ ∈ Ioo (τSeq k) (τSeq (k + 1)),
      HasDerivAt ϱ (-2 * psiPiece (JSeq k) τ) τ := fun k τ hτ ↦ by
    let Hcl := H.toEuclideanLin.toContinuousLinearMap
    have hθ_d := hθ_deriv k τ hτ
    have hHθ_d : HasDerivAt (fun s ↦ H.toEuclideanLin (θ s))
        (H.toEuclideanLin (-(S (JSeq k) (θ τ)) + ϱ τ • θ τ)) τ :=
      Hcl.hasFDerivAt.comp_hasDerivAt τ hθ_d
    refine (HasDerivAt.inner ℝ hθ_d hHθ_d).congr_deriv ?_
    set v := -(S (JSeq k) (θ τ)) + ϱ τ • θ τ
    have hv_mem : v ∈ subWKer A W (JSeq k) :=
      Submodule.add_mem _ (Submodule.neg_mem _ (by
        simp only [S, ContinuousLinearMap.comp_apply]; exact projWKer_apply_mem _ _ _ _))
        (Submodule.smul_mem _ _ (hθ_mem_Icc k τ ⟨hτ.1.le, hτ.2.le⟩))
    have hcomm : ⟪v, H.toEuclideanLin (θ τ)⟫_ℝ = ⟪θ τ, H.toEuclideanLin v⟫_ℝ := by
      rw [isSymm_toEuclideanLin hH, real_inner_comm]
    have hθv : ⟪θ τ, v⟫_ℝ = 0 := (hθ_deriv_norm_sq k τ hτ).2
    have hS_v : ⟪S (JSeq k) (θ τ), v⟫_ℝ = -psiPiece (JSeq k) τ := by
      rw [show S (JSeq k) (θ τ) = ϱ τ • θ τ - v by dsimp only [v]; abel, inner_sub_left,
        real_inner_smul_left, hθv, mul_zero, zero_sub,
        real_inner_self_eq_norm_sq, (hθ_deriv_norm_sq k τ hτ).1]
    have hinner_θv : ⟪θ τ, H.toEuclideanLin v⟫_ℝ = -psiPiece (JSeq k) τ := by
      rw [isSymm_toEuclideanLin hH, ← projWKer_apply_of_mem hv_mem, ← inner_projWKer_left,
        ← hS_θ_eq k τ ⟨hτ.1.le, hτ.2.le⟩]
      exact hS_v
    rw [hcomm, hinner_θv]
    ring
  have hpsi_nonneg : ∀ τ ≥ τSeq 0, 0 ≤ psi τ := fun τ hτ ↦ by
    obtain ⟨k, hk⟩ := exists_piece_of_Ici hlim hτ
    have heq : psi τ = psiPiece (JSeq k) τ := by dsimp only [psi]; rw [pieceIdxInf_eq hmono k hk]
    rw [heq]
    have h1 := hinner_S_θ k τ ⟨hk.1, hk.2.le⟩
    have hnorm : ‖S (JSeq k) (θ τ) - ϱ τ • θ τ‖ ^ 2 = psiPiece (JSeq k) τ := by
      have hcomm : ⟪S (JSeq k) (θ τ), θ τ⟫_ℝ = ϱ τ := by rw [real_inner_comm, h1]
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        hθ_norm τ hτ, one_pow, mul_one, hcomm]
      dsimp only [psiPiece]; ring
    rw [← hnorm]; exact sq_nonneg _
  have hϱ_anti : AntitoneOn ϱ (Ici (τSeq 0)) := by
    refine antitoneOn_Ici_of_piecewise hmono hlim fun k ↦ ?_
    have hIcc_sub : Icc (τSeq k) (τSeq (k + 1)) ⊆ Ici (τSeq 0) := fun _ h ↦
      (hmono.monotone (Nat.zero_le k)).trans h.1
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hϱ_cont.mono hIcc_sub) ?_ ?_
    · rw [interior_Icc]
      exact fun τ hτ ↦ (hϱ_deriv k τ hτ).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro τ hτ
      rw [(hϱ_deriv k τ hτ).deriv]
      have hψ_nn : 0 ≤ psiPiece (JSeq k) τ := by
        have hp := hpsi_nonneg τ ((hmono.monotone (Nat.zero_le k)).trans hτ.1.le)
        have hpeq : psi τ = psiPiece (JSeq k) τ := by
          dsimp only [psi]; rw [pieceIdxInf_eq hmono k ⟨hτ.1.le, hτ.2⟩]
        rwa [← hpeq]
      linarith
  let μ : ℝ := sInf (ϱ '' Ici (τSeq 0))
  have hϱ_bddBelow : BddBelow (ϱ '' Ici (τSeq 0)) :=
    ⟨-opNormMat H, by rintro _ ⟨τ, hτ, rfl⟩; exact neg_le_of_abs_le (hϱ_bd τ hτ)⟩
  have hμ_le : ∀ τ ≥ τSeq 0, μ ≤ ϱ τ := fun τ hτ ↦ csInf_le hϱ_bddBelow ⟨τ, hτ, rfl⟩
  have hϱ_lim : Tendsto ϱ atTop (𝓝 μ) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨_, ⟨τ₀, hτ₀, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (Set.Nonempty.image ϱ ⟨τSeq 0, le_rfl⟩) (lt_add_of_pos_right μ hε)
    refine ⟨τ₀, fun τ hτ ↦ ?_⟩
    have hle1 : μ ≤ ϱ τ := hμ_le τ (hτ₀.trans hτ)
    have hle2 : ϱ τ ≤ ϱ τ₀ := hϱ_anti hτ₀ (hτ₀.trans hτ) hτ
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)]
    linarith
  have hpsiPiece_cont : ∀ k : ℕ, ContinuousOn (psiPiece (JSeq k)) (Icc (τSeq k) (τSeq (k + 1))) :=
    fun k ↦ by
      have hIcc_sub : Icc (τSeq k) (τSeq (k + 1)) ⊆ Ici (τSeq 0) := fun _ h ↦
        (hmono.monotone (Nat.zero_le k)).trans h.1
      exact ((S (JSeq k)).continuous.comp_continuousOn (hθ_cont.mono hIcc_sub)).norm.pow 2
        |>.sub ((hϱ_cont.mono hIcc_sub).pow 2)
  have hpsi_int : ∀ u v : ℝ, τSeq 0 ≤ u → u ≤ v →
      IntervalIntegrable psi volume u v ∧ ∫ ρ in u..v, psi ρ = (ϱ u - ϱ v) / 2 := by
    have hpiece_int : ∀ k a b : ℝ, ∀ idx : ℕ, τSeq idx ≤ a → a ≤ b → b ≤ τSeq (idx + 1) →
        IntervalIntegrable psi volume a b ∧ ∫ ρ in a..b, psi ρ = (ϱ a - ϱ b) / 2 := by
      intro _ a b idx ha hab hb
      let g : ℝ → ℝ := fun ρ ↦ psiPiece (JSeq idx) ρ
      have hg_cont : ContinuousOn g (Icc a b) :=
        (hpsiPiece_cont idx).mono (Icc_subset_Icc ha hb)
      have hg_int : IntervalIntegrable g volume a b := hg_cont.intervalIntegrable_of_Icc hab
      have hIcc_sub : Icc a b ⊆ Ici (τSeq 0) := fun ρ h ↦
        (hmono.monotone (Nat.zero_le idx)).trans (ha.trans h.1)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
        (hϱ_cont.mono hIcc_sub) (fun ρ hρ ↦ hϱ_deriv idx ρ ⟨ha.trans_lt hρ.1, hρ.2.trans_le hb⟩)
        (hg_int.const_mul (-2))
      have hae : ∀ᵐ ρ ∂volume, ρ ∈ Ι a b → psi ρ = g ρ := by
        rw [uIoc_of_le hab]
        have hsing : volume ({b} : Set ℝ) = 0 := Real.volume_singleton
        filter_upwards [compl_mem_ae_iff.mpr hsing] with ρ hρ hmem
        have hρ_lt : ρ < b := lt_of_le_of_ne hmem.2 (Set.mem_compl_singleton_iff.mp hρ)
        have hIco : ρ ∈ Ico (τSeq idx) (τSeq (idx + 1)) :=
          ⟨ha.trans hmem.1.le, hρ_lt.trans_le hb⟩
        dsimp only [psi, g]
        rw [pieceIdxInf_eq hmono idx hIco]
      have hpsi_i : IntervalIntegrable psi volume a b :=
        hg_int.congr_ae (Filter.EventuallyEq.symm ((ae_restrict_iff' measurableSet_uIoc).mpr hae))
      have hint_eq : ∫ ρ in a..b, psi ρ = ∫ ρ in a..b, g ρ :=
        intervalIntegral.integral_congr_ae hae
      have hval : ∫ ρ in a..b, (-2 : ℝ) * g ρ = (-2 : ℝ) * ∫ ρ in a..b, g ρ :=
        intervalIntegral.integral_const_mul (-2) g
      rw [hval] at hftc
      refine ⟨hpsi_i, ?_⟩
      rw [hint_eq]
      linarith
    have hstitch : ∀ d : ℕ, ∀ u v : ℝ, τSeq 0 ≤ u → u ≤ v → v ≤ τSeq (d + 1) →
        IntervalIntegrable psi volume u v ∧ ∫ ρ in u..v, psi ρ = (ϱ u - ϱ v) / 2 := fun d ↦ by
      induction d with
      | zero => intro u v hu0 huv hv1; exact hpiece_int 0 u v 0 hu0 huv hv1
      | succ d ih =>
        intro u v hu0 huv hv1
        rcases le_or_gt v (τSeq (d + 1)) with hv_le | hv_gt
        · exact ih u v hu0 huv hv_le
        · rcases le_or_gt (τSeq (d + 1)) u with hu_ge | hu_lt
          · exact hpiece_int (d + 1) u v (d + 1) hu_ge huv hv1
          · obtain ⟨hi1, heq1⟩ := ih u (τSeq (d + 1)) hu0 hu_lt.le le_rfl
            obtain ⟨hi2, heq2⟩ := hpiece_int (d + 1) (τSeq (d + 1)) v (d + 1) le_rfl hv_gt.le hv1
            refine ⟨hi1.trans hi2, ?_⟩
            rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, heq1, heq2]
            ring
    intro u v hu0 huv
    obtain ⟨kv, hkv⟩ := exists_piece_of_Ici hlim (hu0.trans huv)
    exact hstitch kv u v hu0 huv hkv.2.le
  have hgk_anti : ∀ k : ℕ, AntitoneOn
      (fun τ ↦ Real.exp (-4 * opNormMat H * τ) * psiPiece (JSeq k) τ)
      (Icc (τSeq k) (τSeq (k + 1))) := fun k ↦ by
    let gk : ℝ → ℝ := fun τ ↦ Real.exp (-4 * opNormMat H * τ) * psiPiece (JSeq k) τ
    have hgk_cont : ContinuousOn gk (Icc (τSeq k) (τSeq (k + 1))) :=
      ((continuous_const.mul continuous_id).rexp.continuousOn).mul (hpsiPiece_cont k)
    have hgk_deriv : ∀ τ ∈ Ioo (τSeq k) (τSeq (k + 1)),
        HasDerivAt gk (Real.exp (-4 * opNormMat H * τ) *
          (2 * ⟪S (JSeq k) (θ τ), S (JSeq k) (-(S (JSeq k) (θ τ)) + ϱ τ • θ τ)⟫_ℝ -
            2 * ϱ τ * (-2 * psiPiece (JSeq k) τ) -
            4 * opNormMat H * psiPiece (JSeq k) τ)) τ := fun τ hτ ↦ by
      let Scl := S (JSeq k)
      have hθ_d := hθ_deriv k τ hτ
      have hSθ_d : HasDerivAt (fun s ↦ Scl (θ s)) (Scl (-(Scl (θ τ)) + ϱ τ • θ τ)) τ :=
        Scl.hasFDerivAt.comp_hasDerivAt τ hθ_d
      have hϱ_d := hϱ_deriv k τ hτ
      have hpsi_d : HasDerivAt (psiPiece (JSeq k))
          (2 * ⟪Scl (θ τ), Scl (-(Scl (θ τ)) + ϱ τ • θ τ)⟫_ℝ -
            2 * ϱ τ * (-2 * psiPiece (JSeq k) τ)) τ :=
        (hSθ_d.norm_sq.sub (hϱ_d.pow 2)).congr_deriv (by
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
      have hExp : HasDerivAt (fun s ↦ Real.exp (-4 * opNormMat H * s))
          (Real.exp (-4 * opNormMat H * τ) * (-4 * opNormMat H)) τ := by
        simpa [Function.comp_def, mul_comm] using
          (hasDerivAt_id τ |>.const_mul (-4 * opNormMat H)).exp
      exact (hExp.mul hpsi_d).congr_deriv (by ring)
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hgk_cont ?_ ?_
    · rw [interior_Icc]
      exact fun τ hτ ↦ (hgk_deriv τ hτ).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro τ hτ
      rw [(hgk_deriv τ hτ).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      set v := -(S (JSeq k) (θ τ)) + ϱ τ • θ τ
      have hv_norm_sq : ‖v‖ ^ 2 = psiPiece (JSeq k) τ := (hθ_deriv_norm_sq k τ hτ).1
      have hθv : ⟪θ τ, v⟫_ℝ = 0 := (hθ_deriv_norm_sq k τ hτ).2
      have hS_symm : ∀ u x : EuclideanSpace ℝ (Fin n),
          ⟪S (JSeq k) u, x⟫_ℝ = ⟪u, S (JSeq k) x⟫_ℝ := fun u x ↦
        symOp_isSymmetric A W H hH (JSeq k) u x
      have hterm1 : ⟪ϱ τ • θ τ, S (JSeq k) v⟫_ℝ = -ϱ τ * psiPiece (JSeq k) τ := by
        rw [real_inner_smul_left, ← hS_symm (θ τ) v,
          show S (JSeq k) (θ τ) = ϱ τ • θ τ - v by dsimp only [v]; abel, inner_sub_left,
          real_inner_smul_left, hθv, mul_zero, zero_sub,
          real_inner_self_eq_norm_sq, hv_norm_sq]
        ring
      have hterm2 : ⟪-v, S (JSeq k) v⟫_ℝ ≤ opNormMat H * psiPiece (JSeq k) τ := by
        rw [inner_neg_left, ← hv_norm_sq]
        have h1 : |⟪v, S (JSeq k) v⟫_ℝ| ≤ opNormMat H * ‖v‖ ^ 2 := by
          calc |⟪v, S (JSeq k) v⟫_ℝ|
              ≤ ‖v‖ * ‖S (JSeq k) v‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖v‖ * (opNormMat H * ‖v‖) := mul_le_mul_of_nonneg_left
                (norm_symOp_apply_le A W H (JSeq k) v) (norm_nonneg _)
            _ = opNormMat H * ‖v‖ ^ 2 := by ring
        exact (neg_le_abs _).trans h1
      have hS_split : ⟪S (JSeq k) (θ τ), S (JSeq k) v⟫_ℝ =
          ⟪ϱ τ • θ τ, S (JSeq k) v⟫_ℝ + ⟪-v, S (JSeq k) v⟫_ℝ := by
        rw [show S (JSeq k) (θ τ) = ϱ τ • θ τ + -v by dsimp only [v]; abel, inner_add_left]
      have hϱ_le : ϱ τ ≤ opNormMat H :=
        (le_abs_self _).trans (hϱ_bd τ ((hmono.monotone (Nat.zero_le k)).trans hτ.1.le))
      have hψ_nn : 0 ≤ psiPiece (JSeq k) τ := hv_norm_sq ▸ sq_nonneg _
      nlinarith
  have hpsi_exp_anti : AntitoneOn (fun τ ↦ Real.exp (-4 * opNormMat H * τ) * psi τ)
      (Ici (τSeq 0)) := by
    refine antitoneOn_Ici_of_piecewise_jump hmono hlim ?_ ?_
    · intro k u v hu1 huv hv2
      have hgu : Real.exp (-4 * opNormMat H * u) * psi u =
          Real.exp (-4 * opNormMat H * u) * psiPiece (JSeq k) u := by
        dsimp only [psi]; rw [pieceIdxInf_eq hmono k ⟨hu1, huv.trans_lt hv2⟩]
      have hgv : Real.exp (-4 * opNormMat H * v) * psi v =
          Real.exp (-4 * opNormMat H * v) * psiPiece (JSeq k) v := by
        dsimp only [psi]; rw [pieceIdxInf_eq hmono k ⟨hu1.trans huv, hv2⟩]
      rw [hgu, hgv]
      exact hgk_anti k ⟨hu1, (huv.trans_lt hv2).le⟩ ⟨hu1.trans huv, hv2.le⟩ huv
    · intro k u hu1 hu2
      have hgk_ant := hgk_anti k ⟨hu1, hu2.le⟩ ⟨(hmono (Nat.lt_succ_self k)).le, le_rfl⟩ hu2.le
      have hjump_psi : psi (τSeq (k + 1)) ≤ psiPiece (JSeq k) (τSeq (k + 1)) := by
        have hidx1 : pieceIdxInf τSeq (τSeq (k + 1)) = k + 1 :=
          pieceIdxInf_eq hmono (k + 1) ⟨le_rfl, hmono (Nat.lt_succ_self (k + 1))⟩
        have hS1 : S (JSeq (k + 1)) (θ (τSeq (k + 1))) =
            ‖ξ (τSeq (k + 1))‖⁻¹ • projWKer A W (JSeq (k + 1))
              (H.toEuclideanLin (ξ (τSeq (k + 1)))) := by
          rw [hS_θ_eq (k + 1) _ ⟨le_rfl, (hmono (Nat.lt_succ_self (k + 1))).le⟩]
          simp only [θ, map_smul]
        have hS0 : S (JSeq k) (θ (τSeq (k + 1))) =
            ‖ξ (τSeq (k + 1))‖⁻¹ • projWKer A W (JSeq k)
              (H.toEuclideanLin (ξ (τSeq (k + 1)))) := by
          rw [hS_θ_eq k _ ⟨(hmono (Nat.lt_succ_self k)).le, le_rfl⟩]
          simp only [θ, map_smul]
        have hnorm_le : ‖S (JSeq (k + 1)) (θ (τSeq (k + 1)))‖ ≤
            ‖S (JSeq k) (θ (τSeq (k + 1)))‖ := by
          rw [hS1, hS0, norm_smul, norm_smul]
          exact mul_le_mul_of_nonneg_left (hjump k) (norm_nonneg _)
        dsimp only [psi, psiPiece]
        rw [hidx1]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        linarith
      have hgu : Real.exp (-4 * opNormMat H * u) * psi u =
          Real.exp (-4 * opNormMat H * u) * psiPiece (JSeq k) u := by
        dsimp only [psi]; rw [pieceIdxInf_eq hmono k ⟨hu1, hu2⟩]
      have hj_le : Real.exp (-4 * opNormMat H * τSeq (k + 1)) * psi (τSeq (k + 1)) ≤
          Real.exp (-4 * opNormMat H * τSeq (k + 1)) * psiPiece (JSeq k) (τSeq (k + 1)) :=
        mul_le_mul_of_nonneg_left hjump_psi (Real.exp_pos _).le
      rw [hgu]
      exact hj_le.trans hgk_ant
  have hpsi_lim : Tendsto psi atTop (𝓝 0) := by
    have hbd_lim : Tendsto (fun τ : ℝ ↦ Real.exp (4 * opNormMat H) * ((ϱ (τ - 1) - ϱ τ) / 2))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun τ : ℝ ↦ ϱ (τ - 1)) atTop (𝓝 μ) :=
        hϱ_lim.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
      simpa using ((h1.sub hϱ_lim).div_const 2).const_mul (Real.exp (4 * opNormMat H))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd_lim
      (eventually_atTop.mpr ⟨τSeq 0, fun τ hτ ↦ hpsi_nonneg τ hτ⟩)
      (eventually_atTop.mpr ⟨τSeq 0 + 1, fun τ hτ ↦ ?_⟩)
    have hτ1 : τSeq 0 ≤ τ - 1 := by linarith
    have hmono_int : ∀ ρ ∈ Ioo (τ - 1) τ, psi τ ≤ Real.exp (4 * opNormMat H) * psi ρ :=
      fun ρ hρ ↦ by
        have hρ_ge : τSeq 0 ≤ ρ := hτ1.trans hρ.1.le
        have hle := hpsi_exp_anti hρ_ge (hτ1.trans (by linarith)) hρ.2.le
        have h1 : psi τ ≤ Real.exp (4 * opNormMat H * (τ - ρ)) * psi ρ := by
          calc psi τ = Real.exp (4 * opNormMat H * τ) *
                (Real.exp (-4 * opNormMat H * τ) * psi τ) := by
                  rw [← mul_assoc, ← Real.exp_add, show 4 * opNormMat H * τ +
                    (-4 * opNormMat H * τ) = 0 by ring, Real.exp_zero, one_mul]
            _ ≤ Real.exp (4 * opNormMat H * τ) *
                (Real.exp (-4 * opNormMat H * ρ) * psi ρ) :=
                mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
            _ = Real.exp (4 * opNormMat H * (τ - ρ)) * psi ρ := by
                rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        have h2 : Real.exp (4 * opNormMat H * (τ - ρ)) ≤ Real.exp (4 * opNormMat H) :=
          Real.exp_le_exp.mpr (by nlinarith [opNormMat_nonneg H, hρ.1, hρ.2])
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (hpsi_nonneg ρ hρ_ge))
    obtain ⟨hInt, hEq⟩ := hpsi_int (τ - 1) τ hτ1 (by linarith)
    have hle_int : ∫ _ in (τ - 1)..τ, psi τ ≤
        ∫ ρ in (τ - 1)..τ, Real.exp (4 * opNormMat H) * psi ρ :=
      intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) intervalIntegrable_const
        (hInt.const_mul _) hmono_int
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hEq] at hle_int
    simpa [sub_sub_cancel] using hle_int
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let eigenB := fun J : Finset (Fin m) ↦ (symOp_isSymmetric A W H hH J).eigenvectorBasis hfinrank
  let eigenL := fun J : Finset (Fin m) ↦ (symOp_isSymmetric A W H hH J).eigenvalues hfinrank
  have hS_inner_eigen : ∀ (J : Finset (Fin m)) (i : Fin n) (v : EuclideanSpace ℝ (Fin n)),
      ⟪eigenB J i, S J v⟫_ℝ = eigenL J i * ⟪eigenB J i, v⟫_ℝ := fun J i v ↦ by
    have hrep := (symOp_isSymmetric A W H hH J).eigenvectorBasis_apply_self_apply hfinrank v i
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply] at hrep
    exact hrep
  have hpsi_sum_at : ∀ (k : ℕ) (τ : ℝ), τ ∈ Ico (τSeq k) (τSeq (k + 1)) →
      psi τ = ∑ i : Fin n,
        (eigenL (JSeq k) i - ϱ τ) ^ 2 * ⟪eigenB (JSeq k) i, θ τ⟫_ℝ ^ 2 := fun k τ hτ ↦ by
    have hτ0 : τSeq 0 ≤ τ := (hmono.monotone (Nat.zero_le k)).trans hτ.1
    have hidx : pieceIdxInf τSeq τ = k := pieceIdxInf_eq hmono k hτ
    have hnorm_eq : psi τ = ‖S (JSeq k) (θ τ) - ϱ τ • θ τ‖ ^ 2 := by
      have h1 := hinner_S_θ k τ ⟨hτ.1, hτ.2.le⟩
      have hcomm : ⟪S (JSeq k) (θ τ), θ τ⟫_ℝ = ϱ τ := by rw [real_inner_comm, h1]
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        hθ_norm τ hτ0, one_pow, mul_one, hcomm]
      dsimp only [psi, psiPiece]; rw [hidx]; ring
    rw [hnorm_eq, ← (eigenB (JSeq k)).sum_sq_inner_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sub_right, inner_smul_right, hS_inner_eigen]
    ring
  have heig_mem : ∀ J : Finset (Fin m), (∃ᶠ k in atTop, JSeq k = J) →
      ∃ i : Fin n, eigenL J i = μ := fun J hJ ↦ by
    have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h0 : ξ (τSeq 0) = 0 := by
        ext i; exact absurd (Finset.mem_univ i) (h ▸ Finset.notMem_empty i)
      exact hnz (τSeq 0) le_rfl h0
    have hmin_lt : ∀ ε > 0, ∃ i : Fin n, |eigenL J i - μ| < ε := fun ε hε ↦ by
      obtain ⟨T₁, hT₁⟩ :=
        Metric.tendsto_atTop.mp hpsi_lim ((ε / 2) ^ 2) (sq_pos_of_pos (half_pos hε))
      obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hϱ_lim (ε / 2) (half_pos hε)
      have hev_T : ∀ᶠ k in atTop, max (τSeq 0) (max T₁ T₂) ≤ τSeq k :=
        hlim.eventually (Filter.eventually_ge_atTop _)
      obtain ⟨k, hk_eq, hk_T⟩ := (hJ.and_eventually hev_T).exists
      have hk0 : τSeq 0 ≤ τSeq k := (le_max_left _ _).trans hk_T
      have hk1 : T₁ ≤ τSeq k := (le_max_left T₁ T₂ |>.trans (le_max_right _ _)).trans hk_T
      have hk2 : T₂ ≤ τSeq k := (le_max_right T₁ T₂ |>.trans (le_max_right _ _)).trans hk_T
      have hpsi_lt : psi (τSeq k) < (ε / 2) ^ 2 := by
        have h := hT₁ (τSeq k) hk1
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hpsi_nonneg _ hk0)] at h
        exact h
      have hϱ_lt : |ϱ (τSeq k) - μ| < ε / 2 := by
        simpa [Real.dist_eq] using hT₂ (τSeq k) hk2
      have hpsi_sum : psi (τSeq k) =
          ∑ i : Fin n, (eigenL J i - ϱ (τSeq k)) ^ 2 * ⟪eigenB J i, θ (τSeq k)⟫_ℝ ^ 2 := by
        simpa [hk_eq] using hpsi_sum_at k (τSeq k) ⟨le_rfl, hmono (Nat.lt_succ_self k)⟩
      have hsum_1 : ∑ i : Fin n, ⟪eigenB J i, θ (τSeq k)⟫_ℝ ^ 2 = 1 := by
        rw [(eigenB J).sum_sq_inner_right, hθ_norm _ hk0, one_pow]
      have hex_i : ∃ i : Fin n, (eigenL J i - ϱ (τSeq k)) ^ 2 ≤ psi (τSeq k) := by
        by_contra hno
        push Not at hno
        have hpos_i : ∃ i : Fin n, 0 < ⟪eigenB J i, θ (τSeq k)⟫_ℝ ^ 2 := by
          by_contra hzero_all
          push Not at hzero_all
          have h0 : ∑ i : Fin n, ⟪eigenB J i, θ (τSeq k)⟫_ℝ ^ 2 = 0 :=
            Finset.sum_eq_zero fun i _ ↦ le_antisymm (hzero_all i) (sq_nonneg _)
          linarith
        obtain ⟨i₀, hi₀⟩ := hpos_i
        have hstrict : psi (τSeq k) * ∑ i : Fin n, ⟪eigenB J i, θ (τSeq k)⟫_ℝ ^ 2 <
            ∑ i : Fin n, (eigenL J i - ϱ (τSeq k)) ^ 2 * ⟪eigenB J i, θ (τSeq k)⟫_ℝ ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (hno i).le (sq_nonneg _))
            ⟨i₀, Finset.mem_univ _, mul_lt_mul_of_pos_right (hno i₀) hi₀⟩
        rw [hsum_1, mul_one, ← hpsi_sum] at hstrict
        exact hstrict.false
      obtain ⟨i, hi⟩ := hex_i
      have hi_abs : |eigenL J i - ϱ (τSeq k)| < ε / 2 := by
        have h1 : |eigenL J i - ϱ (τSeq k)| ^ 2 < (ε / 2) ^ 2 := by
          rw [sq_abs]; exact hi.trans_lt hpsi_lt
        exact lt_of_pow_lt_pow_left₀ 2 (half_pos hε).le h1
      refine ⟨i, ?_⟩
      calc |eigenL J i - μ| = |(eigenL J i - ϱ (τSeq k)) + (ϱ (τSeq k) - μ)| := by ring_nf
        _ ≤ |eigenL J i - ϱ (τSeq k)| + |ϱ (τSeq k) - μ| := abs_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hi_abs hϱ_lt
        _ = ε := add_halves ε
    let dmin : ℝ := Finset.univ.inf' hne_fin (fun i : Fin n ↦ |eigenL J i - μ|)
    have hdmin0 : dmin = 0 := by
      refine le_antisymm ?_ ((Finset.le_inf'_iff hne_fin _).mpr fun i _ ↦ abs_nonneg _)
      by_contra! hpos
      obtain ⟨i, hi⟩ := hmin_lt dmin hpos
      exact ((Finset.inf'_le (fun i : Fin n ↦ |eigenL J i - μ|) (Finset.mem_univ i)).trans_lt
        hi).false
    obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_inf' hne_fin (fun i : Fin n ↦ |eigenL J i - μ|)
    change dmin = |eigenL J i - μ| at hi_eq
    rw [hdmin0] at hi_eq
    exact ⟨i, sub_eq_zero.mp (abs_eq_zero.mp hi_eq.symm)⟩
  let gapSet : Finset ℝ :=
    ((Finset.univ : Finset (Finset (Fin m) × Fin n)).image
      fun p ↦ |eigenL p.1 p.2 - μ|).filter (0 < ·)
  let δ : ℝ := if hne : gapSet.Nonempty then gapSet.min' hne else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hne
    · exact (Finset.mem_filter.mp (Finset.min'_mem gapSet hne)).2
    · exact zero_lt_one
  have hδ_le : ∀ J : Finset (Fin m), ∀ i : Fin n, eigenL J i ≠ μ → δ ≤ |eigenL J i - μ| :=
    fun J i hne ↦ by
      have hmem_g : |eigenL J i - μ| ∈ gapSet := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨(J, i), Finset.mem_univ _, rfl⟩, abs_pos.mpr (sub_ne_zero.mpr hne)⟩
      have hne_g : gapSet.Nonempty := ⟨_, hmem_g⟩
      dsimp only [δ]
      split_ifs
      exact Finset.min'_le gapSet _ hmem_g
  let κ : ℝ := Real.sqrt (8 * (1 + opNormMat H) / δ ^ 2)
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (by positivity [opNormMat_nonneg H, hδ_pos])
  obtain ⟨T_gap, hT_gap⟩ := Metric.tendsto_atTop.mp hϱ_lim (δ / 2) (half_pos hδ_pos)
  let τ₁ : ℝ := max (τSeq 0) T_gap
  have hτ₁_ge : τSeq 0 ≤ τ₁ := le_max_left _ _
  have hgap_bd : ∀ τ ≥ τ₁, 0 ≤ ϱ τ - μ ∧ ϱ τ - μ ≤ κ ^ 2 * psi τ := fun τ hτ ↦ by
    have hτ_ge0 : τSeq 0 ≤ τ := hτ₁_ge.trans hτ
    have hnn : 0 ≤ ϱ τ - μ := sub_nonneg.mpr (hμ_le τ hτ_ge0)
    have hϱ_near : ϱ τ - μ ≤ δ / 2 := by
      have h1 := hT_gap τ ((le_max_right _ _).trans hτ)
      rw [Real.dist_eq, abs_of_nonneg hnn] at h1
      exact h1.le
    obtain ⟨k, hk⟩ := exists_piece_of_Ici hlim hτ_ge0
    let J := JSeq k
    have hpsi_sum : psi τ =
        ∑ i : Fin n, (eigenL J i - ϱ τ) ^ 2 * ⟪eigenB J i, θ τ⟫_ℝ ^ 2 :=
      hpsi_sum_at k τ hk
    have hϱ_sum : ϱ τ - μ =
        ∑ i : Fin n, (eigenL J i - μ) * ⟪eigenB J i, θ τ⟫_ℝ ^ 2 := by
      have hS_repr : S J (θ τ) = ∑ i : Fin n, (eigenL J i * ⟪eigenB J i, θ τ⟫_ℝ) • eigenB J i := by
        conv_lhs => rw [← (eigenB J).sum_repr' (S J (θ τ))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hS_inner_eigen]
      have hϱ_eq : ϱ τ = ∑ i : Fin n, eigenL J i * ⟪eigenB J i, θ τ⟫_ℝ ^ 2 := by
        have h1 := hinner_S_θ k τ ⟨hk.1, hk.2.le⟩
        change ⟪θ τ, S J (θ τ)⟫_ℝ = ϱ τ at h1
        rw [← h1, hS_repr, inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_smul_right, real_inner_comm (θ τ) (eigenB J i)]
        ring
      conv_lhs =>
        rw [hϱ_eq, show μ = ∑ i : Fin n, μ * ⟪eigenB J i, θ τ⟫_ℝ ^ 2 by
          rw [← Finset.mul_sum, (eigenB J).sum_sq_inner_right, hθ_norm τ hτ_ge0, one_pow, mul_one],
          ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have heig_bd : ∀ i : Fin n, |eigenL J i| ≤ opNormMat H := fun i ↦ by
      have hev : S J (eigenB J i) = eigenL J i • eigenB J i :=
        (symOp_isSymmetric A W H hH J).apply_eigenvectorBasis hfinrank i
      have h1 : ‖S J (eigenB J i)‖ = |eigenL J i| := by
        rw [hev, norm_smul, Real.norm_eq_abs, (eigenB J).norm_eq_one i, mul_one]
      rw [← h1]
      exact (norm_symOp_apply_le A W H J (eigenB J i)).trans_eq
        (by rw [(eigenB J).norm_eq_one i, mul_one])
    have hμ_bd : |μ| ≤ opNormMat H := by
      have hlim_abs : Tendsto (fun t ↦ |ϱ t|) atTop (𝓝 |μ|) :=
        continuous_abs.continuousAt.tendsto.comp hϱ_lim
      exact le_of_tendsto hlim_abs (eventually_atTop.mpr ⟨τSeq 0, fun t ht ↦ hϱ_bd t ht⟩)
    have hterm_le : ∀ i : Fin n,
        (eigenL J i - μ) * ⟪eigenB J i, θ τ⟫_ℝ ^ 2 ≤
          κ ^ 2 * ((eigenL J i - ϱ τ) ^ 2 * ⟪eigenB J i, θ τ⟫_ℝ ^ 2) := fun i ↦ by
      by_cases hi : eigenL J i = μ
      · rw [hi, sub_self, zero_mul]
        exact mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      · have hgap_i : δ ≤ |eigenL J i - μ| := hδ_le J i hi
        have hdiff_i : δ / 2 ≤ |eigenL J i - ϱ τ| := by
          have htri : |eigenL J i - μ| ≤ |eigenL J i - ϱ τ| + |ϱ τ - μ| := by
            simpa [sub_eq_add_neg, add_assoc] using
              abs_add_le (eigenL J i - ϱ τ) (ϱ τ - μ)
          rw [abs_of_nonneg hnn] at htri
          linarith
        have hsq_i : δ ^ 2 / 4 ≤ (eigenL J i - ϱ τ) ^ 2 := by
          rw [← sq_abs (eigenL J i - ϱ τ)]
          calc δ ^ 2 / 4 = (δ / 2) ^ 2 := by ring
            _ ≤ |eigenL J i - ϱ τ| ^ 2 := pow_le_pow_left₀ (by positivity) hdiff_i 2
        have hκ_sq : κ ^ 2 = 8 * (1 + opNormMat H) / δ ^ 2 :=
          Real.sq_sqrt (by positivity [opNormMat_nonneg H, hδ_pos])
        have hlam_diff : eigenL J i - μ ≤ 2 * (1 + opNormMat H) := by
          have h1 : |eigenL J i - μ| ≤ 2 * opNormMat H :=
            (abs_sub _ _).trans (by linarith [heig_bd i, hμ_bd])
          linarith [le_abs_self (eigenL J i - μ)]
        have hcoef : eigenL J i - μ ≤ κ ^ 2 * (eigenL J i - ϱ τ) ^ 2 := by
          have h2 : 2 * (1 + opNormMat H) = κ ^ 2 * (δ ^ 2 / 4) := by
            rw [hκ_sq]; field_simp [hδ_pos.ne']; ring
          exact hlam_diff.trans (h2 ▸ mul_le_mul_of_nonneg_left hsq_i (sq_nonneg _))
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    refine ⟨hnn, ?_⟩
    rw [hϱ_sum, hpsi_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hterm_le i
  have hθ_conv : ∃ θBar : EuclideanSpace ℝ (Fin n), ‖θBar‖ = 1 ∧ Tendsto θ atTop (𝓝 θBar) := by
    suffices hC : Cauchy (Filter.map θ atTop) by
      obtain ⟨θBar, hlim_θ⟩ := CompleteSpace.complete hC
      have hnorm1 : ‖θBar‖ = 1 := tendsto_nhds_unique
        (continuous_norm.continuousAt.tendsto.comp hlim_θ)
        (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨τSeq 0, fun τ hτ ↦ (hθ_norm τ hτ).symm⟩))
      exact ⟨θBar, hnorm1, hlim_θ⟩
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    by_cases hex2 : ∃ τ₂ ≥ τ₁, ϱ τ₂ = μ
    · obtain ⟨τ₂, hτ₂_ge, hτ₂_eq⟩ := hex2
      have hθ_const : ∀ τ ≥ τ₂, θ τ = θ τ₂ := by
        have hϱ_const : ∀ τ ≥ τ₂, ϱ τ = μ := fun τ hτ ↦
          le_antisymm (hτ₂_eq ▸ hϱ_anti (hτ₁_ge.trans hτ₂_ge) (hτ₁_ge.trans (hτ₂_ge.trans hτ)) hτ)
            (hμ_le τ (hτ₁_ge.trans (hτ₂_ge.trans hτ)))
        have hpsi_zero : ∀ τ ≥ τ₂, psi τ = 0 := fun τ hτ ↦ by
          by_contra hne
          have hτ0 : τSeq 0 ≤ τ := hτ₁_ge.trans (hτ₂_ge.trans hτ)
          obtain ⟨k, hk⟩ := exists_piece_of_Ici hlim hτ0
          have hpeq_τ : psi τ = psiPiece (JSeq k) τ := by
            dsimp only [psi]; rw [pieceIdxInf_eq hmono k hk]
          have hpos : 0 < psiPiece (JSeq k) τ :=
            hpeq_τ ▸ lt_of_le_of_ne (hpsi_nonneg τ hτ0) (Ne.symm hne)
          have hcont_k : ContinuousWithinAt (psiPiece (JSeq k)) (Icc τ (τSeq (k + 1))) τ :=
            ((hpsiPiece_cont k).mono (Icc_subset_Icc hk.1 le_rfl)).continuousWithinAt
              ⟨le_rfl, hk.2.le⟩
          have hmem_nhds := Metric.mem_nhdsWithin_iff.mp
            (hcont_k.tendsto (Ioi_mem_nhds (half_lt_self hpos)))
          obtain ⟨δ, hδ_pos, hδ_sub⟩ := hmem_nhds
          let c : ℝ := min (τSeq (k + 1)) (τ + δ / 2)
          have hτc : τ < c := lt_min hk.2 (by linarith)
          have hc_le : c ≤ τSeq (k + 1) := min_le_left _ _
          obtain ⟨hInt, hEq⟩ := hpsi_int τ c hτ0 hτc.le
          rw [hϱ_const τ hτ, hϱ_const c (hτ.trans hτc.le), sub_self, zero_div] at hEq
          have hlower : ∫ _ in τ..c, (psiPiece (JSeq k) τ / 2) ≤ ∫ ρ in τ..c, psi ρ := by
            refine intervalIntegral.integral_mono_on_of_le_Ioo hτc.le
              intervalIntegrable_const hInt fun ρ hρ ↦ ?_
            have hρ_mem : ρ ∈ Metric.ball τ δ ∩ Icc τ (τSeq (k + 1)) := by
              refine ⟨?_, hρ.1.le, hρ.2.le.trans hc_le⟩
              rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hρ.1)]
              linarith [hρ.2, min_le_right (τSeq (k + 1)) (τ + δ / 2)]
            have hpt : psiPiece (JSeq k) τ / 2 < psiPiece (JSeq k) ρ := hδ_sub hρ_mem
            have hρ_eq : psi ρ = psiPiece (JSeq k) ρ := by
              dsimp only [psi]
              rw [pieceIdxInf_eq hmono k ⟨hk.1.trans hρ.1.le, hρ.2.trans_le hc_le⟩]
            exact hρ_eq ▸ hpt.le
          rw [intervalIntegral.integral_const, hEq, smul_eq_mul] at hlower
          exact hlower.not_gt (mul_pos (sub_pos.mpr hτc) (half_pos hpos))
        have hpiece_const : ∀ k : ℕ, ∀ u v : ℝ, τSeq k ≤ u → u ≤ v → v ≤ τSeq (k + 1) →
            τ₂ ≤ u → θ v = θ u := fun k u v huk huv hv1 hu2 ↦ by
          have hpiece_int : ∫ ρ in u..v, (-(S (JSeq k) (θ ρ)) + ϱ ρ • θ ρ) = θ v - θ u := by
            have hIcc_sub : Icc u v ⊆ Ici (τSeq 0) := fun _ h ↦
              (hmono.monotone (Nat.zero_le k)).trans (huk.trans h.1)
            have hg_cont : ContinuousOn (fun ρ ↦ -(S (JSeq k) (θ ρ)) + ϱ ρ • θ ρ) (Icc u v) :=
              ((S (JSeq k)).continuous.comp_continuousOn (hθ_cont.mono hIcc_sub)).neg.add
                ((hϱ_cont.mono hIcc_sub).smul (hθ_cont.mono hIcc_sub))
            exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv (hθ_cont.mono hIcc_sub)
              (fun ρ hρ ↦ hθ_deriv k ρ ⟨huk.trans_lt hρ.1, hρ.2.trans_le hv1⟩)
              (hg_cont.intervalIntegrable_of_Icc huv)
          have hzero_int : ∫ ρ in u..v, (-(S (JSeq k) (θ ρ)) + ϱ ρ • θ ρ) = 0 := by
            rw [← intervalIntegral.integral_zero (a := u) (b := v) (μ := volume)]
            refine intervalIntegral.integral_congr_ae ?_
            rw [uIoc_of_le huv]
            have hsing : volume ({v} : Set ℝ) = 0 := Real.volume_singleton
            filter_upwards [compl_mem_ae_iff.mpr hsing] with ρ hρ hmem
            have hρ_lt : ρ < v := lt_of_le_of_ne hmem.2 (Set.mem_compl_singleton_iff.mp hρ)
            have hρ_Ioo : ρ ∈ Ioo (τSeq k) (τSeq (k + 1)) :=
              ⟨huk.trans_lt hmem.1, hρ_lt.trans_le hv1⟩
            have hpeq : psi ρ = psiPiece (JSeq k) ρ := by
              dsimp only [psi]; rw [pieceIdxInf_eq hmono k ⟨hρ_Ioo.1.le, hρ_Ioo.2⟩]
            have h0 : ‖-(S (JSeq k) (θ ρ)) + ϱ ρ • θ ρ‖ ^ 2 = 0 := by
              rw [(hθ_deriv_norm_sq k ρ hρ_Ioo).1, ← hpeq]
              exact hpsi_zero ρ (hu2.trans hmem.1.le)
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
          rw [hzero_int] at hpiece_int
          exact sub_eq_zero.mp hpiece_int.symm
        have hstitch_const : ∀ d : ℕ, ∀ v : ℝ, τ₂ ≤ v → v ≤ τSeq (d + 1) → θ v = θ τ₂ :=
          fun d ↦ by
            induction d with
            | zero =>
              intro v hv2 hv1
              have hτ0_2 : τSeq 0 ≤ τ₂ := hτ₁_ge.trans hτ₂_ge
              exact hpiece_const 0 τ₂ v hτ0_2 hv2 hv1 le_rfl
            | succ d ih =>
              intro v hv2 hv1
              rcases le_or_gt v (τSeq (d + 1)) with hv_le | hv_gt
              · exact ih v hv2 hv_le
              · rcases le_or_gt (τSeq (d + 1)) τ₂ with hd_le | hd_gt
                · exact hpiece_const (d + 1) τ₂ v hd_le hv2 hv1 le_rfl
                · rw [hpiece_const (d + 1) (τSeq (d + 1)) v le_rfl hv_gt.le hv1 hd_gt.le]
                  exact ih (τSeq (d + 1)) hd_gt.le le_rfl
        intro τ hτ
        obtain ⟨kv, hkv⟩ := exists_piece_of_Ici hlim (hτ₁_ge.trans (hτ₂_ge.trans hτ))
        exact hstitch_const kv τ hτ hkv.2.le
      refine ⟨ball (θ τ₂) (ε / 2), ?_, fun x hx y hy ↦ ?_⟩
      · refine Filter.mem_map.mpr (eventually_atTop.mpr ⟨τ₂, fun τ hτ ↦ ?_⟩)
        rw [hθ_const τ hτ, mem_ball, dist_self]; exact half_pos hε
      · rw [mem_ball] at hx hy
        exact dist_triangle_right x y (θ τ₂) |>.trans_lt
          ((add_lt_add hx hy).trans_eq (add_halves ε))
    · push Not at hex2
      have hϱ_gt : ∀ τ ≥ τ₁, μ < ϱ τ := fun τ hτ ↦
        lt_of_le_of_ne (hμ_le τ (hτ₁_ge.trans hτ)) (Ne.symm (hex2 τ hτ))
      let w : ℝ → ℝ := fun τ ↦ Real.sqrt (ϱ τ - μ)
      have hw_lim : Tendsto w atTop (𝓝 0) := by
        have hsub0 : Tendsto (fun τ ↦ ϱ τ - μ) atTop (𝓝 0) := by
          simpa using hϱ_lim.sub_const μ
        simpa [w, Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp hsub0)
      have hpiece_bd : ∀ k : ℕ, ∀ u v : ℝ, τSeq k ≤ u → u ≤ v → v ≤ τSeq (k + 1) →
          τ₁ ≤ u → ‖θ v - θ u‖ ≤ κ * (w u - w v) := fun k u v huk huv hv1 hu1 ↦ by
        have hIcc_sub : Icc u v ⊆ Ici (τSeq 0) := fun _ h ↦
          (hmono.monotone (Nat.zero_le k)).trans (huk.trans h.1)
        let pieceD : ℝ → EuclideanSpace ℝ (Fin n) := fun ρ ↦ -(S (JSeq k) (θ ρ)) + ϱ ρ • θ ρ
        have hpieceD_cont : ContinuousOn pieceD (Icc u v) :=
          ((S (JSeq k)).continuous.comp_continuousOn (hθ_cont.mono hIcc_sub)).neg.add
            ((hϱ_cont.mono hIcc_sub).smul (hθ_cont.mono hIcc_sub))
        have hftc_θ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
          (hθ_cont.mono hIcc_sub)
          (fun ρ hρ ↦ hθ_deriv k ρ ⟨huk.trans_lt hρ.1, hρ.2.trans_le hv1⟩)
          (hpieceD_cont.intervalIntegrable_of_Icc huv)
        let dw : ℝ → ℝ := fun ρ ↦ -psiPiece (JSeq k) ρ / w ρ
        have hw_cont : ContinuousOn w (Icc u v) :=
          ((hϱ_cont.mono hIcc_sub).sub continuousOn_const).sqrt
        have hdw_cont : ContinuousOn dw (Icc u v) := by
          refine ((hpsiPiece_cont k).mono (Icc_subset_Icc huk hv1)).neg.div hw_cont ?_
          intro ρ hρ
          exact ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr (hϱ_gt ρ (hu1.trans hρ.1))))
        have hftc_w := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hw_cont
          (fun ρ hρ ↦ by
            have hρ_Ioo : ρ ∈ Ioo (τSeq k) (τSeq (k + 1)) :=
              ⟨huk.trans_lt hρ.1, hρ.2.trans_le hv1⟩
            have hsub_d := (hϱ_deriv k ρ hρ_Ioo).sub_const μ
            have hne0 : ϱ ρ - μ ≠ 0 := sub_ne_zero.mpr (hϱ_gt ρ (hu1.trans hρ.1.le)).ne'
            have hsq := hsub_d.sqrt hne0
            refine hsq.congr_deriv ?_
            dsimp only [dw, w]
            ring)
          (hdw_cont.intervalIntegrable_of_Icc huv)
        have hnorm_le : ‖θ v - θ u‖ ≤ ∫ ρ in u..v, ‖pieceD ρ‖ := by
          rw [← hftc_θ]
          exact intervalIntegral.norm_integral_le_integral_norm huv
        have hpt_le : ∀ ρ ∈ Ioo u v, ‖pieceD ρ‖ ≤ κ * (-dw ρ) := fun ρ hρ ↦ by
          have hρ_Ioo : ρ ∈ Ioo (τSeq k) (τSeq (k + 1)) :=
            ⟨huk.trans_lt hρ.1, hρ.2.trans_le hv1⟩
          have hnorm_sq : ‖pieceD ρ‖ ^ 2 = psiPiece (JSeq k) ρ := (hθ_deriv_norm_sq k ρ hρ_Ioo).1
          have hpeq : psi ρ = psiPiece (JSeq k) ρ := by
            dsimp only [psi]; rw [pieceIdxInf_eq hmono k ⟨hρ_Ioo.1.le, hρ_Ioo.2⟩]
          have hgap := (hgap_bd ρ (hu1.trans hρ.1.le)).2
          rw [hpeq, ← hnorm_sq] at hgap
          have hpos_w : 0 < w ρ := Real.sqrt_pos.mpr (sub_pos.mpr (hϱ_gt ρ (hu1.trans hρ.1.le)))
          have hle_w : w ρ ≤ κ * ‖pieceD ρ‖ := by
            have h1 : Real.sqrt (ϱ ρ - μ) ≤ Real.sqrt (κ ^ 2 * ‖pieceD ρ‖ ^ 2) :=
              Real.sqrt_le_sqrt hgap
            rwa [Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ_pos.le,
              Real.sqrt_sq (norm_nonneg _)] at h1
          have hdw_eq : κ * (-dw ρ) = κ * (‖pieceD ρ‖ ^ 2 / w ρ) := by
            dsimp only [dw]; rw [hnorm_sq]; ring
          rw [hdw_eq]
          by_cases hp0 : ‖pieceD ρ‖ = 0
          · rw [hp0, zero_pow two_ne_zero, zero_div, mul_zero]
          · have hpos_p : 0 < ‖pieceD ρ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp0)
            rw [← mul_div_assoc, le_div_iff₀ hpos_w]
            calc ‖pieceD ρ‖ * w ρ ≤ ‖pieceD ρ‖ * (κ * ‖pieceD ρ‖) :=
                  mul_le_mul_of_nonneg_left hle_w hpos_p.le
              _ = κ * ‖pieceD ρ‖ ^ 2 := by ring
        have hint_le : ∫ ρ in u..v, ‖pieceD ρ‖ ≤ ∫ ρ in u..v, κ * (-dw ρ) :=
          intervalIntegral.integral_mono_on_of_le_Ioo huv
            ((hpieceD_cont.norm).intervalIntegrable_of_Icc huv)
            ((hdw_cont.neg.const_smul κ).intervalIntegrable_of_Icc huv) hpt_le
        have hval : ∫ ρ in u..v, κ * (-dw ρ) = κ * (w u - w v) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, hftc_w]
          ring
        exact hnorm_le.trans (hint_le.trans_eq hval)
      have hstitch_bd : ∀ d : ℕ, ∀ u v : ℝ, τ₁ ≤ u → u ≤ v → v ≤ τSeq (d + 1) →
          ‖θ v - θ u‖ ≤ κ * (w u - w v) := fun d ↦ by
        induction d with
        | zero =>
          intro u v hu1 huv hv1
          exact hpiece_bd 0 u v (hτ₁_ge.trans hu1) huv hv1 hu1
        | succ d ih =>
          intro u v hu1 huv hv1
          rcases le_or_gt v (τSeq (d + 1)) with hv_le | hv_gt
          · exact ih u v hu1 huv hv_le
          · rcases le_or_gt (τSeq (d + 1)) u with hu_ge | hu_lt
            · exact hpiece_bd (d + 1) u v hu_ge huv hv1 hu1
            · have h1 := ih u (τSeq (d + 1)) hu1 hu_lt.le le_rfl
              have h2 := hpiece_bd (d + 1) (τSeq (d + 1)) v le_rfl hv_gt.le hv1
                (hu1.trans hu_lt.le)
              calc ‖θ v - θ u‖ = ‖(θ v - θ (τSeq (d + 1))) + (θ (τSeq (d + 1)) - θ u)‖ := by
                    abel_nf
                _ ≤ ‖θ v - θ (τSeq (d + 1))‖ + ‖θ (τSeq (d + 1)) - θ u‖ := norm_add_le _ _
                _ ≤ κ * (w (τSeq (d + 1)) - w v) + κ * (w u - w (τSeq (d + 1))) := add_le_add h2 h1
                _ = κ * (w u - w v) := by ring
      obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hw_lim (ε / (2 * κ)) (div_pos hε (by positivity))
      let T₀ : ℝ := max τ₁ T
      have hwT₀ : κ * w T₀ < ε / 2 := by
        have h1 := hT T₀ (le_max_right _ _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
        have h2 := mul_lt_mul_of_pos_left h1 hκ_pos
        have h3 : κ * (ε / (2 * κ)) = ε / 2 := by field_simp [hκ_pos.ne']
        dsimp only [w]; linarith
      refine ⟨ball (θ T₀) (ε / 2), ?_, fun x hx y hy ↦ ?_⟩
      · refine Filter.mem_map.mpr (eventually_atTop.mpr ⟨T₀, fun τ hτ ↦ ?_⟩)
        obtain ⟨kv, hkv⟩ := exists_piece_of_Ici hlim
          (hτ₁_ge.trans ((le_max_left _ _).trans hτ))
        have hbd := hstitch_bd kv T₀ τ (le_max_left _ _) hτ hkv.2.le
        have hsub : κ * (w T₀ - w τ) ≤ κ * w T₀ :=
          mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _)) hκ_pos.le
        rw [mem_ball, dist_eq_norm]
        exact (hbd.trans hsub).trans_lt hwT₀
      · rw [mem_ball] at hx hy
        exact (dist_triangle_right x y (θ T₀)).trans_lt
          ((add_lt_add hx hy).trans_eq (add_halves ε))
  obtain ⟨θBar, hθBar_norm, hθBar_lim⟩ := hθ_conv
  have hθBar_rec : ∀ J : Finset (Fin m), (∃ᶠ k in atTop, JSeq k = J) →
      θBar ∈ subWKer A W J ∧ projWKer A W J (H.toEuclideanLin θBar) = μ • θBar := fun J hJ ↦ by
    have hcl : IsClosed (subWKer A W J : Set (EuclideanSpace ℝ (Fin n))) :=
      (subWKer A W J).isClosed_of_finiteDimensional
    have hθBar_mem : θBar ∈ subWKer A W J := by
      have hex_sub : ∀ U ∈ 𝓝 θBar, ∃ v ∈ U, v ∈ subWKer A W J := fun U hU ↦ by
        have hev_U : ∀ᶠ τ in atTop, θ τ ∈ U := hθBar_lim.eventually hU
        obtain ⟨T, hT⟩ := eventually_atTop.mp hev_U
        have hev_T : ∀ᶠ k in atTop, max (τSeq 0) T ≤ τSeq k :=
          hlim.eventually (Filter.eventually_ge_atTop _)
        obtain ⟨k, hk_eq, hk_T⟩ := (hJ.and_eventually hev_T).exists
        refine ⟨θ (τSeq k), hT (τSeq k) ((le_max_right _ _).trans hk_T), ?_⟩
        rw [← hk_eq]
        exact hθ_mem_Icc k _ ⟨le_rfl, (hmono (Nat.lt_succ_self k)).le⟩
      have hcl_pt : θBar ∈ closure (subWKer A W J : Set (EuclideanSpace ℝ (Fin n))) :=
        Metric.mem_closure_iff.mpr fun ε hε ↦ by
          obtain ⟨v, hv1, hv2⟩ := hex_sub (ball θBar ε) (ball_mem_nhds θBar hε)
          exact ⟨v, hv2, by rwa [mem_ball, dist_comm] at hv1⟩
      rwa [hcl.closure_eq] at hcl_pt
    have hlim_SJ : Tendsto (fun τ ↦ S J (θ τ) - ϱ τ • θ τ) atTop (𝓝 (S J θBar - μ • θBar)) :=
      ((S J).continuous.tendsto θBar |>.comp hθBar_lim).sub (hϱ_lim.smul hθBar_lim)
    have heq_zero : S J θBar - μ • θBar = 0 := by
      by_contra hne
      have hpos : 0 < ‖S J θBar - μ • θBar‖ := norm_pos_iff.mpr hne
      have hev1 : ∀ᶠ τ in atTop, ‖S J θBar - μ • θBar‖ / 2 < ‖S J (θ τ) - ϱ τ • θ τ‖ :=
        (continuous_norm.continuousAt.tendsto.comp hlim_SJ).eventually
          (Ioi_mem_nhds (half_lt_self hpos))
      have hev2 : ∀ᶠ τ in atTop, psi τ < (‖S J θBar - μ • θBar‖ / 2) ^ 2 :=
        hpsi_lim.eventually (Iio_mem_nhds (sq_pos_of_pos (half_pos hpos)))
      obtain ⟨T, hT⟩ := eventually_atTop.mp (hev1.and hev2)
      have hev_T : ∀ᶠ k in atTop, max (τSeq 0) T ≤ τSeq k :=
        hlim.eventually (Filter.eventually_ge_atTop _)
      obtain ⟨k, hk_eq, hk_T⟩ := (hJ.and_eventually hev_T).exists
      have hτk0 : τSeq 0 ≤ τSeq k := (le_max_left _ _).trans hk_T
      have hτkT : T ≤ τSeq k := (le_max_right _ _).trans hk_T
      obtain ⟨h1, h2⟩ := hT (τSeq k) hτkT
      have hidx : pieceIdxInf τSeq (τSeq k) = k :=
        pieceIdxInf_eq hmono k ⟨le_rfl, hmono (Nat.lt_succ_self k)⟩
      have hnorm_psi : ‖S J (θ (τSeq k)) - ϱ (τSeq k) • θ (τSeq k)‖ ^ 2 = psi (τSeq k) := by
        have h1' := hinner_S_θ k (τSeq k) ⟨le_rfl, (hmono (Nat.lt_succ_self k)).le⟩
        rw [hk_eq] at h1'
        have hcomm : ⟪S J (θ (τSeq k)), θ (τSeq k)⟫_ℝ = ϱ (τSeq k) := by rw [real_inner_comm, h1']
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          hθ_norm _ hτk0, one_pow, mul_one, hcomm]
        dsimp only [psi, psiPiece]; rw [hidx, hk_eq]; ring
      have hsq1 : (‖S J θBar - μ • θBar‖ / 2) ^ 2 <
          ‖S J (θ (τSeq k)) - ϱ (τSeq k) • θ (τSeq k)‖ ^ 2 :=
        pow_lt_pow_left₀ h1 (half_pos hpos).le two_ne_zero
      rw [hnorm_psi] at hsq1
      linarith
    have hSJ_eq : S J θBar = projWKer A W J (H.toEuclideanLin θBar) := by
      simp only [S, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        projWKer_apply_of_mem hθBar_mem]
    exact ⟨hθBar_mem, hSJ_eq ▸ sub_eq_zero.mp heq_zero⟩
  have hθBar_k : ∀ k : ℕ,
      θBar ∈ subWKer A W (JSeq k) ∧ projWKer A W (JSeq k) (H.toEuclideanLin θBar) = μ • θBar :=
    fun k ↦ hθBar_rec (JSeq k) (hrec k)
  let γ : ℝ → ℝ := fun τ ↦ ⟪ξ τ, θBar⟫_ℝ
  let ξPlus : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ (γ τ)⁻¹ • ξ τ - θBar
  let WPlus : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := W ⊓ (ℝ ∙ θBar)ᗮ
  let HMinus : Matrix (Fin n) (Fin n) ℝ := H - μ • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hinn_lim : Tendsto (fun τ ↦ ⟪θ τ, θBar⟫_ℝ) atTop (𝓝 1) := by
    have h1 : ⟪θBar, θBar⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hθBar_norm, one_pow]
    rw [← h1]
    exact ((continuous_id.inner continuous_const).continuousAt.tendsto).comp hθBar_lim
  obtain ⟨T_pos, hT_pos⟩ := eventually_atTop.mp (hinn_lim.eventually (Ioi_mem_nhds (by norm_num :
    (1 / 2 : ℝ) < 1)))
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    (hlim.eventually (Filter.eventually_ge_atTop (max (τSeq 0) T_pos)))
  have hK₁_ge : max (τSeq 0) T_pos ≤ τSeq K₁ := hK₁ K₁ le_rfl
  have hγ_pos : ∀ τ ≥ τSeq K₁, 0 < γ τ := fun τ hτ ↦ by
    have hT_τ : T_pos ≤ τ := ((le_max_right _ _).trans hK₁_ge).trans hτ
    have hτ0 : τSeq 0 ≤ τ := ((le_max_left _ _).trans hK₁_ge).trans hτ
    have hinn : 1 / 2 < ⟪θ τ, θBar⟫_ℝ := hT_pos τ hT_τ
    have hξ_pos : 0 < ‖ξ τ‖ := norm_pos_iff.mpr (hnz τ hτ0)
    have hγ_eq : γ τ = ‖ξ τ‖ * ⟪θ τ, θBar⟫_ℝ := by
      dsimp only [γ, θ]
      rw [inner_smul_left, conj_trivial]
      field_simp [hξ_pos.ne']
    rw [hγ_eq]
    exact mul_pos hξ_pos (by linarith)
  have hτK₁_ge : τSeq 0 ≤ τSeq K₁ := hmono.monotone (Nat.zero_le K₁)
  have hξPlus_cont : ContinuousOn ξPlus (Ici (τSeq K₁)) := by
    have hsub : Ici (τSeq K₁) ⊆ Ici (τSeq 0) := Ici_subset_Ici.mpr hτK₁_ge
    have hγ_cont : ContinuousOn γ (Ici (τSeq K₁)) :=
      (hcont.mono hsub).inner continuousOn_const
    exact ((hγ_cont.inv₀ fun τ hτ ↦ (hγ_pos τ hτ).ne').smul (hcont.mono hsub)).sub
      continuousOn_const
  have hξPlus_lim : Tendsto ξPlus atTop (𝓝 0) := by
    have hev : ξPlus =ᶠ[atTop] fun τ ↦ (⟪θ τ, θBar⟫_ℝ)⁻¹ • θ τ - θBar := by
      refine eventually_atTop.mpr ⟨τSeq K₁, fun τ hτ ↦ ?_⟩
      have hτ0 : τSeq 0 ≤ τ := hτK₁_ge.trans hτ
      have hξ_pos : 0 < ‖ξ τ‖ := norm_pos_iff.mpr (hnz τ hτ0)
      have hγ_eq : γ τ = ‖ξ τ‖ * ⟪θ τ, θBar⟫_ℝ := by
        dsimp only [γ, θ]; rw [real_inner_smul_left]; field_simp [hξ_pos.ne']
      dsimp only [ξPlus]
      rw [hγ_eq, mul_inv]
      have hsm : (‖ξ τ‖⁻¹ * (⟪θ τ, θBar⟫_ℝ)⁻¹) • ξ τ = (⟪θ τ, θBar⟫_ℝ)⁻¹ • θ τ := by
        dsimp only [θ]; rw [mul_comm, mul_smul]
      rw [hsm]
    have hlim' : Tendsto (fun τ ↦ (⟪θ τ, θBar⟫_ℝ)⁻¹ • θ τ - θBar) atTop
        (𝓝 ((1 : ℝ)⁻¹ • θBar - θBar)) :=
      ((hinn_lim.inv₀ one_ne_zero).smul hθBar_lim).sub tendsto_const_nhds
    simp only [inv_one, one_smul, sub_self] at hlim'
    exact hlim'.congr' hev.symm
  have hξPlus_mem_Icc : ∀ k : ℕ, ∀ τ ∈ Icc (τSeq (K₁ + k)) (τSeq (K₁ + k + 1)),
      ξPlus τ ∈ subWKer A WPlus (JSeq (K₁ + k)) := fun k τ hτ ↦ by
    have hτ_ge : τSeq K₁ ≤ τ := (hmono.monotone (Nat.le_add_right K₁ k)).trans hτ.1
    have hξ_mem : ξ τ ∈ subWKer A W (JSeq (K₁ + k)) := by
      rcases hτ.2.eq_or_lt with rfl | hlt
      · exact mem_subWKer_endpoint hmono hcont hmem (K₁ + k)
      · exact hmem (K₁ + k) τ ⟨hτ.1, hlt⟩
    have hθBar_mem := (hθBar_k (K₁ + k)).1
    have hWKer := Submodule.sub_mem _ (Submodule.smul_mem _ (γ τ)⁻¹ hξ_mem) hθBar_mem
    rw [mem_subWKer_iff] at hWKer ⊢
    refine ⟨Submodule.mem_inf.mpr ⟨hWKer.1, ?_⟩, hWKer.2⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    dsimp only [ξPlus]
    rw [inner_sub_right, inner_smul_right, real_inner_comm]
    change (γ τ)⁻¹ * γ τ - ⟪θBar, θBar⟫_ℝ = 0
    rw [inv_mul_cancel₀ (hγ_pos τ hτ_ge).ne', real_inner_self_eq_norm_sq, hθBar_norm, one_pow,
      sub_self]
  have hsym_id : ∀ (J : Finset (Fin m)) (s : EuclideanSpace ℝ (Fin n)),
      s ∈ subWKer A W J → θBar ∈ subWKer A W J →
      projWKer A W J (H.toEuclideanLin θBar) = μ • θBar →
      ⟪projWKer A W J (H.toEuclideanLin s), θBar⟫_ℝ = μ * ⟪s, θBar⟫_ℝ :=
    fun J s hs hθB hPθ ↦ by
      rw [inner_projWKer_left, projWKer_apply_of_mem hθB, ← isSymm_toEuclideanLin hH]
      conv_lhs =>
        rw [← projWKer_apply_of_mem hs, inner_projWKer_left, hPθ, real_inner_smul_right]
  have hprojPlus_eq : ∀ k : ℕ, ∀ τ ∈ Icc (τSeq (K₁ + k)) (τSeq (K₁ + k + 1)),
      projWKer A WPlus (JSeq (K₁ + k)) (HMinus.toEuclideanLin (ξPlus τ)) =
        projWKer A W (JSeq (K₁ + k)) (H.toEuclideanLin (ξPlus τ)) - μ • ξPlus τ :=
    fun k τ hτ ↦ by
      let J := JSeq (K₁ + k)
      have hξP_mem := hξPlus_mem_Icc k τ hτ
      have hξP_W : ξPlus τ ∈ subWKer A W J := by
        rw [mem_subWKer_iff] at hξP_mem ⊢
        exact ⟨(Submodule.mem_inf.mp hξP_mem.1).1, hξP_mem.2⟩
      have hP_WPlus : projWKer A W J (H.toEuclideanLin (ξPlus τ)) ∈ subWKer A WPlus J := by
        have h1 := projWKer_apply_mem A W J (H.toEuclideanLin (ξPlus τ))
        rw [mem_subWKer_iff] at h1 ⊢
        refine ⟨Submodule.mem_inf.mpr ⟨h1.1, ?_⟩, h1.2⟩
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm,
          hsym_id J (ξPlus τ) hξP_W (hθBar_k (K₁ + k)).1 (hθBar_k (K₁ + k)).2]
        have horth := (Submodule.mem_inf.mp (mem_subWKer_iff.mp hξP_mem).1).2
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at horth
        rw [real_inner_comm, horth, mul_zero]
      have hsub_le : subWKer A WPlus J ≤ subWKer A W J := by
        intro v hv
        rw [mem_subWKer_iff] at hv ⊢
        exact ⟨(Submodule.mem_inf.mp hv.1).1, hv.2⟩
      have hcomp_P : projWKer A WPlus J (H.toEuclideanLin (ξPlus τ)) =
          projWKer A WPlus J (projWKer A W J (H.toEuclideanLin (ξPlus τ))) := by
        simpa [projWKer_def, ContinuousLinearMap.comp_apply] using
          (congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
            T (H.toEuclideanLin (ξPlus τ)))
            (Submodule.starProjection_comp_starProjection_of_le hsub_le)).symm
      have hHMinus : HMinus.toEuclideanLin (ξPlus τ) =
          H.toEuclideanLin (ξPlus τ) - μ • ξPlus τ := by
        apply WithLp.ofLp_injective 2
        ext i
        simp [HMinus]
      rw [hHMinus, map_sub, map_smul, projWKer_apply_of_mem hξP_mem, hcomp_P,
        projWKer_apply_of_mem hP_WPlus]
  have hξPlus_deriv : ∀ k : ℕ, ∀ τ ∈ Ioo (τSeq (K₁ + k)) (τSeq (K₁ + k + 1)),
      HasDerivAt ξPlus
        (-(projWKer A WPlus (JSeq (K₁ + k)) (HMinus.toEuclideanLin (ξPlus τ)))) τ :=
    fun k τ hτ ↦ by
      have hτ_ge : τSeq K₁ ≤ τ := (hmono.monotone (Nat.le_add_right K₁ k)).trans hτ.1.le
      have hξ_d := hderiv (K₁ + k) τ hτ
      have hγ_d : HasDerivAt γ (-μ * γ τ) τ := by
        have hd := HasDerivAt.inner ℝ hξ_d (hasDerivAt_const τ θBar)
        refine hd.congr_deriv ?_
        have hξ_mem := hmem (K₁ + k) τ ⟨hτ.1.le, hτ.2⟩
        rw [inner_zero_right, zero_add, inner_neg_left,
          hsym_id (JSeq (K₁ + k)) (ξ τ) hξ_mem (hθBar_k (K₁ + k)).1 (hθBar_k (K₁ + k)).2]
        dsimp only [γ]; ring
      have hinv_d := hγ_d.inv (hγ_pos τ hτ_ge).ne'
      have htot := (hinv_d.smul hξ_d).sub_const θBar
      refine htot.congr_deriv ?_
      rw [hprojPlus_eq k τ ⟨hτ.1.le, hτ.2.le⟩]
      have hξ_eq : ξ τ = γ τ • (ξPlus τ + θBar) := by
        dsimp only [ξPlus]; rw [sub_add_cancel, smul_smul, mul_inv_cancel₀ (hγ_pos τ hτ_ge).ne',
          one_smul]
      have hP_smul : (γ τ)⁻¹ • -(projWKer A W (JSeq (K₁ + k)) (H.toEuclideanLin (ξ τ))) =
          -(projWKer A W (JSeq (K₁ + k)) (H.toEuclideanLin (ξPlus τ))) - μ • θBar := by
        rw [smul_neg, ← map_smul, ← map_smul, show (γ τ)⁻¹ • ξ τ = ξPlus τ + θBar from by
          dsimp only [ξPlus]; abel, map_add, map_add, (hθBar_k (K₁ + k)).2]
        abel
      have hcoef : (-(-μ * γ τ) / (γ τ) ^ 2) • ξ τ = μ • (ξPlus τ + θBar) := by
        rw [hξ_eq, smul_smul]
        congr 1; field_simp [(hγ_pos τ hτ_ge).ne']
      rw [Pi.inv_apply, hP_smul, hcoef, smul_add]
      abel
  have hξPlus_derivWithin : ∀ k : ℕ, ∀ τ ∈ Ico (τSeq (K₁ + k)) (τSeq (K₁ + k + 1)),
      HasDerivWithinAt ξPlus
        (-(projWKer A WPlus (JSeq (K₁ + k)) (HMinus.toEuclideanLin (ξPlus τ)))) (Ici τ) τ :=
    fun k τ hτ ↦ by
      rcases hτ.1.eq_or_lt with rfl | hlt
      · let b := τSeq (K₁ + k + 1)
        let a := τSeq (K₁ + k)
        have hIcc_sub : Icc a b ⊆ Ici (τSeq K₁) := fun _ h ↦
          (hmono.monotone (Nat.le_add_right K₁ k)).trans h.1
        let g : ℝ → EuclideanSpace ℝ (Fin n) := fun ρ ↦
          -(projWKer A WPlus (JSeq (K₁ + k)) (HMinus.toEuclideanLin (ξPlus ρ)))
        have hg_cont : ContinuousOn g (Icc a b) :=
          (((projWKer A WPlus (JSeq (K₁ + k))).comp
            HMinus.toEuclideanLin.toContinuousLinearMap).continuous.comp_continuousOn
            (hξPlus_cont.mono hIcc_sub)).neg
        exact hasDerivWithinAt_Ici_of_hasDerivAt_Ioo (hmono (Nat.lt_succ_self (K₁ + k)))
          (hξPlus_cont.mono hIcc_sub) hg_cont (hξPlus_deriv k)
      · exact (hξPlus_deriv k τ ⟨hlt, hτ.2⟩).hasDerivWithinAt
  have hξPlus_jump : ∀ k : ℕ,
      ‖projWKer A WPlus (JSeq (K₁ + k + 1))
          (HMinus.toEuclideanLin (ξPlus (τSeq (K₁ + k + 1))))‖ ≤
        ‖projWKer A WPlus (JSeq (K₁ + k))
          (HMinus.toEuclideanLin (ξPlus (τSeq (K₁ + k + 1))))‖ := fun k ↦ by
    let τ := τSeq (K₁ + k + 1)
    have hτ_ge : τSeq K₁ ≤ τ := hmono.monotone (by omega : K₁ ≤ K₁ + k + 1)
    have hγ_p : 0 < γ τ := hγ_pos τ hτ_ge
    have hP0_eq := hprojPlus_eq k τ ⟨(hmono (Nat.lt_succ_self (K₁ + k))).le, le_rfl⟩
    have hP1_eq := hprojPlus_eq (k + 1) τ ⟨le_rfl, (hmono (Nat.lt_succ_self (K₁ + k + 1))).le⟩
    let v₀ := projWKer A WPlus (JSeq (K₁ + k)) (HMinus.toEuclideanLin (ξPlus τ))
    let v₁ := projWKer A WPlus (JSeq (K₁ + k + 1)) (HMinus.toEuclideanLin (ξPlus τ))
    have hv₀_mem : v₀ ∈ subWKer A WPlus (JSeq (K₁ + k)) := projWKer_apply_mem _ _ _ _
    have hv₁_mem : v₁ ∈ subWKer A WPlus (JSeq (K₁ + k + 1)) := projWKer_apply_mem _ _ _ _
    have hv₀_θ : ⟪v₀, θBar⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal_singleton_iff_inner_right.mp
        ((Submodule.mem_inf.mp (mem_subWKer_iff.mp hv₀_mem).1).2))
    have hv₁_θ : ⟪v₁, θBar⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal_singleton_iff_inner_right.mp
        ((Submodule.mem_inf.mp (mem_subWKer_iff.mp hv₁_mem).1).2))
    have hv₀_ξ : ⟪v₀, ξPlus τ⟫_ℝ = ⟪HMinus.toEuclideanLin (ξPlus τ), ξPlus τ⟫_ℝ := by
      dsimp only [v₀]
      rw [inner_projWKer_left,
        projWKer_apply_of_mem (hξPlus_mem_Icc k τ ⟨(hmono (Nat.lt_succ_self _)).le, le_rfl⟩)]
    have hv₁_ξ : ⟪v₁, ξPlus τ⟫_ℝ = ⟪HMinus.toEuclideanLin (ξPlus τ), ξPlus τ⟫_ℝ := by
      dsimp only [v₁]
      rw [inner_projWKer_left, show K₁ + k + 1 = K₁ + (k + 1) by omega,
        projWKer_apply_of_mem (hξPlus_mem_Icc (k + 1) τ ⟨le_rfl, (hmono (Nat.lt_succ_self _)).le⟩)]
    have hξ_id : ξ τ = γ τ • (θBar + ξPlus τ) := by
      dsimp only [ξPlus]; rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ hγ_p.ne', one_smul]
    have hlhs_eq : projWKer A W (JSeq (K₁ + k + 1)) (H.toEuclideanLin (ξ τ)) =
        γ τ • (v₁ + μ • (θBar + ξPlus τ)) := by
      rw [hξ_id, map_smul, map_smul, map_add, map_add, (hθBar_k (K₁ + k + 1)).2]
      congr 1
      have h1 : v₁ = projWKer A W (JSeq (K₁ + k + 1)) (H.toEuclideanLin (ξPlus τ)) - μ • ξPlus τ :=
        hP1_eq
      rw [h1]; rw [smul_add]; abel
    have hrhs_eq : projWKer A W (JSeq (K₁ + k)) (H.toEuclideanLin (ξ τ)) =
        γ τ • (v₀ + μ • (θBar + ξPlus τ)) := by
      rw [hξ_id, map_smul, map_smul, map_add, map_add, (hθBar_k (K₁ + k)).2]
      congr 1
      have h0 : v₀ = projWKer A W (JSeq (K₁ + k)) (H.toEuclideanLin (ξPlus τ)) - μ • ξPlus τ :=
        hP0_eq
      rw [h0]; rw [smul_add]; abel
    have hnorm_v₁ : ‖v₁ + μ • (θBar + ξPlus τ)‖ ^ 2 =
        ‖v₁‖ ^ 2 + 2 * μ * ⟪HMinus.toEuclideanLin (ξPlus τ), ξPlus τ⟫_ℝ +
          μ ^ 2 * ‖θBar + ξPlus τ‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, inner_add_right, hv₁_θ, hv₁_ξ, zero_add,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hnorm_v₀ : ‖v₀ + μ • (θBar + ξPlus τ)‖ ^ 2 =
        ‖v₀‖ ^ 2 + 2 * μ * ⟪HMinus.toEuclideanLin (ξPlus τ), ξPlus τ⟫_ℝ +
          μ ^ 2 * ‖θBar + ξPlus τ‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, inner_add_right, hv₀_θ, hv₀_ξ, zero_add,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hjump_k := hjump (K₁ + k)
    rw [show K₁ + k + 1 = K₁ + k + 1 from rfl, hlhs_eq, hrhs_eq, norm_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos hγ_p] at hjump_k
    have hnorm_le := le_of_mul_le_mul_left hjump_k hγ_p
    have hsq_le := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    rw [hnorm_v₁, hnorm_v₀] at hsq_le
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by linarith)
  exact ⟨θBar, μ, hθBar_norm, hθBar_lim, hθBar_rec, K₁, hγ_pos, hξPlus_cont, hξPlus_lim,
    fun k τ hτ ↦ hξPlus_mem_Icc k τ ⟨hτ.1, hτ.2.le⟩, hξPlus_deriv, hξPlus_derivWithin, hξPlus_jump⟩

end DirectionFlow

end Papers.arxiv_2610_30300
