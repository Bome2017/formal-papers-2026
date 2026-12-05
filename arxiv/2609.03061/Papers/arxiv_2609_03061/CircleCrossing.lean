module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain E. Cappell, Edward Y. Miller,
   "Maslov Indicies In Symplectic Geometry Revisited", arXiv:2609.03061,
   https://arxiv.org/abs/2609.03061. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Topology.Circle.Degree

import PaperLib.Analysis.ODE.PiecewiseGluing
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Circle Pullback Integrals, Canonical Angles, and Signed Crossing Numbers

Continuous piecewise-smooth interval maps, the normalized circle angular pullback integral
$\int_a^b (t \mapsto f(t) \in S^1)^* (\frac{d\theta}{2\pi})$, rectangle boundary homotopy
cancellation, the canonical angle $\theta^\# \in [0, 2\pi)$, the basepoint indicator $h^\#$, and
the signed crossing number $N(f) \in \mathbb{Z}$ at $+1 \in S^1$ together with its torus extension
under standard Lean axioms.

## Main declarations & source correspondence

* **Section 2** (piecewise-smooth paths & pullback integral): `IsPiecewiseSmoothOn`,
  `pathOfContinuousOnIcc`, `exists_continuousOn_lift`, `circlePullbackIntegral`,
  `circlePullbackIntegral_sq`, `circlePullbackIntegral_eq_degree`.
* **Section 6** (rectangle boundary cancellation): `circlePullbackIntegral_rectangle`,
  `circlePullbackIntegral_rectangle_eq_zero`.
* **Section 7** (`\label{sect7}`, crossing numbers): `circlePullbackIntegral_eq_lift_sub`,
  `circlePullbackIntegral_eq_intervalIntegral`, `circleCanonicalAngle`, `circleOneIndicator`,
  `intCountIco`, `circleCrossingNumber`, `liftAffineHomotopy`,
  `circleCrossingNumber_exp_liftAffineHomotopy`, `circleCrossingNumber_eq_degree`,
  `circleCrossingNumber_add_adjacent`, `circleCrossingNumber_trans`,
  `exists_pos_circleCrossingNumber_rot_neg`, `circleCrossingNumber_eq_integral_add_endpoint`,
  `torusCrossingNumber`, `torusCrossingNumber_eq_prod_integral_add_endpoint`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_03061

open Filter MeasureTheory Set Topology
open scoped ContDiff unitInterval

/-! ### 1. Piecewise-Smooth Maps on `[a, b]` -/

section PiecewiseSmooth

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuous maps on `[a, b]` that are `C¹` with uniformly bounded derivative off a finite set. -/
def IsPiecewiseSmoothOn (a b : ℝ) (f : ℝ → E) : Prop :=
  ContinuousOn f (Icc a b) ∧ ∃ B : Finset ℝ,
    (∃ M : ℝ, ∀ t ∈ Ioo a b, t ∉ B → ‖deriv f t‖ ≤ M) ∧ ∀ t ∈ Ioo a b, t ∉ B → ContDiffAt ℝ 1 f t

theorem isPiecewiseSmoothOn_def (a b : ℝ) (f : ℝ → E) :
    IsPiecewiseSmoothOn a b f ↔ ContinuousOn f (Icc a b) ∧ ∃ B : Finset ℝ,
      (∃ M : ℝ, ∀ t ∈ Ioo a b, t ∉ B → ‖deriv f t‖ ≤ M) ∧
        ∀ t ∈ Ioo a b, t ∉ B → ContDiffAt ℝ 1 f t := Iff.rfl

theorem IsPiecewiseSmoothOn.continuousOn {a b : ℝ} {f : ℝ → E} (hf : IsPiecewiseSmoothOn a b f) :
    ContinuousOn f (Icc a b) := hf.1

private lemma fderiv_one_eq_deriv {f : ℝ → E} {t : ℝ} (hd : DifferentiableAt ℝ f t) :
    (fderiv ℝ f t) 1 = deriv f t := by rw [hd.hasDerivAt.hasFDerivAt.fderiv]; simp

/-- Any `Cᵏ` map on `[a, b]` (`1 ≤ k`) is piecewise smooth on `[a, b]`. -/
theorem ContDiffOn.isPiecewiseSmoothOn {a b : ℝ} {f : ℝ → E} {k : WithTop ℕ∞} (hk : 1 ≤ k)
    (hf : ContDiffOn ℝ k f (Icc a b)) : IsPiecewiseSmoothOn a b f := by
  have hf1 : ContDiffOn ℝ 1 f (Icc a b) := hf.of_le hk
  refine ⟨hf1.continuousOn, ∅, ?_, fun t ht _ ↦ hf1.contDiffAt (Icc_mem_nhds ht.1 ht.2)⟩
  by_cases hab : a < b
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf1.continuousOn_fderivWithin (uniqueDiffOn_Icc hab) le_rfl).norm
    refine ⟨M, fun t ht _ ↦ ?_⟩
    have hmem : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hd : DifferentiableAt ℝ f t := (hf1.contDiffAt hmem).differentiableAt one_ne_zero
    have hle : ‖deriv f t‖ ≤ ‖fderiv ℝ f t‖ := by
      rw [← fderiv_one_eq_deriv hd]
      simpa using ContinuousLinearMap.le_opNorm (fderiv ℝ f t) (1 : ℝ)
    exact hle.trans (by simpa [fderivWithin_of_mem_nhds hmem] using hM t (Ioo_subset_Icc_self ht))
  · exact ⟨0, fun t ht _ ↦ False.elim (hab (ht.1.trans ht.2))⟩

theorem ContDiff.isPiecewiseSmoothOn {a b : ℝ} {f : ℝ → E} {k : WithTop ℕ∞} (hk : 1 ≤ k)
    (hf : ContDiff ℝ k f) : IsPiecewiseSmoothOn a b f :=
  ContDiffOn.isPiecewiseSmoothOn hk hf.contDiffOn

theorem isPiecewiseSmoothOn_const (a b : ℝ) (c : E) : IsPiecewiseSmoothOn a b (fun _ ↦ c) :=
  ContDiff.isPiecewiseSmoothOn le_rfl contDiff_const

theorem IsPiecewiseSmoothOn.mono {a b c d : ℝ} {f : ℝ → E} (hf : IsPiecewiseSmoothOn a b f)
    (hac : a ≤ c) (hdb : d ≤ b) : IsPiecewiseSmoothOn c d f := by
  obtain ⟨hcont, B, ⟨M, hM⟩, hcd⟩ := hf
  exact ⟨hcont.mono (Icc_subset_Icc hac hdb), B,
    ⟨M, fun t ht hB ↦ hM t (Ioo_subset_Ioo hac hdb ht) hB⟩,
    fun t ht hB ↦ hcd t (Ioo_subset_Ioo hac hdb ht) hB⟩

theorem IsPiecewiseSmoothOn.congr {a b : ℝ} {f g : ℝ → E} (hf : IsPiecewiseSmoothOn a b f)
    (hfg : EqOn f g (Icc a b)) : IsPiecewiseSmoothOn a b g := by
  obtain ⟨hcont, B, ⟨M, hM⟩, hcd⟩ := hf
  refine ⟨hcont.congr hfg.symm, B, ⟨M, fun t ht hB ↦ ?_⟩, fun t ht hB ↦ ?_⟩
  · simpa [(Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) hfg).deriv_eq] using hM t ht hB
  · exact (hcd t ht hB).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) hfg).symm

/-- Post-composition with a `Cᵏ` (`1 ≤ k`) map along `f([a, b])` preserves `IsPiecewiseSmoothOn`. -/
theorem IsPiecewiseSmoothOn.comp_contDiffAt {a b : ℝ} {f : ℝ → E} {g : E → F} {k : WithTop ℕ∞}
    (hk : 1 ≤ k) (hf : IsPiecewiseSmoothOn a b f) (hg : ∀ t ∈ Icc a b, ContDiffAt ℝ k g (f t)) :
    IsPiecewiseSmoothOn a b (g ∘ f) := by
  obtain ⟨hcont, B, ⟨Mf, hMf⟩, hcd⟩ := hf
  have hg1 : ∀ y ∈ f '' Icc a b, ContDiffAt ℝ 1 g y := by
    rintro _ ⟨t, ht, rfl⟩; exact (hg t ht).of_le hk
  have hg_cont : ContinuousOn g (f '' Icc a b) :=
    fun y hy ↦ (hg1 y hy).continuousAt.continuousWithinAt
  have hg_fd : ContinuousOn (fun y ↦ ‖fderiv ℝ g y‖) (f '' Icc a b) := fun y hy ↦ by
    obtain ⟨u, hu_mem, hu_cd⟩ := (hg1 y hy).contDiffOn (m := 1) le_rfl (by simp)
    obtain ⟨v, hv_sub, hv_open, hy_v⟩ := mem_nhds_iff.mp hu_mem
    have hfd_v := (hu_cd.mono hv_sub).continuousOn_fderivWithin hv_open.uniqueDiffOn le_rfl
    have hfd_eq : EqOn (fderiv ℝ g) (fderivWithin ℝ g v) v :=
      fun z hz ↦ (fderivWithin_of_isOpen hv_open hz).symm
    exact ((hfd_v.congr hfd_eq).norm.continuousAt (hv_open.mem_nhds hy_v)).continuousWithinAt
  obtain ⟨Mg, hMg⟩ :=
    (isCompact_Icc.image_of_continuousOn hcont).exists_bound_of_continuousOn hg_fd
  refine ⟨hg_cont.comp hcont (mapsTo_image f (Icc a b)), B, ⟨max Mg 0 * max Mf 0, fun t ht hB ↦ ?_⟩,
    fun t ht hB ↦ ((hg t (Ioo_subset_Icc_self ht)).of_le hk).comp t (hcd t ht hB)⟩
  have ht_Icc : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hgt := ((hg t ht_Icc).of_le hk).differentiableAt one_ne_zero
  have hft := (hcd t ht hB).differentiableAt one_ne_zero
  rw [(hgt.hasFDerivAt.comp_hasDerivAt t hft.hasDerivAt).deriv]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
    (le_trans (by simpa using hMg (f t) (mem_image_of_mem f ht_Icc)) (le_max_left _ _))
    ((hMf t ht hB).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))

theorem ContDiff.comp_isPiecewiseSmoothOn {a b : ℝ} {f : ℝ → E} {g : E → F} {k : WithTop ℕ∞}
    (hk : 1 ≤ k) (hg : ContDiff ℝ k g) (hf : IsPiecewiseSmoothOn a b f) :
    IsPiecewiseSmoothOn a b (g ∘ f) := hf.comp_contDiffAt hk fun _ _ ↦ hg.contDiffAt

theorem ContDiffOn.comp_isPiecewiseSmoothOn {a b : ℝ} {f : ℝ → E} {g : E → F} {s : Set E}
    {k : WithTop ℕ∞} (hk : 1 ≤ k) (hg : ContDiffOn ℝ k g s) (hf : IsPiecewiseSmoothOn a b f)
    (hs : ∀ t ∈ Icc a b, s ∈ 𝓝 (f t)) : IsPiecewiseSmoothOn a b (g ∘ f) :=
  hf.comp_contDiffAt hk fun t ht ↦ hg.contDiffAt (hs t ht)

theorem IsPiecewiseSmoothOn.prodMk {a b : ℝ} {f : ℝ → E} {g : ℝ → F}
    (hf : IsPiecewiseSmoothOn a b f) (hg : IsPiecewiseSmoothOn a b g) :
    IsPiecewiseSmoothOn a b (fun t ↦ (f t, g t)) := by
  classical
  obtain ⟨hfc, Bf, ⟨Mf, hMf⟩, hfcd⟩ := hf; obtain ⟨hgc, Bg, ⟨Mg, hMg⟩, hgcd⟩ := hg
  refine ⟨hfc.prodMk hgc, Bf ∪ Bg, ⟨max Mf Mg, fun t ht hB ↦ ?_⟩, fun t ht hB ↦
    (hfcd t ht fun h ↦ hB (Finset.mem_union_left Bg h)).prodMk
      (hgcd t ht fun h ↦ hB (Finset.mem_union_right Bf h))⟩
  have hnf : t ∉ Bf := fun h ↦ hB (Finset.mem_union_left Bg h)
  have hng : t ∉ Bg := fun h ↦ hB (Finset.mem_union_right Bf h)
  have hdf := (hfcd t ht hnf).differentiableAt one_ne_zero
  have hdg := (hgcd t ht hng).differentiableAt one_ne_zero
  have hfd := hdf.hasFDerivAt.prodMk hdg.hasFDerivAt
  have hd : deriv (fun s ↦ (f s, g s)) t = (deriv f t, deriv g t) := by
    rw [← fderiv_one_eq_deriv hfd.differentiableAt, hfd.fderiv]
    simp [fderiv_one_eq_deriv hdf, fderiv_one_eq_deriv hdg]
  rw [hd, Prod.norm_mk]; exact max_le_max (hMf t ht hnf) (hMg t ht hng)

theorem IsPiecewiseSmoothOn.add {a b : ℝ} {f g : ℝ → E}
    (hf : IsPiecewiseSmoothOn a b f) (hg : IsPiecewiseSmoothOn a b g) :
    IsPiecewiseSmoothOn a b (fun t ↦ f t + g t) :=
  ContDiff.comp_isPiecewiseSmoothOn (k := 1) le_rfl contDiff_add (hf.prodMk hg)

theorem IsPiecewiseSmoothOn.neg {a b : ℝ} {f : ℝ → E} (hf : IsPiecewiseSmoothOn a b f) :
    IsPiecewiseSmoothOn a b (fun t ↦ -f t) :=
  ContDiff.comp_isPiecewiseSmoothOn (k := 1) le_rfl contDiff_neg hf

theorem IsPiecewiseSmoothOn.sub {a b : ℝ} {f g : ℝ → E}
    (hf : IsPiecewiseSmoothOn a b f) (hg : IsPiecewiseSmoothOn a b g) :
    IsPiecewiseSmoothOn a b (fun t ↦ f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem IsPiecewiseSmoothOn.smul {a b : ℝ} {φ : ℝ → ℝ} {f : ℝ → E}
    (hφ : IsPiecewiseSmoothOn a b φ) (hf : IsPiecewiseSmoothOn a b f) :
    IsPiecewiseSmoothOn a b (fun t ↦ φ t • f t) :=
  ContDiff.comp_isPiecewiseSmoothOn (k := 1) le_rfl contDiff_smul (hφ.prodMk hf)

theorem IsPiecewiseSmoothOn.const_smul {a b : ℝ} (c : ℝ) {f : ℝ → E}
    (hf : IsPiecewiseSmoothOn a b f) : IsPiecewiseSmoothOn a b (fun t ↦ c • f t) :=
  (isPiecewiseSmoothOn_const a b c).smul hf

theorem IsPiecewiseSmoothOn.finset_sum {ι : Type*} (s : Finset ι) {a b : ℝ} {f : ℝ → ι → E}
    (hf : ∀ i ∈ s, IsPiecewiseSmoothOn a b (fun t ↦ f t i)) :
    IsPiecewiseSmoothOn a b (fun t ↦ ∑ i ∈ s, f t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPiecewiseSmoothOn_const a b (0 : E)
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem IsPiecewiseSmoothOn.mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {a b : ℝ} {f g : ℝ → A} (hf : IsPiecewiseSmoothOn a b f) (hg : IsPiecewiseSmoothOn a b g) :
    IsPiecewiseSmoothOn a b (fun t ↦ f t * g t) :=
  ContDiff.comp_isPiecewiseSmoothOn (k := 1) le_rfl contDiff_mul (hf.prodMk hg)

/-- Concatenation of two piecewise-smooth maps on `[a, c]` and `[c, b]` (`a ≤ c ≤ b`) with
`f c = g c` is piecewise smooth on `[a, b]`. -/
theorem IsPiecewiseSmoothOn.glue {a c b : ℝ} {f g : ℝ → E} (hac : a ≤ c) (hcb : c ≤ b)
    (hf : IsPiecewiseSmoothOn a c f) (hg : IsPiecewiseSmoothOn c b g) (hfc : f c = g c) :
    IsPiecewiseSmoothOn a b (fun t ↦ if t < c then f t else g t) := by
  classical
  obtain ⟨hfc_cont, Bf, ⟨Mf, hMf⟩, hfcd⟩ := hf; obtain ⟨hgc_cont, Bg, ⟨Mg, hMg⟩, hgcd⟩ := hg
  let fg : ℝ → E := fun t ↦ if t < c then f t else g t
  have hcont : ContinuousOn fg (Icc a b) := by
    rw [← Icc_union_Icc_eq_Icc hac hcb,
      continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
    refine ⟨hfc_cont.congr fun t ht ↦ ?_, hgc_cont.congr fun t ht ↦ by simp [fg, not_lt.mpr ht.1]⟩
    by_cases hlt : t < c
    · simp [fg, hlt]
    · simp [fg, le_antisymm ht.2 (not_lt.mp hlt), hfc]
  have hloc : ∀ t ∈ Ioo a b, t ∉ Bf ∪ Bg ∪ {c} →
      (t ∈ Ioo a c ∧ t ∉ Bf ∧ fg =ᶠ[𝓝 t] f) ∨ (t ∈ Ioo c b ∧ t ∉ Bg ∧ fg =ᶠ[𝓝 t] g) := by
    intro t ht hB
    rcases lt_or_gt_of_ne (fun h ↦ hB (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))) with
      hlt | hgt
    · exact Or.inl ⟨⟨ht.1, hlt⟩, fun h ↦ hB (Finset.mem_union_left _ (Finset.mem_union_left _ h)),
        Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun s (hs : s < c) ↦ by simp [fg, hs]⟩
    · exact Or.inr ⟨⟨hgt, ht.2⟩, fun h ↦ hB (Finset.mem_union_left _ (Finset.mem_union_right _ h)),
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun s (hs : c < s) ↦ by
          simp [fg, not_lt.mpr hs.le]⟩
  refine ⟨hcont, Bf ∪ Bg ∪ {c}, ⟨max Mf Mg, fun t ht hB ↦ ?_⟩, fun t ht hB ↦ ?_⟩
  · rcases hloc t ht hB with ⟨ht', hnf, hev⟩ | ⟨ht', hng, hev⟩
    · exact (hev.deriv_eq ▸ hMf t ht' hnf).trans (le_max_left _ _)
    · exact (hev.deriv_eq ▸ hMg t ht' hng).trans (le_max_right _ _)
  · rcases hloc t ht hB with ⟨ht', hnf, hev⟩ | ⟨ht', hng, hev⟩
    · exact (hfcd t ht' hnf).congr_of_eventuallyEq hev
    · exact (hgcd t ht' hng).congr_of_eventuallyEq hev

end PiecewiseSmooth

/-! ### 2. Covering Lifts and the Circle Pullback Integral -/

/-- Affine reparametrization of a continuous map `f : ℝ → X` on `[a, b]` (`a ≤ b`) as a `Path`. -/
def pathOfContinuousOnIcc {X : Type*} [TopologicalSpace X] {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → X} (hf : ContinuousOn f (Icc a b)) : Path (f a) (f b) where
  toFun s := f ((1 - (s : ℝ)) * a + (s : ℝ) * b)
  continuous_toFun := hf.comp_continuous (by fun_prop) fun s ↦ by
    have := s.2.1; have := s.2.2; constructor <;> nlinarith
  source' := by simp
  target' := by simp

@[simp] theorem pathOfContinuousOnIcc_apply {X : Type*} [TopologicalSpace X] {a b : ℝ}
    (hab : a ≤ b) {f : ℝ → X} (hf : ContinuousOn f (Icc a b)) (s : I) :
    pathOfContinuousOnIcc hab hf s = f ((1 - (s : ℝ)) * a + (s : ℝ) * b) := rfl

private lemma affine_mem_Icc {a b : ℝ} (hab : a ≤ b) (s : I) :
    (1 - (s : ℝ)) * a + (s : ℝ) * b ∈ Icc a b := by
  have := s.2.1; have := s.2.2; constructor <;> nlinarith

/-- Every continuous map `f : ℝ → Circle` on `[a, b]` (`a ≤ b`) lifts continuously along
`Circle.exp` from any initial angle `θa` with `Circle.exp θa = f a`. -/
theorem exists_continuousOn_lift {a b : ℝ} (hab : a ≤ b) {f : ℝ → Circle}
    (hf : ContinuousOn f (Icc a b)) (θa : ℝ) (hθa : Circle.exp θa = f a) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc a b) ∧ θ a = θa ∧
      ∀ t ∈ Icc a b, Circle.exp (θ t) = f t := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨fun _ ↦ θa, continuousOn_const, rfl, fun t ht ↦ by rw [le_antisymm ht.2 ht.1, hθa]⟩
  · let γ := pathOfContinuousOnIcc hab hf
    obtain ⟨Θ, hΘ, hΘ0⟩ := Circle.isCoveringMap_exp.exists_path_lifts
      γ.toContinuousMap θa (γ.source.trans hθa.symm)
    let p : ℝ → I := fun t ↦ projIcc (0 : ℝ) 1 zero_le_one ((t - a) / (b - a))
    have hp : Continuous p := continuous_projIcc.comp (by fun_prop)
    refine ⟨fun t ↦ Θ (p t), (Θ.continuous.comp hp).continuousOn, ?_, fun t ht ↦ ?_⟩
    · have hp0 : p a = 0 := by ext; simp [p]
      simpa [hp0] using hΘ0
    · have hba : 0 < b - a := sub_pos.mpr hlt
      have hpt : (p t : ℝ) = (t - a) / (b - a) := congr_arg Subtype.val (projIcc_of_mem _
        ⟨div_nonneg (sub_nonneg.mpr ht.1) hba.le, (div_le_one hba).mpr (sub_le_sub_right ht.2 a)⟩)
      have hlin : (1 - (p t : ℝ)) * a + (p t : ℝ) * b = t := by
        rw [hpt]; field_simp [hba.ne']; ring
      simpa [γ, hlin] using congr_fun hΘ (p t)

theorem exists_int_lift_sub_on_Icc {a b : ℝ} (_hab : a ≤ b) {θ₁ θ₂ : ℝ → ℝ}
    (hθ₁ : ContinuousOn θ₁ (Icc a b)) (hθ₂ : ContinuousOn θ₂ (Icc a b))
    (hexp : ∀ t ∈ Icc a b, Circle.exp (θ₁ t) = Circle.exp (θ₂ t)) :
    ∃ m : ℤ, ∀ t ∈ Icc a b, θ₁ t = θ₂ t + m * (2 * Real.pi) := by
  have : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add_of_exp_eq
    (continuousOn_iff_continuous_domRestrict.mp hθ₁)
    (continuousOn_iff_continuous_domRestrict.mp hθ₂) fun x ↦ hexp x.1 x.2
  exact ⟨m, fun t ht ↦ hm ⟨t, ht⟩⟩

theorem eqOn_of_continuousOn_lift {a b : ℝ} (hab : a ≤ b) {θ₁ θ₂ : ℝ → ℝ}
    (hθ₁ : ContinuousOn θ₁ (Icc a b)) (hθ₂ : ContinuousOn θ₂ (Icc a b))
    (hexp : ∀ t ∈ Icc a b, Circle.exp (θ₁ t) = Circle.exp (θ₂ t)) (ha : θ₁ a = θ₂ a) :
    EqOn θ₁ θ₂ (Icc a b) := by
  obtain ⟨m, hm⟩ := exists_int_lift_sub_on_Icc hab hθ₁ hθ₂ hexp
  have hm0 : (m : ℝ) * (2 * Real.pi) = 0 := by linarith [hm a (left_mem_Icc.mpr hab)]
  exact fun t ht ↦ by rw [hm t ht, hm0, add_zero]

/-- Normalized circle angular pullback integral `∫_a^b (t ↦ f(t) ∈ S¹)^* (dθ / (2π))`. -/
noncomputable def circlePullbackIntegral (a b : ℝ) (f : ℝ → Circle) : ℝ := by
  classical
  exact if hab : a ≤ b then
    if hf : ContinuousOn f (Icc a b) then
      Circle.angleChange (pathOfContinuousOnIcc hab hf) / (2 * Real.pi) else 0
  else
    if hf : ContinuousOn f (Icc b a) then
      -(Circle.angleChange (pathOfContinuousOnIcc (le_of_not_ge hab) hf) / (2 * Real.pi)) else 0

theorem circlePullbackIntegral_of_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → Circle}
    (hf : ContinuousOn f (Icc a b)) :
    circlePullbackIntegral a b f =
      Circle.angleChange (pathOfContinuousOnIcc hab hf) / (2 * Real.pi) := by
  classical simp [circlePullbackIntegral, hab, hf]

@[simp] theorem circlePullbackIntegral_self (a : ℝ) (f : ℝ → Circle) :
    circlePullbackIntegral a a f = 0 := by
  have hf : ContinuousOn f (Icc a a) := by rw [Icc_self]; exact continuousOn_singleton f a
  rw [circlePullbackIntegral_of_le le_rfl hf,
    Circle.angleChange_eq_sub _ (θ := fun _ ↦ Complex.arg (f a)) continuous_const fun s ↦ by
      simp [show (1 - (s : ℝ)) * a + (s : ℝ) * a = a by ring, Circle.exp_arg]]
  ring

theorem circlePullbackIntegral_symm (a b : ℝ) (f : ℝ → Circle) :
    circlePullbackIntegral b a f = -circlePullbackIntegral a b f := by
  classical
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · by_cases hf : ContinuousOn f (Icc a b) <;>
      simp [circlePullbackIntegral, hlt.le, not_le.mpr hlt, hf]
  · simp
  · by_cases hf : ContinuousOn f (Icc b a) <;>
      simp [circlePullbackIntegral, hgt.le, not_le.mpr hgt, hf]

/-- Covering-lift characterization: `circlePullbackIntegral a b f = (θ b - θ a) / (2 * π)` for any
continuous lift `θ` on `[a, b]` (`a ≤ b`). -/
theorem circlePullbackIntegral_eq_lift_sub {a b : ℝ} (hab : a ≤ b) {f : ℝ → Circle} {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc a b)) (hθf : ∀ t ∈ Icc a b, Circle.exp (θ t) = f t) :
    circlePullbackIntegral a b f = (θ b - θ a) / (2 * Real.pi) := by
  have hf : ContinuousOn f (Icc a b) :=
    (Circle.isCoveringMap_exp.continuous.comp_continuousOn hθ).congr fun t ht ↦ (hθf t ht).symm
  rw [circlePullbackIntegral_of_le hab hf]
  have hsub : Circle.angleChange (pathOfContinuousOnIcc hab hf) = θ b - θ a := by
    simpa using Circle.angleChange_eq_sub (pathOfContinuousOnIcc hab hf)
      (hθ.comp_continuous (by fun_prop) (affine_mem_Icc hab))
      (fun s ↦ hθf _ (affine_mem_Icc hab s))
  rw [hsub]

@[simp] theorem circlePullbackIntegral_const (a b : ℝ) (c : Circle) :
    circlePullbackIntegral a b (fun _ ↦ c) = 0 := by
  rcases le_total a b with hab | hba
  · rw [circlePullbackIntegral_eq_lift_sub hab continuousOn_const fun _ _ ↦ Circle.exp_arg c]; ring
  · rw [← neg_eq_zero, ← circlePullbackIntegral_symm,
      circlePullbackIntegral_eq_lift_sub hba continuousOn_const fun _ _ ↦ Circle.exp_arg c]; ring

theorem circlePullbackIntegral_congr {a b : ℝ} (hab : a ≤ b) {f g : ℝ → Circle}
    (hfg : EqOn f g (Icc a b)) :
    circlePullbackIntegral a b f = circlePullbackIntegral a b g := by
  classical
  by_cases hf : ContinuousOn f (Icc a b)
  · obtain ⟨θ, hθ, -, hθf⟩ :=
      exists_continuousOn_lift hab hf (Complex.arg (f a)) (Circle.exp_arg (f a))
    rw [circlePullbackIntegral_eq_lift_sub hab hθ hθf,
      circlePullbackIntegral_eq_lift_sub hab hθ fun t ht ↦ (hθf t ht).trans (hfg ht)]
  · simp [circlePullbackIntegral, hab, hf,
      show ¬ ContinuousOn g (Icc a b) from fun h ↦ hf (h.congr hfg)]

theorem circlePullbackIntegral_mul {a b : ℝ} (hab : a ≤ b) {f g : ℝ → Circle}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    circlePullbackIntegral a b (fun t ↦ f t * g t) =
      circlePullbackIntegral a b f + circlePullbackIntegral a b g := by
  obtain ⟨θf, hθf, -, hexpf⟩ :=
    exists_continuousOn_lift hab hf (Complex.arg (f a)) (Circle.exp_arg (f a))
  obtain ⟨θg, hθg, -, hexpg⟩ :=
    exists_continuousOn_lift hab hg (Complex.arg (g a)) (Circle.exp_arg (g a))
  rw [circlePullbackIntegral_eq_lift_sub hab hθf hexpf,
    circlePullbackIntegral_eq_lift_sub hab hθg hexpg,
    circlePullbackIntegral_eq_lift_sub hab (θ := fun t ↦ θf t + θg t) (hθf.add hθg) fun t ht ↦ by
      rw [Circle.exp_add, hexpf t ht, hexpg t ht]]
  ring

theorem circlePullbackIntegral_inv {a b : ℝ} (hab : a ≤ b) {f : ℝ → Circle}
    (hf : ContinuousOn f (Icc a b)) :
    circlePullbackIntegral a b (fun t ↦ (f t)⁻¹) = -circlePullbackIntegral a b f := by
  obtain ⟨θ, hθ, -, hexp⟩ :=
    exists_continuousOn_lift hab hf (Complex.arg (f a)) (Circle.exp_arg (f a))
  rw [circlePullbackIntegral_eq_lift_sub hab hθ hexp,
    circlePullbackIntegral_eq_lift_sub hab (θ := fun t ↦ -θ t) hθ.neg fun t ht ↦ by
      rw [Circle.exp_neg, hexp t ht]]
  ring

theorem circlePullbackIntegral_pow {a b : ℝ} (hab : a ≤ b) {f : ℝ → Circle}
    (hf : ContinuousOn f (Icc a b)) (n : ℕ) :
    circlePullbackIntegral a b (fun t ↦ f t ^ n) = n * circlePullbackIntegral a b f := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hfk : ContinuousOn (fun t ↦ f t ^ k) (Icc a b) := hf.pow k
    simp only [pow_succ]; rw [circlePullbackIntegral_mul hab hfk hf, ih]; push_cast; ring

theorem circlePullbackIntegral_sq {a b : ℝ} (hab : a ≤ b) {f : ℝ → Circle}
    (hf : ContinuousOn f (Icc a b)) :
    circlePullbackIntegral a b (fun t ↦ f t ^ 2) = 2 * circlePullbackIntegral a b f := by
  simpa using circlePullbackIntegral_pow hab hf 2

private lemma continuousOn_prod_circle {ι : Type*} (s : Finset ι) {a b : ℝ} {f : ℝ → ι → Circle}
    (hf : ∀ j ∈ s, ContinuousOn (fun t ↦ f t j) (Icc a b)) :
    ContinuousOn (fun t ↦ ∏ j ∈ s, f t j) (Icc a b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem circlePullbackIntegral_finset_prod {ι : Type*} (s : Finset ι) {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ι → Circle} (hf : ∀ j ∈ s, ContinuousOn (fun t ↦ f t j) (Icc a b)) :
    circlePullbackIntegral a b (fun t ↦ ∏ j ∈ s, f t j) =
      ∑ j ∈ s, circlePullbackIntegral a b (fun t ↦ f t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfs : ∀ j ∈ s, ContinuousOn (fun t ↦ f t j) (Icc a b) :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [circlePullbackIntegral_mul hab (hf i (Finset.mem_insert_self i s))
      (continuousOn_prod_circle s hfs), ih hfs]

theorem circlePullbackIntegral_add_adjacent {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {f : ℝ → Circle} (hf : ContinuousOn f (Icc a b)) :
    circlePullbackIntegral a c f + circlePullbackIntegral c b f = circlePullbackIntegral a b f := by
  obtain ⟨θ, hθ, -, hexp⟩ :=
    exists_continuousOn_lift (hac.trans hcb) hf (Complex.arg (f a)) (Circle.exp_arg (f a))
  rw [circlePullbackIntegral_eq_lift_sub hac (hθ.mono (Icc_subset_Icc_right hcb))
      (fun t ht ↦ hexp t (Icc_subset_Icc_right hcb ht)),
    circlePullbackIntegral_eq_lift_sub hcb (hθ.mono (Icc_subset_Icc_left hac))
      (fun t ht ↦ hexp t (Icc_subset_Icc_left hac ht)),
    circlePullbackIntegral_eq_lift_sub (hac.trans hcb) hθ hexp]
  ring

/-- When `f a = f b`, `circlePullbackIntegral a b f` equals the loop degree `Circle.degree`. -/
theorem circlePullbackIntegral_eq_degree {a b : ℝ} (hab : a ≤ b) {f : ℝ → Circle}
    (hf : ContinuousOn f (Icc a b)) (hloop : f a = f b) :
    circlePullbackIntegral a b f =
      (Circle.degree ((pathOfContinuousOnIcc hab hf).cast rfl hloop) : ℝ) := by
  rw [circlePullbackIntegral_of_le hab hf,
    Circle.angleChange_congr (pathOfContinuousOnIcc hab hf)
      ((pathOfContinuousOnIcc hab hf).cast rfl hloop) fun _ ↦ rfl,
    Circle.angleChange_eq_degree_mul]
  exact mul_div_cancel_right₀ _ (by positivity)

/-- **Rectangle boundary homotopy identity** for a continuous map `S` on `[a, b] × [c, d]`. -/
theorem circlePullbackIntegral_rectangle {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {S : ℝ × ℝ → Circle} (hS : ContinuousOn S (Icc a b ×ˢ Icc c d)) :
    circlePullbackIntegral a b (fun t ↦ S (t, c)) -
      circlePullbackIntegral a b (fun t ↦ S (t, d)) =
    circlePullbackIntegral c d (fun u ↦ S (a, u)) -
      circlePullbackIntegral c d (fun u ↦ S (b, u)) := by
  let φ : I × I → ℝ × ℝ :=
    fun p ↦ ((1 - (p.1 : ℝ)) * a + (p.1 : ℝ) * b, (1 - (p.2 : ℝ)) * c + (p.2 : ℝ) * d)
  let F : C(I × I, Circle) := ⟨S ∘ φ, hS.comp_continuous (by fun_prop)
    fun p ↦ ⟨affine_mem_Icc hab p.1, affine_mem_Icc hcd p.2⟩⟩
  let β : C(I, Circle) := F.comp ⟨fun r ↦ (0, r), by fun_prop⟩
  have hβ0 : β 0 = Circle.exp (Complex.arg (β 0)) := (Circle.exp_arg _).symm
  let f₀ := Circle.isCoveringMap_exp.liftPath β _ hβ0
  have hF0 (r : I) : F (0, r) = Circle.exp (f₀ r) :=
    (congr_fun (Circle.isCoveringMap_exp.liftPath_lifts β _ hβ0) r).symm
  let Θ := Circle.isCoveringMap_exp.liftHomotopy F f₀ hF0
  have hΘ (s r : I) : Circle.exp (Θ (s, r)) = F (s, r) :=
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts F f₀ hF0) (s, r)
  have hSc : ContinuousOn (fun t ↦ S (t, c)) (Icc a b) :=
    hS.comp (by fun_prop) fun _ ht ↦ ⟨ht, left_mem_Icc.mpr hcd⟩
  have hSd : ContinuousOn (fun t ↦ S (t, d)) (Icc a b) :=
    hS.comp (by fun_prop) fun _ ht ↦ ⟨ht, right_mem_Icc.mpr hcd⟩
  have hSa : ContinuousOn (fun u ↦ S (a, u)) (Icc c d) :=
    hS.comp (by fun_prop) fun _ hu ↦ ⟨left_mem_Icc.mpr hab, hu⟩
  have hSb : ContinuousOn (fun u ↦ S (b, u)) (Icc c d) :=
    hS.comp (by fun_prop) fun _ hu ↦ ⟨right_mem_Icc.mpr hab, hu⟩
  rw [circlePullbackIntegral_of_le hab hSc, circlePullbackIntegral_of_le hab hSd,
    circlePullbackIntegral_of_le hcd hSa, circlePullbackIntegral_of_le hcd hSb,
    Circle.angleChange_eq_sub _ (θ := fun s ↦ Θ (s, 0)) (by fun_prop)
      (fun s ↦ by simpa [F, φ] using hΘ s 0),
    Circle.angleChange_eq_sub _ (θ := fun s ↦ Θ (s, 1)) (by fun_prop)
      (fun s ↦ by simpa [F, φ] using hΘ s 1),
    Circle.angleChange_eq_sub _ (θ := fun r ↦ Θ (0, r)) (by fun_prop)
      (fun r ↦ by simpa [F, φ] using hΘ 0 r),
    Circle.angleChange_eq_sub _ (θ := fun r ↦ Θ (1, r)) (by fun_prop)
      (fun r ↦ by simpa [F, φ] using hΘ 1 r)]
  ring

theorem circlePullbackIntegral_rectangle_eq_zero {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {S : ℝ × ℝ → Circle} (hS : ContinuousOn S (Icc a b ×ˢ Icc c d)) :
    circlePullbackIntegral a b (fun t ↦ S (t, c)) + circlePullbackIntegral c d (fun u ↦ S (b, u)) -
      circlePullbackIntegral a b (fun t ↦ S (t, d)) -
      circlePullbackIntegral c d (fun u ↦ S (a, u)) = 0 := by
  linarith [circlePullbackIntegral_rectangle hab hcd hS]

/-- **Differential-form characterization** of `circlePullbackIntegral` for piecewise-smooth maps. -/
theorem circlePullbackIntegral_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) {f : ℝ → Circle}
    (hf : IsPiecewiseSmoothOn a b (fun t ↦ (f t : ℂ))) :
    circlePullbackIntegral a b f =
      (1 / (2 * Real.pi)) * ∫ t in a..b, (deriv (fun s ↦ (f s : ℂ)) t / (f t : ℂ)).im := by
  let g : ℝ → ℂ := fun s ↦ (f s : ℂ)
  obtain ⟨hg_cont, B, ⟨M, hM⟩, hcd⟩ := hf
  obtain ⟨θ, hθ_cont, -, hθ_exp⟩ := exists_continuousOn_lift hab
    (Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hg_cont)
    (Complex.arg (f a)) (Circle.exp_arg (f a))
  rw [circlePullbackIntegral_eq_lift_sub hab hθ_cont hθ_exp]
  let q : ℝ → ℝ := fun t ↦ (deriv g t / g t).im
  have hderiv_θ : ∀ t ∈ Ioo a b, t ∉ B → HasDerivAt θ (q t) t := by
    intro t₀ ht₀ hB₀
    let c : ℂ := Complex.exp (-(θ t₀ : ℂ) * Complex.I)
    let w : ℝ → ℂ := fun s ↦ g s * c
    have hg_eq : ∀ s ∈ Icc a b, g s = Complex.exp ((θ s : ℂ) * Complex.I) := fun s hs ↦ by
      simpa [g, Circle.coe_exp] using congr_arg (Subtype.val : Circle → ℂ) (hθ_exp s hs).symm
    have hwt₀ : w t₀ = 1 := by
      simp only [w, c, hg_eq t₀ (Ioo_subset_Icc_self ht₀), ← Complex.exp_add]
      ring_nf; exact Complex.exp_zero
    have hθ_at : ContinuousAt θ t₀ := hθ_cont.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
    have h0_lt : |θ t₀ - θ t₀| < Real.pi := by simp [Real.pi_pos]
    have hev_eq : (fun s ↦ θ t₀ + (Complex.log (w s)).im) =ᶠ[𝓝 t₀] θ := by
      filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2,
        (hθ_at.sub continuousAt_const).abs.eventually (gt_mem_nhds h0_lt)] with s hs hsmall
      have hws : w s = Complex.exp (((θ s - θ t₀ : ℝ) : ℂ) * Complex.I) := by
        simp only [w, c, hg_eq s (Ioo_subset_Icc_self hs), ← Complex.exp_add]
        congr 1; push_cast; ring
      have hlog : Complex.log (w s) = ((θ s - θ t₀ : ℝ) : ℂ) * Complex.I := by
        rw [hws]
        exact Complex.log_exp (by simpa using (abs_lt.mp hsmall).1)
          (by simpa using (abs_lt.mp hsmall).2.le)
      simp [hlog]
    have hdw : HasDerivAt w (deriv g t₀ * c) t₀ :=
      (((hcd t₀ ht₀ hB₀).differentiableAt one_ne_zero).hasDerivAt).mul_const c
    have hdlog := hdw.clog_real (hwt₀.symm ▸ Complex.one_mem_slitPlane)
    have hdim : HasDerivAt (fun s ↦ θ t₀ + (Complex.log (w s)).im)
        (((deriv g t₀ * c) / w t₀).im) t₀ :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hdlog).const_add (θ t₀)
    have hq_eq : ((deriv g t₀ * c) / w t₀).im = q t₀ := by
      dsimp only [w, q]; rw [mul_div_mul_right _ _ (Complex.exp_ne_zero _)]
    exact (hq_eq ▸ hdim).congr_of_eventuallyEq hev_eq.symm
  have hq_int : IntervalIntegrable q volume a b := by
    let U : Set ℝ := Ioo a b \ (B : Set ℝ)
    have hnull : volume (uIoc a b \ U) = 0 := by
      rw [uIoc_of_le hab]
      refine measure_mono_null (fun t ht ↦ (eq_or_lt_of_le ht.1.2).elim Or.inr fun hlt ↦
        Or.inl (by_contra fun hB ↦ ht.2 ⟨⟨ht.1.1, hlt⟩, hB⟩))
        ((B.finite_toSet.union (finite_singleton b)).measure_zero _)
    have hae_U : ∀ᵐ t ∂volume.restrict (uIoc a b), t ∈ U := by
      rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht ht_mem
      exact by_contra fun hnU ↦ ht ⟨ht_mem, hnU⟩
    have haesm : AEStronglyMeasurable q (volume.restrict (uIoc a b)) :=
      (aestronglyMeasurable_deriv θ _).congr
        (hae_U.mono fun t ht ↦ (hderiv_θ t ht.1 ht.2).deriv)
    have : Fact (volume (uIoc a b) < ⊤) := ⟨by rw [uIoc]; exact measure_Ioc_lt_top⟩
    refine intervalIntegrable_iff.mpr
      (Integrable.of_bound haesm (max M 0) (hae_U.mono fun t ht ↦ ?_))
    calc ‖q t‖ = |(deriv g t / g t).im| := Real.norm_eq_abs _
      _ ≤ ‖deriv g t / g t‖ := Complex.abs_im_le_norm _
      _ = ‖deriv g t‖ := by rw [norm_div, Circle.norm_coe (f t), div_one]
      _ ≤ max M 0 := (hM t ht.1 ht.2).trans (le_max_left _ _)
  rw [ODE.integral_eq_sub_of_piecewise_hasDerivAt B hab hθ_cont hq_int hderiv_θ]; ring

/-! ### 3. Canonical Angle, Basepoint Indicator, and Signed Crossing Number -/

/-- Canonical angle `θ#(z) ∈ [0, 2π)` of `z : Circle` satisfying `Circle.exp (θ#(z)) = z`. -/
noncomputable def circleCanonicalAngle (z : Circle) : ℝ :=
  if 0 ≤ Complex.arg (z : ℂ) then Complex.arg (z : ℂ) else Complex.arg (z : ℂ) + 2 * Real.pi

theorem circleCanonicalAngle_def (z : Circle) : circleCanonicalAngle z =
    if 0 ≤ Complex.arg (z : ℂ) then Complex.arg (z : ℂ)
    else Complex.arg (z : ℂ) + 2 * Real.pi := rfl

theorem circleCanonicalAngle_mem_Ico (z : Circle) :
    circleCanonicalAngle z ∈ Ico 0 (2 * Real.pi) := by
  rw [circleCanonicalAngle_def]
  have := Complex.neg_pi_lt_arg (z : ℂ); have := Complex.arg_le_pi (z : ℂ)
  split_ifs <;> exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

@[simp]
theorem exp_circleCanonicalAngle (z : Circle) : Circle.exp (circleCanonicalAngle z) = z := by
  rw [circleCanonicalAngle_def]; split_ifs
  · exact Circle.exp_arg z
  · rw [Circle.exp_add, Circle.exp_arg, Circle.exp_two_pi, mul_one]

/-- Uniqueness of `circleCanonicalAngle z` in `[0, 2π)`. -/
theorem circleCanonicalAngle_eq_of_mem_Ico {z : Circle} {θ : ℝ}
    (hθ : θ ∈ Ico 0 (2 * Real.pi)) (hexp : Circle.exp θ = z) : circleCanonicalAngle z = θ := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp ((exp_circleCanonicalAngle z).trans hexp.symm)
  have hc := circleCanonicalAngle_mem_Ico z
  have hm_gt : (-1 : ℤ) < m := by
    exact_mod_cast (by nlinarith [hc.1, hθ.2, hm, Real.pi_pos] : (-1 : ℝ) < m)
  have hm_lt : m < (1 : ℤ) := by
    exact_mod_cast (by nlinarith [hc.2, hθ.1, hm, Real.pi_pos] : (m : ℝ) < 1)
  have hm0 : m = 0 := by omega
  simp [hm, hm0]

@[simp] theorem circleCanonicalAngle_one : circleCanonicalAngle 1 = 0 :=
  circleCanonicalAngle_eq_of_mem_Ico ⟨le_rfl, by positivity⟩ Circle.exp_zero

theorem circleCanonicalAngle_eq_zero_iff (z : Circle) : circleCanonicalAngle z = 0 ↔ z = 1 :=
  ⟨fun h ↦ by rw [← exp_circleCanonicalAngle z, h, Circle.exp_zero],
    fun h ↦ h ▸ circleCanonicalAngle_one⟩

@[simp] theorem circleCanonicalAngle_neg_one : circleCanonicalAngle (-1) = Real.pi :=
  circleCanonicalAngle_eq_of_mem_Ico ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
    (Subtype.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I]))

/-- Indicator `h#(z) ∈ {0, 1}` of the basepoint `+1 ∈ Circle`. -/
noncomputable def circleOneIndicator (z : Circle) : ℕ := by
  classical exact if z = 1 then 1 else 0

@[simp] theorem circleOneIndicator_one : circleOneIndicator 1 = 1 := by
  classical simp [circleOneIndicator]

theorem circleOneIndicator_of_ne_one {z : Circle} (hz : z ≠ 1) : circleOneIndicator z = 0 := by
  classical simp [circleOneIndicator, hz]

theorem circleOneIndicator_eq_one_iff (z : Circle) : circleOneIndicator z = 1 ↔ z = 1 := by
  classical by_cases hz : z = 1 <;> simp [circleOneIndicator, hz]

theorem circleOneIndicator_eq_zero_iff (z : Circle) : circleOneIndicator z = 0 ↔ z ≠ 1 := by
  classical by_cases hz : z = 1 <;> simp [circleOneIndicator, hz]

private lemma ceil_normalized_angle_eq (θ : ℝ) :
    ((⌈θ / (2 * Real.pi)⌉ : ℤ) : ℝ) =
      θ / (2 * Real.pi) - circleCanonicalAngle (Circle.exp θ) / (2 * Real.pi) +
        1 - (circleOneIndicator (Circle.exp θ) : ℝ) := by
  set z : Circle := Circle.exp θ
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (exp_circleCanonicalAngle z).symm
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdiv : θ / (2 * Real.pi) = circleCanonicalAngle z / (2 * Real.pi) + m := by
    rw [hm]; field_simp [h2pi.ne']
  rw [hdiv, Int.ceil_add_intCast, Int.cast_add]
  by_cases hz : z = 1
  · rw [hz]; simp [circleCanonicalAngle_one, circleOneIndicator_one]
  · have hpos : 0 < circleCanonicalAngle z := lt_of_le_of_ne (circleCanonicalAngle_mem_Ico z).1
      (Ne.symm ((circleCanonicalAngle_eq_zero_iff z).not.mpr hz))
    have hlt : circleCanonicalAngle z / (2 * Real.pi) < 1 :=
      (div_lt_one h2pi).mpr (circleCanonicalAngle_mem_Ico z).2
    have hceil : ⌈circleCanonicalAngle z / (2 * Real.pi)⌉ = 1 := by
      refine le_antisymm (Int.ceil_le.mpr (by norm_num; exact hlt.le)) ?_
      have : (0 : ℤ) < ⌈circleCanonicalAngle z / (2 * Real.pi)⌉ :=
        Int.lt_ceil.mpr (by simpa using div_pos hpos h2pi)
      omega
    rw [hceil, circleOneIndicator_of_ne_one hz]; push_cast; ring

/-- Signed count of integers in the half-open real interval between `x` and `y`. -/
noncomputable def intCountIco (x y : ℝ) : ℤ := by
  classical exact if x = y then 0
    else if x < y then (Set.ncard {K : ℤ | x ≤ (K : ℝ) ∧ (K : ℝ) < y} : ℤ)
    else -(Set.ncard {K : ℤ | y ≤ (K : ℝ) ∧ (K : ℝ) < x} : ℤ)

theorem intCountIco_of_lt {x y : ℝ} (h : x < y) :
    intCountIco x y = (Set.ncard {K : ℤ | x ≤ (K : ℝ) ∧ (K : ℝ) < y} : ℤ) := by
  classical simp [intCountIco, h.ne, h]

theorem intCountIco_of_gt {x y : ℝ} (h : y < x) :
    intCountIco x y = -(Set.ncard {K : ℤ | y ≤ (K : ℝ) ∧ (K : ℝ) < x} : ℤ) := by
  classical simp [intCountIco, h.ne', not_lt.mpr h.le]

private lemma ncard_int_Ico_eq_sub_ceil {x y : ℝ} (hxy : x ≤ y) :
    (Set.ncard {K : ℤ | x ≤ (K : ℝ) ∧ (K : ℝ) < y} : ℤ) = ⌈y⌉ - ⌈x⌉ := by
  have hset : {K : ℤ | x ≤ (K : ℝ) ∧ (K : ℝ) < y} = (Finset.Ico ⌈x⌉ ⌈y⌉ : Set ℤ) := by
    ext K; simp only [Finset.coe_Ico, mem_Ico, Int.ceil_le, Int.lt_ceil]; rfl
  rw [hset, Set.ncard_coe_finset, Int.card_Ico]
  exact Int.toNat_of_nonneg (sub_nonneg.mpr (Int.ceil_mono hxy))

theorem intCountIco_eq_ceil_sub (x y : ℝ) : intCountIco x y = ⌈y⌉ - ⌈x⌉ := by
  classical simp only [intCountIco]; split_ifs with heq hlt
  · subst heq; ring
  · exact ncard_int_Ico_eq_sub_ceil hlt.le
  · rw [ncard_int_Ico_eq_sub_ceil (le_of_not_gt hlt)]; ring

@[simp] theorem intCountIco_self (x : ℝ) : intCountIco x x = 0 := by
  rw [intCountIco_eq_ceil_sub, sub_self]

@[simp] theorem intCountIco_add_int (x y : ℝ) (m : ℤ) :
    intCountIco (x + m) (y + m) = intCountIco x y := by
  rw [intCountIco_eq_ceil_sub, intCountIco_eq_ceil_sub, Int.ceil_add_intCast, Int.ceil_add_intCast]
  ring

/-- Signed crossing number `N(f) ∈ ℤ` of `f : ℝ → Circle` on `[a, b]` (`a ≤ b`) at `+1 ∈ Circle`. -/
noncomputable def circleCrossingNumber (a b : ℝ) (f : ℝ → Circle) : ℤ := by
  classical exact if hab : a ≤ b then
    if hf : ContinuousOn f (Icc a b) then
      let θ := (exists_continuousOn_lift hab hf (Complex.arg (f a)) (Circle.exp_arg (f a))).choose
      intCountIco (θ a / (2 * Real.pi)) (θ b / (2 * Real.pi))
    else 0
  else 0

/-- **Lift-independence of `circleCrossingNumber`** for any continuous lift `θ` on `[a, b]`. -/
theorem circleCrossingNumber_eq_of_lift {a b : ℝ} (hab : a ≤ b) {f : ℝ → Circle} {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc a b)) (hθf : ∀ t ∈ Icc a b, Circle.exp (θ t) = f t) :
    circleCrossingNumber a b f = intCountIco (θ a / (2 * Real.pi)) (θ b / (2 * Real.pi)) := by
  classical
  have hf : ContinuousOn f (Icc a b) :=
    (Circle.isCoveringMap_exp.continuous.comp_continuousOn hθ).congr fun t ht ↦ (hθf t ht).symm
  simp only [circleCrossingNumber, hab, hf, ↓reduceDIte]
  let ex := exists_continuousOn_lift hab hf (Complex.arg (f a)) (Circle.exp_arg (f a))
  obtain ⟨hθ₀, -, hθ₀f⟩ := ex.choose_spec
  obtain ⟨m, hm⟩ := exists_int_lift_sub_on_Icc hab hθ₀ hθ fun t ht ↦
    (hθ₀f t ht).trans (hθf t ht).symm
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have ha : ex.choose a / (2 * Real.pi) = θ a / (2 * Real.pi) + m := by
    rw [hm a (left_mem_Icc.mpr hab)]; field_simp [h2pi]
  have hb : ex.choose b / (2 * Real.pi) = θ b / (2 * Real.pi) + m := by
    rw [hm b (right_mem_Icc.mpr hab)]; field_simp [h2pi]
  change intCountIco (ex.choose a / (2 * Real.pi)) (ex.choose b / (2 * Real.pi)) = _
  rw [ha, hb, intCountIco_add_int]

theorem circleCrossingNumber_eq_ceil_sub_ceil {a b : ℝ} (hab : a ≤ b) {f : ℝ → Circle}
    {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc a b))
    (hθf : ∀ t ∈ Icc a b, Circle.exp (θ t) = f t) :
    circleCrossingNumber a b f = ⌈θ b / (2 * Real.pi)⌉ - ⌈θ a / (2 * Real.pi)⌉ := by
  rw [circleCrossingNumber_eq_of_lift hab hθ hθf, intCountIco_eq_ceil_sub]

@[simp] theorem circleCrossingNumber_self (a : ℝ) (f : ℝ → Circle) :
    circleCrossingNumber a a f = 0 := by
  rw [circleCrossingNumber_eq_of_lift le_rfl (θ := fun _ ↦ Complex.arg (f a)) continuousOn_const
      fun t ht ↦ by rw [le_antisymm ht.2 ht.1, Circle.exp_arg], intCountIco_self]

@[simp] theorem circleCrossingNumber_const {a b : ℝ} (hab : a ≤ b) (c : Circle) :
    circleCrossingNumber a b (fun _ ↦ c) = 0 := by
  rw [circleCrossingNumber_eq_of_lift hab continuousOn_const fun _ _ ↦ Circle.exp_arg c,
    intCountIco_self]

theorem circleCrossingNumber_congr {a b : ℝ} (hab : a ≤ b) {f g : ℝ → Circle}
    (hfg : EqOn f g (Icc a b)) : circleCrossingNumber a b f = circleCrossingNumber a b g := by
  classical
  by_cases hf : ContinuousOn f (Icc a b)
  · obtain ⟨θ, hθ, -, hθf⟩ :=
      exists_continuousOn_lift hab hf (Complex.arg (f a)) (Circle.exp_arg (f a))
    rw [circleCrossingNumber_eq_of_lift hab hθ hθf,
      circleCrossingNumber_eq_of_lift hab hθ fun t ht ↦ (hθf t ht).trans (hfg ht)]
  · simp [circleCrossingNumber, hab, hf,
      show ¬ ContinuousOn g (Icc a b) from fun hg ↦ hf (hg.congr hfg)]

/-- Endpoint-fixing affine homotopy in `ℝ` between `θ` (`u = 1`) and the linear path (`u = 0`). -/
noncomputable def liftAffineHomotopy (a b : ℝ) (θ : ℝ → ℝ) (t u : ℝ) : ℝ :=
  (1 - u) * ((1 - (t - a) / (b - a)) * θ a + ((t - a) / (b - a)) * θ b) + u * θ t

@[simp] theorem liftAffineHomotopy_left (a b : ℝ) (θ : ℝ → ℝ) (u : ℝ) :
    liftAffineHomotopy a b θ a u = θ a := by simp [liftAffineHomotopy]; ring

theorem liftAffineHomotopy_right {a b : ℝ} (hab : a ≠ b) (θ : ℝ → ℝ) (u : ℝ) :
    liftAffineHomotopy a b θ b u = θ b := by
  simp [liftAffineHomotopy, div_self (sub_ne_zero.mpr hab.symm)]; ring

@[simp] theorem liftAffineHomotopy_one (a b : ℝ) (θ : ℝ → ℝ) (t : ℝ) :
    liftAffineHomotopy a b θ t 1 = θ t := by simp [liftAffineHomotopy]

theorem circleCrossingNumber_exp_liftAffineHomotopy {a b : ℝ} (hab : a < b) {f : ℝ → Circle}
    {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Icc a b))
    (hθf : ∀ t ∈ Icc a b, Circle.exp (θ t) = f t) (u : ℝ) :
    circleCrossingNumber a b (fun t ↦ Circle.exp (liftAffineHomotopy a b θ t u)) =
      circleCrossingNumber a b f := by
  have hcont : ContinuousOn (fun t ↦ liftAffineHomotopy a b θ t u) (Icc a b) := by
    unfold liftAffineHomotopy; fun_prop
  rw [circleCrossingNumber_eq_of_lift hab.le hcont (fun _ _ ↦ rfl),
    circleCrossingNumber_eq_of_lift hab.le hθ hθf,
    liftAffineHomotopy_left, liftAffineHomotopy_right hab.ne]

/-- **Fundamental integral-plus-endpoint identity** for `circleCrossingNumber`. -/
theorem circleCrossingNumber_eq_integral_add_endpoint {a b : ℝ} (hab : a ≤ b) {f : ℝ → Circle}
    (hf : ContinuousOn f (Icc a b)) :
    (circleCrossingNumber a b f : ℝ) =
      circlePullbackIntegral a b f +
        (circleCanonicalAngle (f a) - circleCanonicalAngle (f b)) / (2 * Real.pi) +
        ((circleOneIndicator (f a) : ℝ) - (circleOneIndicator (f b) : ℝ)) := by
  obtain ⟨θ, hθ, -, hθf⟩ :=
    exists_continuousOn_lift hab hf (Complex.arg (f a)) (Circle.exp_arg (f a))
  rw [circleCrossingNumber_eq_ceil_sub_ceil hab hθ hθf,
    circlePullbackIntegral_eq_lift_sub hab hθ hθf, Int.cast_sub,
    ceil_normalized_angle_eq (θ b), ceil_normalized_angle_eq (θ a),
    hθf a (left_mem_Icc.mpr hab), hθf b (right_mem_Icc.mpr hab)]
  ring

theorem circleCrossingNumber_eq_degree {a b : ℝ} (hab : a ≤ b) {f : ℝ → Circle}
    (hf : ContinuousOn f (Icc a b)) (hloop : f a = f b) :
    circleCrossingNumber a b f =
      Circle.degree ((pathOfContinuousOnIcc hab hf).cast rfl hloop) := by
  apply Int.cast_injective (α := ℝ)
  rw [circleCrossingNumber_eq_integral_add_endpoint hab hf,
    circlePullbackIntegral_eq_degree hab hf hloop, congrArg circleCanonicalAngle hloop,
    congrArg circleOneIndicator hloop]
  ring

theorem circleCrossingNumber_add_adjacent {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {f : ℝ → Circle} (hf : ContinuousOn f (Icc a b)) :
    circleCrossingNumber a c f + circleCrossingNumber c b f = circleCrossingNumber a b f := by
  obtain ⟨θ, hθ, -, hexp⟩ :=
    exists_continuousOn_lift (hac.trans hcb) hf (Complex.arg (f a)) (Circle.exp_arg (f a))
  rw [circleCrossingNumber_eq_ceil_sub_ceil hac (hθ.mono (Icc_subset_Icc_right hcb))
      (fun t ht ↦ hexp t (Icc_subset_Icc_right hcb ht)),
    circleCrossingNumber_eq_ceil_sub_ceil hcb (hθ.mono (Icc_subset_Icc_left hac))
      (fun t ht ↦ hexp t (Icc_subset_Icc_left hac ht)),
    circleCrossingNumber_eq_ceil_sub_ceil (hac.trans hcb) hθ hexp]
  ring

/-- Concatenation additivity `N(f ⋆ g) = N(f) + N(g)` when `f b = g b`. -/
theorem circleCrossingNumber_glue {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {f g : ℝ → Circle} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc b c))
    (hfb : f b = g b) :
    circleCrossingNumber a c (fun t ↦ if t < b then f t else g t) =
      circleCrossingNumber a b f + circleCrossingNumber b c g := by
  have heqf : EqOn (fun t ↦ if t < b then f t else g t) f (Icc a b) := fun t ht ↦ by
    by_cases hlt : t < b
    · simp [hlt]
    · simp [le_antisymm ht.2 (not_lt.mp hlt), hfb]
  have heqg : EqOn (fun t ↦ if t < b then f t else g t) g (Icc b c) :=
    fun t ht ↦ by simp [not_lt.mpr ht.1]
  have hcont : ContinuousOn (fun t ↦ if t < b then f t else g t) (Icc a c) := by
    rw [← Icc_union_Icc_eq_Icc hab hbc,
      continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
    exact ⟨hf.congr heqf, hg.congr heqg⟩
  rw [← circleCrossingNumber_add_adjacent hab hbc hcont,
    circleCrossingNumber_congr hab heqf, circleCrossingNumber_congr hbc heqg]

theorem circleCrossingNumber_trans {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {f g : ℝ → Circle} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc b c))
    (hfb : f b = g b) :
    circleCrossingNumber a c (fun t ↦ if t < b then f t else g t) =
      circleCrossingNumber a b f + circleCrossingNumber b c g :=
  circleCrossingNumber_glue hab hbc hf hg hfb

theorem circleCrossingNumber_eq_of_homotopy_rel {a b : ℝ} (hab : a ≤ b) {F : ℝ × ℝ → Circle}
    (hF : ContinuousOn F (Icc a b ×ˢ Icc 0 1))
    (ha : ∀ u ∈ Icc (0 : ℝ) 1, F (a, u) = F (a, 0))
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, F (b, u) = F (b, 0)) :
    circleCrossingNumber a b (fun t ↦ F (t, 0)) =
      circleCrossingNumber a b (fun t ↦ F (t, 1)) := by
  have h0 : ContinuousOn (fun t ↦ F (t, 0)) (Icc a b) :=
    hF.comp (by fun_prop) fun _ ht ↦ ⟨ht, left_mem_Icc.mpr zero_le_one⟩
  have h1 : ContinuousOn (fun t ↦ F (t, 1)) (Icc a b) :=
    hF.comp (by fun_prop) fun _ ht ↦ ⟨ht, right_mem_Icc.mpr zero_le_one⟩
  have hrect := circlePullbackIntegral_rectangle hab zero_le_one hF
  rw [circlePullbackIntegral_congr zero_le_one ha, circlePullbackIntegral_const,
    circlePullbackIntegral_congr zero_le_one hb, circlePullbackIntegral_const] at hrect
  apply Int.cast_injective (α := ℝ)
  rw [circleCrossingNumber_eq_integral_add_endpoint hab h0,
    circleCrossingNumber_eq_integral_add_endpoint hab h1,
    ha 1 (right_mem_Icc.mpr zero_le_one), hb 1 (right_mem_Icc.mpr zero_le_one)]
  linarith

private lemma ceil_sub_eq_ceil {x δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : ((⌈x⌉ - 1 : ℤ) : ℝ) < x - δ) :
    ⌈x - δ⌉ = ⌈x⌉ :=
  le_antisymm (Int.ceil_mono (by linarith)) (by have := Int.lt_ceil.mpr hδ₁; omega)

/-- **Small negative rotation stability**: `N(f) = N(e^{-iη} f)` for all `0 < η ≤ ε`. -/
theorem exists_pos_circleCrossingNumber_rot_neg {a b : ℝ} (hab : a ≤ b) {f : ℝ → Circle}
    (hf : ContinuousOn f (Icc a b)) :
    ∃ ε > 0, ∀ η, 0 < η → η ≤ ε →
      circleCrossingNumber a b f =
        circleCrossingNumber a b (fun t ↦ Circle.exp (-η) * f t) := by
  obtain ⟨θ, hθ, -, hθf⟩ :=
    exists_continuousOn_lift hab hf (Complex.arg (f a)) (Circle.exp_arg (f a))
  set xa : ℝ := θ a / (2 * Real.pi); set xb : ℝ := θ b / (2 * Real.pi)
  have hda : 0 < xa - ((⌈xa⌉ - 1 : ℤ) : ℝ) :=
    sub_pos.mpr (by push_cast; linarith [Int.ceil_lt_add_one xa])
  have hdb : 0 < xb - ((⌈xb⌉ - 1 : ℤ) : ℝ) :=
    sub_pos.mpr (by push_cast; linarith [Int.ceil_lt_add_one xb])
  let da : ℝ := xa - ((⌈xa⌉ - 1 : ℤ) : ℝ); let db : ℝ := xb - ((⌈xb⌉ - 1 : ℤ) : ℝ)
  refine ⟨Real.pi * min da db, mul_pos Real.pi_pos (lt_min hda hdb), fun η hη₀ hηε ↦ ?_⟩
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [circleCrossingNumber_eq_ceil_sub_ceil hab hθ hθf,
    circleCrossingNumber_eq_ceil_sub_ceil hab (θ := fun t ↦ θ t - η) (hθ.sub continuousOn_const)
      (fun t ht ↦ by rw [sub_eq_neg_add, Circle.exp_add, hθf t ht]), sub_div, sub_div]
  have hδ_pos : 0 ≤ η / (2 * Real.pi) := div_nonneg hη₀.le h2pi.le
  have hδ_le_a : η / (2 * Real.pi) ≤ da / 2 := by
    have := hηε.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) Real.pi_pos.le)
    rw [div_le_iff₀ h2pi]; linarith
  have hδ_le_b : η / (2 * Real.pi) ≤ db / 2 := by
    have := hηε.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) Real.pi_pos.le)
    rw [div_le_iff₀ h2pi]; linarith
  rw [ceil_sub_eq_ceil hδ_pos (by dsimp [da] at hδ_le_a hda; linarith),
    ceil_sub_eq_ceil hδ_pos (by dsimp [db] at hδ_le_b hdb; linarith)]

/-- Torus crossing number `N(f) = ∑_j N(t ↦ f t j)` for a continuous map `f : ℝ → (ι → Circle)`. -/
noncomputable def torusCrossingNumber {ι : Type*} [Fintype ι]
    (a b : ℝ) (f : ℝ → ι → Circle) : ℤ :=
  ∑ j : ι, circleCrossingNumber a b (fun t ↦ f t j)

theorem torusCrossingNumber_def {ι : Type*} [Fintype ι] (a b : ℝ) (f : ℝ → ι → Circle) :
    torusCrossingNumber a b f = ∑ j : ι, circleCrossingNumber a b (fun t ↦ f t j) := rfl

@[simp] theorem torusCrossingNumber_self {ι : Type*} [Fintype ι] (a : ℝ) (f : ℝ → ι → Circle) :
    torusCrossingNumber a a f = 0 := by simp [torusCrossingNumber]

@[simp] theorem torusCrossingNumber_const {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a ≤ b)
    (c : ι → Circle) : torusCrossingNumber a b (fun _ ↦ c) = 0 := by
  simp [torusCrossingNumber, circleCrossingNumber_const hab]

theorem torusCrossingNumber_add_adjacent {ι : Type*} [Fintype ι] {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) {f : ℝ → ι → Circle}
    (hf : ∀ j : ι, ContinuousOn (fun t ↦ f t j) (Icc a b)) :
    torusCrossingNumber a c f + torusCrossingNumber c b f = torusCrossingNumber a b f := by
  simp only [torusCrossingNumber, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ circleCrossingNumber_add_adjacent hac hcb (hf j)

/-- **Torus crossing-number integral and endpoint identity** on `(S¹)^ι`. -/
theorem torusCrossingNumber_eq_prod_integral_add_endpoint {ι : Type*} [Fintype ι] {a b : ℝ}
    (hab : a ≤ b) {f : ℝ → ι → Circle}
    (hf : ∀ j : ι, ContinuousOn (fun t ↦ f t j) (Icc a b)) :
    (torusCrossingNumber a b f : ℝ) =
      circlePullbackIntegral a b (fun t ↦ ∏ j : ι, f t j) +
        (∑ j : ι, (circleCanonicalAngle (f a j) - circleCanonicalAngle (f b j)) / (2 * Real.pi)) +
        ((∑ j : ι, (circleOneIndicator (f a j) : ℝ)) -
          (∑ j : ι, (circleOneIndicator (f b j) : ℝ))) := by
  rw [torusCrossingNumber_def, Int.cast_sum,
    circlePullbackIntegral_finset_prod Finset.univ hab fun j _ ↦ hf j]
  have hterm : ∀ j : ι, (circleCrossingNumber a b (fun t ↦ f t j) : ℝ) =
      circlePullbackIntegral a b (fun t ↦ f t j) +
        (circleCanonicalAngle (f a j) - circleCanonicalAngle (f b j)) / (2 * Real.pi) +
        ((circleOneIndicator (f a j) : ℝ) - (circleOneIndicator (f b j) : ℝ)) :=
    fun j ↦ circleCrossingNumber_eq_integral_add_endpoint hab (hf j)
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]

end Papers.arxiv_2609_03061
