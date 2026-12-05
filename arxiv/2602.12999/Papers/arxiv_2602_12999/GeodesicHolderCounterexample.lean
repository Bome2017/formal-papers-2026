module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Borrelli, Jean-Baptiste Follet,
   Boris Thibert, "Submanifolds of class $C^{1,α}$ and sets with positive $μ$-reach",
   arXiv:2602.12999 (v1), https://arxiv.org/abs/2602.12999v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12999.GeodesicAndBall

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Counterexamples for Lemma 4.4 on Slit-Annulus Domains

This module formalizes two Case-1 counterexamples for Lemma 4.4 of Borrelli–Follet–Thibert
(*Submanifolds of class $C^{1,\alpha}$ and sets with positive $\mu$-reach*, arXiv:2602.12999v1),
both on planar slit-annulus domains $U \subseteq \mathbb{E}^2$ with $\alpha = 1$ and
$f(x, y) = \mathrm{Complex.arg}(x + i y)$:
- `counterexample_lem_carac_c1alpha_2`: under all hypotheses including
  $U = \mathrm{interior}(\overline{U})$, the literal linear-$\lambda_M$ bound
  `(C * lamM / (1 + α)) * ‖y - x‖ ^ (1 + α)` fails on a thin open-gap crescent domain;
- `counterexample_lem_carac_c1alpha_2_without_interior_eq`: under the literal hypotheses of
  Lemma 4.4 without $U = \mathrm{interior}(\overline{U})$, even the sharpened
  $\lambda_M^{1+\alpha}$ bound `(C * lamM ^ (1 + α) / (1 + α)) * ‖y - x‖ ^ (1 + α)` fails on
  the zero-width slit annulus $U = \{z \in \mathbb{E}^2 : 1 < \|z\| < 2\} \setminus
  ((-\infty, 0] \times \{0\})$.
-/

public section

namespace Papers.arxiv_2602_12999

open Set Metric Topology Filter
open scoped ENNReal NNReal RealInnerProductSpace Manifold

/-! ### Section 1: Counterexample to the Linear-$\lambda_M$ Bound -/

section Counterexample

private noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1

@[simp] private lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := by simp [vec2]
@[simp] private lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := by simp [vec2]

private lemma vec2_eta (p : EuclideanSpace ℝ (Fin 2)) : vec2 (p 0) (p 1) = p := by
  ext i; revert i; rw [Fin.forall_fin_two]; simp

private lemma vec2_norm_sq (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [vec2]

private lemma Continuous.vec2 {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ vec2 (f x) (g x)) :=
  (hf.smul continuous_const).add (hg.smul continuous_const)

private lemma ContinuousOn.vec2 {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {s : Set X}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ vec2 (f x) (g x)) s :=
  (hf.smul continuousOn_const).add (hg.smul continuousOn_const)

private lemma ContDiff.vec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {m : WithTop ℕ∞} (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) :
    ContDiff ℝ m (fun x ↦ vec2 (f x) (g x)) :=
  (hf.smul contDiff_const).add (hg.smul contDiff_const)

private lemma ContDiffOn.vec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {s : Set E} {m : WithTop ℕ∞}
    (hf : ContDiffOn ℝ m f s) (hg : ContDiffOn ℝ m g s) :
    ContDiffOn ℝ m (fun x ↦ vec2 (f x) (g x)) s :=
  (hf.smul contDiffOn_const).add (hg.smul contDiffOn_const)

private noncomputable def toComplexCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj 0) +
    (Complex.I • Complex.ofRealCLM).comp (EuclideanSpace.proj 1)

@[simp]
private lemma toComplexCLM_apply (p : EuclideanSpace ℝ (Fin 2)) :
    toComplexCLM p = (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by
  simp [toComplexCLM, mul_comm]

private lemma norm_toComplexCLM (p : EuclideanSpace ℝ (Fin 2)) :
    ‖toComplexCLM p‖ = ‖p‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, ← Real.sqrt_sq (norm_nonneg p),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

private lemma isC1SubmanifoldWithBoundary_image_of_diffeo {d : ℕ}
    (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (hφ : ContDiffOn ℝ 1 φ φ.source) (hφ_symm : ContDiffOn ℝ 1 φ.symm φ.target)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_sub : K ⊆ φ.source)
    (hK : IsC1SubmanifoldWithBoundary d K) :
    IsC1SubmanifoldWithBoundary d (φ '' K) := by
  obtain ⟨hd, hcharts⟩ := (isC1SubmanifoldWithBoundary_def d K).mp hK
  rw [isC1SubmanifoldWithBoundary_def]
  refine ⟨hd, fun p hp ↦ ?_⟩
  obtain ⟨q, hqK, rfl⟩ := hp
  have hq_src : q ∈ φ.source := hK_sub hqK
  obtain ⟨e, hqe, he, hesymm, hkind⟩ := hcharts q hqK
  let e' := φ.symm.trans e
  refine ⟨e', ⟨φ.map_source hq_src, by simpa [e', φ.left_inv hq_src] using hqe⟩, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact he.comp (hφ_symm.mono inter_subset_left) inter_subset_right
  · rw [OpenPartialHomeomorph.trans_target]
    exact hφ.comp (hesymm.mono inter_subset_left) inter_subset_right
  · have hmem_iff : ∀ z ∈ e'.source, z ∈ φ '' K ↔ φ.symm z ∈ K := fun z hz ↦ by
      rw [OpenPartialHomeomorph.trans_source] at hz
      refine ⟨?_, fun hzk ↦ ⟨φ.symm z, hzk, φ.right_inv hz.1⟩⟩
      rintro ⟨k, hk, rfl⟩; rwa [φ.left_inv (hK_sub hk)]
    rcases hkind with hint | ⟨i, hqi, hbdry⟩
    · refine Or.inl fun z hz ↦ ?_
      rw [hmem_iff z hz]; rw [OpenPartialHomeomorph.trans_source] at hz
      exact hint (φ.symm z) hz.2
    · refine Or.inr ⟨i, by simpa [e', φ.left_inv hq_src] using hqi, fun z hz ↦ ?_⟩
      rw [hmem_iff z hz]; rw [OpenPartialHomeomorph.trans_source] at hz
      exact hbdry (φ.symm z) hz.2

private lemma closure_interior_image_of_diffeo
    (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    {D K : Set (EuclideanSpace ℝ (Fin 2))} (hDK : D ⊆ K) (hK_sub : K ⊆ φ.source)
    (hD_open : IsOpen D) (hK_comp : IsCompact K)
    (h_clos : closure D = K) (h_int : interior K = D) :
    IsOpen (φ '' D) ∧ IsCompact (φ '' K) ∧
      closure (φ '' D) = φ '' K ∧ interior (φ '' K) = φ '' D := by
  have hU_open : IsOpen (φ '' D) := φ.isOpen_image_of_subset_source hD_open (hDK.trans hK_sub)
  have hM_comp : IsCompact (φ '' K) := hK_comp.image_of_continuousOn (φ.continuousOn.mono hK_sub)
  have h_closure : closure (φ '' D) = φ '' K := by
    refine le_antisymm (hM_comp.isClosed.closure_subset_iff.mpr (image_mono hDK)) ?_
    rintro _ ⟨q, hqK, rfl⟩
    rw [_root_.mem_closure_iff]
    intro V hV hpV
    obtain ⟨d, ⟨_, hdV⟩, hdD⟩ := _root_.mem_closure_iff.mp (h_clos ▸ hqK)
      (φ.source ∩ φ ⁻¹' V) (φ.continuousOn.isOpen_inter_preimage φ.open_source hV)
      ⟨hK_sub hqK, hpV⟩
    exact ⟨φ d, hdV, d, hdD, rfl⟩
  have h_interior : interior (φ '' K) = φ '' D := by
    refine le_antisymm ?_ (interior_maximal (image_mono hDK) hU_open)
    rintro p hp_int
    obtain ⟨q, hqK, rfl⟩ := interior_subset hp_int
    have hW_sub : φ.source ∩ φ ⁻¹' interior (φ '' K) ⊆ K := by
      rintro z ⟨hz_src, hz_int⟩
      obtain ⟨k, hkK, hfk⟩ := interior_subset hz_int
      have hzk : k = z := by
        simpa [φ.left_inv (hK_sub hkK), φ.left_inv hz_src] using congrArg φ.symm hfk
      exact hzk ▸ hkK
    exact ⟨q, h_int ▸ interior_maximal hW_sub
      (φ.continuousOn.isOpen_inter_preimage φ.open_source isOpen_interior)
      ⟨hK_sub hqK, hp_int⟩, rfl⟩
  exact ⟨hU_open, hM_comp, h_closure, h_interior⟩

private noncomputable def pairEquiv2 :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (2 - 2)) where
  toFun := fun w ↦ (w, 0)
  invFun := fun z ↦ z.1
  left_inv := fun _ ↦ rfl
  right_inv := fun z ↦ by
    ext i
    · rfl
    · exact Fin.elim0 (Fin.cast (Nat.sub_self 2) i)
  map_add' := fun _ _ ↦ by simp
  map_smul' := fun _ _ ↦ by simp
  continuous_toFun := continuous_id.prodMk continuous_const
  continuous_invFun := continuous_fst

private noncomputable def unitRot (p : EuclideanSpace ℝ (Fin 2)) (hp_sq : p 0 ^ 2 + p 1 ^ 2 = 1) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := fun w ↦ vec2 (p 0 * w 0 + p 1 * w 1) (-(p 1) * w 0 + p 0 * w 1)
  invFun := fun z ↦ vec2 (p 0 * z 0 - p 1 * z 1) (p 1 * z 0 + p 0 * z 1)
  left_inv := fun w ↦ by
    ext i; revert i; rw [Fin.forall_fin_two]
    exact ⟨by simp; linear_combination w 0 * hp_sq, by simp; linear_combination w 1 * hp_sq⟩
  right_inv := fun z ↦ by
    ext i; revert i; rw [Fin.forall_fin_two]
    exact ⟨by simp; linear_combination z 0 * hp_sq, by simp; linear_combination z 1 * hp_sq⟩
  map_add' := fun x y ↦ by
    ext i; revert i; rw [Fin.forall_fin_two]; exact ⟨by simp; ring, by simp; ring⟩
  map_smul' := fun c x ↦ by
    ext i; revert i; rw [Fin.forall_fin_two]; exact ⟨by simp; ring, by simp; ring⟩
  continuous_toFun := Continuous.vec2
    ((continuous_const.mul (EuclideanSpace.proj 0).continuous).add
      (continuous_const.mul (EuclideanSpace.proj 1).continuous))
    ((continuous_const.mul (EuclideanSpace.proj 0).continuous).add
      (continuous_const.mul (EuclideanSpace.proj 1).continuous))
  continuous_invFun := Continuous.vec2
    ((continuous_const.mul (EuclideanSpace.proj 0).continuous).sub
      (continuous_const.mul (EuclideanSpace.proj 1).continuous))
    ((continuous_const.mul (EuclideanSpace.proj 0).continuous).add
      (continuous_const.mul (EuclideanSpace.proj 1).continuous))

private lemma unitRot_norm_sq (p : EuclideanSpace ℝ (Fin 2)) (hp_sq : p 0 ^ 2 + p 1 ^ 2 = 1)
    (w : EuclideanSpace ℝ (Fin 2)) : ‖unitRot p hp_sq w‖ ^ 2 = ‖w‖ ^ 2 := by
  have h1 : ‖unitRot p hp_sq w‖ ^ 2 =
      (p 0 * w 0 + p 1 * w 1) ^ 2 + (-(p 1) * w 0 + p 0 * w 1) ^ 2 := by
    change ‖vec2 (p 0 * w 0 + p 1 * w 1) (-(p 1) * w 0 + p 0 * w 1)‖ ^ 2 = _
    rw [vec2_norm_sq]
  have h2 : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by rw [← vec2_norm_sq, vec2_eta]
  rw [h1, h2]; linear_combination (w 0 ^ 2 + w 1 ^ 2) * hp_sq

private noncomputable def halfDiskChart :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (2 - 2))) where
  toFun := fun z ↦ (vec2 (1 - z 0 ^ 2 - z 1 ^ 2) (z 1), 0)
  invFun := fun y ↦ vec2 (Real.sqrt (1 - y.1 0 - y.1 1 ^ 2)) (y.1 1)
  source := {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0}
  target := {y : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (2 - 2)) | y.1 0 + y.1 1 ^ 2 < 1}
  map_source' := fun z hz ↦ by
    change 0 < z 0 at hz
    change (vec2 (1 - z 0 ^ 2 - z 1 ^ 2) (z 1)) 0 + (vec2 (1 - z 0 ^ 2 - z 1 ^ 2) (z 1)) 1 ^ 2 < 1
    simp only [vec2_zero, vec2_one]; linarith [sq_pos_of_pos hz]
  map_target' := fun y hy ↦ by
    change y.1 0 + y.1 1 ^ 2 < 1 at hy
    change 0 < (vec2 (Real.sqrt (1 - y.1 0 - y.1 1 ^ 2)) (y.1 1)) 0
    rw [vec2_zero]; exact Real.sqrt_pos.mpr (by linarith)
  left_inv' := fun z hz ↦ by
    have hsq : 1 - (1 - z 0 ^ 2 - z 1 ^ 2) - z 1 ^ 2 = z 0 ^ 2 := by ring
    ext i; revert i; rw [Fin.forall_fin_two]; simp [hsq, Real.sqrt_sq hz.le]
  right_inv' := fun y hy ↦ by
    change y.1 0 + y.1 1 ^ 2 < 1 at hy
    have hnn : 0 ≤ 1 - y.1 0 - y.1 1 ^ 2 := by linarith
    ext i
    · revert i; rw [Fin.forall_fin_two]; exact ⟨by simp [Real.sq_sqrt hnn]; ring, by simp⟩
    · exact Fin.elim0 (Fin.cast (Nat.sub_self 2) i)
  open_source := isOpen_Ioi.preimage (EuclideanSpace.proj 0).continuous
  open_target := isOpen_Iio.preimage
    (((EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)).continuous.add
      ((((EuclideanSpace.proj 1).comp (ContinuousLinearMap.fst ℝ _ _)).continuous).pow 2))
  continuousOn_toFun := Continuous.continuousOn
    (Continuous.prodMk (Continuous.vec2
      ((continuous_const.sub ((EuclideanSpace.proj 0).continuous.pow 2)).sub
        ((EuclideanSpace.proj 1).continuous.pow 2))
      (EuclideanSpace.proj 1).continuous) continuous_const)
  continuousOn_invFun := ContinuousOn.vec2
    (ContinuousOn.sqrt ((continuous_const.sub
      ((EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)).continuous).sub
      (((EuclideanSpace.proj 1).comp
        (ContinuousLinearMap.fst ℝ _ _)).continuous.pow 2)).continuousOn)
    ((EuclideanSpace.proj 1).comp (ContinuousLinearMap.fst ℝ _ _)).continuous.continuousOn

private lemma isC1SubmanifoldWithBoundary_closedBall :
    IsC1SubmanifoldWithBoundary 2 (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [isC1SubmanifoldWithBoundary_def]
  refine ⟨le_rfl, fun p hp ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hp
  by_cases hlt : ‖p‖ < 1
  · let e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (2 - 2))) :=
      (OpenPartialHomeomorph.ofSet (ball 0 1) isOpen_ball).trans
        pairEquiv2.toHomeomorph.toOpenPartialHomeomorph
    refine ⟨e, ⟨mem_ball_zero_iff.mpr hlt, mem_univ _⟩,
      pairEquiv2.contDiff.contDiffOn.comp contDiffOn_id (mapsTo_univ _ _),
      pairEquiv2.symm.contDiff.contDiffOn.comp contDiffOn_id (mapsTo_univ _ _),
      Or.inl fun z hz ↦ ?_⟩
    rw [OpenPartialHomeomorph.trans_source] at hz
    have h0 : (e z).2 = 0 := rfl
    simp [(mem_ball_zero_iff.mp hz.1).le, h0]
  · have hp1 : ‖p‖ = 1 := le_antisymm hp (not_lt.mp hlt)
    have hp_sq : p 0 ^ 2 + p 1 ^ 2 = 1 := by
      have hp1' : ‖vec2 (p 0) (p 1)‖ ^ 2 = 1 ^ 2 := by rw [vec2_eta, hp1]
      rw [vec2_norm_sq] at hp1'; linarith
    let rot := unitRot p hp_sq
    let e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (2 - 2))) :=
      rot.toHomeomorph.toOpenPartialHomeomorph.trans halfDiskChart
    have hcd1 : ContDiffOn ℝ 1 halfDiskChart halfDiskChart.source := by
      let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
      let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
      exact (ContDiff.prodMk (ContDiff.vec2
        ((contDiff_const.sub (p0.contDiff.pow 2)).sub (p1.contDiff.pow 2))
        p1.contDiff) contDiff_const).contDiffOn
    have hcd2 : ContDiffOn ℝ 1 halfDiskChart.symm halfDiskChart.target := by
      let q0 : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (2 - 2))) →L[ℝ] ℝ :=
        (EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)
      let q1 : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (2 - 2))) →L[ℝ] ℝ :=
        (EuclideanSpace.proj 1).comp (ContinuousLinearMap.fst ℝ _ _)
      exact ContDiffOn.vec2
        (((contDiff_const.sub q0.contDiff).sub (q1.contDiff.pow 2)).contDiffOn.sqrt fun y hy ↦ by
          have hy' : q0 y + q1 y ^ 2 < 1 := hy
          have hpos : 0 < 1 - q0 y - q1 y ^ 2 := by linarith
          exact hpos.ne')
        q1.contDiff.contDiffOn
    have hrot_eq : ∀ z, rot z = vec2 (p 0 * z 0 + p 1 * z 1) (-(p 1) * z 0 + p 0 * z 1) :=
      fun _ ↦ rfl
    have hp_pos_rot : 0 < (rot p) 0 := by rw [hrot_eq p, vec2_zero]; linarith
    have hcd2_comp : ContDiffOn ℝ 1 (fun w ↦ rot.symm (halfDiskChart.symm w)) e.target :=
      rot.symm.contDiff.contDiffOn.comp
        (hcd2.mono fun z hz ↦ by rw [OpenPartialHomeomorph.trans_target] at hz; exact hz.1)
        (mapsTo_univ _ _)
    refine ⟨e, ⟨mem_univ _, hp_pos_rot⟩,
      hcd1.comp rot.contDiff.contDiffOn (fun _ hz ↦ hz.2),
      hcd2_comp.congr (fun _ _ ↦ rfl),
      Or.inr ⟨0, ?_, fun z _ ↦ ?_⟩⟩
    · have he_p : (e p).1 = vec2 (1 - (rot p) 0 ^ 2 - (rot p) 1 ^ 2) ((rot p) 1) := rfl
      rw [he_p, vec2_zero, hrot_eq p, vec2_zero, vec2_one]
      linear_combination -(p 0 * p 0 + p 1 * p 1 + 1) * hp_sq
    · have he_z1 : (e z).1 = vec2 (1 - (rot z) 0 ^ 2 - (rot z) 1 ^ 2) ((rot z) 1) := rfl
      have he_z2 : (e z).2 = 0 := rfl
      rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg z), ← unitRot_norm_sq p hp_sq z,
        ← vec2_eta (rot z), vec2_norm_sq, he_z1, he_z2, vec2_zero]
      simp only [true_and, sub_nonneg]; constructor <;> intro h <;> linarith

private lemma norm_polar_vec (r θ : ℝ) (hr : 0 < r) :
    ‖vec2 (r * Real.cos θ) (r * Real.sin θ)‖ = r := by
  rw [← Real.sqrt_sq (norm_nonneg _), vec2_norm_sq,
    show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2)
      by ring,
    Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hr.le]

private lemma arg_polar_vec (r θ : ℝ) (hr : 0 < r) (hθ1 : -Real.pi < θ) (hθ2 : θ ≤ Real.pi) :
    Complex.arg (toComplexCLM (vec2 (r * Real.cos θ) (r * Real.sin θ))) = θ := by
  have htc : toComplexCLM (vec2 (r * Real.cos θ) (r * Real.sin θ)) =
      Complex.exp ((θ : ℂ) * Complex.I) * (r : ℂ) := by
    simp [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  rw [htc, Complex.arg_mul_real hr, Complex.arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos]
  exact ⟨hθ1, by linarith⟩

private noncomputable def polarChart :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  toFun := fun q ↦ vec2 (q 0 * Real.cos (q 1)) (q 0 * Real.sin (q 1))
  invFun := fun p ↦ vec2 ‖p‖ (Complex.arg (toComplexCLM p))
  source := {q : EuclideanSpace ℝ (Fin 2) | q 0 ∈ Ioo (1 : ℝ) 2 ∧ q 1 ∈ Ioo (-Real.pi) Real.pi}
  target := {p : EuclideanSpace ℝ (Fin 2) | ‖p‖ ∈ Ioo (1 : ℝ) 2 ∧
    toComplexCLM p ∈ Complex.slitPlane}
  map_source' := fun q hq ↦ by
    have hr := lt_trans zero_lt_one hq.1.1
    have hn := norm_polar_vec (q 0) (q 1) hr
    have ha := arg_polar_vec (q 0) (q 1) hr hq.2.1 hq.2.2.le
    refine ⟨?_, Complex.mem_slitPlane_iff_arg.mpr ⟨?_, fun h0 ↦ ?_⟩⟩
    · rw [hn]; exact hq.1
    · rw [ha]; exact hq.2.2.ne
    · have h1 : ‖toComplexCLM (vec2 (q 0 * Real.cos (q 1)) (q 0 * Real.sin (q 1)))‖ = 0 := by
        rw [h0, norm_zero]
      rw [norm_toComplexCLM, hn] at h1; linarith
  map_target' := fun p hp ↦ by
    change (vec2 ‖p‖ (Complex.arg (toComplexCLM p))) 0 ∈ Ioo 1 2 ∧
      (vec2 ‖p‖ (Complex.arg (toComplexCLM p))) 1 ∈ Ioo (-Real.pi) Real.pi
    rw [vec2_zero, vec2_one]
    exact ⟨hp.1, Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _)
      (Complex.slitPlane_arg_ne_pi hp.2)⟩
  left_inv' := fun q hq ↦ by
    have hr := lt_trans zero_lt_one hq.1.1
    change vec2 ‖vec2 (q 0 * Real.cos (q 1)) (q 0 * Real.sin (q 1))‖
      (Complex.arg (toComplexCLM (vec2 (q 0 * Real.cos (q 1)) (q 0 * Real.sin (q 1))))) = q
    rw [norm_polar_vec (q 0) (q 1) hr, arg_polar_vec (q 0) (q 1) hr hq.2.1 hq.2.2.le, vec2_eta]
  right_inv' := fun p _ ↦ by
    have hre := Complex.norm_mul_cos_arg (toComplexCLM p)
    have him := Complex.norm_mul_sin_arg (toComplexCLM p)
    rw [norm_toComplexCLM] at hre him
    have hre' : ‖p‖ * Real.cos (Complex.arg (toComplexCLM p)) = p 0 := by
      simpa [toComplexCLM_apply] using hre
    have him' : ‖p‖ * Real.sin (Complex.arg (toComplexCLM p)) = p 1 := by
      simpa [toComplexCLM_apply] using him
    change vec2 ((vec2 ‖p‖ (Complex.arg (toComplexCLM p))) 0 *
      Real.cos ((vec2 ‖p‖ (Complex.arg (toComplexCLM p))) 1))
      ((vec2 ‖p‖ (Complex.arg (toComplexCLM p))) 0 *
      Real.sin ((vec2 ‖p‖ (Complex.arg (toComplexCLM p))) 1)) = p
    rw [vec2_zero, vec2_one, hre', him', vec2_eta]
  open_source := (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)
  open_target := (isOpen_Ioo.preimage continuous_norm).inter
    (Complex.isOpen_slitPlane.preimage toComplexCLM.continuous)
  continuousOn_toFun := (Continuous.vec2
    ((EuclideanSpace.proj 0).continuous.mul
      (Real.continuous_cos.comp (EuclideanSpace.proj 1).continuous))
    ((EuclideanSpace.proj 0).continuous.mul
      (Real.continuous_sin.comp (EuclideanSpace.proj 1).continuous))).continuousOn
  continuousOn_invFun := ContinuousOn.vec2 continuous_norm.continuousOn
    (Complex.continuousOn_arg.comp toComplexCLM.continuous.continuousOn fun _ hp ↦ hp.2)

private lemma contDiffOn_polarChart : ContDiffOn ℝ 1 polarChart polarChart.source := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  exact (ContDiff.vec2 (p0.contDiff.mul (Real.contDiff_cos.comp p1.contDiff))
    (p0.contDiff.mul (Real.contDiff_sin.comp p1.contDiff))).contDiffOn

private lemma contDiffOn_arg_target :
    ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ Complex.arg (toComplexCLM p))
      polarChart.target := fun p hp ↦ by
  have hlog := (Complex.contDiffAt_log hp.2 (n := 1)).restrict_scalars ℝ
  have hcomp : ContDiffAt ℝ 1 (fun q : EuclideanSpace ℝ (Fin 2) ↦
      Complex.imCLM (Complex.log (toComplexCLM q))) p :=
    (Complex.imCLM.contDiff.contDiffAt.comp (toComplexCLM p) hlog).comp p
      toComplexCLM.contDiff.contDiffAt
  simpa only [Complex.imCLM_apply, Complex.log_im] using hcomp.contDiffWithinAt

private lemma contDiffOn_polarChart_symm :
    ContDiffOn ℝ 1 polarChart.symm polarChart.target := by
  have hnorm : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖p‖) polarChart.target := by
    have hsqrt : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (inner ℝ p p))
        polarChart.target :=
      (contDiff_id.inner ℝ contDiff_id).contDiffOn.sqrt fun p hp ↦ by
        rw [real_inner_self_eq_norm_sq]
        exact ne_of_gt (sq_pos_of_pos (lt_trans zero_lt_one hp.1.1))
    simpa only [← norm_eq_sqrt_real_inner] using hsqrt
  exact ContDiffOn.vec2 hnorm contDiffOn_arg_target

private lemma arg_fderiv_lipschitz {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU_sub : U ⊆ polarChart.target) :
    ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ Complex.arg (toComplexCLM p)) U ∧
    ∀ p ∈ U, ∀ q ∈ U,
      ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ Complex.arg (toComplexCLM z)) p -
       fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ Complex.arg (toComplexCLM z)) q‖ ≤
        1 * ‖p - q‖ ^ (1 : ℝ) := by
  refine ⟨contDiffOn_arg_target.mono hU_sub, fun p hp q hq ↦ ?_⟩
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ Complex.arg (toComplexCLM z)
  have hf_eq : f = fun z ↦ Complex.imCLM (Complex.log (toComplexCLM z)) := by
    ext z; simp [f, Complex.log_im]
  have hd : ∀ z ∈ polarChart.target,
      HasFDerivAt f
        (Complex.imCLM.comp (((toComplexCLM z)⁻¹ • (1 : ℂ →L[ℝ] ℂ)).comp toComplexCLM)) z := by
    intro z hz
    have hcomp : HasFDerivAt (fun w ↦ Complex.imCLM (Complex.log (toComplexCLM w)))
        (Complex.imCLM.comp (((toComplexCLM z)⁻¹ • (1 : ℂ →L[ℝ] ℂ)).comp toComplexCLM)) z :=
      Complex.imCLM.hasFDerivAt.comp z
        ((Complex.hasStrictFDerivAt_log_real hz.2).hasFDerivAt.comp z toComplexCLM.hasFDerivAt)
    rwa [← hf_eq] at hcomp
  have hp_t := hU_sub hp; have hq_t := hU_sub hq
  rw [(hd p hp_t).fderiv, (hd q hq_t).fderiv]; simp only [Real.rpow_one, one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h ↦ ?_
  have hval : (Complex.imCLM.comp (((toComplexCLM p)⁻¹ • (1 : ℂ →L[ℝ] ℂ)).comp toComplexCLM) -
      Complex.imCLM.comp (((toComplexCLM q)⁻¹ • (1 : ℂ →L[ℝ] ℂ)).comp toComplexCLM)) h =
      (((toComplexCLM p)⁻¹ - (toComplexCLM q)⁻¹) * toComplexCLM h).im := by simp [sub_mul]
  have hp_norm : 1 < ‖toComplexCLM p‖ := by rw [norm_toComplexCLM]; exact hp_t.1.1
  have hq_norm : 1 < ‖toComplexCLM q‖ := by rw [norm_toComplexCLM]; exact hq_t.1.1
  have hinv_diff : ‖(toComplexCLM p)⁻¹ - (toComplexCLM q)⁻¹‖ ≤ ‖p - q‖ := by
    rw [inv_sub_inv (norm_pos_iff.mp (lt_trans zero_lt_one hp_norm))
      (norm_pos_iff.mp (lt_trans zero_lt_one hq_norm)), norm_div, norm_mul,
      norm_sub_rev (toComplexCLM q) (toComplexCLM p), ← map_sub, norm_toComplexCLM]
    calc ‖p - q‖ / (‖toComplexCLM p‖ * ‖toComplexCLM q‖)
        ≤ ‖p - q‖ / (1 * 1) := div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num)
          (mul_le_mul hp_norm.le hq_norm.le zero_le_one (le_trans zero_le_one hp_norm.le))
      _ = ‖p - q‖ := by norm_num
  rw [hval, Real.norm_eq_abs]
  calc |(((toComplexCLM p)⁻¹ - (toComplexCLM q)⁻¹) * toComplexCLM h).im|
      ≤ ‖((toComplexCLM p)⁻¹ - (toComplexCLM q)⁻¹) * toComplexCLM h‖ := Complex.abs_im_le_norm _
    _ = ‖(toComplexCLM p)⁻¹ - (toComplexCLM q)⁻¹‖ * ‖toComplexCLM h‖ := norm_mul _ _
    _ ≤ ‖p - q‖ * ‖h‖ := by
        rw [norm_toComplexCLM]; exact mul_le_mul_of_nonneg_right hinv_diff (norm_nonneg _)

private lemma polar_inv_lipschitz {η : ℝ} (hη_ge : 1 / 1000 ≤ η) (hη_le : η ≤ 1 / 100)
    {q₁ q₂ : EuclideanSpace ℝ (Fin 2)}
    (hq₁ : q₁ 0 ∈ Icc (5 / 4 : ℝ) (7 / 4) ∧ q₁ 1 ∈ Icc (-(Real.pi - η)) (Real.pi - η))
    (hq₂ : q₂ 0 ∈ Icc (5 / 4 : ℝ) (7 / 4) ∧ q₂ 1 ∈ Icc (-(Real.pi - η)) (Real.pi - η)) :
    ‖q₂ - q₁‖ ≤ 8001 * ‖polarChart q₁ - polarChart q₂‖ := by
  set r₁ := q₁ 0; set θ₁ := q₁ 1; set r₂ := q₂ 0; set θ₂ := q₂ 1
  have h1cos : 1 - Real.cos (θ₂ - θ₁) = 2 * Real.sin ((θ₂ - θ₁) / 2) ^ 2 := by
    have h1 := Real.cos_sq_add_sin_sq ((θ₂ - θ₁) / 2)
    have h2 := Real.cos_two_mul ((θ₂ - θ₁) / 2)
    rw [show 2 * ((θ₂ - θ₁) / 2) = θ₂ - θ₁ by ring] at h2; linarith
  have hnorm_sq : ‖polarChart q₁ - polarChart q₂‖ ^ 2 =
      (r₂ - r₁) ^ 2 + 4 * r₁ * r₂ * Real.sin ((θ₂ - θ₁) / 2) ^ 2 := by
    have hdiff : polarChart q₁ - polarChart q₂ =
        vec2 (r₁ * Real.cos θ₁ - r₂ * Real.cos θ₂) (r₁ * Real.sin θ₁ - r₂ * Real.sin θ₂) := by
      ext i; revert i; rw [Fin.forall_fin_two]; simp [polarChart, r₁, θ₁, r₂, θ₂]
    rw [hdiff, vec2_norm_sq]
    calc (r₁ * Real.cos θ₁ - r₂ * Real.cos θ₂) ^ 2 + (r₁ * Real.sin θ₁ - r₂ * Real.sin θ₂) ^ 2
        = r₁ ^ 2 * (Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2) +
            r₂ ^ 2 * (Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2) -
            2 * r₁ * r₂ * (Real.cos θ₂ * Real.cos θ₁ + Real.sin θ₂ * Real.sin θ₁) := by ring
      _ = r₁ ^ 2 * 1 + r₂ ^ 2 * 1 - 2 * r₁ * r₂ * Real.cos (θ₂ - θ₁) := by
          rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, Real.cos_sub θ₂ θ₁]
      _ = (r₂ - r₁) ^ 2 + 2 * r₁ * r₂ * (1 - Real.cos (θ₂ - θ₁)) := by ring
      _ = (r₂ - r₁) ^ 2 + 4 * r₁ * r₂ * Real.sin ((θ₂ - θ₁) / 2) ^ 2 := by rw [h1cos]; ring
  have hr_diff : |r₂ - r₁| ≤ ‖polarChart q₁ - polarChart q₂‖ :=
    (abs_le_of_sq_le_sq' (by
      rw [sq_abs, hnorm_sq]
      nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (by linarith [hq₁.1.1]))
        (by linarith [hq₂.1.1] : 0 ≤ r₂), sq_nonneg (Real.sin ((θ₂ - θ₁) / 2))])
      (norm_nonneg _)).2
  set u : ℝ := |(θ₂ - θ₁) / 2|
  have hu_le : u ≤ Real.pi - η := by
    rw [abs_le]; constructor <;> linarith [hq₁.2.1, hq₁.2.2, hq₂.2.1, hq₂.2.2]
  have hpi3 := Real.pi_gt_three; have hpi4 := Real.pi_lt_four
  have hsin_abs : |Real.sin ((θ₂ - θ₁) / 2)| = Real.sin u := by
    rcases le_total 0 ((θ₂ - θ₁) / 2) with h | h
    · rw [← abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith))]
    · have hu_eq : (θ₂ - θ₁) / 2 = -u := by dsimp only [u]; rw [abs_of_nonpos h, neg_neg]
      rw [hu_eq, Real.sin_neg, abs_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith))]
  have hsin_lb : (2 * η / Real.pi ^ 2) * u ≤ Real.sin u := by
    by_cases hu_half : u ≤ Real.pi / 2
    · have hratio : 2 * η / Real.pi ^ 2 ≤ 2 / Real.pi := by
        rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by linarith)]; nlinarith
      exact (mul_le_mul_of_nonneg_right hratio (abs_nonneg _)).trans
        (Real.mul_le_sin (abs_nonneg _) hu_half)
    · have hu_gt : Real.pi / 2 < u := not_le.mp hu_half
      have hsin_mono : Real.sin η ≤ Real.sin u := by
        rw [← Real.sin_pi_sub u]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have hup : u / Real.pi ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      calc (2 * η / Real.pi ^ 2) * u = (2 / Real.pi * η) * (u / Real.pi) := by ring
        _ ≤ (2 / Real.pi * η) * 1 := mul_le_mul_of_nonneg_left hup (by positivity)
        _ ≤ Real.sin u := by
            rw [mul_one]; exact (Real.mul_le_sin (by linarith) (by linarith)).trans hsin_mono
  have hsin_norm : 2 * Real.sin u ≤ ‖polarChart q₁ - polarChart q₂‖ := by
    have h4 : 4 ≤ 4 * r₁ * r₂ := by nlinarith [hq₁.1.1, hq₂.1.1]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hnorm_sq, mul_pow, ← hsin_abs, sq_abs]
    nlinarith [sq_nonneg (r₂ - r₁), sq_nonneg (Real.sin ((θ₂ - θ₁) / 2))]
  have hθ_diff : |θ₂ - θ₁| ≤ 8000 * ‖polarChart q₁ - polarChart q₂‖ := by
    have hu_eq : u = |θ₂ - θ₁| / 2 := by dsimp only [u]; rw [abs_div]; norm_num
    have hpi_sq : Real.pi ^ 2 < 16 := by nlinarith
    have h1 : (1 / 8000 : ℝ) * |θ₂ - θ₁| ≤ 2 * Real.sin u := by
      calc (1 / 8000 : ℝ) * |θ₂ - θ₁|
          = 2 * ((2 * (1 / 1000 : ℝ) / 16) * (|θ₂ - θ₁| / 2)) := by ring
        _ ≤ 2 * ((2 * η / Real.pi ^ 2) * u) := by
            rw [hu_eq]
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by norm_num)
            exact div_le_div₀ (by positivity) (by linarith) (sq_pos_of_pos (by linarith)) hpi_sq.le
        _ ≤ 2 * Real.sin u := mul_le_mul_of_nonneg_left hsin_lb (by norm_num)
    linarith
  have hq_norm : ‖q₂ - q₁‖ ≤ |r₂ - r₁| + |θ₂ - θ₁| := by
    refine le_of_sq_le_sq ?_ (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have hq2 : ‖q₂ - q₁‖ ^ 2 = (q₂ - q₁) 0 ^ 2 + (q₂ - q₁) 1 ^ 2 := by
      have h := vec2_norm_sq ((q₂ - q₁) 0) ((q₂ - q₁) 1)
      rwa [vec2_eta] at h
    have h0 : (q₂ - q₁) 0 = r₂ - r₁ := rfl
    have h1 : (q₂ - q₁) 1 = θ₂ - θ₁ := rfl
    rw [hq2, h0, h1, ← sq_abs (r₂ - r₁), ← sq_abs (θ₂ - θ₁)]
    nlinarith [abs_nonneg (r₂ - r₁), abs_nonneg (θ₂ - θ₁)]
  linarith

private lemma polar_geodesicDist_bound {η : ℝ} (hη_ge : 1 / 1000 ≤ η) (hη_le : η ≤ 1 / 100)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_conv : Convex ℝ K)
    (hK_box : ∀ q ∈ K, q 0 ∈ Icc (5 / 4 : ℝ) (7 / 4) ∧ q 1 ∈ Icc (-(Real.pi - η)) (Real.pi - η)) :
    ∀ p₁ ∈ polarChart '' K, ∀ p₂ ∈ polarChart '' K,
      geodesicDist (polarChart '' K) p₁ p₂ ≤ ENNReal.ofReal (16002 * ‖p₁ - p₂‖) := by
  rintro p₁ ⟨q₁, hq₁, rfl⟩ p₂ ⟨q₂, hq₂, rfl⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ polarChart ((1 - t) • q₁ + t • q₂)
  have hK_sub : K ⊆ polarChart.source := fun q hq ↦
    ⟨⟨by linarith [(hK_box q hq).1.1], by linarith [(hK_box q hq).1.2]⟩,
     ⟨by linarith [(hK_box q hq).2.1], by linarith [(hK_box q hq).2.2]⟩⟩
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • q₁ + t • q₂ ∈ K := fun t ht ↦
    hK_conv hq₁ hq₂ (by linarith [ht.2]) ht.1 (by ring)
  have hγ_cd : ContDiffOn ℝ 1 γ (Icc 0 1) :=
    contDiffOn_polarChart.comp
      (((contDiffOn_const.sub contDiffOn_id).smul contDiffOn_const).add
        (contDiffOn_id.smul contDiffOn_const))
      fun t ht ↦ hK_sub (hseg t ht)
  have hle_path : geodesicDist (polarChart '' K) (polarChart q₁) (polarChart q₂) ≤
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖deriv γ t‖) := by
    rw [geodesicDist_def]
    exact csInf_le (OrderBot.bddBelow _)
      ⟨γ, hγ_cd, fun t ht ↦ ⟨_, hseg t ht, rfl⟩, by simp [γ], by simp [γ], rfl⟩
  set Δr : ℝ := q₂ 0 - q₁ 0; set Δθ : ℝ := q₂ 1 - q₁ 1
  let r : ℝ → ℝ := fun u ↦ (1 - u) * q₁ 0 + u * q₂ 0
  let θ : ℝ → ℝ := fun u ↦ (1 - u) * q₁ 1 + u * q₂ 1
  have hderiv_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv γ t‖ ≤ 2 * ‖q₂ - q₁‖ := fun t ht ↦ by
    have hr_bd : r t ∈ Icc (5 / 4 : ℝ) (7 / 4) := by simpa [r] using (hK_box _ (hseg t ht)).1
    have hdr : HasDerivAt r Δr t := by
      have h := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const
        (q₁ 0)).add ((hasDerivAt_id t).mul_const (q₂ 0))
      rw [show (0 - 1) * q₁ 0 + 1 * q₂ 0 = Δr by simp only [Δr]; ring] at h; exact h
    have hdθ : HasDerivAt θ Δθ t := by
      have h := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const
        (q₁ 1)).add ((hasDerivAt_id t).mul_const (q₂ 1))
      rw [show (0 - 1) * q₁ 1 + 1 * q₂ 1 = Δθ by simp only [Δθ]; ring] at h; exact h
    have hd1 : HasDerivAt (fun u ↦ r u * Real.cos (θ u))
        (Δr * Real.cos (θ t) - r t * Real.sin (θ t) * Δθ) t := by
      have h := hdr.mul ((Real.hasDerivAt_cos (θ t)).comp t hdθ)
      rw [show Δr * (Real.cos ∘ θ) t + r t * (-Real.sin (θ t) * Δθ) =
        Δr * Real.cos (θ t) - r t * Real.sin (θ t) * Δθ by simp; ring] at h; exact h
    have hd2 : HasDerivAt (fun u ↦ r u * Real.sin (θ u))
        (Δr * Real.sin (θ t) + r t * Real.cos (θ t) * Δθ) t := by
      have h := hdr.mul ((Real.hasDerivAt_sin (θ t)).comp t hdθ)
      rw [show Δr * (Real.sin ∘ θ) t + r t * (Real.cos (θ t) * Δθ) =
        Δr * Real.sin (θ t) + r t * Real.cos (θ t) * Δθ by simp; ring] at h; exact h
    have hdγ : HasDerivAt γ (vec2 (Δr * Real.cos (θ t) - r t * Real.sin (θ t) * Δθ)
        (Δr * Real.sin (θ t) + r t * Real.cos (θ t) * Δθ)) t := by
      have hγ_eq : γ = fun u ↦ (r u * Real.cos (θ u)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (r u * Real.sin (θ u)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        ext u i; revert i; rw [Fin.forall_fin_two]; simp [γ, polarChart, vec2, r, θ]
      rw [hγ_eq]
      exact (hd1.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
        (hd2.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    rw [hdγ.deriv, ← Real.sqrt_sq (norm_nonneg _), vec2_norm_sq]
    have htrig : (Δr * Real.cos (θ t) - r t * Real.sin (θ t) * Δθ) ^ 2 +
        (Δr * Real.sin (θ t) + r t * Real.cos (θ t) * Δθ) ^ 2 = Δr ^ 2 + r t ^ 2 * Δθ ^ 2 := by
      calc (Δr * Real.cos (θ t) - r t * Real.sin (θ t) * Δθ) ^ 2 +
            (Δr * Real.sin (θ t) + r t * Real.cos (θ t) * Δθ) ^ 2
          = Δr ^ 2 * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) +
            r t ^ 2 * Δθ ^ 2 * (Real.sin (θ t) ^ 2 + Real.cos (θ t) ^ 2) := by ring
        _ = Δr ^ 2 + r t ^ 2 * Δθ ^ 2 := by
            rw [Real.cos_sq_add_sin_sq, Real.sin_sq_add_cos_sq]; ring
    have hr2 : r t ^ 2 ≤ 4 := by nlinarith [hr_bd.1, hr_bd.2]
    have hq_sq : ‖q₂ - q₁‖ ^ 2 = Δr ^ 2 + Δθ ^ 2 := by
      have h := vec2_norm_sq ((q₂ - q₁) 0) ((q₂ - q₁) 1)
      rw [vec2_eta] at h; simpa [Δr, Δθ] using h
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [htrig, mul_pow, hq_sq]; nlinarith [hr2, sq_nonneg Δθ]
  have hint_deriv : IntervalIntegrable (fun t ↦ ‖deriv γ t‖) MeasureTheory.volume 0 1 := by
    refine ((hγ_cd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one)
      le_rfl).norm.intervalIntegrable_of_Icc zero_le_one).congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    have hne1 : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ 1 := by rw [MeasureTheory.ae_iff]; simp
    filter_upwards [hne1] with t ht hmem_u
    rw [Set.uIoc_of_le zero_le_one] at hmem_u
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hmem_u.1 (lt_of_le_of_ne hmem_u.2 ht))]
  have hlen_le : ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ ≤ 2 * ‖q₂ - q₁‖ := by
    simpa using intervalIntegral.integral_mono_on zero_le_one hint_deriv
      intervalIntegrable_const hderiv_le
  have hinv := polar_inv_lipschitz hη_ge hη_le (hK_box q₁ hq₁) (hK_box q₂ hq₂)
  exact hle_path.trans (ENNReal.ofReal_le_ofReal (by linarith))

private noncomputable def cexEllipseChart (b : ℝ) (hb : b ≠ 0) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  toFun := fun w ↦ vec2 (3 / 2 + w 0 / 4) (b * w 1)
  invFun := fun q ↦ vec2 (4 * (q 0 - 3 / 2)) (q 1 / b)
  source := univ
  target := univ
  map_source' := fun _ _ ↦ mem_univ _
  map_target' := fun _ _ ↦ mem_univ _
  left_inv' := fun w _ ↦ by
    ext i; revert i; rw [Fin.forall_fin_two]; exact ⟨by simp; ring, by simp [hb]⟩
  right_inv' := fun q _ ↦ by
    ext i; revert i; rw [Fin.forall_fin_two]
    exact ⟨by simp, by simp only [vec2_one]; exact mul_div_cancel₀ (q 1) hb⟩
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := Continuous.continuousOn
    (Continuous.vec2 (continuous_const.add ((EuclideanSpace.proj 0).continuous.div_const 4))
      (continuous_const.mul (EuclideanSpace.proj 1).continuous))
  continuousOn_invFun := Continuous.continuousOn
    (Continuous.vec2
      (continuous_const.mul ((EuclideanSpace.proj 0).continuous.sub continuous_const))
      ((EuclideanSpace.proj 1).continuous.div_const b))

private lemma cexEllipseChart_apply_zero (b : ℝ) (hb : b ≠ 0) (w : EuclideanSpace ℝ (Fin 2)) :
    (cexEllipseChart b hb w) 0 = 3 / 2 + w 0 / 4 := by
  change (vec2 (3 / 2 + w 0 / 4) (b * w 1)) 0 = 3 / 2 + w 0 / 4
  exact vec2_zero _ _

private lemma cexEllipseChart_apply_one (b : ℝ) (hb : b ≠ 0) (w : EuclideanSpace ℝ (Fin 2)) :
    (cexEllipseChart b hb w) 1 = b * w 1 := by
  change (vec2 (3 / 2 + w 0 / 4) (b * w 1)) 1 = b * w 1
  exact vec2_one _ _

private lemma cexEllipseChart_convex_closedBall (b : ℝ) (hb : b ≠ 0) :
    Convex ℝ (cexEllipseChart b hb '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ c₁ c₂ hc₁ hc₂ hc12
  refine ⟨c₁ • w₁ + c₂ • w₂,
    convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 hw₁ hw₂ hc₁ hc₂ hc12, ?_⟩
  ext i; revert i; rw [Fin.forall_fin_two]
  constructor
  · change (cexEllipseChart b hb (c₁ • w₁ + c₂ • w₂)) 0 =
      c₁ * (cexEllipseChart b hb w₁) 0 + c₂ * (cexEllipseChart b hb w₂) 0
    rw [cexEllipseChart_apply_zero, cexEllipseChart_apply_zero, cexEllipseChart_apply_zero]
    have hadd : (c₁ • w₁ + c₂ • w₂) 0 = c₁ * w₁ 0 + c₂ * w₂ 0 := rfl
    rw [hadd]
    linear_combination -(3 / 2 : ℝ) * hc12
  · change (cexEllipseChart b hb (c₁ • w₁ + c₂ • w₂)) 1 =
      c₁ * (cexEllipseChart b hb w₁) 1 + c₂ * (cexEllipseChart b hb w₂) 1
    rw [cexEllipseChart_apply_one, cexEllipseChart_apply_one, cexEllipseChart_apply_one]
    have hadd : (c₁ • w₁ + c₂ • w₂) 1 = c₁ * w₁ 1 + c₂ * w₂ 1 := rfl
    rw [hadd]
    ring

private lemma cexEllipseChart_box {b : ℝ} (hb : 0 < b) :
    ∀ q ∈ cexEllipseChart b hb.ne' '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      q 0 ∈ Icc (5 / 4 : ℝ) (7 / 4) ∧ q 1 ∈ Icc (-b) b := by
  rintro q ⟨w, hw, rfl⟩
  rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg w)] at hw
  have hnw : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    have h := vec2_norm_sq (w 0) (w 1); rwa [vec2_eta] at h
  rw [hnw] at hw
  have hw0_sq : w 0 ^ 2 ≤ 1 ^ 2 := by linarith [sq_nonneg (w 1)]
  have hw1_sq : w 1 ^ 2 ≤ 1 ^ 2 := by linarith [sq_nonneg (w 0)]
  obtain ⟨hw0_lo, hw0_hi⟩ := abs_le_of_sq_le_sq' hw0_sq zero_le_one
  obtain ⟨hw1_lo, hw1_hi⟩ := abs_le_of_sq_le_sq' hw1_sq zero_le_one
  rw [cexEllipseChart_apply_zero, cexEllipseChart_apply_one]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

private lemma cexEllipseChart_contDiff (b : ℝ) (hb : b ≠ 0) :
    ContDiffOn ℝ 1 (cexEllipseChart b hb) univ ∧
    ContDiffOn ℝ 1 (cexEllipseChart b hb).symm univ := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  exact ⟨(ContDiff.vec2 (contDiff_const.add (p0.contDiff.div_const 4))
      (contDiff_const.mul p1.contDiff)).contDiffOn,
    (ContDiff.vec2 (contDiff_const.mul (p0.contDiff.sub contDiff_const))
      (p1.contDiff.div_const b)).contDiffOn⟩

private lemma cex_domain_props
    (φ ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    (hφ_src : φ.source = univ)
    (hφ_cd : ContDiffOn ℝ 1 φ univ) (hφ_symm : ContDiffOn ℝ 1 φ.symm univ)
    (hK_sub : φ '' closedBall 0 1 ⊆ ψ.source)
    (hψ_cd : ContDiffOn ℝ 1 ψ ψ.source) (hψ_symm : ContDiffOn ℝ 1 ψ.symm ψ.target)
    (h_gdist : ∀ x ∈ ψ '' (φ '' closedBall 0 1), ∀ y ∈ ψ '' (φ '' closedBall 0 1),
      geodesicDist (ψ '' (φ '' closedBall 0 1)) x y ≤ ENNReal.ofReal (16002 * ‖x - y‖)) :
    IsOpen (ψ '' (φ '' ball 0 1)) ∧
    IsConnected (ψ '' (φ '' ball 0 1)) ∧
    ψ '' (φ '' ball 0 1) = interior (closure (ψ '' (φ '' ball 0 1))) ∧
    IsCompact (closure (ψ '' (φ '' ball 0 1))) ∧
    IsConnected (closure (ψ '' (φ '' ball 0 1))) ∧
    IsC1SubmanifoldWithBoundary 2 (closure (ψ '' (φ '' ball 0 1))) ∧
    ψ '' (φ '' ball 0 1) ⊆ ψ.target ∧
    (∀ x ∈ closure (ψ '' (φ '' ball 0 1)), ∀ y ∈ closure (ψ '' (φ '' ball 0 1)),
      geodesicDist (closure (ψ '' (φ '' ball 0 1))) x y ≤ ENNReal.ofReal (16002 * ‖x - y‖)) := by
  have hφ_sub : ∀ s : Set (EuclideanSpace ℝ (Fin 2)), s ⊆ φ.source := fun s _ _ ↦ by
    rw [hφ_src]; exact mem_univ _
  have hD_open : IsOpen (φ '' ball 0 1) :=
    φ.isOpen_image_of_subset_source isOpen_ball (hφ_sub _)
  have hD_conn : IsConnected (φ '' ball 0 1) :=
    IsConnected.image
      ((convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isConnected (nonempty_ball.mpr zero_lt_one))
      φ (φ.continuousOn.mono (hφ_sub _))
  have hK_comp : IsCompact (φ '' closedBall 0 1) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).image_of_continuousOn
      (φ.continuousOn.mono (hφ_sub _))
  have hK_conn : IsConnected (φ '' closedBall 0 1) :=
    IsConnected.image
      ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).isConnected
        (nonempty_closedBall.mpr zero_le_one))
      φ (φ.continuousOn.mono (hφ_sub _))
  have hDK : φ '' ball 0 1 ⊆ φ '' closedBall 0 1 := image_mono ball_subset_closedBall
  have hK_subm : IsC1SubmanifoldWithBoundary 2 (φ '' closedBall 0 1) :=
    isC1SubmanifoldWithBoundary_image_of_diffeo φ
      (by rwa [hφ_src]) (hφ_symm.mono (subset_univ _)) (hφ_sub _)
      isC1SubmanifoldWithBoundary_closedBall
  obtain ⟨_, _, h_clos_D, h_int_K⟩ := closure_interior_image_of_diffeo φ
    ball_subset_closedBall (hφ_sub _) isOpen_ball (isCompact_closedBall 0 1)
    (closure_ball 0 one_ne_zero) (interior_closedBall 0 one_ne_zero)
  obtain ⟨hU_open, hM_comp, h_clos_U, h_int_M⟩ :=
    closure_interior_image_of_diffeo ψ hDK hK_sub hD_open hK_comp h_clos_D h_int_K
  have h_subm_clos : IsC1SubmanifoldWithBoundary 2 (closure (ψ '' (φ '' ball 0 1))) := by
    rw [h_clos_U]
    exact isC1SubmanifoldWithBoundary_image_of_diffeo ψ hψ_cd hψ_symm hK_sub hK_subm
  have h_conn_clos : IsConnected (closure (ψ '' (φ '' ball 0 1))) := by
    rw [h_clos_U]
    exact IsConnected.image hK_conn ψ (ψ.continuousOn.mono hK_sub)
  have h_gdist_clos : ∀ x ∈ closure (ψ '' (φ '' ball 0 1)),
      ∀ y ∈ closure (ψ '' (φ '' ball 0 1)),
        geodesicDist (closure (ψ '' (φ '' ball 0 1))) x y ≤ ENNReal.ofReal (16002 * ‖x - y‖) := by
    intro x hx y hy
    rw [h_clos_U] at hx hy ⊢
    exact h_gdist x hx y hy
  exact ⟨hU_open, IsConnected.image hD_conn ψ (ψ.continuousOn.mono (hDK.trans hK_sub)),
    by rw [h_clos_U, h_int_M], h_clos_U ▸ hM_comp, h_conn_clos, h_subm_clos,
    fun x ⟨q, hqD, hqx⟩ ↦ hqx ▸ ψ.map_source (hK_sub (hDK hqD)), h_gdist_clos⟩

/-- Counterexample showing that the linear-$\lambda_M$ Taylor bound
`(C * lamM / (1 + α)) * ‖y - x‖ ^ (1 + α)` fails even when $U = \mathrm{interior}(\overline{U})$
is the interior of a compact connected $C^1$ submanifold with boundary, witnessed on a thin
crescent domain $U \subseteq \mathbb{E}^2$ with $\alpha = 1$ and
$f(x, y) = \mathrm{Complex.arg}(x + i y)$. -/
theorem counterexample_lem_carac_c1alpha_2 :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (C lamM : ℝ),
      IsOpen U ∧ IsConnected U ∧ U = interior (closure U) ∧
      IsCompact (closure U) ∧ IsConnected (closure U) ∧
      IsC1SubmanifoldWithBoundary 2 (closure U) ∧
      ContDiffOn ℝ 1 f U ∧
      0 < C ∧
      (∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * ‖x - y‖ ^ (1 : ℝ)) ∧
      0 < lamM ∧
      (∀ x ∈ closure U, ∀ y ∈ closure U,
        geodesicDist (closure U) x y ≤ ENNReal.ofReal (lamM * ‖x - y‖)) ∧
      ∃ x ∈ U, ∃ y ∈ U,
        (C * lamM / (1 + (1 : ℝ))) * ‖y - x‖ ^ (1 + (1 : ℝ)) <
          ‖f y - f x - fderiv ℝ f x (y - x)‖ := by
  set η : ℝ := 1 / 1000
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  set b : ℝ := Real.pi - η
  have hb_pos : 0 < b := by dsimp only [b, η]; linarith
  have hb_lt : b < Real.pi := by dsimp only [b, η]; linarith
  let φ := cexEllipseChart b hb_pos.ne'
  let U : Set (EuclideanSpace ℝ (Fin 2)) := polarChart '' (φ '' ball 0 1)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ Complex.arg (toComplexCLM p)
  obtain ⟨hφ_cd, hφ_symm⟩ := cexEllipseChart_contDiff b hb_pos.ne'
  have hK_box : ∀ q ∈ φ '' closedBall 0 1, q 0 ∈ Icc (5 / 4 : ℝ) (7 / 4) ∧ q 1 ∈ Icc (-b) b :=
    cexEllipseChart_box hb_pos
  have hK_sub : φ '' closedBall 0 1 ⊆ polarChart.source := fun q hq ↦
    ⟨⟨by linarith [(hK_box q hq).1.1], by linarith [(hK_box q hq).1.2]⟩,
     ⟨by linarith [(hK_box q hq).2.1, hb_lt], by linarith [(hK_box q hq).2.2, hb_lt]⟩⟩
  obtain ⟨hU_open, hU_conn, hU_eq, hM_comp, hM_conn, hM_sub, hU_tgt, h_gdist⟩ :=
    cex_domain_props φ polarChart rfl hφ_cd hφ_symm hK_sub
      contDiffOn_polarChart contDiffOn_polarChart_symm
      (polar_geodesicDist_bound le_rfl (by norm_num)
        (cexEllipseChart_convex_closedBall b hb_pos.ne') hK_box)
  obtain ⟨hf_cd, hf_lip⟩ := arg_fderiv_lipschitz hU_tgt
  refine ⟨U, f, 1, 16002, hU_open, hU_conn, hU_eq, hM_comp, hM_conn, hM_sub,
    hf_cd, one_pos, hf_lip, by norm_num, h_gdist, ?_⟩
  set θ₀ : ℝ := Real.pi - 2 * η
  have hθ₀_lt : θ₀ < b := by dsimp only [θ₀, b, η]; linarith
  let wPos : EuclideanSpace ℝ (Fin 2) := vec2 0 (θ₀ / b)
  let wNeg : EuclideanSpace ℝ (Fin 2) := vec2 0 (-(θ₀ / b))
  have hwPos_mem : wPos ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg wPos), vec2_norm_sq, zero_pow two_ne_zero,
      zero_add, div_pow, div_lt_one (sq_pos_of_pos hb_pos)]
    exact sq_lt_sq' (by dsimp only [θ₀, η]; linarith) hθ₀_lt
  have hwNeg_mem : wNeg ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg wNeg), vec2_norm_sq, zero_pow two_ne_zero,
      zero_add, neg_sq, div_pow, div_lt_one (sq_pos_of_pos hb_pos)]
    exact sq_lt_sq' (by dsimp only [θ₀, η]; linarith) hθ₀_lt
  let qPos : EuclideanSpace ℝ (Fin 2) := φ wPos
  let qNeg : EuclideanSpace ℝ (Fin 2) := φ wNeg
  have hqPos' : qPos = vec2 (3 / 2 + wPos 0 / 4) (b * wPos 1) := rfl
  have hqNeg' : qNeg = vec2 (3 / 2 + wNeg 0 / 4) (b * wNeg 1) := rfl
  have hqPos_eq : qPos = vec2 (3 / 2) θ₀ := by
    rw [hqPos']; ext i; revert i; rw [Fin.forall_fin_two]
    exact ⟨by simp [wPos], by simp [wPos, mul_div_cancel₀ _ hb_pos.ne']⟩
  have hqNeg_eq : qNeg = vec2 (3 / 2) (-θ₀) := by
    rw [hqNeg']; ext i; revert i; rw [Fin.forall_fin_two]
    exact ⟨by simp [wNeg], by simp [wNeg, mul_div_cancel₀ _ hb_pos.ne']⟩
  let x : EuclideanSpace ℝ (Fin 2) := polarChart qPos
  let y : EuclideanSpace ℝ (Fin 2) := polarChart qNeg
  have hx_eq : x = vec2 ((3 / 2) * Real.cos θ₀) ((3 / 2) * Real.sin θ₀) := by
    ext i; revert i; rw [Fin.forall_fin_two]; simp [x, polarChart, hqPos_eq]
  have hy_eq : y = vec2 ((3 / 2) * Real.cos (-θ₀)) ((3 / 2) * Real.sin (-θ₀)) := by
    ext i; revert i; rw [Fin.forall_fin_two]; simp [y, polarChart, hqNeg_eq]
  have hxU : x ∈ U := ⟨qPos, ⟨wPos, hwPos_mem, rfl⟩, rfl⟩
  have hyU : y ∈ U := ⟨qNeg, ⟨wNeg, hwNeg_mem, rfl⟩, rfl⟩
  refine ⟨x, hxU, y, hyU, ?_⟩
  have hfx : f x = θ₀ := by
    rw [show f x = Complex.arg (toComplexCLM
      (vec2 ((3 / 2) * Real.cos θ₀) ((3 / 2) * Real.sin θ₀))) by rw [← hx_eq]]
    exact arg_polar_vec (3 / 2) θ₀ (by norm_num) (by dsimp only [θ₀, η]; linarith)
      (by dsimp only [θ₀, η]; linarith)
  have hfy : f y = -θ₀ := by
    rw [show f y = Complex.arg (toComplexCLM
      (vec2 ((3 / 2) * Real.cos (-θ₀)) ((3 / 2) * Real.sin (-θ₀)))) by rw [← hy_eq]]
    exact arg_polar_vec (3 / 2) (-θ₀) (by norm_num) (by dsimp only [θ₀, η]; linarith)
      (by dsimp only [θ₀, η]; linarith)
  have hyx_eq : y - x = vec2 0 (-3 * Real.sin (2 * η)) := by
    rw [hy_eq, hx_eq]
    ext i; revert i; rw [Fin.forall_fin_two]
    exact ⟨by simp [Real.cos_neg],
      by simp [show (θ₀ : ℝ) = Real.pi - 2 * η by rfl]; ring⟩
  have hsin2η_pos : 0 < Real.sin (2 * η) :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp only [η]; norm_num) (by dsimp only [η]; linarith)
  have hyx_norm : ‖y - x‖ = 3 * Real.sin (2 * η) := by
    rw [hyx_eq, ← Real.sqrt_sq (norm_nonneg _), vec2_norm_sq, zero_pow two_ne_zero, zero_add,
      show (-3 * Real.sin (2 * η)) ^ 2 = (3 * Real.sin (2 * η)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hyx_le : ‖y - x‖ ≤ 6 * η := by
    rw [hyx_norm]; linarith [Real.sin_le (by dsimp only [η]; norm_num : 0 ≤ 2 * η)]
  have hdf_bound : |fderiv ℝ f x (y - x)| ≤ 4 * η := by
    have hx_t : x ∈ polarChart.target := hU_tgt hxU
    have hf_eq : f = fun p ↦ Complex.imCLM (Complex.log (toComplexCLM p)) := by
      ext p; simp [f, Complex.log_im]
    have hd : HasFDerivAt f
        (Complex.imCLM.comp (((toComplexCLM x)⁻¹ • (1 : ℂ →L[ℝ] ℂ)).comp toComplexCLM)) x := by
      have hcomp : HasFDerivAt (fun p ↦ Complex.imCLM (Complex.log (toComplexCLM p)))
          (Complex.imCLM.comp (((toComplexCLM x)⁻¹ • (1 : ℂ →L[ℝ] ℂ)).comp toComplexCLM)) x :=
        Complex.imCLM.hasFDerivAt.comp x
          ((Complex.hasStrictFDerivAt_log_real hx_t.2).hasFDerivAt.comp x toComplexCLM.hasFDerivAt)
      rwa [← hf_eq] at hcomp
    rw [hd.fderiv]
    have hval : (Complex.imCLM.comp (((toComplexCLM x)⁻¹ • (1 : ℂ →L[ℝ] ℂ)).comp toComplexCLM))
        (y - x) = ((toComplexCLM x)⁻¹ * toComplexCLM (y - x)).im := by simp
    have hx_norm : ‖toComplexCLM x‖ = 3 / 2 := by
      rw [norm_toComplexCLM, hx_eq]; exact norm_polar_vec (3 / 2) θ₀ (by norm_num)
    rw [hval]
    calc |((toComplexCLM x)⁻¹ * toComplexCLM (y - x)).im|
        ≤ ‖(toComplexCLM x)⁻¹ * toComplexCLM (y - x)‖ := Complex.abs_im_le_norm _
      _ = ‖toComplexCLM x‖⁻¹ * ‖toComplexCLM (y - x)‖ := by rw [norm_mul, norm_inv]
      _ = (2 / 3 : ℝ) * ‖y - x‖ := by rw [hx_norm, norm_toComplexCLM]; norm_num
      _ ≤ (2 / 3 : ℝ) * (6 * η) := mul_le_mul_of_nonneg_left hyx_le (by norm_num)
      _ = 4 * η := by ring
  have hlhs_ge : 2 * Real.pi - 8 * η ≤ ‖f y - f x - fderiv ℝ f x (y - x)‖ := by
    rw [Real.norm_eq_abs, hfy, hfx]
    have htri := abs_sub_abs_le_abs_sub (-θ₀ - θ₀) (fderiv ℝ f x (y - x))
    have habs1 : |-θ₀ - θ₀| = 2 * Real.pi - 4 * η := by
      rw [show -θ₀ - θ₀ = -(2 * Real.pi - 4 * η) by dsimp only [θ₀]; ring, abs_neg,
        abs_of_nonneg (by dsimp only [η]; linarith)]
    rw [habs1] at htri
    linarith [le_abs_self (fderiv ℝ f x (y - x))]
  have hrhs_le : (1 * 16002 / (1 + (1 : ℝ))) * ‖y - x‖ ^ (1 + (1 : ℝ)) ≤ 8001 * (6 * η) ^ 2 := by
    have h2 : (1 + (1 : ℝ)) = 2 := by norm_num
    rw [h2, Real.rpow_two]
    have hp : ‖y - x‖ ^ 2 ≤ (6 * η) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyx_le 2
    calc (1 * 16002 / (2 : ℝ)) * ‖y - x‖ ^ 2
        = 8001 * ‖y - x‖ ^ 2 := by norm_num
      _ ≤ 8001 * (6 * η) ^ 2 := by gcongr
  have hgap : 8001 * (6 * η) ^ 2 < 2 * Real.pi - 8 * η := by dsimp only [η]; linarith
  calc (1 * 16002 / (1 + (1 : ℝ))) * ‖y - x‖ ^ (1 + (1 : ℝ))
      ≤ 8001 * (6 * η) ^ 2 := hrhs_le
    _ < 2 * Real.pi - 8 * η := hgap
    _ ≤ ‖f y - f x - fderiv ℝ f x (y - x)‖ := hlhs_ge

end Counterexample

/-! ### Section 2: Counterexample Without the Domain Regularity Hypothesis -/

section CounterexampleWithoutInteriorEq

private lemma unitRot_norm (p : EuclideanSpace ℝ (Fin 2)) (hp_sq : p 0 ^ 2 + p 1 ^ 2 = 1)
    (w : EuclideanSpace ℝ (Fin 2)) : ‖unitRot p hp_sq w‖ = ‖w‖ := by
  have h := unitRot_norm_sq p hp_sq w
  nlinarith [norm_nonneg (unitRot p hp_sq w), norm_nonneg w]

private noncomputable def innerAnnulusChart :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (2 - 2))) where
  toFun := fun z ↦ (vec2 (z 0 ^ 2 + z 1 ^ 2 - 1) (z 1), 0)
  invFun := fun y ↦ vec2 (Real.sqrt (1 + y.1 0 - y.1 1 ^ 2)) (y.1 1)
  source := {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0 ∧ ‖z‖ < 2}
  target := {y : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (2 - 2)) |
    y.1 1 ^ 2 - y.1 0 < 1 ∧ y.1 0 < 3}
  map_source' := fun z hz ↦ by
    change 0 < z 0 ∧ ‖z‖ < 2 at hz
    have hnorm : z 0 ^ 2 + z 1 ^ 2 = ‖z‖ ^ 2 := by rw [← vec2_norm_sq, vec2_eta]
    have hsq : ‖z‖ ^ 2 < 4 := by nlinarith [norm_nonneg z, hz.2]
    change (vec2 (z 0 ^ 2 + z 1 ^ 2 - 1) (z 1)) 1 ^ 2 -
        (vec2 (z 0 ^ 2 + z 1 ^ 2 - 1) (z 1)) 0 < 1 ∧
      (vec2 (z 0 ^ 2 + z 1 ^ 2 - 1) (z 1)) 0 < 3
    simp only [vec2_zero, vec2_one]
    exact ⟨by linarith [sq_pos_of_pos hz.1], by linarith⟩
  map_target' := fun y hy ↦ by
    change y.1 1 ^ 2 - y.1 0 < 1 ∧ y.1 0 < 3 at hy
    have hpos : 0 < 1 + y.1 0 - y.1 1 ^ 2 := by linarith
    change 0 < (vec2 (Real.sqrt (1 + y.1 0 - y.1 1 ^ 2)) (y.1 1)) 0 ∧
      ‖vec2 (Real.sqrt (1 + y.1 0 - y.1 1 ^ 2)) (y.1 1)‖ < 2
    refine ⟨by rw [vec2_zero]; exact Real.sqrt_pos.mpr hpos, ?_⟩
    have hnsq : ‖vec2 (Real.sqrt (1 + y.1 0 - y.1 1 ^ 2)) (y.1 1)‖ ^ 2 < 4 := by
      rw [vec2_norm_sq, Real.sq_sqrt hpos.le]; linarith
    nlinarith [norm_nonneg (vec2 (Real.sqrt (1 + y.1 0 - y.1 1 ^ 2)) (y.1 1))]
  left_inv' := fun z hz ↦ by
    ext i; revert i; rw [Fin.forall_fin_two]; simp [Real.sqrt_sq hz.1.le]
  right_inv' := fun y hy ↦ by
    change y.1 1 ^ 2 - y.1 0 < 1 ∧ y.1 0 < 3 at hy
    have hnn : 0 ≤ 1 + y.1 0 - y.1 1 ^ 2 := by linarith
    ext i
    · revert i; rw [Fin.forall_fin_two]; exact ⟨by simp [Real.sq_sqrt hnn], by simp⟩
    · exact Fin.elim0 (Fin.cast (Nat.sub_self 2) i)
  open_source :=
    ((isOpen_Ioi (a := (0 : ℝ))).preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      ((isOpen_Iio (a := (2 : ℝ))).preimage continuous_norm)
  open_target :=
    (isOpen_Iio.preimage
      ((((EuclideanSpace.proj 1).comp (ContinuousLinearMap.fst ℝ _ _)).continuous.pow 2).sub
        ((EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)).continuous)).inter
      (isOpen_Iio.preimage
        ((EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)).continuous)
  continuousOn_toFun := Continuous.continuousOn
    (Continuous.prodMk (Continuous.vec2
      ((((EuclideanSpace.proj 0).continuous.pow 2).add
        ((EuclideanSpace.proj 1).continuous.pow 2)).sub continuous_const)
      (EuclideanSpace.proj 1).continuous) continuous_const)
  continuousOn_invFun := ContinuousOn.vec2
    (ContinuousOn.sqrt ((continuous_const.add
      ((EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)).continuous).sub
      (((EuclideanSpace.proj 1).comp
        (ContinuousLinearMap.fst ℝ _ _)).continuous.pow 2)).continuousOn)
    ((EuclideanSpace.proj 1).comp (ContinuousLinearMap.fst ℝ _ _)).continuous.continuousOn

private noncomputable def outerAnnulusChart :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (2 - 2))) where
  toFun := fun z ↦ (vec2 (4 - z 0 ^ 2 - z 1 ^ 2) (z 1), 0)
  invFun := fun y ↦ vec2 (Real.sqrt (4 - y.1 0 - y.1 1 ^ 2)) (y.1 1)
  source := {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0 ∧ 1 < ‖z‖}
  target := {y : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (2 - 2)) |
    y.1 0 + y.1 1 ^ 2 < 4 ∧ y.1 0 < 3}
  map_source' := fun z hz ↦ by
    change 0 < z 0 ∧ 1 < ‖z‖ at hz
    have hnorm : z 0 ^ 2 + z 1 ^ 2 = ‖z‖ ^ 2 := by rw [← vec2_norm_sq, vec2_eta]
    have hsq : 1 < ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, hz.2]
    change (vec2 (4 - z 0 ^ 2 - z 1 ^ 2) (z 1)) 0 +
        (vec2 (4 - z 0 ^ 2 - z 1 ^ 2) (z 1)) 1 ^ 2 < 4 ∧
      (vec2 (4 - z 0 ^ 2 - z 1 ^ 2) (z 1)) 0 < 3
    simp only [vec2_zero, vec2_one]
    exact ⟨by linarith [sq_pos_of_pos hz.1], by linarith⟩
  map_target' := fun y hy ↦ by
    change y.1 0 + y.1 1 ^ 2 < 4 ∧ y.1 0 < 3 at hy
    have hpos : 0 < 4 - y.1 0 - y.1 1 ^ 2 := by linarith
    change 0 < (vec2 (Real.sqrt (4 - y.1 0 - y.1 1 ^ 2)) (y.1 1)) 0 ∧
      1 < ‖vec2 (Real.sqrt (4 - y.1 0 - y.1 1 ^ 2)) (y.1 1)‖
    refine ⟨by rw [vec2_zero]; exact Real.sqrt_pos.mpr hpos, ?_⟩
    have hnsq : 1 < ‖vec2 (Real.sqrt (4 - y.1 0 - y.1 1 ^ 2)) (y.1 1)‖ ^ 2 := by
      rw [vec2_norm_sq, Real.sq_sqrt hpos.le]; linarith
    nlinarith [norm_nonneg (vec2 (Real.sqrt (4 - y.1 0 - y.1 1 ^ 2)) (y.1 1))]
  left_inv' := fun z hz ↦ by
    have hsq : 4 - (4 - z 0 ^ 2 - z 1 ^ 2) - z 1 ^ 2 = z 0 ^ 2 := by ring
    ext i; revert i; rw [Fin.forall_fin_two]; simp [hsq, Real.sqrt_sq hz.1.le]
  right_inv' := fun y hy ↦ by
    change y.1 0 + y.1 1 ^ 2 < 4 ∧ y.1 0 < 3 at hy
    have hnn : 0 ≤ 4 - y.1 0 - y.1 1 ^ 2 := by linarith
    ext i
    · revert i; rw [Fin.forall_fin_two]; exact ⟨by simp [Real.sq_sqrt hnn]; ring, by simp⟩
    · exact Fin.elim0 (Fin.cast (Nat.sub_self 2) i)
  open_source :=
    ((isOpen_Ioi (a := (0 : ℝ))).preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      ((isOpen_Ioi (a := (1 : ℝ))).preimage continuous_norm)
  open_target :=
    (isOpen_Iio.preimage
      (((EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)).continuous.add
        (((EuclideanSpace.proj 1).comp (ContinuousLinearMap.fst ℝ _ _)).continuous.pow 2))).inter
      (isOpen_Iio.preimage
        ((EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)).continuous)
  continuousOn_toFun := Continuous.continuousOn
    (Continuous.prodMk (Continuous.vec2
      ((continuous_const.sub ((EuclideanSpace.proj 0).continuous.pow 2)).sub
        ((EuclideanSpace.proj 1).continuous.pow 2))
      (EuclideanSpace.proj 1).continuous) continuous_const)
  continuousOn_invFun := ContinuousOn.vec2
    (ContinuousOn.sqrt ((continuous_const.sub
      ((EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)).continuous).sub
      (((EuclideanSpace.proj 1).comp
        (ContinuousLinearMap.fst ℝ _ _)).continuous.pow 2)).continuousOn)
    ((EuclideanSpace.proj 1).comp (ContinuousLinearMap.fst ℝ _ _)).continuous.continuousOn

private lemma isC1SubmanifoldWithBoundary_annulus :
    IsC1SubmanifoldWithBoundary 2
      {p : EuclideanSpace ℝ (Fin 2) | 1 ≤ ‖p‖ ∧ ‖p‖ ≤ 2} := by
  rw [isC1SubmanifoldWithBoundary_def]
  refine ⟨le_rfl, fun p hp ↦ ?_⟩
  by_cases h1 : 1 < ‖p‖
  · by_cases h2 : ‖p‖ < 2
    · let W : Set (EuclideanSpace ℝ (Fin 2)) := {z | 1 < ‖z‖ ∧ ‖z‖ < 2}
      have hW_open : IsOpen W :=
        (isOpen_Ioi.preimage continuous_norm).inter (isOpen_Iio.preimage continuous_norm)
      let e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (2 - 2))) :=
        (OpenPartialHomeomorph.ofSet W hW_open).trans
          pairEquiv2.toHomeomorph.toOpenPartialHomeomorph
      refine ⟨e, ⟨⟨h1, h2⟩, mem_univ _⟩,
        pairEquiv2.contDiff.contDiffOn.comp contDiffOn_id (mapsTo_univ _ _),
        pairEquiv2.symm.contDiff.contDiffOn.comp contDiffOn_id (mapsTo_univ _ _),
        Or.inl fun z hz ↦ ?_⟩
      rw [OpenPartialHomeomorph.trans_source] at hz
      have h0 : (e z).2 = 0 := rfl
      simp [hz.1.1.le, hz.1.2.le, h0]
    · have hp2 : ‖p‖ = 2 := le_antisymm hp.2 (not_lt.mp h2)
      let u : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • p
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), hp2]; norm_num
      have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
        have hu1' : ‖vec2 (u 0) (u 1)‖ ^ 2 = 1 ^ 2 := by rw [vec2_eta, hu_norm]
        rw [vec2_norm_sq] at hu1'; linarith
      let rot := unitRot u hu_sq
      let e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (2 - 2))) :=
        rot.toHomeomorph.toOpenPartialHomeomorph.trans outerAnnulusChart
      have hcd1 : ContDiffOn ℝ 1 outerAnnulusChart outerAnnulusChart.source := by
        let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
        let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
        exact (ContDiff.prodMk (ContDiff.vec2
          ((contDiff_const.sub (p0.contDiff.pow 2)).sub (p1.contDiff.pow 2))
          p1.contDiff) contDiff_const).contDiffOn
      have hcd2 : ContDiffOn ℝ 1 outerAnnulusChart.symm outerAnnulusChart.target := by
        let q0 : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (2 - 2))) →L[ℝ] ℝ :=
          (EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)
        let q1 : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (2 - 2))) →L[ℝ] ℝ :=
          (EuclideanSpace.proj 1).comp (ContinuousLinearMap.fst ℝ _ _)
        exact ContDiffOn.vec2
          (((contDiff_const.sub q0.contDiff).sub (q1.contDiff.pow 2)).contDiffOn.sqrt
            fun y hy ↦ by
              have hy' : q0 y + q1 y ^ 2 < 4 := hy.1
              have hpos : 0 < 4 - q0 y - q1 y ^ 2 := by linarith
              exact hpos.ne')
          q1.contDiff.contDiffOn
      have hrot_eq : ∀ z, rot z = vec2 (u 0 * z 0 + u 1 * z 1) (-(u 1) * z 0 + u 0 * z 1) :=
        fun _ ↦ rfl
      have hp_eq : p = (2 : ℝ) • u := by simp [u]
      have hp_pos_rot : 0 < (rot p) 0 := by
        rw [hrot_eq p, vec2_zero, hp_eq]
        change 0 < u 0 * (2 * u 0) + u 1 * (2 * u 1)
        linarith
      have hp_norm_rot : 1 < ‖rot p‖ := by rw [unitRot_norm u hu_sq p, hp2]; norm_num
      have hcd2_comp : ContDiffOn ℝ 1 (fun w ↦ rot.symm (outerAnnulusChart.symm w)) e.target :=
        rot.symm.contDiff.contDiffOn.comp
          (hcd2.mono fun z hz ↦ by rw [OpenPartialHomeomorph.trans_target] at hz; exact hz.1)
          (mapsTo_univ _ _)
      refine ⟨e, ⟨mem_univ _, hp_pos_rot, hp_norm_rot⟩,
        hcd1.comp rot.contDiff.contDiffOn (fun _ hz ↦ hz.2),
        hcd2_comp.congr (fun _ _ ↦ rfl),
        Or.inr ⟨0, ?_, fun z hz ↦ ?_⟩⟩
      · have he_p : (e p).1 = vec2 (4 - (rot p) 0 ^ 2 - (rot p) 1 ^ 2) ((rot p) 1) := rfl
        have hnsq : (rot p) 0 ^ 2 + (rot p) 1 ^ 2 = 4 := by
          rw [← vec2_norm_sq, vec2_eta, unitRot_norm_sq u hu_sq p, hp2]; norm_num
        rw [he_p, vec2_zero]; linarith
      · have he_z1 : (e z).1 = vec2 (4 - (rot z) 0 ^ 2 - (rot z) 1 ^ 2) ((rot z) 1) := rfl
        have he_z2 : (e z).2 = 0 := rfl
        have hz1 : 1 < ‖z‖ := by
          rw [← unitRot_norm u hu_sq z]; exact hz.2.2
        have hnsq : (rot z) 0 ^ 2 + (rot z) 1 ^ 2 = ‖z‖ ^ 2 := by
          rw [← vec2_norm_sq, vec2_eta, unitRot_norm_sq u hu_sq z]
        rw [he_z1, he_z2, vec2_zero]
        simp only [mem_ofPred_eq, true_and, sub_nonneg]
        constructor
        · intro h; nlinarith [h.2, norm_nonneg z]
        · intro h; exact ⟨hz1.le, by nlinarith [norm_nonneg z]⟩
  · have hp1 : ‖p‖ = 1 := le_antisymm (not_lt.mp h1) hp.1
    have hp_sq : p 0 ^ 2 + p 1 ^ 2 = 1 := by
      have hp1' : ‖vec2 (p 0) (p 1)‖ ^ 2 = 1 ^ 2 := by rw [vec2_eta, hp1]
      rw [vec2_norm_sq] at hp1'; linarith
    let rot := unitRot p hp_sq
    let e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (2 - 2))) :=
      rot.toHomeomorph.toOpenPartialHomeomorph.trans innerAnnulusChart
    have hcd1 : ContDiffOn ℝ 1 innerAnnulusChart innerAnnulusChart.source := by
      let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
      let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
      exact (ContDiff.prodMk (ContDiff.vec2
        (((p0.contDiff.pow 2).add (p1.contDiff.pow 2)).sub contDiff_const)
        p1.contDiff) contDiff_const).contDiffOn
    have hcd2 : ContDiffOn ℝ 1 innerAnnulusChart.symm innerAnnulusChart.target := by
      let q0 : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (2 - 2))) →L[ℝ] ℝ :=
        (EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)
      let q1 : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin (2 - 2))) →L[ℝ] ℝ :=
        (EuclideanSpace.proj 1).comp (ContinuousLinearMap.fst ℝ _ _)
      exact ContDiffOn.vec2
        (((contDiff_const.add q0.contDiff).sub (q1.contDiff.pow 2)).contDiffOn.sqrt
          fun y hy ↦ by
            have hy' : q1 y ^ 2 - q0 y < 1 := hy.1
            have hpos : 0 < 1 + q0 y - q1 y ^ 2 := by linarith
            exact hpos.ne')
        q1.contDiff.contDiffOn
    have hrot_eq : ∀ z, rot z = vec2 (p 0 * z 0 + p 1 * z 1) (-(p 1) * z 0 + p 0 * z 1) :=
      fun _ ↦ rfl
    have hp_pos_rot : 0 < (rot p) 0 := by rw [hrot_eq p, vec2_zero]; linarith
    have hp_norm_rot : ‖rot p‖ < 2 := by rw [unitRot_norm p hp_sq p, hp1]; norm_num
    have hcd2_comp : ContDiffOn ℝ 1 (fun w ↦ rot.symm (innerAnnulusChart.symm w)) e.target :=
      rot.symm.contDiff.contDiffOn.comp
        (hcd2.mono fun z hz ↦ by rw [OpenPartialHomeomorph.trans_target] at hz; exact hz.1)
        (mapsTo_univ _ _)
    refine ⟨e, ⟨mem_univ _, hp_pos_rot, hp_norm_rot⟩,
      hcd1.comp rot.contDiff.contDiffOn (fun _ hz ↦ hz.2),
      hcd2_comp.congr (fun _ _ ↦ rfl),
      Or.inr ⟨0, ?_, fun z hz ↦ ?_⟩⟩
    · have he_p : (e p).1 = vec2 ((rot p) 0 ^ 2 + (rot p) 1 ^ 2 - 1) ((rot p) 1) := rfl
      have hnsq : (rot p) 0 ^ 2 + (rot p) 1 ^ 2 = 1 := by
        rw [← vec2_norm_sq, vec2_eta, unitRot_norm_sq p hp_sq p, hp1]; norm_num
      rw [he_p, vec2_zero]; linarith
    · have he_z1 : (e z).1 = vec2 ((rot z) 0 ^ 2 + (rot z) 1 ^ 2 - 1) ((rot z) 1) := rfl
      have he_z2 : (e z).2 = 0 := rfl
      have hz2 : ‖z‖ < 2 := by
        rw [← unitRot_norm p hp_sq z]; exact hz.2.2
      have hnsq : (rot z) 0 ^ 2 + (rot z) 1 ^ 2 = ‖z‖ ^ 2 := by
        rw [← vec2_norm_sq, vec2_eta, unitRot_norm_sq p hp_sq z]
      rw [he_z1, he_z2, vec2_zero]
      simp only [mem_ofPred_eq, true_and, sub_nonneg]
      constructor
      · intro h; nlinarith [h.1, norm_nonneg z]
      · intro h; exact ⟨by nlinarith [norm_nonneg z], hz2.le⟩

private lemma isConnected_polarChart_target : IsConnected polarChart.target := by
  have hconv : Convex ℝ polarChart.source := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    change (a • q₁ + b • q₂) 0 ∈ Ioo (1 : ℝ) 2 ∧
      (a • q₁ + b • q₂) 1 ∈ Ioo (-Real.pi) Real.pi
    have h0 : (a • q₁ + b • q₂) 0 = a * q₁ 0 + b * q₂ 0 := rfl
    have h1 : (a • q₁ + b • q₂) 1 = a * q₁ 1 + b * q₂ 1 := rfl
    rw [h0, h1]
    exact ⟨convex_Ioo (1 : ℝ) 2 hq₁.1 hq₂.1 ha hb hab,
      convex_Ioo (-Real.pi) Real.pi hq₁.2 hq₂.2 ha hb hab⟩
  have hne : polarChart.source.Nonempty := by
    refine ⟨vec2 (3 / 2) 0, ?_⟩
    change (vec2 (3 / 2) 0) 0 ∈ Ioo (1 : ℝ) 2 ∧ (vec2 (3 / 2) 0) 1 ∈ Ioo (-Real.pi) Real.pi
    simp only [vec2_zero, vec2_one, mem_Ioo]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [Real.pi_pos], Real.pi_pos⟩⟩
  rw [← polarChart.image_source_eq_target]
  exact (hconv.isConnected hne).image polarChart polarChart.continuousOn

private lemma closure_polarChart_target :
    closure polarChart.target = {p : EuclideanSpace ℝ (Fin 2) | 1 ≤ ‖p‖ ∧ ‖p‖ ≤ 2} := by
  refine le_antisymm ?_ ?_
  · have hclosed : IsClosed {p : EuclideanSpace ℝ (Fin 2) | 1 ≤ ‖p‖ ∧ ‖p‖ ≤ 2} :=
      (isClosed_Icc (a := (1 : ℝ)) (b := 2)).preimage continuous_norm
    exact hclosed.closure_subset_iff.mpr fun p hp ↦ ⟨hp.1.1.le, hp.1.2.le⟩
  · intro p hp
    set r : ℝ := ‖p‖
    set θ : ℝ := Complex.arg (toComplexCLM p)
    let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    let rSeq : ℕ → ℝ := fun k ↦ (1 - t k) * r + t k * (3 / 2)
    let θSeq : ℕ → ℝ := fun k ↦ (1 - t k) * θ
    let qSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ vec2 (rSeq k) (θSeq k)
    have hq_mem : ∀ k : ℕ, qSeq k ∈ polarChart.source := fun k ↦ by
      have ht_pos : 0 < t k := by dsimp only [t]; positivity
      have ht_lt : t k < 1 := by
        dsimp only [t]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hθ1 : -Real.pi < θ := Complex.neg_pi_lt_arg _
      have hθ2 : θ ≤ Real.pi := Complex.arg_le_pi _
      have hpi : 0 < Real.pi := Real.pi_pos
      change (qSeq k) 0 ∈ Ioo (1 : ℝ) 2 ∧ (qSeq k) 1 ∈ Ioo (-Real.pi) Real.pi
      simp only [qSeq, vec2_zero, vec2_one, mem_Ioo, rSeq, θSeq]
      exact ⟨⟨by nlinarith [hp.1], by nlinarith [hp.2]⟩,
        ⟨by nlinarith, by nlinarith⟩⟩
    have ht_tend : Tendsto t atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hr_tend : Tendsto rSeq atTop (𝓝 r) := by
      have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_tend).mul_const r).add
        (ht_tend.mul_const (3 / 2 : ℝ))
      simpa [rSeq] using h
    have hθ_tend : Tendsto θSeq atTop (𝓝 θ) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_tend).mul_const θ
      simpa [θSeq] using h
    have hp_eq : vec2 (r * Real.cos θ) (r * Real.sin θ) = p := by
      have hre := Complex.norm_mul_cos_arg (toComplexCLM p)
      have him := Complex.norm_mul_sin_arg (toComplexCLM p)
      rw [norm_toComplexCLM] at hre him
      have hre' : r * Real.cos θ = p 0 := by simpa [r, θ, toComplexCLM_apply] using hre
      have him' : r * Real.sin θ = p 1 := by simpa [r, θ, toComplexCLM_apply] using him
      rw [hre', him', vec2_eta]
    have h_tend : Tendsto (fun k ↦ polarChart (qSeq k)) atTop (𝓝 p) := by
      have h0 : Tendsto (fun k ↦ rSeq k * Real.cos (θSeq k)) atTop (𝓝 (r * Real.cos θ)) :=
        hr_tend.mul (Real.continuous_cos.continuousAt.tendsto.comp hθ_tend)
      have h1 : Tendsto (fun k ↦ rSeq k * Real.sin (θSeq k)) atTop (𝓝 (r * Real.sin θ)) :=
        hr_tend.mul (Real.continuous_sin.continuousAt.tendsto.comp hθ_tend)
      have hv := ((h0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
        (h1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))))
      have hfun : (fun k ↦ polarChart (qSeq k)) =
          fun k ↦ (rSeq k * Real.cos (θSeq k)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            (rSeq k * Real.sin (θSeq k)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        ext k i; revert i; rw [Fin.forall_fin_two]; simp [polarChart, qSeq, vec2]
      rw [hfun, ← hp_eq]
      exact hv
    exact mem_closure_of_tendsto h_tend
      (Filter.Eventually.of_forall fun k ↦ polarChart.map_source (hq_mem k))

/-- Counterexample showing that without the domain regularity hypothesis
$U = \mathrm{interior}(\overline{U})$, even the sharpened $\lambda_M^{1+\alpha}$ Taylor bound
`(C * lamM ^ (1 + α) / (1 + α)) * ‖y - x‖ ^ (1 + α)` fails on a connected open set
$U \subseteq \mathbb{E}^2$ whose closure is a compact connected $C^1$ submanifold with boundary,
witnessed on the zero-width slit annulus with $\alpha = 1$ and
$f(x, y) = \mathrm{Complex.arg}(x + i y)$. -/
theorem counterexample_lem_carac_c1alpha_2_without_interior_eq :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (C lamM : ℝ),
      IsOpen U ∧ IsConnected U ∧
      IsCompact (closure U) ∧ IsConnected (closure U) ∧
      IsC1SubmanifoldWithBoundary 2 (closure U) ∧
      ContDiffOn ℝ 1 f U ∧
      0 < C ∧
      (∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * ‖x - y‖ ^ (1 : ℝ)) ∧
      0 < lamM ∧
      (∀ x ∈ closure U, ∀ y ∈ closure U,
        geodesicDist (closure U) x y ≤ ENNReal.ofReal (lamM * ‖x - y‖)) ∧
      ∃ x ∈ U, ∃ y ∈ U,
        (C * lamM ^ (1 + (1 : ℝ)) / (1 + (1 : ℝ))) * ‖y - x‖ ^ (1 + (1 : ℝ)) <
          ‖f y - f x - fderiv ℝ f x (y - x)‖ := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := polarChart.target
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ Complex.arg (toComplexCLM p)
  have hU_open : IsOpen U := polarChart.open_target
  have hU_conn : IsConnected U := isConnected_polarChart_target
  have hM_eq : closure U = {p : EuclideanSpace ℝ (Fin 2) | 1 ≤ ‖p‖ ∧ ‖p‖ ≤ 2} :=
    closure_polarChart_target
  have hM_comp : IsCompact (closure U) := by
    rw [hM_eq]
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset
      ((isClosed_Icc (a := (1 : ℝ)) (b := 2)).preimage continuous_norm) ?_
    intro p hp; exact mem_closedBall_zero_iff.mpr hp.2
  have hM_conn : IsConnected (closure U) := hU_conn.closure
  have hM_sub : IsC1SubmanifoldWithBoundary 2 (closure U) :=
    hM_eq ▸ isC1SubmanifoldWithBoundary_annulus
  obtain ⟨hf_cd, hf_lip⟩ := arg_fderiv_lipschitz (Subset.rfl : U ⊆ polarChart.target)
  obtain ⟨lamM, hlam_pos, hlam⟩ := lem_distance_geodesique_norme_rn hM_sub hM_comp hM_conn
  refine ⟨U, f, 1, lamM, hU_open, hU_conn, hM_comp, hM_conn, hM_sub,
    hf_cd, one_pos, hf_lip, hlam_pos, hlam, ?_⟩
  set η : ℝ := min (1 / 100) (1 / (10 * (lamM + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le1 : η ≤ 1 / 100 := min_le_left _ _
  have hη_le2 : η ≤ 1 / (10 * (lamM + 1)) := min_le_right _ _
  have hlamη : lamM * η ≤ 1 / 10 := by
    calc lamM * η ≤ lamM * (1 / (10 * (lamM + 1))) :=
          mul_le_mul_of_nonneg_left hη_le2 hlam_pos.le
      _ = lamM / (10 * (lamM + 1)) := by ring
      _ ≤ 1 / 10 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  set θ₀ : ℝ := Real.pi - η
  let qPos : EuclideanSpace ℝ (Fin 2) := vec2 (3 / 2) θ₀
  let qNeg : EuclideanSpace ℝ (Fin 2) := vec2 (3 / 2) (-θ₀)
  have hqPos_src : qPos ∈ polarChart.source := by
    change (vec2 (3 / 2) θ₀) 0 ∈ Ioo (1 : ℝ) 2 ∧ (vec2 (3 / 2) θ₀) 1 ∈ Ioo (-Real.pi) Real.pi
    simp only [vec2_zero, vec2_one, mem_Ioo]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by dsimp only [θ₀]; linarith, by dsimp only [θ₀]; linarith⟩⟩
  have hqNeg_src : qNeg ∈ polarChart.source := by
    change (vec2 (3 / 2) (-θ₀)) 0 ∈ Ioo (1 : ℝ) 2 ∧
      (vec2 (3 / 2) (-θ₀)) 1 ∈ Ioo (-Real.pi) Real.pi
    simp only [vec2_zero, vec2_one, mem_Ioo]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by dsimp only [θ₀]; linarith, by dsimp only [θ₀]; linarith⟩⟩
  let x : EuclideanSpace ℝ (Fin 2) := polarChart qPos
  let y : EuclideanSpace ℝ (Fin 2) := polarChart qNeg
  have hx_eq : x = vec2 ((3 / 2) * Real.cos θ₀) ((3 / 2) * Real.sin θ₀) := by
    ext i; revert i; rw [Fin.forall_fin_two]; simp [x, polarChart, qPos]
  have hy_eq : y = vec2 ((3 / 2) * Real.cos (-θ₀)) ((3 / 2) * Real.sin (-θ₀)) := by
    ext i; revert i; rw [Fin.forall_fin_two]; simp [y, polarChart, qNeg]
  have hxU : x ∈ U := polarChart.map_source hqPos_src
  have hyU : y ∈ U := polarChart.map_source hqNeg_src
  refine ⟨x, hxU, y, hyU, ?_⟩
  have hfx : f x = θ₀ := by
    rw [show f x = Complex.arg (toComplexCLM
      (vec2 ((3 / 2) * Real.cos θ₀) ((3 / 2) * Real.sin θ₀))) by rw [← hx_eq]]
    exact arg_polar_vec (3 / 2) θ₀ (by norm_num) (by dsimp only [θ₀]; linarith)
      (by dsimp only [θ₀]; linarith)
  have hfy : f y = -θ₀ := by
    rw [show f y = Complex.arg (toComplexCLM
      (vec2 ((3 / 2) * Real.cos (-θ₀)) ((3 / 2) * Real.sin (-θ₀)))) by rw [← hy_eq]]
    exact arg_polar_vec (3 / 2) (-θ₀) (by norm_num) (by dsimp only [θ₀]; linarith)
      (by dsimp only [θ₀]; linarith)
  have hyx_eq : y - x = vec2 0 (-3 * Real.sin η) := by
    rw [hy_eq, hx_eq]
    ext i; revert i; rw [Fin.forall_fin_two]
    exact ⟨by simp [Real.cos_neg],
      by simp [show (θ₀ : ℝ) = Real.pi - η by rfl]; ring⟩
  have hsinη_pos : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη_pos (by linarith)
  have hyx_norm : ‖y - x‖ = 3 * Real.sin η := by
    rw [hyx_eq, ← Real.sqrt_sq (norm_nonneg _), vec2_norm_sq, zero_pow two_ne_zero, zero_add,
      show (-3 * Real.sin η) ^ 2 = (3 * Real.sin η) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hyx_le : ‖y - x‖ ≤ 3 * η := by
    rw [hyx_norm]; linarith [Real.sin_le hη_pos.le]
  have hdf_bound : |fderiv ℝ f x (y - x)| ≤ 2 * η := by
    have hf_eq : f = fun p ↦ Complex.imCLM (Complex.log (toComplexCLM p)) := by
      ext p; simp [f, Complex.log_im]
    have hd : HasFDerivAt f
        (Complex.imCLM.comp (((toComplexCLM x)⁻¹ • (1 : ℂ →L[ℝ] ℂ)).comp toComplexCLM)) x := by
      have hcomp : HasFDerivAt (fun p ↦ Complex.imCLM (Complex.log (toComplexCLM p)))
          (Complex.imCLM.comp (((toComplexCLM x)⁻¹ • (1 : ℂ →L[ℝ] ℂ)).comp toComplexCLM)) x :=
        Complex.imCLM.hasFDerivAt.comp x
          ((Complex.hasStrictFDerivAt_log_real hxU.2).hasFDerivAt.comp x toComplexCLM.hasFDerivAt)
      rwa [← hf_eq] at hcomp
    rw [hd.fderiv]
    have hval : (Complex.imCLM.comp (((toComplexCLM x)⁻¹ • (1 : ℂ →L[ℝ] ℂ)).comp toComplexCLM))
        (y - x) = ((toComplexCLM x)⁻¹ * toComplexCLM (y - x)).im := by simp
    have hx_norm : ‖toComplexCLM x‖ = 3 / 2 := by
      rw [norm_toComplexCLM, hx_eq]; exact norm_polar_vec (3 / 2) θ₀ (by norm_num)
    rw [hval]
    calc |((toComplexCLM x)⁻¹ * toComplexCLM (y - x)).im|
        ≤ ‖(toComplexCLM x)⁻¹ * toComplexCLM (y - x)‖ := Complex.abs_im_le_norm _
      _ = ‖toComplexCLM x‖⁻¹ * ‖toComplexCLM (y - x)‖ := by rw [norm_mul, norm_inv]
      _ = (2 / 3 : ℝ) * ‖y - x‖ := by rw [hx_norm, norm_toComplexCLM]; norm_num
      _ ≤ (2 / 3 : ℝ) * (3 * η) := mul_le_mul_of_nonneg_left hyx_le (by norm_num)
      _ = 2 * η := by ring
  have hlhs_ge : 2 * Real.pi - 4 * η ≤ ‖f y - f x - fderiv ℝ f x (y - x)‖ := by
    rw [Real.norm_eq_abs, hfy, hfx]
    have htri := abs_sub_abs_le_abs_sub (-θ₀ - θ₀) (fderiv ℝ f x (y - x))
    have habs1 : |-θ₀ - θ₀| = 2 * Real.pi - 2 * η := by
      rw [show -θ₀ - θ₀ = -(2 * Real.pi - 2 * η) by dsimp only [θ₀]; ring, abs_neg,
        abs_of_nonneg (by linarith)]
    rw [habs1] at htri
    linarith [le_abs_self (fderiv ℝ f x (y - x))]
  have hrhs_le : (1 * lamM ^ (1 + (1 : ℝ)) / (1 + (1 : ℝ))) * ‖y - x‖ ^ (1 + (1 : ℝ)) ≤
      9 / 200 := by
    have h2 : (1 + (1 : ℝ)) = 2 := by norm_num
    rw [h2, Real.rpow_two, Real.rpow_two]
    have hp : ‖y - x‖ ^ 2 ≤ (3 * η) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyx_le 2
    have hlm2 : (lamM * η) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hlam_pos.le hη_pos.le) hlamη 2
    calc (1 * lamM ^ 2 / (2 : ℝ)) * ‖y - x‖ ^ 2
        ≤ (1 * lamM ^ 2 / (2 : ℝ)) * (3 * η) ^ 2 := by gcongr
      _ = (9 / 2 : ℝ) * (lamM * η) ^ 2 := by ring
      _ ≤ (9 / 2 : ℝ) * (1 / 10 : ℝ) ^ 2 := by gcongr
      _ = 9 / 200 := by norm_num
  have hgap : (9 / 200 : ℝ) < 2 * Real.pi - 4 * η := by linarith
  exact hrhs_le.trans_lt (hgap.trans_le hlhs_ge)

end CounterexampleWithoutInteriorEq

end Papers.arxiv_2602_12999
