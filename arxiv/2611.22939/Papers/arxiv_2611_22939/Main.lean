module

/- Source paper attribution (adapted work): M. Hamamdjiev, N. Zlateva,
   "Hadamard inverse mapping theorem for certain continuously Gateaux differentiable mappings",
   arXiv:2611.22939 (v1), https://arxiv.org/abs/2611.22939.
   Copyright © 2026 M. Hamamdjiev, N. Zlateva.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/ (legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranty (CC BY 4.0 Section 5 disclaimer of warranties).
   This Lean 4 formalization is an AI-generated adapted work derived from the source preprint;
   attribution does not imply endorsement by the authors or licensor. -/

public import Papers.arxiv_2611_22939.ContGateaux
public import Papers.arxiv_2611_22939.Counterexample

import Papers.arxiv_2611_22939.RightInverse
import Papers.arxiv_2611_22939.LocalInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Global Hadamard Inverse Mapping Theorem for `C^1_G` Mappings

This module formalizes Section 5 (`\label{sec:Main}`, `\label{thm:Main}`) of
M. Hamamdjiev and N. Zlateva, *Hadamard inverse mapping theorem for certain continuously Gâteaux
differentiable mappings* (`arXiv:2611.22939v1`).

We prove the global Hadamard–Lévy inverse mapping theorem `IsContGateauxDiff.hadamard_inverse`:
if `f : X → Y` is a globally `C^1_G` mapping between real Banach spaces whose Gâteaux derivatives
are invertible everywhere with uniformly bounded inverses `‖[f'(x)]⁻¹‖ ≤ M` and satisfy the local
oscillation bound `limsup_{x' → x} ‖f'(x') - f'(x)‖ < ‖[f'(x)]⁻¹‖⁻¹`, then `f` admits a global
`C^1_G` inverse `g : Y → X` that is globally `M`-Lipschitz. We also construct a non-affine
infinite-dimensional witness `hadamardWitness` on `HilbertSeq` (`\ell^2(\mathbb{N}, \mathbb{R})`)
satisfying every hypothesis of the main theorem.

## Main declarations

* `IsContGateauxDiff.hadamard_inverse`: the global Hadamard–Lévy inverse mapping theorem for
  `C^1_G` mappings between real Banach spaces (`\label{thm:Main}`).
* `hadamardWitness`, `hadamardWitness_def`, `hadamardWitnessDeriv`: a non-affine `C^1_G` mapping
  on `HilbertSeq` and its Fréchet/Gâteaux derivative.
* `isContGateauxDiff_hadamardWitness`, `hadamardWitness_hinv`,
  `gateauxDeriv_hadamardWitness_nonaffine`, `hadamard_inverse_hilbertSeq_witness`: verification of
  all hypotheses and instantiation of `IsContGateauxDiff.hadamard_inverse` on `HilbertSeq`.

## Source correspondence

* `main_NNNMC.tex` (`arXiv:2611.22939v1`, Section 5
  `\label{sec:Main}`):
  - `\label{thm:Main}` (`IsContGateauxDiff.hadamard_inverse`)
-/

@[expose] public section

open Filter Metric Set
open scoped Topology ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2611_22939

section MainTheorem

private lemma isContGateauxDiffOn_congr
    {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [ContinuousAdd X] [ContinuousSMul ℝ X]
    {Y : Type*} [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]
    {f g : X → Y} {U : Set X} (hf : IsContGateauxDiffOn f U) (hfg : EqOn g f U) :
    IsContGateauxDiffOn g U := by
  rcases hf with ⟨hU, hfcont, d, hder, hdcont⟩
  refine ⟨hU, hfcont.congr hfg, d, fun x hx h ↦ ?_, hdcont⟩
  rw [hasRightDirectionalDerivAt_iff]
  have hev : (fun t : ℝ ↦ t⁻¹ • (f (x + t • h) - f x)) =ᶠ[𝓝[>] 0]
      (fun t : ℝ ↦ t⁻¹ • (g (x + t • h) - g x)) := by
    have hcont_t : ContinuousAt (fun t : ℝ ↦ x + t • h) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • h ∈ U :=
      (hcont_t.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (by simpa using hU.mem_nhds hx)
    filter_upwards [hmem] with t ht
    rw [hfg ht, hfg hx]
  exact (hder x hx h).congr' hev

private lemma hasGateauxDerivAt_sub_left
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {f' : X →L[ℝ] Y} {a x : X}
    (hf : HasGateauxDerivAt f f' (a - x)) :
    HasGateauxDerivAt (fun z ↦ f a - f (a - z)) f' x := by
  intro h
  have h1 : HasDerivAt (fun t : ℝ ↦ f ((a - x) + t • (-h))) (f' (-h)) 0 := hf (-h)
  have h2 : HasDerivAt (fun t : ℝ ↦ f a - f ((a - x) + t • (-h))) (0 - f' (-h)) 0 :=
    (hasDerivAt_const (0 : ℝ) (f a)).sub h1
  have hderiv : 0 - f' (-h) = f' h := by rw [zero_sub, map_neg, neg_neg]
  rw [hderiv] at h2
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  have heq : (a - x) + t • (-h) = a - (x + t • h) := by
    rw [smul_neg]
    abel
  dsimp only
  rw [heq]

private lemma hadamard_inverse_injective
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : X → Y} (hf : IsContGateauxDiff f) {M : ℝ}
    (hinv : ∀ x : X, ∃ e : X ≃L[ℝ] Y,
      (e : X →L[ℝ] Y) = gateauxDeriv ℝ f x ∧
      ‖(e.symm : Y →L[ℝ] X)‖ ≤ M ∧
      Filter.limsup
        (fun x' ↦ (‖gateauxDeriv ℝ f x' - (e : X →L[ℝ] Y)‖₊ : ℝ≥0∞)) (𝓝 x) <
        (‖(e.symm : Y →L[ℝ] X)‖₊ : ℝ≥0∞)⁻¹) :
    Function.Injective f := by
  intro a b hab
  let ftilde : X → Y := fun x ↦ f a - f (a - x)
  have hftilde : IsContGateauxDiff ftilde := by
    have hsub : IsContGateauxDiff (fun x ↦ f (a - x)) := hf.comp_sub_left a
    have hneg := (isContGateauxDiff_iff.mp hsub).neg
    have hadd := hneg.const_add (f a)
    simpa [ftilde, sub_eq_add_neg, isContGateauxDiff_iff] using hadd
  have hftilde_deriv : ∀ x : X, gateauxDeriv ℝ ftilde x = gateauxDeriv ℝ f (a - x) := fun x ↦
    (hasGateauxDerivAt_sub_left ((isContGateauxDiff_iff.mp hf).hasGateauxDerivAt
      (mem_univ (a - x)))).gateauxDeriv
  have hinv_tilde : ∀ x : X, ∃ e : X ≃L[ℝ] Y,
      (e : X →L[ℝ] Y) = gateauxDeriv ℝ ftilde x ∧
      ‖(e.symm : Y →L[ℝ] X)‖ ≤ M ∧
      Filter.limsup
        (fun x' ↦ (‖gateauxDeriv ℝ ftilde x' - (e : X →L[ℝ] Y)‖₊ : ℝ≥0∞)) (𝓝 x) <
        (‖(e.symm : Y →L[ℝ] X)‖₊ : ℝ≥0∞)⁻¹ := by
    intro x
    obtain ⟨e, he, hM, hloc⟩ := hinv (a - x)
    refine ⟨e, ?_, hM, ?_⟩
    · rw [hftilde_deriv x, he]
    · have hfun : (fun x' ↦ (‖gateauxDeriv ℝ ftilde x' - (e : X →L[ℝ] Y)‖₊ : ℝ≥0∞)) =
          (fun y ↦ (‖gateauxDeriv ℝ f y - (e : X →L[ℝ] Y)‖₊ : ℝ≥0∞)) ∘
            (Homeomorph.subLeft a) := by
        ext x'
        simp [hftilde_deriv x']
      rw [hfun]
      change Filter.limsup
          (fun y ↦ (‖gateauxDeriv ℝ f y - (e : X →L[ℝ] Y)‖₊ : ℝ≥0∞))
          (Filter.map (Homeomorph.subLeft a) (𝓝 x)) <
        (‖(e.symm : Y →L[ℝ] X)‖₊ : ℝ≥0∞)⁻¹
      rw [(Homeomorph.subLeft a).map_nhds_eq x]
      exact hloc
  have hinv_tilde' : ∀ x : X, ∃ e : X ≃L[ℝ] Y,
      (e : X →L[ℝ] Y) = gateauxDeriv ℝ ftilde x ∧ ‖(e.symm : Y →L[ℝ] X)‖ ≤ M := fun x ↦
    let ⟨e, he, hM, _⟩ := hinv_tilde x
    ⟨e, he, hM⟩
  let c : X := a - b
  have hftilde_0 : ftilde 0 = 0 := by simp [ftilde]
  have hftilde_c : ftilde c = 0 := by simp [ftilde, c, hab]
  let K : Set Y := (fun t : ℝ ↦ ftilde (t • c)) '' Icc (0 : ℝ) 1
  have hKne : K.Nonempty := ⟨0, 0, left_mem_Icc.mpr zero_le_one, by simp [hftilde_0]⟩
  have hKcomp : IsCompact K :=
    isCompact_Icc.image (hftilde.continuous.comp (continuous_id.smul continuous_const))
  obtain ⟨g₀, hg₀_inv, hg₀_zero⟩ :=
    hftilde.exists_continuous_rightInverse_on_compact hinv_tilde' hKne hKcomp
  have h0K : (0 : Y) ∈ K := ⟨0, left_mem_Icc.mpr zero_le_one, by simp [hftilde_0]⟩
  have hg₀_0 : g₀ 0 = 0 := hg₀_zero h0K hftilde_0
  let I : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | g₀ (ftilde (t • c)) = t • c}
  have h0I : (0 : ℝ) ∈ I := ⟨left_mem_Icc.mpr zero_le_one, by simp [hftilde_0, hg₀_0]⟩
  have hI_closed : IsClosed I :=
    isClosed_Icc.inter (isClosed_eq
      (g₀.continuous.comp (hftilde.continuous.comp (continuous_id.smul continuous_const)))
      (continuous_id.smul continuous_const))
  have hI_comp : IsCompact I := isCompact_Icc.of_isClosed_subset hI_closed (fun _ ht ↦ ht.1)
  obtain ⟨tbar, htbar_mem, htbar_max⟩ := hI_comp.exists_isMaxOn ⟨0, h0I⟩ continuousOn_id
  have htbar_eq_one : tbar = 1 := by
    by_contra hne
    have htbar_lt : tbar < 1 := lt_of_le_of_ne htbar_mem.1.2 hne
    obtain ⟨e, he, _, hloc⟩ := hinv_tilde (tbar • c)
    obtain ⟨U, V, _, hU_open, hxU, hV_open, hfxV, _, hInj, _, _, _, _, _, _⟩ :=
      local_inverse_of_gateauxDeriv hftilde.continuous
        (fun z ↦ (isContGateauxDiff_iff.mp hftilde).gateauxDifferentiableAt (mem_univ z))
        he hloc
    have hcont_line : Continuous (fun t : ℝ ↦ t • c) := continuous_id.smul continuous_const
    have hcont_gf : Continuous (fun t : ℝ ↦ g₀ (ftilde (t • c))) :=
      g₀.continuous.comp (hftilde.continuous.comp hcont_line)
    have hcont_f : Continuous (fun t : ℝ ↦ ftilde (t • c)) := hftilde.continuous.comp hcont_line
    have h1_nhds : (fun t : ℝ ↦ t • c) ⁻¹' U ∈ 𝓝 tbar :=
      hcont_line.continuousAt.preimage_mem_nhds (hU_open.mem_nhds hxU)
    have h2_nhds : (fun t : ℝ ↦ g₀ (ftilde (t • c))) ⁻¹' U ∈ 𝓝 tbar := by
      refine hcont_gf.continuousAt.preimage_mem_nhds ?_
      rw [htbar_mem.2]
      exact hU_open.mem_nhds hxU
    have h3_nhds : (fun t : ℝ ↦ ftilde (t • c)) ⁻¹' V ∈ 𝓝 tbar :=
      hcont_f.continuousAt.preimage_mem_nhds (hV_open.mem_nhds hfxV)
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.mem_nhds_iff.mp (inter_mem h1_nhds (inter_mem h2_nhds h3_nhds))
    let t : ℝ := min 1 (tbar + δ / 2)
    have ht_gt : tbar < t := lt_min htbar_lt (by linarith)
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 :=
      ⟨htbar_mem.1.1.trans ht_gt.le, min_le_left _ _⟩
    have ht_ball : t ∈ ball tbar δ := by
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_gt.le)]
      linarith [min_le_right (1 : ℝ) (tbar + δ / 2)]
    obtain ⟨htU, hgtU, _⟩ := hδ ht_ball
    have hftK : ftilde (t • c) ∈ K := ⟨t, ht_Icc, rfl⟩
    have hfeq : ftilde (g₀ (ftilde (t • c))) = ftilde (t • c) := hg₀_inv _ hftK
    have hgeq : g₀ (ftilde (t • c)) = t • c := hInj hgtU htU hfeq
    have htI : t ∈ I := ⟨ht_Icc, hgeq⟩
    exact (htbar_max htI).not_gt ht_gt
  have hc0 : c = 0 := by
    have h1I : (1 : ℝ) ∈ I := htbar_eq_one ▸ htbar_mem
    have hg1 : g₀ (ftilde ((1 : ℝ) • c)) = (1 : ℝ) • c := h1I.2
    rw [one_smul, hftilde_c, hg₀_0] at hg1
    exact hg1.symm
  exact sub_eq_zero.mp hc0

/-- Let `X` and `Y` be real Banach spaces and `f : X → Y` be globally `C^1_G`
(`IsContGateauxDiff f`). Suppose that for every `x : X`, the Gâteaux derivative
`gateauxDeriv ℝ f x` is a linear homeomorphism `e : X ≃L[ℝ] Y` satisfying `‖e.symm‖ ≤ M` and
`limsup_{x' → x} ‖gateauxDeriv ℝ f x' - e‖₊ < ‖e.symm‖₊⁻¹`. Then there exists a globally `C^1_G`
inverse `g : Y → X` of `f` which is globally `M`-Lipschitz. -/
theorem IsContGateauxDiff.hadamard_inverse
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : X → Y} (hf : IsContGateauxDiff f) {M : ℝ}
    (hinv : ∀ x : X, ∃ e : X ≃L[ℝ] Y,
      (e : X →L[ℝ] Y) = gateauxDeriv ℝ f x ∧
      ‖(e.symm : Y →L[ℝ] X)‖ ≤ M ∧
      Filter.limsup
        (fun x' ↦ (‖gateauxDeriv ℝ f x' - (e : X →L[ℝ] Y)‖₊ : ℝ≥0∞)) (𝓝 x) <
        (‖(e.symm : Y →L[ℝ] X)‖₊ : ℝ≥0∞)⁻¹) :
    ∃ g : Y → X,
      IsContGateauxDiff g ∧
      (∀ x : X, g (f x) = x) ∧
      (∀ y : Y, f (g y) = y) ∧
      LipschitzWith (Real.toNNReal M) g ∧
      (∀ y₁ y₂ : Y, ‖g y₁ - g y₂‖ ≤ M * ‖y₁ - y₂‖) := by
  have hinv' : ∀ x : X, ∃ e : X ≃L[ℝ] Y,
      (e : X →L[ℝ] Y) = gateauxDeriv ℝ f x ∧ ‖(e.symm : Y →L[ℝ] X)‖ ≤ M := fun x ↦
    let ⟨e, he, hM, _⟩ := hinv x
    ⟨e, he, hM⟩
  have hsurj : Function.Surjective f := hf.surjective hinv'
  have hinj : Function.Injective f := hadamard_inverse_injective hf hinv
  let ebij : X ≃ Y := Equiv.ofBijective f ⟨hinj, hsurj⟩
  let g : Y → X := ebij.symm
  have hgf : ∀ x : X, g (f x) = x := ebij.left_inv
  have hfg : ∀ y : Y, f (g y) = y := ebij.right_inv
  have hloc_data : ∀ y : Y, ∃ V : Set Y, y ∈ V ∧ IsOpen V ∧ IsContGateauxDiffOn g V ∧
      ∃ ey : X ≃L[ℝ] Y, HasGateauxDerivAt g (ey.symm : Y →L[ℝ] X) y ∧
        ‖(ey.symm : Y →L[ℝ] X)‖ ≤ M := by
    intro y
    obtain ⟨e₀, he₀, hM₀, hloc₀⟩ := hinv (g y)
    obtain ⟨U, V, gloc, hU_open, _, hV_open, hfxV, _, _, _, hfg_loc, _, _, hder_loc, hcont_loc⟩ :=
      local_inverse_of_gateauxDeriv hf.continuous
        (fun z ↦ (isContGateauxDiff_iff.mp hf).gateauxDifferentiableAt (mem_univ z))
        he₀ hloc₀
    have hyV : y ∈ V := by rwa [hfg y] at hfxV
    have hEq : EqOn g gloc V := fun y' hy' ↦ hinj ((hfg y').trans (hfg_loc y' hy').symm)
    have hfU : IsContGateauxDiffOn f U :=
      (isContGateauxDiff_iff.mp hf).mono hU_open (subset_univ _)
    have hgV : IsContGateauxDiffOn g V := isContGateauxDiffOn_congr (hcont_loc hfU) hEq
    obtain ⟨ey, hey, hgat_loc, _⟩ := hder_loc y hyV
    have hev : g =ᶠ[𝓝 y] gloc := eventuallyEq_of_mem (hV_open.mem_nhds hyV) hEq
    have hgat_g : HasGateauxDerivAt g (ey.symm : Y →L[ℝ] X) y :=
      hgat_loc.congr_of_eventuallyEq hev
    have he_eq : ey = e₀ := ContinuousLinearEquiv.coe_inj.mp (by rw [hey, ← hEq hyV, he₀])
    have hM_le : ‖(ey.symm : Y →L[ℝ] X)‖ ≤ M := by rw [he_eq]; exact hM₀
    exact ⟨V, hyV, hV_open, hgV, ey, hgat_g, hM_le⟩
  have hg_cont : IsContGateauxDiff g := by
    rw [isContGateauxDiff_iff]
    refine IsContGateauxDiffOn.of_local isOpen_univ fun y _ ↦ ?_
    obtain ⟨V, hyV, hV_open, hgV, _⟩ := hloc_data y
    exact ⟨V, hyV, hV_open, hgV⟩
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨e₀, _, hM₀, _⟩ := hinv 0
    exact (norm_nonneg _).trans hM₀
  let eyFun : Y → X ≃L[ℝ] Y := fun y ↦ (hloc_data y).choose_spec.2.2.2.choose
  have hgat_all : ∀ y : Y, HasGateauxDerivAt g ((eyFun y).symm : Y →L[ℝ] X) y := fun y ↦
    (hloc_data y).choose_spec.2.2.2.choose_spec.1
  have hbound_all : ∀ y : Y, ‖((eyFun y).symm : Y →L[ℝ] X)‖ ≤ M := fun y ↦
    (hloc_data y).choose_spec.2.2.2.choose_spec.2
  have hLip' : LipschitzWith (⟨M, hM_nonneg⟩ : ℝ≥0) g :=
    lipschitzWith_of_forall_hasGateauxDerivAt_norm_le hgat_all hM_nonneg hbound_all
  have hM_eq : Real.toNNReal M = ⟨M, hM_nonneg⟩ := by
    ext
    exact Real.coe_toNNReal M hM_nonneg
  have hLip : LipschitzWith (Real.toNNReal M) g := by
    rw [hM_eq]
    exact hLip'
  have hLip_apply : ∀ y₁ y₂ : Y, ‖g y₁ - g y₂‖ ≤ M * ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
    have h := lipschitzWith_iff_norm_sub_le.mp hLip y₁ y₂
    simpa [Real.coe_toNNReal M hM_nonneg] using h
  exact ⟨g, hg_cont, hgf, hfg, hLip, hLip_apply⟩

end MainTheorem

/-! ### Infinite-dimensional non-affine witness on `HilbertSeq` -/

section Witness

/-- A non-affine `C^1_G` mapping `f(x) = x + (1/2 * sin ⟨e₀, x⟩) e₀` on `HilbertSeq`
satisfying all hypotheses of `IsContGateauxDiff.hadamard_inverse` with `M = 2`. -/
noncomputable def hadamardWitness (x : HilbertSeq) : HilbertSeq :=
  x + ((1 / 2 : ℝ) * Real.sin ⟪stdBasis 0, x⟫_ℝ) • stdBasis 0

/-- Definitional unfolding of `hadamardWitness`. -/
theorem hadamardWitness_def (x : HilbertSeq) :
    hadamardWitness x = x + ((1 / 2 : ℝ) * Real.sin ⟪stdBasis 0, x⟫_ℝ) • stdBasis 0 := rfl

/-- The Fréchet and Gâteaux derivative of `hadamardWitness` at `x : HilbertSeq`. -/
noncomputable def hadamardWitnessDeriv (x : HilbertSeq) : HilbertSeq →L[ℝ] HilbertSeq :=
  ContinuousLinearMap.id ℝ HilbertSeq +
    (((1 / 2 : ℝ) * Real.cos ⟪stdBasis 0, x⟫_ℝ) • innerSL ℝ (stdBasis 0)).smulRight (stdBasis 0)

/-- Definitional unfolding of `hadamardWitnessDeriv`. -/
theorem hadamardWitnessDeriv_def (x : HilbertSeq) :
    hadamardWitnessDeriv x = ContinuousLinearMap.id ℝ HilbertSeq +
      (((1 / 2 : ℝ) * Real.cos ⟪stdBasis 0, x⟫_ℝ) • innerSL ℝ (stdBasis 0)).smulRight
        (stdBasis 0) :=
  rfl

private lemma norm_stdBasis_zero : ‖stdBasis 0‖ = 1 := by
  rw [stdBasis_def]
  simp

private lemma inner_stdBasis_zero_self : ⟪stdBasis 0, stdBasis 0⟫_ℝ = 1 := by
  rw [stdBasis_def, lp.inner_single_left]
  simp

/-- `hadamardWitness` is Fréchet differentiable at every `x : HilbertSeq` with derivative
`hadamardWitnessDeriv x`. -/
theorem hasFDerivAt_hadamardWitness (x : HilbertSeq) :
    HasFDerivAt hadamardWitness (hadamardWitnessDeriv x) x := by
  have h_id : HasFDerivAt (fun y : HilbertSeq ↦ y) (ContinuousLinearMap.id ℝ HilbertSeq) x :=
    hasFDerivAt_id x
  have h_inner : HasFDerivAt (fun y : HilbertSeq ↦ ⟪stdBasis 0, y⟫_ℝ) (innerSL ℝ (stdBasis 0)) x :=
    (innerSL ℝ (stdBasis 0)).hasFDerivAt
  have h_sin : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.sin s)
      ((1 / 2 : ℝ) * Real.cos ⟪stdBasis 0, x⟫_ℝ) ⟪stdBasis 0, x⟫_ℝ := by
    simpa using (Real.hasDerivAt_sin ⟪stdBasis 0, x⟫_ℝ).const_mul (1 / 2 : ℝ)
  have h_scalar : HasFDerivAt (fun y : HilbertSeq ↦ (1 / 2 : ℝ) * Real.sin ⟪stdBasis 0, y⟫_ℝ)
      (((1 / 2 : ℝ) * Real.cos ⟪stdBasis 0, x⟫_ℝ) • innerSL ℝ (stdBasis 0)) x :=
    h_sin.comp_hasFDerivAt x h_inner
  have h_pert : HasFDerivAt
      (fun y : HilbertSeq ↦ ((1 / 2 : ℝ) * Real.sin ⟪stdBasis 0, y⟫_ℝ) • stdBasis 0)
      ((((1 / 2 : ℝ) * Real.cos ⟪stdBasis 0, x⟫_ℝ) • innerSL ℝ (stdBasis 0)).smulRight
        (stdBasis 0)) x :=
    h_scalar.smul_const (stdBasis 0)
  exact h_id.add h_pert

/-- `gateauxDeriv ℝ hadamardWitness x = hadamardWitnessDeriv x` for every `x : HilbertSeq`. -/
theorem gateauxDeriv_hadamardWitness (x : HilbertSeq) :
    gateauxDeriv ℝ hadamardWitness x = hadamardWitnessDeriv x :=
  (hasFDerivAt_hadamardWitness x).hasGateauxDerivAt.gateauxDeriv

/-- `hadamardWitnessDeriv` is continuous from `HilbertSeq` to `HilbertSeq →L[ℝ] HilbertSeq`. -/
theorem continuous_hadamardWitnessDeriv : Continuous hadamardWitnessDeriv := by
  have heq : hadamardWitnessDeriv = fun x : HilbertSeq ↦
      ContinuousLinearMap.id ℝ HilbertSeq +
        ((1 / 2 : ℝ) * Real.cos ⟪stdBasis 0, x⟫_ℝ) •
          ((innerSL ℝ (stdBasis 0)).smulRight (stdBasis 0)) := by
    funext x
    ext v : 1
    simp [hadamardWitnessDeriv_def, smul_smul]
  rw [heq]
  have hcont_c : Continuous (fun x : HilbertSeq ↦ (1 / 2 : ℝ) * Real.cos ⟪stdBasis 0, x⟫_ℝ) :=
    continuous_const.mul (Real.continuous_cos.comp (innerSL ℝ (stdBasis 0)).continuous)
  exact continuous_const.add (hcont_c.smul continuous_const)

/-- `hadamardWitness` is globally `C^1_G` (`IsContGateauxDiff`). -/
theorem isContGateauxDiff_hadamardWitness : IsContGateauxDiff hadamardWitness := by
  refine IsContGateauxDiff.of_hasGateauxDerivAt ?_
    (fun x ↦ (hasFDerivAt_hadamardWitness x).hasGateauxDerivAt) ?_
  · have heq : hadamardWitness = fun x : HilbertSeq ↦
        x + ((1 / 2 : ℝ) * Real.sin ⟪stdBasis 0, x⟫_ℝ) • stdBasis 0 := rfl
    rw [heq]
    exact continuous_id.add
      ((continuous_const.mul (Real.continuous_sin.comp
        (innerSL ℝ (stdBasis 0)).continuous)).smul continuous_const)
  · exact (continuous_hadamardWitnessDeriv.comp continuous_fst).clm_apply continuous_snd

/-- Every derivative of `hadamardWitness` is a linear homeomorphism with inverse norm `≤ 2` and
local oscillation `limsup = 0 < ‖e.symm‖₊⁻¹`. -/
theorem hadamardWitness_hinv :
    ∀ x : HilbertSeq, ∃ e : HilbertSeq ≃L[ℝ] HilbertSeq,
      (e : HilbertSeq →L[ℝ] HilbertSeq) = gateauxDeriv ℝ hadamardWitness x ∧
      ‖(e.symm : HilbertSeq →L[ℝ] HilbertSeq)‖ ≤ (2 : ℝ) ∧
      Filter.limsup
        (fun x' ↦ (‖gateauxDeriv ℝ hadamardWitness x' -
          (e : HilbertSeq →L[ℝ] HilbertSeq)‖₊ : ℝ≥0∞)) (𝓝 x) <
        (‖(e.symm : HilbertSeq →L[ℝ] HilbertSeq)‖₊ : ℝ≥0∞)⁻¹ := by
  intro x
  let L₀ : HilbertSeq →L[ℝ] HilbertSeq := (innerSL ℝ (stdBasis 0)).smulRight (stdBasis 0)
  let T : HilbertSeq →L[ℝ] HilbertSeq := -(((1 / 2 : ℝ) * Real.cos ⟪stdBasis 0, x⟫_ℝ) • L₀)
  have hL₀_norm : ‖L₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    change ‖⟪stdBasis 0, y⟫_ℝ • stdBasis 0‖ ≤ 1 * ‖y‖
    rw [norm_smul, norm_stdBasis_zero, mul_one, Real.norm_eq_abs, one_mul]
    simpa only [Real.norm_eq_abs, norm_stdBasis_zero, one_mul] using
      norm_inner_le_norm (𝕜 := ℝ) (stdBasis 0) y
  have hT_norm : ‖T‖ ≤ 1 / 2 := by
    calc ‖T‖ = |((1 / 2 : ℝ) * Real.cos ⟪stdBasis 0, x⟫_ℝ)| * ‖L₀‖ := by
          rw [norm_neg, norm_smul, Real.norm_eq_abs]
      _ ≤ (1 / 2) * 1 := by
          gcongr
          rw [abs_mul, abs_of_nonneg (by norm_num)]
          exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
      _ = 1 / 2 := mul_one _
  have hT_lt : ‖T‖ < 1 := hT_norm.trans_lt (by norm_num)
  let u : (HilbertSeq →L[ℝ] HilbertSeq)ˣ := Units.oneSub T hT_lt
  have hu_val : (u : HilbertSeq →L[ℝ] HilbertSeq) = hadamardWitnessDeriv x := by
    ext v : 1
    simp [u, Units.val_oneSub, T, L₀, hadamardWitnessDeriv_def, sub_eq_add_neg, smul_smul]
  let S : HilbertSeq →L[ℝ] HilbertSeq := ((u⁻¹ : (HilbertSeq →L[ℝ] HilbertSeq)ˣ) : _)
  have hleft : S.comp (hadamardWitnessDeriv x) = ContinuousLinearMap.id ℝ HilbertSeq := by
    rw [← hu_val]
    exact Units.inv_mul u
  have hright : (hadamardWitnessDeriv x).comp S = ContinuousLinearMap.id ℝ HilbertSeq := by
    rw [← hu_val]
    exact Units.mul_inv u
  let e : HilbertSeq ≃L[ℝ] HilbertSeq :=
    ContinuousLinearEquiv.equivOfInverse' (hadamardWitnessDeriv x) S hright hleft
  have he_coe : (e : HilbertSeq →L[ℝ] HilbertSeq) = gateauxDeriv ℝ hadamardWitness x := by
    rw [gateauxDeriv_hadamardWitness x]
    exact ContinuousLinearEquiv.toContinuousLinearMap_equivOfInverse'
      (hadamardWitnessDeriv x) S hright hleft
  have hS_eq : S = 1 + S * T := by
    have h1 : (u : HilbertSeq →L[ℝ] HilbertSeq) + T = 1 := by
      simp [u, Units.val_oneSub]
    calc S = S * 1 := (mul_one S).symm
      _ = S * ((u : HilbertSeq →L[ℝ] HilbertSeq) + T) := by rw [h1]
      _ = S * (u : HilbertSeq →L[ℝ] HilbertSeq) + S * T := mul_add S _ T
      _ = 1 + S * T := by rw [Units.inv_mul u]
  have hS_norm_le : ‖S‖ ≤ 1 + ‖S‖ * (1 / 2) := by
    calc ‖S‖ = ‖1 + S * T‖ := by rw [← hS_eq]
      _ ≤ ‖(1 : HilbertSeq →L[ℝ] HilbertSeq)‖ + ‖S * T‖ := norm_add_le _ _
      _ ≤ 1 + ‖S‖ * ‖T‖ := by
          gcongr
          · exact ContinuousLinearMap.norm_id_le
          · exact norm_mul_le S T
      _ ≤ 1 + ‖S‖ * (1 / 2) := by gcongr
  have hS_le_two : ‖S‖ ≤ 2 := by linarith
  have he_symm_le : ‖(e.symm : HilbertSeq →L[ℝ] HilbertSeq)‖ ≤ 2 := by
    simpa [e] using hS_le_two
  have hlim_zero : Filter.limsup
      (fun x' ↦ (‖gateauxDeriv ℝ hadamardWitness x' -
        (e : HilbertSeq →L[ℝ] HilbertSeq)‖₊ : ℝ≥0∞)) (𝓝 x) = 0 := by
    have htend_deriv : Tendsto (fun x' ↦ hadamardWitnessDeriv x') (𝓝 x)
        (𝓝 (hadamardWitnessDeriv x)) :=
      continuous_hadamardWitnessDeriv.continuousAt
    have htend_sub : Tendsto (fun x' ↦ hadamardWitnessDeriv x' - hadamardWitnessDeriv x)
        (𝓝 x) (𝓝 0) := by
      simpa using htend_deriv.sub (tendsto_const_nhds (x := hadamardWitnessDeriv x))
    have htend_nn : Tendsto (fun x' ↦
        (‖hadamardWitnessDeriv x' - hadamardWitnessDeriv x‖₊ : ℝ≥0∞)) (𝓝 x) (𝓝 0) := by
      have h0 : ((‖(0 : HilbertSeq →L[ℝ] HilbertSeq)‖₊ : ℝ≥0∞)) = 0 := by simp
      rw [← h0]
      exact (ENNReal.continuous_coe.comp continuous_nnNorm).continuousAt.tendsto.comp htend_sub
    have hcongr : (fun x' ↦ (‖gateauxDeriv ℝ hadamardWitness x' -
        (e : HilbertSeq →L[ℝ] HilbertSeq)‖₊ : ℝ≥0∞)) =
        (fun x' ↦ (‖hadamardWitnessDeriv x' - hadamardWitnessDeriv x‖₊ : ℝ≥0∞)) := by
      ext x'
      rw [gateauxDeriv_hadamardWitness x', he_coe, gateauxDeriv_hadamardWitness x]
    rw [hcongr]
    exact htend_nn.limsup_eq
  refine ⟨e, he_coe, he_symm_le, ?_⟩
  rw [hlim_zero]
  exact ENNReal.inv_pos.mpr ENNReal.coe_ne_top

/-- `hadamardWitness` is genuinely non-affine: its Gâteaux derivatives at `0` and `π • e₀`
differ. -/
theorem gateauxDeriv_hadamardWitness_nonaffine :
    gateauxDeriv ℝ hadamardWitness 0 ≠
      gateauxDeriv ℝ hadamardWitness (Real.pi • stdBasis 0) := by
  intro heq
  have h0 := congrArg (fun L : HilbertSeq →L[ℝ] HilbertSeq ↦ L (stdBasis 0)) heq
  rw [gateauxDeriv_hadamardWitness, gateauxDeriv_hadamardWitness] at h0
  simp only [hadamardWitnessDeriv_def, add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, innerSL_apply_apply, inner_zero_right, Real.cos_zero,
    mul_one, inner_smul_right, inner_stdBasis_zero_self, smul_eq_mul, Real.cos_pi,
    mul_neg] at h0
  have hsmul : ((1 / 2 : ℝ) • stdBasis 0) = (-((1 / 2 : ℝ) • stdBasis 0)) := by
    have hsub := congrArg (fun v : HilbertSeq ↦ v - stdBasis 0) h0
    simpa [add_sub_cancel_left] using hsub
  have hne : stdBasis 0 ≠ 0 := by
    intro hz
    have h1 := norm_stdBasis_zero
    rw [hz, norm_zero] at h1
    norm_num at h1
  have hsmul' : ((1 / 2 : ℝ) • stdBasis 0) = ((-(1 / 2 : ℝ)) • stdBasis 0) := by
    simpa [neg_smul] using hsmul
  have hcoeff : (1 / 2 : ℝ) = -(1 / 2 : ℝ) := smul_left_injective ℝ hne hsmul'
  norm_num at hcoeff

/-- Instantiation of `IsContGateauxDiff.hadamard_inverse` on the non-affine infinite-dimensional
mapping `hadamardWitness` with `M = 2`. -/
theorem hadamard_inverse_hilbertSeq_witness :
    ∃ g : HilbertSeq → HilbertSeq,
      IsContGateauxDiff g ∧
      (∀ x : HilbertSeq, g (hadamardWitness x) = x) ∧
      (∀ y : HilbertSeq, hadamardWitness (g y) = y) ∧
      LipschitzWith (Real.toNNReal 2) g ∧
      (∀ y₁ y₂ : HilbertSeq, ‖g y₁ - g y₂‖ ≤ 2 * ‖y₁ - y₂‖) :=
  isContGateauxDiff_hadamardWitness.hadamard_inverse hadamardWitness_hinv

end Witness

end Papers.arxiv_2611_22939
