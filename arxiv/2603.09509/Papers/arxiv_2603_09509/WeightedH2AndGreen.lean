module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. E. Chorfi, A. Habbal, M. Jahid, L.
   Maniar, A. Ratnani, "Backward problem for a degenerate viscous Hamilton-Jacobi equation:
   stability and numerical identification", arXiv:2603.09509v1, https://arxiv.org/abs/2603.09509v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09509.WeightedSpaces
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Weighted Second-Order Sobolev Space $H^2_{1/a}(0,1)$ and Green's Formula

Defines $H^2_{1/a}(0,1) = \{ u \in H^1_{1/a}(0,1) \mid a u_{xx} \in L^2_{1/a}(0,1) \}$ from
Section 2.1 of `arXiv:2603.09509`, proves completeness, embeds $\mathcal{D}(0,1)$ into
$H^2_{1/a}(0,1)$ (with density in $L^2_{1/a}(0,1)$), proves Green's formula (Lemma L174)
$\int_0^1 u_{xx} v \, dx = -\int_0^1 u_x v_x \, dx$, and exhibits a non-degenerate weight and
nonzero element witness.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_09509

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal Topology InnerProductSpace Distributions

/-! ### The weighted Sobolev space $H^2_{1/a}(0,1)$ -/

/-- Ambient Hilbert jet space carrying the $H^2_{1/a}(0,1)$ norm
$\|u\|_{2,1/a}^2 = \|u\|_{1,1/a}^2 + \|a u_{xx}\|_{1/a}^2$. -/
abbrev H2InvJet (a : ℝ → ℝ) := WithLp 2 (H1InvWeight a × L2InvWeight a)

/-- The subspace $H^2_{1/a}(0,1)$ inside `H2InvJet a`. -/
def h2InvWeightSubmodule (a : ℝ → ℝ) : Submodule ℝ (H2InvJet a) where
  carrier := { z | ∃ w : ℝ → ℝ, (z.snd : ℝ → ℝ) =ᵐ[invWeightMeasure a] w ∧
    TauCeti.HasWeakLineDerivOn volume omega01 (z.fst.deriv : ℝ → ℝ) (fun x ↦ w x / a x) 1 }
  zero_mem' := ⟨0, Lp.coeFn_zero ℝ 2 (invWeightMeasure a), by
    have h0 : ((0 : H1InvWeight a).deriv : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)] 0 := by
      rw [H1InvWeight.deriv_zero]
      exact Lp.coeFn_zero ℝ 2 _
    refine (TauCeti.hasWeakLineDerivOn_zero.congr_ae h0.symm).congr_ae_deriv ?_
    exact Filter.EventuallyEq.of_eq (funext fun _ ↦ by simp)⟩
  add_mem' := by
    rintro z₁ z₂ ⟨w₁, hw1, hd1⟩ ⟨w₂, hw2, hd2⟩
    refine ⟨w₁ + w₂, ?_, ?_⟩
    · refine (Lp.coeFn_add z₁.snd z₂.snd).trans ?_
      filter_upwards [hw1, hw2] with x hx1 hx2
      simp only [Pi.add_apply, hx1, hx2]
    · have hadd : ((z₁ + z₂).fst.deriv : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)]
          (z₁.fst.deriv : ℝ → ℝ) + (z₂.fst.deriv : ℝ → ℝ) := by
        change ((z₁.fst + z₂.fst).deriv : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)] _
        rw [H1InvWeight.deriv_add]
        exact Lp.coeFn_add z₁.fst.deriv z₂.fst.deriv
      have hdsum := (hd1.add hd2).congr_ae hadd.symm
      refine hdsum.congr_ae_deriv (Filter.EventuallyEq.of_eq (funext fun x ↦ ?_))
      simp only [Pi.add_apply]
      ring
  smul_mem' := by
    rintro c z ⟨w, hw, hd⟩
    refine ⟨c • w, ?_, ?_⟩
    · refine (Lp.coeFn_smul c z.snd).trans ?_
      filter_upwards [hw] with x hx
      simp only [Pi.smul_apply, smul_eq_mul, hx]
    · have hsmul : ((c • z).fst.deriv : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)]
          c • (z.fst.deriv : ℝ → ℝ) := by
        change ((c • z.fst).deriv : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)] _
        rw [H1InvWeight.deriv_smul]
        exact Lp.coeFn_smul c z.fst.deriv
      have hdsmul := (hd.const_smul c).congr_ae hsmul.symm
      refine hdsmul.congr_ae_deriv (Filter.EventuallyEq.of_eq (funext fun x ↦ ?_))
      simp only [Pi.smul_apply, smul_eq_mul]
      ring

/-- The weighted second-order Sobolev space $H^2_{1/a}(0,1)$. -/
def H2InvWeight (a : ℝ → ℝ) : Type := h2InvWeightSubmodule a

instance (a : ℝ → ℝ) : NormedAddCommGroup (H2InvWeight a) :=
  inferInstanceAs (NormedAddCommGroup (h2InvWeightSubmodule a))

instance (a : ℝ → ℝ) : InnerProductSpace ℝ (H2InvWeight a) :=
  inferInstanceAs (InnerProductSpace ℝ (h2InvWeightSubmodule a))

namespace H2InvWeight

/-- Continuous inclusion $H^2_{1/a}(0,1) \to H^1_{1/a}(0,1)$. -/
def toH1InvL {a : ℝ → ℝ} : H2InvWeight a →L[ℝ] H1InvWeight a :=
  (WithLp.fstL 2 ℝ (H1InvWeight a) (L2InvWeight a)).comp (h2InvWeightSubmodule a).subtypeL

/-- Underlying $H^1_{1/a}(0,1)$ element of `u : H2InvWeight a`. -/
def toH1Inv {a : ℝ → ℝ} (u : H2InvWeight a) : H1InvWeight a := toH1InvL u

@[simp]
theorem toH1InvL_apply {a : ℝ → ℝ} (u : H2InvWeight a) : toH1InvL u = u.toH1Inv := by
  unfold toH1Inv; rfl

/-- Bounded linear map $u \mapsto a u_{xx} \in L^2_{1/a}(0,1)$. -/
def aSecondDerivL {a : ℝ → ℝ} : H2InvWeight a →L[ℝ] L2InvWeight a :=
  (WithLp.sndL 2 ℝ (H1InvWeight a) (L2InvWeight a)).comp (h2InvWeightSubmodule a).subtypeL

/-- The weighted second derivative $a u_{xx} \in L^2_{1/a}(0,1)$. -/
def aSecondDeriv {a : ℝ → ℝ} (u : H2InvWeight a) : L2InvWeight a := aSecondDerivL u

@[simp]
theorem aSecondDerivL_apply {a : ℝ → ℝ} (u : H2InvWeight a) :
    aSecondDerivL u = u.aSecondDeriv := by
  unfold aSecondDeriv; rfl

/-- Continuous inclusion $H^2_{1/a}(0,1) \to L^2_{1/a}(0,1)$. -/
def toL2InvL {a : ℝ → ℝ} : H2InvWeight a →L[ℝ] L2InvWeight a :=
  H1InvWeight.toL2InvL.comp toH1InvL

/-- Underlying $L^2_{1/a}(0,1)$ element of `u : H2InvWeight a`. -/
def toL2Inv {a : ℝ → ℝ} (u : H2InvWeight a) : L2InvWeight a := u.toH1Inv.toL2Inv

theorem toL2Inv_eq {a : ℝ → ℝ} (u : H2InvWeight a) : u.toL2Inv = u.toH1Inv.toL2Inv := by
  unfold toL2Inv; rfl

@[simp]
theorem toL2InvL_apply {a : ℝ → ℝ} (u : H2InvWeight a) : toL2InvL u = u.toL2Inv := by
  unfold toL2Inv toL2InvL
  rw [ContinuousLinearMap.comp_apply, toH1InvL_apply, H1InvWeight.toL2InvL_apply]

/-- First weak derivative $u \mapsto u_x \in L^2(0,1)$ on $H^2_{1/a}(0,1)$. -/
def derivL {a : ℝ → ℝ} : H2InvWeight a →L[ℝ] Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  H1InvWeight.derivL.comp toH1InvL

/-- First weak spatial derivative $u_x \in L^2(0,1)$ of `u : H2InvWeight a`. -/
def deriv {a : ℝ → ℝ} (u : H2InvWeight a) : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  u.toH1Inv.deriv

theorem deriv_eq {a : ℝ → ℝ} (u : H2InvWeight a) : u.deriv = u.toH1Inv.deriv := by
  unfold deriv; rfl

@[simp]
theorem derivL_apply {a : ℝ → ℝ} (u : H2InvWeight a) : derivL u = u.deriv := by
  unfold deriv derivL
  rw [ContinuousLinearMap.comp_apply, toH1InvL_apply, H1InvWeight.derivL_apply]

/-- Pointwise weak second derivative $u_{xx}(x) := (a u_{xx})(x) / a(x)$ on $(0,1)$. -/
def secondDeriv {a : ℝ → ℝ} (u : H2InvWeight a) : ℝ → ℝ :=
  fun x ↦ (u.aSecondDeriv : ℝ → ℝ) x / a x

theorem secondDeriv_def {a : ℝ → ℝ} (u : H2InvWeight a) :
    u.secondDeriv = fun x ↦ (u.aSecondDeriv : ℝ → ℝ) x / a x := by
  unfold secondDeriv; rfl

@[simp]
theorem secondDeriv_apply {a : ℝ → ℝ} (u : H2InvWeight a) (x : ℝ) :
    u.secondDeriv x = (u.aSecondDeriv : ℝ → ℝ) x / a x := by
  unfold secondDeriv; rfl

@[simp] theorem toH1Inv_zero {a : ℝ → ℝ} : (0 : H2InvWeight a).toH1Inv = 0 := by
  rw [← toH1InvL_apply, map_zero]
@[simp] theorem aSecondDeriv_zero {a : ℝ → ℝ} : (0 : H2InvWeight a).aSecondDeriv = 0 := by
  rw [← aSecondDerivL_apply, map_zero]
@[simp] theorem toL2Inv_zero {a : ℝ → ℝ} : (0 : H2InvWeight a).toL2Inv = 0 := by
  unfold toL2Inv; simp
@[simp] theorem deriv_zero {a : ℝ → ℝ} : (0 : H2InvWeight a).deriv = 0 := by
  unfold deriv; simp

@[simp] theorem toH1Inv_add {a : ℝ → ℝ} (u v : H2InvWeight a) :
    (u + v).toH1Inv = u.toH1Inv + v.toH1Inv := by
  rw [← toH1InvL_apply, ← toH1InvL_apply, ← toH1InvL_apply, map_add]
@[simp] theorem aSecondDeriv_add {a : ℝ → ℝ} (u v : H2InvWeight a) :
    (u + v).aSecondDeriv = u.aSecondDeriv + v.aSecondDeriv := by
  rw [← aSecondDerivL_apply, ← aSecondDerivL_apply, ← aSecondDerivL_apply, map_add]
@[simp] theorem toL2Inv_add {a : ℝ → ℝ} (u v : H2InvWeight a) :
    (u + v).toL2Inv = u.toL2Inv + v.toL2Inv := by
  unfold toL2Inv; simp
@[simp] theorem deriv_add {a : ℝ → ℝ} (u v : H2InvWeight a) :
    (u + v).deriv = u.deriv + v.deriv := by
  unfold deriv; simp

@[simp] theorem toH1Inv_sub {a : ℝ → ℝ} (u v : H2InvWeight a) :
    (u - v).toH1Inv = u.toH1Inv - v.toH1Inv := by
  rw [← toH1InvL_apply, ← toH1InvL_apply, ← toH1InvL_apply, map_sub]
@[simp] theorem aSecondDeriv_sub {a : ℝ → ℝ} (u v : H2InvWeight a) :
    (u - v).aSecondDeriv = u.aSecondDeriv - v.aSecondDeriv := by
  rw [← aSecondDerivL_apply, ← aSecondDerivL_apply, ← aSecondDerivL_apply, map_sub]
@[simp] theorem toL2Inv_sub {a : ℝ → ℝ} (u v : H2InvWeight a) :
    (u - v).toL2Inv = u.toL2Inv - v.toL2Inv := by
  unfold toL2Inv; simp
@[simp] theorem deriv_sub {a : ℝ → ℝ} (u v : H2InvWeight a) :
    (u - v).deriv = u.deriv - v.deriv := by
  unfold deriv; simp

@[simp] theorem toH1Inv_smul {a : ℝ → ℝ} (c : ℝ) (u : H2InvWeight a) :
    (c • u).toH1Inv = c • u.toH1Inv := by
  rw [← toH1InvL_apply, ← toH1InvL_apply, map_smul]
@[simp] theorem aSecondDeriv_smul {a : ℝ → ℝ} (c : ℝ) (u : H2InvWeight a) :
    (c • u).aSecondDeriv = c • u.aSecondDeriv := by
  rw [← aSecondDerivL_apply, ← aSecondDerivL_apply, map_smul]
@[simp] theorem toL2Inv_smul {a : ℝ → ℝ} (c : ℝ) (u : H2InvWeight a) :
    (c • u).toL2Inv = c • u.toL2Inv := by
  unfold toL2Inv; simp
@[simp] theorem deriv_smul {a : ℝ → ℝ} (c : ℝ) (u : H2InvWeight a) :
    (c • u).deriv = c • u.deriv := by
  unfold deriv; simp

theorem norm_sq_eq {a : ℝ → ℝ} (u : H2InvWeight a) :
    ‖u‖ ^ 2 = ‖u.toH1Inv‖ ^ 2 + ‖u.aSecondDeriv‖ ^ 2 := by
  let u' : h2InvWeightSubmodule a := u
  let z : H2InvJet a := u'
  have h1 : u.toH1Inv = z.ofLp.1 := by unfold toH1Inv toH1InvL; rfl
  have h2 : u.aSecondDeriv = z.ofLp.2 := by unfold aSecondDeriv aSecondDerivL; rfl
  rw [h1, h2]
  exact WithLp.prod_norm_sq_eq_of_L2 z

theorem norm_sq_eq_components {a : ℝ → ℝ} (u : H2InvWeight a) :
    ‖u‖ ^ 2 = ‖u.toL2Inv‖ ^ 2 + ‖u.deriv‖ ^ 2 + ‖u.aSecondDeriv‖ ^ 2 := by
  rw [norm_sq_eq, H1InvWeight.norm_sq_eq]
  rfl

theorem inner_eq {a : ℝ → ℝ} (u v : H2InvWeight a) :
    ⟪u, v⟫_ℝ = ⟪u.toH1Inv, v.toH1Inv⟫_ℝ + ⟪u.aSecondDeriv, v.aSecondDeriv⟫_ℝ := by
  let u' : h2InvWeightSubmodule a := u
  let v' : h2InvWeightSubmodule a := v
  let zu : H2InvJet a := u'
  let zv : H2InvJet a := v'
  have h1u : u.toH1Inv = zu.ofLp.1 := by unfold toH1Inv toH1InvL; rfl
  have h2u : u.aSecondDeriv = zu.ofLp.2 := by unfold aSecondDeriv aSecondDerivL; rfl
  have h1v : v.toH1Inv = zv.ofLp.1 := by unfold toH1Inv toH1InvL; rfl
  have h2v : v.aSecondDeriv = zv.ofLp.2 := by unfold aSecondDeriv aSecondDerivL; rfl
  rw [h1u, h2u, h1v, h2v]
  exact WithLp.prod_inner_apply zu zv

theorem norm_toH1Inv_le {a : ℝ → ℝ} (u : H2InvWeight a) : ‖u.toH1Inv‖ ≤ ‖u‖ := by
  rw [← Real.sqrt_sq (norm_nonneg u.toH1Inv), ← Real.sqrt_sq (norm_nonneg u)]
  exact Real.sqrt_le_sqrt (by rw [norm_sq_eq]; linarith [sq_nonneg ‖u.aSecondDeriv‖])

theorem norm_aSecondDeriv_le {a : ℝ → ℝ} (u : H2InvWeight a) : ‖u.aSecondDeriv‖ ≤ ‖u‖ := by
  rw [← Real.sqrt_sq (norm_nonneg u.aSecondDeriv), ← Real.sqrt_sq (norm_nonneg u)]
  exact Real.sqrt_le_sqrt (by rw [norm_sq_eq]; linarith [sq_nonneg ‖u.toH1Inv‖])

theorem norm_toL2Inv_le {a : ℝ → ℝ} (u : H2InvWeight a) : ‖u.toL2Inv‖ ≤ ‖u‖ :=
  (H1InvWeight.norm_toL2Inv_le u.toH1Inv).trans u.norm_toH1Inv_le

theorem norm_deriv_le {a : ℝ → ℝ} (u : H2InvWeight a) : ‖u.deriv‖ ≤ ‖u‖ :=
  (H1InvWeight.norm_deriv_le u.toH1Inv).trans u.norm_toH1Inv_le

@[ext]
theorem ext {a : ℝ → ℝ} {u v : H2InvWeight a}
    (h1 : u.toH1Inv = v.toH1Inv) (h2 : u.aSecondDeriv = v.aSecondDeriv) : u = v := by
  let u' : h2InvWeightSubmodule a := u
  let v' : h2InvWeightSubmodule a := v
  change u' = v'
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  have h1' : (u' : H2InvJet a).ofLp.1 = (v' : H2InvJet a).ofLp.1 := by
    change u.toH1Inv = v.toH1Inv; exact h1
  have h2' : (u' : H2InvJet a).ofLp.2 = (v' : H2InvJet a).ofLp.2 := by
    change u.aSecondDeriv = v.aSecondDeriv; exact h2
  exact Prod.ext h1' h2'

theorem mem_h2InvWeightSubmodule_iff {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {z : H2InvJet a} :
    z ∈ h2InvWeightSubmodule a ↔
      TauCeti.HasWeakLineDerivOn volume omega01 (z.fst.deriv : ℝ → ℝ)
        (fun x ↦ (z.snd : ℝ → ℝ) x / a x) 1 := by
  constructor
  · rintro ⟨w, hw, hd⟩
    refine hd.congr_ae_deriv ?_
    have hvol : (w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)] (z.snd : ℝ → ℝ) :=
      ha.ae_invWeightMeasure_iff.mp hw.symm
    filter_upwards [hvol] with x hx
    simp only [hx]
  · intro hd
    exact ⟨z.snd, Filter.EventuallyEq.rfl, hd⟩

theorem hasWeakLineDerivOn_deriv {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (u : H2InvWeight a) :
    TauCeti.HasWeakLineDerivOn volume omega01 (u.deriv : ℝ → ℝ) u.secondDeriv 1 := by
  let u' : h2InvWeightSubmodule a := u
  have h := (mem_h2InvWeightSubmodule_iff ha).mp u'.property
  have h1 : (u'.1.fst.deriv : ℝ → ℝ) = (u.deriv : ℝ → ℝ) := by
    unfold deriv toH1Inv toH1InvL; rfl
  have h2 : (fun x ↦ (u'.1.snd : ℝ → ℝ) x / a x) = u.secondDeriv := by
    unfold secondDeriv aSecondDeriv aSecondDerivL; rfl
  rwa [← h1, ← h2]

theorem eq_of_toH1Inv {a : ℝ → ℝ} (ha : IsDegenerateWeight a) {u v : H2InvWeight a}
    (h : u.toH1Inv = v.toH1Inv) : u = v := by
  apply ext h
  apply Lp.ext
  have hu := u.hasWeakLineDerivOn_deriv ha
  have hv := v.hasWeakLineDerivOn_deriv ha
  have hdu : u.deriv = v.deriv := congrArg H1InvWeight.deriv h
  have hv' : TauCeti.HasWeakLineDerivOn volume omega01 (u.deriv : ℝ → ℝ) v.secondDeriv 1 := by
    unfold deriv at hdu ⊢
    rw [hdu]
    exact hv
  have hsec : u.secondDeriv =ᵐ[volume.restrict (Set.Ioo 0 1)] v.secondDeriv := hu.ae_eq hv'
  have hvol : (u.aSecondDeriv : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)] v.aSecondDeriv := by
    filter_upwards [hsec, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    have hap : a x ≠ 0 := (ha.pos x hmem).ne'
    change (u.aSecondDeriv : ℝ → ℝ) x / a x = (v.aSecondDeriv : ℝ → ℝ) x / a x at hx
    exact (div_left_inj₀ hap).mp hx
  exact ha.ae_invWeightMeasure_iff.mpr hvol

theorem toH1Inv_injective {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    Function.Injective (toH1Inv (a := a)) :=
  fun _ _ h ↦ eq_of_toH1Inv ha h

theorem toL2Inv_injective {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    Function.Injective (toL2Inv (a := a)) :=
  fun _ _ h ↦ eq_of_toH1Inv ha (H1InvWeight.toL2Inv_injective ha h)

private abbrev testFunDeriv (φ : 𝓓(omega01, ℝ)) : 𝓓(omega01, ℝ) :=
  TestFunction.lineDerivCLM (n := (⊤ : ℕ∞)) (k := (⊤ : ℕ∞)) ℝ (1 : ℝ) φ

private def h2TestFunctional {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (φ : 𝓓(omega01, ℝ)) :
    H2InvJet a →L[ℝ] ℝ :=
  (innerSL ℝ (TauCeti.testFunctionLp (mu := volume) (Omega := omega01) 2 (testFunDeriv φ))).comp
      (H1InvWeight.derivL.comp (WithLp.fstL 2 ℝ (H1InvWeight a) (L2InvWeight a))) +
    (innerSL ℝ (H1InvWeight.ofTestFunction ha φ).toL2Inv).comp
      (WithLp.sndL 2 ℝ (H1InvWeight a) (L2InvWeight a))

private theorem h2TestFunctional_apply {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (φ : 𝓓(omega01, ℝ)) (z : H2InvJet a) :
    h2TestFunctional ha φ z =
      (∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (z.fst.deriv : ℝ → ℝ) x) +
        ∫ x, (φ : ℝ → ℝ) x • ((z.snd : ℝ → ℝ) x / a x) := by
  have hdφ : (testFunDeriv φ : ℝ → ℝ) = fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 := by
    funext x
    exact TestFunction.lineDerivCLM_apply_of_le le_top
  have hdef : h2TestFunctional ha φ z =
      ⟪TauCeti.testFunctionLp (mu := volume) (Omega := omega01) 2 (testFunDeriv φ),
        z.fst.deriv⟫_ℝ + ⟪(H1InvWeight.ofTestFunction ha φ).toL2Inv, z.snd⟫_ℝ := by
    unfold h2TestFunctional
    simp [H1InvWeight.derivL_apply]
  have h1 : ⟪TauCeti.testFunctionLp (mu := volume) (Omega := omega01) 2 (testFunDeriv φ),
      z.fst.deriv⟫_ℝ = ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (z.fst.deriv : ℝ → ℝ) x := by
    rw [MeasureTheory.L2.inner_def, ← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
      (TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := omega01) 2
        (testFunDeriv φ))] with x hx hmem
    rw [hx hmem, congrFun hdφ x]
    simp [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]
  have h2 : ⟪(H1InvWeight.ofTestFunction ha φ).toL2Inv, z.snd⟫_ℝ =
      ∫ x, (φ : ℝ → ℝ) x • ((z.snd : ℝ → ℝ) x / a x) := by
    rw [ha.inner_eq_integral, ← TauCeti.setIntegral_smul_eq_integral_smul]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
      (H1InvWeight.ofTestFunction_toL2Inv_ae_volume ha φ)] with x hx hmem
    rw [hx hmem, smul_eq_mul, mul_div_assoc]
  rw [hdef, h1, h2]

private theorem mem_h2InvWeightSubmodule_iff_testFunctional {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (z : H2InvJet a) :
    z ∈ h2InvWeightSubmodule a ↔ ∀ φ : 𝓓(omega01, ℝ), h2TestFunctional ha φ z = 0 := by
  rw [mem_h2InvWeightSubmodule_iff ha, TauCeti.hasWeakLineDerivOn_iff_testFunction]
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hloc1 : LocallyIntegrableOn (z.fst.deriv : ℝ → ℝ) omega01 volume :=
    IntegrableOn.locallyIntegrableOn ((Lp.memLp z.fst.deriv).integrable (by norm_num))
  have hloc2 : LocallyIntegrableOn (fun x ↦ (z.snd : ℝ → ℝ) x / a x) omega01 volume :=
    ha.locallyIntegrableOn_div z.snd
  constructor
  · intro ⟨_, _, _, hφ⟩ φ
    rw [h2TestFunctional_apply ha φ z, hφ φ, neg_add_cancel]
  · intro hφ
    refine ⟨inferInstance, hloc1, hloc2, fun φ ↦ ?_⟩
    exact add_eq_zero_iff_eq_neg.mp ((h2TestFunctional_apply ha φ z).symm.trans (hφ φ))

/-- Construct an element of $H^2_{1/a}(0,1)$ from $u \in H^1_{1/a}(0,1)$ and
$w = a u_{xx} \in L^2_{1/a}(0,1)$ satisfying the weak second-derivative identity. -/
def mk {a : ℝ → ℝ} (u : H1InvWeight a) (w : L2InvWeight a)
    (hw : TauCeti.HasWeakLineDerivOn volume omega01 (u.deriv : ℝ → ℝ)
      (fun x ↦ (w : ℝ → ℝ) x / a x) 1) : H2InvWeight a :=
  (⟨WithLp.toLp 2 (u, w), ⟨w, Filter.EventuallyEq.rfl, hw⟩⟩ : h2InvWeightSubmodule a)

@[simp]
theorem toH1Inv_mk {a : ℝ → ℝ} (u : H1InvWeight a) (w : L2InvWeight a)
    (hw : TauCeti.HasWeakLineDerivOn volume omega01 (u.deriv : ℝ → ℝ)
      (fun x ↦ (w : ℝ → ℝ) x / a x) 1) :
    (mk u w hw).toH1Inv = u := by
  unfold toH1Inv toH1InvL mk
  rfl

@[simp]
theorem aSecondDeriv_mk {a : ℝ → ℝ} (u : H1InvWeight a) (w : L2InvWeight a)
    (hw : TauCeti.HasWeakLineDerivOn volume omega01 (u.deriv : ℝ → ℝ)
      (fun x ↦ (w : ℝ → ℝ) x / a x) 1) :
    (mk u w hw).aSecondDeriv = w := by
  unfold aSecondDeriv aSecondDerivL mk
  rfl

@[simp]
theorem toL2Inv_mk {a : ℝ → ℝ} (u : H1InvWeight a) (w : L2InvWeight a)
    (hw : TauCeti.HasWeakLineDerivOn volume omega01 (u.deriv : ℝ → ℝ)
      (fun x ↦ (w : ℝ → ℝ) x / a x) 1) :
    (mk u w hw).toL2Inv = u.toL2Inv := by
  unfold toL2Inv
  rw [toH1Inv_mk]

@[simp]
theorem deriv_mk {a : ℝ → ℝ} (u : H1InvWeight a) (w : L2InvWeight a)
    (hw : TauCeti.HasWeakLineDerivOn volume omega01 (u.deriv : ℝ → ℝ)
      (fun x ↦ (w : ℝ → ℝ) x / a x) 1) :
    (mk u w hw).deriv = u.deriv := by
  unfold deriv
  rw [toH1Inv_mk]

theorem isClosed {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    IsClosed (h2InvWeightSubmodule a : Set (H2InvJet a)) := by
  have heq : (h2InvWeightSubmodule a : Set (H2InvJet a)) =
      ⋂ φ : 𝓓(omega01, ℝ), (h2TestFunctional ha φ) ⁻¹' {0} := by
    ext z
    simp [mem_h2InvWeightSubmodule_iff_testFunctional ha z]
  rw [heq]
  exact isClosed_iInter fun φ ↦ isClosed_singleton.preimage (h2TestFunctional ha φ).continuous

theorem completeSpace {a : ℝ → ℝ} (ha : IsDegenerateWeight a) : CompleteSpace (H2InvWeight a) := by
  let : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  exact (isClosed ha).completeSpace_coe

/-! ### Test-function embedding into $H^2_{1/a}(0,1)$ and density -/

private theorem memLp_invWeight_a_mul_testFun {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (ψ : 𝓓(omega01, ℝ)) :
    MemLp (fun x ↦ a x * (ψ : ℝ → ℝ) x) 2 (invWeightMeasure a) := by
  let a_ψ : ℝ → ℝ := fun x ↦ a x * (ψ : ℝ → ℝ) x
  have hsupp_a : tsupport a_ψ ⊆ tsupport (ψ : ℝ → ℝ) := tsupport_mul_subset_right
  have hKc : IsCompact (tsupport a_ψ) :=
    ψ.hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport a_ψ) hsupp_a
  have hKsub : tsupport a_ψ ⊆ Set.Ioo 0 1 := hsupp_a.trans ψ.tsupport_subset
  have hmem_vol : MemLp a_ψ 2 (volume.restrict (Set.Ioo 0 1)) := by
    have hcont : ContinuousOn a_ψ (Set.Icc 0 1) := ha.continuousOn.mul ψ.continuous.continuousOn
    have hmeas : AEStronglyMeasurable a_ψ (volume.restrict (Set.Ioo 0 1)) :=
      (hcont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
      (⟨0, left_mem_Icc.mpr zero_le_one⟩ : (Set.Icc (0 : ℝ) 1).Nonempty) hcont.norm
    have hconst : MemLp (fun _ : ℝ ↦ ‖a_ψ x₀‖) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
      exact memLp_const _
    exact hconst.mono hmeas (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_of_nonneg (norm_nonneg (a_ψ x₀))]
      exact hx₀ (Ioo_subset_Icc_self hx))
  exact ha.memLp_two_invWeight_of_tsupport_subset hmem_vol hKc hKsub

private def ofTestFunctionFun {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (φ : 𝓓(omega01, ℝ)) :
    H2InvWeight a :=
  let φ1 : H1InvWeight a := H1InvWeight.ofTestFunction ha φ
  let dφ : 𝓓(omega01, ℝ) := testFunDeriv φ
  let ddφ : 𝓓(omega01, ℝ) := testFunDeriv dφ
  let hmem_inv := memLp_invWeight_a_mul_testFun ha ddφ
  let wL2 : L2InvWeight a := hmem_inv.toLp (fun x ↦ a x * (ddφ : ℝ → ℝ) x)
  have hd1 : (φ1.deriv : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)] (dφ : ℝ → ℝ) := by
    change ((H1InvWeight.ofTestFunction ha φ).deriv : ℝ → ℝ) =ᵐ[_] (dφ : ℝ → ℝ)
    rw [H1InvWeight.ofTestFunction_deriv, TauCeti.W1p.gradient_ofTestFunctionₗ]
    filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume)
      (Omega := omega01) 2 φ] with x hx
    rw [hx]
    have hgr : gradient (φ : ℝ → ℝ) x = _root_.deriv (φ : ℝ → ℝ) x := gradient_eq_deriv'
    have hline : lineDeriv ℝ (φ : ℝ → ℝ) x 1 = _root_.deriv (φ : ℝ → ℝ) x := by simp
    have hcoe := TestFunction.lineDerivCLM_apply_of_le (n := (⊤ : ℕ∞))
      (k := (⊤ : ℕ∞)) le_top (𝕜 := ℝ) (v := (1 : ℝ)) (f := φ) (x := x)
    change gradient (φ : ℝ → ℝ) x = dφ x
    rw [hgr, ← hline, ← hcoe]
  have hd2 : (fun x ↦ (wL2 : ℝ → ℝ) x / a x) =ᵐ[volume.restrict (Set.Ioo 0 1)]
      (ddφ : ℝ → ℝ) := by
    have hcoe := ha.ae_invWeightMeasure_iff.mp hmem_inv.coeFn_toLp
    filter_upwards [hcoe, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hx]
    exact mul_div_cancel_left₀ _ (ha.pos x hmem).ne'
  have hweak : TauCeti.HasWeakLineDerivOn volume omega01 (dφ : ℝ → ℝ) (ddφ : ℝ → ℝ) 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (dφ.continuous.locallyIntegrable.locallyIntegrableOn _)
      (ddφ.continuous.locallyIntegrable.locallyIntegrableOn _) fun x _ ↦ ?_
    have hdiff : DifferentiableAt ℝ (dφ : ℝ → ℝ) x :=
      dφ.contDiff.differentiable (by simp) x
    have hcoe := TestFunction.lineDerivCLM_apply_of_le (n := (⊤ : ℕ∞))
      (k := (⊤ : ℕ∞)) le_top (𝕜 := ℝ) (v := (1 : ℝ)) (f := dφ) (x := x)
    change HasLineDerivAt ℝ (dφ : ℝ → ℝ) (ddφ x) x 1
    rw [hcoe]
    simpa using hdiff.hasDerivAt.hasFDerivAt.hasLineDerivAt 1
  mk φ1 wL2 ((hweak.congr_ae hd1.symm).congr_ae_deriv hd2.symm)

private theorem ofTestFunctionFun_toH1Inv {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (φ : 𝓓(omega01, ℝ)) :
    (ofTestFunctionFun ha φ).toH1Inv = H1InvWeight.ofTestFunction ha φ := by
  unfold ofTestFunctionFun
  exact toH1Inv_mk _ _ _

private theorem ofTestFunctionFun_aSecondDeriv_ae {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (φ : 𝓓(omega01, ℝ)) :
    ((ofTestFunctionFun ha φ).aSecondDeriv : ℝ → ℝ) =ᵐ[invWeightMeasure a]
      fun x ↦ a x * (testFunDeriv (testFunDeriv φ) : ℝ → ℝ) x := by
  unfold ofTestFunctionFun
  rw [aSecondDeriv_mk]
  exact (memLp_invWeight_a_mul_testFun ha (testFunDeriv (testFunDeriv φ))).coeFn_toLp

/-- Embedding of $\mathcal{D}(0,1)$ into $H^2_{1/a}(0,1)$. -/
def ofTestFunction {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    𝓓(omega01, ℝ) →ₗ[ℝ] H2InvWeight a where
  toFun := ofTestFunctionFun ha
  map_add' φ ψ := by
    apply eq_of_toH1Inv ha
    rw [toH1Inv_add, ofTestFunctionFun_toH1Inv, ofTestFunctionFun_toH1Inv,
      ofTestFunctionFun_toH1Inv, map_add]
  map_smul' c φ := by
    apply eq_of_toH1Inv ha
    rw [toH1Inv_smul, ofTestFunctionFun_toH1Inv, ofTestFunctionFun_toH1Inv,
      RingHom.id_apply, map_smul]

theorem ofTestFunction_toH1Inv {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (φ : 𝓓(omega01, ℝ)) :
    (ofTestFunction ha φ).toH1Inv = H1InvWeight.ofTestFunction ha φ :=
  ofTestFunctionFun_toH1Inv ha φ

theorem ofTestFunction_aSecondDeriv_ae {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (φ : 𝓓(omega01, ℝ)) :
    ((ofTestFunction ha φ).aSecondDeriv : ℝ → ℝ) =ᵐ[invWeightMeasure a]
      fun x ↦ a x * (TestFunction.lineDerivCLM (n := (⊤ : ℕ∞)) (k := (⊤ : ℕ∞)) ℝ (1 : ℝ)
        (TestFunction.lineDerivCLM (n := (⊤ : ℕ∞)) (k := (⊤ : ℕ∞)) ℝ (1 : ℝ) φ) : ℝ → ℝ) x :=
  ofTestFunctionFun_aSecondDeriv_ae ha φ

theorem denseRange_toL2Inv {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    DenseRange (toL2InvL (a := a)) := by
  have hcoe : (LinearMap.range (toL2InvL (a := a) : H2InvWeight a →ₗ[ℝ] L2InvWeight a) :
      Set (L2InvWeight a)) = Set.range (toL2InvL (a := a)) := by
    rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  rw [DenseRange, ← hcoe, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  apply Lp.ext
  have hzero_vol : ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), (f : ℝ → ℝ) x = 0 := by
    have hdiv_zero : ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), (f : ℝ → ℝ) x / a x = 0 := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (ha.locallyIntegrableOn_div f) fun g hg hgc hgs ↦ ?_
      let φ : 𝓓(omega01, ℝ) := ⟨g, hg, hgc, hgs⟩
      have hinner : ⟪(ofTestFunction ha φ).toL2Inv, f⟫_ℝ = 0 :=
        hf _ ⟨ofTestFunction ha φ, toL2InvL_apply _⟩
      have hto : (ofTestFunction ha φ).toL2Inv = (H1InvWeight.ofTestFunction ha φ).toL2Inv := by
        unfold toL2Inv
        rw [ofTestFunction_toH1Inv]
      rw [hto, ha.inner_eq_integral] at hinner
      calc ∫ x, g x • ((f : ℝ → ℝ) x / a x)
          = ∫ x in Set.Ioo 0 1, g x * ((f : ℝ → ℝ) x / a x) := by
            rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
            congr 1
            ext x
            by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
            · simp [hx, smul_eq_mul]
            · have hg0 : g x = 0 := by
                by_contra hne
                exact hx (hgs (subset_tsupport g hne))
              simp [hx, hg0]
        _ = ∫ x in Set.Ioo 0 1,
              ((H1InvWeight.ofTestFunction ha φ).toL2Inv : ℝ → ℝ) x * (f : ℝ → ℝ) x / a x := by
            refine setIntegral_congr_ae measurableSet_Ioo ?_
            filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
              (H1InvWeight.ofTestFunction_toL2Inv_ae_volume ha φ)] with x hx hmem
            rw [hx hmem]
            change g x * ((f : ℝ → ℝ) x / a x) = g x * (f : ℝ → ℝ) x / a x
            ring
        _ = 0 := hinner
    filter_upwards [hdiv_zero, ae_restrict_mem measurableSet_Ioo] with x hdx hx
    exact (div_eq_zero_iff.mp hdx).resolve_right (ha.pos x hx).ne'
  have hzero_inv : (f : ℝ → ℝ) =ᵐ[invWeightMeasure a] (0 : ℝ → ℝ) :=
    ha.ae_invWeightMeasure_iff.mpr hzero_vol
  exact hzero_inv.trans (Lp.coeFn_zero ℝ 2 (invWeightMeasure a)).symm

/-! ### Green's formula (Lemma L174) -/

theorem integrableOn_secondDeriv_mul_continuousRep {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (u : H2InvWeight a) (v : H1InvWeight a) :
    IntegrableOn (fun x ↦ u.secondDeriv x * v.continuousRep (projIcc 0 1 zero_le_one x))
      (Set.Ioo 0 1) := by
  have hint : Integrable (fun x ↦ ⟪(u.aSecondDeriv : ℝ → ℝ) x, (v.toL2Inv : ℝ → ℝ) x⟫_ℝ)
      (invWeightMeasure a) :=
    MeasureTheory.L2.integrable_inner u.aSecondDeriv v.toL2Inv
  have hint' : Integrable (fun x ↦ ⟪(u.aSecondDeriv : ℝ → ℝ) x, (v.toL2Inv : ℝ → ℝ) x⟫_ℝ)
      ((volume.restrict (Set.Ioo 0 1)).withDensity (fun x ↦ ENNReal.ofReal (a x)⁻¹)) := by
    rw [← invWeightMeasure_def]
    exact hint
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (a x)⁻¹) (volume.restrict (Set.Ioo 0 1)) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable ha.aemeasurable_inv
  have hflt : ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), ENNReal.ofReal (a x)⁻¹ < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hint_vol : Integrable (fun x ↦ (ENNReal.ofReal (a x)⁻¹).toReal •
      ⟪(u.aSecondDeriv : ℝ → ℝ) x, (v.toL2Inv : ℝ → ℝ) x⟫_ℝ)
      (volume.restrict (Set.Ioo 0 1)) :=
    (integrable_withDensity_iff_integrable_smul₀' hmeas hflt).mp hint'
  refine hint_vol.congr ?_
  filter_upwards [v.value_ae_eq_continuousRep ha, ae_restrict_mem measurableSet_Ioo]
    with x hv hx
  have hnn : 0 ≤ (a x)⁻¹ := (inv_pos.mpr (ha.pos x hx)).le
  rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, real_inner_eq_re_inner, RCLike.re_to_real]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [← hv]
  unfold secondDeriv
  ring

theorem integral_secondDeriv_mul_eq_inner_aSecondDeriv {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (u : H2InvWeight a) (v : H1InvWeight a) :
    ∫ x in Set.Ioo 0 1, u.secondDeriv x * v.continuousRep (projIcc 0 1 zero_le_one x) =
      ⟪u.aSecondDeriv, v.toL2Inv⟫_ℝ := by
  rw [ha.inner_eq_integral]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
    (v.value_ae_eq_continuousRep ha)] with x hx hmem
  rw [← hx hmem]
  unfold secondDeriv
  ring

private theorem interval_ibp_interior {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (u : H2InvWeight a) (v : H1InvWeight a)
    {ux_rep : ℝ → ℝ}
    (hux_ae : (u.deriv : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)] ux_rep)
    (hux_cont : ∀ {c d : ℝ}, 0 < c → c ≤ d → d < 1 → ContinuousOn ux_rep (Set.Icc c d))
    {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (hd : d < 1) :
    ∫ x in c..d, (u.secondDeriv x * v.continuousRep (projIcc 0 1 zero_le_one x) +
        (u.deriv : ℝ → ℝ) x * (v.deriv : ℝ → ℝ) x) =
      ux_rep d * v.continuousRep ⟨d, ⟨hc.le.trans hcd, hd.le⟩⟩ -
        ux_rep c * v.continuousRep ⟨c, ⟨hc.le, hcd.trans hd.le⟩⟩ := by
  have hsub_oo : Set.Ioo c d ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo hc.le hd.le
  have hsub_cc : Set.Icc c d ⊆ Set.Ioo 0 1 := Set.Icc_subset_Ioo hc hd
  have hu_weak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo c d, isOpen_Ioo⟩
      (u.deriv : ℝ → ℝ) u.secondDeriv 1 :=
    (u.hasWeakLineDerivOn_deriv ha).mono (Ω' := ⟨Set.Ioo c d, isOpen_Ioo⟩) hsub_oo
  have hsec_int : IntegrableOn u.secondDeriv (Set.Ioo c d) :=
    (((u.hasWeakLineDerivOn_deriv ha).locallyIntegrableOn_deriv.mono_set
      hsub_cc).integrableOn_isCompact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hux_ae_cd : (u.deriv : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo c d)] ux_rep :=
    hux_ae.filter_mono (ae_mono (Measure.restrict_mono hsub_oo le_rfl))
  have hux_ac : AbsolutelyContinuousOnInterval ux_rep c d :=
    hu_weak.absolutelyContinuousOnInterval hsec_int (hux_cont hc hcd hd) hux_ae_cd hcd
  have hux_deriv : ∀ᵐ x, x ∈ Set.uIoc c d → HasDerivAt ux_rep (u.secondDeriv x) x :=
    hu_weak.ae_hasDerivAt ((hux_cont hc hcd hd).mono Set.Ioo_subset_Icc_self) hux_ae_cd hcd
  have hv_weak_01 : TauCeti.HasWeakLineDerivOn volume omega01
      (TauCeti.W1p.value (v.toW1p0 : TauCeti.W1p volume omega01 2)) (v.deriv : ℝ → ℝ) 1 := by
    have hv := (TauCeti.W1p.hasWeakFDerivOn
      (v.toW1p0 : TauCeti.W1p volume omega01 2)).hasWeakLineDerivOn (1 : ℝ)
    simpa [v.toW1p0_gradient] using hv
  have hv_weak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo c d, isOpen_Ioo⟩
      (TauCeti.W1p.value (v.toW1p0 : TauCeti.W1p volume omega01 2)) (v.deriv : ℝ → ℝ) 1 :=
    hv_weak_01.mono (Ω' := ⟨Set.Ioo c d, isOpen_Ioo⟩) hsub_oo
  have hv_int : IntegrableOn (v.deriv : ℝ → ℝ) (Set.Ioo c d) := by
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
    exact ((Lp.memLp v.deriv).integrable (by norm_num)).mono_measure
      (Measure.restrict_mono hsub_oo le_rfl)
  let v_rep : ℝ → ℝ := fun x ↦ v.continuousRep (projIcc 0 1 zero_le_one x)
  have hv_rep_cont : ContinuousOn v_rep (Set.Icc c d) :=
    (v.continuousRep.continuous.comp continuous_projIcc).continuousOn
  have hv_rep_ae_01 : (TauCeti.W1p.value (v.toW1p0 : TauCeti.W1p volume omega01 2) : ℝ → ℝ)
      =ᵐ[volume.restrict (Set.Ioo 0 1)] v_rep := by
    filter_upwards [v.toL2Inv_ae_eq_value ha, v.value_ae_eq_continuousRep ha] with x h1 h2
    exact h1.symm.trans h2
  have hv_rep_ae : (TauCeti.W1p.value (v.toW1p0 : TauCeti.W1p volume omega01 2) : ℝ → ℝ)
      =ᵐ[volume.restrict (Set.Ioo c d)] v_rep :=
    hv_rep_ae_01.filter_mono (ae_mono (Measure.restrict_mono hsub_oo le_rfl))
  have hv_ac : AbsolutelyContinuousOnInterval v_rep c d :=
    hv_weak.absolutelyContinuousOnInterval hv_int hv_rep_cont hv_rep_ae hcd
  have hv_deriv : ∀ᵐ x, x ∈ Set.uIoc c d → HasDerivAt v_rep ((v.deriv : ℝ → ℝ) x) x :=
    hv_weak.ae_hasDerivAt (hv_rep_cont.mono Set.Ioo_subset_Icc_self) hv_rep_ae hcd
  have hibp := hux_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hv_ac hux_deriv hv_deriv
  have hint1 : IntervalIntegrable (fun x ↦ u.secondDeriv x * v_rep x) volume c d :=
    ((integrableOn_secondDeriv_mul_continuousRep ha u v).mono_set
      (by rw [Set.uIcc_of_le hcd]; exact hsub_cc)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun x ↦ (u.deriv : ℝ → ℝ) x * (v.deriv : ℝ → ℝ) x)
      volume c d := by
    have huv : IntegrableOn (fun x ↦ (u.deriv : ℝ → ℝ) x * (v.deriv : ℝ → ℝ) x) (Set.Ioo 0 1) := by
      refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) u.deriv v.deriv).congr ?_
      filter_upwards with x
      simp [RCLike.inner_apply, conj_trivial, mul_comm]
    exact (huv.mono_set (by rw [Set.uIcc_of_le hcd]; exact hsub_cc)).intervalIntegrable
  have hint_rep : ∫ x in c..d, ux_rep x * (v.deriv : ℝ → ℝ) x =
      ∫ x in c..d, (u.deriv : ℝ → ℝ) x * (v.deriv : ℝ → ℝ) x := by
    refine intervalIntegral.integral_congr_ae ?_
    have h1 := (ae_restrict_iff' measurableSet_Ioo).mp hux_ae_cd
    filter_upwards [h1, volume.ae_ne d] with x hx hxd hmem
    rw [Set.uIoc_of_le hcd] at hmem
    rw [hx ⟨hmem.1, lt_of_le_of_ne hmem.2 hxd⟩]
  rw [intervalIntegral.integral_add hint1 hint2, ← hint_rep, hibp]
  have hvd : v_rep d = v.continuousRep ⟨d, ⟨hc.le.trans hcd, hd.le⟩⟩ := by
    simp [v_rep, projIcc_of_mem zero_le_one ⟨hc.le.trans hcd, hd.le⟩]
  have hvc : v_rep c = v.continuousRep ⟨c, ⟨hc.le, hcd.trans hd.le⟩⟩ := by
    simp [v_rep, projIcc_of_mem zero_le_one ⟨hc.le, hcd.trans hd.le⟩]
  rw [hvd, hvc]
  ring

private theorem boundary_vanish_left {a : ℝ → ℝ} (_ha : IsDegenerateWeight a)
    (u : H2InvWeight a) (v : H1InvWeight a)
    {ux_rep : ℝ → ℝ}
    (hux_ae : (u.deriv : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)] ux_rep)
    {g : ℝ → ℝ}
    (hlim_val : Tendsto (fun c ↦ ux_rep c * v.continuousRep (projIcc 0 1 zero_le_one c))
      (𝓝[>] 0) (𝓝 (ux_rep (1 / 2) * v.continuousRep ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ -
        ∫ x in Set.Ioo 0 (1 / 2), g x))) :
    ux_rep (1 / 2) * v.continuousRep ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ -
      ∫ x in Set.Ioo 0 (1 / 2), g x = 0 := by
  set L₀ : ℝ := ux_rep (1 / 2) * v.continuousRep ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ -
    ∫ x in Set.Ioo 0 (1 / 2), g x
  by_contra hL0
  have hhalf_pos : 0 < |L₀| / 2 := half_pos (abs_pos.mpr hL0)
  obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhdsWithin_iff.mp
    (Metric.tendsto_nhds.mp hlim_val (|L₀| / 2) hhalf_pos)
  let δ' : ℝ := min (δ / 2) (1 / 2)
  have hδ'pos : 0 < δ' := lt_min (half_pos hδpos) (by norm_num)
  have hδ'1 : δ' ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let C : ℝ := ‖v.deriv‖ ^ 2 * ‖u.deriv‖ ^ 2 + 1
  have hCpos : 0 < C := by positivity
  let r : ℝ := δ' * Real.exp (-(C / (|L₀| / 2) ^ 2))
  have hexp_lt : Real.exp (-(C / (|L₀| / 2) ^ 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hCpos (sq_pos_of_pos hhalf_pos)))
  have hrpos : 0 < r := mul_pos hδ'pos (Real.exp_pos _)
  have hrlt : r < δ' := mul_lt_of_lt_one_right hδ'pos hexp_lt
  have hpt : ∀ x ∈ Set.Ioo r δ',
      (|L₀| / 2) ^ 2 * x⁻¹ ≤ ‖v.deriv‖ ^ 2 * (ux_rep x) ^ 2 := by
    intro x hx
    have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hrpos.trans hx.1, hx.2.trans_le hδ'1⟩
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx01
    have hmem_ball : x ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 := by
      refine ⟨?_, hx01.1⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx01.1]
      exact hx.2.trans_le ((min_le_left _ _).trans_lt (half_lt_self hδpos)).le
    have hclose : |ux_rep x * v.continuousRep (projIcc 0 1 zero_le_one x) - L₀| < |L₀| / 2 := by
      simpa only [Set.mem_ofPred_eq, Real.dist_eq] using hδball hmem_ball
    have hge : |L₀| / 2 ≤ |ux_rep x * v.continuousRep (projIcc 0 1 zero_le_one x)| := by
      have h1 : |L₀| - |ux_rep x * v.continuousRep (projIcc 0 1 zero_le_one x)| ≤
          |ux_rep x * v.continuousRep (projIcc 0 1 zero_le_one x) - L₀| := by
        simpa only [abs_sub_comm] using
          abs_sub_abs_le_abs_sub L₀ (ux_rep x * v.continuousRep (projIcc 0 1 zero_le_one x))
      linarith
    have hv_bd : |v.continuousRep (projIcc 0 1 zero_le_one x)| ≤ Real.sqrt x * ‖v.deriv‖ := by
      rw [projIcc_of_mem zero_le_one hxIcc]
      exact v.abs_continuousRep_le_sqrt_mul_norm_deriv hxIcc
    have hsq : (|L₀| / 2) ^ 2 ≤ (ux_rep x) ^ 2 * (x * ‖v.deriv‖ ^ 2) := by
      have hsq1 : (|L₀| / 2) ^ 2 ≤
          |ux_rep x * v.continuousRep (projIcc 0 1 zero_le_one x)| ^ 2 :=
        pow_le_pow_left₀ hhalf_pos.le hge 2
      rw [sq_abs, mul_pow] at hsq1
      have hsq2 : (v.continuousRep (projIcc 0 1 zero_le_one x)) ^ 2 ≤ x * ‖v.deriv‖ ^ 2 := by
        rw [← sq_abs]
        calc |v.continuousRep (projIcc 0 1 zero_le_one x)| ^ 2
            ≤ (Real.sqrt x * ‖v.deriv‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hv_bd 2
          _ = x * ‖v.deriv‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hxIcc.1]
      exact hsq1.trans (mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _))
    have hxpos : 0 < x := hx01.1
    refine le_of_mul_le_mul_left ?_ hxpos
    calc x * ((|L₀| / 2) ^ 2 * x⁻¹) = (|L₀| / 2) ^ 2 := by field_simp [hxpos.ne']
      _ ≤ (ux_rep x) ^ 2 * (x * ‖v.deriv‖ ^ 2) := hsq
      _ = x * (‖v.deriv‖ ^ 2 * (ux_rep x) ^ 2) := by ring
  have hlog : ∫ x in Set.Ioo r δ', (|L₀| / 2) ^ 2 * x⁻¹ = C := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hrlt.le,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hrpos hδ'pos]
    have hdiv : δ' / r = Real.exp (C / (|L₀| / 2) ^ 2) := by
      simp only [r]
      rw [div_mul_eq_div_div, div_self hδ'pos.ne', one_div, Real.exp_neg, inv_inv]
    rw [hdiv, Real.log_exp]
    field_simp [hhalf_pos.ne']
  have hsub : Set.Ioo r δ' ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo hrpos.le hδ'1
  have hmem_u : IntegrableOn (fun x ↦ (u.deriv : ℝ → ℝ) x ^ 2) (Set.Ioo 0 1) := by
    simpa [IntegrableOn, Real.norm_eq_abs, sq_abs] using
      (Lp.memLp u.deriv).integrable_norm_pow two_ne_zero
  have hrhs_int : IntegrableOn (fun x ↦ ‖v.deriv‖ ^ 2 * (ux_rep x) ^ 2) (Set.Ioo r δ') := by
    have hux_sq : IntegrableOn (fun x ↦ (ux_rep x) ^ 2) (Set.Ioo r δ') := by
      refine (hmem_u.mono_set hsub).congr_fun_ae ?_
      filter_upwards [hux_ae.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))]
        with x hx
      rw [hx]
    exact hux_sq.const_mul _
  have hlhs_int : IntegrableOn (fun x ↦ (|L₀| / 2) ^ 2 * x⁻¹) (Set.Ioo r δ') := by
    have hinv_int : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume r δ' :=
      (continuousOn_inv₀.mono fun x hx ↦ by
        rw [Set.uIcc_of_le hrlt.le] at hx
        exact (hrpos.trans_le hx.1).ne').intervalIntegrable
    exact (hinv_int.1.mono_set Set.Ioo_subset_Ioc_self).const_mul _
  have hle1 : ∫ x in Set.Ioo r δ', (|L₀| / 2) ^ 2 * x⁻¹ ≤
      ∫ x in Set.Ioo r δ', ‖v.deriv‖ ^ 2 * (ux_rep x) ^ 2 :=
    setIntegral_mono_on hlhs_int hrhs_int measurableSet_Ioo hpt
  have hle2 : ∫ x in Set.Ioo r δ', ‖v.deriv‖ ^ 2 * (ux_rep x) ^ 2 ≤
      ‖v.deriv‖ ^ 2 * ‖u.deriv‖ ^ 2 := by
    rw [MeasureTheory.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hcon : ∫ x in Set.Ioo r δ', (ux_rep x) ^ 2 =
        ∫ x in Set.Ioo r δ', (u.deriv : ℝ → ℝ) x ^ 2 := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
        (hux_ae.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))] with x hx hmem
      rw [hx hmem]
    rw [hcon]
    calc ∫ x in Set.Ioo r δ', (u.deriv : ℝ → ℝ) x ^ 2
        ≤ ∫ x in Set.Ioo 0 1, (u.deriv : ℝ → ℝ) x ^ 2 :=
          setIntegral_mono_set hmem_u (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall hsub)
      _ = ‖u.deriv‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
          refine setIntegral_congr_ae measurableSet_Ioo ?_
          filter_upwards with x _
          simp [sq]
  linarith [hlog, hle1, hle2]

private theorem boundary_vanish_right {a : ℝ → ℝ} (_ha : IsDegenerateWeight a)
    (u : H2InvWeight a) (v : H1InvWeight a)
    {ux_rep : ℝ → ℝ}
    (hux_ae : (u.deriv : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)] ux_rep)
    {g : ℝ → ℝ}
    (hlim_val : Tendsto (fun d ↦ ux_rep d * v.continuousRep (projIcc 0 1 zero_le_one d))
      (𝓝[<] 1) (𝓝 (ux_rep (1 / 2) * v.continuousRep ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ +
        ∫ x in Set.Ioo (1 / 2) 1, g x))) :
    ux_rep (1 / 2) * v.continuousRep ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ +
      ∫ x in Set.Ioo (1 / 2) 1, g x = 0 := by
  set L₁ : ℝ := ux_rep (1 / 2) * v.continuousRep ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ +
    ∫ x in Set.Ioo (1 / 2) 1, g x
  by_contra hL1
  have hhalf_pos : 0 < |L₁| / 2 := half_pos (abs_pos.mpr hL1)
  obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhdsWithin_iff.mp
    (Metric.tendsto_nhds.mp hlim_val (|L₁| / 2) hhalf_pos)
  let δ' : ℝ := min (δ / 2) (1 / 2)
  have hδ'pos : 0 < δ' := lt_min (half_pos hδpos) (by norm_num)
  have hδ'1 : δ' ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let C : ℝ := ‖v.deriv‖ ^ 2 * ‖u.deriv‖ ^ 2 + 1
  have hCpos : 0 < C := by positivity
  let r : ℝ := δ' * Real.exp (-(C / (|L₁| / 2) ^ 2))
  have hexp_lt : Real.exp (-(C / (|L₁| / 2) ^ 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hCpos (sq_pos_of_pos hhalf_pos)))
  have hrpos : 0 < r := mul_pos hδ'pos (Real.exp_pos _)
  have hrlt : r < δ' := mul_lt_of_lt_one_right hδ'pos hexp_lt
  have hpt : ∀ x ∈ Set.Ioo (1 - δ') (1 - r),
      (|L₁| / 2) ^ 2 * (1 - x)⁻¹ ≤ ‖v.deriv‖ ^ 2 * (ux_rep x) ^ 2 := by
    intro x hx
    have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1, hδ'1], by linarith [hx.2, hrpos]⟩
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx01
    have hmem_ball : x ∈ Metric.ball (1 : ℝ) δ ∩ Set.Iio 1 := by
      refine ⟨?_, hx01.2⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hx01.2)]
      have h1 : 1 - x < δ' := by linarith [hx.1]
      exact h1.trans_le ((min_le_left _ _).trans_lt (half_lt_self hδpos)).le
    have hclose : |ux_rep x * v.continuousRep (projIcc 0 1 zero_le_one x) - L₁| < |L₁| / 2 := by
      simpa only [Set.mem_ofPred_eq, Real.dist_eq] using hδball hmem_ball
    have hge : |L₁| / 2 ≤ |ux_rep x * v.continuousRep (projIcc 0 1 zero_le_one x)| := by
      have h1 : |L₁| - |ux_rep x * v.continuousRep (projIcc 0 1 zero_le_one x)| ≤
          |ux_rep x * v.continuousRep (projIcc 0 1 zero_le_one x) - L₁| := by
        simpa only [abs_sub_comm] using
          abs_sub_abs_le_abs_sub L₁ (ux_rep x * v.continuousRep (projIcc 0 1 zero_le_one x))
      linarith
    have hv_bd : |v.continuousRep (projIcc 0 1 zero_le_one x)| ≤
        Real.sqrt (1 - x) * ‖v.deriv‖ := by
      rw [projIcc_of_mem zero_le_one hxIcc]
      exact v.abs_continuousRep_le_sqrt_one_sub_mul_norm_deriv hxIcc
    have hsq : (|L₁| / 2) ^ 2 ≤ (ux_rep x) ^ 2 * ((1 - x) * ‖v.deriv‖ ^ 2) := by
      have hsq1 : (|L₁| / 2) ^ 2 ≤
          |ux_rep x * v.continuousRep (projIcc 0 1 zero_le_one x)| ^ 2 :=
        pow_le_pow_left₀ hhalf_pos.le hge 2
      rw [sq_abs, mul_pow] at hsq1
      have hsq2 : (v.continuousRep (projIcc 0 1 zero_le_one x)) ^ 2 ≤
          (1 - x) * ‖v.deriv‖ ^ 2 := by
        rw [← sq_abs]
        calc |v.continuousRep (projIcc 0 1 zero_le_one x)| ^ 2
            ≤ (Real.sqrt (1 - x) * ‖v.deriv‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hv_bd 2
          _ = (1 - x) * ‖v.deriv‖ ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hxIcc.2)]
      exact hsq1.trans (mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _))
    have h1xpos : 0 < 1 - x := sub_pos.mpr hx01.2
    refine le_of_mul_le_mul_left ?_ h1xpos
    calc (1 - x) * ((|L₁| / 2) ^ 2 * (1 - x)⁻¹) = (|L₁| / 2) ^ 2 := by
          field_simp [h1xpos.ne']
      _ ≤ (ux_rep x) ^ 2 * ((1 - x) * ‖v.deriv‖ ^ 2) := hsq
      _ = (1 - x) * (‖v.deriv‖ ^ 2 * (ux_rep x) ^ 2) := by ring
  have hlog : ∫ x in Set.Ioo (1 - δ') (1 - r), (|L₁| / 2) ^ 2 * (1 - x)⁻¹ = C := by
    have hlt_lr : 1 - δ' ≤ 1 - r := by linarith
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt_lr,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left (fun y ↦ y⁻¹) 1]
    simp only [sub_sub_cancel]
    rw [integral_inv_of_pos hrpos hδ'pos]
    have hdiv : δ' / r = Real.exp (C / (|L₁| / 2) ^ 2) := by
      simp only [r]
      rw [div_mul_eq_div_div, div_self hδ'pos.ne', one_div, Real.exp_neg, inv_inv]
    rw [hdiv, Real.log_exp]
    field_simp [hhalf_pos.ne']
  have hsub : Set.Ioo (1 - δ') (1 - r) ⊆ Set.Ioo 0 1 :=
    Set.Ioo_subset_Ioo (by linarith [hδ'1]) (by linarith [hrpos])
  have hmem_u : IntegrableOn (fun x ↦ (u.deriv : ℝ → ℝ) x ^ 2) (Set.Ioo 0 1) := by
    simpa [IntegrableOn, Real.norm_eq_abs, sq_abs] using
      (Lp.memLp u.deriv).integrable_norm_pow two_ne_zero
  have hrhs_int : IntegrableOn (fun x ↦ ‖v.deriv‖ ^ 2 * (ux_rep x) ^ 2)
      (Set.Ioo (1 - δ') (1 - r)) := by
    have hux_sq : IntegrableOn (fun x ↦ (ux_rep x) ^ 2) (Set.Ioo (1 - δ') (1 - r)) := by
      refine (hmem_u.mono_set hsub).congr_fun_ae ?_
      filter_upwards [hux_ae.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))]
        with x hx
      rw [hx]
    exact hux_sq.const_mul _
  have hlhs_int : IntegrableOn (fun x ↦ (|L₁| / 2) ^ 2 * (1 - x)⁻¹)
      (Set.Ioo (1 - δ') (1 - r)) := by
    have hinv_int : IntervalIntegrable (fun x : ℝ ↦ (1 - x)⁻¹) volume (1 - δ') (1 - r) :=
      ((continuousOn_const.sub continuousOn_id).inv₀ fun x hx ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hx
        simp only [Pi.sub_apply, id_eq] at *
        linarith [hx.2, hrpos]).intervalIntegrable
    exact (hinv_int.1.mono_set Set.Ioo_subset_Ioc_self).const_mul _
  have hle1 : ∫ x in Set.Ioo (1 - δ') (1 - r), (|L₁| / 2) ^ 2 * (1 - x)⁻¹ ≤
      ∫ x in Set.Ioo (1 - δ') (1 - r), ‖v.deriv‖ ^ 2 * (ux_rep x) ^ 2 :=
    setIntegral_mono_on hlhs_int hrhs_int measurableSet_Ioo hpt
  have hle2 : ∫ x in Set.Ioo (1 - δ') (1 - r), ‖v.deriv‖ ^ 2 * (ux_rep x) ^ 2 ≤
      ‖v.deriv‖ ^ 2 * ‖u.deriv‖ ^ 2 := by
    rw [MeasureTheory.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hcon : ∫ x in Set.Ioo (1 - δ') (1 - r), (ux_rep x) ^ 2 =
        ∫ x in Set.Ioo (1 - δ') (1 - r), (u.deriv : ℝ → ℝ) x ^ 2 := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
        (hux_ae.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))] with x hx hmem
      rw [hx hmem]
    rw [hcon]
    calc ∫ x in Set.Ioo (1 - δ') (1 - r), (u.deriv : ℝ → ℝ) x ^ 2
        ≤ ∫ x in Set.Ioo 0 1, (u.deriv : ℝ → ℝ) x ^ 2 :=
          setIntegral_mono_set hmem_u (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall hsub)
      _ = ‖u.deriv‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
          refine setIntegral_congr_ae measurableSet_Ioo ?_
          filter_upwards with x _
          simp [sq]
  linarith [hlog, hle1, hle2]

/-- **Green's formula (Lemma L174)**: for $(u, v) \in H^2_{1/a}(0,1) \times H^1_{1/a}(0,1)$,
$\int_0^1 u_{xx} v \, dx = -\int_0^1 u_x v_x \, dx$. -/
theorem integral_secondDeriv_mul_eq_neg_integral_deriv {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (u : H2InvWeight a) (v : H1InvWeight a) :
    ∫ x in Set.Ioo 0 1, u.secondDeriv x * v.continuousRep (projIcc 0 1 zero_le_one x) =
      -∫ x in Set.Ioo 0 1, (u.deriv : ℝ → ℝ) x * (v.deriv : ℝ → ℝ) x := by
  have hmid : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨c₀, hux_ae⟩ := (u.hasWeakLineDerivOn_deriv ha).exists_ae_eq_add_intervalIntegral hmid
  let ux_rep : ℝ → ℝ := fun x ↦ c₀ + ∫ s in (1 / 2 : ℝ)..x, u.secondDeriv s
  have hux_cont : ∀ {c d : ℝ}, 0 < c → c ≤ d → d < 1 → ContinuousOn ux_rep (Set.Icc c d) := by
    intro c d hc hcd hd
    let m : ℝ := min c (1 / 2)
    let M : ℝ := max d (1 / 2)
    have hm0 : 0 < m := lt_min hc (by norm_num)
    have hM1 : M < 1 := max_lt hd (by norm_num)
    have hmM : m ≤ M := (min_le_right _ _).trans (le_max_right _ _)
    have hsub_mM : Set.Icc m M ⊆ Set.Ioo 0 1 := Set.Icc_subset_Ioo hm0 hM1
    have hsec_mM : IntegrableOn u.secondDeriv (Set.Icc m M) :=
      ((u.hasWeakLineDerivOn_deriv ha).locallyIntegrableOn_deriv.mono_set
        hsub_mM).integrableOn_isCompact isCompact_Icc
    have hint_mM : IntervalIntegrable u.secondDeriv volume m M :=
      (by rwa [Set.uIcc_of_le hmM] : IntegrableOn u.secondDeriv (Set.uIcc m M)).intervalIntegrable
    have hmid_mem : (1 / 2 : ℝ) ∈ Set.uIcc m M := by
      rw [Set.uIcc_of_le hmM]
      exact ⟨min_le_right _ _, le_max_right _ _⟩
    have hac : AbsolutelyContinuousOnInterval
        (fun x ↦ ∫ s in (1 / 2 : ℝ)..x, u.secondDeriv s) m M :=
      hint_mM.absolutelyContinuousOnInterval_intervalIntegral' hmid_mem
    have hsub_cd : Set.Icc c d ⊆ Set.uIcc m M := by
      rw [Set.uIcc_of_le hmM]
      exact Set.Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
    exact continuousOn_const.add (hac.continuousOn.mono hsub_cd)
  let g : ℝ → ℝ := fun x ↦ u.secondDeriv x * v.continuousRep (projIcc 0 1 zero_le_one x) +
    (u.deriv : ℝ → ℝ) x * (v.deriv : ℝ → ℝ) x
  have huv_int : IntegrableOn (fun x ↦ (u.deriv : ℝ → ℝ) x * (v.deriv : ℝ → ℝ) x)
      (Set.Ioo 0 1) := by
    refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) u.deriv v.deriv).congr ?_
    filter_upwards with x
    simp [RCLike.inner_apply, conj_trivial, mul_comm]
  have hg_int : IntegrableOn g (Set.Ioo 0 1) :=
    (integrableOn_secondDeriv_mul_continuousRep ha u v).add huv_int
  have hlim_left_int : Tendsto (fun c ↦ ∫ x in c..(1 / 2 : ℝ), g x) (𝓝[>] 0)
      (𝓝 (∫ x in Set.Ioo 0 (1 / 2), g x)) := by
    have hsub_left : Set.Ioo (0 : ℝ) (1 / 2) ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo_right (by norm_num)
    have hg_left : IntegrableOn g (Set.Ioo 0 (1 / 2)) := hg_int.mono_set hsub_left
    have htend : Tendsto (fun c ↦ ∫ x in Set.Ioo 0 (1 / 2), (Set.Ioc c (1 / 2)).indicator g x)
        (𝓝[>] 0) (𝓝 (∫ x in Set.Ioo 0 (1 / 2), g x)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖g x‖)
        (Eventually.of_forall fun c ↦
          ((hg_left.aestronglyMeasurable.indicator measurableSet_Ioc)))
        (eventually_nhdsWithin_of_forall fun c _ ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          by_cases hx : x ∈ Set.Ioc c (1 / 2)
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx, abs_zero]
            exact abs_nonneg _)
        hg_left.norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hx.1] with c hc
      rw [Set.indicator_of_mem (show x ∈ Set.Ioc c (1 / 2) from ⟨hc.2, hx.2.le⟩)]
    refine htend.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with c hc
    rw [intervalIntegral.integral_of_le hc.2.le, integral_Ioc_eq_integral_Ioo,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      show Set.Ioo (0 : ℝ) (1 / 2) ∩ Set.Ioc c (1 / 2) = Set.Ioo c (1 / 2) by
        ext x; constructor
        · rintro ⟨⟨_, hx2⟩, ⟨hcx, _⟩⟩; exact ⟨hcx, hx2⟩
        · rintro ⟨hcx, hx2⟩; exact ⟨⟨hc.1.trans hcx, hx2⟩, ⟨hcx, hx2.le⟩⟩]
  have hlim_left_val : Tendsto (fun c ↦ ux_rep c * v.continuousRep (projIcc 0 1 zero_le_one c))
      (𝓝[>] 0) (𝓝 (ux_rep (1 / 2) * v.continuousRep ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ -
        ∫ x in Set.Ioo 0 (1 / 2), g x)) := by
    have hsub : ∀ᶠ c in 𝓝[>] (0 : ℝ),
        ux_rep c * v.continuousRep (projIcc 0 1 zero_le_one c) =
          ux_rep (1 / 2) * v.continuousRep ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ -
            ∫ x in c..(1 / 2 : ℝ), g x := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with c hc
      have hibp := interval_ibp_interior ha u v hux_ae hux_cont hc.1 hc.2.le (by norm_num)
      change ∫ x in c..(1 / 2 : ℝ), g x =
        ux_rep (1 / 2) * v.continuousRep ⟨1 / 2, ⟨hc.1.le.trans hc.2.le, by norm_num⟩⟩ -
          ux_rep c * v.continuousRep ⟨c, ⟨hc.1.le, hc.2.le.trans (by norm_num)⟩⟩ at hibp
      have hpc := projIcc_of_mem zero_le_one ⟨hc.1.le, hc.2.le.trans (by norm_num)⟩
      rw [hpc]
      linarith
    exact (tendsto_const_nhds.sub hlim_left_int).congr' (hsub.mono fun _ h ↦ h.symm)
  have hL0 := boundary_vanish_left ha u v hux_ae hlim_left_val
  have hlim_right_int : Tendsto (fun d ↦ ∫ x in (1 / 2 : ℝ)..d, g x) (𝓝[<] 1)
      (𝓝 (∫ x in Set.Ioo (1 / 2) 1, g x)) := by
    have hsub_right : Set.Ioo (1 / 2 : ℝ) 1 ⊆ Set.Ioo 0 1 :=
      Set.Ioo_subset_Ioo_left (by norm_num)
    have hg_right : IntegrableOn g (Set.Ioo (1 / 2) 1) := hg_int.mono_set hsub_right
    have htend : Tendsto (fun d ↦ ∫ x in Set.Ioo (1 / 2) 1, (Set.Ioc (1 / 2) d).indicator g x)
        (𝓝[<] 1) (𝓝 (∫ x in Set.Ioo (1 / 2) 1, g x)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖g x‖)
        (Eventually.of_forall fun d ↦
          ((hg_right.aestronglyMeasurable.indicator measurableSet_Ioc)))
        (eventually_nhdsWithin_of_forall fun d _ ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          by_cases hx : x ∈ Set.Ioc (1 / 2) d
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx, abs_zero]
            exact abs_nonneg _)
        hg_right.norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hx.2] with d hd
      rw [Set.indicator_of_mem (show x ∈ Set.Ioc (1 / 2) d from ⟨hx.1, hd.1.le⟩)]
    refine htend.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with d hd
    rw [intervalIntegral.integral_of_le hd.1.le,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      show Set.Ioo (1 / 2 : ℝ) 1 ∩ Set.Ioc (1 / 2) d = Set.Ioc (1 / 2) d by
        ext x; constructor
        · rintro ⟨_, hx⟩; exact hx
        · rintro ⟨hx1, hxd⟩; exact ⟨⟨hx1, hxd.trans_lt hd.2⟩, ⟨hx1, hxd⟩⟩]
  have hlim_right_val : Tendsto (fun d ↦ ux_rep d * v.continuousRep (projIcc 0 1 zero_le_one d))
      (𝓝[<] 1) (𝓝 (ux_rep (1 / 2) * v.continuousRep ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ +
        ∫ x in Set.Ioo (1 / 2) 1, g x)) := by
    have hsub : ∀ᶠ d in 𝓝[<] (1 : ℝ),
        ux_rep d * v.continuousRep (projIcc 0 1 zero_le_one d) =
          ux_rep (1 / 2) * v.continuousRep ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ +
            ∫ x in (1 / 2 : ℝ)..d, g x := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with d hd
      have hibp := interval_ibp_interior ha u v hux_ae hux_cont (by norm_num) hd.1.le hd.2
      change ∫ x in (1 / 2 : ℝ)..d, g x =
        ux_rep d * v.continuousRep ⟨d, ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hd.1.le, hd.2.le⟩⟩ -
          ux_rep (1 / 2) * v.continuousRep ⟨1 / 2, ⟨by norm_num, (hd.1.le).trans hd.2.le⟩⟩ at hibp
      have hpd := projIcc_of_mem zero_le_one ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hd.1.le,
        hd.2.le⟩
      rw [hpd]
      linarith
    exact (tendsto_const_nhds.add hlim_right_int).congr' (hsub.mono fun _ h ↦ h.symm)
  have hL1 := boundary_vanish_right ha u v hux_ae hlim_right_val
  have hsplit : ∫ x in Set.Ioo 0 1, g x =
      (∫ x in Set.Ioo 0 (1 / 2), g x) + ∫ x in Set.Ioo (1 / 2) 1, g x := by
    have hcov : Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2) 1 =ᵐ[volume] Set.Ioo (0 : ℝ) 1 := by
      refine ae_iff.mpr
        (measure_mono_null (t := {(1 / 2 : ℝ)}) (fun x hx ↦ ?_) (measure_singleton _))
      simp only [Set.mem_singleton_iff]
      by_contra hne
      apply hx
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · constructor <;> intro hm
        · rcases hm with h1 | h2
          · exact ⟨h1.1, h1.2.trans (by norm_num)⟩
          · linarith [h2.1]
        · exact Or.inl ⟨hm.1, hlt⟩
      · constructor <;> intro hm
        · rcases hm with h1 | h2
          · linarith [h1.2]
          · exact ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans h2.1, h2.2⟩
        · exact Or.inr ⟨hgt, hm.2⟩
    rw [← setIntegral_congr_set hcov]
    exact setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.2, h2.1])
      measurableSet_Ioo
      (hg_int.mono_set (Set.Ioo_subset_Ioo_right (by norm_num)))
      (hg_int.mono_set (Set.Ioo_subset_Ioo_left (by norm_num)))
  have hsum_zero : ∫ x in Set.Ioo 0 1, g x = 0 := by linarith [hL0, hL1, hsplit]
  rw [MeasureTheory.integral_add (integrableOn_secondDeriv_mul_continuousRep ha u v) huv_int]
    at hsum_zero
  linarith

theorem inner_aSecondDeriv_eq_neg_integral_deriv {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (u : H2InvWeight a) (v : H1InvWeight a) :
    ⟪u.aSecondDeriv, v.toL2Inv⟫_ℝ =
      -∫ x in Set.Ioo 0 1, (u.deriv : ℝ → ℝ) x * (v.deriv : ℝ → ℝ) x := by
  rw [← integral_secondDeriv_mul_eq_inner_aSecondDeriv ha u v]
  exact integral_secondDeriv_mul_eq_neg_integral_deriv ha u v

theorem inner_aSecondDeriv_eq_neg_inner_deriv {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (u : H2InvWeight a) (v : H1InvWeight a) :
    ⟪u.aSecondDeriv, v.toL2Inv⟫_ℝ = -⟪u.deriv, v.deriv⟫_ℝ := by
  rw [inner_aSecondDeriv_eq_neg_integral_deriv ha u v, MeasureTheory.L2.inner_def]
  congr 1
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards with x
  simp [RCLike.inner_apply, conj_trivial, mul_comm]

theorem inner_aSecondDeriv_self_eq_neg_norm_deriv_sq {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (u : H2InvWeight a) :
    ⟪u.aSecondDeriv, u.toL2Inv⟫_ℝ = -‖u.deriv‖ ^ 2 := by
  have hto : u.toL2Inv = u.toH1Inv.toL2Inv := rfl
  rw [hto, inner_aSecondDeriv_eq_neg_inner_deriv ha u u.toH1Inv]
  change -⟪u.deriv, u.deriv⟫_ℝ = -‖u.deriv‖ ^ 2
  rw [real_inner_self_eq_norm_sq]

/-! ### Non-vacuity witness on $a(x) = x(1 - x)$ -/

theorem nonvacuity_weight_poly : IsDegenerateWeight (fun x : ℝ ↦ x * (1 - x)) where
  continuousOn := by fun_prop
  pos := fun x hx ↦ mul_pos hx.1 (sub_pos.mpr hx.2)
  zero_left := by norm_num
  zero_right := by norm_num

theorem exists_nonzero_h2InvWeight_poly :
    ∃ u : H2InvWeight (fun x : ℝ ↦ x * (1 - x)),
      u.toL2Inv ≠ 0 ∧ u.aSecondDeriv = (-2 : ℝ) • u.toL2Inv := by
  let a : ℝ → ℝ := fun x ↦ x * (1 - x)
  let ha : IsDegenerateWeight a := nonvacuity_weight_poly
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hu_mem_vol : MemLp a 2 (volume.restrict (Set.Ioo 0 1)) := by
    have hmeas : AEStronglyMeasurable a (volume.restrict (Set.Ioo 0 1)) :=
      (ha.continuousOn.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    exact (memLp_const (1 : ℝ)).mono hmeas (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_of_nonneg (ha.nonneg x (Set.Ioo_subset_Icc_self hx)),
        Real.norm_of_nonneg zero_le_one]
      nlinarith [hx.1, hx.2])
  have hg_mem_vol : MemLp (fun x : ℝ ↦ 1 - 2 * x) 2 (volume.restrict (Set.Ioo 0 1)) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ 1 - 2 * x) (Set.Icc 0 1) := by fun_prop
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ 1 - 2 * x) (volume.restrict (Set.Ioo 0 1)) :=
      (hcont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    exact (memLp_const (1 : ℝ)).mono hmeas (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_of_nonneg zero_le_one, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2])
  have hweak1_a : TauCeti.HasWeakFDerivOn volume omega01 a (fun x ↦ innerSL ℝ (1 - 2 * x)) := by
    have hcd : ContDiffOn ℝ 1 a omega01 :=
      (contDiff_id.mul (contDiff_const.sub contDiff_id)).contDiffOn
    refine (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) hcd).congr_ae_deriv
      (Eventually.of_forall fun x ↦ ?_)
    have hd : HasDerivAt a (1 - 2 * x) x := by
      have h1 := (hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
      exact h1.congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
    dsimp only
    rw [gradient_eq_deriv', hd.deriv]
  have hd1_f : (fun x ↦ innerSL ℝ (1 - 2 * x)) =ᵐ[volume.restrict (Set.Ioo 0 1)]
      (fun x ↦ innerSL ℝ ((hg_mem_vol.toLp (fun x ↦ 1 - 2 * x) : ℝ → ℝ) x)) := by
    filter_upwards [hg_mem_vol.coeFn_toLp] with x hx
    rw [hx]
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let w_w1p : TauCeti.W1p volume omega01 (2 : ℝ≥0∞) :=
    TauCeti.W1p.mk (hu_mem_vol.toLp a) (hg_mem_vol.toLp (fun x ↦ 1 - 2 * x))
      ((hweak1_a.congr_ae hu_mem_vol.coeFn_toLp.symm).congr_ae_deriv hd1_f)
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one w_w1p =
      ⟨fun x : Set.Icc (0 : ℝ) 1 ↦ a x.1, ha.continuousOn.domRestrict⟩ := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    filter_upwards [hu_mem_vol.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    change (TauCeti.W1p.value w_w1p : ℝ → ℝ) x = a (projIcc 0 1 zero_le_one x)
    rw [TauCeti.W1p.value_mk, hx, projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hmem)]
  have hmem_w1p0 : w_w1p ∈ TauCeti.w1p0Submodule volume omega01 2 := by
    rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) zero_lt_one,
      TauCeti.W1p.intervalTraceL_apply, hrep]
    exact Prod.ext (by change a 0 = 0; norm_num [a]) (by change a 1 = 0; norm_num [a])
  let w : TauCeti.W1p0 volume omega01 2 := ⟨w_w1p, hmem_w1p0⟩
  have hu_mem_inv : MemLp a 2 (invWeightMeasure a) := by
    have hmeas : AEStronglyMeasurable a (invWeightMeasure a) :=
      (by fun_prop : Continuous a).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmeas, invWeightMeasure_def]
    have hma : AEMeasurable (fun x ↦ ENNReal.ofReal (a x)⁻¹) (volume.restrict (Set.Ioo 0 1)) :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable ha.aemeasurable_inv
    rw [integrable_withDensity_iff_integrable_smul₀' hma
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hint_a : IntegrableOn a (Set.Ioo 0 1) :=
      ha.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    refine hint_a.congr_fun_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hpos := ha.pos x hx
    rw [ENNReal.toReal_ofReal (inv_pos.mpr hpos).le, smul_eq_mul, Real.norm_of_nonneg hpos.le, sq]
    field_simp [hpos.ne']
  let uL2 : L2InvWeight a := hu_mem_inv.toLp a
  let u1 : H1InvWeight a := H1InvWeight.mk uL2 w (by
    refine hu_mem_inv.coeFn_toLp.trans ?_
    change ∀ᵐ x ∂invWeightMeasure a,
      a x = (TauCeti.W1p.value (w : TauCeti.W1p volume omega01 2) : ℝ → ℝ) x
    rw [ha.ae_invWeightMeasure_iff]
    have hval : TauCeti.W1p.value (w : TauCeti.W1p volume omega01 2) = hu_mem_vol.toLp a := by
      change TauCeti.W1p.value w_w1p = _
      exact TauCeti.W1p.value_mk _ _ _
    change a =ᵐ[volume.restrict (Set.Ioo 0 1)] _
    rw [hval]
    exact hu_mem_vol.coeFn_toLp.symm)
  have hd1 : (u1.deriv : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)] (fun x ↦ 1 - 2 * x) := by
    have hgr : u1.deriv = TauCeti.W1p.gradient w_w1p := H1InvWeight.deriv_mk _ _ _
    rw [hgr, TauCeti.W1p.gradient_mk]
    exact hg_mem_vol.coeFn_toLp
  have hd2 : (fun x ↦ ((-2 : ℝ) • uL2 : L2InvWeight a) x / a x) =ᵐ[volume.restrict (Set.Ioo 0 1)]
      (fun _ ↦ (-2 : ℝ)) := by
    have hsmul := ha.ae_invWeightMeasure_iff.mp (Lp.coeFn_smul (-2 : ℝ) uL2)
    have hcoe := ha.ae_invWeightMeasure_iff.mp hu_mem_inv.coeFn_toLp
    filter_upwards [hsmul, hcoe, ae_restrict_mem measurableSet_Ioo] with x h1 h2 hmem
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, mul_div_cancel_right₀ _ (ha.pos x hmem).ne']
  have hweak2 : TauCeti.HasWeakLineDerivOn volume omega01 (fun x : ℝ ↦ 1 - 2 * x)
      (fun _ ↦ (-2 : ℝ)) 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((by fun_prop : Continuous (fun x : ℝ ↦ 1 - 2 * x)).locallyIntegrable.locallyIntegrableOn _)
      (continuous_const.locallyIntegrable.locallyIntegrableOn _) fun x _ ↦ ?_
    have hd : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-2) x := by
      have h1 :=
        (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id x))
      exact h1.congr_deriv (by ring)
    simpa using hd.hasFDerivAt.hasLineDerivAt 1
  let u : H2InvWeight a := mk u1 ((-2 : ℝ) • uL2)
    ((hweak2.congr_ae hd1.symm).congr_ae_deriv hd2.symm)
  have hu_l2 : u.toL2Inv = uL2 := by simp [u, u1]
  have hu_a2 : u.aSecondDeriv = (-2 : ℝ) • uL2 := by simp [u]
  refine ⟨u, ?_, ?_⟩
  · intro h0
    have hcoe0 : (uL2 : ℝ → ℝ) =ᵐ[invWeightMeasure a] 0 := by
      rw [← hu_l2, h0]
      exact Lp.coeFn_zero ℝ 2 (invWeightMeasure a)
    have ha_zero : a =ᵐ[volume.restrict (Set.Ioo 0 1)] 0 :=
      (ha.ae_invWeightMeasure_iff.mp (hu_mem_inv.coeFn_toLp.symm.trans hcoe0))
    have hnull : (volume.restrict (Set.Ioo (0 : ℝ) 1)) (Set.Ioo 0 1) = 0 :=
      measure_mono_null (fun x hx ↦ (ha.pos x hx).ne') (ae_iff.mp ha_zero)
    have hne : (volume.restrict (Set.Ioo (0 : ℝ) 1)) (Set.Ioo (0 : ℝ) 1) ≠ 0 := by simp
    exact hne hnull
  · rw [hu_a2, hu_l2]

end H2InvWeight

end Papers.arxiv_2603_09509

