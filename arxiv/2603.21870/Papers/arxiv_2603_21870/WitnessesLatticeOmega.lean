module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Mason Pember, Wayne Rossman,
   "Special cases of the discretization principle via permutability", arXiv:2603.21870,
   https://arxiv.org/abs/2603.21870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21870.Witnesses
public import Papers.arxiv_2603_21870.SurfaceClassesOmega
public import Papers.arxiv_2603_21870.Permutability

import PaperLib.Geometry.DifferentialGeometry.LorentzBoost
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_21870.SmoothIsothermic
import TauCeti.Analysis.Calculus.DifferentialForm.Basic

/-!
# Explicit `ℕ²` `Ω`-Surface Bianchi Lattice Witnesses in `ℝ^{4,2}`

Constructs an explicit `ℕ²`-indexed `OmegaBianchiLattice` in `ℝ^{4,2}` over `ℝ` from shifted
conformal parabolas `pLift42 (x + s)` and `pLift42 (x + s) + w_+`, proving unconditional
non-vacuity of all Section 3.2 lattice theorems of `arXiv:2603.21870` (Theorem 3.2,
Corollaries 3.3–3.7, and Section 3.2.1), plus the smooth `Ω`/Legendre/Darboux pair witnesses.
-/

public section
noncomputable section

namespace Papers.arxiv_2603_21870

open Module Projectivization TauCeti
open scoped ContDiff Manifold BigOperators

section ParabolaFamily42

private abbrev V42 := PseudoEuclideanSpace 3 1
private abbrev B42 := pseudoMetric 3 1
private def bilinCLM42 : V42 →L[ℝ] V42 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (B42 u).toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext w; simp
      map_smul' := fun _ _ ↦ by ext w; simp }
private theorem hasDerivAt_B42 {a b : ℝ → V42} {a' b' : V42} {x : ℝ}
    (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x) :
    HasDerivAt (fun z ↦ B42 (a z) (b z)) (B42 a' (b x) + B42 (a x) b') x :=
  (bilinCLM42.hasFDerivAt.comp_hasDerivAt x ha).clm_apply hb
private def boostTerm42 (y v v' dv dv' : V42) (c₁ c₂ : ℝ) (E : V42) : V42 :=
  c₁ • (B42 y dv' • v + B42 y v' • dv) + c₂ • (B42 y dv • v' + B42 y v • dv') + E
private theorem lin_add_cancel {V : Type*} [AddCommGroup V] [Module ℝ V] (L : V →ₗ[ℝ] V)
    {u u' a b c d : V} (hu : u = u') (h1 : L u' = d) (h2 : L (a + b) = c) :
    L (u + a + b) = d + c := by rw [hu, add_assoc, L.map_add, h1, h2]

/-- Smooth conformal parabola null lift `p(x) = v_- + x e₁ - (x²/4) v_+` in `ℝ^{4,2}`. -/
def pLift42 (x : ℝ) : PseudoEuclideanSpace 3 1 := vMinus42 + x • basis42 1 - (x ^ 2 / 4) • vPlus42
/-- Tangent direction `p'(x) = e₁ - (x/2) v_+` in `ℝ^{4,2}`. -/
def pDeriv42 (x : ℝ) : PseudoEuclideanSpace 3 1 := basis42 1 - (x / 2) • vPlus42
private def pLift42C (c x : ℝ) : V42 := pLift42 x + c • wPlus42
private theorem pLift42C_zero (x : ℝ) : pLift42C 0 x = pLift42 x := by simp [pLift42C]
private theorem pLift42C_null (c x : ℝ) : B42 (pLift42C c x) (pLift42C c x) = 0 := by
  simp [pLift42C, pLift42, vPlus42_def, vMinus42_def, wPlus42_def, map_add, map_sub, map_smul]; ring
private theorem pLift42C_vPlus42_inner (c x : ℝ) : B42 (pLift42C c x) vPlus42 = 2 := by
  simp [pLift42C, pLift42, vPlus42_def, vMinus42_def, wPlus42_def, map_add, map_sub, map_smul]
  norm_num
private theorem pLift42C_ne_zero (c x : ℝ) : pLift42C c x ≠ 0 := fun h ↦ by
  have h0 := congrArg (B42 · vPlus42) h; rw [map_zero, pLift42C_vPlus42_inner] at h0; norm_num at h0
private theorem pLift42C_pDeriv42_ortho (c x : ℝ) : B42 (pLift42C c x) (pDeriv42 x) = 0 := by
  simp [pLift42C, pLift42, pDeriv42, vPlus42_def, vMinus42_def, wPlus42_def, map_add, map_sub,
    map_smul]; ring
private theorem pLift42C_shift_inner (c x a : ℝ) :
    B42 (pLift42C c x) (pLift42C c (x + a)) = -(a ^ 2 / 2) := by
  simp [pLift42C, pLift42, vPlus42_def, vMinus42_def, wPlus42_def, map_add, map_sub, map_smul]; ring
private theorem pLift42C_shift_deriv_inner (c x a : ℝ) :
    B42 (pLift42C c (x + a)) (pDeriv42 x) = a := by
  simp [pLift42C, pLift42, pDeriv42, vPlus42_def, vMinus42_def, wPlus42_def, map_add, map_sub,
    map_smul]; ring
private theorem pLift42C_shift_sub (c x a : ℝ) :
    pLift42C c (x + a) - pLift42C c x = (a / 2) • (pDeriv42 x + pDeriv42 (x + a)) := by
  simp only [pLift42C, pLift42, pDeriv42, smul_add, smul_sub, smul_smul]; module
private theorem pLift42C_wPlus42_ortho (c x : ℝ) : B42 (pLift42C c x) wPlus42 = 0 := by
  simp [pLift42C, pLift42, vPlus42_def, vMinus42_def, wPlus42_def, map_add, map_sub, map_smul]
private theorem pDeriv42_wPlus42_ortho (x : ℝ) : B42 (pDeriv42 x) wPlus42 = 0 := by
  simp [pDeriv42, vPlus42_def, wPlus42_def, map_add, map_sub, map_smul]
private theorem pLift42_shift_hasDerivAt (s x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ pLift42 (z + s)) (pDeriv42 (x + s)) x := by
  have hlin : HasDerivAt (fun z : ℝ ↦ z + s) 1 x := (hasDerivAt_id x).add_const s
  have hpow : HasDerivAt (fun z : ℝ ↦ (z + s) ^ 2 / 4) ((x + s) / 2) x := by
    convert ((hlin.pow 2).div_const 4) using 1; ring
  exact (((hasDerivAt_const x vMinus42).add (hlin.smul_const (basis42 1))).sub
    (hpow.smul_const vPlus42)).congr_deriv (by simp only [pDeriv42, zero_add, one_smul])
private theorem pLift42C_shift_hasDerivAt (c s x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ pLift42C c (z + s)) (pDeriv42 (x + s)) x :=
  ((pLift42_shift_hasDerivAt s x).add (hasDerivAt_const x (c • wPlus42))).congr_deriv (add_zero _)
private theorem pLift42_shift_contDiff (s : ℝ) : ContDiff ℝ ∞ (fun z : ℝ ↦ pLift42 (z + s)) :=
  (contDiff_const.add ((contDiff_id.add contDiff_const).smul contDiff_const)).sub
    ((((contDiff_id.add contDiff_const).pow 2).div_const 4).smul contDiff_const)
private theorem pLift42C_shift_contDiff (c s : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ ↦ pLift42C c (z + s)) := (pLift42_shift_contDiff s).add contDiff_const
private def pEndo42C (c s x : ℝ) : V42 →L[ℝ] V42 :=
  wedgeCLM42 (pLift42C c (x + s)) (pDeriv42 (x + s))
private theorem pEndo42C_contDiff (c s : ℝ) : ContDiff ℝ ∞ (pEndo42C c s) :=
  (wedgeCLM42.contDiff.comp (pLift42C_shift_contDiff c s)).clm_apply
    (contDiff_const.sub (((contDiff_id.add contDiff_const).div_const 2).smul contDiff_const))
private theorem pEndo42C_ne_zero (c s x : ℝ) : pEndo42C c s x ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun T : V42 →L[ℝ] V42 ↦ T vPlus42) h
  simp only [pEndo42C, wedgeCLM42_apply, zero_apply,
    LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι] at h0
  rw [show B42 vPlus42 (pDeriv42 (x + s)) = 0 by
      rw [pDeriv42, vPlus42_def]; simp [map_add, map_sub, map_smul], zero_smul, sub_zero,
    (pseudoMetric_isSymm 3 1).eq vPlus42 (pLift42C c (x + s)), pLift42C_vPlus42_inner] at h0
  have h1 := congrArg (B42 (basis42 1)) h0; rw [pDeriv42, vPlus42_def] at h1
  simp [map_add, map_sub, map_smul] at h1
private def omegaParaSurf (c s : ℝ) : SmoothIsothermicSurface B42 𝓘(ℝ, ℝ) ℝ :=
  mkWedgeSurface42 (fun x ↦ pLift42C c (x + s)) (fun x ↦ pDeriv42 (x + s))
    (fun x ↦ pLift42C_null c (x + s)) (fun x ↦ pLift42C_ne_zero c (x + s))
    (pLift42C_shift_contDiff c s) (fun x ↦ pLift42C_pDeriv42_ortho c (x + s)) (fun _ ↦ 1)
    (pEndo42C c s) (fun x y ↦ by simp only [pEndo42C, wedgeCLM42_apply, one_smul])
    (pEndo42C_contDiff c s) (pEndo42C_ne_zero c s)
private theorem omegaParaSurf_f (c s x : ℝ) :
    (omegaParaSurf c s).f x = Projectivization.mk ℝ (pLift42C c (x + s)) (pLift42C_ne_zero c _) :=
  mkWedgeSurface42_f _ _ _ _ _ _ _ _ _ _ _ x
private theorem omegaParaSurf_lift (c s : ℝ) :
    (omegaParaSurf c s).lift = fun x ↦ pLift42C c (x + s) :=
  mkWedgeSurface42_lift _ _ _ _ _ _ _ _ _ _ _
private theorem omegaParaSurf_lift_apply (c s x : ℝ) :
    (omegaParaSurf c s).lift x = pLift42C c (x + s) := congrFun (omegaParaSurf_lift c s) x
private theorem omegaParaSurf_eta_apply (c s x r : ℝ) (y : V42) :
    (omegaParaSurf c s).eta.1 x ![r] y = r • B42.wedgeSkewEndo
      (ExteriorAlgebra.ι ℝ (pLift42C c (x + s)) * ExteriorAlgebra.ι ℝ (pDeriv42 (x + s))) y := by
  let u : TangentSpace 𝓘(ℝ, ℝ) x := r; change (omegaParaSurf c s).eta.1 x ![u] y = _
  rw [omegaParaSurf, mkWedgeSurface42_eta, oneFormOnReal_apply]
  change (r • pEndo42C c s x) y = _; rw [smul_apply, pEndo42C, wedgeCLM42_apply]

private theorem omegaParaSurf_gauge_pt (c s a t : ℝ) (ha : a ≠ 0) (ht : t ≠ -(2 / a ^ 2))
    (x : ℝ) (y : V42) :
    let L := (omegaParaSurf c s).f x; let L' := (omegaParaSurf c (s + a)).f x
    let lam := 1 - t / -(2 / a ^ 2)
    B42.lorentzBoost L L' lam (boostTerm42 y (pLift42C c (x + s)) (pLift42C c (x + s + a))
      (pDeriv42 (x + s)) (pDeriv42 (x + s + a)) ((lam - 1) / -(a ^ 2 / 2))
      ((lam⁻¹ - 1) / -(a ^ 2 / 2)) (t • B42.wedgeSkewEndo (ExteriorAlgebra.ι ℝ
        (pLift42C c (x + s)) * ExteriorAlgebra.ι ℝ (pDeriv42 (x + s)))
        (B42.lorentzBoost L L' lam⁻¹ y))) = t • B42.wedgeSkewEndo (ExteriorAlgebra.ι ℝ
        (pLift42C c (x + s + a)) * ExteriorAlgebra.ι ℝ (pDeriv42 (x + s + a))) y := by
  intro L L' lam; have hB : B42.IsSymm := pseudoMetric_isSymm 3 1
  set v := pLift42C c (x + s); set v' := pLift42C c (x + s + a)
  set dv := pDeriv42 (x + s); set dv' := pDeriv42 (x + s + a)
  set c₁ := (lam - 1) / -(a ^ 2 / 2); set c₂ := (lam⁻¹ - 1) / -(a ^ 2 / 2)
  have hlam : lam ≠ 0 := sub_ne_zero.mpr fun h ↦ ht ((div_eq_one_iff_eq (neg_ne_zero.mpr
    (div_ne_zero two_ne_zero (pow_ne_zero 2 ha)))).mp h.symm)
  have hlam_eq : lam = 1 + a ^ 2 * t / 2 := by simp only [lam]; field_simp [ha]; ring
  have hc₁ : c₁ = -t := by simp only [c₁, hlam_eq]; field_simp [ha]; ring
  have hc₂ : c₂ = t * lam⁻¹ := by
    simp only [c₂]; rw [show lam⁻¹ - 1 = -(a ^ 2 * t / 2) * lam⁻¹ by
      field_simp [hlam]; rw [hlam_eq]; ring]; field_simp [ha, hlam]
  have hv : v ∈ L.submodule := by
    simpa only [omegaParaSurf_lift_apply] using (omegaParaSurf c s).lift_mem x
  have hv' : v' ∈ L'.submodule := by
    rw [show v' = pLift42C c (x + (s + a)) by rw [show x + (s + a) = x + s + a by ring]]
    simpa only [omegaParaSurf_lift_apply] using (omegaParaSurf c (s + a)).lift_mem x
  have hv0 : v ≠ 0 := pLift42C_ne_zero c _; have hv'0 : v' ≠ 0 := pLift42C_ne_zero c _
  have hvv : B42 v v = 0 := pLift42C_null c _; have hv'v' : B42 v' v' = 0 := pLift42C_null c _
  have hvv' : B42 v v' = -(a ^ 2 / 2) := pLift42C_shift_inner c (x + s) a
  have hv_dv : B42 v dv = 0 := pLift42C_pDeriv42_ortho c _
  have hv'_dv' : B42 v' dv' = 0 := pLift42C_pDeriv42_ortho c _
  have hv'_dv : B42 v' dv = a := pLift42C_shift_deriv_inner c (x + s) a
  have hv_dv' : B42 v dv' = -a := by simpa using pLift42C_shift_deriv_inner c (x + s + a) (-a)
  have hno : B42.NotOrthoLines L L' := (B42.notOrthoLines_iff_of_mem hv hv0 hv' hv'0).mpr
    (by rw [hvv']; exact neg_ne_zero.mpr (by positivity))
  have hGv := B42.lorentzBoost_apply_left ((B42.isNullLine_iff_of_mem hv hv0).mpr hvv) hno hv lam
  have hGv' := B42.lorentzBoost_apply_right hB
    ((B42.isNullLine_iff_of_mem hv' hv'0).mpr hv'v') hno hv' lam
  have hGdv : B42.lorentzBoost L L' lam dv = dv + (2 / a * (1 - lam⁻¹)) • v := by
    rw [B42.lorentzBoost_apply_of_reps hv hv0 hv' hv'0 lam dv, hvv', hB.eq dv v', hv'_dv,
      hB.eq dv v, hv_dv, zero_div, mul_zero, zero_smul, add_zero]; congr 2; field_simp [ha]; ring
  have hGdv' : B42.lorentzBoost L L' lam dv' = dv' + (2 / a * (lam - 1)) • v' := by
    rw [B42.lorentzBoost_apply_of_reps hv hv0 hv' hv'0 lam dv', hvv', hB.eq dv' v', hv'_dv',
      hB.eq dv' v, hv_dv', zero_div, mul_zero, zero_smul, add_zero]; congr 2; field_simp [ha]
  have hGinv : B42.lorentzBoost L L' lam⁻¹ y = y + (c₁ * B42 y v') • v + (c₂ * B42 y v) • v' := by
    rw [B42.lorentzBoost_apply_of_reps hv hv0 hv' hv'0 lam⁻¹ y, hvv', inv_inv]; simp only [c₁, c₂]
    ring_nf
  have hBGinv_v : B42 (B42.lorentzBoost L L' lam⁻¹ y) v = lam⁻¹ * B42 y v := by
    rw [hGinv]; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hvv, hB.eq v' v, hvv', mul_zero, add_zero, hc₂]; field_simp [hlam]; rw [hlam_eq]
    ring
  have hBGinv_dv : B42 (B42.lorentzBoost L L' lam⁻¹ y) dv = B42 y dv + a * c₂ * B42 y v := by
    rw [hGinv]; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hv_dv, hv'_dv]; ring
  have hdv_eq : dv = (2 / a) • (v' - v) - dv' := by
    have h1 := congrArg ((2 / a) • ·) (pLift42C_shift_sub c (x + s) a)
    rw [smul_smul, show (2 / a) * (a / 2) = 1 by field_simp [ha], one_smul] at h1
    exact eq_sub_of_add_eq h1.symm
  dsimp only [boostTerm42]; rw [LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι,
    LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι, hBGinv_v, hBGinv_dv]
  simp only [map_add, map_sub, map_smul, hGv, hGv', hGdv, hGdv']
  rw [show B42 y dv = (2 / a) * (B42 y v' - B42 y v) - B42 y dv' by
      rw [hdv_eq]; simp only [map_sub, map_smul, smul_eq_mul], hdv_eq, hc₁, hc₂]
  set p := B42 y v; set q := B42 y v'; set r := B42 y dv'
  set cv := -t * r * lam⁻¹ + -t * q * (2 / a * (1 - lam⁻¹)) - -t * q * (2 / a) -
      t * ((2 / a * (q - p) - r + a * (t * lam⁻¹) * p) * lam⁻¹) +
      t * (lam⁻¹ * p * (2 / a * (1 - lam⁻¹))) - t * (lam⁻¹ * p * (2 / a))
  set cv' := -t * q * (2 / a) + t * lam⁻¹ * (2 / a * (q - p) - r) * lam +
      t * lam⁻¹ * p * (2 / a * (lam - 1)) + t * (lam⁻¹ * p * (2 / a))
  have hcv : cv = 0 := by simp only [cv]; field_simp [ha, hlam]; rw [hlam_eq]; ring
  have hcv' : cv' = -(t * r) := by simp only [cv']; field_simp [ha, hlam]; ring
  calc _ = cv • v + cv' • v' + (-(-t * q) + t * lam⁻¹ * p - t * (lam⁻¹ * p)) • dv' := by module
    _ = t • (q • dv' - r • v') := by rw [hcv, hcv', zero_smul, zero_add]; ring_nf; module

private theorem omegaParaSurf_darboux (c s a : ℝ) (ha : a ≠ 0) :
    IsDarbouxPair (pseudoMetric_isSymm 3 1) (omegaParaSurf c s) (omegaParaSurf c (s + a))
      (-(2 / a ^ 2)) := by
  set S := omegaParaSurf c s; set S' := omegaParaSurf c (s + a); set μ := -(2 / a ^ 2)
  set d := -(a ^ 2 / 2)
  have hμ : μ ≠ 0 := neg_ne_zero.mpr (div_ne_zero two_ne_zero (pow_ne_zero 2 ha))
  have hden (z : ℝ) : B42 (S.lift z) (S'.lift z) = d := by
    rw [omegaParaSurf_lift_apply, omegaParaSurf_lift_apply, show z + (s + a) = z + s + a by ring]
    exact pLift42C_shift_inner c (z + s) a
  have hno (z : ℝ) : B42.NotOrthoLines (S.f z) (S'.f z) :=
    (B42.notOrthoLines_iff_of_mem (S.lift_mem z) (S.lift_ne_zero z) (S'.lift_mem z)
      (S'.lift_ne_zero z)).mpr (by rw [hden z]; exact neg_ne_zero.mpr (by positivity))
  refine ⟨hμ, hno, fun x u ↦ ?_, fun t ht st hst ↦ ?_⟩
  · let ru : ℝ := u
    rw [assocConn_apply, omegaParaSurf_lift,
      mvfderiv_real_of_hasDerivAt (pLift42C_shift_hasDerivAt c (s + a) x) u]
    change ru • pDeriv42 (x + (s + a)) + μ • S.eta.1 x ![ru] (pLift42C c (x + (s + a))) ∈ _
    rw [omegaParaSurf_eta_apply, show x + (s + a) = x + s + a by ring,
      LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι, (pseudoMetric_isSymm 3 1).eq (pLift42C c
      (x + s + a)) (pLift42C c (x + s)), pLift42C_shift_inner, pLift42C_shift_deriv_inner]
    rw [show ru • pDeriv42 (x + s + a) + μ • (ru • (-(a ^ 2 / 2) • pDeriv42 (x + s) - a •
        pLift42C c (x + s))) = (ru * (2 / a)) • pLift42C c (x + s + a) by
      rw [eq_add_of_sub_eq' (pLift42C_shift_sub c (x + s) a)]; simp only [μ, smul_add, smul_sub,
        smul_smul, show -(2 / a ^ 2) * (ru * -(a ^ 2 / 2)) = ru by field_simp [ha],
        show -(2 / a ^ 2) * (ru * a) = -(ru * (2 / a)) by field_simp [ha],
        show (ru * (2 / a)) * (a / 2) = ru by field_simp [ha]]; module,
      show x + s + a = x + (s + a) by ring]
    simpa only [S', omegaParaSurf_lift_apply] using Submodule.smul_mem _ (ru * (2 / a))
      (S'.lift_mem x)
  · intro G; funext x w; let qw : ℝ := w
    set c₁ := ((1 - t / μ) - 1) / d; set c₂ := ((1 - t / μ)⁻¹ - 1) / d
    have hlam : 1 - t / μ ≠ 0 := sub_ne_zero.mpr fun h ↦ ht ((div_eq_one_iff_eq hμ).mp h.symm)
    have hinv_pt (z : ℝ) (y : V42) : B42.lorentzBoost (S.f z) (S'.f z) (1 - t / μ)⁻¹ y =
        y + (c₁ * B42 y (S'.lift z)) • S.lift z + (c₂ * B42 y (S.lift z)) • S'.lift z := by
      rw [B42.lorentzBoost_apply_of_reps (S.lift_mem z) (S.lift_ne_zero z) (S'.lift_mem z)
        (S'.lift_ne_zero z), hden z, inv_inv]; simp only [c₁, c₂, mul_div_assoc, div_mul_eq_mul_div]
    have hs := (hst x).differentiableAt.hasDerivAt
    have hv : HasDerivAt S.lift (pDeriv42 (x + s)) x := by
      rw [omegaParaSurf_lift]; exact pLift42C_shift_hasDerivAt c s x
    have hv' : HasDerivAt S'.lift (pDeriv42 (x + (s + a))) x := by
      rw [omegaParaSurf_lift]; exact pLift42C_shift_hasDerivAt c (s + a) x
    have htot : HasDerivAt (fun z ↦ st z + (c₁ * B42 (st z) (S'.lift z)) • S.lift z +
        (c₂ * B42 (st z) (S.lift z)) • S'.lift z) ((deriv st x + (c₁ * B42 (deriv st x)
        (S'.lift x)) • S.lift x + (c₂ * B42 (deriv st x) (S.lift x)) • S'.lift x) +
        (c₁ • (B42 (st x) (pDeriv42 (x + (s + a))) • S.lift x + B42 (st x) (S'.lift x) •
          pDeriv42 (x + s)) + c₂ • (B42 (st x) (pDeriv42 (x + s)) • S'.lift x +
          B42 (st x) (S.lift x) • pDeriv42 (x + (s + a))))) x :=
      ((hs.add (((hasDerivAt_B42 hs hv').const_mul c₁).smul hv)).add
        (((hasDerivAt_B42 hs hv).const_mul c₂).smul hv')).congr_deriv (by module)
    have hid := LinearMap.congr_fun (B42.lorentzBoost_comp (pseudoMetric_isSymm 3 1) (S.null_line x)
      (S'.null_line x) (hno x) hlam (inv_ne_zero hlam)) (deriv st x)
    rw [mul_inv_cancel₀ hlam, B42.lorentzBoost_one] at hid
    rw [gaugeAct_apply, lorentzBoostEquiv_apply, assocConn_apply, assocConn_apply,
      show (fun z ↦ (G z).symm (st z)) = _ from funext fun z ↦
        (lorentzBoostEquiv_symm_apply (st z)).trans (hinv_pt z (st z)),
      lorentzBoostEquiv_symm_apply, mvfderiv_real_of_hasDerivAt htot w,
      mvfderiv_real_of_hasDerivAt hs w]
    change B42.lorentzBoost (S.f x) (S'.f x) (1 - t / μ) (qw • _ + t • S.eta.1 x ![qw]
      (B42.lorentzBoost (S.f x) (S'.f x) (1 - t / μ)⁻¹ (st x))) =
      qw • deriv st x + t • S'.eta.1 x ![qw] (st x)
    have heta2 : S'.eta.1 x ![qw] (st x) = qw • B42.wedgeSkewEndo (ExteriorAlgebra.ι ℝ
        (pLift42C c (x + s + a)) * ExteriorAlgebra.ι ℝ (pDeriv42 (x + s + a))) (st x) := by
      rw [show x + s + a = x + (s + a) by ring]; exact omegaParaSurf_eta_apply c (s + a) x qw _
    rw [omegaParaSurf_eta_apply c s x qw, heta2, smul_comm t qw, smul_comm t qw, ← smul_add,
      ← smul_add, LinearMap.map_smul]
    refine congrArg (qw • ·) (lin_add_cancel _ (hinv_pt x (deriv st x)).symm hid ?_)
    change B42.lorentzBoost (S.f x) (S'.f x) (1 - t / μ) (boostTerm42 (st x) (S.lift x) (S'.lift x)
      (pDeriv42 (x + s)) (pDeriv42 (x + (s + a))) c₁ c₂ _) = _
    rw [omegaParaSurf_lift_apply, omegaParaSurf_lift_apply, show x + (s + a) = x + s + a by ring]
    exact omegaParaSurf_gauge_pt c s a t ha ht x (st x)

private def omegaParaDarbouxLattice (c : ℝ) :
    DarbouxBianchiLattice (pseudoMetric_isSymm 3 1) 𝓘(ℝ, ℝ) ℝ where
  S m n := omegaParaSurf c ((m : ℝ) + 2 * (n : ℝ))
  mHoriz _ := -2
  mVert _ := -(1 / 2)
  m_ne _ _ := by norm_num
  darboux_horiz m n := by
    have h := omegaParaSurf_darboux c ((m : ℝ) + 2 * (n : ℝ)) 1 one_ne_zero
    rw [show (m : ℝ) + 2 * (n : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) + 2 * (n : ℝ) by push_cast; ring,
      show -(2 / (1 : ℝ) ^ 2) = -2 by norm_num] at h
    exact h
  darboux_vert m n := by
    have h := omegaParaSurf_darboux c ((m : ℝ) + 2 * (n : ℝ)) 2 (by norm_num)
    rw [show (m : ℝ) + 2 * (n : ℝ) + 2 = (m : ℝ) + 2 * ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      show -(2 / (2 : ℝ) ^ 2) = -(1 / 2) by norm_num] at h
    exact h
  not_ortho_diag m n x := by
    set s := (m : ℝ) + 2 * (n : ℝ)
    rw [show ((m + 1 : ℕ) : ℝ) + 2 * (n : ℝ) = s + 1 by push_cast; simp [s]; ring,
      show (m : ℝ) + 2 * ((n + 1 : ℕ) : ℝ) = s + 2 by push_cast; simp [s]; ring]
    have hmem (s' : ℝ) : pLift42C c (x + s') ∈ ((omegaParaSurf c s').f x).submodule := by
      simpa only [omegaParaSurf_lift_apply] using (omegaParaSurf c s').lift_mem x
    refine (B42.notOrthoLines_iff_of_mem (hmem (s + 1)) (pLift42C_ne_zero c _)
      (hmem (s + 2)) (pLift42C_ne_zero c _)).mpr ?_
    have hjl : B42 (pLift42C c (x + (s + 1))) (pLift42C c (x + (s + 2))) = -(1 / 2) := by
      have h := pLift42C_shift_inner c (x + s + 1) 1; ring_nf at h ⊢; exact h
    rw [hjl]; norm_num
  perm_k m n x := by
    set s := (m : ℝ) + 2 * (n : ℝ); have hB : B42.IsSymm := pseudoMetric_isSymm 3 1
    rw [show ((m + 1 : ℕ) : ℝ) + 2 * (n : ℝ) = s + 1 by push_cast; simp [s]; ring,
      show (m : ℝ) + 2 * ((n + 1 : ℕ) : ℝ) = s + 2 by push_cast; simp [s]; ring,
      show ((m + 1 : ℕ) : ℝ) + 2 * ((n + 1 : ℕ) : ℝ) = s + 3 by push_cast; simp [s]; ring]
    set vᵢ := pLift42C c (x + s); set vⱼ := pLift42C c (x + (s + 1))
    set vₗ := pLift42C c (x + (s + 2)); set vₖ := pLift42C c (x + (s + 3))
    have hmem (s' : ℝ) : pLift42C c (x + s') ∈ ((omegaParaSurf c s').f x).submodule := by
      simpa only [omegaParaSurf_lift_apply] using (omegaParaSurf c s').lift_mem x
    have hij : B42 vᵢ vⱼ = -(1 / 2) := by
      simpa [add_assoc] using pLift42C_shift_inner c (x + s) 1
    have hil : B42 vᵢ vₗ = -2 := by
      dsimp [vᵢ, vₗ]; have h := pLift42C_shift_inner c (x + s) 2; ring_nf at h ⊢; exact h
    have hjl : B42 vⱼ vₗ = -(1 / 2) := by
      dsimp [vⱼ, vₗ]; have h := pLift42C_shift_inner c (x + s + 1) 1; ring_nf at h ⊢; exact h
    have hTvl : B42.lorentzBoost ((omegaParaSurf c s).f x) ((omegaParaSurf c (s + 1)).f x)
        (1 - (-(1 / 2 : ℝ)) / (-2 : ℝ)) vₗ = (1 / 3 : ℝ) • vₖ := by
      have hcomb : (3 : ℝ) • vₗ + vᵢ - (3 : ℝ) • vⱼ = vₖ := by
        simp only [vᵢ, vⱼ, vₗ, vₖ, pLift42C, pLift42, smul_add, smul_sub, smul_smul]; module
      rw [B42.lorentzBoost_apply_of_reps (hmem s) (pLift42C_ne_zero c _) (hmem (s + 1))
        (pLift42C_ne_zero c _) _ vₗ, hij, hB.eq vₗ vⱼ, hjl, hB.eq vₗ vᵢ, hil, ← hcomb,
        show ((1 - -(1 / 2 : ℝ) / -2)⁻¹ - 1) * (-(1 / 2 : ℝ) / -(1 / 2 : ℝ)) = 1 / 3 by norm_num,
        show (1 - -(1 / 2 : ℝ) / -2 - 1) * (-2 / -(1 / 2 : ℝ)) = -1 by norm_num]; module
    obtain ⟨r, _, hr⟩ := mk_rep_mem vₗ (pLift42C_ne_zero c _)
    rw [omegaParaSurf_f c (s + 2) x, hr, map_smul, hTvl, smul_smul]
    exact Submodule.smul_mem _ (r * (1 / 3)) (hmem (s + 3))

end ParabolaFamily42

section OmegaParabolaPair

/-- Plus enveloping congruence `S^+_s` with parabola lift `p(x + s)` in `ℝ^{4,2}`. -/
def omegaParaPlus (s : ℝ) : SmoothIsothermicSurface (pseudoMetric 3 1) 𝓘(ℝ, ℝ) ℝ :=
  omegaParaSurf 0 s
/-- Minus enveloping congruence `S^-_s` with lift `p(x + s) + w_+` in `ℝ^{4,2}`. -/
def omegaParaNeg (s : ℝ) : SmoothIsothermicSurface (pseudoMetric 3 1) 𝓘(ℝ, ℝ) ℝ :=
  omegaParaSurf 1 s
/-- Non-constant isotropic bivector `τ_s(x) = p(x + s) ∧ w_+`. -/
def omegaParaTau (s x : ℝ) : ExteriorAlgebra ℝ (PseudoEuclideanSpace 3 1) :=
  ExteriorAlgebra.ι ℝ (pLift42 (x + s)) * ExteriorAlgebra.ι ℝ wPlus42
private def omegaParaTauFn (s x : ℝ) : V42 →L[ℝ] V42 := wedgeCLM42 (pLift42 (x + s)) wPlus42
private theorem omegaParaTauFn_contDiff (s : ℝ) : ContDiff ℝ ∞ (omegaParaTauFn s) :=
  (wedgeCLM42.contDiff.comp (pLift42_shift_contDiff s)).clm_apply contDiff_const
private theorem omegaParaTauFn_hasDerivAt (s x : ℝ) :
    HasDerivAt (omegaParaTauFn s) (wedgeCLM42 (pDeriv42 (x + s)) wPlus42) x :=
  (wedgeCLM42.flip wPlus42).hasFDerivAt.comp_hasDerivAt x (pLift42_shift_hasDerivAt s x)
/-- Smooth `0`-form realizing `Φ_B(omegaParaTau s)`. -/
def omegaParaTauForm (s : ℝ) :
    SmoothForm 𝓘(ℝ, ℝ) ℝ (PseudoEuclideanSpace 3 1 →L[ℝ] PseudoEuclideanSpace 3 1) 0 :=
  zeroFormOfFn (omegaParaTauFn s) (omegaParaTauFn_contDiff s)
/-- Darboux pair theorem for shifted `omegaParaPlus` surfaces (`μ = -(2 / a²)`). -/
theorem omegaParaPlus_darboux (s a : ℝ) (ha : a ≠ 0) : IsDarbouxPair (pseudoMetric_isSymm 3 1)
    (omegaParaPlus s) (omegaParaPlus (s + a)) (-(2 / a ^ 2)) := omegaParaSurf_darboux 0 s a ha
/-- Darboux pair theorem for shifted `omegaParaNeg` surfaces (`μ = -(2 / a²)`). -/
theorem omegaParaNeg_darboux (s a : ℝ) (ha : a ≠ 0) : IsDarbouxPair (pseudoMetric_isSymm 3 1)
    (omegaParaNeg s) (omegaParaNeg (s + a)) (-(2 / a ^ 2)) := omegaParaSurf_darboux 1 s a ha
/-- Non-vanishing of `d(omegaParaTauForm s)` at every point `x ∈ ℝ`. -/
theorem omegaPara_dTau_ne_zero (s x : ℝ) :
    (mextDerivₗ 𝓘(ℝ, ℝ) 0 (omegaParaTauForm s)).1 x ≠ 0 := fun h ↦ by
  let u1 : TangentSpace 𝓘(ℝ, ℝ) x := (1 : ℝ)
  have h0 : (mextDerivₗ 𝓘(ℝ, ℝ) 0 (omegaParaTauForm s)).1 x ![u1] (basis42 1) = 0 := by rw [h]; rfl
  rw [TauCeti.mextDerivₗ_apply, omegaParaTauForm,
    mextDeriv_zeroFormOfFn_apply _ _ (omegaParaTauFn_hasDerivAt s x) u1] at h0
  change ((1 : ℝ) • wedgeCLM42 (pDeriv42 (x + s)) wPlus42) (basis42 1) = 0 at h0
  rw [one_smul, wedgeCLM42_apply, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι,
    show B42 (basis42 1) (pDeriv42 (x + s)) = 1 by
      rw [pDeriv42, vPlus42_def]; simp [map_add, map_sub, map_smul],
    show B42 (basis42 1) wPlus42 = 0 by rw [wPlus42_def]; simp [map_add],
    one_smul, zero_smul, sub_zero] at h0; exact wPlus42_ne_zero h0

/-- Unconditional non-constant-`τ` isotropic Darboux witness `(omegaParaPlus s, omegaParaNeg s)`
with `η⁻ = η⁺ - dτ`. -/
theorem omegaPara_iso_witness (s : ℝ) :
    IsIsotropicDarbouxWith (pseudoMetric_isSymm 3 1)
      (omegaParaPlus s) (omegaParaNeg s) (omegaParaTau s) (omegaParaTauForm s) := by
  have hw0 (x : ℝ) : B42 (pLift42 x) wPlus42 = 0 := by
    simpa only [pLift42C_zero] using pLift42C_wPlus42_ortho 0 x
  have htauForm : ∀ x y, (omegaParaTauForm s).1 x ![] y = B42.wedgeSkewEndo (omegaParaTau s x) y :=
    fun x y ↦ by rw [omegaParaTauForm, zeroFormOfFn_apply, omegaParaTauFn, wedgeCLM42_apply]; rfl
  have heta_sub : ∀ (x : ℝ) (u : TangentSpace 𝓘(ℝ, ℝ) x) (y : V42), (omegaParaNeg s).eta.1 x ![u] y
      = (omegaParaPlus s).eta.1 x ![u] y - mextDeriv (omegaParaTauForm s).1 x ![u] y :=
    fun x u y ↦ by
      let r : ℝ := u; change (omegaParaNeg s).eta.1 x ![r] y =
        (omegaParaPlus s).eta.1 x ![r] y - mextDeriv (omegaParaTauForm s).1 x ![u] y
      rw [omegaParaPlus, omegaParaNeg, omegaParaSurf_eta_apply, omegaParaSurf_eta_apply,
        omegaParaTauForm, mextDeriv_zeroFormOfFn_apply _ _ (omegaParaTauFn_hasDerivAt s x) u]
      change r • B42.wedgeSkewEndo (ExteriorAlgebra.ι ℝ (pLift42C 1 (x + s)) *
        ExteriorAlgebra.ι ℝ (pDeriv42 (x + s))) y = r • B42.wedgeSkewEndo
        (ExteriorAlgebra.ι ℝ (pLift42C 0 (x + s)) * ExteriorAlgebra.ι ℝ (pDeriv42 (x + s))) y -
        (r • wedgeCLM42 (pDeriv42 (x + s)) wPlus42) y
      rw [smul_apply, wedgeCLM42_apply, pLift42C_zero, pLift42C, one_smul, map_add, add_mul,
        map_add, LinearMap.add_apply, smul_add, iota_anticomm (pDeriv42 (x + s)) wPlus42, map_neg,
        LinearMap.neg_apply, smul_neg, sub_neg_eq_add]
  refine ⟨fun x h ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, htauForm, heta_sub, fun t sec hsec ↦ ?_⟩
  · rw [omegaParaPlus, omegaParaNeg, omegaParaSurf_f, omegaParaSurf_f,
      Projectivization.mk_eq_mk_iff'] at h; rcases h with ⟨a, ha⟩
    have hv := congrArg (B42 · vPlus42) ha
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, pLift42C_vPlus42_inner] at hv
    have ha1 : a = 1 := by linarith
    subst ha1; rw [one_smul] at ha; have hw := congrArg (B42 · wMinus42) ha
    simp [pLift42C, pLift42, vPlus42_def, vMinus42_def, wPlus42_def, wMinus42_def, map_add,
      map_sub, map_smul] at hw
  · obtain ⟨a, _, ha⟩ := mk_rep_mem (pLift42C 0 (x + s)) (pLift42C_ne_zero 0 _)
    obtain ⟨b, _, hb⟩ := mk_rep_mem (pLift42C 1 (x + s)) (pLift42C_ne_zero 1 _)
    rw [omegaParaPlus, omegaParaNeg, omegaParaSurf_f, omegaParaSurf_f, ha, hb]
    have h01 : B42 (pLift42C 0 (x + s)) (pLift42C 1 (x + s)) = 0 := by
      rw [pLift42C_zero, pLift42C, map_add, map_smul, one_smul, hw0]
      have hnull := pLift42C_null 0 (x + s); rw [pLift42C_zero] at hnull; linarith
    simp [h01]
  · obtain ⟨a, ha0, ha⟩ := mk_rep_mem (pLift42C 0 (x + s)) (pLift42C_ne_zero 0 _)
    obtain ⟨b, hb0, hb⟩ := mk_rep_mem (pLift42C 1 (x + s)) (pLift42C_ne_zero 1 _)
    rw [inWedgeTwoLines_iff, Submodule.mem_span_singleton]; refine ⟨(a * b)⁻¹, ?_⟩
    rw [omegaParaPlus, omegaParaNeg, omegaParaSurf_f, omegaParaSurf_f, ha, hb, map_smul, map_smul,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul, mul_assoc (a * b)⁻¹ a b,
      inv_mul_cancel₀ (mul_ne_zero ha0 hb0), one_smul, pLift42C_zero, pLift42C, one_smul, map_add,
      mul_add, ExteriorAlgebra.ι_sq_zero, zero_add]; rfl
  · have hΦ_dΦ : ∀ (x : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) x) (y : V42), (omegaParaTauForm s).1 x ![]
        ((mextDerivₗ 𝓘(ℝ, ℝ) 0 (omegaParaTauForm s)).1 x ![v] y) = 0 := fun x v y ↦ by
      let rv : ℝ := v; rw [TauCeti.mextDerivₗ_apply, omegaParaTauForm, zeroFormOfFn_apply,
        mextDeriv_zeroFormOfFn_apply _ _ (omegaParaTauFn_hasDerivAt s x) v]
      change omegaParaTauFn s x ((rv • wedgeCLM42 (pDeriv42 (x + s)) wPlus42) y) = 0
      rw [omegaParaTauFn, smul_apply, wedgeCLM42_apply, wedgeCLM42_apply,
        LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι]
      have hpd : B42 (pDeriv42 (x + s)) (pLift42 (x + s)) = 0 := by
        rw [(pseudoMetric_isSymm 3 1).eq, ← pLift42C_zero]; exact pLift42C_pDeriv42_ortho 0 _
      simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, hw0,
        pDeriv42_wPlus42_ortho, wPlus42_null, hpd, (pseudoMetric_isSymm 3 1).eq wPlus42
        (pLift42 (x + s)), mul_zero, sub_self, zero_smul]
    have heta_eq : (omegaParaPlus s).eta - mextDerivₗ 𝓘(ℝ, ℝ) 0 (omegaParaTauForm s) =
        (omegaParaNeg s).eta := Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun u ↦
      ContinuousLinearMap.ext fun y ↦ by
        rw [show u = ![u 0] from by ext i; fin_cases i; rfl, heta_sub x (u 0) y]
        change _ - (mextDerivₗ 𝓘(ℝ, ℝ) 0 (omegaParaTauForm s)).1 _ _ _ = _
        rw [TauCeti.mextDerivₗ_apply]; rfl
    have hgu := unipotentGauge_assocConn (pseudoMetric_isSymm 3 1) (omegaParaPlus s).null_line
      (omegaParaPlus s).lift_mem (w := fun _ ↦ wPlus42)
      (fun x ↦ by rw [omegaParaPlus, omegaParaSurf_lift_apply]; exact pLift42C_wPlus42_ortho 0 _)
      (fun x ↦ Submodule.mem_span_singleton.mpr ⟨1, by
        rw [one_smul, omegaParaPlus, omegaParaSurf_lift_apply, pLift42C_zero]; rfl⟩)
      (omegaParaTauForm s) htauForm hΦ_dΦ (omegaParaPlus s).etaWedge_mem
      (omegaParaPlus s).eta_eq_wedgeSkewEndo (fun x ↦ LinearMap.ext fun y ↦ by
        simp [omegaParaTau, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι, ← pLift42C_zero,
          pLift42C_null, wPlus42_null, pLift42C_wPlus42_ortho,
          (pseudoMetric_isSymm 3 1).eq wPlus42]) t hsec
    rwa [heta_eq] at hgu

/-- Every shifted parabola pair `(omegaParaPlus s, omegaParaNeg s)` is a smooth `Ω`-surface. -/
theorem omegaPara_isOmega (s : ℝ) : IsSmoothOmegaSurface (omegaParaPlus s) (omegaParaNeg s) where
  iso := (omegaPara_iso_witness s).toIsIsotropicDarbouxPair
  contact x v := by
    rw [omegaParaPlus, omegaParaNeg, omegaParaSurf_lift, omegaParaSurf_lift_apply,
      mvfderiv_real_of_hasDerivAt (pLift42C_shift_hasDerivAt 0 s x) v]
    let r : ℝ := v; change B42 (r • pDeriv42 (x + s)) (pLift42C 1 (x + s)) = 0
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, (pseudoMetric_isSymm 3 1).eq,
      pLift42C_pDeriv42_ortho, mul_zero]
/-- Unconditional Legendre map witness for `omegaContactElement (omegaPara_isOmega s)`. -/
theorem omegaPara_isLegendre (s : ℝ) :
    IsLegendreMap 𝓘(ℝ, ℝ) (omegaContactElement (omegaPara_isOmega s)) :=
  isLegendreMap_omegaContactElement (omegaPara_isOmega s)

end OmegaParabolaPair

section OmegaParabolaLattice

private theorem omegaParaTau_ne_zero (s x : ℝ) : omegaParaTau s x ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun τ ↦ B42.wedgeSkewEndo τ wMinus42) h
  rw [map_zero, LinearMap.zero_apply, omegaParaTau,
    LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι] at h0
  have hwm_p : B42 wMinus42 (pLift42 (x + s)) = 0 := by
    simp [pLift42, vPlus42_def, vMinus42_def, wMinus42_def, map_add, map_sub, map_smul]
  rw [hwm_p, (pseudoMetric_isSymm 3 1).eq wMinus42 wPlus42, wPlus42_wMinus42_inner, zero_smul,
    zero_sub, neg_eq_zero, smul_eq_zero] at h0
  have hvPos0 : pLift42 (x + s) ≠ 0 := by
    rw [← pLift42C_zero]; exact pLift42C_ne_zero 0 _
  exact hvPos0 (h0.resolve_left (by norm_num))

private theorem omegaPara_ld_step {s s' μ : ℝ} (a : ℝ) (ha : a ≠ 0) (hs : s + a = s')
    (hμ : -(2 / a ^ 2) = μ) :
    IsLieDarbouxTransformWith (omegaParaPlus s) (omegaParaNeg s)
      (omegaParaPlus s') (omegaParaNeg s') μ
      (omegaParaTau s) (omegaParaTauForm s) (omegaParaTau s') (omegaParaTauForm s') := by
  subst hs hμ
  refine ⟨omegaPara_isOmega _, omegaPara_isOmega _, omegaPara_iso_witness _,
    omegaPara_iso_witness _, omegaParaPlus_darboux s a ha, omegaParaNeg_darboux s a ha,
    fun x t ht ↦ ?_⟩
  have hB : B42.IsSymm := pseudoMetric_isSymm 3 1
  set vPos := pLift42 (x + s)
  set vNeg := pLift42C 1 (x + s)
  set vhatPos := pLift42 (x + (s + a))
  have hvPos_eq : vPos = pLift42C 0 (x + s) := (pLift42C_zero (x + s)).symm
  have hvhatPos_eq : vhatPos = pLift42C 0 (x + (s + a)) :=
    (pLift42C_zero (x + (s + a))).symm
  have hmem_p : vPos ∈ ((omegaParaPlus s).f x).submodule := by
    rw [hvPos_eq]
    simpa only [omegaParaPlus, omegaParaSurf_lift_apply] using (omegaParaPlus s).lift_mem x
  have hvPos0 : vPos ≠ 0 := by rw [hvPos_eq]; exact pLift42C_ne_zero 0 _
  have hmem_n : vNeg ∈ ((omegaParaNeg s).f x).submodule := by
    simpa only [omegaParaNeg, omegaParaSurf_lift_apply] using (omegaParaNeg s).lift_mem x
  have hvNeg0 : vNeg ≠ 0 := pLift42C_ne_zero 1 _
  have hmem_hp : vhatPos ∈ ((omegaParaPlus (s + a)).f x).submodule := by
    rw [hvhatPos_eq]
    simpa only [omegaParaPlus, omegaParaSurf_lift_apply] using
      (omegaParaPlus (s + a)).lift_mem x
  have hvhatPos0 : vhatPos ≠ 0 := by rw [hvhatPos_eq]; exact pLift42C_ne_zero 0 _
  have hvNeg_eq : vNeg = vPos + wPlus42 := by simp [vNeg, vPos, pLift42C]
  have hortho_pn : B42 vPos vNeg = 0 := by
    rw [hvNeg_eq, map_add, hvPos_eq, pLift42C_null, pLift42C_wPlus42_ortho, add_zero]
  have hvp_vhp : B42 vhatPos vPos = -(a ^ 2 / 2) := by
    rw [hB.eq, hvPos_eq, hvhatPos_eq, show x + (s + a) = x + s + a by ring]
    exact pLift42C_shift_inner 0 (x + s) a
  have hvn_vhp : B42 vhatPos vNeg = -(a ^ 2 / 2) := by
    rw [hvNeg_eq, map_add, hvp_vhp, hvhatPos_eq, pLift42C_wPlus42_ortho, add_zero]
  have hno_n : B42.NotOrthoLines ((omegaParaNeg s).f x) ((omegaParaPlus (s + a)).f x) :=
    (B42.notOrthoLines_iff_of_mem hmem_n hvNeg0 hmem_hp hvhatPos0).mpr (by
      rw [hB.eq, hvn_vhp]; exact neg_ne_zero.mpr (by positivity))
  have hμ0 : (-(2 / a ^ 2) : ℝ) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero two_ne_zero (pow_ne_zero 2 ha))
  have hw_tau : B42.wedgeSkewEndo (omegaParaTau s x) vhatPos = -(a ^ 2 / 2) • wPlus42 := by
    rw [omegaParaTau, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι]
    change B42 vhatPos vPos • wPlus42 - B42 vhatPos wPlus42 • vPos = _
    rw [hvp_vhp, hvhatPos_eq, pLift42C_wPlus42_ortho, zero_smul, sub_zero]
  have hmem_hn : B42.unipotentGauge (omegaParaTau s x) (-(2 / a ^ 2)) vhatPos ∈
      ((omegaParaNeg (s + a)).f x).submodule := by
    rw [B42.unipotentGauge_apply, hw_tau, smul_smul,
      show -(2 / a ^ 2) * -(a ^ 2 / 2) = 1 by field_simp [ha], one_smul]
    simpa only [omegaParaNeg, omegaParaSurf_lift_apply, vhatPos, pLift42C, one_smul] using
      (omegaParaNeg (s + a)).lift_mem x
  have hint := permiso_intertwine_of_lift hB ((omegaPara_iso_witness s).ne_congruence x)
    ((omegaParaPlus s).null_line x) ((omegaParaNeg s).null_line x)
    ((omegaParaPlus (s + a)).null_line x) hmem_p hvPos0 hmem_n hvNeg0 hmem_hp hvhatPos0
    hortho_pn ((omegaParaPlus_darboux s a ha).not_ortho x) hno_n hμ0
    ((omegaPara_iso_witness s).tau_mem x) (omegaParaTau_ne_zero s x) hmem_hn
  have htauHat : (-(2 / a ^ 2) * B42 vhatPos vPos * B42 vhatPos vNeg)⁻¹ •
      (ExteriorAlgebra.ι ℝ vhatPos * ExteriorAlgebra.ι ℝ
        (B42.wedgeSkewEndo (ExteriorAlgebra.ι ℝ vPos * ExteriorAlgebra.ι ℝ vNeg) vhatPos)) =
      omegaParaTau (s + a) x := by
    have hwedge : B42.wedgeSkewEndo
        (ExteriorAlgebra.ι ℝ vPos * ExteriorAlgebra.ι ℝ vNeg) vhatPos =
        -(a ^ 2 / 2) • wPlus42 := by
      rw [LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι, hvp_vhp, hvn_vhp, hvNeg_eq]
      module
    rw [hvp_vhp, hvn_vhp, hwedge, map_smul, Algebra.mul_smul_comm, smul_smul,
      show (-(2 / a ^ 2) * -(a ^ 2 / 2) * -(a ^ 2 / 2))⁻¹ * -(a ^ 2 / 2) = 1 by
        field_simp [ha], one_smul]
    rfl
  dsimp only at hint
  rw [htauHat] at hint
  exact hint t ht

/-- Explicit `ℕ²`-indexed `OmegaBianchiLattice` in `ℝ^{4,2}` built from shifted conformal
parabolas `(omegaParaPlus (m + 2n), omegaParaNeg (m + 2n))` with `mHoriz = -2`, `mVert = -1/2`. -/
def omegaParaBianchiLattice : OmegaBianchiLattice 𝓘(ℝ, ℝ) ℝ where
  plus := omegaParaDarbouxLattice 0
  neg := omegaParaDarbouxLattice 1
  mHoriz_eq := rfl
  mVert_eq := rfl
  omega m n := omegaPara_isOmega ((m : ℝ) + 2 * (n : ℝ))
  τRow m := omegaParaTau ((m : ℝ) + 2 * (0 : ℕ))
  τRowForm m := omegaParaTauForm ((m : ℝ) + 2 * (0 : ℕ))
  τCol n := omegaParaTau ((0 : ℕ) + 2 * (n : ℝ))
  τColForm n := omegaParaTauForm ((0 : ℕ) + 2 * (n : ℝ))
  τ_origin_eq := rfl
  τRow_ne m x := omegaParaTau_ne_zero _ x
  τCol_ne n x := omegaParaTau_ne_zero _ x
  ld_row m := omegaPara_ld_step 1 one_ne_zero (by push_cast; ring)
    (by dsimp [omegaParaDarbouxLattice]; norm_num)
  ld_col n := omegaPara_ld_step 2 (by norm_num) (by push_cast; ring)
    (by dsimp [omegaParaDarbouxLattice]; norm_num)

private def omegaParaConstCQ (c s : ℝ) (w : V42) (hwL : ∀ y, B42 (pLift42C c y) w = 0)
    (hwD : ∀ y, B42 (pDeriv42 y) w = 0) :
    PolynomialConservedQuantity 𝓘(ℝ, ℝ) ℝ (omegaParaSurf c s).eta 0 :=
  ⟨fun _ _ ↦ w, fun _ ↦ mdifferentiable_const, fun t x u ↦ by
    let ru : ℝ := u
    have heta : (omegaParaSurf c s).eta.1 x ![u] w = 0 := by
      change (omegaParaSurf c s).eta.1 x ![ru] w = 0
      rw [omegaParaSurf_eta_apply, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι,
        (pseudoMetric_isSymm 3 1).eq w (pLift42C c (x + s)), hwL,
        (pseudoMetric_isSymm 3 1).eq w (pDeriv42 (x + s)), hwD]; simp
    simp [assocConn_apply, mvfderiv, mfderiv_const, heta]⟩
private theorem omegaParaConstCQ_ot (c s₁ s₂ : ℝ) (w : V42) (hwL : ∀ y, B42 (pLift42C c y) w = 0)
    (hwD : ∀ y, B42 (pDeriv42 y) w = 0) (lam t x : ℝ) :
    B42 ((omegaParaConstCQ c s₁ w hwL hwD).eval t x) ((omegaParaSurf c s₂).f x).rep = 0 ∧
      (omegaParaConstCQ c s₂ w hwL hwD).eval t x = B42.lorentzBoost ((omegaParaSurf c s₁).f x)
        ((omegaParaSurf c s₂).f x) lam ((omegaParaConstCQ c s₁ w hwL hwD).eval t x) := by
  have hperp (s' : ℝ) (v : V42) (hv : v ∈ ((omegaParaSurf c s').f x).submodule) : B42 w v = 0 := by
    rw [omegaParaSurf_f, Projectivization.submodule_mk, Submodule.mem_span_singleton] at hv
    rcases hv with ⟨r, rfl⟩
    rw [map_smul, smul_eq_mul, (pseudoMetric_isSymm 3 1).eq w (pLift42C c _), hwL, mul_zero]
  have hev (s' : ℝ) : (omegaParaConstCQ c s' w hwL hwD).eval t x = w := by
    simp [PolynomialConservedQuantity.eval_apply, omegaParaConstCQ]
  rw [hev, hev]
  exact ⟨hperp s₂ _ (rep_mem_line _), (B42.lorentzBoost_apply_perp (hperp s₁) (hperp s₂) lam).symm⟩
private def omegaParaConstBDPlus (w : V42) (hw0 : w ≠ 0) (hwL : ∀ y, B42 (pLift42C 0 y) w = 0)
    (hwD : ∀ y, B42 (pDeriv42 y) w = 0) :
    BacklundBoundaryData omegaParaBianchiLattice.toDarbouxLatticePlus 0 :=
  let ot {s₁ s₂ : ℝ} := omegaParaConstCQ_ot 0 s₁ s₂ w hwL hwD
  ⟨fun m ↦ omegaParaConstCQ 0 ((m : ℝ) + 2 * (0 : ℕ)) w hwL hwD,
   fun n ↦ omegaParaConstCQ 0 ((0 : ℕ) + 2 * (n : ℝ)) w hwL hwD, rfl, fun _ ↦ ⟨0, hw0⟩,
   fun _ x ↦ (ot 1 _ x).1, fun _ t _ x ↦ (ot _ t x).2,
   fun _ x ↦ (ot 1 _ x).1, fun _ t _ x ↦ (ot _ t x).2⟩
private def omegaParaConstBDNeg (w : V42) (hw0 : w ≠ 0) (hwL : ∀ y, B42 (pLift42C 1 y) w = 0)
    (hwD : ∀ y, B42 (pDeriv42 y) w = 0) :
    BacklundBoundaryData omegaParaBianchiLattice.toDarbouxLatticeNeg 0 :=
  let ot {s₁ s₂ : ℝ} := omegaParaConstCQ_ot 1 s₁ s₂ w hwL hwD
  ⟨fun m ↦ omegaParaConstCQ 1 ((m : ℝ) + 2 * (0 : ℕ)) w hwL hwD,
   fun n ↦ omegaParaConstCQ 1 ((0 : ℕ) + 2 * (n : ℝ)) w hwL hwD, rfl, fun _ ↦ ⟨0, hw0⟩,
   fun _ x ↦ (ot 1 _ x).1, fun _ t _ x ↦ (ot _ t x).2,
   fun _ x ↦ (ot 1 _ x).1, fun _ t _ x ↦ (ot _ t x).2⟩

private def guichardP0 : V42 := vPlus42 + basis42 3
private def guichardP1 (s x : ℝ) : V42 := (-2 : ℝ) • pLift42C 0 (x + s) + (2 : ℝ) • wPlus42
private theorem guichardP0_inners (y : ℝ) : B42 guichardP0 (pLift42C 0 y) = 2 ∧
    B42 guichardP0 (pDeriv42 y) = 0 ∧ B42 guichardP0 wPlus42 = 0 :=
  ⟨by simp [guichardP0, pLift42C_zero, pLift42, vPlus42_def, vMinus42_def, map_add, map_sub,
      map_smul]; norm_num,
   by simp [guichardP0, pDeriv42, vPlus42_def, map_add, map_sub, map_smul],
   by simp [guichardP0, vPlus42_def, wPlus42_def, map_add]⟩
private def omegaParaGuichardCQ (s : ℝ) : LinearConservedQuantity (omegaParaPlus s).eta :=
  ⟨fun ι x ↦ if ι = 0 then guichardP0 else guichardP1 s x, fun ι ↦ by
    fin_cases ι
    · exact mdifferentiable_const
    · exact (((pLift42C_shift_contDiff 0 s).const_smul (-2 : ℝ)).add contDiff_const :
        ContDiff ℝ ∞ (guichardP1 s)).contMDiff.mdifferentiable (by simp), fun t x u ↦ by
    let ru : ℝ := u
    have hdx : HasDerivAt (fun z : ℝ ↦ guichardP0 + t • guichardP1 s z)
        (t • ((-2 : ℝ) • pDeriv42 (x + s))) x :=
      ((hasDerivAt_const x guichardP0).add ((((pLift42C_shift_hasDerivAt 0 s x).const_smul
        (-2 : ℝ)).add (hasDerivAt_const x ((2 : ℝ) • wPlus42))).congr_deriv (add_zero _)
        |>.const_smul t)).congr_deriv (zero_add _)
    rw [assocConn_apply, show (fun z : ℝ ↦ ∑ ι : Fin 2, (t ^ ι.1) • (if ι = 0 then guichardP0 else
      guichardP1 s z)) = fun z : ℝ ↦ guichardP0 + t • guichardP1 s z from funext fun z ↦ by
      simp [Fin.sum_univ_two], mvfderiv_real_of_hasDerivAt hdx u, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, ↓reduceIte, Fin.val_one, pow_one,
      (by decide : (1 : Fin 2) ≠ 0), map_add, map_smul]
    rw [show (omegaParaPlus s).eta.1 x ![u] guichardP0 = ru • ((2 : ℝ) • pDeriv42 (x + s)) by
        change (omegaParaPlus s).eta.1 x ![ru] guichardP0 = _
        rw [omegaParaPlus, omegaParaSurf_eta_apply, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι,
          (guichardP0_inners (x + s)).1, (guichardP0_inners (x + s)).2.1, zero_smul, sub_zero],
      show (omegaParaPlus s).eta.1 x ![u] (guichardP1 s x) = 0 by
        change (omegaParaPlus s).eta.1 x ![ru] (guichardP1 s x) = 0
        rw [omegaParaPlus, omegaParaSurf_eta_apply, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι,
          guichardP1]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          pLift42C_null, pLift42C_pDeriv42_ortho, (pseudoMetric_isSymm 3 1).eq wPlus42
          (pLift42C 0 (x + s)), pLift42C_wPlus42_ortho, (pseudoMetric_isSymm 3 1).eq wPlus42
          (pDeriv42 (x + s)), pDeriv42_wPlus42_ortho, mul_zero, add_zero, zero_smul, sub_self,
          smul_zero], smul_zero, add_zero]
    change ru • t • (-2 : ℝ) • pDeriv42 (x + s) + t • ru • (2 : ℝ) • pDeriv42 (x + s) = 0; module⟩
private theorem omegaParaGuichardCQ_ot {s s' μ : ℝ} (a : ℝ) (ha : a ≠ 0) (hs : s + a = s')
    (hμ : -(2 / a ^ 2) = μ) (x : ℝ) :
    B42 ((omegaParaGuichardCQ s).eval μ x) ((omegaParaPlus s').f x).rep = 0 ∧
      ∀ t, t ≠ μ → (omegaParaGuichardCQ s').eval t x =
        B42.lorentzBoost ((omegaParaPlus s).f x) ((omegaParaPlus s').f x)
          (1 - t / μ) ((omegaParaGuichardCQ s).eval t x) := by
  subst hs hμ
  have hev (s' t : ℝ) : (omegaParaGuichardCQ s').eval t x = guichardP0 + t • guichardP1 s' x := by
    simp [PolynomialConservedQuantity.eval_apply, Fin.sum_univ_two, omegaParaGuichardCQ]
  refine ⟨by obtain ⟨r, _, hr⟩ := mk_rep_mem (pLift42C 0 (x + (s + a))) (pLift42C_ne_zero 0 _)
             rw [hev, omegaParaPlus, omegaParaSurf_f, hr, show x + (s + a) = x + s + a by ring,
               guichardP1]
             simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
               (guichardP0_inners (x + s + a)).1, pLift42C_shift_inner,
               (pseudoMetric_isSymm 3 1).eq wPlus42 (pLift42C 0 (x + s + a)),
               pLift42C_wPlus42_ortho, mul_zero, add_zero]; field_simp [ha]; ring, fun t ht ↦ ?_⟩
  set lam := 1 - t / -(2 / a ^ 2); set v := pLift42C 0 (x + s); set v' := pLift42C 0 (x + s + a)
  have hlam : lam ≠ 0 := sub_ne_zero.mpr fun h ↦ ht ((div_eq_one_iff_eq (neg_ne_zero.mpr
    (div_ne_zero two_ne_zero (pow_ne_zero 2 ha)))).mp h.symm)
  have hlam_eq : lam = 1 + a ^ 2 * t / 2 := by simp only [lam]; field_simp [ha]; ring
  have hvv' : B42 v v' = -(a ^ 2 / 2) := pLift42C_shift_inner 0 (x + s) a
  have hm1 : v ∈ ((omegaParaPlus s).f x).submodule := by
    simpa only [omegaParaPlus, omegaParaSurf_lift_apply] using (omegaParaPlus s).lift_mem x
  have hm2 : v' ∈ ((omegaParaPlus (s + a)).f x).submodule := by
    rw [show v' = pLift42C 0 (x + (s + a)) by rw [show x + (s + a) = x + s + a by ring]]
    simpa only [omegaParaPlus, omegaParaSurf_lift_apply] using (omegaParaPlus (s + a)).lift_mem x
  have hGv := B42.lorentzBoost_apply_left ((omegaParaPlus s).null_line x)
    ((B42.notOrthoLines_iff_of_mem hm1 (pLift42C_ne_zero 0 _) hm2 (pLift42C_ne_zero 0 _)).mpr
      (by rw [hvv']; exact neg_ne_zero.mpr (by positivity))) hm1 lam
  have hGw : B42.lorentzBoost ((omegaParaPlus s).f x) ((omegaParaPlus (s + a)).f x) lam wPlus42 =
      wPlus42 := by
    rw [B42.lorentzBoost_apply_of_reps hm1 (pLift42C_ne_zero 0 _) hm2 (pLift42C_ne_zero 0 _) lam
      wPlus42, (pseudoMetric_isSymm 3 1).eq wPlus42 v', pLift42C_wPlus42_ortho,
      (pseudoMetric_isSymm 3 1).eq wPlus42 v, pLift42C_wPlus42_ortho]; simp
  have hGp0 : B42.lorentzBoost ((omegaParaPlus s).f x) ((omegaParaPlus (s + a)).f x) lam guichardP0
      = guichardP0 + (2 * t * lam⁻¹) • v + (-2 * t) • v' := by
    rw [B42.lorentzBoost_apply_of_reps hm1 (pLift42C_ne_zero 0 _) hm2 (pLift42C_ne_zero 0 _) lam
      guichardP0, hvv', (guichardP0_inners (x + s + a)).1, (guichardP0_inners (x + s)).1,
      show (lam⁻¹ - 1) * (2 / -(a ^ 2 / 2)) = 2 * t * lam⁻¹ by
        field_simp [ha, hlam]; rw [hlam_eq]; ring,
      show (lam - 1) * (2 / -(a ^ 2 / 2)) = -2 * t by rw [hlam_eq]; field_simp [ha]; ring]
  rw [hev, hev, guichardP1, guichardP1, show x + (s + a) = x + s + a by ring]
  change guichardP0 + t • ((-2 : ℝ) • v' + (2 : ℝ) • wPlus42) = B42.lorentzBoost
    ((omegaParaPlus s).f x) ((omegaParaPlus (s + a)).f x) lam (guichardP0 + t •
      ((-2 : ℝ) • v + (2 : ℝ) • wPlus42))
  simp only [map_add, map_smul, hGp0, hGv, hGw]; module
private def omegaParaGuichardBD :
    BacklundBoundaryData omegaParaBianchiLattice.toDarbouxLatticePlus 1 :=
  let hH (m : ℕ) := omegaParaGuichardCQ_ot (s := (m : ℝ) + 2 * (0 : ℕ))
    (s' := ((m + 1 : ℕ) : ℝ) + 2 * (0 : ℕ)) (μ := -2) 1 one_ne_zero (by push_cast; ring)
    (by norm_num)
  let hV (n : ℕ) := omegaParaGuichardCQ_ot (s := (0 : ℕ) + 2 * (n : ℝ))
    (s' := (0 : ℕ) + 2 * ((n + 1 : ℕ) : ℝ)) (μ := -(1 / 2)) 2 (by norm_num)
    (by push_cast; ring) (by norm_num)
  ⟨fun m ↦ omegaParaGuichardCQ ((m : ℝ) + 2 * (0 : ℕ)),
   fun n ↦ omegaParaGuichardCQ ((0 : ℕ) + 2 * (n : ℝ)), rfl, fun _ ↦ ⟨0, fun h ↦ by
     have h0 := congrArg (B42 (basis42 3)) h
     dsimp [omegaParaGuichardCQ, guichardP0] at h0; rw [vPlus42_def] at h0; simp [map_add] at h0⟩,
   fun m x ↦ (hH m x).1, fun m t ht x ↦ (hH m x).2 t ht,
   fun n x ↦ (hV n x).1, fun n t ht x ↦ (hV n x).2 t ht⟩

private theorem basis42_ne_zero (i : Fin 6) : basis42 i ≠ 0 := fun h ↦ by
  have h0 := congrArg (B42 (basis42 i)) h; fin_cases i <;> simp at h0
private theorem pLift42C_ortho_e3 (c y : ℝ) : B42 (pLift42C c y) (basis42 3) = 0 := by
  simp [pLift42C, pLift42, vPlus42_def, vMinus42_def, wPlus42_def, map_add, map_sub, map_smul]
private theorem pLift42C0_ortho_e5 (y : ℝ) : B42 (pLift42C 0 y) (basis42 5) = 0 := by
  simp [pLift42C_zero, pLift42, vPlus42_def, vMinus42_def, map_add, map_sub, map_smul]
private theorem pDeriv42_ortho_e3 (y : ℝ) : B42 (pDeriv42 y) (basis42 3) = 0 := by
  rw [pDeriv42, vPlus42_def]; simp [map_add, map_sub, map_smul]
private theorem pDeriv42_ortho_e5 (y : ℝ) : B42 (pDeriv42 y) (basis42 5) = 0 := by
  rw [pDeriv42, vPlus42_def]; simp [map_add, map_sub, map_smul]

/-- Unconditional witness of Theorem 3.2 (`discreteOmega_from_lieDarboux_lattice`). -/
theorem omegaParaLattice_discreteOmega_witness : IsDiscreteOmegaSurface
    (omegaParaBianchiLattice.samplePlus 0) (omegaParaBianchiLattice.sampleNeg 0) :=
  discreteOmega_from_lieDarboux_lattice omegaParaBianchiLattice 0
/-- Unconditional witness of Corollary 3.3 (`d = 1`). -/
theorem omegaParaLattice_discreteSpecialOmega_witness : IsDiscreteOmegaSurface
    (omegaParaBianchiLattice.samplePlus 0) (omegaParaBianchiLattice.sampleNeg 0) ∧
    IsDiscreteSpecialIsothermic (pseudoMetric 3 1) natQuadGrid
      (omegaParaBianchiLattice.samplePlus 0) 1 :=
  discreteSpecialOmega_from_backlundLieDarboux_lattice omegaParaBianchiLattice omegaParaGuichardBD 0
/-- Unconditional witness of Section 3.2.1 (Riemannian case, timelike `e₅`). -/
theorem omegaParaLattice_riemannian_witness : IsDiscreteRiemannianIsothermicViaOmega
    (omegaParaBianchiLattice.samplePlus 0) (omegaParaBianchiLattice.sampleNeg 0) (basis42 5) :=
  discreteRiemannianIsothermicViaOmega_from_lattice omegaParaBianchiLattice
    (omegaParaConstBDPlus (basis42 5) (basis42_ne_zero 5) pLift42C0_ortho_e5 pDeriv42_ortho_e5)
    (basis42 5) (basis42_ne_zero 5) (by simp) (fun _ ↦ rfl) 0
/-- Unconditional witness of Section 3.2.1 (Lorentzian case, spacelike `e₃`). -/
theorem omegaParaLattice_lorentzian_witness : IsDiscreteLorentzianIsothermicViaOmega
    (omegaParaBianchiLattice.samplePlus 0) (omegaParaBianchiLattice.sampleNeg 0) (basis42 3) :=
  discreteLorentzianIsothermicViaOmega_from_lattice omegaParaBianchiLattice
    (omegaParaConstBDPlus (basis42 3) (basis42_ne_zero 3) (pLift42C_ortho_e3 0) pDeriv42_ortho_e3)
    (basis42 3) (basis42_ne_zero 3) (by simp) (fun _ ↦ rfl) 0
/-- Unconditional witness of Corollary 3.4 (Guichard surface). -/
theorem omegaParaLattice_guichard_witness : IsDiscreteGuichardSurface
    (omegaParaBianchiLattice.samplePlus 0) (omegaParaBianchiLattice.sampleNeg 0) :=
  discreteGuichard_from_eisenhart_lattice omegaParaBianchiLattice omegaParaGuichardBD (fun x ↦ by
    simp only [omegaParaGuichardBD, omegaParaGuichardCQ, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]
    exact ⟨by rw [guichardP1]; simp only [map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, pLift42C_null, wPlus42_null, pLift42C_wPlus42_ortho,
        (pseudoMetric_isSymm 3 1).eq wPlus42 (pLift42C 0 _)]; ring,
      by rw [guichardP1, map_add, map_smul, map_smul,
        (guichardP0_inners (x + ((0 : ℕ) + 2 * (0 : ℕ)))).1,
        (guichardP0_inners (x + ((0 : ℕ) + 2 * (0 : ℕ)))).2.2]; norm_num,
      by rw [guichardP0, vPlus42_def]; simp [map_add]⟩) 0
/-- Unconditional witness of Corollary 3.5 (`L`-isothermic surface, `w_+`). -/
theorem omegaParaLattice_lIsothermic_witness : IsDiscreteLIsothermicSurface
    (omegaParaBianchiLattice.samplePlus 0) (omegaParaBianchiLattice.sampleNeg 0) :=
  discreteLIsothermic_from_bianchiDarboux_lattice omegaParaBianchiLattice
    (omegaParaConstBDPlus wPlus42 wPlus42_ne_zero (pLift42C_wPlus42_ortho 0)
      pDeriv42_wPlus42_ortho) (fun _ ↦ wPlus42_null) 0
/-- Unconditional witness of Corollary 3.6 (linear Weingarten surface, `e₃`). -/
theorem omegaParaLattice_linearWeingarten_witness : IsDiscreteLinearWeingartenSurface
    (omegaParaBianchiLattice.samplePlus 0) (omegaParaBianchiLattice.sampleNeg 0) :=
  discreteLinearWeingarten_from_lattice omegaParaBianchiLattice
    (omegaParaConstBDPlus (basis42 3) (basis42_ne_zero 3) (pLift42C_ortho_e3 0) pDeriv42_ortho_e3)
    (omegaParaConstBDNeg (basis42 3) (basis42_ne_zero 3) (pLift42C_ortho_e3 1) pDeriv42_ortho_e3) 0
/-- Unconditional witness of Corollary 3.7 (Bryant/Bianchi LW, `e₅` and `w_+`). -/
theorem omegaParaLattice_bryantBianchiLW_witness : IsDiscreteBryantOrBianchiLW
    (omegaParaBianchiLattice.samplePlus 0) (omegaParaBianchiLattice.sampleNeg 0) :=
  discreteBryantOrBianchiLW_from_lattice omegaParaBianchiLattice
    (omegaParaConstBDPlus (basis42 5) (basis42_ne_zero 5) pLift42C0_ortho_e5 pDeriv42_ortho_e5)
    (omegaParaConstBDNeg wPlus42 wPlus42_ne_zero (pLift42C_wPlus42_ortho 1) pDeriv42_wPlus42_ortho)
    (Or.inr fun _ ↦ wPlus42_null) 0

end OmegaParabolaLattice

end Papers.arxiv_2603_21870
