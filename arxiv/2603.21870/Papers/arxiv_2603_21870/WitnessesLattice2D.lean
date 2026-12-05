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

public import Papers.arxiv_2603_21870.Witnesses2D
public import Papers.arxiv_2603_21870.WitnessesLattice

import PaperLib.Geometry.DifferentialGeometry.LorentzBoost
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_21870.SmoothIsothermic

/-!
# Explicit 2D Shifted Cylinder `ℕ²` Bäcklund Lattice Witness in `ℝ^{4,1}`

Constructs an explicit, non-degenerate 2-dimensional (`M = ℝ × ℝ`) `ℕ²`-indexed `BacklundLattice`
witness of vertically shifted round cylinders in Euclidean `ℝ³ ⊂ ℙ(ℒ) ⊂ ℙ(ℝ^{4,1})`
(`cylBacklundLattice`, `𝔮 = -(1/2) • v_+`, `H = -1/2`), proving unconditional non-vacuity of
Theorem 2.10 (`backlundLattice_discreteSpecialIsothermic`) and Corollary 3.1
(`cmc_euclidean_discrete_from_bianchi_lattice`) from `arXiv:2603.21870`.
-/

public section
noncomputable section

namespace Papers.arxiv_2603_21870

open Module Projectivization TauCeti
open scoped ContDiff Manifold BigOperators

section CylinderLattice

private theorem lin_comb_eval {V : Type*} [AddCommGroup V] [Module ℝ V] (L : V →ₗ[ℝ] V)
    {x a1 a2 e1 e2 y : V} {q1 q2 t : ℝ} (hx : x = q1 • a1 + q2 • a2)
    (h1 : L a1 = (t / 2) • e1) (h2 : L a2 = (t * -(1 / 2 : ℝ)) • e2)
    (hy : y = (q1 / 2) • e1 - (q2 / 2) • e2) : L x = t • y := by
  rw [hx, L.map_add, L.map_smul, L.map_smul, h1, h2, hy]; module

private theorem cylLift_shift_inner (u v b : ℝ) :
    pseudoMetric 3 0 (cylLift (u, v)) (cylLift (u, v + b)) = -(b ^ 2 / 2) := by
  rw [cylBilin_eq]; simp only [cylLift_def, cylVPlus_def, cylVMinus_def, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  norm_num; linear_combination Real.cos_sq_add_sin_sq u

private theorem cylLift_shift_ortho_u (u v b : ℝ) :
    pseudoMetric 3 0 (cylLift (u, v + b)) (cylSigmaU (u, v)) = 0 := by
  rw [cylBilin_eq]; simp only [cylLift_def, cylSigmaU_def, cylVPlus_def, cylVMinus_def,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]; norm_num; ring

private theorem cylLift_shift_inner_v (u v b : ℝ) :
    pseudoMetric 3 0 (cylLift (u, v + b)) (cylSigmaV (u, v)) = b := by
  rw [cylBilin_eq]; simp only [cylLift_def, cylSigmaV_def, cylVPlus_def, cylVMinus_def,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]; norm_num; ring

private theorem cylLift_shift_sub (u v b : ℝ) :
    cylLift (u, v + b) - cylLift (u, v) = (b / 2) • (cylSigmaV (u, v) + cylSigmaV (u, v + b)) := by
  ext i; simp only [cylLift_def, cylSigmaV_def, cylVPlus_def, cylVMinus_def, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; fin_cases i <;> simp <;> ring

private theorem cylSigmaU_shift (u v s : ℝ) : cylSigmaU (u, v + s) = cylSigmaU (u, v) := by
  simp only [cylSigmaU_def]

/-- Shifted 2D round cylinder surface `σ_s(u, v) = cylLift (u, v + s)` in `ℙ(ℒ) ⊂ ℙ(ℝ^{4,1})`. -/
def cylShiftSurface (s : ℝ) : SmoothIsothermicSurface (pseudoMetric 3 0) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  shiftSurface cylinderSurface (0, s)

private theorem cylShiftSurface_lift_eq (s : ℝ) (p : ℝ × ℝ) :
    (cylShiftSurface s).lift p = cylLift (p.1, p.2 + s) := by
  rw [cylShiftSurface, shiftSurface_lift, cylinderSurface_lift,
    show p + (0, s) = (p.1, p.2 + s) by ext <;> simp]

private theorem cylShiftSurface_lift_hasFDerivAt (s : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (cylShiftSurface s).lift
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (cylSigmaU (p.1, p.2 + s)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (cylSigmaV (p.1, p.2 + s))) p := by
  have hp : p + (0, s) = (p.1, p.2 + s) := by ext <;> simp
  have hcomp := (cylLift_hasFDerivAt (p + (0, s))).comp p ((hasFDerivAt_id p).add_const (0, s))
  rw [hp, ContinuousLinearMap.comp_id] at hcomp
  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
    rw [cylShiftSurface, shiftSurface_lift, cylinderSurface_lift]; rfl)

private theorem cylShift_parallel (s b : ℝ) (hb : b ≠ 0) (p : ℝ × ℝ)
    (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    assocConn (cylShiftSurface s).eta (4 / b ^ 2) (cylShiftSurface (s + b)).lift p w ∈
      ((cylShiftSurface (s + b)).f p).submodule := by
  let q : ℝ × ℝ := w
  set p₁ : ℝ × ℝ := (p.1, p.2 + s); set p₂ : ℝ × ℝ := (p.1, p.2 + s + b)
  have hp1 : p + (0, s) = p₁ := by ext <;> simp [p₁]
  have hp2' : (p.1, p.2 + (s + b)) = p₂ := by ext <;> simp [p₂, add_assoc]
  have hfd := cylShiftSurface_lift_hasFDerivAt (s + b) p
  rw [hp2'] at hfd
  have hmv : mvfderiv 𝓘(ℝ, ℝ × ℝ) (cylShiftSurface (s + b)).lift p w =
      q.1 • cylSigmaU p₁ + q.2 • cylSigmaV p₂ := by
    rw [mvfderiv_eq_fderiv, hfd.fderiv]; change q.1 • cylSigmaU p₂ + q.2 • cylSigmaV p₂ = _
    rw [cylSigmaU_shift p.1 (p.2 + s) b]
  have heta : (cylShiftSurface s).eta.1 p ![w] ((cylShiftSurface (s + b)).lift p) =
      (-(q.1 * b ^ 2 / 4)) • cylSigmaU p₁ +
        q.2 • ((b ^ 2 / 4) • cylSigmaV p₁ + (b / 2) • cylLift p₁) := by
    rw [cylShiftSurface, shiftSurface_eta, shiftForm_apply, cylinderSurface_eta,
      cylShiftSurface_lift_eq, hp2', hp1]
    change cylEta.1 p₁ ![q] (cylLift p₂) = _
    rw [cylEta_apply, LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι,
      LinearMap.BilinForm.wedgeSkewEndo_ι_mul_ι,
      (pseudoMetric_isSymm 3 0).eq (cylLift p₂) (cylLift p₁), cylLift_shift_inner p.1 (p.2 + s) b,
      cylLift_shift_ortho_u p.1 (p.2 + s) b, cylLift_shift_inner_v p.1 (p.2 + s) b]; module
  rw [assocConn_apply, hmv, heta]
  have hcomb : q.1 • cylSigmaU p₁ + q.2 • cylSigmaV p₂ +
      (4 / b ^ 2) • ((-(q.1 * b ^ 2 / 4)) • cylSigmaU p₁ +
        q.2 • ((b ^ 2 / 4) • cylSigmaV p₁ + (b / 2) • cylLift p₁)) =
      (q.2 * (2 / b)) • (cylShiftSurface (s + b)).lift p := by
    rw [cylShiftSurface_lift_eq, hp2',
      eq_add_of_sub_eq' (cylLift_shift_sub p.1 (p.2 + s) b)]; simp only [smul_add, smul_smul]
    rw [show (4 / b ^ 2) * -(q.1 * b ^ 2 / 4) = -q.1 by field_simp [hb],
      show (4 / b ^ 2) * (q.2 * (b ^ 2 / 4)) = q.2 by field_simp [hb],
      show (4 / b ^ 2) * (q.2 * (b / 2)) = q.2 * (2 / b) by field_simp [hb]; ring,
      show q.2 * (2 / b) * (b / 2) = q.2 by field_simp [hb]]; module
  rw [hcomb]; exact Submodule.smul_mem _ _ ((cylShiftSurface (s + b)).lift_mem p)

/-- Any two vertically shifted round cylinders `σ_s` and `σ_{s + b}` (`b ≠ 0`) form a Darboux
pair with spectral parameter `μ = 4 / b ^ 2`. -/
theorem cylShift_darboux (s b : ℝ) (hb : b ≠ 0) :
    IsDarbouxPair (pseudoMetric_isSymm 3 0) (cylShiftSurface s)
      (cylShiftSurface (s + b)) (4 / b ^ 2) := by
  have hμ : (4 : ℝ) / b ^ 2 ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 2 hb)
  have hden (z : ℝ × ℝ) : pseudoMetric 3 0 ((cylShiftSurface s).lift z)
      ((cylShiftSurface (s + b)).lift z) = -(b ^ 2 / 2) := by
    rw [cylShiftSurface_lift_eq, cylShiftSurface_lift_eq,
      show (z.1, z.2 + (s + b)) = (z.1, (z.2 + s) + b) by ext <;> simp [add_assoc],
      cylLift_shift_inner]
  have hno (z : ℝ × ℝ) : (pseudoMetric 3 0).NotOrthoLines
      ((cylShiftSurface s).f z) ((cylShiftSurface (s + b)).f z) :=
    ((pseudoMetric 3 0).notOrthoLines_iff_of_mem ((cylShiftSurface s).lift_mem z)
      ((cylShiftSurface s).lift_ne_zero z) ((cylShiftSurface (s + b)).lift_mem z)
      ((cylShiftSurface (s + b)).lift_ne_zero z)).mpr
      (by rw [hden z]; exact neg_ne_zero.mpr (by positivity))
  refine ⟨hμ, hno, cylShift_parallel s b hb,
    gauge_compat_of_constDen (cylShiftSurface s) (cylShiftSurface (s + b)) hμ hden hno
      (fun p ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (cylSigmaU (p.1, p.2 + s)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (cylSigmaV (p.1, p.2 + s)))
      (fun p ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (cylSigmaU (p.1, p.2 + (s + b))) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (cylSigmaV (p.1, p.2 + (s + b))))
      (cylShiftSurface_lift_hasFDerivAt s) (cylShiftSurface_lift_hasFDerivAt (s + b)) ?_⟩
  intro t ht p w y; dsimp only; let q : ℝ × ℝ := w
  have hp1 : p + (0, s) = (p.1, p.2 + s) := by ext <;> simp
  have hp2 : p + (0, s + b) = (p.1, p.2 + s + b) := by ext <;> simp [add_assoc]
  have hp2' : (p.1, p.2 + (s + b)) = (p.1, p.2 + s + b) := by ext <;> simp [add_assoc]
  have hl1 : (cylShiftSurface s).lift p = cylLift (p.1, p.2 + s) := cylShiftSurface_lift_eq s p
  have hl2 : (cylShiftSurface (s + b)).lift p = cylLift (p.1, p.2 + s + b) := by
    rw [cylShiftSurface_lift_eq, hp2']
  have hmem1 : cylLift (p.1, p.2 + s) ∈ ((cylShiftSurface s).f p).submodule :=
    hl1 ▸ (cylShiftSurface s).lift_mem p
  have hmem2 : cylLift (p.1, p.2 + s + b) ∈ ((cylShiftSurface (s + b)).f p).submodule :=
    hl2 ▸ (cylShiftSurface (s + b)).lift_mem p
  have hpt_u := lorentzBoost_ortho_gauge_pointwise (pseudoMetric_isSymm 3 0)
    hmem1 (cylLift_ne_zero _) hmem2 (cylLift_ne_zero _)
    (cylLift_null _) (cylLift_null _) hb (cylLift_shift_inner p.1 (p.2 + s) b)
    (cylLift_ortho_u _) (cylLift_shift_ortho_u p.1 (p.2 + s) b) ht y
  have hμ_eq : -(2 / (-(1 / 2 : ℝ) * b ^ 2)) = 4 / b ^ 2 := by field_simp [hb]; ring
  have hpt_v := lorentzBoost_shift_gauge_pointwise (pseudoMetric_isSymm 3 0)
    hmem1 (cylLift_ne_zero _) hmem2 (cylLift_ne_zero _)
    (cylLift_null _) (cylLift_null _) hb (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)
    (cylLift_shift_inner p.1 (p.2 + s) b) (cylLift_ortho_v _) (cylLift_ortho_v _)
    (cylLift_shift_inner_v p.1 (p.2 + s) b)
    (by have h := cylLift_shift_inner_v p.1 (p.2 + s +
      b) (-b); simpa only [add_neg_cancel_right] using h)
    (cylLift_shift_sub p.1 (p.2 + s) b) (by rwa [hμ_eq]) y
  dsimp only at hpt_u hpt_v; rw [hμ_eq] at hpt_v
  have hdv_q : ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (cylSigmaU (p.1, p.2 + s)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (cylSigmaV (p.1, p.2 + s))) q =
      q.1 • cylSigmaU (p.1, p.2 + s) + q.2 • cylSigmaV (p.1, p.2 + s) := rfl
  have hdv'_q : ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (cylSigmaU (p.1, p.2 + (s + b))) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (cylSigmaV (p.1, p.2 + (s + b)))) q =
      q.1 • cylSigmaU (p.1, p.2 + s) + q.2 • cylSigmaV (p.1, p.2 + s + b) := by
    change q.1 • cylSigmaU (p.1, p.2 + (s + b)) + q.2 • cylSigmaV (p.1, p.2 + (s + b)) = _
    rw [hp2', cylSigmaU_shift p.1 (p.2 + s) b]
  set lam := (1 - t / (4 / b ^ 2))
  set eU1 := (pseudoMetric 3 0).wedgeSkewEndo
    (ExteriorAlgebra.ι ℝ (cylLift (p.1, p.2 + s)) * ExteriorAlgebra.ι ℝ (cylSigmaU (p.1, p.2 + s)))
    ((pseudoMetric 3 0).lorentzBoost ((cylShiftSurface s).f p) ((cylShiftSurface (s + b)).f p)
      lam⁻¹ y)
  set eV1 := (pseudoMetric 3 0).wedgeSkewEndo
    (ExteriorAlgebra.ι ℝ (cylLift (p.1, p.2 + s)) * ExteriorAlgebra.ι ℝ (cylSigmaV (p.1, p.2 + s)))
    ((pseudoMetric 3 0).lorentzBoost ((cylShiftSurface s).f p) ((cylShiftSurface (s + b)).f p)
      lam⁻¹ y)
  have heta1 : (cylShiftSurface s).eta.1 p ![w]
        ((pseudoMetric 3 0).lorentzBoost ((cylShiftSurface s).f p)
          ((cylShiftSurface (s + b)).f p) lam⁻¹ y) =
      q.1 • ((1 / 2 : ℝ) • eU1) - q.2 • ((1 / 2 : ℝ) • eV1) := by
    have h1 : (cylShiftSurface s).eta.1 p ![w]
          ((pseudoMetric 3 0).lorentzBoost ((cylShiftSurface s).f p)
            ((cylShiftSurface (s + b)).f p) lam⁻¹ y) =
        cylEta.1 (p + (0, s)) ![q]
          ((pseudoMetric 3 0).lorentzBoost ((cylShiftSurface s).f p)
            ((cylShiftSurface (s + b)).f p) lam⁻¹ y) := by
      rw [cylShiftSurface, shiftSurface_eta, shiftForm_apply, cylinderSurface_eta]; rfl
    rw [h1, cylEta_apply, hp1]; change (q.1 / 2) • eU1 - (q.2 / 2) • eV1 = _; module
  have heta2 : (cylShiftSurface (s + b)).eta.1 p ![w] y =
      (q.1 / 2) • (pseudoMetric 3 0).wedgeSkewEndo
        (ExteriorAlgebra.ι ℝ (cylLift (p.1, p.2 + s + b)) *
          ExteriorAlgebra.ι ℝ (cylSigmaU (p.1, p.2 + s))) y -
      (q.2 / 2) • (pseudoMetric 3 0).wedgeSkewEndo
        (ExteriorAlgebra.ι ℝ (cylLift (p.1, p.2 + s + b)) *
          ExteriorAlgebra.ι ℝ (cylSigmaV (p.1, p.2 + s + b))) y := by
    have h2 : (cylShiftSurface (s + b)).eta.1 p ![w] y = cylEta.1 (p + (0, s + b)) ![q] y := by
      rw [cylShiftSurface, shiftSurface_eta, shiftForm_apply, cylinderSurface_eta]; rfl
    rw [h2, cylEta_apply, hp2, cylSigmaU_shift p.1 (p.2 + s) b]
  have hComb := boostTerm_comb (pseudoMetric 3 0) y (cylLift (p.1, p.2 + s))
    (cylLift (p.1, p.2 + s + b)) (cylSigmaU (p.1, p.2 + s)) (cylSigmaU (p.1, p.2 + s))
    (cylSigmaV (p.1, p.2 + s)) (cylSigmaV (p.1, p.2 + s + b))
    ((t / 2) • eU1) ((t / 2) • eV1)
    ((lam - 1) / -(b ^ 2 / 2)) ((lam⁻¹ - 1) / -(b ^ 2 / 2)) q.1 q.2
  rw [hl1, hl2, hdv_q, hdv'_q, heta1,
    show t • (q.1 • ((1 / 2 : ℝ) • eU1) - q.2 • ((1 / 2 : ℝ) • eV1)) =
      q.1 • ((t / 2) • eU1) - q.2 • ((t / 2) • eV1) by module]
  rw [show -((t / 2) • eV1) = (t * -(1 / 2 : ℝ)) • eV1 by module] at hComb
  exact lin_comb_eval _ hComb hpt_u hpt_v heta2

private def cylShiftCQ (s : ℝ) : LinearConservedQuantity (cylShiftSurface s).eta :=
  shiftCQ cylLinearCQ (0, s)

private theorem cylShiftCQ_coeff_zero (s : ℝ) (p : ℝ × ℝ) :
    (cylShiftCQ s).coeff 0 p = -(1 / 2 : ℝ) • cylVPlus := by
  rw [cylShiftCQ, shiftCQ_coeff]; exact cylLinearCQ_coeff_zero _

private theorem cylShiftCQ_coeff_one (s : ℝ) (p : ℝ × ℝ) :
    (cylShiftCQ s).coeff 1 p = cylY (p.1, p.2 + s) := by
  rw [cylShiftCQ, shiftCQ_coeff, cylLinearCQ_coeff_one,
    show p + (0, s) = (p.1, p.2 + s) by ext <;> simp]

private theorem cylShiftCQ_trans (s b : ℝ) (hb : b ≠ 0) (t : ℝ) (ht : t ≠ 4 / b ^ 2) (p : ℝ × ℝ) :
    (cylShiftCQ (s + b)).eval t p =
      (pseudoMetric 3 0).lorentzBoost ((cylShiftSurface s).f p) ((cylShiftSurface (s + b)).f p)
        (1 - t / (4 / b ^ 2)) ((cylShiftCQ s).eval t p) := by
  set p₂ : ℝ × ℝ := (p.1, p.2 + s + b)
  have hp2' : (p.1, p.2 + (s + b)) = p₂ := by ext <;> simp [p₂, add_assoc]
  have hμ : (4 : ℝ) / b ^ 2 ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 2 hb)
  set lam := 1 - t / (4 / b ^ 2)
  have hlam : lam ≠ 0 := sub_ne_zero.mpr fun h ↦ ht ((div_eq_one_iff_eq hμ).mp h.symm)
  have hmem1 : cylLift (p.1, p.2 + s) ∈ ((cylShiftSurface s).f p).submodule :=
    cylShiftSurface_lift_eq s p ▸ (cylShiftSurface s).lift_mem p
  have hmem2 : cylLift p₂ ∈ ((cylShiftSurface (s + b)).f p).submodule := by
    rw [← hp2', ← cylShiftSurface_lift_eq]; exact (cylShiftSurface (s + b)).lift_mem p
  have hno : (pseudoMetric 3 0).NotOrthoLines ((cylShiftSurface s).f p)
      ((cylShiftSurface (s + b)).f p) :=
    ((pseudoMetric 3 0).notOrthoLines_iff_of_mem hmem1 (cylLift_ne_zero _) hmem2
      (cylLift_ne_zero p₂)).mpr
      (by rw [cylLift_shift_inner p.1 (p.2 + s) b]; exact neg_ne_zero.mpr (by positivity))
  let R : PseudoEuclideanSpace 3 0 :=
    Real.cos p.1 • (Pi.single 1 1 : PseudoEuclideanSpace 3 0) +
      Real.sin p.1 • (Pi.single 2 1 : PseudoEuclideanSpace 3 0) - (1 / 2 : ℝ) • cylVPlus
  have hR_perp (v : ℝ) : pseudoMetric 3 0 R (cylLift (p.1, v)) = 0 := by
    rw [cylBilin_eq]; simp only [R, cylLift_def, cylVPlus_def, cylVMinus_def, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    norm_num; linear_combination Real.cos_sq_add_sin_sq p.1
  have hGR : (pseudoMetric 3 0).lorentzBoost ((cylShiftSurface s).f p)
      ((cylShiftSurface (s + b)).f p) lam R = R := by
    rw [(pseudoMetric 3 0).lorentzBoost_apply_of_reps hmem1 (cylLift_ne_zero _)
      hmem2 (cylLift_ne_zero p₂) lam R, hR_perp (p.2 + s + b), hR_perp (p.2 + s)]; simp
  have hGv1 :=
    (pseudoMetric 3 0).lorentzBoost_apply_left ((cylShiftSurface s).null_line p) hno hmem1 lam
  have hGvP : (pseudoMetric 3 0).lorentzBoost ((cylShiftSurface s).f p)
      ((cylShiftSurface (s + b)).f p) lam cylVPlus =
      cylVPlus + (-(t * lam⁻¹)) • cylLift (p.1, p.2 + s) + t • cylLift p₂ := by
    rw [(pseudoMetric 3 0).lorentzBoost_apply_of_reps hmem1 (cylLift_ne_zero _)
      hmem2 (cylLift_ne_zero p₂) lam cylVPlus, cylLift_shift_inner p.1 (p.2 + s) b,
      (pseudoMetric_isSymm 3 0).eq cylVPlus (cylLift p₂), cylLift_vPlus_inner,
      (pseudoMetric_isSymm 3 0).eq cylVPlus (cylLift (p.1, p.2 + s)), cylLift_vPlus_inner]
    have hlam_eq : lam = 1 - b ^ 2 * t / 4 := by simp only [lam]; field_simp [hb]
    rw [show (lam⁻¹ - 1) * (2 / -(b ^ 2 / 2)) = -(t * lam⁻¹) by
        field_simp [hb, hlam]; rw [hlam_eq]; ring,
      show (lam - 1) * (2 / -(b ^ 2 / 2)) = t by rw [hlam_eq]; field_simp [hb]; ring]
  have hev (s' : ℝ) : (cylShiftCQ s').eval t p =
      -(1 / 2 : ℝ) • cylVPlus + t • R - (t / 2) • cylLift (p.1, p.2 + s') := by
    rw [PolynomialConservedQuantity.eval_apply, Fin.sum_univ_two, cylShiftCQ_coeff_zero,
      cylShiftCQ_coeff_one, cylY_def]
    simp only [R, Fin.isValue, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one]; module
  rw [hev s, hev (s + b), hp2']; simp only [map_sub, map_add, map_smul, hGvP, hGR, hGv1]; module

/-- Concrete 2D `ℕ²` Bäcklund lattice of shifted round cylinders in Euclidean `ℝ³ ⊂ ℙ(ℒ)` with
linear conserved quantity `p_{m, n}(t)(u, v) = -(1/2) • v_+ + t • cylY (u, v + m + 2n)`. -/
def cylBacklundLattice :
    BacklundLattice (pseudoMetric_isSymm 3 0) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 1 :=
  mkBacklundShiftLattice cylShiftSurface (fun p s ↦ cylLift (p.1, p.2 + s)) 4 1 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun s ↦ by simpa only [show (4 : ℝ) / (1 : ℝ) ^ 2 = 4 by norm_num] using
      cylShift_darboux s 1 one_ne_zero)
    (fun s ↦ by simpa only [show (4 : ℝ) / (2 : ℝ) ^ 2 = 1 by norm_num] using
      cylShift_darboux s 2 (by norm_num))
    (fun s p ↦ cylShiftSurface_lift_eq s p ▸ (cylShiftSurface s).lift_mem p)
    (fun p s ↦ cylLift_ne_zero _)
    (fun p s a ↦ by simpa only [add_assoc] using cylLift_shift_inner p.1 (p.2 + s) a)
    (fun p s ↦ by
      ext i; simp only [cylLift_def, cylVPlus_def, cylVMinus_def, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]; fin_cases i <;> simp <;> ring)
    cylShiftCQ
    (fun p ↦ ⟨0, fun h ↦ by
      rw [cylShiftCQ_coeff_zero] at h
      exact cylVPlus_ne_zero ((smul_eq_zero.mp h).resolve_left (by norm_num))⟩)
    (fun s b hb p ↦ by
      set p₂ : ℝ × ℝ := (p.1, p.2 + s + b)
      have hp2 : p + (0, s + b) = p₂ := by ext <;> simp [p₂, add_assoc]
      have hf2 : (cylShiftSurface (s + b)).f p =
          Projectivization.mk ℝ (cylLift p₂) (cylLift_ne_zero p₂) := by
        rw [cylShiftSurface, shiftSurface_f, cylinderSurface_f, hp2]
      obtain ⟨r, _, hr⟩ := mk_rep_mem (cylLift p₂) (cylLift_ne_zero p₂)
      have hYp2 : pseudoMetric 3 0 (cylY (p.1, p.2 + s)) (cylLift p₂) = b ^ 2 / 4 := by
        rw [cylBilin_eq]; simp only [cylY_def, cylLift_def, cylVPlus_def, cylVMinus_def,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, p₂]
        norm_num; linear_combination (1 / 2 : ℝ) * Real.cos_sq_add_sin_sq p.1
      rw [hf2, hr, PolynomialConservedQuantity.eval_apply, Fin.sum_univ_two,
        cylShiftCQ_coeff_zero, cylShiftCQ_coeff_one]
      simp only [Fin.isValue, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, map_add,
        map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        (pseudoMetric_isSymm 3 0).eq cylVPlus (cylLift p₂), cylLift_vPlus_inner, hYp2]
      field_simp [hb]; ring)
    (fun s b hb t ht p ↦ cylShiftCQ_trans s b hb t ht p)

/-- Non-vacuity witness of `cmc_euclidean_discrete_from_bianchi_lattice` and
`backlundLattice_discreteSpecialIsothermic` on the 2D shifted round cylinder `ℕ²` Bäcklund
lattice (`𝔮 = -(1/2) • v_+`, `H = -1/2`). -/
theorem cylBacklundLattice_euclidean_cmc_witness :
    IsDiscreteEuclideanCMCSurface (cylBacklundLattice.sampleSurface (0, 0))
        (-(1 / 2 : ℝ) • cylVPlus) (-(1 / 2 : ℝ)) ∧
      IsDiscreteSpecialIsothermic (pseudoMetric 3 0) natQuadGrid
        (cylBacklundLattice.sampleSurface (0, 0)) 1 := by
  have hq : -(1 / 2 : ℝ) • cylVPlus ≠ 0 := fun h ↦
    cylVPlus_ne_zero ((smul_eq_zero.mp h).resolve_left (by norm_num))
  refine ⟨cmc_euclidean_discrete_from_bianchi_lattice cylBacklundLattice
      (-(1 / 2 : ℝ) • cylVPlus) hq (by simp [map_neg, map_smul, cylVPlus_null])
      (-(1 / 2 : ℝ)) (fun p ↦ ?_) (0, 0),
    backlundLattice_discreteSpecialIsothermic cylBacklundLattice (0, 0)⟩
  have hc0 : (cylBacklundLattice.p 0 0).coeff 0 p = -(1 / 2 : ℝ) • cylVPlus := by
    rw [cylBacklundLattice, mkBacklundShiftLattice_p_zero_zero_coeff, cylShiftCQ_coeff_zero]
  have hc1 : (cylBacklundLattice.p 0 0).coeff 1 p =
      cylY (p.1, p.2 + ((0 : ℕ) + 2 * (0 : ℕ))) := by
    rw [cylBacklundLattice, mkBacklundShiftLattice_p_zero_zero_coeff, cylShiftCQ_coeff_one]
  exact ⟨hc0, by rw [hc1]; exact cylY_norm _, by rw [hc1]; exact cylQ_Y_inner _⟩

end CylinderLattice

end Papers.arxiv_2603_21870
