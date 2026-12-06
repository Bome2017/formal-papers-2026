module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alain Connes and Caterina Consani, "The Absolute Twistor Line and the Geometry of
\overline{\mathrm{Spec}\,\mathbf{Z}}", arXiv:2609.00299 (2026-08-31),
https://arxiv.org/abs/2609.00299. Original paper copyright (c) 2026 Alain Connes and Caterina
Consani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2609_00299.TwistorLine
public import Mathlib.Algebra.Ring.Equiv

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Twistor Real Structure, Complex Conjugation, and Hopf Equivariance on $\mathscr{C}_\infty$

This module formalizes Sections 4, 5,
and 6 (Frobenius convolution, spatial core $\Omega_{\mathrm{spatial}}(K) \cong K^\times$, Hopf
coactions, and Simpson's twisted equivariance) of Alain Connes and Caterina Consani, *The Absolute
Twistor Line and the Geometry of $\overline{\mathrm{Spec}\,\mathbf{Z}}$*.

## Main declarations

- Section 4 (`CC.tex:861-900`): `weylOnePoint`, `alphaXF12Points`, `cInftySetoid`,
  `CInftyPoints`, `cInftyPointsEquivOnePoint`, `cInftyComplexEquiv`, `cInftyComplexEquivCP1`.
- Section 5 (Theorem 5.1, `CC.tex:904-1035`): `emMap`, `emOverF12Map`, `ringHomXF12Points`,
  `conjXF12Points`, `conjCInftyPoints`, `cInftyComplexEquiv_conjCInftyPoints`,
  `cInftyComplexEquivCP1_conjCInftyPoints`, `conjCInftyPoints_ne_self`,
  `cInftyComplexEquiv_conj_symm_eq`, `contMDiff_conjCInftyPoints_via_equiv`,
  `mfderiv_conjCInftyPoints_via_equiv_smul`, `not_mdifferentiableAt_conjCInftyPoints_via_equiv`,
  `mdifferentiable_conj_comp_conjCInftyPoints_via_equiv`.
- Section 6 (`CC.tex:1037-1052`): `f12Frobenius_comp_point`, `omegaSpatialEquiv`,
  `omegaSpatialComplexEquiv`, `xPlusCoaction`, `xMinusCoaction`, `xGenericCoaction`,
  `omegaSmulXF12Points`, `instMulActionOmegaXF12Points`, `cInftySheet1Section`,
  `omegaSmulCInftyPoints`, `cInftyComplexEquiv_omegaSmul`, `simpson_twisted_equivariance`.

## Source correspondence

Citing `CC.tex` (`arXiv:2609.00299`): Sections 4, 5 (Theorem 5.1), and 6.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_00299

open CategoryTheory SegalGammaSet
open scoped OnePoint Papers.arxiv_2609_00299

universe u

/-! ### 1. Geometric involution $\alpha$ on $\mathcal{X}(K)$ and quotient $\mathscr{C}_\infty(K)$ -/

/-- Weyl signed inversion $z \mapsto -z^{-1}$ ($0 \leftrightarrow \infty$) on `OnePoint K`. -/
def weylOnePoint {K : Type u} [Field K] (x : OnePoint K) : OnePoint K :=
  let _ := Classical.propDecidable
  x.elim ((0 : K) : OnePoint K) fun z : K ↦ if z = 0 then ∞ else ((-z⁻¹ : K) : OnePoint K)

theorem weylOnePoint_def {K : Type u} [Field K] (x : OnePoint K) :
    weylOnePoint x = let _ := Classical.propDecidable; x.elim ((0 : K) : OnePoint K)
      fun z : K ↦ if z = 0 then (∞ : OnePoint K) else ((-z⁻¹ : K) : OnePoint K) := by rfl

@[simp, grind =] theorem weylOnePoint_infty {K : Type u} [Field K] :
    weylOnePoint (∞ : OnePoint K) = ((0 : K) : OnePoint K) := by rfl

@[simp, grind =] theorem weylOnePoint_zero {K : Type u} [Field K] :
    weylOnePoint ((0 : K) : OnePoint K) = (∞ : OnePoint K) := by
  simp [weylOnePoint_def]

@[simp, grind =] theorem weylOnePoint_coe {K : Type u} [Field K] {z : K} (hz : z ≠ 0) :
    weylOnePoint (z : OnePoint K) = ((-z⁻¹ : K) : OnePoint K) := by
  simp [weylOnePoint_def, hz]

@[simp, grind =] theorem weylOnePoint_weylOnePoint {K : Type u} [Field K] (x : OnePoint K) :
    weylOnePoint (weylOnePoint x) = x := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z => by_cases hz : z = 0 <;> simp [hz]

theorem weylOnePoint_involutive {K : Type u} [Field K] :
    Function.Involutive (weylOnePoint (K := K)) := weylOnePoint_weylOnePoint

/-- Over $\mathbb{C}$, `weylOnePoint` agrees pointwise with `weylComplexInvolution`. -/
theorem weylOnePoint_complex_eq (x : OnePoint ℂ) : weylOnePoint x = weylComplexInvolution x := by
  induction x using OnePoint.rec with
  | infty => simp [weylComplexInvolution_infty]
  | coe z => by_cases hz : z = 0 <;>
      simp [weylComplexInvolution_zero, weylComplexInvolution_coe, hz]

private def alphaSumOnePoint {K : Type u} [Field K] :
    OnePoint K ⊕ OnePoint K → OnePoint K ⊕ OnePoint K :=
  Sum.elim (fun z ↦ Sum.inr (weylOnePoint z)) (fun z ↦ Sum.inl (weylOnePoint z))

private lemma eq_or_eq_neg_of_sq_eq_neg_one {K : Type u} [Field K] {i₁ i₂ : K}
    (h₁ : i₁ ^ 2 = -1) (h₂ : i₂ ^ 2 = -1) : i₂ = i₁ ∨ i₂ = -i₁ := by
  rcases mul_eq_zero.mp (show (i₂ - i₁) * (i₂ + i₁) = 0 by linear_combination h₂ - h₁) with h | h
  exacts [Or.inl (sub_eq_zero.mp h), Or.inr (eq_neg_of_add_eq_zero_left h)]

private lemma neg_ne_self_of_ringChar_ne_two_sq {K : Type u} [Field K]
    (hchar : ringChar K ≠ 2) {i : K} (hi : i ^ 2 = -1) : -i ≠ i := by
  intro heq
  have hi0 : i ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hi; exact neg_ne_zero.mpr one_ne_zero hi.symm
  have h2 : (2 : K) = 0 :=
    (mul_eq_zero.mp (by linear_combination (norm := ring) -heq)).resolve_right hi0
  rcases (Nat.dvd_prime Nat.prime_two).mp (ringChar.dvd (by exact_mod_cast h2)) with h1 | h2'
  exacts [CharP.ringChar_ne_one h1, hchar h2']

private lemma exists_sqrt_neg_one_of_charTwo {K : Type u} [Field K]
    (hchar : ringChar K = 2) : ∃ i : K, i ^ 2 = -1 := by
  have h2 : (2 : K) = 0 := by
    have h := ringChar.Nat.cast_ringChar (R := K); rw [hchar] at h; exact_mod_cast h
  exact ⟨1, by rw [one_pow, eq_comm, neg_eq_iff_add_eq_zero, ← two_mul, mul_one, h2]⟩

private lemma xF12PointsEquivSumOnePoint_neg_root {K : Type u} [Field K]
    (hchar : ringChar K ≠ 2) {i₁ i₂ : K} (hi₁ : i₁ ^ 2 = -1) (hi₂ : i₂ ^ 2 = -1)
    (hneg : i₂ = -i₁) (p : XF12Points K) :
    xF12PointsEquivSumOnePoint hchar i₂ hi₂ p =
      (xF12PointsEquivSumOnePoint hchar i₁ hi₁ p).swap := by
  subst hneg; obtain ⟨s, rfl⟩ := (xF12PointsEquivSumOnePoint hchar i₁ hi₁).symm.surjective p
  rw [Equiv.apply_symm_apply]
  rcases s with z | z <;> induction z using OnePoint.rec with
  | infty =>
    first
    | exact xF12PointsEquivSumOnePoint_symm_inl_infty hchar i₁ hi₁ ▸
        xF12PointsEquivSumOnePoint_inr_pos_zero hchar (-i₁) hi₂ _
          (by rw [Equiv.apply_symm_apply]) (by rw [Equiv.apply_symm_apply])
    | exact xF12PointsEquivSumOnePoint_symm_inr_infty hchar i₁ hi₁ ▸
        xF12PointsEquivSumOnePoint_inr_neg_zero hchar (-i₁) hi₂ _
          (by rw [Equiv.apply_symm_apply]) (by rw [Equiv.apply_symm_apply, neg_neg])
  | coe t =>
    first
    | exact xF12PointsEquivSumOnePoint_symm_inl_coe hchar i₁ hi₁ t ▸
        (xF12PointsEquivSumOnePoint_inl_neg hchar (-i₁) hi₂ _
          (by rw [Equiv.apply_symm_apply, neg_neg])).trans (by rw [Equiv.apply_symm_apply]; rfl)
    | exact xF12PointsEquivSumOnePoint_symm_inr_coe hchar i₁ hi₁ t ▸
        (xF12PointsEquivSumOnePoint_inl_pos hchar (-i₁) hi₂ _
          (by rw [Equiv.apply_symm_apply])).trans (by rw [Equiv.apply_symm_apply]; rfl)

private def mkXF12Endo {K : Type u} [Field K] (f2 : OnePoint K → OnePoint K)
    (fSum : K → OnePoint K ⊕ OnePoint K → OnePoint K ⊕ OnePoint K)
    (p : XF12Points K) : XF12Points K :=
  let _ := Classical.propDecidable
  if hsqrt : ∃ iK : K, iK ^ 2 = -1 then
    if hchar : ringChar K = 2 then
      (xF12PointsEquivOnePointOfCharTwo hchar).symm
        (f2 (xF12PointsEquivOnePointOfCharTwo hchar p))
    else
      let e := xF12PointsEquivSumOnePoint hchar hsqrt.choose hsqrt.choose_spec
      e.symm (fSum hsqrt.choose (e p))
  else (isEmpty_xF12Points_of_no_sqrt_neg_one hsqrt).elim p

private lemma mkXF12Endo_charTwo {K : Type u} [Field K] (hchar : ringChar K = 2)
    (f2 : OnePoint K → OnePoint K)
    (fSum : K → OnePoint K ⊕ OnePoint K → OnePoint K ⊕ OnePoint K) (p : XF12Points K) :
    xF12PointsEquivOnePointOfCharTwo hchar (mkXF12Endo f2 fSum p) =
      f2 (xF12PointsEquivOnePointOfCharTwo hchar p) := by
  dsimp only [mkXF12Endo]
  rw [dite_eq_left_of_eq_true (eq_true (exists_sqrt_neg_one_of_charTwo hchar)),
    dite_eq_left_of_eq_true (eq_true hchar), Equiv.apply_symm_apply]

private lemma mkXF12Endo_sumOnePoint {K : Type u} [Field K] (hchar : ringChar K ≠ 2)
    (iK : K) (hiK : iK ^ 2 = -1) (f2 : OnePoint K → OnePoint K)
    (fSum : K → OnePoint K ⊕ OnePoint K → OnePoint K ⊕ OnePoint K)
    (hswap : ∀ {i₀ : K}, i₀ ^ 2 = -1 → ∀ s : OnePoint K ⊕ OnePoint K,
      iK = -i₀ → fSum i₀ s = (fSum iK s.swap).swap) (p : XF12Points K) :
    xF12PointsEquivSumOnePoint hchar iK hiK (mkXF12Endo f2 fSum p) =
      fSum iK (xF12PointsEquivSumOnePoint hchar iK hiK p) := by
  have hsqrt : ∃ i : K, i ^ 2 = -1 := ⟨iK, hiK⟩; dsimp only [mkXF12Endo]
  rw [dite_eq_left_of_eq_true (eq_true hsqrt), dite_eq_right_of_eq_false (eq_false hchar)]
  set i₀ := Classical.choose hsqrt; set hi₀ : i₀ ^ 2 = -1 := Classical.choose_spec hsqrt
  have hq0 := (xF12PointsEquivSumOnePoint hchar i₀ hi₀).apply_symm_apply
    (fSum i₀ (xF12PointsEquivSumOnePoint hchar i₀ hi₀ p))
  rcases eq_or_eq_neg_of_sq_eq_neg_one hi₀ hiK with rfl | hneg
  · exact hq0
  · rw [xF12PointsEquivSumOnePoint_neg_root hchar hi₀ hiK hneg,
      xF12PointsEquivSumOnePoint_neg_root hchar hi₀ hiK hneg, hq0, hswap hi₀ _ hneg, Sum.swap_swap]

private lemma xF12Points_eq_of_charts {K : Type u} [Field K] {p q : XF12Points K}
    (h2 : ∀ hchar : ringChar K = 2,
      xF12PointsEquivOnePointOfCharTwo hchar p = xF12PointsEquivOnePointOfCharTwo hchar q)
    (hsum : ∀ (hchar : ringChar K ≠ 2) (iK : K) (hiK : iK ^ 2 = -1),
      xF12PointsEquivSumOnePoint hchar iK hiK p = xF12PointsEquivSumOnePoint hchar iK hiK q) :
    p = q := by
  classical
  by_cases hsqrt : ∃ iK : K, iK ^ 2 = -1
  · by_cases hchar : ringChar K = 2
    · exact (xF12PointsEquivOnePointOfCharTwo hchar).injective (h2 hchar)
    · exact (xF12PointsEquivSumOnePoint hchar hsqrt.choose hsqrt.choose_spec).injective
        (hsum hchar hsqrt.choose hsqrt.choose_spec)
  · exact (isEmpty_xF12Points_of_no_sqrt_neg_one hsqrt).elim p

private lemma emObj1Equiv_map_mul {K : Type u} [Field K] (x y : (emOverF12 K).toSAlgebra.Obj1) :
    emObj1Equiv K (x * y) = emObj1Equiv K x * emObj1Equiv K y := (emObj1Equiv K).map_mul x y

private lemma comp_toObj1Hom_apply {A B C : CommSAlgebraOver spmSAlgebraU.{u}}
    (f : A ⟶ B) (g : B ⟶ C) (x : A.toSAlgebra.Obj1) :
    g.toHom.toObj1Hom (f.toHom.toObj1Hom x) = (f ≫ g).toHom.toObj1Hom x := rfl

private lemma bombelliGenM_eq_homEquiv_fst_id {M : Type u} [CommMonoidWithZero M]
    {A : CommSAlgebraOver spmSAlgebraU.{u}} (ψ : bombelliAlg M ⟶ A) (m : M) :
    ψ.toHom.toObj1Hom (bombelliGenM m) = (bombelliHomEquiv M A ψ).1 m :=
  SAlgebra.Obj1.ext (by
    rw [bombelliHomEquiv_apply_fst, SAlgebra.Hom.toObj1Hom_apply, bombelliGenM_val])

/-- Geometric involution $\alpha : \mathcal{X}(K) \to \mathcal{X}(K)$ swapping the two copies of
$\mathbb{P}^1(K)$ and acting as $z \mapsto -z^{-1}$ (`CC.tex:861-880`). -/
def alphaXF12Points {K : Type u} [Field K] (p : XF12Points K) : XF12Points K :=
  mkXF12Endo weylOnePoint (fun _ ↦ alphaSumOnePoint) p

/-- Under `xF12PointsEquivSumOnePoint`, `alphaXF12Points` exchanges the two projective-line
copies via `weylOnePoint` ($z \mapsto -z^{-1}$). -/
theorem alphaXF12Points_eq_weyl_of {K : Type u} [Field K] (hchar : ringChar K ≠ 2)
    (iK : K) (hiK : iK ^ 2 = -1) (p : XF12Points K) :
    xF12PointsEquivSumOnePoint hchar iK hiK (alphaXF12Points p) =
      Sum.elim (fun z ↦ Sum.inr (weylOnePoint z)) (fun z ↦ Sum.inl (weylOnePoint z))
        (xF12PointsEquivSumOnePoint hchar iK hiK p) :=
  mkXF12Endo_sumOnePoint hchar iK hiK weylOnePoint (fun _ ↦ alphaSumOnePoint)
    (fun _ s _ ↦ by cases s <;> rfl) p

@[simp, grind =] theorem alphaXF12Points_eq_weyl_inl {K : Type u} [Field K]
    (hchar : ringChar K ≠ 2) (iK : K) (hiK : iK ^ 2 = -1) (z : OnePoint K) :
    xF12PointsEquivSumOnePoint hchar iK hiK
        (alphaXF12Points ((xF12PointsEquivSumOnePoint hchar iK hiK).symm (Sum.inl z))) =
      Sum.inr (weylOnePoint z) := by
  rw [alphaXF12Points_eq_weyl_of hchar iK hiK, Equiv.apply_symm_apply]; rfl

@[simp, grind =] theorem alphaXF12Points_eq_weyl_inr {K : Type u} [Field K]
    (hchar : ringChar K ≠ 2) (iK : K) (hiK : iK ^ 2 = -1) (z : OnePoint K) :
    xF12PointsEquivSumOnePoint hchar iK hiK
        (alphaXF12Points ((xF12PointsEquivSumOnePoint hchar iK hiK).symm (Sum.inr z))) =
      Sum.inl (weylOnePoint z) := by
  rw [alphaXF12Points_eq_weyl_of hchar iK hiK, Equiv.apply_symm_apply]; rfl

/-- In characteristic $2$, `alphaXF12Points` acts on `xF12PointsEquivOnePointOfCharTwo` via
`weylOnePoint` ($z \mapsto z^{-1}$). -/
theorem alphaXF12Points_charTwo {K : Type u} [Field K] (hchar : ringChar K = 2)
    (p : XF12Points K) :
    xF12PointsEquivOnePointOfCharTwo hchar (alphaXF12Points p) =
      weylOnePoint (xF12PointsEquivOnePointOfCharTwo hchar p) :=
  mkXF12Endo_charTwo hchar weylOnePoint (fun _ ↦ alphaSumOnePoint) p

@[simp, grind =] theorem alphaXF12Points_alphaXF12Points {K : Type u} [Field K]
    (p : XF12Points K) : alphaXF12Points (alphaXF12Points p) = p :=
  xF12Points_eq_of_charts
    (fun hchar ↦ by simp only [alphaXF12Points_charTwo hchar, weylOnePoint_weylOnePoint])
    (fun hchar iK hiK ↦ by
      simp only [alphaXF12Points_eq_weyl_of hchar iK hiK]
      cases xF12PointsEquivSumOnePoint hchar iK hiK p <;> simp)

theorem alphaXF12Points_involutive {K : Type u} [Field K] :
    Function.Involutive (alphaXF12Points (K := K)) := alphaXF12Points_alphaXF12Points

private lemma xMinusPointsEquiv_comp_alphaPlus {K : Type u} [Field K]
    (φ : xAlgPlus.{u} ⟶ emOverF12 K) :
    xMinusPointsEquiv K (alphaPlusHom.{u} ≫ φ) =
      (-(xPlusPointsEquiv K φ).1, (xPlusPointsEquiv K φ).2) :=
  Prod.ext
    (by rw [xMinusPointsEquiv_apply_fst, xPlusPointsEquiv_apply_fst, bombelliEmHomEquiv_apply_fst,
          bombelliEmHomEquiv_apply_fst, bombelliHomEquiv_comp_right]
        dsimp only; rw [MonoidWithZeroHom.comp_apply, alphaPlusHom_coordTMinus, map_mul,
          f12AlgEps_map, emObj1Equiv_map_mul, f12AlgEps_emOverF12, neg_one_mul,
          bombelliGenM_eq_homEquiv_fst_id φ coordTPlus.{u}])
    (Subtype.ext (by
      rw [xMinusPointsEquiv_apply_snd, xPlusPointsEquiv_apply_snd, bombelliEmHomEquiv_apply_snd,
        bombelliEmHomEquiv_apply_snd, bombelliHomEquiv_comp_right]
      dsimp only; rw [bombelliHomEquiv_apply_snd, alphaPlusHom_genJ, bombelliHomEquiv_apply_snd]))

private lemma xPlusPointsEquiv_comp_alphaMinus {K : Type u} [Field K]
    (φ : xAlgMinus.{u} ⟶ emOverF12 K) :
    xPlusPointsEquiv K (alphaMinusHom.{u} ≫ φ) =
      (-(xMinusPointsEquiv K φ).1, (xMinusPointsEquiv K φ).2) :=
  Prod.ext
    (by rw [xPlusPointsEquiv_apply_fst, xMinusPointsEquiv_apply_fst, bombelliEmHomEquiv_apply_fst,
          bombelliEmHomEquiv_apply_fst, bombelliHomEquiv_comp_right]
        dsimp only; rw [MonoidWithZeroHom.comp_apply, alphaMinusHom_coordTPlus, map_mul,
          f12AlgEps_map, emObj1Equiv_map_mul, f12AlgEps_emOverF12, neg_one_mul,
          bombelliGenM_eq_homEquiv_fst_id φ coordTMinus.{u}])
    (Subtype.ext (by
      rw [xPlusPointsEquiv_apply_snd, xMinusPointsEquiv_apply_snd, bombelliEmHomEquiv_apply_snd,
        bombelliEmHomEquiv_apply_snd, bombelliHomEquiv_comp_right]
      dsimp only; rw [bombelliHomEquiv_apply_snd, alphaMinusHom_genJ, bombelliHomEquiv_apply_snd]))

/-- Chart action of `alphaXF12Points` on $\Omega_+(K)$ when $\mathrm{char}(K) \neq 2$:
$\alpha \cdot \phi = \phi \circ \alpha_+^*$. -/
theorem alphaXF12Points_inl {K : Type u} [Field K] (hchar : ringChar K ≠ 2)
    (φ : xAlgPlus.{u} ⟶ emOverF12 K) :
    alphaXF12Points (xF12PointsInl φ) = xF12PointsInr (alphaPlusHom.{u} ≫ φ) := by
  let iK := (xPlusPointsEquiv K φ).2.1; have hiK : iK ^ 2 = -1 := (xPlusPointsEquiv K φ).2.2
  apply (xF12PointsEquivSumOnePoint hchar iK hiK).injective
  rw [alphaXF12Points_eq_weyl_of hchar iK hiK,
    xF12PointsEquivSumOnePoint_inl_pos hchar iK hiK φ rfl]
  have hc := xMinusPointsEquiv_comp_alphaPlus φ
  have hfst := congrArg Prod.fst hc; have hsnd := congrArg (fun p ↦ p.2.1) hc
  change Sum.inr (weylOnePoint ((xPlusPointsEquiv K φ).1 : OnePoint K)) = _
  by_cases ht : (xPlusPointsEquiv K φ).1 = 0
  · rw [xF12PointsEquivSumOnePoint_inr_pos_zero hchar iK hiK _ (by rw [hfst, ht, neg_zero]) hsnd,
      ht, weylOnePoint_zero]
  · rw [xF12PointsEquivSumOnePoint_inr_pos_ne_zero hchar iK hiK _
      (by rw [hfst, neg_ne_zero]; exact ht) hsnd, hfst, weylOnePoint_coe ht, inv_neg]

/-- Chart action of `alphaXF12Points` on $\Omega_-(K)$ when $\mathrm{char}(K) \neq 2$:
$\alpha \cdot \phi = \phi \circ \alpha_-^*$. -/
theorem alphaXF12Points_inr {K : Type u} [Field K] (hchar : ringChar K ≠ 2)
    (φ : xAlgMinus.{u} ⟶ emOverF12 K) :
    alphaXF12Points (xF12PointsInr φ) = xF12PointsInl (alphaMinusHom.{u} ≫ φ) := by
  let iK := (xMinusPointsEquiv K φ).2.1; have hiK : iK ^ 2 = -1 := (xMinusPointsEquiv K φ).2.2
  apply (xF12PointsEquivSumOnePoint hchar iK hiK).injective
  have hc := xPlusPointsEquiv_comp_alphaMinus φ
  have hfst := congrArg Prod.fst hc; have hsnd := congrArg (fun p ↦ p.2.1) hc
  rw [alphaXF12Points_eq_weyl_of hchar iK hiK,
    xF12PointsEquivSumOnePoint_inl_pos hchar iK hiK _ hsnd, hfst]
  by_cases hs : (xMinusPointsEquiv K φ).1 = 0
  · rw [xF12PointsEquivSumOnePoint_inr_pos_zero hchar iK hiK φ hs rfl]
    change Sum.inl (weylOnePoint (∞ : OnePoint K)) = _; rw [weylOnePoint_infty, hs, neg_zero]
  · rw [xF12PointsEquivSumOnePoint_inr_pos_ne_zero hchar iK hiK φ hs rfl]
    change Sum.inl (weylOnePoint (((xMinusPointsEquiv K φ).1⁻¹ : K) : OnePoint K)) = _
    rw [weylOnePoint_coe (inv_ne_zero hs), inv_inv]

/-- Orbit equivalence relation on $\mathcal{X}(K)$ generated by $\langle \alpha \rangle$. -/
def cInftySetoid (K : Type u) [Field K] : Setoid (XF12Points K) where
  r a b := a = b ∨ b = alphaXF12Points a
  iseqv :=
    { refl _ := Or.inl rfl
      symm := by rintro a b (rfl | rfl); exacts [Or.inl rfl, Or.inr (by simp)]
      trans := by
        rintro a b c (rfl | rfl) (rfl | rfl)
        exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (by simp)] }

theorem cInftySetoid_iff {K : Type u} [Field K] (a b : XF12Points K) :
    (cInftySetoid K).r a b ↔ a = b ∨ b = alphaXF12Points a := Iff.rfl

/-- Set of $K$-valued points $\mathscr{C}_\infty(K) = [\mathcal{X}(K) / \langle \alpha \rangle]$
(`CC.tex:873-880`). -/
abbrev CInftyPoints (K : Type u) [Field K] : Type u := Quotient (cInftySetoid K)

/-- Quotient projection $\mathcal{X}(K) \to \mathscr{C}_\infty(K)$. -/
def cInftyPointsMk {K : Type u} [Field K] (p : XF12Points K) : CInftyPoints K :=
  Quotient.mk (cInftySetoid K) p

theorem cInftyPointsMk_def {K : Type u} [Field K] (p : XF12Points K) :
    cInftyPointsMk p = Quotient.mk (cInftySetoid K) p := by rfl

@[simp, grind =] theorem cInftyPointsMk_alpha {K : Type u} [Field K] (p : XF12Points K) :
    cInftyPointsMk (alphaXF12Points p) = cInftyPointsMk p :=
  (Quotient.sound ((cInftySetoid_iff p (alphaXF12Points p)).mpr (Or.inr rfl))).symm

private def cInftyChartToOnePoint {K : Type u} [Field K] (hchar : ringChar K ≠ 2)
    (iK : K) (hiK : iK ^ 2 = -1) (p : XF12Points K) : OnePoint K :=
  match xF12PointsEquivSumOnePoint hchar iK hiK p with
  | Sum.inl z => z | Sum.inr w => weylOnePoint w

/-- Canonical identification $\mathscr{C}_\infty(K) \cong \mathbb{P}^1(K)$ for $\mathrm{char}(K)
\neq 2$ and $i_K^2 = -1$ (`CC.tex:861-880`). -/
def cInftyPointsEquivOnePoint {K : Type u} [Field K] (hchar : ringChar K ≠ 2)
    (iK : K) (hiK : iK ^ 2 = -1) : CInftyPoints K ≃ OnePoint K where
  toFun := Quotient.lift (cInftyChartToOnePoint hchar iK hiK) fun a b hab ↦ by
    rcases (cInftySetoid_iff a b).mp hab with rfl | rfl
    · rfl
    · dsimp only [cInftyChartToOnePoint]; rw [alphaXF12Points_eq_weyl_of hchar iK hiK]
      cases xF12PointsEquivSumOnePoint hchar iK hiK a <;> simp
  invFun z := cInftyPointsMk ((xF12PointsEquivSumOnePoint hchar iK hiK).symm (Sum.inl z))
  left_inv q := Quotient.inductionOn q fun p ↦ by
    change cInftyPointsMk ((xF12PointsEquivSumOnePoint hchar iK hiK).symm
      (Sum.inl (cInftyChartToOnePoint hchar iK hiK p))) = cInftyPointsMk p
    dsimp only [cInftyChartToOnePoint]
    rcases hp : xF12PointsEquivSumOnePoint hchar iK hiK p with z | w
    · rw [← hp, Equiv.symm_apply_apply]
    · have ha : xF12PointsEquivSumOnePoint hchar iK hiK (alphaXF12Points p) =
          Sum.inl (weylOnePoint w) := by rw [alphaXF12Points_eq_weyl_of hchar iK hiK, hp]; rfl
      rw [← ha, Equiv.symm_apply_apply, cInftyPointsMk_alpha]
  right_inv z := by
    change cInftyChartToOnePoint hchar iK hiK _ = z
    dsimp only [cInftyChartToOnePoint]; rw [Equiv.apply_symm_apply]

@[simp, grind =] theorem cInftyPointsEquivOnePoint_mk_inl {K : Type u} [Field K]
    (hchar : ringChar K ≠ 2) (iK : K) (hiK : iK ^ 2 = -1) (z : OnePoint K) :
    cInftyPointsEquivOnePoint hchar iK hiK
        (cInftyPointsMk ((xF12PointsEquivSumOnePoint hchar iK hiK).symm (Sum.inl z))) = z := by
  change cInftyChartToOnePoint hchar iK hiK _ = z
  dsimp only [cInftyChartToOnePoint]; rw [Equiv.apply_symm_apply]

@[simp, grind =] theorem cInftyPointsEquivOnePoint_mk_inr {K : Type u} [Field K]
    (hchar : ringChar K ≠ 2) (iK : K) (hiK : iK ^ 2 = -1) (w : OnePoint K) :
    cInftyPointsEquivOnePoint hchar iK hiK
        (cInftyPointsMk ((xF12PointsEquivSumOnePoint hchar iK hiK).symm (Sum.inr w))) =
      weylOnePoint w := by
  change cInftyChartToOnePoint hchar iK hiK _ = weylOnePoint w
  dsimp only [cInftyChartToOnePoint]; rw [Equiv.apply_symm_apply]

@[simp, grind =] theorem cInftyPointsEquivOnePoint_symm {K : Type u} [Field K]
    (hchar : ringChar K ≠ 2) (iK : K) (hiK : iK ^ 2 = -1) (z : OnePoint K) :
    (cInftyPointsEquivOnePoint hchar iK hiK).symm z =
      cInftyPointsMk ((xF12PointsEquivSumOnePoint hchar iK hiK).symm (Sum.inl z)) := by rfl

/-- Complex chart equivalence $\mathcal{X}(\mathbb{C}) \simeq \widehat{\mathbb{C}} \sqcup
\widehat{\mathbb{C}}$ at $i = \sqrt{-1}$. -/
def xF12ComplexEquiv : XF12Points ℂ ≃ OnePoint ℂ ⊕ OnePoint ℂ :=
  xF12PointsEquivSumOnePoint (by rw [ringChar.eq_zero]; decide) Complex.I Complex.I_sq

theorem xF12ComplexEquiv_def : xF12ComplexEquiv =
    xF12PointsEquivSumOnePoint (by rw [ringChar.eq_zero]; decide) Complex.I Complex.I_sq := by rfl

/-- Canonical bijection $\mathscr{C}_\infty(\mathbb{C}) \simeq \widehat{\mathbb{C}}$. -/
def cInftyComplexEquiv : CInftyPoints ℂ ≃ OnePoint ℂ :=
  cInftyPointsEquivOnePoint (by rw [ringChar.eq_zero]; decide) Complex.I Complex.I_sq

theorem cInftyComplexEquiv_def : cInftyComplexEquiv =
    cInftyPointsEquivOnePoint (by rw [ringChar.eq_zero]; decide) Complex.I Complex.I_sq := by rfl

@[simp, grind =] theorem cInftyComplexEquiv_symm (z : OnePoint ℂ) :
    cInftyComplexEquiv.symm z = cInftyPointsMk (xF12ComplexEquiv.symm (Sum.inl z)) := by rfl

/-- Canonical bijection $\mathscr{C}_\infty(\mathbb{C}) \simeq \mathbb{CP}^1$. -/
def cInftyComplexEquivCP1 : CInftyPoints ℂ ≃ TauCeti.ComplexProjectiveSpace 1 :=
  cInftyComplexEquiv.trans onePointComplexHomeomorphCP1.toEquiv

theorem cInftyComplexEquivCP1_def : cInftyComplexEquivCP1 =
    cInftyComplexEquiv.trans onePointComplexHomeomorphCP1.toEquiv := by rfl

/-! ### 2. Functoriality of $HR$ and complex conjugation -/

/-- Functoriality of the Eilenberg--MacLane $\mathbb{S}$-algebra $H(-)$ in ring homomorphisms. -/
def emMap {R S : Type u} [Semiring R] [Semiring S] (f : R →+* S) :
    emSAlgebra R ⟶ emSAlgebra S where
  toHom := _root_.emMap f.toAddMonoidHom
  map_one := funext fun _ ↦ map_one f
  map_mul _ _ := funext fun _ ↦ map_mul f _ _

@[simp, grind =] theorem emMap_app {R S : Type u} [Semiring R] [Semiring S] (f : R →+* S)
    (k : ℕ) (x : (emSAlgebra R).obj k) (i : Fin k) : (emMap f).toHom.app k x i = f (x i) := by rfl

@[simp, grind =] theorem emMap_id (R : Type u) [Semiring R] :
    emMap (RingHom.id R) = 𝟙 (emSAlgebra R) := SAlgebra.hom_ext fun _ _ ↦ rfl

@[simp, grind =] theorem emMap_comp {R S T : Type u} [Semiring R] [Semiring S] [Semiring T]
    (f : R →+* S) (g : S →+* T) :
    emMap (g.comp f) = emMap f ≫ emMap g := SAlgebra.hom_ext fun _ _ ↦ rfl

/-- Compatibility of `emMap` with $s : \mathbf{F}_{1^2} \to HR$. -/
theorem f12ToEmHom_comp_emMap {R S : Type u} [Ring R] [Ring S] (f : R →+* S) :
    f12ToEmHom R ≫ emMap f = f12ToEmHom S := by
  refine SAlgebra.hom_ext fun k w ↦ funext fun i ↦ ?_
  rw [SAlgebra.comp_toHom, SModule.comp_app, emMap_app, spmToEmSAlgebraHomU_toHom_app,
    spmToEmSAlgebraHomU_toHom_app]
  rcases w with ⟨zero | j | j⟩
  · exact map_zero f
  · change f (if j = i then (1 : R) else 0) = if j = i then (1 : S) else 0; split_ifs <;> simp
  · change f (if j = i then (-1 : R) else 0) = if j = i then (-1 : S) else 0; split_ifs <;> simp

/-- Functorial morphism $Hf : HR \longrightarrow HS$ in `CommSAlgebraOver spmSAlgebraU`. -/
def emOverF12Map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    emOverF12 R ⟶ emOverF12 S :=
  CommSAlgebraOver.homMk (emMap f) (f12ToEmHom_comp_emMap f)

/-- Unfolding identity for `(emOverF12Map f).toHom`. -/
theorem emOverF12Map_toHom {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    (emOverF12Map f).toHom = emMap f := by rfl

@[simp, grind =] theorem emOverF12Map_id (R : Type u) [CommRing R] :
    emOverF12Map (RingHom.id R) = 𝟙 (emOverF12 R) := CommSAlgebraOver.Hom.ext (emMap_id R)

@[simp, grind =] theorem emOverF12Map_comp {R S T : Type u} [CommRing R] [CommRing S]
    [CommRing T] (f : R →+* S) (g : S →+* T) :
    emOverF12Map (g.comp f) = emOverF12Map f ≫ emOverF12Map g :=
  CommSAlgebraOver.Hom.ext (emMap_comp f g)

@[simp, grind =] theorem emObj1Equiv_emOverF12Map {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (x : (emSAlgebra R).Obj1) :
    emObj1Equiv S ((emOverF12Map f).toHom.toObj1Hom x) = f (emObj1Equiv R x) := by rfl

@[simp, grind =] theorem xPlusPointsEquiv_comp_emOverF12Map {K L : Type u} [Field K] [Field L]
    (f : K →+* L) (φ : xAlgPlus.{u} ⟶ emOverF12 K) :
    xPlusPointsEquiv L (φ ≫ emOverF12Map f) =
      (f (xPlusPointsEquiv K φ).1, ⟨f (xPlusPointsEquiv K φ).2.1, by
        rw [← map_pow, (xPlusPointsEquiv K φ).2.2, map_neg, map_one]⟩) :=
  Prod.ext
    (by rw [xPlusPointsEquiv_apply_fst, xPlusPointsEquiv_apply_fst, bombelliEmHomEquiv_apply_fst,
          bombelliEmHomEquiv_apply_fst, bombelliHomEquiv_comp_right]; rfl)
    (Subtype.ext (by dsimp only; rw [xPlusPointsEquiv_apply_snd, xPlusPointsEquiv_apply_snd,
      bombelliEmHomEquiv_apply_snd, bombelliEmHomEquiv_apply_snd,
      bombelliHomEquiv_comp_right]; rfl))

@[simp, grind =] theorem xMinusPointsEquiv_comp_emOverF12Map {K L : Type u} [Field K] [Field L]
    (f : K →+* L) (φ : xAlgMinus.{u} ⟶ emOverF12 K) :
    xMinusPointsEquiv L (φ ≫ emOverF12Map f) =
      (f (xMinusPointsEquiv K φ).1, ⟨f (xMinusPointsEquiv K φ).2.1, by
        rw [← map_pow, (xMinusPointsEquiv K φ).2.2, map_neg, map_one]⟩) :=
  Prod.ext
    (by rw [xMinusPointsEquiv_apply_fst, xMinusPointsEquiv_apply_fst, bombelliEmHomEquiv_apply_fst,
          bombelliEmHomEquiv_apply_fst, bombelliHomEquiv_comp_right]; rfl)
    (Subtype.ext (by dsimp only; rw [xMinusPointsEquiv_apply_snd, xMinusPointsEquiv_apply_snd,
      bombelliEmHomEquiv_apply_snd, bombelliEmHomEquiv_apply_snd,
      bombelliHomEquiv_comp_right]; rfl))

@[simp, grind =] theorem xGenericPointsEquiv_comp_emOverF12Map {K L : Type u} [Field K] [Field L]
    (f : K →+* L) (ψ : xAlgGeneric.{u} ⟶ emOverF12 K) :
    xGenericPointsEquiv L (ψ ≫ emOverF12Map f) =
      (Units.map f.toMonoidHom (xGenericPointsEquiv K ψ).1,
        ⟨f (xGenericPointsEquiv K ψ).2.1, by
          rw [← map_pow, (xGenericPointsEquiv K ψ).2.2, map_neg, map_one]⟩) :=
  Prod.ext
    (Units.ext (by
      rw [Units.coe_map]
      change (xGenericPointsEquiv L _).1.val = f (xGenericPointsEquiv K ψ).1.val
      rw [xGenericPointsEquiv_apply_fst_val, xGenericPointsEquiv_apply_fst_val,
        bombelliEmHomEquiv_apply_fst, bombelliEmHomEquiv_apply_fst,
        bombelliHomEquiv_comp_right]; rfl))
    (Subtype.ext (by dsimp only; rw [xGenericPointsEquiv_apply_snd, xGenericPointsEquiv_apply_snd,
      bombelliEmHomEquiv_apply_snd, bombelliEmHomEquiv_apply_snd,
      bombelliHomEquiv_comp_right]; rfl))

private def ringHomSumOnePoint {K : Type u} [Field K] (f : K →+* K) (iK : K)
    (s : OnePoint K ⊕ OnePoint K) : OnePoint K ⊕ OnePoint K :=
  let _ := Classical.propDecidable
  if f iK = iK then Sum.map (OnePoint.map f) (OnePoint.map f) s
  else (Sum.map (OnePoint.map f) (OnePoint.map f) s).swap

private lemma onePointMap_weylOnePoint {K : Type u} [Field K] (f : K →+* K) (x : OnePoint K) :
    OnePoint.map f (weylOnePoint x) = weylOnePoint (OnePoint.map f x) := by
  induction x using OnePoint.rec with
  | infty =>
    change OnePoint.map f ((0 : K) : OnePoint K) = weylOnePoint ∞
    rw [OnePoint.map_some, map_zero, weylOnePoint_infty]
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · rw [weylOnePoint_zero, OnePoint.map_some, map_zero, OnePoint.map_infty, weylOnePoint_zero]
    · rw [weylOnePoint_coe hz, OnePoint.map_some, OnePoint.map_some, map_neg, map_inv₀,
        weylOnePoint_coe (mt (map_eq_zero f).mp hz)]

private lemma onePointMap_comp {K : Type u} (f g : K → K) (x : OnePoint K) :
    OnePoint.map (g ∘ f) x = OnePoint.map g (OnePoint.map f x) := by
  induction x using OnePoint.rec <;> rfl

/-- Action of any field endomorphism $f : K \to+* K$ on $\mathcal{X}(K)$ induced by
post-composition with $Hf : HK \to HK$ (`CC.tex:912-926`). -/
def ringHomXF12Points {K : Type u} [Field K] (f : K →+* K) (p : XF12Points K) : XF12Points K :=
  mkXF12Endo (OnePoint.map f) (ringHomSumOnePoint f) p

private lemma ringHomXF12Points_eq_sumOnePoint {K : Type u} [Field K] (hchar : ringChar K ≠ 2)
    (iK : K) (hiK : iK ^ 2 = -1) (f : K →+* K) (p : XF12Points K) :
    let _ := Classical.propDecidable
    xF12PointsEquivSumOnePoint hchar iK hiK (ringHomXF12Points f p) =
      if f iK = iK then
        Sum.map (OnePoint.map f) (OnePoint.map f) (xF12PointsEquivSumOnePoint hchar iK hiK p)
      else
        (Sum.map (OnePoint.map f) (OnePoint.map f)
          (xF12PointsEquivSumOnePoint hchar iK hiK p)).swap :=
  mkXF12Endo_sumOnePoint hchar iK hiK (OnePoint.map f) (ringHomSumOnePoint f)
    (fun {i₀} _ s hneg ↦ by
      classical
      dsimp only [ringHomSumOnePoint]
      have hiff : f i₀ = i₀ ↔ f iK = iK := by rw [hneg, map_neg, neg_inj]
      split_ifs with h₁ h₂ h₃
      exacts [by cases s <;> rfl, absurd (hiff.mp h₁) h₂, absurd (hiff.mpr h₃) h₁,
        by cases s <;> rfl]) p

/-- Under `xF12PointsEquivSumOnePoint`, an endomorphism fixing $i_K$ acts coordinatewise via
`OnePoint.map f` without exchanging sheets. -/
theorem ringHomXF12Points_eq_sumOnePoint_of_fix {K : Type u} [Field K] (hchar : ringChar K ≠ 2)
    {iK : K} (hiK : iK ^ 2 = -1) {f : K →+* K} (hf : f iK = iK) (p : XF12Points K) :
    xF12PointsEquivSumOnePoint hchar iK hiK (ringHomXF12Points f p) =
      Sum.map (OnePoint.map f) (OnePoint.map f) (xF12PointsEquivSumOnePoint hchar iK hiK p) := by
  classical
  rw [ringHomXF12Points_eq_sumOnePoint hchar iK hiK, ite_eq_left_iff.mpr fun h ↦ absurd hf h]

/-- Under `xF12PointsEquivSumOnePoint`, an endomorphism negating $i_K$ acts coordinatewise via
`OnePoint.map f` while swapping the two projective-line sheets. -/
theorem ringHomXF12Points_eq_sumOnePoint_of_neg {K : Type u} [Field K] (hchar : ringChar K ≠ 2)
    {iK : K} (hiK : iK ^ 2 = -1) {f : K →+* K} (hf : f iK = -iK) (p : XF12Points K) :
    xF12PointsEquivSumOnePoint hchar iK hiK (ringHomXF12Points f p) =
      (Sum.map (OnePoint.map f) (OnePoint.map f)
        (xF12PointsEquivSumOnePoint hchar iK hiK p)).swap := by
  classical
  rw [ringHomXF12Points_eq_sumOnePoint hchar iK hiK, ite_eq_right_iff.mpr fun h ↦
    absurd (hf.symm.trans h) (neg_ne_self_of_ringChar_ne_two_sq hchar hiK)]

/-- In characteristic $2$, `ringHomXF12Points f` acts on `xF12PointsEquivOnePointOfCharTwo` via
`OnePoint.map f`. -/
theorem ringHomXF12Points_charTwo {K : Type u} [Field K] (hchar : ringChar K = 2)
    (f : K →+* K) (p : XF12Points K) :
    xF12PointsEquivOnePointOfCharTwo hchar (ringHomXF12Points f p) =
      OnePoint.map f (xF12PointsEquivOnePointOfCharTwo hchar p) :=
  mkXF12Endo_charTwo hchar (OnePoint.map f) (ringHomSumOnePoint f) p

/-- Galois action commutes with $\alpha$ on $\mathcal{X}(K)$ (`CC.tex:982-984`). -/
theorem ringHomXF12Points_alpha_comm {K : Type u} [Field K] (f : K →+* K) (p : XF12Points K) :
    ringHomXF12Points f (alphaXF12Points p) = alphaXF12Points (ringHomXF12Points f p) :=
  xF12Points_eq_of_charts
    (fun hchar ↦ by simp only [ringHomXF12Points_charTwo hchar, alphaXF12Points_charTwo hchar,
      onePointMap_weylOnePoint])
    (fun hchar iK hiK ↦ by
      classical
      simp only [ringHomXF12Points_eq_sumOnePoint hchar iK hiK,
        alphaXF12Points_eq_weyl_of hchar iK hiK]
      split_ifs <;> cases xF12PointsEquivSumOnePoint hchar iK hiK p <;>
        simp [onePointMap_weylOnePoint])

@[simp, grind =] theorem ringHomXF12Points_id {K : Type u} [Field K] (p : XF12Points K) :
    ringHomXF12Points (RingHom.id K) p = p :=
  xF12Points_eq_of_charts
    (fun hchar ↦ by rw [ringHomXF12Points_charTwo hchar]
                    induction xF12PointsEquivOnePointOfCharTwo hchar p using OnePoint.rec <;> rfl)
    (fun hchar iK hiK ↦ by
      rw [ringHomXF12Points_eq_sumOnePoint_of_fix hchar hiK rfl]
      rcases xF12PointsEquivSumOnePoint hchar iK hiK p with z | z <;>
        induction z using OnePoint.rec <;> rfl)

/-- Composition law for `ringHomXF12Points`. -/
theorem ringHomXF12Points_comp {K : Type u} [Field K] (f g : K →+* K) (p : XF12Points K) :
    ringHomXF12Points (g.comp f) p = ringHomXF12Points g (ringHomXF12Points f p) :=
  xF12Points_eq_of_charts
    (fun hchar ↦ by simp only [ringHomXF12Points_charTwo hchar]; exact onePointMap_comp f g _)
    (fun hchar iK hiK ↦ by
      classical
      simp only [ringHomXF12Points_eq_sumOnePoint hchar iK hiK]
      have hfi2 : (f iK) ^ 2 = -1 := by rw [← map_pow, hiK, map_neg, map_one]
      have hgi2 : (g iK) ^ 2 = -1 := by rw [← map_pow, hiK, map_neg, map_one]
      rcases eq_or_eq_neg_of_sq_eq_neg_one hiK hfi2 with hfi | hfi <;>
        rcases eq_or_eq_neg_of_sq_eq_neg_one hiK hgi2 with hgi | hgi <;>
        simp [hfi, hgi, neg_ne_self_of_ringChar_ne_two_sq hchar hiK] <;>
        cases xF12PointsEquivSumOnePoint hchar iK hiK p <;> simp [onePointMap_comp])

/-- Chart action of `ringHomXF12Points f` on $\Omega_+(K)$: $f \cdot \phi = Hf \circ \phi$. -/
theorem ringHomXF12Points_inl {K : Type u} [Field K] (f : K →+* K)
    (φ : xAlgPlus.{u} ⟶ emOverF12 K) :
    ringHomXF12Points f (xF12PointsInl φ) = xF12PointsInl (φ ≫ emOverF12Map f) := by
  classical
  by_cases hchar : ringChar K = 2
  · apply (xF12PointsEquivOnePointOfCharTwo hchar).injective
    rw [ringHomXF12Points_charTwo hchar, xF12PointsEquivOnePoint_of_charTwo_inl,
      xF12PointsEquivOnePoint_of_charTwo_inl, OnePoint.map_some, xPlusPointsEquiv_comp_emOverF12Map]
  · let iK := (xPlusPointsEquiv K φ).2.1; have hiK : iK ^ 2 = -1 := (xPlusPointsEquiv K φ).2.2
    have hfi2 : (f iK) ^ 2 = -1 := by rw [← map_pow, hiK, map_neg, map_one]
    apply (xF12PointsEquivSumOnePoint hchar iK hiK).injective
    rcases eq_or_eq_neg_of_sq_eq_neg_one hiK hfi2 with hfi | hfi
    · rw [ringHomXF12Points_eq_sumOnePoint_of_fix hchar hiK hfi,
        xF12PointsEquivSumOnePoint_inl_pos hchar iK hiK φ rfl, Sum.map_inl, OnePoint.map_some,
        xF12PointsEquivSumOnePoint_inl_pos hchar iK hiK _
          (by rw [xPlusPointsEquiv_comp_emOverF12Map]; exact hfi),
        xPlusPointsEquiv_comp_emOverF12Map]
    · rw [ringHomXF12Points_eq_sumOnePoint_of_neg hchar hiK hfi,
        xF12PointsEquivSumOnePoint_inl_pos hchar iK hiK φ rfl, Sum.map_inl, Sum.swap_inl,
        OnePoint.map_some, xF12PointsEquivSumOnePoint_inl_neg hchar iK hiK _
          (by rw [xPlusPointsEquiv_comp_emOverF12Map]; exact hfi),
        xPlusPointsEquiv_comp_emOverF12Map]

/-- Chart action of `ringHomXF12Points f` on $\Omega_-(K)$ when $\mathrm{char}(K) \neq 2$:
$f \cdot \phi = Hf \circ \phi$. -/
theorem ringHomXF12Points_inr {K : Type u} [Field K] (hchar : ringChar K ≠ 2)
    (f : K →+* K) (φ : xAlgMinus.{u} ⟶ emOverF12 K) :
    ringHomXF12Points f (xF12PointsInr φ) = xF12PointsInr (φ ≫ emOverF12Map f) := by
  let iK := (xMinusPointsEquiv K φ).2.1; have hiK : iK ^ 2 = -1 := (xMinusPointsEquiv K φ).2.2
  have hfi2 : (f iK) ^ 2 = -1 := by rw [← map_pow, hiK, map_neg, map_one]
  apply (xF12PointsEquivSumOnePoint hchar iK hiK).injective
  have hc := xMinusPointsEquiv_comp_emOverF12Map f φ
  have hfst := congrArg Prod.fst hc; have hsnd := congrArg (fun p ↦ p.2.1) hc
  rcases eq_or_eq_neg_of_sq_eq_neg_one hiK hfi2 with hfi | hfi <;>
    by_cases hs : (xMinusPointsEquiv K φ).1 = 0
  · rw [ringHomXF12Points_eq_sumOnePoint_of_fix hchar hiK hfi,
      xF12PointsEquivSumOnePoint_inr_pos_zero hchar iK hiK φ hs rfl, Sum.map_inr,
      OnePoint.map_infty, xF12PointsEquivSumOnePoint_inr_pos_zero _ _ _ _
        (by rw [hfst, hs, map_zero]) (hsnd.trans hfi)]
  · rw [ringHomXF12Points_eq_sumOnePoint_of_fix hchar hiK hfi,
      xF12PointsEquivSumOnePoint_inr_pos_ne_zero hchar iK hiK φ hs rfl, Sum.map_inr,
      OnePoint.map_some, xF12PointsEquivSumOnePoint_inr_pos_ne_zero _ _ _ _
        (by rw [hfst]; exact mt (map_eq_zero f).mp hs) (hsnd.trans hfi), hfst, map_inv₀]
  · rw [ringHomXF12Points_eq_sumOnePoint_of_neg hchar hiK hfi,
      xF12PointsEquivSumOnePoint_inr_pos_zero hchar iK hiK φ hs rfl, Sum.map_inr, Sum.swap_inr,
      OnePoint.map_infty, xF12PointsEquivSumOnePoint_inr_neg_zero _ _ _ _
        (by rw [hfst, hs, map_zero]) (hsnd.trans hfi)]
  · rw [ringHomXF12Points_eq_sumOnePoint_of_neg hchar hiK hfi,
      xF12PointsEquivSumOnePoint_inr_pos_ne_zero hchar iK hiK φ hs rfl, Sum.map_inr, Sum.swap_inr,
      OnePoint.map_some, xF12PointsEquivSumOnePoint_inr_neg_ne_zero _ _ _ _
        (by rw [hfst]; exact mt (map_eq_zero f).mp hs) (hsnd.trans hfi), hfst, map_inv₀]

/-- Complex conjugation Galois action on $\mathcal{X}(\mathbb{C})$ (`CC.tex:915-972`). -/
def conjXF12Points (p : XF12Points ℂ) : XF12Points ℂ := ringHomXF12Points (starRingEnd ℂ) p

theorem conjXF12Points_def (p : XF12Points ℂ) :
    conjXF12Points p = ringHomXF12Points (starRingEnd ℂ) p := by rfl

@[simp, grind =] theorem conjXF12Points_conjXF12Points (p : XF12Points ℂ) :
    conjXF12Points (conjXF12Points p) = p := by
  rw [conjXF12Points_def, conjXF12Points_def, ← ringHomXF12Points_comp,
    show (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ from by ext z; simp,
    ringHomXF12Points_id]

theorem conjXF12Points_involutive : Function.Involutive conjXF12Points :=
  conjXF12Points_conjXF12Points

theorem conjXF12Points_alpha_comm (p : XF12Points ℂ) :
    conjXF12Points (alphaXF12Points p) = alphaXF12Points (conjXF12Points p) :=
  ringHomXF12Points_alpha_comm (starRingEnd ℂ) p

private lemma onePointMap_conj_eq (z : OnePoint ℂ) :
    OnePoint.map (starRingEnd ℂ) z = conjComplexOnePoint z := by
  induction z using OnePoint.rec with
  | infty => rw [OnePoint.map_infty, conjComplexOnePoint_infty]
  | coe w => rw [OnePoint.map_some, conjComplexOnePoint_coe]; rfl

/-- Complex conjugation swaps $\mathbb{P}^1(\mathbb{C})_1 \leftrightarrow
\mathbb{P}^1(\mathbb{C})_2$ while applying $z \mapsto \bar{z}$ (`CC.tex:965-972`). -/
theorem xF12ComplexEquiv_conjXF12Points (p : XF12Points ℂ) :
    xF12ComplexEquiv (conjXF12Points p) =
      (Sum.map conjComplexOnePoint conjComplexOnePoint (xF12ComplexEquiv p)).swap := by
  have hchar : ringChar ℂ ≠ 2 := by rw [ringChar.eq_zero]; decide
  rw [conjXF12Points_def, xF12ComplexEquiv_def,
    ringHomXF12Points_eq_sumOnePoint_of_neg hchar Complex.I_sq Complex.conj_I,
    show OnePoint.map (starRingEnd ℂ) = conjComplexOnePoint from funext onePointMap_conj_eq]

@[simp, grind =] theorem xF12ComplexEquiv_conjXF12Points_inl (z : OnePoint ℂ) :
    xF12ComplexEquiv (conjXF12Points (xF12ComplexEquiv.symm (Sum.inl z))) =
      Sum.inr (conjComplexOnePoint z) := by
  rw [xF12ComplexEquiv_conjXF12Points, Equiv.apply_symm_apply]; rfl

@[simp, grind =] theorem xF12ComplexEquiv_conjXF12Points_inr (z : OnePoint ℂ) :
    xF12ComplexEquiv (conjXF12Points (xF12ComplexEquiv.symm (Sum.inr z))) =
      Sum.inl (conjComplexOnePoint z) := by
  rw [xF12ComplexEquiv_conjXF12Points, Equiv.apply_symm_apply]; rfl

/-- Descended action of complex conjugation on $\mathscr{C}_\infty(\mathbb{C})$. -/
def conjCInftyPoints : CInftyPoints ℂ → CInftyPoints ℂ :=
  Quotient.lift (fun p ↦ cInftyPointsMk (conjXF12Points p)) fun a b hab ↦ by
    rcases (cInftySetoid_iff a b).mp hab with rfl | rfl
    exacts [rfl, by rw [conjXF12Points_alpha_comm, cInftyPointsMk_alpha]]

@[simp, grind =] theorem conjCInftyPoints_mk (p : XF12Points ℂ) :
    conjCInftyPoints (cInftyPointsMk p) = cInftyPointsMk (conjXF12Points p) := by rfl

@[simp, grind =] theorem conjCInftyPoints_conjCInftyPoints (q : CInftyPoints ℂ) :
    conjCInftyPoints (conjCInftyPoints q) = q := Quotient.inductionOn q fun p ↦ by
  change conjCInftyPoints (conjCInftyPoints (cInftyPointsMk p)) = cInftyPointsMk p
  rw [conjCInftyPoints_mk, conjCInftyPoints_mk, conjXF12Points_conjXF12Points]

theorem conjCInftyPoints_involutive : Function.Involutive conjCInftyPoints :=
  conjCInftyPoints_conjCInftyPoints

/-- Theorem 5.1 (`CC.tex:989-1033`): under
$\mathscr{C}_\infty(\mathbb{C}) \simeq \widehat{\mathbb{C}}$, descended complex conjugation acts
strictly as $z \mapsto -1 / \bar{z}$ ($0 \leftrightarrow \infty$). -/
theorem cInftyComplexEquiv_conjCInftyPoints (q : CInftyPoints ℂ) :
    cInftyComplexEquiv (conjCInftyPoints q) = twistorRealInvolution (cInftyComplexEquiv q) := by
  refine Quotient.inductionOn q fun p ↦ ?_
  obtain ⟨s, rfl⟩ := xF12ComplexEquiv.symm.surjective p
  change cInftyComplexEquiv (cInftyPointsMk (conjXF12Points (xF12ComplexEquiv.symm s))) =
    twistorRealInvolution (cInftyComplexEquiv (cInftyPointsMk (xF12ComplexEquiv.symm s)))
  rcases s with z | w <;> rw [cInftyComplexEquiv_def]
  · rw [← xF12ComplexEquiv.symm_apply_apply (conjXF12Points _),
      xF12ComplexEquiv_conjXF12Points_inl, xF12ComplexEquiv_def, cInftyPointsEquivOnePoint_mk_inr,
      cInftyPointsEquivOnePoint_mk_inl, weylOnePoint_complex_eq, twistorRealInvolution_eq_weyl_conj]
  · rw [← xF12ComplexEquiv.symm_apply_apply (conjXF12Points _),
      xF12ComplexEquiv_conjXF12Points_inr, xF12ComplexEquiv_def, cInftyPointsEquivOnePoint_mk_inl,
      cInftyPointsEquivOnePoint_mk_inr, weylOnePoint_complex_eq,
      twistorRealInvolution_eq_conj_comp_weyl, Function.comp_apply,
      weylComplexInvolution_weylComplexInvolution]

/-- Under $\mathscr{C}_\infty(\mathbb{C}) \simeq \mathbb{CP}^1$, descended complex conjugation
agrees with `TauCeti.QuaternionicProjectiveSpace.twistorInvolution 0`. -/
theorem cInftyComplexEquivCP1_conjCInftyPoints (q : CInftyPoints ℂ) :
    cInftyComplexEquivCP1 (conjCInftyPoints q) =
      TauCeti.QuaternionicProjectiveSpace.twistorInvolution 0 (cInftyComplexEquivCP1 q) := by
  rw [cInftyComplexEquivCP1_def, Equiv.trans_apply, Equiv.trans_apply,
    cInftyComplexEquiv_conjCInftyPoints, twistorRealInvolution_def]
  exact onePointComplexHomeomorphCP1.apply_symm_apply _

/-- Theorem 5.1 (`CC.tex:997-1035`): descended complex conjugation
on $\mathscr{C}_\infty(\mathbb{C})$ has no fixed points. -/
theorem conjCInftyPoints_ne_self (q : CInftyPoints ℂ) : conjCInftyPoints q ≠ q := by
  intro h; have h1 := congrArg cInftyComplexEquiv h; rw [cInftyComplexEquiv_conjCInftyPoints] at h1
  exact twistorRealInvolution_ne_self (cInftyComplexEquiv q) h1

/-- Conjugating `conjCInftyPoints` by `cInftyComplexEquiv` recovers `twistorRealInvolution`. -/
theorem cInftyComplexEquiv_conj_symm_eq :
    (cInftyComplexEquiv ∘ conjCInftyPoints ∘ cInftyComplexEquiv.symm) = twistorRealInvolution :=
  funext fun z ↦ by
    rw [Function.comp_apply, Function.comp_apply, cInftyComplexEquiv_conjCInftyPoints,
      Equiv.apply_symm_apply]

section
open scoped Manifold ContDiff

/-- Transported real-analyticity (`C^ω`) of `conjCInftyPoints` via `cInftyComplexEquiv`. -/
theorem contMDiff_conjCInftyPoints_via_equiv :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω
      (cInftyComplexEquiv ∘ conjCInftyPoints ∘ cInftyComplexEquiv.symm) := by
  rw [cInftyComplexEquiv_conj_symm_eq]; exact contMDiff_twistorRealInvolution

/-- Transported $\mathbb{C}$-antilinearity of `mfderiv` for `conjCInftyPoints` via
`cInftyComplexEquiv`. -/
theorem mfderiv_conjCInftyPoints_via_equiv_smul (x : OnePoint ℂ) (c v : ℂ) :
    tangentSpaceCastModel 𝓘(ℝ, ℂ)
        ((cInftyComplexEquiv ∘ conjCInftyPoints ∘ cInftyComplexEquiv.symm) x)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
          (cInftyComplexEquiv ∘ conjCInftyPoints ∘ cInftyComplexEquiv.symm) x
          ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm (c • v))) =
      star c • tangentSpaceCastModel 𝓘(ℝ, ℂ)
        ((cInftyComplexEquiv ∘ conjCInftyPoints ∘ cInftyComplexEquiv.symm) x)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
          (cInftyComplexEquiv ∘ conjCInftyPoints ∘ cInftyComplexEquiv.symm) x
          ((tangentSpaceCastModel 𝓘(ℝ, ℂ) x).symm v)) := by
  rw [cInftyComplexEquiv_conj_symm_eq]; exact mfderiv_twistorRealInvolution_smul x c v

/-- Transported nowhere-complex-differentiability of `conjCInftyPoints` via `cInftyComplexEquiv`. -/
theorem not_mdifferentiableAt_conjCInftyPoints_via_equiv :
    ∀ x : OnePoint ℂ, ¬ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (cInftyComplexEquiv ∘ conjCInftyPoints ∘ cInftyComplexEquiv.symm) x := by
  rw [cInftyComplexEquiv_conj_symm_eq]; exact not_mdifferentiableAt_twistorRealInvolution

/-- Composing the transported involution with `conjComplexOnePoint` is holomorphic on
`OnePoint ℂ`. -/
theorem mdifferentiable_conj_comp_conjCInftyPoints_via_equiv :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (conjComplexOnePoint ∘
      (cInftyComplexEquiv ∘ conjCInftyPoints ∘ cInftyComplexEquiv.symm)) := by
  rw [cInftyComplexEquiv_conj_symm_eq]; exact mdifferentiable_conj_comp_twistorRealInvolution

end

/-! ### 3. Section 6: Frobenius vs convolution, $\Omega_{\mathrm{spatial}}(K)$, Hopf coactions,
and Simpson's twisted equivariance -/

/-- Section 6 (`CC.tex:1041-1043`): for every odd $n$, precomposition with Frobenius $\mathrm{Fr}_n$
equals the $n$-th convolution power $\phi^n$. -/
theorem f12Frobenius_comp_point {M : Type u} [CommMonoidWithZero M] [Nontrivial M]
    [NoZeroDivisors M] (A : CommSAlgebraOver spmSAlgebraU.{u}) (n : ℕ) (hn : Odd n)
    (φ : spmSphericalOver M ⟶ A) : spmSphericalFrobenius M n hn ≫ φ = φ ^ n := by
  apply (spmSphericalHomEquiv M A).injective; ext m
  have hn_ne : n ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hn
  change (spmSphericalHomEquiv M A (spmSphericalMap (powMonoidWithZeroHom hn_ne) ≫ φ) m).val =
    (spmSphericalHomEquiv M A (φ ^ n) m).val
  rw [spmSphericalHomEquiv_comp_left, MonoidWithZeroHom.comp_apply, powMonoidWithZeroHom_apply,
    map_pow]
  have hR : ∀ k : ℕ, k ≠ 0 →
      spmSphericalHomEquiv M A (φ ^ k) m = (spmSphericalHomEquiv M A φ m) ^ k := fun k hk ↦ by
    by_cases hm : m = 0
    · subst hm; rw [map_zero, map_zero, zero_pow hk]
    · induction k with
      | zero => exact absurd rfl hk
      | succ k ih =>
        rw [pow_succ, pow_succ, f12ConvMul_homEquiv]
        rcases k with _ | k'
        · rw [pow_zero, pow_zero, f12ConvOne_homEquiv M A hm, one_mul]
        · rw [ih k'.succ_ne_zero]
  rw [hR n hn_ne]

/-- Specialization of `f12Frobenius_comp_point` to Eilenberg--MacLane targets $HR$. -/
theorem f12Frobenius_comp_point_em {M : Type u} [CommMonoidWithZero M] [Nontrivial M]
    [NoZeroDivisors M] (R : Type u) [CommRing R] (n : ℕ) (hn : Odd n)
    (φ : spmSphericalOver M ⟶ emOverF12 R) :
    spmSphericalFrobenius M n hn ≫ φ = φ ^ n := f12Frobenius_comp_point (emOverF12 R) n hn φ

/-- Group isomorphism $\Omega_{\mathrm{spatial}}(K) = \mathrm{Hom}_{\mathbf{F}_{1^2}}
(\mathbf{F}_{1^2}[T^\mathbb{Z}], HK) \cong K^\times$ under Hopf convolution (`CC.tex:1044-1045`).
-/
def omegaSpatialEquiv (K : Type u) [Field K] : (p1AlgGeneric.{u} ⟶ emOverF12 K) ≃* Kˣ where
  toEquiv := p1GenericPointsEquiv K
  map_mul' φ₁ φ₂ := Units.ext (by
    change ((p1GenericPointsEquiv K (φ₁ * φ₂) : Kˣ) : K) =
      ((p1GenericPointsEquiv K φ₁ : Kˣ) : K) * ((p1GenericPointsEquiv K φ₂ : Kˣ) : K)
    rw [p1GenericPointsEquiv_apply_val, p1GenericPointsEquiv_apply_val,
      p1GenericPointsEquiv_apply_val, f12ConvMul_emHomEquiv])

theorem omegaSpatialEquiv_apply (K : Type u) [Field K] (l : p1AlgGeneric.{u} ⟶ emOverF12 K) :
    omegaSpatialEquiv K l = p1GenericPointsEquiv K l := by rfl

theorem omegaSpatialEquiv_symm_apply (K : Type u) [Field K] (u : Kˣ) :
    (omegaSpatialEquiv K).symm u = (p1GenericPointsEquiv K).symm u := by rfl

/-- Complex specialization $\Omega_{\mathrm{spatial}}(\mathbb{C}) \cong \mathbb{C}^\times$. -/
def omegaSpatialComplexEquiv : (p1AlgGeneric.{0} ⟶ emOverF12 ℂ) ≃* ℂˣ := omegaSpatialEquiv ℂ

theorem omegaSpatialComplexEquiv_def : omegaSpatialComplexEquiv = omegaSpatialEquiv ℂ := by rfl

/-- Frobenius on $\Omega_{\mathrm{spatial}}(K)$ corresponds to $u \mapsto u^n$ in $K^\times$. -/
theorem omegaSpatialEquiv_frob {K : Type u} [Field K] (n : ℕ) (hn : Odd n)
    (l : p1AlgGeneric.{u} ⟶ emOverF12 K) :
    omegaSpatialEquiv K (spmSphericalFrobenius ZIntMon.{u} n hn ≫ l) =
      (omegaSpatialEquiv K l) ^ n := by rw [f12Frobenius_comp_point_em, map_pow]

@[simp, grind =] theorem omegaSpatialEquiv_emOverF12Map {K L : Type u} [Field K] [Field L]
    (f : K →+* L) (l : p1AlgGeneric.{u} ⟶ emOverF12 K) :
    omegaSpatialEquiv L (l ≫ emOverF12Map f) =
      Units.map f.toMonoidHom (omegaSpatialEquiv K l) := Units.ext (by
  rw [Units.coe_map]
  change (omegaSpatialEquiv L (l ≫ emOverF12Map f)).val = f (omegaSpatialEquiv K l).val
  rw [omegaSpatialEquiv_apply, omegaSpatialEquiv_apply, p1GenericPointsEquiv_apply_val,
    p1GenericPointsEquiv_apply_val, spmSphericalEmHomEquiv_apply, spmSphericalEmHomEquiv_apply,
    spmSphericalHomEquiv_comp_right]; rfl)

/-- Functorial tensor map $f \otimes g : A_1 \otimes_{\mathbf{F}_{1^2}} B_1 \to
A_2 \otimes_{\mathbf{F}_{1^2}} B_2$ in `CommSAlgebraOver spmSAlgebraU`. -/
def tensorMap {A₁ A₂ B₁ B₂ : CommSAlgebraOver spmSAlgebraU.{u}}
    (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) : A₁.tensor B₁ ⟶ A₂.tensor B₂ :=
  (CommSAlgebraOver.tensorHomEquiv A₁ B₁ (A₂.tensor B₂)).symm
    (f ≫ CommSAlgebraOver.tensorInl A₂ B₂, g ≫ CommSAlgebraOver.tensorInr A₂ B₂)

@[simp, grind =] theorem tensorInl_comp_tensorMap
    {A₁ A₂ B₁ B₂ : CommSAlgebraOver spmSAlgebraU.{u}} (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) :
    CommSAlgebraOver.tensorInl A₁ B₁ ≫ tensorMap f g = f ≫ CommSAlgebraOver.tensorInl A₂ B₂ :=
  CommSAlgebraOver.tensorInl_comp_tensorHomEquiv_symm _ _ _ _

@[simp, grind =] theorem tensorInr_comp_tensorMap
    {A₁ A₂ B₁ B₂ : CommSAlgebraOver spmSAlgebraU.{u}} (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) :
    CommSAlgebraOver.tensorInr A₁ B₁ ≫ tensorMap f g = g ≫ CommSAlgebraOver.tensorInr A₂ B₂ :=
  CommSAlgebraOver.tensorInr_comp_tensorHomEquiv_symm _ _ _ _

@[simp, grind =] theorem tensorMap_comp_tensorHomEquiv_symm
    {A₁ A₂ B₁ B₂ C : CommSAlgebraOver spmSAlgebraU.{u}}
    (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) (u : A₂ ⟶ C) (v : B₂ ⟶ C) :
    tensorMap f g ≫ (CommSAlgebraOver.tensorHomEquiv A₂ B₂ C).symm (u, v) =
      (CommSAlgebraOver.tensorHomEquiv A₁ B₁ C).symm (f ≫ u, g ≫ v) :=
  (CommSAlgebraOver.tensorHomEquiv A₁ B₁ C).injective (by
    rw [Equiv.apply_symm_apply, CommSAlgebraOver.tensorHomEquiv_apply, ← Category.assoc,
      ← Category.assoc, tensorInl_comp_tensorMap, tensorInr_comp_tensorMap, Category.assoc,
      Category.assoc, CommSAlgebraOver.tensorInl_comp_tensorHomEquiv_symm,
      CommSAlgebraOver.tensorInr_comp_tensorHomEquiv_symm])

/-- Inversion automorphism $T \mapsto T^{-1}$ on `ZIntMon`. -/
def zIntInv : ZIntMon.{u} →*₀ ZIntMon.{u} where
  toFun x := ULift.up x.down⁻¹
  map_zero' := ULift.ext inv_zero
  map_one' := ULift.ext inv_one
  map_mul' x y := ULift.ext (mul_inv (a := x.down) (b := y.down))

@[simp, grind =] theorem zIntInv_coordTGen : zIntInv.{u} coordTGen.{u} = coordTGen.{u}⁻¹ := by rfl

@[simp, grind =] theorem zIntInv_comp_self :
    zIntInv.{u}.comp zIntInv.{u} = MonoidWithZeroHom.id ZIntMon.{u} := by
  ext x; exact inv_inv x.down

/-- Antipode / inversion automorphism $T \mapsto T^{-1}$ on `p1AlgGeneric`. -/
def zIntInvEndo : p1AlgGeneric.{u} ⟶ p1AlgGeneric.{u} := spmSphericalMap zIntInv.{u}

@[simp, grind =] theorem zIntInvEndo_comp_self :
    zIntInvEndo.{u} ≫ zIntInvEndo.{u} = 𝟙 p1AlgGeneric.{u} := by
  rw [zIntInvEndo, ← spmSphericalMap_comp, zIntInv_comp_self, spmSphericalMap_id]

@[grind =] theorem zIntInvEndo_comp_point (A : CommSAlgebraOver spmSAlgebraU.{u})
    (l : p1AlgGeneric.{u} ⟶ A) : zIntInvEndo.{u} ≫ l = l⁻¹ := by
  apply (spmSphericalHomEquiv ZIntMon.{u} A).injective; ext m
  have h1 : spmSphericalHomEquiv ZIntMon.{u} A (zIntInvEndo.{u} ≫ l) m =
      spmSphericalHomEquiv ZIntMon.{u} A l m⁻¹ := by
    rw [zIntInvEndo, spmSphericalHomEquiv_comp_left, MonoidWithZeroHom.comp_apply]; rfl
  rw [h1, f12ConvInv_homEquiv]

private def mulMonoidWithZeroHom {M R : Type u} [MonoidWithZero M] [CommMonoidWithZero R]
    (f g : M →*₀ R) : M →*₀ R where
  toFun m := f m * g m
  map_zero' := by rw [map_zero, zero_mul]
  map_one' := by rw [map_one, map_one, one_mul]
  map_mul' x y := by rw [map_mul, map_mul, mul_mul_mul_comm]

private def bombelliGenMHom (M : Type u) [CommMonoidWithZero M] :
    M →*₀ (bombelliAlg M).toSAlgebra.Obj1 where
  toFun := bombelliGenM
  map_zero' := SAlgebra.Obj1.ext (by rw [bombelliGenM_val, SAlgebra.Obj1.zero_val,
    MonoidWithZeroSmash.smashMk_zero_right, SphericalElem.mk_zero_left]; rfl)
  map_one' := SAlgebra.Obj1.ext
    (by rw [bombelliGenM_val, SAlgebra.Obj1.one_val, MonoidWithZeroSmash.smashMk_one_one]; rfl)
  map_mul' m₁ m₂ := SAlgebra.Obj1.ext (by
    rw [bombelliGenM_val, SAlgebra.Obj1.mul_val, bombelliGenM_val, bombelliGenM_val]
    change SphericalElem.mk (MonoidWithZeroSmash.smashMk (1 : BombelliMu4.{u}) (m₁ * m₂)) _ =
      SphericalElem.mul
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk (1 : BombelliMu4.{u}) m₁) (0 : Fin 1).succ)
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk (1 : BombelliMu4.{u}) m₂) (0 : Fin 1).succ)
    have hm := MonoidWithZeroSmash.smashMk_mul_smashMk (1 : BombelliMu4.{u}) 1 m₁ m₂
    rw [one_mul] at hm; rw [SphericalElem.mul_mk, hm]; rfl)

private def mkBombelliCoaction {M : Type u} [CommMonoidWithZero M] (toZ : M →*₀ ZIntMon.{u}) :
    bombelliAlg M ⟶ (bombelliAlg M).tensor p1AlgGeneric.{u} :=
  let T := (bombelliAlg M).tensor p1AlgGeneric.{u}
  let _ := SAlgebra.commMonoidWithZeroObj1 T.toSAlgebra T.isComm
  let inl := (CommSAlgebraOver.tensorInl (bombelliAlg M) p1AlgGeneric.{u}).toHom.toObj1Hom
  let inr := (CommSAlgebraOver.tensorInr (bombelliAlg M) p1AlgGeneric.{u}).toHom.toObj1Hom
  (bombelliHomEquiv M T).symm
    (mulMonoidWithZeroHom (inl.comp (bombelliGenMHom M))
      (inr.comp ((spmSphericalHomEquiv ZIntMon.{u} p1AlgGeneric.{u} (𝟙 _)).comp toZ)),
      ⟨inl (bombelliGenJ M), by rw [← map_pow, bombelliGenJ_sq, f12AlgEps_map]⟩)

/-- Algebraic Hopf coaction $\Delta_+ : \mathcal{O}(\Omega_+) \to \mathcal{O}(\Omega_+)
\otimes_{\mathbf{F}_{1^2}} \mathcal{O}(\Omega_{\mathrm{spatial}})$. -/
def xPlusCoaction : xAlgPlus.{u} ⟶ xAlgPlus.{u}.tensor p1AlgGeneric.{u} :=
  mkBombelliCoaction zGe0ToZ.{u}

/-- Algebraic Hopf coaction $\Delta_- : \mathcal{O}(\Omega_-) \to \mathcal{O}(\Omega_-)
\otimes_{\mathbf{F}_{1^2}} \mathcal{O}(\Omega_{\mathrm{spatial}})$. -/
def xMinusCoaction : xAlgMinus.{u} ⟶ xAlgMinus.{u}.tensor p1AlgGeneric.{u} :=
  mkBombelliCoaction zLe0ToZ.{u}

/-- Algebraic Hopf coaction $\Delta_\Omega : \mathcal{O}(\Omega) \to \mathcal{O}(\Omega)
\otimes_{\mathbf{F}_{1^2}} \mathcal{O}(\Omega_{\mathrm{spatial}})$. -/
def xGenericCoaction : xAlgGeneric.{u} ⟶ xAlgGeneric.{u}.tensor p1AlgGeneric.{u} :=
  mkBombelliCoaction (MonoidWithZeroHom.id ZIntMon.{u})

private lemma mkBombelliCoaction_fst {M : Type u} [CommMonoidWithZero M]
    (toZ : M →*₀ ZIntMon.{u}) (m : M) :
    (bombelliHomEquiv M ((bombelliAlg M).tensor p1AlgGeneric.{u}) (mkBombelliCoaction toZ)).1 m =
      (CommSAlgebraOver.tensorInl (bombelliAlg M) p1AlgGeneric.{u}).toHom.toObj1Hom
          (bombelliGenM m) *
        (CommSAlgebraOver.tensorInr (bombelliAlg M) p1AlgGeneric.{u}).toHom.toObj1Hom
          (spmSphericalHomEquiv ZIntMon.{u} p1AlgGeneric.{u} (𝟙 _) (toZ m)) := by
  change (bombelliHomEquiv M _ ((bombelliHomEquiv M _).symm _)).1 m = _
  rw [Equiv.apply_symm_apply]; rfl

private lemma mkBombelliCoaction_genJ {M : Type u} [CommMonoidWithZero M]
    (toZ : M →*₀ ZIntMon.{u}) :
    (mkBombelliCoaction toZ).toHom.toObj1Hom (bombelliGenJ M) =
      (CommSAlgebraOver.tensorInl (bombelliAlg M) p1AlgGeneric.{u}).toHom.toObj1Hom
        (bombelliGenJ M) := by
  rw [← bombelliHomEquiv_apply_snd]
  change (bombelliHomEquiv M _ ((bombelliHomEquiv M _).symm _)).2.1 = _
  rw [Equiv.apply_symm_apply]

private lemma spmId_comp_toObj1Hom {A : CommSAlgebraOver spmSAlgebraU.{u}}
    (l : p1AlgGeneric.{u} ⟶ A) (m : ZIntMon.{u}) :
    l.toHom.toObj1Hom (spmSphericalHomEquiv ZIntMon.{u} p1AlgGeneric.{u} (𝟙 _) m) =
      spmSphericalHomEquiv ZIntMon.{u} A l m := by
  have h := DFunLike.congr_fun (spmSphericalHomEquiv_comp_right (𝟙 p1AlgGeneric.{u}) l) m
  rw [Category.id_comp, MonoidWithZeroHom.comp_apply] at h; exact h.symm

private lemma zIntInvEndo_toObj1Hom_spm (m : ZIntMon.{u}) :
    zIntInvEndo.{u}.toHom.toObj1Hom (spmSphericalHomEquiv ZIntMon.{u} p1AlgGeneric.{u} (𝟙 _) m) =
      spmSphericalHomEquiv ZIntMon.{u} p1AlgGeneric.{u} (𝟙 _) m⁻¹ := by
  rw [spmId_comp_toObj1Hom, zIntInvEndo, ← Category.comp_id (spmSphericalMap zIntInv.{u}),
    spmSphericalHomEquiv_comp_left]; rfl

private lemma mkBombelliCoaction_comp_fst {M : Type u} [CommMonoidWithZero M]
    (toZ : M →*₀ ZIntMon.{u}) {C : CommSAlgebraOver spmSAlgebraU.{u}}
    (ψ : (bombelliAlg M).tensor p1AlgGeneric.{u} ⟶ C) (m : M) :
    (bombelliHomEquiv M C (mkBombelliCoaction toZ ≫ ψ)).1 m =
      (CommSAlgebraOver.tensorInl (bombelliAlg M) p1AlgGeneric.{u} ≫ ψ).toHom.toObj1Hom
          (bombelliGenM m) *
        (CommSAlgebraOver.tensorInr (bombelliAlg M) p1AlgGeneric.{u} ≫ ψ).toHom.toObj1Hom
          (spmSphericalHomEquiv ZIntMon.{u} p1AlgGeneric.{u} (𝟙 _) (toZ m)) := by
  rw [bombelliHomEquiv_comp_right]; dsimp only
  rw [MonoidWithZeroHom.comp_apply, mkBombelliCoaction_fst, map_mul]; rfl

private lemma mkBombelliCoaction_comp_snd {M : Type u} [CommMonoidWithZero M]
    (toZ : M →*₀ ZIntMon.{u}) {C : CommSAlgebraOver spmSAlgebraU.{u}}
    (ψ : (bombelliAlg M).tensor p1AlgGeneric.{u} ⟶ C) :
    (bombelliHomEquiv M C (mkBombelliCoaction toZ ≫ ψ)).2.1 =
      (CommSAlgebraOver.tensorInl (bombelliAlg M) p1AlgGeneric.{u} ≫ ψ).toHom.toObj1Hom
        (bombelliGenJ M) := by
  rw [bombelliHomEquiv_comp_right]; dsimp only
  rw [bombelliHomEquiv_apply_snd, mkBombelliCoaction_genJ]; rfl

private lemma xRhoPlus_genM :
    xRhoPlus.{u}.toHom.toObj1Hom (bombelliGenM coordTPlus.{u}) = bombelliGenM coordTGen.{u} := by
  rw [bombelliGenM_eq_homEquiv_fst_id, ← Category.comp_id xRhoPlus.{u}, xRhoPlus_def,
    bombelliHomEquiv_comp_bombelliMap_false, MonoidWithZeroHom.comp_apply, zGe0ToZ_coordTPlus,
    ← bombelliGenM_eq_homEquiv_fst_id]; rfl

private lemma xRhoMinus_genM :
    xRhoMinus.{u}.toHom.toObj1Hom (bombelliGenM coordTMinus.{u}) =
      bombelliGenM (coordTGen.{u}⁻¹) := by
  rw [bombelliGenM_eq_homEquiv_fst_id, ← Category.comp_id xRhoMinus.{u}, xRhoMinus_def,
    bombelliHomEquiv_comp_bombelliMap_true, MonoidWithZeroHom.comp_apply, zLe0ToZ_coordTMinus,
    ← bombelliGenM_eq_homEquiv_fst_id]; rfl

/-- Restriction compatibility on $\Omega_+$:
$\Delta_\Omega \circ \rho_+ = (\rho_+ \otimes \mathrm{id}) \circ \Delta_+$. -/
theorem xRhoPlus_comp_xGenericCoaction :
    xRhoPlus.{u} ≫ xGenericCoaction.{u} =
      xPlusCoaction.{u} ≫ tensorMap xRhoPlus.{u} (𝟙 p1AlgGeneric.{u}) := by
  let T := xAlgGeneric.{u}.tensor p1AlgGeneric.{u}
  let _ := SAlgebra.commMonoidWithZeroObj1 T.toSAlgebra T.isComm
  apply (bombelliHomEquiv ZGe0Mon.{u} T).injective
  conv_lhs => rw [xRhoPlus_def, bombelliHomEquiv_comp_bombelliMap_false]
  refine Prod.ext ((zGe0HomEquiv _).injective ?_) (Subtype.ext ?_)
  · dsimp only; rw [zGe0HomEquiv_apply, zGe0HomEquiv_apply, MonoidWithZeroHom.comp_apply,
      xGenericCoaction, xPlusCoaction, mkBombelliCoaction_fst, mkBombelliCoaction_comp_fst,
      tensorInl_comp_tensorMap, tensorInr_comp_tensorMap, Category.id_comp,
      MonoidWithZeroHom.id_apply, zGe0ToZ_coordTPlus, ← comp_toObj1Hom_apply, xRhoPlus_genM]
  · dsimp only; rw [xGenericCoaction, xPlusCoaction, mkBombelliCoaction_comp_snd,
      tensorInl_comp_tensorMap, ← comp_toObj1Hom_apply, bombelliHomEquiv_apply_snd,
      mkBombelliCoaction_genJ, xRhoPlus_genJ]

/-- Restriction compatibility on $\Omega_-$:
$\Delta_\Omega \circ \rho_- = (\rho_- \otimes \mathrm{id}) \circ \Delta_-$. -/
theorem xRhoMinus_comp_xGenericCoaction :
    xRhoMinus.{u} ≫ xGenericCoaction.{u} =
      xMinusCoaction.{u} ≫ tensorMap xRhoMinus.{u} (𝟙 p1AlgGeneric.{u}) := by
  let T := xAlgGeneric.{u}.tensor p1AlgGeneric.{u}
  let _ := SAlgebra.commMonoidWithZeroObj1 T.toSAlgebra T.isComm
  apply (bombelliHomEquiv ZLe0Mon.{u} T).injective
  conv_lhs => rw [xRhoMinus_def, bombelliHomEquiv_comp_bombelliMap_true]
  refine Prod.ext ((zGe0HomEquiv _).injective ?_) (Subtype.ext ?_)
  · dsimp only; rw [zGe0HomEquiv_apply, zGe0HomEquiv_apply, MonoidWithZeroHom.comp_apply,
      show coordTPlus.{u} = coordTMinus.{u} from rfl, xGenericCoaction, xMinusCoaction,
      mkBombelliCoaction_fst, mkBombelliCoaction_comp_fst, tensorInl_comp_tensorMap,
      tensorInr_comp_tensorMap, Category.id_comp, MonoidWithZeroHom.id_apply, zLe0ToZ_coordTMinus,
      ← comp_toObj1Hom_apply, xRhoMinus_genM]
  · dsimp only; rw [xGenericCoaction, xMinusCoaction, mkBombelliCoaction_comp_snd,
      tensorInl_comp_tensorMap, ← comp_toObj1Hom_apply, bombelliHomEquiv_apply_snd,
      mkBombelliCoaction_genJ, xRhoMinus_genJ, map_mul, f12AlgEps_map]

/-- Compatibility of $\alpha_+^*$ with the Hopf coactions:
$\Delta_+ \circ \alpha_+^* = (\alpha_+^* \otimes \mathrm{inv}) \circ \Delta_-$. -/
theorem alphaPlusHom_comp_xPlusCoaction :
    alphaPlusHom.{u} ≫ xPlusCoaction.{u} =
      xMinusCoaction.{u} ≫ tensorMap alphaPlusHom.{u} zIntInvEndo.{u} := by
  let T := xAlgPlus.{u}.tensor p1AlgGeneric.{u}
  let _ := SAlgebra.commMonoidWithZeroObj1 T.toSAlgebra T.isComm
  apply (bombelliHomEquiv ZLe0Mon.{u} T).injective; rw [bombelliHomEquiv_comp_right]
  refine Prod.ext ((zGe0HomEquiv T.toSAlgebra.Obj1).injective ?_) (Subtype.ext ?_)
  · have ha : alphaPlusHom.{u}.toHom.toObj1Hom (bombelliGenM coordTMinus.{u}) =
        f12AlgEps xAlgPlus.{u} * bombelliGenM coordTPlus.{u} := by
      rw [bombelliGenM_eq_homEquiv_fst_id, alphaPlusHom_coordTMinus]
    simp only [zGe0HomEquiv_apply, MonoidWithZeroHom.comp_apply,
      show coordTPlus.{u} = coordTMinus.{u} from rfl]
    rw [← bombelliGenM_eq_homEquiv_fst_id, ha, map_mul, f12AlgEps_map,
      bombelliGenM_eq_homEquiv_fst_id, xPlusCoaction, xMinusCoaction, mkBombelliCoaction_fst,
      mkBombelliCoaction_comp_fst, tensorInl_comp_tensorMap, tensorInr_comp_tensorMap,
      zGe0ToZ_coordTPlus, zLe0ToZ_coordTMinus, ← comp_toObj1Hom_apply, ← comp_toObj1Hom_apply, ha,
      map_mul, f12AlgEps_map, zIntInvEndo_toObj1Hom_spm, inv_inv, mul_assoc]
  · dsimp only; rw [bombelliHomEquiv_apply_snd, xPlusCoaction, xMinusCoaction, alphaPlusHom_genJ,
      mkBombelliCoaction_genJ, mkBombelliCoaction_comp_snd, tensorInl_comp_tensorMap,
      ← comp_toObj1Hom_apply, alphaPlusHom_genJ]

/-- Compatibility of $\alpha_-^*$ with the Hopf coactions:
$\Delta_- \circ \alpha_-^* = (\alpha_-^* \otimes \mathrm{inv}) \circ \Delta_+$. -/
theorem alphaMinusHom_comp_xMinusCoaction :
    alphaMinusHom.{u} ≫ xMinusCoaction.{u} =
      xPlusCoaction.{u} ≫ tensorMap alphaMinusHom.{u} zIntInvEndo.{u} := by
  let T := xAlgMinus.{u}.tensor p1AlgGeneric.{u}
  let _ := SAlgebra.commMonoidWithZeroObj1 T.toSAlgebra T.isComm
  apply (bombelliHomEquiv ZGe0Mon.{u} T).injective; rw [bombelliHomEquiv_comp_right]
  refine Prod.ext ((zGe0HomEquiv T.toSAlgebra.Obj1).injective ?_) (Subtype.ext ?_)
  · have ha : alphaMinusHom.{u}.toHom.toObj1Hom (bombelliGenM coordTPlus.{u}) =
        f12AlgEps xAlgMinus.{u} * bombelliGenM coordTMinus.{u} := by
      rw [bombelliGenM_eq_homEquiv_fst_id, alphaMinusHom_coordTPlus]
    simp only [zGe0HomEquiv_apply, MonoidWithZeroHom.comp_apply]
    rw [← bombelliGenM_eq_homEquiv_fst_id, ha, map_mul, f12AlgEps_map,
      bombelliGenM_eq_homEquiv_fst_id, xMinusCoaction, xPlusCoaction, mkBombelliCoaction_fst,
      mkBombelliCoaction_comp_fst, tensorInl_comp_tensorMap, tensorInr_comp_tensorMap,
      zLe0ToZ_coordTMinus, zGe0ToZ_coordTPlus, ← comp_toObj1Hom_apply, ← comp_toObj1Hom_apply, ha,
      map_mul, f12AlgEps_map, zIntInvEndo_toObj1Hom_spm, mul_assoc]
  · dsimp only; rw [bombelliHomEquiv_apply_snd, xMinusCoaction, xPlusCoaction, alphaMinusHom_genJ,
      mkBombelliCoaction_genJ, mkBombelliCoaction_comp_snd, tensorInl_comp_tensorMap,
      ← comp_toObj1Hom_apply, alphaMinusHom_genJ]

/-- Compatibility of $\alpha^*$ with $\Delta_\Omega$:
$\Delta_\Omega \circ \alpha^* = (\alpha^* \otimes \mathrm{inv}) \circ \Delta_\Omega$. -/
theorem alphaGenericEndo_comp_xGenericCoaction :
    alphaGenericEndo.{u} ≫ xGenericCoaction.{u} =
      xGenericCoaction.{u} ≫ tensorMap alphaGenericEndo.{u} zIntInvEndo.{u} := by
  let T := xAlgGeneric.{u}.tensor p1AlgGeneric.{u}
  let _ := SAlgebra.commMonoidWithZeroObj1 T.toSAlgebra T.isComm
  apply (bombelliHomEquiv ZIntMon.{u} T).injective; rw [bombelliHomEquiv_comp_right]
  refine Prod.ext ((zIntHomEquiv T.toSAlgebra.Obj1).injective (Units.ext ?_)) (Subtype.ext ?_)
  · have ha : alphaGenericEndo.{u}.toHom.toObj1Hom (bombelliGenM coordTGen.{u}) =
        f12AlgEps xAlgGeneric.{u} * bombelliGenM coordTGen.{u}⁻¹ := by
      rw [bombelliGenM_eq_homEquiv_fst_id, alphaGenericEndo_coordTGen]
    simp only [zIntHomEquiv_apply_val, MonoidWithZeroHom.comp_apply]
    rw [← bombelliGenM_eq_homEquiv_fst_id, ha, map_mul, f12AlgEps_map,
      bombelliGenM_eq_homEquiv_fst_id, xGenericCoaction, mkBombelliCoaction_fst,
      mkBombelliCoaction_comp_fst, tensorInl_comp_tensorMap, tensorInr_comp_tensorMap,
      MonoidWithZeroHom.id_apply, ← comp_toObj1Hom_apply, ← comp_toObj1Hom_apply, ha, map_mul,
      f12AlgEps_map, zIntInvEndo_toObj1Hom_spm, mul_assoc]; rfl
  · dsimp only; rw [bombelliHomEquiv_apply_snd, xGenericCoaction, alphaGenericEndo_genJ, map_mul,
      f12AlgEps_map, mkBombelliCoaction_genJ, mkBombelliCoaction_comp_snd,
      tensorInl_comp_tensorMap, ← comp_toObj1Hom_apply, alphaGenericEndo_genJ, map_mul,
      f12AlgEps_map]

private lemma xPlusPointsEquiv_coaction_apply {K : Type u} [Field K]
    (φ : xAlgPlus.{u} ⟶ emOverF12 K) (l : p1AlgGeneric.{u} ⟶ emOverF12 K) :
    xPlusPointsEquiv K (xPlusCoaction.{u} ≫
        (CommSAlgebraOver.tensorHomEquiv xAlgPlus.{u} p1AlgGeneric.{u} (emOverF12 K)).symm
          (φ, l)) =
      ((xPlusPointsEquiv K φ).1 * ((omegaSpatialEquiv K l : Kˣ) : K),
        (xPlusPointsEquiv K φ).2) :=
  Prod.ext
    (by rw [xPlusPointsEquiv_apply_fst, xPlusPointsEquiv_apply_fst, bombelliEmHomEquiv_apply_fst,
          bombelliEmHomEquiv_apply_fst, xPlusCoaction, mkBombelliCoaction_comp_fst,
          CommSAlgebraOver.tensorInl_comp_tensorHomEquiv_symm,
          CommSAlgebraOver.tensorInr_comp_tensorHomEquiv_symm, emObj1Equiv_map_mul,
          bombelliGenM_eq_homEquiv_fst_id, zGe0ToZ_coordTPlus, spmId_comp_toObj1Hom,
          omegaSpatialEquiv_apply, p1GenericPointsEquiv_apply_val]; rfl)
    (Subtype.ext (by dsimp only; rw [xPlusPointsEquiv_apply_snd, xPlusPointsEquiv_apply_snd,
      bombelliEmHomEquiv_apply_snd, bombelliEmHomEquiv_apply_snd, xPlusCoaction,
      mkBombelliCoaction_comp_snd, CommSAlgebraOver.tensorInl_comp_tensorHomEquiv_symm,
      bombelliHomEquiv_apply_snd]))

private lemma xMinusPointsEquiv_coaction_apply {K : Type u} [Field K]
    (φ : xAlgMinus.{u} ⟶ emOverF12 K) (l : p1AlgGeneric.{u} ⟶ emOverF12 K) :
    xMinusPointsEquiv K (xMinusCoaction.{u} ≫
        (CommSAlgebraOver.tensorHomEquiv xAlgMinus.{u} p1AlgGeneric.{u} (emOverF12 K)).symm
          (φ, l)) =
      ((xMinusPointsEquiv K φ).1 * (((omegaSpatialEquiv K l)⁻¹ : Kˣ) : K),
        (xMinusPointsEquiv K φ).2) :=
  Prod.ext
    (by rw [xMinusPointsEquiv_apply_fst, xMinusPointsEquiv_apply_fst, bombelliEmHomEquiv_apply_fst,
          bombelliEmHomEquiv_apply_fst, xMinusCoaction, mkBombelliCoaction_comp_fst,
          CommSAlgebraOver.tensorInl_comp_tensorHomEquiv_symm,
          CommSAlgebraOver.tensorInr_comp_tensorHomEquiv_symm, emObj1Equiv_map_mul,
          bombelliGenM_eq_homEquiv_fst_id, zLe0ToZ_coordTMinus, spmId_comp_toObj1Hom,
          omegaSpatialEquiv_apply, Units.val_inv_eq_inv_val, p1GenericPointsEquiv_apply_val,
          ← map_inv₀]; rfl)
    (Subtype.ext (by dsimp only; rw [xMinusPointsEquiv_apply_snd, xMinusPointsEquiv_apply_snd,
      bombelliEmHomEquiv_apply_snd, bombelliEmHomEquiv_apply_snd, xMinusCoaction,
      mkBombelliCoaction_comp_snd, CommSAlgebraOver.tensorInl_comp_tensorHomEquiv_symm,
      bombelliHomEquiv_apply_snd]))

private lemma unitsSmul_one {K : Type u} [Field K] (z : OnePoint K) :
    OnePoint.map (fun t : K ↦ ((1 : Kˣ) : K) * t) z = z := by
  induction z using OnePoint.rec <;> simp [OnePoint.map_some]

private lemma unitsSmul_mul {K : Type u} [Field K] (u₁ u₂ : Kˣ) (z : OnePoint K) :
    OnePoint.map (fun t : K ↦ ((u₁ * u₂ : Kˣ) : K) * t) z =
      OnePoint.map (fun t : K ↦ (u₁ : K) * t) (OnePoint.map (fun t : K ↦ (u₂ : K) * t) z) := by
  induction z using OnePoint.rec <;> simp [OnePoint.map_some, mul_assoc]

private lemma unitsSmul_weyl {K : Type u} [Field K] (u : Kˣ) (z : OnePoint K) :
    weylOnePoint (OnePoint.map (fun t : K ↦ (u : K) * t) z) =
      OnePoint.map (fun t : K ↦ (u⁻¹ : Kˣ) * t) (weylOnePoint z) := by
  induction z using OnePoint.rec with
  | infty => rw [OnePoint.map_infty, weylOnePoint_infty, OnePoint.map_some, mul_zero]
  | coe t =>
    rcases eq_or_ne t 0 with rfl | ht
    · rw [OnePoint.map_some, mul_zero, weylOnePoint_zero, OnePoint.map_infty]
    · rw [OnePoint.map_some, weylOnePoint_coe (mul_ne_zero u.ne_zero ht), weylOnePoint_coe ht,
        OnePoint.map_some, Units.val_inv_eq_inv_val]; congr 1; field_simp

private lemma unitsSmul_ringHom {K : Type u} [Field K] (f : K →+* K) (u : Kˣ) (z : OnePoint K) :
    OnePoint.map f (OnePoint.map (fun t : K ↦ (u : K) * t) z) =
      OnePoint.map (fun t : K ↦ (Units.map f.toMonoidHom u : K) * t) (OnePoint.map f z) := by
  induction z using OnePoint.rec <;> simp [OnePoint.map_some, map_mul]

/-- Canonical scaling action of $\Omega_{\mathrm{spatial}}(K)$ on $\mathcal{X}(K)$ induced by the
Hopf coactions `xPlusCoaction` and `xMinusCoaction` (`CC.tex:1044-1051`). -/
def omegaSmulXF12Points {K : Type u} [Field K] (l : p1AlgGeneric.{u} ⟶ emOverF12 K)
    (p : XF12Points K) : XF12Points K :=
  mkXF12Endo (OnePoint.map (fun t : K ↦ ((omegaSpatialEquiv K l : Kˣ) : K) * t))
    (fun _ ↦ Sum.map (OnePoint.map (fun t : K ↦ ((omegaSpatialEquiv K l : Kˣ) : K) * t))
      (OnePoint.map (fun t : K ↦ ((omegaSpatialEquiv K l : Kˣ) : K) * t))) p

/-- Under `xF12PointsEquivSumOnePoint`, `omegaSmulXF12Points l` scales coordinates on each copy by
`omegaSpatialEquiv K l`. -/
theorem omegaSmulXF12Points_eq_sumOnePoint {K : Type u} [Field K] (hchar : ringChar K ≠ 2)
    (iK : K) (hiK : iK ^ 2 = -1) (l : p1AlgGeneric.{u} ⟶ emOverF12 K) (p : XF12Points K) :
    xF12PointsEquivSumOnePoint hchar iK hiK (omegaSmulXF12Points l p) =
      Sum.map (OnePoint.map (fun t : K ↦ ((omegaSpatialEquiv K l : Kˣ) : K) * t))
        (OnePoint.map (fun t : K ↦ ((omegaSpatialEquiv K l : Kˣ) : K) * t))
        (xF12PointsEquivSumOnePoint hchar iK hiK p) :=
  mkXF12Endo_sumOnePoint hchar iK hiK _ _ (fun _ s _ ↦ by cases s <;> rfl) p

/-- In char $2$, `omegaSmulXF12Points l` scales finite coordinates by `omegaSpatialEquiv K l`. -/
theorem omegaSmulXF12Points_charTwo {K : Type u} [Field K] (hchar : ringChar K = 2)
    (l : p1AlgGeneric.{u} ⟶ emOverF12 K) (p : XF12Points K) :
    xF12PointsEquivOnePointOfCharTwo hchar (omegaSmulXF12Points l p) =
      OnePoint.map (fun t : K ↦ ((omegaSpatialEquiv K l : Kˣ) : K) * t)
        (xF12PointsEquivOnePointOfCharTwo hchar p) :=
  mkXF12Endo_charTwo hchar _ _ p

/-- Chart action of `omegaSmulXF12Points l` on $\Omega_+(K)$ via `xPlusCoaction`. -/
theorem omegaSmulXF12Points_inl {K : Type u} [Field K]
    (l : p1AlgGeneric.{u} ⟶ emOverF12 K) (φ : xAlgPlus.{u} ⟶ emOverF12 K) :
    omegaSmulXF12Points l (xF12PointsInl φ) =
      xF12PointsInl (xPlusCoaction.{u} ≫
        (CommSAlgebraOver.tensorHomEquiv xAlgPlus.{u} p1AlgGeneric.{u} (emOverF12 K)).symm
          (φ, l)) := by
  classical
  have hc := xPlusPointsEquiv_coaction_apply φ l
  have hfst := congrArg Prod.fst hc; have hsnd := congrArg (fun p ↦ p.2.1) hc
  by_cases hchar : ringChar K = 2
  · apply (xF12PointsEquivOnePointOfCharTwo hchar).injective
    rw [omegaSmulXF12Points_charTwo hchar, xF12PointsEquivOnePoint_of_charTwo_inl,
      xF12PointsEquivOnePoint_of_charTwo_inl, OnePoint.map_some, hfst, mul_comm]
  · let iK := (xPlusPointsEquiv K φ).2.1; have hiK : iK ^ 2 = -1 := (xPlusPointsEquiv K φ).2.2
    apply (xF12PointsEquivSumOnePoint hchar iK hiK).injective
    rw [omegaSmulXF12Points_eq_sumOnePoint hchar iK hiK,
      xF12PointsEquivSumOnePoint_inl_pos hchar iK hiK φ rfl, Sum.map_inl, OnePoint.map_some,
      xF12PointsEquivSumOnePoint_inl_pos hchar iK hiK _ hsnd, hfst, mul_comm]

/-- Chart action of `omegaSmulXF12Points l` on $\Omega_-(K)$ via `xMinusCoaction`. -/
theorem omegaSmulXF12Points_inr {K : Type u} [Field K] (hchar : ringChar K ≠ 2)
    (l : p1AlgGeneric.{u} ⟶ emOverF12 K) (φ : xAlgMinus.{u} ⟶ emOverF12 K) :
    omegaSmulXF12Points l (xF12PointsInr φ) =
      xF12PointsInr (xMinusCoaction.{u} ≫
        (CommSAlgebraOver.tensorHomEquiv xAlgMinus.{u} p1AlgGeneric.{u} (emOverF12 K)).symm
          (φ, l)) := by
  let iK := (xMinusPointsEquiv K φ).2.1; have hiK : iK ^ 2 = -1 := (xMinusPointsEquiv K φ).2.2
  apply (xF12PointsEquivSumOnePoint hchar iK hiK).injective
  rw [omegaSmulXF12Points_eq_sumOnePoint hchar iK hiK]
  have hc := xMinusPointsEquiv_coaction_apply φ l
  have hfst := congrArg Prod.fst hc; have hsnd := congrArg (fun p ↦ p.2.1) hc
  by_cases hs : (xMinusPointsEquiv K φ).1 = 0
  · rw [xF12PointsEquivSumOnePoint_inr_pos_zero hchar iK hiK φ hs rfl, Sum.map_inr,
      OnePoint.map_infty, xF12PointsEquivSumOnePoint_inr_pos_zero hchar iK hiK _
        (by rw [hfst, hs, zero_mul]) hsnd]
  · rw [xF12PointsEquivSumOnePoint_inr_pos_ne_zero hchar iK hiK φ hs rfl, Sum.map_inr,
      OnePoint.map_some, xF12PointsEquivSumOnePoint_inr_pos_ne_zero hchar iK hiK _
        (by rw [hfst]; exact mul_ne_zero hs (Units.ne_zero _)) hsnd, hfst, Units.val_inv_eq_inv_val]
    congr 1; field_simp

/-- Multiplicative group action of $\Omega_{\mathrm{spatial}}(K)$ on $\mathcal{X}(K)$. -/
scoped instance instMulActionOmegaXF12Points (K : Type u) [Field K] :
    MulAction (p1AlgGeneric.{u} ⟶ emOverF12 K) (XF12Points K) where
  smul := omegaSmulXF12Points
  one_smul p := by
    exact xF12Points_eq_of_charts
      (fun hchar ↦ by change xF12PointsEquivOnePointOfCharTwo hchar (omegaSmulXF12Points 1 p) = _
                      rw [omegaSmulXF12Points_charTwo hchar, map_one, unitsSmul_one])
      (fun hchar iK hiK ↦ by
        change xF12PointsEquivSumOnePoint hchar iK hiK (omegaSmulXF12Points 1 p) = _
        rw [omegaSmulXF12Points_eq_sumOnePoint hchar iK hiK, map_one]
        cases xF12PointsEquivSumOnePoint hchar iK hiK p <;>
          simp only [Sum.map_inl, Sum.map_inr, unitsSmul_one])
  mul_smul l₁ l₂ p := by
    exact xF12Points_eq_of_charts
      (fun hchar ↦ by
        change xF12PointsEquivOnePointOfCharTwo hchar (omegaSmulXF12Points (l₁ * l₂) p) =
          xF12PointsEquivOnePointOfCharTwo hchar
            (omegaSmulXF12Points l₁ (omegaSmulXF12Points l₂ p))
        simp only [omegaSmulXF12Points_charTwo hchar, map_mul, unitsSmul_mul])
      (fun hchar iK hiK ↦ by
        change xF12PointsEquivSumOnePoint hchar iK hiK (omegaSmulXF12Points (l₁ * l₂) p) =
          xF12PointsEquivSumOnePoint hchar iK hiK
            (omegaSmulXF12Points l₁ (omegaSmulXF12Points l₂ p))
        simp only [omegaSmulXF12Points_eq_sumOnePoint hchar iK hiK, map_mul]
        cases xF12PointsEquivSumOnePoint hchar iK hiK p <;>
          simp only [Sum.map_inl, Sum.map_inr, unitsSmul_mul])

@[simp] theorem omega_smul_def {K : Type u} [Field K]
    (l : p1AlgGeneric.{u} ⟶ emOverF12 K) (p : XF12Points K) :
    l • p = omegaSmulXF12Points l p := by rfl

/-- Twisted equivariance of $\alpha$: $\alpha(l \cdot p) = l^{-1} \cdot \alpha(p)$. -/
theorem alphaXF12Points_omegaSmul {K : Type u} [Field K]
    (l : p1AlgGeneric.{u} ⟶ emOverF12 K) (p : XF12Points K) :
    alphaXF12Points (l • p) = l⁻¹ • alphaXF12Points p :=
  xF12Points_eq_of_charts
    (fun hchar ↦ by simp only [omega_smul_def, alphaXF12Points_charTwo hchar,
      omegaSmulXF12Points_charTwo hchar, map_inv, unitsSmul_weyl])
    (fun hchar iK hiK ↦ by
      simp only [omega_smul_def, alphaXF12Points_eq_weyl_of hchar iK hiK,
        omegaSmulXF12Points_eq_sumOnePoint hchar iK hiK, map_inv]
      cases xF12PointsEquivSumOnePoint hchar iK hiK p <;> simp [unitsSmul_weyl])

/-- Compatibility of Galois post-composition with $\Omega_{\mathrm{spatial}}(K)$-scaling. -/
theorem ringHomXF12Points_omegaSmul {K : Type u} [Field K] (f : K →+* K)
    (l : p1AlgGeneric.{u} ⟶ emOverF12 K) (p : XF12Points K) :
    ringHomXF12Points f (l • p) = (l ≫ emOverF12Map f) • ringHomXF12Points f p :=
  xF12Points_eq_of_charts
    (fun hchar ↦ by simp only [omega_smul_def, ringHomXF12Points_charTwo hchar,
      omegaSmulXF12Points_charTwo hchar, omegaSpatialEquiv_emOverF12Map, unitsSmul_ringHom])
    (fun hchar iK hiK ↦ by
      classical
      simp only [omega_smul_def, ringHomXF12Points_eq_sumOnePoint hchar iK hiK,
        omegaSmulXF12Points_eq_sumOnePoint hchar iK hiK, omegaSpatialEquiv_emOverF12Map]
      split_ifs <;> cases xF12PointsEquivSumOnePoint hchar iK hiK p <;> simp [unitsSmul_ringHom])

/-- Conjugate element in $\Omega_{\mathrm{spatial}}(\mathbb{C})$ under complex conjugation. -/
def conjOmega (l : p1AlgGeneric.{0} ⟶ emOverF12 ℂ) : p1AlgGeneric.{0} ⟶ emOverF12 ℂ :=
  l ≫ emOverF12Map (starRingEnd ℂ)

theorem conjOmega_def (l : p1AlgGeneric.{0} ⟶ emOverF12 ℂ) :
    conjOmega l = l ≫ emOverF12Map (starRingEnd ℂ) := by rfl

@[simp, grind =] theorem omegaSpatialComplexEquiv_conjOmega
    (l : p1AlgGeneric.{0} ⟶ emOverF12 ℂ) :
    omegaSpatialComplexEquiv (conjOmega l) = star (omegaSpatialComplexEquiv l) :=
  Units.ext (by rw [omegaSpatialComplexEquiv_def, conjOmega_def,
    omegaSpatialEquiv_emOverF12Map, Units.coe_map, Units.coe_star]; rfl)

/-- Compatibility of complex conjugation with the $\Omega_{\mathrm{spatial}}(\mathbb{C})$-action. -/
theorem conjXF12Points_omegaSmul (l : p1AlgGeneric.{0} ⟶ emOverF12 ℂ) (p : XF12Points ℂ) :
    conjXF12Points (l • p) = (conjOmega l) • conjXF12Points p :=
  ringHomXF12Points_omegaSmul (starRingEnd ℂ) l p

/-- Predicate for points on the first projective line sheet $\mathbb{P}^1(K)_1 \subset
\mathcal{X}(K)$. -/
def IsPosImaginarySheet {K : Type u} [Field K] (hchar : ringChar K ≠ 2)
    (iK : K) (hiK : iK ^ 2 = -1) (p : XF12Points K) : Prop :=
  (xF12PointsEquivSumOnePoint hchar iK hiK p).isLeft

/-- Canonical sheet-1 section $\mathscr{C}_\infty(K) \hookrightarrow \mathcal{X}(K)$
(`CC.tex:1005-1031`). -/
def cInftySheet1Section {K : Type u} [Field K] (hchar : ringChar K ≠ 2)
    (iK : K) (hiK : iK ^ 2 = -1) : CInftyPoints K ↪ XF12Points K where
  toFun q := (xF12PointsEquivSumOnePoint hchar iK hiK).symm
    (Sum.inl (cInftyPointsEquivOnePoint hchar iK hiK q))
  inj' _ _ h := (cInftyPointsEquivOnePoint hchar iK hiK).injective
    (Sum.inl.inj ((xF12PointsEquivSumOnePoint hchar iK hiK).symm.injective h))

theorem cInftySheet1Section_apply {K : Type u} [Field K]
    (hchar : ringChar K ≠ 2) (iK : K) (hiK : iK ^ 2 = -1) (q : CInftyPoints K) :
    cInftySheet1Section hchar iK hiK q = (xF12PointsEquivSumOnePoint hchar iK hiK).symm
      (Sum.inl (cInftyPointsEquivOnePoint hchar iK hiK q)) := by rfl

@[simp, grind =] theorem xF12PointsEquivSumOnePoint_cInftySheet1Section {K : Type u} [Field K]
    (hchar : ringChar K ≠ 2) (iK : K) (hiK : iK ^ 2 = -1) (q : CInftyPoints K) :
    xF12PointsEquivSumOnePoint hchar iK hiK (cInftySheet1Section hchar iK hiK q) =
      Sum.inl (cInftyPointsEquivOnePoint hchar iK hiK q) :=
  (xF12PointsEquivSumOnePoint hchar iK hiK).apply_symm_apply _

theorem isPosImaginarySheet_cInftySheet1Section {K : Type u} [Field K]
    (hchar : ringChar K ≠ 2) (iK : K) (hiK : iK ^ 2 = -1) (q : CInftyPoints K) :
    IsPosImaginarySheet hchar iK hiK (cInftySheet1Section hchar iK hiK q) := by
  rw [IsPosImaginarySheet, xF12PointsEquivSumOnePoint_cInftySheet1Section]; rfl

@[simp, grind =] theorem cInftyPointsMk_cInftySheet1Section {K : Type u} [Field K]
    (hchar : ringChar K ≠ 2) (iK : K) (hiK : iK ^ 2 = -1) (q : CInftyPoints K) :
    cInftyPointsMk (cInftySheet1Section hchar iK hiK q) = q :=
  (cInftyPointsEquivOnePoint hchar iK hiK).injective
    (by rw [cInftySheet1Section_apply, cInftyPointsEquivOnePoint_mk_inl])

/-- Induced action of $\Omega_{\mathrm{spatial}}(K)$ on $\mathscr{C}_\infty(K)$ via the sheet-1
section `cInftySheet1Section` (`CC.tex:1044-1051`). -/
def omegaSmulCInftyPoints {K : Type u} [Field K] (hchar : ringChar K ≠ 2)
    (iK : K) (hiK : iK ^ 2 = -1) (l : p1AlgGeneric.{u} ⟶ emOverF12 K)
    (q : CInftyPoints K) : CInftyPoints K :=
  cInftyPointsMk (l • cInftySheet1Section hchar iK hiK q)

/-- Specialization of `omegaSmulCInftyPoints` to $\mathbb{C}$. -/
def omegaSmulCInftyPointsComplex (l : p1AlgGeneric.{0} ⟶ emOverF12 ℂ)
    (q : CInftyPoints ℂ) : CInftyPoints ℂ :=
  omegaSmulCInftyPoints (by rw [ringChar.eq_zero]; decide) Complex.I Complex.I_sq l q

/-- Under `cInftyComplexEquiv`, `omegaSmulCInftyPointsComplex` agrees strictly with
`complexUnitsMulActionOnePoint`. -/
theorem cInftyComplexEquiv_omegaSmul (l : p1AlgGeneric.{0} ⟶ emOverF12 ℂ) (q : CInftyPoints ℂ) :
    cInftyComplexEquiv (omegaSmulCInftyPointsComplex l q) =
      (omegaSpatialComplexEquiv l) • cInftyComplexEquiv q := by
  have hchar : ringChar ℂ ≠ 2 := by rw [ringChar.eq_zero]; decide
  dsimp only [omegaSmulCInftyPointsComplex, omegaSmulCInftyPoints]
  rw [cInftyComplexEquiv_def, omegaSpatialComplexEquiv_def, cInftySheet1Section_apply,
    omega_smul_def, ← (xF12PointsEquivSumOnePoint hchar Complex.I Complex.I_sq).symm_apply_apply
      (omegaSmulXF12Points l _), omegaSmulXF12Points_eq_sumOnePoint hchar Complex.I Complex.I_sq,
    Equiv.apply_symm_apply, Sum.map_inl, cInftyPointsEquivOnePoint_mk_inl]; rfl

@[simp, grind =] theorem omegaSmulCInftyPoints_complex_one (q : CInftyPoints ℂ) :
    omegaSmulCInftyPointsComplex 1 q = q :=
  cInftyComplexEquiv.injective (by rw [cInftyComplexEquiv_omegaSmul, map_one, one_smul])

/-- Multiplicativity of `omegaSmulCInftyPointsComplex`. -/
theorem omegaSmulCInftyPoints_complex_mul (l₁ l₂ : p1AlgGeneric.{0} ⟶ emOverF12 ℂ)
    (q : CInftyPoints ℂ) :
    omegaSmulCInftyPointsComplex (l₁ * l₂) q =
      omegaSmulCInftyPointsComplex l₁ (omegaSmulCInftyPointsComplex l₂ q) :=
  cInftyComplexEquiv.injective (by
    rw [cInftyComplexEquiv_omegaSmul, cInftyComplexEquiv_omegaSmul,
      cInftyComplexEquiv_omegaSmul, map_mul, mul_smul])

/-- Simpson's twisted $\mathbb{C}^\times$-equivariance on $\mathscr{C}_\infty(\mathbb{C})$
(`CC.tex:1046-1051`): $c(\lambda \cdot q) = \bar{\lambda}^{-1} \cdot c(q)$. -/
theorem simpson_twisted_equivariance (l : p1AlgGeneric.{0} ⟶ emOverF12 ℂ) (q : CInftyPoints ℂ) :
    conjCInftyPoints (omegaSmulCInftyPointsComplex l q) =
      omegaSmulCInftyPointsComplex (conjOmega l)⁻¹ (conjCInftyPoints q) := by
  have hchar : ringChar ℂ ≠ 2 := by rw [ringChar.eq_zero]; decide
  let p := cInftySheet1Section hchar Complex.I Complex.I_sq q
  have hac : alphaXF12Points (conjXF12Points p) =
      cInftySheet1Section hchar Complex.I Complex.I_sq (conjCInftyPoints q) := by
    apply xF12ComplexEquiv.injective
    rw [xF12ComplexEquiv_def, alphaXF12Points_eq_weyl_of hchar Complex.I Complex.I_sq,
      ← xF12ComplexEquiv_def, xF12ComplexEquiv_conjXF12Points, xF12ComplexEquiv_def,
      xF12PointsEquivSumOnePoint_cInftySheet1Section,
      xF12PointsEquivSumOnePoint_cInftySheet1Section, ← cInftyComplexEquiv_def,
      cInftyComplexEquiv_conjCInftyPoints]
    simp only [Sum.map_inl, Sum.swap_inl, Sum.elim_inr, weylOnePoint_complex_eq,
      twistorRealInvolution_eq_weyl_conj]
  rw [show omegaSmulCInftyPointsComplex l q = cInftyPointsMk (l • p) from rfl,
    conjCInftyPoints_mk, conjXF12Points_omegaSmul, ← cInftyPointsMk_alpha,
    alphaXF12Points_omegaSmul, hac]; rfl

end Papers.arxiv_2609_00299

end
