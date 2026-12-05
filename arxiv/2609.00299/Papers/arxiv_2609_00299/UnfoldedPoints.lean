module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alain Connes and Caterina Consani, "The Absolute Twistor Line and the Geometry of
\overline{\mathrm{Spec}\,\mathbf{Z}}", arXiv:2609.00299 (2026-08-31),
https://arxiv.org/abs/2609.00299. Original paper copyright (c) 2026 Alain Connes and Caterina
Consani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2609_00299.UnfoldedLine
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Field-Valued Points of the Unfolded Line $\mathcal{X}$

This module formalizes Proposition  of Alain Connes and Caterina Consani,
*The Absolute Twistor Line and the Geometry of $\overline{\mathrm{Spec}\,\mathbf{Z}}$*,
constructing the glued set of $K$-valued points $\mathcal{X}(K)$ of the Bombelli-enriched
projective line $\mathcal{X} = (\mathbb{P}^1_{\mathbf{F}_{1^2}}, \mathcal{O})$ and establishing
its complete arithmetic trichotomy governed by the solvability of $x^2 = -1$ over any field $K$:
1. $\mathcal{X}(K) = \varnothing$ when $K$ has no square root of $-1$ (e.g. $K = \mathbb{R}$);
2. $\mathcal{X}(K) \cong \mathbb{P}^1(K) \sqcup \mathbb{P}^1(K)$ when $\mathrm{char}(K) \neq 2$
   and $\pm i_K \in K$ with $i_K^2 = -1$ (e.g. $K = \mathbb{C}$);
3. $\mathcal{X}(K) \cong \mathbb{P}^1(K)$ when $\mathrm{char}(K) = 2$ (e.g. $K = \mathbf{F}_2$).

## Main declarations

- `Papers.arxiv_2609_00299.xPlusPointsEquiv`, `Papers.arxiv_2609_00299.xMinusPointsEquiv`,
  `Papers.arxiv_2609_00299.xGenericPointsEquiv`: chart descriptions of $\Omega_+(K)$,
  $\Omega_-(K)$, and $\Omega(K)$ for $\mathcal{X}$.
- `Papers.arxiv_2609_00299.XF12Points`, `Papers.arxiv_2609_00299.xF12PointsInl`,
  `Papers.arxiv_2609_00299.xF12PointsInr`, `Papers.arxiv_2609_00299.xAffinePointsFunctor`,
  `Papers.arxiv_2609_00299.xF12PointsCocone`,
  `Papers.arxiv_2609_00299.isColimit_xF12PointsCocone`,
  `Papers.arxiv_2609_00299.xF12PointsEquivColimit`: glued set $\mathcal{X}(K)$ of $K$-valued
  points, realized as the categorical colimit
  $\varinjlim_{U \text{ affine}} \mathrm{Hom}_{\mathbf{F}_{1^2}}(\mathcal{O}(U), HK)$.
- `Papers.arxiv_2609_00299.isEmpty_xF12Points_of_no_sqrt_neg_one`,
  `Papers.arxiv_2609_00299.isEmpty_xF12Points_real`: emptiness when $\sqrt{-1} \notin K$.
- `Papers.arxiv_2609_00299.xF12PointsEquivSumOnePoint`,
  `Papers.arxiv_2609_00299.xF12PointsEquivSumProjLine`,
  `Papers.arxiv_2609_00299.xF12PointsComplexEquiv`: canonical doubled projective line
  $\mathbb{P}^1(K) \sqcup \mathbb{P}^1(K)$ when $\mathrm{char}(K) \neq 2$ and $i_K^2 = -1$.
- `Papers.arxiv_2609_00299.xF12PointsEquivOnePoint_of_charTwo`,
  `Papers.arxiv_2609_00299.xF12PointsEquivProjLine_of_charTwo`,
  `Papers.arxiv_2609_00299.xF12PointsZModTwoEquiv`: single projective line $\mathbb{P}^1(K)$
  when $\mathrm{char}(K) = 2$.

## Source correspondence

Citing `CC.tex` (`arXiv:2609.00299`, Section 3):
- : `Papers.arxiv_2609_00299.XF12Points`,
  `Papers.arxiv_2609_00299.xAffinePointsFunctor`,
  `Papers.arxiv_2609_00299.xF12PointsCocone`,
  `Papers.arxiv_2609_00299.isColimit_xF12PointsCocone`,
  `Papers.arxiv_2609_00299.xF12PointsEquivColimit`,
  `Papers.arxiv_2609_00299.isEmpty_xF12Points_of_no_sqrt_neg_one`,
  `Papers.arxiv_2609_00299.isEmpty_xF12Points_real`,
  `Papers.arxiv_2609_00299.xF12PointsEquivSumOnePoint`,
  `Papers.arxiv_2609_00299.xF12PointsEquivSumProjLine`,
  `Papers.arxiv_2609_00299.xF12PointsComplexEquiv`,
  `Papers.arxiv_2609_00299.xF12PointsEquivOnePoint_of_charTwo`,
  `Papers.arxiv_2609_00299.xF12PointsEquivProjLine_of_charTwo`,
  `Papers.arxiv_2609_00299.xF12PointsZModTwoEquiv`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_00299

open CategoryTheory SegalGammaSet
open scoped OnePoint

universe u

/-! ### 1. Affine chart evaluations and glued $K$-points $\mathcal{X}(K)$ -/

/-- Affine $K$-points of $\Omega_+ \subset \mathcal{X}$ are canonically identified with
$K \times \{j \in K \mid j^2 = -1\}$. -/
def xPlusPointsEquiv (K : Type u) [Field K] :
    (xAlgPlus.{u} ⟶ emOverF12 K) ≃ K × {j : K // j ^ 2 = -1} :=
  (bombelliEmHomEquiv ZGe0Mon.{u} K).trans (Equiv.prodCongr (zGe0HomEquiv K) (Equiv.refl _))

/-- Affine $K$-points of $\Omega_- \subset \mathcal{X}$ are canonically identified with
$K \times \{j \in K \mid j^2 = -1\}$. -/
def xMinusPointsEquiv (K : Type u) [Field K] :
    (xAlgMinus.{u} ⟶ emOverF12 K) ≃ K × {j : K // j ^ 2 = -1} :=
  (bombelliEmHomEquiv ZLe0Mon.{u} K).trans (Equiv.prodCongr (zGe0HomEquiv K) (Equiv.refl _))

/-- Affine $K$-points of the generic overlap $\Omega \subset \mathcal{X}$ are canonically
identified with $K^\times \times \{j \in K \mid j^2 = -1\}$. -/
def xGenericPointsEquiv (K : Type u) [Field K] :
    (xAlgGeneric.{u} ⟶ emOverF12 K) ≃ Kˣ × {j : K // j ^ 2 = -1} :=
  (bombelliEmHomEquiv ZIntMon.{u} K).trans (Equiv.prodCongr (zIntHomEquiv K) (Equiv.refl _))

@[simp, grind =] theorem xPlusPointsEquiv_apply_fst (K : Type u) [Field K]
    (φ : xAlgPlus.{u} ⟶ emOverF12 K) :
    (xPlusPointsEquiv K φ).1 = (bombelliEmHomEquiv ZGe0Mon.{u} K φ).1 coordTPlus := by
  change zGe0HomEquiv K (bombelliEmHomEquiv ZGe0Mon.{u} K φ).1 = _
  exact zGe0HomEquiv_apply _

@[simp, grind =] theorem xPlusPointsEquiv_apply_snd (K : Type u) [Field K]
    (φ : xAlgPlus.{u} ⟶ emOverF12 K) :
    (xPlusPointsEquiv K φ).2 = (bombelliEmHomEquiv ZGe0Mon.{u} K φ).2 := by
  unfold xPlusPointsEquiv
  rfl

@[simp, grind =] theorem xMinusPointsEquiv_apply_fst (K : Type u) [Field K]
    (φ : xAlgMinus.{u} ⟶ emOverF12 K) :
    (xMinusPointsEquiv K φ).1 = (bombelliEmHomEquiv ZLe0Mon.{u} K φ).1 coordTMinus := by
  change zGe0HomEquiv K (bombelliEmHomEquiv ZLe0Mon.{u} K φ).1 = _
  exact zGe0HomEquiv_apply _

@[simp, grind =] theorem xMinusPointsEquiv_apply_snd (K : Type u) [Field K]
    (φ : xAlgMinus.{u} ⟶ emOverF12 K) :
    (xMinusPointsEquiv K φ).2 = (bombelliEmHomEquiv ZLe0Mon.{u} K φ).2 := by
  unfold xMinusPointsEquiv
  rfl

@[simp, grind =] theorem xGenericPointsEquiv_apply_fst_val (K : Type u) [Field K]
    (ψ : xAlgGeneric.{u} ⟶ emOverF12 K) :
    ((xGenericPointsEquiv K ψ).1.val : K) =
      (bombelliEmHomEquiv ZIntMon.{u} K ψ).1 coordTGen := by
  change ((zIntHomEquiv K (bombelliEmHomEquiv ZIntMon.{u} K ψ).1).val : K) = _
  exact zIntHomEquiv_apply_val _

@[grind =] theorem xGenericPointsEquiv_apply_fst_inv_val (K : Type u) [Field K]
    (ψ : xAlgGeneric.{u} ⟶ emOverF12 K) :
    (((xGenericPointsEquiv K ψ).1⁻¹ : Kˣ) : K) =
      (bombelliEmHomEquiv ZIntMon.{u} K ψ).1 coordTGen⁻¹ := by
  change (((zIntHomEquiv K (bombelliEmHomEquiv ZIntMon.{u} K ψ).1)⁻¹ : Kˣ) : K) = _
  exact zIntHomEquiv_apply_inv_val _

@[simp, grind =] theorem xGenericPointsEquiv_apply_snd (K : Type u) [Field K]
    (ψ : xAlgGeneric.{u} ⟶ emOverF12 K) :
    (xGenericPointsEquiv K ψ).2 = (bombelliEmHomEquiv ZIntMon.{u} K ψ).2 := by
  unfold xGenericPointsEquiv
  rfl

/-- Restriction along $\rho_+ : \mathcal{O}(\Omega_+) \to \mathcal{O}(\Omega)$ sends
$(t, j) \in K^\times \times \{j^2 = -1\}$ to $(t, j) \in K \times \{j^2 = -1\}$. -/
@[simp, grind =] theorem xPlusPointsEquiv_comp_rhoPlus (K : Type u) [Field K]
    (ψ : xAlgGeneric.{u} ⟶ emOverF12 K) :
    xPlusPointsEquiv K (xRhoPlus.{u} ≫ ψ) =
      ((xGenericPointsEquiv K ψ).1.val, (xGenericPointsEquiv K ψ).2) := by
  apply Prod.ext
  · rw [xPlusPointsEquiv_apply_fst, xGenericPointsEquiv_apply_fst_val,
      bombelliEmHomEquiv_apply_fst, bombelliEmHomEquiv_apply_fst, xRhoPlus_def,
      bombelliHomEquiv_comp_bombelliMap_false, MonoidWithZeroHom.comp_apply, zGe0ToZ_coordTPlus]
  · apply Subtype.ext
    rw [xPlusPointsEquiv_apply_snd, xGenericPointsEquiv_apply_snd,
      bombelliEmHomEquiv_apply_snd, bombelliEmHomEquiv_apply_snd, xRhoPlus_def,
      bombelliHomEquiv_comp_bombelliMap_false]

/-- Restriction along $\rho_- : \mathcal{O}(\Omega_-) \to \mathcal{O}(\Omega)$ sends
$(t, j) \in K^\times \times \{j^2 = -1\}$ to $(t^{-1}, -j) \in K \times \{j^2 = -1\}$. -/
@[simp, grind =] theorem xMinusPointsEquiv_comp_rhoMinus (K : Type u) [Field K]
    (ψ : xAlgGeneric.{u} ⟶ emOverF12 K) :
    xMinusPointsEquiv K (xRhoMinus.{u} ≫ ψ) =
      ((((xGenericPointsEquiv K ψ).1⁻¹ : Kˣ) : K),
        ⟨-(xGenericPointsEquiv K ψ).2.1, by
          rw [neg_sq]; exact (xGenericPointsEquiv K ψ).2.2⟩) := by
  apply Prod.ext
  · rw [xMinusPointsEquiv_apply_fst, xGenericPointsEquiv_apply_fst_inv_val,
      bombelliEmHomEquiv_apply_fst, bombelliEmHomEquiv_apply_fst, xRhoMinus_def,
      bombelliHomEquiv_comp_bombelliMap_true, MonoidWithZeroHom.comp_apply, zLe0ToZ_coordTMinus]
  · apply Subtype.ext
    dsimp only
    rw [xMinusPointsEquiv_apply_snd, xGenericPointsEquiv_apply_snd,
      bombelliEmHomEquiv_apply_snd, bombelliEmHomEquiv_apply_snd, xRhoMinus_def,
      bombelliHomEquiv_comp_bombelliMap_true]
    let a : (emSAlgebra K).Obj1 := f12AlgEps (emOverF12 K)
    let b : (emSAlgebra K).Obj1 := (bombelliHomEquiv ZIntMon.{u} (emOverF12 K) ψ).2.1
    have hmul : emObj1Equiv K (a * b) = emObj1Equiv K a * emObj1Equiv K b :=
      (emObj1Equiv K).map_mul a b
    have heps : emObj1Equiv K a = -1 := f12AlgEps_emOverF12 K
    change emObj1Equiv K (a * b) = -emObj1Equiv K b
    rw [hmul, heps, neg_one_mul]

/-- Gluing relation on `(xAlgPlus ⟶ emOverF12 K) ⊕ (xAlgMinus ⟶ emOverF12 K)` identifying
the restrictions of every generic point `ψ : xAlgGeneric ⟶ emOverF12 K`. -/
inductive XF12PointsRel (K : Type u) [Field K] :
    ((xAlgPlus.{u} ⟶ emOverF12 K) ⊕ (xAlgMinus.{u} ⟶ emOverF12 K)) →
    ((xAlgPlus.{u} ⟶ emOverF12 K) ⊕ (xAlgMinus.{u} ⟶ emOverF12 K)) → Prop
  /-- Glue the positive and negative restrictions of a generic $K$-point of $\mathcal{X}$. -/
  | glue (ψ : xAlgGeneric.{u} ⟶ emOverF12 K) :
      XF12PointsRel K (Sum.inl (xRhoPlus.{u} ≫ ψ)) (Sum.inr (xRhoMinus.{u} ≫ ψ))

/-- The set of $K$-valued points $\mathcal{X}(K)$, constructed as the gluing colimit of
$\mathrm{Hom}_{\mathbf{F}_{1^2}}(\mathcal{O}(U), HK)$ over the affine cover
$\{\Omega_+, \Omega_-, \Omega\}$. -/
def XF12Points (K : Type u) [Field K] : Type u :=
  Quot (XF12PointsRel K)

/-- Canonical inclusion of the positive affine chart $\Omega_+(K) \to \mathcal{X}(K)$. -/
def xF12PointsInl {K : Type u} [Field K] (φ : xAlgPlus.{u} ⟶ emOverF12 K) :
    XF12Points K :=
  Quot.mk (XF12PointsRel K) (Sum.inl φ)

/-- Canonical inclusion of the negative affine chart $\Omega_-(K) \to \mathcal{X}(K)$. -/
def xF12PointsInr {K : Type u} [Field K] (φ : xAlgMinus.{u} ⟶ emOverF12 K) :
    XF12Points K :=
  Quot.mk (XF12PointsRel K) (Sum.inr φ)

/-- Gluing identity in `XF12Points K` for any generic point `ψ`. -/
theorem xF12PointsInl_rhoPlus_eq_inr_rhoMinus {K : Type u} [Field K]
    (ψ : xAlgGeneric.{u} ⟶ emOverF12 K) :
    xF12PointsInl (xRhoPlus.{u} ≫ ψ) = xF12PointsInr (xRhoMinus.{u} ≫ ψ) :=
  Quot.sound (XF12PointsRel.glue ψ)

/-- Universal quotient lift out of `XF12Points K` defined on the affine cover
$\Omega_+(K) \sqcup \Omega_-(K)$ glued along $\Omega(K)$. -/
def xF12PointsLift {K : Type u} [Field K] {α : Sort*}
    (fInl : (xAlgPlus.{u} ⟶ emOverF12 K) → α)
    (fInr : (xAlgMinus.{u} ⟶ emOverF12 K) → α)
    (hglue : ∀ ψ : xAlgGeneric.{u} ⟶ emOverF12 K,
      fInl (xRhoPlus.{u} ≫ ψ) = fInr (xRhoMinus.{u} ≫ ψ)) :
    XF12Points K → α :=
  Quot.lift (Sum.elim fInl fInr) fun _ _ hab ↦ by
    cases hab with
    | glue ψ => exact hglue ψ

@[simp, grind =] theorem xF12PointsLift_inl {K : Type u} [Field K] {α : Sort*}
    (fInl : (xAlgPlus.{u} ⟶ emOverF12 K) → α) (fInr : (xAlgMinus.{u} ⟶ emOverF12 K) → α)
    (hglue : ∀ ψ : xAlgGeneric.{u} ⟶ emOverF12 K,
      fInl (xRhoPlus.{u} ≫ ψ) = fInr (xRhoMinus.{u} ≫ ψ))
    (φ : xAlgPlus.{u} ⟶ emOverF12 K) :
    xF12PointsLift fInl fInr hglue (xF12PointsInl φ) = fInl φ := by rfl

@[simp, grind =] theorem xF12PointsLift_inr {K : Type u} [Field K] {α : Sort*}
    (fInl : (xAlgPlus.{u} ⟶ emOverF12 K) → α) (fInr : (xAlgMinus.{u} ⟶ emOverF12 K) → α)
    (hglue : ∀ ψ : xAlgGeneric.{u} ⟶ emOverF12 K,
      fInl (xRhoPlus.{u} ≫ ψ) = fInr (xRhoMinus.{u} ≫ ψ))
    (φ : xAlgMinus.{u} ⟶ emOverF12 K) :
    xF12PointsLift fInl fInr hglue (xF12PointsInr φ) = fInr φ := by rfl

/-- Induction principle on `XF12Points K` along the chart maps `xF12PointsInl` and
`xF12PointsInr`. -/
@[elab_as_elim] theorem xF12Points_ind {K : Type u} [Field K] {P : XF12Points K → Prop}
    (hInl : ∀ φ : xAlgPlus.{u} ⟶ emOverF12 K, P (xF12PointsInl φ))
    (hInr : ∀ φ : xAlgMinus.{u} ⟶ emOverF12 K, P (xF12PointsInr φ))
    (p : XF12Points K) : P p :=
  Quot.inductionOn p fun s ↦ by
    cases s with
    | inl φ => exact hInl φ
    | inr φ => exact hInr φ

/-! ### 2. Case 1: Fields with no square root of $-1$ -/

/-- Proposition `prop:points_X_K` (Part 1): if $K$ contains no square root of $-1$, then
$\mathcal{X}(K) = \varnothing$. -/
theorem isEmpty_xF12Points_of_no_sqrt_neg_one {K : Type u} [Field K]
    (h : ¬ ∃ j : K, j ^ 2 = -1) : IsEmpty (XF12Points K) :=
  ⟨fun q ↦ Quot.inductionOn q fun s ↦ by
    cases s with
    | inl φ => exact h ⟨(xPlusPointsEquiv K φ).2.1, (xPlusPointsEquiv K φ).2.2⟩
    | inr φ => exact h ⟨(xMinusPointsEquiv K φ).2.1, (xMinusPointsEquiv K φ).2.2⟩⟩

/-- Concrete instance of Proposition `prop:points_X_K` (Part 1): $\mathcal{X}(\mathbb{R}) =
\varnothing$. -/
theorem isEmpty_xF12Points_real : IsEmpty (XF12Points ℝ) :=
  isEmpty_xF12Points_of_no_sqrt_neg_one fun ⟨j, hj⟩ ↦ by
    have h0 : (0 : ℝ) ≤ j ^ 2 := sq_nonneg j
    linarith

/-! ### 3. Case 2: Fields with $\mathrm{char}(K) \neq 2$ and $\sqrt{-1} \in K$ -/

private lemma neg_ne_self_of_ringChar_ne_two {K : Type u} [Field K]
    (hchar : ringChar K ≠ 2) {x : K} (hx : x ≠ 0) : -x ≠ x := by
  intro heq
  have h2x : (2 : K) * x = 0 := by
    calc (2 : K) * x = x + x := two_mul x
      _ = -x + x := by rw [heq]
      _ = 0 := neg_add_cancel x
  have h2 : (2 : K) = 0 := (mul_eq_zero.mp h2x).resolve_right hx
  have hdvd : ringChar K ∣ 2 := ringChar.dvd (by exact_mod_cast h2)
  have hne1 : ringChar K ≠ 1 := CharP.ringChar_ne_one
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
  · exact hne1 h1
  · exact hchar h2'

private lemma eq_or_eq_neg_of_sq_eq {K : Type u} [Field K] {a b : K} (h : a ^ 2 = b ^ 2) :
    a = b ∨ a = -b := by
  have h0 : (a - b) * (a + b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h0 with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

private lemma sqrt_neg_one_ne_zero {K : Type u} [Field K] {iK : K} (hiK : iK ^ 2 = -1) :
    iK ≠ 0 := by
  intro h0
  rw [h0, zero_pow two_ne_zero] at hiK
  exact neg_ne_zero.mpr one_ne_zero hiK.symm

private def xF12PointsChartToSumOnePoint {K : Type u} [Field K] (iK : K) :
    ((xAlgPlus.{u} ⟶ emOverF12 K) ⊕ (xAlgMinus.{u} ⟶ emOverF12 K)) →
      OnePoint K ⊕ OnePoint K
  | Sum.inl φ => by
    classical
    let p := xPlusPointsEquiv K φ
    exact if p.2.1 = iK then Sum.inl (p.1 : OnePoint K) else Sum.inr (p.1 : OnePoint K)
  | Sum.inr φ => by
    classical
    let p := xMinusPointsEquiv K φ
    let q : OnePoint K := if p.1 = 0 then ∞ else (p.1⁻¹ : K)
    exact if p.2.1 = -iK then Sum.inl q else Sum.inr q

/-- Proposition `prop:points_X_K` (Part 2, one-point model): if $\mathrm{char}(K) \neq 2$ and
$i_K \in K$ satisfies $i_K^2 = -1$, then $\mathcal{X}(K) \cong \mathbb{P}^1(K) \sqcup
\mathbb{P}^1(K)$, where the first copy glues $K \times \{i_K\}_+$ with $K \times \{-i_K\}_-$ and
the second glues $K \times \{-i_K\}_+$ with $K \times \{i_K\}_-$. -/
def xF12PointsEquivSumOnePoint {K : Type u} [Field K] (hchar : ringChar K ≠ 2)
    (iK : K) (hiK : iK ^ 2 = -1) :
    XF12Points K ≃ OnePoint K ⊕ OnePoint K := by
  have hiK_ne_zero : iK ≠ 0 := sqrt_neg_one_ne_zero hiK
  have hneg_ne : -iK ≠ iK := neg_ne_self_of_ringChar_ne_two hchar hiK_ne_zero
  have hneg_sq : (-iK) ^ 2 = -1 := by simp [hiK]
  have hj_cases : ∀ j : {x : K // x ^ 2 = -1}, j.1 = iK ∨ j.1 = -iK := fun j ↦
    eq_or_eq_neg_of_sq_eq (j.2.trans hiK.symm)
  exact
    { toFun := Quot.lift (xF12PointsChartToSumOnePoint iK) (fun a b hab ↦ by
        classical
        cases hab with
        | glue ψ =>
          dsimp only [xF12PointsChartToSumOnePoint]
          rw [xPlusPointsEquiv_comp_rhoPlus, xMinusPointsEquiv_comp_rhoMinus]
          have hne0 : (((xGenericPointsEquiv K ψ).1⁻¹ : Kˣ) : K) ≠ 0 := Units.ne_zero _
          have hinv : (((((xGenericPointsEquiv K ψ).1⁻¹ : Kˣ) : K))⁻¹ : K) =
              ((xGenericPointsEquiv K ψ).1 : K) := by
            rw [Units.val_inv_eq_inv_val, inv_inv]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), hinv]
          rcases hj_cases (xGenericPointsEquiv K ψ).2 with hj | hj
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
              ite_eq_left_iff.mpr (fun h ↦ absurd (congrArg Neg.neg hj) h)]
          · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hneg_ne (hj.symm.trans h))),
              ite_eq_right_iff.mpr (fun h ↦ by
                change -(xGenericPointsEquiv K ψ).2.1 = -iK at h
                rw [hj, neg_neg] at h
                exact False.elim (hneg_ne.symm h))])
      invFun := fun z ↦ match z with
        | Sum.inl (t : K) => xF12PointsInl ((xPlusPointsEquiv K).symm (t, ⟨iK, hiK⟩))
        | Sum.inl (∞ : OnePoint K) =>
          xF12PointsInr ((xMinusPointsEquiv K).symm (0, ⟨-iK, hneg_sq⟩))
        | Sum.inr (t : K) => xF12PointsInl ((xPlusPointsEquiv K).symm (t, ⟨-iK, hneg_sq⟩))
        | Sum.inr (∞ : OnePoint K) => xF12PointsInr ((xMinusPointsEquiv K).symm (0, ⟨iK, hiK⟩))
      left_inv := fun q ↦ by
        classical
        refine Quot.inductionOn q fun s ↦ ?_
        cases s with
        | inl φ =>
          dsimp only [xF12PointsChartToSumOnePoint]
          rcases hj_cases (xPlusPointsEquiv K φ).2 with hj | hj
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
            have hp : ((xPlusPointsEquiv K φ).1, (⟨iK, hiK⟩ : {x : K // x ^ 2 = -1})) =
                xPlusPointsEquiv K φ := Prod.ext rfl (Subtype.ext hj.symm)
            change xF12PointsInl ((xPlusPointsEquiv K).symm _) = xF12PointsInl φ
            rw [hp, Equiv.symm_apply_apply]
          · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hneg_ne (hj.symm.trans h)))]
            have hp : ((xPlusPointsEquiv K φ).1, (⟨-iK, hneg_sq⟩ : {x : K // x ^ 2 = -1})) =
                xPlusPointsEquiv K φ := Prod.ext rfl (Subtype.ext hj.symm)
            change xF12PointsInl ((xPlusPointsEquiv K).symm _) = xF12PointsInl φ
            rw [hp, Equiv.symm_apply_apply]
        | inr φ =>
          dsimp only [xF12PointsChartToSumOnePoint]
          rcases hj_cases (xMinusPointsEquiv K φ).2 with hj | hj
          · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hneg_ne.symm (hj.symm.trans h)))]
            by_cases h0 : (xMinusPointsEquiv K φ).1 = 0
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
              have hp : ((0 : K), (⟨iK, hiK⟩ : {x : K // x ^ 2 = -1})) =
                  xMinusPointsEquiv K φ := Prod.ext h0.symm (Subtype.ext hj.symm)
              change xF12PointsInr ((xMinusPointsEquiv K).symm _) = xF12PointsInr φ
              rw [hp, Equiv.symm_apply_apply]
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
              let u : Kˣ := Units.mk0 (xMinusPointsEquiv K φ).1⁻¹ (inv_ne_zero h0)
              let ψ : xAlgGeneric.{u} ⟶ emOverF12 K :=
                (xGenericPointsEquiv K).symm (u, ⟨-iK, hneg_sq⟩)
              have h1 : xRhoPlus.{u} ≫ ψ =
                  (xPlusPointsEquiv K).symm ((xMinusPointsEquiv K φ).1⁻¹, ⟨-iK, hneg_sq⟩) := by
                apply (xPlusPointsEquiv K).injective
                rw [xPlusPointsEquiv_comp_rhoPlus, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
                rfl
              have h2 : xRhoMinus.{u} ≫ ψ = φ := by
                apply (xMinusPointsEquiv K).injective
                rw [xMinusPointsEquiv_comp_rhoMinus]
                apply Prod.ext
                · dsimp only [ψ]
                  rw [Equiv.apply_symm_apply]
                  simp [u]
                · apply Subtype.ext
                  dsimp only [ψ]
                  rw [Equiv.apply_symm_apply]
                  change -(-iK) = (xMinusPointsEquiv K φ).2.1
                  rw [neg_neg, hj]
              calc xF12PointsInl ((xPlusPointsEquiv K).symm
                      ((xMinusPointsEquiv K φ).1⁻¹, ⟨-iK, hneg_sq⟩))
                  = xF12PointsInl (xRhoPlus.{u} ≫ ψ) := by rw [h1]
                _ = xF12PointsInr (xRhoMinus.{u} ≫ ψ) := xF12PointsInl_rhoPlus_eq_inr_rhoMinus ψ
                _ = xF12PointsInr φ := by rw [h2]
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
            by_cases h0 : (xMinusPointsEquiv K φ).1 = 0
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
              have hp : ((0 : K), (⟨-iK, hneg_sq⟩ : {x : K // x ^ 2 = -1})) =
                  xMinusPointsEquiv K φ := Prod.ext h0.symm (Subtype.ext hj.symm)
              change xF12PointsInr ((xMinusPointsEquiv K).symm _) = xF12PointsInr φ
              rw [hp, Equiv.symm_apply_apply]
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
              let u : Kˣ := Units.mk0 (xMinusPointsEquiv K φ).1⁻¹ (inv_ne_zero h0)
              let ψ : xAlgGeneric.{u} ⟶ emOverF12 K :=
                (xGenericPointsEquiv K).symm (u, ⟨iK, hiK⟩)
              have h1 : xRhoPlus.{u} ≫ ψ =
                  (xPlusPointsEquiv K).symm ((xMinusPointsEquiv K φ).1⁻¹, ⟨iK, hiK⟩) := by
                apply (xPlusPointsEquiv K).injective
                rw [xPlusPointsEquiv_comp_rhoPlus, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
                rfl
              have h2 : xRhoMinus.{u} ≫ ψ = φ := by
                apply (xMinusPointsEquiv K).injective
                rw [xMinusPointsEquiv_comp_rhoMinus]
                apply Prod.ext
                · dsimp only [ψ]
                  rw [Equiv.apply_symm_apply]
                  simp [u]
                · apply Subtype.ext
                  dsimp only [ψ]
                  rw [Equiv.apply_symm_apply]
                  change -iK = (xMinusPointsEquiv K φ).2.1
                  exact hj.symm
              calc xF12PointsInl ((xPlusPointsEquiv K).symm
                      ((xMinusPointsEquiv K φ).1⁻¹, ⟨iK, hiK⟩))
                  = xF12PointsInl (xRhoPlus.{u} ≫ ψ) := by rw [h1]
                _ = xF12PointsInr (xRhoMinus.{u} ≫ ψ) := xF12PointsInl_rhoPlus_eq_inr_rhoMinus ψ
                _ = xF12PointsInr φ := by rw [h2]
      right_inv := fun z ↦ by
        classical
        rcases z with p | p
        · induction p using OnePoint.rec with
          | infty =>
            change xF12PointsChartToSumOnePoint iK
              (Sum.inr ((xMinusPointsEquiv K).symm (0, ⟨-iK, hneg_sq⟩))) =
              Sum.inl (∞ : OnePoint K)
            dsimp only [xF12PointsChartToSumOnePoint]
            rw [Equiv.apply_symm_apply]
            simp
          | coe t =>
            change xF12PointsChartToSumOnePoint iK
              (Sum.inl ((xPlusPointsEquiv K).symm (t, ⟨iK, hiK⟩))) =
              Sum.inl (t : OnePoint K)
            dsimp only [xF12PointsChartToSumOnePoint]
            rw [Equiv.apply_symm_apply]
            simp
        · induction p using OnePoint.rec with
          | infty =>
            change xF12PointsChartToSumOnePoint iK
              (Sum.inr ((xMinusPointsEquiv K).symm (0, ⟨iK, hiK⟩))) =
              Sum.inr (∞ : OnePoint K)
            dsimp only [xF12PointsChartToSumOnePoint]
            rw [Equiv.apply_symm_apply]
            simp [hneg_ne.symm]
          | coe t =>
            change xF12PointsChartToSumOnePoint iK
              (Sum.inl ((xPlusPointsEquiv K).symm (t, ⟨-iK, hneg_sq⟩))) =
              Sum.inr (t : OnePoint K)
            dsimp only [xF12PointsChartToSumOnePoint]
            rw [Equiv.apply_symm_apply]
            simp [hneg_ne] }

/-- Proposition `prop:points_X_K` (Part 2, projective line model): if $\mathrm{char}(K) \neq 2$
and $i_K^2 = -1$, then $\mathcal{X}(K) \cong \mathbb{P}^1(K) \sqcup \mathbb{P}^1(K)$. -/
def xF12PointsEquivSumProjLine {K : Type u} [Field K] (hchar : ringChar K ≠ 2)
    (iK : K) (hiK : iK ^ 2 = -1) :
    XF12Points K ≃ Projectivization K (Fin 2 → K) ⊕ Projectivization K (Fin 2 → K) :=
  let _ : DecidableEq K := Classical.decEq K
  (xF12PointsEquivSumOnePoint hchar iK hiK).trans
    (Equiv.sumCongr (OnePoint.equivProjectivization K) (OnePoint.equivProjectivization K))

/-- Evaluation of `xF12PointsEquivSumOnePoint` on the positive chart when $j_+ = i_K$. -/
@[grind =] theorem xF12PointsEquivSumOnePoint_inl_pos {K : Type u} [Field K]
    (hchar : ringChar K ≠ 2) (iK : K) (hiK : iK ^ 2 = -1)
    (φ : xAlgPlus.{u} ⟶ emOverF12 K) (hj : (xPlusPointsEquiv K φ).2.1 = iK) :
    xF12PointsEquivSumOnePoint hchar iK hiK (xF12PointsInl φ) =
      Sum.inl ((xPlusPointsEquiv K φ).1 : OnePoint K) := by
  classical
  change xF12PointsChartToSumOnePoint iK (Sum.inl φ) = _
  dsimp only [xF12PointsChartToSumOnePoint]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hj h

/-- Evaluation of `xF12PointsEquivSumOnePoint` on the positive chart when $j_+ = -i_K$. -/
@[grind =] theorem xF12PointsEquivSumOnePoint_inl_neg {K : Type u} [Field K]
    (hchar : ringChar K ≠ 2) (iK : K) (hiK : iK ^ 2 = -1)
    (φ : xAlgPlus.{u} ⟶ emOverF12 K) (hj : (xPlusPointsEquiv K φ).2.1 = -iK) :
    xF12PointsEquivSumOnePoint hchar iK hiK (xF12PointsInl φ) =
      Sum.inr ((xPlusPointsEquiv K φ).1 : OnePoint K) := by
  classical
  have hne : -iK ≠ iK := neg_ne_self_of_ringChar_ne_two hchar (sqrt_neg_one_ne_zero hiK)
  change xF12PointsChartToSumOnePoint iK (Sum.inl φ) = _
  dsimp only [xF12PointsChartToSumOnePoint]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne (hj.symm.trans h))

/-- Evaluation of `xF12PointsEquivSumOnePoint` on the negative chart when $j_- = -i_K$ and
$s = 0$. -/
@[grind =] theorem xF12PointsEquivSumOnePoint_inr_neg_zero {K : Type u} [Field K]
    (hchar : ringChar K ≠ 2) (iK : K) (hiK : iK ^ 2 = -1)
    (φ : xAlgMinus.{u} ⟶ emOverF12 K) (h0 : (xMinusPointsEquiv K φ).1 = 0)
    (hj : (xMinusPointsEquiv K φ).2.1 = -iK) :
    xF12PointsEquivSumOnePoint hchar iK hiK (xF12PointsInr φ) = Sum.inl (∞ : OnePoint K) := by
  classical
  change xF12PointsChartToSumOnePoint iK (Sum.inr φ) = _
  dsimp only [xF12PointsChartToSumOnePoint]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]

/-- Evaluation of `xF12PointsEquivSumOnePoint` on the negative chart when $j_- = -i_K$ and
$s \neq 0$. -/
@[grind =] theorem xF12PointsEquivSumOnePoint_inr_neg_ne_zero {K : Type u} [Field K]
    (hchar : ringChar K ≠ 2) (iK : K) (hiK : iK ^ 2 = -1)
    (φ : xAlgMinus.{u} ⟶ emOverF12 K) (h0 : (xMinusPointsEquiv K φ).1 ≠ 0)
    (hj : (xMinusPointsEquiv K φ).2.1 = -iK) :
    xF12PointsEquivSumOnePoint hchar iK hiK (xF12PointsInr φ) =
      Sum.inl (((xMinusPointsEquiv K φ).1⁻¹ : K) : OnePoint K) := by
  classical
  change xF12PointsChartToSumOnePoint iK (Sum.inr φ) = _
  dsimp only [xF12PointsChartToSumOnePoint]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]

/-- Evaluation of `xF12PointsEquivSumOnePoint` on the negative chart when $j_- = i_K$ and
$s = 0$. -/
@[grind =] theorem xF12PointsEquivSumOnePoint_inr_pos_zero {K : Type u} [Field K]
    (hchar : ringChar K ≠ 2) (iK : K) (hiK : iK ^ 2 = -1)
    (φ : xAlgMinus.{u} ⟶ emOverF12 K) (h0 : (xMinusPointsEquiv K φ).1 = 0)
    (hj : (xMinusPointsEquiv K φ).2.1 = iK) :
    xF12PointsEquivSumOnePoint hchar iK hiK (xF12PointsInr φ) = Sum.inr (∞ : OnePoint K) := by
  classical
  have hne : -iK ≠ iK := neg_ne_self_of_ringChar_ne_two hchar (sqrt_neg_one_ne_zero hiK)
  change xF12PointsChartToSumOnePoint iK (Sum.inr φ) = _
  dsimp only [xF12PointsChartToSumOnePoint]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hne.symm (hj.symm.trans h)))]

/-- Evaluation of `xF12PointsEquivSumOnePoint` on the negative chart when $j_- = i_K$ and
$s \neq 0$. -/
@[grind =] theorem xF12PointsEquivSumOnePoint_inr_pos_ne_zero {K : Type u} [Field K]
    (hchar : ringChar K ≠ 2) (iK : K) (hiK : iK ^ 2 = -1)
    (φ : xAlgMinus.{u} ⟶ emOverF12 K) (h0 : (xMinusPointsEquiv K φ).1 ≠ 0)
    (hj : (xMinusPointsEquiv K φ).2.1 = iK) :
    xF12PointsEquivSumOnePoint hchar iK hiK (xF12PointsInr φ) =
      Sum.inr (((xMinusPointsEquiv K φ).1⁻¹ : K) : OnePoint K) := by
  classical
  have hne : -iK ≠ iK := neg_ne_self_of_ringChar_ne_two hchar (sqrt_neg_one_ne_zero hiK)
  change xF12PointsChartToSumOnePoint iK (Sum.inr φ) = _
  dsimp only [xF12PointsChartToSumOnePoint]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hne.symm (hj.symm.trans h)))]

@[simp, grind =] theorem xF12PointsEquivSumOnePoint_symm_inl_coe {K : Type u} [Field K]
    (hchar : ringChar K ≠ 2) (iK : K) (hiK : iK ^ 2 = -1) (t : K) :
    (xF12PointsEquivSumOnePoint hchar iK hiK).symm (Sum.inl (t : OnePoint K)) =
      xF12PointsInl ((xPlusPointsEquiv K).symm (t, ⟨iK, hiK⟩)) := by
  unfold xF12PointsEquivSumOnePoint
  rfl

@[simp, grind =] theorem xF12PointsEquivSumOnePoint_symm_inl_infty {K : Type u} [Field K]
    (hchar : ringChar K ≠ 2) (iK : K) (hiK : iK ^ 2 = -1) :
    (xF12PointsEquivSumOnePoint hchar iK hiK).symm (Sum.inl (∞ : OnePoint K)) =
      xF12PointsInr ((xMinusPointsEquiv K).symm (0, ⟨-iK, by simp [hiK]⟩)) := by
  unfold xF12PointsEquivSumOnePoint
  rfl

@[simp, grind =] theorem xF12PointsEquivSumOnePoint_symm_inr_coe {K : Type u} [Field K]
    (hchar : ringChar K ≠ 2) (iK : K) (hiK : iK ^ 2 = -1) (t : K) :
    (xF12PointsEquivSumOnePoint hchar iK hiK).symm (Sum.inr (t : OnePoint K)) =
      xF12PointsInl ((xPlusPointsEquiv K).symm (t, ⟨-iK, by simp [hiK]⟩)) := by
  unfold xF12PointsEquivSumOnePoint
  rfl

@[simp, grind =] theorem xF12PointsEquivSumOnePoint_symm_inr_infty {K : Type u} [Field K]
    (hchar : ringChar K ≠ 2) (iK : K) (hiK : iK ^ 2 = -1) :
    (xF12PointsEquivSumOnePoint hchar iK hiK).symm (Sum.inr (∞ : OnePoint K)) =
      xF12PointsInr ((xMinusPointsEquiv K).symm (0, ⟨iK, hiK⟩)) := by
  unfold xF12PointsEquivSumOnePoint
  rfl

/-- Concrete specialization of Proposition `prop:points_X_K` (Part 2):
$\mathcal{X}(\mathbb{C}) \cong \mathbb{P}^1(\mathbb{C}) \sqcup \mathbb{P}^1(\mathbb{C})$. -/
def xF12PointsComplexEquiv : XF12Points ℂ ≃ OnePoint ℂ ⊕ OnePoint ℂ :=
  xF12PointsEquivSumOnePoint (by rw [ringChar.eq_zero]; decide) Complex.I Complex.I_sq

/-! ### 4. Case 3: Fields of characteristic $2$ -/

private def xF12PointsChartToOnePointCharTwo {K : Type u} [Field K] :
    ((xAlgPlus.{u} ⟶ emOverF12 K) ⊕ (xAlgMinus.{u} ⟶ emOverF12 K)) → OnePoint K
  | Sum.inl φ => ((xPlusPointsEquiv K φ).1 : OnePoint K)
  | Sum.inr φ => by
    classical
    exact if (xMinusPointsEquiv K φ).1 = 0 then ∞ else ((xMinusPointsEquiv K φ).1⁻¹ : K)

/-- Proposition `prop:points_X_K` (Part 3, one-point model): if $\mathrm{char}(K) = 2$, then
$j^2 = -1$ has the unique solution $j = 1$ and $\mathcal{X}(K) \cong \mathbb{P}^1(K)$. -/
def xF12PointsEquivOnePoint_of_charTwo {K : Type u} [Field K] (hchar : ringChar K = 2) :
    XF12Points K ≃ OnePoint K := by
  have h2 : (2 : K) = 0 := by
    have := ringChar.Nat.cast_ringChar (R := K)
    rw [hchar] at this
    exact_mod_cast this
  have hneg1 : (-1 : K) = 1 := by
    have : (1 : K) + 1 = 0 := (two_mul (1 : K)).symm.trans (by rw [mul_one, h2])
    exact neg_eq_iff_add_eq_zero.mpr this
  have hone_sq : (1 : K) ^ 2 = -1 := by rw [one_pow, hneg1]
  have huniq : ∀ j : K, j ^ 2 = -1 → j = 1 := by
    intro j hj
    have hsq : (j - 1) ^ 2 = 0 := by
      calc (j - 1) ^ 2 = j ^ 2 - 2 * j + 1 := by ring
        _ = -1 - 0 * j + 1 := by rw [hj, h2]
        _ = 0 := by ring
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  exact
    { toFun := Quot.lift xF12PointsChartToOnePointCharTwo (fun a b hab ↦ by
        classical
        cases hab with
        | glue ψ =>
          dsimp only [xF12PointsChartToOnePointCharTwo]
          rw [xPlusPointsEquiv_comp_rhoPlus, xMinusPointsEquiv_comp_rhoMinus]
          have hne : (((xGenericPointsEquiv K ψ).1⁻¹ : Kˣ) : K) ≠ 0 := Units.ne_zero _
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
          congr 1
          rw [Units.val_inv_eq_inv_val, inv_inv])
      invFun := fun p ↦ match p with
        | (t : K) => xF12PointsInl ((xPlusPointsEquiv K).symm (t, ⟨1, hone_sq⟩))
        | (∞ : OnePoint K) => xF12PointsInr ((xMinusPointsEquiv K).symm (0, ⟨1, hone_sq⟩))
      left_inv := fun q ↦ by
        classical
        refine Quot.inductionOn q fun s ↦ ?_
        cases s with
        | inl φ =>
          have hj : (xPlusPointsEquiv K φ).2 = ⟨1, hone_sq⟩ :=
            Subtype.ext (huniq _ (xPlusPointsEquiv K φ).2.2)
          have hp : ((xPlusPointsEquiv K φ).1, (⟨1, hone_sq⟩ : {x : K // x ^ 2 = -1})) =
              xPlusPointsEquiv K φ := Prod.ext rfl hj.symm
          change xF12PointsInl ((xPlusPointsEquiv K).symm _) = xF12PointsInl φ
          rw [hp, Equiv.symm_apply_apply]
        | inr φ =>
          dsimp only [xF12PointsChartToOnePointCharTwo]
          have hj : (xMinusPointsEquiv K φ).2 = ⟨1, hone_sq⟩ :=
            Subtype.ext (huniq _ (xMinusPointsEquiv K φ).2.2)
          by_cases h0 : (xMinusPointsEquiv K φ).1 = 0
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
            have hp : ((0 : K), (⟨1, hone_sq⟩ : {x : K // x ^ 2 = -1})) =
                xMinusPointsEquiv K φ := Prod.ext h0.symm hj.symm
            change xF12PointsInr ((xMinusPointsEquiv K).symm _) = xF12PointsInr φ
            rw [hp, Equiv.symm_apply_apply]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
            let u : Kˣ := Units.mk0 (xMinusPointsEquiv K φ).1⁻¹ (inv_ne_zero h0)
            let ψ : xAlgGeneric.{u} ⟶ emOverF12 K :=
              (xGenericPointsEquiv K).symm (u, ⟨1, hone_sq⟩)
            have h1 : xRhoPlus.{u} ≫ ψ =
                (xPlusPointsEquiv K).symm ((xMinusPointsEquiv K φ).1⁻¹, ⟨1, hone_sq⟩) := by
              apply (xPlusPointsEquiv K).injective
              rw [xPlusPointsEquiv_comp_rhoPlus, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
              rfl
            have h2 : xRhoMinus.{u} ≫ ψ = φ := by
              apply (xMinusPointsEquiv K).injective
              rw [xMinusPointsEquiv_comp_rhoMinus]
              apply Prod.ext
              · dsimp only [ψ]
                rw [Equiv.apply_symm_apply]
                simp [u]
              · apply Subtype.ext
                dsimp only [ψ]
                rw [Equiv.apply_symm_apply]
                change (-1 : K) = (xMinusPointsEquiv K φ).2.1
                exact hneg1.trans (congrArg Subtype.val hj).symm
            calc xF12PointsInl ((xPlusPointsEquiv K).symm
                    ((xMinusPointsEquiv K φ).1⁻¹, ⟨1, hone_sq⟩))
                = xF12PointsInl (xRhoPlus.{u} ≫ ψ) := by rw [h1]
              _ = xF12PointsInr (xRhoMinus.{u} ≫ ψ) := xF12PointsInl_rhoPlus_eq_inr_rhoMinus ψ
              _ = xF12PointsInr φ := by rw [h2]
      right_inv := fun p ↦ by
        classical
        induction p using OnePoint.rec with
        | infty =>
          change xF12PointsChartToOnePointCharTwo
            (Sum.inr ((xMinusPointsEquiv K).symm (0, ⟨1, hone_sq⟩))) = (∞ : OnePoint K)
          dsimp only [xF12PointsChartToOnePointCharTwo]
          rw [Equiv.apply_symm_apply]
          simp
        | coe t =>
          change xF12PointsChartToOnePointCharTwo
            (Sum.inl ((xPlusPointsEquiv K).symm (t, ⟨1, hone_sq⟩))) = (t : OnePoint K)
          dsimp only [xF12PointsChartToOnePointCharTwo]
          rw [Equiv.apply_symm_apply] }

/-- Proposition `prop:points_X_K` (Part 3, projective line model): if $\mathrm{char}(K) = 2$,
then $\mathcal{X}(K) \cong \mathbb{P}^1(K)$. -/
def xF12PointsEquivProjLine_of_charTwo {K : Type u} [Field K] (hchar : ringChar K = 2) :
    XF12Points K ≃ Projectivization K (Fin 2 → K) :=
  let _ : DecidableEq K := Classical.decEq K
  (xF12PointsEquivOnePoint_of_charTwo hchar).trans (OnePoint.equivProjectivization K)

@[simp, grind =] theorem xF12PointsEquivOnePoint_of_charTwo_inl {K : Type u} [Field K]
    (hchar : ringChar K = 2) (φ : xAlgPlus.{u} ⟶ emOverF12 K) :
    xF12PointsEquivOnePoint_of_charTwo hchar (xF12PointsInl φ) =
      ((xPlusPointsEquiv K φ).1 : OnePoint K) := by
  unfold xF12PointsEquivOnePoint_of_charTwo
  rfl

@[grind =] theorem xF12PointsEquivOnePoint_of_charTwo_inr_zero {K : Type u} [Field K]
    (hchar : ringChar K = 2) (φ : xAlgMinus.{u} ⟶ emOverF12 K)
    (h0 : (xMinusPointsEquiv K φ).1 = 0) :
    xF12PointsEquivOnePoint_of_charTwo hchar (xF12PointsInr φ) = (∞ : OnePoint K) := by
  classical
  unfold xF12PointsEquivOnePoint_of_charTwo
  change xF12PointsChartToOnePointCharTwo (Sum.inr φ) = ∞
  dsimp only [xF12PointsChartToOnePointCharTwo]
  exact ite_eq_left_iff.mpr fun h ↦ absurd h0 h

@[grind =] theorem xF12PointsEquivOnePoint_of_charTwo_inr_ne_zero {K : Type u} [Field K]
    (hchar : ringChar K = 2) (φ : xAlgMinus.{u} ⟶ emOverF12 K)
    (h0 : (xMinusPointsEquiv K φ).1 ≠ 0) :
    xF12PointsEquivOnePoint_of_charTwo hchar (xF12PointsInr φ) =
      (((xMinusPointsEquiv K φ).1⁻¹ : K) : OnePoint K) := by
  classical
  unfold xF12PointsEquivOnePoint_of_charTwo
  change xF12PointsChartToOnePointCharTwo (Sum.inr φ) = _
  dsimp only [xF12PointsChartToOnePointCharTwo]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h h0

/-- Concrete characteristic-$2$ witness for Proposition `prop:points_X_K` (Part 3):
$\mathcal{X}(\mathbf{F}_2) \cong \mathbb{P}^1(\mathbf{F}_2)$. -/
def xF12PointsZModTwoEquiv : XF12Points (ZMod 2) ≃ OnePoint (ZMod 2) :=
  xF12PointsEquivOnePoint_of_charTwo (ZMod.ringChar_zmod_n 2)

/-! ### 5. Categorical colimit characterization $\mathcal{X}(K) \cong
\varinjlim_{U \text{ affine}} \mathrm{Hom}_{\mathbf{F}_{1^2}}(\mathcal{O}(U), HK)$ -/

private lemma xNot_omegaPlus_le_omegaMinus : ¬ omegaPlus ≤ omegaMinus := by
  intro h
  have hmem : (P1Point.plus : P1Point) ∈ omegaMinus :=
    h ((mem_omegaPlus_iff P1Point.plus).2 (Or.inl rfl))
  rw [mem_omegaMinus_iff] at hmem
  simp at hmem

private lemma xNot_omegaPlus_le_omegaGeneric : ¬ omegaPlus ≤ omegaGeneric := by
  intro h
  have hmem : (P1Point.plus : P1Point) ∈ omegaGeneric :=
    h ((mem_omegaPlus_iff P1Point.plus).2 (Or.inl rfl))
  rw [mem_omegaGeneric_iff] at hmem
  simp at hmem

private lemma xNot_omegaMinus_le_omegaPlus : ¬ omegaMinus ≤ omegaPlus := by
  intro h
  have hmem : (P1Point.minus : P1Point) ∈ omegaPlus :=
    h ((mem_omegaMinus_iff P1Point.minus).2 (Or.inl rfl))
  rw [mem_omegaPlus_iff] at hmem
  simp at hmem

private lemma xNot_omegaMinus_le_omegaGeneric : ¬ omegaMinus ≤ omegaGeneric := by
  intro h
  have hmem : (P1Point.minus : P1Point) ∈ omegaGeneric :=
    h ((mem_omegaMinus_iff P1Point.minus).2 (Or.inl rfl))
  rw [mem_omegaGeneric_iff] at hmem
  simp at hmem

private lemma xOmegaPlus_ne_omegaMinus : omegaPlus ≠ omegaMinus :=
  fun h ↦ xNot_omegaPlus_le_omegaMinus h.le

private lemma xOmegaPlus_ne_omegaGeneric : omegaPlus ≠ omegaGeneric :=
  fun h ↦ xNot_omegaPlus_le_omegaGeneric h.le

private lemma xOmegaMinus_ne_omegaGeneric : omegaMinus ≠ omegaGeneric :=
  fun h ↦ xNot_omegaMinus_le_omegaGeneric h.le

private lemma xP1AffineOpen_hom_eq {V U : P1AffineOpen} (f g : V ⟶ U) : f = g := by
  cases f
  cases g
  congr
  exact Subsingleton.elim _ _

/-- Restriction map of `xStructureSheaf` along `p1AffineGenericToPlus`. -/
theorem xStructureSheaf_map_genericToPlus :
    xStructureSheaf.{u}.obj.map p1AffineGenericToPlus.hom.op =
      eqToHom xStructureSheaf_obj_omegaPlus ≫ xRhoPlus.{u} ≫
        eqToHom xStructureSheaf_obj_omegaGeneric.symm :=
  xStructureSheaf_map_plus_generic

/-- Restriction map of `xStructureSheaf` along `p1AffineGenericToMinus`. -/
theorem xStructureSheaf_map_genericToMinus :
    xStructureSheaf.{u}.obj.map p1AffineGenericToMinus.hom.op =
      eqToHom xStructureSheaf_obj_omegaMinus ≫ xRhoMinus.{u} ≫
        eqToHom xStructureSheaf_obj_omegaGeneric.symm :=
  xStructureSheaf_map_minus_generic

/-- The covariant functor `P1AffineOpen ⥤ Type u` sending an affine open $U$ of $\mathcal{X}$ to
$\mathrm{Hom}_{\mathbf{F}_{1^2}}(\mathcal{O}(U), HK)$ and an inclusion $V \le U$ to
precomposition with the sheaf restriction morphism $\mathcal{O}(U) \to \mathcal{O}(V)$. -/
@[expose] def xAffinePointsFunctor (K : Type u) [Field K] : P1AffineOpen ⥤ Type u where
  obj U := xStructureSheaf.{u}.obj.obj (Opposite.op U.obj) ⟶ emOverF12 K
  map f := TypeCat.ofHom fun φ ↦ xStructureSheaf.{u}.obj.map f.hom.op ≫ φ
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro φ
    change xStructureSheaf.{u}.obj.map (𝟙 (Opposite.op U.obj)) ≫ φ = φ
    rw [xStructureSheaf.{u}.obj.map_id, Category.id_comp]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro φ
    change xStructureSheaf.{u}.obj.map (f.hom ≫ g.hom).op ≫ φ =
      xStructureSheaf.{u}.obj.map g.hom.op ≫ (xStructureSheaf.{u}.obj.map f.hom.op ≫ φ)
    rw [op_comp, xStructureSheaf.{u}.obj.map_comp, Category.assoc]

@[simp] theorem xAffinePointsFunctor_obj (K : Type u) [Field K] (U : P1AffineOpen) :
    (xAffinePointsFunctor K).obj U =
      (xStructureSheaf.{u}.obj.obj (Opposite.op U.obj) ⟶ emOverF12 K) := by rfl

@[simp] theorem xAffinePointsFunctor_map (K : Type u) [Field K]
    {V U : P1AffineOpen} (f : V ⟶ U) (φ : (xAffinePointsFunctor K).obj V) :
    (xAffinePointsFunctor K).map f φ =
      xStructureSheaf.{u}.obj.map f.hom.op ≫ φ := by rfl

/-- Chart inclusion from the affine $K$-points of an affine open $U \in \{\Omega_+, \Omega_-,
\Omega\}$ into `XF12Points K`. -/
def xF12PointsCoconeApp (K : Type u) [Field K] (U : P1AffineOpen)
    (φ : (xAffinePointsFunctor K).obj U) : XF12Points K := by
  classical
  by_cases hP : U.obj = omegaPlus
  · have hEq : xAlgPlus.{u} = xStructureSheaf.{u}.obj.obj (Opposite.op U.obj) := by
      rw [hP, xStructureSheaf_obj_omegaPlus]
    exact xF12PointsInl (eqToHom hEq ≫ φ)
  · by_cases hM : U.obj = omegaMinus
    · have hEq : xAlgMinus.{u} = xStructureSheaf.{u}.obj.obj (Opposite.op U.obj) := by
        rw [hM, xStructureSheaf_obj_omegaMinus]
      exact xF12PointsInr (eqToHom hEq ≫ φ)
    · have hG : U.obj = omegaGeneric := by
        rcases (isP1AffineOpen_iff U.obj).1 U.property with h | h | h
        · exact absurd h hP
        · exact absurd h hM
        · exact h
      have hEq : xAlgGeneric.{u} = xStructureSheaf.{u}.obj.obj (Opposite.op U.obj) := by
        rw [hG, xStructureSheaf_obj_omegaGeneric]
      exact xF12PointsInl (xRhoPlus.{u} ≫ eqToHom hEq ≫ φ)

private lemma xF12PointsCoconeApp_plus (K : Type u) [Field K]
    (φ : (xAffinePointsFunctor K).obj p1AffinePlus) :
    xF12PointsCoconeApp K p1AffinePlus φ =
      xF12PointsInl (eqToHom xStructureSheaf_obj_omegaPlus.symm ≫ φ) := by
  classical
  unfold xF12PointsCoconeApp
  split_ifs with hP hM
  · rfl
  · exact absurd rfl hP
  · exact absurd rfl hP

private lemma xF12PointsCoconeApp_minus (K : Type u) [Field K]
    (φ : (xAffinePointsFunctor K).obj p1AffineMinus) :
    xF12PointsCoconeApp K p1AffineMinus φ =
      xF12PointsInr (eqToHom xStructureSheaf_obj_omegaMinus.symm ≫ φ) := by
  classical
  unfold xF12PointsCoconeApp
  split_ifs with hP hM
  · exact absurd hP xOmegaPlus_ne_omegaMinus.symm
  · rfl
  · exact absurd rfl hM

private lemma xF12PointsCoconeApp_generic (K : Type u) [Field K]
    (φ : (xAffinePointsFunctor K).obj p1AffineGeneric) :
    xF12PointsCoconeApp K p1AffineGeneric φ =
      xF12PointsInl (xRhoPlus.{u} ≫
        eqToHom xStructureSheaf_obj_omegaGeneric.symm ≫ φ) := by
  classical
  unfold xF12PointsCoconeApp
  split_ifs with hP hM
  · exact absurd hP xOmegaPlus_ne_omegaGeneric.symm
  · exact absurd hM xOmegaMinus_ne_omegaGeneric.symm
  · rfl

/-- Naturality of the chart inclusions `xF12PointsCoconeApp` over `P1AffineOpen`. -/
theorem xF12PointsCocone_naturality (K : Type u) [Field K]
    {V U : P1AffineOpen} (f : V ⟶ U) :
    (xAffinePointsFunctor K).map f ≫ TypeCat.ofHom (xF12PointsCoconeApp K U) =
      TypeCat.ofHom (xF12PointsCoconeApp K V) ≫ 𝟙 (XF12Points K) := by
  have hV : V = p1AffinePlus ∨ V = p1AffineMinus ∨ V = p1AffineGeneric := by
    rcases (isP1AffineOpen_iff V.obj).1 V.property with h | h | h
    · exact Or.inl (ObjectProperty.FullSubcategory.ext h)
    · exact Or.inr (Or.inl (ObjectProperty.FullSubcategory.ext h))
    · exact Or.inr (Or.inr (ObjectProperty.FullSubcategory.ext h))
  have hU : U = p1AffinePlus ∨ U = p1AffineMinus ∨ U = p1AffineGeneric := by
    rcases (isP1AffineOpen_iff U.obj).1 U.property with h | h | h
    · exact Or.inl (ObjectProperty.FullSubcategory.ext h)
    · exact Or.inr (Or.inl (ObjectProperty.FullSubcategory.ext h))
    · exact Or.inr (Or.inr (ObjectProperty.FullSubcategory.ext h))
  rcases hV with rfl | rfl | rfl <;> rcases hU with rfl | rfl | rfl
  · have hf : f = 𝟙 p1AffinePlus := xP1AffineOpen_hom_eq f _
    subst hf
    simp
  · exact absurd (leOfHom f.hom) xNot_omegaPlus_le_omegaMinus
  · exact absurd (leOfHom f.hom) xNot_omegaPlus_le_omegaGeneric
  · exact absurd (leOfHom f.hom) xNot_omegaMinus_le_omegaPlus
  · have hf : f = 𝟙 p1AffineMinus := xP1AffineOpen_hom_eq f _
    subst hf
    simp
  · exact absurd (leOfHom f.hom) xNot_omegaMinus_le_omegaGeneric
  · have hf : f = p1AffineGenericToPlus := xP1AffineOpen_hom_eq f _
    subst hf
    apply ConcreteCategory.hom_ext
    intro φ
    simp only [types_comp_apply, types_id_apply, ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk]
    rw [xF12PointsCoconeApp_plus, xF12PointsCoconeApp_generic, xAffinePointsFunctor_map,
      xStructureSheaf_map_genericToPlus]
    change (xStructureSheaf.{u}.obj.obj (Opposite.op omegaGeneric) ⟶ emOverF12 K) at φ
    rw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · have hf : f = p1AffineGenericToMinus := xP1AffineOpen_hom_eq f _
    subst hf
    apply ConcreteCategory.hom_ext
    intro φ
    simp only [types_comp_apply, types_id_apply, ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk]
    rw [xF12PointsCoconeApp_minus, xF12PointsCoconeApp_generic,
      xF12PointsInl_rhoPlus_eq_inr_rhoMinus, xAffinePointsFunctor_map,
      xStructureSheaf_map_genericToMinus]
    change (xStructureSheaf.{u}.obj.obj (Opposite.op omegaGeneric) ⟶ emOverF12 K) at φ
    rw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · have hf : f = 𝟙 p1AffineGeneric := xP1AffineOpen_hom_eq f _
    subst hf
    simp

/-- The canonical cocone over `xAffinePointsFunctor K` with apex `XF12Points K`. -/
@[expose] def xF12PointsCocone (K : Type u) [Field K] :
    CategoryTheory.Limits.Cocone (xAffinePointsFunctor K) where
  pt := XF12Points K
  ι :=
    { app := fun U ↦ TypeCat.ofHom (xF12PointsCoconeApp K U)
      naturality := fun _ _ f ↦ xF12PointsCocone_naturality K f }

@[simp] theorem xF12PointsCocone_pt (K : Type u) [Field K] :
    (xF12PointsCocone K).pt = XF12Points K := by rfl

theorem xF12PointsCocone_ι_plus (K : Type u) [Field K]
    (φ : (xAffinePointsFunctor K).obj p1AffinePlus) :
    (xF12PointsCocone K).ι.app p1AffinePlus φ =
      xF12PointsInl (eqToHom xStructureSheaf_obj_omegaPlus.symm ≫ φ) :=
  xF12PointsCoconeApp_plus K φ

theorem xF12PointsCocone_ι_minus (K : Type u) [Field K]
    (φ : (xAffinePointsFunctor K).obj p1AffineMinus) :
    (xF12PointsCocone K).ι.app p1AffineMinus φ =
      xF12PointsInr (eqToHom xStructureSheaf_obj_omegaMinus.symm ≫ φ) :=
  xF12PointsCoconeApp_minus K φ

theorem xF12PointsCocone_ι_generic (K : Type u) [Field K]
    (φ : (xAffinePointsFunctor K).obj p1AffineGeneric) :
    (xF12PointsCocone K).ι.app p1AffineGeneric φ =
      xF12PointsInl (xRhoPlus.{u} ≫
        eqToHom xStructureSheaf_obj_omegaGeneric.symm ≫ φ) :=
  xF12PointsCoconeApp_generic K φ

/-- `xF12PointsCocone K` is a colimit cocone, realizing `XF12Points K` as the categorical
colimit $\varinjlim_{U \text{ affine}} \mathrm{Hom}_{\mathbf{F}_{1^2}}(\mathcal{O}(U), HK)$. -/
def isColimit_xF12PointsCocone (K : Type u) [Field K] :
    CategoryTheory.Limits.IsColimit (xF12PointsCocone K) where
  desc s :=
    TypeCat.ofHom <| xF12PointsLift
      (fun φ ↦ s.ι.app p1AffinePlus (eqToHom xStructureSheaf_obj_omegaPlus ≫ φ))
      (fun φ ↦ s.ι.app p1AffineMinus (eqToHom xStructureSheaf_obj_omegaMinus ≫ φ))
      (fun ψ ↦ by
        let ψ' : (xAffinePointsFunctor K).obj p1AffineGeneric :=
          eqToHom xStructureSheaf_obj_omegaGeneric ≫ ψ
        have hPlus := ConcreteCategory.congr_hom (s.w p1AffineGenericToPlus) ψ'
        have hMinus := ConcreteCategory.congr_hom (s.w p1AffineGenericToMinus) ψ'
        rw [types_comp_apply, xAffinePointsFunctor_map] at hPlus hMinus
        have hPlusArg :
            xStructureSheaf.{u}.obj.map p1AffineGenericToPlus.hom.op ≫ ψ' =
              eqToHom xStructureSheaf_obj_omegaPlus ≫ xRhoPlus.{u} ≫ ψ := by
          dsimp only [ψ']
          rw [xStructureSheaf_map_genericToPlus, Category.assoc, Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        have hMinusArg :
            xStructureSheaf.{u}.obj.map p1AffineGenericToMinus.hom.op ≫ ψ' =
              eqToHom xStructureSheaf_obj_omegaMinus ≫ xRhoMinus.{u} ≫ ψ := by
          dsimp only [ψ']
          rw [xStructureSheaf_map_genericToMinus, Category.assoc, Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [hPlusArg] at hPlus
        rw [hMinusArg] at hMinus
        exact hPlus.trans hMinus.symm)
  fac s U := by
    have hU : U = p1AffinePlus ∨ U = p1AffineMinus ∨ U = p1AffineGeneric := by
      rcases (isP1AffineOpen_iff U.obj).1 U.property with h | h | h
      · exact Or.inl (ObjectProperty.FullSubcategory.ext h)
      · exact Or.inr (Or.inl (ObjectProperty.FullSubcategory.ext h))
      · exact Or.inr (Or.inr (ObjectProperty.FullSubcategory.ext h))
    rcases hU with rfl | rfl | rfl
    · apply ConcreteCategory.hom_ext
      intro φ
      rw [types_comp_apply, xF12PointsCocone_ι_plus]
      change s.ι.app p1AffinePlus
          (eqToHom xStructureSheaf_obj_omegaPlus ≫
            eqToHom xStructureSheaf_obj_omegaPlus.symm ≫ φ) =
        s.ι.app p1AffinePlus φ
      congr 1
      change (xStructureSheaf.{u}.obj.obj (Opposite.op omegaPlus) ⟶ emOverF12 K) at φ
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · apply ConcreteCategory.hom_ext
      intro φ
      rw [types_comp_apply, xF12PointsCocone_ι_minus]
      change s.ι.app p1AffineMinus
          (eqToHom xStructureSheaf_obj_omegaMinus ≫
            eqToHom xStructureSheaf_obj_omegaMinus.symm ≫ φ) =
        s.ι.app p1AffineMinus φ
      congr 1
      change (xStructureSheaf.{u}.obj.obj (Opposite.op omegaMinus) ⟶ emOverF12 K) at φ
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · apply ConcreteCategory.hom_ext
      intro φ
      rw [types_comp_apply, xF12PointsCocone_ι_generic]
      have hPlus := ConcreteCategory.congr_hom (s.w p1AffineGenericToPlus) φ
      rw [types_comp_apply, xAffinePointsFunctor_map] at hPlus
      have hArg :
          xStructureSheaf.{u}.obj.map p1AffineGenericToPlus.hom.op ≫ φ =
            eqToHom xStructureSheaf_obj_omegaPlus ≫ xRhoPlus.{u} ≫
              eqToHom xStructureSheaf_obj_omegaGeneric.symm ≫ φ := by
        change (xStructureSheaf.{u}.obj.obj (Opposite.op omegaGeneric) ⟶ emOverF12 K) at φ
        rw [xStructureSheaf_map_genericToPlus, Category.assoc, Category.assoc]
      exact (congrArg (s.ι.app p1AffinePlus) hArg.symm).trans hPlus
  uniq s m hm := by
    apply ConcreteCategory.hom_ext
    intro p
    refine xF12Points_ind (fun φ ↦ ?_) (fun φ ↦ ?_) p
    · let φ' : (xAffinePointsFunctor K).obj p1AffinePlus :=
        eqToHom xStructureSheaf_obj_omegaPlus ≫ φ
      have h := ConcreteCategory.congr_hom (hm p1AffinePlus) φ'
      rw [types_comp_apply, xF12PointsCocone_ι_plus] at h
      have hArg : eqToHom xStructureSheaf_obj_omegaPlus.symm ≫ φ' = φ := by
        dsimp only [φ']
        rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [hArg] at h
      exact h
    · let φ' : (xAffinePointsFunctor K).obj p1AffineMinus :=
        eqToHom xStructureSheaf_obj_omegaMinus ≫ φ
      have h := ConcreteCategory.congr_hom (hm p1AffineMinus) φ'
      rw [types_comp_apply, xF12PointsCocone_ι_minus] at h
      have hArg : eqToHom xStructureSheaf_obj_omegaMinus.symm ≫ φ' = φ := by
        dsimp only [φ']
        rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [hArg] at h
      exact h

/-- Canonical equivalence identifying `XF12Points K` with the categorical colimit
$\varinjlim_{U \text{ affine}} \mathrm{Hom}_{\mathbf{F}_{1^2}}(\mathcal{O}(U), HK)$. -/
def xF12PointsEquivColimit (K : Type u) [Field K] :
    XF12Points K ≃ CategoryTheory.Limits.colimit (xAffinePointsFunctor K) :=
  ((isColimit_xF12PointsCocone K).coconePointUniqueUpToIso
    (CategoryTheory.Limits.colimit.isColimit (xAffinePointsFunctor K))).toEquiv

theorem xF12PointsEquivColimit_cocone_ι (K : Type u) [Field K] (U : P1AffineOpen)
    (φ : (xAffinePointsFunctor K).obj U) :
    xF12PointsEquivColimit K ((xF12PointsCocone K).ι.app U φ) =
      CategoryTheory.Limits.colimit.ι (xAffinePointsFunctor K) U φ := by
  have h := ConcreteCategory.congr_hom
    ((isColimit_xF12PointsCocone K).comp_coconePointUniqueUpToIso_hom
      (CategoryTheory.Limits.colimit.isColimit (xAffinePointsFunctor K)) U) φ
  rw [types_comp_apply] at h
  exact h

end Papers.arxiv_2609_00299

end
