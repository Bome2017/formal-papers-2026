module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Grigorian, "The two-step spectral
   locus of the octonionic structure operator", arXiv:2610.26613,
   https://arxiv.org/abs/2610.26613v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2610_26613.Invariants
public import Papers.arxiv_2610_26613.StructureOperator

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.CayleyDickson.Artin

/-!
# $G_2$-Isotypic Decomposition and Level-$0$ Real Spectrum of $h$

Explicit coordinate-free $G_2$-isotypic decomposition
$W = \mathbf{1} \oplus (1 \otimes V) \oplus \Lambda^2_7 V \oplus \Lambda^2_{14} V \oplus S^2_0 V$
of $W = \mathbb{O} \otimes_{\mathbb{R}} V$, the endomorphism-to-tensor correspondence linking
symmetric traceless maps to $S^2_0 V$ and octonion derivations to $\Lambda^2_{14} V$, and the
level-$0$ real spectrum $\mathrm{Spec}_{\mathbb{R}}(h) = \{-7, -4, 0, r_-, r_+\}$ with exact
multiplicities $(1, 14, 27, 7, 7)$, proved under standard Lean axioms.

## Source correspondence

* `sections/02-one-step-spectrum.tex` (`arXiv:2610.26613v1`):
  $G_2$-decomposition of $W$ and `prop:real-spectrum`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace TensorProduct
open TauCeti DivisionOctonionReal

namespace Papers.arxiv_2610_26613

local notation "𝕆" => DivisionOctonionReal
local notation "Im𝕆" => Subtype (fun x : 𝕆 ↦ x ∈ (CayleyDickson.imaginary ℝ : Submodule ℝ 𝕆))

/-! ### Level-$0$ eigenvalues on $\mathbf{7} \oplus \mathbf{7}$ -/

/-- Upper eigenvalue $r_+ = (1 + \sqrt{33}) / 2$ of $h$ on $\mathbf{7} \oplus \mathbf{7}$. -/
noncomputable def rPlus : ℝ := (1 + Real.sqrt 33) / 2
/-- Lower eigenvalue $r_- = (1 - \sqrt{33}) / 2$ of $h$ on $\mathbf{7} \oplus \mathbf{7}$. -/
noncomputable def rMinus : ℝ := (1 - Real.sqrt 33) / 2
/-- Defining formula for `rPlus`. -/
theorem rPlus_def : rPlus = (1 + Real.sqrt 33) / 2 := (rfl)
/-- Defining formula for `rMinus`. -/
theorem rMinus_def : rMinus = (1 - Real.sqrt 33) / 2 := (rfl)
/-- Quadratic equation $r_+^2 = r_+ + 8$. -/
theorem rPlus_sq : rPlus ^ 2 = rPlus + 8 := by
  rw [rPlus_def]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 33 by norm_num)]
/-- Quadratic equation $r_-^2 = r_- + 8$. -/
theorem rMinus_sq : rMinus ^ 2 = rMinus + 8 := by
  rw [rMinus_def]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 33 by norm_num)]
/-- Root characterization $\mu^2 - \mu - 8 = 0 \iff \mu = r_+ \lor \mu = r_-$. -/
theorem sq_sub_sub_eight_eq_zero_iff (μ : ℝ) : μ ^ 2 - μ - 8 = 0 ↔ μ = rPlus ∨ μ = rMinus := by
  rw [show μ ^ 2 - μ - 8 = (μ - rPlus) * (μ - rMinus) by
    rw [rPlus_def, rMinus_def]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 33 by norm_num)],
    mul_eq_zero, sub_eq_zero, sub_eq_zero]
/-- Strict ordering $r_- < r_+$. -/
theorem rMinus_lt_rPlus : rMinus < rPlus := by
  rw [rMinus_def, rPlus_def]; linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 33 by norm_num)]
/-- The five real eigenvalues $-7, -4, 0, r_-, r_+$ are pairwise distinct. -/
theorem real_eigenvalues_pairwise_ne : ([-7, -4, 0, rMinus, rPlus] : List ℝ).Nodup := by
  have hne (c : ℝ) (hc : c ^ 2 - c - 8 ≠ 0) : c ≠ rMinus ∧ c ≠ rPlus :=
    ⟨fun h ↦ hc (by rw [h, rMinus_sq]; ring), fun h ↦ hc (by rw [h, rPlus_sq]; ring)⟩
  have h7 := hne (-7) (by norm_num); have h4 := hne (-4) (by norm_num)
  have h0 := hne 0 (by norm_num)
  simp [h7.1, h7.2, h4.1, h4.2, h0.1, h0.2, rMinus_lt_rPlus.ne]

/-! ### Octonion identities and derivations -/

section OctonionCrossAndDer

private lemma inner_cross_cyclic {a b c : 𝕆} (ha : a ∈ CayleyDickson.imaginary ℝ)
    (hb : b ∈ CayleyDickson.imaginary ℝ) (hc : c ∈ CayleyDickson.imaginary ℝ) :
    ⟪a, CayleyDickson.cross b c⟫_ℝ = ⟪CayleyDickson.cross a b, c⟫_ℝ := by
  rw [← octRe_eq_zero_iff, octRe_def] at ha hb hc
  simp [inner_oct_eq_re_mul_star, octRe_def, CayleyDickson.cross_apply, invOf_eq_inv, ha, hb, hc]
  ring

private lemma mul_mul_add_mul_mul_im {x a b : 𝕆} (ha : a ∈ CayleyDickson.imaginary ℝ)
    (hb : b ∈ CayleyDickson.imaginary ℝ) : (x * a) * b + (x * b) * a = (-2 * ⟪a, b⟫_ℝ) • x := by
  rw [← octRe_eq_zero_iff, octRe_def] at ha hb
  ext <;> simp [inner_oct_eq_re_mul_star, octRe_def, ha, hb] <;> ring

private lemma mul_mul_sub_mul_mul_im {x a b : 𝕆} (hx : x ∈ CayleyDickson.imaginary ℝ)
    (ha : a ∈ CayleyDickson.imaginary ℝ) (hb : b ∈ CayleyDickson.imaginary ℝ) :
    (x * a) * b - (x * b) * a = (-2 * ⟪x, CayleyDickson.cross a b⟫_ℝ) • (1 : 𝕆) -
      (2 : ℝ) • CayleyDickson.cross x (CayleyDickson.cross a b) +
      (4 * ⟪b, x⟫_ℝ) • a - (4 * ⟪a, x⟫_ℝ) • b := by
  rw [← octRe_eq_zero_iff, octRe_def] at hx ha hb
  ext <;> simp only [inner_oct_eq_re_mul_star, octRe_def, CayleyDickson.cross_apply,
    CayleyDickson.add_fst, CayleyDickson.add_snd, CayleyDickson.sub_fst, CayleyDickson.sub_snd,
    CayleyDickson.mul_fst, CayleyDickson.mul_snd, CayleyDickson.star_fst, CayleyDickson.star_snd,
    CayleyDickson.smul_fst, CayleyDickson.smul_snd, CayleyDickson.one_fst, CayleyDickson.one_snd,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
    Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
    Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero,
    smul_eq_mul, invOf_eq_inv, hx, ha, hb] <;> ring

private lemma sum_cross_cross_of_im {u : 𝕆} (hu : u ∈ CayleyDickson.imaginary ℝ)
    (e : OrthonormalBasis (Fin 7) ℝ Im𝕆) :
    ∑ i : Fin 7, CayleyDickson.cross (e i).1 (CayleyDickson.cross (e i).1 u) = (-6 : ℝ) • u := by
  have ht (i : Fin 7) : CayleyDickson.cross (e i).1 (CayleyDickson.cross (e i).1 u) =
      ⟪(e i).1, u⟫_ℝ • (e i).1 - u := by
    have h := CayleyDickson.cross_cross_eq_smul_sub_smul (e i).2 hu
    rwa [← CayleyDickson.inner_eq_imaginaryForm_of_mem hu,
      ← CayleyDickson.inner_eq_imaginaryForm_of_mem (e i).2, real_inner_self_eq_norm_sq,
      show ‖(e i).1‖ = 1 from e.orthonormal.1 i, one_pow, one_smul] at h
  have hr : ∑ i : Fin 7, ⟪(e i).1, u⟫_ℝ • (e i).1 = u := by
    simpa [Submodule.coe_sum] using congrArg Subtype.val (e.sum_repr' ⟨u, hu⟩)
  rw [Finset.sum_congr rfl fun i _ ↦ ht i, Finset.sum_sub_distrib, hr, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ 7 u]; module

private lemma sum_bilin_onb {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e f : OrthonormalBasis (Fin 7) ℝ Im𝕆) (Φ : Im𝕆 →ₗ[ℝ] Im𝕆 →ₗ[ℝ] E) :
    ∑ i : Fin 7, Φ (e i) (e i) = ∑ k : Fin 7, Φ (f k) (f k) := by
  have hx (i : Fin 7) : Φ (e i) (e i) =
      ∑ k : Fin 7, ∑ l : Fin 7, (⟪f k, e i⟫_ℝ * ⟪e i, f l⟫_ℝ) • Φ (f k) (f l) := by
    conv_lhs => rw [← f.sum_repr' (e i)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul, real_inner_comm (e i)]
    rw [Finset.sum_comm]; simp only [mul_comm]
  calc ∑ i : Fin 7, Φ (e i) (e i)
    _ = ∑ k, ∑ l, (∑ i, ⟪f k, e i⟫_ℝ * ⟪e i, f l⟫_ℝ) • Φ (f k) (f l) := by
      simp_rw [hx]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul]
    _ = ∑ k, Φ (f k) (f k) := by
      simp_rw [e.sum_inner_mul_inner, orthonormal_iff_ite.mp f.orthonormal]; simp

/-- Submodule of $\mathbb{R}$-linear derivations $D : \mathbb{O} \to \mathbb{O}$, i.e.
$\mathfrak{g}_2 = \mathrm{Der}(\mathbb{O})$. -/
def octDerSubmodule : Submodule ℝ (Module.End ℝ 𝕆) where
  carrier := {D : Module.End ℝ 𝕆 | ∀ x y : 𝕆, D (x * y) = D x * y + x * D y}
  zero_mem' _ _ := by simp
  add_mem' h₁ h₂ x y := by
    simp only [Set.mem_ofPred_eq] at h₁ h₂
    simp only [LinearMap.add_apply, h₁, h₂, add_mul, mul_add]; abel
  smul_mem' _ {_} h x y := by
    simp only [Set.mem_ofPred_eq] at h
    simp only [LinearMap.smul_apply, h, smul_mul_assoc, mul_smul_comm, smul_add]
/-- Membership characterization in `octDerSubmodule`. -/
@[simp, grind =] theorem mem_octDerSubmodule_iff {D : Module.End ℝ 𝕆} :
    D ∈ octDerSubmodule ↔ ∀ x y : 𝕆, D (x * y) = D x * y + x * D y := Iff.rfl
/-- Every octonion derivation maps $1$ to $0$. -/
theorem octDer_map_one {D : Module.End ℝ 𝕆} (hD : D ∈ octDerSubmodule) : D 1 = 0 := by
  have h := hD 1 1; simp only [one_mul, mul_one] at h; linear_combination (norm := module) -h
/-- Every octonion derivation preserves $\mathrm{Im}\,\mathbb{O}$. -/
theorem octDer_mem_imaginary {D : Module.End ℝ 𝕆} (hD : D ∈ octDerSubmodule) {x : 𝕆}
    (hx : x ∈ CayleyDickson.imaginary ℝ) : D x ∈ CayleyDickson.imaginary ℝ := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have h0 : D x * x + x * D x = 0 := by
      rw [← hD x x, CayleyDickson.mul_self_of_mem_imaginary hx, map_smul, octDer_map_one hD,
        smul_zero]
    have him := CayleyDickson.mul_add_mul_swap_of_mem (octIm_mem_imaginary (D x)) hx
    rw [← CayleyDickson.inner_eq_imaginaryForm_of_mem hx] at him
    rw [eq_octRe_add_octIm (D x)] at h0
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at h0
    have hi := congrArg (fun z : 𝕆 ↦ ⟪z, x⟫_ℝ) (show (2 * octRe (D x)) • x -
      (2 * ⟪octIm (D x), x⟫_ℝ) • (1 : 𝕆) = 0 by linear_combination (norm := module) h0 - him)
    have h1x : ⟪(1 : 𝕆), x⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact mem_imaginary_iff_inner_one.mp hx
    simp only [inner_zero_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, h1x, mul_zero, sub_zero, mul_eq_zero, sq_eq_zero_iff,
      norm_eq_zero] at hi
    exact octRe_eq_zero_iff.mp <| by
      rcases hi with (h2 | hre) | hne
      · norm_num at h2
      · exact hre
      · exact absurd hne hx0
/-- Every octonion derivation is skew-adjoint on $\mathrm{Im}\,\mathbb{O}$. -/
theorem octDer_inner_skew {D : Module.End ℝ 𝕆} (hD : D ∈ octDerSubmodule) {x y : 𝕆}
    (hx : x ∈ CayleyDickson.imaginary ℝ) (hy : y ∈ CayleyDickson.imaginary ℝ) :
    ⟪D x, y⟫_ℝ = -⟪x, D y⟫_ℝ := by
  have hd (z : 𝕆) (hz : z ∈ CayleyDickson.imaginary ℝ) : ⟪D z, z⟫_ℝ = 0 := by
    have h0 : D z * z + z * D z = 0 := by
      rw [← hD z z, CayleyDickson.mul_self_of_mem_imaginary hz, map_smul, octDer_map_one hD,
        smul_zero]
    have him := CayleyDickson.mul_add_mul_swap_of_mem (octDer_mem_imaginary hD hz) hz
    rw [← CayleyDickson.inner_eq_imaginaryForm_of_mem hz] at him
    have h1 := congrArg (fun w : 𝕆 ↦ ⟪w, (1 : 𝕆)⟫_ℝ) (h0.symm.trans him)
    simp only [inner_zero_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, norm_one, one_pow, mul_one] at h1; linarith
  have hs := hd (x + y) (Submodule.add_mem _ hx hy)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hd x hx, hd y hy] at hs
  linarith [real_inner_comm x (D y)]
/-- Restriction of an octonion derivation $D \in \mathrm{Der}(\mathbb{O})$ to
$\mathrm{Im}\,\mathbb{O}$. -/
def octDerRestrict (D : Module.End ℝ 𝕆) (hD : D ∈ octDerSubmodule) : Im𝕆 →ₗ[ℝ] Im𝕆 where
  toFun x := ⟨D x.1, octDer_mem_imaginary hD x.2⟩
  map_add' x y := Subtype.ext (map_add D x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul D r x.1)
/-- Coercion value of `octDerRestrict`. -/
@[simp, grind =] theorem octDerRestrict_apply_coe (D : Module.End ℝ 𝕆) (hD : D ∈ octDerSubmodule)
    (x : Im𝕆) : (octDerRestrict D hD x : 𝕆) = D x.1 := (rfl)

private def octDerMap (a b : 𝕆) : Module.End ℝ 𝕆 where
  toFun x := (a * b - b * a) * x - x * (a * b - b * a) - (3 : ℝ) • associator a b x
  map_add' x y := by simp only [associator_apply, mul_add, add_mul, smul_sub, smul_add]; abel
  map_smul' r x := by
    simp only [associator_apply, mul_smul_comm, smul_mul_assoc, RingHom.id_apply, smul_sub]; module

private lemma octDerMap_mem (a b : 𝕆) : octDerMap a b ∈ octDerSubmodule := by
  intro x y
  have sL (p q r : 𝕆) : associator q p r = -associator p q r :=
    CayleyDickson.associator_swap_left p q r
  have sR (p q r : 𝕆) : associator p r q = -associator p q r :=
    CayleyDickson.associator_swap_right p q r
  have sC (p q r : 𝕆) : associator q r p = associator p q r := by rw [sR q p r, sL p q r, neg_neg]
  have sC' (p q r : 𝕆) : associator r p q = associator p q r := by rw [sC q r p, sC p q r]
  let T (p q r s : 𝕆) : 𝕆 := p * associator q r s + associator p q r * s -
    associator (p * q) r s + associator p (q * r) s - associator p q (r * s)
  have hT (p q r s : 𝕆) : T p q r s = 0 := by
    simp only [T, associator_apply, mul_sub, sub_mul]; abel
  let c : 𝕆 := a * b - b * a
  have hcm : (c * (x * y) - (x * y) * c) - ((c * x - x * c) * y) - (x * (c * y - y * c)) =
      (-3 : ℝ) • (associator (a * b) x y - associator (b * a) x y) := by
    rw [show (c * (x * y) - (x * y) * c) - ((c * x - x * c) * y) - (x * (c * y - y * c)) =
        -associator c x y + associator x c y - associator x y c by
      simp only [associator_apply, mul_sub, sub_mul]; abel, sL c x y, sC c x y,
      show associator c x y = associator (a * b) x y - associator (b * a) x y by
        simp only [c, associator_apply, sub_mul]; abel]; module
  have hS : (T a b x y + T a x b y) - (T b a x y + T b x a y) + (T x a b y - T x b a y) = 0 := by
    simp only [hT]; abel
  have h2 : (2 : ℝ) • (x * associator a b y + associator a b x * y -
      associator (a * b) x y + associator (b * a) x y - associator a b (x * y)) = 0 := by
    have hxb : associator x b a = -associator a b x := by rw [sL b x a, sC a b x]
    simp only [T, sR a b x, sL a b x, sC a b x, sC' a b x, hxb, sL b x y, sL a x y, sL a b y,
      sL a b (x * y), sL a x (b * y), sL b x (a * y), sL (b * x) a y, sL (x * b) a y,
      sL (a * x) b y, sL (x * a) b y, sL (a * b) x y, sL (b * a) x y, mul_neg, neg_mul] at hS
    linear_combination (norm := module) hS
  rw [show associator (a * b) x y - associator (b * a) x y =
      x * associator a b y + associator a b x * y - associator a b (x * y) by
    have h0 := (smul_eq_zero.mp h2).resolve_left (by norm_num : (2 : ℝ) ≠ 0)
    exact eq_of_sub_eq_zero (by rw [← neg_eq_zero.mpr h0]; abel)] at hcm
  change c * (x * y) - (x * y) * c - (3 : ℝ) • associator a b (x * y) =
    (c * x - x * c - (3 : ℝ) • associator a b x) * y +
    x * (c * y - y * c - (3 : ℝ) • associator a b y)
  have hg := congrArg (· + (c * x - x * c) * y + x * (c * y - y * c) +
    (3 : ℝ) • (associator a b x * y) + (3 : ℝ) • (x * associator a b y)) hcm
  simp only [smul_sub, smul_add, neg_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm] at hg ⊢
  exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr hg]; abel)

private lemma octDerMap_apply_im {a b x : 𝕆} (ha : a ∈ CayleyDickson.imaginary ℝ)
    (hb : b ∈ CayleyDickson.imaginary ℝ) (hx : x ∈ CayleyDickson.imaginary ℝ) :
    octDerMap a b x = (2 : ℝ) • CayleyDickson.cross x (CayleyDickson.cross a b) -
      (6 : ℝ) • (⟪b, x⟫_ℝ • a - ⟪a, x⟫_ℝ • b) := by
  rw [← octRe_eq_zero_iff, octRe_def] at ha hb hx
  change (a * b - b * a) * x - x * (a * b - b * a) - (3 : ℝ) • associator a b x = _
  ext <;> simp only [associator_apply, inner_oct_eq_re_mul_star, octRe_def,
    CayleyDickson.cross_apply, CayleyDickson.sub_fst, CayleyDickson.sub_snd, CayleyDickson.mul_fst,
    CayleyDickson.mul_snd, CayleyDickson.star_fst, CayleyDickson.star_snd, CayleyDickson.smul_fst,
    CayleyDickson.smul_snd, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
    Quaternion.imK_sub, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
    Quaternion.imK_neg, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
    Quaternion.imK_smul, smul_eq_mul, invOf_eq_inv, ha, hb, hx] <;> ring

private lemma octDer_sum_cross_eq_zero {D : Module.End ℝ 𝕆} (hD : D ∈ octDerSubmodule) :
    ∑ i : Fin 7, CayleyDickson.cross (stdImagBasis i).1 (D (stdImagBasis i).1) = 0 := by
  have him (k : Fin 7) : stdImagVec k ∈ CayleyDickson.imaginary ℝ := by
    rw [← stdImagBasis_apply_coe k]; exact (stdImagBasis k).2
  have hstdI (E : Module.End ℝ 𝕆) (hE : E ∈ octDerSubmodule) :
      ⟪stdI, ∑ i : Fin 7, CayleyDickson.cross (stdImagBasis i).1 (E (stdImagBasis i).1)⟫_ℝ = 0 := by
    have hp : CayleyDickson.cross stdI stdI = 0 ∧ CayleyDickson.cross stdI stdJ = stdK ∧
        CayleyDickson.cross stdI stdK = -stdJ ∧ CayleyDickson.cross stdI stdL = stdI * stdL ∧
        CayleyDickson.cross stdI (stdI * stdL) = -stdL ∧
        CayleyDickson.cross stdI (stdJ * stdL) = -(stdK * stdL) ∧
        CayleyDickson.cross stdI (stdK * stdL) = stdJ * stdL ∧
        (stdK * stdL) * star stdL = stdK ∧ star stdJ * (stdK * stdL) = stdI * stdL := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;>
        simp [CayleyDickson.cross_apply, stdI_def, stdJ_def, stdK_def, stdL_def,
          CayleyDickson.inl_def, CayleyDickson.doublingUnit_def, CayleyDickson.mul_fst,
          CayleyDickson.mul_snd, CayleyDickson.star_fst, CayleyDickson.star_snd] <;> norm_num
    rw [inner_sum, Finset.sum_congr rfl fun i _ ↦ inner_cross_cyclic
        (by simpa only [stdImagVec_def, Matrix.cons_val_zero] using him 0) (stdImagBasis i).2
        (octDer_mem_imaginary hE (stdImagBasis i).2), Fin.sum_univ_seven]
    simp only [stdImagBasis_apply_coe, stdImagVec_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.1, inner_zero_left, inner_neg_left, zero_add]
    have h1 := octDer_inner_skew hE
      (by simpa only [stdImagVec_def, Matrix.cons_val_one, Matrix.cons_val_zero] using him 1)
      (by simpa only [stdImagVec_def, Matrix.cons_val] using him 2)
    have h2 := octDer_inner_skew hE
      (by simpa only [stdImagVec_def, Matrix.cons_val] using him 3)
      (by simpa only [stdImagVec_def, Matrix.cons_val] using him 4)
    have h3 := octDer_inner_skew hE
      (by simpa only [stdImagVec_def, Matrix.cons_val] using him 5)
      (by simpa only [stdImagVec_def, Matrix.cons_val] using him 6)
    have hder : ⟪stdK * stdL, E (stdJ * stdL)⟫_ℝ = ⟪stdK, E stdJ⟫_ℝ + ⟪stdI * stdL, E stdL⟫_ℝ := by
      rw [hE stdJ stdL, inner_add_right, real_inner_comm (E stdJ * stdL) (stdK * stdL),
        inner_mul_right, hp.2.2.2.2.2.2.2.1, real_inner_comm stdK (E stdJ),
        real_inner_comm (stdJ * E stdL) (stdK * stdL), inner_mul_left,
        hp.2.2.2.2.2.2.2.2, real_inner_comm (stdI * stdL) (E stdL)]
    linarith [real_inner_comm (E stdJ) stdK, real_inner_comm (E stdL) (stdI * stdL),
      real_inner_comm (E (stdJ * stdL)) (stdK * stdL)]
  let s : 𝕆 := ∑ i : Fin 7, CayleyDickson.cross (stdImagBasis i).1 (D (stdImagBasis i).1)
  by_contra hs0
  have hu : ‖‖s‖⁻¹ • s‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hs0)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs0)]
  have hI0 : ‖(stdImagBasis 0 : 𝕆)‖ = 1 := stdImagBasis.orthonormal.1 0
  obtain ⟨γ, hγ⟩ := exists_aut_map_unit_imaginary
    (by simpa only [stdImagVec_def, Matrix.cons_val_zero] using him 0)
    (by simpa only [stdImagBasis_apply_coe, stdImagVec_def, Matrix.cons_val_zero] using hI0)
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ ↦ CayleyDickson.cross_mem_imaginary _ _))
    hu
  let D' := (toLinearIsometryEquiv γ⁻¹).toLinearMap ∘ₗ D ∘ₗ (toLinearIsometryEquiv γ).toLinearMap
  have hDa (z : 𝕆) : D' z = γ⁻¹ (D (γ z)) := by simp [D', toLinearIsometryEquiv_apply]
  have hD' : D' ∈ octDerSubmodule := fun x y ↦ by
    rw [hDa, hDa, hDa, map_mul γ, hD, map_add, map_mul γ⁻¹, map_mul γ⁻¹,
      show γ⁻¹ (γ x) = x from γ.left_inv x, show γ⁻¹ (γ y) = y from γ.left_inv y]
  have hconj : γ (∑ i : Fin 7, CayleyDickson.cross (stdImagBasis i).1 (D' (stdImagBasis i).1)) =
      s := by
    rw [map_sum, Finset.sum_congr rfl fun i _ ↦ by
      rw [map_cross, hDa, show γ (γ⁻¹ _) = _ from γ.right_inv _]]
    simpa only [OrthonormalBasis.map_apply, imaginaryIsometry_apply, LinearMap.mk₂_apply] using
      sum_bilin_onb (stdImagBasis.map (imaginaryIsometry γ)) stdImagBasis
        (LinearMap.mk₂ ℝ (fun x y ↦ CayleyDickson.cross x.1 (D y.1))
          (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp)
          (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp))
  have h0 : ⟪‖s‖⁻¹ • s, s⟫_ℝ = 0 := by
    rw [← hγ, ← hconj]
    have h := (toLinearIsometryEquiv γ).inner_map_map stdI
      (∑ i : Fin 7, CayleyDickson.cross (stdImagBasis i).1 (D' (stdImagBasis i).1))
    simp only [toLinearIsometryEquiv_apply] at h; rw [h]; exact hstdI D' hD'
  rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
    mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hs0)] at h0
  exact hs0 (norm_eq_zero.mp h0)

end OctonionCrossAndDer

/-! ### Endomorphism-to-tensor correspondence, $G_2$-components, and real spectrum -/

section TensorAndG2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ι : V ≃ₗᵢ[ℝ] Im𝕆)

/-- Right cross-product endomorphism $x \mapsto x \times s$ on $\mathrm{Im}\,\mathbb{O}$. -/
noncomputable def crossRightEnd (s : Im𝕆) : Im𝕆 →ₗ[ℝ] Im𝕆 where
  toFun x := ⟨CayleyDickson.cross x.1 s.1, CayleyDickson.cross_mem_imaginary x.1 s.1⟩
  map_add' x y := Subtype.ext (by simp [map_add])
  map_smul' r x := Subtype.ext (by simp)
/-- Coercion value of `crossRightEnd`. -/
@[simp, grind =] theorem crossRightEnd_apply_coe (s x : Im𝕆) :
    (crossRightEnd s x : 𝕆) = CayleyDickson.cross x.1 s.1 := (rfl)
/-- Skew-adjointness of `crossRightEnd s`. -/
theorem crossRightEnd_inner_skew (s x y : Im𝕆) :
    ⟪crossRightEnd s x, y⟫_ℝ = -⟪x, crossRightEnd s y⟫_ℝ := by
  change ⟪CayleyDickson.cross x.1 s.1, y.1⟫_ℝ = -⟪x.1, CayleyDickson.cross y.1 s.1⟫_ℝ
  rw [← inner_cross_cyclic x.2 s.2 y.2, CayleyDickson.cross_swap s.1 y.1, inner_neg_right, neg_neg]

/-- Endomorphism-to-tensor correspondence
$T \mapsto \sum_i (T \hat{e}_i) \otimes e_i \in \mathrm{Im}\,\mathbb{O} \otimes V \subset W$. -/
noncomputable def tensorOfEnd : (Im𝕆 →ₗ[ℝ] Im𝕆) →ₗ[ℝ] (𝕆 ⊗[ℝ] V) where
  toFun T := ∑ i : Fin 7, (T (stdImagBasis i)).1 ⊗ₜ[ℝ] ι.symm (stdImagBasis i)
  map_add' T₁ T₂ := by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
  map_smul' r T := by simp [TensorProduct.smul_tmul', Finset.smul_sum]
/-- Defining formula for `tensorOfEnd`. -/
theorem tensorOfEnd_def (T : Im𝕆 →ₗ[ℝ] Im𝕆) :
    tensorOfEnd ι T = ∑ i : Fin 7, (T (stdImagBasis i)).1 ⊗ₜ[ℝ] ι.symm (stdImagBasis i) := (rfl)
/-- Basis-independent formula for `tensorOfEnd` in any orthonormal basis of
$\mathrm{Im}\,\mathbb{O}$. -/
theorem tensorOfEnd_eq_sum_of_orthonormalBasis (e : OrthonormalBasis (Fin 7) ℝ Im𝕆)
    (T : Im𝕆 →ₗ[ℝ] Im𝕆) : tensorOfEnd ι T = ∑ i : Fin 7, (T (e i)).1 ⊗ₜ[ℝ] ι.symm (e i) :=
  sum_bilin_onb stdImagBasis e <| LinearMap.mk₂ ℝ (fun x y ↦ (T x).1 ⊗ₜ[ℝ] ι.symm y)
    (fun _ _ _ ↦ by simp [TensorProduct.add_tmul]) (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul'])
    (fun _ _ _ ↦ by simp [TensorProduct.tmul_add]) (fun _ _ _ ↦ by simp [TensorProduct.tmul_smul])
/-- Basis-independent formula for `tensorOfEnd` in any orthonormal basis of $V$. -/
theorem tensorOfEnd_eq_sum_of_orthonormalBasisV (e : OrthonormalBasis (Fin 7) ℝ V)
    (T : Im𝕆 →ₗ[ℝ] Im𝕆) : tensorOfEnd ι T = ∑ i : Fin 7, (T (ι (e i))).1 ⊗ₜ[ℝ] e i := by
  simpa [OrthonormalBasis.map_apply] using tensorOfEnd_eq_sum_of_orthonormalBasis ι (e.map ι) T
/-- Matrix element $\langle \mathrm{tensorOfEnd}(T), p \otimes v \rangle =
\langle T(\iota v), p \rangle$. -/
theorem inner_tensorOfEnd_tmul (T : Im𝕆 →ₗ[ℝ] Im𝕆) (p : 𝕆) (v : V) :
    ⟪tensorOfEnd ι T, p ⊗ₜ[ℝ] v⟫_ℝ = ⟪(T (ι v)).1, p⟫_ℝ := by
  rw [tensorOfEnd_def, sum_inner]
  have ht (i : Fin 7) : ⟪(T (stdImagBasis i)).1 ⊗ₜ[ℝ] ι.symm (stdImagBasis i), p ⊗ₜ[ℝ] v⟫_ℝ =
      ⟪(T (⟪stdImagBasis i, ι v⟫_ℝ • stdImagBasis i)).1, p⟫_ℝ := by
    rw [TensorProduct.inner_tmul, ι.symm.inner_map_eq_flip, LinearIsometryEquiv.symm_symm,
      mul_comm, ← real_inner_smul_left]; simp
  rw [Finset.sum_congr rfl fun i _ ↦ ht i, ← sum_inner, ← Submodule.coe_sum, ← map_sum,
    stdImagBasis.sum_repr' (ι v)]
/-- Frobenius inner product of `tensorOfEnd` images. -/
theorem inner_tensorOfEnd_tensorOfEnd (T₁ T₂ : Im𝕆 →ₗ[ℝ] Im𝕆) :
    ⟪tensorOfEnd ι T₁, tensorOfEnd ι T₂⟫_ℝ =
      ∑ i : Fin 7, ⟪T₁ (stdImagBasis i), T₂ (stdImagBasis i)⟫_ℝ := by
  conv_lhs => rw [tensorOfEnd_def ι T₂]
  rw [inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_tensorOfEnd_tmul, ι.apply_symm_apply]; rfl
/-- Injectivity of `tensorOfEnd`. -/
theorem tensorOfEnd_injective : Function.Injective (tensorOfEnd ι) := by
  intro T₁ T₂ h
  have hsum : ∑ i : Fin 7, ‖(T₁ - T₂) (stdImagBasis i)‖ ^ 2 = 0 := by
    have hn := congrArg (fun w ↦ ⟪w, w⟫_ℝ) (show tensorOfEnd ι (T₁ - T₂) = 0 by
      rw [map_sub (tensorOfEnd ι), h, sub_self])
    rw [inner_tensorOfEnd_tensorOfEnd, inner_zero_left] at hn
    simpa only [real_inner_self_eq_norm_sq] using hn
  refine LinearMap.ext fun x ↦ ?_; rw [← stdImagBasis.sum_repr' x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, map_smul]; congr 1
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ sq_nonneg _)).mp hsum i (Finset.mem_univ i))))
/-- $G_2$-equivariance of `tensorOfEnd`. -/
theorem g2Act_tensorOfEnd (γ : RingAut 𝕆) (T : Im𝕆 →ₗ[ℝ] Im𝕆) :
    g2Act ι γ (tensorOfEnd ι T) = tensorOfEnd ι
      ((imaginaryIsometry γ).toLinearMap ∘ₗ T ∘ₗ (imaginaryIsometry γ⁻¹).toLinearMap) := by
  conv_rhs => rw [tensorOfEnd_eq_sum_of_orthonormalBasis ι (stdImagBasis.map (imaginaryIsometry γ))]
  rw [tensorOfEnd_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [g2Act_tmul, OrthonormalBasis.map_apply]; congr 1
  · simp [imaginaryIsometry_apply, imaginaryIsometry_inv]
  · exact ι.injective (by simp [apply_g2ActV])

/-- Canonical $G_2$-invariant trace vector $\sum_i \hat{e}_i \otimes e_i \in W$. -/
noncomputable def g2TraceVec : 𝕆 ⊗[ℝ] V := tensorOfEnd ι LinearMap.id
/-- Defining formula for `g2TraceVec`. -/
theorem g2TraceVec_def : g2TraceVec ι = tensorOfEnd ι LinearMap.id := (rfl)
/-- Basis-independent formula $\sum_i \hat{e}_i \otimes e_i$ for `g2TraceVec`. -/
theorem g2TraceVec_eq_sum_of_orthonormalBasis (e : OrthonormalBasis (Fin 7) ℝ V) :
    g2TraceVec ι = ∑ i : Fin 7, (ι (e i)).1 ⊗ₜ[ℝ] e i :=
  tensorOfEnd_eq_sum_of_orthonormalBasisV ι e LinearMap.id
/-- Squared norm $\| \sum_i \hat{e}_i \otimes e_i \|^2 = 7$. -/
theorem norm_sq_g2TraceVec : ‖g2TraceVec ι‖ ^ 2 = 7 := by
  rw [← real_inner_self_eq_norm_sq, g2TraceVec_def, inner_tensorOfEnd_tensorOfEnd]
  simp [stdImagBasis.orthonormal.1]
/-- $G_2$-invariance of `g2TraceVec`. -/
theorem g2Act_g2TraceVec (γ : RingAut 𝕆) : g2Act ι γ (g2TraceVec ι) = g2TraceVec ι := by
  rw [g2TraceVec_def, g2Act_tensorOfEnd]; congr 1
  exact LinearMap.ext fun x ↦ Subtype.ext <| by simp [imaginaryIsometry_inv]

/-- Canonical $G_2$-equivariant embedding $V \to \Lambda^2_7 V \subset W$,
$u \mapsto \sum_i (\hat{e}_i \times \hat{u}) \otimes e_i$. -/
noncomputable def lambda27Embed : V →ₗ[ℝ] (𝕆 ⊗[ℝ] V) where
  toFun u := tensorOfEnd ι (crossRightEnd (ι u))
  map_add' u v := by
    rw [← map_add]; congr 1; exact LinearMap.ext fun x ↦ Subtype.ext <| by simp [map_add]
  map_smul' r u := by
    rw [← map_smul]; congr 1; exact LinearMap.ext fun x ↦ Subtype.ext <| by simp
/-- Formula for `lambda27Embed` in the standard imaginary basis. -/
theorem lambda27Embed_apply (u : V) : lambda27Embed ι u =
    ∑ i : Fin 7, CayleyDickson.cross (stdImagBasis i).1 (ι u).1 ⊗ₜ[ℝ] ι.symm (stdImagBasis i) :=
  (rfl)
/-- Basis-independent formula for `lambda27Embed` in any orthonormal basis of $V$. -/
theorem lambda27Embed_eq_sum_of_orthonormalBasis (e : OrthonormalBasis (Fin 7) ℝ V) (u : V) :
    lambda27Embed ι u = ∑ i : Fin 7, CayleyDickson.cross (ι (e i)).1 (ι u).1 ⊗ₜ[ℝ] e i :=
  tensorOfEnd_eq_sum_of_orthonormalBasisV ι e (crossRightEnd (ι u))
/-- Inner product $\langle \Lambda^2_7(u), \Lambda^2_7(v) \rangle = 6\langle u, v \rangle$. -/
theorem inner_lambda27Embed (u v : V) :
    ⟪lambda27Embed ι u, lambda27Embed ι v⟫_ℝ = 6 * ⟪u, v⟫_ℝ := by
  change ⟪tensorOfEnd ι (crossRightEnd (ι u)), tensorOfEnd ι (crossRightEnd (ι v))⟫_ℝ = _
  rw [inner_tensorOfEnd_tensorOfEnd]
  have ht (i : Fin 7) :
      ⟪crossRightEnd (ι u) (stdImagBasis i), crossRightEnd (ι v) (stdImagBasis i)⟫_ℝ =
        -⟪CayleyDickson.cross (stdImagBasis i).1
          (CayleyDickson.cross (stdImagBasis i).1 (ι u).1), (ι v).1⟫_ℝ := by
    change ⟪CayleyDickson.cross (stdImagBasis i).1 (ι u).1,
      CayleyDickson.cross (stdImagBasis i).1 (ι v).1⟫_ℝ = _
    rw [inner_cross_cyclic (CayleyDickson.cross_mem_imaginary _ _) (stdImagBasis i).2 (ι v).2,
      CayleyDickson.cross_swap (CayleyDickson.cross (stdImagBasis i).1 (ι u).1) (stdImagBasis i).1,
      inner_neg_left, neg_neg]
  simp_rw [ht, Finset.sum_neg_distrib, ← sum_inner, sum_cross_cross_of_im (ι u).2 stdImagBasis,
    inner_smul_left, RCLike.conj_to_real]
  linarith [show ⟪(ι u).1, (ι v).1⟫_ℝ = ⟪u, v⟫_ℝ from ι.inner_map_map u v]
/-- Squared norm $\|\Lambda^2_7(u)\|^2 = 6\|u\|^2$. -/
theorem norm_sq_lambda27Embed (u : V) : ‖lambda27Embed ι u‖ ^ 2 = 6 * ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_lambda27Embed, real_inner_self_eq_norm_sq]
/-- $G_2$-equivariance of `lambda27Embed`. -/
theorem g2Act_lambda27Embed (γ : RingAut 𝕆) (u : V) :
    g2Act ι γ (lambda27Embed ι u) = lambda27Embed ι (g2ActV ι γ u) := by
  change g2Act ι γ (tensorOfEnd ι (crossRightEnd (ι u))) =
    tensorOfEnd ι (crossRightEnd (ι (g2ActV ι γ u)))
  rw [g2Act_tensorOfEnd]; congr 1
  exact LinearMap.ext fun x ↦ Subtype.ext <| by
    simp [crossRightEnd, imaginaryIsometry_apply, map_cross]

private lemma toMatrix_apply_eq_inner (T : Im𝕆 →ₗ[ℝ] Im𝕆) (i j : Fin 7) :
    LinearMap.toMatrix stdImagBasis.toBasis stdImagBasis.toBasis T i j =
      ⟪stdImagBasis i, T (stdImagBasis j)⟫_ℝ := by
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]

private lemma sum_tmul_repr (p : 𝕆) (x : Im𝕆) :
    ∑ i : Fin 7, (⟪(stdImagBasis i).1, x.1⟫_ℝ • p) ⊗ₜ[ℝ] ι.symm (stdImagBasis i) =
      p ⊗ₜ[ℝ] ι.symm x := by
  simp_rw [TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, ← map_smul, ← map_sum]
  congr 1; exact congrArg ι.symm (stdImagBasis.sum_repr' x)

private lemma structureOp_tensorOfEnd_eq_sum (T : Im𝕆 →ₗ[ℝ] Im𝕆) :
    structureOp ι (tensorOfEnd ι T) = ∑ i : Fin 7,
      (∑ j : Fin 7, ∑ k : Fin 7, ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ •
        (((stdImagBasis i).1 * (stdImagBasis j).1) * (stdImagBasis k).1)) ⊗ₜ[ℝ]
          ι.symm (stdImagBasis i) := by
  rw [tensorOfEnd_def, map_sum]
  have hterm (j : Fin 7) :
      structureOp ι ((T (stdImagBasis j)).1 ⊗ₜ[ℝ] ι.symm (stdImagBasis j)) =
        ∑ i : Fin 7, (((stdImagBasis i).1 * (stdImagBasis j).1) * (T (stdImagBasis j)).1) ⊗ₜ[ℝ]
          ι.symm (stdImagBasis i) := by
    rw [structureOp_tmul_of_orthonormalBasis ι (stdImagBasis.map ι.symm)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [OrthonormalBasis.map_apply, ι.apply_symm_apply, ι.apply_symm_apply]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← TensorProduct.sum_tmul]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_lhs => rw [← stdImagBasis.sum_repr' (T (stdImagBasis j))]
  simp only [Submodule.coe_sum, SetLike.val_smul, Finset.mul_sum, mul_smul_comm]

private lemma double_sum_symm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : Im𝕆 →ₗ[ℝ] Im𝕆) (s : ℝ) (f : Fin 7 → Fin 7 → E)
    (hs : ∀ j k, ⟪stdImagBasis j, T (stdImagBasis k)⟫_ℝ =
      s * ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ) :
    (2 : ℝ) • ∑ j : Fin 7, ∑ k : Fin 7, ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ • f j k =
      ∑ j : Fin 7, ∑ k : Fin 7, ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ • (f j k + s • f k j) := by
  have hsw : ∑ j : Fin 7, ∑ k : Fin 7, ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ • f j k =
      ∑ j : Fin 7, ∑ k : Fin 7, ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ • (s • f k j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [hs j k, smul_smul, mul_comm]
  rw [two_smul]; conv_lhs => arg 2; rw [hsw]
  simp_rw [← Finset.sum_add_distrib, ← smul_add]

private lemma sum_inner_cross_val (T : Im𝕆 →ₗ[ℝ] Im𝕆) :
    ∑ j : Fin 7, ∑ k : Fin 7, ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ •
      CayleyDickson.cross (stdImagBasis j).1 (stdImagBasis k).1 =
    ∑ j : Fin 7, CayleyDickson.cross (stdImagBasis j).1 (T (stdImagBasis j)).1 :=
  Finset.sum_congr rfl fun j _ ↦ by
    conv_rhs => rw [← stdImagBasis.sum_repr' (T (stdImagBasis j))]
    simp only [Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul]

private lemma sum_inner_T_eval (T : Im𝕆 →ₗ[ℝ] Im𝕆) (x : Im𝕆) :
    ∑ j : Fin 7, ∑ k : Fin 7, (⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ * ⟪stdImagBasis j, x⟫_ℝ) •
      (stdImagBasis k).1 = (T x).1 := by
  have h1 : ∑ j : Fin 7, ∑ k : Fin 7,
      (⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ * ⟪stdImagBasis j, x⟫_ℝ) • (stdImagBasis k).1 =
      ∑ k : Fin 7, ⟪stdImagBasis k, T (∑ j : Fin 7, ⟪stdImagBasis j, x⟫_ℝ • stdImagBasis j)⟫_ℝ •
        (stdImagBasis k).1 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_sum, inner_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, real_inner_smul_right (stdImagBasis k) (T (stdImagBasis j))
        ⟪stdImagBasis j, x⟫_ℝ, mul_comm]
  rw [h1, stdImagBasis.sum_repr' x]
  simpa [Submodule.coe_sum] using congrArg Subtype.val (stdImagBasis.sum_repr' (T x))

private lemma sum_inner_T_skew (T : Im𝕆 →ₗ[ℝ] Im𝕆) (hT : ∀ x y : Im𝕆, ⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ)
    (x : Im𝕆) : ∑ j : Fin 7, ∑ k : Fin 7,
      (⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ * ⟪stdImagBasis k, x⟫_ℝ) • (stdImagBasis j).1 =
    -(T x).1 := by
  have ht (j : Fin 7) : ∑ k : Fin 7,
      (⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ * ⟪stdImagBasis k, x⟫_ℝ) • (stdImagBasis j).1 =
      -(⟪stdImagBasis j, T x⟫_ℝ • (stdImagBasis j).1) := by
    rw [← Finset.sum_smul, ← neg_smul]; congr 1
    have h := stdImagBasis.sum_inner_mul_inner (T (stdImagBasis j)) x
    simp_rw [real_inner_comm (stdImagBasis _) (T (stdImagBasis j))] at h
    rw [h, hT]
  rw [Finset.sum_congr rfl fun j _ ↦ ht j, Finset.sum_neg_distrib]
  simpa [Submodule.coe_sum] using congrArg (fun z : Im𝕆 ↦ -z.1) (stdImagBasis.sum_repr' (T x))

/-- Action of $h$ on symmetric tensors: $h(\mathrm{tensorOfEnd}(T)) = -\mathrm{tr}(T)\,\Omega$. -/
theorem structureOp_tensorOfEnd_of_isSymmetric {T : Im𝕆 →ₗ[ℝ] Im𝕆} (hT : T.IsSymmetric) :
    structureOp ι (tensorOfEnd ι T) = (-LinearMap.trace ℝ Im𝕆 T) • g2TraceVec ι := by
  rw [structureOp_tensorOfEnd_eq_sum, g2TraceVec_def, tensorOfEnd_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TensorProduct.smul_tmul']; congr 1
  have h2 := double_sum_symm T 1
    (fun j k ↦ ((stdImagBasis i).1 * (stdImagBasis j).1) * (stdImagBasis k).1) fun j k ↦ by
      rw [one_mul, real_inner_comm (T (stdImagBasis k)) (stdImagBasis j), hT _ _]
  simp only [one_smul, mul_mul_add_mul_mul_im (stdImagBasis _).2 (stdImagBasis _).2] at h2
  have ho (j k : Fin 7) : ⟪(stdImagBasis j).1, (stdImagBasis k).1⟫_ℝ = if j = k then 1 else 0 :=
    orthonormal_iff_ite.mp stdImagBasis.orthonormal j k
  simp_rw [ho, smul_smul, ← Finset.sum_smul] at h2
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h2
  rw [show ∑ x : Fin 7, ⟪stdImagBasis x, T (stdImagBasis x)⟫_ℝ * -2 =
      -2 * LinearMap.trace ℝ Im𝕆 T by
    rw [LinearMap.trace_eq_matrix_trace ℝ stdImagBasis.toBasis T, Matrix.trace, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.diag_apply, toMatrix_apply_eq_inner, mul_comm]] at h2
  linear_combination (norm := module) (1 / 2 : ℝ) • h2

/-- Action of $h$ on skew-adjoint tensors. -/
theorem structureOp_tensorOfEnd_of_skew {T : Im𝕆 →ₗ[ℝ] Im𝕆}
    (hT : ∀ x y : Im𝕆, ⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ) :
    let s : Im𝕆 := ⟨∑ j : Fin 7, CayleyDickson.cross (stdImagBasis j).1 (T (stdImagBasis j)).1,
      Submodule.sum_mem _ fun _ _ ↦ CayleyDickson.cross_mem_imaginary _ _⟩
    structureOp ι (tensorOfEnd ι T) =
      -((1 : 𝕆) ⊗ₜ[ℝ] ι.symm s) - (4 : ℝ) • tensorOfEnd ι T - lambda27Embed ι (ι.symm s) := by
  intro s; rw [structureOp_tensorOfEnd_eq_sum]
  have hcoef (i : Fin 7) : ∑ j : Fin 7, ∑ k : Fin 7, ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ •
      (((stdImagBasis i).1 * (stdImagBasis j).1) * (stdImagBasis k).1) =
      -(⟪(stdImagBasis i).1, s.1⟫_ℝ • (1 : 𝕆)) - CayleyDickson.cross (stdImagBasis i).1 s.1 -
        (4 : ℝ) • (T (stdImagBasis i)).1 := by
    have h2 := double_sum_symm T (-1)
      (fun j k ↦ ((stdImagBasis i).1 * (stdImagBasis j).1) * (stdImagBasis k).1) fun j k ↦ by
        rw [real_inner_comm, hT (stdImagBasis k) (stdImagBasis j)]; ring
    simp only [neg_smul, one_smul, ← sub_eq_add_neg,
      mul_mul_sub_mul_mul_im (stdImagBasis i).2 (stdImagBasis _).2 (stdImagBasis _).2] at h2
    simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h2
    have h1 : ∑ j : Fin 7, ∑ k : Fin 7, ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ •
        ((-2 * ⟪(stdImagBasis i).1, CayleyDickson.cross (stdImagBasis j).1 (stdImagBasis k).1⟫_ℝ) •
          (1 : 𝕆)) = (-2 * ⟪(stdImagBasis i).1, s.1⟫_ℝ) • (1 : 𝕆) := by
      simp_rw [smul_smul, ← Finset.sum_smul]; congr 1
      calc ∑ j : Fin 7, ∑ k : Fin 7,
            ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ *
              (-2 * ⟪(stdImagBasis i).1,
                CayleyDickson.cross (stdImagBasis j).1 (stdImagBasis k).1⟫_ℝ)
        _ = -2 * ∑ j : Fin 7, ∑ k : Fin 7,
              ⟪(stdImagBasis i).1, ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ •
                CayleyDickson.cross (stdImagBasis j).1 (stdImagBasis k).1⟫_ℝ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [real_inner_smul_right]; ring
        _ = -2 * ⟪(stdImagBasis i).1, s.1⟫_ℝ := by
            simp_rw [← inner_sum]; rw [sum_inner_cross_val]
    have h2' : ∑ j : Fin 7, ∑ k : Fin 7, ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ •
        ((2 : ℝ) • CayleyDickson.cross (stdImagBasis i).1 (CayleyDickson.cross (stdImagBasis j).1
          (stdImagBasis k).1)) = (2 : ℝ) • CayleyDickson.cross (stdImagBasis i).1 s.1 := by
      calc ∑ j : Fin 7, ∑ k : Fin 7, ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ •
            ((2 : ℝ) • CayleyDickson.cross (stdImagBasis i).1
              (CayleyDickson.cross (stdImagBasis j).1 (stdImagBasis k).1))
        _ = (2 : ℝ) • CayleyDickson.cross (stdImagBasis i).1
              (∑ j : Fin 7, ∑ k : Fin 7, ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ •
                CayleyDickson.cross (stdImagBasis j).1 (stdImagBasis k).1) := by
            simp_rw [smul_comm _ (2 : ℝ), ← Finset.smul_sum, map_sum, map_smul]
        _ = (2 : ℝ) • CayleyDickson.cross (stdImagBasis i).1 s.1 := by
            rw [sum_inner_cross_val]
    have h3 : ∑ j : Fin 7, ∑ k : Fin 7, ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ •
        ((4 * ⟪(stdImagBasis k).1, (stdImagBasis i).1⟫_ℝ) • (stdImagBasis j).1) =
        (-4 : ℝ) • (T (stdImagBasis i)).1 := by
      have h3' : ∑ j : Fin 7, ∑ k : Fin 7, ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ •
          ((4 * ⟪(stdImagBasis k).1, (stdImagBasis i).1⟫_ℝ) • (stdImagBasis j).1) =
          (4 : ℝ) • ∑ j : Fin 7, ∑ k : Fin 7,
            (⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ * ⟪stdImagBasis k, stdImagBasis i⟫_ℝ) •
              (stdImagBasis j).1 := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        change ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ •
            ((4 * ⟪stdImagBasis k, stdImagBasis i⟫_ℝ) • (stdImagBasis j).1) = _
        rw [smul_smul, smul_smul]; congr 1; ring
      rw [h3', sum_inner_T_skew T hT (stdImagBasis i), smul_neg, neg_smul]
    have h4 : ∑ j : Fin 7, ∑ k : Fin 7, ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ •
        ((4 * ⟪(stdImagBasis j).1, (stdImagBasis i).1⟫_ℝ) • (stdImagBasis k).1) =
        (4 : ℝ) • (T (stdImagBasis i)).1 := by
      have h4' : ∑ j : Fin 7, ∑ k : Fin 7, ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ •
          ((4 * ⟪(stdImagBasis j).1, (stdImagBasis i).1⟫_ℝ) • (stdImagBasis k).1) =
          (4 : ℝ) • ∑ j : Fin 7, ∑ k : Fin 7,
            (⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ * ⟪stdImagBasis j, stdImagBasis i⟫_ℝ) •
              (stdImagBasis k).1 := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        change ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ •
            ((4 * ⟪stdImagBasis j, stdImagBasis i⟫_ℝ) • (stdImagBasis k).1) = _
        rw [smul_smul, smul_smul]; congr 1; ring
      rw [h4', sum_inner_T_eval T (stdImagBasis i)]
    rw [h1, h2', h3, h4] at h2; linear_combination (norm := module) (1 / 2 : ℝ) • h2
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [hcoef i]]
  simp only [TensorProduct.sub_tmul, TensorProduct.neg_tmul, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, sum_tmul_repr]
  have h4t : ∑ i : Fin 7, ((4 : ℝ) • (T (stdImagBasis i)).1) ⊗ₜ[ℝ] ι.symm (stdImagBasis i) =
      (4 : ℝ) • tensorOfEnd ι T := by
    rw [tensorOfEnd_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (TensorProduct.smul_tmul' (4 : ℝ) _ _).symm
  rw [h4t, show ∑ i : Fin 7,
      CayleyDickson.cross (stdImagBasis i).1 s.1 ⊗ₜ[ℝ] ι.symm (stdImagBasis i) =
      lambda27Embed ι (ι.symm s) by rw [lambda27Embed_apply, ι.apply_symm_apply]]
  abel

/-- Eigenvalue $-7$ on `g2TraceVec`. -/
theorem structureOp_g2TraceVec : structureOp ι (g2TraceVec ι) = (-7 : ℝ) • g2TraceVec ι := by
  have htr : LinearMap.trace ℝ Im𝕆 (LinearMap.id : Im𝕆 →ₗ[ℝ] Im𝕆) = 7 := by
    rw [LinearMap.trace_id, CayleyDickson.finrank_imaginary ℝ]; norm_num
  have h := structureOp_tensorOfEnd_of_isSymmetric ι (T := LinearMap.id) (fun _ _ ↦ rfl)
  rwa [htr, ← g2TraceVec_def] at h
/-- Trivial $1$-dimensional $G_2$-component $\mathbf{1} = \mathbb{R}\sum_i \hat{e}_i \otimes e_i$.
-/
noncomputable def g2Comp1 : Submodule ℝ (𝕆 ⊗[ℝ] V) := Submodule.span ℝ {g2TraceVec ι}
/-- Action of $h$ on `g2Comp1`: $h(w) = -7 w$. -/
theorem structureOp_on_g2Comp1 {w : 𝕆 ⊗[ℝ] V} (hw : w ∈ g2Comp1 ι) :
    structureOp ι w = (-7 : ℝ) • w := by
  rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
  rw [map_smul, structureOp_g2TraceVec, smul_comm]
/-- $G_2$-invariance of `g2Comp1`. -/
theorem g2Act_mem_g2Comp1 (γ : RingAut 𝕆) {w : 𝕆 ⊗[ℝ] V} (hw : w ∈ g2Comp1 ι) :
    g2Act ι γ w ∈ g2Comp1 ι := by
  rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
  rw [map_smul, g2Act_g2TraceVec]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
/-- Dimension of `g2Comp1` is $1$. -/
theorem finrank_g2Comp1 : Module.finrank ℝ (g2Comp1 ι) = 1 :=
  finrank_span_singleton fun h0 ↦ by
    have h7 := norm_sq_g2TraceVec ι; rw [h0, norm_zero] at h7; norm_num at h7

/-- Real $7$-dimensional $G_2$-component $1 \otimes V \subset W$. -/
noncomputable def g2Comp7Real : Submodule ℝ (𝕆 ⊗[ℝ] V) :=
  LinearMap.range ((TensorProduct.mk ℝ 𝕆 V (1 : 𝕆)).comp ι.symm.toLinearMap)
/-- Membership characterization for `g2Comp7Real`. -/
@[simp, grind =] theorem mem_g2Comp7Real_iff {w : 𝕆 ⊗[ℝ] V} :
    w ∈ g2Comp7Real ι ↔ ∃ v : V, (1 : 𝕆) ⊗ₜ[ℝ] v = w :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨ι.symm x, hx⟩, fun ⟨v, hv⟩ ↦ ⟨ι v, by simpa using hv⟩⟩
/-- $G_2$-invariance of `g2Comp7Real`. -/
theorem g2Act_mem_g2Comp7Real (γ : RingAut 𝕆) {w : 𝕆 ⊗[ℝ] V} (hw : w ∈ g2Comp7Real ι) :
    g2Act ι γ w ∈ g2Comp7Real ι := by
  rcases (mem_g2Comp7Real_iff ι).mp hw with ⟨v, rfl⟩
  exact (mem_g2Comp7Real_iff ι).mpr ⟨g2ActV ι γ v, by simp [map_one]⟩
/-- Dimension of `g2Comp7Real` is $7$. -/
theorem finrank_g2Comp7Real : Module.finrank ℝ (g2Comp7Real ι) = 7 := by
  have hinj : Function.Injective ((TensorProduct.mk ℝ 𝕆 V (1 : 𝕆)).comp ι.symm.toLinearMap) :=
    fun x y h ↦ ι.symm.injective <| sub_eq_zero.mp <| norm_eq_zero.mp <| by
      have h' : (1 : 𝕆) ⊗ₜ[ℝ] ι.symm x = (1 : 𝕆) ⊗ₜ[ℝ] ι.symm y := h
      have h0 : ‖(1 : 𝕆) ⊗ₜ[ℝ] (ι.symm x - ι.symm y)‖ = 0 := by
        rw [TensorProduct.tmul_sub, sub_eq_zero.mpr h', norm_zero]
      rwa [TensorProduct.norm_tmul, norm_one, one_mul] at h0
  rw [g2Comp7Real, LinearMap.finrank_range_of_inj hinj, CayleyDickson.finrank_imaginary]

/-- Action of $h$ on $1 \otimes u$: $h(1 \otimes u) = -(1 \otimes u) + \Lambda^2_7(u)$. -/
theorem structureOp_one_tmul (u : V) :
    structureOp ι ((1 : 𝕆) ⊗ₜ[ℝ] u) = -((1 : 𝕆) ⊗ₜ[ℝ] u) + lambda27Embed ι u := by
  rw [structureOp_tmul_of_orthonormalBasis ι (stdImagBasis.map ι.symm), lambda27Embed_apply]
  have ht (i : Fin 7) :
      (((ι ((stdImagBasis.map ι.symm) i)).1 * (ι u).1) * 1) ⊗ₜ[ℝ] (stdImagBasis.map ι.symm) i =
        -((⟪(stdImagBasis i).1, (ι u).1⟫_ℝ • (1 : 𝕆)) ⊗ₜ[ℝ] ι.symm (stdImagBasis i)) +
        CayleyDickson.cross (stdImagBasis i).1 (ι u).1 ⊗ₜ[ℝ] ι.symm (stdImagBasis i) := by
    rw [OrthonormalBasis.map_apply, mul_one, ι.apply_symm_apply,
      mul_eq_neg_inner_smul_one_add_cross (stdImagBasis i).2 (ι u).2,
      TensorProduct.add_tmul, neg_smul, TensorProduct.neg_tmul]
  rw [Finset.sum_congr rfl fun i _ ↦ ht i, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    sum_tmul_repr, ι.symm_apply_apply]
/-- Action of $h$ on $\Lambda^2_7(u)$: $h(\Lambda^2_7(u)) = 6(1 \otimes u) + 2\Lambda^2_7(u)$. -/
theorem structureOp_lambda27Embed (u : V) : structureOp ι (lambda27Embed ι u) =
    (6 : ℝ) • ((1 : 𝕆) ⊗ₜ[ℝ] u) + (2 : ℝ) • lambda27Embed ι u := by
  change structureOp ι (tensorOfEnd ι (crossRightEnd (ι u))) = _
  rw [structureOp_tensorOfEnd_of_skew ι (crossRightEnd_inner_skew (ι u))]
  have hs : (⟨∑ j : Fin 7, CayleyDickson.cross (stdImagBasis j).1
      (crossRightEnd (ι u) (stdImagBasis j)).1,
      Submodule.sum_mem _ fun _ _ ↦ CayleyDickson.cross_mem_imaginary _ _⟩ : Im𝕆) =
      (-6 : ℝ) • ι u := Subtype.ext (sum_cross_cross_of_im (ι u).2 stdImagBasis)
  simp only [hs, map_smul, ι.symm_apply_apply, TensorProduct.tmul_smul]
  change -((-6 : ℝ) • ((1 : 𝕆) ⊗ₜ[ℝ] u)) - (4 : ℝ) • lambda27Embed ι u -
    (-6 : ℝ) • lambda27Embed ι u = _; module

/-- Imaginary $7$-dimensional $G_2$-component $\Lambda^2_7 V \subset W$. -/
noncomputable def g2Comp7Imag : Submodule ℝ (𝕆 ⊗[ℝ] V) := LinearMap.range (lambda27Embed ι)
/-- Dimension of `g2Comp7Imag` is $7$. -/
theorem finrank_g2Comp7Imag : Module.finrank ℝ (g2Comp7Imag ι) = 7 := by
  have hinj : Function.Injective (lambda27Embed ι) := fun u v h ↦ by
    have h0 : ‖lambda27Embed ι (u - v)‖ ^ 2 = 0 := by rw [map_sub, h, sub_self, norm_zero]; norm_num
    rw [norm_sq_lambda27Embed] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
  rw [g2Comp7Imag, LinearMap.finrank_range_of_inj hinj, finrank_eq_seven ι]
/-- $G_2$-invariance of `g2Comp7Imag`. -/
theorem g2Act_mem_g2Comp7Imag (γ : RingAut 𝕆) {w : 𝕆 ⊗[ℝ] V} (hw : w ∈ g2Comp7Imag ι) :
    g2Act ι γ w ∈ g2Comp7Imag ι := by
  rcases hw with ⟨u, rfl⟩; exact ⟨g2ActV ι γ u, (g2Act_lambda27Embed ι γ u).symm⟩
/-- Combined $14$-dimensional $\mathbf{7} \oplus \mathbf{7}$ component. -/
noncomputable def g2Comp7 : Submodule ℝ (𝕆 ⊗[ℝ] V) := g2Comp7Real ι ⊔ g2Comp7Imag ι
/-- Upper $7$-dimensional eigenspace of $h$ for $r_+$ inside $\mathbf{7} \oplus \mathbf{7}$. -/
noncomputable def g2Comp7Plus : Submodule ℝ (𝕆 ⊗[ℝ] V) :=
  LinearMap.range ((rPlus - 2) • TensorProduct.mk ℝ 𝕆 V (1 : 𝕆) + lambda27Embed ι)
/-- Lower $7$-dimensional eigenspace of $h$ for $r_-$ inside $\mathbf{7} \oplus \mathbf{7}$. -/
noncomputable def g2Comp7Minus : Submodule ℝ (𝕆 ⊗[ℝ] V) :=
  LinearMap.range ((rMinus - 2) • TensorProduct.mk ℝ 𝕆 V (1 : 𝕆) + lambda27Embed ι)

private lemma finrank_g2Comp7Branch (c : ℝ) :
    Module.finrank ℝ (LinearMap.range (c • TensorProduct.mk ℝ 𝕆 V (1 : 𝕆) + lambda27Embed ι)) =
      7 := by
  have hinj : Function.Injective (c • TensorProduct.mk ℝ 𝕆 V (1 : 𝕆) + lambda27Embed ι) :=
    fun u v h ↦ by
      have ho : ⟪(1 : 𝕆) ⊗ₜ[ℝ] (u - v), lambda27Embed ι (u - v)⟫_ℝ = 0 := by
        rw [real_inner_comm (lambda27Embed ι (u - v))]
        change ⟪tensorOfEnd ι (crossRightEnd (ι (u - v))), _⟫_ℝ = 0
        rw [inner_tensorOfEnd_tmul]
        exact mem_imaginary_iff_inner_one.mp (crossRightEnd (ι (u - v)) (ι (u - v))).2
      have hz : c • ((1 : 𝕆) ⊗ₜ[ℝ] (u - v)) + lambda27Embed ι (u - v) = 0 := by
        have h' : c • ((1 : 𝕆) ⊗ₜ[ℝ] u) + lambda27Embed ι u =
            c • ((1 : 𝕆) ⊗ₜ[ℝ] v) + lambda27Embed ι v := h
        rw [TensorProduct.tmul_sub, map_sub, smul_sub]
        linear_combination (norm := module) h'
      have h0 : ‖c • ((1 : 𝕆) ⊗ₜ[ℝ] (u - v)) + lambda27Embed ι (u - v)‖ ^ 2 = 0 := by
        rw [hz, norm_zero]; norm_num
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, TensorProduct.norm_tmul,
        norm_one, one_mul, norm_sq_lambda27Embed,
        real_inner_smul_left ((1 : 𝕆) ⊗ₜ[ℝ] (u - v)) (lambda27Embed ι (u - v)) c, ho] at h0
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg c])))
  rw [LinearMap.finrank_range_of_inj hinj, finrank_eq_seven ι]
private lemma structureOp_on_g2Comp7Branch {r : ℝ} (hr : r ^ 2 = r + 8) {w : 𝕆 ⊗[ℝ] V}
    (hw : w ∈ LinearMap.range ((r - 2) • TensorProduct.mk ℝ 𝕆 V (1 : 𝕆) + lambda27Embed ι)) :
    structureOp ι w = r • w := by
  rcases hw with ⟨u, rfl⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, TensorProduct.mk_apply, map_add, map_smul,
    structureOp_one_tmul, structureOp_lambda27Embed]
  rw [smul_add, smul_add, smul_neg, smul_smul, show r * (r - 2) = -(r - 2) + 6 by linarith]; module
/-- Dimension of `g2Comp7Plus` is $7$. -/
theorem finrank_g2Comp7Plus : Module.finrank ℝ (g2Comp7Plus ι) = 7 := finrank_g2Comp7Branch ι _
/-- Dimension of `g2Comp7Minus` is $7$. -/
theorem finrank_g2Comp7Minus : Module.finrank ℝ (g2Comp7Minus ι) = 7 := finrank_g2Comp7Branch ι _
/-- Action of $h$ on `g2Comp7Plus`: $h(w) = r_+ w$. -/
theorem structureOp_on_g2Comp7Plus {w : 𝕆 ⊗[ℝ] V} (hw : w ∈ g2Comp7Plus ι) :
    structureOp ι w = rPlus • w := structureOp_on_g2Comp7Branch ι rPlus_sq hw
/-- Action of $h$ on `g2Comp7Minus`: $h(w) = r_- w$. -/
theorem structureOp_on_g2Comp7Minus {w : 𝕆 ⊗[ℝ] V} (hw : w ∈ g2Comp7Minus ι) :
    structureOp ι w = rMinus • w := structureOp_on_g2Comp7Branch ι rMinus_sq hw
/-- Decomposition $\mathbf{7} \oplus \mathbf{7} = E_{r_+} \oplus E_{r_-}$. -/
theorem g2Comp7Plus_sup_g2Comp7Minus : g2Comp7Plus ι ⊔ g2Comp7Minus ι = g2Comp7 ι := by
  have := finiteDimensional_of_iso ι
  have hle : g2Comp7Plus ι ⊔ g2Comp7Minus ι ≤ g2Comp7 ι :=
    sup_le (fun _ ⟨u, hu⟩ ↦ hu ▸ Submodule.add_mem _ (Submodule.mem_sup_left
      ((mem_g2Comp7Real_iff ι).mpr ⟨(rPlus - 2) • u, by simp⟩)) (Submodule.mem_sup_right ⟨u, rfl⟩))
      (fun _ ⟨u, hu⟩ ↦ hu ▸ Submodule.add_mem _ (Submodule.mem_sup_left
        ((mem_g2Comp7Real_iff ι).mpr ⟨(rMinus - 2) • u, by simp⟩))
        (Submodule.mem_sup_right ⟨u, rfl⟩))
  have hd : Disjoint (g2Comp7Plus ι) (g2Comp7Minus ι) :=
    Submodule.disjoint_def.mpr fun x hp hm ↦ (smul_eq_zero.mp (by
      rw [sub_smul rPlus rMinus x,
        (structureOp_on_g2Comp7Plus ι hp).symm.trans (structureOp_on_g2Comp7Minus ι hm),
        sub_self])).resolve_left (sub_ne_zero.mpr rMinus_lt_rPlus.ne')
  have hp := Submodule.finrank_sup_add_finrank_inf_eq (g2Comp7Plus ι) (g2Comp7Minus ι)
  rw [hd.eq_bot, finrank_bot, add_zero, finrank_g2Comp7Plus, finrank_g2Comp7Minus] at hp
  have h7 := Submodule.finrank_sup_add_finrank_inf_eq (g2Comp7Real ι) (g2Comp7Imag ι)
  rw [finrank_g2Comp7Real, finrank_g2Comp7Imag] at h7
  exact Submodule.eq_of_le_of_finrank_le hle <| by
    change Module.finrank ℝ ↥(g2Comp7Real ι ⊔ g2Comp7Imag ι) ≤ _; omega

private def symEndSubmodule : Submodule ℝ (Im𝕆 →ₗ[ℝ] Im𝕆) where
  carrier := {T | T.IsSymmetric}
  zero_mem' _ _ := by simp
  add_mem' h₁ h₂ x y := by
    simp only [Set.mem_ofPred_eq] at h₁ h₂
    simp only [LinearMap.add_apply, inner_add_left, inner_add_right, h₁ x y, h₂ x y]
  smul_mem' _ {_} h x y := by
    simp only [Set.mem_ofPred_eq] at h
    simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real, h x y]
private def symTracelessEndSubmodule : Submodule ℝ (Im𝕆 →ₗ[ℝ] Im𝕆) where
  carrier := {T | T.IsSymmetric ∧ LinearMap.trace ℝ Im𝕆 T = 0}
  zero_mem' := ⟨fun _ _ ↦ by simp, map_zero _⟩
  add_mem' h₁ h₂ := ⟨symEndSubmodule.add_mem h₁.1 h₂.1, by rw [map_add, h₁.2, h₂.2, add_zero]⟩
  smul_mem' r {_} h := ⟨symEndSubmodule.smul_mem r h.1, by rw [map_smul, h.2, smul_zero]⟩
private def skewFreeEndSubmodule : Submodule ℝ (Im𝕆 →ₗ[ℝ] Im𝕆) where
  carrier := {T | (∀ x y : Im𝕆, ⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ) ∧
    ∑ i : Fin 7, CayleyDickson.cross (stdImagBasis i).1 (T (stdImagBasis i)).1 = 0}
  zero_mem' := ⟨fun _ _ ↦ by simp, by simp⟩
  add_mem' {T₁ T₂} h₁ h₂ := ⟨fun x y ↦ by
    simp only [LinearMap.add_apply, inner_add_left, inner_add_right, h₁.1 x y, h₂.1 x y]; ring, by
    change ∑ i : Fin 7, CayleyDickson.cross (stdImagBasis i).1 ((T₁ _).1 + (T₂ _).1) = 0
    simp_rw [map_add, Finset.sum_add_distrib]; rw [h₁.2, h₂.2, add_zero]⟩
  smul_mem' r {T} h := ⟨fun x y ↦ by
    simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      h.1 x y]; ring, by
    change ∑ i : Fin 7, CayleyDickson.cross (stdImagBasis i).1 (r • (T _).1) = 0
    simp_rw [map_smul, ← Finset.smul_sum]; rw [h.2, smul_zero]⟩

/-- $14$-dimensional $G_2$-component $\Lambda^2_{14} V \subset W$. -/
noncomputable def g2Comp14 : Submodule ℝ (𝕆 ⊗[ℝ] V) :=
  Submodule.map (tensorOfEnd ι) skewFreeEndSubmodule
/-- $27$-dimensional $G_2$-component $S^2_0 V \subset W$. -/
noncomputable def g2Comp27 : Submodule ℝ (𝕆 ⊗[ℝ] V) :=
  Submodule.map (tensorOfEnd ι) symTracelessEndSubmodule
/-- Membership characterization for `g2Comp27`. -/
theorem mem_g2Comp27_iff {w : 𝕆 ⊗[ℝ] V} : w ∈ g2Comp27 ι ↔ ∃ T : Im𝕆 →ₗ[ℝ] Im𝕆, T.IsSymmetric ∧
    LinearMap.trace ℝ Im𝕆 T = 0 ∧ w = tensorOfEnd ι T :=
  ⟨fun ⟨T, hT, h⟩ ↦ ⟨T, hT.1, hT.2, h.symm⟩, fun ⟨T, hS, hTr, h⟩ ↦ ⟨T, ⟨hS, hTr⟩, h.symm⟩⟩
/-- Symmetric traceless endomorphisms map into `g2Comp27`. -/
theorem tensorOfEnd_mem_g2Comp27 {T : Im𝕆 →ₗ[ℝ] Im𝕆} (hSym : T.IsSymmetric)
    (hTr : LinearMap.trace ℝ Im𝕆 T = 0) : tensorOfEnd ι T ∈ g2Comp27 ι := ⟨T, ⟨hSym, hTr⟩, rfl⟩
/-- Skew-adjoint cross-free endomorphisms map into `g2Comp14`. -/
theorem tensorOfEnd_mem_g2Comp14 {T : Im𝕆 →ₗ[ℝ] Im𝕆} (hSkew : ∀ x y : Im𝕆, ⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ)
    (hFree : ∑ i : Fin 7, CayleyDickson.cross (stdImagBasis i).1 (T (stdImagBasis i)).1 = 0) :
    tensorOfEnd ι T ∈ g2Comp14 ι := ⟨T, ⟨hSkew, hFree⟩, rfl⟩
/-- Every octonion derivation maps via `tensorOfEnd` into `g2Comp14`. -/
theorem octDer_tensorOfEnd_mem_g2Comp14 {D : Module.End ℝ 𝕆} (hD : D ∈ octDerSubmodule) :
    tensorOfEnd ι (octDerRestrict D hD) ∈ g2Comp14 ι :=
  tensorOfEnd_mem_g2Comp14 ι (fun x y ↦ octDer_inner_skew hD x.2 y.2) (octDer_sum_cross_eq_zero hD)

/-- Equivalence between `g2Comp14` and tensors of octonion derivations
$\mathrm{Der}(\mathbb{O})$. -/
theorem mem_g2Comp14_iff_exists_derivation {w : 𝕆 ⊗[ℝ] V} :
    w ∈ g2Comp14 ι ↔ ∃ (D : Module.End ℝ 𝕆) (hD : D ∈ octDerSubmodule),
      w = tensorOfEnd ι (octDerRestrict D hD) := by
  refine ⟨?_, fun ⟨D, hD, hw⟩ ↦ hw ▸ octDer_tensorOfEnd_mem_g2Comp14 ι hD⟩
  rintro ⟨T, ⟨hSkew, hFree⟩, rfl⟩
  let D : Module.End ℝ 𝕆 := (1 / 12 : ℝ) • ∑ j : Fin 7, ∑ k : Fin 7,
    ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ • octDerMap (stdImagBasis j).1 (stdImagBasis k).1
  have hD : D ∈ octDerSubmodule := Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ ↦
    Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (octDerMap_mem _ _))
  refine ⟨D, hD, congrArg (tensorOfEnd ι) <| LinearMap.ext fun x ↦ Subtype.ext ?_⟩
  simp only [octDerRestrict_apply_coe, D, LinearMap.smul_apply, LinearMap.sum_apply,
    octDerMap_apply_im (stdImagBasis _).2 (stdImagBasis _).2 x.2, smul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ j : Fin 7, ∑ k : Fin 7, ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ • ((2 : ℝ) •
      CayleyDickson.cross x.1 (CayleyDickson.cross (stdImagBasis j).1 (stdImagBasis k).1)) = 0 := by
    calc ∑ j : Fin 7, ∑ k : Fin 7, ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ • ((2 : ℝ) •
          CayleyDickson.cross x.1 (CayleyDickson.cross (stdImagBasis j).1 (stdImagBasis k).1))
      _ = (2 : ℝ) • CayleyDickson.cross x.1
            (∑ j : Fin 7, ∑ k : Fin 7, ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ •
              CayleyDickson.cross (stdImagBasis j).1 (stdImagBasis k).1) := by
          simp_rw [smul_comm _ (2 : ℝ), ← Finset.smul_sum, map_sum, map_smul]
      _ = 0 := by rw [sum_inner_cross_val, hFree, map_zero, smul_zero]
  have h2 : ∑ j : Fin 7, ∑ k : Fin 7, ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ • ((6 : ℝ) •
      (⟪(stdImagBasis k).1, x.1⟫_ℝ • (stdImagBasis j).1)) = (-6 : ℝ) • (T x).1 := by
    have h2' : ∑ j : Fin 7, ∑ k : Fin 7, ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ • ((6 : ℝ) •
        (⟪(stdImagBasis k).1, x.1⟫_ℝ • (stdImagBasis j).1)) =
        (6 : ℝ) • ∑ j : Fin 7, ∑ k : Fin 7,
          (⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ * ⟪stdImagBasis k, x⟫_ℝ) •
            (stdImagBasis j).1 := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ •
          ((6 : ℝ) • (⟪stdImagBasis k, x⟫_ℝ • (stdImagBasis j).1)) = _
      rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
    rw [h2', sum_inner_T_skew T hSkew x, smul_neg, neg_smul]
  have h3 : ∑ j : Fin 7, ∑ k : Fin 7, ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ • ((6 : ℝ) •
      (⟪(stdImagBasis j).1, x.1⟫_ℝ • (stdImagBasis k).1)) = (6 : ℝ) • (T x).1 := by
    have h3' : ∑ j : Fin 7, ∑ k : Fin 7, ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ • ((6 : ℝ) •
        (⟪(stdImagBasis j).1, x.1⟫_ℝ • (stdImagBasis k).1)) =
        (6 : ℝ) • ∑ j : Fin 7, ∑ k : Fin 7,
          (⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ * ⟪stdImagBasis j, x⟫_ℝ) •
            (stdImagBasis k).1 := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ⟪stdImagBasis k, T (stdImagBasis j)⟫_ℝ •
          ((6 : ℝ) • (⟪stdImagBasis j, x⟫_ℝ • (stdImagBasis k).1)) = _
      rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
    rw [h3', sum_inner_T_eval T x]
  rw [h1, h2, h3]; module

/-- Action of $h$ on `g2Comp14`: $h(w) = -4 w$. -/
theorem structureOp_on_g2Comp14 {w : 𝕆 ⊗[ℝ] V} (hw : w ∈ g2Comp14 ι) :
    structureOp ι w = (-4 : ℝ) • w := by
  rcases hw with ⟨T, ⟨hSkew, hFree⟩, rfl⟩; rw [structureOp_tensorOfEnd_of_skew ι hSkew]
  have hs0 : (⟨∑ j : Fin 7, CayleyDickson.cross (stdImagBasis j).1 (T (stdImagBasis j)).1,
      Submodule.sum_mem _ fun _ _ ↦ CayleyDickson.cross_mem_imaginary _ _⟩ : Im𝕆) = 0 :=
    Subtype.ext hFree
  change -((1 : 𝕆) ⊗ₜ[ℝ] ι.symm _) - (4 : ℝ) • tensorOfEnd ι T - lambda27Embed ι (ι.symm _) = _
  rw [hs0, map_zero, map_zero, TensorProduct.tmul_zero, neg_zero, zero_sub, sub_zero, neg_smul]
/-- Action of $h$ on `g2Comp27`: $h(w) = 0$. -/
theorem structureOp_on_g2Comp27 {w : 𝕆 ⊗[ℝ] V} (hw : w ∈ g2Comp27 ι) : structureOp ι w = 0 := by
  rcases hw with ⟨T, ⟨hSym, hTr⟩, rfl⟩
  rw [structureOp_tensorOfEnd_of_isSymmetric ι hSym, hTr, neg_zero, zero_smul]
/-- $G_2$-invariance of `g2Comp14`. -/
theorem g2Act_mem_g2Comp14 (γ : RingAut 𝕆) {w : 𝕆 ⊗[ℝ] V} (hw : w ∈ g2Comp14 ι) :
    g2Act ι γ w ∈ g2Comp14 ι := by
  rcases (mem_g2Comp14_iff_exists_derivation ι).mp hw with ⟨D, hD, rfl⟩
  let D' := (toLinearIsometryEquiv γ).toLinearMap ∘ₗ D ∘ₗ (toLinearIsometryEquiv γ⁻¹).toLinearMap
  have hDa (z : 𝕆) : D' z = γ (D (γ⁻¹ z)) := by simp [D', toLinearIsometryEquiv_apply]
  have hD' : D' ∈ octDerSubmodule := fun x y ↦ by
    rw [hDa, hDa, hDa, map_mul γ⁻¹, hD, map_add, map_mul γ, map_mul γ,
      show γ (γ⁻¹ x) = x from γ.right_inv x, show γ (γ⁻¹ y) = y from γ.right_inv y]
  rw [g2Act_tensorOfEnd, show (imaginaryIsometry γ).toLinearMap ∘ₗ octDerRestrict D hD ∘ₗ
      (imaginaryIsometry γ⁻¹).toLinearMap = octDerRestrict D' hD' from
    LinearMap.ext fun x ↦ Subtype.ext <| by simp [hDa, imaginaryIsometry_apply]]
  exact octDer_tensorOfEnd_mem_g2Comp14 ι hD'
/-- $G_2$-invariance of `g2Comp27`. -/
theorem g2Act_mem_g2Comp27 (γ : RingAut 𝕆) {w : 𝕆 ⊗[ℝ] V} (hw : w ∈ g2Comp27 ι) :
    g2Act ι γ w ∈ g2Comp27 ι := by
  rcases hw with ⟨T, ⟨hSym, hTr⟩, rfl⟩; rw [g2Act_tensorOfEnd]
  refine tensorOfEnd_mem_g2Comp27 ι (fun x y ↦ ?_) ?_
  · change ⟪imaginaryIsometry γ (T (imaginaryIsometry γ⁻¹ x)), y⟫_ℝ =
      ⟪x, imaginaryIsometry γ (T (imaginaryIsometry γ⁻¹ y))⟫_ℝ
    rw [← (imaginaryIsometry γ⁻¹).inner_map_map,
      show imaginaryIsometry γ⁻¹ (imaginaryIsometry γ (T (imaginaryIsometry γ⁻¹ x))) =
        T (imaginaryIsometry γ⁻¹ x) by simp [imaginaryIsometry_inv], hSym,
      ← (imaginaryIsometry γ).inner_map_map,
      show imaginaryIsometry γ (imaginaryIsometry γ⁻¹ x) = x by simp [imaginaryIsometry_inv]]
  · rw [show (imaginaryIsometry γ).toLinearMap ∘ₗ T ∘ₗ (imaginaryIsometry γ⁻¹).toLinearMap =
        (imaginaryIsometry γ).toLinearEquiv.conj T from LinearMap.ext fun x ↦ Subtype.ext <| by
      simp [LinearEquiv.conj_apply, imaginaryIsometry_inv, imaginaryIsometry_apply],
      LinearMap.trace_conj', hTr]

/-- Full $G_2$-isotypic decomposition
$W = \mathbf{1} \oplus (1 \otimes V) \oplus \Lambda^2_7 V \oplus \Lambda^2_{14} V \oplus S^2_0 V$.
-/
theorem g2Isotypic_sup_eq_top :
    g2Comp1 ι ⊔ g2Comp7Real ι ⊔ g2Comp7Imag ι ⊔ g2Comp14 ι ⊔ g2Comp27 ι = ⊤ := by
  let S := g2Comp1 ι ⊔ g2Comp7Real ι ⊔ g2Comp7Imag ι ⊔ g2Comp14 ι ⊔ g2Comp27 ι
  have hEnd (T : Im𝕆 →ₗ[ℝ] Im𝕆) : tensorOfEnd ι T ∈ S := by
    let A := (1 / 2 : ℝ) • (T + LinearMap.adjoint T)
    let B := (1 / 2 : ℝ) • (T - LinearMap.adjoint T)
    have hAs : A.IsSymmetric := fun x y ↦ by
      simp only [A, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left, inner_smul_right,
        inner_add_left, inner_add_right, RCLike.conj_to_real, LinearMap.adjoint_inner_left,
        LinearMap.adjoint_inner_right]; ring
    have hBs (x y : Im𝕆) : ⟪B x, y⟫_ℝ = -⟪x, B y⟫_ℝ := by
      simp only [B, LinearMap.smul_apply, LinearMap.sub_apply, inner_smul_left, inner_smul_right,
        inner_sub_left, inner_sub_right, RCLike.conj_to_real, LinearMap.adjoint_inner_left,
        LinearMap.adjoint_inner_right]; ring
    let c : ℝ := LinearMap.trace ℝ Im𝕆 A / 7
    let s : Im𝕆 := ⟨∑ i : Fin 7, CayleyDickson.cross (stdImagBasis i).1 (B (stdImagBasis i)).1,
      Submodule.sum_mem _ fun _ _ ↦ CayleyDickson.cross_mem_imaginary _ _⟩
    have hA1 : tensorOfEnd ι (c • LinearMap.id) ∈ g2Comp1 ι :=
      Submodule.mem_span_singleton.mpr ⟨c, (map_smul _ _ _).symm⟩
    have hA27 : tensorOfEnd ι (A - c • LinearMap.id) ∈ g2Comp27 ι :=
      tensorOfEnd_mem_g2Comp27 ι
        (fun x y ↦ by
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
            inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real, hAs x y])
        (by
          rw [map_sub (LinearMap.trace ℝ Im𝕆),
            map_smul (LinearMap.trace ℝ Im𝕆) c (LinearMap.id : Im𝕆 →ₗ[ℝ] Im𝕆),
            LinearMap.trace_id, CayleyDickson.finrank_imaginary ℝ]
          simp only [c, smul_eq_mul, Nat.cast_ofNat]; ring)
    have hB7 : tensorOfEnd ι (crossRightEnd ((-1 / 6 : ℝ) • s)) ∈ g2Comp7Imag ι :=
      ⟨ι.symm ((-1 / 6 : ℝ) • s), by
        change tensorOfEnd ι (crossRightEnd (ι (ι.symm ((-1 / 6 : ℝ) • s)))) = _
        rw [ι.apply_symm_apply]⟩
    have hB14 : tensorOfEnd ι (B - crossRightEnd ((-1 / 6 : ℝ) • s)) ∈ g2Comp14 ι :=
      tensorOfEnd_mem_g2Comp14 ι (fun x y ↦ by
        simp only [LinearMap.sub_apply, inner_sub_left, inner_sub_right, hBs x y,
          crossRightEnd_inner_skew]; ring) (by
        have hcr : ∑ i : Fin 7, CayleyDickson.cross (stdImagBasis i).1
            (crossRightEnd ((-1 / 6 : ℝ) • s) (stdImagBasis i)).1 = s.1 := by
          simp_rw [crossRightEnd_apply_coe, SetLike.val_smul, map_smul, ← Finset.smul_sum,
            sum_cross_cross_of_im s.2 stdImagBasis, smul_smul]; norm_num
        simp only [LinearMap.sub_apply, AddSubgroupClass.coe_sub, map_sub,
          Finset.sum_sub_distrib, hcr]; exact sub_self _)
    rw [show T = (c • LinearMap.id + (A - c • LinearMap.id)) +
        (crossRightEnd ((-1 / 6 : ℝ) • s) + (B - crossRightEnd ((-1 / 6 : ℝ) • s))) by
      simp only [A, B]; module, map_add, map_add, map_add]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_sup_left (Submodule.mem_sup_left hA1)))) (Submodule.mem_sup_right hA27))
      (Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_sup_right hB7))) (Submodule.mem_sup_left (Submodule.mem_sup_right hB14)))
  rw [Submodule.eq_top_iff']; intro w
  induction w using TensorProduct.inductionOn with
  | tmul p v =>
    rw [eq_octRe_add_octIm p, TensorProduct.add_tmul, TensorProduct.smul_tmul]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_sup_left (Submodule.mem_sup_right ((mem_g2Comp7Real_iff ι).mpr
        ⟨octRe p • v, rfl⟩))))) ?_
    let T : Im𝕆 →ₗ[ℝ] Im𝕆 :=
      { toFun := fun x ↦ ⟪x.1, (ι v).1⟫_ℝ • ⟨octIm p, octIm_mem_imaginary p⟩
        map_add' := fun _ _ ↦ by simp [inner_add_left, add_smul]
        map_smul' := fun _ _ ↦ by simp [inner_smul_left, smul_smul] }
    rw [show octIm p ⊗ₜ[ℝ] v = tensorOfEnd ι T by
      rw [tensorOfEnd_def, ← ι.symm_apply_apply v, ← sum_tmul_repr ι (octIm p) (ι v)]; rfl]
    exact hEnd T
  | add _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂

/-- Orthogonal eigenspace decomposition of $W$ for $h$. -/
theorem g2Eigenspaces_sup_eq_top :
    g2Comp1 ι ⊔ g2Comp14 ι ⊔ g2Comp27 ι ⊔ g2Comp7Minus ι ⊔ g2Comp7Plus ι = ⊤ := by
  have h7 := g2Comp7Plus_sup_g2Comp7Minus ι; rw [g2Comp7] at h7
  calc g2Comp1 ι ⊔ g2Comp14 ι ⊔ g2Comp27 ι ⊔ g2Comp7Minus ι ⊔ g2Comp7Plus ι
    _ = g2Comp1 ι ⊔ g2Comp14 ι ⊔ g2Comp27 ι ⊔ (g2Comp7Plus ι ⊔ g2Comp7Minus ι) := by ac_rfl
    _ = g2Comp1 ι ⊔ g2Comp7Real ι ⊔ g2Comp7Imag ι ⊔ g2Comp14 ι ⊔ g2Comp27 ι := by rw [h7]; ac_rfl
    _ = ⊤ := g2Isotypic_sup_eq_top ι

private noncomputable def eigSpace (k : Fin 5) : Submodule ℝ (𝕆 ⊗[ℝ] V) :=
  ![g2Comp1 ι, g2Comp14 ι, g2Comp27 ι, g2Comp7Minus ι, g2Comp7Plus ι] k
private noncomputable def eigVal : Fin 5 → ℝ := ![-7, -4, 0, rMinus, rPlus]

private lemma eigVal_injective : Function.Injective eigVal := by
  have hnd := real_eigenvalues_pairwise_ne
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [eigVal, eq_comm]

private lemma structureOp_on_eigSpace (k : Fin 5) {w : 𝕆 ⊗[ℝ] V} (hw : w ∈ eigSpace ι k) :
    structureOp ι w = eigVal k • w := by
  fin_cases k
  · exact structureOp_on_g2Comp1 ι hw
  · exact structureOp_on_g2Comp14 ι hw
  · simp [eigVal, structureOp_on_g2Comp27 ι hw]
  · exact structureOp_on_g2Comp7Minus ι hw
  · exact structureOp_on_g2Comp7Plus ι hw

private lemma eigSpace_orth {i j : Fin 5} (hij : i ≠ j) {x y : 𝕆 ⊗[ℝ] V}
    (hx : x ∈ eigSpace ι i) (hy : y ∈ eigSpace ι j) : ⟪x, y⟫_ℝ = 0 := by
  have hs := structureOp_isSymmetric ι x y
  rw [structureOp_on_eigSpace ι i hx, structureOp_on_eigSpace ι j hy,
    real_inner_smul_left x y (eigVal i), real_inner_smul_right x y (eigVal j)] at hs
  exact (mul_eq_zero.mp (by linarith : (eigVal i - eigVal j) * ⟪x, y⟫_ℝ = 0)).resolve_left
    (sub_ne_zero.mpr fun h ↦ hij (eigVal_injective h))

/-- Pairwise orthogonality of the five $G_2$-isotypic summands
$\mathbf{1}, 1 \otimes V, \Lambda^2_7 V, \Lambda^2_{14} V, S^2_0 V$. -/
theorem g2Isotypic_pairwise_orth {i j : Fin 5} (hij : i ≠ j) {x y : 𝕆 ⊗[ℝ] V}
    (hx : x ∈ ![g2Comp1 ι, g2Comp7Real ι, g2Comp7Imag ι, g2Comp14 ι, g2Comp27 ι] i)
    (hy : y ∈ ![g2Comp1 ι, g2Comp7Real ι, g2Comp7Imag ι, g2Comp14 ι, g2Comp27 ι] j) :
    ⟪x, y⟫_ℝ = 0 := by
  have h7 (k : Fin 5) (h3 : k ≠ 3) (h4 : k ≠ 4) {w z : 𝕆 ⊗[ℝ] V} (hw : w ∈ g2Comp7 ι)
      (hz : z ∈ eigSpace ι k) : ⟪w, z⟫_ℝ = 0 := by
    rw [← g2Comp7Plus_sup_g2Comp7Minus ι] at hw
    rcases Submodule.mem_sup.mp hw with ⟨a, ha, b, hb, rfl⟩
    rw [inner_add_left, eigSpace_orth ι h4.symm ha hz, eigSpace_orth ι h3.symm hb hz, add_zero]
  have hri {a b : 𝕆 ⊗[ℝ] V} (ha : a ∈ g2Comp7Real ι) (hb : b ∈ g2Comp7Imag ι) : ⟪a, b⟫_ℝ = 0 := by
    rcases (mem_g2Comp7Real_iff ι).mp ha with ⟨v, rfl⟩; rcases hb with ⟨u, rfl⟩
    rw [real_inner_comm (lambda27Embed ι u)]
    change ⟪tensorOfEnd ι (crossRightEnd (ι u)), (1 : 𝕆) ⊗ₜ[ℝ] v⟫_ℝ = 0
    rw [inner_tensorOfEnd_tmul]; exact mem_imaginary_iff_inner_one.mp (crossRightEnd (ι u) (ι v)).2
  have hlt : ∀ {a b : Fin 5}, a < b → ∀ {u v : 𝕆 ⊗[ℝ] V},
      u ∈ ![g2Comp1 ι, g2Comp7Real ι, g2Comp7Imag ι, g2Comp14 ι, g2Comp27 ι] a →
      v ∈ ![g2Comp1 ι, g2Comp7Real ι, g2Comp7Imag ι, g2Comp14 ι, g2Comp27 ι] b → ⟪u, v⟫_ℝ = 0 := by
    intro a b hab u v hu hv
    fin_cases a <;> fin_cases b
    all_goals first
      | exact absurd hab (by decide)
      | exact hri hu hv
      | (rw [real_inner_comm v u]
         exact h7 0 (by decide) (by decide) (Submodule.mem_sup_left hv) hu)
      | (rw [real_inner_comm v u]
         exact h7 0 (by decide) (by decide) (Submodule.mem_sup_right hv) hu)
      | exact h7 1 (by decide) (by decide) (Submodule.mem_sup_left hu) hv
      | exact h7 2 (by decide) (by decide) (Submodule.mem_sup_left hu) hv
      | exact h7 1 (by decide) (by decide) (Submodule.mem_sup_right hu) hv
      | exact h7 2 (by decide) (by decide) (Submodule.mem_sup_right hu) hv
      | exact eigSpace_orth ι (i := 0) (j := 1) (by decide) hu hv
      | exact eigSpace_orth ι (i := 0) (j := 2) (by decide) hu hv
      | exact eigSpace_orth ι (i := 1) (j := 2) (by decide) hu hv
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt h hx hy
  · rw [real_inner_comm y x]; exact hlt h hy hx

/-- Dimension of `g2Comp27` is $27$. -/
theorem finrank_g2Comp27 : Module.finrank ℝ (g2Comp27 ι) = 27 := by
  let M := LinearMap.toMatrix stdImagBasis.toBasis stdImagBasis.toBasis
  have hsym (T : Im𝕆 →ₗ[ℝ] Im𝕆) : T ∈ symEndSubmodule ↔ ∀ i j, M T j i = M T i j := by
    refine ⟨fun h i j ↦ by
      rw [toMatrix_apply_eq_inner, toMatrix_apply_eq_inner, real_inner_comm (T _), h _ _],
      fun h x y ↦ by
        have hLHS : ⟪T x, y⟫_ℝ = ∑ i : Fin 7, ∑ j : Fin 7,
            ⟪stdImagBasis i, x⟫_ℝ * ⟪stdImagBasis j, y⟫_ℝ *
              ⟪T (stdImagBasis i), stdImagBasis j⟫_ℝ := by
          conv_lhs => rw [← stdImagBasis.sum_repr' x, ← stdImagBasis.sum_repr' y]
          rw [map_sum, sum_inner]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, inner_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [real_inner_smul_left (T (stdImagBasis i)) _ ⟪stdImagBasis i, x⟫_ℝ,
            real_inner_smul_right (T (stdImagBasis i)) (stdImagBasis j) ⟪stdImagBasis j, y⟫_ℝ]
          ring
        have hRHS : ⟪x, T y⟫_ℝ = ∑ i : Fin 7, ∑ j : Fin 7,
            ⟪stdImagBasis i, x⟫_ℝ * ⟪stdImagBasis j, y⟫_ℝ *
              ⟪stdImagBasis i, T (stdImagBasis j)⟫_ℝ := by
          conv_lhs => rw [← stdImagBasis.sum_repr' x, ← stdImagBasis.sum_repr' y]
          rw [map_sum, sum_inner]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul,
            real_inner_smul_left (stdImagBasis i) _ ⟪stdImagBasis i, x⟫_ℝ,
            real_inner_smul_right (stdImagBasis i) (T (stdImagBasis j)) ⟪stdImagBasis j, y⟫_ℝ]
          ring
        rw [hLHS, hRHS]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hij : ⟪T (stdImagBasis i), stdImagBasis j⟫_ℝ =
            ⟪stdImagBasis i, T (stdImagBasis j)⟫_ℝ := by
          rw [real_inner_comm (stdImagBasis j), ← toMatrix_apply_eq_inner,
            ← toMatrix_apply_eq_inner, h i j]
        rw [hij]⟩
  let eSym : symEndSubmodule ≃ₗ[ℝ] ({p : Fin 7 × Fin 7 // p.1 ≤ p.2} → ℝ) :=
    { toFun := fun T p ↦ M T.1 p.1.1 p.1.2
      invFun := fun c ↦ ⟨M.symm (Matrix.of fun i j ↦
          if h : i ≤ j then c ⟨(i, j), h⟩ else c ⟨(j, i), le_of_lt (not_le.mp h)⟩),
        (hsym _).mpr fun i j ↦ by
          simp only [M.apply_symm_apply, Matrix.of_apply]
          by_cases h : j ≤ i
          · by_cases h' : i ≤ j
            · obtain rfl := le_antisymm h h'; simp
            · simp [h, h']
          · simp [h, le_of_lt (not_le.mp h)]⟩
      left_inv := fun T ↦ Subtype.ext <| M.injective <| by
        rw [M.apply_symm_apply]; ext i j; simp only [Matrix.of_apply]
        split_ifs with h
        · rfl
        · exact (hsym T.1).mp T.2 i j
      right_inv := fun c ↦ funext fun p ↦ by simp [M.apply_symm_apply, p.2]
      map_add' := fun _ _ ↦ by ext p; simp [map_add]
      map_smul' := fun _ _ ↦ by ext p; simp [map_smul] }
  have h28 : Module.finrank ℝ symEndSubmodule = 28 := by
    rw [eSym.finrank_eq, Module.finrank_pi, Fintype.card_of_subtype (Finset.univ.filter
      (fun p : Fin 7 × Fin 7 ↦ p.1 ≤ p.2)) (by simp)]; decide
  rw [g2Comp27, ← LinearMap.range_domRestrict,
    LinearMap.finrank_range_of_inj (fun _ _ h ↦ Subtype.ext (tensorOfEnd_injective ι h))]
  let trMap : symEndSubmodule →ₗ[ℝ] ℝ := (LinearMap.trace ℝ Im𝕆).comp symEndSubmodule.subtype
  have hsurj : Function.Surjective trMap := fun r ↦
    ⟨⟨(r / 7) • LinearMap.id, symEndSubmodule.smul_mem _ (fun _ _ ↦ rfl)⟩, by
      rw [LinearMap.comp_apply, Submodule.coe_subtype, map_smul, LinearMap.trace_id,
        CayleyDickson.finrank_imaginary ℝ]
      simp only [smul_eq_mul, Nat.cast_ofNat]; ring⟩
  have hker : Module.finrank ℝ (LinearMap.ker trMap) = Module.finrank ℝ symTracelessEndSubmodule :=
    LinearEquiv.finrank_eq
      { toFun := fun T ↦ ⟨T.1.1, T.1.2, T.2⟩, invFun := fun T ↦ ⟨⟨T.1, T.2.1⟩, T.2.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrank := LinearMap.finrank_range_add_finrank_ker
    (trMap.comp eSym.symm.toLinearMap)
  have hsurj' : Function.Surjective (trMap.comp eSym.symm.toLinearMap) :=
    hsurj.comp eSym.symm.surjective
  have hker' : Module.finrank ℝ (LinearMap.ker (trMap.comp eSym.symm.toLinearMap)) =
      Module.finrank ℝ (LinearMap.ker trMap) := by
    refine LinearEquiv.finrank_eq
      { toFun := fun x ↦ ⟨eSym.symm x.1, x.2⟩
        invFun := fun y ↦ ⟨eSym y.1, by simp⟩
        left_inv := fun x ↦ Subtype.ext (eSym.apply_symm_apply x.1)
        right_inv := fun y ↦ Subtype.ext (eSym.symm_apply_apply y.1)
        map_add' := fun _ _ ↦ Subtype.ext (map_add eSym.symm _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul eSym.symm _ _) }
  rw [LinearMap.range_eq_top.mpr hsurj', finrank_top, Module.finrank_self, hker', hker,
    ← eSym.finrank_eq, h28] at hrank
  omega

/-- Dimension of `g2Comp14` is $14$. -/
theorem finrank_g2Comp14 : Module.finrank ℝ (g2Comp14 ι) = 14 := by
  have := finiteDimensional_of_iso ι
  have hfs {A B : Submodule ℝ (𝕆 ⊗[ℝ] V)} (ho : ∀ x ∈ A, ∀ y ∈ B, ⟪x, y⟫_ℝ = 0) :
      Module.finrank ℝ ↥(A ⊔ B) = Module.finrank ℝ A + Module.finrank ℝ B := by
    have hd : Disjoint A B :=
      Submodule.disjoint_def.mpr fun x h1 h2 ↦ inner_self_eq_zero.mp (ho x h1 x h2)
    have h := Submodule.finrank_sup_add_finrank_inf_eq A B
    rwa [hd.eq_bot, finrank_bot, add_zero] at h
  have hsup {A B C : Submodule ℝ (𝕆 ⊗[ℝ] V)} (h1 : ∀ x ∈ A, ∀ z ∈ C, ⟪x, z⟫_ℝ = 0)
      (h2 : ∀ y ∈ B, ∀ z ∈ C, ⟪y, z⟫_ℝ = 0) : ∀ w ∈ A ⊔ B, ∀ z ∈ C, ⟪w, z⟫_ℝ = 0 :=
    fun _ hw z hz ↦ by
      rcases Submodule.mem_sup.mp hw with ⟨x, hx, y, hy, rfl⟩
      rw [inner_add_left, h1 x hx z hz, h2 y hy z hz, add_zero]
  have o (i j : Fin 5) (h : i ≠ j) : ∀ x ∈ eigSpace ι i, ∀ y ∈ eigSpace ι j, ⟪x, y⟫_ℝ = 0 :=
    fun _ hx _ hy ↦ eigSpace_orth ι h hx hy
  have htop : Module.finrank ℝ
      ↥(eigSpace ι 0 ⊔ eigSpace ι 1 ⊔ eigSpace ι 2 ⊔ eigSpace ι 3 ⊔ eigSpace ι 4) = 56 := by
    rw [show eigSpace ι 0 ⊔ eigSpace ι 1 ⊔ eigSpace ι 2 ⊔ eigSpace ι 3 ⊔ eigSpace ι 4 = ⊤ from
      g2Eigenspaces_sup_eq_top ι, finrank_top, finrank_spaceW ι]
  rw [hfs (hsup (hsup (hsup (o 0 4 (by decide)) (o 1 4 (by decide))) (o 2 4 (by decide)))
        (o 3 4 (by decide))),
      hfs (hsup (hsup (o 0 3 (by decide)) (o 1 3 (by decide))) (o 2 3 (by decide))),
      hfs (hsup (o 0 2 (by decide)) (o 1 2 (by decide))), hfs (o 0 1 (by decide))] at htop
  change Module.finrank ℝ (g2Comp1 ι) + Module.finrank ℝ (g2Comp14 ι) +
    Module.finrank ℝ (g2Comp27 ι) + Module.finrank ℝ (g2Comp7Minus ι) +
    Module.finrank ℝ (g2Comp7Plus ι) = 56 at htop
  rw [finrank_g2Comp1, finrank_g2Comp27, finrank_g2Comp7Minus, finrank_g2Comp7Plus] at htop; omega

private lemma ker_decomp_zero (μ : ℝ) {w : 𝕆 ⊗[ℝ] V} (hk : structureOp ι w - μ • w = 0) :
    ∃ f : Fin 5 → 𝕆 ⊗[ℝ] V, (∀ i, f i ∈ eigSpace ι i) ∧ w = ∑ i : Fin 5, f i ∧
      ∀ j : Fin 5, eigVal j ≠ μ → f j = 0 := by
  have hmem : w ∈ g2Comp1 ι ⊔ g2Comp14 ι ⊔ g2Comp27 ι ⊔ g2Comp7Minus ι ⊔ g2Comp7Plus ι := by
    rw [g2Eigenspaces_sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hmem with ⟨a, ha, w4, hw4, rfl⟩
  rcases Submodule.mem_sup.mp ha with ⟨b, hb, w3, hw3, rfl⟩
  rcases Submodule.mem_sup.mp hb with ⟨c, hc, w2, hw2, rfl⟩
  rcases Submodule.mem_sup.mp hc with ⟨w0, hw0, w1, hw1, rfl⟩
  let f : Fin 5 → 𝕆 ⊗[ℝ] V := ![w0, w1, w2, w3, w4]
  have hf (i : Fin 5) : f i ∈ eigSpace ι i := by fin_cases i <;> assumption
  have hsw : w0 + w1 + w2 + w3 + w4 = ∑ i : Fin 5, f i := by rw [Fin.sum_univ_five]; rfl
  refine ⟨f, hf, hsw, fun j hj ↦ ?_⟩; rw [hsw] at hk
  have hsum : ∑ i : Fin 5, (eigVal i - μ) • f i = 0 := by
    rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at hk
    exact (Finset.sum_congr rfl fun i _ ↦ by
      rw [sub_smul (eigVal i) μ (f i), structureOp_on_eigSpace ι i (hf i)]).trans hk
  have hi : ∑ i : Fin 5, ⟪(eigVal i - μ) • f i, (eigVal j - μ) • f j⟫_ℝ = 0 := by
    simpa [sum_inner] using congrArg (fun z ↦ ⟪z, (eigVal j - μ) • f j⟫_ℝ) hsum
  have hn : ⟪(eigVal j - μ) • f j, (eigVal j - μ) • f j⟫_ℝ = 0 :=
    (Finset.sum_eq_single j (fun i _ hij ↦ by
      rw [real_inner_smul_left (f i) ((eigVal j - μ) • f j) (eigVal i - μ),
        real_inner_smul_right (f i) (f j) (eigVal j - μ),
        eigSpace_orth ι hij (hf i) (hf j), mul_zero, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ j) h)).symm.trans hi
  exact (smul_eq_zero.mp (inner_self_eq_zero.mp hn)).resolve_left (sub_ne_zero.mpr hj)

/-- Exact eigenspace characterization $\ker(h - \mu I)$ for every $\mu \in \mathbb{R}$. -/
theorem ker_structureOp_sub_smul_eq (μ : ℝ) :
    LinearMap.ker (structureOp ι - μ • LinearMap.id) =
      if μ = -7 then g2Comp1 ι else if μ = -4 then g2Comp14 ι else if μ = 0 then g2Comp27 ι
      else if μ = rMinus then g2Comp7Minus ι else if μ = rPlus then g2Comp7Plus ι else ⊥ := by
  have hk (k : Fin 5) : LinearMap.ker (structureOp ι - eigVal k • LinearMap.id) = eigSpace ι k := by
    ext w; rw [LinearMap.mem_ker]; refine ⟨fun h ↦ ?_, fun hw ↦ by
      simp [structureOp_on_eigSpace ι k hw]⟩
    rcases ker_decomp_zero ι (eigVal k) h with ⟨f, hf, rfl, h0⟩
    rw [Finset.sum_eq_single k (fun j _ hj ↦ h0 j fun h ↦ hj (eigVal_injective h))
      (fun h ↦ absurd (Finset.mem_univ k) h)]; exact hf k
  split_ifs with h0 h1 h2 h3 h4
  · subst h0; exact hk 0
  · subst h1; exact hk 1
  · subst h2; exact hk 2
  · subst h3; exact hk 3
  · subst h4; exact hk 4
  · rw [Submodule.eq_bot_iff]; intro w hw
    rcases ker_decomp_zero ι μ hw with ⟨f, _, rfl, h0'⟩
    exact Finset.sum_eq_zero fun j _ ↦
      h0' j (by fin_cases j <;> simp only [eigVal] <;> exact Ne.symm ‹_›)

/-- Exact eigenspace multiplicities of $h$ (`prop:real-spectrum`):
$1$ at $-7$, $14$ at $-4$, $27$ at $0$, $7$ at $r_-$, $7$ at $r_+$, and $0$ otherwise. -/
theorem finrank_ker_structureOp_sub_smul (μ : ℝ) :
    Module.finrank ℝ (LinearMap.ker (structureOp ι - μ • LinearMap.id)) =
      if μ = -7 then 1 else if μ = -4 then 14 else if μ = 0 then 27
      else if μ = rMinus then 7 else if μ = rPlus then 7 else 0 := by
  have h := ker_structureOp_sub_smul_eq ι μ; split_ifs at h ⊢ <;> rw [h]
  · exact finrank_g2Comp1 ι
  · exact finrank_g2Comp14 ι
  · exact finrank_g2Comp27 ι
  · exact finrank_g2Comp7Minus ι
  · exact finrank_g2Comp7Plus ι
  · exact finrank_bot ℝ (𝕆 ⊗[ℝ] V)

/-- Full level-$0$ real spectrum (`prop:real-spectrum`):
$\mathrm{Spec}_{\mathbb{R}}(h) = \{-7, -4, 0, r_-, r_+\}$. -/
theorem realSpectrum_eq : realSpectrum ι = {-7, -4, 0, rMinus, rPlus} := by
  have := finiteDimensional_of_iso ι
  ext μ; rw [realSpectrum_def, Set.mem_ofPred_eq, ne_eq, ← Submodule.finrank_eq_zero,
    finrank_ker_structureOp_sub_smul]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; split_ifs <;> simp [*]

end TensorAndG2

end Papers.arxiv_2610_26613
