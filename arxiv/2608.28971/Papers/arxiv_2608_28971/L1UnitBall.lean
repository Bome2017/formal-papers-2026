module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Pena, Elias Wirth, "Calculus of the
   Facial Distance", arXiv:2608.28971, https://arxiv.org/abs/2608.28971. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.MahlerTransference
public import Papers.arxiv_2608_28971.LinearMaps
public import Papers.arxiv_2608_28971.SimplexLikeExamples

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Facial Distance and Diameter of the Euclidean $\ell_1$ Unit Ball

Exact facial distance, face-to-complement distances, diameter, and facial-distance-to-diameter
ratio lower bound on the Euclidean $\ell_1$ unit ball (`ConvexBody.euclideanUnitCrosspolytope n`),
formalized under standard Lean axioms:

- **Simplex-image representation and vertex preservation**: representation of
  `ConvexBody.euclideanUnitCrosspolytope n` as the image of the standard simplex
  `euclideanStdSimplex (2 * n)` under $A = [I \; -I]$ (`signedDiffMap`), polytopality,
  extreme-point classification $\{\pm e_i\}$, and exact vertex preservation
  $A(\mathrm{vert}(\Delta_{2n})) = \mathrm{vert}(B_1^n)$.
- **Face distances, facial distance, diameter, and ratio bound**: proper-face decomposition into
  antipode-free signed basis subsets of cardinality $1 \le k \le n$, exact face-to-complement
  distance $\mathrm{dist}(G, B_1^n[G]) = 1 / \sqrt{k}$ ($k < n$) and $2 / \sqrt{n}$ ($k = n$) via
  the transformed-polytope distance identity, exact facial distance $\Phi(B_1^n) = 1 / \sqrt{n - 1}$
  for $n \ge 2$ ($\Phi(B_1^1) = 2$), Euclidean diameter $\mathrm{diam}(B_1^n) = 2$, and ratio lower
  bound $1 / (2 \sqrt{n}) \le \Phi(B_1^n) / \mathrm{diam}(B_1^n)$.

## Main declarations

- `Papers.arxiv_2608_28971.signedDiffMap`:
  the continuous linear map $A = [I \; -I] : \mathbb{R}^{2n} \to \mathbb{R}^n$.
- `Papers.arxiv_2608_28971.euclideanUnitCrosspolytope_eq_image_signedDiffMap`,
  `Papers.arxiv_2608_28971.isPolytope_euclideanUnitCrosspolytope`,
  `Papers.arxiv_2608_28971.extremePoints_euclideanUnitCrosspolytope`,
  `Papers.arxiv_2608_28971.image_signedDiffMap_extremePoints_euclideanStdSimplex`:
  simplex-image representation, polytopality, and vertex structure of the $\ell_1$ unit ball.
- `Papers.arxiv_2608_28971.exists_face_decomp_euclideanUnitCrosspolytope`,
  `Papers.arxiv_2608_28971.setDist_face_euclideanUnitCrosspolytope`,
  `Papers.arxiv_2608_28971.facialDist_euclideanUnitCrosspolytope`,
  `Papers.arxiv_2608_28971.facialDist_euclideanUnitCrosspolytope_one`,
  `Papers.arxiv_2608_28971.diam_euclideanUnitCrosspolytope`,
  `Papers.arxiv_2608_28971.one_div_two_mul_sqrt_le_facialDist_div_diam_crosspolytope`:
  proper-face decomposition, face distances, exact facial distance, diameter, and ratio bound for
  the $\ell_1$ unit ball.

## Source correspondence

`arxiv.tex` (`arXiv:2608.28971v1`):
- Section 6, Example 6.2 (, lines 495–526) and Section 7 ratio summary (line
  615): `signedDiffMap`, `euclideanUnitCrosspolytope_eq_image_signedDiffMap`,
  `isPolytope_euclideanUnitCrosspolytope`, `extremePoints_euclideanUnitCrosspolytope`,
  `image_signedDiffMap_extremePoints_euclideanStdSimplex`,
  `exists_face_decomp_euclideanUnitCrosspolytope`, `setDist_face_euclideanUnitCrosspolytope`,
  `facialDist_euclideanUnitCrosspolytope`, `facialDist_euclideanUnitCrosspolytope_one`,
  `diam_euclideanUnitCrosspolytope`,
  `one_div_two_mul_sqrt_le_facialDist_div_diam_crosspolytope`.

## Formalization Notes

None. In Example 6.2, the formula $\Phi(B_1^n) = 1 / \sqrt{n - 1}$ relies on
the existence of a proper nonempty face of $k = n - 1 \ge 1$ vertices and therefore applies for
$n \ge 2$ (`facialDist_euclideanUnitCrosspolytope`), whereas for $n = 1$ the $\ell_1$ unit ball is
the interval $[-1, 1]$ with only $k = 1 = n$ singleton proper faces and $\Phi(B_1^1) = 2 / \sqrt{1}
= 2$ (`facialDist_euclideanUnitCrosspolytope_one`).
-/

public section

open Set Finset
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2608_28971

/-! ### 1. Euclidean $\ell_1$ unit ball: simplex image, faces, and exact facial distance -/

section L1UnitBall

/-- Strict maximizing linear functional criterion for extreme points of a convex hull. -/
private lemma mem_extremePoints_convexHull_of_strict_max {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : Set V} {v : V} (hvS : v ∈ S) (f : V →ₗ[ℝ] ℝ)
    (hstrict : ∀ w ∈ S, w = v ∨ f w < f v) :
    v ∈ (convexHull ℝ S).extremePoints ℝ := by
  have hconv : Convex ℝ {x : V | x = v ∨ f x < f v} := by
    rintro x hx y hy a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [add_zero] at hab; subst hab; simpa
    rcases hx with rfl | hfx <;> rcases hy with rfl | hfy
    · left; rw [← add_smul, hab, one_smul]
    · right
      calc f (a • x + b • y) = a * f x + b * f y := by simp [map_add, map_smul]
        _ < a * f x + b * f x := add_lt_add_right (mul_lt_mul_of_pos_left hfy hb_pos) _
        _ = f x := by rw [← add_mul, hab, one_mul]
    · right
      calc f (a • x + b • y) = a * f x + b * f y := by simp [map_add, map_smul]
        _ < a * f y + b * f y := add_lt_add_left (mul_lt_mul_of_pos_left hfx ha_pos) _
        _ = f y := by rw [← add_mul, hab, one_mul]
    · right
      calc f (a • x + b • y) = a * f x + b * f y := by simp [map_add, map_smul]
        _ < a * f v + b * f v := add_lt_add (mul_lt_mul_of_pos_left hfx ha_pos)
            (mul_lt_mul_of_pos_left hfy hb_pos)
        _ = f v := by rw [← add_mul, hab, one_mul]
  have hsub : convexHull ℝ S ⊆ {x : V | x = v ∨ f x < f v} := convexHull_min hstrict hconv
  refine ⟨subset_convexHull ℝ S hvS, fun x hxC y hyC ⟨a, b, ha, hb, hab, hsum⟩ ↦ ?_⟩
  rcases hsub hxC with rfl | hfx
  · rfl
  · exfalso
    have hfy_le : f y ≤ f v := (hsub hyC).elim (fun h ↦ h ▸ le_rfl) le_of_lt
    have hfv := congrArg f hsum
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hfv
    have h1 : a * f x < a * f v := mul_lt_mul_of_pos_left hfx ha
    have h2 : b * f y ≤ b * f v := mul_le_mul_of_nonneg_left hfy_le hb.le
    have h3 : a * f v + b * f v = f v := by rw [← add_mul, hab, one_mul]
    linarith

private lemma cauchy_schwarz_sum_sq {α : Type*} (S : Finset α) (g : α → ℝ) :
    (∑ i ∈ S, g i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, (g i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) g
  simpa using h

/-- Coordinate evaluation of `EuclideanSpace.single k a`. -/
private lemma euclideanSpace_single_apply {m : ℕ} (k i : Fin m) (a : ℝ) :
    (EuclideanSpace.single k a) i = if i = k then a else 0 := by
  change (Pi.single (M := fun _ ↦ ℝ) k a) i = _
  simp [Pi.single_apply, eq_comm]

/-- Coordinate evaluation of a finite sum in `EuclideanSpace ℝ (Fin m)`. -/
private lemma euclideanSpace_sum_apply {ι : Type*} {m : ℕ} (S : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (∑ i ∈ S, g i) j = ∑ i ∈ S, g i j := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

/-- Norm of `EuclideanSpace.single k 1`. -/
private lemma norm_euclideanSpace_single_one {m : ℕ} (k : Fin m) :
    ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Membership of `± EuclideanSpace.single i 1` in `ConvexBody.euclideanUnitCrosspolytope n`. -/
private lemma mem_euclideanUnitCrosspolytope_signed_single {n : ℕ} (i : Fin n) (c : ℝ)
    (hc : |c| = 1) :
    c • EuclideanSpace.single i (1 : ℝ) ∈
      (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))) := by
  change c • EuclideanSpace.single i (1 : ℝ) ∈ ConvexBody.euclideanUnitCrosspolytope n
  rw [ConvexBody.mem_euclideanUnitCrosspolytope]
  have hterm (j : Fin n) : |(c • EuclideanSpace.single i (1 : ℝ)) j| = if j = i then 1 else 0 := by
    rw [PiLp.smul_apply, smul_eq_mul, euclideanSpace_single_apply, abs_mul, hc, one_mul]
    split_ifs <;> simp
  simp_rw [hterm]
  simp

/-- The continuous linear transformation $A = [I \; -I] : \mathbb{R}^{2n} \to \mathbb{R}^n$ defined
by `(signedDiffMap n z) i = z ⟨i, ...⟩ - z ⟨n + i, ...⟩`. -/
@[expose] noncomputable def signedDiffMap (n : ℕ) :
    EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2
        (fun i : Fin n ↦ z ⟨i.1, by omega⟩ - z ⟨n + i.1, by omega⟩)
      map_add' := fun x y ↦ by ext i; simp; ring
      map_smul' := fun r x ↦ by ext i; simp; ring }

theorem signedDiffMap_def (n : ℕ) (z : EuclideanSpace ℝ (Fin (2 * n))) :
    signedDiffMap n z = WithLp.toLp 2
      (fun i : Fin n ↦ z ⟨i.1, by omega⟩ - z ⟨n + i.1, by omega⟩) := rfl

@[simp, grind =]
theorem signedDiffMap_apply (n : ℕ) (z : EuclideanSpace ℝ (Fin (2 * n))) (i : Fin n) :
    signedDiffMap n z i = z ⟨i.1, by omega⟩ - z ⟨n + i.1, by omega⟩ := rfl

private lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (2 * n) → M) :
    ∑ k : Fin (2 * n), f k =
      (∑ i : Fin n, f ⟨i.1, by omega⟩) + ∑ i : Fin n, f ⟨n + i.1, by omega⟩ := by
  let e : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    { toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨n + i.1, by omega⟩)
      invFun := fun k ↦ if h : k.1 < n then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - n, by omega⟩
      left_inv := by rintro (i | i) <;> simp [show ¬ (n + i.1 < n) by omega]
      right_inv := fun k ↦ by
        by_cases h : k.1 < n
        · simp only [h, ↓reduceDIte, Sum.elim_inl]
        · have hklt : k.1 < 2 * n := k.isLt
          simp only [h, ↓reduceDIte, Sum.elim_inr]
          ext; change n + (k.1 - n) = k.1; omega }
  rw [← e.sum_comp, Fintype.sum_sum_type]; rfl

private lemma signedDiffMap_single_pos {n : ℕ} (i : Fin n) :
    signedDiffMap n (EuclideanSpace.single ⟨i.1, by omega⟩ (1 : ℝ)) =
      EuclideanSpace.single i (1 : ℝ) := by
  ext j
  rw [signedDiffMap_apply, euclideanSpace_single_apply, euclideanSpace_single_apply,
    euclideanSpace_single_apply]
  have h1 : ((⟨j.1, by omega⟩ : Fin (2 * n)) = ⟨i.1, by omega⟩) ↔ j = i := by
    simp [Fin.ext_iff]
  have h2 : (⟨n + j.1, by omega⟩ : Fin (2 * n)) ≠ ⟨i.1, by omega⟩ := by
    simp only [ne_eq, Fin.ext_iff]; omega
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h))]
  simp [h1]

private lemma signedDiffMap_single_neg {n : ℕ} (i : Fin n) :
    signedDiffMap n (EuclideanSpace.single ⟨n + i.1, by omega⟩ (1 : ℝ)) =
      (-1 : ℝ) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  rw [signedDiffMap_apply, PiLp.smul_apply, smul_eq_mul, euclideanSpace_single_apply,
    euclideanSpace_single_apply, euclideanSpace_single_apply]
  have h1 : (⟨j.1, by omega⟩ : Fin (2 * n)) ≠ ⟨n + i.1, by omega⟩ := by
    simp only [ne_eq, Fin.ext_iff]; omega
  have h2 : ((⟨n + j.1, by omega⟩ : Fin (2 * n)) = ⟨n + i.1, by omega⟩) ↔ j = i := by
    simp only [Fin.ext_iff]; omega
  simp only [h1, ite_false, zero_sub, h2, neg_one_mul]

/-- For `1 ≤ n`, the Euclidean $\ell_1$ unit ball `ConvexBody.euclideanUnitCrosspolytope n` equals
the image of `euclideanStdSimplex (2 * n)` under `signedDiffMap n`. -/
theorem euclideanUnitCrosspolytope_eq_image_signedDiffMap {n : ℕ} (hn : 1 ≤ n) :
    (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))) =
      signedDiffMap n '' euclideanStdSimplex (2 * n) := by
  ext x
  simp only [ConvexBody.coe_euclideanUnitCrosspolytope, mem_ofPred_eq, Set.mem_image,
    mem_euclideanStdSimplex_iff]
  constructor
  · intro hx
    let s : ℝ := 1 - ∑ i : Fin n, |x i|
    have hs_nn : 0 ≤ s := sub_nonneg.mpr hx
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    let z : EuclideanSpace ℝ (Fin (2 * n)) := WithLp.toLp 2 fun k ↦
      if hk : k.1 < n then max (x ⟨k.1, hk⟩) 0 + s / (2 * n)
      else max (-x ⟨k.1 - n, by omega⟩) 0 + s / (2 * n)
    refine ⟨z, ⟨fun k ↦ ?_, ?_⟩, ?_⟩
    · dsimp [z]
      split_ifs <;> positivity
    · rw [sum_fin_two_mul]
      have h1 : ∀ i : Fin n, z ⟨i.1, by omega⟩ = max (x i) 0 + s / (2 * n) := fun i ↦ by
        simp [z, i.isLt]
      have h2 : ∀ i : Fin n, z ⟨n + i.1, by omega⟩ = max (-x i) 0 + s / (2 * n) := fun i ↦ by
        have hnot : ¬ (n + i.1 < n) := by omega
        have hsub : n + i.1 - n = i.1 := by omega
        simp [z, hnot, hsub]
      simp_rw [h1, h2]
      rw [← Finset.sum_add_distrib]
      have hmax (a : ℝ) : max a 0 + max (-a) 0 = |a| := by
        rcases le_total 0 a with ha | ha
        · rw [max_eq_left ha, max_eq_right (by linarith), abs_of_nonneg ha, add_zero]
        · rw [max_eq_right ha, max_eq_left (by linarith), abs_of_nonpos ha, zero_add]
      have hterm : ∀ i : Fin n,
          (max (x i) 0 + s / (2 * n)) + (max (-x i) 0 + s / (2 * n)) = |x i| + s / n := fun i ↦ by
        calc (max (x i) 0 + s / (2 * n)) + (max (-x i) 0 + s / (2 * n))
            = (max (x i) 0 + max (-x i) 0) + 2 * (s / (2 * n)) := by ring
          _ = |x i| + s / n := by rw [hmax]; congr 1; field_simp
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne']
      dsimp [s]; ring
    · ext i
      have h1 : z ⟨i.1, by omega⟩ = max (x i) 0 + s / (2 * n) := by simp [z, i.isLt]
      have h2 : z ⟨n + i.1, by omega⟩ = max (-x i) 0 + s / (2 * n) := by
        have hnot : ¬ (n + i.1 < n) := by omega
        have hsub : n + i.1 - n = i.1 := by omega
        simp [z, hnot, hsub]
      rw [signedDiffMap_apply, h1, h2]
      rcases le_total 0 (x i) with hxi | hxi
      · rw [max_eq_left hxi, max_eq_right (by linarith)]; ring
      · rw [max_eq_right hxi, max_eq_left (by linarith)]; ring
  · rintro ⟨z, ⟨hz0, hz1⟩, rfl⟩
    calc ∑ i : Fin n, |signedDiffMap n z i|
        = ∑ i : Fin n, |z ⟨i.1, by omega⟩ - z ⟨n + i.1, by omega⟩| := rfl
      _ ≤ ∑ i : Fin n, (z ⟨i.1, by omega⟩ + z ⟨n + i.1, by omega⟩) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have ha := hz0 ⟨i.1, by omega⟩
          have hb := hz0 ⟨n + i.1, by omega⟩
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      _ = ∑ k : Fin (2 * n), z k := by rw [Finset.sum_add_distrib, ← sum_fin_two_mul]
      _ ≤ 1 := hz1.le

/-- For every `n : ℕ`, the Euclidean $\ell_1$ unit ball `ConvexBody.euclideanUnitCrosspolytope n`
is a convex polytope. -/
theorem isPolytope_euclideanUnitCrosspolytope (n : ℕ) :
    Convex.IsPolytope (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))) :=
  by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨{0}, ?_⟩
    rw [Finset.coe_singleton, convexHull_singleton]
    ext x; simp [Subsingleton.elim x 0]
  · rw [euclideanUnitCrosspolytope_eq_image_signedDiffMap hn]
    exact isPolytope_image (isPolytope_euclideanStdSimplex (2 * n)) (signedDiffMap n)

/-- For `1 ≤ n`, the extreme points of `ConvexBody.euclideanUnitCrosspolytope n` are the $2n$
signed basis vectors `± EuclideanSpace.single i 1`. -/
theorem extremePoints_euclideanUnitCrosspolytope {n : ℕ} (hn : 1 ≤ n) :
    (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))).extremePoints ℝ =
      {v | ∃ (i : Fin n) (s : Bool),
        v = (if s then (1 : ℝ) else -1) • EuclideanSpace.single i (1 : ℝ)} := by
  let V : Set (EuclideanSpace ℝ (Fin n)) :=
    {v | ∃ (i : Fin n) (s : Bool),
      v = (if s then (1 : ℝ) else -1) • EuclideanSpace.single i (1 : ℝ)}
  have himgV : signedDiffMap n '' (euclideanStdSimplex (2 * n)).extremePoints ℝ = V := by
    rw [extremePoints_euclideanStdSimplex]
    ext v; simp only [Set.mem_image, Set.mem_range, V, mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      by_cases hk : k.1 < n
      · refine ⟨⟨k.1, hk⟩, true, ?_⟩
        have hkeq : k = ⟨(⟨k.1, hk⟩ : Fin n).1, by omega⟩ := rfl
        conv_lhs => rw [hkeq]
        rw [signedDiffMap_single_pos]; simp
      · refine ⟨⟨k.1 - n, by omega⟩, false, ?_⟩
        have hklt : k.1 < 2 * n := k.isLt
        have hkeq : k = ⟨n + (⟨k.1 - n, by omega⟩ : Fin n).1, by omega⟩ := by
          ext; change k.1 = n + (k.1 - n); omega
        conv_lhs => rw [hkeq]
        rw [signedDiffMap_single_neg]; simp
    · rintro ⟨i, s, rfl⟩
      cases s
      · exact ⟨_, ⟨⟨n + i.1, by omega⟩, rfl⟩, signedDiffMap_single_neg i⟩
      · exact ⟨_, ⟨⟨i.1, by omega⟩, rfl⟩, by simpa using signedDiffMap_single_pos i⟩
  have hD_hull : (ConvexBody.euclideanUnitCrosspolytope n : Set _) = convexHull ℝ V := by
    rw [euclideanUnitCrosspolytope_eq_image_signedDiffMap hn, euclideanStdSimplex_eq_convexHull,
      ← extremePoints_euclideanStdSimplex, ← himgV]
    exact (signedDiffMap n : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] _).toLinearMap.image_convexHull
      _
  refine Subset.antisymm (hD_hull ▸ extremePoints_convexHull_subset) ?_
  rintro _ ⟨i, s, rfl⟩
  rw [hD_hull]
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    (if s then (1 : ℝ) else -1) • EuclideanSpace.projₗ (𝕜 := ℝ) i
  refine mem_extremePoints_convexHull_of_strict_max ⟨i, s, rfl⟩ f ?_
  rintro _ ⟨j, t, rfl⟩
  have hf_eval (b : Bool) (r : Fin n) :
      f ((if b then (1 : ℝ) else -1) • EuclideanSpace.single r (1 : ℝ)) =
        (if s then (1 : ℝ) else -1) * (if b then (1 : ℝ) else -1) *
          (if i = r then (1 : ℝ) else 0) := by
    simp only [f, LinearMap.smul_apply, smul_eq_mul, map_smul, EuclideanSpace.projₗ,
      PiLp.projₗ_apply]
    rw [euclideanSpace_single_apply, mul_left_comm, mul_assoc]
  rcases eq_or_ne j i with rfl | hji
  · rcases eq_or_ne t s with rfl | hts
    · left; rfl
    · right; rw [hf_eval, hf_eval]
      cases s <;> cases t <;> simp at hts ⊢
  · right
    have h0 : (if i = j then (1 : ℝ) else 0) = 0 := by simp [hji.symm]
    have h1 : (if i = i then (1 : ℝ) else 0) = 1 := by simp
    rw [hf_eval, hf_eval, h0, h1]
    cases s <;> simp

/-- **Vertex preservation** for `signedDiffMap n` on `euclideanStdSimplex (2 * n)` (`1 ≤ n`):
`signedDiffMap n` maps the extreme points of `euclideanStdSimplex (2 * n)` onto the extreme points
of `ConvexBody.euclideanUnitCrosspolytope n`. -/
theorem image_signedDiffMap_extremePoints_euclideanStdSimplex {n : ℕ} (hn : 1 ≤ n) :
    signedDiffMap n '' (euclideanStdSimplex (2 * n)).extremePoints ℝ =
      (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))).extremePoints ℝ :=
  by
  rw [extremePoints_euclideanStdSimplex, extremePoints_euclideanUnitCrosspolytope hn]
  ext v; simp only [Set.mem_image, Set.mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    by_cases hk : k.1 < n
    · refine ⟨⟨k.1, hk⟩, true, ?_⟩
      have hkeq : k = ⟨(⟨k.1, hk⟩ : Fin n).1, by omega⟩ := rfl
      conv_lhs => rw [hkeq]
      rw [signedDiffMap_single_pos]; simp
    · refine ⟨⟨k.1 - n, by omega⟩, false, ?_⟩
      have hklt : k.1 < 2 * n := k.isLt
      have hkeq : k = ⟨n + (⟨k.1 - n, by omega⟩ : Fin n).1, by omega⟩ := by
        ext; change k.1 = n + (k.1 - n); omega
      conv_lhs => rw [hkeq]
      rw [signedDiffMap_single_neg]; simp
  · rintro ⟨i, s, rfl⟩
    cases s
    · exact ⟨_, ⟨⟨n + i.1, by omega⟩, rfl⟩, signedDiffMap_single_neg i⟩
    · exact ⟨_, ⟨⟨i.1, by omega⟩, rfl⟩, by simpa using signedDiffMap_single_pos i⟩

private lemma pos_of_ssubset_crosspolytope {n : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG : G ∈ nonemptyFaces (ConvexBody.euclideanUnitCrosspolytope n : Set _))
    (hGD : G ⊂ (ConvexBody.euclideanUnitCrosspolytope n : Set _)) : 1 ≤ n := by
  by_contra h0
  have hn0 : n = 0 := by omega
  subst hn0
  obtain ⟨x, hxG⟩ := hG.2
  have hDsub : (ConvexBody.euclideanUnitCrosspolytope 0 : Set (EuclideanSpace ℝ (Fin 0))) ⊆ G := by
    intro y _
    rwa [Subsingleton.elim y x]
  exact hGD.not_subset hDsub

private lemma zero_not_mem_proper_face_crosspolytope {n : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG : G ∈ nonemptyFaces (ConvexBody.euclideanUnitCrosspolytope n : Set _))
    (hGD : G ⊂ (ConvexBody.euclideanUnitCrosspolytope n : Set _)) :
    (0 : EuclideanSpace ℝ (Fin n)) ∉ G := by
  have hn : 1 ≤ n := pos_of_ssubset_crosspolytope hG hGD
  intro h0G
  let D : Set (EuclideanSpace ℝ (Fin n)) := ConvexBody.euclideanUnitCrosspolytope n
  have hVsub : D.extremePoints ℝ ⊆ G := by
    rw [extremePoints_euclideanUnitCrosspolytope hn]
    rintro _ ⟨i, s, rfl⟩
    let v : EuclideanSpace ℝ (Fin n) :=
      (if s then (1 : ℝ) else -1) • EuclideanSpace.single i (1 : ℝ)
    have hvD : v ∈ D := mem_euclideanUnitCrosspolytope_signed_single i _ (by cases s <;> norm_num)
    have hnegD : -v ∈ D := by
      have : -v = (-(if s then (1 : ℝ) else -1)) • EuclideanSpace.single i (1 : ℝ) := by
        rw [neg_smul]
      rw [this]
      exact mem_euclideanUnitCrosspolytope_signed_single i _ (by cases s <;> norm_num)
    have hcomb : (1 - (1 / 2 : ℝ)) • v + (1 / 2 : ℝ) • (-v) ∈ G := by
      have hzero : (1 - (1 / 2 : ℝ)) • v + (1 / 2 : ℝ) • (-v) = 0 := by
        ext j; simp; ring
      rwa [hzero]
    exact hG.1.mem_left_of_open_combo hvD hnegD ⟨by norm_num, by norm_num⟩ hcomb
  have hD_hull := (isPolytope_euclideanUnitCrosspolytope n).convexHull_extremePoints
  have hDsub : D ⊆ G := by
    change (ConvexBody.euclideanUnitCrosspolytope n : Set _) ⊆ G
    rw [hD_hull]
    exact convexHull_min hVsub (hG.1.convex (ConvexBody.euclideanUnitCrosspolytope n).convex)
  exact hGD.not_subset hDsub

/-- **Proper-face structure of the $\ell_1$ unit ball**: for `1 ≤ n`, every proper nonempty face
`G` of `D = ConvexBody.euclideanUnitCrosspolytope n` contains no antipodal vertex pair and has the
form `G = convexHull ℝ ((fun i ↦ σ i • e_i) '' S)` for a nonempty `S : Finset (Fin n)` and signs
`σ : Fin n → ℝ` with `|σ i| = 1`, with `G.extremePoints ℝ = (fun i ↦ σ i • e_i) '' S`. -/
theorem exists_face_decomp_euclideanUnitCrosspolytope {n : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG : G ∈ nonemptyFaces (ConvexBody.euclideanUnitCrosspolytope n : Set _))
    (hGD : G ⊂ (ConvexBody.euclideanUnitCrosspolytope n : Set _)) :
    ∃ (S : Finset (Fin n)) (σ : Fin n → ℝ),
      S.Nonempty ∧
      (∀ i, σ i = 1 ∨ σ i = -1) ∧
      (∀ i, i ∈ S ↔ σ i • EuclideanSpace.single i (1 : ℝ) ∈ G) ∧
      (∀ i ∈ S, (-σ i) • EuclideanSpace.single i (1 : ℝ) ∉ G) ∧
      G.extremePoints ℝ =
        (fun i : Fin n ↦ σ i • EuclideanSpace.single i (1 : ℝ)) '' (S : Set (Fin n)) ∧
      G = convexHull ℝ
        ((fun i : Fin n ↦ σ i • EuclideanSpace.single i (1 : ℝ)) '' (S : Set (Fin n))) := by
  classical
  have hn : 1 ≤ n := pos_of_ssubset_crosspolytope hG hGD
  have hDpoly := isPolytope_euclideanUnitCrosspolytope n
  have h0notG : (0 : EuclideanSpace ℝ (Fin n)) ∉ G :=
    zero_not_mem_proper_face_crosspolytope hG hGD
  have hno_anti (i : Fin n) :
      ¬ (EuclideanSpace.single i (1 : ℝ) ∈ G ∧ (-1 : ℝ) • EuclideanSpace.single i (1 : ℝ) ∈ G) := by
    rintro ⟨hp, hm⟩
    have hmid : (1 / 2 : ℝ) • EuclideanSpace.single i (1 : ℝ) +
        (1 / 2 : ℝ) • ((-1 : ℝ) • EuclideanSpace.single i (1 : ℝ)) ∈ G :=
      (hG.1.convex hDpoly.convex) hp hm (by norm_num) (by norm_num) (by norm_num)
    have hzero : (1 / 2 : ℝ) • EuclideanSpace.single i (1 : ℝ) +
        (1 / 2 : ℝ) • ((-1 : ℝ) • EuclideanSpace.single i (1 : ℝ)) = 0 := by
      ext j; simp
    exact h0notG (hzero ▸ hmid)
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦
    EuclideanSpace.single i (1 : ℝ) ∈ G ∨ (-1 : ℝ) • EuclideanSpace.single i (1 : ℝ) ∈ G
  let σ : Fin n → ℝ := fun i ↦
    if EuclideanSpace.single i (1 : ℝ) ∈ G then 1 else
      if (-1 : ℝ) • EuclideanSpace.single i (1 : ℝ) ∈ G then -1 else 1
  have hσ_pm (i : Fin n) : σ i = 1 ∨ σ i = -1 := by
    dsimp [σ]; split_ifs <;> simp
  have hS_iff (i : Fin n) : i ∈ S ↔ σ i • EuclideanSpace.single i (1 : ℝ) ∈ G := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hp : EuclideanSpace.single i (1 : ℝ) ∈ G
    · have hσ1 : σ i = 1 := by dsimp [σ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      rw [hσ1, one_smul]
      exact ⟨fun _ ↦ hp, fun _ ↦ Or.inl hp⟩
    · by_cases hm : (-1 : ℝ) • EuclideanSpace.single i (1 : ℝ) ∈ G
      · have hσm1 : σ i = -1 := by
          dsimp [σ]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
        rw [hσm1]
        exact ⟨fun _ ↦ hm, fun _ ↦ Or.inr hm⟩
      · have hσ1 : σ i = 1 := by
          dsimp [σ]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, ite_eq_right_iff.mpr fun h ↦ absurd h hm]
        rw [hσ1, one_smul]
        exact ⟨fun h ↦ False.elim (h.elim hp hm), fun h ↦ False.elim (hp h)⟩
  have hneg_not (i : Fin n) (hi : i ∈ S) : (-σ i) • EuclideanSpace.single i (1 : ℝ) ∉ G := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases hp : EuclideanSpace.single i (1 : ℝ) ∈ G
    · have hσ1 : σ i = 1 := by dsimp [σ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      rw [hσ1]
      exact fun hneg ↦ hno_anti i ⟨hp, by simpa using hneg⟩
    · have hm : (-1 : ℝ) • EuclideanSpace.single i (1 : ℝ) ∈ G := hi.resolve_left hp
      have hσm1 : σ i = -1 := by
        dsimp [σ]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
      rw [hσm1, neg_neg, one_smul]
      exact hp
  have hextG : G.extremePoints ℝ =
      (fun i : Fin n ↦ σ i • EuclideanSpace.single i (1 : ℝ)) '' (S : Set (Fin n)) := by
    rw [hG.1.extremePoints_eq, extremePoints_euclideanUnitCrosspolytope hn]
    ext v
    simp only [Set.mem_inter_iff, mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨⟨i, b, rfl⟩, hvG⟩
      cases b
      · have hpnot : EuclideanSpace.single i (1 : ℝ) ∉ G :=
          fun hp ↦ hno_anti i ⟨hp, by simpa using hvG⟩
        have hm_in : (-1 : ℝ) • EuclideanSpace.single i (1 : ℝ) ∈ G := by simpa using hvG
        have hσi : σ i = -1 := by
          dsimp [σ]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpnot,
            ite_eq_left_iff.mpr fun h ↦ absurd hm_in h]
        exact ⟨i, (hS_iff i).mpr (by simpa [hσi] using hvG), by simp [hσi]⟩
      · have hp_in : EuclideanSpace.single i (1 : ℝ) ∈ G := by simpa using hvG
        have hσi : σ i = 1 := by dsimp [σ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hp_in h]
        exact ⟨i, (hS_iff i).mpr (by simpa [hσi] using hvG), by simp [hσi]⟩
    · rintro ⟨i, hiS, rfl⟩
      refine ⟨⟨i, decide (σ i = 1), ?_⟩, (hS_iff i).mp hiS⟩
      rcases hσ_pm i with h1 | hm1
      · simp [h1]
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp [hm1, hne]
  have hG_hull : G = convexHull ℝ
      ((fun i : Fin n ↦ σ i • EuclideanSpace.single i (1 : ℝ)) '' (S : Set (Fin n))) := by
    have hh := (hDpoly.of_isFace hG.1).convexHull_extremePoints
    rwa [hextG] at hh
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.coe_empty, Set.image_empty, convexHull_empty] at hG_hull
    exact hG.2.ne_empty hG_hull
  exact ⟨S, σ, hSne, hσ_pm, hS_iff, hneg_not, hextG, hG_hull⟩

private lemma preimage_face_euclideanStdSimplex_properties {n : ℕ} (hn : 1 ≤ n)
    {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG : G ∈ nonemptyFaces (ConvexBody.euclideanUnitCrosspolytope n : Set _))
    {S : Finset (Fin n)} {σ : Fin n → ℝ}
    (hσ_pm : ∀ i, σ i = 1 ∨ σ i = -1)
    (hextG : G.extremePoints ℝ =
      (fun i : Fin n ↦ σ i • EuclideanSpace.single i (1 : ℝ)) '' (S : Set (Fin n))) :
    let idxPos : Fin n → Fin (2 * n) := fun i ↦
      if σ i = 1 then ⟨i.1, by omega⟩ else ⟨n + i.1, by omega⟩
    let F := signedDiffMap n ⁻¹' G ∩ euclideanStdSimplex (2 * n)
    (∀ x ∈ F, ∑ i ∈ S, x (idxPos i) = 1 ∧
      ∀ k, (∀ i ∈ S, k ≠ idxPos i) → x k = 0) ∧
    (∀ y ∈ vertexComp (euclideanStdSimplex (2 * n)) F,
      (∀ k, 0 ≤ y k) ∧ ∑ k, y k = 1 ∧ ∀ i ∈ S, y (idxPos i) = 0) := by
  intro idxPos F
  let C := euclideanStdSimplex (2 * n)
  have hCpoly := isPolytope_euclideanStdSimplex (2 * n)
  have hD_eq := euclideanUnitCrosspolytope_eq_image_signedDiffMap hn
  have hG' : G ∈ nonemptyFaces (signedDiffMap n '' C) := hD_eq ▸ hG
  have hFface : F ∈ nonemptyFaces C := preimage_inter_mem_nonemptyFaces hG'
  have hA_pos (i : Fin n) :
      signedDiffMap n (EuclideanSpace.single (idxPos i) (1 : ℝ)) =
        σ i • EuclideanSpace.single i (1 : ℝ) := by
    rcases hσ_pm i with h1 | hm1
    · simp [idxPos, h1, signedDiffMap_single_pos]
    · have h1ne : (-1 : ℝ) ≠ 1 := by norm_num
      simp [idxPos, hm1, h1ne, signedDiffMap_single_neg]
  have hbasis_memF (k : Fin (2 * n)) :
      EuclideanSpace.single k (1 : ℝ) ∈ F ↔ ∃ i ∈ S, k = idxPos i := by
    have hkExt : EuclideanSpace.single k (1 : ℝ) ∈ C.extremePoints ℝ :=
      (extremePoints_euclideanStdSimplex (2 * n)).symm ▸ Set.mem_range_self k
    have hkC : EuclideanSpace.single k (1 : ℝ) ∈ C := extremePoints_subset hkExt
    have hAkExt : signedDiffMap n (EuclideanSpace.single k (1 : ℝ)) ∈
        (ConvexBody.euclideanUnitCrosspolytope n : Set _).extremePoints ℝ := by
      rw [← image_signedDiffMap_extremePoints_euclideanStdSimplex hn]
      exact ⟨_, hkExt, rfl⟩
    simp only [F, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨hAkG, -⟩
      have hAkExtG : signedDiffMap n (EuclideanSpace.single k (1 : ℝ)) ∈ G.extremePoints ℝ := by
        rw [hG.1.extremePoints_eq]; exact ⟨hAkExt, hAkG⟩
      rw [hextG] at hAkExtG
      obtain ⟨i, hiS, hi_eq⟩ := hAkExtG
      refine ⟨i, hiS, ?_⟩
      by_cases hk : k.1 < n
      · let j : Fin n := ⟨k.1, hk⟩
        have hkeq : k = ⟨j.1, by omega⟩ := by ext; rfl
        rw [hkeq, signedDiffMap_single_pos] at hi_eq
        have hji : i = j := by
          by_contra hne
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hi_eq
          rw [PiLp.smul_apply, smul_eq_mul, euclideanSpace_single_apply,
            euclideanSpace_single_apply] at h0
          simp [Ne.symm hne] at h0
        have hi_eq' : σ i • EuclideanSpace.single i (1 : ℝ) = EuclideanSpace.single i (1 : ℝ) := by
          rwa [← hji] at hi_eq
        have hσ1 : σ i = 1 := by
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hi_eq'
          rw [PiLp.smul_apply, smul_eq_mul, euclideanSpace_single_apply] at h0
          simpa using h0
        have hk_val : k.1 = i.1 := by
          have hkj : k.1 = j.1 := congrArg Fin.val hkeq
          have hij : i.1 = j.1 := congrArg Fin.val hji
          omega
        dsimp [idxPos]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hσ1 h)]
        exact Fin.ext hk_val
      · let j : Fin n := ⟨k.1 - n, by omega⟩
        have hklt : k.1 < 2 * n := k.isLt
        have hkeq : k = ⟨n + j.1, by omega⟩ := by ext; change k.1 = n + (k.1 - n); omega
        rw [hkeq, signedDiffMap_single_neg] at hi_eq
        have hji : i = j := by
          by_contra hne
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hi_eq
          rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
            euclideanSpace_single_apply, euclideanSpace_single_apply] at h0
          simp [Ne.symm hne] at h0
        have hi_eq' :
            σ i • EuclideanSpace.single i (1 : ℝ) = (-1 : ℝ) • EuclideanSpace.single i (1 : ℝ) := by
          rwa [← hji] at hi_eq
        have hσm1 : σ i = -1 := by
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hi_eq'
          rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
            euclideanSpace_single_apply] at h0
          simpa using h0
        have hk_val : k.1 = n + i.1 := by
          have hkj : k.1 = n + j.1 := congrArg Fin.val hkeq
          have hij : i.1 = j.1 := congrArg Fin.val hji
          omega
        have h1ne : (-1 : ℝ) ≠ 1 := by norm_num
        dsimp [idxPos]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hσm1.symm.trans h) h1ne)]
        exact Fin.ext hk_val
    · rintro ⟨i, hiS, rfl⟩
      refine ⟨?_, hkC⟩
      rw [hA_pos]
      exact extremePoints_subset (by rw [hextG]; exact ⟨i, hiS, rfl⟩)
  have hF_hull : F = convexHull ℝ
      ((fun i : Fin n ↦ EuclideanSpace.single (idxPos i) (1 : ℝ)) '' (S : Set (Fin n))) := by
    rw [Convex.IsFace.eq_convexHull_extremePoints hCpoly hFface.1,
      extremePoints_euclideanStdSimplex]
    congr 1
    ext z; simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨⟨k, rfl⟩, hkF⟩
      obtain ⟨i, hiS, rfl⟩ := (hbasis_memF k).mp hkF
      exact ⟨i, hiS, rfl⟩
    · rintro ⟨i, hiS, rfl⟩
      exact ⟨⟨idxPos i, rfl⟩, (hbasis_memF (idxPos i)).mpr ⟨i, hiS, rfl⟩⟩
  have hidx_inj : Function.Injective idxPos := fun i j hij ↦ by
    rcases hσ_pm i with hi1 | him1 <;> rcases hσ_pm j with hj1 | hjm1
    · simp only [idxPos, hi1, hj1, ↓reduceIte, Fin.ext_iff] at hij; exact Fin.ext hij
    · have h1ne : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [idxPos, hi1, hjm1, h1ne, ↓reduceIte, Fin.ext_iff] at hij; omega
    · have h1ne : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [idxPos, him1, hj1, h1ne, ↓reduceIte, Fin.ext_iff] at hij; omega
    · have h1ne : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [idxPos, him1, hjm1, h1ne, ↓reduceIte, Fin.ext_iff] at hij; exact Fin.ext (by omega)
  refine ⟨?_, ?_⟩
  · have hP : Convex ℝ {x : EuclideanSpace ℝ (Fin (2 * n)) |
        ∑ i ∈ S, x (idxPos i) = 1 ∧ ∀ k, (∀ i ∈ S, k ≠ idxPos i) → x k = 0} := by
      rintro x ⟨hx1, hx0⟩ y ⟨hy1, hy0⟩ a b _ _ hab
      refine ⟨?_, fun k hk ↦ by simp [hx0 k hk, hy0 k hk]⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx1, hy1, mul_one, hab]
    rw [hF_hull]
    refine convexHull_min ?_ hP
    rintro _ ⟨j, hjS, rfl⟩
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [Finset.sum_eq_single j]
      · rw [euclideanSpace_single_apply]; simp
      · intro i _ hij
        rw [euclideanSpace_single_apply]; simp [hidx_inj.ne hij]
      · exact fun h ↦ False.elim (h hjS)
    · have hne : k ≠ idxPos j := hk j hjS
      rw [euclideanSpace_single_apply]; simp [hne]
  · rw [vertexComp_def, extremePoints_euclideanStdSimplex]
    have hQ : Convex ℝ {y : EuclideanSpace ℝ (Fin (2 * n)) |
        (∀ k, 0 ≤ y k) ∧ ∑ k, y k = 1 ∧ ∀ i ∈ S, y (idxPos i) = 0} := by
      rintro x ⟨hx_nn, hx1, hx0⟩ y ⟨hy_nn, hy1, hy0⟩ a b ha hb hab
      refine ⟨fun k ↦ add_nonneg (mul_nonneg ha (hx_nn k)) (mul_nonneg hb (hy_nn k)), ?_,
        fun i hi ↦ by simp [hx0 i hi, hy0 i hi]⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx1, hy1, mul_one, hab]
    refine convexHull_min ?_ hQ
    rintro _ ⟨⟨k, rfl⟩, hknotF⟩
    refine ⟨fun j ↦ ?_, ?_, fun i hiS ↦ ?_⟩
    · rw [euclideanSpace_single_apply]; split_ifs <;> norm_num
    · simp_rw [euclideanSpace_single_apply]; simp
    · have hkne : idxPos i ≠ k := fun heq ↦ hknotF ((hbasis_memF k).mpr ⟨i, hiS, heq.symm⟩)
      rw [euclideanSpace_single_apply]; simp [hkne]

/-- Given a nonempty `S : Finset (Fin n)` and signs `σ : Fin n → ℝ` with `σ i = 1 ∨ σ i = -1`,
the signed basis hull `G = convexHull ℝ ((fun i ↦ σ i • e_i) '' S)` is a proper nonempty face of
`ConvexBody.euclideanUnitCrosspolytope n` with `G.extremePoints ℝ = (fun i ↦ σ i • e_i) '' S`. -/
theorem isFace_signedBasisHull_euclideanUnitCrosspolytope {n : ℕ}
    {S : Finset (Fin n)} (hSne : S.Nonempty) {σ : Fin n → ℝ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    let G := convexHull ℝ
      ((fun i : Fin n ↦ σ i • EuclideanSpace.single i (1 : ℝ)) '' (S : Set (Fin n)))
    let D : Set (EuclideanSpace ℝ (Fin n)) := ConvexBody.euclideanUnitCrosspolytope n
    G ∈ nonemptyFaces D ∧ G ⊂ D ∧
      G.extremePoints ℝ =
        (fun i : Fin n ↦ σ i • EuclideanSpace.single i (1 : ℝ)) '' (S : Set (Fin n)) := by
  intro G D
  have hn : 1 ≤ n := by
    obtain ⟨i, -⟩ := hSne
    exact Fin.pos i
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ if i ∈ S then σ i else 0)
  have hσ_sq (i : Fin n) : σ i * σ i = 1 := by rcases hσ i with h | h <;> simp [h]
  have hσ_abs (i : Fin n) : |σ i| = 1 := by rcases hσ i with h | h <;> simp [h]
  have hu_le (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ D) : ⟪y, u⟫ ≤ 1 := by
    have hy' : y ∈ ConvexBody.euclideanUnitCrosspolytope n := hy
    have hsum_y : ∑ i : Fin n, |y i| ≤ 1 := (ConvexBody.mem_euclideanUnitCrosspolytope).mp hy'
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    calc ∑ i : Fin n, u i * y i
        ≤ ∑ i : Fin n, |u i * y i| := Finset.sum_le_sum fun i _ ↦ le_abs_self _
      _ = ∑ i : Fin n, |u i| * |y i| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ i : Fin n, 1 * |y i| := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          dsimp [u]; split_ifs <;> simp [hσ_abs]
      _ = ∑ i : Fin n, |y i| := by simp
      _ ≤ 1 := hsum_y
  have hmemD_signed (i : Fin n) (c : ℝ) (hc : |c| = 1) :
      c • EuclideanSpace.single i (1 : ℝ) ∈ D :=
    mem_euclideanUnitCrosspolytope_signed_single i c hc
  have hinner_signed (i : Fin n) (hi : i ∈ S) :
      ⟪σ i • EuclideanSpace.single i (1 : ℝ), u⟫ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, PiLp.smul_apply, smul_eq_mul]
    simp_rw [euclideanSpace_single_apply]
    rw [Finset.sum_eq_single i]
    · simp [u, hi, hσ_sq]
    · intro j _ hji; simp [hji]
    · intro h; exact False.elim (h (Finset.mem_univ i))
  have hG_eq_supp : G = Convex.supportFaceSet D u := by
    refine Subset.antisymm (convexHull_min ?_ (Convex.convex_supportFaceSet
      (ConvexBody.euclideanUnitCrosspolytope n).convex u)) ?_
    · rintro _ ⟨i, hiS, rfl⟩
      exact ⟨hmemD_signed i (σ i) (hσ_abs i), fun y hy ↦ (hinner_signed i hiS).symm ▸ hu_le y hy⟩
    · rintro y ⟨hyD, hymax⟩
      obtain ⟨i₀, hi₀S⟩ := hSne
      have hi₀D := hmemD_signed i₀ (σ i₀) (hσ_abs i₀)
      have hi₀u := hinner_signed i₀ hi₀S
      have hyu : ⟪y, u⟫ = 1 := le_antisymm (hu_le y hyD) (hi₀u ▸ hymax _ hi₀D)
      have hyD' : y ∈ ConvexBody.euclideanUnitCrosspolytope n := hyD
      have hsum_abs : ∑ i : Fin n, |y i| ≤ 1 := (ConvexBody.mem_euclideanUnitCrosspolytope).mp hyD'
      have hyu_sum : ∑ i ∈ S, σ i * y i = 1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hyu
        simp only [star_trivial, dotProduct, u] at hyu
        rw [← hyu]
        change ∑ i ∈ S, σ i * y i = ∑ i : Fin n, (if i ∈ S then σ i else 0) * y i
        simp [ite_mul, Finset.sum_ite_mem]
      have hle_abs (i : Fin n) : σ i * y i ≤ |y i| := by
        calc σ i * y i ≤ |σ i * y i| := le_abs_self _
          _ = |y i| := by rw [abs_mul, hσ_abs, one_mul]
      have hS_abs : ∑ i ∈ S, |y i| = 1 := le_antisymm
        ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _).trans hsum_abs)
        (hyu_sum ▸ Finset.sum_le_sum fun i _ ↦ hle_abs i)
      have hcompl_zero : ∀ i, i ∉ S → y i = 0 := fun i hi ↦ by
        have hsplit := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (Finset.subset_univ S)
          (f := fun j ↦ |y j|)
        have hsd_le : ∑ j ∈ Finset.univ \ S, |y j| ≤ 0 := by linarith
        have h0 : |y i| = 0 := le_antisymm
          ((Finset.single_le_sum (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)).trans hsd_le)
          (abs_nonneg _)
        exact abs_eq_zero.mp h0
      have hS_eq : ∀ i ∈ S, σ i * y i = |y i| :=
        (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle_abs i).mp (hyu_sum.trans hS_abs.symm)
      have hy_repr : y = ∑ i ∈ S, (σ i * y i) • (σ i • EuclideanSpace.single i (1 : ℝ)) := by
        ext j
        rw [euclideanSpace_sum_apply]
        have hterm (i : Fin n) :
            ((σ i * y i) • (σ i • EuclideanSpace.single i (1 : ℝ))) j =
              if j = i then (σ i * σ i) * y i else 0 := by
          rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
            euclideanSpace_single_apply]
          split_ifs <;> ring
        simp_rw [hterm]
        by_cases hjS : j ∈ S
        · rw [Finset.sum_eq_single j]
          · simp [hσ_sq]
          · intro i _ hij; simp [hij.symm]
          · intro h; exact False.elim (h hjS)
        · rw [hcompl_zero j hjS, Finset.sum_eq_zero]
          intro i hiS
          have hji : j ≠ i := fun h ↦ hjS (h ▸ hiS)
          simp [hji]
      rw [hy_repr]
      exact (convex_convexHull ℝ _).sum_mem (fun i hi ↦ hS_eq i hi ▸ abs_nonneg _) hyu_sum
        fun i hi ↦ subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  have hGne : G.Nonempty := (Finset.coe_nonempty.mpr hSne).image _ |>.convexHull
  have hGF : G ∈ nonemptyFaces D := ⟨hG_eq_supp ▸ Convex.isFace_supportFaceSet D u, hGne⟩
  obtain ⟨i₀, hi₀S⟩ := hSne
  have hneg_memD := hmemD_signed i₀ (-σ i₀) (by rw [abs_neg]; exact hσ_abs i₀)
  have hneg_notG : (-σ i₀) • EuclideanSpace.single i₀ (1 : ℝ) ∉ G := by
    rw [hG_eq_supp, Convex.mem_supportFaceSet_iff]
    rintro ⟨-, hmax⟩
    have hi₀D := hmemD_signed i₀ (σ i₀) (hσ_abs i₀)
    have hle := hmax _ hi₀D
    have hneg_u : ⟪(-σ i₀) • EuclideanSpace.single i₀ (1 : ℝ), u⟫ = -1 := by
      calc ⟪(-σ i₀) • EuclideanSpace.single i₀ (1 : ℝ), u⟫
          = ⟪(-1 : ℝ) • (σ i₀ • EuclideanSpace.single i₀ (1 : ℝ)), u⟫ := by
            rw [smul_smul, neg_one_mul]
        _ = (-1 : ℝ) * ⟪σ i₀ • EuclideanSpace.single i₀ (1 : ℝ), u⟫ := real_inner_smul_left _ _ _
        _ = -1 := by rw [hinner_signed i₀ hi₀S, neg_one_mul]
    rw [hinner_signed i₀ hi₀S, hneg_u] at hle
    linarith
  have hGD : G ⊂ D := ssubset_iff_subset_not_subset.mpr
    ⟨hGF.1.subset, fun hsub ↦ hneg_notG (hsub hneg_memD)⟩
  have hextG : G.extremePoints ℝ =
      (fun i : Fin n ↦ σ i • EuclideanSpace.single i (1 : ℝ)) '' (S : Set (Fin n)) := by
    refine Subset.antisymm extremePoints_convexHull_subset ?_
    rintro _ ⟨i, hiS, rfl⟩
    rw [hGF.1.extremePoints_eq, extremePoints_euclideanUnitCrosspolytope hn]
    refine ⟨⟨i, decide (σ i = 1), ?_⟩, subset_convexHull ℝ _ ⟨i, hiS, rfl⟩⟩
    rcases hσ i with h1 | hm1
    · simp [h1]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp [hm1, hne]
  exact ⟨hGF, hGD, hextG⟩

/-- **Exact face-to-complement distance on the $\ell_1$ unit ball**: for `1 ≤ n` and any proper
nonempty face `G` of `D = ConvexBody.euclideanUnitCrosspolytope n` decomposed over
`S : Finset (Fin n)` (`S.Nonempty`) and signs `σ` via `G = convexHull ℝ ((fun i ↦ σ i • e_i) '' S)`
with `G.extremePoints ℝ = (fun i ↦ σ i • e_i) '' S`:
- if `S.card < n`, `setDist G (vertexComp D G) = 1 / Real.sqrt S.card`;
- if `S.card = n`, `setDist G (vertexComp D G) = 2 / Real.sqrt n`. -/
theorem setDist_face_euclideanUnitCrosspolytope {n : ℕ} (hn : 1 ≤ n)
    {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG : G ∈ nonemptyFaces (ConvexBody.euclideanUnitCrosspolytope n : Set _))
    (hGD : G ⊂ (ConvexBody.euclideanUnitCrosspolytope n : Set _))
    {S : Finset (Fin n)} (hSne : S.Nonempty) {σ : Fin n → ℝ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hextG : G.extremePoints ℝ =
      (fun i : Fin n ↦ σ i • EuclideanSpace.single i (1 : ℝ)) '' (S : Set (Fin n))) :
    setDist G (vertexComp (ConvexBody.euclideanUnitCrosspolytope n : Set _) G) =
      if S.card < n then 1 / Real.sqrt (S.card : ℝ) else 2 / Real.sqrt (n : ℝ) := by
  classical
  let D : Set (EuclideanSpace ℝ (Fin n)) := ConvexBody.euclideanUnitCrosspolytope n
  let C : Set (EuclideanSpace ℝ (Fin (2 * n))) := euclideanStdSimplex (2 * n)
  let A := signedDiffMap n
  have hCpoly := isPolytope_euclideanStdSimplex (2 * n)
  have hD_eq := euclideanUnitCrosspolytope_eq_image_signedDiffMap hn
  have hvert : A '' C.extremePoints ℝ ⊆ (A '' C).extremePoints ℝ := by
    rw [← hD_eq, image_signedDiffMap_extremePoints_euclideanStdSimplex hn]
  have hG' : G ∈ nonemptyFaces (A '' C) := hD_eq ▸ hG
  have hGD' : G ⊂ A '' C := hD_eq ▸ hGD
  let idxPos : Fin n → Fin (2 * n) := fun i ↦
    if σ i = 1 then ⟨i.1, by omega⟩ else ⟨n + i.1, by omega⟩
  let idxNeg : Fin n → Fin (2 * n) := fun i ↦
    if σ i = 1 then ⟨n + i.1, by omega⟩ else ⟨i.1, by omega⟩
  let F := A ⁻¹' G ∩ C
  have hFface : F ∈ nonemptyFaces C := preimage_inter_mem_nonemptyFaces hG'
  obtain ⟨hF_prop, hVC_prop⟩ := preimage_face_euclideanStdSimplex_properties hn hG hσ hextG
  have hσ_abs (i : Fin n) : |σ i| = 1 := by rcases hσ i with h | h <;> simp [h]
  have hpos_ne_neg (i j : Fin n) : idxNeg j ≠ idxPos i := by
    rcases hσ j with hj1 | hjm1 <;> rcases hσ i with hi1 | him1
    · simp [idxNeg, idxPos, hj1, hi1, Fin.ext_iff]; omega
    · have h1ne : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [idxNeg, idxPos, hj1, him1, h1ne, ite_true, ite_false, ne_eq, Fin.ext_iff]
      intro h
      have hij : j.1 = i.1 := by omega
      have hjie : j = i := Fin.ext hij
      rw [← hjie, hj1] at him1; exact h1ne him1.symm
    · have h1ne : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [idxNeg, idxPos, hjm1, hi1, h1ne, ite_true, ite_false, ne_eq, Fin.ext_iff]
      intro h
      have hij : j.1 = i.1 := by omega
      have hjie : j = i := Fin.ext hij
      rw [hjie, hi1] at hjm1; exact h1ne hjm1.symm
    · have h1ne : (-1 : ℝ) ≠ 1 := by norm_num
      simp [idxNeg, idxPos, hjm1, him1, h1ne, Fin.ext_iff]; omega
  have hcoord_diff (x y : EuclideanSpace ℝ (Fin (2 * n))) (hx : x ∈ F)
      (hy : y ∈ vertexComp C F) (i : Fin n) (hi : i ∈ S) :
      |A (y - x) i| = x (idxPos i) + y (idxNeg i) := by
    have hx_neg : x (idxNeg i) = 0 := (hF_prop x hx).2 (idxNeg i) fun j _ ↦ hpos_ne_neg j i
    have hy_pos : y (idxPos i) = 0 := (hVC_prop y hy).2.2 i hi
    have hx_nn : 0 ≤ x (idxPos i) := hx.2.1 (idxPos i)
    have hy_nn : 0 ≤ y (idxNeg i) := (hVC_prop y hy).1 (idxNeg i)
    rw [map_sub, PiLp.sub_apply]
    rcases hσ i with h1 | hm1
    · have hidxP : idxPos i = ⟨i.1, by omega⟩ := by simp [idxPos, h1]
      have hidxN : idxNeg i = ⟨n + i.1, by omega⟩ := by simp [idxNeg, h1]
      rw [hidxP] at hy_pos hx_nn
      rw [hidxN] at hx_neg hy_nn
      change |(signedDiffMap n y) i - (signedDiffMap n x) i| = x (idxPos i) + y (idxNeg i)
      rw [signedDiffMap_apply, signedDiffMap_apply, hx_neg, hy_pos, sub_zero, zero_sub,
        neg_sub_left, abs_neg, abs_of_nonneg (add_nonneg hx_nn hy_nn), hidxP, hidxN]
    · have h1ne : (-1 : ℝ) ≠ 1 := by norm_num
      have hidxP : idxPos i = ⟨n + i.1, by omega⟩ := by simp [idxPos, hm1, h1ne]
      have hidxN : idxNeg i = ⟨i.1, by omega⟩ := by simp [idxNeg, hm1, h1ne]
      rw [hidxP] at hy_pos hx_nn
      rw [hidxN] at hx_neg hy_nn
      change |(signedDiffMap n y) i - (signedDiffMap n x) i| = x (idxPos i) + y (idxNeg i)
      rw [signedDiffMap_apply, signedDiffMap_apply, hx_neg, hy_pos, sub_zero, zero_sub,
        sub_neg_eq_add, abs_of_nonneg (add_nonneg hy_nn hx_nn), hidxP, hidxN, add_comm]
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
  have hD_dist : setDist G (vertexComp D G) = setDist G (vertexComp (A '' C) G) := by
    change setDist G (vertexComp (ConvexBody.euclideanUnitCrosspolytope n : Set _) G) = _
    rw [hD_eq]
  rw [hD_dist]
  split_ifs with hlt
  · refine le_antisymm ?_ ?_
    · obtain ⟨j₀, hj₀notS⟩ : ∃ j₀ : Fin n, j₀ ∉ S := by
        by_contra hall; push Not at hall
        have hcard : S.card = n := by
          rw [show S = Finset.univ from Finset.eq_univ_of_forall hall, Finset.card_univ,
            Fintype.card_fin]
        omega
      let x₀ : EuclideanSpace ℝ (Fin (2 * n)) :=
        ∑ i ∈ S, (S.card : ℝ)⁻¹ • EuclideanSpace.single (idxPos i) (1 : ℝ)
      let y₀ : EuclideanSpace ℝ (Fin (2 * n)) := EuclideanSpace.single ⟨j₀.1, by omega⟩ (1 : ℝ)
      have hx₀F : x₀ ∈ F := by
        refine (hFface.1.convex hCpoly.convex).sum_mem (fun _ _ ↦ inv_nonneg.mpr hS_pos.le)
          (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hS_pos.ne']) fun i hi ↦ ?_
        refine ⟨?_, extremePoints_subset
          ((extremePoints_euclideanStdSimplex (2 * n)).symm ▸ Set.mem_range_self _)⟩
        change A (EuclideanSpace.single (idxPos i) (1 : ℝ)) ∈ G
        have hAi : A (EuclideanSpace.single (idxPos i) (1 : ℝ)) =
            σ i • EuclideanSpace.single i (1 : ℝ) := by
          rcases hσ i with h1 | hm1
          · simp [A, idxPos, h1, signedDiffMap_single_pos]
          · have h1ne : (-1 : ℝ) ≠ 1 := by norm_num
            simp [A, idxPos, hm1, h1ne, signedDiffMap_single_neg]
        rw [hAi]; exact extremePoints_subset (by rw [hextG]; exact ⟨i, hi, rfl⟩)
      have hy₀VC : y₀ ∈ vertexComp C F := by
        refine subset_vertexComp
          ⟨(extremePoints_euclideanStdSimplex (2 * n)).symm ▸ Set.mem_range_self _, fun hyF ↦ ?_⟩
        have hAyG : A y₀ ∈ G := hyF.1
        have hAy : A y₀ = EuclideanSpace.single j₀ (1 : ℝ) := signedDiffMap_single_pos j₀
        have hextD : EuclideanSpace.single j₀ (1 : ℝ) ∈ D.extremePoints ℝ := by
          rw [extremePoints_euclideanUnitCrosspolytope hn]; exact ⟨j₀, true, by simp⟩
        have hextG_mem : EuclideanSpace.single j₀ (1 : ℝ) ∈ G.extremePoints ℝ := by
          rw [hG.1.extremePoints_eq]; exact ⟨hextD, hAy ▸ hAyG⟩
        rw [hextG] at hextG_mem
        obtain ⟨i, hiS, hi_eq⟩ := hextG_mem
        have hij : i = j₀ := by
          by_contra hne
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j₀) hi_eq
          rw [PiLp.smul_apply, smul_eq_mul, euclideanSpace_single_apply,
            euclideanSpace_single_apply] at h0
          simp [Ne.symm hne] at h0
        exact hj₀notS (hij ▸ hiS)
      let y₁ : EuclideanSpace ℝ (Fin (2 * n)) :=
        EuclideanSpace.single ⟨n + j₀.1, by omega⟩ (1 : ℝ)
      have hy₁VC : y₁ ∈ vertexComp C F := by
        refine subset_vertexComp
          ⟨(extremePoints_euclideanStdSimplex (2 * n)).symm ▸ Set.mem_range_self _, fun hyF ↦ ?_⟩
        have hAyG : A y₁ ∈ G := hyF.1
        have hAy : A y₁ = (-1 : ℝ) • EuclideanSpace.single j₀ (1 : ℝ) := signedDiffMap_single_neg j₀
        have hextD : (-1 : ℝ) • EuclideanSpace.single j₀ (1 : ℝ) ∈ D.extremePoints ℝ := by
          rw [extremePoints_euclideanUnitCrosspolytope hn]; exact ⟨j₀, false, by simp⟩
        have hextG_mem : (-1 : ℝ) • EuclideanSpace.single j₀ (1 : ℝ) ∈ G.extremePoints ℝ := by
          rw [hG.1.extremePoints_eq]; exact ⟨hextD, hAy ▸ hAyG⟩
        rw [hextG] at hextG_mem
        obtain ⟨i, hiS, hi_eq⟩ := hextG_mem
        have hij : i = j₀ := by
          by_contra hne
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j₀) hi_eq
          rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
            euclideanSpace_single_apply, euclideanSpace_single_apply] at h0
          simp [Ne.symm hne] at h0
        exact hj₀notS (hij ▸ hiS)
      let ym : EuclideanSpace ℝ (Fin (2 * n)) := (1 / 2 : ℝ) • y₀ + (1 / 2 : ℝ) • y₁
      have hymVC : ym ∈ vertexComp C F :=
        (convex_vertexComp C F) hy₀VC hy₁VC (by norm_num) (by norm_num) (by norm_num)
      have hAym : A ym = 0 := by
        simp only [ym, map_add, map_smul]
        change (1 / 2 : ℝ) • signedDiffMap n y₀ + (1 / 2 : ℝ) • signedDiffMap n y₁ = 0
        rw [signedDiffMap_single_pos, signedDiffMap_single_neg]
        ext i; simp
      have hAx₀ : A x₀ = ∑ i ∈ S, (S.card : ℝ)⁻¹ • (σ i • EuclideanSpace.single i (1 : ℝ)) := by
        simp only [x₀, map_sum, map_smul]
        refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
        rcases hσ i with h1 | hm1
        · simp [A, idxPos, h1, signedDiffMap_single_pos]
        · have h1ne : (-1 : ℝ) ≠ 1 := by norm_num
          simp [A, idxPos, hm1, h1ne, signedDiffMap_single_neg]
      have hnorm : ‖A (ym - x₀)‖ = 1 / Real.sqrt (S.card : ℝ) := by
        rw [map_sub, hAym, zero_sub, norm_neg, hAx₀]
        have hsq : ‖∑ i ∈ S, (S.card : ℝ)⁻¹ • (σ i • EuclideanSpace.single i (1 : ℝ))‖ ^ 2 =
            (1 / Real.sqrt (S.card : ℝ)) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          have hcoord (j : Fin n) :
              (∑ i ∈ S, (S.card : ℝ)⁻¹ • (σ i • EuclideanSpace.single i (1 : ℝ))) j =
                if j ∈ S then (S.card : ℝ)⁻¹ * σ j else 0 := by
            rw [euclideanSpace_sum_apply]
            have ht (i : Fin n) :
                ((S.card : ℝ)⁻¹ • (σ i • EuclideanSpace.single i (1 : ℝ))) j =
                  if j = i then (S.card : ℝ)⁻¹ * σ i else 0 := by
              rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
                euclideanSpace_single_apply]
              split_ifs <;> ring
            simp_rw [ht]
            split_ifs with hjS
            · rw [Finset.sum_eq_single j]
              · simp
              · intro i _ hij; simp [hij.symm]
              · exact fun h ↦ False.elim (h hjS)
            · rw [Finset.sum_eq_zero]
              intro i hiS
              have hji : j ≠ i := fun h ↦ hjS (h ▸ hiS)
              simp [hji]
          simp_rw [hcoord]
          have hsq_term (j : Fin n) :
              (if j ∈ S then (S.card : ℝ)⁻¹ * σ j else 0) ^ 2 =
                if j ∈ S then ((S.card : ℝ)⁻¹) ^ 2 else 0 := by
            split_ifs
            · rw [mul_pow, ← sq_abs (σ j), hσ_abs, one_pow, mul_one]
            · norm_num
          simp_rw [hsq_term]
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
            div_pow, one_pow, Real.sq_sqrt hS_pos.le]
          field_simp
        exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      exact hnorm ▸ setDist_image_le_norm_map_sub hCpoly hvert hG' hx₀F hymVC
    · refine (le_setDist_image_iff hCpoly hvert hG' hGD').mpr fun x hx y hy ↦ ?_
      have hsum_ge : 1 ≤ ∑ i ∈ S, |A (y - x) i| := by
        calc (1 : ℝ) = ∑ i ∈ S, x (idxPos i) := (hF_prop x hx).1.symm
          _ ≤ ∑ i ∈ S, (x (idxPos i) + y (idxNeg i)) :=
              Finset.sum_le_sum fun i _ ↦ le_add_of_nonneg_right ((hVC_prop y hy).1 _)
          _ = ∑ i ∈ S, |A (y - x) i| :=
              Finset.sum_congr rfl fun i hi ↦ (hcoord_diff x y hx hy i hi).symm
      have hcs : 1 ≤ (S.card : ℝ) * ‖A (y - x)‖ ^ 2 := by
        calc (1 : ℝ) ≤ (∑ i ∈ S, |A (y - x) i|) ^ 2 := by nlinarith
          _ ≤ (S.card : ℝ) * ∑ i ∈ S, |A (y - x) i| ^ 2 := cauchy_schwarz_sum_sq S _
          _ ≤ (S.card : ℝ) * ∑ i : Fin n, (A (y - x) i) ^ 2 := by
              refine mul_le_mul_of_nonneg_left ?_ hS_pos.le
              simp_rw [sq_abs]
              exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
          _ = (S.card : ℝ) * ‖A (y - x)‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
      have hsq : (1 / Real.sqrt (S.card : ℝ)) ^ 2 ≤ ‖A (y - x)‖ ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt hS_pos.le, div_le_iff₀ hS_pos]
        linarith
      exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
  · have hScard : S.card = n := le_antisymm (S.card_le_univ.trans (by simp)) (not_lt.mp hlt)
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hScard)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine le_antisymm ?_ ?_
    · let x₀ : EuclideanSpace ℝ (Fin (2 * n)) :=
        ∑ i : Fin n, (n : ℝ)⁻¹ • EuclideanSpace.single (idxPos i) (1 : ℝ)
      let y₀ : EuclideanSpace ℝ (Fin (2 * n)) :=
        ∑ i : Fin n, (n : ℝ)⁻¹ • EuclideanSpace.single (idxNeg i) (1 : ℝ)
      have hx₀F : x₀ ∈ F := by
        refine (hFface.1.convex hCpoly.convex).sum_mem (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_inv_cancel₀ hn_pos.ne']) fun i _ ↦ ?_
        refine ⟨?_, extremePoints_subset
          ((extremePoints_euclideanStdSimplex (2 * n)).symm ▸ Set.mem_range_self _)⟩
        change A (EuclideanSpace.single (idxPos i) (1 : ℝ)) ∈ G
        have hAi : A (EuclideanSpace.single (idxPos i) (1 : ℝ)) =
            σ i • EuclideanSpace.single i (1 : ℝ) := by
          rcases hσ i with h1 | hm1
          · simp [A, idxPos, h1, signedDiffMap_single_pos]
          · have h1ne : (-1 : ℝ) ≠ 1 := by norm_num
            simp [A, idxPos, hm1, h1ne, signedDiffMap_single_neg]
        rw [hAi]
        exact extremePoints_subset (by rw [hextG]; exact ⟨i, hSuniv ▸ Finset.mem_univ i, rfl⟩)
      have hy₀VC : y₀ ∈ vertexComp C F := by
        refine (convex_vertexComp C F).sum_mem (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_inv_cancel₀ hn_pos.ne']) fun i _ ↦ ?_
        refine subset_vertexComp
          ⟨(extremePoints_euclideanStdSimplex (2 * n)).symm ▸ Set.mem_range_self _, fun hyF ↦ ?_⟩
        have h0 := (hF_prop _ hyF).2 (idxNeg i) fun j _ ↦ hpos_ne_neg j i
        rw [euclideanSpace_single_apply] at h0
        simp at h0
      have hAx₀ : A x₀ = ∑ i : Fin n, (n : ℝ)⁻¹ • (σ i • EuclideanSpace.single i (1 : ℝ)) := by
        simp only [x₀, map_sum, map_smul]
        refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
        rcases hσ i with h1 | hm1
        · simp [A, idxPos, h1, signedDiffMap_single_pos]
        · have h1ne : (-1 : ℝ) ≠ 1 := by norm_num
          simp [A, idxPos, hm1, h1ne, signedDiffMap_single_neg]
      have hAy₀ : A y₀ = ∑ i : Fin n, (n : ℝ)⁻¹ • ((-σ i) • EuclideanSpace.single i (1 : ℝ)) := by
        simp only [y₀, map_sum, map_smul]
        refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
        rcases hσ i with h1 | hm1
        · simp [A, idxNeg, h1, signedDiffMap_single_neg]
        · have h1ne : (-1 : ℝ) ≠ 1 := by norm_num
          simp [A, idxNeg, hm1, h1ne, signedDiffMap_single_pos]
      have hnorm : ‖A (y₀ - x₀)‖ = 2 / Real.sqrt (n : ℝ) := by
        have hsq : ‖A (y₀ - x₀)‖ ^ 2 = (2 / Real.sqrt (n : ℝ)) ^ 2 := by
          rw [map_sub, hAy₀, hAx₀, EuclideanSpace.real_norm_sq_eq]
          have hcoord (j : Fin n) :
              (∑ i : Fin n, (n : ℝ)⁻¹ • ((-σ i) • EuclideanSpace.single i (1 : ℝ)) -
                ∑ i : Fin n, (n : ℝ)⁻¹ • (σ i • EuclideanSpace.single i (1 : ℝ))) j =
              -(2 * (n : ℝ)⁻¹ * σ j) := by
            rw [PiLp.sub_apply, euclideanSpace_sum_apply, euclideanSpace_sum_apply]
            have h1 : (∑ i : Fin n, ((n : ℝ)⁻¹ • ((-σ i) • EuclideanSpace.single i (1 : ℝ))) j) =
                -((n : ℝ)⁻¹ * σ j) := by
              rw [Finset.sum_eq_single j]
              · rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
                  euclideanSpace_single_apply]
                simp
              · intro i _ hij
                rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
                  euclideanSpace_single_apply]
                simp [hij.symm]
              · exact fun h ↦ False.elim (h (Finset.mem_univ j))
            have h2 : (∑ i : Fin n, ((n : ℝ)⁻¹ • (σ i • EuclideanSpace.single i (1 : ℝ))) j) =
                (n : ℝ)⁻¹ * σ j := by
              rw [Finset.sum_eq_single j]
              · rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
                  euclideanSpace_single_apply]
                simp
              · intro i _ hij
                rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
                  euclideanSpace_single_apply]
                simp [hij.symm]
              · exact fun h ↦ False.elim (h (Finset.mem_univ j))
            rw [h1, h2]; ring
          simp_rw [hcoord]
          have hsq_j (j : Fin n) : (-(2 * (n : ℝ)⁻¹ * σ j)) ^ 2 = 4 * ((n : ℝ)⁻¹) ^ 2 := by
            have hσ2 : (σ j) ^ 2 = 1 := by rw [← sq_abs, hσ_abs, one_pow]
            calc (-(2 * (n : ℝ)⁻¹ * σ j)) ^ 2 = 4 * ((n : ℝ)⁻¹) ^ 2 * (σ j) ^ 2 := by ring
              _ = 4 * ((n : ℝ)⁻¹) ^ 2 := by rw [hσ2, mul_one]
          simp_rw [hsq_j]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            div_pow, Real.sq_sqrt hn_pos.le]
          field_simp; ring
        exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      exact hnorm ▸ setDist_image_le_norm_map_sub hCpoly hvert hG' hx₀F hy₀VC
    · refine (le_setDist_image_iff hCpoly hvert hG' hGD').mpr fun x hx y hy ↦ ?_
      have hy_sum_neg : ∑ i : Fin n, y (idxNeg i) = 1 := by
        have htot := (hVC_prop y hy).2.1
        have hy_pos0 : ∀ i : Fin n, y (idxPos i) = 0 := fun i ↦
          (hVC_prop y hy).2.2 i (hSuniv ▸ Finset.mem_univ i)
        rw [sum_fin_two_mul] at htot
        have hpair (i : Fin n) :
            y ⟨i.1, by omega⟩ + y ⟨n + i.1, by omega⟩ = y (idxPos i) + y (idxNeg i) := by
          rcases hσ i with h1 | hm1
          · simp [idxPos, idxNeg, h1]
          · have h1ne : (-1 : ℝ) ≠ 1 := by norm_num
            simp [idxPos, idxNeg, hm1, h1ne, add_comm]
        have hsum_eq : (∑ i : Fin n, y ⟨i.1, by omega⟩) + ∑ i : Fin n, y ⟨n + i.1, by omega⟩ =
            ∑ i : Fin n, (y (idxPos i) + y (idxNeg i)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ hpair i
        rw [hsum_eq] at htot
        simpa [hy_pos0] using htot
      have hsum_eq2 : ∑ i : Fin n, |A (y - x) i| = 2 := by
        have hx_sum : ∑ i : Fin n, x (idxPos i) = 1 := by simpa [hSuniv] using (hF_prop x hx).1
        calc ∑ i : Fin n, |A (y - x) i|
            = ∑ i : Fin n, (x (idxPos i) + y (idxNeg i)) :=
              Finset.sum_congr rfl fun i _ ↦ hcoord_diff x y hx hy i (hSuniv ▸ Finset.mem_univ i)
          _ = (∑ i : Fin n, x (idxPos i)) + ∑ i : Fin n, y (idxNeg i) := Finset.sum_add_distrib
          _ = 2 := by linarith
      have hcs : 4 ≤ (n : ℝ) * ‖A (y - x)‖ ^ 2 := by
        calc (4 : ℝ) = (∑ i : Fin n, |A (y - x) i|) ^ 2 := by rw [hsum_eq2]; norm_num
          _ ≤ (Finset.univ.card : ℝ) * ∑ i : Fin n, |A (y - x) i| ^ 2 :=
              cauchy_schwarz_sum_sq Finset.univ _
          _ = (n : ℝ) * ‖A (y - x)‖ ^ 2 := by
              simp [EuclideanSpace.real_norm_sq_eq, sq_abs]
      have hsq : (2 / Real.sqrt (n : ℝ)) ^ 2 ≤ ‖A (y - x)‖ ^ 2 := by
        rw [div_pow, Real.sq_sqrt hn_pos.le, div_le_iff₀ hn_pos]
        linarith
      exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq

/-- **Exact facial distance of the Euclidean $\ell_1$ unit ball**: for every `2 ≤ n`, the facial
distance of `ConvexBody.euclideanUnitCrosspolytope n` is `1 / Real.sqrt (n - 1 : ℕ)`. -/
theorem facialDist_euclideanUnitCrosspolytope {n : ℕ} (hn : 2 ≤ n) :
    facialDist (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))) =
      1 / Real.sqrt ((n - 1 : ℕ) : ℝ) := by
  classical
  let D : Set (EuclideanSpace ℝ (Fin n)) := ConvexBody.euclideanUnitCrosspolytope n
  have hDpoly := isPolytope_euclideanUnitCrosspolytope n
  let i₀ : Fin n := ⟨0, by omega⟩
  have he₀D : EuclideanSpace.single i₀ (1 : ℝ) ∈ D := by
    rw [← one_smul ℝ (EuclideanSpace.single i₀ (1 : ℝ))]
    exact mem_euclideanUnitCrosspolytope_signed_single i₀ 1 (by norm_num)
  have hDn : D.Nontrivial := ⟨EuclideanSpace.single i₀ 1, he₀D,
    0, by simp [D], fun h ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i₀) h
      rw [euclideanSpace_single_apply] at h0; simp at h0⟩
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine le_antisymm ?_ ?_
  · let S₀ : Finset (Fin n) := Finset.univ.erase i₀
    have hS₀_card : S₀.card = n - 1 := by simp [S₀]
    have hS₀_ne : S₀.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hGF, hGD, hextG⟩ :=
      isFace_signedBasisHull_euclideanUnitCrosspolytope hS₀_ne (σ := fun _ ↦ (1 : ℝ))
        (fun _ ↦ Or.inl rfl)
    have hdist := setDist_face_euclideanUnitCrosspolytope (by omega) hGF hGD hS₀_ne
      (fun _ ↦ Or.inl rfl) hextG
    have hlt : S₀.card < n := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), hS₀_card] at hdist
    exact hdist ▸ facialDist_le_setDist hGF hGD
  · refine (le_facialDist_iff hDpoly hDn).mpr fun G hGF hGD ↦ ?_
    obtain ⟨S, σ, hSne, hσ, -, -, hextG, -⟩ :=
      exists_face_decomp_euclideanUnitCrosspolytope hGF hGD
    rw [setDist_face_euclideanUnitCrosspolytope (by omega) hGF hGD hSne hσ hextG]
    split_ifs with hlt
    · have hle_nat : S.card ≤ n - 1 := by omega
      have hle_real : (S.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
      have hS_pos : 0 < Real.sqrt (S.card : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr hSne.card_pos)
      exact one_div_le_one_div_of_le hS_pos (Real.sqrt_le_sqrt hle_real)
    · have hn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      calc 1 / Real.sqrt ((n - 1 : ℕ) : ℝ)
          ≤ 2 / Real.sqrt (n : ℝ) := by
            rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn1_pos) hn_pos, one_mul]
            have hsq : (Real.sqrt (n : ℝ)) ^ 2 ≤ (2 * Real.sqrt ((n - 1 : ℕ) : ℝ)) ^ 2 := by
              rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hn1_pos.le]
              have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
                simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
              have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
              linarith
            exact (sq_le_sq₀ hn_pos.le (by positivity)).mp hsq

/-- For `n = 1`, the Euclidean $\ell_1$ unit ball is $[-1, 1] \subseteq \mathbb{R}^1$ and has
facial distance `2`. -/
theorem facialDist_euclideanUnitCrosspolytope_one :
    facialDist (ConvexBody.euclideanUnitCrosspolytope 1 : Set (EuclideanSpace ℝ (Fin 1))) = 2 := by
  let D : Set (EuclideanSpace ℝ (Fin 1)) := ConvexBody.euclideanUnitCrosspolytope 1
  have hDpoly := isPolytope_euclideanUnitCrosspolytope 1
  have he₀D : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ D := by
    rw [← one_smul ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))]
    exact mem_euclideanUnitCrosspolytope_signed_single 0 1 (by norm_num)
  have hDn : D.Nontrivial := ⟨EuclideanSpace.single 0 1, he₀D, 0, by simp [D], fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
    rw [euclideanSpace_single_apply] at h0; simp at h0⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨hGF, hGD, hextG⟩ := isFace_signedBasisHull_euclideanUnitCrosspolytope
      (S := ({0} : Finset (Fin 1))) (Finset.singleton_nonempty 0) (σ := fun _ ↦ (1 : ℝ))
      (fun _ ↦ Or.inl rfl)
    have hdist := setDist_face_euclideanUnitCrosspolytope (le_rfl) hGF hGD
      (Finset.singleton_nonempty 0) (fun _ ↦ Or.inl rfl) hextG
    simp only [Finset.card_singleton, Nat.lt_irrefl, ite_false, Nat.cast_one, Real.sqrt_one,
      div_one] at hdist
    exact hdist ▸ facialDist_le_setDist hGF hGD
  · refine (le_facialDist_iff hDpoly hDn).mpr fun G hGF hGD ↦ ?_
    obtain ⟨S, σ, hSne, hσ, -, -, hextG, -⟩ :=
      exists_face_decomp_euclideanUnitCrosspolytope hGF hGD
    rw [setDist_face_euclideanUnitCrosspolytope le_rfl hGF hGD hSne hσ hextG]
    have hScard : S.card = 1 := le_antisymm (S.card_le_univ.trans (by simp)) hSne.card_pos
    simp [hScard]

/-- For `1 ≤ n`, the Euclidean diameter of `ConvexBody.euclideanUnitCrosspolytope n` is `2`. -/
theorem diam_euclideanUnitCrosspolytope {n : ℕ} (hn : 1 ≤ n) :
    Metric.diam (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))) = 2 := by
  let D : Set (EuclideanSpace ℝ (Fin n)) := ConvexBody.euclideanUnitCrosspolytope n
  have hnorm_le_one (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ D) : ‖x‖ ≤ 1 := by
    have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, one_pow]
      have hx' : x ∈ ConvexBody.euclideanUnitCrosspolytope n := hx
      have hsum : ∑ i : Fin n, |x i| ≤ 1 := (ConvexBody.mem_euclideanUnitCrosspolytope).mp hx'
      have hle1 (i : Fin n) : |x i| ≤ 1 :=
        (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans hsum
      calc ∑ i : Fin n, (x i) ^ 2 = ∑ i : Fin n, |x i| * |x i| := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [← sq, sq_abs]
        _ ≤ ∑ i : Fin n, 1 * |x i| := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hle1 i) (abs_nonneg _)
        _ ≤ 1 := by simpa using hsum
    exact (sq_le_sq₀ (norm_nonneg x) zero_le_one).mp hsq
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_
    rw [dist_eq_norm]
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 1 + 1 := add_le_add (hnorm_le_one x hx) (hnorm_le_one y hy)
      _ = 2 := by norm_num
  · let i₀ : Fin n := ⟨0, by omega⟩
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
    have he₀ : e₀ ∈ D := by
      rw [← one_smul ℝ e₀]
      exact mem_euclideanUnitCrosspolytope_signed_single i₀ 1 (by norm_num)
    have hne₀ : -e₀ ∈ D := by
      rw [← neg_one_smul ℝ e₀]
      exact mem_euclideanUnitCrosspolytope_signed_single i₀ (-1) (by norm_num)
    have hdist : dist e₀ (-e₀) = 2 := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ e₀, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), norm_euclideanSpace_single_one]
      norm_num
    exact hdist ▸ Metric.dist_le_diam_of_mem
      (ConvexBody.euclideanUnitCrosspolytope n).isCompact.isBounded he₀ hne₀

/-- **Facial-distance-to-diameter ratio lower bound for the $\ell_1$ unit ball**: for every
`1 ≤ n`, `1 / (2 * Real.sqrt n) ≤ facialDist (B_1^n) / Metric.diam (B_1^n)`. -/
theorem one_div_two_mul_sqrt_le_facialDist_div_diam_crosspolytope {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * Real.sqrt (n : ℝ)) ≤
      facialDist (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))) /
        Metric.diam (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [diam_euclideanUnitCrosspolytope hn]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [facialDist_euclideanUnitCrosspolytope_one]; norm_num
  · rw [facialDist_euclideanUnitCrosspolytope hn2, div_div]
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
    rw [mul_comm (Real.sqrt _) 2]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (by norm_num))

end L1UnitBall

end Papers.arxiv_2608_28971
