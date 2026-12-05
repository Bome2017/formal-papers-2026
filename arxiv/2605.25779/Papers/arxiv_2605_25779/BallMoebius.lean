module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Nasyrov, "Distortion of the triangular
   ratio metric under Moebius transformations", arXiv:2605.25779,
   https://arxiv.org/abs/2605.25779. Original paper copyright (c) 2026 S. Nasyrov, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.TriangularRatio
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Ball Möbius Transformations, Beardon Decomposition, and Inversion Identities

Higher-dimensional unit-ball Möbius machinery for the formalization of S. Nasyrov,
*Distortion of the triangular ratio metric under Moebius transformations* (`arXiv:2605.25779`),
developed over any real inner product space under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_25779.ballReflectionFn`, `Papers.arxiv_2605_25779.ballReflection`:
  canonical sphere inversion orthogonal to the unit sphere sending $0 \mapsto a$, together with
  its radial, involutive, chordal-distance, continuity, and `TauCeti.IsBallMoebius` API.
- `Papers.arxiv_2605_25779.norm_symm_zero_eq`,
  `Papers.arxiv_2605_25779.linearIsometryEquiv_of_isBallMoebius_fix_zero`,
  `Papers.arxiv_2605_25779.exists_linearIsometryEquiv_comp_ballReflection`:
  Beardon decomposition showing that every `TauCeti.IsBallMoebius` automorphism $F$ of the closed
  unit ball decomposes on the open unit ball as $F(x) = \sigma_a(U x)$ for a linear isometry
  equivalence $U : E \simeq_{\mathrm{li}} E$ and $a = F(0)$.
- `Papers.arxiv_2605_25779.one_sub_inner_ballReflectionFn`,
  `Papers.arxiv_2605_25779.triangularRatio_halfSpace_ballReflectionFn_le_of_nonneg`,
  `Papers.arxiv_2605_25779.one_lt_ballReflectionRadius`,
  `Papers.arxiv_2605_25779.two_mul_div_two_mul_sub_one_ballReflectionRadius_eq`,
  `Papers.arxiv_2605_25779.two_mul_div_two_mul_sub_one_ballReflectionRadius_le`,
  `Papers.arxiv_2605_25779.triangularRatio_halfSpace_ballReflectionFn_eq_of_neg`:
  exact half-space transformation identities under `ballReflectionFn` in both the
  external-tangency ($\langle a, e \rangle \le \|a\|^2$) and internal-tangency
  ($\|a\|^2 < \langle a, e \rangle$) regimes.
- `Papers.arxiv_2605_25779.ballReflection_denom_sq_identity`:
  exact complex polynomial identity connecting the transformed half-space denominator to the
  two-dimensional disk estimate.

## Source correspondence

Supports the proof of Corollary 2 (`\label{cor2}`, `s-metric_under_moebius_transform_arx1.tex`,
lines 285–293, `arXiv:2605.25779`) for Möbius automorphisms of the $n$-dimensional unit ball.

## Formalization Notes

None.
-/

public section

namespace TauCeti

/-- A homeomorphism of the closed unit ball preserving the open unit ball and the
Möbius cross-ratio quantity. -/
def IsBallMoebius {E : Type*} [NormedAddCommGroup E]
    (f : Equiv.Perm (Metric.closedBall (0 : E) 1)) : Prop :=
  Continuous f ∧ Continuous f.symm ∧
    (∀ x, ‖x.1‖ < 1 ↔ ‖(f x).1‖ < 1) ∧
    ∀ x y, ‖x.1‖ < 1 → ‖y.1‖ < 1 →
      ‖(f x).1 - (f y).1‖ ^ 2 / ((1 - ‖(f x).1‖ ^ 2) * (1 - ‖(f y).1‖ ^ 2)) =
        ‖x.1 - y.1‖ ^ 2 / ((1 - ‖x.1‖ ^ 2) * (1 - ‖y.1‖ ^ 2))

lemma isBallMoebius_def {E : Type*} [NormedAddCommGroup E]
    (f : Equiv.Perm (Metric.closedBall (0 : E) 1)) :
    IsBallMoebius f =
      (Continuous f ∧ Continuous f.symm ∧
        (∀ x, ‖x.1‖ < 1 ↔ ‖(f x).1‖ < 1) ∧
        ∀ x y, ‖x.1‖ < 1 → ‖y.1‖ < 1 →
          ‖(f x).1 - (f y).1‖ ^ 2 / ((1 - ‖(f x).1‖ ^ 2) * (1 - ‖(f y).1‖ ^ 2)) =
            ‖x.1 - y.1‖ ^ 2 / ((1 - ‖x.1‖ ^ 2) * (1 - ‖y.1‖ ^ 2))) := by
  unfold IsBallMoebius
  rfl

theorem IsBallMoebius.inv {E : Type*} [NormedAddCommGroup E]
    {f : Equiv.Perm (Metric.closedBall (0 : E) 1)} (hf : IsBallMoebius f) :
    IsBallMoebius f⁻¹ := by
  refine ⟨hf.2.1, hf.1, fun x ↦ ?_, fun x y hx hy ↦ ?_⟩
  · have h := hf.2.2.1 (f⁻¹ x)
    change ‖(f⁻¹ x).1‖ < 1 ↔ ‖(f (f.symm x)).1‖ < 1 at h
    rw [f.apply_symm_apply] at h
    exact h.symm
  · have hx' : ‖(f⁻¹ x).1‖ < 1 := by
      have h := hf.2.2.1 (f⁻¹ x)
      change ‖(f⁻¹ x).1‖ < 1 ↔ ‖(f (f.symm x)).1‖ < 1 at h
      rw [f.apply_symm_apply] at h
      exact h.mpr hx
    have hy' : ‖(f⁻¹ y).1‖ < 1 := by
      have h := hf.2.2.1 (f⁻¹ y)
      change ‖(f⁻¹ y).1‖ < 1 ↔ ‖(f (f.symm y)).1‖ < 1 at h
      rw [f.apply_symm_apply] at h
      exact h.mpr hy
    have h := hf.2.2.2 (f⁻¹ x) (f⁻¹ y) hx' hy'
    change ‖(f (f.symm x)).1 - (f (f.symm y)).1‖ ^ 2 /
        ((1 - ‖(f (f.symm x)).1‖ ^ 2) * (1 - ‖(f (f.symm y)).1‖ ^ 2)) =
        ‖(f⁻¹ x).1 - (f⁻¹ y).1‖ ^ 2 / ((1 - ‖(f⁻¹ x).1‖ ^ 2) * (1 - ‖(f⁻¹ y).1‖ ^ 2)) at h
    rw [f.apply_symm_apply, f.apply_symm_apply] at h
    exact h.symm

theorem IsBallMoebius.mul {E : Type*} [NormedAddCommGroup E]
    {f g : Equiv.Perm (Metric.closedBall (0 : E) 1)}
    (hf : IsBallMoebius f) (hg : IsBallMoebius g) :
    IsBallMoebius (f * g) := by
  refine ⟨hf.1.comp hg.1, hg.2.1.comp hf.2.1, fun x ↦ ?_, fun x y hx hy ↦ ?_⟩
  · exact (hg.2.2.1 x).trans (hf.2.2.1 (g x))
  · have hgx : ‖(g x).1‖ < 1 := (hg.2.2.1 x).mp hx
    have hgy : ‖(g y).1‖ < 1 := (hg.2.2.1 y).mp hy
    exact (hf.2.2.2 (g x) (g y) hgx hgy).trans (hg.2.2.2 x y hx hy)

end TauCeti

namespace Papers.arxiv_2605_25779

open Metric Set
open scoped ComplexConjugate RealInnerProductSpace

/-! ### Canonical Sphere Reflection Orthogonal to the Unit Sphere -/

section BallReflection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Canonical sphere reflection orthogonal to the unit sphere $S(0, 1)$ mapping $0 \mapsto a$
(and reducing to the identity when $a = 0$). For $a \ne 0$, this is inversion in the sphere
with center $c = \|a\|^{-2} a$ and squared radius $r^2 = (1 - \|a\|^2) / \|a\|^2$. -/
noncomputable def ballReflectionFn (a x : E) : E :=
  @ite E (a = 0) (Classical.propDecidable _) x
    (((‖a‖ ^ 2)⁻¹ • a) +
      (((1 - ‖a‖ ^ 2) / ‖a‖ ^ 2) / ‖x - (‖a‖ ^ 2)⁻¹ • a‖ ^ 2) •
        (x - (‖a‖ ^ 2)⁻¹ • a))

/-- Definitional unfolding of `ballReflectionFn`. -/
theorem ballReflectionFn_def (a x : E) :
    ballReflectionFn a x =
      @ite E (a = 0) (Classical.propDecidable _) x
        (((‖a‖ ^ 2)⁻¹ • a) +
          (((1 - ‖a‖ ^ 2) / ‖a‖ ^ 2) / ‖x - (‖a‖ ^ 2)⁻¹ • a‖ ^ 2) •
            (x - (‖a‖ ^ 2)⁻¹ • a)) := by unfold ballReflectionFn; rfl

/-- At parameter $a = 0$, `ballReflectionFn` is the identity map. -/
@[simp]
theorem ballReflectionFn_zero_param (x : E) : ballReflectionFn 0 x = x := by
  classical
  rw [ballReflectionFn_def]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)

/-- Explicit inversion formula for `ballReflectionFn` when $a \ne 0$. -/
theorem ballReflectionFn_of_ne_zero {a : E} (ha : a ≠ 0) (x : E) :
    ballReflectionFn a x =
      ((‖a‖ ^ 2)⁻¹ • a) +
        (((1 - ‖a‖ ^ 2) / ‖a‖ ^ 2) / ‖x - (‖a‖ ^ 2)⁻¹ • a‖ ^ 2) •
          (x - (‖a‖ ^ 2)⁻¹ • a) := by
  classical
  rw [ballReflectionFn_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (ha h)

omit [InnerProductSpace ℝ E] in
private lemma rSq_pos {a : E} (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1) :
    0 < (1 - ‖a‖ ^ 2) / ‖a‖ ^ 2 := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  exact div_pos (by nlinarith [norm_nonneg a]) (sq_pos_of_pos ha_pos)

private lemma norm_inv_sq_smul_eq {a : E} (ha0 : a ≠ 0) :
    ‖(‖a‖ ^ 2)⁻¹ • a‖ = ‖a‖⁻¹ := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp [ha_pos.ne']

private lemma norm_inv_sq_smul_sq {a : E} (ha0 : a ≠ 0) :
    ‖(‖a‖ ^ 2)⁻¹ • a‖ ^ 2 = 1 + (1 - ‖a‖ ^ 2) / ‖a‖ ^ 2 := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  rw [norm_inv_sq_smul_eq ha0]
  field_simp [ha_pos.ne']
  ring

/-- For $0 < \|a\| < 1$, the inversion center $c = \|a\|^{-2} a$ lies strictly outside the closed
unit ball, so $x - c \ne 0$ for every $x \in \overline{B}(0, 1)$. -/
theorem ballReflectionFn_sub_center_ne_zero {a x : E} (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1)
    (hx : x ∈ closedBall (0 : E) 1) :
    x - (‖a‖ ^ 2)⁻¹ • a ≠ 0 := by
  intro h
  have hxc : x = (‖a‖ ^ 2)⁻¹ • a := sub_eq_zero.mp h
  have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
  have hc_gt : 1 < ‖(‖a‖ ^ 2)⁻¹ • a‖ := by
    rw [norm_inv_sq_smul_eq ha0]
    exact (one_lt_inv₀ (norm_pos_iff.mpr ha0)).mpr ha1
  rw [hxc] at hx1
  linarith

/-- Exact radial identity for `ballReflectionFn`:
$1 - \|\sigma_a(x)\|^2 = r^2 (1 - \|x\|^2) / \|x - c\|^2$. -/
theorem one_sub_norm_sq_ballReflectionFn {a x : E} (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1)
    (hx : x ∈ closedBall (0 : E) 1) :
    1 - ‖ballReflectionFn a x‖ ^ 2 =
      ((1 - ‖a‖ ^ 2) / ‖a‖ ^ 2) * (1 - ‖x‖ ^ 2) / ‖x - (‖a‖ ^ 2)⁻¹ • a‖ ^ 2 := by
  set c : E := (‖a‖ ^ 2)⁻¹ • a
  set rSq : ℝ := (1 - ‖a‖ ^ 2) / ‖a‖ ^ 2
  set t : ℝ := rSq / ‖x - c‖ ^ 2
  have hxc_sq : 0 < ‖x - c‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (ballReflectionFn_sub_center_ne_zero ha0 ha1 hx))
  have hc_sq : ‖c‖ ^ 2 = 1 + rSq := norm_inv_sq_smul_sq ha0
  have hinner : 2 * ⟪c, x - c⟫ = ‖x‖ ^ 2 - ‖c‖ ^ 2 - ‖x - c‖ ^ 2 := by
    have hnorm := norm_add_sq_real c (x - c)
    rw [add_sub_cancel] at hnorm
    linarith
  have ht_mul : t * ‖x - c‖ ^ 2 = rSq := div_mul_cancel₀ rSq hxc_sq.ne'
  have hnorm_t : ‖t • (x - c)‖ ^ 2 = t * rSq := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    calc t ^ 2 * ‖x - c‖ ^ 2 = t * (t * ‖x - c‖ ^ 2) := by ring
      _ = t * rSq := by rw [ht_mul]
  have hnorm_y : ‖ballReflectionFn a x‖ ^ 2 = 1 - t * (1 - ‖x‖ ^ 2) := by
    rw [ballReflectionFn_of_ne_zero ha0]
    change ‖c + t • (x - c)‖ ^ 2 = 1 - t * (1 - ‖x‖ ^ 2)
    rw [norm_add_sq_real, real_inner_smul_right, hnorm_t]
    nlinarith [hc_sq, hinner, ht_mul]
  rw [hnorm_y]
  dsimp only [t]
  ring

/-- For $\|a\| < 1$, `ballReflectionFn a` maps the closed unit ball into itself. -/
theorem ballReflectionFn_mem_closedBall {a x : E} (ha : ‖a‖ < 1)
    (hx : x ∈ closedBall (0 : E) 1) :
    ballReflectionFn a x ∈ closedBall (0 : E) 1 := by
  by_cases ha0 : a = 0
  · subst ha0; simpa using hx
  · have hrad := one_sub_norm_sq_ballReflectionFn ha0 ha hx
    have hx_nn : 0 ≤ 1 - ‖x‖ ^ 2 := by
      have := mem_closedBall_zero_iff.mp hx
      nlinarith [norm_nonneg x]
    have hnn : 0 ≤ 1 - ‖ballReflectionFn a x‖ ^ 2 := by
      rw [hrad]
      exact div_nonneg (mul_nonneg (rSq_pos ha0 ha).le hx_nn) (sq_nonneg _)
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg (ballReflectionFn a x)]

/-- For $\|a\| < 1$ and $x \in \overline{B}(0, 1)$, $\|\sigma_a(x)\| < 1 \iff \|x\| < 1$. -/
theorem norm_ballReflectionFn_lt_one_iff {a x : E} (ha : ‖a‖ < 1)
    (hx : x ∈ closedBall (0 : E) 1) :
    ‖ballReflectionFn a x‖ < 1 ↔ ‖x‖ < 1 := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have hrad := one_sub_norm_sq_ballReflectionFn ha0 ha hx
    have hr_pos := rSq_pos ha0 ha
    have hxc_pos : 0 < ‖x - (‖a‖ ^ 2)⁻¹ • a‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (ballReflectionFn_sub_center_ne_zero ha0 ha hx))
    constructor
    · intro hlt
      have hpos : 0 < 1 - ‖ballReflectionFn a x‖ ^ 2 := by
        nlinarith [norm_nonneg (ballReflectionFn a x)]
      rw [hrad] at hpos
      have hx_pos : 0 < 1 - ‖x‖ ^ 2 :=
        (mul_pos_iff_of_pos_left hr_pos).mp ((div_pos_iff_of_pos_right hxc_pos).mp hpos)
      nlinarith [norm_nonneg x]
    · intro hlt
      have hpos : 0 < 1 - ‖ballReflectionFn a x‖ ^ 2 := by
        rw [hrad]
        exact div_pos (mul_pos hr_pos (by nlinarith [norm_nonneg x])) hxc_pos
      nlinarith [norm_nonneg (ballReflectionFn a x)]

/-- For $\|a\| < 1$ and $x \in \overline{B}(0, 1)$,
$\sigma_a(x) \in B(0, 1) \iff x \in B(0, 1)$. -/
theorem ballReflectionFn_mem_ball_iff {a x : E} (ha : ‖a‖ < 1)
    (hx : x ∈ closedBall (0 : E) 1) :
    ballReflectionFn a x ∈ ball (0 : E) 1 ↔ x ∈ ball (0 : E) 1 := by
  simpa only [mem_ball_zero_iff] using norm_ballReflectionFn_lt_one_iff ha hx

/-- For $\|a\| < 1$ and $x \in \overline{B}(0, 1)$, $\|\sigma_a(x)\| = 1 \iff \|x\| = 1$. -/
theorem norm_ballReflectionFn_eq_one_iff {a x : E} (ha : ‖a‖ < 1)
    (hx : x ∈ closedBall (0 : E) 1) :
    ‖ballReflectionFn a x‖ = 1 ↔ ‖x‖ = 1 := by
  have hy_le : ‖ballReflectionFn a x‖ ≤ 1 :=
    mem_closedBall_zero_iff.mp (ballReflectionFn_mem_closedBall ha hx)
  have hx_le : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
  have hlt := norm_ballReflectionFn_lt_one_iff ha hx
  constructor
  · intro hy1; by_contra hne; exact absurd (hlt.mpr (lt_of_le_of_ne hx_le hne)) (by linarith)
  · intro hx1; by_contra hne; exact absurd (hlt.mp (lt_of_le_of_ne hy_le hne)) (by linarith)

/-- The canonical sphere reflection sends $0$ to $a$. -/
@[simp]
theorem ballReflectionFn_zero (a : E) : ballReflectionFn a 0 = a := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  · rw [ballReflectionFn_of_ne_zero ha0]
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    have hc_sq : ‖(‖a‖ ^ 2)⁻¹ • a‖ ^ 2 = (‖a‖ ^ 2)⁻¹ := by
      rw [norm_inv_sq_smul_eq ha0, inv_pow]
    have hcoeff : ((1 - ‖a‖ ^ 2) / ‖a‖ ^ 2) / (‖a‖ ^ 2)⁻¹ = 1 - ‖a‖ ^ 2 := by
      field_simp [ha_pos.ne']
    set c : E := (‖a‖ ^ 2)⁻¹ • a
    rw [zero_sub, norm_neg, hc_sq, smul_neg, hcoeff, ← sub_eq_add_neg]
    have hsub : c - (1 - ‖a‖ ^ 2) • c = (1 - (1 - ‖a‖ ^ 2)) • c := by
      rw [sub_smul (1 : ℝ) (1 - ‖a‖ ^ 2) c, one_smul]
    rw [hsub]
    dsimp only [c]
    rw [smul_smul]
    have h1 : (1 - (1 - ‖a‖ ^ 2)) * (‖a‖ ^ 2)⁻¹ = 1 := by field_simp [ha_pos.ne']; ring
    rw [h1, one_smul]

/-- For $\|a\| < 1$, `ballReflectionFn a` is involutive on the closed unit ball. -/
theorem ballReflectionFn_involutive {a x : E} (ha : ‖a‖ < 1)
    (hx : x ∈ closedBall (0 : E) 1) :
    ballReflectionFn a (ballReflectionFn a x) = x := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  · set c : E := (‖a‖ ^ 2)⁻¹ • a
    set rSq : ℝ := (1 - ‖a‖ ^ 2) / ‖a‖ ^ 2
    set t : ℝ := rSq / ‖x - c‖ ^ 2
    have hr_pos : 0 < rSq := rSq_pos ha0 ha
    have hxc_pos : 0 < ‖x - c‖ :=
      norm_pos_iff.mpr (ballReflectionFn_sub_center_ne_zero ha0 ha hx)
    have ht_pos : 0 < t := div_pos hr_pos (sq_pos_of_pos hxc_pos)
    have hy_sub : ballReflectionFn a x - c = t • (x - c) := by
      rw [ballReflectionFn_of_ne_zero ha0]
      change c + t • (x - c) - c = t • (x - c)
      abel
    have ht_inv : rSq / ‖ballReflectionFn a x - c‖ ^ 2 = t⁻¹ := by
      rw [hy_sub, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
      dsimp only [t]
      field_simp [hr_pos.ne', hxc_pos.ne']
    rw [ballReflectionFn_of_ne_zero ha0 (ballReflectionFn a x)]
    change c + (rSq / ‖ballReflectionFn a x - c‖ ^ 2) • (ballReflectionFn a x - c) = x
    rw [ht_inv, hy_sub, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
    abel

/-- For $\|a\| < 1$, `ballReflectionFn a` sends $a$ to $0$. -/
theorem ballReflectionFn_self {a : E} (ha : ‖a‖ < 1) : ballReflectionFn a a = 0 := by
  have h := ballReflectionFn_involutive ha (mem_closedBall_self zero_le_one)
  rwa [ballReflectionFn_zero] at h

/-- Exact chordal-distance transformation under `ballReflectionFn`:
$\|\sigma_a(x) - \sigma_a(y)\| = r^2 \|x - y\| / (\|x - c\| \|y - c\|)$. -/
theorem norm_sub_ballReflectionFn {a x y : E} (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1)
    (hx : x ∈ closedBall (0 : E) 1) (hy : y ∈ closedBall (0 : E) 1) :
    ‖ballReflectionFn a x - ballReflectionFn a y‖ =
      ((1 - ‖a‖ ^ 2) / ‖a‖ ^ 2) * ‖x - y‖ /
        (‖x - (‖a‖ ^ 2)⁻¹ • a‖ * ‖y - (‖a‖ ^ 2)⁻¹ • a‖) := by
  set c : E := (‖a‖ ^ 2)⁻¹ • a
  set rSq : ℝ := (1 - ‖a‖ ^ 2) / ‖a‖ ^ 2
  set u : E := x - c
  set v : E := y - c
  have hr_pos : 0 < rSq := rSq_pos ha0 ha1
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (ballReflectionFn_sub_center_ne_zero ha0 ha1 hx)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (ballReflectionFn_sub_center_ne_zero ha0 ha1 hy)
  have hdiff : ballReflectionFn a x - ballReflectionFn a y =
      rSq • ((‖u‖ ^ 2)⁻¹ • u - (‖v‖ ^ 2)⁻¹ • v) := by
    rw [ballReflectionFn_of_ne_zero ha0 x, ballReflectionFn_of_ne_zero ha0 y]
    change (c + (rSq / ‖u‖ ^ 2) • u) - (c + (rSq / ‖v‖ ^ 2) • v) =
      rSq • ((‖u‖ ^ 2)⁻¹ • u - (‖v‖ ^ 2)⁻¹ • v)
    simp only [div_eq_mul_inv, smul_sub, smul_smul]
    abel
  have hsq : ‖(‖u‖ ^ 2)⁻¹ • u - (‖v‖ ^ 2)⁻¹ • v‖ ^ 2 = (‖x - y‖ / (‖u‖ * ‖v‖)) ^ 2 := by
    have huv : u - v = x - y := by dsimp only [u, v]; abel
    have huv_sq : ‖x - y‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := by rw [← huv, norm_sub_sq_real]
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), real_inner_smul_left, real_inner_smul_right,
      div_pow, huv_sq]
    field_simp [hu_pos.ne', hv_pos.ne']
    ring
  have hnorm_inner : ‖(‖u‖ ^ 2)⁻¹ • u - (‖v‖ ^ 2)⁻¹ • v‖ = ‖x - y‖ / (‖u‖ * ‖v‖) := by
    nlinarith [hsq, norm_nonneg ((‖u‖ ^ 2)⁻¹ • u - (‖v‖ ^ 2)⁻¹ • v),
      div_nonneg (norm_nonneg (x - y)) (mul_nonneg hu_pos.le hv_pos.le)]
  rw [hdiff, norm_smul, Real.norm_of_nonneg hr_pos.le, hnorm_inner]
  ring

/-- The canonical sphere reflection packaged as an involution of the closed unit ball. -/
noncomputable def ballReflection (a : E) (ha : ‖a‖ < 1) :
    Equiv.Perm (closedBall (0 : E) 1) where
  toFun x := ⟨ballReflectionFn a x.1, ballReflectionFn_mem_closedBall ha x.2⟩
  invFun x := ⟨ballReflectionFn a x.1, ballReflectionFn_mem_closedBall ha x.2⟩
  left_inv x := Subtype.ext (ballReflectionFn_involutive ha x.2)
  right_inv x := Subtype.ext (ballReflectionFn_involutive ha x.2)

/-- Evaluation of `ballReflection` on the underlying vector. -/
@[simp]
theorem ballReflection_coe (a : E) (ha : ‖a‖ < 1) (x : closedBall (0 : E) 1) :
    (ballReflection a ha x).1 = ballReflectionFn a x.1 := by unfold ballReflection; rfl

/-- `ballReflection` is its own equivalence inverse. -/
@[simp]
theorem ballReflection_symm (a : E) (ha : ‖a‖ < 1) :
    (ballReflection a ha).symm = ballReflection a ha := by unfold ballReflection; rfl

/-- `ballReflection` is its own group inverse in `Equiv.Perm`. -/
@[simp]
theorem ballReflection_inv (a : E) (ha : ‖a‖ < 1) :
    (ballReflection a ha)⁻¹ = ballReflection a ha := ballReflection_symm a ha

/-- The canonical sphere reflection is continuous on the closed unit ball. -/
theorem continuous_ballReflection (a : E) (ha : ‖a‖ < 1) :
    Continuous (ballReflection a ha) := by
  rw [continuous_induced_rng]
  change Continuous fun x : closedBall (0 : E) 1 ↦ (ballReflection a ha x).1
  have hcoe : (fun x : closedBall (0 : E) 1 ↦ (ballReflection a ha x).1) =
      fun x : closedBall (0 : E) 1 ↦ ballReflectionFn a x.1 := funext (ballReflection_coe a ha)
  rw [hcoe]
  by_cases ha0 : a = 0
  · subst ha0
    simpa only [ballReflectionFn_zero_param] using continuous_subtype_val
  · have hfun : (fun x : closedBall (0 : E) 1 ↦ ballReflectionFn a x.1) =
        fun x : closedBall (0 : E) 1 ↦
          ((‖a‖ ^ 2)⁻¹ • a) +
            (((1 - ‖a‖ ^ 2) / ‖a‖ ^ 2) / ‖x.1 - (‖a‖ ^ 2)⁻¹ • a‖ ^ 2) •
              (x.1 - (‖a‖ ^ 2)⁻¹ • a) := funext fun x ↦ ballReflectionFn_of_ne_zero ha0 x.1
    rw [hfun]
    have hsub : Continuous fun x : closedBall (0 : E) 1 ↦ x.1 - (‖a‖ ^ 2)⁻¹ • a :=
      continuous_subtype_val.sub continuous_const
    have hden_ne : ∀ x : closedBall (0 : E) 1, ‖x.1 - (‖a‖ ^ 2)⁻¹ • a‖ ^ 2 ≠ 0 := fun x ↦
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (ballReflectionFn_sub_center_ne_zero ha0 ha x.2))
    exact continuous_const.add ((continuous_const.div (hsub.norm.pow 2) hden_ne).smul hsub)

/-- The canonical sphere reflection is a ball Möbius transformation (`TauCeti.IsBallMoebius`). -/
theorem isBallMoebius_ballReflection (a : E) (ha : ‖a‖ < 1) :
    TauCeti.IsBallMoebius (ballReflection a ha) := by
  rw [TauCeti.isBallMoebius_def]
  refine ⟨continuous_ballReflection a ha, ?_, ?_, ?_⟩
  · rw [ballReflection_symm]
    exact continuous_ballReflection a ha
  · intro x
    rw [ballReflection_coe]
    exact (norm_ballReflectionFn_lt_one_iff ha x.2).symm
  · intro x y hx hy
    rw [ballReflection_coe, ballReflection_coe]
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      have ha1_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
      have hxc_pos : 0 < ‖x.1 - (‖a‖ ^ 2)⁻¹ • a‖ :=
        norm_pos_iff.mpr (ballReflectionFn_sub_center_ne_zero ha0 ha x.2)
      have hyc_pos : 0 < ‖y.1 - (‖a‖ ^ 2)⁻¹ • a‖ :=
        norm_pos_iff.mpr (ballReflectionFn_sub_center_ne_zero ha0 ha y.2)
      have hx1 : 0 < 1 - ‖x.1‖ ^ 2 := by nlinarith [norm_nonneg x.1]
      have hy1 : 0 < 1 - ‖y.1‖ ^ 2 := by nlinarith [norm_nonneg y.1]
      rw [norm_sub_ballReflectionFn ha0 ha x.2 y.2,
        one_sub_norm_sq_ballReflectionFn ha0 ha x.2,
        one_sub_norm_sq_ballReflectionFn ha0 ha y.2]
      field_simp [ha_pos.ne', ha1_pos.ne', hxc_pos.ne', hyc_pos.ne', hx1.ne', hy1.ne']

end BallReflection

/-! ### Beardon Decomposition of Ball Möbius Transformations -/

section BeardonDecomposition

/-- For any ball Möbius transformation $F$, $\|F^{-1}(0)\| = \|F(0)\|$. -/
theorem norm_symm_zero_eq {E : Type*} [NormedAddCommGroup E]
    {F : Equiv.Perm (closedBall (0 : E) 1)} (hF : TauCeti.IsBallMoebius F) :
    ‖(F⁻¹ ⟨0, mem_closedBall_self zero_le_one⟩).1‖ =
      ‖(F ⟨0, mem_closedBall_self zero_le_one⟩).1‖ := by
  set z₀ : closedBall (0 : E) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hz₀_lt : ‖z₀.1‖ < 1 := by simp [z₀]
  have hFinv := hF.inv
  rw [TauCeti.isBallMoebius_def] at hF hFinv
  have ha_lt : ‖(F z₀).1‖ < 1 := (hF.2.2.1 z₀).mp hz₀_lt
  have hb_lt : ‖(F⁻¹ z₀).1‖ < 1 := (hFinv.2.2.1 z₀).mp hz₀_lt
  have hrat := hF.2.2.2 (F⁻¹ z₀) z₀ hb_lt hz₀_lt
  have hFF : F (F⁻¹ z₀) = z₀ := F.apply_symm_apply z₀
  rw [hFF] at hrat
  simp only [z₀, norm_zero, sq, mul_zero, sub_zero, zero_sub, norm_neg, one_mul, mul_one] at hrat
  have ha_den : 0 < 1 - ‖(F z₀).1‖ * ‖(F z₀).1‖ := by nlinarith [norm_nonneg (F z₀).1]
  have hb_den : 0 < 1 - ‖(F⁻¹ z₀).1‖ * ‖(F⁻¹ z₀).1‖ := by nlinarith [norm_nonneg (F⁻¹ z₀).1]
  have hcross := (div_eq_div_iff ha_den.ne' hb_den.ne').mp hrat
  nlinarith [norm_nonneg (F z₀).1, norm_nonneg (F⁻¹ z₀).1]

private lemma isBallMoebius_fix_zero_norm {E : Type*} [NormedAddCommGroup E]
    {g : Equiv.Perm (closedBall (0 : E) 1)} (hg : TauCeti.IsBallMoebius g)
    (hg0 : (g ⟨0, mem_closedBall_self zero_le_one⟩).1 = 0)
    {x : closedBall (0 : E) 1} (hx : ‖x.1‖ < 1) :
    ‖(g x).1‖ = ‖x.1‖ := by
  set z₀ : closedBall (0 : E) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  rw [TauCeti.isBallMoebius_def] at hg
  have hgx_lt : ‖(g x).1‖ < 1 := (hg.2.2.1 x).mp hx
  have hrat := hg.2.2.2 x z₀ hx (by simp [z₀])
  rw [hg0] at hrat
  simp only [z₀, sub_zero, norm_zero, zero_pow two_ne_zero, mul_one] at hrat
  have hgx_den : 0 < 1 - ‖(g x).1‖ ^ 2 := by nlinarith [norm_nonneg (g x).1]
  have hx_den : 0 < 1 - ‖x.1‖ ^ 2 := by nlinarith [norm_nonneg x.1]
  have hcross := (div_eq_div_iff hgx_den.ne' hx_den.ne').mp hrat
  nlinarith [norm_nonneg (g x).1, norm_nonneg x.1]

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma isBallMoebius_fix_zero_inner {g : Equiv.Perm (closedBall (0 : E) 1)}
    (hg : TauCeti.IsBallMoebius g)
    (hg0 : (g ⟨0, mem_closedBall_self zero_le_one⟩).1 = 0)
    {x y : closedBall (0 : E) 1} (hx : ‖x.1‖ < 1) (hy : ‖y.1‖ < 1) :
    ⟪(g x).1, (g y).1⟫ = ⟪x.1, y.1⟫ := by
  have hnx : ‖(g x).1‖ = ‖x.1‖ := isBallMoebius_fix_zero_norm hg hg0 hx
  have hny : ‖(g y).1‖ = ‖y.1‖ := isBallMoebius_fix_zero_norm hg hg0 hy
  rw [TauCeti.isBallMoebius_def] at hg
  have hrat := hg.2.2.2 x y hx hy
  rw [hnx, hny] at hrat
  have hden : 0 < (1 - ‖x.1‖ ^ 2) * (1 - ‖y.1‖ ^ 2) :=
    mul_pos (by nlinarith [norm_nonneg x.1]) (by nlinarith [norm_nonneg y.1])
  have hdist_sq : ‖(g x).1 - (g y).1‖ ^ 2 = ‖x.1 - y.1‖ ^ 2 :=
    (div_left_inj₀ hden.ne').mp hrat
  have h1 := norm_sub_sq_real (g x).1 (g y).1
  have h2 := norm_sub_sq_real x.1 y.1
  rw [hnx, hny] at h1
  linarith

private lemma isBallMoebius_fix_zero_linear_comb {g : Equiv.Perm (closedBall (0 : E) 1)}
    (hg : TauCeti.IsBallMoebius g)
    (hg0 : (g ⟨0, mem_closedBall_self zero_le_one⟩).1 = 0)
    {x y z : closedBall (0 : E) 1} (hx : ‖x.1‖ < 1) (hy : ‖y.1‖ < 1) (hz : ‖z.1‖ < 1)
    {a b : ℝ} (hcomb : z.1 = a • x.1 + b • y.1) :
    (g z).1 = a • (g x).1 + b • (g y).1 := by
  have hxx := isBallMoebius_fix_zero_inner hg hg0 hx hx
  have hyy := isBallMoebius_fix_zero_inner hg hg0 hy hy
  have hzz := isBallMoebius_fix_zero_inner hg hg0 hz hz
  have hxy := isBallMoebius_fix_zero_inner hg hg0 hx hy
  have hzx := isBallMoebius_fix_zero_inner hg hg0 hz hx
  have hzy := isBallMoebius_fix_zero_inner hg hg0 hz hy
  have hyx : ⟪(g y).1, (g x).1⟫ = ⟪y.1, x.1⟫ := by rw [real_inner_comm, hxy, real_inner_comm]
  have hxz : ⟪(g x).1, (g z).1⟫ = ⟪x.1, z.1⟫ := by rw [real_inner_comm, hzx, real_inner_comm]
  have hyz : ⟪(g y).1, (g z).1⟫ = ⟪y.1, z.1⟫ := by rw [real_inner_comm, hzy, real_inner_comm]
  have hnorm_sq : ‖(g z).1 - (a • (g x).1 + b • (g y).1)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    have h0 : ⟪z.1 - (a • x.1 + b • y.1), z.1 - (a • x.1 + b • y.1)⟫ = 0 := by
      rw [hcomb, sub_self, inner_zero_left]
    rw [← h0]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hxx, hyy, hzz, hxy, hyx, hzx, hxz, hzy, hyz]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))

private lemma scale_mem_ball (x : E) {t : ℝ} (ht : ‖x‖ < t) : ‖t⁻¹ • x‖ < 1 := by
  have ht_pos : 0 < t := (norm_nonneg x).trans_lt ht
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), inv_mul_lt_iff₀ ht_pos, mul_one]
  exact ht

private noncomputable def scaleIn (x : E) (t : ℝ) (ht : ‖x‖ < t) : closedBall (0 : E) 1 :=
  ⟨t⁻¹ • x, mem_closedBall_zero_iff.mpr (scale_mem_ball x ht).le⟩

private noncomputable def extendBallMoebius (g : Equiv.Perm (closedBall (0 : E) 1)) (x : E) : E :=
  (2 * ‖x‖ + 1) • (g (scaleIn x (2 * ‖x‖ + 1) (by linarith [norm_nonneg x]))).1

private lemma extendBallMoebius_eq_of_scale {g : Equiv.Perm (closedBall (0 : E) 1)}
    (hg : TauCeti.IsBallMoebius g)
    (hg0 : (g ⟨0, mem_closedBall_self zero_le_one⟩).1 = 0)
    (x : E) {t : ℝ} (ht : ‖x‖ < t) :
    extendBallMoebius g x = t • (g (scaleIn x t ht)).1 := by
  have ht_pos : 0 < t := (norm_nonneg x).trans_lt ht
  have hs_pos : 0 < 2 * ‖x‖ + 1 := by linarith [norm_nonneg x]
  have hxs : ‖x‖ < 2 * ‖x‖ + 1 := by linarith [norm_nonneg x]
  have hcomb : (scaleIn x (2 * ‖x‖ + 1) hxs).1 = ((2 * ‖x‖ + 1)⁻¹ * t) • (scaleIn x t ht).1 +
      (0 : ℝ) • (scaleIn x t ht).1 := by
    rw [zero_smul, add_zero]
    simp only [scaleIn, smul_smul, mul_assoc, mul_inv_cancel₀ ht_pos.ne', mul_one]
  have hgp := isBallMoebius_fix_zero_linear_comb hg hg0
    (scale_mem_ball x ht) (scale_mem_ball x ht) (scale_mem_ball x hxs) hcomb
  rw [zero_smul, add_zero] at hgp
  change (2 * ‖x‖ + 1) • (g (scaleIn x (2 * ‖x‖ + 1) hxs)).1 = t • (g (scaleIn x t ht)).1
  rw [hgp, smul_smul, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]

private lemma extendBallMoebius_eq_on_ball {g : Equiv.Perm (closedBall (0 : E) 1)}
    (hg : TauCeti.IsBallMoebius g)
    (hg0 : (g ⟨0, mem_closedBall_self zero_le_one⟩).1 = 0)
    {x : closedBall (0 : E) 1} (hx : ‖x.1‖ < 1) :
    extendBallMoebius g x.1 = (g x).1 := by
  have h := extendBallMoebius_eq_of_scale hg hg0 x.1 hx
  have hsub : scaleIn x.1 1 hx = x := by ext; simp [scaleIn]
  rw [h, hsub, one_smul]

private lemma extendBallMoebius_add {g : Equiv.Perm (closedBall (0 : E) 1)}
    (hg : TauCeti.IsBallMoebius g)
    (hg0 : (g ⟨0, mem_closedBall_self zero_le_one⟩).1 = 0) (x y : E) :
    extendBallMoebius g (x + y) = extendBallMoebius g x + extendBallMoebius g y := by
  set t : ℝ := 2 * (‖x‖ + ‖y‖) + 1
  have htx : ‖x‖ < t := by dsimp only [t]; linarith [norm_nonneg x, norm_nonneg y]
  have hty : ‖y‖ < t := by dsimp only [t]; linarith [norm_nonneg x, norm_nonneg y]
  have htxy : ‖x + y‖ < t := by
    have := norm_add_le x y; dsimp only [t]; linarith [norm_nonneg x, norm_nonneg y]
  have hcomb : (scaleIn (x + y) t htxy).1 =
      (1 : ℝ) • (scaleIn x t htx).1 + (1 : ℝ) • (scaleIn y t hty).1 := by
    simp only [scaleIn, one_smul, smul_add]
  have hlin := isBallMoebius_fix_zero_linear_comb hg hg0
    (scale_mem_ball x htx) (scale_mem_ball y hty) (scale_mem_ball (x + y) htxy) hcomb
  simp only [one_smul] at hlin
  rw [extendBallMoebius_eq_of_scale hg hg0 (x + y) htxy,
    extendBallMoebius_eq_of_scale hg hg0 x htx,
    extendBallMoebius_eq_of_scale hg hg0 y hty, hlin, smul_add]

private lemma extendBallMoebius_smul {g : Equiv.Perm (closedBall (0 : E) 1)}
    (hg : TauCeti.IsBallMoebius g)
    (hg0 : (g ⟨0, mem_closedBall_self zero_le_one⟩).1 = 0) (c : ℝ) (x : E) :
    extendBallMoebius g (c • x) = c • extendBallMoebius g x := by
  set t : ℝ := 2 * (|c| + 1) * ‖x‖ + 1
  have htx : ‖x‖ < t := by dsimp only [t]; nlinarith [abs_nonneg c, norm_nonneg x]
  have htcx : ‖c • x‖ < t := by
    rw [norm_smul, Real.norm_eq_abs]; dsimp only [t]; nlinarith [abs_nonneg c, norm_nonneg x]
  have hcomb : (scaleIn (c • x) t htcx).1 =
      c • (scaleIn x t htx).1 + (0 : ℝ) • (scaleIn x t htx).1 := by
    rw [zero_smul, add_zero]
    simp only [scaleIn, smul_smul, mul_comm]
  have hlin := isBallMoebius_fix_zero_linear_comb hg hg0
    (scale_mem_ball x htx) (scale_mem_ball x htx) (scale_mem_ball (c • x) htcx) hcomb
  rw [zero_smul, add_zero] at hlin
  rw [extendBallMoebius_eq_of_scale hg hg0 (c • x) htcx,
    extendBallMoebius_eq_of_scale hg hg0 x htx, hlin, smul_smul, smul_smul, mul_comm]

private lemma extendBallMoebius_norm {g : Equiv.Perm (closedBall (0 : E) 1)}
    (hg : TauCeti.IsBallMoebius g)
    (hg0 : (g ⟨0, mem_closedBall_self zero_le_one⟩).1 = 0) (x : E) :
    ‖extendBallMoebius g x‖ = ‖x‖ := by
  have hs_pos : 0 < 2 * ‖x‖ + 1 := by linarith [norm_nonneg x]
  have hxs : ‖x‖ < 2 * ‖x‖ + 1 := by linarith [norm_nonneg x]
  change ‖(2 * ‖x‖ + 1) • (g (scaleIn x (2 * ‖x‖ + 1) hxs)).1‖ = ‖x‖
  rw [norm_smul, Real.norm_of_nonneg hs_pos.le,
    isBallMoebius_fix_zero_norm hg hg0 (scale_mem_ball x hxs)]
  simp only [scaleIn, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
    ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]

private lemma extendBallMoebius_comp_inv {g : Equiv.Perm (closedBall (0 : E) 1)}
    (hg : TauCeti.IsBallMoebius g)
    (hg0 : (g ⟨0, mem_closedBall_self zero_le_one⟩).1 = 0)
    (hg_inv0 : (g⁻¹ ⟨0, mem_closedBall_self zero_le_one⟩).1 = 0) (x : E) :
    extendBallMoebius g⁻¹ (extendBallMoebius g x) = x := by
  have hs_pos : 0 < 2 * ‖x‖ + 1 := by linarith [norm_nonneg x]
  have hxs : ‖x‖ < 2 * ‖x‖ + 1 := by linarith [norm_nonneg x]
  have hgp_lt : ‖(g (scaleIn x (2 * ‖x‖ + 1) hxs)).1‖ < 1 := by
    rw [isBallMoebius_fix_zero_norm hg hg0 (scale_mem_ball x hxs)]
    exact scale_mem_ball x hxs
  have hinv_id : g⁻¹ (g (scaleIn x (2 * ‖x‖ + 1) hxs)) = scaleIn x (2 * ‖x‖ + 1) hxs :=
    g.symm_apply_apply _
  calc extendBallMoebius g⁻¹ (extendBallMoebius g x)
      = (2 * ‖x‖ + 1) • extendBallMoebius g⁻¹ (g (scaleIn x (2 * ‖x‖ + 1) hxs)).1 :=
        extendBallMoebius_smul hg.inv hg_inv0 _ _
    _ = (2 * ‖x‖ + 1) • (g⁻¹ (g (scaleIn x (2 * ‖x‖ + 1) hxs))).1 := by
        rw [extendBallMoebius_eq_on_ball hg.inv hg_inv0 hgp_lt]
    _ = (2 * ‖x‖ + 1) • (scaleIn x (2 * ‖x‖ + 1) hxs).1 := by rw [hinv_id]
    _ = x := by simp only [scaleIn, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]

/-- Every ball Möbius transformation fixing the origin agrees on the open unit ball with a
linear isometry equivalence $U : E \simeq_{\mathrm{li}} E$. -/
theorem linearIsometryEquiv_of_isBallMoebius_fix_zero
    {g : Equiv.Perm (closedBall (0 : E) 1)} (hg : TauCeti.IsBallMoebius g)
    (hg0 : (g ⟨0, mem_closedBall_self zero_le_one⟩).1 = 0) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ x : closedBall (0 : E) 1, ‖x.1‖ < 1 → (g x).1 = U x.1 := by
  set z₀ : closedBall (0 : E) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hgz₀ : g z₀ = z₀ := Subtype.ext hg0
  have hg_inv0 : (g⁻¹ z₀).1 = 0 := by
    have h : g⁻¹ z₀ = z₀ := by
      calc g⁻¹ z₀ = g⁻¹ (g z₀) := by rw [hgz₀]
        _ = z₀ := g.symm_apply_apply z₀
    rw [h]
  have hright : ∀ x : E, extendBallMoebius g (extendBallMoebius g⁻¹ x) = x := fun x ↦ by
    have h := extendBallMoebius_comp_inv hg.inv hg_inv0 (by simpa using hg0) x
    simpa only [inv_inv] using h
  refine ⟨{
    toFun := extendBallMoebius g
    invFun := extendBallMoebius g⁻¹
    map_add' := extendBallMoebius_add hg hg0
    map_smul' := fun c x ↦ by
      simpa only [RingHom.id_apply] using extendBallMoebius_smul hg hg0 c x
    left_inv := extendBallMoebius_comp_inv hg hg0 hg_inv0
    right_inv := hright
    norm_map' := extendBallMoebius_norm hg hg0 }, ?_⟩
  intro x hx
  exact (extendBallMoebius_eq_on_ball hg hg0 hx).symm

/-- Beardon decomposition of ball Möbius transformations: for every `TauCeti.IsBallMoebius`
automorphism $F$ of the closed unit ball with $a = F(0)$, we have $\|a\| < 1$ and there exists
a linear isometry equivalence $U : E \simeq_{\mathrm{li}} E$ such that $F(x) = \sigma_a(U x)$
for all $x$ in the open unit ball. -/
theorem exists_linearIsometryEquiv_comp_ballReflection
    {F : Equiv.Perm (closedBall (0 : E) 1)} (hF : TauCeti.IsBallMoebius F) :
    ‖(F ⟨0, mem_closedBall_self zero_le_one⟩).1‖ < 1 ∧
      ∃ U : E ≃ₗᵢ[ℝ] E, ∀ x : closedBall (0 : E) 1, ‖x.1‖ < 1 →
        (F x).1 = ballReflectionFn (F ⟨0, mem_closedBall_self zero_le_one⟩).1 (U x.1) := by
  set z₀ : closedBall (0 : E) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  set a : E := (F z₀).1
  have ha : ‖a‖ < 1 := by
    have hF' := hF
    rw [TauCeti.isBallMoebius_def] at hF'
    exact (hF'.2.2.1 z₀).mp (by simp [z₀])
  refine ⟨ha, ?_⟩
  set g : Equiv.Perm (closedBall (0 : E) 1) := ballReflection a ha * F
  have hg : TauCeti.IsBallMoebius g := (isBallMoebius_ballReflection a ha).mul hF
  have hg0 : (g z₀).1 = 0 := by
    change (ballReflection a ha (F z₀)).1 = 0
    rw [ballReflection_coe]
    exact ballReflectionFn_self ha
  obtain ⟨U, hU⟩ := linearIsometryEquiv_of_isBallMoebius_fix_zero hg hg0
  refine ⟨U, fun x hx ↦ ?_⟩
  have hgx : ballReflectionFn a (F x).1 = U x.1 := by
    simpa only [g, Equiv.Perm.mul_apply, ballReflection_coe] using hU x hx
  rw [← hgx, ballReflectionFn_involutive ha (F x).2]

end InnerProduct

end BeardonDecomposition

/-! ### Higher-Dimensional Half-Space Transformation Identities -/

section HalfSpaceTransformation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inner_ball_lt_one {x e : E} (hx : x ∈ ball (0 : E) 1) (he : ‖e‖ = 1) :
    ⟪x, e⟫ < 1 := by
  rw [mem_ball_zero_iff] at hx
  calc ⟪x, e⟫ ≤ |⟪x, e⟫| := le_abs_self _
    _ ≤ ‖x‖ * ‖e‖ := abs_real_inner_le_norm x e
    _ = ‖x‖ := by rw [he, mul_one]
    _ < 1 := hx

/-- Exact higher-dimensional half-space transformation identity under `ballReflectionFn`:
for $0 < \|a\| < 1$, $\|e\| = 1$, and $x \in B(0, 1)$, letting
$c = \|a\|^{-2} a$, $r^2 = (1 - \|a\|^2)/\|a\|^2$, $e' = \sigma_a(e)$, and
$\alpha = (\|a\|^2 - \langle a, e \rangle)/(1 - \|a\|^2)$,
$$(1 - \langle \sigma_a(x), e \rangle)\,\frac{\|x - c\|^2}{r^2}
  = (1 + 2\alpha)(1 - \langle x, e' \rangle) - \alpha(1 - \|x\|^2).$$ -/
theorem one_sub_inner_ballReflectionFn {a e x : E} (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1)
    (he : ‖e‖ = 1) (hx : x ∈ ball (0 : E) 1) :
    let c : E := (‖a‖ ^ 2)⁻¹ • a
    let rSq : ℝ := (1 - ‖a‖ ^ 2) / ‖a‖ ^ 2
    let e' : E := ballReflectionFn a e
    let α : ℝ := (‖a‖ ^ 2 - ⟪a, e⟫) / (1 - ‖a‖ ^ 2)
    (1 - ⟪ballReflectionFn a x, e⟫) * ‖x - c‖ ^ 2 / rSq =
      (1 + 2 * α) * (1 - ⟪x, e'⟫) - α * (1 - ‖x‖ ^ 2) := by
  intro c rSq e' α
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have ha1_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hr_pos : 0 < rSq := rSq_pos ha0 ha1
  have hxc_pos : 0 < ‖x - c‖ :=
    norm_pos_iff.mpr (ballReflectionFn_sub_center_ne_zero ha0 ha1 (ball_subset_closedBall hx))
  have hec_pos : 0 < ‖e - c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr
    (ballReflectionFn_sub_center_ne_zero ha0 ha1 (mem_closedBall_zero_iff.mpr he.le)))
  have hc_sq : ‖c‖ ^ 2 = 1 + rSq := norm_inv_sq_smul_sq ha0
  have hce : 1 - ⟪c, e⟫ = α * rSq := by
    dsimp only [c, α, rSq]
    rw [real_inner_smul_left]
    field_simp [ha_pos.ne', ha1_pos.ne']
  have hec_sq : ‖e - c‖ ^ 2 = (1 + 2 * α) * rSq := by
    rw [norm_sub_sq_real, he, one_pow, real_inner_comm c e, hc_sq]
    linarith [hce]
  have h12α_pos : 0 < 1 + 2 * α := by nlinarith [hec_pos, hr_pos, hec_sq]
  have he'_scale : (1 + 2 * α) • e' = e + (2 * α) • c := by
    have hcoeff : rSq / ‖e - c‖ ^ 2 = (1 + 2 * α)⁻¹ := by
      rw [hec_sq]; field_simp [hr_pos.ne', h12α_pos.ne']
    have he'_eq : e' = c + (1 + 2 * α)⁻¹ • (e - c) := by
      dsimp only [e']; rw [ballReflectionFn_of_ne_zero ha0 e]
      change c + (rSq / ‖e - c‖ ^ 2) • (e - c) = c + (1 + 2 * α)⁻¹ • (e - c)
      rw [hcoeff]
    have hcancel : (1 + 2 * α) • ((1 + 2 * α)⁻¹ • (e - c)) = e - c := by
      rw [smul_smul, mul_inv_cancel₀ h12α_pos.ne', one_smul]
    rw [he'_eq, smul_add, hcancel, add_smul, one_smul]
    abel
  have hxe' : (1 + 2 * α) * ⟪x, e'⟫ = ⟪x, e⟫ + 2 * α * ⟪x, c⟫ := by
    rw [← real_inner_smul_right, he'_scale, inner_add_right, real_inner_smul_right]
  have hlhs : (1 - ⟪ballReflectionFn a x, e⟫) * ‖x - c‖ ^ 2 / rSq =
      α * ‖x - c‖ ^ 2 - ⟪x - c, e⟫ := by
    rw [ballReflectionFn_of_ne_zero ha0 x]
    change (1 - ⟪c + (rSq / ‖x - c‖ ^ 2) • (x - c), e⟫) * ‖x - c‖ ^ 2 / rSq =
      α * ‖x - c‖ ^ 2 - ⟪x - c, e⟫
    have hterm : ⟪(rSq / ‖x - c‖ ^ 2) • (x - c), e⟫ = rSq / ‖x - c‖ ^ 2 * ⟪x - c, e⟫ :=
      real_inner_smul_left _ _ _
    rw [inner_add_left, hterm]
    have hmul : (1 - (⟪c, e⟫ + rSq / ‖x - c‖ ^ 2 * ⟪x - c, e⟫)) * ‖x - c‖ ^ 2 =
        (1 - ⟪c, e⟫) * ‖x - c‖ ^ 2 - rSq * ⟪x - c, e⟫ := by
      field_simp [hxc_pos.ne']
      ring
    rw [hmul, hce]
    field_simp [hr_pos.ne']
  rw [hlhs, norm_sub_sq_real, inner_sub_left, hc_sq]
  linarith [hce, hxe']

private lemma triangularRatio_halfSpace_ballReflectionFn_eq_aux {a e u v : E}
    (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1) (he : ‖e‖ = 1)
    (hu : u ∈ ball (0 : E) 1) (hv : v ∈ ball (0 : E) 1) :
    let e' : E := ballReflectionFn a e
    let α : ℝ := (‖a‖ ^ 2 - ⟪a, e⟫) / (1 - ‖a‖ ^ 2)
    let Au : ℝ := (1 + 2 * α) * (1 - ⟪u, e'⟫) - α * (1 - ‖u‖ ^ 2)
    let Av : ℝ := (1 + 2 * α) * (1 - ⟪v, e'⟫) - α * (1 - ‖v‖ ^ 2)
    triangularRatio {x : E | ⟪x, e⟫ < 1} (ballReflectionFn a u) (ballReflectionFn a v) =
      ‖u - v‖ / Real.sqrt (‖u - v‖ ^ 2 + 4 * Au * Av) := by
  intro e' α Au Av
  set c : E := (‖a‖ ^ 2)⁻¹ • a
  set rSq : ℝ := (1 - ‖a‖ ^ 2) / ‖a‖ ^ 2
  set u' : E := ballReflectionFn a u
  set v' : E := ballReflectionFn a v
  have hr_pos : 0 < rSq := rSq_pos ha0 ha1
  have hu_cl : u ∈ closedBall (0 : E) 1 := ball_subset_closedBall hu
  have hv_cl : v ∈ closedBall (0 : E) 1 := ball_subset_closedBall hv
  have huc_pos : 0 < ‖u - c‖ :=
    norm_pos_iff.mpr (ballReflectionFn_sub_center_ne_zero ha0 ha1 hu_cl)
  have hvc_pos : 0 < ‖v - c‖ :=
    norm_pos_iff.mpr (ballReflectionFn_sub_center_ne_zero ha0 ha1 hv_cl)
  have hu'_lt : ⟪u', e⟫ < 1 :=
    inner_ball_lt_one ((ballReflectionFn_mem_ball_iff ha1 hu_cl).mpr hu) he
  have hv'_lt : ⟪v', e⟫ < 1 :=
    inner_ball_lt_one ((ballReflectionFn_mem_ball_iff ha1 hv_cl).mpr hv) he
  rw [triangularRatio_halfSpace he 1 hu'_lt hv'_lt]
  set lam : ℝ := rSq / (‖u - c‖ * ‖v - c‖)
  have hlam_pos : 0 < lam := div_pos hr_pos (mul_pos huc_pos hvc_pos)
  have hdist : ‖u' - v'‖ = lam * ‖u - v‖ := by
    rw [norm_sub_ballReflectionFn ha0 ha1 hu_cl hv_cl]; dsimp only [lam, c, rSq]; ring
  have hAu_inv : 1 - ⟪u', e⟫ = rSq * Au / ‖u - c‖ ^ 2 := by
    have h : (1 - ⟪u', e⟫) * ‖u - c‖ ^ 2 / rSq = Au :=
      one_sub_inner_ballReflectionFn ha0 ha1 he hu
    rw [← h]; field_simp [hr_pos.ne', huc_pos.ne']
  have hAv_inv : 1 - ⟪v', e⟫ = rSq * Av / ‖v - c‖ ^ 2 := by
    have h : (1 - ⟪v', e⟫) * ‖v - c‖ ^ 2 / rSq = Av :=
      one_sub_inner_ballReflectionFn ha0 ha1 he hv
    rw [← h]; field_simp [hr_pos.ne', hvc_pos.ne']
  have hrad_eq : ‖u' - v'‖ ^ 2 + 4 * (1 - ⟪u', e⟫) * (1 - ⟪v', e⟫) =
      lam ^ 2 * (‖u - v‖ ^ 2 + 4 * Au * Av) := by
    rw [hdist, hAu_inv, hAv_inv]; dsimp only [lam]; field_simp [huc_pos.ne', hvc_pos.ne']
  rw [hrad_eq, hdist, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam_pos.le,
    mul_div_mul_left _ _ hlam_pos.ne']

/-- External-tangency half-space transformation ($\langle a, e \rangle \le \|a\|^2$, i.e.,
$\alpha \ge 0$): `ballReflectionFn a` does not increase the supporting half-space triangular
ratio when moving from the target half-space $\{x \mid \langle x, e \rangle < 1\}$ to the
reflected supporting half-space $\{x \mid \langle x, \sigma_a(e) \rangle < 1\}$. -/
theorem triangularRatio_halfSpace_ballReflectionFn_le_of_nonneg {a e u v : E}
    (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1) (he : ‖e‖ = 1) (hα : ⟪a, e⟫ ≤ ‖a‖ ^ 2)
    (hu : u ∈ ball (0 : E) 1) (hv : v ∈ ball (0 : E) 1) :
    triangularRatio {x : E | ⟪x, e⟫ < 1} (ballReflectionFn a u) (ballReflectionFn a v) ≤
      triangularRatio {x : E | ⟪x, ballReflectionFn a e⟫ < 1} u v := by
  set e' : E := ballReflectionFn a e
  set α : ℝ := (‖a‖ ^ 2 - ⟪a, e⟫) / (1 - ‖a‖ ^ 2)
  have he' : ‖e'‖ = 1 :=
    (norm_ballReflectionFn_eq_one_iff ha1 (mem_closedBall_zero_iff.mpr he.le)).mpr he
  have hα_nn : 0 ≤ α := div_nonneg (sub_nonneg.mpr hα) (by nlinarith [norm_nonneg a])
  have hu_lt : ⟪u, e'⟫ < 1 := inner_ball_lt_one hu he'
  have hv_lt : ⟪v, e'⟫ < 1 := inner_ball_lt_one hv he'
  rw [triangularRatio_halfSpace_ballReflectionFn_eq_aux ha0 ha1 he hu hv,
    triangularRatio_halfSpace he' 1 hu_lt hv_lt]
  have hA_ge : ∀ x : E, 1 - ⟪x, e'⟫ ≤ (1 + 2 * α) * (1 - ⟪x, e'⟫) - α * (1 - ‖x‖ ^ 2) := by
    intro x
    have hid : (1 + 2 * α) * (1 - ⟪x, e'⟫) - α * (1 - ‖x‖ ^ 2) - (1 - ⟪x, e'⟫) =
        α * ‖x - e'‖ ^ 2 := by
      rw [norm_sub_sq_real, he', one_pow]; ring
    nlinarith [mul_nonneg hα_nn (sq_nonneg ‖x - e'‖)]
  have h1 : 0 < 1 - ⟪u, e'⟫ := sub_pos.mpr hu_lt
  have h2 : 0 < 1 - ⟪v, e'⟫ := sub_pos.mpr hv_lt
  have hden_pos : 0 < Real.sqrt (‖u - v‖ ^ 2 + 4 * (1 - ⟪u, e'⟫) * (1 - ⟪v, e'⟫)) :=
    Real.sqrt_pos.mpr (by nlinarith [sq_nonneg ‖u - v‖])
  have hrad_le : ‖u - v‖ ^ 2 + 4 * (1 - ⟪u, e'⟫) * (1 - ⟪v, e'⟫) ≤
      ‖u - v‖ ^ 2 +
        4 * ((1 + 2 * α) * (1 - ⟪u, e'⟫) - α * (1 - ‖u‖ ^ 2)) *
          ((1 + 2 * α) * (1 - ⟪v, e'⟫) - α * (1 - ‖v‖ ^ 2)) := by
    nlinarith [hA_ge u, hA_ge v]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hden_pos (Real.sqrt_le_sqrt hrad_le)

/-- In the internal-tangency regime ($\|a\|^2 < \langle a, e \rangle$), the radius parameter
$R = (1 - \|a\|^2) / (2(\langle a, e \rangle - \|a\|^2))$ satisfies $1 < R$. -/
theorem one_lt_ballReflectionRadius {a e : E} (ha1 : ‖a‖ < 1) (he : ‖e‖ = 1)
    (hα : ‖a‖ ^ 2 < ⟪a, e⟫) :
    1 < (1 - ‖a‖ ^ 2) / (2 * (⟪a, e⟫ - ‖a‖ ^ 2)) := by
  rw [one_lt_div (by linarith)]
  have hea_ne : e - a ≠ 0 := fun h ↦ by have heq := sub_eq_zero.mp h; rw [heq] at he; linarith
  have hea_pos : 0 < ‖e - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hea_ne)
  rw [norm_sub_sq_real, he, one_pow, real_inner_comm a e] at hea_pos
  linarith

/-- Exact algebraic value of the distortion ratio $2R / (2R - 1)$ when
$\|a\|^2 < \langle a, e \rangle$: $2R / (2R - 1) = (1 - \|a\|^2) / (1 - \langle a, e \rangle)$. -/
theorem two_mul_div_two_mul_sub_one_ballReflectionRadius_eq {a e : E} (ha1 : ‖a‖ < 1)
    (he : ‖e‖ = 1) (hα : ‖a‖ ^ 2 < ⟪a, e⟫) :
    let R : ℝ := (1 - ‖a‖ ^ 2) / (2 * (⟪a, e⟫ - ‖a‖ ^ 2))
    2 * R / (2 * R - 1) = (1 - ‖a‖ ^ 2) / (1 - ⟪a, e⟫) := by
  intro R
  have hden_pos : 0 < ⟪a, e⟫ - ‖a‖ ^ 2 := sub_pos.mpr hα
  have h1ae_pos : 0 < 1 - ⟪a, e⟫ := sub_pos.mpr (inner_ball_lt_one (mem_ball_zero_iff.mpr ha1) he)
  have h2R : 2 * R = (1 - ‖a‖ ^ 2) / (⟪a, e⟫ - ‖a‖ ^ 2) := by
    dsimp only [R]; field_simp [hden_pos.ne']
  have h2R1 : 2 * R - 1 = (1 - ⟪a, e⟫) / (⟪a, e⟫ - ‖a‖ ^ 2) := by
    rw [h2R]; field_simp [hden_pos.ne']; ring
  rw [h2R1, h2R]
  field_simp [hden_pos.ne', h1ae_pos.ne']

/-- Sharp upper bound on the distortion factor when $\|a\|^2 < \langle a, e \rangle$:
$2R / (2R - 1) \le 1 + \|a\|$. -/
theorem two_mul_div_two_mul_sub_one_ballReflectionRadius_le {a e : E} (ha1 : ‖a‖ < 1)
    (he : ‖e‖ = 1) (hα : ‖a‖ ^ 2 < ⟪a, e⟫) :
    let R : ℝ := (1 - ‖a‖ ^ 2) / (2 * (⟪a, e⟫ - ‖a‖ ^ 2))
    2 * R / (2 * R - 1) ≤ 1 + ‖a‖ := by
  intro R
  rw [two_mul_div_two_mul_sub_one_ballReflectionRadius_eq ha1 he hα]
  have hae_le : ⟪a, e⟫ ≤ ‖a‖ := by
    calc ⟪a, e⟫ ≤ |⟪a, e⟫| := le_abs_self _
      _ ≤ ‖a‖ * ‖e‖ := abs_real_inner_le_norm a e
      _ = ‖a‖ := by rw [he, mul_one]
  have h1a_pos : 0 < 1 - ‖a‖ := sub_pos.mpr ha1
  calc (1 - ‖a‖ ^ 2) / (1 - ⟪a, e⟫)
      ≤ (1 - ‖a‖ ^ 2) / (1 - ‖a‖) :=
        div_le_div_of_nonneg_left (by nlinarith [norm_nonneg a]) h1a_pos (by linarith)
    _ = 1 + ‖a‖ := by field_simp [h1a_pos.ne']; ring

/-- Internal-tangency half-space transformation ($\|a\|^2 < \langle a, e \rangle$, i.e.,
$\alpha < 0$): exact formula for the transformed half-space triangular ratio in terms of
$R = (1 - \|a\|^2) / (2(\langle a, e \rangle - \|a\|^2))$ and $e' = \sigma_a(e)$. -/
theorem triangularRatio_halfSpace_ballReflectionFn_eq_of_neg {a e u v : E}
    (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1) (he : ‖e‖ = 1) (hα : ‖a‖ ^ 2 < ⟪a, e⟫)
    (hu : u ∈ ball (0 : E) 1) (hv : v ∈ ball (0 : E) 1) :
    let R : ℝ := (1 - ‖a‖ ^ 2) / (2 * (⟪a, e⟫ - ‖a‖ ^ 2))
    let e' : E := ballReflectionFn a e
    triangularRatio {x : E | ⟪x, e⟫ < 1} (ballReflectionFn a u) (ballReflectionFn a v) =
      R * ‖u - v‖ /
        Real.sqrt (R ^ 2 * ‖u - v‖ ^ 2 +
          ((1 - ‖u‖ ^ 2) + 2 * (R - 1) * (1 - ⟪u, e'⟫)) *
            ((1 - ‖v‖ ^ 2) + 2 * (R - 1) * (1 - ⟪v, e'⟫))) := by
  intro R e'
  set α : ℝ := (‖a‖ ^ 2 - ⟪a, e⟫) / (1 - ‖a‖ ^ 2)
  have hR_pos : 0 < R := zero_lt_one.trans (one_lt_ballReflectionRadius ha1 he hα)
  have h1a_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hden_pos : 0 < ⟪a, e⟫ - ‖a‖ ^ 2 := sub_pos.mpr hα
  have hαR : α = -1 / (2 * R) := by
    dsimp only [α, R]; field_simp [h1a_pos.ne', hden_pos.ne']; ring
  have hAx : ∀ x : E,
      (1 + 2 * α) * (1 - ⟪x, e'⟫) - α * (1 - ‖x‖ ^ 2) =
        ((1 - ‖x‖ ^ 2) + 2 * (R - 1) * (1 - ⟪x, e'⟫)) / (2 * R) := fun x ↦ by
    rw [hαR]; field_simp [hR_pos.ne']; ring
  rw [triangularRatio_halfSpace_ballReflectionFn_eq_aux ha0 ha1 he hu hv]
  dsimp only [e']
  rw [hAx u, hAx v]
  set Bu : ℝ := (1 - ‖u‖ ^ 2) + 2 * (R - 1) * (1 - ⟪u, e'⟫)
  set Bv : ℝ := (1 - ‖v‖ ^ 2) + 2 * (R - 1) * (1 - ⟪v, e'⟫)
  have hinner_eq : R ^ 2 * (‖u - v‖ ^ 2 + 4 * (Bu / (2 * R)) * (Bv / (2 * R))) =
      R ^ 2 * ‖u - v‖ ^ 2 + Bu * Bv := by field_simp [hR_pos.ne']; ring
  have hden : R * Real.sqrt (‖u - v‖ ^ 2 + 4 * (Bu / (2 * R)) * (Bv / (2 * R))) =
      Real.sqrt (R ^ 2 * ‖u - v‖ ^ 2 + Bu * Bv) := by
    rw [← hinner_eq, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR_pos.le]
  rw [← mul_div_mul_left ‖u - v‖ _ hR_pos.ne', hden]

end HalfSpaceTransformation

/-! ### Exact Two-Dimensional Complex Polynomial Identity -/

section ComplexIdentity

/-- Exact complex polynomial identity relating the transformed half-space quadratic denominator
to the two-dimensional complex norm expression:
$$R^2 |z_1 - z_2|^2 + \big((1 - |z_1|^2) + 2(R - 1)(1 - \mathrm{Re}(z_1 \bar{x}))\big)
    \big((1 - |z_2|^2) + 2(R - 1)(1 - \mathrm{Re}(z_2 \bar{x}))\big)$$
$$= |(2R - 1) - (R - 1)(\bar{x} z_1 + x \bar{z}_2) - z_1 \bar{z}_2|^2
    + (R - 1)^2 (1 - |x|^2) |z_1 - z_2|^2.$$ -/
theorem ballReflection_denom_sq_identity (z₁ z₂ x : ℂ) (R : ℝ) :
    R ^ 2 * ‖z₁ - z₂‖ ^ 2 +
        ((1 - ‖z₁‖ ^ 2) + 2 * (R - 1) * (1 - (z₁ * conj x).re)) *
          ((1 - ‖z₂‖ ^ 2) + 2 * (R - 1) * (1 - (z₂ * conj x).re)) =
      ‖(2 * R - 1 : ℂ) - (R - 1 : ℂ) * (conj x * z₁ + x * conj z₂) - z₁ * conj z₂‖ ^ 2 +
        (R - 1) ^ 2 * (1 - ‖x‖ ^ 2) * ‖z₁ - z₂‖ ^ 2 := by
  have h2re : (2 : ℂ).re = 2 := rfl
  have h2im : (2 : ℂ).im = 0 := rfl
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im, h2re, h2im]
  ring

end ComplexIdentity

end Papers.arxiv_2605_25779
