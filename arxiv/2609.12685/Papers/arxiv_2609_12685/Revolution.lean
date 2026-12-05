module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Segal, "Self-dual sets up to a
   translation: a negative answer to Milman's question", arXiv:2609.12685,
   https://arxiv.org/abs/2609.12685. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.Convex.PolarSection
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Bodies of Revolution and General Self-Dual Bodies up to Translation

This module formalizes Section 3.3 and the general-dimension theorems
(`\label{thm-main1}` and its corollary for `K + T = Kᵒ + Tᵒ`) from Alex Segal's preprint
*Self-dual sets up to a translation: a negative answer to Milman's question* (`arXiv:2609.12685`):

- **Axis-symmetric planar sets (`IsAxisSymmetric2`)**: sets $L \subseteq \mathbb{R}^2$ invariant
  under reflection $(x_1, x_2) \mapsto (x_1, -x_2)$ across the first coordinate axis, along with
  invariance under one-sided polarity (`IsAxisSymmetric2.oneSidedPolar`) and axial translations
  (`IsAxisSymmetric2.vadd_axis`).
- **Body of revolution (`revolutionSet`, `revolutionBody`)**: for $n \ge 2$ and an axis-symmetric
  convex body $L \subseteq \mathbb{R}^2$ with $0 \in \mathrm{int}(L)$, the body of revolution
  $\mathcal{R}_n(L) = \{(x_1, x') \in \mathbb{R} \oplus \mathbb{R}^{n-1} : (x_1, \|x'\|) \in L\}$
  is a compact convex body containing the origin in its interior
  (`zero_mem_interior_revolutionBody`).
- **Polarity, axial shift, and injectivity (`polarBody_revolutionBody_eq`,
  `revolutionBody_vadd_axis`, `revolutionBody_injective_of_axisSymm`)**:
  $\mathcal{R}_n(L)^\circ = \mathcal{R}_n(L^\circ)$,
  $\mathcal{R}_n(L + c e_1) = \mathcal{R}_n(L) + c e_1$, and $\mathcal{R}_n$ is injective on
  axis-symmetric planar convex bodies.
- **General-dimension reduction (`exists_ne_convexBody_polarBody_eq_vadd_of_planar`)**: for
  every $n \ge 2$ and every $s \in \mathbb{R}^n$, rotating the revolved planar bodies yields
  distinct convex bodies $K_1, K_2 \subseteq \mathbb{R}^n$ with $K_i^\circ = K_i - s$.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

- Section 3.3:
  `IsAxisSymmetric2`, `IsAxisSymmetric2.oneSidedPolar`, `IsAxisSymmetric2.polarBody`,
  `IsAxisSymmetric2.vadd_axis`, `revolutionSet`, `convex_revolutionSet`,
  `isCompact_revolutionSet`, `nonempty_revolutionSet`, `zero_mem_interior_revolutionSet`,
  `revolutionBody`, `zero_mem_interior_revolutionBody`, `revolutionBody_vadd_axis`,
  `revolutionBody_injective_of_axisSymm`.
- `\label{prop:polar-revolution}`:
  `polarBody_revolutionBody_eq`.
- `\label{thm-main1}` (general-dimension reduction):
  `exists_ne_convexBody_polarBody_eq_vadd_of_planar`.
-/

namespace Papers.arxiv_2609_12685

public section

open Set
open scoped Pointwise Topology RealInnerProductSpace

/-! ### Axis symmetry in the plane -/

/-- A subset `L ⊆ ℝ²` is symmetric with respect to the first coordinate axis if
`(x₀, x₁) ∈ L` implies `(x₀, -x₁) ∈ L`. -/
def IsAxisSymmetric2 (L : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ x ∈ L, EuclideanSpace.single 0 (x 0) - EuclideanSpace.single 1 (x 1) ∈ L

/-- Definitional unfolding of `IsAxisSymmetric2`. -/
theorem isAxisSymmetric2_def :
    IsAxisSymmetric2 =
      fun L ↦ ∀ x ∈ L, EuclideanSpace.single 0 (x 0) - EuclideanSpace.single 1 (x 1) ∈ L := by
  funext L; rw [IsAxisSymmetric2]

/-- Membership criterion for `IsAxisSymmetric2`. -/
@[simp]
theorem isAxisSymmetric2_iff (L : Set (EuclideanSpace ℝ (Fin 2))) :
    IsAxisSymmetric2 L ↔
      ∀ x ∈ L, EuclideanSpace.single 0 (x 0) - EuclideanSpace.single 1 (x 1) ∈ L := by
  rw [IsAxisSymmetric2]

private noncomputable def axisReflect2 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (x 0) - EuclideanSpace.single 1 (x 1)

private lemma axisReflect2_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : axisReflect2 x 0 = x 0 := by
  simp [axisReflect2, PiLp.sub_apply]

private lemma axisReflect2_apply_one (x : EuclideanSpace ℝ (Fin 2)) : axisReflect2 x 1 = -x 1 := by
  simp [axisReflect2, PiLp.sub_apply]

private lemma axisReflect2_involutive (x : EuclideanSpace ℝ (Fin 2)) :
    axisReflect2 (axisReflect2 x) = x := by
  ext i; fin_cases i <;> simp [axisReflect2_apply_zero, axisReflect2_apply_one]

private lemma inner_axisReflect2 (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (axisReflect2 x) (axisReflect2 y) = inner ℝ x y := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, axisReflect2_apply_zero,
    axisReflect2_apply_one, RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_axisReflect2_left (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (axisReflect2 x) y = inner ℝ x (axisReflect2 y) := by
  rw [← inner_axisReflect2 (axisReflect2 x) y, axisReflect2_involutive]

private lemma single_add_single_eq_self (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace.single 0 (x 0) + EuclideanSpace.single 1 (x 1) = x := by
  ext i; fin_cases i <;> simp

private lemma axisReflect2_eq_add_neg (x : EuclideanSpace ℝ (Fin 2)) :
    axisReflect2 x = EuclideanSpace.single 0 (x 0) + EuclideanSpace.single 1 (-x 1) := by
  ext i; fin_cases i <;> simp [axisReflect2_apply_zero, axisReflect2_apply_one]

private lemma IsAxisSymmetric2.abs_mem {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : IsAxisSymmetric2 L) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ L) :
    EuclideanSpace.single 0 (x 0) + EuclideanSpace.single 1 |x 1| ∈ L := by
  rcases le_total 0 (x 1) with hpos | hneg
  · rw [abs_of_nonneg hpos, single_add_single_eq_self]; exact hx
  · rw [abs_of_nonpos hneg, ← axisReflect2_eq_add_neg]; exact hL x hx

private lemma IsAxisSymmetric2.neg_abs_mem {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : IsAxisSymmetric2 L) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ L) :
    EuclideanSpace.single 0 (x 0) + EuclideanSpace.single 1 (-|x 1|) ∈ L := by
  have hrefl := hL _ (hL.abs_mem hx)
  simp only [PiLp.add_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one, add_zero,
    one_ne_zero, zero_add] at hrefl
  convert hrefl using 1; ext i; fin_cases i <;> simp

private lemma IsAxisSymmetric2.mem_of_abs_le {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : IsAxisSymmetric2 L) (hL_conv : Convex ℝ L)
    {a b c : ℝ} (hab : EuclideanSpace.single 0 a + EuclideanSpace.single 1 b ∈ L)
    (hcb : |c| ≤ |b|) :
    EuclideanSpace.single 0 a + EuclideanSpace.single 1 c ∈ L := by
  have hp : EuclideanSpace.single 0 a + EuclideanSpace.single 1 |b| ∈ L := by
    have := hL.abs_mem hab; simpa using this
  have hm : EuclideanSpace.single 0 a + EuclideanSpace.single 1 (-|b|) ∈ L := by
    have := hL.neg_abs_mem hab; simpa using this
  by_cases hb0 : |b| = 0
  · have hc0 : c = 0 := abs_nonpos_iff.mp (hb0 ▸ hcb)
    rw [hb0] at hp; simpa [hc0] using hp
  · have hb_pos : 0 < |b| := lt_of_le_of_ne (abs_nonneg b) (Ne.symm hb0)
    have hcb' : -|b| ≤ c ∧ c ≤ |b| := abs_le.mp hcb
    let u : ℝ := (|b| + c) / (2 * |b|)
    let v : ℝ := (|b| - c) / (2 * |b|)
    have hu : 0 ≤ u := div_nonneg (by linarith) (by positivity)
    have hv : 0 ≤ v := div_nonneg (by linarith) (by positivity)
    have huv : u + v = 1 := by dsimp only [u, v]; field_simp; ring
    convert hL_conv hp hm hu hv huv using 1
    ext i; fin_cases i
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, Fin.zero_eta,
        ↓reduceIte, zero_ne_one, add_zero, smul_eq_mul]
      calc a = (u + v) * a := by rw [huv, one_mul]
        _ = u * a + v * a := add_mul u v a
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, Fin.mk_one,
        one_ne_zero, ↓reduceIte, zero_add, smul_eq_mul]
      dsimp only [u, v]; field_simp; ring

/-- One-sided polarity preserves symmetry with respect to the first coordinate axis. -/
theorem IsAxisSymmetric2.oneSidedPolar {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : IsAxisSymmetric2 L) :
    IsAxisSymmetric2 (InnerProductSpace.oneSidedPolar L) := by
  intro y hy
  rw [InnerProductSpace.mem_oneSidedPolar] at hy ⊢
  intro x hx
  change inner ℝ x (axisReflect2 y) ≤ 1
  rw [← inner_axisReflect2_left]
  exact hy (axisReflect2 x) (hL x hx)

/-- Polarity on convex bodies preserves symmetry with respect to the first coordinate axis. -/
theorem IsAxisSymmetric2.polarBody {L : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (hL : IsAxisSymmetric2 (L : Set _))
    (hL0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (L : Set _)) :
    IsAxisSymmetric2 ((L.polarBody hL0 : ConvexBody _) : Set _) := by
  rw [ConvexBody.coe_polarBody]; exact hL.oneSidedPolar

/-- Translation along the first coordinate axis preserves symmetry across that axis. -/
theorem IsAxisSymmetric2.vadd_axis {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : IsAxisSymmetric2 L) (c : ℝ) :
    IsAxisSymmetric2 ((c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +ᵥ L) := by
  intro z hz
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hz ⊢
  have hrefl : axisReflect2 (-(c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) + z) =
      -(c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (EuclideanSpace.single 0 (z 0) - EuclideanSpace.single 1 (z 1)) := by
    ext i; fin_cases i <;> simp [axisReflect2_apply_zero, axisReflect2_apply_one,
      PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply]
  rw [← hrefl]; exact hL _ hz

/-! ### Body of revolution in `ℝⁿ` (`n ≥ 2`) -/

/-- The set of revolution $\mathcal{R}_n(L) \subseteq \mathbb{R}^n$ obtained by revolving a planar
set $L \subseteq \mathbb{R}^2$ around the first coordinate axis. -/
noncomputable def revolutionSet (n : ℕ) (L : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  if h0 : 0 < n then
    {x : EuclideanSpace ℝ (Fin n) |
      EuclideanSpace.single 0 (x ⟨0, h0⟩) +
        EuclideanSpace.single 1 ‖x - (x ⟨0, h0⟩) • EuclideanSpace.single ⟨0, h0⟩ 1‖ ∈ L}
  else ∅

/-- Definitional unfolding of `revolutionSet`. -/
theorem revolutionSet_def (n : ℕ) (L : Set (EuclideanSpace ℝ (Fin 2))) :
    revolutionSet n L =
      if h0 : 0 < n then
        {x : EuclideanSpace ℝ (Fin n) |
          EuclideanSpace.single 0 (x ⟨0, h0⟩) +
            EuclideanSpace.single 1 ‖x - (x ⟨0, h0⟩) • EuclideanSpace.single ⟨0, h0⟩ 1‖ ∈ L}
      else ∅ := by
  rw [revolutionSet]

/-- Membership criterion for `revolutionSet` when `0 < n`. -/
@[simp]
theorem mem_revolutionSet_iff {n : ℕ} (h0 : 0 < n) (L : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ revolutionSet n L ↔
      EuclideanSpace.single 0 (x ⟨0, h0⟩) +
        EuclideanSpace.single 1 ‖x - (x ⟨0, h0⟩) • EuclideanSpace.single ⟨0, h0⟩ 1‖ ∈ L := by
  rw [revolutionSet]; split_ifs; rfl

private noncomputable def meridianMap {n : ℕ} (h0 : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (x ⟨0, h0⟩) +
    EuclideanSpace.single 1 ‖x - (x ⟨0, h0⟩) • EuclideanSpace.single ⟨0, h0⟩ 1‖

private lemma continuous_single_fin2 (i : Fin 2) :
    Continuous (fun r : ℝ ↦ (EuclideanSpace.single i r : EuclideanSpace ℝ (Fin 2))) := by
  have heq : (fun r : ℝ ↦ (EuclideanSpace.single i r : EuclideanSpace ℝ (Fin 2))) =
      fun r : ℝ ↦ r • EuclideanSpace.single i 1 := by
    ext r j; simp [PiLp.smul_apply, PiLp.single_apply]
  rw [heq]; exact continuous_id.smul continuous_const

private lemma continuous_meridianMap {n : ℕ} (h0 : 0 < n) : Continuous (meridianMap h0) := by
  have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, h0⟩) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, h0⟩) =
        fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x (EuclideanSpace.single ⟨0, h0⟩ 1) := by
      ext x; simp [EuclideanSpace.inner_single_right]
    rw [heq]; exact continuous_id.inner continuous_const
  have hperp : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖x - (x ⟨0, h0⟩) • EuclideanSpace.single ⟨0, h0⟩ 1‖) :=
    (continuous_id.sub (hcoord.smul continuous_const)).norm
  exact ((continuous_single_fin2 0).comp hcoord).add ((continuous_single_fin2 1).comp hperp)

private lemma meridianMap_apply_zero {n : ℕ} (h0 : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    meridianMap h0 x 0 = x ⟨0, h0⟩ := by simp [meridianMap]

private lemma meridianMap_apply_one {n : ℕ} (h0 : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    meridianMap h0 x 1 = ‖x - (x ⟨0, h0⟩) • EuclideanSpace.single ⟨0, h0⟩ 1‖ := by
  simp [meridianMap]

private lemma inner_perp_single_zero {n : ℕ} (h0 : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (x - (x ⟨0, h0⟩) • EuclideanSpace.single ⟨0, h0⟩ 1)
      (EuclideanSpace.single ⟨0, h0⟩ 1) = 0 := by
  rw [inner_sub_left, real_inner_smul_left, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_right]
  simp

private lemma norm_sq_eq_coord_sq_add_perp_sq {n : ℕ} (h0 : 0 < n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = (x ⟨0, h0⟩) ^ 2 +
      ‖x - (x ⟨0, h0⟩) • EuclideanSpace.single ⟨0, h0⟩ 1‖ ^ 2 := by
  set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, h0⟩ 1
  set xp : EuclideanSpace ℝ (Fin n) := x - (x ⟨0, h0⟩) • e₀
  have hx : x = (x ⟨0, h0⟩) • e₀ + xp := by simp [xp]
  have horth : inner ℝ ((x ⟨0, h0⟩) • e₀) xp = 0 := by
    rw [real_inner_smul_left, real_inner_comm, inner_perp_single_zero h0 x, mul_zero]
  have hpyth := norm_add_sq_real ((x ⟨0, h0⟩) • e₀) xp
  rw [← hx, horth, norm_smul, Real.norm_eq_abs] at hpyth
  simp only [e₀, PiLp.norm_single, norm_one, mul_one, sq_abs, mul_zero, add_zero] at hpyth
  exact hpyth

private lemma norm_meridianMap {n : ℕ} (h0 : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖meridianMap h0 x‖ = ‖x‖ := by
  have hsq : ‖meridianMap h0 x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two,
      meridianMap_apply_zero, meridianMap_apply_one, RCLike.inner_apply, RCLike.inner_apply,
      conj_trivial, conj_trivial, norm_sq_eq_coord_sq_add_perp_sq h0 x]
    ring
  nlinarith [norm_nonneg (meridianMap h0 x), norm_nonneg x]

private noncomputable def embedPlane2 {n : ℕ} (hn : 2 ≤ n) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin n) :=
  (z 0) • EuclideanSpace.single ⟨0, by omega⟩ 1 +
    (z 1) • EuclideanSpace.single ⟨1, by omega⟩ 1

private lemma embedPlane2_apply_zero {n : ℕ} (hn : 2 ≤ n) (z : EuclideanSpace ℝ (Fin 2)) :
    embedPlane2 hn z ⟨0, by omega⟩ = z 0 := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h; have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  simp [embedPlane2, PiLp.add_apply, PiLp.smul_apply]

private lemma meridianMap_embedPlane2 {n : ℕ} (hn : 2 ≤ n) (z : EuclideanSpace ℝ (Fin 2)) :
    meridianMap (by omega : 0 < n) (embedPlane2 hn z) =
      EuclideanSpace.single 0 (z 0) + EuclideanSpace.single 1 |z 1| := by
  unfold meridianMap
  rw [embedPlane2_apply_zero]
  have hdiff : embedPlane2 hn z - (z 0) • EuclideanSpace.single ⟨0, by omega⟩ 1 =
      (z 1) • EuclideanSpace.single ⟨1, by omega⟩ 1 := by
    dsimp only [embedPlane2]; abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, PiLp.norm_single]; simp

private lemma embedPlane2_mem_revolutionSet_iff {n : ℕ} (hn : 2 ≤ n)
    {L : Set (EuclideanSpace ℝ (Fin 2))} (hL_symm : IsAxisSymmetric2 L)
    (z : EuclideanSpace ℝ (Fin 2)) :
    embedPlane2 hn z ∈ revolutionSet n L ↔ z ∈ L := by
  have h0 : 0 < n := by omega
  rw [mem_revolutionSet_iff h0]
  change meridianMap h0 (embedPlane2 hn z) ∈ L ↔ z ∈ L
  rw [meridianMap_embedPlane2 hn z]
  constructor
  · intro habs
    rcases le_total 0 (z 1) with hpos | hneg
    · rw [abs_of_nonneg hpos, single_add_single_eq_self] at habs; exact habs
    · rw [abs_of_nonpos hneg, ← axisReflect2_eq_add_neg] at habs
      have hback : axisReflect2 (axisReflect2 z) ∈ L := hL_symm _ habs
      rwa [axisReflect2_involutive] at hback
  · intro hz; exact hL_symm.abs_mem hz

/-- If `L ⊆ ℝ²` is convex and symmetric with respect to the first coordinate axis, then its body
of revolution `revolutionSet n L` is convex in `ℝⁿ` for `2 ≤ n`. -/
theorem convex_revolutionSet {n : ℕ} (hn : 2 ≤ n) {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL_symm : IsAxisSymmetric2 L) (hL_conv : Convex ℝ L) :
    Convex ℝ (revolutionSet n L) := by
  have h0 : 0 < n := by omega
  intro x hx y hy a b ha hb hab
  rw [mem_revolutionSet_iff h0] at hx hy ⊢
  set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, h0⟩ 1
  set xp : EuclideanSpace ℝ (Fin n) := x - (x ⟨0, h0⟩) • e₀
  set yp : EuclideanSpace ℝ (Fin n) := y - (y ⟨0, h0⟩) • e₀
  have hcomb_mem :
      EuclideanSpace.single 0 (a * x ⟨0, h0⟩ + b * y ⟨0, h0⟩) +
        EuclideanSpace.single 1 (a * ‖xp‖ + b * ‖yp‖) ∈ L := by
    convert hL_conv hx hy ha hb hab using 1
    ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, xp, yp, e₀]
  have hcoord0 : (a • x + b • y) ⟨0, h0⟩ = a * x ⟨0, h0⟩ + b * y ⟨0, h0⟩ := by
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hperp_eq :
      (a • x + b • y) - ((a • x + b • y) ⟨0, h0⟩) • e₀ = a • xp + b • yp := by
    rw [hcoord0]; dsimp only [xp, yp]; module
  have hnorm_le : ‖a • xp + b • yp‖ ≤ a * ‖xp‖ + b * ‖yp‖ := by
    calc ‖a • xp + b • yp‖ ≤ ‖a • xp‖ + ‖b • yp‖ := norm_add_le _ _
      _ = |a| * ‖xp‖ + |b| * ‖yp‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ = a * ‖xp‖ + b * ‖yp‖ := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
  have habs_le : |‖a • xp + b • yp‖| ≤ |a * ‖xp‖ + b * ‖yp‖| := by
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact hnorm_le
  rw [hperp_eq, hcoord0]
  exact hL_symm.mem_of_abs_le hL_conv hcomb_mem habs_le

/-- If `L ⊆ ℝ²` is compact, then `revolutionSet n L` is compact in `ℝⁿ` for `2 ≤ n`. -/
theorem isCompact_revolutionSet {n : ℕ} (hn : 2 ≤ n) {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL_comp : IsCompact L) :
    IsCompact (revolutionSet n L) := by
  have h0 : 0 < n := by omega
  have heq : revolutionSet n L = meridianMap h0 ⁻¹' L := by
    ext x; rw [mem_revolutionSet_iff h0, mem_preimage]; rfl
  rw [heq, Metric.isCompact_iff_isClosed_bounded]
  refine ⟨hL_comp.isClosed.preimage (continuous_meridianMap h0), ?_⟩
  obtain ⟨R, _, hL_bound⟩ := hL_comp.isBounded.exists_pos_norm_le
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := R)).subset ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, ← norm_meridianMap h0 x]
  exact hL_bound (meridianMap h0 x) hx

/-- If `L ⊆ ℝ²` is nonempty and axis-symmetric, then `revolutionSet n L` is nonempty for `2 ≤ n`. -/
theorem nonempty_revolutionSet {n : ℕ} (hn : 2 ≤ n) {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL_symm : IsAxisSymmetric2 L) (hL_ne : L.Nonempty) :
    (revolutionSet n L).Nonempty := by
  obtain ⟨z, hz⟩ := hL_ne
  exact ⟨embedPlane2 hn z, (embedPlane2_mem_revolutionSet_iff hn hL_symm z).mpr hz⟩

/-- If `0 ∈ interior L` in `ℝ²`, then `0 ∈ interior (revolutionSet n L)` in `ℝⁿ` for `2 ≤ n`. -/
theorem zero_mem_interior_revolutionSet {n : ℕ} (hn : 2 ≤ n)
    {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior L) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (revolutionSet n L) := by
  have h0 : 0 < n := by omega
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hL0)
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨r, hr_pos, fun x hx ↦ ?_⟩
  rw [mem_revolutionSet_iff h0]
  have hmx : meridianMap h0 x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_meridianMap h0 x]
    simpa [Metric.mem_ball, dist_zero_right] using hx
  exact hr_sub hmx

/-- The convex body of revolution $\mathcal{R}_n(L) \subseteq \mathbb{R}^n$ of an axis-symmetric
planar convex body $L \subseteq \mathbb{R}^2$ for `2 ≤ n`. -/
noncomputable def revolutionBody {n : ℕ} (hn : 2 ≤ n)
    (L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hL_symm : IsAxisSymmetric2 (L : Set _)) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) where
  carrier := revolutionSet n (L : Set _)
  convex' := convex_revolutionSet hn hL_symm L.convex
  isCompact' := isCompact_revolutionSet hn L.isCompact
  nonempty' := nonempty_revolutionSet hn hL_symm L.nonempty

/-- Definitional unfolding of `revolutionBody`. -/
theorem revolutionBody_def {n : ℕ} (hn : 2 ≤ n)
    (L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hL_symm : IsAxisSymmetric2 (L : Set _)) :
    revolutionBody hn L hL_symm =
      ⟨revolutionSet n (L : Set _), convex_revolutionSet hn hL_symm L.convex,
        isCompact_revolutionSet hn L.isCompact, nonempty_revolutionSet hn hL_symm L.nonempty⟩ := by
  rw [revolutionBody]

/-- Underlying set of `revolutionBody`. -/
@[simp]
theorem coe_revolutionBody {n : ℕ} (hn : 2 ≤ n)
    (L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hL_symm : IsAxisSymmetric2 (L : Set _)) :
    (revolutionBody hn L hL_symm : Set (EuclideanSpace ℝ (Fin n))) =
      revolutionSet n (L : Set _) := by
  rw [revolutionBody]; rfl

/-- If `0 ∈ interior L`, then `0 ∈ interior (revolutionBody hn L hL_symm)`. -/
theorem zero_mem_interior_revolutionBody {n : ℕ} (hn : 2 ≤ n)
    (L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hL_symm : IsAxisSymmetric2 (L : Set _))
    (hL0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (L : Set _)) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (revolutionBody hn L hL_symm : Set _) := by
  rw [coe_revolutionBody]; exact zero_mem_interior_revolutionSet hn hL0

/-! ### Polarity, axial translation, and injectivity of `revolutionBody` -/

private lemma inner_eq_coord_mul_add_perp {n : ℕ} (h0 : 0 < n) (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x y = x ⟨0, h0⟩ * y ⟨0, h0⟩ +
      inner ℝ (x - (x ⟨0, h0⟩) • EuclideanSpace.single ⟨0, h0⟩ 1)
        (y - (y ⟨0, h0⟩) • EuclideanSpace.single ⟨0, h0⟩ 1) := by
  set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, h0⟩ 1
  set xp : EuclideanSpace ℝ (Fin n) := x - (x ⟨0, h0⟩) • e₀
  set yp : EuclideanSpace ℝ (Fin n) := y - (y ⟨0, h0⟩) • e₀
  have hx : x = (x ⟨0, h0⟩) • e₀ + xp := by simp [xp]
  have hy : y = (y ⟨0, h0⟩) • e₀ + yp := by simp [yp]
  calc inner ℝ x y
      = inner ℝ ((x ⟨0, h0⟩) • e₀ + xp) ((y ⟨0, h0⟩) • e₀ + yp) := by rw [← hx, ← hy]
    _ = (x ⟨0, h0⟩ * y ⟨0, h0⟩) * inner ℝ e₀ e₀ +
          (x ⟨0, h0⟩) * inner ℝ e₀ yp + (y ⟨0, h0⟩) * inner ℝ xp e₀ + inner ℝ xp yp := by
        rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]; ring
    _ = x ⟨0, h0⟩ * y ⟨0, h0⟩ + inner ℝ xp yp := by
        rw [show inner ℝ e₀ e₀ = 1 by simp [e₀], real_inner_comm yp e₀,
          inner_perp_single_zero h0 y, inner_perp_single_zero h0 x]; ring

/-- Polarity commutes with taking the body of revolution:
$\mathcal{R}_n(L)^\circ = \mathcal{R}_n(L^\circ)$. -/
theorem polarBody_revolutionBody_eq {n : ℕ} (hn : 2 ≤ n)
    (L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hL_symm : IsAxisSymmetric2 (L : Set _))
    (hL0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (L : Set _)) :
    (revolutionBody hn L hL_symm).polarBody
      (zero_mem_interior_revolutionBody hn L hL_symm hL0) =
        revolutionBody hn (L.polarBody hL0) (hL_symm.polarBody hL0) := by
  have h0 : 0 < n := by omega
  apply ConvexBody.ext
  rw [ConvexBody.coe_polarBody, coe_revolutionBody, coe_revolutionBody, ConvexBody.coe_polarBody]
  ext y
  rw [InnerProductSpace.mem_oneSidedPolar, mem_revolutionSet_iff h0,
    InnerProductSpace.mem_oneSidedPolar]
  set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, h0⟩ 1
  set yp : EuclideanSpace ℝ (Fin n) := y - (y ⟨0, h0⟩) • e₀
  constructor
  · intro hy (z : EuclideanSpace ℝ (Fin 2)) (hz : z ∈ (L : Set _))
    have hz_abs :
        EuclideanSpace.single (0 : Fin 2) (z 0) + EuclideanSpace.single (1 : Fin 2) |z 1| ∈
          (L : Set _) := hL_symm.abs_mem hz
    have h_inner_z :
        inner ℝ z (EuclideanSpace.single 0 (y ⟨0, h0⟩) + EuclideanSpace.single 1 ‖yp‖) ≤
          z 0 * y ⟨0, h0⟩ + |z 1| * ‖yp‖ := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.add_apply, PiLp.single_apply,
        ↓reduceIte, zero_ne_one, add_zero, one_ne_zero, zero_add,
        RCLike.inner_apply, conj_trivial]
      linarith [mul_le_mul_of_nonneg_right (le_abs_self (z 1)) (norm_nonneg yp)]
    suffices hgoal : z 0 * y ⟨0, h0⟩ + |z 1| * ‖yp‖ ≤ 1 from h_inner_z.trans hgoal
    by_cases hyp0 : yp = 0
    · have hxy := hy (embedPlane2 hn z)
        ((embedPlane2_mem_revolutionSet_iff hn hL_symm z).mpr hz)
      rw [inner_eq_coord_mul_add_perp h0, embedPlane2_apply_zero] at hxy
      have hyp_zero : y - (y ⟨0, h0⟩) • e₀ = 0 := hyp0
      rw [hyp_zero, inner_zero_right, add_zero] at hxy
      rw [hyp0, norm_zero, mul_zero, add_zero]; exact hxy
    · have hyp_norm_pos : 0 < ‖yp‖ := norm_pos_iff.mpr hyp0
      let u : EuclideanSpace ℝ (Fin n) := ‖yp‖⁻¹ • yp
      have hu_zero : u ⟨0, h0⟩ = 0 := by
        have h_yp0 : yp ⟨0, h0⟩ = 0 := by simp [yp, e₀, PiLp.sub_apply, PiLp.smul_apply]
        simp [u, PiLp.smul_apply, h_yp0]
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg yp)),
          inv_mul_cancel₀ hyp_norm_pos.ne']
      let x : EuclideanSpace ℝ (Fin n) := (z 0) • e₀ + |z 1| • u
      have hx0 : x ⟨0, h0⟩ = z 0 := by
        simp [x, e₀, PiLp.add_apply, PiLp.smul_apply, hu_zero]
      have hxp : x - (z 0) • e₀ = |z 1| • u := by dsimp only [x]; abel
      have hx_mem : x ∈ revolutionSet n (L : Set _) := by
        rw [mem_revolutionSet_iff h0, hx0, hxp, norm_smul, Real.norm_of_nonneg (abs_nonneg _),
          hu_norm, mul_one]
        exact hz_abs
      have hxy := hy x hx_mem
      rw [inner_eq_coord_mul_add_perp h0, hx0, hxp] at hxy
      have h_uy : inner ℝ (|z 1| • u) yp = |z 1| * ‖yp‖ := by
        dsimp only [u]
        rw [real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [hyp_norm_pos.ne']
      rw [h_uy] at hxy; exact hxy
  · intro hy x hx
    rw [mem_revolutionSet_iff h0] at hx
    have hxy := hy _ hx
    simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.add_apply, PiLp.single_apply,
      ↓reduceIte, zero_ne_one, add_zero, one_ne_zero, zero_add,
      RCLike.inner_apply, conj_trivial] at hxy
    rw [inner_eq_coord_mul_add_perp h0]
    linarith [real_inner_le_norm (x - (x ⟨0, h0⟩) • e₀) yp]

/-- Translation along the axis of revolution commutes with `revolutionBody`. -/
theorem revolutionBody_vadd_axis {n : ℕ} (hn : 2 ≤ n)
    (L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hL_symm : IsAxisSymmetric2 (L : Set _)) (c : ℝ) :
    revolutionBody hn ((c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +ᵥ L)
        (hL_symm.vadd_axis c) =
      (c • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)) +ᵥ
        revolutionBody hn L hL_symm := by
  have h0 : 0 < n := by omega
  apply ConvexBody.ext
  rw [coe_revolutionBody, ConvexBody.coe_vadd, ConvexBody.coe_vadd, coe_revolutionBody]
  ext x
  rw [mem_revolutionSet_iff h0, mem_vadd_set_iff_neg_vadd_mem,
    mem_vadd_set_iff_neg_vadd_mem, mem_revolutionSet_iff h0, vadd_eq_add, vadd_eq_add]
  set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, h0⟩ 1
  have hcoord : (-(c • e₀) + x) ⟨0, h0⟩ = -c + x ⟨0, h0⟩ := by
    simp [e₀, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply]
  have hperp :
      (-(c • e₀) + x) - (-c + x ⟨0, h0⟩) • e₀ = x - (x ⟨0, h0⟩) • e₀ := by module
  have hvec :
      -(c • EuclideanSpace.single (0 : Fin 2) 1) +
        (EuclideanSpace.single 0 (x ⟨0, h0⟩) +
          EuclideanSpace.single 1 ‖x - (x ⟨0, h0⟩) • e₀‖) =
      EuclideanSpace.single 0 (-c + x ⟨0, h0⟩) +
        EuclideanSpace.single 1 ‖x - (x ⟨0, h0⟩) • e₀‖ := by
    ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply]
  rw [hcoord, hperp, hvec]

/-- `revolutionBody` is injective on axis-symmetric planar convex bodies for `2 ≤ n`. -/
theorem revolutionBody_injective_of_axisSymm {n : ℕ} (hn : 2 ≤ n)
    {L₁ L₂ : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (h₁ : IsAxisSymmetric2 (L₁ : Set _)) (h₂ : IsAxisSymmetric2 (L₂ : Set _))
    (heq : revolutionBody hn L₁ h₁ = revolutionBody hn L₂ h₂) :
    L₁ = L₂ := by
  apply ConvexBody.ext; ext z
  have hset : revolutionSet n (L₁ : Set _) = revolutionSet n (L₂ : Set _) := by
    rw [← coe_revolutionBody hn L₁ h₁, ← coe_revolutionBody hn L₂ h₂, heq]
  rw [← embedPlane2_mem_revolutionSet_iff hn h₁ z,
    ← embedPlane2_mem_revolutionSet_iff hn h₂ z, hset]

/-! ### Orthogonal alignment of a nonzero vector to the axis -/

private noncomputable def householderFun {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - (2 * inner ℝ x v / ‖v‖ ^ 2) • v

private lemma householderFun_involutive {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    householderFun v (householderFun v x) = x := by
  by_cases hv : v = 0
  · simp [householderFun, hv]
  · have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    dsimp only [householderFun]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hcoeff :
        2 * (inner ℝ x v - 2 * inner ℝ x v / ‖v‖ ^ 2 * ‖v‖ ^ 2) / ‖v‖ ^ 2 =
          -(2 * inner ℝ x v / ‖v‖ ^ 2) := by
      field_simp [hv2]; ring
    rw [hcoeff]; module

private lemma norm_householderFun {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖householderFun v x‖ = ‖x‖ := by
  by_cases hv : v = 0
  · simp [householderFun, hv]
  · have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    have hsq : ‖householderFun v x‖ ^ 2 = ‖x‖ ^ 2 := by
      dsimp only [householderFun]
      rw [sub_eq_add_neg, norm_add_sq_real, norm_neg, norm_smul, Real.norm_eq_abs,
        inner_neg_right, real_inner_smul_right, mul_pow, sq_abs]
      field_simp [hv2]; ring
    nlinarith [norm_nonneg (householderFun v x), norm_nonneg x]

private noncomputable def householderEquiv {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := householderFun v
  invFun := householderFun v
  left_inv := householderFun_involutive v
  right_inv := householderFun_involutive v
  map_add' x y := by
    dsimp only [householderFun]; rw [inner_add_left]
    have hc : 2 * (inner ℝ x v + inner ℝ y v) / ‖v‖ ^ 2 =
        2 * inner ℝ x v / ‖v‖ ^ 2 + 2 * inner ℝ y v / ‖v‖ ^ 2 := by ring
    rw [hc, add_smul]; abel
  map_smul' c x := by
    dsimp only [householderFun, RingHom.id_apply]; rw [real_inner_smul_left]
    have hc : 2 * (c * inner ℝ x v) / ‖v‖ ^ 2 = c * (2 * inner ℝ x v / ‖v‖ ^ 2) := by ring
    rw [hc, mul_smul, smul_sub]
  norm_map' := norm_householderFun v

private lemma exists_linearIsometryEquiv_apply_eq {n : ℕ}
    (a b : EuclideanSpace ℝ (Fin n)) (hnorm : ‖a‖ = ‖b‖) :
    ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), U a = b := by
  by_cases hab : a = b
  · exact ⟨LinearIsometryEquiv.refl ℝ _, hab⟩
  · refine ⟨householderEquiv (a - b), ?_⟩
    change householderFun (a - b) a = b
    have hv : a - b ≠ 0 := sub_ne_zero.mpr hab
    have hv2 : ‖a - b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    have hnorm_sub : ‖a - b‖ ^ 2 = 2 * inner ℝ a (a - b) := by
      have h1 := norm_sub_sq_real a b
      rw [inner_sub_right, real_inner_self_eq_norm_sq, h1, ← hnorm]; ring
    dsimp only [householderFun]
    rw [← hnorm_sub, div_self hv2, one_smul]; abel

/-- General-dimension reduction of `\label{thm-main1}`: given two distinct axis-symmetric planar
convex bodies $L_1, L_2 \subseteq \mathbb{R}^2$ satisfying $L_i^\circ = L_i - (\|s\|, 0)$,
revolving them around the first coordinate axis and applying an ambient orthogonal map taking
$\|s\| e_0 \mapsto s$ yields distinct convex bodies $K_1, K_2 \subseteq \mathbb{R}^n$ with
$K_i^\circ = K_i - s$. -/
theorem exists_ne_convexBody_polarBody_eq_vadd_of_planar {n : ℕ} (hn : 2 ≤ n)
    {s : EuclideanSpace ℝ (Fin n)}
    (hplanar : ∃ (L₁ L₂ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
      (hL₁0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (L₁ : Set _))
      (hL₂0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (L₂ : Set _)),
      IsAxisSymmetric2 (L₁ : Set _) ∧ IsAxisSymmetric2 (L₂ : Set _) ∧
      L₁ ≠ L₂ ∧
      L₁.polarBody hL₁0 = (-(‖s‖ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) +ᵥ L₁ ∧
      L₂.polarBody hL₂0 = (-(‖s‖ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) +ᵥ L₂) :
    ∃ (K₁ K₂ : ConvexBody (EuclideanSpace ℝ (Fin n)))
      (hK₁0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K₁ : Set _))
      (hK₂0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K₂ : Set _)),
      K₁ ≠ K₂ ∧ K₁.polarBody hK₁0 = (-s) +ᵥ K₁ ∧ K₂.polarBody hK₂0 = (-s) +ᵥ K₂ := by
  obtain ⟨L₁, L₂, hL₁0, hL₂0, hsymm₁, hsymm₂, hL_ne, hpol₁, hpol₂⟩ := hplanar
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hnorm_eq : ‖‖s‖ • e₀‖ = ‖s‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg s), he₀_norm, mul_one]
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_apply_eq (‖s‖ • e₀) s hnorm_eq
  let φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    U.toContinuousLinearEquiv.toContinuousLinearMap
  have h_self_dual :
      ∀ (L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
        (hsymm : IsAxisSymmetric2 (L : Set _))
        (hL0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (L : Set _)),
        L.polarBody hL0 = (-(‖s‖ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) +ᵥ L →
        ∃ (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
          (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _)),
          K = (revolutionBody hn L hsymm).map φ ∧ K.polarBody hK0 = (-s) +ᵥ K := by
    intro L hsymm hL0 hpol
    set R := revolutionBody hn L hsymm
    have hR0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (R : Set _) :=
      zero_mem_interior_revolutionBody hn L hsymm hL0
    have hR_pol : R.polarBody hR0 = (-(‖s‖ • e₀)) +ᵥ R := by
      have hshift :
          (-(‖s‖ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) +ᵥ L =
            ((-‖s‖) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +ᵥ L := by rw [neg_smul]
      have hsymm_shift : IsAxisSymmetric2 (((-‖s‖) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +ᵥ
          (L : Set _)) := hsymm.vadd_axis (-‖s‖)
      calc R.polarBody hR0
          = revolutionBody hn (L.polarBody hL0) (hsymm.polarBody hL0) :=
            polarBody_revolutionBody_eq hn L hsymm hL0
        _ = revolutionBody hn
              (((-‖s‖) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +ᵥ L) hsymm_shift := by
            apply ConvexBody.ext; rw [coe_revolutionBody, coe_revolutionBody, ← hshift, ← hpol]
        _ = ((-‖s‖) • e₀) +ᵥ R := revolutionBody_vadd_axis hn L hsymm (-‖s‖)
        _ = (-(‖s‖ • e₀)) +ᵥ R := by rw [neg_smul]
    set K := R.map φ
    have hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _) :=
      ConvexBody.zero_mem_interior_map_linearIsometryEquiv U hR0
    refine ⟨K, hK0, rfl, ?_⟩
    calc K.polarBody hK0
        = (R.polarBody hR0).map φ := ConvexBody.polarBody_map_linearIsometryEquiv U R hR0
      _ = ((-(‖s‖ • e₀)) +ᵥ R).map φ := by rw [hR_pol]
      _ = (-s) +ᵥ K := by
          apply ConvexBody.ext; ext z
          simp only [K, φ, ConvexBody.coe_map, ConvexBody.coe_vadd, mem_image,
            mem_vadd_set_iff_neg_vadd_mem, ContinuousLinearEquiv.coe_coe,
            LinearIsometryEquiv.coe_toContinuousLinearEquiv, neg_neg, vadd_eq_add]
          constructor
          · rintro ⟨w, hw, rfl⟩; refine ⟨(‖s‖ • e₀) + w, hw, ?_⟩; rw [map_add, hU]
          · rintro ⟨w, hw, hzw⟩
            refine ⟨-(‖s‖ • e₀) + w, ?_, ?_⟩
            · have : (‖s‖ • e₀) + (-(‖s‖ • e₀) + w) = w := by abel
              rwa [this]
            · rw [map_add, map_neg, hU, hzw]; abel
  obtain ⟨K₁, hK₁0, hK₁_eq, hK₁_pol⟩ := h_self_dual L₁ hsymm₁ hL₁0 hpol₁
  obtain ⟨K₂, hK₂0, hK₂_eq, hK₂_pol⟩ := h_self_dual L₂ hsymm₂ hL₂0 hpol₂
  refine ⟨K₁, K₂, hK₁0, hK₂0, ?_, hK₁_pol, hK₂_pol⟩
  intro hK_eq
  rw [hK₁_eq, hK₂_eq] at hK_eq
  have hR_eq : revolutionBody hn L₁ hsymm₁ = revolutionBody hn L₂ hsymm₂ := by
    apply ConvexBody.ext; ext w
    have hmem : φ w ∈ (revolutionBody hn L₁ hsymm₁).map φ ↔
        φ w ∈ (revolutionBody hn L₂ hsymm₂).map φ := by rw [hK_eq]
    simp only [φ, ConvexBody.mem_map, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, U.injective.eq_iff, exists_eq_right] at hmem
    exact hmem
  exact hL_ne (revolutionBody_injective_of_axisSymm hn hsymm₁ hsymm₂ hR_eq)

end

end Papers.arxiv_2609_12685
