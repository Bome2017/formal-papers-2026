module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Cuezva, "Marker endomorphisms for
   complex Hénon maps", arXiv:2609.24449, https://arxiv.org/abs/2609.24449. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Complex Hénon Family, Hubbard–Oberste-Vorth Trapping Bound, and Box Enclosures

This module formalizes the complex Hénon family $H_{b,c}(x, y) = (x^2 + c - b y, x)$, its
polynomial inverse $H_{b,c}^{-1}(x, y) = (y, (y^2 + c - x) / b)$ for $b \neq 0$, the quadratic
degeneration at $b = 0$, the Hubbard–Oberste-Vorth shift-conjugacy horseshoe locus, the
Hubbard–Oberste-Vorth trapping radius
$\beta = \frac{1}{2}(\lVert b \rVert + 2 + \sqrt{(\lVert b \rVert + 2)^2 + 4 \lVert c \rVert})$
for the filled Julia set $K(H_{b,c}) = K^+ \cap K^-$, and sound four-dimensional interval-arithmetic
box enclosures for Arai's rigorous Julia-set exclusion algorithm.

## Main declarations

* `Dynamics.henonMap`, `Dynamics.henonInv`, `Dynamics.henonHomeomorph`: forward and inverse
  complex Hénon maps, continuity, mutual inverse identities for $b \neq 0$, and the homeomorphism
  $\mathbb{C}^2 \simeq_t \mathbb{C}^2$.
* `Dynamics.henonMap_zero_first`, `Dynamics.henonMap_zero_iterate`: reduction at $b = 0$ to
  iterates of the quadratic polynomial $z \mapsto z^2 + c$.
* `Dynamics.henonHorseshoeLocus`, `Dynamics.mem_henonHorseshoeLocus_iff`,
  `Dynamics.one_nine_mem_henonHorseshoeLocus`: horseshoe locus
  $\{(b, c) \in \mathbb{C}^\times \times \mathbb{C} \mid 2(1+\lVert b\rVert)^2 < \lVert c\rVert\}$
  with an explicit witness $(1, 9)$.
* `Dynamics.henonBoundedForwardSet`, `Dynamics.henonBoundedBackwardSet`,
  `Dynamics.henonFilledJuliaSet`, `Dynamics.henonTrapRadius`: bounded forward and backward orbit
  sets $K^+$ and $K^-$, the filled Julia set $K(H_{b,c}) = K^+ \cap K^-$, and the trapping radius
  $\beta$.
* `Dynamics.two_le_henonTrapRadius`, `Dynamics.henonTrapRadius_pos`,
  `Dynamics.henonTrapRadius_sq`, `Dynamics.notMem_henonBoundedForwardSet_of_trapRadius_lt`,
  `Dynamics.notMem_henonBoundedBackwardSet_of_trapRadius_lt`,
  `Dynamics.mem_henonFilledJuliaSet_norm_le_trapRadius`,
  `Dynamics.mem_henonFilledJuliaSet_abs_coords_le_trapRadius`,
  `Dynamics.zero_mem_henonFilledJuliaSet`: Hubbard–Oberste-Vorth forward and backward escape
  estimates, containment of $K(H_{b,c})$ in $[-\beta, \beta]^4$ for $b \neq 0$, and the fixed-point
  witness $(0, 0) \in K(H_{1,0})$.
* `Dynamics.RealInterval`, `Dynamics.ComplexBox`, `Dynamics.HenonBox`, `Dynamics.trapCube`,
  `Dynamics.henonBoxStep`, `Dynamics.boxDisjointTrapCube`: real interval arithmetic (`add`, `sub`,
  `mul`, `sq`), complex and four-dimensional box arithmetic, the trapping cube $[-\beta, \beta]^4$,
  and one-step enclosure soundness.
* `Dynamics.disjoint_toSet_trapCube_of_boxDisjointTrapCube`,
  `Dynamics.henonMap_iterate_mem_henonBoxStep_iterate`,
  `Dynamics.notMem_henonFilledJuliaSet_of_disjoint_trapCube`,
  `Dynamics.notMem_henonFilledJuliaSet_of_boxDisjointTrapCube`,
  `Dynamics.sampleEscapingBox_notMem_henonFilledJuliaSet`: soundness of Arai's iterative
  box-exclusion certificate and an explicit escaping-box example at $(b, c) = (1, 0)$ ($\beta = 3$).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.24449`, Ivan Cuezva,
*Marker endomorphisms for complex H\'enon maps*):

* Section 1 (Introduction): `henonMap`, `henonInv`, `henonHomeomorph`, `henonMap_zero_first`,
  `henonMap_zero_iterate`, `henonHorseshoeLocus`.
* Appendix A: `henonBoundedForwardSet`, `henonBoundedBackwardSet`,
  `henonFilledJuliaSet`, `henonTrapRadius`, `notMem_henonBoundedForwardSet_of_trapRadius_lt`,
  `notMem_henonBoundedBackwardSet_of_trapRadius_lt`,
  `mem_henonFilledJuliaSet_norm_le_trapRadius`,
  `mem_henonFilledJuliaSet_abs_coords_le_trapRadius`, `RealInterval`, `ComplexBox`, `HenonBox`,
  `trapCube`, `henonBoxStep`, `boxDisjointTrapCube`,
  `notMem_henonFilledJuliaSet_of_disjoint_trapCube`,
  `sampleEscapingBox_notMem_henonFilledJuliaSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set

namespace Dynamics

/-! ### 1. The Complex Hénon Family -/

section HenonFamily

/-- The complex Hénon map $H_{b,c}(x, y) = (x^2 + c - b y, x)$ for $b, c \in \mathbb{C}$. -/
def henonMap (b c : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 ^ 2 + c - b * p.2, p.1)

/-- Definitional unfolding of `Dynamics.henonMap`. -/
theorem henonMap_def (b c : ℂ) (p : ℂ × ℂ) :
    henonMap b c p = (p.1 ^ 2 + c - b * p.2, p.1) := rfl

/-- Evaluation of `Dynamics.henonMap` on a coordinate pair `(x, y)`. -/
@[simp, grind =]
theorem henonMap_apply (b c x y : ℂ) :
    henonMap b c (x, y) = (x ^ 2 + c - b * y, x) := rfl

/-- The map `Dynamics.henonMap b c` is continuous on $\mathbb{C} \times \mathbb{C}$. -/
theorem continuous_henonMap (b c : ℂ) : Continuous (henonMap b c) := by
  refine Continuous.prodMk ?_ continuous_fst
  exact ((continuous_fst.pow 2).add continuous_const).sub (continuous_const.mul continuous_snd)

/-- The inverse complex Hénon formula $H_{b,c}^{-1}(x, y) = (y, (y^2 + c - x) / b)$ (valid when
$b \neq 0$; totalized via division by $0$ when $b = 0$). -/
noncomputable def henonInv (b c : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.2, (p.2 ^ 2 + c - p.1) / b)

/-- Definitional unfolding of `Dynamics.henonInv`. -/
theorem henonInv_def (b c : ℂ) (p : ℂ × ℂ) :
    henonInv b c p = (p.2, (p.2 ^ 2 + c - p.1) / b) := rfl

/-- Evaluation of `Dynamics.henonInv` on a coordinate pair `(x, y)`. -/
@[simp, grind =]
theorem henonInv_apply (b c x y : ℂ) :
    henonInv b c (x, y) = (y, (y ^ 2 + c - x) / b) := rfl

/-- `Dynamics.henonInv b c` is continuous on $\mathbb{C} \times \mathbb{C}$ for every $b, c$. -/
theorem continuous_henonInv (b c : ℂ) : Continuous (henonInv b c) := by
  refine Continuous.prodMk continuous_snd ?_
  exact (((continuous_snd.pow 2).add continuous_const).sub continuous_fst).div_const b

/-- When $b \neq 0$, `Dynamics.henonInv b c` is a left inverse to `Dynamics.henonMap b c`. -/
theorem henonInv_henonMap {b c : ℂ} (hb : b ≠ 0) (p : ℂ × ℂ) :
    henonInv b c (henonMap b c p) = p := by
  rcases p with ⟨x, y⟩
  simp only [henonMap_apply, henonInv_apply]
  ext <;> simp [hb]

/-- When $b \neq 0$, `Dynamics.henonInv b c` is a right inverse to `Dynamics.henonMap b c`. -/
theorem henonMap_henonInv {b c : ℂ} (hb : b ≠ 0) (p : ℂ × ℂ) :
    henonMap b c (henonInv b c p) = p := by
  rcases p with ⟨x, y⟩
  simp only [henonInv_apply, henonMap_apply]
  ext <;> simp [mul_div_cancel₀ _ hb]

/-- For $b \neq 0$, `Dynamics.henonMap b c` defines a homeomorphism of
$\mathbb{C} \times \mathbb{C}$. -/
noncomputable def henonHomeomorph (b c : ℂ) (hb : b ≠ 0) : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) where
  toFun := henonMap b c
  invFun := henonInv b c
  left_inv := henonInv_henonMap hb
  right_inv := henonMap_henonInv hb
  continuous_toFun := continuous_henonMap b c
  continuous_invFun := continuous_henonInv b c

/-- Applying `Dynamics.henonHomeomorph` agrees with `Dynamics.henonMap`. -/
@[simp, grind =]
theorem henonHomeomorph_apply (b c : ℂ) (hb : b ≠ 0) (p : ℂ × ℂ) :
    henonHomeomorph b c hb p = henonMap b c p := rfl

/-- Applying the inverse of `Dynamics.henonHomeomorph` agrees with `Dynamics.henonInv`. -/
@[simp, grind =]
theorem henonHomeomorph_symm_apply (b c : ℂ) (hb : b ≠ 0) (p : ℂ × ℂ) :
    (henonHomeomorph b c hb).symm p = henonInv b c p := rfl

/-- At $b = 0$, the Hénon map collapses to $H_{0,c}(x, y) = (x^2 + c, x)$. -/
theorem henonMap_zero_first (c x y : ℂ) :
    henonMap 0 c (x, y) = (x ^ 2 + c, x) := by
  simp

/-- Positive iterates of $H_{0,c}$ record consecutive iterates of the quadratic polynomial
$z \mapsto z^2 + c$. -/
theorem henonMap_zero_iterate_succ (c x y : ℂ) (n : ℕ) :
    (henonMap 0 c)^[n + 1] (x, y) =
      ((fun z : ℂ ↦ z ^ 2 + c)^[n + 1] x, (fun z : ℂ ↦ z ^ 2 + c)^[n] x) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply' (henonMap 0 c), ih, henonMap_zero_first]
    simp only [Function.iterate_succ_apply']

/-- At $b = 0$, the first coordinate of the $n$-th Hénon iterate equals the $n$-th iterate of the
quadratic map $z \mapsto z^2 + c$. -/
theorem henonMap_zero_iterate (c x y : ℂ) (n : ℕ) :
    ((henonMap 0 c)^[n] (x, y)).1 = (fun z : ℂ ↦ z ^ 2 + c)^[n] x := by
  cases n with
  | zero => rfl
  | succ k => rw [henonMap_zero_iterate_succ]

/-- The horseshoe parameter locus
$\{(b, c) \in \mathbb{C}^\times \times \mathbb{C} \mid 2(1 + \lVert b \rVert)^2 < \lVert c \rVert\}$
on which $H_{b,c}$ is conjugate on its Julia set to the full two-shift. -/
def henonHorseshoeLocus : Set (ℂ × ℂ) :=
  {p | p.1 ≠ 0 ∧ 2 * (1 + ‖p.1‖) ^ 2 < ‖p.2‖}

/-- Definitional unfolding of `Dynamics.henonHorseshoeLocus`. -/
theorem henonHorseshoeLocus_def :
    henonHorseshoeLocus = {p | p.1 ≠ 0 ∧ 2 * (1 + ‖p.1‖) ^ 2 < ‖p.2‖} := rfl

/-- Membership characterization for `Dynamics.henonHorseshoeLocus`. -/
@[simp, grind =]
theorem mem_henonHorseshoeLocus_iff {p : ℂ × ℂ} :
    p ∈ henonHorseshoeLocus ↔ p.1 ≠ 0 ∧ 2 * (1 + ‖p.1‖) ^ 2 < ‖p.2‖ := Iff.rfl

/-- Concrete parameter witness $(1, 9)$ inside `Dynamics.henonHorseshoeLocus`. -/
theorem one_nine_mem_henonHorseshoeLocus :
    ((1 : ℂ), (9 : ℂ)) ∈ henonHorseshoeLocus := by
  rw [mem_henonHorseshoeLocus_iff]
  norm_num

end HenonFamily

/-! ### 2. Hubbard–Oberste-Vorth Trapping Bound -/

section TrappingBound

/-- The set $K^+(b, c)$ of points in $\mathbb{C}^2$ with bounded forward orbit under $H_{b,c}$. -/
def henonBoundedForwardSet (b c : ℂ) : Set (ℂ × ℂ) :=
  {p | BddAbove (Set.range fun n : ℕ ↦ ‖(henonMap b c)^[n] p‖)}

/-- Definitional unfolding of `Dynamics.henonBoundedForwardSet`. -/
theorem henonBoundedForwardSet_def (b c : ℂ) :
    henonBoundedForwardSet b c =
      {p | BddAbove (Set.range fun n : ℕ ↦ ‖(henonMap b c)^[n] p‖)} := rfl

/-- Membership characterization for `Dynamics.henonBoundedForwardSet`. -/
@[simp, grind =]
theorem mem_henonBoundedForwardSet_iff {b c : ℂ} {p : ℂ × ℂ} :
    p ∈ henonBoundedForwardSet b c ↔
      BddAbove (Set.range fun n : ℕ ↦ ‖(henonMap b c)^[n] p‖) := Iff.rfl

/-- The set $K^-(b, c)$ of points with bounded backward orbit under `Dynamics.henonInv b c`. -/
def henonBoundedBackwardSet (b c : ℂ) : Set (ℂ × ℂ) :=
  {p | BddAbove (Set.range fun n : ℕ ↦ ‖(henonInv b c)^[n] p‖)}

/-- Definitional unfolding of `Dynamics.henonBoundedBackwardSet`. -/
theorem henonBoundedBackwardSet_def (b c : ℂ) :
    henonBoundedBackwardSet b c =
      {p | BddAbove (Set.range fun n : ℕ ↦ ‖(henonInv b c)^[n] p‖)} := rfl

/-- Membership characterization for `Dynamics.henonBoundedBackwardSet`. -/
@[simp, grind =]
theorem mem_henonBoundedBackwardSet_iff {b c : ℂ} {p : ℂ × ℂ} :
    p ∈ henonBoundedBackwardSet b c ↔
      BddAbove (Set.range fun n : ℕ ↦ ‖(henonInv b c)^[n] p‖) := Iff.rfl

/-- The filled Julia set $K(H_{b,c}) = K^+(b, c) \cap K^-(b, c)$ of points with bounded forward and
backward orbits under $H_{b,c}$ (intended for invertible Hénon maps $b \neq 0$). -/
def henonFilledJuliaSet (b c : ℂ) : Set (ℂ × ℂ) :=
  henonBoundedForwardSet b c ∩ henonBoundedBackwardSet b c

/-- Definitional unfolding of `Dynamics.henonFilledJuliaSet`. -/
theorem henonFilledJuliaSet_def (b c : ℂ) :
    henonFilledJuliaSet b c = henonBoundedForwardSet b c ∩ henonBoundedBackwardSet b c := rfl

/-- Membership characterization for `Dynamics.henonFilledJuliaSet`. -/
theorem mem_henonFilledJuliaSet_iff {b c : ℂ} {p : ℂ × ℂ} :
    p ∈ henonFilledJuliaSet b c ↔
      p ∈ henonBoundedForwardSet b c ∧ p ∈ henonBoundedBackwardSet b c := Iff.rfl

private lemma bddAbove_range_shift_iff {f : ℕ → ℝ} :
    BddAbove (Set.range fun n ↦ f (n + 1)) ↔ BddAbove (Set.range f) := by
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨max (f 0) M, ?_⟩, fun ⟨M, hM⟩ ↦ ⟨M, ?_⟩⟩
  · rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact le_max_left _ _
    | succ k => exact (hM ⟨k, rfl⟩).trans (le_max_right _ _)
  · rintro _ ⟨n, rfl⟩
    exact hM ⟨n + 1, rfl⟩

/-- For $b \neq 0$, `Dynamics.henonFilledJuliaSet b c` is invariant under
`Dynamics.henonMap b c`. -/
theorem henonMap_mem_henonFilledJuliaSet_iff {b c : ℂ} (hb : b ≠ 0) {p : ℂ × ℂ} :
    henonMap b c p ∈ henonFilledJuliaSet b c ↔ p ∈ henonFilledJuliaSet b c := by
  simp only [mem_henonFilledJuliaSet_iff, mem_henonBoundedForwardSet_iff,
    mem_henonBoundedBackwardSet_iff]
  have hfwd : (fun n : ℕ ↦ ‖(henonMap b c)^[n] (henonMap b c p)‖) =
      fun n ↦ ‖(henonMap b c)^[n + 1] p‖ := by
    funext n
    rw [Function.iterate_succ_apply]
  have hbwd : (fun n : ℕ ↦ ‖(henonInv b c)^[n + 1] (henonMap b c p)‖) =
      fun n ↦ ‖(henonInv b c)^[n] p‖ := by
    funext n
    rw [Function.iterate_succ_apply, henonInv_henonMap hb]
  rw [hfwd, bddAbove_range_shift_iff (f := fun n ↦ ‖(henonMap b c)^[n] p‖),
    ← bddAbove_range_shift_iff (f := fun n ↦ ‖(henonInv b c)^[n] (henonMap b c p)‖), hbwd]

/-- For $b \neq 0$, `Dynamics.henonFilledJuliaSet b c` is invariant under
`Dynamics.henonInv b c`. -/
theorem henonInv_mem_henonFilledJuliaSet_iff {b c : ℂ} (hb : b ≠ 0) {p : ℂ × ℂ} :
    henonInv b c p ∈ henonFilledJuliaSet b c ↔ p ∈ henonFilledJuliaSet b c := by
  have h := henonMap_mem_henonFilledJuliaSet_iff (b := b) (c := c) hb (p := henonInv b c p)
  rw [henonMap_henonInv hb] at h
  exact h.symm

/-- For $b \neq 0$, every forward iterate of a point in `Dynamics.henonFilledJuliaSet b c` stays
in `Dynamics.henonFilledJuliaSet b c`. -/
theorem henonMap_iterate_mem_henonFilledJuliaSet {b c : ℂ} (hb : b ≠ 0) {p : ℂ × ℂ}
    (hp : p ∈ henonFilledJuliaSet b c) (n : ℕ) :
    (henonMap b c)^[n] p ∈ henonFilledJuliaSet b c := by
  induction n with
  | zero => exact hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (henonMap_mem_henonFilledJuliaSet_iff hb).mpr ih

/-- The Hubbard–Oberste-Vorth trapping radius
$\beta = \frac{1}{2}(\lVert b \rVert + 2 + \sqrt{(\lVert b \rVert + 2)^2 + 4 \lVert c \rVert})$. -/
noncomputable def henonTrapRadius (b c : ℂ) : ℝ :=
  (‖b‖ + 2 + Real.sqrt ((‖b‖ + 2) ^ 2 + 4 * ‖c‖)) / 2

/-- Definitional unfolding of `Dynamics.henonTrapRadius`. -/
theorem henonTrapRadius_def (b c : ℂ) :
    henonTrapRadius b c = (‖b‖ + 2 + Real.sqrt ((‖b‖ + 2) ^ 2 + 4 * ‖c‖)) / 2 := rfl

/-- The trapping radius satisfies $\lVert b \rVert + 2 \le \beta$. -/
theorem norm_add_two_le_henonTrapRadius (b c : ℂ) :
    ‖b‖ + 2 ≤ henonTrapRadius b c := by
  rw [henonTrapRadius_def]
  have hsq : ‖b‖ + 2 ≤ Real.sqrt ((‖b‖ + 2) ^ 2 + 4 * ‖c‖) := by
    calc
      ‖b‖ + 2 = Real.sqrt ((‖b‖ + 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((‖b‖ + 2) ^ 2 + 4 * ‖c‖) := Real.sqrt_le_sqrt (by linarith [norm_nonneg c])
  linarith

/-- The trapping radius satisfies $2 \le \beta$ for all complex parameters $b, c$. -/
theorem two_le_henonTrapRadius (b c : ℂ) : 2 ≤ henonTrapRadius b c := by
  linarith [norm_add_two_le_henonTrapRadius b c, norm_nonneg b]

/-- The trapping radius `Dynamics.henonTrapRadius b c` is strictly positive. -/
theorem henonTrapRadius_pos (b c : ℂ) : 0 < henonTrapRadius b c := by
  linarith [two_le_henonTrapRadius b c]

/-- The trapping radius satisfies $\beta^2 = (\lVert b \rVert + 2)\beta + \lVert c \rVert$. -/
theorem henonTrapRadius_sq (b c : ℂ) :
    (henonTrapRadius b c) ^ 2 = (‖b‖ + 2) * henonTrapRadius b c + ‖c‖ := by
  rw [henonTrapRadius_def]
  have hnonneg : 0 ≤ (‖b‖ + 2) ^ 2 + 4 * ‖c‖ := by positivity
  have hsqrt : (Real.sqrt ((‖b‖ + 2) ^ 2 + 4 * ‖c‖)) ^ 2 = (‖b‖ + 2) ^ 2 + 4 * ‖c‖ :=
    Real.sq_sqrt hnonneg
  nlinarith

private lemma mul_add_norm_lt_sq_of_henonTrapRadius_lt {b c : ℂ} {r : ℝ}
    (hr : henonTrapRadius b c < r) :
    (‖b‖ + 2) * r + ‖c‖ < r ^ 2 := by
  have hsq := henonTrapRadius_sq b c
  have hle := norm_add_two_le_henonTrapRadius b c
  have hpos : 0 < (r - henonTrapRadius b c) * (r + henonTrapRadius b c - (‖b‖ + 2)) :=
    mul_pos (by linarith) (by linarith [henonTrapRadius_pos b c])
  nlinarith

/-- One-step forward escape: if $\beta < \lVert p_1 \rVert$ and
$\lVert p_2 \rVert \le \lVert p_1 \rVert$, then
$\lVert (H_{b,c}(p))_1 \rVert > 2 \lVert p_1 \rVert$. -/
theorem two_mul_norm_fst_lt_henonMap {b c : ℂ} {p : ℂ × ℂ}
    (h1 : henonTrapRadius b c < ‖p.1‖) (h2 : ‖p.2‖ ≤ ‖p.1‖) :
    2 * ‖p.1‖ < ‖(henonMap b c p).1‖ := by
  rw [henonMap_def]
  dsimp only
  have hpoly : (‖b‖ + 2) * ‖p.1‖ + ‖c‖ < ‖p.1‖ ^ 2 :=
    mul_add_norm_lt_sq_of_henonTrapRadius_lt h1
  have hsub : ‖p.1 ^ 2‖ - ‖b * p.2 - c‖ ≤ ‖p.1 ^ 2 - (b * p.2 - c)‖ := norm_sub_norm_le _ _
  have htri : ‖b * p.2 - c‖ ≤ ‖b‖ * ‖p.2‖ + ‖c‖ :=
    (norm_sub_le _ _).trans_eq (by rw [norm_mul])
  have hby : ‖b‖ * ‖p.2‖ ≤ ‖b‖ * ‖p.1‖ := mul_le_mul_of_nonneg_left h2 (norm_nonneg b)
  have heq : p.1 ^ 2 + c - b * p.2 = p.1 ^ 2 - (b * p.2 - c) := by ring
  rw [heq]
  rw [norm_pow] at hsub
  linarith

/-- Iterated forward escape: if $\beta < \lVert p_1 \rVert$ and
$\lVert p_2 \rVert \le \lVert p_1 \rVert$, then
$2^n \lVert p_1 \rVert \le \lVert (H_{b,c}^{[n]}(p))_1 \rVert$, preserving
$\beta < \lVert \cdot_1 \rVert$ and $\lVert \cdot_2 \rVert \le \lVert \cdot_1 \rVert$. -/
theorem two_pow_mul_norm_fst_le_iterate {b c : ℂ} {p : ℂ × ℂ}
    (h1 : henonTrapRadius b c < ‖p.1‖) (h2 : ‖p.2‖ ≤ ‖p.1‖) (n : ℕ) :
    2 ^ n * ‖p.1‖ ≤ ‖((henonMap b c)^[n] p).1‖ ∧
      henonTrapRadius b c < ‖((henonMap b c)^[n] p).1‖ ∧
        ‖((henonMap b c)^[n] p).2‖ ≤ ‖((henonMap b c)^[n] p).1‖ := by
  induction n with
  | zero => simp [h1, h2]
  | succ k ih =>
    rcases ih with ⟨hpow, hk1, hk2⟩
    have hstep := two_mul_norm_fst_lt_henonMap hk1 hk2
    have hsnd : ((henonMap b c)^[k + 1] p).2 = ((henonMap b c)^[k] p).1 := by
      rw [Function.iterate_succ_apply', henonMap_def]
    rw [Function.iterate_succ_apply']
    have hβ : 0 < henonTrapRadius b c := henonTrapRadius_pos b c
    refine ⟨?_, ?_, ?_⟩
    · calc
        2 ^ (k + 1) * ‖p.1‖ = 2 * (2 ^ k * ‖p.1‖) := by ring
        _ ≤ 2 * ‖((henonMap b c)^[k] p).1‖ := by linarith
        _ ≤ ‖(henonMap b c ((henonMap b c)^[k] p)).1‖ := hstep.le
    · linarith
    · rw [← Function.iterate_succ_apply' (henonMap b c) k p, hsnd, Function.iterate_succ_apply']
      linarith [norm_nonneg ((henonMap b c)^[k] p).1]

/-- Forward escape: if $\beta < \lVert p_1 \rVert$ and $\lVert p_2 \rVert \le \lVert p_1 \rVert$,
then $p \notin K^+(b, c)$. -/
theorem notMem_henonBoundedForwardSet_of_trapRadius_lt {b c : ℂ} {p : ℂ × ℂ}
    (h1 : henonTrapRadius b c < ‖p.1‖) (h2 : ‖p.2‖ ≤ ‖p.1‖) :
    p ∉ henonBoundedForwardSet b c := by
  rw [mem_henonBoundedForwardSet_iff, not_bddAbove_iff]
  intro B
  have hp1 : 0 < ‖p.1‖ := (henonTrapRadius_pos b c).trans h1
  obtain ⟨N, hN⟩ :=
    (tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
      (B / ‖p.1‖ + 1)
  have hstep := (two_pow_mul_norm_fst_le_iterate h1 h2 N).1
  have hBN : B < (2 : ℝ) ^ N * ‖p.1‖ := by
    have hmul : (B / ‖p.1‖ + 1) * ‖p.1‖ ≤ 2 ^ N * ‖p.1‖ :=
      mul_le_mul_of_nonneg_right (hN N le_rfl) hp1.le
    have hdiv : (B / ‖p.1‖ + 1) * ‖p.1‖ = B + ‖p.1‖ := by
      field_simp [hp1.ne']
    linarith
  have hprod : ‖((henonMap b c)^[N] p).1‖ ≤ ‖(henonMap b c)^[N] p‖ := by
    rw [Prod.norm_def]
    exact le_max_left _ _
  exact ⟨‖(henonMap b c)^[N] p‖, ⟨N, rfl⟩, by linarith⟩

/-- One-step backward escape estimate: if $b \neq 0$, $\beta < \lVert p_2 \rVert$, and
$\lVert p_1 \rVert \le \lVert p_2 \rVert$, then
$(1 + 1 / \lVert b \rVert) \lVert p_2 \rVert < \lVert (H_{b,c}^{-1}(p))_2 \rVert$. -/
theorem one_add_inv_norm_mul_norm_snd_lt_henonInv {b c : ℂ} (hb : b ≠ 0) {p : ℂ × ℂ}
    (h1 : henonTrapRadius b c < ‖p.2‖) (h2 : ‖p.1‖ ≤ ‖p.2‖) :
    (1 + 1 / ‖b‖) * ‖p.2‖ < ‖(henonInv b c p).2‖ := by
  rw [henonInv_def]
  dsimp only
  have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hpoly : (‖b‖ + 2) * ‖p.2‖ + ‖c‖ < ‖p.2‖ ^ 2 :=
    mul_add_norm_lt_sq_of_henonTrapRadius_lt h1
  have hsub : ‖p.2 ^ 2‖ - ‖p.1 - c‖ ≤ ‖p.2 ^ 2 - (p.1 - c)‖ := norm_sub_norm_le _ _
  have htri : ‖p.1 - c‖ ≤ ‖p.1‖ + ‖c‖ := norm_sub_le _ _
  have heq : p.2 ^ 2 + c - p.1 = p.2 ^ 2 - (p.1 - c) := by ring
  rw [norm_pow] at hsub
  have hnum : (‖b‖ + 1) * ‖p.2‖ < ‖p.2 ^ 2 + c - p.1‖ := by rw [heq]; linarith
  rw [norm_div]
  calc
    (1 + 1 / ‖b‖) * ‖p.2‖ = ((‖b‖ + 1) * ‖p.2‖) / ‖b‖ := by field_simp [hbpos.ne']
    _ < ‖p.2 ^ 2 + c - p.1‖ / ‖b‖ := div_lt_div_of_pos_right hnum hbpos

/-- Iterated backward escape estimate: if $b \neq 0$, $\beta < \lVert p_2 \rVert$, and
$\lVert p_1 \rVert \le \lVert p_2 \rVert$, then
$(1 + 1 / \lVert b \rVert)^n \lVert p_2 \rVert \le \lVert ((H_{b,c}^{-1})^{[n]}(p))_2 \rVert$. -/
theorem one_add_inv_norm_pow_mul_norm_snd_le_iterate {b c : ℂ} (hb : b ≠ 0) {p : ℂ × ℂ}
    (h1 : henonTrapRadius b c < ‖p.2‖) (h2 : ‖p.1‖ ≤ ‖p.2‖) (n : ℕ) :
    (1 + 1 / ‖b‖) ^ n * ‖p.2‖ ≤ ‖((henonInv b c)^[n] p).2‖ ∧
      henonTrapRadius b c < ‖((henonInv b c)^[n] p).2‖ ∧
        ‖((henonInv b c)^[n] p).1‖ ≤ ‖((henonInv b c)^[n] p).2‖ := by
  have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hκ : 1 < 1 + 1 / ‖b‖ := by
    linarith [one_div_pos.mpr hbpos]
  induction n with
  | zero => simp [h1, h2]
  | succ k ih =>
    rcases ih with ⟨hpow, hk1, hk2⟩
    have hstep := one_add_inv_norm_mul_norm_snd_lt_henonInv hb hk1 hk2
    have hfst : ((henonInv b c)^[k + 1] p).1 = ((henonInv b c)^[k] p).2 := by
      rw [Function.iterate_succ_apply', henonInv_def]
    rw [Function.iterate_succ_apply']
    have hkpos : 0 < ‖((henonInv b c)^[k] p).2‖ := (henonTrapRadius_pos b c).trans hk1
    have hmul : ‖((henonInv b c)^[k] p).2‖ < (1 + 1 / ‖b‖) * ‖((henonInv b c)^[k] p).2‖ := by
      nlinarith
    refine ⟨?_, by linarith, ?_⟩
    · calc
        (1 + 1 / ‖b‖) ^ (k + 1) * ‖p.2‖ =
            (1 + 1 / ‖b‖) * ((1 + 1 / ‖b‖) ^ k * ‖p.2‖) := by ring
        _ ≤ (1 + 1 / ‖b‖) * ‖((henonInv b c)^[k] p).2‖ :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ ‖(henonInv b c ((henonInv b c)^[k] p)).2‖ := hstep.le
    · rw [← Function.iterate_succ_apply' (henonInv b c) k p, hfst, Function.iterate_succ_apply']
      linarith

/-- Backward escape: if $b \neq 0$, $\beta < \lVert p_2 \rVert$, and
$\lVert p_1 \rVert \le \lVert p_2 \rVert$, then $p \notin K^-(b, c)$. -/
theorem notMem_henonBoundedBackwardSet_of_trapRadius_lt {b c : ℂ} (hb : b ≠ 0) {p : ℂ × ℂ}
    (h1 : henonTrapRadius b c < ‖p.2‖) (h2 : ‖p.1‖ ≤ ‖p.2‖) :
    p ∉ henonBoundedBackwardSet b c := by
  rw [mem_henonBoundedBackwardSet_iff, not_bddAbove_iff]
  intro B
  have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hκ : 1 < 1 + 1 / ‖b‖ := by linarith [one_div_pos.mpr hbpos]
  have hp2 : 0 < ‖p.2‖ := (henonTrapRadius_pos b c).trans h1
  obtain ⟨N, hN⟩ :=
    (tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hκ)) (B / ‖p.2‖ + 1)
  have hstep := (one_add_inv_norm_pow_mul_norm_snd_le_iterate hb h1 h2 N).1
  have hBN : B < (1 + 1 / ‖b‖) ^ N * ‖p.2‖ := by
    have hmul : (B / ‖p.2‖ + 1) * ‖p.2‖ ≤ (1 + 1 / ‖b‖) ^ N * ‖p.2‖ :=
      mul_le_mul_of_nonneg_right (hN N le_rfl) hp2.le
    have hdiv : (B / ‖p.2‖ + 1) * ‖p.2‖ = B + ‖p.2‖ := by
      field_simp [hp2.ne']
    linarith
  have hprod : ‖((henonInv b c)^[N] p).2‖ ≤ ‖(henonInv b c)^[N] p‖ := by
    rw [Prod.norm_def]
    exact le_max_right _ _
  exact ⟨‖(henonInv b c)^[N] p‖, ⟨N, rfl⟩, by linarith⟩

/-- Hubbard–Oberste-Vorth trapping theorem: for $b \neq 0$, every $(x, y) \in K(H_{b,c})$ satisfies
$\lVert x \rVert \le \beta$ and $\lVert y \rVert \le \beta$. -/
theorem mem_henonFilledJuliaSet_norm_le_trapRadius {b c : ℂ} (hb : b ≠ 0) {x y : ℂ}
    (hxy : (x, y) ∈ henonFilledJuliaSet b c) :
    ‖x‖ ≤ henonTrapRadius b c ∧ ‖y‖ ≤ henonTrapRadius b c := by
  by_contra hnot
  rcases not_and_or.mp hnot with hx | hy
  · have hx' : henonTrapRadius b c < ‖x‖ := lt_of_not_ge hx
    rcases le_total ‖y‖ ‖x‖ with hyx | hxy_norm
    · exact notMem_henonBoundedForwardSet_of_trapRadius_lt hx' hyx hxy.1
    · exact notMem_henonBoundedBackwardSet_of_trapRadius_lt hb (hx'.trans_le hxy_norm)
        hxy_norm hxy.2
  · have hy' : henonTrapRadius b c < ‖y‖ := lt_of_not_ge hy
    rcases le_total ‖x‖ ‖y‖ with hxy_norm | hyx
    · exact notMem_henonBoundedBackwardSet_of_trapRadius_lt hb hy' hxy_norm hxy.2
    · exact notMem_henonBoundedForwardSet_of_trapRadius_lt (hy'.trans_le hyx) hyx hxy.1

/-- Coordinatewise trapping bound: for $b \neq 0$, every $(x, y) \in K(H_{b,c})$ lies in the
four-dimensional cube $[-\beta, \beta]^4$. -/
theorem mem_henonFilledJuliaSet_abs_coords_le_trapRadius {b c : ℂ} (hb : b ≠ 0) {x y : ℂ}
    (hxy : (x, y) ∈ henonFilledJuliaSet b c) :
    |x.re| ≤ henonTrapRadius b c ∧ |x.im| ≤ henonTrapRadius b c ∧
      |y.re| ≤ henonTrapRadius b c ∧ |y.im| ≤ henonTrapRadius b c := by
  obtain ⟨hx, hy⟩ := mem_henonFilledJuliaSet_norm_le_trapRadius hb hxy
  exact ⟨(Complex.abs_re_le_norm x).trans hx, (Complex.abs_im_le_norm x).trans hx,
    (Complex.abs_re_le_norm y).trans hy, (Complex.abs_im_le_norm y).trans hy⟩

/-- Non-vacuity witness: $(0, 0) \in K(H_{1,0})$. -/
theorem zero_mem_henonFilledJuliaSet :
    ((0 : ℂ), (0 : ℂ)) ∈ henonFilledJuliaSet 1 0 := by
  have hmap : ∀ n : ℕ, (henonMap 1 0)^[n] ((0 : ℂ), (0 : ℂ)) = (0, 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih => simp [Function.iterate_succ_apply', ih]
  have hinv : ∀ n : ℕ, (henonInv 1 0)^[n] ((0 : ℂ), (0 : ℂ)) = (0, 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih => simp [Function.iterate_succ_apply', ih]
  refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩
  · rintro _ ⟨n, rfl⟩; simp [hmap n]
  · rintro _ ⟨n, rfl⟩; simp [hinv n]

end TrappingBound

/-! ### 3. Sound Interval Arithmetic and Box Enclosures for Arai's Algorithm -/

section IntervalArithmetic

/-- A closed nonempty real interval $[lo, hi] \subseteq \mathbb{R}$. -/
@[ext]
structure RealInterval where
  /-- Lower endpoint of the interval. -/
  lo : ℝ
  /-- Upper endpoint of the interval. -/
  hi : ℝ
  /-- Ordering invariant `lo ≤ hi` ensuring nonemptiness. -/
  lo_le : lo ≤ hi

/-- Membership $x \in I$ for a real interval $I = [lo, hi]$. -/
instance : Membership ℝ RealInterval where
  mem I x := I.lo ≤ x ∧ x ≤ I.hi
/-- Membership characterization for `Dynamics.RealInterval`. -/
@[simp, grind =]
theorem RealInterval.mem_iff {I : RealInterval} {x : ℝ} :
    x ∈ I ↔ I.lo ≤ x ∧ x ≤ I.hi := Iff.rfl

/-- Underlying subset $\mathrm{Icc}\;lo\;hi \subseteq \mathbb{R}$ of a `Dynamics.RealInterval`. -/
def RealInterval.toSet (I : RealInterval) : Set ℝ :=
  Set.Icc I.lo I.hi
/-- Definitional unfolding of `Dynamics.RealInterval.toSet`. -/
theorem RealInterval.toSet_def (I : RealInterval) :
    I.toSet = Set.Icc I.lo I.hi := rfl
/-- Membership characterization for `Dynamics.RealInterval.toSet`. -/
theorem RealInterval.mem_toSet_iff {I : RealInterval} {x : ℝ} :
    x ∈ I.toSet ↔ x ∈ I := Iff.rfl

/-- Degenerate singleton interval $[a, a]$. -/
def RealInterval.point (a : ℝ) : RealInterval where
  lo := a
  hi := a
  lo_le := le_rfl
/-- Lower endpoint of `Dynamics.RealInterval.point a`. -/
@[simp, grind =]
theorem RealInterval.point_lo (a : ℝ) : (RealInterval.point a).lo = a := rfl
/-- Upper endpoint of `Dynamics.RealInterval.point a`. -/
@[simp, grind =]
theorem RealInterval.point_hi (a : ℝ) : (RealInterval.point a).hi = a := rfl
/-- Exact point membership in `Dynamics.RealInterval.point a`. -/
theorem RealInterval.mem_point_iff {a x : ℝ} :
    x ∈ RealInterval.point a ↔ x = a := by
  simp only [mem_iff, point_lo, point_hi]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩

/-- Interval addition $[a, b] + [c, d] = [a + c, b + d]$. -/
def RealInterval.add (I J : RealInterval) : RealInterval where
  lo := I.lo + J.lo
  hi := I.hi + J.hi
  lo_le := add_le_add I.lo_le J.lo_le
/-- Definitional unfolding of `Dynamics.RealInterval.add`. -/
theorem RealInterval.add_def (I J : RealInterval) :
    I.add J = ⟨I.lo + J.lo, I.hi + J.hi, add_le_add I.lo_le J.lo_le⟩ := rfl
/-- Soundness of `Dynamics.RealInterval.add`. -/
theorem RealInterval.add_mem {I J : RealInterval} {x y : ℝ} (hx : x ∈ I) (hy : y ∈ J) :
    x + y ∈ I.add J :=
  ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

/-- Interval subtraction $[a, b] - [c, d] = [a - d, b - c]$. -/
def RealInterval.sub (I J : RealInterval) : RealInterval where
  lo := I.lo - J.hi
  hi := I.hi - J.lo
  lo_le := sub_le_sub I.lo_le J.lo_le
/-- Definitional unfolding of `Dynamics.RealInterval.sub`. -/
theorem RealInterval.sub_def (I J : RealInterval) :
    I.sub J = ⟨I.lo - J.hi, I.hi - J.lo, sub_le_sub I.lo_le J.lo_le⟩ := rfl
/-- Soundness of `Dynamics.RealInterval.sub`. -/
theorem RealInterval.sub_mem {I J : RealInterval} {x y : ℝ} (hx : x ∈ I) (hy : y ∈ J) :
    x - y ∈ I.sub J :=
  ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

private lemma min_mul_le_mul_le_max_mul {a b c y : ℝ} (hy1 : b ≤ y) (hy2 : y ≤ c) :
    min (a * b) (a * c) ≤ a * y ∧ a * y ≤ max (a * b) (a * c) := by
  rcases le_total 0 a with ha | ha
  · refine ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 ha),
      (mul_le_mul_of_nonneg_left hy2 ha).trans (le_max_right _ _)⟩
  · refine ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 ha),
      (mul_le_mul_of_nonpos_left hy1 ha).trans (le_max_left _ _)⟩

/-- Interval multiplication taking the minimum and maximum over all four endpoint products. -/
noncomputable def RealInterval.mul (I J : RealInterval) : RealInterval where
  lo := min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))
  hi := max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))
  lo_le := (min_le_left _ _ |>.trans (min_le_left _ _)).trans
    ((le_max_left _ _).trans (le_max_left _ _))

/-- Definitional unfolding of `Dynamics.RealInterval.mul`. -/
theorem RealInterval.mul_def (I J : RealInterval) :
    (I.mul J).lo =
        min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) ∧
      (I.mul J).hi =
        max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) :=
  ⟨rfl, rfl⟩

/-- Soundness of `Dynamics.RealInterval.mul`. -/
theorem RealInterval.mul_mem {I J : RealInterval} {x y : ℝ} (hx : x ∈ I) (hy : y ∈ J) :
    x * y ∈ I.mul J := by
  have hx_mul := min_mul_le_mul_le_max_mul (a := y) hx.1 hx.2
  rw [mul_comm y x, mul_comm y I.lo, mul_comm y I.hi] at hx_mul
  have hlo := min_mul_le_mul_le_max_mul (a := I.lo) hy.1 hy.2
  have hhi := min_mul_le_mul_le_max_mul (a := I.hi) hy.1 hy.2
  refine ⟨?_, ?_⟩
  · calc
      (I.mul J).lo ≤ min (I.lo * y) (I.hi * y) := le_min ((min_le_left _ _).trans hlo.1)
        ((min_le_right _ _).trans hhi.1)
      _ ≤ x * y := hx_mul.1
  · calc
      x * y ≤ max (I.lo * y) (I.hi * y) := hx_mul.2
      _ ≤ (I.mul J).hi := max_le (hlo.2.trans (le_max_left _ _))
        (hhi.2.trans (le_max_right _ _))

/-- Sharp interval squaring giving the exact image $\{x^2 \mid x \in I\}$. -/
noncomputable def RealInterval.sq (I : RealInterval) : RealInterval where
  lo := if I.lo ≤ 0 ∧ 0 ≤ I.hi then 0 else min (I.lo ^ 2) (I.hi ^ 2)
  hi := max (I.lo ^ 2) (I.hi ^ 2)
  lo_le := by
    split_ifs with h
    · exact (sq_nonneg I.lo).trans (le_max_left _ _)
    · exact (min_le_left _ _).trans (le_max_left _ _)

/-- Definitional unfolding of `Dynamics.RealInterval.sq`. -/
theorem RealInterval.sq_def (I : RealInterval) :
    I.sq.lo = (if I.lo ≤ 0 ∧ 0 ≤ I.hi then 0 else min (I.lo ^ 2) (I.hi ^ 2)) ∧
      I.sq.hi = max (I.lo ^ 2) (I.hi ^ 2) :=
  ⟨rfl, rfl⟩

/-- Soundness of `Dynamics.RealInterval.sq`. -/
theorem RealInterval.sq_mem {I : RealInterval} {x : ℝ} (hx : x ∈ I) :
    x ^ 2 ∈ I.sq := by
  have hhi : x ^ 2 ≤ max (I.lo ^ 2) (I.hi ^ 2) := by
    rcases le_total 0 x with hx0 | hx0
    · exact (by nlinarith [hx.2] : x ^ 2 ≤ I.hi ^ 2).trans (le_max_right _ _)
    · exact (by nlinarith [hx.1] : x ^ 2 ≤ I.lo ^ 2).trans (le_max_left _ _)
  refine ⟨?_, hhi⟩
  rw [(RealInterval.sq_def I).1]
  split_ifs with h0
  · exact sq_nonneg x
  · rcases not_and_or.mp h0 with hlo | hhi0
    · have h1 : 0 < I.lo := lt_of_not_ge hlo
      exact (min_le_left _ _).trans (by nlinarith [hx.1])
    · have h1 : I.hi < 0 := lt_of_not_ge hhi0
      exact (min_le_right _ _).trans (by nlinarith [hx.2])

/-- A complex rectangular box $B_{\mathrm{re}} + i B_{\mathrm{im}} \subseteq \mathbb{C}$. -/
@[ext]
structure ComplexBox where
  /-- Real-part interval. -/
  re : RealInterval
  /-- Imaginary-part interval. -/
  im : RealInterval

/-- Membership $z \in B$ for a `Dynamics.ComplexBox`. -/
instance : Membership ℂ ComplexBox where
  mem B z := z.re ∈ B.re ∧ z.im ∈ B.im
/-- Membership characterization for `Dynamics.ComplexBox`. -/
theorem ComplexBox.mem_iff {B : ComplexBox} {z : ℂ} :
    z ∈ B ↔ z.re ∈ B.re ∧ z.im ∈ B.im := Iff.rfl

/-- Underlying subset of $\mathbb{C}$ of a `Dynamics.ComplexBox`. -/
def ComplexBox.toSet (B : ComplexBox) : Set ℂ :=
  {z | z ∈ B}
/-- Definitional unfolding of `Dynamics.ComplexBox.toSet`. -/
theorem ComplexBox.toSet_def (B : ComplexBox) : B.toSet = {z | z ∈ B} := rfl
/-- Membership characterization for `Dynamics.ComplexBox.toSet`. -/
theorem ComplexBox.mem_toSet_iff {B : ComplexBox} {z : ℂ} :
    z ∈ B.toSet ↔ z ∈ B := Iff.rfl

/-- Degenerate singleton complex box $\{z\}$. -/
def ComplexBox.point (z : ℂ) : ComplexBox where
  re := RealInterval.point z.re
  im := RealInterval.point z.im
/-- Exact point membership in `Dynamics.ComplexBox.point z`. -/
@[simp, grind =]
theorem ComplexBox.mem_point_iff {z w : ℂ} :
    w ∈ ComplexBox.point z ↔ w = z := by
  simp only [mem_iff, point, RealInterval.mem_point_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ Complex.ext h1 h2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Complex box addition. -/
def ComplexBox.add (A B : ComplexBox) : ComplexBox where
  re := A.re.add B.re
  im := A.im.add B.im
/-- Definitional unfolding of `Dynamics.ComplexBox.add`. -/
theorem ComplexBox.add_def (A B : ComplexBox) :
    A.add B = ⟨A.re.add B.re, A.im.add B.im⟩ := rfl
/-- Soundness of `Dynamics.ComplexBox.add`. -/
theorem ComplexBox.add_mem {A B : ComplexBox} {z w : ℂ} (hz : z ∈ A) (hw : w ∈ B) :
    z + w ∈ A.add B :=
  ⟨RealInterval.add_mem hz.1 hw.1, RealInterval.add_mem hz.2 hw.2⟩

/-- Complex box subtraction. -/
def ComplexBox.sub (A B : ComplexBox) : ComplexBox where
  re := A.re.sub B.re
  im := A.im.sub B.im
/-- Definitional unfolding of `Dynamics.ComplexBox.sub`. -/
theorem ComplexBox.sub_def (A B : ComplexBox) :
    A.sub B = ⟨A.re.sub B.re, A.im.sub B.im⟩ := rfl
/-- Soundness of `Dynamics.ComplexBox.sub`. -/
theorem ComplexBox.sub_mem {A B : ComplexBox} {z w : ℂ} (hz : z ∈ A) (hw : w ∈ B) :
    z - w ∈ A.sub B :=
  ⟨RealInterval.sub_mem hz.1 hw.1, RealInterval.sub_mem hz.2 hw.2⟩

/-- Complex box multiplication using real and imaginary interval arithmetic. -/
noncomputable def ComplexBox.mul (A B : ComplexBox) : ComplexBox where
  re := (A.re.mul B.re).sub (A.im.mul B.im)
  im := (A.re.mul B.im).add (A.im.mul B.re)

/-- Definitional unfolding of `Dynamics.ComplexBox.mul`. -/
theorem ComplexBox.mul_def (A B : ComplexBox) :
    A.mul B = ⟨(A.re.mul B.re).sub (A.im.mul B.im), (A.re.mul B.im).add (A.im.mul B.re)⟩ := rfl

/-- Soundness of `Dynamics.ComplexBox.mul`. -/
theorem ComplexBox.mul_mem {A B : ComplexBox} {z w : ℂ} (hz : z ∈ A) (hw : w ∈ B) :
    z * w ∈ A.mul B := by
  rw [ComplexBox.mem_iff, Complex.mul_re, Complex.mul_im]
  exact ⟨RealInterval.sub_mem (RealInterval.mul_mem hz.1 hw.1) (RealInterval.mul_mem hz.2 hw.2),
    RealInterval.add_mem (RealInterval.mul_mem hz.1 hw.2) (RealInterval.mul_mem hz.2 hw.1)⟩

/-- Sharp complex box squaring using `Dynamics.RealInterval.sq` for the real part. -/
noncomputable def ComplexBox.sq (A : ComplexBox) : ComplexBox where
  re := A.re.sq.sub A.im.sq
  im := (A.re.mul A.im).add (A.re.mul A.im)

/-- Definitional unfolding of `Dynamics.ComplexBox.sq`. -/
theorem ComplexBox.sq_def (A : ComplexBox) :
    A.sq = ⟨A.re.sq.sub A.im.sq, (A.re.mul A.im).add (A.re.mul A.im)⟩ := rfl

/-- Soundness of `Dynamics.ComplexBox.sq`. -/
theorem ComplexBox.sq_mem {A : ComplexBox} {z : ℂ} (hz : z ∈ A) :
    z ^ 2 ∈ A.sq := by
  have hre : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by simp [pow_two]
  have him : (z ^ 2).im = z.re * z.im + z.re * z.im := by simp [pow_two]; ring
  rw [ComplexBox.mem_iff, hre, him]
  exact ⟨RealInterval.sub_mem (RealInterval.sq_mem hz.1) (RealInterval.sq_mem hz.2),
    RealInterval.add_mem (RealInterval.mul_mem hz.1 hz.2) (RealInterval.mul_mem hz.1 hz.2)⟩

/-- A four-dimensional product box $Q_1 \times Q_2 \subseteq \mathbb{C}^2$. -/
@[ext]
structure HenonBox where
  /-- First complex coordinate box. -/
  fst : ComplexBox
  /-- Second complex coordinate box. -/
  snd : ComplexBox

/-- Membership $p \in Q$ for a `Dynamics.HenonBox`. -/
instance : Membership (ℂ × ℂ) HenonBox where
  mem Q p := p.1 ∈ Q.fst ∧ p.2 ∈ Q.snd

/-- Membership characterization for `Dynamics.HenonBox`. -/
theorem HenonBox.mem_iff {Q : HenonBox} {p : ℂ × ℂ} :
    p ∈ Q ↔ p.1 ∈ Q.fst ∧ p.2 ∈ Q.snd := Iff.rfl

/-- Underlying subset of $\mathbb{C} \times \mathbb{C}$ of a `Dynamics.HenonBox`. -/
def HenonBox.toSet (Q : HenonBox) : Set (ℂ × ℂ) :=
  {p | p ∈ Q}

/-- Definitional unfolding of `Dynamics.HenonBox.toSet`. -/
theorem HenonBox.toSet_def (Q : HenonBox) : Q.toSet = {p | p ∈ Q} := rfl

/-- Membership characterization for `Dynamics.HenonBox.toSet`. -/
theorem HenonBox.mem_toSet_iff {Q : HenonBox} {p : ℂ × ℂ} :
    p ∈ Q.toSet ↔ p ∈ Q := Iff.rfl

/-- The four-dimensional trapping cube $[-\beta, \beta]^4 \subseteq \mathbb{C}^2$ for
$\beta \ge 0$. -/
def trapCube (β : ℝ) (hβ : 0 ≤ β) : HenonBox where
  fst := ⟨⟨-β, β, by linarith⟩, ⟨-β, β, by linarith⟩⟩
  snd := ⟨⟨-β, β, by linarith⟩, ⟨-β, β, by linarith⟩⟩

/-- Definitional unfolding of `Dynamics.trapCube`. -/
theorem trapCube_def (β : ℝ) (hβ : 0 ≤ β) :
    trapCube β hβ =
      ⟨⟨⟨-β, β, by linarith⟩, ⟨-β, β, by linarith⟩⟩,
        ⟨⟨-β, β, by linarith⟩, ⟨-β, β, by linarith⟩⟩⟩ := rfl

/-- Membership characterization for `Dynamics.trapCube β hβ`. -/
theorem mem_trapCube_iff {β : ℝ} (hβ : 0 ≤ β) {p : ℂ × ℂ} :
    p ∈ trapCube β hβ ↔
      |p.1.re| ≤ β ∧ |p.1.im| ≤ β ∧ |p.2.re| ≤ β ∧ |p.2.im| ≤ β := by
  simp only [HenonBox.mem_iff, ComplexBox.mem_iff, RealInterval.mem_iff, trapCube, abs_le]
  tauto

/-- For $b \neq 0$, every point of `Dynamics.henonFilledJuliaSet b c` lies in the trapping cube
of side `Dynamics.henonTrapRadius b c`. -/
theorem mem_trapCube_of_mem_henonFilledJuliaSet {b c : ℂ} (hb : b ≠ 0) {p : ℂ × ℂ}
    (hp : p ∈ henonFilledJuliaSet b c) :
    p ∈ trapCube (henonTrapRadius b c) (henonTrapRadius_pos b c).le :=
  (mem_trapCube_iff (henonTrapRadius_pos b c).le).mpr
    (mem_henonFilledJuliaSet_abs_coords_le_trapRadius hb hp)

/-- Interval enclosure of the complex Hénon map over parameter boxes `b, c : ComplexBox` and state
box `Q : HenonBox`. -/
noncomputable def henonBoxStep (b c : ComplexBox) (Q : HenonBox) : HenonBox where
  fst := (Q.fst.sq.add c).sub (b.mul Q.snd)
  snd := Q.fst

/-- Definitional unfolding of `Dynamics.henonBoxStep`. -/
theorem henonBoxStep_def (b c : ComplexBox) (Q : HenonBox) :
    henonBoxStep b c Q = ⟨(Q.fst.sq.add c).sub (b.mul Q.snd), Q.fst⟩ := rfl

/-- One-step soundness of `Dynamics.henonBoxStep`: if $b_0 \in b$, $c_0 \in c$, and $p \in Q$, then
$H_{b_0, c_0}(p) \in \mathrm{henonBoxStep}\;b\;c\;Q$. -/
theorem henonMap_mem_henonBoxStep {b₀ c₀ : ℂ} {b c : ComplexBox} {p : ℂ × ℂ} {Q : HenonBox}
    (hb : b₀ ∈ b) (hc : c₀ ∈ c) (hp : p ∈ Q) :
    henonMap b₀ c₀ p ∈ henonBoxStep b c Q := by
  rw [henonBoxStep_def, HenonBox.mem_iff, henonMap_def]
  exact ⟨ComplexBox.sub_mem (ComplexBox.add_mem (ComplexBox.sq_mem hp.1) hc)
    (ComplexBox.mul_mem hb hp.2), hp.1⟩

/-- Iterated soundness of `Dynamics.henonBoxStep` for all $n \in \mathbb{N}$. -/
theorem henonMap_iterate_mem_henonBoxStep_iterate {b₀ c₀ : ℂ} {b c : ComplexBox}
    {p : ℂ × ℂ} {Q : HenonBox} (hb : b₀ ∈ b) (hc : c₀ ∈ c) (hp : p ∈ Q) (n : ℕ) :
    (henonMap b₀ c₀)^[n] p ∈ (henonBoxStep b c)^[n] Q := by
  induction n with
  | zero => exact hp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact henonMap_mem_henonBoxStep hb hc ih

/-- Disjointness predicate between a real interval $I$ and $[-\beta, \beta]$. -/
def RealInterval.disjointSymm (I : RealInterval) (β : ℝ) : Prop :=
  I.hi < -β ∨ β < I.lo

/-- Disjointness predicate between a complex box $B$ and $[-\beta, \beta]^2$. -/
def ComplexBox.disjointTrapSquare (B : ComplexBox) (β : ℝ) : Prop :=
  B.re.disjointSymm β ∨ B.im.disjointSymm β

/-- Explicit coordinate-disjointness certificate between a `Dynamics.HenonBox` and the trapping
cube $[-\beta, \beta]^4$. -/
def boxDisjointTrapCube (Q : HenonBox) (β : ℝ) : Prop :=
  Q.fst.disjointTrapSquare β ∨ Q.snd.disjointTrapSquare β

private lemma notMem_symm_of_disjointSymm {I : RealInterval} {β x : ℝ}
    (hdisj : I.disjointSymm β) (hx : x ∈ I) : ¬ (-β ≤ x ∧ x ≤ β) := by
  rintro ⟨hx1, hx2⟩
  rcases hdisj with hlo | hhi <;> linarith [hx.1, hx.2]

/-- `Dynamics.boxDisjointTrapCube Q β` implies set-theoretic disjointness of `Q.toSet` from
`(trapCube β hβ).toSet`. -/
theorem disjoint_toSet_trapCube_of_boxDisjointTrapCube {Q : HenonBox} {β : ℝ} (hβ : 0 ≤ β)
    (hdisj : boxDisjointTrapCube Q β) :
    Disjoint Q.toSet (trapCube β hβ).toSet := by
  refine Set.disjoint_left.mpr fun p hpQ hpT ↦ ?_
  rw [HenonBox.mem_toSet_iff] at hpQ
  rw [HenonBox.mem_toSet_iff, mem_trapCube_iff hβ] at hpT
  rcases hdisj with (hre | him) | (hre | him)
  · exact notMem_symm_of_disjointSymm hre hpQ.1.1 (abs_le.mp hpT.1)
  · exact notMem_symm_of_disjointSymm him hpQ.1.2 (abs_le.mp hpT.2.1)
  · exact notMem_symm_of_disjointSymm hre hpQ.2.1 (abs_le.mp hpT.2.2.1)
  · exact notMem_symm_of_disjointSymm him hpQ.2.2 (abs_le.mp hpT.2.2.2)

private lemma exists_mem_inter_symm_of_not_disjointSymm {I : RealInterval} {β : ℝ} (hβ : 0 ≤ β)
    (hnd : ¬ I.disjointSymm β) : ∃ x : ℝ, x ∈ I ∧ -β ≤ x ∧ x ≤ β := by
  rw [RealInterval.disjointSymm, not_or, not_lt, not_lt] at hnd
  refine ⟨max I.lo (-β), ⟨le_max_left _ _, max_le I.lo_le hnd.1⟩, le_max_right _ _,
    max_le hnd.2 (by linarith)⟩

/-- `Dynamics.boxDisjointTrapCube Q β` holds if and only if `Q.toSet` is disjoint from
`(trapCube β hβ).toSet`. -/
theorem boxDisjointTrapCube_iff_disjoint {Q : HenonBox} {β : ℝ} (hβ : 0 ≤ β) :
    boxDisjointTrapCube Q β ↔ Disjoint Q.toSet (trapCube β hβ).toSet := by
  refine ⟨disjoint_toSet_trapCube_of_boxDisjointTrapCube hβ, fun hdisj ↦ ?_⟩
  by_contra hnd
  simp only [boxDisjointTrapCube, ComplexBox.disjointTrapSquare, not_or] at hnd
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hnd
  obtain ⟨x1, hx1, hx1a, hx1b⟩ := exists_mem_inter_symm_of_not_disjointSymm hβ h1
  obtain ⟨x2, hx2, hx2a, hx2b⟩ := exists_mem_inter_symm_of_not_disjointSymm hβ h2
  obtain ⟨y1, hy1, hy1a, hy1b⟩ := exists_mem_inter_symm_of_not_disjointSymm hβ h3
  obtain ⟨y2, hy2, hy2a, hy2b⟩ := exists_mem_inter_symm_of_not_disjointSymm hβ h4
  let p : ℂ × ℂ := (⟨x1, x2⟩, ⟨y1, y2⟩)
  have hpQ : p ∈ Q.toSet := ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  have hpT : p ∈ (trapCube β hβ).toSet :=
    (mem_trapCube_iff hβ).mpr ⟨abs_le.mpr ⟨hx1a, hx1b⟩, abs_le.mpr ⟨hx2a, hx2b⟩,
      abs_le.mpr ⟨hy1a, hy1b⟩, abs_le.mpr ⟨hy2a, hy2b⟩⟩
  exact (Set.disjoint_left.mp hdisj) hpQ hpT

/-- Soundness of Arai's iterative exclusion test: if the $N$-th box iterate of $Q$ is disjoint
from the trapping cube of side $\beta(b_0, c_0)$ (with $b_0 \neq 0$), then no point of $Q$ belongs
to $K(H_{b_0, c_0})$. -/
theorem notMem_henonFilledJuliaSet_of_disjoint_trapCube {b₀ c₀ : ℂ} (hb₀ : b₀ ≠ 0)
    {b c : ComplexBox} {Q : HenonBox} (hb : b₀ ∈ b) (hc : c₀ ∈ c) (N : ℕ)
    (hdisj : Disjoint ((henonBoxStep b c)^[N] Q).toSet
      (trapCube (henonTrapRadius b₀ c₀) (henonTrapRadius_pos b₀ c₀).le).toSet)
    {p : ℂ × ℂ} (hp : p ∈ Q) :
    p ∉ henonFilledJuliaSet b₀ c₀ := by
  intro hpK
  have hiterK : (henonMap b₀ c₀)^[N] p ∈ henonFilledJuliaSet b₀ c₀ :=
    henonMap_iterate_mem_henonFilledJuliaSet hb₀ hpK N
  have hiterT : ((henonMap b₀ c₀)^[N] p) ∈
      (trapCube (henonTrapRadius b₀ c₀) (henonTrapRadius_pos b₀ c₀).le).toSet :=
    mem_trapCube_of_mem_henonFilledJuliaSet hb₀ hiterK
  have hiterQ : ((henonMap b₀ c₀)^[N] p) ∈ ((henonBoxStep b c)^[N] Q).toSet :=
    henonMap_iterate_mem_henonBoxStep_iterate hb hc hp N
  exact (Set.disjoint_left.mp hdisj) hiterQ hiterT

/-- Certificate corollary using `Dynamics.boxDisjointTrapCube` directly. -/
theorem notMem_henonFilledJuliaSet_of_boxDisjointTrapCube {b₀ c₀ : ℂ} (hb₀ : b₀ ≠ 0)
    {b c : ComplexBox} {Q : HenonBox} (hb : b₀ ∈ b) (hc : c₀ ∈ c) (N : ℕ)
    (hdisj : boxDisjointTrapCube ((henonBoxStep b c)^[N] Q) (henonTrapRadius b₀ c₀))
    {p : ℂ × ℂ} (hp : p ∈ Q) :
    p ∉ henonFilledJuliaSet b₀ c₀ :=
  notMem_henonFilledJuliaSet_of_disjoint_trapCube hb₀ hb hc N
    (disjoint_toSet_trapCube_of_boxDisjointTrapCube (henonTrapRadius_pos b₀ c₀).le hdisj) hp

/-- Exact evaluation of `Dynamics.henonTrapRadius 1 0 = 3`. -/
theorem henonTrapRadius_one_zero : henonTrapRadius (1 : ℂ) (0 : ℂ) = 3 := by
  rw [henonTrapRadius_def]
  have h9 : Real.sqrt ((‖(1 : ℂ)‖ + 2) ^ 2 + 4 * ‖(0 : ℂ)‖) = 3 := by
    have harg : (‖(1 : ℂ)‖ + 2) ^ 2 + 4 * ‖(0 : ℂ)‖ = 3 ^ 2 := by norm_num
    rw [harg, Real.sqrt_sq (by norm_num)]
  rw [h9]
  norm_num

/-- Concrete 4D sub-box inside $[-3, 3]^4$ that escapes the trapping cube for $(b, c) = (1, 0)$ in
two interval iterations. -/
noncomputable def sampleEscapingBox : HenonBox where
  fst := ⟨⟨7 / 4, 2, by norm_num⟩, ⟨0, 1 / 4, by norm_num⟩⟩
  snd := ⟨⟨0, 1 / 2, by norm_num⟩, ⟨0, 1 / 4, by norm_num⟩⟩

/-- `Dynamics.sampleEscapingBox` is nonempty, containing the point $(7 / 4, 0)$. -/
theorem sampleEscapingBox_nonempty : sampleEscapingBox.toSet.Nonempty := by
  refine ⟨(((7 / 4 : ℝ) : ℂ), (0 : ℂ)), ?_⟩
  rw [HenonBox.mem_toSet_iff, HenonBox.mem_iff, ComplexBox.mem_iff, ComplexBox.mem_iff,
    RealInterval.mem_iff, RealInterval.mem_iff, RealInterval.mem_iff, RealInterval.mem_iff]
  simp only [sampleEscapingBox, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
    Complex.zero_im]
  norm_num

/-- `Dynamics.sampleEscapingBox` lies inside the trapping cube `trapCube 3`. -/
theorem sampleEscapingBox_subset_trapCube :
    sampleEscapingBox.toSet ⊆ (trapCube 3 (by norm_num)).toSet := by
  intro p hp
  rw [HenonBox.mem_toSet_iff, mem_trapCube_iff]
  rw [HenonBox.mem_toSet_iff, HenonBox.mem_iff, ComplexBox.mem_iff, ComplexBox.mem_iff,
    RealInterval.mem_iff, RealInterval.mem_iff, RealInterval.mem_iff, RealInterval.mem_iff] at hp
  simp only [sampleEscapingBox] at hp
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- After two steps of `Dynamics.henonBoxStep` at $(b, c) = (1, 0)$, `Dynamics.sampleEscapingBox`
satisfies `Dynamics.boxDisjointTrapCube` at radius $\beta = 3$. -/
theorem boxDisjointTrapCube_iterate_two_sampleEscapingBox :
    boxDisjointTrapCube
      ((henonBoxStep (ComplexBox.point (1 : ℂ)) (ComplexBox.point (0 : ℂ)))^[2]
        sampleEscapingBox)
      (henonTrapRadius 1 0) := by
  rw [henonTrapRadius_one_zero]
  left; left; right
  rw [Function.iterate_succ_apply', Function.iterate_one]
  dsimp only [henonBoxStep, ComplexBox.sub, ComplexBox.add, ComplexBox.mul, ComplexBox.sq,
    ComplexBox.point, RealInterval.sub, RealInterval.add, RealInterval.mul, RealInterval.sq,
    RealInterval.point, sampleEscapingBox]
  norm_num

/-- Every point of `Dynamics.sampleEscapingBox` lies outside $K(H_{1,0})$. -/
theorem sampleEscapingBox_notMem_henonFilledJuliaSet {p : ℂ × ℂ} (hp : p ∈ sampleEscapingBox) :
    p ∉ henonFilledJuliaSet 1 0 :=
  notMem_henonFilledJuliaSet_of_boxDisjointTrapCube one_ne_zero
    ((ComplexBox.mem_point_iff).mpr rfl) ((ComplexBox.mem_point_iff).mpr rfl) 2
    boxDisjointTrapCube_iterate_two_sampleEscapingBox hp

end IntervalArithmetic

end Dynamics
