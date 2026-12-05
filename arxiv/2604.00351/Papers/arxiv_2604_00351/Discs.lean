module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matvey Smirnov, "Any six points on the Riemann sphere can be split into three pairs by a triple
of disjoint discs", arXiv:2604.00351 (2026-04-01), https://arxiv.org/abs/2604.00351. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

/-!
# Möbius Discs and Quadratic Circline Regions on the Riemann Sphere

Foundational definitions and classifications of open and closed discs on `OnePoint ℂ` as Möbius
images of the unit disc, quadratic circline regions, and Euclidean balls / half-planes.

## Main declarations

- `Papers.arxiv_2604_00351.openUnitDisc`, `Papers.arxiv_2604_00351.closedUnitDisc`
- `Papers.arxiv_2604_00351.IsClosedDisc`, `Papers.arxiv_2604_00351.IsOpenDisc`
- `Papers.arxiv_2604_00351.quadClosedDisc`, `Papers.arxiv_2604_00351.quadOpenDisc`
- `Papers.arxiv_2604_00351.isClosedDisc_iff_exists_quadClosedDisc`
- `Papers.arxiv_2604_00351.isOpenDisc_iff_exists_quadOpenDisc`
- `Papers.arxiv_2604_00351.isClosedDisc_iff_cases`

## Source correspondence

Formalizes Section 1 disc definitions and Euclidean/circline classifications (lines 98–104) from
`Kukumber_4.tex` (`arXiv:2604.00351`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_00351

noncomputable section

open Complex Metric OnePoint Set
open scoped ComplexConjugate Function MatrixGroups

/-! ### Unit Discs and Möbius Discs on `OnePoint ℂ` -/

/-- The open unit disc `D` embedded into the Riemann sphere `OnePoint ℂ`. -/
def openUnitDisc : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' Metric.ball (0 : ℂ) 1

theorem openUnitDisc_def : openUnitDisc = ((↑) : ℂ → OnePoint ℂ) '' Metric.ball (0 : ℂ) 1 := (rfl)

/-- The closed unit disc `D̄` embedded into the Riemann sphere `OnePoint ℂ`. -/
def closedUnitDisc : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) 1

theorem closedUnitDisc_def :
    closedUnitDisc = ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) 1 := (rfl)

@[simp] theorem mem_openUnitDisc_coe {z : ℂ} : (z : OnePoint ℂ) ∈ openUnitDisc ↔ ‖z‖ < 1 := by
  simp [openUnitDisc_def]

@[simp] theorem mem_closedUnitDisc_coe {z : ℂ} : (z : OnePoint ℂ) ∈ closedUnitDisc ↔ ‖z‖ ≤ 1 := by
  simp [closedUnitDisc_def]

@[simp] theorem infty_notMem_openUnitDisc : (∞ : OnePoint ℂ) ∉ openUnitDisc := by
  simp [openUnitDisc_def]

@[simp] theorem infty_notMem_closedUnitDisc : (∞ : OnePoint ℂ) ∉ closedUnitDisc := by
  simp [closedUnitDisc_def]

/-- The open unit disc is contained in the closed unit disc on `OnePoint ℂ`. -/
theorem openUnitDisc_subset_closedUnitDisc : openUnitDisc ⊆ closedUnitDisc := by
  intro x hx; induction x using OnePoint.rec with
  | infty => exact (infty_notMem_openUnitDisc hx).elim
  | coe z => exact mem_closedUnitDisc_coe.mpr (mem_openUnitDisc_coe.mp hx).le

/-- A closed disc on the Riemann sphere `OnePoint ℂ` is the image of `closedUnitDisc` under a
Möbius transformation. -/
def IsClosedDisc (D : Set (OnePoint ℂ)) : Prop :=
  ∃ g : GL (Fin 2) ℂ, D = (fun x ↦ g • x) '' closedUnitDisc

theorem isClosedDisc_def (D : Set (OnePoint ℂ)) :
    IsClosedDisc D ↔ ∃ g : GL (Fin 2) ℂ, D = (fun x ↦ g • x) '' closedUnitDisc := Iff.rfl

/-- An open disc on the Riemann sphere `OnePoint ℂ` is the image of `openUnitDisc` under a
Möbius transformation. -/
def IsOpenDisc (D : Set (OnePoint ℂ)) : Prop :=
  ∃ g : GL (Fin 2) ℂ, D = (fun x ↦ g • x) '' openUnitDisc

theorem isOpenDisc_def (D : Set (OnePoint ℂ)) :
    IsOpenDisc D ↔ ∃ g : GL (Fin 2) ℂ, D = (fun x ↦ g • x) '' openUnitDisc := Iff.rfl

/-- The closed unit disc is a closed disc on `OnePoint ℂ`. -/
theorem isClosedDisc_closedUnitDisc : IsClosedDisc closedUnitDisc := ⟨1, by simp⟩

/-- The open unit disc is an open disc on `OnePoint ℂ`. -/
theorem isOpenDisc_openUnitDisc : IsOpenDisc openUnitDisc := ⟨1, by simp⟩

/-- Closed discs on `OnePoint ℂ` are invariant under Möbius transformations. -/
theorem IsClosedDisc.smul {D : Set (OnePoint ℂ)} (hD : IsClosedDisc D) (g : GL (Fin 2) ℂ) :
    IsClosedDisc ((fun x ↦ g • x) '' D) := by
  rcases hD with ⟨h, rfl⟩; exact ⟨g * h, by ext x; simp [Set.mem_image, mul_smul]⟩

/-- Open discs on `OnePoint ℂ` are invariant under Möbius transformations. -/
theorem IsOpenDisc.smul {D : Set (OnePoint ℂ)} (hD : IsOpenDisc D) (g : GL (Fin 2) ℂ) :
    IsOpenDisc ((fun x ↦ g • x) '' D) := by
  rcases hD with ⟨h, rfl⟩; exact ⟨g * h, by ext x; simp [Set.mem_image, mul_smul]⟩

private theorem image_smul_eq_iff {g : GL (Fin 2) ℂ} {S T : Set (OnePoint ℂ)} :
    T = (fun x ↦ g • x) '' S ↔ ∀ y : OnePoint ℂ, y ∈ S ↔ g • y ∈ T := by
  constructor
  · intro h y; rw [h]
    exact ⟨fun hy ↦ ⟨y, hy, rfl⟩, fun ⟨w, hw, hwy⟩ ↦ (MulAction.injective g hwy) ▸ hw⟩
  · intro h; ext x
    refine ⟨fun hx ↦ ⟨g⁻¹ • x, (h (g⁻¹ • x)).mpr (by simpa [smul_inv_smul] using hx),
      smul_inv_smul g x⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (h y).mp hy⟩

private def glOf (a b c d : ℂ) (h : Matrix.det !![a, b; c, d] ≠ 0) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] h

private theorem glOf_smul_infty {a b c d : ℂ} (h : Matrix.det !![a, b; c, d] ≠ 0) :
    glOf a b c d h • (∞ : OnePoint ℂ) = if c = 0 then ∞ else ((a / c : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_infty_eq_ite]; rfl

private theorem glOf_smul_coe {a b c d : ℂ} (h : Matrix.det !![a, b; c, d] ≠ 0) (w : ℂ) :
    glOf a b c d h • (w : OnePoint ℂ) =
      if c * w + d = 0 then ∞ else (((a * w + b) / (c * w + d) : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]; rfl

/-- Every closed metric ball of positive radius in `ℂ`, embedded into `OnePoint ℂ`, is a closed
disc. -/
theorem isClosedDisc_closedBall_coe {c : ℂ} {r : ℝ} (hr : 0 < r) :
    IsClosedDisc (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall c r) := by
  refine ⟨glOf r c 0 1 (by simp [Matrix.det_fin_two, hr.ne']), image_smul_eq_iff.mpr fun y ↦ ?_⟩
  induction y using OnePoint.rec with
  | infty => simp [glOf_smul_infty]
  | coe w =>
    rw [glOf_smul_coe, zero_mul, zero_add, ite_eq_right one_ne_zero, div_one,
      mem_closedUnitDisc_coe]
    simp only [Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right, Metric.mem_closedBall,
      dist_eq_norm, add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (mul_le_iff_le_one_right hr).symm

/-- Every open metric ball of positive radius in `ℂ`, embedded into `OnePoint ℂ`, is an open
disc. -/
theorem isOpenDisc_ball_coe {c : ℂ} {r : ℝ} (hr : 0 < r) :
    IsOpenDisc (((↑) : ℂ → OnePoint ℂ) '' Metric.ball c r) := by
  refine ⟨glOf r c 0 1 (by simp [Matrix.det_fin_two, hr.ne']), image_smul_eq_iff.mpr fun y ↦ ?_⟩
  induction y using OnePoint.rec with
  | infty => simp [glOf_smul_infty]
  | coe w =>
    rw [glOf_smul_coe, zero_mul, zero_add, ite_eq_right one_ne_zero, div_one, mem_openUnitDisc_coe]
    simp only [Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right, Metric.mem_ball,
      dist_eq_norm, add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (mul_lt_iff_lt_one_right hr).symm

/-- The complement in `OnePoint ℂ` of an open metric ball of positive radius in `ℂ` is a closed
disc. -/
theorem isClosedDisc_compl_ball_coe {c : ℂ} {r : ℝ} (hr : 0 < r) :
    IsClosedDisc ((((↑) : ℂ → OnePoint ℂ) '' Metric.ball c r)ᶜ) := by
  refine ⟨glOf c r 1 0 (by simp [Matrix.det_fin_two, hr.ne']), image_smul_eq_iff.mpr fun y ↦ ?_⟩
  induction y using OnePoint.rec with
  | infty => simp [glOf_smul_infty, hr]
  | coe w =>
    rw [glOf_smul_coe, one_mul, add_zero, mem_closedUnitDisc_coe]
    by_cases hw : w = 0
    · simp [hw]
    · simp only [hw, ↓reduceIte, Set.mem_compl_iff, Set.mem_image, OnePoint.coe_eq_coe,
        exists_eq_right, Metric.mem_ball, dist_eq_norm, not_lt]
      rw [show (c * w + (r : ℂ)) / w - c = (r : ℂ) / w by field_simp; ring,
        norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
        le_div_iff₀ (norm_pos_iff.mpr hw), mul_le_iff_le_one_right hr]

private theorem isOpenDisc_compl_closedBall_coe {c : ℂ} {r : ℝ} (hr : 0 < r) :
    IsOpenDisc ((((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall c r)ᶜ) := by
  refine ⟨glOf c r 1 0 (by simp [Matrix.det_fin_two, hr.ne']), image_smul_eq_iff.mpr fun y ↦ ?_⟩
  induction y using OnePoint.rec with
  | infty => simp [glOf_smul_infty, hr.le]
  | coe w =>
    rw [glOf_smul_coe, one_mul, add_zero, mem_openUnitDisc_coe]
    by_cases hw : w = 0
    · simp [hw]
    · simp only [hw, ↓reduceIte, Set.mem_compl_iff, Set.mem_image, OnePoint.coe_eq_coe,
        exists_eq_right, Metric.mem_closedBall, dist_eq_norm, not_le]
      rw [show (c * w + (r : ℂ)) / w - c = (r : ℂ) / w by field_simp; ring,
        norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
        lt_div_iff₀ (norm_pos_iff.mpr hw), mul_lt_iff_lt_one_right hr]

private theorem strongDual_complex_ne_zero (f : StrongDual ℝ ℂ) (hf : f ≠ 0) :
    ∃ b : ℂ, b ≠ 0 ∧ ∀ z : ℂ, f z = (b * z).re := by
  let b : ℂ := ⟨f 1, -f Complex.I⟩
  have hb_eq : ∀ z : ℂ, f z = (b * z).re := fun z ↦ by
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hz, map_add, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul]
    simp [b, Complex.mul_re]; ring
  exact ⟨b, fun hb0 ↦ hf (by ext z; simp [hb_eq, hb0]), hb_eq⟩

private theorem cayley_det_ne_zero {b : ℂ} (hb : b ≠ 0) (u : ℝ) :
    Matrix.det !![(1 - (u : ℂ)), (1 + (u : ℂ)); -b, b] ≠ 0 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    Matrix.cons_val_one]
  rw [show (1 - (u : ℂ)) * b - (1 + (u : ℂ)) * -b = 2 * b by ring]
  exact mul_ne_zero (by norm_num) hb

private theorem cayley_re_identity {b w : ℂ} (hb : b ≠ 0) (hw : w ≠ 1) (u : ℝ) :
    (b * (((1 - (u : ℂ)) * w + (1 + (u : ℂ))) / (-b * w + b))).re - u =
      (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  have hmul : b * (((1 - (u : ℂ)) * w + (1 + (u : ℂ))) / (-b * w + b)) - (u : ℂ) =
      (1 + w) / (1 - w) := by
    rw [show -b * w + b = b * (1 - w) by ring]; field_simp [hb, h1w]; ring
  have hre : ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
    rw [Complex.div_re, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im,
      Complex.one_im, zero_add, Complex.sub_im, zero_sub, Complex.normSq_apply]; ring
  calc (b * (((1 - (u : ℂ)) * w + (1 + (u : ℂ))) / (-b * w + b))).re - u
      = (b * (((1 - (u : ℂ)) * w + (1 + (u : ℂ))) / (-b * w + b)) - (u : ℂ)).re := by simp
    _ = ((1 + w) / (1 - w)).re := by rw [hmul]
    _ = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := hre

private theorem cayley_infty_eval {f : StrongDual ℝ ℂ} {b : ℂ} (hb : b ≠ 0)
    (hb_eq : ∀ z : ℂ, f z = (b * z).re) (u : ℝ) :
    f ((1 - (u : ℂ)) / (-b)) = u - 1 := by
  rw [hb_eq, show b * ((1 - (u : ℂ)) / (-b)) = ((u - 1 : ℝ) : ℂ) by field_simp; push_cast; ring]
  simp

private theorem cayley_den_eq_zero_iff {b : ℂ} (hb : b ≠ 0) (w : ℂ) :
    -b * w + b = 0 ↔ w = 1 := by
  rw [show -b * w + b = b * (1 - w) by ring, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℂ))]
  simp [hb]

/-- Every closed half-plane in `ℂ`, adjoined with `∞` in `OnePoint ℂ`, is a closed disc. -/
theorem isClosedDisc_halfPlane {f : StrongDual ℝ ℂ} (hf : f ≠ 0) (u : ℝ) :
    IsClosedDisc {x : OnePoint ℂ | x = ∞ ∨ ∃ z : ℂ, x = z ∧ u ≤ f z} := by
  obtain ⟨b, hb, hb_eq⟩ := strongDual_complex_ne_zero f hf
  refine ⟨glOf (1 - u) (1 + u) (-b) b (cayley_det_ne_zero hb u), image_smul_eq_iff.mpr fun y ↦ ?_⟩
  induction y using OnePoint.rec with
  | infty =>
    rw [glOf_smul_infty, ite_eq_right (neg_ne_zero.mpr hb)]
    simp [cayley_infty_eval hb hb_eq u]
  | coe w =>
    rw [glOf_smul_coe, mem_closedUnitDisc_coe]
    simp only [cayley_den_eq_zero_iff hb w]
    by_cases hw : w = 1
    · simp [hw]
    · have h1w0 : 0 < ‖1 - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hw)))
      simp only [hw, ↓reduceIte, Set.mem_ofPred_eq, OnePoint.coe_ne_infty, OnePoint.coe_eq_coe,
        exists_eq_left', false_or, hb_eq]
      conv_rhs => rw [← sub_nonneg, cayley_re_identity hb hw u, div_nonneg_iff]
      refine ⟨fun h ↦ Or.inl ⟨by nlinarith [norm_nonneg w], h1w0.le⟩, ?_⟩
      rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact (sq_le_one_iff₀ (norm_nonneg w)).mp (by linarith)
      · linarith

private theorem isOpenDisc_openHalfPlane {f : StrongDual ℝ ℂ} (hf : f ≠ 0) (u : ℝ) :
    IsOpenDisc (((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | u < f z}) := by
  obtain ⟨b, hb, hb_eq⟩ := strongDual_complex_ne_zero f hf
  refine ⟨glOf (1 - u) (1 + u) (-b) b (cayley_det_ne_zero hb u), image_smul_eq_iff.mpr fun y ↦ ?_⟩
  induction y using OnePoint.rec with
  | infty =>
    rw [glOf_smul_infty, ite_eq_right (neg_ne_zero.mpr hb)]
    simp [cayley_infty_eval hb hb_eq u]
  | coe w =>
    rw [glOf_smul_coe, mem_openUnitDisc_coe]
    simp only [cayley_den_eq_zero_iff hb w]
    by_cases hw : w = 1
    · simp [hw]
    · have h1w0 : 0 < ‖1 - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hw)))
      simp only [hw, ↓reduceIte, Set.mem_image, Set.mem_ofPred_eq, OnePoint.coe_eq_coe,
        exists_eq_right, hb_eq]
      conv_rhs => rw [← sub_pos, cayley_re_identity hb hw u, div_pos_iff]
      refine ⟨fun h ↦ Or.inl ⟨by nlinarith [norm_nonneg w], h1w0⟩, ?_⟩
      rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact (sq_lt_one_iff₀ (norm_nonneg w)).mp (by linarith)
      · linarith

/-! ### Quadratic Circline Representation and Classifications -/

/-- Closed circline region `quadClosedDisc A B C` on `OnePoint ℂ`: contains `∞` iff `A ≤ 0` and
contains `(z : OnePoint ℂ)` iff `A * ‖z‖ ^ 2 + 2 * (B * z).re + C ≤ 0`. -/
def quadClosedDisc (A : ℝ) (B : ℂ) (C : ℝ) : Set (OnePoint ℂ) :=
  {x : OnePoint ℂ | x.elim (A ≤ 0) fun z ↦ A * ‖z‖ ^ 2 + 2 * (B * z).re + C ≤ 0}

theorem quadClosedDisc_def (A : ℝ) (B : ℂ) (C : ℝ) :
    quadClosedDisc A B C =
      {x : OnePoint ℂ | x.elim (A ≤ 0) fun z ↦ A * ‖z‖ ^ 2 + 2 * (B * z).re + C ≤ 0} := (rfl)

@[simp] theorem infty_mem_quadClosedDisc (A : ℝ) (B : ℂ) (C : ℝ) :
    (∞ : OnePoint ℂ) ∈ quadClosedDisc A B C ↔ A ≤ 0 := Iff.rfl

@[simp] theorem mem_quadClosedDisc_coe (A : ℝ) (B : ℂ) (C : ℝ) (z : ℂ) :
    (z : OnePoint ℂ) ∈ quadClosedDisc A B C ↔ A * ‖z‖ ^ 2 + 2 * (B * z).re + C ≤ 0 := Iff.rfl

/-- Open circline region `quadOpenDisc A B C` on `OnePoint ℂ`: contains `∞` iff `A < 0` and
contains `(z : OnePoint ℂ)` iff `A * ‖z‖ ^ 2 + 2 * (B * z).re + C < 0`. -/
def quadOpenDisc (A : ℝ) (B : ℂ) (C : ℝ) : Set (OnePoint ℂ) :=
  {x : OnePoint ℂ | x.elim (A < 0) fun z ↦ A * ‖z‖ ^ 2 + 2 * (B * z).re + C < 0}

theorem quadOpenDisc_def (A : ℝ) (B : ℂ) (C : ℝ) :
    quadOpenDisc A B C =
      {x : OnePoint ℂ | x.elim (A < 0) fun z ↦ A * ‖z‖ ^ 2 + 2 * (B * z).re + C < 0} := (rfl)

@[simp] theorem infty_mem_quadOpenDisc (A : ℝ) (B : ℂ) (C : ℝ) :
    (∞ : OnePoint ℂ) ∈ quadOpenDisc A B C ↔ A < 0 := Iff.rfl

@[simp] theorem mem_quadOpenDisc_coe (A : ℝ) (B : ℂ) (C : ℝ) (z : ℂ) :
    (z : OnePoint ℂ) ∈ quadOpenDisc A B C ↔ A * ‖z‖ ^ 2 + 2 * (B * z).re + C < 0 := Iff.rfl

private theorem norm_sq_sub_norm_sq_quad (a b c d z : ℂ) :
    ‖a * z + b‖ ^ 2 - ‖c * z + d‖ ^ 2 =
      (‖a‖ ^ 2 - ‖c‖ ^ 2) * ‖z‖ ^ 2 + 2 * ((a * conj b - c * conj d) * z).re +
        (‖b‖ ^ 2 - ‖d‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]; ring

private theorem quad_discrim_det (a b c d : ℂ) :
    ‖a * conj b - c * conj d‖ ^ 2 - (‖a‖ ^ 2 - ‖c‖ ^ 2) * (‖b‖ ^ 2 - ‖d‖ ^ 2) =
      ‖a * d - b * c‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

private theorem gl_pole_pos {a b c d z : ℂ} (hdet : a * d - b * c ≠ 0) (hcz : c * z + d = 0) :
    0 < ‖a * z + b‖ ^ 2 := by
  have haz : a * z + b ≠ 0 := fun h0 ↦ hdet (by linear_combination a * hcz - c * h0)
  exact sq_pos_of_pos (norm_pos_iff.mpr haz)

private theorem gl_infty_pole_pos {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) (hc : c = 0) :
    0 < ‖a‖ ^ 2 := by
  have ha : a ≠ 0 := fun ha0 ↦ hdet (by simp [ha0, hc])
  exact sq_pos_of_pos (norm_pos_iff.mpr ha)

private theorem smul_unitDisc_quad (g : GL (Fin 2) ℂ) :
    let h := g⁻¹
    let a := (h : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    let b := (h : Matrix (Fin 2) (Fin 2) ℂ) 0 1
    let c := (h : Matrix (Fin 2) (Fin 2) ℂ) 1 0
    let d := (h : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    let A : ℝ := ‖a‖ ^ 2 - ‖c‖ ^ 2
    let B : ℂ := a * conj b - c * conj d
    let C : ℝ := ‖b‖ ^ 2 - ‖d‖ ^ 2
    A * C < ‖B‖ ^ 2 ∧
      (fun x ↦ g • x) '' closedUnitDisc = quadClosedDisc A B C ∧
      (fun x ↦ g • x) '' openUnitDisc = quadOpenDisc A B C := by
  intro h a b c d A B C
  have hdet : a * d - b * c ≠ 0 := by have h0 := h.det_ne_zero; rwa [Matrix.det_fin_two] at h0
  have hdisc : A * C < ‖B‖ ^ 2 := by
    have hpos : 0 < ‖a * d - b * c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdet)
    linarith [quad_discrim_det a b c d]
  have himg (S : Set (OnePoint ℂ)) (x : OnePoint ℂ) :
      x ∈ (fun y ↦ g • y) '' S ↔ h • x ∈ S :=
    ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, inv_smul_smul], fun hx ↦ ⟨h • x, hx, smul_inv_smul g x⟩⟩
  refine ⟨hdisc, ?_, ?_⟩
  · ext x; rw [himg closedUnitDisc x]; induction x using OnePoint.rec with
    | infty =>
      rw [infty_mem_quadClosedDisc, OnePoint.smul_infty_eq_ite]; split_ifs with hc
      · simp only [infty_notMem_closedUnitDisc, false_iff, not_le]
        change 0 < ‖a‖ ^ 2 - ‖c‖ ^ 2
        rw [show c = 0 from hc, norm_zero, zero_pow two_ne_zero, sub_zero]
        exact gl_infty_pole_pos hdet hc
      · rw [mem_closedUnitDisc_coe, norm_div, div_le_one (norm_pos_iff.mpr hc),
          ← sq_le_sq₀ (norm_nonneg a) (norm_nonneg c)]; exact sub_nonpos.symm
    | coe z =>
      rw [mem_quadClosedDisc_coe, OnePoint.smul_some_eq_ite, ← norm_sq_sub_norm_sq_quad]
      split_ifs with hcz
      · simp only [infty_notMem_closedUnitDisc, false_iff, not_le]
        rw [show c * z + d = 0 from hcz, norm_zero, zero_pow two_ne_zero, sub_zero]
        exact gl_pole_pos hdet hcz
      · rw [mem_closedUnitDisc_coe, norm_div, div_le_one (norm_pos_iff.mpr hcz),
          ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]; exact sub_nonpos.symm
  · ext x; rw [himg openUnitDisc x]; induction x using OnePoint.rec with
    | infty =>
      rw [infty_mem_quadOpenDisc, OnePoint.smul_infty_eq_ite]; split_ifs with hc
      · simp only [infty_notMem_openUnitDisc, false_iff, not_lt]
        change 0 ≤ ‖a‖ ^ 2 - ‖c‖ ^ 2
        rw [show c = 0 from hc, norm_zero, zero_pow two_ne_zero, sub_zero]
        exact (gl_infty_pole_pos hdet hc).le
      · rw [mem_openUnitDisc_coe, norm_div, div_lt_one (norm_pos_iff.mpr hc),
          ← sq_lt_sq₀ (norm_nonneg a) (norm_nonneg c)]; exact sub_neg.symm
    | coe z =>
      rw [mem_quadOpenDisc_coe, OnePoint.smul_some_eq_ite, ← norm_sq_sub_norm_sq_quad]
      split_ifs with hcz
      · simp only [infty_notMem_openUnitDisc, false_iff, not_lt]
        rw [show c * z + d = 0 from hcz, norm_zero, zero_pow two_ne_zero, sub_zero]
        exact (gl_pole_pos hdet hcz).le
      · rw [mem_openUnitDisc_coe, norm_div, div_lt_one (norm_pos_iff.mpr hcz),
          ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]; exact sub_neg.symm

private theorem norm_sub_quad_identity {A : ℝ} (hA : A ≠ 0) (B : ℂ) (C : ℝ) (z : ℂ) :
    A * ‖z‖ ^ 2 + 2 * (B * z).re + C =
      A * (‖z - -(conj B / (A : ℂ))‖ ^ 2 - (‖B‖ ^ 2 - A * C) / A ^ 2) := by
  have h1 : ‖z - -(conj B / (A : ℂ))‖ ^ 2 = ‖z‖ ^ 2 + 2 * (B * z).re / A + ‖B‖ ^ 2 / A ^ 2 := by
    rw [sub_neg_eq_add]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.conj_re, Complex.conj_im,
      Complex.mul_re]
    field_simp; ring
  rw [h1]; field_simp; ring

private theorem quad_ball_params {A : ℝ} (hA : A ≠ 0) (B : ℂ) {C : ℝ} (hABC : A * C < ‖B‖ ^ 2) :
    0 < √((‖B‖ ^ 2 - A * C) / A ^ 2) ∧
      √((‖B‖ ^ 2 - A * C) / A ^ 2) ^ 2 = (‖B‖ ^ 2 - A * C) / A ^ 2 :=
  ⟨Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hABC) (sq_pos_of_ne_zero hA)),
    Real.sq_sqrt (div_nonneg (sub_pos.mpr hABC).le (sq_nonneg A))⟩

private def strongDualNegTwoMul (B : ℂ) : StrongDual ℝ ℂ where
  toFun z := (((-2 : ℝ) : ℂ) * B * z).re
  map_add' z w := by simp [mul_add]
  map_smul' r z := by
    simp only [RingHom.id_apply, Complex.real_smul, smul_eq_mul]
    rw [show ((-2 : ℝ) : ℂ) * B * ((r : ℂ) * z) = (r : ℂ) * (((-2 : ℝ) : ℂ) * B * z) by ring,
      Complex.re_ofReal_mul]
  cont := by fun_prop

private theorem strongDualNegTwoMul_apply (B z : ℂ) :
    strongDualNegTwoMul B z = -2 * (B * z).re := by
  simp only [strongDualNegTwoMul, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  rw [mul_assoc, Complex.re_ofReal_mul]

private theorem strongDualNegTwoMul_ne_zero {B : ℂ} (hB : B ≠ 0) : strongDualNegTwoMul B ≠ 0 := by
  intro h0
  have hv := congrArg (· (conj B)) h0
  rw [strongDualNegTwoMul_apply, zero_apply, mul_comm B (conj B), Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re] at hv
  linarith [sq_pos_of_pos (norm_pos_iff.mpr hB)]

private theorem quad_ball_neg_iff {A : ℝ} (hA : A < 0) (B : ℂ) {C : ℝ} (hABC : A * C < ‖B‖ ^ 2)
    (z : ℂ) :
    let c := -(conj B / (A : ℂ)); let r := √((‖B‖ ^ 2 - A * C) / A ^ 2)
    (A * ‖z‖ ^ 2 + 2 * (B * z).re + C ≤ 0 ↔ r ≤ ‖z - c‖) ∧
      (A * ‖z‖ ^ 2 + 2 * (B * z).re + C < 0 ↔ r < ‖z - c‖) := by
  intro c r
  obtain ⟨hr, hr2⟩ := quad_ball_params hA.ne B hABC
  rw [norm_sub_quad_identity hA.ne B C z, ← hr2]
  constructor
  · have hm : A * (‖z - c‖ ^ 2 - r ^ 2) ≤ 0 ↔ r ^ 2 ≤ ‖z - c‖ ^ 2 :=
      ⟨fun h ↦ by linarith [nonneg_of_mul_nonpos_right h hA],
       fun h ↦ mul_nonpos_of_nonpos_of_nonneg hA.le (sub_nonneg.mpr h)⟩
    rw [hm, ← sq_le_sq₀ hr.le (norm_nonneg _)]
  · have hm : A * (‖z - c‖ ^ 2 - r ^ 2) < 0 ↔ r ^ 2 < ‖z - c‖ ^ 2 :=
      ⟨fun h ↦ by linarith [pos_of_mul_neg_right h hA.le],
       fun h ↦ mul_neg_of_neg_of_pos hA (sub_pos.mpr h)⟩
    rw [hm, ← sq_lt_sq₀ hr.le (norm_nonneg _)]

private theorem quad_ball_pos_iff {A : ℝ} (hA : 0 < A) (B : ℂ) {C : ℝ} (hABC : A * C < ‖B‖ ^ 2)
    (z : ℂ) :
    let c := -(conj B / (A : ℂ)); let r := √((‖B‖ ^ 2 - A * C) / A ^ 2)
    (A * ‖z‖ ^ 2 + 2 * (B * z).re + C ≤ 0 ↔ ‖z - c‖ ≤ r) ∧
      (A * ‖z‖ ^ 2 + 2 * (B * z).re + C < 0 ↔ ‖z - c‖ < r) := by
  intro c r
  obtain ⟨hr, hr2⟩ := quad_ball_params hA.ne' B hABC
  rw [norm_sub_quad_identity hA.ne' B C z, ← hr2]
  constructor
  · have hm : A * (‖z - c‖ ^ 2 - r ^ 2) ≤ 0 ↔ ‖z - c‖ ^ 2 ≤ r ^ 2 :=
      ⟨fun h ↦ by linarith [nonpos_of_mul_nonpos_right h hA],
       fun h ↦ mul_nonpos_of_nonneg_of_nonpos hA.le (sub_nonpos.mpr h)⟩
    rw [hm, ← sq_le_sq₀ (norm_nonneg _) hr.le]
  · have hm : A * (‖z - c‖ ^ 2 - r ^ 2) < 0 ↔ ‖z - c‖ ^ 2 < r ^ 2 :=
      ⟨fun h ↦ by linarith [neg_of_mul_neg_right h hA.le],
       fun h ↦ mul_neg_of_pos_of_neg hA (sub_neg.mpr h)⟩
    rw [hm, ← sq_lt_sq₀ (norm_nonneg _) hr.le]

private theorem quadClosedDisc_cases {A : ℝ} {B : ℂ} {C : ℝ} (hABC : A * C < ‖B‖ ^ 2) :
    (0 < A ∧ ∃ (c : ℂ) (r : ℝ), 0 < r ∧
        quadClosedDisc A B C = ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall c r) ∨
      (A < 0 ∧ ∃ (c : ℂ) (r : ℝ), 0 < r ∧
        quadClosedDisc A B C = (((↑) : ℂ → OnePoint ℂ) '' Metric.ball c r)ᶜ) ∨
      (A = 0 ∧ ∃ (f : StrongDual ℝ ℂ) (u : ℝ), f ≠ 0 ∧
        quadClosedDisc A B C = {x : OnePoint ℂ | x = ∞ ∨ ∃ z : ℂ, x = z ∧ u ≤ f z}) := by
  rcases lt_trichotomy A 0 with hAn | rfl | hAp
  · obtain ⟨hr, _⟩ := quad_ball_params hAn.ne B hABC
    refine Or.inr (Or.inl ⟨hAn, -(conj B / (A : ℂ)), √((‖B‖ ^ 2 - A * C) / A ^ 2), hr, ?_⟩)
    ext x; induction x using OnePoint.rec with
    | infty => simp [hAn.le]
    | coe z =>
      simpa [Set.mem_compl_iff, Set.mem_image, Metric.mem_ball, dist_eq_norm, not_lt] using
        (quad_ball_neg_iff hAn B hABC z).1
  · have hB : B ≠ 0 := by rintro rfl; simp at hABC
    refine Or.inr (Or.inr ⟨rfl, strongDualNegTwoMul B, C, strongDualNegTwoMul_ne_zero hB, ?_⟩)
    ext x; induction x using OnePoint.rec with
    | infty => simp
    | coe z =>
      simp only [mem_quadClosedDisc_coe, zero_mul, zero_add, Set.mem_ofPred_eq,
        OnePoint.coe_ne_infty, OnePoint.coe_eq_coe, exists_eq_left', false_or,
        strongDualNegTwoMul_apply]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · obtain ⟨hr, _⟩ := quad_ball_params hAp.ne' B hABC
    refine Or.inl ⟨hAp, -(conj B / (A : ℂ)), √((‖B‖ ^ 2 - A * C) / A ^ 2), hr, ?_⟩
    ext x; induction x using OnePoint.rec with
    | infty => simp [hAp.not_ge]
    | coe z =>
      simpa [Set.mem_image, Metric.mem_closedBall, dist_eq_norm] using
        (quad_ball_pos_iff hAp B hABC z).1

private theorem quadOpenDisc_isOpenDisc {A : ℝ} {B : ℂ} {C : ℝ} (hABC : A * C < ‖B‖ ^ 2) :
    IsOpenDisc (quadOpenDisc A B C) := by
  rcases lt_trichotomy A 0 with hAn | rfl | hAp
  · obtain ⟨hr, _⟩ := quad_ball_params hAn.ne B hABC
    have hEq : quadOpenDisc A B C =
        (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (-(conj B / (A : ℂ)))
          √((‖B‖ ^ 2 - A * C) / A ^ 2))ᶜ := by
      ext x; induction x using OnePoint.rec with
      | infty => simp [hAn]
      | coe z =>
        simpa [Set.mem_compl_iff, Set.mem_image, Metric.mem_closedBall, dist_eq_norm, not_le] using
          (quad_ball_neg_iff hAn B hABC z).2
    exact hEq ▸ isOpenDisc_compl_closedBall_coe hr
  · have hB : B ≠ 0 := by rintro rfl; simp at hABC
    have hEq : quadOpenDisc 0 B C =
        ((↑) : ℂ → OnePoint ℂ) '' {z : ℂ | C < strongDualNegTwoMul B z} := by
      ext x; induction x using OnePoint.rec with
      | infty => simp
      | coe z =>
        simp only [mem_quadOpenDisc_coe, zero_mul, zero_add, Set.mem_image, Set.mem_ofPred_eq,
          OnePoint.coe_eq_coe, exists_eq_right, strongDualNegTwoMul_apply]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    exact hEq ▸ isOpenDisc_openHalfPlane (strongDualNegTwoMul_ne_zero hB) C
  · obtain ⟨hr, _⟩ := quad_ball_params hAp.ne' B hABC
    have hEq : quadOpenDisc A B C =
        ((↑) : ℂ → OnePoint ℂ) '' Metric.ball (-(conj B / (A : ℂ)))
          √((‖B‖ ^ 2 - A * C) / A ^ 2) := by
      ext x; induction x using OnePoint.rec with
      | infty => simp [hAp.not_gt]
      | coe z =>
        simpa [Set.mem_image, Metric.mem_ball, dist_eq_norm] using
          (quad_ball_pos_iff hAp B hABC z).2
    exact hEq ▸ isOpenDisc_ball_coe hr

/-- A set in `OnePoint ℂ` is a closed disc iff it is a quadratic circline region
`quadClosedDisc A B C` with `A * C < ‖B‖ ^ 2`. -/
theorem isClosedDisc_iff_exists_quadClosedDisc {D : Set (OnePoint ℂ)} :
    IsClosedDisc D ↔
      ∃ (A : ℝ) (B : ℂ) (C : ℝ), A * C < ‖B‖ ^ 2 ∧ D = quadClosedDisc A B C := by
  constructor
  · rintro ⟨g, rfl⟩; obtain ⟨hdisc, hcl, _⟩ := smul_unitDisc_quad g; exact ⟨_, _, _, hdisc, hcl⟩
  · rintro ⟨A, B, C, hABC, rfl⟩
    rcases quadClosedDisc_cases hABC with ⟨_, c, r, hr, hEq⟩ | ⟨_, c, r, hr, hEq⟩ |
        ⟨_, f, u, hf, hEq⟩
    · exact hEq ▸ isClosedDisc_closedBall_coe hr
    · exact hEq ▸ isClosedDisc_compl_ball_coe hr
    · exact hEq ▸ isClosedDisc_halfPlane hf u

/-- A set in `OnePoint ℂ` is an open disc iff it is a quadratic circline region
`quadOpenDisc A B C` with `A * C < ‖B‖ ^ 2`. -/
theorem isOpenDisc_iff_exists_quadOpenDisc {D : Set (OnePoint ℂ)} :
    IsOpenDisc D ↔
      ∃ (A : ℝ) (B : ℂ) (C : ℝ), A * C < ‖B‖ ^ 2 ∧ D = quadOpenDisc A B C := by
  constructor
  · rintro ⟨g, rfl⟩; obtain ⟨hdisc, _, hop⟩ := smul_unitDisc_quad g; exact ⟨_, _, _, hdisc, hop⟩
  · rintro ⟨A, B, C, hABC, rfl⟩; exact quadOpenDisc_isOpenDisc hABC

/-- Three-case classification of closed discs on `OnePoint ℂ`: closed metric balls in `ℂ`,
complements of open metric balls in `ℂ`, or closed half-planes adjoined with `∞`. -/
theorem isClosedDisc_iff_cases {D : Set (OnePoint ℂ)} :
    IsClosedDisc D ↔
      (∃ (c : ℂ) (r : ℝ), 0 < r ∧ D = ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall c r) ∨
      (∃ (c : ℂ) (r : ℝ), 0 < r ∧ D = (((↑) : ℂ → OnePoint ℂ) '' Metric.ball c r)ᶜ) ∨
      (∃ (f : StrongDual ℝ ℂ) (u : ℝ), f ≠ 0 ∧
        D = {x : OnePoint ℂ | x = ∞ ∨ ∃ z : ℂ, x = z ∧ u ≤ f z}) := by
  constructor
  · intro hD; obtain ⟨A, B, C, hABC, rfl⟩ := isClosedDisc_iff_exists_quadClosedDisc.mp hD
    rcases quadClosedDisc_cases hABC with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (⟨c, r, hr, rfl⟩ | ⟨c, r, hr, rfl⟩ | ⟨f, u, hf, rfl⟩)
    · exact isClosedDisc_closedBall_coe hr
    · exact isClosedDisc_compl_ball_coe hr
    · exact isClosedDisc_halfPlane hf u

end

end Papers.arxiv_2604_00351

end
