module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matvey Smirnov, "Any six points on the Riemann sphere can be split into three pairs by a triple
of disjoint discs", arXiv:2604.00351 (2026-04-01), https://arxiv.org/abs/2604.00351. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.Sphere.Cap
public import Papers.arxiv_2604_00351.Discs
public import TauCeti.Geometry.Manifold.Instances.OnePoint.RoundSphere

/-!
# Spherical Cap Correspondence, Open-Disc Thickening, and Conjugation Symmetry

Establishes the correspondence between closed/open discs on `OnePoint ℂ` and spherical caps /
chordal metric balls on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, compactness and openness,
open-disc thickening of pairwise disjoint closed discs, and conjugation invariance.

## Main declarations

- `Papers.arxiv_2604_00351.isClosedDisc_iff_exists_closedSphericalCap`
- `Papers.arxiv_2604_00351.isClosedDisc_iff_exists_closedBall_sphere`
- `Papers.arxiv_2604_00351.isOpenDisc_iff_exists_openSphericalCap`
- `Papers.arxiv_2604_00351.isOpenDisc_iff_exists_ball_sphere`
- `Papers.arxiv_2604_00351.IsClosedDisc.isCompact`, `Papers.arxiv_2604_00351.IsOpenDisc.isOpen`
- `Papers.arxiv_2604_00351.IsClosedDisc.nonempty`, `Papers.arxiv_2604_00351.IsOpenDisc.nonempty`
- `Papers.arxiv_2604_00351.exists_pairwise_disjoint_isOpenDisc_of_isClosedDisc`
- `Papers.arxiv_2604_00351.conjOnePoint`
- `Papers.arxiv_2604_00351.IsClosedDisc.image_conjOnePoint`

## Source correspondence

Formalizes the Section 1 equivalence between closed discs, open discs, and spherical metric balls
on `S²` (`\label{thMain}`, lines 108–122) and
complex conjugation symmetry on `OnePoint ℂ` from `Kukumber_4.tex`
(`arXiv:2604.00351`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_00351

noncomputable section

open Complex Metric OnePoint Set
open scoped ComplexConjugate Function RealInnerProductSpace

/-! ### Quadratic Scaling Helpers -/

private theorem quadClosedDisc_smul_pos {k : ℝ} (hk : 0 < k) (A : ℝ) (B : ℂ) (C : ℝ) :
    quadClosedDisc (k * A) (k • B) (k * C) = quadClosedDisc A B C := by
  ext x; induction x using OnePoint.rec with
  | infty =>
    simp only [infty_mem_quadClosedDisc]
    exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h hk, fun h ↦ mul_nonpos_of_nonneg_of_nonpos hk.le h⟩
  | coe z =>
    simp only [mem_quadClosedDisc_coe, Complex.real_smul]
    rw [show ((k : ℂ) * B * z).re = k * (B * z).re by rw [mul_assoc, Complex.re_ofReal_mul],
      show k * A * ‖z‖ ^ 2 + 2 * (k * (B * z).re) + k * C =
        k * (A * ‖z‖ ^ 2 + 2 * (B * z).re + C) by ring]
    exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h hk, fun h ↦ mul_nonpos_of_nonneg_of_nonpos hk.le h⟩

private theorem quadOpenDisc_smul_pos {k : ℝ} (hk : 0 < k) (A : ℝ) (B : ℂ) (C : ℝ) :
    quadOpenDisc (k * A) (k • B) (k * C) = quadOpenDisc A B C := by
  ext x; induction x using OnePoint.rec with
  | infty =>
    simp only [infty_mem_quadOpenDisc]
    exact ⟨fun h ↦ neg_of_mul_neg_right h hk.le, fun h ↦ mul_neg_of_pos_of_neg hk h⟩
  | coe z =>
    simp only [mem_quadOpenDisc_coe, Complex.real_smul]
    rw [show ((k : ℂ) * B * z).re = k * (B * z).re by rw [mul_assoc, Complex.re_ofReal_mul],
      show k * A * ‖z‖ ^ 2 + 2 * (k * (B * z).re) + k * C =
        k * (A * ‖z‖ ^ 2 + 2 * (B * z).re + C) by ring]
    exact ⟨fun h ↦ neg_of_mul_neg_right h hk.le, fun h ↦ mul_neg_of_pos_of_neg hk h⟩

/-! ### Spherical Cap and Metric-Ball Correspondence on `S²` -/

private theorem inner_homeomorphSphere_infty (u : EuclideanSpace ℝ (Fin 3)) :
    ⟪(OnePoint.homeomorphSphere (∞ : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3)), u⟫ = u 2 := by
  rw [OnePoint.coe_homeomorphSphere, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [OnePoint.sphereCoords_infty, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private theorem inner_homeomorphSphere_coe (u : EuclideanSpace ℝ (Fin 3)) (z : ℂ) :
    ⟪(OnePoint.homeomorphSphere (z : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3)), u⟫ =
      (1 + ‖z‖ ^ 2)⁻¹ * (2 * z.re * u 0 - 2 * z.im * u 1 + (‖z‖ ^ 2 - 1) * u 2) := by
  rw [OnePoint.coe_homeomorphSphere, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [OnePoint.sphereCoords_coe, RCLike.inner_apply, conj_trivial, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ← Complex.normSq_eq_norm_sq]; ring

private theorem norm_sq_sphere_three (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (u : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (u : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (u : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
  have h2 : ‖(u : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere u, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
  simpa [Real.norm_eq_abs, sq_abs] using h2

private theorem image_homeomorphSphere_quad (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (t : ℝ) :
    OnePoint.homeomorphSphere ''
        quadClosedDisc (t - (u : EuclideanSpace ℝ (Fin 3)) 2)
          ⟨-(u : EuclideanSpace ℝ (Fin 3)) 0, -(u : EuclideanSpace ℝ (Fin 3)) 1⟩
          (t + (u : EuclideanSpace ℝ (Fin 3)) 2) =
        Metric.closedSphericalCap (u : EuclideanSpace ℝ (Fin 3)) t ∧
      OnePoint.homeomorphSphere ''
        quadOpenDisc (t - (u : EuclideanSpace ℝ (Fin 3)) 2)
          ⟨-(u : EuclideanSpace ℝ (Fin 3)) 0, -(u : EuclideanSpace ℝ (Fin 3)) 1⟩
          (t + (u : EuclideanSpace ℝ (Fin 3)) 2) =
        Metric.openSphericalCap (u : EuclideanSpace ℝ (Fin 3)) t := by
  let A : ℝ := t - (u : EuclideanSpace ℝ (Fin 3)) 2
  let B : ℂ := ⟨-(u : EuclideanSpace ℝ (Fin 3)) 0, -(u : EuclideanSpace ℝ (Fin 3)) 1⟩
  let C : ℝ := t + (u : EuclideanSpace ℝ (Fin 3)) 2
  have hmul : ∀ z : ℂ, (1 + ‖z‖ ^ 2) *
      (t - ⟪(OnePoint.homeomorphSphere (z : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3)),
        (u : EuclideanSpace ℝ (Fin 3))⟫) = A * ‖z‖ ^ 2 + 2 * (B * z).re + C := fun z ↦ by
    rw [inner_homeomorphSphere_coe]
    have hB : (B * z).re = -(u : EuclideanSpace ℝ (Fin 3)) 0 * z.re +
        (u : EuclideanSpace ℝ (Fin 3)) 1 * z.im := by simp [B, Complex.mul_re]
    have hpos : (1 + ‖z‖ ^ 2 : ℝ) ≠ 0 := by positivity
    rw [hB]; dsimp [A, C]; field_simp; ring
  have hClosed (x : OnePoint ℂ) : x ∈ quadClosedDisc A B C ↔
      OnePoint.homeomorphSphere x ∈ Metric.closedSphericalCap (u : EuclideanSpace ℝ (Fin 3)) t := by
    rw [Metric.mem_closedSphericalCap]
    induction x using OnePoint.rec with
    | infty => rw [inner_homeomorphSphere_infty, infty_mem_quadClosedDisc]; exact sub_nonpos
    | coe z =>
      have hpos : 0 < 1 + ‖z‖ ^ 2 := by positivity
      rw [mem_quadClosedDisc_coe, ← hmul z]
      exact ⟨fun h ↦ sub_nonpos.mp (nonpos_of_mul_nonpos_right h hpos),
        fun h ↦ mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr h)⟩
  have hOpen (x : OnePoint ℂ) : x ∈ quadOpenDisc A B C ↔
      OnePoint.homeomorphSphere x ∈ Metric.openSphericalCap (u : EuclideanSpace ℝ (Fin 3)) t := by
    rw [Metric.mem_openSphericalCap]
    induction x using OnePoint.rec with
    | infty => rw [inner_homeomorphSphere_infty, infty_mem_quadOpenDisc]; exact sub_neg
    | coe z =>
      have hpos : 0 < 1 + ‖z‖ ^ 2 := by positivity
      rw [mem_quadOpenDisc_coe, ← hmul z]
      exact ⟨fun h ↦ sub_neg.mp (neg_of_mul_neg_right h hpos.le),
        fun h ↦ mul_neg_of_pos_of_neg hpos (sub_neg.mpr h)⟩
  refine ⟨?_, ?_⟩ <;>
  · ext y
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ?_, fun hy ↦ ⟨OnePoint.homeomorphSphere.symm y, ?_,
      OnePoint.homeomorphSphere.apply_symm_apply y⟩⟩
    · first | exact (hClosed x).mp hx | exact (hOpen x).mp hx
    · first | exact (hClosed _).mpr (by simpa using hy) | exact (hOpen _).mpr (by simpa using hy)

private theorem exists_sphericalCap_of_quad {A : ℝ} {B : ℂ} {C : ℝ} (hABC : A * C < ‖B‖ ^ 2) :
    ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∃ t ∈ Set.Ioo (-1 : ℝ) 1,
      OnePoint.homeomorphSphere '' quadClosedDisc A B C =
          Metric.closedSphericalCap (u : EuclideanSpace ℝ (Fin 3)) t ∧
        OnePoint.homeomorphSphere '' quadOpenDisc A B C =
          Metric.openSphericalCap (u : EuclideanSpace ℝ (Fin 3)) t := by
  let S : ℝ := ‖B‖ ^ 2 + (C - A) ^ 2 / 4
  have hS_eq : S = (‖B‖ ^ 2 - A * C) + (A + C) ^ 2 / 4 := by dsimp [S]; ring
  have hS : 0 < S := by rw [hS_eq]; linarith [sub_pos.mpr hABC, sq_nonneg ((A + C) / 2)]
  let k : ℝ := (√S)⁻¹
  have hk : 0 < k := inv_pos.mpr (Real.sqrt_pos.mpr hS)
  have hk2 : k ^ 2 = S⁻¹ := by dsimp [k]; rw [inv_pow, Real.sq_sqrt hS.le]
  let v : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![-(k * B.re), -(k * B.im), k * ((C - A) / 2)]
  have hv_norm : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg v) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.norm_eq_abs, sq_abs]
    have hB2 : B.re ^ 2 + B.im ^ 2 = ‖B‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    calc (-(k * B.re)) ^ 2 + (-(k * B.im)) ^ 2 + (k * ((C - A) / 2)) ^ 2
        = k ^ 2 * (B.re ^ 2 + B.im ^ 2 + (C - A) ^ 2 / 4) := by ring
      _ = k ^ 2 * S := by rw [hB2]
      _ = S⁻¹ * S := by rw [hk2]
      _ = 1 := inv_mul_cancel₀ hS.ne'
  let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨v, mem_sphere_zero_iff_norm.mpr hv_norm⟩
  let t : ℝ := k * ((A + C) / 2)
  have ht : t ∈ Set.Ioo (-1 : ℝ) 1 := by
    have ht2 : t ^ 2 < 1 := by
      have hnum : (A + C) ^ 2 / 4 < S := by rw [hS_eq]; linarith [sub_pos.mpr hABC]
      calc t ^ 2 = k ^ 2 * ((A + C) ^ 2 / 4) := by dsimp [t]; ring
        _ = ((A + C) ^ 2 / 4) / S := by rw [hk2, mul_comm, ← div_eq_mul_inv]
        _ < 1 := (div_lt_one hS).mpr hnum
    exact abs_lt_of_sq_lt_sq' (by simpa using ht2) zero_le_one
  refine ⟨u, t, ht, ?_⟩
  have hA : t - (u : EuclideanSpace ℝ (Fin 3)) 2 = k * A := by dsimp [t, u, v]; ring
  have hB : (⟨-(u : EuclideanSpace ℝ (Fin 3)) 0,
      -(u : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ) = k • B := by
    apply Complex.ext <;> simp [u, v, Complex.real_smul]
  have hC : t + (u : EuclideanSpace ℝ (Fin 3)) 2 = k * C := by dsimp [t, u, v]; ring
  have hq := image_homeomorphSphere_quad u t
  rwa [hA, hB, hC, quadClosedDisc_smul_pos hk, quadOpenDisc_smul_pos hk] at hq

private theorem sphere_quad_discrim {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    (t - (u : EuclideanSpace ℝ (Fin 3)) 2) * (t + (u : EuclideanSpace ℝ (Fin 3)) 2) <
      ‖(⟨-(u : EuclideanSpace ℝ (Fin 3)) 0, -(u : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ)‖ ^ 2 := by
  have hu := norm_sq_sphere_three u
  have ht2 : t ^ 2 < 1 := by
    have hpos : 0 < (t + 1) * (1 - t) := mul_pos (by linarith [ht.1]) (by linarith [ht.2])
    linarith
  have hB2 : ‖(⟨-(u : EuclideanSpace ℝ (Fin 3)) 0, -(u : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ)‖ ^ 2 =
      (u : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (u : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hB2]; nlinarith

/-- A set in `OnePoint ℂ` is a closed disc iff its image under `OnePoint.homeomorphSphere` is a
closed spherical cap with threshold in `(-1, 1)`. -/
theorem isClosedDisc_iff_exists_closedSphericalCap {D : Set (OnePoint ℂ)} :
    IsClosedDisc D ↔
      ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∃ t ∈ Set.Ioo (-1 : ℝ) 1,
        OnePoint.homeomorphSphere '' D =
          Metric.closedSphericalCap (u : EuclideanSpace ℝ (Fin 3)) t := by
  constructor
  · intro hD; obtain ⟨A, B, C, hABC, rfl⟩ := isClosedDisc_iff_exists_quadClosedDisc.mp hD
    obtain ⟨u, t, ht, hcl, _⟩ := exists_sphericalCap_of_quad hABC; exact ⟨u, t, ht, hcl⟩
  · rintro ⟨u, t, ht, hEq⟩
    have hD := OnePoint.homeomorphSphere.injective.image_injective
      (hEq.trans (image_homeomorphSphere_quad u t).1.symm)
    exact hD ▸ isClosedDisc_iff_exists_quadClosedDisc.mpr ⟨_, _, _, sphere_quad_discrim ht, rfl⟩

/-- A set in `OnePoint ℂ` is a closed disc iff its image under `OnePoint.homeomorphSphere` is a
closed chordal metric ball on `S²` with radius in `(0, 2)`. -/
theorem isClosedDisc_iff_exists_closedBall_sphere {D : Set (OnePoint ℂ)} :
    IsClosedDisc D ↔
      ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∃ r ∈ Set.Ioo (0 : ℝ) 2,
        OnePoint.homeomorphSphere '' D = Metric.closedBall u r := by
  rw [isClosedDisc_iff_exists_closedSphericalCap]; constructor
  · rintro ⟨u, t, ht, hEq⟩
    refine ⟨u, √(2 * (1 - t)), ⟨Real.sqrt_pos.mpr (by linarith [ht.2]),
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith [ht.1])⟩, ?_⟩
    rw [hEq, Metric.closedSphericalCap_eq_closedBall u ht.2.le]
  · rintro ⟨u, r, hr, hEq⟩
    refine ⟨u, 1 - r ^ 2 / 2, ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1]⟩, ?_⟩
    rw [hEq, Metric.closedBall_unitSphere_eq_closedSphericalCap u hr.1.le]

/-- A set in `OnePoint ℂ` is an open disc iff its image under `OnePoint.homeomorphSphere` is an
open spherical cap with threshold in `(-1, 1)`. -/
theorem isOpenDisc_iff_exists_openSphericalCap {D : Set (OnePoint ℂ)} :
    IsOpenDisc D ↔
      ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∃ t ∈ Set.Ioo (-1 : ℝ) 1,
        OnePoint.homeomorphSphere '' D =
          Metric.openSphericalCap (u : EuclideanSpace ℝ (Fin 3)) t := by
  constructor
  · intro hD; obtain ⟨A, B, C, hABC, rfl⟩ := isOpenDisc_iff_exists_quadOpenDisc.mp hD
    obtain ⟨u, t, ht, _, hop⟩ := exists_sphericalCap_of_quad hABC; exact ⟨u, t, ht, hop⟩
  · rintro ⟨u, t, ht, hEq⟩
    have hD := OnePoint.homeomorphSphere.injective.image_injective
      (hEq.trans (image_homeomorphSphere_quad u t).2.symm)
    exact hD ▸ isOpenDisc_iff_exists_quadOpenDisc.mpr ⟨_, _, _, sphere_quad_discrim ht, rfl⟩

/-- A set in `OnePoint ℂ` is an open disc iff its image under `OnePoint.homeomorphSphere` is an
open chordal metric ball on `S²` with radius in `(0, 2)`. -/
theorem isOpenDisc_iff_exists_ball_sphere {D : Set (OnePoint ℂ)} :
    IsOpenDisc D ↔
      ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∃ r ∈ Set.Ioo (0 : ℝ) 2,
        OnePoint.homeomorphSphere '' D = Metric.ball u r := by
  rw [isOpenDisc_iff_exists_openSphericalCap]; constructor
  · rintro ⟨u, t, ht, hEq⟩
    refine ⟨u, √(2 * (1 - t)), ⟨Real.sqrt_pos.mpr (by linarith [ht.2]),
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith [ht.1])⟩, ?_⟩
    rw [hEq, Metric.openSphericalCap_eq_ball u ht.2.le]
  · rintro ⟨u, r, hr, hEq⟩
    refine ⟨u, 1 - r ^ 2 / 2, ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1]⟩, ?_⟩
    rw [hEq, Metric.ball_unitSphere_eq_openSphericalCap u hr.1]

/-- Every closed disc on `OnePoint ℂ` is compact. -/
theorem IsClosedDisc.isCompact {D : Set (OnePoint ℂ)} (hD : IsClosedDisc D) : IsCompact D := by
  rcases (isClosedDisc_def D).mp hD with ⟨g, rfl⟩
  rw [closedUnitDisc_def]
  exact ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).image
    (continuous_const_smul g)

/-- Every open disc on `OnePoint ℂ` is open. -/
theorem IsOpenDisc.isOpen {D : Set (OnePoint ℂ)} (hD : IsOpenDisc D) : IsOpen D := by
  obtain ⟨u, t, _, hEq⟩ := isOpenDisc_iff_exists_openSphericalCap.mp hD
  have hpre : D = OnePoint.homeomorphSphere ⁻¹'
      Metric.openSphericalCap (u : EuclideanSpace ℝ (Fin 3)) t := by
    rw [← hEq, OnePoint.homeomorphSphere.preimage_image]
  rw [hpre]
  exact (Metric.isOpen_openSphericalCap _ _).preimage OnePoint.homeomorphSphere.continuous

/-- Every closed disc on `OnePoint ℂ` is nonempty. -/
theorem IsClosedDisc.nonempty {D : Set (OnePoint ℂ)} (hD : IsClosedDisc D) : D.Nonempty := by
  rcases (isClosedDisc_def D).mp hD with ⟨g, rfl⟩
  exact ⟨g • ((0 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ), by simp, rfl⟩

/-- Every open disc on `OnePoint ℂ` is nonempty. -/
theorem IsOpenDisc.nonempty {D : Set (OnePoint ℂ)} (hD : IsOpenDisc D) : D.Nonempty := by
  rcases (isOpenDisc_def D).mp hD with ⟨g, rfl⟩
  exact ⟨g • ((0 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ), by simp, rfl⟩

private theorem disjoint_image_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) {s t : Set α} (h : Disjoint s t) : Disjoint (f '' s) (f '' t) :=
  Set.disjoint_left.mpr fun _ ⟨_, ha, hae⟩ ⟨_, hb, hbe⟩ ↦
    Set.disjoint_left.mp h ha (hf (hae.trans hbe.symm) ▸ hb)

private theorem exists_cap_separation_gap {u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {s t : ℝ}
    (hDisj : Disjoint (Metric.closedSphericalCap (u : EuclideanSpace ℝ (Fin 3)) s)
      (Metric.closedSphericalCap (v : EuclideanSpace ℝ (Fin 3)) t)) :
    ∃ δ : ℝ, 0 < δ ∧
      Disjoint (Metric.openSphericalCap (u : EuclideanSpace ℝ (Fin 3)) (s - δ))
        (Metric.openSphericalCap (v : EuclideanSpace ℝ (Fin 3)) (t - δ)) := by
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun x ↦
    max (s - ⟪(x : EuclideanSpace ℝ (Fin 3)), (u : EuclideanSpace ℝ (Fin 3))⟫)
      (t - ⟪(x : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫)
  have hcs : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hcont : Continuous f := by fun_prop
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn ⟨u, Set.mem_univ _⟩ hcont.continuousOn
  have hpos : 0 < f x₀ := by
    by_contra hle; push Not at hle
    have hfx := max_le_iff.mp hle
    exact Set.disjoint_left.mp hDisj (Metric.mem_closedSphericalCap.mpr (by linarith [hfx.1]))
      (Metric.mem_closedSphericalCap.mpr (by linarith [hfx.2]))
  refine ⟨f x₀, hpos, Set.disjoint_left.mpr fun x hxu hxv ↦ ?_⟩
  rw [Metric.mem_openSphericalCap] at hxu hxv
  have hmin : f x₀ ≤ f x := hx₀ (Set.mem_univ x)
  have hlt : f x < f x₀ := max_lt (by linarith) (by linarith)
  linarith

/-- Any three pairwise disjoint closed discs on `OnePoint ℂ` can be thickened to three pairwise
disjoint open discs containing them. -/
theorem exists_pairwise_disjoint_isOpenDisc_of_isClosedDisc {D : Fin 3 → Set (OnePoint ℂ)}
    (hD : ∀ j, IsClosedDisc (D j)) (hDisj : Pairwise (Disjoint on D)) :
    ∃ U : Fin 3 → Set (OnePoint ℂ),
      (∀ j, IsOpenDisc (U j)) ∧ (∀ j, D j ⊆ U j) ∧ Pairwise (Disjoint on U) := by
  have hcap : ∀ j : Fin 3,
      ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∃ t ∈ Set.Ioo (-1 : ℝ) 1,
        OnePoint.homeomorphSphere '' D j =
          Metric.closedSphericalCap (u : EuclideanSpace ℝ (Fin 3)) t :=
    fun j ↦ isClosedDisc_iff_exists_closedSphericalCap.mp (hD j)
  let u : Fin 3 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun j ↦ (hcap j).choose
  let t : Fin 3 → ℝ := fun j ↦ (hcap j).choose_spec.choose
  have ht : ∀ j, t j ∈ Set.Ioo (-1 : ℝ) 1 := fun j ↦ (hcap j).choose_spec.choose_spec.1
  have hEq : ∀ j, OnePoint.homeomorphSphere '' D j =
      Metric.closedSphericalCap (u j : EuclideanSpace ℝ (Fin 3)) (t j) :=
    fun j ↦ (hcap j).choose_spec.choose_spec.2
  have hDisjCap : ∀ {i j : Fin 3}, i ≠ j →
      Disjoint (Metric.closedSphericalCap (u i : EuclideanSpace ℝ (Fin 3)) (t i))
        (Metric.closedSphericalCap (u j : EuclideanSpace ℝ (Fin 3)) (t j)) := fun hij ↦ by
    rw [← hEq _, ← hEq _]
    exact disjoint_image_of_injective OnePoint.homeomorphSphere.injective (hDisj hij)
  obtain ⟨δ₀₁, hδ₀₁, hSep₀₁⟩ := exists_cap_separation_gap (hDisjCap (by decide : (0 : Fin 3) ≠ 1))
  obtain ⟨δ₀₂, hδ₀₂, hSep₀₂⟩ := exists_cap_separation_gap (hDisjCap (by decide : (0 : Fin 3) ≠ 2))
  obtain ⟨δ₁₂, hδ₁₂, hSep₁₂⟩ := exists_cap_separation_gap (hDisjCap (by decide : (1 : Fin 3) ≠ 2))
  let m := min (min δ₀₁ (min δ₀₂ δ₁₂)) (min (t 0 + 1) (min (t 1 + 1) (t 2 + 1)))
  have hm_pos : 0 < m := by
    have ht0 : 0 < t 0 + 1 := by linarith [(ht 0).1]
    have ht1 : 0 < t 1 + 1 := by linarith [(ht 1).1]
    have ht2 : 0 < t 2 + 1 := by linarith [(ht 2).1]
    dsimp [m]; positivity
  let δ := m / 2
  have hδ_pos : 0 < δ := half_pos hm_pos
  have hδ_lt_m : δ < m := half_lt_self hm_pos
  have hδ01 : δ ≤ δ₀₁ := hδ_lt_m.le.trans <| (min_le_left _ _).trans (min_le_left _ _)
  have hδ02 : δ ≤ δ₀₂ :=
    hδ_lt_m.le.trans <| (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ12 : δ ≤ δ₁₂ :=
    hδ_lt_m.le.trans <| (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ_lt_t : ∀ j : Fin 3, δ < t j + 1 := fun j ↦ by
    fin_cases j
    · exact hδ_lt_m.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · exact hδ_lt_m.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact hδ_lt_m.trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let U : Fin 3 → Set (OnePoint ℂ) := fun j ↦
    OnePoint.homeomorphSphere.symm ''
      Metric.openSphericalCap (u j : EuclideanSpace ℝ (Fin 3)) (t j - δ)
  have hU_img : ∀ j, OnePoint.homeomorphSphere '' U j =
      Metric.openSphericalCap (u j : EuclideanSpace ℝ (Fin 3)) (t j - δ) := fun j ↦ by
    simp [U, Set.image_image]
  refine ⟨U, fun j ↦ isOpenDisc_iff_exists_openSphericalCap.mpr
      ⟨u j, t j - δ, ⟨by linarith [hδ_lt_t j], by linarith [(ht j).2]⟩, hU_img j⟩,
    fun j x hx ↦ ?_, fun i j hij ↦ ?_⟩
  · have hx1 : OnePoint.homeomorphSphere x ∈
        Metric.closedSphericalCap (u j : EuclideanSpace ℝ (Fin 3)) (t j) :=
      hEq j ▸ Set.mem_image_of_mem _ hx
    have hx2 := Metric.closedSphericalCap_subset_openSphericalCap_of_lt
      (u j : EuclideanSpace ℝ (Fin 3)) (by linarith : t j - δ < t j) hx1
    rw [← hU_img j] at hx2
    obtain ⟨y, hyU, hy⟩ := hx2; rwa [OnePoint.homeomorphSphere.injective hy] at hyU
  · have hmono (k : Fin 3) {r : ℝ} (hr : δ ≤ r) :
        Metric.openSphericalCap (u k : EuclideanSpace ℝ (Fin 3)) (t k - δ) ⊆
          Metric.openSphericalCap (u k : EuclideanSpace ℝ (Fin 3)) (t k - r) :=
      Metric.openSphericalCap_anti _ (by linarith)
    have hDisjOpen : Disjoint
        (Metric.openSphericalCap (u i : EuclideanSpace ℝ (Fin 3)) (t i - δ))
        (Metric.openSphericalCap (u j : EuclideanSpace ℝ (Fin 3)) (t j - δ)) := by
      fin_cases i <;> fin_cases j <;> dsimp only
      all_goals first
        | exact absurd rfl hij
        | exact hSep₀₁.mono (hmono 0 hδ01) (hmono 1 hδ01)
        | exact hSep₀₂.mono (hmono 0 hδ02) (hmono 2 hδ02)
        | exact hSep₀₁.symm.mono (hmono 1 hδ01) (hmono 0 hδ01)
        | exact hSep₁₂.mono (hmono 1 hδ12) (hmono 2 hδ12)
        | exact hSep₀₂.symm.mono (hmono 2 hδ02) (hmono 0 hδ02)
        | exact hSep₁₂.symm.mono (hmono 2 hδ12) (hmono 1 hδ12)
    exact disjoint_image_of_injective OnePoint.homeomorphSphere.symm.injective hDisjOpen

/-! ### Complex Conjugation Symmetry -/

/-- Complex conjugation extended to a homeomorphism of the Riemann sphere `OnePoint ℂ`. -/
def conjOnePoint : OnePoint ℂ ≃ₜ OnePoint ℂ := Complex.conjCLE.toHomeomorph.onePointCongr

theorem conjOnePoint_def : conjOnePoint = Complex.conjCLE.toHomeomorph.onePointCongr := (rfl)

@[simp] theorem conjOnePoint_coe (z : ℂ) :
    conjOnePoint (z : OnePoint ℂ) = ((conj z : ℂ) : OnePoint ℂ) := by simp [conjOnePoint_def]

@[simp] theorem conjOnePoint_infty : conjOnePoint (∞ : OnePoint ℂ) = ∞ := by simp [conjOnePoint_def]

@[simp] theorem conjOnePoint_conjOnePoint (x : OnePoint ℂ) : conjOnePoint (conjOnePoint x) = x := by
  induction x using OnePoint.rec with | infty => simp | coe z => simp

/-- Complex conjugation on `OnePoint ℂ` is involutive. -/
theorem conjOnePoint_involutive : Function.Involutive conjOnePoint := conjOnePoint_conjOnePoint

private theorem conjOnePoint_eq_map (x : OnePoint ℂ) :
    conjOnePoint x = OnePoint.map (starRingEnd ℂ) x := by
  induction x using OnePoint.rec with | infty => simp | coe z => simp

/-- Complex conjugation on `OnePoint ℂ` preserves the class of closed discs. -/
theorem IsClosedDisc.image_conjOnePoint {D : Set (OnePoint ℂ)} (hD : IsClosedDisc D) :
    IsClosedDisc (conjOnePoint '' D) := by
  rcases (isClosedDisc_def D).mp hD with ⟨g, rfl⟩
  rw [isClosedDisc_def]
  refine ⟨g.map (starRingEnd ℂ), ?_⟩
  ext x; simp only [Set.mem_image]
  constructor
  · rintro ⟨y, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨conjOnePoint w, ?_, ?_⟩
    · induction w using OnePoint.rec with
      | infty => exact (infty_notMem_closedUnitDisc hw).elim
      | coe z => simpa [Complex.norm_conj] using hw
    · rw [conjOnePoint_eq_map, conjOnePoint_eq_map, OnePoint.map_smul]
  · rintro ⟨y, hy, hyx⟩
    refine ⟨g • conjOnePoint y, ⟨conjOnePoint y, ?_, rfl⟩, ?_⟩
    · induction y using OnePoint.rec with
      | infty => exact (infty_notMem_closedUnitDisc hy).elim
      | coe z => simpa [Complex.norm_conj] using hy
    · rw [conjOnePoint_eq_map, OnePoint.map_smul, ← conjOnePoint_eq_map,
        conjOnePoint_conjOnePoint, hyx]

end

end Papers.arxiv_2604_00351

end
