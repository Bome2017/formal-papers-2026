module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Franz Lemmermeyer, "Vieta jumping and small norms in quadratic number fields", arXiv:2601.15229
(2026-01-21, vieta-buq.tex), https://arxiv.org/abs/2601.15229. Original paper copyright (c) 2026
Franz Lemmermeyer, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic

/-!
# Vieta Jumping and the IMO 1988 Conic

Formalization under standard Lean axioms of the Introduction and Section 1 of Franz Lemmermeyer,
*Vieta jumping and small norms in quadratic number fields* (`arXiv:2601.15229v1`,
`vieta-buq.tex`, lines 54–308).

We formalize the Vieta conic $x^2 - p x y + y^2 = q$ over $\mathbb{Z}$ and $\mathbb{Q}$, its
specialization $\mathcal{C}_k : a^2 - k a b + b^2 = k$, the horizontal and vertical Vieta jumping
involutions $\flat(a, b) = (p b - a, b)$ and $\sharp(a, b) = (a, p a - b)$, the rational
parameterization of $\mathcal{C}_{m^2}$, the classification of all integral points on
$\mathcal{C}_{m^2}$ in terms of a bidirectional linear recurrence sequence, and the first Vieta
descent proof of the 1988 International Mathematical Olympiad problem.

For $m \ne 0$, the rational parameterization $t \mapsto (\mathrm{conicParamX}(m, t),
\mathrm{conicParamY}(m, t))$ maps the finite tangent slope $t = 2 / m^2$ to $(m, 0)$ and gives a
bijection between $\mathbb{Q}$ and the rational points $(x, y) \ne (m, m^3)$ on
$\mathcal{C}_{m^2}$, where $(m, m^3)$ is the intersection with the vertical line $x = m$; for
$m = 0$, the unique rational point on $\mathcal{C}_0$ is $(0, 0)$.

## Main declarations

- `Papers.arxiv_2601_15229.vietaConic`, `Papers.arxiv_2601_15229.vietaConicRat`,
  `Papers.arxiv_2601_15229.imoConic`, `Papers.arxiv_2601_15229.imoConicRat`:
  the conics $x^2 - p x y + y^2 = q$ and $\mathcal{C}_k : a^2 - k a b + b^2 = k$ over $\mathbb{Z}$
  and $\mathbb{Q}$.
- `Papers.arxiv_2601_15229.vietaFlat`, `Papers.arxiv_2601_15229.vietaSharp`,
  `Papers.arxiv_2601_15229.vietaConic_vietaFlat_iff`,
  `Papers.arxiv_2601_15229.vietaConic_vietaSharp_iff`,
  `Papers.arxiv_2601_15229.vietaFlat_root_mul`,
  `Papers.arxiv_2601_15229.vietaSharp_root_mul`:
  horizontal and vertical Vieta jumping involutions and their conic-preservation and root-product
  identities.
- `Papers.arxiv_2601_15229.conicParamX`, `Papers.arxiv_2601_15229.conicParamY`,
  `Papers.arxiv_2601_15229.conicParam_denom_ne_zero`,
  `Papers.arxiv_2601_15229.imoConicRat_conicParam`,
  `Papers.arxiv_2601_15229.imoConicRat_sq_iff_exists_conicParam`,
  `Papers.arxiv_2601_15229.imoConicRat_sq_iff_existsUnique_conicParam`:
  rational parameterization of $\mathcal{C}_{m^2}$ via lines through $(m, 0)$.
- `Papers.arxiv_2601_15229.lem_vieta_second_root_int`,
  `Papers.arxiv_2601_15229.imoConicRat_second_root_int`:
  integrality of the second root of $a^2 - m^2 a b + b^2 = m^2$.
- `Papers.arxiv_2601_15229.lem_vieta_descent_step`,
  `Papers.arxiv_2601_15229.lem_imoConic_diag_eq_one`,
  `Papers.arxiv_2601_15229.lem_imoConic_ne_of_diag`:
  first-quadrant Vieta descent step and exclusion of diagonal points for $k \ge 2$.
- `Papers.arxiv_2601_15229.imoConic_pos_isSquare`,
  `Papers.arxiv_2601_15229.imo1988_first_solution_int`,
  `Papers.arxiv_2601_15229.imo1988_first_solution_nat`:
  first Vieta-jumping proof that $(a^2 + b^2) / (a b + 1)$ is a square whenever $a, b > 0$ and
  $a b + 1 \mid a^2 + b^2$.
- `Papers.arxiv_2601_15229.imoSeq`, `Papers.arxiv_2601_15229.imoSeq_rec`,
  `Papers.arxiv_2601_15229.imoSeq_mul_add_two`,
  `Papers.arxiv_2601_15229.prop_imoConic_sq_points_iff`:
  characterization of all integral points on $\mathcal{C}_{m^2}$ via the recurrence
  $a_{n+2} = m^2 a_{n+1} - a_n$.

## Source correspondence

- Introduction & Equations (1)–(2) (`vieta-buq.tex`, lines 54–86):
  `vietaConic`, `vietaConicRat`, `imoConic`, `imoConicRat`.
- Equation (3) & Proposition 1 (`vieta-buq.tex`, lines 87–99):
  `conicParamX`, `conicParamY`, `conicParam_denom_ne_zero`, `imoConicRat_conicParam`,
  `conicParam_two_div_sq`, `imoConicRat_zero_iff`, `not_exists_conicParam_self_cube`,
  `imoConicRat_sq_iff_exists_conicParam`, `imoConicRat_sq_iff_existsUnique_conicParam`.
- Proposition 2 & Equations (4)–(5) (`vieta-buq.tex`, lines 109–122, 287–293):
  `imoSeq`, `imoSeq_rec`, `imoSeq_neg`, `imoSeq_mul_add_two`, `imoConic_imoSeq`,
  `prop_imoConic_sq_points_iff`.
- Lemma 3 & Vieta involutions (`vieta-buq.tex`, lines 170–205):
  `lem_vieta_second_root_int`, `imoConicRat_second_root_int`, `vietaFlat`, `vietaSharp`.
- Lemma 4 (`vieta-buq.tex`, lines 244–269): `lem_vieta_descent_step`.
- Lemma 5 (`vieta-buq.tex`, lines 273–285):
  `lem_imoConic_diag_eq_one`, `lem_imoConic_ne_of_diag`.
- First Solution of the IMO problem (`vieta-buq.tex`, lines 58–69, 294–306):
  `imoConic_pos_isSquare`, `imo1988_first_solution_int`, `imo1988_first_solution_nat`.
-/

@[expose] public section

namespace Papers.arxiv_2601_15229

/-! ### Conic predicates and Vieta jumping involutions -/

/-- Integral point predicate for the binary quadratic conic $x^2 - p x y + y^2 = q$. -/
def vietaConic (p q x y : ℤ) : Prop :=
  x ^ 2 - p * x * y + y ^ 2 = q

/-- Decidability of `vietaConic p q x y` by integer equality. -/
instance instDecidableVietaConic (p q x y : ℤ) : Decidable (vietaConic p q x y) :=
  inferInstanceAs (Decidable (_ = _))

/-- Definitional unfolding of `vietaConic`. -/
theorem vietaConic_def (p q x y : ℤ) :
    vietaConic p q x y = (x ^ 2 - p * x * y + y ^ 2 = q) :=
  rfl

/-- Characterization of `vietaConic p q x y` by the defining equation $x^2 - p x y + y^2 = q$. -/
@[simp, grind =]
theorem vietaConic_iff {p q x y : ℤ} :
    vietaConic p q x y ↔ x ^ 2 - p * x * y + y ^ 2 = q :=
  Iff.rfl

/-- Coordinate symmetry $(x, y) \mapsto (y, x)$ on `vietaConic p q`. -/
theorem vietaConic_symm {p q x y : ℤ} (h : vietaConic p q x y) : vietaConic p q y x := by
  rw [vietaConic_iff] at h ⊢
  linarith

/-- Equivalence of `vietaConic p q x y` under swapping $x$ and $y$. -/
theorem vietaConic_comm {p q x y : ℤ} : vietaConic p q x y ↔ vietaConic p q y x :=
  ⟨vietaConic_symm, vietaConic_symm⟩

/-- Sign symmetry $(x, y) \mapsto (-x, -y)$ on `vietaConic p q`. -/
theorem vietaConic_neg {p q x y : ℤ} (h : vietaConic p q x y) : vietaConic p q (-x) (-y) := by
  rw [vietaConic_iff] at h ⊢
  linarith

/-- Equivalence of `vietaConic p q` under simultaneous negation of coordinates. -/
theorem vietaConic_neg_iff {p q x y : ℤ} :
    vietaConic p q (-x) (-y) ↔ vietaConic p q x y :=
  ⟨fun h ↦ by simpa using vietaConic_neg h, vietaConic_neg⟩

/-- Rational point predicate for the binary quadratic conic $x^2 - p x y + y^2 = q$. -/
def vietaConicRat (p q x y : ℚ) : Prop :=
  x ^ 2 - p * x * y + y ^ 2 = q

/-- Decidability of `vietaConicRat p q x y` by rational equality. -/
instance instDecidableVietaConicRat (p q x y : ℚ) : Decidable (vietaConicRat p q x y) :=
  inferInstanceAs (Decidable (_ = _))

/-- Definitional unfolding of `vietaConicRat`. -/
theorem vietaConicRat_def (p q x y : ℚ) :
    vietaConicRat p q x y = (x ^ 2 - p * x * y + y ^ 2 = q) :=
  rfl

/-- Characterization of `vietaConicRat p q x y` by $x^2 - p x y + y^2 = q$ in $\mathbb{Q}$. -/
@[simp, grind =]
theorem vietaConicRat_iff {p q x y : ℚ} :
    vietaConicRat p q x y ↔ x ^ 2 - p * x * y + y ^ 2 = q :=
  Iff.rfl

/-- Coordinate symmetry $(x, y) \mapsto (y, x)$ on `vietaConicRat p q`. -/
theorem vietaConicRat_symm {p q x y : ℚ} (h : vietaConicRat p q x y) :
    vietaConicRat p q y x := by
  rw [vietaConicRat_iff] at h ⊢
  linarith

/-- Compatibility of `vietaConic` and `vietaConicRat` under integer coercion to $\mathbb{Q}$. -/
theorem vietaConic_iff_vietaConicRat {p q x y : ℤ} :
    vietaConic p q x y ↔ vietaConicRat p q x y := by
  rw [vietaConic_iff, vietaConicRat_iff]
  exact_mod_cast Iff.rfl

/-- Integral point predicate for the IMO conic $\mathcal{C}_k : a^2 - k a b + b^2 = k$. -/
abbrev imoConic (k a b : ℤ) : Prop :=
  vietaConic k k a b

/-- Characterization of `imoConic k a b` by $a^2 - k a b + b^2 = k$ in $\mathbb{Z}$. -/
theorem imoConic_iff {k a b : ℤ} : imoConic k a b ↔ a ^ 2 - k * a * b + b ^ 2 = k :=
  Iff.rfl

/-- Rational point predicate for the IMO conic $\mathcal{C}_k : a^2 - k a b + b^2 = k$. -/
abbrev imoConicRat (k a b : ℚ) : Prop :=
  vietaConicRat k k a b

/-- Characterization of `imoConicRat k a b` by $a^2 - k a b + b^2 = k$ in $\mathbb{Q}$. -/
theorem imoConicRat_iff {k a b : ℚ} : imoConicRat k a b ↔ a ^ 2 - k * a * b + b ^ 2 = k :=
  Iff.rfl

/-- Horizontal Vieta jumping involution $\flat(a, b) = (p b - a, b)$. -/
def vietaFlat (p : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (p * z.2 - z.1, z.2)

/-- Vertical Vieta jumping involution $\sharp(a, b) = (a, p a - b)$. -/
def vietaSharp (p : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (z.1, p * z.1 - z.2)

/-- Definitional unfolding of `vietaFlat`. -/
theorem vietaFlat_def (p : ℤ) (z : ℤ × ℤ) : vietaFlat p z = (p * z.2 - z.1, z.2) :=
  rfl

/-- Definitional unfolding of `vietaSharp`. -/
theorem vietaSharp_def (p : ℤ) (z : ℤ × ℤ) : vietaSharp p z = (z.1, p * z.1 - z.2) :=
  rfl

/-- Coordinate formula for `vietaFlat p z`. -/
@[simp, grind =]
theorem vietaFlat_apply (p : ℤ) (z : ℤ × ℤ) : vietaFlat p z = (p * z.2 - z.1, z.2) :=
  rfl

/-- Coordinate formula for `vietaSharp p z`. -/
@[simp, grind =]
theorem vietaSharp_apply (p : ℤ) (z : ℤ × ℤ) : vietaSharp p z = (z.1, p * z.1 - z.2) :=
  rfl

/-- Horizontal Vieta jumping `vietaFlat p` is an involution on $\mathbb{Z} \times \mathbb{Z}$. -/
theorem vietaFlat_vietaFlat (p : ℤ) (z : ℤ × ℤ) : vietaFlat p (vietaFlat p z) = z := by
  ext <;> simp

/-- Vertical Vieta jumping `vietaSharp p` is an involution on $\mathbb{Z} \times \mathbb{Z}$. -/
theorem vietaSharp_vietaSharp (p : ℤ) (z : ℤ × ℤ) : vietaSharp p (vietaSharp p z) = z := by
  ext <;> simp

/-- Horizontal Vieta jumping preserves membership in `vietaConic p q`. -/
theorem vietaConic_vietaFlat_iff {p q : ℤ} {z : ℤ × ℤ} :
    vietaConic p q (vietaFlat p z).1 (vietaFlat p z).2 ↔ vietaConic p q z.1 z.2 := by
  simp only [vietaFlat_apply, vietaConic_iff]
  constructor <;> intro h <;> linarith

/-- Vertical Vieta jumping preserves membership in `vietaConic p q`. -/
theorem vietaConic_vietaSharp_iff {p q : ℤ} {z : ℤ × ℤ} :
    vietaConic p q (vietaSharp p z).1 (vietaSharp p z).2 ↔ vietaConic p q z.1 z.2 := by
  simp only [vietaSharp_apply, vietaConic_iff]
  constructor <;> intro h <;> linarith

/-- Vieta root-product identity $x \cdot (p y - x) = y^2 - q$ along horizontal Vieta jumping. -/
theorem vietaFlat_root_mul {p q : ℤ} {z : ℤ × ℤ} (h : vietaConic p q z.1 z.2) :
    z.1 * (vietaFlat p z).1 = z.2 ^ 2 - q := by
  rw [vietaConic_iff] at h
  simp only [vietaFlat_apply]
  linarith

/-- Vieta root-product identity $y \cdot (p x - y) = x^2 - q$ along vertical Vieta jumping. -/
theorem vietaSharp_root_mul {p q : ℤ} {z : ℤ × ℤ} (h : vietaConic p q z.1 z.2) :
    z.2 * (vietaSharp p z).2 = z.1 ^ 2 - q := by
  rw [vietaConic_iff] at h
  simp only [vietaSharp_apply]
  linarith

/-! ### Rational parameterization of $\mathcal{C}_{m^2}$ -/

/-- First coordinate $x(t) = \frac{m(t^2 - 1)}{t^2 - m^2 t + 1}$ of the rational parameterization
of $\mathcal{C}_{m^2}$ by lines $y = t(x - m)$ through $(m, 0)$. -/
def conicParamX (m t : ℚ) : ℚ :=
  m * (t ^ 2 - 1) / (t ^ 2 - m ^ 2 * t + 1)

/-- Second coordinate $y(t) = \frac{m(m^2 t^2 - 2 t)}{t^2 - m^2 t + 1}$ of the rational
parameterization of $\mathcal{C}_{m^2}$ by lines $y = t(x - m)$ through $(m, 0)$. -/
def conicParamY (m t : ℚ) : ℚ :=
  m * (m ^ 2 * t ^ 2 - 2 * t) / (t ^ 2 - m ^ 2 * t + 1)

/-- Definitional unfolding of `conicParamX`. -/
theorem conicParamX_def (m t : ℚ) :
    conicParamX m t = m * (t ^ 2 - 1) / (t ^ 2 - m ^ 2 * t + 1) :=
  rfl

/-- Definitional unfolding of `conicParamY`. -/
theorem conicParamY_def (m t : ℚ) :
    conicParamY m t = m * (m ^ 2 * t ^ 2 - 2 * t) / (t ^ 2 - m ^ 2 * t + 1) :=
  rfl

private lemma int_sq_ne_two (m : ℤ) : m ^ 2 ≠ 2 := by
  intro hm
  rcases le_or_gt m 1 with hle | hgt
  · rcases le_or_gt (-1) m with hge | hlt
    · nlinarith
    · nlinarith
  · nlinarith

/-- For every integer $m$ and rational parameter $t$, the denominator $t^2 - m^2 t + 1$ of the
conic parameterization is nonzero. -/
theorem conicParam_denom_ne_zero (m : ℤ) (t : ℚ) :
    t ^ 2 - (m : ℚ) ^ 2 * t + 1 ≠ 0 := by
  intro hzero
  set u : ℤ := t.num
  set v : ℤ := (t.den : ℤ)
  have hv_pos : 0 < v := Int.natCast_pos.mpr t.den_pos
  have hv_ne : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hv_pos)
  have ht : t = (u : ℚ) / (v : ℚ) := (Rat.num_div_den t).symm
  have hq : (u : ℚ) ^ 2 - (m : ℚ) ^ 2 * (u : ℚ) * (v : ℚ) + (v : ℚ) ^ 2 = 0 := by
    have hmul : (v : ℚ) ^ 2 * (t ^ 2 - (m : ℚ) ^ 2 * t + 1) = 0 := by rw [hzero, mul_zero]
    rw [ht] at hmul
    field_simp at hmul
    linarith
  have hz : u ^ 2 - m ^ 2 * u * v + v ^ 2 = 0 := by exact_mod_cast hq
  have hcop : IsCoprime v u := Int.isCoprime_iff_nat_coprime.mpr t.reduced.symm
  have hdvd_v : v ∣ u ^ 2 := ⟨m ^ 2 * u - v, by linarith⟩
  have hv_unit : IsUnit v := (hcop.pow_right).isUnit_of_dvd' (dvd_refl v) hdvd_v
  have hv_one : v = 1 := Int.eq_one_of_dvd_one (le_of_lt hv_pos) hv_unit.dvd
  rw [hv_one] at hz
  have hu_mul : u * (m ^ 2 - u) = 1 := by linarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hu_mul with hu1 | hu1 <;> rw [hu1] at hz
  · exact int_sq_ne_two m (by linarith)
  · nlinarith [sq_nonneg m]

/-- Slope relation $y(t) = t (x(t) - m)$ along the line through $(m, 0)$ for any integer $m$. -/
theorem conicParamY_eq_mul_sub (m : ℤ) (t : ℚ) :
    conicParamY m t = t * (conicParamX m t - m) := by
  set d : ℚ := t ^ 2 - (m : ℚ) ^ 2 * t + 1
  have hd : d ≠ 0 := conicParam_denom_ne_zero m t
  rw [conicParamX_def, conicParamY_def]
  change (m : ℚ) * ((m : ℚ) ^ 2 * t ^ 2 - 2 * t) / d = t * ((m : ℚ) * (t ^ 2 - 1) / d - m)
  field_simp
  ring

/-- Every rational parameter $t \in \mathbb{Q}$ defines a rational point on $\mathcal{C}_{m^2}$. -/
theorem imoConicRat_conicParam (m : ℤ) (t : ℚ) :
    imoConicRat ((m : ℚ) ^ 2) (conicParamX m t) (conicParamY m t) := by
  set d : ℚ := t ^ 2 - (m : ℚ) ^ 2 * t + 1
  have hd : d ≠ 0 := conicParam_denom_ne_zero m t
  rw [imoConicRat_iff, conicParamX_def, conicParamY_def]
  change ((m : ℚ) * (t ^ 2 - 1) / d) ^ 2 -
      (m : ℚ) ^ 2 * ((m : ℚ) * (t ^ 2 - 1) / d) * ((m : ℚ) * ((m : ℚ) ^ 2 * t ^ 2 - 2 * t) / d) +
      ((m : ℚ) * ((m : ℚ) ^ 2 * t ^ 2 - 2 * t) / d) ^ 2 = (m : ℚ) ^ 2
  field_simp
  ring

/-- For $m \ne 0$, the tangent slope $t = 2 / m^2$ parameterizes the base point $(m, 0)$ on
$\mathcal{C}_{m^2}$. -/
theorem conicParam_two_div_sq {m : ℤ} (hm : m ≠ 0) :
    conicParamX m (2 / (m : ℚ) ^ 2) = m ∧ conicParamY m (2 / (m : ℚ) ^ 2) = 0 := by
  have hmq : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hd : (2 / (m : ℚ) ^ 2) ^ 2 - (m : ℚ) ^ 2 * (2 / (m : ℚ) ^ 2) + 1 ≠ 0 :=
    conicParam_denom_ne_zero m (2 / (m : ℚ) ^ 2)
  rw [conicParamX_def, conicParamY_def]
  constructor
  · have hden :
        (2 / (m : ℚ) ^ 2) ^ 2 - (m : ℚ) ^ 2 * (2 / (m : ℚ) ^ 2) + 1 =
          (2 / (m : ℚ) ^ 2) ^ 2 - 1 := by
      field_simp
      ring
    rw [hden]
    rw [hden] at hd
    exact mul_div_cancel_right₀ (m : ℚ) hd
  · have hnum : (m : ℚ) ^ 2 * (2 / (m : ℚ) ^ 2) ^ 2 - 2 * (2 / (m : ℚ) ^ 2) = 0 := by
      field_simp
      ring
    rw [hnum, mul_zero, zero_div]

/-- Over $\mathbb{Q}$, the degenerate conic $\mathcal{C}_0 : x^2 + y^2 = 0$ consists solely of the
origin $(0, 0)$. -/
theorem imoConicRat_zero_iff {x y : ℚ} : imoConicRat 0 x y ↔ x = 0 ∧ y = 0 := by
  rw [imoConicRat_iff]
  constructor
  · intro h
    constructor <;> nlinarith
  · rintro ⟨rfl, rfl⟩
    ring

/-- The vertical intersection point $(m, m^3)$ lies on $\mathcal{C}_{m^2}$ for every $m$. -/
theorem imoConicRat_self_cube (m : ℚ) : imoConicRat (m ^ 2) m (m ^ 3) := by
  rw [imoConicRat_iff]
  ring

/-- For every nonzero integer $m$, the rational point $(m, m^3)$ on $\mathcal{C}_{m^2}$ is not in
the image of `(conicParamX m, conicParamY m)` for any $t \in \mathbb{Q}$. -/
theorem not_exists_conicParam_self_cube {m : ℤ} (hm : m ≠ 0) :
    ¬ ∃ t : ℚ, (m : ℚ) = conicParamX m t ∧ (m : ℚ) ^ 3 = conicParamY m t := by
  rintro ⟨t, hx, hy⟩
  have hmq : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hy_sub : conicParamY m t = 0 := by
    rw [conicParamY_eq_mul_sub, ← hx, sub_self, mul_zero]
  rw [hy_sub] at hy
  exact pow_ne_zero 3 hmq hy

/-- Concrete $m = 2$ counterexample to the unamended exclusion of $(m, 0)$ in the rational
parameterization of $\mathcal{C}_4$: the point $(2, 8) \ne (2, 0)$ lies on $\mathcal{C}_4$ yet is
missed by `(conicParamX 2, conicParamY 2)`. -/
theorem imoConicRat_four_two_eight_not_exists_conicParam :
    imoConicRat 4 2 8 ∧ ((2 : ℚ), (8 : ℚ)) ≠ (2, 0) ∧
      ¬ ∃ t : ℚ, (2 : ℚ) = conicParamX 2 t ∧ (8 : ℚ) = conicParamY 2 t := by
  refine ⟨by rw [imoConicRat_iff]; norm_num, by simp, ?_⟩
  rintro ⟨t, hx, hy⟩
  exact not_exists_conicParam_self_cube (m := 2) (by decide)
    ⟨t, by simpa using hx, by simpa [show (2 : ℚ) ^ 3 = 8 by norm_num] using hy⟩

/-- Injectivity of the rational parameterization $t \mapsto (\mathrm{conicParamX}(m, t),
\mathrm{conicParamY}(m, t))$ for any nonzero integer $m$. -/
theorem conicParam_injective {m : ℤ} (hm : m ≠ 0) {t₁ t₂ : ℚ}
    (hx : conicParamX m t₁ = conicParamX m t₂)
    (hy : conicParamY m t₁ = conicParamY m t₂) :
    t₁ = t₂ := by
  have hmq : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
  by_cases hxm : conicParamX m t₁ = m
  · have ht_eq : ∀ t : ℚ, conicParamX m t = m → t = 2 / (m : ℚ) ^ 2 := by
      intro t ht
      have hd : t ^ 2 - (m : ℚ) ^ 2 * t + 1 ≠ 0 := conicParam_denom_ne_zero m t
      rw [conicParamX_def, div_eq_iff hd] at ht
      have hlin : (m : ℚ) ^ 2 * t = 2 := by
        apply mul_left_cancel₀ hmq
        linarith
      rw [eq_div_iff (pow_ne_zero 2 hmq)]
      linarith
    rw [ht_eq t₁ hxm, ht_eq t₂ (hx.symm.trans hxm)]
  · have hsub : conicParamX m t₁ - m ≠ 0 := sub_ne_zero.mpr hxm
    have hmul : t₁ * (conicParamX m t₁ - m) = t₂ * (conicParamX m t₁ - m) := by
      calc
        t₁ * (conicParamX m t₁ - m) = conicParamY m t₁ := (conicParamY_eq_mul_sub m t₁).symm
        _ = conicParamY m t₂ := hy
        _ = t₂ * (conicParamX m t₂ - m) := conicParamY_eq_mul_sub m t₂
        _ = t₂ * (conicParamX m t₁ - m) := by rw [hx]
    exact mul_right_cancel₀ hsub hmul

/-- Rational points $(x, y) \ne (m, m^3)$ on $\mathcal{C}_{m^2}$ for $m \ne 0$ are parameterized
by `(conicParamX m t, conicParamY m t)` for $t \in \mathbb{Q}$. -/
theorem imoConicRat_sq_iff_exists_conicParam {m : ℤ} (hm : m ≠ 0) {x y : ℚ} :
    imoConicRat ((m : ℚ) ^ 2) x y ∧ (x, y) ≠ ((m : ℚ), (m : ℚ) ^ 3) ↔
      ∃ t : ℚ, x = conicParamX m t ∧ y = conicParamY m t := by
  constructor
  · rintro ⟨hconic, hne⟩
    by_cases hxm : x = m
    · subst hxm
      rw [imoConicRat_iff] at hconic
      have hy_fac : y * (y - (m : ℚ) ^ 3) = 0 := by linarith
      rcases mul_eq_zero.mp hy_fac with rfl | hy_cube
      · obtain ⟨hx0, hy0⟩ := conicParam_two_div_sq hm
        exact ⟨2 / (m : ℚ) ^ 2, hx0.symm, hy0.symm⟩
      · exact False.elim (hne (Prod.ext rfl (sub_eq_zero.mp hy_cube)))
    · set d : ℚ := x - m
      have hd_ne : d ≠ 0 := sub_ne_zero.mpr hxm
      set t : ℚ := y / d
      have hy_td : y = t * d := (div_mul_cancel₀ y hd_ne).symm
      have hx_md : x = m + d := by simp [d]
      rw [imoConicRat_iff, hx_md, hy_td] at hconic
      have hquad :
          d * (d * (t ^ 2 - (m : ℚ) ^ 2 * t + 1) - (m : ℚ) * ((m : ℚ) ^ 2 * t - 2)) = 0 :=
        by linarith
      have hrel : d * (t ^ 2 - (m : ℚ) ^ 2 * t + 1) = (m : ℚ) * ((m : ℚ) ^ 2 * t - 2) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hquad).resolve_left hd_ne)
      have hden : t ^ 2 - (m : ℚ) ^ 2 * t + 1 ≠ 0 := conicParam_denom_ne_zero m t
      have hx_eq : x = conicParamX m t := by
        rw [hx_md, conicParamX_def, eq_div_iff hden]
        calc
          ((m : ℚ) + d) * (t ^ 2 - (m : ℚ) ^ 2 * t + 1) =
              (m : ℚ) * (t ^ 2 - (m : ℚ) ^ 2 * t + 1) + d * (t ^ 2 - (m : ℚ) ^ 2 * t + 1) := by
            ring
          _ = (m : ℚ) * (t ^ 2 - (m : ℚ) ^ 2 * t + 1) + (m : ℚ) * ((m : ℚ) ^ 2 * t - 2) := by
            rw [hrel]
          _ = (m : ℚ) * (t ^ 2 - 1) := by ring
      refine ⟨t, hx_eq, ?_⟩
      rw [conicParamY_eq_mul_sub, ← hx_eq, hy_td]
  · rintro ⟨t, rfl, rfl⟩
    refine ⟨imoConicRat_conicParam m t, ?_⟩
    intro heq
    exact not_exists_conicParam_self_cube hm ⟨t, (Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩

/-- Bijective rational parameterization: for $m \ne 0$, every rational point $(x, y) \ne (m, m^3)$
on $\mathcal{C}_{m^2}$ corresponds to a unique slope parameter $t \in \mathbb{Q}$. -/
theorem imoConicRat_sq_iff_existsUnique_conicParam {m : ℤ} (hm : m ≠ 0) {x y : ℚ} :
    imoConicRat ((m : ℚ) ^ 2) x y ∧ (x, y) ≠ ((m : ℚ), (m : ℚ) ^ 3) ↔
      ∃! t : ℚ, x = conicParamX m t ∧ y = conicParamY m t := by
  rw [imoConicRat_sq_iff_exists_conicParam hm]
  constructor
  · rintro ⟨t, hx, hy⟩
    refine ⟨t, ⟨hx, hy⟩, ?_⟩
    rintro t' ⟨hx', hy'⟩
    exact conicParam_injective hm (hx'.symm.trans hx) (hy'.symm.trans hy)
  · rintro ⟨t, ⟨hx, hy⟩, _⟩
    exact ⟨t, hx, hy⟩

/-! ### Integrality of the second Vieta root -/

/-- If the quadratic polynomial $X^2 - m^2 b X + (b^2 - m^2)$ over $\mathbb{Q}$ (for integers
$m, b$) factors as $(X - a_1)(X - a_2)$ with $a_1$ integral, then the second root $a_2$ is also an
integer. -/
theorem lem_vieta_second_root_int {m b : ℤ} {a₁ a₂ : ℚ}
    (hfac :
      (Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂) =
        Polynomial.X ^ 2 - Polynomial.C ((m : ℚ) ^ 2 * b) * Polynomial.X +
          Polynomial.C ((b : ℚ) ^ 2 - (m : ℚ) ^ 2))
    (ha₁ : ∃ z₁ : ℤ, a₁ = z₁) :
    ∃ z₂ : ℤ, a₂ = z₂ := by
  have hev0 := congr_arg (Polynomial.eval 0) hfac
  have hev1 := congr_arg (Polynomial.eval 1) hfac
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hev0 hev1
  rcases ha₁ with ⟨z₁, rfl⟩
  refine ⟨m ^ 2 * b - z₁, ?_⟩
  push_cast
  linarith

/-- If $a_1 \ne a_2$ are rational solutions of $\mathcal{C}_{m^2}(a, b)$ for fixed integers $m, b$
and $a_1$ is integral, then $a_2$ is also integral. -/
theorem imoConicRat_second_root_int {m b : ℤ} {a₁ a₂ : ℚ}
    (h₁ : imoConicRat ((m : ℚ) ^ 2) a₁ b)
    (h₂ : imoConicRat ((m : ℚ) ^ 2) a₂ b)
    (hne : a₁ ≠ a₂)
    (ha₁ : ∃ z₁ : ℤ, a₁ = z₁) :
    ∃ z₂ : ℤ, a₂ = z₂ := by
  rw [imoConicRat_iff] at h₁ h₂
  have hsub : (a₁ - a₂) * (a₁ + a₂ - (m : ℚ) ^ 2 * b) = 0 := by linarith
  have hsum : a₁ + a₂ = (m : ℚ) ^ 2 * b :=
    sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne))
  have hprod : a₁ * a₂ = (b : ℚ) ^ 2 - (m : ℚ) ^ 2 := by
    have ha₂_eq : a₂ = (m : ℚ) ^ 2 * b - a₁ := by linarith
    rw [ha₂_eq]
    linarith
  refine lem_vieta_second_root_int (m := m) (b := b) ?_ ha₁
  rw [← hsum, ← hprod]
  simp only [map_add, map_mul]
  ring

/-! ### Vieta descent step, diagonal exclusion, and first solution of IMO 1988 -/

private lemma imoConic_one_le_of_pos {k a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (h : imoConic k a b) : 1 ≤ k := by
  rw [imoConic_iff] at h
  have hab : 2 ≤ a * b + 1 := by nlinarith
  have hsq : 2 ≤ a ^ 2 + b ^ 2 := by nlinarith
  have hmul : k * (a * b + 1) = a ^ 2 + b ^ 2 := by linarith
  by_contra hk
  have hk0 : k ≤ 0 := by omega
  have hnonpos : k * (a * b + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk0 (by omega)
  linarith

private lemma vieta_descent_lt {k a b : ℤ} (ha : 0 < a) (hab : a < b)
    (h : imoConic k a b) :
    0 ≤ k * a - b ∧ k * a - b < b ∧ imoConic k a (k * a - b) := by
  have hb : 0 < b := lt_trans ha hab
  have hk : 1 ≤ k := imoConic_one_le_of_pos ha hb h
  set b' : ℤ := k * a - b
  have hconic' : imoConic k a b' :=
    (vietaConic_vietaSharp_iff (p := k) (q := k) (z := (a, b))).mpr h
  have hprod : b * b' = a ^ 2 - k :=
    vietaSharp_root_mul (p := k) (q := k) (z := (a, b)) h
  have hlt : b' < b := by nlinarith
  have hnonneg : 0 ≤ b' := by
    by_contra hneg
    have hb'_le : b' ≤ -1 := by omega
    have hab'_prod : 0 ≤ -a * b' - 1 := by nlinarith
    have hk_term : 0 ≤ k * (-a * b' - 1) := mul_nonneg (by omega) hab'_prod
    rw [imoConic_iff] at hconic'
    nlinarith
  exact ⟨hnonneg, hlt, hconic'⟩

/-- If $(a, b)$ is an integral point on $\mathcal{C}_k$ with $a > 0$, $b > 0$, and $a \ne b$, then
there exists an integral point $(a', b')$ on $\mathcal{C}_k$ with $a', b' \ge 0$ and
$a' + b' < a + b$. -/
theorem lem_vieta_descent_step {k a b : ℤ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (h : imoConic k a b) :
    ∃ a' b' : ℤ, 0 ≤ a' ∧ 0 ≤ b' ∧ a' + b' < a + b ∧ imoConic k a' b' := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · obtain ⟨hb'0, hb'lt, h'⟩ := vieta_descent_lt ha hab h
    exact ⟨a, k * a - b, le_of_lt ha, hb'0, by omega, h'⟩
  · obtain ⟨ha'0, ha'lt, h'⟩ := vieta_descent_lt hb hba (vietaConic_symm h)
    exact ⟨k * b - a, b, ha'0, le_of_lt hb, by omega, vietaConic_symm h'⟩

/-- For $k \ge 1$, if $(a, a)$ is a diagonal integral point on $\mathcal{C}_k$, then $k = 1$. -/
theorem lem_imoConic_diag_eq_one {k a : ℤ} (hk : 1 ≤ k) (h : imoConic k a a) : k = 1 := by
  rw [imoConic_iff] at h
  nlinarith [sq_nonneg a]

/-- For $k \ge 2$, the conic $\mathcal{C}_k$ contains no diagonal integral points $(a, b)$ with
$a = b$. -/
theorem lem_imoConic_ne_of_diag {k a b : ℤ} (hk : 2 ≤ k) (heq : a = b) :
    ¬ imoConic k a b := by
  subst heq
  intro h
  have hk1 : k = 1 := lem_imoConic_diag_eq_one (by omega) h
  omega

/-- If $(a, b)$ is an integral point on $\mathcal{C}_k$ with positive coordinates $a > 0$ and
$b > 0$, then $k$ is a square in $\mathbb{Z}$. -/
theorem imoConic_pos_isSquare {k a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (h : imoConic k a b) : IsSquare k := by
  suffices hdesc :
      ∀ s : ℕ, ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → x + y = s → imoConic k x y → IsSquare k by
    obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ a + b)
    exact hdesc s a b (le_of_lt ha) (le_of_lt hb) hs h
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro x y hx0 hy0 hsum hxy
    rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · rw [imoConic_iff] at hxy
      exact ⟨y, by linarith⟩
    · rcases eq_or_lt_of_le hy0 with rfl | hy_pos
      · rw [imoConic_iff] at hxy
        exact ⟨x, by linarith⟩
      · by_cases hdiag : x = y
        · subst hdiag
          have hk1 : k = 1 :=
            lem_imoConic_diag_eq_one (imoConic_one_le_of_pos hx_pos hy_pos hxy) hxy
          exact ⟨1, by omega⟩
        · obtain ⟨x', y', hx'0, hy'0, hlt, hxy'⟩ :=
            lem_vieta_descent_step hx_pos hy_pos hdiag hxy
          obtain ⟨s', hs'⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x' + y')
          exact ih s' (by omega) x' y' hx'0 hy'0 hs' hxy'

/-- First Vieta-jumping solution of the IMO 1988 problem over $\mathbb{Z}$: if $a, b > 0$ and
$a b + 1 \mid a^2 + b^2$, then $(a^2 + b^2) / (a b + 1)$ is a perfect square. -/
theorem imo1988_first_solution_int {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hdvd : a * b + 1 ∣ a ^ 2 + b ^ 2) :
    IsSquare ((a ^ 2 + b ^ 2) / (a * b + 1)) := by
  set k : ℤ := (a ^ 2 + b ^ 2) / (a * b + 1)
  have hmul : (a * b + 1) * k = a ^ 2 + b ^ 2 := Int.mul_ediv_cancel' hdvd
  have hconic : imoConic k a b := by
    rw [imoConic_iff]
    linarith
  exact imoConic_pos_isSquare ha hb hconic

/-- First Vieta-jumping solution of the IMO 1988 problem over $\mathbb{N}$: for positive natural
numbers $a, b$ such that $a b + 1 \mid a^2 + b^2$, the quotient $(a^2 + b^2) / (a b + 1)$ is a
perfect square. -/
theorem imo1988_first_solution_nat {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hdvd : a * b + 1 ∣ a ^ 2 + b ^ 2) :
    IsSquare ((a ^ 2 + b ^ 2) / (a * b + 1)) := by
  have ha' : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  have hb' : (0 : ℤ) < b := Int.natCast_pos.mpr hb
  have hdvd' : (a : ℤ) * b + 1 ∣ (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by exact_mod_cast hdvd
  obtain ⟨r, hr⟩ := imo1988_first_solution_int ha' hb' hdvd'
  refine ⟨r.natAbs, ?_⟩
  zify
  rw [hr, abs_mul_abs_self]

/-! ### Integral points on $\mathcal{C}_{m^2}$ via the bidirectional Vieta sequence -/

/-- Nonnegative-index Vieta-jumping recurrence sequence $a_0 = 0$, $a_1 = m$,
$a_{n+2} = m^2 a_{n+1} - a_n$. -/
def imoSeqNat (m : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => m
  | n + 2 => m ^ 2 * imoSeqNat m (n + 1) - imoSeqNat m n

/-- Bidirectional Vieta-jumping sequence $(a_n)_{n \in \mathbb{Z}}$ associated to an integer $m$,
satisfying $a_0 = 0$, $a_1 = m$, and $a_{n+2} = m^2 a_{n+1} - a_n$ for all $n \in \mathbb{Z}$. -/
def imoSeq (m : ℤ) : ℤ → ℤ
  | Int.ofNat n => imoSeqNat m n
  | Int.negSucc n => -imoSeqNat m (n + 1)

/-- Evaluation `imoSeq m 0 = 0`. -/
@[simp, grind =]
theorem imoSeq_zero (m : ℤ) : imoSeq m 0 = 0 :=
  rfl

/-- Evaluation `imoSeq m 1 = m`. -/
@[simp, grind =]
theorem imoSeq_one (m : ℤ) : imoSeq m 1 = m :=
  rfl

/-- Evaluation `imoSeq m (-1) = -m`. -/
@[simp, grind =]
theorem imoSeq_neg_one (m : ℤ) : imoSeq m (-1) = -m :=
  rfl

/-- Evaluation `imoSeq m 2 = m ^ 3`. -/
@[simp, grind =]
theorem imoSeq_two (m : ℤ) : imoSeq m 2 = m ^ 3 := by
  change m ^ 2 * m - 0 = m ^ 3
  ring

/-- Evaluation `imoSeq m (-2) = -m ^ 3`. -/
@[simp, grind =]
theorem imoSeq_neg_two (m : ℤ) : imoSeq m (-2) = -m ^ 3 := by
  change -(m ^ 2 * m - 0) = -m ^ 3
  ring

/-- Evaluation `imoSeq m 3 = m ^ 5 - m`. -/
@[simp, grind =]
theorem imoSeq_three (m : ℤ) : imoSeq m 3 = m ^ 5 - m := by
  change m ^ 2 * (m ^ 2 * m - 0) - m = m ^ 5 - m
  ring

/-- Two-step linear recurrence $a_{n+2} = m^2 a_{n+1} - a_n$ for all $n \in \mathbb{Z}$. -/
theorem imoSeq_rec (m n : ℤ) : imoSeq m (n + 2) = m ^ 2 * imoSeq m (n + 1) - imoSeq m n := by
  cases n with
  | ofNat k =>
    change imoSeqNat m (k + 2) = m ^ 2 * imoSeqNat m (k + 1) - imoSeqNat m k
    rfl
  | negSucc k =>
    rcases k with _ | _ | k
    · change m = m ^ 2 * 0 - -m
      ring
    · change 0 = m ^ 2 * -m - -(m ^ 2 * m - 0)
      ring
    · change -imoSeqNat m (k + 1) = m ^ 2 * -imoSeqNat m (k + 2) - -imoSeqNat m (k + 3)
      have hrec : imoSeqNat m (k + 3) = m ^ 2 * imoSeqNat m (k + 2) - imoSeqNat m (k + 1) := rfl
      linarith

/-- Odd symmetry $a_{-n} = -a_n$ of `imoSeq m` across all integers $n \in \mathbb{Z}$. -/
theorem imoSeq_neg (m n : ℤ) : imoSeq m (-n) = -imoSeq m n := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => rfl
    | succ k => rfl
  | negSucc k =>
    change imoSeqNat m (k + 1) = - -imoSeqNat m (k + 1)
    ring

/-- Determinant identity $a_n a_{n+2} = a_{n+1}^2 - m^2$ for all $n \in \mathbb{Z}$. -/
theorem imoSeq_mul_add_two (m n : ℤ) :
    imoSeq m n * imoSeq m (n + 2) = imoSeq m (n + 1) ^ 2 - m ^ 2 := by
  have hstep :
      ∀ k : ℤ,
        imoSeq m (k + 1) * imoSeq m (k + 3) - imoSeq m (k + 2) ^ 2 =
          imoSeq m k * imoSeq m (k + 2) - imoSeq m (k + 1) ^ 2 := by
    intro k
    have hr1 : imoSeq m (k + 2) = m ^ 2 * imoSeq m (k + 1) - imoSeq m k := imoSeq_rec m k
    have hr2 : imoSeq m (k + 3) = m ^ 2 * imoSeq m (k + 2) - imoSeq m (k + 1) := by
      simpa [add_assoc] using imoSeq_rec m (k + 1)
    linear_combination imoSeq m (k + 1) * hr2 - imoSeq m (k + 2) * hr1
  suffices hdiff : ∀ k : ℤ, imoSeq m k * imoSeq m (k + 2) - imoSeq m (k + 1) ^ 2 = -m ^ 2 by
    linarith [hdiff n]
  intro k
  induction k using Int.induction_on with
  | zero => simp
  | succ i hi =>
    have hs := hstep i
    rw [show (i : ℤ) + 1 + 2 = (i : ℤ) + 3 by omega,
      show (i : ℤ) + 1 + 1 = (i : ℤ) + 2 by omega]
    linarith
  | pred i hi =>
    have hs := hstep (-(i : ℤ) - 1)
    have h1 : -(i : ℤ) - 1 + 1 = -(i : ℤ) := by omega
    have h2 : -(i : ℤ) - 1 + 2 = -(i : ℤ) + 1 := by omega
    have h3 : -(i : ℤ) - 1 + 3 = -(i : ℤ) + 2 := by omega
    rw [h1, h2, h3] at hs
    rw [h2, h1]
    linarith

/-- Consecutive terms $(a_n, a_{n+1})$ of `imoSeq m` lie on the conic $\mathcal{C}_{m^2}$. -/
theorem imoConic_imoSeq (m n : ℤ) : imoConic (m ^ 2) (imoSeq m n) (imoSeq m (n + 1)) := by
  have hdet := imoSeq_mul_add_two m n
  have hrec := imoSeq_rec m n
  rw [imoConic_iff]
  linear_combination -hdet + imoSeq m n * hrec

private def inImoSeqPair (m x y : ℤ) : Prop :=
  ∃ n : ℤ, (x = imoSeq m n ∧ y = imoSeq m (n + 1)) ∨ (x = imoSeq m (n + 2) ∧ y = imoSeq m (n + 1))

private lemma inImoSeqPair_swap {m x y : ℤ} (h : inImoSeqPair m x y) : inImoSeqPair m y x := by
  rcases h with ⟨n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · refine ⟨n - 1, Or.inr ⟨?_, ?_⟩⟩
    · congr 1
      omega
    · congr 1
      omega
  · refine ⟨n + 1, Or.inl ⟨rfl, ?_⟩⟩
    congr 1
    omega

private lemma inImoSeqPair_vietaFlat {m x y : ℤ} (h : inImoSeqPair m x y) :
    inImoSeqPair m (m ^ 2 * y - x) y := by
  rcases h with ⟨n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨n, Or.inr ⟨(imoSeq_rec m n).symm, rfl⟩⟩
  · refine ⟨n, Or.inl ⟨?_, rfl⟩⟩
    linarith [imoSeq_rec m n]

private lemma inImoSeqPair_vietaSharp {m x y : ℤ} (h : inImoSeqPair m x y) :
    inImoSeqPair m x (m ^ 2 * x - y) :=
  inImoSeqPair_swap (inImoSeqPair_vietaFlat (inImoSeqPair_swap h))

private lemma inImoSeqPair_neg {m x y : ℤ} (h : inImoSeqPair m x y) :
    inImoSeqPair m (-x) (-y) := by
  rcases h with ⟨n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · refine ⟨-n - 2, Or.inr ⟨?_, ?_⟩⟩
    · rw [show -n - 2 + 2 = -n by omega, imoSeq_neg]
    · rw [show -n - 2 + 1 = -(n + 1) by omega, imoSeq_neg]
  · refine ⟨-n - 2, Or.inl ⟨?_, ?_⟩⟩
    · rw [show -n - 2 = -(n + 2) by omega, imoSeq_neg]
    · rw [show -n - 2 + 1 = -(n + 1) by omega, imoSeq_neg]

private lemma imoConic_sq_not_opp_sign {m x y : ℤ} (hx : 0 < x) (hy : y < 0) :
    ¬ imoConic (m ^ 2) x y := by
  intro h
  rw [imoConic_iff] at h
  have hxy : 0 ≤ -x * y - 1 := by nlinarith
  have hm_term : 0 ≤ m ^ 2 * (-x * y - 1) := mul_nonneg (sq_nonneg m) hxy
  nlinarith

private lemma inImoSeqPair_of_nonneg {m x y : ℤ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (h : imoConic (m ^ 2) x y) : inImoSeqPair m x y := by
  suffices hdesc :
      ∀ s : ℕ, ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → a + b = s → imoConic (m ^ 2) a b →
        inImoSeqPair m a b by
    obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x + y)
    exact hdesc s x y hx0 hy0 hs h
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b ha0 hb0 hsum hab
    rcases eq_or_lt_of_le ha0 with rfl | ha_pos
    · rw [imoConic_iff] at hab
      have hbfac : (b - m) * (b + m) = 0 := by linarith
      rcases mul_eq_zero.mp hbfac with hbm | hbm
      · refine ⟨0, Or.inl ⟨by simp, ?_⟩⟩
        simp [sub_eq_zero.mp hbm]
      · refine ⟨-2, Or.inr ⟨by simp, ?_⟩⟩
        have hb_eq : b = -m := by linarith
        simpa using hb_eq
    · rcases eq_or_lt_of_le hb0 with rfl | hb_pos
      · rw [imoConic_iff] at hab
        have hafac : (a - m) * (a + m) = 0 := by linarith
        rcases mul_eq_zero.mp hafac with ham | ham
        · refine ⟨-1, Or.inr ⟨?_, by simp⟩⟩
          simp [sub_eq_zero.mp ham]
        · refine ⟨-1, Or.inl ⟨?_, by simp⟩⟩
          have ha_eq : a = -m := by linarith
          simpa using ha_eq
      · by_cases hdiag : a = b
        · subst hdiag
          have hm2_eq : m ^ 2 = 1 :=
            lem_imoConic_diag_eq_one (imoConic_one_le_of_pos ha_pos hb_pos hab) hab
          rw [imoConic_iff, hm2_eq] at hab
          have ha_one : a = 1 := by nlinarith
          subst ha_one
          have hm_cases : (m - 1) * (m + 1) = 0 := by linarith
          rcases mul_eq_zero.mp hm_cases with hm1 | hm_neg1
          · have hm_eq : m = 1 := by linarith
            subst hm_eq
            exact ⟨1, Or.inl ⟨by simp, by simp⟩⟩
          · have hm_eq : m = -1 := by linarith
            subst hm_eq
            exact ⟨-3, Or.inr ⟨by simp, by simp⟩⟩
        · rcases lt_or_gt_of_ne hdiag with hlt | hgt
          · obtain ⟨hb'0, hb'lt, h'⟩ := vieta_descent_lt ha_pos hlt hab
            obtain ⟨s', hs'⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ a + (m ^ 2 * a - b))
            have hmem' : inImoSeqPair m a (m ^ 2 * a - b) :=
              ih s' (by omega) a (m ^ 2 * a - b) (le_of_lt ha_pos) hb'0 hs' h'
            have hback := inImoSeqPair_vietaSharp hmem'
            simpa [sub_sub_cancel] using hback
          · obtain ⟨ha'0, ha'lt, h'⟩ := vieta_descent_lt hb_pos hgt (vietaConic_symm hab)
            obtain ⟨s', hs'⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (m ^ 2 * b - a) + b)
            have hmem' : inImoSeqPair m (m ^ 2 * b - a) b :=
              ih s' (by omega) (m ^ 2 * b - a) b ha'0 (le_of_lt hb_pos) hs' (vietaConic_symm h')
            have hback := inImoSeqPair_vietaFlat hmem'
            simpa [sub_sub_cancel] using hback

/-- Integral points $(x, y) \in \mathbb{Z}^2$ on the conic $\mathcal{C}_{m^2}$ are precisely the
pairs $(a_n, a_{n+1})$ and $(a_{n+2}, a_{n+1})$ from the bidirectional Vieta sequence
$a_n = \mathrm{imoSeq}(m, n)$. -/
theorem prop_imoConic_sq_points_iff (m x y : ℤ) :
    imoConic (m ^ 2) x y ↔
      ∃ n : ℤ,
        (x = imoSeq m n ∧ y = imoSeq m (n + 1)) ∨
          (x = imoSeq m (n + 2) ∧ y = imoSeq m (n + 1)) := by
  constructor
  · intro h
    change inImoSeqPair m x y
    rcases le_or_gt 0 x with hx0 | hx_neg
    · rcases le_or_gt 0 y with hy0 | hy_neg
      · exact inImoSeqPair_of_nonneg hx0 hy0 h
      · rcases eq_or_lt_of_le hx0 with rfl | hx_pos
        · simpa using
            inImoSeqPair_neg (inImoSeqPair_of_nonneg (le_refl 0) (by omega) (vietaConic_neg h))
        · exact False.elim (imoConic_sq_not_opp_sign hx_pos hy_neg h)
    · rcases le_or_gt y 0 with hy_nonpos | hy_pos
      · simpa using
          inImoSeqPair_neg (inImoSeqPair_of_nonneg (by omega) (by omega) (vietaConic_neg h))
      · exact False.elim (imoConic_sq_not_opp_sign hy_pos hx_neg (vietaConic_symm h))
  · rintro ⟨n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact imoConic_imoSeq m n
    · simpa [add_assoc] using vietaConic_symm (imoConic_imoSeq m (n + 1))

end Papers.arxiv_2601_15229
