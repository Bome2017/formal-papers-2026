module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomasz Kobos and Marin Varivoda, "A Complex Analogue of Spencer's Six Standard Deviations Theorem
and the Complex Banach--Mazur Distance", arXiv:2602.12868 (v1), https://arxiv.org/abs/2602.12868.
Original paper copyright (c) 2026 Tomasz Kobos and Marin Varivoda, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2602_12868/README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Toric Bodies and Nine-Point Grid Lemmas

Formalization of the definitions, covering examples, and structural lemmas from Section 4 of
Tomasz Kobos and Marin Varivoda, *A Complex Analogue of Spencer's Six
Standard Deviations Theorem and the Complex Banach--Mazur Distance* (`arXiv:2602.12868v1`).

## Main declarations

- **Torus, complex inner product, and unimodular vectors**:
  `Papers.arxiv_2602_12868.Torus2`, `Papers.arxiv_2602_12868.toricPoint`,
  `Papers.arxiv_2602_12868.toricPoint_mk`, `Papers.arxiv_2602_12868.cInner`,
  `Papers.arxiv_2602_12868.cInner_eq_inner`, `Papers.arxiv_2602_12868.norm_cInner_comm`,
  `Papers.arxiv_2602_12868.IsUnimodularVec`,
  `Papers.arxiv_2602_12868.isUnimodularVec_toricPoint`.
- **Toric bodies, nine-point grid, and type classification**:
  `Papers.arxiv_2602_12868.toricBody`, `Papers.arxiv_2602_12868.closedToricBody`,
  `Papers.arxiv_2602_12868.mem_toricBody_iff`,
  `Papers.arxiv_2602_12868.mem_closedToricBody_iff`, `Papers.arxiv_2602_12868.gridPoint`,
  `Papers.arxiv_2602_12868.toricGrid`, `Papers.arxiv_2602_12868.gridPoint_injective`,
  `Papers.arxiv_2602_12868.toricGrid_eq_signedSet`, `Papers.arxiv_2602_12868.omega3`,
  `Papers.arxiv_2602_12868.toricPoint_gridPoint`,
  `Papers.arxiv_2602_12868.IsToricBodyType`,
  `Papers.arxiv_2602_12868.exists_isToricBodyType`.
- **Closed covering examples**: `Papers.arxiv_2602_12868.closedToricBody_dft_cover`,
  `Papers.arxiv_2602_12868.closedToricBody_strip_cover`.
- **Core Section 4 lemmas**:
  - `Papers.arxiv_2602_12868.exists_atMostOne_lt_one_toricBody_subset`
  - `Papers.arxiv_2602_12868.gridPlacementPhase`,
    `Papers.arxiv_2602_12868.gridPoint_ne_zero_notMem_toricBody_gridPlacement`,
    `Papers.arxiv_2602_12868.gridPoint_zero_mem_toricBody_gridPlacement_iff`,
    `Papers.arxiv_2602_12868.toricGrid_disjoint_toricBody_gridPlacement_zero`,
    `Papers.arxiv_2602_12868.gridPoint_one_one_notMem_toricBody_gridPlacement`,
    `Papers.arxiv_2602_12868.exists_torus_shift_mul_unimodular`,
    `Papers.arxiv_2602_12868.exists_unimodular_mul_toricBody_inter_grid_card_le_one`
  - `Papers.arxiv_2602_12868.norm_one_lt_one_of_horizontal_line_subset_toricBody`
  - `Papers.arxiv_2602_12868.not_exists_angle_opposite_sign_quad_ineq`

## Source correspondence

- Section 1 (`line 108`) & Section 4 (`lines 336–417`): `Torus2`, `toricPoint`, `cInner`,
  `IsUnimodularVec`, `toricBody`, `closedToricBody`, `gridPoint`, `toricGrid`,
  `closedToricBody_dft_cover`, `closedToricBody_strip_cover`.
- Lemma (`\label{lem:blob_expansion}`, `lines 422–441`): `exists_atMostOne_lt_one_toricBody_subset`.
- Lemma (`\label{lem:grid_placement}`, `lines 446–505`):
  `exists_unimodular_mul_toricBody_inter_grid_card_le_one` and the remark on `gridPoint (0, 0)`.
- Definition (`lines 510–512`) & Lemma (`\label{lem:line}`, `lines 519–534`):
  `IsToricBodyType`, `norm_one_lt_one_of_horizontal_line_subset_toricBody`.
- Lemma (`\label{lem:trig2}`, `lines 538–577`): `not_exists_angle_opposite_sign_quad_ineq`.

## Formalization Notes

- **Remark following `\label{lem:grid_placement}` (`PaperArxiv.tex`, `arXiv:2602.12868v1`,
  `line 504`)**: The remark states that for $v = (b, u, \overline{u})$ with $b \in [0, 1]$ and
  $u = \exp(i(\arccos(b/2) - \pi/3))$, $B(v)$ contains the grid point determined by
  $(k, l) = (1, 1)$ iff $b > 0$. In fact, as proved in Case 1 (`lines 465–471`),
  $(k, l) = (1, 1)$ has squared inner-product norm identically equal to $3$ for all $b \in [0, 1]$
  (`gridPoint_one_one_notMem_toricBody_gridPlacement`). The unique candidate grid point from
  `line 453` is $(k, l) = (0, 0)$ (corresponding to $(1, 1, 1)$), for which
  `gridPoint (0, 0) ∈ toricBody ![b, u, star u] ↔ 0 < b` holds
  (`gridPoint_zero_mem_toricBody_gridPlacement_iff`), yielding
  `toricGrid_disjoint_toricBody_gridPlacement_zero` when $b = 0$.
-/

namespace Papers.arxiv_2602_12868

@[expose] public section

/-! ### Torus, Inner Product, and Unimodular Vectors -/

/-- The two-dimensional torus $\mathbb{T} = (\mathbb{R} / 2\pi \mathbb{Z})^2$. -/
abbrev Torus2 : Type := AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)

/-- Embedding of a torus point $(\theta_1, \theta_2)$ as $(1, e^{i\theta_1}, e^{i\theta_2}) \in
\mathbb{C}^3$. -/
noncomputable def toricPoint (θ : Torus2) : Fin 3 → ℂ :=
  ![1, (AddCircle.toCircle θ.1 : ℂ), (AddCircle.toCircle θ.2 : ℂ)]

theorem toricPoint_def (θ : Torus2) :
    toricPoint θ = ![1, (AddCircle.toCircle θ.1 : ℂ), (AddCircle.toCircle θ.2 : ℂ)] := rfl

@[simp, grind =] theorem toricPoint_zero (θ : Torus2) : toricPoint θ 0 = 1 := rfl
@[simp, grind =] theorem toricPoint_one (θ : Torus2) :
    toricPoint θ 1 = (AddCircle.toCircle θ.1 : ℂ) := rfl
@[simp, grind =] theorem toricPoint_two (θ : Torus2) :
    toricPoint θ 2 = (AddCircle.toCircle θ.2 : ℂ) := rfl

private lemma toCircle_addCircle_two_pi (t : ℝ) :
    AddCircle.toCircle (t : AddCircle (2 * Real.pi)) = Circle.exp t := by
  rw [AddCircle.toCircle_apply_mk, div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_mul]

/-- Evaluation of `toricPoint` at a pair of real representatives on `AddCircle (2 * Real.pi)`. -/
@[simp, grind =] theorem toricPoint_mk (t₁ t₂ : ℝ) :
    toricPoint ((t₁ : AddCircle (2 * Real.pi)), (t₂ : AddCircle (2 * Real.pi))) =
      ![1, (Circle.exp t₁ : ℂ), (Circle.exp t₂ : ℂ)] := by
  simp only [toricPoint_def, toCircle_addCircle_two_pi]

/-- Standard complex inner product $\langle x, y \rangle = \sum_j x_j \overline{y_j}$ on
$\mathbb{C}^n$, linear in the first argument and conjugate-linear in the second. -/
def cInner {n : ℕ} (x y : Fin n → ℂ) : ℂ := ∑ j, x j * star (y j)

theorem cInner_def {n : ℕ} (x y : Fin n → ℂ) : cInner x y = ∑ j, x j * star (y j) := rfl

/-- Comparison between `cInner` (linear in the first slot) and the Mathlib inner product on
`EuclideanSpace ℂ (Fin n)` (linear in the second slot). -/
theorem cInner_eq_inner {n : ℕ} (x y : Fin n → ℂ) :
    cInner x y = inner ℂ (WithLp.toLp 2 y) (WithLp.toLp 2 x) :=
  (EuclideanSpace.inner_toLp_toLp y x).symm

@[simp] theorem cInner_zero_left {n : ℕ} (y : Fin n → ℂ) : cInner 0 y = 0 := by simp [cInner]
@[simp] theorem cInner_zero_right {n : ℕ} (x : Fin n → ℂ) : cInner x 0 = 0 := by simp [cInner]
@[simp] theorem cInner_conj_symm {n : ℕ} (x y : Fin n → ℂ) : star (cInner x y) = cInner y x := by
  simp [cInner, mul_comm]

/-- Symmetry of the modulus of `cInner`. -/
theorem norm_cInner_comm {n : ℕ} (x y : Fin n → ℂ) : ‖cInner x y‖ = ‖cInner y x‖ := by
  rw [← cInner_conj_symm x y, norm_star]

/-- Predicate asserting that every coordinate of $x \in \mathbb{C}^n$ has modulus $1$. -/
def IsUnimodularVec {n : ℕ} (x : Fin n → ℂ) : Prop := ∀ j, ‖x j‖ = 1

theorem isUnimodularVec_def {n : ℕ} {x : Fin n → ℂ} :
    IsUnimodularVec x ↔ ∀ j, ‖x j‖ = 1 := Iff.rfl

@[simp, grind =] theorem isUnimodularVec_toricPoint (θ : Torus2) :
    IsUnimodularVec (toricPoint θ) := fun j ↦ by fin_cases j <;> simp

private lemma cInner_fin3 (x y : Fin 3 → ℂ) :
    cInner x y = x 0 * star (y 0) + x 1 * star (y 1) + x 2 * star (y 2) := by
  simp [cInner, Fin.sum_univ_three, add_assoc]

private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

private lemma norm_sq_add_three_eq (z₀ z₁ z₂ : ℂ) :
    ‖z₀ + z₁ + z₂‖ ^ 2 = ‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 +
      2 * (z₀ * star z₁).re + 2 * (z₀ * star z₂).re + 2 * (z₁ * star z₂).re := by
  simp only [norm_sq_eq_re_sq_add_im_sq, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

private lemma sqrt_three_lt_norm_iff_sq (z : ℂ) : √3 < ‖z‖ ↔ 3 < ‖z‖ ^ 2 :=
  ⟨fun h ↦ by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3],
    fun h ↦ by rw [← Real.sqrt_sq (norm_nonneg z)]; exact Real.sqrt_lt_sqrt (by norm_num) h⟩

private lemma sqrt_three_le_norm_iff_sq (z : ℂ) : √3 ≤ ‖z‖ ↔ 3 ≤ ‖z‖ ^ 2 :=
  ⟨fun h ↦ by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3],
    fun h ↦ by rw [← Real.sqrt_sq (norm_nonneg z)]; exact Real.sqrt_le_sqrt h⟩

/-! ### Toric Bodies, Nine-Point Grid, and Type Classification -/

/-- The open toric body centered at $a \in \mathbb{C}^3$:
$B(a) = \{\theta \in \mathbb{T} : |\langle a, \mathrm{toricPoint}(\theta) \rangle| > \sqrt{3}\}$. -/
def toricBody (a : Fin 3 → ℂ) : Set Torus2 := {θ | √3 < ‖cInner a (toricPoint θ)‖}

/-- The closed toric body centered at $a \in \mathbb{C}^3$:
$\overline{B(a)} = \{\theta \in \mathbb{T} :
|\langle a, \mathrm{toricPoint}(\theta) \rangle| \ge \sqrt{3}\}$. -/
def closedToricBody (a : Fin 3 → ℂ) : Set Torus2 := {θ | √3 ≤ ‖cInner a (toricPoint θ)‖}

theorem toricBody_def (a : Fin 3 → ℂ) :
    toricBody a = {θ | √3 < ‖cInner a (toricPoint θ)‖} := rfl

theorem closedToricBody_def (a : Fin 3 → ℂ) :
    closedToricBody a = {θ | √3 ≤ ‖cInner a (toricPoint θ)‖} := rfl

@[simp, grind =] theorem mem_toricBody_iff {a : Fin 3 → ℂ} {θ : Torus2} :
    θ ∈ toricBody a ↔ √3 < ‖cInner a (toricPoint θ)‖ := Iff.rfl

@[simp, grind =] theorem mem_closedToricBody_iff {a : Fin 3 → ℂ} {θ : Torus2} :
    θ ∈ closedToricBody a ↔ √3 ≤ ‖cInner a (toricPoint θ)‖ := Iff.rfl

theorem mem_toricBody_iff_sq {a : Fin 3 → ℂ} {θ : Torus2} :
    θ ∈ toricBody a ↔ 3 < ‖cInner a (toricPoint θ)‖ ^ 2 := sqrt_three_lt_norm_iff_sq _

theorem mem_closedToricBody_iff_sq {a : Fin 3 → ℂ} {θ : Torus2} :
    θ ∈ closedToricBody a ↔ 3 ≤ ‖cInner a (toricPoint θ)‖ ^ 2 := sqrt_three_le_norm_iff_sq _

/-- Every open toric body is contained in the corresponding closed toric body. -/
theorem toricBody_subset_closedToricBody (a : Fin 3 → ℂ) : toricBody a ⊆ closedToricBody a :=
  fun _ h ↦ mem_closedToricBody_iff.mpr (mem_toricBody_iff.mp h).le

/-- The $9$-point grid map $\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z} \to \mathbb{T}$
sending $(j, k)$ to $([2\pi j / 3], [2\pi k / 3])$. -/
noncomputable def gridPoint (p : ZMod 3 × ZMod 3) : Torus2 :=
  ((((p.1.val : ℝ) * (2 * Real.pi / 3) : ℝ) : AddCircle (2 * Real.pi)),
    (((p.2.val : ℝ) * (2 * Real.pi / 3) : ℝ) : AddCircle (2 * Real.pi)))

/-- The $9$-point grid $\mathcal{G} \subseteq \mathbb{T}$. -/
noncomputable def toricGrid : Set Torus2 := Set.range gridPoint

theorem gridPoint_def (p : ZMod 3 × ZMod 3) :
    gridPoint p = ((((p.1.val : ℝ) * (2 * Real.pi / 3) : ℝ) : AddCircle (2 * Real.pi)),
      (((p.2.val : ℝ) * (2 * Real.pi / 3) : ℝ) : AddCircle (2 * Real.pi))) := rfl

theorem toricGrid_def : toricGrid = Set.range gridPoint := rfl

@[simp, grind =] theorem mem_toricGrid_iff {θ : Torus2} :
    θ ∈ toricGrid ↔ ∃ p : ZMod 3 × ZMod 3, gridPoint p = θ := Iff.rfl

private lemma addCircle_zmod3_eq_iff {a b : ZMod 3} :
    ((a.val : ℝ) * (2 * Real.pi / 3) : AddCircle (2 * Real.pi)) =
      ((b.val : ℝ) * (2 * Real.pi / 3) : AddCircle (2 * Real.pi)) ↔ a = b := by
  have hp : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hmem : ∀ z : ZMod 3, (z.val : ℝ) * (2 * Real.pi / 3) ∈ Set.Ico 0 (0 + 2 * Real.pi) :=
    fun z ↦ ⟨by positivity, by
      have hlt : (z.val : ℝ) < 3 := by exact_mod_cast ZMod.val_lt z
      rw [zero_add]; nlinarith [Real.pi_pos]⟩
  rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem a) (hmem b),
    mul_left_inj' (by positivity : (2 * Real.pi / 3 : ℝ) ≠ 0), Nat.cast_inj]
  exact (ZMod.val_injective 3).eq_iff

/-- `gridPoint` is injective on `ZMod 3 × ZMod 3`. -/
theorem gridPoint_injective : Function.Injective gridPoint := by
  intro p q h
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  dsimp only [gridPoint] at h1 h2
  ext <;> [exact addCircle_zmod3_eq_iff.mp h1; exact addCircle_zmod3_eq_iff.mp h2]

@[simp] theorem gridPoint_inj {p q : ZMod 3 × ZMod 3} : gridPoint p = gridPoint q ↔ p = q :=
  gridPoint_injective.eq_iff

private lemma zmod3_cases (k : ZMod 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

private lemma addCircle_intCast_zmod3 (j : ℤ) :
    (((j : ZMod 3).val : ℝ) * (2 * Real.pi / 3) : AddCircle (2 * Real.pi)) =
      ((j : ℝ) * (2 * Real.pi / 3) : AddCircle (2 * Real.pi)) := by
  have hmod : ((j : ZMod 3).val : ℤ) = j % 3 := ZMod.val_intCast j
  have hdiv : (j : ℝ) = ((j / 3 : ℤ) : ℝ) * 3 + ((j % 3 : ℤ) : ℝ) := by
    have h : 3 * (j / 3) + j % 3 = j := by omega
    exact_mod_cast (by linarith only [h] : j = (j / 3) * 3 + j % 3)
  have hval : ((j : ZMod 3).val : ℝ) = ((j % 3 : ℤ) : ℝ) := by exact_mod_cast hmod
  rw [eq_comm, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine ⟨-(j / 3), ?_⟩
  rw [zsmul_eq_mul, hval, hdiv]; push_cast; ring

/-- Expression of `gridPoint` at integer coordinates $(j, k) \in \mathbb{Z}^2$. -/
theorem gridPoint_intCast (j k : ℤ) :
    gridPoint (j, k) = ((((j : ℝ) * (2 * Real.pi / 3) : ℝ) : AddCircle (2 * Real.pi)),
      (((k : ℝ) * (2 * Real.pi / 3) : ℝ) : AddCircle (2 * Real.pi))) := by
  simp only [gridPoint_def, addCircle_intCast_zmod3]

/-- Equivalence between `toricGrid` and the symmetric index set $\{ -1, 0, 1 \}^2$. -/
theorem toricGrid_eq_signedSet :
    toricGrid = {θ : Torus2 | ∃ j ∈ ({(-1 : ℤ), 0, 1} : Set ℤ), ∃ k ∈ ({(-1 : ℤ), 0, 1} : Set ℤ),
      θ = ((((j : ℝ) * (2 * Real.pi / 3) : ℝ) : AddCircle (2 * Real.pi)),
        (((k : ℝ) * (2 * Real.pi / 3) : ℝ) : AddCircle (2 * Real.pi)))} := by
  ext θ; constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    have hmem : ∀ z : ZMod 3, ∃ j ∈ ({(-1 : ℤ), 0, 1} : Set ℤ), (j : ZMod 3) = z := fun z ↦ by
      rcases zmod3_cases z with rfl | rfl | rfl <;>
        [exact ⟨0, by simp, rfl⟩; exact ⟨1, by simp, rfl⟩; exact ⟨-1, by simp, by decide⟩]
    obtain ⟨j, hj, rfl⟩ := hmem a; obtain ⟨k, hk, rfl⟩ := hmem b
    exact ⟨j, hj, k, hk, gridPoint_intCast j k⟩
  · rintro ⟨j, _, k, _, rfl⟩; exact ⟨(j, k), gridPoint_intCast j k⟩

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

/-- The primitive third root of unity $\omega = \exp(2\pi i / 3)$. -/
noncomputable def omega3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem omega3_def : omega3 = Complex.exp (2 * Real.pi * Complex.I / 3) := rfl

private lemma omega3_eq_cos_sin :
    omega3 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) + (√3 / 2 : ℝ) * Complex.I := by
  rw [omega3_def, show (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I
    by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    cos_two_pi_div_three, sin_two_pi_div_three]

@[simp] theorem omega3_re : omega3.re = -(1 / 2) := by rw [omega3_eq_cos_sin]; simp
@[simp] theorem omega3_im : omega3.im = √3 / 2 := by rw [omega3_eq_cos_sin]; simp

@[simp] theorem omega3_cube : omega3 ^ 3 = 1 := by
  rw [omega3_def, ← Complex.exp_nat_mul]; push_cast
  rw [show (3 : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by ring,
    Complex.exp_two_pi_mul_I]

/-- Vanishing of the third cyclotomic sum $1 + \omega + \omega^2 = 0$. -/
theorem one_add_omega3_add_omega3_sq : 1 + omega3 + omega3 ^ 2 = 0 := by
  rw [omega3_eq_cos_sin]; have hs3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [pow_two] <;> [nlinarith only [hs3]; ring]

@[simp] theorem star_omega3 : star omega3 = omega3 ^ 2 := by
  rw [omega3_eq_cos_sin]; have hs3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [pow_two] <;> [nlinarith only [hs3]; ring]

@[simp] theorem norm_omega3 : ‖omega3‖ = 1 := by
  rw [omega3_def, show (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I
    by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

@[simp] theorem omega3_sq_re : (omega3 ^ 2).re = -(1 / 2) := by
  rw [← star_omega3, Complex.star_def, Complex.conj_re, omega3_re]

@[simp] theorem omega3_sq_im : (omega3 ^ 2).im = -(√3 / 2) := by
  rw [← star_omega3, Complex.star_def, Complex.conj_im, omega3_im]

private lemma circle_exp_nat_mul_two_pi_div_three (k : ℕ) :
    (Circle.exp ((k : ℝ) * (2 * Real.pi / 3)) : ℂ) = omega3 ^ k := by
  rw [Circle.coe_exp, omega3_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- Evaluation of `toricPoint` at a grid point
$p \in \mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$. -/
@[simp, grind =] theorem toricPoint_gridPoint (p : ZMod 3 × ZMod 3) :
    toricPoint (gridPoint p) = ![1, omega3 ^ p.1.val, omega3 ^ p.2.val] := by
  rw [gridPoint_def, toricPoint_mk, circle_exp_nat_mul_two_pi_div_three,
    circle_exp_nat_mul_two_pi_div_three]

/-- Classification of toric bodies by minimizing coordinate modulus: $B(a)$ is of type $j$ if
$|a_j| \le |a_k|$ for all $k \in \mathrm{Fin}\, 3$. -/
def IsToricBodyType (j : Fin 3) (a : Fin 3 → ℂ) : Prop := ∀ k, ‖a j‖ ≤ ‖a k‖

theorem isToricBodyType_def (j : Fin 3) (a : Fin 3 → ℂ) :
    IsToricBodyType j a ↔ ∀ k, ‖a j‖ ≤ ‖a k‖ := Iff.rfl

/-- Every vector in $\mathbb{C}^3$ induces a toric body of some type $j \in \mathrm{Fin}\, 3$. -/
theorem exists_isToricBodyType (a : Fin 3 → ℂ) : ∃ j, IsToricBodyType j a := by
  rcases Finset.exists_min_image Finset.univ (fun j : Fin 3 ↦ ‖a j‖) ⟨0, Finset.mem_univ 0⟩ with
    ⟨j, -, hj⟩; exact ⟨j, fun k ↦ hj k (Finset.mem_univ k)⟩

/-! ### Closed Covering Examples -/

private lemma exists_fin3_re_mul_omega3_ge (z : ℂ) :
    ∃ k : Fin 3, (1 / 2 : ℝ) * ‖z‖ ≤ (z * omega3 ^ (k : ℕ)).re := by
  set x := z.re; set y := z.im; set r := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := norm_sq_eq_re_sq_add_im_sq z
  rcases le_or_gt (r / 2) x with hx | hx
  · exact ⟨0, by simp; linarith⟩
  have habs : r + x ≤ √3 * |y| := by
    have hrx : 0 ≤ r + x := by nlinarith [sq_nonneg y]
    nlinarith [show (r + x) ^ 2 ≤ (√3 * |y|) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
      nlinarith [show r ^ 2 - x ^ 2 = y ^ 2 by linarith], show 0 ≤ √3 * |y| by positivity]
  rcases le_total 0 y with hy | hy
  · refine ⟨2, ?_⟩; rw [abs_of_nonneg hy] at habs
    simp only [Fin.val_two, Complex.mul_re, omega3_sq_re, omega3_sq_im]; linarith
  · refine ⟨1, ?_⟩; rw [abs_of_nonpos hy] at habs
    simp only [Fin.val_one, pow_one, Complex.mul_re, omega3_re, omega3_im]; linarith

private lemma exists_fin3_re_mul_omega3_le (z : ℂ) :
    ∃ k : Fin 3, (z * omega3 ^ (k : ℕ)).re ≤ -(1 / 2 : ℝ) * ‖z‖ := by
  obtain ⟨k, hk⟩ := exists_fin3_re_mul_omega3_ge (-z)
  exact ⟨k, by rw [norm_neg, neg_mul, Complex.neg_re] at hk; linarith⟩

/-- The closed toric bodies centered at the rows of the $3 \times 3$ DFT matrix cover
$\mathbb{T}$. -/
theorem closedToricBody_dft_cover :
    closedToricBody ![1, 1, 1] ∪ closedToricBody ![1, omega3, omega3 ^ 2] ∪
      closedToricBody ![1, omega3 ^ 2, omega3] = Set.univ := by
  ext θ; simp only [Set.mem_union, Set.mem_univ, iff_true, mem_closedToricBody_iff_sq]
  set z₁ : ℂ := star (AddCircle.toCircle θ.1 : ℂ)
  set z₂ : ℂ := star (AddCircle.toCircle θ.2 : ℂ)
  have hparseval : ‖cInner ![1, 1, 1] (toricPoint θ)‖ ^ 2 +
      ‖cInner ![1, omega3, omega3 ^ 2] (toricPoint θ)‖ ^ 2 +
      ‖cInner ![1, omega3 ^ 2, omega3] (toricPoint θ)‖ ^ 2 = 9 := by
    simp only [cInner_fin3, toricPoint_zero, toricPoint_one, toricPoint_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, star_one, mul_one, one_mul,
      show star (AddCircle.toCircle θ.1 : ℂ) = z₁ from rfl,
      show star (AddCircle.toCircle θ.2 : ℂ) = z₂ from rfl,
      norm_sq_eq_re_sq_add_im_sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im, omega3_re, omega3_im, omega3_sq_re, omega3_sq_im]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]
    have hx₁ : z₁.re ^ 2 + z₁.im ^ 2 = 1 := by
      rw [← norm_sq_eq_re_sq_add_im_sq, show ‖z₁‖ = 1 by simp [z₁], one_pow]
    have hx₂ : z₂.re ^ 2 + z₂.im ^ 2 = 1 := by
      rw [← norm_sq_eq_re_sq_add_im_sq, show ‖z₂‖ = 1 by simp [z₂], one_pow]
    linear_combination 3 * hx₁ + 3 * hx₂
  by_contra! h; linarith

/-- The closed strip-like toric bodies centered at $(1, \omega, 0)$, $(1, \omega^2, 0)$, and
$(1, 1, 0)$ cover $\mathbb{T}$. -/
theorem closedToricBody_strip_cover :
    closedToricBody ![1, omega3, 0] ∪ closedToricBody ![1, omega3 ^ 2, 0] ∪
      closedToricBody ![1, 1, 0] = Set.univ := by
  ext θ; simp only [Set.mem_union, Set.mem_univ, iff_true, mem_closedToricBody_iff_sq]
  set z₁ : ℂ := star (AddCircle.toCircle θ.1 : ℂ)
  have hz₁ : ‖z₁‖ = 1 := by simp [z₁]
  obtain ⟨k, hk⟩ := exists_fin3_re_mul_omega3_ge z₁; rw [hz₁, mul_one] at hk
  have hnorm_sq : ∀ u : ℂ, ‖u‖ = 1 → (1 / 2 : ℝ) ≤ u.re → 3 ≤ ‖1 + u‖ ^ 2 := fun u hu hur ↦ by
    have hsq : u.re ^ 2 + u.im ^ 2 = 1 := by rw [← norm_sq_eq_re_sq_add_im_sq, hu, one_pow]
    rw [norm_sq_eq_re_sq_add_im_sq]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]; nlinarith
  have hinner : ∀ c : ℂ, cInner ![1, c, 0] (toricPoint θ) = 1 + c * z₁ := fun c ↦ by
    simp [cInner_fin3, z₁]
  fin_cases k
  · right; rw [hinner]; simpa using hnorm_sq z₁ hz₁ (by simpa using hk)
  · left; left; rw [hinner, mul_comm]
    exact hnorm_sq (z₁ * omega3) (by simp [hz₁]) (by simpa using hk)
  · left; right; rw [hinner, mul_comm]
    exact hnorm_sq (z₁ * omega3 ^ 2) (by simp [hz₁]) (by simpa using hk)

/-! ### Blob Expansion (`lem:blob_expansion`) -/

private lemma sum_fin3_eq_of_pairwise_ne {α : Type*} [AddCommMonoid α] (f : Fin 3 → α)
    {i₀ i₁ i₂ : Fin 3} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    ∑ j, f j = f i₀ + f i₁ + f i₂ := by
  fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> simp_all [Fin.sum_univ_three] <;> abel

private lemma eq_of_ne_of_ne_fin3 {j i₀ i₁ i₂ : Fin 3} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂)
    (h12 : i₁ ≠ i₂) (hj1 : j ≠ i₁) (hj2 : j ≠ i₂) : j = i₀ := by
  fin_cases j <;> fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> simp_all

private lemma exists_triple_norm_le (w : Fin 3 → ℂ) (hw1 : ∀ j, ‖w j‖ ≤ 1)
    (hwmax : ∃ j, ‖w j‖ = 1) : ∃ i₀ i₁ i₂ : Fin 3, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧
      ‖w i₀‖ ≤ ‖w i₁‖ ∧ ‖w i₁‖ ≤ 1 ∧ ‖w i₂‖ = 1 := by
  obtain ⟨i₂, hi₂⟩ := hwmax
  fin_cases i₂ <;> [rcases le_total ‖w 1‖ ‖w 2‖ with h | h;
    rcases le_total ‖w 0‖ ‖w 2‖ with h | h; rcases le_total ‖w 0‖ ‖w 1‖ with h | h]
  · exact ⟨1, 2, 0, by decide, by decide, by decide, h, hw1 2, hi₂⟩
  · exact ⟨2, 1, 0, by decide, by decide, by decide, h, hw1 1, hi₂⟩
  · exact ⟨0, 2, 1, by decide, by decide, by decide, h, hw1 2, hi₂⟩
  · exact ⟨2, 0, 1, by decide, by decide, by decide, h, hw1 0, hi₂⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, h, hw1 1, hi₂⟩
  · exact ⟨1, 0, 2, by decide, by decide, by decide, h, hw1 0, hi₂⟩

private lemma norm_sq_expand_mid_gt_three {w₀ u w₂ : ℂ} {b : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hw₀ : ‖w₀‖ ≤ b) (hu : ‖u‖ = 1) (hw₂ : ‖w₂‖ = 1)
    (hgt : 3 < ‖w₀ + (b : ℂ) * u + w₂‖ ^ 2) :
    3 < ‖w₀ + u + w₂‖ ^ 2 := by
  set A : ℝ := (w₀ * star u + w₂ * star u).re
  have hf : ∀ t : ℝ, ‖w₀ + (t : ℂ) * u + w₂‖ ^ 2 =
      t ^ 2 + 2 * A * t + (‖w₀‖ ^ 2 + 1 + 2 * (w₀ * star w₂).re) := fun t ↦ by
    rw [show w₀ + (t : ℂ) * u + w₂ = (t : ℂ) * u + w₀ + w₂ by ring, norm_sq_add_three_eq]
    have htu : ‖(t : ℂ) * u‖ ^ 2 = t ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hu, mul_one, sq_abs]
    have hmul : ∀ w : ℂ, (((t : ℂ) * u) * star w).re = t * (w * star u).re := fun w ↦ by
      rw [show ((t : ℂ) * u) * star w = (t : ℂ) * star (w * star u) by
        simp only [star_mul, star_star]; ring]; simp [Complex.conj_re]
    rw [htu, hw₂, one_pow, hmul w₀, hmul w₂]; simp only [A, Complex.add_re]; ring
  have hre_lt : (w₀ * star w₂).re < 1 := (Complex.re_le_norm _).trans_lt (by
    rw [norm_mul, norm_star, hw₂, mul_one]; exact hw₀.trans_lt hb1)
  have hbA : 0 ≤ b + A := by
    by_contra! hneg
    nlinarith [hf b, show 2 * A * b < -2 * b ^ 2 by nlinarith,
      show ‖w₀‖ ^ 2 ≤ b ^ 2 by nlinarith [norm_nonneg w₀]]
  have hmono : ‖w₀ + (b : ℂ) * u + w₂‖ ^ 2 ≤ ‖w₀ + u + w₂‖ ^ 2 := by
    rw [show w₀ + u + w₂ = w₀ + (1 : ℝ) * u + w₂ by simp, hf 1, hf b]
    nlinarith [show 0 ≤ (1 - b) * ((1 - b) + 2 * (b + A)) by nlinarith]
  linarith

/-- Every non-zero vector $a \in \mathbb{C}^3$ with $\|a\|_\infty \le 1$ has its toric body
contained in that of a vector $v$ with $\|v\|_\infty \le 1$ and at most one coordinate of modulus
strictly less than $1$. -/
theorem exists_atMostOne_lt_one_toricBody_subset {a : Fin 3 → ℂ} (ha0 : a ≠ 0)
    (ha1 : ∀ j, ‖a j‖ ≤ 1) :
    ∃ v : Fin 3 → ℂ, (∀ j, ‖v j‖ ≤ 1) ∧
      (Finset.univ.filter fun j ↦ ‖v j‖ < 1).card ≤ 1 ∧ toricBody a ⊆ toricBody v := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun j : Fin 3 ↦ ‖a j‖)
    ⟨0, Finset.mem_univ 0⟩
  set M := ‖a m‖
  have hMpos : 0 < M := by
    by_contra! hle
    exact ha0 (funext fun j ↦ norm_eq_zero.mp (le_antisymm
      ((hm j (Finset.mem_univ j)).trans hle) (norm_nonneg _)))
  let a' : Fin 3 → ℂ := fun j ↦ ((M⁻¹ : ℝ) : ℂ) * a j
  have ha'1 : ∀ j, ‖a' j‖ ≤ 1 := fun j ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hMpos.le)]
    exact (mul_le_mul_of_nonneg_left (hm j (Finset.mem_univ j)) (inv_nonneg.mpr hMpos.le)).trans_eq
      (inv_mul_cancel₀ hMpos.ne')
  have ha'max : ∃ j, ‖a' j‖ = 1 := ⟨m, by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hMpos.le)]
    exact inv_mul_cancel₀ hMpos.ne'⟩
  have ha_sub : toricBody a ⊆ toricBody a' := fun θ hθ ↦ by
    rw [mem_toricBody_iff] at hθ ⊢
    rw [show cInner a' (toricPoint θ) = ((M⁻¹ : ℝ) : ℂ) * cInner a (toricPoint θ) by
      simp [cInner, a', Finset.mul_sum, mul_assoc], norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hMpos.le)]
    nlinarith [one_le_inv₀ hMpos |>.mpr (ha1 m), Real.sqrt_nonneg 3]
  obtain ⟨i₀, i₁, i₂, h01, h02, h12, hle01, hle1, hi₂⟩ := exists_triple_norm_le a' ha'1 ha'max
  set b := ‖a' i₁‖
  rcases eq_or_lt_of_le (norm_nonneg (a' i₁)) with hb_eq | hb_pos
  · refine ⟨fun _ ↦ 1, fun _ ↦ by simp, by simp, fun θ hθ ↦ False.elim ?_⟩
    have hθ' := mem_toricBody_iff_sq.mp (ha_sub hθ)
    have ha'i0 : a' i₀ = 0 := norm_eq_zero.mp (by linarith [norm_nonneg (a' i₀)])
    have ha'i1 : a' i₁ = 0 := norm_eq_zero.mp hb_eq.symm
    have hc : cInner a' (toricPoint θ) = a' i₂ * star (toricPoint θ i₂) := by
      rw [cInner, sum_fin3_eq_of_pairwise_ne _ h01 h02 h12, ha'i0, ha'i1]; simp
    have hnorm : ‖cInner a' (toricPoint θ)‖ = 1 := by
      rw [hc, norm_mul, norm_star, hi₂, isUnimodularVec_toricPoint θ i₂, mul_one]
    rw [hnorm, one_pow] at hθ'; linarith
  rcases eq_or_lt_of_le hle1 with hb_one | hb_lt
  · refine ⟨a', ha'1, (Finset.card_le_card (t := {i₀}) fun j hj ↦ ?_).trans (by simp), ha_sub⟩
    rw [Finset.mem_filter] at hj; rw [Finset.mem_singleton]
    exact eq_of_ne_of_ne_fin3 h01 h02 h12
      (fun h ↦ by subst h; linarith [hj.2, hb_one]) (fun h ↦ by subst h; linarith [hj.2, hi₂])
  let u : ℂ := a' i₁ / (b : ℂ)
  have hu : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hb_pos.le, div_self hb_pos.ne']
  let v : Fin 3 → ℂ := Function.update a' i₁ u
  have hv1 : ∀ j, ‖v j‖ ≤ 1 := fun j ↦ by
    by_cases hj : j = i₁
    · subst hj; simp [v, hu]
    · simp [v, hj, ha'1]
  have hv_card : (Finset.univ.filter fun j ↦ ‖v j‖ < 1).card ≤ 1 := by
    refine (Finset.card_le_card (t := {i₀}) fun j hj ↦ ?_).trans (by simp)
    rw [Finset.mem_filter] at hj; rw [Finset.mem_singleton]
    exact eq_of_ne_of_ne_fin3 h01 h02 h12
      (fun h ↦ by subst h; simp [v, hu] at hj) (fun h ↦ by subst h; simp [v, h12.symm, hi₂] at hj)
  refine ⟨v, hv1, hv_card, ha_sub.trans fun θ hθ ↦ ?_⟩
  rw [mem_toricBody_iff_sq] at hθ ⊢; set x := toricPoint θ
  have hx : IsUnimodularVec x := isUnimodularVec_toricPoint θ
  have hbu : (b : ℂ) * u = a' i₁ := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hb_pos.ne')
  rw [show cInner a' x = a' i₀ * star (x i₀) + (b : ℂ) * (u * star (x i₁)) + a' i₂ * star (x i₂) by
    rw [cInner, sum_fin3_eq_of_pairwise_ne _ h01 h02 h12, ← mul_assoc, hbu]] at hθ
  rw [show cInner v x = a' i₀ * star (x i₀) + u * star (x i₁) + a' i₂ * star (x i₂) by
    rw [cInner, sum_fin3_eq_of_pairwise_ne _ h01 h02 h12]; simp [v, h01, h12.symm]]
  exact norm_sq_expand_mid_gt_three hb_pos hb_lt
    (by rw [norm_mul, norm_star, hx i₀, mul_one]; exact hle01)
    (by rw [norm_mul, norm_star, hu, hx i₁, mul_one])
    (by rw [norm_mul, norm_star, hi₂, hx i₂, mul_one]) hθ

/-! ### Grid Placement (`lem:grid_placement`) and Line 504 Remark -/

/-- The unimodular phase $u = \exp(i(\arccos(b/2) - \pi/3))$ for $b \in \mathbb{R}$
(used in grid placement for $b \in [0, 1]$). -/
noncomputable def gridPlacementPhase (b : ℝ) : ℂ :=
  Complex.exp (Complex.I * (Real.arccos (b / 2) - Real.pi / 3))

theorem gridPlacementPhase_def (b : ℝ) :
    gridPlacementPhase b = Complex.exp (Complex.I * (Real.arccos (b / 2) - Real.pi / 3)) := rfl

@[simp]
theorem norm_gridPlacementPhase (b : ℝ) : ‖gridPlacementPhase b‖ = 1 := by
  rw [gridPlacementPhase_def, show Complex.I * ((Real.arccos (b / 2) : ℂ) - (Real.pi : ℂ) / 3) =
    ((Real.arccos (b / 2) - Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma gridPlacementPhase_re_im {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (gridPlacementPhase b).re = b / 4 + (√3 / 2) * √(1 - b ^ 2 / 4) ∧
      (gridPlacementPhase b).im = (1 / 2) * √(1 - b ^ 2 / 4) - (√3 / 4) * b := by
  have hcos : Real.cos (Real.arccos (b / 2)) = b / 2 := Real.cos_arccos (by linarith) (by linarith)
  have hsin : Real.sin (Real.arccos (b / 2)) = √(1 - b ^ 2 / 4) := by
    rw [Real.sin_arccos]; ring_nf
  rw [show gridPlacementPhase b = Complex.exp (((Real.arccos (b / 2) - Real.pi / 3 : ℝ) : ℂ) *
      Complex.I) by rw [gridPlacementPhase_def]; congr 1; push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  constructor
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    rw [Real.cos_sub, hcos, hsin, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    rw [Real.sin_sub, hcos, hsin, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring

private lemma cInner_gridPlacement_norm_sq {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (p : ZMod 3 × ZMod 3) :
    (p = (0, 0) → ‖cInner ![(b : ℂ), gridPlacementPhase b, star (gridPlacementPhase b)]
        (toricPoint (gridPoint p))‖ ^ 2 =
      3 + (3 / 2 : ℝ) * b ^ 2 + 3 * b * √3 * √(1 - b ^ 2 / 4)) ∧
    ((p = (1, 1) ∨ p = (2, 2) ∨ p = (1, 0) ∨ p = (0, 2)) →
      ‖cInner ![(b : ℂ), gridPlacementPhase b, star (gridPlacementPhase b)]
        (toricPoint (gridPoint p))‖ ^ 2 = 3) ∧
    ((p = (2, 0) ∨ p = (0, 1)) →
      ‖cInner ![(b : ℂ), gridPlacementPhase b, star (gridPlacementPhase b)]
        (toricPoint (gridPoint p))‖ ^ 2 = 3 * b ^ 2) ∧
    (p = (2, 1) → ‖cInner ![(b : ℂ), gridPlacementPhase b, star (gridPlacementPhase b)]
        (toricPoint (gridPoint p))‖ ^ 2 =
      3 + (3 / 2 : ℝ) * b ^ 2 - 3 * b * √3 * √(1 - b ^ 2 / 4)) ∧
    (p = (1, 2) → ‖cInner ![(b : ℂ), gridPlacementPhase b, star (gridPlacementPhase b)]
        (toricPoint (gridPoint p))‖ ^ 2 = 0) := by
  obtain ⟨hre, him⟩ := gridPlacementPhase_re_im hb0 hb1
  have hs3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsb : (√(1 - b ^ 2 / 4)) ^ 2 = 1 - b ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
  have h4 : ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 := fun x ↦ by ring
  have h3 : ∀ x : ℝ, x ^ 3 = x * x ^ 2 := fun x ↦ by ring
  have homega4 : star (omega3 ^ 2) = omega3 := by
    rw [star_pow, star_omega3, show (omega3 ^ 2) ^ 2 = omega3 ^ 3 * omega3 by ring,
      omega3_cube, one_mul]
  revert hre him hsb; generalize √(1 - b ^ 2 / 4) = sb; intro hre him hsb
  rcases p with ⟨k, l⟩
  rcases zmod3_cases k with rfl | rfl | rfl <;> rcases zmod3_cases l with rfl | rfl | rfl <;>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;> first
    | (exfalso; revert h; decide)
    | (simp only [toricPoint_gridPoint, cInner_fin3, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, ZMod.val_zero, ZMod.val_one, show (2 : ZMod 3).val = 2 by decide,
          pow_zero, pow_one, star_one, star_omega3, homega4, mul_one, norm_sq_eq_re_sq_add_im_sq,
          Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, omega3_re,
          omega3_im, omega3_sq_re, omega3_sq_im, hre, him];
       ring_nf; (repeat rw [h4]); (repeat rw [h3]); (repeat rw [hs3]); (repeat rw [hsb]); ring)

/-- For $b \in [0, 1]$ and $u = \mathrm{gridPlacementPhase}(b)$, no grid point other than
$(0, 0)$ lies in the open toric body $B(b, u, \overline{u})$. -/
theorem gridPoint_ne_zero_notMem_toricBody_gridPlacement {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1)
    {p : ZMod 3 × ZMod 3} (hp : p ≠ (0, 0)) :
    gridPoint p ∉ toricBody ![(b : ℂ), gridPlacementPhase b, star (gridPlacementPhase b)] := by
  rw [mem_toricBody_iff_sq, not_lt]
  have hcases := cInner_gridPlacement_norm_sq hb.1 hb.2 p
  have hb2 : b ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
  rcases p with ⟨k, l⟩
  rcases zmod3_cases k with rfl | rfl | rfl <;> rcases zmod3_cases l with rfl | rfl | rfl
  · exact absurd rfl hp
  · rw [hcases.2.2.1 (Or.inr rfl)]; linarith
  · rw [hcases.2.1 (Or.inr (Or.inr (Or.inr rfl)))]
  · rw [hcases.2.1 (Or.inr (Or.inr (Or.inl rfl)))]
  · rw [hcases.2.1 (Or.inl rfl)]
  · rw [hcases.2.2.2.2 rfl]; norm_num
  · rw [hcases.2.2.1 (Or.inl rfl)]; linarith
  · rw [hcases.2.2.2.1 rfl]
    nlinarith [hb.1, show b ≤ 2 * √3 * √(1 - b ^ 2 / 4) by
      nlinarith [show b ^ 2 ≤ (2 * √3 * √(1 - b ^ 2 / 4)) ^ 2 by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt (by nlinarith [hb.1, hb.2])]; nlinarith,
        show 0 ≤ √3 * √(1 - b ^ 2 / 4) by positivity]]
  · rw [hcases.2.1 (Or.inr (Or.inl rfl))]

/-- Repaired grid-point membership remark: for $b \in [0, 1]$ and
$u = \mathrm{gridPlacementPhase}(b)$, the grid point $(0, 0)$ belongs to $B(b, u, \overline{u})$
if and only if $b > 0$. -/
theorem gridPoint_zero_mem_toricBody_gridPlacement_iff {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    gridPoint (0, 0) ∈
        toricBody ![(b : ℂ), gridPlacementPhase b, star (gridPlacementPhase b)] ↔ 0 < b := by
  rw [mem_toricBody_iff_sq, (cInner_gridPlacement_norm_sq hb.1 hb.2 (0, 0)).1 rfl]
  refine ⟨fun h ↦ by by_contra! hle; rw [le_antisymm hle hb.1] at h; norm_num at h,
    fun hbpos ↦ by nlinarith [show 0 ≤ 3 * b * √3 * √(1 - b ^ 2 / 4) by positivity]⟩

/-- When $b = 0$, the open toric body $B(0, \mathrm{gridPlacementPhase}(0),
\overline{\mathrm{gridPlacementPhase}(0)})$ contains no point of the $9$-point grid
$\mathcal{G}$. -/
theorem toricGrid_disjoint_toricBody_gridPlacement_zero :
    Disjoint toricGrid
      (toricBody ![(0 : ℂ), gridPlacementPhase 0, star (gridPlacementPhase 0)]) := by
  rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hp
  rcases eq_or_ne p (0, 0) with rfl | hne
  · exact lt_irrefl 0 ((gridPoint_zero_mem_toricBody_gridPlacement_iff ⟨le_rfl, zero_le_one⟩).mp hp)
  · exact gridPoint_ne_zero_notMem_toricBody_gridPlacement ⟨le_rfl, zero_le_one⟩ hne hp

/-- For every $b \in [0, 1]$, the grid point $(1, 1)$ lies outside the open toric body
$B(b, \mathrm{gridPlacementPhase}(b), \overline{\mathrm{gridPlacementPhase}(b)})$ (its squared
inner-product norm is identically $3$), showing why the boundary remark applies to $(0, 0)$
rather than $(1, 1)$. -/
theorem gridPoint_one_one_notMem_toricBody_gridPlacement {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    gridPoint (1, 1) ∉
      toricBody ![(b : ℂ), gridPlacementPhase b, star (gridPlacementPhase b)] :=
  gridPoint_ne_zero_notMem_toricBody_gridPlacement hb (by decide)

/-- Componentwise multiplication by a unimodular vector $x \in \mathbb{C}^3$ translates an open
toric body on $\mathbb{T}$ by a torus shift $\varphi$. -/
theorem exists_torus_shift_mul_unimodular {x : Fin 3 → ℂ} (hx : IsUnimodularVec x) :
    ∃ φ : Torus2, ∀ (a : Fin 3 → ℂ) (θ : Torus2),
      θ ∈ toricBody (fun j ↦ a j * x j) ↔ θ + φ ∈ toricBody a := by
  obtain ⟨t₁, ht₁⟩ := Circle.exp_surjective
    ⟨x 0 * star (x 1), mem_sphere_zero_iff_norm.mpr (by simp [hx 0, hx 1])⟩
  obtain ⟨t₂, ht₂⟩ := Circle.exp_surjective
    ⟨x 0 * star (x 2), mem_sphere_zero_iff_norm.mpr (by simp [hx 0, hx 2])⟩
  let φ : Torus2 := ((t₁ : AddCircle (2 * Real.pi)), (t₂ : AddCircle (2 * Real.pi)))
  refine ⟨φ, fun a θ ↦ ?_⟩
  have h1 : (AddCircle.toCircle (θ.1 + φ.1) : ℂ) = (AddCircle.toCircle θ.1 : ℂ) *
      (x 0 * star (x 1)) := by
    rw [AddCircle.toCircle_add, Circle.coe_mul, toCircle_addCircle_two_pi t₁,
      congrArg Subtype.val ht₁]
  have h2 : (AddCircle.toCircle (θ.2 + φ.2) : ℂ) = (AddCircle.toCircle θ.2 : ℂ) *
      (x 0 * star (x 2)) := by
    rw [AddCircle.toCircle_add, Circle.coe_mul, toCircle_addCircle_two_pi t₂,
      congrArg Subtype.val ht₂]
  have hstar0 : x 0 * star (x 0) = 1 := by rw [Complex.star_def, Complex.mul_conj', hx 0]; norm_num
  have hc : cInner (fun j ↦ a j * x j) (toricPoint θ) = x 0 * cInner a (toricPoint (θ + φ)) := by
    rw [cInner_fin3, cInner_fin3]
    simp only [toricPoint_zero, toricPoint_one, toricPoint_two, Prod.fst_add, Prod.snd_add,
      h1, h2, star_one, star_mul, star_star]
    linear_combination -a 1 * x 1 * star (AddCircle.toCircle θ.1 : ℂ) * hstar0 -
      a 2 * x 2 * star (AddCircle.toCircle θ.2 : ℂ) * hstar0
  rw [mem_toricBody_iff, mem_toricBody_iff, hc, norm_mul, hx 0, one_mul]

private lemma toricBody_mul_unimodular_subset {a v x : Fin 3 → ℂ} (hx : IsUnimodularVec x)
    (hsub : toricBody a ⊆ toricBody v) :
    toricBody (fun j ↦ a j * x j) ⊆ toricBody (fun j ↦ v j * x j) := by
  obtain ⟨φ, hφ⟩ := exists_torus_shift_mul_unimodular hx
  exact fun θ hθ ↦ (hφ v θ).mpr (hsub ((hφ a θ).mp hθ))

private def gridEquivSwap01 : ZMod 3 × ZMod 3 ≃ ZMod 3 × ZMod 3 where
  toFun p := (-p.1, p.2 - p.1)
  invFun p := (-p.1, p.2 - p.1)
  left_inv p := by ext <;> ring
  right_inv p := by ext <;> ring

private def gridEquivSwap02 : ZMod 3 × ZMod 3 ≃ ZMod 3 × ZMod 3 where
  toFun p := (-p.2, p.1 - p.2)
  invFun p := (p.2 - p.1, -p.1)
  left_inv p := by ext <;> ring
  right_inv p := by ext <;> ring

private lemma omega3_zmod_pow_add (a b : ZMod 3) :
    omega3 ^ (a + b).val = omega3 ^ a.val * omega3 ^ b.val := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl <;>
    simp only [zero_add, add_zero, ZMod.val_zero, ZMod.val_one,
      show (2 : ZMod 3).val = 2 by decide, show ((1 : ZMod 3) + 1).val = 2 by decide,
      show ((1 : ZMod 3) + 2).val = 0 by decide, show ((2 : ZMod 3) + 1).val = 0 by decide,
      show ((2 : ZMod 3) + 2).val = 1 by decide, pow_zero, pow_one, mul_one, one_mul] <;>
    first | (ring; done) | rw [← pow_succ', omega3_cube] | rw [← pow_succ, omega3_cube] |
      rw [← pow_add, show (2 + 2 : ℕ) = 3 + 1 by rfl, pow_add, omega3_cube, one_mul, pow_one]

private lemma star_omega3_zmod_pow (a : ZMod 3) : star (omega3 ^ a.val) = omega3 ^ (-a).val := by
  rcases zmod3_cases a with rfl | rfl | rfl
  · simp
  · simp [ZMod.val_one, show (-(1 : ZMod 3)).val = 2 by decide]
  · simp only [show (2 : ZMod 3).val = 2 by decide, show (-(2 : ZMod 3)).val = 1 by decide,
      pow_one, star_pow, star_omega3]
    rw [← pow_mul, show (2 * 2 : ℕ) = 3 + 1 by rfl, pow_add, omega3_cube, one_mul, pow_one]

private lemma omega3_zmod_pow_sub (a b : ZMod 3) :
    omega3 ^ a.val * star (omega3 ^ b.val) = star (omega3 ^ (b - a).val) := by
  rw [star_omega3_zmod_pow, star_omega3_zmod_pow, ← omega3_zmod_pow_add]; congr 2; ring

private lemma omega3_zmod_mul_star_self (a : ZMod 3) :
    omega3 ^ a.val * star (omega3 ^ a.val) = 1 := by
  rw [star_omega3_zmod_pow, ← omega3_zmod_pow_add, add_neg_cancel, ZMod.val_zero, pow_zero]

private lemma star_omega3_zmod_pow_neg (a : ZMod 3) :
    star (omega3 ^ (-a).val) = omega3 ^ a.val := by rw [star_omega3_zmod_pow, neg_neg]

private lemma norm_omega3_pow_mul (c : ZMod 3) (z : ℂ) : ‖omega3 ^ c.val * z‖ = ‖z‖ := by
  rw [norm_mul, norm_pow, norm_omega3, one_pow, one_mul]

private lemma norm_cInner_swap01 (b u : ℂ) (p : ZMod 3 × ZMod 3) :
    ‖cInner ![u, b, star u] (toricPoint (gridPoint p))‖ =
      ‖cInner ![b, u, star u] (toricPoint (gridPoint (gridEquivSwap01 p)))‖ := by
  rw [← norm_omega3_pow_mul p.1]; congr 1
  simp only [toricPoint_gridPoint, cInner_fin3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, star_one, mul_one, gridEquivSwap01, Equiv.coe_fn_mk]
  calc omega3 ^ p.1.val * (u + b * star (omega3 ^ p.1.val) + star u * star (omega3 ^ p.2.val))
      = b * (omega3 ^ p.1.val * star (omega3 ^ p.1.val)) + u * omega3 ^ p.1.val +
          star u * (omega3 ^ p.1.val * star (omega3 ^ p.2.val)) := by ring
    _ = b + u * star (omega3 ^ (-p.1).val) + star u * star (omega3 ^ (p.2 - p.1).val) := by
        rw [omega3_zmod_mul_star_self, mul_one, star_omega3_zmod_pow_neg, omega3_zmod_pow_sub]

private lemma norm_cInner_swap02 (b u : ℂ) (p : ZMod 3 × ZMod 3) :
    ‖cInner ![u, star u, b] (toricPoint (gridPoint p))‖ =
      ‖cInner ![b, u, star u] (toricPoint (gridPoint (gridEquivSwap02 p)))‖ := by
  rw [← norm_omega3_pow_mul p.2]; congr 1
  simp only [toricPoint_gridPoint, cInner_fin3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, star_one, mul_one, gridEquivSwap02, Equiv.coe_fn_mk]
  calc omega3 ^ p.2.val * (u + star u * star (omega3 ^ p.1.val) + b * star (omega3 ^ p.2.val))
      = b * (omega3 ^ p.2.val * star (omega3 ^ p.2.val)) + u * omega3 ^ p.2.val +
          star u * (omega3 ^ p.2.val * star (omega3 ^ p.1.val)) := by ring
    _ = b + u * star (omega3 ^ (-p.2).val) + star u * star (omega3 ^ (p.1 - p.2).val) := by
        rw [omega3_zmod_mul_star_self, mul_one, star_omega3_zmod_pow_neg, omega3_zmod_pow_sub]

private lemma grid_filter_card_le_one_of_perm {a v x target std : Fin 3 → ℂ}
    (hx : IsUnimodularVec x) (ha_sub : toricBody a ⊆ toricBody v)
    (hvx : (fun j ↦ v j * x j) = target) (e : ZMod 3 × ZMod 3 ≃ ZMod 3 × ZMod 3)
    (hnorm : ∀ p, ‖cInner target (toricPoint (gridPoint p))‖ =
      ‖cInner std (toricPoint (gridPoint (e p)))‖)
    (hstd : (@Finset.filter _ (fun p : ZMod 3 × ZMod 3 ↦ gridPoint p ∈ toricBody std)
      (Classical.decPred _) Finset.univ).card ≤ 1) :
    (@Finset.filter _ (fun p : ZMod 3 × ZMod 3 ↦ gridPoint p ∈ toricBody (fun j ↦ a j * x j))
      (Classical.decPred _) Finset.univ).card ≤ 1 := by
  classical
  refine (Finset.card_le_card (t := @Finset.filter _ (fun p : ZMod 3 × ZMod 3 ↦
      gridPoint p ∈ toricBody target) (Classical.decPred _) Finset.univ) fun p hp ↦ by
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, hvx ▸ toricBody_mul_unimodular_subset hx ha_sub hp.2⟩).trans ?_
  exact (Finset.card_le_card_of_injOn e
    (fun p hp ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_toricBody_iff] at hp ⊢
      rwa [← hnorm])
    fun _ _ _ _ h ↦ e.injective h).trans hstd

private lemma exists_unimodular_of_norm_one_pair {v t : Fin 3 → ℂ} {j₀ : Fin 3}
    (ht0 : t j₀ = (‖v j₀‖ : ℂ)) (ht_norm : ∀ k ≠ j₀, ‖t k‖ = 1)
    (hv_norm : ∀ k ≠ j₀, ‖v k‖ = 1) :
    ∃ x : Fin 3 → ℂ, IsUnimodularVec x ∧ (fun j ↦ v j * x j) = t := by
  classical
  refine ⟨fun j ↦ if j = j₀ then (if v j = 0 then 1 else (‖v j‖ : ℂ) / v j) else t j / v j,
    fun j ↦ ?_, funext fun j ↦ ?_⟩
  · dsimp only; split_ifs with hj hv
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hv)]
    · rw [norm_div, ht_norm j hj, hv_norm j hj, div_one]
  · dsimp only; split_ifs with hj hv
    · subst hj; rw [hv, zero_mul, ht0, hv, norm_zero, Complex.ofReal_zero]
    · subst hj; rw [mul_div_cancel₀ _ hv, ht0]
    · exact mul_div_cancel₀ _ (norm_ne_zero_iff.mp (by rw [hv_norm j hj]; exact one_ne_zero))

/-- For every non-zero $a \in \mathbb{C}^3$ with $\|a\|_\infty \le 1$, there exists a unimodular
vector $x \in \mathbb{C}^3$ such that the open toric body $B(a_1 x_1, a_2 x_2, a_3 x_3)$ contains
at most one point of the $9$-point grid $\mathcal{G}$. -/
theorem exists_unimodular_mul_toricBody_inter_grid_card_le_one {a : Fin 3 → ℂ} (ha0 : a ≠ 0)
    (ha1 : ∀ j, ‖a j‖ ≤ 1) :
    ∃ x : Fin 3 → ℂ, IsUnimodularVec x ∧
      (@Finset.filter _ (fun p : ZMod 3 × ZMod 3 ↦ gridPoint p ∈ toricBody (fun j ↦ a j * x j))
        (Classical.decPred _) Finset.univ).card ≤ 1 := by
  classical
  obtain ⟨v, hv1, hv_card, ha_sub⟩ := exists_atMostOne_lt_one_toricBody_subset ha0 ha1
  have hj₀ : ∃ j₀ : Fin 3, ∀ k ≠ j₀, ‖v k‖ = 1 := by
    let s := Finset.univ.filter fun j : Fin 3 ↦ ‖v j‖ < 1
    rcases Finset.eq_empty_or_nonempty s with hemp | ⟨j₀, hj₀mem⟩
    · refine ⟨0, fun k _ ↦ le_antisymm (hv1 k) ?_⟩
      simpa [s] using show k ∉ s from hemp ▸ Finset.notMem_empty k
    · refine ⟨j₀, fun k hk ↦ le_antisymm (hv1 k) ?_⟩
      simpa [s] using show k ∉ s from fun hks ↦ hk (Finset.card_le_one.mp hv_card k hks j₀ hj₀mem)
  obtain ⟨j₀, hj₀⟩ := hj₀; set b := ‖v j₀‖; set u := gridPlacementPhase b
  have hb : b ∈ Set.Icc (0 : ℝ) 1 := ⟨norm_nonneg _, hv1 j₀⟩
  have hu : ‖u‖ = 1 := norm_gridPlacementPhase b
  have hstd : (@Finset.filter _
      (fun p : ZMod 3 × ZMod 3 ↦ gridPoint p ∈ toricBody ![(b : ℂ), u, star u])
      (Classical.decPred _) Finset.univ).card ≤ 1 :=
    (Finset.card_le_card (t := {(0, 0)}) fun p hp ↦ by
      rw [Finset.mem_filter] at hp; rw [Finset.mem_singleton]
      by_contra hne; exact gridPoint_ne_zero_notMem_toricBody_gridPlacement hb hne hp.2).trans
      (by simp)
  fin_cases j₀
  · obtain ⟨x, hx, hvx⟩ := exists_unimodular_of_norm_one_pair (v := v) (t := ![(b : ℂ), u, star u])
      (j₀ := 0) rfl (fun k hk ↦ by fin_cases k <;> first | contradiction | simp [hu]) hj₀
    exact ⟨x, hx, grid_filter_card_le_one_of_perm hx ha_sub hvx (Equiv.refl _) (fun _ ↦ rfl) hstd⟩
  · obtain ⟨x, hx, hvx⟩ := exists_unimodular_of_norm_one_pair (v := v) (t := ![u, (b : ℂ), star u])
      (j₀ := 1) rfl (fun k hk ↦ by fin_cases k <;> first | contradiction | simp [hu]) hj₀
    exact ⟨x, hx, grid_filter_card_le_one_of_perm hx ha_sub hvx gridEquivSwap01
      (norm_cInner_swap01 (b : ℂ) u) hstd⟩
  · obtain ⟨x, hx, hvx⟩ := exists_unimodular_of_norm_one_pair (v := v) (t := ![u, star u, (b : ℂ)])
      (j₀ := 2) rfl (fun k hk ↦ by fin_cases k <;> first | contradiction | simp [hu]) hj₀
    exact ⟨x, hx, grid_filter_card_le_one_of_perm hx ha_sub hvx gridEquivSwap02
      (norm_cInner_swap02 (b : ℂ) u) hstd⟩

/-! ### Horizontal Line Constraint (`lem:line`) -/

/-- If $\|a\|_\infty \le 1$ and the open toric body $B(a)$ contains the three horizontal grid points
$(0, 0)$, $(1, 0)$, and $(2, 0)$, then $|a_1| < 1$ (in zero-indexed `Fin 3` coordinates,
corresponding to $|a_2| < 1$ in $1$-based coordinates). -/
theorem norm_one_lt_one_of_horizontal_line_subset_toricBody {a : Fin 3 → ℂ}
    (ha1 : ∀ j, ‖a j‖ ≤ 1)
    (hmem : gridPoint (0, 0) ∈ toricBody a ∧
      gridPoint (1, 0) ∈ toricBody a ∧ gridPoint (2, 0) ∈ toricBody a) :
    ‖a 1‖ < 1 := by
  by_contra! hge
  have ha1eq : ‖a 1‖ = 1 := le_antisymm (ha1 1) hge
  set z : ℂ := a 0 + a 2
  have hzle : ‖z‖ ≤ 2 := (norm_add_le _ _).trans (by linarith [ha1 0, ha1 2])
  obtain ⟨k, hk⟩ := exists_fin3_re_mul_omega3_le (z * star (a 1))
  rw [norm_mul, norm_star, ha1eq, mul_one] at hk
  have hgrid : gridPoint ((k.val : ZMod 3), 0) ∈ toricBody a := by
    fin_cases k <;> [exact hmem.1; exact hmem.2.1; exact hmem.2.2]
  rw [mem_toricBody_iff_sq] at hgrid
  rw [show cInner a (toricPoint (gridPoint ((k.val : ZMod 3), 0))) =
      z + a 1 * star (omega3 ^ (k : ℕ)) by
    simp only [cInner_fin3, toricPoint_gridPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ZMod.val_zero, pow_zero, star_one, mul_one, z]
    rw [show ((k.val : ZMod 3)).val = (k : ℕ) by fin_cases k <;> decide]; ring] at hgrid
  have hsum2 := norm_sq_add_three_eq z (a 1 * star (omega3 ^ (k : ℕ))) 0
  simp only [add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    star_zero, mul_zero, Complex.zero_re] at hsum2
  rw [hsum2, show ‖a 1 * star (omega3 ^ (k : ℕ))‖ ^ 2 = 1 by simp [ha1eq],
    show z * star (a 1 * star (omega3 ^ (k : ℕ))) = z * star (a 1) * omega3 ^ (k : ℕ) by
      rw [star_mul, star_star]; ring] at hgrid
  nlinarith [norm_nonneg z, show 0 ≤ (2 - ‖z‖) * (‖z‖ + 1) by nlinarith [norm_nonneg z]]

/-! ### Trigonometric Sign Obstruction (`lem:trig2`) -/

private lemma not_exists_angle_nonneg_nonpos_quad_ineq {b r : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hr0 : 1 / 2 ≤ r) (hr1 : r ≤ 1)
    {γ : ℝ} (hx0 : 0 ≤ Real.cos γ) (hy0 : Real.cos (γ - 2 * Real.pi / 3) ≤ 0)
    (hxq : 3 < 4 * Real.cos γ ^ 2 + 4 * b * r * Real.cos γ + b ^ 2)
    (hyq : 3 < 4 * Real.cos (γ - 2 * Real.pi / 3) ^ 2 +
      4 * b * r * Real.cos (γ - 2 * Real.pi / 3) + b ^ 2) : False := by
  set x := Real.cos γ; set s := Real.sin γ; set y := Real.cos (γ - 2 * Real.pi / 3)
  set D := (r ^ 2 - 1) * b ^ 2 + 3
  have hDge : (9 / 4 : ℝ) ≤ D := by
    dsimp only [D]
    nlinarith only [show 0 ≤ (3 / 4 : ℝ) * (1 - b ^ 2) by nlinarith only [hb0, hb1],
      show -(3 / 4 : ℝ) ≤ r ^ 2 - 1 by nlinarith only [hr0, hr1], sq_nonneg b]
  have hsqrtD : (3 / 2 : ℝ) ≤ √D := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_le_sqrt (by linarith only [hDge])
  have hDsq : (√D) ^ 2 = D := Real.sq_sqrt (by linarith only [hDge])
  set A := (-b * r + √D) / 2; set B := (-b * r - √D) / 2
  have hbr0 : 0 ≤ b * r := by positivity
  have hbr1 : b * r ≤ 1 := by nlinarith only [hb0, hb1, hr0, hr1]
  have hfactor : ∀ t : ℝ, 4 * t ^ 2 + 4 * b * r * t + b ^ 2 - 3 = 4 * (t - A) * (t - B) :=
    fun t ↦ by
      rw [show 4 * (t - A) * (t - B) =
        4 * t ^ 2 + 4 * b * r * t + (b * r) ^ 2 - (√D) ^ 2 by dsimp only [A, B]; ring, hDsq]
      dsimp only [D]; ring
  have hxA : A < x := by
    nlinarith only [show 0 < 4 * (x - A) * (x - B) by rw [← hfactor x]; linarith only [hxq],
      show 0 < x - B by dsimp only [B]; linarith only [hx0, hbr0, hsqrtD]]
  have hyB : y < B := by
    nlinarith only [show 0 < 4 * (y - A) * (y - B) by rw [← hfactor y]; linarith only [hyq],
      show y - A < 0 by dsimp only [A]; linarith only [hy0, hbr1, hsqrtD]]
  have hbr_lt : 4 * b * r < 1 + b ^ 2 := by
    have hlt1 : √D < 2 - b * r := by
      have hBgt : -1 < B := lt_of_le_of_lt (Real.neg_one_le_cos _) hyB
      dsimp only [B] at hBgt; linarith only [hBgt]
    have hsq : D < (2 - b * r) ^ 2 := by
      rw [← hDsq]; nlinarith only [hlt1, hbr1, Real.sqrt_nonneg D]
    have hrb : r ^ 2 * b ^ 2 ≤ b ^ 2 := by
      nlinarith only [show r ^ 2 ≤ 1 by nlinarith only [hr0, hr1], sq_nonneg b]
    dsimp only [D] at hsq; linarith only [hsq, hrb]
  have h1A : (1 / 2 : ℝ) < A := by
    have hlt : (1 + b * r) ^ 2 < D := by
      dsimp only [D]; nlinarith only [hbr_lt, show 3 * b ^ 2 ≤ 3 by nlinarith only [hb0, hb1],
        sq_nonneg b]
    have hlt' : 1 + b * r < √D := by
      rw [← hDsq] at hlt; nlinarith only [hlt, hbr0, Real.sqrt_nonneg D]
    dsimp only [A]; linarith only [hlt']
  have hxle1 : x ≤ 1 := Real.cos_le_one γ
  have h1A2 : 0 < 1 - A ^ 2 := by nlinarith only [h1A, show A < 1 from lt_of_lt_of_le hxA hxle1]
  have hs3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hAsq : (√(1 - A ^ 2)) ^ 2 = 1 - A ^ 2 := Real.sq_sqrt h1A2.le
  have hxsq : (√(1 - x ^ 2)) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith only [hx0, hxle1])
  have hB_le : B ≤ -A / 2 - (√3 / 2) * √(1 - A ^ 2) := by
    have hsq_le : 3 * (1 - A ^ 2) ≤ (-A - 2 * B) ^ 2 := by
      have h4id : (-A - 2 * B) ^ 2 - 3 * (1 - A ^ 2) = 4 * (A ^ 2 + A * B + B ^ 2) - 3 := by ring
      have hcalc : 4 * (A ^ 2 + A * B + B ^ 2) - 3 = b ^ 2 * (4 * r ^ 2 - 1) := by
        rw [show 4 * (A ^ 2 + A * B + B ^ 2) - 3 = 3 * (b * r) ^ 2 + (√D) ^ 2 - 3 by
          dsimp only [A, B]; ring, hDsq]; dsimp only [D]; ring
      linarith only [h4id, hcalc, show 0 ≤ b ^ 2 * (4 * r ^ 2 - 1) by
        nlinarith only [sq_nonneg b, show 0 ≤ 4 * r ^ 2 - 1 by nlinarith only [hr0]]]
    nlinarith only [show (√3 * √(1 - A ^ 2)) ^ 2 ≤ (-A - 2 * B) ^ 2 by
      rw [mul_pow, hs3, hAsq]; exact hsq_le,
      show 0 ≤ -A - 2 * B by dsimp only [A, B]; linarith only [hbr0, Real.sqrt_nonneg D],
      Real.sqrt_nonneg 3, Real.sqrt_nonneg (1 - A ^ 2)]
  have hmono_lt : -A / 2 - (√3 / 2) * √(1 - A ^ 2) < -x / 2 - (√3 / 2) * √(1 - x ^ 2) := by
    have hbd : ∀ z : ℝ, 1 / 2 < z → z ≤ 1 → √(1 - z ^ 2) < √3 / 2 := fun z hz1 hz2 ↦ by
      nlinarith only [show (√(1 - z ^ 2)) ^ 2 < (√3 / 2) ^ 2 by
        rw [Real.sq_sqrt (by nlinarith only [hz1, hz2]),
          show (√3 / 2) ^ 2 = 3 / 4 by rw [div_pow, hs3]; norm_num]; nlinarith only [hz1, hz2],
        Real.sqrt_nonneg 3, Real.sqrt_nonneg (1 - z ^ 2)]
    have hsum_lt : √(1 - A ^ 2) + √(1 - x ^ 2) < √3 * (x + A) := by
      have h3 : √3 < √3 * (x + A) := by
        nlinarith only [show 1 < x + A by linarith only [h1A, hxA],
          Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
      linarith only [hbd A h1A (lt_of_lt_of_le hxA hxle1).le, hbd x (h1A.trans hxA) hxle1, h3]
    have hmul_lt : (x - A) * (√(1 - A ^ 2) + √(1 - x ^ 2)) <
        √3 * (√(1 - A ^ 2) - √(1 - x ^ 2)) * (√(1 - A ^ 2) + √(1 - x ^ 2)) := by
      rw [show √3 * (√(1 - A ^ 2) - √(1 - x ^ 2)) * (√(1 - A ^ 2) + √(1 - x ^ 2)) =
        √3 * ((√(1 - A ^ 2)) ^ 2 - (√(1 - x ^ 2)) ^ 2) by ring, hAsq, hxsq,
        show (1 - A ^ 2) - (1 - x ^ 2) = (x - A) * (x + A) by ring]
      nlinarith only [hsum_lt, show 0 < x - A by linarith only [hxA]]
    nlinarith only [hmul_lt, show 0 < √(1 - A ^ 2) + √(1 - x ^ 2) by
      linarith only [Real.sqrt_pos.mpr h1A2, Real.sqrt_nonneg (1 - x ^ 2)]]
  have hy_ge : -x / 2 - (√3 / 2) * √(1 - x ^ 2) ≤ y := by
    rw [show y = -(x / 2) + (√3 / 2) * s by
      simp only [y, x, s]; rw [Real.cos_sub, cos_two_pi_div_three, sin_two_pi_div_three]; ring]
    nlinarith only [show -√(1 - x ^ 2) ≤ s by
      nlinarith only [show s ^ 2 = (√(1 - x ^ 2)) ^ 2 by
        rw [hxsq]; linarith only [Real.sin_sq_add_cos_sq γ], Real.sqrt_nonneg (1 - x ^ 2)],
      show 0 ≤ √3 / 2 by positivity]
  linarith only [hyB, hB_le, hmono_lt, hy_ge]

/-- For $b \in [0, 1]$ and $r \in [-1, 1] \setminus (-1/2, 1/2)$, there is no angle
$\gamma \in \mathbb{R}$ such that $\cos \gamma$ and $\cos(\gamma - 2\pi/3)$ have opposite signs
and both satisfy $4 t^2 + 4 b r t + b^2 > 3$. -/
theorem not_exists_angle_opposite_sign_quad_ineq {b r : ℝ}
    (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (-1 : ℝ) 1 \ Set.Ioo (-1 / 2) (1 / 2)) :
    ¬ ∃ γ : ℝ, Real.cos γ * Real.cos (γ - 2 * Real.pi / 3) ≤ 0 ∧
      3 < 4 * Real.cos γ ^ 2 + 4 * b * r * Real.cos γ + b ^ 2 ∧
      3 < 4 * Real.cos (γ - 2 * Real.pi / 3) ^ 2 +
        4 * b * r * Real.cos (γ - 2 * Real.pi / 3) + b ^ 2 := by
  rintro ⟨γ, hsign, hxq, hyq⟩
  obtain ⟨⟨hrneg1, hr1⟩, hnot⟩ := hr
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
  have hpos_r : ∀ {r' : ℝ} (hr'0 : 1 / 2 ≤ r') (hr'1 : r' ≤ 1) {γ' : ℝ},
      Real.cos γ' * Real.cos (γ' - 2 * Real.pi / 3) ≤ 0 →
      3 < 4 * Real.cos γ' ^ 2 + 4 * b * r' * Real.cos γ' + b ^ 2 →
      3 < 4 * Real.cos (γ' - 2 * Real.pi / 3) ^ 2 +
        4 * b * r' * Real.cos (γ' - 2 * Real.pi / 3) + b ^ 2 → False := by
    intro r' hr'0 hr'1 γ' hs' hx' hy'
    rcases mul_nonpos_iff.mp hs' with ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩
    · exact not_exists_angle_nonneg_nonpos_quad_ineq hb.1 hb.2 hr'0 hr'1 hx0 hy0 hx' hy'
    · exact not_exists_angle_nonneg_nonpos_quad_ineq hb.1 hb.2 hr'0 hr'1
        (γ := 2 * Real.pi / 3 - γ')
        (by rwa [show 2 * Real.pi / 3 - γ' = -(γ' - 2 * Real.pi / 3) by ring, Real.cos_neg])
        (by rwa [show 2 * Real.pi / 3 - γ' - 2 * Real.pi / 3 = -γ' by ring, Real.cos_neg])
        (by rwa [show 2 * Real.pi / 3 - γ' = -(γ' - 2 * Real.pi / 3) by ring, Real.cos_neg])
        (by rwa [show 2 * Real.pi / 3 - γ' - 2 * Real.pi / 3 = -γ' by ring, Real.cos_neg])
  rcases hnot with hr_le | hr_ge
  · refine hpos_r (r' := -r) (by linarith) (by linarith) (γ' := γ + Real.pi)
      (by rw [Real.cos_add_pi, show γ + Real.pi - 2 * Real.pi / 3 =
        γ - 2 * Real.pi / 3 + Real.pi by ring, Real.cos_add_pi]; nlinarith)
      (by rw [Real.cos_add_pi]; linarith)
      (by rw [show γ + Real.pi - 2 * Real.pi / 3 = γ - 2 * Real.pi / 3 + Real.pi by ring,
        Real.cos_add_pi]; linarith)
  · exact hpos_r hr_ge hr1 hsign hxq hyq

end

end Papers.arxiv_2602_12868
