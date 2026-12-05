module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg N. German, "On the spectrum of
   Diophantine exponents of lattices", arXiv:2603.06016, https://arxiv.org/abs/2603.06016.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2603_06016.HyperbolicMinima

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Planar Continued-Fraction Lattices and Regular Spectrum Construction

Formalizes the planar lattices
$\Gamma_{\theta, \eta} = \begin{pmatrix} \theta & -1 \\ 1 & \eta \end{pmatrix} \mathbb{Z}^2$, a
self-contained continued-fraction continuant and Lagrange optimality engine, Construction A
realizing prescribed regular Diophantine exponents $\omega(\Gamma_{\theta, \theta}) = \beta / 2$
for all $\beta \ge 0$, and the $\beta = 0$ counterexample refuting
$\omega(\Gamma_{\theta, \theta}) = (\beta - 1) / 2$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_06016.planarBasisEquiv`, `Papers.arxiv_2603_06016.planarLattice`: the
  linear automorphism and full-rank planar lattice $\Gamma_{\theta, \eta} \subseteq \mathbb{R}^2$.
* `Papers.arxiv_2603_06016.cfNum`, `Papers.arxiv_2603_06016.cfDen`,
  `Papers.arxiv_2603_06016.cfReal`: continuants and continued-fraction limit for integer partial
  quotient sequences, with sharp convergent error bounds and unimodular Lagrange optimality.
* `Papers.arxiv_2603_06016.regularCFDigits`, `Papers.arxiv_2603_06016.regularCFReal`,
  `Papers.arxiv_2603_06016.diophantineExponent_planarLattice_regularCFReal`,
  `Papers.arxiv_2603_06016.diophantineExponent_planarLattice_regularCFReal_zero_ne`: Construction
  A realizing $\omega(\Gamma_{\theta, \theta}) = \beta / 2$ for all $\beta \ge 0$, together with
  the $\beta = 0$ counterexample to $(\beta - 1) / 2$.

## Source correspondence

* Section 1, Theorem 1, dimension $d = 2$ input
  construction, lines 206--219 of Oleg N. German, *On the spectrum of Diophantine exponents of
  lattices*, `arXiv:2603.06016v1`.
* Section 7, planar lattice $\Gamma_{\theta, \eta}$ and Construction A,
  lines 1068--1076 and 1100--1108.

## Formalization Notes

* In Section 7, line 1107 of `arXiv:2603.06016v1`, for $a_0 = 1$ and
  $a_{k+1} = \lfloor q_k^\beta \rfloor + 1$ ($\beta \ge 0$), the regular Diophantine exponent of
  $\Gamma_{\theta, \theta}$ under Definition 1 ($\Pi(\mathbf{x}) = |x_1 x_2|^{1/2}$) is
  $\omega(\Gamma_{\theta, \theta}) = \beta / 2$ rather than $(\beta - 1) / 2$; at $\beta = 0$ the
  formula $(\beta - 1) / 2 = -1 / 2$ violates Minkowski's bound $\omega(\Lambda) \ge 0$, as
  witnessed by `diophantineExponent_planarLattice_regularCFReal_zero_ne`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2603_06016

/-! ### Planar norm, geometric mean helpers, and lattice $\Gamma_{\theta, \eta}$ -/

theorem norm_fin_two (x : Fin 2 → ℝ) : ‖x‖ = max |x 0| |x 1| := by
  refine le_antisymm ?_ (max_le (by simpa using norm_le_pi_norm x 0)
    (by simpa using norm_le_pi_norm x 1))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  fin_cases i <;> simp

theorem coordGeomMean_fin_two (x : Fin 2 → ℝ) :
    coordGeomMean x = (|x 0| * |x 1|) ^ ((1 : ℝ) / 2) := by
  rw [coordGeomMean_def, Fin.prod_univ_two]
  norm_num

theorem coordGeomMean_fin_two_le_iff {x y : Fin 2 → ℝ} :
    coordGeomMean x ≤ coordGeomMean y ↔ |x 0| * |x 1| ≤ |y 0| * |y 1| := by
  rw [coordGeomMean_fin_two, coordGeomMean_fin_two]
  exact Real.rpow_le_rpow_iff (by positivity) (by positivity) (by positivity)

theorem coordGeomMean_fin_two_lt_iff {x y : Fin 2 → ℝ} :
    coordGeomMean x < coordGeomMean y ↔ |x 0| * |x 1| < |y 0| * |y 1| := by
  rw [coordGeomMean_fin_two, coordGeomMean_fin_two]
  exact Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by positivity)

/-- The linear automorphism of $\mathbb{R}^2$ given by the matrix
$\begin{pmatrix} \theta & -1 \\ 1 & \eta \end{pmatrix}$ when $\theta \eta + 1 \ne 0$. -/
noncomputable def planarBasisEquiv (θ η : ℝ) (hdet : θ * η + 1 ≠ 0) :
    (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun z := ![θ * z 0 - z 1, z 0 + η * z 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  invFun w := ![(η * w 0 + w 1) / (θ * η + 1), (-w 0 + θ * w 1) / (θ * η + 1)]
  left_inv z := by
    ext i; fin_cases i
    · change (η * (θ * z 0 - z 1) + (z 0 + η * z 1)) / (θ * η + 1) = z 0
      rw [div_eq_iff hdet]; ring
    · change (-(θ * z 0 - z 1) + θ * (z 0 + η * z 1)) / (θ * η + 1) = z 1
      rw [div_eq_iff hdet]; ring
  right_inv w := by
    ext i; fin_cases i
    · change θ * ((η * w 0 + w 1) / (θ * η + 1)) - (-w 0 + θ * w 1) / (θ * η + 1) = w 0
      field_simp [hdet]; ring
    · change (η * w 0 + w 1) / (θ * η + 1) + η * ((-w 0 + θ * w 1) / (θ * η + 1)) = w 1
      rw [← mul_div_assoc, ← add_div, div_eq_iff hdet]; ring

theorem planarBasisEquiv_def (θ η : ℝ) (hdet : θ * η + 1 ≠ 0) (z : Fin 2 → ℝ) :
    planarBasisEquiv θ η hdet z = ![θ * z 0 - z 1, z 0 + η * z 1] := rfl

@[simp, grind =]
theorem planarBasisEquiv_apply (θ η : ℝ) (hdet : θ * η + 1 ≠ 0) (z : Fin 2 → ℝ) :
    planarBasisEquiv θ η hdet z = ![θ * z 0 - z 1, z 0 + η * z 1] := rfl

/-- The planar lattice
$\Gamma_{\theta, \eta} = \begin{pmatrix} \theta & -1 \\ 1 & \eta \end{pmatrix} \mathbb{Z}^2$
spanned over $\mathbb{Z}$ by $(\theta, 1)$ and $(-1, \eta)$. -/
noncomputable def planarLattice (θ η : ℝ) : Submodule ℤ (Fin 2 → ℝ) :=
  Submodule.span ℤ {![θ, (1 : ℝ)], ![(-1 : ℝ), η]}

theorem planarLattice_def (θ η : ℝ) :
    planarLattice θ η = Submodule.span ℤ {![θ, (1 : ℝ)], ![(-1 : ℝ), η]} := rfl

/-- Whenever $\theta \eta + 1 \ne 0$, `planarLattice θ η` equals the $\mathbb{Z}$-span of the
basis obtained by mapping the standard basis of $\mathbb{R}^2$ via `planarBasisEquiv`. -/
theorem planarLattice_eq_span_range_map_basis (θ η : ℝ) (hdet : θ * η + 1 ≠ 0) :
    planarLattice θ η =
      Submodule.span ℤ (Set.range ((Pi.basisFun ℝ (Fin 2)).map (planarBasisEquiv θ η hdet))) := by
  rw [planarLattice_def]
  congr 1
  ext v
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Module.Basis.map_apply,
    planarBasisEquiv_apply]
  constructor
  · rintro (rfl | rfl)
    · refine ⟨0, ?_⟩; ext i; fin_cases i <;> simp
    · refine ⟨1, ?_⟩; ext i; fin_cases i <;> simp
  · rintro ⟨i, rfl⟩
    fin_cases i
    · left; ext j; fin_cases j <;> simp
    · right; ext j; fin_cases j <;> simp

private theorem discreteTopology_of_eq {L₁ L₂ : Submodule ℤ (Fin 2 → ℝ)}
    [d₁ : DiscreteTopology L₁] (heq : L₁ = L₂) : DiscreteTopology L₂ := by
  subst heq; exact d₁

private theorem isZLattice_of_eq {L₁ L₂ : Submodule ℤ (Fin 2 → ℝ)}
    [DiscreteTopology L₁] [DiscreteTopology L₂] [h₁ : IsZLattice ℝ L₁]
    (heq : L₁ = L₂) : IsZLattice ℝ L₂ := by
  subst heq; exact h₁

/-- When $\theta \eta + 1 \ne 0$, $\Gamma_{\theta, \eta}$ is discrete in $\mathbb{R}^2$. -/
theorem planarLattice_discreteTopology {θ η : ℝ} (hdet : θ * η + 1 ≠ 0) :
    DiscreteTopology (planarLattice θ η) :=
  discreteTopology_of_eq (planarLattice_eq_span_range_map_basis θ η hdet).symm

/-- When $\theta \eta + 1 \ne 0$, $\Gamma_{\theta, \eta}$ is a full-rank $\mathbb{Z}$-lattice in
$\mathbb{R}^2$. -/
theorem planarLattice_isZLattice {θ η : ℝ} (hdet : θ * η + 1 ≠ 0) :
    let _ := planarLattice_discreteTopology hdet
    IsZLattice ℝ (planarLattice θ η) := by
  let _ := planarLattice_discreteTopology hdet
  exact isZLattice_of_eq (planarLattice_eq_span_range_map_basis θ η hdet).symm

instance instDiscreteTopologyPlanarLatticeSelf (θ : ℝ) :
    DiscreteTopology (planarLattice θ θ) :=
  planarLattice_discreteTopology (by nlinarith)

instance instIsZLatticePlanarLatticeSelf (θ : ℝ) :
    IsZLattice ℝ (planarLattice θ θ) :=
  planarLattice_isZLattice (by nlinarith)

/-- Explicit integer-coordinate characterization of membership in $\Gamma_{\theta, \eta}$. -/
@[simp, grind =]
theorem mem_planarLattice_iff {θ η : ℝ} {x : Fin 2 → ℝ} :
    x ∈ planarLattice θ η ↔ ∃ u v : ℤ, x = ![(u : ℝ) * θ - v, (u : ℝ) + η * v] := by
  rw [planarLattice_def, Submodule.mem_span_pair]
  constructor
  · rintro ⟨u, v, rfl⟩
    refine ⟨u, v, ?_⟩
    ext i; fin_cases i <;> simp [zsmul_eq_mul] <;> ring
  · rintro ⟨u, v, rfl⟩
    refine ⟨u, v, ?_⟩
    ext i; fin_cases i <;> simp [zsmul_eq_mul] <;> ring

theorem int_eq_zero_of_abs_cast_lt_one {z : ℤ} (h : |(z : ℝ)| < 1) : z = 0 := by
  rw [abs_lt] at h
  have h1 : (-1 : ℤ) < z := by exact_mod_cast h.1
  have h2 : z < (1 : ℤ) := by exact_mod_cast h.2
  omega

theorem vec_planarLattice_eq_zero_iff {θ η : ℝ} (hdet : θ * η + 1 ≠ 0) {u v : ℤ} :
    (![(u : ℝ) * θ - v, (u : ℝ) + η * v] : Fin 2 → ℝ) = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have h0 : (u : ℝ) * θ - v = 0 := by simpa using congrFun h 0
    have h1 : (u : ℝ) + η * v = 0 := by simpa using congrFun h 1
    have hu : (u : ℝ) * (θ * η + 1) = 0 := by linear_combination η * h0 + h1
    have hv : (v : ℝ) * (θ * η + 1) = 0 := by linear_combination -h0 + θ * h1
    have hu0 : (u : ℝ) = 0 := (mul_eq_zero.mp hu).resolve_right hdet
    have hv0 : (v : ℝ) = 0 := (mul_eq_zero.mp hv).resolve_right hdet
    exact ⟨Int.cast_eq_zero.mp hu0, Int.cast_eq_zero.mp hv0⟩
  · rintro ⟨rfl, rfl⟩
    ext i; fin_cases i <;> simp

theorem not_both_coords_lt_half {θ η : ℝ} (hθ1 : 1 < θ) (hθ2 : θ < 2)
    (hη1 : 1 < η) (hη2 : η < 2) {u v : ℤ} (huv : ¬ (u = 0 ∧ v = 0)) :
    ¬ (|(u : ℝ) * θ - v| < 1 / 2 ∧ |(u : ℝ) + η * v| < 1 / 2) := by
  rintro ⟨h0, h1⟩
  rw [abs_lt] at h0 h1
  have hdet_gt : 2 < θ * η + 1 := by nlinarith
  have hdet_pos : 0 < θ * η + 1 := by linarith
  have hu_abs : |(u : ℝ)| * (θ * η + 1) < 3 / 2 := by
    have heq : (u : ℝ) * (θ * η + 1) = η * ((u : ℝ) * θ - v) + ((u : ℝ) + η * v) := by ring
    have habs : |(u : ℝ) * (θ * η + 1)| < 3 / 2 := by
      rw [heq, abs_lt]; constructor <;> nlinarith
    rwa [abs_mul, abs_of_pos hdet_pos] at habs
  have hv_abs : |(v : ℝ)| * (θ * η + 1) < 3 / 2 := by
    have heq : (v : ℝ) * (θ * η + 1) = -((u : ℝ) * θ - v) + θ * ((u : ℝ) + η * v) := by ring
    have habs : |(v : ℝ) * (θ * η + 1)| < 3 / 2 := by
      rw [heq, abs_lt]; constructor <;> nlinarith
    rwa [abs_mul, abs_of_pos hdet_pos] at habs
  have hu_lt1 : |(u : ℝ)| < 1 := by nlinarith [abs_nonneg (u : ℝ)]
  have hv_lt1 : |(v : ℝ)| < 1 := by nlinarith [abs_nonneg (v : ℝ)]
  exact huv ⟨int_eq_zero_of_abs_cast_lt_one hu_lt1, int_eq_zero_of_abs_cast_lt_one hv_lt1⟩

/-! ### Self-contained continued-fraction continuant and Lagrange optimality engine -/

/-- Adjacent continuant pair $(p_{k-1}, p_k)$ for the integer partial quotient sequence $a$. -/
def cfNumStep (a : ℕ → ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, a 0)
  | k + 1 =>
    let p := cfNumStep a k
    (p.2, a (k + 1) * p.2 + p.1)

/-- Adjacent continuant pair $(q_{k-1}, q_k)$ for the integer partial quotient sequence $a$. -/
def cfDenStep (a : ℕ → ℤ) : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | k + 1 =>
    let q := cfDenStep a k
    (q.2, a (k + 1) * q.2 + q.1)

/-- Numerator continuant $p_k$ of the integer partial quotient sequence $a$. -/
def cfNum (a : ℕ → ℤ) (k : ℕ) : ℤ := (cfNumStep a k).2

/-- Denominator continuant $q_k$ of the integer partial quotient sequence $a$. -/
def cfDen (a : ℕ → ℤ) (k : ℕ) : ℤ := (cfDenStep a k).2

@[simp]
theorem cfNum_zero (a : ℕ → ℤ) : cfNum a 0 = a 0 := rfl

@[simp]
theorem cfDen_zero (a : ℕ → ℤ) : cfDen a 0 = 1 := rfl

@[simp]
theorem cfNum_one (a : ℕ → ℤ) : cfNum a 1 = a 1 * a 0 + 1 := rfl

@[simp]
theorem cfDen_one (a : ℕ → ℤ) : cfDen a 1 = a 1 := by
  change a 1 * 1 + 0 = a 1; ring

theorem cfNum_add_two (a : ℕ → ℤ) (k : ℕ) :
    cfNum a (k + 2) = a (k + 2) * cfNum a (k + 1) + cfNum a k := rfl

theorem cfDen_add_two (a : ℕ → ℤ) (k : ℕ) :
    cfDen a (k + 2) = a (k + 2) * cfDen a (k + 1) + cfDen a k := rfl

theorem cfNumStep_fst_succ (a : ℕ → ℤ) (k : ℕ) :
    (cfNumStep a (k + 1)).1 = cfNum a k := rfl

theorem cfDenStep_fst_succ (a : ℕ → ℤ) (k : ℕ) :
    (cfDenStep a (k + 1)).1 = cfDen a k := rfl

theorem cfDen_nonneg_pair {a : ℕ → ℤ} (ha : ∀ k, 1 ≤ k → 2 ≤ a k) (k : ℕ) :
    0 ≤ (cfDenStep a k).1 ∧ 1 ≤ cfDen a k := by
  induction k with
  | zero => simp [cfDenStep, cfDen]
  | succ k ih =>
    have hak : 2 ≤ a (k + 1) := ha (k + 1) (Nat.succ_pos k)
    refine ⟨by rw [cfDenStep_fst_succ]; linarith [ih.2], ?_⟩
    change 1 ≤ a (k + 1) * (cfDenStep a k).2 + (cfDenStep a k).1
    have hcur : 1 ≤ (cfDenStep a k).2 := ih.2
    nlinarith [ih.1]

theorem cfDen_pos {a : ℕ → ℤ} (ha : ∀ k, 1 ≤ k → 2 ≤ a k) (k : ℕ) :
    1 ≤ cfDen a k := (cfDen_nonneg_pair ha k).2

theorem cfDen_cast_pos {a : ℕ → ℤ} (ha : ∀ k, 1 ≤ k → 2 ≤ a k) (k : ℕ) :
    (0 : ℝ) < cfDen a k := by
  exact_mod_cast lt_of_lt_of_le zero_lt_one (cfDen_pos ha k)

theorem two_mul_cfDen_le_succ {a : ℕ → ℤ} (ha : ∀ k, 1 ≤ k → 2 ≤ a k) (k : ℕ) :
    2 * cfDen a k ≤ cfDen a (k + 1) := by
  have hak : 2 ≤ a (k + 1) := ha (k + 1) (Nat.succ_pos k)
  have hprev : 0 ≤ (cfDenStep a k).1 := (cfDen_nonneg_pair ha k).1
  have hcur : 1 ≤ (cfDenStep a k).2 := cfDen_pos ha k
  change 2 * (cfDenStep a k).2 ≤ a (k + 1) * (cfDenStep a k).2 + (cfDenStep a k).1
  nlinarith

theorem cfDen_strictMono {a : ℕ → ℤ} (ha : ∀ k, 1 ≤ k → 2 ≤ a k) :
    StrictMono (cfDen a) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have h1 := cfDen_pos ha k
    have h2 := two_mul_cfDen_le_succ ha k
    omega

theorem two_pow_le_cfDen {a : ℕ → ℤ} (ha : ∀ k, 1 ≤ k → 2 ≤ a k) (k : ℕ) :
    (2 : ℤ) ^ k ≤ cfDen a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 := two_mul_cfDen_le_succ ha k
    rw [pow_succ']
    linarith

theorem tendsto_cfDen_atTop {a : ℕ → ℤ} (ha : ∀ k, 1 ≤ k → 2 ≤ a k) :
    Tendsto (fun k : ℕ ↦ (cfDen a k : ℝ)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun k : ℕ ↦ ?_)
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  exact_mod_cast two_pow_le_cfDen ha k

theorem cfNum_bounds {a : ℕ → ℤ} (ha0 : a 0 = 1) (ha : ∀ k, 1 ≤ k → 2 ≤ a k) :
    ∀ k : ℕ, cfDen a k ≤ cfNum a k ∧ cfNum a k < 2 * cfDen a k
  | 0 => by simp [ha0]
  | 1 => by
    have ha1 : 2 ≤ a 1 := ha 1 le_rfl
    simp only [cfDen_one, cfNum_one, ha0, mul_one]
    omega
  | k + 2 => by
    obtain ⟨hlo1, hhi1⟩ := cfNum_bounds ha0 ha (k + 1)
    obtain ⟨hlo0, hhi0⟩ := cfNum_bounds ha0 ha k
    have hak : 2 ≤ a (k + 2) := ha (k + 2) (by omega)
    rw [cfNum_add_two, cfDen_add_two]
    constructor <;> nlinarith

theorem cfNum_mul_cfDen_sub (a : ℕ → ℤ) (k : ℕ) :
    cfNum a (k + 1) * cfDen a k - cfNum a k * cfDen a (k + 1) = (-1 : ℤ) ^ k := by
  induction k with
  | zero => simp; ring
  | succ k ih =>
    rw [cfNum_add_two, cfDen_add_two, pow_succ]
    linear_combination -ih

theorem cfNum_add_two_mul_cfDen_sub (a : ℕ → ℤ) (k : ℕ) :
    cfNum a (k + 2) * cfDen a k - cfNum a k * cfDen a (k + 2) =
      a (k + 2) * (-1 : ℤ) ^ k := by
  rw [cfNum_add_two, cfDen_add_two]
  linear_combination a (k + 2) * cfNum_mul_cfDen_sub a k

/-- The $k$-th continued-fraction convergent $p_k / q_k \in \mathbb{R}$. -/
noncomputable def cfConv (a : ℕ → ℤ) (k : ℕ) : ℝ :=
  (cfNum a k : ℝ) / (cfDen a k : ℝ)

theorem cfConv_succ_sub {a : ℕ → ℤ} (ha : ∀ k, 1 ≤ k → 2 ≤ a k) (k : ℕ) :
    cfConv a (k + 1) - cfConv a k =
      (-1 : ℝ) ^ k / ((cfDen a k : ℝ) * (cfDen a (k + 1) : ℝ)) := by
  have hqk : (cfDen a k : ℝ) ≠ 0 := (cfDen_cast_pos ha k).ne'
  have hqk1 : (cfDen a (k + 1) : ℝ) ≠ 0 := (cfDen_cast_pos ha (k + 1)).ne'
  have hdet : (cfNum a (k + 1) : ℝ) * cfDen a k - cfNum a k * cfDen a (k + 1) = (-1 : ℝ) ^ k := by
    exact_mod_cast cfNum_mul_cfDen_sub a k
  dsimp [cfConv]
  rw [div_sub_div _ _ hqk1 hqk]
  congr 1
  · linarith
  · ring

theorem cfConv_add_two_sub {a : ℕ → ℤ} (ha : ∀ k, 1 ≤ k → 2 ≤ a k) (k : ℕ) :
    cfConv a (k + 2) - cfConv a k =
      (a (k + 2) : ℝ) * (-1 : ℝ) ^ k / ((cfDen a k : ℝ) * (cfDen a (k + 2) : ℝ)) := by
  have hqk : (cfDen a k : ℝ) ≠ 0 := (cfDen_cast_pos ha k).ne'
  have hqk2 : (cfDen a (k + 2) : ℝ) ≠ 0 := (cfDen_cast_pos ha (k + 2)).ne'
  have hdet : (cfNum a (k + 2) : ℝ) * cfDen a k - cfNum a k * cfDen a (k + 2) =
      (a (k + 2) : ℝ) * (-1 : ℝ) ^ k := by
    exact_mod_cast cfNum_add_two_mul_cfDen_sub a k
  dsimp [cfConv]
  rw [div_sub_div _ _ hqk2 hqk]
  congr 1
  · linarith
  · ring

theorem cfConv_even_strictMono {a : ℕ → ℤ} (ha : ∀ k, 1 ≤ k → 2 ≤ a k) :
    StrictMono (fun m : ℕ ↦ cfConv a (2 * m)) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  have hsub := cfConv_add_two_sub ha (2 * m)
  have hak : (2 : ℝ) ≤ a (2 * m + 2) := by exact_mod_cast ha (2 * m + 2) (by omega)
  have hq0 := cfDen_cast_pos ha (2 * m)
  have hq2 := cfDen_cast_pos ha (2 * m + 2)
  have hpow : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by ring⟩
  have hpos : 0 < cfConv a (2 * m + 2) - cfConv a (2 * m) := by
    rw [hsub, hpow, mul_one]
    positivity
  change cfConv a (2 * m) < cfConv a (2 * m + 2)
  linarith

theorem cfConv_odd_strictAnti {a : ℕ → ℤ} (ha : ∀ k, 1 ≤ k → 2 ≤ a k) :
    StrictAnti (fun m : ℕ ↦ cfConv a (2 * m + 1)) := by
  refine strictAnti_nat_of_succ_lt fun m ↦ ?_
  have hsub := cfConv_add_two_sub ha (2 * m + 1)
  have hak : (2 : ℝ) ≤ a (2 * m + 3) := by exact_mod_cast ha (2 * m + 3) (by omega)
  have hq1 := cfDen_cast_pos ha (2 * m + 1)
  have hq3 := cfDen_cast_pos ha (2 * m + 3)
  have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
  have hneg : cfConv a (2 * m + 3) - cfConv a (2 * m + 1) < 0 := by
    rw [hsub, hpow]
    have : 0 < (a (2 * m + 3) : ℝ) / ((cfDen a (2 * m + 1) : ℝ) * cfDen a (2 * m + 3)) := by
      positivity
    linarith [show (a (2 * m + 3) : ℝ) * -1 /
        ((cfDen a (2 * m + 1) : ℝ) * cfDen a (2 * m + 3)) =
      -((a (2 * m + 3) : ℝ) / ((cfDen a (2 * m + 1) : ℝ) * cfDen a (2 * m + 3))) by ring]
  change cfConv a (2 * m + 3) < cfConv a (2 * m + 1)
  linarith

theorem cfConv_even_lt_odd {a : ℕ → ℤ} (ha : ∀ k, 1 ≤ k → 2 ≤ a k) (m n : ℕ) :
    cfConv a (2 * m) < cfConv a (2 * n + 1) := by
  let M := max m n
  have hm : cfConv a (2 * m) ≤ cfConv a (2 * M) :=
    (cfConv_even_strictMono ha).monotone (le_max_left m n)
  have hn : cfConv a (2 * M + 1) ≤ cfConv a (2 * n + 1) :=
    (cfConv_odd_strictAnti ha).antitone (le_max_right m n)
  have hstep := cfConv_succ_sub ha (2 * M)
  have hpow : (-1 : ℝ) ^ (2 * M) = 1 := Even.neg_one_pow ⟨M, by ring⟩
  have hq0 := cfDen_cast_pos ha (2 * M)
  have hq1 := cfDen_cast_pos ha (2 * M + 1)
  have hpos : 0 < cfConv a (2 * M + 1) - cfConv a (2 * M) := by
    rw [hstep, hpow]; positivity
  linarith

/-- The continued-fraction real number $\theta = [a_0; a_1, a_2, \ldots]$ defined as the limit of
its convergents $p_k / q_k$. -/
noncomputable def cfReal (a : ℕ → ℤ) : ℝ :=
  limUnder Filter.atTop (cfConv a)

theorem tendsto_cfConv_cfReal {a : ℕ → ℤ} (ha : ∀ k, 1 ≤ k → 2 ≤ a k) :
    Tendsto (cfConv a) Filter.atTop (𝓝 (cfReal a)) ∧
      (∀ m : ℕ, cfConv a (2 * m) < cfReal a) ∧
      (∀ n : ℕ, cfReal a < cfConv a (2 * n + 1)) := by
  let f : ℕ → ℝ := fun m ↦ cfConv a (2 * m)
  have hbdd : BddAbove (Set.range f) := by
    refine ⟨cfConv a 1, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact (cfConv_even_lt_odd ha m 0).le
  let L : ℝ := ⨆ m : ℕ, f m
  have hf_tendsto : Tendsto f Filter.atTop (𝓝 L) :=
    tendsto_atTop_ciSup (cfConv_even_strictMono ha).monotone hbdd
  have hL_gt_even : ∀ m : ℕ, cfConv a (2 * m) < L := fun m ↦
    lt_of_lt_of_le (cfConv_even_strictMono ha (Nat.lt_succ_self m)) (le_ciSup hbdd (m + 1))
  have hL_le_odd : ∀ n : ℕ, L ≤ cfConv a (2 * n + 1) := fun n ↦
    ciSup_le fun m ↦ (cfConv_even_lt_odd ha m n).le
  have hL_lt_odd : ∀ n : ℕ, L < cfConv a (2 * n + 1) := fun n ↦
    lt_of_le_of_lt (hL_le_odd (n + 1)) (cfConv_odd_strictAnti ha (Nat.lt_succ_self n))
  have hdiff_zero : Tendsto (fun m : ℕ ↦ cfConv a (2 * m + 1) - cfConv a (2 * m))
      Filter.atTop (𝓝 0) := by
    have hq_tendsto : Tendsto (fun m : ℕ ↦ (cfDen a (2 * m) : ℝ) * cfDen a (2 * m + 1))
        Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun m ↦ ?_)
        ((tendsto_cfDen_atTop ha).comp (tendsto_id.const_mul_atTop' zero_lt_two))
      dsimp only [Function.comp_apply, id_eq]
      have h1 : (1 : ℝ) ≤ cfDen a (2 * m + 1) := by exact_mod_cast cfDen_pos ha (2 * m + 1)
      have h0 : (0 : ℝ) ≤ cfDen a (2 * m) := (cfDen_cast_pos ha (2 * m)).le
      nlinarith
    have heq : (fun m : ℕ ↦ cfConv a (2 * m + 1) - cfConv a (2 * m)) =
        fun m : ℕ ↦ ((cfDen a (2 * m) : ℝ) * cfDen a (2 * m + 1))⁻¹ := by
      ext m
      rw [cfConv_succ_sub ha (2 * m), Even.neg_one_pow ⟨m, by ring⟩, one_div]
    rw [heq]
    exact tendsto_inv_atTop_zero.comp hq_tendsto
  have hodd_tendsto : Tendsto (fun m : ℕ ↦ cfConv a (2 * m + 1)) Filter.atTop (𝓝 L) := by
    have hadd := hf_tendsto.add hdiff_zero
    rw [add_zero] at hadd
    exact hadd.congr fun m ↦ by ring
  have hall_tendsto : Tendsto (cfConv a) Filter.atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop] at hf_tendsto hodd_tendsto ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hf_tendsto ε hε
    obtain ⟨N₂, hN₂⟩ := hodd_tendsto ε hε
    refine ⟨2 * max N₁ N₂ + 2, fun k hk ↦ ?_⟩
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · exact hN₁ m (by omega)
    · exact hN₂ m (by omega)
  have hL_eq : cfReal a = L := hall_tendsto.limUnder_eq
  rw [hL_eq]
  exact ⟨hall_tendsto, hL_gt_even, hL_lt_odd⟩

theorem cfReal_bounds {a : ℕ → ℤ} (ha0 : a 0 = 1) (ha : ∀ k, 1 ≤ k → 2 ≤ a k) :
    1 < cfReal a ∧ cfReal a < 3 / 2 := by
  obtain ⟨_, heven, hodd⟩ := tendsto_cfConv_cfReal ha
  have h0 : cfConv a 0 = 1 := by simp [cfConv, ha0]
  have h1 : cfConv a 1 ≤ 3 / 2 := by
    have ha1 : (2 : ℝ) ≤ a 1 := by exact_mod_cast ha 1 le_rfl
    have hq1 : (0 : ℝ) < a 1 := by linarith
    have hc1 : cfConv a 1 = ((a 1 : ℝ) + 1) / (a 1 : ℝ) := by simp [cfConv, ha0]
    rw [hc1, div_le_iff₀ hq1]
    linarith
  exact ⟨by simpa [h0] using heven 0, (hodd 0).trans_le h1⟩

theorem cfReal_error_sign_and_bounds {a : ℕ → ℤ} (ha : ∀ k, 1 ≤ k → 2 ≤ a k) (k : ℕ) :
    0 < (-1 : ℝ) ^ k * ((cfDen a k : ℝ) * cfReal a - cfNum a k) ∧
      1 / (2 * (cfDen a (k + 1) : ℝ)) < |(cfDen a k : ℝ) * cfReal a - cfNum a k| ∧
      |(cfDen a k : ℝ) * cfReal a - cfNum a k| < 1 / (cfDen a (k + 1) : ℝ) := by
  obtain ⟨_, heven, hodd⟩ := tendsto_cfConv_cfReal ha
  have hqk : (0 : ℝ) < cfDen a k := cfDen_cast_pos ha k
  have hqk1 : (0 : ℝ) < cfDen a (k + 1) := cfDen_cast_pos ha (k + 1)
  have hqk2 : (0 : ℝ) < cfDen a (k + 2) := cfDen_cast_pos ha (k + 2)
  have hak2 : (2 : ℝ) ≤ a (k + 2) := by exact_mod_cast ha (k + 2) (by omega)
  have hqk_lt : (cfDen a k : ℝ) < cfDen a (k + 1) := by
    exact_mod_cast cfDen_strictMono ha (Nat.lt_succ_self k)
  have hsign_conv : 0 < (-1 : ℝ) ^ k * (cfReal a - cfConv a k) ∧
      |cfConv a (k + 2) - cfConv a k| < |cfReal a - cfConv a k| ∧
      |cfReal a - cfConv a k| < |cfConv a (k + 1) - cfConv a k| := by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hpow : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by ring⟩
      have hlt1 : cfConv a (2 * m) < cfConv a (2 * m + 2) :=
        cfConv_even_strictMono ha (Nat.lt_succ_self m)
      have hlt2 : cfConv a (2 * m + 2) < cfReal a := heven (m + 1)
      have hlt3 : cfReal a < cfConv a (2 * m + 1) := hodd m
      rw [hpow, one_mul, abs_of_pos (by linarith), abs_of_pos (by linarith),
        abs_of_pos (by linarith)]
      exact ⟨by linarith, by linarith, by linarith⟩
    · have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
      have hlt1 : cfConv a (2 * m + 2) < cfReal a := heven (m + 1)
      have hlt2 : cfReal a < cfConv a (2 * m + 3) := hodd (m + 1)
      have hlt3 : cfConv a (2 * m + 3) < cfConv a (2 * m + 1) :=
        cfConv_odd_strictAnti ha (Nat.lt_succ_self m)
      rw [hpow, abs_of_neg (by linarith), abs_of_neg (by linarith), abs_of_neg (by linarith)]
      exact ⟨by linarith, by linarith, by linarith⟩
  have herr_eq : (cfDen a k : ℝ) * cfReal a - cfNum a k =
      (cfDen a k : ℝ) * (cfReal a - cfConv a k) := by
    dsimp [cfConv]; field_simp [hqk.ne']
  refine ⟨?_, ?_, ?_⟩
  · rw [herr_eq, show (-1 : ℝ) ^ k * ((cfDen a k : ℝ) * (cfReal a - cfConv a k)) =
      (cfDen a k : ℝ) * ((-1 : ℝ) ^ k * (cfReal a - cfConv a k)) by ring]
    exact mul_pos hqk hsign_conv.1
  · rw [herr_eq, abs_mul, abs_of_pos hqk]
    have hstep2 : |cfConv a (k + 2) - cfConv a k| =
        (a (k + 2) : ℝ) / ((cfDen a k : ℝ) * cfDen a (k + 2)) := by
      rw [cfConv_add_two_sub ha k, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_pos (by linarith : (0 : ℝ) < a (k + 2)), abs_of_pos (mul_pos hqk hqk2)]
    have hlow1 : (a (k + 2) : ℝ) / cfDen a (k + 2) <
        (cfDen a k : ℝ) * |cfReal a - cfConv a k| := by
      have hmul := mul_lt_mul_of_pos_left hsign_conv.2.1 hqk
      rw [hstep2] at hmul
      have hsimp : (cfDen a k : ℝ) * ((a (k + 2) : ℝ) / ((cfDen a k : ℝ) * cfDen a (k + 2))) =
          (a (k + 2) : ℝ) / cfDen a (k + 2) := by field_simp [hqk.ne']
      rwa [hsimp] at hmul
    refine lt_trans ?_ hlow1
    rw [div_lt_div_iff₀ (by positivity) hqk2, one_mul]
    have hrec : (cfDen a (k + 2) : ℝ) = a (k + 2) * cfDen a (k + 1) + cfDen a k := by
      exact_mod_cast cfDen_add_two a k
    rw [hrec]
    nlinarith
  · rw [herr_eq, abs_mul, abs_of_pos hqk]
    have hstep1 : |cfConv a (k + 1) - cfConv a k| =
        1 / ((cfDen a k : ℝ) * cfDen a (k + 1)) := by
      rw [cfConv_succ_sub ha k, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (mul_pos hqk hqk1)]
    have hhi1 := mul_lt_mul_of_pos_left hsign_conv.2.2 hqk
    rw [hstep1] at hhi1
    have hsimp : (cfDen a k : ℝ) * (1 / ((cfDen a k : ℝ) * cfDen a (k + 1))) =
        1 / (cfDen a (k + 1) : ℝ) := by field_simp [hqk.ne']
    rwa [hsimp] at hhi1

theorem irrational_cfReal {a : ℕ → ℤ} (ha : ∀ k, 1 ≤ k → 2 ≤ a k) :
    Irrational (cfReal a) := by
  rw [irrational_iff_ne_rational]
  intro c d hd hrat
  have hd_pos : (0 : ℝ) < |(d : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hd)
  obtain ⟨k, hk⟩ := (Filter.tendsto_atTop_atTop.mp (tendsto_cfDen_atTop ha)) (|(d : ℝ)| + 1)
  have hqk1_gt : |(d : ℝ)| < cfDen a (k + 1) := by linarith [hk (k + 1) (Nat.le_succ k)]
  obtain ⟨hsign, _, hhi⟩ := cfReal_error_sign_and_bounds ha k
  have herr_ne : (cfDen a k : ℝ) * cfReal a - cfNum a k ≠ 0 := by
    intro h0; simp [h0] at hsign
  rw [hrat] at herr_ne hhi
  have hnum_eq : (cfDen a k : ℝ) * ((c : ℝ) / (d : ℝ)) - cfNum a k =
      ((cfDen a k * c - cfNum a k * d : ℤ) : ℝ) / (d : ℝ) := by
    push_cast; field_simp [Int.cast_ne_zero.mpr hd]
  rw [hnum_eq] at herr_ne hhi
  have hint_ne : cfDen a k * c - cfNum a k * d ≠ 0 := by
    intro h0; simp [h0] at herr_ne
  have hint_ge : (1 : ℝ) ≤ |((cfDen a k * c - cfNum a k * d : ℤ) : ℝ)| := by
    have : 1 ≤ |cfDen a k * c - cfNum a k * d| := Int.one_le_abs hint_ne
    exact_mod_cast this
  rw [abs_div] at hhi
  have hge : 1 / |(d : ℝ)| ≤ |((cfDen a k * c - cfNum a k * d : ℤ) : ℝ)| / |(d : ℝ)| :=
    div_le_div_of_nonneg_right hint_ge hd_pos.le
  have hlt : 1 / (cfDen a (k + 1) : ℝ) < 1 / |(d : ℝ)| :=
    one_div_lt_one_div_of_lt hd_pos hqk1_gt
  linarith

private theorem abs_add_eq_of_mul_nonneg {x y : ℝ} (h : 0 ≤ x * y) : |x + y| = |x| + |y| := by
  rw [← sq_eq_sq₀ (abs_nonneg _) (by positivity)]
  nlinarith [sq_abs (x + y), sq_abs x, sq_abs y, abs_mul x y, abs_of_nonneg h]

/-- Unimodular Lagrange optimality: for any integers $1 \le u < q_{k+1}$,
$|q_k \theta - p_k| \le |u \theta - v|$, with strict inequality whenever $(u, v) \ne (q_k, p_k)$. -/
theorem cfReal_lagrange_optimality {a : ℕ → ℤ} (ha : ∀ k, 1 ≤ k → 2 ≤ a k)
    {k : ℕ} {u v : ℤ} (hu_lo : 1 ≤ u) (hu_hi : u < cfDen a (k + 1)) :
    |(cfDen a k : ℝ) * cfReal a - cfNum a k| ≤ |(u : ℝ) * cfReal a - v| ∧
      ((u ≠ cfDen a k ∨ v ≠ cfNum a k) →
        |(cfDen a k : ℝ) * cfReal a - cfNum a k| < |(u : ℝ) * cfReal a - v|) := by
  let p0 := cfNum a k
  let q0 := cfDen a k
  let p1 := cfNum a (k + 1)
  let q1 := cfDen a (k + 1)
  have hdet : p1 * q0 - p0 * q1 = (-1 : ℤ) ^ k := cfNum_mul_cfDen_sub a k
  have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
    rw [← pow_add, ← two_mul]; exact Even.neg_one_pow ⟨k, by ring⟩
  let m : ℤ := (-1 : ℤ) ^ k * (p1 * u - q1 * v)
  let n : ℤ := (-1 : ℤ) ^ k * (q0 * v - p0 * u)
  have hu_eq : m * q0 + n * q1 = u := by
    dsimp [m, n]
    calc (-1 : ℤ) ^ k * (p1 * u - q1 * v) * q0 + (-1 : ℤ) ^ k * (q0 * v - p0 * u) * q1
        = (-1 : ℤ) ^ k * ((p1 * q0 - p0 * q1) * u) := by ring
      _ = (-1 : ℤ) ^ k * (-1 : ℤ) ^ k * u := by rw [hdet]; ring
      _ = u := by rw [hsq, one_mul]
  have hv_eq : m * p0 + n * p1 = v := by
    dsimp [m, n]
    calc (-1 : ℤ) ^ k * (p1 * u - q1 * v) * p0 + (-1 : ℤ) ^ k * (q0 * v - p0 * u) * p1
        = (-1 : ℤ) ^ k * ((p1 * q0 - p0 * q1) * v) := by ring
      _ = (-1 : ℤ) ^ k * (-1 : ℤ) ^ k * v := by rw [hdet]; ring
      _ = v := by rw [hsq, one_mul]
  have hq0_pos : 1 ≤ q0 := cfDen_pos ha k
  have hq1_gt : q0 < q1 := cfDen_strictMono ha (Nat.lt_succ_self k)
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hun : n * q1 = u := by linear_combination hu_eq - q0 * hm0
    rcases le_or_gt n 0 with hn0 | hn1
    · have : n * q1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn0 (by omega)
      linarith
    · have : q1 ≤ n * q1 := le_mul_of_one_le_left (by omega) hn1
      linarith
  have hmn_nonpos : m * n ≤ 0 := by
    by_contra! hpos
    rcases mul_pos_iff.mp hpos with ⟨hm, hn⟩ | ⟨hm, hn⟩
    · have : q1 < m * q0 + n * q1 := by nlinarith
      linarith [hu_eq]
    · have : m * q0 + n * q1 < 0 := by nlinarith
      linarith [hu_eq]
  let e0 : ℝ := (q0 : ℝ) * cfReal a - p0
  let e1 : ℝ := (q1 : ℝ) * cfReal a - p1
  have he0_sign : 0 < (-1 : ℝ) ^ k * e0 := (cfReal_error_sign_and_bounds ha k).1
  have he1_sign : 0 < (-1 : ℝ) ^ (k + 1) * e1 := (cfReal_error_sign_and_bounds ha (k + 1)).1
  have he_opp : e0 * e1 < 0 := by
    have he1_neg : (-1 : ℝ) ^ k * e1 < 0 := by
      rw [pow_succ] at he1_sign; linarith
    have hprod : ((-1 : ℝ) ^ k * e0) * ((-1 : ℝ) ^ k * e1) < 0 :=
      mul_neg_of_pos_of_neg he0_sign he1_neg
    have heq : ((-1 : ℝ) ^ k * e0) * ((-1 : ℝ) ^ k * e1) = ((-1 : ℝ) ^ k) ^ 2 * (e0 * e1) := by
      ring
    have hsq_r : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm]; exact Even.neg_one_pow (even_two_mul k)
    rw [heq, hsq_r, one_mul] at hprod
    exact hprod
  have herr_lin : (u : ℝ) * cfReal a - v = (m : ℝ) * e0 + (n : ℝ) * e1 := by
    have hu_r : (u : ℝ) = m * q0 + n * q1 := by exact_mod_cast hu_eq.symm
    have hv_r : (v : ℝ) = m * p0 + n * p1 := by exact_mod_cast hv_eq.symm
    rw [hu_r, hv_r]; dsimp [e0, e1]; ring
  have hsame : 0 ≤ ((m : ℝ) * e0) * ((n : ℝ) * e1) := by
    have hmn_r : (m : ℝ) * (n : ℝ) ≤ 0 := by exact_mod_cast hmn_nonpos
    have : ((m : ℝ) * e0) * ((n : ℝ) * e1) = ((m : ℝ) * (n : ℝ)) * (e0 * e1) := by ring
    rw [this]
    exact mul_nonneg_of_nonpos_of_nonpos hmn_r he_opp.le
  have habs_decomp : |(u : ℝ) * cfReal a - v| = |(m : ℝ)| * |e0| + |(n : ℝ)| * |e1| := by
    rw [herr_lin, abs_add_eq_of_mul_nonneg hsame, abs_mul, abs_mul]
  have hm_ge1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    exact_mod_cast Int.one_le_abs hm_ne
  have he0_pos : 0 < |e0| := by
    have hq1_pos := cfDen_cast_pos ha (k + 1)
    exact lt_trans (by positivity) (cfReal_error_sign_and_bounds ha k).2.1
  have he1_pos : 0 < |e1| := by
    have hq2_pos := cfDen_cast_pos ha (k + 2)
    exact lt_trans (by positivity) (cfReal_error_sign_and_bounds ha (k + 1)).2.1
  rw [habs_decomp]
  refine ⟨by nlinarith [abs_nonneg (n : ℝ)], fun hne ↦ ?_⟩
  by_cases hn0 : n = 0
  · rcases lt_trichotomy m 1 with hm_lt1 | hm_one | hm_gt1
    · exfalso
      have hm_le : m ≤ -1 := by omega
      have : m * q0 + n * q1 < 0 := by nlinarith
      linarith [hu_eq]
    · exfalso
      have hu_q0 : u = q0 := by linear_combination -hu_eq + q0 * hm_one + q1 * hn0
      have hv_p0 : v = p0 := by linear_combination -hv_eq + p0 * hm_one + p1 * hn0
      exact hne.elim (fun h ↦ h hu_q0) (fun h ↦ h hv_p0)
    · have hm_gt1_r : (1 : ℝ) < |(m : ℝ)| := by
        have hm_pos : (1 : ℝ) < m := by exact_mod_cast hm_gt1
        exact hm_pos.trans_le (le_abs_self _)
      nlinarith [abs_nonneg (n : ℝ)]
  · have hn_ge1_r : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    nlinarith

/-! ### Construction A: regular continued-fraction planar lattice and $\beta = 0$ counterexample -/

/-- Recursive state $(q_{k-1}, q_k, a_k)$ generating the Construction A partial quotients. -/
noncomputable def regularCFState (β : ℝ) : ℕ → ℤ × ℤ × ℤ
  | 0 => (0, 1, 1)
  | k + 1 =>
    let st := regularCFState β k
    let ak : ℤ := ⌊(st.2.1 : ℝ) ^ β⌋ + 1
    (st.2.1, ak * st.2.1 + st.1, ak)

/-- Partial quotients $a_0 = 1$, $a_{k+1} = \lfloor q_k^\beta \rfloor + 1$ for Construction A. -/
noncomputable def regularCFDigits (β : ℝ) (k : ℕ) : ℤ :=
  (regularCFState β k).2.2

/-- The continued-fraction real $\theta = [a_0; a_1, a_2, \ldots]$ for Construction A. -/
noncomputable def regularCFReal (β : ℝ) : ℝ :=
  cfReal (regularCFDigits β)

theorem regularCFReal_def (β : ℝ) : regularCFReal β = cfReal (regularCFDigits β) := rfl

private theorem regularCFState_eq_cfDenStep (β : ℝ) (k : ℕ) :
    (regularCFState β k).1 = (cfDenStep (regularCFDigits β) k).1 ∧
      (regularCFState β k).2.1 = cfDen (regularCFDigits β) k := by
  induction k with
  | zero => simp [regularCFState, cfDenStep, cfDen]
  | succ k ih =>
    have h1 : (regularCFState β (k + 1)).1 = cfDen (regularCFDigits β) k := ih.2
    have h2 : (regularCFState β (k + 1)).2.1 = cfDen (regularCFDigits β) (k + 1) := by
      change (⌊((regularCFState β k).2.1 : ℝ) ^ β⌋ + 1) * (regularCFState β k).2.1 +
          (regularCFState β k).1 =
        regularCFDigits β (k + 1) * (cfDenStep (regularCFDigits β) k).2 +
          (cfDenStep (regularCFDigits β) k).1
      have hd : regularCFDigits β (k + 1) = ⌊((regularCFState β k).2.1 : ℝ) ^ β⌋ + 1 := rfl
      rw [hd, ih.1, ih.2]
      rfl
    exact ⟨h1, h2⟩

@[simp, grind =]
theorem regularCFDigits_zero (β : ℝ) : regularCFDigits β 0 = 1 := rfl

theorem regularCFDigits_succ (β : ℝ) (k : ℕ) :
    regularCFDigits β (k + 1) = ⌊(cfDen (regularCFDigits β) k : ℝ) ^ β⌋ + 1 := by
  change ⌊((regularCFState β k).2.1 : ℝ) ^ β⌋ + 1 = _
  rw [(regularCFState_eq_cfDenStep β k).2]

private theorem two_le_regularCFDigits {β : ℝ} (hβ : 0 ≤ β) :
    ∀ k : ℕ, 1 ≤ k → 2 ≤ regularCFDigits β k := by
  have hrec : ∀ k : ℕ, 0 ≤ (cfDenStep (regularCFDigits β) k).1 ∧
      1 ≤ cfDen (regularCFDigits β) k ∧ 2 ≤ regularCFDigits β (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [cfDenStep], by simp, ?_⟩
      rw [regularCFDigits_succ, cfDen_zero]
      norm_num
    | succ k ih =>
      have hprev : 0 ≤ (cfDenStep (regularCFDigits β) (k + 1)).1 := by
        rw [cfDenStep_fst_succ]; linarith [ih.2.1]
      have hqk1 : 1 ≤ cfDen (regularCFDigits β) (k + 1) := by
        change 1 ≤ regularCFDigits β (k + 1) * (cfDenStep (regularCFDigits β) k).2 +
          (cfDenStep (regularCFDigits β) k).1
        have hcur : 1 ≤ (cfDenStep (regularCFDigits β) k).2 := ih.2.1
        nlinarith [ih.1, ih.2.2]
      refine ⟨hprev, hqk1, ?_⟩
      rw [regularCFDigits_succ]
      have hge1 : (1 : ℝ) ≤ (cfDen (regularCFDigits β) (k + 1) : ℝ) ^ β :=
        Real.one_le_rpow (by exact_mod_cast hqk1) hβ
      have hfl : 1 ≤ ⌊(cfDen (regularCFDigits β) (k + 1) : ℝ) ^ β⌋ :=
        Int.le_floor.mpr (by simpa using hge1)
      omega
  intro k hk
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
  exact (hrec m).2.2

theorem one_lt_regularCFReal {β : ℝ} (hβ : 0 ≤ β) : 1 < regularCFReal β :=
  (cfReal_bounds (regularCFDigits_zero β) (two_le_regularCFDigits hβ)).1

theorem regularCFReal_lt_two {β : ℝ} (hβ : 0 ≤ β) : regularCFReal β < 2 :=
  (cfReal_bounds (regularCFDigits_zero β) (two_le_regularCFDigits hβ)).2.trans (by norm_num)

theorem irrational_regularCFReal {β : ℝ} (hβ : 0 ≤ β) : Irrational (regularCFReal β) :=
  irrational_cfReal (two_le_regularCFDigits hβ)

theorem planarLattice_regularCFReal_discrete {β : ℝ} (_hβ : 0 ≤ β) :
    DiscreteTopology (planarLattice (regularCFReal β) (regularCFReal β)) :=
  inferInstance

theorem planarLattice_regularCFReal_isZLattice {β : ℝ} (_hβ : 0 ≤ β) :
    IsZLattice ℝ (planarLattice (regularCFReal β) (regularCFReal β)) :=
  inferInstance

private theorem regularCFDen_succ_bounds {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) :
    (cfDen (regularCFDigits β) k : ℝ) ^ (β + 1) < cfDen (regularCFDigits β) (k + 1) ∧
      (cfDen (regularCFDigits β) (k + 1) : ℝ) <
        3 * (cfDen (regularCFDigits β) k : ℝ) ^ (β + 1) := by
  have ha := two_le_regularCFDigits hβ
  let qk : ℤ := cfDen (regularCFDigits β) k
  have hqk_pos : (0 : ℝ) < qk := cfDen_cast_pos ha k
  have hqk_ge1 : (1 : ℝ) ≤ qk := by exact_mod_cast cfDen_pos ha k
  have hpow_ge1 : (1 : ℝ) ≤ (qk : ℝ) ^ β := Real.one_le_rpow hqk_ge1 hβ
  have hak_gt : (qk : ℝ) ^ β < regularCFDigits β (k + 1) := by
    rw [regularCFDigits_succ]
    exact_mod_cast Int.lt_floor_add_one ((qk : ℝ) ^ β)
  have hak_le : (regularCFDigits β (k + 1) : ℝ) ≤ 2 * (qk : ℝ) ^ β := by
    rw [regularCFDigits_succ, Int.cast_add, Int.cast_one]
    have hfl := Int.floor_le ((qk : ℝ) ^ β)
    linarith
  have hprev_bounds : (0 : ℝ) ≤ ((cfDenStep (regularCFDigits β) k).1 : ℝ) ∧
      ((cfDenStep (regularCFDigits β) k).1 : ℝ) < qk := by
    cases k with
    | zero => simp [cfDenStep, qk]
    | succ m =>
      rw [cfDenStep_fst_succ]
      exact ⟨(cfDen_cast_pos ha m).le,
        by exact_mod_cast cfDen_strictMono ha (Nat.lt_succ_self m)⟩
  have hrec : (cfDen (regularCFDigits β) (k + 1) : ℝ) =
      regularCFDigits β (k + 1) * (qk : ℝ) + (cfDenStep (regularCFDigits β) k).1 := by
    have hrec_int : (cfDenStep (regularCFDigits β) (k + 1)).2 =
        regularCFDigits β (k + 1) * (cfDenStep (regularCFDigits β) k).2 +
          (cfDenStep (regularCFDigits β) k).1 := rfl
    exact_mod_cast hrec_int
  have hrpow_split : (qk : ℝ) ^ (β + 1) = (qk : ℝ) ^ β * (qk : ℝ) := by
    rw [Real.rpow_add hqk_pos, Real.rpow_one]
  change (qk : ℝ) ^ (β + 1) < (cfDen (regularCFDigits β) (k + 1) : ℝ) ∧
    (cfDen (regularCFDigits β) (k + 1) : ℝ) < 3 * (qk : ℝ) ^ (β + 1)
  rw [hrec, hrpow_split]
  constructor
  · have := mul_lt_mul_of_pos_right hak_gt hqk_pos
    linarith [hprev_bounds.1]
  · have := mul_le_mul_of_nonneg_right hak_le hqk_pos.le
    nlinarith [hprev_bounds.2]

private theorem regularCF_branch_lower {β : ℝ} (hβ : 0 ≤ β) {u v : ℤ}
    (hu_pos : 1 ≤ u) (hx0 : |(u : ℝ) * regularCFReal β - v| < 1 / 2) :
    (1 / 6 : ℝ) * ((u : ℝ) + regularCFReal β * v) ^ (-β) <
      |(u : ℝ) * regularCFReal β - v| * |(u : ℝ) + regularCFReal β * v| := by
  have ha := two_le_regularCFDigits hβ
  let θ := regularCFReal β
  have hθ1 : 1 < θ := one_lt_regularCFReal hβ
  have hv_pos : 1 ≤ v := by
    have hx0' := abs_lt.mp hx0
    have : (1 / 2 : ℝ) < v := by nlinarith [show (1 : ℝ) ≤ u by exact_mod_cast hu_pos]
    have hv0 : (0 : ℝ) < v := by linarith
    exact Int.add_one_le_iff.mpr (Int.cast_pos.mp hv0)
  have hx1_gt_u : (u : ℝ) < (u : ℝ) + θ * v := by
    have : (0 : ℝ) < v := by exact_mod_cast lt_of_lt_of_le zero_lt_one hv_pos
    nlinarith
  have hex_k : ∃ m : ℕ, u < cfDen (regularCFDigits β) m := by
    obtain ⟨m, hm⟩ := (Filter.tendsto_atTop_atTop.mp (tendsto_cfDen_atTop ha)) ((u : ℝ) + 1)
    refine ⟨m, ?_⟩
    have : (u : ℝ) < cfDen (regularCFDigits β) m := by linarith [hm m le_rfl]
    exact_mod_cast this
  classical
  let m := Nat.find hex_k
  have hm_spec : u < cfDen (regularCFDigits β) m := Nat.find_spec hex_k
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hm_zero, cfDen_zero] at hm_spec
    omega
  let k := m - 1
  have hkm : k + 1 = m := Nat.sub_add_cancel hm_pos
  have hu_ge_qk : cfDen (regularCFDigits β) k ≤ u :=
    le_of_not_gt (Nat.find_min hex_k (by omega))
  have hu_lt_qk1 : u < cfDen (regularCFDigits β) (k + 1) := by rwa [hkm]
  have hlag : |(cfDen (regularCFDigits β) k : ℝ) * θ - cfNum (regularCFDigits β) k| ≤
      |(u : ℝ) * θ - v| := (cfReal_lagrange_optimality ha hu_pos hu_lt_qk1).1
  have herr_lo : 1 / (2 * (cfDen (regularCFDigits β) (k + 1) : ℝ)) <
      |(cfDen (regularCFDigits β) k : ℝ) * θ - cfNum (regularCFDigits β) k| :=
    (cfReal_error_sign_and_bounds ha k).2.1
  have hqk1_hi := (regularCFDen_succ_bounds hβ k).2
  let qk : ℝ := cfDen (regularCFDigits β) k
  have hqk_ge1 : 1 ≤ qk := by
    change (1 : ℝ) ≤ ((cfDen (regularCFDigits β) k : ℤ) : ℝ)
    exact_mod_cast cfDen_pos ha k
  have hqk_pos : 0 < qk := by linarith
  have hx0_lo : 1 / (6 * qk ^ (β + 1)) < |(u : ℝ) * θ - v| := by
    calc 1 / (6 * qk ^ (β + 1))
        = 1 / (2 * (3 * qk ^ (β + 1))) := by ring
      _ < 1 / (2 * (cfDen (regularCFDigits β) (k + 1) : ℝ)) :=
          one_div_lt_one_div_of_lt (mul_pos zero_lt_two (cfDen_cast_pos ha (k + 1)))
            (by linarith)
      _ < |(cfDen (regularCFDigits β) k : ℝ) * θ - cfNum (regularCFDigits β) k| := herr_lo
      _ ≤ |(u : ℝ) * θ - v| := hlag
  have hu_ge_qk_r : qk ≤ (u : ℝ) := by
    change ((cfDen (regularCFDigits β) k : ℤ) : ℝ) ≤ (u : ℝ)
    exact_mod_cast hu_ge_qk
  have hx1_ge_qk : qk < (u : ℝ) + θ * v := lt_of_le_of_lt hu_ge_qk_r hx1_gt_u
  have hx1_pos : 0 < (u : ℝ) + θ * v := by linarith
  have hrpow_le : ((u : ℝ) + θ * v) ^ (-β) ≤ qk ^ (-β) := by
    rw [Real.rpow_neg hx1_pos.le, Real.rpow_neg hqk_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hqk_pos β)
      (Real.rpow_le_rpow hqk_pos.le hx1_ge_qk.le hβ)
  calc (1 / 6 : ℝ) * ((u : ℝ) + θ * v) ^ (-β)
      ≤ (1 / 6 : ℝ) * qk ^ (-β) := mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    _ = (1 / (6 * qk ^ (β + 1))) * qk := by
        rw [Real.rpow_add hqk_pos, Real.rpow_one, Real.rpow_neg hqk_pos.le]
        field_simp [hqk_pos.ne', (Real.rpow_pos_of_pos hqk_pos β).ne']
    _ < |(u : ℝ) * θ - v| * |(u : ℝ) + θ * v| := by
        rw [abs_of_pos hx1_pos]
        exact mul_lt_mul'' hx0_lo hx1_ge_qk (by positivity) hqk_pos.le

private theorem regularCF_branch_lower_abs {β : ℝ} (hβ : 0 ≤ β) {u v : ℤ}
    (huv : ¬ (u = 0 ∧ v = 0)) (hx0 : |(u : ℝ) * regularCFReal β - v| < 1 / 2) :
    (1 / 6 : ℝ) * |(u : ℝ) + regularCFReal β * v| ^ (-β) <
      |(u : ℝ) * regularCFReal β - v| * |(u : ℝ) + regularCFReal β * v| := by
  let θ := regularCFReal β
  have hθ1 : 1 < θ := one_lt_regularCFReal hβ
  have hu_ne : u ≠ 0 := by
    rintro rfl
    have hv_lt : |(v : ℝ)| < 1 := by
      have : |(v : ℝ)| < 1 / 2 := by simpa using hx0
      linarith
    exact huv ⟨rfl, int_eq_zero_of_abs_cast_lt_one hv_lt⟩
  rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
  · have hu' : 1 ≤ -u := by omega
    have hx0' : |((-u : ℤ) : ℝ) * θ - (-v : ℤ)| < 1 / 2 := by
      have : ((-u : ℤ) : ℝ) * θ - (-v : ℤ) = -((u : ℝ) * θ - v) := by push_cast; ring
      rwa [this, abs_neg]
    have hbr := regularCF_branch_lower hβ hu' hx0'
    have hv_pos : (0 : ℝ) < (-v : ℤ) := by
      have hx0_b := abs_lt.mp hx0'
      nlinarith [show (1 : ℝ) ≤ (-u : ℤ) by exact_mod_cast hu']
    have hsum_pos : 0 < ((-u : ℤ) : ℝ) + θ * (-v : ℤ) := by
      have : (1 : ℝ) ≤ (-u : ℤ) := by exact_mod_cast hu'
      nlinarith
    have habs1 : ((-u : ℤ) : ℝ) + θ * (-v : ℤ) = |(u : ℝ) + θ * v| := by
      have heq : ((-u : ℤ) : ℝ) + θ * (-v : ℤ) = -((u : ℝ) + θ * v) := by push_cast; ring
      rw [← abs_of_pos hsum_pos, heq, abs_neg]
    have habs0 : |((-u : ℤ) : ℝ) * θ - (-v : ℤ)| = |(u : ℝ) * θ - v| := by
      rw [show ((-u : ℤ) : ℝ) * θ - (-v : ℤ) = -((u : ℝ) * θ - v) by push_cast; ring, abs_neg]
    change (1 / 6 : ℝ) * (((-u : ℤ) : ℝ) + θ * (-v : ℤ)) ^ (-β) <
      |((-u : ℤ) : ℝ) * θ - (-v : ℤ)| * |((-u : ℤ) : ℝ) + θ * (-v : ℤ)| at hbr
    rw [habs0, habs1, abs_abs] at hbr
    exact hbr
  · have hu' : 1 ≤ u := by omega
    have hbr := regularCF_branch_lower hβ hu' hx0
    have hv_pos : (0 : ℝ) < v := by
      have hx0_b := abs_lt.mp hx0
      nlinarith [show (1 : ℝ) ≤ u by exact_mod_cast hu']
    have hsum_pos : 0 < (u : ℝ) + θ * v := by
      have : (1 : ℝ) ≤ u := by exact_mod_cast hu'
      nlinarith
    have habs1 : |(u : ℝ) + θ * v| = (u : ℝ) + θ * v := abs_of_pos hsum_pos
    change (1 / 6 : ℝ) * ((u : ℝ) + θ * v) ^ (-β) <
      |(u : ℝ) * θ - v| * |(u : ℝ) + θ * v| at hbr
    rw [habs1] at hbr
    change (1 / 6 : ℝ) * |(u : ℝ) + θ * v| ^ (-β) < |(u : ℝ) * θ - v| * |(u : ℝ) + θ * v|
    rwa [habs1]

private theorem regularCF_product_lower_all {β : ℝ} (hβ : 0 ≤ β) {x : Fin 2 → ℝ}
    (hxΛ : x ∈ planarLattice (regularCFReal β) (regularCFReal β)) (hx0 : x ≠ 0) :
    min (1 / 6 : ℝ) (1 / (4 * (2 : ℝ) ^ β)) * ‖x‖ ^ (-β) ≤ |x 0| * |x 1| := by
  let θ := regularCFReal β
  have hθ1 : 1 < θ := one_lt_regularCFReal hβ
  have hθ2 : θ < 2 := regularCFReal_lt_two hβ
  rw [mem_planarLattice_iff] at hxΛ
  obtain ⟨u, v, rfl⟩ := hxΛ
  have huv : ¬ (u = 0 ∧ v = 0) := fun h ↦ hx0 ((vec_planarLattice_eq_zero_iff (by nlinarith)).mpr h)
  let x0 : ℝ := (u : ℝ) * θ - v
  let x1 : ℝ := (u : ℝ) + θ * v
  let c0 : ℝ := min (1 / 6 : ℝ) (1 / (4 * (2 : ℝ) ^ β))
  have hnorm_eq : ‖![x0, x1]‖ = max |x0| |x1| := by simp [norm_fin_two]
  change c0 * ‖![x0, x1]‖ ^ (-β) ≤ |x0| * |x1|
  rw [hnorm_eq]
  by_cases hlt0 : |x0| < 1 / 2
  · have hge1 : 1 / 2 ≤ |x1| := by
      by_contra! hh; exact not_both_coords_lt_half hθ1 hθ2 hθ1 hθ2 huv ⟨hlt0, hh⟩
    rw [max_eq_right (hlt0.le.trans hge1)]
    have hbr := regularCF_branch_lower_abs hβ huv hlt0
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hbr.le
  · push Not at hlt0
    by_cases hlt1 : |x1| < 1 / 2
    · rw [max_eq_left (hlt1.le.trans hlt0)]
      have huv' : ¬ (-v = 0 ∧ u = 0) := fun ⟨hv0, hu0⟩ ↦ huv ⟨hu0, by omega⟩
      have hlt_rot : |((-v : ℤ) : ℝ) * θ - (u : ℤ)| < 1 / 2 := by
        have : ((-v : ℤ) : ℝ) * θ - (u : ℤ) = -x1 := by dsimp [x1]; push_cast; ring
        rwa [this, abs_neg]
      have hbr := regularCF_branch_lower_abs hβ huv' hlt_rot
      have heq0 : |((-v : ℤ) : ℝ) * θ - (u : ℤ)| = |x1| := by
        rw [show ((-v : ℤ) : ℝ) * θ - (u : ℤ) = -x1 by dsimp [x1]; push_cast; ring, abs_neg]
      have heq1 : |((-v : ℤ) : ℝ) + θ * (u : ℤ)| = |x0| := by
        rw [show ((-v : ℤ) : ℝ) + θ * (u : ℤ) = x0 by dsimp [x0]; push_cast; ring]
      change (1 / 6 : ℝ) * |((-v : ℤ) : ℝ) + θ * (u : ℤ)| ^ (-β) <
        |((-v : ℤ) : ℝ) * θ - (u : ℤ)| * |((-v : ℤ) : ℝ) + θ * (u : ℤ)| at hbr
      rw [heq0, heq1, mul_comm |x1|] at hbr
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hbr.le
    · push Not at hlt1
      have hprod_ge : (1 / 4 : ℝ) ≤ |x0| * |x1| := by nlinarith
      have hmax_ge : 1 / 2 ≤ max |x0| |x1| := hlt0.trans (le_max_left _ _)
      have hrpow_hi : (max |x0| |x1|) ^ (-β) ≤ (2 : ℝ) ^ β := by
        rw [Real.rpow_neg (by positivity)]
        have h1 : ((1 / 2 : ℝ) ^ β) ≤ (max |x0| |x1|) ^ β :=
          Real.rpow_le_rpow (by positivity) hmax_ge hβ
        have h2 : ((1 / 2 : ℝ) ^ β)⁻¹ = (2 : ℝ) ^ β := by
          rw [one_div, Real.inv_rpow zero_le_two, inv_inv]
        rw [← h2]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) β) h1
      calc c0 * (max |x0| |x1|) ^ (-β)
          ≤ (1 / (4 * (2 : ℝ) ^ β)) * (2 : ℝ) ^ β :=
            mul_le_mul (min_le_right _ _) hrpow_hi (by positivity) (by positivity)
        _ = 1 / 4 := by field_simp [(Real.rpow_pos_of_pos zero_lt_two β).ne']
        _ ≤ |x0| * |x1| := hprod_ge

/-- For every $\beta \ge 0$, the planar lattice $\Gamma_{\theta, \theta}$ with
$\theta = \mathrm{regularCFReal}(\beta)$ has regular Diophantine exponent
$\omega(\Gamma_{\theta, \theta}) = \beta / 2$. -/
theorem diophantineExponent_planarLattice_regularCFReal {β : ℝ} (hβ : 0 ≤ β) :
    diophantineExponent (planarLattice (regularCFReal β) (regularCFReal β)) =
      ((β / 2 : ℝ) : EReal) := by
  let θ := regularCFReal β
  let Λ := planarLattice θ θ
  have ha := two_le_regularCFDigits hβ
  have hθ1 : 1 < θ := one_lt_regularCFReal hβ
  have hθ2 : θ < 2 := regularCFReal_lt_two hβ
  let c0 : ℝ := min (1 / 6 : ℝ) (1 / (4 * (2 : ℝ) ^ β))
  have hc0_pos : 0 < c0 := lt_min (by positivity) (by positivity)
  let cLow : ℝ := c0 ^ ((1 : ℝ) / 2)
  have hcLow_pos : 0 < cLow := Real.rpow_pos_of_pos hc0_pos _
  have hmean_lower : ∀ x ∈ Λ, x ≠ 0 → cLow * ‖x‖ ^ (-(β / 2)) ≤ coordGeomMean x := by
    intro x hxΛ hx0
    have hprod := regularCF_product_lower_all hβ hxΛ hx0
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    rw [coordGeomMean_fin_two]
    calc cLow * ‖x‖ ^ (-(β / 2))
        = (c0 * ‖x‖ ^ (-β)) ^ ((1 : ℝ) / 2) := by
          rw [Real.mul_rpow hc0_pos.le (Real.rpow_nonneg hnorm_pos.le _),
            ← Real.rpow_mul hnorm_pos.le]
          congr 2; ring
      _ ≤ (|x 0| * |x 1|) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hprod (by positivity)
  rw [diophantineExponent_def]
  refine le_antisymm ?_ ?_
  · refine sSup_le fun e ⟨γ, hγ, he⟩ ↦ ?_
    subst he
    rw [EReal.coe_le_coe_iff]
    by_contra! hgt
    rw [Set.mem_ofPred_eq, liminf_rpow_mul_irrationalityMeasure_lt_top_iff] at hγ
    obtain ⟨C, _, hfreq⟩ := hγ
    obtain ⟨t₀, ht₀_pos, hthresh, _, _⟩ := exists_pos_threshold_irrationalityMeasure (by omega) Λ
    have hexp_pos : 0 < γ - β / 2 := by linarith
    have htend : Tendsto (fun t : ℝ ↦ cLow * t ^ (γ - β / 2)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hexp_pos).const_mul_atTop hcLow_pos
    obtain ⟨T₁, hT₁⟩ := (Filter.tendsto_atTop_atTop.mp htend) (C + 1)
    obtain ⟨t, ht, htle⟩ := hfreq (max t₀ (max T₁ 1))
    have ht_t₀ : t₀ ≤ t := (le_max_left _ _).trans ht
    have ht_T₁ : T₁ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht_t₀
    obtain ⟨_, x, hxΛ, hxnorm_pos, hxle, hxeq⟩ := hthresh t ht_t₀
    have hx_ne : x ≠ 0 := norm_pos_iff.mp hxnorm_pos
    have hpsi_ge : cLow * t ^ (-(β / 2)) ≤ irrationalityMeasure Λ t := by
      rw [← hxeq]
      have h1 := hmean_lower x hxΛ hx_ne
      have h2 : t ^ (-(β / 2)) ≤ ‖x‖ ^ (-(β / 2)) := by
        rw [Real.rpow_neg ht_pos.le, Real.rpow_neg hxnorm_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hxnorm_pos _)
          (Real.rpow_le_rpow hxnorm_pos.le hxle (by linarith))
      exact (mul_le_mul_of_nonneg_left h2 hcLow_pos.le).trans h1
    have hprod_ge : cLow * t ^ (γ - β / 2) ≤ t ^ γ * irrationalityMeasure Λ t := by
      calc cLow * t ^ (γ - β / 2)
          = t ^ γ * (cLow * t ^ (-(β / 2))) := by
            rw [mul_left_comm, ← Real.rpow_add ht_pos, show γ - β / 2 = γ + -(β / 2) by ring]
        _ ≤ t ^ γ * irrationalityMeasure Λ t :=
            mul_le_mul_of_nonneg_left hpsi_ge (Real.rpow_nonneg ht_pos.le γ)
    linarith [hT₁ t ht_T₁]
  · refine le_sSup ⟨β / 2, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, liminf_rpow_mul_irrationalityMeasure_lt_top_iff]
    let C : ℝ := (5 : ℝ) ^ ((β + 1) / 2)
    refine ⟨C, by positivity, fun T ↦ ?_⟩
    obtain ⟨k, hk⟩ := (Filter.tendsto_atTop_atTop.mp (tendsto_cfDen_atTop ha)) (max T 1)
    let pk := cfNum (regularCFDigits β) k
    let qk := cfDen (regularCFDigits β) k
    let wk : Fin 2 → ℝ := ![(qk : ℝ) * θ - pk, (qk : ℝ) + θ * pk]
    have hwk_mem : wk ∈ Λ := mem_planarLattice_iff.mpr ⟨qk, pk, rfl⟩
    have hqk_pos : (0 : ℝ) < qk := cfDen_cast_pos ha k
    have hqk_ge1 : (1 : ℝ) ≤ qk := by exact_mod_cast cfDen_pos ha k
    obtain ⟨hp_lo, hp_hi⟩ := cfNum_bounds (regularCFDigits_zero β) ha k
    have hp_lo_r : (qk : ℝ) ≤ pk := by exact_mod_cast hp_lo
    have hp_hi_r : (pk : ℝ) < 2 * qk := by exact_mod_cast hp_hi
    have herr_hi : |wk 0| < 1 / (cfDen (regularCFDigits β) (k + 1) : ℝ) :=
      (cfReal_error_sign_and_bounds ha k).2.2
    have hqk1_lo := (regularCFDen_succ_bounds hβ k).1
    have hwk0_hi : |wk 0| < (qk : ℝ) ^ (-(β + 1)) := by
      have h2 : 1 / (cfDen (regularCFDigits β) (k + 1) : ℝ) < 1 / (qk : ℝ) ^ (β + 1) :=
        one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hqk_pos _) hqk1_lo
      rw [Real.rpow_neg hqk_pos.le, ← one_div]
      exact herr_hi.trans h2
    have hwk0_lt1 : |wk 0| < 1 :=
      hwk0_hi.trans_le (by
        rw [Real.rpow_neg hqk_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hqk_ge1 (by positivity)))
    have hwk1_bounds : 2 * (qk : ℝ) < wk 1 ∧ wk 1 < 5 * (qk : ℝ) := by
      change 2 * (qk : ℝ) < (qk : ℝ) + θ * pk ∧ (qk : ℝ) + θ * pk < 5 * (qk : ℝ)
      constructor <;> nlinarith
    have hwk1_pos : 0 < wk 1 := by linarith [hwk1_bounds.1]
    have hwk_norm : ‖wk‖ = wk 1 := by
      rw [norm_fin_two, abs_of_pos hwk1_pos]
      exact max_eq_right (by linarith [hwk1_bounds.1])
    have hwk_norm_pos : 0 < ‖wk‖ := by rw [hwk_norm]; exact hwk1_pos
    have hwk_mean_le : coordGeomMean wk ≤ (5 : ℝ) ^ ((1 : ℝ) / 2) * (qk : ℝ) ^ (-(β / 2)) := by
      rw [coordGeomMean_fin_two]
      have hprod_le : |wk 0| * |wk 1| ≤ 5 * (qk : ℝ) ^ (-β) := by
        rw [abs_of_pos hwk1_pos]
        have hmul : |wk 0| * wk 1 ≤ (qk : ℝ) ^ (-(β + 1)) * (5 * qk) :=
          mul_le_mul hwk0_hi.le hwk1_bounds.2.le hwk1_pos.le (by positivity)
        refine hmul.trans_eq ?_
        rw [mul_left_comm, ← Real.rpow_add_one hqk_pos.ne']
        ring_nf
      calc (|wk 0| * |wk 1|) ^ ((1 : ℝ) / 2)
          ≤ (5 * (qk : ℝ) ^ (-β)) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hprod_le (by positivity)
        _ = (5 : ℝ) ^ ((1 : ℝ) / 2) * (qk : ℝ) ^ (-(β / 2)) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hqk_pos.le]
            congr 2; ring
    let t : ℝ := ‖wk‖
    have ht_ge_T : T ≤ t := by
      have hqk_T : T ≤ qk := (le_max_left T 1).trans (hk k le_rfl)
      rw [show t = wk 1 from hwk_norm]
      linarith [hwk1_bounds.1]
    have ht_hi : t ^ (β / 2) ≤ (5 : ℝ) ^ (β / 2) * (qk : ℝ) ^ (β / 2) := by
      rw [← Real.mul_rpow (by positivity) hqk_pos.le]
      exact Real.rpow_le_rpow hwk_norm_pos.le (hwk_norm.trans_le hwk1_bounds.2.le) (by positivity)
    refine ⟨t, ht_ge_T, ?_⟩
    have hpsi_le : irrationalityMeasure Λ t ≤ coordGeomMean wk :=
      irrationalityMeasure_le_of_mem hwk_mem hwk_norm_pos le_rfl
    calc t ^ (β / 2) * irrationalityMeasure Λ t
        ≤ ((5 : ℝ) ^ (β / 2) * (qk : ℝ) ^ (β / 2)) *
            ((5 : ℝ) ^ ((1 : ℝ) / 2) * (qk : ℝ) ^ (-(β / 2))) :=
          mul_le_mul ht_hi (hpsi_le.trans hwk_mean_le) (irrationalityMeasure_nonneg Λ t)
            (by positivity)
      _ = ((5 : ℝ) ^ (β / 2) * (5 : ℝ) ^ ((1 : ℝ) / 2)) *
            ((qk : ℝ) ^ (β / 2) * (qk : ℝ) ^ (-(β / 2))) := by ring
      _ = C := by
          rw [← Real.rpow_add hqk_pos, add_neg_cancel, Real.rpow_zero, mul_one,
            ← Real.rpow_add (by positivity : (0 : ℝ) < 5)]
          dsimp [C]; congr 1; ring

/-- At $\beta = 0$, the lattice $\Gamma_{\theta, \theta}$ has weak uniform Diophantine exponent
$\bar\omega(\Gamma_{\theta, \theta}) = 0$. -/
theorem weakUniformExponent_planarLattice_regularCFReal_zero :
    weakUniformExponent (planarLattice (regularCFReal 0) (regularCFReal 0)) = 0 := by
  refine le_antisymm ?_ (zero_le_weakUniformExponent (by omega) _)
  calc weakUniformExponent (planarLattice (regularCFReal 0) (regularCFReal 0))
      ≤ diophantineExponent (planarLattice (regularCFReal 0) (regularCFReal 0)) :=
        weakUniformExponent_le_diophantineExponent _
    _ = 0 := by simpa using diophantineExponent_planarLattice_regularCFReal le_rfl

/-- Counterexample at $\beta = 0$ refuting $\omega(\Gamma_{\theta, \theta}) = (\beta - 1) / 2$:
$\omega(\Gamma_{\theta, \theta}) = 0 \ne -1 / 2$. -/
theorem diophantineExponent_planarLattice_regularCFReal_zero_ne :
    diophantineExponent (planarLattice (regularCFReal 0) (regularCFReal 0)) ≠
      ((((0 : ℝ) - 1) / 2 : ℝ) : EReal) := by
  rw [diophantineExponent_planarLattice_regularCFReal le_rfl]
  intro h
  have hr : ((0 : ℝ) / 2) = ((0 : ℝ) - 1) / 2 := EReal.coe_eq_coe_iff.mp h
  norm_num at hr

end Papers.arxiv_2603_06016

