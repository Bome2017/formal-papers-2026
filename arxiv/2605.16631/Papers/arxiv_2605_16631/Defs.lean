module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danilo Braghini, Eduardo S. Tognetti,
   Matthew M. Peet, "Static Output Feedback Stabilization of Linear Systems with Multiple
   Delays", arXiv:2605.16631 (v1), https://arxiv.org/abs/2605.16631v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Core Definitions for 4-PI Operators and $\mathbb{R}L_2$ Hilbert Spaces

Foundational Hilbert spaces, operator positivity predicates, and 4-PI operator parametrization
corresponding to Section 4 of Braghini, Tognetti, and Peet (`arXiv:2605.16631v1`). PIE system
operators and DDE/PIE solution definitions reside in `PIEDefs.lean`.

## Main declarations

- `Papers.arxiv_2605_16631.L2Vec` and `Papers.arxiv_2605_16631.RL2`: Hilbert spaces
  $L_2^n[-1, 0]$ and $\mathbb{R}L_2^{m,n}[-1, 0] = \mathbb{R}^m \times L_2^n[-1, 0]$.
- `Papers.arxiv_2605_16631.OpNonneg`, `Papers.arxiv_2605_16631.OpNonpos`,
  `Papers.arxiv_2605_16631.OpCoercive`: operator inequality predicates ($\succcurlyeq 0$,
  $\preccurlyeq 0$, $\succcurlyeq \delta I$).
- `Papers.arxiv_2605_16631.FourPIParams` and `Papers.arxiv_2605_16631.IsFourPI`:
  polynomial-matrix parametrization and bounded linear realization of 4-PI operators
  $\Pi_{q,n}^{p,m}$ (Definition 2).

## Source correspondence

- `Braghini_CDC2025_SOF_Sep7.tex`: `\label{def:4PI}` (Definition 2).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for discrepancies in `\label{LemPIEDDE}`
and
`\label{def:anihilator}`).
-/

namespace Papers.arxiv_2605_16631

open MeasureTheory Set Filter
open scoped InnerProductSpace Polynomial

public section

/-! ### Spatial Interval and Hilbert Spaces -/

/-- The normalized spatial delay interval $[-1, 0]$. -/
@[expose] def unitIntervalNeg : Set ℝ := Set.Icc (-1 : ℝ) 0

/-- Unfolding lemma for `unitIntervalNeg`. -/
theorem unitIntervalNeg_def : unitIntervalNeg = Set.Icc (-1 : ℝ) 0 := rfl

/-- Lebesgue measure restricted to $[-1, 0]$. -/
@[expose] noncomputable def unitMeasure : Measure ℝ := MeasureTheory.volume.restrict unitIntervalNeg

/-- Unfolding lemma for `unitMeasure`. -/
theorem unitMeasure_def : unitMeasure = MeasureTheory.volume.restrict unitIntervalNeg := rfl

instance instIsFiniteMeasureUnitMeasure : IsFiniteMeasure unitMeasure := by
  rw [unitMeasure_def, unitIntervalNeg_def]
  exact ⟨by simp⟩

/-- The Hilbert space $L_2^n[-1, 0]$ of square-integrable $\mathbb{R}^n$-valued functions. -/
abbrev L2Vec (n : ℕ) : Type :=
  MeasureTheory.Lp (EuclideanSpace ℝ (Fin n)) 2 unitMeasure

/-- The product Hilbert space $\mathbb{R}L_2^{m,n}[-1, 0] = \mathbb{R}^m \times L_2^n[-1, 0]$. -/
abbrev RL2 (m n : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin m) × L2Vec n)

/-- Construct an element of `RL2 m n` from a finite-dimensional vector and an $L_2$ function. -/
@[expose] def mkRL2 {m n : ℕ} (x : EuclideanSpace ℝ (Fin m)) (f : L2Vec n) : RL2 m n :=
  WithLp.toLp 2 (x, f)

/-- Unfolding lemma for `mkRL2`. -/
theorem mkRL2_def {m n : ℕ} (x : EuclideanSpace ℝ (Fin m)) (f : L2Vec n) :
    mkRL2 x f = WithLp.toLp 2 (x, f) := rfl

/-- Extensionality lemma for elements of `RL2 m n`. -/
theorem rl2_ext {m n : ℕ} {u v : RL2 m n}
    (h1 : u.ofLp.1 = v.ofLp.1) (h2 : u.ofLp.2 = v.ofLp.2) : u = v := by
  cases u
  cases v
  congr 1
  exact Prod.ext h1 h2

theorem mkRL2_fst {m n : ℕ} (x : EuclideanSpace ℝ (Fin m)) (f : L2Vec n) :
    (mkRL2 x f).ofLp.1 = x := rfl

theorem mkRL2_snd {m n : ℕ} (x : EuclideanSpace ℝ (Fin m)) (f : L2Vec n) :
    (mkRL2 x f).ofLp.2 = f := rfl

@[simp]
theorem inner_rl2_eq {m n : ℕ} (u v : RL2 m n) :
    ⟪u, v⟫_ℝ = ⟪u.ofLp.1, v.ofLp.1⟫_ℝ + ⟪u.ofLp.2, v.ofLp.2⟫_ℝ := by
  rw [WithLp.prod_inner_apply]

@[simp]
theorem norm_rl2_sq {m n : ℕ} (u : RL2 m n) :
    ‖u‖ ^ 2 = ‖u.ofLp.1‖ ^ 2 + ‖u.ofLp.2‖ ^ 2 := by
  simpa [sq] using WithLp.prod_norm_sq_eq_of_L2 u

/-- Canonical isometric linear equivalence
$\mathbb{R}^m \simeqₗᵢ[\mathbb{R}] \mathbb{R}L_2^{m, 0}$. -/
@[expose] noncomputable def rl2ZeroEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] RL2 m 0 :=
  let e : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] RL2 m 0 :=
    { toFun := fun x => mkRL2 x 0
      invFun := fun u => u.ofLp.1
      left_inv := fun _ => rfl
      right_inv := fun u => rl2_ext rfl (Lp.ext (ae_of_all _ fun _ => Subsingleton.elim _ _))
      map_add' := fun _ _ => rl2_ext rfl (Lp.ext (ae_of_all _ fun _ => Subsingleton.elim _ _))
      map_smul' := fun _ _ => rl2_ext rfl (Lp.ext (ae_of_all _ fun _ => Subsingleton.elim _ _)) }
  { e with
    norm_map' := fun x => by
      change ‖e x‖ = ‖x‖
      have he : e x = mkRL2 x (0 : L2Vec 0) := rfl
      rw [he]
      have hsq : ‖mkRL2 x (0 : L2Vec 0)‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_rl2_sq, mkRL2_fst, mkRL2_snd]
        simp
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

@[simp]
theorem rl2ZeroEquiv_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    rl2ZeroEquiv m x = mkRL2 x 0 := rfl

@[simp]
theorem rl2ZeroEquiv_symm_apply (m : ℕ) (u : RL2 m 0) :
    (rl2ZeroEquiv m).symm u = u.ofLp.1 := rfl

/-! ### Operator Inequality Predicates on Real Hilbert Spaces -/

section OpInequalities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Positive semidefiniteness $\mathcal{T} \succcurlyeq 0$: $\langle x, \mathcal{T} x \rangle \ge 0$
for all $x \in H$. -/
@[expose] def OpNonneg (T : H →L[ℝ] H) : Prop :=
  ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ

theorem opNonneg_iff (T : H →L[ℝ] H) :
    OpNonneg T ↔ ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ := Iff.rfl

/-- Negative semidefiniteness $\mathcal{T} \preccurlyeq 0$:
$\langle x, \mathcal{T} x \rangle \le 0$ for all $x \in H$. -/
@[expose] def OpNonpos (T : H →L[ℝ] H) : Prop :=
  ∀ x : H, ⟪x, T x⟫_ℝ ≤ 0

theorem opNonpos_iff (T : H →L[ℝ] H) :
    OpNonpos T ↔ ∀ x : H, ⟪x, T x⟫_ℝ ≤ 0 := Iff.rfl

/-- Coercivity $\mathcal{T} \succcurlyeq \delta I$:
$\langle x, \mathcal{T} x \rangle \ge \delta \|x\|^2$ for all $x \in H$. -/
@[expose] def OpCoercive (T : H →L[ℝ] H) (δ : ℝ) : Prop :=
  ∀ x : H, δ * ‖x‖ ^ 2 ≤ ⟪x, T x⟫_ℝ

theorem opCoercive_iff (T : H →L[ℝ] H) (δ : ℝ) :
    OpCoercive T δ ↔ ∀ x : H, δ * ‖x‖ ^ 2 ≤ ⟪x, T x⟫_ℝ := Iff.rfl

theorem OpNonneg.add {S T : H →L[ℝ] H} (hS : OpNonneg S) (hT : OpNonneg T) :
    OpNonneg (S + T) := fun x => by
  simp only [add_apply, inner_add_right]
  exact add_nonneg (hS x) (hT x)

theorem OpNonpos.add {S T : H →L[ℝ] H} (hS : OpNonpos S) (hT : OpNonpos T) :
    OpNonpos (S + T) := fun x => by
  simp only [add_apply, inner_add_right]
  exact add_nonpos (hS x) (hT x)

theorem OpNonpos.add_opNonneg_le {S T : H →L[ℝ] H} (hST : OpNonpos (S + T)) (hT : OpNonneg T) :
    OpNonpos S := fun x => by
  have h1 := hST x
  simp only [add_apply, inner_add_right] at h1
  linarith [hT x]

theorem OpCoercive.opNonneg {T : H →L[ℝ] H} {δ : ℝ} (hδ : 0 ≤ δ) (hT : OpCoercive T δ) :
    OpNonneg T := fun x =>
  le_trans (mul_nonneg hδ (sq_nonneg ‖x‖)) (hT x)

end OpInequalities

/-! ### 4-PI Operators (Definition 2) -/

/-- Polynomial-matrix parameters defining a 4-PI operator $\mathcal{P} \in \Pi_{q,n}^{p,m}$
(Definition 2 of Braghini–Tognetti–Peet). -/
@[ext]
structure FourPIParams (p q m n : ℕ) where
  /-- Constant matrix $P \in \mathbb{R}^{p \times m}$. -/
  P : Matrix (Fin p) (Fin m) ℝ
  /-- Polynomial kernel $Q_1(\theta) \in \mathbb{R}^{p \times n}[\theta]$. -/
  Q₁ : Fin p → Fin n → Polynomial ℝ
  /-- Polynomial kernel $Q_2(s) \in \mathbb{R}^{q \times m}[s]$. -/
  Q₂ : Fin q → Fin m → Polynomial ℝ
  /-- Multiplier polynomial $R_0(s) \in \mathbb{R}^{q \times n}[s]$. -/
  R₀ : Fin q → Fin n → Polynomial ℝ
  /-- Lower Volterra polynomial kernel $R_1(s, \theta) \in \mathbb{R}^{q \times n}[s, \theta]$. -/
  R₁ : Fin q → Fin n → Polynomial (Polynomial ℝ)
  /-- Upper Volterra polynomial kernel $R_2(s, \theta) \in \mathbb{R}^{q \times n}[s, \theta]$. -/
  R₂ : Fin q → Fin n → Polynomial (Polynomial ℝ)

namespace FourPIParams

/-- Zero 4-PI operator parameters. -/
noncomputable instance {p q m n : ℕ} : Zero (FourPIParams p q m n) where
  zero := ⟨0, 0, 0, 0, 0, 0⟩

/-- Addition of 4-PI operator parameters. -/
noncomputable instance {p q m n : ℕ} : Add (FourPIParams p q m n) where
  add a b := ⟨a.P + b.P, a.Q₁ + b.Q₁, a.Q₂ + b.Q₂, a.R₀ + b.R₀, a.R₁ + b.R₁, a.R₂ + b.R₂⟩

/-- Negation of 4-PI operator parameters. -/
noncomputable instance {p q m n : ℕ} : Neg (FourPIParams p q m n) where
  neg a := ⟨-a.P, -a.Q₁, -a.Q₂, -a.R₀, -a.R₁, -a.R₂⟩

/-- Scalar multiplication of 4-PI operator parameters. -/
noncomputable instance {p q m n : ℕ} : SMul ℝ (FourPIParams p q m n) where
  smul c a := ⟨c • a.P, c • a.Q₁, c • a.Q₂, c • a.R₀, c • a.R₁, c • a.R₂⟩

/-- Identity 4-PI operator parameters $I_n^m \in \Pi_{n,n}^{m,m}$. -/
@[expose] noncomputable def id (m n : ℕ) : FourPIParams m n m n where
  P := 1
  Q₁ := 0
  Q₂ := 0
  R₀ := fun i j => if i = j then 1 else 0
  R₁ := 0
  R₂ := 0

end FourPIParams

/-- Evaluate a bivariate polynomial $r(s, \theta) \in \mathbb{R}[s][\theta]$ at $(s, \theta)$. -/
@[expose] noncomputable def evalPoly2 (r : Polynomial (Polynomial ℝ)) (s θ : ℝ) : ℝ :=
  (r.eval (Polynomial.C s)).eval θ

@[simp]
theorem evalPoly2_zero (s θ : ℝ) :
    evalPoly2 0 s θ = 0 := by
  simp [evalPoly2]

@[simp]
theorem evalPoly2_add (a b : Polynomial (Polynomial ℝ)) (s θ : ℝ) :
    evalPoly2 (a + b) s θ = evalPoly2 a s θ + evalPoly2 b s θ := by
  simp [evalPoly2]

@[simp]
theorem evalPoly2_smul (c : ℝ) (a : Polynomial (Polynomial ℝ)) (s θ : ℝ) :
    evalPoly2 (c • a) s θ = c * evalPoly2 a s θ := by
  simp [evalPoly2]

end

/-! #### Bounded Linear Realization of 4-PI Operators -/

private lemma integral_norm_le_const_mul_norm {n : ℕ} (f : L2Vec n) :
    ∫ θ, ‖(f : ℝ → EuclideanSpace ℝ (Fin n)) θ‖ ∂unitMeasure ≤
      (unitMeasure Set.univ).toReal ^ ((1 : ℝ) / 2) * ‖f‖ := by
  have hf2 : MemLp (f : ℝ → EuclideanSpace ℝ (Fin n)) 2 unitMeasure := Lp.memLp f
  have hf1 : MemLp (f : ℝ → EuclideanSpace ℝ (Fin n)) 1 unitMeasure :=
    hf2.mono_exponent one_le_two
  have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
    (μ := unitMeasure) one_le_two hf2.aestronglyMeasurable
  have h1 : (eLpNorm (f : ℝ → EuclideanSpace ℝ (Fin n)) 1 unitMeasure).toReal =
      ∫ θ, ‖(f : ℝ → EuclideanSpace ℝ (Fin n)) θ‖ ∂unitMeasure := by
    rw [eLpNorm_one_eq_lintegral_eNorm,
      integral_norm_eq_lintegral_eNorm hf2.aestronglyMeasurable]
    exact hf2.aestronglyMeasurable
  have h2 : (eLpNorm (f : ℝ → EuclideanSpace ℝ (Fin n)) 2 unitMeasure).toReal = ‖f‖ :=
    (Lp.norm_def f).symm
  have h3 : ((unitMeasure Set.univ) ^ ((1 : ℝ) / 1 - (1 : ℝ) / 2)).toReal =
      (unitMeasure Set.univ).toReal ^ ((1 : ℝ) / 2) := by
    norm_num [ENNReal.toReal_rpow]
  have hfin1 : eLpNorm (f : ℝ → EuclideanSpace ℝ (Fin n)) 1 unitMeasure ≠ ⊤ :=
    hf1.eLpNorm_ne_top
  have hfin2 : eLpNorm (f : ℝ → EuclideanSpace ℝ (Fin n)) 2 unitMeasure *
      unitMeasure Set.univ ^ ((1 : ℝ) / 1 - (1 : ℝ) / 2) ≠ ⊤ := by
    refine ENNReal.mul_ne_top hf2.eLpNorm_ne_top ?_
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top unitMeasure Set.univ)
  have htoReal := (ENNReal.toReal_le_toReal hfin1 hfin2).mpr hholder
  rw [h1, ENNReal.toReal_mul, h2, h3, mul_comm] at htoReal
  exact htoReal

private lemma continuous_euclid_coord {n : ℕ} (j : Fin n) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) => x.ofLp j) :=
  (continuous_apply j).comp
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv.continuous

private lemma coord_norm_le_vec_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    |x.ofLp j| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j

private lemma vec_norm_le_sum_coords {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ ∑ i : Fin n, |x.ofLp i| := by
  have hsq : ‖x‖ ^ 2 ≤ (∑ i : Fin n, |x.ofLp i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖x.ofLp i‖ ^ 2
        = ∑ i : Fin n, |x.ofLp i| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Real.norm_eq_abs]
      _ ≤ ∑ i : Fin n, |x.ofLp i| * (∑ j : Fin n, |x.ofLp j|) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun j : Fin n => |x.ofLp j|)
              (fun j _ => abs_nonneg _) (Finset.mem_univ i))
            (abs_nonneg _)
      _ = (∑ i : Fin n, |x.ofLp i|) ^ 2 := by
          rw [← Finset.sum_mul, sq]
  nlinarith [norm_nonneg x,
    Finset.sum_nonneg (s := Finset.univ) (fun (i : Fin n) _ => abs_nonneg (x.ofLp i))]

private lemma exists_bound_poly1 (q : Polynomial ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ ∈ Set.Icc (-1 : ℝ) 0, |q.eval θ| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn q.continuous.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun θ hθ => ?_⟩
  exact le_trans (by simpa [Real.norm_eq_abs] using hM θ hθ) (le_max_left M 0)

private lemma evalPoly2_monomial (n : ℕ) (a : Polynomial ℝ) (s θ : ℝ) :
    evalPoly2 (Polynomial.monomial n a) s θ = a.eval θ * s ^ n := by
  simp [evalPoly2, Polynomial.eval_monomial]

private lemma exists_bound_poly2 (r : Polynomial (Polynomial ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc (-1 : ℝ) 0, ∀ θ ∈ Set.Icc (-1 : ℝ) 0,
      |evalPoly2 r s θ| ≤ M := by
  have hcont : Continuous (fun p : ℝ × ℝ => evalPoly2 r p.1 p.2) := by
    induction r using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [evalPoly2_add]
      exact hp.add hq
    | monomial n a =>
      simp only [evalPoly2_monomial]
      exact (a.continuous.comp continuous_snd).mul (continuous_fst.pow n)
  have hcomp : IsCompact (Set.Icc (-1 : ℝ) 0 ×ˢ Set.Icc (-1 : ℝ) 0) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun s hs θ hθ => ?_⟩
  have h1 := hM (s, θ) ⟨hs, hθ⟩
  simp only [Real.norm_eq_abs] at h1
  exact le_trans h1 (le_max_left M 0)

private lemma measurable_poly2 (r : Polynomial (Polynomial ℝ)) :
    Measurable (fun p : ℝ × ℝ => evalPoly2 r p.1 p.2) := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [evalPoly2_add]
    exact hp.add hq
  | monomial n a =>
    simp only [evalPoly2_monomial]
    exact (a.continuous.measurable.comp measurable_snd).mul (measurable_fst.pow_const n)

private lemma integrable_poly1_mul_coord {n : ℕ} (q : Polynomial ℝ) (f : L2Vec n) (j : Fin n) :
    Integrable (fun θ => q.eval θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ j) unitMeasure := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_poly1 q
  have hf2 : MemLp (f : ℝ → EuclideanSpace ℝ (Fin n)) 2 unitMeasure := Lp.memLp f
  have hf1 : Integrable (f : ℝ → EuclideanSpace ℝ (Fin n)) unitMeasure :=
    hf2.integrable one_le_two
  refine (hf1.norm.const_mul M).mono' ?_ ?_
  · exact (q.continuous.aestronglyMeasurable).mul
      ((continuous_euclid_coord j).comp_aestronglyMeasurable hf2.aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM θ hθ) (coord_norm_le_vec_norm _ j) (abs_nonneg _) hM0

private lemma integrable_poly2_mul_coord {n : ℕ} (r : Polynomial (Polynomial ℝ))
    (f : L2Vec n) (j : Fin n) (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    Integrable (fun θ => evalPoly2 r s θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ j)
      unitMeasure := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_poly2 r
  have hf2 : MemLp (f : ℝ → EuclideanSpace ℝ (Fin n)) 2 unitMeasure := Lp.memLp f
  have hf1 : Integrable (f : ℝ → EuclideanSpace ℝ (Fin n)) unitMeasure :=
    hf2.integrable one_le_two
  refine (hf1.norm.const_mul M).mono' ?_ ?_
  · have hmeas : Measurable (fun θ => evalPoly2 r s θ) :=
      (measurable_poly2 r).comp (measurable_const.prodMk measurable_id)
    exact hmeas.aestronglyMeasurable.mul
      ((continuous_euclid_coord j).comp_aestronglyMeasurable hf2.aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM s hs θ hθ) (coord_norm_le_vec_norm _ j) (abs_nonneg _) hM0

private lemma restrict_ioc_left_eq {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) s) =
      unitMeasure.restrict (Set.Ioc (-1 : ℝ) s) := by
  rw [unitMeasure_def, unitIntervalNeg_def, Measure.restrict_restrict measurableSet_Ioc]
  congr 1
  exact (Set.inter_eq_left.mpr (Set.Ioc_subset_Icc_self.trans
    (Set.Icc_subset_Icc_right hs.2))).symm

private lemma restrict_ioc_right_eq {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    MeasureTheory.volume.restrict (Set.Ioc s 0) =
      unitMeasure.restrict (Set.Ioc s 0) := by
  rw [unitMeasure_def, unitIntervalNeg_def, Measure.restrict_restrict measurableSet_Ioc]
  congr 1
  exact (Set.inter_eq_left.mpr (Set.Ioc_subset_Icc_self.trans
    (Set.Icc_subset_Icc_left hs.1))).symm

private lemma memLp_volterra_aux {n : ℕ} (r : Polynomial (Polynomial ℝ))
    (f : L2Vec n) (j : Fin n) (I : ℝ → Set ℝ)
    (hI_set : MeasurableSet {p : ℝ × ℝ | p.2 ∈ I p.1})
    (hI_meas : ∀ s, MeasurableSet (I s))
    (hI_rest : ∀ s ∈ Set.Icc (-1 : ℝ) 0,
      MeasureTheory.volume.restrict (I s) = unitMeasure.restrict (I s)) :
    MemLp (fun s => ∫ θ in I s,
      evalPoly2 r s θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ j) 2 unitMeasure := by
  have hf2 : MemLp (f : ℝ → EuclideanSpace ℝ (Fin n)) 2 unitMeasure := Lp.memLp f
  have hf1 : Integrable (f : ℝ → EuclideanSpace ℝ (Fin n)) unitMeasure :=
    hf2.integrable one_le_two
  obtain ⟨M, hM0, hM⟩ := exists_bound_poly2 r
  set C₀ : ℝ := (unitMeasure Set.univ).toReal ^ ((1 : ℝ) / 2)
  have hmeas_prod : AEStronglyMeasurable
      (fun p : ℝ × ℝ => Set.indicator (I p.1)
        (fun θ => evalPoly2 r p.1 θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ j) p.2)
      (unitMeasure.prod unitMeasure) := by
    have hbody : AEStronglyMeasurable
        (fun p : ℝ × ℝ => evalPoly2 r p.1 p.2 * (f : ℝ → EuclideanSpace ℝ (Fin n)) p.2 j)
        (unitMeasure.prod unitMeasure) := by
      refine (measurable_poly2 r).aestronglyMeasurable.mul ?_
      exact ((continuous_euclid_coord j).comp_aestronglyMeasurable
        hf2.aestronglyMeasurable).comp_snd
    exact hbody.indicator hI_set
  have hmeas : AEStronglyMeasurable
      (fun s => ∫ θ in I s,
        evalPoly2 r s θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ j) unitMeasure := by
    refine hmeas_prod.integral_prod_right'.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [hI_rest s hs, ← integral_indicator (hI_meas s)]
  refine MemLp.of_bound hmeas (M * (C₀ * ‖f‖)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs, hI_rest s hs]
  have hint := integrable_poly2_mul_coord r f j s hs
  calc |∫ θ in I s, evalPoly2 r s θ *
        (f : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure|
      ≤ ∫ θ in I s, |evalPoly2 r s θ *
        (f : ℝ → EuclideanSpace ℝ (Fin n)) θ j| ∂unitMeasure := by
          simp only [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm
            (fun θ => evalPoly2 r s θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ j)
    _ ≤ ∫ θ, |evalPoly2 r s θ *
        (f : ℝ → EuclideanSpace ℝ (Fin n)) θ j| ∂unitMeasure :=
          setIntegral_le_integral hint.norm (ae_of_all _ fun _ => abs_nonneg _)
    _ ≤ ∫ θ, M * ‖(f : ℝ → EuclideanSpace ℝ (Fin n)) θ‖ ∂unitMeasure := by
          refine integral_mono_ae hint.norm (hf1.norm.const_mul M) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
          rw [abs_mul]
          exact mul_le_mul (hM s hs θ hθ) (coord_norm_le_vec_norm _ j) (abs_nonneg _) hM0
    _ = M * ∫ θ, ‖(f : ℝ → EuclideanSpace ℝ (Fin n)) θ‖ ∂unitMeasure :=
          integral_const_mul _ _
    _ ≤ M * (C₀ * ‖f‖) :=
          mul_le_mul_of_nonneg_left (integral_norm_le_const_mul_norm f) hM0

private lemma memLp_volterra_left {n : ℕ} (r : Polynomial (Polynomial ℝ))
    (f : L2Vec n) (j : Fin n) :
    MemLp (fun s => ∫ θ in Set.Ioc (-1 : ℝ) s,
      evalPoly2 r s θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ j) 2 unitMeasure :=
  memLp_volterra_aux r f j (fun s => Set.Ioc (-1 : ℝ) s)
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst))
    (fun _ => measurableSet_Ioc) (fun _ hs => restrict_ioc_left_eq hs)

private lemma memLp_volterra_right {n : ℕ} (r : Polynomial (Polynomial ℝ))
    (f : L2Vec n) (j : Fin n) :
    MemLp (fun s => ∫ θ in Set.Ioc s 0,
      evalPoly2 r s θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ j) 2 unitMeasure :=
  memLp_volterra_aux r f j (fun s => Set.Ioc s 0)
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))
    (fun _ => measurableSet_Ioc) (fun _ hs => restrict_ioc_right_eq hs)

private lemma memLp_finset_sum' {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, MemLp (f i) 2 unitMeasure) :
    MemLp (fun t => ∑ i ∈ s, f i t) 2 unitMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hsum : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private noncomputable def fourPITopFun {p q m n : ℕ} (params : FourPIParams p q m n)
    (v : RL2 m n) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun i =>
    (∑ j : Fin m, params.P i j * v.ofLp.1.ofLp j) +
      ∑ j : Fin n, ∫ θ, (params.Q₁ i j).eval θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j
        ∂unitMeasure

private noncomputable def fourPIBotRaw {p q m n : ℕ} (params : FourPIParams p q m n)
    (v : RL2 m n) (s : ℝ) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 fun i =>
    (∑ j : Fin m, (params.Q₂ i j).eval s * v.ofLp.1.ofLp j) +
      (∑ j : Fin n, (params.R₀ i j).eval s * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j) +
      (∑ j : Fin n, ∫ θ in Set.Ioc (-1 : ℝ) s,
        evalPoly2 (params.R₁ i j) s θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
      (∑ j : Fin n, ∫ θ in Set.Ioc s 0,
        evalPoly2 (params.R₂ i j) s θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j)

private lemma memLp_fourPIBotRaw {p q m n : ℕ} (params : FourPIParams p q m n)
    (v : RL2 m n) : MemLp (fourPIBotRaw params v) 2 unitMeasure := by
  have hf2 : MemLp (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) 2 unitMeasure := Lp.memLp v.ofLp.2
  have hcoord : ∀ i : Fin q, MemLp (fun s => (fourPIBotRaw params v s).ofLp i) 2 unitMeasure := by
    intro i
    have hQ₂ : MemLp (fun s => ∑ j : Fin m, (params.Q₂ i j).eval s * v.ofLp.1.ofLp j)
        2 unitMeasure := by
      have hcont : Continuous (fun s => ∑ j : Fin m, (params.Q₂ i j).eval s * v.ofLp.1.ofLp j) := by
        refine Finset.induction_on Finset.univ (by simpa using continuous_const) fun j S hj ih => ?_
        have hsum_ins :
            (fun s => ∑ k ∈ insert j S, (params.Q₂ i k).eval s * v.ofLp.1.ofLp k) =
              fun s => (params.Q₂ i j).eval s * v.ofLp.1.ofLp j +
                ∑ k ∈ S, (params.Q₂ i k).eval s * v.ofLp.1.ofLp k := by
          funext s
          exact Finset.sum_insert hj
        rw [hsum_ins]
        exact ((params.Q₂ i j).continuous.mul continuous_const).add ih
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
      refine MemLp.of_bound hcont.aestronglyMeasurable M ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact hM s hs
    have hR₀ : MemLp (fun s => ∑ j : Fin n, (params.R₀ i j).eval s *
        (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j) 2 unitMeasure := by
      refine memLp_finset_sum' _ _ fun j _ => ?_
      obtain ⟨M, hM0, hM⟩ := exists_bound_poly1 (params.R₀ i j)
      refine (hf2.norm.const_mul M).mono' ?_ ?_
      · exact (params.R₀ i j).continuous.aestronglyMeasurable.mul
          ((continuous_euclid_coord j).comp_aestronglyMeasurable hf2.aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hM s hs) (coord_norm_le_vec_norm _ j) (abs_nonneg _) hM0
    have hR₁ : MemLp (fun s => ∑ j : Fin n, ∫ θ in Set.Ioc (-1 : ℝ) s,
        evalPoly2 (params.R₁ i j) s θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j)
        2 unitMeasure :=
      memLp_finset_sum' _ _ fun j _ => memLp_volterra_left (params.R₁ i j) v.ofLp.2 j
    have hR₂ : MemLp (fun s => ∑ j : Fin n, ∫ θ in Set.Ioc s 0,
        evalPoly2 (params.R₂ i j) s θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j)
        2 unitMeasure :=
      memLp_finset_sum' _ _ fun j _ => memLp_volterra_right (params.R₂ i j) v.ofLp.2 j
    exact ((hQ₂.add hR₀).add hR₁).add hR₂
  have hsum_eq : (fun s => fourPIBotRaw params v s) =
      fun s => ∑ i : Fin q,
        ((fourPIBotRaw params v s).ofLp i) • (WithLp.toLp 2 (Pi.single i (1 : ℝ))) := by
    funext s
    ext i
    simp [Pi.single_apply]
  change MemLp (fun s => fourPIBotRaw params v s) 2 unitMeasure
  rw [hsum_eq]
  refine memLp_finset_sum' Finset.univ _ fun i _ => ?_
  set e : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (Pi.single i (1 : ℝ))
  refine ((hcoord i).norm.const_mul ‖e‖).mono' ?_ ?_
  · exact (hcoord i).aestronglyMeasurable.smul_const e
  · filter_upwards with s
    rw [norm_smul, Real.norm_eq_abs, mul_comm]

private noncomputable def fourPIBotFun {p q m n : ℕ} (params : FourPIParams p q m n)
    (v : RL2 m n) : L2Vec q :=
  (memLp_fourPIBotRaw params v).toLp (fourPIBotRaw params v)

private lemma fourPITopFun_add {p q m n : ℕ} (params : FourPIParams p q m n)
    (u v : RL2 m n) :
    fourPITopFun params (u + v) = fourPITopFun params u + fourPITopFun params v := by
  have hu1 : (u + v).ofLp.1 = u.ofLp.1 + v.ofLp.1 := rfl
  have hu2 : (u + v).ofLp.2 = u.ofLp.2 + v.ofLp.2 := rfl
  ext i
  simp only [fourPITopFun]
  rw [hu1, hu2]
  simp only [WithLp.ofLp_add, Pi.add_apply]
  have hae := Lp.coeFn_add u.ofLp.2 v.ofLp.2
  have hsum1 : ∑ j : Fin m, params.P i j * (u.ofLp.1.ofLp j + v.ofLp.1.ofLp j) =
      (∑ j : Fin m, params.P i j * u.ofLp.1.ofLp j) +
      (∑ j : Fin m, params.P i j * v.ofLp.1.ofLp j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => mul_add _ _ _
  have hsum2 : (∑ j : Fin n, ∫ θ, (params.Q₁ i j).eval θ *
        ((u.ofLp.2 + v.ofLp.2 : L2Vec n) : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure) =
      (∑ j : Fin n, ∫ θ, (params.Q₁ i j).eval θ *
        (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure) +
      (∑ j : Fin n, ∫ θ, (params.Q₁ i j).eval θ *
        (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_add (integrable_poly1_mul_coord _ u.ofLp.2 j)
      (integrable_poly1_mul_coord _ v.ofLp.2 j)]
    refine integral_congr_ae ?_
    filter_upwards [hae] with θ hθ
    rw [hθ]
    simp only [Pi.add_apply, WithLp.ofLp_add, mul_add]
  rw [hsum1, hsum2]
  ring

private lemma fourPITopFun_smul {p q m n : ℕ} (params : FourPIParams p q m n)
    (c : ℝ) (u : RL2 m n) :
    fourPITopFun params (c • u) = c • fourPITopFun params u := by
  have hsm1 : (c • u).ofLp.1 = c • u.ofLp.1 := rfl
  have hsm2 : (c • u).ofLp.2 = c • u.ofLp.2 := rfl
  ext i
  simp only [fourPITopFun]
  rw [hsm1, hsm2]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hae := Lp.coeFn_smul c u.ofLp.2
  have hsum1 : ∑ j : Fin m, params.P i j * (c * u.ofLp.1.ofLp j) =
      c * ∑ j : Fin m, params.P i j * u.ofLp.1.ofLp j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hsum2 : (∑ j : Fin n, ∫ θ, (params.Q₁ i j).eval θ *
        ((c • u.ofLp.2 : L2Vec n) : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure) =
      c * ∑ j : Fin n, ∫ θ, (params.Q₁ i j).eval θ *
        (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with θ hθ
    rw [hθ]
    simp only [Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul]
    ring
  rw [hsum1, hsum2]
  ring

private lemma fourPIBotFun_add {p q m n : ℕ} (params : FourPIParams p q m n)
    (u v : RL2 m n) :
    fourPIBotFun params (u + v) = fourPIBotFun params u + fourPIBotFun params v := by
  rw [Lp.ext_iff]
  dsimp only [fourPIBotFun]
  have hae := Lp.coeFn_add u.ofLp.2 v.ofLp.2
  have h1 := (memLp_fourPIBotRaw params (u + v)).coeFn_toLp
  have h2 := Lp.coeFn_add ((memLp_fourPIBotRaw params u).toLp _)
    ((memLp_fourPIBotRaw params v).toLp _)
  have h3 := (memLp_fourPIBotRaw params u).coeFn_toLp
  have h4 := (memLp_fourPIBotRaw params v).coeFn_toLp
  filter_upwards [hae, h1, h2, h3, h4, ae_restrict_mem measurableSet_Icc] with
    s hs hs1 hs2 hs3 hs4 hsIcc
  rw [hs1, hs2, Pi.add_apply, hs3, hs4]
  have hu1 : (u + v).ofLp.1 = u.ofLp.1 + v.ofLp.1 := rfl
  have hu2 : (u + v).ofLp.2 = u.ofLp.2 + v.ofLp.2 := rfl
  ext i
  simp only [fourPIBotRaw]
  rw [hu1, hu2]
  simp only [WithLp.ofLp_add, Pi.add_apply, hs]
  have hQ₂ : ∑ j : Fin m, (params.Q₂ i j).eval s * (u.ofLp.1.ofLp j + v.ofLp.1.ofLp j) =
      (∑ j : Fin m, (params.Q₂ i j).eval s * u.ofLp.1.ofLp j) +
      (∑ j : Fin m, (params.Q₂ i j).eval s * v.ofLp.1.ofLp j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => mul_add _ _ _
  have hR₀ : ∑ j : Fin n, (params.R₀ i j).eval s *
        ((u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j +
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j) =
      (∑ j : Fin n, (params.R₀ i j).eval s * (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j) +
      (∑ j : Fin n, (params.R₀ i j).eval s * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => mul_add _ _ _
  have hR₁ : (∑ j : Fin n, ∫ θ in Set.Ioc (-1 : ℝ) s,
        evalPoly2 (params.R₁ i j) s θ *
          ((u.ofLp.2 + v.ofLp.2 : L2Vec n) : ℝ → EuclideanSpace ℝ (Fin n)) θ j) =
      (∑ j : Fin n, ∫ θ in Set.Ioc (-1 : ℝ) s,
        evalPoly2 (params.R₁ i j) s θ * (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
      (∑ j : Fin n, ∫ θ in Set.Ioc (-1 : ℝ) s,
        evalPoly2 (params.R₁ i j) s θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [restrict_ioc_left_eq hsIcc,
      ← integral_add (integrable_poly2_mul_coord _ u.ofLp.2 j s hsIcc).restrict
        (integrable_poly2_mul_coord _ v.ofLp.2 j s hsIcc).restrict]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hae] with θ hθ
    rw [hθ]
    simp only [Pi.add_apply, WithLp.ofLp_add, mul_add]
  have hR₂ : (∑ j : Fin n, ∫ θ in Set.Ioc s 0,
        evalPoly2 (params.R₂ i j) s θ *
          ((u.ofLp.2 + v.ofLp.2 : L2Vec n) : ℝ → EuclideanSpace ℝ (Fin n)) θ j) =
      (∑ j : Fin n, ∫ θ in Set.Ioc s 0,
        evalPoly2 (params.R₂ i j) s θ * (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
      (∑ j : Fin n, ∫ θ in Set.Ioc s 0,
        evalPoly2 (params.R₂ i j) s θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [restrict_ioc_right_eq hsIcc,
      ← integral_add (integrable_poly2_mul_coord _ u.ofLp.2 j s hsIcc).restrict
        (integrable_poly2_mul_coord _ v.ofLp.2 j s hsIcc).restrict]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hae] with θ hθ
    rw [hθ]
    simp only [Pi.add_apply, WithLp.ofLp_add, mul_add]
  rw [hQ₂, hR₀, hR₁, hR₂]
  ring

private lemma fourPIBotFun_smul {p q m n : ℕ} (params : FourPIParams p q m n)
    (c : ℝ) (u : RL2 m n) :
    fourPIBotFun params (c • u) = c • fourPIBotFun params u := by
  rw [Lp.ext_iff]
  dsimp only [fourPIBotFun]
  have hae := Lp.coeFn_smul c u.ofLp.2
  have h1 := (memLp_fourPIBotRaw params (c • u)).coeFn_toLp
  have h2 := Lp.coeFn_smul c ((memLp_fourPIBotRaw params u).toLp _)
  have h3 := (memLp_fourPIBotRaw params u).coeFn_toLp
  filter_upwards [hae, h1, h2, h3, ae_restrict_mem measurableSet_Icc] with s hs hs1 hs2 hs3 hsIcc
  rw [hs1, hs2, Pi.smul_apply, hs3]
  have hsm1 : (c • u).ofLp.1 = c • u.ofLp.1 := rfl
  have hsm2 : (c • u).ofLp.2 = c • u.ofLp.2 := rfl
  ext i
  simp only [fourPIBotRaw]
  rw [hsm1, hsm2]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hs]
  have hQ₂ : ∑ j : Fin m, (params.Q₂ i j).eval s * (c * u.ofLp.1.ofLp j) =
      c * ∑ j : Fin m, (params.Q₂ i j).eval s * u.ofLp.1.ofLp j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hR₀ : ∑ j : Fin n, (params.R₀ i j).eval s *
        (c * (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j) =
      c * ∑ j : Fin n, (params.R₀ i j).eval s *
        (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hR₁ : (∑ j : Fin n, ∫ θ in Set.Ioc (-1 : ℝ) s,
        evalPoly2 (params.R₁ i j) s θ *
          ((c • u.ofLp.2 : L2Vec n) : ℝ → EuclideanSpace ℝ (Fin n)) θ j) =
      c * ∑ j : Fin n, ∫ θ in Set.Ioc (-1 : ℝ) s,
        evalPoly2 (params.R₁ i j) s θ * (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [restrict_ioc_left_eq hsIcc, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hae] with θ hθ
    rw [hθ]
    simp only [Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul]
    ring
  have hR₂ : (∑ j : Fin n, ∫ θ in Set.Ioc s 0,
        evalPoly2 (params.R₂ i j) s θ *
          ((c • u.ofLp.2 : L2Vec n) : ℝ → EuclideanSpace ℝ (Fin n)) θ j) =
      c * ∑ j : Fin n, ∫ θ in Set.Ioc s 0,
        evalPoly2 (params.R₂ i j) s θ * (u.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [restrict_ioc_right_eq hsIcc, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hae] with θ hθ
    rw [hθ]
    simp only [Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul]
    ring
  rw [hQ₂, hR₀, hR₁, hR₂]
  ring

private lemma exists_fourPI_bound {p q m n : ℕ} (params : FourPIParams p q m n) :
    ∃ C : ℝ, ∀ v : RL2 m n,
      ‖mkRL2 (fourPITopFun params v) (fourPIBotFun params v)‖ ≤ C * ‖v‖ := by
  set C₀ : ℝ := (unitMeasure Set.univ).toReal ^ ((1 : ℝ) / 2)
  have hC₀ : 0 ≤ C₀ := Real.rpow_nonneg ENNReal.toReal_nonneg _
  choose MQ₁ hMQ₁0 hMQ₁ using fun i j => exists_bound_poly1 (params.Q₁ i j)
  choose MQ₂ hMQ₂0 hMQ₂ using fun i j => exists_bound_poly1 (params.Q₂ i j)
  choose MR₀ hMR₀0 hMR₀ using fun i j => exists_bound_poly1 (params.R₀ i j)
  choose MR₁ hMR₁0 hMR₁ using fun i j => exists_bound_poly2 (params.R₁ i j)
  choose MR₂ hMR₂0 hMR₂ using fun i j => exists_bound_poly2 (params.R₂ i j)
  set Ctop : ℝ := (∑ i : Fin p, ∑ j : Fin m, |params.P i j|) +
      (∑ i : Fin p, ∑ j : Fin n, MQ₁ i j * C₀)
  set Cbot : ℝ := (∑ i : Fin q, ∑ j : Fin m, MQ₂ i j * C₀) +
      (∑ i : Fin q, ∑ j : Fin n, MR₀ i j) +
      (∑ i : Fin q, ∑ j : Fin n, MR₁ i j * C₀ * C₀) +
      (∑ i : Fin q, ∑ j : Fin n, MR₂ i j * C₀ * C₀)
  refine ⟨Ctop + Cbot, fun v => ?_⟩
  have hx : ‖v.ofLp.1‖ ≤ ‖v‖ := by
    have hsq : ‖v.ofLp.1‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [norm_rl2_sq]
      linarith [sq_nonneg ‖v.ofLp.2‖]
    nlinarith [norm_nonneg v.ofLp.1, norm_nonneg v]
  have hf : ‖v.ofLp.2‖ ≤ ‖v‖ := by
    have hsq : ‖v.ofLp.2‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [norm_rl2_sq]
      linarith [sq_nonneg ‖v.ofLp.1‖]
    nlinarith [norm_nonneg v.ofLp.2, norm_nonneg v]
  have hf2 : MemLp (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) 2 unitMeasure := Lp.memLp v.ofLp.2
  have hf1 : Integrable (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) unitMeasure :=
    hf2.integrable one_le_two
  have htop : ‖fourPITopFun params v‖ ≤ Ctop * ‖v‖ := by
    refine le_trans (vec_norm_le_sum_coords _) ?_
    simp only [fourPITopFun]
    calc ∑ i : Fin p, |(∑ j : Fin m, params.P i j * v.ofLp.1.ofLp j) +
          ∑ j : Fin n, ∫ θ, (params.Q₁ i j).eval θ *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure|
        ≤ ∑ i : Fin p, ((∑ j : Fin m, |params.P i j| * ‖v‖) +
            (∑ j : Fin n, MQ₁ i j * (C₀ * ‖v.ofLp.2‖))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
          · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (le_trans (coord_norm_le_vec_norm _ j) hx) (abs_nonneg _)
          · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
            calc |∫ θ, (params.Q₁ i j).eval θ *
                  (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure|
                ≤ ∫ θ, |(params.Q₁ i j).eval θ *
                  (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j| ∂unitMeasure := by
                    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                      (fun θ => (params.Q₁ i j).eval θ *
                        (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j)
              _ ≤ ∫ θ, MQ₁ i j * ‖(v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ‖ ∂unitMeasure := by
                    refine integral_mono_ae (integrable_poly1_mul_coord _ v.ofLp.2 j).norm
                      (hf1.norm.const_mul (MQ₁ i j)) ?_
                    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
                    rw [abs_mul]
                    exact mul_le_mul (hMQ₁ i j θ hθ) (coord_norm_le_vec_norm _ j)
                      (abs_nonneg _) (hMQ₁0 i j)
              _ = MQ₁ i j * ∫ θ, ‖(v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ‖ ∂unitMeasure :=
                    integral_const_mul _ _
              _ ≤ MQ₁ i j * (C₀ * ‖v.ofLp.2‖) :=
                    mul_le_mul_of_nonneg_left (integral_norm_le_const_mul_norm v.ofLp.2) (hMQ₁0 i j)
      _ ≤ ∑ i : Fin p, ((∑ j : Fin m, |params.P i j| * ‖v‖) +
            (∑ j : Fin n, MQ₁ i j * (C₀ * ‖v‖))) := by
          refine Finset.sum_le_sum fun i _ => add_le_add_right (Finset.sum_le_sum fun j _ => ?_) _
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hC₀) (hMQ₁0 i j)
      _ = Ctop * ‖v‖ := by
          dsimp only [Ctop]
          simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hbot : ‖fourPIBotFun params v‖ ≤ Cbot * ‖v‖ := by
    have hcoeff_bound : ∀ᵐ s ∂unitMeasure, ‖fourPIBotRaw params v s‖ ≤
        ((∑ i : Fin q, ∑ j : Fin m, MQ₂ i j) +
         (∑ i : Fin q, ∑ j : Fin n, MR₁ i j * C₀) +
         (∑ i : Fin q, ∑ j : Fin n, MR₂ i j * C₀)) * ‖v‖ +
        (∑ i : Fin q, ∑ j : Fin n, MR₀ i j) * ‖(v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      refine le_trans (vec_norm_le_sum_coords _) ?_
      simp only [fourPIBotRaw]
      have hterm : ∀ i : Fin q,
          |(∑ j : Fin m, (params.Q₂ i j).eval s * v.ofLp.1.ofLp j) +
            (∑ j : Fin n, (params.R₀ i j).eval s *
              (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j) +
            (∑ j : Fin n, ∫ θ in Set.Ioc (-1 : ℝ) s,
              evalPoly2 (params.R₁ i j) s θ *
                (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
            (∑ j : Fin n, ∫ θ in Set.Ioc s 0,
              evalPoly2 (params.R₂ i j) s θ *
                (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j)| ≤
          (∑ j : Fin m, MQ₂ i j) * ‖v‖ +
          (∑ j : Fin n, MR₀ i j) * ‖(v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s‖ +
          (∑ j : Fin n, MR₁ i j * C₀) * ‖v‖ +
          (∑ j : Fin n, MR₂ i j * C₀) * ‖v‖ := by
        intro i
        have h1 : |∑ j : Fin m, (params.Q₂ i j).eval s * v.ofLp.1.ofLp j| ≤
            (∑ j : Fin m, MQ₂ i j) * ‖v‖ := by
          rw [Finset.sum_mul]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          exact mul_le_mul (hMQ₂ i j s hs) (le_trans (coord_norm_le_vec_norm _ j) hx)
            (abs_nonneg _) (hMQ₂0 i j)
        have h2 : |∑ j : Fin n, (params.R₀ i j).eval s *
              (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j| ≤
            (∑ j : Fin n, MR₀ i j) * ‖(v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s‖ := by
          rw [Finset.sum_mul]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          exact mul_le_mul (hMR₀ i j s hs) (coord_norm_le_vec_norm _ j)
            (abs_nonneg _) (hMR₀0 i j)
        have h3 : |∑ j : Fin n, ∫ θ in Set.Ioc (-1 : ℝ) s,
              evalPoly2 (params.R₁ i j) s θ *
                (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j| ≤
            (∑ j : Fin n, MR₁ i j * C₀) * ‖v‖ := by
          rw [Finset.sum_mul]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
          rw [restrict_ioc_left_eq hs]
          have hint := integrable_poly2_mul_coord (params.R₁ i j) v.ofLp.2 j s hs
          calc |∫ θ in Set.Ioc (-1 : ℝ) s, evalPoly2 (params.R₁ i j) s θ *
                (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure|
              ≤ ∫ θ in Set.Ioc (-1 : ℝ) s, |evalPoly2 (params.R₁ i j) s θ *
                (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j| ∂unitMeasure := by
                  simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                    (fun θ => evalPoly2 (params.R₁ i j) s θ *
                      (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j)
            _ ≤ ∫ θ, |evalPoly2 (params.R₁ i j) s θ *
                (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j| ∂unitMeasure :=
                  setIntegral_le_integral hint.norm (ae_of_all _ fun _ => abs_nonneg _)
            _ ≤ MR₁ i j * (C₀ * ‖v.ofLp.2‖) := by
                  have hb : ∫ θ, |evalPoly2 (params.R₁ i j) s θ *
                      (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j| ∂unitMeasure ≤
                      ∫ θ, MR₁ i j *
                        ‖(v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ‖ ∂unitMeasure := by
                    refine integral_mono_ae hint.norm
                      (hf1.norm.const_mul (MR₁ i j)) ?_
                    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
                    rw [abs_mul]
                    exact mul_le_mul (hMR₁ i j s hs θ hθ) (coord_norm_le_vec_norm _ j)
                      (abs_nonneg _) (hMR₁0 i j)
                  rw [integral_const_mul] at hb
                  exact le_trans hb (mul_le_mul_of_nonneg_left
                    (integral_norm_le_const_mul_norm v.ofLp.2) (hMR₁0 i j))
            _ ≤ (MR₁ i j * C₀) * ‖v‖ := by
                  rw [mul_assoc]
                  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hC₀) (hMR₁0 i j)
        have h4 : |∑ j : Fin n, ∫ θ in Set.Ioc s 0,
              evalPoly2 (params.R₂ i j) s θ *
                (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j| ≤
            (∑ j : Fin n, MR₂ i j * C₀) * ‖v‖ := by
          rw [Finset.sum_mul]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
          rw [restrict_ioc_right_eq hs]
          have hint := integrable_poly2_mul_coord (params.R₂ i j) v.ofLp.2 j s hs
          calc |∫ θ in Set.Ioc s 0, evalPoly2 (params.R₂ i j) s θ *
                (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure|
              ≤ ∫ θ in Set.Ioc s 0, |evalPoly2 (params.R₂ i j) s θ *
                (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j| ∂unitMeasure := by
                  simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                    (fun θ => evalPoly2 (params.R₂ i j) s θ *
                      (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j)
            _ ≤ ∫ θ, |evalPoly2 (params.R₂ i j) s θ *
                (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j| ∂unitMeasure :=
                  setIntegral_le_integral hint.norm (ae_of_all _ fun _ => abs_nonneg _)
            _ ≤ MR₂ i j * (C₀ * ‖v.ofLp.2‖) := by
                  have hb : ∫ θ, |evalPoly2 (params.R₂ i j) s θ *
                      (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j| ∂unitMeasure ≤
                      ∫ θ, MR₂ i j *
                        ‖(v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ‖ ∂unitMeasure := by
                    refine integral_mono_ae hint.norm
                      (hf1.norm.const_mul (MR₂ i j)) ?_
                    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
                    rw [abs_mul]
                    exact mul_le_mul (hMR₂ i j s hs θ hθ) (coord_norm_le_vec_norm _ j)
                      (abs_nonneg _) (hMR₂0 i j)
                  rw [integral_const_mul] at hb
                  exact le_trans hb (mul_le_mul_of_nonneg_left
                    (integral_norm_le_const_mul_norm v.ofLp.2) (hMR₂0 i j))
            _ ≤ (MR₂ i j * C₀) * ‖v‖ := by
                  rw [mul_assoc]
                  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hC₀) (hMR₂0 i j)
        have habs := le_trans (abs_add_le _ _)
          (add_le_add (le_trans (abs_add_le _ _)
            (add_le_add (le_trans (abs_add_le _ _) (add_le_add h1 h2)) h3)) h4)
        linarith
      calc ∑ i : Fin q, |(fourPIBotRaw params v s).ofLp i|
          ≤ ∑ i : Fin q, ((∑ j : Fin m, MQ₂ i j) * ‖v‖ +
              (∑ j : Fin n, MR₀ i j) * ‖(v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s‖ +
              (∑ j : Fin n, MR₁ i j * C₀) * ‖v‖ +
              (∑ j : Fin n, MR₂ i j * C₀) * ‖v‖) := Finset.sum_le_sum fun i _ => hterm i
        _ = ((∑ i : Fin q, ∑ j : Fin m, MQ₂ i j) +
             (∑ i : Fin q, ∑ j : Fin n, MR₁ i j * C₀) +
             (∑ i : Fin q, ∑ j : Fin n, MR₂ i j * C₀)) * ‖v‖ +
            (∑ i : Fin q, ∑ j : Fin n, MR₀ i j) *
              ‖(v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s‖ := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
          ring
    set K₁ : ℝ := ((∑ i : Fin q, ∑ j : Fin m, MQ₂ i j) +
        (∑ i : Fin q, ∑ j : Fin n, MR₁ i j * C₀) +
        (∑ i : Fin q, ∑ j : Fin n, MR₂ i j * C₀)) * ‖v‖
    set K₂ : ℝ := ∑ i : Fin q, ∑ j : Fin n, MR₀ i j
    have hK₁ : 0 ≤ K₁ := by
      refine mul_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) (norm_nonneg v)
      · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hMQ₂0 i j
      · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hMR₁0 i j) hC₀
      · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hMR₂0 i j) hC₀
    have hK₂ : 0 ≤ K₂ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hMR₀0 i j
    have hconst_mem : MemLp (fun _ : ℝ => K₁) 2 unitMeasure := memLp_const K₁
    have hnorm_mem : MemLp (fun s : ℝ => K₂ * ‖(v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s‖)
        2 unitMeasure := hf2.norm.const_mul K₂
    set fconst : MeasureTheory.Lp ℝ 2 unitMeasure := hconst_mem.toLp (fun _ : ℝ => K₁)
    set fnorm : MeasureTheory.Lp ℝ 2 unitMeasure :=
      hnorm_mem.toLp (fun s : ℝ => K₂ * ‖(v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s‖)
    have hbot_le : ‖fourPIBotFun params v‖ ≤ ‖fconst‖ + ‖fnorm‖ := by
      refine le_trans ?_ (norm_add_le fconst fnorm)
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top (fconst + fnorm)) ?_
      have h1 := (memLp_fourPIBotRaw params v).coeFn_toLp
      exact eLpNorm_mono_ae (Lp.aestronglyMeasurable (fourPIBotFun params v)) (by
        have h2 := Lp.coeFn_add fconst fnorm
        have h3 := hconst_mem.coeFn_toLp
        have h4 := hnorm_mem.coeFn_toLp
        filter_upwards [hcoeff_bound, h1, h2, h3, h4] with s hs hs1 hs2 hs3 hs4
        dsimp only [fourPIBotFun]
        rw [hs1, hs2, Pi.add_apply, hs3, hs4]
        have hnonneg : 0 ≤ K₁ + K₂ * ‖(v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s‖ :=
          add_nonneg hK₁ (mul_nonneg hK₂ (norm_nonneg _))
        rw [Real.norm_of_nonneg hnonneg]
        exact hs)
    have hconst_norm : ‖fconst‖ ≤ K₁ * C₀ := by
      rw [Lp.norm_def, eLpNorm_congr_ae hconst_mem.coeFn_toLp]
      have hb := eLpNorm_le_of_ae_bound (p := 2) hconst_mem.aestronglyMeasurable
        (ae_of_all _ fun _ => by rw [Real.norm_of_nonneg hK₁])
      have hfin : unitMeasure Set.univ ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal K₁ ≠ ⊤ :=
        ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by simp) (measure_ne_top unitMeasure Set.univ))
          ENNReal.ofReal_ne_top
      refine le_trans (ENNReal.toReal_mono hfin hb) ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK₁, ← ENNReal.toReal_rpow, mul_comm]
      simp [C₀]
    have hnorm_norm : ‖fnorm‖ ≤ K₂ * ‖v‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae hnorm_mem.coeFn_toLp]
      have hsm : eLpNorm (fun s : ℝ => K₂ * ‖(v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s‖)
          2 unitMeasure =
          ‖K₂‖ₑ *
            eLpNorm (fun s : ℝ => ‖(v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s‖) 2 unitMeasure :=
        eLpNorm_const_smul K₂ (fun s : ℝ => ‖(v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s‖)
          2 unitMeasure
      rw [hsm, eLpNorm_norm (fun s : ℝ => (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s)
        hf2.aestronglyMeasurable, ENNReal.toReal_mul, toReal_eNorm,
        Real.norm_of_nonneg hK₂, ← Lp.norm_def]
      exact mul_le_mul_of_nonneg_left hf hK₂
    calc ‖fourPIBotFun params v‖
        ≤ K₁ * C₀ + K₂ * ‖v‖ := le_trans hbot_le (add_le_add hconst_norm hnorm_norm)
      _ = Cbot * ‖v‖ := by
          dsimp only [K₁, K₂, Cbot]
          have hdist : ((∑ i : Fin q, ∑ j : Fin m, MQ₂ i j) +
              (∑ i : Fin q, ∑ j : Fin n, MR₁ i j * C₀) +
              (∑ i : Fin q, ∑ j : Fin n, MR₂ i j * C₀)) * ‖v‖ * C₀ =
              (∑ i : Fin q, ∑ j : Fin m, MQ₂ i j * C₀ * ‖v‖) +
              (∑ i : Fin q, ∑ j : Fin n, MR₁ i j * C₀ * C₀ * ‖v‖) +
              (∑ i : Fin q, ∑ j : Fin n, MR₂ i j * C₀ * C₀ * ‖v‖) := by
            simp only [add_mul, Finset.sum_mul]
            congr 1
            · congr 1
              · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
              · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          have hrhs : ((∑ i : Fin q, ∑ j : Fin m, MQ₂ i j * C₀) +
              (∑ i : Fin q, ∑ j : Fin n, MR₀ i j) +
              (∑ i : Fin q, ∑ j : Fin n, MR₁ i j * C₀ * C₀) +
              (∑ i : Fin q, ∑ j : Fin n, MR₂ i j * C₀ * C₀)) * ‖v‖ =
              (∑ i : Fin q, ∑ j : Fin m, MQ₂ i j * C₀ * ‖v‖) +
              (∑ i : Fin q, ∑ j : Fin n, MR₀ i j * ‖v‖) +
              (∑ i : Fin q, ∑ j : Fin n, MR₁ i j * C₀ * C₀ * ‖v‖) +
              (∑ i : Fin q, ∑ j : Fin n, MR₂ i j * C₀ * C₀ * ‖v‖) := by
            simp only [add_mul, Finset.sum_mul]
          have hmr0 : (∑ i : Fin q, ∑ j : Fin n, MR₀ i j) * ‖v‖ =
              ∑ i : Fin q, ∑ j : Fin n, MR₀ i j * ‖v‖ := by simp only [Finset.sum_mul]
          rw [hdist, hrhs, hmr0]; ring
  have hsq : ‖mkRL2 (fourPITopFun params v) (fourPIBotFun params v)‖ ^ 2 ≤
      ((Ctop + Cbot) * ‖v‖) ^ 2 := by
    rw [norm_rl2_sq, mkRL2_fst, mkRL2_snd]
    nlinarith [norm_nonneg (fourPITopFun params v), norm_nonneg (fourPIBotFun params v)]
  nlinarith [norm_nonneg (mkRL2 (fourPITopFun params v) (fourPIBotFun params v)), norm_nonneg v,
    show 0 ≤ (Ctop + Cbot) * ‖v‖ by
      linarith [norm_nonneg (fourPITopFun params v), norm_nonneg (fourPIBotFun params v)]]

public section
namespace FourPIParams
@[simp] theorem zero_P (p q m n : ℕ) : (0 : FourPIParams p q m n).P = 0 := rfl
@[simp] theorem zero_Q₁ (p q m n : ℕ) : (0 : FourPIParams p q m n).Q₁ = 0 := rfl
@[simp] theorem zero_Q₂ (p q m n : ℕ) : (0 : FourPIParams p q m n).Q₂ = 0 := rfl
@[simp] theorem zero_R₀ (p q m n : ℕ) : (0 : FourPIParams p q m n).R₀ = 0 := rfl
@[simp] theorem zero_R₁ (p q m n : ℕ) : (0 : FourPIParams p q m n).R₁ = 0 := rfl
@[simp] theorem zero_R₂ (p q m n : ℕ) : (0 : FourPIParams p q m n).R₂ = 0 := rfl
@[simp] theorem add_P {p q m n : ℕ} (a b : FourPIParams p q m n) : (a + b).P = a.P + b.P := rfl
@[simp] theorem add_Q₁ {p q m n : ℕ} (a b : FourPIParams p q m n) : (a + b).Q₁ = a.Q₁ + b.Q₁ := rfl
@[simp] theorem add_Q₂ {p q m n : ℕ} (a b : FourPIParams p q m n) : (a + b).Q₂ = a.Q₂ + b.Q₂ := rfl
@[simp] theorem add_R₀ {p q m n : ℕ} (a b : FourPIParams p q m n) : (a + b).R₀ = a.R₀ + b.R₀ := rfl
@[simp] theorem add_R₁ {p q m n : ℕ} (a b : FourPIParams p q m n) : (a + b).R₁ = a.R₁ + b.R₁ := rfl
@[simp] theorem add_R₂ {p q m n : ℕ} (a b : FourPIParams p q m n) : (a + b).R₂ = a.R₂ + b.R₂ := rfl
@[simp] theorem smul_P {p q m n : ℕ} (c : ℝ) (a : FourPIParams p q m n) : (c • a).P = c • a.P := rfl
@[simp] theorem smul_Q₁ {p q m n : ℕ} (c : ℝ) (a : FourPIParams p q m n) :
    (c • a).Q₁ = c • a.Q₁ := rfl
@[simp] theorem smul_Q₂ {p q m n : ℕ} (c : ℝ) (a : FourPIParams p q m n) :
    (c • a).Q₂ = c • a.Q₂ := rfl
@[simp] theorem smul_R₀ {p q m n : ℕ} (c : ℝ) (a : FourPIParams p q m n) :
    (c • a).R₀ = c • a.R₀ := rfl
@[simp] theorem smul_R₁ {p q m n : ℕ} (c : ℝ) (a : FourPIParams p q m n) :
    (c • a).R₁ = c • a.R₁ := rfl
@[simp] theorem smul_R₂ {p q m n : ℕ} (c : ℝ) (a : FourPIParams p q m n) :
    (c • a).R₂ = c • a.R₂ := rfl

/-- Realize a 4-PI parameter tuple as a bounded linear operator
$\mathcal{P} \in \mathcal{L}(\mathbb{R}L_2^{m,n}[-1,0], \mathbb{R}L_2^{p,q}[-1,0])$. -/
noncomputable def toCLM {p q m n : ℕ} (params : FourPIParams p q m n) :
    RL2 m n →L[ℝ] RL2 p q :=
  LinearMap.mkContinuous
    { toFun := fun v => mkRL2 (fourPITopFun params v) (fourPIBotFun params v)
      map_add' := fun u v =>
        rl2_ext (fourPITopFun_add params u v) (fourPIBotFun_add params u v)
      map_smul' := fun c u =>
        rl2_ext (fourPITopFun_smul params c u) (fourPIBotFun_smul params c u) }
    (Classical.choose (exists_fourPI_bound params))
    (Classical.choose_spec (exists_fourPI_bound params))

theorem toCLM_apply_fst {p q m n : ℕ} (params : FourPIParams p q m n) (v : RL2 m n) :
    (params.toCLM v).ofLp.1 = WithLp.toLp 2 fun i =>
      (∑ j : Fin m, params.P i j * v.ofLp.1.ofLp j) +
        ∑ j : Fin n, ∫ θ, (params.Q₁ i j).eval θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j
          ∂unitMeasure := by
  simp [toCLM, fourPITopFun, mkRL2]

theorem toCLM_apply_snd_ae {p q m n : ℕ} (params : FourPIParams p q m n) (v : RL2 m n) :
    ∀ᵐ s ∂unitMeasure, ((params.toCLM v).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin q)) s =
      WithLp.toLp 2 fun i =>
        (∑ j : Fin m, (params.Q₂ i j).eval s * v.ofLp.1.ofLp j) +
          (∑ j : Fin n, (params.R₀ i j).eval s * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) s j) +
          (∑ j : Fin n, ∫ θ in Set.Ioc (-1 : ℝ) s,
            evalPoly2 (params.R₁ i j) s θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
          (∑ j : Fin n, ∫ θ in Set.Ioc s 0,
            evalPoly2 (params.R₂ i j) s θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) :=
  (memLp_fourPIBotRaw params v).coeFn_toLp

@[simp]
theorem zero_toCLM (p q m n : ℕ) :
    (0 : FourPIParams p q m n).toCLM = 0 := by
  ext v
  refine rl2_ext ?_ ?_
  · ext i
    simp only [toCLM_apply_fst, zero_P, zero_Q₁, Matrix.zero_apply, Pi.zero_apply,
      Polynomial.eval_zero, zero_mul, Finset.sum_const_zero, MeasureTheory.integral_zero, add_zero]
    rfl
  · rw [Lp.ext_iff]
    have h0 : ((0 : RL2 m n →L[ℝ] RL2 p q) v).ofLp.2 = (0 : L2Vec q) := rfl
    rw [h0]
    filter_upwards [toCLM_apply_snd_ae (0 : FourPIParams p q m n) v,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin q)) 2 unitMeasure] with s hs hs0
    rw [hs, hs0]
    ext i
    simp

@[simp]
theorem id_toCLM (m n : ℕ) :
    (FourPIParams.id m n).toCLM = ContinuousLinearMap.id ℝ (RL2 m n) := by
  ext v
  refine rl2_ext ?_ ?_
  · simp only [toCLM_apply_fst, ContinuousLinearMap.id_apply]
    ext i
    simp [FourPIParams.id, Matrix.one_apply]
  · rw [Lp.ext_iff]
    filter_upwards [toCLM_apply_snd_ae (FourPIParams.id m n) v] with s hs
    rw [hs]
    ext i
    simp only [FourPIParams.id, ContinuousLinearMap.id_apply, Pi.zero_apply, Polynomial.eval_zero,
      zero_mul, Finset.sum_const_zero, zero_add, evalPoly2_zero, MeasureTheory.integral_zero,
      add_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

@[simp]
theorem add_toCLM {p q m n : ℕ} (a b : FourPIParams p q m n) :
    (a + b).toCLM = a.toCLM + b.toCLM := by
  ext v
  refine rl2_ext ?_ ?_
  · have hsum : ((a.toCLM + b.toCLM) v).ofLp.1 = (a.toCLM v).ofLp.1 + (b.toCLM v).ofLp.1 := rfl
    rw [hsum, toCLM_apply_fst, toCLM_apply_fst, toCLM_apply_fst]
    ext i
    have hp : (a + b).P i = a.P i + b.P i := rfl
    have hq1 : (a + b).Q₁ i = a.Q₁ i + b.Q₁ i := rfl
    simp only [hp, hq1, WithLp.ofLp_add, Pi.add_apply, Polynomial.eval_add]
    have hadd : ∀ j : Fin n,
        (∫ θ, ((a.Q₁ i j).eval θ + (b.Q₁ i j).eval θ) *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure) =
        (∫ θ, (a.Q₁ i j).eval θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure) +
        (∫ θ, (b.Q₁ i j).eval θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure) := by
      intro j
      simp_rw [add_mul]
      exact integral_add (integrable_poly1_mul_coord _ v.ofLp.2 j)
        (integrable_poly1_mul_coord _ v.ofLp.2 j)
    rw [Finset.sum_congr rfl fun j _ => hadd j]
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  · rw [Lp.ext_iff]
    have hsum : ((a.toCLM + b.toCLM) v).ofLp.2 = (a.toCLM v).ofLp.2 + (b.toCLM v).ofLp.2 := rfl
    rw [hsum]
    filter_upwards [toCLM_apply_snd_ae (a + b) v,
      Lp.coeFn_add (a.toCLM v).ofLp.2 (b.toCLM v).ofLp.2,
      toCLM_apply_snd_ae a v, toCLM_apply_snd_ae b v,
      ae_restrict_mem measurableSet_Icc] with s hs hsadd hsa hsb hsIcc
    rw [hs, hsadd, Pi.add_apply, hsa, hsb]
    ext i
    have hq2 : (a + b).Q₂ i = a.Q₂ i + b.Q₂ i := rfl
    have hr0 : (a + b).R₀ i = a.R₀ i + b.R₀ i := rfl
    have hr1p : (a + b).R₁ i = a.R₁ i + b.R₁ i := rfl
    have hr2p : (a + b).R₂ i = a.R₂ i + b.R₂ i := rfl
    simp only [hq2, hr0, hr1p, hr2p]
    simp only [WithLp.ofLp_add, Pi.add_apply, Polynomial.eval_add, evalPoly2_add]
    have hr1 : ∀ j : Fin n,
        (∫ θ in Set.Ioc (-1 : ℝ) s,
          (evalPoly2 (a.R₁ i j) s θ + evalPoly2 (b.R₁ i j) s θ) *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) =
        (∫ θ in Set.Ioc (-1 : ℝ) s, evalPoly2 (a.R₁ i j) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
        (∫ θ in Set.Ioc (-1 : ℝ) s, evalPoly2 (b.R₁ i j) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) := by
      intro j
      simp_rw [add_mul, restrict_ioc_left_eq hsIcc]
      exact integral_add (integrable_poly2_mul_coord _ v.ofLp.2 j s hsIcc).restrict
        (integrable_poly2_mul_coord _ v.ofLp.2 j s hsIcc).restrict
    have hr2 : ∀ j : Fin n,
        (∫ θ in Set.Ioc s 0,
          (evalPoly2 (a.R₂ i j) s θ + evalPoly2 (b.R₂ i j) s θ) *
            (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) =
        (∫ θ in Set.Ioc s 0, evalPoly2 (a.R₂ i j) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
        (∫ θ in Set.Ioc s 0, evalPoly2 (b.R₂ i j) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) := by
      intro j
      simp_rw [add_mul, restrict_ioc_right_eq hsIcc]
      exact integral_add (integrable_poly2_mul_coord _ v.ofLp.2 j s hsIcc).restrict
        (integrable_poly2_mul_coord _ v.ofLp.2 j s hsIcc).restrict
    rw [Finset.sum_congr rfl fun j _ => hr1 j, Finset.sum_congr rfl fun j _ => hr2 j]
    simp only [add_mul, Finset.sum_add_distrib]
    ring

@[simp]
theorem smul_toCLM {p q m n : ℕ} (c : ℝ) (a : FourPIParams p q m n) :
    (c • a).toCLM = c • a.toCLM := by
  have heval_smul : ∀ (q : Polynomial ℝ) (t : ℝ), (c • q).eval t = c * q.eval t := by
    intro q t
    set N := max (q.natDegree + 1) ((c • q).natDegree + 1)
    rw [Polynomial.eval_eq_sum_range' (n := N) (by omega),
      Polynomial.eval_eq_sum_range' (n := N) (by omega)]
    simp [Finset.mul_sum, mul_assoc]
  ext v
  refine rl2_ext ?_ ?_
  · have hsm : ((c • a.toCLM) v).ofLp.1 = c • (a.toCLM v).ofLp.1 := rfl
    rw [hsm, toCLM_apply_fst, toCLM_apply_fst]
    ext i
    have hp : (c • a).P i = c • a.P i := rfl
    have hq1 : (c • a).Q₁ i = c • a.Q₁ i := rfl
    simp only [hp, hq1, Pi.smul_apply, WithLp.ofLp_smul, heval_smul, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum]
    have hsm : ∀ j : Fin n,
        (∫ θ, c * ((a.Q₁ i j).eval θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j)
          ∂unitMeasure) =
        c * ∫ θ, (a.Q₁ i j).eval θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j ∂unitMeasure :=
      fun j => integral_const_mul c _
    rw [Finset.sum_congr rfl fun j _ => hsm j]
    simp only [← Finset.mul_sum]
    ring
  · rw [Lp.ext_iff]
    have hsm : ((c • a.toCLM) v).ofLp.2 = c • (a.toCLM v).ofLp.2 := rfl
    rw [hsm]
    filter_upwards [toCLM_apply_snd_ae (c • a) v,
      Lp.coeFn_smul c (a.toCLM v).ofLp.2,
      toCLM_apply_snd_ae a v,
      ae_restrict_mem measurableSet_Icc] with s hs hssm hsa hsIcc
    rw [hs, hssm, Pi.smul_apply, hsa]
    ext i
    have hq2 : (c • a).Q₂ i = c • a.Q₂ i := rfl
    have hr0 : (c • a).R₀ i = c • a.R₀ i := rfl
    have hr1p : (c • a).R₁ i = c • a.R₁ i := rfl
    have hr2p : (c • a).R₂ i = c • a.R₂ i := rfl
    simp only [hq2, hr0, hr1p, hr2p]
    simp only [Pi.smul_apply, WithLp.ofLp_smul, heval_smul, evalPoly2_smul,
      smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    have hr1 : ∀ j : Fin n,
        (∫ θ in Set.Ioc (-1 : ℝ) s, c * (evalPoly2 (a.R₁ i j) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j)) =
        c * ∫ θ in Set.Ioc (-1 : ℝ) s, evalPoly2 (a.R₁ i j) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j := by
      intro j
      rw [restrict_ioc_left_eq hsIcc, integral_const_mul]
    have hr2 : ∀ j : Fin n,
        (∫ θ in Set.Ioc s 0, c * (evalPoly2 (a.R₂ i j) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j)) =
        c * ∫ θ in Set.Ioc s 0, evalPoly2 (a.R₂ i j) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j := by
      intro j
      rw [restrict_ioc_right_eq hsIcc, integral_const_mul]
    rw [Finset.sum_congr rfl fun j _ => hr1 j, Finset.sum_congr rfl fun j _ => hr2 j]
    simp only [← Finset.mul_sum]
    ring

end FourPIParams

/-- Predicate asserting that a bounded linear operator $T \in \mathcal{L}(\mathbb{R}L_2^{m,n},
\mathbb{R}L_2^{p,q})$ belongs to the 4-PI operator class $\Pi_{q,n}^{p,m}$ (Definition 2). -/
@[expose] def IsFourPI {p q m n : ℕ} (T : RL2 m n →L[ℝ] RL2 p q) : Prop :=
  ∃ params : FourPIParams p q m n, params.toCLM = T

theorem isFourPI_iff {p q m n : ℕ} (T : RL2 m n →L[ℝ] RL2 p q) :
    IsFourPI T ↔ ∃ params : FourPIParams p q m n, params.toCLM = T := Iff.rfl
theorem isFourPI_zero (p q m n : ℕ) :
    IsFourPI (0 : RL2 m n →L[ℝ] RL2 p q) :=
  ⟨0, FourPIParams.zero_toCLM p q m n⟩
theorem isFourPI_id (m n : ℕ) :
    IsFourPI (ContinuousLinearMap.id ℝ (RL2 m n)) :=
  ⟨FourPIParams.id m n, FourPIParams.id_toCLM m n⟩
theorem IsFourPI.add {p q m n : ℕ} {S T : RL2 m n →L[ℝ] RL2 p q}
    (hS : IsFourPI S) (hT : IsFourPI T) : IsFourPI (S + T) := by
  rcases hS with ⟨a, rfl⟩
  rcases hT with ⟨b, rfl⟩
  exact ⟨a + b, FourPIParams.add_toCLM a b⟩
theorem IsFourPI.smul {p q m n : ℕ} (c : ℝ) {T : RL2 m n →L[ℝ] RL2 p q}
    (hT : IsFourPI T) : IsFourPI (c • T) := by
  rcases hT with ⟨a, rfl⟩
  exact ⟨c • a, FourPIParams.smul_toCLM c a⟩
theorem IsFourPI.neg {p q m n : ℕ} {T : RL2 m n →L[ℝ] RL2 p q}
    (hT : IsFourPI T) : IsFourPI (-T) := by
  simpa using hT.smul (-1 : ℝ)
theorem IsFourPI.sub {p q m n : ℕ} {S T : RL2 m n →L[ℝ] RL2 p q}
    (hS : IsFourPI S) (hT : IsFourPI T) : IsFourPI (S - T) := by
  rw [sub_eq_add_neg]
  exact hS.add hT.neg

end

end Papers.arxiv_2605_16631
