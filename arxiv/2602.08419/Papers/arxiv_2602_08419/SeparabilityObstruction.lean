module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnankan Landry Regis N'guessan, Bum Jun
   Kim, "Radial Müntz-Szász Networks: Neural Architectures with Learnable Power Bases for
   Multidimensional Singularities", arXiv:2602.08419 (v2), https://arxiv.org/abs/2602.08419v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.RadialFunction
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Separability Obstructions for Radial Functions and Coordinate-Wise Power Bases

This module formalizes the separability obstruction theory showing why coordinate-separable
functions and coordinate-wise Müntz-Szász networks cannot represent non-quadratic radial
singularities in dimension $d \ge 2$ (under standard Lean axioms):

1. **Additive and multiplicative separability** (`IsAdditivelySeparableOn`,
   `IsAdditivelySeparable`, `IsMultiplicativelySeparableOn`, `IsMultiplicativelySeparable`,
   and planar variants `IsAdditivelySeparable2On`, `IsMultiplicativelySeparable2On`).
2. **Two-dimensional additive separability obstruction** (`separability_obstruction_2d` and
   `separability_obstruction_finTwo`): any $C^2$ radial function on $\mathbb{R}^2 \setminus \{0\}$
   that is additively separable has radial profile $h(r) = c r^2 + b$ for $r > 0$.
3. **Two-dimensional multiplicative separability obstruction**
   (`multiplicative_separability_obstruction_2d`): any strictly positive $C^2$ radial function on
   $\mathbb{R}^2 \setminus \{0\}$ that is multiplicatively separable has the Gaussian form
   $\exp(a (x^2 + y^2) + b)$, precluding singular behavior at the origin.
4. **Higher-dimensional separability obstruction and 1D sharpness**
   (`separability_obstruction_higher_dim`,
   `separability_obstruction_higher_dim_of_isRadialFunction`, and
   `exists_radial_additivelySeparable_not_quadratic_dim_one`): for $d \ge 2$, any $C^2$ radial
   additively separable function on $\mathbb{R}^d \setminus \{0\}$ equals $c \|x\|^2 + b$,
   whereas $x \mapsto \|x\|^{-1}$ on $\mathbb{R}^1 \setminus \{0\}$ is $C^2$, radial,
   additively separable, and non-quadratic.
5. **Coordinate-wise Müntz-Szász network obstruction** (`msnCoordEval`,
   `isAdditivelySeparable_msnCoordEval`, `msnCoord_ne_log_norm`, `msnCoord_ne_norm_rpow`):
   coordinate-wise power-law sums $\sum_{i=1}^d \sum_{k=1}^K a_{ik} |x_i|^{\mu_k}$ are additively
   separable and therefore cannot represent $\log \|x\|$ or $\|x\|^\alpha$
   ($\alpha \notin \{0, 2\}$) on $\mathbb{R}^d \setminus \{0\}$ for $d \ge 2$.
-/

@[expose] public section

namespace Papers.arxiv_2602_08419

open Set Filter Topology
open scoped ContDiff

/-! ### Additive and Multiplicative Separability -/

/-- A function $f : \mathbb{R}^d \to \mathbb{R}$ is additively separable on a subset $S$ if there
exist univariate functions $g_i : \mathbb{R} \to \mathbb{R}$ such that
$f(x) = \sum_{i=1}^d g_i(x_i)$ for all $x \in S$. -/
def IsAdditivelySeparableOn (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ g : Fin d → ℝ → ℝ, ∀ x ∈ S, f x = ∑ i, g i (x i)

/-- Definitional unfolding of `IsAdditivelySeparableOn`. -/
theorem isAdditivelySeparableOn_def (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAdditivelySeparableOn d S f = ∃ g : Fin d → ℝ → ℝ, ∀ x ∈ S, f x = ∑ i, g i (x i) :=
  rfl

/-- Unfolding equivalence for `IsAdditivelySeparableOn`. -/
@[simp, grind =]
theorem isAdditivelySeparableOn_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsAdditivelySeparableOn d S f ↔ ∃ g : Fin d → ℝ → ℝ, ∀ x ∈ S, f x = ∑ i, g i (x i) :=
  Iff.rfl

/-- A function $f : \mathbb{R}^d \to \mathbb{R}$ is additively separable if it is additively
separable on all of $\mathbb{R}^d$. -/
def IsAdditivelySeparable (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsAdditivelySeparableOn d Set.univ f

/-- Definitional unfolding of `IsAdditivelySeparable`. -/
theorem isAdditivelySeparable_def (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAdditivelySeparable d f = IsAdditivelySeparableOn d Set.univ f :=
  rfl

/-- Unfolding equivalence for `IsAdditivelySeparable`. -/
@[simp, grind =]
theorem isAdditivelySeparable_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsAdditivelySeparable d f ↔ ∃ g : Fin d → ℝ → ℝ, ∀ x, f x = ∑ i, g i (x i) := by
  simp [IsAdditivelySeparable]

/-- A function $f : \mathbb{R}^d \to \mathbb{R}$ is multiplicatively separable on a subset $S$ if
there exist univariate functions $g_i : \mathbb{R} \to \mathbb{R}$ such that
$f(x) = \prod_{i=1}^d g_i(x_i)$ for all $x \in S$. -/
def IsMultiplicativelySeparableOn (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ g : Fin d → ℝ → ℝ, ∀ x ∈ S, f x = ∏ i, g i (x i)

/-- Definitional unfolding of `IsMultiplicativelySeparableOn`. -/
theorem isMultiplicativelySeparableOn_def (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMultiplicativelySeparableOn d S f = ∃ g : Fin d → ℝ → ℝ, ∀ x ∈ S, f x = ∏ i, g i (x i) :=
  rfl

/-- Unfolding equivalence for `IsMultiplicativelySeparableOn`. -/
@[simp, grind =]
theorem isMultiplicativelySeparableOn_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsMultiplicativelySeparableOn d S f ↔ ∃ g : Fin d → ℝ → ℝ, ∀ x ∈ S, f x = ∏ i, g i (x i) :=
  Iff.rfl

/-- A function $f : \mathbb{R}^d \to \mathbb{R}$ is multiplicatively separable if it is
multiplicatively separable on all of $\mathbb{R}^d$. -/
def IsMultiplicativelySeparable (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsMultiplicativelySeparableOn d Set.univ f

/-- Definitional unfolding of `IsMultiplicativelySeparable`. -/
theorem isMultiplicativelySeparable_def (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMultiplicativelySeparable d f = IsMultiplicativelySeparableOn d Set.univ f :=
  rfl

/-- Unfolding equivalence for `IsMultiplicativelySeparable`. -/
@[simp, grind =]
theorem isMultiplicativelySeparable_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsMultiplicativelySeparable d f ↔ ∃ g : Fin d → ℝ → ℝ, ∀ x, f x = ∏ i, g i (x i) := by
  simp [IsMultiplicativelySeparable]

/-- A planar function $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is additively separable on
$S \subseteq \mathbb{R} \times \mathbb{R}$ if $f(x, y) = g(x) + k(y)$ on $S$ for some
$g, k : \mathbb{R} \to \mathbb{R}$. -/
def IsAdditivelySeparable2On (S : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : Prop :=
  ∃ g k : ℝ → ℝ, ∀ p ∈ S, f p = g p.1 + k p.2

/-- Definitional unfolding of `IsAdditivelySeparable2On`. -/
theorem isAdditivelySeparable2On_def (S : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    IsAdditivelySeparable2On S f = ∃ g k : ℝ → ℝ, ∀ p ∈ S, f p = g p.1 + k p.2 :=
  rfl

/-- Unfolding equivalence for `IsAdditivelySeparable2On`. -/
@[simp, grind =]
theorem isAdditivelySeparable2On_iff {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} :
    IsAdditivelySeparable2On S f ↔ ∃ g k : ℝ → ℝ, ∀ p ∈ S, f p = g p.1 + k p.2 :=
  Iff.rfl

/-- A planar function $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is additively separable if
$f(x, y) = g(x) + k(y)$ everywhere. -/
def IsAdditivelySeparable2 (f : ℝ × ℝ → ℝ) : Prop :=
  IsAdditivelySeparable2On Set.univ f

/-- Definitional unfolding of `IsAdditivelySeparable2`. -/
theorem isAdditivelySeparable2_def (f : ℝ × ℝ → ℝ) :
    IsAdditivelySeparable2 f = IsAdditivelySeparable2On Set.univ f :=
  rfl

/-- Unfolding equivalence for `IsAdditivelySeparable2`. -/
@[simp, grind =]
theorem isAdditivelySeparable2_iff {f : ℝ × ℝ → ℝ} :
    IsAdditivelySeparable2 f ↔ ∃ g k : ℝ → ℝ, ∀ p : ℝ × ℝ, f p = g p.1 + k p.2 := by
  simp [IsAdditivelySeparable2]

/-- A planar function $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is multiplicatively
separable on $S \subseteq \mathbb{R} \times \mathbb{R}$ if $f(x, y) = g(x) k(y)$ on $S$ for some
$g, k : \mathbb{R} \to \mathbb{R}$. -/
def IsMultiplicativelySeparable2On (S : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : Prop :=
  ∃ g k : ℝ → ℝ, ∀ p ∈ S, f p = g p.1 * k p.2

/-- Definitional unfolding of `IsMultiplicativelySeparable2On`. -/
theorem isMultiplicativelySeparable2On_def (S : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    IsMultiplicativelySeparable2On S f = ∃ g k : ℝ → ℝ, ∀ p ∈ S, f p = g p.1 * k p.2 :=
  rfl

/-- Unfolding equivalence for `IsMultiplicativelySeparable2On`. -/
@[simp, grind =]
theorem isMultiplicativelySeparable2On_iff {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} :
    IsMultiplicativelySeparable2On S f ↔ ∃ g k : ℝ → ℝ, ∀ p ∈ S, f p = g p.1 * k p.2 :=
  Iff.rfl

/-- A planar function $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is multiplicatively
separable if $f(x, y) = g(x) k(y)$ everywhere. -/
def IsMultiplicativelySeparable2 (f : ℝ × ℝ → ℝ) : Prop :=
  IsMultiplicativelySeparable2On Set.univ f

/-- Definitional unfolding of `IsMultiplicativelySeparable2`. -/
theorem isMultiplicativelySeparable2_def (f : ℝ × ℝ → ℝ) :
    IsMultiplicativelySeparable2 f = IsMultiplicativelySeparable2On Set.univ f :=
  rfl

/-- Unfolding equivalence for `IsMultiplicativelySeparable2`. -/
@[simp, grind =]
theorem isMultiplicativelySeparable2_iff {f : ℝ × ℝ → ℝ} :
    IsMultiplicativelySeparable2 f ↔ ∃ g k : ℝ → ℝ, ∀ p : ℝ × ℝ, f p = g p.1 * k p.2 := by
  simp [IsMultiplicativelySeparable2]

/-- The squared Euclidean norm $\|x\|^2 = \sum_{i=1}^d x_i^2$ is additively separable. -/
theorem isAdditivelySeparable_norm_sq (d : ℕ) :
    IsAdditivelySeparable d (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) :=
  ⟨fun _ t ↦ t ^ 2, fun x _ ↦ EuclideanSpace.real_norm_sq_eq x⟩

/-- The planar squared radius $x^2 + y^2$ is additively separable. -/
theorem isAdditivelySeparable2_norm_sq :
    IsAdditivelySeparable2 (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) :=
  ⟨fun x ↦ x ^ 2, fun y ↦ y ^ 2, fun _ _ ↦ rfl⟩

/-- Any Gaussian radial profile $\exp(a (x^2 + y^2) + b)$ is multiplicatively separable. -/
theorem isMultiplicativelySeparable2_exp_norm_sq (a b : ℝ) :
    IsMultiplicativelySeparable2 (fun p : ℝ × ℝ ↦ Real.exp (a * (p.1 ^ 2 + p.2 ^ 2) + b)) := by
  refine ⟨fun x ↦ Real.exp (a * x ^ 2 + b), fun y ↦ Real.exp (a * y ^ 2), fun p _ ↦ ?_⟩
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring

/-! ### Two-Dimensional Additive Separability Obstruction -/

private lemma hasDerivAt_sqrt_sq_add_const {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.sqrt (u ^ 2 + c)) (t / Real.sqrt (t ^ 2 + c)) t := by
  have hpos : 0 < t ^ 2 + c := by positivity
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 + c) (2 * t) t := by
    convert (hasDerivAt_pow 2 t).fun_add (hasDerivAt_const t c) using 1
    ring
  convert h1.sqrt hpos.ne' using 1
  field_simp

private lemma hasDerivAt_sqrt_const_add_sq {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.sqrt (c + u ^ 2)) (t / Real.sqrt (c + t ^ 2)) t := by
  have hpos : 0 < c + t ^ 2 := by positivity
  have h1 : HasDerivAt (fun u : ℝ ↦ c + u ^ 2) (2 * t) t := by
    convert (hasDerivAt_const t c).fun_add (hasDerivAt_pow 2 t) using 1
    ring
  convert h1.sqrt hpos.ne' using 1
  field_simp

private lemma contDiff_fst_addend {f : ℝ × ℝ → ℝ} {g k : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f ({(0, 0)}ᶜ))
    (hgk : ∀ p : ℝ × ℝ, p ≠ (0, 0) → f p = g p.1 + k p.2) :
    ContDiff ℝ 2 g := by
  have hmaps : MapsTo (fun x : ℝ ↦ (x, (1 : ℝ))) univ ({(0, 0)}ᶜ) := by
    intro x _ hx
    exact one_ne_zero (Prod.mk.inj hx).2
  have hf1 : ContDiff ℝ 2 (fun x : ℝ ↦ f (x, (1 : ℝ))) :=
    contDiffOn_univ.mp <| hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn hmaps
  have hgeq : g = fun x : ℝ ↦ f (x, (1 : ℝ)) - k 1 := by
    ext x
    have hx : (x, (1 : ℝ)) ≠ (0, 0) := fun h ↦ one_ne_zero (Prod.mk.inj h).2
    linarith [hgk (x, 1) hx]
  rw [hgeq]
  exact hf1.sub contDiff_const

private lemma contDiffOn_radial_profile {f : ℝ × ℝ → ℝ} {h : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f ({(0, 0)}ᶜ))
    (h_rad : ∀ p : ℝ × ℝ, p ≠ (0, 0) → f p = h (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) :
    ContDiffOn ℝ 2 h (Ioi 0) := by
  have hmaps : MapsTo (fun r : ℝ ↦ (r, (0 : ℝ))) (Ioi 0) ({(0, 0)}ᶜ) := by
    intro r hr hp
    exact hr.ne' (Prod.mk.inj hp).1
  have hf0 : ContDiffOn ℝ 2 (fun r : ℝ ↦ f (r, (0 : ℝ))) (Ioi 0) :=
    hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn hmaps
  refine hf0.congr fun r hr ↦ ?_
  have hr_pos : 0 < r := hr
  have hp : (r, (0 : ℝ)) ≠ (0, 0) := fun h ↦ hr_pos.ne' (Prod.mk.inj h).1
  rw [h_rad (r, 0) hp]
  simp [Real.sqrt_sq hr_pos.le]

private lemma deriv_g_eq_radial {h g k : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hh : ContDiffOn ℝ 2 h (Ioi 0))
    (heq : ∀ p : ℝ × ℝ, p ≠ (0, 0) → h (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) = g p.1 + k p.2)
    (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    deriv g x = deriv h (Real.sqrt (x ^ 2 + y ^ 2)) * (x / Real.sqrt (x ^ 2 + y ^ 2)) := by
  have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  have hdiff_h : DifferentiableOn ℝ h (Ioi 0) := hh.differentiableOn (by decide)
  let r : ℝ → ℝ := fun u ↦ Real.sqrt (u ^ 2 + y ^ 2)
  have hr_pos : 0 < r x := Real.sqrt_pos.mpr (by positivity)
  have hd_h : HasDerivAt h (deriv h (r x)) (r x) :=
    (hdiff_h.differentiableAt (Ioi_mem_nhds hr_pos)).hasDerivAt
  have hd_r : HasDerivAt r (x / r x) x := hasDerivAt_sqrt_sq_add_const hy2 x
  have hd_lhs : HasDerivAt (fun u ↦ h (r u)) (deriv h (r x) * (x / r x)) x :=
    hd_h.comp x hd_r
  have hd_g : HasDerivAt g (deriv g x) x := (hg.differentiable (by decide) x).hasDerivAt
  have hd_rhs : HasDerivAt (fun u ↦ g u + k y) (deriv g x) x := by
    convert hd_g.fun_add (hasDerivAt_const x (k y)) using 1
    ring
  have hfun : (fun u ↦ h (r u)) = (fun u ↦ g u + k y) := by
    ext u
    exact heq (u, y) (fun h0 ↦ hy (Prod.mk.inj h0).2)
  rw [hfun] at hd_lhs
  exact hd_rhs.unique hd_lhs

private lemma radial_ode_second_deriv {h g k : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hh : ContDiffOn ℝ 2 h (Ioi 0))
    (heq : ∀ p : ℝ × ℝ, p ≠ (0, 0) → h (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) = g p.1 + k p.2)
    {r : ℝ} (hr : 0 < r) :
    deriv (deriv h) r * r - deriv h r = 0 := by
  have hh1 : ContDiffOn ℝ 1 (deriv h) (Ioi 0) :=
    hh.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hdiff_h : DifferentiableOn ℝ h (Ioi 0) := hh.differentiableOn (by decide)
  have hdiff_dh : DifferentiableOn ℝ (deriv h) (Ioi 0) := hh1.differentiableOn (by decide)
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  let x : ℝ := r / Real.sqrt 2
  have hx : x ≠ 0 := div_ne_zero hr.ne' hsqrt2.ne'
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  let s : ℝ → ℝ := fun u ↦ Real.sqrt (x ^ 2 + u ^ 2)
  have hs_pos : ∀ u : ℝ, 0 < s u := fun u ↦ Real.sqrt_pos.mpr (by positivity)
  have hd_s : HasDerivAt s (x / s x) x := hasDerivAt_sqrt_const_add_sq hx2 x
  have hd_dh : HasDerivAt (deriv h) (deriv (deriv h) (s x)) (s x) :=
    (hdiff_dh.differentiableAt (Ioi_mem_nhds (hs_pos x))).hasDerivAt
  have hd_term1 : HasDerivAt (fun u ↦ deriv h (s u)) (deriv (deriv h) (s x) * (x / s x)) x :=
    hd_dh.comp x hd_s
  have hd_term2 : HasDerivAt (fun u ↦ x / s u) (-(x * (x / s x)) / (s x) ^ 2) x := by
    convert (hasDerivAt_const x x).fun_div hd_s (hs_pos x).ne' using 1
    ring
  let ψ : ℝ → ℝ := fun u ↦ deriv h (s u) * (x / s u)
  have hd_ψ : HasDerivAt ψ
      ((deriv (deriv h) (s x) * (x / s x)) * (x / s x) +
        deriv h (s x) * (-(x * (x / s x)) / (s x) ^ 2)) x :=
    hd_term1.fun_mul hd_term2
  have hψ_ev : ψ =ᶠ[nhds x] fun _ ↦ deriv g x := by
    refine Filter.eventuallyEq_of_mem (compl_singleton_mem_nhds hx) fun u hu ↦ ?_
    exact (deriv_g_eq_radial hg hh heq x hu).symm
  have hd_ψ_zero : HasDerivAt ψ 0 x :=
    (hasDerivAt_const x (deriv g x)).congr_of_eventuallyEq hψ_ev
  have hrel := hd_ψ.unique hd_ψ_zero
  have hsx : s x = r := by
    dsimp [s, x]
    have hsq : (r / Real.sqrt 2) ^ 2 + (r / Real.sqrt 2) ^ 2 = r ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [hsq, Real.sqrt_sq hr.le]
  rw [hsx] at hrel
  have hx_sq : x ^ 2 = r ^ 2 / 2 := by
    dsimp [x]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcleared : (r ^ 2 / 2) * (deriv (deriv h) r * r - deriv h r) = 0 := by
    have hmul : r ^ 3 * ((deriv (deriv h) r * (x / r)) * (x / r) +
        deriv h r * (-(x * (x / r)) / r ^ 2)) = 0 := by
      rw [hrel, mul_zero]
    have hr_ne : r ≠ 0 := hr.ne'
    have h_alg : r ^ 3 * ((deriv (deriv h) r * (x / r)) * (x / r) +
        deriv h r * (-(x * (x / r)) / r ^ 2)) =
        x ^ 2 * (deriv (deriv h) r * r - deriv h r) := by
      field_simp [hr_ne]
      ring
    rw [h_alg, hx_sq] at hmul
    exact hmul
  have hr2_ne : r ^ 2 / 2 ≠ 0 := by positivity
  exact (mul_eq_zero.mp hcleared).resolve_left hr2_ne

private lemma solve_radial_ode_on_Ioi {h : ℝ → ℝ} (hh : ContDiffOn ℝ 2 h (Ioi 0))
    (hode : ∀ r : ℝ, 0 < r → deriv (deriv h) r * r - deriv h r = 0) :
    ∃ c d : ℝ, ∀ r : ℝ, 0 < r → h r = c * r ^ 2 + d := by
  have hh1 : ContDiffOn ℝ 1 (deriv h) (Ioi 0) :=
    hh.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hdiff_h : DifferentiableOn ℝ h (Ioi 0) := hh.differentiableOn (by decide)
  have hdiff_dh : DifferentiableOn ℝ (deriv h) (Ioi 0) := hh1.differentiableOn (by decide)
  let q : ℝ → ℝ := fun r ↦ deriv h r / r
  have hq_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt q 0 r := by
    intro r hr
    have hr_pos : 0 < r := hr
    have hd_dh : HasDerivAt (deriv h) (deriv (deriv h) r) r :=
      (hdiff_dh.differentiableAt (Ioi_mem_nhds hr_pos)).hasDerivAt
    have hzero : (deriv (deriv h) r * r - deriv h r * 1) / r ^ 2 = 0 := by
      rw [mul_one, hode r hr_pos, zero_div]
    rw [← hzero]
    exact hd_dh.fun_div (hasDerivAt_id r) hr_pos.ne'
  obtain ⟨A, hA⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r hr ↦ (hq_deriv r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hq_deriv r hr).deriv)
  let w : ℝ → ℝ := fun r ↦ h r - (A / 2) * r ^ 2
  have hw_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt w 0 r := by
    intro r hr
    have hr_pos : 0 < r := hr
    have hd_h : HasDerivAt h (deriv h r) r :=
      (hdiff_h.differentiableAt (Ioi_mem_nhds hr_pos)).hasDerivAt
    have hd_sq : HasDerivAt (fun t : ℝ ↦ (A / 2) * t ^ 2) ((A / 2) * (2 * r)) r := by
      convert (hasDerivAt_pow 2 r).const_mul (A / 2) using 1
      ring
    have hdh_val : deriv h r = A * r := (div_eq_iff hr_pos.ne').mp (hA r hr)
    convert hd_h.fun_sub hd_sq using 1
    rw [hdh_val]
    ring
  obtain ⟨d, hd⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r hr ↦ (hw_deriv r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hw_deriv r hr).deriv)
  refine ⟨A / 2, d, fun r hr ↦ ?_⟩
  have hwr := hd r hr
  dsimp [w] at hwr
  linarith

/-- **Two-dimensional separability obstruction**: if
$f : \mathbb{R}^2 \setminus \{0\} \to \mathbb{R}$ is $C^2$, radial
($f(x, y) = h(\sqrt{x^2 + y^2})$), and additively separable on
$\mathbb{R}^2 \setminus \{0\}$, then there exist constants $c, d \in \mathbb{R}$ such that
$h(r) = c r^2 + d$ for all $r > 0$ and $f(x, y) = c (x^2 + y^2) + d$ for all
$(x, y) \neq (0, 0)$. -/
theorem separability_obstruction_2d {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f ({(0, 0)}ᶜ))
    (h_rad : ∃ h : ℝ → ℝ, ∀ p : ℝ × ℝ, p ≠ (0, 0) → f p = h (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)))
    (h_sep : IsAdditivelySeparable2On ({(0, 0)}ᶜ) f) :
    ∃ c d : ℝ,
      (∀ h : ℝ → ℝ, (∀ p : ℝ × ℝ, p ≠ (0, 0) → f p = h (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) →
        ∀ r : ℝ, 0 < r → h r = c * r ^ 2 + d) ∧
      (∀ p : ℝ × ℝ, p ≠ (0, 0) → f p = c * (p.1 ^ 2 + p.2 ^ 2) + d) := by
  obtain ⟨h₀, hh₀⟩ := h_rad
  obtain ⟨g, k, hgk⟩ := h_sep
  have hg : ContDiff ℝ 2 g := contDiff_fst_addend hf (fun p hp ↦ hgk p hp)
  have hh : ContDiffOn ℝ 2 h₀ (Ioi 0) := contDiffOn_radial_profile hf hh₀
  have heq : ∀ p : ℝ × ℝ, p ≠ (0, 0) →
      h₀ (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) = g p.1 + k p.2 := by
    intro p hp
    rw [← hh₀ p hp, hgk p hp]
  obtain ⟨c, d, hcd⟩ :=
    solve_radial_ode_on_Ioi hh (fun r hr ↦ radial_ode_second_deriv hg hh heq hr)
  have hf_quad : ∀ p : ℝ × ℝ, p ≠ (0, 0) → f p = c * (p.1 ^ 2 + p.2 ^ 2) + d := by
    intro p hp
    have hp_sq_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      by_contra hle
      push Not at hle
      have hp1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have hp2 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      exact hp (Prod.ext hp1 hp2)
    have hr_pos : 0 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_pos.mpr hp_sq_pos
    rw [hh₀ p hp, hcd _ hr_pos, Real.sq_sqrt hp_sq_pos.le]
  refine ⟨c, d, fun h hh r hr ↦ ?_, hf_quad⟩
  have hp : (r, (0 : ℝ)) ≠ (0, 0) := fun h0 ↦ hr.ne' (Prod.mk.inj h0).1
  have h1 := hh (r, 0) hp
  have h2 := hf_quad (r, 0) hp
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_sq hr.le] at h1 h2
  linarith

/-- Formulation of the two-dimensional separability obstruction on `EuclideanSpace ℝ (Fin 2)`. -/
theorem separability_obstruction_finTwo {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiffOn ℝ 2 f ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ))
    (h_rad : ∃ h : ℝ → ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → f x = h ‖x‖)
    (h_sep : IsAdditivelySeparableOn 2 ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ) f) :
    ∃ c d : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → f x = c * ‖x‖ ^ 2 + d := by
  let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
  have hφ_cont : ContDiff ℝ 2 φ := by
    have hlin : φ = fun p : ℝ × ℝ ↦
        p.1 • EuclideanSpace.single (0 : Fin 2) 1 + p.2 • EuclideanSpace.single (1 : Fin 2) 1 := by
      ext p i
      fin_cases i <;> simp [φ, EuclideanSpace.single]
    rw [hlin]
    exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)
  have hφ_ne : ∀ {p : ℝ × ℝ}, p ≠ (0, 0) → φ p ≠ 0 := by
    intro p hp h0
    apply hp
    ext
    · simpa [φ] using congrFun (congrArg WithLp.ofLp h0) 0
    · simpa [φ] using congrFun (congrArg WithLp.ofLp h0) 1
  have hφ_norm : ∀ p : ℝ × ℝ, ‖φ p‖ = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
    intro p
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [φ, Real.norm_eq_abs, sq_abs]
  have hmaps : MapsTo φ ({(0, 0)}ᶜ) ({(0 : EuclideanSpace ℝ (Fin 2))}ᶜ) :=
    fun _ hp ↦ hφ_ne hp
  obtain ⟨h, hh⟩ := h_rad
  obtain ⟨g, hg⟩ := h_sep
  have hfφ_rad : ∃ h' : ℝ → ℝ,
      ∀ p : ℝ × ℝ, p ≠ (0, 0) → (f ∘ φ) p = h' (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) := by
    refine ⟨h, fun p hp ↦ ?_⟩
    simp only [Function.comp_apply, hh (φ p) (hφ_ne hp), hφ_norm p]
  have hfφ_sep : IsAdditivelySeparable2On ({(0, 0)}ᶜ) (f ∘ φ) := by
    refine ⟨g 0, g 1, fun p hp ↦ ?_⟩
    simp only [Function.comp_apply, hg (φ p) (hφ_ne hp), Fin.sum_univ_two]
    rfl
  obtain ⟨c, d, _, hcd⟩ := separability_obstruction_2d (hf.comp hφ_cont.contDiffOn hmaps)
    hfφ_rad hfφ_sep
  refine ⟨c, d, fun x hx ↦ ?_⟩
  let p : ℝ × ℝ := (x 0, x 1)
  have hφp : φ p = x := by
    ext i
    fin_cases i <;> rfl
  have hp_ne : p ≠ (0, 0) := fun h0 ↦ hx (by rw [← hφp, h0]; ext i; fin_cases i <;> rfl)
  have hnorm_sq : ‖x‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  calc
    f x = (f ∘ φ) p := by simp [hφp]
    _ = c * (p.1 ^ 2 + p.2 ^ 2) + d := hcd p hp_ne
    _ = c * ‖x‖ ^ 2 + d := by rw [hnorm_sq]

/-! ### Multiplicative Separability Obstruction -/

/-- **Two-dimensional multiplicative separability obstruction**: if
$f : \mathbb{R}^2 \setminus \{0\} \to (0, \infty)$ is $C^2$, radial, and multiplicatively separable
on $\mathbb{R}^2 \setminus \{0\}$, then there exist $a, b \in \mathbb{R}$ such that
$f(x, y) = \exp(a (x^2 + y^2) + b)$ for all $(x, y) \neq (0, 0)$. -/
theorem multiplicative_separability_obstruction_2d {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f ({(0, 0)}ᶜ))
    (hf_pos : ∀ p : ℝ × ℝ, p ≠ (0, 0) → 0 < f p)
    (h_rad : ∃ h : ℝ → ℝ, ∀ p : ℝ × ℝ, p ≠ (0, 0) → f p = h (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)))
    (h_sep : IsMultiplicativelySeparable2On ({(0, 0)}ᶜ) f) :
    ∃ a b : ℝ, ∀ p : ℝ × ℝ, p ≠ (0, 0) → f p = Real.exp (a * (p.1 ^ 2 + p.2 ^ 2) + b) := by
  obtain ⟨h, hh⟩ := h_rad
  obtain ⟨g, k, hgk⟩ := h_sep
  have hg_ne : ∀ x : ℝ, g x ≠ 0 := by
    intro x hgx
    have hp : (x, (1 : ℝ)) ≠ (0, 0) := fun h0 ↦ one_ne_zero (Prod.mk.inj h0).2
    have hpos := hf_pos (x, 1) hp
    rw [hgk (x, 1) hp, hgx, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have hk_ne : ∀ y : ℝ, k y ≠ 0 := by
    intro y hky
    have hp : ((1 : ℝ), y) ≠ (0, 0) := fun h0 ↦ one_ne_zero (Prod.mk.inj h0).1
    have hpos := hf_pos (1, y) hp
    rw [hgk (1, y) hp, hky, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hlog_cd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ Real.log (f p)) ({(0, 0)}ᶜ) :=
    hf.log fun p hp ↦ (hf_pos p hp).ne'
  have hlog_rad : ∃ h' : ℝ → ℝ, ∀ p : ℝ × ℝ, p ≠ (0, 0) →
      Real.log (f p) = h' (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) :=
    ⟨fun r ↦ Real.log (h r), fun p hp ↦ by rw [hh p hp]⟩
  have hlog_sep : IsAdditivelySeparable2On ({(0, 0)}ᶜ) (fun p : ℝ × ℝ ↦ Real.log (f p)) := by
    refine ⟨fun x ↦ Real.log (g x), fun y ↦ Real.log (k y), fun p hp ↦ ?_⟩
    dsimp only
    rw [hgk p hp, Real.log_mul (hg_ne p.1) (hk_ne p.2)]
  obtain ⟨a, b, _, hab⟩ := separability_obstruction_2d hlog_cd hlog_rad hlog_sep
  refine ⟨a, b, fun p hp ↦ ?_⟩
  rw [← Real.exp_log (hf_pos p hp), hab p hp]

/-! ### Higher-Dimensional Separability Obstruction and 1D Sharpness -/

/-- **Higher-dimensional separability obstruction**: for $d \ge 2$, any $C^2$ radial function
$f : \mathbb{R}^d \setminus \{0\} \to \mathbb{R}$ that is additively separable on
$\mathbb{R}^d \setminus \{0\}$ has the quadratic form $f(x) = c \|x\|^2 + c_0$ on
$\mathbb{R}^d \setminus \{0\}$. -/
theorem separability_obstruction_higher_dim {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ 2 f ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ))
    (h_rad : ∃ h : ℝ → ℝ, ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → f x = h ‖x‖)
    (h_sep : IsAdditivelySeparableOn d ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ) f) :
    ∃ c c₀ : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → f x = c * ‖x‖ ^ 2 + c₀ := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := Fin.ne_of_val_ne Nat.zero_ne_one
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ 1
  let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin d) := fun p ↦ p.1 • e₀ + p.2 • e₁
  have hφ_apply : ∀ (p : ℝ × ℝ) (k : Fin d),
      (φ p) k = (if k = i₀ then p.1 else 0) + (if k = i₁ then p.2 else 0) := by
    intro p k
    simp [φ, e₀, e₁, EuclideanSpace.single, PiLp.single_apply]
  have hφ_i₀ : ∀ p : ℝ × ℝ, (φ p) i₀ = p.1 := by
    intro p
    simp [hφ_apply, hi₀₁]
  have hφ_i₁ : ∀ p : ℝ × ℝ, (φ p) i₁ = p.2 := by
    intro p
    simp [hφ_apply, hi₀₁.symm]
  have hφ_ne : ∀ {p : ℝ × ℝ}, p ≠ (0, 0) → φ p ≠ 0 := by
    intro p hp h0
    apply hp
    ext
    · simpa [hφ_i₀ p] using congrFun (congrArg WithLp.ofLp h0) i₀
    · simpa [hφ_i₁ p] using congrFun (congrArg WithLp.ofLp h0) i₁
  have hφ_norm : ∀ p : ℝ × ℝ, ‖φ p‖ = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
    intro p
    have hsq : ‖φ p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hterm : ∀ k : Fin d,
          ((φ p) k) ^ 2 = (if k = i₀ then p.1 ^ 2 else 0) + (if k = i₁ then p.2 ^ 2 else 0) := by
        intro k
        rw [hφ_apply]
        by_cases hk0 : k = i₀
        · subst hk0; simp [hi₀₁]
        · by_cases hk1 : k = i₁
          · subst hk1; simp [hi₀₁.symm]
          · simp [hk0, hk1]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Real.sqrt_sq (norm_nonneg (φ p)), hsq]
  have hφ_cont : ContDiff ℝ 2 φ :=
    (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)
  have hmaps : MapsTo φ ({(0, 0)}ᶜ) ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ) :=
    fun _ hp ↦ hφ_ne hp
  obtain ⟨h, hh⟩ := h_rad
  obtain ⟨g, hg⟩ := h_sep
  have hfφ_rad : ∀ p : ℝ × ℝ, p ≠ (0, 0) →
      (f ∘ φ) p = h (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) := by
    intro p hp
    simp only [Function.comp_apply, hh (φ p) (hφ_ne hp), hφ_norm p]
  have hfφ_sep : IsAdditivelySeparable2On ({(0, 0)}ᶜ) (f ∘ φ) := by
    let C : ℝ := ∑ k : Fin d, if k ≠ i₀ ∧ k ≠ i₁ then g k 0 else 0
    refine ⟨fun t ↦ g i₀ t + C, g i₁, fun p hp ↦ ?_⟩
    simp only [Function.comp_apply, hg (φ p) (hφ_ne hp)]
    have hsum : ∀ k : Fin d, g k ((φ p) k) =
        (if k = i₀ then g i₀ p.1 else 0) + (if k = i₁ then g i₁ p.2 else 0) +
          (if k ≠ i₀ ∧ k ≠ i₁ then g k 0 else 0) := by
      intro k
      by_cases hk0 : k = i₀
      · subst hk0; simp [hφ_i₀ p, hi₀₁]
      · by_cases hk1 : k = i₁
        · subst hk1; simp [hφ_i₁ p, hi₀₁.symm]
        · have h0 : (φ p) k = 0 := by simp [hφ_apply, hk0, hk1]
          simp [hk0, hk1, h0]
    simp_rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    dsimp [C]
    ring
  obtain ⟨c, c₀, h_prof, _⟩ := separability_obstruction_2d (hf.comp hφ_cont.contDiffOn hmaps)
    ⟨h, hfφ_rad⟩ hfφ_sep
  refine ⟨c, c₀, fun x hx ↦ ?_⟩
  rw [hh x hx, h_prof h hfφ_rad ‖x‖ (norm_pos_iff.mpr hx)]

/-- Corollary of `separability_obstruction_higher_dim` formulated directly with
`Function.IsRadial`. -/
theorem separability_obstruction_higher_dim_of_isRadialFunction {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ 2 f ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ))
    (h_rad : Function.IsRadial f)
    (h_sep : IsAdditivelySeparableOn d ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ) f) :
    ∃ c c₀ : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → f x = c * ‖x‖ ^ 2 + c₀ := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have h_rad' : ∃ h : ℝ → ℝ, ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → f x = h ‖x‖ := by
    refine ⟨fun r ↦ f (r • e₀), fun x _ ↦ h_rad ?_⟩
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg x), he₀, mul_one]
  exact separability_obstruction_higher_dim hd hf h_rad' h_sep

/-- **Dimension-one sharpness witness**: in $d = 1$, $f(x) = \|x\|^{-1}$ is $C^2$ on
$\mathbb{R}^1 \setminus \{0\}$, radial, and additively separable on $\mathbb{R}^1 \setminus \{0\}$,
yet is not of the quadratic form $c \|x\|^2 + c_0$. -/
theorem exists_radial_additivelySeparable_not_quadratic_dim_one :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      ContDiffOn ℝ 2 f ({(0 : EuclideanSpace ℝ (Fin 1))}ᶜ) ∧
      Function.IsRadial f ∧
      (∃ h : ℝ → ℝ, ∀ x : EuclideanSpace ℝ (Fin 1), x ≠ 0 → f x = h ‖x‖) ∧
      IsAdditivelySeparableOn 1 ({(0 : EuclideanSpace ℝ (Fin 1))}ᶜ) f ∧
      ¬ ∃ c c₀ : ℝ, ∀ x : EuclideanSpace ℝ (Fin 1), x ≠ 0 → f x = c * ‖x‖ ^ 2 + c₀ := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖⁻¹
  refine ⟨f, ?_, fun {_ _} h ↦ by simp [f, h], ⟨fun r ↦ r⁻¹, fun _ _ ↦ rfl⟩, ?_, ?_⟩
  · exact (contDiffOn_id.norm ℝ (fun _ hx ↦ hx)).inv fun _ hx ↦ norm_ne_zero_iff.mpr hx
  · refine ⟨fun _ t ↦ |t|⁻¹, fun x _ ↦ ?_⟩
    simp only [f, Fin.sum_univ_one]
    have hnorm : ‖x‖ = |x 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
    rw [hnorm]
  · rintro ⟨c, c₀, hquad⟩
    let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he_norm : ‖e‖ = 1 := by simp [e]
    have hx1 : (1 : ℝ) • e ≠ 0 := by simp [e]
    have hx2 : (2 : ℝ) • e ≠ 0 := by
      intro h0
      have := congrArg norm h0
      rw [norm_smul, he_norm, norm_zero] at this
      norm_num at this
    have hx3 : (3 : ℝ) • e ≠ 0 := by
      intro h0
      have := congrArg norm h0
      rw [norm_smul, he_norm, norm_zero] at this
      norm_num at this
    have h1 := hquad ((1 : ℝ) • e) hx1
    have h2 := hquad ((2 : ℝ) • e) hx2
    have h3 := hquad ((3 : ℝ) • e) hx3
    have hn1 : ‖(1 : ℝ) • e‖ = 1 := by rw [norm_smul, he_norm]; norm_num
    have hn2 : ‖(2 : ℝ) • e‖ = 2 := by rw [norm_smul, he_norm]; norm_num
    have hn3 : ‖(3 : ℝ) • e‖ = 3 := by rw [norm_smul, he_norm]; norm_num
    simp only [f, hn1, hn2, hn3] at h1 h2 h3
    linarith

/-! ### Coordinate-Wise Müntz-Szász Network Obstruction -/

/-- Evaluation of a coordinate-wise Müntz-Szász network with weights $a \in \mathbb{R}^{d \times K}$
and exponents $\mu \in \mathbb{R}^K$:
$\phi_{\mathrm{MSN\text{-}coord}}(x) = \sum_{i=1}^d \sum_{k=1}^K a_{ik} |x_i|^{\mu_k}$. -/
noncomputable def msnCoordEval (d K : ℕ) (a : Fin d → Fin K → ℝ) (μ : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ k : Fin K, a i k * |x i| ^ μ k

/-- Definitional unfolding of `msnCoordEval`. -/
theorem msnCoordEval_def (d K : ℕ) (a : Fin d → Fin K → ℝ) (μ : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    msnCoordEval d K a μ x = ∑ i : Fin d, ∑ k : Fin K, a i k * |x i| ^ μ k :=
  rfl

/-- Pointwise evaluation rewrite for `msnCoordEval`. -/
@[simp, grind =]
theorem msnCoordEval_apply (d K : ℕ) (a : Fin d → Fin K → ℝ) (μ : Fin K → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    msnCoordEval d K a μ x = ∑ i : Fin d, ∑ k : Fin K, a i k * |x i| ^ μ k :=
  rfl

/-- Every coordinate-wise Müntz-Szász network is additively separable on $\mathbb{R}^d$. -/
theorem isAdditivelySeparable_msnCoordEval (d K : ℕ) (a : Fin d → Fin K → ℝ) (μ : Fin K → ℝ) :
    IsAdditivelySeparable d (msnCoordEval d K a μ) :=
  ⟨fun i t ↦ ∑ k : Fin K, a i k * |t| ^ μ k, fun _ _ ↦ rfl⟩

/-- Every coordinate-wise Müntz-Szász network is additively separable on any subset $S$. -/
theorem isAdditivelySeparableOn_msnCoordEval (d K : ℕ) (a : Fin d → Fin K → ℝ) (μ : Fin K → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsAdditivelySeparableOn d S (msnCoordEval d K a μ) :=
  ⟨fun i t ↦ ∑ k : Fin K, a i k * |t| ^ μ k, fun _ _ ↦ rfl⟩

/-- For $d \ge 2$, no coordinate-wise Müntz-Szász network can agree with $\log \|x\|$ on
$\mathbb{R}^d \setminus \{0\}$. -/
theorem msnCoord_ne_log_norm {d K : ℕ} (hd : 2 ≤ d) (a : Fin d → Fin K → ℝ) (μ : Fin K → ℝ) :
    ¬ ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → msnCoordEval d K a μ x = Real.log ‖x‖ := by
  intro heq
  have hf_cd : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.log ‖x‖)
      ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ) :=
    (contDiffOn_id.norm ℝ (fun _ hx ↦ hx)).log fun _ hx ↦ norm_ne_zero_iff.mpr hx
  have hf_rad : ∃ h : ℝ → ℝ, ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → Real.log ‖x‖ = h ‖x‖ :=
    ⟨Real.log, fun _ _ ↦ rfl⟩
  have hf_sep : IsAdditivelySeparableOn d ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
      (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.log ‖x‖) := by
    refine ⟨fun i t ↦ ∑ k : Fin K, a i k * |t| ^ μ k, fun x hx ↦ ?_⟩
    dsimp only
    rw [← heq x hx, msnCoordEval_apply]
  obtain ⟨c, c₀, hquad⟩ := separability_obstruction_higher_dim hd hf_cd hf_rad hf_sep
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hx1 : (1 : ℝ) • e₀ ≠ 0 := by
    intro h0
    have := congrArg norm h0
    rw [norm_smul, he₀_norm, norm_zero] at this
    norm_num at this
  have hx2 : (2 : ℝ) • e₀ ≠ 0 := by
    intro h0
    have := congrArg norm h0
    rw [norm_smul, he₀_norm, norm_zero] at this
    norm_num at this
  have hx4 : (4 : ℝ) • e₀ ≠ 0 := by
    intro h0
    have := congrArg norm h0
    rw [norm_smul, he₀_norm, norm_zero] at this
    norm_num at this
  have h1 := hquad ((1 : ℝ) • e₀) hx1
  have h2 := hquad ((2 : ℝ) • e₀) hx2
  have h4 := hquad ((4 : ℝ) • e₀) hx4
  have hn1 : ‖(1 : ℝ) • e₀‖ = 1 := by rw [norm_smul, he₀_norm]; norm_num
  have hn2 : ‖(2 : ℝ) • e₀‖ = 2 := by rw [norm_smul, he₀_norm]; norm_num
  have hn4 : ‖(4 : ℝ) • e₀‖ = 4 := by rw [norm_smul, he₀_norm]; norm_num
  rw [hn1, Real.log_one] at h1
  rw [hn2] at h2
  rw [hn4] at h4
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4eq : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4eq, Real.log_mul two_ne_zero two_ne_zero]
    ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith

/-- For $d \ge 2$ and $\alpha \notin \{0, 2\}$, no coordinate-wise Müntz-Szász network can agree
with $\|x\|^\alpha$ on $\mathbb{R}^d \setminus \{0\}$. -/
theorem msnCoord_ne_norm_rpow {d K : ℕ} (hd : 2 ≤ d) (a : Fin d → Fin K → ℝ) (μ : Fin K → ℝ)
    {α : ℝ} (hα₀ : α ≠ 0) (hα₂ : α ≠ 2) :
    ¬ ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → msnCoordEval d K a μ x = ‖x‖ ^ α := by
  intro heq
  have hf_cd : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ α)
      ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ) :=
    (contDiffOn_id.norm ℝ (fun _ hx ↦ hx)).rpow_const_of_ne fun _ hx ↦ norm_ne_zero_iff.mpr hx
  have hf_rad : ∃ h : ℝ → ℝ, ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → ‖x‖ ^ α = h ‖x‖ :=
    ⟨fun r ↦ r ^ α, fun _ _ ↦ rfl⟩
  have hf_sep : IsAdditivelySeparableOn d ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ α) := by
    refine ⟨fun i t ↦ ∑ k : Fin K, a i k * |t| ^ μ k, fun x hx ↦ ?_⟩
    dsimp only
    rw [← heq x hx, msnCoordEval_apply]
  obtain ⟨c, c₀, hquad⟩ := separability_obstruction_higher_dim hd hf_cd hf_rad hf_sep
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hx1 : (1 : ℝ) • e₀ ≠ 0 := by
    intro h0
    have := congrArg norm h0
    rw [norm_smul, he₀_norm, norm_zero] at this
    norm_num at this
  have hx2 : (2 : ℝ) • e₀ ≠ 0 := by
    intro h0
    have := congrArg norm h0
    rw [norm_smul, he₀_norm, norm_zero] at this
    norm_num at this
  have hx4 : (4 : ℝ) • e₀ ≠ 0 := by
    intro h0
    have := congrArg norm h0
    rw [norm_smul, he₀_norm, norm_zero] at this
    norm_num at this
  have h1 := hquad ((1 : ℝ) • e₀) hx1
  have h2 := hquad ((2 : ℝ) • e₀) hx2
  have h4 := hquad ((4 : ℝ) • e₀) hx4
  have hn1 : ‖(1 : ℝ) • e₀‖ = 1 := by rw [norm_smul, he₀_norm]; norm_num
  have hn2 : ‖(2 : ℝ) • e₀‖ = 2 := by rw [norm_smul, he₀_norm]; norm_num
  have hn4 : ‖(4 : ℝ) • e₀‖ = 4 := by rw [norm_smul, he₀_norm]; norm_num
  rw [hn1, Real.one_rpow] at h1
  rw [hn2] at h2
  rw [hn4] at h4
  have h4pow : (4 : ℝ) ^ α = ((2 : ℝ) ^ α) ^ 2 := by
    have h4eq : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4eq, Real.mul_rpow zero_le_two zero_le_two, sq]
  have hquad_t : ((2 : ℝ) ^ α - 1) * ((2 : ℝ) ^ α - 4) = 0 := by
    nlinarith [h1, h2, h4, h4pow]
  rcases mul_eq_zero.mp hquad_t with ht1 | ht4
  · have ht1' : (2 : ℝ) ^ α = (2 : ℝ) ^ (0 : ℝ) := by
      rw [Real.rpow_zero]
      linarith
    exact hα₀ ((Real.rpow_right_inj zero_lt_two (by norm_num)).mp ht1')
  · have ht4' : (2 : ℝ) ^ α = (2 : ℝ) ^ (2 : ℝ) := by
      have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      linarith
    exact hα₂ ((Real.rpow_right_inj zero_lt_two (by norm_num)).mp ht4')

/-- Sharpness at $\alpha = 0$: for $d \ge 1$ and $K \ge 1$, a coordinate-wise Müntz-Szász network
can represent the constant radial function $x \mapsto 1 = \|x\|^0$. -/
theorem exists_msnCoord_eq_one {d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) :
    ∃ (a : Fin d → Fin K → ℝ) (μ : Fin K → ℝ),
      ∀ x : EuclideanSpace ℝ (Fin d), msnCoordEval d K a μ x = 1 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let k₀ : Fin K := ⟨0, by omega⟩
  refine ⟨fun i k ↦ if i = i₀ ∧ k = k₀ then 1 else 0, fun _ ↦ 0, fun x ↦ ?_⟩
  rw [msnCoordEval_apply]
  have hinner : ∀ i : Fin d,
      (∑ k : Fin K, (if i = i₀ ∧ k = k₀ then (1 : ℝ) else 0) * |x i| ^ (0 : ℝ)) =
        if i = i₀ then 1 else 0 := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp [Finset.sum_ite_eq']
    · simp [hi]
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Sharpness at $\alpha = 2$: for $K \ge 1$, a coordinate-wise Müntz-Szász network can
represent the quadratic radial function $x \mapsto \|x\|^2$. -/
theorem exists_msnCoord_eq_norm_sq {d K : ℕ} (hK : 1 ≤ K) :
    ∃ (a : Fin d → Fin K → ℝ) (μ : Fin K → ℝ),
      ∀ x : EuclideanSpace ℝ (Fin d), msnCoordEval d K a μ x = ‖x‖ ^ 2 := by
  let k₀ : Fin K := ⟨0, by omega⟩
  refine ⟨fun _ k ↦ if k = k₀ then 1 else 0, fun _ ↦ 2, fun x ↦ ?_⟩
  rw [msnCoordEval_apply, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrpow : |x i| ^ (2 : ℝ) = (x i) ^ 2 := by
    rw [Real.rpow_two, sq_abs]
  simp [hrpow, Finset.sum_ite_eq']

end Papers.arxiv_2602_08419

end
