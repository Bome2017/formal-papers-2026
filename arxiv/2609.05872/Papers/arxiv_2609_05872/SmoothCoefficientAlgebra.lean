module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuhe Liu, "An Algebraic Proof of
   Gauge-Fixing Independence", arXiv:2609.05872 (v1), https://arxiv.org/abs/2609.05872. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05872.BRSTWardIdentities
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Smooth Coefficient Algebra, Free Exponent, and Example 4.15

Formalizes the smooth complex coefficient algebra $A = C^\infty(I, \mathbb{C})$, Example 4.15, and
Remark 4.16 of Jiuhe Liu, "An Algebraic Proof of Gauge-Fixing Independence" (`arXiv:2609.05872v1`):

* General derivation product rule (`derivation_finset_prod`) and matrix-inverse variational
  formula (`deriv_nonsing_inv_apply`);
* Smooth complex function $\mathbb{C}$-algebra $C^\infty(I, \mathbb{C})$ (`SmoothComplexOn I`),
  pointwise nonvanishing unit characterization (`isUnit_smoothComplexOn_iff`), and the coordinate
  derivation $\frac{\partial}{\partial t}$ (`smoothDeriv`) on an open set $I \subseteq \mathbb{R}$;
* Example 4.15 (`exists_smooth_wickExpectation_deriv_ne`), exhibiting a concrete smooth family on
  $I = \mathbb{R}$ for which $\frac{\partial}{\partial t}\langle \theta \rangle_{B, P} \ne
  \langle \frac{\partial}{\partial t}\theta \rangle_{B, P}$;
* Remark 4.16 (`freeExponent`, `seriesDeriv_freeExponent`,
  `wickExpectation_seriesDeriv_freeExponent`).

## Main declarations

* `derivation_finset_prod`, `deriv_nonsing_inv_apply`: derivation rules for finite products and
  nonsingular matrix inverses.
* `SmoothComplexOn`, `isUnit_smoothComplexOn_iff`, `smoothDeriv`: smooth complex coefficient
  algebra $C^\infty(I, \mathbb{C})$ and $\partial / \partial t$.
* `exists_smooth_wickExpectation_deriv_ne`: Example 4.15 non-commutativity of $\partial_t$ with
  $\langle \cdot \rangle_{B, P}$.
* `freeExponent`, `seriesDeriv_freeExponent`, `wickExpectation_seriesDeriv_freeExponent`:
  Remark 4.16 formal free exponent and its $t$-derivative expectation.

## Source correspondence

* `Algebraic_Proof_of_Gauge_Fixing_Independence.tex`:
  Example 4.15 and Remark 4.16 (lines 688--714) of `arXiv:2609.05872v1`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_05872

open scoped BigOperators ContDiff Topology
open FormalBRSTSeries

section MatrixAndProductDerivations

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Product rule for a derivation `dt : Derivation R A A` over a finite set `S`. -/
theorem derivation_finset_prod {ι : Type*} [DecidableEq ι] (dt : Derivation R A A)
    (S : Finset ι) (F : ι → A) :
    dt (∏ i ∈ S, F i) = ∑ k ∈ S, dt (F k) * ∏ i ∈ S.erase k, F i := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm, ih,
      Finset.mul_sum, Finset.sum_insert ha, Finset.erase_insert ha]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hka : k ≠ a := fun heq ↦ ha (heq ▸ hk)
      rw [Finset.erase_insert_of_ne hka.symm,
        Finset.prod_insert (fun hm ↦ ha (Finset.mem_of_mem_erase hm))]
      ring

/-- Variational formula for the entries of a nonsingular matrix inverse:
$\partial_t (M^{-1})_{x, y} = -\sum_{u, v} (M^{-1})_{x, u} (\partial_t M_{u, v}) (M^{-1})_{v, y}$.
-/
theorem deriv_nonsing_inv_apply {d : ℕ} (dt : Derivation R A A)
    {M : Matrix (Fin d) (Fin d) A} (hM : IsUnit M.det) (x y : Fin d) :
    dt ((M⁻¹) x y) =
      -∑ u : Fin d, ∑ v : Fin d, (M⁻¹) x u * dt (M u v) * (M⁻¹) v y := by
  have hright : ∀ u : Fin d,
      (∑ v : Fin d, dt (M u v) * (M⁻¹) v y) +
        (∑ v : Fin d, M u v * dt ((M⁻¹) v y)) = 0 := by
    intro u
    have hid : (∑ v : Fin d, M u v * (M⁻¹) v y) = if u = y then 1 else 0 := by
      have hm : (∑ v : Fin d, M u v * (M⁻¹) v y) = (M * M⁻¹) u y := Matrix.mul_apply.symm
      rw [hm, Matrix.mul_nonsing_inv M hM, Matrix.one_apply]
    have hd : dt (∑ v : Fin d, M u v * (M⁻¹) v y) = 0 := by
      rw [hid]
      split_ifs <;> simp
    rw [map_sum] at hd
    rw [← Finset.sum_add_distrib, ← hd]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have hcomb :
      (∑ u : Fin d, (M⁻¹) x u * ∑ v : Fin d, dt (M u v) * (M⁻¹) v y) +
        (∑ u : Fin d, (M⁻¹) x u * ∑ v : Fin d, M u v * dt ((M⁻¹) v y)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [← mul_add, hright u, mul_zero]
  have hsecond :
      (∑ u : Fin d, (M⁻¹) x u * ∑ v : Fin d, M u v * dt ((M⁻¹) v y)) = dt ((M⁻¹) x y) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep : ∀ v : Fin d,
        (∑ u : Fin d, (M⁻¹) x u * (M u v * dt ((M⁻¹) v y))) =
          (if x = v then 1 else 0) * dt ((M⁻¹) v y) := by
      intro v
      have hpull : (∑ u : Fin d, (M⁻¹) x u * (M u v * dt ((M⁻¹) v y))) =
          (∑ u : Fin d, (M⁻¹) x u * M u v) * dt ((M⁻¹) v y) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ ↦ by ring
      have hm : (∑ u : Fin d, (M⁻¹) x u * M u v) = (M⁻¹ * M) x v := Matrix.mul_apply.symm
      rw [hpull, hm, Matrix.nonsing_inv_mul M hM, Matrix.one_apply]
    rw [Finset.sum_congr rfl fun v _ ↦ hstep v]
    simp
  have hfirst :
      (∑ u : Fin d, (M⁻¹) x u * ∑ v : Fin d, dt (M u v) * (M⁻¹) v y) =
        ∑ u : Fin d, ∑ v : Fin d, (M⁻¹) x u * dt (M u v) * (M⁻¹) v y := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hfirst, hsecond] at hcomb
  exact eq_neg_of_add_eq_zero_right hcomb

end MatrixAndProductDerivations

section SmoothComplexAlgebra

/-- Zero-extension of a function $f : I \to \mathbb{C}$ to $\mathbb{R} \to \mathbb{C}$. -/
noncomputable def extZeroOn {I : Set ℝ} (f : I → ℂ) (t : ℝ) : ℂ := by
  classical
  exact if ht : t ∈ I then f ⟨t, ht⟩ else 0

theorem extZeroOn_of_mem {I : Set ℝ} (f : I → ℂ) {t : ℝ} (ht : t ∈ I) :
    extZeroOn f t = f ⟨t, ht⟩ := by
  unfold extZeroOn
  classical
  simp [ht]

theorem extZeroOn_coe {I : Set ℝ} (f : I → ℂ) (t : I) :
    extZeroOn f t.1 = f t :=
  extZeroOn_of_mem f t.2

/-- The $\mathbb{C}$-subalgebra $C^\infty(I, \mathbb{C}) \subseteq (I \to \mathbb{C})$ of smooth
complex-valued functions on $I \subseteq \mathbb{R}$. -/
noncomputable def SmoothComplexSubalgebra (I : Set ℝ) : Subalgebra ℂ (I → ℂ) where
  carrier := { f : I → ℂ | ContDiffOn ℝ ∞ (extZeroOn f) I }
  mul_mem' {f g} hf hg :=
    (hf.mul hg).congr fun x hx ↦ by simp [extZeroOn_of_mem _ hx]
  one_mem' :=
    (contDiffOn_const (c := (1 : ℂ))).congr fun x hx ↦ by simp [extZeroOn_of_mem _ hx]
  add_mem' {f g} hf hg :=
    (hf.add hg).congr fun x hx ↦ by simp [extZeroOn_of_mem _ hx]
  zero_mem' :=
    (contDiffOn_const (c := (0 : ℂ))).congr fun x hx ↦ by simp [extZeroOn_of_mem _ hx]
  algebraMap_mem' c :=
    (contDiffOn_const (c := c)).congr fun x hx ↦ by simp [extZeroOn_of_mem _ hx]

theorem mem_smoothComplexSubalgebra_iff {I : Set ℝ} {f : I → ℂ} :
    f ∈ SmoothComplexSubalgebra I ↔ ContDiffOn ℝ ∞ (extZeroOn f) I := by rfl

/-- Type of smooth complex-valued functions $C^\infty(I, \mathbb{C})$ on $I \subseteq \mathbb{R}$.
-/
abbrev SmoothComplexOn (I : Set ℝ) : Type :=
  SmoothComplexSubalgebra I

/-- Evaluation of $f \in C^\infty(I, \mathbb{C})$ at $t \in I$. -/
def smoothEval {I : Set ℝ} (t : I) : SmoothComplexOn I →ₐ[ℂ] ℂ where
  toFun f := f.1 t
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem smoothEval_apply {I : Set ℝ} (t : I) (f : SmoothComplexOn I) :
    smoothEval t f = f.1 t := by rfl

/-- Constructor for `SmoothComplexOn I` from a smooth function $F : \mathbb{R} \to \mathbb{C}$ on
$I$. -/
noncomputable def mkSmoothOn (I : Set ℝ) (F : ℝ → ℂ) (hF : ContDiffOn ℝ ∞ F I) :
    SmoothComplexOn I :=
  ⟨fun t ↦ F t.1, mem_smoothComplexSubalgebra_iff.mpr <|
    hF.congr fun _ hx ↦ extZeroOn_of_mem (fun y : I ↦ F y.1) hx⟩

theorem mkSmoothOn_coe (I : Set ℝ) (F : ℝ → ℂ) (hF : ContDiffOn ℝ ∞ F I) (t : I) :
    (mkSmoothOn I F hF).1 t = F t.1 := by rfl

/-- A smooth function $f \in C^\infty(I, \mathbb{C})$ is a unit if and only if $f(t) \ne 0$ for
every $t \in I$. -/
theorem isUnit_smoothComplexOn_iff {I : Set ℝ} {f : SmoothComplexOn I} :
    IsUnit f ↔ ∀ t : I, f.1 t ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ t h0
    have hmul : (u.1 * (↑u⁻¹ : SmoothComplexOn I)).1 t = 1 := by
      rw [Units.mul_inv]
      rfl
    change u.1.1 t * (↑u⁻¹ : SmoothComplexOn I).1 t = 1 at hmul
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  · intro hne
    have hf_cont : ContDiffOn ℝ ∞ (extZeroOn f.1) I :=
      mem_smoothComplexSubalgebra_iff.mp f.2
    have hinv_smooth : ContDiffOn ℝ ∞ (extZeroOn fun t : I ↦ (f.1 t)⁻¹) I := by
      refine (hf_cont.inv fun x hx ↦ ?_).congr fun x hx ↦ ?_
      · rw [extZeroOn_of_mem _ hx]
        exact hne ⟨x, hx⟩
      · simp [extZeroOn_of_mem _ hx]
    let g : SmoothComplexOn I := ⟨fun t ↦ (f.1 t)⁻¹,
      mem_smoothComplexSubalgebra_iff.mpr hinv_smooth⟩
    refine IsUnit.of_mul_eq_one g ?_
    ext1
    funext t
    exact mul_inv_cancel₀ (hne t)

private theorem differentiableAt_extZeroOn {I : Set ℝ} (hI : IsOpen I)
    (f : SmoothComplexOn I) (t : I) :
    DifferentiableAt ℝ (extZeroOn f.1) t.1 :=
  ((mem_smoothComplexSubalgebra_iff.mp f.2).contDiffAt (hI.mem_nhds t.2)).differentiableAt
    (by simp)

private theorem contDiffOn_deriv_extZeroOn {I : Set ℝ} (hI : IsOpen I)
    (f : SmoothComplexOn I) :
    ContDiffOn ℝ ∞ (extZeroOn fun t : I ↦ deriv (extZeroOn f.1) t.1) I := by
  have hfderiv : ContDiffOn ℝ ∞ (fderiv ℝ (extZeroOn f.1)) I :=
    (mem_smoothComplexSubalgebra_iff.mp f.2).fderiv_of_isOpen hI (by simp)
  have hderiv : ContDiffOn ℝ ∞ (deriv (extZeroOn f.1)) I :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.comp_contDiffOn hfderiv
  exact hderiv.congr fun x hx ↦ extZeroOn_of_mem (fun t : I ↦ deriv (extZeroOn f.1) t.1) hx

/-- Coordinate derivation $\frac{\partial}{\partial t} : C^\infty(I, \mathbb{C}) \to
C^\infty(I, \mathbb{C})$ on an open subset $I \subseteq \mathbb{R}$. -/
noncomputable def smoothDeriv {I : Set ℝ} (hI : IsOpen I) :
    Derivation ℂ (SmoothComplexOn I) (SmoothComplexOn I) where
  toFun f := ⟨fun t ↦ deriv (extZeroOn f.1) t.1,
    mem_smoothComplexSubalgebra_iff.mpr (contDiffOn_deriv_extZeroOn hI f)⟩
  map_add' f g := by
    ext1; funext t
    have hev : extZeroOn (f + g).1 =ᶠ[𝓝 t.1] extZeroOn f.1 + extZeroOn g.1 :=
      Filter.eventually_of_mem (hI.mem_nhds t.2) fun x hx ↦ by
        simp [extZeroOn_of_mem _ hx]
    change deriv (extZeroOn (f + g).1) t.1 =
      deriv (extZeroOn f.1) t.1 + deriv (extZeroOn g.1) t.1
    rw [hev.deriv_eq]
    exact deriv_add (differentiableAt_extZeroOn hI f t) (differentiableAt_extZeroOn hI g t)
  map_smul' c f := by
    ext1; funext t
    have hev : extZeroOn (c • f).1 =ᶠ[𝓝 t.1] c • extZeroOn f.1 :=
      Filter.eventually_of_mem (hI.mem_nhds t.2) fun x hx ↦ by
        simp [extZeroOn_of_mem _ hx]
    change deriv (extZeroOn (c • f).1) t.1 = c * deriv (extZeroOn f.1) t.1
    rw [hev.deriv_eq, deriv_const_smul c (differentiableAt_extZeroOn hI f t), smul_eq_mul]
  map_one_eq_zero' := by
    ext1; funext t
    have hev : extZeroOn (1 : SmoothComplexOn I).1 =ᶠ[𝓝 t.1] fun _ ↦ (1 : ℂ) :=
      Filter.eventually_of_mem (hI.mem_nhds t.2) fun x hx ↦ by
        simp [extZeroOn_of_mem _ hx]
    change deriv (extZeroOn (1 : SmoothComplexOn I).1) t.1 = 0
    rw [hev.deriv_eq, deriv_const]
  leibniz' f g := by
    ext1; funext t
    have hev : extZeroOn (f * g).1 =ᶠ[𝓝 t.1] extZeroOn f.1 * extZeroOn g.1 :=
      Filter.eventually_of_mem (hI.mem_nhds t.2) fun x hx ↦ by
        simp [extZeroOn_of_mem _ hx]
    change deriv (extZeroOn (f * g).1) t.1 =
      f.1 t * deriv (extZeroOn g.1) t.1 + g.1 t * deriv (extZeroOn f.1) t.1
    rw [hev.deriv_eq, deriv_mul (differentiableAt_extZeroOn hI f t)
      (differentiableAt_extZeroOn hI g t), extZeroOn_coe, extZeroOn_coe]
    ring

theorem smoothDeriv_apply {I : Set ℝ} (hI : IsOpen I) (f : SmoothComplexOn I) (t : I) :
    (smoothDeriv hI f).1 t = deriv (extZeroOn f.1) t.1 := by rfl

theorem smoothDeriv_mkSmoothOn {I : Set ℝ} (hI : IsOpen I) (F : ℝ → ℂ)
    (hF : ContDiffOn ℝ ∞ F I) (t : I) :
    (smoothDeriv hI (mkSmoothOn I F hF)).1 t = deriv F t.1 := by
  rw [smoothDeriv_apply]
  have hev : extZeroOn (mkSmoothOn I F hF).1 =ᶠ[𝓝 t.1] F :=
    Filter.eventually_of_mem (hI.mem_nhds t.2) fun x hx ↦ by
      rw [extZeroOn_of_mem _ hx, mkSmoothOn_coe]
  exact hev.deriv_eq

end SmoothComplexAlgebra

section FreeExponentAndExample

variable {A : Type*} [CommRing A] [Algebra ℂ A] {n m : ℕ}

theorem deriv_iCoeff_eq_zero (dt : Derivation ℂ A A) :
    dt (iCoeff A) = 0 := by
  rw [iCoeff_def]
  exact Derivation.map_algebraMap dt Complex.I

theorem deriv_iCoeff_pow_eq_zero (dt : Derivation ℂ A A) (k : ℕ) :
    dt ((iCoeff A) ^ k) = 0 := by
  have hpow : (iCoeff A) ^ k = algebraMap ℂ A (Complex.I ^ k) := by
    rw [map_pow, iCoeff_def]
  rw [hpow]
  exact Derivation.map_algebraMap dt _

theorem deriv_ghostSign_eq_zero (dt : Derivation ℂ A A) (M : ℕ) :
    dt (ghostSign A M) = 0 := by
  have hgs : ghostSign A M = algebraMap ℂ A ((-1 : ℂ) ^ (M * (M - 1) / 2)) := by
    rw [ghostSign_def, map_pow, map_neg, map_one]
  rw [hgs]
  exact Derivation.map_algebraMap dt _

omit [Algebra ℂ A] in
/-- Coefficientwise action of `seriesDeriv dt` on `LaurentPowerSeries A`. -/
theorem laurentCoeff_seriesDeriv {R : Type*} [CommRing R] [Algebra R A]
    (dt : Derivation R A A) (f : LaurentPowerSeries A) (γ : ℤ) :
    laurentCoeff (seriesDeriv dt f) γ = dt (laurentCoeff f γ) := by
  rw [laurentCoeff_def, seriesDeriv_coeff]
  conv_lhs => rw [← algebraMap_ghostZeroToCoeff (f.coeff (γ, 0))]
  rw [ghostDeriv_algebraMap, ghostZeroToCoeff_algebraMap, ← laurentCoeff_def]

omit [Algebra ℂ A] in
@[simp]
theorem seriesDeriv_laurentMonomial {R : Type*} [CommRing R] [Algebra R A]
    (dt : Derivation R A A) (γ : ℤ) (a : A) :
    seriesDeriv dt (laurentMonomial γ a) = laurentMonomial γ (dt a) := by
  ext β
  rw [laurentCoeff_seriesDeriv, laurentCoeff_laurentMonomial, laurentCoeff_laurentMonomial]
  split_ifs with h
  · rfl
  · simp

omit [Algebra ℂ A] in
theorem seriesDeriv_monomial {R : Type*} [CommRing R] [Algebra R A]
    (dt : Derivation R A A) (idx : BosonIndex n m) (u : GhostAlgebra A m) :
    seriesDeriv dt (monomial idx u : FormalBRSTSeries A n m) =
      monomial idx (ghostDeriv dt u) := by
  ext j
  by_cases h : j = idx
  · subst h; simp
  · simp [monomial_coeff_of_ne h]

/-- **Example 4.15** (`exampleoffp2`): On $A = C^\infty(\mathbb{R}, \mathbb{C})$ with $n = 1,
m = 0$, there exist a smooth symmetric invertible matrix $B$, invertible matrix $P$, and element
$\theta \in R$ such that
$\frac{\partial}{\partial t}\langle \theta \rangle_{B, P} \ne
  \langle \frac{\partial}{\partial t}\theta \rangle_{B, P}$. -/
theorem exists_smooth_wickExpectation_deriv_ne :
    ∃ (B : Matrix (Fin (1 + 0)) (Fin (1 + 0)) (SmoothComplexOn Set.univ))
      (P : Matrix (Fin 0) (Fin 0) (SmoothComplexOn Set.univ))
      (θ : FormalBRSTSeries (SmoothComplexOn Set.univ) 1 0),
      B.IsSymm ∧ IsUnit B.det ∧ IsUnit P.det ∧
        seriesDeriv (smoothDeriv isOpen_univ) (wickExpectation B P θ) ≠
          wickExpectation B P (seriesDeriv (smoothDeriv isOpen_univ) θ) := by
  let uFun : ℝ → ℂ := fun t ↦ 1 + Complex.I * (t : ℂ)
  have hu_smooth : ContDiffOn ℝ ∞ uFun Set.univ :=
    contDiffOn_const.add (contDiffOn_const.mul Complex.ofRealCLM.contDiff.contDiffOn)
  let u : SmoothComplexOn Set.univ := mkSmoothOn Set.univ uFun hu_smooth
  have hu_ne : ∀ t : (Set.univ : Set ℝ), u.1 t ≠ 0 := by
    intro t h0
    dsimp only [u] at h0
    rw [mkSmoothOn_coe] at h0
    have hre := congrArg Complex.re h0
    simp [uFun] at hre
  have hu_unit : IsUnit u := isUnit_smoothComplexOn_iff.mpr hu_ne
  obtain ⟨uUnit, huUnit⟩ := hu_unit
  let bEntry : SmoothComplexOn Set.univ := ↑uUnit⁻¹
  let B : Matrix (Fin (1 + 0)) (Fin (1 + 0)) (SmoothComplexOn Set.univ) :=
    Matrix.of fun _ _ ↦ bEntry
  let P : Matrix (Fin 0) (Fin 0) (SmoothComplexOn Set.univ) := 1
  let θ : FormalBRSTSeries (SmoothComplexOn Set.univ) 1 0 := varX 0 * varX 0
  have hBsymm : B.IsSymm := by
    ext i j
    fin_cases i; fin_cases j; rfl
  have hBdet_eq : B.det = bEntry := by
    rw [Matrix.det_fin_one]
    rfl
  have hBdet : IsUnit B.det := by
    rw [hBdet_eq]
    exact uUnit⁻¹.isUnit
  have hPdet : IsUnit P.det := by simp [P]
  refine ⟨B, P, θ, hBsymm, hBdet, hPdet, ?_⟩
  have hθ_deriv : seriesDeriv (smoothDeriv isOpen_univ) θ = 0 := by
    dsimp only [θ]
    rw [seriesDeriv_mul, seriesDeriv_varX, zero_mul, mul_zero, add_zero]
  rw [hθ_deriv, map_zero]
  intro hcontra
  have hBinv : (B⁻¹) 0 0 = u := by
    have hmul : (B * B⁻¹) 0 0 = 1 := by
      rw [Matrix.mul_nonsing_inv B hBdet]
      rfl
    rw [Matrix.mul_apply, Fin.sum_univ_one] at hmul
    change bEntry * (B⁻¹) 0 0 = 1 at hmul
    calc (B⁻¹) 0 0 = u * (bEntry * (B⁻¹) 0 0) := by
          rw [← mul_assoc, ← huUnit]
          dsimp only [bEntry]
          rw [Units.mul_inv, one_mul]
      _ = u := by rw [hmul, mul_one]
  have hwick : wickExpectation B P θ = ihSeries * ofCoeff u := by
    dsimp only [θ]
    rw [wickExpectation_varX_mul_varX hBsymm P 0 0, hBinv]
  have hcoeff1 : laurentCoeff (seriesDeriv (smoothDeriv isOpen_univ) (wickExpectation B P θ)) 1 =
      iCoeff (SmoothComplexOn Set.univ) * smoothDeriv isOpen_univ u := by
    rw [hwick, ihSeries_def, iSeries_def, mul_assoc, mul_comm varH (ofCoeff u), ← mul_assoc,
      ← algebraMap_eq_ofCoeff, ← algebraMap_eq_ofCoeff, ← map_mul, algebraMap_eq_ofCoeff]
    have hl : (ofCoeff (iCoeff (SmoothComplexOn Set.univ) * u) * varH :
        LaurentPowerSeries (SmoothComplexOn Set.univ)) =
        laurentMonomial 1 (iCoeff (SmoothComplexOn Set.univ) * u) := by
      rw [← laurentMonomial_zero_eq_ofCoeff]
      have hv : (varH : LaurentPowerSeries (SmoothComplexOn Set.univ)) =
          laurentMonomial 1 1 := by simp [varH_def, laurentMonomial_def]
      rw [hv, laurentMonomial_mul, zero_add, mul_one]
    rw [hl, seriesDeriv_laurentMonomial, laurentCoeff_laurentMonomial]
    simp only [↓reduceIte]
    rw [Derivation.leibniz, deriv_iCoeff_eq_zero, smul_zero, add_zero, smul_eq_mul]
  have hzero1 : laurentCoeff (seriesDeriv (smoothDeriv isOpen_univ) (wickExpectation B P θ)) 1 =
      0 := by
    rw [hcontra, laurentCoeff_zero]
  rw [hcoeff1] at hzero1
  let t0 : (Set.univ : Set ℝ) := ⟨0, Set.mem_univ 0⟩
  have heval0 := congrArg (fun f : SmoothComplexOn Set.univ ↦ f.1 t0) hzero1
  have hdu0 : (smoothDeriv isOpen_univ u).1 t0 = Complex.I := by
    rw [smoothDeriv_mkSmoothOn]
    have hd : HasDerivAt uFun Complex.I 0 := by
      simpa [uFun] using
        ((Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt.const_mul Complex.I).const_add
          (1 : ℂ)
    exact hd.deriv
  change (iCoeff (SmoothComplexOn Set.univ)).1 t0 * (smoothDeriv isOpen_univ u).1 t0 = 0 at heval0
  have hi0 : (iCoeff (SmoothComplexOn Set.univ)).1 t0 = Complex.I := by
    rw [iCoeff_def]
    rfl
  rw [hi0, hdu0, Complex.I_mul_I] at heval0
  norm_num at heval0

/-- **Remark 4.16**: The formal free exponent
$\mathcal{E}_{\mathrm{free}} := \frac{i}{h}\frac{1}{2} \sum_{i, j} B_{ij} X^i X^j
  + \sum_{a, b} P_a^b c^a \bar{c}_b \in R$. -/
noncomputable def freeExponent (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) : FormalBRSTSeries A n m :=
  iOverH * halfSeries *
    (∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (B i j) * varX i * varX j) +
  ∑ a : Fin m, ∑ b : Fin m, ofCoeff (P a b) * varC a * varCBar b

theorem freeExponent_def (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) :
    freeExponent B P =
      iOverH * halfSeries *
        (∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (B i j) * varX i * varX j) +
      ∑ a : Fin m, ∑ b : Fin m, ofCoeff (P a b) * varC a * varCBar b := by rfl

/-- Explicit derivative $\frac{\partial \mathcal{E}_{\mathrm{free}}}{\partial t}$ of the free
exponent `freeExponent B P` under `seriesDeriv dt`. -/
theorem seriesDeriv_freeExponent (dt : Derivation ℂ A A)
    (B : Matrix (Fin (n + m)) (Fin (n + m)) A) (P : Matrix (Fin m) (Fin m) A) :
    seriesDeriv dt (freeExponent B P) =
      -halfSeries * invIH *
        (∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (dt (B i j)) * varX i * varX j) +
      ∑ a : Fin m, ∑ b : Fin m, ofCoeff (dt (P a b)) * varC a * varCBar b := by
  rw [freeExponent_def, map_add]
  congr 1
  · have hi0 : seriesDeriv dt (iOverH : FormalBRSTSeries A n m) = 0 := by
      rw [iOverH_def, iSeries_def, seriesDeriv_mul, seriesDeriv_ofCoeff,
        deriv_iCoeff_eq_zero, seriesDeriv_varHInv, mul_zero, add_zero,
        ← algebraMap_eq_ofCoeff, map_zero, zero_mul]
    have hh0 : seriesDeriv dt (halfSeries : FormalBRSTSeries A n m) = 0 := by
      rw [halfSeries_def, seriesDeriv_ofCoeff, halfCoeff_def, Derivation.map_algebraMap,
        ← algebraMap_eq_ofCoeff, map_zero]
    rw [seriesDeriv_mul, seriesDeriv_mul, hi0, hh0, zero_mul, mul_zero, add_zero, zero_mul,
      zero_add, map_sum]
    have hcoeff_eq : (iOverH * halfSeries : FormalBRSTSeries A n m) = -halfSeries * invIH := by
      rw [invIH_def, mul_neg, neg_mul, neg_neg]
      have hc : Commute (iOverH : FormalBRSTSeries A n m) halfSeries :=
        commute_of_mem_paritySubmodule_zero iOverH_mem_paritySubmodule_zero _
      exact hc.eq
    rw [hcoeff_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [seriesDeriv_mul, seriesDeriv_mul, seriesDeriv_ofCoeff, seriesDeriv_varX,
      seriesDeriv_varX, mul_zero, add_zero, mul_zero, add_zero]
  · rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [seriesDeriv_mul, seriesDeriv_mul, seriesDeriv_ofCoeff, seriesDeriv_varC,
      seriesDeriv_varCBar, mul_zero, add_zero, mul_zero, add_zero]

/-- Expectation of $\frac{\partial \mathcal{E}_{\mathrm{free}}}{\partial t}$:
$\langle \partial_t \mathcal{E}_{\mathrm{free}} \rangle_{B, P} =
  -\left(\frac{1}{2} \sum_{i, j} (\partial_t B_{ij})(B^{-1})^{ij}
  - \sum_{a, b} (P^{-1})_b^a \partial_t P_a^b\right)$. -/
theorem wickExpectation_seriesDeriv_freeExponent (dt : Derivation ℂ A A)
    {B : Matrix (Fin (n + m)) (Fin (n + m)) A} (hB : B.IsSymm)
    (P : Matrix (Fin m) (Fin m) A) :
    wickExpectation B P (seriesDeriv dt (freeExponent B P)) =
      -ofCoeff
        (halfCoeff A *
          (∑ i : Fin (n + m), ∑ j : Fin (n + m), dt (B i j) * (B⁻¹) i j) -
          ∑ a : Fin m, ∑ b : Fin m, (P⁻¹) b a * dt (P a b)) := by
  rw [seriesDeriv_freeExponent, map_add]
  have hbos :
      wickExpectation B P
        (-halfSeries * invIH *
          ∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (dt (B i j)) * varX i * varX j) =
      -ofCoeff (halfCoeff A * ∑ i : Fin (n + m), ∑ j : Fin (n + m), dt (B i j) * (B⁻¹) i j) := by
    rw [neg_mul, neg_mul, map_neg, mul_assoc, halfSeries_def, wickExpectation_ofCoeff_mul,
      wickExpectation_invIH_mul, map_sum]
    have hinner : ∀ i : Fin (n + m),
        wickExpectation B P (∑ j : Fin (n + m), ofCoeff (dt (B i j)) * varX i * varX j) =
          ihSeries * ofCoeff (∑ j : Fin (n + m), dt (B i j) * (B⁻¹) i j) := by
      intro i
      rw [map_sum, ← algebraMap_eq_ofCoeff, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc, wickExpectation_ofCoeff_mul, wickExpectation_varX_mul_varX hB P i j,
        ← mul_assoc, mul_comm (ofCoeff (dt (B i j))) ihSeries, mul_assoc,
        ← algebraMap_eq_ofCoeff, ← algebraMap_eq_ofCoeff, ← map_mul]
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i, ← Finset.mul_sum]
    have hsum_c : (∑ i : Fin (n + m),
        (ofCoeff (∑ j : Fin (n + m), dt (B i j) * (B⁻¹) i j) : LaurentPowerSeries A)) =
        ofCoeff (∑ i : Fin (n + m), ∑ j : Fin (n + m), dt (B i j) * (B⁻¹) i j) := by
      simp only [← algebraMap_eq_ofCoeff, map_sum]
    rw [hsum_c]
    congr 1
    rw [← mul_assoc invIH ihSeries, invIH_mul_ihSeries, one_mul, ← algebraMap_eq_ofCoeff,
      ← algebraMap_eq_ofCoeff, ← map_mul, algebraMap_eq_ofCoeff]
  have hferm :
      wickExpectation B P
        (∑ a : Fin m, ∑ b : Fin m, ofCoeff (dt (P a b)) * varC a * varCBar b) =
      ofCoeff (∑ a : Fin m, ∑ b : Fin m, (P⁻¹) b a * dt (P a b)) := by
    rw [map_sum, ← algebraMap_eq_ofCoeff, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_assoc, wickExpectation_ofCoeff_mul, varC_def, varCBar_def, ofGhost_mul,
      wickExpectation_ofGhost, ghostWick_ghostC_mul_ghostCBar, ← algebraMap_eq_ofCoeff,
      ← algebraMap_eq_ofCoeff, ← map_mul, mul_comm]
  rw [hbos, hferm, ← algebraMap_eq_ofCoeff, ← algebraMap_eq_ofCoeff, ← algebraMap_eq_ofCoeff,
    map_sub, neg_sub]
  abel

end FreeExponentAndExample

end Papers.arxiv_2609_05872
