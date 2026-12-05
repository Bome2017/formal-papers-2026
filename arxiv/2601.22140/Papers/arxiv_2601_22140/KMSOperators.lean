module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Jain, "Quantum fluctuations in
   hydrodynamics and quantum long-time tails", arXiv:2601.22140 (v1),
   https://arxiv.org/abs/2601.22140, DOI: https://doi.org/10.21468/SciPostPhys.21.4.083.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2601_22140.Defs
public import Papers.arxiv_2601_22140.Operators

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Bilinear Operator $\mathfrak{D}_2$ and Dynamical KMS Involutions

Formalizes the bilinear total-derivative integration-by-parts operator $\mathfrak{D}_2(f, g)$
(`eq (220–236)` and `eq (1067–1075)`), the formal $(r, a)$ dynamical KMS involution
`kmsFormalR` / `kmsFormalA` (`eq (508–533)`), the concrete spacetime time-reversal realization
`timeReverseKMS`, and the analytic contour-shift involution `kmsAnalyticShift` (`eq (65–67)`).

## Main declarations

* `D2_op`: bilinear operator satisfying `dtFormal (D2_op β f g) = g * D_op β f - f * D_op β g`
  (`dtFormal_D2_op`), antisymmetry (`D2_op_antisymm`), Riemann-zeta series representation
  (`D2_op_zeta_coeff`), and explicit $\hbar^2, \hbar^4$ coefficients (`D2_op_coeff_two`,
  `D2_op_coeff_four`).
* `KMSDiscreteOp`: algebraic abstraction of $\tilde\Theta$ as an involutive `ℂ`-algebra
  automorphism anticommuting with `dt` and preserving temporal decay (`map_timeVanishing'`),
  commuting with even-time-derivative operators (`sfC`, `D_op`) and anticommuting with
  odd-time-derivative operators (`sfS`, `sfT`, `sfSinDiv`, `D2_op`).
* `kmsFormal`, `kmsFormalR`, `kmsFormalA`, `kmsFormal_involutive`: exact $\mathbb{Z}_2$
  involution property $\mathrm{K}^2 = 1$ on `RAFieldPair (FormalField d)`, asymptotic-staticity
  preservation (`isAsymptoticallyStaticFormal_kmsFormal`), and $\mathcal{O}(\hbar^4)$ expansions
  matching `eq (513–531)`.
* `timeReverseKMS`, `kmsAnalyticShift`, `kmsAnalyticShift_involutive`: concrete spacetime
  realizations.

## Source correspondence

* `main.tex`:
  - `Introduction` (lines 65–67): `kmsAnalyticShift`, `kmsAnalyticShift_involutive`.
  - `Overview of results` (lines 220–236): `D2_op`, `dtFormal_D2_op`, `D2_op_zeta_coeff`,
    `D2_op_coeff_two`, `D2_op_coeff_four`.
  - `\label{sec:KMS}` (lines 480–533): `KMSDiscreteOp`, `kmsFormal`, `kmsFormal_involutive`,
    `kmsFormalR_coeff_zero`, `kmsFormalR_coeff_two`, `kmsFormalA_coeff_zero`,
    `kmsFormalA_coeff_two`.
  - `\label{sec:quantum-action-full}` (lines 884, 995, 1067–1075): `D2_op_antisymm`,
    `sub_D_op_isDtTotalDeriv`.

## Formalization notes

* Eq `(234)` in `Overview of results` (`main.tex:234`) omits the factor `f` in the last term
  of the $\hbar^4$ expansion (`-\dow_t^3 g` instead of `-(\dow_t^3 f)\, g`). The sharp corrected
  identity is proved as `D2_op_coeff_four`.
-/

namespace Papers.arxiv_2601_22140

open Complex PowerSeries
open scoped ContDiff Nat

section

private noncomputable def d2Term {d : ℕ} (β : ℂ) (f g : FormalField d) (r m : ℕ) :
    SmoothField d :=
  (-PowerSeries.coeff (2 * m) (PowerSeries.rescale (β / 2) cotMulXSeries)) •
    ∑ k ∈ Finset.range (r - 2 * m + 1),
      ∑ j ∈ Finset.range (2 * m),
        (-1 : ℂ) ^ j •
          (((dt ^ j) (PowerSeries.coeff k f)) *
            ((dt ^ (2 * m - 1 - j)) (PowerSeries.coeff (r - 2 * m - k) g)))

public section

/-- Bilinear differential operator $\mathfrak{D}_2(f, g)$ satisfying
$\partial_t \mathfrak{D}_2(f, g) = g \mathfrak{D} f - f \mathfrak{D} g$
(`arXiv:2601.22140v1`, `eq (220–236)` and `eq (1067–1075)`). -/
noncomputable def D2_op {d : ℕ} (β : ℂ) (f g : FormalField d) : FormalField d :=
  PowerSeries.mk fun r ↦ ∑ m ∈ Finset.Icc 1 (r / 2), d2Term β f g r m

end

@[expose] public section

/-- Algebraic abstraction of the discrete KMS operator $\tilde\Theta$ as a `ℂ`-algebra
involution on `SmoothField d` anticommuting with $\partial_t$ and preserving temporal decay
(`main.tex:507, 581, 674`). -/
structure KMSDiscreteOp (d : ℕ) where
  /-- Underlying spacetime field map $\tilde\Theta$. -/
  toFun : SmoothField d → SmoothField d
  /-- Additivity of $\tilde\Theta$. -/
  map_add' : ∀ f g, toFun (f + g) = toFun f + toFun g
  /-- `ℂ`-linearity of $\tilde\Theta$. -/
  map_smul' : ∀ (c : ℂ) (f : SmoothField d), toFun (c • f) = c • toFun f
  /-- Multiplicativity of $\tilde\Theta$. -/
  map_mul' : ∀ f g, toFun (f * g) = toFun f * toFun g
  /-- Unitality of $\tilde\Theta$. -/
  map_one' : toFun 1 = 1
  /-- Time-reversal anticommutation $\tilde\Theta(\partial_t f) = -\partial_t(\tilde\Theta f)$. -/
  map_dt' : ∀ f, toFun (dt f) = -dt (toFun f)
  /-- Involution law $\tilde\Theta^2 = \mathrm{id}$. -/
  involutive' : ∀ f, toFun (toFun f) = f
  /-- Preservation of temporal decay along with all spacetime derivatives. -/
  map_timeVanishing' : ∀ f : SmoothField d, f.IsTimeVanishing → (toFun f).IsTimeVanishing

/-- Apply `KMSDiscreteOp` as a `ℂ`-algebra endomorphism on `SmoothField d`. -/
def KMSDiscreteOp.toAlgHom {d : ℕ} (θ : KMSDiscreteOp d) :
    SmoothField d →ₐ[ℂ] SmoothField d where
  toFun := θ.toFun
  map_one' := θ.map_one'
  map_mul' := θ.map_mul'
  map_zero' := by
    have h := θ.map_smul' 0 0
    simpa using h
  map_add' := θ.map_add'
  commutes' c := by
    have h1 := θ.map_one'
    have hs := θ.map_smul' c 1
    simpa [Algebra.algebraMap_eq_smul_one, h1] using hs

/-- Lift $\tilde\Theta$ coefficientwise to a `ℂ`-algebra endomorphism of `FormalField d`. -/
noncomputable def KMSDiscreteOp.lift {d : ℕ} (θ : KMSDiscreteOp d) :
    FormalField d →ₐ[ℂ] FormalField d :=
  PowerSeries.mapAlgHom θ.toAlgHom

/-- Formal KMS transformation of the average field $f_r$:
$\mathrm{K} f_r = \tilde\Theta\big[\mathsf{C} f_r + \frac{i\hbar}{2}\mathsf{S} f_a\big]$
(`eq (509–512)`). -/
noncomputable def kmsFormalR {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ)
    (p : RAFieldPair (FormalField d)) : FormalField d :=
  θ.lift (sfC β p.r + (Complex.I / 2) • (hbar d * sfS β p.a))

/-- Formal KMS transformation of the difference field $f_a$:
$\mathrm{K} f_a = \tilde\Theta\big[\mathsf{C} f_a + \frac{2i}{\hbar}\mathsf{S} f_r\big]$
(`eq (520–523)`), expressed via `sfSinDiv` without negative powers of $\hbar$. -/
noncomputable def kmsFormalA {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ)
    (p : RAFieldPair (FormalField d)) : FormalField d :=
  θ.lift (sfC β p.a + (2 * Complex.I) • sfSinDiv β p.r)

/-- Combined formal KMS transformation $\mathrm{K}(f_r, f_a)$ on `RAFieldPair (FormalField d)`. -/
noncomputable def kmsFormal {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ)
    (p : RAFieldPair (FormalField d)) : RAFieldPair (FormalField d) where
  r := kmsFormalR θ β p
  a := kmsFormalA θ β p

/-- Concrete spacetime KMS discrete operator `t ↦ -t, x ↦ s • x` (for `s ^ 2 = 1`),
witnessing non-vacuity of `KMSDiscreteOp d` (`main.tex:581`, `tab:CPT`). -/
noncomputable def timeReverseKMS (d : ℕ) (s : ℝ) (hs : s ^ 2 = 1) : KMSDiscreteOp d where
  toFun f := ⟨fun p ↦ f (-p.1, s • p.2), by
    let L : Spacetime d →L[ℝ] Spacetime d :=
      (-ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).prod
        (s • ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))
    exact f.contDiff.comp L.contDiff⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  map_dt' f := by
    ext p
    have hL : ContDiff ℝ ∞ (f : Spacetime d → ℂ) := f.contDiff
    let L : Spacetime d →L[ℝ] Spacetime d :=
      (-ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).prod
        (s • ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))
    have hLf : (fun q : Spacetime d ↦ f (-q.1, s • q.2)) = (f ∘ L) := rfl
    have hdiff_f : DifferentiableAt ℝ (f : Spacetime d → ℂ) (L p) :=
      (hL.differentiable (by simp)).differentiableAt
    have hcomp := fderiv_comp p hdiff_f L.differentiableAt
    have hL10 : L (1, 0) = (-1, 0) := by
      ext <;> simp [L]
    have hneg : ((-1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) = -((1, 0) : Spacetime d) := by
      ext <;> simp
    simp only [dt_apply, SmoothField.toFun_eq_coe, SmoothField.coe_mk, SmoothField.neg_apply]
    rw [hLf, hcomp]
    simp only [ContinuousLinearMap.comp_apply, L.fderiv, hL10, hneg, map_neg]
    rw [neg_neg]
    rfl
  involutive' f := by
    ext p
    have hs2 : s * s = 1 := by linear_combination hs
    simp only [SmoothField.toFun_eq_coe, SmoothField.coe_mk, neg_neg, smul_smul, hs2, one_smul]
  map_timeVanishing' f hf := by
    let L : Spacetime d →L[ℝ] Spacetime d :=
      (-ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).prod
        (s • ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))
    let toF : SmoothField d → SmoothField d := fun g ↦
      ⟨fun p ↦ g (-p.1, s • p.2), g.contDiff.comp L.contDiff⟩
    have hdvec : ∀ (v : Spacetime d) (g : SmoothField d),
        dvec v (toF g) = toF (dvec (L v) g) := by
      intro v g
      ext p
      have hdiff_g : DifferentiableAt ℝ (g : Spacetime d → ℂ) (L p) :=
        (g.contDiff.differentiable (by simp)).differentiableAt
      have hcomp := fderiv_comp p hdiff_g L.differentiableAt
      have hLg : (⇑(toF g) : Spacetime d → ℂ) = (⇑g ∘ ⇑L) := rfl
      have hLp : (-p.1, s • p.2) = L p := by ext <;> simp [L]
      change dvec v (toF g) p = dvec (L v) g (-p.1, s • p.2)
      rw [dvec_apply, hLg, hcomp, ContinuousLinearMap.comp_apply, L.fderiv, dvec_apply, hLp]
    have hfold : ∀ (vs : List (Spacetime d)) (g : SmoothField d),
        vs.foldr (fun v u ↦ dvec v u) (toF g) =
          toF ((vs.map L).foldr (fun v u ↦ dvec v u) g) := by
      intro vs g
      induction vs with
      | nil => rfl
      | cons v vs ih =>
        simp only [List.foldr_cons, List.map_cons, ih, hdvec]
    intro vs x
    rw [show (⟨fun p ↦ f (-p.1, s • p.2), f.contDiff.comp L.contDiff⟩ : SmoothField d) =
      toF f from rfl, hfold vs f]
    have hspec := hf (vs.map L) (s • x)
    exact ⟨hspec.2.comp Filter.tendsto_neg_atTop_atBot,
      hspec.1.comp Filter.tendsto_neg_atBot_atTop⟩

/-- Analytic imaginary-time contour KMS transformation $f(t, \mathbf{x}) \mapsto
\varepsilon\, f(-t + a, \mathbf{x})$ on functions $\mathbb{C} \times \mathbb{R}^d \to \mathbb{C}$
(`main.tex:65–67`). -/
def kmsAnalyticShift {d : ℕ} (ε : ℂ) (a : ℂ)
    (f : ℂ × EuclideanSpace ℝ (Fin d) → ℂ) : ℂ × EuclideanSpace ℝ (Fin d) → ℂ :=
  fun p ↦ ε * f (-p.1 + a, p.2)

end

end

public section

/-! ### Properties of $\mathfrak{D}_2$ -/

private theorem coeff_D2_op_d2Term {d : ℕ} (β : ℂ) (f g : FormalField d) (r : ℕ) :
    PowerSeries.coeff r (D2_op β f g) =
      ∑ m ∈ Finset.Icc 1 (r / 2), d2Term β f g r m := by
  rw [D2_op, PowerSeries.coeff_mk]

@[simp]
theorem coeff_D2_op {d : ℕ} (β : ℂ) (f g : FormalField d) (r : ℕ) :
    PowerSeries.coeff r (D2_op β f g) =
      ∑ m ∈ Finset.Icc 1 (r / 2),
        (-PowerSeries.coeff (2 * m) (PowerSeries.rescale (β / 2) cotMulXSeries)) •
          ∑ k ∈ Finset.range (r - 2 * m + 1),
            ∑ j ∈ Finset.range (2 * m),
              (-1 : ℂ) ^ j •
                (((dt ^ j) (PowerSeries.coeff k f)) *
                  ((dt ^ (2 * m - 1 - j)) (PowerSeries.coeff (r - 2 * m - k) g))) :=
  coeff_D2_op_d2Term β f g r

/-- Definitional unfolding of `kmsFormalR`. -/
theorem kmsFormalR_def {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ)
    (p : RAFieldPair (FormalField d)) :
    kmsFormalR θ β p = θ.lift (sfC β p.r + (Complex.I / 2) • (hbar d * sfS β p.a)) := rfl

/-- Definitional unfolding of `kmsFormalA`. -/
theorem kmsFormalA_def {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ)
    (p : RAFieldPair (FormalField d)) :
    kmsFormalA θ β p = θ.lift (sfC β p.a + (2 * Complex.I) • sfSinDiv β p.r) := rfl

/-- Definitional unfolding of `kmsFormal`. -/
theorem kmsFormal_def {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ)
    (p : RAFieldPair (FormalField d)) :
    kmsFormal θ β p = ⟨kmsFormalR θ β p, kmsFormalA θ β p⟩ := rfl

@[simp]
theorem kmsFormal_r {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ)
    (p : RAFieldPair (FormalField d)) :
    (kmsFormal θ β p).r = kmsFormalR θ β p := rfl

@[simp]
theorem kmsFormal_a {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ)
    (p : RAFieldPair (FormalField d)) :
    (kmsFormal θ β p).a = kmsFormalA θ β p := rfl

@[simp]
theorem timeReverseKMS_apply (d : ℕ) (s : ℝ) (hs : s ^ 2 = 1) (f : SmoothField d)
    (p : Spacetime d) :
    (timeReverseKMS d s hs).toFun f p = f (-p.1, s • p.2) := rfl

/-- Definitional unfolding of `kmsAnalyticShift`. -/
theorem kmsAnalyticShift_def {d : ℕ} (ε a : ℂ)
    (f : ℂ × EuclideanSpace ℝ (Fin d) → ℂ) (p : ℂ × EuclideanSpace ℝ (Fin d)) :
    kmsAnalyticShift ε a f p = ε * f (-p.1 + a, p.2) := rfl

theorem D2_op_add_left {d : ℕ} (β : ℂ) (f₁ f₂ g : FormalField d) :
    D2_op β (f₁ + f₂) g = D2_op β f₁ g + D2_op β f₂ g := by
  refine PowerSeries.ext fun r ↦ ?_
  simp only [coeff_D2_op_d2Term, map_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [d2Term, map_add, add_mul, smul_add, Finset.sum_add_distrib]

theorem D2_op_add_right {d : ℕ} (β : ℂ) (f g₁ g₂ : FormalField d) :
    D2_op β f (g₁ + g₂) = D2_op β f g₁ + D2_op β f g₂ := by
  refine PowerSeries.ext fun r ↦ ?_
  simp only [coeff_D2_op_d2Term, map_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [d2Term, map_add, mul_add, smul_add, Finset.sum_add_distrib]

theorem D2_op_smul_left {d : ℕ} (β c : ℂ) (f g : FormalField d) :
    D2_op β (c • f) g = c • D2_op β f g := by
  refine PowerSeries.ext fun r ↦ ?_
  simp only [coeff_D2_op_d2Term, PowerSeries.coeff_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [d2Term, PowerSeries.coeff_smul, map_smul, smul_mul_assoc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_comm _ c, smul_comm _ c]

theorem D2_op_smul_right {d : ℕ} (β c : ℂ) (f g : FormalField d) :
    D2_op β f (c • g) = c • D2_op β f g := by
  refine PowerSeries.ext fun r ↦ ?_
  simp only [coeff_D2_op_d2Term, PowerSeries.coeff_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [d2Term, PowerSeries.coeff_smul, map_smul, mul_smul_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_comm _ c, smul_comm _ c]

theorem D2_op_neg_left {d : ℕ} (β : ℂ) (f g : FormalField d) :
    D2_op β (-f) g = -D2_op β f g := by
  rw [show -f = (-1 : ℂ) • f from (neg_one_smul ℂ f).symm, D2_op_smul_left, neg_one_smul]

theorem D2_op_neg_right {d : ℕ} (β : ℂ) (f g : FormalField d) :
    D2_op β f (-g) = -D2_op β f g := by
  rw [show -g = (-1 : ℂ) • g from (neg_one_smul ℂ g).symm, D2_op_smul_right, neg_one_smul]

theorem D2_op_antisymm {d : ℕ} (β : ℂ) (f g : FormalField d) :
    D2_op β g f = -D2_op β f g := by
  refine PowerSeries.ext fun r ↦ ?_
  simp only [coeff_D2_op_d2Term, map_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hm2 : 2 * m ≤ r := by
    have h := (Finset.mem_Icc.mp hm).2
    omega
  dsimp only [d2Term]
  rw [← smul_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij' (fun k _ ↦ r - 2 * m - k) (fun k _ ↦ r - 2 * m - k)
    (fun k hk ↦ by simp only [Finset.mem_range] at hk ⊢; omega)
    (fun k hk ↦ by simp only [Finset.mem_range] at hk ⊢; omega)
    (fun k hk ↦ by simp only [Finset.mem_range] at hk; omega)
    (fun k hk ↦ by simp only [Finset.mem_range] at hk; omega) ?_
  intro k hk
  simp only [Finset.mem_range] at hk
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij' (fun j _ ↦ 2 * m - 1 - j) (fun j _ ↦ 2 * m - 1 - j)
    (fun j hj ↦ by simp only [Finset.mem_range] at hj ⊢; omega)
    (fun j hj ↦ by simp only [Finset.mem_range] at hj ⊢; omega)
    (fun j hj ↦ by simp only [Finset.mem_range] at hj; omega)
    (fun j hj ↦ by simp only [Finset.mem_range] at hj; omega) ?_
  intro j hj
  simp only [Finset.mem_range] at hj
  have hk' : r - 2 * m - (r - 2 * m - k) = k := by omega
  have hj' : 2 * m - 1 - (2 * m - 1 - j) = j := by omega
  rw [hk', hj', mul_comm ((dt ^ j) (PowerSeries.coeff k g))]
  have hsign : (-1 : ℂ) ^ (2 * m - 1 - j) = -((-1 : ℂ) ^ j) := by
    have heven : 2 * m - 1 - j + j = 2 * m - 1 := by omega
    have hmul : (-1 : ℂ) ^ (2 * m - 1 - j) * (-1 : ℂ) ^ j = -1 := by
      rw [← pow_add, heven]
      exact Odd.neg_one_pow (by use m - 1; omega)
    have hsq : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
      rw [← pow_add, ← two_mul, even_two_mul j |>.neg_one_pow]
    calc (-1 : ℂ) ^ (2 * m - 1 - j)
        = ((-1 : ℂ) ^ (2 * m - 1 - j) * (-1 : ℂ) ^ j) * (-1 : ℂ) ^ j := by
            rw [mul_assoc, hsq, mul_one]
      _ = -((-1 : ℂ) ^ j) := by rw [hmul, neg_one_mul]
  rw [hsign, neg_smul, neg_neg]

theorem D2_op_self {d : ℕ} (β : ℂ) (f : FormalField d) : D2_op β f f = 0 := by
  have h := D2_op_antisymm β f f
  have h2 : (2 : ℂ) • D2_op β f f = 0 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    calc D2_op β f f + D2_op β f f = D2_op β f f + (-D2_op β f f) := by nth_rw 2 [h]
      _ = 0 := add_neg_cancel _
  have hinv := congrArg ((1 / 2 : ℂ) • ·) h2
  simpa [smul_smul] using hinv

private theorem dt_inner_D2_sum {d : ℕ} (m : ℕ) (_hm : 1 ≤ m) (u v : SmoothField d) :
    dt (∑ j ∈ Finset.range (2 * m), (-1 : ℂ) ^ j • ((dt ^ j) u * (dt ^ (2 * m - 1 - j)) v)) =
      u * (dt ^ (2 * m)) v - (dt ^ (2 * m)) u * v := by
  have hpow : ∀ k (x : SmoothField d), dt ((dt ^ k) x) = (dt ^ (k + 1)) x := fun k x ↦ by
    rw [pow_succ']
    rfl
  rw [map_sum]
  simp only [map_smul, dt_mul, hpow, smul_add, Finset.sum_add_distrib]
  have h1 :
      (∑ j ∈ Finset.range (2 * m), (-1 : ℂ) ^ j • ((dt ^ (j + 1)) u * (dt ^ (2 * m - 1 - j)) v)) =
        ∑ j ∈ Finset.range (2 * m),
          -((-1 : ℂ) ^ (j + 1) • ((dt ^ (j + 1)) u * (dt ^ (2 * m - (j + 1))) v)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < 2 * m := Finset.mem_range.mp hj
    rw [show 2 * m - 1 - j = 2 * m - (j + 1) by omega, pow_succ (-1 : ℂ) j, mul_neg, mul_one,
      neg_smul, neg_neg]
  have h2 :
      (∑ j ∈ Finset.range (2 * m), (-1 : ℂ) ^ j • ((dt ^ j) u * (dt ^ (2 * m - 1 - j + 1)) v)) =
        ∑ j ∈ Finset.range (2 * m), (-1 : ℂ) ^ j • ((dt ^ j) u * (dt ^ (2 * m - j)) v) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < 2 * m := Finset.mem_range.mp hj
    rw [show 2 * m - 1 - j + 1 = 2 * m - j by omega]
  rw [h1, h2, Finset.sum_neg_distrib, neg_add_eq_sub]
  let F : ℕ → SmoothField d := fun j ↦ (-1 : ℂ) ^ j • ((dt ^ j) u * (dt ^ (2 * m - j)) v)
  change (∑ j ∈ Finset.range (2 * m), F j) - ∑ j ∈ Finset.range (2 * m), F (j + 1) =
    u * (dt ^ (2 * m)) v - (dt ^ (2 * m)) u * v
  have htel := Finset.sum_range_sub' F (2 * m)
  have htel' : (∑ j ∈ Finset.range (2 * m), (F j - F (j + 1))) = F 0 - F (2 * m) := by
    simpa [← Finset.sum_neg_distrib, ← sub_eq_add_neg] using htel
  rw [Finset.sum_sub_distrib] at htel'
  rw [htel']
  simp only [F, pow_zero, one_smul, one_apply_eq_self, Nat.sub_zero, Nat.sub_self,
    (even_two_mul m).neg_one_pow]

/-- Exact differential relation
$\partial_t \mathfrak{D}_2(f, g) = g\mathfrak{D} f - f\mathfrak{D} g$
(`eq (221)` and `eq (1067)`). -/
theorem dtFormal_D2_op {d : ℕ} (β : ℂ) (f g : FormalField d) :
    dtFormal (D2_op β f g) = g * D_op β f - f * D_op β g := by
  refine PowerSeries.ext fun r ↦ ?_
  rw [coeff_dtFormal, coeff_D2_op_d2Term, map_sum]
  have hLHS :
      ∑ m ∈ Finset.Icc 1 (r / 2), dt (d2Term β f g r m) =
        ∑ m ∈ Finset.Icc 1 (r / 2),
          ∑ k ∈ Finset.range (r - 2 * m + 1),
            PowerSeries.coeff (2 * m) (PowerSeries.rescale (β / 2) cotMulXSeries) •
              ((dt ^ (2 * m)) (PowerSeries.coeff k f) *
                PowerSeries.coeff (r - 2 * m - k) g -
                PowerSeries.coeff k f *
                  (dt ^ (2 * m)) (PowerSeries.coeff (r - 2 * m - k) g)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    dsimp only [d2Term]
    rw [map_smul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dt_inner_D2_sum m hm1, neg_smul, ← smul_neg, neg_sub]
  rw [hLHS]
  let term : ℕ → ℕ → SmoothField d := fun p k ↦
    PowerSeries.coeff p (PowerSeries.rescale (β / 2) cotMulXSeries) •
      ((dt ^ p) (PowerSeries.coeff k f) * PowerSeries.coeff (r - p - k) g -
        PowerSeries.coeff k f * (dt ^ p) (PowerSeries.coeff (r - p - k) g))
  have hLHS' :
      (∑ m ∈ Finset.Icc 1 (r / 2), ∑ k ∈ Finset.range (r - 2 * m + 1), term (2 * m) k) =
        ∑ p ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (r - p + 1), term p k := by
    have hzero_p : ∀ p ∈ Finset.range (r + 1),
        p ∉ (Finset.Icc 1 (r / 2)).image (2 * ·) →
          ∑ k ∈ Finset.range (r - p + 1), term p k = 0 := by
      intro p hp hpnot
      rcases Nat.even_or_odd p with heven | hodd
      · rcases heven with ⟨m, rfl⟩
        have hm0 : m = 0 := by
          by_contra hmne
          have hmem : m + m ∈ (Finset.Icc 1 (r / 2)).image (2 * ·) := by
            refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, by omega⟩
            · omega
            · have hlt := Finset.mem_range.mp hp; omega
          exact hpnot hmem
        subst hm0
        simp [term, one_apply_eq_self, sub_self]
      · simp only [term, PowerSeries.coeff_rescale]
        rcases hodd with ⟨m, rfl⟩
        rw [coeff_cotMulXSeries_odd m, mul_zero]
        simp_rw [zero_smul, Finset.sum_const_zero]
    rw [← Finset.sum_subset (s₁ := (Finset.Icc 1 (r / 2)).image (2 * ·)) ?_ hzero_p]
    · rw [Finset.sum_image]
      intro a _ b _ hab
      dsimp only at hab
      omega
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
      have hmle := (Finset.mem_Icc.mp hm).2
      exact Finset.mem_range.mpr (by omega)
  rw [hLHS']
  have hRHS :
      PowerSeries.coeff r (g * D_op β f - f * D_op β g) =
        ∑ p ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (r - p + 1), term p k := by
    rw [map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp_rw [D_op_def, coeff_evalDtSeries, Finset.mul_sum, mul_smul_comm]
    have hA :
        (∑ x ∈ Finset.range (r + 1),
            ∑ p ∈ Finset.range (r - x + 1),
              PowerSeries.coeff p (PowerSeries.rescale (β / 2) cotMulXSeries) •
                (PowerSeries.coeff x g * (dt ^ p) (PowerSeries.coeff (r - x - p) f))) =
          ∑ p ∈ Finset.range (r + 1),
            ∑ k ∈ Finset.range (r - p + 1),
              PowerSeries.coeff p (PowerSeries.rescale (β / 2) cotMulXSeries) •
                ((dt ^ p) (PowerSeries.coeff k f) * PowerSeries.coeff (r - p - k) g) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij' (fun pk _ ↦ ⟨pk.2, r - pk.1 - pk.2⟩)
        (fun px _ ↦ ⟨r - px.1 - px.2, px.1⟩)
        (fun ⟨x, p⟩ h ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega)
        (fun ⟨p, k⟩ h ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega)
        (fun ⟨x, p⟩ h ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range] at h
          exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl))
        (fun ⟨p, k⟩ h ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range] at h
          exact Sigma.ext rfl (heq_of_eq (by dsimp only; omega)))
        (fun ⟨x, p⟩ h ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range] at h
          dsimp only
          rw [show r - p - (r - x - p) = x by omega, mul_comm])
    have hB :
        (∑ x ∈ Finset.range (r + 1),
            ∑ p ∈ Finset.range (r - x + 1),
              PowerSeries.coeff p (PowerSeries.rescale (β / 2) cotMulXSeries) •
                (PowerSeries.coeff x f * (dt ^ p) (PowerSeries.coeff (r - x - p) g))) =
          ∑ p ∈ Finset.range (r + 1),
            ∑ k ∈ Finset.range (r - p + 1),
              PowerSeries.coeff p (PowerSeries.rescale (β / 2) cotMulXSeries) •
                (PowerSeries.coeff k f * (dt ^ p) (PowerSeries.coeff (r - p - k) g)) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij' (fun pk _ ↦ ⟨pk.2, pk.1⟩) (fun px _ ↦ ⟨px.2, px.1⟩)
        (fun ⟨x, p⟩ h ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega)
        (fun ⟨p, k⟩ h ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega)
        (fun ⟨x, p⟩ _ ↦ rfl) (fun ⟨p, k⟩ _ ↦ rfl)
        (fun ⟨x, p⟩ _ ↦ by dsimp only; rw [show r - p - x = r - x - p by omega])
    rw [hA, hB, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [term]
    rw [smul_sub]
  exact hRHS.symm

theorem isTimeVanishingFormal_D2_op {d : ℕ} (β : ℂ) {f g : FormalField d}
    (hf : IsAsymptoticallyStaticFormal f) (hg : IsAsymptoticallyStaticFormal g) :
    IsTimeVanishingFormal (D2_op β f g) := by
  intro r
  rw [coeff_D2_op_d2Term]
  refine isTimeVanishing_sum _ _ fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  refine isTimeVanishing_smul _ (isTimeVanishing_sum _ _ fun k _ ↦
    isTimeVanishing_sum _ _ fun j hj ↦ isTimeVanishing_smul _ ?_)
  have hjlt : j < 2 * m := Finset.mem_range.mp hj
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · exact isAsymptoticallyStatic_mul_isTimeVanishing
      (isAsymptoticallyStatic_dt_pow 0 (hf k))
      (isAsymptoticallyStatic_dt_pow_isTimeVanishing (by omega) (hg (r - 2 * m - k)))
  · exact isAsymptoticallyStatic_isTimeVanishing_mul
      (isAsymptoticallyStatic_dt_pow_isTimeVanishing hjpos (hf k))
      (isAsymptoticallyStatic_dt_pow (2 * m - 1 - j) (hg (r - 2 * m - k)))

theorem isAsymptoticallyStaticFormal_D2_op {d : ℕ} (β : ℂ) {f g : FormalField d}
    (hf : IsAsymptoticallyStaticFormal f) (hg : IsAsymptoticallyStaticFormal g) :
    IsAsymptoticallyStaticFormal (D2_op β f g) :=
  isAsymptoticallyStaticFormal_of_isTimeVanishing (isTimeVanishingFormal_D2_op β hf hg)

theorem sub_D_op_isDtTotalDeriv {d : ℕ} (β : ℂ) (f g : FormalField d)
    (hf : IsAsymptoticallyStaticFormal f) (hg : IsAsymptoticallyStaticFormal g) :
    IsDtTotalDeriv (g * D_op β f - f * D_op β g) :=
  ⟨D2_op β f g, (dtFormal_D2_op β f g).symm, isTimeVanishingFormal_D2_op β hf hg⟩

theorem D2_op_coeff_zero {d : ℕ} (β : ℂ) (f g : FormalField d) :
    PowerSeries.coeff 0 (D2_op β f g) = 0 := by
  simp [coeff_D2_op]

theorem D2_op_coeff_one {d : ℕ} (β : ℂ) (f g : FormalField d) :
    PowerSeries.coeff 1 (D2_op β f g) = 0 := by
  simp [coeff_D2_op]

theorem D2_op_coeff_two {d : ℕ} (β : ℂ) (f g : FormalField d) :
    PowerSeries.coeff 2 (D2_op β f g) =
      (β ^ 2 / 12) • (PowerSeries.coeff 0 f * dt (PowerSeries.coeff 0 g) -
        dt (PowerSeries.coeff 0 f) * PowerSeries.coeff 0 g) := by
  rw [coeff_D2_op_d2Term, show (2 : ℕ) / 2 = 1 by norm_num, Finset.Icc_self, Finset.sum_singleton]
  simp only [d2Term, Nat.mul_one, Nat.sub_self, zero_add, Finset.range_one,
    Finset.sum_singleton, PowerSeries.coeff_rescale, coeff_cotMulXSeries_two]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, pow_zero, pow_one, one_apply_eq_self, one_smul, neg_smul,
    Nat.add_one_sub_one]
  rw [← neg_smul, show -((β / 2) ^ 2 * -(1 / 3 : ℂ)) = β ^ 2 / 12 by ring, ← sub_eq_add_neg]

theorem D2_op_coeff_four {d : ℕ} (β : ℂ) (f₀ g₀ : SmoothField d) :
    PowerSeries.coeff 4 (D2_op β (liftField f₀) (liftField g₀)) =
      (β ^ 4 / 720) • (f₀ * (dt ^ 3) g₀ - dt f₀ * (dt ^ 2) g₀ +
        (dt ^ 2) f₀ * dt g₀ - (dt ^ 3) f₀ * g₀) := by
  rw [coeff_D2_op_d2Term, show (4 : ℕ) / 2 = 2 by norm_num, Finset.sum_Icc_succ_top (by norm_num),
    Finset.Icc_self, Finset.sum_singleton]
  have hm1 : d2Term β (liftField f₀) (liftField g₀) 4 1 = 0 := by
    dsimp only [d2Term]
    have hs :
        ∑ k ∈ Finset.range (4 - 2 * 1 + 1),
          ∑ j ∈ Finset.range (2 * 1),
            (-1 : ℂ) ^ j •
              (((dt ^ j) (PowerSeries.coeff k (liftField f₀))) *
                ((dt ^ (2 * 1 - 1 - j))
                  (PowerSeries.coeff (4 - 2 * 1 - k) (liftField g₀)))) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hk0 : k = 0
      · subst hk0; simp
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        simp
    rw [hs, smul_zero]
  rw [hm1, zero_add]
  dsimp only [d2Term]
  rw [show 2 * 2 = 4 by norm_num]
  simp only [show 4 - 4 = 0 by norm_num, zero_add, Finset.range_one, Finset.sum_singleton,
    coeff_liftField_zero, PowerSeries.coeff_rescale, coeff_cotMulXSeries_four]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, pow_one, one_apply_eq_self, one_smul, neg_one_sq, neg_smul,
    show (-1 : ℂ) ^ 3 = -1 by norm_num]
  rw [← neg_smul, show -((β / 2) ^ 4 * -(1 / 45 : ℂ)) = β ^ 4 / 720 by ring]
  congr 1

theorem D2_op_zeta_coeff {d : ℕ} (β : ℂ) (f₀ g₀ : SmoothField d) {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.coeff (2 * m) (D2_op β (liftField f₀) (liftField g₀)) =
      (2 * riemannZeta (2 * m) * (β / (2 * Real.pi)) ^ (2 * m)) •
        ∑ n ∈ Finset.Icc 1 (2 * m),
          (-1 : ℂ) ^ (n + 1) • (((dt ^ (n - 1)) f₀) * ((dt ^ (2 * m - n)) g₀)) := by
  rw [coeff_D2_op_d2Term, show (2 * m) / 2 = m by omega,
    ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)]
  have hzero :
      ∑ m' ∈ (Finset.Icc 1 m).erase m, d2Term β (liftField f₀) (liftField g₀) (2 * m) m' = 0 := by
    refine Finset.sum_eq_zero fun m' hm' ↦ ?_
    have hlt : m' < m := by
      have hm_le := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hm')).2
      have hne := Finset.ne_of_mem_erase hm'
      omega
    dsimp only [d2Term]
    have hsum0 :
        ∑ k ∈ Finset.range (2 * m - 2 * m' + 1),
          ∑ j ∈ Finset.range (2 * m'),
            (-1 : ℂ) ^ j •
              (((dt ^ j) (PowerSeries.coeff k (liftField f₀))) *
                ((dt ^ (2 * m' - 1 - j))
                  (PowerSeries.coeff (2 * m - 2 * m' - k) (liftField g₀)))) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hk0 : k = 0
      · subst hk0
        have hpos : 2 * m - 2 * m' ≠ 0 := by omega
        obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hpos
        simp [hr']
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        simp
    rw [hsum0, smul_zero]
  rw [hzero, add_zero]
  dsimp only [d2Term]
  rw [Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    coeff_liftField_zero, coeff_liftField_zero, PowerSeries.coeff_rescale,
    coeff_cotMulXSeries_two_mul (by omega : m ≠ 0)]
  have hc : -((β / 2) ^ (2 * m) * (-2 * riemannZeta (2 * m) / (Real.pi : ℂ) ^ (2 * m))) =
      2 * riemannZeta (2 * m) * (β / (2 * Real.pi)) ^ (2 * m) := by
    rw [div_pow, div_pow, mul_pow]
    ring
  rw [hc]
  congr 1
  refine Finset.sum_bij' (fun j _ ↦ j + 1) (fun n _ ↦ n - 1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, Nat.lt_iff_add_one_le.mp (Finset.mem_range.mp hj)⟩)
    (fun n hn ↦ Finset.mem_range.mpr (by have h := Finset.mem_Icc.mp hn; omega))
    (fun j _ ↦ by omega)
    (fun n hn ↦ by have h := Finset.mem_Icc.mp hn; omega) ?_
  intro j hj
  have hj' : j < 2 * m := Finset.mem_range.mp hj
  have h1 : j + 1 - 1 = j := by omega
  have h2 : 2 * m - (j + 1) = 2 * m - 1 - j := by omega
  have h3 : (-1 : ℂ) ^ (j + 1 + 1) = (-1 : ℂ) ^ j := by
    rw [show j + 1 + 1 = j + 2 by omega, pow_add, neg_one_sq, mul_one]
  rw [h1, h2, h3]

theorem D2_op_odd_coeff {d : ℕ} (β : ℂ) (f₀ g₀ : SmoothField d) (m : ℕ) :
    PowerSeries.coeff (2 * m + 1) (D2_op β (liftField f₀) (liftField g₀)) = 0 := by
  rw [coeff_D2_op_d2Term]
  refine Finset.sum_eq_zero fun m' hm' ↦ ?_
  have hm_le := (Finset.mem_Icc.mp hm').2
  dsimp only [d2Term]
  have hsum0 :
      ∑ k ∈ Finset.range (2 * m + 1 - 2 * m' + 1),
        ∑ j ∈ Finset.range (2 * m'),
          (-1 : ℂ) ^ j •
            (((dt ^ j) (PowerSeries.coeff k (liftField f₀))) *
              ((dt ^ (2 * m' - 1 - j))
                (PowerSeries.coeff (2 * m + 1 - 2 * m' - k) (liftField g₀)))) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hk0 : k = 0
    · subst hk0
      have hpos : 2 * m + 1 - 2 * m' ≠ 0 := by omega
      obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      simp [hr']
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      simp
  rw [hsum0, smul_zero]

/-! ### Dynamical KMS discrete operator and $\mathrm{K}^2 = 1$ -/

@[simp]
theorem KMSDiscreteOp.toAlgHom_apply {d : ℕ} (θ : KMSDiscreteOp d) (f : SmoothField d) :
    θ.toAlgHom f = θ.toFun f := rfl

@[simp]
theorem KMSDiscreteOp.map_zero {d : ℕ} (θ : KMSDiscreteOp d) : θ.toFun 0 = 0 :=
  θ.toAlgHom.map_zero

@[simp]
theorem KMSDiscreteOp.map_one {d : ℕ} (θ : KMSDiscreteOp d) : θ.toFun 1 = 1 :=
  θ.map_one'

@[simp]
theorem KMSDiscreteOp.map_add {d : ℕ} (θ : KMSDiscreteOp d) (f g : SmoothField d) :
    θ.toFun (f + g) = θ.toFun f + θ.toFun g :=
  θ.map_add' f g

@[simp]
theorem KMSDiscreteOp.map_sub {d : ℕ} (θ : KMSDiscreteOp d) (f g : SmoothField d) :
    θ.toFun (f - g) = θ.toFun f - θ.toFun g :=
  θ.toAlgHom.map_sub f g

@[simp]
theorem KMSDiscreteOp.map_neg {d : ℕ} (θ : KMSDiscreteOp d) (f : SmoothField d) :
    θ.toFun (-f) = -θ.toFun f :=
  θ.toAlgHom.map_neg f

@[simp]
theorem KMSDiscreteOp.map_smul {d : ℕ} (θ : KMSDiscreteOp d) (c : ℂ) (f : SmoothField d) :
    θ.toFun (c • f) = c • θ.toFun f :=
  θ.map_smul' c f

theorem KMSDiscreteOp.map_mul {d : ℕ} (θ : KMSDiscreteOp d) (f g : SmoothField d) :
    θ.toFun (f * g) = θ.toFun f * θ.toFun g :=
  θ.map_mul' f g

theorem KMSDiscreteOp.map_dt {d : ℕ} (θ : KMSDiscreteOp d) (f : SmoothField d) :
    θ.toFun (dt f) = -dt (θ.toFun f) :=
  θ.map_dt' f

@[simp]
theorem KMSDiscreteOp.involutive {d : ℕ} (θ : KMSDiscreteOp d) (f : SmoothField d) :
    θ.toFun (θ.toFun f) = f :=
  θ.involutive' f

@[simp]
theorem KMSDiscreteOp.lift_apply_coeff {d : ℕ} (θ : KMSDiscreteOp d) (f : FormalField d)
    (n : ℕ) : PowerSeries.coeff n (θ.lift f) = θ.toFun (PowerSeries.coeff n f) := by
  rw [KMSDiscreteOp.lift, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
  rfl

theorem KMSDiscreteOp.lift_involutive {d : ℕ} (θ : KMSDiscreteOp d) (f : FormalField d) :
    θ.lift (θ.lift f) = f := by
  refine PowerSeries.ext fun n ↦ ?_
  simp

@[simp]
theorem KMSDiscreteOp.lift_hbar {d : ℕ} (θ : KMSDiscreteOp d) :
    θ.lift (hbar d) = hbar d := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [KMSDiscreteOp.lift_apply_coeff, hbar_def]
  by_cases hn : n = 1
  · subst hn; simp
  · simp [PowerSeries.coeff_X, hn]

theorem KMSDiscreteOp.lift_dtFormal {d : ℕ} (θ : KMSDiscreteOp d) (f : FormalField d) :
    θ.lift (dtFormal f) = -dtFormal (θ.lift f) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [KMSDiscreteOp.lift_apply_coeff, coeff_dtFormal, θ.map_dt', _root_.map_neg, coeff_dtFormal,
    KMSDiscreteOp.lift_apply_coeff]

theorem KMSDiscreteOp.map_dt_pow {d : ℕ} (θ : KMSDiscreteOp d) (k : ℕ) (f : SmoothField d) :
    θ.toFun ((dt ^ k) f) = (-1 : ℂ) ^ k • ((dt ^ k) (θ.toFun f)) := by
  induction k with
  | zero => simp [one_apply_eq_self]
  | succ k ih =>
    have hsucc : ∀ x : SmoothField d, (dt ^ (k + 1)) x = dt ((dt ^ k) x) := fun x ↦ by
      rw [pow_succ']; rfl
    rw [hsucc, θ.map_dt', ih, _root_.map_smul, hsucc, pow_succ', neg_one_mul, neg_smul]

theorem KMSDiscreteOp.lift_evalDtSeries_even {d : ℕ} (θ : KMSDiscreteOp d)
    {p : PowerSeries ℂ} (hp : ∀ k : ℕ, PowerSeries.coeff (2 * k + 1) p = 0)
    (f : FormalField d) :
    θ.lift (evalDtSeries p f) = evalDtSeries p (θ.lift f) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [KMSDiscreteOp.lift_apply_coeff, coeff_evalDtSeries, coeff_evalDtSeries]
  rw [show θ.toFun _ = θ.toAlgHom _ from rfl, _root_.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [_root_.map_smul, KMSDiscreteOp.toAlgHom_apply, θ.map_dt_pow, KMSDiscreteOp.lift_apply_coeff]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hpow : (-1 : ℂ) ^ (m + m) = 1 := (Even.neg_one_pow ⟨m, rfl⟩)
    rw [hpow, one_smul]
  · rw [hp m, zero_smul, zero_smul]

theorem KMSDiscreteOp.lift_evalDtSeries_odd {d : ℕ} (θ : KMSDiscreteOp d)
    {p : PowerSeries ℂ} (hp : ∀ k : ℕ, PowerSeries.coeff (2 * k) p = 0)
    (f : FormalField d) :
    θ.lift (evalDtSeries p f) = -evalDtSeries p (θ.lift f) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [KMSDiscreteOp.lift_apply_coeff, _root_.map_neg, coeff_evalDtSeries, coeff_evalDtSeries]
  rw [show θ.toFun _ = θ.toAlgHom _ from rfl, _root_.map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [_root_.map_smul, KMSDiscreteOp.toAlgHom_apply, θ.map_dt_pow, KMSDiscreteOp.lift_apply_coeff]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega, hp m, zero_smul, zero_smul, neg_zero]
  · have hpow : (-1 : ℂ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow (odd_two_mul_add_one m)
    rw [hpow, neg_one_smul, smul_neg]

theorem KMSDiscreteOp.lift_sfC {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ) (f : FormalField d) :
    θ.lift (sfC β f) = sfC β (θ.lift f) := by
  rw [sfC_def]
  refine θ.lift_evalDtSeries_even (fun k ↦ ?_) f
  rw [PowerSeries.coeff_rescale, coeff_cosSeries_odd, mul_zero]

theorem KMSDiscreteOp.lift_sfS {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ) (f : FormalField d) :
    θ.lift (sfS β f) = -sfS β (θ.lift f) := by
  rw [sfS_def]
  refine θ.lift_evalDtSeries_odd (fun k ↦ ?_) f
  rw [PowerSeries.coeff_rescale, coeff_sinSeries_even, mul_zero]

theorem KMSDiscreteOp.lift_sfT {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ) (f : FormalField d) :
    θ.lift (sfT β f) = -sfT β (θ.lift f) := by
  rw [sfT_def]
  refine θ.lift_evalDtSeries_odd (fun k ↦ ?_) f
  rw [PowerSeries.coeff_rescale, coeff_tanSeries_even, mul_zero]

theorem KMSDiscreteOp.lift_D_op {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ) (f : FormalField d) :
    θ.lift (D_op β f) = D_op β (θ.lift f) := by
  rw [D_op_def]
  refine θ.lift_evalDtSeries_even (fun k ↦ ?_) f
  rw [PowerSeries.coeff_rescale, coeff_cotMulXSeries_odd, mul_zero]

theorem KMSDiscreteOp.lift_sfSinDiv {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ) (f : FormalField d) :
    θ.lift (sfSinDiv β f) = -sfSinDiv β (θ.lift f) := by
  rw [sfSinDiv_def, LinearMap.comp_apply, LinearMap.smul_apply, _root_.map_smul,
    θ.lift_evalDtSeries_even (fun k ↦ ?_), θ.lift_dtFormal, _root_.map_neg, smul_neg]
  · rfl
  · rw [PowerSeries.coeff_rescale, coeff_sinDivXSeries_odd, mul_zero]

theorem KMSDiscreteOp.lift_D2_op {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ) (f g : FormalField d) :
    θ.lift (D2_op β f g) = -D2_op β (θ.lift f) (θ.lift g) := by
  refine PowerSeries.ext fun r ↦ ?_
  simp only [KMSDiscreteOp.lift_apply_coeff, _root_.map_neg, coeff_D2_op_d2Term]
  rw [show θ.toFun _ = θ.toAlgHom _ from rfl, _root_.map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  dsimp only [d2Term]
  rw [_root_.map_smul, ← smul_neg]
  congr 1
  rw [_root_.map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [_root_.map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : j < 2 * m := Finset.mem_range.mp hj
  rw [_root_.map_smul, KMSDiscreteOp.toAlgHom_apply, θ.map_mul', θ.map_dt_pow, θ.map_dt_pow,
    smul_mul_assoc, mul_smul_comm, KMSDiscreteOp.lift_apply_coeff, KMSDiscreteOp.lift_apply_coeff]
  have hinner : ∀ x : SmoothField d,
      (-1 : ℂ) ^ j • ((-1 : ℂ) ^ (2 * m - 1 - j) • x) = -x := fun x ↦ by
    rw [smul_smul, ← pow_add, show j + (2 * m - 1 - j) = 2 * m - 1 by omega,
      (by use m - 1; omega : Odd (2 * m - 1)).neg_one_pow, neg_one_smul]
  rw [hinner, smul_neg]

theorem KMSDiscreteOp.map_timeVanishing {d : ℕ} (θ : KMSDiscreteOp d) {f : SmoothField d}
    (hf : f.IsTimeVanishing) : (θ.toFun f).IsTimeVanishing :=
  θ.map_timeVanishing' f hf

theorem KMSDiscreteOp.map_isAsymptoticallyStatic {d : ℕ} (θ : KMSDiscreteOp d)
    {f : SmoothField d} (hf : f.IsAsymptoticallyStatic) :
    (θ.toFun f).IsAsymptoticallyStatic := by
  rcases hf with ⟨c, hc, hvan⟩
  have hdt : dt (θ.toFun c) = 0 := by
    have h := θ.map_dt' c
    rw [hc, θ.map_zero] at h
    exact neg_eq_zero.mp h.symm
  exact ⟨θ.toFun c, hdt, by rw [← θ.map_sub]; exact θ.map_timeVanishing hvan⟩

theorem KMSDiscreteOp.lift_isTimeVanishingFormal {d : ℕ} (θ : KMSDiscreteOp d)
    {f : FormalField d} (hf : IsTimeVanishingFormal f) :
    IsTimeVanishingFormal (θ.lift f) := fun n ↦ by
  rw [KMSDiscreteOp.lift_apply_coeff]
  exact θ.map_timeVanishing (hf n)

theorem KMSDiscreteOp.lift_isAsymptoticallyStaticFormal {d : ℕ} (θ : KMSDiscreteOp d)
    {f : FormalField d} (hf : IsAsymptoticallyStaticFormal f) :
    IsAsymptoticallyStaticFormal (θ.lift f) := fun n ↦ by
  rw [KMSDiscreteOp.lift_apply_coeff]
  exact θ.map_isAsymptoticallyStatic (hf n)

theorem KMSDiscreteOp.lift_isDtTotalDeriv {d : ℕ} (θ : KMSDiscreteOp d) {f : FormalField d}
    (hf : IsDtTotalDeriv f) : IsDtTotalDeriv (θ.lift f) := by
  rcases hf with ⟨h, rfl, hh⟩
  exact ⟨-θ.lift h, by rw [θ.lift_dtFormal, _root_.map_neg],
    isTimeVanishingFormal_neg (θ.lift_isTimeVanishingFormal hh)⟩

theorem isAsymptoticallyStaticFormal_kmsFormalR {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ)
    {p : RAFieldPair (FormalField d)}
    (hr : IsAsymptoticallyStaticFormal p.r) (ha : IsAsymptoticallyStaticFormal p.a) :
    IsAsymptoticallyStaticFormal (kmsFormalR θ β p) := by
  rw [kmsFormalR_def]
  exact θ.lift_isAsymptoticallyStaticFormal
    (isAsymptoticallyStaticFormal_add (isAsymptoticallyStaticFormal_sfC β hr)
      (isAsymptoticallyStaticFormal_smul _
        (isAsymptoticallyStaticFormal_hbar_mul (isAsymptoticallyStaticFormal_sfS β ha))))

theorem isAsymptoticallyStaticFormal_kmsFormalA {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ)
    {p : RAFieldPair (FormalField d)}
    (hr : IsAsymptoticallyStaticFormal p.r) (ha : IsAsymptoticallyStaticFormal p.a) :
    IsAsymptoticallyStaticFormal (kmsFormalA θ β p) := by
  rw [kmsFormalA_def]
  exact θ.lift_isAsymptoticallyStaticFormal
    (isAsymptoticallyStaticFormal_add (isAsymptoticallyStaticFormal_sfC β ha)
      (isAsymptoticallyStaticFormal_smul _ (isAsymptoticallyStaticFormal_sfSinDiv β hr)))

theorem isAsymptoticallyStaticFormal_kmsFormal {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ)
    {p : RAFieldPair (FormalField d)}
    (hr : IsAsymptoticallyStaticFormal p.r) (ha : IsAsymptoticallyStaticFormal p.a) :
    IsAsymptoticallyStaticFormal (kmsFormal θ β p).r ∧
      IsAsymptoticallyStaticFormal (kmsFormal θ β p).a :=
  ⟨isAsymptoticallyStaticFormal_kmsFormalR θ β hr ha,
    isAsymptoticallyStaticFormal_kmsFormalA θ β hr ha⟩

theorem isTimeVanishingFormal_kmsFormalR {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ)
    {p : RAFieldPair (FormalField d)}
    (hr : IsTimeVanishingFormal p.r) (ha : IsAsymptoticallyStaticFormal p.a) :
    IsTimeVanishingFormal (kmsFormalR θ β p) := by
  rw [kmsFormalR_def]
  exact θ.lift_isTimeVanishingFormal
    (isTimeVanishingFormal_add (isTimeVanishingFormal_sfC β hr)
      (isTimeVanishingFormal_smul _ (isTimeVanishingFormal_hbar_mul
        (isTimeVanishingFormal_of_isDtTotalDeriv (sfS_isDtTotalDeriv β p.a ha)))))

theorem isTimeVanishingFormal_kmsFormalA {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ)
    {p : RAFieldPair (FormalField d)}
    (hr : IsAsymptoticallyStaticFormal p.r) (ha : IsTimeVanishingFormal p.a) :
    IsTimeVanishingFormal (kmsFormalA θ β p) := by
  rw [kmsFormalA_def]
  exact θ.lift_isTimeVanishingFormal
    (isTimeVanishingFormal_add (isTimeVanishingFormal_sfC β ha)
      (isTimeVanishingFormal_smul _
        (isTimeVanishingFormal_sfSinDiv_of_isAsymptoticallyStatic β hr)))

/-- Dynamical KMS transformation is an exact $\mathbb{Z}_2$ involution: $\mathrm{K}^2 = 1$
(`main.tex:488`). -/
theorem kmsFormal_involutive {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ)
    (p : RAFieldPair (FormalField d)) :
    kmsFormal θ β (kmsFormal θ β p) = p := by
  refine RAFieldPair.ext ?_ ?_
  · simp only [kmsFormal_r, kmsFormal_a, kmsFormalR_def, kmsFormalA_def]
    rw [map_add, map_smul, map_mul, θ.lift_sfC, θ.lift_hbar, θ.lift_sfS,
      θ.lift_involutive, θ.lift_involutive]
    simp only [map_add, map_smul, mul_add, smul_add, mul_neg, smul_neg, neg_add,
      sfC_hbar_mul, sfC_comp_sfS, sfS_comp_sfSinDiv, mul_smul_comm, hbar_mul_sfSinDiv, smul_smul]
    have hc1 : (Complex.I / 2) * (2 * Complex.I) = -1 := by
      calc (Complex.I / 2) * (2 * Complex.I) = Complex.I * Complex.I := by ring
        _ = -1 := by rw [← sq, Complex.I_sq]
    rw [hc1, neg_one_smul, neg_neg]
    have hsum :
        sfC β (sfC β p.r) + (Complex.I / 2) • (hbar d * sfS β (sfC β p.a)) +
          (-((Complex.I / 2) • (hbar d * sfS β (sfC β p.a))) + sfS β (sfS β p.r)) =
          sfC β (sfC β p.r) + sfS β (sfS β p.r) := by
      abel
    rw [hsum, sfC_sq_add_sfS_sq]
  · simp only [kmsFormal_r, kmsFormal_a, kmsFormalR_def, kmsFormalA_def]
    rw [map_add, map_smul, θ.lift_sfC, θ.lift_sfSinDiv, θ.lift_involutive, θ.lift_involutive]
    simp only [map_add, map_smul, smul_add, smul_neg, neg_add, sfC_comp_sfSinDiv,
      sfSinDiv_hbar_mul, smul_smul]
    have hc2 : (2 * Complex.I) * (Complex.I / 2) = -1 := by
      calc (2 * Complex.I) * (Complex.I / 2) = Complex.I * Complex.I := by ring
        _ = -1 := by rw [← sq, Complex.I_sq]
    rw [hc2, neg_one_smul, neg_neg]
    have hsum :
        sfC β (sfC β p.a) + (2 * Complex.I) • sfSinDiv β (sfC β p.r) +
          (-((2 * Complex.I) • sfSinDiv β (sfC β p.r)) + sfS β (sfS β p.a)) =
          sfC β (sfC β p.a) + sfS β (sfS β p.a) := by
      abel
    rw [hsum, sfC_sq_add_sfS_sq]

theorem kmsFormalR_coeff_zero {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ) (fr fa : SmoothField d) :
    PowerSeries.coeff 0 (kmsFormalR θ β ⟨liftField fr, liftField fa⟩) = θ.toFun fr := by
  rw [kmsFormalR_def, KMSDiscreteOp.lift_apply_coeff, map_add, PowerSeries.coeff_smul, hbar_def,
    PowerSeries.coeff_zero_X_mul, smul_zero, add_zero, sfC_def, coeff_evalDtSeries]
  simp [one_apply_eq_self]

theorem kmsFormalR_coeff_one {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ) (fr fa : SmoothField d) :
    PowerSeries.coeff 1 (kmsFormalR θ β ⟨liftField fr, liftField fa⟩) = 0 := by
  rw [kmsFormalR_def, KMSDiscreteOp.lift_apply_coeff, map_add, PowerSeries.coeff_smul, hbar_def,
    PowerSeries.coeff_succ_X_mul, sfS_def, coeff_evalDtSeries, Finset.sum_range_one,
    Nat.sub_zero, PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_sinSeries, zero_smul, smul_zero,
    add_zero, sfC_def, coeff_evalDtSeries, Finset.sum_range_succ, Finset.sum_range_one]
  simp

theorem kmsFormalR_coeff_two {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ) (fr fa : SmoothField d) :
    PowerSeries.coeff 2 (kmsFormalR θ β ⟨liftField fr, liftField fa⟩) =
      (1 / 4 : ℂ) • θ.toFun ((Complex.I * β) • dt fa - (β ^ 2 / 2) • ((dt ^ 2) fr)) := by
  rw [kmsFormalR_def, KMSDiscreteOp.lift_apply_coeff, map_add, PowerSeries.coeff_smul, hbar_def,
    PowerSeries.coeff_succ_X_mul, sfC_def, sfS_def, coeff_evalDtSeries, coeff_evalDtSeries,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, coeff_liftField_succ, map_zero, smul_zero, add_zero, zero_add,
    Nat.sub_self, coeff_liftField_zero, PowerSeries.coeff_rescale, coeff_cosSeries_two,
    coeff_sinSeries_one, pow_one, smul_smul, KMSDiscreteOp.map_add, KMSDiscreteOp.map_sub,
    KMSDiscreteOp.map_smul, smul_sub]
  have h1 : (1 / 4 : ℂ) * (Complex.I * β) = Complex.I / 2 * (β / 2 * 1) := by ring
  have h2 : (1 / 4 : ℂ) * (β ^ 2 / 2) = -((β / 2) ^ 2 * -(1 / 2 : ℂ)) := by ring
  rw [h1, h2, neg_smul, sub_neg_eq_add, add_comm]

theorem kmsFormalA_coeff_zero {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ) (fr fa : SmoothField d) :
    PowerSeries.coeff 0 (kmsFormalA θ β ⟨liftField fr, liftField fa⟩) =
      θ.toFun (fa + (Complex.I * β) • dt fr) := by
  rw [kmsFormalA_def, KMSDiscreteOp.lift_apply_coeff, map_add, PowerSeries.coeff_smul, sfC_def,
    sfSinDiv_def, LinearMap.comp_apply, LinearMap.smul_apply, PowerSeries.coeff_smul,
    dtFormal_liftField, coeff_evalDtSeries, coeff_evalDtSeries, Finset.sum_range_one,
    Finset.sum_range_one]
  simp only [Nat.sub_zero, pow_zero, one_apply_eq_self, coeff_liftField_zero,
    PowerSeries.coeff_rescale, one_mul, PowerSeries.coeff_zero_eq_constantCoeff,
    constantCoeff_cosSeries, one_smul, coeff_sinDivXSeries_zero, smul_smul]
  rw [show (2 * Complex.I) * (β / 2) = Complex.I * β by ring]

theorem kmsFormalA_coeff_one {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ) (fr fa : SmoothField d) :
    PowerSeries.coeff 1 (kmsFormalA θ β ⟨liftField fr, liftField fa⟩) = 0 := by
  rw [kmsFormalA_def, KMSDiscreteOp.lift_apply_coeff, map_add, PowerSeries.coeff_smul, sfC_def,
    sfSinDiv_def, LinearMap.comp_apply, LinearMap.smul_apply, PowerSeries.coeff_smul,
    dtFormal_liftField, coeff_evalDtSeries, coeff_evalDtSeries, Finset.sum_range_succ,
    Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
  simp [coeff_sinDivXSeries_odd 0]

theorem kmsFormalA_coeff_two {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ) (fr fa : SmoothField d) :
    PowerSeries.coeff 2 (kmsFormalA θ β ⟨liftField fr, liftField fa⟩) =
      -(β ^ 2 / 8) • θ.toFun ((dt ^ 2) fa + (Complex.I * β / 3) • ((dt ^ 3) fr)) := by
  rw [kmsFormalA_def, KMSDiscreteOp.lift_apply_coeff, map_add, PowerSeries.coeff_smul, sfC_def,
    sfSinDiv_def, LinearMap.comp_apply, LinearMap.smul_apply, PowerSeries.coeff_smul,
    dtFormal_liftField, coeff_evalDtSeries, coeff_evalDtSeries, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, coeff_liftField_succ, map_zero, smul_zero, add_zero, zero_add,
    Nat.sub_self, coeff_liftField_zero, PowerSeries.coeff_rescale, coeff_cosSeries_two,
    coeff_sinDivXSeries_two, smul_smul]
  rw [show (dt ^ 2) (dt fr) = (dt ^ 3) fr by rw [pow_succ]; rfl]
  simp only [KMSDiscreteOp.map_add, KMSDiscreteOp.map_smul, smul_add, smul_smul]
  have h1 : (β / 2) ^ 2 * -(1 / 2 : ℂ) = -(β ^ 2 / 8) := by ring
  have h2 : 2 * Complex.I * (β / 2 * ((β / 2) ^ 2 * -(1 / 6 : ℂ))) =
      -(β ^ 2 / 8) * (Complex.I * β / 3) := by ring
  rw [h1, h2]

theorem kmsAnalyticShift_involutive {d : ℕ} {ε : ℂ} (hε : ε ^ 2 = 1) (a : ℂ)
    (f : ℂ × EuclideanSpace ℝ (Fin d) → ℂ) :
    kmsAnalyticShift ε a (kmsAnalyticShift ε a f) = f := by
  ext p
  simp only [kmsAnalyticShift_def, ← mul_assoc, ← sq, hε, one_mul]
  congr 2
  ring

theorem timeReverseKMS_nonvacuous (d : ℕ) :
    ∃ θ : KMSDiscreteOp d, ∃ f : SmoothField d, θ.toFun (dt f) ≠ 0 := by
  have hlin : ContDiff ℝ ∞ (fun p : Spacetime d ↦ (p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  refine ⟨timeReverseKMS d 1 (by norm_num), ⟨fun p ↦ (p.1 : ℂ), hlin⟩, ?_⟩
  intro h
  have h0 := congrArg (fun g : SmoothField d ↦ g 0) h
  have hL : dt ⟨fun p : Spacetime d ↦ (p.1 : ℂ), hlin⟩ 0 = 1 := by
    rw [dt_apply, SmoothField.coe_mk]
    have hfd : HasFDerivAt (fun p : Spacetime d ↦ (p.1 : ℂ))
        (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))))
        (0 : Spacetime d) :=
      Complex.ofRealCLM.hasFDerivAt.comp (0 : Spacetime d)
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt
    rw [hfd.fderiv]
    simp
  rw [timeReverseKMS_apply, SmoothField.zero_apply] at h0
  have h0pt : (-(0 : Spacetime d).1, (1 : ℝ) • (0 : Spacetime d).2) = (0 : Spacetime d) := by
    ext <;> simp
  rw [h0pt, hL] at h0
  exact one_ne_zero h0

end

end Papers.arxiv_2601_22140

