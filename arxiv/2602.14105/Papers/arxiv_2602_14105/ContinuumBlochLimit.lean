module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naomichi Hatano, Gonzalo Ordonez,
   "Non-Hermitian Quantum Mechanics of Open Quantum Systems: Revisiting The One-Body Problem",
   arXiv:2602.14105 (v1), https://arxiv.org/abs/2602.14105v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2602_14105.Defs
public import Papers.arxiv_2602_14105.TightBindingBasics
public import Papers.arxiv_2602_14105.FeshbachGreenFunction

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Continuum Bloch Operator, Hermitization & Discretized Feshbach Limit (`arXiv:2602.14105`)

Formalization of Sec. 3.4 of Hatano and Ordonez (`arXiv:2602.14105v1`): continuum Bloch operator
and Hermitization (`eqG1330`--`eqG100`), discretized Feshbach decomposition and self-energy
(`eqG1410`--`eqG1520b`), `a → 0` continuum limits (`eqG1530a`--`c`, `eq1550`, `eqG157`), and
Section 3.4 errata disproofs (`L1920`, `L2043`--`L2046`, `L2108`, `L2121`, `L2135`).
-/

public section
namespace Papers.arxiv_2602_14105
open Complex Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Interval Topology
noncomputable section

private lemma star_mul_self_eq_normSq_bloch (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
private lemma lp_norm_sq_eq_tsum {α : Type*} (f : lp (fun _ : α ↦ ℂ) 2) :
    ‖f‖ ^ 2 = ∑' i : α, ‖f i‖ ^ 2 := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f
private lemma lp_summable_sq {α : Type*} (f : lp (fun _ : α ↦ ℂ) 2) :
    Summable (fun i : α ↦ ‖f i‖ ^ 2) := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
    f.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

/-! ### 1. Continuum Bloch Operator & Hermitization (`eqG1330`--`eqG100`) -/

/-- Kinetic energy matrix element `⟨φ | -(ħ² / (2m)) d²/dx² | ψ⟩_ℓ` on `[-ℓ, ℓ]` (`eqG1330`). -/
def restrictedKineticElem (m hbar ell : ℝ) (φ ψ'' : ℝ → ℂ) : ℂ :=
  -((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ∫ x in (-ell)..ell, star (φ x) * ψ'' x
@[simp, grind =] theorem restrictedKineticElem_apply (m hbar ell : ℝ) (φ ψ'' : ℝ → ℂ) :
    restrictedKineticElem m hbar ell φ ψ'' =
      -((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ∫ x in (-ell)..ell, star (φ x) * ψ'' x := by rfl
/-- Bloch boundary operator matrix element `⟨φ | L | ψ⟩_ℓ` on `[-ℓ, ℓ]` (`eqG80`, `eqG1360`). -/
def blochMatrixElem (m hbar ell : ℝ) (φ ψ' : ℝ → ℂ) : ℂ :=
  ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * (star (φ ell) * ψ' ell - star (φ (-ell)) * ψ' (-ell))
@[simp, grind =] theorem blochMatrixElem_apply (m hbar ell : ℝ) (φ ψ' : ℝ → ℂ) :
    blochMatrixElem m hbar ell φ ψ' = ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
      (star (φ ell) * ψ' ell - star (φ (-ell)) * ψ' (-ell)) := by rfl
/-- Restricted Hamiltonian matrix element `⟨φ | H_ℓ | ψ⟩_ℓ` on `[-ℓ, ℓ]` (`eqG133`). -/
def restrictedHamElem (m hbar ell : ℝ) (V : ℝ → ℝ) (φ ψ ψ'' : ℝ → ℂ) : ℂ :=
  ∫ x in (-ell)..ell, star (φ x) * (-((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ψ'' x + (V x : ℂ) * ψ x)
@[simp, grind =] theorem restrictedHamElem_apply (m hbar ell : ℝ) (V : ℝ → ℝ) (φ ψ ψ'' : ℝ → ℂ) :
    restrictedHamElem m hbar ell V φ ψ ψ'' = ∫ x in (-ell)..ell,
      star (φ x) * (-((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ψ'' x + (V x : ℂ) * ψ x) := by rfl
/-- Hermitized matrix element `⟨φ | H_ℓ + L | ψ⟩_ℓ` (`L1910`). -/
def hermitizedForm (m hbar ell : ℝ) (V : ℝ → ℝ) (φ ψ ψ' ψ'' : ℝ → ℂ) : ℂ :=
  restrictedHamElem m hbar ell V φ ψ ψ'' + blochMatrixElem m hbar ell φ ψ'
@[simp, grind =] theorem hermitizedForm_apply (m hbar ell : ℝ) (V : ℝ → ℝ) (φ ψ ψ' ψ'' : ℝ → ℂ) :
    hermitizedForm m hbar ell V φ ψ ψ' ψ'' =
      restrictedHamElem m hbar ell V φ ψ ψ'' + blochMatrixElem m hbar ell φ ψ' := by rfl

/-- Integration by parts for `restrictedKineticElem` on `[-ℓ, ℓ]` (`eqG1330`). -/
theorem restrictedKineticElem_eq_ibp {m hbar ell : ℝ} {φ φ' ψ' ψ'' : ℝ → ℂ}
    (hφ : ∀ x ∈ [[-ell, ell]], HasDerivAt φ (φ' x) x)
    (hψ' : ∀ x ∈ [[-ell, ell]], HasDerivAt ψ' (ψ'' x) x)
    (hφ' : ContinuousOn φ' [[-ell, ell]]) (hψ'' : ContinuousOn ψ'' [[-ell, ell]]) :
    restrictedKineticElem m hbar ell φ ψ'' = -blochMatrixElem m hbar ell φ ψ' +
      ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ∫ x in (-ell)..ell, star (φ' x) * ψ' x := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x hx ↦ (hφ x hx).star) hψ'
    (continuous_star.comp_continuousOn hφ').intervalIntegrable hψ''.intervalIntegrable
  rw [restrictedKineticElem_apply, hibp, blochMatrixElem_apply]; ring
/-- Matrix element of `L` under Siegert boundary conditions `eqG90` (`L1956`). -/
theorem blochMatrixElem_siegert (m hbar ell : ℝ) (K : ℂ) {φ ψ ψ' : ℝ → ℂ}
    (hR : ψ' ell = Complex.I * K * ψ ell) (hL : ψ' (-ell) = -Complex.I * K * ψ (-ell)) :
    blochMatrixElem m hbar ell φ ψ' = ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * Complex.I * K *
      (star (φ ell) * ψ ell + star (φ (-ell)) * ψ (-ell)) := by
  rw [blochMatrixElem_apply, hR, hL]; ring
/-- Boundary term in `eqG1330` under Siegert boundary conditions `eqG90` (`L1899`). -/
theorem siegert_boundary_term (m hbar ell : ℝ) (K : ℂ) {ψ ψ' : ℝ → ℂ}
    (hR : ψ' ell = Complex.I * K * ψ ell) (hL : ψ' (-ell) = -Complex.I * K * ψ (-ell)) :
    -blochMatrixElem m hbar ell ψ ψ' = -Complex.I * (((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * K) *
      ((‖ψ ell‖ ^ 2 + ‖ψ (-ell)‖ ^ 2 : ℝ) : ℂ) := by
  rw [blochMatrixElem_siegert m hbar ell K hR hL, star_mul_self_eq_normSq_bloch,
    star_mul_self_eq_normSq_bloch]; push_cast; ring

/-- Exact symmetric weak form of `hermitizedForm` (`⟨φ | H_ℓ + L | ψ⟩_ℓ`, `L1910`--`L1920`). -/
theorem hermitizedForm_eq_symmetric {m hbar ell : ℝ} {V : ℝ → ℝ}
    (hV : IntervalIntegrable V volume (-ell) ell) {φ φ' ψ ψ' ψ'' : ℝ → ℂ}
    (hφ : ∀ x ∈ [[-ell, ell]], HasDerivAt φ (φ' x) x)
    (hψ : ∀ x ∈ [[-ell, ell]], HasDerivAt ψ (ψ' x) x)
    (hψ' : ∀ x ∈ [[-ell, ell]], HasDerivAt ψ' (ψ'' x) x)
    (hφ' : ContinuousOn φ' [[-ell, ell]]) (hψ'' : ContinuousOn ψ'' [[-ell, ell]]) :
    hermitizedForm m hbar ell V φ ψ ψ' ψ'' = ∫ x in (-ell)..ell,
      (((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * (star (φ' x) * ψ' x) +
        (V x : ℂ) * (star (φ x) * ψ x)) := by
  have hcφ : ContinuousOn φ [[-ell, ell]] := fun x hx ↦ (hφ x hx).continuousAt.continuousWithinAt
  have hkin : IntervalIntegrable (fun x ↦ -((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
      (star (φ x) * ψ'' x)) volume (-ell) ell := by
    simpa only [Pi.mul_apply, Function.comp_apply] using
      ((continuous_star.comp_continuousOn hcφ).mul hψ'').intervalIntegrable.const_mul _
  have hpot : IntervalIntegrable (fun x ↦ (V x : ℂ) * (star (φ x) * ψ x)) volume (-ell) ell :=
    IntervalIntegrable.mul_continuousOn ⟨Complex.ofRealCLM.integrable_comp hV.1,
      Complex.ofRealCLM.integrable_comp hV.2⟩ ((continuous_star.comp_continuousOn hcφ).mul
      fun x hx ↦ (hψ x hx).continuousAt.continuousWithinAt)
  have hgrad : IntervalIntegrable (fun x ↦ ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) *
      (star (φ' x) * ψ' x)) volume (-ell) ell := by
    simpa only [Pi.mul_apply, Function.comp_apply] using ((continuous_star.comp_continuousOn
      hφ').mul fun x hx ↦ (hψ' x hx).continuousAt.continuousWithinAt).intervalIntegrable.const_mul _
  rw [hermitizedForm_apply, restrictedHamElem_apply, intervalIntegral.integral_congr
      (g := fun x ↦ -((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * (star (φ x) * ψ'' x) +
        (V x : ℂ) * (star (φ x) * ψ x)) (fun x _ ↦ by ring),
    intervalIntegral.integral_add hkin hpot, intervalIntegral.integral_const_mul,
    ← restrictedKineticElem_apply, restrictedKineticElem_eq_ibp hφ hψ' hφ' hψ'',
    ← intervalIntegral.integral_const_mul, intervalIntegral.integral_add hgrad hpot]; ring
/-- Hermiticity of `H_ℓ + L` on `[-ℓ, ℓ]`: `⟨φ | H_H | ψ⟩_ℓ = (⟨ψ | H_H | φ⟩_ℓ)*` (`L1910`). -/
theorem hermitizedForm_hermitian {m hbar ell : ℝ} {V : ℝ → ℝ}
    (hV : IntervalIntegrable V volume (-ell) ell) {φ φ' φ'' ψ ψ' ψ'' : ℝ → ℂ}
    (hφ : ∀ x ∈ [[-ell, ell]], HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ [[-ell, ell]], HasDerivAt φ' (φ'' x) x)
    (hψ : ∀ x ∈ [[-ell, ell]], HasDerivAt ψ (ψ' x) x)
    (hψ' : ∀ x ∈ [[-ell, ell]], HasDerivAt ψ' (ψ'' x) x)
    (hφ'' : ContinuousOn φ'' [[-ell, ell]]) (hψ'' : ContinuousOn ψ'' [[-ell, ell]]) :
    hermitizedForm m hbar ell V φ ψ ψ' ψ'' = star (hermitizedForm m hbar ell V ψ φ φ' φ'') := by
  rw [hermitizedForm_eq_symmetric hV hφ hψ hψ' (fun x hx ↦
      (hφ' x hx).continuousAt.continuousWithinAt) hψ'', hermitizedForm_eq_symmetric hV hψ hφ hφ'
      (fun x hx ↦ (hψ' x hx).continuousAt.continuousWithinAt) hφ'']
  change _ = conj _; rw [← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj, RCLike.star_def]; ring
/-- Repaired `L1920`: diagonal `⟨ψ | H_H | ψ⟩_ℓ` preserves the kinetic factor `ħ² / (2 m)`. -/
theorem hermitizedForm_diag_eq {m hbar ell : ℝ} {V : ℝ → ℝ}
    (hV : IntervalIntegrable V volume (-ell) ell) {ψ ψ' ψ'' : ℝ → ℂ}
    (hψ : ∀ x ∈ [[-ell, ell]], HasDerivAt ψ (ψ' x) x)
    (hψ' : ∀ x ∈ [[-ell, ell]], HasDerivAt ψ' (ψ'' x) x)
    (hψ'' : ContinuousOn ψ'' [[-ell, ell]]) :
    hermitizedForm m hbar ell V ψ ψ ψ' ψ'' = (((hbar ^ 2 / (2 * m)) *
      (∫ x in (-ell)..ell, ‖ψ' x‖ ^ 2) + ∫ x in (-ell)..ell, V x * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
  have hcψ : ContinuousOn ψ [[-ell, ell]] := fun x hx ↦ (hψ x hx).continuousAt.continuousWithinAt
  have hcψ' : ContinuousOn ψ' [[-ell, ell]] :=
    fun x hx ↦ (hψ' x hx).continuousAt.continuousWithinAt
  have h1 : IntervalIntegrable (fun x ↦ hbar ^ 2 / (2 * m) * ‖ψ' x‖ ^ 2) volume (-ell) ell := by
    simpa only [Pi.pow_apply] using ((hcψ'.norm.pow 2).const_mul _).intervalIntegrable
  have h2 : IntervalIntegrable (fun x ↦ V x * ‖ψ x‖ ^ 2) volume (-ell) ell := by
    simpa only [Pi.pow_apply] using hV.mul_continuousOn (hcψ.norm.pow 2)
  rw [hermitizedForm_eq_symmetric hV hψ hψ hψ' hcψ' hψ'', intervalIntegral.integral_congr
      (g := fun x ↦ (((hbar ^ 2 / (2 * m)) * ‖ψ' x‖ ^ 2 + V x * ‖ψ x‖ ^ 2 : ℝ) : ℂ)) fun x _ ↦
      by rw [star_mul_self_eq_normSq_bloch, star_mul_self_eq_normSq_bloch]; push_cast; rfl,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul]
/-- The diagonal expectation value `⟨ψ | H_H | ψ⟩_ℓ` is purely real (`L1920`--`L1922`). -/
theorem hermitizedForm_diag_im_zero {m hbar ell : ℝ} {V : ℝ → ℝ}
    (hV : IntervalIntegrable V volume (-ell) ell) {ψ ψ' ψ'' : ℝ → ℂ}
    (hψ : ∀ x ∈ [[-ell, ell]], HasDerivAt ψ (ψ' x) x)
    (hψ' : ∀ x ∈ [[-ell, ell]], HasDerivAt ψ' (ψ'' x) x)
    (hψ'' : ContinuousOn ψ'' [[-ell, ell]]) :
    (hermitizedForm m hbar ell V ψ ψ ψ' ψ'').im = 0 := by
  rw [hermitizedForm_diag_eq hV hψ hψ' hψ'', Complex.ofReal_im]
/-- Weak-form equivalence between `eqG1380` and `eqG100` under Siegert conditions `eqG90`. -/
theorem eqG100_quadratic_form_iff {m hbar ell : ℝ} {V : ℝ → ℝ} (K E : ℂ) {φ ψ ψ' ψ'' : ℝ → ℂ}
    (hR : ψ' ell = Complex.I * K * ψ ell) (hL : ψ' (-ell) = -Complex.I * K * ψ (-ell))
    (hE : E = ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * K ^ 2) :
    (hermitizedForm m hbar ell V φ ψ ψ' ψ'' - blochMatrixElem m hbar ell φ ψ' -
        E * ∫ x in (-ell)..ell, star (φ x) * ψ x = 0) ↔
      (hermitizedForm m hbar ell V φ ψ ψ' ψ'' - ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * Complex.I * K *
          (star (φ ell) * ψ ell + star (φ (-ell)) * ψ (-ell)) -
        ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * K ^ 2 * ∫ x in (-ell)..ell, star (φ x) * ψ x = 0) := by
  rw [blochMatrixElem_siegert m hbar ell K hR hL, hE]

/-! ### 2. Discretized Continuum Feshbach Formalism (`eqG1410`--`eqG1520b`) -/

/-- Discretized hopping amplitude `W(a) = ħ² / (2 m a²)` (`L2001`). -/
def discHopping (m hbar a : ℝ) : ℝ := hbar ^ 2 / (2 * m * a ^ 2)
@[simp, grind =] theorem discHopping_apply (m hbar a : ℝ) :
    discHopping m hbar a = hbar ^ 2 / (2 * m * a ^ 2) := by rfl
theorem discHopping_pos {m hbar a : ℝ} (hm : 0 < m) (hh : hbar ≠ 0) (ha : a ≠ 0) :
    0 < discHopping m hbar a :=
  div_pos (sq_pos_of_ne_zero hh) (mul_pos (mul_pos two_pos hm) (sq_pos_of_ne_zero ha))
/-- Discretized continuum Hamiltonian `H_a` on `ℤ → ℂ` (`eqG1410`). -/
def discHamOp (W : ℝ) (V : ℤ → ℝ) (ψ : ℤ → ℂ) (n : ℤ) : ℂ :=
  -(W : ℂ) * (ψ (n - 1) + ψ (n + 1) - 2 * ψ n) + (V n : ℂ) * ψ n
@[simp, grind =] theorem discHamOp_apply (W : ℝ) (V : ℤ → ℝ) (ψ : ℤ → ℂ) (n : ℤ) :
    discHamOp W V ψ n = -(W : ℂ) * (ψ (n - 1) + ψ (n + 1) - 2 * ψ n) + (V n : ℂ) * ψ n := by rfl
/-- Local site/bond Hamiltonian `a H_k` on `ℤ → ℂ` (`L2034`). -/
def discSiteOp (W : ℝ) (V : ℤ → ℝ) (k : ℤ) (ψ : ℤ → ℂ) (n : ℤ) : ℂ :=
  if n = k then (2 * (W : ℂ) + (V k : ℂ)) * ψ k - (W : ℂ) * ψ (k + 1)
  else if n = k + 1 then -(W : ℂ) * ψ k else 0
@[simp, grind =] theorem discSiteOp_apply (W : ℝ) (V : ℤ → ℝ) (k : ℤ) (ψ : ℤ → ℂ) (n : ℤ) :
    discSiteOp W V k ψ n = if n = k then (2 * (W : ℂ) + (V k : ℂ)) * ψ k - (W : ℂ) * ψ (k + 1)
      else if n = k + 1 then -(W : ℂ) * ψ k else 0 := by rfl
/-- Feshbach system projector `P` onto `|n| ≤ n_ℓ` (`L2026`). -/
def discProjP (n_ell : ℕ) (ψ : ℤ → ℂ) (n : ℤ) : ℂ := if |n| ≤ (n_ell : ℤ) then ψ n else 0
@[simp, grind =] theorem discProjP_apply (n_ell : ℕ) (ψ : ℤ → ℂ) (n : ℤ) :
    discProjP n_ell ψ n = if |n| ≤ (n_ell : ℤ) then ψ n else 0 := by rfl
/-- Feshbach environment projector `Q` onto `|n| > n_ℓ` (`L2027`). -/
def discProjQ (n_ell : ℕ) (ψ : ℤ → ℂ) (n : ℤ) : ℂ := if (n_ell : ℤ) < |n| then ψ n else 0
@[simp, grind =] theorem discProjQ_apply (n_ell : ℕ) (ψ : ℤ → ℂ) (n : ℤ) :
    discProjQ n_ell ψ n = if (n_ell : ℤ) < |n| then ψ n else 0 := by rfl
theorem discProjP_add_discProjQ (n_ell : ℕ) (ψ : ℤ → ℂ) (n : ℤ) :
    discProjP n_ell ψ n + discProjQ n_ell ψ n = ψ n := by
  simp only [discProjP_apply, discProjQ_apply]; split_ifs <;> first | omega | simp
/-- Projected system block `P H_a P` on `ℤ → ℂ` (`eqG110a`). -/
def discPHP (n_ell : ℕ) (W : ℝ) (V : ℤ → ℝ) (ψ : ℤ → ℂ) (n : ℤ) : ℂ :=
  discProjP n_ell (discHamOp W V (discProjP n_ell ψ)) n
@[simp, grind =] theorem discPHP_apply (n_ell : ℕ) (W : ℝ) (V : ℤ → ℝ) (ψ : ℤ → ℂ) (n : ℤ) :
    discPHP n_ell W V ψ n = discProjP n_ell (discHamOp W V (discProjP n_ell ψ)) n := by rfl
/-- Projected environment block `Q H_a Q` on `ℤ → ℂ`. -/
def discQHQ (n_ell : ℕ) (W : ℝ) (V : ℤ → ℝ) (ψ : ℤ → ℂ) (n : ℤ) : ℂ :=
  discProjQ n_ell (discHamOp W V (discProjQ n_ell ψ)) n
@[simp, grind =] theorem discQHQ_apply (n_ell : ℕ) (W : ℝ) (V : ℤ → ℝ) (ψ : ℤ → ℂ) (n : ℤ) :
    discQHQ n_ell W V ψ n = discProjQ n_ell (discHamOp W V (discProjQ n_ell ψ)) n := by rfl
/-- Coupling block `P H_a Q` on `ℤ → ℂ` (repaired `L2046`). -/
def discPHQ (n_ell : ℕ) (W : ℝ) (V : ℤ → ℝ) (ψ : ℤ → ℂ) (n : ℤ) : ℂ :=
  discProjP n_ell (discHamOp W V (discProjQ n_ell ψ)) n
@[simp, grind =] theorem discPHQ_apply (n_ell : ℕ) (W : ℝ) (V : ℤ → ℝ) (ψ : ℤ → ℂ) (n : ℤ) :
    discPHQ n_ell W V ψ n = discProjP n_ell (discHamOp W V (discProjQ n_ell ψ)) n := by rfl
/-- Coupling block `Q H_a P` on `ℤ → ℂ` (repaired `L2045`). -/
def discQHP (n_ell : ℕ) (W : ℝ) (V : ℤ → ℝ) (ψ : ℤ → ℂ) (n : ℤ) : ℂ :=
  discProjQ n_ell (discHamOp W V (discProjP n_ell ψ)) n
@[simp, grind =] theorem discQHP_apply (n_ell : ℕ) (W : ℝ) (V : ℤ → ℝ) (ψ : ℤ → ℂ) (n : ℤ) :
    discQHP n_ell W V ψ n = discProjQ n_ell (discHamOp W V (discProjP n_ell ψ)) n := by rfl

/-- Exact Feshbach four-block decomposition `H_a = P H_a P + P H_a Q + Q H_a P + Q H_a Q`. -/
theorem discHamOp_block_decomp (n_ell : ℕ) (W : ℝ) (V : ℤ → ℝ) (ψ : ℤ → ℂ) (n : ℤ) :
    discHamOp W V ψ n = discPHP n_ell W V ψ n + discPHQ n_ell W V ψ n +
      discQHP n_ell W V ψ n + discQHQ n_ell W V ψ n := by
  have hlin : discHamOp W V ψ n =
      discHamOp W V (discProjP n_ell ψ) n + discHamOp W V (discProjQ n_ell ψ) n := by
    rw [show discHamOp W V (discProjP n_ell ψ) n + discHamOp W V (discProjQ n_ell ψ) n =
      discHamOp W V (fun k ↦ discProjP n_ell ψ k + discProjQ n_ell ψ k) n by
        simp only [discHamOp_apply]; ring]
    congr 1; funext k; exact (discProjP_add_discProjQ n_ell ψ k).symm
  simp only [discPHP_apply, discPHQ_apply, discQHP_apply, discQHQ_apply, discProjP_apply,
    discProjQ_apply]; rw [hlin]; split_ifs <;> first | omega | ring
/-- Exact symmetric coupling formula for `Q H_a P` at both boundaries `±n_ℓ` (repaired `L2045`). -/
theorem discQHP_eq_boundary {n_ell : ℕ} (hn : 1 ≤ n_ell) (W : ℝ) (V : ℤ → ℝ)
    (ψ : ℤ → ℂ) (n : ℤ) :
    discQHP n_ell W V ψ n = if n = (n_ell : ℤ) + 1 then -(W : ℂ) * ψ n_ell
      else if n = -(n_ell : ℤ) - 1 then -(W : ℂ) * ψ (-n_ell) else 0 := by
  simp only [discQHP_apply, discProjQ_apply, discHamOp_apply, discProjP_apply, lt_abs, abs_le]
  by_cases hR : n = (n_ell : ℤ) + 1; · subst hR; split_ifs <;> first | omega | simp
  by_cases hL : n = -(n_ell : ℤ) - 1; · subst hL; split_ifs <;> first | omega | simp
  split_ifs <;> first | omega | simp
/-- Exact symmetric coupling formula for `P H_a Q` at both boundaries `±n_ℓ` (repaired `L2046`). -/
theorem discPHQ_eq_boundary {n_ell : ℕ} (hn : 1 ≤ n_ell) (W : ℝ) (V : ℤ → ℝ)
    (ψ : ℤ → ℂ) (n : ℤ) :
    discPHQ n_ell W V ψ n = if n = (n_ell : ℤ) then -(W : ℂ) * ψ (n_ell + 1)
      else if n = -(n_ell : ℤ) then -(W : ℂ) * ψ (-n_ell - 1) else 0 := by
  simp only [discPHQ_apply, discProjP_apply, discHamOp_apply, discProjQ_apply, lt_abs, abs_le]
  by_cases hR : n = (n_ell : ℤ); · subst hR; split_ifs <;> first | omega | ring
  by_cases hL : n = -(n_ell : ℤ); · subst hL; split_ifs <;> first | omega | ring
  split_ifs <;> first | omega | simp
/-- Pointwise evaluation of `discPHP` in the interior, at `±n_ℓ`, and outside (`eqG110a`). -/
theorem discPHP_eq_piecewise {n_ell : ℕ} (hn : 1 ≤ n_ell) (W : ℝ) {V : ℤ → ℝ}
    (hV : ∀ n : ℤ, (n_ell : ℤ) ≤ |n| → V n = 0) (ψ : ℤ → ℂ) (n : ℤ) :
    discPHP n_ell W V ψ n = if |n| < (n_ell : ℤ) then discHamOp W V ψ n
      else if n = (n_ell : ℤ) then -(W : ℂ) * ψ (n_ell - 1) + 2 * (W : ℂ) * ψ n_ell
      else if n = -(n_ell : ℤ) then -(W : ℂ) * ψ (-n_ell + 1) + 2 * (W : ℂ) * ψ (-n_ell)
      else 0 := by
  simp only [discPHP_apply, discProjP_apply, discHamOp_apply, abs_lt, abs_le]
  by_cases hint : -(n_ell : ℤ) < n ∧ n < (n_ell : ℤ); · split_ifs <;> first | omega | simp
  by_cases hR : n = (n_ell : ℤ)
  · subst hR; simp only [hV n_ell (by rw [abs_of_nonneg (by omega)]), Complex.ofReal_zero]
    split_ifs <;> first | omega | ring
  by_cases hL : n = -(n_ell : ℤ)
  · subst hL; simp only [hV (-n_ell) (by rw [abs_of_nonpos (by omega)]; omega),
      Complex.ofReal_zero]; split_ifs <;> first | omega | ring
  split_ifs <;> first | omega | simp
/-- Repaired `eqG110a`: `P H_a P = ∑_{k=-n_ℓ}^{n_ℓ - 1} (a H_k) + 2 W a |n_ℓ⟩⟨n_ℓ|`. -/
theorem discPHP_eq_sum_discSiteOp {n_ell : ℕ} (hn : 1 ≤ n_ell) (W : ℝ) {V : ℤ → ℝ}
    (hV : ∀ n : ℤ, (n_ell : ℤ) ≤ |n| → V n = 0) (ψ : ℤ → ℂ) (n : ℤ) :
    discPHP n_ell W V ψ n =
      (∑ k ∈ Finset.Icc (-(n_ell : ℤ)) ((n_ell : ℤ) - 1), discSiteOp W V k ψ n) +
        (if n = (n_ell : ℤ) then 2 * (W : ℂ) * ψ n_ell else 0) := by
  have hcongr : ∀ k ∈ Finset.Icc (-(n_ell : ℤ)) ((n_ell : ℤ) - 1), discSiteOp W V k ψ n =
      (if k = n then (2 * (W : ℂ) + (V k : ℂ)) * ψ k - (W : ℂ) * ψ (k + 1) else 0) +
      (if k = n - 1 then -(W : ℂ) * ψ k else 0) :=
    fun k _ ↦ by rw [discSiteOp_apply]; split_ifs <;> first | omega | ring
  have hsum : (∑ k ∈ Finset.Icc (-(n_ell : ℤ)) ((n_ell : ℤ) - 1), discSiteOp W V k ψ n) =
      (if -(n_ell : ℤ) ≤ n ∧ n ≤ (n_ell : ℤ) - 1 then
        (2 * (W : ℂ) + (V n : ℂ)) * ψ n - (W : ℂ) * ψ (n + 1) else 0) +
      (if -(n_ell : ℤ) + 1 ≤ n ∧ n ≤ (n_ell : ℤ) then -(W : ℂ) * ψ (n - 1) else 0) := by
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_Icc]; split_ifs <;> first | omega | simp
  rw [discPHP_eq_piecewise hn W hV, hsum]; simp only [abs_lt, discHamOp_apply]
  by_cases hR : n = (n_ell : ℤ); · subst hR; split_ifs <;> first | omega | ring
  by_cases hL : n = -(n_ell : ℤ)
  · subst hL; have hv := hV (-n_ell) (by rw [abs_of_nonpos (by omega)]; omega)
    split_ifs <;> first | omega | (simp only [hv, Complex.ofReal_zero]; ring)
  split_ifs <;> first | omega | ring

/-- Repaired bulk operator `H'` (`P H_a P - W a (|n_ℓ⟩⟨n_ℓ| + |-n_ℓ⟩⟨-n_ℓ|)`, `eqG1530a`). -/
def discHPrime (n_ell : ℕ) (W : ℝ) (V : ℤ → ℝ) (ψ : ℤ → ℂ) (n : ℤ) : ℂ :=
  discPHP n_ell W V ψ n - (if n = (n_ell : ℤ) ∨ n = -(n_ell : ℤ) then (W : ℂ) * ψ n else 0)
@[simp, grind =] theorem discHPrime_apply (n_ell : ℕ) (W : ℝ) (V : ℤ → ℝ) (ψ : ℤ → ℂ) (n : ℤ) :
    discHPrime n_ell W V ψ n = discPHP n_ell W V ψ n -
      (if n = (n_ell : ℤ) ∨ n = -(n_ell : ℤ) then (W : ℂ) * ψ n else 0) := by rfl
/-- Discretized effective Hamiltonian `H_eff(λ)` (`eqG152b`). -/
def discHeff (n_ell : ℕ) (W : ℝ) (V : ℤ → ℝ) (lam : ℂ) (ψ : ℤ → ℂ) (n : ℤ) : ℂ :=
  discPHP n_ell W V ψ n - (if n = (n_ell : ℤ) ∨ n = -(n_ell : ℤ) then (W : ℂ) * lam * ψ n else 0)
@[simp, grind =] theorem discHeff_apply (n_ell : ℕ) (W : ℝ) (V : ℤ → ℝ) (lam : ℂ)
    (ψ : ℤ → ℂ) (n : ℤ) : discHeff n_ell W V lam ψ n = discPHP n_ell W V ψ n -
      (if n = (n_ell : ℤ) ∨ n = -(n_ell : ℤ) then (W : ℂ) * lam * ψ n else 0) := by rfl

theorem discHPrime_apply_interior {n_ell : ℕ} (hn : 1 ≤ n_ell) (W : ℝ) {V : ℤ → ℝ}
    (hV : ∀ n : ℤ, (n_ell : ℤ) ≤ |n| → V n = 0) (ψ : ℤ → ℂ) {n : ℤ} (h : |n| < (n_ell : ℤ)) :
    discHPrime n_ell W V ψ n = discHamOp W V ψ n := by
  rw [abs_lt] at h; rw [discHPrime_apply, discPHP_eq_piecewise hn W hV]
  simp only [abs_lt]; split_ifs <;> first | omega | simp
theorem discHPrime_apply_right_boundary {n_ell : ℕ} (hn : 1 ≤ n_ell) (W : ℝ) {V : ℤ → ℝ}
    (hV : ∀ n : ℤ, (n_ell : ℤ) ≤ |n| → V n = 0) (ψ : ℤ → ℂ) :
    discHPrime n_ell W V ψ n_ell = -(W : ℂ) * (ψ (n_ell - 1) - ψ n_ell) := by
  rw [discHPrime_apply, discPHP_eq_piecewise hn W hV]; simp only [abs_lt]
  split_ifs <;> first | tauto | omega | ring
theorem discHPrime_apply_left_boundary {n_ell : ℕ} (hn : 1 ≤ n_ell) (W : ℝ) {V : ℤ → ℝ}
    (hV : ∀ n : ℤ, (n_ell : ℤ) ≤ |n| → V n = 0) (ψ : ℤ → ℂ) :
    discHPrime n_ell W V ψ (-n_ell) = -(W : ℂ) * (ψ (-n_ell + 1) - ψ (-n_ell)) := by
  rw [discHPrime_apply, discPHP_eq_piecewise hn W hV]; simp only [abs_lt]
  split_ifs <;> first | tauto | omega | ring
theorem discHPrime_apply_outside {n_ell : ℕ} (hn : 1 ≤ n_ell) (W : ℝ) {V : ℤ → ℝ}
    (hV : ∀ n : ℤ, (n_ell : ℤ) ≤ |n| → V n = 0) (ψ : ℤ → ℂ) {n : ℤ} (h : (n_ell : ℤ) < |n|) :
    discHPrime n_ell W V ψ n = 0 := by
  rw [discHPrime_apply, discPHP_eq_piecewise hn W hV]; simp only [abs_lt, lt_abs] at *
  split_ifs <;> first | omega | simp
theorem discHeff_eq_discHPrime_add_loss (n_ell : ℕ) (W : ℝ) (V : ℤ → ℝ) (lam : ℂ)
    (ψ : ℤ → ℂ) (n : ℤ) : discHeff n_ell W V lam ψ n = discHPrime n_ell W V ψ n +
      (if n = (n_ell : ℤ) ∨ n = -(n_ell : ℤ) then (W : ℂ) * (1 - lam) * ψ n else 0) := by
  rw [discHeff_apply, discHPrime_apply]; split_ifs <;> ring
theorem discHeff_sub_energy_eq_pencil (n_ell : ℕ) (W : ℝ) (V : ℤ → ℝ) {lam E : ℂ}
    (hE : E = -(W : ℂ) * (lam + lam⁻¹) + 2 * (W : ℂ)) (ψ : ℤ → ℂ) (n : ℤ) :
    discHeff n_ell W V lam ψ n - E * ψ n = discHPrime n_ell W V ψ n +
      (if n = (n_ell : ℤ) ∨ n = -(n_ell : ℤ) then (W : ℂ) * (1 - lam) * ψ n else 0) -
      (W : ℂ) * (2 - lam - lam⁻¹) * ψ n := by
  rw [discHeff_eq_discHPrime_add_loss, hE]; ring

private def leadIdx (n_ell : ℕ) : ℕ ⊕ ℕ → ℤ
  | .inl k => -(n_ell : ℤ) - 1 - (k : ℤ) | .inr k => (n_ell : ℤ) + 1 + (k : ℤ)
private lemma leadIdx_inj (n_ell : ℕ) : Function.Injective (leadIdx n_ell) := by
  rintro (j | j) (k | k) h <;> simp only [leadIdx] at h <;>
    first | exact congrArg Sum.inl (by omega) | exact congrArg Sum.inr (by omega) | omega
private lemma lp_prod_norm_sq_eq_tsum {α β : Type*}
    (q : WithLp 2 (lp (fun _ : α ↦ ℂ) 2 × lp (fun _ : β ↦ ℂ) 2)) :
    ‖q‖ ^ 2 = ∑' x : α ⊕ β, ‖Sum.elim q.fst q.snd x‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, lp_norm_sq_eq_tsum q.fst, lp_norm_sq_eq_tsum q.snd]
  exact (Summable.tsum_sum (f := fun x : α ⊕ β ↦ ‖Sum.elim q.fst q.snd x‖ ^ 2)
    (lp_summable_sq q.fst) (lp_summable_sq q.snd)).symm

/-- Continuous linear extraction of the left and right leads from `TotalLattice` to `EnvSpace`. -/
def discEnvExtract (n_ell : ℕ) : TotalLattice →L[ℂ] EnvSpace :=
  let toFun : TotalLattice → EnvSpace := fun f ↦ WithLp.toLp 2
    (⟨fun k ↦ f (leadIdx n_ell (.inl k)), (memℓp_gen_iff (by norm_num)).mpr ((f.2.summable
        (by norm_num)).comp_injective ((leadIdx_inj n_ell).comp Sum.inl_injective))⟩,
     ⟨fun k ↦ f (leadIdx n_ell (.inr k)), (memℓp_gen_iff (by norm_num)).mpr ((f.2.summable
        (by norm_num)).comp_injective ((leadIdx_inj n_ell).comp Sum.inr_injective))⟩)
  LinearMap.mkContinuous
    { toFun := toFun
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 <| Prod.ext (by ext; rfl) (by ext; rfl)
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 <| Prod.ext (by ext; rfl) (by ext; rfl) }
    1 fun f ↦ by
      have hn : ‖toFun f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [lp_prod_norm_sq_eq_tsum (toFun f), lp_norm_sq_eq_tsum f]
        exact Summable.tsum_le_tsum_of_inj (leadIdx n_ell) (leadIdx_inj n_ell)
          (fun _ _ ↦ sq_nonneg _) (fun x ↦ by cases x <;> rfl)
          (Summable.sum _ (lp_summable_sq (toFun f).fst) (lp_summable_sq (toFun f).snd))
          (lp_summable_sq f)
      change ‖toFun f‖ ≤ 1 * ‖f‖; rw [one_mul, ← Real.sqrt_sq (norm_nonneg (toFun f)),
        ← Real.sqrt_sq (norm_nonneg f)]; exact Real.sqrt_le_sqrt hn
@[simp, grind =] theorem discEnvExtract_apply_fst (n_ell : ℕ) (f : TotalLattice) (k : ℕ) :
    (discEnvExtract n_ell f).fst k = f (-(n_ell : ℤ) - 1 - (k : ℤ)) := by rfl
@[simp, grind =] theorem discEnvExtract_apply_snd (n_ell : ℕ) (f : TotalLattice) (k : ℕ) :
    (discEnvExtract n_ell f).snd k = f ((n_ell : ℤ) + 1 + (k : ℤ)) := by rfl

private def envEmbedFun (n_ell : ℕ) (q : EnvSpace) (n : ℤ) : ℂ :=
  if n ≤ -(n_ell : ℤ) - 1 then q.fst (-(n_ell : ℤ) - 1 - n).toNat
  else if (n_ell : ℤ) + 1 ≤ n then q.snd (n - (n_ell : ℤ) - 1).toNat else 0
private lemma envEmbedFun_lead (n_ell : ℕ) (q : EnvSpace) (x : ℕ ⊕ ℕ) :
    envEmbedFun n_ell q (leadIdx n_ell x) = Sum.elim q.fst q.snd x := by
  rcases x with k | k <;> dsimp [envEmbedFun, leadIdx] <;> split_ifs <;> try omega
  · rw [show -(n_ell : ℤ) - 1 - (-(n_ell : ℤ) - 1 - (k : ℤ)) = (k : ℤ) by ring, Int.toNat_natCast]
  · rw [show (n_ell : ℤ) + 1 + (k : ℤ) - (n_ell : ℤ) - 1 = (k : ℤ) by ring, Int.toNat_natCast]
private lemma envEmbedFun_out (n_ell : ℕ) (q : EnvSpace) (n : ℤ)
    (hn : n ∉ Set.range (leadIdx n_ell)) : envEmbedFun n_ell q n = 0 := by
  dsimp [envEmbedFun]; split_ifs
  · exact absurd ⟨Sum.inl (-(n_ell : ℤ) - 1 - n).toNat, by dsimp [leadIdx]; omega⟩ hn
  · exact absurd ⟨Sum.inr (n - (n_ell : ℤ) - 1).toNat, by dsimp [leadIdx]; omega⟩ hn
  · rfl
private lemma memℓp_envEmbed (n_ell : ℕ) (q : EnvSpace) : Memℓp (envEmbedFun n_ell q) 2 := by
  rw [memℓp_gen_iff (by norm_num), ← (Function.Injective.summable_iff (leadIdx_inj n_ell)
    fun n hn ↦ by rw [envEmbedFun_out n_ell q n hn]; simp)]
  exact (Summable.sum (Sum.elim (fun k ↦ ‖q.fst k‖ ^ (2 : ℝ)) (fun k ↦ ‖q.snd k‖ ^ (2 : ℝ)))
    (q.fst.2.summable (by norm_num)) (q.snd.2.summable (by norm_num))).congr fun x ↦ by
    rcases x with k | k <;> simp [envEmbedFun_lead]

/-- Continuous linear embedding of `EnvSpace` onto lead sites `|n| > n_ℓ` in `TotalLattice`. -/
def discEnvEmbed (n_ell : ℕ) : EnvSpace →L[ℂ] TotalLattice :=
  LinearMap.mkContinuous
    { toFun := fun q ↦ ⟨envEmbedFun n_ell q, memℓp_envEmbed n_ell q⟩
      map_add' := fun _ _ ↦ by
        ext n; simp only [envEmbedFun, lp.coeFn_add, Pi.add_apply, WithLp.add_fst, WithLp.add_snd]
        split_ifs <;> simp
      map_smul' := fun _ _ ↦ by
        ext n; simp only [envEmbedFun, RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply,
          WithLp.smul_fst, WithLp.smul_snd]; split_ifs <;> simp }
    1 fun q ↦ by
      let rhs : TotalLattice := ⟨envEmbedFun n_ell q, memℓp_envEmbed n_ell q⟩
      have hn : ‖rhs‖ ^ 2 = ‖q‖ ^ 2 := by
        rw [lp_prod_norm_sq_eq_tsum q, lp_norm_sq_eq_tsum rhs,
          ← (leadIdx_inj n_ell).tsum_eq (f := fun n ↦ ‖rhs n‖ ^ 2) fun n hn' ↦ by
            rw [Function.mem_support, ne_eq, sq_eq_zero_iff, norm_eq_zero] at hn'
            by_contra hnr; exact hn' (envEmbedFun_out n_ell q n hnr)]
        exact (tsum_congr fun x ↦ by rcases x with k | k <;> simp [rhs, envEmbedFun_lead]).symm
      change ‖rhs‖ ≤ 1 * ‖q‖
      rw [one_mul, ← Real.sqrt_sq (norm_nonneg rhs), ← Real.sqrt_sq (norm_nonneg q), hn]
@[simp, grind =] theorem discEnvEmbed_apply_neg (n_ell k : ℕ) (q : EnvSpace) :
    discEnvEmbed n_ell q (-(n_ell : ℤ) - 1 - (k : ℤ)) = q.fst k := envEmbedFun_lead n_ell q (.inl k)
@[simp, grind =] theorem discEnvEmbed_apply_pos (n_ell k : ℕ) (q : EnvSpace) :
    discEnvEmbed n_ell q ((n_ell : ℤ) + 1 + (k : ℤ)) = q.snd k := envEmbedFun_lead n_ell q (.inr k)
@[simp, grind =] theorem discEnvEmbed_apply_interior (n_ell : ℕ) (q : EnvSpace) {n : ℤ}
    (hn : |n| ≤ (n_ell : ℤ)) : discEnvEmbed n_ell q n = 0 := by
  rw [abs_le] at hn; dsimp [discEnvEmbed, envEmbedFun]; split_ifs <;> first | omega | rfl
theorem discEnvExtract_comp_discEnvEmbed (n_ell : ℕ) :
    discEnvExtract n_ell ∘L discEnvEmbed n_ell = ContinuousLinearMap.id ℂ EnvSpace := by
  ext q : 1; exact WithLp.ofLp_injective 2 <| Prod.ext (by ext k; simp) (by ext k; simp)

/-- Bounded environment projector `Q` on `TotalLattice`. -/
def discProjQOp (n_ell : ℕ) : TotalLattice →L[ℂ] TotalLattice :=
  discEnvEmbed n_ell ∘L discEnvExtract n_ell
theorem discProjQOp_def (n_ell : ℕ) :
    discProjQOp n_ell = discEnvEmbed n_ell ∘L discEnvExtract n_ell := by rfl
/-- Bounded system projector `P = I - Q` on `TotalLattice`. -/
def discProjPOp (n_ell : ℕ) : TotalLattice →L[ℂ] TotalLattice :=
  ContinuousLinearMap.id ℂ TotalLattice - discProjQOp n_ell
theorem discProjPOp_def (n_ell : ℕ) :
    discProjPOp n_ell = ContinuousLinearMap.id ℂ TotalLattice - discProjQOp n_ell := by rfl
@[simp, grind =] theorem discProjQOp_apply (n_ell : ℕ) (f : TotalLattice) (n : ℤ) :
    discProjQOp n_ell f n = discProjQ n_ell f n := by
  rw [discProjQOp_def, ContinuousLinearMap.comp_apply, discProjQ_apply]; split_ifs with hq
  · rw [lt_abs] at hq; rcases hq with hn | hn
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (n_ell : ℤ) + 1 + k := ⟨(n - (n_ell : ℤ) - 1).toNat, by omega⟩
      rw [discEnvEmbed_apply_pos, discEnvExtract_apply_snd]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(n_ell : ℤ) - 1 - k :=
        ⟨(-(n_ell : ℤ) - 1 - n).toNat, by omega⟩
      rw [discEnvEmbed_apply_neg, discEnvExtract_apply_fst]
  · exact discEnvEmbed_apply_interior n_ell _ (not_lt.mp hq)
@[simp, grind =] theorem discProjPOp_apply (n_ell : ℕ) (f : TotalLattice) (n : ℤ) :
    discProjPOp n_ell f n = discProjP n_ell f n := by
  rw [discProjPOp_def, sub_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub, Pi.sub_apply,
    discProjQOp_apply, ← discProjP_add_discProjQ n_ell f n]; ring

/-- Bounded environment Hamiltonian `Q H_a Q` on `TotalLattice` (when `V = 0` on `|n| > n_ℓ`). -/
def discQHQOp (n_ell : ℕ) (W : ℝ) : TotalLattice →L[ℂ] TotalLattice :=
  discEnvEmbed n_ell ∘L ContinuousLinearMap.blockOp
    (semiInfLeadOp W + (2 * (W : ℂ)) • ContinuousLinearMap.id ℂ LeadSeq) 0 0
    (semiInfLeadOp W + (2 * (W : ℂ)) • ContinuousLinearMap.id ℂ LeadSeq) ∘L discEnvExtract n_ell
theorem discQHQOp_def (n_ell : ℕ) (W : ℝ) : discQHQOp n_ell W =
    discEnvEmbed n_ell ∘L ContinuousLinearMap.blockOp
      (semiInfLeadOp W + (2 * (W : ℂ)) • ContinuousLinearMap.id ℂ LeadSeq) 0 0
      (semiInfLeadOp W + (2 * (W : ℂ)) • ContinuousLinearMap.id ℂ LeadSeq) ∘L
      discEnvExtract n_ell := by rfl
/-- Bounded coupling operator `Q H_a P` on `TotalLattice` (`L2045` repaired). -/
def discQHPOp (n_ell : ℕ) (W : ℝ) : TotalLattice →L[ℂ] TotalLattice :=
  (-(W : ℂ)) • (lp.singleContinuousLinearMap ℂ (fun _ : ℤ ↦ ℂ) 2 ((n_ell : ℤ) + 1) ∘L
      lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 (n_ell : ℤ) +
    lp.singleContinuousLinearMap ℂ (fun _ : ℤ ↦ ℂ) 2 (-(n_ell : ℤ) - 1) ∘L
      lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 (-(n_ell : ℤ)))
/-- Bounded coupling operator `P H_a Q` on `TotalLattice` (`L2046` repaired). -/
def discPHQOp (n_ell : ℕ) (W : ℝ) : TotalLattice →L[ℂ] TotalLattice :=
  (-(W : ℂ)) • (lp.singleContinuousLinearMap ℂ (fun _ : ℤ ↦ ℂ) 2 (n_ell : ℤ) ∘L
      lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 ((n_ell : ℤ) + 1) +
    lp.singleContinuousLinearMap ℂ (fun _ : ℤ ↦ ℂ) 2 (-(n_ell : ℤ)) ∘L
      lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 (-(n_ell : ℤ) - 1))
private lemma lp_evalCLM_apply (i : ℤ) (f : TotalLattice) :
    lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 i f = f i := rfl
@[simp, grind =] theorem discQHPOp_apply (n_ell : ℕ) (W : ℝ) (f : TotalLattice) (n : ℤ) :
    discQHPOp n_ell W f n = -(W : ℂ) * ((if n = (n_ell : ℤ) + 1 then f n_ell else 0) +
      (if n = -(n_ell : ℤ) - 1 then f (-n_ell) else 0)) := by
  dsimp [discQHPOp]; simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, lp_evalCLM_apply,
    lp.singleContinuousLinearMap_apply, lp.single_apply, Pi.single_apply]
@[simp, grind =] theorem discPHQOp_apply (n_ell : ℕ) (W : ℝ) (f : TotalLattice) (n : ℤ) :
    discPHQOp n_ell W f n = -(W : ℂ) * ((if n = (n_ell : ℤ) then f (n_ell + 1) else 0) +
      (if n = -(n_ell : ℤ) then f (-n_ell - 1) else 0)) := by
  dsimp [discPHQOp]; simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, lp_evalCLM_apply,
    lp.singleContinuousLinearMap_apply, lp.single_apply, Pi.single_apply]
theorem discQHPOp_apply_eq_discQHP {n_ell : ℕ} (hn : 1 ≤ n_ell) (W : ℝ) (V : ℤ → ℝ)
    (f : TotalLattice) (n : ℤ) : discQHPOp n_ell W f n = discQHP n_ell W V f n := by
  rw [discQHPOp_apply, discQHP_eq_boundary hn]; split_ifs <;> first | omega | simp
theorem discPHQOp_apply_eq_discPHQ {n_ell : ℕ} (hn : 1 ≤ n_ell) (W : ℝ) (V : ℤ → ℝ)
    (f : TotalLattice) (n : ℤ) : discPHQOp n_ell W f n = discPHQ n_ell W V f n := by
  rw [discPHQOp_apply, discPHQ_eq_boundary hn]; split_ifs <;> first | omega | simp

private lemma semiInfLeadOp_add_two_apply (W : ℝ) (u : LeadSeq) (k : ℕ) :
    ((semiInfLeadOp W + (2 * (W : ℂ)) • ContinuousLinearMap.id ℂ LeadSeq) u) k =
      -(W : ℂ) * ((if k = 0 then 0 else u (k - 1)) + u (k + 1) - 2 * u k) := by
  rw [add_apply, smul_apply, ContinuousLinearMap.id_apply, lp.coeFn_add, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  cases k with | zero => rw [semiInfLeadOp_apply_zero]; simp; ring
               | succ j => rw [semiInfLeadOp_apply_succ]; simp; ring

theorem discQHQOp_apply_eq_discQHQ (n_ell : ℕ) (W : ℝ) {V : ℤ → ℝ}
    (hV : ∀ n : ℤ, (n_ell : ℤ) < |n| → V n = 0) (f : TotalLattice) (n : ℤ) :
    discQHQOp n_ell W f n = discQHQ n_ell W V f n := by
  rw [discQHQOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.blockOp_apply, discQHQ_apply, discProjQ_apply]
  split_ifs with hq
  · have hVn : V n = 0 := hV n hq; rw [lt_abs] at hq
    have hQ : ∀ m : ℤ, (n_ell : ℤ) < |m| → discProjQ n_ell f m = f m :=
      fun m hm ↦ by simp [discProjQ_apply, hm]
    have hQ0 : ∀ m : ℤ, |m| ≤ (n_ell : ℤ) → discProjQ n_ell f m = 0 :=
      fun m hm ↦ by simp [discProjQ_apply, hm.not_gt]
    rcases hq with hn | hn
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (n_ell : ℤ) + 1 + k := ⟨(n - (n_ell : ℤ) - 1).toNat, by omega⟩
      rw [discEnvEmbed_apply_pos, WithLp.toLp_snd, lp.coeFn_add, Pi.add_apply, zero_apply,
        lp.coeFn_zero, Pi.zero_apply, zero_add, semiInfLeadOp_add_two_apply, discHamOp_apply,
        hVn, Complex.ofReal_zero, zero_mul, add_zero]
      have h1 : discProjQ n_ell f ((n_ell : ℤ) + 1 + k - 1) =
          if k = 0 then 0 else f ((n_ell : ℤ) + 1 + ↑(k - 1)) := by
        split_ifs with hk; · subst hk; exact hQ0 _ (by rw [abs_le]; omega)
        rw [hQ _ (by rw [lt_abs]; left; omega)]; exact congrArg (fun m : ℤ ↦ f m)
          (by rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk), Nat.cast_one]; ring)
      have h2 : discProjQ n_ell f ((n_ell : ℤ) + 1 + k + 1) = f ((n_ell : ℤ) + 1 + ↑(k + 1)) := by
        rw [hQ _ (by rw [lt_abs]; left; omega)]; exact congrArg (fun m : ℤ ↦ f m)
          (by push_cast; ring)
      rw [h1, h2, hQ _ (by rw [lt_abs]; left; omega)]; simp only [discEnvExtract_apply_snd]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(n_ell : ℤ) - 1 - k :=
        ⟨(-(n_ell : ℤ) - 1 - n).toNat, by omega⟩
      rw [discEnvEmbed_apply_neg, WithLp.toLp_fst, lp.coeFn_add, Pi.add_apply, zero_apply,
        lp.coeFn_zero, Pi.zero_apply, add_zero, semiInfLeadOp_add_two_apply, discHamOp_apply,
        hVn, Complex.ofReal_zero, zero_mul, add_zero]
      have h1 : discProjQ n_ell f (-(n_ell : ℤ) - 1 - k - 1) =
          f (-(n_ell : ℤ) - 1 - ↑(k + 1)) := by
        rw [hQ _ (by rw [lt_abs]; right; omega)]
        exact congrArg (fun m : ℤ ↦ f m) (by push_cast; ring)
      have h2 : discProjQ n_ell f (-(n_ell : ℤ) - 1 - k + 1) =
          if k = 0 then 0 else f (-(n_ell : ℤ) - 1 - ↑(k - 1)) := by
        split_ifs with hk; · subst hk; exact hQ0 _ (by rw [abs_le]; omega)
        rw [hQ _ (by rw [lt_abs]; right; omega)]; exact congrArg (fun m : ℤ ↦ f m)
          (by rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk), Nat.cast_one]; ring)
      rw [h1, h2, hQ _ (by rw [lt_abs]; right; omega)]; simp only [discEnvExtract_apply_fst]; ring
  · exact discEnvEmbed_apply_interior n_ell _ (not_lt.mp hq)

/-- Retarded environmental Green's operator `(E - Q H_a Q)⁻¹` on `TotalLattice` (`L2057`). -/
def discQHQGreenOp (n_ell : ℕ) (W : ℝ) (hW : 0 < W) (lam : ℂ) : TotalLattice →L[ℂ] TotalLattice :=
  discEnvEmbed n_ell ∘L tbQHQGreenOp ⟨W, W, 0, 1, hW, hW, zero_lt_one⟩ lam ∘L discEnvExtract n_ell
theorem discQHQGreenOp_def (n_ell : ℕ) (W : ℝ) (hW : 0 < W) (lam : ℂ) :
    discQHQGreenOp n_ell W hW lam = discEnvEmbed n_ell ∘L
      tbQHQGreenOp ⟨W, W, 0, 1, hW, hW, zero_lt_one⟩ lam ∘L discEnvExtract n_ell := by rfl

private lemma discEnv_block_comp (n_ell : ℕ) (A B : EnvSpace →L[ℂ] EnvSpace) :
    (discEnvEmbed n_ell ∘L A ∘L discEnvExtract n_ell) ∘L
        (discEnvEmbed n_ell ∘L B ∘L discEnvExtract n_ell) =
      discEnvEmbed n_ell ∘L (A ∘L B) ∘L discEnvExtract n_ell := by
  ext f n; simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.comp_apply (discEnvExtract n_ell),
    discEnvExtract_comp_discEnvEmbed, ContinuousLinearMap.id_apply]
private lemma discEnv_energy_sub_QHQ (n_ell : ℕ) (W : ℝ) (hW : 0 < W) (lam E : ℂ)
    (hE : E = -(W : ℂ) * (lam + lam⁻¹) + 2 * (W : ℂ)) :
    let tb : TightBindingImpurity := ⟨W, W, 0, 1, hW, hW, zero_lt_one⟩
    E • discProjQOp n_ell - discQHQOp n_ell W = discEnvEmbed n_ell ∘L
      (tb.energyOfLambda lam • ContinuousLinearMap.id ℂ EnvSpace - tbQHQ tb) ∘L
      discEnvExtract n_ell := by
  intro tb
  have hETB : E - 2 * (W : ℂ) = tb.energyOfLambda lam := by
    rw [TightBindingImpurity.energyOfLambda_apply, hE]; ring
  have hlead : E • ContinuousLinearMap.id ℂ LeadSeq -
      (semiInfLeadOp W + (2 * (W : ℂ)) • ContinuousLinearMap.id ℂ LeadSeq) =
      tb.energyOfLambda lam • ContinuousLinearMap.id ℂ LeadSeq - semiInfLeadOp tb.W := by
    rw [← hETB, sub_smul]; abel
  rw [discProjQOp_def, ← ContinuousLinearMap.id_comp (discEnvExtract n_ell),
    ← ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.smul_comp, discQHQOp_def,
    ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp, tbQHQ_def,
    ← ContinuousLinearMap.blockOp_id, ← ContinuousLinearMap.blockOp_smul,
    ← ContinuousLinearMap.blockOp_smul, ← ContinuousLinearMap.blockOp_sub,
    ← ContinuousLinearMap.blockOp_sub]
  simp only [smul_zero, sub_zero, hlead, ContinuousLinearMap.blockOp_id,
    ContinuousLinearMap.id_comp]

/-- Right inverse identity `(E Q - Q H_a Q) (E - Q H_a Q)⁻¹ = Q` on `TotalLattice` (`L2057`). -/
theorem energy_sub_discQHQOp_comp_discQHQGreenOp (n_ell : ℕ) (W : ℝ) (hW : 0 < W) {lam E : ℂ}
    (hnorm : ‖lam‖ < 1) (hne : lam ≠ 0) (hE : E = -(W : ℂ) * (lam + lam⁻¹) + 2 * (W : ℂ)) :
    (E • discProjQOp n_ell - discQHQOp n_ell W) ∘L discQHQGreenOp n_ell W hW lam =
      discProjQOp n_ell := by
  let tb : TightBindingImpurity := ⟨W, W, 0, 1, hW, hW, zero_lt_one⟩
  rw [discEnv_energy_sub_QHQ n_ell W hW lam E hE, discQHQGreenOp_def, discEnv_block_comp,
    energy_sub_tbQHQ_comp_tbQHQGreenOp tb hnorm hne, ContinuousLinearMap.id_comp, ← discProjQOp_def]
/-- Left inverse identity `(E - Q H_a Q)⁻¹ (E Q - Q H_a Q) = Q` on `TotalLattice` (`L2057`). -/
theorem discQHQGreenOp_comp_energy_sub_discQHQOp (n_ell : ℕ) (W : ℝ) (hW : 0 < W) {lam E : ℂ}
    (hnorm : ‖lam‖ < 1) (hne : lam ≠ 0) (hE : E = -(W : ℂ) * (lam + lam⁻¹) + 2 * (W : ℂ)) :
    discQHQGreenOp n_ell W hW lam ∘L (E • discProjQOp n_ell - discQHQOp n_ell W) =
      discProjQOp n_ell := by
  let tb : TightBindingImpurity := ⟨W, W, 0, 1, hW, hW, zero_lt_one⟩
  rw [discEnv_energy_sub_QHQ n_ell W hW lam E hE, discQHQGreenOp_def, discEnv_block_comp,
    tbQHQGreenOp_comp_energy_sub_tbQHQ tb hnorm hne, ContinuousLinearMap.id_comp, ← discProjQOp_def]

/-- Self-energy `P H_a Q (E - Q H_a Q)⁻¹ Q H_a P = -W a λ (|n_ℓ⟩⟨n_ℓ| + |-n_ℓ⟩⟨-n_ℓ|)` (`L2057`). -/
theorem discPHQOp_comp_discQHQGreenOp_comp_discQHPOp {n_ell : ℕ} (hn : 1 ≤ n_ell)
    (W : ℝ) (hW : 0 < W) {lam : ℂ} (hnorm : ‖lam‖ < 1) (f : TotalLattice) (n : ℤ) :
    ((discPHQOp n_ell W ∘L discQHQGreenOp n_ell W hW lam ∘L discQHPOp n_ell W) f) n =
      if n = (n_ell : ℤ) ∨ n = -(n_ell : ℤ) then -(W : ℂ) * lam * f n else 0 := by
  let tb : TightBindingImpurity := ⟨W, W, 0, 1, hW, hW, zero_lt_one⟩
  have hWc : (W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hW.ne'
  have hExt : discEnvExtract n_ell (discQHPOp n_ell W f) =
      WithLp.toLp 2 (lp.single 2 0 (-(W : ℂ) * f (-n_ell)),
        lp.single 2 0 (-(W : ℂ) * f n_ell)) := by
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · ext k; change (discEnvExtract n_ell (discQHPOp n_ell W f)).fst k = _
      cases k <;> simp only [discEnvExtract_apply_fst, discQHPOp_apply, lp.single_apply,
        Pi.single_apply] <;> split_ifs <;> first | contradiction | omega | ring
    · ext k; change (discEnvExtract n_ell (discQHPOp n_ell W f)).snd k = _
      cases k <;> simp only [discEnvExtract_apply_snd, discQHPOp_apply, lp.single_apply,
        Pi.single_apply] <;> split_ifs <;> first | contradiction | omega | ring
  have hsingle : ∀ c : ℂ, (leadGreenOp tb lam (lp.single 2 0 c)) 0 = -(c * (lam / (W : ℂ))) :=
    fun c ↦ by
      rw [show (lp.single 2 0 c : LeadSeq) = c • (lp.single 2 0 (1 : ℂ) : LeadSeq) by
        rw [← lp.single_smul, smul_eq_mul, mul_one], map_smul, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, leadGreenOp_single_zero_apply tb hnorm 0]
      change c * -(lam ^ (0 + 1) / (tb.W : ℂ)) = _; rw [zero_add, pow_one]; ring
  set q := WithLp.toLp 2 (leadGreenOp tb lam (lp.single 2 0 (-(W : ℂ) * f (-n_ell))),
    leadGreenOp tb lam (lp.single 2 0 (-(W : ℂ) * f n_ell)))
  have hpos : discEnvEmbed n_ell q ((n_ell : ℤ) + 1) = lam * f n_ell := by
    have h1 := discEnvEmbed_apply_pos n_ell 0 q
    simp only [Nat.cast_zero, add_zero, q, WithLp.toLp_snd] at h1; rw [h1,
      hsingle]; field_simp [hWc]
  have hneg : discEnvEmbed n_ell q (-(n_ell : ℤ) - 1) = lam * f (-n_ell) := by
    have h1 := discEnvEmbed_apply_neg n_ell 0 q
    simp only [Nat.cast_zero, sub_zero, q, WithLp.toLp_fst] at h1; rw [h1,
      hsingle]; field_simp [hWc]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, discPHQOp_apply,
    discQHQGreenOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hExt,
    tbQHQGreenOp_apply]
  change -(W : ℂ) * ((if n = (n_ell : ℤ) then discEnvEmbed n_ell q (n_ell + 1) else 0) +
    (if n = -(n_ell : ℤ) then discEnvEmbed n_ell q (-n_ell - 1) else 0)) = _
  rw [hpos, hneg]
  by_cases h1 : n = (n_ell : ℤ); · subst h1; simp [show (n_ell : ℤ) ≠ -(n_ell : ℤ) by omega]; ring
  by_cases h2 : n = -(n_ell : ℤ); · subst h2; simp [h1]; ring
  simp [h1, h2]
/-- Adding `P H_a P` and the self-energy `P H_a Q (E - Q H_a Q)⁻¹ Q H_a P` yields `discHeff`. -/
theorem discHeff_eq_feshbach_schur {n_ell : ℕ} (hn : 1 ≤ n_ell) (W : ℝ) (hW : 0 < W)
    (V : ℤ → ℝ) {lam : ℂ} (hnorm : ‖lam‖ < 1) (f : TotalLattice) (n : ℤ) :
    discPHP n_ell W V f n +
        ((discPHQOp n_ell W ∘L discQHQGreenOp n_ell W hW lam ∘L discQHPOp n_ell W) f) n =
      discHeff n_ell W V lam f n := by
  rw [discPHQOp_comp_discQHQGreenOp_comp_discQHPOp hn W hW hnorm,
    discHeff_apply]; split_ifs <;> ring

private lemma discEnvExtract_discProjQOp (n_ell : ℕ) (f : TotalLattice) :
    discEnvExtract n_ell (discProjQOp n_ell f) = discEnvExtract n_ell f := by
  rw [discProjQOp_def, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_assoc,
    discEnvExtract_comp_discEnvEmbed, ContinuousLinearMap.id_comp]
private lemma discProjQOp_idem (n_ell : ℕ) (f : TotalLattice) :
    discProjQOp n_ell (discProjQOp n_ell f) = discProjQOp n_ell f := by
  rw [discProjQOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply (discEnvExtract n_ell), discEnvExtract_comp_discEnvEmbed,
    ContinuousLinearMap.id_apply]
private lemma discQHQOp_discProjQOp (n_ell : ℕ) (W : ℝ) (f : TotalLattice) :
    discQHQOp n_ell W (discProjQOp n_ell f) = discQHQOp n_ell W f := by
  simp only [discQHQOp_def, ContinuousLinearMap.comp_apply, discEnvExtract_discProjQOp]

/-- Equivalence between `H_a f = E f` on `TotalLattice` and `H_eff(λ) f = E f` (`eqG1520a`--`b`). -/
theorem discHamOp_eigen_iff_discHeff_of_norm_lt_one {n_ell : ℕ} (hn : 1 ≤ n_ell) (W : ℝ)
    (hW : 0 < W) {V : ℤ → ℝ} (hV : ∀ n : ℤ, (n_ell : ℤ) < |n| → V n = 0)
    {lam E : ℂ} (hnorm : ‖lam‖ < 1) (hne : lam ≠ 0)
    (hE : E = -(W : ℂ) * (lam + lam⁻¹) + 2 * (W : ℂ)) (f : TotalLattice) :
    (∀ n : ℤ, discHamOp W V f n = E * f n) ↔
      ((∀ n : ℤ, |n| ≤ (n_ell : ℤ) → discHeff n_ell W V lam f n = E * f n) ∧
        discProjQOp n_ell f = discQHQGreenOp n_ell W hW lam (discQHPOp n_ell W f)) := by
  have hQ_eq : ∀ n : ℤ, (n_ell : ℤ) < |n| →
      discHamOp W V f n = discQHPOp n_ell W f n + discQHQOp n_ell W f n := fun n hqn ↦ by
    rw [discHamOp_block_decomp n_ell, discQHPOp_apply_eq_discQHP hn W V f n,
      discQHQOp_apply_eq_discQHQ n_ell W hV f n]
    simp [discPHP_apply, discPHQ_apply, discProjP_apply, hqn.not_ge]
  have hQ0 : ∀ {n : ℤ}, |n| ≤ (n_ell : ℤ) →
      discQHP n_ell W V f n = 0 ∧ discQHQ n_ell W V f n = 0 :=
    fun hpn ↦ by simp [discQHP_apply, discQHQ_apply, hpn.not_gt]
  have hPHQ_eq : discProjQOp n_ell f = discQHQGreenOp n_ell W hW lam (discQHPOp n_ell W f) →
      ∀ n : ℤ, discPHQ n_ell W V f n =
        ((discPHQOp n_ell W ∘L discQHQGreenOp n_ell W hW lam ∘L discQHPOp n_ell W) f) n :=
    fun hQf n ↦ by
      rw [← discPHQOp_apply_eq_discPHQ hn W V, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ← hQf, discPHQOp_apply, discPHQOp_apply,
        discProjQOp_apply, discProjQOp_apply]
      simp only [discProjQ_apply, lt_abs, show (n_ell : ℤ) < (n_ell : ℤ) + 1 by omega,
        show (n_ell : ℤ) < -(-(n_ell : ℤ) - 1) by omega, true_or, or_true, ↓reduceIte]
  constructor
  · intro heig
    have hQop : (E • discProjQOp n_ell - discQHQOp n_ell W) f = discQHPOp n_ell W f := by
      ext n; by_cases hpn : |n| ≤ (n_ell : ℤ)
      · simp only [sub_apply, smul_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul,
          Pi.smul_apply, smul_eq_mul, discProjQOp_apply, discProjQ_apply, hpn.not_gt, ↓reduceIte,
          mul_zero]
        rw [discQHQOp_apply_eq_discQHQ n_ell W hV f n, discQHPOp_apply_eq_discQHP hn W V f n,
          (hQ0 hpn).2, (hQ0 hpn).1, sub_self]
      · have hqn : (n_ell : ℤ) < |n| := not_le.mp hpn
        simp only [sub_apply, smul_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul,
          Pi.smul_apply, smul_eq_mul, discProjQOp_apply, discProjQ_apply, hqn, ↓reduceIte]
        have h := heig n; rw [hQ_eq n hqn] at h; linear_combination -h
    have hQf : discProjQOp n_ell f = discQHQGreenOp n_ell W hW lam (discQHPOp n_ell W f) := by
      have hG := congrArg (discQHQGreenOp n_ell W hW lam) hQop
      rwa [← ContinuousLinearMap.comp_apply,
        discQHQGreenOp_comp_energy_sub_discQHQOp n_ell W hW hnorm hne hE] at hG
    refine ⟨fun n hpn ↦ ?_, hQf⟩
    have h := heig n; rw [discHamOp_block_decomp n_ell, hPHQ_eq hQf n] at h
    rw [← discHeff_eq_feshbach_schur hn W hW V hnorm f n]
    linear_combination h - (hQ0 hpn).1 - (hQ0 hpn).2
  · rintro ⟨hP, hQf⟩ n; by_cases hpn : |n| ≤ (n_ell : ℤ)
    · rw [discHamOp_block_decomp n_ell, (hQ0 hpn).1, (hQ0 hpn).2, add_zero, add_zero,
        hPHQ_eq hQf n, discHeff_eq_feshbach_schur hn W hW V hnorm f n]; exact hP n hpn
    · have hqn : (n_ell : ℤ) < |n| := not_le.mp hpn
      have hEq := congrArg (fun u : TotalLattice ↦
        ((E • discProjQOp n_ell - discQHQOp n_ell W) u) n) hQf
      conv_rhs at hEq => rw [← ContinuousLinearMap.comp_apply,
        energy_sub_discQHQOp_comp_discQHQGreenOp n_ell W hW hnorm hne hE]
      have hidem : (E • discProjQOp n_ell - discQHQOp n_ell W) (discProjQOp n_ell f) =
          (E • discProjQOp n_ell - discQHQOp n_ell W) f := by
        simp only [sub_apply, smul_apply, discProjQOp_idem, discQHQOp_discProjQOp]
      rw [hidem] at hEq
      simp only [sub_apply, smul_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, discProjQOp_apply, discProjQ_apply, hqn, ↓reduceIte] at hEq
      rw [hQ_eq n hqn]; linear_combination -hEq

/-! ### 3. Continuum Limits `a → 0` (`eqG1530a`--`c`, `eq1550`, `eqG157`) -/

/-- Bulk continuum limit of the discretized Schrödinger operator (`eq1550` line 1). -/
theorem discBulk_tendsto {ψ ψ' : ℝ → ℂ} {x : ℝ} {ψ'' : ℂ} (m hbar : ℝ) (V : ℝ → ℝ)
    (hm : m ≠ 0) (hf : ∀ᶠ y in 𝓝 x, HasDerivAt ψ (ψ' y) y) (hf' : HasDerivAt ψ' ψ'' x) :
    Tendsto (fun a : ℝ ↦ discHamOp (discHopping m hbar a) (fun k ↦ V (x + (k : ℝ) * a))
      (fun k ↦ ψ (x + (k : ℝ) * a)) 0)
      (𝓝[≠] 0) (𝓝 (-((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ψ'' + (V x : ℂ) * ψ x)) := by
  refine ((tbDiscretizedSchrodinger_tendsto m hbar hm hf hf').add_const
    ((V x : ℂ) * ψ x)).congr fun a ↦ ?_
  simp only [discHamOp_apply, discHopping_apply, zero_sub, zero_add, Int.cast_neg,
    Int.cast_one, Int.cast_zero, neg_mul, one_mul, zero_mul, add_zero, ← sub_eq_add_neg]

/-- Backward finite-difference limit `-W(a) a (ψ(x - a) - ψ(x)) → +(ħ²/(2m)) ψ'(x)` (`L2134`). -/
theorem fdBackwardDiff_tendsto {ψ : ℝ → ℂ} {x : ℝ} {ψ'_x : ℂ} (m hbar : ℝ) (hm : m ≠ 0)
    (hψ : HasDerivAt ψ ψ'_x x) :
    Tendsto (fun a : ℝ ↦ -((discHopping m hbar a * a : ℝ) : ℂ) * (ψ (x - a) - ψ x))
      (𝓝[≠] 0) (𝓝 (((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ψ'_x)) := by
  have hneg : Tendsto (fun a : ℝ ↦ -a) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (f := fun a : ℝ ↦ -a)
      (by simpa using (tendsto_neg (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ ha ↦ neg_ne_zero.mpr ha)
  refine (((hasDerivAt_iff_tendsto_slope_zero.mp hψ).comp hneg).const_mul
    ((hbar ^ 2 / (2 * m) : ℝ) : ℂ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : a ≠ 0)
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  simp only [Function.comp_apply, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_neg,
    discHopping_apply]; push_cast; rw [show x + -a = x - a by ring]; field_simp [haC, hmC]

/-- Forward finite-difference limit `-W(a) a (ψ(x + a) - ψ(x)) → -(ħ²/(2m)) ψ'(x)` (`L2135`). -/
theorem fdForwardDiff_tendsto {ψ : ℝ → ℂ} {x : ℝ} {ψ'_x : ℂ} (m hbar : ℝ) (hm : m ≠ 0)
    (hψ : HasDerivAt ψ ψ'_x x) :
    Tendsto (fun a : ℝ ↦ -((discHopping m hbar a * a : ℝ) : ℂ) * (ψ (x + a) - ψ x))
      (𝓝[≠] 0) (𝓝 (-((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ψ'_x)) := by
  refine ((hasDerivAt_iff_tendsto_slope_zero.mp hψ).const_mul
    (-((hbar ^ 2 / (2 * m) : ℝ) : ℂ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : a ≠ 0)
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  simp only [Complex.real_smul, Complex.ofReal_inv, discHopping_apply]; push_cast
  field_simp [haC, hmC]

/-- Combined continuum limit of the two boundary terms in `H'` (`eqG157`). -/
theorem discBoundaryBloch_tendsto {φ ψ ψ' : ℝ → ℂ} {ell : ℝ} (m hbar : ℝ) (hm : m ≠ 0)
    (hR : HasDerivAt ψ (ψ' ell) ell) (hL : HasDerivAt ψ (ψ' (-ell)) (-ell)) :
    Tendsto (fun a : ℝ ↦
        star (φ ell) * (-((discHopping m hbar a * a : ℝ) : ℂ) * (ψ (ell - a) - ψ ell)) +
          star (φ (-ell)) *
            (-((discHopping m hbar a * a : ℝ) : ℂ) * (ψ (-ell + a) - ψ (-ell))))
      (𝓝[≠] 0) (𝓝 (blochMatrixElem m hbar ell φ ψ')) := by
  rw [blochMatrixElem_apply]; convert ((fdBackwardDiff_tendsto m hbar hm hR).const_mul
    (star (φ ell))).add ((fdForwardDiff_tendsto m hbar hm hL).const_mul (star (φ (-ell))))
    using 2; ring

private lemma uniform_riemannSum_tendsto_aux {g : ℝ → ℂ} {ell : ℝ} (hell : 0 < ell)
    (hg : ContinuousOn g (Set.Icc (-ell) ell)) (ξ : ℕ → ℕ → ℝ)
    (hξ : ∀ N : ℕ, 0 < N → ∀ k < N,
      -ell + (k : ℝ) * (2 * ell / N) ≤ ξ N k ∧ ξ N k ≤ -ell + ((k : ℝ) + 1) * (2 * ell / N)) :
    Tendsto (fun N : ℕ ↦ ((2 * ell / (N : ℝ) : ℝ) : ℂ) * ∑ k ∈ Finset.range N, g (ξ N k))
      atTop (𝓝 (∫ x in (-ell)..ell, g x)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδ_b⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) (ε / (4 * ell)) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * ell / δ); refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N₀ 1) hN)
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let h : ℝ := 2 * ell / N; have hh_pos : 0 < h := div_pos (by linarith) hN_real
  have hh_lt : h < δ := (div_lt_iff₀ hN_real).mpr ((div_lt_iff₀ hδ).mp
    (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left N₀ 1) hN))) |>.trans_eq
      (mul_comm _ _))
  let pt : ℕ → ℝ := fun k ↦ -ell + (k : ℝ) * h
  have hpt_sub : ∀ k : ℕ, pt (k + 1) - pt k = h := fun k ↦ by simp [pt]; ring
  have hpt_Icc : ∀ k ≤ N, pt k ∈ Set.Icc (-ell) ell := fun k hk ↦
    ⟨by dsimp [pt]; linarith [mul_nonneg (Nat.cast_nonneg k) hh_pos.le],
     by dsimp [pt]; linarith [(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk)
       hh_pos.le).trans_eq (mul_div_cancel₀ _ hN_real.ne')]⟩
  have hint_sub : ∀ k < N, IntervalIntegrable g volume (pt k) (pt (k + 1)) := fun k hk ↦
    (hg.mono (Set.uIcc_subset_Icc (hpt_Icc k hk.le) (hpt_Icc (k + 1) hk))).intervalIntegrable
  have hsplit : (∫ x in (-ell)..ell, g x) =
      ∑ k ∈ Finset.range N, ∫ x in (pt k)..(pt (k + 1)), g x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hint_sub, show pt 0 = -ell by simp [pt],
      show pt N = ell by dsimp [pt, h]; rw [mul_div_cancel₀ _ hN_real.ne']; ring]
  have hterm : ((h : ℝ) : ℂ) * ∑ k ∈ Finset.range N, g (ξ N k) - ∫ x in (-ell)..ell, g x =
      ∑ k ∈ Finset.range N, ∫ x in (pt k)..(pt (k + 1)), (g (ξ N k) - g x) := by
    rw [hsplit, Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← show ∫ x in (pt k)..(pt (k + 1)), g (ξ N k) = ((h : ℝ) : ℂ) * g (ξ N k) by
        rw [intervalIntegral.integral_const, hpt_sub k, Complex.real_smul],
      intervalIntegral.integral_sub intervalIntegrable_const (hint_sub k (Finset.mem_range.mp hk))]
  have hnorm_sum : ‖((h : ℝ) : ℂ) * ∑ k ∈ Finset.range N, g (ξ N k) - ∫ x in (-ell)..ell, g x‖ ≤
      ∑ k ∈ Finset.range N, (ε / (4 * ell)) * h := by
    rw [hterm]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hk' := Finset.mem_range.mp hk; have hb := hξ N hN_pos k hk'
    have hptk1 : pt (k + 1) = -ell + ((k : ℝ) + 1) * h := by simp [pt]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := pt k) (b := pt (k + 1))
      (f := fun x ↦ g (ξ N k) - g x) (C := ε / (4 * ell)) fun x hx ↦ by
        have hx' := Set.Ioc_subset_Icc_self
          (by rwa [Set.uIoc_of_le (by rw [← sub_nonneg, hpt_sub k]; exact hh_pos.le)] at hx)
        rw [← Complex.dist_eq]; refine (hδ_b _ ⟨le_trans (hpt_Icc k hk'.le).1 hb.1,
          le_trans hb.2 (hptk1 ▸ (hpt_Icc (k + 1) hk').2)⟩ _
          ⟨le_trans (hpt_Icc k hk'.le).1 hx'.1, le_trans hx'.2 (hpt_Icc (k + 1) hk').2⟩ ?_).le
        rw [Real.dist_eq, abs_lt]; have hptk : pt k = -ell + (k : ℝ) * h := rfl
        rw [← hptk, ← hptk1] at hb; constructor <;> linarith [hb.1, hb.2, hx'.1, hx'.2, hpt_sub k]
    rwa [hpt_sub k, abs_of_pos hh_pos] at hnorm
  rw [Complex.dist_eq]; refine hnorm_sum.trans_lt ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    mul_comm (N : ℝ) (ε / (4 * ell)), mul_assoc, mul_comm (N : ℝ) h,
    show h * (N : ℝ) = 2 * ell by dsimp [h]; exact div_mul_cancel₀ _ hN_real.ne',
    show ε / (4 * ell) * (2 * ell) = ε / 2 by field_simp [hell.ne']; norm_num]; linarith

/-- Repaired `L2121`: uniform midpoint Riemann sums on `[-ℓ, ℓ]` converge to `∫_{-ℓ}^ℓ g`. -/
theorem riemannSum_discHam_tendsto {g : ℝ → ℂ} {ell : ℝ} (hell : 0 < ell)
    (hg : ContinuousOn g (Set.Icc (-ell) ell)) :
    Tendsto (fun N : ℕ ↦ ((2 * ell / (N : ℝ) : ℝ) : ℂ) *
        ∑ k ∈ Finset.range N, g (-ell + ((k : ℝ) + 1 / 2) * (2 * ell / (N : ℝ))))
      atTop (𝓝 (∫ x in (-ell)..ell, g x)) :=
  uniform_riemannSum_tendsto_aux hell hg _ fun N _ k _ ↦ by
    have hh : 0 ≤ 2 * ell / (N : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg N)
    constructor <;> nlinarith

/-- Repaired `L2121` in lattice coordinates: `a`-scaled sum over `[-n_ℓ + 1, n_ℓ - 1]` converges. -/
theorem riemannSum_lattice_tendsto {g : ℝ → ℂ} {ell : ℝ} (hell : 0 < ell)
    (hg : ContinuousOn g (Set.Icc (-ell) ell)) :
    Tendsto (fun n_ell : ℕ ↦ ((ell / (n_ell : ℝ) : ℝ) : ℂ) *
        ∑ n ∈ Finset.Icc (-(n_ell : ℤ) + 1) ((n_ell : ℤ) - 1), g ((n : ℝ) * (ell / (n_ell : ℝ))))
      atTop (𝓝 (∫ x in (-ell)..ell, g x)) := by
  have hright := (uniform_riemannSum_tendsto_aux hell hg
    (fun N k ↦ -ell + ((k : ℝ) + 1) * (2 * ell / N)) fun N _ k _ ↦ by
      have hh : 0 ≤ 2 * ell / (N : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg N)
      constructor <;> nlinarith).comp
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hn ↦ by omega⟩ :
      Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop)
  have htail : Tendsto (fun n_ell : ℕ ↦ ((ell / (n_ell : ℝ) : ℝ) : ℂ) * g ell) atTop (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).mul_const (g ell)
  have hlim := hright.sub htail; rw [sub_zero] at hlim; refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n_ell hn
  have hnR : (n_ell : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha : 2 * ell / ((2 * n_ell : ℕ) : ℝ) = ell / (n_ell : ℝ) := by push_cast; field_simp [hnR]
  dsimp only [Function.comp_apply]; rw [ha]; let a : ℝ := ell / (n_ell : ℝ)
  have hsplit : ∑ k ∈ Finset.range (2 * n_ell), g (-ell + ((k : ℝ) + 1) * a) =
      (∑ k ∈ Finset.range (2 * n_ell - 1), g (-ell + ((k : ℝ) + 1) * a)) + g ell := by
    rw [show 2 * n_ell = (2 * n_ell - 1) + 1 by omega, Finset.sum_range_succ,
      Nat.cast_sub (by omega : 1 ≤ 2 * n_ell)]
    congr 2; push_cast; dsimp [a]; field_simp [hnR]; ring
  have hbij : ∑ k ∈ Finset.range (2 * n_ell - 1), g (-ell + ((k : ℝ) + 1) * a) =
      ∑ n ∈ Finset.Icc (-(n_ell : ℤ) + 1) ((n_ell : ℤ) - 1), g ((n : ℝ) * a) :=
    Finset.sum_bij (fun k _ ↦ -(n_ell : ℤ) + 1 + (k : ℤ))
      (fun k hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hk; omega))
      (fun _ _ _ _ h ↦ by omega)
      (fun n hn' ↦ ⟨(n + (n_ell : ℤ) - 1).toNat,
        Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hn'; omega),
        by rw [Finset.mem_Icc] at hn'; omega⟩)
      (fun k _ ↦ by congr 1; push_cast; dsimp [a]; field_simp [hnR]; ring)
  rw [hsplit, hbij, mul_add]; ring

/-- Continuum limit of boundary loss `W(a) a (1 - exp(i K a)) → -i (ħ²/(2m)) K` (`eqG1530b`). -/
theorem discBoundaryLoss_tendsto (m hbar : ℝ) (hm : m ≠ 0) (K : ℂ) :
    Tendsto (fun a : ℝ ↦
        ((discHopping m hbar a * a : ℝ) : ℂ) * (1 - Complex.exp (Complex.I * K * (a : ℂ))))
      (𝓝[≠] 0) (𝓝 (-Complex.I * ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * K)) := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * K * (t : ℂ))
  have hf0 : HasDerivAt f (Complex.I * K) 0 :=
    (HasDerivAt.scomp (𝕜 := ℝ) 0 (Complex.hasDerivAt_exp _) (by
      simpa using ((hasDerivAt_id' (0 : ℝ)).ofReal_comp).const_mul (Complex.I * K))).congr_deriv
      (by simp)
  have hmul := (by simpa using hasDerivAt_iff_tendsto_slope_zero.mp hf0 :
    Tendsto (fun a : ℝ ↦ a⁻¹ • (f a - f 0)) (𝓝[≠] 0) (𝓝 (Complex.I * K))).const_mul
    (-((hbar ^ 2 / (2 * m) : ℝ) : ℂ))
  rw [show -((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * (Complex.I * K) =
      -Complex.I * ((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * K by ring] at hmul
  refine hmul.congr' ?_; filter_upwards [self_mem_nhdsWithin] with a (ha : a ≠ 0)
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  simp only [f, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.real_smul,
    Complex.ofReal_inv, discHopping_apply]; push_cast; field_simp [haC, hmC]; ring

/-- Continuum limit of dispersion `W(a) (2 - exp(i K a) - exp(-i K a)) → (ħ²/(2m)) K²`
(`eqG1530c`). -/
theorem discDispersion_tendsto (m hbar : ℝ) (hm : m ≠ 0) (K : ℂ) :
    Tendsto (fun a : ℝ ↦ ((discHopping m hbar a : ℝ) : ℂ) *
        (2 - Complex.exp (Complex.I * K * (a : ℂ)) - Complex.exp (-Complex.I * K * (a : ℂ))))
      (𝓝[≠] 0) (𝓝 (((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * K ^ 2)) := by
  refine (dispersion_shift_tendsto m hbar hm K).congr fun a ↦ ?_
  rw [discHopping_apply, Complex.cos,
    show Complex.I * K * (a : ℂ) = K * (a : ℂ) * Complex.I by ring,
    show -Complex.I * K * (a : ℂ) = -(K * (a : ℂ) * Complex.I) by ring]; ring

/-! ### 4. Section 3.4 Errata Disproofs (`L1920`, `L2043`--`L2046`, `L2108`, `L2121`, `L2135`) -/

/-- Literal `L1920` integral `∫_{-ℓ}^ℓ (|ψ'|² + V |ψ|²) dx`, omitting `ħ² / (2 m)`. -/
def literalHermitizedFormL1920 (ell : ℝ) (V : ℝ → ℝ) (ψ ψ' : ℝ → ℂ) : ℂ :=
  ∫ x in (-ell)..ell, (((‖ψ' x‖ ^ 2 : ℝ) : ℂ) + (V x : ℂ) * ((‖ψ x‖ ^ 2 : ℝ) : ℂ))
@[simp, grind =] theorem literalHermitizedFormL1920_apply (ell : ℝ) (V : ℝ → ℝ) (ψ ψ' : ℝ → ℂ) :
    literalHermitizedFormL1920 ell V ψ ψ' =
      ∫ x in (-ell)..ell, (((‖ψ' x‖ ^ 2 : ℝ) : ℂ) + (V x : ℂ) * ((‖ψ x‖ ^ 2 : ℝ) : ℂ)) := by rfl

/-- **Erratum `L1920`**: for `m = 1, ℏ = 2, ℓ = 1, V = 0, ψ(x) = x`, `4 ≠ 2`. -/
theorem erratum_L1920_hbar_mass_disproof :
    let m : ℝ := 1; let hbar : ℝ := 2; let ell : ℝ := 1
    let V : ℝ → ℝ := fun _ ↦ 0; let ψ : ℝ → ℂ := fun x ↦ (x : ℂ)
    let ψ' : ℝ → ℂ := fun _ ↦ 1; let ψ'' : ℝ → ℂ := fun _ ↦ 0
    (0 < m ∧ 0 < hbar ∧ 0 < ell ∧ (∀ x ∈ [[-ell, ell]], HasDerivAt ψ (ψ' x) x) ∧
      (∀ x ∈ [[-ell, ell]], HasDerivAt ψ' (ψ'' x) x) ∧ ContinuousOn ψ'' [[-ell, ell]]) ∧
      hermitizedForm m hbar ell V ψ ψ ψ' ψ'' = 4 ∧
      literalHermitizedFormL1920 ell V ψ ψ' = 2 ∧
      hermitizedForm m hbar ell V ψ ψ ψ' ψ'' ≠ literalHermitizedFormL1920 ell V ψ ψ' := by
  intro m hbar ell V ψ ψ' ψ''
  have hψ : ∀ x ∈ [[-ell, ell]], HasDerivAt ψ (ψ' x) x := fun x _ ↦ (hasDerivAt_id' x).ofReal_comp
  have hψ' : ∀ x ∈ [[-ell, ell]], HasDerivAt ψ' (ψ'' x) x := fun x _ ↦ hasDerivAt_const x 1
  have hact : hermitizedForm m hbar ell V ψ ψ ψ' ψ'' = 4 := by
    rw [hermitizedForm_diag_eq intervalIntegrable_const hψ hψ' continuousOn_const]
    simp [m, hbar, ell, ψ']; norm_num
  have hlit : literalHermitizedFormL1920 ell V ψ ψ' = 2 := by
    rw [literalHermitizedFormL1920_apply]; simp [ell, V, ψ']; norm_num
  exact ⟨⟨zero_lt_one, by norm_num, zero_lt_one, hψ, hψ', continuousOn_const⟩,
    hact, hlit, by rw [hact, hlit]; norm_num⟩

/-- Literal `L2043` expression `a ∑_{k=-n_ℓ+1}^{n_ℓ-1} H_k + 2 W a (|n_ℓ⟩⟨n_ℓ| + |-n_ℓ⟩⟨-n_ℓ|)`. -/
def literalPHPL2043 (n_ell : ℕ) (W : ℝ) (V : ℤ → ℝ) (ψ : ℤ → ℂ) (n : ℤ) : ℂ :=
  (∑ k ∈ Finset.Icc (-(n_ell : ℤ) + 1) ((n_ell : ℤ) - 1), discSiteOp W V k ψ n) +
    (if n = (n_ell : ℤ) ∨ n = -(n_ell : ℤ) then 2 * (W : ℂ) * ψ n else 0)
@[simp, grind =] theorem literalPHPL2043_apply (n_ell : ℕ) (W : ℝ) (V : ℤ → ℝ) (ψ : ℤ → ℂ)
    (n : ℤ) : literalPHPL2043 n_ell W V ψ n =
      (∑ k ∈ Finset.Icc (-(n_ell : ℤ) + 1) ((n_ell : ℤ) - 1), discSiteOp W V k ψ n) +
        (if n = (n_ell : ℤ) ∨ n = -(n_ell : ℤ) then 2 * (W : ℂ) * ψ n else 0) := by rfl
/-- Literal `L2044` expression `(∑_{k ≤ -n_ℓ - 1} + ∑_{k ≥ n_ℓ + 1}) a H_k` on finite support. -/
def literalQHQL2044 (n_ell M : ℕ) (W : ℝ) (V : ℤ → ℝ) (ψ : ℤ → ℂ) (n : ℤ) : ℂ :=
  (∑ k ∈ Finset.Icc (-(M : ℤ)) (-(n_ell : ℤ) - 1), discSiteOp W V k ψ n) +
    (∑ k ∈ Finset.Icc ((n_ell : ℤ) + 1) (M : ℤ), discSiteOp W V k ψ n)
@[simp, grind =] theorem literalQHQL2044_apply (n_ell M : ℕ) (W : ℝ) (V : ℤ → ℝ) (ψ : ℤ → ℂ)
    (n : ℤ) : literalQHQL2044 n_ell M W V ψ n =
      (∑ k ∈ Finset.Icc (-(M : ℤ)) (-(n_ell : ℤ) - 1), discSiteOp W V k ψ n) +
        (∑ k ∈ Finset.Icc ((n_ell : ℤ) + 1) (M : ℤ), discSiteOp W V k ψ n) := by rfl

/-- **Erratum `L2043`--`L2044`**: literal `L2043` misses bond `(-1, 0)` and `L2044` leaks `-1`. -/
theorem erratum_L2043_L2044_left_boundary_disproof :
    let n_ell : ℕ := 1; let W : ℝ := 1; let V : ℤ → ℝ := fun _ ↦ 0
    let ψ_P : ℤ → ℂ := fun k ↦ if k = -1 then 1 else 0
    let ψ_Q : ℤ → ℂ := fun k ↦ if k = -2 then 1 else 0
    (1 ≤ n_ell ∧ 0 < W ∧ (∀ n : ℤ, (n_ell : ℤ) ≤ |n| → V n = 0)) ∧
      discPHP n_ell W V ψ_P 0 = -1 ∧ literalPHPL2043 n_ell W V ψ_P 0 = 0 ∧
      discPHP n_ell W V ψ_P 0 ≠ literalPHPL2043 n_ell W V ψ_P 0 ∧
      discQHQ n_ell W V ψ_Q (-1) = 0 ∧ literalQHQL2044 n_ell 2 W V ψ_Q (-1) = -1 ∧
      discQHQ n_ell W V ψ_Q (-1) ≠ literalQHQL2044 n_ell 2 W V ψ_Q (-1) := by
  intro n_ell W V ψ_P ψ_Q
  have hPHP : discPHP n_ell W V ψ_P 0 = -1 := by simp [n_ell, W, V, ψ_P]
  have h43 : literalPHPL2043 n_ell W V ψ_P 0 = 0 := by simp [n_ell, W, V, ψ_P]
  have hQHQ : discQHQ n_ell W V ψ_Q (-1) = 0 := by simp [n_ell]
  have h44 : literalQHQL2044 n_ell 2 W V ψ_Q (-1) = -1 := by
    simp [Finset.Icc_self, n_ell, W, V, ψ_Q]
  exact ⟨⟨le_rfl, zero_lt_one, fun _ _ ↦ rfl⟩, hPHP, h43, by rw [hPHP, h43]; norm_num,
    hQHQ, h44, by rw [hQHQ, h44]; norm_num⟩

/-- Literal right-boundary-only `L2045` expression `-W a |n_ℓ + 1⟩⟨n_ℓ|`. -/
def literalQHPL2045 (n_ell : ℕ) (W : ℝ) (ψ : ℤ → ℂ) (n : ℤ) : ℂ :=
  if n = (n_ell : ℤ) + 1 then -(W : ℂ) * ψ n_ell else 0
@[simp, grind =] theorem literalQHPL2045_apply (n_ell : ℕ) (W : ℝ) (ψ : ℤ → ℂ) (n : ℤ) :
    literalQHPL2045 n_ell W ψ n = if n = (n_ell : ℤ) + 1 then -(W : ℂ) * ψ n_ell else 0 := by rfl
/-- Literal right-boundary-only `L2046` expression `-W a |n_ℓ⟩⟨n_ℓ + 1|`. -/
def literalPHQL2046 (n_ell : ℕ) (W : ℝ) (ψ : ℤ → ℂ) (n : ℤ) : ℂ :=
  if n = (n_ell : ℤ) then -(W : ℂ) * ψ (n_ell + 1) else 0
@[simp, grind =] theorem literalPHQL2046_apply (n_ell : ℕ) (W : ℝ) (ψ : ℤ → ℂ) (n : ℤ) :
    literalPHQL2046 n_ell W ψ n = if n = (n_ell : ℤ) then -(W : ℂ) * ψ (n_ell + 1) else 0 := by rfl

/-- **Erratum `L2045`--`L2046`**: `discQHP` and `discPHQ` act at `-n_ℓ` / `-n_ℓ - 1`. -/
theorem erratum_L2045_L2046_left_boundary_disproof :
    let n_ell : ℕ := 1; let W : ℝ := 1; let V : ℤ → ℝ := fun _ ↦ 0
    let ψ_P : ℤ → ℂ := fun k ↦ if k = -1 then 1 else 0
    let ψ_Q : ℤ → ℂ := fun k ↦ if k = -2 then 1 else 0
    (1 ≤ n_ell ∧ 0 < W ∧ (∀ n : ℤ, (n_ell : ℤ) ≤ |n| → V n = 0)) ∧
      discQHP n_ell W V ψ_P (-2) = -1 ∧ literalQHPL2045 n_ell W ψ_P (-2) = 0 ∧
      discQHP n_ell W V ψ_P (-2) ≠ literalQHPL2045 n_ell W ψ_P (-2) ∧
      discPHQ n_ell W V ψ_Q (-1) = -1 ∧ literalPHQL2046 n_ell W ψ_Q (-1) = 0 ∧
      discPHQ n_ell W V ψ_Q (-1) ≠ literalPHQL2046 n_ell W ψ_Q (-1) := by
  intro n_ell W V ψ_P ψ_Q
  have hQHP : discQHP n_ell W V ψ_P (-2) = -1 := by rw [discQHP_eq_boundary le_rfl]; simp [W, ψ_P]
  have h45 : literalQHPL2045 n_ell W ψ_P (-2) = 0 := by simp [n_ell]
  have hPHQ : discPHQ n_ell W V ψ_Q (-1) = -1 := by rw [discPHQ_eq_boundary le_rfl]; simp [W, ψ_Q]
  have h46 : literalPHQL2046 n_ell W ψ_Q (-1) = 0 := by simp [n_ell]
  exact ⟨⟨le_rfl, zero_lt_one, fun _ _ ↦ rfl⟩, hQHP, h45, by rw [hQHP, h45]; norm_num,
    hPHQ, h46, by rw [hPHQ, h46]; norm_num⟩

/-- **Erratum `L2108`**: `H_ℓ + L ≠ H_ℓ - L` on `m = 1, ℏ = 1, ℓ = 1, V = 0, ψ(x) = x`. -/
theorem erratum_L2108_bloch_sign_disproof :
    let m : ℝ := 1; let hbar : ℝ := 1; let ell : ℝ := 1; let V : ℝ → ℝ := fun _ ↦ 0
    let ψ : ℝ → ℂ := fun x ↦ (x : ℂ); let ψ' : ℝ → ℂ := fun _ ↦ 1; let ψ'' : ℝ → ℂ := fun _ ↦ 0
    (0 < m ∧ 0 < hbar ∧ 0 < ell ∧ (∀ x ∈ [[-ell, ell]], HasDerivAt ψ (ψ' x) x) ∧
      (∀ x ∈ [[-ell, ell]], HasDerivAt ψ' (ψ'' x) x) ∧ ContinuousOn ψ'' [[-ell, ell]]) ∧
      blochMatrixElem m hbar ell ψ ψ' = 1 ∧ hermitizedForm m hbar ell V ψ ψ ψ' ψ'' = 1 ∧
      restrictedHamElem m hbar ell V ψ ψ ψ'' - blochMatrixElem m hbar ell ψ ψ' = -1 ∧
      hermitizedForm m hbar ell V ψ ψ ψ' ψ'' ≠
        restrictedHamElem m hbar ell V ψ ψ ψ'' - blochMatrixElem m hbar ell ψ ψ' := by
  intro m hbar ell V ψ ψ' ψ''
  have hL : blochMatrixElem m hbar ell ψ ψ' = 1 := by simp [m, hbar, ell, ψ, ψ']; norm_num
  have hR : restrictedHamElem m hbar ell V ψ ψ ψ'' = 0 := by simp [V, ψ'']
  exact ⟨⟨zero_lt_one, zero_lt_one, zero_lt_one, fun x _ ↦ (hasDerivAt_id' x).ofReal_comp,
    fun x _ ↦ hasDerivAt_const x 1, continuousOn_const⟩, hL,
    by rw [hermitizedForm_apply, hR, hL, zero_add], by rw [hR, hL]; norm_num,
    by rw [hermitizedForm_apply, hR, hL]; norm_num⟩

/-- **Erratum `L2121`**: unscaled sum diverges (`≠ 2`) and extra-`a` summand `→ 0 ≠ 1`. -/
theorem erratum_L2121_riemann_factor_disproof :
    let m : ℝ := 1; let hbar : ℝ := 1; let ell : ℝ := 1
    let V : ℝ → ℝ := fun x ↦ if |x| < ell then 1 else 0
    let ψ : ℝ → ℂ := fun _ ↦ 1; let ψ' : ℝ → ℂ := fun _ ↦ 0; let ψ'' : ℝ → ℂ := fun _ ↦ 0
    (0 < m ∧ 0 < hbar ∧ 0 < ell ∧ (∀ x : ℝ, ell ≤ |x| → V x = 0) ∧
      (∀ x : ℝ, HasDerivAt ψ (ψ' x) x) ∧ (∀ x : ℝ, HasDerivAt ψ' (ψ'' x) x)) ∧
      (∫ x in (-ell)..ell, (-((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ψ'' x + (V x : ℂ) * ψ x)) = 2 ∧
      (∀ n_ell : ℕ, 2 ≤ n_ell →
        ∑ n ∈ Finset.Icc (-(n_ell : ℤ) + 1) ((n_ell : ℤ) - 1),
          discHPrime n_ell (discHopping m hbar (ell / n_ell))
            (fun k ↦ V ((k : ℝ) * (ell / n_ell))) (fun k ↦ ψ ((k : ℝ) * (ell / n_ell))) n =
          ((2 * n_ell - 1 : ℕ) : ℂ)) ∧
      Tendsto (fun n_ell : ℕ ↦
        ‖∑ n ∈ Finset.Icc (-(n_ell : ℤ) + 1) ((n_ell : ℤ) - 1),
          discHPrime n_ell (discHopping m hbar (ell / n_ell))
            (fun k ↦ V ((k : ℝ) * (ell / n_ell)))
            (fun k ↦ ψ ((k : ℝ) * (ell / n_ell))) n‖) atTop atTop ∧
      Tendsto (fun a : ℝ ↦
        ((a : ℂ) * discHamOp (discHopping m hbar a) (fun _ ↦ V 0) (fun _ ↦ 1) 0))
        (𝓝[≠] 0) (𝓝 0) := by
  intro m hbar ell V ψ ψ' ψ''
  have hV_supp : ∀ x : ℝ, ell ≤ |x| → V x = 0 := fun x hx ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)
  have hint : (∫ x in (-ell)..ell,
      (-((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ψ'' x + (V x : ℂ) * ψ x)) = 2 := by
    have hcongr : ∫ x in (-ell)..ell,
        (-((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ψ'' x + (V x : ℂ) * ψ x) =
        ∫ _x in (-ell)..ell, (1 : ℂ) := by
      rw [intervalIntegral.integral_of_le (by norm_num [ell]),
        intervalIntegral.integral_of_le (by norm_num [ell]),
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        simp [V, ψ, ψ'', ell, abs_lt.mpr ⟨hx.1, hx.2⟩]
    rw [hcongr, intervalIntegral.integral_const]; simp [ell]; norm_num
  have hsum : ∀ n_ell : ℕ, 1 ≤ n_ell → ∑ n ∈ Finset.Icc (-(n_ell : ℤ) + 1) ((n_ell : ℤ) - 1),
      discHPrime n_ell (discHopping m hbar (ell / n_ell)) (fun k ↦ V ((k : ℝ) * (ell / n_ell)))
        (fun k ↦ ψ ((k : ℝ) * (ell / n_ell))) n = ((2 * n_ell - 1 : ℕ) : ℂ) := fun n_ell hn ↦ by
    have hn_pos : (0 : ℝ) < (n_ell : ℝ) := Nat.cast_pos.mpr hn
    have ha_pos : 0 < ell / n_ell := div_pos zero_lt_one hn_pos
    have hV_lat : ∀ k : ℤ, (n_ell : ℤ) ≤ |k| → V ((k : ℝ) * (ell / n_ell)) = 0 := fun k hk ↦
      hV_supp _ (by rw [abs_mul, abs_of_pos ha_pos]; simpa [ell, hn_pos.ne'] using
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (n_ell : ℝ) ≤ |(k : ℝ)|) ha_pos.le)
    have hcongr : ∀ n ∈ Finset.Icc (-(n_ell : ℤ) + 1) ((n_ell : ℤ) - 1),
        discHPrime n_ell (discHopping m hbar (ell / n_ell)) (fun k ↦ V ((k : ℝ) * (ell / n_ell)))
          (fun k ↦ ψ ((k : ℝ) * (ell / n_ell))) n = 1 := fun n hn' ↦ by
      have hint_n : |n| < (n_ell : ℤ) := abs_lt.mpr (by rw [Finset.mem_Icc] at hn'; omega)
      have hx : |(n : ℝ) * (ell / n_ell)| < ell := by
        rw [abs_mul, abs_of_pos ha_pos]; simpa [ell, hn_pos.ne'] using
          mul_lt_mul_of_pos_right (by exact_mod_cast hint_n : |(n : ℝ)| < n_ell) ha_pos
      rw [discHPrime_apply_interior hn _ hV_lat _ hint_n, discHamOp_apply]
      simp only [ψ, mul_one]; dsimp only [V]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, Complex.ofReal_one]; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
    congr 1; omega
  have hdiv : Tendsto (fun n_ell : ℕ ↦ ‖∑ n ∈ Finset.Icc (-(n_ell : ℤ) + 1) ((n_ell : ℤ) - 1),
      discHPrime n_ell (discHopping m hbar (ell / n_ell)) (fun k ↦ V ((k : ℝ) * (ell / n_ell)))
        (fun k ↦ ψ ((k : ℝ) * (ell / n_ell))) n‖) atTop atTop := by
    refine (tendsto_atTop_atTop.mpr fun b ↦ ?_).congr'
      (by filter_upwards [eventually_ge_atTop 1] with n hn; rw [hsum n hn, Complex.norm_natCast])
    obtain ⟨N, hN⟩ := exists_nat_gt (b + 1); refine ⟨max N 1, fun n hn ↦ ?_⟩
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (le_trans (le_max_right N 1) hn)
    have : b + 1 < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr (le_trans (le_max_left N 1) hn))
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; linarith
  have hbulk0 : Tendsto (fun a : ℝ ↦
      ((a : ℂ) * discHamOp (discHopping m hbar a) (fun _ ↦ V 0) (fun _ ↦ 1) 0))
      (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun a : ℝ ↦ (a : ℂ)) (𝓝[≠] 0) (𝓝 (0 : ℂ)) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))).mono_left
        nhdsWithin_le_nhds
    refine (by simpa using h0.mul_const (1 : ℂ) :
      Tendsto (fun a : ℝ ↦ (a : ℂ) * 1) (𝓝[≠] 0) (𝓝 (0 : ℂ))).congr fun a ↦ ?_
    simp [discHamOp_apply, V, ell]; ring
  exact ⟨⟨zero_lt_one, zero_lt_one, zero_lt_one, hV_supp,
    fun _ ↦ hasDerivAt_const _ 1, fun _ ↦ hasDerivAt_const _ 0⟩,
    hint, fun n hn ↦ hsum n (by omega), hdiv, hbulk0⟩

/-- **Erratum `L2135`**: `-n_ℓ` boundary limit at `x = -1` gives `+1 ≠ -1` on `ψ(x) = x²`. -/
theorem erratum_L2135_eval_point_disproof :
    let m : ℝ := 1; let hbar : ℝ := 1; let ell : ℝ := 1
    let ψ : ℝ → ℂ := fun x ↦ (x : ℂ) ^ 2; let ψ' : ℝ → ℂ := fun x ↦ 2 * (x : ℂ)
    (0 < m ∧ 0 < hbar ∧ 0 < ell ∧ (∀ x : ℝ, HasDerivAt ψ (ψ' x) x)) ∧
      Tendsto (fun a : ℝ ↦ -((discHopping m hbar a * a : ℝ) : ℂ) * (ψ (-ell + a) - ψ (-ell)))
        (𝓝[≠] 0) (𝓝 (-((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ψ' (-ell))) ∧
      -((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ψ' (-ell) = 1 ∧
      -((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ψ' ell = -1 ∧
      -((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ψ' (-ell) ≠
        -((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ψ' ell := by
  intro m hbar ell ψ ψ'
  have hψ : ∀ x : ℝ, HasDerivAt ψ (ψ' x) x := fun x ↦ by
    convert ((hasDerivAt_id' x).ofReal_comp).pow 2 using 1; simp [ψ']
  have hvalL : -((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ψ' (-ell) = 1 := by simp [m, hbar, ell, ψ']
  have hvalR : -((hbar ^ 2 / (2 * m) : ℝ) : ℂ) * ψ' ell = -1 := by simp [m, hbar, ell, ψ']
  exact ⟨⟨zero_lt_one, zero_lt_one, zero_lt_one, hψ⟩,
    fdForwardDiff_tendsto (x := -ell) m hbar one_ne_zero (hψ (-ell)),
    hvalL, hvalR, by rw [hvalL, hvalR]; norm_num⟩

end
end Papers.arxiv_2602_14105
