module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Integral magneticity of the
   level-two K3 packet: CM theta lifts and a 2-isogeny trace contraction", arXiv:2607.19427,
   https://arxiv.org/abs/2607.19427. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.QExpansion

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Weil Representation $\rho_2$ and the Unary Theta Vector

Section 4 foundations of Alex Shvets, *Integral magneticity of the level-two K3 packet: CM theta
lifts and a 2-isogeny trace contraction* (`arXiv:2607.19427v1`): the finite quadratic module
$(\mathbb{Z}/4\mathbb{Z}, r^2/8 \bmod \mathbb{Z})$, the unitary Weil representation $\rho_2$, the
unary theta vector $\boldsymbol\theta$ (`eq:theta-vector`), its convergent $q^{1/8}$-expansion,
and its full $\mathrm{SL}_2(\mathbb{Z})$ modular transformation law, proved under standard Lean
axioms.

## Formalization notes

None.
-/

namespace Papers.arxiv_2607_19427

open Complex Filter Finset Real Set Topology UpperHalfPlane
open ModularForm ModularGroup Matrix.SpecialLinearGroup
open scoped BigOperators Manifold MatrixGroups ModularForm

@[expose] public noncomputable section

/-! ### 1. Finite Quadratic Module and Weil Representation $\rho_2$ -/

/-- Standard basis vector $\mathfrak e_r$ of $\mathbb{C}[\mathbb{Z}/4\mathbb{Z}]$. -/
def stdBasis (r : ZMod 4) : ZMod 4 → ℂ := Pi.single r 1

/-- Evaluation of the standard basis vector `stdBasis`. -/
@[simp] theorem stdBasis_apply (r s : ZMod 4) :
    stdBasis r s = if s = r then 1 else 0 := by simp [stdBasis, Pi.single_apply]

/-- Quadratic form $Q(r) = r^2 / 8$ on $A = \mathbb{Z}/4\mathbb{Z}$ (taken modulo $\mathbb{Z}$). -/
def quadForm (r : ZMod 4) : ℚ := ((r.val : ℚ) ^ 2) / 8

/-- Explicit formula for `quadForm`. -/
theorem quadForm_def (r : ZMod 4) : quadForm r = ((r.val : ℚ) ^ 2) / 8 := rfl

/-- Shifting an integer by a multiple of $4$ changes $n^2/8$ by an integer. -/
theorem quadForm_add_four_int (n m : ℤ) :
    ((n + 4 * m : ℚ) ^ 2) / 8 - (n : ℚ) ^ 2 / 8 = ((n * m + 2 * m ^ 2 : ℤ) : ℚ) := by
  push_cast; ring

private lemma sum_zmod4 {α : Type*} [AddCommMonoid α] (f : ZMod 4 → α) :
    ∑ r : ZMod 4, f r = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f

private def ep (z : ℂ) : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.I * z / 4)

private lemma ep_add (x y : ℂ) : ep (x + y) = ep x * ep y := by
  simp only [ep, ← Complex.exp_add]; congr 1; ring

private lemma ep_add_eight_int (z : ℂ) (m : ℤ) : ep (z + 8 * (m : ℂ)) = ep z := by
  have h1 : ep (8 * (m : ℂ)) = 1 := by
    rw [ep, show (Real.pi : ℂ) * Complex.I * (8 * (m : ℂ)) / 4 =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I]
  rw [ep_add, h1, mul_one]

private lemma ep_conj_real (x : ℝ) : starRingEnd ℂ (ep (x : ℂ)) = ep (-(x : ℂ)) := by
  simp only [ep, ← Complex.exp_conj, map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I,
    map_ofNat]; congr 1; ring

private lemma norm_ep_real (x : ℝ) : ‖ep (x : ℂ)‖ = 1 := by
  rw [ep, show (Real.pi : ℂ) * Complex.I * (x : ℂ) / 4 =
    ((Real.pi * x / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private def wq (a d : ℤ) (c : ℕ) (x y : ℤ) : ℂ :=
  ((a : ℂ) * (x : ℂ) ^ 2 - 2 * (y : ℂ) * (x : ℂ) + (d : ℂ) * (y : ℂ) ^ 2) / (c : ℂ)

/-- Finite Gauss sum in the Weil matrix for $c > 0$:
$\sum_{l=0}^{c-1} \exp\bigl(\frac{\pi i}{4c}(a(r+4l)^2 - 2s(r+4l) + ds^2)\bigr)$. -/
def weilGaussSum (a d : ℤ) (c : ℕ) (r s : ℤ) : ℂ :=
  ∑ l ∈ Finset.range c,
    Complex.exp ((Real.pi : ℂ) * Complex.I / (4 * (c : ℂ)) *
      ((a : ℂ) * ((r : ℂ) + 4 * (l : ℂ)) ^ 2 - 2 * (s : ℂ) * ((r : ℂ) + 4 * (l : ℂ)) +
        (d : ℂ) * (s : ℂ) ^ 2))

/-- Definitional unfolding of `weilGaussSum`. -/
theorem weilGaussSum_def (a d : ℤ) (c : ℕ) (r s : ℤ) :
    weilGaussSum a d c r s = ∑ l ∈ Finset.range c,
      Complex.exp ((Real.pi : ℂ) * Complex.I / (4 * (c : ℂ)) *
        ((a : ℂ) * ((r : ℂ) + 4 * (l : ℂ)) ^ 2 - 2 * (s : ℂ) * ((r : ℂ) + 4 * (l : ℂ)) +
          (d : ℂ) * (s : ℂ) ^ 2)) := rfl

private lemma weilGaussSum_eq_ep (a d : ℤ) (c : ℕ) (r s : ℤ) :
    weilGaussSum a d c r s = ∑ l ∈ Finset.range c, ep (wq a d c (r + 4 * (l : ℤ)) s) :=
  Finset.sum_congr rfl fun l _ ↦ by simp only [ep, wq]; congr 1; push_cast; ring

private lemma wq_per (a d : ℤ) {c : ℕ} (hc : 0 < c) (r s l k : ℤ) :
    ep (wq a d c (r + 4 * (l + (c : ℤ) * k)) s) = ep (wq a d c (r + 4 * l) s) := by
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  rw [show wq a d c (r + 4 * (l + (c : ℤ) * k)) s = wq a d c (r + 4 * l) s +
      8 * ((k * (a * (r + 4 * l) + 2 * a * (c : ℤ) * k - s) : ℤ) : ℂ) by
    simp only [wq]; push_cast; field_simp [hcC]; ring, ep_add_eight_int]

private lemma sum_range_per {c : ℕ} (hc : 0 < c) (f : ℤ → ℂ)
    (hf : ∀ l k : ℤ, f (l + (c : ℤ) * k) = f l) (g : ℤ → ℤ) (e : ZMod c ≃ ZMod c)
    (hg : ∀ l : ℕ, (g (l : ℤ) : ZMod c) = e (l : ZMod c)) :
    ∑ l ∈ Finset.range c, f (g (l : ℤ)) = ∑ l ∈ Finset.range c, f (l : ℤ) := by
  have : NeZero c := ⟨hc.ne'⟩
  have hval (x : ℤ) : f ((x : ZMod c).val : ℤ) = f x := by
    obtain ⟨k, hk⟩ : ((c : ℕ) : ℤ) ∣ (x - ((x : ZMod c).val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
        ZMod.natCast_zmod_val, sub_self]
    conv_rhs => rw [show x = ((x : ZMod c).val : ℤ) + (c : ℤ) * k by linarith]
    rw [hf]
  have hbij (h : ZMod c → ℂ) : ∑ l ∈ Finset.range c, h (l : ZMod c) = ∑ x : ZMod c, h x :=
    Finset.sum_nbij (fun l : ℕ ↦ (l : ZMod c)) (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb hab ↦ by
        have := congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at this)
      (fun x _ ↦ ⟨x.val, Finset.mem_range.mpr x.val_lt, by simp⟩) (fun _ _ ↦ rfl)
  calc ∑ l ∈ Finset.range c, f (g (l : ℤ))
      = ∑ x : ZMod c, f ((e x).val : ℤ) :=
        (Finset.sum_congr rfl fun l _ ↦ by rw [← hg l, hval]).trans (hbij _)
    _ = ∑ x : ZMod c, f (x.val : ℤ) := Equiv.sum_comp e (fun x : ZMod c ↦ f (x.val : ℤ))
    _ = ∑ l ∈ Finset.range c, f (l : ℤ) := (hbij _).symm.trans <|
        Finset.sum_congr rfl fun l hl ↦ by rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hl)]

private lemma weilGaussSum_add_four_left (a d : ℤ) {c : ℕ} (hc : 0 < c) (r s m : ℤ) :
    weilGaussSum a d c (r + 4 * m) s = weilGaussSum a d c r s := by
  simp_rw [weilGaussSum_eq_ep]
  refine (Finset.sum_congr rfl fun l _ ↦ by ring_nf).trans <|
    sum_range_per hc (fun l ↦ ep (wq a d c (r + 4 * l) s)) (wq_per a d hc r s) (· + m)
      (Equiv.addRight (m : ZMod c)) fun l ↦ by simp

private lemma weilGaussSum_add_four_right {a b d : ℤ} {c : ℕ} (hc : 0 < c)
    (hdet : a * d - b * (c : ℤ) = 1) (r s m : ℤ) :
    weilGaussSum a d c r (s + 4 * m) = weilGaussSum a d c r s := by
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hdetC : (a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ) = 1 := by exact_mod_cast hdet
  simp_rw [weilGaussSum_eq_ep]
  rw [← sum_range_per hc (fun l ↦ ep (wq a d c (r + 4 * l) (s + 4 * m)))
    (wq_per a d hc r (s + 4 * m)) (· + d * m) (Equiv.addRight ((d * m : ℤ) : ZMod c))
    (fun l ↦ by simp)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [show wq a d c (r + 4 * ((l : ℤ) + d * m)) (s + 4 * m) =
      wq a d c (r + 4 * (l : ℤ)) s + 8 * ((b * m * (r + 4 * (l : ℤ) + 2 * d * m) : ℤ) : ℂ) by
    simp only [wq]; rw [div_eq_iff hcC, add_mul, div_mul_cancel₀ _ hcC]; push_cast
    linear_combination 8 * (m : ℂ) * ((r : ℂ) + 4 * (l : ℂ) + 2 * (d : ℂ) * (m : ℂ)) * hdetC,
    ep_add_eight_int]

private lemma weilGaussSum_neg (a d : ℤ) {c : ℕ} (hc : 0 < c) (r s : ℤ) :
    weilGaussSum a d c (-r) (-s) = weilGaussSum a d c r s := by
  simp_rw [weilGaussSum_eq_ep]
  refine (Finset.sum_congr rfl fun l _ ↦ by simp only [wq]; congr 2; push_cast; ring).trans <|
    sum_range_per hc (fun l ↦ ep (wq a d c (r + 4 * l) s)) (wq_per a d hc r s) Neg.neg
      (Equiv.neg (ZMod c)) fun l ↦ by simp

/-- Explicit matrix entries of the Weil representation $\rho_2$ on $\mathrm{SL}_2(\mathbb{Z})$
attached to $(A = \mathbb{Z}/4\mathbb{Z}, Q(r) = r^2/8 \bmod \mathbb{Z})$, normalized for the
principal square-root cocycle $\sqrt{c\tau + d}$. -/
def weilMatrix (γ : SL(2, ℤ)) (r s : ZMod 4) : ℂ :=
  if 0 < γ 1 0 then
    Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) / (2 * ((Real.sqrt ((γ 1 0).toNat : ℝ) : ℝ) : ℂ)) *
      weilGaussSum (γ 0 0) (γ 1 1) (γ 1 0).toNat (r.val : ℤ) (s.val : ℤ)
  else if γ 1 0 = 0 then
    if γ 1 1 = 1 then
      if r = s then Complex.exp ((Real.pi : ℂ) * Complex.I * (γ 0 1 : ℂ) * (r.val : ℂ) ^ 2 / 4)
      else 0
    else if r = -s then
      (-Complex.I) * Complex.exp ((Real.pi : ℂ) * Complex.I * (-(γ 0 1) : ℂ) * (r.val : ℂ) ^ 2 / 4)
    else 0
  else
    Complex.I * (Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) /
        (2 * ((Real.sqrt ((-γ 1 0).toNat : ℝ) : ℝ) : ℂ)) *
      weilGaussSum (-γ 0 0) (-γ 1 1) (-γ 1 0).toNat (r.val : ℤ) ((-s).val : ℤ))

/-- Definitional unfolding of `weilMatrix`. -/
theorem weilMatrix_def (γ : SL(2, ℤ)) (r s : ZMod 4) :
    weilMatrix γ r s =
      if 0 < γ 1 0 then
        Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) /
          (2 * ((Real.sqrt ((γ 1 0).toNat : ℝ) : ℝ) : ℂ)) *
          weilGaussSum (γ 0 0) (γ 1 1) (γ 1 0).toNat (r.val : ℤ) (s.val : ℤ)
      else if γ 1 0 = 0 then
        if γ 1 1 = 1 then
          if r = s then Complex.exp ((Real.pi : ℂ) * Complex.I * (γ 0 1 : ℂ) * (r.val : ℂ) ^ 2 / 4)
          else 0
        else if r = -s then
          (-Complex.I) *
            Complex.exp ((Real.pi : ℂ) * Complex.I * (-(γ 0 1) : ℂ) * (r.val : ℂ) ^ 2 / 4)
        else 0
      else
        Complex.I * (Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) /
            (2 * ((Real.sqrt ((-γ 1 0).toNat : ℝ) : ℝ) : ℂ)) *
          weilGaussSum (-γ 0 0) (-γ 1 1) (-γ 1 0).toNat (r.val : ℤ) ((-s).val : ℤ)) := rfl

/-- Explicit value of `weilMatrix` on $T = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$. -/
@[simp] theorem weilMatrix_T (r s : ZMod 4) :
    weilMatrix ModularGroup.T r s =
      if r = s then Complex.exp ((Real.pi : ℂ) * Complex.I * (r.val : ℂ) ^ 2 / 4) else 0 := by
  simp [weilMatrix, ModularGroup.T]

/-- Explicit value of `weilMatrix` on $S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$. -/
@[simp] theorem weilMatrix_S (r s : ZMod 4) :
    weilMatrix ModularGroup.S r s =
      Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) / 2 *
        Complex.exp (-(Real.pi : ℂ) * Complex.I * (r.val : ℂ) * (s.val : ℂ) / 2) := by
  simp only [weilMatrix, ModularGroup.S, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_lt_one, ↓reduceIte, Int.toNat_one,
    Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, mul_one, weilGaussSum, Finset.range_one,
    Finset.sum_singleton, Int.cast_zero, zero_mul, Nat.cast_zero, add_zero, zero_sub]
  congr 2; push_cast; ring

/-- Explicit value of `weilMatrix` on $-I \in \mathrm{SL}_2(\mathbb{Z})$. -/
@[simp] theorem weilMatrix_neg_one (r s : ZMod 4) :
    weilMatrix (-1) r s = if r = -s then -Complex.I else 0 := by simp [weilMatrix]

/-- Relation between `weilMatrix γ` and `weilMatrix (-γ)` when $\gamma_{1,0} < 0$. -/
theorem weilMatrix_of_neg {γ : SL(2, ℤ)} (hc : γ 1 0 < 0) (r s : ZMod 4) :
    weilMatrix γ r s = Complex.I * weilMatrix (-γ) r (-s) := by
  have h1 : ¬ (0 < γ 1 0) := by omega
  have h2 : γ 1 0 ≠ 0 := by omega
  have h3 : 0 < (-γ) 1 0 := by change 0 < -γ 1 0; omega
  simp only [weilMatrix, h1, h2, h3, ↓reduceIte]; rfl

/-- Even symmetry of the Weil representation matrix: $M_\gamma(-r, -s) = M_\gamma(r, s)$. -/
theorem weilMatrix_even_symm (γ : SL(2, ℤ)) (r s : ZMod 4) :
    weilMatrix γ (-r) (-s) = weilMatrix γ r s := by
  have hpos_symm : ∀ (g : SL(2, ℤ)) (hg : 0 < g 1 0) (u v : ZMod 4),
      weilGaussSum (g 0 0) (g 1 1) (g 1 0).toNat ((-u).val : ℤ) ((-v).val : ℤ) =
        weilGaussSum (g 0 0) (g 1 1) (g 1 0).toNat (u.val : ℤ) (v.val : ℤ) := by
    intro g hg u v
    have hc : 0 < (g 1 0).toNat := Int.lt_toNat.mpr hg
    have hdet : g 0 0 * g 1 1 - g 0 1 * ((g 1 0).toNat : ℤ) = 1 := by
      have h := g.det_coe; rw [Matrix.det_fin_two] at h; rwa [Int.toNat_of_nonneg hg.le]
    have hneg (x : ZMod 4) : ∃ m : ℤ, ((-x).val : ℤ) = -(x.val : ℤ) + 4 * m := by
      fin_cases x <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨1, rfl⟩; exact ⟨1, rfl⟩]
    obtain ⟨m₁, hm₁⟩ := hneg u; obtain ⟨m₂, hm₂⟩ := hneg v
    rw [hm₁, hm₂, weilGaussSum_add_four_left _ _ hc, weilGaussSum_add_four_right hc hdet,
      weilGaussSum_neg _ _ hc]
  have hepsq (b : ℤ) : Complex.exp ((Real.pi : ℂ) * Complex.I * (b : ℂ) * ((-r).val : ℂ) ^ 2 / 4) =
      Complex.exp ((Real.pi : ℂ) * Complex.I * (b : ℂ) * (r.val : ℂ) ^ 2 / 4) := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, ((-r).val : ℤ) ^ 2 - (r.val : ℤ) ^ 2 = 8 * k := by
      fin_cases r <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨0, rfl⟩; exact ⟨-1, rfl⟩]
    have hkC : ((-r).val : ℂ) ^ 2 - (r.val : ℂ) ^ 2 = 8 * (k : ℂ) := by exact_mod_cast hk
    rw [show (Real.pi : ℂ) * Complex.I * (b : ℂ) * ((-r).val : ℂ) ^ 2 / 4 =
        (Real.pi : ℂ) * Complex.I * (b : ℂ) * (r.val : ℂ) ^ 2 / 4 +
        ((b * k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
      push_cast; linear_combination (Real.pi : ℂ) * Complex.I * (b : ℂ) / 4 * hkC,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  by_cases hpos : 0 < γ 1 0
  · simp only [weilMatrix, hpos, ↓reduceIte, hpos_symm γ hpos r s]
  · by_cases hzero : γ 1 0 = 0
    · simp only [weilMatrix, hzero, lt_irrefl, ↓reduceIte, neg_inj]
      by_cases hd : γ 1 1 = 1 <;> simp only [hd, ↓reduceIte] <;> split_ifs
      · exact hepsq (γ 0 1)
      · rfl
      · exact congrArg ((-Complex.I) * ·) (by simpa using hepsq (-(γ 0 1)))
      · rfl
    · have hneg : γ 1 0 < 0 := by omega
      have hpos' : 0 < (-γ) 1 0 := by change 0 < -γ 1 0; omega
      rw [weilMatrix_of_neg hneg, weilMatrix_of_neg hneg]
      simp only [weilMatrix, hpos', ↓reduceIte, neg_neg]
      rw [← hpos_symm (-γ) hpos' r (-s), neg_neg]

/-- Square of the $S$-matrix: $(M_S^2)_{r, t} = -i\,\delta_{r, -t}$. -/
theorem weilMatrix_S_sq (r t : ZMod 4) :
    ∑ s : ZMod 4, weilMatrix ModularGroup.S r s * weilMatrix ModularGroup.S s t =
      if r = -t then -Complex.I else 0 := by
  have hz (m : ℕ) : ep (-(2 : ℂ) * (m : ℂ)) = (-Complex.I) ^ m := by
    rw [ep, show (Real.pi : ℂ) * Complex.I * (-2 * (m : ℂ)) / 4 =
      (m : ℕ) * (-((Real.pi : ℂ) / 2 * Complex.I)) by ring,
      Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  have hsum : ∑ s : ZMod 4, weilMatrix ModularGroup.S r s * weilMatrix ModularGroup.S s t =
      (-Complex.I / 4) * ∑ s : ZMod 4, (-Complex.I) ^ ((r.val + t.val) * s.val) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [weilMatrix_S, ← hz, ep]
    have h1 : Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) / 2 *
        (Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) / 2) = -Complex.I / 4 := by
      rw [div_mul_div_comm, ← Complex.exp_add, show -(Real.pi : ℂ) * Complex.I / 4 +
        -(Real.pi : ℂ) * Complex.I / 4 = -((Real.pi : ℂ) / 2 * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]; ring
    calc _ = (Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) / 2 *
            (Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) / 2)) *
          (Complex.exp (-(Real.pi : ℂ) * Complex.I * (r.val : ℂ) * (s.val : ℂ) / 2) *
            Complex.exp (-(Real.pi : ℂ) * Complex.I * (s.val : ℂ) * (t.val : ℂ) / 2)) := by ring
      _ = _ := by rw [h1, ← Complex.exp_add]; congr 2; push_cast; ring
  have h4 (k : ℕ) : (-Complex.I / 4) * ∑ s : ZMod 4, (-Complex.I) ^ (k * s.val) =
      if k % 4 = 0 then -Complex.I else 0 := by
    have hp4 : (-Complex.I) ^ 4 = 1 := by ring_nf; simp
    have hmod (n : ℕ) : (-Complex.I) ^ n = (-Complex.I) ^ (n % 4) := by
      conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, hp4, one_pow, one_mul]
    rw [sum_zmod4]
    change (-Complex.I / 4) * ((-Complex.I) ^ (k * 0) + (-Complex.I) ^ (k * 1) +
      (-Complex.I) ^ (k * 2) + (-Complex.I) ^ (k * 3)) = _
    rw [hmod (k * 1), hmod (k * 2), hmod (k * 3), mul_zero, pow_zero]
    have hk1 : k * 1 % 4 = k % 4 := by omega
    have hk2 : k * 2 % 4 = (k % 4) * 2 % 4 := by omega
    have hk3 : k * 3 % 4 = (k % 4) * 3 % 4 := by omega
    rw [hk1, hk2, hk3]; have hlt : k % 4 < 4 := Nat.mod_lt k (by norm_num)
    interval_cases (k % 4) <;> simp <;> ring_nf <;> simp
  rw [hsum, h4]; refine if_congr ?_ rfl rfl
  clear hz hsum h4; revert r t; decide

private lemma sum_ep_div_eq {N : ℕ} (hN : 0 < N) (k : ℤ) :
    ∑ x ∈ Finset.range N, ep (8 * (x : ℂ) * (k : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set ζ : ℂ := ep (8 * (k : ℂ) / (N : ℂ))
  have hpow (x : ℕ) : ep (8 * (x : ℂ) * (k : ℂ) / (N : ℂ)) = ζ ^ x := by
    simp only [ζ, ep, ← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hpow]; split_ifs with hdvd
  · obtain ⟨m, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      simp only [ζ, ep, Int.cast_mul, Int.cast_natCast, show (Real.pi : ℂ) * Complex.I *
        (8 * ((N : ℂ) * (m : ℂ)) / (N : ℂ)) / 4 = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
          field_simp [hNC]; ring, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1]
  · have hζN : ζ ^ N = 1 := by
      simp only [ζ, ep, ← Complex.exp_nat_mul, show (N : ℂ) * ((Real.pi : ℂ) * Complex.I *
        (8 * (k : ℂ) / (N : ℂ)) / 4) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
          field_simp [hNC]; ring, Complex.exp_int_mul_two_pi_mul_I]
    have hζne : ζ ≠ 1 := fun h1 ↦ hdvd <| by
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have h2piI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hdiv : (k : ℂ) / (N : ℂ) = (m : ℂ) := mul_left_cancel₀ h2piI <| by linear_combination hm
      exact ⟨m, by exact_mod_cast (div_eq_iff hNC).mp hdiv |>.trans (mul_comm _ _)⟩
    have hgeom := geom_sum_mul ζ N; rw [hζN, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζne)

private lemma weilMatrix_unitary_col_of_pos {γ : SL(2, ℤ)} (hc : 0 < γ 1 0) (s₁ s₂ : ZMod 4) :
    ∑ r : ZMod 4, starRingEnd ℂ (weilMatrix γ r s₁) * weilMatrix γ r s₂ =
      if s₁ = s₂ then 1 else 0 := by
  set a := γ 0 0; set d := γ 1 1; set c := (γ 1 0).toNat
  have hcpos : 0 < c := Int.lt_toNat.mpr hc
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcpos.ne'
  have hdet : a * d - γ 0 1 * (c : ℤ) = 1 := by
    have h := γ.det_coe; rw [Matrix.det_fin_two] at h; rwa [Int.toNat_of_nonneg hc.le]
  set P : ℂ := Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) / (2 * ((Real.sqrt (c : ℝ) : ℝ) : ℂ))
  have hpref : starRingEnd ℂ P * P = (4 * (c : ℂ))⁻¹ := by
    simp only [P, map_div₀, map_mul, Complex.conj_ofReal, map_ofNat, ← Complex.exp_conj,
      div_mul_div_comm, ← Complex.exp_add]
    have hexp0 : (starRingEnd ℂ) (-(Real.pi : ℂ) * Complex.I / 4) +
        -(Real.pi : ℂ) * Complex.I / 4 = 0 := by
      simp only [map_div₀, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      ring
    rw [show (starRingEnd ℂ) (-(Real.pi : ℂ)) * (starRingEnd ℂ) Complex.I / 4 +
        -(Real.pi : ℂ) * Complex.I / 4 = (starRingEnd ℂ) (-(Real.pi : ℂ) * Complex.I / 4) +
        -(Real.pi : ℂ) * Complex.I / 4 by simp [map_div₀, map_mul, map_ofNat], hexp0,
      Complex.exp_zero, one_div]
    congr 1
    have hsq : ((Real.sqrt (c : ℝ) : ℝ) : ℂ) * ((Real.sqrt (c : ℝ) : ℝ) : ℂ) = (c : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg c), Complex.ofReal_natCast]
    linear_combination 4 * hsq
  have hcomb (r : ZMod 4) (l₁ t : ℕ) :
      starRingEnd ℂ (ep (wq a d c ((r.val : ℤ) + 4 * (l₁ : ℤ)) (s₁.val : ℤ))) *
        ep (wq a d c ((r.val : ℤ) + 4 * ((l₁ : ℤ) + (t : ℤ))) (s₂.val : ℤ)) =
      ep (8 * ((r.val + 4 * l₁ : ℕ) : ℂ) *
          ((4 * a * (t : ℤ) + (s₁.val : ℤ) - (s₂.val : ℤ) : ℤ) : ℂ) / ((4 * c : ℕ) : ℂ)) *
        ep ((16 * (a : ℂ) * (t : ℂ) ^ 2 - 8 * (s₂.val : ℂ) * (t : ℂ) +
          (d : ℂ) * ((s₂.val : ℂ) ^ 2 - (s₁.val : ℂ) ^ 2)) / (c : ℂ)) := by
    rw [show wq a d c ((r.val : ℤ) + 4 * (l₁ : ℤ)) (s₁.val : ℤ) =
        ((((a : ℝ) * ((r.val : ℝ) + 4 * (l₁ : ℝ)) ^ 2 - 2 * (s₁.val : ℝ) * ((r.val : ℝ) +
          4 * (l₁ : ℝ)) + (d : ℝ) * (s₁.val : ℝ) ^ 2) / (c : ℝ) : ℝ) : ℂ) by
        simp only [wq]; push_cast; ring,
      ep_conj_real, ← ep_add, ← ep_add]; congr 1; simp only [wq]; push_cast; field_simp [hcC]; ring
  have h1 : ∑ r : ZMod 4, starRingEnd ℂ (weilMatrix γ r s₁) * weilMatrix γ r s₂ =
      (4 * (c : ℂ))⁻¹ * ∑ t ∈ Finset.range c,
        (∑ x ∈ Finset.range (4 * c), ep (8 * (x : ℂ) *
          ((4 * a * (t : ℤ) + (s₁.val : ℤ) - (s₂.val : ℤ) : ℤ) : ℂ) / ((4 * c : ℕ) : ℂ))) *
        ep ((16 * (a : ℂ) * (t : ℂ) ^ 2 - 8 * (s₂.val : ℂ) * (t : ℂ) +
          (d : ℂ) * ((s₂.val : ℂ) ^ 2 - (s₁.val : ℂ) ^ 2)) / (c : ℂ)) := by
    have h0 : ∑ r : ZMod 4, starRingEnd ℂ (weilMatrix γ r s₁) * weilMatrix γ r s₂ =
        (4 * (c : ℂ))⁻¹ * ∑ r : ZMod 4, ∑ l₁ ∈ Finset.range c, ∑ t ∈ Finset.range c,
          starRingEnd ℂ (ep (wq a d c ((r.val : ℤ) + 4 * (l₁ : ℤ)) (s₁.val : ℤ))) *
            ep (wq a d c ((r.val : ℤ) + 4 * ((l₁ : ℤ) + (t : ℤ))) (s₂.val : ℤ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [weilMatrix, hc, ↓reduceIte, map_mul, weilGaussSum_eq_ep]
      calc _ = (starRingEnd ℂ P * P) *
            (starRingEnd ℂ (∑ l₁ ∈ Finset.range c, ep (wq a d c ((r.val : ℤ) + 4 * (l₁ : ℤ))
              (s₁.val : ℤ))) * ∑ l₂ ∈ Finset.range c, ep (wq a d c ((r.val : ℤ) + 4 * (l₂ : ℤ))
              (s₂.val : ℤ))) := by ring
        _ = _ := by
          rw [hpref, map_sum, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
          rw [← sum_range_per hcpos (fun l ↦ ep (wq a d c ((r.val : ℤ) + 4 * l) (s₂.val : ℤ)))
            (wq_per a d hcpos (r.val : ℤ) (s₂.val : ℤ)) (· + (l₁ : ℤ))
            (Equiv.addRight (l₁ : ZMod c)) (fun l ↦ by simp), Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ ↦ by rw [add_comm (t : ℤ) (l₁ : ℤ)]
    rw [h0]; congr 1; simp_rw [hcomb]
    rw [Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_product']
    refine Finset.sum_nbij (fun p : ZMod 4 × ℕ ↦ p.1.val + 4 * p.2) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ heq ↦ ?_) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
    · have h1 := p.1.val_lt; have h2 := Finset.mem_range.mp (Finset.mem_product.mp hp).2
      exact Finset.mem_range.mpr (by omega)
    · dsimp only at heq; have h1 := p₁.1.val_lt; have h2 := p₂.1.val_lt
      exact Prod.ext (ZMod.val_injective 4 (by omega)) (by omega)
    · exact ⟨((x % 4 : ℕ), x / 4), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)⟩, by
        dsimp only; rw [ZMod.val_natCast, Nat.mod_mod, Nat.mod_add_div]⟩
  rw [h1]; simp_rw [sum_ep_div_eq (by omega : 0 < 4 * c)]
  split_ifs with hs
  · subst hs
    have honly0 : ∀ t ∈ Finset.range c,
        (if ((4 * c : ℕ) : ℤ) ∣ (4 * a * (t : ℤ) + (s₁.val : ℤ) - (s₁.val : ℤ)) then
            ((4 * c : ℕ) : ℂ) else 0) *
          ep ((16 * (a : ℂ) * (t : ℂ) ^ 2 - 8 * (s₁.val : ℂ) * (t : ℂ) +
            (d : ℂ) * ((s₁.val : ℂ) ^ 2 - (s₁.val : ℂ) ^ 2)) / (c : ℂ)) =
        if t = 0 then (4 * (c : ℂ)) else 0 := fun t ht ↦ by
      have ht' := Finset.mem_range.mp ht
      have hiff : ((4 * c : ℕ) : ℤ) ∣ (4 * a * (t : ℤ) + (s₁.val : ℤ) - (s₁.val : ℤ)) ↔ t = 0 := by
        rw [add_sub_cancel_right]; refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h0 ↦ h0 ▸ ⟨0, by ring⟩⟩
        have hat : (c : ℤ) ∣ a * (t : ℤ) := ⟨q, by push_cast at hq; linarith⟩
        have htd : (c : ℤ) ∣ (t : ℤ) := by
          rw [show (t : ℤ) = d * (a * (t : ℤ)) - γ 0 1 * (c : ℤ) * (t : ℤ) by
            linear_combination -(t : ℤ) * hdet]
          exact dvd_sub (dvd_mul_of_dvd_right hat d)
            (dvd_mul_of_dvd_left (dvd_mul_left (c : ℤ) (γ 0 1)) (t : ℤ))
        obtain ⟨k, hk⟩ := htd; have hk0 : k = 0 := by nlinarith
        rw [hk0, mul_zero] at hk; exact_mod_cast hk
      rw [if_congr hiff rfl rfl]; split_ifs with h0 <;> [subst h0; skip] <;> simp [ep]
    rw [Finset.sum_congr rfl honly0, Finset.sum_ite_eq' (Finset.range c) 0,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr hcpos) h),
      inv_mul_cancel₀ (mul_ne_zero (by norm_num) hcC)]
  · have hzero (t : ℕ) :
        ¬ (((4 * c : ℕ) : ℤ) ∣ (4 * a * (t : ℤ) + (s₁.val : ℤ) - (s₂.val : ℤ))) := by
      rintro ⟨q, hq⟩
      obtain ⟨k, hk⟩ : (4 : ℤ) ∣ ((s₁.val : ℤ) - (s₂.val : ℤ)) :=
        ⟨(c : ℤ) * q - a * (t : ℤ), by push_cast at hq; linarith⟩
      have h1 := s₁.val_lt; have h2 := s₂.val_lt; have : k = 0 := by omega
      exact hs (ZMod.val_injective 4 (by omega))
    rw [Finset.sum_eq_zero fun t _ ↦ by
      rw [ite_eq_right_iff.mpr (fun hd ↦ absurd hd (hzero t)), zero_mul], mul_zero]

/-- Column unitarity of `weilMatrix γ` for every $\gamma \in \mathrm{SL}_2(\mathbb{Z})$. -/
theorem weilMatrix_unitary_col (γ : SL(2, ℤ)) (s₁ s₂ : ZMod 4) :
    ∑ r : ZMod 4, starRingEnd ℂ (weilMatrix γ r s₁) * weilMatrix γ r s₂ =
      if s₁ = s₂ then 1 else 0 := by
  by_cases hpos : 0 < γ 1 0
  · exact weilMatrix_unitary_col_of_pos hpos s₁ s₂
  · by_cases hzero : γ 1 0 = 0
    · have hunit (x : ℝ) : starRingEnd ℂ (Complex.exp ((x : ℂ) * Complex.I)) *
          Complex.exp ((x : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
          mul_neg, neg_add_cancel, Complex.exp_zero]
      by_cases hd : γ 1 1 = 1
      · simp only [weilMatrix, hzero, lt_irrefl, hd, ↓reduceIte]
        rw [Finset.sum_eq_single s₁ (fun r _ hr ↦ by simp [hr]) (by simp)]
        by_cases hs : s₁ = s₂
        · subst hs; simp only [↓reduceIte]
          rw [show (Real.pi : ℂ) * Complex.I * (γ 0 1 : ℂ) * (s₁.val : ℂ) ^ 2 / 4 =
            ((Real.pi * (γ 0 1 : ℝ) * (s₁.val : ℝ) ^ 2 / 4 : ℝ) : ℂ) * Complex.I by
              push_cast; ring]; exact hunit _
        · simp [hs]
      · simp only [weilMatrix, hzero, lt_irrefl, hd, ↓reduceIte]
        rw [Finset.sum_eq_single (-s₁) (fun r _ hr ↦ by simp [hr]) (by simp)]
        by_cases hs : s₁ = s₂
        · subst hs; simp only [↓reduceIte, map_mul, map_neg, Complex.conj_I, neg_neg]
          have hu := hunit (Real.pi * (-(γ 0 1 : ℝ)) * ((-s₁).val : ℝ) ^ 2 / 4)
          rw [show ((Real.pi * (-(γ 0 1 : ℝ)) * ((-s₁).val : ℝ) ^ 2 / 4 : ℝ) : ℂ) * Complex.I =
            (Real.pi : ℂ) * Complex.I * (-(γ 0 1) : ℂ) * ((-s₁).val : ℂ) ^ 2 / 4 by
              push_cast; ring] at hu
          calc (Complex.I * starRingEnd ℂ (Complex.exp ((Real.pi : ℂ) * Complex.I *
                (-(γ 0 1 : ℤ) : ℂ) * ((-s₁).val : ℂ) ^ 2 / 4))) *
                (-Complex.I * Complex.exp ((Real.pi : ℂ) * Complex.I * (-(γ 0 1 : ℤ) : ℂ) *
                ((-s₁).val : ℂ) ^ 2 / 4))
              = (Complex.I * -Complex.I) * (starRingEnd ℂ (Complex.exp ((Real.pi : ℂ) *
                Complex.I * (-(γ 0 1) : ℂ) * ((-s₁).val : ℂ) ^ 2 / 4)) * Complex.exp
                ((Real.pi : ℂ) * Complex.I * (-(γ 0 1) : ℂ) * ((-s₁).val : ℂ) ^ 2 / 4)) := by
                  ring
            _ = 1 * 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg, hu]
            _ = 1 := one_mul 1
        · simp [hs, show -s₁ ≠ -s₂ from fun h ↦ hs (neg_inj.mp h)]
    · have hneg : γ 1 0 < 0 := by omega
      have hpos' : 0 < (-γ) 1 0 := by change 0 < -γ 1 0; omega
      simp_rw [weilMatrix_of_neg hneg, map_mul, Complex.conj_I]
      have hrearr : ∑ r : ZMod 4, (-Complex.I * starRingEnd ℂ (weilMatrix (-γ) r (-s₁))) *
          (Complex.I * weilMatrix (-γ) r (-s₂)) =
          ∑ r : ZMod 4, starRingEnd ℂ (weilMatrix (-γ) r (-s₁)) * weilMatrix (-γ) r (-s₂) :=
        Finset.sum_congr rfl fun r _ ↦ by
          have : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
          linear_combination (starRingEnd ℂ (weilMatrix (-γ) r (-s₁)) *
            weilMatrix (-γ) r (-s₂)) * this
      rw [hrearr, weilMatrix_unitary_col_of_pos hpos']; simp [neg_inj]

/-- Row unitarity of `weilMatrix γ` for every $\gamma \in \mathrm{SL}_2(\mathbb{Z})$. -/
theorem weilMatrix_unitary_row (γ : SL(2, ℤ)) (r₁ r₂ : ZMod 4) :
    ∑ s : ZMod 4, weilMatrix γ r₁ s * starRingEnd ℂ (weilMatrix γ r₂ s) =
      if r₁ = r₂ then 1 else 0 := by
  let M : Matrix (ZMod 4) (ZMod 4) ℂ := Matrix.of (weilMatrix γ)
  have hcol : M.conjTranspose * M = 1 := by
    ext s₁ s₂; simpa [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
      using weilMatrix_unitary_col γ s₁ s₂
  have hrow : M * M.conjTranspose = 1 := mul_eq_one_comm.mp hcol
  simpa [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
    congrFun (congrFun hrow r₁) r₂

/-- Unitarity preserves the Euclidean norm squared on $\mathbb{C}[\mathbb{Z}/4\mathbb{Z}]$. -/
theorem sum_norm_sq_weilMatrix_mul (γ : SL(2, ℤ)) (v : ZMod 4 → ℂ) :
    ∑ r : ZMod 4, ‖∑ s : ZMod 4, weilMatrix γ r s * v s‖ ^ 2 = ∑ s : ZMod 4, ‖v s‖ ^ 2 := by
  suffices hC : ((∑ r : ZMod 4, ‖∑ s : ZMod 4, weilMatrix γ r s * v s‖ ^ 2 : ℝ) : ℂ) =
      ((∑ s : ZMod 4, ‖v s‖ ^ 2 : ℝ) : ℂ) from Complex.ofReal_injective hC
  push_cast; simp_rw [← Complex.conj_mul', map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  calc ∑ r : ZMod 4, ∑ s₁ : ZMod 4, ∑ s₂ : ZMod 4,
        (starRingEnd ℂ (weilMatrix γ r s₁) * starRingEnd ℂ (v s₁)) * (weilMatrix γ r s₂ * v s₂)
      = ∑ s₁ : ZMod 4, ∑ s₂ : ZMod 4,
          (∑ r : ZMod 4, starRingEnd ℂ (weilMatrix γ r s₁) * weilMatrix γ r s₂) *
            (starRingEnd ℂ (v s₁) * v s₂) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    _ = ∑ s₁ : ZMod 4, starRingEnd ℂ (v s₁) * v s₁ := by
          refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
          simp_rw [weilMatrix_unitary_col]
          rw [Finset.sum_eq_single s₁ (fun s₂ _ hs ↦ by simp [hs.symm]) (by simp)]; simp

/-! ### 2. Unary Theta Vector, $q^{1/8}$-Expansion, and Modular Transformation -/

/-- The local parameter $q^{1/8} = e^{2\pi i \tau / 8}$ at $\infty$. -/
def q8 (τ : ℍ) : ℂ := Function.Periodic.qParam 8 τ

theorem q8_def (τ : ℍ) : q8 τ = Function.Periodic.qParam 8 τ := rfl

/-- The eighth power of $q^{1/8}$ equals $q = e^{2\pi i \tau}$. -/
theorem q8_pow_eight (τ : ℍ) : q8 τ ^ 8 = Function.Periodic.qParam 1 τ := by
  simp only [q8, Function.Periodic.qParam, ← Complex.exp_nat_mul]; congr 1
  simp only [Complex.ofReal_one, Complex.ofReal_ofNat, div_one]; ring

/-- The $r$-th component of the unary theta vector (eq. (4.1)):
$\theta_r(\tau) = \sum_{k \in \mathbb{Z}} \exp(\pi i (r + 4k)^2 \tau / 4)$. -/
def thetaComp (r : ZMod 4) (τ : ℍ) : ℂ :=
  ∑' k : ℤ, Complex.exp ((Real.pi : ℂ) * Complex.I * ((r.val : ℂ) + 4 * (k : ℂ)) ^ 2 * (τ : ℂ) / 4)

theorem thetaComp_def (r : ZMod 4) (τ : ℍ) : thetaComp r τ =
    ∑' k : ℤ,
      Complex.exp ((Real.pi : ℂ) * Complex.I * ((r.val : ℂ) + 4 * (k : ℂ)) ^ 2 * (τ : ℂ) / 4) :=
  rfl

/-- Exact coefficient of $q^{m/8}$ in $\theta_r(\tau)$. -/
def thetaCoeff (r : ZMod 4) (m : ℕ) : ℂ :=
  if m = 0 then (if r = 0 then 1 else 0)
  else if Nat.sqrt m * Nat.sqrt m = m then
    (if (Nat.sqrt m : ZMod 4) = r then 1 else 0) +
      (if (-(Nat.sqrt m : ℤ) : ZMod 4) = r then 1 else 0)
  else 0

theorem thetaCoeff_def (r : ZMod 4) (m : ℕ) : thetaCoeff r m =
    if m = 0 then (if r = 0 then 1 else 0)
    else if Nat.sqrt m * Nat.sqrt m = m then
      (if (Nat.sqrt m : ZMod 4) = r then 1 else 0) +
        (if (-(Nat.sqrt m : ℤ) : ZMod 4) = r then 1 else 0)
    else 0 := rfl

private lemma exp_pi_I_sq_eq_q8_pow (n : ℤ) (τ : ℍ) :
    Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) / 4) =
      q8 τ ^ (n.natAbs ^ 2) := by
  simp only [q8, Function.Periodic.qParam, ← Complex.exp_nat_mul]; congr 1
  have hsq : ((n.natAbs ^ 2 : ℕ) : ℂ) = (n : ℂ) ^ 2 := by
    rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq, Int.cast_pow]
  rw [hsq]; simp only [Complex.ofReal_ofNat]; ring

private lemma summable_exp_pi_I_int_sq (τ : ℍ) :
    Summable (fun n : ℤ ↦ Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) / 4)) := by
  have hq : ‖q8 τ‖ < 1 := Function.Periodic.norm_qParam_lt_one (by norm_num) τ.im_pos
  have hnat := summable_geometric_of_lt_one (norm_nonneg (q8 τ)) hq
  have hbd (m : ℤ) : ‖Complex.exp ((Real.pi : ℂ) * Complex.I * (m : ℂ) ^ 2 * (τ : ℂ) / 4)‖ ≤
      ‖q8 τ‖ ^ m.natAbs := by
    rw [exp_pi_I_sq_eq_q8_pow, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.le_self_pow two_ne_zero _)
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨Summable.of_norm_bounded hnat fun n ↦ by simpa using hbd (n : ℤ),
    Summable.of_norm_bounded hnat fun n ↦ by simpa using hbd (-(n : ℤ))⟩

/-- Equivalence between `thetaComp r τ` and the filtered sum over $n \equiv r \pmod 4$. -/
theorem thetaComp_eq_tsum_ite (r : ZMod 4) (τ : ℍ) :
    thetaComp r τ = ∑' n : ℤ,
      if (n : ZMod 4) = r then
        Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) / 4)
      else 0 := by
  let f : ℤ → ℂ := fun n ↦ if (n : ZMod 4) = r then
    Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) / 4) else 0
  let emb : ℤ → ℤ := fun k ↦ (r.val : ℤ) + 4 * k
  have hinj : Function.Injective emb := fun _ _ h ↦ by dsimp [emb] at h; omega
  have hsupp : Function.support f ⊆ Set.range emb := fun n hn ↦ by
    have hnr : (n : ZMod 4) = r := by by_contra hne; simp [Function.mem_support, f, hne] at hn
    obtain ⟨k, hk⟩ : ((4 : ℕ) : ℤ) ∣ (n - (r.val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [hnr]
    exact ⟨k, by dsimp [emb]; push_cast at hk; linarith⟩
  rw [← hinj.tsum_eq hsupp]; refine tsum_congr fun k ↦ ?_
  have hmod : ((emb k : ℤ) : ZMod 4) = r := by simp [emb, show (4 : ZMod 4) = 0 by decide]
  simp only [emb, f, hmod, ↓reduceIte]; push_cast; rfl

/-- Even symmetry of the unary theta vector: $\theta_{-r} = \theta_r$. -/
theorem thetaComp_neg (r : ZMod 4) (τ : ℍ) : thetaComp (-r) τ = thetaComp r τ := by
  rw [thetaComp_eq_tsum_ite, thetaComp_eq_tsum_ite, ← Equiv.tsum_eq (Equiv.neg ℤ)]
  exact tsum_congr fun n ↦ by simp only [Equiv.neg_apply, Int.cast_neg, neg_sq, neg_inj]

/-- In particular $\theta_3 = \theta_1$. -/
theorem thetaComp_three (τ : ℍ) : thetaComp 3 τ = thetaComp 1 τ := by
  simpa [show -(1 : ZMod 4) = 3 by decide] using thetaComp_neg 1 τ

private lemma thetaComp_T_zpow (n : ℤ) (r : ZMod 4) (τ : ℍ) :
    thetaComp r ((ModularGroup.T ^ n) • τ) =
      Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) * (r.val : ℂ) ^ 2 / 4) * thetaComp r τ := by
  rw [thetaComp, thetaComp, ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
  rw [ModularGroup.coe_T_zpow_smul_eq, ← Complex.exp_add]
  have he := ep_add_eight_int ((n : ℂ) * (r.val : ℂ) ^ 2 +
    ((r.val : ℂ) + 4 * (k : ℂ)) ^ 2 * (τ : ℂ)) (n * ((r.val : ℤ) * k + 2 * k ^ 2))
  simp only [ep] at he; convert he using 2 <;> push_cast <;> ring

/-- $T$-transformation of the unary theta vector. -/
theorem thetaComp_T (r : ZMod 4) (τ : ℍ) :
    thetaComp r (ModularGroup.T • τ) =
      Complex.exp ((Real.pi : ℂ) * Complex.I * (r.val : ℂ) ^ 2 / 4) * thetaComp r τ := by
  simpa using thetaComp_T_zpow 1 r τ

/-- Every component $\theta_r$ is $8$-periodic on $\mathbb{H}$. -/
theorem thetaComp_periodic_eight (r : ZMod 4) :
    Function.Periodic (thetaComp r ∘ UpperHalfPlane.ofComplex) 8 :=
  UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
    rw [show ((8 : ℕ) : ℝ) +ᵥ τ = (ModularGroup.T ^ (8 : ℤ)) • τ by
        simpa using (UpperHalfPlane.modular_T_zpow_smul τ 8).symm, thetaComp_T_zpow,
      show (Real.pi : ℂ) * Complex.I * ((8 : ℤ) : ℂ) * (r.val : ℂ) ^ 2 / 4 =
        (((r.val ^ 2 : ℕ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- Exact convergent $q^{1/8}$-expansion of $\theta_r(\tau)$. -/
theorem hasSum_thetaComp_q8 (r : ZMod 4) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ thetaCoeff r m • q8 τ ^ m) (thetaComp r τ) := by
  let g : ℤ → ℂ := fun n ↦
    if (n : ZMod 4) = r then Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ) / 4)
    else 0
  have hg_sum : Summable g := Summable.of_norm_bounded (summable_exp_pi_I_int_sq τ).norm
    fun n ↦ by dsimp only [g]; split_ifs <;> simp
  have h1_sum : Summable (fun n : ℕ ↦ g (n : ℤ)) :=
    (summable_int_iff_summable_nat_and_neg.mp hg_sum).1
  have h2_sum : Summable (fun n : ℕ ↦ g (-((n : ℤ) + 1))) := by
    simpa [Int.cast_add, Int.cast_one] using
      (summable_nat_add_iff 1).mpr (summable_int_iff_summable_nat_and_neg.mp hg_sum).2
  let f₁ : ℕ → ℂ := fun m ↦
    if Nat.sqrt m * Nat.sqrt m = m ∧ (Nat.sqrt m : ZMod 4) = r then q8 τ ^ m else 0
  let f₂ : ℕ → ℂ := fun m ↦
    if m ≠ 0 ∧ Nat.sqrt m * Nat.sqrt m = m ∧ (-(Nat.sqrt m : ℤ) : ZMod 4) = r then q8 τ ^ m else 0
  have hf₁ : HasSum f₁ (∑' n : ℕ, g (n : ℤ)) := by
    have hinj₁ : Function.Injective (fun n : ℕ ↦ n ^ 2) := fun a b h ↦ by nlinarith
    refine (hinj₁.hasSum_iff fun m hm ↦ ?_).mp (h1_sum.hasSum.congr_fun fun n ↦ ?_)
    · simp only [f₁, ite_eq_right_iff]; rintro ⟨hsq, -⟩
      exact absurd ⟨Nat.sqrt m, by dsimp only; rw [sq, hsq]⟩ hm
    · simp only [Function.comp_apply, f₁, g, sq, Nat.sqrt_eq, true_and, Int.cast_natCast]
      split_ifs; · simpa [sq] using (exp_pi_I_sq_eq_q8_pow (n : ℤ) τ).symm
      · rfl
  have hf₂ : HasSum f₂ (∑' n : ℕ, g (-((n : ℤ) + 1))) := by
    have hinj₂ : Function.Injective (fun n : ℕ ↦ (n + 1) ^ 2) := fun a b h ↦ by nlinarith
    refine (hinj₂.hasSum_iff fun m hm ↦ ?_).mp (h2_sum.hasSum.congr_fun fun n ↦ ?_)
    · simp only [f₂, ite_eq_right_iff]; rintro ⟨hm0, hsq, -⟩
      have hs0 : 0 < Nat.sqrt m := Nat.pos_of_ne_zero fun h0 ↦ hm0 (by rw [← hsq, h0, zero_mul])
      exact absurd ⟨Nat.sqrt m - 1, by dsimp only; rw [Nat.sub_add_cancel hs0, sq, hsq]⟩ hm
    · simp only [Function.comp_apply, f₂, g, sq, Nat.sqrt_eq, ne_eq, mul_eq_zero,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self, not_false_eq_true, true_and]
      have hcast : (-((n + 1 : ℕ) : ℤ) : ZMod 4) = (((-((n : ℤ) + 1)) : ℤ) : ZMod 4) := by
        push_cast; rfl
      rw [← hcast]; split_ifs
      · rw [← sq, show (((-((n : ℤ) + 1) : ℤ) : ℂ) * ((-((n : ℤ) + 1) : ℤ) : ℂ)) =
            (((-((n : ℤ) + 1) : ℤ) : ℂ)) ^ 2 by ring,
          exp_pi_I_sq_eq_q8_pow (-((n : ℤ) + 1)) τ, show (-((n : ℤ) + 1)).natAbs = n + 1 by
            rw [Int.natAbs_neg]; exact_mod_cast Int.natAbs_natCast (n + 1)]
      · rfl
  have hadd := hf₁.add hf₂
  rw [← tsum_of_nat_of_neg_add_one h1_sum h2_sum, ← thetaComp_eq_tsum_ite] at hadd
  refine hadd.congr_fun fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [f₁, f₂, thetaCoeff, Nat.sqrt_zero, mul_zero, true_and, Nat.cast_zero, ne_eq,
      not_true_eq_false, false_and, ↓reduceIte, add_zero, pow_zero, smul_eq_mul, mul_one, eq_comm]
  · by_cases hsq : Nat.sqrt m * Nat.sqrt m = m
    · simp only [f₁, f₂, thetaCoeff, hm0, hsq, ne_eq, not_false_eq_true, true_and,
        ↓reduceIte, smul_eq_mul]; split_ifs <;> ring
    · simp [f₁, f₂, thetaCoeff, hm0, hsq]

/-- Holomorphy of every unary theta component $\theta_r$ on $\mathbb{H}$. -/
theorem mdifferentiable_thetaComp (r : ZMod 4) : MDiff (thetaComp r) := by
  let p := FormalMultilinearSeries.ofScalars ℂ (thetaCoeff r)
  have hbd (m : ℕ) : ‖thetaCoeff r m‖ ≤ 2 := by dsimp only [thetaCoeff]; split_ifs <;> norm_num
  have hrad : 1 ≤ p.radius := le_of_forall_lt_imp_le_of_dense fun R hR ↦ by
    lift R to NNReal using hR.ne_top
    refine FormalMultilinearSeries.le_radius_of_summable_norm p <| Summable.of_nonneg_of_le
      (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one R.coe_nonneg (by exact_mod_cast hR)).mul_left 2)
    rw [FormalMultilinearSeries.ofScalars_norm]
    exact mul_le_mul_of_nonneg_right (hbd n) (pow_nonneg R.coe_nonneg n)
  have hps : HasFPowerSeriesOnBall (fun q : ℂ ↦ ∑' m : ℕ, thetaCoeff r m • q ^ m) p 0 1 := by
    have h := (p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hrad)).mono zero_lt_one hrad
    rwa [show p.sum = fun q : ℂ ↦ ∑' m : ℕ, thetaCoeff r m • q ^ m from
      FormalMultilinearSeries.ofScalarsSum_eq_tsum (thetaCoeff r)] at h
  rw [UpperHalfPlane.mdifferentiable_iff]; intro z hz
  have hq_mem : Function.Periodic.qParam 8 z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ← ENNReal.coe_one, ENNReal.coe_lt_coe]
    exact_mod_cast Function.Periodic.norm_qParam_lt_one (by norm_num) hz
  refine (((hps.analyticAt_of_mem hq_mem).differentiableAt.comp z
    Function.Periodic.differentiable_qParam.differentiableAt).congr_of_eventuallyEq
      ?_).differentiableWithinAt
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  exact (hasSum_thetaComp_q8 r ⟨w, hw⟩).tsum_eq.symm

/-- Boundedness of $\theta_r$ as $\mathrm{Im}\,\tau \to \infty$. -/
theorem isBoundedAtImInfty_thetaComp (r : ZMod 4) : IsBoundedAtImInfty (thetaComp r) :=
  UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion (by norm_num) (hasSum_thetaComp_q8 r)

/-- Exact $q^{1/8}$-expansion coefficients of $\theta_r$. -/
theorem qExpansion_eight_thetaComp_coeff (r : ZMod 4) (m : ℕ) :
    (UpperHalfPlane.qExpansion 8 (thetaComp r)).coeff m = thetaCoeff r m :=
  (TauCeti.UpperHalfPlane.qExpansion_coeff_unique (by norm_num)
    (UpperHalfPlane.analyticAt_cuspFunction_zero (by norm_num) (thetaComp_periodic_eight r)
      (mdifferentiable_thetaComp r) (isBoundedAtImInfty_thetaComp r))
    (hasSum_thetaComp_q8 r) m).symm

private lemma arg_pos_and_lt_pi {w : ℂ} (hw : 0 < w.im) : 0 < w.arg ∧ w.arg < Real.pi :=
  ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hw.le)
      (fun h ↦ hw.ne' (Complex.arg_eq_zero_iff.mp h.symm).2),
    lt_of_le_of_ne (Complex.arg_le_pi w) (fun h ↦ hw.ne' (Complex.arg_eq_pi_iff.mp h).2)⟩

private lemma cpow_half_four_c_I_div {c : ℕ} (hc : 0 < c) {w : ℂ} (hw : 0 < w.im) :
    1 / (4 * (c : ℂ) * Complex.I / w) ^ (1 / 2 : ℂ) =
      Complex.sqrt w * (Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) /
        (2 * ((Real.sqrt (c : ℝ) : ℝ) : ℂ))) := by
  have hc0 : (0 : ℝ) < 4 * (c : ℝ) := by positivity
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hα0 : 4 * (c : ℂ) * Complex.I / w ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hc.ne')) Complex.I_ne_zero) hw0
  set L : ℂ := ((Real.log (4 * (c : ℝ)) : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I -
    Complex.log w
  have hexpL : Complex.exp L = 4 * (c : ℂ) * Complex.I / w := by
    simp only [L, Complex.exp_sub, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hc0,
      Complex.exp_log hw0, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast,
      Complex.ofReal_div, Complex.exp_pi_div_two_mul_I]
  obtain ⟨harg_pos, harg_lt⟩ := arg_pos_and_lt_pi hw
  have hlog : Complex.log (4 * (c : ℂ) * Complex.I / w) = L := by
    rw [← hexpL]; exact Complex.log_exp
      (by simp only [L, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.log_im, mul_one, zero_mul, add_zero,
        zero_add]; linarith)
      (by simp only [L, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.log_im, mul_one, zero_mul, add_zero,
        zero_add]; linarith)
  have hsqrt4c : (2 * ((Real.sqrt (c : ℝ) : ℝ) : ℂ))⁻¹ =
      Complex.exp (-((Real.log (4 * (c : ℝ)) : ℝ) : ℂ) / 2) := by
    rw [show -((Real.log (4 * (c : ℝ)) : ℝ) : ℂ) / 2 =
        ((-(Real.log (4 * (c : ℝ)) / 2) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Real.exp_neg, Real.exp_half, Real.exp_log hc0,
      Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
      Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [Complex.cpow_def_of_ne_zero hα0, hlog, one_div, ← Complex.exp_neg, sqrt_eq_exp hw0,
    show Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) / (2 * ((Real.sqrt (c : ℝ) : ℝ) : ℂ)) =
      Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) * (2 * ((Real.sqrt (c : ℝ) : ℝ) : ℂ))⁻¹ from
      div_eq_mul_inv _ _, hsqrt4c, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; simp only [L]; push_cast; ring

/-- **Exact modular transformation of $\theta_r$ under $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ with
$\gamma_{1,0} > 0$**, proved directly via 1D Gaussian Poisson summation. -/
theorem thetaComp_transform_of_pos {γ : SL(2, ℤ)} (hc : 0 < γ 1 0) (r : ZMod 4) (τ : ℍ) :
    thetaComp r (γ • τ) =
      Complex.sqrt (UpperHalfPlane.denom γ τ) *
        ∑ s : ZMod 4, weilMatrix γ r s * thetaComp s τ := by
  set a := γ 0 0; set b := γ 0 1; set d := γ 1 1; set c := (γ 1 0).toNat
  have hcpos : 0 < c := Int.lt_toNat.mpr hc
  have hcZ : (c : ℤ) = γ 1 0 := Int.toNat_of_nonneg hc.le
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcpos.ne'
  have hdet : a * d - b * (c : ℤ) = 1 := by
    have h := γ.det_coe; rw [Matrix.det_fin_two] at h; rwa [hcZ]
  have hdetC : (a : ℂ) * (d : ℂ) - (b : ℂ) * (c : ℂ) = 1 := by exact_mod_cast hdet
  set w : ℂ := UpperHalfPlane.denom γ τ
  set P : ℂ := Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) / (2 * ((Real.sqrt (c : ℝ) : ℝ) : ℂ))
  have hw_eq : w = (c : ℂ) * (τ : ℂ) + (d : ℂ) := by
    rw [show w = (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) from ModularGroup.denom_apply γ τ, ← hcZ]
    simp [d]
  have hw_im : 0 < w.im := by
    rw [hw_eq, Complex.add_im, Complex.intCast_im, add_zero, Complex.mul_im, Complex.natCast_re,
      Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (Nat.cast_pos.mpr hcpos) τ.im_pos
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_im
  have hγτ : ((γ • τ : ℍ) : ℂ) = (a : ℂ) / (c : ℂ) - 1 / ((c : ℂ) * w) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    change ((a : ℂ) * (τ : ℂ) + (b : ℂ)) / w = _
    have hnum : ((a : ℂ) * (τ : ℂ) + (b : ℂ)) * (c : ℂ) = (a : ℂ) * w - 1 := by
      rw [hw_eq]; linear_combination -hdetC
    calc ((a : ℂ) * (τ : ℂ) + (b : ℂ)) / w
        = (((a : ℂ) * (τ : ℂ) + (b : ℂ)) * (c : ℂ)) / ((c : ℂ) * w) := by
          rw [mul_comm (c : ℂ) w, mul_div_mul_right _ _ hcC]
      _ = ((a : ℂ) * w - 1) / ((c : ℂ) * w) := by rw [hnum]
      _ = (a : ℂ) / (c : ℂ) - 1 / ((c : ℂ) * w) := by field_simp [hcC, hw0]
  let Fk : ℤ → ℂ := fun k ↦
    Complex.exp ((Real.pi : ℂ) * Complex.I * ((r.val : ℂ) + 4 * (k : ℂ)) ^ 2 *
      ((γ • τ : ℍ) : ℂ) / 4)
  have hsum_k : Summable Fk :=
    ((summable_exp_pi_I_int_sq (γ • τ)).comp_injective (i := fun k : ℤ ↦ (r.val : ℤ) + 4 * k)
      (fun x y h ↦ by dsimp at h; omega)).congr fun k ↦ by simp [Fk, Function.comp_apply]
  let eC : Fin c × ℤ ≃ ℤ :=
    { toFun := fun p ↦ (c : ℤ) * p.2 + (p.1.1 : ℤ)
      invFun := fun k ↦ (⟨(k % (c : ℤ)).toNat, by
        have h1 := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hcpos)
        have h2 := Int.emod_nonneg k (Int.natCast_pos.mpr hcpos).ne'; omega⟩, k / (c : ℤ))
      left_inv := fun ⟨⟨l, hl⟩, m⟩ ↦ Prod.ext (Fin.ext <| by
        dsimp only; rw [Int.mul_add_emod_self_left,
          Int.emod_eq_of_lt (Int.natCast_nonneg l) (Int.ofNat_lt.mpr hl), Int.toNat_natCast]) (by
        dsimp only; rw [Int.mul_add_ediv_left _ _ (Int.natCast_pos.mpr hcpos).ne',
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg l) (Int.ofNat_lt.mpr hl), add_zero])
      right_inv := fun k ↦ by
        dsimp only; rw [Int.toNat_of_nonneg (Int.emod_nonneg k (Int.natCast_pos.mpr hcpos).ne'),
          add_comm, Int.emod_add_mul_ediv] }
  have hsplit : thetaComp r (γ • τ) = ∑ l ∈ Finset.range c,
      ep ((a : ℂ) * ((r.val : ℂ) + 4 * (l : ℂ)) ^ 2 / (c : ℂ)) *
      ∑' m : ℤ, ep (-(((r.val : ℂ) + 4 * (l : ℂ)) + 4 * (c : ℂ) * (m : ℂ)) ^ 2 /
        ((c : ℂ) * w)) := by
    have h1 := (eC.summable_iff.mpr hsum_k).tsum_prod'
      (fun l ↦ (eC.summable_iff.mpr hsum_k).prod_factor l)
    calc thetaComp r (γ • τ) = ∑' p : Fin c × ℤ, (Fk ∘ eC) p := (eC.tsum_eq Fk).symm
      _ = ∑ l : Fin c, ∑' m : ℤ, (Fk ∘ eC) (l, m) := by rw [h1, tsum_fintype]
      _ = ∑ l ∈ Finset.range c, ∑' m : ℤ, Fk ((c : ℤ) * m + (l : ℤ)) :=
          Fin.sum_univ_eq_sum_range (fun l : ℕ ↦ ∑' m : ℤ, Fk ((c : ℤ) * m + (l : ℤ))) c
      _ = _ := Finset.sum_congr rfl fun l _ ↦ by
        rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
        dsimp only [Fk]; rw [hγτ, ← ep_add]
        simp only [ep]
        rw [show (Real.pi : ℂ) * Complex.I *
              ((r.val : ℂ) + 4 * (((c : ℤ) * m + (l : ℤ) : ℤ) : ℂ)) ^ 2 *
              ((a : ℂ) / (c : ℂ) - 1 / ((c : ℂ) * w)) / 4 =
            (Real.pi : ℂ) * Complex.I * ((a : ℂ) * ((r.val : ℂ) + 4 * (l : ℂ)) ^ 2 / (c : ℂ) +
              -(((r.val : ℂ) + 4 * (l : ℂ)) + 4 * (c : ℂ) * (m : ℂ)) ^ 2 / ((c : ℂ) * w)) / 4 +
            ((a * m * ((r.val : ℤ) + 4 * (l : ℤ) + 2 * (c : ℤ) * m) : ℤ) : ℂ) *
              (2 * (Real.pi : ℂ) * Complex.I) by
          push_cast; field_simp [hcC, hw0]; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  set α : ℂ := 4 * (c : ℂ) * Complex.I / w
  have hα_re : 0 < α.re := by
    rw [show α = ((4 * (c : ℝ) : ℝ) : ℂ) * (Complex.I * w⁻¹) by simp [α, div_eq_mul_inv, mul_assoc],
      Complex.re_ofReal_mul, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, Complex.inv_im, neg_div, neg_neg]
    exact mul_pos (by positivity) (div_pos hw_im (Complex.normSq_pos.mpr hw0))
  have hpois (l : ℕ) :
      (∑' m : ℤ, ep (-(((r.val : ℂ) + 4 * (l : ℂ)) + 4 * (c : ℂ) * (m : ℂ)) ^ 2 / ((c : ℂ) * w))) =
      Complex.sqrt w * P * ∑' j : ℤ, ep ((-2 * (j : ℂ) * ((r.val : ℂ) + 4 * (l : ℂ)) +
        (d : ℂ) * (j : ℂ) ^ 2) / (c : ℂ)) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ) / 4) := by
    set nl : ℂ := (r.val : ℂ) + 4 * (l : ℂ); set β : ℂ := -Complex.I * nl / w
    have hq := Complex.tsum_exp_neg_quadratic hα_re β
    rw [cpow_half_four_c_I_div hcpos hw_im] at hq
    have hfac := congrArg (fun z ↦ ep (-nl ^ 2 / ((c : ℂ) * w)) * z) hq
    have hlhs : ep (-nl ^ 2 / ((c : ℂ) * w)) *
        ∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) * α * (m : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * β * (m : ℂ)) =
        ∑' m : ℤ, ep (-(nl + 4 * (c : ℂ) * (m : ℂ)) ^ 2 / ((c : ℂ) * w)) := by
      rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
      simp only [ep, ← Complex.exp_add]; congr 1; simp only [α, β]; field_simp [hcC, hw0]; ring
    rw [hlhs, mul_left_comm (ep _), ← tsum_mul_left] at hfac
    rw [hfac]; congr 1; rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
    refine tsum_congr fun j ↦ ?_; simp only [ep, ← Complex.exp_add]; congr 1
    simp only [Equiv.neg_apply, Int.cast_neg, α, β]; rw [hw_eq]
    have hwd : (c : ℂ) * (τ : ℂ) + (d : ℂ) ≠ 0 := hw_eq ▸ hw0
    field_simp [hcC, hwd, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  have hnorm1 (l : ℕ) (j : ℤ) : ‖ep (wq a d c ((r.val : ℤ) + 4 * (l : ℤ)) j)‖ = 1 := by
    rw [show wq a d c ((r.val : ℤ) + 4 * (l : ℤ)) j =
        ((((a : ℝ) * ((r.val : ℝ) + 4 * (l : ℝ)) ^ 2 - 2 * (j : ℝ) * ((r.val : ℝ) + 4 * (l : ℝ)) +
          (d : ℝ) * (j : ℝ) ^ 2) / (c : ℝ) : ℝ) : ℂ) by simp only [wq]; push_cast; ring]
    exact norm_ep_real _
  have hsum_j (l : ℕ) : Summable (fun j : ℤ ↦ ep (wq a d c ((r.val : ℤ) + 4 * (l : ℤ)) j) *
      Complex.exp ((Real.pi : ℂ) * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ) / 4)) :=
    Summable.of_norm_bounded (summable_exp_pi_I_int_sq τ).norm fun j ↦ by
      rw [norm_mul, hnorm1, one_mul]
  let Fj : ℤ → ℂ := fun j ↦ weilGaussSum a d c (r.val : ℤ) j *
    Complex.exp ((Real.pi : ℂ) * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ) / 4)
  have hrearr : thetaComp r (γ • τ) = Complex.sqrt w * P * ∑' j : ℤ, Fj j := by
    rw [hsplit]; simp_rw [hpois]
    have h1 : ∀ l ∈ Finset.range c, ep ((a : ℂ) * ((r.val : ℂ) + 4 * (l : ℂ)) ^ 2 / (c : ℂ)) *
        (Complex.sqrt w * P * ∑' j : ℤ, ep ((-2 * (j : ℂ) * ((r.val : ℂ) + 4 * (l : ℂ)) +
          (d : ℂ) * (j : ℂ) ^ 2) / (c : ℂ)) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ) / 4)) =
        Complex.sqrt w * P * ∑' j : ℤ, ep (wq a d c ((r.val : ℤ) + 4 * (l : ℤ)) j) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ) / 4) := fun l _ ↦ by
      rw [mul_left_comm, ← tsum_mul_left]; congr 1; refine tsum_congr fun j ↦ ?_
      rw [← mul_assoc, ← ep_add]; congr 2; simp only [wq]; push_cast; ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← Summable.tsum_finsetSum (fun l _ ↦ hsum_j l)]
    exact congrArg _ (tsum_congr fun j ↦ by simp only [Fj, weilGaussSum_eq_ep, Finset.sum_mul])
  have hsum_G : Summable Fj := Summable.of_norm_bounded
    ((summable_exp_pi_I_int_sq τ).norm.mul_left (c : ℝ)) fun j ↦ by
      rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [weilGaussSum_eq_ep]
      exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun l _ ↦ (hnorm1 l j).le).trans (by simp)
  let e4 : ZMod 4 × ℤ ≃ ℤ :=
    { toFun := fun p ↦ (p.1.val : ℤ) + 4 * p.2
      invFun := fun j ↦ ((j : ZMod 4), j / 4)
      left_inv := fun ⟨s, m⟩ ↦ Prod.ext (by simp [show (4 : ZMod 4) = 0 by decide])
        (by dsimp only; have := s.val_lt; omega)
      right_inv := fun j ↦ by
        dsimp only; have hnn := Int.emod_nonneg j (by decide : (4 : ℤ) ≠ 0)
        have hlt := Int.emod_lt_of_pos j (by decide : (0 : ℤ) < 4)
        obtain ⟨k, hk⟩ : ((4 : ℕ) : ℤ) ∣ (j - ((j : ZMod 4).val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
        have hmod : ((j : ZMod 4).val : ℤ) = j % 4 := by
          have := (j : ZMod 4).val_lt; push_cast at hk; omega
        rw [hmod, Int.emod_add_mul_ediv] }
  have h2 := (e4.summable_iff.mpr hsum_G).tsum_prod'
    (fun s ↦ (e4.summable_iff.mpr hsum_G).prod_factor s)
  rw [hrearr, ← e4.tsum_eq Fj, show (∑' p : ZMod 4 × ℤ, Fj (e4 p)) =
      ∑' p : ZMod 4 × ℤ, (Fj ∘ e4) p from rfl, h2, tsum_fintype, mul_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [weilMatrix, hc, ↓reduceIte, mul_assoc, Function.comp_apply, Fj, e4, Equiv.coe_fn_mk]
  congr 1; rw [thetaComp, ← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
  rw [weilGaussSum_add_four_right hcpos hdet]; congr 2; push_cast; ring

/-- $S$-transformation of the unary theta vector. -/
theorem thetaComp_S (r : ZMod 4) (τ : ℍ) :
    thetaComp r (ModularGroup.S • τ) =
      Complex.sqrt (τ : ℂ) * ∑ s : ZMod 4, weilMatrix ModularGroup.S r s * thetaComp s τ := by
  have h := thetaComp_transform_of_pos (γ := ModularGroup.S) (by simp [ModularGroup.S]) r τ
  rwa [ModularGroup.denom_apply, show (ModularGroup.S 1 0 : ℂ) * (τ : ℂ) +
    (ModularGroup.S 1 1 : ℂ) = (τ : ℂ) by simp [ModularGroup.S]] at h

private lemma neg_one_sl_smul (τ : ℍ) : (-1 : SL(2, ℤ)) • τ = τ := by
  ext; rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp

/-- Full $\mathrm{SL}_2(\mathbb{Z})$ transformation law for the unary theta vector. -/
theorem thetaComp_transform (γ : SL(2, ℤ)) (r : ZMod 4) (τ : ℍ) :
    thetaComp r (γ • τ) =
      Complex.sqrt (UpperHalfPlane.denom γ τ) *
        ∑ s : ZMod 4, weilMatrix γ r s * thetaComp s τ := by
  by_cases hpos : 0 < γ 1 0
  · exact thetaComp_transform_of_pos hpos r τ
  · by_cases hzero : γ 1 0 = 0
    · have hdet : γ 0 0 * γ 1 1 = 1 := by
        have h := γ.det_coe; rw [Matrix.det_fin_two] at h
        change γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 at h; rw [hzero, mul_zero, sub_zero] at h; exact h
      rcases (Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr ⟨γ 0 0, by linarith⟩) :
          γ 1 1 = 1 ∨ γ 1 1 = -1) with hd | hd
      · have ha : γ 0 0 = 1 := by nlinarith
        have hγτ : γ • τ = (ModularGroup.T ^ (γ 0 1)) • τ := by
          ext; rw [UpperHalfPlane.coe_specialLinearGroup_apply, ModularGroup.coe_T_zpow_smul_eq]
          simp [ha, hzero, hd]
        rw [hγτ, show UpperHalfPlane.denom γ τ = 1 by simp [ModularGroup.denom_apply, hzero, hd],
          Complex.sqrt_one, one_mul, thetaComp_T_zpow]
        simp only [weilMatrix, hzero, lt_irrefl, hd, ↓reduceIte, ite_mul, zero_mul]
        rw [Finset.sum_eq_single r (fun s _ hs ↦ by simp [hs.symm]) (by simp)]; simp
      · have ha : γ 0 0 = -1 := by nlinarith
        have hγτ : γ • τ = (ModularGroup.T ^ (-(γ 0 1))) • τ := by
          ext; rw [UpperHalfPlane.coe_specialLinearGroup_apply, ModularGroup.coe_T_zpow_smul_eq]
          simp [ha, hzero, hd]; ring
        have hdne : γ 1 1 ≠ 1 := by rw [hd]; decide
        rw [hγτ, show UpperHalfPlane.denom γ τ = -1 by simp [ModularGroup.denom_apply, hzero, hd],
          Complex.sqrt_neg_one, thetaComp_T_zpow]
        simp only [weilMatrix, hzero, lt_irrefl, hdne, ↓reduceIte, ite_mul, zero_mul]
        rw [Finset.sum_eq_single (-r) (fun s _ hs ↦ by
            have : r ≠ -s := fun h ↦ hs (by rw [h, neg_neg]); simp [this]) (by simp)]
        simp only [neg_neg, ↓reduceIte, thetaComp_neg, Int.cast_neg]
        have : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
        linear_combination -(Complex.exp ((Real.pi : ℂ) * Complex.I * -(γ 0 1 : ℂ) *
          (r.val : ℂ) ^ 2 / 4) * thetaComp r τ) * this
    · have hneg : γ 1 0 < 0 := by omega
      set γ' : SL(2, ℤ) := -γ
      have hpos' : 0 < γ' 1 0 := by change 0 < -γ 1 0; omega
      have hsmul : γ • τ = γ' • τ := by
        rw [show γ = (-1 : SL(2, ℤ)) * γ' by ext i j; simp [γ'], mul_smul, neg_one_sl_smul]
      set w : ℂ := UpperHalfPlane.denom γ' τ
      have hden_neg : UpperHalfPlane.denom γ τ = -w := by
        simp [w, γ', ModularGroup.denom_apply]; ring
      have hw_im : 0 < w.im := by
        have hwdef : w = (γ' 1 0 : ℂ) * (τ : ℂ) + (γ' 1 1 : ℂ) := ModularGroup.denom_apply γ' τ
        rw [hwdef, Complex.add_im, Complex.intCast_im, add_zero, Complex.mul_im, Complex.intCast_re,
          Complex.intCast_im, zero_mul, add_zero]
        exact mul_pos (Int.cast_pos.mpr hpos') τ.im_pos
      have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_im
      obtain ⟨harg_pos, harg_lt⟩ := arg_pos_and_lt_pi hw_im
      have hsqrt_neg : Complex.sqrt (-w) = -Complex.I * Complex.sqrt w := by
        have hlog : Complex.log (-w) = Complex.log w - (Real.pi : ℂ) * Complex.I := by
          have hexp : Complex.exp (Complex.log w - (Real.pi : ℂ) * Complex.I) = -w := by
            rw [Complex.exp_sub, Complex.exp_log hw0, Complex.exp_pi_mul_I, div_neg, div_one]
          rw [← hexp]; exact Complex.log_exp
            (by simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, Complex.log_im, mul_one, zero_mul, add_zero]; linarith)
            (by simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, Complex.log_im, mul_one, zero_mul, add_zero]; linarith)
        rw [sqrt_eq_exp (neg_ne_zero.mpr hw0), sqrt_eq_exp hw0, hlog, sub_div, Complex.exp_sub,
          show (Real.pi : ℂ) * Complex.I / 2 = (Real.pi / 2 : ℂ) * Complex.I by ring,
          Complex.exp_pi_div_two_mul_I, div_eq_mul_inv, inv_I, mul_comm]
      rw [hsmul, thetaComp_transform_of_pos hpos' r τ, hden_neg, hsqrt_neg]
      simp_rw [weilMatrix_of_neg hneg, mul_assoc, ← Finset.mul_sum]
      have hII : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
      have hsum_neg : ∑ s : ZMod 4, weilMatrix γ' r (-s) * thetaComp s τ =
          ∑ s : ZMod 4, weilMatrix γ' r s * thetaComp s τ := by
        rw [← Equiv.sum_comp (Equiv.neg (ZMod 4))]
        exact Finset.sum_congr rfl fun s _ ↦ by simp [thetaComp_neg]
      rw [show weilMatrix (-γ) = weilMatrix γ' from rfl, hsum_neg]
      linear_combination -(Complex.sqrt w * ∑ s : ZMod 4, weilMatrix γ' r s * thetaComp s τ) * hII

end

end Papers.arxiv_2607_19427
