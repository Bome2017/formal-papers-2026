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

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2601_22140.Defs
public import Papers.arxiv_2601_22140.Operators
public import Papers.arxiv_2601_22140.KMSOperators
public import Papers.arxiv_2601_22140.QuantumAction

import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Non-Linear Schwinger–Keldysh $(r, a)$ Algebra and Taylor Jets

Formalizes the $(r, a)$ product algebra and non-linear field jet calculus $F(f)_{r,a}$ from
Sec. 3.2 of `arXiv:2601.22140v1` (`main.tex:823–855` and `eq (1016–1040)` Taylor remainders).

## Main declarations

* `raZero`, `raAdd`, `raSmul`, `raMul`, `raMap`, `raSum`, `kmsFormal_raMul`,
  `kmsFormal_raMap_D_op`: $(r, a)$ product algebra (`eq (837–841)`) and KMS homomorphicity
  (`eq (844–853)`).
* `FormalJet`, `jetEval`, `jetToRA`, `jetMul`, `jetToRA_mul`: non-linear Taylor jet expansion
  (`eq (824–834)`) and Leibniz product rule.
* `polyJet`, `polyToRA`, `polyToRA_kms`: polynomial evaluation, contour equivalence, and
  polynomial KMS equivariance.
* `jetTail4R`, `jetTail4A`, `jetToRA_r_trunc4`, `jetToRA_a_trunc4`: exact $\hbar^4 B_a^4$ and
  $\hbar^4 B_a^5$ Taylor remainders.
-/

namespace Papers.arxiv_2601_22140

open Complex PowerSeries
open scoped Nat

section RAAlgebraAndJets

@[expose] public section

/-- Zero pair in `RAFieldPair (FormalField d)`. -/
def raZero {d : ℕ} : RAFieldPair (FormalField d) :=
  ⟨0, 0⟩

/-- Componentwise addition on `RAFieldPair (FormalField d)`. -/
noncomputable def raAdd {d : ℕ} (p q : RAFieldPair (FormalField d)) : RAFieldPair (FormalField d) :=
  ⟨p.r + q.r, p.a + q.a⟩

/-- Componentwise `ℂ`-scalar multiplication on `RAFieldPair (FormalField d)`. -/
noncomputable def raSmul {d : ℕ} (c : ℂ) (p : RAFieldPair (FormalField d)) :
    RAFieldPair (FormalField d) :=
  ⟨c • p.r, c • p.a⟩

/-- Schwinger–Keldysh $(r, a)$ product (`eq (837–841)`):
`(F * G)_r = F_r G_r + (ħ^2 / 4) F_a G_a` and `(F * G)_a = F_r G_a + F_a G_r`. -/
noncomputable def raMul {d : ℕ} (p q : RAFieldPair (FormalField d)) :
    RAFieldPair (FormalField d) where
  r := p.r * q.r + (1 / 4 : ℂ) • (hbar d * hbar d * (p.a * q.a))
  a := p.r * q.a + p.a * q.r

/-- Apply a linear operator `L` componentwise to an `(r, a)` pair. -/
def raMap {d : ℕ} (L : FormalField d →ₗ[ℂ] FormalField d)
    (p : RAFieldPair (FormalField d)) : RAFieldPair (FormalField d) :=
  ⟨L p.r, L p.a⟩

/-- Finite sum of `RAFieldPair (FormalField d)`. -/
def raSum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → RAFieldPair (FormalField d)) :
    RAFieldPair (FormalField d) :=
  ⟨∑ i ∈ s, (f i).r, ∑ i ∈ s, (f i).a⟩

/-- Taylor jet $k \mapsto F^{(k)}(f_r)$ at a background average field $f_r$. -/
abbrev FormalJet (d : ℕ) := ℕ → FormalField d

/-- Single-contour exponential Taylor sum $\sum_{m=0}^\infty \frac{(s\hbar f_a)^m}{m!} F^{(m)}$
at shift parameter $s \in \mathbb{C}$ ($s = \tfrac{1}{2}$ for contour 1, $-\tfrac{1}{2}$ for 2). -/
noncomputable def jetEval (s : ℂ) {d : ℕ} (fa : FormalField d) (F : FormalJet d) :
    FormalField d :=
  PowerSeries.mk fun n ↦
    ∑ m ∈ Finset.range (n + 1),
      (s ^ m / (m ! : ℂ)) • PowerSeries.coeff (n - m) (fa ^ m * F m)

/-- Non-linear $(r, a)$-pair $F(f)_{r,a}$ from a Taylor jet (`eq (824–834)`). -/
noncomputable def jetToRA {d : ℕ} (fa : FormalField d) (F : FormalJet d) :
    RAFieldPair (FormalField d) where
  r := PowerSeries.mk fun n ↦
    ∑ k ∈ Finset.range (n / 2 + 1),
      (1 / ((2 * k)! : ℂ) * (1 / 2 : ℂ) ^ (2 * k)) •
        PowerSeries.coeff (n - 2 * k) (fa ^ (2 * k) * F (2 * k))
  a := PowerSeries.mk fun n ↦
    ∑ k ∈ Finset.range (n / 2 + 1),
      (1 / ((2 * k + 1)! : ℂ) * (1 / 2 : ℂ) ^ (2 * k)) •
        PowerSeries.coeff (n - 2 * k) (fa ^ (2 * k + 1) * F (2 * k + 1))

/-- Leibniz product of two formal Taylor jets:
$(FG)^{(m)} = \sum_j \binom{m}{j} F^{(j)} G^{(m-j)}$. -/
noncomputable def jetMul {d : ℕ} (F G : FormalJet d) : FormalJet d :=
  fun m ↦ ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℂ) • (F j * G (m - j))

/-- Taylor jet of a polynomial `p : Polynomial ℂ` evaluated at `fr : FormalField d`. -/
noncomputable def polyJet {d : ℕ} (p : Polynomial ℂ) (fr : FormalField d) : FormalJet d :=
  fun k ↦ Polynomial.aeval fr (Polynomial.derivative^[k] p)

/-- Exact non-linear $(r, a)$-pair for a polynomial `p : Polynomial ℂ` evaluated on `f`. -/
noncomputable def polyToRA {d : ℕ} (p : Polynomial ℂ) (f : RAFieldPair (FormalField d)) :
    RAFieldPair (FormalField d) :=
  jetToRA f.a (polyJet p f.r)

/-- Remainder factor beyond order $\hbar^4 B_a^4$ in `(jetToRA fa F).r`. -/
noncomputable def jetTail4R {d : ℕ} (fa : FormalField d) (F : FormalJet d) : FormalField d :=
  PowerSeries.mk fun n ↦
    ∑ j ∈ Finset.range (n / 2 + 1),
      (1 / ((2 * (j + 2))! : ℂ) * (1 / 2 : ℂ) ^ (2 * (j + 2))) •
        PowerSeries.coeff (n - 2 * j) (fa ^ (2 * j) * F (2 * j + 4))

/-- Remainder factor beyond order $\hbar^4 B_a^5$ in `(jetToRA fa F).a`. -/
noncomputable def jetTail4A {d : ℕ} (fa : FormalField d) (F : FormalJet d) : FormalField d :=
  PowerSeries.mk fun n ↦
    ∑ j ∈ Finset.range (n / 2 + 1),
      (1 / ((2 * (j + 2) + 1)! : ℂ) * (1 / 2 : ℂ) ^ (2 * (j + 2))) •
        PowerSeries.coeff (n - 2 * j) (fa ^ (2 * j) * F (2 * j + 5))

end

public section

@[simp]
theorem raZero_r {d : ℕ} : (raZero : RAFieldPair (FormalField d)).r = 0 := rfl

@[simp]
theorem raZero_a {d : ℕ} : (raZero : RAFieldPair (FormalField d)).a = 0 := rfl

@[simp]
theorem raAdd_r {d : ℕ} (p q : RAFieldPair (FormalField d)) :
    (raAdd p q).r = p.r + q.r := rfl

@[simp]
theorem raAdd_a {d : ℕ} (p q : RAFieldPair (FormalField d)) :
    (raAdd p q).a = p.a + q.a := rfl

@[simp]
theorem raSmul_r {d : ℕ} (c : ℂ) (p : RAFieldPair (FormalField d)) :
    (raSmul c p).r = c • p.r := rfl

@[simp]
theorem raSmul_a {d : ℕ} (c : ℂ) (p : RAFieldPair (FormalField d)) :
    (raSmul c p).a = c • p.a := rfl

@[simp]
theorem raMul_r {d : ℕ} (p q : RAFieldPair (FormalField d)) :
    (raMul p q).r = p.r * q.r + (1 / 4 : ℂ) • (hbar d * hbar d * (p.a * q.a)) := rfl

@[simp]
theorem raMul_a {d : ℕ} (p q : RAFieldPair (FormalField d)) :
    (raMul p q).a = p.r * q.a + p.a * q.r := rfl

@[simp]
theorem raMap_r {d : ℕ} (L : FormalField d →ₗ[ℂ] FormalField d)
    (p : RAFieldPair (FormalField d)) : (raMap L p).r = L p.r := rfl

@[simp]
theorem raMap_a {d : ℕ} (L : FormalField d →ₗ[ℂ] FormalField d)
    (p : RAFieldPair (FormalField d)) : (raMap L p).a = L p.a := rfl

@[simp]
theorem raSum_r {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → RAFieldPair (FormalField d)) :
    (raSum s f).r = ∑ i ∈ s, (f i).r := rfl

@[simp]
theorem raSum_a {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → RAFieldPair (FormalField d)) :
    (raSum s f).a = ∑ i ∈ s, (f i).a := rfl

theorem raMul_comm {d : ℕ} (p q : RAFieldPair (FormalField d)) :
    raMul p q = raMul q p := by
  refine RAFieldPair.ext ?_ ?_
  · simp only [raMul_r]; rw [mul_comm p.r q.r, mul_comm p.a q.a]
  · simp only [raMul_a]; ring

theorem raMul_add {d : ℕ} (p q₁ q₂ : RAFieldPair (FormalField d)) :
    raMul p (raAdd q₁ q₂) = raAdd (raMul p q₁) (raMul p q₂) := by
  refine RAFieldPair.ext ?_ ?_
  · simp only [raMul_r, raAdd_r, raAdd_a, mul_add, smul_add]; abel
  · simp only [raMul_a, raAdd_r, raAdd_a, mul_add]; abel

theorem raMul_smul {d : ℕ} (c : ℂ) (p q : RAFieldPair (FormalField d)) :
    raMul (raSmul c p) q = raSmul c (raMul p q) := by
  refine RAFieldPair.ext ?_ ?_
  · simp only [raMul_r, raSmul_r, raSmul_a, smul_mul_assoc, mul_smul_comm, smul_add, smul_comm c]
  · simp only [raMul_a, raSmul_r, raSmul_a, smul_mul_assoc, smul_add]

theorem L2_op_add_left {d : ℕ} (β : ℂ) (p₁ p₂ q : RAFieldPair (FormalField d)) :
    L2_op β (raAdd p₁ p₂) q = L2_op β p₁ q + L2_op β p₂ q := by
  simp only [L2_op_def, raAdd_r, raAdd_a, map_add, add_mul, mul_add, smul_add]
  abel

theorem L2_op_add_right {d : ℕ} (β : ℂ) (p q₁ q₂ : RAFieldPair (FormalField d)) :
    L2_op β p (raAdd q₁ q₂) = L2_op β p q₁ + L2_op β p q₂ := by
  simp only [L2_op_def, raAdd_r, raAdd_a, map_add, mul_add, add_mul, smul_add]
  abel

theorem L2_op_smul_left {d : ℕ} (β c : ℂ) (p q : RAFieldPair (FormalField d)) :
    L2_op β (raSmul c p) q = c • L2_op β p q := by
  simp only [L2_op_def, raSmul_r, raSmul_a, map_smul, smul_mul_assoc, mul_smul_comm,
    smul_sub, smul_add, smul_comm c Complex.I]

theorem L2_op_smul_right {d : ℕ} (β c : ℂ) (p q : RAFieldPair (FormalField d)) :
    L2_op β p (raSmul c q) = c • L2_op β p q := by
  simp only [L2_op_def, raSmul_r, raSmul_a, map_smul, smul_mul_assoc, mul_smul_comm,
    smul_sub, smul_add, smul_comm c Complex.I]

theorem L2_op_sum_right {d : ℕ} {ι : Type*} (s : Finset ι) (β : ℂ)
    (p : RAFieldPair (FormalField d)) (f : ι → RAFieldPair (FormalField d)) :
    L2_op β p (raSum s f) = ∑ i ∈ s, L2_op β p (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [L2_op_def, raSum]
  | insert i s hi ih =>
    have hsum : raSum (insert i s) f = raAdd (f i) (raSum s f) := by
      refine RAFieldPair.ext ?_ ?_ <;>
        simp [raSum, raAdd, Finset.sum_insert hi]
    rw [hsum, L2_op_add_right, ih, Finset.sum_insert hi]

theorem kmsFormal_raAdd {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ)
    (p q : RAFieldPair (FormalField d)) :
    kmsFormal θ β (raAdd p q) = raAdd (kmsFormal θ β p) (kmsFormal θ β q) := by
  refine RAFieldPair.ext ?_ ?_ <;>
    simp only [kmsFormal_r, kmsFormal_a, kmsFormalR_def, kmsFormalA_def, raAdd_r, raAdd_a,
      map_add, smul_add, mul_add] <;>
    abel

theorem kmsFormal_raSmul {d : ℕ} (θ : KMSDiscreteOp d) (β c : ℂ)
    (p : RAFieldPair (FormalField d)) :
    kmsFormal θ β (raSmul c p) = raSmul c (kmsFormal θ β p) := by
  refine RAFieldPair.ext ?_ ?_ <;>
    simp only [kmsFormal_r, kmsFormal_a, kmsFormalR_def, kmsFormalA_def, raSmul_r, raSmul_a,
      map_add, map_smul, mul_smul_comm, smul_add, smul_smul, mul_comm c]

theorem kmsFormal_raMap_D_op {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ)
    (p : RAFieldPair (FormalField d)) :
    kmsFormal θ β (raMap (D_op β) p) = raMap (D_op β) (kmsFormal θ β p) := by
  refine RAFieldPair.ext ?_ ?_
  · simp only [kmsFormal_r, kmsFormalR_def, raMap_r, raMap_a, map_add, map_smul, map_mul,
      θ.lift_D_op, θ.lift_hbar, sfC_comp_D_op]
    have hS : sfS β (D_op β p.a) = D_op β (sfS β p.a) := by
      rw [sfS_comp_D_op, D_op_comp_sfS]
    have hD : D_op β (hbar d * θ.lift (sfS β p.a)) = hbar d * D_op β (θ.lift (sfS β p.a)) := by
      rw [D_op_def, evalDtSeries_hbar_mul_comm, ← D_op_def]
    rw [hS, θ.lift_D_op, hD]
  · simp only [kmsFormal_a, kmsFormalA_def, raMap_r, raMap_a, map_add, map_smul, θ.lift_D_op,
      sfC_comp_D_op, sfSinDiv_comp_D_op]

private lemma smul_eq_re_im_algebraMap_jet {d : ℕ} (c : ℂ) (x : FormalField d) :
    c • x = algebraMap ℂ (FormalField d) (c.re : ℂ) * x +
      algebraMap ℂ (FormalField d) (c.im : ℂ) *
        (algebraMap ℂ (FormalField d) Complex.I * x) := by
  rw [Algebra.smul_def]
  nth_rw 1 [← Complex.re_add_im c]
  rw [map_add, map_mul, add_mul, mul_assoc]

private lemma formalField_four_smul_cancel {d : ℕ} {u v : FormalField d}
    (h : (4 : ℂ) • u = (4 : ℂ) • v) : u = v := by
  have h' := congrArg ((1 / 4 : ℂ) • ·) h
  simpa [smul_smul] using h'

private lemma complex_two_re : (2 : ℂ).re = 2 := by simp
private lemma complex_two_im : (2 : ℂ).im = 0 := by simp
private lemma complex_four_re : (4 : ℂ).re = 4 := by simp
private lemma complex_four_im : (4 : ℂ).im = 0 := by simp

/-- KMS transformation commutes with the $(r, a)$ product `raMul` (`eq (837–853)`). -/
theorem kmsFormal_raMul {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ)
    (p q : RAFieldPair (FormalField d)) :
    kmsFormal θ β (raMul p q) = raMul (kmsFormal θ β p) (kmsFormal θ β q) := by
  refine RAFieldPair.ext ?_ ?_
  · rw [kmsFormal_r, kmsFormalR_def, raMul_r]
    simp only [raMul_r, kmsFormal_r, kmsFormal_a, kmsFormalR_def, kmsFormalA_def]
    rw [show (θ.lift (sfC β p.r + (Complex.I / 2) • (hbar d * sfS β p.a))) *
          (θ.lift (sfC β q.r + (Complex.I / 2) • (hbar d * sfS β q.a))) +
        (1 / 4 : ℂ) • (hbar d * hbar d *
          ((θ.lift (sfC β p.a + (2 * Complex.I) • sfSinDiv β p.r)) *
            (θ.lift (sfC β q.a + (2 * Complex.I) • sfSinDiv β q.r)))) =
        θ.lift ((sfC β p.r + (Complex.I / 2) • (hbar d * sfS β p.a)) *
          (sfC β q.r + (Complex.I / 2) • (hbar d * sfS β q.a)) +
          (1 / 4 : ℂ) • (hbar d * hbar d *
            ((sfC β p.a + (2 * Complex.I) • sfSinDiv β p.r) *
              (sfC β q.a + (2 * Complex.I) • sfSinDiv β q.r)))) by
      simp only [map_add, map_mul, map_smul, θ.lift_hbar]]
    congr 1
    rw [raMul_a, mul_assoc (hbar d) (hbar d) (p.a * q.a), map_add, map_add, map_smul,
      sfC_hbar_mul, sfC_hbar_mul, sfC_mul, sfC_mul, sfS_mul, sfS_mul]
    rw [show hbar d * hbar d *
          ((sfC β p.a + (2 * Complex.I) • sfSinDiv β p.r) *
            (sfC β q.a + (2 * Complex.I) • sfSinDiv β q.r)) =
        (hbar d * sfC β p.a + (2 * Complex.I) • sfS β p.r) *
          (hbar d * sfC β q.a + (2 * Complex.I) • sfS β q.r) by
      calc hbar d * hbar d *
            ((sfC β p.a + (2 * Complex.I) • sfSinDiv β p.r) *
              (sfC β q.a + (2 * Complex.I) • sfSinDiv β q.r))
          = (hbar d * (sfC β p.a + (2 * Complex.I) • sfSinDiv β p.r)) *
              (hbar d * (sfC β q.a + (2 * Complex.I) • sfSinDiv β q.r)) := by ring
        _ = (hbar d * sfC β p.a + (2 * Complex.I) • sfS β p.r) *
              (hbar d * sfC β q.a + (2 * Complex.I) • sfS β q.r) := by
          simp only [mul_add, mul_smul_comm, hbar_mul_sfSinDiv]]
    refine formalField_four_smul_cancel ?_
    simp only [add_mul, mul_add, mul_sub, smul_add, smul_sub,
      smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    have h4_14 : (4 : ℂ) * (1 / 4 : ℂ) = 1 := by norm_num
    have h4_i2 : (4 : ℂ) * (Complex.I / 2) = 2 * Complex.I := by ring
    have h4_i2_i2 : (4 : ℂ) * (Complex.I / 2 * (Complex.I / 2)) = -1 := by
      calc (4 : ℂ) * (Complex.I / 2 * (Complex.I / 2)) = Complex.I * Complex.I := by ring
        _ = -1 := by rw [← sq, Complex.I_sq]
    have h4_14_2i : (4 : ℂ) * (1 / 4 * (2 * Complex.I)) = 2 * Complex.I := by ring
    have h4_14_2i_2i : (4 : ℂ) * (1 / 4 * (2 * (Complex.I * (2 * Complex.I)))) = -4 := by
      calc (4 : ℂ) * (1 / 4 * (2 * (Complex.I * (2 * Complex.I)))) =
          4 * (Complex.I * Complex.I) := by ring
        _ = -4 := by rw [← sq, Complex.I_sq]; norm_num
    rw [h4_14, h4_i2, h4_i2_i2, h4_14_2i, h4_14_2i_2i]
    simp only [Algebra.smul_def, map_neg, map_one, map_mul, map_ofNat]
    ring
  · refine hbar_mul_injective ?_
    rw [kmsFormal_a, kmsFormalA_def, raMul_a, raMul_r]
    rw [show hbar d * θ.lift (sfC β (p.r * q.a + p.a * q.r) +
          (2 * Complex.I) • sfSinDiv β (p.r * q.r +
            (1 / 4 : ℂ) • (hbar d * hbar d * (p.a * q.a)))) =
        θ.lift (hbar d * (sfC β (p.r * q.a + p.a * q.r) +
          (2 * Complex.I) • sfSinDiv β (p.r * q.r +
            (1 / 4 : ℂ) • (hbar d * hbar d * (p.a * q.a))))) by
      simp only [map_mul, θ.lift_hbar]]
    simp only [raMul_a, kmsFormal_r, kmsFormal_a, kmsFormalR_def, kmsFormalA_def]
    rw [show hbar d * ((θ.lift (sfC β p.r + (Complex.I / 2) • (hbar d * sfS β p.a))) *
          (θ.lift (sfC β q.a + (2 * Complex.I) • sfSinDiv β q.r)) +
          (θ.lift (sfC β p.a + (2 * Complex.I) • sfSinDiv β p.r)) *
            (θ.lift (sfC β q.r + (Complex.I / 2) • (hbar d * sfS β q.a)))) =
        θ.lift (hbar d * ((sfC β p.r + (Complex.I / 2) • (hbar d * sfS β p.a)) *
          (sfC β q.a + (2 * Complex.I) • sfSinDiv β q.r) +
          (sfC β p.a + (2 * Complex.I) • sfSinDiv β p.r) *
            (sfC β q.r + (Complex.I / 2) • (hbar d * sfS β q.a)))) by
      simp only [map_add, map_mul, map_smul, θ.lift_hbar]]
    congr 1
    rw [show hbar d *
          ((sfC β p.r + (Complex.I / 2) • (hbar d * sfS β p.a)) *
            (sfC β q.a + (2 * Complex.I) • sfSinDiv β q.r) +
            (sfC β p.a + (2 * Complex.I) • sfSinDiv β p.r) *
              (sfC β q.r + (Complex.I / 2) • (hbar d * sfS β q.a))) =
        (sfC β p.r + (Complex.I / 2) • (hbar d * sfS β p.a)) *
          (hbar d * sfC β q.a + (2 * Complex.I) • sfS β q.r) +
          (hbar d * sfC β p.a + (2 * Complex.I) • sfS β p.r) *
            (sfC β q.r + (Complex.I / 2) • (hbar d * sfS β q.a)) by
      calc hbar d *
            ((sfC β p.r + (Complex.I / 2) • (hbar d * sfS β p.a)) *
              (sfC β q.a + (2 * Complex.I) • sfSinDiv β q.r) +
              (sfC β p.a + (2 * Complex.I) • sfSinDiv β p.r) *
                (sfC β q.r + (Complex.I / 2) • (hbar d * sfS β q.a)))
          = (sfC β p.r + (Complex.I / 2) • (hbar d * sfS β p.a)) *
              (hbar d * (sfC β q.a + (2 * Complex.I) • sfSinDiv β q.r)) +
            (hbar d * (sfC β p.a + (2 * Complex.I) • sfSinDiv β p.r)) *
              (sfC β q.r + (Complex.I / 2) • (hbar d * sfS β q.a)) := by ring
        _ = _ := by simp only [mul_add, mul_smul_comm, hbar_mul_sfSinDiv]]
    rw [mul_add (hbar d), mul_smul_comm, hbar_mul_sfSinDiv,
      mul_assoc (hbar d) (hbar d) (p.a * q.a), map_add, map_add, map_smul,
      sfS_hbar_mul, sfS_hbar_mul]
    simp only [sfC_mul, sfS_mul]
    refine formalField_four_smul_cancel ?_
    simp only [add_mul, mul_add, mul_sub, smul_add, smul_sub,
      smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    have h4_2i : (4 : ℂ) * (2 * Complex.I) = 8 * Complex.I := by ring
    have h4_2i_14 : (4 : ℂ) * (2 * (Complex.I * (1 / 4 : ℂ))) = 2 * Complex.I := by ring
    have h4_i2 : (4 : ℂ) * (Complex.I / 2) = 2 * Complex.I := by ring
    have h4_2i_i2 : (4 : ℂ) * (2 * (Complex.I * (Complex.I / 2))) = -4 := by
      calc (4 : ℂ) * (2 * (Complex.I * (Complex.I / 2))) = 4 * (Complex.I * Complex.I) := by ring
        _ = -4 := by rw [← sq, Complex.I_sq]; norm_num
    have h4_i2_2i : (4 : ℂ) * (Complex.I / 2 * (2 * Complex.I)) = -4 := by
      calc (4 : ℂ) * (Complex.I / 2 * (2 * Complex.I)) = 4 * (Complex.I * Complex.I) := by ring
        _ = -4 := by rw [← sq, Complex.I_sq]; norm_num
    rw [h4_2i, h4_2i_14, h4_i2, h4_2i_i2, h4_i2_2i]
    simp only [Algebra.smul_def, map_neg, map_mul, map_ofNat]
    ring

theorem jetEval_add (s : ℂ) {d : ℕ} (fa : FormalField d) (F G : FormalJet d) :
    jetEval s fa (fun m ↦ F m + G m) = jetEval s fa F + jetEval s fa G := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [jetEval, map_add, PowerSeries.coeff_mk, mul_add, smul_add, Finset.sum_add_distrib]

theorem jetEval_smul (s c : ℂ) {d : ℕ} (fa : FormalField d) (F : FormalJet d) :
    jetEval s fa (fun m ↦ c • F m) = c • jetEval s fa F := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [jetEval, PowerSeries.coeff_mk, PowerSeries.coeff_smul, mul_smul_comm,
    smul_smul, Finset.smul_sum, mul_comm c]

theorem jetEval_mul (s : ℂ) {d : ℕ} (fa : FormalField d) (F G : FormalJet d) :
    jetEval s fa (jetMul F G) = jetEval s fa F * jetEval s fa G := by
  refine PowerSeries.ext fun n ↦ ?_
  let term : ℕ → ℕ → ℕ → ℕ → SmoothField d := fun _ a b r ↦
    (s ^ a / (a ! : ℂ) * (s ^ b / (b ! : ℂ))) •
      PowerSeries.coeff r (fa ^ a * F a) *
        PowerSeries.coeff (n - (a + b) - r) (fa ^ b * G b)
  have hLHS :
      ∑ m ∈ Finset.range (n + 1), (s ^ m / (m ! : ℂ)) •
          PowerSeries.coeff (n - m) (fa ^ m * jetMul F G m) =
        ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
          ∑ p ∈ Finset.range (n - m + 1), term m j (m - j) p := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [jetMul]
    rw [Finset.mul_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_smul_comm, PowerSeries.coeff_smul, smul_smul,
      show fa ^ m * (F j * G (m - j)) = (fa ^ j * F j) * (fa ^ (m - j) * G (m - j)) by
        rw [show fa ^ m = fa ^ j * fa ^ (m - j) by rw [← pow_add, Nat.add_sub_of_le hjm]]
        ring,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hc : s ^ m / (m ! : ℂ) * (Nat.choose m j : ℂ) =
        s ^ j / (j ! : ℂ) * (s ^ (m - j) / ((m - j)! : ℂ)) := by
      have hch0 := Nat.choose_mul_factorial_mul_factorial hjm
      have hch : (Nat.choose m j : ℂ) * (j ! : ℂ) * ((m - j)! : ℂ) = (m ! : ℂ) := by
        exact_mod_cast hch0
      have hj0 : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hmj0 : ((m - j)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j))
      have hm0 : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hpow : s ^ m = s ^ j * s ^ (m - j) := by
        rw [← pow_add, Nat.add_sub_of_le hjm]
      rw [hpow]; field_simp
      linear_combination (s ^ j * s ^ (m - j)) * hch
    dsimp only [term]
    rw [hc, ← smul_mul_assoc, Nat.add_sub_of_le hjm]
  have hRHS :
      ∑ k ∈ Finset.range (n + 1),
          (∑ a ∈ Finset.range (k + 1),
            (s ^ a / (a ! : ℂ)) • PowerSeries.coeff (k - a) (fa ^ a * F a)) *
          (∑ b ∈ Finset.range (n - k + 1),
            (s ^ b / (b ! : ℂ)) • PowerSeries.coeff (n - k - b) (fa ^ b * G b)) =
        ∑ k ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1),
          ∑ b ∈ Finset.range (n - k + 1), term (a + b) a b (k - a) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_mul_smul_comm]
    dsimp only [term]
    rw [← smul_mul_assoc]
    congr 2
    rw [Nat.sub_sub, Nat.sub_sub, show k + b = a + b + (k - a) by omega]
  rw [jetEval, PowerSeries.coeff_mk, hLHS, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [jetEval, PowerSeries.coeff_mk]
  rw [hRHS]
  let S₁ := Finset.sigma (Finset.range (n + 1)) fun m ↦
    Finset.sigma (Finset.range (m + 1)) fun _ ↦ Finset.range (n - m + 1)
  let S₂ := Finset.sigma (Finset.range (n + 1)) fun k ↦
    Finset.sigma (Finset.range (k + 1)) fun a ↦ Finset.range (n - k + 1)
  have h1 :
      ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
          ∑ p ∈ Finset.range (n - m + 1), term m j (m - j) p =
        ∑ x ∈ S₁, term x.1 x.2.1 (x.1 - x.2.1) x.2.2 := by
    calc _ = ∑ m ∈ Finset.range (n + 1),
              ∑ jp ∈ Finset.sigma (Finset.range (m + 1)) (fun _ ↦ Finset.range (n - m + 1)),
                term m jp.1 (m - jp.1) jp.2 := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.sum_sigma']
      _ = ∑ x ∈ S₁, term x.1 x.2.1 (x.1 - x.2.1) x.2.2 := by rw [Finset.sum_sigma']
  have h2 :
      ∑ k ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1),
          ∑ b ∈ Finset.range (n - k + 1), term (a + b) a b (k - a) =
        ∑ y ∈ S₂, term (y.2.1 + y.2.2) y.2.1 y.2.2 (y.1 - y.2.1) := by
    calc _ = ∑ k ∈ Finset.range (n + 1),
              ∑ ab ∈ Finset.sigma (Finset.range (k + 1)) (fun _ ↦ Finset.range (n - k + 1)),
                term (ab.1 + ab.2) ab.1 ab.2 (k - ab.1) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_sigma']
      _ = ∑ y ∈ S₂, term (y.2.1 + y.2.2) y.2.1 y.2.2 (y.1 - y.2.1) := by rw [Finset.sum_sigma']
  rw [h1, h2]
  refine Finset.sum_bij'
    (fun x _ ↦ ⟨x.2.1 + x.2.2, ⟨x.2.1, x.1 - x.2.1⟩⟩)
    (fun y _ ↦ ⟨y.2.1 + y.2.2, ⟨y.2.1, y.1 - y.2.1⟩⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro ⟨m, ⟨j, p⟩⟩ hx
    simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega
  · intro ⟨k, ⟨a, b⟩⟩ hy
    simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_range] at hy ⊢; omega
  · intro ⟨m, ⟨j, p⟩⟩ hx
    simp only [S₁, Finset.mem_sigma, Finset.mem_range] at hx
    exact Sigma.ext (by dsimp only; omega)
      (heq_of_eq (Sigma.ext rfl (heq_of_eq (by dsimp only; omega))))
  · intro ⟨k, ⟨a, b⟩⟩ hy
    simp only [S₂, Finset.mem_sigma, Finset.mem_range] at hy
    exact Sigma.ext (by dsimp only; omega)
      (heq_of_eq (Sigma.ext rfl (heq_of_eq (by dsimp only; omega))))
  · intro ⟨m, ⟨j, p⟩⟩ hx
    simp only [S₁, Finset.mem_sigma, Finset.mem_range] at hx
    dsimp only
    rw [show j + p - j = p by omega, show j + (m - j) = m by omega]

theorem jetToRA_r_eq_half_sum {d : ℕ} (fa : FormalField d) (F : FormalJet d) :
    (jetToRA fa F).r = (1 / 2 : ℂ) • (jetEval (1 / 2) fa F + jetEval (-1 / 2) fa F) := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [jetToRA, jetEval, PowerSeries.coeff_mk, PowerSeries.coeff_smul, map_add,
    smul_add, Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  have hsum :
      ∑ m ∈ Finset.range (n + 1),
          ((1 / 2 : ℂ) • ((1 / 2 : ℂ) ^ m / (m ! : ℂ)) •
              PowerSeries.coeff (n - m) (fa ^ m * F m) +
            (1 / 2 : ℂ) • ((-1 / 2 : ℂ) ^ m / (m ! : ℂ)) •
              PowerSeries.coeff (n - m) (fa ^ m * F m)) =
        ∑ m ∈ Finset.range (n + 1),
          if Even m then
            (1 / (m ! : ℂ) * (1 / 2 : ℂ) ^ m) • PowerSeries.coeff (n - m) (fa ^ m * F m)
          else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_smul, smul_smul, ← add_smul]
    rcases Nat.even_or_odd m with hm | hm
    · simp only [hm, ↓reduceIte, neg_div, hm.neg_pow]
      congr 1; ring
    · simp only [eq_false (Nat.not_even_iff_odd.mpr hm), ite_false]
      rw [show (1 / 2 : ℂ) * ((1 / 2 : ℂ) ^ m / (m ! : ℂ)) +
            (1 / 2 : ℂ) * ((-1 / 2 : ℂ) ^ m / (m ! : ℂ)) = 0 by
          rw [neg_div, hm.neg_pow]; ring,
        zero_smul]
  rw [hsum, ← Finset.sum_filter (s := Finset.range (n + 1)) (p := Even)]
  refine Finset.sum_bij' (fun k _ ↦ 2 * k) (fun m _ ↦ m / 2)
    (fun k hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), even_two_mul k⟩)
    (fun m hm ↦ Finset.mem_range.mpr
      (by have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1; omega))
    (fun k _ ↦ by omega)
    (fun m hm ↦ by rcases (Finset.mem_filter.mp hm).2 with ⟨k, rfl⟩; omega)
    (fun k _ ↦ rfl)

theorem hbar_mul_jetToRA_a {d : ℕ} (fa : FormalField d) (F : FormalJet d) :
    hbar d * (jetToRA fa F).a = jetEval (1 / 2) fa F - jetEval (-1 / 2) fa F := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero =>
    simp only [hbar_def, PowerSeries.coeff_zero_X_mul, map_sub, jetEval, PowerSeries.coeff_mk,
      Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, pow_zero, sub_self]
  | succ n =>
    rw [hbar_def, PowerSeries.coeff_succ_X_mul, map_sub]
    simp only [jetToRA, jetEval, PowerSeries.coeff_mk, ← Finset.sum_sub_distrib]
    have hsum :
        ∑ m ∈ Finset.range (n + 1 + 1),
            (((1 / 2 : ℂ) ^ m / (m ! : ℂ)) • PowerSeries.coeff (n + 1 - m) (fa ^ m * F m) -
              ((-1 / 2 : ℂ) ^ m / (m ! : ℂ)) •
                PowerSeries.coeff (n + 1 - m) (fa ^ m * F m)) =
          ∑ m ∈ Finset.range (n + 2),
            if Odd m then
              (1 / (m ! : ℂ) * (1 / 2 : ℂ) ^ (m - 1)) •
                PowerSeries.coeff (n + 1 - m) (fa ^ m * F m)
            else 0 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← sub_smul]
      rcases Nat.even_or_odd m with hm | hm
      · simp only [Nat.not_odd_iff_even.mpr hm, ↓reduceIte, neg_div, hm.neg_pow, sub_self,
          zero_smul]
      · simp only [hm, ↓reduceIte, neg_div, hm.neg_pow]
        rcases hm with ⟨k, rfl⟩
        congr 1
        rw [Nat.add_sub_cancel, pow_succ]
        ring
    rw [hsum, ← Finset.sum_filter (s := Finset.range (n + 2)) (p := Odd)]
    refine Finset.sum_bij' (fun k _ ↦ 2 * k + 1) (fun m _ ↦ m / 2)
      (fun k hk ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), odd_two_mul_add_one k⟩)
      (fun m hm ↦ Finset.mem_range.mpr (by
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
        rcases (Finset.mem_filter.mp hm).2 with ⟨k, rfl⟩
        omega))
      (fun k _ ↦ by omega)
      (fun m hm ↦ by rcases (Finset.mem_filter.mp hm).2 with ⟨k, rfl⟩; omega)
      (fun k _ ↦ by simp)

/-- Product rule (`eq (837–841)`) for non-linear jets:
`(FG)_{r,a} = F_{r,a} \star G_{r,a}`. -/
theorem jetToRA_mul {d : ℕ} (fa : FormalField d) (F G : FormalJet d) :
    jetToRA fa (jetMul F G) = raMul (jetToRA fa F) (jetToRA fa G) := by
  have h1 :
      jetEval (1 / 2) fa F = (jetToRA fa F).r + (1 / 2 : ℂ) • (hbar d * (jetToRA fa F).a) := by
    rw [jetToRA_r_eq_half_sum, hbar_mul_jetToRA_a]
    module
  have h2 :
      jetEval (-1 / 2) fa F = (jetToRA fa F).r - (1 / 2 : ℂ) • (hbar d * (jetToRA fa F).a) := by
    rw [jetToRA_r_eq_half_sum, hbar_mul_jetToRA_a]
    module
  have g1 :
      jetEval (1 / 2) fa G = (jetToRA fa G).r + (1 / 2 : ℂ) • (hbar d * (jetToRA fa G).a) := by
    rw [jetToRA_r_eq_half_sum, hbar_mul_jetToRA_a]
    module
  have g2 :
      jetEval (-1 / 2) fa G = (jetToRA fa G).r - (1 / 2 : ℂ) • (hbar d * (jetToRA fa G).a) := by
    rw [jetToRA_r_eq_half_sum, hbar_mul_jetToRA_a]
    module
  refine RAFieldPair.ext ?_ ?_
  · rw [jetToRA_r_eq_half_sum, jetEval_mul, jetEval_mul, h1, h2, g1, g2, raMul_r]
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_add, smul_sub, smul_mul_assoc,
      mul_smul_comm]
    rw [show (hbar d * (jetToRA fa F).a) * (hbar d * (jetToRA fa G).a) =
        hbar d * hbar d * ((jetToRA fa F).a * (jetToRA fa G).a) by ring]
    module
  · refine hbar_mul_injective ?_
    rw [hbar_mul_jetToRA_a, jetEval_mul, jetEval_mul, h1, h2, g1, g2, raMul_a, mul_add]
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_add, smul_sub, smul_mul_assoc,
      mul_smul_comm]
    rw [show (jetToRA fa F).r * (hbar d * (jetToRA fa G).a) =
          hbar d * ((jetToRA fa F).r * (jetToRA fa G).a) by ring,
      show (hbar d * (jetToRA fa F).a) * (jetToRA fa G).r =
          hbar d * ((jetToRA fa F).a * (jetToRA fa G).r) by ring]
    module

theorem coeff_hbar_pow_mul {d : ℕ} (k n : ℕ) (u : FormalField d) :
    PowerSeries.coeff n ((hbar d) ^ k * u) =
      if k ≤ n then PowerSeries.coeff (n - k) u else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => simp [pow_succ', mul_assoc, hbar_def]
    | succ m =>
      rw [pow_succ', mul_assoc, hbar_def, PowerSeries.coeff_succ_X_mul, ← hbar_def, ih m]
      split_ifs with h1 h2 h2 <;> simp_all [Nat.succ_sub_succ]; omega

private lemma aeval_taylor_jetEval (s : ℂ) {d : ℕ} (p : Polynomial ℂ)
    (fr fa : FormalField d) :
    Polynomial.aeval (fr + s • (hbar d * fa)) p = jetEval s fa (polyJet p fr) := by
  let A := algebraMap ℂ (FormalField d)
  let P := p.map A
  let δ : FormalField d := s • (hbar d * fa)
  have htay : ((P.taylor fr).sum fun i a ↦ Polynomial.C a * (Polynomial.X - Polynomial.C fr) ^ i) =
      P := Polynomial.sum_taylor_eq P fr
  have hev := congrArg (Polynomial.eval (fr + δ)) htay
  rw [Polynomial.eval_map_algebraMap, Polynomial.sum_def, Polynomial.eval_finsetSum] at hev
  have hsub :
      ∑ x ∈ (P.taylor fr).support,
          ((Polynomial.C ((P.taylor fr).coeff x) * (Polynomial.X - Polynomial.C fr) ^ x)).eval
            (fr + δ) =
        ∑ i ∈ Finset.range (p.natDegree + 1),
          (s ^ i / (i ! : ℂ)) •
            ((hbar d) ^ i * (fa ^ i * polyJet p fr i)) := by
    have hsupp : (P.taylor fr).support ⊆ Finset.range (p.natDegree + 1) := by
      intro i hi
      have hle : i ≤ (P.taylor fr).natDegree := Polynomial.le_natDegree_of_mem_supp i hi
      have hdeg : (P.taylor fr).natDegree ≤ p.natDegree := by
        rw [Polynomial.natDegree_taylor]
        exact Polynomial.natDegree_map_le
      exact Finset.mem_range.mpr (by omega)
    rw [Finset.sum_subset hsupp]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, add_sub_cancel_left]
      rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_map, Polynomial.eval_map_algebraMap]
      have hfac : (i ! : ℕ) • Polynomial.hasseDeriv i p = Polynomial.derivative^[i] p :=
        congrFun (Polynomial.factorial_smul_hasseDeriv i) p
      have hp : Polynomial.hasseDeriv i p = (1 / (i ! : ℂ)) • (Polynomial.derivative^[i] p) := by
        have hns : (i ! : ℕ) • Polynomial.hasseDeriv i p =
            (i ! : ℂ) • Polynomial.hasseDeriv i p := by
          ext k; simp
        have hi0 : (i ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
        rw [← hfac, hns, smul_smul, one_div_mul_cancel hi0, one_smul]
      rw [hp, map_smul]
      dsimp only [δ, polyJet]
      rw [smul_pow, mul_pow, smul_mul_assoc, mul_smul_comm, smul_smul,
        show (1 / (i ! : ℂ)) * s ^ i = s ^ i / (i ! : ℂ) by ring]
      congr 1; ring
    · intro i _ hi
      have hc0 : (P.taylor fr).coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      simp [hc0]
  rw [hsub] at hev
  refine PowerSeries.ext fun n ↦ ?_
  rw [← hev, map_sum, jetEval, PowerSeries.coeff_mk]
  simp_rw [PowerSeries.coeff_smul, coeff_hbar_pow_mul]
  let N := max (n + 1) (p.natDegree + 1)
  have h1 :
      ∑ i ∈ Finset.range (p.natDegree + 1),
          (s ^ i / (i ! : ℂ)) •
            (if i ≤ n then PowerSeries.coeff (n - i) (fa ^ i * polyJet p fr i) else 0) =
        ∑ i ∈ Finset.range N,
          if i ≤ n then
            (s ^ i / (i ! : ℂ)) • PowerSeries.coeff (n - i) (fa ^ i * polyJet p fr i)
          else 0 := by
    rw [Finset.sum_subset (Finset.range_mono (le_max_right _ _))]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    · intro i _ hi
      have hlt : p.natDegree < i := by
        simp only [Finset.mem_range] at hi; omega
      have hhd : Polynomial.hasseDeriv i p = 0 :=
        Polynomial.hasseDeriv_eq_zero_of_lt_natDegree p i hlt
      have hder : Polynomial.derivative^[i] p = 0 := by
        have hfac : (i ! : ℕ) • Polynomial.hasseDeriv i p = Polynomial.derivative^[i] p :=
          congrFun (Polynomial.factorial_smul_hasseDeriv i) p
        rw [← hfac, hhd, smul_zero]
      simp [polyJet, hder]
  have h2 :
      ∑ m ∈ Finset.range (n + 1),
          (s ^ m / (m ! : ℂ)) • PowerSeries.coeff (n - m) (fa ^ m * polyJet p fr m) =
        ∑ i ∈ Finset.range N,
          if i ≤ n then
            (s ^ i / (i ! : ℂ)) • PowerSeries.coeff (n - i) (fa ^ i * polyJet p fr i)
          else 0 := by
    have hsplit :
        ∑ m ∈ Finset.range (n + 1),
            (s ^ m / (m ! : ℂ)) • PowerSeries.coeff (n - m) (fa ^ m * polyJet p fr m) =
          ∑ m ∈ Finset.range (n + 1),
            if m ≤ n then
              (s ^ m / (m ! : ℂ)) • PowerSeries.coeff (n - m) (fa ^ m * polyJet p fr m)
            else 0 := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      simp only [eq_true hmn, ite_true]
    rw [hsplit]
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi ↦ ?_
    simp only [Finset.mem_range] at hi
    simp only [eq_false (by omega : ¬ i ≤ n), ite_false]
  rw [h1, h2]

/-- Contour-sum representation `eq (824)` for `polyToRA`. -/
theorem polyToRA_r_eq_half_sum {d : ℕ} (p : Polynomial ℂ) (f : RAFieldPair (FormalField d)) :
    (polyToRA p f).r =
      (1 / 2 : ℂ) •
        (Polynomial.aeval (f.r + (1 / 2 : ℂ) • (hbar d * f.a)) p +
          Polynomial.aeval (f.r - (1 / 2 : ℂ) • (hbar d * f.a)) p) := by
  rw [show f.r - (1 / 2 : ℂ) • (hbar d * f.a) = f.r + (-1 / 2 : ℂ) • (hbar d * f.a) by
      rw [sub_eq_add_neg, neg_div, neg_smul],
    polyToRA, jetToRA_r_eq_half_sum, aeval_taylor_jetEval, aeval_taylor_jetEval]

/-- Contour-difference representation `eq (829)` for `polyToRA`. -/
theorem hbar_mul_polyToRA_a {d : ℕ} (p : Polynomial ℂ) (f : RAFieldPair (FormalField d)) :
    hbar d * (polyToRA p f).a =
      Polynomial.aeval (f.r + (1 / 2 : ℂ) • (hbar d * f.a)) p -
        Polynomial.aeval (f.r - (1 / 2 : ℂ) • (hbar d * f.a)) p := by
  rw [show f.r - (1 / 2 : ℂ) • (hbar d * f.a) = f.r + (-1 / 2 : ℂ) • (hbar d * f.a) by
      rw [sub_eq_add_neg, neg_div, neg_smul],
    polyToRA, hbar_mul_jetToRA_a, aeval_taylor_jetEval, aeval_taylor_jetEval]

@[simp]
theorem polyToRA_C {d : ℕ} (c : ℂ) (f : RAFieldPair (FormalField d)) :
    polyToRA (Polynomial.C c) f = ⟨algebraMap ℂ (FormalField d) c, 0⟩ := by
  refine RAFieldPair.ext ?_ ?_
  · rw [polyToRA_r_eq_half_sum, Polynomial.aeval_C, Polynomial.aeval_C, ← two_smul ℂ, smul_smul]
    norm_num
  · refine hbar_mul_injective ?_
    rw [hbar_mul_polyToRA_a, Polynomial.aeval_C, Polynomial.aeval_C, sub_self, mul_zero]

@[simp]
theorem polyToRA_X {d : ℕ} (f : RAFieldPair (FormalField d)) :
    polyToRA Polynomial.X f = f := by
  refine RAFieldPair.ext ?_ ?_
  · rw [polyToRA_r_eq_half_sum, Polynomial.aeval_X, Polynomial.aeval_X]
    module
  · refine hbar_mul_injective ?_
    rw [hbar_mul_polyToRA_a, Polynomial.aeval_X, Polynomial.aeval_X]
    module

theorem polyToRA_add {d : ℕ} (p q : Polynomial ℂ) (f : RAFieldPair (FormalField d)) :
    polyToRA (p + q) f = raAdd (polyToRA p f) (polyToRA q f) := by
  refine RAFieldPair.ext ?_ ?_
  · simp only [polyToRA_r_eq_half_sum, raAdd_r, map_add, smul_add]
    abel
  · refine hbar_mul_injective ?_
    simp only [mul_add, hbar_mul_polyToRA_a, raAdd_a, map_add]
    abel

theorem polyToRA_mul {d : ℕ} (p q : Polynomial ℂ) (f : RAFieldPair (FormalField d)) :
    polyToRA (p * q) f = raMul (polyToRA p f) (polyToRA q f) := by
  have h1 : ∀ r : Polynomial ℂ,
      Polynomial.aeval (f.r + (1 / 2 : ℂ) • (hbar d * f.a)) r =
        (polyToRA r f).r + (1 / 2 : ℂ) • (hbar d * (polyToRA r f).a) := fun r ↦ by
    rw [polyToRA_r_eq_half_sum, hbar_mul_polyToRA_a]
    module
  have h2 : ∀ r : Polynomial ℂ,
      Polynomial.aeval (f.r - (1 / 2 : ℂ) • (hbar d * f.a)) r =
        (polyToRA r f).r - (1 / 2 : ℂ) • (hbar d * (polyToRA r f).a) := fun r ↦ by
    rw [polyToRA_r_eq_half_sum, hbar_mul_polyToRA_a]
    module
  refine RAFieldPair.ext ?_ ?_
  · rw [polyToRA_r_eq_half_sum, map_mul, map_mul, h1 p, h1 q, h2 p, h2 q, raMul_r]
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_add, smul_sub, smul_mul_assoc,
      mul_smul_comm]
    rw [show (hbar d * (polyToRA p f).a) * (hbar d * (polyToRA q f).a) =
        hbar d * hbar d * ((polyToRA p f).a * (polyToRA q f).a) by ring]
    module
  · refine hbar_mul_injective ?_
    rw [hbar_mul_polyToRA_a, map_mul, map_mul, h1 p, h1 q, h2 p, h2 q, raMul_a, mul_add]
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_add, smul_sub, smul_mul_assoc,
      mul_smul_comm]
    rw [show (polyToRA p f).r * (hbar d * (polyToRA q f).a) =
          hbar d * ((polyToRA p f).r * (polyToRA q f).a) by ring,
      show (hbar d * (polyToRA p f).a) * (polyToRA q f).r =
          hbar d * ((polyToRA p f).a * (polyToRA q f).r) by ring]
    module

/-- Polynomial KMS equivariance (`eq (844–853)`):
`polyToRA p (kmsFormal θ β f) = kmsFormal θ β (polyToRA p f)`. -/
theorem polyToRA_kms {d : ℕ} (θ : KMSDiscreteOp d) (β : ℂ) (p : Polynomial ℂ)
    (f : RAFieldPair (FormalField d)) :
    polyToRA p (kmsFormal θ β f) = kmsFormal θ β (polyToRA p f) := by
  have hC : ∀ a : ℂ, kmsFormal θ β ⟨algebraMap ℂ (FormalField d) a, 0⟩ =
      ⟨algebraMap ℂ (FormalField d) a, 0⟩ := fun a ↦ by
    refine RAFieldPair.ext ?_ ?_
    · rw [kmsFormal_r, kmsFormalR_def]
      have hsfC : sfC β (algebraMap ℂ (FormalField d) a) = algebraMap ℂ (FormalField d) a := by
        refine PowerSeries.ext fun k ↦ ?_
        rw [sfC_def, coeff_evalDtSeries]
        cases k with
        | zero => simp [one_apply_eq_self]
        | succ m =>
          rw [Finset.sum_eq_single 0]
          · simp [one_apply_eq_self]
          · intro j _ hj
            obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
            have hdt : (dt ^ (j' + 1)) (PowerSeries.coeff (m + 1 - (j' + 1))
                (algebraMap ℂ (FormalField d) a)) = 0 := by
              rw [pow_succ, mul_apply_eq_comp, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
              split_ifs <;> simp
            rw [hdt, smul_zero]
          · intro h0; simp at h0
      simp [hsfC]
    · rw [kmsFormal_a, kmsFormalA_def]
      have hdt : dtFormal (algebraMap ℂ (FormalField d) a) = 0 := by
        refine PowerSeries.ext fun k ↦ ?_
        rw [coeff_dtFormal, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
        split_ifs <;> simp
      simp [sfSinDiv_def, hdt]
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [polyToRA_add, polyToRA_add, ihp, ihq, kmsFormal_raAdd]
  | monomial n a =>
    have hmon : Polynomial.monomial n a = Polynomial.C a * Polynomial.X ^ n := by
      simp [Polynomial.C_mul_X_pow_eq_monomial]
    rw [hmon, polyToRA_mul, polyToRA_mul, polyToRA_C, polyToRA_C]
    have hX : ∀ k : ℕ, polyToRA (Polynomial.X ^ k) (kmsFormal θ β f) =
        kmsFormal θ β (polyToRA (Polynomial.X ^ k) f) := fun k ↦ by
      induction k with
      | zero =>
        simp only [pow_zero, ← Polynomial.C_1, polyToRA_C]
        exact (hC 1).symm
      | succ k ihk =>
        simp only [pow_succ, polyToRA_mul, polyToRA_X, ihk, kmsFormal_raMul]
    rw [hX n, kmsFormal_raMul, hC a]

theorem jetToRA_r_trunc4 {d : ℕ} (fa : FormalField d) (F : FormalJet d) :
    (jetToRA fa F).r =
      F 0 + (1 / 8 : ℂ) • (hbar d ^ 2 * fa ^ 2 * F 2) +
        hbar d ^ 4 * fa ^ 4 * jetTail4R fa F := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_add, map_add, PowerSeries.coeff_smul, mul_assoc (hbar d ^ 2), mul_assoc (hbar d ^ 4),
    coeff_hbar_pow_mul, coeff_hbar_pow_mul]
  simp only [jetToRA, jetTail4R, PowerSeries.coeff_mk]
  have hsplit :
      ∑ k ∈ Finset.range (n / 2 + 1),
          (1 / ((2 * k)! : ℂ) * (1 / 2 : ℂ) ^ (2 * k)) •
            PowerSeries.coeff (n - 2 * k) (fa ^ (2 * k) * F (2 * k)) =
        PowerSeries.coeff n (F 0) +
          (if 2 ≤ n then (1 / 8 : ℂ) • PowerSeries.coeff (n - 2) (fa ^ 2 * F 2) else 0) +
          (if 4 ≤ n then
            ∑ j ∈ Finset.range ((n - 4) / 2 + 1),
              (1 / ((2 * (j + 2))! : ℂ) * (1 / 2 : ℂ) ^ (2 * (j + 2))) •
                PowerSeries.coeff (n - 4 - 2 * j)
                  (fa ^ 4 * (fa ^ (2 * j) * F (2 * j + 4))) else 0) := by
    have h0 : Finset.range (n / 2 + 1) = insert 0 ((Finset.range (n / 2)).image Nat.succ) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hk; cases k with
        | zero => left; rfl
        | succ m => right; exact ⟨m, by omega, rfl⟩
      · rintro (rfl | ⟨m, hm, rfl⟩) <;> omega
    rw [h0, Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ h; omega)]
    simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one,
      div_one, mul_one, one_smul]
    by_cases hn2 : n < 2
    · have h0r : n / 2 = 0 := by omega
      rw [h0r, Finset.range_zero, Finset.sum_empty, add_zero]
      simp only [eq_false (by omega : ¬ 2 ≤ n), eq_false (by omega : ¬ 4 ≤ n), ite_false,
        add_zero]
    · have hn2' : 2 ≤ n := by omega
      simp only [eq_true hn2', ite_true]
      have h1 : Finset.range (n / 2) = insert 0 ((Finset.range (n / 2 - 1)).image Nat.succ) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro hk; cases k with
          | zero => left; rfl
          | succ m => right; exact ⟨m, by omega, rfl⟩
        · rintro (rfl | ⟨m, hm, rfl⟩) <;> omega
      rw [h1, Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ h; omega)]
      have hc1 : (1 / ((2 * 1)! : ℂ) * (1 / 2 : ℂ) ^ (2 * 1)) = (1 / 8 : ℂ) := by
        norm_num [Nat.factorial]
      rw [show Nat.succ 0 = 1 by rfl, hc1, show 2 * 1 = 2 by rfl]
      by_cases hn4 : n < 4
      · have h1r : n / 2 - 1 = 0 := by omega
        rw [h1r, Finset.range_zero, Finset.sum_empty, add_zero]
        simp only [eq_false (by omega : ¬ 4 ≤ n), ite_false, add_zero]
      · have hn4' : 4 ≤ n := by omega
        simp only [eq_true hn4', ite_true]
        rw [show (n - 4) / 2 + 1 = n / 2 - 1 by omega, ← add_assoc]
        refine congrArg
          ((PowerSeries.coeff n (F 0) + (1 / 8 : ℂ) • PowerSeries.coeff (n - 2) (fa ^ 2 * F 2)) +
            ·) ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hidx : n - 2 * ((j.succ).succ) = n - 4 - 2 * j := by omega
        have hexp : fa ^ (2 * ((j.succ).succ)) * F (2 * ((j.succ).succ)) =
            fa ^ 4 * (fa ^ (2 * j) * F (2 * j + 4)) := by
          rw [show 2 * ((j.succ).succ) = 2 * j + 4 by omega, pow_add]; ring
        have hfac2 : 2 * ((j.succ).succ) = 2 * (j + 2) := by omega
        rw [hidx, hexp, hfac2]
  rw [hsplit]
  by_cases hn4 : 4 ≤ n
  · have hn2 : 2 ≤ n := by omega
    simp only [eq_true hn2, eq_true hn4, ite_true]
    congr 1
    conv_rhs =>
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [PowerSeries.coeff_mk]
    have hlhs :
        ∑ x ∈ Finset.range (n - 4 + 1),
            PowerSeries.coeff x (fa ^ 4) *
              ∑ j ∈ Finset.range ((n - 4 - x) / 2 + 1),
                (1 / ((2 * (j + 2))! : ℂ) * (1 / 2 : ℂ) ^ (2 * (j + 2))) •
                  PowerSeries.coeff (n - 4 - x - 2 * j) (fa ^ (2 * j) * F (2 * j + 4)) =
          ∑ x ∈ Finset.range (n - 4 + 1),
            ∑ j ∈ Finset.range ((n - 4) / 2 + 1),
              if x ≤ n - 4 - 2 * j then
                (1 / ((2 * (j + 2))! : ℂ) * (1 / 2 : ℂ) ^ (2 * (j + 2))) •
                  (PowerSeries.coeff x (fa ^ 4) *
                    PowerSeries.coeff (n - 4 - x - 2 * j) (fa ^ (2 * j) * F (2 * j + 4)))
              else 0 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxle : x ≤ n - 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      rw [Finset.mul_sum,
        ← Finset.sum_subset (Finset.range_mono
          (Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le (n - 4) x)) 1))]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjle : 2 * j ≤ n - 4 - x := by
          have := Finset.mem_range.mp hj; omega
        simp only [eq_true (by omega : x ≤ n - 4 - 2 * j), ite_true, mul_smul_comm]
      · intro j hj1 hj2
        simp only [Finset.mem_range] at hj1 hj2
        simp only [eq_false (by omega : ¬ x ≤ n - 4 - 2 * j), ite_false]
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum,
      ← Finset.sum_subset (Finset.range_mono (by omega : n - 4 - 2 * j + 1 ≤ n - 4 + 1))]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxle : x ≤ n - 4 - 2 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      simp only [eq_true hxle, ite_true, show n - 4 - 2 * j - x = n - 4 - x - 2 * j by omega]
    · intro x _ hx
      simp only [Finset.mem_range] at hx
      simp only [eq_false (by omega : ¬ x ≤ n - 4 - 2 * j), ite_false]
  · simp only [eq_false hn4, ite_false]
    by_cases hn2 : 2 ≤ n
    · simp only [eq_true hn2, ite_true]
    · simp only [eq_false hn2, ite_false, smul_zero]

theorem jetToRA_a_trunc4 {d : ℕ} (fa : FormalField d) (F : FormalJet d) :
    (jetToRA fa F).a =
      fa * F 1 + (1 / 24 : ℂ) • (hbar d ^ 2 * fa ^ 3 * F 3) +
        hbar d ^ 4 * fa ^ 5 * jetTail4A fa F := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_add, map_add, PowerSeries.coeff_smul, mul_assoc (hbar d ^ 2), mul_assoc (hbar d ^ 4),
    coeff_hbar_pow_mul, coeff_hbar_pow_mul]
  simp only [jetToRA, jetTail4A, PowerSeries.coeff_mk]
  have hsplit :
      ∑ k ∈ Finset.range (n / 2 + 1),
          (1 / ((2 * k + 1)! : ℂ) * (1 / 2 : ℂ) ^ (2 * k)) •
            PowerSeries.coeff (n - 2 * k) (fa ^ (2 * k + 1) * F (2 * k + 1)) =
        PowerSeries.coeff n (fa * F 1) +
          (if 2 ≤ n then (1 / 24 : ℂ) • PowerSeries.coeff (n - 2) (fa ^ 3 * F 3) else 0) +
          (if 4 ≤ n then
            ∑ j ∈ Finset.range ((n - 4) / 2 + 1),
              (1 / ((2 * (j + 2) + 1)! : ℂ) * (1 / 2 : ℂ) ^ (2 * (j + 2))) •
                PowerSeries.coeff (n - 4 - 2 * j)
                  (fa ^ 5 * (fa ^ (2 * j) * F (2 * j + 5))) else 0) := by
    have h0 : Finset.range (n / 2 + 1) = insert 0 ((Finset.range (n / 2)).image Nat.succ) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hk; cases k with
        | zero => left; rfl
        | succ m => right; exact ⟨m, by omega, rfl⟩
      · rintro (rfl | ⟨m, hm, rfl⟩) <;> omega
    rw [h0, Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ h; omega)]
    simp only [Nat.mul_zero, zero_add, Nat.sub_zero, pow_zero, pow_one,
      Nat.factorial_one, Nat.cast_one, div_one, mul_one, one_smul]
    by_cases hn2 : n < 2
    · have h0r : n / 2 = 0 := by omega
      rw [h0r, Finset.range_zero, Finset.sum_empty, add_zero]
      simp only [eq_false (by omega : ¬ 2 ≤ n), eq_false (by omega : ¬ 4 ≤ n), ite_false,
        add_zero]
    · have hn2' : 2 ≤ n := by omega
      simp only [eq_true hn2', ite_true]
      have h1 : Finset.range (n / 2) = insert 0 ((Finset.range (n / 2 - 1)).image Nat.succ) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro hk; cases k with
          | zero => left; rfl
          | succ m => right; exact ⟨m, by omega, rfl⟩
        · rintro (rfl | ⟨m, hm, rfl⟩) <;> omega
      rw [h1, Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ h; omega)]
      have hc1 : (1 / ((2 * 1 + 1)! : ℂ) * (1 / 2 : ℂ) ^ (2 * 1)) = (1 / 24 : ℂ) := by
        norm_num [Nat.factorial]
      rw [show Nat.succ 0 = 1 by rfl, hc1, show 2 * 1 = 2 by rfl, show 2 + 1 = 3 by rfl]
      by_cases hn4 : n < 4
      · have h1r : n / 2 - 1 = 0 := by omega
        rw [h1r, Finset.range_zero, Finset.sum_empty, add_zero]
        simp only [eq_false (by omega : ¬ 4 ≤ n), ite_false, add_zero]
      · have hn4' : 4 ≤ n := by omega
        simp only [eq_true hn4', ite_true]
        rw [show (n - 4) / 2 + 1 = n / 2 - 1 by omega, ← add_assoc]
        refine congrArg
          ((PowerSeries.coeff n (fa * F 1) +
              (1 / 24 : ℂ) • PowerSeries.coeff (n - 2) (fa ^ 3 * F 3)) + ·) ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hidx : n - 2 * ((j.succ).succ) = n - 4 - 2 * j := by omega
        have hexp : fa ^ (2 * ((j.succ).succ) + 1) * F (2 * ((j.succ).succ) + 1) =
            fa ^ 5 * (fa ^ (2 * j) * F (2 * j + 5)) := by
          rw [show 2 * ((j.succ).succ) + 1 = 2 * j + 5 by omega, pow_add]; ring
        have hfac2 : 2 * ((j.succ).succ) = 2 * (j + 2) := by omega
        rw [hidx, hexp, hfac2]
  rw [hsplit]
  by_cases hn4 : 4 ≤ n
  · have hn2 : 2 ≤ n := by omega
    simp only [eq_true hn2, eq_true hn4, ite_true]
    congr 1
    conv_rhs =>
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [PowerSeries.coeff_mk]
    have hlhs :
        ∑ x ∈ Finset.range (n - 4 + 1),
            PowerSeries.coeff x (fa ^ 5) *
              ∑ j ∈ Finset.range ((n - 4 - x) / 2 + 1),
                (1 / ((2 * (j + 2) + 1)! : ℂ) * (1 / 2 : ℂ) ^ (2 * (j + 2))) •
                  PowerSeries.coeff (n - 4 - x - 2 * j) (fa ^ (2 * j) * F (2 * j + 5)) =
          ∑ x ∈ Finset.range (n - 4 + 1),
            ∑ j ∈ Finset.range ((n - 4) / 2 + 1),
              if x ≤ n - 4 - 2 * j then
                (1 / ((2 * (j + 2) + 1)! : ℂ) * (1 / 2 : ℂ) ^ (2 * (j + 2))) •
                  (PowerSeries.coeff x (fa ^ 5) *
                    PowerSeries.coeff (n - 4 - x - 2 * j) (fa ^ (2 * j) * F (2 * j + 5)))
              else 0 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxle : x ≤ n - 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      rw [Finset.mul_sum,
        ← Finset.sum_subset (Finset.range_mono
          (Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le (n - 4) x)) 1))]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjle : 2 * j ≤ n - 4 - x := by
          have := Finset.mem_range.mp hj; omega
        simp only [eq_true (by omega : x ≤ n - 4 - 2 * j), ite_true, mul_smul_comm]
      · intro j hj1 hj2
        simp only [Finset.mem_range] at hj1 hj2
        simp only [eq_false (by omega : ¬ x ≤ n - 4 - 2 * j), ite_false]
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum,
      ← Finset.sum_subset (Finset.range_mono (by omega : n - 4 - 2 * j + 1 ≤ n - 4 + 1))]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxle : x ≤ n - 4 - 2 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      simp only [eq_true hxle, ite_true, show n - 4 - 2 * j - x = n - 4 - x - 2 * j by omega]
    · intro x _ hx
      simp only [Finset.mem_range] at hx
      simp only [eq_false (by omega : ¬ x ≤ n - 4 - 2 * j), ite_false]
  · simp only [eq_false hn4, ite_false]
    by_cases hn2 : 2 ≤ n
    · simp only [eq_true hn2, ite_true]
    · simp only [eq_false hn2, ite_false, smul_zero]

end

end RAAlgebraAndJets

end Papers.arxiv_2601_22140
