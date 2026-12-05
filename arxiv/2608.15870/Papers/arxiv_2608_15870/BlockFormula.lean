module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artus Krohn-Grimberghe, "A certified lower
   bound on the quantum-capacity threshold of the depolarizing channel", arXiv:2608.15870,
   https://arxiv.org/abs/2608.15870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15870.CoherentInfo
public import Papers.arxiv_2608_15870.Covariance

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transfer Matrix, Exact Sector Kernel, and Block Formula (Lemmas E3–E5 & Theorem E)

This module proves the remaining results of Appendix E of arXiv:2608.15870:

- **Lemma E3 (`lem:transfer`)**: `transferMatrix`, `depolarizingChannel_coherentOuter`, and
  `det_transferMatrix`.
- **Lemma E4 (`lem:kernel`)**: exact rational coefficient `kernelCoeffR`, sector kernel
  `sectorKernel`, and `sectorExtract_depolarizingPower_dickeOuter` proved by exact two-variable
  roots-of-unity coefficient extraction.
- **Lemma E5 (`lem:reference`)**: `dickePurification`, `dickeRankTwoState`, `sectorBlock`, and
  `sectorBlockOfOp_idTensorDepolarizingPower_dickePurification`.
- **Theorem E (`exact_block_formula`)**: exact Schur–Weyl block decomposition, positive
  semidefiniteness, trace normalization, and coherent-information formula
  `I_c(ρ_ψ, 𝒟_p^{⊗ n}) = ∑_s m_s [H(Tr_ref B_s) - H(B_s)]`.
-/

public section

namespace Papers.arxiv_2608_15870

open Matrix
open scoped Kronecker ComplexOrder

/-! ### Lemma E3: Transfer matrix -/

/-- The rank-one coherent outer product `|x⟩⟨y| = (e₀ + x e₁)(⟨0| + y ⟨1|)` on `ℂ²`. -/
def coherentOuter (x y : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, y], ![x, x * y]]

/-- The transfer matrix `T(x, y) = 𝒟_p(|x⟩⟨y|)` of Lemma E3. -/
def transferMatrix (p : ℝ) (x y : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of
    ![![1 - 2 * (p : ℂ) + 2 * (p : ℂ) * x * y, (1 - 4 * (p : ℂ)) * y],
      ![(1 - 4 * (p : ℂ)) * x, 2 * (p : ℂ) + (1 - 2 * (p : ℂ)) * x * y]]

/-- **Lemma E3, part 1 (`lem:transfer`)**: `𝒟_p(|x⟩⟨y|) = T(x, y)`. -/
theorem depolarizingChannel_coherentOuter (p : ℝ) (x y : ℂ) :
    depolarizingChannel p (coherentOuter x y) = transferMatrix p x y := by
  rw [depolarizingChannel_eq_affine]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [coherentOuter, transferMatrix, Matrix.trace, Matrix.diag, Fin.sum_univ_two] <;>
    ring

/-- **Lemma E3, part 2 (`lem:transfer`)**: `det T(x, y) = 2p(1 - 2p)(1 + xy)²`. -/
theorem det_transferMatrix (p : ℝ) (x y : ℂ) :
    (transferMatrix p x y).det = 2 * (p : ℂ) * (1 - 2 * (p : ℂ)) * (1 + x * y) ^ 2 := by
  simp [transferMatrix, Matrix.det_fin_two]
  ring

/-! ### Lemma E4: Exact kernel by coefficient extraction -/

/-- The Dicke outer product `|D^n_k⟩⟨D^n_l|` on `(ℂ²)^{⊗ n}`. -/
noncomputable def dickeOuter (n : ℕ) (k l : Fin (n + 1)) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y ↦ dickeVec n k x * star (dickeVec n l y)

/-- Entry evaluation of `dickeOuter`. -/
lemma dickeOuter_apply (n : ℕ) (k l : Fin (n + 1)) (x y : Fin n → Fin 2) :
    dickeOuter n k l x y = dickeVec n k x * dickeVec n l y := by
  rw [dickeOuter, of_apply]
  congr 1
  rw [dickeVec_apply]
  split_ifs <;> simp

private lemma sum_val_eq_hammingWeight : ∀ {n : ℕ} (z : Fin n → Fin 2),
    ∑ t : Fin n, (z t).1 = hammingWeight z
  | 0, z => by
      have h0 : hammingWeight z = 0 := Nat.eq_zero_of_le_zero (hammingWeight_le z)
      simp [h0]
  | n + 1, z => by
      rw [Fin.sum_univ_castSucc]
      change ∑ i : Fin n, (Fin.init z i).1 + (z (Fin.last n)).1 = hammingWeight z
      rw [sum_val_eq_hammingWeight (Fin.init z), hammingWeight_snoc]
      congr 1
      have hfin : z (Fin.last n) = 0 ∨ z (Fin.last n) = 1 := by
        have hlt := (z (Fin.last n)).2
        omega
      rcases hfin with h | h <;> simp [h]

/-- Coherent tensor-power expansion in the Dicke outer-product basis:
`|x⟩^{⊗ n} ⟨y|^{⊗ n} = ∑_{k,l} √(C(n,k) C(n,l)) x^k y^l |D^n_k⟩⟨D^n_l|`. -/
lemma coherentOuter_kroneckerPower_eq_sum_dickeOuter (n : ℕ) (x y : ℂ) :
    (coherentOuter x y).kroneckerPower (Fin n) =
      ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
        (((Real.sqrt ((Nat.choose n k.1 * Nat.choose n l.1 : ℕ) : ℝ) : ℝ) : ℂ) *
          x ^ k.1 * y ^ l.1) • dickeOuter n k l := by
  ext a b
  rw [Matrix.kroneckerPower_apply, Matrix.sum_apply]
  have hwt_a : hammingWeight a < n + 1 := Nat.lt_succ_of_le (hammingWeight_le a)
  have hwt_b : hammingWeight b < n + 1 := Nat.lt_succ_of_le (hammingWeight_le b)
  let k₀ : Fin (n + 1) := ⟨hammingWeight a, hwt_a⟩
  let l₀ : Fin (n + 1) := ⟨hammingWeight b, hwt_b⟩
  have hlhs : ∏ t : Fin n, coherentOuter x y (a t) (b t) =
      x ^ hammingWeight a * y ^ hammingWeight b := by
    have hfactor (t : Fin n) : coherentOuter x y (a t) (b t) = x ^ (a t).1 * y ^ (b t).1 := by
      have h2 (c : Fin 2) : c = 0 ∨ c = 1 := by fin_cases c <;> simp
      rcases h2 (a t) with ha | ha <;> rcases h2 (b t) with hb | hb <;>
        simp [coherentOuter, ha, hb]
    simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      sum_val_eq_hammingWeight]
  rw [hlhs]
  symm
  rw [Finset.sum_eq_single k₀]
  · rw [Matrix.sum_apply, Finset.sum_eq_single l₀]
    · simp only [Matrix.smul_apply, smul_eq_mul, dickeOuter_apply, dickeVec_apply, k₀, l₀,
        ↓reduceIte]
      have hca : (Real.sqrt (Nat.choose n (hammingWeight a) : ℝ) : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (hammingWeight_le a)))).ne'
      have hcb : (Real.sqrt (Nat.choose n (hammingWeight b) : ℝ) : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (hammingWeight_le b)))).ne'
      have hsqrt_cancel :
          ((Real.sqrt ((Nat.choose n (hammingWeight a) *
              Nat.choose n (hammingWeight b) : ℕ) : ℝ) : ℝ) : ℂ) *
            (((Real.sqrt (Nat.choose n (hammingWeight a) : ℝ) : ℝ) : ℂ)⁻¹ *
              ((Real.sqrt (Nat.choose n (hammingWeight b) : ℝ) : ℝ) : ℂ)⁻¹) = 1 := by
        have hreal :
            Real.sqrt ((Nat.choose n (hammingWeight a) *
                Nat.choose n (hammingWeight b) : ℕ) : ℝ) *
              ((Real.sqrt (Nat.choose n (hammingWeight a) : ℝ))⁻¹ *
                (Real.sqrt (Nat.choose n (hammingWeight b) : ℝ))⁻¹) = 1 := by
          rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
          field_simp [hca, hcb]
        exact_mod_cast hreal
      calc
        ((Real.sqrt ((Nat.choose n (hammingWeight a) *
              Nat.choose n (hammingWeight b) : ℕ) : ℝ) : ℝ) : ℂ) *
            x ^ hammingWeight a * y ^ hammingWeight b *
            (((Real.sqrt (Nat.choose n (hammingWeight a) : ℝ) : ℝ) : ℂ)⁻¹ *
              ((Real.sqrt (Nat.choose n (hammingWeight b) : ℝ) : ℝ) : ℂ)⁻¹)
            = ((Real.sqrt ((Nat.choose n (hammingWeight a) *
                  Nat.choose n (hammingWeight b) : ℕ) : ℝ) : ℝ) : ℂ) *
                (((Real.sqrt (Nat.choose n (hammingWeight a) : ℝ) : ℝ) : ℂ)⁻¹ *
                  ((Real.sqrt (Nat.choose n (hammingWeight b) : ℝ) : ℝ) : ℂ)⁻¹) *
                (x ^ hammingWeight a * y ^ hammingWeight b) := by ring
        _ = x ^ hammingWeight a * y ^ hammingWeight b := by rw [hsqrt_cancel, one_mul]
    · intro l _ hl
      have hne : hammingWeight b ≠ l.1 := fun h ↦ hl (Fin.ext h.symm)
      simp [Matrix.smul_apply, dickeOuter_apply, dickeVec_apply, hne]
    · intro h; exact absurd (Finset.mem_univ l₀) h
  · intro k _ hk
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hne : hammingWeight a ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
    simp [Matrix.smul_apply, dickeOuter_apply, dickeVec_apply, hne]
  · intro h; exact absurd (Finset.mem_univ k₀) h

/-- Exact rational polynomial coefficient `R^{k,l}_{i,j}` of Lemma E4 (`lem:kernel`) for sector
parameter `f`, channel noise `p`, symmetric indices `i, j : Fin (2 * f - n + 1)`, and Dicke
indices `k, l : Fin (n + 1)`. -/
def kernelCoeffR (n f : ℕ) (p : ℝ) (i j : Fin (2 * f - n + 1)) (k l : Fin (n + 1)) : ℝ :=
  let q := n - f
  let d := 2 * f - n
  let u := d - j.1
  let v := d - i.1
  let a₀ := 1 - 2 * p
  let a₁ := 2 * p
  let d₀ := 2 * p
  let d₁ := 1 - 2 * p
  let η := 1 - 4 * p
  let Δ := 2 * p * (1 - 2 * p)
  if k.1 + v = l.1 + u then
    ∑ t ∈ Finset.Icc (u + v - d) (min u v),
      let b := v - t
      let c := u - t
      let e := d + t - u - v
      ((Nat.choose v t * Nat.choose (d - v) (u - t) : ℕ) : ℝ) * η ^ (b + c) *
        ∑ α ∈ Finset.range (t + 1),
          ((Nat.choose t α : ℕ) : ℝ) * a₀ ^ (t - α) * a₁ ^ α *
            ∑ β ∈ Finset.range (e + 1),
              ((Nat.choose e β : ℕ) : ℝ) * d₀ ^ (e - β) * d₁ ^ β *
                if α + β + c ≤ k.1 ∧ k.1 - (α + β + c) ≤ 2 * q ∧
                    l.1 = α + β + (k.1 - (α + β + c)) + b then
                  ((Nat.choose (2 * q) (k.1 - (α + β + c)) : ℕ) : ℝ) * Δ ^ q
                else 0
  else 0

/-- Exact sector kernel entry `K_f(i, j; k, l)` of Lemma E4 (`lem:kernel`):
`R^{k,l}_{i,j} * √((u! (d - u)!) / (v! (d - v)! C(n, k) C(n, l)))` with `u = d - j`, `v = d - i`. -/
noncomputable def sectorKernel (n : ℕ) (s : Sector n) (p : ℝ)
    (i j : Fin (2 * s.1 - n + 1)) (k l : Fin (n + 1)) : ℝ :=
  let d := 2 * s.1 - n
  let u := d - j.1
  let v := d - i.1
  kernelCoeffR n s.1 p i j k l *
    Real.sqrt (((Nat.factorial u * Nat.factorial (d - u) : ℕ) : ℝ) /
      ((Nat.factorial v * Nat.factorial (d - v) *
        Nat.choose n k.1 * Nat.choose n l.1 : ℕ) : ℝ))

private lemma coeff_eq_of_sum_pow_eq {n : ℕ} (a b : Fin (n + 1) → Fin (n + 1) → ℂ)
    (h : ∀ x y : ℂ,
      (∑ k : Fin (n + 1), ∑ l : Fin (n + 1), a k l * x ^ k.1 * y ^ l.1) =
        ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), b k l * x ^ k.1 * y ^ l.1)
    (k₀ l₀ : Fin (n + 1)) : a k₀ l₀ = b k₀ l₀ := by
  let ω (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / ((n + 1 : ℕ) : ℂ))
  have hω_pow (r : Fin (n + 1)) (m : ℕ) :
      ω r.1 ^ m = Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) * (m : ℂ) /
        ((n + 1 : ℕ) : ℂ)) := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hω_mul (r : Fin (n + 1)) (m₁ m₂ : ℕ) :
      Complex.exp (-(2 * Real.pi * Complex.I * (r.1 : ℂ) * (m₂ : ℂ) / ((n + 1 : ℕ) : ℂ))) *
          ω r.1 ^ m₁ =
        Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) * ((m₁ : ℂ) - (m₂ : ℂ)) /
          ((n + 1 : ℕ) : ℂ)) := by
    rw [hω_pow, ← Complex.exp_add]
    congr 1
    ring
  have heval (c : Fin (n + 1) → Fin (n + 1) → ℂ) :
      (∑ r : Fin (n + 1), ∑ t : Fin (n + 1),
          Complex.exp (-(2 * Real.pi * Complex.I * (r.1 : ℂ) * (k₀.1 : ℂ) / ((n + 1 : ℕ) : ℂ))) *
          Complex.exp (-(2 * Real.pi * Complex.I * (t.1 : ℂ) * (l₀.1 : ℂ) / ((n + 1 : ℕ) : ℂ))) *
          ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), c k l * ω r.1 ^ k.1 * ω t.1 ^ l.1) =
        ((n + 1 : ℕ) : ℂ) ^ 2 * c k₀ l₀ := by
    have hexpand (r t : Fin (n + 1)) :
        Complex.exp (-(2 * Real.pi * Complex.I * (r.1 : ℂ) * (k₀.1 : ℂ) / ((n + 1 : ℕ) : ℂ))) *
          Complex.exp (-(2 * Real.pi * Complex.I * (t.1 : ℂ) * (l₀.1 : ℂ) / ((n + 1 : ℕ) : ℂ))) *
          ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), c k l * ω r.1 ^ k.1 * ω t.1 ^ l.1 =
          ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
            c k l *
              Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) * ((k.1 : ℂ) - (k₀.1 : ℂ)) /
                ((n + 1 : ℕ) : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (t.1 : ℂ) * ((l.1 : ℂ) - (l₀.1 : ℂ)) /
                ((n + 1 : ℕ) : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← hω_mul r k.1 k₀.1, ← hω_mul t l.1 l₀.1]
      ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hswap (k : Fin (n + 1)) :
        (∑ r : Fin (n + 1), ∑ t : Fin (n + 1), ∑ l : Fin (n + 1),
            c k l *
              Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) * ((k.1 : ℂ) - (k₀.1 : ℂ)) /
                ((n + 1 : ℕ) : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (t.1 : ℂ) * ((l.1 : ℂ) - (l₀.1 : ℂ)) /
                ((n + 1 : ℕ) : ℂ))) =
          ∑ l : Fin (n + 1), c k l *
            (∑ r : Fin (n + 1),
              Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) * ((k.1 : ℂ) - (k₀.1 : ℂ)) /
                ((n + 1 : ℕ) : ℂ))) *
            (∑ t : Fin (n + 1),
              Complex.exp (2 * Real.pi * Complex.I * (t.1 : ℂ) * ((l.1 : ℂ) - (l₀.1 : ℂ)) /
                ((n + 1 : ℕ) : ℂ))) := by
      have hinner (r : Fin (n + 1)) :
          (∑ t : Fin (n + 1), ∑ l : Fin (n + 1),
              c k l *
                Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) * ((k.1 : ℂ) - (k₀.1 : ℂ)) /
                  ((n + 1 : ℕ) : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I * (t.1 : ℂ) * ((l.1 : ℂ) - (l₀.1 : ℂ)) /
                  ((n + 1 : ℕ) : ℂ))) =
            ∑ l : Fin (n + 1),
              (c k l *
                Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) * ((k.1 : ℂ) - (k₀.1 : ℂ)) /
                  ((n + 1 : ℕ) : ℂ))) *
                ∑ t : Fin (n + 1),
                  Complex.exp (2 * Real.pi * Complex.I * (t.1 : ℂ) * ((l.1 : ℂ) - (l₀.1 : ℂ)) /
                    ((n + 1 : ℕ) : ℂ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hstep1 :
        (∑ t : Fin (n + 1), ∑ r : Fin (n + 1), ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
            c k l *
              Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) * ((k.1 : ℂ) - (k₀.1 : ℂ)) /
                ((n + 1 : ℕ) : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (t.1 : ℂ) * ((l.1 : ℂ) - (l₀.1 : ℂ)) /
                ((n + 1 : ℕ) : ℂ))) =
          ∑ k : Fin (n + 1), ∑ r : Fin (n + 1), ∑ t : Fin (n + 1), ∑ l : Fin (n + 1),
            c k l *
              Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) * ((k.1 : ℂ) - (k₀.1 : ℂ)) /
                ((n + 1 : ℕ) : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (t.1 : ℂ) * ((l.1 : ℂ) - (l₀.1 : ℂ)) /
                ((n + 1 : ℕ) : ℂ)) := by
      have h1 (t : Fin (n + 1)) :
          (∑ r : Fin (n + 1), ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
              c k l *
                Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) * ((k.1 : ℂ) - (k₀.1 : ℂ)) /
                  ((n + 1 : ℕ) : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I * (t.1 : ℂ) * ((l.1 : ℂ) - (l₀.1 : ℂ)) /
                  ((n + 1 : ℕ) : ℂ))) =
            ∑ k : Fin (n + 1), ∑ r : Fin (n + 1), ∑ l : Fin (n + 1),
              c k l *
                Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) * ((k.1 : ℂ) - (k₀.1 : ℂ)) /
                  ((n + 1 : ℕ) : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I * (t.1 : ℂ) * ((l.1 : ℂ) - (l₀.1 : ℂ)) /
                  ((n + 1 : ℕ) : ℂ)) := Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    rw [hstep1]
    simp_rw [hswap]
    rw [Finset.sum_eq_single k₀]
    · rw [Finset.sum_eq_single l₀]
      · rw [sum_rootOfUnity_sub n (Nat.lt_succ_iff.mp k₀.2) (Nat.lt_succ_iff.mp k₀.2),
          sum_rootOfUnity_sub n (Nat.lt_succ_iff.mp l₀.2) (Nat.lt_succ_iff.mp l₀.2),
          ite_eq_left rfl, ite_eq_left rfl]
        ring
      · intro l _ hl
        have hne : l.1 ≠ l₀.1 := fun heq ↦ hl (Fin.ext heq)
        rw [sum_rootOfUnity_sub n (Nat.lt_succ_iff.mp l.2) (Nat.lt_succ_iff.mp l₀.2),
          ite_eq_right hne, mul_zero]
      · intro h0; exact absurd (Finset.mem_univ l₀) h0
    · intro k _ hk
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hne : k.1 ≠ k₀.1 := fun heq ↦ hk (Fin.ext heq)
      rw [sum_rootOfUnity_sub n (Nat.lt_succ_iff.mp k.2) (Nat.lt_succ_iff.mp k₀.2),
        ite_eq_right hne, mul_zero, zero_mul]
    · intro h0; exact absurd (Finset.mem_univ k₀) h0
  have hsum_eq :
      (∑ r : Fin (n + 1), ∑ t : Fin (n + 1),
          Complex.exp (-(2 * Real.pi * Complex.I * (r.1 : ℂ) * (k₀.1 : ℂ) / ((n + 1 : ℕ) : ℂ))) *
          Complex.exp (-(2 * Real.pi * Complex.I * (t.1 : ℂ) * (l₀.1 : ℂ) / ((n + 1 : ℕ) : ℂ))) *
          ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), a k l * ω r.1 ^ k.1 * ω t.1 ^ l.1) =
        ∑ r : Fin (n + 1), ∑ t : Fin (n + 1),
          Complex.exp (-(2 * Real.pi * Complex.I * (r.1 : ℂ) * (k₀.1 : ℂ) / ((n + 1 : ℕ) : ℂ))) *
          Complex.exp (-(2 * Real.pi * Complex.I * (t.1 : ℂ) * (l₀.1 : ℂ) / ((n + 1 : ℕ) : ℂ))) *
          ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), b k l * ω r.1 ^ k.1 * ω t.1 ^ l.1 := by
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [h (ω r.1) (ω t.1)]
  rw [heval a, heval b] at hsum_eq
  have hn2 : ((n + 1 : ℕ) : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  exact mul_left_cancel₀ hn2 hsum_eq

private lemma transferMatrix_poly_expansion (n : ℕ) (s : Sector n) (p : ℝ)
    (i j : Fin (2 * s.1 - n + 1)) (x y : ℂ) :
    let q := n - s.1
    let d := 2 * s.1 - n
    let u := d - j.1
    let v := d - i.1
    (transferMatrix p x y).det ^ q * symPowerPoly d u v (transferMatrix p x y) =
      ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
        (kernelCoeffR n s.1 p i j k l : ℂ) * x ^ k.1 * y ^ l.1 := by
  intro q d u v
  have hs1 : n ≤ 2 * s.1 := sector_two_mul_ge s
  have hs2 : s.1 ≤ n := sector_le s
  have hdn : d + 2 * q = n := by omega
  have hi_le : i.1 ≤ d := Nat.lt_succ_iff.mp i.2
  have hj_le : j.1 ≤ d := Nat.lt_succ_iff.mp j.2
  have hu_le : u ≤ d := Nat.sub_le d j.1
  have hv_le : v ≤ d := Nat.sub_le d i.1
  let a₀ : ℂ := ((1 - 2 * p : ℝ) : ℂ)
  let a₁ : ℂ := ((2 * p : ℝ) : ℂ)
  let d₀ : ℂ := ((2 * p : ℝ) : ℂ)
  let d₁ : ℂ := ((1 - 2 * p : ℝ) : ℂ)
  let η : ℂ := ((1 - 4 * p : ℝ) : ℂ)
  let Δ : ℂ := ((2 * p * (1 - 2 * p) : ℝ) : ℂ)
  -- Expand each summand `t` into a triple sum over `(α, β, h)`.
  have hdet_exp :
      (transferMatrix p x y).det ^ q =
        ∑ h ∈ Finset.range (2 * q + 1),
          ((Nat.choose (2 * q) h : ℕ) : ℂ) * Δ ^ q * x ^ h * y ^ h := by
    rw [det_transferMatrix, mul_pow, ← pow_mul, add_comm (1 : ℂ) (x * y), add_pow]
    have hcoeff : (2 * (p : ℂ) * (1 - 2 * (p : ℂ))) ^ q = Δ ^ q := by
      simp [Δ]
    rw [hcoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [one_pow, mul_one, mul_pow]
    ring
  have hterm_t (t : ℕ) (ht : t ∈ Finset.Icc (u + v - d) (min u v)) :
      let b := v - t
      let c := u - t
      let e := d + t - u - v
      (transferMatrix p x y).det ^ q *
          (((Nat.choose v t * Nat.choose (d - v) (u - t) : ℕ) : ℂ) *
            transferMatrix p x y 0 0 ^ t *
            transferMatrix p x y 0 1 ^ b *
            transferMatrix p x y 1 0 ^ c *
            transferMatrix p x y 1 1 ^ e) =
        ∑ α ∈ Finset.range (t + 1), ∑ β ∈ Finset.range (e + 1), ∑ h ∈ Finset.range (2 * q + 1),
          ((Nat.choose v t * Nat.choose (d - v) (u - t) : ℕ) : ℂ) * η ^ (b + c) *
            (((Nat.choose t α : ℕ) : ℂ) * a₀ ^ (t - α) * a₁ ^ α) *
            (((Nat.choose e β : ℕ) : ℂ) * d₀ ^ (e - β) * d₁ ^ β) *
            (((Nat.choose (2 * q) h : ℕ) : ℂ) * Δ ^ q) *
            x ^ (α + β + c + h) * y ^ (α + β + b + h) := by
    intro b c e
    have hA : transferMatrix p x y 0 0 ^ t =
        ∑ α ∈ Finset.range (t + 1),
          ((Nat.choose t α : ℕ) : ℂ) * a₀ ^ (t - α) * a₁ ^ α * x ^ α * y ^ α := by
      have h00 : transferMatrix p x y 0 0 = a₁ * (x * y) + a₀ := by
        simp [transferMatrix, a₀, a₁]; ring
      rw [h00, add_pow]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [mul_pow, mul_pow]
      ring
    have hD : transferMatrix p x y 1 1 ^ e =
        ∑ β ∈ Finset.range (e + 1),
          ((Nat.choose e β : ℕ) : ℂ) * d₀ ^ (e - β) * d₁ ^ β * x ^ β * y ^ β := by
      have h11 : transferMatrix p x y 1 1 = d₁ * (x * y) + d₀ := by
        simp [transferMatrix, d₀, d₁]; ring
      rw [h11, add_pow]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [mul_pow, mul_pow]
      ring
    have hBC : transferMatrix p x y 0 1 ^ b * transferMatrix p x y 1 0 ^ c =
        η ^ (b + c) * x ^ c * y ^ b := by
      have h01 : transferMatrix p x y 0 1 = η * y := by simp [transferMatrix, η]
      have h10 : transferMatrix p x y 1 0 = η * x := by simp [transferMatrix, η]
      rw [h01, h10, mul_pow, mul_pow, pow_add]
      ring
    rw [hdet_exp, hA, hD]
    have hrearr :
        (∑ h ∈ Finset.range (2 * q + 1),
            ((Nat.choose (2 * q) h : ℕ) : ℂ) * Δ ^ q * x ^ h * y ^ h) *
          (((Nat.choose v t * Nat.choose (d - v) (u - t) : ℕ) : ℂ) *
            (∑ α ∈ Finset.range (t + 1),
              ((Nat.choose t α : ℕ) : ℂ) * a₀ ^ (t - α) * a₁ ^ α * x ^ α * y ^ α) *
            transferMatrix p x y 0 1 ^ b * transferMatrix p x y 1 0 ^ c *
            (∑ β ∈ Finset.range (e + 1),
              ((Nat.choose e β : ℕ) : ℂ) * d₀ ^ (e - β) * d₁ ^ β * x ^ β * y ^ β)) =
          ((Nat.choose v t * Nat.choose (d - v) (u - t) : ℕ) : ℂ) *
            (transferMatrix p x y 0 1 ^ b * transferMatrix p x y 1 0 ^ c) *
            ((∑ α ∈ Finset.range (t + 1),
              ((Nat.choose t α : ℕ) : ℂ) * a₀ ^ (t - α) * a₁ ^ α * x ^ α * y ^ α) *
            ((∑ β ∈ Finset.range (e + 1),
              ((Nat.choose e β : ℕ) : ℂ) * d₀ ^ (e - β) * d₁ ^ β * x ^ β * y ^ β) *
            (∑ h ∈ Finset.range (2 * q + 1),
              ((Nat.choose (2 * q) h : ℕ) : ℂ) * Δ ^ q * x ^ h * y ^ h))) := by ring
    rw [hrearr, hBC, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp only [pow_add]
    ring
  -- Distribute each `(α, β, h)` monomial over `(k, l) : Fin (n + 1) × Fin (n + 1)`.
  have hlhs_eq :
      (transferMatrix p x y).det ^ q * symPowerPoly d u v (transferMatrix p x y) =
        ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
          (∑ t ∈ Finset.Icc (u + v - d) (min u v),
            let b := v - t
            let c := u - t
            let e := d + t - u - v
            ∑ α ∈ Finset.range (t + 1), ∑ β ∈ Finset.range (e + 1),
              ∑ h ∈ Finset.range (2 * q + 1),
                if α + β + c + h = k.1 ∧ α + β + b + h = l.1 then
                  ((Nat.choose v t * Nat.choose (d - v) (u - t) : ℕ) : ℂ) * η ^ (b + c) *
                    (((Nat.choose t α : ℕ) : ℂ) * a₀ ^ (t - α) * a₁ ^ α) *
                    (((Nat.choose e β : ℕ) : ℂ) * d₀ ^ (e - β) * d₁ ^ β) *
                    (((Nat.choose (2 * q) h : ℕ) : ℂ) * Δ ^ q)
                else 0) * x ^ k.1 * y ^ l.1 := by
    rw [mul_symPowerPoly]
    have hstep :
        (∑ t ∈ Finset.Icc (u + v - d) (min u v),
            (transferMatrix p x y).det ^ q *
              (((Nat.choose v t * Nat.choose (d - v) (u - t) : ℕ) : ℂ) *
                transferMatrix p x y 0 0 ^ t *
                transferMatrix p x y 0 1 ^ (v - t) *
                transferMatrix p x y 1 0 ^ (u - t) *
                transferMatrix p x y 1 1 ^ (d + t - u - v))) =
          ∑ t ∈ Finset.Icc (u + v - d) (min u v),
            let b := v - t
            let c := u - t
            let e := d + t - u - v
            ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
              (∑ α ∈ Finset.range (t + 1), ∑ β ∈ Finset.range (e + 1),
                ∑ h ∈ Finset.range (2 * q + 1),
                  if α + β + c + h = k.1 ∧ α + β + b + h = l.1 then
                    ((Nat.choose v t * Nat.choose (d - v) (u - t) : ℕ) : ℂ) * η ^ (b + c) *
                      (((Nat.choose t α : ℕ) : ℂ) * a₀ ^ (t - α) * a₁ ^ α) *
                      (((Nat.choose e β : ℕ) : ℂ) * d₀ ^ (e - β) * d₁ ^ β) *
                      (((Nat.choose (2 * q) h : ℕ) : ℂ) * Δ ^ q)
                  else 0) * x ^ k.1 * y ^ l.1 := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [hterm_t t ht]
      have ht_lo : u + v - d ≤ t := (Finset.mem_Icc.mp ht).1
      have ht_hi : t ≤ u ∧ t ≤ v := le_min_iff.mp (Finset.mem_Icc.mp ht).2
      let b := v - t
      let c := u - t
      let e := d + t - u - v
      have hpull (α β h : ℕ) (hα : α ∈ Finset.range (t + 1)) (hβ : β ∈ Finset.range (e + 1))
          (hh : h ∈ Finset.range (2 * q + 1)) :
          ((Nat.choose v t * Nat.choose (d - v) (u - t) : ℕ) : ℂ) * η ^ (b + c) *
              (((Nat.choose t α : ℕ) : ℂ) * a₀ ^ (t - α) * a₁ ^ α) *
              (((Nat.choose e β : ℕ) : ℂ) * d₀ ^ (e - β) * d₁ ^ β) *
              (((Nat.choose (2 * q) h : ℕ) : ℂ) * Δ ^ q) *
              x ^ (α + β + c + h) * y ^ (α + β + b + h) =
            ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
              (if α + β + c + h = k.1 ∧ α + β + b + h = l.1 then
                ((Nat.choose v t * Nat.choose (d - v) (u - t) : ℕ) : ℂ) * η ^ (b + c) *
                  (((Nat.choose t α : ℕ) : ℂ) * a₀ ^ (t - α) * a₁ ^ α) *
                  (((Nat.choose e β : ℕ) : ℂ) * d₀ ^ (e - β) * d₁ ^ β) *
                  (((Nat.choose (2 * q) h : ℕ) : ℂ) * Δ ^ q)
              else 0) * x ^ k.1 * y ^ l.1 := by
        have hα_le : α ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hα)
        have hβ_le : β ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hβ)
        have hh_le : h ≤ 2 * q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
        have hk_lt : α + β + c + h < n + 1 := by omega
        have hl_lt : α + β + b + h < n + 1 := by omega
        symm
        rw [Finset.sum_eq_single (⟨α + β + c + h, hk_lt⟩ : Fin (n + 1))]
        · rw [Finset.sum_eq_single (⟨α + β + b + h, hl_lt⟩ : Fin (n + 1))]
          · simp
          · intro l _ hl
            have hne : α + β + b + h ≠ l.1 := fun heq ↦ hl (Fin.ext heq.symm)
            simp [hne]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro k _ hk
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          have hne : α + β + c + h ≠ k.1 := fun heq ↦ hk (Fin.ext heq.symm)
          simp [hne]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      calc
        ∑ α ∈ Finset.range (t + 1), ∑ β ∈ Finset.range (e + 1), ∑ h ∈ Finset.range (2 * q + 1),
            ((Nat.choose v t * Nat.choose (d - v) (u - t) : ℕ) : ℂ) * η ^ (b + c) *
              (((Nat.choose t α : ℕ) : ℂ) * a₀ ^ (t - α) * a₁ ^ α) *
              (((Nat.choose e β : ℕ) : ℂ) * d₀ ^ (e - β) * d₁ ^ β) *
              (((Nat.choose (2 * q) h : ℕ) : ℂ) * Δ ^ q) *
              x ^ (α + β + c + h) * y ^ (α + β + b + h)
            = ∑ α ∈ Finset.range (t + 1), ∑ β ∈ Finset.range (e + 1),
                ∑ h ∈ Finset.range (2 * q + 1), ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
                  (if α + β + c + h = k.1 ∧ α + β + b + h = l.1 then
                    ((Nat.choose v t * Nat.choose (d - v) (u - t) : ℕ) : ℂ) * η ^ (b + c) *
                      (((Nat.choose t α : ℕ) : ℂ) * a₀ ^ (t - α) * a₁ ^ α) *
                      (((Nat.choose e β : ℕ) : ℂ) * d₀ ^ (e - β) * d₁ ^ β) *
                      (((Nat.choose (2 * q) h : ℕ) : ℂ) * Δ ^ q)
                  else 0) * x ^ k.1 * y ^ l.1 :=
              Finset.sum_congr rfl fun α hα ↦ Finset.sum_congr rfl fun β hβ ↦
                Finset.sum_congr rfl fun h hh ↦ hpull α β h hα hβ hh
        _ = ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
              (∑ α ∈ Finset.range (t + 1), ∑ β ∈ Finset.range (e + 1),
                ∑ h ∈ Finset.range (2 * q + 1),
                  if α + β + c + h = k.1 ∧ α + β + b + h = l.1 then
                    ((Nat.choose v t * Nat.choose (d - v) (u - t) : ℕ) : ℂ) * η ^ (b + c) *
                      (((Nat.choose t α : ℕ) : ℂ) * a₀ ^ (t - α) * a₁ ^ α) *
                      (((Nat.choose e β : ℕ) : ℂ) * d₀ ^ (e - β) * d₁ ^ β) *
                      (((Nat.choose (2 * q) h : ℕ) : ℂ) * Δ ^ q)
                  else 0) * x ^ k.1 * y ^ l.1 := by
              let F (α β h : ℕ) (k l : Fin (n + 1)) : ℂ :=
                (if α + β + c + h = k.1 ∧ α + β + b + h = l.1 then
                  ((Nat.choose v t * Nat.choose (d - v) (u - t) : ℕ) : ℂ) * η ^ (b + c) *
                    (((Nat.choose t α : ℕ) : ℂ) * a₀ ^ (t - α) * a₁ ^ α) *
                    (((Nat.choose e β : ℕ) : ℂ) * d₀ ^ (e - β) * d₁ ^ β) *
                    (((Nat.choose (2 * q) h : ℕ) : ℂ) * Δ ^ q)
                else 0) * x ^ k.1 * y ^ l.1
              have hswap3 :
                  (∑ α ∈ Finset.range (t + 1), ∑ β ∈ Finset.range (e + 1),
                      ∑ h ∈ Finset.range (2 * q + 1), ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
                        F α β h k l) =
                    ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), ∑ α ∈ Finset.range (t + 1),
                      ∑ β ∈ Finset.range (e + 1), ∑ h ∈ Finset.range (2 * q + 1),
                        F α β h k l := by
                have h1 (α β : ℕ) :
                    (∑ h ∈ Finset.range (2 * q + 1), ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
                        F α β h k l) =
                      ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
                        ∑ h ∈ Finset.range (2 * q + 1), F α β h k l := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
                have h2 (α : ℕ) :
                    (∑ β ∈ Finset.range (e + 1), ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
                        ∑ h ∈ Finset.range (2 * q + 1), F α β h k l) =
                      ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), ∑ β ∈ Finset.range (e + 1),
                        ∑ h ∈ Finset.range (2 * q + 1), F α β h k l := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
                simp_rw [h1, h2]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
              change (∑ α ∈ Finset.range (t + 1), ∑ β ∈ Finset.range (e + 1),
                  ∑ h ∈ Finset.range (2 * q + 1), ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
                    F α β h k l) = _
              rw [hswap3]
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
              simp only [F, Finset.sum_mul]
    -- Swap the outer `t` sum inside `(k, l)` directly.
    have hswap_t :
        (∑ t ∈ Finset.Icc (u + v - d) (min u v),
            ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
              (∑ α ∈ Finset.range (t + 1), ∑ β ∈ Finset.range (d + t - u - v + 1),
                ∑ h ∈ Finset.range (2 * q + 1),
                  if α + β + (u - t) + h = k.1 ∧ α + β + (v - t) + h = l.1 then
                    ((Nat.choose v t * Nat.choose (d - v) (u - t) : ℕ) : ℂ) *
                      η ^ (v - t + (u - t)) *
                      (((Nat.choose t α : ℕ) : ℂ) * a₀ ^ (t - α) * a₁ ^ α) *
                      (((Nat.choose (d + t - u - v) β : ℕ) : ℂ) * d₀ ^ (d + t - u - v - β) *
                        d₁ ^ β) *
                      (((Nat.choose (2 * q) h : ℕ) : ℂ) * Δ ^ q)
                  else 0) * x ^ k.1 * y ^ l.1) =
          ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
            (∑ t ∈ Finset.Icc (u + v - d) (min u v),
              ∑ α ∈ Finset.range (t + 1), ∑ β ∈ Finset.range (d + t - u - v + 1),
                ∑ h ∈ Finset.range (2 * q + 1),
                  if α + β + (u - t) + h = k.1 ∧ α + β + (v - t) + h = l.1 then
                    ((Nat.choose v t * Nat.choose (d - v) (u - t) : ℕ) : ℂ) *
                      η ^ (v - t + (u - t)) *
                      (((Nat.choose t α : ℕ) : ℂ) * a₀ ^ (t - α) * a₁ ^ α) *
                      (((Nat.choose (d + t - u - v) β : ℕ) : ℂ) * d₀ ^ (d + t - u - v - β) *
                        d₁ ^ β) *
                      (((Nat.choose (2 * q) h : ℕ) : ℂ) * Δ ^ q)
                  else 0) * x ^ k.1 * y ^ l.1 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp_rw [Finset.sum_mul]
    rw [hstep, hswap_t]
  rw [hlhs_eq]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  congr 2
  -- Identify the `(k, l)` coefficient with `(kernelCoeffR n s.1 p i j k l : ℂ)`.
  unfold kernelCoeffR
  dsimp only [q, d, u, v]
  by_cases hsel : k.1 + v = l.1 + u
  · rw [ite_eq_left hsel]
    push_cast
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht_hi : t ≤ u ∧ t ≤ v := le_min_iff.mp (Finset.mem_Icc.mp ht).2
    let b := v - t
    let c := u - t
    let e := d + t - u - v
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    by_cases hcond :
        α + β + c ≤ k.1 ∧ k.1 - (α + β + c) ≤ 2 * q ∧
          l.1 = α + β + (k.1 - (α + β + c)) + b
    · rw [ite_eq_left hcond]
      rw [Finset.sum_eq_single (k.1 - (α + β + c))]
      · have hmatch :
            α + β + c + (k.1 - (α + β + c)) = k.1 ∧
              α + β + b + (k.1 - (α + β + c)) = l.1 := by omega
        rw [ite_eq_left hmatch]
        simp only [a₀, a₁, d₀, d₁, η, Δ]
        push_cast
        ring
      · intro h _ hh
        have hne : ¬(α + β + c + h = k.1 ∧ α + β + b + h = l.1) := by
          intro hm; apply hh; omega
        rw [ite_eq_right hne]
      · intro h0
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hcond.2.1)) h0
    · rw [ite_eq_right hcond, Complex.ofReal_zero, mul_zero, mul_zero, mul_zero]
      refine Finset.sum_eq_zero fun h hh ↦ ?_
      have hh_le : h ≤ 2 * q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
      have hne : ¬(α + β + c + h = k.1 ∧ α + β + b + h = l.1) := by
        intro hm
        apply hcond
        refine ⟨by omega, by omega, by omega⟩
      rw [ite_eq_right hne]
  · rw [ite_eq_right hsel, Complex.ofReal_zero]
    refine Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun α _ ↦
      Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun h _ ↦ ?_
    have ht_hi : t ≤ u ∧ t ≤ v := le_min_iff.mp (Finset.mem_Icc.mp ht).2
    have hne : ¬(α + β + (u - t) + h = k.1 ∧ α + β + (v - t) + h = l.1) := by
      intro hm; apply hsel; omega
    rw [ite_eq_right hne]

/-- **Lemma E4 (`lem:kernel`)**: In sector `s : Sector n`, the `(i, j)` matrix element of the
channel action `𝒟_p^{⊗ n}(|D^n_k⟩⟨D^n_l|)` is given explicitly by `sectorKernel n s p i j k l`. -/
theorem sectorExtract_depolarizingPower_dickeOuter (n : ℕ) (s : Sector n) (p : ℝ)
    (i j : Fin (2 * s.1 - n + 1)) (k l : Fin (n + 1)) :
    sectorExtract n (depolarizingPower n p (dickeOuter n k l)) s i j =
      (sectorKernel n s p i j k l : ℂ) := by
  let d := 2 * s.1 - n
  let u := d - j.1
  let v := d - i.1
  let a : Fin (n + 1) → Fin (n + 1) → ℂ := fun k' l' ↦
    ((Real.sqrt ((Nat.choose n k'.1 * Nat.choose n l'.1 : ℕ) : ℝ) : ℝ) : ℂ) *
      sectorExtract n (depolarizingPower n p (dickeOuter n k' l')) s i j
  let b : Fin (n + 1) → Fin (n + 1) → ℂ := fun k' l' ↦
    ((Real.sqrt (((Nat.factorial u * Nat.factorial (d - u) : ℕ) : ℝ) /
        ((Nat.factorial v * Nat.factorial (d - v) : ℕ) : ℝ)) : ℝ) : ℂ) *
      (kernelCoeffR n s.1 p i j k' l' : ℂ)
  have hpoly (x y : ℂ) :
      (∑ k' : Fin (n + 1), ∑ l' : Fin (n + 1), a k' l' * x ^ k'.1 * y ^ l'.1) =
        ∑ k' : Fin (n + 1), ∑ l' : Fin (n + 1), b k' l' * x ^ k'.1 * y ^ l'.1 := by
    have hch :
        (transferMatrix p x y).kroneckerPower (Fin n) =
          ∑ k' : Fin (n + 1), ∑ l' : Fin (n + 1),
            (((Real.sqrt ((Nat.choose n k'.1 * Nat.choose n l'.1 : ℕ) : ℝ) : ℝ) : ℂ) *
              x ^ k'.1 * y ^ l'.1) • depolarizingPower n p (dickeOuter n k' l') := by
      have hkp_in :
          (coherentOuter x y).kroneckerPower (Fin n) =
            Matrix.of fun u' v' ↦ ∏ t : Fin n, coherentOuter x y (u' t) (v' t) := by
        ext u' v'; rw [Matrix.kroneckerPower_apply, of_apply]
      have hkp_out :
          (transferMatrix p x y).kroneckerPower (Fin n) =
            Matrix.of fun u' v' ↦
              ∏ t : Fin n, depolarizingChannel p (coherentOuter x y) (u' t) (v' t) := by
        ext u' v'
        rw [Matrix.kroneckerPower_apply, of_apply, depolarizingChannel_coherentOuter]
      rw [hkp_out, ← depolarizingPower_tensorProd, ← hkp_in,
        coherentOuter_kroneckerPower_eq_sum_dickeOuter, depolarizingPower_sum]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [depolarizingPower_sum]
      refine Finset.sum_congr rfl fun l' _ ↦ depolarizingPower_smul _ _ _ _
    have hsec := congr_fun (congr_fun (congrArg (fun M ↦ sectorExtract n M s) hch) i) j
    rw [sectorExtract_kroneckerPower, Matrix.smul_apply, smul_eq_mul, symPowerMatrix_apply_eq]
      at hsec
    rw [sectorExtract_sum, Matrix.sum_apply] at hsec
    have hlhs :
        (∑ k' : Fin (n + 1),
            sectorExtract n
              (∑ l' : Fin (n + 1),
                (((Real.sqrt ((Nat.choose n k'.1 * Nat.choose n l'.1 : ℕ) : ℝ) : ℝ) : ℂ) *
                  x ^ k'.1 * y ^ l'.1) • depolarizingPower n p (dickeOuter n k' l')) s i j) =
          ∑ k' : Fin (n + 1), ∑ l' : Fin (n + 1), a k' l' * x ^ k'.1 * y ^ l'.1 := by
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [sectorExtract_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      rw [sectorExtract_smul, Matrix.smul_apply, smul_eq_mul]
      dsimp only [a]
      ring
    rw [hlhs] at hsec
    rw [← hsec]
    have hassoc :
        (transferMatrix p x y).det ^ (n - s.1) *
            (((Real.sqrt (((Nat.factorial u * Nat.factorial (d - u) : ℕ) : ℝ) /
              ((Nat.factorial v * Nat.factorial (d - v) : ℕ) : ℝ)) : ℝ) : ℂ) *
              symPowerPoly d u v (transferMatrix p x y)) =
          ((Real.sqrt (((Nat.factorial u * Nat.factorial (d - u) : ℕ) : ℝ) /
            ((Nat.factorial v * Nat.factorial (d - v) : ℕ) : ℝ)) : ℝ) : ℂ) *
            ((transferMatrix p x y).det ^ (n - s.1) * symPowerPoly d u v (transferMatrix p x y)) :=
      by ring
    rw [hassoc, transferMatrix_poly_expansion n s p i j x y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    dsimp only [b]
    ring
  have hkl := coeff_eq_of_sum_pow_eq a b hpoly k l
  dsimp only [a, b] at hkl
  have hckl_pos : (0 : ℝ) < ((Nat.choose n k.1 * Nat.choose n l.1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.choose_pos (Nat.lt_succ_iff.mp k.2))
      (Nat.choose_pos (Nat.lt_succ_iff.mp l.2)))
  have hsqrt_ne :
      ((Real.sqrt ((Nat.choose n k.1 * Nat.choose n l.1 : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hckl_pos).ne'
  apply mul_left_cancel₀ hsqrt_ne
  rw [hkl]
  unfold sectorKernel
  dsimp only [d, u, v]
  have hreal :
      Real.sqrt (((Nat.factorial u * Nat.factorial (d - u) : ℕ) : ℝ) /
          ((Nat.factorial v * Nat.factorial (d - v) : ℕ) : ℝ)) =
        Real.sqrt ((Nat.choose n k.1 * Nat.choose n l.1 : ℕ) : ℝ) *
          Real.sqrt (((Nat.factorial u * Nat.factorial (d - u) : ℕ) : ℝ) /
            ((Nat.factorial v * Nat.factorial (d - v) *
              Nat.choose n k.1 * Nat.choose n l.1 : ℕ) : ℝ)) := by
    rw [← Real.sqrt_mul hckl_pos.le]
    congr 1
    have hfv_ne : ((Nat.factorial v * Nat.factorial (d - v) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
    have hckl_ne : ((Nat.choose n k.1 * Nat.choose n l.1 : ℕ) : ℝ) ≠ 0 := hckl_pos.ne'
    have hcast :
        ((Nat.factorial v * Nat.factorial (d - v) *
            Nat.choose n k.1 * Nat.choose n l.1 : ℕ) : ℝ) =
          ((Nat.factorial v * Nat.factorial (d - v) : ℕ) : ℝ) *
            ((Nat.choose n k.1 * Nat.choose n l.1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcast]
    field_simp [hfv_ne, hckl_ne]
  have hcomplex :
      ((Real.sqrt (((Nat.factorial u * Nat.factorial (d - u) : ℕ) : ℝ) /
          ((Nat.factorial v * Nat.factorial (d - v) : ℕ) : ℝ)) : ℝ) : ℂ) =
        ((Real.sqrt ((Nat.choose n k.1 * Nat.choose n l.1 : ℕ) : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt (((Nat.factorial u * Nat.factorial (d - u) : ℕ) : ℝ) /
            ((Nat.factorial v * Nat.factorial (d - v) *
              Nat.choose n k.1 * Nat.choose n l.1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
    exact_mod_cast hreal
  rw [hcomplex]
  push_cast
  ring

/-! ### Lemma E5 & Theorem E: Reference side and exact block formula -/

/-- Squared norm `N = ∑_{r,k} |ψ[r][k]|²` of the `2 × (n + 1)` Dicke-basis payload matrix `ψ`. -/
noncomputable def dickeNormSq (n : ℕ) (ψ : Fin 2 → Fin (n + 1) → ℂ) : ℝ :=
  ∑ r : Fin 2, ∑ k : Fin (n + 1), ‖ψ r k‖ ^ 2

/-- Expanded two-row formula for `dickeNormSq`. -/
lemma dickeNormSq_eq_sum_rows (n : ℕ) (ψ : Fin 2 → Fin (n + 1) → ℂ) :
    dickeNormSq n ψ = (∑ k : Fin (n + 1), ‖ψ 0 k‖ ^ 2) + ∑ k : Fin (n + 1), ‖ψ 1 k‖ ^ 2 := by
  rw [dickeNormSq, Fin.sum_univ_two]

/-- At `n = 1` and `p = 0`, the sector kernel is the Kronecker delta `δ_{i,k} δ_{j,l}`. -/
lemma sectorKernel_one_zero (s : Sector 1) (i j : Fin (2 * s.1 - 1 + 1)) (k l : Fin 2) :
    sectorKernel 1 s 0 i j k l = if k.1 = i.1 ∧ l.1 = j.1 then 1 else 0 := by
  have hs1 : s.1 = 1 := by have := sector_two_mul_ge s; have := sector_le s; omega
  unfold sectorKernel kernelCoeffR
  have hq : 1 - s.1 = 0 := by omega
  have hd : 2 * s.1 - 1 = 1 := by omega
  have hi : i.1 = 0 ∨ i.1 = 1 := by have := i.2; omega
  have hj : j.1 = 0 ∨ j.1 = 1 := by have := j.2; omega
  have hk : k.1 = 0 ∨ k.1 = 1 := by have := k.2; omega
  have hl : l.1 = 0 ∨ l.1 = 1 := by have := l.2; omega
  rcases hi with hi | hi <;> rcases hj with hj | hj <;>
    rcases hk with hk | hk <;> rcases hl with hl | hl <;>
    simp [hq, hd, hi, hj, hk, hl, Finset.sum_range_succ]

/-- The rank-two Dicke purification
`|Ψ⟩ = N^{-1/2} ∑_{r=0}^1 |r⟩_ref ⊗ ∑_{k=0}^n ψ[r][k] |D^n_k⟩` on `ℂ²_ref ⊗ (ℂ²)^{⊗ n}`. -/
noncomputable def dickePurification (n : ℕ) (ψ : Fin 2 → Fin (n + 1) → ℂ) (N : ℝ) :
    EuclideanSpace ℂ (Fin 2 × (Fin n → Fin 2)) :=
  WithLp.toLp 2 fun q ↦
    ((Real.sqrt N : ℝ) : ℂ)⁻¹ * ∑ k : Fin (n + 1), ψ q.1 k * dickeVec n k q.2

/-- The rank-two permutation-symmetric `n`-qubit state `ρ_ψ = Tr_ref(|Ψ⟩⟨Ψ|)` defined by a
`2 × (n + 1)` Dicke-basis payload matrix `ψ` and normalization `N`. -/
noncomputable def dickeRankTwoState (n : ℕ) (ψ : Fin 2 → Fin (n + 1) → ℂ) (N : ℝ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState (dickePurification n ψ N))

/-- The purification `|Ψ⟩` has unit norm when `N = ∑_{r,k} |ψ[r][k]|² > 0`. -/
lemma norm_dickePurification_eq_one {n : ℕ} {ψ : Fin 2 → Fin (n + 1) → ℂ} {N : ℝ}
    (hN : 0 < N) (hnorm : dickeNormSq n ψ = N) :
    ‖dickePurification n ψ N‖ = 1 := by
  have hsq : ‖dickePurification n ψ N‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hinner (r : Fin 2) :
        (∑ x : Fin n → Fin 2, ‖(dickePurification n ψ N).ofLp (r, x)‖ ^ 2) =
          N⁻¹ * ∑ k : Fin (n + 1), ‖ψ r k‖ ^ 2 := by
      have hterm (x : Fin n → Fin 2) :
          ‖(dickePurification n ψ N).ofLp (r, x)‖ ^ 2 =
            N⁻¹ * (‖ψ r ⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩‖ ^ 2 *
              ((Nat.choose n (hammingWeight x) : ℝ))⁻¹) := by
        dsimp only [dickePurification]
        let k₀ : Fin (n + 1) := ⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩
        rw [Finset.sum_eq_single k₀]
        · rw [dickeVec_apply, ite_eq_left rfl, norm_mul, norm_mul, norm_inv, norm_inv,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg N),
            Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, inv_pow, inv_pow,
            Real.sq_sqrt hN.le, Real.sq_sqrt (Nat.cast_nonneg _)]
        · intro k _ hk
          have hne : hammingWeight x ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
          rw [dickeVec_apply, ite_eq_right hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ k₀) h
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun x : Fin n → Fin 2 ↦
          (⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩ : Fin (n + 1)))
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfilt :
          (Finset.univ.filter fun x : Fin n → Fin 2 ↦
            (⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩ : Fin (n + 1)) = k) =
            Finset.univ.filter fun x : Fin n → Fin 2 ↦ hammingWeight x = k.1 := by
        ext x; simp [Fin.ext_iff]
      have hconst :
          ∀ x ∈ Finset.univ.filter (fun x : Fin n → Fin 2 ↦
              (⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩ : Fin (n + 1)) = k),
            ‖ψ r ⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩‖ ^ 2 *
              ((Nat.choose n (hammingWeight x) : ℝ))⁻¹ =
            ‖ψ r k‖ ^ 2 * ((Nat.choose n k.1 : ℝ))⁻¹ := by
        intro x hx
        have hxk := (Finset.mem_filter.mp hx).2
        have hval : hammingWeight x = k.1 := congrArg Fin.val hxk
        rw [hxk, hval]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfilt,
        card_hammingWeight n k.1, nsmul_eq_mul]
      have hne : (Nat.choose n k.1 : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.2)).ne'
      field_simp [hne]
    simp_rw [hinner, ← Finset.mul_sum]
    change N⁻¹ * dickeNormSq n ψ = 1
    rw [hnorm, inv_mul_cancel₀ hN.ne']
  nlinarith [norm_nonneg (dickePurification n ψ N)]

/-- The rank-two Dicke state `ρ_ψ` is a density matrix whenever `N = ∑_{r,k} |ψ[r][k]|² > 0`. -/
lemma isDensityMatrix_dickeRankTwoState {n : ℕ} {ψ : Fin 2 → Fin (n + 1) → ℂ} {N : ℝ}
    (hN : 0 < N) (hnorm : dickeNormSq n ψ = N) :
    Cslib.Quantum.IsDensityMatrix (dickeRankTwoState n ψ N) := by
  have hdm := Cslib.Quantum.isDensityMatrix_pureState (norm_dickePurification_eq_one hN hnorm)
  exact ⟨Cslib.Quantum.posSemidef_partialTraceLeft hdm.posSemidef,
    (Cslib.Quantum.trace_partialTraceLeft _).trans hdm.trace_eq_one⟩

/-- Explicit `2(2f - n + 1)`-dimensional Hermitian sector block `B_f` of Lemma E5 and Theorem E:
`[B_f]_{(r,i),(c,j)} = N⁻¹ ∑_{k,l} ψ[r][k] conj(ψ[c][l]) K_f(i,j;k,l)`. -/
noncomputable def sectorBlock (n : ℕ) (p : ℝ) (ψ : Fin 2 → Fin (n + 1) → ℂ) (N : ℝ)
    (s : Sector n) :
    Matrix (Fin 2 × Fin (2 * s.1 - n + 1)) (Fin 2 × Fin (2 * s.1 - n + 1)) ℂ :=
  Matrix.of fun a b ↦
    ((N : ℂ)⁻¹) * ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
      ψ a.1 k * star (ψ b.1 l) * (sectorKernel n s p a.2 b.2 k l : ℂ)

/-- Entry evaluation of `sectorBlock`. -/
lemma sectorBlock_apply (n : ℕ) (p : ℝ) (ψ : Fin 2 → Fin (n + 1) → ℂ) (N : ℝ) (s : Sector n)
    (r c : Fin 2) (i j : Fin (2 * s.1 - n + 1)) :
    sectorBlock n p ψ N s (r, i) (c, j) =
      ((N : ℂ)⁻¹) * ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
        ψ r k * star (ψ c l) * (sectorKernel n s p i j k l : ℂ) := by
  rw [sectorBlock, of_apply]

/-- Reference partial trace of `sectorBlock` (Lemma E5, part 2). -/
lemma partialTraceLeft_sectorBlock_apply (n : ℕ) (p : ℝ) (ψ : Fin 2 → Fin (n + 1) → ℂ) (N : ℝ)
    (s : Sector n) (i j : Fin (2 * s.1 - n + 1)) :
    Cslib.Quantum.partialTraceLeft (sectorBlock n p ψ N s) i j =
      ∑ r : Fin 2, sectorBlock n p ψ N s (r, i) (r, j) :=
  Cslib.Quantum.partialTraceLeft_apply _ i j

private lemma dickePurification_pureState_submatrix {n : ℕ} (ψ : Fin 2 → Fin (n + 1) → ℂ)
    {N : ℝ} (hN : 0 < N) (r c : Fin 2) :
    (Cslib.Quantum.pureState (dickePurification n ψ N)).submatrix
        (fun u ↦ (r, u)) (fun v ↦ (c, v)) =
      ((N : ℂ)⁻¹) • ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
        (ψ r k * star (ψ c l)) • dickeOuter n k l := by
  ext x y
  rw [submatrix_apply, Cslib.Quantum.pureState_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply]
  dsimp only [dickePurification]
  have hinv : ((Real.sqrt N : ℝ) : ℂ)⁻¹ * star ((Real.sqrt N : ℝ) : ℂ)⁻¹ = ((N : ℂ)⁻¹) := by
    have hreal : (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ = N⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hN.le]
    simpa [Complex.star_def] using congrArg (Complex.ofReal : ℝ → ℂ) hreal
  simp only [star_mul, star_sum]
  calc
    (((Real.sqrt N : ℝ) : ℂ)⁻¹ * ∑ k : Fin (n + 1), ψ r k * dickeVec n k x) *
        ((∑ l : Fin (n + 1), star (dickeVec n l y) * star (ψ c l)) *
          star ((Real.sqrt N : ℝ) : ℂ)⁻¹)
        = (((Real.sqrt N : ℝ) : ℂ)⁻¹ * star ((Real.sqrt N : ℝ) : ℂ)⁻¹) *
            ((∑ k : Fin (n + 1), ψ r k * dickeVec n k x) *
              (∑ l : Fin (n + 1), star (ψ c l) * star (dickeVec n l y))) := by
          have hcomm :
              (∑ l : Fin (n + 1), star (dickeVec n l y) * star (ψ c l)) =
                ∑ l : Fin (n + 1), star (ψ c l) * star (dickeVec n l y) :=
            Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
          rw [hcomm]; ring
    _ = ((N : ℂ)⁻¹) *
          ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
            (ψ r k * star (ψ c l)) * dickeOuter n k l x y := by
          rw [hinv, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [dickeOuter, of_apply]
          ring
    _ = ((N : ℂ)⁻¹) *
          ∑ k : Fin (n + 1), (∑ l : Fin (n + 1),
            (ψ r k * star (ψ c l)) • dickeOuter n k l) x y := by
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.sum_apply]
          rfl

/-- **Lemma E5 (`lem:reference`)**: For `N > 0`, the extracted reference-coupled sector block of
`(id_ref ⊗ 𝒟_p^{⊗ n})(|Ψ⟩⟨Ψ|)` equals `sectorBlock n p ψ N s`. -/
theorem sectorBlockOfOp_idTensorDepolarizingPower_dickePurification {n : ℕ} (p : ℝ)
    (ψ : Fin 2 → Fin (n + 1) → ℂ) {N : ℝ} (hN : 0 < N) (s : Sector n) :
    sectorBlockOfOp n
        (idTensorDepolarizingPower (Fin 2) n p
          (Cslib.Quantum.pureState (dickePurification n ψ N))) s =
      sectorBlock n p ψ N s := by
  ext ⟨r, i⟩ ⟨c, j⟩
  rw [sectorBlockOfOp_apply, sectorBlock_apply]
  have hsub :
      (idTensorDepolarizingPower (Fin 2) n p
        (Cslib.Quantum.pureState (dickePurification n ψ N))).submatrix
          (fun u ↦ (r, u)) (fun v ↦ (c, v)) =
        depolarizingPower n p
          ((Cslib.Quantum.pureState (dickePurification n ψ N)).submatrix
            (fun u ↦ (r, u)) (fun v ↦ (c, v))) := by
    ext u v
    exact idTensorDepolarizingPower_apply n p _ r c u v
  rw [hsub, dickePurification_pureState_submatrix ψ hN r c, depolarizingPower_smul,
    sectorExtract_smul, Matrix.smul_apply, smul_eq_mul, depolarizingPower_sum, sectorExtract_sum,
    Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [depolarizingPower_sum, sectorExtract_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [depolarizingPower_smul, sectorExtract_smul, Matrix.smul_apply, smul_eq_mul,
    sectorExtract_depolarizingPower_dickeOuter]

private lemma permMatrix_mul_prodMatrix_conjTranspose {n : ℕ} (π : Equiv.Perm (Fin n))
    (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    permMatrix π * (Matrix.of fun x y ↦ ∏ t : Fin n, M t (x t) (y t)) * (permMatrix π)ᴴ =
      Matrix.of fun x y ↦ ∏ t : Fin n, M (π.symm t) (x t) (y t) := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ π)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ π)]
    · have hx : x = (x ∘ π) ∘ π.symm := by funext t; simp
      have hy : y = (y ∘ π) ∘ π.symm := by funext t; simp
      rw [permMatrix_apply, conjTranspose_apply, permMatrix_apply, ite_eq_left hx,
        ite_eq_left hy, star_one, one_mul, mul_one, of_apply, of_apply]
      rw [← Equiv.prod_comp π.symm]
      refine Finset.prod_congr rfl fun t _ ↦ by simp [Function.comp_apply]
    · intro z _ hz
      have hne : x ≠ z ∘ π.symm := by
        intro h; apply hz; funext t
        have ht := congr_fun h (π t); simpa [Function.comp_apply] using ht.symm
      rw [permMatrix_apply, ite_eq_right hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    have hne : y ≠ z ∘ π.symm := by
      intro h; apply hz; funext t
      have ht := congr_fun h (π t); simpa [Function.comp_apply] using ht.symm
    rw [conjTranspose_apply, permMatrix_apply, ite_eq_right hne, star_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma depolarizingPower_commute_permMatrix {n : ℕ} (p : ℝ)
    {A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (π : Equiv.Perm (Fin n))
    (hA : Commute A (permMatrix π)) :
    Commute (depolarizingPower n p A) (permMatrix π) := by
  have hP := permMatrix_conjTranspose_mul_self π
  have hP' : permMatrix π * (permMatrix π)ᴴ = 1 := by
    rw [permMatrix_conjTranspose, permMatrix_mul, mul_inv_cancel, permMatrix_one]
  have hconjA : permMatrix π * A * (permMatrix π)ᴴ = A := by
    rw [← hA.eq, Matrix.mul_assoc, hP', Matrix.mul_one]
  have hbasis (u v : Fin n → Fin 2) :
      Matrix.single u v (1 : ℂ) =
        Matrix.of fun x y ↦ ∏ t : Fin n, Matrix.single (u t) (v t) (1 : ℂ) (x t) (y t) := by
    ext x y
    simp only [of_apply, Matrix.single_apply]
    by_cases h : u = x ∧ v = y
    · rcases h with ⟨rfl, rfl⟩; simp
    · rw [ite_eq_right h]
      have hex : ∃ t, ¬(u t = x t ∧ v t = y t) := by
        by_contra hall; push Not at hall
        exact h ⟨funext fun t ↦ (hall t).1, funext fun t ↦ (hall t).2⟩
      obtain ⟨t, ht⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)).symm
  have hconj_any (X : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
      permMatrix π * depolarizingPower n p X * (permMatrix π)ᴴ =
        depolarizingPower n p (permMatrix π * X * (permMatrix π)ᴴ) := by
    have hdecomp : X = ∑ u : Fin n → Fin 2, ∑ v : Fin n → Fin 2, X u v • Matrix.single u v 1 := by
      ext x y
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]
        · simp
        · intro v _ hv; simp [hv]
        · intro h; exact absurd (Finset.mem_univ y) h
      · intro u _ hu
        exact Finset.sum_eq_zero fun v _ ↦ by simp [hu]
      · intro h; exact absurd (Finset.mem_univ x) h
    conv_lhs => rw [hdecomp]
    conv_rhs => rw [hdecomp]
    simp only [depolarizingPower_sum, depolarizingPower_smul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    congr 1
    rw [hbasis u v, depolarizingPower_tensorProd, permMatrix_mul_prodMatrix_conjTranspose,
      permMatrix_mul_prodMatrix_conjTranspose, depolarizingPower_tensorProd]
  have hconjD : permMatrix π * depolarizingPower n p A * (permMatrix π)ᴴ =
      depolarizingPower n p A := by
    rw [hconj_any A, hconjA]
  change depolarizingPower n p A * permMatrix π = permMatrix π * depolarizingPower n p A
  calc
    depolarizingPower n p A * permMatrix π
        = (permMatrix π * depolarizingPower n p A * (permMatrix π)ᴴ) * permMatrix π := by
          rw [hconjD]
    _ = permMatrix π * depolarizingPower n p A * ((permMatrix π)ᴴ * permMatrix π) := by
          simp only [Matrix.mul_assoc]
    _ = permMatrix π * depolarizingPower n p A := by rw [hP, Matrix.mul_one]

private lemma commute_dickeOuter_permMatrix {n : ℕ} (k l : Fin (n + 1)) (π : Equiv.Perm (Fin n)) :
    Commute (dickeOuter n k l) (permMatrix π) := by
  change dickeOuter n k l * permMatrix π = permMatrix π * dickeOuter n k l
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (y ∘ π.symm),
    Finset.sum_eq_single (x ∘ π)]
  · have hx : x = (x ∘ π) ∘ π.symm := by funext t; simp
    rw [permMatrix_apply, permMatrix_apply, ite_eq_left rfl, ite_eq_left hx, mul_one, one_mul,
      dickeOuter_apply, dickeOuter_apply, dickeVec_apply, dickeVec_apply, dickeVec_apply,
      dickeVec_apply, hammingWeight_comp_perm, hammingWeight_comp_perm]
  · intro z _ hz
    have hne : x ≠ z ∘ π.symm := by
      intro h; apply hz; funext t
      have ht := congr_fun h (π t); simpa [Function.comp_apply] using ht.symm
    rw [permMatrix_apply, ite_eq_right hne, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    rw [permMatrix_apply, ite_eq_right hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Permutation covariance of `(id_ref ⊗ 𝒟_p^{⊗ n})(|Ψ⟩⟨Ψ|)` for any rank-two Dicke purification. -/
lemma commute_idTensorDepolarizingPower_dickePurification_permMatrix {n : ℕ} (p : ℝ)
    (ψ : Fin 2 → Fin (n + 1) → ℂ) {N : ℝ} (hN : 0 < N) (π : Equiv.Perm (Fin n)) :
    Commute
      (idTensorDepolarizingPower (Fin 2) n p (Cslib.Quantum.pureState (dickePurification n ψ N)))
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ permMatrix π) := by
  let Ω := idTensorDepolarizingPower (Fin 2) n p
    (Cslib.Quantum.pureState (dickePurification n ψ N))
  have hsub_comm (r c : Fin 2) :
      Commute (Ω.submatrix (fun u ↦ (r, u)) (fun v ↦ (c, v))) (permMatrix π) := by
    have hsub :
        Ω.submatrix (fun u ↦ (r, u)) (fun v ↦ (c, v)) =
          depolarizingPower n p
            ((Cslib.Quantum.pureState (dickePurification n ψ N)).submatrix
              (fun u ↦ (r, u)) (fun v ↦ (c, v))) := by
      ext u v
      exact idTensorDepolarizingPower_apply n p _ r c u v
    rw [hsub]
    refine depolarizingPower_commute_permMatrix p π ?_
    rw [dickePurification_pureState_submatrix ψ hN r c]
    refine Commute.smul_left (Commute.sum_left _ _ _ fun k _ ↦
      Commute.sum_left _ _ _ fun l _ ↦ Commute.smul_left (commute_dickeOuter_permMatrix k l π) _) _
  change Ω * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ permMatrix π) =
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ permMatrix π) * Ω
  ext ⟨r, x⟩ ⟨c, y⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_eq_single c, Finset.sum_eq_single r]
  · have h := congr_fun (congr_fun (hsub_comm r c).eq x) y
    simpa [Matrix.mul_apply, kroneckerMap_apply] using h
  · intro r' _ hr'
    exact Finset.sum_eq_zero fun z _ ↦ by
      simp [kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hr')]
  · intro h; exact absurd (Finset.mem_univ r) h
  · intro c' _ hc'
    exact Finset.sum_eq_zero fun z _ ↦ by
      simp [kroneckerMap_apply, Matrix.one_apply_ne hc']
  · intro h; exact absurd (Finset.mem_univ c) h

/-- **Theorem E (`exact block formula`)**: For any rank-two Dicke purification `|Ψ⟩` with
`N = ∑_{r,k} |ψ[r][k]|² > 0` and any `p ∈ [0, 1/3]`, the joint channel output
`Ω = (id_ref ⊗ 𝒟_p^{⊗ n})(|Ψ⟩⟨Ψ|)` is unitarily equivalent to `⨁_f B_f ⊗ I_{m_f}` via
`schurWeylRefUnitary (Fin 2) n`, every block `B_f` and partial trace `Tr_ref B_f` is positive
semidefinite with real trace at most `1`, `∑_f m_f Tr(B_f) = 1`, and
`I_c(ρ_ψ, 𝒟_p^{⊗ n}) = ∑_f m_f [S(Tr_ref B_f) - S(B_f)]`. -/
theorem exact_block_formula {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3)
    (ψ : Fin 2 → Fin (n + 1) → ℂ) {N : ℝ} (hN : 0 < N) (hnorm : dickeNormSq n ψ = N) :
    let Ω := idTensorDepolarizingPower (Fin 2) n p
      (Cslib.Quantum.pureState (dickePurification n ψ N))
    let B := sectorBlock n p ψ N
    schurWeylRefUnitary (Fin 2) n * Ω * (schurWeylRefUnitary (Fin 2) n)ᴴ =
        schurRefBlockDiag (Fin 2) n B ∧
      (∀ s : Sector n, (B s).PosSemidef ∧ (Cslib.Quantum.partialTraceLeft (B s)).PosSemidef) ∧
      (∑ s : Sector n, (spechtDim n s.1 : ℂ) * (B s).trace) = 1 ∧
      (∀ s : Sector n, (B s).trace.re ≤ 1 ∧
        (Cslib.Quantum.partialTraceLeft (B s)).trace.re ≤ 1) ∧
      depolarizingCoherentInfo n p (dickeRankTwoState n ψ N) =
        ∑ s : Sector n, (spechtDim n s.1 : ℝ) *
          (Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft (B s)) -
            Cslib.Quantum.vonNeumannEntropy (B s)) := by
  intro Ω B
  have hcomm : ∀ π : Equiv.Perm (Fin n),
      Commute Ω ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ permMatrix π) :=
    commute_idTensorDepolarizingPower_dickePurification_permMatrix p ψ hN
  have hΩ_dm : Cslib.Quantum.IsDensityMatrix Ω :=
    isDensityMatrix_idTensorDepolarizingPower hp0 hp1
      (Cslib.Quantum.isDensityMatrix_pureState (norm_dickePurification_eq_one hN hnorm))
  have hB_eq : sectorBlockOfOp n Ω = B :=
    funext fun s ↦ sectorBlockOfOp_idTensorDepolarizingPower_dickePurification p ψ hN s
  have hcov := schurWeyl_covariance Ω hcomm
  have hent := vonNeumannEntropy_schurWeyl_covariance hΩ_dm.posSemidef hcomm
  rw [hB_eq] at hcov hent
  have hpsd : ∀ s : Sector n,
      (B s).PosSemidef ∧ (Cslib.Quantum.partialTraceLeft (B s)).PosSemidef := by
    intro s
    have hBs : (B s).PosSemidef := by
      have h := posSemidef_sectorBlockOfOp hΩ_dm.posSemidef s
      rwa [hB_eq] at h
    exact ⟨hBs, Cslib.Quantum.posSemidef_partialTraceLeft hBs⟩
  have htr_sum : (∑ s : Sector n, (spechtDim n s.1 : ℂ) * (B s).trace) = 1 :=
    hcov.2.2.symm.trans hΩ_dm.trace_eq_one
  have htr_le : ∀ s : Sector n, (B s).trace.re ≤ 1 ∧
      (Cslib.Quantum.partialTraceLeft (B s)).trace.re ≤ 1 := by
    intro s
    have hsum_re : ∑ s' : Sector n, (spechtDim n s'.1 : ℝ) * (B s').trace.re = 1 := by
      have h := congrArg Complex.re htr_sum
      simpa [Complex.re_sum] using h
    have hnn (s' : Sector n) : 0 ≤ (B s').trace.re := by
      have ht := (hpsd s').1.trace_nonneg
      exact (RCLike.nonneg_iff.mp ht).1
    have hsingle : (spechtDim n s.1 : ℝ) * (B s).trace.re ≤ 1 := by
      rw [← hsum_re]
      exact Finset.single_le_sum (f := fun s' : Sector n ↦ (spechtDim n s'.1 : ℝ) * (B s').trace.re)
        (fun s' _ ↦ mul_nonneg (Nat.cast_nonneg _) (hnn s')) (Finset.mem_univ s)
    have hge1 : (1 : ℝ) ≤ (spechtDim n s.1 : ℝ) :=
      Nat.one_le_cast.mpr (spechtDim_pos (sector_two_mul_ge s) (sector_le s))
    have hle1 : (B s).trace.re ≤ 1 := by nlinarith [hnn s]
    exact ⟨hle1, by rw [Cslib.Quantum.trace_partialTraceLeft]; exact hle1⟩
  have hIc :
      depolarizingCoherentInfo n p (dickeRankTwoState n ψ N) =
        ∑ s : Sector n, (spechtDim n s.1 : ℝ) *
          (Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceLeft (B s)) -
            Cslib.Quantum.vonNeumannEntropy (B s)) := by
    have hρ_psd := (isDensityMatrix_dickeRankTwoState hN hnorm).posSemidef
    rw [depolarizingCoherentInfo_eq_of_purification hp0 hp1 hρ_psd
      (dickePurification n ψ N) rfl]
    change Cslib.Quantum.vonNeumannEntropy
        (depolarizingPower n p
          (Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState (dickePurification n ψ N)))) -
        Cslib.Quantum.vonNeumannEntropy Ω = _
    rw [← partialTraceLeft_idTensorDepolarizingPower, hent.1, hent.2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  exact ⟨hcov.1, hpsd, htr_sum, htr_le, hIc⟩

end Papers.arxiv_2608_15870
