module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacky Cresson, Jordy Palafox, "Variance of
   vector fields -- Definition and properties", arXiv:2601.05382,
   https://arxiv.org/abs/2601.05382. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05382.VectorFields

import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Formal Operator `ε`-Series and Hadamard's Lemma

Formalizes the formal `ε`-series of linear operators, exponential `exp(ε θ)`, right-adjoint
brackets `ad_θ(Y) = [Y, θ]`, and Hadamard's lemma from Section 2 of
Jacky Cresson and Jordy Palafox, "Variance of vector fields -- Definition and properties"
(`arXiv:2601.05382`).

## Main declarations

- `Papers.arxiv_2601_05382.OpSeries`: formal `ε`-power series of `ℂ`-linear endomorphisms
  on `FormalSeries d`, with associative multiplication `OpSeries.mul_assoc`.
- `Papers.arxiv_2601_05382.expOp`, `Papers.arxiv_2601_05382.expOp_smul_mul`,
  `Papers.arxiv_2601_05382.expOp_mul_neg`: formal exponential `exp(ε θ)` and group law.
- `Papers.arxiv_2601_05382.adRight`, `Papers.arxiv_2601_05382.expAdSeries`,
  `Papers.arxiv_2601_05382.expNeg_mul_const_mul_exp`,
  `Papers.arxiv_2601_05382.expAdSeries_linearVF_of_resonant`:
  right-adjoint `ad_θ(Y) = [Y, θ]`, Hadamard expansion `exp(-ε θ) Y exp(ε θ) = expAdSeries θ Y`,
  and invariance when `[θ, X_lin] = 0`.

## Source correspondence

- `main.tex` (`\label{infini}`, lines 156–186).
- `arXiv:2601.05382` (2026). All proofs run under standard Lean axioms.

## Formalization Notes

- Line 158–163 defines `exp(θ)(Y) = ∑ (1/r!) ad_θ^r(Y)` with `ad_θ(Y) = [Y, θ] = Yθ - θY`,
  which equals `exp(-θ) Y exp(θ)` (proven in `expNeg_mul_const_mul_exp`), whereas line 189
  writes `U_{ε,c} X U_{ε,c}⁻¹`.
-/

public section

namespace Papers.arxiv_2601_05382

open MvPowerSeries

/-! ### 1. Formal `ε`-series of operators -/

/-- Formal power series `∑_{k ≥ 0} ε^k F_k` of `ℂ`-linear endomorphisms on `FormalSeries d`. -/
@[ext]
structure OpSeries (d : ℕ) where
  /-- The coefficient endomorphism at `ε^k`. -/
  coeff : ℕ → Module.End ℂ (FormalSeries d)

namespace OpSeries

variable {d : ℕ}

instance : Zero (OpSeries d) := ⟨⟨0⟩⟩
instance : One (OpSeries d) := ⟨⟨fun k ↦ if k = 0 then LinearMap.id else 0⟩⟩
instance : Add (OpSeries d) := ⟨fun F G ↦ ⟨fun k ↦ F.coeff k + G.coeff k⟩⟩
instance : Neg (OpSeries d) := ⟨fun F ↦ ⟨fun k ↦ -F.coeff k⟩⟩
instance : Sub (OpSeries d) := ⟨fun F G ↦ ⟨fun k ↦ F.coeff k - G.coeff k⟩⟩
instance : SMul ℂ (OpSeries d) := ⟨fun c F ↦ ⟨fun k ↦ c • F.coeff k⟩⟩
instance : Mul (OpSeries d) :=
  ⟨fun F G ↦ ⟨fun k ↦ ∑ ij ∈ Finset.antidiagonal k, F.coeff ij.1 ∘ₗ G.coeff ij.2⟩⟩

@[simp] theorem coeff_zero (k : ℕ) : (0 : OpSeries d).coeff k = 0 := by rfl
@[simp] theorem coeff_one (k : ℕ) :
    (1 : OpSeries d).coeff k = if k = 0 then LinearMap.id else 0 := by rfl
@[simp] theorem coeff_add (F G : OpSeries d) (k : ℕ) :
    (F + G).coeff k = F.coeff k + G.coeff k := by rfl
@[simp] theorem coeff_neg (F : OpSeries d) (k : ℕ) :
    (-F).coeff k = -F.coeff k := by rfl
@[simp] theorem coeff_sub (F G : OpSeries d) (k : ℕ) :
    (F - G).coeff k = F.coeff k - G.coeff k := by rfl
@[simp] theorem coeff_smul (c : ℂ) (F : OpSeries d) (k : ℕ) :
    (c • F).coeff k = c • F.coeff k := by rfl
theorem coeff_mul (F G : OpSeries d) (k : ℕ) :
    (F * G).coeff k = ∑ ij ∈ Finset.antidiagonal k, F.coeff ij.1 ∘ₗ G.coeff ij.2 := by rfl

theorem coeff_mul_range (F G : OpSeries d) (k : ℕ) :
    (F * G).coeff k = ∑ i ∈ Finset.range (k + 1), F.coeff i ∘ₗ G.coeff (k - i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦ F.coeff i ∘ₗ G.coeff j]

/-- Constant (order-0 in `ε`) operator embedded into `OpSeries d`. -/
def const (T : Module.End ℂ (FormalSeries d)) : OpSeries d :=
  ⟨fun k ↦ if k = 0 then T else 0⟩

@[simp] theorem coeff_const (T : Module.End ℂ (FormalSeries d)) (k : ℕ) :
    (const T).coeff k = if k = 0 then T else 0 := by rfl

@[simp] theorem coeff_const_mul (T : Module.End ℂ (FormalSeries d)) (G : OpSeries d) (k : ℕ) :
    (const T * G).coeff k = T ∘ₗ G.coeff k := by
  rw [coeff_mul_range, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h

@[simp] theorem coeff_mul_const (F : OpSeries d) (T : Module.End ℂ (FormalSeries d)) (k : ℕ) :
    (F * const T).coeff k = F.coeff k ∘ₗ T := by
  rw [coeff_mul_range, Finset.sum_eq_single k]
  · simp
  · intro i hi hik
    have hki : k - i ≠ 0 := by rw [Finset.mem_range] at hi; omega
    simp [hki]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h

theorem mul_assoc (F G H : OpSeries d) : (F * G) * H = F * (G * H) := by
  refine OpSeries.ext (funext fun k ↦ LinearMap.ext fun x ↦ ?_)
  simp only [coeff_mul_range, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  have h1 :
      (∑ p ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (p + 1),
          F.coeff j (G.coeff (p - j) (H.coeff (k - p) x))) =
        ∑ pj ∈ (Finset.range (k + 1)).sigma (fun p ↦ Finset.range (p + 1)),
          F.coeff pj.2 (G.coeff (pj.1 - pj.2) (H.coeff (k - pj.1) x)) :=
    Finset.sum_sigma' (Finset.range (k + 1)) (fun p ↦ Finset.range (p + 1))
      fun p j ↦ F.coeff j (G.coeff (p - j) (H.coeff (k - p) x))
  have h2 :
      (∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k - j + 1),
          F.coeff j (G.coeff m (H.coeff (k - j - m) x))) =
        ∑ jm ∈ (Finset.range (k + 1)).sigma (fun j ↦ Finset.range (k - j + 1)),
          F.coeff jm.1 (G.coeff jm.2 (H.coeff (k - jm.1 - jm.2) x)) :=
    Finset.sum_sigma' (Finset.range (k + 1)) (fun j ↦ Finset.range (k - j + 1))
      fun j m ↦ F.coeff j (G.coeff m (H.coeff (k - j - m) x))
  rw [h1, h2]
  refine Finset.sum_nbij'
    (fun ⟨p, j⟩ ↦ ⟨j, p - j⟩)
    (fun ⟨j, m⟩ ↦ ⟨j + m, j⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p, j⟩ hpj
    simp only [Finset.mem_sigma, Finset.mem_range] at hpj ⊢
    omega
  · rintro ⟨j, m⟩ hjm
    simp only [Finset.mem_sigma, Finset.mem_range] at hjm ⊢
    omega
  · rintro ⟨p, j⟩ hpj
    simp only [Finset.mem_sigma, Finset.mem_range] at hpj
    refine Sigma.ext (by dsimp only; omega) HEq.rfl
  · rintro ⟨j, m⟩ hjm
    simp only [Finset.mem_sigma, Finset.mem_range] at hjm
    refine Sigma.ext rfl (heq_of_eq (by dsimp only; omega))
  · rintro ⟨p, j⟩ hpj
    simp only [Finset.mem_sigma, Finset.mem_range] at hpj
    have hsub : k - j - (p - j) = k - p := by omega
    dsimp only
    rw [hsub]

theorem one_mul (F : OpSeries d) : 1 * F = F := by
  ext k x e
  have h1 : (1 : OpSeries d) = const LinearMap.id := by ext j; rfl
  rw [h1, coeff_const_mul, LinearMap.id_comp]

theorem mul_one (F : OpSeries d) : F * 1 = F := by
  ext k x e
  have h1 : (1 : OpSeries d) = const LinearMap.id := by ext j; rfl
  rw [h1, coeff_mul_const, LinearMap.comp_id]

end OpSeries

/-! ### 2. Formal exponentials `exp(ε θ)` and Hadamard's lemma -/

section Exponential

variable {d : ℕ}

/-- Formal exponential `exp(ε θ) = ∑_{r ≥ 0} (r!)⁻¹ ε^r θ^r` in `OpSeries d`. -/
noncomputable def expOp (theta : Module.End ℂ (FormalSeries d)) : OpSeries d :=
  ⟨fun r ↦ (r.factorial : ℂ)⁻¹ • (theta ^ r)⟩

/-- Defining formula for `expOp`. -/
theorem coeff_expOp (theta : Module.End ℂ (FormalSeries d)) (r : ℕ) :
    (expOp theta).coeff r = (r.factorial : ℂ)⁻¹ • (theta ^ r) := by rfl

@[simp] theorem coeff_expOp_zero (theta : Module.End ℂ (FormalSeries d)) :
    (expOp theta).coeff 0 = LinearMap.id := by
  simp [coeff_expOp, Module.End.one_eq_id]

@[simp] theorem coeff_expOp_one (theta : Module.End ℂ (FormalSeries d)) :
    (expOp theta).coeff 1 = theta := by
  simp [coeff_expOp]

private lemma choose_inv_factorial (k i : ℕ) (hik : i ≤ k) :
    ((i.factorial : ℂ)⁻¹) * (((k - i).factorial : ℂ)⁻¹) =
      (k.factorial : ℂ)⁻¹ * (k.choose i : ℂ) := by
  have hcb : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) =
      (k.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  rw [← hcb]
  have hi0 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hki0 : ((k - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
  have hc0 : (k.choose i : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hik).ne'
  field_simp [hi0, hki0, hc0]

/-- Multiplication of `expOp` satisfies `expOp (a • θ) * expOp (b • θ) = expOp ((a + b) • θ)`. -/
theorem expOp_smul_mul (a b : ℂ) (theta : Module.End ℂ (FormalSeries d)) :
    expOp (a • theta) * expOp (b • theta) = expOp ((a + b) • theta) := by
  refine OpSeries.ext (funext fun k ↦ ?_)
  rw [OpSeries.coeff_mul_range, coeff_expOp]
  have hpow_add : ∀ i ∈ Finset.range (k + 1),
      (expOp (a • theta)).coeff i ∘ₗ (expOp (b • theta)).coeff (k - i) =
      ((k.factorial : ℂ)⁻¹ * (a ^ i * b ^ (k - i) * (k.choose i : ℂ))) • (theta ^ k) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcomp : (theta ^ i) ∘ₗ (theta ^ (k - i)) = theta ^ k := by
      rw [← Module.End.mul_eq_comp, ← pow_add, Nat.add_sub_of_le hik]
    rw [coeff_expOp, coeff_expOp, smul_pow, smul_pow, LinearMap.smul_comp, LinearMap.comp_smul,
      LinearMap.smul_comp, LinearMap.comp_smul, hcomp, smul_smul, smul_smul, smul_smul]
    congr 1
    calc (i.factorial : ℂ)⁻¹ * ((k - i).factorial : ℂ)⁻¹ * a ^ i * b ^ (k - i)
        = ((i.factorial : ℂ)⁻¹ * ((k - i).factorial : ℂ)⁻¹) * (a ^ i * b ^ (k - i)) := by ring
      _ = ((k.factorial : ℂ)⁻¹ * (k.choose i : ℂ)) * (a ^ i * b ^ (k - i)) := by
          rw [choose_inv_factorial k i hik]
      _ = (k.factorial : ℂ)⁻¹ * (a ^ i * b ^ (k - i) * (k.choose i : ℂ)) := by ring
  rw [Finset.sum_congr rfl hpow_add, ← Finset.sum_smul, ← Finset.mul_sum, ← add_pow a b k,
    smul_pow, smul_smul]

/-- `expOp θ * expOp (-θ) = 1`. -/
theorem expOp_mul_neg (theta : Module.End ℂ (FormalSeries d)) :
    expOp theta * expOp (-theta) = 1 := by
  have h := expOp_smul_mul (1 : ℂ) (-1 : ℂ) theta
  simp only [one_smul, neg_smul, add_neg_cancel, zero_smul] at h
  rw [h]
  ext k
  rw [coeff_expOp, OpSeries.coeff_one]
  split_ifs with hk
  · subst hk; simp [Module.End.one_eq_id]
  · simp [zero_pow hk]

/-- `expOp (-θ) * expOp θ = 1`. -/
theorem expOp_neg_mul (theta : Module.End ℂ (FormalSeries d)) :
    expOp (-theta) * expOp theta = 1 := by
  have h := expOp_mul_neg (-theta)
  rwa [neg_neg] at h

/-- The right-adjoint operator `ad_θ(Y) = [Y, θ] = Y ∘ θ - θ ∘ Y` matching `(ad_θ)` in the source.
-/
def adRight (theta Y : Module.End ℂ (FormalSeries d)) : Module.End ℂ (FormalSeries d) :=
  Y ∘ₗ theta - theta ∘ₗ Y

/-- Defining formula for `adRight`. -/
theorem adRight_def (theta Y : Module.End ℂ (FormalSeries d)) :
    adRight theta Y = Y ∘ₗ theta - theta ∘ₗ Y := by rfl

@[simp] theorem adRight_add (theta Y₁ Y₂ : Module.End ℂ (FormalSeries d)) :
    adRight theta (Y₁ + Y₂) = adRight theta Y₁ + adRight theta Y₂ := by
  simp only [adRight_def, LinearMap.add_comp, LinearMap.comp_add]
  abel

@[simp] theorem adRight_smul (theta : Module.End ℂ (FormalSeries d)) (c : ℂ)
    (Y : Module.End ℂ (FormalSeries d)) :
    adRight theta (c • Y) = c • adRight theta Y := by
  simp only [adRight_def, LinearMap.smul_comp, LinearMap.comp_smul, smul_sub]

/-- On `FormalVF d`, `adRight` of derivations is the Lie bracket `[Y, θ]`. -/
theorem adRight_derivation (theta Y : FormalVF d) :
    adRight theta.toLinearMap Y.toLinearMap = (⁅Y, theta⁆ : FormalVF d).toLinearMap := by
  refine LinearMap.ext fun f ↦ ?_
  rw [adRight_def, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    Derivation.coeFn_coe, Derivation.coeFn_coe, Derivation.coeFn_coe, Derivation.commutator_apply]

/-- The formal adjoint exponential `∑_{r ≥ 0} (r!)⁻¹ ε^r (ad_θ)^r(Y)`. -/
noncomputable def expAdSeries (theta Y : Module.End ℂ (FormalSeries d)) : OpSeries d :=
  ⟨fun r ↦ (r.factorial : ℂ)⁻¹ • (adRight theta)^[r] Y⟩

/-- Defining formula for `expAdSeries`. -/
theorem coeff_expAdSeries (theta Y : Module.End ℂ (FormalSeries d)) (r : ℕ) :
    (expAdSeries theta Y).coeff r = (r.factorial : ℂ)⁻¹ • (adRight theta)^[r] Y := by rfl

private lemma adRight_iterate_eq_sum (theta Y : Module.End ℂ (FormalSeries d)) (k : ℕ) :
    (adRight theta)^[k] Y =
      ∑ i ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ i * (k.choose i : ℂ)) • ((theta ^ i) ∘ₗ Y ∘ₗ (theta ^ (k - i))) := by
  induction k with
  | zero => simp [Module.End.one_eq_id]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have hcomp_sum : ∀ (S : Finset ℕ) (F : ℕ → Module.End ℂ (FormalSeries d))
        (T : Module.End ℂ (FormalSeries d)),
        (∑ i ∈ S, F i) ∘ₗ T = ∑ i ∈ S, F i ∘ₗ T := by
      intro S F T; ext x; simp [LinearMap.sum_apply]
    have hsum_comp : ∀ (S : Finset ℕ) (T : Module.End ℂ (FormalSeries d))
        (F : ℕ → Module.End ℂ (FormalSeries d)),
        T ∘ₗ (∑ i ∈ S, F i) = ∑ i ∈ S, T ∘ₗ F i := by
      intro S T F; ext x; simp [LinearMap.sum_apply, map_sum]
    have step : adRight theta (∑ i ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ i * (k.choose i : ℂ)) • ((theta ^ i) ∘ₗ Y ∘ₗ (theta ^ (k - i)))) =
      ∑ i ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ i * (k.choose i : ℂ)) • ((theta ^ i) ∘ₗ Y ∘ₗ (theta ^ (k + 1 - i))) +
      ∑ i ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ (i + 1) * (k.choose i : ℂ)) •
          ((theta ^ (i + 1)) ∘ₗ Y ∘ₗ (theta ^ (k - i))) := by
      rw [adRight_def, hcomp_sum, hsum_comp, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [LinearMap.smul_comp, LinearMap.comp_assoc, LinearMap.comp_assoc]
        have hpow : (theta ^ (k - i)) ∘ₗ theta = theta ^ (k + 1 - i) := by
          have : k + 1 - i = (k - i) + 1 := by omega
          rw [this, pow_succ, Module.End.mul_eq_comp]
        rw [hpow]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [LinearMap.comp_smul, ← neg_smul, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
        have hpow : theta ∘ₗ (theta ^ i) = theta ^ (i + 1) := by
          rw [pow_succ', Module.End.mul_eq_comp]
        rw [hpow, pow_succ']
        congr 1
        ring
    rw [step]
    have hcomb : ∀ x ∈ Finset.range k,
        ((-1 : ℂ) ^ (x + 1) * (k.choose (x + 1) : ℂ)) •
          ((theta ^ (x + 1)) ∘ₗ Y ∘ₗ (theta ^ (k + 1 - (x + 1)))) +
        ((-1 : ℂ) ^ (x + 1) * (k.choose x : ℂ)) •
          ((theta ^ (x + 1)) ∘ₗ Y ∘ₗ (theta ^ (k - x))) =
        ((-1 : ℂ) ^ (x + 1) * ((k + 1).choose (x + 1) : ℂ)) •
          ((theta ^ (x + 1)) ∘ₗ Y ∘ₗ (theta ^ (k + 1 - (x + 1)))) := by
      intro x _
      have hsub : k - x = k + 1 - (x + 1) := by omega
      rw [hsub, ← add_smul, ← mul_add, add_comm (k.choose (x + 1) : ℂ) (k.choose x : ℂ),
        ← Nat.cast_add, ← Nat.choose_succ_succ']
    have hsums : ∑ x ∈ Finset.range k,
        ((-1 : ℂ) ^ (x + 1) * (k.choose (x + 1) : ℂ)) •
          ((theta ^ (x + 1)) ∘ₗ Y ∘ₗ (theta ^ (k + 1 - (x + 1)))) +
      ∑ x ∈ Finset.range k,
        ((-1 : ℂ) ^ (x + 1) * (k.choose x : ℂ)) •
          ((theta ^ (x + 1)) ∘ₗ Y ∘ₗ (theta ^ (k - x))) =
      ∑ x ∈ Finset.range k,
        ((-1 : ℂ) ^ (x + 1) * ((k + 1).choose (x + 1) : ℂ)) •
          ((theta ^ (x + 1)) ∘ₗ Y ∘ₗ (theta ^ (k + 1 - (x + 1)))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hcomb
    rw [Finset.sum_range_succ' (fun i ↦
          ((-1 : ℂ) ^ i * (k.choose i : ℂ)) • ((theta ^ i) ∘ₗ Y ∘ₗ (theta ^ (k + 1 - i)))),
      Finset.sum_range_succ (fun i ↦
          ((-1 : ℂ) ^ (i + 1) * (k.choose i : ℂ)) •
            ((theta ^ (i + 1)) ∘ₗ Y ∘ₗ (theta ^ (k - i)))),
      Finset.sum_range_succ' (fun i ↦
          ((-1 : ℂ) ^ i * ((k + 1).choose i : ℂ)) •
            ((theta ^ i) ∘ₗ Y ∘ₗ (theta ^ (k + 1 - i)))),
      Finset.sum_range_succ (fun x ↦
          ((-1 : ℂ) ^ (x + 1) * ((k + 1).choose (x + 1) : ℂ)) •
            ((theta ^ (x + 1)) ∘ₗ Y ∘ₗ (theta ^ (k + 1 - (x + 1)))))]
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.choose_self, Nat.sub_self, pow_zero,
      one_mul, Nat.sub_zero, one_smul]
    have hrearg : ∀ A B C D : Module.End ℂ (FormalSeries d),
        (A + B) + (C + D) = B + (A + C) + D := fun A B C D ↦ by abel
    rw [hrearg, hsums]
    have htail : (((-1 : ℂ) ^ (k + 1) * 1) • ((theta ^ (k + 1)) ∘ₗ Y ∘ₗ (1 : Module.End ℂ _))) =
        ((-1 : ℂ) ^ (k + 1) • ((theta ^ (k + 1)) ∘ₗ Y ∘ₗ 1)) := by
      simp
    have hidx : ∀ x, k + 1 - (x + 1) = k - x := fun x ↦ by omega
    simp_rw [htail, hidx]
    abel

/-- Hadamard's lemma for formal operator exponentials:
`exp(-ε θ) Y exp(ε θ) = ∑_{r ≥ 0} (r!)⁻¹ ε^r (ad_θ)^r(Y)`. -/
theorem expNeg_mul_const_mul_exp (theta Y : Module.End ℂ (FormalSeries d)) :
    expOp (-theta) * OpSeries.const Y * expOp theta = expAdSeries theta Y := by
  refine OpSeries.ext (funext fun k ↦ ?_)
  rw [OpSeries.coeff_mul_range, coeff_expAdSeries, adRight_iterate_eq_sum, Finset.smul_sum]
  have h1 : ∀ i ∈ Finset.range (k + 1),
      (expOp (-theta) * OpSeries.const Y).coeff i ∘ₗ (expOp theta).coeff (k - i) =
      ((k.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ i * (k.choose i : ℂ))) •
        ((theta ^ i) ∘ₗ Y ∘ₗ (theta ^ (k - i))) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [OpSeries.coeff_mul_const, coeff_expOp, coeff_expOp, show -theta = (-1 : ℂ) • theta by
      simp, smul_pow]
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, LinearMap.comp_assoc]
    congr 1
    calc ((k - i).factorial : ℂ)⁻¹ * ((i.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ i)
        = (-1 : ℂ) ^ i * ((i.factorial : ℂ)⁻¹ * ((k - i).factorial : ℂ)⁻¹) := by ring
      _ = (-1 : ℂ) ^ i * ((k.factorial : ℂ)⁻¹ * (k.choose i : ℂ)) := by
          rw [choose_inv_factorial k i hik]
      _ = (k.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ i * (k.choose i : ℂ)) := by ring
  rw [Finset.sum_congr rfl h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul]

/-- If `[Y, θ] = 0`, then `exp(θ)(Y) = Y`. -/
theorem expAdSeries_eq_const_of_comm {theta Y : Module.End ℂ (FormalSeries d)}
    (hcomm : adRight theta Y = 0) :
    expAdSeries theta Y = OpSeries.const Y := by
  ext k
  rw [coeff_expAdSeries, OpSeries.coeff_const]
  cases k with
  | zero => simp
  | succ k =>
    have hiter : (adRight theta)^[k + 1] Y = 0 := by
      clear * - hcomm
      induction k with
      | zero => simpa using hcomm
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, adRight_def, LinearMap.zero_comp, LinearMap.comp_zero,
          sub_zero]
    simp [hiter]

/-- If `θ` is resonant with respect to `X_lin`, i.e. `[θ, X_lin] = 0`, then `exp(θ)(X_lin) = X_lin`.
-/
theorem expAdSeries_linearVF_of_resonant (lam : Fin d → ℂ) {theta : FormalVF d}
    (hres : ⁅theta, linearVF lam⁆ = 0) :
    expAdSeries theta.toLinearMap (linearVF lam).toLinearMap =
      OpSeries.const (linearVF lam).toLinearMap := by
  apply expAdSeries_eq_const_of_comm
  rw [adRight_derivation, ← lie_skew, hres, neg_zero]
  rfl

end Exponential

end Papers.arxiv_2601_05382
