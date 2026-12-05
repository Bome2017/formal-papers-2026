module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "A full $p^{4r}$
   supercongruence tower for a level-three symmetric-cube hypergeometric sequence",
   arXiv:2606.15462, https://arxiv.org/abs/2606.15462. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.EtaQuotient
public import PaperLib.NumberTheory.ModularForms.EtaQuotientCusp
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.NumberTheory.ModularForms.Fricke.Matrix
public import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# Core Definitions for the Level-Three Symmetric-Cube Supercongruence Tower

This module defines the fundamental sequences, eta quotients, Dirichlet characters, differential
and Cartier/Verschiebung operators, determinant-normalized slash action, Fricke involution,
weakly holomorphic modular forms on `Γ₀(3)` with character `χ₃`, and prime-power Hecke operators
for the supercongruence tower `A_{m p^r} ≡ A_{m p^{r-1}} (mod p^{4r})`.

## Main definitions

* `Papers.«arxiv-2606.15462».hypergeomCubeCoeff`: coefficients `A_n` of
  `₂F₁(1/3, 1/3; 1; 27 z)³ = ∑_{n ≥ 0} A_n z^n`.
* `Papers.«arxiv-2606.15462».altHypergeomCubeCoeff`: alternating coefficients `B_n = (-1)^n A_n`.
* `Papers.«arxiv-2606.15462».chi3`: the quadratic Dirichlet character `χ₃(n) = (n / 3)` modulo `3`.
* `Papers.«arxiv-2606.15462».hauptmodulT`: the level-three Hauptmodul `t(τ) = η(3τ)¹² / η(τ)¹²`.
* `Papers.«arxiv-2606.15462».weightThreeTheta`: the eta quotient `Θ(τ) = η(τ)⁹ / η(3τ)³`.
* `Papers.«arxiv-2606.15462».formC`: the weight-five form `C(τ) = Θ(τ) D t(τ) / t(τ)`.
* `Papers.«arxiv-2606.15462».cartierOp`, `Papers.«arxiv-2606.15462».verschiebungOp`: the Cartier
  operator `Λ_p` and Verschiebung operator `V_p` on formal Laurent series.
* `Papers.«arxiv-2606.15462».LaurentCongrMod`: coefficientwise congruence modulo `p^k` in
  `ℤ_{(p)}((q))`.
* `Papers.«arxiv-2606.15462».detSlash`, `Papers.«arxiv-2606.15462».frickeW3`: determinant-normalized
  slash action and the Fricke involution `W₃` of level `3`.
* `Papers.«arxiv-2606.15462».WeaklyHolomorphicModularFormGamma0ThreeChi3`: the space
  `M₅^!(Γ₀(3), χ₃)` of weakly holomorphic modular forms of weight `5` and character `χ₃`.
* `Papers.«arxiv-2606.15462».heckePrimePower`: prime-power Hecke operators `T_{p^a}` in weight `5`
  with character `χ₃`.

## Source correspondence

* Conventions, Sections 1–6 (`a395287_full_p4r_tower_arxiv_v1_3.tex`,
  `arXiv:2606.15462`).
-/

public section

open Complex UpperHalfPlane HahnSeries PowerSeries
open scoped Manifold MatrixGroups ModularForm LaurentSeries

namespace Papers.arxiv_2606_15462

/-! ### 1. Hypergeometric Cube Coefficients -/

/-- The formal power series `₂F₁(1/3, 1/3; 1; 27 z)³ ∈ ℚ⟦X⟧`. -/
noncomputable def hypergeomCubeSeries : PowerSeries ℚ :=
  (PowerSeries.mk fun n ↦
    ordinaryHypergeometricCoefficient (1 / 3 : ℚ) (1 / 3 : ℚ) 1 n * (27 : ℚ) ^ n) ^ 3

/-- Unfolded definition of `hypergeomCubeSeries`. -/
theorem hypergeomCubeSeries_def :
    hypergeomCubeSeries =
      (PowerSeries.mk fun n ↦
        ordinaryHypergeometricCoefficient (1 / 3 : ℚ) (1 / 3 : ℚ) 1 n * (27 : ℚ) ^ n) ^ 3 := by
  rw [hypergeomCubeSeries]

/-- The `n`-th coefficient `A_n` in `₂F₁(1/3, 1/3; 1; 27 z)³ = ∑_{n ≥ 0} A_n z^n`. -/
noncomputable def hypergeomCubeCoeff (n : ℕ) : ℚ :=
  hypergeomCubeSeries.coeff n

/-- Unfolded definition of `hypergeomCubeCoeff`. -/
theorem hypergeomCubeCoeff_def (n : ℕ) :
    hypergeomCubeCoeff n = hypergeomCubeSeries.coeff n := by
  rw [hypergeomCubeCoeff]

/-- The alternating coefficient `B_n = (-1)^n A_n`. -/
noncomputable def altHypergeomCubeCoeff (n : ℕ) : ℚ :=
  (-1 : ℚ) ^ n * hypergeomCubeCoeff n

/-- Unfolded definition of `altHypergeomCubeCoeff`. -/
theorem altHypergeomCubeCoeff_def (n : ℕ) :
    altHypergeomCubeCoeff n = (-1 : ℚ) ^ n * hypergeomCubeCoeff n := by
  rw [altHypergeomCubeCoeff]

/-- The formal power series `∑_{n ≥ 0} B_n X^n ∈ ℚ⟦X⟧`. -/
noncomputable def altHypergeomCubeSeries : PowerSeries ℚ :=
  PowerSeries.mk altHypergeomCubeCoeff

/-- Coefficient evaluation for `altHypergeomCubeSeries`. -/
@[simp]
theorem coeff_altHypergeomCubeSeries (n : ℕ) :
    altHypergeomCubeSeries.coeff n = altHypergeomCubeCoeff n := by
  rw [altHypergeomCubeSeries, PowerSeries.coeff_mk]

/-- Relation between `hypergeomCubeCoeff` and `altHypergeomCubeCoeff`. -/
theorem hypergeomCubeCoeff_eq_neg_one_pow_mul (n : ℕ) :
    hypergeomCubeCoeff n = (-1 : ℚ) ^ n * altHypergeomCubeCoeff n := by
  rw [altHypergeomCubeCoeff_def, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul]

/-- The difference `A_{m p^r} - A_{m p^{r-1}}` equals `(-1)^m (B_{m p^r} - B_{m p^{r-1}})` for odd
primes `p`. -/
theorem hypergeomCubeCoeff_sub_eq_alt {p : ℕ} (hp : Odd p) (m r : ℕ) :
    hypergeomCubeCoeff (m * p ^ r) - hypergeomCubeCoeff (m * p ^ (r - 1)) =
      (-1 : ℚ) ^ m *
        (altHypergeomCubeCoeff (m * p ^ r) - altHypergeomCubeCoeff (m * p ^ (r - 1))) := by
  have h1 : (-1 : ℚ) ^ (m * p ^ r) = (-1 : ℚ) ^ m := by
    rw [mul_comm, pow_mul, (hp.pow).neg_one_pow]
  have h2 : (-1 : ℚ) ^ (m * p ^ (r - 1)) = (-1 : ℚ) ^ m := by
    rw [mul_comm, pow_mul, (hp.pow).neg_one_pow]
  rw [hypergeomCubeCoeff_eq_neg_one_pow_mul (m * p ^ r),
    hypergeomCubeCoeff_eq_neg_one_pow_mul (m * p ^ (r - 1)), h1, h2, mul_sub]

/-! ### 2. Quadratic Dirichlet Character `χ₃` -/

/-- The integer-valued Kronecker/Legendre character `χ₃(n) = (n / 3)`. -/
def chi3Int (n : ℤ) : ℤ :=
  if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1

/-- Unfolded definition of `chi3Int`. -/
theorem chi3Int_def (n : ℤ) :
    chi3Int n = if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1 := by
  rw [chi3Int]

/-- Agreement of `chi3Int` with the Jacobi symbol `(n / 3)`. -/
theorem chi3Int_eq_jacobiSym (n : ℤ) : chi3Int n = jacobiSym n 3 := by
  have hm : n % (3 : ℕ) = n % 3 := rfl
  rw [jacobiSym.mod_left n 3, hm, chi3Int_def]
  have h012 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h012 with h | h | h
  · rw [h]; simp [jacobiSym.zero_left]
  · rw [h]; simp [jacobiSym.one_left]
  · rw [h, jacobiSym.at_two (by decide : Odd 3)]; decide

/-- Evaluation of `chi3Int` at `0`, `1`, `2`, `-1`. -/
@[simp]
theorem chi3Int_zero : chi3Int 0 = 0 := by decide

@[simp]
theorem chi3Int_one : chi3Int 1 = 1 := by decide

@[simp]
theorem chi3Int_two : chi3Int 2 = -1 := by decide

@[simp]
theorem chi3Int_neg_one : chi3Int (-1) = -1 := by decide

/-- `chi3Int` is periodic modulo `3`. -/
theorem chi3Int_mod_three (n : ℤ) : chi3Int (n % 3) = chi3Int n := by
  simp only [chi3Int_def, Int.emod_emod]

/-- Multiplicativity of `chi3Int`. -/
@[simp]
theorem chi3Int_mul (a b : ℤ) : chi3Int (a * b) = chi3Int a * chi3Int b := by
  simp only [chi3Int_eq_jacobiSym, jacobiSym.mul_left]

/-- For any integer `n` not divisible by `3`, `χ₃(n)² = 1`. -/
theorem chi3Int_sq_of_not_dvd {n : ℤ} (hn : ¬ (3 : ℤ) ∣ n) : chi3Int n ^ 2 = 1 := by
  have hmod : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rw [← chi3Int_mod_three]
  rcases hmod with h | h <;> simp [h]

private def negOneUnitZMod3 : (ZMod 3)ˣ :=
  ⟨-1, -1, by decide, by decide⟩

private def chi3UnitHom : (ZMod 3)ˣ →* ℂˣ where
  toFun u :=
    if (u.val : ZMod 3).val = 1 then 1
    else ⟨-1, -1, by norm_num, by norm_num⟩
  map_one' := by
    have h1 : ZMod.val (1 : ZMod 3) = 1 := by decide
    simp [h1]
  map_mul' a b := by
    have ha : (a.val : ZMod 3).val = 1 ∨ (a.val : ZMod 3).val = 2 := by
      have hne : (a.val : ZMod 3) ≠ 0 := a.ne_zero
      have hlt : (a.val : ZMod 3).val < 3 := ZMod.val_lt _
      have h0 : (a.val : ZMod 3).val ≠ 0 := fun h ↦ hne ((ZMod.val_eq_zero _).mp h)
      omega
    have hb : (b.val : ZMod 3).val = 1 ∨ (b.val : ZMod 3).val = 2 := by
      have hne : (b.val : ZMod 3) ≠ 0 := b.ne_zero
      have hlt : (b.val : ZMod 3).val < 3 := ZMod.val_lt _
      have h0 : (b.val : ZMod 3).val ≠ 0 := fun h ↦ hne ((ZMod.val_eq_zero _).mp h)
      omega
    ext
    simp only [Units.val_mul, ZMod.val_mul]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]

/-- The complex Dirichlet character `χ₃` modulo `3` defined by `χ₃(n) = (n / 3)`. -/
noncomputable def chi3 : DirichletCharacter ℂ 3 :=
  MulChar.ofUnitHom chi3UnitHom

/-- Evaluation of `chi3` at an integer `n` matches `(chi3Int n : ℂ)`. -/
theorem chi3_intCast (n : ℤ) : chi3 (n : ZMod 3) = (chi3Int n : ℂ) := by
  have hm : (n : ZMod 3) = ((n % 3 : ℤ) : ZMod 3) := by
    rw [← ZMod.intCast_mod]; rfl
  rw [hm, ← chi3Int_mod_three]
  have h012 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h012 with h | h | h
  · rw [h]
    simp [MulChar.map_zero]
  · rw [h]
    simp [MulChar.map_one]
  · rw [h]
    have h2 : ((2 : ℤ) : ZMod 3) = (negOneUnitZMod3 : ZMod 3) := by decide
    rw [h2, chi3, MulChar.ofUnitHom_eq, MulChar.equivToUnitHom_symm_coe]
    have hu : (negOneUnitZMod3.val : ZMod 3).val ≠ 1 := by decide
    simp [chi3UnitHom, hu]

/-- Evaluation of `chi3` at a natural number `n`. -/
theorem chi3_natCast (n : ℕ) : chi3 (n : ZMod 3) = (chi3Int n : ℂ) := by
  simpa using chi3_intCast (n : ℤ)

/-- `χ₃(-1) = -1`. -/
@[simp]
theorem chi3_neg_one : chi3 (-1 : ZMod 3) = -1 := by
  simpa using chi3_intCast (-1)

/-- For any integer `n` not divisible by `3`, `χ₃(n)² = 1`. -/
theorem chi3_sq_of_not_dvd {n : ℤ} (hn : ¬ (3 : ℤ) ∣ n) : chi3 (n : ZMod 3) ^ 2 = 1 := by
  rw [chi3_intCast]
  exact_mod_cast chi3Int_sq_of_not_dvd hn

/-! ### 3. Level-Three Eta Quotients and `q`-Expansions -/

/-- Exponent vector for `t(τ) = η(3τ)¹² / η(τ)¹²`. -/
def expT (d : ℕ) : ℤ :=
  if d = 1 then -12 else if d = 3 then 12 else 0

/-- Unfolded definition of `expT`. -/
theorem expT_def (d : ℕ) : expT d = if d = 1 then -12 else if d = 3 then 12 else 0 := by
  rw [expT]

/-- Exponent vector for `Θ(τ) = η(τ)⁹ / η(3τ)³`. -/
def expTheta (d : ℕ) : ℤ :=
  if d = 1 then 9 else if d = 3 then -3 else 0

/-- Unfolded definition of `expTheta`. -/
theorem expTheta_def (d : ℕ) : expTheta d = if d = 1 then 9 else if d = 3 then -3 else 0 := by
  rw [expTheta]

/-- Exponent vector for `b(τ) = η(τ)³ / η(3τ)`. -/
def expB (d : ℕ) : ℤ :=
  if d = 1 then 3 else if d = 3 then -1 else 0

/-- Unfolded definition of `expB`. -/
theorem expB_def (d : ℕ) : expB d = if d = 1 then 3 else if d = 3 then -1 else 0 := by
  rw [expB]

/-- Exponent vector for `H(q) = q / t(q) = η(τ)¹² / η(3τ)¹²`. -/
def expH (d : ℕ) : ℤ :=
  if d = 1 then 12 else if d = 3 then -12 else 0

/-- Unfolded definition of `expH`. -/
theorem expH_def (d : ℕ) : expH d = if d = 1 then 12 else if d = 3 then -12 else 0 := by
  rw [expH]

/-- The level-three Hauptmodul `t(τ) = η(3τ)¹² / η(τ)¹²`. -/
noncomputable def hauptmodulT (τ : ℍ) : ℂ :=
  ModularForm.etaQuotient expT 3 τ

/-- The weight-three eta quotient `Θ(τ) = η(τ)⁹ / η(3τ)³`. -/
noncomputable def weightThreeTheta (τ : ℍ) : ℂ :=
  ModularForm.etaQuotient expTheta 3 τ

/-- The weight-one eta quotient `b(τ) = η(τ)³ / η(3τ)`. -/
noncomputable def etaQuotientB (τ : ℍ) : ℂ :=
  ModularForm.etaQuotient expB 3 τ

/-- Explicit formula `t(τ) = η(3τ)¹² / η(τ)¹²`. -/
theorem hauptmodulT_eq (τ : ℍ) :
    hauptmodulT τ = η (3 * (τ : ℂ)) ^ (12 : ℤ) / η (τ : ℂ) ^ (12 : ℤ) := by
  have hdiv : (3 : ℕ).divisors = {1, 3} := by decide
  rw [hauptmodulT, ModularForm.etaQuotient_def, hdiv, Finset.prod_pair (by decide)]
  simp [expT, div_eq_mul_inv, mul_comm, zpow_neg]

/-- Explicit formula `Θ(τ) = η(τ)⁹ / η(3τ)³`. -/
theorem weightThreeTheta_eq (τ : ℍ) :
    weightThreeTheta τ = η (τ : ℂ) ^ (9 : ℤ) / η (3 * (τ : ℂ)) ^ (3 : ℤ) := by
  have hdiv : (3 : ℕ).divisors = {1, 3} := by decide
  rw [weightThreeTheta, ModularForm.etaQuotient_def, hdiv, Finset.prod_pair (by decide)]
  simp [expTheta, div_eq_mul_inv, zpow_neg]

/-- Explicit formula `b(τ) = η(τ)³ / η(3τ)`. -/
theorem etaQuotientB_eq (τ : ℍ) :
    etaQuotientB τ = η (τ : ℂ) ^ (3 : ℤ) / η (3 * (τ : ℂ)) := by
  have hdiv : (3 : ℕ).divisors = {1, 3} := by decide
  rw [etaQuotientB, ModularForm.etaQuotient_def, hdiv, Finset.prod_pair (by decide)]
  simp [expB, div_eq_mul_inv]

/-- `b(τ)³ = Θ(τ)` on the upper half-plane. -/
theorem etaQuotientB_pow_three (τ : ℍ) :
    etaQuotientB τ ^ 3 = weightThreeTheta τ := by
  rw [etaQuotientB_eq, weightThreeTheta_eq, div_pow, ← zpow_natCast, ← zpow_mul,
    ← zpow_natCast (η (3 * (τ : ℂ))) 3]
  norm_num

/-- `hauptmodulT` is nonvanishing on the upper half-plane. -/
@[simp]
theorem hauptmodulT_ne_zero (τ : ℍ) : hauptmodulT τ ≠ 0 :=
  ModularForm.etaQuotient_ne_zero expT 3 τ

/-- `weightThreeTheta` is nonvanishing on the upper half-plane. -/
@[simp]
theorem weightThreeTheta_ne_zero (τ : ℍ) : weightThreeTheta τ ≠ 0 :=
  ModularForm.etaQuotient_ne_zero expTheta 3 τ

/-- `etaQuotientB` is nonvanishing on the upper half-plane. -/
@[simp]
theorem etaQuotientB_ne_zero (τ : ℍ) : etaQuotientB τ ≠ 0 :=
  ModularForm.etaQuotient_ne_zero expB 3 τ

/-- `hauptmodulT` is holomorphic on the upper half-plane. -/
theorem hauptmodulT_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) hauptmodulT :=
  ModularForm.etaQuotient_mdifferentiable expT 3

/-- `weightThreeTheta` is holomorphic on the upper half-plane. -/
theorem weightThreeTheta_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) weightThreeTheta :=
  ModularForm.etaQuotient_mdifferentiable expTheta 3

/-- `etaQuotientB` is holomorphic on the upper half-plane. -/
theorem etaQuotientB_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) etaQuotientB :=
  ModularForm.etaQuotient_mdifferentiable expB 3

/-- The formal integral `q`-series `t(q) = q + 12 q² + 90 q³ + ⋯ ∈ ℤ⟦X⟧`. -/
noncomputable def tSeries : PowerSeries ℤ :=
  ModularForm.etaQuotientSeries expT 3 1

/-- Unfolded definition of `tSeries`. -/
theorem tSeries_def : tSeries = ModularForm.etaQuotientSeries expT 3 1 := by
  rw [tSeries]

/-- The formal integral `q`-series `Θ(q) = 1 - 9 q + ⋯ ∈ ℤ⟦X⟧`. -/
noncomputable def thetaSeriesQ : PowerSeries ℤ :=
  ModularForm.etaQuotientSeries expTheta 3 0

/-- Unfolded definition of `thetaSeriesQ`. -/
theorem thetaSeriesQ_def : thetaSeriesQ = ModularForm.etaQuotientSeries expTheta 3 0 := by
  rw [thetaSeriesQ]

/-- The formal integral `q`-series `b(q) = 1 - 3 q + ⋯ ∈ ℤ⟦X⟧`. -/
noncomputable def bSeries : PowerSeries ℤ :=
  ModularForm.etaQuotientSeries expB 3 0

/-- Unfolded definition of `bSeries`. -/
theorem bSeries_def : bSeries = ModularForm.etaQuotientSeries expB 3 0 := by
  rw [bSeries]

/-- The formal integral `q`-series `H(q) = q / t(q) ∈ 1 + q ℤ⟦X⟧`. -/
noncomputable def hSeries : PowerSeries ℤ :=
  ModularForm.etaQuotientSeries expH 3 0

/-- Unfolded definition of `hSeries`. -/
theorem hSeries_def : hSeries = ModularForm.etaQuotientSeries expH 3 0 := by
  rw [hSeries]

/-- `tSeries` has zero constant term. -/
@[simp]
theorem coeff_tSeries_zero : tSeries.coeff 0 = 0 :=
  ModularForm.coeff_etaQuotientSeries_of_lt expT 3 (by omega)

/-- `tSeries` has linear coefficient `1`. -/
@[simp]
theorem coeff_tSeries_one : tSeries.coeff 1 = 1 :=
  ModularForm.coeff_etaQuotientSeries_self expT 3 1

/-- `thetaSeriesQ` has constant term `1`. -/
@[simp]
theorem coeff_thetaSeriesQ_zero : thetaSeriesQ.coeff 0 = 1 :=
  ModularForm.coeff_etaQuotientSeries_self expTheta 3 0

/-- `bSeries` has constant term `1`. -/
@[simp]
theorem coeff_bSeries_zero : bSeries.coeff 0 = 1 :=
  ModularForm.coeff_etaQuotientSeries_self expB 3 0

/-- `hSeries` has constant term `1`. -/
@[simp]
theorem coeff_hSeries_zero : hSeries.coeff 0 = 1 :=
  ModularForm.coeff_etaQuotientSeries_self expH 3 0

/-- `tSeries * hSeries = X` in `ℤ⟦X⟧` (since `H(q) = q / t(q)`). -/
theorem tSeries_mul_hSeries_eq_X : tSeries * hSeries = PowerSeries.X := by
  rw [tSeries, hSeries, ModularForm.etaQuotientSeries_def, ModularForm.etaQuotientSeries_def]
  simp only [pow_zero, one_mul, pow_one, mul_assoc]
  have hprod :
      (∏ d ∈ (3 : ℕ).divisors.attach,
        (ModularForm.eulerProductUnit d.1
          (Nat.pos_of_mem_divisors d.2).ne' ^ expT d.1).val) *
      (∏ d ∈ (3 : ℕ).divisors.attach,
        (ModularForm.eulerProductUnit d.1
          (Nat.pos_of_mem_divisors d.2).ne' ^ expH d.1).val) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun d _ ↦ ?_
    rw [← Units.val_mul, ← zpow_add]
    have hsum : expT d.1 + expH d.1 = 0 := by
      simp only [expT_def, expH_def]
      split_ifs <;> omega
    rw [hsum, zpow_zero, Units.val_one]
  rw [hprod, mul_one]

/-- `bSeries ^ 3 = thetaSeriesQ` in `ℤ⟦X⟧`. -/
theorem bSeries_pow_three : bSeries ^ 3 = thetaSeriesQ := by
  rw [bSeries, thetaSeriesQ, ModularForm.etaQuotientSeries_def, ModularForm.etaQuotientSeries_def]
  simp only [pow_zero, one_mul, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
  congr 2
  simp only [expB_def, expTheta_def]
  split_ifs <;> omega

/-! ### 4. Logarithmic Derivative Form `C` and Formal Differential Operator `D` -/

/-- The Euler differential operator `D = X d/dX` on formal Laurent series. -/
noncomputable def laurentD (R : Type*) [CommRing R] (f : R⸨X⸩) : R⸨X⸩ :=
  HahnSeries.single (1 : ℤ) (1 : R) * LaurentSeries.derivative R f

/-- Coefficient formula `(laurentD R f).coeff n = n • f.coeff n`. -/
@[simp]
theorem coeff_laurentD {R : Type*} [CommRing R] (f : R⸨X⸩) (n : ℤ) :
    (laurentD R f).coeff n = n • f.coeff n :=
  LaurentSeries.coeff_single_one_mul_derivative f n

/-- The constant term of `laurentD R f` is always `0`. -/
theorem coeff_zero_laurentD {R : Type*} [CommRing R] (f : R⸨X⸩) :
    (laurentD R f).coeff 0 = 0 := by
  simp

/-- `laurentD R` is `R`-linear. -/
theorem laurentD_add {R : Type*} [CommRing R] (f g : R⸨X⸩) :
    laurentD R (f + g) = laurentD R f + laurentD R g := by
  ext n; simp [smul_add]

theorem laurentD_sub {R : Type*} [CommRing R] (f g : R⸨X⸩) :
    laurentD R (f - g) = laurentD R f - laurentD R g := by
  ext n; simp [smul_sub]

theorem laurentD_smul {R : Type*} [CommRing R] (c : R) (f : R⸨X⸩) :
    laurentD R (c • f) = c • laurentD R f := by
  ext n; simp; ring

/-- Leibniz rule for `laurentD R`. -/
theorem laurentD_mul {R : Type*} [CommRing R] (f g : R⸨X⸩) :
    laurentD R (f * g) = laurentD R f * g + f * laurentD R g := by
  rw [laurentD, LaurentSeries.derivative_mul, mul_add, laurentD, laurentD]
  ring

/-- The weight-five form `C(τ) = Θ(τ) D t(τ) / t(τ)` on the upper half-plane. -/
noncomputable def formC (τ : ℍ) : ℂ :=
  weightThreeTheta τ *
    (Derivative.normalizedDerivOfComplex hauptmodulT τ / hauptmodulT τ)

/-- Unfolded definition of `formC`. -/
theorem formC_def (τ : ℍ) :
    formC τ = weightThreeTheta τ *
      (Derivative.normalizedDerivOfComplex hauptmodulT τ / hauptmodulT τ) := by
  rw [formC]

/-- Formal `q`-series `t(q)` cast into `R⸨X⸩`. -/
noncomputable def tLaurent (R : Type*) [CommRing R] : R⸨X⸩ :=
  ((tSeries.map (Int.castRingHom R) : PowerSeries R) : R⸨X⸩)

/-- Unfolded definition of `tLaurent`. -/
theorem tLaurent_def (R : Type*) [CommRing R] :
    tLaurent R = ((tSeries.map (Int.castRingHom R) : PowerSeries R) : R⸨X⸩) := by
  rw [tLaurent]

/-- Formal `q`-series `Θ(q)` cast into `R⸨X⸩`. -/
noncomputable def thetaLaurent (R : Type*) [CommRing R] : R⸨X⸩ :=
  ((thetaSeriesQ.map (Int.castRingHom R) : PowerSeries R) : R⸨X⸩)

/-- Unfolded definition of `thetaLaurent`. -/
theorem thetaLaurent_def (R : Type*) [CommRing R] :
    thetaLaurent R = ((thetaSeriesQ.map (Int.castRingHom R) : PowerSeries R) : R⸨X⸩) := by
  rw [thetaLaurent]

/-- Formal `q`-series `H(q) = q / t(q)` cast into `R⸨X⸩`. -/
noncomputable def hLaurent (R : Type*) [CommRing R] : R⸨X⸩ :=
  ((hSeries.map (Int.castRingHom R) : PowerSeries R) : R⸨X⸩)

/-- Unfolded definition of `hLaurent`. -/
theorem hLaurent_def (R : Type*) [CommRing R] :
    hLaurent R = ((hSeries.map (Int.castRingHom R) : PowerSeries R) : R⸨X⸩) := by
  rw [hLaurent]

/-- Formal Laurent series `C(q) = Θ(q) (D t(q)) / t(q) ∈ R⸨X⸩`. -/
noncomputable def cLaurent (R : Type*) [Field R] : R⸨X⸩ :=
  thetaLaurent R * (laurentD R (tLaurent R) / tLaurent R)

/-- Unfolded definition of `cLaurent`. -/
theorem cLaurent_def (R : Type*) [Field R] :
    cLaurent R = thetaLaurent R * (laurentD R (tLaurent R) / tLaurent R) := by
  rw [cLaurent]

/-! ### 5. Constant Term, Cartier `Λ_p`, Verschiebung `V_p`, and `p`-Adic Congruences -/

/-- Constant term extraction `CT_q(f)` on formal Laurent series. -/
def constTerm {R : Type*} [Zero R] (f : R⸨X⸩) : R :=
  f.coeff 0

/-- Unfolded definition of `constTerm`. -/
@[simp]
theorem constTerm_def {R : Type*} [Zero R] (f : R⸨X⸩) :
    constTerm f = f.coeff 0 := by
  rw [constTerm]

theorem constTerm_add {R : Type*} [AddCommMonoid R] (f g : R⸨X⸩) :
    constTerm (f + g) = constTerm f + constTerm g := by
  simp

theorem constTerm_sub {R : Type*} [AddCommGroup R] (f g : R⸨X⸩) :
    constTerm (f - g) = constTerm f - constTerm g := by
  simp

theorem constTerm_laurentD {R : Type*} [CommRing R] (f : R⸨X⸩) :
    constTerm (laurentD R f) = 0 :=
  coeff_zero_laurentD f

private theorem isPWO_of_bddBelow_int {s : Set ℤ} (M : ℤ) (hM : ∀ x ∈ s, M ≤ x) :
    s.IsPWO := by
  intro f
  let g : ℕ → ℕ := fun n ↦ ((f n).1 - M).toNat
  obtain ⟨k, ⟨m, rfl⟩, hk_min⟩ :=
    wellFounded_lt.has_min (Set.range g) ⟨g 0, 0, rfl⟩
  refine ⟨m, m + 1, Nat.lt_succ_self m, ?_⟩
  have hnotlt : ¬ g (m + 1) < g m := fun hlt ↦ hk_min (g (m + 1)) ⟨m + 1, rfl⟩ hlt
  have hle_nat : ((f m).1 - M).toNat ≤ ((f (m + 1)).1 - M).toNat := Nat.not_lt.mp hnotlt
  have hm := hM (f m).1 (f m).2
  have hn := hM (f (m + 1)).1 (f (m + 1)).2
  change (f m).1 ≤ (f (m + 1)).1
  omega

/-- The Cartier operator `Λ_p : ∑ a_n q^n ↦ ∑ a_{n p} q^n` on formal Laurent series. -/
def cartierOp {R : Type*} [Zero R] (p : ℕ) (hp : 0 < p) (f : R⸨X⸩) : R⸨X⸩ where
  coeff n := f.coeff (n * (p : ℤ))
  isPWO_support' := by
    refine isPWO_of_bddBelow_int (min f.order 0) fun x hx ↦ ?_
    simp only [Function.mem_support, ne_eq] at hx
    have hxp : f.order ≤ x * (p : ℤ) := HahnSeries.order_le_of_coeff_ne_zero hx
    have hp1 : (1 : ℤ) ≤ (p : ℤ) := by omega
    by_cases hx0 : x < 0
    · have h1 : x * (p : ℤ) ≤ x * 1 := Int.mul_le_mul_of_nonpos_left hx0.le hp1
      have h2 : f.order ≤ x := by linarith
      exact le_trans (min_le_left _ _) h2
    · exact le_trans (min_le_right _ _) (not_lt.mp hx0)

/-- Coefficient evaluation for `cartierOp`. -/
@[simp]
theorem coeff_cartierOp {R : Type*} [Zero R] (p : ℕ) (hp : 0 < p) (f : R⸨X⸩) (n : ℤ) :
    (cartierOp p hp f).coeff n = f.coeff (n * (p : ℤ)) := by
  rw [cartierOp]

/-- `cartierOp` preserves the constant term: `CT_q(Λ_p f) = CT_q(f)`. -/
theorem constTerm_cartierOp {R : Type*} [Zero R] (p : ℕ) (hp : 0 < p) (f : R⸨X⸩) :
    constTerm (cartierOp p hp f) = constTerm f := by
  simp [constTerm]

/-- Iterated `cartierOp` preserves the constant term. -/
theorem constTerm_iterate_cartierOp {R : Type*} [Zero R] (p : ℕ) (hp : 0 < p) (s : ℕ)
    (f : R⸨X⸩) :
    constTerm ((cartierOp p hp)^[s] f) = constTerm f := by
  induction s generalizing f with
  | zero => rfl
  | succ s ih => simp only [Function.iterate_succ_apply', constTerm_cartierOp, ih]

/-- The Verschiebung operator `V_p : ∑ a_n q^n ↦ ∑ a_n q^{p n}` on formal Laurent series. -/
def verschiebungOp {R : Type*} [Zero R] (p : ℕ) (hp : 0 < p) (f : R⸨X⸩) : R⸨X⸩ where
  coeff n := if (p : ℤ) ∣ n then f.coeff (n / (p : ℤ)) else 0
  isPWO_support' := by
    refine isPWO_of_bddBelow_int (f.order * (p : ℤ)) fun x hx ↦ ?_
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hx
    obtain ⟨hdvd, hcoeff⟩ := hx
    have hq : f.order ≤ x / (p : ℤ) := HahnSeries.order_le_of_coeff_ne_zero hcoeff
    have hpZ : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
    obtain ⟨k, rfl⟩ := hdvd
    rw [Int.mul_ediv_cancel_left _ hpZ.ne'] at hq
    rw [mul_comm (p : ℤ) k]
    exact Int.mul_le_mul_of_nonneg_right hq hpZ.le

/-- Coefficient evaluation for `verschiebungOp`. -/
@[simp]
theorem coeff_verschiebungOp {R : Type*} [Zero R] (p : ℕ) (hp : 0 < p) (f : R⸨X⸩) (n : ℤ) :
    (verschiebungOp p hp f).coeff n = if (p : ℤ) ∣ n then f.coeff (n / (p : ℤ)) else 0 := by
  rw [verschiebungOp]

/-- Right-inverse identity `Λ_p (V_p f) = f`. -/
@[simp]
theorem cartierOp_verschiebungOp {R : Type*} [Zero R] (p : ℕ) (hp : 0 < p) (f : R⸨X⸩) :
    cartierOp p hp (verschiebungOp p hp f) = f := by
  ext n
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne'
  simp [Int.mul_ediv_cancel _ hp0]

/-- `cartierOp` and `verschiebungOp` are `R`-linear. -/
theorem cartierOp_add {R : Type*} [AddCommMonoid R] (p : ℕ) (hp : 0 < p) (f g : R⸨X⸩) :
    cartierOp p hp (f + g) = cartierOp p hp f + cartierOp p hp g := by
  ext n; simp

theorem cartierOp_sub {R : Type*} [AddCommGroup R] (p : ℕ) (hp : 0 < p) (f g : R⸨X⸩) :
    cartierOp p hp (f - g) = cartierOp p hp f - cartierOp p hp g := by
  ext n; simp

theorem cartierOp_smul {R : Type*} [Zero R] [SMulZeroClass R R] (p : ℕ) (hp : 0 < p)
    (c : R) (f : R⸨X⸩) :
    cartierOp p hp (c • f) = c • cartierOp p hp f := by
  ext n; simp [HahnSeries.coeff_smul]

theorem verschiebungOp_add {R : Type*} [AddCommMonoid R] (p : ℕ) (hp : 0 < p) (f g : R⸨X⸩) :
    verschiebungOp p hp (f + g) = verschiebungOp p hp f + verschiebungOp p hp g := by
  ext n; simp only [coeff_verschiebungOp, coeff_add]; split_ifs <;> simp

theorem verschiebungOp_sub {R : Type*} [AddCommGroup R] (p : ℕ) (hp : 0 < p) (f g : R⸨X⸩) :
    verschiebungOp p hp (f - g) = verschiebungOp p hp f - verschiebungOp p hp g := by
  ext n; simp only [coeff_verschiebungOp, coeff_sub]; split_ifs <;> simp

theorem verschiebungOp_smul {R : Type*} [Zero R] [SMulZeroClass R R] (p : ℕ) (hp : 0 < p)
    (c : R) (f : R⸨X⸩) :
    verschiebungOp p hp (c • f) = c • verschiebungOp p hp f := by
  ext n; simp only [coeff_verschiebungOp, HahnSeries.coeff_smul]; split_ifs <;> simp

/-- A rational number lies in `ℤ_{(p)}` when `p` does not divide its denominator. -/
def IsPAdicRat (p : ℕ) (q : ℚ) : Prop :=
  ¬ p ∣ q.den

/-- Unfolded definition of `IsPAdicRat`. -/
theorem isPAdicRat_def (p : ℕ) (q : ℚ) : IsPAdicRat p q ↔ ¬ p ∣ q.den := by
  rw [IsPAdicRat]

/-- A rational Laurent series lies in `ℤ_{(p)}((q))` when every coefficient lies in `ℤ_{(p)}`. -/
def IsPAdicLaurent (p : ℕ) (f : ℚ⸨X⸩) : Prop :=
  ∀ n : ℤ, IsPAdicRat p (f.coeff n)

/-- Unfolded definition of `IsPAdicLaurent`. -/
theorem isPAdicLaurent_def (p : ℕ) (f : ℚ⸨X⸩) :
    IsPAdicLaurent p f ↔ ∀ n : ℤ, IsPAdicRat p (f.coeff n) := by
  rw [IsPAdicLaurent]

/-- Coefficientwise congruence `f ≡ g (mod p^k)` in `ℤ_{(p)}((q))`. -/
def LaurentCongrMod (p k : ℕ) (f g : ℚ⸨X⸩) : Prop :=
  ∀ n : ℤ, ∃ c : ℚ, IsPAdicRat p c ∧ f.coeff n - g.coeff n = (p : ℚ) ^ k * c

/-- Unfolded definition of `LaurentCongrMod`. -/
theorem laurentCongrMod_def (p k : ℕ) (f g : ℚ⸨X⸩) :
    LaurentCongrMod p k f g ↔
      ∀ n : ℤ, ∃ c : ℚ, IsPAdicRat p c ∧ f.coeff n - g.coeff n = (p : ℚ) ^ k * c := by
  rw [LaurentCongrMod]

/-! ### 6. Determinant-Normalized Slash, Fricke `W₃`, `M₅^!(Γ₀(3), χ₃)`, and Hecke `T_{p^a}` -/

/-- The determinant-normalized slash operator `(f |_k γ)(τ) = det(γ)^{k/2} (cτ+d)^{-k} f(γ•τ)`
for matrices `γ ∈ GL₂⁺(ℝ)`. -/
noncomputable def detSlash (k : ℤ) (γ : GL (Fin 2) ℝ) (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  ((γ.det : ℝ) : ℂ) ^ ((k : ℂ) / 2) * (UpperHalfPlane.denom γ τ) ^ (-k) * f (γ • τ)

/-- Unfolded definition of `detSlash`. -/
theorem detSlash_def (k : ℤ) (γ : GL (Fin 2) ℝ) (f : ℍ → ℂ) (τ : ℍ) :
    detSlash k γ f τ =
      ((γ.det : ℝ) : ℂ) ^ ((k : ℂ) / 2) * (UpperHalfPlane.denom γ τ) ^ (-k) * f (γ • τ) := by
  rw [detSlash]

/-- The Fricke matrix `w₃ = [[0, -1], [3, 0]]` in `GL₂⁺(ℝ)`. -/
noncomputable def frickeMatrix3 : GL (Fin 2) ℝ :=
  TauCeti.frickeGL ℝ 3

/-- Unfolded definition of `frickeMatrix3`. -/
theorem frickeMatrix3_def : frickeMatrix3 = TauCeti.frickeGL ℝ 3 := by
  rw [frickeMatrix3]

/-- The Fricke involution `W₃ f = f |_k w₃` in weight `k`. -/
noncomputable def frickeW3 (k : ℤ) (f : ℍ → ℂ) : ℍ → ℂ :=
  detSlash k frickeMatrix3 f

/-- Unfolded definition of `frickeW3`. -/
theorem frickeW3_def (k : ℤ) (f : ℍ → ℂ) : frickeW3 k f = detSlash k frickeMatrix3 f := by
  rw [frickeW3]

/-- The space `M₅^!(Γ₀(3), χ₃)` of weakly holomorphic modular forms of weight `5` and character
`χ₃` on `Γ₀(3)`, equipped with Laurent `q`-expansions at the cusps `∞` and `0`. -/
structure WeaklyHolomorphicModularFormGamma0ThreeChi3 where
  /-- Underlying holomorphic function on the upper half-plane. -/
  toFun : ℍ → ℂ
  /-- Holomorphy on `ℍ`. -/
  mdifferentiable' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) toFun
  /-- Transformation law `(f |_5 γ) = χ₃(d) f` for `γ = [[a,b],[c,d]] ∈ Γ₀(3)`. -/
  slash_gamma0' : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 3 →
    detSlash 5 (Matrix.SpecialLinearGroup.mapGL ℝ γ) toFun = (chi3 (γ 1 1 : ZMod 3)) • toFun
  /-- Formal Laurent `q`-expansion at the cusp `∞`. -/
  qExpansionInfty : ℂ⸨X⸩
  /-- Convergence of `qExpansionInfty` for sufficiently large `Im(τ)`. -/
  hasSum_infty' : ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im →
    HasSum (fun n : ℤ ↦ qExpansionInfty.coeff n * Complex.exp (2 * Real.pi * Complex.I * τ) ^ n)
      (toFun τ)
  /-- Formal Laurent `q`-expansion at the cusp `0` (expansion of `f |_5 W₃` at `∞`). -/
  qExpansionZero : ℂ⸨X⸩
  /-- Convergence of `qExpansionZero` for sufficiently large `Im(τ)`. -/
  hasSum_zero' : ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im →
    HasSum (fun n : ℤ ↦ qExpansionZero.coeff n * Complex.exp (2 * Real.pi * Complex.I * τ) ^ n)
      (frickeW3 5 toFun τ)

instance : CoeFun WeaklyHolomorphicModularFormGamma0ThreeChi3 (fun _ ↦ ℍ → ℂ) where
  coe := WeaklyHolomorphicModularFormGamma0ThreeChi3.toFun

/-- A form `f ∈ M₅^!(Γ₀(3), χ₃)` is holomorphic at the cusp `0` if its `q`-expansion at `0` has
no negative-degree terms. -/
def WeaklyHolomorphicModularFormGamma0ThreeChi3.IsHolomorphicAtZero
    (f : WeaklyHolomorphicModularFormGamma0ThreeChi3) : Prop :=
  ∀ n : ℤ, n < 0 → f.qExpansionZero.coeff n = 0

/-- Unfolded definition of `IsHolomorphicAtZero`. -/
theorem WeaklyHolomorphicModularFormGamma0ThreeChi3.isHolomorphicAtZero_def
    (f : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    f.IsHolomorphicAtZero ↔ ∀ n : ℤ, n < 0 → f.qExpansionZero.coeff n = 0 := by
  rw [WeaklyHolomorphicModularFormGamma0ThreeChi3.IsHolomorphicAtZero]

/-- The prime Hecke operator `T_p` on weight-`k` functions with character `χ₃` for `p ≠ 3`,
normalized for the determinant-normalized slash action. -/
noncomputable def heckePrime (p : ℕ) (hp : 0 < p) (k : ℤ) (f : ℍ → ℂ) : ℍ → ℂ :=
  let α : ℕ → GL (Fin 2) ℝ := fun b ↦
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : ℝ), (b : ℝ); 0, (p : ℝ)]
      (by
        simp only [Matrix.det_fin_two_of, one_mul, mul_zero, sub_zero, ne_eq, Nat.cast_eq_zero]
        exact hp.ne')
  let β : GL (Fin 2) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, (1 : ℝ)]
      (by
        simp only [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero, ne_eq, Nat.cast_eq_zero]
        exact hp.ne')
  ((p : ℂ) ^ ((k : ℂ) / 2 - 1)) •
    ((∑ b ∈ Finset.range p, detSlash k (α b) f) + (chi3 (p : ZMod 3)) • detSlash k β f)

/-- Unfolded definition of `heckePrime`. -/
theorem heckePrime_def (p : ℕ) (hp : 0 < p) (k : ℤ) (f : ℍ → ℂ) :
    heckePrime p hp k f =
      let α : ℕ → GL (Fin 2) ℝ := fun b ↦
        Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1 : ℝ), (b : ℝ); 0, (p : ℝ)]
          (by
            simp only [Matrix.det_fin_two_of, one_mul, mul_zero, sub_zero, ne_eq, Nat.cast_eq_zero]
            exact hp.ne')
      let β : GL (Fin 2) ℝ :=
        Matrix.GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, (1 : ℝ)]
          (by
            simp only [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero, ne_eq, Nat.cast_eq_zero]
            exact hp.ne')
      ((p : ℂ) ^ ((k : ℂ) / 2 - 1)) •
        ((∑ b ∈ Finset.range p, detSlash k (α b) f) + (chi3 (p : ZMod 3)) • detSlash k β f) := by
  rw [heckePrime]

/-- The prime-power Hecke operator `T_{p^a}` defined by the standard Hecke recurrence
`T_{p^{a+1}} = T_p T_{p^a} - χ₃(p) p^{k-1} T_{p^{a-1}}` with `T_1 = id`. -/
noncomputable def heckePrimePower (p : ℕ) (hp : 0 < p) (k : ℤ) : ℕ → (ℍ → ℂ) → (ℍ → ℂ)
  | 0 => id
  | 1 => heckePrime p hp k
  | a + 2 => fun f ↦
      heckePrime p hp k (heckePrimePower p hp k (a + 1) f) -
        (chi3 (p : ZMod 3) * (p : ℂ) ^ (k - 1)) • heckePrimePower p hp k a f

@[simp]
theorem heckePrimePower_zero (p : ℕ) (hp : 0 < p) (k : ℤ) (f : ℍ → ℂ) :
    heckePrimePower p hp k 0 f = f := by
  rw [heckePrimePower]; rfl

@[simp]
theorem heckePrimePower_one (p : ℕ) (hp : 0 < p) (k : ℤ) (f : ℍ → ℂ) :
    heckePrimePower p hp k 1 f = heckePrime p hp k f := by
  rw [heckePrimePower]

theorem heckePrimePower_succ_succ (p : ℕ) (hp : 0 < p) (k : ℤ) (a : ℕ) (f : ℍ → ℂ) :
    heckePrimePower p hp k (a + 2) f =
      heckePrime p hp k (heckePrimePower p hp k (a + 1) f) -
        (chi3 (p : ZMod 3) * (p : ℂ) ^ (k - 1)) • heckePrimePower p hp k a f := by
  rw [heckePrimePower]

end Papers.arxiv_2606_15462
