module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Enkai Zhang, "Sharp order-preserving integer models for short additive equalities",
arXiv:2609.08915, https://arxiv.org/abs/2609.08915. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2609_08915.FlagModel
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Kernels and Lattice Subdivision

Sharp model bounds for two-dimensional relation kernels (`M-thmE`, `M-thm:corank-model`), exact
evaluation of the Section 1 irrational four-letter witness (`example_four_minModelDiam_eq_six`),
the alternative two-dimensional lattice-subdivision proof (`S-rem:lattice-proof`), and the
three-dimensional empty-tetrahedron obstruction (`S-rem:empty-tetrahedron`) from Section 4
(`M-sec:corank`) and Technical Supplement Section 3 (`S-supp:lattice`) of Enkai Zhang,
*Sharp order-preserving integer models for short additive equalities* (`arXiv:2609.08915`).

## Main declarations

- `corank_two_primitive_model_of_basis`, `corank_two_primitive_model`,
  `corankTwoWitness`, `corankTwoModel`, `corankTwoWitness_sharp`,
  `corank_two_universal_sharp`, `example_four_minModelDiam_eq_six`.
- `intKernelOfRows`, `lattice_cone_basis_of_basis`, `lattice_corank_two_primitive_model_of_basis`.
- `tetraRayU`, `tetraRayV`, `tetraRayW`, `tetraCone`, `empty_tetrahedron_obstruction`.

## Source correspondence

- `M-sec:intro` (Example sharpness, line 138): `example_four_minModelDiam_eq_six`.
- `M-thmE`, `M-thm:corank-model` (lines 545–575): `corank_two_primitive_model_of_basis`,
  `corank_two_primitive_model`, `corankTwoWitness`, `corankTwoModel`, `corankTwoWitness_sharp`,
  `corank_two_universal_sharp`.
- `S-rem:lattice-proof` (lines 2343–2378): `intKernelOfRows`, `lattice_cone_basis_of_basis`,
  `lattice_corank_two_primitive_model_of_basis`.
- `S-rem:empty-tetrahedron` (lines 2380–2397): `tetraRayU`, `tetraRayV`, `tetraRayW`, `tetraCone`,
  `empty_tetrahedron_obstruction`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_08915

section CorankTwoBounds

/-- **Two-dimensional kernels (`M-thmE`, `M-thm:corank-model`, basis form)**: if `2 ≤ n`, `2 ≤ q`,
`T : Fin (n + 1) → ℝ` is strictly increasing with `shortRelRank q T = n - 2`, and `δ` is a basis
of `n - 2` deleted rows from `zeroProfile q T`, then `T` admits a primitive `q`-model `w` of
diameter at most `(q + 1) * ∏ j, balancedMass (δ j) ≤ q ^ (n - 2) * (q + 1)`. -/
theorem corank_two_primitive_model_of_basis {n q : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q)
    {T : Fin (n + 1) → ℝ} (hT : StrictMono T) (hrank : shortRelRank q T = n - 2)
    {δ : Fin (n - 2) → (Fin (n + 1) → ℤ)} (hδ_mem : ∀ j, δ j ∈ zeroProfile q T)
    (hδ_li : LinearIndependent ℚ (fun j i ↦ (deleteZero (δ j) i : ℚ))) :
    ∃ w : Fin (n + 1) → ℤ,
      IsPrimitiveAlphabet w ∧ IsOrderModel q T w ∧
      alphabetDiam w ≤ (q + 1) * ∏ j : Fin (n - 2), balancedMass (δ j) ∧
      (q + 1) * ∏ j : Fin (n - 2), balancedMass (δ j) ≤ q ^ (n - 2) * (q + 1) := by
  let e : Fin (shortRelRank q T) ≃ Fin (n - 2) := Equiv.cast (congrArg Fin hrank)
  obtain ⟨w, hw_prim, hw_mod, hdiam⟩ := flag_primitive_model_of_basis (by omega : 1 ≤ n) hq hT
    (δ := δ ∘ e) (fun j ↦ hδ_mem (e j)) (hδ_li.comp e e.injective)
  have hkdim : kernelDim q T = 2 := by rw [kernelDim_def, hrank]; omega
  have hprod_eq : (∏ j : Fin (shortRelRank q T), balancedMass (δ (e j))) =
      ∏ j : Fin (n - 2), balancedMass (δ j) :=
    Equiv.prod_comp e fun j ↦ balancedMass (δ j)
  have hsum_eq : ∑ j ∈ Finset.range (kernelDim q T), q ^ j = q + 1 := by
    rw [hkdim, Finset.sum_range_succ, Finset.sum_range_one]; ring
  dsimp only [Function.comp_apply] at hdiam
  rw [hprod_eq, hsum_eq, mul_comm] at hdiam
  have hpow : ∏ j : Fin (n - 2), balancedMass (δ j) ≤ q ^ (n - 2) :=
    (Finset.prod_le_prod fun j _ ↦ (hδ_mem j).2.1).trans_eq (by simp)
  exact ⟨w, hw_prim, hw_mod, hdiam, by nlinarith⟩

/-- **Two-dimensional kernels (`M-thmE`, `M-thm:corank-model`)**: if `2 ≤ n`, `2 ≤ q`, and
`shortRelRank q T = n - 2`, then `T` admits a primitive `q`-model `w` of diameter at most
`q ^ (n - 2) * (q + 1)`. -/
theorem corank_two_primitive_model {n q : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q)
    {T : Fin (n + 1) → ℝ} (hT : StrictMono T) (hrank : shortRelRank q T = n - 2) :
    ∃ w : Fin (n + 1) → ℤ,
      IsPrimitiveAlphabet w ∧ IsOrderModel q T w ∧ alphabetDiam w ≤ q ^ (n - 2) * (q + 1) := by
  obtain ⟨δ₀, hδ_mem, hδ_li, _⟩ := exists_zeroProfile_basis q T
  let e : Fin (n - 2) ≃ Fin (shortRelRank q T) := Equiv.cast (congrArg Fin hrank.symm)
  obtain ⟨w, hw_prim, hw_mod, hdiam, hpow⟩ := corank_two_primitive_model_of_basis hn hq hT hrank
    (δ := δ₀ ∘ e) (fun j ↦ hδ_mem (e j)) (hδ_li.comp e e.injective)
  exact ⟨w, hw_prim, hw_mod, hdiam.trans hpow⟩

/-- Corank-two extremal real family `{0, θ} ∪ {q ^ j : 0 ≤ j ≤ k}` of length `m = k + 3`
(`M-thm:corank-model`, line 556). -/
def corankTwoWitness (k q : ℕ) (θ : ℝ) : Fin (k + 3) → ℝ :=
  Fin.cons 0 (Fin.cons θ fun j : Fin (k + 1) ↦ (q : ℝ) ^ j.val)

/-- Definitional unfolding of `corankTwoWitness`. -/
theorem corankTwoWitness_def (k q : ℕ) (θ : ℝ) :
    corankTwoWitness k q θ =
      Fin.cons 0 (Fin.cons θ fun j : Fin (k + 1) ↦ (q : ℝ) ^ j.val) := by rfl

@[simp, grind =] theorem corankTwoWitness_zero (k q : ℕ) (θ : ℝ) :
    corankTwoWitness k q θ 0 = 0 := by rfl

@[simp, grind =] theorem corankTwoWitness_one (k q : ℕ) (θ : ℝ) :
    corankTwoWitness k q θ 1 = θ := by rfl

@[simp, grind =] theorem corankTwoWitness_succ_succ (k q : ℕ) (θ : ℝ) (j : Fin (k + 1)) :
    corankTwoWitness k q θ j.succ.succ = (q : ℝ) ^ j.val := by rfl

/-- Corank-two equality model `{0, 1} ∪ {q ^ j * (q + 1) : 0 ≤ j ≤ k}` (`M-thm:corank-model`,
line 568). -/
def corankTwoModel (k q : ℕ) : Fin (k + 3) → ℤ :=
  Fin.cons 0 (Fin.cons 1 fun j : Fin (k + 1) ↦ (q : ℤ) ^ j.val * ((q : ℤ) + 1))

/-- Definitional unfolding of `corankTwoModel`. -/
theorem corankTwoModel_def (k q : ℕ) :
    corankTwoModel k q =
      Fin.cons 0 (Fin.cons 1 fun j : Fin (k + 1) ↦ (q : ℤ) ^ j.val * ((q : ℤ) + 1)) := by rfl

@[simp, grind =] theorem corankTwoModel_zero (k q : ℕ) : corankTwoModel k q 0 = 0 := by rfl

@[simp, grind =] theorem corankTwoModel_one (k q : ℕ) : corankTwoModel k q 1 = 1 := by rfl

@[simp, grind =] theorem corankTwoModel_succ_succ (k q : ℕ) (j : Fin (k + 1)) :
    corankTwoModel k q j.succ.succ = (q : ℤ) ^ j.val * ((q : ℤ) + 1) := by rfl

/-- `corankTwoWitness k q θ` is strictly increasing when `2 ≤ q` and `0 < θ < 1`. -/
theorem strictMono_corankTwoWitness {k q : ℕ} (hq : 2 ≤ q) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    StrictMono (corankTwoWitness k q θ) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦
    Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun j ↦ ?_) i') i
  · simp [hθ0]
  · change corankTwoWitness k q θ 1 < corankTwoWitness k q θ (0 : Fin (k + 1)).succ.succ
    rw [corankTwoWitness_one, corankTwoWitness_succ_succ]; simpa using hθ1
  · change corankTwoWitness k q θ j.castSucc.succ.succ < corankTwoWitness k q θ j.succ.succ.succ
    simp only [corankTwoWitness_succ_succ]
    exact pow_lt_pow_right₀ hq1 j.castSucc_lt_succ

/-- `corankTwoModel k q` is strictly increasing for `2 ≤ q`. -/
theorem strictMono_corankTwoModel {k q : ℕ} (hq : 2 ≤ q) : StrictMono (corankTwoModel k q) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦
    Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun j ↦ ?_) i') i
  · simp
  · change corankTwoModel k q 1 < corankTwoModel k q (0 : Fin (k + 1)).succ.succ
    rw [corankTwoModel_one, corankTwoModel_succ_succ]; simp; omega
  · change corankTwoModel k q j.castSucc.succ.succ < corankTwoModel k q j.succ.succ.succ
    simp only [corankTwoModel_succ_succ]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by omega) j.castSucc_lt_succ) (by omega)

/-- `corankTwoModel k q` is always a primitive integer alphabet. -/
theorem isPrimitiveAlphabet_corankTwoModel (k q : ℕ) :
    IsPrimitiveAlphabet (corankTwoModel k q) := by
  rw [isPrimitiveAlphabet_iff]
  refine ⟨rfl, Nat.dvd_one.mp ?_⟩
  simpa using Finset.gcd_dvd (f := fun i : Fin (k + 3) ↦ (corankTwoModel k q i).natAbs)
    (Finset.mem_univ 1)

/-- The diameter of `corankTwoModel k q` is `q ^ k * (q + 1)`. -/
theorem alphabetDiam_corankTwoModel (k q : ℕ) :
    alphabetDiam (corankTwoModel k q) = q ^ k * (q + 1) := by
  rw [alphabetDiam_succ, show Fin.last (k + 2) = (Fin.last k).succ.succ from rfl,
    corankTwoModel_succ_succ, corankTwoModel_zero, sub_zero, Fin.val_last]
  have hcast : (q : ℤ) ^ k * ((q : ℤ) + 1) = ((q ^ k * (q + 1) : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, Int.toNat_natCast]

private lemma dotReal_corankTwoWitness_eq_zero_iff {k q : ℕ} {θ : ℝ} (hθ : Irrational θ)
    (δ : Fin (k + 3) → ℤ) :
    dotReal (corankTwoWitness k q θ) δ = 0 ↔
      δ 1 = 0 ∧ ∑ j : Fin (k + 1), δ j.succ.succ * (q : ℤ) ^ j.val = 0 := by
  have hsum : dotReal (corankTwoWitness k q θ) δ =
      (δ 1 : ℝ) * θ + ((∑ j : Fin (k + 1), δ j.succ.succ * (q : ℤ) ^ j.val : ℤ) : ℝ) := by
    rw [dotReal_def, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [corankTwoWitness_zero, corankTwoWitness_one, corankTwoWitness_succ_succ]
  rw [hsum]
  refine ⟨fun h0 ↦ ?_, fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩
  have hd1 : δ 1 = 0 := by
    by_contra hne
    have hneR : (δ 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
    refine hθ.ne_rational (-(∑ j : Fin (k + 1), δ j.succ.succ * (q : ℤ) ^ j.val)) (δ 1) ?_
    rw [eq_div_iff hneR]
    have hmul : θ * (δ 1 : ℝ) = -((∑ j : Fin (k + 1), δ j.succ.succ * (q : ℤ) ^ j.val : ℤ) : ℝ) :=
      by linarith
    rw [hmul, Int.cast_neg]
  refine ⟨hd1, ?_⟩
  rw [hd1, Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h0; exact h0

/-- `corankTwoModel k q` is an order-preserving `q`-model of `corankTwoWitness k q θ`. -/
theorem isOrderModel_corankTwoModel {k q : ℕ} (hq : 2 ≤ q) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hθ : Irrational θ) :
    IsOrderModel q (corankTwoWitness k q θ) (corankTwoModel k q) := by
  refine isOrderModel_iff_int.mpr ⟨strictMono_corankTwoWitness hq hθ0 hθ1,
    strictMono_corankTwoModel hq, fun δ hbal hmass ↦ ?_⟩
  rw [dotReal_corankTwoWitness_eq_zero_iff hθ]
  have hdotI : dotInt (corankTwoModel k q) δ =
      δ 1 + ((q : ℤ) + 1) * ∑ j : Fin (k + 1), δ j.succ.succ * (q : ℤ) ^ j.val := by
    rw [dotInt_def, Fin.sum_univ_succ, Fin.sum_univ_succ,
      show (0 : Fin (k + 2)).succ = (1 : Fin (k + 3)) from rfl,
      corankTwoModel_zero, corankTwoModel_one, mul_zero, zero_add, mul_one, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [corankTwoModel_succ_succ]; ring
  rw [hdotI]
  refine ⟨fun ⟨h1, h2⟩ ↦ by simp [h1, h2], fun hI ↦ ?_⟩
  have habs : (δ 1).natAbs ≤ q := (hbal.natAbs_le_balancedMass 1).trans hmass
  have hd1 : δ 1 = 0 := by
    by_contra hne
    have hdvd : ((q : ℤ) + 1) ∣ δ 1 := ⟨-(∑ j : Fin (k + 1), δ j.succ.succ * (q : ℤ) ^ j.val),
      by linarith⟩
    have hndvd : (q + 1) ∣ (δ 1).natAbs := Int.ofNat_dvd_left.mp hdvd
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hndvd
    omega
  refine ⟨hd1, ?_⟩
  rw [hd1, zero_add, mul_eq_zero] at hI
  exact hI.resolve_left (by omega)

private def powerRel (k q : ℕ) (j : Fin k) : Fin (k + 3) → ℤ :=
  Pi.single 0 (-((q : ℤ) - 1)) + Pi.single j.castSucc.succ.succ (q : ℤ) +
    Pi.single j.succ.succ.succ (-1)

private lemma sum_powerRel_mul {k : ℕ} {R : Type*} [CommRing R] (q : ℕ) (j : Fin k)
    (f : Fin (k + 3) → R) (hf0 : f 0 = 0) :
    ∑ i : Fin (k + 3), (powerRel k q j i : R) * f i =
      (q : R) * f j.castSucc.succ.succ - f j.succ.succ.succ := by
  have hsingle : ∀ (p : Fin (k + 3)) (a : ℤ),
      ∑ i : Fin (k + 3), (((Pi.single p a : Fin (k + 3) → ℤ) i : ℤ) : R) * f i = (a : R) * f p :=
    fun p a ↦ by
      have hc : ∀ i : Fin (k + 3), (((Pi.single p a : Fin (k + 3) → ℤ) i : ℤ) : R) * f i =
          if i = p then (a : R) * f p else 0 := fun i ↦ by
        rw [Pi.single_apply]; split_ifs with h <;> simp [h]
      rw [Finset.sum_congr rfl fun i _ ↦ hc i, Finset.sum_ite_eq']; simp
  simp only [powerRel, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
    hsingle, hf0, mul_zero, zero_add]
  push_cast; ring

/-- **Complete sharpness of two-dimensional kernels (`M-thmE`, `M-thm:corank-model`)**: for any
`k : ℕ`, `2 ≤ q`, and irrational `θ ∈ (0, 1)`, `corankTwoWitness k q θ` has
`shortRelRank q = k` and exact minimum model diameter `q ^ k * (q + 1)`, attained by
`corankTwoModel k q`. -/
theorem corankTwoWitness_sharp (k : ℕ) {q : ℕ} (hq : 2 ≤ q) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hθ : Irrational θ) :
    StrictMono (corankTwoWitness k q θ) ∧
      shortRelRank q (corankTwoWitness k q θ) = k ∧
      IsPrimitiveAlphabet (corankTwoModel k q) ∧
      IsOrderModel q (corankTwoWitness k q θ) (corankTwoModel k q) ∧
      alphabetDiam (corankTwoModel k q) = q ^ k * (q + 1) ∧
      minModelDiam q (corankTwoWitness k q θ) = q ^ k * (q + 1) := by
  let T := corankTwoWitness k q θ
  have hT := strictMono_corankTwoWitness (k := k) hq hθ0 hθ1
  have hmod := isOrderModel_corankTwoModel (k := k) hq hθ0 hθ1 hθ
  have hδ_mem : ∀ j : Fin k, powerRel k q j ∈ zeroProfile q T := fun j ↦ by
    have h0a : (0 : Fin (k + 3)) ≠ j.castSucc.succ.succ := (Fin.succ_ne_zero _).symm
    have h0b : (0 : Fin (k + 3)) ≠ j.succ.succ.succ := (Fin.succ_ne_zero _).symm
    have hab : j.castSucc.succ.succ ≠ j.succ.succ.succ :=
      fun h ↦ j.castSucc_lt_succ.ne (Fin.succ_injective _ (Fin.succ_injective _ h))
    refine ⟨by rw [isBalanced_iff]; simp [powerRel, Finset.sum_add_distrib], ?_, ?_⟩
    · rw [balancedMass_def]
      have hc : ∀ i : Fin (k + 3),
          (powerRel k q j i).toNat = if i = j.castSucc.succ.succ then q else 0 := fun i ↦ by
        dsimp [powerRel]; rw [Pi.single_apply, Pi.single_apply, Pi.single_apply]
        split_ifs with h1 h2 h3 <;> simp_all; omega
      simp [hc]
    · rw [dotReal_def]
      have hs := sum_powerRel_mul (R := ℝ) q j T (by simp [T])
      rw [hs]; dsimp [T]
      rw [corankTwoWitness_succ_succ, corankTwoWitness_succ_succ, Fin.val_castSucc, Fin.val_succ,
        pow_succ']
      ring
  let u : Fin k → (Fin (k + 2) → ℚ) := fun j i ↦ (deleteZero (powerRel k q j) i : ℚ)
  have hu_apply : ∀ (j : Fin k) (i : Fin (k + 2)),
      u j i = if i = j.castSucc.succ then (q : ℚ) else if i = j.succ.succ then -1 else 0 :=
    fun j i ↦ by
      change (deleteZero (powerRel k q j) i : ℚ) = _
      rw [deleteZero_apply]; dsimp [powerRel]
      rw [Pi.single_apply, Pi.single_apply, Pi.single_apply]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero i)]
      simp only [Fin.succ_inj]
      split_ifs with h1 h2
      · subst h1; exact absurd (Fin.succ_injective _ h2) j.castSucc_lt_succ.ne
      · simp
      · simp
      · simp
  have hu_li : LinearIndependent ℚ u := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hstrong : ∀ m : ℕ, ∀ hm : m < k, c ⟨m, hm⟩ = 0 := fun m ↦ by
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm; let j₀ : Fin k := ⟨m, hm⟩
        have hcoord := congrFun hc j₀.castSucc.succ
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
        have hsum_k : ∑ j : Fin k, c j * u j j₀.castSucc.succ = c j₀ * (q : ℚ) := by
          calc ∑ j : Fin k, c j * u j j₀.castSucc.succ = c j₀ * u j₀ j₀.castSucc.succ := by
                refine Finset.sum_eq_single j₀ (fun j _ hne ↦ ?_)
                  (fun h ↦ absurd (Finset.mem_univ _) h)
                rw [hu_apply]; split_ifs with h1 h2
                · exact absurd (Fin.castSucc_injective k (Fin.succ_injective _ h1)).symm hne
                · have hj_lt : j.val < m := by
                    have := congrArg Fin.val (Fin.succ_injective _ h2); simp [j₀] at this; omega
                  simp [ih j.val hj_lt j.isLt]
                · simp
            _ = c j₀ * (q : ℚ) := by simp [hu_apply]
        rw [hsum_k] at hcoord
        exact (mul_eq_zero.mp hcoord).resolve_right (by positivity)
    exact fun j ↦ hstrong j.val j.isLt
  have hrank_ge : k ≤ shortRelRank q T := by
    rw [shortRelRank_def]
    calc k = Module.finrank ℚ (Submodule.span ℚ (Set.range u)) := by
          rw [finrank_span_eq_card hu_li, Fintype.card_fin]
      _ ≤ Module.finrank ℚ (shortRelSubspace q T) := Submodule.finrank_mono (by
          rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
          exact deleteZero_mem_shortRelSubspace (hδ_mem j))
  let φ : (Fin (k + 2) → ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
    { toFun := fun v ↦ (v 0, ∑ j : Fin (k + 1), v j.succ * (q : ℚ) ^ j.val)
      map_add' := fun x y ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [mul_assoc, ← Finset.mul_sum] }
  have hφ_surj : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun p _ ↦ by
    let e₀ : Fin (k + 2) → ℚ := fun i ↦ if i = 0 then 1 else 0
    let e₁ : Fin (k + 2) → ℚ := fun i ↦ if i = 1 then 1 else 0
    have he₀ : φ e₀ = (1, 0) := by
      ext <;> simp [φ, e₀]
    have he₁ : φ e₁ = (0, 1) := by
      ext
      · simp [φ, e₁]
      · dsimp [φ, e₁]
        rw [Finset.sum_eq_single 0
          (fun j _ hj ↦ by
            have hne : j.succ ≠ 1 := fun h ↦ hj (by simpa using congrArg Fin.val h)
            simp [hne])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
    refine ⟨p.1 • e₀ + p.2 • e₁, ?_⟩
    rw [map_add, map_smul, map_smul, he₀, he₁]
    ext <;> simp
  have hsub_ker : shortRelSubspace q T ≤ LinearMap.ker φ := by
    rw [shortRelSubspace_def, Submodule.span_le]
    rintro _ ⟨δ, hδ, rfl⟩
    obtain ⟨hd1, hdsum⟩ := (dotReal_corankTwoWitness_eq_zero_iff hθ δ).mp hδ.2.2
    change φ _ = 0; ext
    · simpa [φ, deleteZero_apply] using hd1
    · change (∑ j : Fin (k + 1), (δ j.succ.succ : ℚ) * (q : ℚ) ^ j.val) = 0
      exact_mod_cast hdsum
  have hrank_le : shortRelRank q T ≤ k := by
    have hfr := LinearMap.finrank_range_add_finrank_ker φ
    rw [hφ_surj, finrank_top, Module.finrank_prod, Module.finrank_self,
      Module.finrank_fin_fun] at hfr
    have hle := Submodule.finrank_mono hsub_ker
    rw [← shortRelRank_def] at hle; omega
  have hdiam_le : minModelDiam q T ≤ q ^ k * (q + 1) :=
    (minModelDiam_le hmod).trans_eq (alphabetDiam_corankTwoModel k q)
  have hdiam_ge : q ^ k * (q + 1) ≤ minModelDiam q T := by
    refine le_minModelDiam ⟨corankTwoModel k q, hmod⟩ fun S hS ↦ ?_
    let s : Fin (k + 3) → ℤ := fun i ↦ S i - S 0
    have hs0 : s 0 = 0 := sub_self (S 0)
    have hs_sm : StrictMono s := fun _ _ hij ↦ sub_lt_sub_right (hS.strictMono_int hij) (S 0)
    have hstep : ∀ j : Fin k, s j.succ.succ.succ = (q : ℤ) * s j.castSucc.succ.succ := fun j ↦ by
      have hdot : dotInt s (powerRel k q j) = 0 := by
        rw [show s = fun i ↦ S i + (-S 0) from rfl,
          dotInt_add_const_of_isBalanced S (-S 0) (hδ_mem j).1]
        exact ((isOrderModel_iff_int.mp hS).2.2 _ (hδ_mem j).1 (hδ_mem j).2.1).mp (hδ_mem j).2.2
      have hs_eq := sum_powerRel_mul (R := ℤ) q j s hs0
      simp only [Int.cast_id] at hs_eq
      rw [dotInt_def, hs_eq] at hdot; linarith
    let idx1 : Fin (k + 3) := (0 : Fin (k + 2)).succ
    let idx2 : Fin (k + 3) := (0 : Fin (k + 1)).succ.succ
    have hidx1_eq : idx1 = 1 := rfl
    have hpow_eq : ∀ m : ℕ, ∀ hm : m < k + 1,
        s (⟨m, hm⟩ : Fin (k + 1)).succ.succ = (q : ℤ) ^ m * s idx2 := fun m ↦ by
      induction m with
      | zero => intro _; simp [idx2]
      | succ m ih =>
        intro hm
        have hst := hstep ⟨m, by omega⟩
        have hc1 : (⟨m, by omega⟩ : Fin k).succ.succ.succ =
            (⟨m + 1, hm⟩ : Fin (k + 1)).succ.succ := rfl
        have hc2 : (⟨m, by omega⟩ : Fin k).castSucc.succ.succ =
            (⟨m, by omega⟩ : Fin (k + 1)).succ.succ := rfl
        rw [hc1, hc2, ih (by omega)] at hst; rw [hst, pow_succ']; ring
    have h01_lt : (0 : Fin (k + 3)) < idx1 := Fin.succ_pos 0
    have h01 : (0 : Fin (k + 3)) ≠ idx1 := (Fin.succ_ne_zero 0).symm
    have h12_lt : idx1 < idx2 := Fin.succ_lt_succ_iff.mpr (Fin.succ_pos 0)
    have h12 : idx1 ≠ idx2 := h12_lt.ne
    have h02 : (0 : Fin (k + 3)) ≠ idx2 := (Fin.succ_ne_zero _).symm
    have hs1_pos : 0 < s idx1 := by rw [← hs0]; exact hs_sm h01_lt
    have hs12 : s idx1 < s idx2 := hs_sm h12_lt
    have hs2_ge : (q : ℤ) + 1 ≤ s idx2 := by
      by_contra hlt
      let γ : Fin (k + 3) → ℤ :=
        Pi.single 0 (s idx1 - s idx2) + Pi.single idx1 (s idx2) + Pi.single idx2 (-s idx1)
      have hbalγ : IsBalanced γ := by rw [isBalanced_iff]; simp [γ, Finset.sum_add_distrib]
      have hmassγ : balancedMass γ ≤ q := by
        rw [balancedMass_def]
        have hc : ∀ i : Fin (k + 3), (γ i).toNat = if i = idx1 then (s idx2).toNat else 0 :=
          fun i ↦ by
            dsimp [γ]; rw [Pi.single_apply, Pi.single_apply, Pi.single_apply]
            split_ifs with c0 c1 c2 <;> simp_all <;> omega
        simp only [hc, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; omega
      have hdotγ : dotInt S γ = 0 := by
        have hd : dotInt s γ = 0 := by
          rw [dotInt_def]
          have hsingle : ∀ (p : Fin (k + 3)) (a : ℤ),
              ∑ i : Fin (k + 3), (Pi.single p a : Fin (k + 3) → ℤ) i * s i = a * s p :=
            fun p a ↦ by
              rw [Finset.sum_eq_single p (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, zero_mul])
                (fun h ↦ absurd (Finset.mem_univ _) h)]
              simp
          dsimp [γ]
          simp only [add_mul, Finset.sum_add_distrib, hsingle, hs0]
          ring
        rwa [show s = fun i ↦ S i + (-S 0) from rfl,
          dotInt_add_const_of_isBalanced S (-S 0) hbalγ] at hd
      have hR := ((isOrderModel_iff_int.mp hS).2.2 γ hbalγ hmassγ).mpr hdotγ
      have hd1 := ((dotReal_corankTwoWitness_eq_zero_iff hθ γ).mp hR).1
      rw [← hidx1_eq] at hd1
      have hg1 : γ idx1 = s idx2 := by
        dsimp [γ]
        rw [Pi.single_eq_of_ne h01.symm, Pi.single_eq_same, Pi.single_eq_of_ne h12]
        ring
      omega
    have hlast : s (Fin.last (k + 2)) = (q : ℤ) ^ k * s idx2 := hpow_eq k (Nat.lt_succ_self k)
    have hdiam_eq : (alphabetDiam S : ℤ) = s (Fin.last (k + 2)) :=
      intCast_alphabetDiam_succ hS.strictMono_int.monotone
    exact Int.ofNat_le.mp (by
      rw [hdiam_eq, hlast]; push_cast
      exact mul_le_mul_of_nonneg_left hs2_ge (pow_nonneg (by omega) k))
  exact ⟨hT, le_antisymm hrank_le hrank_ge, isPrimitiveAlphabet_corankTwoModel k q, hmod,
    alphabetDiam_corankTwoModel k q, le_antisymm hdiam_le hdiam_ge⟩

/-- Concrete irrational witness `√2 - 1 ∈ (0, 1)`. -/
theorem sqrt_two_sub_one_spec :
    0 < Real.sqrt 2 - 1 ∧ Real.sqrt 2 - 1 < 1 ∧ Irrational (Real.sqrt 2 - 1) := by
  have hgt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hlt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' zero_lt_two]; norm_num
  have hirr : Irrational (Real.sqrt 2 - 1) :=
    fun ⟨r, hr⟩ ↦ irrational_sqrt_two ⟨r + 1, by push_cast; linarith⟩
  exact ⟨by linarith, by linarith, hirr⟩

/-- **Universal sharpness of `q ^ (m - 3) * (q + 1)` over rank `m - 3` (`M-thm:corank-model`)**:
for every `k : ℕ` and `2 ≤ q`, there exists a strictly increasing `(k + 3)`-letter real alphabet
of `shortRelRank = k` whose `minModelDiam` equals `q ^ k * (q + 1)`. -/
theorem corank_two_universal_sharp (k : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ T : Fin (k + 3) → ℝ, StrictMono T ∧ shortRelRank q T = k ∧
      minModelDiam q T = q ^ k * (q + 1) := by
  obtain ⟨h0, h1, hirr⟩ := sqrt_two_sub_one_spec
  obtain ⟨hT, hr, _, _, _, hm⟩ := corankTwoWitness_sharp k hq h0 h1 hirr
  exact ⟨corankTwoWitness k q (Real.sqrt 2 - 1), hT, hr, hm⟩

/-- **Section 1 Example sharpness (`line 138`)**: for any irrational `θ ∈ (0, 1)`, the exact
minimum model diameter of `![0, θ, 1, 2]` at `q = 2` is `6`. -/
theorem example_four_minModelDiam_eq_six {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hθ : Irrational θ) :
    minModelDiam 2 ![0, θ, 1, 2] = 6 := by
  have heq : (![0, θ, 1, 2] : Fin 4 → ℝ) = corankTwoWitness 1 2 θ := by
    ext i; fin_cases i
    · simp
    · simp
    · exact (corankTwoWitness_succ_succ 1 2 θ 0).trans (by norm_num) |>.symm
    · exact (corankTwoWitness_succ_succ 1 2 θ 1).trans (by norm_num) |>.symm
  rw [heq, (corankTwoWitness_sharp 1 (by decide : 2 ≤ 2) hθ0 hθ1 hθ).2.2.2.2.2]
  decide

end CorankTwoBounds

section LatticeSubdivisionProof

/-- The saturated integer kernel `ker_ℤ B = {z : Fin n → ℤ | ∀ i, ∑ j, B i j * z j = 0}`. -/
def intKernelOfRows {n k : ℕ} (B : Fin k → (Fin n → ℤ)) : AddSubgroup (Fin n → ℤ) where
  carrier := {z | ∀ i : Fin k, ∑ j, B i j * z j = 0}
  zero_mem' _ := by simp
  add_mem' hx hy i := by simp [mul_add, Finset.sum_add_distrib, hx i, hy i]
  neg_mem' hx i := by simp [mul_neg, Finset.sum_neg_distrib, hx i]

/-- Definitional unfolding of `intKernelOfRows`. -/
theorem intKernelOfRows_def {n k : ℕ} (B : Fin k → (Fin n → ℤ)) :
    (intKernelOfRows B : Set (Fin n → ℤ)) = {z | ∀ i : Fin k, ∑ j, B i j * z j = 0} := by rfl

@[simp, grind =] theorem mem_intKernelOfRows_iff {n k : ℕ} {B : Fin k → (Fin n → ℤ)}
    {z : Fin n → ℤ} :
    z ∈ intKernelOfRows B ↔ ∀ i : Fin k, ∑ j, B i j * z j = 0 := by rfl

private def detTwo {n : ℕ} (c₁ c₂ : Fin n) (x y : Fin n → ℤ) : ℤ :=
  x c₁ * y c₂ - x c₂ * y c₁

private lemma dvd_mul_gcd_of_dvd_mul {a b u v : ℕ} (hu : a ∣ b * u) (hv : a ∣ b * v) :
    a ∣ b * Nat.gcd u v := by
  obtain ⟨k₁, hk₁⟩ := hu; obtain ⟨k₂, hk₂⟩ := hv
  refine Int.ofNat_dvd.mp ⟨(k₁ : ℤ) * Nat.gcdA u v + (k₂ : ℤ) * Nat.gcdB u v, ?_⟩
  have hbez := Nat.gcd_eq_gcd_ab u v
  calc ((b * Nat.gcd u v : ℕ) : ℤ) = (b : ℤ) * (Nat.gcd u v : ℤ) := by push_cast; rfl
    _ = (b : ℤ) * ((u : ℤ) * Nat.gcdA u v + (v : ℤ) * Nat.gcdB u v) := by rw [hbez]
    _ = ((b * u : ℕ) : ℤ) * Nat.gcdA u v + ((b * v : ℕ) : ℤ) * Nat.gcdB u v := by push_cast; ring
    _ = (a : ℤ) * ((k₁ : ℤ) * Nat.gcdA u v + (k₂ : ℤ) * Nat.gcdB u v) := by
      rw [hk₁, hk₂]; push_cast; ring

private lemma dvd_of_dvd_mul_finset_gcd_one {ι : Type*} {s : Finset ι}
    {f : ι → ℕ} {a b : ℕ} (hdvd : ∀ i ∈ s, a ∣ b * f i) (hgcd : s.gcd f = 1) : a ∣ b := by
  classical
  have hall : ∀ t : Finset ι, (∀ i ∈ t, a ∣ b * f i) → a ∣ b * t.gcd f := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert x t _ ih =>
      intro ht; rw [Finset.gcd_insert]
      exact dvd_mul_gcd_of_dvd_mul (ht x (Finset.mem_insert_self x t))
        (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  have hs := hall s hdvd
  rwa [hgcd, mul_one] at hs

private lemma span_two_of_detTwo_ne_zero {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    (hdim : Module.finrank ℝ W = 2) {u v : Fin n → ℤ}
    (hu : (fun i ↦ (u i : ℝ)) ∈ W) (hv : (fun i ↦ (v i : ℝ)) ∈ W)
    {c₁ c₂ : Fin n} (hdet : detTwo c₁ c₂ u v ≠ 0) :
    LinearIndependent ℝ ![fun i ↦ (u i : ℝ), fun i ↦ (v i : ℝ)] ∧
      Submodule.span ℝ {fun i ↦ (u i : ℝ), fun i ↦ (v i : ℝ)} = W := by
  have hli : LinearIndependent ℝ ![fun i ↦ (u i : ℝ), fun i ↦ (v i : ℝ)] := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have h1 := congrFun ha c₁; have h2 := congrFun ha c₂
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    have hdR : ((detTwo c₁ c₂ u v : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdet
    have ha0 : a 0 * ((detTwo c₁ c₂ u v : ℤ) : ℝ) = 0 := by
      dsimp [detTwo]; push_cast
      calc a 0 * ((u c₁ : ℝ) * (v c₂ : ℝ) - (u c₂ : ℝ) * (v c₁ : ℝ))
          = (a 0 * (u c₁ : ℝ) + a 1 * (v c₁ : ℝ)) * (v c₂ : ℝ) -
            (a 0 * (u c₂ : ℝ) + a 1 * (v c₂ : ℝ)) * (v c₁ : ℝ) := by ring
        _ = 0 := by rw [h1, h2]; ring
    have ha1 : a 1 * ((detTwo c₁ c₂ u v : ℤ) : ℝ) = 0 := by
      dsimp [detTwo]; push_cast
      calc a 1 * ((u c₁ : ℝ) * (v c₂ : ℝ) - (u c₂ : ℝ) * (v c₁ : ℝ))
          = (u c₁ : ℝ) * (a 0 * (u c₂ : ℝ) + a 1 * (v c₂ : ℝ)) -
            (u c₂ : ℝ) * (a 0 * (u c₁ : ℝ) + a 1 * (v c₁ : ℝ)) := by ring
        _ = 0 := by rw [h1, h2]; ring
    intro k; fin_cases k
    · exact (mul_eq_zero.mp ha0).resolve_right hdR
    · exact (mul_eq_zero.mp ha1).resolve_right hdR
  refine ⟨hli, ?_⟩
  have hset : ({fun i ↦ (u i : ℝ), fun i ↦ (v i : ℝ)} : Set (Fin n → ℝ)) =
      Set.range ![fun i ↦ (u i : ℝ), fun i ↦ (v i : ℝ)] := by
    ext x; constructor
    · rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
    · rintro ⟨k, rfl⟩; fin_cases k <;> simp
  rw [hset]
  exact Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; fin_cases k <;> assumption))
    (by rw [finrank_span_eq_card hli, Fintype.card_fin, hdim])

private lemma cramer_intKernel {n k : ℕ} {B : Fin k → (Fin n → ℤ)}
    (hdim : Module.finrank ℝ (realKernelOfRows B) = 2) {u v : Fin n → ℤ}
    (hu : u ∈ intKernelOfRows B) (hv : v ∈ intKernelOfRows B)
    {c₁ c₂ : Fin n} (hdet : detTwo c₁ c₂ u v ≠ 0) {z : Fin n → ℤ}
    (hz : z ∈ intKernelOfRows B) :
    detTwo c₁ c₂ u v • z = detTwo c₁ c₂ z v • u + detTwo c₁ c₂ u z • v := by
  have huW : (fun i ↦ (u i : ℝ)) ∈ realKernelOfRows B :=
    mem_realKernelOfRows_iff.mpr fun i ↦ by exact_mod_cast hu i
  have hvW : (fun i ↦ (v i : ℝ)) ∈ realKernelOfRows B :=
    mem_realKernelOfRows_iff.mpr fun i ↦ by exact_mod_cast hv i
  have hzW : (fun i ↦ (z i : ℝ)) ∈ realKernelOfRows B :=
    mem_realKernelOfRows_iff.mpr fun i ↦ by exact_mod_cast hz i
  obtain ⟨_, hspan⟩ := span_two_of_detTwo_ne_zero hdim huW hvW hdet
  rw [← hspan, Submodule.mem_span_insert] at hzW
  obtain ⟨α, y, hy, hz_eq⟩ := hzW
  rw [Submodule.mem_span_singleton] at hy; obtain ⟨β, rfl⟩ := hy
  have hz_coord : ∀ j : Fin n, (z j : ℝ) = α * (u j : ℝ) + β * (v j : ℝ) := fun j ↦ by
    simpa using congrFun hz_eq j
  have hd1 : ((detTwo c₁ c₂ z v : ℤ) : ℝ) = α * ((detTwo c₁ c₂ u v : ℤ) : ℝ) := by
    push_cast [detTwo]; rw [hz_coord c₁, hz_coord c₂]; ring
  have hd2 : ((detTwo c₁ c₂ u z : ℤ) : ℝ) = β * ((detTwo c₁ c₂ u v : ℤ) : ℝ) := by
    push_cast [detTwo]; rw [hz_coord c₁, hz_coord c₂]; ring
  ext j; refine Int.cast_injective (α := ℝ) ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, hd1, hd2,
    hz_coord j]
  ring

private lemma gcd_mul_gcdReduce {n : ℕ} (w : Fin n → ℤ) (i : Fin n) :
    (alphabetGcd w : ℤ) * gcdReduce w i = w i := by
  rw [alphabetGcd_def, gcdReduce_def, alphabetGcd_def]
  exact Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i)))

private lemma alphabetGcd_pos_of_ne {n : ℕ} {w : Fin n → ℤ} (hw : w ≠ 0) : 0 < alphabetGcd w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  rw [alphabetGcd_def, Nat.pos_iff_ne_zero, ne_eq, Finset.gcd_eq_zero_iff]; push Not
  exact ⟨i, Finset.mem_univ i, Int.natAbs_ne_zero.mpr hi⟩

private lemma alphabetGcd_gcdReduce {n : ℕ} {w : Fin n → ℤ} (hw : w ≠ 0) :
    alphabetGcd (gcdReduce w) = 1 := by
  have hg := alphabetGcd_pos_of_ne hw
  have hdvd : alphabetGcd w * alphabetGcd (gcdReduce w) ∣ alphabetGcd w := by
    rw [alphabetGcd_def]; refine Finset.dvd_gcd fun i _ ↦ ?_
    rw [show (w i).natAbs = alphabetGcd w * (gcdReduce w i).natAbs by
      rw [← gcd_mul_gcdReduce w i, Int.natAbs_mul, Int.natAbs_natCast]]
    exact Nat.mul_dvd_mul_left _ (by rw [alphabetGcd_def]; exact Finset.gcd_dvd (Finset.mem_univ i))
  exact Nat.dvd_one.mp ((Nat.mul_dvd_mul_iff_left hg).mp (by simpa using hdvd))

private lemma lattice_subdiv_step {n k : ℕ} (hn : 2 ≤ n) {B : Fin k → (Fin n → ℤ)}
    (hdim : Module.finrank ℝ (realKernelOfRows B) = 2) {H : ℤ} {c₁ c₂ : Fin n} :
    ∀ (m : ℕ) (u₀ v₀ : Fin n → ℤ),
      (detTwo c₁ c₂ u₀ v₀).natAbs = m → detTwo c₁ c₂ u₀ v₀ ≠ 0 →
      u₀ ∈ intKernelOfRows B → v₀ ∈ intKernelOfRows B →
      alphabetGcd u₀ = 1 → alphabetGcd v₀ = 1 →
      (fun i ↦ (u₀ i : ℝ)) ∈ orderedCone (realKernelOfRows B) →
      (fun i ↦ (v₀ i : ℝ)) ∈ orderedCone (realKernelOfRows B) →
      0 < u₀ ⟨n - 1, by omega⟩ → u₀ ⟨n - 1, by omega⟩ ≤ H →
      0 < v₀ ⟨n - 1, by omega⟩ → v₀ ⟨n - 1, by omega⟩ ≤ H →
      ∃ u v : Fin n → ℤ,
        u ∈ intKernelOfRows B ∧ v ∈ intKernelOfRows B ∧
        (fun i ↦ (u i : ℝ)) ∈ orderedCone (realKernelOfRows B) ∧
        (fun i ↦ (v i : ℝ)) ∈ orderedCone (realKernelOfRows B) ∧
        detTwo c₁ c₂ u v ≠ 0 ∧
        0 < u ⟨n - 1, by omega⟩ ∧ u ⟨n - 1, by omega⟩ ≤ H ∧
        0 < v ⟨n - 1, by omega⟩ ∧ v ⟨n - 1, by omega⟩ ≤ H ∧
        ∀ z ∈ intKernelOfRows B, ∃ a b : ℤ, z = a • u + b • v := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u₀ v₀ hm hdet huB hvB hugcd hvgcd huC hvC hu_pos hu_le hv_pos hv_le
    let d := detTwo c₁ c₂ u₀ v₀
    by_cases hspan : ∀ z ∈ intKernelOfRows B, d ∣ detTwo c₁ c₂ z v₀ ∧ d ∣ detTwo c₁ c₂ u₀ z
    · refine ⟨u₀, v₀, huB, hvB, huC, hvC, hdet, hu_pos, hu_le, hv_pos, hv_le, fun z hz ↦ ?_⟩
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hspan z hz
      refine ⟨a, b, funext fun j ↦ ?_⟩
      have hcr := congrFun (cramer_intKernel hdim huB hvB hdet hz) j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcr ⊢
      rw [ha, hb] at hcr
      exact mul_left_cancel₀ hdet (by linarith)
    · push Not at hspan; obtain ⟨z₀, hz₀B, hndvd⟩ := hspan
      let s : ℤ := if 0 < d then 1 else -1
      let Δ : ℤ := s * d
      have hs_sq : s * s = 1 := by dsimp [s]; split_ifs <;> rfl
      have hΔ_eq : Δ = |d| := by
        dsimp [Δ, s]; split_ifs with hp
        · simp [abs_of_pos hp]
        · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hdet)]
      have hΔ_pos : 0 < Δ := by rw [hΔ_eq]; exact abs_pos.mpr hdet
      have hΔ_nat : Δ.natAbs = m := by
        have h1 : (Δ.natAbs : ℤ) = Δ := Int.natCast_natAbs Δ |>.trans (abs_of_pos hΔ_pos)
        have h2 : (d.natAbs : ℤ) = |d| := Int.natCast_natAbs d
        omega
      let x₁ := s * detTwo c₁ c₂ z₀ v₀; let x₂ := s * detTwo c₁ c₂ u₀ z₀
      let q₁ := x₁ / Δ; let r₁ := x₁ - q₁ * Δ
      let q₂ := x₂ / Δ; let r₂ := x₂ - q₂ * Δ
      have hr1_nn : 0 ≤ r₁ := by dsimp [r₁, q₁]; linarith [Int.ediv_mul_le x₁ hΔ_pos.ne']
      have hr1_lt : r₁ < Δ := by dsimp [r₁, q₁]; linarith [Int.lt_ediv_add_one_mul_self x₁ hΔ_pos]
      have hr2_nn : 0 ≤ r₂ := by dsimp [r₂, q₂]; linarith [Int.ediv_mul_le x₂ hΔ_pos.ne']
      have hr2_lt : r₂ < Δ := by dsimp [r₂, q₂]; linarith [Int.lt_ediv_add_one_mul_self x₂ hΔ_pos]
      have hr_nz : r₁ ≠ 0 ∨ r₂ ≠ 0 := by
        by_contra hboth; push Not at hboth
        refine hndvd ⟨q₁, ?_⟩ ⟨q₂, ?_⟩
        · have hx1 : x₁ = Δ * q₁ := by dsimp [r₁] at hboth; linarith [hboth.1]
          calc detTwo c₁ c₂ z₀ v₀ = s * x₁ := by dsimp [x₁]; rw [← mul_assoc, hs_sq, one_mul]
            _ = s * (Δ * q₁) := by rw [hx1]
            _ = s * s * (d * q₁) := by dsimp [Δ]; ring
            _ = d * q₁ := by rw [hs_sq, one_mul]
        · have hx2 : x₂ = Δ * q₂ := by dsimp [r₂] at hboth; linarith [hboth.2]
          calc detTwo c₁ c₂ u₀ z₀ = s * x₂ := by dsimp [x₂]; rw [← mul_assoc, hs_sq, one_mul]
            _ = s * (Δ * q₂) := by rw [hx2]
            _ = s * s * (d * q₂) := by dsimp [Δ]; ring
            _ = d * q₂ := by rw [hs_sq, one_mul]
      let w₁ : Fin n → ℤ := z₀ - q₁ • u₀ - q₂ • v₀
      have hw₁B : w₁ ∈ intKernelOfRows B :=
        (intKernelOfRows B).sub_mem ((intKernelOfRows B).sub_mem hz₀B
          (zsmul_mem huB q₁)) (zsmul_mem hvB q₂)
      have hw₁_comb : Δ • w₁ = r₁ • u₀ + r₂ • v₀ := by
        ext j
        have hcr := congrFun (cramer_intKernel hdim huB hvB hdet hz₀B) j
        dsimp [w₁, r₁, r₂]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcr ⊢
        have hs_cr : Δ * z₀ j = x₁ * u₀ j + x₂ * v₀ j := by
          dsimp [Δ, x₁, x₂]
          calc s * d * z₀ j = s * (d * z₀ j) := by ring
            _ = s * (detTwo c₁ c₂ z₀ v₀ * u₀ j + detTwo c₁ c₂ u₀ z₀ * v₀ j) := by rw [hcr]
            _ = s * detTwo c₁ c₂ z₀ v₀ * u₀ j + s * detTwo c₁ c₂ u₀ z₀ * v₀ j := by ring
        linarith [show Δ * (z₀ j - q₁ * u₀ j - q₂ * v₀ j) =
          Δ * z₀ j - q₁ * Δ * u₀ j - q₂ * Δ * v₀ j by ring,
          show (x₁ - q₁ * Δ) * u₀ j + (x₂ - q₂ * Δ) * v₀ j =
          x₁ * u₀ j + x₂ * v₀ j - q₁ * Δ * u₀ j - q₂ * Δ * v₀ j by ring]
      have no_zero_side : ∀ {r : ℤ} {y : Fin n → ℤ}, 0 < r → r < Δ → alphabetGcd y = 1 →
          Δ • w₁ = r • y → False := fun {r y} hr_pos hr_lt hygcd heq ↦ by
        have hdvd : Δ.natAbs ∣ r.natAbs :=
          dvd_of_dvd_mul_finset_gcd_one (s := Finset.univ) (f := fun i ↦ (y i).natAbs)
            (fun i _ ↦ by
              have hi := congrFun heq i
              simp only [Pi.smul_apply, smul_eq_mul] at hi
              exact ⟨(w₁ i).natAbs, by rw [← Int.natAbs_mul, ← Int.natAbs_mul, hi]⟩)
            (by rw [← alphabetGcd_def]; exact hygcd)
        have := Nat.le_of_dvd (by omega) hdvd; omega
      have hr1_pos : 0 < r₁ := lt_of_le_of_ne hr1_nn fun h0 ↦ by
        rcases hr_nz with h1 | h2
        · exact h1 h0.symm
        · exact no_zero_side (lt_of_le_of_ne hr2_nn h2.symm) hr2_lt hvgcd
            (by rw [← h0, zero_smul, zero_add] at hw₁_comb; exact hw₁_comb)
      have hr2_pos : 0 < r₂ := lt_of_le_of_ne hr2_nn fun h0 ↦ by
        rcases hr_nz with h1 | h2
        · exact no_zero_side (lt_of_le_of_ne hr1_nn h1.symm) hr1_lt hugcd
            (by rw [← h0, zero_smul, add_zero] at hw₁_comb; exact hw₁_comb)
        · exact h2 h0.symm
      let useFlip : Bool := decide (Δ < r₁ + r₂)
      let w₂ : Fin n → ℤ := if useFlip then u₀ + v₀ - w₁ else w₁
      let p₁ : ℤ := if useFlip then Δ - r₁ else r₁
      let p₂ : ℤ := if useFlip then Δ - r₂ else r₂
      have hw₂B : w₂ ∈ intKernelOfRows B := by
        dsimp [w₂]; split_ifs
        · exact (intKernelOfRows B).sub_mem ((intKernelOfRows B).add_mem huB hvB) hw₁B
        · exact hw₁B
      have hp_bounds : 0 < p₁ ∧ 0 < p₂ ∧ p₂ < Δ ∧ p₁ + p₂ ≤ Δ := by
        dsimp [p₁, p₂, useFlip]; split_ifs with hfl
        · have hgt : Δ < r₁ + r₂ := of_decide_eq_true hfl
          exact ⟨by omega, by omega, by omega, by omega⟩
        · have hle : ¬ Δ < r₁ + r₂ := of_decide_eq_false (Bool.eq_false_iff.mpr hfl)
          exact ⟨hr1_pos, hr2_pos, hr2_lt, by omega⟩
      have hw₂_comb : Δ • w₂ = p₁ • u₀ + p₂ • v₀ := by
        ext j; have hc := congrFun hw₁_comb j
        dsimp [w₂, p₁, p₂]; split_ifs <;>
          (simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc ⊢; linarith)
      let last : Fin n := ⟨n - 1, by omega⟩
      have hw₂_last_pos : 0 < w₂ last := by
        have hc := congrFun hw₂_comb last
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc
        have hrhs : 0 < p₁ * u₀ last + p₂ * v₀ last :=
          add_pos (mul_pos hp_bounds.1 hu_pos) (mul_pos hp_bounds.2.1 hv_pos)
        rw [← hc] at hrhs
        exact pos_of_mul_pos_right hrhs hΔ_pos.le
      have hw₂_ne : w₂ ≠ 0 := fun h0 ↦ by simp [h0] at hw₂_last_pos
      let g := alphabetGcd w₂
      have hg_pos : 0 < g := alphabetGcd_pos_of_ne hw₂_ne
      let w₀ := gcdReduce w₂
      have hw₀_gcd : alphabetGcd w₀ = 1 := alphabetGcd_gcdReduce hw₂_ne
      have hg_mul : (g : ℤ) • w₀ = w₂ := funext fun i ↦ gcd_mul_gcdReduce w₂ i
      have hw₀B : w₀ ∈ intKernelOfRows B := mem_intKernelOfRows_iff.mpr fun i ↦ by
        have hsum : (g : ℤ) * ∑ j, B i j * w₀ j = 0 := by
          rw [Finset.mul_sum]
          refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (hw₂B i)
          have hj := congrFun hg_mul j
          simp only [Pi.smul_apply, smul_eq_mul] at hj
          rw [← hj]; ring
        exact (mul_eq_zero.mp hsum).resolve_left (Int.natCast_pos.mpr hg_pos).ne'
      have hw₀_combR : (fun i ↦ (w₀ i : ℝ)) =
          ((p₁ : ℝ) / ((Δ : ℝ) * (g : ℝ))) • (fun i ↦ (u₀ i : ℝ)) +
          ((p₂ : ℝ) / ((Δ : ℝ) * (g : ℝ))) • (fun i ↦ (v₀ i : ℝ)) := by
        have hposR : ((Δ : ℝ) * (g : ℝ)) ≠ 0 :=
          mul_ne_zero (Int.cast_pos.mpr hΔ_pos).ne' (Nat.cast_pos.mpr hg_pos).ne'
        ext i; have hc := congrFun hw₂_comb i; rw [← hg_mul] at hc
        have hcR : (Δ : ℝ) * ((g : ℝ) * (w₀ i : ℝ)) =
            (p₁ : ℝ) * (u₀ i : ℝ) + (p₂ : ℝ) * (v₀ i : ℝ) := by exact_mod_cast hc
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hposR]; linarith
      have hw₀C : (fun i ↦ (w₀ i : ℝ)) ∈ orderedCone (realKernelOfRows B) := by
        rw [hw₀_combR]
        have hden : 0 < (Δ : ℝ) * (g : ℝ) :=
          mul_pos (Int.cast_pos.mpr hΔ_pos) (Nat.cast_pos.mpr hg_pos)
        exact orderedCone_add_mem
          (orderedCone_smul_mem (div_nonneg (by exact_mod_cast hp_bounds.1.le) hden.le) huC)
          (orderedCone_smul_mem (div_nonneg (by exact_mod_cast hp_bounds.2.1.le) hden.le) hvC)
      have hw₀_last_pos : 0 < w₀ last := by
        have hm1 := congrFun hg_mul last; simp only [Pi.smul_apply, smul_eq_mul] at hm1
        have hgZ : (0 : ℤ) < (g : ℤ) := Int.natCast_pos.mpr hg_pos
        rw [← hm1] at hw₂_last_pos
        exact pos_of_mul_pos_right hw₂_last_pos hgZ.le
      have hw₀_last_le : w₀ last ≤ H := by
        have hc := congrFun hw₂_comb last; rw [← hg_mul] at hc
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc
        have hH_nn : 0 ≤ H := le_trans hu_pos.le hu_le
        have h1 : p₁ * u₀ last + p₂ * v₀ last ≤ (p₁ + p₂) * H := by
          calc p₁ * u₀ last + p₂ * v₀ last
              ≤ p₁ * H + p₂ * H :=
                add_le_add (mul_le_mul_of_nonneg_left hu_le hp_bounds.1.le)
                  (mul_le_mul_of_nonneg_left hv_le hp_bounds.2.1.le)
            _ = (p₁ + p₂) * H := (add_mul p₁ p₂ H).symm
        have h2 : (p₁ + p₂) * H ≤ Δ * H :=
          mul_le_mul_of_nonneg_right hp_bounds.2.2.2 hH_nn
        have hgZ : (1 : ℤ) ≤ (g : ℤ) := Int.natCast_pos.mpr hg_pos
        have h3 : Δ * H ≤ (Δ * (g : ℤ)) * H :=
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hH_nn hgZ) hΔ_pos.le).trans_eq
            (mul_assoc Δ (g : ℤ) H).symm
        have hmul_le : (Δ * (g : ℤ)) * w₀ last ≤ (Δ * (g : ℤ)) * H := by
          rw [mul_assoc, hc]; exact h1.trans (h2.trans h3)
        exact le_of_mul_le_mul_left hmul_le (mul_pos hΔ_pos (Int.natCast_pos.mpr hg_pos))
      have hdet_w₀ : (g : ℤ) * detTwo c₁ c₂ u₀ w₀ = s * p₂ := by
        have hc1 := congrFun hw₂_comb c₁; have hc2 := congrFun hw₂_comb c₂
        rw [← hg_mul] at hc1 hc2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc1 hc2
        have hd_eq : d = s * Δ := by
          dsimp [Δ]; calc d = 1 * d := (one_mul d).symm
            _ = s * s * d := by rw [hs_sq]
            _ = s * (s * d) := by ring
        have hmul : Δ * ((g : ℤ) * detTwo c₁ c₂ u₀ w₀) = Δ * (s * p₂) := by
          dsimp [detTwo] at hd_eq ⊢
          calc Δ * ((g : ℤ) * (u₀ c₁ * w₀ c₂ - u₀ c₂ * w₀ c₁))
              = u₀ c₁ * (Δ * ((g : ℤ) * w₀ c₂)) - u₀ c₂ * (Δ * ((g : ℤ) * w₀ c₁)) := by ring
            _ = u₀ c₁ * (p₁ * u₀ c₂ + p₂ * v₀ c₂) - u₀ c₂ * (p₁ * u₀ c₁ + p₂ * v₀ c₁) := by
              rw [hc1, hc2]
            _ = p₂ * d := by dsimp [d, detTwo]; ring
            _ = Δ * (s * p₂) := by rw [hd_eq]; ring
        exact mul_left_cancel₀ hΔ_pos.ne' hmul
      have hdet_ne : detTwo c₁ c₂ u₀ w₀ ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hdet_w₀
        have hs0 : s ≠ 0 := fun hs ↦ by rw [hs, zero_mul] at hs_sq; norm_num at hs_sq
        exact absurd ((mul_eq_zero.mp hdet_w₀.symm).resolve_left hs0) hp_bounds.2.1.ne'
      have hnat_lt : (detTwo c₁ c₂ u₀ w₀).natAbs < m := by
        have habs : (g : ℤ) * |detTwo c₁ c₂ u₀ w₀| = p₂ := by
          have := congrArg abs hdet_w₀
          have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> simp
          rw [abs_mul, abs_mul, abs_of_pos (Int.natCast_pos.mpr hg_pos), hs_abs, one_mul,
            abs_of_pos hp_bounds.2.1] at this
          exact this
        have hg1 : (1 : ℤ) ≤ (g : ℤ) := Int.natCast_pos.mpr hg_pos
        have hle_p2 : |detTwo c₁ c₂ u₀ w₀| ≤ p₂ := by
          rw [← habs]; exact le_mul_of_one_le_left (abs_nonneg _) hg1
        have hm_eq : (m : ℤ) = Δ := by
          rw [← hΔ_nat, Int.natCast_natAbs, abs_of_pos hΔ_pos]
        exact Int.ofNat_lt.mp (by
          rw [Int.natCast_natAbs, hm_eq]; linarith [hp_bounds.2.2.1])
      exact ih (detTwo c₁ c₂ u₀ w₀).natAbs hnat_lt u₀ w₀ rfl hdet_ne huB hw₀B hugcd hw₀_gcd
        huC hw₀C hu_pos hu_le hw₀_last_pos hw₀_last_le

/-- **Two-dimensional cone lattice basis (`S-rem:lattice-proof`, lines 2348–2368)**: for `2 ≤ n`
and a basis `δ` of `n - 2` vanishing `q`-relations of `T` with mass product `H`, the saturated
rank-`2` lattice `intKernelOfRows (deleteZero ∘ δ)` admits a `ℤ`-basis `u, v` inside
`orderedCone (realKernel q T)` with `0 < height u, height v ≤ H`. -/
theorem lattice_cone_basis_of_basis {n q : ℕ} (hn : 2 ≤ n) {T : Fin (n + 1) → ℝ}
    (hT : StrictMono T) (hrank : shortRelRank q T = n - 2)
    {δ : Fin (n - 2) → (Fin (n + 1) → ℤ)} (hδ_mem : ∀ j, δ j ∈ zeroProfile q T)
    (hδ_li : LinearIndependent ℚ (fun j i ↦ (deleteZero (δ j) i : ℚ))) :
    let B : Fin (n - 2) → (Fin n → ℤ) := fun j ↦ deleteZero (δ j)
    let H : ℤ := ∏ j : Fin (n - 2), (balancedMass (δ j) : ℤ)
    ∃ u v : Fin n → ℤ,
      u ∈ intKernelOfRows B ∧ v ∈ intKernelOfRows B ∧
      (fun i ↦ (u i : ℝ)) ∈ orderedCone (realKernel q T) ∧
      (fun i ↦ (v i : ℝ)) ∈ orderedCone (realKernel q T) ∧
      LinearIndependent ℝ ![fun i ↦ (u i : ℝ), fun i ↦ (v i : ℝ)] ∧
      Submodule.span ℝ {fun i ↦ (u i : ℝ), fun i ↦ (v i : ℝ)} = realKernel q T ∧
      0 < u ⟨n - 1, by omega⟩ ∧ u ⟨n - 1, by omega⟩ ≤ H ∧
      0 < v ⟨n - 1, by omega⟩ ∧ v ⟨n - 1, by omega⟩ ≤ H ∧
      ∀ z ∈ intKernelOfRows B, ∃ a b : ℤ, z = a • u + b • v := by
  intro B H
  have hL_eq : realKernel q T = realKernelOfRows B := by
    let uQ : Fin (n - 2) → (Fin n → ℚ) := fun j i ↦ (B j i : ℚ)
    have hsp : Submodule.span ℚ (Set.range uQ) = shortRelSubspace q T :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ deleteZero_mem_shortRelSubspace (hδ_mem j))
        (by rw [finrank_span_eq_card hδ_li, Fintype.card_fin, ← shortRelRank_def, hrank])
    ext x; rw [mem_realKernel_iff, mem_realKernelOfRows_iff]
    refine ⟨fun hx j ↦ by exact_mod_cast hx (uQ j) (deleteZero_mem_shortRelSubspace (hδ_mem j)),
      fun hx w hw ↦ ?_⟩
    rw [← hsp] at hw; induction hw using Submodule.span_induction with
    | mem _ h => obtain ⟨j, rfl⟩ := h; exact_mod_cast hx j
    | zero => simp
    | add _ _ _ _ h1 h2 => simp [add_mul, Finset.sum_add_distrib, h1, h2]
    | smul _ _ _ h => simp [mul_assoc, ← Finset.mul_sum, h]
  have hdimW : Module.finrank ℝ (realKernelOfRows B) = 2 := by
    rw [← hL_eq, finrank_realKernel, kernelDim_def, hrank]; omega
  have hfaceW : IsOrderingFace (realKernelOfRows B) (realKernelOfRows B) :=
    hL_eq ▸ isOrderingFace_self_realKernel q hT
  obtain ⟨k₀, _, hface₁, hdim₁, hli₁⟩ :=
    exists_ordering_facet hfaceW (by omega) hδ_li rfl
  let W₁ := realKernelOfRows B ⊓ LinearMap.ker (rowDotReal (orderBoundaryRow k₀))
  have hdimW₁ : Module.finrank ℝ W₁ = 1 := by rw [hdim₁, hdimW]
  have hker₁ : W₁ = realKernelOfRows (Fin.cons (orderBoundaryRow k₀) B) :=
    (realKernelOfRows_cons _ B).symm
  have hC₁ : IsFaceChamber W₁ 1 (orderedCone W₁) :=
    isFaceChamber_orderedCone_of_finrank_eq_one hface₁.hasOrderedRelint hdimW₁
  obtain ⟨p₁, hp₁C, hp₁_ne⟩ := hC₁.exists_not_mem (W' := ⊥) fun hle ↦ by
    have := Submodule.finrank_mono hle; rw [finrank_bot] at this; omega
  obtain ⟨u₀, hu₀_gcd, hu₀_C₁, _, hu₀_pos, hu₀_le⟩ :=
    exists_primitive_chamber_extreme_ray_outside (by omega : 1 ≤ n) (le_refl 1) hli₁ hker₁ hC₁
      hp₁C hp₁_ne
  obtain ⟨C₂, hC₂, _⟩ := chamber_extension hfaceW k₀ hC₁
  obtain ⟨p₂, hp₂C, hp₂_out⟩ := hC₂.exists_not_mem (W' := W₁) fun hle ↦ by
    have := Submodule.finrank_mono hle; omega
  obtain ⟨v₀, hv₀_gcd, hv₀_C₂, hv₀_out, hv₀_pos, hv₀_le⟩ :=
    exists_primitive_chamber_extreme_ray_outside (by omega : 1 ≤ n) (le_refl 1) hδ_li rfl hC₂
      hp₂C hp₂_out
  have hprod_B : (∏ j : Fin (n - 2), (balancedMass (restoreZero (B j)) : ℤ)) = H :=
    Finset.prod_congr rfl fun j _ ↦ by dsimp [B]; rw [(hδ_mem j).1.restoreZero_deleteZero]
  have hprod_B₁ :
      (∏ j : Fin (n - 2 + 1),
        (balancedMass (restoreZero
          ((Fin.cons (orderBoundaryRow k₀) B : Fin (n - 2 + 1) → Fin n → ℤ) j)) : ℤ)) = H := by
    rw [Fin.prod_univ_succ]; simp [balancedMass_restoreZero_orderBoundaryRow, hprod_B]
  have hu₀_leH : u₀ ⟨n - 1, by omega⟩ ≤ H := hu₀_le.trans_eq (by
    change (∏ j : Fin (n - 2 + 1),
      (balancedMass (restoreZero
        ((Fin.cons (orderBoundaryRow k₀) B : Fin (n - 2 + 1) → Fin n → ℤ) j)) : ℤ)) *
        (1 : ℤ) ^ (Module.finrank ℝ W₁ - 1) = H
    rw [hdimW₁, show 1 - 1 = 0 from rfl, pow_zero, mul_one, hprod_B₁])
  have hv₀_leH : v₀ ⟨n - 1, by omega⟩ ≤ H := hv₀_le.trans_eq (by
    change (∏ j : Fin (n - 2), (balancedMass (restoreZero (B j)) : ℤ)) *
      (1 : ℤ) ^ (Module.finrank ℝ (realKernelOfRows B) - 1) = H
    rw [hdimW, show 2 - 1 = 1 from rfl, pow_one, mul_one, hprod_B])
  have hu₀_W₁ : (fun i ↦ (u₀ i : ℝ)) ∈ W₁ := (mem_orderedCone_iff.mp hu₀_C₁).1
  have hu₀_CW : (fun i ↦ (u₀ i : ℝ)) ∈ orderedCone (realKernelOfRows B) :=
    mem_orderedCone_iff.mpr ⟨hu₀_W₁.1, (mem_orderedCone_iff.mp hu₀_C₁).2⟩
  have hv₀_CW := hC₂.subset_orderedCone hv₀_C₂
  have hu₀_int : u₀ ∈ intKernelOfRows B := mem_intKernelOfRows_iff.mpr fun i ↦ by
    exact_mod_cast mem_realKernelOfRows_iff.mp hu₀_W₁.1 i
  have hv₀_int : v₀ ∈ intKernelOfRows B := mem_intKernelOfRows_iff.mpr fun i ↦ by
    exact_mod_cast mem_realKernelOfRows_iff.mp (mem_orderedCone_iff.mp hv₀_CW).1 i
  let c₁ : Fin n := ⟨n - 1, by omega⟩
  have hex_c₂ : ∃ c₂ : Fin n, detTwo c₁ c₂ u₀ v₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hv₀_out
    have hprop : (fun i ↦ (v₀ i : ℝ)) =
        ((v₀ c₁ : ℝ) / (u₀ c₁ : ℝ)) • (fun i ↦ (u₀ i : ℝ)) := by
      have hu_ne : (u₀ c₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hu₀_pos.ne'
      ext j; have hj : (u₀ c₁ : ℝ) * (v₀ j : ℝ) - (u₀ j : ℝ) * (v₀ c₁ : ℝ) = 0 := by
        exact_mod_cast hall j
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hu_ne]; linarith
    rw [hprop]; exact W₁.smul_mem _ hu₀_W₁
  obtain ⟨c₂, hdet₀⟩ := hex_c₂
  obtain ⟨u, v, huB, hvB, huC, hvC, hdet, hu_pos, hu_le, hv_pos, hv_le, hbasis⟩ :=
    lattice_subdiv_step hn hdimW (detTwo c₁ c₂ u₀ v₀).natAbs u₀ v₀ rfl hdet₀ hu₀_int hv₀_int
      (by rw [alphabetGcd_def]; exact hu₀_gcd) (by rw [alphabetGcd_def]; exact hv₀_gcd)
      hu₀_CW hv₀_CW hu₀_pos hu₀_leH hv₀_pos hv₀_leH
  obtain ⟨hliR, hspanR⟩ := span_two_of_detTwo_ne_zero hdimW
    (mem_orderedCone_iff.mp huC).1 (mem_orderedCone_iff.mp hvC).1 hdet
  rw [← hL_eq] at huC hvC hspanR
  exact ⟨u, v, huB, hvB, huC, hvC, hliR, hspanR, hu_pos, hu_le, hv_pos, hv_le, hbasis⟩

/-- **Alternative lattice proof of the corank-two upper bound (`S-rem:lattice-proof`)**: taking
`w = u + a • v` from the cone lattice basis with `q * H < height w ≤ (q + 1) * H` yields a
primitive order-preserving `q`-model of `T` directly without gcd reduction or flag chambers. -/
theorem lattice_corank_two_primitive_model_of_basis {n q : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q)
    {T : Fin (n + 1) → ℝ} (hT : StrictMono T) (hrank : shortRelRank q T = n - 2)
    {δ : Fin (n - 2) → (Fin (n + 1) → ℤ)} (hδ_mem : ∀ j, δ j ∈ zeroProfile q T)
    (hδ_li : LinearIndependent ℚ (fun j i ↦ (deleteZero (δ j) i : ℚ))) :
    ∃ S : Fin (n + 1) → ℤ,
      S 0 = 0 ∧ IsPrimitiveAlphabet S ∧ IsOrderModel q T S ∧
      alphabetDiam S ≤ (q + 1) * ∏ j : Fin (n - 2), balancedMass (δ j) := by
  let B : Fin (n - 2) → (Fin n → ℤ) := fun j ↦ deleteZero (δ j)
  let H : ℤ := ∏ j : Fin (n - 2), (balancedMass (δ j) : ℤ)
  obtain ⟨u, v, huB, hvB, huC, hvC, hliR, hspanR, hu_pos, hu_le, hv_pos, hv_le, hbasis⟩ :=
    lattice_cone_basis_of_basis hn hT hrank hδ_mem hδ_li
  let last : Fin n := ⟨n - 1, by omega⟩
  have hH_pos : 0 < H := lt_of_lt_of_le hu_pos hu_le
  let a : ℤ := ((q : ℤ) * H - u last) / v last + 1
  have ha_pos : 1 ≤ a := by
    have hnn : 0 ≤ (q : ℤ) * H - u last := by
      have : 2 * H ≤ (q : ℤ) * H := mul_le_mul_of_nonneg_right (by omega) hH_pos.le
      linarith
    dsimp [a]; linarith [Int.ediv_nonneg hnn hv_pos.le]
  let w : Fin n → ℤ := u + a • v
  have hw_last_eq : w last = u last + a * v last := rfl
  have hw_gt : (q : ℤ) * H < w last := by
    rw [hw_last_eq]
    have hlt := Int.lt_ediv_add_one_mul_self ((q : ℤ) * H - u last) hv_pos
    dsimp [a]; linarith
  have hw_le : w last ≤ ((q : ℤ) + 1) * H := by
    rw [hw_last_eq]
    have hmul := Int.ediv_mul_le ((q : ℤ) * H - u last) hv_pos.ne'
    dsimp [a]; linarith
  have hw_gcd : (Finset.univ.gcd fun i : Fin n ↦ (w i).natAbs) = 1 := by
    set g := Finset.univ.gcd fun i : Fin n ↦ (w i).natAbs
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_gt; nlinarith
    have hg_pos : 0 < g := by simpa [g, alphabetGcd_def] using alphabetGcd_pos_of_ne hw_ne
    let w₀ := gcdReduce w
    have hg_mul : (g : ℤ) • w₀ = w := funext fun i ↦ gcd_mul_gcdReduce w i
    have hwB : w ∈ intKernelOfRows B := (intKernelOfRows B).add_mem huB (zsmul_mem hvB a)
    have hw₀B : w₀ ∈ intKernelOfRows B := mem_intKernelOfRows_iff.mpr fun i ↦ by
      have hsum : (g : ℤ) * ∑ j, B i j * w₀ j = 0 := by
        rw [Finset.mul_sum]
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (hwB i)
        have hj := congrFun hg_mul j
        simp only [Pi.smul_apply, smul_eq_mul] at hj
        rw [← hj]; ring
      exact (mul_eq_zero.mp hsum).resolve_left (Int.natCast_pos.mpr hg_pos).ne'
    obtain ⟨c₁, c₂, hw₀_eq⟩ := hbasis w₀ hw₀B
    have hrel : ((1 - (g : ℤ) * c₁ : ℤ) : ℝ) • (fun i ↦ (u i : ℝ)) +
        ((a - (g : ℤ) * c₂ : ℤ) : ℝ) • (fun i ↦ (v i : ℝ)) = 0 := by
      ext i; have hi := congrFun hg_mul i; rw [hw₀_eq] at hi
      simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      have hiR : (g : ℝ) * ((c₁ : ℝ) * (u i : ℝ) + (c₂ : ℝ) * (v i : ℝ)) =
          (u i : ℝ) + (a : ℝ) * (v i : ℝ) := by exact_mod_cast hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; push_cast; linarith
    have hc1_zero : ((1 - (g : ℤ) * c₁ : ℤ) : ℝ) = 0 :=
      Fintype.linearIndependent_iff.mp hliR
        ![((1 - (g : ℤ) * c₁ : ℤ) : ℝ), ((a - (g : ℤ) * c₂ : ℤ) : ℝ)]
        (by simpa [Fin.sum_univ_two] using hrel) 0
    have hc1_int : (g : ℤ) * c₁ = 1 := by linarith [Int.cast_eq_zero.mp hc1_zero]
    have hdvd : g ∣ 1 := Int.ofNat_dvd_left.mp ⟨c₁, hc1_int.symm⟩
    exact Nat.dvd_one.mp hdvd
  have hw_ord : ∀ k : Fin n, 0 < ∑ i, (orderBoundaryRow k i : ℝ) * (w i : ℝ) := fun k ↦ by
    have hu_nn := (mem_orderedCone_iff.mp huC).2 k
    have hv_nn := (mem_orderedCone_iff.mp hvC).2 k
    have hsum_eq : ∑ i, (orderBoundaryRow k i : ℝ) * (w i : ℝ) =
        (∑ i, (orderBoundaryRow k i : ℝ) * (u i : ℝ)) +
        (a : ℝ) * (∑ i, (orderBoundaryRow k i : ℝ) * (v i : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [w]; push_cast; ring
    rw [hsum_eq]
    refine lt_of_le_of_ne (by nlinarith [show (1 : ℝ) ≤ a from by exact_mod_cast ha_pos])
      fun heq ↦ ?_
    have hu0 : rowDotReal (orderBoundaryRow k) (fun i ↦ (u i : ℝ)) = 0 := by
      rw [rowDotReal_apply]; nlinarith [show (1 : ℝ) ≤ a from by exact_mod_cast ha_pos]
    have hv0 : rowDotReal (orderBoundaryRow k) (fun i ↦ (v i : ℝ)) = 0 := by
      rw [rowDotReal_apply]; nlinarith [show (1 : ℝ) ≤ a from by exact_mod_cast ha_pos]
    have hker : realKernel q T ≤ LinearMap.ker (rowDotReal (orderBoundaryRow k)) := by
      rw [← hspanR, Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
    have htz := hker (translateZero_mem_realKernel q T)
    rw [LinearMap.mem_ker, rowDotReal_apply] at htz
    rcases n with _ | m₀
    · omega
    · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
      · rw [sum_orderBoundaryRow_zero_mul] at htz; linarith [translateZero_pos hT 0]
      · rw [sum_orderBoundaryRow_succ_mul] at htz
        linarith [translateZero_strictMono hT j.castSucc_lt_succ]
  let S : Fin (n + 1) → ℤ := Fin.cons 0 w
  have hS_sm : StrictMono S := by
    rcases n with _ | m₀
    · omega
    · refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ Fin.cases (by
        have h0 := hw_ord 0; rw [sum_orderBoundaryRow_zero_mul] at h0
        exact Int.cast_pos.mp h0) (fun j ↦ by
        have hj := hw_ord j.succ; rw [sum_orderBoundaryRow_succ_mul] at hj
        rw [Fin.castSucc_succ j]; simp only [S, Fin.cons_succ]
        exact (Int.cast_lt (R := ℝ)).mp (by linarith)) i
  have hS_prim : IsPrimitiveAlphabet S := by
    rw [isPrimitiveAlphabet_iff]
    refine ⟨rfl, Nat.dvd_one.mp ?_⟩
    suffices (Finset.univ.gcd fun i : Fin (n + 1) ↦ (S i).natAbs) ∣
        (Finset.univ.gcd fun i : Fin n ↦ (w i).natAbs) by rwa [hw_gcd] at this
    refine Finset.dvd_gcd fun i _ ↦ ?_
    simpa [S] using Finset.gcd_dvd (f := fun j : Fin (n + 1) ↦ (S j).natAbs)
      (Finset.mem_univ i.succ)
  have hS_mod : IsOrderModel q T S := by
    refine isOrderModel_iff_int.mpr ⟨hT, hS_sm, fun γ hbal hmass ↦ ?_⟩
    have hdotS : dotInt S γ = ∑ i : Fin n, deleteZero γ i * w i := by
      have h0 : γ 0 = -∑ i : Fin n, γ i.succ := by
        have hs : γ 0 + ∑ i : Fin n, γ i.succ = 0 := by
          rw [← Fin.sum_univ_succ]; exact (isBalanced_iff γ).mp hbal
        omega
      rw [dotInt_def, Fin.sum_univ_succ, h0]; simp [S, deleteZero_apply]
    have hwL : (fun i ↦ (w i : ℝ)) ∈ realKernel q T := by
      have huL := (mem_orderedCone_iff.mp huC).1; have hvL := (mem_orderedCone_iff.mp hvC).1
      simpa [w] using (realKernel q T).add_mem huL ((realKernel q T).smul_mem (a : ℝ) hvL)
    refine ⟨fun hdotT ↦ ?_, fun hdotI ↦ by_contra fun hdotT ↦ ?_⟩
    · have h0 : ∑ i : Fin n, (deleteZero γ i : ℝ) * (w i : ℝ) = 0 := by
        exact_mod_cast (mem_realKernel_iff.mp hwL) _
          (deleteZero_mem_shortRelSubspace ⟨hbal, hmass, hdotT⟩)
      rw [hdotS]; exact_mod_cast h0
    · have hL_eq : realKernel q T = realKernelOfRows B := by
        let uQ : Fin (n - 2) → (Fin n → ℚ) := fun j i ↦ (B j i : ℚ)
        have hsp : Submodule.span ℚ (Set.range uQ) = shortRelSubspace q T :=
          Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ deleteZero_mem_shortRelSubspace (hδ_mem j))
            (by rw [finrank_span_eq_card hδ_li, Fintype.card_fin, ← shortRelRank_def, hrank])
        ext x; rw [mem_realKernel_iff, mem_realKernelOfRows_iff]
        refine ⟨fun hx j ↦ by exact_mod_cast hx (uQ j) (deleteZero_mem_shortRelSubspace (hδ_mem j)),
          fun hx z hz ↦ ?_⟩
        rw [← hsp] at hz; induction hz using Submodule.span_induction with
        | mem _ h => obtain ⟨j, rfl⟩ := h; exact_mod_cast hx j
        | zero => simp
        | add _ _ _ _ h1 h2 => simp [add_mul, Finset.sum_add_distrib, h1, h2]
        | smul _ _ _ h => simp [mul_assoc, ← Finset.mul_sum, h]
      have hli' : LinearIndependent ℚ
          (fun i j ↦ ((Fin.cons (deleteZero γ) B : Fin (n - 2 + 1) → Fin n → ℤ) i j : ℚ)) :=
        linearIndependent_cons_of_exists_dot_ne_zero hδ_li
          ⟨translateZero T, hL_eq ▸ translateZero_mem_realKernel q T,
            by rw [← hbal.dotReal_eq_sum_translateZero T]; exact hdotT⟩
      obtain ⟨k₀, hk₀⟩ : ∃ k₀, n = k₀ + 2 := ⟨n - 2, by omega⟩
      subst hk₀
      have hlast_eq : Fin.last (k₀ + 1) = last := by ext; simp [last]
      have hwl_pos : 0 < w last := lt_trans (by positivity) hw_gt
      let M' : Matrix (Fin (k₀ + 1)) (Fin (k₀ + 2)) ℤ :=
        Matrix.of (Fin.cons (deleteZero γ) B)
      let c₀ : Fin (k₀ + 2) → ℤ := cofactorVec M'
      have hdim1 : Module.finrank ℝ (realKernelOfRows (Fin.cons (deleteZero γ) B)) = 1 := by
        have hfr := (finrank_realKernelOfRows hli').2; omega
      have hc₀_ker : (fun i ↦ (c₀ i : ℝ)) ∈ realKernelOfRows (Fin.cons (deleteZero γ) B) :=
        mem_realKernelOfRows_iff.mpr fun i ↦ by
          simpa [M', c₀] using congrArg (Int.cast (R := ℝ)) (row_dot_cofactorVec M' i)
      have hc₀_ne : (⟨fun i ↦ (c₀ i : ℝ), hc₀_ker⟩ :
          realKernelOfRows (Fin.cons (deleteZero γ) B)) ≠ 0 := fun h0 ↦
        cofactorVec_ne_zero (B := M') hli' (funext fun j ↦
          Int.cast_eq_zero.mp (congrFun (congrArg Subtype.val h0) j))
      have hw_ker' : (fun i ↦ (w i : ℝ)) ∈ realKernelOfRows (Fin.cons (deleteZero γ) B) := by
        rw [realKernelOfRows_cons]
        refine ⟨hL_eq ▸ hwL, ?_⟩
        change rowDotReal (deleteZero γ) (fun i ↦ (w i : ℝ)) = 0
        rw [rowDotReal_apply]; exact_mod_cast (hdotS ▸ hdotI)
      obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' _ hc₀_ne).mp hdim1 ⟨_, hw_ker'⟩
      have hc_eq : ∃ m : ℤ, c₀ = m • w := by
        have hprop : ∀ i : Fin (k₀ + 2), w last * c₀ i = c₀ last * w i :=
          fun i ↦ Int.cast_injective (α := ℝ) (by
            have hi : t * (c₀ i : ℝ) = (w i : ℝ) := congrFun (congrArg Subtype.val ht) i
            have hl : t * (c₀ last : ℝ) = (w last : ℝ) := congrFun (congrArg Subtype.val ht) last
            push_cast; rw [← hi, ← hl]; ring)
        have hdvd_last : w last ∣ c₀ last := by
          have hnat : (w last).natAbs ∣ (c₀ last).natAbs :=
            dvd_of_dvd_mul_finset_gcd_one (s := Finset.univ)
              (f := fun i : Fin (k₀ + 2) ↦ (w i).natAbs)
              (fun i _ ↦ ⟨(c₀ i).natAbs, by
                rw [← Int.natAbs_mul, ← Int.natAbs_mul, hprop i]⟩)
              hw_gcd
          exact Int.natAbs_dvd_natAbs.mp hnat
        obtain ⟨m, hm⟩ := hdvd_last
        refine ⟨m, funext fun i ↦ mul_left_cancel₀ hwl_pos.ne' ?_⟩
        rw [hprop i, hm]; simp [Pi.smul_apply, mul_assoc]
      obtain ⟨m, hm_eq⟩ := hc_eq
      have hm_ne : m ≠ 0 := fun hm0 ↦ by
        have hc0 : c₀ = 0 := by rw [hm_eq, hm0, zero_smul]
        exact hc₀_ne (Subtype.ext (funext fun i ↦ by simp [hc0]))
      have habs_le : |c₀ last| ≤ ∏ i : Fin (k₀ + 1), (balancedMass (restoreZero (M' i)) : ℤ) := by
        simpa [c₀, hlast_eq] using abs_cofactorVec_last_le M'
      have hprod_M' : (∏ i : Fin (k₀ + 1), (balancedMass (restoreZero (M' i)) : ℤ)) ≤
          (q : ℤ) * H := by
        rw [Fin.prod_univ_succ]
        have h0_mass : balancedMass (restoreZero (M' 0)) ≤ q := by
          change balancedMass (restoreZero (deleteZero γ)) ≤ q
          rwa [hbal.restoreZero_deleteZero]
        have htail : (∏ i : Fin k₀, (balancedMass (restoreZero (M' i.succ)) : ℤ)) = H :=
          Finset.prod_congr rfl fun j _ ↦ by
            change (balancedMass (restoreZero (deleteZero (δ j))) : ℤ) = _
            rw [(hδ_mem j).1.restoreZero_deleteZero]
        rw [htail]
        exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h0_mass) hH_pos.le
      have hc_abs : |c₀ last| = |m| * w last := by
        rw [hm_eq, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hwl_pos]
      have hm1 : 1 ≤ |m| := Int.one_le_abs hm_ne
      nlinarith [habs_le, hprod_M', hc_abs, hw_gt]
  have hdiam_eq : (alphabetDiam S : ℤ) = w last := by
    rw [intCast_alphabetDiam_succ hS_sm.monotone,
      show Fin.last n = last.succ from by ext; simp [last]; omega]
    simp [S]
  exact ⟨S, rfl, hS_prim, hS_mod, Int.ofNat_le.mp (by
    rw [hdiam_eq]; exact hw_le.trans_eq (by dsimp [H]; push_cast; rfl))⟩

end LatticeSubdivisionProof

section EmptyTetrahedronObstruction

/-- First generator `u = (1, 0, H)` of the 3D empty-tetrahedron cone
(`S-rem:empty-tetrahedron`). -/
def tetraRayU (H : ℤ) : Fin 3 → ℤ := ![1, 0, H]

/-- Second generator `v = (0, 1, H)` of the 3D empty-tetrahedron cone
(`S-rem:empty-tetrahedron`). -/
def tetraRayV (H : ℤ) : Fin 3 → ℤ := ![0, 1, H]

/-- Third generator `w = (1, 1, H)` of the 3D empty-tetrahedron cone
(`S-rem:empty-tetrahedron`). -/
def tetraRayW (H : ℤ) : Fin 3 → ℤ := ![1, 1, H]

/-- The real cone generated by `tetraRayU H`, `tetraRayV H`, and `tetraRayW H` in `ℝ^3`. -/
def tetraCone (H : ℤ) : Set (Fin 3 → ℝ) :=
  {p | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
    p = α • (fun i ↦ (tetraRayU H i : ℝ)) + β • (fun i ↦ (tetraRayV H i : ℝ)) +
      γ • (fun i ↦ (tetraRayW H i : ℝ))}

/-- Definitional unfolding of `tetraCone`. -/
theorem tetraCone_def (H : ℤ) :
    tetraCone H = {p | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
      p = α • (fun i ↦ (tetraRayU H i : ℝ)) + β • (fun i ↦ (tetraRayV H i : ℝ)) +
        γ • (fun i ↦ (tetraRayW H i : ℝ))} := by rfl

/-- **Three-dimensional empty-tetrahedron obstruction (`S-rem:empty-tetrahedron`,
lines 2380–2397)**: for every integer `H ≥ 2`, the only nonzero integer vectors in `tetraCone H`
of height `z 2 ≤ H` are `tetraRayU H`, `tetraRayV H`, and `tetraRayW H`, their `3 × 3` determinant
has absolute value `H > 1`, and no three integer vectors in `tetraCone H` of height at most `H`
form a unimodular basis (`|det| = 1`). -/
theorem empty_tetrahedron_obstruction {H : ℤ} (hH : 2 ≤ H) :
    (∀ z : Fin 3 → ℤ, z ≠ 0 → (fun i ↦ (z i : ℝ)) ∈ tetraCone H → z 2 ≤ H →
      z = tetraRayU H ∨ z = tetraRayV H ∨ z = tetraRayW H) ∧
    |(Matrix.of ![tetraRayU H, tetraRayV H, tetraRayW H]).det| = H ∧
    ¬ ∃ b : Fin 3 → (Fin 3 → ℤ),
      (∀ k, (fun i ↦ (b k i : ℝ)) ∈ tetraCone H ∧ b k 2 ≤ H) ∧
      |(Matrix.of b).det| = 1 := by
  have hchar : ∀ z : Fin 3 → ℤ, z ≠ 0 → (fun i ↦ (z i : ℝ)) ∈ tetraCone H → z 2 ≤ H →
      z = tetraRayU H ∨ z = tetraRayV H ∨ z = tetraRayW H := by
    intro z hzne ⟨α, β, γ, hα, hβ, hγ, hcomb⟩ hzH
    have hz0 := congrFun hcomb 0; have hz1 := congrFun hcomb 1; have hz2 := congrFun hcomb 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tetraRayU, tetraRayV, tetraRayW,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_one, Int.cast_zero,
      mul_one, mul_zero, add_zero, zero_add] at hz0 hz1 hz2
    have hHR : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have hx_nn : 0 ≤ z 0 := by exact_mod_cast (show (0 : ℝ) ≤ (z 0 : ℝ) by linarith)
    have hy_nn : 0 ≤ z 1 := by exact_mod_cast (show (0 : ℝ) ≤ (z 1 : ℝ) by linarith)
    have hx_le : (z 0 : ℝ) * (H : ℝ) ≤ (z 2 : ℝ) := by rw [hz0, hz2]; nlinarith
    have hy_le : (z 1 : ℝ) * (H : ℝ) ≤ (z 2 : ℝ) := by rw [hz1, hz2]; nlinarith
    have hxy_ge : (z 2 : ℝ) ≤ ((z 0 : ℝ) + (z 1 : ℝ)) * (H : ℝ) := by rw [hz0, hz1, hz2]; nlinarith
    have hz2_nn : 0 ≤ z 2 := by exact_mod_cast (show (0 : ℝ) ≤ (z 2 : ℝ) by nlinarith)
    have hz2_pos : 0 < z 2 := lt_of_le_of_ne hz2_nn fun h0 ↦ hzne (by
      have hz2_zero : (z 2 : ℝ) = 0 := by exact_mod_cast h0.symm
      have hx0 : z 0 ≤ 0 := by exact_mod_cast (show (z 0 : ℝ) ≤ 0 by nlinarith)
      have hy0 : z 1 ≤ 0 := by exact_mod_cast (show (z 1 : ℝ) ≤ 0 by nlinarith)
      ext i; fin_cases i <;> simp <;> omega)
    have hz2_eq : z 2 = H := by
      by_contra hne
      have hlt : z 2 < H := lt_of_le_of_ne hzH hne
      have hltR : (z 2 : ℝ) < (H : ℝ) := Int.cast_lt.mpr hlt
      have hx0 : z 0 < 1 := by exact_mod_cast (show (z 0 : ℝ) < 1 by nlinarith)
      have hy0 : z 1 < 1 := by exact_mod_cast (show (z 1 : ℝ) < 1 by nlinarith)
      have hx_eq0 : z 0 = 0 := by omega
      have hy_eq0 : z 1 = 0 := by omega
      rw [hx_eq0, hy_eq0, Int.cast_zero, add_zero, zero_mul] at hxy_ge
      linarith [show (0 : ℝ) < (z 2 : ℝ) from Int.cast_pos.mpr hz2_pos]
    have hz2R : (z 2 : ℝ) = (H : ℝ) := by exact_mod_cast hz2_eq
    have hx_le1 : z 0 ≤ 1 := by exact_mod_cast (show (z 0 : ℝ) ≤ 1 by nlinarith)
    have hy_le1 : z 1 ≤ 1 := by exact_mod_cast (show (z 1 : ℝ) ≤ 1 by nlinarith)
    have hxy_pos : 1 ≤ z 0 + z 1 := by
      exact_mod_cast (show (1 : ℝ) ≤ (z 0 : ℝ) + (z 1 : ℝ) by nlinarith)
    rcases (by omega : (z 0 = 1 ∧ z 1 = 0) ∨ (z 0 = 0 ∧ z 1 = 1) ∨ (z 0 = 1 ∧ z 1 = 1)) with
      ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · left; ext i; fin_cases i <;> simp [tetraRayU, hx, hy, hz2_eq]
    · right; left; ext i; fin_cases i <;> simp [tetraRayV, hx, hy, hz2_eq]
    · right; right; ext i; fin_cases i <;> simp [tetraRayW, hx, hy, hz2_eq]
  have hdet : |(Matrix.of ![tetraRayU H, tetraRayV H, tetraRayW H]).det| = H := by
    have hval : (Matrix.of ![tetraRayU H, tetraRayV H, tetraRayW H]).det = -H := by
      rw [Matrix.det_fin_three]; simp [tetraRayU, tetraRayV, tetraRayW]
    rw [hval, abs_neg, abs_of_pos (by omega)]
  refine ⟨hchar, hdet, ?_⟩
  rintro ⟨b, hb, hb_det⟩
  have hb_ne : ∀ k : Fin 3, b k ≠ 0 := fun k hk ↦ by
    have h0 : (Matrix.of b).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero k (fun j ↦ by simp [hk])
    rw [h0, abs_zero] at hb_det; omega
  have hdvd : H ∣ (Matrix.of b).det := by
    have hcol : ∀ k : Fin 3, b k 2 = H := fun k ↦ by
      rcases hchar (b k) (hb_ne k) (hb k).1 (hb k).2 with h | h | h <;> simp [h, tetraRayU,
        tetraRayV, tetraRayW]
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, hcol 0, hcol 1, hcol 2]
    exact ⟨b 0 0 * (b 1 1 - b 2 1) - b 0 1 * (b 1 0 - b 2 0) + (b 1 0 * b 2 1 - b 1 1 * b 2 0),
      by ring⟩
  have habs_dvd : H.natAbs ∣ (Matrix.of b).det.natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
  have hdet_nat : (Matrix.of b).det.natAbs = 1 := by
    have : ((Matrix.of b).det.natAbs : ℤ) = |(Matrix.of b).det| := Int.natCast_natAbs _
    omega
  rw [hdet_nat] at habs_dvd
  have := Nat.dvd_one.mp habs_dvd; omega

end EmptyTetrahedronObstruction

end Papers.arxiv_2609_08915
