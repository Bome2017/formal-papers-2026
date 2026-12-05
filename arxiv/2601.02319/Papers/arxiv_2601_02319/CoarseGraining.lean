module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumyabrata Saha, Sandeep Jangid, Thibaut
   Arnoulx de Pirey, Juliane U. Klamser, Tridib Sadhu, "A bottom-up approach to fluctuating
   hydrodynamics: Coarse-graining of stochastic lattice gases and the Dean-Kawasaki equation",
   arXiv:2601.02319 (v1), https://arxiv.org/abs/2601.02319. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coarse-Graining Foundations for Fluctuating Hydrodynamics

This module formalizes the foundational mathematical identities underlying the bottom-up
path-integral derivation of fluctuating hydrodynamics in Section 1 and Appendix A of
Saha, Jangid, Arnoulx de Pirey, Klamser, and Sadhu (`arXiv:2601.02319v1`).

## Main Results

- **Discrete summation by parts on `ℤ`** (`sum_Icc_mul_sub_prev`, `sum_Icc_diff_mul_gradient`,
  `finsum_mul_sub_prev`, `finsum_diff_mul_gradient`): exact first- and second-order
  summation-by-parts identities on finite intervals `Finset.Icc a b` and for finitely-supported
  lattice fields.
- **Periodic discrete calculus on `ZMod ℓ`** (`discreteDeriv`, `discreteLaplacian`,
  `periodic_sum_by_parts`, `periodic_double_sum_by_parts_kernel`): periodic discrete gradient and
  Laplacian identities with mesoscopic coarse-graining kernels.
- **Trinomial jump MGF/CGF and gradient expansion** (`trinomialJumpMGF`,
  `hasDerivAt_log_trinomialJumpMGF`, `secondOrderGradientExpansion_bound`): cumulant-generating
  derivative at `dt = 0` and third-order remainder bound for the small-gradient expansion.
- **Hydrodynamic MSRJD action and thermodynamic relations** (`hydroHamiltonianDensity`,
  `hydroActionDensity`, `fdr_modelB_equivalence`, `diffusivity_pressure_compressibility`):
  equivalence of diffusive fluctuating hydrodynamics with stochastic Model B via the
  fluctuation-dissipation relation `2 D(ρ) = σ(ρ) f''(ρ)` and relations to pressure and
  isothermal compressibility.

## Source correspondence (`manuscript.tex`, `arXiv:2601.02319v1`)

- Section 1 (`sec:intro`): `eq:fhd_general`, `eq:model_b`, `eq:trans_prob_general`,
  `eq:hydro_path_int`, `eq:hydro_hamiltonian`, and thermodynamic pressure/compressibility FDR.
- Section 2.1 (`sec:ssdep`): discrete summation by parts (`sum_Icc_mul_sub_prev`,
  `sum_Icc_diff_mul_gradient`, `finsum_mul_sub_prev`, `finsum_diff_mul_gradient`), trinomial
  jump MGF/CGF (`trinomialJumpMGF`, `hasDerivAt_log_trinomialJumpMGF`), and gradient expansion
  remainder bound (`secondOrderGradientExpansion_bound`).
- Appendix A (`sec:explicit`): periodic discrete calculus and mesoscopic kernel double summation
  by parts (`discreteDeriv`, `discreteLaplacian`, `coarseGrainedField`, `periodic_sum_by_parts`,
  `periodic_double_sum_by_parts_kernel`, `periodic_double_sum_by_parts_kernel_shift`).

## Axioms

All results are proved unconditionally using only the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2601_02319

private lemma int_le_induction {P : ℤ → Prop} {a : ℤ} (hbase : P a)
    (hsucc : ∀ b : ℤ, a ≤ b → P b → P (b + 1)) {b : ℤ} (hab : a ≤ b) : P b := by
  obtain ⟨k, rfl⟩ := Int.exists_add_of_le hab
  induction k with
  | zero => simpa using hbase
  | succ k ih =>
    have hk : a ≤ a + (k : ℤ) := by omega
    have h1 : a + ((k + 1 : ℕ) : ℤ) = (a + (k : ℤ)) + 1 := by push_cast; ring
    rw [h1]
    exact hsucc (a + (k : ℤ)) hk (ih hk)

private lemma int_sum_Icc_succ_top {a b : ℤ} (hab : a ≤ b + 1) (f : ℤ → ℝ) :
    ∑ i ∈ Finset.Icc a (b + 1), f i = ∑ i ∈ Finset.Icc a b, f i + f (b + 1) := by
  have hsplit : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hmem : b + 1 ∉ Finset.Icc a b := by
    simp only [Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert hmem, add_comm]

/-! ### 1. Discrete Summation by Parts on `ℤ` -/

/-- First-order discrete summation by parts on `Finset.Icc a b` (`a ≤ b`):
`∑_{i=a}^b \hat{n}_i (Y_{i-1} - Y_i) = ∑_{i=a}^{b-1} (\hat{n}_{i+1} - \hat{n}_i) Y_i +`
`\hat{n}_a Y_{a-1} - \hat{n}_b Y_b`. -/
theorem sum_Icc_mul_sub_prev {a b : ℤ} (hab : a ≤ b) (nHat Y : ℤ → ℝ) :
    ∑ i ∈ Finset.Icc a b, nHat i * (Y (i - 1) - Y i) =
      ∑ i ∈ Finset.Icc a (b - 1), (nHat (i + 1) - nHat i) * Y i +
        nHat a * Y (a - 1) - nHat b * Y b := by
  refine int_le_induction (P := fun b =>
    ∑ i ∈ Finset.Icc a b, nHat i * (Y (i - 1) - Y i) =
      ∑ i ∈ Finset.Icc a (b - 1), (nHat (i + 1) - nHat i) * Y i +
        nHat a * Y (a - 1) - nHat b * Y b) ?_ ?_ hab
  · have hempty : Finset.Icc a (a - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty]
    simp
    ring
  · intro b hab ih
    have hsub : b + 1 - 1 = b := by ring
    have hIcc : Finset.Icc a b = Finset.Icc a ((b - 1) + 1) := by congr 1; ring
    rw [int_sum_Icc_succ_top (by omega : a ≤ b + 1), ih, hsub, hIcc,
      int_sum_Icc_succ_top (by omega : a ≤ b - 1 + 1)]
    ring

/-- Second-order discrete summation by parts on `Finset.Icc a b` (`a ≤ b`) for a gradient current
`r_i^+ - r_i^- = h_i - h_{i+1}`:
`∑_{i=a}^b (\hat{n}_{i+1} - \hat{n}_i)(h_i - h_{i+1}) =`
`∑_{i=a+1}^b (\hat{n}_{i+1} - 2\hat{n}_i + \hat{n}_{i-1}) h_i +`
`(\hat{n}_{a+1} - \hat{n}_a) h_a - (\hat{n}_{b+1} - \hat{n}_b) h_{b+1}`. -/
theorem sum_Icc_diff_mul_gradient {a b : ℤ} (hab : a ≤ b) (nHat h : ℤ → ℝ) :
    ∑ i ∈ Finset.Icc a b, (nHat (i + 1) - nHat i) * (h i - h (i + 1)) =
      ∑ i ∈ Finset.Icc (a + 1) b, (nHat (i + 1) - 2 * nHat i + nHat (i - 1)) * h i +
        (nHat (a + 1) - nHat a) * h a - (nHat (b + 1) - nHat b) * h (b + 1) := by
  refine int_le_induction (P := fun b =>
    ∑ i ∈ Finset.Icc a b, (nHat (i + 1) - nHat i) * (h i - h (i + 1)) =
      ∑ i ∈ Finset.Icc (a + 1) b, (nHat (i + 1) - 2 * nHat i + nHat (i - 1)) * h i +
        (nHat (a + 1) - nHat a) * h a - (nHat (b + 1) - nHat b) * h (b + 1)) ?_ ?_ hab
  · have hempty : Finset.Icc (a + 1) a = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty]
    simp
    ring
  · intro b hab ih
    rw [int_sum_Icc_succ_top (by omega : a ≤ b + 1), ih,
      int_sum_Icc_succ_top (by omega : a + 1 ≤ b + 1)]
    ring

/-- Existence of an interval `Finset.Icc (a + 1) (b - 1)` containing a finite subset of `ℤ`. -/
private lemma exists_Icc_enclosing {S : Set ℤ} (hS : S.Finite) :
    ∃ a b : ℤ, a ≤ b ∧ ∀ i ∈ S, i ∈ Finset.Icc (a + 1) (b - 1) := by
  classical
  let F := insert (0 : ℤ) hS.toFinset
  have hne : F.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
  refine ⟨F.min' hne - 1, F.max' hne + 1, ?_, ?_⟩
  · have hmin : F.min' hne ≤ 0 := Finset.min'_le F 0 (Finset.mem_insert_self 0 _)
    have hmax : 0 ≤ F.max' hne := Finset.le_max' F 0 (Finset.mem_insert_self 0 _)
    omega
  · intro i hi
    have hiF : i ∈ F := Finset.mem_insert_of_mem (hS.mem_toFinset.mpr hi)
    have hle1 : F.min' hne ≤ i := Finset.min'_le F i hiF
    have hle2 : i ≤ F.max' hne := Finset.le_max' F i hiF
    rw [Finset.mem_Icc]
    omega

/-- Infinite-lattice summation by parts when the response field `nHat` has finite support:
boundary terms vanish and
`∑ᶠ i, nHat i * (Y (i - 1) - Y i) = ∑ᶠ i, (nHat (i + 1) - nHat i) * Y i`. -/
theorem finsum_mul_sub_prev {nHat : ℤ → ℝ} (hSupp : (Function.support nHat).Finite) (Y : ℤ → ℝ) :
    ∑ᶠ i : ℤ, nHat i * (Y (i - 1) - Y i) =
      ∑ᶠ i : ℤ, (nHat (i + 1) - nHat i) * Y i := by
  obtain ⟨a, b, hab, henc⟩ := exists_Icc_enclosing hSupp
  have hL_supp : Function.support (fun i => nHat i * (Y (i - 1) - Y i)) ⊆ Finset.Icc a b := by
    intro i hi
    have hni : nHat i ≠ 0 := left_ne_zero_of_mul hi
    have := Finset.mem_Icc.mp (henc i hni)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hR_supp :
      Function.support (fun i => (nHat (i + 1) - nHat i) * Y i) ⊆ Finset.Icc a (b - 1) := by
    intro i hi
    have hdiff : nHat (i + 1) - nHat i ≠ 0 := left_ne_zero_of_mul hi
    by_cases h1 : nHat (i + 1) ≠ 0
    · have := Finset.mem_Icc.mp (henc (i + 1) h1)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · push Not at h1
      have h0 : nHat i ≠ 0 := by intro h0; apply hdiff; simp [h1, h0]
      have := Finset.mem_Icc.mp (henc i h0)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have ha : nHat a = 0 := by
    by_contra hna
    have := Finset.mem_Icc.mp (henc a hna)
    omega
  have hb : nHat b = 0 := by
    by_contra hnb
    have := Finset.mem_Icc.mp (henc b hnb)
    omega
  rw [finsum_eq_sum_of_support_subset _ hL_supp, finsum_eq_sum_of_support_subset _ hR_supp,
    sum_Icc_mul_sub_prev hab, ha, hb]
  ring

/-- Infinite-lattice second-order summation by parts when `h` has finite support:
`∑ᶠ i, (nHat (i + 1) - nHat i) * (h i - h (i + 1)) =`
`∑ᶠ i, (nHat (i + 1) - 2 * nHat i + nHat (i - 1)) * h i`. -/
theorem finsum_diff_mul_gradient (nHat : ℤ → ℝ) {h : ℤ → ℝ}
    (hSupp : (Function.support h).Finite) :
    ∑ᶠ i : ℤ, (nHat (i + 1) - nHat i) * (h i - h (i + 1)) =
      ∑ᶠ i : ℤ, (nHat (i + 1) - 2 * nHat i + nHat (i - 1)) * h i := by
  obtain ⟨a, b, hab, henc⟩ := exists_Icc_enclosing hSupp
  have hL_supp :
      Function.support (fun i => (nHat (i + 1) - nHat i) * (h i - h (i + 1))) ⊆
        Finset.Icc a b := by
    intro i hi
    have hdiff : h i - h (i + 1) ≠ 0 := right_ne_zero_of_mul hi
    by_cases h1 : h (i + 1) ≠ 0
    · have := Finset.mem_Icc.mp (henc (i + 1) h1)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · push Not at h1
      have h0 : h i ≠ 0 := by intro h0; apply hdiff; simp [h1, h0]
      have := Finset.mem_Icc.mp (henc i h0)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hR_supp :
      Function.support (fun i => (nHat (i + 1) - 2 * nHat i + nHat (i - 1)) * h i) ⊆
        Finset.Icc (a + 1) b := by
    intro i hi
    have hhi : h i ≠ 0 := right_ne_zero_of_mul hi
    have := Finset.mem_Icc.mp (henc i hhi)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have ha : h a = 0 := by
    by_contra hha
    have := Finset.mem_Icc.mp (henc a hha)
    omega
  have hb1 : h (b + 1) = 0 := by
    by_contra hhb
    have := Finset.mem_Icc.mp (henc (b + 1) hhb)
    omega
  rw [finsum_eq_sum_of_support_subset _ hL_supp, finsum_eq_sum_of_support_subset _ hR_supp,
    sum_Icc_diff_mul_gradient hab, ha, hb1]
  ring

/-! ### 2. Periodic Discrete Calculus and Kernel Double Summation by Parts on `ZMod ℓ` -/

/-- Forward discrete spatial derivative on the periodic lattice `ZMod ℓ` with spacing `dx = 1/ℓ`:
`∂_x f(x) = ℓ (f(x + 1) - f(x))`. -/
@[expose] def discreteDeriv (ℓ : ℕ) (f : ZMod ℓ → ℝ) (x : ZMod ℓ) : ℝ :=
  (ℓ : ℝ) * (f (x + 1) - f x)

/-- Definition lemma for `discreteDeriv`. -/
theorem discreteDeriv_def (ℓ : ℕ) (f : ZMod ℓ → ℝ) :
    discreteDeriv ℓ f = fun x => (ℓ : ℝ) * (f (x + 1) - f x) := rfl

/-- Evaluation lemma for `discreteDeriv`. -/
@[simp] theorem discreteDeriv_apply (ℓ : ℕ) (f : ZMod ℓ → ℝ) (x : ZMod ℓ) :
    discreteDeriv ℓ f x = (ℓ : ℝ) * (f (x + 1) - f x) := rfl

/-- Discrete spatial Laplacian on the periodic lattice `ZMod ℓ`:
`∂_x^2 f(x) = ℓ (∂_x f(x + 1) - ∂_x f(x))`. -/
@[expose] def discreteLaplacian (ℓ : ℕ) (f : ZMod ℓ → ℝ) (x : ZMod ℓ) : ℝ :=
  (ℓ : ℝ) * (discreteDeriv ℓ f (x + 1) - discreteDeriv ℓ f x)

/-- Definition lemma for `discreteLaplacian`. -/
theorem discreteLaplacian_def (ℓ : ℕ) (f : ZMod ℓ → ℝ) :
    discreteLaplacian ℓ f = fun x => (ℓ : ℝ) * (discreteDeriv ℓ f (x + 1) - discreteDeriv ℓ f x) :=
  rfl

/-- Evaluation lemma for `discreteLaplacian`. -/
@[simp] theorem discreteLaplacian_apply (ℓ : ℕ) (f : ZMod ℓ → ℝ) (x : ZMod ℓ) :
    discreteLaplacian ℓ f x = (ℓ : ℝ) * (discreteDeriv ℓ f (x + 1) - discreteDeriv ℓ f x) := rfl

/-- Centered second-difference identity for `discreteLaplacian` at `x - 1`. -/
theorem discreteLaplacian_sub_one_eq (ℓ : ℕ) (f : ZMod ℓ → ℝ) (x : ZMod ℓ) :
    discreteLaplacian ℓ f (x - 1) = (ℓ : ℝ) ^ 2 * (f (x + 1) - 2 * f x + f (x - 1)) := by
  simp only [discreteLaplacian_apply, discreteDeriv_apply, sub_add_cancel]
  ring

/-- Mesoscopic coarse-grained field on `ZMod ℓ` with kernel `K : ℤ → ℝ` supported on `S : Finset ℤ`:
`ρ(x) = ∑_{k ∈ S} K(k) n_{x + k}`. -/
@[expose] def coarseGrainedField {ℓ : ℕ} (S : Finset ℤ) (K : ℤ → ℝ)
    (n : ZMod ℓ → ℝ) (x : ZMod ℓ) : ℝ :=
  ∑ k ∈ S, K k * n (x + (k : ZMod ℓ))

/-- Definition lemma for `coarseGrainedField`. -/
theorem coarseGrainedField_def {ℓ : ℕ} (S : Finset ℤ) (K : ℤ → ℝ) (n : ZMod ℓ → ℝ) :
    coarseGrainedField S K n = fun x => ∑ k ∈ S, K k * n (x + (k : ZMod ℓ)) := rfl

/-- Evaluation lemma for `coarseGrainedField`. -/
@[simp] theorem coarseGrainedField_apply {ℓ : ℕ} (S : Finset ℤ) (K : ℤ → ℝ)
    (n : ZMod ℓ → ℝ) (x : ZMod ℓ) :
    coarseGrainedField S K n x = ∑ k ∈ S, K k * n (x + (k : ZMod ℓ)) := rfl

/-- Normalized kernels (`∑_{k ∈ S} K(k) = 1`) preserve uniform profiles `n ≡ ρ`. -/
theorem coarseGrainedField_const {ℓ : ℕ} (S : Finset ℤ) (K : ℤ → ℝ)
    (hK : ∑ k ∈ S, K k = 1) (ρ : ℝ) (x : ZMod ℓ) :
    coarseGrainedField S K (fun _ => ρ) x = ρ := by
  simp [coarseGrainedField_apply, ← Finset.sum_mul, hK]

/-- Periodic summation by parts on `ZMod ℓ` without boundary terms:
`∑_{x ∈ ZMod ℓ} f(x) (g(x - 1) - g(x)) = ∑_{x ∈ ZMod ℓ} (f(x + 1) - f(x)) g(x)`. -/
theorem periodic_sum_by_parts {ℓ : ℕ} [NeZero ℓ] (f g : ZMod ℓ → ℝ) :
    ∑ x : ZMod ℓ, f x * (g (x - 1) - g x) =
      ∑ x : ZMod ℓ, (f (x + 1) - f x) * g x := by
  have hshift : ∑ x : ZMod ℓ, f x * g (x - 1) = ∑ x : ZMod ℓ, f (x + 1) * g x := by
    refine Fintype.sum_equiv (Equiv.subRight (1 : ZMod ℓ)) _ _ (fun x => ?_)
    simp [sub_add_cancel]
  calc
    ∑ x : ZMod ℓ, f x * (g (x - 1) - g x)
      = ∑ x ∈ Finset.univ, (f x * g (x - 1) - f x * g x) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          ring
    _ = ∑ x : ZMod ℓ, f x * g (x - 1) - ∑ x : ZMod ℓ, f x * g x := by
          rw [Finset.sum_sub_distrib]
    _ = ∑ x : ZMod ℓ, f (x + 1) * g x - ∑ x : ZMod ℓ, f x * g x := by rw [hshift]
    _ = ∑ x ∈ Finset.univ, (f (x + 1) * g x - f x * g x) := by
          rw [Finset.sum_sub_distrib]
    _ = ∑ x : ZMod ℓ, (f (x + 1) - f x) * g x := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          ring

/-- Periodic summation by parts on `ZMod ℓ` for forward differences:
`-∑_{x ∈ ZMod ℓ} f(x) (g(x + 1) - g(x)) = ∑_{x ∈ ZMod ℓ} (f(x) - f(x - 1)) g(x)`. -/
theorem periodic_sum_by_parts_forward {ℓ : ℕ} [NeZero ℓ] (f g : ZMod ℓ → ℝ) :
    -∑ x : ZMod ℓ, f x * (g (x + 1) - g x) =
      ∑ x : ZMod ℓ, (f x - f (x - 1)) * g x := by
  have hshift : ∑ x : ZMod ℓ, f x * g (x + 1) = ∑ x : ZMod ℓ, f (x - 1) * g x := by
    refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod ℓ)) _ _ (fun x => ?_)
    simp [add_sub_cancel_right]
  calc
    -∑ x : ZMod ℓ, f x * (g (x + 1) - g x)
      = ∑ x ∈ Finset.univ, (f x * g x - f x * g (x + 1)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          ring
    _ = ∑ x : ZMod ℓ, f x * g x - ∑ x : ZMod ℓ, f x * g (x + 1) := by
          rw [Finset.sum_sub_distrib]
    _ = ∑ x : ZMod ℓ, f x * g x - ∑ x : ZMod ℓ, f (x - 1) * g x := by rw [hshift]
    _ = ∑ x ∈ Finset.univ, (f x * g x - f (x - 1) * g x) := by
          rw [Finset.sum_sub_distrib]
    _ = ∑ x : ZMod ℓ, (f x - f (x - 1)) * g x := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          ring

/-- Exact periodic double summation by parts with mesoscopic kernel `K` on `ZMod ℓ` (`ℓ ≥ 1`):
`-∑_x ∂_x \hat{ρ}(x) ∑_{k ∈ S} K(k) (h(x + k + 1) - h(x + k)) =`
`ℓ⁻¹ ∑_x ∂_x^2 \hat{ρ}(x - 1) ∑_{k ∈ S} K(k) h(x + k)`. -/
theorem periodic_double_sum_by_parts_kernel {ℓ : ℕ} [NeZero ℓ]
    (rhoHat h : ZMod ℓ → ℝ) (S : Finset ℤ) (K : ℤ → ℝ) :
    -∑ x : ZMod ℓ, discreteDeriv ℓ rhoHat x *
        ∑ k ∈ S, K k * (h (x + (k : ZMod ℓ) + 1) - h (x + (k : ZMod ℓ))) =
      ((ℓ : ℝ)⁻¹) * ∑ x : ZMod ℓ, discreteLaplacian ℓ rhoHat (x - 1) *
        ∑ k ∈ S, K k * h (x + (k : ZMod ℓ)) := by
  have hℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  have hinner : ∀ k ∈ S,
      -∑ x : ZMod ℓ, discreteDeriv ℓ rhoHat x *
          (h (x + (k : ZMod ℓ) + 1) - h (x + (k : ZMod ℓ))) =
        ∑ x : ZMod ℓ, (discreteDeriv ℓ rhoHat x - discreteDeriv ℓ rhoHat (x - 1)) *
          h (x + (k : ZMod ℓ)) := by
    intro k _
    have hadd : ∀ x : ZMod ℓ, x + (k : ZMod ℓ) + 1 = (x + 1) + (k : ZMod ℓ) := by
      intro x; ring
    simp_rw [hadd]
    exact periodic_sum_by_parts_forward (discreteDeriv ℓ rhoHat) (fun x => h (x + (k : ZMod ℓ)))
  calc
    -∑ x : ZMod ℓ, discreteDeriv ℓ rhoHat x *
        ∑ k ∈ S, K k * (h (x + (k : ZMod ℓ) + 1) - h (x + (k : ZMod ℓ)))
      = ∑ k ∈ S, K k * (-∑ x : ZMod ℓ, discreteDeriv ℓ rhoHat x *
          (h (x + (k : ZMod ℓ) + 1) - h (x + (k : ZMod ℓ)))) := by
          simp_rw [mul_neg, Finset.mul_sum]
          rw [Finset.sum_comm (s := Finset.univ) (t := S), ← Finset.sum_neg_distrib]
          refine Finset.sum_congr (M := ℝ) rfl fun k _ => ?_
          congr 1
          refine Finset.sum_congr (M := ℝ) rfl fun x _ => ?_
          ring
    _ = ∑ k ∈ S, ∑ x ∈ Finset.univ, K k *
          ((discreteDeriv ℓ rhoHat x - discreteDeriv ℓ rhoHat (x - 1)) * h (x + (k : ZMod ℓ))) := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          rw [hinner k hk, Finset.mul_sum]
    _ = ∑ x ∈ Finset.univ, ∑ k ∈ S, K k *
          ((discreteDeriv ℓ rhoHat x - discreteDeriv ℓ rhoHat (x - 1)) * h (x + (k : ZMod ℓ))) :=
          Finset.sum_comm (s := S) (t := Finset.univ)
    _ = ((ℓ : ℝ)⁻¹) * ∑ x : ZMod ℓ, discreteLaplacian ℓ rhoHat (x - 1) *
          ∑ k ∈ S, K k * h (x + (k : ZMod ℓ)) := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          refine Finset.sum_congr rfl (fun k _ => ?_)
          simp only [discreteLaplacian_apply, sub_add_cancel]
          field_simp [hℓ]

/-- Shifted-index form of `periodic_double_sum_by_parts_kernel` with `∂_x^2 \hat{ρ}(x)` paired
against `h(x + k + 1)`. -/
theorem periodic_double_sum_by_parts_kernel_shift {ℓ : ℕ} [NeZero ℓ]
    (rhoHat h : ZMod ℓ → ℝ) (S : Finset ℤ) (K : ℤ → ℝ) :
    -∑ x : ZMod ℓ, discreteDeriv ℓ rhoHat x *
        ∑ k ∈ S, K k * (h (x + (k : ZMod ℓ) + 1) - h (x + (k : ZMod ℓ))) =
      ((ℓ : ℝ)⁻¹) * ∑ x : ZMod ℓ, discreteLaplacian ℓ rhoHat x *
        ∑ k ∈ S, K k * h (x + (k : ZMod ℓ) + 1) := by
  rw [periodic_double_sum_by_parts_kernel]
  congr 1
  refine Fintype.sum_equiv (Equiv.subRight (1 : ZMod ℓ)) _ _ (fun x => ?_)
  simp only [Equiv.subRight_apply]
  congr 1
  refine Finset.sum_congr (M := ℝ) rfl fun k _ => ?_
  have hidx : x + (k : ZMod ℓ) = x - 1 + (k : ZMod ℓ) + 1 := by ring
  rw [hidx]

/-! ### 3. Trinomial Jump MGF/CGF and Second-Order Gradient Expansion -/

/-- Moment-generating function `⟨exp(α Y)⟩` of a trinomial bond jump variable `Y ∈ {+1, -1, 0}`
with jump probabilities `rPlus * dt`, `rMinus * dt`, and `1 - (rPlus + rMinus) * dt`:
`M(dt) = 1 + dt * ((e^α - 1) r^+ + (e^{-α} - 1) r^-)`. -/
@[expose] def trinomialJumpMGF (rPlus rMinus dt α : ℝ) : ℝ :=
  1 + dt * ((Real.exp α - 1) * rPlus + (Real.exp (-α) - 1) * rMinus)

/-- Definition lemma for `trinomialJumpMGF`. -/
theorem trinomialJumpMGF_def (rPlus rMinus : ℝ) :
    trinomialJumpMGF rPlus rMinus = fun dt α =>
      1 + dt * ((Real.exp α - 1) * rPlus + (Real.exp (-α) - 1) * rMinus) := rfl

/-- Evaluation lemma for `trinomialJumpMGF`. -/
@[simp] theorem trinomialJumpMGF_apply (rPlus rMinus dt α : ℝ) :
    trinomialJumpMGF rPlus rMinus dt α =
      1 + dt * ((Real.exp α - 1) * rPlus + (Real.exp (-α) - 1) * rMinus) := rfl

/-- At `dt = 0`, the trinomial jump MGF equals `1`. -/
theorem trinomialJumpMGF_zero_dt (rPlus rMinus α : ℝ) :
    trinomialJumpMGF rPlus rMinus 0 α = 1 := by simp

/-- At `α = 0`, the trinomial jump MGF equals `1`. -/
theorem trinomialJumpMGF_zero_alpha (rPlus rMinus dt : ℝ) :
    trinomialJumpMGF rPlus rMinus dt 0 = 1 := by simp

/-- The trinomial jump probabilities sum to `1`, with mean `(r^+ - r^-) dt` and second moment
`(r^+ + r^-) dt`. -/
theorem trinomialJump_moments (rPlus rMinus dt : ℝ) :
    (rPlus * dt + rMinus * dt + (1 - rPlus * dt - rMinus * dt) = 1) ∧
    ((1 : ℝ) * (rPlus * dt) + (-1 : ℝ) * (rMinus * dt) +
      0 * (1 - rPlus * dt - rMinus * dt) = (rPlus - rMinus) * dt) ∧
    ((1 : ℝ) ^ 2 * (rPlus * dt) + (-1 : ℝ) ^ 2 * (rMinus * dt) +
      0 ^ 2 * (1 - rPlus * dt - rMinus * dt) = (rPlus + rMinus) * dt) := by
  refine ⟨by ring, by ring, by ring⟩

/-- First-order `dt`-derivative of the cumulant-generating function `log ⟨exp(α Y)⟩` at `dt = 0`:
`d/dt|_{dt=0} log M(dt) = (e^α - 1) r^+ + (e^{-α} - 1) r^-`. -/
theorem hasDerivAt_log_trinomialJumpMGF (rPlus rMinus α : ℝ) :
    HasDerivAt (fun dt => Real.log (trinomialJumpMGF rPlus rMinus dt α))
      ((Real.exp α - 1) * rPlus + (Real.exp (-α) - 1) * rMinus) 0 := by
  let c : ℝ := (Real.exp α - 1) * rPlus + (Real.exp (-α) - 1) * rMinus
  have hm : HasDerivAt (fun dt => trinomialJumpMGF rPlus rMinus dt α) (1 * c) 0 := by
    simpa [trinomialJumpMGF_apply, c] using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add 1
  have hm0 : trinomialJumpMGF rPlus rMinus 0 α ≠ 0 := by simp
  simpa [c] using hm.log hm0

/-- Third-order Taylor remainder bound for `exp x - (1 + x + x^2 / 2)` when `|x| ≤ 1`. -/
private lemma abs_exp_sub_quadratic_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 := by
  have hb := Real.exp_bound hx (n := 3) (by decide)
  have hsum :
      ∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hb
  have hcoeff :
      |x| ^ 3 * (((3 : ℕ).succ : ℝ) / ((Nat.factorial 3 : ℝ) * 3)) ≤ |x| ^ 3 := by
    have hnonneg : 0 ≤ |x| ^ 3 := pow_nonneg (abs_nonneg x) 3
    have hnum : (((3 : ℕ).succ : ℝ) / ((Nat.factorial 3 : ℝ) * 3)) ≤ 1 := by
      norm_num [Nat.factorial]
    nlinarith
  exact hb.trans hcoeff

/-- Quantitative second-order gradient expansion bound for the microscopic Hamiltonian generator:
for `|α| ≤ 1`,
`|(e^α - 1) r^+ + (e^{-α} - 1) r^- - (α (r^+ - r^-) + (α^2 / 2)(r^+ + r^-))| ≤`
`(|r^+| + |r^-|) |α|^3`. -/
theorem secondOrderGradientExpansion_bound {α : ℝ} (hα : |α| ≤ 1) (rPlus rMinus : ℝ) :
    |(Real.exp α - 1) * rPlus + (Real.exp (-α) - 1) * rMinus -
        (α * (rPlus - rMinus) + (α ^ 2 / 2) * (rPlus + rMinus))| ≤
      (|rPlus| + |rMinus|) * |α| ^ 3 := by
  have h1 : |Real.exp α - (1 + α + α ^ 2 / 2)| ≤ |α| ^ 3 := abs_exp_sub_quadratic_le hα
  have hneg : |-α| ≤ 1 := by simpa [abs_neg] using hα
  have h2 : |Real.exp (-α) - (1 + (-α) + (-α) ^ 2 / 2)| ≤ |α| ^ 3 := by
    simpa [abs_neg] using abs_exp_sub_quadratic_le hneg
  have hid :
      (Real.exp α - 1) * rPlus + (Real.exp (-α) - 1) * rMinus -
        (α * (rPlus - rMinus) + (α ^ 2 / 2) * (rPlus + rMinus)) =
      (Real.exp α - (1 + α + α ^ 2 / 2)) * rPlus +
        (Real.exp (-α) - (1 + (-α) + (-α) ^ 2 / 2)) * rMinus := by ring
  rw [hid]
  calc
    |(Real.exp α - (1 + α + α ^ 2 / 2)) * rPlus +
        (Real.exp (-α) - (1 + (-α) + (-α) ^ 2 / 2)) * rMinus|
      ≤ |(Real.exp α - (1 + α + α ^ 2 / 2)) * rPlus| +
          |(Real.exp (-α) - (1 + (-α) + (-α) ^ 2 / 2)) * rMinus| := abs_add_le _ _
    _ = |Real.exp α - (1 + α + α ^ 2 / 2)| * |rPlus| +
          |Real.exp (-α) - (1 + (-α) + (-α) ^ 2 / 2)| * |rMinus| := by
          rw [abs_mul, abs_mul]
    _ ≤ |α| ^ 3 * |rPlus| + |α| ^ 3 * |rMinus| :=
          add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg rPlus))
            (mul_le_mul_of_nonneg_right h2 (abs_nonneg rMinus))
    _ = (|rPlus| + |rMinus|) * |α| ^ 3 := by ring

/-! ### 4. Hydrodynamic MSRJD Action, Model B, and Thermodynamic Relations -/

/-- Effective hydrodynamic MSRJD Hamiltonian density:
`ℋ(ρ, ∂_x ρ, ∂_x \hat{ρ}) = ∂_x \hat{ρ} ((σ(ρ)/2) ∂_x \hat{ρ} - D(ρ) ∂_x ρ)`. -/
@[expose] def hydroHamiltonianDensity (D σ : ℝ → ℝ) (ρ dρ dρHat : ℝ) : ℝ :=
  dρHat * ((σ ρ / 2) * dρHat - D ρ * dρ)

/-- Definition lemma for `hydroHamiltonianDensity`. -/
theorem hydroHamiltonianDensity_def (D σ : ℝ → ℝ) :
    hydroHamiltonianDensity D σ = fun ρ dρ dρHat =>
      dρHat * ((σ ρ / 2) * dρHat - D ρ * dρ) := rfl

/-- Evaluation lemma for `hydroHamiltonianDensity`. -/
@[simp] theorem hydroHamiltonianDensity_apply (D σ : ℝ → ℝ) (ρ dρ dρHat : ℝ) :
    hydroHamiltonianDensity D σ ρ dρ dρHat =
      dρHat * ((σ ρ / 2) * dρHat - D ρ * dρ) := rfl

/-- Hydrodynamic MSRJD action density:
`ℒ = \hat{ρ} ∂_t ρ - ∂_x \hat{ρ} ((σ(ρ)/2) ∂_x \hat{ρ} - D(ρ) ∂_x ρ)`. -/
@[expose] def hydroActionDensity (D σ : ℝ → ℝ) (ρ ρHat dtρ dxρ dxρHat : ℝ) : ℝ :=
  ρHat * dtρ - hydroHamiltonianDensity D σ ρ dxρ dxρHat

/-- Definition lemma for `hydroActionDensity`. -/
theorem hydroActionDensity_def (D σ : ℝ → ℝ) :
    hydroActionDensity D σ = fun ρ ρHat dtρ dxρ dxρHat =>
      ρHat * dtρ - hydroHamiltonianDensity D σ ρ dxρ dxρHat := rfl

/-- Evaluation lemma for `hydroActionDensity`. -/
@[simp] theorem hydroActionDensity_apply (D σ : ℝ → ℝ) (ρ ρHat dtρ dxρ dxρHat : ℝ) :
    hydroActionDensity D σ ρ ρHat dtρ dxρ dxρHat =
      ρHat * dtρ - hydroHamiltonianDensity D σ ρ dxρ dxρHat := rfl

/-- Expanded form of `hydroActionDensity`:
`ℒ = \hat{ρ} ∂_t ρ + ∂_x \hat{ρ} (D(ρ) ∂_x ρ) - (∂_x \hat{ρ})^2 (σ(ρ)/2)`. -/
theorem hydroActionDensity_eq_expanded (D σ : ℝ → ℝ) (ρ ρHat dtρ dxρ dxρHat : ℝ) :
    hydroActionDensity D σ ρ ρHat dtρ dxρ dxρHat =
      ρHat * dtρ + dxρHat * (D ρ * dxρ) - dxρHat ^ 2 * (σ ρ / 2) := by
  simp only [hydroActionDensity_apply, hydroHamiltonianDensity_apply]
  ring

/-- Equivalence of the diffusive hydrodynamic flux and stochastic Model B flux under the
fluctuation-dissipation relation `2 D(ρ) = σ(ρ) f''(ρ)`: for `ρ = ρ_x x` with `f'`
differentiable with derivative `f'' ρ` at `ρ` and `ρ_x` differentiable with derivative `dρ` at
`x`, `(σ(ρ_x x) / 2) ∂_x (f'(ρ_x x)) = D(ρ_x x) dρ`. -/
theorem fdr_modelB_equivalence {D σ f' f'' ρ_x : ℝ → ℝ} {x ρ dρ : ℝ}
    (hρ : ρ_x x = ρ) (hfdr : 2 * D ρ = σ ρ * f'' ρ)
    (hf' : HasDerivAt f' (f'' ρ) ρ) (hρ_x : HasDerivAt ρ_x dρ x) :
    HasDerivAt (fun y => f' (ρ_x y)) (f'' ρ * dρ) x ∧
      (σ (ρ_x x) / 2) * deriv (fun y => f' (ρ_x y)) x = D (ρ_x x) * dρ := by
  have hcomp : HasDerivAt (fun y => f' (ρ_x y)) (f'' ρ * dρ) x :=
    HasDerivAt.comp x (hρ ▸ hf') hρ_x
  refine ⟨hcomp, ?_⟩
  rw [hcomp.deriv, hρ]
  calc
    (σ ρ / 2) * (f'' ρ * dρ) = ((σ ρ * f'' ρ) / 2) * dρ := by ring
    _ = ((2 * D ρ) / 2) * dρ := by rw [hfdr]
    _ = D ρ * dρ := by ring

/-- Outer spatial divergence equivalence between diffusive fluctuating hydrodynamics and
stochastic Model B: when `2 D(ρ_x y) = σ(ρ_x y) f''(ρ_x y)`, `f'` has derivative `f''(ρ_x y)` at
`ρ_x y`, and `ρ_x` is differentiable everywhere,
`∂_x ((σ(ρ_x) / 2) ∂_x (f'(ρ_x))) = ∂_x (D(ρ_x) ∂_x ρ_x)` at every point `x`. -/
theorem fdr_modelB_pde_eq {D σ f' f'' ρ_x : ℝ → ℝ}
    (hfdr : ∀ y : ℝ, 2 * D (ρ_x y) = σ (ρ_x y) * f'' (ρ_x y))
    (hf' : ∀ y : ℝ, HasDerivAt f' (f'' (ρ_x y)) (ρ_x y))
    (hρ_x : Differentiable ℝ ρ_x) (x : ℝ) :
    deriv (fun y => (σ (ρ_x y) / 2) * deriv (fun z => f' (ρ_x z)) y) x =
      deriv (fun y => D (ρ_x y) * deriv ρ_x y) x := by
  have hfun : (fun y => (σ (ρ_x y) / 2) * deriv (fun z => f' (ρ_x z)) y) =
      fun y => D (ρ_x y) * deriv ρ_x y := by
    ext y
    exact (fdr_modelB_equivalence rfl (hfdr y) (hf' y) (hρ_x y).hasDerivAt).2
  rw [hfun]

/-- Thermodynamic pressure and isothermal compressibility identities for diffusivity:
for `ρ ≠ 0`, `κ ≠ 0`, from `2 D(ρ) = σ(ρ) f''(ρ)`, `f''(ρ) = β ρ⁻¹ P'(ρ)`, and
`f''(ρ) = β ρ⁻² κ⁻¹`, we obtain `2 ρ D(ρ) = β σ(ρ) P'(ρ)`, `2 ρ^2 κ D(ρ) = β σ(ρ)`,
`2 D(ρ) = β ρ⁻¹ σ(ρ) P'(ρ)`, `2 D(ρ) = β ρ⁻² σ(ρ) κ⁻¹`, and the corresponding rewrite of
`hydroHamiltonianDensity`. -/
theorem diffusivity_pressure_compressibility {D σ f'' P' : ℝ → ℝ} {ρ β κ : ℝ}
    (hρ : ρ ≠ 0) (hκ : κ ≠ 0)
    (hfdr : 2 * D ρ = σ ρ * f'' ρ)
    (hP : f'' ρ = β * ρ⁻¹ * P' ρ)
    (hκ_eq : f'' ρ = β * (ρ ^ 2)⁻¹ * κ⁻¹) (dxρ dxρHat : ℝ) :
    2 * ρ * D ρ = β * σ ρ * P' ρ ∧
      2 * ρ ^ 2 * κ * D ρ = β * σ ρ ∧
      2 * D ρ = β * ρ⁻¹ * σ ρ * P' ρ ∧
      2 * D ρ = β * (ρ ^ 2)⁻¹ * σ ρ * κ⁻¹ ∧
      hydroHamiltonianDensity D σ ρ dxρ dxρHat =
        dxρHat * (σ ρ / 2 * dxρHat - (β * ρ⁻¹ * σ ρ * P' ρ / 2) * dxρ) := by
  have h1 : 2 * ρ * D ρ = β * σ ρ * P' ρ := by
    have hmul : 2 * D ρ = β * ρ⁻¹ * σ ρ * P' ρ := by rw [hfdr, hP]; ring
    calc
      2 * ρ * D ρ = ρ * (2 * D ρ) := by ring
      _ = ρ * (β * ρ⁻¹ * σ ρ * P' ρ) := by rw [hmul]
      _ = β * σ ρ * P' ρ := by field_simp [hρ]
  have h2 : 2 * ρ ^ 2 * κ * D ρ = β * σ ρ := by
    have hmul : 2 * D ρ = β * (ρ ^ 2)⁻¹ * σ ρ * κ⁻¹ := by rw [hfdr, hκ_eq]; ring
    calc
      2 * ρ ^ 2 * κ * D ρ = ρ ^ 2 * κ * (2 * D ρ) := by ring
      _ = ρ ^ 2 * κ * (β * (ρ ^ 2)⁻¹ * σ ρ * κ⁻¹) := by rw [hmul]
      _ = β * σ ρ := by field_simp [hρ, hκ]
  have h3 : 2 * D ρ = β * ρ⁻¹ * σ ρ * P' ρ := by rw [hfdr, hP]; ring
  have h4 : 2 * D ρ = β * (ρ ^ 2)⁻¹ * σ ρ * κ⁻¹ := by rw [hfdr, hκ_eq]; ring
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [hydroHamiltonianDensity_apply]
  have hD : D ρ = β * ρ⁻¹ * σ ρ * P' ρ / 2 := by linarith
  rw [hD]

end Papers.arxiv_2601_02319
