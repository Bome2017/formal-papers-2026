module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, "Support profiles of
   full-capacity Pareto spectra of order three", arXiv:2607.23320 (arXiv:2607.23320v1),
   https://arxiv.org/abs/2607.23320. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2607_23320.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Adjugate Sign Certificate and Regular Realization of `(1, 5, 3)` (`arXiv:2607.23320v1`, §6.1)

Formalizes Lemma 6.1, Proposition 6.2,
and Table 1 of Samir Adly (`arXiv:2607.23320v1`) under
standard Lean axioms:

- `regularlyProducesPareto_of_adjugate_sign`: explicit sign-scaled adjugate column certificate for
  regular supportwise Pareto production.
- Reusable monic polynomial sign-change root-isolation and order-`3` principal-submatrix
  characteristic polynomial and adjugate helpers shared with `Realizations.Profile243`.
- `matrixA153`: explicit integer `3 × 3` matrix with `9` distinct regular Pareto eigenvalues, full
  agreement `matrixA153.regularParetoSpectrum = matrixA153.paretoSpectrum`, detailed assigned
  profile `(1, 0, 0; 1, 2, 2; 3)`, pairwise disjoint complex principal spectra across all `7`
  nonempty supports, spectral separability, and intrinsic profile `(1, 0, 0; 1, 2, 2; 3)`.

## Main declarations

- `Papers.arxiv_2607_23320.regularlyProducesPareto_of_adjugate_sign`
- `Papers.arxiv_2607_23320.exists_roots_Ioo_and_eq_prod_of_sign_changes`
- `Papers.arxiv_2607_23320.mem_complex_spectrum_submatrix_iff`
- `Papers.arxiv_2607_23320.isSpectrallySeparable_of_no_common_complex_root`
- `Papers.arxiv_2607_23320.roots_submatrix_pair_of_sign_changes`
- `Papers.arxiv_2607_23320.roots_charpoly_fin_three_of_sign_changes`
- `Papers.arxiv_2607_23320.matrixA153`, `Papers.arxiv_2607_23320.matrixA153_def`
- `Papers.arxiv_2607_23320.exists_regularlyProducesPareto_family_matrixA153`
- `Papers.arxiv_2607_23320.regularParetoSpectrum_eq_paretoSpectrum_matrixA153`
- `Papers.arxiv_2607_23320.ncard_regularParetoSpectrum_matrixA153`
- `Papers.arxiv_2607_23320.ncard_paretoSpectrum_matrixA153`
- `Papers.arxiv_2607_23320.exists_assignedSupportMap_matrixA153`
- `Papers.arxiv_2607_23320.no_common_complex_root_charpoly_matrixA153`
- `Papers.arxiv_2607_23320.disjoint_complex_spectrum_submatrix_matrixA153`
- `Papers.arxiv_2607_23320.isSpectrallySeparable_matrixA153`
- `Papers.arxiv_2607_23320.intrinsicDetailedProfile_matrixA153`

## Source correspondence

-  (`support_profiles_ArXiv.tex:1067-1092`):
  `regularlyProducesPareto_of_adjugate_sign`.
-  (`support_profiles_ArXiv.tex:1096-1178`): `matrixA153`,
  `exists_regularlyProducesPareto_family_matrixA153`,
  `regularParetoSpectrum_eq_paretoSpectrum_matrixA153`,
  `ncard_regularParetoSpectrum_matrixA153`, `ncard_paretoSpectrum_matrixA153`,
  `exists_assignedSupportMap_matrixA153`.
-  (`support_profiles_ArXiv.tex:1180-1265`):
  `no_common_complex_root_charpoly_matrixA153`, `disjoint_complex_spectrum_submatrix_matrixA153`,
  `isSpectrallySeparable_matrixA153`, `intrinsicDetailedProfile_matrixA153`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23320

open Matrix Polynomial

/-! ### 1. Adjugate sign certificate, root isolation, and order-3 principal submatrix toolkit -/

/-- Explicit adjugate-column sign certificate for regular supportwise Pareto production (Lemma 6.1,
): if `J` is nonempty, `μ` is a simple real root of
`(A_J).charpoly`, and `σ ∈ {-1, 1}` scales column `k` of `adjugate (μ • 1 - A_J)` to have strictly
positive entries on `J` and strictly positive outside slacks on `Jᶜ`, then `J` regularly produces
`μ` for `A`. -/
theorem regularlyProducesPareto_of_adjugate_sign {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {J : Finset (Fin n)} (hJ : J.Nonempty) (μ : ℝ)
    (hmult : Polynomial.rootMultiplicity μ
      (A.submatrix (Subtype.val : J → Fin n) Subtype.val).charpoly = 1)
    (k : J) {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ))
    (hv : ∀ i : J, 0 < σ * (((μ • (1 : Matrix J J ℝ) -
      A.submatrix (Subtype.val : J → Fin n) Subtype.val).adjugate) *ᵥ Pi.single k 1) i)
    (hslack : ∀ i : (Jᶜ : Finset (Fin n)), 0 < σ *
      ((A.submatrix (Subtype.val : ↥(Jᶜ : Finset (Fin n)) → Fin n) Subtype.val) *ᵥ
        (((μ • (1 : Matrix J J ℝ) -
          A.submatrix (Subtype.val : J → Fin n) Subtype.val).adjugate) *ᵥ Pi.single k 1)) i) :
    A.RegularlyProducesPareto J μ := by
  rcases hσ with rfl | hσ1
  · exact A.regularlyProducesPareto_of_adjugate hJ hmult k (-1) hv hslack
  · rw [Set.mem_singleton_iff] at hσ1
    subst hσ1
    exact A.regularlyProducesPareto_of_adjugate hJ hmult k 1 hv hslack

private lemma exists_root_Ioo_of_eval_mul_neg {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hsign : p.eval a * p.eval b < 0) :
    ∃ r ∈ Set.Ioo a b, p.IsRoot r := by
  have hpa_ne : p.eval a ≠ 0 := fun h ↦ by simp [h] at hsign
  have hpb_ne : p.eval b ≠ 0 := fun h ↦ by simp [h] at hsign
  rcases mul_neg_iff.mp hsign with ⟨ha_pos, hb_neg⟩ | ⟨ha_neg, hb_pos⟩
  · obtain ⟨r, hr_mem, hr0⟩ :=
      intermediate_value_Icc' hab.le p.continuousOn ⟨hb_neg.le, ha_pos.le⟩
    refine ⟨r, ⟨lt_of_le_of_ne hr_mem.1 ?_, lt_of_le_of_ne hr_mem.2 ?_⟩, hr0⟩
    · rintro rfl; exact hpa_ne hr0
    · rintro rfl; exact hpb_ne hr0
  · obtain ⟨r, hr_mem, hr0⟩ :=
      intermediate_value_Icc hab.le p.continuousOn ⟨ha_neg.le, hb_pos.le⟩
    refine ⟨r, ⟨lt_of_le_of_ne hr_mem.1 ?_, lt_of_le_of_ne hr_mem.2 ?_⟩, hr0⟩
    · rintro rfl; exact hpa_ne hr0
    · rintro rfl; exact hpb_ne hr0

/-- Sign-change root isolation and linear factorization for monic real polynomials: if a monic
polynomial `p : ℝ[X]` of degree `d` changes sign across `d` ordered open intervals `(a_i, b_i)`
with `b_i ≤ a_j` for `i < j`, then `p` has a strictly increasing family of simple real roots
`r_i ∈ (a_i, b_i)` and factors as `∏ i, (X - C (r_i))`. -/
theorem exists_roots_Ioo_and_eq_prod_of_sign_changes {d : ℕ} {p : ℝ[X]} (hp : p.Monic)
    (hdeg : p.natDegree = d) (a b : Fin d → ℝ) (hab : ∀ i, a i < b i)
    (hord : ∀ {i j : Fin d}, i < j → b i ≤ a j)
    (hsign : ∀ i, p.eval (a i) * p.eval (b i) < 0) :
    ∃ r : Fin d → ℝ, StrictMono r ∧ (∀ i, r i ∈ Set.Ioo (a i) (b i)) ∧
      (∀ i, p.IsRoot (r i)) ∧ (∀ i, Polynomial.rootMultiplicity (r i) p = 1) ∧
      p = ∏ i : Fin d, (X - C (r i)) := by
  have hex : ∀ i : Fin d, ∃ r ∈ Set.Ioo (a i) (b i), p.IsRoot r :=
    fun i ↦ exists_root_Ioo_of_eval_mul_neg (hab i) (hsign i)
  choose r hr_mem hr_root using hex
  have hmono : StrictMono r := fun i j hij ↦
    ((hr_mem i).2.trans_le (hord hij)).trans (hr_mem j).1
  have hinj : Function.Injective r := hmono.injective
  let q : ℝ[X] := ∏ i : Fin d, (X - C (r i))
  have hq_monic : q.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (r i)
  have hq_deg : q.natDegree = d := by
    dsimp only [q]
    rw [natDegree_prod_of_monic (h := fun i _ ↦ monic_X_sub_C (r i))]
    simp
  have hdvd : q ∣ p := by
    refine Fintype.prod_dvd_of_coprime (fun i j hij ↦ ?_) fun i ↦ dvd_iff_isRoot.mpr (hr_root i)
    exact isCoprime_X_sub_C_of_isUnit_sub ((sub_ne_zero.mpr (hinj.ne hij)).isUnit)
  obtain ⟨c, hpc⟩ := hdvd
  have hc_ne : c ≠ 0 := fun hc0 ↦ hp.ne_zero (by simp [hpc, hc0])
  have hc_deg : c.natDegree = 0 := by
    have hmul_deg := natDegree_mul hq_monic.ne_zero hc_ne
    rw [← hpc, hdeg, hq_deg] at hmul_deg
    omega
  have hc_eq : c = 1 := by
    rw [eq_C_of_natDegree_eq_zero hc_deg]
    have hlc : (q * c).leadingCoeff = p.leadingCoeff := by rw [hpc]
    rw [leadingCoeff_mul, hq_monic.leadingCoeff, hp.leadingCoeff, one_mul,
      ← coeff_natDegree, hc_deg] at hlc
    rw [hlc, C_1]
  have hp_eq : p = q := by rw [hpc, hc_eq, mul_one]
  refine ⟨r, hmono, hr_mem, hr_root, fun i ↦ ?_, hp_eq⟩
  rw [hp_eq]
  let g : ℝ[X] := ∏ j ∈ Finset.univ.erase i, (X - C (r j))
  have hsplit : q = (X - C (r i)) * g :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ X - C (r j)) (Finset.mem_univ i)).symm
  have hg_monic : g.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (r j)
  have hg_nroot : ¬ g.IsRoot (r i) := by
    rw [IsRoot.def, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact hinj.ne (Finset.ne_of_mem_erase hj).symm
  rw [hsplit, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero (r i)) hg_monic.ne_zero),
    rootMultiplicity_X_sub_C_self, rootMultiplicity_eq_zero hg_nroot]

/-- Membership in the complex spectrum of a principal submatrix `(A_J).map (algebraMap ℝ ℂ)` is
equivalent to vanishing of `(A_J).charpoly` at `z : ℂ`. -/
theorem mem_complex_spectrum_submatrix_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (J : Finset (Fin n)) (z : ℂ) :
    z ∈ spectrum ℂ
      ((A.submatrix (Subtype.val : J → Fin n) (Subtype.val : J → Fin n)).map
        (algebraMap ℝ ℂ)) ↔
      Polynomial.aeval z (A.submatrix (Subtype.val : J → Fin n) Subtype.val).charpoly = 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, IsRoot.def, eval_map,
    ← aeval_def]

/-- If no two distinct nonempty principal submatrices of `A` share a complex characteristic root,
then every Pareto eigenvalue of `A` has a unique producing support (`IsSpectrallySeparable A`). -/
theorem isSpectrallySeparable_of_no_common_complex_root {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hdisj : ∀ {J K : Finset (Fin n)}, J.Nonempty → K.Nonempty → J ≠ K → ∀ z : ℂ,
      ¬ (Polynomial.aeval z
          (A.submatrix (Subtype.val : J → Fin n) Subtype.val).charpoly = 0 ∧
        Polynomial.aeval z
          (A.submatrix (Subtype.val : K → Fin n) Subtype.val).charpoly = 0)) :
    IsSpectrallySeparable A := by
  rw [isSpectrallySeparable_def]
  intro μ hμ
  obtain ⟨J, hJ⟩ := A.isParetoEigenvalue_iff_exists_producesPareto.mp
    (A.mem_paretoSpectrum_iff.mp hμ)
  refine ⟨J, hJ, fun K hK ↦ ?_⟩
  by_contra hKJ
  have hroot_complex : ∀ {S : Finset (Fin n)}, A.ProducesPareto S μ →
      Polynomial.aeval (algebraMap ℝ ℂ μ)
        (A.submatrix (Subtype.val : S → Fin n) Subtype.val).charpoly = 0 := fun hS ↦ by
    rw [aeval_algebraMap_apply_eq_algebraMap_eval,
      (isRoot_charpoly_of_producesPareto hS).eq_zero, map_zero]
  exact hdisj hK.nonempty hJ.nonempty hKJ (algebraMap ℝ ℂ μ) ⟨hroot_complex hK, hroot_complex hJ⟩

/-- Exhaustive enumeration of all `8` subsets of `Fin 3`. -/
theorem finset_fin_three_cases (J : Finset (Fin 3)) :
    J = ∅ ∨ J = {0} ∨ J = {1} ∨ J = {2} ∨
      J = {0, 1} ∨ J = {0, 2} ∨ J = {1, 2} ∨ J = Finset.univ := by
  revert J; decide

/-- Characteristic polynomial `X - C (A i i)` of a singleton principal submatrix `A_{i}`. -/
theorem charpoly_submatrix_singleton {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (A.submatrix (Subtype.val : ↥({i} : Finset (Fin n)) → Fin n) Subtype.val).charpoly =
      X - C (A i i) := by
  let i₀ : ↥({i} : Finset (Fin n)) := ⟨i, Finset.mem_singleton_self i⟩
  have hdiag : A.submatrix (Subtype.val : ↥({i} : Finset (Fin n)) → Fin n) Subtype.val =
      Matrix.diagonal fun _ ↦ A i i := by
    ext j k
    rcases Subsingleton.elim j i₀ with rfl
    rcases Subsingleton.elim k i₀ with rfl
    simp [i₀]
  rw [hdiag, charpoly_diagonal]
  simp [Finset.univ_unique, Unique.default_eq i₀]

private def pairEquiv {a b : Fin 3} (hab : a ≠ b) : Fin 2 ≃ ↥({a, b} : Finset (Fin 3)) where
  toFun i := if i = 0 then ⟨a, by simp⟩ else ⟨b, by simp⟩
  invFun x := if x.1 = a then 0 else 1
  left_inv i := by fin_cases i <;> simp [hab.symm]
  right_inv x := by
    rcases Finset.mem_insert.mp x.2 with hxa | hxb
    · ext; simp [hxa]
    · rw [Finset.mem_singleton] at hxb; ext; simp [hxb, hab.symm]

/-- Explicit quadratic characteristic polynomial of a `2 × 2` principal submatrix `A_{a, b}`
(`a ≠ b`). -/
theorem charpoly_submatrix_pair (A : Matrix (Fin 3) (Fin 3) ℝ) {a b : Fin 3} (hab : a ≠ b) :
    (A.submatrix (Subtype.val : ↥({a, b} : Finset (Fin 3)) → Fin 3) Subtype.val).charpoly =
      X ^ 2 - C (A a a + A b b) * X + C (A a a * A b b - A a b * A b a) := by
  let e := pairEquiv hab
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![A a a, A a b], ![A b a, A b b]]
  have hB : Matrix.reindex e.symm e.symm
      (A.submatrix (Subtype.val : ↥({a, b} : Finset (Fin 3)) → Fin 3) Subtype.val) = B := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [← charpoly_reindex e.symm, hB, charpoly_fin_two]
  simp [B, trace_fin_two, det_fin_two]

/-- Sign-change root isolation, simplicity, and real/complex root exhaustion for a `2 × 2`
principal submatrix `A_{a, b}` (`a ≠ b`) in order `3`. -/
theorem roots_submatrix_pair_of_sign_changes (A : Matrix (Fin 3) (Fin 3) ℝ) {a b : Fin 3}
    (hab : a ≠ b) (l₀ u₀ l₁ u₁ : ℝ) (hl₀ : l₀ < u₀) (hu₀l₁ : u₀ ≤ l₁) (hl₁ : l₁ < u₁)
    (hs₀ : (l₀ ^ 2 - (A a a + A b b) * l₀ + (A a a * A b b - A a b * A b a)) *
      (u₀ ^ 2 - (A a a + A b b) * u₀ + (A a a * A b b - A a b * A b a)) < 0)
    (hs₁ : (l₁ ^ 2 - (A a a + A b b) * l₁ + (A a a * A b b - A a b * A b a)) *
      (u₁ ^ 2 - (A a a + A b b) * u₁ + (A a a * A b b - A a b * A b a)) < 0) :
    ∃ r₀ r₁ : ℝ,
      r₀ ∈ Set.Ioo l₀ u₀ ∧ r₁ ∈ Set.Ioo l₁ u₁ ∧
      r₀ ^ 2 - (A a a + A b b) * r₀ + (A a a * A b b - A a b * A b a) = 0 ∧
      Polynomial.rootMultiplicity r₀
        (A.submatrix (Subtype.val : ↥({a, b} : Finset (Fin 3)) → Fin 3) Subtype.val).charpoly = 1 ∧
      Polynomial.rootMultiplicity r₁
        (A.submatrix (Subtype.val : ↥({a, b} : Finset (Fin 3)) → Fin 3) Subtype.val).charpoly = 1 ∧
      (∀ x : ℝ, (A.submatrix
          (Subtype.val : ↥({a, b} : Finset (Fin 3)) → Fin 3) Subtype.val).charpoly.IsRoot x →
        x = r₀ ∨ x = r₁) ∧
      (∀ z : ℂ, Polynomial.aeval z (A.submatrix
          (Subtype.val : ↥({a, b} : Finset (Fin 3)) → Fin 3) Subtype.val).charpoly = 0 →
        z = (r₀ : ℂ) ∨ z = (r₁ : ℂ)) := by
  set p :=
    (A.submatrix (Subtype.val : ↥({a, b} : Finset (Fin 3)) → Fin 3) Subtype.val).charpoly
    with hp_def
  have hp_monic : p.Monic := charpoly_monic _
  have hp_eval : ∀ t : ℝ,
      p.eval t = t ^ 2 - (A a a + A b b) * t + (A a a * A b b - A a b * A b a) := fun t ↦ by
    rw [hp_def, charpoly_submatrix_pair A hab]; simp
  have hdeg : p.natDegree = 2 := by
    rw [hp_def, charpoly_natDegree_eq_dim, Fintype.card_coe, Finset.card_pair hab]
  obtain ⟨r, -, hr_mem, hr_root, hr_mult, hp_eq⟩ := exists_roots_Ioo_and_eq_prod_of_sign_changes
    hp_monic hdeg ![l₀, l₁] ![u₀, u₁] (Fin.forall_fin_two.mpr ⟨hl₀, hl₁⟩)
    (fun {i j} hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact hu₀l₁)
    (Fin.forall_fin_two.mpr ⟨by dsimp; rwa [hp_eval, hp_eval],
      by dsimp; rwa [hp_eval, hp_eval]⟩)
  refine ⟨r 0, r 1, hr_mem 0, hr_mem 1, hp_eval (r 0) ▸ (hr_root 0).eq_zero,
    hr_mult 0, hr_mult 1, fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · rw [IsRoot.def, hp_eq, Fin.prod_univ_two] at hx
    simpa [sub_eq_zero] using hx
  · rw [hp_eq, Fin.prod_univ_two] at hz
    simpa [sub_eq_zero] using hz

/-- Explicit cubic characteristic polynomial of a `3 × 3` real matrix `A`, agreeing with the full
principal submatrix `A_{Finset.univ}`. -/
theorem charpoly_fin_three_explicit (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (A.submatrix (Subtype.val : ↥(Finset.univ : Finset (Fin 3)) → Fin 3) Subtype.val).charpoly =
      A.charpoly ∧
    A.charpoly =
      X ^ 3 - C (A 0 0 + A 1 1 + A 2 2) * X ^ 2 +
        C ((A 0 0 * A 1 1 - A 0 1 * A 1 0) + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
          (A 1 1 * A 2 2 - A 1 2 * A 2 1)) * X -
        C (A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
          A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0) := by
  let e : ↥(Finset.univ : Finset (Fin 3)) ≃ Fin 3 := Equiv.subtypeUnivEquiv Finset.mem_univ
  refine ⟨charpoly_reindex e.symm A, ?_⟩
  simp [Matrix.charpoly, charmatrix, det_fin_three]
  ring

/-- Explicit cubic polynomial evaluation formula for a `3 × 3` real matrix `A`. -/
def cubicCharEval (A : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) : ℝ :=
  t ^ 3 - (A 0 0 + A 1 1 + A 2 2) * t ^ 2 +
    ((A 0 0 * A 1 1 - A 0 1 * A 1 0) + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
      (A 1 1 * A 2 2 - A 1 2 * A 2 1)) * t -
    (A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
      A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0)

theorem cubicCharEval_def (A : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    cubicCharEval A t =
      t ^ 3 - (A 0 0 + A 1 1 + A 2 2) * t ^ 2 +
        ((A 0 0 * A 1 1 - A 0 1 * A 1 0) + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
          (A 1 1 * A 2 2 - A 1 2 * A 2 1)) * t -
        (A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
          A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0) := by rfl

/-- Sign-change root isolation, simplicity, and real/complex root exhaustion for the full `3 × 3`
characteristic polynomial `A.charpoly`. -/
theorem roots_charpoly_fin_three_of_sign_changes (A : Matrix (Fin 3) (Fin 3) ℝ)
    (l₀ u₀ l₁ u₁ l₂ u₂ : ℝ) (hl₀ : l₀ < u₀) (hu₀l₁ : u₀ ≤ l₁) (hl₁ : l₁ < u₁)
    (hu₁l₂ : u₁ ≤ l₂) (hl₂ : l₂ < u₂)
    (hs₀ : cubicCharEval A l₀ * cubicCharEval A u₀ < 0)
    (hs₁ : cubicCharEval A l₁ * cubicCharEval A u₁ < 0)
    (hs₂ : cubicCharEval A l₂ * cubicCharEval A u₂ < 0) :
    ∃ r₀ r₁ r₂ : ℝ,
      r₀ ∈ Set.Ioo l₀ u₀ ∧ r₁ ∈ Set.Ioo l₁ u₁ ∧ r₂ ∈ Set.Ioo l₂ u₂ ∧
      Polynomial.rootMultiplicity r₀ A.charpoly = 1 ∧
      Polynomial.rootMultiplicity r₁ A.charpoly = 1 ∧
      Polynomial.rootMultiplicity r₂ A.charpoly = 1 ∧
      (∀ x : ℝ, (A.submatrix
          (Subtype.val : ↥(Finset.univ : Finset (Fin 3)) → Fin 3) Subtype.val).charpoly.IsRoot x →
        x = r₀ ∨ x = r₁ ∨ x = r₂) ∧
      (∀ z : ℂ, Polynomial.aeval z (A.submatrix
          (Subtype.val : ↥(Finset.univ : Finset (Fin 3)) → Fin 3) Subtype.val).charpoly = 0 →
        z = (r₀ : ℂ) ∨ z = (r₁ : ℂ) ∨ z = (r₂ : ℂ)) := by
  have hp_eval : ∀ t : ℝ, A.charpoly.eval t = cubicCharEval A t := fun t ↦ by
    rw [(charpoly_fin_three_explicit A).2, cubicCharEval_def]; simp
  have hdeg : A.charpoly.natDegree = 3 := by simp [charpoly_natDegree_eq_dim]
  obtain ⟨r, -, hr_mem, -, hr_mult, hp_eq⟩ := exists_roots_Ioo_and_eq_prod_of_sign_changes
    (charpoly_monic _) hdeg ![l₀, l₁, l₂] ![u₀, u₁, u₂]
    (Fin.forall_fin_succ.mpr ⟨hl₀, Fin.forall_fin_two.mpr ⟨hl₁, hl₂⟩⟩)
    (fun {i j} hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | exact hu₀l₁ | exact hu₁l₂
              | exact hu₀l₁.trans (hl₁.le.trans hu₁l₂))
    (Fin.forall_fin_succ.mpr ⟨by dsimp; rwa [hp_eval, hp_eval],
      Fin.forall_fin_two.mpr ⟨by dsimp; rwa [hp_eval, hp_eval],
        by dsimp; rwa [hp_eval, hp_eval]⟩⟩)
  refine ⟨r 0, r 1, r 2, hr_mem 0, hr_mem 1, hr_mem 2, hr_mult 0, hr_mult 1, hr_mult 2,
    fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · rw [(charpoly_fin_three_explicit A).1, IsRoot.def, hp_eq, Fin.prod_univ_three] at hx
    simpa [sub_eq_zero, or_assoc] using hx
  · rw [(charpoly_fin_three_explicit A).1, hp_eq, Fin.prod_univ_three] at hz
    simpa [sub_eq_zero, or_assoc] using hz

private lemma regularlyProducesPareto_pair_of_adjugate_col (A : Matrix (Fin 3) (Fin 3) ℝ)
    {a b c : Fin 3} (hab : a ≠ b) (hc : ({a, b}ᶜ : Finset (Fin 3)) = {c}) (μ : ℝ)
    (hmult : Polynomial.rootMultiplicity μ
      (A.submatrix (Subtype.val : ↥({a, b} : Finset (Fin 3)) → Fin 3) Subtype.val).charpoly = 1)
    (k₀ : Fin 2) {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ))
    (hv : ∀ i : Fin 2,
      0 < σ * (Matrix.of ![![μ - A a a, -A a b], ![-A b a, μ - A b b]]).adjugate i k₀)
    (hsl : 0 < σ * (A c a *
        (Matrix.of ![![μ - A a a, -A a b], ![-A b a, μ - A b b]]).adjugate 0 k₀ +
      A c b * (Matrix.of ![![μ - A a a, -A a b], ![-A b a, μ - A b b]]).adjugate 1 k₀)) :
    A.RegularlyProducesPareto {a, b} μ := by
  let e := pairEquiv hab
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![μ - A a a, -A a b], ![-A b a, μ - A b b]]
  set w : ↥({a, b} : Finset (Fin 3)) → ℝ :=
    ((μ • (1 : Matrix ↥({a, b} : Finset (Fin 3)) ↥({a, b} : Finset (Fin 3)) ℝ) -
      A.submatrix (Subtype.val : ↥({a, b} : Finset (Fin 3)) → Fin 3) Subtype.val).adjugate) *ᵥ
      Pi.single (e k₀) 1
  have hM : μ • (1 : Matrix ↥({a, b} : Finset (Fin 3)) ↥({a, b} : Finset (Fin 3)) ℝ) -
      A.submatrix (Subtype.val : ↥({a, b} : Finset (Fin 3)) → Fin 3) Subtype.val =
      M₂.submatrix e.symm e.symm := by
    ext i j
    obtain ⟨i', rfl⟩ := e.surjective i
    obtain ⟨j', rfl⟩ := e.surjective j
    fin_cases i' <;> fin_cases j' <;> simp [e, pairEquiv, M₂, hab, hab.symm]
  have hw_apply : ∀ i : Fin 2, w (e i) = M₂.adjugate i k₀ := by
    intro i
    dsimp only [w]
    rw [hM, adjugate_submatrix_equiv_self, mulVec_single, MulOpposite.op_one, one_smul]
    simp
  refine regularlyProducesPareto_of_adjugate_sign A ⟨a, by simp⟩ μ hmult (e k₀) hσ ?_ ?_
  · intro i
    obtain ⟨i', rfl⟩ := e.surjective i
    change 0 < σ * w (e i')
    rw [hw_apply i']
    exact hv i'
  · intro i
    have hi_c : i.1 = c := Finset.mem_singleton.mp (hc ▸ i.2)
    change 0 < σ * ((A.submatrix
      (Subtype.val : ↥(({a, b} : Finset (Fin 3))ᶜ) → Fin 3) Subtype.val) *ᵥ w) i
    have hsum : ((A.submatrix
          (Subtype.val : ↥(({a, b} : Finset (Fin 3))ᶜ) → Fin 3) Subtype.val) *ᵥ w) i =
        A c a * M₂.adjugate 0 k₀ + A c b * M₂.adjugate 1 k₀ := by
      simp only [mulVec, dotProduct, submatrix_apply, hi_c]
      rw [← e.sum_comp, Fin.sum_univ_two, hw_apply 0, hw_apply 1]
      simp [e, pairEquiv]
    rwa [hsum]

/-- Pair-support specialization of `regularlyProducesPareto_of_adjugate_sign` using the first
column `(μ - A b b, A b a)` of `adjugate (μ • 1 - A_{a, b})`. -/
theorem regularlyProducesPareto_pair_of_adjugate_col0 (A : Matrix (Fin 3) (Fin 3) ℝ)
    {a b c : Fin 3} (hab : a ≠ b) (hc : ({a, b}ᶜ : Finset (Fin 3)) = {c}) (μ : ℝ)
    (hmult : Polynomial.rootMultiplicity μ
      (A.submatrix (Subtype.val : ↥({a, b} : Finset (Fin 3)) → Fin 3) Subtype.val).charpoly = 1)
    {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ))
    (hv0 : 0 < σ * (μ - A b b)) (hv1 : 0 < σ * A b a)
    (hsl : 0 < σ * (A c a * (μ - A b b) + A c b * A b a)) :
    A.RegularlyProducesPareto {a, b} μ :=
  regularlyProducesPareto_pair_of_adjugate_col A hab hc μ hmult 0 hσ
    (Fin.forall_fin_two.mpr ⟨by simpa [adjugate_fin_two], by simpa [adjugate_fin_two]⟩)
    (by simpa [adjugate_fin_two] using hsl)

/-- Pair-support specialization of `regularlyProducesPareto_of_adjugate_sign` using the second
column `(A a b, μ - A a a)` of `adjugate (μ • 1 - A_{a, b})`. -/
theorem regularlyProducesPareto_pair_of_adjugate_col1 (A : Matrix (Fin 3) (Fin 3) ℝ)
    {a b c : Fin 3} (hab : a ≠ b) (hc : ({a, b}ᶜ : Finset (Fin 3)) = {c}) (μ : ℝ)
    (hmult : Polynomial.rootMultiplicity μ
      (A.submatrix (Subtype.val : ↥({a, b} : Finset (Fin 3)) → Fin 3) Subtype.val).charpoly = 1)
    {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ))
    (hv0 : 0 < σ * A a b) (hv1 : 0 < σ * (μ - A a a))
    (hsl : 0 < σ * (A c a * A a b + A c b * (μ - A a a))) :
    A.RegularlyProducesPareto {a, b} μ :=
  regularlyProducesPareto_pair_of_adjugate_col A hab hc μ hmult 1 hσ
    (Fin.forall_fin_two.mpr ⟨by simpa [adjugate_fin_two], by simpa [adjugate_fin_two]⟩)
    (by simpa [adjugate_fin_two] using hsl)

/-- Full-support specialization of `regularlyProducesPareto_of_adjugate_sign` using the first
column of `adjugate (μ • 1 - A)` in order `3`. -/
theorem regularlyProducesPareto_univ_of_adjugate_col0 (A : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℝ)
    (hmult : Polynomial.rootMultiplicity μ A.charpoly = 1)
    {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ))
    (hv0 : 0 < σ * ((μ - A 1 1) * (μ - A 2 2) - A 1 2 * A 2 1))
    (hv1 : 0 < σ * (A 1 0 * (μ - A 2 2) + A 1 2 * A 2 0))
    (hv2 : 0 < σ * (A 1 0 * A 2 1 + (μ - A 1 1) * A 2 0)) :
    A.RegularlyProducesPareto Finset.univ μ := by
  let e : ↥(Finset.univ : Finset (Fin 3)) ≃ Fin 3 := Equiv.subtypeUnivEquiv Finset.mem_univ
  have hmult' : Polynomial.rootMultiplicity μ
      (A.submatrix (Subtype.val : ↥(Finset.univ : Finset (Fin 3)) → Fin 3) Subtype.val).charpoly =
      1 := (charpoly_fin_three_explicit A).1.symm ▸ hmult
  have hM : μ • (1 : Matrix ↥(Finset.univ : Finset (Fin 3)) ↥(Finset.univ : Finset (Fin 3)) ℝ) -
      A.submatrix (Subtype.val : ↥(Finset.univ : Finset (Fin 3)) → Fin 3) Subtype.val =
      (μ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A).submatrix e e := by
    ext ⟨i, _⟩ ⟨j, _⟩
    by_cases hij : i = j <;> simp [e, hij]
  refine regularlyProducesPareto_of_adjugate_sign A Finset.univ_nonempty μ hmult'
    ⟨0, Finset.mem_univ 0⟩ hσ (fun ⟨i, hi⟩ ↦ ?_) (fun ⟨i, hi⟩ ↦ by simp at hi)
  have hw : (((μ •
        (1 : Matrix ↥(Finset.univ : Finset (Fin 3)) ↥(Finset.univ : Finset (Fin 3)) ℝ) -
      A.submatrix (Subtype.val : ↥(Finset.univ : Finset (Fin 3)) → Fin 3) Subtype.val).adjugate) *ᵥ
      Pi.single ⟨0, Finset.mem_univ 0⟩ 1) ⟨i, hi⟩ =
      (μ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A).adjugate i 0 := by
    rw [hM, adjugate_submatrix_equiv_self, mulVec_single, MulOpposite.op_one, one_smul]
    rfl
  rw [hw]
  fin_cases i
  · convert hv0 using 2; simp [adjugate_fin_three]
  · convert hv1 using 2; simp [adjugate_fin_three]
  · convert hv2 using 2; simp [adjugate_fin_three]

/-- Coordinatewise extraction of eigenvector equations and outside slack from `A.ProducesPareto
{a, b} μ` in order `3`. -/
theorem producesPareto_pair_elim {A : Matrix (Fin 3) (Fin 3) ℝ} {a b c : Fin 3} (hab : a ≠ b)
    (hc : ({a, b}ᶜ : Finset (Fin 3)) = {c}) {μ : ℝ} (h : A.ProducesPareto {a, b} μ) :
    ∃ u₀ u₁ : ℝ, 0 < u₀ ∧ 0 < u₁ ∧
      A a a * u₀ + A a b * u₁ = μ * u₀ ∧
      A b a * u₀ + A b b * u₁ = μ * u₁ ∧
      0 ≤ A c a * u₀ + A c b * u₁ := by
  obtain ⟨-, u, hu_pos, heig, hslack⟩ := producesPareto_iff.mp h
  let e := pairEquiv hab
  refine ⟨u (e 0), u (e 1), hu_pos (e 0), hu_pos (e 1), ?_, ?_, ?_⟩
  · have h0 := congrFun heig (e 0)
    simp only [mulVec, dotProduct, submatrix_apply, Pi.smul_apply, smul_eq_mul] at h0
    rw [← e.sum_comp, Fin.sum_univ_two] at h0
    simpa [e, pairEquiv] using h0
  · have h1 := congrFun heig (e 1)
    simp only [mulVec, dotProduct, submatrix_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [← e.sum_comp, Fin.sum_univ_two] at h1
    simpa [e, pairEquiv] using h1
  · have hc_mem : c ∈ ({a, b}ᶜ : Finset (Fin 3)) := hc.symm ▸ Finset.mem_singleton_self c
    have hs := hslack ⟨c, hc_mem⟩
    simp only [mulVec, dotProduct, submatrix_apply] at hs
    rw [← e.sum_comp, Fin.sum_univ_two] at hs
    simpa [e, pairEquiv] using hs

/-! ### 2. The realization matrix `A_153` and Proposition 6.2 -/

/-- The integer `3 × 3` realization matrix `A_153` realizing full-capacity
profile `(1, 5, 3)` with detailed support profile `(1, 0, 0; 1, 2, 2; 3)`. -/
def matrixA153 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![16, 8, -11], ![9, -16, 5], ![14, -1, -11]]

theorem matrixA153_def :
    matrixA153 = Matrix.of ![![16, 8, -11], ![9, -16, 5], ![14, -1, -11]] := by rfl

private lemma regularlyProducesPareto_zero_matrixA153 :
    matrixA153.RegularlyProducesPareto {0} 16 := by
  rw [regularlyProducesPareto_singleton_iff]
  refine ⟨by simp [matrixA153], fun j hj ↦ ?_⟩
  fin_cases j <;> first | exact (hj rfl).elim | norm_num [matrixA153]

/-- Existence of an injective `Fin 9`-indexed family exhausting `matrixA153.paretoSpectrum` such
that each value is regularly produced by its prescribed support with support counts
`(1, 0, 0; 1, 2, 2; 3)`. -/
theorem exists_regularlyProducesPareto_family_matrixA153 :
    ∃ (val : Fin 9 → ℝ) (supp : Fin 9 → Finset (Fin 3)),
      Function.Injective val ∧
      matrixA153.paretoSpectrum = Set.range val ∧
      (∀ i : Fin 9, matrixA153.RegularlyProducesPareto (supp i) (val i)) ∧
      (∀ J : Finset (Fin 3),
        (Finset.univ.filter fun i : Fin 9 ↦ supp i = J).card =
          if J = {0} then 1 else if J = {0, 1} then 1 else if J = {0, 2} then 2
          else if J = {1, 2} then 2 else if J = Finset.univ then 3 else 0) := by
  obtain ⟨r01_0, r01_1, hr01_0, hr01_1, -, -, hm01_1, hreal01, -⟩ :=
    roots_submatrix_pair_of_sign_changes matrixA153 (a := 0) (b := 1) (by decide)
      (-19) (-18) 18 19 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [matrixA153]) (by norm_num [matrixA153])
  obtain ⟨r02_0, r02_1, hr02_0, hr02_1, -, hm02_0, hm02_1, hreal02, -⟩ :=
    roots_submatrix_pair_of_sign_changes matrixA153 (a := 0) (b := 2) (by decide)
      (-3) (-2) 7 8 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [matrixA153]) (by norm_num [matrixA153])
  obtain ⟨r12_0, r12_1, hr12_0, hr12_1, -, hm12_0, hm12_1, hreal12, -⟩ :=
    roots_submatrix_pair_of_sign_changes matrixA153 (a := 1) (b := 2) (by decide)
      (-15) (-14) (-25 / 2) (-99 / 8) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [matrixA153]) (by norm_num [matrixA153])
  obtain ⟨r123_0, r123_1, r123_2, hr123_0, hr123_1, hr123_2, hm123_0, hm123_1, hm123_2,
      hreal123, -⟩ :=
    roots_charpoly_fin_three_of_sign_changes matrixA153
      (-49 / 4) (-61 / 5) (-119 / 10) (-59 / 5) 13 14
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [cubicCharEval_def, matrixA153])
      (by norm_num [cubicCharEval_def, matrixA153])
      (by norm_num [cubicCharEval_def, matrixA153])
  let val : Fin 9 → ℝ :=
    ![r12_0, r12_1, r123_0, r123_1, r02_0, r02_1, r123_2, 16, r01_1]
  let supp : Fin 9 → Finset (Fin 3) :=
    ![{1, 2}, {1, 2}, Finset.univ, Finset.univ, {0, 2}, {0, 2}, Finset.univ, {0}, {0, 1}]
  have hnprod01_0 : ¬ matrixA153.ProducesPareto {0, 1} r01_0 := by
    intro h
    obtain ⟨u₀, u₁, hu₀, hu₁, he0, -, -⟩ :=
      producesPareto_pair_elim (c := 2) (by decide) (by decide) h
    simp only [matrixA153, of_apply, cons_val_zero, cons_val_one] at he0
    nlinarith [hr01_0.2]
  have hreg_pair02 : ∀ (μ : ℝ), (-3 : ℝ) < μ →
      Polynomial.rootMultiplicity μ
        (matrixA153.submatrix
          (Subtype.val : ↥({0, 2} : Finset (Fin 3)) → Fin 3) Subtype.val).charpoly = 1 →
      matrixA153.RegularlyProducesPareto {0, 2} μ := fun μ hgt hm ↦ by
    refine regularlyProducesPareto_pair_of_adjugate_col0 matrixA153 (c := 1) (by decide)
      (by decide) μ hm (σ := 1) (by simp) ?_ ?_ ?_ <;>
      simp only [matrixA153, of_apply, cons_val_zero, cons_val_one, cons_val_two, head_cons,
        tail_cons, one_mul] <;> linarith
  have hreg_pair12 : ∀ (μ : ℝ), (-15 : ℝ) < μ → μ < (-99 / 8 : ℝ) →
      Polynomial.rootMultiplicity μ
        (matrixA153.submatrix
          (Subtype.val : ↥({1, 2} : Finset (Fin 3)) → Fin 3) Subtype.val).charpoly = 1 →
      matrixA153.RegularlyProducesPareto {1, 2} μ := fun μ hgt hlt hm ↦ by
    refine regularlyProducesPareto_pair_of_adjugate_col1 matrixA153 (c := 0) (by decide)
      (by decide) μ hm (σ := 1) (by simp) ?_ ?_ ?_ <;>
      simp only [matrixA153, of_apply, cons_val_zero, cons_val_one, cons_val_two, head_cons,
        tail_cons, one_mul] <;> linarith
  have hreg_univ : ∀ (μ : ℝ), (-49 / 4 : ℝ) < μ →
      Polynomial.rootMultiplicity μ matrixA153.charpoly = 1 →
      matrixA153.RegularlyProducesPareto Finset.univ μ := fun μ hgt hm ↦ by
    refine regularlyProducesPareto_univ_of_adjugate_col0 matrixA153 μ hm (σ := 1) (by simp)
      ?_ ?_ ?_ <;>
      simp only [matrixA153, of_apply, cons_val_zero, cons_val_one, cons_val_two, head_cons,
        tail_cons, one_mul]
    · have hp1 : 0 < μ + 49 / 4 := by linarith
      have hp2 : 0 < μ + 59 / 4 := by linarith
      nlinarith [mul_pos hp1 hp2]
    · linarith
    · linarith
  have hreg01_1 : matrixA153.RegularlyProducesPareto {0, 1} r01_1 := by
    refine regularlyProducesPareto_pair_of_adjugate_col0 matrixA153 (c := 2) (by decide)
      (by decide) r01_1 hm01_1 (σ := 1) (by simp) ?_ ?_ ?_ <;>
      simp only [matrixA153, of_apply, cons_val_zero, cons_val_one, cons_val_two, head_cons,
        tail_cons, one_mul] <;> linarith [hr01_1.1]
  have hreg_all : ∀ i : Fin 9, matrixA153.RegularlyProducesPareto (supp i) (val i) := fun i ↦ by
    fin_cases i
    · exact hreg_pair12 r12_0 hr12_0.1 (by linarith [hr12_0.2]) hm12_0
    · exact hreg_pair12 r12_1 (by linarith [hr12_1.1]) hr12_1.2 hm12_1
    · exact hreg_univ r123_0 hr123_0.1 hm123_0
    · exact hreg_univ r123_1 (by linarith [hr123_1.1]) hm123_1
    · exact hreg_pair02 r02_0 hr02_0.1 hm02_0
    · exact hreg_pair02 r02_1 (by linarith [hr02_1.1]) hm02_1
    · exact hreg_univ r123_2 (by linarith [hr123_2.1]) hm123_2
    · exact regularlyProducesPareto_zero_matrixA153
    · exact hreg01_1
  have hmono : StrictMono val := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    fin_cases i
    · change r12_0 < r12_1; linarith [hr12_0.2, hr12_1.1]
    · change r12_1 < r123_0; linarith [hr12_1.2, hr123_0.1]
    · change r123_0 < r123_1; linarith [hr123_0.2, hr123_1.1]
    · change r123_1 < r02_0; linarith [hr123_1.2, hr02_0.1]
    · change r02_0 < r02_1; linarith [hr02_0.2, hr02_1.1]
    · change r02_1 < r123_2; linarith [hr02_1.2, hr123_2.1]
    · change r123_2 < 16; linarith [hr123_2.2]
    · change (16 : ℝ) < r01_1; linarith [hr01_1.1]
  have hinj : Function.Injective val := hmono.injective
  have hexh : matrixA153.paretoSpectrum ⊆ Set.range val := by
    intro μ hμ
    obtain ⟨J, hJ⟩ := matrixA153.isParetoEigenvalue_iff_exists_producesPareto.mp
      (matrixA153.mem_paretoSpectrum_iff.mp hμ)
    rcases finset_fin_three_cases J with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (not_producesPareto_empty _ _ hJ).elim
    · rw [producesPareto_singleton_iff] at hJ
      exact ⟨7, by change (16 : ℝ) = μ; simpa [matrixA153] using hJ.1.symm⟩
    · rw [producesPareto_singleton_iff] at hJ
      have h21 := hJ.2 2 (by decide); norm_num [matrixA153] at h21
    · rw [producesPareto_singleton_iff] at hJ
      have h02 := hJ.2 0 (by decide); norm_num [matrixA153] at h02
    · rcases hreal01 μ (isRoot_charpoly_of_producesPareto hJ) with rfl | rfl
      · exact (hnprod01_0 hJ).elim
      · exact ⟨8, rfl⟩
    · rcases hreal02 μ (isRoot_charpoly_of_producesPareto hJ) with rfl | rfl
      exacts [⟨4, rfl⟩, ⟨5, rfl⟩]
    · rcases hreal12 μ (isRoot_charpoly_of_producesPareto hJ) with rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    · rcases hreal123 μ (isRoot_charpoly_of_producesPareto hJ) with rfl | rfl | rfl
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨6, rfl⟩]
  have hspec_eq : matrixA153.paretoSpectrum = Set.range val :=
    (exists_assignedSupportMap_of_injective_family val supp hinj
      (fun i ↦ (hreg_all i).producesPareto) hexh).1
  refine ⟨val, supp, hinj, hspec_eq, hreg_all, fun J ↦ ?_⟩
  rcases finset_fin_three_cases J with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [supp] <;> decide

/-- Every Pareto eigenvalue of `matrixA153` is regular. -/
theorem regularParetoSpectrum_eq_paretoSpectrum_matrixA153 :
    matrixA153.regularParetoSpectrum = matrixA153.paretoSpectrum := by
  refine Set.Subset.antisymm matrixA153.regularParetoSpectrum_subset_paretoSpectrum ?_
  obtain ⟨val, supp, -, hspec, hreg, -⟩ := exists_regularlyProducesPareto_family_matrixA153
  rw [hspec]
  rintro _ ⟨i, rfl⟩
  exact matrixA153.mem_regularParetoSpectrum_iff.mpr
    (matrixA153.isRegularParetoEigenvalue_iff.mpr ⟨supp i, hreg i⟩)

/-- `matrixA153` has `9` distinct Pareto eigenvalues. -/
theorem ncard_paretoSpectrum_matrixA153 : matrixA153.paretoSpectrum.ncard = 9 := by
  obtain ⟨val, _, hinj, hspec, -, -⟩ := exists_regularlyProducesPareto_family_matrixA153
  rw [hspec, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `matrixA153` has `9` distinct regular Pareto eigenvalues. -/
theorem ncard_regularParetoSpectrum_matrixA153 :
    matrixA153.regularParetoSpectrum.ncard = 9 := by
  rw [regularParetoSpectrum_eq_paretoSpectrum_matrixA153, ncard_paretoSpectrum_matrixA153]

/-- `matrixA153` admits an assigned support map with detailed profile `(1, 0, 0; 1, 2, 2; 3)`. -/
theorem exists_assignedSupportMap_matrixA153 :
    ∃ τ : AssignedSupportMap matrixA153,
      detailedAssignedProfile matrixA153 τ = (1, 0, 0, 1, 2, 2, 3) := by
  obtain ⟨val, supp, hinj, hspec, hreg, hcard⟩ :=
    exists_regularlyProducesPareto_family_matrixA153
  obtain ⟨-, -, τ, hτ⟩ := exists_assignedSupportMap_of_injective_family val supp hinj
    (fun i ↦ (hreg i).producesPareto) hspec.subset
  refine ⟨τ, ?_⟩
  rw [detailedAssignedProfile_def]
  simp only [hτ, hcard]
  decide

/-! ### 3. Table 1: disjoint complex principal spectra -/

private lemma ite_lt_eq_left {α : Type*} {x c : ℝ} [Decidable (x < c)] (h : x < c) (t e : α) :
    (if x < c then t else e) = t := by simp [h]

private lemma ite_lt_eq_right {α : Type*} {x c : ℝ} [Decidable (x < c)] (h : c ≤ x) (t e : α) :
    (if x < c then t else e) = e := by simp [not_lt.mpr h]

private def specTag153 (x : ℝ) : Finset (Fin 3) :=
  if x < -17 then {0, 1} else if x < -155 / 10 then {1} else if x < -123 / 10 then {1, 2}
  else if x < -115 / 10 then Finset.univ else if x < -10 then {2} else if x < 10 then {0, 2}
  else if x < 15 then Finset.univ else if x < 17 then {0} else {0, 1}

private lemma specTag153_of_aeval_eq_zero {J : Finset (Fin 3)} (hJ : J.Nonempty) {z : ℂ}
    (hz : Polynomial.aeval z
      (matrixA153.submatrix (Subtype.val : J → Fin 3) Subtype.val).charpoly = 0) :
    specTag153 z.re = J := by
  rcases finset_fin_three_cases J with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Finset.not_nonempty_empty hJ).elim
  · rw [charpoly_submatrix_singleton, map_sub, aeval_X, aeval_C, sub_eq_zero] at hz
    have hre : z.re = 16 := by rw [hz]; simp [matrixA153]
    rw [hre]; norm_num [specTag153]
  · rw [charpoly_submatrix_singleton, map_sub, aeval_X, aeval_C, sub_eq_zero] at hz
    have hre : z.re = -16 := by rw [hz]; simp [matrixA153]
    rw [hre]; norm_num [specTag153]
  · rw [charpoly_submatrix_singleton, map_sub, aeval_X, aeval_C, sub_eq_zero] at hz
    have hre : z.re = -11 := by rw [hz]; simp [matrixA153]
    rw [hre]; norm_num [specTag153]
  · obtain ⟨r0, r1, hr0, hr1, -, -, -, -, hcomp⟩ :=
      roots_submatrix_pair_of_sign_changes matrixA153 (a := 0) (b := 1) (by decide)
        (-19) (-18) 18 19 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [matrixA153]) (by norm_num [matrixA153])
    rcases hcomp z hz with rfl | rfl <;> rw [Complex.ofReal_re] <;> dsimp only [specTag153] <;>
      repeat (first | rw [ite_lt_eq_left (by linarith [hr0.1, hr0.2, hr1.1, hr1.2])]
                    | rw [ite_lt_eq_right (by linarith [hr0.1, hr0.2, hr1.1, hr1.2])])
  · obtain ⟨r0, r1, hr0, hr1, -, -, -, -, hcomp⟩ :=
      roots_submatrix_pair_of_sign_changes matrixA153 (a := 0) (b := 2) (by decide)
        (-3) (-2) 7 8 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [matrixA153]) (by norm_num [matrixA153])
    rcases hcomp z hz with rfl | rfl <;> rw [Complex.ofReal_re] <;> dsimp only [specTag153] <;>
      repeat (first | rw [ite_lt_eq_left (by linarith [hr0.1, hr0.2, hr1.1, hr1.2])]
                    | rw [ite_lt_eq_right (by linarith [hr0.1, hr0.2, hr1.1, hr1.2])])
  · obtain ⟨r0, r1, hr0, hr1, -, -, -, -, hcomp⟩ :=
      roots_submatrix_pair_of_sign_changes matrixA153 (a := 1) (b := 2) (by decide)
        (-15) (-14) (-25 / 2) (-99 / 8) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [matrixA153]) (by norm_num [matrixA153])
    rcases hcomp z hz with rfl | rfl <;> rw [Complex.ofReal_re] <;> dsimp only [specTag153] <;>
      repeat (first | rw [ite_lt_eq_left (by linarith [hr0.1, hr0.2, hr1.1, hr1.2])]
                    | rw [ite_lt_eq_right (by linarith [hr0.1, hr0.2, hr1.1, hr1.2])])
  · obtain ⟨r0, r1, r2, hr0, hr1, hr2, -, -, -, -, hcomp⟩ :=
      roots_charpoly_fin_three_of_sign_changes matrixA153
        (-49 / 4) (-61 / 5) (-119 / 10) (-59 / 5) 13 14
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [cubicCharEval_def, matrixA153])
        (by norm_num [cubicCharEval_def, matrixA153])
        (by norm_num [cubicCharEval_def, matrixA153])
    rcases hcomp z hz with rfl | rfl | rfl <;> rw [Complex.ofReal_re] <;>
      dsimp only [specTag153] <;>
      repeat (first | rw [ite_lt_eq_left (by linarith [hr0.1, hr0.2, hr1.1, hr1.2, hr2.1, hr2.2])]
                    | rw [ite_lt_eq_right (by linarith [hr0.1, hr0.2, hr1.1, hr1.2, hr2.1, hr2.2])])

/-- Table 1: distinct nonempty principal submatrices of
`matrixA153` have no common complex characteristic root. -/
theorem no_common_complex_root_charpoly_matrixA153 {J K : Finset (Fin 3)} (hJ : J.Nonempty)
    (hK : K.Nonempty) (hJK : J ≠ K) (z : ℂ) :
    ¬ (Polynomial.aeval z
        (matrixA153.submatrix (Subtype.val : J → Fin 3) Subtype.val).charpoly = 0 ∧
      Polynomial.aeval z
        (matrixA153.submatrix (Subtype.val : K → Fin 3) Subtype.val).charpoly = 0) := by
  rintro ⟨hzJ, hzK⟩
  exact hJK ((specTag153_of_aeval_eq_zero hJ hzJ).symm.trans
    (specTag153_of_aeval_eq_zero hK hzK))

/-- Table 1: the complex spectra of distinct nonempty
principal submatrices of `matrixA153` are disjoint. -/
theorem disjoint_complex_spectrum_submatrix_matrixA153 {J K : Finset (Fin 3)} (hJ : J.Nonempty)
    (hK : K.Nonempty) (hJK : J ≠ K) :
    Disjoint
      (spectrum ℂ
        ((matrixA153.submatrix (Subtype.val : J → Fin 3) (Subtype.val : J → Fin 3)).map
          (algebraMap ℝ ℂ)))
      (spectrum ℂ
        ((matrixA153.submatrix (Subtype.val : K → Fin 3) (Subtype.val : K → Fin 3)).map
          (algebraMap ℝ ℂ))) := by
  refine Set.disjoint_left.mpr fun z hzJ hzK ↦ ?_
  rw [mem_complex_spectrum_submatrix_iff] at hzJ hzK
  exact no_common_complex_root_charpoly_matrixA153 hJ hK hJK z ⟨hzJ, hzK⟩

/-- Every Pareto eigenvalue of `matrixA153` has a unique producing support. -/
theorem isSpectrallySeparable_matrixA153 : IsSpectrallySeparable matrixA153 :=
  isSpectrallySeparable_of_no_common_complex_root
    fun hJ hK hJK z ↦ no_common_complex_root_charpoly_matrixA153 hJ hK hJK z

/-- The intrinsic detailed support profile of `matrixA153` is `(1, 0, 0; 1, 2, 2; 3)`. -/
theorem intrinsicDetailedProfile_matrixA153 :
    intrinsicDetailedProfile matrixA153 = (1, 0, 0, 1, 2, 2, 3) := by
  obtain ⟨τ, hτ⟩ := exists_assignedSupportMap_matrixA153
  rw [← detailedAssignedProfile_eq_intrinsicDetailedProfile isSpectrallySeparable_matrixA153 τ, hτ]

end Papers.arxiv_2607_23320
