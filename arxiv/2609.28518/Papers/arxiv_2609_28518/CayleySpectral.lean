module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura,
"Cutoff on non-negatively curved chains without symmetric support condition",
arXiv:2609.28518 (v1), https://arxiv.org/abs/2609.28518v1.
Original paper copyright (c) 2026 Kazuki Okamura, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2609_28518.AbelianGroups
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality

/-!
# Fourier Spectral Theory and Asymmetry Bounds for Cayley Random Walks

Formalizes finite-group Fourier character averages (`charAvg`), maximum nontrivial character real
parts (`maxNontrivialCharRe`), Fourier coefficients (`fourierCoeff`), Plancherel variance and
Dirichlet-energy decompositions, off-diagonal inverse transition bounds, Poincaré spectral gap,
relaxation time, translation-invariant directed distances, return-path asymmetry formulas and
symmetry characterizations, the asymmetric generating-set witness $\{1, 4, 7\}$ on
$\mathbb{Z}/12\mathbb{Z}$, and the return-path bound $\le 2$ on $(\mathbb{Z}/3\mathbb{Z})^d$ under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_28518.charAvg`, `Papers.arxiv_2609_28518.charAvg_re`,
  `Papers.arxiv_2609_28518.maxNontrivialCharRe`,
  `Papers.arxiv_2609_28518.addSubgroup_closure_eq_top_of_maxNontrivialCharRe_lt_one`,
  `Papers.arxiv_2609_28518.maxNontrivialCharRe_lt_one`,
  `Papers.arxiv_2609_28518.fourierCoeff`.
* `Papers.arxiv_2609_28518.stationaryVar_uniformOn_eq_sum_fourierCoeff`,
  `Papers.arxiv_2609_28518.dirichletEnergy_cayleyKernel_eq_sum_fourierCoeff`,
  `Papers.arxiv_2609_28518.invMinOffDiag_cayleyKernel`,
  `Papers.arxiv_2609_28518.spectralGap_cayleyKernel`,
  `Papers.arxiv_2609_28518.relaxationTime_cayleyKernel`,
  `Papers.arxiv_2609_28518.relaxationTime_cayleyKernel_stationaryDist`.
* `Papers.arxiv_2609_28518.directedDist_cayleyKernel_add`,
  `Papers.arxiv_2609_28518.directedDist_cayleyKernel_eq_zero_sub`,
  `Papers.arxiv_2609_28518.returnPathBound_cayleyKernel`,
  `Papers.arxiv_2609_28518.returnPathBound_cayleyKernel_eq_one_iff`.
* `Papers.arxiv_2609_28518.zmod12AsymGenSet`,
  `Papers.arxiv_2609_28518.returnPathBound_cayleyKernel_zmod12AsymGenSet`,
  `Papers.arxiv_2609_28518.returnPathBound_cayleyKernel_zmodThree_le_two`,
  `Papers.arxiv_2609_28518.returnPathBound_cayleyKernel_zmodThree_eq_two_iff`,
  `Papers.arxiv_2609_28518.returnPathBound_cayleyKernel_zmodThree`.

## Source correspondence

* `cutoff_asym_arXiv-v1.tex`, Section 3.1 (`\label{subsec:abelian}`,
  lines 1046–1055): `\label{exa:z12}`.
* `cutoff_asym_arXiv-v1.tex`, Section 3.2 (`\label{subsec:random}`,
  lines 1057–1161): `\label{lem:cayley-spectral}`,
  `\label{lem:k-exponent-3}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_28518

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Filter Set Finset
open scoped BigOperators ENNReal NNReal Matrix Topology ProbabilityTheory Pointwise ComplexConjugate

/-! ### 1. Character averages, maximum nontrivial real part, and Fourier Plancherel identity -/

section CharacterAverages
variable {G : Type*} [AddCommGroup G]

/-- Character average $\widehat{p_X}(\chi) = \frac{1}{|X|} \sum_{x \in X} \chi(x)$ of `X : Finset G`
at `χ : AddChar G ℂ`. -/
def charAvg (X : Finset G) (χ : AddChar G ℂ) : ℂ := (X.card : ℂ)⁻¹ * ∑ x ∈ X, χ x

lemma charAvg_def (X : Finset G) : charAvg X = fun χ ↦ (X.card : ℂ)⁻¹ * ∑ x ∈ X, χ x := by rfl

@[simp, grind =]
lemma charAvg_apply (X : Finset G) (χ : AddChar G ℂ) :
    charAvg X χ = (X.card : ℂ)⁻¹ * ∑ x ∈ X, χ x := by rfl

/-- Real part `(charAvg X χ).re = (X.card : ℝ)⁻¹ * ∑ x ∈ X, (χ x).re` of the character average. -/
theorem charAvg_re (X : Finset G) (χ : AddChar G ℂ) :
    (charAvg X χ).re = (X.card : ℝ)⁻¹ * ∑ x ∈ X, (χ x).re := by
  rw [charAvg_apply, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    Complex.re_sum]

end CharacterAverages

section MaxNontrivialCharRe
variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- Maximum real part $\lambda_*(X) = \max_{\chi \ne 1} \mathrm{Re}\,\widehat{p_X}(\chi)$ over
nontrivial characters of `G` (defaulting to `0` when `G` is trivial). -/
def maxNontrivialCharRe (X : Finset G) : ℝ :=
  if h : (Finset.univ.erase (1 : AddChar G ℂ)).Nonempty then
    (Finset.univ.erase (1 : AddChar G ℂ)).sup' h (fun χ ↦ (charAvg X χ).re)
  else 0

lemma maxNontrivialCharRe_def (X : Finset G) :
    maxNontrivialCharRe X =
      if h : (Finset.univ.erase (1 : AddChar G ℂ)).Nonempty then
        (Finset.univ.erase (1 : AddChar G ℂ)).sup' h (fun χ ↦ (charAvg X χ).re)
      else 0 := by rfl

/-- Every nontrivial character `χ ≠ 1` satisfies `(charAvg X χ).re ≤ maxNontrivialCharRe X`. -/
theorem le_maxNontrivialCharRe (X : Finset G) {χ : AddChar G ℂ} (hχ : χ ≠ 1) :
    (charAvg X χ).re ≤ maxNontrivialCharRe X := by
  have hmem : χ ∈ Finset.univ.erase (1 : AddChar G ℂ) :=
    Finset.mem_erase.mpr ⟨hχ, Finset.mem_univ χ⟩
  rw [maxNontrivialCharRe_def, dite_eq_left ⟨χ, hmem⟩]
  exact Finset.le_sup' (fun ψ : AddChar G ℂ ↦ (charAvg X ψ).re) hmem

/-- On a nontrivial finite abelian group `G`, `maxNontrivialCharRe X` is attained at some `χ ≠ 1`.
-/
theorem exists_charAvg_re_eq_maxNontrivialCharRe [Nontrivial G] (X : Finset G) :
    ∃ χ : AddChar G ℂ, χ ≠ 1 ∧ (charAvg X χ).re = maxNontrivialCharRe X := by
  obtain ⟨a, ha⟩ := exists_ne (0 : G)
  obtain ⟨χ₁, hχ₁⟩ := AddChar.exists_apply_ne_zero.mpr ha
  have hne : (Finset.univ.erase (1 : AddChar G ℂ)).Nonempty :=
    ⟨χ₁, Finset.mem_erase.mpr ⟨fun h ↦ hχ₁ (by rw [h]; rfl), Finset.mem_univ χ₁⟩⟩
  rw [maxNontrivialCharRe_def, dite_eq_left hne]
  obtain ⟨χ, hχ, heq⟩ := Finset.exists_mem_eq_sup' hne (fun ψ : AddChar G ℂ ↦ (charAvg X ψ).re)
  exact ⟨χ, (Finset.mem_erase.mp hχ).1, heq.symm⟩

/-- Upper-bound characterization of `maxNontrivialCharRe X` on a nontrivial finite abelian group. -/
theorem maxNontrivialCharRe_le_iff [Nontrivial G] (X : Finset G) (c : ℝ) :
    maxNontrivialCharRe X ≤ c ↔ ∀ χ : AddChar G ℂ, χ ≠ 1 → (charAvg X χ).re ≤ c := by
  obtain ⟨χ₀, hχ₀, _⟩ := exists_charAvg_re_eq_maxNontrivialCharRe X
  have hne : (Finset.univ.erase (1 : AddChar G ℂ)).Nonempty :=
    ⟨χ₀, Finset.mem_erase.mpr ⟨hχ₀, Finset.mem_univ χ₀⟩⟩
  rw [maxNontrivialCharRe_def, dite_eq_left hne, Finset.sup'_le_iff]
  exact ⟨fun h χ hχ ↦ h χ (Finset.mem_erase.mpr ⟨hχ, Finset.mem_univ χ⟩),
    fun h χ hχ ↦ h χ (Finset.mem_erase.mp hχ).1⟩

/-- Strict upper-bound characterization of `maxNontrivialCharRe X` on a nontrivial `G`. -/
theorem maxNontrivialCharRe_lt_iff [Nontrivial G] (X : Finset G) (c : ℝ) :
    maxNontrivialCharRe X < c ↔ ∀ χ : AddChar G ℂ, χ ≠ 1 → (charAvg X χ).re < c := by
  obtain ⟨χ₀, hχ₀, _⟩ := exists_charAvg_re_eq_maxNontrivialCharRe X
  have hne : (Finset.univ.erase (1 : AddChar G ℂ)).Nonempty :=
    ⟨χ₀, Finset.mem_erase.mpr ⟨hχ₀, Finset.mem_univ χ₀⟩⟩
  rw [maxNontrivialCharRe_def, dite_eq_left hne, Finset.sup'_lt_iff]
  exact ⟨fun h χ hχ ↦ h χ (Finset.mem_erase.mpr ⟨hχ, Finset.mem_univ χ⟩),
    fun h χ hχ ↦ h χ (Finset.mem_erase.mp hχ).1⟩

/-- Lower-bound characterization `c ≤ maxNontrivialCharRe X ↔ ∃ χ ≠ 1, c ≤ (charAvg X χ).re`. -/
theorem le_maxNontrivialCharRe_iff [Nontrivial G] (X : Finset G) (c : ℝ) :
    c ≤ maxNontrivialCharRe X ↔ ∃ χ : AddChar G ℂ, χ ≠ 1 ∧ c ≤ (charAvg X χ).re := by
  rw [← not_iff_not, not_le, maxNontrivialCharRe_lt_iff]; push Not; rfl

/-- If `S : Finset G` is nonempty and `maxNontrivialCharRe S < 1`, then `S` generates `G`. -/
theorem addSubgroup_closure_eq_top_of_maxNontrivialCharRe_lt_one {S : Finset G}
    (hS : S.Nonempty) (hlt : maxNontrivialCharRe S < 1) :
    AddSubgroup.closure (S : Set G) = ⊤ := by
  by_contra hne
  obtain ⟨χ, hχ, hχH⟩ := exists_nontrivial_addChar_eq_one_on_addSubgroup hne
  have havg : charAvg S χ = 1 := by
    rw [charAvg_apply, Finset.sum_congr rfl fun s hs ↦ hχH s (AddSubgroup.subset_closure hs),
      Finset.sum_const, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hS.card_pos.ne')
  have hle := le_maxNontrivialCharRe S hχ
  rw [havg, Complex.one_re] at hle; linarith

/-- Finite-group Fourier coefficient $\widehat{f}(\chi) = \frac{1}{|G|} \sum_{x \in G}
f(x)\,\overline{\chi(x)}$ of `f : G → ℝ` at `χ : AddChar G ℂ`. -/
def fourierCoeff (f : G → ℝ) (χ : AddChar G ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x : G, (f x : ℂ) * star (χ x)

lemma fourierCoeff_def (f : G → ℝ) :
    fourierCoeff f = fun χ ↦ (Fintype.card G : ℂ)⁻¹ * ∑ x : G, (f x : ℂ) * star (χ x) := by rfl

@[simp, grind =]
lemma fourierCoeff_apply (f : G → ℝ) (χ : AddChar G ℂ) :
    fourierCoeff f χ = (Fintype.card G : ℂ)⁻¹ * ∑ x : G, (f x : ℂ) * star (χ x) := by rfl

private lemma sum_norm_fourierCoeff_sq (f : G → ℝ) :
    ∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖ ^ 2 =
      (Fintype.card G : ℝ)⁻¹ * ∑ x : G, f x ^ 2 := by
  classical
  apply Complex.ofReal_injective; push_cast
  have hN : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm : ∀ χ : AddChar G ℂ, (‖fourierCoeff f χ‖ : ℂ) ^ 2 =
      ((Fintype.card G : ℂ)⁻¹ * ∑ x : G, (f x : ℂ) * star (χ x)) *
        ((Fintype.card G : ℂ)⁻¹ * ∑ y : G, (f y : ℂ) * χ y) := fun χ ↦ by
    rw [← Complex.mul_conj', fourierCoeff_apply, map_mul, map_inv₀, map_natCast, map_sum]
    congr 2; exact Finset.sum_congr rfl fun y _ ↦ by
      rw [map_mul, Complex.conj_ofReal, ← RCLike.star_def, star_star]
  simp_rw [hterm]
  have hexpand : (∑ χ : AddChar G ℂ,
        ((Fintype.card G : ℂ)⁻¹ * ∑ x : G, (f x : ℂ) * star (χ x)) *
          ((Fintype.card G : ℂ)⁻¹ * ∑ y : G, (f y : ℂ) * χ y)) =
      (Fintype.card G : ℂ)⁻¹ ^ 2 *
        ∑ x : G, ∑ y : G, (f x : ℂ) * (f y : ℂ) * ∑ χ : AddChar G ℂ, χ (y - x) := by
    trans (Fintype.card G : ℂ)⁻¹ ^ 2 *
      ∑ χ : AddChar G ℂ, (∑ x : G, (f x : ℂ) * star (χ x)) * ∑ y : G, (f y : ℂ) * χ y
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · congr 1
      have hprod : ∀ χ : AddChar G ℂ,
          (∑ x : G, (f x : ℂ) * star (χ x)) * (∑ y : G, (f y : ℂ) * χ y) =
            ∑ x : G, ∑ y : G, (f x : ℂ) * (f y : ℂ) * χ (y - x) := fun χ ↦ by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hχ : star (χ x) * χ y = χ (y - x) := by
          rw [RCLike.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, neg_add_eq_sub]
        linear_combination (f x : ℂ) * (f y : ℂ) * hχ
      simp_rw [hprod]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum ..).symm
  rw [hexpand]
  have horth : ∀ x : G, (∑ y : G, (f x : ℂ) * (f y : ℂ) * ∑ χ : AddChar G ℂ, χ (y - x)) =
      (f x : ℂ) ^ 2 * (Fintype.card G : ℂ) := fun x ↦ by
    simp_rw [AddChar.sum_apply_eq_ite, sub_eq_zero]
    have hite : ∀ y : G, (f x : ℂ) * (f y : ℂ) * (if y = x then (Fintype.card G : ℂ) else 0) =
        if y = x then (f x : ℂ) ^ 2 * (Fintype.card G : ℂ) else 0 := fun y ↦ by
      split_ifs with hy <;> [subst hy; skip] <;> ring
    simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [horth, ← Finset.sum_mul]; field_simp [hN]

/-- For any generating set `S` of a nontrivial finite abelian group `G`,
`maxNontrivialCharRe S < 1`. -/
theorem maxNontrivialCharRe_lt_one [Nontrivial G] {S : Finset G}
    (hgen : AddSubgroup.closure (S : Set G) = ⊤) : maxNontrivialCharRe S < 1 := by
  have hS : S.Nonempty := nonempty_of_closure_eq_top hgen
  rw [maxNontrivialCharRe_lt_iff]; intro χ hχ
  have hre_le : ∀ s ∈ S, (χ s).re ≤ 1 := fun s _ ↦
    (Complex.re_le_norm (χ s)).trans_eq (χ.norm_apply s)
  have hle1 : (charAvg S χ).re ≤ 1 := by
    rw [charAvg_re]
    calc (S.card : ℝ)⁻¹ * ∑ s ∈ S, (χ s).re
        ≤ (S.card : ℝ)⁻¹ * ∑ _s ∈ S, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hre_le) (by positivity)
      _ = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hS.card_pos.ne')]
  refine lt_of_le_of_ne hle1 fun heq ↦ hχ ?_
  have hsum0 : ∑ s ∈ S, (1 - (χ s).re) = 0 := by
    have h1 : (S.card : ℝ) * (charAvg S χ).re = ∑ s ∈ S, (χ s).re := by
      rw [charAvg_re, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hS.card_pos.ne')]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← h1, heq, mul_one,
      sub_self]
  have hall_one : ∀ s ∈ S, χ s = 1 := fun s hs ↦ by
    have hre1 : (χ s).re = 1 := by
      linarith [(Finset.sum_eq_zero_iff_of_nonneg fun t ht ↦ sub_nonneg.mpr (hre_le t ht)).mp
        hsum0 s hs]
    have hnsq : Complex.normSq (χ s) = 1 := by
      rw [Complex.normSq_eq_norm_sq, χ.norm_apply s, one_pow]
    rw [Complex.normSq_apply, hre1] at hnsq
    exact Complex.ext hre1 (sq_eq_zero_iff.mp (by linarith))
  let K : AddSubgroup G :=
    { carrier := {g : G | χ g = 1}
      zero_mem' := AddChar.map_zero_eq_one χ
      add_mem' {a b} ha hb := by dsimp at ha hb ⊢; rw [AddChar.map_add_eq_mul, ha, hb, mul_one]
      neg_mem' {a} ha := by dsimp at ha ⊢; rw [AddChar.map_neg_eq_inv, ha, inv_one] }
  have hK : K = ⊤ := top_unique (hgen ▸ (AddSubgroup.closure_le K).mpr fun s hs ↦ hall_one s hs)
  exact AddChar.eq_one_iff.mpr fun g ↦ show g ∈ K from hK.symm ▸ AddSubgroup.mem_top g

end MaxNontrivialCharRe

/-! ### 2. Variance, Dirichlet energy, spectral gap, and relaxation time of Cayley walks -/

section FourierAndSpectral
variable {G : Type*} [Fintype G] [AddCommGroup G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

omit [AddCommGroup G] [DiscreteMeasurableSpace G] in
private lemma uniformOn_univ_real_singleton [MeasurableSingletonClass G] (x : G) :
    (uniformOn (Set.univ : Set G)).real {x} = (Fintype.card G : ℝ)⁻¹ := by
  rw [Measure.real_def, uniformOn_univ, Measure.count_singleton, one_div, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

/-- Fourier Plancherel decomposition of the uniform variance on a finite abelian group. -/
theorem stationaryVar_uniformOn_eq_sum_fourierCoeff (f : G → ℝ) :
    stationaryVar (uniformOn (Set.univ : Set G)) f =
      ∑ χ ∈ Finset.univ.erase (1 : AddChar G ℂ), ‖fourierCoeff f χ‖ ^ 2 := by
  rw [stationaryVar_eq_sub_sq_mean]
  have hinner : stationaryInner (uniformOn (Set.univ : Set G)) f f =
       ∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖ ^ 2 := by
    rw [stationaryInner_self_eq_sum_sq, sum_norm_fourierCoeff_sq]
    simp_rw [uniformOn_univ_real_singleton, ← Finset.mul_sum]
  have hmean : stationaryMean (uniformOn (Set.univ : Set G)) f ^ 2 = ‖fourierCoeff f 1‖ ^ 2 := by
    have hf1 : fourierCoeff f 1 = ((stationaryMean (uniformOn (Set.univ : Set G)) f : ℝ) : ℂ) := by
      rw [fourierCoeff_apply, stationaryMean_def]
      simp_rw [uniformOn_univ_real_singleton, ← Finset.mul_sum]; push_cast
      exact congrArg ((Fintype.card G : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun x _ ↦ by simp)
    rw [hf1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hinner, hmean, ← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : AddChar G ℂ))]; ring

/-- Fourier character decomposition of the Dirichlet energy of `cayleyKernel S` with respect to
the uniform distribution on a finite abelian group. -/
theorem dirichletEnergy_cayleyKernel_eq_sum_fourierCoeff {S : Finset G} (hS : S.Nonempty)
    (f : G → ℝ) :
    (cayleyKernel S).dirichletEnergy (uniformOn (Set.univ : Set G)) f =
      ∑ χ ∈ Finset.univ.erase (1 : AddChar G ℂ),
        ‖fourierCoeff f χ‖ ^ 2 * (1 - (charAvg S χ).re) := by
  rw [(invariant_uniformOn_cayleyKernel S).dirichletEnergy_eq_half_sum_sq_sub]
  have hshift_fc : ∀ (s : G) (χ : AddChar G ℂ),
      fourierCoeff (fun x ↦ f (x + s) - f x) χ = (χ s - 1) * fourierCoeff f χ := fun s χ ↦ by
    simp only [fourierCoeff_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
    have hshift : (∑ x : G, (f (x + s) : ℂ) * star (χ x)) =
        χ s * ∑ y : G, (f y : ℂ) * star (χ y) := by
      rw [Fintype.sum_equiv (Equiv.addRight s) (fun x : G ↦ (f (x + s) : ℂ) * star (χ x))
        (fun y : G ↦ (f y : ℂ) * star (χ (y - s))) (fun x ↦ by simp), Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hχ : star (χ (y - s)) = χ s * star (χ y) := by
        rw [sub_eq_add_neg, AddChar.map_add_eq_mul, RCLike.star_def, map_mul,
          AddChar.map_neg_eq_conj, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
      rw [hχ]; ring
    rw [hshift]; ring
  have hnorm_sub : ∀ (s : G) (χ : AddChar G ℂ), ‖χ s - 1‖ ^ 2 = 2 * (1 - (χ s).re) := fun s χ ↦ by
    have hnsq : Complex.normSq (χ s) = 1 := by
      rw [Complex.normSq_eq_norm_sq, χ.norm_apply s, one_pow]
    rw [Complex.normSq_apply] at hnsq
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]; linarith
  have hs_step : ∀ s : G,
      (1 / 2 : ℝ) * ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, (f (x + s) - f x) ^ 2) =
        ∑ χ ∈ Finset.univ.erase (1 : AddChar G ℂ), ‖fourierCoeff f χ‖ ^ 2 * (1 - (χ s).re) :=
    fun s ↦ by
      rw [← sum_norm_fourierCoeff_sq (fun x ↦ f (x + s) - f x)]
      simp_rw [hshift_fc s, norm_mul, mul_pow, hnorm_sub s]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : AddChar G ℂ))]
      have h1 : ((1 : AddChar G ℂ) s).re = 1 := by simp
      rw [h1, sub_self, mul_zero, zero_mul, add_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hL : (1 / 2 : ℝ) * (∑ x : G, ∑ y : G,
        (uniformOn (Set.univ : Set G)).real {x} * (cayleyKernel S x).real {y} * (f x - f y) ^ 2) =
      (S.card : ℝ)⁻¹ * ∑ s ∈ S,
        ((1 / 2 : ℝ) * ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, (f (x + s) - f x) ^ 2)) := by
    simp_rw [uniformOn_univ_real_singleton]
    have hx : ∀ x : G, (∑ y : G, (Fintype.card G : ℝ)⁻¹ * (cayleyKernel S x).real {y} *
          (f x - f y) ^ 2) =
        (Fintype.card G : ℝ)⁻¹ * ((S.card : ℝ)⁻¹ * ∑ s ∈ S, (f (x + s) - f x) ^ 2) := fun x ↦ by
      rw [← sum_cayleyKernel_real_singleton_mul hS x (fun y ↦ (f y - f x) ^ 2), Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hx, ← Finset.mul_sum]; rw [Finset.sum_comm]; ring
  rw [hL]; simp_rw [hs_step]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [charAvg_re, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  have hd : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  field_simp [hd]

/-- For a generating set `S` of a nontrivial finite abelian group `G`,
`invMinOffDiag (cayleyKernel S) = |S|`. -/
theorem invMinOffDiag_cayleyKernel [Nontrivial G] {S : Finset G}
    (hgen : AddSubgroup.closure (S : Set G) = ⊤) :
    invMinOffDiag (cayleyKernel S) = (S.card : ℝ) := by
  classical
  obtain ⟨s₀, hs₀_mem, hs₀_ne⟩ := exists_mem_ne_zero_of_closure_eq_top hgen
  have hS : S.Nonempty := ⟨s₀, hs₀_mem⟩
  refine le_antisymm ?_ ?_
  · refine invMinOffDiag_le_of_forall (by exact_mod_cast hS.card_pos) fun x y _ hpos ↦ ?_
    rw [cayleyKernel_real_singleton_of_nonempty hS] at hpos ⊢
    by_cases hmem : y - x ∈ S
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, inv_inv]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem] at hpos; exact absurd hpos (lt_irrefl 0)
  · have h0s : (cayleyKernel S 0).real {s₀} = (S.card : ℝ)⁻¹ := by
      simpa only [zero_add] using cayleyKernel_real_singleton_add_of_nonempty hS 0 hs₀_mem
    have hle := inv_le_invMinOffDiag hs₀_ne.symm
      (by rw [h0s]; exact inv_pos.mpr (Nat.cast_pos.mpr hS.card_pos))
    rwa [h0s, inv_inv] at hle

/-- Exact Poincaré spectral gap $\gamma(P_S, \pi) = 1 - \lambda_*(S)$ of `cayleyKernel S` on a
nontrivial finite abelian group `G` with generating set `S`. -/
theorem spectralGap_cayleyKernel [Nontrivial G] {S : Finset G}
    (hgen : AddSubgroup.closure (S : Set G) = ⊤) :
    (cayleyKernel S).spectralGap (uniformOn (Set.univ : Set G)) = 1 - maxNontrivialCharRe S := by
  have hS : S.Nonempty := nonempty_of_closure_eq_top hgen
  let unif : Measure G := uniformOn (Set.univ : Set G)
  have hinv : (cayleyKernel S).Invariant unif := invariant_uniformOn_cayleyKernel S
  obtain ⟨χ₀, hχ₀, hχ₀_re⟩ := exists_charAvg_re_eq_maxNontrivialCharRe S
  let f₀ : G → ℝ := fun x ↦ (χ₀ x).re
  have hfc₀ : ∀ χ : AddChar G ℂ, fourierCoeff f₀ χ =
      (1 / 2 : ℂ) * ((if χ = χ₀ then 1 else 0) + (if χ = χ₀⁻¹ then 1 else 0)) := fun χ ↦ by
    have hf₀_c : ∀ x : G, (f₀ x : ℂ) = (1 / 2 : ℂ) * (χ₀ x + χ₀⁻¹ x) := fun x ↦ by
      rw [AddChar.inv_apply, AddChar.map_neg_eq_conj]; apply Complex.ext <;> simp [f₀]; ring
    rw [fourierCoeff_apply]; simp_rw [hf₀_c]
    have hpt : ∀ (ψ : AddChar G ℂ) (x : G), ψ x * star (χ x) = (ψ * χ⁻¹) x := fun ψ x ↦ by
      rw [RCLike.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.inv_apply, AddChar.mul_eq_add,
        AddChar.add_apply]
    have hsplit : (Fintype.card G : ℂ)⁻¹ *
          (∑ x : G, (1 / 2 : ℂ) * (χ₀ x + χ₀⁻¹ x) * star (χ x)) =
        (1 / 2 : ℂ) * ((Fintype.card G : ℂ)⁻¹ * ∑ x : G, (χ₀ * χ⁻¹) x +
          (Fintype.card G : ℂ)⁻¹ * ∑ x : G, (χ₀⁻¹ * χ⁻¹) x) := by
      calc (Fintype.card G : ℂ)⁻¹ * (∑ x : G, (1 / 2 : ℂ) * (χ₀ x + χ₀⁻¹ x) * star (χ x))
          = (Fintype.card G : ℂ)⁻¹ *
              (∑ x : G, ((1 / 2 : ℂ) * (χ₀ * χ⁻¹) x + (1 / 2 : ℂ) * (χ₀⁻¹ * χ⁻¹) x)) := by
            congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
            have h1 := hpt χ₀ x; have h2 := hpt χ₀⁻¹ x
            linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2
        _ = (1 / 2 : ℂ) * ((Fintype.card G : ℂ)⁻¹ * ∑ x : G, (χ₀ * χ⁻¹) x +
              (Fintype.card G : ℂ)⁻¹ * ∑ x : G, (χ₀⁻¹ * χ⁻¹) x) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    rw [hsplit]
    have hN : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hiff : ∀ ψ : AddChar G ℂ, ψ * χ⁻¹ = 0 ↔ ψ = χ := fun ψ ↦ by
      have hcc : ∀ x : G, χ x * star (χ x) = 1 := fun x ↦ by
        rw [RCLike.star_def, Complex.mul_conj', χ.norm_apply x, Complex.ofReal_one, one_pow]
      refine ⟨fun h0 ↦ DFunLike.ext _ _ fun x ↦ ?_, fun h ↦ DFunLike.ext _ _ fun x ↦ ?_⟩
      · have hx : ψ x * star (χ x) = 1 := by rw [hpt ψ x, h0, AddChar.zero_apply]
        calc ψ x = ψ x * (star (χ x) * χ x) := by rw [mul_comm (star _), hcc x, mul_one]
          _ = (ψ x * star (χ x)) * χ x := (mul_assoc ..).symm
          _ = χ x := by rw [hx, one_mul]
      · rw [← hpt ψ x, h, hcc x, AddChar.zero_apply]
    have horth : ∀ ψ : AddChar G ℂ,
        (Fintype.card G : ℂ)⁻¹ * (∑ x : G, (ψ * χ⁻¹) x) = if χ = ψ then 1 else 0 := fun ψ ↦ by
      classical
      rw [AddChar.sum_eq_ite]
      by_cases h : ψ = χ
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd ((hiff ψ).mpr h) hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd h.symm hn, inv_mul_cancel₀ hN]
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd ((hiff ψ).mp hp) h,
          ite_eq_right_iff.mpr fun hp ↦ absurd hp.symm h, mul_zero]
    rw [horth χ₀, horth χ₀⁻¹]
  have hvar_f₀ : 0 < stationaryVar unif f₀ := by
    rw [stationaryVar_uniformOn_eq_sum_fourierCoeff]
    have hmem₀ : χ₀ ∈ Finset.univ.erase (1 : AddChar G ℂ) :=
      Finset.mem_erase.mpr ⟨hχ₀, Finset.mem_univ χ₀⟩
    have hpos₀ : 0 < ‖fourierCoeff f₀ χ₀‖ ^ 2 := by
      rw [hfc₀ χ₀, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      by_cases hinv₀ : χ₀ = χ₀⁻¹
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hinv₀ h]; norm_num
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hinv₀]; norm_num
    exact hpos₀.trans_le (Finset.single_le_sum
      (f := fun χ : AddChar G ℂ ↦ ‖fourierCoeff f₀ χ‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hmem₀)
  have havg_inv : (charAvg S χ₀⁻¹).re = maxNontrivialCharRe S := by
    have hconj : charAvg S χ₀⁻¹ = conj (charAvg S χ₀) := by
      rw [charAvg_apply, charAvg_apply, map_mul, map_inv₀, map_natCast, map_sum]
      congr 1; exact Finset.sum_congr rfl fun s _ ↦ by
        rw [AddChar.inv_apply, AddChar.map_neg_eq_conj]
    rw [hconj, Complex.conj_re, hχ₀_re]
  have hE_f₀ : (cayleyKernel S).dirichletEnergy unif f₀ =
      (1 - maxNontrivialCharRe S) * stationaryVar unif f₀ := by
    rw [dirichletEnergy_cayleyKernel_eq_sum_fourierCoeff hS,
      stationaryVar_uniformOn_eq_sum_fourierCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    by_cases h1 : χ = χ₀
    · rw [h1, hχ₀_re]; ring
    · by_cases h2 : χ = χ₀⁻¹
      · rw [h2, havg_inv]; ring
      · have hz : fourierCoeff f₀ χ = 0 := by
          rw [hfc₀ χ, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_right_iff.mpr fun h ↦ absurd h h2]; simp
        rw [hz]; simp
  refine le_antisymm ?_ ?_
  · have hp := hinv.isPoincareConstant_spectralGap f₀
    rw [hE_f₀] at hp; exact le_of_mul_le_mul_right hp hvar_f₀
  · rw [hinv.le_spectralGap_iff_isPoincareConstant ⟨f₀, hvar_f₀⟩, isPoincareConstant_iff]; intro f
    rw [stationaryVar_uniformOn_eq_sum_fourierCoeff,
      dirichletEnergy_cayleyKernel_eq_sum_fourierCoeff hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun χ hχ ↦ ?_
    rw [mul_comm (1 - maxNontrivialCharRe S)]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (le_maxNontrivialCharRe S (Finset.mem_erase.mp hχ).1) 1) (sq_nonneg _)

/-- Exact relaxation time $t_{\mathrm{rel}} = (1 - \lambda_*(S))^{-1}$ of `cayleyKernel S` with
respect to the uniform distribution on a nontrivial finite abelian group `G`. -/
theorem relaxationTime_cayleyKernel [Nontrivial G] {S : Finset G}
    (hgen : AddSubgroup.closure (S : Set G) = ⊤) :
    relaxationTime (cayleyKernel S) (uniformOn (Set.univ : Set G)) =
      (1 - maxNontrivialCharRe S)⁻¹ := by
  have : IsIrreducible Measure.count (cayleyKernel S) :=
    isIrreducible_cayleyKernel_of_nontrivial hgen
  rw [relaxationTime_eq_inv_spectralGap (invariant_uniformOn_cayleyKernel S),
    spectralGap_cayleyKernel hgen]

/-- Exact relaxation time $t_{\mathrm{rel}} = (1 - \lambda_*(S))^{-1}$ of `cayleyKernel S` with
respect to `stationaryDist (cayleyKernel S)`. -/
theorem relaxationTime_cayleyKernel_stationaryDist [Nontrivial G] {S : Finset G}
    (hgen : AddSubgroup.closure (S : Set G) = ⊤) [IsIrreducible Measure.count (cayleyKernel S)] :
    relaxationTime (cayleyKernel S) (stationaryDist (cayleyKernel S)) =
      (1 - maxNontrivialCharRe S)⁻¹ := by
  rw [stationaryDist_cayleyKernel, relaxationTime_cayleyKernel hgen]

end FourierAndSpectral

/-! ### 3. Translation invariance of `directedDist` and `returnPathBound` on Cayley graphs -/

private lemma map_finset_sum_measure {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (μ : ι → Measure α) {f : α → β} (hf : Measurable f) :
    (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Measure.map_add _ _ hf, ih, Finset.sum_insert ha]

section CayleyDirectedDist
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

private lemma cayleyKernel_pow_add_eq_map (S : Finset G) (k : ℕ) (x g : G) :
    (cayleyKernel S ^ k) (x + g) = ((cayleyKernel S ^ k) x).map (· + g) := by
  have hm : Measurable (fun z : G ↦ z + g) := .of_discrete
  have hstep : ∀ z : G, cayleyKernel S (z + g) = (cayleyKernel S z).map (· + g) := fun z ↦ by
    by_cases hS : S.Nonempty
    · rw [cayleyKernel_apply_of_nonempty hS, cayleyKernel_apply_of_nonempty hS,
        Measure.map_smul _ hm.aemeasurable, map_finset_sum_measure _ _ hm]
      congr 1; exact Finset.sum_congr rfl fun s _ ↦ by
        rw [Measure.map_dirac' hm, add_right_comm z g s]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, cayleyKernel_empty, Kernel.id_apply,
        Kernel.id_apply, Measure.map_dirac' hm]
  induction k generalizing x with
  | zero =>
    rw [show (cayleyKernel S ^ 0 : Kernel G G) = Kernel.id from rfl, Kernel.id_apply,
      Kernel.id_apply, Measure.map_dirac' hm]
  | succ k ih =>
    rw [Nat.add_comm k 1, Kernel.pow_add, pow_one, Kernel.comp_apply, Kernel.comp_apply,
      ih x, Measure.bind_map hm.aemeasurable (Kernel.aemeasurable _),
      Measure.map_bind (Kernel.aemeasurable _) hm.aemeasurable]
    exact Measure.bind_congr_right (Filter.Eventually.of_forall hstep)

/-- Right-translation invariance of `directedDist (cayleyKernel S)`. -/
theorem directedDist_cayleyKernel_add (S : Finset G) (x y g : G) :
    directedDist (cayleyKernel S) (x + g) (y + g) = directedDist (cayleyKernel S) x y := by
  rw [directedDist_def, directedDist_def]; congr 1; ext k
  have hpre : (fun z : G ↦ z + g) ⁻¹' ({y + g} : Set G) = {y} := by ext z; simp
  simp only [Set.mem_ofPred_eq, Measure.real_def, cayleyKernel_pow_add_eq_map S k x g,
    Measure.map_apply (.of_discrete : Measurable fun z : G ↦ z + g) (measurableSet_singleton _),
    hpre]

/-- Reduction of `directedDist (cayleyKernel S) x y` to distance from `0` to `y - x`. -/
theorem directedDist_cayleyKernel_eq_zero_sub (S : Finset G) (x y : G) :
    directedDist (cayleyKernel S) x y = directedDist (cayleyKernel S) 0 (y - x) := by
  simpa only [add_neg_cancel, sub_eq_add_neg] using (directedDist_cayleyKernel_add S x y (-x)).symm

private lemma directedDist_cayleyKernel_eq_one_iff [DecidableEq G] (S : Finset G) (x y : G) :
    directedDist (cayleyKernel S) x y = 1 ↔ y - x ∈ S.erase 0 := by
  rw [directedDist_eq_one_iff, Finset.mem_erase]
  by_cases hS : S.Nonempty
  · rw [cayleyKernel_real_singleton_of_nonempty hS]
    refine ⟨fun ⟨hne, hpos⟩ ↦ ⟨sub_ne_zero.mpr hne.symm, ?_⟩, fun ⟨hne, hmem⟩ ↦ ?_⟩
    · by_contra hnm; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnm] at hpos; exact lt_irrefl 0 hpos
    · refine ⟨fun hxy ↦ hne (by rw [hxy, sub_self]), ?_⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
      exact inv_pos.mpr (Nat.cast_pos.mpr hS.card_pos)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, cayleyKernel_empty]
    refine ⟨fun ⟨hne, hpos⟩ ↦ ?_, fun ⟨_, h⟩ ↦ absurd h (Finset.notMem_empty _)⟩
    rw [Kernel.id_apply, Measure.real_def, Measure.dirac_apply' _ (measurableSet_singleton y),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne), ENNReal.toReal_zero] at hpos
    exact absurd hpos (lt_irrefl 0)

private lemma directedDist_cayleyKernel_le_two_of_add {S : Finset G} {a b y : G}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a + b = y) :
    directedDist (cayleyKernel S) 0 y ≤ 2 := by
  have hS : S.Nonempty := ⟨a, ha⟩
  have hp := prod_apply_le_pow_real_singleton (cayleyKernel S) (ℓ := 2) ![0, a, y]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
    Fin.last] at hp
  have h0a : (cayleyKernel S 0).real {a} = (S.card : ℝ)⁻¹ := by
    simpa only [zero_add] using cayleyKernel_real_singleton_add_of_nonempty hS 0 ha
  have hay : (cayleyKernel S a).real {y} = (S.card : ℝ)⁻¹ := by
    rw [← hab]; exact cayleyKernel_real_singleton_add_of_nonempty hS a hb
  have hc : (0 : ℝ) < (S.card : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hS.card_pos)
  exact directedDist_le_of_pow_pos ((mul_pos hc hc).trans_le (by simpa [h0a, hay] using hp))

end CayleyDirectedDist

section CayleyReturnPathBound
variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [MeasurableSpace G]
  [DiscreteMeasurableSpace G]

/-- Exact formula $k_{(G, P_S)} = \max_{s \in S \setminus \{0\}} d_{P_S}(0 \to -s)$ for
`cayleyKernel S`. -/
theorem returnPathBound_cayleyKernel (S : Finset G) :
    returnPathBound (cayleyKernel S) =
      (S.erase 0).sup (fun s ↦ directedDist (cayleyKernel S) 0 (-s)) := by
  refine le_antisymm ?_ ?_
  · rw [returnPathBound_def]; refine Finset.sup_le fun p hp ↦ ?_
    have hmem : p.2 - p.1 ∈ S.erase 0 :=
      (directedDist_cayleyKernel_eq_one_iff S p.1 p.2).mp (Finset.mem_filter.mp hp).2
    rw [directedDist_cayleyKernel_eq_zero_sub S p.2 p.1, ← neg_sub]
    exact Finset.le_sup (f := fun s : G ↦ directedDist (cayleyKernel S) 0 (-s)) hmem
  · refine Finset.sup_le fun s hs ↦ ?_
    have h0s : directedDist (cayleyKernel S) 0 s = 1 :=
      (directedDist_cayleyKernel_eq_one_iff S 0 s).mpr (by rwa [sub_zero])
    have hs0 : directedDist (cayleyKernel S) s 0 = directedDist (cayleyKernel S) 0 (-s) := by
      rw [directedDist_cayleyKernel_eq_zero_sub S s 0, zero_sub]
    exact hs0 ▸ directedDist_symm_le_returnPathBound h0s

/-- For a generating set `S` of a nontrivial finite additive abelian group `G`,
`returnPathBound (cayleyKernel S) = 1 ↔ S = -S`. -/
theorem returnPathBound_cayleyKernel_eq_one_iff [Nontrivial G] {S : Finset G}
    (hgen : AddSubgroup.closure (S : Set G) = ⊤) :
    returnPathBound (cayleyKernel S) = 1 ↔ S = -S := by
  have hS0 : (S.erase 0).Nonempty := erase_zero_nonempty_of_closure_eq_top hgen
  have : IsIrreducible Measure.count (cayleyKernel S) :=
    isIrreducible_cayleyKernel_of_nontrivial hgen
  constructor
  · intro hk
    have hsub : -S ⊆ S := by
      intro x hx; obtain ⟨s, hs_mem, rfl⟩ := Finset.mem_neg.mp hx
      by_cases hs0 : s = 0
      · simpa [hs0] using hs_mem
      · have hle : directedDist (cayleyKernel S) 0 (-s) ≤ 1 := by
          rw [← hk, returnPathBound_cayleyKernel]
          exact Finset.le_sup (f := fun t : G ↦ directedDist (cayleyKernel S) 0 (-t))
            (Finset.mem_erase.mpr ⟨hs0, hs_mem⟩)
        have hpos : 0 < directedDist (cayleyKernel S) 0 (-s) :=
          (directedDist_pos_iff_ne (cayleyKernel S) 0 (-s)).mpr (Ne.symm (neg_ne_zero.mpr hs0))
        have hmem := (directedDist_cayleyKernel_eq_one_iff S 0 (-s)).mp (by omega)
        rw [sub_zero] at hmem; exact (Finset.mem_erase.mp hmem).2
    exact (Finset.eq_of_subset_of_card_le hsub (Finset.card_neg S).ge).symm
  · intro hsymm; rw [returnPathBound_cayleyKernel]
    have hconst : ∀ s ∈ S.erase 0, directedDist (cayleyKernel S) 0 (-s) = 1 := fun s hs ↦ by
      obtain ⟨hs0, hs_mem⟩ := Finset.mem_erase.mp hs
      have hneg_mem : -s ∈ S := by rw [hsymm]; exact Finset.neg_mem_neg hs_mem
      exact (directedDist_cayleyKernel_eq_one_iff S 0 (-s)).mpr
        (by rw [sub_zero]; exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hs0, hneg_mem⟩)
    rw [Finset.sup_congr rfl hconst, Finset.sup_const hS0]

end CayleyReturnPathBound

/-! ### 4. Asymmetric generating-set witness on $\mathbb{Z}/12\mathbb{Z}$ and exponent-$3$ groups -/

section ZMod12Example

/-- Asymmetric generating set $S = \{1, 4, 7\}$ of $\mathbb{Z}/12\mathbb{Z}$. -/
def zmod12AsymGenSet : Finset (ZMod 12) := {1, 4, 7}

lemma zmod12AsymGenSet_def : zmod12AsymGenSet = ({1, 4, 7} : Finset (ZMod 12)) := by rfl

/-- The generating set `{1, 4, 7}` of `ZMod 12` is not symmetric (`S ≠ -S`). -/
theorem zmod12AsymGenSet_ne_neg : zmod12AsymGenSet ≠ -zmod12AsymGenSet := by
  rw [zmod12AsymGenSet_def]; decide

/-- The subset `{1, 4, 7}` generates the additive group `ZMod 12` (since `1 ∈ {1, 4, 7}`). -/
theorem addSubgroup_closure_zmod12AsymGenSet :
    AddSubgroup.closure (zmod12AsymGenSet : Set (ZMod 12)) = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have h1 : (1 : ZMod 12) ∈ AddSubgroup.closure (zmod12AsymGenSet : Set (ZMod 12)) :=
    AddSubgroup.subset_closure (by rw [zmod12AsymGenSet_def]; simp)
  simpa using AddSubgroup.nsmul_mem _ h1 x.val

/-- Counting-measure irreducibility of `cayleyKernel zmod12AsymGenSet` on `ZMod 12`. -/
instance instIsIrreducibleCayleyKernelZMod12 :
    IsIrreducible Measure.count (cayleyKernel zmod12AsymGenSet) :=
  have : Nontrivial (ZMod 12) := ⟨0, 1, by decide⟩
  isIrreducible_cayleyKernel_of_nontrivial addSubgroup_closure_zmod12AsymGenSet

/-- Every generator `s ∈ {1, 4, 7}` in `ZMod 12` has return distance `d(0 → -s) = 2`. -/
theorem directedDist_cayleyKernel_zmod12AsymGenSet_neg {s : ZMod 12}
    (hs : s ∈ zmod12AsymGenSet) :
    directedDist (cayleyKernel zmod12AsymGenSet) 0 (-s) = 2 := by
  have hfacts : -s ≠ 0 ∧ -s ∉ zmod12AsymGenSet ∧
      ∃ a ∈ zmod12AsymGenSet, ∃ b ∈ zmod12AsymGenSet, a + b = -s := by
    revert s; rw [zmod12AsymGenSet_def]; decide
  obtain ⟨hne0, hnotMem, a, ha, b, hb, hab⟩ := hfacts
  have hpos : 0 < directedDist (cayleyKernel zmod12AsymGenSet) 0 (-s) :=
    (directedDist_pos_iff_ne (cayleyKernel zmod12AsymGenSet) 0 (-s)).mpr hne0.symm
  have hne1 : directedDist (cayleyKernel zmod12AsymGenSet) 0 (-s) ≠ 1 := fun h1 ↦ by
    have hm := (directedDist_cayleyKernel_eq_one_iff zmod12AsymGenSet 0 (-s)).mp h1
    rw [sub_zero] at hm; exact hnotMem (Finset.mem_erase.mp hm).2
  have hle2 := directedDist_cayleyKernel_le_two_of_add ha hb hab
  omega

/-- The return-path asymmetry bound of `cayleyKernel zmod12AsymGenSet` on `ZMod 12` equals `2`. -/
theorem returnPathBound_cayleyKernel_zmod12AsymGenSet :
    returnPathBound (cayleyKernel zmod12AsymGenSet) = 2 := by
  rw [returnPathBound_cayleyKernel]
  have herase : zmod12AsymGenSet.erase 0 = zmod12AsymGenSet := by
    rw [zmod12AsymGenSet_def]; decide
  have hS : zmod12AsymGenSet.Nonempty := ⟨1, by rw [zmod12AsymGenSet_def]; simp⟩
  rw [herase, Finset.sup_congr rfl fun s hs ↦ directedDist_cayleyKernel_zmod12AsymGenSet_neg hs,
    Finset.sup_const hS]

end ZMod12Example

section ExponentThreeBound

private lemma nontrivial_pi_zmod_three {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (Fin d → ZMod 3) := by
  refine ⟨0, fun _ ↦ 1, fun h ↦ ?_⟩
  have h0 : (0 : ZMod 3) = 1 := congrFun h ⟨0, by omega⟩
  exact absurd h0 (by decide)

/-- For every subset `S` of $(\mathbb{Z}/3\mathbb{Z})^d$, `returnPathBound (cayleyKernel S) ≤ 2`. -/
theorem returnPathBound_cayleyKernel_zmodThree_le_two {d : ℕ} (S : Finset (Fin d → ZMod 3)) :
    returnPathBound (cayleyKernel S) ≤ 2 := by
  rw [returnPathBound_cayleyKernel]; refine Finset.sup_le fun s hs ↦ ?_
  have hs_mem : s ∈ S := (Finset.mem_erase.mp hs).2
  have hss : s + s = -s := by ext i; change s i + s i = -s i; generalize s i = a; revert a; decide
  exact directedDist_cayleyKernel_le_two_of_add hs_mem hs_mem hss

/-- For any generating set `S` of $(\mathbb{Z}/3\mathbb{Z})^d$ ($d \ge 1$),
`returnPathBound (cayleyKernel S) = 2 ↔ S ≠ -S`. -/
theorem returnPathBound_cayleyKernel_zmodThree_eq_two_iff {d : ℕ} (hd : 1 ≤ d)
    {S : Finset (Fin d → ZMod 3)}
    (hgen : AddSubgroup.closure (S : Set (Fin d → ZMod 3)) = ⊤) :
    returnPathBound (cayleyKernel S) = 2 ↔ S ≠ -S := by
  have : Nontrivial (Fin d → ZMod 3) := nontrivial_pi_zmod_three hd
  have : IsIrreducible Measure.count (cayleyKernel S) :=
    isIrreducible_cayleyKernel_of_nontrivial hgen
  have h1 : 1 ≤ returnPathBound (cayleyKernel S) := one_le_returnPathBound (cayleyKernel S)
  have h2 : returnPathBound (cayleyKernel S) ≤ 2 :=
    returnPathBound_cayleyKernel_zmodThree_le_two S
  rw [← not_iff_not, not_not, ← returnPathBound_cayleyKernel_eq_one_iff hgen]
  omega

/-- For any generating set `S` of $(\mathbb{Z}/3\mathbb{Z})^d$ ($d \ge 1$), the return-path
asymmetry bound satisfies $k_{(G, P_S)} \le 2$, with equality if and only if $S \ne -S$. -/
theorem returnPathBound_cayleyKernel_zmodThree {d : ℕ} (hd : 1 ≤ d)
    {S : Finset (Fin d → ZMod 3)}
    (hgen : AddSubgroup.closure (S : Set (Fin d → ZMod 3)) = ⊤) :
    returnPathBound (cayleyKernel S) ≤ 2 ∧
      (returnPathBound (cayleyKernel S) = 2 ↔ S ≠ -S) :=
  ⟨returnPathBound_cayleyKernel_zmodThree_le_two S,
    returnPathBound_cayleyKernel_zmodThree_eq_two_iff hd hgen⟩

end ExponentThreeBound

end Papers.arxiv_2609_28518

end
