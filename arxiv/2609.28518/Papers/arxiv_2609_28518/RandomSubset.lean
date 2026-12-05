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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2609_28518.CayleySpectral
public import Papers.arxiv_2609_28518.Cutoff
import PaperLib.Probability.Concentration.Serfling
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Probability.ProductMeasure

/-!
# Random Cayley Generating Subsets and Cutoff on $(\mathbb{Z}/3\mathbb{Z})^d$

Formalizes Section 3.2 (Lemma 3.6 and Theorem 3.7) of Okamura's paper on cutoff without symmetric
support, together with a canonical common-probability-space existence witness via
`MeasureTheory.Measure.infinitePi`:

1. **Spectral expander tail bound** (`uniformOn_powersetCard_maxNontrivialCharRe_le`,
   `hasLaw_maxNontrivialCharRe_ge_le`): via Serfling's concentration inequality for sampling
   without replacement and Pontryagin character counting.
2. **Asymmetry tail bound** (`uniformOn_powersetCard_eq_neg_le`, `hasLaw_eq_neg_le`): elementary
   double-counting upper bound for $\mathbb{P}(X = -X)$ when $G$ has no nonzero elements of order
   $2$.
3. **Random Cayley walks on $(\mathbb{Z}/3\mathbb{Z})^d$** (`z3dGoodEvent`, `z3dRandom_part1`,
   `z3dRandom_part2`): high-probability generation, asymmetry, $k = 2$, $\Delta = m_d$, relaxation
   time $\le (1 - \rho)^{-1}$, non-negative Bakry–Émery curvature, and almost-sure mixing cutoff
   via Borel–Cantelli and the Moore-bound sufficiency criterion.
4. **Canonical common probability space** (`exists_z3d_ceil_le_three_pow_sub_one`,
   `exists_z3dRandomSubset_law`, `exists_z3dRandomSubset_cutoff`): unconditional realization on
   $\prod_{d} \mathcal{P}(\mathbb{F}_3^d)$ via `Measure.infinitePi`.

## Main declarations

* `Papers.arxiv_2609_28518.uniformOn_powersetCard_maxNontrivialCharRe_le`,
  `Papers.arxiv_2609_28518.hasLaw_maxNontrivialCharRe_ge_le`.
* `Papers.arxiv_2609_28518.uniformOn_powersetCard_eq_neg_le`,
  `Papers.arxiv_2609_28518.hasLaw_eq_neg_le`.
* `Papers.arxiv_2609_28518.z3dExponentRate_pos`,
  `Papers.arxiv_2609_28518.z3dGoodEvent`,
  `Papers.arxiv_2609_28518.z3dGoodEvent_measureReal_ge`,
  `Papers.arxiv_2609_28518.z3dGoodEvent_props`,
  `Papers.arxiv_2609_28518.z3dRandom_part1`,
  `Papers.arxiv_2609_28518.z3dRandom_part2`.
* `Papers.arxiv_2609_28518.exists_z3d_ceil_le_three_pow_sub_one`,
  `Papers.arxiv_2609_28518.exists_z3dRandomSubset_law`,
  `Papers.arxiv_2609_28518.exists_z3dRandomSubset_cutoff`.

## Source correspondence

* `cutoff_asym_arXiv-v1.tex`, Section 3.2
  (`\label{subsec:random}`, lines 1163–1248):
  * `\label{lem:random-subset}` (1): `uniformOn_powersetCard_maxNontrivialCharRe_le`,
    `hasLaw_maxNontrivialCharRe_ge_le`.
  * `\label{lem:random-subset}` (2): `uniformOn_powersetCard_eq_neg_le`, `hasLaw_eq_neg_le`.
  * `\label{thm:z3d-random}` (1)–(2): `z3dExponentRate_pos`, `z3dGoodEvent`,
    `z3dGoodEvent_measureReal_ge`, `z3dGoodEvent_props`, `z3dRandom_part1`, `z3dRandom_part2`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_28518

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Filter Set Finset
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Pointwise

/-! ### 1. Spectral expander tail bound (`lem:random-subset` (1)) -/

section RandomSubsetSpectral

private lemma sum_erase_zero_char_re {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {χ : AddChar G ℂ} (hχ : χ ≠ 1) :
    ∑ x ∈ (Finset.univ : Finset G).erase 0, (χ x).re = -1 := by
  have hχ0 : χ ≠ 0 := by rwa [← AddChar.one_eq_zero]
  have hsum : ∑ x : G, χ x = 0 := by
    rw [AddChar.sum_eq_ite χ, ite_eq_right_iff.mpr fun h ↦ absurd h hχ0]
  have hsplit : χ 0 + ∑ x ∈ (Finset.univ : Finset G).erase 0, χ x = 0 := by
    rwa [Finset.add_sum_erase Finset.univ (fun x : G ↦ χ x) (Finset.mem_univ 0)]
  have herase : ∑ x ∈ (Finset.univ : Finset G).erase 0, χ x = -1 := by
    rw [AddChar.map_zero_eq_one] at hsplit
    exact eq_neg_of_add_eq_zero_right hsplit
  have hre := congrArg Complex.re herase
  rwa [Complex.re_sum, Complex.neg_re, Complex.one_re] at hre

private lemma serfling_charRe_bound {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    [MeasurableSpace (Finset G)] [MeasurableSingletonClass (Finset G)]
    {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ Fintype.card G - 1)
    {ρ : ℝ} (hρ : 0 < ρ) {χ : AddChar G ℂ} (hχ : χ ≠ 1) :
    (uniformOn (((Finset.univ : Finset G).erase 0).powersetCard m : Set (Finset G))).real
        {X : Finset G | ρ ≤ (charAvg X χ).re} ≤
      Real.exp (-(m : ℝ) * ρ ^ 2 / 2) := by
  let A : Finset G := (Finset.univ : Finset G).erase 0
  have hA_card : #A = Fintype.card G - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by
    exact_mod_cast (by omega : 0 < #A)
  have hmA : m ≤ #A := hA_card ▸ hmN
  let x : G → ℝ := fun u ↦ (χ u).re
  have hx : ∀ u ∈ A, (-1 : ℝ) ≤ x u ∧ x u ≤ 1 := fun u _ ↦ by
    have hnorm : |x u| ≤ 1 := (Complex.abs_re_le_norm (χ u)).trans_eq (χ.norm_apply u)
    exact abs_le.mp hnorm
  let μ_χ : ℝ := (∑ u ∈ A, x u) / (#A : ℝ)
  have hμ_eq : μ_χ = -((#A : ℝ)⁻¹) := by
    dsimp only [μ_χ, x]
    rw [sum_erase_zero_char_re hχ, neg_div, one_div]
  have hμ_neg : μ_χ < 0 := by rw [hμ_eq]; exact neg_lt_zero.mpr (inv_pos.mpr hA_pos)
  let r : ℝ := (m : ℝ) * (ρ - μ_χ)
  have hr_nn : 0 ≤ r := by
    have : 0 ≤ ρ - μ_χ := by linarith
    exact mul_nonneg (Nat.cast_nonneg m) this
  let S_dom : Finset (Finset G) := A.powersetCard m
  have hinter : (S_dom : Set (Finset G)) ∩ {X : Finset G | ρ ≤ (charAvg X χ).re} =
      (S_dom : Set (Finset G)) ∩ {X : Finset G | r ≤ (∑ u ∈ X, x u) - (m : ℝ) * μ_χ} := by
    ext X
    simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_ofPred_eq, S_dom]
    refine and_congr_right fun hX ↦ ?_
    have hcardX : X.card = m := (Finset.mem_powersetCard.mp hX).2
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    rw [charAvg_re, hcardX]
    constructor <;> intro h
    · have h1 : (m : ℝ) * ρ ≤ ∑ u ∈ X, x u := by
        have := mul_le_mul_of_nonneg_left h hm_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at this
      dsimp only [r]; linarith
    · have h1 : (m : ℝ) * ρ ≤ ∑ u ∈ X, x u := by dsimp only [r] at h; linarith
      calc ρ = (m : ℝ)⁻¹ * ((m : ℝ) * ρ) := by field_simp [hm_pos.ne']
        _ ≤ (m : ℝ)⁻¹ * ∑ u ∈ X, x u := mul_le_mul_of_nonneg_left h1 (by positivity)
  have heq_set : (uniformOn (S_dom : Set (Finset G))).real
        {X : Finset G | ρ ≤ (charAvg X χ).re} =
      (uniformOn (S_dom : Set (Finset G))).real
        {X : Finset G | r ≤ (∑ u ∈ X, x u) - (m : ℝ) * μ_χ} := by
    rw [Measure.real_def, Measure.real_def, ← uniformOn_inter_self S_dom.finite_toSet, hinter,
      uniformOn_inter_self S_dom.finite_toSet]
  rw [heq_set]
  have hserf := ProbabilityTheory.powersetCard_serfling_upper_tail
    (A := A) hm1 hmA (x := x) (a := -1) (b := 1) (by norm_num) hx hr_nn
  refine hserf.trans (Real.exp_le_exp.mpr ?_)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hmA_real : (m : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hmA
  have h1_le_m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hfac_pos : 0 < 1 - ((m : ℝ) - 1) / (#A : ℝ) := by
    rw [sub_pos, div_lt_one hA_pos]
    linarith
  have hfac_le : 1 - ((m : ℝ) - 1) / (#A : ℝ) ≤ 1 := by
    rw [sub_le_self_iff]
    exact div_nonneg (sub_nonneg.mpr h1_le_m) hA_pos.le
  have hden_pos : 0 < (m : ℝ) * (1 - (-1 : ℝ)) ^ 2 * (1 - ((m : ℝ) - 1) / (#A : ℝ)) := by
    positivity
  have hden_le : (m : ℝ) * (1 - (-1 : ℝ)) ^ 2 * (1 - ((m : ℝ) - 1) / (#A : ℝ)) ≤ 4 * (m : ℝ) := by
    calc (m : ℝ) * (1 - (-1 : ℝ)) ^ 2 * (1 - ((m : ℝ) - 1) / (#A : ℝ))
        = (4 * (m : ℝ)) * (1 - ((m : ℝ) - 1) / (#A : ℝ)) := by ring
      _ ≤ (4 * (m : ℝ)) * 1 := mul_le_mul_of_nonneg_left hfac_le (by positivity)
      _ = 4 * (m : ℝ) := mul_one _
  have hr_ge : (m : ℝ) * ρ ≤ r := by dsimp only [r]; nlinarith
  have hsq : ((m : ℝ) * ρ) ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hm_pos.le hρ.le) hr_ge 2
  calc -2 * r ^ 2 / ((m : ℝ) * (1 - (-1 : ℝ)) ^ 2 * (1 - ((m : ℝ) - 1) / (#A : ℝ)))
      = -(2 * r ^ 2 / ((m : ℝ) * (1 - (-1 : ℝ)) ^ 2 * (1 - ((m : ℝ) - 1) / (#A : ℝ)))) := by
        ring
    _ ≤ -(2 * r ^ 2 / (4 * (m : ℝ))) :=
        neg_le_neg (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le)
    _ ≤ -(2 * ((m : ℝ) * ρ) ^ 2 / (4 * (m : ℝ))) :=
        neg_le_neg (div_le_div_of_nonneg_right (by linarith) (by positivity))
    _ = -(m : ℝ) * ρ ^ 2 / 2 := by
        field_simp [hm_pos.ne']; ring

/-- Spectral expander tail bound (`\label{lem:random-subset}` (1)): for a uniformly random
`m`-element subset `X` of `G \ {0}`, `ℙ(λ_*(X) ≥ ρ) ≤ (|G| - 1) * exp (-m * ρ^2 / 2)`. -/
theorem uniformOn_powersetCard_maxNontrivialCharRe_le
    {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    [MeasurableSpace (Finset G)] [MeasurableSingletonClass (Finset G)]
    (hG : 2 ≤ Fintype.card G) {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ Fintype.card G - 1)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (uniformOn (((Finset.univ : Finset G).erase 0).powersetCard m : Set (Finset G))).real
        {X : Finset G | ρ ≤ maxNontrivialCharRe X} ≤
      ((Fintype.card G : ℝ) - 1) * Real.exp (-(m : ℝ) * ρ ^ 2 / 2) := by
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let C_nt : Finset (AddChar G ℂ) := Finset.univ.erase (1 : AddChar G ℂ)
  have hunion : {X : Finset G | ρ ≤ maxNontrivialCharRe X} =
      ⋃ χ ∈ C_nt, {X : Finset G | ρ ≤ (charAvg X χ).re} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true,
      exists_prop, C_nt]
    exact le_maxNontrivialCharRe_iff X ρ
  rw [hunion]
  refine (measureReal_biUnion_finset_le C_nt _).trans ?_
  have hsum : ∑ χ ∈ C_nt,
        (uniformOn (((Finset.univ : Finset G).erase 0).powersetCard m : Set (Finset G))).real
          {X : Finset G | ρ ≤ (charAvg X χ).re} ≤
      ∑ _χ ∈ C_nt, Real.exp (-(m : ℝ) * ρ ^ 2 / 2) :=
    Finset.sum_le_sum fun χ hχ ↦
      serfling_charRe_bound hm1 hmN hρ (Finset.mem_erase.mp hχ).1
  refine hsum.trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_nt : #C_nt = Fintype.card G - 1 := by
    dsimp only [C_nt]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, AddChar.card_eq]
  rw [hcard_nt, Nat.cast_sub (by omega), Nat.cast_one]

/-- Pushforward version of `uniformOn_powersetCard_maxNontrivialCharRe_le` along `HasLaw`. -/
theorem hasLaw_maxNontrivialCharRe_ge_le
    {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype G] [DecidableEq G] [AddCommGroup G]
    [MeasurableSpace (Finset G)] [MeasurableSingletonClass (Finset G)]
    {S : Ω → Finset G} {m : ℕ}
    (hS : HasLaw S
      (uniformOn (((Finset.univ : Finset G).erase 0).powersetCard m : Set (Finset G))) μ)
    (hG : 2 ≤ Fintype.card G) (hm1 : 1 ≤ m) (hmN : m ≤ Fintype.card G - 1)
    {ρ : ℝ} (hρ : 0 < ρ) :
    μ.real {ω : Ω | ρ ≤ maxNontrivialCharRe (S ω)} ≤
      ((Fintype.card G : ℝ) - 1) * Real.exp (-(m : ℝ) * ρ ^ 2 / 2) := by
  have heq : μ.real {ω : Ω | ρ ≤ maxNontrivialCharRe (S ω)} =
      (uniformOn (((Finset.univ : Finset G).erase 0).powersetCard m : Set (Finset G))).real
        {X : Finset G | ρ ≤ maxNontrivialCharRe X} := by
    have hmeas : MeasurableSet {X : Finset G | ρ ≤ maxNontrivialCharRe X} :=
      (Set.toFinite _).measurableSet
    change μ.real (S ⁻¹' {X : Finset G | ρ ≤ maxNontrivialCharRe X}) = _
    rw [← hS.map_eq, Measure.real_def, Measure.real_def,
      Measure.map_apply_of_aemeasurable hS.aemeasurable hmeas]
  rw [heq]
  exact uniformOn_powersetCard_maxNontrivialCharRe_le hG hm1 hmN hρ

end RandomSubsetSpectral

/-! ### 2. Asymmetry tail bound (`lem:random-subset` (2)) -/

section RandomSubsetSymmetry

private lemma three_le_card_of_neg_ne {G : Type*} [Fintype G] [AddCommGroup G]
    (hG : 2 ≤ Fintype.card G) (hninv : ∀ g : G, g ≠ 0 → -g ≠ g) :
    3 ≤ Fintype.card G := by
  classical
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  have hneg_ne_g : -g ≠ g := hninv g hg
  have hneg_ne_0 : -g ≠ 0 := neg_ne_zero.mpr hg
  have hcard3 : ({0, g, -g} : Finset G).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hneg_ne_g.symm]
    · simp [hg.symm, hneg_ne_0.symm]
  exact hcard3 ▸ Finset.card_le_univ ({0, g, -g} : Finset G)

private lemma choose_double_count_nat {N m : ℕ} (hN : 3 ≤ N) (hm2 : 2 ≤ m) :
    (N - 1) * (N - 2) * (N - 3).choose (m - 2) = m * (m - 1) * (N - 1).choose m := by
  have h1 : (N - 1) * (N - 2).choose (m - 1) = m * (N - 1).choose m := by
    have h := Nat.add_one_mul_choose_eq (N - 2) (m - 1)
    rw [show N - 2 + 1 = N - 1 by omega, show m - 1 + 1 = m by omega] at h
    linarith
  have h2 : (N - 2) * (N - 3).choose (m - 2) = (m - 1) * (N - 2).choose (m - 1) := by
    have h := Nat.add_one_mul_choose_eq (N - 3) (m - 2)
    rw [show N - 3 + 1 = N - 2 by omega, show m - 2 + 1 = m - 1 by omega] at h
    linarith
  calc (N - 1) * (N - 2) * (N - 3).choose (m - 2)
      = (N - 1) * ((N - 2) * (N - 3).choose (m - 2)) := by ring
    _ = (N - 1) * ((m - 1) * (N - 2).choose (m - 1)) := by rw [h2]
    _ = (m - 1) * ((N - 1) * (N - 2).choose (m - 1)) := by ring
    _ = (m - 1) * (m * (N - 1).choose m) := by rw [h1]
    _ = m * (m - 1) * (N - 1).choose m := by ring

/-- Asymmetry tail bound (`\label{lem:random-subset}` (2)): when `G` has no nonzero element of
order `2`, `ℙ(X = -X) ≤ (m - 1) / (|G| - 2)`. -/
theorem uniformOn_powersetCard_eq_neg_le
    {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    [MeasurableSpace (Finset G)] [MeasurableSingletonClass (Finset G)]
    (hG : 2 ≤ Fintype.card G) {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ Fintype.card G - 1)
    (hninv : ∀ g : G, g ≠ 0 → -g ≠ g) :
    (uniformOn (((Finset.univ : Finset G).erase 0).powersetCard m : Set (Finset G))).real
        {X : Finset G | X = -X} ≤
      ((m : ℝ) - 1) / ((Fintype.card G : ℝ) - 2) := by
  let N : ℕ := Fintype.card G
  have hN3 : 3 ≤ N := three_le_card_of_neg_ne hG hninv
  let A : Finset G := (Finset.univ : Finset G).erase 0
  have hA_card : #A = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  let S_dom : Finset (Finset G) := A.powersetCard m
  let S_sym : Finset (Finset G) := S_dom.filter (fun X ↦ X = -X)
  have hS_dom_card : #S_dom = (N - 1).choose m := by
    rw [Finset.card_powersetCard, hA_card]
  have hS_dom_pos : 0 < #S_dom := by rw [hS_dom_card]; exact Nat.choose_pos hmN
  have hprob : (uniformOn (S_dom : Set (Finset G))).real {X : Finset G | X = -X} =
      (#S_sym : ℝ) / (#S_dom : ℝ) := by
    let T : Finset (Finset G) := Finset.univ.filter (fun X : Finset G ↦ X = -X)
    have hT_coe : (T : Set (Finset G)) = {X : Finset G | X = -X} := by ext X; simp [T]
    have hinter : S_dom ∩ T = S_sym := by
      ext X; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, T, S_sym]
    rw [← hT_coe, Measure.real_def, uniformOn_apply_finset, hinter, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  rw [hprob]
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · have hsym_empty : S_sym = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro X hX
      obtain ⟨hXdom, hXneg⟩ := Finset.mem_filter.mp hX
      obtain ⟨hXA, hXc⟩ := Finset.mem_powersetCard.mp hXdom
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hXc
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp (hXA (Finset.mem_singleton_self x))).1
      have hneg_mem : -x ∈ ({x} : Finset G) := by
        rw [hXneg]; exact Finset.neg_mem_neg (Finset.mem_singleton_self x)
      exact hninv x hx0 (Finset.mem_singleton.mp hneg_mem)
    rw [hsym_empty, Finset.card_empty, Nat.cast_zero, zero_div]
    norm_num
  · have hdouble : m * #S_sym = ∑ x ∈ A, #(S_sym.filter (fun X ↦ x ∈ X)) := by
      have hlhs : m * #S_sym = ∑ X ∈ S_sym, ∑ x ∈ A, if x ∈ X then 1 else 0 := by
        calc m * #S_sym = ∑ _X ∈ S_sym, m := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = ∑ X ∈ S_sym, #X := Finset.sum_congr rfl fun X hX ↦ by
              exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX).1).2.symm
          _ = ∑ X ∈ S_sym, ∑ x ∈ A, if x ∈ X then 1 else 0 :=
              Finset.sum_congr rfl fun X hX ↦ by
                have hXA := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX).1).1
                rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hXA,
                  Nat.cast_id]
      rw [hlhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_boole, Nat.cast_id]
    have hfib_le : ∀ x ∈ A, #(S_sym.filter (fun X ↦ x ∈ X)) ≤ (N - 3).choose (m - 2) := by
      intro x hxA
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hxA).1
      have hnx_ne : -x ≠ x := hninv x hx0
      have hnx_mem : -x ∈ A := Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hx0, Finset.mem_univ _⟩
      let B : Finset G := (A.erase x).erase (-x)
      have hB_card : #B = N - 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hnx_ne, hnx_mem⟩),
          Finset.card_erase_of_mem hxA, hA_card]
        omega
      let f : Finset G → Finset G := fun X ↦ (X.erase x).erase (-x)
      have hmaps : ∀ X ∈ S_sym.filter (fun X ↦ x ∈ X), f X ∈ B.powersetCard (m - 2) := by
        intro X hX
        obtain ⟨hXsym, hxX⟩ := Finset.mem_filter.mp hX
        obtain ⟨hXdom, hXneg⟩ := Finset.mem_filter.mp hXsym
        obtain ⟨hXA, hXc⟩ := Finset.mem_powersetCard.mp hXdom
        have hnx_X : -x ∈ X := by rw [hXneg]; exact Finset.neg_mem_neg hxX
        have hnx_erase : -x ∈ X.erase x := Finset.mem_erase.mpr ⟨hnx_ne, hnx_X⟩
        refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · exact Finset.erase_subset_erase (-x) (Finset.erase_subset_erase x hXA)
        · rw [Finset.card_erase_of_mem hnx_erase, Finset.card_erase_of_mem hxX, hXc]
          omega
      have hinj : Set.InjOn f (S_sym.filter (fun X ↦ x ∈ X)) := by
        intro X₁ hX₁ X₂ hX₂ hfeq
        obtain ⟨hX₁_sym, hxX₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hX₁)
        obtain ⟨hX₂_sym, hxX₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hX₂)
        have hX₁_neg := (Finset.mem_filter.mp hX₁_sym).2
        have hX₂_neg := (Finset.mem_filter.mp hX₂_sym).2
        have hnx₁ : -x ∈ X₁.erase x := Finset.mem_erase.mpr
          ⟨hnx_ne, by rw [hX₁_neg]; exact Finset.neg_mem_neg hxX₁⟩
        have hnx₂ : -x ∈ X₂.erase x := Finset.mem_erase.mpr
          ⟨hnx_ne, by rw [hX₂_neg]; exact Finset.neg_mem_neg hxX₂⟩
        calc X₁ = insert x (X₁.erase x) := (Finset.insert_erase hxX₁).symm
          _ = insert x (insert (-x) (f X₁)) := by rw [Finset.insert_erase hnx₁]
          _ = insert x (insert (-x) (f X₂)) := by rw [hfeq]
          _ = insert x (X₂.erase x) := by rw [Finset.insert_erase hnx₂]
          _ = X₂ := Finset.insert_erase hxX₂
      calc #(S_sym.filter (fun X ↦ x ∈ X))
          ≤ #(B.powersetCard (m - 2)) := Finset.card_le_card_of_injOn f hmaps hinj
        _ = (N - 3).choose (m - 2) := by rw [Finset.card_powersetCard, hB_card]
    have hnat_bound : m * #S_sym ≤ (N - 1) * (N - 3).choose (m - 2) := by
      calc m * #S_sym = ∑ x ∈ A, #(S_sym.filter (fun X ↦ x ∈ X)) := hdouble
        _ ≤ ∑ _x ∈ A, (N - 3).choose (m - 2) := Finset.sum_le_sum hfib_le
        _ = (N - 1) * (N - 3).choose (m - 2) := by rw [Finset.sum_const, smul_eq_mul, hA_card]
    have hnat_scaled : m * ((N - 2) * #S_sym) ≤ m * ((m - 1) * #S_dom) := by
      calc m * ((N - 2) * #S_sym) = (N - 2) * (m * #S_sym) := by ring
        _ ≤ (N - 2) * ((N - 1) * (N - 3).choose (m - 2)) := Nat.mul_le_mul_left _ hnat_bound
        _ = (N - 1) * (N - 2) * (N - 3).choose (m - 2) := by ring
        _ = m * (m - 1) * (N - 1).choose m := choose_double_count_nat hN3 hm2
        _ = m * ((m - 1) * #S_dom) := by rw [hS_dom_card]; ring
    have hnat_cancel : (N - 2) * #S_sym ≤ (m - 1) * #S_dom :=
      Nat.le_of_mul_le_mul_left hnat_scaled (by omega)
    have hreal_cancel : ((N : ℝ) - 2) * (#S_sym : ℝ) ≤ ((m : ℝ) - 1) * (#S_dom : ℝ) := by
      have hcast : (((N - 2) * #S_sym : ℕ) : ℝ) ≤ (((m - 1) * #S_dom : ℕ) : ℝ) := by
        exact_mod_cast hnat_cancel
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hm1] at hcast
      norm_num at hcast
      exact hcast
    have hN2_pos : (0 : ℝ) < (N : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      linarith
    have hSdom_pos_r : (0 : ℝ) < (#S_dom : ℝ) := Nat.cast_pos.mpr hS_dom_pos
    rw [div_le_div_iff₀ hSdom_pos_r hN2_pos]
    linarith

/-- Pushforward version of `uniformOn_powersetCard_eq_neg_le` along `HasLaw`. -/
theorem hasLaw_eq_neg_le
    {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype G] [DecidableEq G] [AddCommGroup G]
    [MeasurableSpace (Finset G)] [MeasurableSingletonClass (Finset G)]
    {S : Ω → Finset G} {m : ℕ}
    (hS : HasLaw S
      (uniformOn (((Finset.univ : Finset G).erase 0).powersetCard m : Set (Finset G))) μ)
    (hG : 2 ≤ Fintype.card G) (hm1 : 1 ≤ m) (hmN : m ≤ Fintype.card G - 1)
    (hninv : ∀ g : G, g ≠ 0 → -g ≠ g) :
    μ.real {ω : Ω | S ω = -(S ω)} ≤ ((m : ℝ) - 1) / ((Fintype.card G : ℝ) - 2) := by
  have heq : μ.real {ω : Ω | S ω = -(S ω)} =
      (uniformOn (((Finset.univ : Finset G).erase 0).powersetCard m : Set (Finset G))).real
        {X : Finset G | X = -X} := by
    have hmeas : MeasurableSet {X : Finset G | X = -X} := (Set.toFinite _).measurableSet
    change μ.real (S ⁻¹' {X : Finset G | X = -X}) = _
    rw [← hS.map_eq, Measure.real_def, Measure.real_def,
      Measure.map_apply_of_aemeasurable hS.aemeasurable hmeas]
  rw [heq]
  exact uniformOn_powersetCard_eq_neg_le hG hm1 hmN hninv

end RandomSubsetSymmetry

/-! ### 3. Random Cayley walks on $(\mathbb{Z}/3\mathbb{Z})^d$ (`thm:z3d-random`) -/

section ZModThreeRandom

/-- Positivity of the exponential rate `γ = c * ρ^2 / 2 - Real.log 3` in Theorem 3.7. -/
theorem z3dExponentRate_pos {c ρ : ℝ} (hc : 2 * Real.log 3 < c)
    (hρ : ρ ∈ Set.Ioo (Real.sqrt (2 * Real.log 3 / c)) 1) :
    0 < c * ρ ^ 2 / 2 - Real.log 3 := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hc_pos : 0 < c := by linarith
  have hratio_nn : 0 ≤ 2 * Real.log 3 / c := div_nonneg (by positivity) hc_pos.le
  have hlt_sq : 2 * Real.log 3 / c < ρ ^ 2 := by
    have h1 := pow_lt_pow_left₀ hρ.1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt hratio_nn] at h1
  have hmul : 2 * Real.log 3 < c * ρ ^ 2 := by
    have := mul_lt_mul_of_pos_left hlt_sq hc_pos
    rwa [mul_div_cancel₀ _ hc_pos.ne'] at this
  linarith

private lemma rho_pos_of_mem_Ioo {c ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (Real.sqrt (2 * Real.log 3 / c)) 1) : 0 < ρ :=
  lt_of_le_of_lt (Real.sqrt_nonneg _) hρ.1

/-- Good event $\mathcal{A}_d$ in Theorem 3.7: `S d ω` is an `m d`-element subset of
`(Fin d → ZMod 3) \ {0}` satisfying `maxNontrivialCharRe (S d ω) < ρ` and `S d ω ≠ -(S d ω)`. -/
def z3dGoodEvent {Ω : Type*} (ρ : ℝ) (m : ℕ → ℕ)
    (S : ∀ d : ℕ, Ω → Finset (Fin d → ZMod 3)) (d : ℕ) : Set Ω :=
  {ω : Ω | S d ω ∈ ((Finset.univ : Finset (Fin d → ZMod 3)).erase 0).powersetCard (m d) ∧
    maxNontrivialCharRe (S d ω) < ρ ∧ S d ω ≠ -(S d ω)}

/-- Definitional unfolding of `z3dGoodEvent`. -/
lemma z3dGoodEvent_def {Ω : Type*} (ρ : ℝ) (m : ℕ → ℕ)
    (S : ∀ d : ℕ, Ω → Finset (Fin d → ZMod 3)) (d : ℕ) :
    z3dGoodEvent ρ m S d =
      {ω : Ω | S d ω ∈ ((Finset.univ : Finset (Fin d → ZMod 3)).erase 0).powersetCard (m d) ∧
        maxNontrivialCharRe (S d ω) < ρ ∧ S d ω ≠ -(S d ω)} := by rfl

/-- Membership characterization for `z3dGoodEvent`. -/
@[simp, grind =]
lemma mem_z3dGoodEvent_iff {Ω : Type*} (ρ : ℝ) (m : ℕ → ℕ)
    (S : ∀ d : ℕ, Ω → Finset (Fin d → ZMod 3)) (d : ℕ) (ω : Ω) :
    ω ∈ z3dGoodEvent ρ m S d ↔
      S d ω ∈ ((Finset.univ : Finset (Fin d → ZMod 3)).erase 0).powersetCard (m d) ∧
        maxNontrivialCharRe (S d ω) < ρ ∧ S d ω ≠ -(S d ω) := by rfl

private lemma card_pi_zmod_three (d : ℕ) : Fintype.card (Fin d → ZMod 3) = 3 ^ d := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma nontrivial_pi_zmod_three_of_pos {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (Fin d → ZMod 3) := by
  refine ⟨0, fun _ ↦ 1, fun h ↦ ?_⟩
  have h0 : (0 : ZMod 3) = 1 := congrFun h ⟨0, by omega⟩
  exact absurd h0 (by decide)

private lemma zmod_three_neg_ne_self {d : ℕ} (g : Fin d → ZMod 3) (hg : g ≠ 0) : -g ≠ g := by
  intro heq
  apply hg
  ext i
  have ha : ∀ a : ZMod 3, -a = a → a = 0 := by decide
  exact ha (g i) (congrFun heq i)

private lemma z3d_symm_prob_bound {d m : ℕ} (hd : 1 ≤ d) :
    ((m : ℝ) - 1) / ((3 ^ d : ℝ) - 2) ≤ (m : ℝ) * (3 : ℝ) ^ (1 - (d : ℤ)) := by
  have hpow3 : (3 : ℝ) ≤ (3 : ℝ) ^ d := by
    have : 3 ^ 1 ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    exact_mod_cast this
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h3d_pos : (0 : ℝ) < (3 : ℝ) ^ d := by positivity
  have h3dm2_pos : (0 : ℝ) < (3 : ℝ) ^ d - 2 := by linarith
  have hzpow : (3 : ℝ) ^ (1 - (d : ℤ)) = 3 / (3 : ℝ) ^ d := by
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one, zpow_natCast]
  rw [hzpow, ← mul_div_assoc, div_le_div_iff₀ h3dm2_pos h3d_pos]
  nlinarith

private lemma ceil_mul_pos {c : ℝ} {d : ℕ} (hc : 0 < c) (hd : 1 ≤ d) :
    1 ≤ Nat.ceil (c * (d : ℝ)) := by
  rw [Nat.succ_le_iff, Nat.ceil_pos]
  exact mul_pos hc (Nat.cast_pos.mpr hd)

private lemma z3dGoodEvent_compl_measureReal_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c ρ : ℝ} (hc : 2 * Real.log 3 < c)
    (hρ : ρ ∈ Set.Ioo (Real.sqrt (2 * Real.log 3 / c)) 1)
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (hm_le : ∀ d ≥ d₀, Nat.ceil (c * (d : ℝ)) ≤ 3 ^ d - 1)
    {S : ∀ d : ℕ, Ω → Finset (Fin d → ZMod 3)}
    (hLaw : ∀ d ≥ d₀,
      HasLaw (S d)
        (uniformOn (((Finset.univ : Finset (Fin d → ZMod 3)).erase 0).powersetCard
          (Nat.ceil (c * (d : ℝ))) : Set (Finset (Fin d → ZMod 3)))) μ)
    {d : ℕ} (hd : d₀ ≤ d) :
    μ.real (z3dGoodEvent ρ (fun k ↦ Nat.ceil (c * (k : ℝ))) S d)ᶜ ≤
      Real.exp (-(c * ρ ^ 2 / 2 - Real.log 3) * (d : ℝ)) +
        (Nat.ceil (c * (d : ℝ)) : ℝ) * (3 : ℝ) ^ (1 - (d : ℤ)) := by
  let m : ℕ → ℕ := fun k ↦ Nat.ceil (c * (k : ℝ))
  let γ : ℝ := c * ρ ^ 2 / 2 - Real.log 3
  have hd1 : 1 ≤ d := hd₀.trans hd
  have hc_pos : 0 < c := lt_trans (mul_pos zero_lt_two (Real.log_pos (by norm_num))) hc
  have hρ_pos : 0 < ρ := rho_pos_of_mem_Ioo hρ
  have hm1 : 1 ≤ m d := ceil_mul_pos hc_pos hd1
  have hmN : m d ≤ Fintype.card (Fin d → ZMod 3) - 1 := by
    rw [card_pi_zmod_three]; exact hm_le d hd
  have hG2 : 2 ≤ Fintype.card (Fin d → ZMod 3) := by
    rw [card_pi_zmod_three]
    have : 3 ^ 1 ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd1
    omega
  have hspec_raw := hasLaw_maxNontrivialCharRe_ge_le (hLaw d hd) hG2 hm1 hmN hρ_pos
  rw [card_pi_zmod_three] at hspec_raw
  have hspec : μ.real {ω : Ω | ρ ≤ maxNontrivialCharRe (S d ω)} ≤ Real.exp (-γ * (d : ℝ)) := by
    refine hspec_raw.trans ?_
    have hcard_le : ((3 ^ d : ℕ) : ℝ) - 1 ≤ (3 : ℝ) ^ d := by push_cast; linarith
    have hm_ge : c * (d : ℝ) ≤ (m d : ℝ) := Nat.le_ceil (c * (d : ℝ))
    have hexp_le : Real.exp (-(m d : ℝ) * ρ ^ 2 / 2) ≤ Real.exp (-c * (d : ℝ) * ρ ^ 2 / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hρ2 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
      linarith [mul_le_mul_of_nonneg_right hm_ge hρ2]
    calc (((3 ^ d : ℕ) : ℝ) - 1) * Real.exp (-(m d : ℝ) * ρ ^ 2 / 2)
        ≤ (3 : ℝ) ^ d * Real.exp (-c * (d : ℝ) * ρ ^ 2 / 2) :=
          mul_le_mul hcard_le hexp_le (Real.exp_pos _).le (by positivity)
      _ = Real.exp ((d : ℝ) * Real.log 3) * Real.exp (-c * (d : ℝ) * ρ ^ 2 / 2) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 3)]
      _ = Real.exp (-γ * (d : ℝ)) := by rw [← Real.exp_add]; congr 1; dsimp only [γ]; ring
  have hsymm_raw := hasLaw_eq_neg_le (hLaw d hd) hG2 hm1 hmN zmod_three_neg_ne_self
  rw [card_pi_zmod_three] at hsymm_raw
  have hsymm : μ.real {ω : Ω | S d ω = -(S d ω)} ≤ (m d : ℝ) * (3 : ℝ) ^ (1 - (d : ℤ)) := by
    refine hsymm_raw.trans ?_
    push_cast
    exact z3d_symm_prob_bound hd1
  let dom : Finset (Finset (Fin d → ZMod 3)) :=
    ((Finset.univ : Finset (Fin d → ZMod 3)).erase 0).powersetCard (m d)
  have hnotdom : μ.real {ω : Ω | S d ω ∉ dom} = 0 := by
    have hmeas : MeasurableSet ((dom : Set (Finset (Fin d → ZMod 3)))ᶜ) :=
      (Set.toFinite _).measurableSet
    change μ.real (S d ⁻¹' ((dom : Set (Finset (Fin d → ZMod 3)))ᶜ)) = 0
    rw [Measure.real_def, ← Measure.map_apply_of_aemeasurable (hLaw d hd).aemeasurable hmeas,
      (hLaw d hd).map_eq]
    dsimp only [dom, m]
    rw [(uniformOn_eq_zero_iff (Finset.finite_toSet _)).mpr (Set.inter_compl_self _),
      ENNReal.toReal_zero]
  have hcompl_sub : (z3dGoodEvent ρ m S d)ᶜ ⊆
      ({ω : Ω | S d ω ∉ dom} ∪ {ω : Ω | ρ ≤ maxNontrivialCharRe (S d ω)}) ∪
        {ω : Ω | S d ω = -(S d ω)} := by
    intro ω hω
    simp only [Set.mem_compl_iff, mem_z3dGoodEvent_iff, not_and, not_not] at hω
    by_cases h1 : S d ω ∈ dom
    · by_cases h2 : ρ ≤ maxNontrivialCharRe (S d ω)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (hω h1 (lt_of_not_ge h2))
    · exact Or.inl (Or.inl h1)
  calc μ.real (z3dGoodEvent ρ m S d)ᶜ
      ≤ μ.real (({ω : Ω | S d ω ∉ dom} ∪ {ω : Ω | ρ ≤ maxNontrivialCharRe (S d ω)}) ∪
          {ω : Ω | S d ω = -(S d ω)}) := measureReal_mono hcompl_sub (measure_ne_top _ _)
    _ ≤ μ.real ({ω : Ω | S d ω ∉ dom} ∪ {ω : Ω | ρ ≤ maxNontrivialCharRe (S d ω)}) +
          μ.real {ω : Ω | S d ω = -(S d ω)} := measureReal_union_le _ _
    _ ≤ (μ.real {ω : Ω | S d ω ∉ dom} + μ.real {ω : Ω | ρ ≤ maxNontrivialCharRe (S d ω)}) +
          μ.real {ω : Ω | S d ω = -(S d ω)} :=
        add_le_add (measureReal_union_le _ _) le_rfl
    _ ≤ Real.exp (-γ * (d : ℝ)) + (m d : ℝ) * (3 : ℝ) ^ (1 - (d : ℤ)) := by
        rw [hnotdom, zero_add]; exact add_le_add hspec hsymm

/-- Probability lower bound in `\label{thm:z3d-random}` (1): for every `d ≥ d₀`,
`1 - exp (-γ * d) - m d * 3^(1 - d) ≤ μ.real (z3dGoodEvent ρ m S d)`. -/
theorem z3dGoodEvent_measureReal_ge
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c ρ : ℝ} (hc : 2 * Real.log 3 < c)
    (hρ : ρ ∈ Set.Ioo (Real.sqrt (2 * Real.log 3 / c)) 1)
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (hm_le : ∀ d ≥ d₀, Nat.ceil (c * (d : ℝ)) ≤ 3 ^ d - 1)
    {S : ∀ d : ℕ, Ω → Finset (Fin d → ZMod 3)}
    (hLaw : ∀ d ≥ d₀,
      HasLaw (S d)
        (uniformOn (((Finset.univ : Finset (Fin d → ZMod 3)).erase 0).powersetCard
          (Nat.ceil (c * (d : ℝ))) : Set (Finset (Fin d → ZMod 3)))) μ)
    {d : ℕ} (hd : d₀ ≤ d) :
    1 - Real.exp (-(c * ρ ^ 2 / 2 - Real.log 3) * (d : ℝ)) -
        (Nat.ceil (c * (d : ℝ)) : ℝ) * (3 : ℝ) ^ (1 - (d : ℤ)) ≤
      μ.real (z3dGoodEvent ρ (fun k ↦ Nat.ceil (c * (k : ℝ))) S d) := by
  let m : ℕ → ℕ := fun k ↦ Nat.ceil (c * (k : ℝ))
  have hcompl_le := z3dGoodEvent_compl_measureReal_le hc hρ hd₀ hm_le hLaw hd
  have huniv : (1 : ℝ) ≤ μ.real (z3dGoodEvent ρ m S d) + μ.real (z3dGoodEvent ρ m S d)ᶜ := by
    calc (1 : ℝ) = μ.real (Set.univ : Set Ω) := probReal_univ.symm
      _ = μ.real (z3dGoodEvent ρ m S d ∪ (z3dGoodEvent ρ m S d)ᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ.real (z3dGoodEvent ρ m S d) + μ.real (z3dGoodEvent ρ m S d)ᶜ :=
          measureReal_union_le _ _
  dsimp only [m] at huniv
  linarith

/-- Deterministic chain properties on the good event `\mathcal{A}_d` in `\label{thm:z3d-random}`
(1). -/
theorem z3dGoodEvent_props
    {Ω : Type*} {c ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (Real.sqrt (2 * Real.log 3 / c)) 1)
    {d : ℕ} (hd : 1 ≤ d)
    {S : ∀ k : ℕ, Ω → Finset (Fin k → ZMod 3)} {ω : Ω}
    (hω : ω ∈ z3dGoodEvent ρ (fun k ↦ Nat.ceil (c * (k : ℝ))) S d) :
    AddSubgroup.closure (S d ω : Set (Fin d → ZMod 3)) = ⊤ ∧
      S d ω ≠ -(S d ω) ∧
      IsIrreducible Measure.count (cayleyKernel (S d ω)) ∧
      returnPathBound (cayleyKernel (S d ω)) = 2 ∧
      invMinOffDiag (cayleyKernel (S d ω)) = (Nat.ceil (c * (d : ℝ)) : ℝ) ∧
      relaxationTime (cayleyKernel (S d ω)) (uniformOn (Set.univ : Set (Fin d → ZMod 3))) ≤
        (1 - ρ)⁻¹ ∧
      0 ≤ bakryEmeryCurvature (cayleyKernel (S d ω)) := by
  have : Nontrivial (Fin d → ZMod 3) := nontrivial_pi_zmod_three_of_pos hd
  obtain ⟨hdom, hlt_rho, hne_neg⟩ := (mem_z3dGoodEvent_iff _ _ _ _ _).mp hω
  have hcard : (S d ω).card = Nat.ceil (c * (d : ℝ)) := (Finset.mem_powersetCard.mp hdom).2
  have hS_ne : (S d ω).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    apply hne_neg
    rw [h0, Finset.neg_empty]
  have hlt_one : maxNontrivialCharRe (S d ω) < 1 := hlt_rho.trans hρ.2
  have hgen : AddSubgroup.closure (S d ω : Set (Fin d → ZMod 3)) = ⊤ :=
    addSubgroup_closure_eq_top_of_maxNontrivialCharRe_lt_one hS_ne hlt_one
  have hirr : IsIrreducible Measure.count (cayleyKernel (S d ω)) :=
    isIrreducible_cayleyKernel_of_nontrivial hgen
  have hk2 : returnPathBound (cayleyKernel (S d ω)) = 2 :=
    (returnPathBound_cayleyKernel_zmodThree_eq_two_iff hd hgen).mpr hne_neg
  have hΔ : invMinOffDiag (cayleyKernel (S d ω)) = (Nat.ceil (c * (d : ℝ)) : ℝ) := by
    rw [invMinOffDiag_cayleyKernel hgen, hcard]
  have htrel : relaxationTime (cayleyKernel (S d ω))
      (uniformOn (Set.univ : Set (Fin d → ZMod 3))) ≤ (1 - ρ)⁻¹ := by
    rw [relaxationTime_cayleyKernel hgen]
    exact inv_anti₀ (sub_pos.mpr hρ.2) (sub_le_sub_left hlt_rho.le 1)
  have hBE : 0 ≤ bakryEmeryCurvature (cayleyKernel (S d ω)) :=
    bakryEmeryCurvature_cayleyKernel_nonneg (S d ω)
  exact ⟨hgen, hne_neg, hirr, hk2, hΔ, htrel, hBE⟩

/-- Full Part (1) of `\label{thm:z3d-random}`: probability lower bound and deterministic chain
bounds on `z3dGoodEvent`. -/
theorem z3dRandom_part1
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c ρ : ℝ} (hc : 2 * Real.log 3 < c)
    (hρ : ρ ∈ Set.Ioo (Real.sqrt (2 * Real.log 3 / c)) 1)
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (hm_le : ∀ d ≥ d₀, Nat.ceil (c * (d : ℝ)) ≤ 3 ^ d - 1)
    {S : ∀ d : ℕ, Ω → Finset (Fin d → ZMod 3)}
    (hLaw : ∀ d ≥ d₀,
      HasLaw (S d)
        (uniformOn (((Finset.univ : Finset (Fin d → ZMod 3)).erase 0).powersetCard
          (Nat.ceil (c * (d : ℝ))) : Set (Finset (Fin d → ZMod 3)))) μ)
    {d : ℕ} (hd : d₀ ≤ d) :
    1 - Real.exp (-(c * ρ ^ 2 / 2 - Real.log 3) * (d : ℝ)) -
        (Nat.ceil (c * (d : ℝ)) : ℝ) * (3 : ℝ) ^ (1 - (d : ℤ)) ≤
      μ.real (z3dGoodEvent ρ (fun k ↦ Nat.ceil (c * (k : ℝ))) S d) ∧
    ∀ ω ∈ z3dGoodEvent ρ (fun k ↦ Nat.ceil (c * (k : ℝ))) S d,
      AddSubgroup.closure (S d ω : Set (Fin d → ZMod 3)) = ⊤ ∧
        S d ω ≠ -(S d ω) ∧
        IsIrreducible Measure.count (cayleyKernel (S d ω)) ∧
        returnPathBound (cayleyKernel (S d ω)) = 2 ∧
        invMinOffDiag (cayleyKernel (S d ω)) = (Nat.ceil (c * (d : ℝ)) : ℝ) ∧
        relaxationTime (cayleyKernel (S d ω)) (uniformOn (Set.univ : Set (Fin d → ZMod 3))) ≤
          (1 - ρ)⁻¹ ∧
        0 ≤ bakryEmeryCurvature (cayleyKernel (S d ω)) :=
  ⟨z3dGoodEvent_measureReal_ge hc hρ hd₀ hm_le hLaw hd,
    fun _ hω ↦ z3dGoodEvent_props hρ (hd₀.trans hd) hω⟩

private lemma nat_le_two_pow (k : ℕ) : k ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    rw [pow_succ]; omega

private lemma summable_exp_neg_mul {γ : ℝ} (hγ : 0 < γ) :
    Summable (fun d : ℕ ↦ Real.exp (-γ * (d : ℝ))) := by
  have hge : 0 ≤ Real.exp (-γ) := (Real.exp_pos _).le
  have hlt : Real.exp (-γ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ)
  refine (summable_geometric_of_lt_one hge hlt).congr fun d ↦ ?_
  rw [← Real.exp_nat_mul]; congr 1; ring

private lemma summable_linear_mul_three_zpow (c a : ℝ) :
    Summable (fun d : ℕ ↦ (|c| * (d : ℝ) + |a|) * (3 : ℝ) ^ (1 - (d : ℤ))) := by
  have h23 : Summable (fun d : ℕ ↦ (3 * (|c| + |a|)) * (2 / 3 : ℝ) ^ d) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine h23.of_nonneg_of_le (fun d ↦ by positivity) (fun d ↦ ?_)
  have hz : (3 : ℝ) ^ (1 - (d : ℤ)) = 3 * (1 / 3 : ℝ) ^ d := by
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one, zpow_natCast, div_eq_mul_inv, one_div,
      inv_pow]
  have hd_le : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast nat_le_two_pow d
  have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  rw [hz]
  calc (|c| * (d : ℝ) + |a|) * (3 * (1 / 3 : ℝ) ^ d)
      ≤ (|c| * (2 : ℝ) ^ d + |a| * (2 : ℝ) ^ d) * (3 * (1 / 3 : ℝ) ^ d) := by
        gcongr; exact le_mul_of_one_le_right (abs_nonneg a) h1_le
    _ = 3 * (|c| + |a|) * (2 / 3 : ℝ) ^ d := by
        rw [one_div, inv_pow, div_pow]; ring

private lemma tendsto_log_ceil_div_sqrt {d₁ : ℕ} (hd₁ : 1 ≤ d₁) {c ρ : ℝ}
    (hc : 0 < c) (hρ : ρ < 1)
    (T : ∀ n : ℕ, Finset (Fin (d₁ + n) → ZMod 3))
    (hk : ∀ n, returnPathBound (cayleyKernel (T n)) = 2)
    (hΔ : ∀ n, invMinOffDiag (cayleyKernel (T n)) = (Nat.ceil (c * ((d₁ + n : ℕ) : ℝ)) : ℝ))
    (htrel : ∀ n, relaxationTime (cayleyKernel (T n))
      (uniformOn (Set.univ : Set (Fin (d₁ + n) → ZMod 3))) ≤ (1 - ρ)⁻¹)
    (htrel_nn : ∀ n, 0 ≤ relaxationTime (cayleyKernel (T n))
      (uniformOn (Set.univ : Set (Fin (d₁ + n) → ZMod 3)))) :
    Tendsto (fun n ↦
      relaxationTime (cayleyKernel (T n)) (uniformOn (Set.univ : Set (Fin (d₁ + n) → ZMod 3))) *
        Real.sqrt (((1 + (returnPathBound (cayleyKernel (T n)) : ℝ)) ^ 5 *
          (1 + Real.log (invMinOffDiag (cayleyKernel (T n)))) ^ 3) /
          Real.log (Fintype.card (Fin (d₁ + n) → ZMod 3) : ℝ))) atTop (𝓝 0) := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let C : ℝ := (1 - ρ)⁻¹ * Real.sqrt (3 ^ 5 * 125 * (c + 1) ^ (3 / 4 : ℝ) / Real.log 3)
  have hlim_d : Tendsto (fun n : ℕ ↦ ((d₁ + n : ℕ) : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_add_const_left _ (d₁ : ℝ) tendsto_natCast_atTop_atTop |>.congr
      fun n ↦ by push_cast; ring
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      C * Real.sqrt (((d₁ + n : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ ((d₁ + n : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hlim_d
    simpa only [Real.sqrt_zero, mul_zero] using hpow.sqrt.const_mul C
  refine squeeze_zero (fun n ↦ mul_nonneg (htrel_nn n) (Real.sqrt_nonneg _)) (fun n ↦ ?_)
    hlim_rhs
  have hd_pos : (0 : ℝ) < ((d₁ + n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge1 : (1 : ℝ) ≤ ((d₁ + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d₁ + n)
  have hcard_log : Real.log (Fintype.card (Fin (d₁ + n) → ZMod 3) : ℝ) =
      ((d₁ + n : ℕ) : ℝ) * Real.log 3 := by
    rw [card_pi_zmod_three, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  set u : ℝ := (Nat.ceil (c * ((d₁ + n : ℕ) : ℝ)) : ℝ)
  have hu_ge1 : (1 : ℝ) ≤ u := Nat.one_le_cast.mpr (ceil_mul_pos hc (by omega : 1 ≤ d₁ + n))
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge1
  have hu_le : u ≤ (c + 1) * ((d₁ + n : ℕ) : ℝ) := by
    have hceil := Nat.ceil_lt_add_one (mul_nonneg hc.le hd_pos.le)
    dsimp only [u]; nlinarith
  have hlog_u : 1 + Real.log u ≤ 5 * u ^ (1 / 4 : ℝ) := by
    have hlog_sub : Real.log (u ^ (1 / 4 : ℝ)) ≤ u ^ (1 / 4 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos _)
    have hlog_eq : Real.log u = 4 * Real.log (u ^ (1 / 4 : ℝ)) := by
      rw [Real.log_rpow hu_pos]; ring
    have hu14_ge1 : 1 ≤ u ^ (1 / 4 : ℝ) := Real.one_le_rpow hu_ge1 (by norm_num)
    linarith
  have hlog_nn : 0 ≤ 1 + Real.log u := by linarith [Real.log_nonneg hu_ge1]
  have hlog_cube : (1 + Real.log u) ^ 3 ≤ 125 * u ^ (3 / 4 : ℝ) := by
    have h1 := pow_le_pow_left₀ hlog_nn hlog_u 3
    have hpow : (5 * u ^ (1 / 4 : ℝ)) ^ 3 = 125 * u ^ (3 / 4 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (u ^ (1 / 4 : ℝ)) 3, ← Real.rpow_mul hu_pos.le]
      norm_num
    exact h1.trans_eq hpow
  have hu34 : u ^ (3 / 4 : ℝ) ≤ (c + 1) ^ (3 / 4 : ℝ) * ((d₁ + n : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
    refine (Real.rpow_le_rpow hu_pos.le hu_le (by norm_num)).trans_eq ?_
    exact Real.mul_rpow (by positivity) hd_pos.le
  have hinner_le : ((1 + (returnPathBound (cayleyKernel (T n)) : ℝ)) ^ 5 *
        (1 + Real.log (invMinOffDiag (cayleyKernel (T n)))) ^ 3) /
        Real.log (Fintype.card (Fin (d₁ + n) → ZMod 3) : ℝ) ≤
      (3 ^ 5 * 125 * (c + 1) ^ (3 / 4 : ℝ) / Real.log 3) *
        ((d₁ + n : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [hk n, hΔ n, hcard_log]
    change (1 + (2 : ℝ)) ^ 5 * (1 + Real.log u) ^ 3 / (((d₁ + n : ℕ) : ℝ) * Real.log 3) ≤ _
    have hnum_le : (1 + (2 : ℝ)) ^ 5 * (1 + Real.log u) ^ 3 ≤
        3 ^ 5 * 125 * (c + 1) ^ (3 / 4 : ℝ) * ((d₁ + n : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
      calc (1 + (2 : ℝ)) ^ 5 * (1 + Real.log u) ^ 3
          ≤ 3 ^ 5 * (125 * u ^ (3 / 4 : ℝ)) := by norm_num; linarith
        _ ≤ 3 ^ 5 * (125 * ((c + 1) ^ (3 / 4 : ℝ) * ((d₁ + n : ℕ) : ℝ) ^ (3 / 4 : ℝ))) := by
            gcongr
        _ = 3 ^ 5 * 125 * (c + 1) ^ (3 / 4 : ℝ) * ((d₁ + n : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by ring
    refine (div_le_div_of_nonneg_right hnum_le (by positivity)).trans_eq ?_
    have hz : ((d₁ + n : ℕ) : ℝ) ^ (3 / 4 : ℝ) / ((d₁ + n : ℕ) : ℝ) =
        ((d₁ + n : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hd_pos]
      norm_num
    rw [show 3 ^ 5 * 125 * (c + 1) ^ (3 / 4 : ℝ) * ((d₁ + n : ℕ) : ℝ) ^ (3 / 4 : ℝ) /
          (((d₁ + n : ℕ) : ℝ) * Real.log 3) =
        (3 ^ 5 * 125 * (c + 1) ^ (3 / 4 : ℝ) / Real.log 3) *
          (((d₁ + n : ℕ) : ℝ) ^ (3 / 4 : ℝ) / ((d₁ + n : ℕ) : ℝ)) by ring, hz]
  have hsqrt_le : Real.sqrt (((1 + (returnPathBound (cayleyKernel (T n)) : ℝ)) ^ 5 *
        (1 + Real.log (invMinOffDiag (cayleyKernel (T n)))) ^ 3) /
        Real.log (Fintype.card (Fin (d₁ + n) → ZMod 3) : ℝ)) ≤
      Real.sqrt (3 ^ 5 * 125 * (c + 1) ^ (3 / 4 : ℝ) / Real.log 3) *
        Real.sqrt (((d₁ + n : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by
    refine (Real.sqrt_le_sqrt hinner_le).trans_eq ?_
    exact Real.sqrt_mul (by positivity) _
  exact (mul_le_mul (htrel n) hsqrt_le (Real.sqrt_nonneg _)
    (inv_nonneg.mpr (sub_nonneg.mpr hρ.le))).trans_eq (by dsimp only [C]; ring)

/-- Part (2) of `\label{thm:z3d-random}`: almost surely, `ω ∈ z3dGoodEvent` eventually holds for
all `d ≥ d₁`, and the sequence `n ↦ cayleyKernel (S (d₁ + n) ω)` satisfies `\eqref{eq:suff}`,
`\eqref{eq:main-assumption}`, and `HasMixingCutoff`. -/
theorem z3dRandom_part2
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c ρ : ℝ} (hc : 2 * Real.log 3 < c)
    (hρ : ρ ∈ Set.Ioo (Real.sqrt (2 * Real.log 3 / c)) 1)
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (hm_le : ∀ d ≥ d₀, Nat.ceil (c * (d : ℝ)) ≤ 3 ^ d - 1)
    {S : ∀ d : ℕ, Ω → Finset (Fin d → ZMod 3)}
    (hLaw : ∀ d ≥ d₀,
      HasLaw (S d)
        (uniformOn (((Finset.univ : Finset (Fin d → ZMod 3)).erase 0).powersetCard
          (Nat.ceil (c * (d : ℝ))) : Set (Finset (Fin d → ZMod 3)))) μ) :
    ∀ᵐ ω ∂μ, ∃ d₁ ≥ d₀,
      (∀ d ≥ d₁, ω ∈ z3dGoodEvent ρ (fun k ↦ Nat.ceil (c * (k : ℝ))) S d) ∧
      let κ : ∀ n : ℕ, Kernel (Fin (d₁ + n) → ZMod 3) (Fin (d₁ + n) → ZMod 3) :=
        fun n ↦ cayleyKernel (S (d₁ + n) ω)
      let π : ∀ n : ℕ, Measure (Fin (d₁ + n) → ZMod 3) :=
        fun n ↦ uniformOn (Set.univ : Set (Fin (d₁ + n) → ZMod 3))
      (Tendsto (fun n ↦ relaxationTime (κ n) (π n) *
        Real.sqrt (((1 + (returnPathBound (κ n) : ℝ)) ^ 5 *
          (1 + Real.log (invMinOffDiag (κ n))) ^ 3) /
          Real.log (Fintype.card (Fin (d₁ + n) → ZMod 3) : ℝ))) atTop (𝓝 0)) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
        (∀ᶠ n in atTop,
          0 < (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (1 - ε)) ∧
        Tendsto (fun n ↦
          (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
            relaxationTime (κ n) (π n) /
            Real.sqrt ((rateOneGenerator (κ n)).ctmcMixingTime
              (fun x ↦ (π n).real {x}) (1 - ε))) atTop (𝓝 0)) ∧
      HasMixingCutoff
        (fun n ε ↦ (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε) := by
  let m : ℕ → ℕ := fun k ↦ Nat.ceil (c * (k : ℝ))
  let γ : ℝ := c * ρ ^ 2 / 2 - Real.log 3
  have hγ_pos : 0 < γ := z3dExponentRate_pos hc hρ
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hc_pos : 0 < c := by linarith
  let E : ℕ → Set Ω := fun k ↦ (z3dGoodEvent ρ m S (d₀ + k))ᶜ
  have hE_sum : Summable (fun k : ℕ ↦ μ.real (E k)) := by
    have hdom_sum : Summable (fun k : ℕ ↦
        Real.exp (-γ * (k : ℝ)) +
          (|c| * (k : ℝ) + |c * (d₀ : ℝ) + 1|) * (3 : ℝ) ^ (1 - (k : ℤ))) :=
      (summable_exp_neg_mul hγ_pos).add (summable_linear_mul_three_zpow c (c * (d₀ : ℝ) + 1))
    refine hdom_sum.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
    have hbound1 : μ.real (E k) ≤
        Real.exp (-γ * ((d₀ + k : ℕ) : ℝ)) +
          (m (d₀ + k) : ℝ) * (3 : ℝ) ^ (1 - ((d₀ + k : ℕ) : ℤ)) :=
      z3dGoodEvent_compl_measureReal_le hc hρ hd₀ hm_le hLaw (Nat.le_add_right d₀ k)
    have hexp_le : Real.exp (-γ * ((d₀ + k : ℕ) : ℝ)) ≤ Real.exp (-γ * (k : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hkd : (k : ℝ) ≤ ((d₀ + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left k d₀
      nlinarith
    have hm_lt : (m (d₀ + k) : ℝ) ≤ c * (k : ℝ) + (c * (d₀ : ℝ) + 1) := by
      have hceil := Nat.ceil_lt_add_one (mul_nonneg hc_pos.le (Nat.cast_nonneg (d₀ + k)))
      dsimp only [m]; push_cast at hceil ⊢; linarith
    have hzpow_le : (3 : ℝ) ^ (1 - ((d₀ + k : ℕ) : ℤ)) ≤ (3 : ℝ) ^ (1 - (k : ℤ)) :=
      (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mpr (by omega)
    have hmul_le : (m (d₀ + k) : ℝ) * (3 : ℝ) ^ (1 - ((d₀ + k : ℕ) : ℤ)) ≤
        (|c| * (k : ℝ) + |c * (d₀ : ℝ) + 1|) * (3 : ℝ) ^ (1 - (k : ℤ)) := by
      have hlin : (m (d₀ + k) : ℝ) ≤ |c| * (k : ℝ) + |c * (d₀ : ℝ) + 1| := by
        calc (m (d₀ + k) : ℝ) ≤ c * (k : ℝ) + (c * (d₀ : ℝ) + 1) := hm_lt
          _ ≤ |c| * (k : ℝ) + |c * (d₀ : ℝ) + 1| :=
              add_le_add (mul_le_mul_of_nonneg_right (le_abs_self c) (Nat.cast_nonneg k))
                (le_abs_self _)
      exact mul_le_mul hlin hzpow_le (by positivity) (by positivity)
    exact hbound1.trans (add_le_add hexp_le hmul_le)
  have hbc : μ (limsup E atTop) = 0 := measure_limsup_eq_zero_of_summable_measureReal hE_sum
  have hae : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ω ∉ E k := by
    rw [ae_iff]
    refine le_antisymm ?_ zero_le
    rw [← hbc]
    refine measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Filter.not_eventually] at hω
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion]
    intro n
    obtain ⟨b, hb, hmem⟩ := Filter.frequently_atTop.mp hω n
    exact ⟨b, hb, not_not.mp hmem⟩
  filter_upwards [hae] with ω hω
  rw [Filter.eventually_atTop] at hω
  obtain ⟨K, hK⟩ := hω
  refine ⟨d₀ + K, Nat.le_add_right d₀ K, fun d hd ↦ ?_, ?_⟩
  · have hmem := hK (d - d₀) (by omega)
    dsimp only [E] at hmem
    rw [Set.mem_compl_iff, not_not, Nat.add_sub_of_le (by omega)] at hmem
    exact hmem
  · have hgood : ∀ n : ℕ, ω ∈ z3dGoodEvent ρ m S (d₀ + K + n) := fun n ↦ by
      have hmem := hK (K + n) (by omega)
      dsimp only [E] at hmem
      rw [Set.mem_compl_iff, not_not, ← add_assoc] at hmem
      exact hmem
    let _ : ∀ n : ℕ, Nontrivial (Fin (d₀ + K + n) → ZMod 3) :=
      fun n ↦ nontrivial_pi_zmod_three_of_pos (by omega)
    let _ : ∀ n : ℕ, IsIrreducible Measure.count (cayleyKernel (S (d₀ + K + n) ω)) :=
      fun n ↦ (z3dGoodEvent_props hρ (by omega) (hgood n)).2.2.1
    have hπ : ∀ n : ℕ, (cayleyKernel (S (d₀ + K + n) ω)).Invariant
        (uniformOn (Set.univ : Set (Fin (d₀ + K + n) → ZMod 3))) :=
      fun n ↦ invariant_uniformOn_cayleyKernel _
    have hBE : ∀ n : ℕ, 0 ≤ bakryEmeryCurvature (cayleyKernel (S (d₀ + K + n) ω)) :=
      fun n ↦ bakryEmeryCurvature_cayleyKernel_nonneg _
    have hsuff := tendsto_log_ceil_div_sqrt (by omega : 1 ≤ d₀ + K) hc_pos hρ.2
      (fun n ↦ S (d₀ + K + n) ω)
      (fun n ↦ (z3dGoodEvent_props hρ (by omega) (hgood n)).2.2.2.1)
      (fun n ↦ (z3dGoodEvent_props hρ (by omega) (hgood n)).2.2.2.2.1)
      (fun n ↦ (z3dGoodEvent_props hρ (by omega) (hgood n)).2.2.2.2.2.1)
      (fun n ↦ (relaxationTime_pos (hπ n)).le)
    exact ⟨hsuff, main_assumption_of_card_sufficient hπ hsuff,
      hasMixingCutoff_of_card_sufficient hπ hBE hsuff⟩

end ZModThreeRandom

/-! ### 4. Canonical common probability space via `Measure.infinitePi` -/

section CanonicalCommonSpace

private lemma one_add_two_mul_sq_le_three_pow (d : ℕ) : 1 + 2 * d ^ 2 ≤ 3 ^ d := by
  induction d with
  | zero => norm_num
  | succ k ih =>
    have hcalc : 1 + 2 * (k + 1) ^ 2 = (1 + 2 * k ^ 2) + 4 * k + 2 := by ring
    have hsq : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
    rw [pow_succ' 3 k]
    linarith

/-- For every `c : ℝ`, there exists `d₀ ≥ 1` such that `Nat.ceil (c * d) ≤ 3 ^ d - 1` for all
`d ≥ d₀`. -/
theorem exists_z3d_ceil_le_three_pow_sub_one (c : ℝ) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → Nat.ceil (c * (d : ℝ)) ≤ 3 ^ d - 1 := by
  let K : ℕ := Nat.ceil c + 1
  refine ⟨K, by omega, fun d hd ↦ ?_⟩
  have hcK : c ≤ (K : ℝ) := by
    have h1 := Nat.le_ceil c
    push_cast [K]
    linarith
  have hceil : Nat.ceil (c * (d : ℝ)) ≤ K * d := by
    refine Nat.ceil_le.mpr ?_
    push_cast
    exact mul_le_mul_of_nonneg_right hcK (Nat.cast_nonneg d)
  have hquad : K * d + 1 ≤ 3 ^ d := by
    have hKd : K * d ≤ d ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right d hd
    exact (by omega : K * d + 1 ≤ 1 + 2 * d ^ 2).trans (one_add_two_mul_sq_le_three_pow d)
  omega

/-- Existence of a canonical common probability space `(∀ d, Finset (Fin d → ZMod 3), μ)` via
`Measure.infinitePi` realizing the marginal laws `uniformOn ((univ.erase 0).powersetCard (m d))`
for all `d ≥ d₀`. -/
theorem exists_z3dRandomSubset_law (m : ℕ → ℕ) (d₀ : ℕ)
    (hm : ∀ d ≥ d₀, m d ≤ 3 ^ d - 1) :
    ∃ μ : Measure (∀ d : ℕ, Finset (Fin d → ZMod 3)),
      IsProbabilityMeasure μ ∧
      ∀ d ≥ d₀, HasLaw (fun ω ↦ ω d)
        (uniformOn (((Finset.univ : Finset (Fin d → ZMod 3)).erase 0).powersetCard (m d) :
          Set (Finset (Fin d → ZMod 3)))) μ := by
  let ν : ∀ d : ℕ, Measure (Finset (Fin d → ZMod 3)) := fun d ↦
    if h : d₀ ≤ d then
      uniformOn (((Finset.univ : Finset (Fin d → ZMod 3)).erase 0).powersetCard (m d) :
        Set (Finset (Fin d → ZMod 3)))
    else Measure.dirac ∅
  have hprob : ∀ d : ℕ, IsProbabilityMeasure (ν d) := fun d ↦ by
    by_cases h : d₀ ≤ d
    · simp only [ν, dite_eq_left h]
      let A : Finset (Fin d → ZMod 3) := (Finset.univ : Finset (Fin d → ZMod 3)).erase 0
      have hcardA : #A = 3 ^ d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, card_pi_zmod_three]
      have hne : (A.powersetCard (m d)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_powersetCard, hcardA]
        exact Nat.choose_pos (hm d h)
      exact isProbabilityMeasure_uniformOn (A.powersetCard (m d)).finite_toSet hne
    · simp only [ν, dite_eq_right h]
      infer_instance
  let μ : Measure (∀ d : ℕ, Finset (Fin d → ZMod 3)) := Measure.infinitePi ν
  refine ⟨μ, inferInstance, fun d hd ↦ ?_⟩
  refine ⟨(measurable_pi_apply d).aemeasurable, ?_⟩
  rw [Measure.infinitePi_map_eval ν d]
  simp only [ν, dite_eq_left hd]

/-- Full non-vacuity witness for `\label{thm:z3d-random}`: for any `c > 2 * Real.log 3` and
`ρ ∈ (√(2 * log 3 / c), 1)`, there exist `d₀ ≥ 1` and a probability measure `μ` on
`∀ d : ℕ, Finset (Fin d → ZMod 3)` such that the coordinate projections `(fun ω ↦ ω d)` have the
required uniform laws for all `d ≥ d₀` and almost surely satisfy cutoff. -/
theorem exists_z3dRandomSubset_cutoff {c ρ : ℝ} (hc : 2 * Real.log 3 < c)
    (hρ : ρ ∈ Set.Ioo (Real.sqrt (2 * Real.log 3 / c)) 1) :
    ∃ (d₀ : ℕ) (μ : Measure (∀ d : ℕ, Finset (Fin d → ZMod 3))),
      1 ≤ d₀ ∧
      (∀ d ≥ d₀, Nat.ceil (c * (d : ℝ)) ≤ 3 ^ d - 1) ∧
      IsProbabilityMeasure μ ∧
      (∀ d ≥ d₀, HasLaw (fun ω ↦ ω d)
        (uniformOn (((Finset.univ : Finset (Fin d → ZMod 3)).erase 0).powersetCard
          (Nat.ceil (c * (d : ℝ))) : Set (Finset (Fin d → ZMod 3)))) μ) ∧
      ∀ᵐ ω ∂μ, ∃ d₁ ≥ d₀,
        (∀ d ≥ d₁, ω ∈ z3dGoodEvent ρ (fun k ↦ Nat.ceil (c * (k : ℝ))) (fun d ω ↦ ω d) d) ∧
        let κ : ∀ n : ℕ, Kernel (Fin (d₁ + n) → ZMod 3) (Fin (d₁ + n) → ZMod 3) :=
          fun n ↦ cayleyKernel (ω (d₁ + n))
        let π : ∀ n : ℕ, Measure (Fin (d₁ + n) → ZMod 3) :=
          fun n ↦ uniformOn (Set.univ : Set (Fin (d₁ + n) → ZMod 3))
        HasMixingCutoff
          (fun n ε ↦ (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε) := by
  obtain ⟨d₀, hd₀, hm_le⟩ := exists_z3d_ceil_le_three_pow_sub_one c
  obtain ⟨μ, hμ, hLaw⟩ := exists_z3dRandomSubset_law (fun k ↦ Nat.ceil (c * (k : ℝ))) d₀ hm_le
  refine ⟨d₀, μ, hd₀, hm_le, hμ, hLaw, ?_⟩
  filter_upwards [z3dRandom_part2 hc hρ hd₀ hm_le hLaw] with ω ⟨d₁, hd₁, hgood, _, _, hcut⟩
  exact ⟨d₁, hd₁, hgood, hcut⟩

end CanonicalCommonSpace

end Papers.arxiv_2609_28518

end
