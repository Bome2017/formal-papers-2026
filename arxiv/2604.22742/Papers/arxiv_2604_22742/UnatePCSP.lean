module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Katzper Michno, "Boolean
   PCSPs through the lens of Fourier Analysis", arXiv:2604.22742,
   https://arxiv.org/abs/2604.22742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22742.BiasedFriedgut
public import Papers.arxiv_2604_22742.CubeShapley
public import Papers.arxiv_2604_22742.PTFHardness
public import Papers.arxiv_2604_22742.OrderedTractable
public import Papers.arxiv_2604_22742.OrderedHard
public import Papers.arxiv_2604_22742.UnateTractable
import CslibFrontier.Foundations.BooleanAnalysis.Tribes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unate PCSP Hardness, Shapley Obstructions, Main Theorem 1.1, and Non-Vacuity Witnesses

This module formalizes the remaining results of Section 5.2 (`monotonicity/s.unate.tex:224-301`),
Appendix D.3 (`appendix/s.unate.tex:368-424`), and Section 1 (`intro/main.tex:85-91`) of
Demian Banakh and Katzper Michno, *Boolean PCSPs through the lens of Fourier Analysis*
(`arXiv:2604.22742`), together with unconditional non-degenerate joint-hypothesis witnesses:

* `unate_constant_influential_coordinates_biased` (**Proposition 5.8**): at most
  `C(λ, δ)` coordinates of a unate Boolean function have `p`-biased influence `≥ δ`
* `hardness_for_unate_over_cube` (**Theorem 5.6**): `NP`-hardness of unate PCSPs with uniformly
  bounded-below `p`-biased maximum influence (assuming the Rich 2-to-1 Conjecture)
* `unate_sublinear_total_shapley` (**Proposition 5.9**): `I^Φ[f] = o(n)` uniformly over unate `f`
* `at_has_large_shapley_value` (**Proposition D.9**): `I^Φ[at^(n)] = Θ(√n)`
* `monotone_not_low_degree_concentrated` (**Proposition D.10**): monotone Boolean functions are not
  low-degree concentrated under the uniform distribution (via `Cslib.BitString.tribes`)
* `hardness_for_ptfs_and_unate_biased_distribution` (**Theorem 1.1**): unified biased-distribution
  hardness for both Unate and Polynomial Threshold PCSPs
* `pol_relStructTLe_self_eq_dictators` and `headline_theorems_nonvacuity`: unconditional
  non-degenerate joint-hypothesis witnesses on `(T^≤, T^≤)` and `(T^≤, H_2^≤)`
-/

public section

open scoped BigOperators
open MeasureTheory Cslib.BitString Cslib.Complexity

namespace Papers.arxiv_2604_22742

/-! ### Proposition 5.8 and Theorem 5.6: Hardness for Unate PCSPs over `μ_p` -/

/-- **Proposition 5.8** (`monotonicity/s.unate.tex:271-282`):
for `λ ∈ (0, 1/2)` and `δ > 0`, there is a constant `C(λ, δ)` such that every unate Boolean
function `f : {0, 1}^n → {0, 1}` has at most `C` coordinates of `p`-biased influence `≥ δ`
for every `p ∈ (λ, 1 - λ)`. -/
theorem unate_constant_influential_coordinates_biased {lam δ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) (hδ : 0 < δ) :
    ∃ C : ℕ, ∀ {n : ℕ} {p : ℝ}, lam < p → p < 1 - lam →
      ∀ f : (Fin n → Bool) → Bool, IsUnate f →
        (Finset.univ.filter fun i : Fin n => δ ≤ biasedInfluence p (boolReal f) i).card ≤ C := by
  have h1lam : 0 < 1 - lam := by linarith
  have hden : 0 < lam * (1 - lam) * δ ^ 2 := by positivity
  refine ⟨Nat.floor (1 / (lam * (1 - lam) * δ ^ 2)), fun {n p} hpl hph f hf => ?_⟩
  have hp0 : 0 < p := lt_trans hlam0 hpl
  have hp1 : p < 1 := lt_trans hph (by linarith)
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hpp_ge : lam * (1 - lam) ≤ p * (1 - p) := by nlinarith
  set A := Finset.univ.filter fun i : Fin n => δ ≤ biasedInfluence p (boolReal f) i
  have hterm (i : Fin n) (hi : i ∈ A) :
      lam * (1 - lam) * δ ^ 2 ≤ biasedFourierCoeff p (boolReal f) {i} ^ 2 := by
    have hinf : δ ≤ biasedInfluence p (boolReal f) i := (Finset.mem_filter.1 hi).2
    rw [biasedInfluence_eq_abs_fourier_singleton_of_unate hp0 hp1 hf i] at hinf
    have hs : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.2 (mul_pos hp0 h1p)
    have hmul : δ * Real.sqrt (p * (1 - p)) ≤ |biasedFourierCoeff p (boolReal f) {i}| :=
      (le_div_iff₀ hs).1 hinf
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, Real.sq_sqrt (mul_pos hp0 h1p).le, sq_abs] at hsq
    nlinarith
  have hsum_le1 : ∑ i ∈ A, biasedFourierCoeff p (boolReal f) {i} ^ 2 ≤ 1 := by
    have hsub : ∑ i ∈ A, biasedFourierCoeff p (boolReal f) {i} ^ 2 ≤
        ∑ S : Finset (Fin n), biasedFourierCoeff p (boolReal f) S ^ 2 := by
      have hinj : ∑ i ∈ A, biasedFourierCoeff p (boolReal f) {i} ^ 2 =
          ∑ S ∈ A.image (fun i : Fin n => ({i} : Finset (Fin n))),
            biasedFourierCoeff p (boolReal f) S ^ 2 :=
        (Finset.sum_image (f := fun S : Finset (Fin n) =>
          biasedFourierCoeff p (boolReal f) S ^ 2)
          (fun _ _ _ _ h => Finset.singleton_injective h)).symm
      rw [hinj]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hpar := biased_parseval hp0 hp1 (boolReal f)
    have hle1 : bernoulliAverage p (fun x => boolReal f x ^ 2) ≤ 1 := by
      calc bernoulliAverage p (fun x => boolReal f x ^ 2)
          ≤ bernoulliAverage p (fun _ => (1 : ℝ)) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (by
                dsimp only; rw [boolReal_sq]
                cases hfx : f x <;> norm_num [hfx])
              (bernoulliWeight_nonneg hp0.le hp1.le x)
        _ = 1 := by
            simp only [bernoulliAverage, mul_one]
            simpa [prodWeight_const] using sum_prodWeight (ι := Fin n) (fun _ => p)
    linarith
  have hcard_mul : (A.card : ℝ) * (lam * (1 - lam) * δ ^ 2) ≤ 1 := by
    calc (A.card : ℝ) * (lam * (1 - lam) * δ ^ 2)
        = ∑ _i ∈ A, lam * (1 - lam) * δ ^ 2 := by simp
      _ ≤ ∑ i ∈ A, biasedFourierCoeff p (boolReal f) {i} ^ 2 := Finset.sum_le_sum hterm
      _ ≤ 1 := hsum_le1
  have hle_div : (A.card : ℝ) ≤ 1 / (lam * (1 - lam) * δ ^ 2) := (le_div_iff₀ hden).2 hcard_mul
  exact Nat.le_floor hle_div

/-- **Theorem 5.6** (`monotonicity/s.unate.tex:225-231`):
if `(𝒜, ℬ)` is a Unate PCSP template and there exist `p ∈ (0, 1)` and `δ > 0` such that every
polymorphism `f ∈ Pol(𝒜, ℬ)` has a coordinate with `p`-biased influence at least `δ`, then
`PCSP(𝒜, ℬ)` is `NP`-hard assuming the Rich 2-to-1 Conjecture. -/
theorem hardness_for_unate_over_cube {sig : List ℕ}
    (𝒜 ℬ : RelStruct Bool sig) (hAB : HasHom 𝒜 ℬ)
    (hun : IsUnatePCSP 𝒜 ℬ) (hRich : Rich2To1Conjecture)
    {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hδ : 0 < δ)
    (hinf : ∀ {n : ℕ} (hn : 0 < n) (f : (Fin n → Bool) → Bool), (Pol 𝒜 ℬ).mem hn f →
      ∃ i : Fin n, δ ≤ biasedInfluence p (boolReal f) i) :
    PromiseProblem.NPHard (FinRelInstance.encoding sig) (PCSP 𝒜 ℬ hAB) := by
  let lam : ℝ := min (p / 2) ((1 - p) / 2)
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hlam0 : 0 < lam := lt_min (by positivity) (by positivity)
  have hlam1 : lam < 1 / 2 := by
    have h1 : lam ≤ p / 2 := min_le_left _ _
    have h2 : lam ≤ (1 - p) / 2 := min_le_right _ _
    have hsum : 2 * lam ≤ 1 / 2 := by linarith
    linarith
  have hpl : lam < p := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hph : p < 1 - lam := by
    have h2 : lam ≤ (1 - p) / 2 := min_le_right _ _
    linarith
  obtain ⟨N₀, γ, τ, hγ, hτ, hCIP⟩ := cube_influence_preservation hlam0 hlam1 hδ
  let δ' : ℝ := min δ τ
  have hδ' : 0 < δ' := lt_min hδ hτ
  obtain ⟨C₀, hC₀⟩ := unate_constant_influential_coordinates_biased hlam0 hlam1 hδ'
  let N₁ : ℕ := max (max N₀ 2) (Nat.ceil (1 / (γ ^ 2 * p * (1 - p))))
  let C : ℕ := max N₁ C₀
  let ε : ℝ := min τ (1 / 2)
  have hε : 0 < ε := lt_min hτ (by norm_num)
  let Sel : ∀ {n : ℕ}, 0 < n → ((Fin n → Bool) → Bool) → Finset (Fin n) :=
    fun {n} _ f =>
      if n < N₁ then Finset.univ
      else Finset.univ.filter fun i : Fin n => δ' ≤ biasedInfluence p (boolReal f) i
  refine pcsp_npHard_of_randomTwoToOneCondition 𝒜 ℬ hAB hRich
    ⟨C, ε, Sel, hε, ?_, ?_⟩
  · intro n hn f hf
    simp only [Sel]
    split_ifs with hlt
    · simp only [Finset.card_univ, Fintype.card_fin]
      exact (le_of_lt hlt).trans (le_max_left _ _)
    · exact (hC₀ hpl hph f (hun hn f hf)).trans (le_max_right _ _)
  · intro n hn f hf
    by_cases hlt : 2 * n < N₁
    · have h2n_pos : 0 < 2 * n := by omega
      obtain ⟨i₀, hi₀⟩ := hinf h2n_pos f hf
      have hnonempty : (twoToOneMaps n).Nonempty := twoToOneMaps_nonempty n
      have hcard_pos : (0 : ℝ) < ((twoToOneMaps n).card : ℝ) := by
        exact_mod_cast hnonempty.card_pos
      have hn_lt : n < N₁ := by omega
      have hall : ∀ π ∈ twoToOneMaps n,
          (Finset.image π (Sel h2n_pos f) ∩ Sel hn (minor f π)).Nonempty := fun π _ =>
        ⟨π i₀, Finset.mem_inter.2 ⟨Finset.mem_image_of_mem π (by simp [Sel, hlt]),
          by simp [Sel, hn_lt]⟩⟩
      have hfilt : ((twoToOneMaps n).filter fun π =>
          (Finset.image π (Sel h2n_pos f) ∩ Sel hn (minor f π)).Nonempty) =
          twoToOneMaps n := Finset.filter_true_of_mem hall
      rw [hfilt, div_self hcard_pos.ne']
      exact (min_le_right τ (1 / 2)).trans (by norm_num)
    · have h2n_ge : N₁ ≤ 2 * n := not_lt.1 hlt
      have h2n_pos : 0 < 2 * n := by omega
      obtain ⟨i₀, hi₀⟩ := hinf h2n_pos f hf
      have hf_un : IsUnate f := hun h2n_pos f hf
      have hI_le : biasedTotalInfluence p (boolReal f) ≤ γ * ((2 * n : ℕ) : ℝ) := by
        have h1 := unate_total_influence_le_sqrt hp0 hp1 hf_un
        simp only [Fintype.card_fin] at h1
        have h2n_ge_ceil : 1 / (γ ^ 2 * p * (1 - p)) ≤ ((2 * n : ℕ) : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right (max N₀ 2) _).trans h2n_ge)
        have hsq : ((2 * n : ℕ) : ℝ) / (p * (1 - p)) ≤ (γ * ((2 * n : ℕ) : ℝ)) ^ 2 := by
          have hpp_pos : 0 < p * (1 - p) := mul_pos hp0 h1p
          have h1' : 1 ≤ ((2 * n : ℕ) : ℝ) * (γ ^ 2 * p * (1 - p)) :=
            (div_le_iff₀ (by positivity : 0 < γ ^ 2 * p * (1 - p))).1 h2n_ge_ceil
          rw [div_le_iff₀ hpp_pos]
          nlinarith
        exact h1.trans ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
      have hCIP_res := hCIP hpl hph n ((le_max_left N₀ 2).trans ((le_max_left _ _).trans h2n_ge))
        f hI_le i₀ hi₀
      have hi0_sel : i₀ ∈ Sel h2n_pos f := by
        simp only [Sel, hlt, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (min_le_left δ τ).trans hi₀
      have hsub : ((twoToOneMaps n).filter fun π =>
            τ ≤ biasedInfluence p (boolReal (minor f π)) (π i₀)) ⊆
          ((twoToOneMaps n).filter fun π =>
            (Finset.image π (Sel h2n_pos f) ∩ Sel hn (minor f π)).Nonempty) := by
        intro π hπ
        have ⟨hπM, hπI⟩ := Finset.mem_filter.1 hπ
        refine Finset.mem_filter.2 ⟨hπM, ⟨π i₀, Finset.mem_inter.2
          ⟨Finset.mem_image_of_mem π hi0_sel, ?_⟩⟩⟩
        simp only [Sel]
        split_ifs
        · exact Finset.mem_univ _
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (min_le_right δ τ).trans hπI⟩
      have hcard_pos : (0 : ℝ) < ((twoToOneMaps n).card : ℝ) := by
        exact_mod_cast (twoToOneMaps_nonempty n).card_pos
      exact (min_le_left τ (1 / 2)).trans (hCIP_res.trans (div_le_div_of_nonneg_right
        (by exact_mod_cast Finset.card_le_card hsub) hcard_pos.le))

/-! ### Proposition 5.9: Sublinear Total Shapley Influence of Unate Functions -/

/-- Helper: each coordinate's `p`-biased influence of a Boolean function is at most `1`. -/
private theorem biasedInfluence_boolReal_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : (ι → Bool) → Bool) (i : ι) :
    biasedInfluence p (boolReal f) i ≤ 1 := by
  rw [biasedInfluence_eq_update]
  calc bernoulliAverage p (fun x =>
          (boolReal f (Function.update x i true) - boolReal f (Function.update x i false)) ^ 2)
      ≤ bernoulliAverage p (fun _ => (1 : ℝ)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (by
            cases h1 : f (Function.update x i true) <;>
              cases h0 : f (Function.update x i false) <;>
              norm_num [h1, h0])
          (bernoulliWeight_nonneg hp0 hp1 x)
    _ = 1 := by
        simp only [bernoulliAverage, mul_one]
        simpa [prodWeight_const] using sum_prodWeight (ι := ι) (fun _ => p)

private theorem biasedTotalInfluence_boolReal_le_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : (ι → Bool) → Bool) :
    biasedTotalInfluence p (boolReal f) ≤ (Fintype.card ι : ℝ) := by
  rw [biasedTotalInfluence_eq_sum]
  calc ∑ i : ι, influence (bernoulliWeight p) (boolReal f) i
      ≤ ∑ _i : ι, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => biasedInfluence_boolReal_le_one hp0 hp1 f i
    _ = (Fintype.card ι : ℝ) := by simp

private theorem continuous_biasedTotalInfluence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) : Continuous (fun p : ℝ => biasedTotalInfluence p f) := by
  simp only [biasedTotalInfluence_eq_sum, biasedInfluence_eq_distExpect, distExpect_eq_sum,
    bernoulliWeight_eq_pow_mul_pow]
  fun_prop

/-- **Proposition 5.9** (`monotonicity/s.unate.tex:290-299`):
for every `ε > 0`, there exists `N` such that every unate Boolean function `f : {0, 1}^n → {0, 1}`
of arity `n ≥ N` satisfies `I^Φ[f] ≤ ε * n`. -/
theorem unate_sublinear_total_shapley :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ {n : ℕ}, N ≤ n →
      ∀ f : (Fin n → Bool) → Bool, IsUnate f →
        shapleyTotalInfluence (boolReal f) ≤ ε * (n : ℝ) := by
  intro ε hε
  let α : ℝ := min (ε / 4) (1 / 4)
  have hα0 : 0 < α := lt_min (by positivity) (by norm_num)
  have hα1 : α ≤ 1 / 4 := min_le_right _ _
  have hαε : α ≤ ε / 4 := min_le_left _ _
  have h1α : 0 < 1 - α := by linarith
  let N : ℕ := max 1 (Nat.ceil (4 / (ε ^ 2 * α * (1 - α))))
  refine ⟨N, fun {n} hn f hf => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one
    ((le_max_left 1 _).trans hn))
  rw [shapleyTotalInfluence_eq_integral_biasedTotalInfluence]
  have hcont := continuous_biasedTotalInfluence (boolReal f)
  have hsplit1 : ∫ p in (0 : ℝ)..1, biasedTotalInfluence p (boolReal f) =
      (∫ p in (0 : ℝ)..α, biasedTotalInfluence p (boolReal f)) +
        ∫ p in α..1, biasedTotalInfluence p (boolReal f) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hsplit2 : ∫ p in α..1, biasedTotalInfluence p (boolReal f) =
      (∫ p in α..(1 - α), biasedTotalInfluence p (boolReal f)) +
        ∫ p in (1 - α)..1, biasedTotalInfluence p (boolReal f) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hI1 : ∫ p in (0 : ℝ)..α, biasedTotalInfluence p (boolReal f) ≤ α * (n : ℝ) := by
    have h1 := intervalIntegral.integral_mono_on hα0.le (hcont.intervalIntegrable (0 : ℝ) α)
      (intervalIntegrable_const (μ := volume) (c := (n : ℝ))) fun p hp => by
        simpa [Fintype.card_fin] using
          biasedTotalInfluence_boolReal_le_card hp.1 (hp.2.trans (by linarith)) f
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h1
  have hI3 : ∫ p in (1 - α)..1, biasedTotalInfluence p (boolReal f) ≤ α * (n : ℝ) := by
    have h1 := intervalIntegral.integral_mono_on (by linarith : 1 - α ≤ 1)
      (hcont.intervalIntegrable (1 - α) 1)
      (intervalIntegrable_const (μ := volume) (c := (n : ℝ))) fun p hp => by
        simpa [Fintype.card_fin] using
          biasedTotalInfluence_boolReal_le_card (by linarith [hp.1]) hp.2 f
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h1
  have hmid_bd : Real.sqrt ((n : ℝ) / (α * (1 - α))) ≤ (ε / 2) * (n : ℝ) := by
    have hsq : (n : ℝ) / (α * (1 - α)) ≤ ((ε / 2) * (n : ℝ)) ^ 2 := by
      have hceil : 4 / (ε ^ 2 * α * (1 - α)) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hn)
      have h1 : 4 ≤ ε ^ 2 * (α * (1 - α)) * (n : ℝ) := by
        have := (div_le_iff₀ (by positivity : 0 < ε ^ 2 * α * (1 - α))).1 hceil
        linarith
      rw [div_le_iff₀ (mul_pos hα0 h1α)]
      nlinarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hI2 : ∫ p in α..(1 - α), biasedTotalInfluence p (boolReal f) ≤ (ε / 2) * (n : ℝ) := by
    have h1 := intervalIntegral.integral_mono_on (by linarith : α ≤ 1 - α)
      (hcont.intervalIntegrable α (1 - α))
      (intervalIntegrable_const (μ := volume) (c := Real.sqrt ((n : ℝ) / (α * (1 - α)))))
      fun p hp => by
        have hp0 : 0 < p := lt_of_lt_of_le hα0 hp.1
        have hp1 : p < 1 := lt_of_le_of_lt hp.2 (by linarith)
        have hpp : α * (1 - α) ≤ p * (1 - p) := by nlinarith [hp.1, hp.2]
        calc biasedTotalInfluence p (boolReal f)
            ≤ Real.sqrt ((n : ℝ) / (p * (1 - p))) := by
              simpa [Fintype.card_fin] using unate_total_influence_le_sqrt hp0 hp1 hf
          _ ≤ Real.sqrt ((n : ℝ) / (α * (1 - α))) :=
              Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hn_pos.le (mul_pos hα0 h1α) hpp)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hlen : 1 - α - α ≤ 1 := by linarith
    have h2 : (1 - α - α) * Real.sqrt ((n : ℝ) / (α * (1 - α))) ≤
        1 * Real.sqrt ((n : ℝ) / (α * (1 - α))) :=
      mul_le_mul_of_nonneg_right hlen (Real.sqrt_nonneg _)
    linarith
  rw [hsplit1, hsplit2]
  nlinarith

/-! ### Proposition D.9: `I^Φ[at^(n)] = Θ(√n)` -/

/-- `at^(n)` is unate: the first `n + 1` coordinates are increasing, the last `n` are decreasing. -/
theorem atFun_isUnate (n : ℕ) : IsUnate (atFun n) := by
  intro i
  by_cases hi : i.val < n + 1
  · left; intro x
    simp only [atFun_apply]
    have h1 : (Finset.univ.filter fun r : Fin (n + 1) =>
          Function.update x i false (Fin.castAdd n r) = true).card ≤
        (Finset.univ.filter fun r : Fin (n + 1) =>
          Function.update x i true (Fin.castAdd n r) = true).card := by
      refine Finset.card_le_card fun r hr => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      by_cases hri : Fin.castAdd n r = i
      · simp [hri] at hr
      · simpa [Function.update_of_ne hri] using hr
    have h2 : (Finset.univ.filter fun j : Fin n =>
          Function.update x i false (Fin.natAdd (n + 1) j) = true) =
        (Finset.univ.filter fun j : Fin n =>
          Function.update x i true (Fin.natAdd (n + 1) j) = true) := by
      ext j
      have hne : Fin.natAdd (n + 1) j ≠ i := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      simp [Function.update_of_ne hne]
    rw [h2]
    by_cases hgt :
        (Finset.univ.filter fun j : Fin n =>
          Function.update x i true (Fin.natAdd (n + 1) j) = true).card <
        (Finset.univ.filter fun r : Fin (n + 1) =>
          Function.update x i false (Fin.castAdd n r) = true).card
    · simp [hgt, lt_of_lt_of_le hgt h1]
    · simp [hgt]
  · right; intro x
    simp only [atFun_apply]
    have h1 : (Finset.univ.filter fun r : Fin (n + 1) =>
          Function.update x i true (Fin.castAdd n r) = true) =
        (Finset.univ.filter fun r : Fin (n + 1) =>
          Function.update x i false (Fin.castAdd n r) = true) := by
      ext r
      have hne : Fin.castAdd n r ≠ i := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      simp [Function.update_of_ne hne]
    have h2 : (Finset.univ.filter fun j : Fin n =>
          Function.update x i false (Fin.natAdd (n + 1) j) = true).card ≤
        (Finset.univ.filter fun j : Fin n =>
          Function.update x i true (Fin.natAdd (n + 1) j) = true).card := by
      refine Finset.card_le_card fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_cases hji : Fin.natAdd (n + 1) j = i
      · simp [hji] at hj
      · simpa [Function.update_of_ne hji] using hj
    rw [h1]
    by_cases hgt :
        (Finset.univ.filter fun j : Fin n =>
          Function.update x i true (Fin.natAdd (n + 1) j) = true).card <
        (Finset.univ.filter fun r : Fin (n + 1) =>
          Function.update x i false (Fin.castAdd n r) = true).card
    · simp [hgt, lt_of_le_of_lt h2 hgt]
    · simp [hgt]

/-- Variance of Hamming weight under `μ_p`: `E_{y ~ μ_p}[(|y| - n p)^2] = n p (1 - p)`. -/
private theorem bernoulliAverage_weight_sub_sq (n : ℕ) (p : ℝ) :
    bernoulliAverage p (fun y : Fin n → Bool => ((weight y : ℝ) - (n : ℝ) * p) ^ 2) =
      (n : ℝ) * p * (1 - p) := by
  have hdiff (y : Fin n → Bool) :
      (weight y : ℝ) - (n : ℝ) * p = ∑ i : Fin n, (bitVal ℝ (y i) - p) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    simp only [weight, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => by cases y i <;> simp [bitVal]
  have hexp (y : Fin n → Bool) :
      ((weight y : ℝ) - (n : ℝ) * p) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (bitVal ℝ (y i) - p) * (bitVal ℝ (y j) - p) := by
    rw [hdiff y, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  simp_rw [hexp, bernoulliAverage, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (i : Fin n) :
      ∑ y : Fin n → Bool, ∑ j : Fin n,
          bernoulliWeight p y * ((bitVal ℝ (y i) - p) * (bitVal ℝ (y j) - p)) =
        p * (1 - p) := by
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · have h := prodAverage_prod (fun _ : Fin n => p)
        (fun k b => if k = i then (bitVal ℝ b - p) ^ 2 else 1)
      have hlhs : prodAverage (fun _ : Fin n => p)
          (fun y => ∏ k : Fin n, if k = i then (bitVal ℝ (y k) - p) ^ 2 else 1) =
          ∑ y : Fin n → Bool, bernoulliWeight p y *
            ((bitVal ℝ (y i) - p) * (bitVal ℝ (y i) - p)) := by
        simp only [prodAverage_eq_sum, prodWeight_const]
        refine Finset.sum_congr rfl fun y _ => by simp [sq]
      rw [hlhs] at h; rw [h, Finset.prod_eq_single i]
      · simp [bitVal]; ring
      · intro k _ hki; simp [hki]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro j _ hji
      have h := prodAverage_prod (fun _ : Fin n => p)
        (fun k b => if k = i then bitVal ℝ b - p else if k = j then bitVal ℝ b - p else 1)
      have hlhs : prodAverage (fun _ : Fin n => p)
          (fun y => ∏ k : Fin n,
            if k = i then bitVal ℝ (y k) - p else if k = j then bitVal ℝ (y k) - p else 1) =
          ∑ y : Fin n → Bool, bernoulliWeight p y *
            ((bitVal ℝ (y i) - p) * (bitVal ℝ (y j) - p)) := by
        simp only [prodAverage_eq_sum, prodWeight_const]
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        congr 1
        rw [Finset.prod_eq_single j]
        · simp [hji]
        · intro k hk hkj
          have hki : k ≠ i := Finset.ne_of_mem_erase hk
          simp [hki, hkj]
        · intro hj; exact (hj (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)).elim
      rw [hlhs] at h; rw [h]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [bitVal]; ring
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Upper bound in Proposition D.9: `I^Φ[at^(n)] ≤ π * √(2n + 1)`. -/
private theorem atFun_shapleyTotalInfluence_le (n : ℕ) :
    shapleyTotalInfluence (boolReal (atFun n)) ≤ Real.pi * Real.sqrt ((2 * n + 1 : ℕ) : ℝ) := by
  rw [shapleyTotalInfluence_eq_integral_biasedTotalInfluence]
  have hcont := continuous_biasedTotalInfluence (boolReal (atFun n))
  have hun := atFun_isUnate n
  have hcard : Fintype.card (Fin (n + 1 + n)) = 2 * n + 1 := by simp; omega
  -- For every `ε ∈ (0, 1/4)`, split `[0, 1]` into `[0, ε]`, `[ε, 1 - ε]`, `[1 - ε, 1]`.
  have hbound (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
      ∫ p in (0 : ℝ)..1, biasedTotalInfluence p (boolReal (atFun n)) ≤
        2 * ε * ((2 * n + 1 : ℕ) : ℝ) + Real.pi * Real.sqrt ((2 * n + 1 : ℕ) : ℝ) := by
    have hsplit1 : ∫ p in (0 : ℝ)..1, biasedTotalInfluence p (boolReal (atFun n)) =
        (∫ p in (0 : ℝ)..ε, biasedTotalInfluence p (boolReal (atFun n))) +
          ∫ p in ε..1, biasedTotalInfluence p (boolReal (atFun n)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
    have hsplit2 : ∫ p in ε..1, biasedTotalInfluence p (boolReal (atFun n)) =
        (∫ p in ε..(1 - ε), biasedTotalInfluence p (boolReal (atFun n))) +
          ∫ p in (1 - ε)..1, biasedTotalInfluence p (boolReal (atFun n)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
    have hI1 : ∫ p in (0 : ℝ)..ε, biasedTotalInfluence p (boolReal (atFun n)) ≤
        ε * ((2 * n + 1 : ℕ) : ℝ) := by
      have h1 := intervalIntegral.integral_mono_on hε0.le (hcont.intervalIntegrable (0 : ℝ) ε)
        (intervalIntegrable_const (μ := volume) (c := ((2 * n + 1 : ℕ) : ℝ))) fun p hp => by
          simpa [hcard] using
            biasedTotalInfluence_boolReal_le_card hp.1 (hp.2.trans (by linarith)) (atFun n)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      linarith
    have hI3 : ∫ p in (1 - ε)..1, biasedTotalInfluence p (boolReal (atFun n)) ≤
        ε * ((2 * n + 1 : ℕ) : ℝ) := by
      have h1 := intervalIntegral.integral_mono_on (by linarith : 1 - ε ≤ 1)
        (hcont.intervalIntegrable (1 - ε) 1)
        (intervalIntegrable_const (μ := volume) (c := ((2 * n + 1 : ℕ) : ℝ))) fun p hp => by
          simpa [hcard] using
            biasedTotalInfluence_boolReal_le_card (by linarith [hp.1]) hp.2 (atFun n)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      linarith
    have hcont_inv : ContinuousOn (fun p : ℝ => (Real.sqrt (p * (1 - p)))⁻¹)
        (Set.uIcc ε (1 - ε)) := by
      rw [Set.uIcc_of_le (by linarith)]
      refine ContinuousOn.inv₀ (ContinuousOn.sqrt (by fun_prop)) fun p hp => ?_
      exact (Real.sqrt_pos.2 (mul_pos (lt_of_lt_of_le hε0 hp.1)
        (sub_pos.2 (lt_of_le_of_lt hp.2 (by linarith))))).ne'
    have hderiv (p : ℝ) (hp : p ∈ Set.uIcc ε (1 - ε)) :
        HasDerivAt (fun x : ℝ => Real.arcsin (2 * x - 1)) (Real.sqrt (p * (1 - p)))⁻¹ p := by
      rw [Set.uIcc_of_le (by linarith)] at hp
      have hp0 : 0 < p := lt_of_lt_of_le hε0 hp.1
      have hp1 : p < 1 := lt_of_le_of_lt hp.2 (by linarith)
      have h1 : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 p := by
        simpa using ((hasDerivAt_id p).const_mul (2 : ℝ)).sub_const 1
      have h2 := (Real.hasDerivAt_arcsin (x := 2 * p - 1) (by linarith) (by linarith)).comp p h1
      have hval : 1 / Real.sqrt (1 - (2 * p - 1) ^ 2) * 2 = (Real.sqrt (p * (1 - p)))⁻¹ := by
        have h4 : 1 - (2 * p - 1) ^ 2 = 4 * (p * (1 - p)) := by ring
        rw [h4, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        have hs : Real.sqrt (p * (1 - p)) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hp0 (sub_pos.2 hp1))).ne'
        field_simp [hs]
      exact hval ▸ h2
    have hint_inv : ∫ p in ε..(1 - ε), (Real.sqrt (p * (1 - p)))⁻¹ ≤ Real.pi := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont_inv.intervalIntegrable)]
      linarith [Real.arcsin_le_pi_div_two (2 * (1 - ε) - 1),
        Real.neg_pi_div_two_le_arcsin (2 * ε - 1)]
    have hI2 : ∫ p in ε..(1 - ε), biasedTotalInfluence p (boolReal (atFun n)) ≤
        Real.pi * Real.sqrt ((2 * n + 1 : ℕ) : ℝ) := by
      have h1 := intervalIntegral.integral_mono_on (by linarith : ε ≤ 1 - ε)
        (hcont.intervalIntegrable (μ := volume) ε (1 - ε))
        (hcont_inv.intervalIntegrable.const_mul (Real.sqrt ((2 * n + 1 : ℕ) : ℝ)))
        fun p hp => by
          have hp0 : 0 < p := lt_of_lt_of_le hε0 hp.1
          have hp1 : p < 1 := lt_of_le_of_lt hp.2 (by linarith)
          have hu := unate_total_influence_le_sqrt hp0 hp1 hun
          rw [hcard, Real.sqrt_div (Nat.cast_nonneg _), div_eq_mul_inv] at hu
          exact hu
      rw [intervalIntegral.integral_const_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left hint_inv (Real.sqrt_nonneg ((2 * n + 1 : ℕ) : ℝ))
      linarith
    rw [hsplit1, hsplit2]; linarith
  by_contra hgt; push Not at hgt
  let gap := (∫ p in (0 : ℝ)..1, biasedTotalInfluence p (boolReal (atFun n))) -
    Real.pi * Real.sqrt ((2 * n + 1 : ℕ) : ℝ)
  have hgap : 0 < gap := sub_pos.2 hgt
  let ε := min (1 / 8) (gap / (4 * ((2 * n + 1 : ℕ) : ℝ)))
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_gap : 2 * ε * ((2 * n + 1 : ℕ) : ℝ) ≤ gap / 2 := by
    have h1 : ε ≤ gap / (4 * ((2 * n + 1 : ℕ) : ℝ)) := min_le_right _ _
    have hpos : (0 : ℝ) < 4 * ((2 * n + 1 : ℕ) : ℝ) := by positivity
    have h2 := (le_div_iff₀ hpos).1 h1
    linarith
  have hb := hbound ε hε0 hε1
  dsimp only [gap] at hε_gap
  linarith

/-- Lower bound on the `p`-biased influence of the `0`-th coordinate of `at^(n)`. -/
private theorem atFun_biasedInfluence_zero_ge {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    3 / (16 * Real.sqrt (n : ℝ)) ≤
      biasedInfluence p (boolReal (atFun n)) (Fin.castAdd n 0) := by
  let i₀ : Fin (n + 1 + n) := Fin.castAdd n 0
  let e : (Bool × (Fin n → Bool) × (Fin n → Bool)) ≃ (Fin (n + 1 + n) → Bool) :=
    { toFun := fun ⟨b, y, z⟩ k =>
        if hk : k.val < n + 1 then
          if hk0 : k.val = 0 then b else y ⟨k.val - 1, by omega⟩
        else z ⟨k.val - (n + 1), by omega⟩
      invFun := fun x =>
        (x i₀, fun j => x (Fin.castAdd n j.succ), fun j => x (Fin.natAdd (n + 1) j))
      left_inv := fun ⟨b, y, z⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp [i₀]
        · ext j; simp
        · ext j; have hnot : ¬ (n + 1 + j.val < n + 1) := by omega
          simp [hnot]
      right_inv := fun x => by
        ext k
        by_cases hk : k.val < n + 1
        · by_cases hk0 : k.val = 0
          · simp only [hk0, Nat.zero_lt_succ, ↓reduceDIte]
            exact congrArg x (Fin.ext (by simp [i₀, hk0]))
          · simp only [hk, ↓reduceDIte, hk0]
            exact congrArg x (Fin.ext (by simp; omega))
        · simp only [hk, ↓reduceDIte]
          exact congrArg x (Fin.ext (by simp; omega)) }
  -- Express `biasedInfluence p (boolReal (atFun n)) i₀` as `∑_{k=0}^n P_p(k)^2`.
  let P (k : Fin (n + 1)) : ℝ :=
    ∑ y : Fin n → Bool with weight y = k.val, bernoulliWeight p y
  have hP_nn (k : Fin (n + 1)) : 0 ≤ P k :=
    Finset.sum_nonneg fun y _ => bernoulliWeight_nonneg hp0 hp1 y
  have hinf_eq : biasedInfluence p (boolReal (atFun n)) i₀ = ∑ k : Fin (n + 1), P k ^ 2 := by
    rw [biasedInfluence_eq_update, bernoulliAverage]
    rw [← e.sum_comp]
    simp_rw [Fintype.sum_prod_type]
    have hbw (b : Bool) (y z : Fin n → Bool) :
        bernoulliWeight p (e (b, y, z)) =
          (if b = true then p else 1 - p) * bernoulliWeight p y * bernoulliWeight p z := by
      let idxEquiv : (Unit ⊕ Fin n ⊕ Fin n) ≃ Fin (n + 1 + n) :=
        { toFun := fun s => match s with
            | Sum.inl () => i₀
            | Sum.inr (Sum.inl j) => Fin.castAdd n j.succ
            | Sum.inr (Sum.inr j) => Fin.natAdd (n + 1) j
          invFun := fun k =>
            if hk : k.val < n + 1 then
              if k.val = 0 then Sum.inl () else Sum.inr (Sum.inl ⟨k.val - 1, by omega⟩)
            else Sum.inr (Sum.inr ⟨k.val - (n + 1), by omega⟩)
          left_inv := fun s => by
            rcases s with ⟨⟩ | (j | j)
            · simp [i₀]
            · simp
            · simp; omega
          right_inv := fun k => by
            by_cases hk : k.val < n + 1
            · by_cases hk0 : k.val = 0
              · exact Fin.ext (by simp [i₀, hk0])
              · simp only [hk, ↓reduceDIte, hk0, ↓reduceIte]; exact Fin.ext (by simp; omega)
            · simp only [hk, ↓reduceDIte]; exact Fin.ext (by simp; omega) }
      rw [bernoulliWeight, ← idxEquiv.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type,
        Fintype.prod_unique, bernoulliWeight, bernoulliWeight]
      simp only [idxEquiv, e, Equiv.coe_fn_mk, i₀, Fin.val_castAdd, Fin.val_zero,
        Nat.zero_lt_succ, ↓reduceDIte, Fin.val_succ, Nat.succ_lt_succ_iff, Fin.is_lt,
        Nat.succ_ne_zero, Nat.add_sub_cancel, Fin.val_natAdd, not_lt_of_ge (Nat.le_add_right _ _),
        add_tsub_cancel_left, mul_assoc]
    have hdiff_val (b : Bool) (y z : Fin n → Bool) :
        (boolReal (atFun n) (Function.update (e (b, y, z)) i₀ true) -
          boolReal (atFun n) (Function.update (e (b, y, z)) i₀ false)) ^ 2 =
          if weight y = weight z then 1 else 0 := by
      have hupd (c : Bool) : Function.update (e (b, y, z)) i₀ c = e (c, y, z) := by
        ext k
        by_cases hk : k = i₀
        · subst hk; dsimp only [e, Equiv.coe_fn_mk]
          rw [Function.update_self]
          have h0 : i₀.val = 0 := by simp [i₀]
          simp only [h0, Nat.zero_lt_succ, ↓reduceDIte]
        · rw [Function.update_of_ne hk]
          have hk0 : k.val ≠ 0 := fun h0 => hk (Fin.ext (by simpa [i₀] using h0))
          dsimp only [e, Equiv.coe_fn_mk]
          by_cases h1 : k.val < n + 1
          · simp only [h1, hk0, ↓reduceDIte]
          · simp only [h1, ↓reduceDIte]
      have he_zero (c : Bool) : e (c, y, z) (Fin.castAdd n 0) = c := by
        dsimp only [e, Equiv.coe_fn_mk]
        simp only [Fin.val_castAdd, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]
      have he_succ (c : Bool) (j : Fin n) : e (c, y, z) (Fin.castAdd n j.succ) = y j := by
        dsimp only [e, Equiv.coe_fn_mk]
        have h1 : (Fin.castAdd n j.succ).val < n + 1 := by simp
        have h2 : (Fin.castAdd n j.succ).val ≠ 0 := by simp
        simp only [h1, h2, ↓reduceDIte]
        exact congrArg y (Fin.ext (by simp))
      have he_nat (c : Bool) (j : Fin n) : e (c, y, z) (Fin.natAdd (n + 1) j) = z j := by
        dsimp only [e, Equiv.coe_fn_mk]
        have h1 : ¬ (Fin.natAdd (n + 1) j).val < n + 1 := by simp; omega
        simp only [h1, ↓reduceDIte]
        exact congrArg z (Fin.ext (by simp))
      have hpos_wt (c : Bool) :
          (Finset.univ.filter fun r : Fin (n + 1) =>
            e (c, y, z) (Fin.castAdd n r) = true).card =
            (if c = true then 1 else 0) + weight y := by
        have hsplit : (Finset.univ : Finset (Fin (n + 1))) =
            insert 0 (Finset.univ.image Fin.succ) := by
          ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_iff]
          exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, trivial, rfl⟩) r
        rw [hsplit, Finset.filter_insert]
        have hnot : (0 : Fin (n + 1)) ∉ (Finset.univ.image Fin.succ).filter
            (fun r : Fin (n + 1) => e (c, y, z) (Fin.castAdd n r) = true) := by
          simp
        have himg : ((Finset.univ.image Fin.succ).filter
            fun r : Fin (n + 1) => e (c, y, z) (Fin.castAdd n r) = true).card = weight y := by
          rw [Finset.filter_image, Finset.card_image_of_injective _ (Fin.succ_injective n)]
          simp only [he_succ]; rfl
        rw [he_zero]
        cases c
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; exact himg
        · simp only [↓reduceIte]; rw [Finset.card_insert_of_notMem hnot, himg, add_comm]
      have hneg_wt (c : Bool) :
          (Finset.univ.filter fun j : Fin n =>
            e (c, y, z) (Fin.natAdd (n + 1) j) = true).card = weight z := by
        simp only [he_nat]; rfl
      rw [hupd true, hupd false]
      simp only [boolReal_eq_bitVal, atFun_apply, hpos_wt, hneg_wt, ↓reduceIte, Bool.false_eq_true,
        zero_add]
      by_cases heq : weight y = weight z
      · rw [heq]; simp [bitVal]
      · by_cases hlt : weight z < weight y
        · have hlt' : weight z < 1 + weight y := by omega
          simp [heq, hlt, hlt', bitVal]
        · have hgt' : ¬ weight z < 1 + weight y := by omega
          simp [heq, hlt, hgt', bitVal]
    simp_rw [hbw, hdiff_val, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← Finset.sum_add_distrib]
    have hmerge : ∑ y : Fin n → Bool,
          ((∑ z : Fin n → Bool, p * bernoulliWeight p y * bernoulliWeight p z *
              (if weight y = weight z then (1 : ℝ) else 0)) +
          ∑ z : Fin n → Bool, (1 - p) * bernoulliWeight p y * bernoulliWeight p z *
              (if weight y = weight z then (1 : ℝ) else 0)) =
        ∑ y : Fin n → Bool, ∑ z : Fin n → Bool,
          bernoulliWeight p y * bernoulliWeight p z *
            (if weight y = weight z then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [hmerge]
    have hgroup : ∑ y : Fin n → Bool, ∑ z : Fin n → Bool,
          bernoulliWeight p y * bernoulliWeight p z *
            (if weight y = weight z then (1 : ℝ) else 0) =
        ∑ k : Fin (n + 1), (∑ y : Fin n → Bool with weight y = k.val, bernoulliWeight p y) *
          (∑ z : Fin n → Bool with weight z = k.val, bernoulliWeight p z) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc ∑ y : Fin n → Bool, ∑ z : Fin n → Bool,
              bernoulliWeight p y * bernoulliWeight p z *
                (if weight y = weight z then (1 : ℝ) else 0)
          = ∑ k : Fin (n + 1), ∑ y : Fin n → Bool with weight y = k.val,
              ∑ z : Fin n → Bool, bernoulliWeight p y * bernoulliWeight p z *
                (if weight y = weight z then (1 : ℝ) else 0) := by
            rw [← Finset.sum_fiberwise_of_maps_to
              (g := fun y : Fin n →
                Bool => (⟨weight y, Nat.lt_succ_of_le (by simpa using weight_le y)⟩ : Fin (n + 1)))
              (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun _ _ => rfl
            ext y; simp [Fin.ext_iff]
        _ = ∑ k : Fin (n + 1), ∑ y : Fin n → Bool with weight y = k.val,
              ∑ z : Fin n → Bool with weight z = k.val,
                bernoulliWeight p y * bernoulliWeight p z := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y hy => ?_
            have hwy : weight y = k.val := (Finset.mem_filter.1 hy).2
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun z _ => by
              rw [hwy]; by_cases h : weight z = k.val
              · simp [h]
              · simp [h, Ne.symm h]
    rw [hgroup]
    exact Finset.sum_congr rfl fun k _ => (sq _).symm
  -- Apply Chebyshev + Cauchy–Schwarz to `P`.
  have hsumP : ∑ k : Fin (n + 1), P k = 1 := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n → Bool)))
      (t := (Finset.univ : Finset (Fin (n + 1))))
      (g := fun y : Fin n → Bool =>
        (⟨weight y, Nat.lt_succ_of_le (by simpa using weight_le y)⟩ : Fin (n + 1)))
      (fun _ _ => Finset.mem_univ _) (fun y => bernoulliWeight p y)
    have heq : ∑ k : Fin (n + 1), P k = ∑ y : Fin n → Bool, bernoulliWeight p y := by
      rw [← hfib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext y; simp [Fin.ext_iff]
    rw [heq]; simpa [prodWeight_const] using sum_prodWeight (ι := Fin n) (fun _ => p)
  have hvarP : ∑ k : Fin (n + 1), ((k.val : ℝ) - (n : ℝ) * p) ^ 2 * P k =
      (n : ℝ) * p * (1 - p) := by
    rw [← bernoulliAverage_weight_sub_sq n p, bernoulliAverage]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n → Bool)))
      (t := (Finset.univ : Finset (Fin (n + 1))))
      (g := fun y : Fin n → Bool =>
        (⟨weight y, Nat.lt_succ_of_le (by simpa using weight_le y)⟩ : Fin (n + 1)))
      (fun _ _ => Finset.mem_univ _)
      (fun y => bernoulliWeight p y * ((weight y : ℝ) - (n : ℝ) * p) ^ 2)
    rw [← hfib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [P, Finset.mul_sum]
    refine Finset.sum_congr (by ext y; simp [Fin.ext_iff]) fun y hy => ?_
    have hwy : weight y = k.val := congrArg Fin.val (Finset.mem_filter.1 hy).2
    rw [hwy]; ring
  let S : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun k => ((k.val : ℝ) - (n : ℝ) * p) ^ 2 ≤ (n : ℝ)
  have htail : ∑ k ∈ Sᶜ, P k ≤ 1 / 4 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1 : (n : ℝ) * ∑ k ∈ Sᶜ, P k ≤ (n : ℝ) * p * (1 - p) := by
      rw [← hvarP, Finset.mul_sum]
      calc ∑ k ∈ Sᶜ, (n : ℝ) * P k
          ≤ ∑ k ∈ Sᶜ, ((k.val : ℝ) - (n : ℝ) * p) ^ 2 * P k := by
            refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (hP_nn k)
            have hnot : ¬ ((k.val : ℝ) - (n : ℝ) * p) ^ 2 ≤ (n : ℝ) := by
              simpa [S] using hk
            linarith
        _ ≤ ∑ k : Fin (n + 1), ((k.val : ℝ) - (n : ℝ) * p) ^ 2 * P k :=
            Finset.sum_le_univ_sum_of_nonneg fun k => mul_nonneg (sq_nonneg _) (hP_nn k)
    have hpp : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    nlinarith
  have hmass : 3 / 4 ≤ ∑ k ∈ S, P k := by
    have hadd := Finset.sum_add_sum_compl S P
    linarith
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hmass; linarith
  have hS_card : (S.card : ℝ) ≤ 3 * Real.sqrt (n : ℝ) := by
    let kmin := S.min' hS_ne
    let kmax := S.max' hS_ne
    have hmin_mem : kmin ∈ S := Finset.min'_mem S hS_ne
    have hmax_mem : kmax ∈ S := Finset.max'_mem S hS_ne
    have hsub : S.image Fin.val ⊆ Finset.Icc kmin.val kmax.val := by
      intro m hm
      obtain ⟨k, hkS, rfl⟩ := Finset.mem_image.1 hm
      exact Finset.mem_Icc.2 ⟨Finset.min'_le S k hkS, Finset.le_max' S k hkS⟩
    have hmin_le_max : kmin.val ≤ kmax.val := Finset.min'_le S kmax hmax_mem
    have hcle : S.card ≤ kmax.val - kmin.val + 1 := by
      rw [← Finset.card_image_of_injective S Fin.val_injective]
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    have habs_min : |(kmin.val : ℝ) - (n : ℝ) * p| ≤ Real.sqrt (n : ℝ) := by
      have hsq : ((kmin.val : ℝ) - (n : ℝ) * p) ^ 2 ≤ Real.sqrt (n : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg n)]; exact (Finset.mem_filter.1 hmin_mem).2
      have h := sq_le_sq.1 hsq
      rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at h
    have habs_max : |(kmax.val : ℝ) - (n : ℝ) * p| ≤ Real.sqrt (n : ℝ) := by
      have hsq : ((kmax.val : ℝ) - (n : ℝ) * p) ^ 2 ≤ Real.sqrt (n : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg n)]; exact (Finset.mem_filter.1 hmax_mem).2
      have h := sq_le_sq.1 hsq
      rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at h
    have hdiff : (kmax.val : ℝ) - (kmin.val : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h1 := (abs_le.1 habs_min).1
      have h2 := (abs_le.1 habs_max).2
      linarith
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    have hcleR : (S.card : ℝ) ≤ (kmax.val : ℝ) - (kmin.val : ℝ) + 1 := by
      have h1 : (S.card : ℝ) ≤ ((kmax.val - kmin.val + 1 : ℕ) : ℝ) := by exact_mod_cast hcle
      rw [Nat.cast_add, Nat.cast_sub hmin_le_max, Nat.cast_one] at h1
      exact h1
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) P
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsum_sq_ge : (9 / 16 : ℝ) ≤ (3 * Real.sqrt (n : ℝ)) * ∑ k : Fin (n + 1), P k ^ 2 := by
    have h1 : (9 / 16 : ℝ) ≤ (∑ k ∈ S, P k) ^ 2 := by nlinarith
    have h2 : ∑ k ∈ S, P k ^ 2 ≤ ∑ k : Fin (n + 1), P k ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg (P k)
    have h3 : (S.card : ℝ) * ∑ k ∈ S, P k ^ 2 ≤
        (3 * Real.sqrt (n : ℝ)) * ∑ k : Fin (n + 1), P k ^ 2 :=
      mul_le_mul hS_card h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    linarith
  rw [hinf_eq]
  have hden : 0 < 16 * Real.sqrt (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  rw [div_le_iff₀ hden]; linarith

/-- **Proposition D.9** (`appendix/s.unate.tex:370-391`):
the alternating threshold family satisfies `I^Φ[at^(n)] = Θ(√n)`. -/
theorem at_has_large_shapley_value :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * Real.sqrt (n : ℝ) ≤ shapleyTotalInfluence (boolReal (atFun n)) ∧
      shapleyTotalInfluence (boolReal (atFun n)) ≤ C * Real.sqrt (n : ℝ) := by
  refine ⟨3 / 16, 2 * Real.pi, by norm_num, by positivity, fun n hn => ⟨?_, ?_⟩⟩
  · -- Lower bound: all `n + 1` increasing coordinates have equal `p`-biased influence `≥ 3/(16√n)`.
    rw [shapleyTotalInfluence_eq_integral_biasedTotalInfluence]
    have hcont := continuous_biasedTotalInfluence (boolReal (atFun n))
    have hpt (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
        (3 / 16 : ℝ) * Real.sqrt (n : ℝ) ≤ biasedTotalInfluence p (boolReal (atFun n)) := by
      have hsym (r : Fin (n + 1)) :
          biasedInfluence p (boolReal (atFun n)) (Fin.castAdd n r) =
            biasedInfluence p (boolReal (atFun n)) (Fin.castAdd n 0) := by
        let σ : Equiv.Perm (Fin (n + 1 + n)) := Equiv.swap (Fin.castAdd n 0) (Fin.castAdd n r)
        let pull : (Fin (n + 1 + n) → Bool) ≃ (Fin (n + 1 + n) → Bool) :=
          Equiv.arrowCongr σ (Equiv.refl Bool)
        have hinv (x : Fin (n + 1 + n) → Bool) : atFun n (pull x) = atFun n x := by
          simp only [atFun_apply]
          have hpos : (Finset.univ.filter fun j : Fin (n + 1) =>
                pull x (Fin.castAdd n j) = true).card =
              (Finset.univ.filter fun j : Fin (n + 1) =>
                x (Fin.castAdd n j) = true).card := by
            let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 r
            refine Finset.card_bij (fun j _ => τ j) ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              have hEq : σ.symm (Fin.castAdd n j) = Fin.castAdd n (τ j) := by
                dsimp only [σ, τ]
                rw [Equiv.symm_swap]
                by_cases h0 : j = 0
                · subst h0; simp [Equiv.swap_apply_left]
                · by_cases hr : j = r
                  · subst hr; simp [Equiv.swap_apply_right]
                  · rw [Equiv.swap_apply_of_ne_of_ne (fun h => h0 (Fin.castAdd_injective _ _ h))
                      (fun h => hr (Fin.castAdd_injective _ _ h)),
                      Equiv.swap_apply_of_ne_of_ne h0 hr]
              simpa [pull, hEq] using hj
            · intro j₁ _ j₂ _ h; exact τ.injective h
            · intro j hj
              refine ⟨τ.symm j, ?_, τ.apply_symm_apply j⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              have hEq : σ.symm (Fin.castAdd n (τ.symm j)) = Fin.castAdd n j := by
                dsimp only [σ, τ]
                rw [Equiv.symm_swap, Equiv.symm_swap]
                by_cases h0 : j = 0
                · subst h0; simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
                · by_cases hr : j = r
                  · subst hr; simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
                  · rw [Equiv.swap_apply_of_ne_of_ne h0 hr,
                      Equiv.swap_apply_of_ne_of_ne (fun h => h0 (Fin.castAdd_injective _ _ h))
                        (fun h => hr (Fin.castAdd_injective _ _ h))]
              simpa [pull, hEq] using hj
          have hneg : (Finset.univ.filter fun j : Fin n =>
                pull x (Fin.natAdd (n + 1) j) = true) =
              (Finset.univ.filter fun j : Fin n =>
                x (Fin.natAdd (n + 1) j) = true) := by
            ext j
            have hne0 : Fin.natAdd (n + 1) j ≠ Fin.castAdd n 0 := fun h => by
              have := congrArg Fin.val h; simp at this
            have hner : Fin.natAdd (n + 1) j ≠ Fin.castAdd n r := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            simp [pull, σ, Equiv.swap_apply_of_ne_of_ne hne0 hner]
          rw [hpos, hneg]
        rw [biasedInfluence_eq_update, biasedInfluence_eq_update, bernoulliAverage,
          bernoulliAverage, ← pull.sum_comp]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hbw : bernoulliWeight p (pull x) = bernoulliWeight p x := by
          simp only [bernoulliWeight, pull]
          exact σ.symm.prod_comp (fun k => if x k = true then p else 1 - p)
        have hupd (b : Bool) :
            Function.update (pull x) (Fin.castAdd n r) b =
              pull (Function.update x (Fin.castAdd n 0) b) := by
          ext k
          by_cases hk : k = Fin.castAdd n r
          · subst hk
            simp [pull, σ, Equiv.swap_apply_right]
          · rw [Function.update_of_ne hk]
            have hk0 : σ.symm k ≠ Fin.castAdd n 0 := fun h => hk (by
              have := congrArg σ h; simpa [σ] using this)
            simp [pull, Function.update_of_ne hk0]
        simp only [boolReal_eq_bitVal, hbw, hupd true, hupd false, hinv]
      have hge0 := atFun_biasedInfluence_zero_ge hn hp.1 hp.2
      have hsum_pos : ((n + 1 : ℕ) : ℝ) * (3 / (16 * Real.sqrt (n : ℝ))) ≤
          biasedTotalInfluence p (boolReal (atFun n)) := by
        rw [biasedTotalInfluence_eq_sum]
        have hsub : ∑ r : Fin (n + 1),
              biasedInfluence p (boolReal (atFun n)) (Fin.castAdd n r) ≤
            ∑ i : Fin (n + 1 + n), biasedInfluence p (boolReal (atFun n)) i := by
          have hinj : ∑ r : Fin (n + 1),
                biasedInfluence p (boolReal (atFun n)) (Fin.castAdd n r) =
              ∑ i ∈ Finset.univ.image (Fin.castAdd n),
                biasedInfluence p (boolReal (atFun n)) i :=
            (Finset.sum_image (f := fun i => biasedInfluence p (boolReal (atFun n)) i)
              (fun _ _ _ _ h => Fin.castAdd_injective _ _ h)).symm
          rw [hinj]
          exact Finset.sum_le_univ_sum_of_nonneg fun i => biasedInfluence_nonneg hp.1 hp.2 _ i
        calc ((n + 1 : ℕ) : ℝ) * (3 / (16 * Real.sqrt (n : ℝ)))
            = ∑ _r : Fin (n + 1), 3 / (16 * Real.sqrt (n : ℝ)) := by simp
          _ ≤ ∑ r : Fin (n + 1), biasedInfluence p (boolReal (atFun n)) (Fin.castAdd n r) :=
              Finset.sum_le_sum fun r _ => by rw [hsym r]; exact hge0
          _ ≤ biasedTotalInfluence p (boolReal (atFun n)) := hsub
      have hsqrt_le : (3 / 16 : ℝ) * Real.sqrt (n : ℝ) ≤
          ((n + 1 : ℕ) : ℝ) * (3 / (16 * Real.sqrt (n : ℝ))) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < 16 * Real.sqrt (n : ℝ))]
        push_cast; nlinarith
      exact hsqrt_le.trans hsum_pos
    have hint := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_const (μ := volume) (c := (3 / 16 : ℝ) * Real.sqrt (n : ℝ)))
      (hcont.intervalIntegrable 0 1) hpt
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hint
  · -- Upper bound: `π * √(2n + 1) ≤ (2π) * √n` for `n ≥ 1`.
    have h1 := atFun_shapleyTotalInfluence_le n
    have h2 : Real.sqrt ((2 * n + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have hsq : ((2 * n + 1 : ℕ) : ℝ) ≤ (2 * Real.sqrt (n : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        push_cast; linarith
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have h3 := mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
    linarith

/-! ### Proposition D.10: Monotone Functions Are Not Low-Degree Concentrated -/

/-- Exact paired-noise zero probability for `Cslib.BitString.tribes w s` at `p = 1 / 2`:
`Pr[tribes w s x = 0 ∧ tribes w s y = 0] = (1 - 2 * 2^{-w} + 2^{-w} (1 - δ/2)^w)^s`. -/
private theorem tribes_both_false_prob (w s : ℕ) (δ : ℝ) :
    ∑ x : Fin (s * w) → Bool, bernoulliWeight (1 / 2 : ℝ) x *
      ∑ y : Fin (s * w) → Bool, noisyWeight (1 / 2 : ℝ) δ x y *
        (if tribes w s x = false ∧ tribes w s y = false then (1 : ℝ) else 0) =
      (1 - 2 * (2⁻¹ : ℝ) ^ w + (2⁻¹ : ℝ) ^ w * (1 - δ / 2) ^ w) ^ s := by
  let blockEquiv : (Fin s → Fin w → Bool) ≃ (Fin (s * w) → Bool) :=
    (Equiv.curry (Fin s) (Fin w) Bool).symm.trans
      (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))
  let pairWeight (a b : Bool) : ℝ :=
    (if a = true then (1 / 2 : ℝ) else 1 - 1 / 2) * noisyBitWeight (1 / 2 : ℝ) δ a b
  let blockPair (u v : Fin w → Bool) : ℝ := ∏ i : Fin w, pairWeight (u i) (v i)
  have hfactor (u v : Fin s → Fin w → Bool) :
      bernoulliWeight (1 / 2 : ℝ) (blockEquiv u) *
          noisyWeight (1 / 2 : ℝ) δ (blockEquiv u) (blockEquiv v) =
        ∏ j : Fin s, blockPair (u j) (v j) := by
    simp only [bernoulliWeight, noisyWeight_eq_prod, ← Finset.prod_mul_distrib]
    rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
    simp [blockEquiv, pairWeight]
  have hind (u v : Fin s → Fin w → Bool) :
      (if tribes w s (blockEquiv u) = false ∧ tribes w s (blockEquiv v) = false
        then (1 : ℝ) else 0) =
        ∏ j : Fin s, (if (∃ i : Fin w, u j i = false) ∧ (∃ i : Fin w, v j i = false)
          then (1 : ℝ) else 0) := by
    have hfalse (z : Fin s → Fin w → Bool) :
        tribes w s (blockEquiv z) = false ↔ ∀ j : Fin s, ∃ i : Fin w, z j i = false := by
      rw [Bool.eq_false_iff, ne_eq, tribes_eq_true_iff]
      push Not
      refine forall_congr' fun j => exists_congr fun i => ?_
      simp [blockEquiv]
    by_cases h : ∀ j : Fin s, (∃ i : Fin w, u j i = false) ∧ (∃ i : Fin w, v j i = false)
    · have hu : tribes w s (blockEquiv u) = false := (hfalse u).2 fun j => (h j).1
      have hv : tribes w s (blockEquiv v) = false := (hfalse v).2 fun j => (h j).2
      simp only [hu, hv, and_self, ↓reduceIte]
      exact (Finset.prod_eq_one fun j _ => ite_eq_left (h j)).symm
    · have hnot : ¬ (tribes w s (blockEquiv u) = false ∧ tribes w s (blockEquiv v) = false) := by
        rintro ⟨hu, hv⟩
        exact h fun j => ⟨(hfalse u).1 hu j, (hfalse v).1 hv j⟩
      simp only [hnot, ↓reduceIte]
      push Not at h
      obtain ⟨j₀, hj₀⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by
        have hfail : ¬ ((∃ i, u j₀ i = false) ∧ (∃ i, v j₀ i = false)) :=
          fun ⟨h1, i, hi⟩ => hj₀ h1 i hi
        exact ite_eq_right hfail)).symm
  have hsingle :
      ∑ u : Fin w → Bool, ∑ v : Fin w → Bool,
          blockPair u v * (if (∃ i : Fin w, u i = false) ∧ (∃ i : Fin w, v i = false)
            then (1 : ℝ) else 0) =
        1 - 2 * (2⁻¹ : ℝ) ^ w + (2⁻¹ : ℝ) ^ w * (1 - δ / 2) ^ w := by
    let allT : Fin w → Bool := fun _ => true
    have hie (u v : Fin w → Bool) :
        (if (∃ i : Fin w, u i = false) ∧ (∃ i : Fin w, v i = false) then (1 : ℝ) else 0) =
          1 - (if u = allT then 1 else 0) - (if v = allT then 1 else 0) +
            (if u = allT ∧ v = allT then 1 else 0) := by
      have hne (z : Fin w → Bool) : (∃ i : Fin w, z i = false) ↔ z ≠ allT := by
        constructor
        · rintro ⟨i, hi⟩ h; have := congrFun h i; simp [allT, hi] at this
        · intro h; by_contra hall; push Not at hall
          exact h (funext fun i => Bool.eq_true_of_not_eq_false (hall i))
      by_cases hu : u = allT <;> by_cases hv : v = allT <;>
        simp [hne u, hne v, hu, hv]
    simp_rw [hie, mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hsum_all : ∑ u : Fin w → Bool, ∑ v : Fin w → Bool, blockPair u v = 1 := by
      have h1 : ∑ u : Fin w → Bool, ∑ v : Fin w → Bool, blockPair u v =
          ∏ _i : Fin w, ∑ a : Bool, ∑ b : Bool, pairWeight a b := by
        have hrhs : ∏ _i : Fin w, ∑ a : Bool, ∑ b : Bool, pairWeight a b =
            ∏ _i : Fin w, ∑ ab : Bool × Bool, pairWeight ab.1 ab.2 := by
          refine Finset.prod_congr rfl fun _ _ => (Fintype.sum_prod_type' _).symm
        rw [← Fintype.sum_prod_type', hrhs, Fintype.prod_sum]
        refine Finset.sum_bij (fun p _ => fun i => (p.1 i, p.2 i)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ _ p₂ _ h
          exact Prod.ext (funext fun i => congrArg Prod.fst (congrFun h i))
            (funext fun i => congrArg Prod.snd (congrFun h i))
        · intro f _; exact ⟨(fun i => (f i).1, fun i => (f i).2), Finset.mem_univ _, rfl⟩
        · intro p _; rfl
      rw [h1]
      refine Finset.prod_eq_one fun _ _ => ?_
      simp [pairWeight, noisyBitWeight_eq]; ring
    have hsum_uT : ∑ u : Fin w → Bool, ∑ v : Fin w → Bool,
          blockPair u v * (if u = allT then (1 : ℝ) else 0) = (2⁻¹ : ℝ) ^ w := by
      rw [Finset.sum_eq_single allT]
      · simp only [↓reduceIte, mul_one]
        have h1 : ∑ v : Fin w → Bool, blockPair allT v =
            ∏ _i : Fin w, ∑ b : Bool, pairWeight true b :=
          (Fintype.prod_sum fun (_ : Fin w) (b : Bool) => pairWeight true b).symm
        rw [h1]
        have hbit : ∑ b : Bool, pairWeight true b = (2⁻¹ : ℝ) := by
          simp [pairWeight, noisyBitWeight_eq]; ring
        simp_rw [hbit, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      · intro u _ hu; simp [hu]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsum_vT : ∑ u : Fin w → Bool, ∑ v : Fin w → Bool,
          blockPair u v * (if v = allT then (1 : ℝ) else 0) = (2⁻¹ : ℝ) ^ w := by
      rw [Finset.sum_comm, Finset.sum_eq_single allT]
      · simp only [↓reduceIte, mul_one]
        have h1 : ∑ u : Fin w → Bool, blockPair u allT =
            ∏ _i : Fin w, ∑ a : Bool, pairWeight a true :=
          (Fintype.prod_sum fun (_ : Fin w) (a : Bool) => pairWeight a true).symm
        rw [h1]
        have hbit : ∑ a : Bool, pairWeight a true = (2⁻¹ : ℝ) := by
          simp [pairWeight, noisyBitWeight_eq]; ring
        simp_rw [hbit, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      · intro v _ hv; simp [hv]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsum_both : ∑ u : Fin w → Bool, ∑ v : Fin w → Bool,
          blockPair u v * (if u = allT ∧ v = allT then (1 : ℝ) else 0) =
          (2⁻¹ : ℝ) ^ w * (1 - δ / 2) ^ w := by
      rw [Finset.sum_eq_single allT]
      · rw [Finset.sum_eq_single allT]
        · simp only [and_self, ↓reduceIte, mul_one, blockPair, allT, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, ← mul_pow]
          congr 1; simp only [pairWeight, noisyBitWeight_eq, ↓reduceIte]; ring
        · intro v _ hv; simp [hv]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro u _ hu; simp [hu]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum_all, hsum_uT, hsum_vT, hsum_both]; ring
  rw [← blockEquiv.sum_comp]
  simp_rw [Finset.mul_sum]
  have hrew : ∑ u : Fin s → Fin w → Bool, ∑ y : Fin (s * w) → Bool,
        bernoulliWeight (1 / 2 : ℝ) (blockEquiv u) *
          (noisyWeight (1 / 2 : ℝ) δ (blockEquiv u) y *
            (if tribes w s (blockEquiv u) = false ∧ tribes w s y = false then (1 : ℝ) else 0)) =
      ∑ u : Fin s → Fin w → Bool, ∑ v : Fin s → Fin w → Bool,
        ∏ j : Fin s, (blockPair (u j) (v j) *
          (if (∃ i : Fin w, u j i = false) ∧
            (∃ i : Fin w, v j i = false) then (1 : ℝ) else 0)) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← blockEquiv.sum_comp]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← mul_assoc, hfactor u v, hind u v, Finset.prod_mul_distrib]
  rw [hrew]
  have hprod : ∑ u : Fin s → Fin w → Bool, ∑ v : Fin s → Fin w → Bool,
        ∏ j : Fin s, (blockPair (u j) (v j) *
          (if (∃ i : Fin w, u j i = false) ∧ (∃ i : Fin w, v j i = false) then (1 : ℝ) else 0)) =
      ∏ _j : Fin s, ∑ u : Fin w → Bool, ∑ v : Fin w → Bool,
        blockPair u v *
          (if (∃ i : Fin w, u i = false) ∧ (∃ i : Fin w, v i = false) then (1 : ℝ) else 0) := by
    have hrhs : ∏ _j : Fin s, ∑ u : Fin w → Bool, ∑ v : Fin w → Bool,
          blockPair u v *
            (if (∃ i : Fin w, u i = false) ∧ (∃ i : Fin w, v i = false) then (1 : ℝ) else 0) =
        ∏ _j : Fin s, ∑ uv : (Fin w → Bool) × (Fin w → Bool),
          blockPair uv.1 uv.2 *
            (if (∃ i : Fin w, uv.1 i = false) ∧ (∃ i : Fin w, uv.2 i = false)
              then (1 : ℝ) else 0) := by
      refine Finset.prod_congr rfl fun _ _ => (Fintype.sum_prod_type' _).symm
    rw [← Fintype.sum_prod_type', hrhs, Fintype.prod_sum]
    refine Finset.sum_bij (fun p _ => fun j => (p.1 j, p.2 j)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ _ p₂ _ h
      exact Prod.ext (funext fun j => congrArg Prod.fst (congrFun h j))
        (funext fun j => congrArg Prod.snd (congrFun h j))
    · intro f _; exact ⟨(fun j => (f j).1, fun j => (f j).2), Finset.mem_univ _, rfl⟩
    · intro p _; rfl
  rw [hprod, hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Proposition D.10** (`appendix/s.unate.tex:393-424`):
there exists `ε > 0` such that for every `d ≥ 1`, there is a monotone Boolean function `f`
satisfying `∑_{|S| > d} f̂^{(1/2)}(S)^2 > ε`. -/
theorem monotone_not_low_degree_concentrated :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℕ, 1 ≤ d →
      ∃ (n : ℕ) (f : (Fin n → Bool) → Bool), Monotone f ∧
        ε < ∑ S : Finset (Fin n) with d < S.card,
          biasedFourierCoeff (1 / 2 : ℝ) (boolReal f) S ^ 2 := by
  refine ⟨1 / 50, by norm_num, fun d hd => ?_⟩
  let δ : ℝ := 1 / (100 * (d : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 100 := by
    dsimp only [δ]
    have h1 : (100 : ℝ) ≤ 100 * (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) h1
  have hbase_pos : 0 < 1 - δ / 2 := by linarith
  have hbase_lt1 : 1 - δ / 2 < 1 := by linarith
  obtain ⟨w₀, hw₀⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hbase_lt1
  let w : ℕ := max 4 w₀
  have hw4 : 4 ≤ w := le_max_left 4 w₀
  have hw_pow : (1 - δ / 2) ^ w ≤ 1 / 2 :=
    (pow_le_pow_of_le_one hbase_pos.le hbase_lt1.le (le_max_right 4 w₀)).trans hw₀.le
  let s : ℕ := tribesSize w
  refine ⟨s * w, tribes w s, monotone_tribes w s, ?_⟩
  have hu_le : (2⁻¹ : ℝ) ^ w ≤ 1 / 16 := by
    have h1 : (2⁻¹ : ℝ) ^ w ≤ (2⁻¹ : ℝ) ^ 4 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hw4
    norm_num at h1 ⊢; exact h1
  have hu_pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ w := by positivity
  -- Lower bound `NS_{1 - δ}^{(1/2)}[tribes w s] ≥ 7 / 100`.
  have hNS_ge : (7 / 100 : ℝ) ≤ biasedNoiseSensitivity (1 / 2 : ℝ) δ (tribes w s) := by
    have hge_one_sided :
        (∑ x : Fin (s * w) → Bool, bernoulliWeight (1 / 2 : ℝ) x *
          (if tribes w s x = false then (1 : ℝ) else 0)) -
        (∑ x : Fin (s * w) → Bool, bernoulliWeight (1 / 2 : ℝ) x *
          ∑ y : Fin (s * w) → Bool, noisyWeight (1 / 2 : ℝ) δ x y *
            (if tribes w s x = false ∧ tribes w s y = false then (1 : ℝ) else 0)) ≤
        biasedNoiseSensitivity (1 / 2 : ℝ) δ (tribes w s) := by
      have hterm1 : ∑ x : Fin (s * w) → Bool, bernoulliWeight (1 / 2 : ℝ) x *
            (if tribes w s x = false then (1 : ℝ) else 0) =
          ∑ x : Fin (s * w) → Bool, bernoulliWeight (1 / 2 : ℝ) x *
            ∑ y : Fin (s * w) → Bool, noisyWeight (1 / 2 : ℝ) δ x y *
              (if tribes w s x = false then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul, sum_noisyWeight_right, one_mul]
      rw [hterm1, ← Finset.sum_sub_distrib, biasedNoiseSensitivity_eq]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_)
        (bernoulliWeight_nonneg (by norm_num) (by norm_num) x)
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_
        (noisyWeight_nonneg (by norm_num) (by norm_num) hδ0.le (by linarith) x y)
      cases tribes w s x <;> cases tribes w s y <;> simp
    -- First term = `(1 - 2^{-w})^s ≥ 1 / 2` via `expect_bitVal_tribes`.
    have hprob0 : ∑ x : Fin (s * w) → Bool, bernoulliWeight (1 / 2 : ℝ) x *
          (if tribes w s x = false then (1 : ℝ) else 0) = (1 - (2⁻¹ : ℝ) ^ w) ^ s := by
      have hexp := expect_bitVal_tribes w s
      have hber_eq : bernoulliAverage (1 / 2 : ℝ) (boolReal (tribes w s)) =
          𝔼 x, bitVal ℝ (tribes w s x) :=
        bernoulliAverage_one_half (boolReal (tribes w s))
      have hcomp : ∑ x : Fin (s * w) → Bool, bernoulliWeight (1 / 2 : ℝ) x *
            (if tribes w s x = false then (1 : ℝ) else 0) =
          1 - bernoulliAverage (1 / 2 : ℝ) (boolReal (tribes w s)) := by
        have h1 : ∀ x : Fin (s * w) → Bool,
            (if tribes w s x = false then (1 : ℝ) else 0) = 1 - boolReal (tribes w s) x :=
          fun x => by cases ht : tribes w s x <;> simp [ht]
        simp_rw [h1, mul_sub, mul_one, Finset.sum_sub_distrib]
        have hs1 : ∑ x : Fin (s * w) → Bool, bernoulliWeight (1 / 2 : ℝ) x = 1 := by
          simpa [prodWeight_const] using sum_prodWeight (ι := Fin (s * w)) (fun _ => (1 / 2 : ℝ))
        rw [hs1]; rfl
      rw [hcomp, hber_eq, hexp]; ring
    have hprob0_ge : (1 / 2 : ℝ) ≤ (1 - (2⁻¹ : ℝ) ^ w) ^ s := one_div_two_le_pow_tribesSize w
    -- Second term ≤ `(1 - 3/2 * 2^{-w})^s ≤ 43 / 100`.
    have hprob00_le :
        (1 - 2 * (2⁻¹ : ℝ) ^ w + (2⁻¹ : ℝ) ^ w * (1 - δ / 2) ^ w) ^ s ≤ 43 / 100 := by
      set u := (2⁻¹ : ℝ) ^ w
      have hbase_le : 1 - 2 * u + u * (1 - δ / 2) ^ w ≤ 1 - (3 / 2) * u := by nlinarith
      have hbase_nn : 0 ≤ 1 - 2 * u + u * (1 - δ / 2) ^ w := by
        nlinarith [pow_nonneg hbase_pos.le w]
      have h1 : (1 - 2 * u + u * (1 - δ / 2) ^ w) ^ s ≤ (1 - (3 / 2) * u) ^ s :=
        pow_le_pow_left₀ hbase_nn hbase_le s
      have hpoly : (1 - (3 / 2) * u) ^ 2 ≤ (1 - u) ^ 3 := by
        have : (1 - u) ^ 3 - (1 - (3 / 2) * u) ^ 2 = u ^ 2 * (3 / 4 - u) := by ring
        nlinarith [sq_nonneg u]
      have hpow_sq : ((1 - (3 / 2) * u) ^ s) ^ 2 ≤ ((1 - u) ^ s) ^ 3 := by
        calc ((1 - (3 / 2) * u) ^ s) ^ 2
            = ((1 - (3 / 2) * u) ^ 2) ^ s := by rw [← pow_mul, mul_comm s 2, pow_mul]
          _ ≤ ((1 - u) ^ 3) ^ s := pow_le_pow_left₀ (sq_nonneg _) hpoly s
          _ = ((1 - u) ^ s) ^ 3 := by rw [← pow_mul, mul_comm 3 s, pow_mul]
      have h1u_lt : (1 - u) ^ s ≤ 9 / 16 := by
        have hlt := pow_tribesSize_add_one_lt_one_div_two w
        change (1 - u) ^ (s + 1) < 1 / 2 at hlt
        rw [pow_succ] at hlt
        nlinarith
      have hsq43 : ((1 - (3 / 2) * u) ^ s) ^ 2 ≤ (43 / 100 : ℝ) ^ 2 := by
        have h1u_nn : 0 ≤ (1 - u) ^ s := pow_nonneg (by linarith) s
        have hcub : ((1 - u) ^ s) ^ 3 ≤ (9 / 16 : ℝ) ^ 3 := pow_le_pow_left₀ h1u_nn h1u_lt 3
        norm_num at hcub ⊢; linarith
      have hle43 : (1 - (3 / 2) * u) ^ s ≤ 43 / 100 := by
        have habs := sq_le_sq.1 hsq43
        rw [abs_of_nonneg (pow_nonneg (by linarith) s), abs_of_nonneg (by norm_num)] at habs
        exact habs
      exact h1.trans hle43
    rw [hprob0, tribes_both_false_prob] at hge_one_sided
    linarith
  -- Convert noise sensitivity lower bound into Fourier tail lower bound via Proposition 2.7 / 2.8.
  rw [biasedNoiseSensitivity_eq_two_mul_sum_fourier (by norm_num) (by norm_num)] at hNS_ge
  have hsplit : ∑ S : Finset (Fin (s * w)),
        (1 - (1 - δ) ^ S.card) * biasedFourierCoeff (1 / 2 : ℝ) (boolReal (tribes w s)) S ^ 2 =
      (∑ S with S.card ≤ d,
        (1 - (1 - δ) ^ S.card) * biasedFourierCoeff (1 / 2 : ℝ) (boolReal (tribes w s)) S ^ 2) +
      ∑ S with d < S.card,
        (1 - (1 - δ) ^ S.card) * biasedFourierCoeff (1 / 2 : ℝ) (boolReal (tribes w s)) S ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p :=
      fun S : Finset (Fin (s * w)) => S.card ≤ d)]
    congr 1; refine Finset.sum_congr (by ext S; simp [not_le]) fun _ _ => rfl
  have hlow : ∑ S with S.card ≤ d,
        (1 - (1 - δ) ^ S.card) * biasedFourierCoeff (1 / 2 : ℝ) (boolReal (tribes w s)) S ^ 2 ≤
      1 / 100 := by
    have hbern (m : ℕ) : 1 - (m : ℝ) * δ ≤ (1 - δ) ^ m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Nat.cast_add, Nat.cast_one]
        have h1 : (1 - (m : ℝ) * δ) * (1 - δ) ≤ (1 - δ) ^ m * (1 - δ) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg δ)]
    have hparseval : ∑ S : Finset (Fin (s * w)),
        biasedFourierCoeff (1 / 2 : ℝ) (boolReal (tribes w s)) S ^ 2 ≤ 1 := by
      rw [← biased_parseval (by norm_num) (by norm_num)]
      calc bernoulliAverage (1 / 2 : ℝ) (fun x => boolReal (tribes w s) x ^ 2)
          ≤ bernoulliAverage (1 / 2 : ℝ) (fun _ => (1 : ℝ)) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (by
                dsimp only; rw [boolReal_sq]
                cases ht : tribes w s x <;> norm_num [ht])
              (bernoulliWeight_nonneg (by norm_num) (by norm_num) x)
        _ = 1 := by
            simp only [bernoulliAverage, mul_one]
            simpa [prodWeight_const] using sum_prodWeight (ι := Fin (s * w)) (fun _ => (1 / 2 : ℝ))
    calc ∑ S with S.card ≤ d,
            (1 - (1 - δ) ^ S.card) * biasedFourierCoeff (1 / 2 : ℝ) (boolReal (tribes w s)) S ^ 2
        ≤ ∑ S with S.card ≤ d,
            (1 / 100 : ℝ) * biasedFourierCoeff (1 / 2 : ℝ) (boolReal (tribes w s)) S ^ 2 := by
          refine Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hSd : (S.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hS).2
          have h1 := hbern S.card
          have h2 : (S.card : ℝ) * δ ≤ 1 / 100 := by
            dsimp only [δ]
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
      _ = (1 / 100 : ℝ) * ∑ S with S.card ≤ d,
            biasedFourierCoeff (1 / 2 : ℝ) (boolReal (tribes w s)) S ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / 100 : ℝ) * 1 := mul_le_mul_of_nonneg_left
            ((Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans hparseval) (by norm_num)
      _ = 1 / 100 := mul_one _
  have hhi : ∑ S with d < S.card,
        (1 - (1 - δ) ^ S.card) * biasedFourierCoeff (1 / 2 : ℝ) (boolReal (tribes w s)) S ^ 2 ≤
      ∑ S with d < S.card, biasedFourierCoeff (1 / 2 : ℝ) (boolReal (tribes w s)) S ^ 2 := by
    refine Finset.sum_le_sum fun S _ => ?_
    have h1 : 1 - (1 - δ) ^ S.card ≤ 1 := by
      have : 0 ≤ (1 - δ) ^ S.card := pow_nonneg (by linarith) _
      linarith
    exact mul_le_of_le_one_left (sq_nonneg _) h1
  linarith

/-! ### Theorem 1.1: Unified Biased-Distribution Hardness for Unate and PTF PCSPs -/

/-- **Theorem 1.1** (`intro/main.tex:85-91`):
suppose `(𝒜, ℬ)` is either a Unate PCSP template or a Polynomial Threshold PCSP template. If there
exist `p ∈ (0, 1)` and `δ > 0` such that every polymorphism `f ∈ Pol(𝒜, ℬ)` has a coordinate with
`p`-biased influence at least `δ`, then `PCSP(𝒜, ℬ)` is `NP`-hard assuming the Rich 2-to-1
Conjecture. -/
theorem hardness_for_ptfs_and_unate_biased_distribution {sig : List ℕ}
    (𝒜 ℬ : RelStruct Bool sig) (hAB : HasHom 𝒜 ℬ)
    (hclass : IsUnatePCSP 𝒜 ℬ ∨ IsPTFPCSP 𝒜 ℬ) (hRich : Rich2To1Conjecture)
    {p δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hδ : 0 < δ)
    (hinf : ∀ {n : ℕ} (hn : 0 < n) (f : (Fin n → Bool) → Bool), (Pol 𝒜 ℬ).mem hn f →
      ∃ i : Fin n, δ ≤ biasedInfluence p (boolReal f) i) :
    PromiseProblem.NPHard (FinRelInstance.encoding sig) (PCSP 𝒜 ℬ hAB) := by
  rcases hclass with hun | hPTF
  · exact hardness_for_unate_over_cube 𝒜 ℬ hAB hun hRich hp0 hp1 hδ hinf
  · exact hardness_for_ptfs_over_cube 𝒜 ℬ hAB hPTF hRich hp0 hp1 hδ hinf

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Every polymorphism of `(T^≤, T^≤)` (`Bool; ≤, 1in3`) is a dictator `x ↦ x i`. -/
theorem pol_relStructTLe_self_eq_dictators {n : ℕ} (hn : 0 < n)
    {f : (Fin n → Bool) → Bool} (hf : (Pol relStructTLe relStructTLe).mem hn f) :
    ∃ i : Fin n, f = fun x => x i := by
  have hmono : Monotone f := fun x y hxy =>
    hf ⟨0, by decide⟩ (fun r j => ![x j, y j] r) fun j => by change x j ≤ y j; exact hxy j
  have h1in3 (x y z : Fin n → Bool)
      (h : ∀ j : Fin n, (x j = true ∧ y j = false ∧ z j = false) ∨
        (x j = false ∧ y j = true ∧ z j = false) ∨
        (x j = false ∧ y j = false ∧ z j = true)) :
      (f x = true ∧ f y = false ∧ f z = false) ∨
      (f x = false ∧ f y = true ∧ f z = false) ∨
      (f x = false ∧ f y = false ∧ f z = true) :=
    hf ⟨1, by decide⟩ (fun r j => ![x j, y j, z j] r) fun j => h j
  -- `f(0) = false` and `f(1) = true`.
  have hf01 : f (fun _ => false) = false ∧ f (fun _ => true) = true := by
    have h := h1in3 (fun _ => true) (fun _ => false) (fun _ => false) (fun _ => Or.inl ⟨rfl, rfl,
      rfl⟩)
    rcases h with ⟨h1, h0, _⟩ | ⟨_, h0, h0'⟩ | ⟨_, h0, h0'⟩
    · exact ⟨h0, h1⟩
    · rw [h0] at h0'; exact absurd h0' Bool.false_ne_true.symm
    · rw [h0] at h0'; exact absurd h0' Bool.false_ne_true
  -- Self-duality: `f(!x) = !f(x)`.
  have hdual (x : Fin n → Bool) : f (fun j => !x j) = !f x := by
    have h := h1in3 x (fun j => !x j) (fun _ => false) fun j => by
      cases x j
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl, rfl⟩
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, _, h3⟩
    · simp [h1, h2]
    · simp [h1, h2]
    · rw [hf01.1] at h3; exact absurd h3 Bool.false_ne_true
  -- Choose a minimal-cardinality `S ⊆ Fin n` with `f(1_S) = true`.
  let ind (S : Finset (Fin n)) : Fin n → Bool := fun j => decide (j ∈ S)
  let Good : Finset (Finset (Fin n)) := Finset.univ.filter fun S => f (ind S) = true
  have hGood_ne : Good.Nonempty := ⟨Finset.univ, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    have : ind Finset.univ = fun _ => true := funext fun j => by simp [ind]
    rw [this]; exact hf01.2⟩⟩
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image Good Finset.card hGood_ne
  have hfS : f (ind S) = true := (Finset.mem_filter.1 hS_mem).2
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ind S = fun _ => false := funext fun j => by simp [ind, hemp]
    rw [this, hf01.1] at hfS; exact Bool.false_ne_true hfS
  obtain ⟨i, hiS⟩ := hS_ne
  have hS_eq : S = {i} := by
    by_contra hne
    have hlt1 : ({i} : Finset (Fin n)).card < S.card := by
      have hsub : {i} ⊆ S := Finset.singleton_subset_iff.2 hiS
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h => hne h.symm⟩)
    have hlt2 : (S.erase i).card < S.card := Finset.card_erase_lt_of_mem hiS
    have hfa : f (ind {i}) = false := by
      by_contra h1
      have hmem : ({i} : Finset (Fin n)) ∈ Good :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false h1⟩
      exact not_le_of_gt hlt1 (hS_min _ hmem)
    have hfb : f (ind (S.erase i)) = false := by
      by_contra h1
      have hmem : S.erase i ∈ Good :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false h1⟩
      exact not_le_of_gt hlt2 (hS_min _ hmem)
    have hfc : f (ind Sᶜ) = false := by
      have heq : ind Sᶜ = fun j => !(ind S j) := funext fun j => by
        by_cases hj : j ∈ S <;> simp [ind, hj]
      rw [heq, hdual, hfS]; rfl
    have h3 := h1in3 (ind {i}) (ind (S.erase i)) (ind Sᶜ) fun j => by
      by_cases hj : j = i
      · subst hj; exact Or.inl ⟨by simp [ind], by simp [ind], by simp [ind, hiS]⟩
      · by_cases hjS : j ∈ S
        · exact Or.inr (Or.inl ⟨by simp [ind, hj], by simp [ind, hj, hjS], by simp [ind, hjS]⟩)
        · exact Or.inr (Or.inr ⟨by simp [ind, hj], by simp [ind, hjS], by simp [ind, hjS]⟩)
    rcases h3 with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ <;> simp_all
  have hfi : f (ind {i}) = true := by rwa [← hS_eq]
  refine ⟨i, funext fun x => ?_⟩
  cases hxi : x i
  · have hle : x ≤ fun j => !(ind {i} j) := fun j => by
      by_cases hj : j = i
      · subst hj; simp [ind, hxi]
      · simp [ind, hj]
    have hfle := hmono hle
    rw [hdual, hfi] at hfle
    exact Bool.eq_false_of_le_false hfle
  · have hle : ind {i} ≤ x := fun j => by
      by_cases hj : j = i
      · subst hj; simp [ind, hxi]
      · simp [ind, hj]
    have hfle := hmono hle
    rw [hfi] at hfle
    exact Bool.eq_true_of_true_le hfle

/-- Joint non-vacuity witness for **Theorems 1.1, 4.1, 4.2, 5.3, and 5.6**:
the concrete Boolean PCSP template `(T^≤, T^≤)` (`Bool; ≤, 1in3`) has a homomorphism, is
simultaneously Ordered, Unate, and a degree-1 Polynomial Threshold PCSP, has polymorphisms of
arbitrarily large arity (e.g. `n = 5`), and every polymorphism has both `p`-biased influence `1`
(for every `p ∈ (0, 1)`) and Shapley influence `1`. -/
theorem headline_hardness_nonvacuity :
    HasHom relStructTLe relStructTLe ∧
    IsOrderedPCSP relStructTLe relStructTLe ∧
    IsUnatePCSP relStructTLe relStructTLe ∧
    IsPTFPCSP relStructTLe relStructTLe ∧
    (∀ (p : ℝ), 0 < p → p < 1 →
      ∀ {n : ℕ} (hn : 0 < n) (f : (Fin n → Bool) → Bool),
        (Pol relStructTLe relStructTLe).mem hn f →
          ∃ i : Fin n, 1 ≤ biasedInfluence p (boolReal f) i) ∧
    (∀ {n : ℕ} (hn : 0 < n) (f : (Fin n → Bool) → Bool),
      (Pol relStructTLe relStructTLe).mem hn f →
        ∃ i : Fin n, 1 ≤ shapleyInfluence (boolReal f) i) := by
  have hhom : HasHom relStructTLe relStructTLe := ⟨id, fun _ _ h => h⟩
  have hord : IsOrderedPCSP relStructTLe relStructTLe := fun {n} hn f hf => by
    obtain ⟨i, rfl⟩ := pol_relStructTLe_self_eq_dictators hn hf
    exact fun x y hxy => hxy i
  have hun : IsUnatePCSP relStructTLe relStructTLe := fun {n} hn f hf =>
    (hord hn f hf).isUnate
  have hptf : IsPTFPCSP relStructTLe relStructTLe := by
    refine ⟨1, le_rfl, fun {n} hn f hf => ?_⟩
    obtain ⟨i, rfl⟩ := pol_relStructTLe_self_eq_dictators hn hf
    refine isPTF_iff.2 ⟨chi ℝ {i}, fun S hS => ?_, fun x => ?_⟩
    · rw [fourierCoeff_chi]
      have hne : ({i} : Finset (Fin n)) ≠ S := fun h => by subst h; simp at hS
      simp [hne]
    · simp only [chi_singleton]
      cases x i <;> norm_num [signVal]
  have hbi : ∀ (p : ℝ), 0 < p → p < 1 →
      ∀ {n : ℕ} (hn : 0 < n) (f : (Fin n → Bool) → Bool),
        (Pol relStructTLe relStructTLe).mem hn f →
          ∃ i : Fin n, 1 ≤ biasedInfluence p (boolReal f) i := by
    intro p _ _ n hn f hf
    obtain ⟨i, rfl⟩ := pol_relStructTLe_self_eq_dictators hn hf
    refine ⟨i, le_of_eq ?_⟩
    symm
    rw [biasedInfluence_eq_update]
    simp only [boolReal_eq_bitVal, Function.update_self, bitVal, ↓reduceIte, Bool.false_eq_true,
      sub_zero, one_pow, bernoulliAverage, mul_one]
    simpa [prodWeight_const] using sum_prodWeight (ι := Fin n) (fun _ => p)
  have hsh : ∀ {n : ℕ} (hn : 0 < n) (f : (Fin n → Bool) → Bool),
      (Pol relStructTLe relStructTLe).mem hn f →
        ∃ i : Fin n, 1 ≤ shapleyInfluence (boolReal f) i := by
    intro n hn f hf
    obtain ⟨i, rfl⟩ := pol_relStructTLe_self_eq_dictators hn hf
    refine ⟨i, le_of_eq ?_⟩
    symm
    rw [shapleyInfluence_eq_integral_biasedInfluence]
    have hconst (p : ℝ) : biasedInfluence p (boolReal (fun x : Fin n → Bool => x i)) i = 1 := by
      rw [biasedInfluence_eq_update]
      simp only [boolReal_eq_bitVal, Function.update_self, bitVal, ↓reduceIte, Bool.false_eq_true,
        sub_zero, one_pow, bernoulliAverage, mul_one]
      simpa [prodWeight_const] using sum_prodWeight (ι := Fin n) (fun _ => p)
    simp_rw [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  exact ⟨hhom, hord, hun, hptf, hbi, hsh⟩

end Papers.arxiv_2604_22742
