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

public import Papers.arxiv_2604_22742.Defs

/-!
# Influence Preservation under Random 2-to-1 Minors (Section 3 & Appendix A)

This module formalizes Section 3 and Appendix A of Demian Banakh and Katzper Michno,
*Boolean PCSPs through the lens of Fourier Analysis* (`arXiv:2604.22742`):

* Families of probability distributions on `{0, 1}^n` (`DistFamily`), pull-back distributions
  (`pullbackDist`), symmetric pull-back formula (`pullbackDist_symmetric_eq`), and reasonable /
  uniformly reasonable families (`IsReasonable`, `IsUniformlyReasonable`).
* **Formalization Note disproof** (`not_literalPullbackCompat_biased_half`): refutation of the
  reversed literal inequality `Ω(x) ≥ C · PB^Ω(x)` in `s.reasonable_distributions.tex:30` for
  the uniform distribution `μ_{1/2}`, together with the intended direction `PB^Ω(x) ≥ C · Ω(x)`
  used throughout the proofs of Propositions 3.3, 3.5, and Lemma A.5.
* Claims A.1–A.2, Lemmas A.3–A.5, and the **Influence Preservation Lemma** (Lemma 3.2,
  `influence_preservation_lemma`, plus its uniform version `uniform_influence_preservation_lemma`).
* **Proposition 3.3** (`biased_isReasonable`, `biased_isUniformlyReasonable`) and
  **Theorem 3.4** (`cube_influence_preservation`: Cube Influence Preservation).
* **Proposition 3.5** (`shapley_isReasonable`), **Theorem 3.6**
  (`shapley_influence_preservation`: Shapley Influence Preservation), and **Theorem 3.1**
  (`conditional_sv_preservation`, `[Lemma 4.4]{brakensiek2021conditional}`).
-/

public section

open scoped BigOperators
open Finset Cslib.BitString MeasureTheory

namespace Papers.arxiv_2604_22742

/-! ### Distribution families and pull-back distributions -/

/-- A family `Ω = {Ω_n : n ≥ 1}` of probability distributions on `{0, 1}^n`. -/
@[ext]
structure DistFamily where
  /-- Point probability mass `Ω_n(x)`. -/
  weight : (n : ℕ) → (Fin n → Bool) → ℝ
  /-- Nonnegativity of point masses. -/
  nonneg : ∀ (n : ℕ) (x : Fin n → Bool), 0 ≤ weight n x
  /-- Unit total mass on `{0, 1}^n` for `n ≥ 1`. -/
  sum_eq_one : ∀ (n : ℕ), 0 < n → ∑ x : Fin n → Bool, weight n x = 1

/-- Event probability `Ω_n(S) = ∑_{x ∈ S} Ω_n(x)`. -/
@[expose] def DistFamily.prob (Ω : DistFamily) {n : ℕ} (S : Finset (Fin n → Bool)) : ℝ :=
  ∑ x ∈ S, Ω.weight n x

theorem DistFamily.prob_eq_sum (Ω : DistFamily) {n : ℕ} (S : Finset (Fin n → Bool)) :
    Ω.prob S = ∑ x ∈ S, Ω.weight n x := rfl

/-- Symmetry: `Ω_n(x)` depends only on Hamming weight `|x|`. -/
@[expose] def DistFamily.IsSymmetric (Ω : DistFamily) : Prop :=
  ∀ {n : ℕ} (x y : Fin n → Bool),
    Cslib.BitString.weight x = Cslib.BitString.weight y → Ω.weight n x = Ω.weight n y

theorem DistFamily.prob_nonneg (Ω : DistFamily) {n : ℕ} (S : Finset (Fin n → Bool)) :
    0 ≤ Ω.prob S :=
  Finset.sum_nonneg fun x _ => Ω.nonneg n x

theorem DistFamily.prob_le_one (Ω : DistFamily) {n : ℕ} (hn : 0 < n)
    (S : Finset (Fin n → Bool)) : Ω.prob S ≤ 1 := by
  calc Ω.prob S ≤ ∑ x : Fin n → Bool, Ω.weight n x :=
        Finset.sum_le_univ_sum_of_nonneg (Ω.nonneg n)
    _ = 1 := Ω.sum_eq_one n hn

theorem DistFamily.prob_mono (Ω : DistFamily) {n : ℕ} {S T : Finset (Fin n → Bool)}
    (hST : S ⊆ T) : Ω.prob S ≤ Ω.prob T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun x _ _ => Ω.nonneg n x

theorem DistFamily.prob_sdiff (Ω : DistFamily) {n : ℕ} {S T : Finset (Fin n → Bool)}
    (hTS : T ⊆ S) : Ω.prob (S \ T) = Ω.prob S - Ω.prob T := by
  have h := Finset.sum_sdiff hTS (f := Ω.weight n)
  dsimp only [DistFamily.prob]
  linarith

theorem DistFamily.prob_compl (Ω : DistFamily) {n : ℕ} (hn : 0 < n)
    (S : Finset (Fin n → Bool)) : Ω.prob (Finset.univ \ S) = 1 - Ω.prob S := by
  rw [Ω.prob_sdiff (Finset.subset_univ S), DistFamily.prob, Ω.sum_eq_one n hn]

theorem DistFamily.prob_union_le (Ω : DistFamily) {n : ℕ} (S T : Finset (Fin n → Bool)) :
    Ω.prob (S ∪ T) ≤ Ω.prob S + Ω.prob T := by
  have h := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := Ω.weight n)
  have h0 : 0 ≤ ∑ x ∈ S ∩ T, Ω.weight n x := Finset.sum_nonneg fun x _ => Ω.nonneg n x
  dsimp only [DistFamily.prob]
  linarith

/-- Boolean influence equals `Ω_n(Piv_i(f))` for `{0, 1}`-valued functions (`boolReal f`). -/
theorem influence_boolReal_eq_prob (Ω : DistFamily) {n : ℕ}
    (f : (Fin n → Bool) → Bool) (i : Fin n) :
    influence (Ω.weight n) (boolReal f) i =
      Ω.prob (Finset.univ.filter fun x : Fin n → Bool => f x ≠ f (flipBit x i)) := by
  classical
  simp only [influence_eq_distExpect, distExpect_eq_sum, DistFamily.prob, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with h
  · cases h1 : f x <;> cases h2 : f (flipBit x i) <;>
      simp_all
  · push Not at h
    simp [h]

theorem DistFamily.influence_boolReal_le_one (Ω : DistFamily) {n : ℕ} (hn : 0 < n)
    (f : (Fin n → Bool) → Bool) (i : Fin n) :
    influence (Ω.weight n) (boolReal f) i ≤ 1 := by
  rw [influence_boolReal_eq_prob]
  exact Ω.prob_le_one hn _

theorem DistFamily.influence_boolReal_nonneg (Ω : DistFamily) {n : ℕ}
    (f : (Fin n → Bool) → Bool) (i : Fin n) :
    0 ≤ influence (Ω.weight n) (boolReal f) i := by
  rw [influence_boolReal_eq_prob]
  exact Ω.prob_nonneg _

theorem distExpect_boolReal_eq_prob (Ω : DistFamily) {n : ℕ}
    (f : (Fin n → Bool) → Bool) :
    distExpect (Ω.weight n) (boolReal f) =
      Ω.prob (Finset.univ.filter fun x : Fin n → Bool => f x = true) := by
  classical
  simp only [distExpect_eq_sum, DistFamily.prob, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases h : f x <;> simp [h]

/-- The `p`-biased distribution family `μ_p = {μ_{p, n} : n ≥ 1}`. -/
def biasedDistFamily (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : DistFamily where
  weight _ x := bernoulliWeight p x
  nonneg _ x := bernoulliWeight_nonneg hp0 hp1 x
  sum_eq_one n _ := by
    simpa [prodWeight_const] using sum_prodWeight (ι := Fin n) (fun _ => p)

@[simp]
theorem biasedDistFamily_weight (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (x : Fin n → Bool) :
    (biasedDistFamily p hp0 hp1).weight n x = bernoulliWeight p x := by rfl

/-- The Shapley distribution family `Φ = {Φ_n : n ≥ 1}`. -/
noncomputable def shapleyDistFamily : DistFamily where
  weight _ x := shapleyWeight x
  nonneg _ x := shapleyWeight_nonneg x
  sum_eq_one n _ := sum_shapleyWeight (ι := Fin n)

@[simp]
theorem shapleyDistFamily_weight (n : ℕ) (x : Fin n → Bool) :
    shapleyDistFamily.weight n x = shapleyWeight x := by rfl

/-- The pull-back distribution family `PB^Ω` (`s.reasonable_distributions.tex:7-13`). -/
noncomputable def pullbackDist (Ω : DistFamily) : DistFamily where
  weight m x :=
    if h : m % 2 = 0 ∧ 0 < m then
      let n := m / 2
      have hm : 2 * n = m := by omega
      ((twoToOneMaps n).card : ℝ)⁻¹ *
        ∑ π ∈ twoToOneMaps n, ∑ y : Fin n → Bool,
          if (fun i : Fin m => y (π (finCongr hm.symm i))) = x then Ω.weight n y else 0
    else
      ((2 ^ m : ℕ) : ℝ)⁻¹
  nonneg m x := by
    split_ifs with h
    · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun π _ =>
        Finset.sum_nonneg fun y _ => ?_)
      split_ifs
      · exact Ω.nonneg _ y
      · exact le_rfl
    · positivity
  sum_eq_one m hm := by
    split_ifs with h
    · have hn : 0 < m / 2 := by omega
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hinner (π : Fin (2 * (m / 2)) → Fin (m / 2)) :
          ∑ x : Fin m → Bool, ∑ y : Fin (m / 2) → Bool,
            (if (fun i : Fin m => y (π (finCongr (by omega) i))) = x
             then Ω.weight (m / 2) y else 0) = 1 := by
        rw [Finset.sum_comm]
        have heach (y : Fin (m / 2) → Bool) :
            ∑ x : Fin m → Bool,
              (if (fun i : Fin m => y (π (finCongr (by omega) i))) = x
               then Ω.weight (m / 2) y else 0) = Ω.weight (m / 2) y := by
          simp
        simp_rw [heach]
        exact Ω.sum_eq_one (m / 2) hn
      have hsum : ∑ π ∈ twoToOneMaps (m / 2),
          ∑ x : Fin m → Bool, ∑ y : Fin (m / 2) → Bool,
            (if (fun i : Fin m => y (π (finCongr (by omega) i))) = x
             then Ω.weight (m / 2) y else 0) = ((twoToOneMaps (m / 2)).card : ℝ) := by
        simp_rw [hinner]
        simp
      rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (twoToOneMaps_nonempty (m / 2)).card_pos.ne')]
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (by positivity)

private theorem pullbackDist_sum_congr (Ω : DistFamily) {k n : ℕ} (hk : k = n)
    (hm : 2 * k = 2 * n) (x : Fin (2 * n) → Bool) :
    ((twoToOneMaps k).card : ℝ)⁻¹ *
      ∑ π ∈ twoToOneMaps k, ∑ y : Fin k → Bool,
        (if (fun i : Fin (2 * n) => y (π (finCongr hm.symm i))) = x then Ω.weight k y else 0) =
    ((twoToOneMaps n).card : ℝ)⁻¹ *
      ∑ π ∈ twoToOneMaps n, ∑ y : Fin n → Bool,
        (if (fun i : Fin (2 * n) => y (π i)) = x then Ω.weight n y else 0) := by
  subst hk
  rfl

theorem pullbackDist_weight_even (Ω : DistFamily) {n : ℕ} (hn : 0 < n) (x : Fin (2 * n) → Bool) :
    (pullbackDist Ω).weight (2 * n) x =
      ((twoToOneMaps n).card : ℝ)⁻¹ *
        ∑ π ∈ twoToOneMaps n, ∑ y : Fin n → Bool,
          if (fun i : Fin (2 * n) => y (π i)) = x then Ω.weight n y else 0 := by
  have heven : (2 * n) % 2 = 0 ∧ 0 < 2 * n := by omega
  simp only [pullbackDist, heven, and_self, ↓reduceDIte]
  exact pullbackDist_sum_congr Ω (by omega) (by omega) x

theorem pullbackDist_expect (Ω : DistFamily) {n : ℕ} (hn : 0 < n)
    (f : (Fin (2 * n) → Bool) → ℝ) :
    distExpect ((pullbackDist Ω).weight (2 * n)) f =
      ((twoToOneMaps n).card : ℝ)⁻¹ *
        ∑ π ∈ twoToOneMaps n, distExpect (Ω.weight n) (minor f π) := by
  simp only [distExpect_eq_sum, pullbackDist_weight_even Ω hn, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [minor]

/-- Pull-back of a Boolean tuple through a 2-to-1 map doubles its Hamming weight. -/
private theorem weight_comp_twoToOne {n : ℕ} {π : Fin (2 * n) → Fin n}
    (hπ : IsTwoToOne π) (y : Fin n → Bool) :
    weight (fun i => y (π i)) = 2 * weight y := by
  have h1 : weight (fun i => y (π i)) =
      ∑ k : Fin n, (Finset.univ.filter fun i : Fin (2 * n) => π i = k ∧ y k = true).card := by
    simp only [weight, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (π i)]
    · simp
    · intro k _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  have h2 : ∀ k : Fin n,
      (Finset.univ.filter fun i : Fin (2 * n) => π i = k ∧ y k = true).card =
        if y k = true then 2 else 0 := by
    intro k
    by_cases hy : y k = true
    · simp [hy, hπ k]
    · simp [hy]
  simp_rw [h2]
  simp only [weight, Finset.sum_ite, Finset.sum_const, smul_eq_mul, zero_mul, add_zero, mul_comm]

/-- A 2-to-1 map `Fin (2 * n) → Fin n` is surjective. -/
private theorem isTwoToOne_surjective {n : ℕ} {π : Fin (2 * n) → Fin n} (hπ : IsTwoToOne π) :
    Function.Surjective π := by
  intro k
  have hne : (Finset.univ.filter fun i : Fin (2 * n) => π i = k).Nonempty :=
    Finset.card_pos.1 (by rw [hπ k]; omega)
  obtain ⟨i, hi⟩ := hne
  exact ⟨i, (Finset.mem_filter.1 hi).2⟩

/-- Number of Boolean tuples of length `n` and Hamming weight `k` equals `n.choose k`. -/
private theorem card_weight_eq (n k : ℕ) :
    (Finset.univ.filter fun x : Fin n → Bool => weight x = k).card = n.choose k := by
  classical
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun x => Finset.univ.filter fun i => x i = true
      invFun := fun S i => decide (i ∈ S)
      left_inv := fun x => by funext i; cases h : x i <;> simp [h]
      right_inv := fun S => by ext i; simp }
  have hcard : (Finset.univ.filter fun x : Fin n → Bool => weight x = k).card =
      (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.1 hx).2⟩
    · intro x₁ _ x₂ _ h
      exact e.injective h
    · intro S hS
      refine ⟨e.symm S, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply S⟩
      have hcardS : S.card = k := (Finset.mem_powersetCard.1 hS).2
      simpa [weight, e] using hcardS
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Any two Boolean tuples of equal Hamming weight differ by a coordinate permutation. -/
private theorem exists_perm_of_weight_eq {n : ℕ} {x₁ x₂ : Fin n → Bool}
    (hw : weight x₁ = weight x₂) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, x₁ (σ i) = x₂ i := by
  classical
  let S₁ := Finset.univ.filter fun i : Fin n => x₁ i = true
  let S₂ := Finset.univ.filter fun i : Fin n => x₂ i = true
  have hc1 : S₁.card = S₂.card := hw
  have hc2 : (S₁ᶜ).card = (S₂ᶜ).card := by
    rw [Finset.card_compl, Finset.card_compl, hc1]
  let e1 : {i // i ∈ S₂} ≃ {i // i ∈ S₁} := Fintype.equivOfCardEq (by simp [hc1])
  let e2 : {i // i ∉ S₂} ≃ {i // i ∉ S₁} :=
    Fintype.equivOfCardEq (by
      have h1 : Fintype.card {i // i ∉ S₂} = (S₂ᶜ).card := by
        simpa [Finset.mem_compl] using Fintype.card_coe (S₂ᶜ)
      have h2 : Fintype.card {i // i ∉ S₁} = (S₁ᶜ).card := by
        simpa [Finset.mem_compl] using Fintype.card_coe (S₁ᶜ)
      rw [h1, h2, hc2])
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i => if hi : i ∈ S₂ then (e1 ⟨i, hi⟩).1 else (e2 ⟨i, hi⟩).1
      invFun := fun j => if hj : j ∈ S₁ then (e1.symm ⟨j, hj⟩).1 else (e2.symm ⟨j, hj⟩).1
      left_inv := fun i => by
        by_cases hi : i ∈ S₂
        · simp [hi, (e1 ⟨i, hi⟩).2]
        · simp [hi, (e2 ⟨i, hi⟩).2]
      right_inv := fun j => by
        by_cases hj : j ∈ S₁
        · simp [hj, (e1.symm ⟨j, hj⟩).2]
        · simp [hj, (e2.symm ⟨j, hj⟩).2] }
  refine ⟨σ, fun i => ?_⟩
  by_cases hi : i ∈ S₂
  · have h2 : x₂ i = true := (Finset.mem_filter.1 hi).2
    have h1 : x₁ (σ i) = true := by
      have : σ i ∈ S₁ := by simp [σ, hi, (e1 ⟨i, hi⟩).2]
      exact (Finset.mem_filter.1 this).2
    rw [h1, h2]
  · have h2 : x₂ i = false := by
      have := mt (fun h => Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩) hi
      cases hx : x₂ i <;> simp_all
    have h1 : x₁ (σ i) = false := by
      have hnot : σ i ∉ S₁ := by simp [σ, hi, (e2 ⟨i, hi⟩).2]
      have := mt (fun h => Finset.mem_filter.2 ⟨Finset.mem_univ (σ i), h⟩) hnot
      cases hx : x₁ (σ i) <;> simp_all
    rw [h1, h2]

/-- Exact formula for the pull-back of a symmetric distribution family on even-weight tuples
(`s.cube_and_shapley.tex:18-20, 72`):
`PB^Ω_{2n}(x) = Ω_n(y) * C(n, k) / C(2n, 2k)` whenever `|x| = 2k` and `|y| = k`. -/
theorem pullbackDist_symmetric_eq {Ω : DistFamily} (hsym : Ω.IsSymmetric)
    {n k : ℕ} (hn : 0 < n) {x : Fin (2 * n) → Bool} {y : Fin n → Bool}
    (hx : weight x = 2 * k) (hy : weight y = k) :
    (pullbackDist Ω).weight (2 * n) x =
      Ω.weight n y * (n.choose k : ℝ) / ((2 * n).choose (2 * k) : ℝ) := by
  classical
  have hk_le : k ≤ n := by rw [← hy]; simpa using weight_le y
  let consistent (z : Fin (2 * n) → Bool) : Finset (Fin (2 * n) → Fin n) :=
    (twoToOneMaps n).filter fun π => ∃ w : Fin n → Bool, (fun i => w (π i)) = z
  -- For `π ∈ twoToOneMaps n`, the inner sum over `w` equals `Ω.weight n y` iff `π ∈ consistent x`.
  have hinner (π : Fin (2 * n) → Fin n) (hπ : π ∈ twoToOneMaps n) :
      (∑ w : Fin n → Bool, if (fun i => w (π i)) = x then Ω.weight n w else 0) =
        if π ∈ consistent x then Ω.weight n y else 0 := by
    by_cases hc : π ∈ consistent x
    · simp only [hc, ↓reduceIte]
      obtain ⟨w₀, hw₀⟩ := (Finset.mem_filter.1 hc).2
      have hw₀_wt : weight w₀ = k := by
        have := weight_comp_twoToOne (mem_twoToOneMaps_iff.1 hπ) w₀
        rw [hw₀, hx] at this; omega
      rw [Finset.sum_eq_single w₀]
      · simp [hw₀, hsym w₀ y (hw₀_wt.trans hy.symm)]
      · intro w _ hne
        have hcomp_ne : (fun i => w (π i)) ≠ x := by
          intro hEq
          apply hne
          funext j
          obtain ⟨i, rfl⟩ := isTwoToOne_surjective (mem_twoToOneMaps_iff.1 hπ) j
          exact (congrFun hEq i).trans (congrFun hw₀ i).symm
        simp [hcomp_ne]
      · intro h; exact absurd (Finset.mem_univ w₀) h
    · simp only [hc, ↓reduceIte]
      refine Finset.sum_eq_zero fun w _ => ?_
      have hne : (fun i => w (π i)) ≠ x := fun h => hc (Finset.mem_filter.2 ⟨hπ, w, h⟩)
      simp [hne]
  rw [pullbackDist_weight_even Ω hn x, Finset.sum_congr rfl hinner, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul]
  -- Double counting: `(consistent x).card * (2n).choose (2k) = (twoToOneMaps n).card * n.choose k`.
  have hconst_card : ∀ z ∈ Finset.univ.filter (fun z : Fin (2 * n) → Bool => weight z = 2 * k),
      (consistent z).card = (consistent x).card := by
    intro z hz
    have hzw : weight z = weight x := (Finset.mem_filter.1 hz).2.trans hx.symm
    obtain ⟨σ, hσ⟩ := exists_perm_of_weight_eq hzw
    refine Finset.card_bij (fun π _ => π ∘ σ) ?_ ?_ ?_
    · intro π hπ
      obtain ⟨hπ2, w, hw⟩ := Finset.mem_filter.1 hπ
      refine Finset.mem_filter.2 ⟨mem_twoToOneMaps_iff.2 fun j => ?_, w, ?_⟩
      · have h2 : (Finset.univ.filter fun i => π (σ i) = j).card =
            (Finset.univ.filter fun i => π i = j).card :=
          Finset.card_bij (fun i _ => σ i)
            (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩)
            (fun _ _ _ _ h => σ.injective h)
            (fun i hi => ⟨σ.symm i, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
              simpa using (Finset.mem_filter.1 hi).2⟩, σ.apply_symm_apply i⟩)
        exact h2.trans (mem_twoToOneMaps_iff.1 hπ2 j)
      · funext i; simpa [Function.comp_apply, hσ i] using congrFun hw (σ i)
    · intro π₁ _ π₂ _ h
      funext i
      simpa using congrFun h (σ.symm i)
    · intro π hπ
      obtain ⟨hπ2, w, hw⟩ := Finset.mem_filter.1 hπ
      refine ⟨π ∘ σ.symm, Finset.mem_filter.2 ⟨mem_twoToOneMaps_iff.2 fun j => ?_, w, ?_⟩, ?_⟩
      · have h2 : (Finset.univ.filter fun i => π (σ.symm i) = j).card =
            (Finset.univ.filter fun i => π i = j).card :=
          Finset.card_bij (fun i _ => σ.symm i)
            (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩)
            (fun _ _ _ _ h => σ.symm.injective h)
            (fun i hi => ⟨σ i, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
              simpa using (Finset.mem_filter.1 hi).2⟩, σ.symm_apply_apply i⟩)
        exact h2.trans (mem_twoToOneMaps_iff.1 hπ2 j)
      · funext i
        have h1 := congrFun hw (σ.symm i)
        have h2 := hσ (σ.symm i)
        simp only [Equiv.apply_symm_apply] at h2
        exact h1.trans h2.symm
      · funext i; simp
  have hdouble : (consistent x).card * (2 * n).choose (2 * k) =
      (twoToOneMaps n).card * n.choose k := by
    let layer := Finset.univ.filter fun z : Fin (2 * n) → Bool => weight z = 2 * k
    have hL : ∑ z ∈ layer, (consistent z).card = (consistent x).card * (2 * n).choose (2 * k) := by
      rw [Finset.sum_congr rfl hconst_card, Finset.sum_const, smul_eq_mul,
        card_weight_eq (2 * n) (2 * k), mul_comm]
    have hR : ∑ z ∈ layer, (consistent z).card = (twoToOneMaps n).card * n.choose k := by
      conv_lhs => simp only [consistent, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      have heach (π : Fin (2 * n) → Fin n) (hπ : π ∈ twoToOneMaps n) :
          (∑ z ∈ layer, if ∃ w : Fin n → Bool, (fun i => w (π i)) = z then 1 else 0) =
            n.choose k := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, ← card_weight_eq n k]
        refine Finset.card_bij (fun z hz => Classical.choose (Finset.mem_filter.1 hz).2) ?_ ?_ ?_
        · intro z hz
          have hw := Classical.choose_spec (Finset.mem_filter.1 hz).2
          have hz_wt : weight z = 2 * k := (Finset.mem_filter.1 (Finset.mem_filter.1 hz).1).2
          have h2 := weight_comp_twoToOne (mem_twoToOneMaps_iff.1 hπ)
            (Classical.choose (Finset.mem_filter.1 hz).2)
          rw [hw, hz_wt] at h2
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
        · intro z₁ hz₁ z₂ hz₂ hEq
          have h1 := Classical.choose_spec (Finset.mem_filter.1 hz₁).2
          have h2 := Classical.choose_spec (Finset.mem_filter.1 hz₂).2
          rw [← h1, ← h2, hEq]
        · intro w hw
          let z : Fin (2 * n) → Bool := fun i => w (π i)
          have hz_layer : z ∈ layer := by
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            rw [weight_comp_twoToOne (mem_twoToOneMaps_iff.1 hπ) w, (Finset.mem_filter.1 hw).2]
          have hz_mem : z ∈ layer.filter (fun z => ∃ w : Fin n → Bool, (fun i => w (π i)) = z) :=
            Finset.mem_filter.2 ⟨hz_layer, w, rfl⟩
          refine ⟨z, hz_mem, ?_⟩
          have hspec := Classical.choose_spec (Finset.mem_filter.1 hz_mem).2
          funext j
          obtain ⟨i, rfl⟩ := isTwoToOne_surjective (mem_twoToOneMaps_iff.1 hπ) j
          exact congrFun hspec i
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
    rw [← hL, hR]
  have hT_ne : ((twoToOneMaps n).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (twoToOneMaps_nonempty n).card_pos.ne'
  have hC_ne : (((2 * n).choose (2 * k) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  have hdoubleR : ((consistent x).card : ℝ) * ((2 * n).choose (2 * k) : ℝ) =
      ((twoToOneMaps n).card : ℝ) * (n.choose k : ℝ) := by exact_mod_cast hdouble
  field_simp [hT_ne, hC_ne]
  linear_combination Ω.weight n y * hdoubleR

/-! ### Case-1 Formalization Note: Pull-back compatibility orientation -/

/-- The literal reversed inequality printed in `s.reasonable_distributions.tex:30`:
`Ω(x) ≥ C · PB^Ω(x)` for all even-weight `x ∈ {0, 1}^{2n}`. -/
@[expose] def LiteralPullbackCompat (Ω : DistFamily) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ x : Fin (2 * n) → Bool,
    Even (weight x) → Ω.weight (2 * n) x ≥ C * (pullbackDist Ω).weight (2 * n) x

/-- **Formalization Note disproof**: the literal reversed inequality
`Ω(x) ≥ C · PB^Ω(x)` in `infpreservation/s.reasonable_distributions.tex:30` is false for the
uniform distribution `μ_{1/2}` (tested at `x = 0^{2n}`, where `μ_{1/2}(0^{2n}) = 2^{-2n}`
whereas `PB^{μ_{1/2}}(0^{2n}) = 2^{-n}`). All proofs in the paper (Propositions 3.3, 3.5, and
Lemma A.5) establish and use the opposite inequality `PB^Ω(x) ≥ C · Ω(x)`. -/
theorem not_literalPullbackCompat_biased_half :
    ¬ LiteralPullbackCompat (biasedDistFamily (1 / 2) (by norm_num) (by norm_num)) := by
  rintro ⟨C, hC, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / C)
  let m := max n 1
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_right n 1)
  let x : Fin (2 * m) → Bool := fun _ => false
  let y : Fin m → Bool := fun _ => false
  have hx : weight x = 2 * 0 := by simp [weight, x]
  have hy : weight y = 0 := by simp [weight, y]
  have hsym : (biasedDistFamily (1 / 2) (by norm_num) (by norm_num)).IsSymmetric := by
    intro d u v huv
    simp only [biasedDistFamily, bernoulliWeight_eq_pow_mul_pow, huv]
  have hpb := pullbackDist_symmetric_eq hsym hm_pos hx hy
  have hineq := h m hm_pos x (by rw [hx]; exact ⟨0, rfl⟩)
  rw [hpb] at hineq
  simp only [biasedDistFamily, bernoulliWeight_eq_pow_mul_pow, hx, hy, Nat.mul_zero,
    Nat.choose_zero_right, Nat.cast_one, mul_one, div_one, pow_zero, one_mul, Nat.sub_zero,
    Fintype.card_fin] at hineq
  have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [hhalf, pow_mul] at hineq
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
  have hle : C ≤ (1 / 2 : ℝ) ^ m := by
    have hmul : (1 / 2 : ℝ) ^ (2 * m) = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m := by
      rw [two_mul, pow_add]
    have : ((1 / 2 : ℝ) ^ 2) ^ m = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m := by
      rw [← pow_mul, hmul]
    rw [this] at hineq
    nlinarith
  have h2m : (m : ℝ) < (2 : ℝ) ^ m := by
    have hnat : m < 2 ^ m := Nat.lt_two_pow_self
    exact_mod_cast hnat
  have hm_ge : (1 / C) < (m : ℝ) := lt_of_lt_of_le hn (by exact_mod_cast le_max_left n 1)
  have h1 : (1 / 2 : ℝ) ^ m = ((2 : ℝ) ^ m)⁻¹ := by rw [one_div, inv_pow]
  rw [h1] at hle
  have h2 : 1 / C < (2 : ℝ) ^ m := lt_trans hm_ge h2m
  have h3 : ((2 : ℝ) ^ m)⁻¹ < C := by
    rw [inv_lt_comm₀ (by positivity) hC]
    simpa [one_div] using h2
  linarith

/-! ### Reasonable and uniformly reasonable distribution families -/

/-- `ε`-reasonable parameters `(α, β, λ, N)` for a distribution family `Ω`
(`s.reasonable_distributions.tex:32-39`, `s.influence-preservation-lemma.tex:5-7`). -/
@[expose] def IsReasonableParams (Ω : DistFamily) (ε α β lam : ℝ) (N : ℕ) : Prop :=
  0 ≤ α ∧ α ≤ β ∧ β ≤ 1 ∧ 0 < lam ∧ lam < 1 ∧ 0 < N ∧
  ∀ (n : ℕ), N ≤ n →
    (1 - ε ≤ Ω.prob (Finset.univ.filter fun x : Fin n → Bool =>
      α * (n : ℝ) ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ β * (n : ℝ))) ∧
    (∀ k : ℕ, Ω.prob (Finset.univ.filter fun x : Fin n → Bool => weight x = k) < ε) ∧
    (∀ (x x' : Fin n → Bool),
      α * (n : ℝ) ≤ (weight x : ℝ) → (weight x : ℝ) ≤ β * (n : ℝ) →
      (weight x' = weight x + 1 ∨ weight x' + 1 = weight x) →
      lam * Ω.weight n x < Ω.weight n x' ∧ Ω.weight n x' < lam⁻¹ * Ω.weight n x) ∧
    (∀ (x : Fin n → Bool) (y : Fin (n + 1) → Bool),
      α * (n : ℝ) ≤ (weight x : ℝ) → (weight x : ℝ) ≤ β * (n : ℝ) →
      weight y = weight x →
      lam * Ω.weight n x < Ω.weight (n + 1) y ∧ Ω.weight (n + 1) y < lam⁻¹ * Ω.weight n x) ∧
    (∀ (x : Fin n → Bool) (y : Fin (n - 1) → Bool),
      α * (n : ℝ) ≤ (weight x : ℝ) → (weight x : ℝ) ≤ β * (n : ℝ) →
      weight y = weight x →
      lam * Ω.weight n x < Ω.weight (n - 1) y ∧ Ω.weight (n - 1) y < lam⁻¹ * Ω.weight n x)

/-- A family of distribution families `{Ω_a : a ∈ S}` is **uniformly reasonable** if all
members are symmetric, share a common pull-back compatibility constant `C > 0`
(`PB^{Ω_a}(x) ≥ C · Ω_a(x)` on even-weight tuples), and share `ε`-reasonable parameters
`(α, β, λ, N)` for every `ε > 0`. -/
@[expose] def IsUniformlyReasonable {ι : Type*} (S : Set ι) (Ω : ι → DistFamily) : Prop :=
  (∀ a ∈ S, (Ω a).IsSymmetric) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ a ∈ S, ∀ (n : ℕ), 0 < n → ∀ x : Fin (2 * n) → Bool,
    Even (weight x) → (pullbackDist (Ω a)).weight (2 * n) x ≥ C * (Ω a).weight (2 * n) x) ∧
  (∀ ε : ℝ, 0 < ε → ∃ (α β lam : ℝ) (N : ℕ), ∀ a ∈ S, IsReasonableParams (Ω a) ε α β lam N)

/-- A single distribution family `Ω` is **reasonable** (`s.reasonable_distributions.tex:20-41`,
with the intended pull-back compatibility direction `PB^Ω(x) ≥ C · Ω(x)`). -/
@[expose] def IsReasonable (Ω : DistFamily) : Prop :=
  Ω.IsSymmetric ∧
  (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ x : Fin (2 * n) → Bool,
    Even (weight x) → (pullbackDist Ω).weight (2 * n) x ≥ C * Ω.weight (2 * n) x) ∧
  (∀ ε : ℝ, 0 < ε → ∃ (α β lam : ℝ) (N : ℕ), IsReasonableParams Ω ε α β lam N)

theorem isReasonable_iff_uniform (Ω : DistFamily) :
    IsReasonable Ω ↔ IsUniformlyReasonable (Set.univ : Set Unit) (fun _ => Ω) := by
  simp [IsReasonable, IsUniformlyReasonable]

/-! ### Appendix A: Technical claims and preparatory lemmas -/

/-- Flatness forces at least 3 integer layers in `[α n, β n]` when `ε ≤ 1/4`, so `(β - α)n ≥ 2`. -/
private theorem two_le_range_of_reasonableParams {Ω : DistFamily} {ε α β lam : ℝ} {N n : ℕ}
    (hP : IsReasonableParams Ω ε α β lam N) (hε : ε ≤ 1 / 4) (hn : N ≤ n) :
    (2 : ℝ) ≤ (β - α) * (n : ℝ) := by
  obtain ⟨hα0, hαβ, hβ1, _, _, _, hspec⟩ := hP
  obtain ⟨hmass, hflat, _, _, _⟩ := hspec n hn
  by_contra hlt
  push Not at hlt
  let ks := (Finset.range (n + 1)).filter fun k : ℕ =>
    α * (n : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ β * (n : ℝ)
  have hcard : ks.card ≤ 2 := by
    by_contra h3
    push Not at h3
    have hne : ks.Nonempty := Finset.card_pos.1 (by omega)
    let kmin := ks.min' hne
    let kmax := ks.max' hne
    have hsub : ks ⊆ Finset.Icc kmin kmax := fun k hk =>
      Finset.mem_Icc.2 ⟨Finset.min'_le ks k hk, Finset.le_max' ks k hk⟩
    have hle : ks.card ≤ kmax + 1 - kmin := by
      simpa [Nat.card_Icc] using Finset.card_le_card hsub
    have hdiff_nat : kmin + 2 ≤ kmax := by omega
    have hmin_mem := Finset.min'_mem ks hne
    have hmax_mem := Finset.max'_mem ks hne
    have hmin_ge : α * (n : ℝ) ≤ (kmin : ℝ) := (Finset.mem_filter.1 hmin_mem).2.1
    have hmax_le : (kmax : ℝ) ≤ β * (n : ℝ) := (Finset.mem_filter.1 hmax_mem).2.2
    have hdiff_real : (kmin : ℝ) + 2 ≤ (kmax : ℝ) := by exact_mod_cast hdiff_nat
    linarith
  -- Bound `Ω.prob V ≤ ∑ k ∈ ks, Ω.prob (layer k) ≤ 2 * ε`, contradicting `1 - ε ≤ Ω.prob V`.
  have hcover : (Finset.univ.filter fun x : Fin n → Bool =>
      α * (n : ℝ) ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ β * (n : ℝ)) ⊆
      ks.biUnion fun k => Finset.univ.filter fun x : Fin n → Bool => weight x = k := by
    intro x hx
    rw [Finset.mem_biUnion]
    refine ⟨weight x, Finset.mem_filter.2 ⟨Finset.mem_range.2
        (Nat.lt_succ_of_le (by simpa using weight_le x)),
      (Finset.mem_filter.1 hx).2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  have hle_sum : Ω.prob (Finset.univ.filter fun x : Fin n → Bool =>
      α * (n : ℝ) ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ β * (n : ℝ)) ≤
      ∑ k ∈ ks, Ω.prob (Finset.univ.filter fun x : Fin n → Bool => weight x = k) := by
    refine (Ω.prob_mono hcover).trans ?_
    induction ks using Finset.induction_on with
    | empty => simp [DistFamily.prob]
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (Ω.prob_union_le _ _).trans (add_le_add le_rfl ih)
  have hle_eps : ∑ k ∈ ks, Ω.prob (Finset.univ.filter fun x : Fin n → Bool => weight x = k) ≤
      (ks.card : ℝ) * ε := by
    calc ∑ k ∈ ks, Ω.prob (Finset.univ.filter fun x : Fin n → Bool => weight x = k)
        ≤ ∑ _k ∈ ks, ε := Finset.sum_le_sum fun k _ => (hflat k).le
      _ = (ks.card : ℝ) * ε := by simp
  have hε0 : 0 ≤ ε := le_trans (Ω.prob_nonneg _) (hflat 0).le
  have hc2 : (ks.card : ℝ) ≤ 2 := by exact_mod_cast hcard
  nlinarith

private theorem DistFamily.weight_congr (Ω : DistFamily) {a b : ℕ} (h : a = b)
    (x : Fin b → Bool) :
    Ω.weight a (fun i => x (finCongr h i)) = Ω.weight b x := by
  subst h
  rfl

/-- **Claim A.1** (`appendix/s.influence-preservation-lemma.tex:11-33`):
comparing `Ω_{n-1}(y)` and `Ω_n(x)` when `x` extends `y` by one bit. -/
theorem reasonable_distributions_restrictions {Ω : DistFamily} {ε α β lam : ℝ} {N n : ℕ}
    (hP : IsReasonableParams Ω ε α β lam N) (hε : ε ≤ 1 / 4) (hn : N + 1 ≤ n)
    (x : Fin n → Bool) (y : Fin (n - 1) → Bool)
    (hwt : weight x = weight y ∨ weight x = weight y + 1)
    (hin : (α * (n : ℝ) ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ β * (n : ℝ)) ∨
      (α * ((n - 1 : ℕ) : ℝ) ≤ (weight y : ℝ) ∧ (weight y : ℝ) ≤ β * ((n - 1 : ℕ) : ℝ))) :
    lam ^ 2 * Ω.weight n x ≤ Ω.weight (n - 1) y ∧
      Ω.weight (n - 1) y ≤ (lam ^ 2)⁻¹ * Ω.weight n x := by
  obtain ⟨hα0, hαβ, hβ1, hlam0, hlam1, hNpos, hspec⟩ := hP
  have hnN : N ≤ n := by omega
  have hn1N : N ≤ n - 1 := by omega
  have hn_ge2 : 2 ≤ n := by omega
  have hspan : (2 : ℝ) ≤ (β - α) * (n : ℝ) := two_le_range_of_reasonableParams
    ⟨hα0, hαβ, hβ1, hlam0, hlam1, hNpos, hspec⟩ hε hnN
  have hlam_inv_gt1 : 1 < lam⁻¹ := one_lt_inv_iff₀.2 ⟨hlam0, hlam1⟩
  have hlam_sq_le : lam ^ 2 ≤ lam := by nlinarith
  have hlam_inv_le : lam⁻¹ ≤ (lam ^ 2)⁻¹ := by
    rw [inv_le_inv₀ hlam0 (by positivity)]; nlinarith
  -- Helper turning `lam * a < b ∧ b < lam⁻¹ * a` into symmetric `(lam, lam⁻¹)` bounds.
  have hflip {a b : ℝ} (h : lam * a < b ∧ b < lam⁻¹ * a) :
      lam * b ≤ a ∧ a ≤ lam⁻¹ * b := by
    constructor
    · have : lam * b < lam * (lam⁻¹ * a) := mul_lt_mul_of_pos_left h.2 hlam0
      rw [← mul_assoc, mul_inv_cancel₀ hlam0.ne', one_mul] at this
      exact this.le
    · have : lam⁻¹ * (lam * a) < lam⁻¹ * b := mul_lt_mul_of_pos_left h.1 (inv_pos.2 hlam0)
      rw [← mul_assoc, inv_mul_cancel₀ hlam0.ne', one_mul] at this
      exact this.le
  -- Helper constructing a witness tuple of any valid Hamming weight `k ≤ m`.
  have hex_wt (m k : ℕ) (hk : k ≤ m) : ∃ z : Fin m → Bool, weight z = k := by
    refine ⟨fun i => decide (i.1 < k), ?_⟩
    have : (Finset.univ.filter fun i : Fin m => decide (i.1 < k) = true) =
        Finset.univ.filter fun i : Fin m => i.1 < k := by ext i; simp
    rw [weight, this]
    have hbij : (Finset.univ.filter fun i : Fin m => i.1 < k).card =
        (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.1 hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := k)) h))
        (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
    simpa using hbij
  have hcast_n1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  -- Case 1: `weight x = weight y` (last bit `0`).
  rcases hwt with hwy | hwy
  · rcases hin with ⟨hx1, hx2⟩ | ⟨hy1, hy2⟩
    · have hc := (hspec n hnN).2.2.2.2 x y hx1 hx2 hwy.symm
      exact ⟨le_trans (mul_le_mul_of_nonneg_right hlam_sq_le (Ω.nonneg n x)) hc.1.le,
        le_trans hc.2.le (mul_le_mul_of_nonneg_right hlam_inv_le (Ω.nonneg n x))⟩
    · have heq_succ : n - 1 + 1 = n := by omega
      let x' : Fin (n - 1 + 1) → Bool := fun i => x (finCongr heq_succ i)
      have hx'_wt : weight x' = weight y := by
        have : weight x' = weight x := by
          simp only [weight]
          refine Finset.card_bij (fun i _ => finCongr heq_succ i)
            (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩)
            (fun _ _ _ _ h => (finCongr heq_succ).injective h)
            (fun j hj => ⟨(finCongr heq_succ).symm j,
              Finset.mem_filter.2 ⟨Finset.mem_univ _,
                by simpa [x'] using (Finset.mem_filter.1 hj).2⟩,
              (finCongr heq_succ).apply_symm_apply j⟩)
        exact this.trans hwy
      have hc := hflip ((hspec (n - 1) hn1N).2.2.2.1 y x' hy1 hy2 hx'_wt)
      have hwx' : Ω.weight (n - 1 + 1) x' = Ω.weight n x := Ω.weight_congr heq_succ x
      rw [hwx'] at hc
      exact ⟨le_trans (mul_le_mul_of_nonneg_right hlam_sq_le (Ω.nonneg n x)) hc.1,
        le_trans hc.2 (mul_le_mul_of_nonneg_right hlam_inv_le (Ω.nonneg n x))⟩
  -- Case 2: `weight x = weight y + 1` (last bit `1`).
  · have hwy_le : weight y ≤ n - 1 := by simpa using weight_le y
    have hwy_le_n : weight y ≤ n := by omega
    obtain ⟨x₀, hx₀⟩ := hex_wt n (weight y) hwy_le_n
    have heq_succ : n - 1 + 1 = n := by omega
    rcases hin with ⟨hx1, hx2⟩ | ⟨hy1, hy2⟩
    · -- Subcase A: `|x| ∈ [α n, β n]`.
      by_cases hy_ge : α * (n : ℝ) ≤ (weight y : ℝ)
      · -- `|y| ∈ [α n, β n]`: go `Ω_n(x) ↔ Ω_n(x₀) ↔ Ω_{n-1}(y)`.
        have hy_le : (weight y : ℝ) ≤ β * (n : ℝ) := by
          have : (weight y : ℝ) ≤ (weight x : ℝ) := by
            exact_mod_cast (by omega : weight y ≤ weight x)
          linarith
        have h1 := (hspec n hnN).2.2.1 x x₀ hx1 hx2 (Or.inr (by omega))
        have h2 := (hspec n hnN).2.2.2.2 x₀ y (hx₀ ▸ hy_ge) (hx₀ ▸ hy_le) hx₀.symm
        constructor
        · calc lam ^ 2 * Ω.weight n x = lam * (lam * Ω.weight n x) := by ring
            _ ≤ lam * Ω.weight n x₀ := mul_le_mul_of_nonneg_left h1.1.le hlam0.le
            _ ≤ Ω.weight (n - 1) y := h2.1.le
        · calc Ω.weight (n - 1) y ≤ lam⁻¹ * Ω.weight n x₀ := h2.2.le
            _ ≤ lam⁻¹ * (lam⁻¹ * Ω.weight n x) :=
                mul_le_mul_of_nonneg_left h1.2.le (inv_nonneg.2 hlam0.le)
            _ = (lam ^ 2)⁻¹ * Ω.weight n x := by field_simp
      · -- `|y| < α n`, so `|x| < α n + 1 ≤ β (n - 1)`: go `Ω_n(x) ↔ Ω_{n-1}(y₁) ↔ Ω_{n-1}(y)`.
        push Not at hy_ge
        have hx_le_b : (weight x : ℝ) ≤ β * ((n - 1 : ℕ) : ℝ) := by
          have : (weight x : ℝ) = (weight y : ℝ) + 1 := by exact_mod_cast hwy
          rw [hcast_n1]; nlinarith
        have hx_le_n1 : weight x ≤ n - 1 := by
          have h1 : (weight x : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
            have h2 : β * ((n - 1 : ℕ) : ℝ) ≤ 1 * ((n - 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hβ1 (Nat.cast_nonneg _)
            linarith
          exact_mod_cast h1
        have hx_ge_a : α * ((n - 1 : ℕ) : ℝ) ≤ (weight x : ℝ) := by
          have : α * ((n - 1 : ℕ) : ℝ) ≤ α * (n : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : n - 1 ≤ n)) hα0
          linarith
        obtain ⟨y₁, hy₁⟩ := hex_wt (n - 1) (weight x) hx_le_n1
        have h1 := (hspec n hnN).2.2.2.2 x y₁ hx1 hx2 hy₁
        have h2 := (hspec (n - 1) hn1N).2.2.1 y₁ y (hy₁ ▸ hx_ge_a) (hy₁ ▸ hx_le_b)
          (Or.inr (by omega))
        constructor
        · calc lam ^ 2 * Ω.weight n x = lam * (lam * Ω.weight n x) := by ring
            _ ≤ lam * Ω.weight (n - 1) y₁ := mul_le_mul_of_nonneg_left h1.1.le hlam0.le
            _ ≤ Ω.weight (n - 1) y := h2.1.le
        · calc Ω.weight (n - 1) y ≤ lam⁻¹ * Ω.weight (n - 1) y₁ := h2.2.le
            _ ≤ lam⁻¹ * (lam⁻¹ * Ω.weight n x) :=
                mul_le_mul_of_nonneg_left h1.2.le (inv_nonneg.2 hlam0.le)
            _ = (lam ^ 2)⁻¹ * Ω.weight n x := by field_simp
    · -- Subcase B: `|y| ∈ [α(n-1), β(n-1)]`.
      by_cases hx_le_b : (weight x : ℝ) ≤ β * ((n - 1 : ℕ) : ℝ)
      · -- `|x| ∈ [α(n-1), β(n-1)]`, `|x| ≤ n - 1`: go `Ω_n(x) ↔ Ω_{n-1}(y₁) ↔ Ω_{n-1}(y)`.
        have hx_le_n1 : weight x ≤ n - 1 := by
          have h1 : (weight x : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
            have h2 : β * ((n - 1 : ℕ) : ℝ) ≤ 1 * ((n - 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hβ1 (Nat.cast_nonneg _)
            linarith
          exact_mod_cast h1
        have hx_ge_a : α * ((n - 1 : ℕ) : ℝ) ≤ (weight x : ℝ) := by
          have : (weight y : ℝ) ≤ (weight x : ℝ) := by
            exact_mod_cast (by omega : weight y ≤ weight x)
          linarith
        obtain ⟨y₁, hy₁⟩ := hex_wt (n - 1) (weight x) hx_le_n1
        let x' : Fin (n - 1 + 1) → Bool := fun i => x (finCongr heq_succ i)
        have hx'_wt : weight x' = weight y₁ := by
          have hwt' : weight x' = weight x := by
            simp only [weight]
            refine Finset.card_bij (fun i _ => finCongr heq_succ i)
              (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩)
              (fun _ _ _ _ h => (finCongr heq_succ).injective h)
              (fun j hj => ⟨(finCongr heq_succ).symm j,
                Finset.mem_filter.2 ⟨Finset.mem_univ _,
                  by simpa [x'] using (Finset.mem_filter.1 hj).2⟩,
                (finCongr heq_succ).apply_symm_apply j⟩)
          exact hwt'.trans hy₁.symm
        have h1 := hflip ((hspec (n - 1) hn1N).2.2.2.1 y₁ x' (hy₁ ▸ hx_ge_a) (hy₁ ▸ hx_le_b) hx'_wt)
        have hwx' : Ω.weight (n - 1 + 1) x' = Ω.weight n x := Ω.weight_congr heq_succ x
        rw [hwx'] at h1
        have h2 := (hspec (n - 1) hn1N).2.2.1 y₁ y (hy₁ ▸ hx_ge_a) (hy₁ ▸ hx_le_b)
          (Or.inr (by omega))
        constructor
        · calc lam ^ 2 * Ω.weight n x = lam * (lam * Ω.weight n x) := by ring
            _ ≤ lam * Ω.weight (n - 1) y₁ := mul_le_mul_of_nonneg_left h1.1 hlam0.le
            _ ≤ Ω.weight (n - 1) y := h2.1.le
        · calc Ω.weight (n - 1) y ≤ lam⁻¹ * Ω.weight (n - 1) y₁ := h2.2.le
            _ ≤ lam⁻¹ * (lam⁻¹ * Ω.weight n x) :=
                mul_le_mul_of_nonneg_left h1.2 (inv_nonneg.2 hlam0.le)
            _ = (lam ^ 2)⁻¹ * Ω.weight n x := by field_simp
      · -- `|x| > β(n-1)`, so `|y| ∈ [α n, β n]`: go `Ω_n(x) ↔ Ω_n(x₀) ↔ Ω_{n-1}(y)`.
        push Not at hx_le_b
        have hy_ge_a : α * (n : ℝ) ≤ (weight y : ℝ) := by
          have : (weight x : ℝ) = (weight y : ℝ) + 1 := by exact_mod_cast hwy
          rw [hcast_n1] at hx_le_b; nlinarith
        have hy_le_b : (weight y : ℝ) ≤ β * (n : ℝ) := by
          have : β * ((n - 1 : ℕ) : ℝ) ≤ β * (n : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : n - 1 ≤ n)) (le_trans hα0 hαβ)
          linarith
        let x₀' : Fin (n - 1 + 1) → Bool := fun i => x₀ (finCongr heq_succ i)
        have hx₀'_wt : weight x₀' = weight y := by
          have hwt' : weight x₀' = weight x₀ := by
            simp only [weight]
            refine Finset.card_bij (fun i _ => finCongr heq_succ i)
              (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩)
              (fun _ _ _ _ h => (finCongr heq_succ).injective h)
              (fun j hj => ⟨(finCongr heq_succ).symm j,
                Finset.mem_filter.2 ⟨Finset.mem_univ _,
                  by simpa [x₀'] using (Finset.mem_filter.1 hj).2⟩,
                (finCongr heq_succ).apply_symm_apply j⟩)
          exact hwt'.trans hx₀
        have h1 := hflip ((hspec n hnN).2.2.1 x₀ x (hx₀ ▸ hy_ge_a) (hx₀ ▸ hy_le_b)
          (Or.inl (by omega)))
        have h2 := hflip ((hspec (n - 1) hn1N).2.2.2.1 y x₀' hy1 hy2 hx₀'_wt)
        have hwx₀' : Ω.weight (n - 1 + 1) x₀' = Ω.weight n x₀ := Ω.weight_congr heq_succ x₀
        rw [hwx₀'] at h2
        constructor
        · calc lam ^ 2 * Ω.weight n x = lam * (lam * Ω.weight n x) := by ring
            _ ≤ lam * Ω.weight n x₀ := mul_le_mul_of_nonneg_left h1.1 hlam0.le
            _ ≤ Ω.weight (n - 1) y := h2.1
        · calc Ω.weight (n - 1) y ≤ lam⁻¹ * Ω.weight n x₀ := h2.2
            _ ≤ lam⁻¹ * (lam⁻¹ * Ω.weight n x) :=
                mul_le_mul_of_nonneg_left h1.2 (inv_nonneg.2 hlam0.le)
            _ = (lam ^ 2)⁻¹ * Ω.weight n x := by field_simp

/-- Weight of `Fin.snoc y b` is either `weight y` or `weight y + 1`. -/
theorem weight_snoc {n : ℕ} (y : Fin n → Bool) (b : Bool) :
    weight (Fin.snoc y b : Fin (n + 1) → Bool) = weight y + if b = true then 1 else 0 := by
  simp only [weight, Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last]

/-- **Claim A.2** (`appendix/s.influence-preservation-lemma.tex:35-59`):
extending an event `A ⊆ {0, 1}^m` to `A × {0, 1} ⊆ {0, 1}^{m+1}` distorts `Ω`-probability
by at most a multiplicative factor `Δ = 2 / λ²` and additive error `ε`. -/
theorem reasonable_set_extensions {Ω : DistFamily} {ε α β lam : ℝ} {N m : ℕ}
    (hP : IsReasonableParams Ω ε α β lam N) (hε : ε ≤ 1 / 4) (hm : N ≤ m)
    (A : Finset (Fin m → Bool)) :
    let B : Finset (Fin (m + 1) → Bool) := Finset.univ.filter fun x => Fin.init x ∈ A
    Ω.prob A ≤ (lam ^ 2)⁻¹ * Ω.prob B + ε ∧
      Ω.prob B ≤ (2 * (lam ^ 2)⁻¹) * Ω.prob A + ε := by
  classical
  intro B
  have ⟨_, _, _, hlam0, _, hNpos, hspec⟩ := hP
  let V : Finset (Fin m → Bool) := Finset.univ.filter fun y =>
    α * (m : ℝ) ≤ (weight y : ℝ) ∧ (weight y : ℝ) ≤ β * (m : ℝ)
  let W : Finset (Fin (m + 1) → Bool) := Finset.univ.filter fun x =>
    α * ((m + 1 : ℕ) : ℝ) ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ β * ((m + 1 : ℕ) : ℝ)
  have hm_pos : 0 < m := lt_of_lt_of_le hNpos hm
  have hV_compl : Ω.prob (Finset.univ \ V) ≤ ε := by
    rw [Ω.prob_compl hm_pos V]
    have := (hspec m hm).1
    linarith
  have hW_compl : Ω.prob (Finset.univ \ W) ≤ ε := by
    rw [Ω.prob_compl (Nat.succ_pos m) W]
    have := (hspec (m + 1) (by omega)).1
    linarith
  constructor
  · -- Part 1: `Ω_m(A) ≤ λ⁻² Ω_{m+1}(B) + ε`.
    have hsplit : Ω.prob A = Ω.prob (A ∩ V) + Ω.prob (A \ V) := by
      have hsd : A \ (A ∩ V) = A \ V := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
      have := Ω.prob_sdiff (Finset.inter_subset_left (s₁ := A) (s₂ := V))
      rw [hsd] at this; linarith
    have h1 : Ω.prob (A \ V) ≤ ε :=
      (Ω.prob_mono (Finset.sdiff_subset_sdiff (Finset.subset_univ A) le_rfl)).trans hV_compl
    have h2 : Ω.prob (A ∩ V) ≤ (lam ^ 2)⁻¹ * Ω.prob B := by
      have hterm : ∀ y ∈ A ∩ V,
          Ω.weight m y ≤ (lam ^ 2)⁻¹ * Ω.weight (m + 1) (Fin.snoc y false) := by
        intro y hy
        have hvy := (Finset.mem_filter.1 (Finset.mem_inter.1 hy).2).2
        have hwt : weight (Fin.snoc y false : Fin (m + 1) → Bool) = weight y := by
          simp [weight_snoc]
        exact (reasonable_distributions_restrictions hP hε (by omega : N + 1 ≤ m + 1)
          (Fin.snoc y false) y (Or.inl hwt) (Or.inr hvy)).2
      calc Ω.prob (A ∩ V) ≤ ∑ y ∈ A ∩ V, (lam ^ 2)⁻¹ * Ω.weight (m + 1) (Fin.snoc y false) :=
            Finset.sum_le_sum hterm
        _ = (lam ^ 2)⁻¹ * ∑ y ∈ A ∩ V, Ω.weight (m + 1) (Fin.snoc y false) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (lam ^ 2)⁻¹ * Ω.prob B := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hinj : Set.InjOn (fun y : Fin m → Bool =>
                Fin.snoc (α := fun _ => Bool) y false) ↑(A ∩ V) := by
              intro y₁ _ y₂ _ h
              funext i
              have := congrFun h i.castSucc
              simpa using this
            rw [← Finset.sum_image (f := Ω.weight (m + 1)) hinj]
            refine Ω.prob_mono fun x hx => ?_
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            simpa [Fin.init_snoc] using (Finset.mem_inter.1 hy).1
    linarith
  · -- Part 2: `Ω_{m+1}(B) ≤ 2 λ⁻² Ω_m(A) + ε`.
    have hsplit : Ω.prob B = Ω.prob (B ∩ W) + Ω.prob (B \ W) := by
      have hsd : B \ (B ∩ W) = B \ W := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
      have := Ω.prob_sdiff (Finset.inter_subset_left (s₁ := B) (s₂ := W))
      rw [hsd] at this; linarith
    have h1 : Ω.prob (B \ W) ≤ ε :=
      (Ω.prob_mono (Finset.sdiff_subset_sdiff (Finset.subset_univ B) le_rfl)).trans hW_compl
    have h2 : Ω.prob (B ∩ W) ≤ (2 * (lam ^ 2)⁻¹) * Ω.prob A := by
      have hterm : ∀ x ∈ B ∩ W, Ω.weight (m + 1) x ≤ (lam ^ 2)⁻¹ * Ω.weight m (Fin.init x) := by
        intro x hx
        have hwx := (Finset.mem_filter.1 (Finset.mem_inter.1 hx).2).2
        have hsnoc : x = Fin.snoc (Fin.init x) (x (Fin.last m)) := (Fin.snoc_init_self x).symm
        have hwt' : weight x = weight (Fin.init x) + if x (Fin.last m) = true then 1 else 0 := by
          conv_lhs => rw [hsnoc]
          exact weight_snoc (Fin.init x) (x (Fin.last m))
        have hwt : weight x = weight (Fin.init x) ∨ weight x = weight (Fin.init x) + 1 := by
          rw [hwt']; cases x (Fin.last m) <;> simp
        have hres := (reasonable_distributions_restrictions hP hε (by omega : N + 1 ≤ m + 1)
          x (Fin.init x) hwt (Or.inl hwx)).1
        have hinv : (lam ^ 2)⁻¹ * (lam ^ 2 * Ω.weight (m + 1) x) ≤
            (lam ^ 2)⁻¹ * Ω.weight m (Fin.init x) :=
          mul_le_mul_of_nonneg_left hres (by positivity)
        rwa [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at hinv
      have hsum_le : Ω.prob (B ∩ W) ≤
          (lam ^ 2)⁻¹ * ∑ x ∈ B ∩ W, Ω.weight m (Fin.init x) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm
      have hfib : ∑ x ∈ B ∩ W, Ω.weight m (Fin.init x) ≤ 2 * Ω.prob A := by
        calc ∑ x ∈ B ∩ W, Ω.weight m (Fin.init x)
            ≤ ∑ x ∈ B, Ω.weight m (Fin.init x) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
                fun x _ _ => Ω.nonneg m _
          _ = ∑ y ∈ A, (Ω.weight m y + Ω.weight m y) := by
              have hbij : ∑ x ∈ B, Ω.weight m (Fin.init x) =
                  ∑ p ∈ A ×ˢ ({false, true} : Finset Bool), Ω.weight m p.1 := by
                refine Finset.sum_bij (fun x _ => (Fin.init x, x (Fin.last m))) ?_ ?_ ?_ ?_
                · intro x hx
                  exact Finset.mem_product.2
                    ⟨(Finset.mem_filter.1 hx).2, by cases x (Fin.last m) <;> simp⟩
                · intro x₁ _ x₂ _ h
                  have h1 : Fin.init x₁ = Fin.init x₂ := congrArg Prod.fst h
                  have h2 : x₁ (Fin.last m) = x₂ (Fin.last m) := congrArg Prod.snd h
                  rw [← Fin.snoc_init_self x₁, ← Fin.snoc_init_self x₂, h1, h2]
                · intro p hp
                  refine ⟨Fin.snoc p.1 p.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                  · simpa [Fin.init_snoc] using (Finset.mem_product.1 hp).1
                  · ext <;> simp [Fin.init_snoc]
                · intro _ _; rfl
              rw [hbij, Finset.sum_product]
              refine Finset.sum_congr rfl fun y _ => by simp [two_mul]
          _ = 2 * Ω.prob A := by
              simp only [DistFamily.prob, ← two_mul, Finset.mul_sum]
      calc Ω.prob (B ∩ W) ≤ (lam ^ 2)⁻¹ * (2 * Ω.prob A) :=
            hsum_le.trans (mul_le_mul_of_nonneg_left hfib (by positivity))
        _ = (2 * (lam ^ 2)⁻¹) * Ω.prob A := by ring
    linarith

end Papers.arxiv_2604_22742
