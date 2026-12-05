module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadrita Paul, Anwesh Ray,
   "Multivariable automatic arrays and transcendence", arXiv:2604.12468 (v4),
   https://arxiv.org/abs/2604.12468v4. Original paper copyright (c) 2026 Aadrita Paul, Anwesh Ray
   (retained under license), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
   disclaimer of warranties; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or licensor is implied. See
   Papers/arxiv_2604_12468/README.md. -/

public import Papers.arxiv_2604_12468.SubspaceSetup

import PaperLib.NumberTheory.DiophantineApproximation.SchmidtSubspace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.NumberTheory.NumberField.PlacesOver.FinitePlace
import TauCeti.NumberTheory.UnitEquation.Nondegenerate

/-!
# Transcendence of Multivariable Automatic Series (`arXiv:2604.12468v4`, Theorem A)

This module formalizes the hyperplane dichotomy and main transcendence theorems (Theorem A) of
Aadrita Paul and Anwesh Ray, *Multivariable automatic arrays and
transcendence* (`arXiv:2604.12468v4`, Section 1.2 and Section 4):

1. `isRational_or_transcendental_of_syncStammer`: core transcendence engine combining
   `subspace_theorem_euclidHeight`, asymptotic elimination of `u_{2^r + 1} ≠ 0`, and
   the finitely generated `S`-unit theorem (`NumberField.finite_nondegenerateSolution_fg`) with
   multiplicative independence when `u_{2^r + 1} = 0`.
2. `isRational_or_transcendental_one`: unconditional `r = 1` case (Adamczewski–Bugeaud) for every
   `k_0`-automatic integer sequence (`k_0 ≥ 2`) and base `a_0 ≥ 2`.
3. `isRational_or_transcendental_of_stammerExponent_gt`: repaired multidimensional Theorem A for all
   `r ≥ 1` and multiplicatively independent `a_1, …, a_r ≥ 2` when the synchronized stammering
   exponent satisfies
   `w > r * (C + 1) * c₂ * Real.log (Finset.univ.sup a) / (c₁ * Real.log 2)`.

## Main declarations

- `Papers.arxiv_2604_12468.isRational_or_transcendental_of_syncStammer`
- `Papers.arxiv_2604_12468.isRational_or_transcendental_one`
- `Papers.arxiv_2604_12468.isRational_or_transcendental_of_stammerExponent_gt`
-/

public section

open AutomaticSequence Dynamics Filter Finset MvPolynomial NumberField TauCeti Topology

namespace Papers.arxiv_2604_12468
/-! ### Hyperplane dichotomy and transcendence engine -/

section TranscendenceEngine

variable {r : ℕ}

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma tendsto_finset_sum_nhds_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_prod_nhds_one {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 1)) :
    Tendsto (fun n ↦ ∏ i ∈ s, f i n) atTop (nhds 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_rpow_mul_exp_neg_nhds_zero (p : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ p * Real.exp (-x)) atTop (nhds 0) := by
  have hnat := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero ⌈p⌉₊
  refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨0, fun x _ ↦ by positivity⟩) ?_ hnat
  filter_upwards [Filter.eventually_ge_atTop 1] with x hx1
  have hle : x ^ p ≤ x ^ ⌈p⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil p)
  exact mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)

private lemma exists_infinite_hyperplane_of_eventually_approx {F : Type*} [Field F] [Algebra ℚ F]
    [Algebra.IsAlgebraic ℚ F] {a : Fin r → ℕ} (ha : ∀ i, 2 ≤ a i)
    (w : AbsoluteValue ℚ ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v : InfinitePlace ℚ, (w v.1).LiesOver v.1)
    (hwFin : ∀ v ∈ primePlacesDivProd ha, (w v.1).LiesOver v.1)
    (αF : F) {ε : ℝ} (hε : 0 < ε)
    (xSeq : ℕ → (Finset (Fin r) ⊕ Unit) → ℚ)
    (hx_ne : ∀ n, xSeq n ≠ 0)
    (hevent : ∀ᶠ n in atTop,
      euclidApproxProd ℚ (primePlacesDivProd ha) w (transcendenceForms αF) (xSeq n) ≤
        euclidMulHeight (xSeq n) ^ (-((2 ^ r + 1 : ℕ) : ℝ) - ε)) :
    ∃ u : (Finset (Fin r) ⊕ Unit) → ℚ, u ≠ 0 ∧
      {n : ℕ | ∑ j, u j * xSeq n j = 0}.Infinite := by
  have hι : 2 ≤ Fintype.card (Finset (Fin r) ⊕ Unit) := by
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    simp only [Fintype.card_sum, Fintype.card_finset, Fintype.card_fin, Fintype.card_unit]
    omega
  obtain ⟨T, hT_proper, hT_cov⟩ :=
    subspace_theorem_euclidHeight (K := ℚ) hι (primePlacesDivProd ha) w hwInf hwFin
      (transcendenceForms αF)
      (fun v ↦ linearIndependent_transcendenceForms αF (.inl v))
      (fun v _ ↦ linearIndependent_transcendenceForms αF (.inr v)) hε
  rw [Filter.eventually_atTop] at hevent
  obtain ⟨N₀, hN₀⟩ := hevent
  have h_in_T : ∀ n ∈ Set.Ici N₀, ∃ W : {W : Submodule ℚ ((Finset (Fin r) ⊕ Unit) → ℚ) // W ∈ T},
      xSeq n ∈ W.1 := fun n hn ↦ by
    have hcard : (Fintype.card (Finset (Fin r) ⊕ Unit) : ℝ) = ((2 ^ r + 1 : ℕ) : ℝ) := by simp
    have happrox := hN₀ n hn
    rw [← hcard] at happrox
    obtain ⟨W, hWT, hxW⟩ := hT_cov (xSeq n) (hx_ne n) happrox
    exact ⟨⟨W, hWT⟩, hxW⟩
  choose W_of hW_of using h_in_T
  have hIci_inf : (Set.Ici N₀).Infinite := Set.Ici_infinite N₀
  obtain ⟨W₀, hinf_W₀⟩ :=
    Finite.exists_infinite_fiber (f := fun n : ↥(Set.Ici N₀) ↦ W_of n.1 n.2)
  have hW₀_lt : W₀.1 < ⊤ := lt_top_iff_ne_top.mpr (hT_proper W₀.1 W₀.2)
  obtain ⟨φ, hφ_ne, hW₀_ker⟩ := Submodule.exists_le_ker_of_lt_top W₀.1 hW₀_lt
  let u : (Finset (Fin r) ⊕ Unit) → ℚ := fun j ↦ φ (Pi.single j 1)
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hφ_ne
    refine LinearMap.ext fun y ↦ ?_
    have hy : y = ∑ j, y j • Pi.single j (1 : ℚ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hy, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, show φ (Pi.single j 1) = u j from rfl, hu0, Pi.zero_apply, mul_zero]
  refine ⟨u, hu_ne, ?_⟩
  have hsub : Set.image Subtype.val {n : ↥(Set.Ici N₀) | W_of n.1 n.2 = W₀} ⊆
      {n : ℕ | ∑ j, u j * xSeq n j = 0} := by
    rintro _ ⟨n, hn, rfl⟩
    have hmem : xSeq n.1 ∈ W₀.1 := hn ▸ hW_of n.1 n.2
    have hker : φ (xSeq n.1) = 0 := hW₀_ker hmem
    have hy : xSeq n.1 = ∑ j, xSeq n.1 j • Pi.single j (1 : ℚ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hy, map_sum] at hker
    simp only [map_smul, smul_eq_mul] at hker
    simpa [u, mul_comm] using hker
  exact ((Set.infinite_coe_iff.mp hinf_W₀).image Subtype.val_injective.injOn).mono hsub

private lemma array_bounded_of_coord_automatic {r : ℕ} {k : Fin r → ℕ} [∀ i, NeZero (k i)]
    (hk : ∀ i, 2 ≤ k i) {p : Fin r → ℕ → ℤ} (hp : ∀ i, IsAutomatic (k i) (p i))
    (f : (Fin r → ℤ) → ℤ) :
    ∃ M : ℕ, ∀ m : Fin r → ℕ, |f fun i ↦ p i (m i)| ≤ (M : ℤ) :=
  exists_abs_le_of_int (isMultiAutomatic_fin_of_coord_isAutomatic (r := r) hk hp f)

private lemma not_irrational_of_hyperplane_inr_ne_zero {r : ℕ} {a : Fin r → ℕ}
    (ha : ∀ i, 2 ≤ a i) {k : Fin r → ℕ} [∀ i, NeZero (k i)] (hk : ∀ i, 2 ≤ k i)
    {p : Fin r → ℕ → ℤ} (hp : ∀ i, IsAutomatic (k i) (p i)) (f : (Fin r → ℤ) → ℤ)
    (S : SyncStammerData r p)
    {u : (Finset (Fin r) ⊕ Unit) → ℚ} (hu_inr : u (.inr ()) ≠ 0)
    (hinf : {n : ℕ | ∑ j, u j *
      subspaceVec a (S.preLen n) (S.perLen n)
        (fun m ↦ f fun i ↦
          periodicApproxSeq (p i) (S.preLen n i) (S.perLen n i) (m i)) j = 0}.Infinite) :
    ¬ Irrational (multiAutoSeries a fun m ↦ f fun i ↦ p i (m i)) := by
  let c : (Fin r → ℕ) → ℤ := fun m ↦ f fun i ↦ p i (m i)
  let c' : ℕ → (Fin r → ℕ) → ℤ := fun n m ↦
    f fun i ↦ periodicApproxSeq (p i) (S.preLen n i) (S.perLen n i) (m i)
  let xSeq : ℕ → (Finset (Fin r) ⊕ Unit) → ℚ := fun n ↦
    subspaceVec a (S.preLen n) (S.perLen n) (c' n)
  let α : ℝ := multiAutoSeries a c
  have hB_pos : (1 : ℝ) < (S.scaleBase : ℝ) := Nat.one_lt_cast.mpr (by have := S.hscaleBase; omega)
  have hs_tendsto : ∀ i : Fin r, Tendsto (fun n ↦ S.perLen n i) atTop atTop := by
    intro i
    rw [tendsto_atTop_atTop]
    intro b
    have hpow : Tendsto (fun n : ℕ ↦ S.lowConst * (S.scaleBase : ℝ) ^ n) atTop atTop :=
      Tendsto.const_mul_atTop S.hlow_pos (tendsto_pow_atTop_atTop_of_one_lt hB_pos)
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hpow) (b : ℝ)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have hle : (b : ℝ) ≤ (S.perLen n i : ℝ) :=
      (hN n (le_of_max_le_left hn)).trans (S.hs_low n i hn1)
    exact Nat.cast_le.mp hle
  have hinv_pow_tendsto : ∀ i : Fin r,
      Tendsto (fun n ↦ ((a i : ℝ)⁻¹) ^ (S.perLen n i)) atTop (nhds 0) := fun i ↦ by
    have hai : (2 : ℝ) ≤ (a i : ℝ) := Nat.ofNat_le_cast.mpr (ha i)
    refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by rw [inv_lt_one₀ (by linarith)]; linarith)).comp (hs_tendsto i)
  let D : ℕ → ℝ := fun n ↦ ∏ i : Fin r, (a i : ℝ) ^ (S.preLen n i + S.perLen n i)
  have hD_pos : ∀ n, 0 < D n := fun n ↦
    Finset.prod_pos fun i _ ↦ pow_pos (Nat.cast_pos.mpr (by have := ha i; omega)) _
  have h_empty : Tendsto (fun n ↦ (xSeq n (.inl ∅) : ℝ) / D n) atTop (nhds 1) := by
    have heq : ∀ n, (xSeq n (.inl ∅) : ℝ) / D n = 1 := fun n ↦ by
      have hnum : (xSeq n (.inl ∅) : ℝ) = D n := by simp [xSeq, D]
      rw [hnum, div_self (hD_pos n).ne']
    simp_rw [heq]
    exact tendsto_const_nhds
  have h_nonempty : ∀ I : Finset (Fin r), I ≠ ∅ →
      Tendsto (fun n ↦ (xSeq n (.inl I) : ℝ) / D n) atTop (nhds 0) := by
    intro I hI
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hI
    have hbound : ∀ n, ‖(xSeq n (.inl I) : ℝ) / D n‖ ≤ ((a i₀ : ℝ)⁻¹) ^ (S.perLen n i₀) := by
      intro n
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hD_pos n)]
      have hnum_abs : |(xSeq n (.inl I) : ℝ)| =
          (∏ i ∈ Finset.univ \ I, (a i : ℝ) ^ (S.preLen n i + S.perLen n i)) *
            (∏ i ∈ I, (a i : ℝ) ^ (S.preLen n i)) := by
        simp only [xSeq, subspaceVec_inl, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
          Rat.cast_prod, Rat.cast_natCast, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        rw [abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (Nat.cast_nonneg _) _),
          abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (Nat.cast_nonneg _) _)]
      have hD_split : D n =
          (∏ i ∈ Finset.univ \ I, (a i : ℝ) ^ (S.preLen n i + S.perLen n i)) *
            (∏ i ∈ I, (a i : ℝ) ^ (S.preLen n i + S.perLen n i)) :=
        (Finset.prod_sdiff (Finset.subset_univ I)).symm
      rw [hnum_abs, hD_split, mul_div_mul_left _ _
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦
          pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := ha i; omega)))]
      have hdiv_prod :
          (∏ i ∈ I, (a i : ℝ) ^ (S.preLen n i)) /
            (∏ i ∈ I, (a i : ℝ) ^ (S.preLen n i + S.perLen n i)) =
          ∏ i ∈ I, ((a i : ℝ)⁻¹) ^ (S.perLen n i) := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hai_ne : (a i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := ha i; omega)
        rw [pow_add, div_mul_cancel_left₀ (pow_ne_zero _ hai_ne), inv_pow]
      rw [hdiv_prod]
      calc ∏ i ∈ I, ((a i : ℝ)⁻¹) ^ (S.perLen n i)
          ≤ ∏ i ∈ I, (if i = i₀ then ((a i₀ : ℝ)⁻¹) ^ (S.perLen n i₀) else 1) := by
            refine finset_prod_le_prod_nonneg I (fun i _ ↦ by positivity) fun i _ ↦ ?_
            split_ifs with hEq
            · subst hEq; exact le_rfl
            · have hai : (2 : ℝ) ≤ (a i : ℝ) := Nat.ofNat_le_cast.mpr (ha i)
              exact pow_le_one₀ (by positivity) (by rw [inv_le_one₀ (by linarith)]; linarith)
        _ = ((a i₀ : ℝ)⁻¹) ^ (S.perLen n i₀) := by simp [hi₀]
    exact squeeze_zero_norm hbound (hinv_pow_tendsto i₀)
  obtain ⟨M, hM⟩ := array_bounded_of_coord_automatic hk hp f
  have hc'_bdd : ∀ n m, |c' n m| ≤ (M : ℤ) := by
    intro n m
    choose m' hm' using fun i ↦
      exists_eq_periodicApproxSeq (p i) (S.preLen n i) (S.perLen n i) (m i)
    have hceq : c' n m = c m' := by simp [c', c, hm']
    rw [hceq]
    exact hM m'
  have h_alpha_n : Tendsto (fun n ↦ multiAutoSeries a (c' n)) atTop (nhds α) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero'
      (g := fun n ↦ (2 * (M : ℝ) * (∏ i : Fin r, (a i : ℝ) / ((a i : ℝ) - 1))) *
        ∑ i₀ : Fin r, ((a i₀ : ℝ)⁻¹) ^ (S.preLen n i₀ + ⌈S.w * (S.perLen n i₀ : ℝ)⌉₊))
      (Filter.eventually_atTop.mpr ⟨0, fun _ _ ↦ norm_nonneg _⟩)
      (Filter.eventually_atTop.mpr ⟨1, fun n hn1 ↦ ?_⟩) ?_
    · rw [Real.norm_eq_abs, abs_sub_comm]
      refine abs_multiAutoSeries_sub_le_of_agree ha hM (hc'_bdd n)
        (B := fun i₀ ↦ S.preLen n i₀ + ⌈S.w * (S.perLen n i₀ : ℝ)⌉₊) fun m hm ↦ ?_
      dsimp only [c, c']
      congr 1
      ext i
      exact S.hagree n i (m i) hn1 (hm i)
    · have hsum_zero : Tendsto (fun n ↦
          ∑ i₀ : Fin r, ((a i₀ : ℝ)⁻¹) ^ (S.preLen n i₀ + ⌈S.w * (S.perLen n i₀ : ℝ)⌉₊))
          atTop (nhds 0) :=
        tendsto_finset_sum_nhds_zero Finset.univ _ fun i₀ _ ↦ by
          have hai : (2 : ℝ) ≤ (a i₀ : ℝ) := Nat.ofNat_le_cast.mpr (ha i₀)
          have hpow_ge : Tendsto (fun n ↦ S.preLen n i₀ + ⌈S.w * (S.perLen n i₀ : ℝ)⌉₊)
              atTop atTop := by
            refine tendsto_atTop_mono (fun n ↦ ?_) (hs_tendsto i₀)
            have hceil : S.perLen n i₀ ≤ ⌈S.w * (S.perLen n i₀ : ℝ)⌉₊ := by
              rw [← Nat.cast_le (α := ℝ)]
              exact (le_mul_of_one_le_left (Nat.cast_nonneg _) S.hw.le).trans
                (Nat.le_ceil (S.w * (S.perLen n i₀ : ℝ)))
            exact hceil.trans (Nat.le_add_left _ _)
          exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            (by rw [inv_lt_one₀ (by linarith)]; linarith)).comp hpow_ge
      simpa using hsum_zero.const_mul
        (2 * (M : ℝ) * (∏ i : Fin r, (a i : ℝ) / ((a i : ℝ) - 1)))
  have h_denom_ratio : Tendsto (fun n ↦ (approxDenom a (S.preLen n) (S.perLen n) : ℝ) / D n)
      atTop (nhds 1) := by
    have heq : ∀ n, (approxDenom a (S.preLen n) (S.perLen n) : ℝ) / D n =
        ∏ i : Fin r, (1 - ((a i : ℝ)⁻¹) ^ (S.perLen n i)) := by
      intro n
      rw [approxDenom_def]
      dsimp only [D]
      push_cast
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hai_ne : (a i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := ha i; omega)
      rw [pow_add, mul_div_mul_left _ _ (pow_ne_zero _ hai_ne), sub_div,
        div_self (pow_ne_zero _ hai_ne), one_div, inv_pow]
    simp_rw [heq]
    exact tendsto_finset_prod_nhds_one Finset.univ _ fun i _ ↦ by
      simpa using tendsto_const_nhds.sub (hinv_pow_tendsto i)
  have h_inr_lim : Tendsto (fun n ↦ (xSeq n (.inr ()) : ℝ) / D n) atTop (nhds (-α)) := by
    have hev : ∀ᶠ n in atTop,
        (xSeq n (.inr ()) : ℝ) / D n =
          -((approxDenom a (S.preLen n) (S.perLen n) : ℝ) / D n) * multiAutoSeries a (c' n) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn1 ↦ ?_⟩
      have hrep := (exists_approxPoly_rat_rep ha (hc'_bdd n) (S.preLen n)
        (fun i ↦ S.hs_pos n i hn1) (fun m i hm ↦ by
          dsimp only [c']
          congr 1
          ext j
          by_cases hji : j = i
          · subst hji
            simp only [Function.update_self]
            exact periodicApproxSeq_add_period hm
          · simp [Function.update_of_ne hji])).1
      have hden_ne : (approxDenom a (S.preLen n) (S.perLen n) : ℝ) ≠ 0 :=
        Rat.cast_ne_zero.mpr (approxDenom_ne_zero ha _ fun i ↦ S.hs_pos n i hn1)
      have hx_inr : (xSeq n (.inr ()) : ℝ) =
          -((approxDenom a (S.preLen n) (S.perLen n) : ℝ) * multiAutoSeries a (c' n)) := by
        rw [← hrep]
        simp only [xSeq, subspaceVec_inr, Rat.cast_neg, Rat.cast_div]
        rw [mul_div_cancel₀ _ hden_ne]
      rw [hx_inr, neg_div, neg_mul, mul_div_right_comm]
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    simpa using h_denom_ratio.neg.mul h_alpha_n
  have h_total_lim :
      Tendsto (fun n ↦ ∑ j : Finset (Fin r) ⊕ Unit, (u j : ℝ) * (xSeq n j : ℝ) / D n)
        atTop (nhds ((u (.inl ∅) : ℝ) - (u (.inr ()) : ℝ) * α)) := by
    have hsplit : ∀ n,
        (∑ j : Finset (Fin r) ⊕ Unit, (u j : ℝ) * (xSeq n j : ℝ) / D n) =
          (u (.inl ∅) : ℝ) * ((xSeq n (.inl ∅) : ℝ) / D n) +
          (∑ I ∈ Finset.univ.erase (∅ : Finset (Fin r)),
            (u (.inl I) : ℝ) * ((xSeq n (.inl I) : ℝ) / D n)) +
          (u (.inr ()) : ℝ) * ((xSeq n (.inr ()) : ℝ) / D n) := by
      intro n
      rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin r)))]
      simp only [mul_div_assoc]
    simp_rw [hsplit]
    have h1 := h_empty.const_mul (u (.inl ∅) : ℝ)
    have h2 : Tendsto (fun n ↦ ∑ I ∈ Finset.univ.erase (∅ : Finset (Fin r)),
        (u (.inl I) : ℝ) * ((xSeq n (.inl I) : ℝ) / D n)) atTop (nhds 0) :=
      tendsto_finset_sum_nhds_zero (Finset.univ.erase (∅ : Finset (Fin r))) _ fun I hI ↦ by
        simpa using (h_nonempty I (Finset.ne_of_mem_erase hI)).const_mul (u (.inl I) : ℝ)
    have h3 := h_inr_lim.const_mul (u (.inr ()) : ℝ)
    have hsum := (h1.add h2).add h3
    convert hsum using 2
    ring
  let S_zero : Set ℕ := {n : ℕ | ∑ j, u j * xSeq n j = 0}
  have h_zero_along :
      Tendsto (fun n ↦ ∑ j : Finset (Fin r) ⊕ Unit, (u j : ℝ) * (xSeq n j : ℝ) / D n)
        (atTop ⊓ Filter.principal S_zero) (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    refine Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun n hn ↦ ?_)
    have hnum : (∑ j : Finset (Fin r) ⊕ Unit, (u j : ℝ) * (xSeq n j : ℝ)) = 0 := by
      exact_mod_cast hn
    dsimp only
    rw [← Finset.sum_div, hnum, zero_div]
  have hneBot : NeBot (atTop ⊓ Filter.principal S_zero) := by
    refine Filter.inf_principal_neBot_iff.mpr fun s hs ↦ ?_
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hs
    obtain ⟨n, hns, hNn⟩ := hinf.exists_gt N
    exact ⟨n, hN n hNn.le, hns⟩
  have heq_zero : (u (.inl ∅) : ℝ) - (u (.inr ()) : ℝ) * α = 0 :=
    tendsto_nhds_unique (h_total_lim.mono_left inf_le_left) h_zero_along
  have hα_rat : α = ((u (.inl ∅) / u (.inr ()) : ℚ) : ℝ) := by
    have hu_real : (u (.inr ()) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hu_inr
    rw [Rat.cast_div, eq_div_iff hu_real]
    dsimp only [α] at heq_zero ⊢
    linarith [heq_zero]
  dsimp only [α] at hα_rat
  rw [hα_rat]
  exact Rat.not_irrational _

private lemma false_of_hyperplane_inr_eq_zero {r : ℕ} {a : Fin r → ℕ}
    (ha : ∀ i, 2 ≤ a i) (hindep : IsMultiplicativelyIndependent (baseUnits a ha))
    {p : Fin r → ℕ → ℤ} (f : (Fin r → ℤ) → ℤ) (S : SyncStammerData r p)
    {u : (Finset (Fin r) ⊕ Unit) → ℚ} (hu_ne : u ≠ 0) (hu_inr : u (.inr ()) = 0)
    (hinf : {n : ℕ | ∑ j, u j *
      subspaceVec a (S.preLen n) (S.perLen n)
        (fun m ↦ f fun i ↦
          periodicApproxSeq (p i) (S.preLen n i) (S.perLen n i) (m i)) j = 0}.Infinite) :
    False := by
  let u' : Finset (Fin r) → ℚ := fun I ↦ u (.inl I) * (-1 : ℚ) ^ I.card
  have hu'_ne : u' ≠ 0 := by
    intro h0
    apply hu_ne
    ext j
    rcases j with I | ⟨⟩
    · have hI := congrFun h0 I
      dsimp only [u'] at hI
      exact (mul_eq_zero.mp hI).resolve_right (pow_ne_zero _ (by decide))
    · exact hu_inr
  let NZ : Finset (Finset (Fin r)) := Finset.univ.filter fun I ↦ u' I ≠ 0
  have hNZ_ne : NZ.Nonempty := by
    obtain ⟨I₀, hI₀⟩ := Function.ne_iff.mp hu'_ne
    exact ⟨I₀, Finset.mem_filter.mpr ⟨Finset.mem_univ I₀, hI₀⟩⟩
  obtain ⟨I₁, hI₁_mem, hI₁_min⟩ := Finset.exists_min_image NZ Finset.card hNZ_ne
  have hu'I₁ : u' I₁ ≠ 0 := (Finset.mem_filter.mp hI₁_mem).2
  let S_idx : Finset (Finset (Fin r)) := NZ.erase I₁
  let coeff : S_idx → ℚ := fun I ↦ -u' I.1 / u' I₁
  let z : ℕ → S_idx → ℚˣ := fun n I ↦
    (∏ i ∈ Finset.univ \ I.1, (baseUnits a ha i) ^ (S.perLen n i : ℤ)) /
      (∏ j ∈ Finset.univ \ I₁, (baseUnits a ha j) ^ (S.perLen n j : ℤ))
  let H₁ : Set ℕ := {n : ℕ | ∑ j, u j *
    subspaceVec a (S.preLen n) (S.perLen n)
      (fun m ↦ f fun i ↦ periodicApproxSeq (p i) (S.preLen n i) (S.perLen n i) (m i)) j = 0} ∩
    Set.Ici 1
  have hH₁_inf : H₁.Infinite :=
    (hinf.sdiff (Set.finite_lt_nat 1)).mono (by
      rintro n ⟨h1, h2⟩
      exact ⟨h1, Nat.not_lt.mp h2⟩)
  have hsum_one : ∀ n ∈ H₁, ∑ I : S_idx, coeff I * (z n I : ℚ) = 1 := by
    intro n hn
    have hrel0 : ∑ j, u j *
        subspaceVec a (S.preLen n) (S.perLen n)
          (fun m ↦ f fun i ↦ periodicApproxSeq (p i) (S.preLen n i) (S.perLen n i) (m i)) j = 0 :=
      hn.1
    rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), hu_inr, zero_mul, add_zero] at hrel0
    let P_pre : ℚ := ∏ i : Fin r, (a i : ℚ) ^ S.preLen n i
    have hP_pre_ne : P_pre ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := ha i; omega))
    have hterm : ∀ I : Finset (Fin r),
        u (.inl I) * subspaceVec a (S.preLen n) (S.perLen n)
          (fun m ↦ f fun i ↦ periodicApproxSeq (p i) (S.preLen n i) (S.perLen n i) (m i)) (.inl I) =
        P_pre * (u' I * ∏ i ∈ Finset.univ \ I, (a i : ℚ) ^ S.perLen n i) := by
      intro I
      rw [subspaceVec_inl]
      have hsplit : (∏ i ∈ Finset.univ \ I, (a i : ℚ) ^ (S.preLen n i + S.perLen n i)) *
          (∏ i ∈ I, (a i : ℚ) ^ S.preLen n i) =
          P_pre * ∏ i ∈ Finset.univ \ I, (a i : ℚ) ^ S.perLen n i := by
        simp_rw [pow_add, Finset.prod_mul_distrib]
        calc ((∏ i ∈ Finset.univ \ I, (a i : ℚ) ^ S.preLen n i) *
              (∏ i ∈ Finset.univ \ I, (a i : ℚ) ^ S.perLen n i)) *
              (∏ i ∈ I, (a i : ℚ) ^ S.preLen n i)
            = ((∏ i ∈ Finset.univ \ I, (a i : ℚ) ^ S.preLen n i) *
                (∏ i ∈ I, (a i : ℚ) ^ S.preLen n i)) *
                (∏ i ∈ Finset.univ \ I, (a i : ℚ) ^ S.perLen n i) := by ring
          _ = P_pre * ∏ i ∈ Finset.univ \ I, (a i : ℚ) ^ S.perLen n i := by
              rw [Finset.prod_sdiff (Finset.subset_univ I)]
      calc u (.inl I) * ((-1 : ℚ) ^ I.card *
              (∏ i ∈ Finset.univ \ I, (a i : ℚ) ^ (S.preLen n i + S.perLen n i)) *
              (∏ i ∈ I, (a i : ℚ) ^ S.preLen n i))
          = (u (.inl I) * (-1 : ℚ) ^ I.card) *
              ((∏ i ∈ Finset.univ \ I, (a i : ℚ) ^ (S.preLen n i + S.perLen n i)) *
                (∏ i ∈ I, (a i : ℚ) ^ S.preLen n i)) := by ring
        _ = u' I * (P_pre * ∏ i ∈ Finset.univ \ I, (a i : ℚ) ^ S.perLen n i) := by
            rw [hsplit]
        _ = P_pre * (u' I * ∏ i ∈ Finset.univ \ I, (a i : ℚ) ^ S.perLen n i) := by ring
    simp_rw [hterm, ← Finset.mul_sum] at hrel0
    have hrel1 : ∑ I : Finset (Fin r), u' I * ∏ i ∈ Finset.univ \ I, (a i : ℚ) ^ S.perLen n i = 0 :=
      (mul_eq_zero.mp hrel0).resolve_left hP_pre_ne
    have hrel_NZ : ∑ I ∈ NZ, u' I * ∏ i ∈ Finset.univ \ I, (a i : ℚ) ^ S.perLen n i = 0 := by
      rw [← hrel1]
      refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun I _ hI_not ↦ ?_
      have hu0 : u' I = 0 := Classical.not_not.mp fun hne ↦
        hI_not (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hne⟩)
      simp [hu0]
    rw [← Finset.add_sum_erase NZ _ hI₁_mem] at hrel_NZ
    let denom : ℚ := u' I₁ * ∏ j ∈ Finset.univ \ I₁, (a j : ℚ) ^ S.perLen n j
    have hdenom_ne : denom ≠ 0 := mul_ne_zero hu'I₁ (Finset.prod_ne_zero_iff.mpr fun j _ ↦
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := ha j; omega)))
    have hprod_val : ∀ s : Finset (Fin r),
        ((∏ i ∈ s, (baseUnits a ha i) ^ (S.perLen n i : ℤ) : ℚˣ) : ℚ) =
          ∏ i ∈ s, (a i : ℚ) ^ S.perLen n i := by
      intro s
      rw [← Units.coeHom_apply, map_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by
        simp [Units.coeHom_apply, baseUnits_apply]
    calc ∑ I : S_idx, coeff I * (z n I : ℚ)
        = ∑ I : S_idx, -(u' I.1 * ∏ i ∈ Finset.univ \ I.1, (a i : ℚ) ^ S.perLen n i) / denom := by
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          dsimp only [coeff, z, denom]
          rw [Units.val_div_eq_div_val, hprod_val, hprod_val]
          ring
      _ = -(∑ I : S_idx, u' I.1 * ∏ i ∈ Finset.univ \ I.1, (a i : ℚ) ^ S.perLen n i) / denom := by
          rw [← Finset.sum_div, Finset.sum_neg_distrib]
      _ = 1 := by
          have herase : (∑ I : S_idx, u' I.1 * ∏ i ∈ Finset.univ \ I.1, (a i : ℚ) ^ S.perLen n i) =
              -denom := by
            rw [Finset.sum_coe_sort S_idx
              (fun I ↦ u' I * ∏ i ∈ Finset.univ \ I, (a i : ℚ) ^ S.perLen n i)]
            linear_combination hrel_NZ
          rw [herase, neg_neg, div_self hdenom_ne]
  have hcompl : ∀ n : ↥H₁, ∃ J : Finset S_idx,
      IsNondegenerateSolution (fun I : ↥(Jᶜ) ↦ coeff I.1) (fun I : ↥(Jᶜ) ↦ (z n.1 I.1 : ℚ)) := by
    intro n
    obtain ⟨J, _, hnd⟩ :=
      TauCeti.exists_sum_eq_zero_and_isNondegenerateSolution_compl (hsum_one n.1 n.2)
    exact ⟨J, hnd⟩
  choose J_of hJ_of using hcompl
  have : Infinite ↥H₁ := hH₁_inf.to_subtype
  obtain ⟨J₀, hJ₀_inf⟩ := Finite.exists_infinite_fiber J_of
  let Γ : Subgroup ℚˣ := Subgroup.closure (Set.range (baseUnits a ha))
  have hΓ_fg : Γ.FG := (Subgroup.fg_iff Γ).mpr ⟨Set.range (baseUnits a ha), rfl, Set.finite_range _⟩
  have hz_mem_Γ : ∀ (n : ℕ) (I : S_idx), z n I ∈ Γ := by
    intro n I
    refine Subgroup.div_mem Γ ?_ ?_
    · refine Subgroup.prod_mem Γ fun i _ ↦ Subgroup.zpow_mem Γ ?_ _
      exact Subgroup.subset_closure ⟨i, rfl⟩
    · refine Subgroup.prod_mem Γ fun j _ ↦ Subgroup.zpow_mem Γ ?_ _
      exact Subgroup.subset_closure ⟨j, rfl⟩
  let Sol : Set (↥(J₀ᶜ) → ℚˣ) :=
    {x | (∀ I, x I ∈ Γ) ∧
      TauCeti.IsNondegenerateSolution (fun I : ↥(J₀ᶜ) ↦ coeff I.1) (fun I ↦ (x I : ℚ))}
  have hSol_fin : Sol.Finite := NumberField.finite_nondegenerateSolution_fg hΓ_fg _
  let H₂ : Set ℕ := Subtype.val '' {n : ↥H₁ | J_of n = J₀}
  have hH₂_inf : H₂.Infinite :=
    (Set.infinite_coe_iff.mp hJ₀_inf).image Subtype.val_injective.injOn
  have hmaps : Set.MapsTo (fun n : ℕ ↦ fun I : ↥(J₀ᶜ) ↦ z n I.1) H₂ Sol := by
    rintro _ ⟨n, hn, rfl⟩
    refine ⟨fun I ↦ hz_mem_Γ n.1 I.1, ?_⟩
    have hnd := hJ_of n
    rw [hn] at hnd
    exact hnd
  have hnot_inj : ¬ Set.InjOn (fun n : ℕ ↦ fun I : ↥(J₀ᶜ) ↦ z n I.1) H₂ := fun hinj ↦
    hH₂_inf (hSol_fin.of_injOn hmaps hinj)
  rw [Set.InjOn] at hnot_inj
  push Not at hnot_inj
  obtain ⟨m₁, hm₁, m₂, hm₂, hz_eq, hm_ne⟩ := hnot_inj
  obtain ⟨n₁, n₂, hn₁, hn₂, hn_lt, hz_eq'⟩ :
      ∃ n₁ n₂ : ℕ, n₁ ∈ H₂ ∧ n₂ ∈ H₂ ∧ n₁ < n₂ ∧
        (fun I : ↥(J₀ᶜ) ↦ z n₁ I.1) = (fun I : ↥(J₀ᶜ) ↦ z n₂ I.1) := by
    rcases lt_or_gt_of_ne hm_ne with hlt | hgt
    · exact ⟨m₁, m₂, hm₁, hm₂, hlt, hz_eq⟩
    · exact ⟨m₂, m₁, hm₂, hm₁, hgt, hz_eq.symm⟩
  obtain ⟨k₁, hk₁, rfl⟩ := hn₁
  obtain ⟨k₂, hk₂, rfl⟩ := hn₂
  have hJc_ne : (J₀ᶜ : Finset S_idx).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hnd := hJ_of k₁
    rw [hk₁] at hnd
    have hsum1 := hnd.sum_eq_one
    rw [hempty] at hsum1
    exact absurd hsum1 (by simp)
  obtain ⟨I₂, hI₂_mem⟩ := hJc_ne
  have hI₂_ne_I₁ : I₂.1 ≠ I₁ := (Finset.mem_erase.mp I₂.2).1
  have hI₂_in_NZ : I₂.1 ∈ NZ := (Finset.mem_erase.mp I₂.2).2
  have hnot_sub : ¬ (I₂.1 ⊆ I₁) := fun hsub ↦
    hI₂_ne_I₁ (Finset.eq_of_subset_of_card_le hsub (hI₁_min I₂.1 hI₂_in_NZ))
  obtain ⟨iStar, hiStar_in, hiStar_not⟩ := Finset.not_subset.mp hnot_sub
  let e : ℕ → Fin r → ℤ := fun n i ↦
    (if i ∉ I₂.1 then (S.perLen n i : ℤ) else 0) -
      (if i ∉ I₁ then (S.perLen n i : ℤ) else 0)
  have hz_eq_zpow : ∀ n : ℕ, z n I₂ = zpowProd (baseUnits a ha) (e n) := by
    intro n
    rw [zpowProd_def]
    dsimp only [z, e]
    simp only [zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib, div_eq_mul_inv]
    congr 1
    · rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ \ I₂.1))
        (fun i _ hi ↦ by simp at hi; simp [hi])]
      exact Finset.prod_congr rfl fun i hi ↦ by
        have hni : i ∉ I₂.1 := (Finset.mem_sdiff.mp hi).2
        simp [hni]
    · congr 1
      rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ \ I₁))
        (fun i _ hi ↦ by simp at hi; simp [hi])]
      exact Finset.prod_congr rfl fun i hi ↦ by
        have hni : i ∉ I₁ := (Finset.mem_sdiff.mp hi).2
        simp [hni]
  have hz12 : z k₁.1 I₂ = z k₂.1 I₂ := congrFun hz_eq' ⟨I₂, hI₂_mem⟩
  rw [hz_eq_zpow k₁.1, hz_eq_zpow k₂.1] at hz12
  have hdiff_one : zpowProd (baseUnits a ha) (e k₁.1 - e k₂.1) = 1 := by
    rw [zpowProd_sub, hz12, div_self']
  have he_eq : e k₁.1 iStar = e k₂.1 iStar :=
    sub_eq_zero.mp (congrFun (hindep (e k₁.1 - e k₂.1) hdiff_one) iStar)
  dsimp only [e] at he_eq
  simp only [hiStar_in, not_true_eq_false, ↓reduceIte, hiStar_not, not_false_eq_true,
    zero_sub, neg_inj] at he_eq
  have he_nat : S.perLen k₁.1 iStar = S.perLen k₂.1 iStar := Int.ofNat.inj he_eq
  have hk₁_ge1 : 1 ≤ k₁.1 := k₁.2.2
  have hk₂_ge1 : 1 ≤ k₂.1 := k₂.2.2
  have hstrict := S.hs_strictMono iStar (a := ⟨k₁.1, hk₁_ge1⟩) (b := ⟨k₂.1, hk₂_ge1⟩) hn_lt
  exact hstrict.ne he_nat

/-- Core transcendence engine: if `a_1, …, a_r ≥ 2` (`r ≥ 1`) are multiplicatively independent,
`p_n(i)` are `k_i`-automatic (`k_i ≥ 2`) with synchronized stammering data `S`, and the
archimedean remainder satisfies `|(approxDenom a r_n s_n : ℝ)| * |α - α_n| ≤ H(x_n)^{-ε}`
eventually for some `ε > 0`, then `α` is either rational or transcendental. -/
theorem isRational_or_transcendental_of_syncStammer {r : ℕ} (hr : 1 ≤ r)
    {a : Fin r → ℕ} (ha : ∀ i, 2 ≤ a i) (hindep : IsMultiplicativelyIndependent (baseUnits a ha))
    {k : Fin r → ℕ} [∀ i, NeZero (k i)] (hk : ∀ i, 2 ≤ k i)
    {p : Fin r → ℕ → ℤ} (hp : ∀ i, IsAutomatic (k i) (p i)) (f : (Fin r → ℤ) → ℤ)
    (S : SyncStammerData r p) {ε : ℝ} (hε : 0 < ε)
    (hevent_rem : ∀ᶠ n in atTop,
      let c' : (Fin r → ℕ) → ℤ := fun m ↦
        f fun i ↦ periodicApproxSeq (p i) (S.preLen n i) (S.perLen n i) (m i)
      |(approxDenom a (S.preLen n) (S.perLen n) : ℝ)| *
          |multiAutoSeries a (fun m ↦ f fun i ↦ p i (m i)) - multiAutoSeries a c'| ≤
        euclidMulHeight (subspaceVec a (S.preLen n) (S.perLen n) c') ^ (-ε)) :
    let α := multiAutoSeries a fun m ↦ f fun i ↦ p i (m i)
    ¬ Irrational α ∨ Transcendental ℚ α := by
  have _ := hr
  intro α
  by_cases htrans : Transcendental ℚ α
  · exact Or.inr htrans
  · left
    intro hirr
    classical
    have halg : IsAlgebraic ℚ α := by
      rw [Transcendental, not_not] at htrans
      exact htrans
    let F := IntermediateField.adjoin ℚ ({α} : Set ℝ)
    have : Algebra.IsAlgebraic ℚ F :=
      IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
    have : FiniteDimensional ℚ F :=
      IntermediateField.adjoin.finiteDimensional halg.isIntegral
    have : NumberField F := ⟨⟩
    let αF : F := IntermediateField.AdjoinSimple.gen ℚ α
    let absF : AbsoluteValue F ℝ := AbsoluteValue.abs.comp (algebraMap F ℝ).injective
    have habsF_over : absF.LiesOver Rat.infinitePlace.1 := ⟨AbsoluteValue.ext fun q ↦ by
      change |((algebraMap ℚ ℝ q : ℝ))| = (Rat.infinitePlace : InfinitePlace ℚ) q
      rw [Rat.infinitePlace_apply, Rat.cast_abs]
      rfl⟩
    have hex_fin : ∀ v : FinitePlace ℚ, ∃ wv : AbsoluteValue F ℝ, wv.LiesOver v.1 := fun v ↦ by
      have hne :=
        NumberField.nonempty_setOf_liesOver_finitePlace_mk (K := ℚ) (F := F) v.maximalIdeal
      rwa [NumberField.FinitePlace.mk_maximalIdeal] at hne
    choose wFin hwFin_over using hex_fin
    let w : AbsoluteValue ℚ ℝ → AbsoluteValue F ℝ := fun u ↦
      if u = Rat.infinitePlace.1 then absF
      else if h : ∃ v : FinitePlace ℚ, v.1 = u then wFin h.choose
      else absF
    have hwInf : ∀ v : InfinitePlace ℚ, (w v.1).LiesOver v.1 := by
      intro v
      obtain rfl := Subsingleton.elim v Rat.infinitePlace
      simpa [w] using habsF_over
    have hwFin : ∀ v ∈ primePlacesDivProd ha, (w v.1).LiesOver v.1 := by
      intro v _
      have hne_inf : v.1 ≠ Rat.infinitePlace.1 := by
        intro heq
        have h2 : v.1 (2 : ℚ) ≤ 1 :=
          IsNonarchimedean.apply_natCast_le_one (f := v.1) (by simp) v.1.map_one v.add_le (n := 2)
        rw [heq] at h2
        change (Rat.infinitePlace : InfinitePlace ℚ) 2 ≤ 1 at h2
        rw [Rat.infinitePlace_apply] at h2
        norm_num at h2
      have hex : ∃ v' : FinitePlace ℚ, v'.1 = v.1 := ⟨v, rfl⟩
      have hwv : w v.1 = wFin hex.choose := by
        simp [w, hne_inf, hex]
      rw [hwv]
      have hch : hex.choose = v := Subtype.ext hex.choose_spec
      rw [hch]
      exact hwFin_over v
    have hαF : ∀ q : ℚ, w Rat.infinitePlace.1 (αF - algebraMap ℚ F q) = |α - (q : ℝ)| := fun q ↦ by
      have hw_inf : w Rat.infinitePlace.1 = absF := by simp [w]
      rw [hw_inf]
      change |(αF : ℝ) - (algebraMap ℚ F q : ℝ)| = |α - (q : ℝ)|
      dsimp only [αF]
      simp only [IntermediateField.AdjoinSimple.coe_gen]
      rfl
    obtain ⟨M, hM⟩ := array_bounded_of_coord_automatic hk hp f
    let c' : ℕ → (Fin r → ℕ) → ℤ := fun n m ↦
      f fun i ↦ periodicApproxSeq (p i) (S.preLen n i) (S.perLen n i) (m i)
    have hc'_bdd : ∀ n m, |c' n m| ≤ (M : ℤ) := by
      intro n m
      choose m' hm' using fun i ↦
        exists_eq_periodicApproxSeq (p i) (S.preLen n i) (S.perLen n i) (m i)
      have hceq : c' n m = f fun i ↦ p i (m' i) := by simp [c', hm']
      rw [hceq]
      exact hM m'
    let xSeq : ℕ → (Finset (Fin r) ⊕ Unit) → ℚ := fun n ↦
      subspaceVec a (S.preLen n) (S.perLen n) (c' n)
    have hevent_approx : ∀ᶠ n in atTop,
        euclidApproxProd ℚ (primePlacesDivProd ha) w (transcendenceForms αF) (xSeq n) ≤
          euclidMulHeight (xSeq n) ^ (-((2 ^ r + 1 : ℕ) : ℝ) - ε) := by
      filter_upwards [hevent_rem, Filter.eventually_ge_atTop 1] with n hrem hn1
      have hper : ∀ (m : Fin r → ℕ) (i : Fin r), S.preLen n i ≤ m i →
          c' n (Function.update m i (m i + S.perLen n i)) = c' n m := by
        intro m i hm
        dsimp only [c']
        congr 1
        ext j
        by_cases hji : j = i
        · subst hji
          simp only [Function.update_self]
          exact periodicApproxSeq_add_period hm
        · simp [Function.update_of_ne hji]
      have h1 := euclidApproxProd_subspaceVec_le ha (hc'_bdd n) (S.preLen n)
        (fun i ↦ S.hs_pos n i hn1) hper hwInf hwFin hαF
      have hH_pos : 0 < euclidMulHeight (xSeq n) :=
        euclidMulHeight_pos (subspaceVec_ne_zero ha (S.preLen n) (S.perLen n) (c' n))
      calc euclidApproxProd ℚ (primePlacesDivProd ha) w (transcendenceForms αF) (xSeq n)
          ≤ |(approxDenom a (S.preLen n) (S.perLen n) : ℝ)| * |α - multiAutoSeries a (c' n)| *
              euclidMulHeight (xSeq n) ^ (-((2 ^ r + 1 : ℕ) : ℝ)) := h1
        _ ≤ euclidMulHeight (xSeq n) ^ (-ε) *
              euclidMulHeight (xSeq n) ^ (-((2 ^ r + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hrem (Real.rpow_nonneg hH_pos.le _)
        _ = euclidMulHeight (xSeq n) ^ (-((2 ^ r + 1 : ℕ) : ℝ) - ε) := by
            rw [← Real.rpow_add hH_pos]
            congr 1
            ring
    obtain ⟨u, hu_ne, hinf⟩ := exists_infinite_hyperplane_of_eventually_approx ha w hwInf hwFin
      αF hε xSeq (fun n ↦ subspaceVec_ne_zero ha (S.preLen n) (S.perLen n) (c' n)) hevent_approx
    by_cases hu_inr : u (.inr ()) = 0
    · exact false_of_hyperplane_inr_eq_zero ha hindep f S hu_ne hu_inr hinf
    · exact not_irrational_of_hyperplane_inr_ne_zero ha hk hp f S hu_inr hinf hirr

end TranscendenceEngine

/-! ### Main Transcendence Theorems (Theorem A) -/

section MainTheorems

/-- **Theorem A (`r = 1`, Adamczewski–Bugeaud case)**: for every integer base `a₀ ≥ 2`, every
`k₀`-automatic sequence `(p_n)_{n ≥ 0}` of integers (`k₀ ≥ 2`), and every function `f : ℤ → ℤ`,
the real number `α = ∑_{n ≥ 0} f(p_n) / a₀^n` is either rational (`¬ Irrational α`) or
transcendental (`Transcendental ℚ α`). -/
theorem isRational_or_transcendental_one {a₀ k₀ : ℕ} [NeZero k₀] (ha₀ : 2 ≤ a₀) (hk₀ : 2 ≤ k₀)
    {p : ℕ → ℤ} (hp : IsAutomatic k₀ p) (f : ℤ → ℤ) :
    let α := multiAutoSeries (fun _ : Fin 1 ↦ a₀) (fun n ↦ f (p (n 0)))
    ¬ Irrational α ∨ Transcendental ℚ α := by
  let a : Fin 1 → ℕ := fun _ ↦ a₀
  have ha : ∀ i : Fin 1, 2 ≤ a i := fun _ ↦ ha₀
  have hindep : IsMultiplicativelyIndependent (baseUnits a ha) := by
    rw [isMultiplicativelyIndependent_iff]
    intro m hm
    ext i
    fin_cases i
    rw [zpowProd_def] at hm
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.prod_singleton, Units.ext_iff, Units.val_zpow_eq_zpow_val, baseUnits_apply,
      Units.val_one] at hm
    have ha₀_pos : (0 : ℝ) < (a₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    have ha₀_ne1 : (a₀ : ℝ) ≠ 1 := by
      have : (2 : ℝ) ≤ (a₀ : ℝ) := Nat.ofNat_le_cast.mpr ha₀
      linarith
    have hmQ : ((a₀ : ℚ) ^ (m 0)) = 1 := hm
    have hmR : ((a₀ : ℝ) ^ (m 0)) = 1 := by
      have h := congrArg (fun q : ℚ ↦ (q : ℝ)) hmQ
      simpa using h
    have hlog : (m 0 : ℝ) * Real.log (a₀ : ℝ) = 0 := by
      have h := congrArg Real.log hmR
      rwa [Real.log_zpow, Real.log_one] at h
    have hlog_ne : Real.log (a₀ : ℝ) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ha₀_pos ha₀_ne1
    exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hlog).resolve_right hlog_ne)
  let S : SyncStammerData 1 (fun _ : Fin 1 ↦ p) :=
    Classical.choice (exists_synchronized_stammering (r := 1) le_rfl (fun _ ↦ hk₀) (fun _ ↦ hp))
  let C : ℝ := S.ratioBound
  let ε : ℝ := (S.w - 1) / (2 * (C + 1))
  have hC_pos : 0 < C + 1 := by linarith [S.hratio_ge]
  have hC2_pos : 0 < C + 2 := by linarith
  have hε : 0 < ε := div_pos (by linarith [S.hw]) (by positivity)
  let f₁ : (Fin 1 → ℤ) → ℤ := fun x ↦ f (x 0)
  obtain ⟨M, hM⟩ := array_bounded_of_coord_automatic (r := 1) (fun _ ↦ hk₀) (fun _ ↦ hp) f₁
  let c' : ℕ → (Fin 1 → ℕ) → ℤ := fun n m ↦
    f₁ fun i ↦ periodicApproxSeq p (S.preLen n i) (S.perLen n i) (m i)
  have hc'_bdd : ∀ n m, |c' n m| ≤ (M : ℤ) := by
    intro n m
    obtain ⟨m₀, hm₀⟩ := exists_eq_periodicApproxSeq p (S.preLen n 0) (S.perLen n 0) (m 0)
    have hceq : c' n m = f₁ (fun _ : Fin 1 ↦ p m₀) := by
      dsimp only [c', f₁]
      rw [hm₀]
    rw [hceq]
    exact hM (fun _ ↦ m₀)
  have hevent_rem : ∀ᶠ n in atTop,
      |(approxDenom a (S.preLen n) (S.perLen n) : ℝ)| *
          |multiAutoSeries a (fun m ↦ f₁ fun i ↦ p (m i)) - multiAutoSeries a (c' n)| ≤
        euclidMulHeight (subspaceVec a (S.preLen n) (S.perLen n) (c' n)) ^ (-ε) := by
    let K_tail : ℝ := 2 * (M : ℝ) * ((a₀ : ℝ) / ((a₀ : ℝ) - 1))
    let K_ht : ℝ := Real.sqrt ((2 ^ 1 : ℝ) + ((2 ^ 1 : ℝ) * (M : ℝ)) ^ 2)
    have ha₀_real : (2 : ℝ) ≤ (a₀ : ℝ) := Nat.ofNat_le_cast.mpr ha₀
    have hB_pos : (1 : ℝ) < (S.scaleBase : ℝ) :=
      Nat.one_lt_cast.mpr (by have := S.hscaleBase; omega)
    have hs_tendsto : Tendsto (fun n ↦ (S.perLen n 0 : ℝ)) atTop atTop := by
      have hpow : Tendsto (fun n : ℕ ↦ S.lowConst * (S.scaleBase : ℝ) ^ n) atTop atTop :=
        Tendsto.const_mul_atTop S.hlow_pos (tendsto_pow_atTop_atTop_of_one_lt hB_pos)
      exact tendsto_atTop_mono' atTop
        (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ S.hs_low n 0 hn⟩) hpow
    have hlim_zero :
        Tendsto (fun n ↦
          K_tail * (K_ht * ((C + 1) * (S.perLen n 0 : ℝ) + 1)) ^ ε *
            ((a₀ : ℝ)⁻¹) ^ (((S.w - 1) / 2) * (S.perLen n 0 : ℝ))) atTop (nhds 0) := by
      have h_inner :
          Tendsto (fun s : ℝ ↦
            K_tail * (K_ht * ((C + 1) * s + 1)) ^ ε * ((a₀ : ℝ)⁻¹) ^ (((S.w - 1) / 2) * s))
            atTop (nhds 0) := by
        have h_exp :
            ∀ᶠ s : ℝ in atTop,
              K_tail * (K_ht * ((C + 1) * s + 1)) ^ ε * ((a₀ : ℝ)⁻¹) ^ (((S.w - 1) / 2) * s) =
                K_tail * (K_ht * ((C + 1) * s + 1)) ^ ε *
                  Real.exp (-((((S.w - 1) / 2) * Real.log (a₀ : ℝ)) * s)) := by
          filter_upwards [Filter.eventually_gt_atTop 0] with s _
          rw [Real.rpow_def_of_pos (x := (a₀ : ℝ)⁻¹) (by positivity), Real.log_inv]
          congr 2
          ring
        refine Tendsto.congr' (EventuallyEq.symm h_exp) ?_
        have hc_pos : 0 < ((S.w - 1) / 2) * Real.log (a₀ : ℝ) :=
          mul_pos (by linarith [S.hw]) (Real.log_pos (by linarith))
        have h_poly_exp :
            Tendsto (fun s : ℝ ↦ ((C + 1) * s + 1) ^ ε *
              Real.exp (-((((S.w - 1) / 2) * Real.log (a₀ : ℝ)) * s))) atTop (nhds 0) := by
          have h1 := tendsto_rpow_mul_exp_neg_nhds_zero ε
          have h2 : Tendsto (fun s : ℝ ↦ (((S.w - 1) / 2) * Real.log (a₀ : ℝ)) * s) atTop atTop :=
            Tendsto.const_mul_atTop hc_pos tendsto_id
          have h3 := h1.comp h2
          let L_coeff1 : ℝ := (C + 2) / (((S.w - 1) / 2) * Real.log (a₀ : ℝ))
          have hL1_pos : 0 < L_coeff1 := by dsimp only [L_coeff1]; positivity
          have hscale :
              ∀ᶠ s : ℝ in atTop,
                ((C + 1) * s + 1) ^ ε *
                  Real.exp (-((((S.w - 1) / 2) * Real.log (a₀ : ℝ)) * s)) ≤
                L_coeff1 ^ ε *
                  (((((S.w - 1) / 2) * Real.log (a₀ : ℝ)) * s) ^ ε *
                    Real.exp (-((((S.w - 1) / 2) * Real.log (a₀ : ℝ)) * s))) := by
            filter_upwards [Filter.eventually_ge_atTop 1] with s hs1
            have hbase : (C + 1) * s + 1 ≤
                L_coeff1 * ((((S.w - 1) / 2) * Real.log (a₀ : ℝ)) * s) := by
              dsimp only [L_coeff1]
              rw [← mul_assoc, div_mul_cancel₀ _ hc_pos.ne']
              nlinarith
            have hpow_le := Real.rpow_le_rpow (by positivity) hbase hε.le
            rw [Real.mul_rpow hL1_pos.le (by positivity)] at hpow_le
            calc ((C + 1) * s + 1) ^ ε * Real.exp (-((((S.w - 1) / 2) * Real.log (a₀ : ℝ)) * s))
                ≤ (L_coeff1 ^ ε *
                    ((((S.w - 1) / 2) * Real.log (a₀ : ℝ)) * s) ^ ε) *
                  Real.exp (-((((S.w - 1) / 2) * Real.log (a₀ : ℝ)) * s)) :=
                  mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)
              _ = L_coeff1 ^ ε *
                    (((((S.w - 1) / 2) * Real.log (a₀ : ℝ)) * s) ^ ε *
                      Real.exp (-((((S.w - 1) / 2) * Real.log (a₀ : ℝ)) * s))) := by ring
          exact squeeze_zero' (Filter.eventually_atTop.mpr ⟨0, fun s hs ↦ by positivity⟩)
            hscale (by simpa using h3.const_mul (L_coeff1 ^ ε))
        have hrew :
            ∀ᶠ s : ℝ in atTop,
              K_tail * (K_ht * ((C + 1) * s + 1)) ^ ε *
                Real.exp (-((((S.w - 1) / 2) * Real.log (a₀ : ℝ)) * s)) =
              (K_tail * K_ht ^ ε) * (((C + 1) * s + 1) ^ ε *
                Real.exp (-((((S.w - 1) / 2) * Real.log (a₀ : ℝ)) * s))) := by
          filter_upwards [Filter.eventually_ge_atTop 1] with s hs1
          rw [Real.mul_rpow (Real.sqrt_nonneg _) (by positivity)]
          ring
        refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
        have hK_tail1_nn : 0 ≤ K_tail := by
          dsimp only [K_tail]
          exact mul_nonneg (by positivity) (div_nonneg (by linarith) (by linarith))
        simpa using h_poly_exp.const_mul (K_tail * K_ht ^ ε)
      exact h_inner.comp hs_tendsto
    filter_upwards [Filter.eventually_ge_atTop 1,
      (tendsto_order.mp hlim_zero).2 1 zero_lt_one] with n hn1 hlt1
    have hper : ∀ (m : Fin 1 → ℕ) (i : Fin 1), S.preLen n i ≤ m i →
        c' n (Function.update m i (m i + S.perLen n i)) = c' n m := by
      intro m i hm
      dsimp only [c', f₁]
      fin_cases i
      simp only [Fin.zero_eta, Fin.isValue, Function.update_self]
      exact congrArg f (periodicApproxSeq_add_period hm)
    let r₀ : ℕ := S.preLen n 0
    let s₀ : ℕ := S.perLen n 0
    have hs₀_pos : 1 ≤ s₀ := S.hs_pos n 0 hn1
    have hr₀_le : (r₀ : ℝ) ≤ C * (s₀ : ℝ) := S.hratio n 0 hn1
    have hden_le : |(approxDenom a (S.preLen n) (S.perLen n) : ℝ)| ≤ (a₀ : ℝ) ^ (r₀ + s₀) := by
      rw [approxDenom_def]
      dsimp only [a]
      push_cast
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, abs_mul,
        abs_of_nonneg (pow_nonneg (by linarith) _)]
      have hsub_pos : 0 < (a₀ : ℝ) ^ s₀ - 1 := by
        have : (2 : ℝ) ≤ (a₀ : ℝ) ^ s₀ :=
          (by norm_num : (2 : ℝ) ≤ 2 ^ 1).trans
            (le_trans (pow_le_pow_right₀ (by norm_num) hs₀_pos)
              (pow_le_pow_left₀ (by norm_num) ha₀_real _))
        linarith
      rw [abs_of_pos hsub_pos, pow_add]
      exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) _)
    have hK_tail1_nn : 0 ≤ K_tail := by
      dsimp only [K_tail]
      exact mul_nonneg (by positivity) (div_nonneg (by linarith) (by linarith))
    have htail_le :
        |multiAutoSeries a (fun m ↦ f₁ fun i ↦ p (m i)) - multiAutoSeries a (c' n)| ≤
          K_tail * ((a₀ : ℝ)⁻¹) ^ ((r₀ : ℝ) + S.w * (s₀ : ℝ)) := by
      have h1 := abs_multiAutoSeries_sub_le_of_agree ha hM (hc'_bdd n)
        (B := fun i₀ : Fin 1 ↦ S.preLen n i₀ + ⌈S.w * (S.perLen n i₀ : ℝ)⌉₊) fun m hm ↦ by
        dsimp only [c', f₁]
        congr 1
        exact S.hagree n 0 (m 0) hn1 (hm 0)
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h1
      have hexp_ge : (r₀ : ℝ) + S.w * (s₀ : ℝ) ≤
          ((S.preLen n 0 + ⌈S.w * (S.perLen n 0 : ℝ)⌉₊ : ℕ) : ℝ) := by
        dsimp only [r₀, s₀]
        push_cast
        exact add_le_add_right (Nat.le_ceil (S.w * (S.perLen n 0 : ℝ))) _
      have hpow_le : ((a₀ : ℝ)⁻¹) ^ (S.preLen n 0 + ⌈S.w * (S.perLen n 0 : ℝ)⌉₊) ≤
          ((a₀ : ℝ)⁻¹) ^ ((r₀ : ℝ) + S.w * (s₀ : ℝ)) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
          (by rw [inv_le_one₀ (by linarith)]; linarith) hexp_ge
      calc |multiAutoSeries a (fun m ↦ f₁ fun i ↦ p (m i)) - multiAutoSeries a (c' n)|
          ≤ K_tail * ((a₀ : ℝ)⁻¹) ^ (S.preLen n 0 + ⌈S.w * (S.perLen n 0 : ℝ)⌉₊) := by
            simpa [K_tail, a] using h1
        _ ≤ K_tail * ((a₀ : ℝ)⁻¹) ^ ((r₀ : ℝ) + S.w * (s₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_le hK_tail1_nn
    have hrem_prod :
        |(approxDenom a (S.preLen n) (S.perLen n) : ℝ)| *
          |multiAutoSeries a (fun m ↦ f₁ fun i ↦ p (m i)) - multiAutoSeries a (c' n)| ≤
          K_tail * ((a₀ : ℝ)⁻¹) ^ ((S.w - 1) * (s₀ : ℝ)) := by
      calc |(approxDenom a (S.preLen n) (S.perLen n) : ℝ)| *
            |multiAutoSeries a (fun m ↦ f₁ fun i ↦ p (m i)) - multiAutoSeries a (c' n)|
          ≤ (a₀ : ℝ) ^ (r₀ + s₀) * (K_tail * ((a₀ : ℝ)⁻¹) ^ ((r₀ : ℝ) + S.w * (s₀ : ℝ))) :=
            mul_le_mul hden_le htail_le (abs_nonneg _) (pow_nonneg (by linarith) _)
        _ = K_tail * (((a₀ : ℝ) ^ ((r₀ : ℝ) + (s₀ : ℝ))) *
              ((a₀ : ℝ)⁻¹) ^ ((r₀ : ℝ) + S.w * (s₀ : ℝ))) := by
            rw [← Real.rpow_natCast, Nat.cast_add]
            ring
        _ = K_tail * ((a₀ : ℝ)⁻¹) ^ ((S.w - 1) * (s₀ : ℝ)) := by
            congr 1
            rw [Real.inv_rpow (by linarith), Real.inv_rpow (by linarith),
              ← Real.rpow_neg (by linarith), ← Real.rpow_neg (by linarith),
              ← Real.rpow_add (by linarith)]
            congr 1
            ring
    have hH_le :
        euclidMulHeight (subspaceVec a (S.preLen n) (S.perLen n) (c' n)) ≤
          K_ht * ((C + 1) * (s₀ : ℝ) + 1) * (a₀ : ℝ) ^ ((C + 1) * (s₀ : ℝ)) := by
      have h1 := euclidMulHeight_subspaceVec_le ha (hc'_bdd n) (S.preLen n)
        (fun i ↦ S.hs_pos n i hn1) hper
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
        Finset.prod_singleton] at h1
      have hlin : ((S.preLen n 0 + S.perLen n 0 + 1 : ℕ) : ℝ) ≤ (C + 1) * (s₀ : ℝ) + 1 := by
        push_cast
        dsimp only [r₀, s₀] at hr₀_le ⊢
        linarith
      have hpow : (a₀ : ℝ) ^ (S.preLen n 0 + S.perLen n 0) ≤ (a₀ : ℝ) ^ ((C + 1) * (s₀ : ℝ)) := by
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        push_cast
        dsimp only [r₀, s₀] at hr₀_le ⊢
        linarith
      calc euclidMulHeight (subspaceVec a (S.preLen n) (S.perLen n) (c' n))
          ≤ K_ht * ((S.preLen n 0 + S.perLen n 0 + 1 : ℕ) : ℝ) *
              (a₀ : ℝ) ^ (S.preLen n 0 + S.perLen n 0) := by
            simpa [K_ht, a] using h1
        _ ≤ K_ht * ((C + 1) * (s₀ : ℝ) + 1) * (a₀ : ℝ) ^ ((C + 1) * (s₀ : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlin (by positivity)) hpow
              (pow_nonneg (by linarith) _) (by positivity)
    have hH_pos : 0 < euclidMulHeight (subspaceVec a (S.preLen n) (S.perLen n) (c' n)) :=
      euclidMulHeight_pos (subspaceVec_ne_zero ha (S.preLen n) (S.perLen n) (c' n))
    have hH_eps :
        euclidMulHeight (subspaceVec a (S.preLen n) (S.perLen n) (c' n)) ^ ε ≤
          (K_ht * ((C + 1) * (s₀ : ℝ) + 1)) ^ ε * ((a₀ : ℝ) ^ ((C + 1) * (s₀ : ℝ))) ^ ε := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow hH_pos.le hH_le hε.le
    have hprod_le1 :
        |(approxDenom a (S.preLen n) (S.perLen n) : ℝ)| *
          |multiAutoSeries a (fun m ↦ f₁ fun i ↦ p (m i)) - multiAutoSeries a (c' n)| *
          euclidMulHeight (subspaceVec a (S.preLen n) (S.perLen n) (c' n)) ^ ε ≤ 1 := by
      calc |(approxDenom a (S.preLen n) (S.perLen n) : ℝ)| *
            |multiAutoSeries a (fun m ↦ f₁ fun i ↦ p (m i)) - multiAutoSeries a (c' n)| *
            euclidMulHeight (subspaceVec a (S.preLen n) (S.perLen n) (c' n)) ^ ε
          ≤ (K_tail * ((a₀ : ℝ)⁻¹) ^ ((S.w - 1) * (s₀ : ℝ))) *
              ((K_ht * ((C + 1) * (s₀ : ℝ) + 1)) ^ ε * ((a₀ : ℝ) ^ ((C + 1) * (s₀ : ℝ))) ^ ε) :=
            mul_le_mul hrem_prod hH_eps (Real.rpow_nonneg hH_pos.le _)
              (mul_nonneg hK_tail1_nn (Real.rpow_nonneg (by positivity) _))
        _ = K_tail * (K_ht * ((C + 1) * (s₀ : ℝ) + 1)) ^ ε *
              (((a₀ : ℝ)⁻¹) ^ ((S.w - 1) * (s₀ : ℝ)) * ((a₀ : ℝ) ^ ((C + 1) * (s₀ : ℝ))) ^ ε) := by
            ring
        _ = K_tail * (K_ht * ((C + 1) * (s₀ : ℝ) + 1)) ^ ε *
              ((a₀ : ℝ)⁻¹) ^ (((S.w - 1) / 2) * (s₀ : ℝ)) := by
            congr 1
            rw [← Real.rpow_mul (by linarith), Real.inv_rpow (by linarith),
              Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith),
              ← Real.rpow_neg (by linarith), ← Real.rpow_add (by linarith)]
            congr 1
            dsimp only [ε]
            field_simp [hC_pos.ne']
            ring
        _ ≤ 1 := hlt1.le
    rw [Real.rpow_neg hH_pos.le,
      ← one_mul ((euclidMulHeight (subspaceVec a (S.preLen n) (S.perLen n) (c' n)) ^ ε)⁻¹)]
    exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hH_pos _)).mpr hprod_le1
  exact isRational_or_transcendental_of_syncStammer le_rfl ha hindep (fun _ ↦ hk₀)
    (fun _ ↦ hp) f₁ S hε hevent_rem

/-- **Theorem A (repaired multivariable version, `arXiv:2604.12468v4`, Theorem A / Section 4)**:
let `r ≥ 1`, let `a_1, …, a_r ≥ 2` be multiplicatively independent integers (`a_max := sup_i a_i`),
let `p_n(i)` be `k_i`-automatic integer sequences (`k_i ≥ 2`) admitting synchronized stammering
data `S` with common exponent `w = S.w`, preperiod-to-period ratio `C = S.ratioBound`, and scale
constants `c₁ = S.lowConst`, `c₂ = S.highConst` (`c₁ B^n ≤ s_n(i) ≤ c₂ B^n`), and let
`f : (Fin r → ℤ) → ℤ`. If
`w > r * (C + 1) * c₂ * Real.log (Finset.univ.sup a) / (c₁ * Real.log 2)`,
then the multivariable automatic series
`α = ∑_{n_1, …, n_r ≥ 0} f(p_{n_1}(1), …, p_{n_r}(r)) / (a_1^{n_1} ⋯ a_r^{n_r})`
is either rational (`¬ Irrational α`) or transcendental (`Transcendental ℚ α`). -/
theorem isRational_or_transcendental_of_stammerExponent_gt {r : ℕ} (hr : 1 ≤ r)
    {a : Fin r → ℕ} (ha : ∀ i, 2 ≤ a i) (hindep : IsMultiplicativelyIndependent (baseUnits a ha))
    {k : Fin r → ℕ} [∀ i, NeZero (k i)] (hk : ∀ i, 2 ≤ k i)
    {p : Fin r → ℕ → ℤ} (hp : ∀ i, IsAutomatic (k i) (p i)) (f : (Fin r → ℤ) → ℤ)
    (S : SyncStammerData r p)
    (hw_large :
      (r : ℝ) * (S.ratioBound + 1) * S.highConst *
          Real.log ((Finset.univ.sup a : ℕ) : ℝ) / (S.lowConst * Real.log 2) < S.w) :
    let α := multiAutoSeries a fun m ↦ f fun i ↦ p i (m i)
    ¬ Irrational α ∨ Transcendental ℚ α := by
  have hne_r : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  let aMax : ℕ := Finset.univ.sup a
  have haMax_ge2 : 2 ≤ aMax :=
    (ha ⟨0, by omega⟩).trans (Finset.le_sup (f := a) (Finset.mem_univ _))
  have haMax_real : (2 : ℝ) ≤ (aMax : ℝ) := Nat.ofNat_le_cast.mpr haMax_ge2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogA_pos : 0 < Real.log (aMax : ℝ) := Real.log_pos (by linarith)
  have hc₁_pos : 0 < S.lowConst := S.hlow_pos
  have hc₂_pos : 0 < S.highConst := S.hhigh_pos
  have hC1_pos : 0 < S.ratioBound + 1 := by linarith [S.hratio_ge]
  let M_exp : ℝ :=
    (r : ℝ) * (S.ratioBound + 1) * S.highConst * Real.log (aMax : ℝ)
  have hM_exp_pos : 0 < M_exp := by positivity
  let Δ : ℝ := S.w * S.lowConst * Real.log 2 - M_exp
  have hΔ_pos : 0 < Δ := by
    have hmul := (div_lt_iff₀ (mul_pos hc₁_pos hlog2_pos)).mp hw_large
    dsimp only [Δ, M_exp, aMax]
    linarith
  let ε : ℝ := Δ / (2 * (M_exp + 1))
  have hε : 0 < ε := div_pos hΔ_pos (by positivity)
  have hε_M : ε * M_exp ≤ Δ / 2 := by
    dsimp only [ε]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨M, hM⟩ := array_bounded_of_coord_automatic hk hp f
  let c' : ℕ → (Fin r → ℕ) → ℤ := fun n m ↦
    f fun i ↦ periodicApproxSeq (p i) (S.preLen n i) (S.perLen n i) (m i)
  have hc'_bdd : ∀ n m, |c' n m| ≤ (M : ℤ) := by
    intro n m
    choose m' hm' using fun i ↦
      exists_eq_periodicApproxSeq (p i) (S.preLen n i) (S.perLen n i) (m i)
    have hceq : c' n m = f fun i ↦ p i (m' i) := by simp [c', hm']
    rw [hceq]
    exact hM m'
  have hevent_rem : ∀ᶠ n in atTop,
      |(approxDenom a (S.preLen n) (S.perLen n) : ℝ)| *
          |multiAutoSeries a (fun m ↦ f fun i ↦ p i (m i)) - multiAutoSeries a (c' n)| ≤
        euclidMulHeight (subspaceVec a (S.preLen n) (S.perLen n) (c' n)) ^ (-ε) := by
    let K_tail : ℝ := 2 * (M : ℝ) * (∏ i : Fin r, (a i : ℝ) / ((a i : ℝ) - 1)) * (r : ℝ)
    let K_ht : ℝ := Real.sqrt ((2 ^ r : ℝ) + ((2 ^ r : ℝ) * (M : ℝ)) ^ 2)
    have hB_real : (2 : ℝ) ≤ (S.scaleBase : ℝ) := Nat.ofNat_le_cast.mpr S.hscaleBase
    have hBn_tendsto : Tendsto (fun n : ℕ ↦ (S.scaleBase : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by linarith)
    have hlim_zero :
        Tendsto (fun n ↦
          K_tail * (K_ht * ((S.ratioBound + 1) * S.highConst * (S.scaleBase : ℝ) ^ n + 1) ^ r) ^ ε *
            Real.exp (-(Δ / 2) * (S.scaleBase : ℝ) ^ n)) atTop (nhds 0) := by
      have h_inner :
          Tendsto (fun t : ℝ ↦
            K_tail * (K_ht * ((S.ratioBound + 1) * S.highConst * t + 1) ^ r) ^ ε *
              Real.exp (-(Δ / 2) * t)) atTop (nhds 0) := by
        have hΔ2_pos : 0 < Δ / 2 := half_pos hΔ_pos
        have h1 := tendsto_rpow_mul_exp_neg_nhds_zero ((r : ℝ) * ε)
        have h2 : Tendsto (fun t : ℝ ↦ (Δ / 2) * t) atTop atTop :=
          Tendsto.const_mul_atTop hΔ2_pos tendsto_id
        have h3 := h1.comp h2
        let L_coeff : ℝ :=
          ((S.ratioBound + 1) * S.highConst + 1) / (Δ / 2)
        have hL_pos : 0 < L_coeff := by dsimp only [L_coeff]; positivity
        have h_scale :
            ∀ᶠ t : ℝ in atTop,
              (((S.ratioBound + 1) * S.highConst * t + 1) ^ r) ^ ε *
                Real.exp (-(Δ / 2) * t) ≤
              L_coeff ^ ((r : ℝ) * ε) *
                (((Δ / 2) * t) ^ ((r : ℝ) * ε) * Real.exp (-((Δ / 2) * t))) := by
          filter_upwards [Filter.eventually_ge_atTop 1] with t ht1
          have hbase : (S.ratioBound + 1) * S.highConst * t + 1 ≤ L_coeff * ((Δ / 2) * t) := by
            dsimp only [L_coeff]
            rw [← mul_assoc, div_mul_cancel₀ _ hΔ2_pos.ne']
            nlinarith
          have hpow_r : ((S.ratioBound + 1) * S.highConst * t + 1) ^ r ≤
              (L_coeff * ((Δ / 2) * t)) ^ r :=
            pow_le_pow_left₀ (by positivity) hbase r
          have hpow_eps : (((S.ratioBound + 1) * S.highConst * t + 1) ^ r) ^ ε ≤
              ((L_coeff * ((Δ / 2) * t)) ^ r) ^ ε :=
            Real.rpow_le_rpow (by positivity) hpow_r hε.le
          rw [← Real.rpow_natCast (L_coeff * ((Δ / 2) * t)) r,
            ← Real.rpow_mul (mul_nonneg hL_pos.le (by positivity)),
            Real.mul_rpow hL_pos.le (by positivity)] at hpow_eps
          have hexp_eq : -(Δ / 2) * t = -((Δ / 2) * t) := by ring
          rw [hexp_eq]
          calc (((S.ratioBound + 1) * S.highConst * t + 1) ^ r) ^ ε * Real.exp (-((Δ / 2) * t))
              ≤ (L_coeff ^ ((r : ℝ) * ε) * ((Δ / 2) * t) ^ ((r : ℝ) * ε)) *
                  Real.exp (-((Δ / 2) * t)) :=
                mul_le_mul_of_nonneg_right hpow_eps (Real.exp_nonneg _)
            _ = L_coeff ^ ((r : ℝ) * ε) *
                  (((Δ / 2) * t) ^ ((r : ℝ) * ε) * Real.exp (-((Δ / 2) * t))) := by ring
        have h_zero1 :
            Tendsto (fun t : ℝ ↦
              (((S.ratioBound + 1) * S.highConst * t + 1) ^ r) ^ ε *
                Real.exp (-(Δ / 2) * t)) atTop (nhds 0) :=
          squeeze_zero' (Filter.eventually_atTop.mpr ⟨0, fun t _ ↦ by positivity⟩)
            h_scale (by simpa using h3.const_mul (L_coeff ^ ((r : ℝ) * ε)))
        have hrew :
            ∀ᶠ t : ℝ in atTop,
              K_tail * (K_ht * ((S.ratioBound + 1) * S.highConst * t + 1) ^ r) ^ ε *
                Real.exp (-(Δ / 2) * t) =
              (K_tail * K_ht ^ ε) *
                ((((S.ratioBound + 1) * S.highConst * t + 1) ^ r) ^ ε *
                  Real.exp (-(Δ / 2) * t)) := by
          filter_upwards [Filter.eventually_ge_atTop 1] with t ht1
          rw [Real.mul_rpow (Real.sqrt_nonneg _) (by positivity)]
          ring
        refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
        simpa using h_zero1.const_mul (K_tail * K_ht ^ ε)
      exact h_inner.comp hBn_tendsto
    filter_upwards [Filter.eventually_ge_atTop 1,
      (tendsto_order.mp hlim_zero).2 1 zero_lt_one] with n hn1 hlt1
    have hper : ∀ (m : Fin r → ℕ) (i : Fin r), S.preLen n i ≤ m i →
        c' n (Function.update m i (m i + S.perLen n i)) = c' n m := by
      intro m i hm
      dsimp only [c']
      congr 1
      ext j
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self]; exact periodicApproxSeq_add_period hm
      · simp [Function.update_of_ne hji]
    let Bn : ℝ := (S.scaleBase : ℝ) ^ n
    have hBn_pos : 0 < Bn := by positivity
    have h_exp_bound : ∀ i : Fin r,
        ((S.preLen n i + S.perLen n i : ℕ) : ℝ) ≤ (S.ratioBound + 1) * S.highConst * Bn := by
      intro i
      push_cast
      have hr_le := S.hratio n i hn1
      have hs_le := S.hs_high n i hn1
      calc (S.preLen n i : ℝ) + (S.perLen n i : ℝ)
          ≤ S.ratioBound * (S.perLen n i : ℝ) + (S.perLen n i : ℝ) := by linarith
        _ = (S.ratioBound + 1) * (S.perLen n i : ℝ) := by ring
        _ ≤ (S.ratioBound + 1) * (S.highConst * Bn) :=
            mul_le_mul_of_nonneg_left hs_le hC1_pos.le
        _ = (S.ratioBound + 1) * S.highConst * Bn := by ring
    have h_base_prod_le :
        (∏ i : Fin r, (a i : ℝ) ^ (S.preLen n i + S.perLen n i)) ≤
          Real.exp (M_exp * Bn) := by
      calc (∏ i : Fin r, (a i : ℝ) ^ (S.preLen n i + S.perLen n i))
          ≤ ∏ _i : Fin r, (aMax : ℝ) ^ ((S.ratioBound + 1) * S.highConst * Bn) := by
            refine finset_prod_le_prod_nonneg Finset.univ
              (fun i _ ↦ pow_nonneg (Nat.cast_nonneg _) _) fun i _ ↦ ?_
            rw [← Real.rpow_natCast]
            have hai_le : (a i : ℝ) ≤ (aMax : ℝ) :=
              Nat.cast_le.mpr (Finset.le_sup (f := a) (Finset.mem_univ i))
            have hai_ge1 : (1 : ℝ) ≤ (a i : ℝ) := by
              have : (2 : ℝ) ≤ (a i : ℝ) := Nat.ofNat_le_cast.mpr (ha i)
              linarith
            exact (Real.rpow_le_rpow (by linarith) hai_le (Nat.cast_nonneg _)).trans
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (h_exp_bound i))
        _ = ((aMax : ℝ) ^ ((S.ratioBound + 1) * S.highConst * Bn)) ^ r := by simp
        _ = Real.exp (M_exp * Bn) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
              Real.rpow_def_of_pos (by linarith)]
            congr 1
            dsimp only [M_exp]
            ring
    have hden_le : |(approxDenom a (S.preLen n) (S.perLen n) : ℝ)| ≤
        ∏ i : Fin r, (a i : ℝ) ^ (S.preLen n i + S.perLen n i) := by
      rw [approxDenom_def]
      push_cast
      rw [abs_prod]
      refine finset_prod_le_prod_nonneg Finset.univ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
      have hai : (2 : ℝ) ≤ (a i : ℝ) := Nat.ofNat_le_cast.mpr (ha i)
      have hs_pos : 1 ≤ S.perLen n i := S.hs_pos n i hn1
      have hsub_pos : 0 < (a i : ℝ) ^ S.perLen n i - 1 := by
        have : (2 : ℝ) ≤ (a i : ℝ) ^ S.perLen n i :=
          (by norm_num : (2 : ℝ) ≤ 2 ^ 1).trans
            (le_trans (pow_le_pow_right₀ (by norm_num) hs_pos)
              (pow_le_pow_left₀ (by norm_num) hai _))
        linarith
      rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith) _), abs_of_pos hsub_pos, pow_add]
      exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) _)
    have hprod_a_nonneg : 0 ≤ ∏ i : Fin r, (a i : ℝ) / ((a i : ℝ) - 1) :=
      Finset.prod_nonneg fun i _ ↦ by
        have hai : (2 : ℝ) ≤ (a i : ℝ) := Nat.ofNat_le_cast.mpr (ha i)
        exact div_nonneg (by linarith) (by linarith)
    have hK_tail_nn : 0 ≤ K_tail := by
      dsimp only [K_tail]
      exact mul_nonneg (mul_nonneg (by positivity) hprod_a_nonneg) (Nat.cast_nonneg _)
    have htail_le :
        |multiAutoSeries a (fun m ↦ f fun i ↦ p i (m i)) - multiAutoSeries a (c' n)| ≤
          K_tail * Real.exp (-(S.w * S.lowConst * Real.log 2) * Bn) := by
      have h1 := abs_multiAutoSeries_sub_le_of_agree ha hM (hc'_bdd n)
        (B := fun i₀ : Fin r ↦ S.preLen n i₀ + ⌈S.w * (S.perLen n i₀ : ℝ)⌉₊) fun m hm ↦ by
        dsimp only [c']
        congr 1
        ext i
        exact S.hagree n i (m i) hn1 (hm i)
      have hsum_le :
          (∑ i₀ : Fin r, ((a i₀ : ℝ)⁻¹) ^ (S.preLen n i₀ + ⌈S.w * (S.perLen n i₀ : ℝ)⌉₊)) ≤
            (r : ℝ) * Real.exp (-(S.w * S.lowConst * Real.log 2) * Bn) := by
        calc ∑ i₀ : Fin r, ((a i₀ : ℝ)⁻¹) ^ (S.preLen n i₀ + ⌈S.w * (S.perLen n i₀ : ℝ)⌉₊)
            ≤ ∑ _i₀ : Fin r, Real.exp (-(S.w * S.lowConst * Real.log 2) * Bn) := by
              refine Finset.sum_le_sum fun i₀ _ ↦ ?_
              have hai : (2 : ℝ) ≤ (a i₀ : ℝ) := Nat.ofNat_le_cast.mpr (ha i₀)
              have hexp_ge : S.w * S.lowConst * Bn ≤
                  ((S.preLen n i₀ + ⌈S.w * (S.perLen n i₀ : ℝ)⌉₊ : ℕ) : ℝ) := by
                push_cast
                have hs_low := S.hs_low n i₀ hn1
                have hw_pos : 0 < S.w := zero_lt_one.trans S.hw
                nlinarith [Nat.le_ceil (S.w * (S.perLen n i₀ : ℝ))]
              rw [← Real.rpow_natCast, Real.inv_rpow (by linarith),
                ← Real.rpow_neg (by linarith), Real.rpow_def_of_pos (by linarith)]
              refine Real.exp_le_exp.mpr ?_
              have hlog_ge : Real.log 2 ≤ Real.log (a i₀ : ℝ) :=
                Real.log_le_log (by norm_num) hai
              nlinarith
          _ = (r : ℝ) * Real.exp (-(S.w * S.lowConst * Real.log 2) * Bn) := by simp
      calc |multiAutoSeries a (fun m ↦ f fun i ↦ p i (m i)) - multiAutoSeries a (c' n)|
          ≤ 2 * (M : ℝ) * (∏ i : Fin r, (a i : ℝ) / ((a i : ℝ) - 1)) *
              ∑ i₀ : Fin r, ((a i₀ : ℝ)⁻¹) ^ (S.preLen n i₀ + ⌈S.w * (S.perLen n i₀ : ℝ)⌉₊) := h1
        _ ≤ 2 * (M : ℝ) * (∏ i : Fin r, (a i : ℝ) / ((a i : ℝ) - 1)) *
              ((r : ℝ) * Real.exp (-(S.w * S.lowConst * Real.log 2) * Bn)) :=
            mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (by positivity) hprod_a_nonneg)
        _ = K_tail * Real.exp (-(S.w * S.lowConst * Real.log 2) * Bn) := by
            dsimp only [K_tail]
            ring
    have hrem_prod :
        |(approxDenom a (S.preLen n) (S.perLen n) : ℝ)| *
          |multiAutoSeries a (fun m ↦ f fun i ↦ p i (m i)) - multiAutoSeries a (c' n)| ≤
          K_tail * Real.exp (-Δ * Bn) := by
      calc |(approxDenom a (S.preLen n) (S.perLen n) : ℝ)| *
            |multiAutoSeries a (fun m ↦ f fun i ↦ p i (m i)) - multiAutoSeries a (c' n)|
          ≤ Real.exp (M_exp * Bn) * (K_tail * Real.exp (-(S.w * S.lowConst * Real.log 2) * Bn)) :=
            mul_le_mul (hden_le.trans h_base_prod_le) htail_le (abs_nonneg _) (Real.exp_nonneg _)
        _ = K_tail *
              (Real.exp (M_exp * Bn) * Real.exp (-(S.w * S.lowConst * Real.log 2) * Bn)) := by
            ring
        _ = K_tail * Real.exp (-Δ * Bn) := by
            rw [← Real.exp_add]
            congr 2
            dsimp only [Δ]
            ring
    have hH_le :
        euclidMulHeight (subspaceVec a (S.preLen n) (S.perLen n) (c' n)) ≤
          K_ht * ((S.ratioBound + 1) * S.highConst * Bn + 1) ^ r * Real.exp (M_exp * Bn) := by
      have h1 := euclidMulHeight_subspaceVec_le ha (hc'_bdd n) (S.preLen n)
        (fun i ↦ S.hs_pos n i hn1) hper
      have hB_prod : (∏ i : Fin r, ((S.preLen n i + S.perLen n i + 1 : ℕ) : ℝ)) ≤
          ((S.ratioBound + 1) * S.highConst * Bn + 1) ^ r := by
        calc (∏ i : Fin r, ((S.preLen n i + S.perLen n i + 1 : ℕ) : ℝ))
            ≤ ∏ _i : Fin r, ((S.ratioBound + 1) * S.highConst * Bn + 1) := by
              refine finset_prod_le_prod_nonneg Finset.univ
                (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_
              have hexp_i := h_exp_bound i
              push_cast at hexp_i ⊢
              linarith
          _ = ((S.ratioBound + 1) * S.highConst * Bn + 1) ^ r := by simp
      calc euclidMulHeight (subspaceVec a (S.preLen n) (S.perLen n) (c' n))
          ≤ K_ht * (∏ i : Fin r, ((S.preLen n i + S.perLen n i + 1 : ℕ) : ℝ)) *
              (∏ i : Fin r, (a i : ℝ) ^ (S.preLen n i + S.perLen n i)) := h1
        _ ≤ K_ht * ((S.ratioBound + 1) * S.highConst * Bn + 1) ^ r * Real.exp (M_exp * Bn) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hB_prod (by positivity)) h_base_prod_le
              (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    have hH_pos : 0 < euclidMulHeight (subspaceVec a (S.preLen n) (S.perLen n) (c' n)) :=
      euclidMulHeight_pos (subspaceVec_ne_zero ha (S.preLen n) (S.perLen n) (c' n))
    have hH_eps :
        euclidMulHeight (subspaceVec a (S.preLen n) (S.perLen n) (c' n)) ^ ε ≤
          (K_ht * ((S.ratioBound + 1) * S.highConst * Bn + 1) ^ r) ^ ε *
            Real.exp (ε * (M_exp * Bn)) := by
      have hbase_nn : 0 ≤ K_ht * ((S.ratioBound + 1) * S.highConst * Bn + 1) ^ r :=
        mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by positivity) _)
      rw [mul_comm ε (M_exp * Bn), Real.exp_mul (M_exp * Bn) ε,
        ← Real.mul_rpow hbase_nn (Real.exp_nonneg _)]
      exact Real.rpow_le_rpow hH_pos.le hH_le hε.le
    have hprod_le1 :
        |(approxDenom a (S.preLen n) (S.perLen n) : ℝ)| *
          |multiAutoSeries a (fun m ↦ f fun i ↦ p i (m i)) - multiAutoSeries a (c' n)| *
          euclidMulHeight (subspaceVec a (S.preLen n) (S.perLen n) (c' n)) ^ ε ≤ 1 := by
      have hbase_nn : 0 ≤ K_ht * ((S.ratioBound + 1) * S.highConst * Bn + 1) ^ r :=
        mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by positivity) _)
      calc |(approxDenom a (S.preLen n) (S.perLen n) : ℝ)| *
            |multiAutoSeries a (fun m ↦ f fun i ↦ p i (m i)) - multiAutoSeries a (c' n)| *
            euclidMulHeight (subspaceVec a (S.preLen n) (S.perLen n) (c' n)) ^ ε
          ≤ (K_tail * Real.exp (-Δ * Bn)) *
              ((K_ht * ((S.ratioBound + 1) * S.highConst * Bn + 1) ^ r) ^ ε *
                Real.exp (ε * (M_exp * Bn))) :=
            mul_le_mul hrem_prod hH_eps (Real.rpow_nonneg hH_pos.le _)
              (mul_nonneg hK_tail_nn (Real.exp_nonneg _))
        _ = K_tail * (K_ht * ((S.ratioBound + 1) * S.highConst * Bn + 1) ^ r) ^ ε *
              (Real.exp (-Δ * Bn) * Real.exp (ε * (M_exp * Bn))) := by ring
        _ ≤ K_tail * (K_ht * ((S.ratioBound + 1) * S.highConst * Bn + 1) ^ r) ^ ε *
              Real.exp (-(Δ / 2) * Bn) := by
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg hK_tail_nn (Real.rpow_nonneg hbase_nn _))
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            nlinarith
        _ ≤ 1 := hlt1.le
    rw [Real.rpow_neg hH_pos.le,
      ← one_mul ((euclidMulHeight (subspaceVec a (S.preLen n) (S.perLen n) (c' n)) ^ ε)⁻¹)]
    exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hH_pos _)).mpr hprod_le1
  exact isRational_or_transcendental_of_syncStammer hr ha hindep hk hp f S hε hevent_rem

end MainTheorems


end Papers.arxiv_2604_12468
