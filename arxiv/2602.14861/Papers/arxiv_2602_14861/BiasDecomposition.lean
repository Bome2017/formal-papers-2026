module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Helton Saulo, "Bias analysis
   of a linear order-statistic inequality index estimator: Unbiasedness under gamma
   populations", arXiv:2602.14861, https://arxiv.org/abs/2602.14861. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Papers.arxiv_2602_14861.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Bias Decomposition and Laplace-Transform Representation

This module establishes the finite-sample bias decomposition of the linear order-statistic
inequality index estimator `\hat{I}_m` (`arXiv:2602.14861`, Sections 3 and 4):

- `Papers.«arxiv-2602.14861».orderStatistic_eq_sum_powersetCard_sup'`: the Salama–Koch
  maximum–minimums identity expressing `X_{k:m}` as an alternating binomial combination of
  subsample maxima.
- `Papers.«arxiv-2602.14861».linearOrderStatIndex_eq_sum_max`: Proposition 1
  (`\label{ext-gini-index-0}`), expressing the population index `I_m` via the extreme-value
  expectations `\mathbb{E}[X_{r:r}]`.
- `Papers.«arxiv-2602.14861».integral_linearOrderStatEstimator_eq_sum`: Theorem 2
  (`\label{main-theorem}`), decomposing `\mathbb{E}[\hat{I}_m]` into expectations of normalized
  prefix maxima `X_{r:r} / \overline{X}`.
- `Papers.«arxiv-2602.14861».linearOrderStatBias_eq_sum_biasRankFactor`: Corollary 3
  (`\label{def-bias}`), decomposing `\mathrm{Bias}(\hat{I}_m, I_m)` into rank discrepancy factors
  `\Delta_{n,r}`.
- `Papers.«arxiv-2602.14861».laplaceTransform`, `Papers.«arxiv-2602.14861».tiltedMaxCdf`, and
  `Papers.«arxiv-2602.14861».biasRankFactor_eq_integral_laplace`: Proposition 4
  (`\label{prop-main}`), characterizing `\Delta_{n,r}` as a double integral via the Laplace
  transform `\mathscr{L}(z)` and exponentially tilted maximum CDF `F_z(t)`.

## Source correspondence

From `A_Linear_Order-Statistic_Inequality_Index.tex`
(`arXiv:2602.14861`):

- Section 3, Proposition 1 (`\label{ext-gini-index-0}`): `linearOrderStatIndex_eq_sum_max`.
- Section 4, Theorem 2 (`\label{main-theorem}`): `integral_linearOrderStatEstimator_eq_sum`.
- Section 4, Corollary 3 (`\label{def-bias}`, `\label{def-delta}`):
  `linearOrderStatBias_eq_sum_biasRankFactor`.
- Section 4, Proposition 4 (`\label{prop-main}`): `laplaceTransform`, `tiltedMaxCdf`,
  `biasRankFactor_eq_integral_laplace`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2602_14861

private theorem integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a t ha ih =>
    simp only [Finset.sum_cons]
    change Integrable (f a + fun x ↦ ∑ i ∈ t, f i x) μ
    exact (hf a (Finset.mem_cons_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a t ha ih =>
    simp only [Finset.sum_cons]
    rw [integral_add (hf a (Finset.mem_cons_self a t))
      (integrable_finset_sum' t fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private theorem image_orderEmbOfFin {n r : ℕ} (s : Finset (Fin n)) (hs : s.card = r) :
    Finset.univ.image (s.orderEmbOfFin hs).toEmbedding = s := by
  ext i
  simp only [Finset.mem_image, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
  refine ⟨?_, fun hi ↦ Set.mem_range.mp (Finset.range_orderEmbOfFin s hs ▸ hi)⟩
  rintro ⟨j, rfl⟩
  exact s.orderEmbOfFin_mem hs j

private theorem ae_nonneg_pi {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hnonneg : ∀ᵐ x ∂ν, 0 ≤ x) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ ν), ∀ i : Fin n, 0 ≤ x i := by
  rw [ae_all_iff]
  exact fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ ν) i).quasiMeasurePreserving.ae hnonneg

/-! ### Salama–Koch maximum–minimums identity and Proposition 1 -/

private def finsetSupOrZero {α : Type*} (s : Finset α) (x : α → ℝ) : ℝ :=
  if hs : s.Nonempty then s.sup' hs x else 0

private theorem sup'_eq_finsetSupOrZero {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (x : α → ℝ) : s.sup' hs x = finsetSupOrZero s x := by
  unfold finsetSupOrZero
  rw [dite_eq_left hs]

private theorem orderStatistic_eq_apply_of_monotone {m : ℕ} {x : Fin m → ℝ} (hx : Monotone x)
    (k : Fin m) : TauCeti.orderStatistic k x = x k := by
  apply le_antisymm
  · rw [TauCeti.orderStatistic_le_iff]
    have hsub : Finset.Iic k ⊆ Finset.univ.filter (fun i : Fin m ↦ x i ≤ x k) := fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx (Finset.mem_Iic.mp hi)⟩
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    omega
  · by_contra! hlt
    rw [TauCeti.orderStatistic_lt_iff] at hlt
    have hsub : Finset.univ.filter (fun i : Fin m ↦ x i < x k) ⊆ Finset.Iio k := by
      intro i hi
      rw [Finset.mem_Iio]
      by_contra! hle
      exact not_lt_of_ge (hx hle) (Finset.mem_filter.mp hi).2
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    omega

private theorem sum_powersetCard_sup'_eq_of_monotone {m r : ℕ} (hr1 : 1 ≤ r)
    {x : Fin m → ℝ} (hx : Monotone x) :
    ∑ s ∈ ((Finset.univ : Finset (Fin m)).powersetCard r).attach,
      s.1.sup' (Finset.card_pos.mp (by have := (Finset.mem_powersetCard.mp s.2).2; omega)) x =
      ∑ j : Fin m, (Nat.choose j.1 (r - 1) : ℝ) * x j := by
  simp_rw [sup'_eq_finsetSupOrZero]
  rw [Finset.sum_attach (f := fun s : Finset (Fin m) ↦ finsetSupOrZero s x)]
  have hstep1 :
      ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r, finsetSupOrZero s x =
      ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
        ∑ j : Fin m, if ∃ hs : s.Nonempty, s.max' hs = j then x j else 0 := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hcard : s.card = r := (Finset.mem_powersetCard.mp hs).2
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    rw [finsetSupOrZero, dite_eq_left hne, Finset.sum_eq_single (s.max' hne)]
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hne, rfl⟩ hnot]
      exact le_antisymm (Finset.sup'_le hne x fun i hi ↦ hx (Finset.le_max' s i hi))
        (Finset.le_sup' x (Finset.max'_mem s hne))
    · intro j _ hne_j
      exact ite_eq_right_iff.mpr fun ⟨_, hmax⟩ ↦ absurd hmax.symm hne_j
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter]
  have hcard_eq :
      (((Finset.univ : Finset (Fin m)).powersetCard r).filter
        (fun s ↦ ∃ hs : s.Nonempty, s.max' hs = j)).card = Nat.choose j.1 (r - 1) := by
    have hbij :
        (((Finset.univ : Finset (Fin m)).powersetCard r).filter
          (fun s ↦ ∃ hs : s.Nonempty, s.max' hs = j)).card =
        ((Finset.Iio j).powersetCard (r - 1)).card := by
      refine Finset.card_bij (fun s _ ↦ s.erase j) ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
          true_and] at hs
        rcases hs with ⟨hcard, hne, hmax⟩
        have hjmem : j ∈ s := hmax ▸ Finset.max'_mem s hne
        refine Finset.mem_powersetCard.mpr ⟨fun i hi ↦ ?_, ?_⟩
        · rw [Finset.mem_erase] at hi
          rw [Finset.mem_Iio]
          exact lt_of_le_of_ne (hmax ▸ Finset.le_max' s i hi.2) hi.1
        · rw [Finset.card_erase_of_mem hjmem, hcard]
      · intro s₁ hs₁ s₂ hs₂ heq
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
          true_and] at hs₁ hs₂
        have hj₁ : j ∈ s₁ := hs₁.2.choose_spec ▸ Finset.max'_mem s₁ hs₁.2.choose
        have hj₂ : j ∈ s₂ := hs₂.2.choose_spec ▸ Finset.max'_mem s₂ hs₂.2.choose
        rw [← Finset.insert_erase hj₁, ← Finset.insert_erase hj₂, heq]
      · intro t ht
        rw [Finset.mem_powersetCard] at ht
        have hjnot : j ∉ t := fun hmem ↦ (lt_irrefl j) (Finset.mem_Iio.mp (ht.1 hmem))
        refine ⟨insert j t, ?_, Finset.erase_insert hjnot⟩
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨by rw [Finset.card_insert_of_notMem hjnot, ht.2]; omega,
          Finset.insert_nonempty j t, ?_⟩
        apply le_antisymm
        · refine Finset.max'_le _ _ _ fun i hi ↦ ?_
          rcases Finset.mem_insert.mp hi with rfl | hit
          · exact le_rfl
          · exact le_of_lt (Finset.mem_Iio.mp (ht.1 hit))
        · exact Finset.le_max' _ j (Finset.mem_insert_self j t)
    rw [hbij, Finset.card_powersetCard, Fin.card_Iio]
  simp [hcard_eq]

private theorem sum_Icc_alternating_choose {m : ℕ} (k j : Fin m) :
    ∑ r ∈ Finset.Icc (k.1 + 1) m,
      (-1 : ℝ) ^ (r - (k.1 + 1)) * (Nat.choose (r - 1) k.1 : ℝ) *
        (Nat.choose j.1 (r - 1) : ℝ) = if j = k then 1 else 0 := by
  by_cases hkj : k.1 ≤ j.1
  · have hsplit : Finset.Icc (k.1 + 1) m =
        Finset.Icc (k.1 + 1) (j.1 + 1) ∪ Finset.Ioc (j.1 + 1) m := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc (k.1 + 1) (j.1 + 1)) (Finset.Ioc (j.1 + 1) m) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2
      rw [Finset.mem_Icc] at hr1; rw [Finset.mem_Ioc] at hr2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ r ∈ Finset.Ioc (j.1 + 1) m,
        (-1 : ℝ) ^ (r - (k.1 + 1)) * (Nat.choose (r - 1) k.1 : ℝ) *
          (Nat.choose j.1 (r - 1) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_Ioc] at hr
      simp [Nat.choose_eq_zero_of_lt (by omega : j.1 < r - 1)]
    rw [hzero, add_zero]
    set d := j.1 - k.1
    have hjd : j.1 = k.1 + d := by omega
    have hreindex :
        ∑ r ∈ Finset.Icc (k.1 + 1) (j.1 + 1),
          (-1 : ℝ) ^ (r - (k.1 + 1)) * (Nat.choose (r - 1) k.1 : ℝ) *
            (Nat.choose j.1 (r - 1) : ℝ) =
        ∑ u ∈ Finset.range (d + 1),
          (-1 : ℝ) ^ u * (Nat.choose (k.1 + u) k.1 : ℝ) *
            (Nat.choose (k.1 + d) (k.1 + u) : ℝ) := by
      refine Finset.sum_bij (fun r _ ↦ r - (k.1 + 1)) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
      · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_Icc] at hr₁ hr₂; omega
      · intro u hu; rw [Finset.mem_range] at hu
        exact ⟨k.1 + 1 + u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr; rw [Finset.mem_Icc] at hr
        have hr1 : r - 1 = k.1 + (r - (k.1 + 1)) := by omega
        rw [hr1, hjd]
    rw [hreindex]
    have hprod :
        ∑ u ∈ Finset.range (d + 1),
          (-1 : ℝ) ^ u * (Nat.choose (k.1 + u) k.1 : ℝ) *
            (Nat.choose (k.1 + d) (k.1 + u) : ℝ) =
        (Nat.choose (k.1 + d) k.1 : ℝ) *
          ∑ u ∈ Finset.range (d + 1), (-1 : ℝ) ^ u * (Nat.choose d u : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mem_range] at hu
      have hcm := Nat.choose_mul (n := k.1 + d) (by omega : k.1 ≤ k.1 + u)
      have hsub1 : k.1 + d - k.1 = d := by omega
      have hsub2 : k.1 + u - k.1 = u := by omega
      rw [hsub1, hsub2, mul_comm] at hcm
      have hcm' : (Nat.choose (k.1 + u) k.1 : ℝ) * (Nat.choose (k.1 + d) (k.1 + u) : ℝ) =
          (Nat.choose (k.1 + d) k.1 : ℝ) * (Nat.choose d u : ℝ) := by exact_mod_cast hcm
      calc
        (-1 : ℝ) ^ u * (Nat.choose (k.1 + u) k.1 : ℝ) *
            (Nat.choose (k.1 + d) (k.1 + u) : ℝ)
          = (-1 : ℝ) ^ u * ((Nat.choose (k.1 + u) k.1 : ℝ) *
              (Nat.choose (k.1 + d) (k.1 + u) : ℝ)) := by ring
        _ = (Nat.choose (k.1 + d) k.1 : ℝ) * ((-1 : ℝ) ^ u * (Nat.choose d u : ℝ)) := by
            rw [hcm']; ring
    rw [hprod]
    have halt : (∑ u ∈ Finset.range (d + 1), (-1 : ℝ) ^ u * (Nat.choose d u : ℝ)) =
        if d = 0 then 1 else 0 := by
      have hcast := congrArg (Int.cast (R := ℝ)) (Int.alternating_sum_range_choose (n := d))
      push_cast at hcast
      split_ifs at hcast ⊢ <;> simpa using hcast
    rw [halt]
    by_cases hjk_eq : j = k
    · subst hjk_eq; simp [show d = 0 by omega]
    · have hd_ne : d ≠ 0 := fun hd0 ↦ hjk_eq (Fin.ext (by omega))
      simp [hjk_eq, hd_ne]
  · have hne_jk : j ≠ k := fun h ↦ hkj (by simp [h])
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_jk)]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    simp [Nat.choose_eq_zero_of_lt (by omega : j.1 < r - 1)]

/-- **Salama–Koch (2020), Proposition 10**: every order statistic `X_{k:m}` (`0`-indexed) of an
`m`-tuple `x : Fin m → ℝ` (`1 ≤ m`) equals the alternating binomial sum of maxima over all
`r`-element subsamples for `k + 1 ≤ r ≤ m`. -/
theorem orderStatistic_eq_sum_powersetCard_sup' {m : ℕ} (hm : 1 ≤ m) (k : Fin m)
    (x : Fin m → ℝ) :
    TauCeti.orderStatistic k x =
      ∑ r ∈ (Finset.Icc (k.1 + 1) m).attach,
        (-1 : ℝ) ^ (r.1 - (k.1 + 1)) * (Nat.choose (r.1 - 1) k.1 : ℝ) *
          ∑ s ∈ ((Finset.univ : Finset (Fin m)).powersetCard r.1).attach,
            s.1.sup' (Finset.card_pos.mp (by
              have := (Finset.mem_powersetCard.mp s.2).2
              have := (Finset.mem_Icc.mp r.2).1; omega)) x := by
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  have hmono_case : ∀ {y : Fin m → ℝ}, Monotone y →
      TauCeti.orderStatistic k y =
        ∑ r ∈ (Finset.Icc (k.1 + 1) m).attach,
          (-1 : ℝ) ^ (r.1 - (k.1 + 1)) * (Nat.choose (r.1 - 1) k.1 : ℝ) *
            ∑ s ∈ ((Finset.univ : Finset (Fin m)).powersetCard r.1).attach,
              s.1.sup' (Finset.card_pos.mp (by
                have := (Finset.mem_powersetCard.mp s.2).2
                have := (Finset.mem_Icc.mp r.2).1; omega)) y := by
    intro y hy
    rw [orderStatistic_eq_apply_of_monotone hy k]
    have h1 :
        ∑ r ∈ (Finset.Icc (k.1 + 1) m).attach,
          (-1 : ℝ) ^ (r.1 - (k.1 + 1)) * (Nat.choose (r.1 - 1) k.1 : ℝ) *
            ∑ s ∈ ((Finset.univ : Finset (Fin m)).powersetCard r.1).attach,
              s.1.sup' (Finset.card_pos.mp (by
                have := (Finset.mem_powersetCard.mp s.2).2
                have := (Finset.mem_Icc.mp r.2).1; omega)) y =
        ∑ r ∈ (Finset.Icc (k.1 + 1) m).attach,
          (-1 : ℝ) ^ (r.1 - (k.1 + 1)) * (Nat.choose (r.1 - 1) k.1 : ℝ) *
            ∑ j : Fin m, (Nat.choose j.1 (r.1 - 1) : ℝ) * y j := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr := Finset.mem_Icc.mp r.2
      rw [sum_powersetCard_sup'_eq_of_monotone (by omega) hy]
    rw [h1]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h2 :
        ∑ j : Fin m,
          ∑ r ∈ (Finset.Icc (k.1 + 1) m).attach,
            (-1 : ℝ) ^ (r.1 - (k.1 + 1)) * (Nat.choose (r.1 - 1) k.1 : ℝ) *
              ((Nat.choose j.1 (r.1 - 1) : ℝ) * y j) =
        ∑ j : Fin m, (if j = k then (1 : ℝ) else 0) * y j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul,
        Finset.sum_attach (f := fun r : ℕ ↦
          (-1 : ℝ) ^ (r - (k.1 + 1)) * (Nat.choose (r - 1) k.1 : ℝ) *
            (Nat.choose j.1 (r - 1) : ℝ)),
        sum_Icc_alternating_choose k j]
    rw [h2]
    simp
  let σ : Equiv.Perm (Fin m) := Tuple.sort x
  rw [← TauCeti.orderStatistic_comp_perm k x σ, hmono_case (Tuple.monotone_sort x)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hr := Finset.mem_Icc.mp r.2
  congr 1
  simp_rw [sup'_eq_finsetSupOrZero]
  rw [Finset.sum_attach (f := fun s : Finset (Fin m) ↦ finsetSupOrZero s (x ∘ σ)),
    Finset.sum_attach (f := fun s : Finset (Fin m) ↦ finsetSupOrZero s x)]
  refine Finset.sum_bij (fun s _ ↦ s.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_powersetCard] at hs ⊢
    exact ⟨Finset.subset_univ _, by simp [hs.2]⟩
  · intro s₁ _ s₂ _ heq
    exact Finset.map_injective σ.toEmbedding heq
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    exact ⟨t.map σ.symm.toEmbedding,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [ht.2]⟩, by ext i; simp⟩
  · intro s hs
    have hcard : s.card = r.1 := (Finset.mem_powersetCard.mp hs).2
    have hne1 : s.Nonempty := Finset.card_pos.mp (by omega)
    have hne2 : (s.map σ.toEmbedding).Nonempty := hne1.map
    rw [finsetSupOrZero, finsetSupOrZero, dite_eq_left hne1, dite_eq_left hne2, Finset.sup'_map]
    rfl

private theorem integrable_sup'_pi {m : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint : Integrable id ν) (s : Finset (Fin m)) (hs : s.Nonempty) :
    Integrable (fun x : Fin m → ℝ ↦ s.sup' hs x) (Measure.pi fun _ : Fin m ↦ ν) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using ((measurePreserving_eval (fun _ : Fin m ↦ ν) i).integrable_comp
      hint.aestronglyMeasurable).mpr hint
  | cons i t hit hne ih =>
    have hi : Integrable (fun x : Fin m → ℝ ↦ x i) (Measure.pi fun _ : Fin m ↦ ν) :=
      ((measurePreserving_eval (fun _ : Fin m ↦ ν) i).integrable_comp
        hint.aestronglyMeasurable).mpr hint
    have heq : (fun x : Fin m → ℝ ↦ (Finset.cons i t hit).sup' (Finset.cons_nonempty hit) x) =
        fun x ↦ max (x i) (t.sup' hne x) := by
      ext x; exact Finset.sup'_cons hne x
    rw [heq]
    exact hi.sup ih

private theorem integral_sup'_pi_eq_orderStatLaw {m r : ℕ} (hr : 1 ≤ r)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (s : Finset (Fin m)) (hs : s.card = r) :
    (∫ x : Fin m → ℝ,
      s.sup' (Finset.card_pos.mp (by omega)) x ∂(Measure.pi fun _ : Fin m ↦ ν)) =
      ∫ x, x ∂orderStatLaw (⟨r - 1, by omega⟩ : Fin r) ν := by
  rw [integral_orderStatLaw]
  let emb : Fin r ↪ Fin m := (s.orderEmbOfFin hs).toEmbedding
  have hproj := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin m ↦ ν) emb
  conv_rhs => rw [← hproj.map_eq]
  rw [integral_map hproj.aemeasurable
    (TauCeti.measurable_orderStatistic _).aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  cases r with
  | zero => omega
  | succ r' =>
    simp only [Nat.add_sub_cancel]
    have hlast : (⟨r', Nat.lt_succ_self r'⟩ : Fin (r' + 1)) = Fin.last r' := rfl
    rw [hlast, TauCeti.orderStatistic_last]
    have himg : Finset.univ.image emb = s := image_orderEmbOfFin s hs
    have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
    simp only [← himg]
    exact Finset.sup'_image (himg ▸ hs_ne) x

/-- **Proposition 1** (`\label{ext-gini-index-0}`): for `m ≥ 2` and an integrable probability
measure `ν`, the population linear order-statistic inequality index `I_m(ν)` decomposes in terms
of the extreme-value expectations `\mathbb{E}[X_{r:r}]` for `r = k, \ldots, m`. -/
theorem linearOrderStatIndex_eq_sum_max {m : ℕ} (hm : 2 ≤ m) (a : Fin m → ℝ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hint : Integrable id ν) :
    linearOrderStatIndex a ν =
      (1 / (m : ℝ)) * ∑ k : Fin m, a k *
        ∑ r ∈ (Finset.Icc (k.1 + 1) m).attach,
          (Nat.choose m r.1 : ℝ) * (-1 : ℝ) ^ (r.1 - (k.1 + 1)) * (Nat.choose (r.1 - 1) k.1 : ℝ) *
            ((∫ x, x ∂orderStatLaw (⟨r.1 - 1, by
              have := (Finset.mem_Icc.mp r.2).1; omega⟩ : Fin r.1) ν) / ∫ x, x ∂ν) := by
  rw [linearOrderStatIndex_apply]
  have hterm : ∀ k : Fin m,
      (∫ x, x ∂orderStatLaw k ν) =
        ∑ r ∈ (Finset.Icc (k.1 + 1) m).attach,
          (Nat.choose m r.1 : ℝ) * (-1 : ℝ) ^ (r.1 - (k.1 + 1)) * (Nat.choose (r.1 - 1) k.1 : ℝ) *
            ∫ x, x ∂orderStatLaw (⟨r.1 - 1, by
              have := (Finset.mem_Icc.mp r.2).1; omega⟩ : Fin r.1) ν := by
    intro k
    have hk := k.2
    rw [integral_orderStatLaw]
    simp_rw [orderStatistic_eq_sum_powersetCard_sup' (by omega : 1 ≤ m) k]
    rw [integral_finset_sum']
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr := Finset.mem_Icc.mp r.2
      rw [integral_const_mul, integral_finset_sum']
      · rw [Finset.sum_congr rfl fun s _ ↦
          integral_sup'_pi_eq_orderStatLaw (by omega : 1 ≤ r.1) s.1
            (Finset.mem_powersetCard.mp s.2).2,
          Finset.sum_const (∫ x, x ∂orderStatLaw (⟨r.1 - 1, by
            have := (Finset.mem_Icc.mp r.2).1; omega⟩ : Fin r.1) ν),
          Finset.card_attach, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      · intro s _
        have hcard : s.1.card = r.1 := (Finset.mem_powersetCard.mp s.2).2
        exact integrable_sup'_pi hint s.1 (Finset.card_pos.mp (by omega))
    · intro r _
      have hr := Finset.mem_Icc.mp r.2
      refine Integrable.const_mul (integrable_finset_sum' _ fun s _ ↦ ?_) _
      have hcard : s.1.card = r.1 := (Finset.mem_powersetCard.mp s.2).2
      exact integrable_sup'_pi hint s.1 (Finset.card_pos.mp (by omega))
  simp_rw [hterm]
  have hdiv : ∀ k : Fin m,
      (∑ r ∈ (Finset.Icc (k.1 + 1) m).attach,
        (Nat.choose m r.1 : ℝ) * (-1 : ℝ) ^ (r.1 - (k.1 + 1)) * (Nat.choose (r.1 - 1) k.1 : ℝ) *
          ∫ x, x ∂orderStatLaw (⟨r.1 - 1, by
            have := (Finset.mem_Icc.mp r.2).1; omega⟩ : Fin r.1) ν) / ∫ x, x ∂ν =
      ∑ r ∈ (Finset.Icc (k.1 + 1) m).attach,
        (Nat.choose m r.1 : ℝ) * (-1 : ℝ) ^ (r.1 - (k.1 + 1)) * (Nat.choose (r.1 - 1) k.1 : ℝ) *
          ((∫ x, x ∂orderStatLaw (⟨r.1 - 1, by
            have := (Finset.mem_Icc.mp r.2).1; omega⟩ : Fin r.1) ν) / ∫ x, x ∂ν) := by
    intro k
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  calc
    (1 / ((m : ℝ) * ∫ x, x ∂ν)) *
        ∑ k : Fin m, a k *
          ∑ r ∈ (Finset.Icc (k.1 + 1) m).attach,
            (Nat.choose m r.1 : ℝ) * (-1 : ℝ) ^ (r.1 - (k.1 + 1)) * (Nat.choose (r.1 - 1) k.1 : ℝ) *
              ∫ x, x ∂orderStatLaw (⟨r.1 - 1, by
                have := (Finset.mem_Icc.mp r.2).1; omega⟩ : Fin r.1) ν
      = (1 / (m : ℝ)) *
          ((∑ k : Fin m, a k *
            ∑ r ∈ (Finset.Icc (k.1 + 1) m).attach,
              (Nat.choose m r.1 : ℝ) * (-1 : ℝ) ^ (r.1 - (k.1 + 1)) *
                (Nat.choose (r.1 - 1) k.1 : ℝ) *
                ∫ x, x ∂orderStatLaw (⟨r.1 - 1, by
                  have := (Finset.mem_Icc.mp r.2).1; omega⟩ : Fin r.1) ν) /
            ∫ x, x ∂ν) := by
        rw [div_eq_inv_mul, mul_inv, mul_assoc, div_eq_mul_inv]; ring
    _ = (1 / (m : ℝ)) * ∑ k : Fin m, a k *
          ∑ r ∈ (Finset.Icc (k.1 + 1) m).attach,
            (Nat.choose m r.1 : ℝ) * (-1 : ℝ) ^ (r.1 - (k.1 + 1)) * (Nat.choose (r.1 - 1) k.1 : ℝ) *
              ((∫ x, x ∂orderStatLaw (⟨r.1 - 1, by
                have := (Finset.mem_Icc.mp r.2).1; omega⟩ : Fin r.1) ν) /
                ∫ x, x ∂ν) := by
        congr 1
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_div_assoc, hdiv k]

/-! ### Theorem 2 and Corollary 3 -/

private theorem sum_powersetCard_sup'_subset {n m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m)
    (x : Fin n → ℝ) :
    ∑ s ∈ ((Finset.univ : Finset (Fin n)).powersetCard m).attach,
      ∑ t ∈ (s.1.powersetCard r).attach,
        t.1.sup' (Finset.card_pos.mp (by have := (Finset.mem_powersetCard.mp t.2).2; omega)) x =
      ∑ t ∈ ((Finset.univ : Finset (Fin n)).powersetCard r).attach,
        (Nat.choose (n - r) (m - r) : ℝ) *
          t.1.sup'
            (Finset.card_pos.mp (by have := (Finset.mem_powersetCard.mp t.2).2; omega)) x := by
  simp_rw [sup'_eq_finsetSupOrZero]
  have h1 :
      ∑ s ∈ ((Finset.univ : Finset (Fin n)).powersetCard m).attach,
        ∑ t ∈ (s.1.powersetCard r).attach, finsetSupOrZero t.1 x =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          if t ⊆ s then finsetSupOrZero t x else 0 := by
    rw [Finset.sum_attach (f := fun s : Finset (Fin n) ↦
      ∑ t ∈ (s.powersetCard r).attach, finsetSupOrZero t.1 x)]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.sum_attach (f := fun t : Finset (Fin n) ↦ finsetSupOrZero t x), ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext t
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]
    tauto
  rw [h1, Finset.sum_comm,
    Finset.sum_attach (f := fun t : Finset (Fin n) ↦
      (Nat.choose (n - r) (m - r) : ℝ) * finsetSupOrZero t x)]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htcard : t.card = r := (Finset.mem_powersetCard.mp ht).2
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  norm_cast
  have hbij :
      (((Finset.univ : Finset (Fin n)).powersetCard m).filter (fun s ↦ t ⊆ s)).card =
      ((Finset.univ \ t).powersetCard (m - r)).card := by
    refine Finset.card_bij (fun s _ ↦ s \ t) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs ⊢
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ s) (le_rfl), ?_⟩
      rw [Finset.card_sdiff_of_subset hs.2, hs.1, htcard]
    · intro s₁ hs₁ s₂ hs₂ heq
      simp only [Finset.mem_filter] at hs₁ hs₂
      rw [← Finset.union_sdiff_of_subset hs₁.2, ← Finset.union_sdiff_of_subset hs₂.2, heq]
    · intro w hw
      rw [Finset.mem_powersetCard] at hw
      have hdisj : Disjoint t w := Finset.disjoint_left.mpr fun i hit hiw ↦
        (Finset.mem_sdiff.mp (hw.1 hiw)).2 hit
      refine ⟨t ∪ w, ?_, Finset.union_sdiff_cancel_left hdisj⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨?_, Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint hdisj, htcard, hw.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ t),
    Finset.card_univ, Fintype.card_fin, htcard]

private theorem exists_perm_map_eq {n : ℕ} (s t : Finset (Fin n)) (hst : s.card = t.card) :
    ∃ σ : Equiv.Perm (Fin n), s.map σ.toEmbedding = t := by
  let S : Set (Fin n) := (s : Set (Fin n))
  let T : Set (Fin n) := (t : Set (Fin n))
  have he1 : S ≃ T := Fintype.equivOfCardEq (by simp [S, T, hst])
  have hcomp_card : (Finset.univ \ s).card = (Finset.univ \ t).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s),
      Finset.card_sdiff_of_subset (Finset.subset_univ t), hst]
  have he2 : (Sᶜ : Set (Fin n)) ≃ (Tᶜ : Set (Fin n)) := by
    have hs' : Fintype.card (Sᶜ : Set (Fin n)) = (Finset.univ \ s).card := by
      simp [S, Finset.sdiff_eq_filter]
    have ht' : Fintype.card (Tᶜ : Set (Fin n)) = (Finset.univ \ t).card := by
      simp [T, Finset.sdiff_eq_filter]
    exact Fintype.equivOfCardEq (hs'.trans (hcomp_card.trans ht'.symm))
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.Set.sumCompl S).symm.trans ((Equiv.sumCongr he1 he2).trans (Equiv.Set.sumCompl T))
  refine ⟨σ, ?_⟩
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : y ∈ S := hy
    have hmap : σ y = (he1 ⟨y, hy'⟩ : Fin n) := by
      simp [σ, Equiv.Set.sumCompl_symm_apply_of_mem hy', Sum.map_inl,
        Equiv.Set.sumCompl_apply_inl]
    rw [hmap]; exact (he1 ⟨y, hy'⟩).2
  · intro hx
    have hx' : x ∈ T := hx
    let y : S := he1.symm ⟨x, hx'⟩
    refine ⟨y.1, y.2, ?_⟩
    have hmap : σ y.1 = (he1 y : Fin n) := by
      simp [σ, Equiv.Set.sumCompl_symm_apply_of_mem y.2, Sum.map_inl,
        Equiv.Set.sumCompl_apply_inl]
    rw [hmap]; simp [y]

private theorem integral_sup'_div_sampleMean_eq_prefixMax {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (t : Finset (Fin n)) (ht : t.card = r) :
    (∫ x : Fin n → ℝ,
      t.sup' (Finset.card_pos.mp (by omega)) x / sampleMean x ∂(Measure.pi fun _ : Fin n ↦ ν)) =
      ∫ x : Fin n → ℝ, prefixMax r x / sampleMean x ∂(Measure.pi fun _ : Fin n ↦ ν) := by
  let emb : Fin r ↪ Fin n :=
    ⟨fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hrn⟩, fun _ _ hij ↦ Fin.ext (Fin.mk.inj hij)⟩
  let t₀ : Finset (Fin n) := Finset.univ.image emb
  have ht₀ : t₀.card = r := by
    rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]
  obtain ⟨σ, hσ⟩ := exists_perm_map_eq t₀ t (ht₀.trans ht.symm)
  let Φ : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ
  have hmp : MeasurePreserving Φ (Measure.pi fun _ : Fin n ↦ ν) (Measure.pi fun _ : Fin n ↦ ν) :=
    measurePreserving_piCongrLeft (fun _ : Fin n ↦ ν) σ
  have htpos : t.Nonempty := Finset.card_pos.mp (by omega)
  have hsup_meas : Measurable (fun x : Fin n → ℝ ↦ t.sup' htpos x) := by
    have hsup_eq : (fun x : Fin n → ℝ ↦ t.sup' htpos x) = t.sup' htpos (fun i x ↦ x i) := by
      ext x; simp
    rw [hsup_eq]; exact Finset.measurable_sup' htpos fun i _ ↦ measurable_pi_apply i
  have hmeas : Measurable (fun x : Fin n → ℝ ↦ t.sup' htpos x / sampleMean x) :=
    hsup_meas.div measurable_sampleMean
  conv_lhs => rw [← hmp.map_eq]
  rw [integral_map (φ := Φ) hmp.aemeasurable hmeas.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  have hΦ : ∀ i : Fin n, Φ y (σ i) = y i := fun i ↦ by
    simp [Φ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hmean : sampleMean (Φ y) = sampleMean y := by
    simp only [sampleMean_apply]
    congr 1
    calc
      ∑ i : Fin n, Φ y i = ∑ i : Fin n, Φ y (σ i) := (Equiv.sum_comp σ (fun i ↦ Φ y i)).symm
      _ = ∑ i : Fin n, y i := Finset.sum_congr rfl fun i _ ↦ hΦ i
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le hr1 hrn
  have hsup : t.sup' htpos (Φ y) = prefixMax r y := by
    rw [prefixMax_eq_sup' (by omega) hrn]
    have h1 : t.sup' htpos (Φ y) =
        (t₀.map σ.toEmbedding).sup' (by rw [hσ]; exact htpos) (Φ y) := by congr 1; exact hσ.symm
    rw [h1, Finset.sup'_map]
    have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
    have hsup₀ := Finset.sup'_image (Finset.univ_nonempty.image emb) (fun i ↦ Φ y (σ i))
    change (Finset.univ.image emb).sup' _ (fun i ↦ Φ y (σ i)) =
      (Finset.univ : Finset (Fin r)).sup' Finset.univ_nonempty (fun i ↦ y (emb i))
    rw [hsup₀]
    congr 1
    ext i
    exact hΦ (emb i)
  rw [hmean, hsup]

private theorem integrable_sup'_div_sampleMean_pi {n : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hnonneg : ∀ᵐ x ∂ν, 0 ≤ x)
    (t : Finset (Fin n)) (ht : t.Nonempty) :
    Integrable (fun x : Fin n → ℝ ↦ t.sup' ht x / sampleMean x)
      (Measure.pi fun _ : Fin n ↦ ν) := by
  have hae_nn := ae_nonneg_pi (n := n) hnonneg
  have hsup_meas : Measurable (fun x : Fin n → ℝ ↦ t.sup' ht x) := by
    have hsup_eq : (fun x : Fin n → ℝ ↦ t.sup' ht x) = t.sup' ht (fun i x ↦ x i) := by
      ext x; simp
    rw [hsup_eq]; exact Finset.measurable_sup' ht fun i _ ↦ measurable_pi_apply i
  have hmeas : Measurable (fun x : Fin n → ℝ ↦ t.sup' ht x / sampleMean x) :=
    hsup_meas.div measurable_sampleMean
  refine Integrable.mono' (integrable_const (n : ℝ)) hmeas.aestronglyMeasurable ?_
  filter_upwards [hae_nn] with x hx
  have hsup_nn : 0 ≤ t.sup' ht x := by
    obtain ⟨i₀, hi₀⟩ := ht; exact Finset.le_sup'_of_le _ hi₀ (hx i₀)
  have hmean_nn : 0 ≤ sampleMean x := by
    rw [sampleMean_apply]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ hx i)
  rw [Real.norm_of_nonneg (div_nonneg hsup_nn hmean_nn), sampleMean_apply]
  have hsum_nn : 0 ≤ ∑ i : Fin n, x i := Finset.sum_nonneg fun i _ ↦ hx i
  rcases eq_or_lt_of_le hsum_nn with h0 | hpos
  · simp [← h0]
  · have hn0 : 0 < n := by obtain ⟨i₀, _⟩ := ht; exact Fin.pos i₀
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hmean : 0 < (n : ℝ)⁻¹ * ∑ i : Fin n, x i := mul_pos (inv_pos.mpr hn) hpos
    rw [div_le_iff₀ hmean]
    calc
      t.sup' ht x ≤ ∑ i : Fin n, x i :=
        Finset.sup'_le ht x fun i _ ↦ Finset.single_le_sum (fun j _ ↦ hx j) (Finset.mem_univ i)
      _ = (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, x i) := by
        rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]

/-- **Theorem 2** (`\label{main-theorem}`): for an i.i.d. sample `X_1, \ldots, X_n`
(`n \ge m \ge 2`) from a non-negative law `ν` with finite positive mean, the expectation of
`\hat{I}_m` decomposes into expectations of `X_{r:r} / \overline{X}`. -/
theorem integral_linearOrderStatEstimator_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (a : Fin m → ℝ) {X : Fin n → Ω → ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hnonneg : ∀ᵐ x ∂ν, 0 ≤ x)
    (hmean_pos : 0 < ∫ x, x ∂ν) (hint : Integrable id ν)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) ν P) :
    ∫ ω, linearOrderStatEstimator a (fun i ↦ X i ω) ∂P =
      (1 / (m : ℝ)) * ∑ k : Fin m, a k *
        ∑ r ∈ Finset.Icc (k.1 + 1) m,
          (Nat.choose m r : ℝ) * (-1 : ℝ) ^ (r - (k.1 + 1)) * (Nat.choose (r - 1) k.1 : ℝ) *
            ∫ ω, prefixMax r (fun i ↦ X i ω) / sampleMean (fun i ↦ X i ω) ∂P := by
  have hmean_ne : (∫ x, x ∂ν) ≠ 0 := hmean_pos.ne'
  have hint_pi : Integrable (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i)
      (Measure.pi fun _ : Fin n ↦ ν) :=
    integrable_finset_sum' Finset.univ fun i _ ↦
      ((measurePreserving_eval (fun _ : Fin n ↦ ν) i).integrable_comp
        hint.aestronglyMeasurable).mpr hint
  have hpi : HasLaw (fun ω (i : Fin n) ↦ X i ω) (Measure.pi fun _ : Fin n ↦ ν) P :=
    hindep.hasLaw_pi hlaw
  rw [← integral_map (φ := fun ω (i : Fin n) ↦ X i ω) (f := linearOrderStatEstimator a)
    hpi.aemeasurable (measurable_linearOrderStatEstimator a).aestronglyMeasurable, hpi.map_eq]
  have hrhs_eq : ∀ r : ℕ,
      (∫ ω, prefixMax r (fun i ↦ X i ω) / sampleMean (fun i ↦ X i ω) ∂P) =
        ∫ x : Fin n → ℝ, prefixMax r x / sampleMean x ∂(Measure.pi fun _ : Fin n ↦ ν) := by
    intro r
    rw [← integral_map (φ := fun ω (i : Fin n) ↦ X i ω)
      (f := fun x : Fin n → ℝ ↦ prefixMax r x / sampleMean x) hpi.aemeasurable
      ((measurable_prefixMax r).div measurable_sampleMean).aestronglyMeasurable, hpi.map_eq]
  simp_rw [hrhs_eq]
  have hpt : ∀ x : Fin n → ℝ,
      linearOrderStatEstimator a x =
        (1 / (m : ℝ)) * ∑ k : Fin m, a k *
          ∑ r ∈ (Finset.Icc (k.1 + 1) m).attach,
            (Nat.choose m r.1 : ℝ) * (-1 : ℝ) ^ (r.1 - (k.1 + 1)) * (Nat.choose (r.1 - 1) k.1 : ℝ) *
              ((Nat.choose n r.1 : ℝ)⁻¹ *
                ∑ t ∈ ((Finset.univ : Finset (Fin n)).powersetCard r.1).attach,
                  t.1.sup' (Finset.card_pos.mp (by
                    have := (Finset.mem_powersetCard.mp t.2).2
                    have := (Finset.mem_Icc.mp r.2).1; omega)) x / sampleMean x) := by
    intro x
    rw [linearOrderStatEstimator_def]
    have hsub : ∀ (s : Finset (Fin n)) (hs : s.card = m) (k : Fin m),
        subsampleOrderStat s hs k x =
          ∑ r ∈ (Finset.Icc (k.1 + 1) m).attach,
            (-1 : ℝ) ^ (r.1 - (k.1 + 1)) * (Nat.choose (r.1 - 1) k.1 : ℝ) *
              ∑ t ∈ (s.powersetCard r.1).attach,
                t.1.sup' (Finset.card_pos.mp (by
                  have := (Finset.mem_powersetCard.mp t.2).2
                  have := (Finset.mem_Icc.mp r.2).1; omega)) x := by
      intro s hs k
      rw [subsampleOrderStat_def, orderStatistic_eq_sum_powersetCard_sup' (by omega : 1 ≤ m) k]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr := Finset.mem_Icc.mp r.2
      congr 1
      let emb : Fin m ↪ Fin n := (s.orderEmbOfFin hs).toEmbedding
      simp_rw [sup'_eq_finsetSupOrZero]
      change ∑ u ∈ ((Finset.univ : Finset (Fin m)).powersetCard r.1).attach,
          finsetSupOrZero u.1 (fun i ↦ x (emb i)) =
        ∑ t ∈ (s.powersetCard r.1).attach, finsetSupOrZero t.1 x
      rw [Finset.sum_attach (f := fun u : Finset (Fin m) ↦ finsetSupOrZero u (fun i ↦ x (emb i))),
          Finset.sum_attach (f := fun t : Finset (Fin n) ↦ finsetSupOrZero t x)]
      refine Finset.sum_bij (fun u _ ↦ u.map emb) ?_ ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_powersetCard] at hu ⊢
        refine ⟨fun i hi ↦ ?_, by simp [hu.2]⟩
        rcases Finset.mem_map.mp hi with ⟨j, _, rfl⟩
        exact s.orderEmbOfFin_mem hs j
      · intro u₁ _ u₂ _ heq
        exact Finset.map_injective emb heq
      · intro t ht
        rw [Finset.mem_powersetCard] at ht
        have himg : Finset.univ.image emb = s := image_orderEmbOfFin s hs
        have hsub_img : t ⊆ Finset.univ.image emb := himg.symm ▸ ht.1
        have hiff : ∀ i, i ∈ (Finset.univ.filter (fun j : Fin m ↦ emb j ∈ t)).map emb ↔ i ∈ t := by
          intro i
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hit ↦ ?_⟩
          rcases Finset.mem_image.mp (hsub_img hit) with ⟨j, _, rfl⟩
          exact ⟨j, hit, rfl⟩
        refine ⟨Finset.univ.filter (fun j : Fin m ↦ emb j ∈ t), ?_, Finset.ext hiff⟩
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [← Finset.card_map emb, Finset.card_bij (fun i _ ↦ i)
          (fun i hi ↦ (hiff i).mp hi) (fun _ _ _ _ h ↦ h)
          (fun i hi ↦ ⟨i, (hiff i).mpr hi, rfl⟩), ht.2]
      · intro u hu
        have hucard : u.card = r.1 := (Finset.mem_powersetCard.mp hu).2
        have hne1 : u.Nonempty := Finset.card_pos.mp (by omega)
        have hne2 : (u.map emb).Nonempty := hne1.map
        rw [finsetSupOrZero, finsetSupOrZero, dite_eq_left hne1, dite_eq_left hne2, Finset.sup'_map]
        rfl
    simp_rw [hsub]
    have hswap1 :
        ∑ s ∈ ((Finset.univ : Finset (Fin n)).powersetCard m).attach,
          ∑ k : Fin m, a k *
            ∑ r ∈ (Finset.Icc (k.1 + 1) m).attach,
              (-1 : ℝ) ^ (r.1 - (k.1 + 1)) * (Nat.choose (r.1 - 1) k.1 : ℝ) *
                ∑ t ∈ (s.1.powersetCard r.1).attach,
                  t.1.sup' (Finset.card_pos.mp (by
                    have := (Finset.mem_powersetCard.mp t.2).2
                    have := (Finset.mem_Icc.mp r.2).1; omega)) x =
        ∑ k : Fin m, a k *
          ∑ r ∈ (Finset.Icc (k.1 + 1) m).attach,
            (-1 : ℝ) ^ (r.1 - (k.1 + 1)) * (Nat.choose (r.1 - 1) k.1 : ℝ) *
              ∑ t ∈ ((Finset.univ : Finset (Fin n)).powersetCard r.1).attach,
                (Nat.choose (n - r.1) (m - r.1) : ℝ) *
                  t.1.sup' (Finset.card_pos.mp (by
                    have := (Finset.mem_powersetCard.mp t.2).2
                    have := (Finset.mem_Icc.mp r.2).1; omega)) x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr := Finset.mem_Icc.mp r.2
      rw [← Finset.mul_sum, sum_powersetCard_sup'_subset (by omega) hr.2 x]
    rw [hswap1]
    calc
      ((Nat.choose n m : ℝ)⁻¹ *
          ∑ k : Fin m, a k *
            ∑ r ∈ (Finset.Icc (k.1 + 1) m).attach,
              (-1 : ℝ) ^ (r.1 - (k.1 + 1)) * (Nat.choose (r.1 - 1) k.1 : ℝ) *
                ∑ t ∈ ((Finset.univ : Finset (Fin n)).powersetCard r.1).attach,
                  (Nat.choose (n - r.1) (m - r.1) : ℝ) *
                    t.1.sup' (Finset.card_pos.mp (by
                      have := (Finset.mem_powersetCard.mp t.2).2
                      have := (Finset.mem_Icc.mp r.2).1; omega)) x) /
          ((m : ℝ) * sampleMean x)
        = (1 / (m : ℝ)) *
            ∑ k : Fin m, a k *
              ∑ r ∈ (Finset.Icc (k.1 + 1) m).attach,
                ((Nat.choose n m : ℝ)⁻¹ * (Nat.choose (n - r.1) (m - r.1) : ℝ)) *
                  (-1 : ℝ) ^ (r.1 - (k.1 + 1)) * (Nat.choose (r.1 - 1) k.1 : ℝ) *
                  ∑ t ∈ ((Finset.univ : Finset (Fin n)).powersetCard r.1).attach,
                    t.1.sup' (Finset.card_pos.mp (by
                      have := (Finset.mem_powersetCard.mp t.2).2
                      have := (Finset.mem_Icc.mp r.2).1; omega)) x / sampleMean x := by
          rw [div_eq_mul_inv, mul_inv, one_div]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
      _ = (1 / (m : ℝ)) *
            ∑ k : Fin m, a k *
              ∑ r ∈ (Finset.Icc (k.1 + 1) m).attach,
                (Nat.choose m r.1 : ℝ) * (-1 : ℝ) ^ (r.1 - (k.1 + 1)) *
                  (Nat.choose (r.1 - 1) k.1 : ℝ) *
                  ((Nat.choose n r.1 : ℝ)⁻¹ *
                    ∑ t ∈ ((Finset.univ : Finset (Fin n)).powersetCard r.1).attach,
                      t.1.sup' (Finset.card_pos.mp (by
                        have := (Finset.mem_powersetCard.mp t.2).2
                        have := (Finset.mem_Icc.mp r.2).1; omega)) x / sampleMean x) := by
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hr := Finset.mem_Icc.mp r.2
          have hcm' : (Nat.choose n m : ℝ) * (Nat.choose m r.1 : ℝ) =
              (Nat.choose n r.1 : ℝ) * (Nat.choose (n - r.1) (m - r.1) : ℝ) := by
            exact_mod_cast Nat.choose_mul (n := n) hr.2
          have hpos1 : (Nat.choose n m : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.choose_pos hmn).ne'
          have hpos2 : (Nat.choose n r.1 : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.choose_pos (by omega : r.1 ≤ n)).ne'
          have hbin : (Nat.choose n m : ℝ)⁻¹ * (Nat.choose (n - r.1) (m - r.1) : ℝ) =
              (Nat.choose m r.1 : ℝ) * (Nat.choose n r.1 : ℝ)⁻¹ := by
            rw [inv_mul_eq_iff_eq_mul₀ hpos1]
            calc
              (Nat.choose (n - r.1) (m - r.1) : ℝ) =
                  ((Nat.choose n r.1 : ℝ) * (Nat.choose (n - r.1) (m - r.1) : ℝ)) *
                    (Nat.choose n r.1 : ℝ)⁻¹ := by field_simp [hpos2]
              _ = (Nat.choose n m : ℝ) * ((Nat.choose m r.1 : ℝ) * (Nat.choose n r.1 : ℝ)⁻¹) := by
                  rw [← hcm']; ring
          rw [hbin]; ring
  have hint_inner : ∀ (k : Fin m) (r : {x // x ∈ Finset.Icc (k.1 + 1) m}),
      Integrable (fun x : Fin n → ℝ ↦
        (Nat.choose m r.1 : ℝ) * (-1 : ℝ) ^ (r.1 - (k.1 + 1)) * (Nat.choose (r.1 - 1) k.1 : ℝ) *
          ((Nat.choose n r.1 : ℝ)⁻¹ *
            ∑ t ∈ ((Finset.univ : Finset (Fin n)).powersetCard r.1).attach,
              t.1.sup' (Finset.card_pos.mp (by
                have := (Finset.mem_powersetCard.mp t.2).2
                have := (Finset.mem_Icc.mp r.2).1; omega)) x / sampleMean x))
        (Measure.pi fun _ : Fin n ↦ ν) := by
    intro k r
    have hr := Finset.mem_Icc.mp r.2
    refine Integrable.const_mul ?_ _
    simp_rw [Finset.mul_sum]
    refine integrable_finset_sum' _ fun t _ ↦ ?_
    have htcard : t.1.card = r.1 := (Finset.mem_powersetCard.mp t.2).2
    exact Integrable.const_mul
      (integrable_sup'_div_sampleMean_pi hnonneg t.1 (Finset.card_pos.mp (by omega))) _
  simp_rw [hpt]
  rw [integral_const_mul, integral_finset_sum']
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_finset_sum' _ (fun r _ ↦ hint_inner k r),
      ← Finset.sum_attach (s := Finset.Icc (k.1 + 1) m)]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr := Finset.mem_Icc.mp r.2
    rw [integral_const_mul]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [integral_finset_sum']
    · rw [Finset.sum_congr rfl fun t _ ↦ by
          rw [integral_const_mul,
            integral_sup'_div_sampleMean_eq_prefixMax (by omega : 1 ≤ r.1) (by omega : r.1 ≤ n)
              t.1 (Finset.mem_powersetCard.mp t.2).2],
        Finset.sum_const, Finset.card_attach, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hpos : (Nat.choose n r.1 : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : r.1 ≤ n)).ne'
      field_simp [hpos]
    · intro t _
      have htcard : t.1.card = r.1 := (Finset.mem_powersetCard.mp t.2).2
      exact Integrable.const_mul
        (integrable_sup'_div_sampleMean_pi hnonneg t.1 (Finset.card_pos.mp (by omega))) _
  · intro k _
    exact Integrable.const_mul (integrable_finset_sum' _ (fun r _ ↦ hint_inner k r)) _

/-- **Corollary 3** (`\label{def-bias}`): the finite-sample bias
`\mathrm{Bias}(\hat{I}_m, I_m) = \mathbb{E}[\hat{I}_m] - I_m` decomposes as a weighted binomial
combination of the rank discrepancy factors `\Delta_{n,r}`. -/
theorem linearOrderStatBias_eq_sum_biasRankFactor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (a : Fin m → ℝ) {X : Fin n → Ω → ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hnonneg : ∀ᵐ x ∂ν, 0 ≤ x)
    (hmean_pos : 0 < ∫ x, x ∂ν) (hint : Integrable id ν)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) ν P) :
    linearOrderStatBias a P X ν =
      (1 / (m : ℝ)) * ∑ k : Fin m, a k *
        ∑ r ∈ Finset.Icc (k.1 + 1) m,
          (Nat.choose m r : ℝ) * (-1 : ℝ) ^ (r - (k.1 + 1)) * (Nat.choose (r - 1) k.1 : ℝ) *
            biasRankFactor n r P X ν := by
  rw [linearOrderStatBias_apply,
    integral_linearOrderStatEstimator_eq_sum hm hmn a hnonneg hmean_pos hint hindep hlaw,
    linearOrderStatIndex_eq_sum_max hm a ν hint, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs =>
    arg 1
    rw [← Finset.sum_attach (s := Finset.Icc (k.1 + 1) m)
      (f := fun r : ℕ ↦ (Nat.choose m r : ℝ) * (-1 : ℝ) ^ (r - (k.1 + 1)) *
        (Nat.choose (r - 1) k.1 : ℝ) *
        ∫ ω, prefixMax r (fun i ↦ X i ω) / sampleMean (fun i ↦ X i ω) ∂P)]
  conv_rhs =>
    rw [← Finset.sum_attach (s := Finset.Icc (k.1 + 1) m)
      (f := fun r : ℕ ↦ (Nat.choose m r : ℝ) * (-1 : ℝ) ^ (r - (k.1 + 1)) *
        (Nat.choose (r - 1) k.1 : ℝ) * biasRankFactor n r P X ν)]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hr := Finset.mem_Icc.mp r.2
  rw [← integral_prefixMax_pi (by omega : 0 < r.1) (by omega : r.1 ≤ n), ← mul_sub,
    biasRankFactor_apply]

/-! ### Proposition 4: Laplace-transform characterization of `\Delta_{n,r}` -/

/-- The Laplace transform `\mathscr{L}(z) = \int \exp(-z x)\,\mathrm{d}\nu(x)` of a real measure
`ν`. -/
@[expose] def laplaceTransform (ν : Measure ℝ) (z : ℝ) : ℝ :=
  ∫ x, Real.exp (-z * x) ∂ν

/-- Definitional equation for `laplaceTransform`. -/
theorem laplaceTransform_def (ν : Measure ℝ) (z : ℝ) :
    laplaceTransform ν z = ∫ x, Real.exp (-z * x) ∂ν :=
  rfl

/-- Evaluation lemma for `laplaceTransform`. -/
@[simp]
theorem laplaceTransform_apply (ν : Measure ℝ) (z : ℝ) :
    laplaceTransform ν z = ∫ x, Real.exp (-z * x) ∂ν :=
  rfl

/-- The exponentially tilted `r`-maximum CDF
`F_z(t) = (\int_{(-\infty, t]} \exp(-z x)\,\mathrm{d}\nu(x))^r / \mathscr{L}(z)^r`
(`Proposition 4`). -/
@[expose] def tiltedMaxCdf (ν : Measure ℝ) (r : ℕ) (z t : ℝ) : ℝ :=
  (∫ x, (Set.Iic t).indicator (fun y ↦ Real.exp (-z * y)) x ∂ν) ^ r /
    (laplaceTransform ν z) ^ r

/-- Definitional equation for `tiltedMaxCdf`. -/
theorem tiltedMaxCdf_def (ν : Measure ℝ) (r : ℕ) (z t : ℝ) :
    tiltedMaxCdf ν r z t =
      (∫ x, (Set.Iic t).indicator (fun y ↦ Real.exp (-z * y)) x ∂ν) ^ r /
        (laplaceTransform ν z) ^ r :=
  rfl

/-- Evaluation lemma for `tiltedMaxCdf`. -/
@[simp]
theorem tiltedMaxCdf_apply (ν : Measure ℝ) (r : ℕ) (z t : ℝ) :
    tiltedMaxCdf ν r z t =
      (∫ x, (Set.Iic t).indicator (fun y ↦ Real.exp (-z * y)) x ∂ν) ^ r /
        (laplaceTransform ν z) ^ r :=
  rfl

private theorem integrable_exp_neg_mul {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hnonneg : ∀ᵐ x ∂ν, 0 ≤ x) {z : ℝ} (hz : 0 ≤ z) :
    Integrable (fun x ↦ Real.exp (-z * x)) ν := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable ?_
  filter_upwards [hnonneg] with x hx
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  nlinarith

private theorem laplaceTransform_pos {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hnonneg : ∀ᵐ x ∂ν, 0 ≤ x) {z : ℝ} (hz : 0 ≤ z) :
    0 < laplaceTransform ν z := by
  rw [laplaceTransform_apply,
    integral_pos_iff_support_of_nonneg_ae (.of_forall fun _ ↦ Real.exp_nonneg _)
      (integrable_exp_neg_mul hnonneg hz)]
  have hsupp : Function.support (fun x ↦ Real.exp (-z * x)) = Set.univ := by
    ext x
    simp [ne_of_gt (Real.exp_pos _)]
  rw [hsupp, measure_univ]
  exact zero_lt_one

private theorem tiltedMaxCdf_le_one {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hnonneg : ∀ᵐ x ∂ν, 0 ≤ x) (r : ℕ) {z : ℝ} (hz : 0 ≤ z) (t : ℝ) :
    tiltedMaxCdf ν r z t ≤ 1 := by
  have hLpos : 0 < laplaceTransform ν z := laplaceTransform_pos hnonneg hz
  have hLint : Integrable (fun x ↦ Real.exp (-z * x)) ν := integrable_exp_neg_mul hnonneg hz
  have hLt_nn : 0 ≤ ∫ x, (Set.Iic t).indicator (fun y ↦ Real.exp (-z * y)) x ∂ν :=
    integral_nonneg fun x ↦ Set.indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) x
  have hLt_le : (∫ x, (Set.Iic t).indicator (fun y ↦ Real.exp (-z * y)) x ∂ν) ≤
      laplaceTransform ν z :=
    integral_mono_of_nonneg
      (.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) x)
      hLint (.of_forall fun x ↦ by
        by_cases hx : x ∈ Set.Iic t <;> simp [hx, Real.exp_nonneg])
  rw [tiltedMaxCdf_apply, div_le_one (pow_pos hLpos r)]
  exact pow_le_pow_left₀ hLt_nn hLt_le r

private theorem integral_exp_neg_mul_Ioi {w : ℝ} (hw : 0 < w) :
    (∫ z in Set.Ioi (0 : ℝ), Real.exp (-w * z)) = w⁻¹ := by
  have hderiv : ∀ z ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun u ↦ -w⁻¹ * Real.exp (-w * u)) (Real.exp (-w * z)) z := by
    intro z _
    have h1 : HasDerivAt (fun u ↦ -w * u) (-w) z := by
      simpa using (hasDerivAt_id z).const_mul (-w)
    refine (((Real.hasDerivAt_exp (-w * z)).comp z h1).const_mul (-w⁻¹)).congr_deriv ?_
    field_simp [hw.ne']
  have htend : Filter.Tendsto (fun u ↦ -w⁻¹ * Real.exp (-w * u)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun u ↦ -w * u) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-w⁻¹)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun _ _ ↦ Real.exp_nonneg _) htend]
  simp

private theorem lintegral_indicator_lt_prefixMax_exp {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hnonneg : ∀ᵐ x ∂ν, 0 ≤ x)
    {t z : ℝ} (hz : 0 < z) :
    (∫⁻ y : Fin n → ℝ,
      {y : Fin n → ℝ | t < prefixMax r y}.indicator
        (fun y ↦ ENNReal.ofReal ((n : ℝ) * Real.exp (-z * ∑ i : Fin n, y i))) y
        ∂(Measure.pi fun _ : Fin n ↦ ν)) =
      ENNReal.ofReal ((1 - tiltedMaxCdf ν r z t) * (n : ℝ) * (laplaceTransform ν z) ^ n) := by
  let π := Measure.pi fun _ : Fin n ↦ ν
  have hLpos : 0 < laplaceTransform ν z := laplaceTransform_pos hnonneg hz.le
  have hLint : Integrable (fun x ↦ Real.exp (-z * x)) ν := integrable_exp_neg_mul hnonneg hz.le
  have hLtint : Integrable ((Set.Iic t).indicator (fun x ↦ Real.exp (-z * x))) ν :=
    hLint.indicator measurableSet_Iic
  set L := laplaceTransform ν z
  set Lt := ∫ x, (Set.Iic t).indicator (fun y ↦ Real.exp (-z * y)) x ∂ν
  have hLt_nonneg : 0 ≤ Lt :=
    integral_nonneg fun x ↦ Set.indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) x
  have hfull :
      (∫⁻ y : Fin n → ℝ,
        ENNReal.ofReal ((n : ℝ) * Real.exp (-z * ∑ i : Fin n, y i)) ∂π) =
      ENNReal.ofReal ((n : ℝ) * L ^ n) := by
    let f₀ : Fin n → ℝ → ℝ≥0∞ := fun _ x ↦ ENNReal.ofReal (Real.exp (-z * x))
    have hf₀_meas : ∀ i, Measurable (f₀ i) := fun _ ↦
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
    have hprod : (fun y : Fin n → ℝ ↦
        ENNReal.ofReal ((n : ℝ) * Real.exp (-z * ∑ i : Fin n, y i))) =
        fun y ↦ ENNReal.ofReal (n : ℝ) * ∏ i : Fin n, f₀ i (y i) := by
      ext y
      rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_mul (Nat.cast_nonneg n),
        ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]
    dsimp only [π]
    rw [hprod, lintegral_const_mul' (ENNReal.ofReal (n : ℝ)) _ ENNReal.ofReal_ne_top,
      TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin n ↦ ν) hf₀_meas]
    have h1 : (∫⁻ x, ENNReal.ofReal (Real.exp (-z * x)) ∂ν) = ENNReal.ofReal L :=
      (ofReal_integral_eq_lintegral_ofReal hLint (.of_forall fun _ ↦ Real.exp_nonneg _)).symm
    simp only [f₀, h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow hLpos.le, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  have hle_set : {y : Fin n → ℝ | prefixMax r y ≤ t} =
      {y : Fin n → ℝ | ∀ i : Fin n, i.1 < r → y i ≤ t} := by
    ext y
    change prefixMax r y ≤ t ↔ ∀ i : Fin n, i.1 < r → y i ≤ t
    rw [prefixMax_eq_sup' (by omega) hrn,
      Finset.sup'_le_iff (H := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)]
    simp only [Finset.mem_univ, forall_true_left]
    exact ⟨fun h i hi ↦ h ⟨i.1, hi⟩, fun h i ↦ h ⟨i.1, Nat.lt_of_lt_of_le i.2 hrn⟩ i.2⟩
  have hle_int :
      (∫⁻ y : Fin n → ℝ,
        {y : Fin n → ℝ | prefixMax r y ≤ t}.indicator
          (fun y ↦ ENNReal.ofReal ((n : ℝ) * Real.exp (-z * ∑ i : Fin n, y i))) y ∂π) =
      ENNReal.ofReal ((n : ℝ) * Lt ^ r * L ^ (n - r)) := by
    let g : Fin n → ℝ → ℝ≥0∞ := fun i x ↦
      if i.1 < r then (Set.Iic t).indicator (fun u ↦ ENNReal.ofReal (Real.exp (-z * u))) x
      else ENNReal.ofReal (Real.exp (-z * x))
    have hg_meas : ∀ i, Measurable (g i) := by
      intro i; dsimp [g]; split_ifs
      · exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul measurable_id))).indicator measurableSet_Iic
      · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul measurable_id))
    have hprod :
        (fun y : Fin n → ℝ ↦
          {y : Fin n → ℝ | prefixMax r y ≤ t}.indicator
            (fun y ↦ ENNReal.ofReal ((n : ℝ) * Real.exp (-z * ∑ i : Fin n, y i))) y) =
        fun y ↦ ENNReal.ofReal (n : ℝ) * ∏ i : Fin n, g i (y i) := by
      ext y
      rw [hle_set]
      by_cases hy : ∀ i : Fin n, i.1 < r → y i ≤ t
      · rw [Set.indicator_of_mem hy, Finset.mul_sum, Real.exp_sum,
          ENNReal.ofReal_mul (Nat.cast_nonneg n),
          ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp [g]
        split_ifs with hir
        · rw [Set.indicator_of_mem (hy i hir)]
        · rfl
      · rw [Set.indicator_of_notMem hy]
        push Not at hy
        rcases hy with ⟨i₀, hi₀r, hi₀t⟩
        have hzero : ∏ i : Fin n, g i (y i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [g, hi₀r, not_le.mpr hi₀t])
        rw [hzero, mul_zero]
    dsimp only [π]
    rw [hprod, lintegral_const_mul' (ENNReal.ofReal (n : ℝ)) _ ENNReal.ofReal_ne_top,
      TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin n ↦ ν) hg_meas]
    have h1 : (∫⁻ x, ENNReal.ofReal (Real.exp (-z * x)) ∂ν) = ENNReal.ofReal L :=
      (ofReal_integral_eq_lintegral_ofReal hLint (.of_forall fun _ ↦ Real.exp_nonneg _)).symm
    have h2 : (∫⁻ x, (Set.Iic t).indicator (fun u ↦ ENNReal.ofReal (Real.exp (-z * u))) x ∂ν) =
        ENNReal.ofReal Lt := by
      have hind_eq : (Set.Iic t).indicator (fun u ↦ ENNReal.ofReal (Real.exp (-z * u))) =
          fun u ↦ ENNReal.ofReal ((Set.Iic t).indicator (fun v ↦ Real.exp (-z * v)) u) := by
        ext u; by_cases hu : u ∈ Set.Iic t <;> simp [hu]
      rw [hind_eq]
      exact (ofReal_integral_eq_lintegral_ofReal hLtint
        (.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) x)).symm
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i.1 < r)]
    have hcard_lt : (Finset.univ.filter (fun i : Fin n ↦ i.1 < r)).card = r := by
      have heq : Finset.univ.filter (fun i : Fin n ↦ i.1 < r) =
          (Finset.univ : Finset (Fin r)).image
            (fun i : Fin r ↦ (⟨i.1, Nat.lt_of_lt_of_le i.2 hrn⟩ : Fin n)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, by rintro ⟨j, rfl⟩; exact j.2⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (Fin.mk.inj h)),
        Finset.card_univ, Fintype.card_fin]
    have hcard_ge : (Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < r)).card = n - r := by
      have hpart := Finset.card_filter_add_card_filter_not
        (fun i : Fin n ↦ i.1 < r) (s := (Finset.univ : Finset (Fin n)))
      rw [hcard_lt, Finset.card_univ, Fintype.card_fin] at hpart
      omega
    have hp1 : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < r), ∫⁻ x, g i x ∂ν) =
        ENNReal.ofReal (Lt ^ r) := by
      rw [Finset.prod_congr rfl fun i hi ↦ ?_, Finset.prod_const, hcard_lt,
        ← ENNReal.ofReal_pow hLt_nonneg]
      simp only [g, (Finset.mem_filter.mp hi).2, ↓reduceIte, h2]
    have hp2 : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < r), ∫⁻ x, g i x ∂ν) =
        ENNReal.ofReal (L ^ (n - r)) := by
      rw [Finset.prod_congr rfl fun i hi ↦ ?_, Finset.prod_const, hcard_ge,
        ← ENNReal.ofReal_pow hLpos.le]
      simp only [g, (Finset.mem_filter.mp hi).2, ↓reduceIte, h1]
    rw [hp1, hp2, ← ENNReal.ofReal_mul (pow_nonneg hLt_nonneg r),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n), mul_assoc]
  have hsum_ind :
      (∫⁻ y : Fin n → ℝ,
        {y : Fin n → ℝ | t < prefixMax r y}.indicator
          (fun y ↦ ENNReal.ofReal ((n : ℝ) * Real.exp (-z * ∑ i : Fin n, y i))) y ∂π) +
      (∫⁻ y : Fin n → ℝ,
        {y : Fin n → ℝ | prefixMax r y ≤ t}.indicator
          (fun y ↦ ENNReal.ofReal ((n : ℝ) * Real.exp (-z * ∑ i : Fin n, y i))) y ∂π) =
      ∫⁻ y : Fin n → ℝ,
        ENNReal.ofReal ((n : ℝ) * Real.exp (-z * ∑ i : Fin n, y i)) ∂π := by
    rw [← lintegral_add_left]
    · refine lintegral_congr fun y ↦ ?_
      by_cases hy : t < prefixMax r y <;> simp [hy, not_le.mpr, not_lt.mp]
    · exact (ENNReal.measurable_ofReal.comp (measurable_const.mul
        (Real.measurable_exp.comp (measurable_const.mul
          (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i))))).indicator
        (measurableSet_lt measurable_const (measurable_prefixMax r))
  rw [hle_int, hfull] at hsum_ind
  dsimp only [π] at hsum_ind
  have heq_sub :=
    ENNReal.sub_eq_of_eq_add (ENNReal.ofReal_ne_top (r := (n : ℝ) * Lt ^ r * L ^ (n - r)))
      hsum_ind.symm
  rw [← heq_sub, ← ENNReal.ofReal_sub _ (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hLt_nonneg r)) (pow_nonneg hLpos.le (n - r)))]
  congr 1
  rw [tiltedMaxCdf_apply]
  change (n : ℝ) * L ^ n - (n : ℝ) * Lt ^ r * L ^ (n - r) = (1 - Lt ^ r / L ^ r) * (n : ℝ) * L ^ n
  rw [sub_mul, one_mul, div_mul_eq_mul_div, mul_assoc, ← pow_sub_mul_pow L hrn]
  have hLr : L ^ r ≠ 0 := (pow_pos hLpos r).ne'
  field_simp [hLr]

private theorem integral_prefixMax_div_sampleMean_eq_Ioi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) {X : Fin n → Ω → ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hnonneg : ∀ᵐ x ∂ν, 0 ≤ x)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) ν P) :
    (∫ ω, prefixMax r (fun i ↦ X i ω) / sampleMean (fun i ↦ X i ω) ∂P) =
      (∫ t in Set.Ioi (0 : ℝ),
        ∫ z in Set.Ioi (0 : ℝ),
          (1 - tiltedMaxCdf ν r z t) * (n : ℝ) * (laplaceTransform ν z) ^ n) ∧
      IntegrableOn
        (fun t ↦ ∫ z in Set.Ioi (0 : ℝ),
          (1 - tiltedMaxCdf ν r z t) * (n : ℝ) * (laplaceTransform ν z) ^ n)
        (Set.Ioi (0 : ℝ)) := by
  let π := Measure.pi fun _ : Fin n ↦ ν
  have hpi : HasLaw (fun ω (i : Fin n) ↦ X i ω) π P := hindep.hasLaw_pi hlaw
  have hae_nn : ∀ᵐ y ∂π, ∀ i : Fin n, 0 ≤ y i := ae_nonneg_pi hnonneg
  have hint_f : Integrable (fun y : Fin n → ℝ ↦ prefixMax r y / sampleMean y) π := by
    have heq : (fun y : Fin n → ℝ ↦ prefixMax r y / sampleMean y) =
        fun y ↦ ((Finset.univ : Finset (Fin r)).image
          (fun i : Fin r ↦ (⟨i.1, Nat.lt_of_lt_of_le i.2 hrn⟩ : Fin n))).sup'
            (Finset.Nonempty.image ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ _) y / sampleMean y := by
      ext y; rw [prefixMax_eq_sup' (by omega) hrn, Finset.sup'_image]; rfl
    rw [heq]
    exact integrable_sup'_div_sampleMean_pi hnonneg _
      (Finset.Nonempty.image ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ _)
  have hf_nn : 0 ≤ᵐ[π] (fun y : Fin n → ℝ ↦ prefixMax r y / sampleMean y) := by
    filter_upwards [hae_nn] with y hy
    exact div_nonneg (prefixMax_nonneg (by omega) hrn hy)
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ hy i))
  let g : (Fin n → ℝ) → ℝ → ℝ → ℝ≥0∞ := fun y t z ↦
    {p : (Fin n → ℝ) × ℝ | p.2 < prefixMax r p.1}.indicator
      (fun p ↦ ENNReal.ofReal ((n : ℝ) * Real.exp (-z * ∑ i : Fin n, p.1 i))) (y, t)
  have hg_meas : Measurable (fun q : (Fin n → ℝ) × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2) := by
    have hset : MeasurableSet {p : (Fin n → ℝ) × ℝ | p.2 < prefixMax r p.1} :=
      measurableSet_lt measurable_snd ((measurable_prefixMax r).comp measurable_fst)
    have hval : Measurable (fun q : (Fin n → ℝ) × ℝ × ℝ ↦
        ENNReal.ofReal ((n : ℝ) * Real.exp (-q.2.2 * ∑ i : Fin n, q.1 i))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
        ((measurable_snd.comp measurable_snd).neg.mul
          (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_fst))))
    exact hval.indicator
      (hset.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hstep_y : ∀ y : Fin n → ℝ, (∀ i : Fin n, 0 ≤ y i) →
      (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ z in Set.Ioi (0 : ℝ), g y t z) =
        ENNReal.ofReal (prefixMax r y / sampleMean y) := by
    intro y hy
    have hsum_nn : 0 ≤ ∑ i : Fin n, y i := Finset.sum_nonneg fun i _ ↦ hy i
    rcases eq_or_lt_of_le hsum_nn with h0 | hpos
    · have hy0 : ∀ i : Fin n, y i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hy j).mp h0.symm i (Finset.mem_univ i)
      have hmax0 : prefixMax r y = 0 := by
        rw [prefixMax_eq_sup' (by omega) hrn]
        exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by simp [hy0])
          (Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, by omega⟩) (by simp [hy0]))
      have hmean0 : sampleMean y = 0 := by simp [sampleMean_apply, ← h0]
      rw [hmax0, hmean0, div_zero, ENNReal.ofReal_zero, lintegral_eq_zero_iff]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        simp [g, not_lt.mpr (hmax0 ▸ le_of_lt ht)]
      · exact Measurable.lintegral_prod_right'
          (hg_meas.comp (measurable_const.prodMk measurable_id))
    · have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hmean_pos : 0 < sampleMean y := by
        rw [sampleMean_apply]; exact mul_pos (inv_pos.mpr hn) hpos
      have hinner : ∀ t : ℝ,
          (∫⁻ z in Set.Ioi (0 : ℝ), g y t z) =
            (Set.Iio (prefixMax r y)).indicator
              (fun _ ↦ ENNReal.ofReal ((sampleMean y)⁻¹)) t := by
        intro t
        by_cases ht : t < prefixMax r y
        · rw [Set.indicator_of_mem ht]
          have hg_eq : (fun z : ℝ ↦ g y t z) =
              fun z ↦ ENNReal.ofReal ((n : ℝ) * Real.exp (-z * ∑ i : Fin n, y i)) := by
            ext z; simp [g, ht]
          rw [hg_eq]
          have hint_z : IntegrableOn (fun z ↦ (n : ℝ) * Real.exp (-z * ∑ i : Fin n, y i))
              (Set.Ioi (0 : ℝ)) := by
            have hderiv : ∀ z ∈ Set.Ici (0 : ℝ),
                HasDerivAt (fun u ↦ -(n : ℝ) * (∑ i : Fin n, y i)⁻¹ *
                  Real.exp (-u * ∑ i : Fin n, y i))
                  ((n : ℝ) * Real.exp (-z * ∑ i : Fin n, y i)) z := by
              intro z _
              have h1 : HasDerivAt (fun u ↦ -u * ∑ i : Fin n, y i) (-(∑ i : Fin n, y i)) z := by
                simpa using (hasDerivAt_id z).neg.mul_const (∑ i : Fin n, y i)
              refine (((Real.hasDerivAt_exp (-z * ∑ i : Fin n, y i)).comp z h1).const_mul
                (-(n : ℝ) * (∑ i : Fin n, y i)⁻¹)).congr_deriv ?_
              field_simp [hpos.ne']
            have htend : Filter.Tendsto
                (fun u ↦ -(n : ℝ) * (∑ i : Fin n, y i)⁻¹ * Real.exp (-u * ∑ i : Fin n, y i))
                Filter.atTop (nhds 0) := by
              have h1 : Filter.Tendsto (fun u ↦ -(∑ i : Fin n, y i) * u)
                  Filter.atTop Filter.atBot :=
                Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
              have h2 : Filter.Tendsto (fun u ↦ Real.exp (-u * ∑ i : Fin n, y i))
                  Filter.atTop (nhds 0) := by
                convert Real.tendsto_exp_atBot.comp h1 using 2
                dsimp only [Function.comp_apply]; ring
              simpa using h2.const_mul (-(n : ℝ) * (∑ i : Fin n, y i)⁻¹)
            exact integrableOn_Ioi_deriv_of_nonneg' hderiv
              (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg n) (Real.exp_nonneg _)) htend
          rw [← ofReal_integral_eq_lintegral_ofReal hint_z
            (.of_forall fun _ ↦ mul_nonneg (Nat.cast_nonneg n) (Real.exp_nonneg _))]
          congr 1
          have hexp_eq : (fun z : ℝ ↦ (n : ℝ) * Real.exp (-z * ∑ i : Fin n, y i)) =
              fun z ↦ (n : ℝ) * Real.exp (-(∑ i : Fin n, y i) * z) := by ext z; ring_nf
          rw [hexp_eq, integral_const_mul, integral_exp_neg_mul_Ioi hpos, sampleMean_apply,
            mul_inv, inv_inv, mul_comm]
        · rw [Set.indicator_of_notMem ht]
          have hg_eq : (fun z : ℝ ↦ g y t z) = fun _ ↦ 0 := by ext z; simp [g, ht]
          rw [hg_eq, lintegral_zero]
      simp_rw [hinner]
      rw [lintegral_indicator measurableSet_Iio, lintegral_const, Measure.restrict_apply_univ,
        Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ioi, Real.volume_Ioo,
        sub_zero, mul_comm, ← ENNReal.ofReal_mul (prefixMax_nonneg (by omega) hrn hy),
        div_eq_mul_inv]
  let G : (Fin n → ℝ) → ℝ → ℝ≥0∞ := fun y t ↦ ∫⁻ z in Set.Ioi (0 : ℝ), g y t z
  have hg_meas' : Measurable (fun q : ((Fin n → ℝ) × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2) :=
    hg_meas.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hG_meas : Measurable (Function.uncurry G) := by
    change Measurable (fun p : (Fin n → ℝ) × ℝ ↦ ∫⁻ z in Set.Ioi (0 : ℝ), g p.1 p.2 z)
    exact Measurable.lintegral_prod_right' hg_meas'
  have htonelli :
      (∫⁻ y : Fin n → ℝ, ENNReal.ofReal (prefixMax r y / sampleMean y) ∂π) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ z in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((1 - tiltedMaxCdf ν r z t) * (n : ℝ) * (laplaceTransform ν z) ^ n) := by
    have h1 : (∫⁻ y : Fin n → ℝ, ENNReal.ofReal (prefixMax r y / sampleMean y) ∂π) =
        ∫⁻ y : Fin n → ℝ, (∫⁻ t in Set.Ioi (0 : ℝ), G y t) ∂π := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae_nn] with y hy
      exact (hstep_y y hy).symm
    rw [h1, lintegral_lintegral_swap hG_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [G]
    have hg_t : Measurable (Function.uncurry fun y z ↦ g y t z) := by
      change Measurable (fun q : (Fin n → ℝ) × ℝ ↦ g q.1 t q.2)
      exact hg_meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    rw [lintegral_lintegral_swap hg_t.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    have hg_eq : (fun y : Fin n → ℝ ↦ g y t z) =
        {y : Fin n → ℝ | t < prefixMax r y}.indicator
          (fun y ↦ ENNReal.ofReal ((n : ℝ) * Real.exp (-z * ∑ i : Fin n, y i))) := by
      ext y; by_cases hy : t < prefixMax r y <;> simp [g, hy]
    rw [hg_eq]
    exact lintegral_indicator_lt_prefixMax_exp hr1 hrn hnonneg hz
  let h : ℝ → ℝ → ℝ := fun t z ↦
    (1 - tiltedMaxCdf ν r z t) * (n : ℝ) * (laplaceTransform ν z) ^ n
  have hh_meas : Measurable (fun p : ℝ × ℝ ↦ h p.1 p.2) := by
    have hexp_meas : Measurable (Function.uncurry fun x z : ℝ ↦ Real.exp (-z * x)) :=
      Real.measurable_exp.comp ((measurable_snd.neg).mul measurable_fst)
    have hL_eq : laplaceTransform ν = fun z ↦ ∫ x, Real.exp (-z * x) ∂ν := rfl
    have hL_meas : Measurable (laplaceTransform ν) := by
      rw [hL_eq]; exact hexp_meas.stronglyMeasurable.integral_prod_left.measurable
    let hind : ℝ → (ℝ × ℝ) → ℝ := fun x p ↦
      (Set.Iic p.1).indicator (fun y ↦ Real.exp (-p.2 * y)) x
    have hind_meas : Measurable (Function.uncurry hind) := by
      have hset : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.1 ≤ q.2.1} :=
        measurableSet_le measurable_fst (measurable_fst.comp measurable_snd)
      exact (Real.measurable_exp.comp
        ((measurable_snd.comp measurable_snd).neg.mul measurable_fst)).indicator hset
    have hLt_meas : Measurable (fun p : ℝ × ℝ ↦
        ∫ x, (Set.Iic p.1).indicator (fun y ↦ Real.exp (-p.2 * y)) x ∂ν) :=
      hind_meas.stronglyMeasurable.integral_prod_left.measurable
    have hF_meas : Measurable (fun p : ℝ × ℝ ↦ tiltedMaxCdf ν r p.2 p.1) := by
      have hF_eq : (fun p : ℝ × ℝ ↦ tiltedMaxCdf ν r p.2 p.1) =
          fun p ↦ (∫ x, (Set.Iic p.1).indicator (fun y ↦ Real.exp (-p.2 * y)) x ∂ν) ^ r /
            (laplaceTransform ν p.2) ^ r := rfl
      rw [hF_eq]
      exact (hLt_meas.pow_const r).div ((hL_meas.comp measurable_snd).pow_const r)
    exact ((measurable_const.sub hF_meas).mul measurable_const).mul
      ((hL_meas.comp measurable_snd).pow_const n)
  have hh_nn : ∀ t : ℝ, ∀ z ∈ Set.Ioi (0 : ℝ), 0 ≤ h t z := fun t z hz ↦
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (tiltedMaxCdf_le_one hnonneg r hz.le t))
      (Nat.cast_nonneg n)) (pow_nonneg (laplaceTransform_pos hnonneg hz.le).le n)
  have hfin_tot : (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ z in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (h t z)) ≠ ⊤ := by
    rw [← htonelli]
    exact ne_of_lt ((ofReal_integral_eq_lintegral_ofReal hint_f hf_nn) ▸ ENNReal.ofReal_lt_top)
  have hae_fin : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      (∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (h t z)) < ⊤ :=
    ae_lt_top (Measurable.lintegral_prod_right' (ENNReal.measurable_ofReal.comp hh_meas)) hfin_tot
  have hae_z_nn : ∀ t : ℝ, ∀ᵐ z ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ h t z := fun t ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact hh_nn t z hz
  have hae_eq : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ENNReal.ofReal (∫ z in Set.Ioi (0 : ℝ), h t z) =
        ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (h t z) := by
    filter_upwards [hae_fin] with t ht
    have hint_z : IntegrableOn (h t) (Set.Ioi (0 : ℝ)) := by
      refine ⟨(hh_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hnn_eq : ∀ z ∈ Set.Ioi (0 : ℝ), (‖h t z‖₊ : ℝ≥0∞) = ENNReal.ofReal (h t z) :=
        fun z hz ↦ by
          rw [Real.nnNorm_of_nonneg (hh_nn t z hz), ENNReal.ofReal_eq_coe_nnreal (hh_nn t z hz)]
      calc
        (∫⁻ z in Set.Ioi (0 : ℝ), (‖h t z‖₊ : ℝ≥0∞)) =
            ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (h t z) :=
          setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ hnn_eq z hz
        _ < ⊤ := ht
    exact ofReal_integral_eq_lintegral_ofReal hint_z (hae_z_nn t)
  have houter_lint :
      (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (∫ z in Set.Ioi (0 : ℝ), h t z)) =
      ∫⁻ y : Fin n → ℝ, ENNReal.ofReal (prefixMax r y / sampleMean y) ∂π := by
    rw [htonelli]; exact lintegral_congr_ae hae_eq
  have houter_int : IntegrableOn (fun t ↦ ∫ z in Set.Ioi (0 : ℝ), h t z) (Set.Ioi (0 : ℝ)) := by
    have heq_toReal : (fun t ↦ ∫ z in Set.Ioi (0 : ℝ), h t z) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        fun t ↦ (∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (h t z)).toReal := by
      filter_upwards [hae_eq] with t ht
      rw [← ht, ENNReal.toReal_ofReal (integral_nonneg_of_ae (hae_z_nn t))]
    have hint_toReal : Integrable
        (fun t ↦ (∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (h t z)).toReal)
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      integrable_toReal_of_lintegral_ne_top
        (Measurable.lintegral_prod_right' (ENNReal.measurable_ofReal.comp hh_meas)).aemeasurable
        hfin_tot
    exact hint_toReal.congr heq_toReal.symm
  have hae_outer_nn : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      0 ≤ ∫ z in Set.Ioi (0 : ℝ), h t z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    exact integral_nonneg_of_ae (hae_z_nn t)
  refine ⟨?_, houter_int⟩
  dsimp only [π] at hf_nn hint_f hpi houter_lint
  rw [← integral_map (φ := fun ω (i : Fin n) ↦ X i ω)
    (f := fun x : Fin n → ℝ ↦ prefixMax r x / sampleMean x) hpi.aemeasurable
    ((measurable_prefixMax r).div measurable_sampleMean).aestronglyMeasurable, hpi.map_eq,
    integral_eq_lintegral_of_nonneg_ae hf_nn hint_f.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hae_outer_nn houter_int.aestronglyMeasurable]
  exact congrArg ENNReal.toReal houter_lint.symm

private theorem integral_prefixMax_div_mean_eq_Ioi {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hnonneg : ∀ᵐ x ∂ν, 0 ≤ x)
    (hmean_pos : 0 < ∫ x, x ∂ν) (hint : Integrable id ν) :
    ((∫ y : Fin n → ℝ, prefixMax r y ∂(Measure.pi fun _ : Fin n ↦ ν)) / ∫ x, x ∂ν) =
      (∫ t in Set.Ioi (0 : ℝ), (1 - (ProbabilityTheory.cdf ν t) ^ r) / ∫ x, x ∂ν) ∧
      IntegrableOn
        (fun t ↦ (1 - (ProbabilityTheory.cdf ν t) ^ r) / ∫ x, x ∂ν) (Set.Ioi (0 : ℝ)) := by
  let π := Measure.pi fun _ : Fin n ↦ ν
  have hae_nn : ∀ᵐ y ∂π, ∀ i : Fin n, 0 ≤ y i := ae_nonneg_pi hnonneg
  have hint_max : Integrable (prefixMax r) π := by
    have heq : prefixMax r =
        ((Finset.univ : Finset (Fin r)).image
          (fun i : Fin r ↦ (⟨i.1, Nat.lt_of_lt_of_le i.2 hrn⟩ : Fin n))).sup'
            (Finset.Nonempty.image ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ _) := by
      ext y; rw [prefixMax_eq_sup' (by omega) hrn, Finset.sup'_image]; rfl
    rw [heq]
    exact integrable_sup'_pi hint _ (Finset.Nonempty.image ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ _)
  have hmax_nn : 0 ≤ᵐ[π] prefixMax r := by
    filter_upwards [hae_nn] with y hy
    exact prefixMax_nonneg (by omega) hrn hy
  have hlayer : (∫ y : Fin n → ℝ, prefixMax r y ∂π) =
      ∫ t in Set.Ioi (0 : ℝ), π.real {y : Fin n → ℝ | t < prefixMax r y} :=
    hint_max.integral_eq_integral_meas_lt hmax_nn
  have hmeas_eq : ∀ t : ℝ,
      π.real {y : Fin n → ℝ | t < prefixMax r y} = 1 - (ProbabilityTheory.cdf ν t) ^ r := by
    intro t
    have hcomp : {y : Fin n → ℝ | t < prefixMax r y} = {y : Fin n → ℝ | prefixMax r y ≤ t}ᶜ := by
      ext y; simp
    have hm_le : MeasurableSet {y : Fin n → ℝ | prefixMax r y ≤ t} :=
      measurableSet_le (measurable_prefixMax r) measurable_const
    have hadd := measure_add_measure_compl (μ := π) hm_le
    rw [measure_univ] at hadd
    have hreal_add : π.real {y : Fin n → ℝ | prefixMax r y ≤ t} +
        π.real {y : Fin n → ℝ | prefixMax r y ≤ t}ᶜ = 1 := by
      have h := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add (measure_ne_top π _) (measure_ne_top π _), ENNReal.toReal_one] at h
      exact h
    rw [hcomp, eq_sub_of_add_eq' hreal_add]
    congr 1
    let emb : Fin r ↪ Fin n :=
      ⟨fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hrn⟩, fun _ _ hij ↦ Fin.ext (Fin.mk.inj hij)⟩
    have hproj := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ ν) emb
    have hpre : {y : Fin n → ℝ | prefixMax r y ≤ t} =
        (fun y : Fin n → ℝ ↦ fun i : Fin r ↦ y (emb i)) ⁻¹'
          (Set.univ.pi fun _ : Fin r ↦ Set.Iic t) := by
      ext y
      change prefixMax r y ≤ t ↔ ∀ i ∈ Set.univ, y (emb i) ∈ Set.Iic t
      rw [prefixMax_eq_sup' (by omega) hrn,
        Finset.sup'_le_iff (H := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)]
      simp only [Finset.mem_univ, forall_true_left, Set.mem_Iic]
      exact ⟨fun h i _ ↦ h i, fun h i ↦ h i (Set.mem_univ i)⟩
    rw [Measure.real, hpre,
      hproj.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic).nullMeasurableSet,
      Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ProbabilityTheory.cdf_eq_real, Measure.real]
  have hint_layer :
      IntegrableOn (fun t ↦ 1 - (ProbabilityTheory.cdf ν t) ^ r) (Set.Ioi (0 : ℝ)) := by
    have hm : Measurable (fun t ↦ 1 - (ProbabilityTheory.cdf ν t) ^ r) :=
      measurable_const.sub ((ProbabilityTheory.monotone_cdf ν).measurable.pow_const r)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    dsimp only [HasFiniteIntegral]
    have hnn_eq : ∀ t : ℝ,
        ‖1 - (ProbabilityTheory.cdf ν t) ^ r‖ₑ =
          π {y : Fin n → ℝ | t < prefixMax r y} := by
      intro t
      have hnonneg_t : 0 ≤ 1 - (ProbabilityTheory.cdf ν t) ^ r := by
        have hle1 : (ProbabilityTheory.cdf ν t) ^ r ≤ 1 :=
          pow_le_one₀ (ProbabilityTheory.cdf_nonneg ν t) (ProbabilityTheory.cdf_le_one ν t)
        linarith
      rw [Real.eNorm_of_nonneg hnonneg_t, ← hmeas_eq t, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top π _)]
    have hcongr : (∫⁻ t in Set.Ioi (0 : ℝ), ‖1 - (ProbabilityTheory.cdf ν t) ^ r‖ₑ) =
        ∫⁻ t in Set.Ioi (0 : ℝ), π {y : Fin n → ℝ | t < prefixMax r y} :=
      setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hnn_eq t
    rw [hcongr, ← lintegral_eq_lintegral_meas_lt π hmax_nn (measurable_prefixMax r).aemeasurable]
    exact (ofReal_integral_eq_lintegral_ofReal hint_max hmax_nn) ▸ ENNReal.ofReal_lt_top
  refine ⟨(div_eq_iff hmean_pos.ne').mpr ?_, hint_layer.div_const _⟩
  rw [hlayer]
  simp_rw [hmeas_eq]
  rw [integral_div, div_mul_cancel₀ _ hmean_pos.ne']

/-- **Proposition 4** (`\label{prop-main}`): for `1 \le r \le n` and an i.i.d. sample
`X_1, \ldots, X_n` from a non-negative probability law `ν` with finite positive mean, the rank
discrepancy factor `\Delta_{n,r}` admits the double-integral representation in terms of the
Laplace transform `\mathscr{L}(z)` and tilted maximum CDF `F_z(t)`. -/
theorem biasRankFactor_eq_integral_laplace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n r : ℕ} (hr0 : 1 ≤ r) (hrn : r ≤ n) {X : Fin n → Ω → ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hnonneg : ∀ᵐ x ∂ν, 0 ≤ x)
    (hmean_pos : 0 < ∫ x, x ∂ν) (hint : Integrable id ν)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) ν P) :
    biasRankFactor n r P X ν =
      ∫ t in Set.Ioi (0 : ℝ),
        ((∫ z in Set.Ioi (0 : ℝ),
          (1 - tiltedMaxCdf ν r z t) * (n : ℝ) * (laplaceTransform ν z) ^ n) -
          (1 - (ProbabilityTheory.cdf ν t) ^ r) / ∫ x, x ∂ν) := by
  obtain ⟨h1, hint1⟩ := integral_prefixMax_div_sampleMean_eq_Ioi hr0 hrn hnonneg hindep hlaw
  obtain ⟨h2, hint2⟩ := integral_prefixMax_div_mean_eq_Ioi hr0 hrn hnonneg hmean_pos hint
  rw [biasRankFactor_apply, h1, h2, ← integral_sub hint1 hint2]

end Papers.arxiv_2602_14861
