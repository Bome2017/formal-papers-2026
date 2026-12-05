module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhicheng Liu, Liuquan Yao, Guiying Yan,
   Zhiming Ma, Zechun Hu, "Reliability-Dependent Scaling Laws of Deterministic Identification
   over Binary Symmetric Channels", arXiv:2608.03282 (v1), https://arxiv.org/abs/2608.03282.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_2608_03282.Defs

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.Concentration.BoundedDifferences
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Type-II Error Support Decomposition and Binomial Concentration Regimes

Support-splitting upper bound for the off-diagonal type-II error of Hamming-shell deterministic
identification codes over the binary symmetric channel $\mathrm{BSC}(\delta)$, together with
two-sided binomial concentration estimates across the large-deviation (Hoeffding–McDiarmid),
moderate-deviation (Bennett–Bernstein), and central-limit (Berry–Esseen) scaling regimes. All
declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_03282.didTypeIIError_bscHammingShell_le_binomial_add`: support-splitting
  binomial upper bound on the type-II identification error of a Hamming-shell DID code.
- `Papers.arxiv_2608_03282.binomial_empiricalMean_tail_le_hoeffding`,
  `Papers.arxiv_2608_03282.binomial_twoSided_tail_le_hoeffding`: two-sided Hoeffding tail bounds
  for `Bin(n, p)` proved via McDiarmid bounded differences on product Bernoulli measures.
- `Papers.arxiv_2608_03282.binomial_twoSided_tail_le_bernstein`,
  `Papers.arxiv_2608_03282.binomial_moderate_deviation_bound`: non-asymptotic Bernstein binomial
  tail bound (derived from Bennett's inequality) and the asymptotic moderate-deviation bound.
- `Papers.arxiv_2608_03282.binomial_berry_esseen_twoSided_bound`: quantitative two-sided normal
  approximation bound for `Bin(n, p)` in terms of `ProbabilityTheory.gaussianQ`.

## Source correspondence

In `arXiv:2608.03282v1`:
- Section III, Proposition:
  `didTypeIIError_bscHammingShell_le_binomial_add`.
- Section III, Case 1: `binomial_empiricalMean_tail_le_hoeffding`,
  `binomial_twoSided_tail_le_hoeffding`.
- Section III, Case 2: `binomial_twoSided_tail_le_bernstein`, `binomial_moderate_deviation_bound`.
- Section III, Case 3: `binomial_berry_esseen_twoSided_bound`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2608_03282

open InformationTheory MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators unitInterval Topology

/-! ### 1. Support-Splitting Type-II Error Decomposition -/

section TypeIIDecomposition

/-- Product Bernoulli weight `p^{w_H(z)} (1 - p)^{m - w_H(z)}` of `z : Fin m → Bool`. -/
private noncomputable def bernoulliWordWeight {m : ℕ} (p : unitInterval) (z : Fin m → Bool) : ℝ :=
  (p : ℝ) ^ hammingDist (fun _ ↦ false) z * (1 - (p : ℝ)) ^ (m - hammingDist (fun _ ↦ false) z)

private lemma bernoulliWordWeight_nonneg {m : ℕ} (p : unitInterval) (z : Fin m → Bool) :
    0 ≤ bernoulliWordWeight p z :=
  mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _)

private lemma sum_bernoulliWordWeight_hammingSphere {m : ℕ} (p : unitInterval) (k : ℕ) :
    ∑ z ∈ TauCeti.hammingSphere (fun _ : Fin m ↦ false) k, bernoulliWordWeight p z =
      Bin(m, p).real {k} := by
  have hconst : ∀ z ∈ TauCeti.hammingSphere (fun _ : Fin m ↦ false) k,
      bernoulliWordWeight p z = (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) := fun z hz ↦ by
    dsimp only [bernoulliWordWeight]; rw [TauCeti.mem_hammingSphere.mp hz]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, TauCeti.card_hammingSphere,
    TauCeti.hammingSphereVolume_def, Fintype.card_bool, Fintype.card_fin]
  simp only [Nat.add_one_sub_one, one_pow, mul_one, binomial_real_singleton]; ring

private lemma sum_bernoulliWordWeight_pred {m : ℕ} (p : unitInterval)
    (q : ℕ → Prop) [DecidablePred q] :
    (∑ z : Fin m → Bool,
      if q (hammingDist (fun _ ↦ false) z) then bernoulliWordWeight p z else 0) =
      Bin(m, p).real {k : ℕ | q k} := by
  classical
  have huniv : (Finset.univ : Finset (Fin m → Bool)) =
      (Finset.range (m + 1)).biUnion (TauCeti.hammingSphere (fun _ : Fin m ↦ false)) := by
    ext z; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range,
      TauCeti.mem_hammingSphere, true_iff]
    exact ⟨hammingDist (fun _ ↦ false) z, Nat.lt_succ_of_le (by
      simpa [Fintype.card_fin] using hammingDist_le_card_fintype (x := fun _ ↦ false) (y := z)),
      rfl⟩
  have hpart : (∑ z : Fin m → Bool,
      if q (hammingDist (fun _ ↦ false) z) then bernoulliWordWeight p z else 0) =
      ∑ k ∈ Finset.range (m + 1), if q k then Bin(m, p).real {k} else 0 := by
    rw [huniv, Finset.sum_biUnion (TauCeti.pairwiseDisjoint_hammingSphere _ _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← sum_bernoulliWordWeight_hammingSphere]; split_ifs with hk
    · exact Finset.sum_congr rfl fun z hz ↦ by
        rw [TauCeti.mem_hammingSphere.mp hz, ite_eq_left_iff.mpr fun h ↦ False.elim (h hk)]
    · exact Finset.sum_eq_zero fun z hz ↦ by
        rw [TauCeti.mem_hammingSphere.mp hz, ite_eq_right_iff.mpr fun h ↦ False.elim (hk h)]
  rw [hpart]
  have hae : ∀ k : ℕ, m < k → Bin(m, p).real {k} = 0 := fun k hk ↦ by
    rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt hk]; simp
  let tailSet : Set ℕ := {k : ℕ | m < k}
  have hzero_union : Bin(m, p) (⋃ k ∈ tailSet, ({k} : Set ℕ)) = 0 :=
    (measure_biUnion_null_iff (Set.to_countable tailSet)).mpr fun k hk ↦
      (measureReal_eq_zero_iff (μ := Bin(m, p)) (s := {k})).mp (hae k hk)
  have hnull : Bin(m, p).real ({k : ℕ | q k} \ ↑(Finset.range (m + 1))) = 0 := by
    rw [measureReal_eq_zero_iff]
    refine measure_mono_null (fun k hk ↦ ?_) hzero_union
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range, not_lt] at hk
    exact Set.mem_iUnion₂.mpr ⟨k, Nat.succ_le_iff.mp hk.2, Set.mem_singleton k⟩
  have huni : {k : ℕ | q k} = ({k : ℕ | q k} ∩ ↑(Finset.range (m + 1))) ∪
      ({k : ℕ | q k} \ ↑(Finset.range (m + 1))) := by
    ext k; by_cases hk : k ∈ Finset.range (m + 1) <;> simp
  have hdisj2 : Disjoint ({k : ℕ | q k} ∩ ↑(Finset.range (m + 1)))
      ({k : ℕ | q k} \ ↑(Finset.range (m + 1))) :=
    Set.disjoint_left.mpr fun _ hk1 hk2 ↦ hk2.2 hk1.2
  have hsplit : {k : ℕ | q k} ∩ ↑(Finset.range (m + 1)) =
      ↑((Finset.range (m + 1)).filter q) := by ext k; simp [and_comm]
  symm
  rw [huni, measureReal_union hdisj2 .of_discrete, hnull, add_zero, hsplit,
    ← @Finset.biUnion_singleton_eq_self ℕ ((Finset.range (m + 1)).filter q), Finset.coe_biUnion]
  simp only [Finset.coe_singleton, Finset.mem_coe]
  rw [measureReal_biUnion_finset (s := (Finset.range (m + 1)).filter q)
      (f := fun k : ℕ ↦ ({k} : Set ℕ))
      (fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab) (fun _ _ ↦ .of_discrete),
    Finset.sum_filter]

private lemma sum_bernoulliWordWeight_univ {m : ℕ} (p : unitInterval) :
    ∑ z : Fin m → Bool, bernoulliWordWeight p z = 1 := by
  simpa using sum_bernoulliWordWeight_pred (m := m) p (fun _ : ℕ ↦ True)

/-- Bijection splitting `y : Fin n → Bool` along `S` and `Sᶜ`, negating coordinates on `S`. -/
private def supportSplitEquiv {n m₁ m₂ : ℕ} (S : Finset (Fin n))
    (eSc : Fin m₁ ≃ ↥Sᶜ) (eS : Fin m₂ ≃ ↥S) :
    (Fin n → Bool) ≃ (Fin m₁ → Bool) × (Fin m₂ → Bool) where
  toFun y := (fun a ↦ y (eSc a).1, fun b ↦ !(y (eS b).1))
  invFun uv t :=
    if ht : t ∈ S then !(uv.2 (eS.symm ⟨t, ht⟩))
    else uv.1 (eSc.symm ⟨t, Finset.mem_compl.mpr ht⟩)
  left_inv y := by ext t; by_cases ht : t ∈ S <;> simp [ht]
  right_inv := fun ⟨u, v⟩ ↦ by
    ext a
    · simp [Finset.mem_compl.mp (eSc a).2]
    · simp [(eS a).2]

private lemma supportSplitEquiv_symm_of_mem {n m₁ m₂ : ℕ} (S : Finset (Fin n))
    (eSc : Fin m₁ ≃ ↥Sᶜ) (eS : Fin m₂ ≃ ↥S) (uv : (Fin m₁ → Bool) × (Fin m₂ → Bool))
    {t : Fin n} (ht : t ∈ S) :
    (supportSplitEquiv S eSc eS).symm uv t = !(uv.2 (eS.symm ⟨t, ht⟩)) := by
  simp [supportSplitEquiv, ht]

private lemma supportSplitEquiv_symm_of_notMem {n m₁ m₂ : ℕ} (S : Finset (Fin n))
    (eSc : Fin m₁ ≃ ↥Sᶜ) (eS : Fin m₂ ≃ ↥S) (uv : (Fin m₁ → Bool) × (Fin m₂ → Bool))
    {t : Fin n} (ht : t ∉ S) :
    (supportSplitEquiv S eSc eS).symm uv t =
      uv.1 (eSc.symm ⟨t, Finset.mem_compl.mpr ht⟩) := by
  simp [supportSplitEquiv, ht]

private lemma card_filter_compl_supportSplitEquiv {n m₁ m₂ : ℕ} (S : Finset (Fin n))
    (eSc : Fin m₁ ≃ ↥Sᶜ) (eS : Fin m₂ ≃ ↥S) (uv : (Fin m₁ → Bool) × (Fin m₂ → Bool)) :
    (Sᶜ.filter fun t ↦ false ≠ (supportSplitEquiv S eSc eS).symm uv t).card =
      hammingDist (fun _ ↦ false) uv.1 := by
  rw [hammingDist]
  refine Finset.card_bij (fun t ht ↦ eSc.symm ⟨t, (Finset.mem_filter.mp ht).1⟩)
    (fun t ht ↦ ?_) (fun _ _ _ _ heq ↦ ?_) (fun a ha ↦ ?_)
  · obtain ⟨htSc, hne⟩ := Finset.mem_filter.mp ht
    have hy := supportSplitEquiv_symm_of_notMem S eSc eS uv (Finset.mem_compl.mp htSc)
    exact Finset.mem_filter.mpr ⟨mem_univ _, hy ▸ hne⟩
  · simpa using congrArg Subtype.val (congrArg eSc heq)
  · refine ⟨(eSc a).1, ?_, by simp⟩
    have htSc : (eSc a).1 ∈ Sᶜ := (eSc a).2
    have hy : (supportSplitEquiv S eSc eS).symm uv (eSc a).1 = uv.1 a := by
      simpa using supportSplitEquiv_symm_of_notMem S eSc eS uv (Finset.mem_compl.mp htSc)
    exact Finset.mem_filter.mpr ⟨htSc, hy.symm ▸ (Finset.mem_filter.mp ha).2⟩

private lemma card_filter_support_supportSplitEquiv {n m₁ m₂ : ℕ} (S : Finset (Fin n))
    (eSc : Fin m₁ ≃ ↥Sᶜ) (eS : Fin m₂ ≃ ↥S) (uv : (Fin m₁ → Bool) × (Fin m₂ → Bool)) :
    (S.filter fun t ↦ (supportSplitEquiv S eSc eS).symm uv t = false).card =
      hammingDist (fun _ ↦ false) uv.2 := by
  rw [hammingDist]
  refine Finset.card_bij (fun t ht ↦ eS.symm ⟨t, (Finset.mem_filter.mp ht).1⟩)
    (fun t ht ↦ ?_) (fun _ _ _ _ heq ↦ ?_) (fun b hb ↦ ?_)
  · obtain ⟨htS, hfls⟩ := Finset.mem_filter.mp ht
    rw [supportSplitEquiv_symm_of_mem S eSc eS uv htS] at hfls
    refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
    cases huv : uv.2 (eS.symm ⟨t, htS⟩) <;> simp_all
  · simpa using congrArg Subtype.val (congrArg eS heq)
  · refine ⟨(eS b).1, ?_, by simp⟩
    have htS : (eS b).1 ∈ S := (eS b).2
    have hy : (supportSplitEquiv S eSc eS).symm uv (eS b).1 = !(uv.2 b) := by
      simpa using supportSplitEquiv_symm_of_mem S eSc eS uv htS
    have hb_ne := (Finset.mem_filter.mp hb).2
    refine Finset.mem_filter.mpr ⟨htS, ?_⟩
    rw [hy]; cases huv : uv.2 b <;> simp_all

private lemma hammingDist_eq_add_of_supportSplitEquiv {n m₁ m₂ : ℕ} (w : Fin n → Bool)
    (S : Finset (Fin n)) (hw : ∀ t : Fin n, t ∈ S ↔ w t = true)
    (eSc : Fin m₁ ≃ ↥Sᶜ) (eS : Fin m₂ ≃ ↥S) (uv : (Fin m₁ → Bool) × (Fin m₂ → Bool)) :
    hammingDist w ((supportSplitEquiv S eSc eS).symm uv) =
      hammingDist (fun _ ↦ false) uv.1 + hammingDist (fun _ ↦ false) uv.2 := by
  let y := (supportSplitEquiv S eSc eS).symm uv
  have hsplit : (Finset.univ.filter fun t : Fin n ↦ w t ≠ y t).card =
      (Sᶜ.filter fun t ↦ w t ≠ y t).card + (S.filter fun t ↦ w t ≠ y t).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_compl_left)]
    congr 1; ext t; by_cases ht : t ∈ S <;> simp [ht]
  have h1_eq : (Sᶜ.filter fun t ↦ w t ≠ y t) = Sᶜ.filter fun t ↦ false ≠ y t := by
    ext t; simp only [Finset.mem_filter]
    exact and_congr_right fun htSc ↦ by
      rw [Bool.eq_false_iff.mpr (mt (hw t).mpr (Finset.mem_compl.mp htSc))]
  have h2_eq : (S.filter fun t ↦ w t ≠ y t) = S.filter fun t ↦ y t = false := by
    ext t; simp only [Finset.mem_filter]
    refine and_congr_right fun htS ↦ ?_
    rw [(hw t).mp htS]; cases y t <;> simp
  have h1 := (congrArg Finset.card h1_eq).trans (card_filter_compl_supportSplitEquiv S eSc eS uv)
  have h2 := (congrArg Finset.card h2_eq).trans (card_filter_support_supportSplitEquiv S eSc eS uv)
  simpa only [hammingDist, y] using hsplit.trans (congrArg₂ (· + ·) h1 h2)

private lemma hammingWeight_eq_of_supportSplitEquiv {n m₁ m₂ : ℕ} (S : Finset (Fin n))
    (hS : S.card = m₂) (eSc : Fin m₁ ≃ ↥Sᶜ) (eS : Fin m₂ ≃ ↥S)
    (uv : (Fin m₁ → Bool) × (Fin m₂ → Bool)) :
    hammingDist (fun _ ↦ false) ((supportSplitEquiv S eSc eS).symm uv) =
      hammingDist (fun _ ↦ false) uv.1 + (m₂ - hammingDist (fun _ ↦ false) uv.2) := by
  let y := (supportSplitEquiv S eSc eS).symm uv
  have hsplit : (Finset.univ.filter fun t : Fin n ↦ false ≠ y t).card =
      (Sᶜ.filter fun t ↦ false ≠ y t).card + (S.filter fun t ↦ false ≠ y t).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_compl_left)]
    congr 1; ext t; by_cases ht : t ∈ S <;> simp [ht]
  have h1 := card_filter_compl_supportSplitEquiv S eSc eS uv
  have h2_fls : (S.filter fun t ↦ y t = false).card = hammingDist (fun _ ↦ false) uv.2 :=
    card_filter_support_supportSplitEquiv S eSc eS uv
  have hsum : (S.filter fun t ↦ false ≠ y t).card +
      (S.filter fun t ↦ y t = false).card = m₂ := by
    rw [← Finset.card_union_of_disjoint]
    · rw [← hS]; congr 1; ext t; simp only [Finset.mem_union, Finset.mem_filter]
      cases y t <;> simp
    · exact Finset.disjoint_left.mpr fun _ h1' h2' ↦
        (Finset.mem_filter.mp h1').2 (Finset.mem_filter.mp h2').2.symm
  have h2 : (S.filter fun t ↦ false ≠ y t).card = m₂ - hammingDist (fun _ ↦ false) uv.2 := by omega
  simpa only [hammingDist, y] using hsplit.trans (congrArg₂ (· + ·) h1 h2)

private lemma toReal_bscOutputPMF_supportSplitEquiv (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {n d : ℕ} (hd : d ≤ n) (S : Finset (Fin n)) (hS : S.card = d)
    (eSc : Fin (n - d) ≃ ↥Sᶜ) (eS : Fin d ≃ ↥S) (uv : (Fin (n - d) → Bool) × (Fin d → Bool)) :
    (bscOutputPMF δ hδ0 hδ1 (fun _ ↦ false) ((supportSplitEquiv S eSc eS).symm uv)).toReal =
      bernoulliWordWeight (bscUnitInterval δ hδ0 hδ1) uv.1 *
        bernoulliWordWeight (unitInterval.symm (bscUnitInterval δ hδ0 hδ1)) uv.2 := by
  rw [toReal_bscOutputPMF_apply, hammingWeight_eq_of_supportSplitEquiv S hS eSc eS uv]
  dsimp only [bernoulliWordWeight]
  simp only [unitInterval.coe_symm_eq, coe_bscUnitInterval, sub_sub_cancel]
  have hk1 : hammingDist (fun _ ↦ false) uv.1 ≤ n - d := by
    simpa [Fintype.card_fin] using hammingDist_le_card_fintype (x := fun _ ↦ false) (y := uv.1)
  have hk2 : hammingDist (fun _ ↦ false) uv.2 ≤ d := by
    simpa [Fintype.card_fin] using hammingDist_le_card_fintype (x := fun _ ↦ false) (y := uv.2)
  have hsub : n - (hammingDist (fun _ ↦ false) uv.1 + (d - hammingDist (fun _ ↦ false) uv.2)) =
      (n - d - hammingDist (fun _ ↦ false) uv.1) + hammingDist (fun _ ↦ false) uv.2 := by omega
  rw [hsub, pow_add, pow_add]; ring

private lemma shell_event_subset_union {n d k m : ℕ} (hd : d ≤ n) {δ r : ℝ}
    (hshell : |((k + m : ℕ) : ℝ) - (n : ℝ) * δ| ≤ r) :
    r ≤ |(k : ℝ) - ((n - d : ℕ) : ℝ) * δ| ∨
      (m : ℝ) - (d : ℝ) * (1 - δ) ≤ 2 * r - (1 - 2 * δ) * (d : ℝ) := by
  rcases le_or_gt r |(k : ℝ) - ((n - d : ℕ) : ℝ) * δ| with hge | hlt
  · exact Or.inl hge
  · right
    have hlow : -r < (k : ℝ) - ((n - d : ℕ) : ℝ) * δ := (abs_lt.mp hlt).1
    have hup : ((k + m : ℕ) : ℝ) - (n : ℝ) * δ ≤ r := (abs_le.mp hshell).2
    rw [Nat.cast_sub hd] at hlow; rw [Nat.cast_add] at hup
    have hid : ((k : ℝ) + (m : ℝ)) - (n : ℝ) * δ =
        ((k : ℝ) - ((n : ℝ) - (d : ℝ)) * δ) + ((m : ℝ) - (d : ℝ) * (1 - δ)) +
          (1 - 2 * δ) * (d : ℝ) := by ring
    linarith

/-- Support-splitting binomial upper bound on the type-II identification error of any `DIDCode`
over `BSC(δ)` whose `i`-th decoding region is the Hamming shell `bscHammingShell δ r (codewords i)`:
decomposing channel noise into coordinates outside and inside the difference support of weight
`d = hammingDist (C.codewords i) (C.codewords j)` bounds `didTypeIIError` by a `Bin(n - d, δ)`
concentration tail plus a `Bin(d, 1 - δ)` lower fluctuation tail. -/
theorem didTypeIIError_bscHammingShell_le_binomial_add (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {n N : ℕ} (C : DIDCode Bool Bool n N) {r : ℝ} (i j : Fin N)
    (hreg : C.regions i = bscHammingShell δ r (C.codewords i)) :
    let d := hammingDist (C.codewords i) (C.codewords j)
    didTypeIIError (bsc δ hδ0 hδ1) C i j ≤
      Bin(n - d, bscUnitInterval δ hδ0 hδ1).real
        {k : ℕ | r ≤ |(k : ℝ) - ((n - d : ℕ) : ℝ) * δ|} +
      Bin(d, unitInterval.symm (bscUnitInterval δ hδ0 hδ1)).real
        {k : ℕ | (k : ℝ) - (d : ℝ) * (1 - δ) ≤ 2 * r - (1 - 2 * δ) * (d : ℝ)} := by
  classical
  intro d
  have hshift_eq : didTypeIIError (bsc δ hδ0 hδ1) C i j =
      didTypeIIError (bsc δ hδ0 hδ1)
        ⟨C.codewords, fun k ↦ bscHammingShell δ r (C.codewords k)⟩ i j := by
    simp only [didTypeIIError_def, hreg]
  rw [hshift_eq, didTypeIIError_bscHammingShell_eq_shift]
  let w : Fin n → Bool := boolWordXor (C.codewords i) (C.codewords j)
  let S : Finset (Fin n) := Finset.univ.filter (fun t ↦ w t = true)
  have hw_mem : ∀ t : Fin n, t ∈ S ↔ w t = true := fun t ↦ by simp [S]
  have hS : S.card = d := by
    dsimp only [S, w, d, hammingDist]
    refine congrArg Finset.card (Finset.ext fun t ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, boolWordXor_apply]
    cases hi : C.codewords i t <;> cases hj : C.codewords j t <;> simp [hi, hj]
  have hd_le : d ≤ n := by rw [← hS]; simpa [Fintype.card_fin] using S.card_le_univ
  have hSc : Sᶜ.card = n - d := by rw [Finset.card_compl, Fintype.card_fin, hS]
  let eSc : Fin (n - d) ≃ ↥Sᶜ := (Sᶜ.equivFin.trans (finCongr hSc)).symm
  let eS : Fin d ≃ ↥S := (S.equivFin.trans (finCongr hS)).symm
  let Φ := supportSplitEquiv S eSc eS
  rw [← Equiv.sum_comp Φ.symm]
  let p₁ : unitInterval := bscUnitInterval δ hδ0 hδ1
  let p₂ : unitInterval := unitInterval.symm p₁
  let A : ℕ → Prop := fun k ↦ r ≤ |(k : ℝ) - ((n - d : ℕ) : ℝ) * δ|
  let B : ℕ → Prop := fun m ↦ (m : ℝ) - (d : ℝ) * (1 - δ) ≤ 2 * r - (1 - 2 * δ) * (d : ℝ)
  have hpoint : ∀ uv : (Fin (n - d) → Bool) × (Fin d → Bool),
      (if |(hammingDist w (Φ.symm uv) : ℝ) - (n : ℝ) * δ| ≤ r
        then (bscOutputPMF δ hδ0 hδ1 (fun _ ↦ false) (Φ.symm uv)).toReal else 0) ≤
      (if A (hammingDist (fun _ ↦ false) uv.1) then bernoulliWordWeight p₁ uv.1 else 0) *
        bernoulliWordWeight p₂ uv.2 +
      bernoulliWordWeight p₁ uv.1 *
        (if B (hammingDist (fun _ ↦ false) uv.2) then bernoulliWordWeight p₂ uv.2 else 0) := by
    intro uv
    have hw1 : 0 ≤ bernoulliWordWeight p₁ uv.1 := bernoulliWordWeight_nonneg p₁ uv.1
    have hw2 : 0 ≤ bernoulliWordWeight p₂ uv.2 := bernoulliWordWeight_nonneg p₂ uv.2
    rw [hammingDist_eq_add_of_supportSplitEquiv w S hw_mem eSc eS uv,
      toReal_bscOutputPMF_supportSplitEquiv δ hδ0 hδ1 hd_le S hS eSc eS uv]
    split_ifs with hshell hA hB hB <;>
      first
      | positivity
      | linarith [mul_nonneg hw1 hw2]
      | exact False.elim ((shell_event_subset_union hd_le hshell).elim hA hB)
  refine (Finset.sum_le_sum fun uv _ ↦ hpoint uv).trans_eq ?_
  rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  rw [sum_bernoulliWordWeight_pred p₁ A, sum_bernoulliWordWeight_pred p₂ B,
    sum_bernoulliWordWeight_univ p₁, sum_bernoulliWordWeight_univ p₂, mul_one, one_mul]

/-- Monotonicity bridge bounding a one-sided lower binomial tail `{k | (k : ℝ) - m * p ≤ -s}` by
the two-sided binomial tail `{k | s ≤ |(k : ℝ) - m * p|}`. -/
theorem binomial_lower_tail_le_twoSided_tail (m : ℕ) (p : unitInterval) (s : ℝ) :
    Bin(m, p).real {k : ℕ | (k : ℝ) - (m : ℝ) * (p : ℝ) ≤ -s} ≤
      Bin(m, p).real {k : ℕ | s ≤ |(k : ℝ) - (m : ℝ) * (p : ℝ)|} := by
  refine measureReal_mono fun k hk ↦ ?_
  simp only [Set.mem_ofPred_eq] at hk ⊢
  exact (by linarith : s ≤ -((k : ℝ) - (m : ℝ) * (p : ℝ))).trans (neg_le_abs _)

/-- Monotonicity bridge bounding the strict two-sided binomial tail `{k | r < |k - n * p|}` by
the non-strict tail `{k | r ≤ |k - n * p|}`. -/
theorem binomial_strict_tail_le_twoSided_tail (n : ℕ) (p : unitInterval) (r : ℝ) :
    Bin(n, p).real {k : ℕ | r < |(k : ℝ) - (n : ℝ) * (p : ℝ)|} ≤
      Bin(n, p).real {k : ℕ | r ≤ |(k : ℝ) - (n : ℝ) * (p : ℝ)|} :=
  measureReal_mono fun _ hk ↦ le_of_lt (by simpa using hk)

end TypeIIDecomposition

/-! ### 2. Product Bernoulli Representation and Large-Deviation (Hoeffding) Bound -/

section HoeffdingConcentration

/-- Indicator projection `t ↦ if t = 1 then 1 else 0` mapping `Ber((1 : ℝ), 0, p)` to
`Ber((1 : ℕ), 0, p)`. -/
private noncomputable def realBernoulliToNat (t : ℝ) : ℕ :=
  if t = 1 then 1 else 0

private lemma measurable_realBernoulliToNat : Measurable realBernoulliToNat := by
  unfold realBernoulliToNat
  exact Measurable.ite (measurableSet_singleton (1 : ℝ)) measurable_const measurable_const

private lemma hasLaw_realBernoulliToNat (p : unitInterval) :
    HasLaw realBernoulliToNat Ber((1 : ℕ), 0, p) Ber((1 : ℝ), 0, p) := by
  refine ⟨measurable_realBernoulliToNat.aemeasurable, ?_⟩
  have h1 : realBernoulliToNat 1 = 1 := by simp [realBernoulliToNat]
  have h0 : realBernoulliToNat 0 = 0 := by simp [realBernoulliToNat]
  simpa only [h1, h0] using map_bernoulliMeasure' (1 : ℝ) 0 measurable_realBernoulliToNat p

private lemma measurable_sum_pi_realBernoulliToNat (n : ℕ) :
    Measurable (fun x : Fin n → ℝ ↦ ∑ i : Fin n, realBernoulliToNat (x i)) :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_realBernoulliToNat.comp (measurable_pi_apply i)

private lemma hasLaw_sum_pi_bernoulliMeasure (n : ℕ) (p : unitInterval) :
    HasLaw (fun x : Fin n → ℝ ↦ ∑ i : Fin n, realBernoulliToNat (x i)) Bin(n, p)
      (Measure.pi fun _ : Fin n ↦ bernoulliMeasure (1 : ℝ) 0 p) := by
  let μ : Fin n → Measure ℝ := fun _ ↦ bernoulliMeasure (1 : ℝ) 0 p
  let Y : Fin n → (Fin n → ℝ) → ℕ := fun i x ↦ realBernoulliToNat (x i)
  have hind : iIndepFun Y (Measure.pi μ) :=
    (iIndepFun_pi (μ := μ) fun _ ↦ aemeasurable_id).comp
      (fun _ ↦ realBernoulliToNat) (fun _ ↦ measurable_realBernoulliToNat)
  have hlaw : ∀ i : Fin n, HasLaw (Y i) Ber((1 : ℕ), 0, p) (Measure.pi μ) := fun i ↦ by
    simpa only [Y, Function.comp_def] using
      (hasLaw_realBernoulliToNat p).comp (measurePreserving_eval μ i).hasLaw
  simpa only [Fintype.card_fin, Y] using
    TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind hlaw

/-- Empirical-mean Hoeffding concentration bound for `Bin(n, p)`: for `1 ≤ n` and `0 ≤ a`,
`Bin(n, p).real {k | a ≤ |(k : ℝ) / n - p|} ≤ 2 * exp (-2 * n * a ^ 2)`. -/
theorem binomial_empiricalMean_tail_le_hoeffding {n : ℕ} (hn : 1 ≤ n) (p : unitInterval)
    {a : ℝ} (ha : 0 ≤ a) :
    Bin(n, p).real {k : ℕ | a ≤ |(k : ℝ) / (n : ℝ) - (p : ℝ)|} ≤
      2 * Real.exp (-2 * (n : ℝ) * a ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let μ : Fin n → Measure ℝ := fun _ ↦ bernoulliMeasure (1 : ℝ) 0 p
  let g : ℝ → ℝ := fun t ↦ (realBernoulliToNat t : ℝ) / (n : ℝ)
  let f : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i : Fin n, g (x i)
  have hf_meas : Measurable f := Finset.measurable_sum Finset.univ fun i _ ↦
    ((Measurable.of_discrete.comp measurable_realBernoulliToNat).div_const (n : ℝ)).comp
      (measurable_pi_apply i)
  have hg_osc : ∀ (i : Fin n) (u v : ℝ), |g u - g v| ≤ 1 / (n : ℝ) := fun _ u v ↦ by
    dsimp only [g, realBernoulliToNat]; rw [← sub_div, abs_div, abs_of_pos hn_pos]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le; split_ifs <;> norm_num
  have hbd := hasBoundedDifferences_sum_coord hg_osc
  have hlaw_nat := hasLaw_sum_pi_bernoulliMeasure n p
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hlaw_sum : HasLaw (fun x : Fin n → ℝ ↦ ∑ i : Fin n, (realBernoulliToNat (x i) : ℝ))
      Bin(ℝ, n, p) (Measure.pi μ) := by
    simpa only [Function.comp_def, Nat.cast_sum] using hcast.comp hlaw_nat
  have hf_eq : ∀ x : Fin n → ℝ,
      f x = ((∑ i : Fin n, realBernoulliToNat (x i) : ℕ) : ℝ) / (n : ℝ) := fun x ↦ by
    dsimp only [f, g]; rw [← Finset.sum_div, Nat.cast_sum]
  have hint_f : ∫ y, f y ∂Measure.pi μ = (p : ℝ) := by
    have h1 : f = fun y ↦ (∑ i : Fin n, (realBernoulliToNat (y i) : ℝ)) / (n : ℝ) := by
      ext y; rw [hf_eq, Nat.cast_sum]
    rw [h1, integral_div, integral_of_hasLaw_binomial hlaw_sum]
    exact mul_div_cancel_right₀ (p : ℝ) hn_pos.ne'
  have hmeas_eq : Bin(n, p).real {k : ℕ | a ≤ |(k : ℝ) / (n : ℝ) - (p : ℝ)|} =
      (Measure.pi μ).real {x : Fin n → ℝ | a ≤ |f x - ∫ y, f y ∂Measure.pi μ|} := by
    rw [← hlaw_nat.map_eq,
      map_measureReal_apply (measurable_sum_pi_realBernoulliToNat n) .of_discrete, hint_f]
    congr 1; ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hf_eq]
  have hsum_c : (∑ _i : Fin n, (1 / (n : ℝ)) ^ 2) = 1 / (n : ℝ) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne']
  rw [hmeas_eq]
  refine (hbd.measureReal_abs_sub_integral_ge_le μ hf_meas ha).trans_eq ?_
  rw [hsum_c]; congr 2; field_simp [hn_pos.ne']

/-- Two-sided Hoeffding concentration inequality for `Bin(n, p)`: for `1 ≤ n` and `0 ≤ ε`,
`Bin(n, p).real {k : ℕ | ε ≤ |(k : ℝ) - n * p|} ≤ 2 * exp (-2 * ε ^ 2 / n)`, proved from
`ProbabilityTheory.HasBoundedDifferences.measureReal_abs_sub_integral_ge_le` on the product
Bernoulli space `Measure.pi (fun _ : Fin n ↦ bernoulliMeasure (1 : ℝ) 0 p)`. -/
theorem binomial_twoSided_tail_le_hoeffding {n : ℕ} (hn : 1 ≤ n) (p : unitInterval)
    {ε : ℝ} (hε : 0 ≤ ε) :
    Bin(n, p).real {k : ℕ | ε ≤ |(k : ℝ) - (n : ℝ) * (p : ℝ)|} ≤
      2 * Real.exp (-2 * ε ^ 2 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hset : {k : ℕ | ε ≤ |(k : ℝ) - (n : ℝ) * (p : ℝ)|} =
      {k : ℕ | ε / (n : ℝ) ≤ |(k : ℝ) / (n : ℝ) - (p : ℝ)|} := by
    ext k; simp only [Set.mem_ofPred_eq]
    have hdiv : (k : ℝ) / (n : ℝ) - (p : ℝ) = ((k : ℝ) - (n : ℝ) * (p : ℝ)) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rw [hdiv, abs_div, abs_of_pos hn_pos, div_le_div_iff_of_pos_right hn_pos]
  rw [hset]
  refine (binomial_empiricalMean_tail_le_hoeffding hn p (div_nonneg hε hn_pos.le)).trans_eq ?_
  congr 2; field_simp [hn_pos.ne']

end HoeffdingConcentration

/-! ### 3. Bennett, Bernstein, and Moderate-Deviation Bounds -/

section ModerateDeviation

private lemma binomial_twoSided_tail_le_bennett (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    Bin(n, p).real {k : ℕ | t ≤ |(k : ℝ) - (n : ℝ) * (p : ℝ)|} ≤
      2 * Real.exp (-((n : ℝ) * ((p : ℝ) * (1 - (p : ℝ)))) *
        bennettRate (t / ((n : ℝ) * ((p : ℝ) * (1 - (p : ℝ)))))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ_pos : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
  let μ : Fin n → Measure ℝ := fun _ ↦ bernoulliMeasure (1 : ℝ) 0 p
  let P : Measure (Fin n → ℝ) := Measure.pi μ
  let X : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦ (realBernoulliToNat (x i) : ℝ) - (p : ℝ)
  have hind : iIndepFun X P :=
    (iIndepFun_pi (μ := μ) fun _ ↦ aemeasurable_id).comp
      (fun _ u ↦ (realBernoulliToNat u : ℝ) - (p : ℝ))
      (fun _ ↦ (Measurable.of_discrete.comp measurable_realBernoulliToNat).sub_const (p : ℝ))
  have hlaw_coord : ∀ i : Fin n,
      HasLaw (fun x : Fin n → ℝ ↦ (realBernoulliToNat (x i) : ℝ)) Ber((1 : ℝ), 0, p) P := fun i ↦ by
    have hnat : HasLaw (fun x : Fin n → ℝ ↦ realBernoulliToNat (x i)) Ber((1 : ℕ), 0, p) P := by
      simpa only [Function.comp_def] using
        (hasLaw_realBernoulliToNat p).comp (measurePreserving_eval μ i).hasLaw
    simpa only [Function.comp_def] using
      (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure p).comp hnat
  have hX_meas : ∀ i ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (X i) P := fun i _ ↦
    (hlaw_coord i).aemeasurable.sub_const (p : ℝ)
  have hX_int : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ ↦ (realBernoulliToNat (x i) : ℝ)) P :=
    fun i ↦ Integrable.of_bound (hlaw_coord i).aemeasurable.aestronglyMeasurable 1 <|
      Filter.Eventually.of_forall fun x ↦ by dsimp only [realBernoulliToNat]; split_ifs <;> norm_num
  have hmean : ∀ i ∈ (Finset.univ : Finset (Fin n)), P[X i] = 0 := fun i _ ↦ by
    dsimp only [X]; rw [integral_sub (hX_int i) (integrable_const (p : ℝ)),
      TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hlaw_coord i),
      integral_const, probReal_univ, one_smul, sub_self]
  have hb_ae : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ x ∂P, |X i x| ≤ (1 : ℝ) := fun i _ ↦
    Filter.Eventually.of_forall fun x ↦ by
      dsimp only [X, realBernoulliToNat]; have hp_le := p.2.2; have hp_ge := p.2.1
      split_ifs
      · rw [Nat.cast_one, abs_of_nonneg (by linarith)]; linarith
      · rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hp_ge]; exact hp_le
  have hvar_coord : ∀ i : Fin n, ∫ x, X i x ^ 2 ∂P = (p : ℝ) * (1 - (p : ℝ)) := fun i ↦ by
    have hvar_i := variance_eq_integral (hlaw_coord i).aemeasurable
    rw [TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure (hlaw_coord i),
      TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hlaw_coord i)] at hvar_i
    exact hvar_i.symm
  have hsum_var : (∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ x, X i x ^ 2 ∂P) =
      (n : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) := by
    simp_rw [hvar_coord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hv_pos : 0 < ∑ i ∈ (Finset.univ : Finset (Fin n)), ∫ x, X i x ^ 2 ∂P :=
    hsum_var ▸ mul_pos hn_pos hσ_pos
  have hlaw_nat := hasLaw_sum_pi_bernoulliMeasure n p
  have hmeas_eq : Bin(n, p).real {k : ℕ | t ≤ |(k : ℝ) - (n : ℝ) * (p : ℝ)|} =
      P.real {x : Fin n → ℝ | t ≤ |∑ i ∈ (Finset.univ : Finset (Fin n)), X i x|} := by
    rw [← hlaw_nat.map_eq,
      map_measureReal_apply (measurable_sum_pi_realBernoulliToNat n) .of_discrete]
    congr 1; ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, X, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_sum]
  rw [hmeas_eq]
  refine (hind.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate hX_meas hmean hb_ae
    zero_lt_one hv_pos ht).trans_eq ?_
  rw [hsum_var, one_pow, div_one, one_mul]

/-- Non-asymptotic two-sided Bernstein concentration bound for `Bin(n, p)` (`1 ≤ n`, `0 < p < 1`,
`0 ≤ t`), proved by combining Bennett's inequality with
`ProbabilityTheory.exp_neg_bennettRate_le_exp_neg_bernstein`. -/
theorem binomial_twoSided_tail_le_bernstein (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    Bin(n, p).real {k : ℕ | t ≤ |(k : ℝ) - (n : ℝ) * (p : ℝ)|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ((n : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) + t / 3))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ_pos : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
  have hcmp := exp_neg_bennettRate_le_exp_neg_bernstein zero_lt_one (mul_pos hn_pos hσ_pos) ht
  simp only [one_pow, div_one, one_mul] at hcmp
  exact (binomial_twoSided_tail_le_bennett p hp0 hp1 hn ht).trans
    (mul_le_mul_of_nonneg_left hcmp zero_le_two)

/-- Moderate-deviation upper tail bound for `Bin(n, p)`: for `0 < p < 1`, `0 < a`, `0 < ε`, and any
scale sequence `b : ℕ → ℝ` satisfying `b n / n → 0` and `b n / √n → +∞`, eventually for all `n` in
`Filter.atTop`,
`Bin(n, p).real {k | a * b n ≤ |(k : ℝ) - n * p|} ≤
  2 * exp (-(a ^ 2 / (2 * (p * (1 - p))) - ε) * (b n ^ 2 / n))`. -/
theorem binomial_moderate_deviation_bound (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) {b : ℕ → ℝ}
    (hb_lin : Filter.Tendsto (fun n : ℕ ↦ b n / (n : ℝ)) Filter.atTop (nhds 0))
    (hb_sqrt : Filter.Tendsto (fun n : ℕ ↦ b n / Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Bin(n, p).real {k : ℕ | a * b n ≤ |(k : ℝ) - (n : ℝ) * (p : ℝ)|} ≤
        2 * Real.exp (-(a ^ 2 / (2 * ((p : ℝ) * (1 - (p : ℝ)))) - ε) * (b n ^ 2 / (n : ℝ))) := by
  let σ2 : ℝ := (p : ℝ) * (1 - (p : ℝ))
  have hσ_pos : 0 < σ2 := mul_pos hp0 (sub_pos.mpr hp1)
  let δ0 : ℝ := ε * (6 * σ2 ^ 2) / a ^ 3
  have hδ0_pos : 0 < δ0 := by positivity
  filter_upwards [Filter.eventually_ge_atTop 1, hb_lin.eventually (Iio_mem_nhds hδ0_pos),
    hb_sqrt.eventually_ge_atTop 1] with n hn hlin hsqrt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hbn_pos : 0 < b n := hsqn_pos.trans_le
    (by simpa only [one_mul] using (le_div_iff₀ hsqn_pos).mp hsqrt)
  refine (binomial_twoSided_tail_le_bernstein p hp0 hp1 hn (mul_nonneg ha.le hbn_pos.le)).trans ?_
  gcongr
  let u : ℝ := b n / (n : ℝ)
  have hu_pos : 0 < u := div_pos hbn_pos hn_pos
  have hden_pos : 0 < σ2 + (a / 3) * u := by positivity
  have hexp_eq : -(a * b n) ^ 2 / (2 * ((n : ℝ) * σ2 + a * b n / 3)) =
      -(a ^ 2 / (2 * (σ2 + (a / 3) * u))) * (b n ^ 2 / (n : ℝ)) := by
    dsimp only [u]; field_simp [hn_pos.ne', hden_pos.ne']
  rw [hexp_eq]
  have hcoef : a ^ 2 / (2 * σ2) - ε ≤ a ^ 2 / (2 * (σ2 + (a / 3) * u)) := by
    have hu_lt : (a ^ 3 / 3) * u < 2 * ε * σ2 ^ 2 := by
      have h1 := mul_lt_mul_of_pos_left hlin (show 0 < a ^ 3 / 3 by positivity)
      have h2 : (a ^ 3 / 3) * δ0 = 2 * ε * σ2 ^ 2 := by dsimp only [δ0]; field_simp [ha.ne']; ring
      linarith
    have hcross : (a ^ 2 / (2 * σ2) - ε) * (2 * (σ2 + (a / 3) * u)) ≤ a ^ 2 := by
      have hnonneg : 0 ≤ 2 * ε * (a / 3) * u := by positivity
      have hexpand : (a ^ 2 / (2 * σ2) - ε) * (2 * (σ2 + (a / 3) * u)) =
          a ^ 2 + ((a ^ 3 / 3) * u - 2 * ε * σ2 ^ 2) / σ2 - 2 * ε * (a / 3) * u := by
        field_simp [hσ_pos.ne']; ring
      have hneg_div : ((a ^ 3 / 3) * u - 2 * ε * σ2 ^ 2) / σ2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hσ_pos.le
      linarith
    exact (le_div_iff₀ (by positivity)).mpr hcross
  have hmul := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ b n ^ 2 / (n : ℝ) by positivity)
  linarith

end ModerateDeviation

/-! ### 4. Central-Limit / Berry–Esseen Two-Sided Binomial Bound -/

section BerryEsseenBound

private lemma measureReal_abs_ge_le_two_mul_gaussianQ_add
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : Measurable Z) {C : ℝ}
    (hsup : sSup (Set.range fun x : ℝ ↦
      |P.real {ω | Z ω ≤ x} - cdf (gaussianReal 0 1) x|) ≤ C)
    {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | a ≤ |Z ω|} ≤ 2 * gaussianQ a + 2 * C := by
  have hprob_le : ∀ s : Set Ω, P.real s ≤ 1 := fun s ↦
    (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ
  have hbdd : BddAbove (Set.range fun x : ℝ ↦
      |P.real {ω | Z ω ≤ x} - cdf (gaussianReal 0 1) x|) := by
    refine ⟨2, ?_⟩; rintro _ ⟨x, rfl⟩; rw [abs_le]
    exact ⟨by linarith [measureReal_nonneg (μ := P) (s := {ω | Z ω ≤ x}),
      cdf_le_one (gaussianReal 0 1) x],
      by linarith [hprob_le {ω | Z ω ≤ x}, cdf_nonneg (gaussianReal 0 1) x]⟩
  have hpt : ∀ x : ℝ, |P.real {ω | Z ω ≤ x} - cdf (gaussianReal 0 1) x| ≤ C := fun x ↦
    (le_csSup hbdd ⟨x, rfl⟩).trans hsup
  have hC_nonneg : 0 ≤ C := (abs_nonneg _).trans (hpt 0)
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [gaussianQ_zero]; linarith [hprob_le {ω | (0 : ℝ) ≤ |Z ω|}]
  · have hlow : P.real {ω | Z ω ≤ -a} ≤ gaussianQ a + C := by
      have h1 := (abs_le.mp (hpt (-a))).2; rw [← gaussianQ_eq_cdf_neg a] at h1; linarith
    have hup_seq : ∀ m : ℕ,
        P.real {ω | a ≤ Z ω} ≤ gaussianQ (a - 1 / ((m : ℝ) + 1)) + C := fun m ↦ by
      let xm : ℝ := a - 1 / ((m : ℝ) + 1)
      have hxm_lt : xm < a := sub_lt_self a (by positivity)
      have hsub : {ω : Ω | a ≤ Z ω} ⊆ {ω : Ω | Z ω ≤ xm}ᶜ := fun ω hω hle ↦ by
        simp only [Set.mem_ofPred_eq] at hω hle; linarith
      have hmeas_xm : MeasurableSet {ω : Ω | Z ω ≤ xm} := measurableSet_le hZ measurable_const
      have hsum_compl : P.real {ω | Z ω ≤ xm} + P.real {ω | Z ω ≤ xm}ᶜ = 1 := by
        rw [← measureReal_union disjoint_compl_right hmeas_xm.compl, Set.union_compl_self,
          probReal_univ]
      have hm : P.real {ω | a ≤ Z ω} ≤ P.real {ω | Z ω ≤ xm}ᶜ := measureReal_mono (μ := P) hsub
      linarith [(abs_le.mp (hpt xm)).1, gaussianQ_eq_one_sub_cdf xm]
    have htend_arg : Filter.Tendsto (fun m : ℕ ↦ a - 1 / ((m : ℝ) + 1)) Filter.atTop (nhds a) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := a)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    have hup : P.real {ω | a ≤ Z ω} ≤ gaussianQ a + C :=
      ge_of_tendsto' (((continuous_gaussianQ.tendsto a).comp htend_arg).add tendsto_const_nhds)
        hup_seq
    have hsplit : {ω : Ω | a ≤ |Z ω|} = {ω : Ω | a ≤ Z ω} ∪ {ω : Ω | Z ω ≤ -a} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
      exact ⟨fun h ↦ h.elim Or.inl fun _ ↦ Or.inr (by linarith),
        fun h ↦ h.elim Or.inl fun _ ↦ Or.inr (by linarith)⟩
    have hdisj : Disjoint {ω : Ω | a ≤ Z ω} {ω : Ω | Z ω ≤ -a} :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; linarith
    rw [hsplit, measureReal_union hdisj (measurableSet_le hZ measurable_const)]; linarith

/-- Quantitative two-sided Berry–Esseen normal approximation bound for `Bin(n, p)`: for `0 < p < 1`,
`1 ≤ n`, and `0 ≤ a`,
`Bin(n, p).real {k | a * (√(p * (1 - p)) * √n) ≤ |(k : ℝ) - n * p|} ≤
  2 * gaussianQ a + 54 * (p * (1 - p) ^ 3 + (1 - p) * p ^ 3) / ((√(p * (1 - p))) ^ 3 * √n)`,
proved from `ProbabilityTheory.sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le` and
`ProbabilityTheory.gaussianQ_eq_one_sub_cdf`. -/
theorem binomial_berry_esseen_twoSided_bound (p : unitInterval) (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    Bin(n, p).real
      {k : ℕ | a * (Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) * Real.sqrt (n : ℝ)) ≤
        |(k : ℝ) - (n : ℝ) * (p : ℝ)|} ≤
      2 * ProbabilityTheory.gaussianQ a +
        54 * ((p : ℝ) * (1 - (p : ℝ)) ^ 3 + (1 - (p : ℝ)) * (p : ℝ) ^ 3) /
          ((Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))) ^ 3 * Real.sqrt (n : ℝ)) := by
  let ρ : Measure ℝ := bernoulliMeasure (1 : ℝ) 0 p
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let Y : ℕ → (ℕ → ℝ) → ℕ := fun j ω ↦ realBernoulliToNat (ω j)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ (Y j ω : ℝ)
  have hind_Y : iIndepFun Y P :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (x : ℝ) ↦ x)
      fun _ ↦ measurable_id).comp (fun _ ↦ realBernoulliToNat)
        (fun _ ↦ measurable_realBernoulliToNat)
  have hind_X : iIndepFun X P :=
    hind_Y.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hlaw_Y : ∀ j : ℕ, HasLaw (Y j) Ber((1 : ℕ), 0, p) P := fun j ↦ by
    simpa only [Y, Function.comp_def] using (hasLaw_realBernoulliToNat p).comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) j).hasLaw
  have hlaw_X : ∀ j : ℕ, HasLaw (X j) Ber((1 : ℝ), 0, p) P := fun j ↦ by
    simpa only [X, Function.comp_def] using
      (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure p).comp (hlaw_Y j)
  have hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P := fun j ↦
    ⟨(hlaw_X j).aemeasurable, (hlaw_X 0).aemeasurable,
      (hlaw_X j).map_eq.trans (hlaw_X 0).map_eq.symm⟩
  have hint3 : Integrable (fun ω : ℕ → ℝ ↦ |X 0 ω| ^ 3) P :=
    Integrable.of_bound (((continuous_abs.pow 3).measurable.comp
      (Measurable.of_discrete.comp (measurable_realBernoulliToNat.comp
        (measurable_pi_apply 0))))).aestronglyMeasurable 1 <|
      Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [X, Y, realBernoulliToNat]; split_ifs <;> norm_num
  have hmean0 : P[X 0] = (p : ℝ) :=
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hlaw_X 0)
  have hvar0 : Var[X 0; P] = (p : ℝ) * (1 - (p : ℝ)) :=
    TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure (hlaw_X 0)
  have hσ_pos : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
  have hcube : ∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P =
      (p : ℝ) * (1 - (p : ℝ)) ^ 3 + (1 - (p : ℝ)) * (p : ℝ) ^ 3 := by
    rw [hmean0]
    have hmap : (∫ ω, |X 0 ω - (p : ℝ)| ^ 3 ∂P) =
        ∫ u, |u - (p : ℝ)| ^ 3 ∂Ber((1 : ℝ), 0, p) := by
      simpa only [Function.comp_apply] using
        (hlaw_X 0).integral_comp (f := fun u : ℝ ↦ |u - (p : ℝ)| ^ 3)
          ((continuous_abs.pow 3).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    rw [hmap, integral_bernoulliMeasure, abs_of_pos (sub_pos.mpr hp1), zero_sub, abs_neg,
      abs_of_pos hp0]
    simp only [smul_eq_mul]
  have hlaw_sum_fin : HasLaw (fun ω : ℕ → ℝ ↦ ∑ i : Fin n, Y i.1 ω) Bin(n, p) P := by
    simpa only [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
      (hind_Y.precomp Fin.val_injective) (fun i ↦ hlaw_Y i.1)
  have hsum_eq : (fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range n, Y j ω) =
      fun ω ↦ ∑ i : Fin n, Y i.1 ω := by
    ext ω; exact (Fin.sum_univ_eq_sum_range (fun j ↦ Y j ω) n).symm
  have hlaw_bin : HasLaw (fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range n, Y j ω) Bin(n, p) P :=
    hsum_eq.symm ▸ hlaw_sum_fin
  have hmeas_sumY : Measurable (fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range n, Y j ω) :=
    Finset.measurable_sum (Finset.range n) fun j _ ↦
      measurable_realBernoulliToNat.comp (measurable_pi_apply j)
  let Z : (ℕ → ℝ) → ℝ := fun ω ↦
    (Real.sqrt Var[X 0; P] * Real.sqrt (n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0])
  have hZ_meas : Measurable Z :=
    (Finset.measurable_sum (Finset.range n) fun j _ ↦
      ((Measurable.of_discrete.comp
        (measurable_realBernoulliToNat.comp (measurable_pi_apply j))).sub_const
          (P[X 0]))).const_mul _
  have htail_Z := measureReal_abs_ge_le_two_mul_gaussianQ_add hZ_meas
    (sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le hind_X hident hint3
      (hvar0.symm ▸ hσ_pos) hn) ha
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let s : ℝ := Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) * Real.sqrt (n : ℝ)
  have hs_pos : 0 < s := mul_pos (Real.sqrt_pos.mpr hσ_pos) (Real.sqrt_pos.mpr hn_pos)
  have hmeas_eq : Bin(n, p).real {k : ℕ | a * s ≤ |(k : ℝ) - (n : ℝ) * (p : ℝ)|} =
      P.real {ω : ℕ → ℝ | a ≤ |Z ω|} := by
    rw [← hlaw_bin.map_eq, map_measureReal_apply hmeas_sumY .of_discrete]
    congr 1; ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Z, hvar0, hmean0]
    have hsum_X : (∑ j ∈ Finset.range n, (X j ω - (p : ℝ))) =
        ((∑ j ∈ Finset.range n, Y j ω : ℕ) : ℝ) - (n : ℝ) * (p : ℝ) := by
      simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, Nat.cast_sum]
    rw [hsum_X, show (Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) * Real.sqrt (n : ℝ)) = s from rfl,
      abs_mul, abs_of_pos (inv_pos.mpr hs_pos), inv_mul_eq_div, le_div_iff₀ hs_pos]
  rw [hmeas_eq]; refine htail_Z.trans_eq ?_; rw [hcube, hvar0]; ring

end BerryEsseenBound

end Papers.arxiv_2608_03282
