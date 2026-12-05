module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Gnewuch, Peter Kritzer, Klaus
   Ritter, "Embeddings of Reproducing Kernel Hilbert Spaces with General Weights",
   arXiv:2604.27160 (v1), https://arxiv.org/abs/2604.27160v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27160.ParticularWeights
public import Papers.arxiv_2604_27160.Embeddings

/-!
# The Decay of Transformed Weights

Formalization of Section 3.4 of Michael Gnewuch, Peter Kritzer, and
Klaus Ritter, *Embeddings of Reproducing Kernel Hilbert Spaces with General Weights*
(`arXiv:2604.27160v1`), comparing $\mathrm{dec}(T^\uparrow_{\infty,C}\boldsymbol{\gamma})$ to
$\mathrm{dec}(\boldsymbol{\gamma})$ in infinite dimension $d = \infty$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_27160.weightDecay_dyadicPrefixWeight`,
  `Papers.arxiv_2604_27160.sumOp_one_dyadicPrefixWeight_ge`,
  `Papers.arxiv_2604_27160.card_filter_powerset_dyadicPrefix`,
  `Papers.arxiv_2604_27160.sum_dyadicBlock_sumOp_one_dyadicPrefixWeight_ge`,
  `Papers.arxiv_2604_27160.tsum_dyadicBlock_ennreal_eq_top`,
  `Papers.arxiv_2604_27160.tsum_ofReal_sumOp_one_dyadicPrefixWeight_rpow`,
  `Papers.arxiv_2604_27160.not_summable_sumOp_one_dyadicPrefixWeight_rpow`,
  `Papers.arxiv_2604_27160.weightDecay_sumOp_one_dyadicPrefixWeight`: extremal dyadic prefix
  weight in `Papers.arxiv_2604_27160`.
* `Papers.arxiv_2604_27160.weightDecay_podWeight_and_sumOp`,
  `Papers.arxiv_2604_27160.weightDecay_podWeight`,
  `Papers.arxiv_2604_27160.weightDecay_sumOp_podWeight`,
  `Papers.arxiv_2604_27160.weightDecay_prodWeight_and_sumOp`,
  `Papers.arxiv_2604_27160.weightDecay_sumOp_of_isProductWeight`,
  `Papers.arxiv_2604_27160.weightDecay_sumOp_of_isFiniteOrderWeight`: decay preservation for
  POD, product, and finite-order weights.

## Source correspondence

`Gnewuch_Kritzer_Ritter_2026.tex` (`arXiv:2604.27160v1`,
Section 3.4 `\label{Subsec:Decay}`, lines 2019–2150; cf. Section 5.1 Remark `\label{r21}`, lines
2793–2824): Remark `\label{rem:dec_extremal_case}`, Proposition `\label{le:decay_POD}`,
Corollary `\label{le:decay_prod}`, and Proposition `\label{le:decay_FO}`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2604_27160

/-! ### Extremal Case for Decay Under `sumOp` -/

private lemma dyadicPrefix_injective : Function.Injective dyadicPrefix := fun _ _ heq ↦
  PNat.coe_injective <| Nat.pow_right_injective (by norm_num : 2 ≤ 2) <| by
    have hc := congrArg Finset.card heq; rwa [card_dyadicPrefix, card_dyadicPrefix] at hc

private lemma dyadicPrefix_subset_succ (j : ℕ+) : dyadicPrefix j ⊆ dyadicPrefix (j + 1) := by
  rw [dyadicPrefix_def, dyadicPrefix_def]
  refine prefixSet_mono ?_
  change (2 ^ (j : ℕ)).toPNat' ≤ (2 ^ ((j + 1 : ℕ+) : ℕ)).toPNat'
  rw [← PNat.coe_le_coe, Nat.toPNat'_coe, Nat.toPNat'_coe,
    ite_eq_left_iff.mpr fun h ↦ absurd (pow_pos zero_lt_two (j : ℕ)) h,
    ite_eq_left_iff.mpr fun h ↦ absurd (pow_pos zero_lt_two ((j + 1 : ℕ+) : ℕ)) h]
  exact Nat.pow_le_pow_right zero_lt_two (by simp)

/-- The dyadic prefix weight family has infinite decay $\mathrm{dec}(\boldsymbol{\gamma}) =
\infty$. -/
theorem weightDecay_dyadicPrefixWeight : weightDecay dyadicPrefixWeight = ⊤ := by
  have hsum_rpow : ∀ {τ : ℝ}, 0 < τ →
      Summable fun u : Subset .inf ↦ dyadicPrefixWeight u ^ (1 / τ) := fun {τ} hτ ↦ by
    have hp : 0 < 1 / τ := one_div_pos.mpr hτ
    have hlt1 : (2⁻¹ : ℝ) ^ (1 / τ) < 1 := Real.rpow_lt_one (by positivity) (by norm_num) hp
    have hpnat : Summable fun j : ℕ+ ↦ ((2⁻¹ : ℝ) ^ (1 / τ)) ^ (j : ℕ) :=
      (Equiv.pnatEquivNat.summable_iff.mpr ((summable_nat_add_iff 1).mpr
        (summable_geometric_of_lt_one (by positivity) hlt1))).congr fun j ↦ by
        change ((2⁻¹ : ℝ) ^ (1 / τ)) ^ (j.natPred + 1) = _; rw [PNat.natPred_add_one]
    refine (dyadicPrefix_injective.summable_iff fun u hu ↦ by
      rw [dyadicPrefixWeight_eq_zero_of_not_range hu, Real.zero_rpow hp.ne']).mp
      (hpnat.congr fun j ↦ by
        simp only [Function.comp_apply, dyadicPrefixWeight_prefix]
        rw [← Real.rpow_natCast (2⁻¹ : ℝ), ← Real.rpow_natCast ((2⁻¹ : ℝ) ^ (1 / τ)),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm (j : ℝ)])
  rw [eq_top_iff]; refine le_of_forall_lt fun x hx ↦ ?_
  obtain ⟨τ, hxτ, hτtop⟩ := exists_between hx
  have hτ0 : 0 < τ := lt_of_le_of_lt zero_le hxτ
  exact lt_of_lt_of_le hxτ (le_weightDecay_of_summable hτ0 hτtop.ne
    (hsum_rpow (ENNReal.toReal_pos hτ0.ne' hτtop.ne)))

/-- Single-term lower bound $(T^\uparrow_{\infty,1}\boldsymbol{\gamma})_v \ge 2^{-(j+1)}$ for any
$v \subseteq \{1, \dots, 2^{j+1}\}$. -/
theorem sumOp_one_dyadicPrefixWeight_ge (j : ℕ+) {v : Subset .inf}
    (hv : v ⊆ dyadicPrefix (j + 1)) :
    (2⁻¹ : ℝ) ^ ((j : ℕ) + 1) ≤ sumOp 1 dyadicPrefixWeight v := by
  have hS1 : IsSummableWeight 1 dyadicPrefixWeight := strict_maxDomain_inclusion_remark.2.2.1
  have hle := (hS1.summable_subset v).le_tsum (dyadicPrefix (j + 1)) fun u _ ↦ by
    split_ifs <;> [exact mul_nonneg (by positivity) (hS1.nonneg u); exact le_rfl]
  rw [← sumOp_apply] at hle; simpa [hv, dyadicPrefixWeight_prefix] using hle

/-- Cardinality of $\{v \in \mathcal{U}_\infty : [2^j] \subseteq v \subseteq [2^{j+1}]\}$ equals
$2^{2^{j+1} - 2^j} = 2^{2^j}$. -/
theorem card_filter_powerset_dyadicPrefix (j : ℕ+) :
    ((dyadicPrefix (j + 1)).powerset.filter (dyadicPrefix j ⊆ ·)).card = 2 ^ (2 ^ (j : ℕ)) := by
  have hsub := dyadicPrefix_subset_succ j
  have hbij : ((dyadicPrefix (j + 1)).powerset.filter (dyadicPrefix j ⊆ ·)).card =
      (dyadicPrefix (j + 1) \ dyadicPrefix j).powerset.card := by
    refine Finset.card_bij (fun v _ ↦ v \ dyadicPrefix j)
      (fun v hv ↦ Finset.mem_powerset.mpr <| Finset.sdiff_subset_sdiff
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hv).1) Finset.Subset.rfl)
      (fun v₁ hv₁ v₂ hv₂ heq ↦ by
        rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hv₁).2, heq,
          Finset.union_sdiff_of_subset (Finset.mem_filter.mp hv₂).2])
      fun w hw ↦ ⟨dyadicPrefix j ∪ w, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset hsub ((Finset.mem_powerset.mp hw).trans Finset.sdiff_subset)),
        Finset.subset_union_left⟩,
        Finset.union_sdiff_cancel_left (disjoint_sdiff_self_right.mono_right
          (Finset.mem_powerset.mp hw))⟩
  rw [hbij, Finset.card_powerset, Finset.card_sdiff_of_subset hsub, card_dyadicPrefix,
    card_dyadicPrefix, PNat.add_coe, PNat.one_coe, pow_succ]
  congr 1; omega

/-- Finite block lower bound over $[2^j] \subseteq v \subseteq [2^{j+1}]$ for
$(T^\uparrow_{\infty,1}\boldsymbol{\gamma})_v^{1/\tau}$. -/
theorem sum_dyadicBlock_sumOp_one_dyadicPrefixWeight_ge (j : ℕ+) {τ : ℝ} (hτ : 0 < τ) :
    (2 : ℝ) ^ (2 ^ (j : ℕ)) * (((2⁻¹ : ℝ) ^ ((j : ℕ) + 1)) ^ (1 / τ)) ≤
      ∑ v ∈ (dyadicPrefix (j + 1)).powerset with dyadicPrefix j ⊆ v,
        sumOp 1 dyadicPrefixWeight v ^ (1 / τ) := by
  rw [show (2 : ℝ) ^ (2 ^ (j : ℕ)) * (((2⁻¹ : ℝ) ^ ((j : ℕ) + 1)) ^ (1 / τ)) =
      ∑ _v ∈ (dyadicPrefix (j + 1)).powerset with dyadicPrefix j ⊆ _v,
        (((2⁻¹ : ℝ) ^ ((j : ℕ) + 1)) ^ (1 / τ)) by
    rw [Finset.sum_const, card_filter_powerset_dyadicPrefix j, nsmul_eq_mul]; push_cast; rfl]
  exact Finset.sum_le_sum fun v hv ↦ Real.rpow_le_rpow (by positivity)
    (sumOp_one_dyadicPrefixWeight_ge j (Finset.mem_powerset.mp (Finset.mem_filter.mp hv).1))
    (one_div_pos.mpr hτ).le

private lemma sq_le_two_pow {n : ℕ} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : 2 * k + 1 ≤ k * k := by nlinarith
    rw [pow_succ' 2 k]; nlinarith

private lemma one_le_dyadicBlockTerm_eventually (τ : ℝ) :
    ∃ J : ℕ, ∀ j : ℕ+, J ≤ (j : ℕ) →
      1 ≤ (2 : ℝ≥0∞) ^ (2 ^ (j : ℕ)) *
        ENNReal.ofReal (((2⁻¹ : ℝ) ^ ((j : ℕ) + 1)) ^ (1 / τ)) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (1 / τ)
  refine ⟨max 4 (2 * m), fun j hj ↦ ?_⟩
  have hexp : ((j : ℕ) + 1) * m ≤ 2 ^ (j : ℕ) := by
    have h1 : (j : ℕ) + 1 ≤ 2 * (j : ℕ) := by have := j.2; omega
    calc ((j : ℕ) + 1) * m ≤ (2 * m) * (j : ℕ) := by nlinarith
      _ ≤ (j : ℕ) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ ((le_max_right _ _).trans hj)
      _ ≤ 2 ^ (j : ℕ) := sq_le_two_pow ((le_max_left _ _).trans hj)
  have hpow : ((2 : ℝ) ^ ((j : ℕ) + 1)) ^ (1 / τ) ≤ (2 : ℝ) ^ (2 ^ (j : ℕ)) :=
    (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hm).trans_eq
      (by rw [Real.rpow_natCast, ← pow_mul]) |>.trans (pow_le_pow_right₀ (by norm_num) hexp)
  have hreal : 1 ≤ (2 : ℝ) ^ (2 ^ (j : ℕ)) * (((2⁻¹ : ℝ) ^ ((j : ℕ) + 1)) ^ (1 / τ)) := by
    rw [inv_pow, Real.inv_rpow (by positivity), ← div_eq_mul_inv]
    exact (one_le_div (Real.rpow_pos_of_pos (by positivity) _)).mpr hpow
  rw [show (2 : ℝ≥0∞) ^ (2 ^ (j : ℕ)) = ENNReal.ofReal ((2 : ℝ) ^ (2 ^ (j : ℕ))) by
      rw [ENNReal.ofReal_pow zero_le_two]; norm_num, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.one_le_ofReal.mpr hreal

private lemma ennreal_eq_top_of_forall_nat_le {x : ℝ≥0∞} (h : ∀ n : ℕ, (n : ℝ≥0∞) ≤ x) :
    x = ⊤ := by
  by_contra hx
  obtain ⟨n, hn⟩ := exists_nat_gt x.toReal
  have hle := h n
  rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_natCast] at hle
  linarith [(ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle]

/-- Divergence of the block comparison series
$\sum_{j \in \mathbb{N}_+} 2^{2^j} (2^{-(j+1)})^{1/\tau} = \infty$ in $[0, \infty]$. -/
theorem tsum_dyadicBlock_ennreal_eq_top (τ : ℝ) :
    ∑' j : ℕ+, (2 : ℝ≥0∞) ^ (2 ^ (j : ℕ)) *
      ENNReal.ofReal (((2⁻¹ : ℝ) ^ ((j : ℕ) + 1)) ^ (1 / τ)) = ⊤ := by
  obtain ⟨J, hJ⟩ := one_le_dyadicBlockTerm_eventually τ
  refine ennreal_eq_top_of_forall_nat_le fun n ↦ ?_
  let s : Finset ℕ+ := Finset.Icc J.succPNat (J + n).succPNat
  have hcard : n ≤ s.card := by simp only [s, PNat.card_Icc, Nat.succPNat_coe]; omega
  calc (n : ℝ≥0∞) ≤ (s.card : ℝ≥0∞) := Nat.cast_le.mpr hcard
    _ = ∑ _j ∈ s, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑ j ∈ s, (2 : ℝ≥0∞) ^ (2 ^ (j : ℕ)) *
        ENNReal.ofReal (((2⁻¹ : ℝ) ^ ((j : ℕ) + 1)) ^ (1 / τ)) :=
        Finset.sum_le_sum fun j hj ↦ hJ j <|
          (Nat.le_succ J).trans ((Nat.succPNat_coe J).symm.le.trans (Finset.mem_Icc.mp hj).1)
    _ ≤ _ := sum_le_tsum s

private lemma pairwiseDisjoint_even_dyadicBlock :
    (Set.univ : Set ℕ+).PairwiseDisjoint
      fun k : ℕ+ ↦ (dyadicPrefix (2 * k + 1)).powerset.filter (dyadicPrefix (2 * k) ⊆ ·) := by
  intro k₁ hk₁ k₂ hk₂ hne
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact (this hk₂ hk₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
  have hcard := Finset.card_le_card
    ((Finset.mem_filter.mp hv₂).2.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hv₁).1))
  rw [card_dyadicPrefix, card_dyadicPrefix] at hcard
  have hlt_exp : ((2 * k₁ + 1 : ℕ+) : ℕ) < ((2 * k₂ : ℕ+) : ℕ) := by
    have : (k₁ : ℕ) < (k₂ : ℕ) := hlt; change 2 * (k₁ : ℕ) + 1 < 2 * (k₂ : ℕ); omega
  exact (Nat.pow_lt_pow_right (by norm_num : 1 < 2) hlt_exp).not_ge hcard

/-- Divergence of the extended nonnegative series
$\sum_{u \in \mathcal{U}_\infty} (T^\uparrow_{\infty,1}\boldsymbol{\gamma})_u^{1/\tau} = \infty$
for every $\tau > 0$. -/
theorem tsum_ofReal_sumOp_one_dyadicPrefixWeight_rpow {τ : ℝ} (hτ : 0 < τ) :
    ∑' u : Subset .inf, ENNReal.ofReal (sumOp 1 dyadicPrefixWeight u ^ (1 / τ)) = ⊤ := by
  obtain ⟨J, hJ⟩ := one_le_dyadicBlockTerm_eventually τ
  refine ennreal_eq_top_of_forall_nat_le fun n ↦ ?_
  let B : ℕ+ → Finset (Subset .inf) :=
    fun k ↦ (dyadicPrefix (2 * k + 1)).powerset.filter (dyadicPrefix (2 * k) ⊆ ·)
  let s : Finset ℕ+ := Finset.Icc J.succPNat (J + n).succPNat
  have hcard : n ≤ s.card := by simp only [s, PNat.card_Icc, Nat.succPNat_coe]; omega
  calc (n : ℝ≥0∞) ≤ (s.card : ℝ≥0∞) := Nat.cast_le.mpr hcard
    _ = ∑ _k ∈ s, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑ k ∈ s, (2 : ℝ≥0∞) ^ (2 ^ ((2 * k : ℕ+) : ℕ)) *
        ENNReal.ofReal (((2⁻¹ : ℝ) ^ (((2 * k : ℕ+) : ℕ) + 1)) ^ (1 / τ)) :=
        Finset.sum_le_sum fun k hk ↦ hJ (2 * k) <| by
          have hkJ : J ≤ (k : ℕ) := (Nat.le_succ J).trans
            ((Nat.succPNat_coe J).symm.le.trans (Finset.mem_Icc.mp hk).1)
          change J ≤ 2 * (k : ℕ); omega
    _ ≤ ∑ k ∈ s, ∑ v ∈ B k, ENNReal.ofReal (sumOp 1 dyadicPrefixWeight v ^ (1 / τ)) :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [show (2 : ℝ≥0∞) ^ (2 ^ ((2 * k : ℕ+) : ℕ)) =
              ENNReal.ofReal ((2 : ℝ) ^ (2 ^ ((2 * k : ℕ+) : ℕ))) by
              rw [ENNReal.ofReal_pow zero_le_two]; norm_num, ← ENNReal.ofReal_mul (by positivity)]
          exact (ENNReal.ofReal_le_ofReal
            (sum_dyadicBlock_sumOp_one_dyadicPrefixWeight_ge (2 * k) hτ)).trans_eq
            (ENNReal.ofReal_sum_of_nonneg fun v _ ↦ Real.rpow_nonneg
              (sumOp_nonneg (strict_maxDomain_inclusion_remark.2.2.1.isWeight) v) _)
    _ = ∑ v ∈ s.biUnion B, ENNReal.ofReal (sumOp 1 dyadicPrefixWeight v ^ (1 / τ)) :=
        (Finset.sum_biUnion (pairwiseDisjoint_even_dyadicBlock.subset (Set.subset_univ _))).symm
    _ ≤ _ := sum_le_tsum (s.biUnion B)

private lemma tsum_ofReal_ne_top_iff_summable_of_nonneg {α : Type*} {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) : (∑' a, ENNReal.ofReal (f a)) ≠ ⊤ ↔ Summable f := by
  let g : α → NNReal := fun a ↦ ⟨f a, hf a⟩
  rw [show (fun a ↦ ENNReal.ofReal (f a)) = fun a ↦ (g a : ℝ≥0∞) from
    funext fun a ↦ ENNReal.ofReal_eq_coe_nnreal (hf a), ENNReal.tsum_coe_ne_top_iff_summable_coe]
  rfl

/-- For every $\tau > 0$, $(T^\uparrow_{\infty,1}\boldsymbol{\gamma})^{1/\tau}$ is not
summable. -/
theorem not_summable_sumOp_one_dyadicPrefixWeight_rpow {τ : ℝ} (hτ : 0 < τ) :
    ¬ Summable fun u : Subset .inf ↦ sumOp 1 dyadicPrefixWeight u ^ (1 / τ) := by
  have hne : ¬ (∑' u : Subset .inf,
      ENNReal.ofReal (sumOp 1 dyadicPrefixWeight u ^ (1 / τ))) ≠ ⊤ :=
    not_not.mpr (tsum_ofReal_sumOp_one_dyadicPrefixWeight_rpow hτ)
  rwa [tsum_ofReal_ne_top_iff_summable_of_nonneg fun u ↦ Real.rpow_nonneg
    (sumOp_nonneg (strict_maxDomain_inclusion_remark.2.2.1.isWeight) u) _] at hne

/-- The transformed dyadic prefix weight has decay
$\mathrm{dec}(T^\uparrow_{\infty,1}\boldsymbol{\gamma}) = 0$. -/
theorem weightDecay_sumOp_one_dyadicPrefixWeight :
    weightDecay (sumOp 1 dyadicPrefixWeight) = 0 := by
  rw [weightDecay_def, ← ENNReal.bot_eq_zero, sSup_eq_bot]
  rintro τ ⟨hτ0, hτtop, hsum⟩
  exact False.elim (not_summable_sumOp_one_dyadicPrefixWeight_rpow
    (ENNReal.toReal_pos hτ0.ne' hτtop) hsum)

/-! ### Decay Preservation for POD, Product, and Finite-Order Weights -/

private lemma one_le_weightDecay_of_summable {V : Type*} {a : V → ℝ} (ha : Summable a) :
    (1 : ℝ≥0∞) ≤ weightDecay a := by
  simpa only [ENNReal.ofReal_one] using ofReal_le_weightDecay_of_summable one_pos
    (by simpa only [div_one, Real.rpow_one] using ha)

private lemma ofReal_div_lt_weightDecay_rpow {a τ : ℝ} {γ_seq : Coord .inf → ℝ}
    (hnonneg : ∀ j, 0 ≤ γ_seq j) (hp : ENNReal.ofReal a < weightDecay γ_seq) (hτ : 0 < τ) :
    ENNReal.ofReal (a / τ) < weightDecay fun j ↦ γ_seq j ^ (1 / τ) := by
  rw [weightDecay_rpow hnonneg hτ, ENNReal.ofReal_div_of_pos hτ]
  set c : ℝ≥0∞ := ENNReal.ofReal τ
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hτ).ne'
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hctop), ENNReal.div_mul_cancel hc0 hctop]
  exact hp

/-- Decay preservation and summability for infinite-dimensional POD weights under $T^\uparrow$:
if $\Gamma_1 > 0$, $p > a$, and $\sum_{j \in \mathbb{N}_+} \gamma_j < \infty$, then
$\boldsymbol{\gamma} \in \mathcal{S}_{\infty,C}$ and
$\mathrm{dec}(T^\uparrow_{\infty,C}\boldsymbol{\gamma}) = \mathrm{dec}(\boldsymbol{\gamma}) =
p$. -/
theorem weightDecay_podWeight_and_sumOp {C a C_a : ℝ} (hC : 0 < C) {Γ : ℕ → ℝ}
    {γ_seq : Coord .inf → ℝ} (hpod : IsPODWeightWith a C_a Γ γ_seq) (hΓ1 : 0 < Γ 1)
    (hp : ENNReal.ofReal a < weightDecay γ_seq) (hsum : Summable γ_seq) :
    IsSummableWeight C (podWeight Γ γ_seq) ∧
      weightDecay (sumOp C (podWeight Γ γ_seq)) = weightDecay (podWeight Γ γ_seq) ∧
      weightDecay (podWeight Γ γ_seq) = weightDecay γ_seq := by
  set γ : Subset .inf → ℝ := podWeight Γ γ_seq
  have hS : IsSummableWeight C γ :=
    (isSummableWeight_podWeight_iff_of_lt_decay hC hpod hp hΓ1).mpr hsum
  have hpod_rpow : ∀ {τ : ℝ}, (fun u ↦ γ u ^ (1 / τ)) =
      podWeight (fun k ↦ Γ k ^ (1 / τ)) (fun j ↦ γ_seq j ^ (1 / τ)) := fun {τ} ↦ by
    ext u; exact podWeight_rpow (fun _ hk ↦ hpod.Gamma_nonneg hk) hpod.gamma_nonneg (1 / τ) u
  have hdec_le : weightDecay γ ≤ weightDecay γ_seq := by
    rw [weightDecay_def]
    refine sSup_le fun τ ⟨hτ0, hτtop, hsum_τ⟩ ↦ ?_
    have hΓ1_pow : 0 < Γ 1 ^ (1 / τ.toReal) := Real.rpow_pos_of_pos hΓ1 _
    have hsingle : Summable fun j : Coord .inf ↦
        Γ 1 ^ (1 / τ.toReal) * γ_seq j ^ (1 / τ.toReal) :=
      (hsum_τ.comp_injective Finset.singleton_injective).congr fun j ↦ by
        simp only [Function.comp_apply, γ, podWeight_singleton]
        exact Real.mul_rpow hΓ1.le (hpod.gamma_nonneg j)
    exact le_weightDecay_of_summable hτ0 hτtop <|
      (hsingle.mul_left (Γ 1 ^ (1 / τ.toReal))⁻¹).congr fun j ↦ by
        rw [← mul_assoc, inv_mul_cancel₀ hΓ1_pow.ne', one_mul]
  have hdec_ge : weightDecay γ_seq ≤ weightDecay γ := by
    refine le_of_forall_lt fun σ hσ ↦ ?_
    obtain ⟨τ, hστ, hτp⟩ := exists_between hσ
    have hτ0 : 0 < τ := lt_of_le_of_lt zero_le hστ
    have hτ_pos : 0 < τ.toReal := ENNReal.toReal_pos hτ0.ne' hτp.ne_top
    have hS1 := (isSummableWeight_podWeight_iff_of_lt_decay one_pos (hpod.rpow hτ_pos)
      (ofReal_div_lt_weightDecay_rpow hpod.gamma_nonneg hp hτ_pos)
      (Real.rpow_pos_of_pos hΓ1 _)).mpr (summable_of_lt_weightDecay hpod.gamma_nonneg hτ0 hτp)
    rw [isSummableWeight_one_iff_summable] at hS1
    exact hστ.trans_le (le_weightDecay_of_summable hτ0 hτp.ne_top
      (hS1.2.congr fun u ↦ (congrFun hpod_rpow u).symm))
  have hdec_eq : weightDecay γ = weightDecay γ_seq := le_antisymm hdec_le hdec_ge
  have hup_le : weightDecay (sumOp C γ) ≤ weightDecay γ_seq := by
    rw [weightDecay_def]
    refine sSup_le fun τ ⟨hτ0, hτtop, hsum_τ⟩ ↦ ?_
    have hτ_pos : 0 < τ.toReal := ENNReal.toReal_pos hτ0.ne' hτtop
    have hS_rpow := isSummableWeight_rpow_of_summable_sumOp hC hτ_pos hS hsum_τ
    rw [hpod_rpow] at hS_rpow
    exact le_weightDecay_of_summable hτ0 hτtop <|
      (isSummableWeight_podWeight_iff_of_lt_decay (Real.rpow_pos_of_pos hC _)
        (hpod.rpow hτ_pos) (ofReal_div_lt_weightDecay_rpow hpod.gamma_nonneg hp hτ_pos)
        (Real.rpow_pos_of_pos hΓ1 _)).mp hS_rpow
  have hup_tau : ∀ {τ : ℝ}, 1 ≤ τ → Summable (fun j ↦ γ_seq j ^ (1 / τ)) →
      ENNReal.ofReal τ ≤ weightDecay (sumOp C γ) := fun {τ} hτ1 hs_seq ↦ by
    have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ1
    have hS_rpow := (isSummableWeight_podWeight_iff_of_lt_decay
      (show 0 < Real.sqrt 2 * C ^ (1 / τ) by positivity) (hpod.rpow hτ_pos)
      (ofReal_div_lt_weightDecay_rpow hpod.gamma_nonneg hp hτ_pos)
      (Real.rpow_pos_of_pos hΓ1 _)).mpr hs_seq
    rw [← hpod_rpow] at hS_rpow
    exact ofReal_le_weightDecay_of_summable hτ_pos
      (summable_sumOp_rpow_of_isSummableWeight hC hτ1 hS hS_rpow)
  have hup_ge : weightDecay γ_seq ≤ weightDecay (sumOp C γ) := by
    refine le_of_forall_lt fun σ hσ ↦ ?_
    rcases lt_or_ge σ 1 with hσ1 | hσ1
    · exact hσ1.trans_le <| by
        simpa only [ENNReal.ofReal_one] using
          hup_tau le_rfl (by simpa only [div_one, Real.rpow_one] using hsum)
    · obtain ⟨τ, hστ, hτp⟩ := exists_between hσ
      have h1τ : (1 : ℝ≥0∞) ≤ τ := hσ1.trans hστ.le
      have hτ1 : 1 ≤ τ.toReal := by
        simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hτp.ne_top).mpr h1τ
      have hle := hup_tau hτ1 (summable_of_lt_weightDecay hpod.gamma_nonneg
        (zero_lt_one.trans_le h1τ) hτp)
      rw [ENNReal.ofReal_toReal hτp.ne_top] at hle
      exact hστ.trans_le hle
  exact ⟨hS, (le_antisymm hup_le hup_ge).trans hdec_eq.symm, hdec_eq⟩

/-- Decay identity $\mathrm{dec}(\boldsymbol{\gamma}) = \mathrm{dec}((\gamma_j))$ for POD
weights with $\Gamma_1 > 0$, $p > a$, and $\sum_{j \in \mathbb{N}_+} \gamma_j < \infty$. -/
theorem weightDecay_podWeight {a C_a : ℝ} {Γ : ℕ → ℝ} {γ_seq : Coord .inf → ℝ}
    (hpod : IsPODWeightWith a C_a Γ γ_seq) (hΓ1 : 0 < Γ 1)
    (hp : ENNReal.ofReal a < weightDecay γ_seq) (hsum : Summable γ_seq) :
    weightDecay (podWeight Γ γ_seq) = weightDecay γ_seq :=
  (weightDecay_podWeight_and_sumOp one_pos hpod hΓ1 hp hsum).2.2

/-- Decay invariance $\mathrm{dec}(T^\uparrow_{\infty,C}\boldsymbol{\gamma}) =
\mathrm{dec}(\boldsymbol{\gamma})$ for POD weights with $\Gamma_1 > 0$, $p > a$, and
$\sum_{j \in \mathbb{N}_+} \gamma_j < \infty$. -/
theorem weightDecay_sumOp_podWeight {C a C_a : ℝ} (hC : 0 < C) {Γ : ℕ → ℝ}
    {γ_seq : Coord .inf → ℝ} (hpod : IsPODWeightWith a C_a Γ γ_seq) (hΓ1 : 0 < Γ 1)
    (hp : ENNReal.ofReal a < weightDecay γ_seq) (hsum : Summable γ_seq) :
    weightDecay (sumOp C (podWeight Γ γ_seq)) = weightDecay (podWeight Γ γ_seq) :=
  (weightDecay_podWeight_and_sumOp hC hpod hΓ1 hp hsum).2.1

/-- Decay preservation and summability for product weights with summable nonnegative
non-increasing coordinate sequence $(\gamma_j)_{j \in \mathbb{N}_+}$ and any $C > 0$:
$\boldsymbol{\gamma} \in \mathcal{S}_{\infty,C}$ and
$\mathrm{dec}(T^\uparrow_{\infty,C}\boldsymbol{\gamma}) = \mathrm{dec}(\boldsymbol{\gamma}) =
\mathrm{dec}((\gamma_j))$. -/
theorem weightDecay_prodWeight_and_sumOp {C : ℝ} (hC : 0 < C) {γ_seq : Coord .inf → ℝ}
    (hnonneg : ∀ j, 0 ≤ γ_seq j) (hanti : Antitone γ_seq) (hsum : Summable γ_seq) :
    IsSummableWeight C (prodWeight γ_seq) ∧
      weightDecay (sumOp C (prodWeight γ_seq)) = weightDecay (prodWeight γ_seq) ∧
      weightDecay (prodWeight γ_seq) = weightDecay γ_seq := by
  have ha_lt : ENNReal.ofReal (1 / 2) < weightDecay γ_seq :=
    ((ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num)).trans_le
      (by simpa only [ENNReal.ofReal_one] using one_le_weightDecay_of_summable hsum)
  simpa only [podWeight_eq_prodWeight_of_const_one] using weightDecay_podWeight_and_sumOp hC
    (IsPODWeightWith.of_prodWeight hnonneg hanti (by norm_num)) one_pos ha_lt hsum

/-- Predicate-form decay preservation for product weights $\boldsymbol{\gamma} \in
\mathcal{S}_{\infty,C}$ with any $C > 0$:
$\mathrm{dec}(T^\uparrow_{\infty,C}\boldsymbol{\gamma}) = \mathrm{dec}(\boldsymbol{\gamma}) \ge
1$. -/
theorem weightDecay_sumOp_of_isProductWeight {C : ℝ} (hC : 0 < C) {γ : Subset .inf → ℝ}
    (hprod : IsProductWeight γ) (hS : IsSummableWeight C γ) :
    weightDecay (sumOp C γ) = weightDecay γ ∧ 1 ≤ weightDecay γ := by
  obtain ⟨γ_seq, hnonneg, hanti, rfl⟩ := isProductWeight_iff.mp hprod
  have hsum : Summable γ_seq := (isSummableWeight_prodWeight_iff hC hnonneg).mp hS
  obtain ⟨_, hup, hseq⟩ := weightDecay_prodWeight_and_sumOp hC hnonneg hanti hsum
  exact ⟨hup, (one_le_weightDecay_of_summable hsum).trans_eq hseq.symm⟩

/-- Decay preservation for finite-order weights $\boldsymbol{\gamma} \in \mathcal{S}_{\infty,C}$
of order $\omega \in \mathbb{N}$ and any $C > 0$:
$\mathrm{dec}(T^\uparrow_{\infty,C}\boldsymbol{\gamma}) = \mathrm{dec}(\boldsymbol{\gamma}) \ge
1$. -/
theorem weightDecay_sumOp_of_isFiniteOrderWeight {C : ℝ} (hC : 0 < C) {ω : ℕ}
    {γ : Subset .inf → ℝ} (hfo : IsFiniteOrderWeight ω γ) (hS : IsSummableWeight C γ) :
    weightDecay (sumOp C γ) = weightDecay γ ∧ 1 ≤ weightDecay γ := by
  have hsum_γ : Summable γ := (isSummableWeight_of_isFiniteOrderWeight_iff hC hfo).mp hS
  have hdec1 : (1 : ℝ≥0∞) ≤ weightDecay γ := one_le_weightDecay_of_summable hsum_γ
  have hequiv : ∀ {τ : ℝ}, 1 ≤ τ →
      (Summable (fun u ↦ sumOp C γ u ^ (1 / τ)) ↔ Summable (fun u ↦ γ u ^ (1 / τ))) :=
    fun {τ} hτ ↦
      ⟨fun hup ↦ (isSummableWeight_of_isFiniteOrderWeight_iff (Real.rpow_pos_of_pos hC _)
          (hfo.rpow (zero_lt_one.trans_le hτ))).mp
          (isSummableWeight_rpow_of_summable_sumOp hC (zero_lt_one.trans_le hτ) hS hup),
        fun hrpow ↦ summable_sumOp_rpow_of_isSummableWeight hC hτ hS <|
          (isSummableWeight_of_isFiniteOrderWeight_iff (by positivity)
            (hfo.rpow (zero_lt_one.trans_le hτ))).mpr hrpow⟩
  have hdec_up1 : (1 : ℝ≥0∞) ≤ weightDecay (sumOp C γ) := one_le_weightDecay_of_summable <| by
    simpa only [div_one, Real.rpow_one] using
      (hequiv le_rfl).mpr (by simpa only [div_one, Real.rpow_one] using hsum_γ)
  have hle_of : ∀ {a b : Subset .inf → ℝ}, (1 : ℝ≥0∞) ≤ weightDecay b →
      (∀ {τ : ℝ}, 1 < τ → Summable (fun u ↦ a u ^ (1 / τ)) →
        Summable (fun u ↦ b u ^ (1 / τ))) → weightDecay a ≤ weightDecay b := by
    intro a b hb1 himp; rw [weightDecay_def]
    refine sSup_le fun σ ⟨hσ0, hσtop, hsum_σ⟩ ↦ ?_
    rcases le_or_gt σ 1 with hσ1 | hσ1
    · exact hσ1.trans hb1
    · exact le_weightDecay_of_summable hσ0 hσtop <| himp
        (by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hσtop).mpr hσ1) hsum_σ
  exact ⟨le_antisymm (hle_of hdec1 fun hτ ↦ (hequiv hτ.le).mp)
    (hle_of hdec_up1 fun hτ ↦ (hequiv hτ.le).mpr), hdec1⟩

end Papers.arxiv_2604_27160
