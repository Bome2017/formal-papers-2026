module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt McClinton, "On the $q$-multiplicity of
   sums of distinct simple roots of $\mathfrak{sl}_{r+1}(\mathbb{C})$", arXiv:2603.20053 (v1),
   https://arxiv.org/abs/2603.20053 (`arXiv:2603.20053v1`). Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20053.RankTwoBlocks

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

/-!
# Multiplicative Factorization and Main $q$-Multiplicity Formula

Formalization of Section 4 of Matt McClinton, *"On the
$q$-multiplicity of sums of distinct simple roots of $\mathfrak{sl}_{r+1}(\mathbb{C})$"*
(`arXiv:2603.20053v1`), together with the classical $q = 1$ specialization and compiling
source-errata counterexamples:

* `slComplementBlockFactor`, `slAltSetIntervalSlice`, `slComplementBlockFactor_eq_sum_slAltSet`,
  `slQMult_alphaSubset_eq_prod_complementIntervals`, and
  `slQMult_alphaSubset_eq_prod_slAltSet_complementIntervals`: Lemma 4.1
  (`\label{lemma: mu a sum of positive roots turns KWMF into a product}`, Equation `(5)`
  `\label{eq:KWMF into a product}`), factoring $m_q(\tilde{\alpha}_r, \alpha_I)$ over the maximal
  intervals $[i'_x, j'_x]$ of $I^c = [1, r] \setminus I$ with nonconsecutive subsets
  $\mathcal{I}_x \subseteq [i'_x, j'_x] \setminus \{1, r\}$.
* `factor_left_edge_eq_slQMult`,
  `factor_middle_gap_eq_slQMult`,
  `factor_right_edge_eq_slQMult`, and
  `complementInterval_factors_eq_slQMult`: Theorem 4.2,
  identifying the left-edge, interior-gap, and right-edge factors with lower-rank $q$-multiplicities
  $m_q(\tilde{\alpha}_{i_1}, \alpha_{i_1})$,
  $m_q(\tilde{\alpha}_{i_{x+1}-j_x+1}, \alpha_1 + \alpha_{i_{x+1}-j_x+1})$, and
  $m_q(\tilde{\alpha}_{r-j_{n(I)}+1}, \alpha_1)$.
* `slQMult_alphaSubset`: Theorem 1.5 / Corollary 4.3,
  $m_q(\tilde{\alpha}_r, \alpha_I) = (X - 1)^{n(I) - 1} X^{r - |I| - n(I) + 1}$.
* `kostantMultiplicity_alphaSubset`: classical $q = 1$ specialization (Section 1, line 88),
  $m(\tilde{\alpha}_r, \alpha_I) = 1$ when $n(I) = 1$ and $0$ when $n(I) \ge 2$.
* `errata_def1_1_adjacent_intervals` (Definition 1.1, line 116),
  `errata_cor1_3_interior_index_bound` (Corollary 1.3, lines 142 & 367),
  `errata_lemma2_4_middle_case` (Lemma 2.4, line 228), and
  `errata_lemma4_1_boundary_exclusion` (Lemma 4.1 Eq. `(5)`, lines 703–705): compiling
  counterexamples on genuine carriers for the four items documented in
  `README.md#formalization-notes`.

## Source correspondence

Corresponds to Section 1 Theorem 1.5 / Corollary 4.3 (lines 157–163) and Section 4 (lines 693–1051)
of `weightmultpaper.tex` (`arXiv:2603.20053v1`).

## Formalization Notes

In Lemma 4.1 (`\label{lemma: mu a sum of positive roots turns KWMF into a product}`, lines 703–705),
Equation `(5)` writes $\mathcal{I}_x \subseteq [i'_x, j'_x]$ without explicitly excluding
$\{1, r\}$, whereas Proposition 2.1, Theorem 2.6, and the proof of Theorem 4.2 (lines 788, 793,
868) exclude $1$ and $r$ from $\mathcal{I}_1$ and $\mathcal{I}_{n(I^c)}$. We formalize both the
subset-indexed product over $[i'_x, j'_x] \setminus \{1, r\}$
(`slQMult_alphaSubset_eq_prod_complementIntervals`) and the Weyl-alternation-set-filtered product
(`slQMult_alphaSubset_eq_prod_slAltSet_complementIntervals`), and exhibit the rank-$2$
counterexample `errata_lemma4_1_boundary_exclusion`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2603_20053

open TauCeti LieAlgebra LieAlgebra.SpecialLinear RootPairing

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Nonconsecutive reflection products on all of `[1, r]` -/

/-- Abstract word action on indexed vectors `g : ℕ → M` for a pairwise non-adjacent word `L`
supported in `[1, r]`: avoids unfolding `slWeight r` during `Finset`/`List` inductions. -/
private lemma abstract_word_smul_of_nonadj {G M : Type*} [Monoid G] [AddCommGroup M]
    [DistribMulAction G M] {r : ℕ} (s : ℕ → G) (g : ℕ → M)
    (hact : ∀ i j, 1 ≤ i → i ≤ r → 1 ≤ j → j ≤ r →
      s i • g j = if j = i then -g i else if j + 1 = i ∨ i + 1 = j then g j + g i else g j)
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) (L : List ℕ)
    (hL_mem : ∀ x ∈ L, 1 ≤ x ∧ x ≤ r)
    (hL_pw : L.Pairwise (fun x y ↦ x + 1 < y ∨ y + 1 < x)) :
    (k ∈ L → (L.map s).prod • g k = -g k) ∧
    (k ∉ L → (L.map s).prod • g k =
      g k + ∑ x ∈ L.toFinset.filter (fun x ↦ k + 1 = x ∨ x + 1 = k), g x) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha_b := hL_mem a List.mem_cons_self
    have hL_b : ∀ x ∈ L, 1 ≤ x ∧ x ≤ r := fun x hx ↦ hL_mem x (List.mem_cons_of_mem a hx)
    obtain ⟨hpw_head, hpw_tail⟩ := List.pairwise_cons.mp hL_pw
    have ha_notMem : a ∉ L := fun h ↦ by have := hpw_head a h; omega
    obtain ⟨ih_in, ih_out⟩ := ih hL_b hpw_tail
    constructor
    · intro hk_cons
      rcases List.mem_cons.mp hk_cons with rfl | hkL
      · rw [List.map_cons, List.prod_cons, mul_smul, ih_out ha_notMem]
        have hemp : L.toFinset.filter (fun x ↦ k + 1 = x ∨ x + 1 = k) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
            obtain ⟨hxL, _⟩ := Finset.mem_filter.mp hx
            have := hpw_head x (List.mem_toFinset.mp hxL)
            omega
        rw [hemp, Finset.sum_empty, add_zero, hact k k hk1 hkr hk1 hkr, ite_eq_left rfl]
      · rw [List.map_cons, List.prod_cons, mul_smul, ih_in hkL, smul_neg,
          hact a k ha_b.1 ha_b.2 hk1 hkr]
        have hnon := hpw_head k hkL
        have hka : k ≠ a := by omega
        have hnadj : ¬ (k + 1 = a ∨ a + 1 = k) := by omega
        rw [ite_eq_right hka, ite_eq_right hnadj]
    · intro hk_not
      have hka : k ≠ a := fun h ↦ hk_not (h ▸ List.mem_cons_self)
      have hkL : k ∉ L := fun h ↦ hk_not (List.mem_cons_of_mem a h)
      rw [List.map_cons, List.prod_cons, mul_smul, ih_out hkL, smul_add, Finset.smul_sum,
        hact a k ha_b.1 ha_b.2 hk1 hkr, ite_eq_right hka]
      have hfix : ∀ x ∈ L.toFinset.filter (fun x ↦ k + 1 = x ∨ x + 1 = k),
          s a • g x = g x := by
        intro x hx
        have hxL := List.mem_toFinset.mp (Finset.mem_filter.mp hx).1
        have hxb := hL_b x hxL
        have hax := hpw_head x hxL
        rw [hact a x ha_b.1 ha_b.2 hxb.1 hxb.2,
          ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [Finset.sum_congr rfl hfix, List.toFinset_cons, Finset.filter_insert]
      by_cases hadj : k + 1 = a ∨ a + 1 = k
      · rw [ite_eq_left hadj, ite_eq_left hadj,
          Finset.sum_insert (fun h ↦ ha_notMem (List.mem_toFinset.mp (Finset.mem_filter.mp h).1))]
        abel
      · rw [ite_eq_right hadj, ite_eq_right hadj]

private lemma sum_two_indicator_eq_zero {M : Type*} [AddCommGroup M] [Module ℂ M] {r k : ℕ}
    (g : ℕ → M) (hk : k ∈ Finset.Icc 1 r) {A : Finset ℕ} (hA_sub : A ⊆ Finset.Icc 1 r)
    (hk_notA : k ∉ A) (heq : g k + ∑ x ∈ A, g x = -g k) :
    ∑ m ∈ Finset.Icc 1 r, (if m = k then (2 : ℂ) else if m ∈ A then 1 else 0) • g m = 0 := by
  rw [← Finset.insert_erase hk, Finset.sum_insert (Finset.notMem_erase k _), ite_eq_left rfl]
  have hA_er : A ⊆ (Finset.Icc 1 r).erase k := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hk_notA (h ▸ hx), hA_sub hx⟩
  rw [← Finset.sum_subset hA_er (fun m hm hnotA ↦ by
    obtain ⟨hmk, _⟩ := Finset.mem_erase.mp hm
    rw [ite_eq_right hmk, ite_eq_right hnotA, zero_smul])]
  have hcongr : ∑ x ∈ A, (if x = k then (2 : ℂ) else if x ∈ A then 1 else 0) • g x =
      ∑ x ∈ A, g x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxk : x ≠ k := fun h ↦ hk_notA (h ▸ hx)
    rw [ite_eq_right hxk, ite_eq_left hx, one_smul]
  rw [hcongr, two_smul, add_assoc, heq, add_neg_cancel]

private lemma abstract_mem_nonconsec_iff_smul_neg {G M : Type*} [Monoid G] [AddCommGroup M]
    [DistribMulAction G M] [Module ℂ M] {r : ℕ} (s : ℕ → G) (g : ℕ → M)
    (hact : ∀ i j, 1 ≤ i → i ≤ r → 1 ≤ j → j ≤ r →
      s i • g j = if j = i then -g i else if j + 1 = i ∨ i + 1 = j then g j + g i else g j)
    (hindep : ∀ (d : ℕ → ℂ), ∑ m ∈ Finset.Icc 1 r, d m • g m = 0 →
      ∀ k, 1 ≤ k → k ≤ r → d k = 0)
    {T : Finset ℕ} (hT_sub : T ⊆ Finset.Icc 1 r) (hT_nc : T.IsNonconsecutive)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 r) :
    k ∈ T ↔ ((T.sort (· ≤ ·)).map s).prod • g k = -g k := by
  obtain ⟨hk1, hkr⟩ := Finset.mem_Icc.mp hk
  have hL_mem : ∀ x ∈ T.sort (· ≤ ·), 1 ≤ x ∧ x ≤ r :=
    fun x hx ↦ Finset.mem_Icc.mp (hT_sub ((Finset.mem_sort (· ≤ ·)).mp hx))
  have hL_pw : (T.sort (· ≤ ·)).Pairwise (fun x y ↦ x + 1 < y ∨ y + 1 < x) := by
    have hle := T.pairwise_sort (· ≤ ·)
    have hnd := T.sort_nodup (· ≤ ·)
    have hlt : (T.sort (· ≤ ·)).Pairwise (· < ·) :=
      (hle.and hnd).imp fun h ↦ lt_of_le_of_ne h.1 h.2
    have hgap := (Finset.isNonconsecutive_iff_forall_add_two_le T).mp hT_nc
    rw [List.pairwise_iff_getElem] at hlt ⊢
    intro i j hi hj hij
    have hlt_ij := hlt i j hi hj hij
    have hiT : (T.sort (· ≤ ·))[i] ∈ T := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    have hjT : (T.sort (· ≤ ·))[j] ∈ T := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
    have h2 := hgap _ hiT _ hjT hlt_ij
    exact Or.inl (by omega)
  obtain ⟨hin, hout⟩ := abstract_word_smul_of_nonadj s g hact hk1 hkr (T.sort (· ≤ ·)) hL_mem hL_pw
  constructor
  · intro hkT
    exact hin ((Finset.mem_sort (· ≤ ·)).mpr hkT)
  · intro hneg
    by_contra hk_not
    have hout' := hout (fun h ↦ hk_not ((Finset.mem_sort (· ≤ ·)).mp h))
    have htoF : (T.sort (· ≤ ·)).toFinset = T := by ext x; simp
    rw [htoF] at hout'
    have hA_sub : T.filter (fun x ↦ k + 1 = x ∨ x + 1 = k) ⊆ Finset.Icc 1 r :=
      fun x hx ↦ hT_sub (Finset.mem_filter.mp hx).1
    have hk_notA : k ∉ T.filter (fun x ↦ k + 1 = x ∨ x + 1 = k) :=
      fun h ↦ hk_not (Finset.mem_filter.mp h).1
    have hsum_zero := sum_two_indicator_eq_zero g hk hA_sub hk_notA (hout'.symm.trans hneg)
    have hc := hindep
      (fun m ↦ if m = k then (2 : ℂ) else
        if m ∈ T.filter (fun x ↦ k + 1 = x ∨ x + 1 = k) then 1 else 0)
      hsum_zero k hk1 hkr
    rw [ite_eq_left rfl] at hc
    exact two_ne_zero hc

private lemma abstract_nonconsecProd_injOn_Icc_one {G M : Type*} [Monoid G] [AddCommGroup M]
    [DistribMulAction G M] [Module ℂ M] {r : ℕ} (s : ℕ → G) (g : ℕ → M)
    (hact : ∀ i j, 1 ≤ i → i ≤ r → 1 ≤ j → j ≤ r →
      s i • g j = if j = i then -g i else if j + 1 = i ∨ i + 1 = j then g j + g i else g j)
    (hindep : ∀ (d : ℕ → ℂ), ∑ m ∈ Finset.Icc 1 r, d m • g m = 0 →
      ∀ k, 1 ≤ k → k ≤ r → d k = 0)
    {T₁ T₂ : Finset ℕ} (hT₁ : T₁ ∈ (Finset.Icc 1 r).nonconsecutiveSubsets)
    (hT₂ : T₂ ∈ (Finset.Icc 1 r).nonconsecutiveSubsets)
    (heq : ((T₁.sort (· ≤ ·)).map s).prod = ((T₂.sort (· ≤ ·)).map s).prod) :
    T₁ = T₂ := by
  rw [Finset.mem_nonconsecutiveSubsets_iff] at hT₁ hT₂
  ext k
  by_cases hk : k ∈ Finset.Icc 1 r
  · rw [abstract_mem_nonconsec_iff_smul_neg s g hact hindep hT₁.1 hT₁.2 hk,
      abstract_mem_nonconsec_iff_smul_neg s g hact hindep hT₂.1 hT₂.2 hk, heq]
  · exact ⟨fun h1 ↦ absurd (hT₁.1 h1) hk, fun h2 ↦ absurd (hT₂.1 h2) hk⟩

/-- Injectivity of `T ↦ slNonconsecProd r T` on all nonconsecutive subsets of `[1, r]`. -/
theorem slNonconsecProd_injOn_Icc_one (r : ℕ) :
    Set.InjOn (slNonconsecProd r) ↑(Finset.Icc 1 r).nonconsecutiveSubsets := by
  intro T₁ hT₁ T₂ hT₂ heq
  have heq' : ((T₁.sort (· ≤ ·)).map (slSimpleRefl r)).prod =
      ((T₂.sort (· ≤ ·)).map (slSimpleRefl r)).prod :=
    (slWordProd_def r _).symm.trans
      ((slNonconsecProd_def r T₁).symm.trans
        (heq.trans ((slNonconsecProd_def r T₂).trans (slWordProd_def r _))))
  exact abstract_nonconsecProd_injOn_Icc_one (slSimpleRefl r) (alphaSimple r)
    (fun _ _ hi1 hir hj1 hjr ↦ slSimpleRefl_smul_alphaSimple hi1 hir hj1 hjr)
    (fun d hd m hm1 hmr ↦ coeff_eq_zero_of_sum_alphaSimple_eq_zero r d hd hm1 hmr)
    (Finset.mem_coe.mp hT₁) (Finset.mem_coe.mp hT₂) heq'

/-! ### Section 4, Lemma 4.1: Product factorization over complement intervals -/

/-- The alternating block factor associated to an interval `[a, b]` of $I^c = [1, r] \setminus I$,
summing over nonconsecutive subsets $\mathcal{I} \subseteq [a, b] \setminus \{1, r\}$:
\[
  \sum_{\mathcal{I} \in \mathrm{NC}([a, b] \setminus \{1, r\})}
    (-1)^{|\mathcal{I}|}\, \wp_q\!\left(\alpha_{a,b} - \alpha_{\mathcal{I}}\right).
\] -/
noncomputable def slComplementBlockFactor (r a b : ℕ) : Polynomial ℤ :=
  ∑ S ∈ (Finset.Icc a b \ ({1, r} : Finset ℕ)).nonconsecutiveSubsets,
    (-1 : ℤ) ^ S.card • slWPQ r (alphaInterval r a b - alphaSubset r S)

theorem slComplementBlockFactor_def (r a b : ℕ) :
    slComplementBlockFactor r a b =
      ∑ S ∈ (Finset.Icc a b \ ({1, r} : Finset ℕ)).nonconsecutiveSubsets,
        (-1 : ℤ) ^ S.card • slWPQ r (alphaInterval r a b - alphaSubset r S) := by
  rw [slComplementBlockFactor]

/-- Rewriting `slComplementBlockFactor r a b` as a subset-complement sum
$\sum_{S \in \mathrm{NC}([a, b] \setminus \{1, r\})} (-1)^{|S|} \wp_q(\alpha_{[a, b] \setminus S})$.
-/
theorem slComplementBlockFactor_eq_sum_sdiff (r a b : ℕ) :
    slComplementBlockFactor r a b =
      ∑ S ∈ (Finset.Icc a b \ ({1, r} : Finset ℕ)).nonconsecutiveSubsets,
        (-1 : ℤ) ^ S.card • slWPQ r (alphaSubset r (Finset.Icc a b \ S)) := by
  rw [slComplementBlockFactor_def]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hS_sub : S ⊆ Finset.Icc a b :=
    fun x hx ↦ (Finset.mem_sdiff.mp ((Finset.mem_nonconsecutiveSubsets_iff.mp hS).1 hx)).1
  rw [alphaSubset_sdiff hS_sub, alphaSubset_Icc]

/-- The slice of Weyl alternation set elements in $\mathcal{A}(\tilde{\alpha}_r, \alpha_I)$
expressible as $\prod_{i \in S} s_i$ for a nonconsecutive subset $S \subseteq [a, b]$. -/
noncomputable def slAltSetIntervalSlice (r : ℕ) (I : Finset ℕ) (a b : ℕ) :
    Finset (slWeylGroup r) :=
  let _ : DecidablePred (fun w : slWeylGroup r ↦
    ∃ S ∈ (Finset.Icc a b).nonconsecutiveSubsets, w = slNonconsecProd r S) := Classical.decPred _
  (slAltSet r (slHighestRoot r) (alphaSubset r I)).filter
    (fun w ↦ ∃ S ∈ (Finset.Icc a b).nonconsecutiveSubsets, w = slNonconsecProd r S)

theorem mem_slAltSetIntervalSlice_iff {r : ℕ} {I : Finset ℕ} {a b : ℕ}
    {w : slWeylGroup r} :
    w ∈ slAltSetIntervalSlice r I a b ↔
      w ∈ slAltSet r (slHighestRoot r) (alphaSubset r I) ∧
        ∃ S ∈ (Finset.Icc a b).nonconsecutiveSubsets, w = slNonconsecProd r S := by
  let _ : DecidablePred (fun w : slWeylGroup r ↦
    ∃ S ∈ (Finset.Icc a b).nonconsecutiveSubsets, w = slNonconsecProd r S) := Classical.decPred _
  change w ∈ (slAltSet r (slHighestRoot r) (alphaSubset r I)).filter _ ↔ _
  exact Finset.mem_filter

/-- Rewriting `slComplementBlockFactor r a b` directly as a sum over Weyl alternation set elements
$\sigma \in \mathcal{A}(\tilde{\alpha}_r, \alpha_I)$ of the form $\sigma = \prod_{i \in S} s_i$ with
$S \subseteq [a, b]$ nonconsecutive. Because $s_1, s_r \notin \mathcal{A}(\tilde{\alpha}_r,
\alpha_I)$, membership in `slAltSetIntervalSlice r I a b` automatically enforces
$S \subseteq [a, b] \setminus \{1, r\}$. -/
theorem slComplementBlockFactor_eq_sum_slAltSet {r a b : ℕ} {I : Finset ℕ}
    (hI : I ⊆ Finset.Icc 1 r) (hab_sub : Finset.Icc a b ⊆ Finset.Icc 1 r \ I) :
    slComplementBlockFactor r a b =
      ∑ w ∈ slAltSetIntervalSlice r I a b,
        (slSign r w : ℤ) •
          slWPQ r (alphaInterval r a b -
            (slHighestRoot r - slDotAction r w (slHighestRoot r))) := by
  rw [slComplementBlockFactor_def]
  have hdom_eq : Finset.Icc a b \ ({1, r} : Finset ℕ) =
      (Finset.Icc 2 (r - 1) \ I) ∩ Finset.Icc a b := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_inter]
    constructor
    · rintro ⟨hx_ab, hx_ne⟩
      have hx_c := Finset.mem_sdiff.mp (hab_sub (Finset.mem_Icc.mpr hx_ab))
      have hx_1r := Finset.mem_Icc.mp hx_c.1
      exact ⟨⟨⟨by omega, by omega⟩, hx_c.2⟩, hx_ab⟩
    · rintro ⟨⟨⟨hx2, hxr1⟩, _⟩, hx_ab⟩
      exact ⟨hx_ab, by omega⟩
  refine Finset.sum_bij (fun S _ ↦ slNonconsecProd r S)
    (fun S hS ↦ ?_)
    (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_)
    (fun w hw ↦ ?_)
    (fun S hS ↦ ?_)
  · obtain ⟨hS_sub, hS_nc⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hS
    rw [hdom_eq] at hS_sub
    have hS_alt : S ⊆ Finset.Icc 2 (r - 1) \ I := fun x hx ↦ (Finset.mem_inter.mp (hS_sub hx)).1
    have hS_ab : S ⊆ Finset.Icc a b := fun x hx ↦ (Finset.mem_inter.mp (hS_sub hx)).2
    exact mem_slAltSetIntervalSlice_iff.mpr
      ⟨(mem_slAltSet_alphaSubset_iff hI).mpr
        ⟨S, Finset.mem_nonconsecutiveSubsets_iff.mpr ⟨hS_alt, hS_nc⟩, rfl⟩,
       ⟨S, Finset.mem_nonconsecutiveSubsets_iff.mpr ⟨hS_ab, hS_nc⟩, rfl⟩⟩
  · obtain ⟨h1, hnc1⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hS₁
    obtain ⟨h2, hnc2⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hS₂
    rw [hdom_eq] at h1 h2
    have hs1 : S₁ ⊆ Finset.Icc 2 (r - 1) :=
      fun x hx ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp (h1 hx)).1).1
    have hs2 : S₂ ⊆ Finset.Icc 2 (r - 1) :=
      fun x hx ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp (h2 hx)).1).1
    exact slNonconsecProd_injOn r
      (Finset.mem_coe.mpr (Finset.mem_nonconsecutiveSubsets_iff.mpr ⟨hs1, hnc1⟩))
      (Finset.mem_coe.mpr (Finset.mem_nonconsecutiveSubsets_iff.mpr ⟨hs2, hnc2⟩))
      heq
  · obtain ⟨hw_alt, ⟨S_ab, hS_ab, hw_eq⟩⟩ := mem_slAltSetIntervalSlice_iff.mp hw
    obtain ⟨S_alt, hS_alt, hw_eq'⟩ := (mem_slAltSet_alphaSubset_iff hI).mp hw_alt
    obtain ⟨hsub_alt, hnc_alt⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hS_alt
    obtain ⟨hsub_ab, hnc_ab⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hS_ab
    have h1_1r : S_alt ⊆ Finset.Icc 1 r := fun x hx ↦ by
      have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp (hsub_alt hx)).1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h2_1r : S_ab ⊆ Finset.Icc 1 r := fun x hx ↦
      (Finset.mem_sdiff.mp (hab_sub (hsub_ab hx))).1
    have hS_eq : S_alt = S_ab := slNonconsecProd_injOn_Icc_one r
      (Finset.mem_coe.mpr (Finset.mem_nonconsecutiveSubsets_iff.mpr ⟨h1_1r, hnc_alt⟩))
      (Finset.mem_coe.mpr (Finset.mem_nonconsecutiveSubsets_iff.mpr ⟨h2_1r, hnc_ab⟩))
      (hw_eq'.symm.trans hw_eq)
    subst hS_eq
    refine ⟨S_alt, Finset.mem_nonconsecutiveSubsets_iff.mpr ⟨?_, hnc_alt⟩, hw_eq'.symm⟩
    rw [hdom_eq]
    exact Finset.subset_inter hsub_alt hsub_ab
  · obtain ⟨hS_sub, hS_nc⟩ := Finset.mem_nonconsecutiveSubsets_iff.mp hS
    rw [hdom_eq] at hS_sub
    have hS_2 : S ⊆ Finset.Icc 2 (r - 1) :=
      fun x hx ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hS_sub hx)).1).1
    rw [slSign_slNonconsecProd hS_2 hS_nc, slNonconsecProd_dotAction_slHighestRoot hS_2 hS_nc,
      sub_sub_cancel]

private lemma pairwise_of_isChain_gap {L : List (ℕ × ℕ)} (hle : ∀ p ∈ L, p.1 ≤ p.2)
    (h : L.IsChain (fun p q : ℕ × ℕ ↦ p.2 + 2 ≤ q.1)) :
    L.Pairwise (fun p q : ℕ × ℕ ↦ p.2 + 2 ≤ q.1) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases L with
    | nil => simp
    | cons b L' =>
      rw [List.isChain_cons_cons] at h
      have hle_tail : ∀ p ∈ b :: L', p.1 ≤ p.2 := fun p hp ↦ hle p (List.mem_cons_of_mem a hp)
      have ih' := ih hle_tail h.2
      rw [List.pairwise_cons]
      refine ⟨fun c hc ↦ ?_, ih'⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · have hbc := (List.pairwise_cons.mp ih').1 c hc
        have hble : b.1 ≤ b.2 := hle_tail b List.mem_cons_self
        omega

private lemma zip_tail_isChain {α : Type*} {R : α → α → Prop} {L : List α}
    (h : L.IsChain R) : ∀ pq ∈ L.zip L.tail, R pq.1 pq.2 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases L with
    | nil => simp
    | cons b L' =>
      rw [List.isChain_cons_cons] at h
      intro pq hpq
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hpq
      rcases hpq with rfl | hpq
      · exact h.1
      · exact ih h.2 pq hpq

/-! ### Multiplicative factorization over complement intervals
(Lemma 4.1 `\label{lemma: mu a sum of positive roots turns KWMF into a product}` and
Equation `(5)` `\label{eq:KWMF into a product}`) -/

/-- For any $I \subseteq [1, r]$ ($r \ge 1$) with complement interval partition
$I^c = [1, r] \setminus I = \bigsqcup_{x=1}^{n(I^c)} [i'_x, j'_x]$,
\[
  m_q(\tilde{\alpha}_r, \alpha_I)
    = \prod_{(i'_x, j'_x) \in \mathrm{part}(I^c)}
        \sum_{\mathcal{I}_x \in \mathrm{NC}([i'_x, j'_x] \setminus \{1, r\})}
          (-1)^{|\mathcal{I}_x|}\,
          \wp_q\!\left(\alpha_{i'_x, j'_x} - \alpha_{\mathcal{I}_x}\right).
\] -/
theorem slQMult_alphaSubset_eq_prod_complementIntervals {r : ℕ} {I : Finset ℕ}
    (hI : I ⊆ Finset.Icc 1 r) :
    slQMult r (slHighestRoot r) (alphaSubset r I) =
      (((Finset.Icc 1 r \ I).intervalPartition).map
        (fun p : ℕ × ℕ ↦ slComplementBlockFactor r p.1 p.2)).prod := by
  rw [slQMult_alphaSubset_eq_sum_nonconsecutive hI]
  set Ic := Finset.Icc 1 r \ I
  have hIc_sub : Ic ⊆ Finset.Icc 1 r := Finset.sdiff_subset
  let foldIcc : List (ℕ × ℕ) → Finset ℕ := fun L ↦
    (L.map (fun p : ℕ × ℕ ↦ Finset.Icc p.1 p.2)).foldr (· ∪ ·) (∅ : Finset ℕ)
  let foldDom : List (ℕ × ℕ) → Finset ℕ := fun L ↦
    (L.map (fun p : ℕ × ℕ ↦ Finset.Icc p.1 p.2 \ ({1, r} : Finset ℕ))).foldr
      (· ∪ ·) (∅ : Finset ℕ)
  have hmem_foldr_Icc : ∀ (L : List (ℕ × ℕ)) (x : ℕ),
      x ∈ foldIcc L ↔ ∃ p ∈ L, x ∈ Finset.Icc p.1 p.2 := by
    intro L x
    induction L with
    | nil => simp [foldIcc]
    | cons p L ih =>
      simp only [foldIcc, List.map_cons, List.foldr_cons, Finset.mem_union, List.mem_cons] at ih ⊢
      rw [ih]
      exact ⟨fun h ↦ h.elim (fun hp ↦ ⟨p, Or.inl rfl, hp⟩) (fun ⟨q, hq, hxq⟩ ↦ ⟨q, Or.inr hq, hxq⟩),
        fun ⟨q, hq, hxq⟩ ↦ hq.elim (fun h ↦ Or.inl (h ▸ hxq)) (fun h ↦ Or.inr ⟨q, h, hxq⟩)⟩
  have hmem_foldr_dom : ∀ (L : List (ℕ × ℕ)) (x : ℕ),
      x ∈ foldDom L ↔ ∃ p ∈ L, x ∈ Finset.Icc p.1 p.2 \ ({1, r} : Finset ℕ) := by
    intro L x
    induction L with
    | nil => simp [foldDom]
    | cons p L ih =>
      simp only [foldDom, List.map_cons, List.foldr_cons, Finset.mem_union, List.mem_cons] at ih ⊢
      rw [ih]
      exact ⟨fun h ↦ h.elim (fun hp ↦ ⟨p, Or.inl rfl, hp⟩) (fun ⟨q, hq, hxq⟩ ↦ ⟨q, Or.inr hq, hxq⟩),
        fun ⟨q, hq, hxq⟩ ↦ hq.elim (fun h ↦ Or.inl (h ▸ hxq)) (fun h ↦ Or.inr ⟨q, h, hxq⟩)⟩
  have hIc_eq : Ic = foldIcc Ic.intervalPartition := by
    ext x
    rw [Finset.mem_iff_exists_mem_intervalPartition, hmem_foldr_Icc]
  have hdom_eq : Finset.Icc 2 (r - 1) \ I = foldDom Ic.intervalPartition := by
    ext x
    rw [hmem_foldr_dom]
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hx2, hxr1⟩, hxI⟩
      have hxIc : x ∈ Ic := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hxI⟩
      obtain ⟨p, hp, hxp⟩ := Finset.mem_iff_exists_mem_intervalPartition.mp hxIc
      exact ⟨p, hp, Finset.mem_Icc.mp hxp, by omega⟩
    · rintro ⟨p, hp, hxp, hx_ne⟩
      have hxIc : x ∈ Ic :=
        Finset.mem_iff_exists_mem_intervalPartition.mpr ⟨p, hp, Finset.mem_Icc.mpr hxp⟩
      obtain ⟨hx1r, hxI⟩ := Finset.mem_sdiff.mp hxIc
      have := Finset.mem_Icc.mp hx1r
      exact ⟨⟨by omega, by omega⟩, hxI⟩
  have hcongr_Ic : ∀ S ∈ (Finset.Icc 2 (r - 1) \ I).nonconsecutiveSubsets,
      Finset.Icc 1 r \ (I ∪ S) = foldIcc Ic.intervalPartition \ S := by
    intro S _; rw [← hIc_eq]; ext x
    simp only [Ic, Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [Finset.sum_congr rfl fun S hS ↦ by rw [hcongr_Ic S hS], hdom_eq]
  have hlist_prod : ∀ L : List (ℕ × ℕ),
      (∀ p ∈ L, p.1 ≤ p.2) →
      L.IsChain (fun p q : ℕ × ℕ ↦ p.2 + 2 ≤ q.1) →
      (∀ p ∈ L, Finset.Icc p.1 p.2 ⊆ Finset.Icc 1 r) →
      (∑ S ∈ (foldDom L).nonconsecutiveSubsets,
        (-1 : ℤ) ^ S.card • slWPQ r (alphaSubset r (foldIcc L \ S))) =
        (L.map (fun p : ℕ × ℕ ↦ slComplementBlockFactor r p.1 p.2)).prod := by
    intro L
    induction L with
    | nil =>
      intro _ _ _
      simp [foldDom, foldIcc]
    | cons p L ih =>
      intro hle hch hsub_all
      have hpw := pairwise_of_isChain_gap hle hch
      have hpw_cons := List.pairwise_cons.mp hpw
      have hle_L : ∀ q ∈ L, q.1 ≤ q.2 := fun q hq ↦ hle q (List.mem_cons_of_mem p hq)
      have hch_L : L.IsChain (fun u v : ℕ × ℕ ↦ u.2 + 2 ≤ v.1) := by
        cases L with
        | nil => simp
        | cons q L' => exact (List.isChain_cons_cons.mp hch).2
      have hsub_L : ∀ q ∈ L, Finset.Icc q.1 q.2 ⊆ Finset.Icc 1 r :=
        fun q hq ↦ hsub_all q (List.mem_cons_of_mem p hq)
      let dom_p := Finset.Icc p.1 p.2 \ ({1, r} : Finset ℕ)
      have hsep_dom : ∀ a ∈ dom_p, ∀ b ∈ foldDom L, a + 1 < b := by
        intro a ha b hb
        have ha_p := Finset.mem_Icc.mp (Finset.mem_sdiff.mp ha).1
        obtain ⟨q, hq, hbq⟩ := (hmem_foldr_dom L b).mp hb
        have hb_q := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hbq).1
        have hpq := hpw_cons.1 q hq
        omega
      have hcons_dom : foldDom (p :: L) = dom_p ∪ foldDom L := rfl
      have hcons_icc : foldIcc (p :: L) = Finset.Icc p.1 p.2 ∪ foldIcc L := rfl
      rw [hcons_dom, hcons_icc, List.map_cons, List.prod_cons,
        sum_nonconsec_union_mul hsep_dom _
          (fun S₁ ↦ (-1 : ℤ) ^ S₁.card • slWPQ r (alphaSubset r (Finset.Icc p.1 p.2 \ S₁)))
          (fun S₂ ↦ (-1 : ℤ) ^ S₂.card • slWPQ r (alphaSubset r (foldIcc L \ S₂)))
          (fun S₁ hS₁ S₂ hS₂ ↦ ?_)]
      · rw [← slComplementBlockFactor_eq_sum_sdiff, ih hle_L hch_L hsub_L]
      · have hS₁_sub : S₁ ⊆ Finset.Icc p.1 p.2 := fun x hx ↦
          (Finset.mem_sdiff.mp ((Finset.mem_nonconsecutiveSubsets_iff.mp hS₁).1 hx)).1
        have hS₂_sub : S₂ ⊆ foldIcc L := fun x hx ↦ by
          obtain ⟨q, hq, hxq⟩ := (hmem_foldr_dom L x).mp
            ((Finset.mem_nonconsecutiveSubsets_iff.mp hS₂).1 hx)
          exact (hmem_foldr_Icc L x).mpr ⟨q, hq, (Finset.mem_sdiff.mp hxq).1⟩
        have hsep_blk : ∀ a ∈ Finset.Icc p.1 p.2, ∀ b ∈ foldIcc L, a + 1 < b := by
          intro a ha b hb
          obtain ⟨q, hq, hbq⟩ := (hmem_foldr_Icc L b).mp hb
          have hpq := hpw_cons.1 q hq
          have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hbq; omega
        have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
          absurd (hsep_blk x (hS₁_sub hx1) x (hS₂_sub hx2)) (by omega)
        have hsplit_sdiff : (Finset.Icc p.1 p.2 ∪ foldIcc L) \ (S₁ ∪ S₂) =
            (Finset.Icc p.1 p.2 \ S₁) ∪ (foldIcc L \ S₂) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hp_or_L, hn⟩
            rcases hp_or_L with hxp | hxL
            · exact Or.inl ⟨hxp, fun h1 ↦ hn (Or.inl h1)⟩
            · exact Or.inr ⟨hxL, fun h2 ↦ hn (Or.inr h2)⟩
          · rintro (⟨hxp, hn1⟩ | ⟨hxL, hn2⟩)
            · refine ⟨Or.inl hxp, fun h ↦ h.elim hn1 fun h2 ↦ ?_⟩
              exact absurd (hsep_blk x hxp x (hS₂_sub h2)) (by omega)
            · refine ⟨Or.inr hxL, fun h ↦ h.elim (fun h1 ↦ ?_) hn2⟩
              exact absurd (hsep_blk x (hS₁_sub h1) x hxL) (by omega)
        have hsub1 : Finset.Icc p.1 p.2 \ S₁ ⊆ Finset.Icc 1 r := fun x hx ↦
          hsub_all p List.mem_cons_self (Finset.mem_sdiff.mp hx).1
        have hsub2 : foldIcc L \ S₂ ⊆ Finset.Icc 1 r := fun x hx ↦ by
          obtain ⟨q, hq, hxq⟩ := (hmem_foldr_Icc L x).mp (Finset.mem_sdiff.mp hx).1
          exact hsub_L q hq hxq
        have hsep12 : ∀ a ∈ Finset.Icc p.1 p.2 \ S₁, ∀ b ∈ foldIcc L \ S₂, a + 1 < b :=
          fun a ha b hb ↦ hsep_blk a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1
        rw [Finset.card_union_of_disjoint hdisj12, pow_add, hsplit_sdiff,
          slWPQ_alphaSubset_union_of_separated hsub1 hsub2 hsep12,
          zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul]
        ring
  exact hlist_prod Ic.intervalPartition
    (fun _ hp ↦ Finset.le_of_mem_intervalPartition hp)
    (Finset.isChain_intervalPartition Ic)
    (fun p hp x hx ↦ hIc_sub (Finset.mem_iff_exists_mem_intervalPartition.mpr ⟨p, hp, hx⟩))

/-- For any $I \subseteq [1, r]$ ($r \ge 1$), $m_q(\tilde{\alpha}_r, \alpha_I)$ factors over the
canonical interval partition $(i'_x, j'_x)$ of $I^c = [1, r] \setminus I$ as the product of the
alternating sums over `slAltSetIntervalSlice r I p.1 p.2`. -/
theorem slQMult_alphaSubset_eq_prod_slAltSet_complementIntervals {r : ℕ} {I : Finset ℕ}
    (hI : I ⊆ Finset.Icc 1 r) :
    slQMult r (slHighestRoot r) (alphaSubset r I) =
      (((Finset.Icc 1 r \ I).intervalPartition).map
        (fun p : ℕ × ℕ ↦
          ∑ w ∈ slAltSetIntervalSlice r I p.1 p.2,
            (slSign r w : ℤ) •
              slWPQ r (alphaInterval r p.1 p.2 -
                (slHighestRoot r - slDotAction r w (slHighestRoot r))))).prod := by
  rw [slQMult_alphaSubset_eq_prod_complementIntervals hI]
  congr 1
  refine List.map_congr_left fun p hp ↦ ?_
  have hab_sub : Finset.Icc p.1 p.2 ⊆ Finset.Icc 1 r \ I :=
    fun x hx ↦ Finset.mem_iff_exists_mem_intervalPartition.mpr ⟨p, hp, hx⟩
  exact slComplementBlockFactor_eq_sum_slAltSet hI hab_sub

/-! ### Section 4, Theorem 4.2: Lower-rank $q$-multiplicities -/

/-- If $1 < i_1 \le r$ (so $[1, i_1 - 1]$ is the left-edge complement interval), the block factor
on $[1, i_1 - 1]$ equals the rank-$i_1$ weight $q$-multiplicity
$m_q(\tilde{\alpha}_{i_1}, \alpha_{i_1})$. -/
theorem factor_left_edge_eq_slQMult {r i₁ : ℕ} (hi₁_gt : 1 < i₁) (hi₁_le : i₁ ≤ r) :
    slComplementBlockFactor r 1 (i₁ - 1) =
      slQMult i₁ (slHighestRoot i₁) (alphaSimple i₁ i₁) := by
  rw [slComplementBlockFactor_eq_sum_sdiff]
  have hdom : Finset.Icc 1 (i₁ - 1) \ ({1, r} : Finset ℕ) = Finset.Icc 2 (i₁ - 1) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have halpha : alphaSimple i₁ i₁ = alphaInterval i₁ i₁ i₁ :=
    (alphaSubset_singleton i₁ i₁).symm.trans (by rw [← Finset.Icc_self, alphaSubset_Icc])
  rw [hdom, sum_nonconsec_left_edge (by omega) (by omega), halpha,
    slQMult_alphaInterval (by omega) le_rfl le_rfl, show i₁ - i₁ + i₁ - 1 = i₁ - 1 by omega]

/-- For any interior complement gap $[j_x + 1, i_{x+1} - 1]$ ($1 \le j_x$,
$j_x + 2 \le i_{x+1} \le r$), the block factor equals the rank-$(i_{x+1} - j_x + 1)$ weight
$q$-multiplicity $m_q(\tilde{\alpha}_{i_{x+1} - j_x + 1}, \alpha_1 + \alpha_{i_{x+1} - j_x + 1})$.
-/
theorem factor_middle_gap_eq_slQMult {r jx ix1 : ℕ} (hjx : 1 ≤ jx) (hgap : jx + 2 ≤ ix1)
    (hix1 : ix1 ≤ r) :
    slComplementBlockFactor r (jx + 1) (ix1 - 1) =
      slQMult (ix1 - jx + 1) (slHighestRoot (ix1 - jx + 1))
        (alphaSimple (ix1 - jx + 1) 1 + alphaSimple (ix1 - jx + 1) (ix1 - jx + 1)) := by
  rw [slComplementBlockFactor_eq_sum_sdiff]
  have hdom : Finset.Icc (jx + 1) (ix1 - 1) \ ({1, r} : Finset ℕ) =
      Finset.Icc (jx + 1) (ix1 - 1) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  set m := ix1 - jx + 1
  have ha1 : alphaSimple m 1 = alphaInterval m 1 1 :=
    (alphaSubset_singleton m 1).symm.trans (by rw [← Finset.Icc_self, alphaSubset_Icc])
  have ham : alphaSimple m m = alphaInterval m (1 + (ix1 - jx - 1) + 1) m := by
    have hm_eq : 1 + (ix1 - jx - 1) + 1 = m := by omega
    rw [hm_eq]
    exact (alphaSubset_singleton m m).symm.trans (by rw [← Finset.Icc_self, alphaSubset_Icc])
  rw [hdom, sum_nonconsec_middle_gap (by omega) (by omega) (by omega), ha1, ham,
    slQMult_sum_two_outer_intervals (r := m) (i := 1) (j := ix1 - jx - 1)
      le_rfl (by omega) (by omega) (by omega)]
  have he1 : (ix1 - 1) - (jx + 1) + 1 = ix1 - jx - 1 := by omega
  have he2 : (ix1 - 1) - (jx + 1) = ix1 - jx - 1 - 1 := by omega
  rw [he1, he2]

/-- If $1 \le j_n < r$ (so $[j_n + 1, r]$ is the right-edge complement interval), the block factor
on $[j_n + 1, r]$ equals the rank-$(r - j_n + 1)$ weight $q$-multiplicity
$m_q(\tilde{\alpha}_{r - j_n + 1}, \alpha_1)$. -/
theorem factor_right_edge_eq_slQMult {r jn : ℕ} (hjn_ge : 1 ≤ jn) (hjn_lt : jn < r) :
    slComplementBlockFactor r (jn + 1) r =
      slQMult (r - jn + 1) (slHighestRoot (r - jn + 1)) (alphaSimple (r - jn + 1) 1) := by
  rw [slComplementBlockFactor_eq_sum_sdiff]
  have hdom : Finset.Icc (jn + 1) r \ ({1, r} : Finset ℕ) = Finset.Icc (jn + 1) (r - 1) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  set m := r - jn + 1
  have ha1 : alphaSimple m 1 = alphaInterval m 1 1 :=
    (alphaSubset_singleton m 1).symm.trans (by rw [← Finset.Icc_self, alphaSubset_Icc])
  rw [hdom, sum_nonconsec_right_edge (by omega) (by omega), ha1,
    slQMult_alphaInterval le_rfl le_rfl (by omega), show m - 1 + 1 - 1 = r - jn by omega,
    show r - (jn + 1) + 1 = r - jn by omega]

private lemma mem_zip_tail_mem {α : Type*} {L : List α} {pq : α × α}
    (hpq : pq ∈ L.zip L.tail) : pq.1 ∈ L ∧ pq.2 ∈ L := by
  induction L with
  | nil => simp at hpq
  | cons a L ih =>
    cases L with
    | nil => simp at hpq
    | cons b L' =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hpq
      rcases hpq with rfl | hpq'
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem a List.mem_cons_self⟩
      · obtain ⟨h1, h2⟩ := ih hpq'
        exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩

/-- For any nonempty subset $I \subseteq [1, r]$ with first interval $[i_1, j_1]$ and last
interval $[i_{n(I)}, j_{n(I)}]$, the left-edge, interior-gap, and right-edge complement block
factors equal the corresponding lower-rank weight $q$-multiplicities. -/
theorem complementInterval_factors_eq_slQMult {r : ℕ} {I : Finset ℕ}
    (hI_sub : I ⊆ Finset.Icc 1 r) (hI_ne : I.Nonempty) :
    (1 < (I.intervalPartition.head (Finset.intervalPartition_ne_nil_of_nonempty hI_ne)).1 →
       slComplementBlockFactor r 1
           ((I.intervalPartition.head
             (Finset.intervalPartition_ne_nil_of_nonempty hI_ne)).1 - 1) =
         slQMult
           (I.intervalPartition.head (Finset.intervalPartition_ne_nil_of_nonempty hI_ne)).1
           (slHighestRoot
             (I.intervalPartition.head (Finset.intervalPartition_ne_nil_of_nonempty hI_ne)).1)
           (alphaSimple
             (I.intervalPartition.head (Finset.intervalPartition_ne_nil_of_nonempty hI_ne)).1
             (I.intervalPartition.head (Finset.intervalPartition_ne_nil_of_nonempty hI_ne)).1)) ∧
    (∀ pq ∈ I.intervalPartition.zip I.intervalPartition.tail,
       slComplementBlockFactor r (pq.1.2 + 1) (pq.2.1 - 1) =
         slQMult (pq.2.1 - pq.1.2 + 1) (slHighestRoot (pq.2.1 - pq.1.2 + 1))
           (alphaSimple (pq.2.1 - pq.1.2 + 1) 1 +
             alphaSimple (pq.2.1 - pq.1.2 + 1) (pq.2.1 - pq.1.2 + 1))) ∧
    ((I.intervalPartition.getLast (Finset.intervalPartition_ne_nil_of_nonempty hI_ne)).2 < r →
       slComplementBlockFactor r
           ((I.intervalPartition.getLast
             (Finset.intervalPartition_ne_nil_of_nonempty hI_ne)).2 + 1) r =
         slQMult
           (r - (I.intervalPartition.getLast
             (Finset.intervalPartition_ne_nil_of_nonempty hI_ne)).2 + 1)
           (slHighestRoot
             (r - (I.intervalPartition.getLast
               (Finset.intervalPartition_ne_nil_of_nonempty hI_ne)).2 + 1))
           (alphaSimple
             (r - (I.intervalPartition.getLast
               (Finset.intervalPartition_ne_nil_of_nonempty hI_ne)).2 + 1) 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hi₁
    have hi₁_mem := hI_sub (Finset.head_fst_mem_of_nonempty hI_ne)
    have hi₁_le := (Finset.mem_Icc.mp hi₁_mem).2
    exact factor_left_edge_eq_slQMult hi₁ hi₁_le
  · intro pq hpq
    have hgap := zip_tail_isChain (Finset.isChain_intervalPartition I) pq hpq
    obtain ⟨hp_mem, hq_mem⟩ := mem_zip_tail_mem hpq
    have hp_le := Finset.le_of_mem_intervalPartition hp_mem
    have hq_le := Finset.le_of_mem_intervalPartition hq_mem
    have hp2_ge : 1 ≤ pq.1.2 := (Finset.mem_Icc.mp
      (hI_sub (Finset.mem_iff_exists_mem_intervalPartition.mpr
        ⟨pq.1, hp_mem, Finset.right_mem_Icc.mpr hp_le⟩))).1
    have hq1_le : pq.2.1 ≤ r := (Finset.mem_Icc.mp
      (hI_sub (Finset.mem_iff_exists_mem_intervalPartition.mpr
        ⟨pq.2, hq_mem, Finset.left_mem_Icc.mpr hq_le⟩))).2
    exact factor_middle_gap_eq_slQMult hp2_ge hgap hq1_le
  · intro hjn
    have hjn_mem := hI_sub (Finset.getLast_snd_mem_of_nonempty hI_ne)
    have hjn_ge := (Finset.mem_Icc.mp hjn_mem).1
    exact factor_right_edge_eq_slQMult hjn_ge hjn

/-! ### Section 4, Theorem 1.5 / Corollary 4.3 -/

private lemma sum_zip_tail_gaps_add_card (L : List (ℕ × ℕ))
    (hle : ∀ p ∈ L, p.1 ≤ p.2) (hch : L.IsChain (fun p q : ℕ × ℕ ↦ p.2 + 2 ≤ q.1))
    (hne : L ≠ []) :
    1 ≤ (L.head hne).1 →
      (L.head hne).1 - 1 +
        ((L.zip L.tail).map (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ pq.2.1 - pq.1.2 - 2)).sum +
        (L.map (fun p : ℕ × ℕ ↦ p.2 + 1 - p.1)).sum +
        (L.length - 1) = (L.getLast hne).2 := by
  induction L with
  | nil => exact absurd rfl hne
  | cons p L ih =>
    cases L with
    | nil =>
      intro hp1
      have hp := hle p List.mem_cons_self
      simp only [List.head_cons, List.tail_cons, List.zip_nil_right, List.map_nil, List.sum_nil,
        List.map_cons, List.sum_cons, List.length_singleton, Nat.sub_self, List.getLast_singleton]
      have hp1' : 1 ≤ p.1 := hp1
      omega
    | cons q L' =>
      intro hp1
      have hp : p.1 ≤ p.2 := hle p List.mem_cons_self
      have hp1' : 1 ≤ p.1 := hp1
      have hpq : p.2 + 2 ≤ q.1 := (List.isChain_cons_cons.mp hch).1
      have hle' : ∀ u ∈ q :: L', u.1 ≤ u.2 := fun u hu ↦ hle u (List.mem_cons_of_mem p hu)
      have hch' : (q :: L').IsChain (fun u v : ℕ × ℕ ↦ u.2 + 2 ≤ v.1) :=
        (List.isChain_cons_cons.mp hch).2
      have hne' : q :: L' ≠ [] := List.cons_ne_nil q L'
      have hq1 : 1 ≤ ((q :: L').head hne').1 := by simp only [List.head_cons]; omega
      have ih_val := ih hle' hch' hne' hq1
      simp only [List.head_cons] at ih_val ⊢
      have hzip : ((p :: q :: L').zip (p :: q :: L').tail).map
          (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ pq.2.1 - pq.1.2 - 2) =
          (q.1 - p.2 - 2) ::
            (((q :: L').zip (q :: L').tail).map
              (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ pq.2.1 - pq.1.2 - 2)) := rfl
      rw [hzip, List.sum_cons, List.map_cons, List.sum_cons, List.length_cons,
        List.getLast_cons hne']
      have hlen_pos : 1 ≤ (q :: L').length := by simp
      omega

private lemma prod_X_sub_one_mul_X_pow (exps : List ℕ) :
    (exps.map (fun e : ℕ ↦ ((Polynomial.X : Polynomial ℤ) - 1) * Polynomial.X ^ e)).prod =
      ((Polynomial.X : Polynomial ℤ) - 1) ^ exps.length * Polynomial.X ^ exps.sum := by
  induction exps with
  | nil => simp
  | cons e exps ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons, ih, pow_succ,
      pow_add]
    ring

/-- For every nonempty subset $I \subseteq [1, r]$ with canonical interval count
$n(I) = \mathrm{intervalCount}(I)$,
\[
  m_q(\tilde{\alpha}_r, \alpha_I) = (X - 1)^{n(I) - 1}\, X^{r - |I| - n(I) + 1}
\]
(where $r + 1 \ge |I| + n(I)$ by `Finset.card_add_intervalCount_le`, written in `ℕ` as
`r + 1 - I.card - I.intervalCount` to avoid truncated subtraction when $I = [1, r]$). -/
theorem slQMult_alphaSubset {r : ℕ} {I : Finset ℕ}
    (hI_sub : I ⊆ Finset.Icc 1 r) (hI_ne : I.Nonempty) :
    slQMult r (slHighestRoot r) (alphaSubset r I) =
      ((Polynomial.X : Polynomial ℤ) - 1) ^ (I.intervalCount - 1) *
        Polynomial.X ^ (r + 1 - I.card - I.intervalCount) := by
  rw [slQMult_alphaSubset_eq_prod_complementIntervals hI_sub,
    Finset.intervalPartition_sdiff_Icc_one hI_sub hI_ne]
  have hne : I.intervalPartition ≠ [] := Finset.intervalPartition_ne_nil_of_nonempty hI_ne
  set i₁ := (I.intervalPartition.head hne).1
  set jn := (I.intervalPartition.getLast hne).2
  have hi₁_mem := Finset.mem_Icc.mp (hI_sub (Finset.head_fst_mem_of_nonempty hI_ne))
  have hjn_mem := Finset.mem_Icc.mp (hI_sub (Finset.getLast_snd_mem_of_nonempty hI_ne))
  obtain ⟨hleft_eq, hmid_eq, hright_eq⟩ := complementInterval_factors_eq_slQMult hI_sub hI_ne
  simp only [List.map_append, List.prod_append]
  have hleft_val : ((if 1 < i₁ then [(1, i₁ - 1)] else []).map
      (fun p : ℕ × ℕ ↦ slComplementBlockFactor r p.1 p.2)).prod =
      (Polynomial.X : Polynomial ℤ) ^ (i₁ - 1) := by
    by_cases h1 : 1 < i₁
    · rw [ite_eq_left h1, List.map_singleton, List.prod_singleton]
      have hfac := hleft_eq h1
      have ha : alphaSimple i₁ i₁ = alphaInterval i₁ i₁ i₁ :=
        (alphaSubset_singleton i₁ i₁).symm.trans (by rw [← Finset.Icc_self, alphaSubset_Icc])
      rw [hfac, ha, slQMult_alphaInterval (by omega) le_rfl le_rfl,
        show i₁ - i₁ + i₁ - 1 = i₁ - 1 by omega]
    · have hi₁_eq : i₁ = 1 := by omega
      rw [ite_eq_right h1, hi₁_eq]
      simp
  have hright_val : ((if jn < r then [(jn + 1, r)] else []).map
      (fun p : ℕ × ℕ ↦ slComplementBlockFactor r p.1 p.2)).prod =
      (Polynomial.X : Polynomial ℤ) ^ (r - jn) := by
    by_cases hr_lt : jn < r
    · rw [ite_eq_left hr_lt, List.map_singleton, List.prod_singleton]
      let m := r - jn + 1
      have hfac := hright_eq hr_lt
      have ha : alphaSimple m 1 = alphaInterval m 1 1 :=
        (alphaSubset_singleton m 1).symm.trans (by rw [← Finset.Icc_self, alphaSubset_Icc])
      rw [hfac, ha, slQMult_alphaInterval le_rfl le_rfl (by omega),
        show m - 1 + 1 - 1 = r - jn by omega]
    · have hjn_eq : jn = r := by omega
      rw [ite_eq_right hr_lt, hjn_eq, Nat.sub_self, pow_zero]
      simp
  have hmid_val : (((I.intervalPartition.zip I.intervalPartition.tail).map
      (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ (pq.1.2 + 1, pq.2.1 - 1))).map
      (fun p : ℕ × ℕ ↦ slComplementBlockFactor r p.1 p.2)).prod =
      ((Polynomial.X : Polynomial ℤ) - 1) ^ (I.intervalCount - 1) *
        Polynomial.X ^
          ((I.intervalPartition.zip I.intervalPartition.tail).map
            (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ pq.2.1 - pq.1.2 - 2)).sum := by
    rw [List.map_map]
    have hcongr_map : (I.intervalPartition.zip I.intervalPartition.tail).map
        ((fun p : ℕ × ℕ ↦ slComplementBlockFactor r p.1 p.2) ∘
          (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ (pq.1.2 + 1, pq.2.1 - 1))) =
        ((I.intervalPartition.zip I.intervalPartition.tail).map
          (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ pq.2.1 - pq.1.2 - 2)).map
          (fun e : ℕ ↦ ((Polynomial.X : Polynomial ℤ) - 1) * Polynomial.X ^ e) := by
      rw [List.map_map]
      refine List.map_congr_left fun pq hpq ↦ ?_
      dsimp only [Function.comp_apply]
      have hgap := zip_tail_isChain (Finset.isChain_intervalPartition I) pq hpq
      let m := pq.2.1 - pq.1.2 + 1
      have hfac := hmid_eq pq hpq
      have ha1 : alphaSimple m 1 = alphaInterval m 1 1 :=
        (alphaSubset_singleton m 1).symm.trans (by rw [← Finset.Icc_self, alphaSubset_Icc])
      have ham : alphaSimple m m = alphaInterval m (1 + (pq.2.1 - pq.1.2 - 1) + 1) m := by
        have hm_eq : 1 + (pq.2.1 - pq.1.2 - 1) + 1 = m := by omega
        rw [hm_eq]
        exact (alphaSubset_singleton m m).symm.trans (by rw [← Finset.Icc_self, alphaSubset_Icc])
      rw [hfac, ha1, ham,
        slQMult_sum_two_outer_intervals (r := m) (i := 1) (j := pq.2.1 - pq.1.2 - 1)
          le_rfl (by omega) (by omega) (by omega)]
      have he : pq.2.1 - pq.1.2 - 1 = (pq.2.1 - pq.1.2 - 2) + 1 := by omega
      rw [he, Nat.add_sub_cancel, pow_succ]
      ring
    rw [hcongr_map, prod_X_sub_one_mul_X_pow]
    have hlen_zip : ((I.intervalPartition.zip I.intervalPartition.tail).map
        (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ pq.2.1 - pq.1.2 - 2)).length =
        I.intervalCount - 1 := by
      rw [List.length_map, List.length_zip, List.length_tail, Finset.intervalCount_def]
      omega
    rw [hlen_zip]
  rw [hleft_val, hmid_val, hright_val]
  have hexp_id : (i₁ - 1) +
      ((I.intervalPartition.zip I.intervalPartition.tail).map
        (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ pq.2.1 - pq.1.2 - 2)).sum +
      I.card + (I.intervalCount - 1) = jn := by
    rw [Finset.card_eq_sum_intervalPartition, Finset.intervalCount_def]
    exact sum_zip_tail_gaps_add_card I.intervalPartition
      (fun _ hp ↦ Finset.le_of_mem_intervalPartition hp)
      (Finset.isChain_intervalPartition I) hne hi₁_mem.1
  have hjn_le : jn ≤ r := hjn_mem.2
  have hcount_pos : 1 ≤ I.intervalCount :=
    Nat.succ_le_of_lt (Finset.intervalCount_pos_iff.mpr hI_ne)
  have hexp_sum : (i₁ - 1) +
      ((I.intervalPartition.zip I.intervalPartition.tail).map
        (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ pq.2.1 - pq.1.2 - 2)).sum +
      (r - jn) = r + 1 - I.card - I.intervalCount := by
    have h_arith : ∀ a b c d j R_top : ℕ,
        a + b + c + (d - 1) = j → j ≤ R_top → 1 ≤ d →
        a + b + (R_top - j) = R_top + 1 - c - d := by
      intro a b c d j R_top h1 h2 h3; omega
    exact h_arith _ _ _ _ _ _ hexp_id hjn_le hcount_pos
  calc
    (Polynomial.X : Polynomial ℤ) ^ (i₁ - 1) *
        ((Polynomial.X - 1) ^ (I.intervalCount - 1) *
          Polynomial.X ^
            ((I.intervalPartition.zip I.intervalPartition.tail).map
              (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ pq.2.1 - pq.1.2 - 2)).sum) *
        Polynomial.X ^ (r - jn)
      = (Polynomial.X - 1) ^ (I.intervalCount - 1) *
          (Polynomial.X ^ (i₁ - 1) *
            Polynomial.X ^
              ((I.intervalPartition.zip I.intervalPartition.tail).map
                (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ pq.2.1 - pq.1.2 - 2)).sum *
            Polynomial.X ^ (r - jn)) := by ring
    _ = (Polynomial.X - 1) ^ (I.intervalCount - 1) *
          Polynomial.X ^ ((i₁ - 1) +
            ((I.intervalPartition.zip I.intervalPartition.tail).map
              (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ pq.2.1 - pq.1.2 - 2)).sum +
            (r - jn)) := by rw [← pow_add, ← pow_add]
    _ = (Polynomial.X - 1) ^ (I.intervalCount - 1) *
          Polynomial.X ^ (r + 1 - I.card - I.intervalCount) := by rw [hexp_sum]

/-! ### Classical $q = 1$ Kostant multiplicity specialization (Section 1, line 88) -/

/-- Evaluating `slQMult_alphaSubset` at $q = 1$ via `eval_one_slQMult` gives the classical Kostant
weight multiplicity $m(\tilde{\alpha}_r, \alpha_I)$ in the adjoint representation of
$\mathfrak{sl}_{r+1}(\mathbb{C})$: $1$ when $I$ is a contiguous interval ($n(I) = 1$, where
$(1 - 1)^0 \cdot 1^{r - |I|} = 1$), and $0$ whenever $I$ has $n(I) \ge 2$ disconnected intervals
($\alpha_I$ is not a root). -/
theorem kostantMultiplicity_alphaSubset {r : ℕ} {I : Finset ℕ}
    (hI_sub : I ⊆ Finset.Icc 1 r) (hI_ne : I.Nonempty) :
    kostantMultiplicity (slRootSystem r) (slBase r) (slHighestRoot r) (alphaSubset r I) =
      if I.intervalCount = 1 then 1 else 0 := by
  rw [← eval_one_slQMult, slQMult_alphaSubset hI_sub hI_ne]
  have hpos : 1 ≤ I.intervalCount :=
    Nat.succ_le_of_lt (Finset.intervalCount_pos_iff.mpr hI_ne)
  by_cases h1 : I.intervalCount = 1
  · rw [ite_eq_left h1, h1]
    simp
  · rw [ite_eq_right h1]
    simp [zero_pow (by omega : I.intervalCount - 1 ≠ 0)]

/-! ### Compiling counterexamples for `README.md#formalization-notes`
(Definition 1.1 line 116, Corollary 1.3 lines 142 & 367, Lemma 2.4 line 228, and Lemma 4.1
Equation `(5)` lines 703–705) -/

/-- For $r = 2$ and $I = \{1, 2\} = [1, 2]$, the non-maximal split $[1, 1] \sqcup [2, 2]$
satisfies $1 \le i_1 \le j_1 < i_2 \le j_2 \le 2$ and $j_1 \le i_2 + 2$ ($1 \le 4$), whereas the
canonical maximal-interval partition is `(Finset.Icc 1 2).intervalPartition = [(1, 2)]`
(`intervalCount = 1`), characterized uniquely by $j_x + 2 \le i_{x+1}$
(`Finset.isChain_intervalPartition`). -/
theorem errata_def1_1_adjacent_intervals :
    (1 : ℕ) ≤ 2 + 2 ∧ ¬ (1 + 2 ≤ 2) ∧
      (Finset.Icc 1 2).intervalPartition = [(1, 2)] ∧
      (Finset.Icc 1 2).intervalCount = 1 :=
  ⟨by decide, by decide, Finset.intervalPartition_Icc (by decide),
    Finset.intervalCount_Icc (by decide)⟩

/-- For $r = 3$ and $I = \{2\} \subseteq [1, 3]$, $I$ has $n(I) = 1$ interval `[(2, 2)]`, zero
interior gaps (`I.intervalPartition.zip I.intervalPartition.tail = []`), and
$|\mathcal{A}(\tilde{\alpha}_3, \alpha_2)| = F_2 \cdot 1 \cdot F_2 = 1$. -/
theorem errata_cor1_3_interior_index_bound :
    ({2} : Finset ℕ).intervalCount = 1 ∧
      (({2} : Finset ℕ).intervalPartition.zip ({2} : Finset ℕ).intervalPartition.tail).length = 0 ∧
      (slAltSet 3 (slHighestRoot 3) (alphaSubset 3 {2})).card = 1 := by
  refine ⟨Finset.intervalCount_singleton 2, ?_, ?_⟩
  · rw [Finset.intervalPartition_singleton]
    rfl
  · have hsub : ({2} : Finset ℕ) ⊆ Finset.Icc 1 3 := by decide
    rw [card_slAltSet_alphaSubset hsub (Finset.singleton_nonempty 2)]
    simp [Finset.intervalPartition_singleton]

/-- In rank $r = 2$ with $I = \{1\} \subseteq [1, 2]$, $1 \in I$ and $2 \notin I$, and the
complement $I^c = [1, 2] \setminus \{1\} = \{2\}$ has `intervalCount = 1 = I.intervalCount`. -/
theorem errata_lemma2_4_middle_case :
    (1 : ℕ) ∈ ({1} : Finset ℕ) ∧ (2 : ℕ) ∉ ({1} : Finset ℕ) ∧
      (Finset.Icc 1 2 \ ({1} : Finset ℕ)).intervalCount = ({1} : Finset ℕ).intervalCount ∧
      ({1} : Finset ℕ).intervalCount = 1 := by
  have hsdiff : Finset.Icc 1 2 \ ({1} : Finset ℕ) = {2} := by decide
  rw [hsdiff, Finset.intervalCount_singleton, Finset.intervalCount_singleton]
  decide

/-- In rank $r = 2$ with nonempty $I = \{2\} \subseteq [1, 2]$, $I^c = [1, 2] \setminus \{2\} =
[1, 1]$ (`[(1, 1)]`): $m_q(\tilde{\alpha}_2, \alpha_{\{2\}}) = X$ (`slComplementBlockFactor 2 1 1
= X`, excluding $\{1, 2\}$ from $\mathcal{I}_1$), whereas summing over all nonconsecutive subsets
$\mathcal{I}_1 \in \mathrm{NC}([1, 1]) = \{\emptyset, \{1\}\}$ gives $X - 1 \ne X$. -/
theorem errata_lemma4_1_boundary_exclusion :
    (Finset.Icc 1 2 \ ({2} : Finset ℕ)).intervalPartition = [(1, 1)] ∧
      slQMult 2 (slHighestRoot 2) (alphaSubset 2 {2}) = Polynomial.X ∧
      (∑ S ∈ (Finset.Icc 1 1).nonconsecutiveSubsets,
        (-1 : ℤ) ^ S.card • slWPQ 2 (alphaInterval 2 1 1 - alphaSubset 2 S)) =
        Polynomial.X - 1 ∧
      slQMult 2 (slHighestRoot 2) (alphaSubset 2 {2}) ≠
        ∑ S ∈ (Finset.Icc 1 1).nonconsecutiveSubsets,
          (-1 : ℤ) ^ S.card • slWPQ 2 (alphaInterval 2 1 1 - alphaSubset 2 S) := by
  have hsdiff : Finset.Icc 1 2 \ ({2} : Finset ℕ) = Finset.Icc 1 1 := by decide
  have hpart : (Finset.Icc 1 2 \ ({2} : Finset ℕ)).intervalPartition = [(1, 1)] := by
    rw [hsdiff]
    exact Finset.intervalPartition_Icc le_rfl
  have hqmult : slQMult 2 (slHighestRoot 2) (alphaSubset 2 {2}) = Polynomial.X := by
    have hsub : ({2} : Finset ℕ) ⊆ Finset.Icc 1 2 := by decide
    rw [slQMult_alphaSubset hsub (Finset.singleton_nonempty 2), Finset.intervalCount_singleton,
      Finset.card_singleton]
    simp
  have hunguarded : (∑ S ∈ (Finset.Icc 1 1).nonconsecutiveSubsets,
      (-1 : ℤ) ^ S.card • slWPQ 2 (alphaInterval 2 1 1 - alphaSubset 2 S)) =
      Polynomial.X - 1 := by
    have hcongr : ∀ S ∈ (Finset.Icc 1 1).nonconsecutiveSubsets,
        alphaInterval 2 1 1 - alphaSubset 2 S = alphaSubset 2 (Finset.Icc 1 1 \ S) := by
      intro S hS
      have hS_sub := (Finset.mem_nonconsecutiveSubsets_iff.mp hS).1
      rw [alphaSubset_sdiff hS_sub, alphaSubset_Icc]
    rw [Finset.sum_congr rfl fun S hS ↦ by rw [hcongr S hS],
      sum_nonconsec_middle_gap le_rfl le_rfl (by decide)]
    simp
  refine ⟨hpart, hqmult, hunguarded, ?_⟩
  rw [hqmult, hunguarded]
  intro heq
  have hev := congrArg (Polynomial.eval 1) heq
  simp at hev

end Papers.arxiv_2603_20053
