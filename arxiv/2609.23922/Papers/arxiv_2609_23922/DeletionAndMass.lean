module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Oh Woo, "Rényi stability of $B_h$ sets:
   a two-order phase diagram and sharp deletion principles", arXiv:2609.23922,
   https://arxiv.org/abs/2609.23922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23922.CoarseningFibre
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Deletion Lemma, Entropy Budget Estimates, and Excess-Fibre Bounds

This module formalizes the minimum-atom deletion principle, Rényi and Shannon tail and power-sum
budget estimates, the Shannon excess-fibre bound, and the unified excess-fibre $\alpha$-power-sum
estimates of Jae Oh Woo's paper *"Rényi stability of $B_h$ sets: a
two-order phase diagram and sharp deletion principles"* (`arXiv:2609.23922`).

## Main declarations

* `Papers.arxiv_2609_23922.minAtomProb`,
  `Papers.arxiv_2609_23922.minAtomProb_pow_le_multisetLaw`:
  minimum atom probability $m_u = \min_{a \in u} p_a$ of an unordered $h$-multiset and the lower
  bound $m_u^h \le w_u$.
* `Papers.arxiv_2609_23922.countable_pos_multisetLaw`,
  `Papers.arxiv_2609_23922.ExcessMultisetOn`,
  `Papers.arxiv_2609_23922.exists_isAdmissible_subset_deletion`,
  `Papers.arxiv_2609_23922.exists_isAdmissible_subset_deletion_rpow`,
  `Papers.arxiv_2609_23922.deletionCostOn_le_compl_add_tsum_minAtomProb`:
  countability of positive-mass $h$-multisets without countability hypotheses on $G$, and the
  fibre-excess deletion lemma producing an $(f, g)$-admissible subset $B \subseteq \mathcal{A}$.
* `Papers.arxiv_2609_23922.heavyAtomSet`: heavy-atom level set $A_\tau = \{a : p_a \ge \tau\}$,
  its cardinality bound $|A_\tau| \le \lfloor 1 / \tau \rfloor$, and Rényi/Shannon budget
  estimates across $\beta \in (0, 1)$, $\beta = 1$, and $\beta > 1$.
* `Papers.arxiv_2609_23922.excessFibrePowerSum_one_le_div_log_two`: Shannon excess-fibre mass
  bound $\sum_{u \in I_g} w_u \le C / \log 2$.
* `Papers.arxiv_2609_23922.excessBoundConst`,
  `Papers.arxiv_2609_23922.powerSumLoss_eq_mul_abs_one_sub_exp`,
  `Papers.arxiv_2609_23922.excessFibrePowerSum_le_powerSumLoss_div`,
  `Papers.arxiv_2609_23922.excessFibrePowerSum_le_excessBoundConst_of_lt_one`,
  `Papers.arxiv_2609_23922.excessFibrePowerSum_le_excessBoundConst_of_eq_one`,
  `Papers.arxiv_2609_23922.excessFibrePowerSum_le_excessBoundConst_of_one_lt`:
  the piecewise excess-fibre bound $K_{\alpha,\beta,D,h}(C)$, its $O(C)$ growth, the exact
  $\mathcal{L}_{\alpha,g}(f)$ identity, and
  $\sum_{u \in I_g} w_u^\alpha \le K_{\alpha,\beta,D,h}(C)$.

## Source correspondence

* `\label{sec:coarse}` of
  `arXiv:2609.23922`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped BigOperators ENNReal Topology Asymptotics

namespace Papers.arxiv_2609_23922

/-! ### Minimum Atom Probability and Countability of Multiset Support -/

section MinAtomProbAndSupport

/-- Minimum atom probability $m_u = \min_{a \in u} p(a)$ of an unordered $h$-multiset
`u : Sym G h` under `p : PMF G` (equal to `0` when `h = 0`). -/
noncomputable def minAtomProb {G : Type*} (p : PMF G) {h : ℕ} (u : Sym G h) : ℝ :=
  sInf ((fun a : G ↦ (p a).toReal) '' { a : G | a ∈ u })

/-- Definitional unfolding of `minAtomProb`. -/
theorem minAtomProb_def {G : Type*} (p : PMF G) {h : ℕ} (u : Sym G h) :
    minAtomProb p u = sInf ((fun a : G ↦ (p a).toReal) '' { a : G | a ∈ u }) := by rfl

@[simp]
theorem minAtomProb_zero {G : Type*} (p : PMF G) (u : Sym G 0) : minAtomProb p u = 0 := by
  rw [minAtomProb_def, Sym.eq_nil_of_card_zero u]
  have hempty : { a : G | a ∈ (Sym.nil : Sym G 0) } = ∅ := by ext a; simp
  rw [hempty, Set.image_empty, Real.sInf_empty]

/-- Nonnegativity of `minAtomProb p u`. -/
theorem minAtomProb_nonneg {G : Type*} (p : PMF G) {h : ℕ} (u : Sym G h) :
    0 ≤ minAtomProb p u := by
  rw [minAtomProb_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ ENNReal.toReal_nonneg

/-- Every atom `a ∈ u` has probability at least `minAtomProb p u`. -/
theorem minAtomProb_le_of_mem {G : Type*} (p : PMF G) {h : ℕ} {u : Sym G h} {a : G}
    (ha : a ∈ u) : minAtomProb p u ≤ (p a).toReal := by
  rw [minAtomProb_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ ENNReal.toReal_nonneg⟩ ⟨a, ha, rfl⟩

/-- When `1 ≤ h`, `minAtomProb p u` is attained by an element of `u`. -/
theorem exists_mem_eq_minAtomProb {G : Type*} (p : PMF G) {h : ℕ} (hh : 1 ≤ h) (u : Sym G h) :
    ∃ a ∈ u, (p a).toReal = minAtomProb p u := by
  classical
  have hcard : 0 < (u : Multiset G).card := u.2.symm ▸ hh
  obtain ⟨x₀, hx₀⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
  let S : Finset G := (u : Multiset G).toFinset
  obtain ⟨a, haS, hmin⟩ :=
    S.exists_min_image (fun b : G ↦ (p b).toReal) ⟨x₀, Multiset.mem_toFinset.mpr hx₀⟩
  have hau : a ∈ u := Sym.mem_coe.mp (Multiset.mem_toFinset.mp haS)
  refine ⟨a, hau, le_antisymm ?_ (minAtomProb_le_of_mem p hau)⟩
  rw [minAtomProb_def]
  exact le_csInf ⟨(p a).toReal, a, hau, rfl⟩ fun _ ⟨b, hbu, hr⟩ ↦
    hr ▸ hmin b (Multiset.mem_toFinset.mpr (Sym.mem_coe.mpr hbu))

/-- Characterization of lower bounds on `minAtomProb p u` when `1 ≤ h`. -/
@[simp]
theorem le_minAtomProb_iff {G : Type*} (p : PMF G) {h : ℕ} (hh : 1 ≤ h) (u : Sym G h)
    {c : ℝ} : c ≤ minAtomProb p u ↔ ∀ a ∈ u, c ≤ (p a).toReal := by
  refine ⟨fun hc a ha ↦ hc.trans (minAtomProb_le_of_mem p ha), fun hall ↦ ?_⟩
  obtain ⟨a, ha, heq⟩ := exists_mem_eq_minAtomProb p hh u
  exact heq ▸ hall a ha

/-- Upper bound `minAtomProb p u ≤ 1` for every multiset `u`. -/
theorem minAtomProb_le_one {G : Type*} (p : PMF G) {h : ℕ} (u : Sym G h) :
    minAtomProb p u ≤ 1 := by
  rcases eq_or_ne h 0 with rfl | hh0
  · rw [minAtomProb_zero]; exact zero_le_one
  · obtain ⟨a, _, heq⟩ := exists_mem_eq_minAtomProb p (Nat.pos_of_ne_zero hh0) u
    exact heq ▸ ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a)

private lemma pow_card_le_multiset_map_prod {G : Type*} (p : PMF G) (c : ℝ≥0∞) :
    ∀ m : Multiset G, (∀ a ∈ m, c ≤ p a) → c ^ m.card ≤ (m.map p).prod := by
  intro m; induction m using Multiset.induction_on with
  | empty => intro _; simp
  | cons a m ih =>
    intro hall; rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    exact mul_le_mul' (hall a (Multiset.mem_cons_self a m))
      (ih fun b hb ↦ hall b (Multiset.mem_cons_of_mem hb))

/-- Lower bound $m_u^h \le w_u$ relating `minAtomProb p u` to `multisetLaw p h u`. -/
theorem minAtomProb_pow_le_multisetLaw {G : Type*} (p : PMF G) {h : ℕ} (_hh : 1 ≤ h)
    (u : Sym G h) : minAtomProb p u ^ h ≤ ((multisetLaw p h) u).toReal := by
  have hc_le : ∀ a ∈ (u : Multiset G), ENNReal.ofReal (minAtomProb p u) ≤ p a := fun a ha ↦ by
    rw [← ENNReal.ofReal_toReal (p.apply_ne_top a)]
    exact ENNReal.ofReal_le_ofReal (minAtomProb_le_of_mem p (Sym.mem_coe.mp ha))
  have hprod_card :=
    pow_card_le_multiset_map_prod p (ENNReal.ofReal (minAtomProb p u)) (u : Multiset G) hc_le
  have hcard : (u : Multiset G).card = h := u.2
  rw [hcard, ← ENNReal.ofReal_pow (minAtomProb_nonneg p u)] at hprod_card
  have hmult : ((u : Multiset G).map p).prod ≤ (multisetLaw p h) u := by
    rw [multisetLaw_apply]
    have h1 : (1 : ℝ≥0∞) ≤ (tupleMultiplicity u : ℝ≥0∞) := by
      exact_mod_cast tupleMultiplicity_pos u
    exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right h1 zero_le)
  exact (ENNReal.toReal_ofReal (pow_nonneg (minAtomProb_nonneg p u) h)).symm.trans_le
    (ENNReal.toReal_mono ((multisetLaw p h).apply_ne_top u) (hprod_card.trans hmult))

/-- The support of `multisetLaw p h` is countable for every `p : PMF G` without any countability
assumption on `G`. -/
theorem countable_support_multisetLaw {G : Type*} (p : PMF G) (h : ℕ) :
    Countable (multisetLaw p h).support := by
  have : Countable p.support := p.support_countable.to_subtype
  let φ : (Fin h → p.support) → (multisetLaw p h).support := fun a ↦
    ⟨tupleToSym h (fun i ↦ (a i).1), (mem_support_multisetLaw_iff p h _).mpr fun x hx ↦ by
      obtain ⟨i, rfl⟩ := (mem_tupleToSym_iff (fun i ↦ (a i).1) x).mp hx; exact (a i).2⟩
  refine Function.Surjective.countable (f := φ) fun ⟨u, hu⟩ ↦ ?_
  have hpos : 0 < Nat.card { b : Fin h → G // tupleToSym h b = u } := tupleMultiplicity_pos u
  obtain ⟨⟨b, rfl⟩, _⟩ := Nat.card_pos_iff.mp hpos
  exact ⟨fun i ↦ ⟨b i, (mem_support_multisetLaw_iff p h _).mp hu (b i)
    ((mem_tupleToSym_iff b (b i)).mpr ⟨i, rfl⟩)⟩, Subtype.ext rfl⟩

/-- The subtype of positive-probability unordered $h$-multisets under `multisetLaw p h` is
countable for every `p : PMF G`. -/
theorem countable_pos_multisetLaw {G : Type*} (p : PMF G) (h : ℕ) :
    Countable { u : Sym G h // 0 < ((multisetLaw p h) u).toReal } := by
  have : Countable (multisetLaw p h).support := countable_support_multisetLaw p h
  let toSupp : { u : Sym G h // 0 < ((multisetLaw p h) u).toReal } → (multisetLaw p h).support :=
    fun u ↦ ⟨u.1, (PMF.mem_support_iff _ _).mpr fun h0 ↦
      u.2.ne' (by rw [h0, ENNReal.toReal_zero])⟩
  refine Function.Injective.countable (f := toSupp) fun u₁ u₂ h12 ↦
    Subtype.ext (congrArg (Subtype.val : (multisetLaw p h).support → Sym G h) h12)

private lemma summable_pmf_toReal {X : Type*} (q : PMF X) : Summable (fun x : X ↦ (q x).toReal) :=
  ENNReal.summable_toReal (by rw [q.tsum_coe]; exact ENNReal.one_ne_top)

private lemma tsum_pmf_toReal {X : Type*} (q : PMF X) : (∑' x : X, (q x).toReal) = 1 := by
  rw [← ENNReal.tsum_toReal_eq fun x ↦ q.apply_ne_top x, q.tsum_coe, ENNReal.toReal_one]

/-- Summability of `(q x).toReal ^ α` when `renyiMoment α q ≠ ⊤`. -/
theorem summable_pmf_toReal_rpow {X : Type*} (q : PMF X) {α : ℝ}
    (hfin : renyiMoment α q ≠ ⊤) : Summable (fun x : X ↦ (q x).toReal ^ α) := by
  rw [renyiMoment_def] at hfin
  exact (ENNReal.summable_toReal hfin).congr fun x ↦ (ENNReal.toReal_rpow (q x) α).symm

/-- Identification of `realRenyiMoment α q` with `∑' x, (q x).toReal ^ α` for `0 < α`. -/
theorem realRenyiMoment_eq_tsum_toReal_rpow {X : Type*} (q : PMF X) {α : ℝ} (hα : 0 < α) :
    realRenyiMoment α q = ∑' x : X, (q x).toReal ^ α := by
  rw [realRenyiMoment_def, renyiMoment_def,
    ENNReal.tsum_toReal_eq fun x ↦ ENNReal.rpow_ne_top_of_nonneg hα.le (q.apply_ne_top x)]
  exact tsum_congr fun x ↦ (ENNReal.toReal_rpow (q x) α).symm

end MinAtomProbAndSupport

/-! ### Deletion Lemma and Positive-Support Excess-Fibre Bridges -/

section DeletionLemma

/-- Subtype $I_{g,\mathcal{A}}$ of positive-probability unordered $h$-multisets under
`multisetLaw p h` of fibre rank at least `g` whose elements all belong to `𝒜`. -/
abbrev ExcessMultisetOn {G Z : Type*} {h : ℕ} (f : Sym G h → Z) (g : ℕ) (p : PMF G)
    (r : { u : Sym G h // 0 < ((multisetLaw p h) u).toReal } → ℕ) (𝒜 : Set G) : Type _ :=
  { u : { x : Sym G h // 0 < ((multisetLaw p h) x).toReal } //
    g ≤ fibreRank (fun x ↦ ((multisetLaw p h) x).toReal) f r u ∧ ∀ a ∈ u.1, a ∈ 𝒜 }

/-- Restricting a weight function `w : W → ℝ` to its strictly positive locus `{ x : W // 0 < w x }`
leaves every fibre order statistic unchanged. -/
theorem fibreOrderStat_pos_subtype_eq {W Z : Type*} (w : W → ℝ) (π : W → Z) (z : Z) (k : ℕ) :
    fibreOrderStat (fun u : { x : W // 0 < w x } ↦ w u.1) (fun u ↦ π u.1) z k =
      fibreOrderStat w π z k := by
  classical
  rw [fibreOrderStat_def, fibreOrderStat_def]
  congr 1; ext m; simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun hm0 ↦ ⟨fun ⟨s₀, hs₀_card, hs₀_ub⟩ ↦ ?_, fun ⟨s, hs_card, hs_ub⟩ ↦ ?_⟩
  · let ι : { u : { x : W // 0 < w x } // π u.1 = z } ↪ { u : W // π u = z } :=
      ⟨fun u ↦ ⟨u.1.1, u.2⟩, fun u₁ u₂ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))⟩
    refine ⟨s₀.map ι, (Finset.card_map ι).trans_le hs₀_card, fun u hu ↦ ?_⟩
    by_cases hpos : 0 < w u.1
    · exact hs₀_ub ⟨⟨u.1, hpos⟩, u.2⟩ fun hmem ↦ hu (Finset.mem_map.mpr ⟨_, hmem, rfl⟩)
    · exact (not_lt.mp hpos).trans hm0
  · let s_pos : Finset { u : W // π u = z } := s.filter fun u ↦ 0 < w u.1
    have hs_pos_prop : ∀ u : { x // x ∈ s_pos }, 0 < w u.1.1 :=
      fun u ↦ (Finset.mem_filter.mp (show u.1 ∈ s.filter _ from u.2)).2
    let toS₀ : { x // x ∈ s_pos } → { u : { x : W // 0 < w x } // π u.1 = z } :=
      fun u ↦ ⟨⟨u.1.1, hs_pos_prop u⟩, u.1.2⟩
    let s₀ := s_pos.attach.image toS₀
    have hs₀_card : s₀.card ≤ k := Finset.card_image_le.trans
      (s_pos.card_attach.trans_le ((Finset.card_filter_le s _).trans hs_card))
    refine ⟨s₀, hs₀_card, fun u₀ hu₀ ↦ hs_ub ⟨u₀.1.1, u₀.2⟩ fun hmem ↦ hu₀ ?_⟩
    exact Finset.mem_image.mpr
      ⟨⟨⟨u₀.1.1, u₀.2⟩, Finset.mem_filter.mpr ⟨hmem, u₀.1.2⟩⟩, Finset.mem_attach _ _, rfl⟩

/-- Restricting `w : W → ℝ` to `{ x : W // 0 < w x }` preserves `excessFibrePowerSum`. -/
theorem excessFibrePowerSum_pos_subtype_eq {W Z : Type*} (w : W → ℝ) (π : W → Z) (α : ℝ)
    (g : ℕ) :
    excessFibrePowerSum (fun u : { x : W // 0 < w x } ↦ w u.1) (fun u ↦ π u.1) α g =
      excessFibrePowerSum w π α g := by
  rw [excessFibrePowerSum_def, excessFibrePowerSum_def]
  exact tsum_congr fun z ↦ tsum_congr fun j ↦ by rw [fibreOrderStat_pos_subtype_eq]

/-- Summability of `((multisetLaw p h) u).toReal ^ α` when `0 < α` and `RenyiDeficitWellDefined`
holds. -/
theorem summable_multisetLaw_rpow_of_wellDefined {G : Type*} {h : ℕ} {α : ℝ} (_hα : 0 < α)
    (p : PMF G) (hwd : RenyiDeficitWellDefined α h p) :
    Summable (fun u : Sym G h ↦ ((multisetLaw p h) u).toReal ^ α) := by
  by_cases hα1 : α = 1
  · subst hα1; exact (summable_pmf_toReal (multisetLaw p h)).congr fun _ ↦ (Real.rpow_one _).symm
  · rw [renyiDeficitWellDefined_def, ite_eq_right hα1] at hwd
    exact summable_pmf_toReal_rpow (multisetLaw p h) hwd

/-- Identification of `excessFibrePowerSum` for `multisetLaw p h` with the sum over positive-mass
multisets of fibre rank at least `g`, requiring no countability hypothesis on `G`. -/
theorem excessFibrePowerSum_multisetLaw_eq_tsum {G Z : Type*} {h : ℕ} (p : PMF G)
    (f : Sym G h → Z) {α : ℝ} (hα : 0 < α)
    (hpow : Summable (fun u : Sym G h ↦ ((multisetLaw p h) u).toReal ^ α)) (g : ℕ)
    (r : { u : Sym G h // 0 < ((multisetLaw p h) u).toReal } → ℕ) (hr : Function.Injective r) :
    excessFibrePowerSum (fun u ↦ ((multisetLaw p h) u).toReal) f α g =
      ∑' u : { u : { x : Sym G h // 0 < ((multisetLaw p h) x).toReal } //
        g ≤ fibreRank (fun x ↦ ((multisetLaw p h) x).toReal) f r u },
        (((multisetLaw p h) u.1.1).toReal) ^ α :=
  (tsum_excessFibrePowerSum_eq_tsum_subtype (fun _ ↦ ENNReal.toReal_nonneg)
    (summable_pmf_toReal (multisetLaw p h)) f hα hpow g r hr).symm

private lemma toReal_sub_le_tsum_of_le_add_ofReal {ι : Type*} {a b : ℝ≥0∞} (hb : b ≠ ⊤)
    {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (hsum : Summable m)
    (hle : a ≤ b + ∑' i, ENNReal.ofReal (m i)) :
    a.toReal - b.toReal ≤ ∑' i, m i := by
  rw [← ENNReal.ofReal_tsum_of_nonneg hm hsum] at hle
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hb, ENNReal.ofReal_ne_top⟩) hle
  rw [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (tsum_nonneg hm)] at hr
  exact sub_le_iff_le_add'.mpr hr

private lemma toReal_sub_sub_le_rpow_of_le_add_add_ofReal {κ ι : Type*} {P Q : ℝ≥0∞}
    (hQ : Q ≠ ⊤) {β : ℝ} (hβ : 0 ≤ β) {c : κ → ℝ} (hc : ∀ k, 0 ≤ c k) (hcsum : Summable c)
    {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (hmsum : Summable m)
    (hle : P ≤ Q ^ β + (∑' k, ENNReal.ofReal (c k)) + ∑' i, ENNReal.ofReal (m i)) :
    P.toReal - (∑' k, c k) - (∑' i, m i) ≤ Q.toReal ^ β := by
  rw [← ENNReal.ofReal_tsum_of_nonneg hc hcsum, ← ENNReal.ofReal_tsum_of_nonneg hm hmsum] at hle
  have hQβ : Q ^ β ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hβ hQ
  have h12 : Q ^ β + ENNReal.ofReal (∑' k, c k) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hQβ, ENNReal.ofReal_ne_top⟩
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h12, ENNReal.ofReal_ne_top⟩) hle
  rw [ENNReal.toReal_add h12 ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hQβ ENNReal.ofReal_ne_top, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (tsum_nonneg hc), ENNReal.toReal_ofReal (tsum_nonneg hm)] at hr
  linarith

private lemma tsum_range_le_tsum_comp {ι G : Type*} (pick : ι → G) (φ : G → ℝ≥0∞) :
    (∑' x : Set.range pick, φ x.1) ≤ ∑' u : ι, φ (pick u) := by
  classical
  let idx : Set.range pick → ι := fun x ↦ x.2.choose
  have hidx_spec : ∀ x : Set.range pick, pick (idx x) = x.1 := fun x ↦ x.2.choose_spec
  have hidx_inj : Function.Injective idx := fun x₁ x₂ h12 ↦
    Subtype.ext ((hidx_spec x₁).symm.trans (congrArg pick h12 |>.trans (hidx_spec x₂)))
  have htsum_idx : (∑' x : Set.range pick, φ x.1) =
      ∑' u : ι, if u ∈ Set.range idx then φ (pick u) else 0 :=
    (tsum_congr fun x ↦ by rw [ite_eq_left ⟨x, rfl⟩, hidx_spec x]).trans
      (Function.Injective.tsum_eq (f := fun u : ι ↦ if u ∈ Set.range idx then φ (pick u) else 0)
        hidx_inj fun u hu ↦ by
          by_contra hnot; rw [Function.mem_support, ite_eq_right hnot] at hu; exact hu rfl)
  rw [htsum_idx]
  exact CompleteLattice.summable.tsum_le_tsum
    (fun u ↦ by split_ifs <;> [exact le_rfl; exact zero_le]) CompleteLattice.summable

private lemma exists_pick_isAdmissible_deletion {G Z : Type*} {h : ℕ} (hh : 1 ≤ h) (g : ℕ)
    (f : Sym G h → Z) (p : PMF G) (𝒜 : Set G)
    (r : { u : Sym G h // 0 < ((multisetLaw p h) u).toReal } → ℕ) (hr : Function.Injective r) :
    ∃ pick : ExcessMultisetOn f g p r 𝒜 → G,
      (∀ u, (p (pick u)).toReal = minAtomProb p u.1.1) ∧
        IsAdmissible f g ((𝒜 ∩ p.support) \ Set.range pick) := by
  classical
  choose pick hpick_mem hpick_eq using
    fun u : ExcessMultisetOn f g p r 𝒜 ↦ exists_mem_eq_minAtomProb p hh u.1.1
  refine ⟨pick, hpick_eq, ?_⟩
  let B : Set G := (𝒜 ∩ p.support) \ Set.range pick
  rw [isAdmissible_iff]; intro z F hF
  let Pz := { y : Sym G h // f y = z ∧ 0 < ((multisetLaw p h) y).toReal }
  have hv_pos : ∀ v ∈ F, 0 < ((multisetLaw p h) v).toReal := fun v hv ↦
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp ((mem_support_multisetLaw_iff p h v).mpr
      fun a ha ↦ ((hF v hv).1 a ha).1.2)) ((multisetLaw p h).apply_ne_top v)
  let toPz : { x // x ∈ F } → Pz := fun v ↦ ⟨v.1, (hF v.1 v.2).2, hv_pos v.1 v.2⟩
  have htoPz : Function.Injective toPz :=
    fun v₁ v₂ h12 ↦ Subtype.ext (congrArg (Subtype.val : Pz → Sym G h) h12)
  let Fz : Finset Pz := F.attach.image toPz
  rw [← F.card_attach, ← Finset.card_image_of_injective F.attach htoPz]
  let rZ : Pz → ℕ := fun x ↦ r ⟨x.1, x.2.2⟩
  have hrZ_inj : Function.Injective rZ := by
    rintro ⟨v₁, _, _⟩ ⟨v₂, _, _⟩ h12; cases hr h12; rfl
  refine card_finset_weightDescRank_lt_le (fun _ ↦ ENNReal.toReal_nonneg)
    (summable_pmf_toReal (multisetLaw p h)) f z hrZ_inj g Fz fun y hy ↦ ?_
  rw [← fibreRank_eq_on_fibre (fun x ↦ ((multisetLaw p h) x).toReal) f r y]
  obtain ⟨⟨v, hvF⟩, _, rfl⟩ := Finset.mem_image.mp hy
  refine not_le.mp fun hge ↦ ?_
  let u₀ : ExcessMultisetOn f g p r 𝒜 :=
    ⟨⟨v, hv_pos v hvF⟩, hge, fun a ha ↦ ((hF v hvF).1 a ha).1.1⟩
  exact ((hF v hvF).1 (pick u₀) (hpick_mem u₀)).2 ⟨u₀, rfl⟩

/-- Deletion lemma: for any subset `𝒜 ⊆ G` and tie-breaking injection `r` on positive-mass
$h$-multisets, deleting one minimum-probability atom from each rank-excess $h$-multiset supported
in `𝒜` yields an `(f, g)`-admissible subset `B ⊆ 𝒜 ∩ p.support` with controlled mass loss. -/
theorem exists_isAdmissible_subset_deletion {G Z : Type*} {h : ℕ} (hh : 1 ≤ h) (g : ℕ)
    (f : Sym G h → Z) (p : PMF G) (𝒜 : Set G)
    (r : { u : Sym G h // 0 < ((multisetLaw p h) u).toReal } → ℕ) (hr : Function.Injective r) :
    ∃ B ⊆ 𝒜 ∩ p.support, IsAdmissible f g B ∧
      p.toOuterMeasure 𝒜 ≤ p.toOuterMeasure B +
        ∑' u : ExcessMultisetOn f g p r 𝒜, ENNReal.ofReal (minAtomProb p u.1.1) ∧
      (Summable (fun u : ExcessMultisetOn f g p r 𝒜 ↦ minAtomProb p u.1.1) →
        (p.toOuterMeasure 𝒜).toReal - (p.toOuterMeasure B).toReal ≤
          ∑' u : ExcessMultisetOn f g p r 𝒜, minAtomProb p u.1.1) := by
  obtain ⟨pick, hpick_eq, hB_adm⟩ := exists_pick_isAdmissible_deletion hh g f p 𝒜 r hr
  let D : Set G := Set.range pick
  let B : Set G := (𝒜 ∩ p.support) \ D
  have hD_le : p.toOuterMeasure D ≤
      ∑' u : ExcessMultisetOn f g p r 𝒜, ENNReal.ofReal (minAtomProb p u.1.1) := by
    rw [PMF.toOuterMeasure_apply, ← tsum_subtype D p]
    refine (tsum_range_le_tsum_comp pick p).trans_eq (tsum_congr fun u ↦ ?_)
    rw [← hpick_eq u, ENNReal.ofReal_toReal (p.apply_ne_top (pick u))]
  have h𝒜_le : p.toOuterMeasure 𝒜 ≤ p.toOuterMeasure B +
      ∑' u : ExcessMultisetOn f g p r 𝒜, ENNReal.ofReal (minAtomProb p u.1.1) := by
    have hcov : p.toOuterMeasure (𝒜 ∩ p.support) ≤ p.toOuterMeasure B + p.toOuterMeasure D := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
        ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
      refine CompleteLattice.summable.tsum_le_tsum (fun x ↦ ?_) CompleteLattice.summable
      by_cases hx : x ∈ 𝒜 ∩ p.support
      · by_cases hxD : x ∈ D
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxD]; exact le_add_self
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (⟨hx, hxD⟩ : x ∈ B)]; exact le_self_add
      · rw [Set.indicator_of_notMem hx]; exact zero_le
    exact (p.toOuterMeasure_apply_inter_support 𝒜).symm.trans_le
      (hcov.trans (add_le_add le_rfl hD_le))
  exact ⟨B, Set.sdiff_subset, hB_adm, h𝒜_le, fun hsum ↦ toReal_sub_le_tsum_of_le_add_ofReal
    ((toOuterMeasure_le_one p B).trans_lt ENNReal.one_lt_top).ne
    (fun u : ExcessMultisetOn f g p r 𝒜 ↦ minAtomProb_nonneg p u.1.1) hsum h𝒜_le⟩

/-- Supercritical power-sum deletion lemma: for `1 ≤ β`, deleting one minimum-probability atom
from each rank-excess $h$-multiset supported in `𝒜` yields an `(f, g)`-admissible subset
`B ⊆ 𝒜 ∩ p.support` satisfying
`P_β - ∑_{a ∉ 𝒜} p_a^β - ∑_{u ∈ I_{g,𝒜}} m_u^β ≤ p(B)^β`. -/
theorem exists_isAdmissible_subset_deletion_rpow {G Z : Type*} {h : ℕ} (hh : 1 ≤ h) (g : ℕ)
    {β : ℝ} (hβ : 1 ≤ β) (f : Sym G h → Z) (p : PMF G) (𝒜 : Set G)
    (r : { u : Sym G h // 0 < ((multisetLaw p h) u).toReal } → ℕ) (hr : Function.Injective r)
    (hsum : Summable (fun u : ExcessMultisetOn f g p r 𝒜 ↦ minAtomProb p u.1.1 ^ β)) :
    ∃ B ⊆ 𝒜 ∩ p.support, IsAdmissible f g B ∧
      realPowerSum β p - (∑' a : ↑𝒜ᶜ, ((p a.1).toReal) ^ β) -
        (∑' u : ExcessMultisetOn f g p r 𝒜, minAtomProb p u.1.1 ^ β) ≤
          ((p.toOuterMeasure B).toReal) ^ β := by
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  obtain ⟨pick, hpick_eq, hB_adm⟩ := exists_pick_isAdmissible_deletion hh g f p 𝒜 r hr
  let D : Set G := Set.range pick
  let B : Set G := (𝒜 ∩ p.support) \ D
  have hcov : powerSum β p ≤ (∑' x : G, B.indicator p x ^ β) +
      (∑' x : ↑𝒜ᶜ, p x.1 ^ β) + ∑' x : D, p x.1 ^ β := by
    rw [powerSum_def, tsum_subtype 𝒜ᶜ (fun x ↦ p x ^ β), tsum_subtype D (fun x ↦ p x ^ β),
      ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
      ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
    refine CompleteLattice.summable.tsum_le_tsum (fun x ↦ ?_) CompleteLattice.summable
    by_cases hxsupp : x ∈ p.support
    · by_cases hx𝒜 : x ∈ 𝒜
      · by_cases hxD : x ∈ D
        · rw [Set.indicator_of_mem (s := D) hxD]; exact le_add_self
        · rw [Set.indicator_of_mem (s := B) ⟨⟨hx𝒜, hxsupp⟩, hxD⟩]
          exact le_self_add.trans le_self_add
      · rw [Set.indicator_of_mem (s := 𝒜ᶜ) hx𝒜]; exact le_add_self.trans le_self_add
    · rw [(PMF.apply_eq_zero_iff p x).mpr hxsupp, ENNReal.zero_rpow_of_pos hβ0]; exact zero_le
  have hB_rpow : (∑' x : G, B.indicator p x ^ β) ≤ (p.toOuterMeasure B) ^ β :=
    (tsum_rpow_le_rpow_tsum (B.indicator p) hβ).trans_eq (by rw [PMF.toOuterMeasure_apply])
  have hcompl_eq : (∑' a : ↑𝒜ᶜ, p a.1 ^ β) =
      ∑' a : ↑𝒜ᶜ, ENNReal.ofReal (((p a.1).toReal) ^ β) :=
    tsum_congr fun a ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hβ0.le,
        ENNReal.ofReal_toReal (p.apply_ne_top a.1)]
  have hD_le : (∑' x : D, p x.1 ^ β) ≤
      ∑' u : ExcessMultisetOn f g p r 𝒜, ENNReal.ofReal (minAtomProb p u.1.1 ^ β) :=
    (tsum_range_le_tsum_comp pick (fun x ↦ p x ^ β)).trans_eq (tsum_congr fun u ↦ by
      rw [← hpick_eq u, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hβ0.le,
        ENNReal.ofReal_toReal (p.apply_ne_top (pick u))])
  have hcsum : Summable (fun a : ↑𝒜ᶜ ↦ ((p a.1).toReal) ^ β) := by
    have hfin : renyiMoment β p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top <| by
      rw [renyiMoment_def]
      exact (CompleteLattice.summable.tsum_le_tsum
        (fun a ↦ (ENNReal.rpow_le_rpow_of_exponent_ge (p.coe_le_one a) hβ).trans_eq
          (ENNReal.rpow_one _)) CompleteLattice.summable).trans_eq p.tsum_coe
    exact (summable_pmf_toReal_rpow p hfin).comp_injective Subtype.coe_injective
  refine ⟨B, Set.sdiff_subset, hB_adm, ?_⟩
  rw [realPowerSum_def]
  exact toReal_sub_sub_le_rpow_of_le_add_add_ofReal
    ((toOuterMeasure_le_one p B).trans_lt ENNReal.one_lt_top).ne hβ0.le
    (fun a ↦ Real.rpow_nonneg ENNReal.toReal_nonneg β) hcsum
    (fun u : ExcessMultisetOn f g p r 𝒜 ↦ Real.rpow_nonneg (minAtomProb_nonneg p u.1.1) β) hsum
    (hcov.trans (add_le_add (add_le_add hB_rpow hcompl_eq.le) hD_le))

private lemma toOuterMeasure_add_compl_toReal {G : Type*} (p : PMF G) (𝒜 : Set G) :
    (p.toOuterMeasure 𝒜).toReal + (p.toOuterMeasure 𝒜ᶜ).toReal = 1 := by
  have hsum1 : p.toOuterMeasure 𝒜 + p.toOuterMeasure 𝒜ᶜ = 1 := by
    classical
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
      ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
    exact (tsum_congr fun x ↦ by by_cases hx : x ∈ 𝒜 <;> simp [hx]).trans p.tsum_coe
  have h1top := ((toOuterMeasure_le_one p 𝒜).trans_lt ENNReal.one_lt_top).ne
  have h2top := ((toOuterMeasure_le_one p 𝒜ᶜ).trans_lt ENNReal.one_lt_top).ne
  rw [← ENNReal.toReal_add h1top h2top, hsum1, ENNReal.toReal_one]

/-- Consequence of the deletion lemma for `deletionCostOn`: for any `𝒜 ⊆ G` and summable
rank-excess minimum probabilities on `𝒜`,
`deletionCostOn f g p ≤ p(𝒜ᶜ) + ∑_{u ∈ I_{g,𝒜}} m_u`. -/
theorem deletionCostOn_le_compl_add_tsum_minAtomProb {G Z : Type*} {h : ℕ} (hh : 1 ≤ h) (g : ℕ)
    (f : Sym G h → Z) (p : PMF G) (𝒜 : Set G)
    (r : { u : Sym G h // 0 < ((multisetLaw p h) u).toReal } → ℕ) (hr : Function.Injective r)
    (hsum : Summable (fun u : ExcessMultisetOn f g p r 𝒜 ↦ minAtomProb p u.1.1)) :
    deletionCostOn f g p ≤ (p.toOuterMeasure 𝒜ᶜ).toReal +
      ∑' u : ExcessMultisetOn f g p r 𝒜, minAtomProb p u.1.1 := by
  obtain ⟨B, hB_sub, hB_adm, _, hdiff⟩ := exists_isAdmissible_subset_deletion hh g f p 𝒜 r hr
  have hcost := deletionCostOn_le_of_subset f g p (hB_sub.trans Set.inter_subset_right) hB_adm
  have h1 : 1 - (p.toOuterMeasure B).toReal = (p.toOuterMeasure 𝒜ᶜ).toReal +
      ((p.toOuterMeasure 𝒜).toReal - (p.toOuterMeasure B).toReal) := by
    linarith [toOuterMeasure_add_compl_toReal p 𝒜]
  exact hcost.trans (h1 ▸ add_le_add le_rfl (hdiff hsum))

end DeletionLemma

/-! ### Rényi and Shannon Entropy Budget Estimates -/

section EntropyBudgetEstimates

/-- The set $A_\tau = \{a \in G : p(a) \ge \tau\}$ of heavy atoms of `p : PMF G`. -/
def heavyAtomSet {G : Type*} (p : PMF G) (τ : ℝ) : Set G := { a : G | τ ≤ (p a).toReal }

/-- Definitional unfolding of `heavyAtomSet`. -/
theorem heavyAtomSet_def {G : Type*} (p : PMF G) (τ : ℝ) :
    heavyAtomSet p τ = { a : G | τ ≤ (p a).toReal } := by rfl

@[simp, grind =]
theorem mem_heavyAtomSet_iff {G : Type*} (p : PMF G) (τ : ℝ) (a : G) :
    a ∈ heavyAtomSet p τ ↔ τ ≤ (p a).toReal := by rfl

/-- For `0 < τ`, `heavyAtomSet p τ` is finite. -/
theorem finite_heavyAtomSet {G : Type*} (p : PMF G) {τ : ℝ} (hτ : 0 < τ) :
    (heavyAtomSet p τ).Finite :=
  finite_const_le_of_summable (fun _ ↦ ENNReal.toReal_nonneg) (summable_pmf_toReal p) hτ

/-- Cardinality bound $|A_\tau| \le \lfloor 1 / \tau \rfloor$ for `0 < τ`. -/
theorem ncard_heavyAtomSet_le {G : Type*} (p : PMF G) {τ : ℝ} (hτ : 0 < τ) :
    (heavyAtomSet p τ).ncard ≤ Nat.floor (1 / τ) := by
  have hfin := finite_heavyAtomSet p hτ
  rw [Set.ncard_eq_toFinset_card _ hfin, Nat.le_floor_iff (by positivity : 0 ≤ 1 / τ),
    le_div_iff₀ hτ]
  have hsum_le : (hfin.toFinset.card : ℝ) * τ ≤ ∑ a ∈ hfin.toFinset, (p a).toReal := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun a ha ↦ (mem_heavyAtomSet_iff p τ a).mp (hfin.mem_toFinset.mp ha)
  exact hsum_le.trans
    (((summable_pmf_toReal p).sum_le_tsum hfin.toFinset fun _ _ ↦ ENNReal.toReal_nonneg).trans_eq
      (tsum_pmf_toReal p))

/-- Monotonicity `powerSum α p ≤ powerSum β p` for `β ≤ α`. -/
theorem powerSum_anti_of_le {G : Type*} (p : PMF G) {α β : ℝ} (hβα : β ≤ α) :
    powerSum α p ≤ powerSum β p := by
  rw [powerSum_def, powerSum_def]
  exact CompleteLattice.summable.tsum_le_tsum
    (fun a ↦ ENNReal.rpow_le_rpow_of_exponent_ge (p.coe_le_one a) hβα) CompleteLattice.summable

/-- Upper bound `powerSum α p ≤ 1` for `1 ≤ α`. -/
theorem powerSum_le_one_of_one_le {G : Type*} (p : PMF G) {α : ℝ} (hα : 1 ≤ α) :
    powerSum α p ≤ 1 :=
  (powerSum_anti_of_le p hα).trans_eq (by rw [powerSum_def]; simp)

/-- Upper bound `realPowerSum α p ≤ 1` for `1 ≤ α`. -/
theorem realPowerSum_le_one_of_one_le {G : Type*} (p : PMF G) {α : ℝ} (hα : 1 ≤ α) :
    realPowerSum α p ≤ 1 := by
  rw [realPowerSum_def]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top (powerSum_le_one_of_one_le p hα)).trans_eq
    ENNReal.toReal_one

/-- When `0 < β < 1` and `renyiEntropy β p ≤ ENNReal.ofReal D`, `powerSum β p ≠ ⊤`. -/
theorem powerSum_ne_top_of_renyiEntropy_le {G : Type*} {p : PMF G} {β D : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hD : renyiEntropy β p ≤ ENNReal.ofReal D) :
    powerSum β p ≠ ⊤ := by
  intro htop
  have h0 : ENNReal.ofReal β ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hβ0
  have h1 : ENNReal.ofReal β ≠ 1 := fun h1' ↦ hβ1.ne (ENNReal.ofReal_eq_one.mp h1')
  have hpos_inv : 0 < (1 - (ENNReal.ofReal β).toReal)⁻¹ := by
    rw [ENNReal.toReal_ofReal hβ0.le]; exact inv_pos.mpr (sub_pos.mpr hβ1)
  have hent_top : renyiEntropy β p = ⊤ := by
    rw [renyiEntropy_def,
      InformationTheory.pmfRenyiEntropy_of_ne h0 h1 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hβ0.le, ← powerSum_def, htop, ENNReal.log_top,
      ← ENNReal.toReal_ofReal hβ0.le, EReal.coe_mul_top_of_pos hpos_inv, EReal.toENNReal_top]
  exact ENNReal.ofReal_ne_top (top_unique (hent_top ▸ hD))

/-- Budget bound $P_\beta \le e^{(1-\beta)D}$ when $0 < \beta < 1$ and $H_\beta(X) \le D$. -/
theorem realPowerSum_le_exp_of_renyiEntropy_le {G : Type*} {p : PMF G} {β D : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hD0 : 0 ≤ D) (hD : renyiEntropy β p ≤ ENNReal.ofReal D) :
    realPowerSum β p ≤ Real.exp ((1 - β) * D) := by
  have hp_top : renyiMoment β p ≠ ⊤ := powerSum_ne_top_of_renyiEntropy_le hβ0 hβ1 hD
  obtain ⟨hent, _⟩ := renyiEntropy_eq_ofReal_of_ne_one p hβ0 hβ1.ne hp_top
  rw [hent, ENNReal.ofReal_le_ofReal_iff hD0] at hD
  have hlog : Real.log (renyiMoment β p).toReal ≤ (1 - β) * D := by
    have hmul := mul_le_mul_of_nonneg_left hD (sub_pos.mpr hβ1).le
    rwa [← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hβ1).ne', one_mul] at hmul
  rw [realPowerSum_def]
  exact (Real.log_le_iff_le_exp (ENNReal.toReal_pos (renyiMoment_pos p).ne' hp_top)).mp hlog

/-- Monotonicity `realPowerSum α p ≤ realPowerSum β p` when `β ≤ α` and `powerSum β p ≠ ⊤`. -/
theorem realPowerSum_anti_of_le {G : Type*} {p : PMF G} {α β : ℝ} (hβα : β ≤ α)
    (hfin : powerSum β p ≠ ⊤) : realPowerSum α p ≤ realPowerSum β p := by
  rw [realPowerSum_def, realPowerSum_def]
  exact ENNReal.toReal_mono hfin (powerSum_anti_of_le p hβα)

/-- Rényi tail bound $\mathbb{P}(X \notin A_\tau) \le e^{(1-\beta)D} \tau^{1-\beta}$ for
$0 < \beta < 1$ and $\tau > 0$. -/
theorem toOuterMeasure_compl_heavyAtomSet_le_of_lt_one {G : Type*} {p : PMF G} {β D τ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hD0 : 0 ≤ D) (hD : renyiEntropy β p ≤ ENNReal.ofReal D)
    (hτ : 0 < τ) :
    (p.toOuterMeasure (heavyAtomSet p τ)ᶜ).toReal ≤ Real.exp ((1 - β) * D) * τ ^ (1 - β) := by
  classical
  have hp_top : renyiMoment β p ≠ ⊤ := powerSum_ne_top_of_renyiEntropy_le hβ0 hβ1 hD
  have hsum_β : Summable (fun a : G ↦ (p a).toReal ^ β) := summable_pmf_toReal_rpow p hp_top
  have hpt : ∀ a : G, (if a ∈ (heavyAtomSet p τ)ᶜ then (p a).toReal else 0) ≤
      (p a).toReal ^ β * τ ^ (1 - β) := fun a ↦ by
    split_ifs with ha
    · rw [Set.mem_compl_iff, mem_heavyAtomSet_iff] at ha
      have hlt : (p a).toReal < τ := not_le.mp ha
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (p a).toReal) with h0 | hpos
      · rw [← h0, Real.zero_rpow hβ0.ne', zero_mul]
      · conv_lhs => rw [← Real.rpow_one (p a).toReal, show (1 : ℝ) = β + (1 - β) by ring,
          Real.rpow_add hpos β (1 - β)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hpos.le hlt.le (sub_pos.mpr hβ1).le) (Real.rpow_nonneg hpos.le β)
    · exact mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg β) (Real.rpow_nonneg hτ.le _)
  have hmeas_eq : (p.toOuterMeasure (heavyAtomSet p τ)ᶜ).toReal =
      ∑' a : G, if a ∈ (heavyAtomSet p τ)ᶜ then (p a).toReal else 0 := by
    rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq fun a ↦ by
      simp only [Set.indicator_apply]; split_ifs <;> simp [p.apply_ne_top a]]
    exact tsum_congr fun a ↦ by simp only [Set.indicator_apply]; split_ifs <;> simp
  have hsum_lhs : Summable (fun a : G ↦ if a ∈ (heavyAtomSet p τ)ᶜ then (p a).toReal else 0) :=
    (summable_pmf_toReal p).of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
  calc (p.toOuterMeasure (heavyAtomSet p τ)ᶜ).toReal
      ≤ ∑' a : G, (p a).toReal ^ β * τ ^ (1 - β) := by
        rw [hmeas_eq]; exact hsum_lhs.tsum_le_tsum hpt (hsum_β.mul_right _)
    _ = realPowerSum β p * τ ^ (1 - β) := by
        rw [tsum_mul_right, ← realRenyiMoment_eq_tsum_toReal_rpow p hβ0,
          realRenyiMoment_def, renyiMoment_def, realPowerSum_def, powerSum_def]
    _ ≤ Real.exp ((1 - β) * D) * τ ^ (1 - β) :=
        mul_le_mul_of_nonneg_right (realPowerSum_le_exp_of_renyiEntropy_le hβ0 hβ1 hD0 hD)
          (Real.rpow_nonneg hτ.le _)

/-- For `1 < α`, `RenyiDeficitWellDefined α h p` holds unconditionally for every `p : PMF G`. -/
theorem renyiDeficitWellDefined_of_one_lt {G : Type*} {α : ℝ} (hα : 1 < α) (h : ℕ)
    (p : PMF G) : RenyiDeficitWellDefined α h p := by
  rw [renyiDeficitWellDefined_def, ite_eq_right hα.ne']
  exact ((renyiMoment_le_one_of_one_lt (multisetLaw p h) hα).trans_lt ENNReal.one_lt_top).ne

/-- Subcritical Rényi budget `renyiEntropy β p ≤ ENNReal.ofReal D` (`0 < β < 1`) implies
`RenyiDeficitWellDefined α h p` for every `α ≥ β` (including `α = 1` and `α > 1`). -/
theorem renyiDeficitWellDefined_of_renyiEntropy_le {G : Type*} {p : PMF G} {α β D : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) (hD : renyiEntropy β p ≤ ENNReal.ofReal D)
    (h : ℕ) : RenyiDeficitWellDefined α h p := by
  rcases lt_trichotomy α 1 with hα1 | rfl | hα1
  · rw [renyiDeficitWellDefined_def, ite_eq_right hα1.ne]
    have hpβ : powerSum β p ≠ ⊤ := powerSum_ne_top_of_renyiEntropy_le hβ0 hβ1 hD
    have hpα : powerSum α p ≠ ⊤ := ne_top_of_le_ne_top hpβ (powerSum_anti_of_le p hβα)
    exact ne_top_of_le_ne_top (ENNReal.pow_ne_top hpα)
      (renyiMoment_multisetLaw_le_of_lt_one p h (hβ0.trans_le hβα) hα1)
  · rw [renyiDeficitWellDefined_def, ite_eq_left rfl, ← InformationTheory.pmfRenyiEntropy_one]
    have hle : InformationTheory.pmfRenyiEntropy 1 p ≤ renyiEntropy β p := by
      rw [renyiEntropy_def]
      exact InformationTheory.pmfRenyiEntropy_anti p (ENNReal.ofReal_le_one.mpr hβ1.le)
    exact ((hle.trans hD).trans_lt ENNReal.ofReal_lt_top).ne
  · exact renyiDeficitWellDefined_of_one_lt hα1 h p

/-- Shannon tail bound $\mathbb{P}(X \notin A_\tau) \le D / \log(1 / \tau)$ for $0 < \tau < 1$. -/
theorem toOuterMeasure_compl_heavyAtomSet_le_of_shannon {G : Type*} {p : PMF G} {D τ : ℝ}
    (hD0 : 0 ≤ D) (hD : InformationTheory.pmfShannonEntropy p ≤ ENNReal.ofReal D)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (p.toOuterMeasure (heavyAtomSet p τ)ᶜ).toReal ≤ D / Real.log (1 / τ) := by
  have hlog_pos : 0 < Real.log (1 / τ) := Real.log_pos (one_lt_div hτ0 |>.mpr hτ1)
  have hpt : ∀ a : G, ENNReal.ofReal (Real.log (1 / τ)) * (heavyAtomSet p τ)ᶜ.indicator p a ≤
      ENNReal.ofReal (-(p a).toReal * Real.log (p a).toReal) := fun a ↦ by
    by_cases ha : a ∈ (heavyAtomSet p τ)ᶜ
    · rw [Set.indicator_of_mem ha]
      rw [Set.mem_compl_iff, mem_heavyAtomSet_iff] at ha
      have hlt : (p a).toReal < τ := not_le.mp ha
      rcases eq_or_ne (p a) 0 with h0 | hne0
      · simp [h0]
      · have hpos : 0 < (p a).toReal := ENNReal.toReal_pos hne0 (p.apply_ne_top a)
        conv_lhs =>
          rw [← ENNReal.ofReal_toReal (p.apply_ne_top a), ← ENNReal.ofReal_mul hlog_pos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hlog_le : Real.log (1 / τ) ≤ -Real.log (p a).toReal := by
          rw [← Real.log_inv]
          exact Real.log_le_log (by positivity) ((one_div τ) ▸ inv_anti₀ hpos hlt.le)
        nlinarith
    · rw [Set.indicator_of_notMem ha, mul_zero]; exact zero_le
  have htsum_le : ENNReal.ofReal (Real.log (1 / τ)) * p.toOuterMeasure (heavyAtomSet p τ)ᶜ ≤
      ENNReal.ofReal D := by
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    exact (CompleteLattice.summable.tsum_le_tsum hpt CompleteLattice.summable).trans
      (InformationTheory.pmfShannonEntropy_def p ▸ hD)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htsum_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hlog_pos.le, ENNReal.toReal_ofReal hD0] at hreal
  exact (le_div_iff₀' hlog_pos).mpr hreal

/-- Supercritical Rényi budget lower bound $P_\beta \ge e^{-(\beta - 1)D}$ when $\beta > 1$ and
$H_\beta(X) \le D$. -/
theorem exp_neg_le_realPowerSum_of_one_lt {G : Type*} {p : PMF G} {β D : ℝ}
    (hβ : 1 < β) (hD0 : 0 ≤ D) (hD : renyiEntropy β p ≤ ENNReal.ofReal D) :
    Real.exp (-((β - 1) * D)) ≤ realPowerSum β p := by
  have hp_top : renyiMoment β p ≠ ⊤ :=
    ((renyiMoment_le_one_of_one_lt p hβ).trans_lt ENNReal.one_lt_top).ne
  obtain ⟨hent, _⟩ := renyiEntropy_eq_ofReal_of_ne_one p (zero_lt_one.trans hβ) hβ.ne' hp_top
  rw [hent, ENNReal.ofReal_le_ofReal_iff hD0] at hD
  have hmul := mul_le_mul_of_nonneg_left hD (sub_pos.mpr hβ).le
  have hinv : (β - 1) * (1 - β)⁻¹ = -1 := by
    have hne : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.ne
    field_simp [hne]; ring
  rw [← mul_assoc, hinv, neg_one_mul] at hmul
  rw [realPowerSum_def]
  exact (Real.le_log_iff_exp_le (ENNReal.toReal_pos (renyiMoment_pos p).ne' hp_top)).mp
    (by linarith)

/-- Summability of `((p a).toReal) ^ β` on `(heavyAtomSet p τ)ᶜ` for `1 < β`. -/
theorem summable_compl_heavyAtomSet_rpow {G : Type*} (p : PMF G) {β : ℝ} (hβ : 1 < β) (τ : ℝ) :
    Summable (fun a : ↑(heavyAtomSet p τ)ᶜ ↦ ((p a.1).toReal) ^ β) :=
  (summable_pmf_toReal_rpow p
    ((renyiMoment_le_one_of_one_lt p hβ).trans_lt ENNReal.one_lt_top).ne).comp_injective
    Subtype.coe_injective

/-- Tail $\beta$-power-sum bound $\sum_{a \notin A_\tau} p_a^\beta \le \tau^{\beta - 1}$ for
$\beta > 1$ and $\tau > 0$. -/
theorem tsum_compl_heavyAtomSet_rpow_le {G : Type*} (p : PMF G) {β τ : ℝ}
    (hβ : 1 < β) (hτ : 0 < τ) :
    (∑' a : ↑(heavyAtomSet p τ)ᶜ, ((p a.1).toReal) ^ β) ≤ τ ^ (β - 1) := by
  have hsum_p : Summable (fun a : ↑(heavyAtomSet p τ)ᶜ ↦ (p a.1).toReal) :=
    (summable_pmf_toReal p).comp_injective Subtype.coe_injective
  have hpt : ∀ a : ↑(heavyAtomSet p τ)ᶜ, ((p a.1).toReal) ^ β ≤ (p a.1).toReal * τ ^ (β - 1) :=
    fun a ↦ by
      have ha := a.2; rw [Set.mem_compl_iff, mem_heavyAtomSet_iff] at ha
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (p a.1).toReal) with h0 | hpos
      · rw [← h0, Real.zero_rpow (zero_lt_one.trans hβ).ne', zero_mul]
      · conv_lhs => rw [show β = 1 + (β - 1) by ring, Real.rpow_add hpos 1 (β - 1), Real.rpow_one]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hpos.le (not_le.mp ha).le (sub_pos.mpr hβ).le) hpos.le
  calc (∑' a : ↑(heavyAtomSet p τ)ᶜ, ((p a.1).toReal) ^ β)
      ≤ ∑' a : ↑(heavyAtomSet p τ)ᶜ, (p a.1).toReal * τ ^ (β - 1) :=
        (summable_compl_heavyAtomSet_rpow p hβ τ).tsum_le_tsum hpt (hsum_p.mul_right _)
    _ = (∑' a : ↑(heavyAtomSet p τ)ᶜ, (p a.1).toReal) * τ ^ (β - 1) := tsum_mul_right
    _ ≤ 1 * τ ^ (β - 1) := mul_le_mul_of_nonneg_right
        ((Summable.tsum_le_tsum_of_inj Subtype.val Subtype.coe_injective
          (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ le_rfl) hsum_p
          (summable_pmf_toReal p)).trans_eq (tsum_pmf_toReal p))
        (Real.rpow_nonneg hτ.le _)
    _ = τ ^ (β - 1) := one_mul _

end EntropyBudgetEstimates

/-! ### Shannon Excess-Fibre Bound -/

section ShannonExcessFibre

private lemma summable_fibreOrderStat {W Z : Type*} [Countable W] {w : W → ℝ}
    (hw : ∀ u, 0 ≤ w u) (hsum : Summable w) (π : W → Z) (z : Z) :
    Summable (fibreOrderStat w π z) := by
  classical
  let P := { u : W // π u = z ∧ 0 < w u }
  obtain ⟨r, hr⟩ := Countable.exists_injective_nat P
  have hsumP : Summable (fun x : P ↦ w x.1) := hsum.comp_injective Subtype.coe_injective
  have hfin : ∀ x : P, { y : P | w x.1 ≤ w y.1 }.Finite :=
    fun x ↦ finite_const_le_of_summable (fun y : P ↦ y.2.2.le) hsumP x.2.2
  let rk : P → ℕ := weightDescRank (fun x : P ↦ w x.1) r
  refine summable_of_sum_le (fibreOrderStat_nonneg w π z) (c := ∑' u : P, w u.1) fun S ↦ ?_
  let S_pos := S.filter fun j ↦ ∃ u : P, rk u = j
  have hS_eq : ∑ j ∈ S, fibreOrderStat w π z j = ∑ j ∈ S_pos, fibreOrderStat w π z j := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun j ↦ ∃ u : P, rk u = j)]
    have hzero : ∑ j ∈ S.filter (fun j ↦ ¬ ∃ u : P, rk u = j), fibreOrderStat w π z j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hnot := (Finset.mem_filter.mp hj).2
        refine (fibreOrderStat_eq_of_rank hw hsum π z hr j).2 fun u ↦ ?_
        by_contra! hju; rcases eq_or_lt_of_le hju with heq | hlt
        · exact hnot ⟨u, heq.symm⟩
        · obtain ⟨y, _, hyj⟩ := exists_weightDescRank_eq_of_lt hfin hr u hlt
          exact hnot ⟨y, hyj⟩
    rw [hzero, add_zero]
  have hex_u : ∀ j : { x // x ∈ S_pos }, ∃ u : P, rk u = j.1 :=
    fun j ↦ (Finset.mem_filter.mp (show j.1 ∈ S.filter _ from j.2)).2
  let liftP : { x // x ∈ S_pos } → P := fun j ↦ (hex_u j).choose
  have hlift_inj : Function.Injective liftP := fun j₁ j₂ h12 ↦ Subtype.ext
    (((hex_u j₁).choose_spec).symm.trans (congrArg rk h12 |>.trans (hex_u j₂).choose_spec))
  let SP : Finset P := S_pos.attach.map ⟨liftP, hlift_inj⟩
  have hSP_eq : ∑ j ∈ S_pos, fibreOrderStat w π z j = ∑ u ∈ SP, w u.1 := by
    rw [← S_pos.sum_attach, Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ ↦
      (fibreOrderStat_eq_of_rank hw hsum π z hr j.1).1 (liftP j) (hex_u j).choose_spec
  rw [hS_eq, hSP_eq]; exact hsumP.sum_le_tsum SP fun u _ ↦ u.2.2.le

private lemma fibre_sum_eq_range_add_excess {W Z : Type*} [Countable W] {w : W → ℝ}
    (hw : ∀ u, 0 ≤ w u) (hsum : Summable w) (π : W → Z) (z : Z) (g : ℕ) :
    (∑' u : { u : W // π u = z }, w u.1) =
      (∑ j ∈ Finset.range g, fibreOrderStat w π z j ^ (1 : ℝ)) +
        ∑' j : ℕ, if g ≤ j then fibreOrderStat w π z j ^ (1 : ℝ) else 0 := by
  let F := { u : W // π u = z }
  let P := { u : W // π u = z ∧ 0 < w u }
  obtain ⟨r, hr⟩ := Countable.exists_injective_nat P
  have hF_eq_P : (∑' u : F, w u.1) =
      ∑' u : { u : P // 0 ≤ weightDescRank (fun x : P ↦ w x.1) r u }, w u.1.1 ^ (1 : ℝ) := by
    let emb : { u : P // 0 ≤ weightDescRank (fun x : P ↦ w x.1) r u } → F :=
      fun u ↦ ⟨u.1.1, u.1.2.1⟩
    have hemb : Function.Injective emb := fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    refine (Function.Injective.tsum_eq (f := fun u : F ↦ w u.1) hemb fun u hu ↦ ?_).symm.trans
      (tsum_congr fun _ ↦ (Real.rpow_one _).symm)
    by_cases hpos : 0 < w u.1
    · exact ⟨⟨⟨u.1, u.2, hpos⟩, Nat.zero_le _⟩, Subtype.ext rfl⟩
    · rw [Function.mem_support, le_antisymm (not_lt.mp hpos) (hw u.1)] at hu
      exact False.elim (hu rfl)
  have htot := tsum_excess_fibreOrderStat_eq hw hsum π z zero_lt_one 0 r hr
  simp only [Nat.zero_le, ite_true] at htot
  have hsum_stat : Summable (fun j : ℕ ↦ fibreOrderStat w π z j ^ (1 : ℝ)) :=
    (summable_fibreOrderStat hw hsum π z).congr fun _ ↦ (Real.rpow_one _).symm
  let φ₁ : ℕ → ℝ := fun j ↦ if j < g then fibreOrderStat w π z j ^ (1 : ℝ) else 0
  let φ₂ : ℕ → ℝ := fun j ↦ if g ≤ j then fibreOrderStat w π z j ^ (1 : ℝ) else 0
  have hnn : ∀ j, 0 ≤ fibreOrderStat w π z j ^ (1 : ℝ) :=
    fun j ↦ Real.rpow_nonneg (fibreOrderStat_nonneg w π z j) 1
  have hφ₁ : Summable φ₁ := hsum_stat.of_nonneg_of_le
    (fun j ↦ by dsimp only [φ₁]; split_ifs <;> [exact hnn j; exact le_rfl])
    (fun j ↦ by dsimp only [φ₁]; split_ifs <;> [exact le_rfl; exact hnn j])
  have hφ₂ : Summable φ₂ := hsum_stat.of_nonneg_of_le
    (fun j ↦ by dsimp only [φ₂]; split_ifs <;> [exact hnn j; exact le_rfl])
    (fun j ↦ by dsimp only [φ₂]; split_ifs <;> [exact le_rfl; exact hnn j])
  have hsplit : (∑' j : ℕ, fibreOrderStat w π z j ^ (1 : ℝ)) = ∑' j, φ₁ j + ∑' j, φ₂ j := by
    rw [← hφ₁.tsum_add hφ₂]; refine tsum_congr fun j ↦ ?_
    by_cases hj : j < g <;> simp [φ₁, φ₂, hj, not_le.mpr, not_lt.mp]
  have hφ₁_eq : (∑' j : ℕ, φ₁ j) = ∑ j ∈ Finset.range g, fibreOrderStat w π z j ^ (1 : ℝ) :=
    (tsum_eq_sum fun j hj ↦ ite_eq_right fun hlt ↦ hj (Finset.mem_range.mpr hlt)).trans
      (Finset.sum_congr rfl fun _ hj ↦ ite_eq_left (Finset.mem_range.mp hj))
  rw [hF_eq_P, htot, hsplit, hφ₁_eq]

/-- Shannon excess-fibre mass bound: when `1 ≤ g`, `H(X) < ∞`, and $\Delta^{[g]}_{1,f}(X) \le C$,
the total excess-fibre probability mass satisfies $\sum_{u \in I_g} w_u \le C / \log 2$. -/
theorem excessFibrePowerSum_one_le_div_log_two {G Z : Type*} {h g : ℕ} (hg : 1 ≤ g)
    (f : Sym G h → Z) (p : PMF G) (hp : InformationTheory.pmfShannonEntropy p ≠ ⊤)
    {C : ℝ} (hC : listDeficit g 1 f p ≤ C) :
    excessFibrePowerSum (fun u ↦ ((multisetLaw p h) u).toReal) f 1 g ≤ C / Real.log 2 := by
  classical
  let q : PMF (Sym G h) := multisetLaw p h
  let w : Sym G h → ℝ := fun u ↦ (q u).toReal
  have hq_top : InformationTheory.pmfShannonEntropy q ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top h) hp)
      (pmfShannonEntropy_multisetLaw_le_mul p h)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  suffices hall : ∀ χ : Sym G h → Fin g,
      Real.log 2 * excessFibrePowerSum w f 1 g ≤ renyiDeficit 1 (fun u ↦ (f u, χ u)) p by
    have hle_def : Real.log 2 * excessFibrePowerSum w f 1 g ≤ listDeficit g 1 f p := by
      rw [listDeficit_def]
      exact le_csInf ⟨_, fun _ ↦ ⟨0, hg⟩, rfl⟩ fun _ ⟨χ, hr⟩ ↦ hr ▸ hall χ
    exact (le_div_iff₀' hlog2_pos).mpr (hle_def.trans hC)
  intro χ
  let π : Sym G h → Z × Fin g := fun u ↦ (f u, χ u)
  let term : Sym G h → ℝ := fun u ↦ w u * Real.log (((q.map π) (π u)).toReal / w u)
  have hterm_nn : ∀ u, 0 ≤ term u := fun u ↦ condEntropyTerm_nonneg q π u
  have hchain := pmfShannonEntropy_eq_add_cond q π
  have hmap_top : InformationTheory.pmfShannonEntropy (q.map π) ≠ ⊤ :=
    ne_top_of_le_ne_top hq_top (pmfShannonEntropy_map_le q π)
  have hcond_top : (∑' u : Sym G h, ENNReal.ofReal (term u)) ≠ ⊤ :=
    fun htop ↦ hq_top (by rw [hchain, htop, add_top])
  have hterm_sum : Summable term :=
    (ENNReal.summable_toReal hcond_top).congr fun u ↦ ENNReal.toReal_ofReal (hterm_nn u)
  have hdef_eq : renyiDeficit 1 π p = ∑' u : Sym G h, term u := by
    have htoReal := congrArg ENNReal.toReal hchain
    rw [ENNReal.toReal_add hmap_top hcond_top,
      ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top,
      tsum_congr fun u ↦ ENNReal.toReal_ofReal (hterm_nn u)] at htoReal
    rw [renyiDeficit_def, renyiEntropy_one, renyiEntropy_one]; linarith
  let W₀ := { u : Sym G h // 0 < w u }
  have : Countable W₀ := countable_pos_multisetLaw p h
  let w₀ : W₀ → ℝ := fun u ↦ w u.1
  let f₀ : W₀ → Z := fun u ↦ f u.1
  have hw₀_nn : ∀ u : W₀, 0 ≤ w₀ u := fun u ↦ u.2.le
  have hw₀_sum : Summable w₀ := (summable_pmf_toReal q).comp_injective Subtype.coe_injective
  have hterm_W₀ : (∑' u : Sym G h, term u) = ∑' u : W₀, term u.1 := by
    refine (Function.Injective.tsum_eq (f := term) Subtype.coe_injective fun u hu ↦ ?_).symm
    by_cases hpos : 0 < w u
    · exact ⟨⟨u, hpos⟩, rfl⟩
    · have hw0 : w u = 0 := le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg
      rw [Function.mem_support] at hu
      exact False.elim (hu (by dsimp only [term]; rw [hw0, zero_mul]))
  let F : Z → Type _ := fun z ↦ { u : W₀ // f₀ u = z }
  have hterm_sig : Summable (fun p₀ : Σ z : Z, F z ↦ term p₀.2.1.1) :=
    (Equiv.sigmaFiberEquiv f₀).summable_iff.mpr (hterm_sum.comp_injective Subtype.coe_injective)
  have hterm_fib_sum : Summable (fun z : Z ↦ ∑' u : F z, term u.1.1) := hterm_sig.sigma
  have hterm_fib_eq : (∑' u : W₀, term u.1) = ∑' z : Z, ∑' u : F z, term u.1.1 := by
    rw [← hterm_sig.tsum_sigma]
    exact ((Equiv.sigmaFiberEquiv f₀).tsum_eq (fun u : W₀ ↦ term u.1)).symm
  have hfib_ineq : ∀ z : Z,
      Real.log 2 * (∑' j : ℕ, if g ≤ j then fibreOrderStat w₀ f₀ z j ^ (1 : ℝ) else 0) ≤
        ∑' u : F z, term u.1.1 := by
    intro z
    have hwF_sum : Summable (fun u : F z ↦ w₀ u.1) := hw₀_sum.comp_injective Subtype.coe_injective
    have htF_sum : Summable (fun u : F z ↦ term u.1.1) :=
      (hterm_sum.comp_injective Subtype.coe_injective).comp_injective Subtype.coe_injective
    let classSub : Fin g → Type _ := fun c ↦ { u : F z // χ u.1.1 = c }
    have hclass_max : ∀ c : Fin g, Nonempty (classSub c) →
        ∃ μ : classSub c, ∀ u : classSub c, w₀ u.1.1 ≤ w₀ μ.1.1 :=
      fun c _ ↦ exists_max_of_nonempty (fun u ↦ hw₀_nn u.1.1)
        (hwF_sum.comp_injective Subtype.coe_injective)
    let C_ne : Finset (Fin g) := Finset.univ.filter fun c : Fin g ↦ Nonempty (classSub c)
    have hc_ne : ∀ c : { x // x ∈ C_ne }, Nonempty (classSub c.1) :=
      fun c ↦ (Finset.mem_filter.mp (show c.1 ∈ Finset.univ.filter _ from c.2)).2
    let M : Finset (F z) := C_ne.attach.image fun c ↦ (hclass_max c.1 (hc_ne c)).choose.1
    have hM_card : M.card ≤ g := Finset.card_image_le.trans (C_ne.card_attach.trans_le
      ((Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin g)))
    have hpt_notM : ∀ u : F z,
        Real.log 2 * (if u ∈ M then 0 else w₀ u.1) ≤ term u.1.1 := fun u ↦ by
      split_ifs with huM
      · rw [mul_zero]; exact hterm_nn u.1.1
      · let c := χ u.1.1; have hc : Nonempty (classSub c) := ⟨⟨u, rfl⟩⟩
        let μ := (hclass_max c hc).choose
        have hμ_mem : μ.1 ∈ M := Finset.mem_image.mpr
          ⟨⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩, Finset.mem_attach _ _, rfl⟩
        have hne_uμ : u.1.1 ≠ μ.1.1.1 := fun heq ↦
          huM ((Subtype.ext (Subtype.ext heq) : u = μ.1) ▸ hμ_mem)
        have hπ_eq : π u.1.1 = π μ.1.1.1 := Prod.ext (u.2.trans μ.1.2.symm) μ.2.symm
        have hpair_le : q u.1.1 + q μ.1.1.1 ≤ (q.map π) (π u.1.1) := by
          rw [PMF.map_apply]
          refine le_trans ?_ (sum_le_tsum ({u.1.1, μ.1.1.1} : Finset (Sym G h)))
          rw [Finset.sum_pair hne_uμ, ite_eq_left rfl, ite_eq_left hπ_eq]
        have hreal_pair : w u.1.1 + w μ.1.1.1 ≤ ((q.map π) (π u.1.1)).toReal := by
          rw [← ENNReal.toReal_add (q.apply_ne_top _) (q.apply_ne_top _)]
          exact ENNReal.toReal_mono ((q.map π).apply_ne_top _) hpair_le
        have hle_max : w u.1.1 ≤ w μ.1.1.1 := (hclass_max c hc).choose_spec ⟨u, rfl⟩
        have hw_pos : 0 < w u.1.1 := u.1.2
        have hlog_le : Real.log 2 ≤ Real.log (((q.map π) (π u.1.1)).toReal / w u.1.1) :=
          Real.log_le_log zero_lt_two ((le_div_iff₀ hw_pos).mpr (by linarith))
        dsimp only [term, w₀]; nlinarith
    have hsum_notM : Summable (fun u : F z ↦ if u ∈ M then 0 else w₀ u.1) :=
      hwF_sum.of_nonneg_of_le
        (fun u ↦ by split_ifs <;> [exact le_rfl; exact hw₀_nn u.1])
        (fun u ↦ by split_ifs <;> [exact hw₀_nn u.1; exact le_rfl])
    have hsum_inM : Summable (fun u : F z ↦ if u ∈ M then w₀ u.1 else 0) :=
      hwF_sum.of_nonneg_of_le
        (fun u ↦ by split_ifs <;> [exact hw₀_nn u.1; exact le_rfl])
        (fun u ↦ by split_ifs <;> [exact le_rfl; exact hw₀_nn u.1])
    have hsplit_M : (∑' u : F z, w₀ u.1) =
        (∑ u ∈ M, w₀ u.1 ^ (1 : ℝ)) + ∑' u : F z, if u ∈ M then 0 else w₀ u.1 := by
      have h1 : (∑' u : F z, if u ∈ M then w₀ u.1 else 0) = ∑ u ∈ M, w₀ u.1 ^ (1 : ℝ) :=
        (tsum_eq_sum fun _ hu ↦ ite_eq_right hu).trans
          (Finset.sum_congr rfl fun _ hu ↦ (ite_eq_left hu).trans (Real.rpow_one _).symm)
      rw [← h1, ← hsum_inM.tsum_add hsum_notM]
      exact tsum_congr fun u ↦ by by_cases hu : u ∈ M <;> simp [hu]
    have hmaj := sum_finset_rpow_le_sum_range_fibreOrderStat hw₀_nn hw₀_sum f₀ z zero_lt_one M
      hM_card
    have htop_ex := fibre_sum_eq_range_add_excess hw₀_nn hw₀_sum f₀ z g
    have hex_le : (∑' j : ℕ, if g ≤ j then fibreOrderStat w₀ f₀ z j ^ (1 : ℝ) else 0) ≤
        ∑' u : F z, if u ∈ M then 0 else w₀ u.1 := by linarith
    calc Real.log 2 * (∑' j : ℕ, if g ≤ j then fibreOrderStat w₀ f₀ z j ^ (1 : ℝ) else 0)
        ≤ Real.log 2 * ∑' u : F z, if u ∈ M then 0 else w₀ u.1 :=
          mul_le_mul_of_nonneg_left hex_le hlog2_pos.le
      _ = ∑' u : F z, Real.log 2 * (if u ∈ M then 0 else w₀ u.1) := tsum_mul_left.symm
      _ ≤ ∑' u : F z, term u.1.1 := (hsum_notM.mul_left _).tsum_le_tsum hpt_notM htF_sum
  have hsum_ex_z : Summable (fun z : Z ↦
      ∑' j : ℕ, if g ≤ j then fibreOrderStat w₀ f₀ z j ^ (1 : ℝ) else 0) :=
    Summable.of_nonneg_of_le
      (fun z ↦ tsum_nonneg fun j ↦ by
        split_ifs <;> [exact Real.rpow_nonneg (fibreOrderStat_nonneg w₀ f₀ z j) 1; exact le_rfl])
      (fun z ↦ (le_div_iff₀' hlog2_pos).mpr (hfib_ineq z))
      (hterm_fib_sum.mul_right (Real.log 2)⁻¹ |>.congr fun _ ↦ (div_eq_mul_inv _ _).symm)
  rw [← excessFibrePowerSum_pos_subtype_eq w f 1 g, excessFibrePowerSum_def, ← tsum_mul_left,
    hdef_eq, hterm_W₀, hterm_fib_eq]
  exact (hsum_ex_z.mul_left _).tsum_le_tsum hfib_ineq hterm_fib_sum

end ShannonExcessFibre

/-! ### Excess-Fibre Power Sum and $O(C)$ Constant -/

section ExcessFibrePowerSum

/-- Piecewise excess-fibre bound constant $K_{\alpha,\beta,D,h}(C)$ controlling
$\sum_{u \in I_g} w_u^\alpha$ across $\alpha < 1$, $\alpha = 1$, and $\alpha > 1$. -/
noncomputable def excessBoundConst (α β D : ℝ) (h : ℕ) (C : ℝ) : ℝ :=
  if α < 1 then
    (1 - Real.exp (-(1 - α) * C)) * Real.exp ((h : ℝ) * (1 - β) * D) / |(2 : ℝ) - (2 : ℝ) ^ α|
  else if α = 1 then
    C / Real.log 2
  else
    ((h.factorial : ℝ) ^ (α - 1) * (Real.exp ((α - 1) * C) - 1)) / |(2 : ℝ) - (2 : ℝ) ^ α|

/-- Definitional unfolding of `excessBoundConst`. -/
theorem excessBoundConst_def (α β D : ℝ) (h : ℕ) (C : ℝ) :
    excessBoundConst α β D h C =
      if α < 1 then
        (1 - Real.exp (-(1 - α) * C)) * Real.exp ((h : ℝ) * (1 - β) * D) /
          |(2 : ℝ) - (2 : ℝ) ^ α|
      else if α = 1 then
        C / Real.log 2
      else
        ((h.factorial : ℝ) ^ (α - 1) * (Real.exp ((α - 1) * C) - 1)) /
          |(2 : ℝ) - (2 : ℝ) ^ α| := by rfl

theorem excessBoundConst_of_lt_one {α : ℝ} (hα : α < 1) (β D : ℝ) (h : ℕ) (C : ℝ) :
    excessBoundConst α β D h C =
      (1 - Real.exp (-(1 - α) * C)) * Real.exp ((h : ℝ) * (1 - β) * D) /
        |(2 : ℝ) - (2 : ℝ) ^ α| := by
  rw [excessBoundConst_def, ite_eq_left hα]

@[simp]
theorem excessBoundConst_of_eq_one (β D : ℝ) (h : ℕ) (C : ℝ) :
    excessBoundConst 1 β D h C = C / Real.log 2 := by
  rw [excessBoundConst_def, ite_eq_right (lt_irrefl 1), ite_eq_left rfl]

theorem excessBoundConst_of_one_lt {α : ℝ} (hα : 1 < α) (β D : ℝ) (h : ℕ) (C : ℝ) :
    excessBoundConst α β D h C =
      ((h.factorial : ℝ) ^ (α - 1) * (Real.exp ((α - 1) * C) - 1)) /
        |(2 : ℝ) - (2 : ℝ) ^ α| := by
  rw [excessBoundConst_def, ite_eq_right (not_lt.mpr hα.le), ite_eq_right hα.ne']

@[simp]
theorem excessBoundConst_zero (α β D : ℝ) (h : ℕ) : excessBoundConst α β D h 0 = 0 := by
  rw [excessBoundConst_def]; split_ifs <;> simp

/-- Nonnegativity of `excessBoundConst α β D h C` for `0 ≤ C`. -/
theorem excessBoundConst_nonneg (α β D : ℝ) (h : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ excessBoundConst α β D h C := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · rw [excessBoundConst_of_lt_one hlt]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
      (Real.exp_pos _).le) (abs_nonneg _)
  · rw [excessBoundConst_of_eq_one]; exact div_nonneg hC (Real.log_pos one_lt_two).le
  · rw [excessBoundConst_of_one_lt hgt]
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (sub_pos.mpr hgt).le hC)))) (abs_nonneg _)

/-- Monotonicity of `C ↦ excessBoundConst α β D h C`. -/
theorem excessBoundConst_mono (α β D : ℝ) (h : ℕ) {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) :
    excessBoundConst α β D h C₁ ≤ excessBoundConst α β D h C₂ := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · rw [excessBoundConst_of_lt_one hlt, excessBoundConst_of_lt_one hlt]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1) (Real.exp_pos _).le) (abs_nonneg _)
  · rw [excessBoundConst_of_eq_one, excessBoundConst_of_eq_one]
    exact div_le_div_of_nonneg_right hC (Real.log_pos one_lt_two).le
  · rw [excessBoundConst_of_one_lt hgt, excessBoundConst_of_one_lt hgt]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hC (sub_pos.mpr hgt).le))
        1) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (abs_nonneg _)

private lemma two_sub_two_rpow_abs_pos {α : ℝ} (hα1 : α ≠ 1) :
    (0 : ℝ) < |(2 : ℝ) - (2 : ℝ) ^ α| :=
  abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hα1
    ((Real.rpow_right_inj zero_lt_two (by norm_num)).mp (by simpa using h.symm)))

/-- Explicit linear $O(C)$ upper bound on `excessBoundConst α β D h C` for `0 ≤ C ≤ 1`. -/
theorem exists_pos_excessBoundConst_le_mul {α : ℝ} (hα : 0 < α) (β D : ℝ) (h : ℕ) :
    ∃ κ > 0, ∀ {C : ℝ}, 0 ≤ C → C ≤ 1 → excessBoundConst α β D h C ≤ κ * C := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · have hd_pos := two_sub_two_rpow_abs_pos hlt.ne
    let κ : ℝ := (1 - α) * Real.exp ((h : ℝ) * (1 - β) * D) / |(2 : ℝ) - (2 : ℝ) ^ α|
    refine ⟨κ, div_pos (mul_pos (sub_pos.mpr hlt) (Real.exp_pos _)) hd_pos, fun {C} _ _ ↦ ?_⟩
    rw [excessBoundConst_of_lt_one hlt]
    have h1 : 1 - Real.exp (-(1 - α) * C) ≤ (1 - α) * C := by
      linarith [Real.add_one_le_exp (-(1 - α) * C)]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
      hd_pos.le).trans_eq (by dsimp only [κ]; ring)
  · refine ⟨(Real.log 2)⁻¹, inv_pos.mpr (Real.log_pos one_lt_two), fun {C} _ _ ↦ ?_⟩
    rw [excessBoundConst_of_eq_one, div_eq_inv_mul]
  · have hd_pos := two_sub_two_rpow_abs_pos hgt.ne'
    have hfac_pos : (0 : ℝ) < (h.factorial : ℝ) ^ (α - 1) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos h)) _
    let κ : ℝ :=
      (h.factorial : ℝ) ^ (α - 1) * ((α - 1) * Real.exp (α - 1)) / |(2 : ℝ) - (2 : ℝ) ^ α|
    refine ⟨κ, div_pos (mul_pos hfac_pos (mul_pos (sub_pos.mpr hgt) (Real.exp_pos _))) hd_pos,
      fun {C} hC0 hC1 ↦ ?_⟩
    rcases eq_or_lt_of_le hC0 with rfl | hC_pos
    · simp
    · rw [excessBoundConst_of_one_lt hgt]
      have hmvt : Real.exp ((α - 1) * C) - 1 ≤ (α - 1) * Real.exp (α - 1) * C := by
        have hderiv : ∀ x ∈ Set.Ioo 0 C,
            HasDerivAt (fun t : ℝ ↦ Real.exp ((α - 1) * t))
              (Real.exp ((α - 1) * x) * (α - 1)) x := fun x _ ↦
          ((Real.hasDerivAt_exp ((α - 1) * x)).comp x
            ((hasDerivAt_id x).const_mul (α - 1))).congr_deriv (by ring)
        have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp ((α - 1) * t)) (Set.Icc 0 C) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ Real.exp ((α - 1) * t))
          (fun x ↦ Real.exp ((α - 1) * x) * (α - 1)) hC_pos hcont hderiv
        rw [mul_zero, Real.exp_zero, sub_zero, eq_div_iff hC_pos.ne'] at hsl
        have hexp_le : Real.exp ((α - 1) * ξ) ≤ Real.exp (α - 1) :=
          Real.exp_le_exp.mpr (by have := hξ.2; nlinarith [sub_pos.mpr hgt])
        calc Real.exp ((α - 1) * C) - 1 = Real.exp ((α - 1) * ξ) * (α - 1) * C := hsl.symm
          _ ≤ Real.exp (α - 1) * (α - 1) * C := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hexp_le (sub_pos.mpr hgt).le) hC_pos.le
          _ = (α - 1) * Real.exp (α - 1) * C := by ring
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmvt hfac_pos.le)
        hd_pos.le).trans_eq (by dsimp only [κ]; ring)

/-- Asymptotic bound $K_{\alpha,\beta,D,h}(C) = O(C)$ as $C \to 0^+$. -/
theorem isBigO_excessBoundConst {α : ℝ} (hα : 0 < α) (β D : ℝ) (h : ℕ) :
    (excessBoundConst α β D h) =O[nhdsWithin 0 (Set.Ici 0)] id := by
  obtain ⟨κ, _, hbound⟩ := exists_pos_excessBoundConst_le_mul hα β D h
  refine Asymptotics.IsBigO.of_bound κ ?_
  filter_upwards [Icc_mem_nhdsGE zero_lt_one] with C hC
  rw [Real.norm_eq_abs, id_eq, Real.norm_eq_abs,
    abs_of_nonneg (excessBoundConst_nonneg α β D h hC.1), abs_of_nonneg hC.1]
  exact hbound hC.1 hC.2

/-- Nonnegativity of `listDeficit g α f p` when `1 ≤ g`, `0 < α`, and `RenyiDeficitWellDefined`. -/
theorem listDeficit_nonneg {G Z : Type*} {h g : ℕ} (hg : 1 ≤ g) {α : ℝ} (hα : 0 < α)
    (f : Sym G h → Z) (p : PMF G) (hwd : RenyiDeficitWellDefined α h p) :
    0 ≤ listDeficit g α f p := by
  rw [listDeficit_def]
  exact le_csInf ⟨_, fun _ ↦ ⟨0, hg⟩, rfl⟩ fun _ ⟨_, hr⟩ ↦ hr ▸ renyiDeficit_nonneg hα _ p hwd

/-- Exact identity $\mathcal{L}_{\alpha,g}(f) = M_\alpha(U_h)\,|1 - e^{-(1-\alpha)
\Delta^{[g]}_{\alpha,f}(X)}|$ for $\alpha > 0$, $\alpha \ne 1$. -/
theorem powerSumLoss_eq_mul_abs_one_sub_exp {G Z : Type*} {h g : ℕ} (hg : 1 ≤ g)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (f : Sym G h → Z) (p : PMF G)
    (hwd : RenyiDeficitWellDefined α h p) :
    powerSumLoss g α f p =
      realRenyiMoment α (multisetLaw p h) *
        |1 - Real.exp (-(1 - α) * listDeficit g α f p)| := by
  let q := multisetLaw p h
  have hq_top : renyiMoment α q ≠ ⊤ := by
    rw [renyiDeficitWellDefined_def, ite_eq_right hα1] at hwd; exact hwd
  let M : ℝ := realRenyiMoment α q
  have hM_pos : 0 < M := ENNReal.toReal_pos (renyiMoment_pos q).ne' hq_top
  let φ : ℝ → ℝ := fun x ↦ M * |1 - Real.exp (-(1 - α) * x)|
  have hpt_χ : ∀ χ : Sym G h → Fin g,
      |M - realRenyiMoment α (q.map (fun u ↦ (f u, χ u)))| =
        φ (renyiDeficit α (fun u ↦ (f u, χ u)) p) := fun χ ↦ by
    let π := fun u : Sym G h ↦ (f u, χ u)
    have htoReal := congrArg ENNReal.toReal (renyiMoment_eq_mul_exp_renyiDeficit hα0 hα1 π p hwd)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at htoReal
    have hmap_eq : realRenyiMoment α (q.map π) =
        M * Real.exp (-(1 - α) * renyiDeficit α π p) := by
      dsimp only [M, q]; rw [realRenyiMoment_def, realRenyiMoment_def, htoReal, mul_assoc,
        ← Real.exp_add]; ring_nf; rw [Real.exp_zero, mul_one]
    rw [hmap_eq, show M - M * Real.exp (-(1 - α) * renyiDeficit α π p) =
      M * (1 - Real.exp (-(1 - α) * renyiDeficit α π p)) by ring, abs_mul, abs_of_pos hM_pos]
  let S : Set ℝ := { d : ℝ | ∃ χ : Sym G h → Fin g, d = renyiDeficit α (fun u ↦ (f u, χ u)) p }
  have hS_ne : S.Nonempty := ⟨_, fun _ ↦ ⟨0, hg⟩, rfl⟩
  have hS_nn : ∀ d ∈ S, 0 ≤ d := fun _ ⟨_, hd⟩ ↦ hd ▸ renyiDeficit_nonneg hα0 _ p hwd
  have hS_bdd : BddBelow S := ⟨0, hS_nn⟩
  have himg : { r : ℝ | ∃ χ : Sym G h → Fin g,
      r = |M - realRenyiMoment α (q.map (fun u ↦ (f u, χ u)))| } = φ '' S := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_image, S]
    exact ⟨fun ⟨χ, hr⟩ ↦ ⟨_, ⟨χ, rfl⟩, (hr.trans (hpt_χ χ)).symm⟩,
      fun ⟨d, ⟨χ, hd⟩, hr⟩ ↦ ⟨χ, hr.symm.trans (hd ▸ (hpt_χ χ).symm)⟩⟩
  have hφ_mono : MonotoneOn φ (Set.Ici 0) := fun x hx y hy hxy ↦ by
    dsimp only [φ]; refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · have hx1 : Real.exp (-(1 - α) * x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have : 0 ≤ x := hx; nlinarith)
      have hy1 : Real.exp (-(1 - α) * y) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have : 0 ≤ y := hy; nlinarith)
      rw [abs_of_nonneg (sub_nonneg.mpr hx1), abs_of_nonneg (sub_nonneg.mpr hy1)]
      exact sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1
    · rw [abs_sub_comm 1, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp
          (by have : 0 ≤ x := hx; nlinarith))),
        abs_sub_comm 1, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp
          (by have : 0 ≤ y := hy; nlinarith)))]
      exact sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith)) 1
  have hφ_cont : Continuous φ := continuous_const.mul
    (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))).abs
  rw [powerSumLoss_def, listDeficit_def]
  change sInf { r : ℝ | ∃ χ : Sym G h → Fin g,
      r = |M - realRenyiMoment α (q.map (fun u ↦ (f u, χ u)))| } = φ (sInf S)
  rw [himg]
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    (le_csInf (hS_ne.image φ) fun _ ⟨d, hdS, hr⟩ ↦
      hr ▸ hφ_mono (Real.sInf_nonneg hS_nn) (hS_nn d hdS) (csInf_le hS_bdd hdS))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hφ_cont.continuousAt ε hε
  obtain ⟨d, hdS, hd_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right (sInf S) hδ_pos)
  have hdist : dist d (sInf S) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd hdS))]; linarith
  have hφ_lt : φ d < φ (sInf S) + ε := by
    have h := hδ hdist; rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).2]
  have hbdd_img : BddBelow (φ '' S) :=
    ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ mul_nonneg hM_pos.le (abs_nonneg _)⟩
  have hmem_img : φ d ∈ φ '' S := ⟨d, hdS, rfl⟩
  exact (csInf_le hbdd_img hmem_img).trans_lt hφ_lt

/-- Excess-fibre $\alpha$-power-sum bound $T_{\alpha,g}(f) \le \mathcal{L}_{\alpha,g}(f) / d_\alpha$
for $\alpha > 0$, $\alpha \ne 1$, and finite moment $M_\alpha(U_h) < \infty$. -/
theorem excessFibrePowerSum_le_powerSumLoss_div {G Z : Type*} {h g : ℕ} (hg : 1 ≤ g)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (f : Sym G h → Z) (p : PMF G)
    (hfin : renyiMoment α (multisetLaw p h) ≠ ⊤) :
    excessFibrePowerSum (fun u ↦ ((multisetLaw p h) u).toReal) f α g ≤
      powerSumLoss g α f p / |(2 : ℝ) - (2 : ℝ) ^ α| := by
  classical
  let q := multisetLaw p h
  let w : Sym G h → ℝ := fun u ↦ (q u).toReal
  let W₀ := { u : Sym G h // 0 < w u }
  have : Countable W₀ := countable_pos_multisetLaw p h
  let w₀ : W₀ → ℝ := fun u ↦ w u.1
  have hw₀_sum : Summable w₀ := (summable_pmf_toReal q).comp_injective Subtype.coe_injective
  have hw₀_pow : Summable (fun u : W₀ ↦ w₀ u ^ α) :=
    (summable_pmf_toReal_rpow q hfin).comp_injective Subtype.coe_injective
  refine (le_div_iff₀' (two_sub_two_rpow_abs_pos hα1)).mpr (le_powerSumLoss hg α f p fun χ ↦ ?_)
  let π : Sym G h → Z × Fin g := fun u ↦ (f u, χ u)
  have hcoarse := coarse_ineq_of_nonneg w₀ (fun u ↦ u.2.le) hw₀_sum (fun u ↦ f u.1) hα0 hα1
    hw₀_pow (fun u ↦ χ u.1)
  rw [excessFibrePowerSum_pos_subtype_eq w f α g] at hcoarse
  have h1 : (∑' u : W₀, w₀ u ^ α) = realRenyiMoment α q := by
    rw [realRenyiMoment_eq_tsum_toReal_rpow q hα0]
    refine Function.Injective.tsum_eq (f := fun u : Sym G h ↦ w u ^ α) Subtype.coe_injective
      fun u hu ↦ ?_
    by_cases hpos : 0 < w u
    · exact ⟨⟨u, hpos⟩, rfl⟩
    · rw [Function.mem_support, le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg,
        Real.zero_rpow hα0.ne'] at hu
      exact False.elim (hu rfl)
  have h2 : (∑' zc : Z × Fin g,
      (∑' u : { u : W₀ // f u.1 = zc.1 ∧ χ u.1 = zc.2 }, w₀ u.1) ^ α) =
      realRenyiMoment α (q.map π) := by
    rw [realRenyiMoment_eq_tsum_toReal_rpow (q.map π) hα0]
    refine tsum_congr fun zc ↦ congrArg (· ^ α) ?_
    have hrhs : ((q.map π) zc).toReal = ∑' v : Sym G h, if zc = π v then w v else 0 := by
      rw [PMF.map_apply, ENNReal.tsum_toReal_eq fun v ↦ by split_ifs <;> simp [q.apply_ne_top v]]
      exact tsum_congr fun v ↦ by split_ifs <;> simp [w]
    rw [hrhs]
    let emb : { u : W₀ // f u.1 = zc.1 ∧ χ u.1 = zc.2 } → Sym G h := fun u ↦ u.1.1
    have hemb : Function.Injective emb := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
    refine (tsum_congr fun u ↦ (ite_eq_left (Prod.ext u.2.1.symm u.2.2.symm)).symm).trans
      (Function.Injective.tsum_eq (f := fun v : Sym G h ↦ if zc = π v then w v else 0)
        hemb fun v hv ↦ ?_)
    rw [Function.mem_support] at hv
    by_cases hzc : zc = π v
    · rw [ite_eq_left hzc] at hv
      exact ⟨⟨⟨v, lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hv)⟩,
        (Prod.mk.inj hzc).1.symm, (Prod.mk.inj hzc).2.symm⟩, rfl⟩
    · exact False.elim (hv (ite_eq_right hzc))
  rwa [h1, h2] at hcoarse

/-- Subcritical order-$\alpha$ excess-fibre bound ($\alpha < 1$) under $H_\beta(X) \le D$ with
$0 < \beta \le \alpha$. -/
theorem excessFibrePowerSum_le_excessBoundConst_of_lt_one {G Z : Type*} {h g : ℕ} (hg : 1 ≤ g)
    {α β D C : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβα : β ≤ α) (hD0 : 0 ≤ D)
    (f : Sym G h → Z) (p : PMF G) (hD : renyiEntropy β p ≤ ENNReal.ofReal D)
    (hC : listDeficit g α f p ≤ C) :
    excessFibrePowerSum (fun u ↦ ((multisetLaw p h) u).toReal) f α g ≤
      excessBoundConst α β D h C := by
  have hβ1 : β < 1 := hβα.trans_lt hα1
  have hwd := renyiDeficitWellDefined_of_renyiEntropy_le hβ0 hβ1 hβα hD h
  have hq_top : renyiMoment α (multisetLaw p h) ≠ ⊤ := by
    rw [renyiDeficitWellDefined_def, ite_eq_right hα1.ne] at hwd; exact hwd
  have hpβ_top : powerSum β p ≠ ⊤ := powerSum_ne_top_of_renyiEntropy_le hβ0 hβ1 hD
  have hM_le : realRenyiMoment α (multisetLaw p h) ≤ Real.exp ((h : ℝ) * (1 - β) * D) := by
    have hm_le : renyiMoment α (multisetLaw p h) ≤ powerSum β p ^ h :=
      (renyiMoment_multisetLaw_le_of_lt_one p h hα0 hα1).trans
        (pow_le_pow_left' (powerSum_anti_of_le p hβα) h)
    have hm_real : realRenyiMoment α (multisetLaw p h) ≤ realPowerSum β p ^ h := by
      rw [realRenyiMoment_def, realPowerSum_def, ← ENNReal.toReal_pow]
      exact ENNReal.toReal_mono (ENNReal.pow_ne_top hpβ_top) hm_le
    exact hm_real.trans ((pow_le_pow_left₀ ENNReal.toReal_nonneg
      (realPowerSum_le_exp_of_renyiEntropy_le hβ0 hβ1 hD0 hD) h).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; ring))
  have hd_nn : 0 ≤ listDeficit g α f p := listDeficit_nonneg hg hα0 f p hwd
  have hexp_le1 : Real.exp (-(1 - α) * listDeficit g α f p) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  calc excessFibrePowerSum (fun u ↦ ((multisetLaw p h) u).toReal) f α g
      ≤ powerSumLoss g α f p / |(2 : ℝ) - (2 : ℝ) ^ α| :=
        excessFibrePowerSum_le_powerSumLoss_div hg hα0 hα1.ne f p hq_top
    _ = (realRenyiMoment α (multisetLaw p h) *
          (1 - Real.exp (-(1 - α) * listDeficit g α f p))) / |(2 : ℝ) - (2 : ℝ) ^ α| := by
        rw [powerSumLoss_eq_mul_abs_one_sub_exp hg hα0 hα1.ne f p hwd,
          abs_of_nonneg (sub_nonneg.mpr hexp_le1)]
    _ ≤ excessBoundConst α β D h (listDeficit g α f p) := by
        rw [excessBoundConst_of_lt_one hα1, mul_comm (1 - _)]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hM_le (sub_nonneg.mpr hexp_le1)) (abs_nonneg _)
    _ ≤ excessBoundConst α β D h C := excessBoundConst_mono α β D h hC

/-- Critical order-$\alpha = 1$ excess-fibre bound under `RenyiDeficitWellDefined 1 h p`. -/
theorem excessFibrePowerSum_le_excessBoundConst_of_eq_one {G Z : Type*} {h g : ℕ} (hg : 1 ≤ g)
    (β D : ℝ) {C : ℝ} (f : Sym G h → Z) (p : PMF G)
    (hwd : RenyiDeficitWellDefined 1 h p) (hC : listDeficit g 1 f p ≤ C) :
    excessFibrePowerSum (fun u ↦ ((multisetLaw p h) u).toReal) f 1 g ≤
      excessBoundConst 1 β D h C := by
  rw [renyiDeficitWellDefined_def, ite_eq_left rfl] at hwd
  rw [excessBoundConst_of_eq_one]
  exact excessFibrePowerSum_one_le_div_log_two hg f p hwd hC

/-- Supercritical order-$\alpha > 1$ budget-free excess-fibre bound. -/
theorem excessFibrePowerSum_le_excessBoundConst_of_one_lt {G Z : Type*} {h g : ℕ} (hg : 1 ≤ g)
    {α : ℝ} (hα : 1 < α) (β D : ℝ) {C : ℝ} (f : Sym G h → Z) (p : PMF G)
    (hC : listDeficit g α f p ≤ C) :
    excessFibrePowerSum (fun u ↦ ((multisetLaw p h) u).toReal) f α g ≤
      excessBoundConst α β D h C := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hwd := renyiDeficitWellDefined_of_one_lt hα h p
  have hq_top : renyiMoment α (multisetLaw p h) ≠ ⊤ := by
    rw [renyiDeficitWellDefined_def, ite_eq_right hα.ne'] at hwd; exact hwd
  have hM_le : realRenyiMoment α (multisetLaw p h) ≤ (h.factorial : ℝ) ^ (α - 1) := by
    have hm_le : renyiMoment α (multisetLaw p h) ≤ (h.factorial : ℝ≥0∞) ^ (α - 1) :=
      (renyiMoment_multisetLaw_le_of_one_lt p h hα).trans
        ((mul_le_mul_of_nonneg_left
          (pow_le_one₀ zero_le (powerSum_le_one_of_one_le p hα.le)) zero_le).trans_eq
          (mul_one _))
    have hfac_top : (h.factorial : ℝ≥0∞) ^ (α - 1) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (sub_pos.mpr hα).le (ENNReal.natCast_ne_top _)
    rw [realRenyiMoment_def]
    exact (ENNReal.toReal_mono hfac_top hm_le).trans_eq
      ((ENNReal.toReal_rpow _ _).symm.trans (by rw [ENNReal.toReal_natCast]))
  have hd_nn : 0 ≤ listDeficit g α f p := listDeficit_nonneg hg hα0 f p hwd
  have hexp_ge1 : 1 ≤ Real.exp ((α - 1) * listDeficit g α f p) :=
    Real.one_le_exp (mul_nonneg (sub_pos.mpr hα).le hd_nn)
  have habs : |1 - Real.exp (-(1 - α) * listDeficit g α f p)| =
      Real.exp ((α - 1) * listDeficit g α f p) - 1 := by
    rw [show -(1 - α) * listDeficit g α f p = (α - 1) * listDeficit g α f p by ring,
      abs_sub_comm 1, abs_of_nonneg (sub_nonneg.mpr hexp_ge1)]
  calc excessFibrePowerSum (fun u ↦ ((multisetLaw p h) u).toReal) f α g
      ≤ powerSumLoss g α f p / |(2 : ℝ) - (2 : ℝ) ^ α| :=
        excessFibrePowerSum_le_powerSumLoss_div hg hα0 hα.ne' f p hq_top
    _ = (realRenyiMoment α (multisetLaw p h) *
          (Real.exp ((α - 1) * listDeficit g α f p) - 1)) / |(2 : ℝ) - (2 : ℝ) ^ α| := by
        rw [powerSumLoss_eq_mul_abs_one_sub_exp hg hα0 hα.ne' f p hwd, habs]
    _ ≤ excessBoundConst α β D h (listDeficit g α f p) := by
        rw [excessBoundConst_of_one_lt hα]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hM_le (sub_nonneg.mpr hexp_ge1)) (abs_nonneg _)
    _ ≤ excessBoundConst α β D h C := excessBoundConst_mono α β D h hC

/-- Unified excess-fibre bound for all `1 ≤ α` under `RenyiDeficitWellDefined α h p`. -/
theorem excessFibrePowerSum_le_excessBoundConst_of_one_le {G Z : Type*} {h g : ℕ} (hg : 1 ≤ g)
    {α : ℝ} (hα : 1 ≤ α) (β D : ℝ) {C : ℝ} (f : Sym G h → Z) (p : PMF G)
    (hwd : RenyiDeficitWellDefined α h p) (hC : listDeficit g α f p ≤ C) :
    excessFibrePowerSum (fun u ↦ ((multisetLaw p h) u).toReal) f α g ≤
      excessBoundConst α β D h C := by
  rcases eq_or_lt_of_le hα with rfl | hgt
  · exact excessFibrePowerSum_le_excessBoundConst_of_eq_one hg β D f p hwd hC
  · exact excessFibrePowerSum_le_excessBoundConst_of_one_lt hg hgt β D f p hC

/-- Unified excess-fibre bound under subcritical budget `0 < β < 1`, `β ≤ α`, and
`renyiEntropy β p ≤ ENNReal.ofReal D` (covering all `α ≥ β`). -/
theorem excessFibrePowerSum_le_excessBoundConst_of_renyiEntropy_le {G Z : Type*} {h g : ℕ}
    (hg : 1 ≤ g) {α β D C : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) (hD0 : 0 ≤ D)
    (f : Sym G h → Z) (p : PMF G) (hD : renyiEntropy β p ≤ ENNReal.ofReal D)
    (hC : listDeficit g α f p ≤ C) :
    excessFibrePowerSum (fun u ↦ ((multisetLaw p h) u).toReal) f α g ≤
      excessBoundConst α β D h C := by
  rcases lt_or_ge α 1 with hlt | hge
  · exact excessFibrePowerSum_le_excessBoundConst_of_lt_one hg (hβ0.trans_le hβα) hlt hβ0 hβα hD0
      f p hD hC
  · exact excessFibrePowerSum_le_excessBoundConst_of_one_le hg hge β D f p
      (renyiDeficitWellDefined_of_renyiEntropy_le hβ0 hβ1 hβα hD h) hC

end ExcessFibrePowerSum

end Papers.arxiv_2609_23922
end
