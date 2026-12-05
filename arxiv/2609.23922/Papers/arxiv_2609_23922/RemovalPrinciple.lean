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

public import Papers.arxiv_2609_23922.DeletionAndMass

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB

/-!
# Entropy-Free Moment Removal, Weighted Collision-Removal Principle, and Sidon Stability

This module formalizes the entropy-free moment removal theorem, all four regimes of the weighted
collision-removal principle (together with their extremal stability consequences for
$\Phi^{[g]}_{\alpha,\beta,D,h}(C)$), and the unconditional Shannon Sidon stability corollary
answering the question of Li, Gavalakis, and Kontoyiannis from Jae Oh Woo's paper *"Rényi
stability of $B_h$ sets: a two-order phase diagram and sharp deletion principles"*
(`arXiv:2609.23922`).

## Main declarations

* `Papers.arxiv_2609_23922.deletionCostOn_le_rpow_excessFibrePowerSum`,
  `Papers.arxiv_2609_23922.deletionCostOn_le_rpow_powerSumLoss`:
  entropy-free moment removal $\delta_{f,g}(X) \le T_{\alpha,g}(f)^{1/(h\alpha)} \le
  (\mathcal{L}_{\alpha,g}(f) / d_\alpha)^{1/(h\alpha)}$ when $h\alpha \le 1$.
* `Papers.arxiv_2609_23922.deletionCostOn_le_rpow_excessBoundConst_of_mul_le_one`,
  `Papers.arxiv_2609_23922.exists_pos_deletionCostOn_le_rpow_of_mul_le_one`,
  `Papers.arxiv_2609_23922.exists_pos_extremalListStability_le_rpow_of_mul_le_one`:
  regime $h\alpha \le 1$ of the weighted collision-removal principle and its extremal bound.
* `Papers.arxiv_2609_23922.deletionCostOn_le_of_mul_gt_one_lt_one`,
  `Papers.arxiv_2609_23922.exists_pos_deletionCostOn_le_rpow_of_mul_gt_one_lt_one`,
  `Papers.arxiv_2609_23922.exists_pos_extremalListStability_le_rpow_of_mul_gt_one_lt_one`,
  `Papers.arxiv_2609_23922.exists_pos_deletionCostOn_le_rpow_phaseExponent`,
  `Papers.arxiv_2609_23922.exists_pos_extremalListStability_le_rpow_phaseExponent`:
  subcritical Rényi budget regime ($h\alpha > 1$, $0 < \beta < 1$, $\beta \le \alpha$) and the
  combined $\Theta_h(\alpha,\beta)$ upper bound.
* `Papers.arxiv_2609_23922.deletionCostOn_le_of_shannon`,
  `Papers.arxiv_2609_23922.exists_Ioo_deletionCostOn_le_of_shannon`,
  `Papers.arxiv_2609_23922.exists_Ioo_extremalListStability_mul_log_le_of_shannon`:
  critical Shannon budget regime ($h\alpha > 1$, $\beta = 1$, $\alpha \ge 1$) with exact leading
  logarithmic constant $(h\alpha - 1) D$.
* `Papers.arxiv_2609_23922.exists_isAdmissible_ge_rpow_of_one_lt_beta`,
  `Papers.arxiv_2609_23922.exists_pos_deletionCostOn_le_of_one_lt_beta`,
  `Papers.arxiv_2609_23922.exists_pos_extremalListStability_le_of_one_lt_beta`:
  supercritical Rényi budget regime ($\alpha \ge 1$, $\beta > 1$) without assuming
  $\alpha \ge \beta$.
* `Papers.arxiv_2609_23922.lgkModulus`,
  `Papers.arxiv_2609_23922.lgkModulus_mem_Icc`,
  `Papers.arxiv_2609_23922.tendsto_lgkModulus_nhdsWithin_Ici`,
  `Papers.arxiv_2609_23922.tendsto_lgkModulus_nhdsWithin_Ioi`,
  `Papers.arxiv_2609_23922.exists_isAddSidon_ge_one_sub_lgkModulus`:
  explicit Sidon deletion modulus $\widehat{f}(C, D) \in [0, 1]$, its vanishing as $C \to 0^+$,
  and existence of a Sidon subset $B \subseteq \mathrm{supp}\, X$ retaining mass at least
  $1 - \widehat{f}(C, D)$.

## Source correspondence

* `\label{thm:rawmoment}`, and `\label{cor:lgk}` of `arXiv:2609.23922`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2609_23922

/-! ### Internal Analytic and Extremal Reduction Helpers -/

section Helpers

private lemma self_le_rpow_of_le_one {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hs0 : 0 < s) (hs1 : s ≤ 1) : t ≤ t ^ s := by
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · simp [Real.zero_rpow hs0.ne']
  · exact (Real.rpow_one t).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hpos ht1 hs1)

private lemma rpow_tsum_le_tsum_rpow_real {ι : Type*} {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    (h1 : Summable m) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hs : Summable (fun i ↦ m i ^ s)) : (∑' i, m i) ^ s ≤ ∑' i, m i ^ s := by
  have hle := rpow_tsum_le_tsum_rpow (fun i ↦ ENNReal.ofReal (m i)) hs0 hs1
  rw [← ENNReal.ofReal_tsum_of_nonneg hm h1,
    ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg hm) hs0.le] at hle
  have hrhs : (∑' i, ENNReal.ofReal (m i) ^ s) = ENNReal.ofReal (∑' i, m i ^ s) :=
    (tsum_congr fun i ↦ ENNReal.ofReal_rpow_of_nonneg (hm i) hs0.le).trans
      (ENNReal.ofReal_tsum_of_nonneg (fun i ↦ Real.rpow_nonneg (hm i) s) hs).symm
  rw [hrhs] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun i ↦ Real.rpow_nonneg (hm i) s)).mp hle

private lemma le_rpow_inv_of_le_tsum_and_tsum_rpow_le {ι : Type*} {d c T s : ℝ}
    (hd : 0 ≤ d) (hc : c = 0) (hs0 : 0 < s) (hs1 : s ≤ 1) {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    (h1 : Summable m) (hs : Summable (fun i ↦ m i ^ s))
    (hd_le : d ≤ c + ∑' i, m i) (hts_le : (∑' i, m i ^ s) ≤ T) :
    d ≤ T ^ (1 / s) := by
  rw [hc, zero_add] at hd_le
  have hrpow : d ^ s ≤ T :=
    (Real.rpow_le_rpow hd hd_le hs0.le).trans
      ((rpow_tsum_le_tsum_rpow_real hm h1 hs0 hs1 hs).trans hts_le)
  calc d = (d ^ s) ^ s⁻¹ := (Real.rpow_rpow_inv hd hs0.ne').symm
    _ ≤ T ^ (1 / s) := by
        rw [one_div]; exact Real.rpow_le_rpow (Real.rpow_nonneg hd s) hrpow (inv_nonneg.mpr hs0.le)

private lemma summable_and_tsum_le_mul_of_inj {I J : Type*} (emb : I → J)
    (hemb : Function.Injective emb) {a : I → ℝ} {b : J → ℝ} {M : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hM : 0 ≤ M) (hb_sum : Summable b)
    (hle : ∀ i, a i ≤ b (emb i) * M) :
    Summable a ∧ (∑' i, a i) ≤ (∑' j, b j) * M := by
  have hbI : Summable (fun i ↦ b (emb i) * M) := (hb_sum.comp_injective hemb).mul_right M
  have ha_sum : Summable a := hbI.of_nonneg_of_le ha hle
  refine ⟨ha_sum, (ha_sum.tsum_le_tsum hle hbI).trans ?_⟩
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right
    (Summable.tsum_le_tsum_of_inj emb hemb (fun _ _ ↦ hb _) (fun _ ↦ le_rfl)
      (hb_sum.comp_injective hemb) hb_sum) hM

private lemma minAtomProb_rpow_mul_le_multisetLaw_rpow {G : Type*} (p : PMF G) {h : ℕ}
    (hh : 1 ≤ h) {α : ℝ} (hα : 0 < α) (u : Sym G h) :
    minAtomProb p u ^ ((h : ℝ) * α) ≤ (((multisetLaw p h) u).toReal) ^ α := by
  rw [Real.rpow_mul (minAtomProb_nonneg p u), Real.rpow_natCast]
  exact Real.rpow_le_rpow (pow_nonneg (minAtomProb_nonneg p u) h)
    (minAtomProb_pow_le_multisetLaw p hh u) hα.le

private lemma summable_and_tsum_minAtomProb_rpow_heavyAtomSet_le {G Z : Type*} {h : ℕ}
    (hh : 1 ≤ h) (g : ℕ) (f : Sym G h → Z) (p : PMF G) {α γ τ : ℝ} (hα : 0 < α)
    (hτ : 0 < τ) (hpow : Summable (fun u : Sym G h ↦ ((multisetLaw p h) u).toReal ^ α))
    (r : { u : Sym G h // 0 < ((multisetLaw p h) u).toReal } → ℕ) (hr : Function.Injective r) :
    Summable (fun u : ExcessMultisetOn f g p r (heavyAtomSet p τ) ↦ minAtomProb p u.1.1 ^ γ) ∧
      (∑' u : ExcessMultisetOn f g p r (heavyAtomSet p τ), minAtomProb p u.1.1 ^ γ) ≤
        excessFibrePowerSum (fun u ↦ ((multisetLaw p h) u).toReal) f α g *
          τ ^ (-max ((h : ℝ) * α - γ) 0) := by
  let J := { u : { x : Sym G h // 0 < ((multisetLaw p h) x).toReal } //
    g ≤ fibreRank (fun x ↦ ((multisetLaw p h) x).toReal) f r u }
  let emb : ExcessMultisetOn f g p r (heavyAtomSet p τ) → J := fun u ↦ ⟨u.1, u.2.1⟩
  have hemb : Function.Injective emb := fun _ _ h12 ↦ Subtype.ext (Subtype.mk.inj h12)
  have hJ_sum : Summable (fun u : J ↦ (((multisetLaw p h) u.1.1).toReal) ^ α) :=
    hpow.comp_injective fun _ _ h12 ↦ Subtype.ext (Subtype.ext h12)
  have hpt : ∀ u : ExcessMultisetOn f g p r (heavyAtomSet p τ),
      minAtomProb p u.1.1 ^ γ ≤ (((multisetLaw p h) (emb u).1.1).toReal) ^ α *
        τ ^ (-max ((h : ℝ) * α - γ) 0) := fun u ↦ by
    have hτm : τ ≤ minAtomProb p u.1.1 :=
      (le_minAtomProb_iff p hh u.1.1).mpr fun a ha ↦ (mem_heavyAtomSet_iff p τ a).mp (u.2.2 a ha)
    have hm_pos : 0 < minAtomProb p u.1.1 := hτ.trans_le hτm
    have hm1 : minAtomProb p u.1.1 ≤ 1 := minAtomProb_le_one p u.1.1
    conv_lhs => rw [show γ = (h : ℝ) * α + (γ - (h : ℝ) * α) by ring,
      Real.rpow_add hm_pos ((h : ℝ) * α) (γ - (h : ℝ) * α)]
    have h1 := minAtomProb_rpow_mul_le_multisetLaw_rpow p hh hα u.1.1
    have h2 : minAtomProb p u.1.1 ^ (γ - (h : ℝ) * α) ≤ τ ^ (-max ((h : ℝ) * α - γ) 0) := by
      rcases le_or_gt 0 ((h : ℝ) * α - γ) with hge | hlt
      · rw [max_eq_left hge, show -((h : ℝ) * α - γ) = -(h * α - γ) by rfl,
          show γ - (h : ℝ) * α = -((h : ℝ) * α - γ) by ring,
          Real.rpow_neg hm_pos.le, Real.rpow_neg hτ.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hτ _) (Real.rpow_le_rpow hτ.le hτm hge)
      · rw [max_eq_right hlt.le, neg_zero, Real.rpow_zero]
        exact Real.rpow_le_one hm_pos.le hm1 (by linarith)
    exact mul_le_mul h1 h2 (Real.rpow_nonneg hm_pos.le _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg α)
  obtain ⟨hsum, htsum⟩ := summable_and_tsum_le_mul_of_inj emb hemb
    (fun u ↦ Real.rpow_nonneg (minAtomProb_nonneg p u.1.1) γ)
    (fun u ↦ Real.rpow_nonneg ENNReal.toReal_nonneg α)
    (Real.rpow_nonneg hτ.le _) hJ_sum hpt
  exact ⟨hsum, (excessFibrePowerSum_multisetLaw_eq_tsum p f hα hpow g r hr) ▸ htsum⟩

private lemma exists_rank_summable_heavyAtomSet_rpow {G Z : Type*} {h : ℕ} (hh : 1 ≤ h)
    (g : ℕ) (f : Sym G h → Z) (p : PMF G) {α γ τ : ℝ} (hα : 0 < α)
    (hwd : RenyiDeficitWellDefined α h p) (hτ : 0 < τ) :
    ∃ (r : { u : Sym G h // 0 < ((multisetLaw p h) u).toReal } → ℕ),
      Function.Injective r ∧
        Summable (fun u : ExcessMultisetOn f g p r (heavyAtomSet p τ) ↦
          minAtomProb p u.1.1 ^ γ) ∧
        (∑' u : ExcessMultisetOn f g p r (heavyAtomSet p τ), minAtomProb p u.1.1 ^ γ) ≤
          excessFibrePowerSum (fun u ↦ ((multisetLaw p h) u).toReal) f α g *
            τ ^ (-max ((h : ℝ) * α - γ) 0) := by
  have hpow := summable_multisetLaw_rpow_of_wellDefined hα p hwd
  have : Countable { u : Sym G h // 0 < ((multisetLaw p h) u).toReal } :=
    countable_pos_multisetLaw p h
  obtain ⟨r, hr⟩ := Countable.exists_injective_nat
    { u : Sym G h // 0 < ((multisetLaw p h) u).toReal }
  exact ⟨r, hr, summable_and_tsum_minAtomProb_rpow_heavyAtomSet_le hh g f p hα hτ hpow r hr⟩

private lemma deletionCostOn_le_compl_heavyAtomSet_add_excess {G Z : Type*} {h : ℕ} (hh : 1 ≤ h)
    (g : ℕ) (f : Sym G h → Z) (p : PMF G) {α τ : ℝ} (hα : 0 < α) (hhα : 1 < (h : ℝ) * α)
    (hwd : RenyiDeficitWellDefined α h p) (hτ : 0 < τ) :
    deletionCostOn f g p ≤
      (p.toOuterMeasure (heavyAtomSet p τ)ᶜ).toReal +
        excessFibrePowerSum (fun u ↦ ((multisetLaw p h) u).toReal) f α g *
          τ ^ (-((h : ℝ) * α - 1)) := by
  obtain ⟨r, hr, hsum, htsum⟩ :=
    exists_rank_summable_heavyAtomSet_rpow hh g f p (γ := 1) hα hwd hτ
  simp only [Real.rpow_one, max_eq_left (sub_pos.mpr hhα).le] at hsum htsum
  exact (deletionCostOn_le_compl_add_tsum_minAtomProb hh g f p (heavyAtomSet p τ) r hr
    hsum).trans (add_le_add le_rfl htsum)

private lemma renyiDeficitWellDefined_of_shannon_le {G : Type*} {p : PMF G} {α D : ℝ}
    (hα : 1 ≤ α) (hD : InformationTheory.pmfShannonEntropy p ≤ ENNReal.ofReal D) (h : ℕ) :
    RenyiDeficitWellDefined α h p := by
  rcases eq_or_lt_of_le hα with rfl | hgt
  · rw [renyiDeficitWellDefined_def, ite_eq_left rfl]
    exact (hD.trans_lt ENNReal.ofReal_lt_top).ne
  · exact renyiDeficitWellDefined_of_one_lt hgt h p

private lemma deletionCostOn_eq_zero_of_listDeficit_le_zero {G Z : Type*} {h g : ℕ} (hg : 1 ≤ g)
    {α : ℝ} (hα : 0 < α) (f : Sym G h → Z) (p : PMF G) (hwd : RenyiDeficitWellDefined α h p)
    (hC : listDeficit g α f p ≤ 0) : deletionCostOn f g p = 0 := by
  have hzero : listDeficit g α f p = 0 := le_antisymm hC (listDeficit_nonneg hg hα f p hwd)
  have hadm : IsAdmissible f g p.support := (listDeficit_eq_zero_iff hg hα f p hwd).mp hzero
  have hle := deletionCostOn_le_of_subset f g p Set.Subset.rfl hadm
  rw [(p.toOuterMeasure_apply_eq_one_iff p.support).mpr Set.Subset.rfl, ENNReal.toReal_one,
    sub_self] at hle
  exact le_antisymm hle (deletionCostOn_nonneg f g p)

private lemma isAdmissible_singleton {G Z : Type*} {h g : ℕ} (hg : 1 ≤ g) (f : Sym G h → Z)
    (a : G) : IsAdmissible f g ({a} : Set G) := by
  classical
  rw [isAdmissible_iff]; intro z F hF
  rcases eq_or_ne h 0 with rfl | hh0
  · have hsub : F ⊆ {Sym.nil} := fun u hu ↦
      Finset.mem_singleton.mpr (Sym.eq_nil_of_card_zero u)
    exact ((Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)).trans hg
  · have hsub : F ⊆ {Sym.replicate h a} := fun u hu ↦ by
      rw [Finset.mem_singleton]
      exact Sym.ext (Multiset.eq_replicate.mpr
        ⟨u.2, fun x hx ↦ Set.mem_singleton_iff.mp ((hF u hu).1 x (Sym.mem_coe.mp hx))⟩)
    exact ((Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)).trans hg

private lemma extremalListStability_le_of_forall {g h : ℕ} {α β D C B : ℝ} (hB : 0 ≤ B)
    (hub : ∀ (G : Type) (_ : AddCommGroup G) (p : PMF G),
      RenyiDeficitWellDefined α h p → listSidonDeficit g α h p ≤ C →
        renyiEntropy β p ≤ ENNReal.ofReal D → deletionCostOn (symSum h) g p ≤ B) :
    extremalListStability g α β D h C ≤ B := by
  rw [extremalListStability_def]
  set S := { r : ℝ | ∃ (G : Type) (_ : AddCommGroup G) (p : PMF G),
    RenyiDeficitWellDefined α h p ∧ listSidonDeficit g α h p ≤ C ∧
      renyiEntropy β p ≤ ENNReal.ofReal D ∧ r = sidonDeletionCost g h p }
  by_cases hne : S.Nonempty
  · exact csSup_le hne fun _ ⟨G, instG, p, hwd, hC, hD, hr⟩ ↦
      hr ▸ (sidonDeletionCost_def g h p).trans_le (hub G instG p hwd hC hD)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact hB

end Helpers

/-! ### Entropy-Free Moment Removal -/

section EntropyFreeMomentRemoval

/-- Entropy-free excess-fibre removal bound: when `1 ≤ h`, `0 < α`, `(h : ℝ) * α ≤ 1`, and
`renyiMoment α (multisetLaw p h) ≠ ⊤`,
`deletionCostOn f g p ≤ T_{α,g}(f) ^ (1 / (h * α))`. -/
theorem deletionCostOn_le_rpow_excessFibrePowerSum {G Z : Type*} {h g : ℕ} (hh : 1 ≤ h)
    (f : Sym G h → Z) (p : PMF G) {α : ℝ} (hα : 0 < α) (hhα : (h : ℝ) * α ≤ 1)
    (hfin : renyiMoment α (multisetLaw p h) ≠ ⊤) :
    deletionCostOn f g p ≤
      (excessFibrePowerSum (fun u ↦ ((multisetLaw p h) u).toReal) f α g) ^
        (1 / ((h : ℝ) * α)) := by
  let s : ℝ := (h : ℝ) * α
  have hs0 : 0 < s := mul_pos (Nat.cast_pos.mpr hh) hα
  have hpow : Summable (fun u : Sym G h ↦ ((multisetLaw p h) u).toReal ^ α) :=
    summable_pmf_toReal_rpow (multisetLaw p h) hfin
  have : Countable { u : Sym G h // 0 < ((multisetLaw p h) u).toReal } :=
    countable_pos_multisetLaw p h
  obtain ⟨r, hr⟩ := Countable.exists_injective_nat
    { u : Sym G h // 0 < ((multisetLaw p h) u).toReal }
  let J := { u : { x : Sym G h // 0 < ((multisetLaw p h) x).toReal } //
    g ≤ fibreRank (fun x ↦ ((multisetLaw p h) x).toReal) f r u }
  let emb : ExcessMultisetOn f g p r Set.univ → J := fun u ↦ ⟨u.1, u.2.1⟩
  have hemb : Function.Injective emb := fun _ _ h12 ↦ Subtype.ext (Subtype.mk.inj h12)
  have hJ_sum : Summable (fun u : J ↦ (((multisetLaw p h) u.1.1).toReal) ^ α) :=
    hpow.comp_injective fun _ _ h12 ↦ Subtype.ext (Subtype.ext h12)
  have hpt_s : ∀ u : ExcessMultisetOn f g p r Set.univ,
      minAtomProb p u.1.1 ^ s ≤ (((multisetLaw p h) (emb u).1.1).toReal) ^ α * 1 :=
    fun u ↦ (minAtomProb_rpow_mul_le_multisetLaw_rpow p hh hα u.1.1).trans_eq (mul_one _).symm
  obtain ⟨hsum_s, htsum_s⟩ := summable_and_tsum_le_mul_of_inj emb hemb
    (fun u ↦ Real.rpow_nonneg (minAtomProb_nonneg p u.1.1) s)
    (fun u ↦ Real.rpow_nonneg ENNReal.toReal_nonneg α) zero_le_one hJ_sum hpt_s
  rw [mul_one, ← excessFibrePowerSum_multisetLaw_eq_tsum p f hα hpow g r hr] at htsum_s
  have hpt_1 : ∀ u : ExcessMultisetOn f g p r Set.univ,
      minAtomProb p u.1.1 ≤ (((multisetLaw p h) (emb u).1.1).toReal) ^ α * 1 := fun u ↦
    (self_le_rpow_of_le_one (minAtomProb_nonneg p u.1.1) (minAtomProb_le_one p u.1.1) hs0 hhα).trans
      (hpt_s u)
  obtain ⟨hsum_1, _⟩ := summable_and_tsum_le_mul_of_inj emb hemb
    (fun u ↦ minAtomProb_nonneg p u.1.1)
    (fun u ↦ Real.rpow_nonneg ENNReal.toReal_nonneg α) zero_le_one hJ_sum hpt_1
  have hcompl0 : (p.toOuterMeasure (Set.univ : Set G)ᶜ).toReal = 0 := by
    rw [Set.compl_univ, PMF.toOuterMeasure_apply, Set.indicator_empty, tsum_zero,
      ENNReal.toReal_zero]
  exact le_rpow_inv_of_le_tsum_and_tsum_rpow_le (deletionCostOn_nonneg f g p) hcompl0 hs0 hhα
    (fun u : ExcessMultisetOn f g p r Set.univ ↦ minAtomProb_nonneg p u.1.1) hsum_1 hsum_s
    (deletionCostOn_le_compl_add_tsum_minAtomProb hh g f p Set.univ r hr hsum_1) htsum_s

/-- Entropy-free moment removal: for `2 ≤ h`, `1 ≤ g`, `0 < α`, `(h : ℝ) * α ≤ 1`, and finite
moment `renyiMoment α (multisetLaw p h) ≠ ⊤`,
`deletionCostOn f g p ≤ (powerSumLoss g α f p / |2 - 2 ^ α|) ^ (1 / (h * α))`. -/
theorem deletionCostOn_le_rpow_powerSumLoss {G Z : Type*} {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    (f : Sym G h → Z) (p : PMF G) {α : ℝ} (hα : 0 < α) (hhα : (h : ℝ) * α ≤ 1)
    (hfin : renyiMoment α (multisetLaw p h) ≠ ⊤) :
    deletionCostOn f g p ≤
      (powerSumLoss g α f p / |(2 : ℝ) - (2 : ℝ) ^ α|) ^ (1 / ((h : ℝ) * α)) := by
  have hh1 : 1 ≤ h := by omega
  have hα_lt1 : α < 1 := by
    have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
    nlinarith
  exact (deletionCostOn_le_rpow_excessFibrePowerSum hh1 f p hα hhα hfin).trans
    (Real.rpow_le_rpow (excessFibrePowerSum_nonneg _ _ _ _)
      (excessFibrePowerSum_le_powerSumLoss_div hg hα hα_lt1.ne f p hfin)
      (one_div_nonneg.mpr (mul_pos (Nat.cast_pos.mpr hh1) hα).le))

end EntropyFreeMomentRemoval

/-! ### Weighted Collision-Removal Principle -/

section WeightedCollisionRemoval

/-! #### Part (1): Bare Moment Regime ($h\alpha \le 1$) -/

/-- Weighted collision-removal principle, Part (1) explicit bound: when `2 ≤ h`, `1 ≤ g`,
`0 < β ≤ α`, `(h : ℝ) * α ≤ 1`, `0 ≤ D`, `renyiEntropy β p ≤ ENNReal.ofReal D`, and
`listDeficit g α f p ≤ C`,
`deletionCostOn f g p ≤ K_{α,β,D,h}(C) ^ (1 / (h * α))`. -/
theorem deletionCostOn_le_rpow_excessBoundConst_of_mul_le_one {G Z : Type*} {h g : ℕ}
    (hh : 2 ≤ h) (hg : 1 ≤ g) {α β D C : ℝ} (hβ0 : 0 < β) (hβα : β ≤ α)
    (hhα : (h : ℝ) * α ≤ 1) (hD0 : 0 ≤ D) (f : Sym G h → Z) (p : PMF G)
    (hD : renyiEntropy β p ≤ ENNReal.ofReal D) (hC : listDeficit g α f p ≤ C) :
    deletionCostOn f g p ≤ (excessBoundConst α β D h C) ^ (1 / ((h : ℝ) * α)) := by
  have hh1 : 1 ≤ h := by omega
  have hα0 : 0 < α := hβ0.trans_le hβα
  have hα1 : α < 1 := by
    have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
    nlinarith
  have hwd := renyiDeficitWellDefined_of_renyiEntropy_le hβ0 (hβα.trans_lt hα1) hβα hD h
  have hfin : renyiMoment α (multisetLaw p h) ≠ ⊤ := by
    rw [renyiDeficitWellDefined_def, ite_eq_right hα1.ne] at hwd; exact hwd
  exact (deletionCostOn_le_rpow_excessFibrePowerSum hh1 f p hα0 hhα hfin).trans
    (Real.rpow_le_rpow (excessFibrePowerSum_nonneg _ _ _ _)
      (excessFibrePowerSum_le_excessBoundConst_of_lt_one hg hα0 hα1 hβ0 hβα hD0 f p hD hC)
      (one_div_nonneg.mpr (mul_pos (Nat.cast_pos.mpr hh1) hα0).le))

/-- Weighted collision-removal principle, Part (1) $O(C^{1/(h\alpha)})$ bound with constant
depending only on `α, β, D, h`. -/
theorem exists_pos_deletionCostOn_le_rpow_of_mul_le_one {h : ℕ} (hh : 2 ≤ h) {α β D : ℝ}
    (hβ0 : 0 < β) (hβα : β ≤ α) (hhα : (h : ℝ) * α ≤ 1) (hD0 : 0 ≤ D) :
    ∃ c > 0, ∀ {C : ℝ}, 0 ≤ C → C ≤ 1 →
      ∀ {G Z : Type*} {g : ℕ}, 1 ≤ g → ∀ (f : Sym G h → Z) (p : PMF G),
        renyiEntropy β p ≤ ENNReal.ofReal D → listDeficit g α f p ≤ C →
          deletionCostOn f g p ≤ c * C ^ (1 / ((h : ℝ) * α)) := by
  have hα0 : 0 < α := hβ0.trans_le hβα
  have hexp_pos : 0 < 1 / ((h : ℝ) * α) :=
    one_div_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega : 0 < h)) hα0)
  obtain ⟨κ, hκ_pos, hκ⟩ := exists_pos_excessBoundConst_le_mul hα0 β D h
  refine ⟨κ ^ (1 / ((h : ℝ) * α)), Real.rpow_pos_of_pos hκ_pos _,
    fun {C} hC0 hC1 {G Z g} hg f p hD hC ↦ ?_⟩
  exact (deletionCostOn_le_rpow_excessBoundConst_of_mul_le_one hh hg hβ0 hβα hhα hD0 f p hD
    hC).trans ((Real.rpow_le_rpow (excessBoundConst_nonneg α β D h hC0) (hκ hC0 hC1)
      hexp_pos.le).trans_eq (Real.mul_rpow hκ_pos.le hC0))

/-- Extremal $B_h[g]$-stability upper bound in the bare moment regime $h\alpha \le 1$. -/
theorem exists_pos_extremalListStability_le_rpow_of_mul_le_one {h : ℕ} (hh : 2 ≤ h) {α β D : ℝ}
    (hβ0 : 0 < β) (hβα : β ≤ α) (hhα : (h : ℝ) * α ≤ 1) (hD0 : 0 ≤ D) :
    ∃ c > 0, ∀ {C : ℝ}, 0 ≤ C → C ≤ 1 → ∀ {g : ℕ}, 1 ≤ g →
      extremalListStability g α β D h C ≤ c * C ^ (1 / ((h : ℝ) * α)) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_deletionCostOn_le_rpow_of_mul_le_one hh hβ0 hβα hhα hD0
  refine ⟨c, hc_pos, fun {C} hC0 hC1 {g} hg ↦ extremalListStability_le_of_forall
    (mul_nonneg hc_pos.le (Real.rpow_nonneg hC0 _)) fun G _ p _ hC hD ↦ ?_⟩
  exact hc hC0 hC1 hg (symSum h) p hD ((listSidonDeficit_def g α h p) ▸ hC)

/-! #### Part (2): Subcritical Rényi Budget Regime ($h\alpha > 1$, $0 < \beta < 1$) -/

/-- Weighted collision-removal principle, Part (2) explicit heavy-atom threshold bound for any
`0 < τ` (in particular every `τ ∈ Set.Ioo 0 1`). -/
theorem deletionCostOn_le_of_mul_gt_one_lt_one {G Z : Type*} {h g : ℕ} (hh : 1 ≤ h)
    (hg : 1 ≤ g) {α β D C τ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α)
    (hhα : 1 < (h : ℝ) * α) (hD0 : 0 ≤ D) (f : Sym G h → Z) (p : PMF G)
    (hD : renyiEntropy β p ≤ ENNReal.ofReal D) (hC : listDeficit g α f p ≤ C) (hτ : 0 < τ) :
    deletionCostOn f g p ≤
      Real.exp ((1 - β) * D) * τ ^ (1 - β) +
        excessBoundConst α β D h C * τ ^ (-((h : ℝ) * α - 1)) := by
  have hwd := renyiDeficitWellDefined_of_renyiEntropy_le hβ0 hβ1 hβα hD h
  have hdel := deletionCostOn_le_compl_heavyAtomSet_add_excess hh g f p (hβ0.trans_le hβα) hhα
    hwd hτ
  have htail := toOuterMeasure_compl_heavyAtomSet_le_of_lt_one hβ0 hβ1 hD0 hD hτ
  have hex := excessFibrePowerSum_le_excessBoundConst_of_renyiEntropy_le hg hβ0 hβ1 hβα hD0 f p
    hD hC
  exact hdel.trans (add_le_add htail (mul_le_mul_of_nonneg_right hex (Real.rpow_nonneg hτ.le _)))

/-- Weighted collision-removal principle, Part (2) optimized $O(C^{(1-\beta)/(h\alpha-\beta)})$
bound with constant depending only on `α, β, D, h`. -/
theorem exists_pos_deletionCostOn_le_rpow_of_mul_gt_one_lt_one {h : ℕ} (hh : 1 ≤ h)
    {α β D : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) (hhα : 1 < (h : ℝ) * α)
    (hD0 : 0 ≤ D) :
    ∃ c > 0, ∀ {C : ℝ}, 0 ≤ C → C ≤ 1 →
      ∀ {G Z : Type*} {g : ℕ}, 1 ≤ g → ∀ (f : Sym G h → Z) (p : PMF G),
        renyiEntropy β p ≤ ENNReal.ofReal D → listDeficit g α f p ≤ C →
          deletionCostOn f g p ≤ c * C ^ ((1 - β) / ((h : ℝ) * α - β)) := by
  have hα0 : 0 < α := hβ0.trans_le hβα
  have hsub : 0 < (h : ℝ) * α - β := by linarith
  let θ : ℝ := (1 - β) / ((h : ℝ) * α - β)
  have hθ : 0 < θ := div_pos (sub_pos.mpr hβ1) hsub
  obtain ⟨κ, hκ_pos, hκ⟩ := exists_pos_excessBoundConst_le_mul hα0 β D h
  refine ⟨Real.exp ((1 - β) * D) + κ, add_pos (Real.exp_pos _) hκ_pos,
    fun {C} hC0 hC1 {G Z g} hg f p hD hC ↦ ?_⟩
  rcases eq_or_lt_of_le hC0 with rfl | hC_pos
  · have hwd := renyiDeficitWellDefined_of_renyiEntropy_le hβ0 hβ1 hβα hD h
    rw [deletionCostOn_eq_zero_of_listDeficit_le_zero hg hα0 f p hwd hC,
      Real.zero_rpow hθ.ne', mul_zero]
  · let τ : ℝ := C ^ (1 / ((h : ℝ) * α - β))
    have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hC_pos _
    have hstep := deletionCostOn_le_of_mul_gt_one_lt_one hh hg hβ0 hβ1 hβα hhα hD0 f p hD hC
      hτ_pos
    have h1 : τ ^ (1 - β) = C ^ θ := by
      dsimp only [τ, θ]; rw [← Real.rpow_mul hC_pos.le, one_div_mul_eq_div]
    have h2 : C * τ ^ (-((h : ℝ) * α - 1)) = C ^ θ := by
      dsimp only [τ, θ]
      rw [← Real.rpow_mul hC_pos.le,
        ← Real.rpow_one_add' hC_pos.le (by
          have : 1 + 1 / ((h : ℝ) * α - β) * -((h : ℝ) * α - 1) =
              (1 - β) / ((h : ℝ) * α - β) := by field_simp [hsub.ne']; ring
          exact this ▸ hθ.ne')]
      congr 1; field_simp [hsub.ne']; ring
    calc deletionCostOn f g p
        ≤ Real.exp ((1 - β) * D) * τ ^ (1 - β) +
            (κ * C) * τ ^ (-((h : ℝ) * α - 1)) :=
          hstep.trans (add_le_add le_rfl
            (mul_le_mul_of_nonneg_right (hκ hC0 hC1) (Real.rpow_nonneg hτ_pos.le _)))
      _ = (Real.exp ((1 - β) * D) + κ) * C ^ θ := by
          rw [mul_assoc κ, h1, h2]; ring

/-- Extremal $B_h[g]$-stability upper bound in the subcritical Rényi regime
($h\alpha > 1$, $0 < \beta < 1$). -/
theorem exists_pos_extremalListStability_le_rpow_of_mul_gt_one_lt_one {h : ℕ} (hh : 1 ≤ h)
    {α β D : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) (hhα : 1 < (h : ℝ) * α)
    (hD0 : 0 ≤ D) :
    ∃ c > 0, ∀ {C : ℝ}, 0 ≤ C → C ≤ 1 → ∀ {g : ℕ}, 1 ≤ g →
      extremalListStability g α β D h C ≤ c * C ^ ((1 - β) / ((h : ℝ) * α - β)) := by
  obtain ⟨c, hc_pos, hc⟩ :=
    exists_pos_deletionCostOn_le_rpow_of_mul_gt_one_lt_one hh hβ0 hβ1 hβα hhα hD0
  refine ⟨c, hc_pos, fun {C} hC0 hC1 {g} hg ↦ extremalListStability_le_of_forall
    (mul_nonneg hc_pos.le (Real.rpow_nonneg hC0 _)) fun G _ p _ hC hD ↦ ?_⟩
  exact hc hC0 hC1 hg (symSum h) p hD ((listSidonDeficit_def g α h p) ▸ hC)

/-- Unified subcritical collision-removal upper bound with exponent `phaseExponent h α β` across
both `h * α ≤ 1` and `h * α > 1` when `2 ≤ h`, `0 < β < 1`, and `β ≤ α`. -/
theorem exists_pos_deletionCostOn_le_rpow_phaseExponent {h : ℕ} (hh : 2 ≤ h) {α β D : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) (hD0 : 0 ≤ D) :
    ∃ c > 0, ∀ {C : ℝ}, 0 ≤ C → C ≤ 1 →
      ∀ {G Z : Type*} {g : ℕ}, 1 ≤ g → ∀ (f : Sym G h → Z) (p : PMF G),
        renyiEntropy β p ≤ ENNReal.ofReal D → listDeficit g α f p ≤ C →
          deletionCostOn f g p ≤ c * C ^ phaseExponent h α β := by
  rw [phaseExponent_eq_ite hh hβ0 hβ1 hβα]
  split_ifs with hhα
  · exact exists_pos_deletionCostOn_le_rpow_of_mul_le_one hh hβ0 hβα hhα hD0
  · exact exists_pos_deletionCostOn_le_rpow_of_mul_gt_one_lt_one (by omega) hβ0 hβ1 hβα
      (not_le.mp hhα) hD0

/-- Unified subcritical extremal $B_h[g]$-stability upper bound with exponent
`phaseExponent h α β` when `2 ≤ h`, `0 < β < 1`, and `β ≤ α`. -/
theorem exists_pos_extremalListStability_le_rpow_phaseExponent {h : ℕ} (hh : 2 ≤ h) {α β D : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) (hD0 : 0 ≤ D) :
    ∃ c > 0, ∀ {C : ℝ}, 0 ≤ C → C ≤ 1 → ∀ {g : ℕ}, 1 ≤ g →
      extremalListStability g α β D h C ≤ c * C ^ phaseExponent h α β := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_deletionCostOn_le_rpow_phaseExponent hh hβ0 hβ1 hβα hD0
  refine ⟨c, hc_pos, fun {C} hC0 hC1 {g} hg ↦ extremalListStability_le_of_forall
    (mul_nonneg hc_pos.le (Real.rpow_nonneg hC0 _)) fun G _ p _ hC hD ↦ ?_⟩
  exact hc hC0 hC1 hg (symSum h) p hD ((listSidonDeficit_def g α h p) ▸ hC)

/-! #### Part (3): Critical Shannon Budget Regime ($h\alpha > 1$, $\beta = 1$, $\alpha \ge 1$) -/

/-- Weighted collision-removal principle, Part (3) explicit heavy-atom threshold bound for
`τ ∈ Set.Ioo 0 1` under a Shannon budget `H(X) ≤ D`. -/
theorem deletionCostOn_le_of_shannon {G Z : Type*} {h g : ℕ} (hh : 1 ≤ h) (hg : 1 ≤ g)
    {α D C τ : ℝ} (hα : 1 ≤ α) (hhα : 1 < (h : ℝ) * α) (hD0 : 0 ≤ D) (f : Sym G h → Z)
    (p : PMF G) (hD : InformationTheory.pmfShannonEntropy p ≤ ENNReal.ofReal D)
    (hC : listDeficit g α f p ≤ C) (hτ : τ ∈ Set.Ioo 0 1) :
    deletionCostOn f g p ≤
      D / Real.log (1 / τ) + excessBoundConst α 1 D h C * τ ^ (-((h : ℝ) * α - 1)) := by
  have hwd := renyiDeficitWellDefined_of_shannon_le hα hD h
  have hdel := deletionCostOn_le_compl_heavyAtomSet_add_excess hh g f p
    (zero_lt_one.trans_le hα) hhα hwd hτ.1
  have htail := toOuterMeasure_compl_heavyAtomSet_le_of_shannon hD0 hD hτ.1 hτ.2
  have hex := excessFibrePowerSum_le_excessBoundConst_of_one_le hg hα 1 D f p hwd hC
  exact hdel.trans (add_le_add htail
    (mul_le_mul_of_nonneg_right hex (Real.rpow_nonneg hτ.1.le _)))

/-- Weighted collision-removal principle, Part (3) sharp logarithmic asymptotic upper bound:
for every `ε > 0`, there exists `C₀ ∈ (0, 1)` depending only on `α, D, h, ε` such that for all
`C ∈ (0, C₀)`,
`deletionCostOn f g p ≤ ((1 + ε) * ((h * α - 1) * D)) / Real.log (1 / C)`. -/
theorem exists_Ioo_deletionCostOn_le_of_shannon {h : ℕ} (hh : 1 ≤ h) {α D ε : ℝ}
    (hα : 1 ≤ α) (hhα : 1 < (h : ℝ) * α) (hD0 : 0 ≤ D) (hε : 0 < ε) :
    ∃ C₀ ∈ Set.Ioo 0 1, ∀ {C : ℝ}, C ∈ Set.Ioo 0 C₀ →
      ∀ {G Z : Type*} {g : ℕ}, 1 ≤ g → ∀ (f : Sym G h → Z) (p : PMF G),
        InformationTheory.pmfShannonEntropy p ≤ ENNReal.ofReal D → listDeficit g α f p ≤ C →
          deletionCostOn f g p ≤ ((1 + ε) * (((h : ℝ) * α - 1) * D)) / Real.log (1 / C) := by
  rcases eq_or_lt_of_le hD0 with rfl | hD_pos
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun {C} _ {G Z g} hg f p hD _ ↦ ?_⟩
    rw [ENNReal.ofReal_zero, ← InformationTheory.pmfRenyiEntropy_one, nonpos_iff_eq_zero,
      InformationTheory.pmfRenyiEntropy_eq_zero_iff] at hD
    obtain ⟨a, rfl⟩ := hD
    have hadm : IsAdmissible f g (PMF.pure a).support := by
      rw [PMF.support_pure]; exact isAdmissible_singleton hg f a
    have hle := deletionCostOn_le_of_subset f g (PMF.pure a) Set.Subset.rfl hadm
    rw [((PMF.pure a).toOuterMeasure_apply_eq_one_iff _).mpr Set.Subset.rfl,
      ENNReal.toReal_one, sub_self] at hle
    simp [le_antisymm hle (deletionCostOn_nonneg f g (PMF.pure a))]
  · let s : ℝ := (h : ℝ) * α - 1
    have hs : 0 < s := sub_pos.mpr hhα
    let η : ℝ := (ε / 2) / (1 + ε / 2)
    have hη0 : 0 < η := by positivity
    have h1η : 0 < 1 - η := by
      have : 1 - η = 1 / (1 + ε / 2) := by dsimp only [η]; field_simp; ring
      rw [this]; positivity
    obtain ⟨κ, hκ_pos, hκ⟩ := exists_pos_excessBoundConst_le_mul (zero_lt_one.trans_le hα) 1 D h
    let m : ℝ := min (1 / 2) (((ε / 2) * (s * D)) / (κ * (2 / η)))
    have hm_pos : 0 < m := lt_min (by norm_num) (by positivity)
    have hm_lt1 : m < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let C₀ : ℝ := m ^ (2 / η)
    have hC₀_mem : C₀ ∈ Set.Ioo 0 1 :=
      ⟨Real.rpow_pos_of_pos hm_pos _, Real.rpow_lt_one hm_pos.le hm_lt1 (by positivity)⟩
    refine ⟨C₀, hC₀_mem, fun {C} hC_mem {G Z g} hg f p hD hC ↦ ?_⟩
    have hC0 : 0 < C := hC_mem.1
    have hC1 : C < 1 := hC_mem.2.trans hC₀_mem.2
    let L : ℝ := Real.log (1 / C)
    have hL_pos : 0 < L := Real.log_pos (one_lt_div hC0 |>.mpr hC1)
    let τ : ℝ := C ^ ((1 - η) / s)
    have hτ_mem : τ ∈ Set.Ioo 0 1 :=
      ⟨Real.rpow_pos_of_pos hC0 _, Real.rpow_lt_one hC0.le hC1 (div_pos h1η hs)⟩
    have hstep := deletionCostOn_le_of_shannon hh hg hα hhα hD0 f p hD hC hτ_mem
    have hlogτ : Real.log (1 / τ) = ((1 - η) / s) * L := by
      dsimp only [τ, L]
      rw [one_div, Real.log_inv, Real.log_rpow hC0, one_div, Real.log_inv]; ring
    have hterm1 : D / Real.log (1 / τ) = ((1 + ε / 2) * (s * D)) / L := by
      rw [hlogτ]
      have h1η_eq : 1 - η = 1 / (1 + ε / 2) := by dsimp only [η]; field_simp; ring
      rw [h1η_eq]; field_simp [hs.ne', hL_pos.ne']
    have hCτ : C * τ ^ (-s) = C ^ η := by
      dsimp only [τ]
      rw [← Real.rpow_mul hC0.le,
        show ((1 - η) / s) * (-s) = -(1 - η) by field_simp [hs.ne'],
        ← Real.rpow_one_add' hC0.le (by linarith : 1 + -(1 - η) ≠ 0)]
      congr 1; ring
    have hCL_le : C ^ η * L ≤ (2 / η) * C ^ (η / 2) := by
      have hexp : (η / 2) * L ≤ C ^ (-(η / 2)) := by
        have h1 : (η / 2) * L ≤ Real.exp ((η / 2) * L) :=
          (lt_add_one _).le.trans (Real.add_one_le_exp _)
        refine h1.trans_eq ?_
        rw [Real.rpow_def_of_pos hC0]; congr 1
        dsimp only [L]; rw [one_div, Real.log_inv]; ring
      have hmul := mul_le_mul_of_nonneg_left hexp
        (mul_nonneg (by positivity : 0 ≤ 2 / η) (Real.rpow_nonneg hC0.le η))
      have lhs_eq : ((2 / η) * C ^ η) * ((η / 2) * L) = C ^ η * L := by
        field_simp [hη0.ne']
      have rhs_eq : ((2 / η) * C ^ η) * C ^ (-(η / 2)) = (2 / η) * C ^ (η / 2) := by
        rw [mul_assoc, ← Real.rpow_add hC0, show η + -(η / 2) = η / 2 by ring]
      rwa [lhs_eq, rhs_eq] at hmul
    have hC_rpow_le : C ^ (η / 2) ≤ m := by
      calc C ^ (η / 2) ≤ C₀ ^ (η / 2) :=
            Real.rpow_le_rpow hC0.le hC_mem.2.le (by positivity)
        _ = m := by
            dsimp only [C₀]; rw [← Real.rpow_mul hm_pos.le,
              show (2 / η) * (η / 2) = 1 by field_simp [hη0.ne'], Real.rpow_one]
    have hterm2 : excessBoundConst α 1 D h C * τ ^ (-s) ≤ ((ε / 2) * (s * D)) / L := by
      refine (mul_le_mul_of_nonneg_right (hκ hC0.le hC1.le)
        (Real.rpow_nonneg hτ_mem.1.le _)).trans ?_
      rw [mul_assoc, hCτ, le_div_iff₀ hL_pos, mul_assoc]
      calc κ * (C ^ η * L) ≤ κ * ((2 / η) * C ^ (η / 2)) :=
            mul_le_mul_of_nonneg_left hCL_le hκ_pos.le
        _ ≤ κ * ((2 / η) * m) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hC_rpow_le (by positivity)) hκ_pos.le
        _ ≤ (ε / 2) * (s * D) := by
            have hm_le : m ≤ ((ε / 2) * (s * D)) / (κ * (2 / η)) := min_le_right _ _
            have hden_pos : 0 < κ * (2 / η) := by positivity
            calc κ * ((2 / η) * m) = (κ * (2 / η)) * m := by ring
              _ ≤ (κ * (2 / η)) * (((ε / 2) * (s * D)) / (κ * (2 / η))) :=
                  mul_le_mul_of_nonneg_left hm_le hden_pos.le
              _ = (ε / 2) * (s * D) := mul_div_cancel₀ _ hden_pos.ne'
    calc deletionCostOn f g p
        ≤ ((1 + ε / 2) * (s * D)) / L + ((ε / 2) * (s * D)) / L :=
          hstep.trans (add_le_add hterm1.le hterm2)
      _ = ((1 + ε) * (s * D)) / L := by rw [← add_div]; congr 1; ring

/-- Sharp logarithmic upper bound for `extremalListStability g α 1 D h C * Real.log (1 / C)` in
the critical Shannon regime ($h\alpha > 1$, $\alpha \ge 1$). -/
theorem exists_Ioo_extremalListStability_mul_log_le_of_shannon {h : ℕ} (hh : 1 ≤ h)
    {α D ε : ℝ} (hα : 1 ≤ α) (hhα : 1 < (h : ℝ) * α) (hD0 : 0 ≤ D) (hε : 0 < ε) :
    ∃ C₀ ∈ Set.Ioo 0 1, ∀ {C : ℝ}, C ∈ Set.Ioo 0 C₀ → ∀ {g : ℕ}, 1 ≤ g →
      extremalListStability g α 1 D h C * Real.log (1 / C) ≤
        (1 + ε) * (((h : ℝ) * α - 1) * D) := by
  obtain ⟨C₀, hC₀, hc⟩ := exists_Ioo_deletionCostOn_le_of_shannon hh hα hhα hD0 hε
  refine ⟨C₀, hC₀, fun {C} hC {g} hg ↦ ?_⟩
  have hlog_pos : 0 < Real.log (1 / C) :=
    Real.log_pos (one_lt_div hC.1 |>.mpr (hC.2.trans hC₀.2))
  have hub : extremalListStability g α 1 D h C ≤
      ((1 + ε) * (((h : ℝ) * α - 1) * D)) / Real.log (1 / C) := by
    refine extremalListStability_le_of_forall
      (div_nonneg (mul_nonneg (by positivity) (mul_nonneg (sub_pos.mpr hhα).le hD0))
        hlog_pos.le) fun G _ p _ hCs hDs ↦ ?_
    rw [renyiEntropy_one] at hDs
    exact hc hC hg (symSum h) p hDs ((listSidonDeficit_def g α h p) ▸ hCs)
  exact (le_div_iff₀ hlog_pos).mp hub

/-! #### Part (4): Supercritical Rényi Budget Regime ($\alpha \ge 1$, $\beta > 1$) -/

/-- Weighted collision-removal principle, Part (4) intermediate retained-mass bound for any
`0 < τ`: there exists an `(f, g)`-admissible subset `B ⊆ p.support` retaining mass at least
`(e^{-(\beta - 1)D} - \tau^{\beta - 1} -
  K_{\alpha,\beta,D,h}(C)\tau^{-(h\alpha - \beta)_+})^{1/\beta}`
whenever the base is nonnegative. -/
theorem exists_isAdmissible_ge_rpow_of_one_lt_beta {G Z : Type*} {h g : ℕ} (hh : 1 ≤ h)
    (hg : 1 ≤ g) {α β D C τ : ℝ} (hα : 1 ≤ α) (hβ : 1 < β) (hD0 : 0 ≤ D)
    (f : Sym G h → Z) (p : PMF G) (hwd : RenyiDeficitWellDefined α h p)
    (hD : renyiEntropy β p ≤ ENNReal.ofReal D) (hC : listDeficit g α f p ≤ C) (hτ : 0 < τ) :
    ∃ B ⊆ p.support, IsAdmissible f g B ∧
      (0 ≤ Real.exp (-((β - 1) * D)) - τ ^ (β - 1) -
          excessBoundConst α β D h C * τ ^ (-max ((h : ℝ) * α - β) 0) →
        (Real.exp (-((β - 1) * D)) - τ ^ (β - 1) -
          excessBoundConst α β D h C * τ ^ (-max ((h : ℝ) * α - β) 0)) ^ (1 / β) ≤
            (p.toOuterMeasure B).toReal) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  obtain ⟨r, hr, hsum, htsum⟩ := exists_rank_summable_heavyAtomSet_rpow hh g f p
    (γ := β) (zero_lt_one.trans_le hα) hwd hτ
  obtain ⟨B, hB_sub, hB_adm, hB_rpow⟩ :=
    exists_isAdmissible_subset_deletion_rpow hh g hβ.le f p (heavyAtomSet p τ) r hr hsum
  refine ⟨B, hB_sub.trans Set.inter_subset_right, hB_adm, fun hbase ↦ ?_⟩
  have hP := exp_neg_le_realPowerSum_of_one_lt hβ hD0 hD
  have htail := tsum_compl_heavyAtomSet_rpow_le p hβ hτ
  have hex := excessFibrePowerSum_le_excessBoundConst_of_one_le hg hα β D f p hwd hC
  have htsum' := htsum.trans (mul_le_mul_of_nonneg_right hex (Real.rpow_nonneg hτ.le _))
  have hle_β : Real.exp (-((β - 1) * D)) - τ ^ (β - 1) -
      excessBoundConst α β D h C * τ ^ (-max ((h : ℝ) * α - β) 0) ≤
        ((p.toOuterMeasure B).toReal) ^ β := by linarith
  calc (Real.exp (-((β - 1) * D)) - τ ^ (β - 1) -
        excessBoundConst α β D h C * τ ^ (-max ((h : ℝ) * α - β) 0)) ^ (1 / β)
      ≤ (((p.toOuterMeasure B).toReal) ^ β) ^ β⁻¹ := by
        rw [one_div]; exact Real.rpow_le_rpow hbase hle_β (inv_nonneg.mpr hβ0.le)
    _ = (p.toOuterMeasure B).toReal := Real.rpow_rpow_inv ENNReal.toReal_nonneg hβ0.ne'

/-- Weighted collision-removal principle, Part (4): for `2 ≤ h`, `1 ≤ α`, `1 < β`, and `0 ≤ D`
(without assuming `α ≥ β`), there exists `c > 0` depending only on `α, β, D, h` such that for all
`0 ≤ C ≤ 1`,
`deletionCostOn f g p ≤ 1 - e^{-(\beta - 1)D / \beta} + c * C ^ min 1 ((\beta - 1) / (h * α - 1))`.
-/
theorem exists_pos_deletionCostOn_le_of_one_lt_beta {h : ℕ} (hh : 2 ≤ h) {α β D : ℝ}
    (hα : 1 ≤ α) (hβ : 1 < β) (hD0 : 0 ≤ D) :
    ∃ c > 0, ∀ {C : ℝ}, 0 ≤ C → C ≤ 1 →
      ∀ {G Z : Type*} {g : ℕ}, 1 ≤ g → ∀ (f : Sym G h → Z) (p : PMF G),
        RenyiDeficitWellDefined α h p → renyiEntropy β p ≤ ENNReal.ofReal D →
          listDeficit g α f p ≤ C →
            deletionCostOn f g p ≤
              1 - Real.exp (-((β - 1) * D / β)) +
                c * C ^ min 1 ((β - 1) / ((h : ℝ) * α - 1)) := by
  have hh1 : 1 ≤ h := by omega
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hs : 0 < (h : ℝ) * α - 1 := by
    have hh2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
    nlinarith
  let θ₄ : ℝ := min 1 ((β - 1) / ((h : ℝ) * α - 1))
  have hθ₄_pos : 0 < θ₄ := lt_min zero_lt_one (div_pos (sub_pos.mpr hβ) hs)
  let R : ℝ := Real.exp (-((β - 1) * D))
  have hR_pos : 0 < R := Real.exp_pos _
  have hR_le1 : R ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hR_rpow : R ^ (1 / β) = Real.exp (-((β - 1) * D / β)) := by
    dsimp only [R]; rw [← Real.exp_mul]; congr 1; ring
  have hR_rpow_le1 : R ^ (1 / β) ≤ 1 :=
    Real.rpow_le_one hR_pos.le hR_le1 (one_div_nonneg.mpr hβ0.le)
  obtain ⟨κ, hκ_pos, hκ⟩ := exists_pos_excessBoundConst_le_mul hα0 β D h
  let c : ℝ := (1 + κ) / R
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun {C} hC0 hC1 {G Z g} hg f p hwd hD hC ↦ ?_⟩
  rcases eq_or_lt_of_le hC0 with rfl | hC_pos
  · rw [deletionCostOn_eq_zero_of_listDeficit_le_zero hg hα0 f p hwd hC,
      Real.zero_rpow hθ₄_pos.ne', mul_zero, add_zero, ← hR_rpow]
    linarith
  · have hex_τ : ∃ τ > 0,
        τ ^ (β - 1) + excessBoundConst α β D h C * τ ^ (-max ((h : ℝ) * α - β) 0) ≤
          (1 + κ) * C ^ θ₄ := by
      rcases le_or_gt β ((h : ℝ) * α) with hβ_le | hβ_gt
      · have hθ_eq : θ₄ = (β - 1) / ((h : ℝ) * α - 1) :=
          min_eq_right ((div_le_one hs).mpr (by linarith))
        let τ : ℝ := C ^ (1 / ((h : ℝ) * α - 1))
        have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hC_pos _
        refine ⟨τ, hτ_pos, ?_⟩
        rw [max_eq_left (sub_nonneg.mpr hβ_le), hθ_eq]
        have h1 : τ ^ (β - 1) = C ^ ((β - 1) / ((h : ℝ) * α - 1)) := by
          dsimp only [τ]; rw [← Real.rpow_mul hC_pos.le, one_div_mul_eq_div]
        have h2 : C * τ ^ (-((h : ℝ) * α - β)) = C ^ ((β - 1) / ((h : ℝ) * α - 1)) := by
          dsimp only [τ]
          have hexp_eq : 1 + 1 / ((h : ℝ) * α - 1) * -((h : ℝ) * α - β) =
              (β - 1) / ((h : ℝ) * α - 1) := by field_simp [hs.ne']; ring
          rw [← Real.rpow_mul hC_pos.le,
            ← Real.rpow_one_add' hC_pos.le (hexp_eq ▸ (div_pos (sub_pos.mpr hβ) hs).ne'), hexp_eq]
        calc τ ^ (β - 1) + excessBoundConst α β D h C * τ ^ (-((h : ℝ) * α - β))
            ≤ τ ^ (β - 1) + (κ * C) * τ ^ (-((h : ℝ) * α - β)) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right (hκ hC0 hC1)
                (Real.rpow_nonneg hτ_pos.le _))
          _ = (1 + κ) * C ^ ((β - 1) / ((h : ℝ) * α - 1)) := by
              rw [mul_assoc κ, h1, h2]; ring
      · have hθ_eq : θ₄ = 1 :=
          min_eq_left ((one_le_div hs).mpr (by linarith))
        let τ : ℝ := C ^ (1 / (β - 1))
        have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hC_pos _
        refine ⟨τ, hτ_pos, ?_⟩
        rw [max_eq_right (sub_neg.mpr hβ_gt).le, neg_zero, Real.rpow_zero, mul_one, hθ_eq,
          Real.rpow_one]
        have h1 : τ ^ (β - 1) = C := by
          dsimp only [τ]; rw [← Real.rpow_mul hC_pos.le,
            one_div_mul_cancel (sub_pos.mpr hβ).ne', Real.rpow_one]
        linarith [hκ hC0 hC1]
    obtain ⟨τ, hτ_pos, hτ_err⟩ := hex_τ
    let E : ℝ := (1 + κ) * C ^ θ₄
    have hE_nn : 0 ≤ E := by positivity
    have hcE : c * C ^ θ₄ = E / R := by dsimp only [c, E]; ring
    rw [← hR_rpow, hcE]
    rcases le_or_gt R E with hRE | hER
    · have h1 : 1 ≤ E / R := (one_le_div hR_pos).mpr hRE
      linarith [deletionCostOn_le_one f g p]
    · obtain ⟨B, hB_sub, hB_adm, hB_ge⟩ :=
        exists_isAdmissible_ge_rpow_of_one_lt_beta hh1 hg hα hβ hD0 f p hwd hD hC hτ_pos
      have hbase_ge : R - E ≤ R - τ ^ (β - 1) -
          excessBoundConst α β D h C * τ ^ (-max ((h : ℝ) * α - β) 0) := by linarith
      have hRE_pos : 0 < R - E := sub_pos.mpr hER
      have hB_mass : (R - E) ^ (1 / β) ≤ (p.toOuterMeasure B).toReal :=
        (Real.rpow_le_rpow hRE_pos.le hbase_ge (one_div_nonneg.mpr hβ0.le)).trans
          (hB_ge (hRE_pos.le.trans hbase_ge))
      have hconc : R ^ (1 / β) - E / R ≤ (R - E) ^ (1 / β) := by
        have h1_nn : 0 ≤ 1 - E / R := sub_nonneg.mpr ((div_le_one hR_pos).mpr hER.le)
        have h1_le1 : 1 - E / R ≤ 1 := sub_le_self 1 (div_nonneg hE_nn hR_pos.le)
        have hself := self_le_rpow_of_le_one h1_nn h1_le1 (one_div_pos.mpr hβ0)
          ((div_le_one hβ0).mpr hβ.le)
        have hfact : R - E = R * (1 - E / R) := by field_simp [hR_pos.ne']
        rw [hfact, Real.mul_rpow hR_pos.le h1_nn]
        have hmul := mul_le_mul_of_nonneg_left hself (Real.rpow_nonneg hR_pos.le (1 / β))
        have hsub_le : R ^ (1 / β) * (E / R) ≤ E / R :=
          (mul_le_mul_of_nonneg_right hR_rpow_le1 (div_nonneg hE_nn hR_pos.le)).trans_eq
            (one_mul _)
        linarith
      linarith [deletionCostOn_le_of_subset f g p hB_sub hB_adm]

/-- Extremal $B_h[g]$-stability upper bound in the supercritical Rényi regime
($\alpha \ge 1$, $\beta > 1$, without assuming $\alpha \ge \beta$). -/
theorem exists_pos_extremalListStability_le_of_one_lt_beta {h : ℕ} (hh : 2 ≤ h) {α β D : ℝ}
    (hα : 1 ≤ α) (hβ : 1 < β) (hD0 : 0 ≤ D) :
    ∃ c > 0, ∀ {C : ℝ}, 0 ≤ C → C ≤ 1 → ∀ {g : ℕ}, 1 ≤ g →
      extremalListStability g α β D h C ≤
        1 - Real.exp (-((β - 1) * D / β)) +
          c * C ^ min 1 ((β - 1) / ((h : ℝ) * α - 1)) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_deletionCostOn_le_of_one_lt_beta hh hα hβ hD0
  refine ⟨c, hc_pos, fun {C} hC0 hC1 {g} hg ↦ ?_⟩
  have h1_nn : 0 ≤ 1 - Real.exp (-((β - 1) * D / β)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (div_nonneg (mul_nonneg (sub_pos.mpr hβ).le hD0) (zero_lt_one.trans hβ).le)))
  refine extremalListStability_le_of_forall
    (add_nonneg h1_nn (mul_nonneg hc_pos.le (Real.rpow_nonneg hC0 _)))
    fun G _ p hwd hC hD ↦ ?_
  exact hc hC0 hC1 hg (symSum h) p hwd hD ((listSidonDeficit_def g α h p) ▸ hC)

end WeightedCollisionRemoval

/-! ### Answer to the Question of Li, Gavalakis, and Kontoyiannis -/

section LiGavalakisKontoyiannis

/-- Explicit Shannon Sidon deletion modulus
$\widehat{f}(C, D) = \min\bigl\{1, \inf_{0 < \tau < 1}\bigl(\frac{D}{\log(1/\tau)} +
\frac{C}{\tau \log 2}\bigr)\bigr\}$. -/
noncomputable def lgkModulus (C D : ℝ) : ℝ :=
  min 1 (sInf ((fun τ : ℝ ↦ D / Real.log (1 / τ) + C / (τ * Real.log 2)) '' Set.Ioo 0 1))

/-- Definitional unfolding of `lgkModulus`. -/
theorem lgkModulus_def (C D : ℝ) :
    lgkModulus C D =
      min 1 (sInf ((fun τ : ℝ ↦ D / Real.log (1 / τ) + C / (τ * Real.log 2)) '' Set.Ioo 0 1)) := by
  rfl

/-- Range bound `lgkModulus C D ∈ Set.Icc 0 1` for `0 ≤ C` and `0 ≤ D`. -/
theorem lgkModulus_mem_Icc {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) :
    lgkModulus C D ∈ Set.Icc 0 1 := by
  rw [lgkModulus_def]
  refine ⟨le_min zero_le_one (Real.sInf_nonneg ?_), min_le_left 1 _⟩
  rintro _ ⟨τ, hτ, rfl⟩
  have hlog : 0 < Real.log (1 / τ) := Real.log_pos (one_lt_div hτ.1 |>.mpr hτ.2)
  have hden : 0 < τ * Real.log 2 := mul_pos hτ.1 (Real.log_pos one_lt_two)
  positivity

/-- Vanishing of `lgkModulus C D` as `C → 0` through `Set.Ici 0` for every `0 ≤ D`. -/
theorem tendsto_lgkModulus_nhdsWithin_Ici {D : ℝ} (hD : 0 ≤ D) :
    Filter.Tendsto (fun C ↦ lgkModulus C D) (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let τ₀ : ℝ := Real.exp (-(2 * D / ε + 1))
  have hτ₀_mem : τ₀ ∈ Set.Ioo 0 1 :=
    ⟨Real.exp_pos _,
      Real.exp_lt_one_iff.mpr (by linarith [div_nonneg (mul_nonneg zero_le_two hD) hε.le])⟩
  have hlog_τ₀ : Real.log (1 / τ₀) = 2 * D / ε + 1 := by
    dsimp only [τ₀]; rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hlog_pos : 0 < Real.log (1 / τ₀) := by rw [hlog_τ₀]; positivity
  have hD_term : D / Real.log (1 / τ₀) < ε / 2 := by
    rw [hlog_τ₀, div_lt_iff₀ (by positivity : 0 < 2 * D / ε + 1)]
    have hmul : (ε / 2) * (2 * D / ε + 1) = D + ε / 2 := by field_simp [hε.ne']
    linarith
  have hden_pos : 0 < τ₀ * Real.log 2 := mul_pos hτ₀_mem.1 (Real.log_pos one_lt_two)
  refine ⟨(ε / 2) * (τ₀ * Real.log 2), by positivity, fun {C} (hC0 : 0 ≤ C) hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hC0] at hdist
  have hmod_nn : 0 ≤ lgkModulus C D := (lgkModulus_mem_Icc hC0 hD).1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hmod_nn]
  let γ : ℝ → ℝ := fun τ ↦ D / Real.log (1 / τ) + C / (τ * Real.log 2)
  have hbdd : BddBelow (γ '' Set.Ioo 0 1) := ⟨0, by
    rintro _ ⟨τ, hτ, rfl⟩
    have hl : 0 < Real.log (1 / τ) := Real.log_pos (one_lt_div hτ.1 |>.mpr hτ.2)
    have hd : 0 < τ * Real.log 2 := mul_pos hτ.1 (Real.log_pos one_lt_two)
    exact add_nonneg (div_nonneg hD hl.le) (div_nonneg hC0 hd.le)⟩
  have hC_term : C / (τ₀ * Real.log 2) < ε / 2 := (div_lt_iff₀ hden_pos).mpr hdist
  calc lgkModulus C D ≤ sInf (γ '' Set.Ioo 0 1) := min_le_right 1 _
    _ ≤ γ τ₀ := csInf_le hbdd ⟨τ₀, hτ₀_mem, rfl⟩
    _ < ε / 2 + ε / 2 := add_lt_add hD_term hC_term
    _ = ε := add_halves ε

/-- Vanishing of `lgkModulus C D` as `C → 0⁺` through `Set.Ioi 0` for every `0 ≤ D`. -/
theorem tendsto_lgkModulus_nhdsWithin_Ioi {D : ℝ} (hD : 0 ≤ D) :
    Filter.Tendsto (fun C ↦ lgkModulus C D) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  (tendsto_lgkModulus_nhdsWithin_Ici hD).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

private lemma exists_isAddSidon_at_threshold {G : Type*} [AddCommMonoid G] (p : PMF G)
    {C D τ : ℝ} (hD0 : 0 ≤ D) (hD : InformationTheory.pmfShannonEntropy p ≤ ENNReal.ofReal D)
    (hC : listSidonDeficit 1 1 2 p ≤ C) (hτ : τ ∈ Set.Ioo 0 1) :
    ∃ B ⊆ p.support, Set.IsAddSidon B ∧
      1 - (D / Real.log (1 / τ) + C / (τ * Real.log 2)) ≤ (p.toOuterMeasure B).toReal := by
  have hwd : RenyiDeficitWellDefined 1 2 p := renyiDeficitWellDefined_of_shannon_le le_rfl hD 2
  obtain ⟨r, hr, hsum, htsum⟩ := exists_rank_summable_heavyAtomSet_rpow
    (by decide : 1 ≤ 2) 1 (symSum 2) p (α := 1) (γ := 1) zero_lt_one hwd hτ.1
  simp only [Real.rpow_one, Nat.cast_ofNat, mul_one,
    show max ((2 : ℝ) - 1) 0 = 1 by norm_num, Real.rpow_neg_one] at hsum htsum
  obtain ⟨B, hB_sub, hB_adm, _, hB_diff⟩ := exists_isAdmissible_subset_deletion
    (by decide : 1 ≤ 2) 1 (symSum 2) p (heavyAtomSet p τ) r hr
  have hB_sidon : Set.IsAddSidon B :=
    Set.isAddSidonOfOrder_two_one_iff_isAddSidon.mp (isAdmissible_symSum_iff.mp hB_adm)
  refine ⟨B, hB_sub.trans Set.inter_subset_right, hB_sidon, ?_⟩
  have hsum1 : (p.toOuterMeasure (heavyAtomSet p τ)).toReal +
      (p.toOuterMeasure (heavyAtomSet p τ)ᶜ).toReal = 1 := by
    have heq : p.toOuterMeasure (heavyAtomSet p τ) +
        p.toOuterMeasure (heavyAtomSet p τ)ᶜ = 1 := by
      classical
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
        ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
      exact (tsum_congr fun x ↦ by by_cases hx : x ∈ heavyAtomSet p τ <;> simp [hx]).trans
        p.tsum_coe
    rw [← ENNReal.toReal_add
      ((toOuterMeasure_le_one p _).trans_lt ENNReal.one_lt_top).ne
      ((toOuterMeasure_le_one p _).trans_lt ENNReal.one_lt_top).ne, heq, ENNReal.toReal_one]
  have htail := toOuterMeasure_compl_heavyAtomSet_le_of_shannon hD0 hD hτ.1 hτ.2
  have hex : excessFibrePowerSum (fun u ↦ ((multisetLaw p 2) u).toReal) (symSum 2) 1 1 ≤
      C / Real.log 2 :=
    excessFibrePowerSum_one_le_div_log_two (by decide : 1 ≤ 1) (symSum 2) p
      (hD.trans_lt ENNReal.ofReal_lt_top).ne ((listSidonDeficit_def 1 1 2 p) ▸ hC)
  have htsum' : (∑' u : ExcessMultisetOn (symSum 2) 1 p r (heavyAtomSet p τ),
      minAtomProb p u.1.1) ≤ C / (τ * Real.log 2) :=
    (htsum.trans (mul_le_mul_of_nonneg_right hex (inv_nonneg.mpr hτ.1.le))).trans_eq
      (by field_simp [hτ.1.ne', (Real.log_pos one_lt_two).ne'])
  linarith [hB_diff hsum]

/-- Unconditional Sidon deletion guarantee under a Shannon entropy budget (answering the question
of Li, Gavalakis, and Kontoyiannis): every distribution `p : PMF G` on a commutative additive
monoid `G` with `H(p) ≤ D` and `Δ_{1,2}(p) ≤ C` admits a Sidon subset `B ⊆ p.support` with
`1 - lgkModulus C D ≤ p(B)`. -/
theorem exists_isAddSidon_ge_one_sub_lgkModulus {G : Type*} [AddCommMonoid G] (p : PMF G)
    {C D : ℝ} (hC0 : 0 ≤ C) (hD0 : 0 ≤ D)
    (hD : InformationTheory.pmfShannonEntropy p ≤ ENNReal.ofReal D)
    (hC : listSidonDeficit 1 1 2 p ≤ C) :
    ∃ B ⊆ p.support, Set.IsAddSidon B ∧ 1 - lgkModulus C D ≤ (p.toOuterMeasure B).toReal := by
  let γ : ℝ → ℝ := fun τ ↦ D / Real.log (1 / τ) + C / (τ * Real.log 2)
  by_cases htriv : 1 ≤ sInf (γ '' Set.Ioo 0 1)
  · refine ⟨∅, Set.empty_subset _, Set.isAddSidon_empty, ?_⟩
    rw [lgkModulus_def, min_eq_left htriv, sub_self]
    exact ENNReal.toReal_nonneg
  push Not at htriv
  rcases eq_or_lt_of_le hC0 with rfl | hC_pos
  · have hwd : RenyiDeficitWellDefined 1 2 p := renyiDeficitWellDefined_of_shannon_le le_rfl hD 2
    have hnn : 0 ≤ listSidonDeficit 1 1 2 p :=
      (listSidonDeficit_def 1 1 2 p) ▸ listDeficit_nonneg (by decide) zero_lt_one (symSum 2) p hwd
    have hsidon : Set.IsAddSidon p.support :=
      Set.isAddSidonOfOrder_two_one_iff_isAddSidon.mp
        ((listSidonDeficit_eq_zero_iff (by decide) zero_lt_one p hwd).mp (le_antisymm hC hnn))
    refine ⟨p.support, Set.Subset.rfl, hsidon, ?_⟩
    rw [(p.toOuterMeasure_apply_eq_one_iff p.support).mpr Set.Subset.rfl, ENNReal.toReal_one]
    linarith [(lgkModulus_mem_Icc le_rfl hD0).1]
  rcases eq_or_lt_of_le hD0 with rfl | hD_pos
  · rw [ENNReal.ofReal_zero, ← InformationTheory.pmfRenyiEntropy_one, nonpos_iff_eq_zero,
      InformationTheory.pmfRenyiEntropy_eq_zero_iff] at hD
    obtain ⟨a, rfl⟩ := hD
    refine ⟨(PMF.pure a).support, Set.Subset.rfl,
      (PMF.support_pure a) ▸ Set.isAddSidon_singleton a, ?_⟩
    rw [((PMF.pure a).toOuterMeasure_apply_eq_one_iff _).mpr Set.Subset.rfl, ENNReal.toReal_one]
    linarith [(lgkModulus_mem_Icc hC0 le_rfl).1]
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    let a : ℝ := min (1 / 4) (C / (2 * Real.log 2))
    let b : ℝ := max (3 / 4) (Real.exp (-D / 2))
    have ha_pos : 0 < a := lt_min (by norm_num) (by positivity)
    have ha_le : a ≤ 1 / 4 := min_le_left _ _
    have hb_ge : 3 / 4 ≤ b := le_max_left _ _
    have hb_lt1 : b < 1 := max_lt (by norm_num) (Real.exp_lt_one_iff.mpr (by linarith))
    have hab : a ≤ b := by linarith
    have hsub_Ioo : Set.Icc a b ⊆ Set.Ioo 0 1 :=
      fun τ hτ ↦ ⟨ha_pos.trans_le hτ.1, hτ.2.trans_lt hb_lt1⟩
    have hout_gt1 : ∀ τ ∈ Set.Ioo 0 1, τ ∉ Set.Icc a b → 1 < γ τ := fun τ hτ hnot ↦ by
      have hlog_pos : 0 < Real.log (1 / τ) := Real.log_pos (one_lt_div hτ.1 |>.mpr hτ.2)
      have hden_pos : 0 < τ * Real.log 2 := mul_pos hτ.1 hlog2_pos
      rcases lt_or_ge τ a with hlt_a | hge_a
      · have hlt_C : τ < C / (2 * Real.log 2) := hlt_a.trans_le (min_le_right _ _)
        have hmul : 2 * (τ * Real.log 2) < C := by
          have := (lt_div_iff₀ (mul_pos zero_lt_two hlog2_pos)).mp hlt_C; linarith
        have h2 : 2 < C / (τ * Real.log 2) := (lt_div_iff₀ hden_pos).mpr hmul
        have h1_nn : 0 ≤ D / Real.log (1 / τ) := by positivity
        dsimp only [γ]; linarith
      · have hgt_b : b < τ := lt_of_not_ge fun hle_b ↦ hnot ⟨hge_a, hle_b⟩
        have hexp_lt : Real.exp (-D / 2) < τ := (le_max_right _ _).trans_lt hgt_b
        have hinv_lt : 1 / τ < Real.exp (D / 2) :=
          (one_div_lt_one_div_of_lt (Real.exp_pos (-D / 2)) hexp_lt).trans_eq
            (by rw [one_div, ← Real.exp_neg, show -(-D / 2) = D / 2 by ring])
        have hlog_lt : Real.log (1 / τ) < D / 2 :=
          (Real.log_lt_log (one_div_pos.mpr hτ.1) hinv_lt).trans_eq (Real.log_exp (D / 2))
        have h2 : 2 < D / Real.log (1 / τ) := by
          rw [lt_div_iff₀ hlog_pos]; linarith
        have h2_nn : 0 ≤ C / (τ * Real.log 2) := by positivity
        dsimp only [γ]; linarith
    have hcont : ContinuousOn γ (Set.Icc a b) := by
      have hc1 : ContinuousOn (fun τ : ℝ ↦ D / Real.log (1 / τ)) (Set.Icc a b) :=
        continuousOn_const.div
          (Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id
            fun τ hτ ↦ (hsub_Ioo hτ).1.ne')
            fun τ hτ ↦ (one_div_pos.mpr (hsub_Ioo hτ).1).ne')
          fun τ hτ ↦ (Real.log_pos (one_lt_div (hsub_Ioo hτ).1 |>.mpr (hsub_Ioo hτ).2)).ne'
      have hc2 : ContinuousOn (fun τ : ℝ ↦ C / (τ * Real.log 2)) (Set.Icc a b) :=
        continuousOn_const.div (continuousOn_id.mul continuousOn_const)
          fun τ hτ ↦ (mul_pos (hsub_Ioo hτ).1 hlog2_pos).ne'
      exact hc1.add hc2
    obtain ⟨τStar, hτStar_Icc, hmin⟩ :=
      isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hab⟩ hcont
    have hτStar_Ioo : τStar ∈ Set.Ioo 0 1 := hsub_Ioo hτStar_Icc
    have hne_img : (γ '' Set.Ioo 0 1).Nonempty :=
      Set.Nonempty.image γ ⟨1 / 2, by norm_num, by norm_num⟩
    obtain ⟨y₁, ⟨τ₁, hτ₁_Ioo, rfl⟩, hγ₁_lt1⟩ := exists_lt_of_csInf_lt hne_img htriv
    have hτ₁_Icc : τ₁ ∈ Set.Icc a b := by
      by_contra hnot; linarith [hout_gt1 τ₁ hτ₁_Ioo hnot]
    have hγStar_lt1 : γ τStar < 1 := (hmin hτ₁_Icc).trans_lt hγ₁_lt1
    have hγStar_le_sInf : γ τStar ≤ sInf (γ '' Set.Ioo 0 1) := by
      refine le_csInf hne_img ?_
      rintro _ ⟨τ, hτ_Ioo, rfl⟩
      by_cases hτ_Icc : τ ∈ Set.Icc a b
      · exact hmin hτ_Icc
      · exact hγStar_lt1.le.trans (hout_gt1 τ hτ_Ioo hτ_Icc).le
    have hγStar_le_mod : γ τStar ≤ lgkModulus C D := by
      rw [lgkModulus_def]; exact le_min hγStar_lt1.le hγStar_le_sInf
    obtain ⟨B, hB_sub, hB_sidon, hB_ge⟩ :=
      exists_isAddSidon_at_threshold p hD0 hD hC hτStar_Ioo
    exact ⟨B, hB_sub, hB_sidon, (sub_le_sub_left hγStar_le_mod 1).trans hB_ge⟩

end LiGavalakisKontoyiannis

end Papers.arxiv_2609_23922
end
