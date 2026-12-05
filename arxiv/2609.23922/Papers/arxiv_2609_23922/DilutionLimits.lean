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

public import Papers.arxiv_2609_23922.DilutionConstruction

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sym
import Mathlib.Data.ZMod.Basic

/-!
# Rényi Stability of $B_h$ Sets: Dilution Moment Estimates and Off-Diagonal Instability

This module formalizes the Rényi moment and deficit asymptotics of the dusted-core construction,
the base-$B$ integer realization, the general off-diagonal dilution limit ($0 < \alpha < 1$,
$\beta > \alpha$), the positive instability floor over $\mathbb{Z}$, and the exact equality
$\Phi_{\alpha,\beta,D,h}(C) = 1 - m_\beta(D)$ from Jae Oh Woo's paper *"Rényi stability of $B_h$
sets: a two-order phase diagram and sharp deletion principles"* (`arXiv:2609.23922`), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_23922.dustInflation`:
  the dust inflation scale $\Psi = N^{1 - \alpha} q^\alpha$.
* `Papers.arxiv_2609_23922.realRenyiMoment_of_isDustedCoreEmbedding_ge`,
  `Papers.arxiv_2609_23922.realRenyiMoment_sub_sumLaw_of_isDustedCoreEmbedding_le`,
  `Papers.arxiv_2609_23922.listSidonDeficit_of_isDustedCoreEmbedding_le`,
  `Papers.arxiv_2609_23922.realRenyiMoment_dustedCorePMF_ge`,
  `Papers.arxiv_2609_23922.realRenyiMoment_dustedCorePMF_sub_sumLaw_le`,
  `Papers.arxiv_2609_23922.listSidonDeficit_dustedCorePMF_le`:
  moment lower bound, fibre-defect upper bound, and $O(\Psi^{-2})$ deficit bound for dusted cores.
* `Papers.arxiv_2609_23922.intDustedCoreEmbed`,
  `Papers.arxiv_2609_23922.isDustedCoreEmbedding_intDustedCoreEmbed`:
  no-carry base-$B$ integer realization of a dusted-core template inside $\mathbb{Z}$.
* `Papers.arxiv_2609_23922.exists_dilution_seq`,
  `Papers.arxiv_2609_23922.one_sub_maxSidonMass_le_extremalListStability`,
  `Papers.arxiv_2609_23922.one_sub_maxSidonMass_le_extremalListStabilityZ`:
  off-diagonal dilution limit and stability lower bounds over abelian groups and $\mathbb{Z}$.
* `Papers.arxiv_2609_23922.exists_pos_le_extremalListStabilityZ_of_lt_one`,
  `Papers.arxiv_2609_23922.exists_pos_le_extremalListStability_of_lt_one`,
  `Papers.arxiv_2609_23922.extremalListStability_eq_one_sub_leastMaxAtom`,
  `Papers.arxiv_2609_23922.isAddSidonOfOrder_pair_int`:
  positive instability floor over $\mathbb{Z}$, exact floor $1 - m_\beta(D)$ for $g = 1$, and
  two-element $B_h$ property over $\mathbb{Z}$.

## Source correspondence

* `\label{sec:dilution}` (`\label{lem:dust}` part (4)) of `arXiv:2609.23922`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2609_23922

/-! ### Dust Inflation and Rényi Moment and Deficit Bounds -/

section DustMomentAndDeficit

/-- The dust inflation parameter $\Psi = N^{1 - \alpha} q^\alpha$ governing the Rényi moment
growth of a dusted-core distribution. -/
def dustInflation (α : ℝ) (N : ℕ) (q : ℝ) : ℝ := (N : ℝ) ^ (1 - α) * q ^ α

/-- Definitional unfolding of `dustInflation`. -/
theorem dustInflation_def (α : ℝ) (N : ℕ) (q : ℝ) :
    dustInflation α N q = (N : ℝ) ^ (1 - α) * q ^ α := by rfl

theorem dustInflation_nonneg (α : ℝ) (N : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ dustInflation α N q := by
  rw [dustInflation_def]
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (Real.rpow_nonneg hq α)

theorem dustInflation_pos (α : ℝ) {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq : 0 < q) :
    0 < dustInflation α N q := by
  rw [dustInflation_def]
  exact mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _) (Real.rpow_pos_of_pos hq α)

private lemma nat_pow_mul_div_pow_rpow {α : ℝ} {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq : 0 ≤ q) (k : ℕ) :
    (N : ℝ) ^ k * ((q / N) ^ k) ^ α = dustInflation α N q ^ k := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hqN : 0 ≤ q / (N : ℝ) := div_nonneg hq hNpos.le
  rw [← Real.rpow_natCast (q / N) k, ← Real.rpow_mul hqN, mul_comm (k : ℝ) α,
    Real.rpow_mul hqN, Real.rpow_natCast, ← mul_pow]; congr 1
  rw [dustInflation_def, Real.div_rpow hq hNpos.le, Real.rpow_sub hNpos, Real.rpow_one]; ring

private lemma sub_pow_le_descFactorial {N h : ℕ} (j : ℕ) (hjh : j ≤ h) :
    (N - h) ^ j ≤ N.descFactorial j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Nat.descFactorial_succ]; exact Nat.mul_le_mul (by omega) (ih (by omega))

private lemma pow_le_two_pow_mul_factorial_mul_choose {N h : ℕ} (hNh : 2 * h ≤ N) :
    N ^ h ≤ 2 ^ h * h.factorial * Nat.choose N h :=
  (Nat.pow_le_pow_left (by omega : N ≤ 2 * (N - h)) h).trans
    ((Nat.mul_pow 2 (N - h) h).trans_le ((Nat.mul_le_mul_left _
      (sub_pow_le_descFactorial h le_rfl)).trans_eq
      (by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc])))

private lemma renyiMoment_ne_top_of_finite {X : Type*} {p : PMF X} (hp : p.support.Finite)
    {β : ℝ} (hβ : 0 < β) : renyiMoment β p ≠ ⊤ := by
  classical
  rw [renyiMoment_def, tsum_eq_sum (s := hp.toFinset) fun x hx ↦ by
    rw [(p.apply_eq_zero_iff x).mpr fun hs ↦ hx (hp.mem_toFinset.mpr hs),
      ENNReal.zero_rpow_of_pos hβ]]
  exact ENNReal.sum_ne_top.mpr fun x _ ↦ ENNReal.rpow_ne_top_of_nonneg hβ.le (p.apply_ne_top x)

private lemma pmfShannonEntropy_ne_top_of_finite {X : Type*} {p : PMF X} (hp : p.support.Finite) :
    InformationTheory.pmfShannonEntropy p ≠ ⊤ := by
  classical
  rw [InformationTheory.pmfShannonEntropy_def, tsum_eq_sum (s := hp.toFinset) fun x hx ↦ by
    simp [(p.apply_eq_zero_iff x).mpr fun hs ↦ hx (hp.mem_toFinset.mpr hs)]]
  exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top

private lemma renyiMoment_multisetLaw_ne_top_of_finite {G : Type*} {p : PMF G}
    (hp : p.support.Finite) (h : ℕ) {α : ℝ} (hα : 0 < α) :
    renyiMoment α (multisetLaw p h) ≠ ⊤ := by
  classical
  refine renyiMoment_ne_top_of_finite ((hp.toFinset.sym h).finite_toSet.subset fun u hu ↦ ?_) hα
  exact Finset.mem_coe.mpr (Finset.mem_sym_iff.mpr fun a ha ↦
    hp.mem_toFinset.mpr ((mem_support_multisetLaw_iff p h u).mp hu a ha))

private lemma renyiDeficitWellDefined_of_support_finite {G : Type*} {p : PMF G}
    (hp : p.support.Finite) (h : ℕ) {α : ℝ} (hα : 0 < α) : RenyiDeficitWellDefined α h p := by
  rw [renyiDeficitWellDefined_def]; split_ifs
  · exact pmfShannonEntropy_ne_top_of_finite hp
  · exact renyiMoment_multisetLaw_ne_top_of_finite hp h hα

private lemma support_finite_dustedCoreBasePMF {G₀ : Type*} {A₀ : Finset G₀} {ρ : PMF G₀}
    (hρ : ρ.support ⊆ (A₀ : Set G₀)) {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (dustedCoreBasePMF ρ hN hq0 hq1).support.Finite :=
  ((A₀.finite_toSet.image Sum.inl).union (Set.finite_univ.image Sum.inr)).subset
    (support_dustedCoreBasePMF_subset ρ hρ hN hq0 hq1)

/-- Any pushforward of `dustedCoreBasePMF` with finitely supported core has well-defined Rényi
deficit of every positive order $\alpha > 0$. -/
theorem renyiDeficitWellDefined_dustedCore_map {G₀ G : Type*} {A₀ : Finset G₀} {ρ : PMF G₀}
    (hρ : ρ.support ⊆ (A₀ : Set G₀)) {N h : ℕ} (hN : 1 ≤ N) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (emb : G₀ ⊕ Fin N → G) {α : ℝ} (hα : 0 < α) :
    RenyiDeficitWellDefined α h ((dustedCoreBasePMF ρ hN hq0 hq1).map emb) := by
  refine renyiDeficitWellDefined_of_support_finite ?_ h hα
  rw [PMF.support_map]; exact (support_finite_dustedCoreBasePMF hρ hN hq0 hq1).image emb

private def dustSetToSym {G₀ : Type*} {N h : ℕ} (s : Finset (Fin N)) (hs : s.card = h) :
    Sym (G₀ ⊕ Fin N) h := ⟨s.val.map Sum.inr, by simp [hs]⟩

private lemma factorial_le_tupleMultiplicity_dustSetToSym {G₀ : Type*} {N h : ℕ}
    (s : Finset (Fin N)) (hs : s.card = h) :
    h.factorial ≤ tupleMultiplicity (dustSetToSym (G₀ := G₀) s hs) := by
  classical
  let e : Fin h ≃ s := (s.equivFinOfCardEq hs).symm
  let mkTuple : Equiv.Perm (Fin h) →
      { a : Fin h → G₀ ⊕ Fin N // tupleToSym h a = dustSetToSym s hs } := fun σ ↦
    ⟨fun i ↦ Sum.inr (e (σ i)).1, by
      apply Sym.ext; rw [tupleToSym_coe]
      let g : Fin h → G₀ ⊕ Fin N := fun i ↦ Sum.inr (e (σ i)).1
      change (↑(List.ofFn g) : Multiset (G₀ ⊕ Fin N)) = s.val.map Sum.inr
      have hlist : (↑(List.ofFn g) : Multiset (G₀ ⊕ Fin N)) =
          (Finset.univ.val.map fun i : Fin h ↦ (e (σ i)).1).map Sum.inr := by
        rw [Multiset.map_map, List.ofFn_eq_map, ← Multiset.map_coe]; rfl
      rw [hlist]; congr 1
      have hnd := Finset.univ.nodup.map fun _ _ h12 ↦ σ.injective (e.injective (Subtype.ext h12))
      refine (Multiset.Nodup.ext hnd s.nodup).mpr fun k ↦ (Multiset.mem_map).trans
        ⟨fun ⟨i, _, hi⟩ ↦ hi ▸ (e (σ i)).2, fun hk ↦ ⟨σ.symm (e.symm ⟨k, hk⟩), by simp, by simp⟩⟩⟩
  have hmk_inj : Function.Injective mkTuple := fun _ _ h12 ↦ Equiv.ext fun i ↦
    e.injective (Subtype.ext (Sum.inr.inj (congrFun (Subtype.mk.inj h12) i)))
  let l : List (G₀ ⊕ Fin N) := Quotient.out (dustSetToSym (G₀ := G₀) s hs : Multiset _)
  have : Finite { a : Fin h → G₀ ⊕ Fin N // tupleToSym h a = dustSetToSym s hs } :=
    Finite.of_injective (fun a : { a : Fin h → G₀ ⊕ Fin N // tupleToSym h a = dustSetToSym s hs } ↦
      (⟨List.ofFn a.1, List.mem_toFinset.mpr (List.mem_permutations.mpr (Multiset.coe_eq_coe.mp
        ((congrArg Sym.toMultiset a.2).trans (Quotient.out_eq _).symm)))⟩ :
        { x : List _ // x ∈ l.permutations.toFinset }))
      fun _ _ hab ↦ Subtype.ext (List.ofFn_injective (Subtype.mk.inj hab))
  rw [tupleMultiplicity_def]
  exact (by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] :
    h.factorial = Nat.card (Equiv.Perm (Fin h))).trans_le (Nat.card_le_card_of_injective _ hmk_inj)

/-- Lower bound on the unordered $h$-multiset Rényi moment of any injective dusted-core
distribution: for $\alpha > 0$ and $N \ge 2h$,
$M_\alpha(U_h) \ge \frac{(h!)^\alpha}{2^h h!} \Psi^h$. -/
theorem realRenyiMoment_of_isDustedCoreEmbedding_ge {G₀ G : Type*} {A₀ : Finset G₀} {ρ : PMF G₀}
    (hρ : ρ.support ⊆ (A₀ : Set G₀)) {N h : ℕ} (_hh : 1 ≤ h) (hNh : 2 * h ≤ N)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {emb : G₀ ⊕ Fin N → G}
    (hinj : Set.InjOn emb (Sum.inl '' (A₀ : Set G₀) ∪ Sum.inr '' Set.univ))
    {α : ℝ} (hα0 : 0 < α) :
    ((h.factorial : ℝ) ^ α / ((2 : ℝ) ^ h * h.factorial)) * dustInflation α N q ^ h ≤
      realRenyiMoment α (multisetLaw ((dustedCoreBasePMF ρ (by omega) hq0 hq1).map emb) h) := by
  classical
  have hN : 1 ≤ N := by omega
  let qBase := dustedCoreBasePMF ρ hN hq0 hq1
  let μ := multisetLaw qBase h
  have hinj_supp := hinj.mono (support_dustedCoreBasePMF_subset ρ hρ hN hq0 hq1)
  have hsym_inj : Set.InjOn (Sym.map emb : Sym (G₀ ⊕ Fin N) h → Sym G h) μ.support :=
    fun v₁ hv₁ v₂ hv₂ ↦ sym_map_injOn hinj_supp ((mem_support_multisetLaw_iff qBase h v₁).mp hv₁)
      ((mem_support_multisetLaw_iff qBase h v₂).mp hv₂)
  have hmom_top := renyiMoment_multisetLaw_ne_top_of_finite
    (support_finite_dustedCoreBasePMF hρ hN hq0 hq1) h hα0
  let P : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard h
  let img := P.attach.image fun s ↦ dustSetToSym (G₀ := G₀) s.1 (Finset.mem_powersetCard.mp s.2).2
  have himg_card : img.card = Nat.choose N h := by
    have hinj_att : Set.InjOn (fun s : { s // s ∈ P } ↦
        dustSetToSym (G₀ := G₀) s.1 (Finset.mem_powersetCard.mp s.2).2) P.attach :=
      fun _ _ _ _ h12 ↦ Subtype.ext (Finset.val_inj.mp
        (Multiset.map_injective Sum.inr_injective (congrArg Sym.toMultiset h12)))
    rw [Finset.card_image_of_injOn hinj_att, Finset.card_attach, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  have hfn : (qBase ∘ Sum.inr : Fin N → ℝ≥0∞) = Function.const (Fin N) (ENNReal.ofReal (q / N)) :=
    funext fun k ↦ dustedCoreBasePMF_apply_inr ρ hN hq0 hq1 k
  have hterm_ge : ∀ v ∈ img, ENNReal.ofReal (((h.factorial : ℝ) * (q / N) ^ h) ^ α) ≤ μ v ^ α := by
    intro v hv; obtain ⟨⟨s, hsP⟩, _, rfl⟩ := Finset.mem_image.mp hv
    have hs : s.card = h := (Finset.mem_powersetCard.mp hsP).2
    have hmult := le_antisymm (tupleMultiplicity_le_factorial _)
      (factorial_le_tupleMultiplicity_dustSetToSym (G₀ := G₀) s hs)
    have hprod : ((dustSetToSym (G₀ := G₀) s hs : Multiset _).map qBase).prod =
        ENNReal.ofReal ((q / N) ^ h) := by
      change ((s.val.map Sum.inr).map qBase).prod = _
      rw [Multiset.map_map, hfn, Multiset.map_const, ← Finset.card_def, hs, Multiset.prod_replicate,
        ← ENNReal.ofReal_pow (div_nonneg hq0 (Nat.cast_nonneg N))]
    rw [multisetLaw_apply, hmult, hprod, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (div_nonneg hq0 (Nat.cast_nonneg N)) h)) hα0.le]
  have hsum_le : ENNReal.ofReal ((Nat.choose N h : ℝ) * (((h.factorial : ℝ) * (q / N) ^ h) ^ α)) ≤
      renyiMoment α μ := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← himg_card,
      ← nsmul_eq_mul, ← Finset.sum_const, renyiMoment_def]
    exact (Finset.sum_le_sum hterm_ge).trans (sum_le_tsum img)
  rw [realRenyiMoment_def, multisetLaw_map, renyiMoment_map_of_injOn μ hsym_inj hα0]
  refine le_trans ?_ ((ENNReal.ofReal_le_iff_le_toReal hmom_top).mp hsum_le)
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ h * h.factorial :=
    mul_pos (pow_pos zero_lt_two h) (Nat.cast_pos.mpr (Nat.factorial_pos h))
  have hchoose_ge : (N : ℝ) ^ h / ((2 : ℝ) ^ h * h.factorial) ≤ (Nat.choose N h : ℝ) := by
    rw [div_le_iff₀ hden_pos, mul_comm (Nat.choose N h : ℝ)]
    exact_mod_cast pow_le_two_pow_mul_factorial_mul_choose hNh
  rw [show ((h.factorial : ℝ) ^ α / ((2 : ℝ) ^ h * h.factorial)) * dustInflation α N q ^ h =
      ((N : ℝ) ^ h / ((2 : ℝ) ^ h * h.factorial)) * ((h.factorial : ℝ) ^ α * ((q / N) ^ h) ^ α) by
    rw [← nat_pow_mul_div_pow_rpow hN hq0 h]; ring,
    Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg (div_nonneg hq0 (Nat.cast_nonneg N)) h)]
  exact mul_le_mul_of_nonneg_right hchoose_ge (by positivity)

private lemma card_sym_fintype_le_pow (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) :
    Fintype.card (Sym X k) ≤ Fintype.card X ^ k := by
  refine (Fintype.card_le_of_surjective (tupleToSym k : (Fin k → X) → Sym X k) fun u ↦ ?_).trans_eq
    (by simp)
  obtain ⟨⟨a, ha⟩, _⟩ := Nat.card_pos_iff.mp (tupleMultiplicity_pos u); exact ⟨a, ha⟩

private lemma card_finset_sym_le_pow {G₀ : Type*} [DecidableEq G₀] (A₀ : Finset G₀) (k : ℕ) :
    (A₀.sym k).card ≤ A₀.card ^ k := by
  let U : Finset (Sym { a // a ∈ A₀ } k) := Finset.univ
  have hsub : A₀.sym k ⊆ U.image (Sym.map Subtype.val) := fun u hu ↦ by
    rw [Finset.mem_sym_iff] at hu
    obtain ⟨⟨a, rfl⟩, _⟩ := Nat.card_pos_iff.mp (tupleMultiplicity_pos u)
    refine Finset.mem_image.mpr ⟨tupleToSym k fun i ↦
      ⟨a i, hu (a i) ((mem_tupleToSym_iff a (a i)).mpr ⟨i, rfl⟩)⟩, Finset.mem_univ _, ?_⟩
    apply Sym.ext; rw [Sym.coe_map, tupleToSym_coe, tupleToSym_coe, Multiset.map_coe, List.map_ofFn]
    rfl
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
    (Finset.card_univ.trans_le ((card_sym_fintype_le_pow _ k).trans_eq (by rw [Fintype.card_coe]))))

private lemma fibre_excess_ennreal_le {G₀ G : Type*} [AddCommMonoid G₀] [AddCommMonoid G]
    {A₀ : Finset G₀} {ρ : PMF G₀} (hρ : ρ.support ⊆ (A₀ : Set G₀)) {N h : ℕ} (hN : 1 ≤ N)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {emb : G₀ ⊕ Fin N → G}
    (hemb : IsDustedCoreEmbedding N h (A₀ : Set G₀) emb) {α : ℝ} (hα0 : 0 < α) :
    renyiMoment α (multisetLaw (dustedCoreBasePMF ρ hN hq0 hq1) h) ≤
      renyiMoment α
        ((multisetLaw (dustedCoreBasePMF ρ hN hq0 hq1) h).map (fun v ↦ symSum h (v.map emb))) +
      ∑' v : Sym (G₀ ⊕ Fin N) h,
        if 2 ≤ (coreMultiset v).card
        then multisetLaw (dustedCoreBasePMF ρ hN hq0 hq1) h v ^ α else 0 := by
  classical
  let qBase := dustedCoreBasePMF ρ hN hq0 hq1
  let μ := multisetLaw qBase h
  let sMap : Sym (G₀ ⊕ Fin N) h → G := fun v ↦ symSum h (v.map emb)
  have hv_core (v : Sym (G₀ ⊕ Fin N) h) (hv : v ∈ μ.support) :
      ∀ a ∈ coreMultiset v, a ∈ (A₀ : Set G₀) := fun a ha ↦ by
    rcases support_dustedCoreBasePMF_subset ρ hρ hN hq0 hq1
      ((mem_support_multisetLaw_iff qBase h v).mp hv _ ((mem_coreMultiset_iff v a).mp ha)) with
      ⟨a', ha', heq⟩ | ⟨_, _, heq⟩
    · exact (Sum.inl.inj heq) ▸ ha'
    · exact False.elim (Sum.inl_ne_inr heq.symm)
  have hfib (z : G) :
      (∑' v : Sym (G₀ ⊕ Fin N) h, (if z = sMap v then μ v else 0) ^ α) ≤
        (∑' v : Sym (G₀ ⊕ Fin N) h, if z = sMap v then μ v else 0) ^ α +
        ∑' v : Sym (G₀ ⊕ Fin N) h,
          if z = sMap v ∧ 2 ≤ (coreMultiset v).card then μ v ^ α else 0 := by
    by_cases hex : ∃ v₀, z = sMap v₀ ∧ μ v₀ ≠ 0 ∧ (coreMultiset v₀).card ≤ 1
    · obtain ⟨v₀, hzv₀, hμv₀, hc₁⟩ := hex
      have hsingle (v : Sym (G₀ ⊕ Fin N) h) (hne : v ≠ v₀) :
          (if z = sMap v then μ v else 0) = 0 := by
        by_cases hzv : z = sMap v
        · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hzv)]; by_contra hμv
          exact hne (dustedCore_fibre_singleton_of_card_le_one hemb v₀ v
            (hv_core v₀ ((μ.mem_support_iff v₀).mpr hμv₀))
            (hv_core v ((μ.mem_support_iff v).mpr hμv)) hc₁ (hzv₀.symm.trans hzv)).symm
        · exact ite_eq_right_iff.mpr fun h ↦ False.elim (hzv h)
      rw [(tsum_eq_single v₀ fun v hv ↦ by rw [hsingle v hv, ENNReal.zero_rpow_of_pos hα0]).trans
        (by rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hzv₀)]),
        (tsum_eq_single v₀ fun v hv ↦ hsingle v hv).trans
        (ite_eq_left_iff.mpr fun h ↦ False.elim (h hzv₀))]
      exact le_self_add
    · push Not at hex
      have hpt (v : Sym (G₀ ⊕ Fin N) h) : (if z = sMap v then μ v else 0) ^ α =
          if z = sMap v ∧ 2 ≤ (coreMultiset v).card then μ v ^ α else 0 := by
        by_cases hzv : z = sMap v
        · by_cases hμv : μ v = 0
          · simp [hzv, hμv, ENNReal.zero_rpow_of_pos hα0]
          · simp [hzv, show 2 ≤ (coreMultiset v).card by have := hex v hzv hμv; omega]
        · simp [hzv, ENNReal.zero_rpow_of_pos hα0]
      rw [tsum_congr hpt]; exact le_add_self
  have hsum := CompleteLattice.summable.tsum_le_tsum hfib CompleteLattice.summable
  rw [tsum_fiber_rpow_eq μ sMap hα0, Summable.tsum_add CompleteLattice.summable
    CompleteLattice.summable] at hsum
  have hmap : (∑' z : G, (∑' v, if z = sMap v then μ v else 0) ^ α) = renyiMoment α (μ.map sMap) :=
    by rw [renyiMoment_def]; exact tsum_congr fun z ↦ by rw [PMF.map_apply]
  have hbad : (∑' z : G, ∑' v : Sym (G₀ ⊕ Fin N) h,
        if z = sMap v ∧ 2 ≤ (coreMultiset v).card then μ v ^ α else 0) =
      ∑' v : Sym (G₀ ⊕ Fin N) h, if 2 ≤ (coreMultiset v).card then μ v ^ α else 0 := by
    rw [tsum_comm]
    exact tsum_congr fun v ↦ (tsum_eq_single (sMap v) fun z hz ↦ by simp [hz]).trans (by simp)
  rwa [hmap, hbad] at hsum

/-- Fibre-defect upper bound for any dusted-core embedding: for $0 < \alpha < 1$,
$0 \le M_\alpha(U_h) - M_\alpha(S_h) \le c' \sum_{j=2}^h \Psi^{h - j}$, where $c' > 0$ depends
only on $|A_0|$, $\alpha$, and $h$. -/
theorem realRenyiMoment_sub_sumLaw_of_isDustedCoreEmbedding_le {G₀ G : Type*}
    [AddCommMonoid G₀] [AddCommMonoid G] {A₀ : Finset G₀} {ρ : PMF G₀}
    (hρ : ρ.support ⊆ (A₀ : Set G₀)) {N h : ℕ} (hN : 1 ≤ N) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {emb : G₀ ⊕ Fin N → G}
    (hemb : IsDustedCoreEmbedding N h (A₀ : Set G₀) emb) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let X := (dustedCoreBasePMF ρ hN hq0 hq1).map emb
    let c' : ℝ := (1 + ∑ k ∈ Finset.Icc 2 h, (A₀.card : ℝ) ^ k) * (h.factorial : ℝ) ^ α
    0 < c' ∧
      0 ≤ realRenyiMoment α (multisetLaw X h) - realRenyiMoment α (sumLaw X h) ∧
      realRenyiMoment α (multisetLaw X h) - realRenyiMoment α (sumLaw X h) ≤
        c' * ∑ j ∈ Finset.Icc 2 h, dustInflation α N q ^ (h - j) := by
  classical
  let X := (dustedCoreBasePMF ρ hN hq0 hq1).map emb
  let M₀ : ℝ := 1 + ∑ k ∈ Finset.Icc 2 h, (A₀.card : ℝ) ^ k
  let c' : ℝ := M₀ * (h.factorial : ℝ) ^ α
  have hc'_pos : 0 < c' := mul_pos (add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) _))
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos h)) α)
  let qBase := dustedCoreBasePMF ρ hN hq0 hq1
  let μ := multisetLaw qBase h
  let sMap : Sym (G₀ ⊕ Fin N) h → G := fun v ↦ symSum h (v.map emb)
  have hinj_supp := hemb.1.mono (support_dustedCoreBasePMF_subset ρ hρ hN hq0 hq1)
  have hsym_inj : Set.InjOn (Sym.map emb : Sym (G₀ ⊕ Fin N) h → Sym G h) μ.support :=
    fun v₁ hv₁ v₂ hv₂ ↦ sym_map_injOn hinj_supp ((mem_support_multisetLaw_iff qBase h v₁).mp hv₁)
      ((mem_support_multisetLaw_iff qBase h v₂).mp hv₂)
  have hMU_eq : renyiMoment α (multisetLaw X h) = renyiMoment α μ := by
    rw [multisetLaw_map, renyiMoment_map_of_injOn μ hsym_inj hα0]
  have hMS_eq : sumLaw X h = μ.map sMap := by rw [sumLaw_def, multisetLaw_map, PMF.map_comp]; rfl
  have hMU_top := renyiMoment_multisetLaw_ne_top_of_finite
    (support_finite_dustedCoreBasePMF hρ hN hq0 hq1) h hα0
  have hMS_le_MU := renyiMoment_map_le_of_lt_one μ sMap hα0 hα1
  have hMS_top : renyiMoment α (μ.map sMap) ≠ ⊤ := ne_top_of_le_ne_top hMU_top hMS_le_MU
  have hnn : 0 ≤ realRenyiMoment α (multisetLaw X h) - realRenyiMoment α (sumLaw X h) := by
    rw [realRenyiMoment_def, realRenyiMoment_def, hMU_eq, hMS_eq, sub_nonneg]
    exact ENNReal.toReal_mono hMU_top hMS_le_MU
  refine ⟨hc'_pos, hnn, ?_⟩
  have hfn : (qBase ∘ Sum.inr : Fin N → ℝ≥0∞) = Function.const (Fin N) (ENNReal.ofReal (q / N)) :=
    funext fun k ↦ dustedCoreBasePMF_apply_inr ρ hN hq0 hq1 k
  have hprod_le1 (m : Multiset G₀) : (m.map (qBase ∘ Sum.inl)).prod ≤ 1 := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Function.comp_apply, qBase,
        dustedCoreBasePMF_apply_inl]
      exact mul_le_one' (mul_le_one' (ENNReal.ofReal_le_one.mpr (by linarith)) (ρ.coe_le_one a)) ih
  have hbad_bound : (∑' v : Sym (G₀ ⊕ Fin N) h, if 2 ≤ (coreMultiset v).card then μ v ^ α else 0) ≤
      ENNReal.ofReal (c' * ∑ j ∈ Finset.Icc 2 h, dustInflation α N q ^ (h - j)) := by
    rw [← (joinSymEquiv G₀ N h).tsum_eq, tsum_sigma', tsum_fintype]
    let J : Finset (Fin (h + 1)) := Finset.univ.filter fun j ↦ 2 ≤ j.1
    have hsplit_fin : (∑ j : Fin (h + 1), ∑' p : Sym G₀ j.1 × Sym (Fin N) (h - j.1),
          if 2 ≤ (coreMultiset (joinSymEquiv G₀ N h ⟨j, p⟩)).card
          then μ (joinSymEquiv G₀ N h ⟨j, p⟩) ^ α else 0) =
        ∑ j ∈ J, ∑' p : Sym G₀ j.1 × Sym (Fin N) (h - j.1),
          μ (joinSym j.1 (Nat.lt_succ_iff.mp j.2) p.1 p.2) ^ α := by
      have hcard_join (j : Fin (h + 1)) (p : Sym G₀ j.1 × Sym (Fin N) (h - j.1)) :
          (coreMultiset (joinSymEquiv G₀ N h ⟨j, p⟩)).card = j.1 := by
        change (coreMultiset (joinSym j.1 (Nat.lt_succ_iff.mp j.2) p.1 p.2)).card = j.1
        rw [coreMultiset_joinSym, Sym.card_coe]
      have hite (j : Fin (h + 1)) : (∑' p : Sym G₀ j.1 × Sym (Fin N) (h - j.1),
            if 2 ≤ j.1 then μ (joinSymEquiv G₀ N h ⟨j, p⟩) ^ α else 0) =
          if 2 ≤ j.1 then ∑' p : Sym G₀ j.1 × Sym (Fin N) (h - j.1),
            μ (joinSym j.1 (Nat.lt_succ_iff.mp j.2) p.1 p.2) ^ α else 0 := by
        split_ifs <;> [rfl; simp]
      simp_rw [hcard_join, hite]; rw [← Finset.sum_filter (p := fun j : Fin (h + 1) ↦ 2 ≤ j.1)]
    have hterm_j (j : Fin (h + 1)) (hjJ : j ∈ J) :
        (∑' p : Sym G₀ j.1 × Sym (Fin N) (h - j.1),
          μ (joinSym j.1 (Nat.lt_succ_iff.mp j.2) p.1 p.2) ^ α) ≤
          ENNReal.ofReal (c' * dustInflation α N q ^ (h - j.1)) := by
      have hjh : j.1 ≤ h := Nat.lt_succ_iff.mp j.2
      have hjIcc : j.1 ∈ Finset.Icc 2 h := Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hjJ).2, hjh⟩
      rw [tsum_prod', tsum_eq_sum (s := A₀.sym j.1) fun uL huL ↦ by
        rw [Finset.mem_sym_iff] at huL; push Not at huL; obtain ⟨a, ha_mem, ha_not⟩ := huL
        have ha0 : (qBase ∘ Sum.inl) a = 0 := by
          change ENNReal.ofReal (1 - q) * ρ a = 0
          rw [(ρ.apply_eq_zero_iff a).mpr fun hs ↦ ha_not (hρ hs), mul_zero]
        have h0 (uR : Sym (Fin N) (h - j.1)) : μ (joinSym j.1 hjh uL uR) ^ α = 0 := by
          rw [multisetLaw_apply, prod_map_emb, coreMultiset_joinSym,
            Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨a, Sym.mem_coe.mpr ha_mem, ha0⟩),
            zero_mul, mul_zero, ENNReal.zero_rpow_of_pos hα0]
        simp_rw [h0, tsum_zero]]
      have hfin (uL : Sym G₀ j.1) :
          (∑' uR : Sym (Fin N) (h - j.1), μ (joinSym j.1 hjh uL uR) ^ α) =
            ∑ uR : Sym (Fin N) (h - j.1), μ (joinSym j.1 hjh uL uR) ^ α := tsum_fintype _
      simp_rw [hfin]
      have hpt_le (uL : Sym G₀ j.1) (_ : uL ∈ A₀.sym j.1) (uR : Sym (Fin N) (h - j.1)) :
          μ (joinSym j.1 hjh uL uR) ^ α ≤
            ENNReal.ofReal (((h.factorial : ℝ) * (q / N) ^ (h - j.1)) ^ α) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (div_nonneg hq0 (Nat.cast_nonneg N)) _)) hα0.le]
        refine ENNReal.rpow_le_rpow ?_ hα0.le
        rw [multisetLaw_apply, prod_map_emb, coreMultiset_joinSym, dustMultiset_joinSym]
        have h1 : (tupleMultiplicity (joinSym j.1 hjh uL uR) : ℝ≥0∞) ≤ h.factorial := by
          exact_mod_cast tupleMultiplicity_le_factorial _
        have h2 := hprod_le1 (uL : Multiset G₀)
        have h3 : ((uR : Multiset (Fin N)).map (qBase ∘ Sum.inr)).prod =
            ENNReal.ofReal ((q / N) ^ (h - j.1)) := by
          rw [hfn, Multiset.map_const, Sym.card_coe, Multiset.prod_replicate,
            ← ENNReal.ofReal_pow (div_nonneg hq0 (Nat.cast_nonneg N))]
        rw [h3, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        exact (by gcongr : _ ≤ (h.factorial : ℝ≥0∞) * (1 * _)).trans_eq (by rw [one_mul])
      refine (Finset.sum_le_sum fun uL huL ↦ Finset.sum_le_sum fun uR _ ↦ hpt_le uL huL uR).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcardL : ((A₀.sym j.1).card : ℝ) ≤ M₀ := by
        have hpow : ((A₀.sym j.1).card : ℝ) ≤ (A₀.card : ℝ) ^ j.1 := by
          exact_mod_cast card_finset_sym_le_pow A₀ j.1
        have hm := Finset.single_le_sum (f := fun k ↦ (A₀.card : ℝ) ^ k)
          (fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) _) hjIcc
        dsimp only [M₀]; linarith
      have hcardR : (Fintype.card (Sym (Fin N) (h - j.1)) : ℝ) ≤ (N : ℝ) ^ (h - j.1) := by
        have hfin' := card_sym_fintype_le_pow (Fin N) (h - j.1)
        rw [Fintype.card_fin] at hfin'; exact_mod_cast hfin'
      rw [Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg (div_nonneg hq0 (Nat.cast_nonneg N)) _)]
      exact (mul_le_mul (mul_le_mul hcardL hcardR (Nat.cast_nonneg _) (by positivity))
        le_rfl (by positivity) (by positivity)).trans_eq
        (by dsimp only [c']; rw [← nat_pow_mul_div_pow_rpow hN hq0 (h - j.1)]; ring)
    have hsub_Icc : J.image Fin.val ⊆ Finset.Icc 2 h := fun k hk ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hj).2, Nat.lt_succ_iff.mp j.2⟩
    have himg_eq : (∑ k ∈ J.image Fin.val, ENNReal.ofReal (c' * dustInflation α N q ^ (h - k))) =
        ∑ j ∈ J, ENNReal.ofReal (c' * dustInflation α N q ^ (h - j.1)) :=
      Finset.sum_image fun _ _ _ _ h12 ↦ Fin.ext h12
    rw [hsplit_fin, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun k _ ↦
      mul_nonneg hc'_pos.le (pow_nonneg (dustInflation_nonneg α N hq0) _)]
    exact (Finset.sum_le_sum hterm_j).trans (himg_eq.symm.trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ ↦ zero_le))
  have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hMS_top, ENNReal.ofReal_ne_top⟩)
    ((fibre_excess_ennreal_le hρ hN hq0 hq1 hemb hα0).trans (add_le_add le_rfl hbad_bound))
  rw [ENNReal.toReal_add hMS_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (mul_nonneg hc'_pos.le
    (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (dustInflation_nonneg α N hq0) _))] at htoReal
  change realRenyiMoment α (multisetLaw X h) - realRenyiMoment α (sumLaw X h) ≤
    c' * ∑ j ∈ Finset.Icc 2 h, dustInflation α N q ^ (h - j)
  rw [realRenyiMoment_def, realRenyiMoment_def, hMU_eq, hMS_eq]; linarith

/-- Coarsening monotonicity from the $g$-list deficit to the plain sum deficit: for $g \ge 1$ and
$\alpha > 0$, $\Delta^{[g]}_{\alpha,h}(X) \le \Delta_{\alpha,s}(X)$ whenever the deficit is well
defined. -/
theorem listSidonDeficit_le_renyiDeficit {G : Type*} [AddCommMonoid G] {h g : ℕ} (hg : 1 ≤ g)
    {α : ℝ} (hα : 0 < α) (p : PMF G) (hwd : RenyiDeficitWellDefined α h p) :
    listSidonDeficit g α h p ≤ renyiDeficit α (symSum h) p := by
  rw [listSidonDeficit_def, listDeficit_def]
  let χ₀ : Sym G h → Fin g := fun _ ↦ ⟨0, hg⟩
  have hbba : BddBelow
      { r : ℝ | ∃ χ : Sym G h → Fin g, r = renyiDeficit α (fun u ↦ (symSum h u, χ u)) p } :=
    ⟨0, fun _ ⟨_, hr⟩ ↦ hr ▸ renyiDeficit_nonneg hα _ p hwd⟩
  exact (csInf_le hbba ⟨χ₀, rfl⟩).trans
    (renyiDeficit_comp hα (fun u ↦ (symSum h u, χ₀ u)) Prod.fst p hwd)

/-- Quantitative $O(\Psi^{-2})$ deficit bound for any dusted-core embedding: there exist
constants $\Psi_0, C'' > 0$ depending only on $|A_0|$, $\alpha$, and $h$ such that for any
additive commutative monoid $G$, whenever $N \ge 2h$, $q \in (0, 1)$, and $\Psi \ge \Psi_0$,
$\Delta^{[g]}_{\alpha,h}(X) \le \Delta_{\alpha,s}(X) \le C'' \Psi^{-2}$. -/
theorem listSidonDeficit_of_isDustedCoreEmbedding_le {G₀ : Type*} [AddCommMonoid G₀]
    {A₀ : Finset G₀} {ρ : PMF G₀} (hρ : ρ.support ⊆ (A₀ : Set G₀))
    {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ Ψ₀ > 0, ∃ C'' > 0, ∀ {G : Type*} [AddCommMonoid G] {N : ℕ} (hNh : 2 * h ≤ N)
      {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {emb : G₀ ⊕ Fin N → G}
      (hemb : IsDustedCoreEmbedding N h (A₀ : Set G₀) emb),
      Ψ₀ ≤ dustInflation α N q →
      let X := (dustedCoreBasePMF ρ (by omega) hq0.le hq1.le).map emb
      listSidonDeficit g α h X ≤ renyiDeficit α (symSum h) X ∧
        renyiDeficit α (symSum h) X ≤ C'' * (dustInflation α N q)⁻¹ ^ 2 := by
  let c : ℝ := (h.factorial : ℝ) ^ α / ((2 : ℝ) ^ h * h.factorial)
  let c' : ℝ := (1 + ∑ k ∈ Finset.Icc 2 h, (A₀.card : ℝ) ^ k) * (h.factorial : ℝ) ^ α
  have hc_pos : 0 < c := div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos h)) α)
    (mul_pos (pow_pos zero_lt_two h) (Nat.cast_pos.mpr (Nat.factorial_pos h)))
  have hc'_pos : 0 < c' := mul_pos (add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) _))
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos h)) α)
  let K : ℝ := 2 * c' * (h : ℝ) / c
  have hK_pos : 0 < K :=
    div_pos (mul_pos (mul_pos zero_lt_two hc'_pos) (Nat.cast_pos.mpr (by omega))) hc_pos
  refine ⟨max 1 K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), (1 - α)⁻¹ * K,
    mul_pos (inv_pos.mpr (sub_pos.mpr hα1)) hK_pos, ?_⟩
  intro G _ N hNh q hq0 hq1 emb hemb hΨ
  have hN : 1 ≤ N := by omega
  let X := (dustedCoreBasePMF ρ hN hq0.le hq1.le).map emb
  have hwd : RenyiDeficitWellDefined α h X :=
    renyiDeficitWellDefined_dustedCore_map hρ hN hq0.le hq1.le emb hα0
  refine ⟨listSidonDeficit_le_renyiDeficit hg hα0 X hwd, ?_⟩
  let Ψ : ℝ := dustInflation α N q
  have hΨ1 : 1 ≤ Ψ := (le_max_left 1 K).trans hΨ
  have hΨ_pos : 0 < Ψ := zero_lt_one.trans_le hΨ1
  have hK_sq : K ≤ Ψ ^ 2 := (((le_max_right 1 K).trans hΨ).trans_eq (mul_one Ψ).symm).trans
    ((mul_le_mul_of_nonneg_left hΨ1 hΨ_pos.le).trans_eq (sq Ψ).symm)
  have hMU_ge :=
    realRenyiMoment_of_isDustedCoreEmbedding_ge hρ (by omega) hNh hq0.le hq1.le hemb.1 hα0
  obtain ⟨_, hdiff_nn, hdiff_le⟩ :=
    realRenyiMoment_sub_sumLaw_of_isDustedCoreEmbedding_le hρ hN hq0.le hq1.le hemb hα0 hα1
  have hsum_pow : ∑ j ∈ Finset.Icc 2 h, Ψ ^ (h - j) ≤ (h : ℝ) * Ψ ^ (h - 2) := by
    calc ∑ j ∈ Finset.Icc 2 h, Ψ ^ (h - j)
        ≤ ∑ _j ∈ Finset.Icc 2 h, Ψ ^ (h - 2) := Finset.sum_le_sum fun j hj ↦
          pow_le_pow_right₀ hΨ1 (by have := (Finset.mem_Icc.mp hj).1; omega)
      _ = ((Finset.Icc 2 h).card : ℝ) * Ψ ^ (h - 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (h : ℝ) * Ψ ^ (h - 2) := mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (by rw [Nat.card_Icc]; omega)) (pow_nonneg hΨ_pos.le _)
  have hdiff_pow : realRenyiMoment α (multisetLaw X h) - realRenyiMoment α (sumLaw X h) ≤
      c' * (h : ℝ) * Ψ ^ (h - 2) :=
    hdiff_le.trans ((mul_le_mul_of_nonneg_left hsum_pow hc'_pos.le).trans_eq (mul_assoc _ _ _).symm)
  have hΨ_split : Ψ ^ h = Ψ ^ (h - 2) * Ψ ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hh]
  have hdiff_half : c' * (h : ℝ) * Ψ ^ (h - 2) ≤ (c / 2) * Ψ ^ h := by
    rw [hΨ_split]
    have h1 : c' * (h : ℝ) ≤ (c / 2) * Ψ ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hK_sq (half_pos hc_pos).le
      have hEq : (c / 2) * K = c' * (h : ℝ) := by dsimp only [K]; field_simp [hc_pos.ne']
      linarith
    exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg hΨ_pos.le _)).trans_eq (by ring)
  have hMS_ge : (c / 2) * Ψ ^ h ≤ realRenyiMoment α (sumLaw X h) := by linarith
  have hMS_pos : 0 < realRenyiMoment α (sumLaw X h) :=
    (mul_pos (half_pos hc_pos) (pow_pos hΨ_pos h)).trans_le hMS_ge
  have hMU_top : renyiMoment α (multisetLaw X h) ≠ ⊤ := by
    have hwd' := hwd
    rwa [renyiDeficitWellDefined_def, ite_eq_right_iff.mpr fun h1 ↦ False.elim (hα1.ne h1)] at hwd'
  have hMS_top : renyiMoment α (sumLaw X h) ≠ ⊤ := by
    rw [sumLaw_def]
    exact ne_top_of_le_ne_top hMU_top (renyiMoment_map_le_of_lt_one _ (symSum h) hα0 hα1)
  obtain ⟨hEU, hnnU⟩ := renyiEntropy_eq_ofReal_of_ne_one (multisetLaw X h) hα0 hα1.ne hMU_top
  obtain ⟨hES, hnnS⟩ := renyiEntropy_eq_ofReal_of_ne_one (sumLaw X h) hα0 hα1.ne hMS_top
  rw [renyiDeficit_def, ← sumLaw_def, hEU, hES, ENNReal.toReal_ofReal hnnU,
    ENNReal.toReal_ofReal hnnS, ← mul_sub, ← realRenyiMoment_def, ← realRenyiMoment_def,
    ← Real.log_div (by linarith) hMS_pos.ne']
  set d := (realRenyiMoment α (multisetLaw X h) - realRenyiMoment α (sumLaw X h)) /
    realRenyiMoment α (sumLaw X h)
  have hd_nn : 0 ≤ d := div_nonneg hdiff_nn hMS_pos.le
  have hlog_le : Real.log (realRenyiMoment α (multisetLaw X h) /
      realRenyiMoment α (sumLaw X h)) ≤ d := by
    rw [show realRenyiMoment α (multisetLaw X h) / realRenyiMoment α (sumLaw X h) = 1 + d by
      dsimp only [d]; field_simp [hMS_pos.ne']; ring]
    exact (Real.log_le_log (by linarith) (by linarith [Real.add_one_le_exp d])).trans_eq
      (Real.log_exp d)
  have hrat_le : d ≤ K * Ψ⁻¹ ^ 2 :=
    (div_le_div₀ (by positivity) hdiff_pow (mul_pos (half_pos hc_pos) (pow_pos hΨ_pos h))
      hMS_ge).trans_eq (by rw [hΨ_split]; dsimp only [K]; field_simp [hc_pos.ne', hΨ_pos.ne'])
  exact (mul_le_mul_of_nonneg_left (hlog_le.trans hrat_le)
    (inv_nonneg.mpr (sub_nonneg.mpr hα1.le))).trans_eq (mul_assoc _ _ _).symm

private lemma isDustedCoreEmbedding_dustedCoreEmbed_finset {G₀ : Type*} [AddCommMonoid G₀]
    (A₀ : Finset G₀) {N h : ℕ} (hh : 2 ≤ h) {B : ℤ} (hB : (h : ℤ) < B) {t : Fin N → ℤ}
    (ht_inj : Function.Injective t) (ht_pos : ∀ k, (1 : ℤ) ≤ t k)
    (ht_sidon : Set.IsAddSidonOfOrder (Set.range t) h 1) :
    IsDustedCoreEmbedding N h (A₀ : Set G₀) (dustedCoreEmbed G₀ B t) := by
  have hembU := isDustedCoreEmbedding_dustedCoreEmbed G₀ hh hB ht_inj ht_pos ht_sidon
  exact ⟨hembU.1.mono (Set.union_subset_union_left _ (Set.image_mono (Set.subset_univ _))),
    fun v₁ v₂ _ _ ↦ hembU.2 v₁ v₂ (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)⟩

/-- Lower bound on `realRenyiMoment α (multisetLaw (dustedCorePMF ...) h)` on $G_0 \times
\mathbb{Z}$. -/
theorem realRenyiMoment_dustedCorePMF_ge {G₀ : Type*} [Zero G₀] {A₀ : Finset G₀} {ρ : PMF G₀}
    (hρ : ρ.support ⊆ (A₀ : Set G₀)) {N h : ℕ} (hh : 1 ≤ h) (hNh : 2 * h ≤ N)
    {B : ℤ} (hB : (1 : ℤ) < B) {t : Fin N → ℤ} (ht_inj : Function.Injective t)
    (ht_pos : ∀ k, (1 : ℤ) ≤ t k) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {α : ℝ} (hα0 : 0 < α) :
    ((h.factorial : ℝ) ^ α / ((2 : ℝ) ^ h * h.factorial)) * dustInflation α N q ^ h ≤
      realRenyiMoment α (multisetLaw (dustedCorePMF ρ (by omega) B t hq0 hq1) h) := by
  rw [dustedCorePMF_def]
  exact realRenyiMoment_of_isDustedCoreEmbedding_ge hρ hh hNh hq0 hq1
    (injective_dustedCoreEmbed G₀ hB ht_inj ht_pos).injOn hα0

/-- Fibre-defect upper bound for `dustedCorePMF` on $G_0 \times \mathbb{Z}$. -/
theorem realRenyiMoment_dustedCorePMF_sub_sumLaw_le {G₀ : Type*} [AddCommMonoid G₀]
    {A₀ : Finset G₀} {ρ : PMF G₀} (hρ : ρ.support ⊆ (A₀ : Set G₀)) {N h : ℕ} (hh : 2 ≤ h)
    (hN : 1 ≤ N) {B : ℤ} (hB : (h : ℤ) < B) {t : Fin N → ℤ} (ht_inj : Function.Injective t)
    (ht_pos : ∀ k, (1 : ℤ) ≤ t k) (ht_sidon : Set.IsAddSidonOfOrder (Set.range t) h 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let X := dustedCorePMF ρ hN B t hq0 hq1
    let c' : ℝ := (1 + ∑ k ∈ Finset.Icc 2 h, (A₀.card : ℝ) ^ k) * (h.factorial : ℝ) ^ α
    0 < c' ∧
      0 ≤ realRenyiMoment α (multisetLaw X h) - realRenyiMoment α (sumLaw X h) ∧
      realRenyiMoment α (multisetLaw X h) - realRenyiMoment α (sumLaw X h) ≤
        c' * ∑ j ∈ Finset.Icc 2 h, dustInflation α N q ^ (h - j) := by
  simpa only [dustedCorePMF_def] using realRenyiMoment_sub_sumLaw_of_isDustedCoreEmbedding_le hρ hN
    hq0 hq1 (isDustedCoreEmbedding_dustedCoreEmbed_finset A₀ hh hB ht_inj ht_pos ht_sidon) hα0 hα1

/-- Quantitative $O(\Psi^{-2})$ list-deficit bound for `dustedCorePMF` on $G_0 \times
\mathbb{Z}$. -/
theorem listSidonDeficit_dustedCorePMF_le {G₀ : Type*} [AddCommMonoid G₀]
    {A₀ : Finset G₀} {ρ : PMF G₀} (hρ : ρ.support ⊆ (A₀ : Set G₀))
    {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ Ψ₀ > 0, ∃ C'' > 0, ∀ {N : ℕ} (hNh : 2 * h ≤ N) {B : ℤ} (hB : (h : ℤ) < B)
      {t : Fin N → ℤ} (ht_inj : Function.Injective t) (ht_pos : ∀ k, (1 : ℤ) ≤ t k)
      (ht_sidon : Set.IsAddSidonOfOrder (Set.range t) h 1)
      {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1),
      Ψ₀ ≤ dustInflation α N q →
      let X := dustedCorePMF ρ (by omega) B t hq0.le hq1.le
      listSidonDeficit g α h X ≤ renyiDeficit α (symSum h) X ∧
        renyiDeficit α (symSum h) X ≤ C'' * (dustInflation α N q)⁻¹ ^ 2 := by
  obtain ⟨Ψ₀, hΨ₀, C'', hC'', hbound⟩ :=
    listSidonDeficit_of_isDustedCoreEmbedding_le hρ hh hg hα0 hα1
  refine ⟨Ψ₀, hΨ₀, C'', hC'', fun {N} hNh {B} hB {t} ht_inj ht_pos ht_sidon {q} hq0 hq1 hΨ ↦ ?_⟩
  simpa only [dustedCorePMF_def] using hbound (G := G₀ × ℤ) hNh hq0 hq1
    (isDustedCoreEmbedding_dustedCoreEmbed_finset A₀ hh hB ht_inj ht_pos ht_sidon) hΨ

end DustMomentAndDeficit

/-! ### Base-$B$ Integer Dusted-Core Embedding -/

section IntegerDustedCore

/-- Base-$B$ realization of a dusted-core template inside $\mathbb{Z}$, mapping core elements
$a \in \mathbb{Z}$ to $a + B$ and dust indices $k \in \mathrm{Fin}\, N$ to $t_k B^2 + B^3$. -/
def intDustedCoreEmbed {N : ℕ} (B : ℤ) (t : Fin N → ℤ) : ℤ ⊕ Fin N → ℤ :=
  Sum.elim (fun a ↦ a + B) (fun k ↦ t k * B ^ 2 + B ^ 3)

/-- Definitional unfolding of `intDustedCoreEmbed`. -/
theorem intDustedCoreEmbed_def {N : ℕ} (B : ℤ) (t : Fin N → ℤ) :
    intDustedCoreEmbed B t = Sum.elim (fun a ↦ a + B) (fun k ↦ t k * B ^ 2 + B ^ 3) := by rfl

@[simp, grind =]
theorem intDustedCoreEmbed_inl {N : ℕ} (B : ℤ) (t : Fin N → ℤ) (a : ℤ) :
    intDustedCoreEmbed B t (Sum.inl a) = a + B := by rfl

@[simp, grind =]
theorem intDustedCoreEmbed_inr {N : ℕ} (B : ℤ) (t : Fin N → ℤ) (k : Fin N) :
    intDustedCoreEmbed B t (Sum.inr k) = t k * B ^ 2 + B ^ 3 := by rfl

private lemma int_digit_step {B a₁ a₂ q₁ q₂ : ℤ}
    (ha₁0 : 0 ≤ a₁) (ha₁B : a₁ < B) (ha₂0 : 0 ≤ a₂) (ha₂B : a₂ < B)
    (heq : a₁ + B * q₁ = a₂ + B * q₂) : a₁ = a₂ ∧ q₁ = q₂ := by
  have hdiff : a₁ - a₂ = B * (q₂ - q₁) := by linarith
  have hq : q₂ - q₁ = 0 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : q₂ - q₁ ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ q₂ - q₁ := by omega
      nlinarith
  exact ⟨by nlinarith, by omega⟩

private lemma multiset_sum_add_const {ι : Type*} (m : Multiset ι) (f : ι → ℤ) (c : ℤ) :
    (m.map fun x ↦ f x + c).sum = (m.map f).sum + (m.card : ℤ) * c := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih => simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
      Nat.cast_add, Nat.cast_one, ih]; ring

private lemma symSum_intDustedCoreEmbed {N h : ℕ} (B : ℤ) (t : Fin N → ℤ)
    (v : Sym (ℤ ⊕ Fin N) h) :
    symSum h (v.map (intDustedCoreEmbed B t)) =
      (coreMultiset v).sum + B * (((coreMultiset v).card : ℤ) +
        B * (((dustMultiset v).map t).sum + B * ((dustMultiset v).card : ℤ))) := by
  rw [symSum_map_emb]
  have h1 : ((coreMultiset v).map (intDustedCoreEmbed B t ∘ Sum.inl)).sum =
      (coreMultiset v).sum + ((coreMultiset v).card : ℤ) * B := by
    change ((coreMultiset v).map fun a : ℤ ↦ a + B).sum = _
    rw [multiset_sum_add_const, Multiset.map_id']
  have h2 : ((dustMultiset v).map (intDustedCoreEmbed B t ∘ Sum.inr)).sum =
      ((dustMultiset v).map t).sum * B ^ 2 + ((dustMultiset v).card : ℤ) * B ^ 3 := by
    change ((dustMultiset v).map fun k : Fin N ↦ t k * B ^ 2 + B ^ 3).sum = _
    rw [multiset_sum_add_const]; congr 1
    have hmap : (dustMultiset v).map (fun k ↦ t k * B ^ 2) =
        ((dustMultiset v).map t).map (fun x : ℤ ↦ B ^ 2 * x) := by
      rw [Multiset.map_map]; exact Multiset.map_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hmap, Multiset.sum_map_mul_left, Multiset.map_id', mul_comm]
  rw [h1, h2]; ring

private lemma multiset_sum_nonneg_le {ι : Type*} (m : Multiset ι) (f : ι → ℤ) {M : ℤ}
    (h0 : ∀ x ∈ m, 0 ≤ f x) (hM : ∀ x ∈ m, f x ≤ M) :
    0 ≤ (m.map f).sum ∧ (m.map f).sum ≤ (m.card : ℤ) * M :=
  ⟨Multiset.sum_nonneg fun _ hy ↦ by obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy; exact h0 x hx,
    (Multiset.sum_le_card_nsmul _ _ fun _ hy ↦ by
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy; exact hM x hx).trans_eq
      (by rw [Multiset.card_map, nsmul_eq_mul])⟩

/-- When $A_0 \subseteq [0, M] \cap \mathbb{Z}$, $t_k \in [1, T]$ is a $B_h$ sequence, and
$B > \max\{h, hM, hT\}$, the base-$B$ map `intDustedCoreEmbed B t` is a valid dusted-core
embedding into $\mathbb{Z}$. -/
theorem isDustedCoreEmbedding_intDustedCoreEmbed {N h : ℕ} (hh : 2 ≤ h) {A₀ : Set ℤ}
    {M T B : ℤ} (hM0 : 0 ≤ M) (hA₀ : ∀ a ∈ A₀, 0 ≤ a ∧ a ≤ M)
    {t : Fin N → ℤ} (ht_inj : Function.Injective t) (ht_pos : ∀ k, (1 : ℤ) ≤ t k)
    (ht_le : ∀ k, t k ≤ T) (ht_sidon : Set.IsAddSidonOfOrder (Set.range t) h 1)
    (hBh : (h : ℤ) < B) (hBM : (h : ℤ) * M < B) (hBT : (h : ℤ) * T < B) :
    IsDustedCoreEmbedding N h A₀ (intDustedCoreEmbed B t) := by
  have hB2 : (2 : ℤ) < B := by omega
  have hMB : M < B := by linarith [mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ h) hM0]
  have hinj : Set.InjOn (intDustedCoreEmbed B t) (Sum.inl '' A₀ ∪ Sum.inr '' Set.univ) := by
    rintro (a₁ | k₁) hx₁ (a₂ | k₂) hx₂ heq
    · simp only [intDustedCoreEmbed_inl] at heq; exact congrArg Sum.inl (by omega)
    · simp only [intDustedCoreEmbed_inl, intDustedCoreEmbed_inr] at heq
      rcases hx₁ with ⟨a', ha', ha_eq⟩ | ⟨_, _, hk⟩
      · obtain rfl := Sum.inl.inj ha_eq
        nlinarith [(hA₀ a' ha').2, ht_pos k₂, show 2 * B < B ^ 2 by nlinarith,
          show 0 < B ^ 3 by positivity]
      · exact False.elim (Sum.inl_ne_inr hk.symm)
    · simp only [intDustedCoreEmbed_inl, intDustedCoreEmbed_inr] at heq
      rcases hx₂ with ⟨a', ha', ha_eq⟩ | ⟨_, _, hk⟩
      · obtain rfl := Sum.inl.inj ha_eq
        nlinarith [(hA₀ a' ha').2, ht_pos k₁, show 2 * B < B ^ 2 by nlinarith,
          show 0 < B ^ 3 by positivity]
      · exact False.elim (Sum.inl_ne_inr hk.symm)
    · simp only [intDustedCoreEmbed_inr] at heq
      exact congrArg Sum.inr (ht_inj (mul_right_cancel₀ (by positivity : B ^ 2 ≠ 0) (by linarith)))
  refine ⟨hinj, fun v₁ v₂ hv₁ hv₂ ↦ ⟨fun hsum ↦ ?_, fun ⟨hcard, hdust, hcsum⟩ ↦ ?_⟩⟩
  · rw [symSum_intDustedCoreEmbed, symSum_intDustedCoreEmbed] at hsum
    have hbounds (v : Sym (ℤ ⊕ Fin N) h) (hv : ∀ a ∈ coreMultiset v, a ∈ A₀) :
        (0 ≤ (coreMultiset v).sum ∧ (coreMultiset v).sum < B) ∧
        (0 ≤ ((coreMultiset v).card : ℤ) ∧ ((coreMultiset v).card : ℤ) < B) ∧
        (0 ≤ ((dustMultiset v).map t).sum ∧ ((dustMultiset v).map t).sum < B) := by
      have hc_le : ((coreMultiset v).card : ℤ) ≤ h := Int.ofNat_le.mpr (card_coreMultiset_le v)
      have hd_le : ((dustMultiset v).card : ℤ) ≤ h := by
        have := card_coreMultiset_add_card_dustMultiset v; omega
      have hcs := multiset_sum_nonneg_le (coreMultiset v) id
        (fun a ha ↦ (hA₀ a (hv a ha)).1) (fun a ha ↦ (hA₀ a (hv a ha)).2)
      rw [Multiset.map_id] at hcs
      have hds := multiset_sum_nonneg_le (dustMultiset v) t
        (fun k _ ↦ by linarith [ht_pos k]) (fun k _ ↦ ht_le k)
      refine ⟨⟨hcs.1, (hcs.2.trans (mul_le_mul_of_nonneg_right hc_le hM0)).trans_lt hBM⟩,
        ⟨Nat.cast_nonneg _, by omega⟩, ⟨hds.1, ?_⟩⟩
      by_cases hT0 : 0 ≤ T
      · exact (hds.2.trans (mul_le_mul_of_nonneg_right hd_le hT0)).trans_lt hBT
      · rcases Nat.eq_zero_or_pos (dustMultiset v).card with hd0 | hdpos
        · rw [Multiset.card_eq_zero.mp hd0]; simp; omega
        · obtain ⟨k₀, _⟩ := Multiset.card_pos_iff_exists_mem.mp hdpos
          linarith [ht_pos k₀, ht_le k₀]
    obtain ⟨hb₁0, hb₁1, hb₁2⟩ := hbounds v₁ hv₁; obtain ⟨hb₂0, hb₂1, hb₂2⟩ := hbounds v₂ hv₂
    obtain ⟨hd0, hq1⟩ := int_digit_step hb₁0.1 hb₁0.2 hb₂0.1 hb₂0.2 hsum
    obtain ⟨hd1, hq2⟩ := int_digit_step hb₁1.1 hb₁1.2 hb₂1.1 hb₂1.2 hq1
    obtain ⟨hd2, _⟩ := int_digit_step hb₁2.1 hb₁2.2 hb₂2.1 hb₂2.2 hq2
    refine ⟨Int.ofNat.inj hd1, ?_, hd0⟩
    have hd_card : (dustMultiset v₁).card = (dustMultiset v₂).card := by
      have := card_coreMultiset_add_card_dustMultiset v₁
      have := card_coreMultiset_add_card_dustMultiset v₂; have := Int.ofNat.inj hd1; omega
    rcases Nat.eq_zero_or_pos (dustMultiset v₁).card with hd_zero | hd_pos
    · exact (Multiset.card_eq_zero.mp hd_zero).trans
        (Multiset.card_eq_zero.mp (hd_card ▸ hd_zero)).symm
    · let m := (dustMultiset v₁).card
      have hsid_m := isAddSidonOfOrder_of_le hd_pos
        (by have := card_coreMultiset_add_card_dustMultiset v₁; omega) ht_sidon
      let u₁ : Sym ℤ m := ⟨(dustMultiset v₁).map t, by simp [m]⟩
      let u₂ : Sym ℤ m := ⟨(dustMultiset v₂).map t, by simp [m, hd_card]⟩
      have hu₁ : (∀ x ∈ u₁, x ∈ Set.range t) ∧ (u₁ : Multiset ℤ).sum =
          ((dustMultiset v₁).map t).sum :=
        ⟨fun _ hx ↦ by obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hx; exact ⟨k, rfl⟩, rfl⟩
      have hu₂ : (∀ x ∈ u₂, x ∈ Set.range t) ∧ (u₂ : Multiset ℤ).sum =
          ((dustMultiset v₁).map t).sum :=
        ⟨fun _ hx ↦ by obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hx; exact ⟨k, rfl⟩, hd2.symm⟩
      have hcard_pair := hsid_m ((dustMultiset v₁).map t).sum {u₁, u₂} fun u hu ↦
        (Finset.mem_insert.mp hu).elim (· ▸ hu₁) fun hu' ↦ (Finset.mem_singleton.mp hu') ▸ hu₂
      exact Multiset.map_injective ht_inj (congrArg Sym.toMultiset
        (by by_contra hune; have := Finset.card_pair hune; omega : u₁ = u₂))
  · rw [symSum_intDustedCoreEmbed, symSum_intDustedCoreEmbed, hcard, hdust, hcsum]

end IntegerDustedCore

/-! ### Off-Diagonal Dilution Limit and Extremal Stability Floor -/

section DilutionLimit

private lemma realPowerSum_eq_realRenyiMoment (r : ℝ) {X : Type*} (p : PMF X) :
    realPowerSum r p = realRenyiMoment r p := by
  rw [realPowerSum_def, realRenyiMoment_def, powerSum_def, renyiMoment_def]

private lemma clamp_Ioo {q_raw : ℕ → ℝ} (hlim : Filter.Tendsto q_raw Filter.atTop (nhds 0))
    (hev : ∀ᶠ N in Filter.atTop, 0 < q_raw N ∧ q_raw N < 1) :
    ∃ (q : ℕ → ℝ), (∀ N, 0 < q N) ∧ (∀ N, q N < 1) ∧ q =ᶠ[Filter.atTop] q_raw ∧
      Filter.Tendsto q Filter.atTop (nhds 0) := by
  let q : ℕ → ℝ := fun N ↦ if 0 < q_raw N ∧ q_raw N < 1 then q_raw N else 1 / 2
  have heq : q =ᶠ[Filter.atTop] q_raw :=
    hev.mono fun _ hN ↦ ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hN)
  exact ⟨q, fun N ↦ by dsimp only [q]; split_ifs with h <;> [exact h.1; norm_num],
    fun N ↦ by dsimp only [q]; split_ifs with h <;> [exact h.2; norm_num], heq,
    hlim.congr' heq.symm⟩

private lemma continuous_binEntropy : Continuous Real.binEntropy := by
  rw [funext Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  exact Real.continuous_negMulLog.add
    (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))

private lemma exists_dilution_weights {D α β : ℝ} (hD : 0 < D) (hα0 : 0 < α) (hα1 : α < 1)
    (hαβ : α < β) {G₀ : Type*} (A₀ : Finset G₀) (ρ : PMF G₀)
    (hρ : ρ.support ⊆ (A₀ : Set G₀)) (hHρ : renyiEntropy β ρ < ENNReal.ofReal D) :
    ∃ (q : ℕ → ℝ) (hq0 : ∀ N, 0 < q N) (hq1 : ∀ N, q N < 1),
      Filter.Tendsto q Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun N ↦ dustInflation α N (q N)) Filter.atTop Filter.atTop ∧
      ∀ᶠ N in Filter.atTop, ∀ (hN : 1 ≤ N) (G : Type*) (emb : G₀ ⊕ Fin N → G),
        Set.InjOn emb (Sum.inl '' (A₀ : Set G₀) ∪ Sum.inr '' Set.univ) →
        renyiEntropy β ((dustedCoreBasePMF ρ hN (hq0 N).le (hq1 N).le).map emb) ≤
          ENNReal.ofReal D := by
  have hβ0 : 0 < β := hα0.trans hαβ
  have hρ_fin : ρ.support.Finite := A₀.finite_toSet.subset hρ
  rcases lt_trichotomy β 1 with hβ1 | rfl | hβ1
  · have hmom_top := renyiMoment_ne_top_of_finite hρ_fin hβ0
    obtain ⟨hEρ, _⟩ := renyiEntropy_eq_ofReal_of_ne_one ρ hβ0 hβ1.ne hmom_top
    rw [hEρ, ENNReal.ofReal_lt_ofReal_iff hD, ← realRenyiMoment_def,
      ← realPowerSum_eq_realRenyiMoment] at hHρ
    let mρ : ℝ := realPowerSum β ρ
    have hmρ_pos : 0 < mρ := by
      dsimp only [mρ]; rw [realPowerSum_eq_realRenyiMoment, realRenyiMoment_def]
      exact ENNReal.toReal_pos (renyiMoment_pos ρ).ne' hmom_top
    have hlog_lt : Real.log mρ < (1 - β) * D := by
      have hm := mul_lt_mul_of_pos_left hHρ (sub_pos.mpr hβ1)
      rwa [← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hβ1).ne', one_mul] at hm
    let η : ℝ := Real.exp ((1 - β) * D) - mρ
    have hη_pos : 0 < η := sub_pos.mpr ((Real.log_lt_iff_lt_exp hmρ_pos).mp hlog_lt)
    let q_raw : ℕ → ℝ := fun N ↦ η ^ (1 / β) * (N : ℝ) ^ (-(1 - β) / β)
    have hq_raw_lim : Filter.Tendsto q_raw Filter.atTop (nhds 0) := by
      have hneg : (fun N : ℕ ↦ (N : ℝ) ^ (-(1 - β) / β)) =
          fun N : ℕ ↦ (N : ℝ) ^ (-((1 - β) / β)) := funext fun _ ↦ by rw [neg_div]
      dsimp only [q_raw]; rw [show (0 : ℝ) = η ^ (1 / β) * 0 by ring]
      exact Filter.Tendsto.const_mul (η ^ (1 / β)) (hneg ▸
        (tendsto_rpow_neg_atTop (div_pos (sub_pos.mpr hβ1) hβ0)).comp tendsto_natCast_atTop_atTop)
    have hq_raw_ev : ∀ᶠ N in Filter.atTop, 0 < q_raw N ∧ q_raw N < 1 := by
      filter_upwards [Filter.eventually_ge_atTop 1,
        hq_raw_lim.eventually (gt_mem_nhds zero_lt_one)] with N hN1 hlt1
      exact ⟨mul_pos (Real.rpow_pos_of_pos hη_pos _)
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN1) _), hlt1⟩
    obtain ⟨q, hq0, hq1, hq_eq_ev, hq_lim⟩ := clamp_Ioo hq_raw_lim hq_raw_ev
    have hΨ_lim : Filter.Tendsto (fun N ↦ dustInflation α N (q N)) Filter.atTop Filter.atTop := by
      refine (Filter.Tendsto.const_mul_atTop (Real.rpow_pos_of_pos hη_pos (α / β))
        ((tendsto_rpow_atTop (sub_pos.mpr ((div_lt_one hβ0).mpr hαβ))).comp
          tendsto_natCast_atTop_atTop)).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1, hq_eq_ev] with N hN1 hqN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      rw [dustInflation_def, hqN]; dsimp only [q_raw]
      rw [Real.mul_rpow (Real.rpow_nonneg hη_pos.le _) (Real.rpow_nonneg hNpos.le _),
        ← Real.rpow_mul hη_pos.le, ← Real.rpow_mul hNpos.le, one_div_mul_eq_div,
        ← mul_assoc, mul_comm ((N : ℝ) ^ (1 - α)), mul_assoc, ← Real.rpow_add hNpos]
      exact congrArg (fun t : ℝ ↦ η ^ (α / β) * (N : ℝ) ^ t) (by field_simp [hβ0.ne']; ring)
    refine ⟨q, hq0, hq1, hq_lim, hΨ_lim, hq_eq_ev.mono fun N hqN hN G emb hinj ↦ ?_⟩
    let X := (dustedCoreBasePMF ρ hN (hq0 N).le (hq1 N).le).map emb
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hmomX_top := renyiMoment_ne_top_of_finite (by rw [PMF.support_map]; exact
      (support_finite_dustedCoreBasePMF hρ hN (hq0 N).le (hq1 N).le).image emb) hβ0
    have hterm1 : (1 - q N) ^ β * mρ ≤ mρ := mul_le_of_le_one_left hmρ_pos.le
      (Real.rpow_le_one (sub_nonneg.mpr (hq1 N).le) (by linarith [hq0 N]) hβ0.le)
    have hterm2 : (N : ℝ) ^ (1 - β) * (q N) ^ β = η := by
      rw [hqN]; dsimp only [q_raw]
      rw [Real.mul_rpow (Real.rpow_nonneg hη_pos.le _) (Real.rpow_nonneg hNpos.le _),
        ← Real.rpow_mul hη_pos.le, ← Real.rpow_mul hNpos.le, one_div_mul_cancel hβ0.ne',
        div_mul_cancel₀ _ hβ0.ne', Real.rpow_one, mul_comm _ (η * _), mul_assoc,
        ← Real.rpow_add hNpos, neg_add_cancel, Real.rpow_zero, mul_one]
    have hPX_le : realRenyiMoment β X ≤ Real.exp ((1 - β) * D) := by
      rw [← realPowerSum_eq_realRenyiMoment,
        realPowerSum_of_injOn hρ hρ_fin hN (hq0 N).le (hq1 N).le hinj hβ0, hterm2]
      linarith [show mρ + η = Real.exp ((1 - β) * D) by dsimp only [η]; ring]
    obtain ⟨hEX, _⟩ := renyiEntropy_eq_ofReal_of_ne_one X hβ0 hβ1.ne hmomX_top
    rw [hEX, ← realRenyiMoment_def]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
      (Real.log_le_log (ENNReal.toReal_pos (renyiMoment_pos X).ne' hmomX_top) hPX_le)
      (inv_nonneg.mpr (sub_nonneg.mpr hβ1.le))).trans_eq
      (by rw [Real.log_exp, inv_mul_cancel_left₀ (sub_pos.mpr hβ1).ne']))
  · rw [renyiEntropy_one] at hHρ
    have hHρ_top := pmfShannonEntropy_ne_top_of_finite hρ_fin
    let H₀ : ℝ := (InformationTheory.pmfShannonEntropy ρ).toReal
    let c : ℝ := (D - H₀) / 2
    have hc_pos : 0 < c := half_pos (sub_pos.mpr
      ((ENNReal.ofReal_lt_ofReal_iff hD).mp ((ENNReal.ofReal_toReal hHρ_top).symm ▸ hHρ)))
    let q_raw : ℕ → ℝ := fun N ↦ c / Real.log (N : ℝ)
    have hlog_lim := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hq_raw_lim : Filter.Tendsto q_raw Filter.atTop (nhds 0) := by
      simpa [q_raw, div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.comp hlog_lim).const_mul c
    have hq_raw_ev : ∀ᶠ N in Filter.atTop, 0 < q_raw N ∧ q_raw N < 1 := by
      filter_upwards [hlog_lim.eventually (Filter.eventually_gt_atTop 0),
        hq_raw_lim.eventually (gt_mem_nhds zero_lt_one)] with N hlog0 hlt1
      exact ⟨div_pos hc_pos hlog0, hlt1⟩
    obtain ⟨q, hq0, hq1, hq_eq_ev, hq_lim⟩ := clamp_Ioo hq_raw_lim hq_raw_ev
    have hΨ_lim : Filter.Tendsto (fun N ↦ dustInflation α N (q N)) Filter.atTop Filter.atTop := by
      let δ : ℝ := (1 - α) / (2 * α)
      have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hα1) (mul_pos zero_lt_two hα0)
      refine tendsto_atTop_mono' _ ?_
        (Filter.Tendsto.const_mul_atTop (Real.rpow_pos_of_pos (mul_pos hc_pos hδ_pos) α)
          ((tendsto_rpow_atTop (half_pos (sub_pos.mpr hα1))).comp tendsto_natCast_atTop_atTop))
      filter_upwards [Filter.eventually_ge_atTop 3,
        hlog_lim.eventually (Filter.eventually_gt_atTop 0), hq_eq_ev] with N hN3 hlog_pos hqN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hlog_le : Real.log (N : ℝ) ≤ δ⁻¹ * (N : ℝ) ^ δ := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos δ)
        rw [Real.log_rpow hNpos] at h1
        exact (inv_mul_cancel_left₀ hδ_pos.ne' (Real.log N)).symm.trans_le
          (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hδ_pos.le))
      have hq_ge : c * δ * (N : ℝ) ^ (-δ) ≤ q N := by
        rw [hqN, Real.rpow_neg hNpos.le]
        exact (by field_simp [hδ_pos.ne'] :
            c * δ * ((N : ℝ) ^ δ)⁻¹ = c / (δ⁻¹ * (N : ℝ) ^ δ)).trans_le
          (div_le_div_of_nonneg_left hc_pos.le hlog_pos hlog_le)
      have hprod_eq : (N : ℝ) ^ (1 - α) * (c * δ * (N : ℝ) ^ (-δ)) ^ α =
          (c * δ) ^ α * (N : ℝ) ^ ((1 - α) / 2) := by
        rw [Real.mul_rpow (mul_nonneg hc_pos.le hδ_pos.le) (Real.rpow_nonneg hNpos.le _),
          ← Real.rpow_mul hNpos.le, ← mul_assoc, mul_comm ((N : ℝ) ^ (1 - α)), mul_assoc,
          ← Real.rpow_add hNpos]
        exact congrArg (fun t : ℝ ↦ (c * δ) ^ α * (N : ℝ) ^ t)
          (by dsimp only [δ]; field_simp [hα0.ne']; ring)
      dsimp only [Function.comp_apply]; rw [dustInflation_def, ← hprod_eq]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hq_ge hα0.le) (Real.rpow_nonneg hNpos.le _)
    have hbin_lim : Filter.Tendsto (fun N ↦ Real.binEntropy (q N)) Filter.atTop (nhds 0) :=
      (show Real.binEntropy 0 = 0 by simp [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]) ▸
        (continuous_binEntropy.tendsto 0).comp hq_lim
    refine ⟨q, hq0, hq1, hq_lim, hΨ_lim, ?_⟩
    filter_upwards [hq_eq_ev, hlog_lim.eventually (Filter.eventually_gt_atTop 0),
      hbin_lim.eventually (gt_mem_nhds hc_pos)] with N hqN hlog_pos hbin_lt hN G emb hinj
    let X := (dustedCoreBasePMF ρ hN (hq0 N).le (hq1 N).le).map emb
    have hHX_top := pmfShannonEntropy_ne_top_of_finite (by rw [PMF.support_map]; exact
      (support_finite_dustedCoreBasePMF hρ hN (hq0 N).le (hq1 N).le).image emb)
    have h1qH : (1 - q N) * H₀ ≤ H₀ :=
      mul_le_of_le_one_left ENNReal.toReal_nonneg (by linarith [hq0 N])
    rw [renyiEntropy_one, ← ENNReal.ofReal_toReal hHX_top]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [pmfShannonEntropy_of_injOn hρ hρ_fin hN (hq0 N) (hq1 N) hinj,
      show q N * Real.log (N : ℝ) = c by rw [hqN]; exact div_mul_cancel₀ c hlog_pos.ne']
    dsimp only [c] at hbin_lt ⊢; linarith
  · have hmom_top := renyiMoment_ne_top_of_finite hρ_fin hβ0
    obtain ⟨hEρ, _⟩ := renyiEntropy_eq_ofReal_of_ne_one ρ hβ0 hβ1.ne' hmom_top
    rw [hEρ, ENNReal.ofReal_lt_ofReal_iff hD, ← realRenyiMoment_def,
      ← realPowerSum_eq_realRenyiMoment] at hHρ
    let mρ : ℝ := realPowerSum β ρ
    have hmρ_pos : 0 < mρ := by
      dsimp only [mρ]; rw [realPowerSum_eq_realRenyiMoment, realRenyiMoment_def]
      exact ENNReal.toReal_pos (renyiMoment_pos ρ).ne' hmom_top
    have hlog_gt : (1 - β) * D < Real.log mρ := by
      have hm := mul_lt_mul_of_neg_left hHρ (sub_neg.mpr hβ1)
      rwa [← mul_assoc, mul_inv_cancel₀ (sub_neg.mpr hβ1).ne, one_mul] at hm
    let r : ℝ := (Real.exp ((1 - β) * D) / mρ) ^ (1 / β)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos (Real.exp_pos _) hmρ_pos) _
    have hr_lt1 : r < 1 := (Real.rpow_lt_rpow (div_nonneg (Real.exp_pos _).le hmρ_pos.le)
      ((div_lt_one hmρ_pos).mpr ((Real.lt_log_iff_exp_lt hmρ_pos).mp hlog_gt))
      (one_div_pos.mpr hβ0)).trans_eq (Real.one_rpow _)
    let q₀ : ℝ := 1 - r
    have hq₀_pos : 0 < q₀ := sub_pos.mpr hr_lt1
    have hq₀_lt1 : q₀ < 1 := sub_lt_self 1 hr_pos
    have hq₀_eq : (1 - q₀) ^ β * mρ = Real.exp ((1 - β) * D) := by
      rw [show 1 - q₀ = r by dsimp only [q₀]; ring]; dsimp only [r]
      rw [← Real.rpow_mul (div_nonneg (Real.exp_pos _).le hmρ_pos.le),
        one_div_mul_cancel hβ0.ne', Real.rpow_one, div_mul_cancel₀ _ hmρ_pos.ne']
    let θ : ℝ := (1 - α) / (2 * α)
    have hpow_lim : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-θ)) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (div_pos (sub_pos.mpr hα1) (mul_pos zero_lt_two hα0))).comp
        tendsto_natCast_atTop_atTop
    let q_raw : ℕ → ℝ := fun N ↦ min q₀ ((N : ℝ) ^ (-θ))
    have hq_raw_lim : Filter.Tendsto q_raw Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_lim
        (Filter.Eventually.of_forall fun N ↦ le_min hq₀_pos.le
          (Real.rpow_nonneg (Nat.cast_nonneg N) _))
        (Filter.Eventually.of_forall fun _ ↦ min_le_right _ _)
    have hq_raw_ev : ∀ᶠ N in Filter.atTop, 0 < q_raw N ∧ q_raw N < 1 :=
      (Filter.eventually_ge_atTop 1).mono fun N hN1 ↦
        ⟨lt_min hq₀_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN1) _),
          (min_le_left _ _).trans_lt hq₀_lt1⟩
    obtain ⟨q, hq0, hq1, hq_eq_ev, hq_lim⟩ := clamp_Ioo hq_raw_lim hq_raw_ev
    have hΨ_lim : Filter.Tendsto (fun N ↦ dustInflation α N (q N)) Filter.atTop Filter.atTop := by
      refine ((tendsto_rpow_atTop (half_pos (sub_pos.mpr hα1))).comp
        tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1, hq_eq_ev,
        hpow_lim.eventually (gt_mem_nhds hq₀_pos)] with N hN1 hqN hlt_q₀
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      rw [dustInflation_def, hqN]
      change (N : ℝ) ^ ((1 - α) / 2) = (N : ℝ) ^ (1 - α) * (min q₀ ((N : ℝ) ^ (-θ))) ^ α
      rw [min_eq_right hlt_q₀.le, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
      exact congrArg (fun t : ℝ ↦ (N : ℝ) ^ t) (by dsimp only [θ]; field_simp [hα0.ne']; ring)
    refine ⟨q, hq0, hq1, hq_lim, hΨ_lim, hq_eq_ev.mono fun N hqN hN G emb hinj ↦ ?_⟩
    let X := (dustedCoreBasePMF ρ hN (hq0 N).le (hq1 N).le).map emb
    have hmomX_top := renyiMoment_ne_top_of_finite (by rw [PMF.support_map]; exact
      (support_finite_dustedCoreBasePMF hρ hN (hq0 N).le (hq1 N).le).image emb) hβ0
    have hq_le_q₀ : q N ≤ q₀ := by rw [hqN]; exact min_le_left _ _
    have hPX_ge : Real.exp ((1 - β) * D) ≤ realRenyiMoment β X := by
      rw [← realPowerSum_eq_realRenyiMoment,
        realPowerSum_of_injOn hρ hρ_fin hN (hq0 N).le (hq1 N).le hinj hβ0, ← hq₀_eq]
      have h1 := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (sub_nonneg.mpr hq₀_lt1.le) (sub_le_sub_left hq_le_q₀ 1) hβ0.le)
        hmρ_pos.le
      have h2 := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) (1 - β))
        (Real.rpow_nonneg (hq0 N).le β)
      linarith
    obtain ⟨hEX, _⟩ := renyiEntropy_eq_ofReal_of_ne_one X hβ0 hβ1.ne' hmomX_top
    rw [hEX, ← realRenyiMoment_def]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonpos_left
      (Real.log_le_log (Real.exp_pos _) hPX_ge) (inv_nonpos.mpr (sub_nonpos.mpr hβ1.le))).trans_eq
      (by rw [Real.log_exp, inv_mul_cancel_left₀ (sub_neg.mpr hβ1).ne]))

/-- Off-diagonal dilution limit: for $h \ge 2$, $g \ge 1$, $D > 0$, $0 < \alpha < 1$,
$\beta > \alpha$, and any finitely supported core distribution $\rho$ on $A_0 \subseteq G_0$
with $H_\beta(\rho) < D$, there exists a dust mass schedule $q(N) \in (0, 1)$ with $q(N) \to 0$
and $\Psi(N) \to \infty$ such that along any family of dusted-core embeddings into abelian groups
$G_N$, eventually $H_\beta(X_N) \le D$, while $\Delta^{[g]}_{\alpha,h}(X_N) \to 0$ and
$\delta_{h,g}(X_N) \to 1 - \mu_g(\rho)$. -/
theorem exists_dilution_seq {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g) {D α β : ℝ}
    (hD : 0 < D) (hα0 : 0 < α) (hα1 : α < 1) (hαβ : α < β)
    {G₀ : Type*} [AddCommGroup G₀] (A₀ : Finset G₀) (ρ : PMF G₀)
    (hρ : ρ.support ⊆ (A₀ : Set G₀)) (hHρ : renyiEntropy β ρ < ENNReal.ofReal D) :
    ∃ (q : ℕ → ℝ) (hq0 : ∀ N, 0 < q N) (hq1 : ∀ N, q N < 1),
      Filter.Tendsto q Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun N ↦ dustInflation α N (q N)) Filter.atTop Filter.atTop ∧
      ∀ {G : ℕ → Type*} [∀ N, AddCommGroup (G N)] (emb : ∀ N, G₀ ⊕ Fin N → G N),
        (∀ N, 1 ≤ N → IsDustedCoreEmbedding N h (A₀ : Set G₀) (emb N)) →
        let X : ∀ N, PMF (G N) := fun N ↦
          if hN : 1 ≤ N then (dustedCoreBasePMF ρ hN (hq0 N).le (hq1 N).le).map (emb N)
          else PMF.pure 0
        (∀ N, RenyiDeficitWellDefined α h (X N)) ∧
          (∀ᶠ N in Filter.atTop, renyiEntropy β (X N) ≤ ENNReal.ofReal D) ∧
          Filter.Tendsto (fun N ↦ listSidonDeficit g α h (X N)) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun N ↦ sidonDeletionCost g h (X N)) Filter.atTop
            (nhds (1 - maxSidonMass g h A₀ ρ)) := by
  obtain ⟨q, hq0, hq1, hq_lim, hΨ_lim, hbud_ev⟩ :=
    exists_dilution_weights hD hα0 hα1 hαβ A₀ ρ hρ hHρ
  refine ⟨q, hq0, hq1, hq_lim, hΨ_lim, fun {G} _ emb hemb ↦ ?_⟩
  let X : ∀ N, PMF (G N) := fun N ↦
    if hN : 1 ≤ N then (dustedCoreBasePMF ρ hN (hq0 N).le (hq1 N).le).map (emb N) else PMF.pure 0
  have hX_pos {N : ℕ} (hN : 1 ≤ N) :
      X N = (dustedCoreBasePMF ρ hN (hq0 N).le (hq1 N).le).map (emb N) := by
    dsimp only [X]; split_ifs; rfl
  have hwd (N : ℕ) : RenyiDeficitWellDefined α h (X N) := by
    by_cases hN : 1 ≤ N
    · rw [hX_pos hN]; exact renyiDeficitWellDefined_dustedCore_map hρ hN (hq0 N).le (hq1 N).le _ hα0
    · dsimp only [X]; split_ifs; refine renyiDeficitWellDefined_of_support_finite ?_ h hα0
      rw [PMF.support_pure]; exact Set.finite_singleton 0
  have hbud : ∀ᶠ N in Filter.atTop, renyiEntropy β (X N) ≤ ENNReal.ofReal D := by
    filter_upwards [Filter.eventually_ge_atTop 1, hbud_ev] with N hN hb
    rw [hX_pos hN]; exact hb hN (G N) (emb N) (hemb N hN).1
  have hdef_lim : Filter.Tendsto (fun N ↦ listSidonDeficit g α h (X N)) Filter.atTop (nhds 0) := by
    obtain ⟨Ψ₀, _, C'', _, hbound⟩ := listSidonDeficit_of_isDustedCoreEmbedding_le hρ hh hg hα0 hα1
    have hupper_lim : Filter.Tendsto (fun N ↦ C'' * (dustInflation α N (q N))⁻¹ ^ 2)
        Filter.atTop (nhds 0) := by
      have h0 := ((tendsto_inv_atTop_zero.comp hΨ_lim).pow 2).const_mul C''
      rwa [zero_pow two_ne_zero, mul_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
    · refine Filter.Eventually.of_forall fun N ↦ ?_
      rw [listSidonDeficit_def, listDeficit_def]
      exact le_csInf ⟨_, fun _ ↦ ⟨0, hg⟩, rfl⟩ fun _ ⟨_, hr⟩ ↦
        hr ▸ renyiDeficit_nonneg hα0 _ (X N) (hwd N)
    · filter_upwards [Filter.eventually_ge_atTop (2 * h),
        hΨ_lim.eventually (Filter.eventually_ge_atTop Ψ₀)] with N hNh hΨN
      have hN : 1 ≤ N := by omega
      rw [hX_pos hN]
      have hb := hbound (G := G N) hNh (hq0 N) (hq1 N) (hemb N hN) hΨN
      exact hb.1.trans hb.2
  have hcost_lim : Filter.Tendsto (fun N ↦ sidonDeletionCost g h (X N)) Filter.atTop
      (nhds (1 - maxSidonMass g h A₀ ρ)) := by
    refine (show Filter.Tendsto (fun N ↦ (1 - q N) * (1 - maxSidonMass g h A₀ ρ)) Filter.atTop
        (nhds (1 - maxSidonMass g h A₀ ρ)) by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hq_lim).mul_const _).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [hX_pos hN]
    exact (sidonDeletionCost_of_isDustedCoreEmbedding hg hρ hN (hq0 N) (hq1 N) (hemb N hN)).symm
  exact ⟨hwd, hbud, hdef_lim, hcost_lim⟩

/-- Extremal stability lower bound from dilution over general abelian groups: if $H_\beta(\rho) < D$
for $0 < \alpha < 1$ and $\beta > \alpha$, then $\Phi^{[g]}_{\alpha,\beta,D,h}(C) \ge 1 -
\mu_g(\rho)$ for every $C > 0$. -/
theorem one_sub_maxSidonMass_le_extremalListStability {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {D α β : ℝ} (hD : 0 < D) (hα0 : 0 < α) (hα1 : α < 1) (hαβ : α < β)
    {G₀ : Type*} [AddCommGroup G₀] (A₀ : Finset G₀) (ρ : PMF G₀)
    (hρ : ρ.support ⊆ (A₀ : Set G₀)) (hHρ : renyiEntropy β ρ < ENNReal.ofReal D)
    {C : ℝ} (hC : 0 < C) :
    1 - maxSidonMass g h A₀ ρ ≤ extremalListStability g α β D h C := by
  obtain ⟨_, _, _, _, _, hseq⟩ := exists_dilution_seq hh hg hD hα0 hα1 hαβ A₀ ρ hρ hHρ
  obtain ⟨hwd, hbud, hdef_lim, hcost_lim⟩ := hseq
    (fun N ↦ dustedCoreEmbed G₀ ((h : ℤ) + 1) (powAddSidon h N)) fun N _ ↦
      isDustedCoreEmbedding_dustedCoreEmbed_finset A₀ hh (by omega)
        (strictMono_powAddSidon (by omega) N).injective (one_le_powAddSidon h N)
        (isAddSidonOfOrder_powAddSidon (by omega) N)
  refine le_of_tendsto hcost_lim ?_
  filter_upwards [hbud, hdef_lim.eventually (gt_mem_nhds hC)] with N hbudN hdefN
  exact sidonDeletionCost_le_extremalListStability (hwd N) hdefN.le hbudN

/-- Integer extremal stability lower bound from base-$B$ dilution: if $A_0 \subseteq [0, M] \cap
\mathbb{Z}$ and $H_\beta(\rho) < D$ for $0 < \alpha < 1$ and $\beta > \alpha$, then
$\Phi^{\mathbb{Z},[g]}_{\alpha,\beta,D,h}(C) \ge 1 - \mu_g(\rho)$ for every $C > 0$. -/
theorem one_sub_maxSidonMass_le_extremalListStabilityZ {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {D α β : ℝ} (hD : 0 < D) (hα0 : 0 < α) (hα1 : α < 1) (hαβ : α < β)
    (A₀ : Finset ℤ) {M : ℤ} (hM0 : 0 ≤ M) (hA₀ : ∀ a ∈ A₀, 0 ≤ a ∧ a ≤ M) (ρ : PMF ℤ)
    (hρ : ρ.support ⊆ (A₀ : Set ℤ)) (hHρ : renyiEntropy β ρ < ENNReal.ofReal D)
    {C : ℝ} (hC : 0 < C) :
    1 - maxSidonMass g h A₀ ρ ≤ extremalListStabilityZ g α β D h C := by
  obtain ⟨_, _, _, _, _, hseq⟩ := exists_dilution_seq hh hg hD hα0 hα1 hαβ A₀ ρ hρ hHρ
  let T : ℕ → ℤ := fun N ↦ ((h + 1 : ℕ) : ℤ) ^ N
  let B : ℕ → ℤ := fun N ↦ (h : ℤ) * M + (h : ℤ) * T N + 1
  have hemb (N : ℕ) (_ : 1 ≤ N) :
      IsDustedCoreEmbedding N h (A₀ : Set ℤ) (intDustedCoreEmbed (B N) (powAddSidon h N)) := by
    have hT1 : (1 : ℤ) ≤ T N := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ h + 1))
    have ht_le (k : Fin N) : powAddSidon h N k ≤ T N := by
      rw [powAddSidon_def]
      exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ h + 1)) k.isLt.le
    refine isDustedCoreEmbedding_intDustedCoreEmbed hh hM0
      (fun a ha ↦ hA₀ a (Finset.mem_coe.mp ha))
      (strictMono_powAddSidon (by omega) N).injective (one_le_powAddSidon h N) ht_le
      (isAddSidonOfOrder_powAddSidon (by omega) N) ?_ ?_ ?_ <;> (dsimp only [B]; nlinarith)
  obtain ⟨hwd, hbud, hdef_lim, hcost_lim⟩ := hseq (G := fun _ ↦ ℤ) _ hemb
  refine le_of_tendsto hcost_lim ?_
  filter_upwards [hbud, hdef_lim.eventually (gt_mem_nhds hC)] with N hbudN hdefN
  rw [extremalListStabilityZ_def]
  exact le_csSup ⟨1, fun _ ⟨p', _, _, _, hr⟩ ↦ hr ▸ deletionCostOn_le_one _ _ p'⟩
    ⟨_, hwd N, hdefN.le, hbudN, rfl⟩

end DilutionLimit

/-! ### Off-Diagonal Instability Over $\mathbb{Z}$ and Exact Floor Over Abelian Groups -/

section OffDiagonalCorollaries

/-- Uniform positive instability floor over $\mathbb{Z}$ off the range: for $h \ge 2$, $g \ge 1$,
$D > 0$, $0 < \alpha < 1$, and $\beta > \alpha$, there exists $c > 0$ such that
$\Phi^{\mathbb{Z},[g]}_{\alpha,\beta,D,h}(C) \ge c$ for every $C > 0$. -/
theorem exists_pos_le_extremalListStabilityZ_of_lt_one {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {D α β : ℝ} (hD : 0 < D) (hα0 : 0 < α) (hα1 : α < 1) (hαβ : α < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ C : ℝ, 0 < C → c ≤ extremalListStabilityZ g α β D h C := by
  have hβ0 : 0 < β := hα0.trans hαβ
  obtain ⟨i, hnot_sidon⟩ := Int.exists_not_isAddSidonOfOrder_boseChowlaSeq hh hg
  let F : Finset ℤ := Int.boseChowlaSeq h i
  obtain ⟨M, _, hFIcc⟩ := Int.mem_boseChowlaSeq_Icc hh i
  have hF_card2 : 2 ≤ F.card := by
    by_contra! hlt
    exact hnot_sidon ((show (F : Set ℤ).Subsingleton from fun x hx y hy ↦
      Finset.card_le_one.mp (by omega) x (Finset.mem_coe.mp hx)
        y (Finset.mem_coe.mp hy)).isAddSidonOfOrder hg)
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  let k : ℕ := F.card - 1
  have hk1 : 1 ≤ k := by omega
  let e : Fin k ≃ { x // x ∈ F.erase a₀ } :=
    ((F.erase a₀).equivFinOfCardEq (Finset.card_erase_of_mem ha₀)).symm
  let embF : ℤ ⊕ Fin k → ℤ := Sum.elim id fun j ↦ (e j).1
  have hinjF : Set.InjOn embF (Sum.inl '' ({a₀} : Set ℤ) ∪ Sum.inr '' Set.univ) := by
    rintro (x₁ | j₁) hx₁ (x₂ | j₂) hx₂ heq
    · exact congrArg Sum.inl heq
    · rcases hx₁ with ⟨_, hx1, hsum1⟩ | ⟨_, _, hk⟩
      · rw [Set.mem_singleton_iff.mp hx1] at hsum1; obtain rfl := Sum.inl.inj hsum1
        exact False.elim ((Finset.mem_erase.mp (e j₂).2).1 heq.symm)
      · exact False.elim (Sum.inl_ne_inr hk.symm)
    · rcases hx₂ with ⟨_, hx2, hsum2⟩ | ⟨_, _, hk⟩
      · rw [Set.mem_singleton_iff.mp hx2] at hsum2; obtain rfl := Sum.inl.inj hsum2
        exact False.elim ((Finset.mem_erase.mp (e j₁).2).1 heq)
      · exact False.elim (Sum.inl_ne_inr hk.symm)
    · exact congrArg Sum.inr (e.injective (Subtype.ext heq))
  let qSeq : ℕ → ℝ := fun m ↦ ((m : ℝ) + 2)⁻¹
  have hq0 (m : ℕ) : 0 < qSeq m := inv_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hq_half (m : ℕ) : qSeq m ≤ 1 / 2 := by
    dsimp only [qSeq]; rw [one_div]
    exact inv_anti₀ zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hq1 (m : ℕ) : qSeq m < 1 := (hq_half m).trans_lt (by norm_num)
  have hq_lim : Filter.Tendsto qSeq Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  let ρSeq : ℕ → PMF ℤ := fun m ↦
    (dustedCoreBasePMF (PMF.pure a₀) hk1 (hq0 m).le (hq1 m).le).map embF
  have hρ_supp (m : ℕ) : (ρSeq m).support ⊆ (F : Set ℤ) := by
    rw [PMF.support_map]
    rintro _ ⟨z, hz, rfl⟩
    rcases support_dustedCoreBasePMF_subset (PMF.pure a₀)
      (by rw [PMF.support_pure]) hk1 (hq0 m).le (hq1 m).le hz with ⟨x, hx, rfl⟩ | ⟨j, _, rfl⟩
    · rw [Set.mem_singleton_iff.mp hx]; exact ha₀
    · exact Finset.mem_of_mem_erase (e j).2
  have hH_ev : ∃ m, renyiEntropy β (ρSeq m) < ENNReal.ofReal D := by
    have hpure_supp : (PMF.pure a₀).support ⊆ ({a₀} : Set ℤ) := by rw [PMF.support_pure]
    have hpure_fin : (PMF.pure a₀).support.Finite := by
      rw [PMF.support_pure]; exact Set.finite_singleton a₀
    by_cases h1 : β = 1
    · subst h1
      have hbin := (show Real.binEntropy 0 = 0 by
        simp [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]) ▸
        (continuous_binEntropy.tendsto 0).comp hq_lim
      have hlim : Filter.Tendsto
          (fun m ↦ Real.binEntropy (qSeq m) + qSeq m * Real.log k) Filter.atTop (nhds 0) := by
        simpa using hbin.add (hq_lim.mul_const (Real.log k))
      obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hD)).exists
      refine ⟨m, ?_⟩
      have htop := pmfShannonEntropy_ne_top_of_finite (F.finite_toSet.subset (hρ_supp m))
      rw [renyiEntropy_one, ← ENNReal.ofReal_toReal htop, ENNReal.ofReal_lt_ofReal_iff hD,
        pmfShannonEntropy_of_injOn hpure_supp hpure_fin hk1 (hq0 m) (hq1 m) hinjF,
        InformationTheory.pmfShannonEntropy_pure, ENNReal.toReal_zero, mul_zero, zero_add]
      exact hm
    · have hpure_pow : realPowerSum β (PMF.pure a₀) = 1 := by
        rw [realPowerSum_def, powerSum_def, tsum_eq_single a₀ fun x hx ↦ by
          simp [PMF.pure_apply, hx, ENNReal.zero_rpow_of_pos hβ0]]
        simp
      have hlim_pow : Filter.Tendsto
          (fun m ↦ (1 - qSeq m) ^ β + (k : ℝ) ^ (1 - β) * (qSeq m) ^ β) Filter.atTop (nhds 1) := by
        have hr1 : Filter.Tendsto (fun m ↦ (1 - qSeq m) ^ β) Filter.atTop (nhds 1) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hq_lim).rpow_const (Or.inr hβ0.le)
        have hr2 : Filter.Tendsto (fun m ↦ (k : ℝ) ^ (1 - β) * (qSeq m) ^ β)
            Filter.atTop (nhds 0) := by
          simpa [Real.zero_rpow hβ0.ne'] using
            (hq_lim.rpow_const (Or.inr hβ0.le)).const_mul ((k : ℝ) ^ (1 - β))
        simpa using hr1.add hr2
      have hlim_ent : Filter.Tendsto (fun m ↦
          (1 - β)⁻¹ * Real.log ((1 - qSeq m) ^ β + (k : ℝ) ^ (1 - β) * (qSeq m) ^ β))
          Filter.atTop (nhds 0) := by
        simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp hlim_pow).const_mul (1 - β)⁻¹
      obtain ⟨m, hm⟩ := (hlim_ent.eventually (gt_mem_nhds hD)).exists
      refine ⟨m, ?_⟩
      have htop := renyiMoment_ne_top_of_finite (F.finite_toSet.subset (hρ_supp m)) hβ0
      obtain ⟨hE, _⟩ := renyiEntropy_eq_ofReal_of_ne_one (ρSeq m) hβ0 h1 htop
      rw [hE, ENNReal.ofReal_lt_ofReal_iff hD, ← realRenyiMoment_def,
        ← realPowerSum_eq_realRenyiMoment,
        realPowerSum_of_injOn hpure_supp hpure_fin hk1 (hq0 m).le (hq1 m).le hinjF hβ0,
        hpure_pow, mul_one]
      exact hm
  obtain ⟨m, hHm⟩ := hH_ev
  let ρ := ρSeq m
  let c : ℝ := qSeq m / k
  have hc_pos : 0 < c := div_pos (hq0 m) (Nat.cast_pos.mpr hk1)
  have hmass_le : maxSidonMass g h F ρ ≤ 1 - c := by
    obtain ⟨S₀, hS₀_sub, hS₀_sidon, hS₀_eq⟩ :=
      exists_subset_isAddSidonOfOrder_mass_eq (h := h) hg F ρ
    obtain ⟨x₀, hx₀F, hx₀_not⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
      ⟨hS₀_sub, fun heq ↦ hnot_sidon (by rwa [heq] at hS₀_sidon)⟩)
    have hsum_F : ∑ x ∈ F, (ρ x).toReal = 1 := by
      have htsum : ∑' x, ρ x = ∑ x ∈ F, ρ x :=
        tsum_eq_sum fun x hx ↦ (ρ.apply_eq_zero_iff x).mpr fun hs ↦ hx (hρ_supp m hs)
      rw [← ENNReal.toReal_sum fun x _ ↦ ρ.apply_ne_top x, ← htsum, ρ.tsum_coe, ENNReal.toReal_one]
    have hmap_ge (z : ℤ ⊕ Fin k) :
        dustedCoreBasePMF (PMF.pure a₀) hk1 (hq0 m).le (hq1 m).le z ≤ ρ (embF z) := by
      dsimp only [ρ, ρSeq]; rw [PMF.map_apply]
      refine le_trans ?_ (le_tsum _ z); simp
    have hx₀_ge : c ≤ (ρ x₀).toReal := by
      by_cases hx0 : x₀ = a₀
      · subst hx0
        have hge := hmap_ge (Sum.inl x₀)
        rw [dustedCoreBasePMF_apply_inl, PMF.pure_apply_self, mul_one] at hge
        have htr := (ENNReal.ofReal_le_iff_le_toReal (ρ.apply_ne_top x₀)).mp hge
        have hck : c ≤ qSeq m := div_le_self (hq0 m).le (by exact_mod_cast hk1)
        linarith [hq_half m]
      · let j₀ := e.symm ⟨x₀, Finset.mem_erase.mpr ⟨hx0, hx₀F⟩⟩
        have hj₀ : embF (Sum.inr j₀) = x₀ := congrArg Subtype.val (e.apply_symm_apply _)
        have hge := hj₀ ▸ hmap_ge (Sum.inr j₀)
        rw [dustedCoreBasePMF_apply_inr] at hge
        exact (ENNReal.ofReal_le_iff_le_toReal (ρ.apply_ne_top x₀)).mp hge
    rw [← hS₀_eq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_erase.mpr ⟨hS₀_sub, hx₀_not⟩)
      fun _ _ _ ↦ ENNReal.toReal_nonneg).trans
      (by linarith [Finset.add_sum_erase F (fun x ↦ (ρ x).toReal) hx₀F])
  refine ⟨c, hc_pos, fun C hC ↦ ?_⟩
  have hge := one_sub_maxSidonMass_le_extremalListStabilityZ hh hg hD hα0 hα1 hαβ F
    (Nat.cast_nonneg M) (fun a ha ↦ ⟨by linarith [(hFIcc a ha).1], (hFIcc a ha).2⟩)
    ρ (hρ_supp m) hHm hC
  linarith

/-- Uniform positive instability floor over general abelian groups off the range ($0 < \alpha < 1$,
$\beta > \alpha$). -/
theorem exists_pos_le_extremalListStability_of_lt_one {h g : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {D α β : ℝ} (hD : 0 < D) (hα0 : 0 < α) (hα1 : α < 1) (hαβ : α < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ C : ℝ, 0 < C → c ≤ extremalListStability g α β D h C := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_le_extremalListStabilityZ_of_lt_one hh hg hD hα0 hα1 hαβ
  exact ⟨c, hc_pos, fun C hC ↦
    (hc C hC).trans (extremalListStabilityZ_le_extremalListStability g α β D h C)⟩

/-- Exact off-diagonal extremal stability identity for $g = 1$: when $h \ge 2$, $D > 0$,
$0 < \alpha < 1$, and $\beta > \alpha$, $\Phi_{\alpha,\beta,D,h}(C) = 1 - m_\beta(D)$ for every
$C > 0$. -/
theorem extremalListStability_eq_one_sub_leastMaxAtom {h : ℕ} (hh : 2 ≤ h) {D α β : ℝ}
    (hD : 0 < D) (hα0 : 0 < α) (hα1 : α < 1) (hαβ : α < β) {C : ℝ} (hC : 0 < C) :
    extremalListStability 1 α β D h C = 1 - leastMaxAtom β D := by
  have hβ0 : 0 < β := hα0.trans hαβ
  refine le_antisymm (extremalListStability_le_one_sub_leastMaxAtom le_rfl hβ0 hD h C) ?_
  have hm₀ := leastMaxAtom_mem_Ioo hβ0 hD
  have hE_nn : 0 ≤ extremalListStability 1 α β D h C := by
    rw [← extremalListStability_zero_eq le_rfl hα0 hβ0 hD.le hh]
    exact extremalListStability_mono 1 α β D h hC.le
  by_contra! hlt
  let m : ℝ := (leastMaxAtom β D + (1 - extremalListStability 1 α β D h C)) / 2
  have hm_gt : leastMaxAtom β D < m := by dsimp only [m]; linarith
  have hm_lt1 : m < 1 := by dsimp only [m]; linarith [hm₀.2]
  have hm_pos : 0 < m := hm₀.1.trans hm_gt
  let v : PMF ℕ := greedyMaxAtomPMF m hm_pos hm_lt1.le
  let n : ℕ := Nat.floor (1 / m)
  let G₀ : Type := Fin (n + 1) → ZMod h
  have : Fact (1 < h) := ⟨hh⟩
  let emb₀ : ℕ → G₀ := fun i j ↦ if (j : ℕ) = i then 1 else 0
  have hinj₀ : Set.InjOn emb₀ (Finset.range (n + 1) : Set ℕ) := fun i₁ hi₁ i₂ _ heq ↦ by
    have hval := congrFun heq ⟨i₁, Finset.mem_range.mp (Finset.mem_coe.mp hi₁)⟩
    dsimp only [emb₀] at hval; rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot rfl)] at hval
    by_contra hne; rw [ite_eq_right_iff.mpr fun h12 ↦ False.elim (hne h12)] at hval
    exact one_ne_zero hval
  have hv_supp : v.support ⊆ (Finset.range (n + 1) : Set ℕ) := fun i hi ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra! hge
    exact (v.mem_support_iff i).mp hi (greedyMaxAtomPMF_apply_gt hm_pos hm_lt1.le hge)
  have hinj_v : Set.InjOn emb₀ v.support := hinj₀.mono hv_supp
  let A₀ : Finset G₀ := (Finset.range (n + 1)).image emb₀
  let ρ : PMF G₀ := v.map emb₀
  have hρ_supp : ρ.support ⊆ (A₀ : Set G₀) := by
    rw [PMF.support_map, Finset.coe_image]; exact Set.image_mono hv_supp
  have hHρ : renyiEntropy β ρ < ENNReal.ofReal D := by
    rw [renyiEntropy_def, pmfRenyiEntropy_map_of_injOn v hinj_v,
      pmfRenyiEntropy_greedyMaxAtomPMF hβ0 hm_pos hm_lt1.le, ENNReal.ofReal_lt_ofReal_iff hD,
      ← greedyEntropyVal_leastMaxAtom hβ0 hD]
    exact greedyEntropyVal_strictAntiOn hβ0 ⟨hm₀.1, hm₀.2.le⟩ ⟨hm_pos, hm_lt1.le⟩ hm_gt
  have hρ_le_m (x : G₀) : (ρ x).toReal ≤ m := by
    classical
    by_cases hx : x ∈ ρ.support
    · obtain ⟨i, hi, rfl⟩ := (PMF.mem_support_map_iff emb₀ v x).mp hx
      have hmap_eq : ρ (emb₀ i) = v i := by
        dsimp only [ρ]; rw [PMF.map_apply]
        refine (tsum_eq_single i fun i' hi' ↦ ?_).trans ?_
        · split_ifs with hfi
          · exact if hi's : i' ∈ v.support then False.elim (hi' (hinj_v hi's hi hfi.symm))
              else (v.apply_eq_zero_iff i').mpr hi's
          · rfl
        · split_ifs with h <;> [rfl; exact False.elim (h rfl)]
      rw [hmap_eq]; exact greedyMaxAtomPMF_le hm_pos hm_lt1.le i
    · rw [(ρ.apply_eq_zero_iff x).mpr hx, ENNReal.toReal_zero]; exact hm_pos.le
  have hmass_le : maxSidonMass 1 h A₀ ρ ≤ m := by
    obtain ⟨S₀, _, hS₀_sidon, hS₀_eq⟩ :=
      exists_subset_isAddSidonOfOrder_mass_eq (h := h) (le_rfl : 1 ≤ 1) A₀ ρ
    have hcard_le1 : S₀.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
      by_contra hab
      let ua : Sym G₀ h := Sym.replicate h a; let ub : Sym G₀ h := Sym.replicate h b
      have hua_ne_ub : ua ≠ ub := fun heq ↦ by
        have hmem : a ∈ ub := by rw [← heq]; exact Sym.mem_replicate.mpr ⟨by omega, rfl⟩
        exact hab (Sym.mem_replicate.mp hmem).2
      have hsum_zero (x : G₀) : (Sym.replicate h x : Multiset G₀).sum = 0 := by
        rw [Sym.coe_replicate, Multiset.sum_replicate]
        ext j; change h • (x j) = 0; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      have hcard_pair := hS₀_sidon 0 {ua, ub} fun u hu ↦ by
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact ⟨fun x hx ↦ (Sym.mem_replicate.mp hx).2 ▸ Finset.mem_coe.mpr ha, hsum_zero a⟩
        · obtain rfl := Finset.mem_singleton.mp hu'
          exact ⟨fun x hx ↦ (Sym.mem_replicate.mp hx).2 ▸ Finset.mem_coe.mpr hb, hsum_zero b⟩
      have := Finset.card_pair hua_ne_ub; omega
    rw [← hS₀_eq]
    rcases S₀.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp [hm_pos.le]
    · rw [Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hx₀, fun y hy ↦ Finset.card_le_one.mp hcard_le1 y hy x₀ hx₀⟩, Finset.sum_singleton]
      exact hρ_le_m x₀
  have hge := one_sub_maxSidonMass_le_extremalListStability hh le_rfl hD hα0 hα1 hαβ
    A₀ ρ hρ_supp hHρ hC
  dsimp only [m] at hmass_le; linarith

/-- Over $\mathbb{Z}$, every two-element set $\{a, b\}$ is a $B_h$ set (`IsAddSidonOfOrder h 1`),
explaining why the $h$-torsion lower bound for $\Phi_{\alpha,\beta,D,h}$ cannot be run over
$\mathbb{Z}$. -/
theorem isAddSidonOfOrder_pair_int (h : ℕ) (a b : ℤ) :
    ({a, b} : Set ℤ).IsAddSidonOfOrder h 1 := by
  by_cases hab : a = b
  · subst hab; rw [Set.pair_eq_singleton]; exact Set.subsingleton_singleton.isAddSidonOfOrder le_rfl
  · intro s F hF
    refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
    obtain ⟨hmem₁, hsum₁⟩ := hF u₁ hu₁; obtain ⟨hmem₂, hsum₂⟩ := hF u₂ hu₂
    have hdecomp (u : Sym ℤ h) (hmem : ∀ x ∈ u, x ∈ ({a, b} : Set ℤ)) :
        ∃ k ≤ h, (u : Multiset ℤ) = Multiset.replicate k a + Multiset.replicate (h - k) b := by
      let mA := (u : Multiset ℤ).filter (· = a)
      let mB := (u : Multiset ℤ).filter (fun x ↦ ¬ x = a)
      have hsplit : mA + mB = (u : Multiset ℤ) := Multiset.filter_add_not (· = a) (u : Multiset ℤ)
      have hcard : mA.card + mB.card = h := by rw [← Multiset.card_add, hsplit, Sym.card_coe]
      have hmA : mA = Multiset.replicate mA.card a :=
        Multiset.eq_replicate.mpr ⟨rfl, fun _ hx ↦ (Multiset.mem_filter.mp hx).2⟩
      have hmB : mB = Multiset.replicate (h - mA.card) b :=
        Multiset.eq_replicate.mpr ⟨by omega, fun x hx ↦ by
          obtain ⟨hxm, hna⟩ := Multiset.mem_filter.mp hx
          exact (hmem x (Sym.mem_coe.mp hxm)).resolve_left hna⟩
      exact ⟨mA.card, by omega, hsplit.symm.trans (congrArg₂ (· + ·) hmA hmB)⟩
    obtain ⟨k₁, hk₁, hd₁⟩ := hdecomp u₁ hmem₁; obtain ⟨k₂, hk₂, hd₂⟩ := hdecomp u₂ hmem₂
    have heq_sum : (u₁ : Multiset ℤ).sum = (u₂ : Multiset ℤ).sum := hsum₁.trans hsum₂.symm
    rw [hd₁, hd₂, Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate,
      Multiset.sum_replicate, Multiset.sum_replicate, Multiset.sum_replicate, nsmul_eq_mul,
      nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hk₁, Nat.cast_sub hk₂] at heq_sum
    have hk_eq : k₁ = k₂ := Int.ofNat.inj (sub_eq_zero.mp
      ((mul_eq_zero.mp (by linarith : ((k₁ : ℤ) - k₂) * (a - b) = 0)).resolve_right
        (sub_ne_zero.mpr hab)))
    exact Sym.ext (hd₁.trans (hk_eq ▸ hd₂.symm))

end OffDiagonalCorollaries

end Papers.arxiv_2609_23922
end
