module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Lind, "On the $p$-variation of
   Riemann's "nondifferentiable'' function", arXiv:2608.21146, https://arxiv.org/abs/2608.21146.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.PVariation.Basic
public import PaperLib.Analysis.BoundedVariation.PVariation.Calculus
public import PaperLib.Analysis.BoundedVariation.PVariation.Regulated
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Vitali Covering Criterion for Infinite $p$-Variation

This module formalizes the Vitali covering criterion for infinite Wiener $p$-variation from
Section 3 of Martin Lind, *On the $p$-variation of Riemann's
"nondifferentiable'' function* (`arXiv:2608.21146`), under standard Lean axioms.

## Main declarations

- `eHolderQuotient`, `eHolderQuotient_def`: extended upper-Hölder difference quotient in
  `ℝ≥0∞`, avoiding totalized real-division defaults at `h = 0`.
- `exceptionalSet`, `exceptionalSet_def`, `mem_exceptionalSet`, `exceptionalSet_subset_Icc`,
  `mem_exceptionalSet_iff`: the exceptional blowup set $E(f, \beta) \subseteq [0, P]$ where the
  `limsup` as `h → 0` (`h ≠ 0`) of the $\beta$-Hölder quotient is `⊤`.
- `exceptionalSet_mono_exponent`: exponent monotonicity showing that positive `limsup` of the
  $\alpha$-Hölder quotient at `x ∈ [0, P]` places `x` in `exceptionalSet f P β` for every
  `β > α`.
- `not_hasFinitePVariationOn_one_div_of_measure_exceptionalSet_pos`,
  `not_hasFinitePVariationOn_of_measure_exceptionalSet_pos`: Vitali covering criterion proving that
  positive outer Lebesgue measure of `exceptionalSet f P β` (`0 < β`) forces infinite
  `(1 / β)`-variation on `[0, P]`.
- `exceptionalSet_id_eq_Icc`, `id_exceptionalSet_witness`, `exceptionalSet_const_eq_empty`,
  `exceptionalSet_id_one_eq_empty`, `exceptionalSet_indicator_zero_eq_singleton`: positive and
  hypothesis-sharpness witnesses.

## Source correspondence

Corresponds to `main__6_.tex`, Section 3:
- Exceptional set $E(f, \beta)$: `exceptionalSet`, `mem_exceptionalSet_iff`.
- Proposition 3.1:
  `not_hasFinitePVariationOn_one_div_of_measure_exceptionalSet_pos`,
  `not_hasFinitePVariationOn_of_measure_exceptionalSet_pos` (generalized to arbitrary
  seminormed additive commutative groups without unused periodicity or `β ≤ 1` hypotheses).
- Exponent comparison used in the proof of Theorem 1.2(a): `exceptionalSet_mono_exponent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_21146

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-! ### Exceptional upper-Hölder blowup set -/

section ExceptionalSet

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Extended upper-Hölder difference quotient `‖f (x + h) - f x‖ₑ / ENNReal.ofReal (|h| ^ β)` in
`ℝ≥0∞`. -/
@[expose] noncomputable def eHolderQuotient (f : ℝ → E) (β x h : ℝ) : ℝ≥0∞ :=
  ‖f (x + h) - f x‖ₑ / ENNReal.ofReal (|h| ^ β)

/-- Explicit unfolding of `eHolderQuotient`. -/
theorem eHolderQuotient_def (f : ℝ → E) (β x h : ℝ) :
    eHolderQuotient f β x h = ‖f (x + h) - f x‖ₑ / ENNReal.ofReal (|h| ^ β) :=
  rfl

/-- Exceptional set $E(f, \beta) \subseteq [0, P]$ of points where the `limsup` along
`nhdsWithin 0 {0}ᶜ` of the $\beta$-Hölder quotient is `⊤`. -/
@[expose] def exceptionalSet (f : ℝ → E) (P β : ℝ) : Set ℝ :=
  { x ∈ Set.Icc 0 P |
    Filter.limsup (eHolderQuotient f β x) (nhdsWithin 0 {(0 : ℝ)}ᶜ) = ⊤ }

/-- Explicit unfolding of `exceptionalSet`. -/
theorem exceptionalSet_def (f : ℝ → E) (P β : ℝ) :
    exceptionalSet f P β =
      { x ∈ Set.Icc 0 P |
        Filter.limsup (eHolderQuotient f β x) (nhdsWithin 0 {(0 : ℝ)}ᶜ) = ⊤ } :=
  rfl

/-- Membership characterization of `exceptionalSet`. -/
@[simp, grind =]
theorem mem_exceptionalSet {f : ℝ → E} {P β x : ℝ} :
    x ∈ exceptionalSet f P β ↔
      x ∈ Set.Icc 0 P ∧
        Filter.limsup (eHolderQuotient f β x) (nhdsWithin 0 {(0 : ℝ)}ᶜ) = ⊤ :=
  Iff.rfl

/-- Every point of `exceptionalSet f P β` lies in `[0, P]`. -/
theorem exceptionalSet_subset_Icc (f : ℝ → E) (P β : ℝ) :
    exceptionalSet f P β ⊆ Set.Icc 0 P :=
  fun _ hx => hx.1

private lemma ofReal_lt_eHolderQuotient_iff {f : ℝ → E} {β x h M : ℝ}
    (hM : 0 < M) (hh : h ≠ 0) :
    ENNReal.ofReal M < eHolderQuotient f β x h ↔ M * |h| ^ β < ‖f (x + h) - f x‖ := by
  have habs : 0 < |h| := abs_pos.mpr hh
  have hpow : 0 < |h| ^ β := Real.rpow_pos_of_pos habs β
  have hden0 : ENNReal.ofReal (|h| ^ β) ≠ 0 := (ENNReal.ofReal_pos.mpr hpow).ne'
  have hdenT : ENNReal.ofReal (|h| ^ β) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eHolderQuotient_def, ENNReal.lt_div_iff_mul_lt (Or.inl hden0) (Or.inl hdenT),
    ← ENNReal.ofReal_mul hM.le, ← ofReal_norm]
  constructor
  · intro hlt
    have hpos : 0 < ENNReal.ofReal ‖f (x + h) - f x‖ :=
      lt_of_le_of_lt zero_le hlt
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp hpos)).mp hlt
  · intro hlt
    have hpos : 0 < ‖f (x + h) - f x‖ := lt_trans (mul_pos hM hpow) hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt

private lemma frequently_nhdsNE_zero_iff {p : ℝ → Prop} :
    (∃ᶠ h in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ, p h) ↔
      ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < |h| ∧ |h| < ε ∧ p h := by
  have hbasis : (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).HasBasis
      (fun ε : ℝ => 0 < ε) (fun ε => Metric.ball 0 ε ∩ {(0 : ℝ)}ᶜ) :=
    Metric.nhds_basis_ball.inf_principal _
  rw [hbasis.frequently_iff]
  refine forall₂_congr fun ε _ => exists_congr fun h => ?_
  simp only [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, Set.mem_compl_iff,
    Set.mem_singleton_iff, ← abs_pos]
  tauto

/-- Concrete `ε`-`M` characterization of `exceptionalSet`. -/
theorem mem_exceptionalSet_iff {f : ℝ → E} {P β x : ℝ} :
    x ∈ exceptionalSet f P β ↔
      x ∈ Set.Icc 0 P ∧
        ∀ M : ℝ, 0 < M → ∀ ε : ℝ, 0 < ε →
          ∃ h : ℝ, 0 < |h| ∧ |h| < ε ∧ M * |h| ^ β < ‖f (x + h) - f x‖ := by
  rw [mem_exceptionalSet, and_congr_right_iff]
  intro _
  constructor
  · intro htop M hM ε hε
    have hfreq : ∃ᶠ h in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
        ENNReal.ofReal M < eHolderQuotient f β x h :=
      Filter.frequently_lt_of_lt_limsup
        (h := by rw [htop]; exact ENNReal.ofReal_lt_top)
    obtain ⟨h, hh0, hhε, hlt⟩ := frequently_nhdsNE_zero_iff.mp hfreq ε hε
    exact ⟨h, hh0, hhε, (ofReal_lt_eHolderQuotient_iff hM (abs_pos.mp hh0)).mp hlt⟩
  · intro hex
    rw [eq_top_iff, Filter.le_limsup_iff]
    intro y hy
    let M : ℝ := y.toReal + 1
    have hM : 0 < M := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
    have hyM : y < ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_toReal hy.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hM).mpr (lt_add_one _)
    rw [frequently_nhdsNE_zero_iff]
    intro ε hε
    obtain ⟨h, hh0, hhε, hlt⟩ := hex M hM ε hε
    refine ⟨h, hh0, hhε, hyM.trans ?_⟩
    exact (ofReal_lt_eHolderQuotient_iff hM (abs_pos.mp hh0)).mpr hlt

/-- Exponent monotonicity for the exceptional set: if `α < β` and the `α`-Hölder difference
quotient has strictly positive `limsup` at `x ∈ [0, P]`, then `x ∈ exceptionalSet f P β`. -/
theorem exceptionalSet_mono_exponent {f : ℝ → E} {P α β x : ℝ}
    (hαβ : α < β) (hx : x ∈ Set.Icc 0 P)
    (hpos : 0 < Filter.limsup (eHolderQuotient f α x) (nhdsWithin 0 {(0 : ℝ)}ᶜ)) :
    x ∈ exceptionalSet f P β := by
  obtain ⟨y, hy0, hy_lt⟩ := exists_between hpos
  let c : ℝ := y.toReal
  have hc : 0 < c := ENNReal.toReal_pos hy0.ne' hy_lt.ne_top
  have hy_eq : ENNReal.ofReal c = y := ENNReal.ofReal_toReal hy_lt.ne_top
  have hfreq : ∀ δ : ℝ, 0 < δ →
      ∃ h : ℝ, 0 < |h| ∧ |h| < δ ∧ c * |h| ^ α < ‖f (x + h) - f x‖ := by
    have hf : ∃ᶠ h in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
        ENNReal.ofReal c < eHolderQuotient f α x h :=
      Filter.frequently_lt_of_lt_limsup (h := by rwa [hy_eq])
    intro δ hδ
    obtain ⟨h, hh0, hhδ, hlt⟩ := frequently_nhdsNE_zero_iff.mp hf δ hδ
    exact ⟨h, hh0, hhδ, (ofReal_lt_eHolderQuotient_iff hc (abs_pos.mp hh0)).mp hlt⟩
  rw [mem_exceptionalSet_iff]
  refine ⟨hx, fun M hM ε hε => ?_⟩
  have hdiff : 0 < β - α := sub_pos.mpr hαβ
  let δ : ℝ := min ε ((c / M) ^ (1 / (β - α)))
  have hδ : 0 < δ := lt_min hε (Real.rpow_pos_of_pos (div_pos hc hM) _)
  obtain ⟨h, hh0, hhδ, hlt⟩ := hfreq δ hδ
  have hhε : |h| < ε := lt_of_lt_of_le hhδ (min_le_left _ _)
  have hh_pow_le : |h| ^ (β - α) ≤ c / M := by
    have h1 : |h| ≤ (c / M) ^ (1 / (β - α)) := hhδ.le.trans (min_le_right _ _)
    have h2 : |h| ^ (β - α) ≤ ((c / M) ^ (1 / (β - α))) ^ (β - α) :=
      Real.rpow_le_rpow hh0.le h1 hdiff.le
    rwa [← Real.rpow_mul (div_pos hc hM).le, one_div_mul_cancel hdiff.ne', Real.rpow_one] at h2
  have hmul : M * |h| ^ β ≤ c * |h| ^ α := by
    calc M * |h| ^ β
        = M * (|h| ^ α * |h| ^ (β - α)) := by
          rw [← Real.rpow_add hh0, add_sub_cancel]
      _ ≤ M * (|h| ^ α * (c / M)) := by
          gcongr
      _ = c * |h| ^ α := by
          field_simp [hM.ne']
  exact ⟨h, hh0, hhε, hmul.trans_lt hlt⟩

end ExceptionalSet

/-! ### Vitali covering criterion for infinite `(1 / β)`-variation -/

section VitaliCriterion

private lemma pos_of_measure_exceptionalSet_pos {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {P β : ℝ} (hmeas : 0 < MeasureTheory.volume (exceptionalSet f P β)) :
    0 < P := by
  by_contra hle
  push Not at hle
  rcases hle.lt_or_eq with hlt | rfl
  · have hemp : exceptionalSet f P β = ∅ :=
      Set.eq_empty_of_subset (exceptionalSet_subset_Icc f P β) (Set.Icc_eq_empty_of_lt hlt)
    rw [hemp, measure_empty] at hmeas
    exact lt_irrefl 0 hmeas
  · have hsub : exceptionalSet f 0 β ⊆ ({0} : Set ℝ) :=
      (exceptionalSet_subset_Icc f 0 β).trans (by simp)
    have h0 : MeasureTheory.volume (exceptionalSet f 0 β) ≤ 0 :=
      (measure_mono hsub).trans_eq Real.volume_singleton
    exact (lt_of_lt_of_le hmeas h0).false

private lemma exists_nat_volume_inter_Ioo_pos {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {P β : ℝ} (hmeas : 0 < MeasureTheory.volume (exceptionalSet f P β)) :
    ∃ k : ℕ, 0 < MeasureTheory.volume
      (exceptionalSet f P β ∩ Set.Ioo (1 / ((k : ℝ) + 1)) (P - 1 / ((k : ℝ) + 1))) := by
  by_contra hall
  push Not at hall
  have hzero : ∀ k : ℕ, MeasureTheory.volume
      (exceptionalSet f P β ∩ Set.Ioo (1 / ((k : ℝ) + 1)) (P - 1 / ((k : ℝ) + 1))) = 0 :=
    fun k => le_antisymm (hall k) zero_le
  have hcov : exceptionalSet f P β ⊆
      ({0, P} : Set ℝ) ∪
        ⋃ k : ℕ, exceptionalSet f P β ∩
          Set.Ioo (1 / ((k : ℝ) + 1)) (P - 1 / ((k : ℝ) + 1)) := by
    intro x hx
    have hxIcc := exceptionalSet_subset_Icc f P β hx
    by_cases hx0 : x = 0
    · exact Or.inl (by simp [hx0])
    by_cases hxP : x = P
    · exact Or.inl (by simp [hxP])
    refine Or.inr (Set.mem_iUnion.mpr ?_)
    have hx_pos : 0 < x := lt_of_le_of_ne hxIcc.1 (Ne.symm hx0)
    have hx_lt : 0 < P - x := sub_pos.mpr (lt_of_le_of_ne hxIcc.2 hxP)
    obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt hx_pos
    obtain ⟨k₂, hk₂⟩ := exists_nat_one_div_lt hx_lt
    refine ⟨max k₁ k₂, hx, ?_, ?_⟩
    · refine lt_of_le_of_lt ?_ hk₁
      gcongr
      exact le_max_left _ _
    · have hk₂' : 1 / (((max k₁ k₂ : ℕ) : ℝ) + 1) < P - x := by
        push_cast
        refine lt_of_le_of_lt ?_ hk₂
        gcongr
        exact le_max_right _ _
      linarith
  have hle : MeasureTheory.volume (exceptionalSet f P β) ≤ 0 := by
    calc MeasureTheory.volume (exceptionalSet f P β)
        ≤ MeasureTheory.volume (({0, P} : Set ℝ) ∪
            ⋃ k : ℕ, exceptionalSet f P β ∩
              Set.Ioo (1 / ((k : ℝ) + 1)) (P - 1 / ((k : ℝ) + 1))) :=
          measure_mono hcov
      _ ≤ MeasureTheory.volume ({0, P} : Set ℝ) +
            MeasureTheory.volume (⋃ k : ℕ, exceptionalSet f P β ∩
              Set.Ioo (1 / ((k : ℝ) + 1)) (P - 1 / ((k : ℝ) + 1))) :=
          measure_union_le _ _
      _ ≤ (MeasureTheory.volume ({0} : Set ℝ) + MeasureTheory.volume ({P} : Set ℝ)) +
            ∑' k : ℕ, MeasureTheory.volume (exceptionalSet f P β ∩
              Set.Ioo (1 / ((k : ℝ) + 1)) (P - 1 / ((k : ℝ) + 1))) := by
          gcongr
          · rw [← Set.singleton_union]
            exact measure_union_le ({0} : Set ℝ) ({P} : Set ℝ)
          · exact measure_iUnion_le _
      _ = 0 := by
          simp_rw [hzero]
          simp
  exact (lt_of_lt_of_le hmeas hle).false

private lemma closedBall_lt_of_disjoint_of_lt {x y r₁ r₂ p q : ℝ}
    (hxy : x < y) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hdisj : Disjoint (Metric.closedBall x r₁) (Metric.closedBall y r₂))
    (hp : p ∈ Metric.closedBall x r₁) (hq : q ∈ Metric.closedBall y r₂) :
    p < q := by
  by_contra hqp
  push Not at hqp
  have h1 : x ∈ Metric.closedBall x r₁ := Metric.mem_closedBall_self hr₁
  have h2 : y ∈ Metric.closedBall y r₂ := Metric.mem_closedBall_self hr₂
  simp only [Real.closedBall_eq_Icc] at h1 h2 hp hq hdisj
  rw [Set.disjoint_left] at hdisj
  rcases le_or_gt y p with hyp | hpy
  · exact hdisj ⟨h1.1.trans hxy.le, hyp.trans hp.2⟩ h2
  · rcases le_or_gt q x with hqx | hxq
    · exact hdisj h1 ⟨hq.1.trans hqx, hxy.le.trans h2.2⟩
    · exact hdisj ⟨h1.1.trans hxq.le, hqp.trans hp.2⟩ hq

private lemma sum_norm_sub_rpow_le_pVariationSeminorm_of_disjoint
    {E : Type*} [SeminormedAddCommGroup E] {f : ℝ → E} {P p : ℝ}
    (hp : 0 < p) (hf : HasFinitePVariationOn p f (Set.Icc 0 P))
    {u : Set ℝ} {h : ℝ → ℝ}
    (hu_disj : u.PairwiseDisjoint fun x => Metric.closedBall x |h x|)
    (hball_sub : ∀ x ∈ u, Metric.closedBall x |h x| ⊆ Set.Icc 0 P)
    (F : Finset u) :
    ∑ x ∈ F, ‖f (x.1 + h x.1) - f x.1‖ ^ p ≤ pVariationSeminorm p f (Set.Icc 0 P) ^ p := by
  by_cases hm0 : F.card = 0
  · rw [Finset.card_eq_zero.mp hm0, Finset.sum_empty]
    exact Real.rpow_nonneg (pVariationSeminorm_nonneg p f (Set.Icc 0 P)) p
  have hm_pos : 0 < F.card := Nat.pos_of_ne_zero hm0
  let m : ℕ := F.card
  let e : Fin m ↪o u := F.orderEmbOfFin rfl
  let a : u → ℝ := fun x => min x.1 (x.1 + h x.1)
  let b : u → ℝ := fun x => max x.1 (x.1 + h x.1)
  have ha_mem_ball : ∀ x : u, a x ∈ Metric.closedBall x.1 |h x.1| := by
    intro x
    rw [Metric.mem_closedBall]
    rcases le_total x.1 (x.1 + h x.1) with hle | hle
    · simp only [a, min_eq_left hle, dist_self]
      exact abs_nonneg _
    · simp only [a, min_eq_right hle, dist_eq_norm, Real.norm_eq_abs, add_sub_cancel_left]
      exact le_rfl
  have hb_mem_ball : ∀ x : u, b x ∈ Metric.closedBall x.1 |h x.1| := by
    intro x
    rw [Metric.mem_closedBall]
    rcases le_total x.1 (x.1 + h x.1) with hle | hle
    · simp only [b, max_eq_right hle, dist_eq_norm, Real.norm_eq_abs, add_sub_cancel_left]
      exact le_rfl
    · simp only [b, max_eq_left hle, dist_self]
      exact abs_nonneg _
  have ha_le_b : ∀ x : u, a x ≤ b x := fun _ => min_le_max
  have hb_lt_a : ∀ i j : Fin m, i < j → b (e i) < a (e j) := by
    intro i j hij
    have he_lt : (e i).1 < (e j).1 := e.strictMono hij
    exact closedBall_lt_of_disjoint_of_lt he_lt (abs_nonneg _) (abs_nonneg _)
      (hu_disj (e i).2 (e j).2 he_lt.ne) (hb_mem_ball (e i)) (ha_mem_ball (e j))
  let idx : ℕ → Fin m := fun n =>
    ⟨min (n / 2) (m - 1), Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm_pos zero_lt_one)⟩
  let seq : ℕ → ℝ := fun n =>
    if n < 2 * m ∧ n % 2 = 0 then a (e (idx n)) else b (e (idx n))
  have hseq_mono : Monotone seq := by
    refine monotone_nat_of_le_succ fun n => ?_
    dsimp only [seq]
    split_ifs with h0 h1
    · exfalso; omega
    · have hidx : idx (n + 1) = idx n := Fin.ext (by dsimp only [idx]; omega)
      rw [hidx]
      exact ha_le_b _
    · have hlt_idx : idx n < idx (n + 1) := by
        simp only [idx, Fin.lt_def]
        omega
      exact (hb_lt_a _ _ hlt_idx).le
    · by_cases hlt : idx n < idx (n + 1)
      · exact (hb_lt_a _ _ hlt).le.trans (ha_le_b _)
      · have heq : idx n = idx (n + 1) := by
          apply Fin.ext
          simp only [idx, Fin.lt_def, not_lt] at hlt ⊢
          omega
        rw [heq]
  have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Icc 0 P := by
    intro n
    dsimp only [seq]
    split_ifs
    · exact hball_sub _ (e _).2 (ha_mem_ball _)
    · exact hball_sub _ (e _).2 (hb_mem_ball _)
  have hvar_bound :
      ∑ i ∈ Finset.range (2 * m), dist (f (seq (i + 1))) (f (seq i)) ^ p ≤
        pVariationSeminorm p f (Set.Icc 0 P) ^ p :=
    hf.sum_dist_rpow_le hp (hseq_mono.monotoneOn _) fun i _ => hseq_mem i
  have heven_eq : ∀ i : Fin m,
      dist (f (seq (2 * i.1 + 1))) (f (seq (2 * i.1))) =
        ‖f ((e i).1 + h (e i).1) - f (e i).1‖ := by
    intro i
    have hidx0 : idx (2 * i.1) = i := Fin.ext (by dsimp only [idx]; omega)
    have hidx1 : idx (2 * i.1 + 1) = i := Fin.ext (by dsimp only [idx]; omega)
    have hseq0 : seq (2 * i.1) = a (e i) := by
      dsimp only [seq]
      split_ifs with h0
      · rw [hidx0]
      · exfalso; exact h0 ⟨by omega, by omega⟩
    have hseq1 : seq (2 * i.1 + 1) = b (e i) := by
      dsimp only [seq]
      split_ifs with h1
      · exfalso; omega
      · rw [hidx1]
    rw [hseq1, hseq0]
    rcases le_total (e i).1 ((e i).1 + h (e i).1) with hle | hle
    · simp only [a, b, min_eq_left hle, max_eq_right hle, dist_eq_norm]
    · simp only [a, b, min_eq_right hle, max_eq_left hle, dist_eq_norm]
      exact norm_sub_rev _ _
  have hsum_even_le :
      (∑ i : Fin m, ‖f ((e i).1 + h (e i).1) - f (e i).1‖ ^ p) ≤
        ∑ i ∈ Finset.range (2 * m), dist (f (seq (i + 1))) (f (seq i)) ^ p := by
    calc (∑ i : Fin m, ‖f ((e i).1 + h (e i).1) - f (e i).1‖ ^ p)
        = ∑ i : Fin m, dist (f (seq (2 * i.1 + 1))) (f (seq (2 * i.1))) ^ p :=
          Finset.sum_congr rfl fun i _ => by rw [heven_eq i]
      _ = ∑ i ∈ Finset.range m, dist (f (seq (2 * i + 1))) (f (seq (2 * i))) ^ p := by
          rw [← Fin.sum_univ_eq_sum_range]
      _ = ∑ k ∈ (Finset.range m).image (2 * ·), dist (f (seq (k + 1))) (f (seq k)) ^ p := by
          rw [Finset.sum_image]
          intro x _ y _ hxy
          dsimp only at hxy
          omega
      _ ≤ ∑ k ∈ Finset.range (2 * m), dist (f (seq (k + 1))) (f (seq k)) ^ p := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
            Real.rpow_nonneg dist_nonneg p
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
          rw [Finset.mem_range] at hi ⊢
          omega
  have hsum_F_eq :
      ∑ x ∈ F, ‖f (x.1 + h x.1) - f x.1‖ ^ p =
        ∑ i : Fin m, ‖f ((e i).1 + h (e i).1) - f (e i).1‖ ^ p := by
    conv_lhs => rw [← F.map_orderEmbOfFin_univ rfl, Finset.sum_map]
    rfl
  rw [hsum_F_eq]
  exact hsum_even_le.trans hvar_bound

/-- **Vitali covering criterion for infinite $p$-variation**: if `0 < β` and the exceptional
blowup set `exceptionalSet f P β` has positive outer Lebesgue measure, then `f` does not have
finite `(1 / β)`-variation on `[0, P]`. -/
theorem not_hasFinitePVariationOn_one_div_of_measure_exceptionalSet_pos
    {E : Type*} [SeminormedAddCommGroup E] {f : ℝ → E} {P β : ℝ}
    (hβ : 0 < β) (hmeas : 0 < MeasureTheory.volume (exceptionalSet f P β)) :
    ¬ HasFinitePVariationOn (1 / β) f (Set.Icc 0 P) := by
  classical
  intro hf
  have hP : 0 < P := pos_of_measure_exceptionalSet_pos hmeas
  obtain ⟨k, hk⟩ := exists_nat_volume_inter_Ioo_pos hmeas
  let ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε : 0 < ε := by positivity
  let A : Set ℝ := exceptionalSet f P β ∩ Set.Ioo ε (P - ε)
  have hA_pos : 0 < MeasureTheory.volume A := hk
  have hA_sub_Icc : A ⊆ Set.Icc 0 P := by
    intro x hx
    exact exceptionalSet_subset_Icc f P β hx.1
  have hA_lt_top : MeasureTheory.volume A < ⊤ :=
    (measure_mono hA_sub_Icc).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  let c : ℝ := (MeasureTheory.volume A).toReal
  have hc : 0 < c := ENNReal.toReal_pos hA_pos.ne' hA_lt_top.ne
  let V : ℝ := pVariationSeminorm (1 / β) f (Set.Icc 0 P)
  have hV_nonneg : 0 ≤ V := pVariationSeminorm_nonneg (1 / β) f (Set.Icc 0 P)
  let p : ℝ := 1 / β
  have hp : 0 < p := one_div_pos.mpr hβ
  let M : ℝ := (20 * V ^ p / c + 1) ^ β
  have hM_base : 0 < 20 * V ^ p / c + 1 := by positivity
  have hM : 0 < M := Real.rpow_pos_of_pos hM_base β
  have hchoose : ∀ x : A, ∃ h : ℝ,
      0 < |h| ∧ |h| < ε ∧ M * |h| ^ β < ‖f (x.1 + h) - f x.1‖ := by
    intro x
    exact (mem_exceptionalSet_iff.mp x.2.1).2 M hM ε hε
  let h : ℝ → ℝ := fun x => if hx : x ∈ A then Classical.choose (hchoose ⟨x, hx⟩) else 0
  have hh_spec : ∀ x ∈ A, 0 < |h x| ∧ |h x| < ε ∧ M * |h x| ^ β < ‖f (x + h x) - f x‖ := by
    intro x hx
    dsimp only [h]
    split_ifs
    exact Classical.choose_spec (hchoose ⟨x, hx⟩)
  have hh_pos : ∀ x ∈ A, 0 < |h x| := fun x hx => (hh_spec x hx).1
  have hh_lt : ∀ x ∈ A, |h x| < ε := fun x hx => (hh_spec x hx).2.1
  have hh_bound : ∀ x ∈ A, M * |h x| ^ β < ‖f (x + h x) - f x‖ := fun x hx => (hh_spec x hx).2.2
  let r : ℝ → ℝ := fun x => |h x|
  have hr_pos : ∀ x ∈ A, 0 < r x := hh_pos
  have hr_le : ∀ x ∈ A, r x ≤ ε := fun x hx => (hh_lt x hx).le
  have hball_sub_Icc : ∀ x ∈ A, Metric.closedBall x (r x) ⊆ Set.Icc 0 P := by
    intro x hx y hy
    rw [Real.closedBall_eq_Icc, Set.mem_Icc] at hy
    rcases hx.2 with ⟨hx1, hx2⟩
    have hrx : r x < ε := hh_lt x hx
    exact ⟨by linarith, by linarith⟩
  obtain ⟨u, huA, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall A id r ε hr_le 5
      (by norm_num : (3 : ℝ) < 5)
  have hu_count : u.Countable := by
    refine hu_disj.countable_of_nonempty_interior fun x hx => ?_
    have hrx : 0 < r x := hr_pos x (huA hx)
    refine ⟨x, interior_mono Metric.ball_subset_closedBall ?_⟩
    rw [Metric.isOpen_ball.interior_eq]
    exact Metric.mem_ball_self hrx
  have hA_cov : A ⊆ ⋃ x ∈ u, Metric.closedBall x (5 * r x) := by
    intro x hx
    obtain ⟨y, hyu, hycov⟩ := hu_cov x hx
    exact Set.mem_biUnion hyu (hycov (Metric.mem_closedBall_self (hr_pos x hx).le))
  have hvol_tsum : MeasureTheory.volume A ≤ ∑' x : u, ENNReal.ofReal (10 * r x.1) := by
    have : Countable u := hu_count.to_subtype
    calc MeasureTheory.volume A
        ≤ MeasureTheory.volume (⋃ x ∈ u, Metric.closedBall x (5 * r x)) := measure_mono hA_cov
      _ = MeasureTheory.volume (⋃ x : u, Metric.closedBall x.1 (5 * r x.1)) := by
          rw [Set.biUnion_eq_iUnion]
      _ ≤ ∑' x : u, MeasureTheory.volume (Metric.closedBall x.1 (5 * r x.1)) :=
          measure_iUnion_le _
      _ = ∑' x : u, ENNReal.ofReal (10 * r x.1) := by
          refine tsum_congr fun x => ?_
          rw [Real.volume_closedBall]
          ring_nf
  have hhalf_lt : ENNReal.ofReal (c / 2) < ∑' x : u, ENNReal.ofReal (10 * r x.1) := by
    have hhalf_c : ENNReal.ofReal (c / 2) < MeasureTheory.volume A := by
      rw [← ENNReal.ofReal_toReal hA_lt_top.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hc).mpr (by linarith)
    exact lt_of_lt_of_le hhalf_c hvol_tsum
  rw [tsum_eq_iSup_sum, lt_iSup_iff] at hhalf_lt
  obtain ⟨F, hF⟩ := hhalf_lt
  have hF_sum : c / 20 ≤ ∑ x ∈ F, r x.1 := by
    have h10 : ∑ x ∈ F, ENNReal.ofReal (10 * r x.1) = ENNReal.ofReal (∑ x ∈ F, 10 * r x.1) := by
      refine (ENNReal.ofReal_sum_of_nonneg fun x _ => ?_).symm
      exact mul_nonneg (by norm_num) (hr_pos x.1 (huA x.2)).le
    rw [h10] at hF
    have hpos_sum : 0 < ∑ x ∈ F, 10 * r x.1 :=
      ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hF)
    have hreal : c / 2 < ∑ x ∈ F, 10 * r x.1 :=
      (ENNReal.ofReal_lt_ofReal_iff hpos_sum).mp hF
    have h10_pull : (∑ x ∈ F, 10 * r x.1) = 10 * ∑ x ∈ F, r x.1 := by
      rw [← Finset.mul_sum]
    linarith
  have hterm_lt : ∀ x ∈ F,
      M ^ p * r x.1 < ‖f (x.1 + h x.1) - f x.1‖ ^ p := by
    intro x _
    have hxA : x.1 ∈ A := huA x.2
    have h1 := hh_bound x.1 hxA
    have h2 : (M * r x.1 ^ β) ^ p < ‖f (x.1 + h x.1) - f x.1‖ ^ p :=
      Real.rpow_lt_rpow (mul_pos hM (Real.rpow_pos_of_pos (hr_pos _ hxA) β)).le h1 hp
    rwa [Real.mul_rpow hM.le (Real.rpow_nonneg (hr_pos _ hxA).le β),
      ← Real.rpow_mul (hr_pos _ hxA).le, mul_one_div_cancel hβ.ne', Real.rpow_one] at h2
  have hlower : M ^ p * (c / 20) ≤ V ^ p := by
    calc M ^ p * (c / 20)
        ≤ M ^ p * ∑ x ∈ F, r x.1 := by gcongr
      _ = ∑ x ∈ F, M ^ p * r x.1 := by rw [Finset.mul_sum]
      _ ≤ ∑ x ∈ F, ‖f (x.1 + h x.1) - f x.1‖ ^ p :=
          Finset.sum_le_sum fun x hx => (hterm_lt x hx).le
      _ ≤ V ^ p := sum_norm_sub_rpow_le_pVariationSeminorm_of_disjoint hp hf hu_disj
          (fun x hx => hball_sub_Icc x (huA hx)) F
  have hMp : M ^ p = 20 * V ^ p / c + 1 := by
    dsimp only [M, p]
    rw [← Real.rpow_mul hM_base.le, mul_one_div_cancel hβ.ne', Real.rpow_one]
  rw [hMp] at hlower
  have hcalc : (20 * V ^ p / c + 1) * (c / 20) = V ^ p + c / 20 := by
    field_simp [hc.ne']
  linarith

/-- Corollary of the Vitali covering criterion stated directly in terms of the variation exponent
`p > 0`: if `exceptionalSet f P (1 / p)` has positive outer Lebesgue measure, then `f` does not
have finite `p`-variation on `[0, P]`. -/
theorem not_hasFinitePVariationOn_of_measure_exceptionalSet_pos
    {E : Type*} [SeminormedAddCommGroup E] {f : ℝ → E} {P p : ℝ}
    (hp : 0 < p) (hmeas : 0 < MeasureTheory.volume (exceptionalSet f P (1 / p))) :
    ¬ HasFinitePVariationOn p f (Set.Icc 0 P) := by
  simpa only [one_div_one_div] using
    not_hasFinitePVariationOn_one_div_of_measure_exceptionalSet_pos (one_div_pos.mpr hp) hmeas

end VitaliCriterion

/-! ### Positive and hypothesis-sharpness witnesses -/

section Witnesses

/-- For `1 < β`, the exceptional set of `id : ℝ → ℝ` on `[0, P]` is all of `[0, P]`. -/
theorem exceptionalSet_id_eq_Icc {P β : ℝ} (hβ : 1 < β) :
    exceptionalSet (id : ℝ → ℝ) P β = Set.Icc 0 P := by
  refine Set.Subset.antisymm (exceptionalSet_subset_Icc id P β) fun x hx => ?_
  rw [mem_exceptionalSet_iff]
  refine ⟨hx, fun M hM ε hε => ?_⟩
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  let h : ℝ := min (ε / 2) ((1 / (2 * M)) ^ (1 / (β - 1)))
  have hh_pos : 0 < h := lt_min (half_pos hε) (Real.rpow_pos_of_pos (by positivity) _)
  have hh_lt : h < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hh_pow : h ^ (β - 1) ≤ 1 / (2 * M) := by
    have h1 : h ≤ (1 / (2 * M)) ^ (1 / (β - 1)) := min_le_right _ _
    have h2 : h ^ (β - 1) ≤ ((1 / (2 * M)) ^ (1 / (β - 1))) ^ (β - 1) :=
      Real.rpow_le_rpow hh_pos.le h1 hβ1.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ1.ne', Real.rpow_one] at h2
  have hnorm : M * |h| ^ β < ‖id (x + h) - id x‖ := by
    rw [id_eq, id_eq, add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos hh_pos]
    calc M * h ^ β
        = M * (h ^ (β - 1) * h ^ (1 : ℝ)) := by
          rw [← Real.rpow_add hh_pos, sub_add_cancel]
      _ ≤ M * ((1 / (2 * M)) * h) := by
          rw [Real.rpow_one]
          gcongr
      _ = h / 2 := by
          field_simp [hM.ne']
      _ < h := half_lt_self hh_pos
  exact ⟨h, by rwa [abs_of_pos hh_pos], by rwa [abs_of_pos hh_pos], hnorm⟩

/-- Concrete positive witness: `id : ℝ → ℝ` on `[0, 1]` has exceptional set `[0, 1]` of
positive Lebesgue measure for `β = 2`, hence fails finite `(1 / 2)`-variation. -/
theorem id_exceptionalSet_witness :
    0 < MeasureTheory.volume (exceptionalSet (id : ℝ → ℝ) 1 2) ∧
      ¬ HasFinitePVariationOn (1 / 2 : ℝ) (id : ℝ → ℝ) (Set.Icc 0 1) := by
  have hset : exceptionalSet (id : ℝ → ℝ) 1 2 = Set.Icc 0 1 :=
    exceptionalSet_id_eq_Icc (by norm_num : (1 : ℝ) < 2)
  have hmeas : 0 < MeasureTheory.volume (exceptionalSet (id : ℝ → ℝ) 1 2) := by
    rw [hset, Real.volume_Icc]
    norm_num
  exact ⟨hmeas, not_hasFinitePVariationOn_one_div_of_measure_exceptionalSet_pos
    (by norm_num : (0 : ℝ) < 2) hmeas⟩

/-- Sharpness check 1: every constant function has empty exceptional set, and finite
`(1 / β)`-variation on `[0, P]` for every `β > 0`. -/
theorem exceptionalSet_const_eq_empty {E : Type*} [SeminormedAddCommGroup E]
    (c : E) (P β : ℝ) :
    exceptionalSet (fun _ : ℝ => c) P β = ∅ := by
  ext x
  simp only [mem_exceptionalSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hforall
  obtain ⟨h, hh0, _, hlt⟩ := hforall 1 zero_lt_one 1 zero_lt_one
  rw [sub_self, norm_zero] at hlt
  have hpos : 0 < 1 * |h| ^ β := mul_pos zero_lt_one (Real.rpow_pos_of_pos hh0 β)
  exact (lt_trans hpos hlt).false

/-- Every constant function has empty exceptional set and finite `(1 / β)`-variation (`0 < β`). -/
theorem const_exceptionalSet_sharpness {E : Type*} [SeminormedAddCommGroup E]
    (c : E) (P : ℝ) {β : ℝ} (hβ : 0 < β) :
    exceptionalSet (fun _ : ℝ => c) P β = ∅ ∧
      HasFinitePVariationOn (1 / β) (fun _ : ℝ => c) (Set.Icc 0 P) :=
  ⟨exceptionalSet_const_eq_empty c P β, hasFinitePVariationOn_const (one_div_pos.mpr hβ) c _⟩

/-- Sharpness check 2: at the threshold `β = 1`, `id : ℝ → ℝ` has empty exceptional set and finite
`1`-variation on `[0, P]`. -/
theorem exceptionalSet_id_one_eq_empty (P : ℝ) :
    exceptionalSet (id : ℝ → ℝ) P 1 = ∅ := by
  ext x
  simp only [mem_exceptionalSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hforall
  obtain ⟨h, hh0, _, hlt⟩ := hforall 2 zero_lt_two 1 zero_lt_one
  rw [id_eq, id_eq, add_sub_cancel_left, Real.norm_eq_abs, Real.rpow_one] at hlt
  linarith

/-- At `β = 1`, `id : ℝ → ℝ` has empty exceptional set and finite `1`-variation on `[0, P]`. -/
theorem id_one_exceptionalSet_sharpness (P : ℝ) :
    exceptionalSet (id : ℝ → ℝ) P 1 = ∅ ∧
      HasFinitePVariationOn 1 (id : ℝ → ℝ) (Set.Icc 0 P) := by
  refine ⟨exceptionalSet_id_one_eq_empty P, ?_⟩
  rcases le_or_gt 0 P with hP | hP
  · rw [hasFinitePVariationOn_iff, ePVariationOn_id_Icc le_rfl hP, sub_zero, ENNReal.rpow_one]
    exact ENNReal.ofReal_ne_top
  · rw [Set.Icc_eq_empty_of_lt hP]
    exact hasFinitePVariationOn_empty 1 id

/-- Sharpness check 3: the indicator of `{0}` on `[0, 1]` has nonempty exceptional set `{0}` of
Lebesgue measure `0`, yet finite `(1 / β)`-variation for `0 < β` (confirming that positive
measure—not mere nonemptiness—is the decisive threshold). -/
theorem exceptionalSet_indicator_zero_eq_singleton {β : ℝ} (hβ : 0 < β) :
    exceptionalSet (fun x : ℝ => if x = 0 then (1 : ℝ) else 0) 1 β = {0} := by
  ext x
  simp only [mem_exceptionalSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hforall⟩
    by_contra hx0
    have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    obtain ⟨h, hh0, hh_lt, hlt⟩ := hforall 1 zero_lt_one x hx_pos
    have hxh0 : x + h ≠ 0 := by
      have : |h| < x := hh_lt
      linarith [neg_lt_of_abs_lt this]
    simp only [hx0, ↓reduceIte, hxh0, sub_self, norm_zero] at hlt
    exact (lt_trans (mul_pos zero_lt_one (Real.rpow_pos_of_pos hh0 β)) hlt).false
  · rintro rfl
    refine ⟨⟨le_rfl, zero_le_one⟩, fun M hM ε hε => ?_⟩
    let h : ℝ := min (ε / 2) ((1 / (2 * M)) ^ (1 / β))
    have hh_pos : 0 < h := lt_min (half_pos hε) (Real.rpow_pos_of_pos (by positivity) _)
    have hh_lt : h < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hh_pow : h ^ β ≤ 1 / (2 * M) := by
      have h1 : h ≤ (1 / (2 * M)) ^ (1 / β) := min_le_right _ _
      have h2 : h ^ β ≤ ((1 / (2 * M)) ^ (1 / β)) ^ β :=
        Real.rpow_le_rpow hh_pos.le h1 hβ.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one] at h2
    have hbound : M * |h| ^ β < ‖(if (0 : ℝ) + h = 0 then (1 : ℝ) else 0) - 1‖ := by
      rw [zero_add]
      split_ifs with h0
      · exact absurd h0 hh_pos.ne'
      · rw [zero_sub, norm_neg, norm_one, abs_of_pos hh_pos]
        calc M * h ^ β
            ≤ M * (1 / (2 * M)) := by gcongr
          _ = 1 / 2 := by field_simp [hM.ne']
          _ < 1 := by norm_num
    refine ⟨h, by rwa [abs_of_pos hh_pos], by rwa [abs_of_pos hh_pos], ?_⟩
    simpa only [zero_add, ↓reduceIte] using hbound

/-- For `0 < β`, the indicator of `{0}` on `[0, 1]` has nonempty exceptional set `{0}` of
measure `0` and finite `(1 / β)`-variation. -/
theorem indicator_zero_exceptionalSet_sharpness {β : ℝ} (hβ : 0 < β) :
    MeasureTheory.volume
        (exceptionalSet (fun x : ℝ => if x = 0 then (1 : ℝ) else 0) 1 β) = 0 ∧
      HasFinitePVariationOn (1 / β) (fun x : ℝ => if x = 0 then (1 : ℝ) else 0) (Set.Icc 0 1) := by
  refine ⟨?_, ?_⟩
  · rw [exceptionalSet_indicator_zero_eq_singleton hβ, Real.volume_singleton]
  · refine hasFinitePVariationOn_of_sum_dist_rpow_le (one_div_pos.mpr hβ) (C := 1)
      fun n u hu hus => ?_
    let f : ℝ → ℝ := fun x => if x = 0 then 1 else 0
    have hzr : (0 : ℝ) ^ (1 / β) = 0 := Real.zero_rpow (one_div_ne_zero hβ.ne')
    by_cases h0 : u 0 = 0
    · have hterm : ∀ i ∈ Finset.range n,
          dist (f (u (i + 1))) (f (u i)) ^ (1 / β) ≤
            if u i = 0 ∧ u (i + 1) ≠ 0 then 1 else 0 := by
        intro i hi
        rw [Finset.mem_range] at hi
        by_cases hui : u i = 0
        · by_cases hui1 : u (i + 1) = 0
          · simp only [f, hui, hui1, ↓reduceIte, dist_self, hzr, ne_eq, not_true_eq_false,
              and_false, le_refl]
          · split_ifs with hc
            · simp only [f, hui, hui1, ↓reduceIte, dist_zero_left, Real.norm_eq_abs, abs_one,
                Real.one_rpow, le_refl]
            · exact absurd ⟨hui, hui1⟩ hc
        · have hui1 : u (i + 1) ≠ 0 := by
            have hle := hu hi.le hi (Nat.le_succ i)
            have h0le : 0 ≤ u i := h0 ▸ hu (Nat.zero_le n) hi.le (Nat.zero_le i)
            have hpos : 0 < u i := lt_of_le_of_ne h0le (Ne.symm hui)
            exact (lt_of_lt_of_le hpos hle).ne'
          simp only [f, hui, hui1, ↓reduceIte, dist_self, hzr, false_and, le_refl]
      have hcard : (∑ i ∈ Finset.range n,
          if u i = 0 ∧ u (i + 1) ≠ 0 then (1 : ℝ) else 0) ≤ 1 := by
        have hsub : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n,
            (u i = 0 ∧ u (i + 1) ≠ 0) → (u j = 0 ∧ u (j + 1) ≠ 0) → i = j := by
          intro i hi j hj ⟨hi0, hi1⟩ ⟨hj0, hj1⟩
          rw [Finset.mem_range] at hi hj
          by_contra hij
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have hle : u (i + 1) ≤ u j := hu hi hj.le hlt
            have h0le : 0 ≤ u (i + 1) :=
              h0 ▸ hu (Nat.zero_le n) hi (Nat.zero_le (i + 1))
            rw [hj0] at hle
            exact hi1 (le_antisymm hle h0le)
          · have hle : u (j + 1) ≤ u i := hu hj hi.le hgt
            have h0le : 0 ≤ u (j + 1) :=
              h0 ▸ hu (Nat.zero_le n) hj (Nat.zero_le (j + 1))
            rw [hi0] at hle
            exact hj1 (le_antisymm hle h0le)
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        norm_cast
        exact Finset.card_le_one.mpr fun i hi j hj =>
          hsub i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
            (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      exact (Finset.sum_le_sum hterm).trans hcard
    · have hpos0 : 0 < u 0 := lt_of_le_of_ne (hus 0 (Nat.zero_le n)).1 (Ne.symm h0)
      have hzero : ∀ i ∈ Finset.range n,
          dist (f (u (i + 1))) (f (u i)) ^ (1 / β) = 0 := by
        intro i hi
        rw [Finset.mem_range] at hi
        have hui : u i ≠ 0 := (lt_of_lt_of_le hpos0 (hu (Nat.zero_le n) hi.le (Nat.zero_le i))).ne'
        have hui1 : u (i + 1) ≠ 0 :=
          (lt_of_lt_of_le hpos0 (hu (Nat.zero_le n) hi (Nat.zero_le (i + 1)))).ne'
        simp only [f, hui, hui1, ↓reduceIte, dist_self, hzr]
      rw [Finset.sum_eq_zero hzero]
      exact zero_le_one

end Witnesses

end Papers.arxiv_2608_21146
