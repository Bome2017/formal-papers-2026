module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximiliano Vazquez, "Default-Distance
   Entropy and Metric Dimension in Finite Geometries", arXiv:2608.27788,
   https://arxiv.org/abs/2608.27788. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DualPolarGraph
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.Projectivization.ClassicalPolarSpace
public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2608_27788.DualPolarLower
public import Papers.arxiv_2608_27788.EntropyCodes

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Dual Polar Graphs: Panel Pencils, Bad Panels, and Upper Bound

This module formalizes the simultaneous non-opposition bound,
panel-pencil gate characterization,
bad-panel probability bound, union-bound upper bound, main two-sided metric-dimension theorem,
and `d = 2` non-vacuity witnesses across all five positive-`e` classical types for finite dual
polar graphs $\Gamma(q, d, e)$ from Maximiliano Vazquez, *Default-Distance Entropy and Metric
Dimension in Finite Geometries* (`arXiv:2608.27788`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_27788

open scoped BigOperators
open MeasureTheory ProbabilityTheory Projectivization

/-! ### 1. Simultaneous Non-Opposition -/

section SimultaneousNonOpposition

/-- Upper bound `[m; 1]_q ≤ 2 * q ^ (m - 1)` for `2 ≤ q` and `1 ≤ m`. -/
theorem qBinom_one_le_two_mul_pow {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    ((qBinom q m 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) ^ (m - 1) := by
  have hq_gt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hmul : ((qBinom q m 1 : ℕ) : ℝ) * ((q : ℝ) - 1) = (q : ℝ) ^ m - 1 := by
    have hr := congrArg (Nat.cast : ℕ → ℝ) (qBinom_one_right_mul_sub_one q m)
    rwa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q),
      Nat.cast_sub (Nat.one_le_pow m q (by omega)), Nat.cast_pow, Nat.cast_one] at hr
  have hpow : (q : ℝ) ^ m = (q : ℝ) * (q : ℝ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have h1 : (q : ℝ) * (q : ℝ) ^ (m - 1) ≤ (2 * ((q : ℝ) - 1)) * (q : ℝ) ^ (m - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
  exact le_of_mul_le_mul_right (by linarith) (sub_pos.mpr hq_gt)

/-- Monotonicity of `[m; 1]_q` in `m : ℕ`. -/
theorem qBinom_one_mono (q : ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    qBinom q m₁ 1 ≤ qBinom q m₂ 1 := by
  rw [qBinom_one_right, qBinom_one_right]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma paramE_nonneg (t : ClassicalPolarType) : 0 ≤ t.paramE := by
  cases t <;> norm_num

private lemma isSingularSubspace_sup_of_le_perp {F : Type*} [Field F] [Fintype F]
    {t : ClassicalPolarType} (ht : t.AdmissibleField F) {d : ℕ}
    {A B : Submodule F (ClassicalPolarAmbient F t d)} (hA : IsSingularSubspace ht d A)
    (hB : IsSingularSubspace ht d B) (hAB : B ≤ perpSubmodule ht d A) :
    IsSingularSubspace ht d (A ⊔ B) := by
  rw [isSingularSubspace_iff] at hA hB ⊢
  have hAB0 : ∀ a ∈ A, ∀ b ∈ B, polarEval ht d a b = 0 := fun a ha b hb ↦
    (mem_perpSubmodule_iff ht).mp (hAB hb) a ha
  rintro x hx
  rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
  refine ⟨isSingularVec_add_of_polarEval_eq_zero ht (hA a ha).1 (hB b hb).1 (hAB0 a ha b hb),
    fun y hy ↦ ?_⟩
  rcases Submodule.mem_sup.mp hy with ⟨a', ha', b', hb', rfl⟩
  rw [polarEval_add_left, polarEval_add_right, polarEval_add_right, (hA a ha).2 a' ha',
    hAB0 a ha b' hb', (polarEval_eq_zero_comm ht d a' b).mp (hAB0 a' ha' b hb),
    (hB b hb).2 b' hb', add_zero, add_zero]

private lemma le_perpSubmodule_of_le {F : Type*} [Field F] [Fintype F]
    {t : ClassicalPolarType} (ht : t.AdmissibleField F) {d : ℕ}
    {A B : Submodule F (ClassicalPolarAmbient F t d)} (hB : IsSingularSubspace ht d B)
    (hAB : A ≤ B) : B ≤ perpSubmodule ht d A :=
  fun _ hw ↦ (mem_perpSubmodule_iff ht).mpr fun s hs ↦
    ((isSingularSubspace_iff ht d).mp hB s (hAB hs)).2 _ hw

private lemma finrank_inf_lt_of_ne_gen {F : Type*} [Field F] [Fintype F]
    {t : ClassicalPolarType} (ht : t.AdmissibleField F) {d : ℕ}
    {X Y : SimpleGraph.PolarGenerator ht d} (hne : X ≠ Y) :
    Module.finrank F ↥(X.1 ⊓ Y.1) < d := by
  by_contra! hge
  have hX := (Submodule.finrank_mono (inf_le_left : X.1 ⊓ Y.1 ≤ _)).trans_eq (X.finrank_eq ht)
  have hY := (Submodule.finrank_mono (inf_le_right : X.1 ⊓ Y.1 ≤ _)).trans_eq (Y.finrank_eq ht)
  exact hne <| Subtype.ext <|
    (Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [X.finrank_eq ht]; omega)).symm.trans
      (Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [Y.finrank_eq ht]; omega))

private lemma finrank_inf_eq_zero_of_not_le {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] {A p : Submodule F V} (hp1 : Module.finrank F p = 1)
    (hpA : ¬ p ≤ A) : Module.finrank F ↥(A ⊓ p) = 0 := by
  by_contra hnz
  have hle := (Submodule.finrank_mono (inf_le_right : A ⊓ p ≤ p)).trans_eq hp1
  exact hpA ((Submodule.eq_of_le_of_finrank_eq inf_le_right
    ((Nat.le_antisymm hle (Nat.pos_of_ne_zero hnz)).trans hp1.symm)) ▸ inf_le_left)

private lemma finrank_inf_perp_lt_of_not_le {F : Type*} [Field F] [Fintype F]
    {t : ClassicalPolarType} (ht : t.AdmissibleField F) {d : ℕ}
    {U V : SimpleGraph.PolarGenerator ht d} {p : Submodule F (ClassicalPolarAmbient F t d)}
    (hpU : p ≤ U.1) (hp1 : Module.finrank F p = 1) (hpV : ¬ p ≤ V.1) :
    Module.finrank F ↥(V.1 ⊓ perpSubmodule ht d p) ≤ d - 1 := by
  have hnot : ¬ V.1 ≤ perpSubmodule ht d p := fun hle ↦ by
    have hsup := isSingularSubspace_sup_of_le_perp ht (V.isSingular ht)
      ((U.isSingular ht).mono hpU) fun x hx ↦ (mem_perpSubmodule_iff ht).mpr fun v hv ↦
        (polarEval_eq_zero_comm ht d x v).mp ((mem_perpSubmodule_iff ht).mp (hle hv) x hx)
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq V.1 p
    rw [V.finrank_eq ht, hp1, finrank_inf_eq_zero_of_not_le hp1 hpV, add_zero] at hmod
    have := finrank_le_of_isSingular hsup; omega
  have hlt := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne inf_le_left fun heq ↦ hnot (heq.symm.le.trans inf_le_right))
  rw [V.finrank_eq ht] at hlt; omega

/-- Uniform cardinality bound for simultaneous non-opposition in `dualPolarGraph ht d`:
for `2 ≤ d` and any distinct generators `U ≠ V`, the fraction of generators `Z` meeting both
`U` and `V` is at most `2 * |F| ^ (-e - 1) + 8 * |F| ^ (-2 * e)`. -/
theorem both_nonOpp_card_le {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
    (ht : t.AdmissibleField F) {d : ℕ} (hd : 2 ≤ d)
    {U V : SimpleGraph.PolarGenerator ht d} (hUV : U ≠ V)
    [DecidablePred fun Z : SimpleGraph.PolarGenerator ht d ↦ Z.1 ⊓ U.1 ≠ ⊥ ∧ Z.1 ⊓ V.1 ≠ ⊥] :
    ((Finset.univ.filter fun Z : SimpleGraph.PolarGenerator ht d ↦
        Z.1 ⊓ U.1 ≠ ⊥ ∧ Z.1 ⊓ V.1 ≠ ⊥).card : ℝ) ≤
      (2 * (Fintype.card F : ℝ) ^ (-t.paramE - 1) +
        8 * (Fintype.card F : ℝ) ^ (-2 * t.paramE)) *
        (Fintype.card (SimpleGraph.PolarGenerator ht d) : ℝ) := by
  classical
  let q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let e : ℝ := t.paramE
  let Lines := {L : Submodule F (ClassicalPolarAmbient F t d) // Module.finrank F L = 1}
  have : Finite (ClassicalPolarAmbient F t d) := Module.finite_of_finite F
  have : Finite (Submodule F (ClassicalPolarAmbient F t d)) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  let _ : Fintype Lines := @Fintype.ofFinite _ Subtype.finite
  let Pts : Submodule F (ClassicalPolarAmbient F t d) → Finset Lines := fun W ↦
    Finset.univ.filter fun L : Lines ↦ L.1 ≤ W
  have hPts_card : ∀ W, (Pts W).card = qBinom q (Module.finrank F W) 1 := fun W ↦ by
    let eL : {L : Lines // L ∈ Pts W} ≃
        {L : Submodule F (ClassicalPolarAmbient F t d) // L ≤ W ∧ Module.finrank F L = 1} :=
      ⟨fun ⟨L, hL⟩ ↦ ⟨L.1, (Finset.mem_filter.mp hL).2, L.2⟩,
        fun ⟨L, hLW, hL1⟩ ↦ ⟨⟨L, hL1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLW⟩⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr eL,
      Submodule.natCard_le_and_finrank_eq W 1, Nat.card_eq_fintype_card]
  let Pairs2a : Finset (Lines × Lines) :=
    (Pts (U.1 ⊓ V.1) ×ˢ Pts V.1).filter fun pp ↦ pp.1 ≠ pp.2 ∧ pp.2.1 ≤ perpSubmodule ht d pp.1.1
  let Pairs2b : Finset (Lines × Lines) :=
    ((Pts U.1).filter fun p ↦ ¬ p.1 ≤ V.1).biUnion fun p ↦
      (Pts (V.1 ⊓ perpSubmodule ht d p.1)).image (p, ·)
  let Pairs2 : Finset (Lines × Lines) := Pairs2a ∪ Pairs2b
  let S₁ := (Pts (U.1 ⊓ V.1)).biUnion fun p ↦
    Finset.univ.filter fun Z : SimpleGraph.PolarGenerator ht d ↦ p.1 ≤ Z.1
  let S₂ := Pairs2.biUnion fun pp ↦
    Finset.univ.filter fun Z : SimpleGraph.PolarGenerator ht d ↦ pp.1.1 ⊔ pp.2.1 ≤ Z.1
  have hcov : Finset.univ.filter (fun Z : SimpleGraph.PolarGenerator ht d ↦
      Z.1 ⊓ U.1 ≠ ⊥ ∧ Z.1 ⊓ V.1 ≠ ⊥) ⊆ S₁ ∪ S₂ := by
    intro Z hZ
    obtain ⟨hZU, hZV⟩ := (Finset.mem_filter.mp hZ).2
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZU
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZV
    let p : Lines := ⟨F ∙ u, finrank_span_singleton hu0⟩
    let p' : Lines := ⟨F ∙ v, finrank_span_singleton hv0⟩
    have hpZ : p.1 ≤ Z.1 := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu.1)
    have hpU : p.1 ≤ U.1 := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu.2)
    have hp'Z : p'.1 ≤ Z.1 := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv.1)
    have hp'V : p'.1 ≤ V.1 := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv.2)
    rw [Finset.mem_union]
    by_cases hpp : p = p'
    · exact Or.inl <| Finset.mem_biUnion.mpr ⟨p, by simp [Pts, hpU, hpp ▸ hp'V], by simp [hpZ]⟩
    · have hperp : p'.1 ≤ perpSubmodule ht d p.1 :=
        (le_perpSubmodule_of_le ht (Z.isSingular ht) hpZ).trans' hp'Z
      refine Or.inr <| Finset.mem_biUnion.mpr ⟨(p, p'), Finset.mem_union.mpr ?_,
        by simp [hpZ, hp'Z]⟩
      by_cases hpV : p.1 ≤ V.1
      · exact Or.inl <| by simp [Pairs2a, Pts, hpU, hpV, hp'V, hpp, hperp]
      · exact Or.inr <| Finset.mem_biUnion.mpr
          ⟨p, by simp [Pts, hpU, hpV], Finset.mem_image.mpr ⟨p', by simp [Pts, hp'V, hperp], rfl⟩⟩
  have hpts_le : (Pts (U.1 ⊓ V.1)).card ≤ qBinom q (d - 1) 1 := by
    rw [hPts_card]
    exact qBinom_one_mono q (Nat.le_sub_one_of_lt (finrank_inf_lt_of_ne_gen ht hUV))
  have hS₁_card : S₁.card ≤ qBinom q (d - 1) 1 *
      SimpleGraph.dualPolarResidueCount q (t.qPowE q) (d - 1) :=
    Finset.card_biUnion_le.trans <| by
      rw [Finset.sum_congr rfl fun p hp ↦ by
        rw [SimpleGraph.card_generators_containing_singular ht
          ((U.isSingular ht).mono (((Finset.mem_filter.mp hp).2).trans inf_le_left)), p.2],
        Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hpts_le
  have hPairs2_card : Pairs2.card ≤ 2 * qBinom q (d - 1) 1 * qBinom q d 1 := by
    have h2a : Pairs2a.card ≤ qBinom q (d - 1) 1 * qBinom q d 1 :=
      (Finset.card_filter_le _ _).trans <| by
        rw [Finset.card_product, hPts_card V.1, V.finrank_eq ht]
        exact Nat.mul_le_mul_right _ hpts_le
    have h2b : Pairs2b.card ≤ qBinom q d 1 * qBinom q (d - 1) 1 := by
      refine Finset.card_biUnion_le.trans ?_
      have hterm : ∀ p ∈ (Pts U.1).filter (fun p ↦ ¬ p.1 ≤ V.1),
          ((Pts (V.1 ⊓ perpSubmodule ht d p.1)).image (p, ·)).card ≤ qBinom q (d - 1) 1 :=
        fun p hp ↦ Finset.card_image_le.trans <| by
          rw [hPts_card]; have hp2 := Finset.mem_filter.mp hp
          exact qBinom_one_mono q
            (finrank_inf_perp_lt_of_not_le ht (Finset.mem_filter.mp hp2.1).2 p.2 hp2.2)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _
        ((Finset.card_filter_le _ _).trans_eq (by rw [hPts_card, U.finrank_eq ht]))
    exact (Finset.card_union_le Pairs2a Pairs2b).trans
      ((Nat.add_le_add h2a h2b).trans_eq (by ring))
  have hS₂_card : S₂.card ≤ 2 * qBinom q (d - 1) 1 * qBinom q d 1 *
      SimpleGraph.dualPolarResidueCount q (t.qPowE q) (d - 2) := by
    have hfib : ∀ pp ∈ Pairs2,
        (Finset.univ.filter fun Z : SimpleGraph.PolarGenerator ht d ↦
          pp.1.1 ⊔ pp.2.1 ≤ Z.1).card =
          SimpleGraph.dualPolarResidueCount q (t.qPowE q) (d - 2) := fun ⟨p, p'⟩ hpp ↦ by
      have hcond : p ≠ p' ∧ p.1 ≤ U.1 ∧ p'.1 ≤ V.1 ∧ p'.1 ≤ perpSubmodule ht d p.1 := by
        rcases Finset.mem_union.mp hpp with h | h
        · simp only [Pairs2a, Pts, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and, le_inf_iff] at h
          exact ⟨h.2.1, h.1.1.1, h.1.2, h.2.2⟩
        · simp only [Pairs2b, Pts, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_image, le_inf_iff] at h
          rcases h with ⟨p₀, ⟨hp₀U, hp₀V⟩, p'₀, ⟨hp'₀V, hperp⟩, hpair⟩
          cases hpair; exact ⟨fun heq ↦ hp₀V (heq ▸ hp'₀V), hp₀U, hp'₀V, hperp⟩
      rcases hcond with ⟨hne, hpU, hp'V, hperp⟩
      have hsing := isSingularSubspace_sup_of_le_perp ht
        ((U.isSingular ht).mono hpU) ((V.isSingular ht).mono hp'V) hperp
      have hnot : ¬ p'.1 ≤ p.1 := fun hle ↦
        hne (Subtype.ext (Submodule.eq_of_le_of_finrank_eq hle (p'.2.trans p.2.symm))).symm
      have hdim : Module.finrank F ↥(p.1 ⊔ p'.1) = 2 := by
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq p.1 p'.1
        rwa [p.2, p'.2, finrank_inf_eq_zero_of_not_le p'.2 hnot, add_zero] at hmod
      rw [SimpleGraph.card_generators_containing_singular ht hsing, hdim]
    refine Finset.card_biUnion_le.trans ?_
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hPairs2_card
  let qb1 : ℝ := ((qBinom q (d - 1) 1 : ℕ) : ℝ)
  let qbd : ℝ := ((qBinom q d 1 : ℕ) : ℝ)
  let N1 : ℝ := (SimpleGraph.dualPolarResidueCount q (t.qPowE q) (d - 1) : ℝ)
  let N2 : ℝ := (SimpleGraph.dualPolarResidueCount q (t.qPowE q) (d - 2) : ℝ)
  let Nd : ℝ := (Fintype.card (SimpleGraph.PolarGenerator ht d) : ℝ)
  let f : ℕ → ℝ := fun j ↦ (q : ℝ) ^ (e + (j : ℝ))
  have hcast_le : ((Finset.univ.filter fun Z : SimpleGraph.PolarGenerator ht d ↦
      Z.1 ⊓ U.1 ≠ ⊥ ∧ Z.1 ⊓ V.1 ≠ ⊥).card : ℝ) ≤ qb1 * N1 + 2 * qb1 * qbd * N2 := by
    dsimp only [qb1, qbd, N1, N2]
    exact_mod_cast (Finset.card_le_card hcov).trans
      ((Finset.card_union_le S₁ S₂).trans (Nat.add_le_add hS₁_card hS₂_card))
  have hNd1 : Nd = N1 * (f (d - 1) + 1) := by
    dsimp only [Nd, N1, f]
    rw [SimpleGraph.natCard_polarGenerator ht d, show d = (d - 1) + 1 by omega,
      SimpleGraph.dualPolarResidueCount_succ]
    push_cast; rw [ClassicalPolarType.natCast_qPowE_eq_rpow_paramE ht,
      ← Real.rpow_natCast _ (d - 1), ← Real.rpow_add hq_pos]
  have hN12 : N1 = N2 * (f (d - 2) + 1) := by
    dsimp only [N1, N2, f]
    rw [show d - 1 = (d - 2) + 1 by omega, SimpleGraph.dualPolarResidueCount_succ]
    push_cast; rw [ClassicalPolarType.natCast_qPowE_eq_rpow_paramE ht,
      ← Real.rpow_natCast _ (d - 2), ← Real.rpow_add hq_pos]
  have hqb_d1 : qb1 ≤ 2 * (q : ℝ) ^ (d - 2) := by
    simpa [qb1, show d - 1 - 1 = d - 2 by omega] using
      qBinom_one_le_two_mul_pow hq2 (by omega : 1 ≤ d - 1)
  have hqb_d : qbd ≤ 2 * (q : ℝ) ^ (d - 1) := qBinom_one_le_two_mul_pow hq2 (by omega : 1 ≤ d)
  have hpow1 : (q : ℝ) ^ (-e - 1) * f (d - 1) = (q : ℝ) ^ (d - 2) := by
    dsimp only [f]; rw [← Real.rpow_add hq_pos, ← Real.rpow_natCast]
    congr 1; rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub hd]; push_cast; ring
  have hterm1 : qb1 * N1 ≤ (2 * (q : ℝ) ^ (-e - 1)) * Nd := by
    have hle : qb1 ≤ 2 * (q : ℝ) ^ (-e - 1) * (f (d - 1) + 1) := by
      refine hqb_d1.trans ?_; rw [← hpow1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
    exact (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans_eq (by rw [hNd1]; ring)
  have hterm2 : 2 * qb1 * qbd * N2 ≤ (8 * (q : ℝ) ^ (-2 * e)) * Nd := by
    have hpow2 : (q : ℝ) ^ (-2 * e) * (f (d - 2) * f (d - 1)) =
        (q : ℝ) ^ (d - 2) * (q : ℝ) ^ (d - 1) := by
      dsimp only [f]; rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, ← Real.rpow_natCast,
        ← Real.rpow_natCast, ← Real.rpow_add hq_pos]; congr 1; ring
    have hfl := mul_le_mul (le_add_of_nonneg_right zero_le_one : f (d - 2) ≤ _)
      (le_add_of_nonneg_right zero_le_one : f (d - 1) ≤ _) (Real.rpow_nonneg hq_pos.le _)
      (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hfl (by positivity : 0 ≤ 8 * (q : ℝ) ^ (-2 * e))
    have hm := mul_le_mul hqb_d1 hqb_d (Nat.cast_nonneg _) (by positivity)
    rw [mul_assoc (8 : ℝ), hpow2] at hmul
    exact (mul_le_mul_of_nonneg_right (by linarith :
      2 * qb1 * qbd ≤ 8 * (q : ℝ) ^ (-2 * e) * ((f (d - 2) + 1) * (f (d - 1) + 1)))
      (Nat.cast_nonneg _)).trans_eq (by rw [hNd1, hN12]; ring)
  exact hcast_le.trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-- Uniform probability bound for simultaneous non-opposition under `uniformMeasure` on
`SimpleGraph.PolarGenerator ht d` (`2 ≤ d`, `U ≠ V`). -/
theorem lem_dual_both_uniform {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
    (ht : t.AdmissibleField F) {d : ℕ} (hd : 2 ≤ d)
    [MeasurableSpace (SimpleGraph.PolarGenerator ht d)]
    [DiscreteMeasurableSpace (SimpleGraph.PolarGenerator ht d)]
    {U V : SimpleGraph.PolarGenerator ht d} (hUV : U ≠ V) :
    (@uniformMeasure (SimpleGraph.PolarGenerator ht d) _ ⟨U⟩ _).real
        {Z : SimpleGraph.PolarGenerator ht d | Z.1 ⊓ U.1 ≠ ⊥ ∧ Z.1 ⊓ V.1 ≠ ⊥} ≤
      2 * (Fintype.card F : ℝ) ^ (-t.paramE - 1) +
        8 * (Fintype.card F : ℝ) ^ (-2 * t.paramE) := by
  classical
  let _ : Nonempty (SimpleGraph.PolarGenerator ht d) := ⟨U⟩
  rw [uniformMeasure_real_set]
  exact (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr (both_nonOpp_card_le ht hd hUV)

/-- **Simultaneous non-opposition**: for `d ≥ 2` and `0 < t.paramE`,
simultaneous non-opposition probability is both uniformly bounded by
`2 * |F| ^ (-e - 1) + 8 * |F| ^ (-2 * e)` and uniformly `o(|F| ^ (-e))` as `|F| → ∞` across all
fields `F : Type u` and all distinct generator pairs `U ≠ V`. -/
theorem lem_dual_both.{u} {t : ClassicalPolarType} (he : 0 < t.paramE) {d : ℕ} (hd : 2 ≤ d) :
    (∀ (F : Type u) [Field F] [Fintype F] (ht : t.AdmissibleField F)
      [MeasurableSpace (SimpleGraph.PolarGenerator ht d)]
      [DiscreteMeasurableSpace (SimpleGraph.PolarGenerator ht d)]
      (U V : SimpleGraph.PolarGenerator ht d), U ≠ V →
      (@uniformMeasure (SimpleGraph.PolarGenerator ht d) _ ⟨U⟩ _).real
          {Z : SimpleGraph.PolarGenerator ht d | Z.1 ⊓ U.1 ≠ ⊥ ∧ Z.1 ⊓ V.1 ≠ ⊥} ≤
        2 * (Fintype.card F : ℝ) ^ (-t.paramE - 1) +
          8 * (Fintype.card F : ℝ) ^ (-2 * t.paramE)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Q₀ : ℕ, ∀ (F : Type u) [Field F] [Fintype F]
      (ht : t.AdmissibleField F)
      [MeasurableSpace (SimpleGraph.PolarGenerator ht d)]
      [DiscreteMeasurableSpace (SimpleGraph.PolarGenerator ht d)],
      Q₀ ≤ Fintype.card F → ∀ (U V : SimpleGraph.PolarGenerator ht d), U ≠ V →
      (@uniformMeasure (SimpleGraph.PolarGenerator ht d) _ ⟨U⟩ _).real
          {Z : SimpleGraph.PolarGenerator ht d | Z.1 ⊓ U.1 ≠ ⊥ ∧ Z.1 ⊓ V.1 ≠ ⊥} ≤
        ε * (Fintype.card F : ℝ) ^ (-t.paramE)) := by
  refine ⟨fun F _ _ ht _ _ U V hUV ↦ lem_dual_both_uniform ht hd hUV, fun ε hε ↦ ?_⟩
  have hlim : Filter.Tendsto
      (fun q : ℕ ↦ 2 * (q : ℝ) ^ (-1 : ℝ) + 8 * (q : ℝ) ^ (-t.paramE)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_apply, mul_zero, add_zero] using
      (((tendsto_rpow_neg_atTop one_pos).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2).add
        (((tendsto_rpow_neg_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 8)
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 ε hε)
  refine ⟨Q₀, fun F _ _ ht _ _ hcard U V hUV ↦ (lem_dual_both_uniform ht hd hUV).trans ?_⟩
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsplit : 2 * (Fintype.card F : ℝ) ^ (-t.paramE - 1) +
      8 * (Fintype.card F : ℝ) ^ (-2 * t.paramE) =
      (2 * (Fintype.card F : ℝ) ^ (-1 : ℝ) + 8 * (Fintype.card F : ℝ) ^ (-t.paramE)) *
        (Fintype.card F : ℝ) ^ (-t.paramE) := by
    rw [add_mul, mul_assoc, mul_assoc, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]; ring_nf
  exact hsplit ▸ mul_le_mul_of_nonneg_right (hQ₀ (Fintype.card F) hcard).le
    (Real.rpow_nonneg hqpos.le _)

end SimultaneousNonOpposition

/-! ### 2. Panel Pencils and Gate Characterization -/

section PanelPencilsAndGates

/-- Every panel pencil meets every generator non-trivially. -/
theorem lem_dual_pencil_meets {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
    (ht : t.AdmissibleField F) {d : ℕ} (hd : 1 ≤ d) (H : SimpleGraph.PolarPanel ht d)
    (U : SimpleGraph.PolarGenerator ht d) :
    ∃ W ∈ SimpleGraph.dualPolarPencil ht d H, W.1 ⊓ U.1 ≠ ⊥ :=
  SimpleGraph.exists_dualPolarPencil_inf_ne_bot ht hd H U

/-- A panel `H` is *bad* for a pair `(U, V)` of generators if no generator in its pencil
`dualPolarPencil ht d H` distinguishes `U` from `V`. -/
def IsBadPanel {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
    (ht : t.AdmissibleField F) (d : ℕ) (H : SimpleGraph.PolarPanel ht d)
    (U V : SimpleGraph.PolarGenerator ht d) : Prop :=
  ∀ W ∈ SimpleGraph.dualPolarPencil ht d H,
    (SimpleGraph.dualPolarGraph ht d).dist W U = (SimpleGraph.dualPolarGraph ht d).dist W V

/-- Definitional expansion of `IsBadPanel`. -/
theorem isBadPanel_def {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
    (ht : t.AdmissibleField F) (d : ℕ) (H : SimpleGraph.PolarPanel ht d)
    (U V : SimpleGraph.PolarGenerator ht d) :
    IsBadPanel ht d H U V =
      (∀ W ∈ SimpleGraph.dualPolarPencil ht d H,
        (SimpleGraph.dualPolarGraph ht d).dist W U =
          (SimpleGraph.dualPolarGraph ht d).dist W V) := by rfl

/-- Characterization of `IsBadPanel`. -/
@[simp] theorem isBadPanel_iff {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
    (ht : t.AdmissibleField F) (d : ℕ) (H : SimpleGraph.PolarPanel ht d)
    (U V : SimpleGraph.PolarGenerator ht d) :
    IsBadPanel ht d H U V ↔
      ∀ W ∈ SimpleGraph.dualPolarPencil ht d H,
        (SimpleGraph.dualPolarGraph ht d).dist W U =
          (SimpleGraph.dualPolarGraph ht d).dist W V := by rfl

private lemma inf_panel_inf_perp_aux {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
    (ht : t.AdmissibleField F) {d : ℕ} (H : SimpleGraph.PolarPanel ht d)
    (U : SimpleGraph.PolarGenerator ht d) :
    H.1 ⊓ (U.1 ⊓ perpSubmodule ht d H.1) = U.1 ⊓ H.1 :=
  le_antisymm (le_inf (inf_le_right.trans inf_le_left) inf_le_left)
    (le_inf inf_le_right (le_inf inf_le_left
      (inf_le_right.trans (le_perpSubmodule_of_le ht (H.isSingular ht) le_rfl))))

private lemma finrank_inf_perpSubmodule_panel_aux {F : Type*} [Field F] [Fintype F]
    {t : ClassicalPolarType} (ht : t.AdmissibleField F) {d : ℕ} (hd : 1 ≤ d)
    (H : SimpleGraph.PolarPanel ht d) (U : SimpleGraph.PolarGenerator ht d) :
    Module.finrank F ↥(U.1 ⊓ perpSubmodule ht d H.1) = Module.finrank F ↥(U.1 ⊓ H.1) + 1 := by
  have hH := H.isSingular ht; have hU := U.isSingular ht
  have hsup_le := finrank_le_of_isSingular (isSingularSubspace_sup_of_le_perp ht hH
    (hU.mono inf_le_left) inf_le_right)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq H.1 (U.1 ⊓ perpSubmodule ht d H.1)
  rw [inf_panel_inf_perp_aux ht H U, H.finrank_eq ht] at hmod
  have hHI : perpSubmodule ht d H.1 ≤ perpSubmodule ht d (U.1 ⊓ H.1) := fun _ hv ↦
    (mem_perpSubmodule_iff ht).mpr fun s hs ↦ (mem_perpSubmodule_iff ht).mp hv s hs.2
  have hsup_perp := Submodule.finrank_mono
    (sup_le (le_perpSubmodule_of_le ht hU inf_le_left) hHI)
  have hp1 := finrank_perp_add_finrank_of_isSingular ht hH
  have hp2 := finrank_perp_add_finrank_of_isSingular ht (hU.mono (inf_le_left : U.1 ⊓ H.1 ≤ _))
  have hmod2 := Submodule.finrank_sup_add_finrank_inf_eq U.1 (perpSubmodule ht d H.1)
  rw [U.finrank_eq ht] at hmod2; omega

private lemma isGenerator_dualPolarGate {F : Type*} [Field F] [Fintype F]
    {t : ClassicalPolarType} (ht : t.AdmissibleField F) {d : ℕ} (hd : 1 ≤ d)
    (H : SimpleGraph.PolarPanel ht d) (U : SimpleGraph.PolarGenerator ht d) :
    IsGenerator ht d (H.1 ⊔ (U.1 ⊓ perpSubmodule ht d H.1)) :=
  (isGenerator_iff ht d).mpr ⟨isSingularSubspace_sup_of_le_perp ht (H.isSingular ht)
    ((U.isSingular ht).mono inf_le_left) inf_le_right, by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq H.1 (U.1 ⊓ perpSubmodule ht d H.1)
    have hp := finrank_inf_perpSubmodule_panel_aux ht hd H U
    rw [inf_panel_inf_perp_aux ht H U, H.finrank_eq ht] at hmod; omega⟩

/-- The unique gate generator `H ⊔ (U ⊓ H^⊥)` of `U` on `dualPolarPencil ht d H`. -/
noncomputable def dualPolarGate {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
    (ht : t.AdmissibleField F) {d : ℕ} (hd : 1 ≤ d) (H : SimpleGraph.PolarPanel ht d)
    (U : SimpleGraph.PolarGenerator ht d) : SimpleGraph.PolarGenerator ht d :=
  ⟨H.1 ⊔ (U.1 ⊓ perpSubmodule ht d H.1), isGenerator_dualPolarGate ht hd H U⟩

/-- Underlying subspace of `dualPolarGate`. -/
@[simp] theorem dualPolarGate_val {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
    (ht : t.AdmissibleField F) {d : ℕ} (hd : 1 ≤ d) (H : SimpleGraph.PolarPanel ht d)
    (U : SimpleGraph.PolarGenerator ht d) :
    (dualPolarGate ht hd H U).1 = H.1 ⊔ (U.1 ⊓ perpSubmodule ht d H.1) := by rfl

/-- The gate `dualPolarGate ht hd H U` belongs to `dualPolarPencil ht d H`. -/
theorem dualPolarGate_mem_pencil {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
    (ht : t.AdmissibleField F) {d : ℕ} (hd : 1 ≤ d) (H : SimpleGraph.PolarPanel ht d)
    (U : SimpleGraph.PolarGenerator ht d) :
    dualPolarGate ht hd H U ∈ SimpleGraph.dualPolarPencil ht d H :=
  (SimpleGraph.mem_dualPolarPencil ht d).mpr le_sup_left

private lemma finrank_inf_dualPolarGate {F : Type*} [Field F] [Fintype F]
    {t : ClassicalPolarType} (ht : t.AdmissibleField F) {d : ℕ} (hd : 1 ≤ d)
    (H : SimpleGraph.PolarPanel ht d) (U : SimpleGraph.PolarGenerator ht d) :
    Module.finrank F ↥(U.1 ⊓ (dualPolarGate ht hd H U).1) =
      Module.finrank F ↥(U.1 ⊓ H.1) + 1 := by
  have hle_perp := le_perpSubmodule_of_le ht ((dualPolarGate ht hd H U).isSingular ht)
    (le_sup_left : H.1 ≤ _)
  rw [dualPolarGate_val] at hle_perp ⊢
  rw [le_antisymm (inf_le_inf_left U.1 hle_perp) (le_inf inf_le_left le_sup_right),
    finrank_inf_perpSubmodule_panel_aux ht hd H U]

/-- Graph distance from `U` to its gate `dualPolarGate ht hd H U`. -/
theorem dist_dualPolarGate {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
    (ht : t.AdmissibleField F) {d : ℕ} (hd : 1 ≤ d) (H : SimpleGraph.PolarPanel ht d)
    (U : SimpleGraph.PolarGenerator ht d) :
    (SimpleGraph.dualPolarGraph ht d).dist U (dualPolarGate ht hd H U) =
      d - (Module.finrank F ↥(U.1 ⊓ H.1) + 1) := by
  rw [SimpleGraph.dist_dualPolarGraph, finrank_inf_dualPolarGate]

/-- Every member `W ∈ dualPolarPencil ht d H` distinct from the gate `dualPolarGate ht hd H U`
lies at distance `dist U (dualPolarGate ht hd H U) + 1` from `U`. -/
theorem dist_ne_dualPolarGate {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
    (ht : t.AdmissibleField F) {d : ℕ} (hd : 1 ≤ d) (H : SimpleGraph.PolarPanel ht d)
    (U : SimpleGraph.PolarGenerator ht d) :
    ∀ W ∈ SimpleGraph.dualPolarPencil ht d H, W ≠ dualPolarGate ht hd H U →
      (SimpleGraph.dualPolarGraph ht d).dist U W =
        (SimpleGraph.dualPolarGraph ht d).dist U (dualPolarGate ht hd H U) + 1 := by
  intro W hW hne
  have hHW : H.1 ≤ W.1 := (SimpleGraph.mem_dualPolarPencil ht d).mp hW
  have hsub1 : U.1 ⊓ H.1 ≤ U.1 ⊓ W.1 := inf_le_inf_left U.1 hHW
  have hne_sub : U.1 ⊓ W.1 ≠ U.1 ⊓ perpSubmodule ht d H.1 := fun heq ↦ hne <| Subtype.ext <|
    (Submodule.eq_of_le_of_finrank_eq
      (sup_le hHW (heq ▸ (inf_le_right : U.1 ⊓ W.1 ≤ W.1)) : (dualPolarGate ht hd H U).1 ≤ W.1)
      (((dualPolarGate ht hd H U).finrank_eq ht).trans (W.finrank_eq ht).symm)).symm
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
    (inf_le_inf_left U.1 (le_perpSubmodule_of_le ht (W.isSingular ht) hHW)) hne_sub)
  rw [finrank_inf_perpSubmodule_panel_aux ht hd H U] at hlt
  have hle := Submodule.finrank_mono hsub1
  have hinf : U.1 ⊓ W.1 = U.1 ⊓ H.1 := (Submodule.eq_of_le_of_finrank_eq hsub1 (by omega)).symm
  have hUH := (Submodule.finrank_mono (inf_le_right : U.1 ⊓ H.1 ≤ H.1)).trans_eq (H.finrank_eq ht)
  rw [SimpleGraph.dist_dualPolarGraph, hinf, dist_dualPolarGate]; omega

/-- **Gate characterization of bad panels**: a panel `H` is bad for
`(U, V)` if and only if `U` and `V` share the same gate on `dualPolarPencil ht d H` and lie at the
same distance from that gate. -/
theorem isBadPanel_iff_gate {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
    (ht : t.AdmissibleField F) {d : ℕ} (hd : 1 ≤ d) (H : SimpleGraph.PolarPanel ht d)
    (U V : SimpleGraph.PolarGenerator ht d) :
    IsBadPanel ht d H U V ↔
      dualPolarGate ht hd H U = dualPolarGate ht hd H V ∧
        (SimpleGraph.dualPolarGraph ht d).dist U (dualPolarGate ht hd H U) =
          (SimpleGraph.dualPolarGraph ht d).dist V (dualPolarGate ht hd H V) := by
  let gU := dualPolarGate ht hd H U; let gV := dualPolarGate ht hd H V
  have hgU := dualPolarGate_mem_pencil ht hd H U; have hgV := dualPolarGate_mem_pencil ht hd H V
  refine ⟨fun hbad ↦ ?_, fun ⟨heq, hdist⟩ W hW ↦ ?_⟩
  · have hgg : gU = gV := by
      by_contra hne
      have h1 := dist_ne_dualPolarGate ht hd H U gV hgV (Ne.symm hne)
      have h2 := dist_ne_dualPolarGate ht hd H V gU hgU hne
      have hb1 := hbad gV hgV; have hb2 := hbad gU hgU
      simp_rw [SimpleGraph.dist_comm (u := gV)] at hb1
      simp_rw [SimpleGraph.dist_comm (u := gU)] at hb2
      dsimp only [gU, gV] at h1 h2 hb1 hb2; omega
    have hbg := hbad gU hgU
    simp_rw [SimpleGraph.dist_comm (u := gU)] at hbg
    exact ⟨hgg, hbg.trans (congrArg ((SimpleGraph.dualPolarGraph ht d).dist V) hgg)⟩
  · simp_rw [SimpleGraph.dist_comm (u := W)]
    by_cases hW_gU : W = gU
    · subst hW_gU; simpa [gU, gV, heq] using hdist
    · rw [dist_ne_dualPolarGate ht hd H U W hW hW_gU,
        dist_ne_dualPolarGate ht hd H V W hW fun h ↦ hW_gU (h.trans heq.symm), hdist]

/-- Alias for `isBadPanel_iff_gate`. -/
theorem rem_dual_gates {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
    (ht : t.AdmissibleField F) {d : ℕ} (hd : 1 ≤ d) (H : SimpleGraph.PolarPanel ht d)
    (U V : SimpleGraph.PolarGenerator ht d) :
    IsBadPanel ht d H U V ↔
      dualPolarGate ht hd H U = dualPolarGate ht hd H V ∧
        (SimpleGraph.dualPolarGraph ht d).dist U (dualPolarGate ht hd H U) =
          (SimpleGraph.dualPolarGraph ht d).dist V (dualPolarGate ht hd H V) :=
  isBadPanel_iff_gate ht hd H U V

end PanelPencilsAndGates

/-! ### 3. Bad-Panel Probability Bound -/

section BadPanelProbability

/-- `SimpleGraph.PolarPanel ht d` is always nonempty (`stdSingularPrefix F t d (d - 1)` is a
panel). -/
theorem nonempty_polarPanel {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
    (ht : t.AdmissibleField F) (d : ℕ) : Nonempty (SimpleGraph.PolarPanel ht d) :=
  ⟨⟨stdSingularPrefix F t d (d - 1),
    (isSingularSubspace_stdGenerator ht d).mono (stdSingularPrefix_le_stdGenerator F t d (d - 1)),
    finrank_stdSingularPrefix t (Nat.sub_le d 1)⟩⟩

/-- For every classical polar type `t` and order `2 ≤ q`, `1 ≤ t.qPowE q`. -/
theorem one_le_qPowE (t : ClassicalPolarType) {q : ℕ} (hq : 2 ≤ q) : 1 ≤ t.qPowE q := by
  have hsqrt : 1 ≤ Nat.sqrt q := Nat.sqrt_pos.mpr (by omega)
  cases t with
  | symplectic | parabolic => simpa using (by omega : 1 ≤ q)
  | hyperbolic => simp
  | elliptic => rw [ClassicalPolarType.qPowE_elliptic]; exact Nat.one_le_pow 2 q (by omega)
  | hermitianEven => exact hsqrt
  | hermitianOdd =>
    rw [ClassicalPolarType.qPowE_hermitianOdd]; exact Nat.mul_pos (by omega) hsqrt

/-- Double-counting upper bound on the number of bad panels for `(U, V)` (`2 ≤ d`, `U ≠ V`):
`|{H : IsBadPanel ht d H U V}| ≤ 20 * |F| ^ (-dualPolarAlpha t.paramE) * |PolarPanel ht d|`. -/
theorem bad_panel_card_le {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
    (ht : t.AdmissibleField F) {d : ℕ} (hd : 2 ≤ d)
    {U V : SimpleGraph.PolarGenerator ht d} (hUV : U ≠ V)
    [DecidablePred fun H : SimpleGraph.PolarPanel ht d ↦ IsBadPanel ht d H U V] :
    ((Finset.univ.filter fun H : SimpleGraph.PolarPanel ht d ↦
        IsBadPanel ht d H U V).card : ℝ) ≤
      20 * (Fintype.card F : ℝ) ^ (-dualPolarAlpha t.paramE) *
        (Fintype.card (SimpleGraph.PolarPanel ht d) : ℝ) := by
  classical
  let q : ℕ := Fintype.card F
  have hq_gt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (Fintype.one_lt_card : 1 < q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  let Both := Finset.univ.filter fun W : SimpleGraph.PolarGenerator ht d ↦
    W.1 ⊓ U.1 ≠ ⊥ ∧ W.1 ⊓ V.1 ≠ ⊥
  have hcov : Finset.univ.filter (fun H : SimpleGraph.PolarPanel ht d ↦
      IsBadPanel ht d H U V) ⊆ Both.biUnion fun W ↦
        Finset.univ.filter fun H : SimpleGraph.PolarPanel ht d ↦ H.1 ≤ W.1 := fun H hH ↦ by
    obtain ⟨W, hWp, hWU⟩ := lem_dual_pencil_meets ht (by omega) H U
    have hdistU : (SimpleGraph.dualPolarGraph ht d).dist W U < d := by
      rw [SimpleGraph.dist_dualPolarGraph]
      have : 0 < Module.finrank F ↥(W.1 ⊓ U.1) :=
        Nat.pos_of_ne_zero fun h0 ↦ hWU (Submodule.finrank_eq_zero.mp h0)
      omega
    have hWV : W.1 ⊓ V.1 ≠ ⊥ := fun hbot ↦ by
      rw [(Finset.mem_filter.mp hH).2 W hWp, SimpleGraph.dist_dualPolarGraph, hbot,
        finrank_bot] at hdistU; omega
    exact Finset.mem_biUnion.mpr ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWU, hWV⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (SimpleGraph.mem_dualPolarPencil ht d).mp hWp⟩⟩
  have hfib : ∀ W ∈ Both,
      (Finset.univ.filter fun H : SimpleGraph.PolarPanel ht d ↦ H.1 ≤ W.1).card =
        qBinom q d 1 := fun W _ ↦ by
    let eH : {H : SimpleGraph.PolarPanel ht d //
        H ∈ Finset.univ.filter fun H : SimpleGraph.PolarPanel ht d ↦ H.1 ≤ W.1} ≃
        {H : Submodule F (ClassicalPolarAmbient F t d) //
          H ≤ W.1 ∧ Module.finrank F H = d - 1} :=
      ⟨fun ⟨H, hH⟩ ↦ ⟨H.1, (Finset.mem_filter.mp hH).2, H.finrank_eq ht⟩,
        fun ⟨H, hHW, hHdim⟩ ↦ ⟨⟨H, (W.isSingular ht).mono hHW, hHdim⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHW⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr eH,
      Submodule.natCard_le_and_finrank_eq W.1 (d - 1), W.finrank_eq ht,
      Nat.card_eq_fintype_card, ← qBinom_symm q (by omega : 1 ≤ d)]
  let qbd : ℝ := ((qBinom q d 1 : ℕ) : ℝ)
  have hbad_real : ((Finset.univ.filter fun H : SimpleGraph.PolarPanel ht d ↦
      IsBadPanel ht d H U V).card : ℝ) ≤ (Both.card : ℝ) * qbd := by
    dsimp only [qbd]
    exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans <| by
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul])
  have hdc : (Fintype.card (SimpleGraph.PolarPanel ht d) : ℝ) * ((t.qPowE q : ℝ) + 1) =
      (Fintype.card (SimpleGraph.PolarGenerator ht d) : ℝ) * qbd := by
    dsimp only [qbd]; exact_mod_cast SimpleGraph.card_polarPanel_mul_pencil ht (by omega : 1 ≤ d)
  have hqb_pos : 0 < qbd := Nat.cast_pos.mpr (Nat.qBinom_pos q (by omega : 1 ≤ d))
  have hqPowE_plus_le : (t.qPowE q : ℝ) + 1 ≤ 2 * (q : ℝ) ^ t.paramE := by
    have := Real.one_le_rpow hq_gt.le (paramE_nonneg t)
    rw [ClassicalPolarType.natCast_qPowE_eq_rpow_paramE ht]; linarith
  have hcoeff : (2 * (q : ℝ) ^ (-t.paramE - 1) + 8 * (q : ℝ) ^ (-2 * t.paramE)) *
      ((t.qPowE q : ℝ) + 1) ≤ 20 * (q : ℝ) ^ (-dualPolarAlpha t.paramE) := by
    have hmul_le := mul_le_mul_of_nonneg_left hqPowE_plus_le
      (by positivity : 0 ≤ 2 * (q : ℝ) ^ (-t.paramE - 1) + 8 * (q : ℝ) ^ (-2 * t.paramE))
    have h1 : (q : ℝ) ^ (-t.paramE - 1) * (q : ℝ) ^ t.paramE = (q : ℝ) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hq_pos]; ring_nf
    have h2 : (q : ℝ) ^ (-2 * t.paramE) * (q : ℝ) ^ t.paramE = (q : ℝ) ^ (-t.paramE) := by
      rw [← Real.rpow_add hq_pos]; ring_nf
    have ha1 := Real.rpow_le_rpow_of_exponent_le hq_gt.le
      (neg_le_neg (dualPolarAlpha_le_one t.paramE))
    have hae := Real.rpow_le_rpow_of_exponent_le hq_gt.le
      (neg_le_neg (dualPolarAlpha_le_self t.paramE))
    linarith [hmul_le, show (2 * (q : ℝ) ^ (-t.paramE - 1) + 8 * (q : ℝ) ^ (-2 * t.paramE)) *
      (2 * (q : ℝ) ^ t.paramE) = 4 * (q : ℝ) ^ (-1 : ℝ) + 16 * (q : ℝ) ^ (-t.paramE) by
      linear_combination 4 * h1 + 16 * h2]
  have h1 := mul_le_mul_of_nonneg_right (both_nonOpp_card_le ht hd hUV) hqb_pos.le
  rw [mul_assoc _ _ qbd, ← hdc, mul_comm (Fintype.card (SimpleGraph.PolarPanel ht d) : ℝ),
    ← mul_assoc] at h1
  exact hbad_real.trans (h1.trans (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)))

/-- Ratio form of `bad_panel_card_le`. -/
theorem bad_panel_card_div_le {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
    (ht : t.AdmissibleField F) {d : ℕ} (hd : 2 ≤ d)
    {U V : SimpleGraph.PolarGenerator ht d} (hUV : U ≠ V)
    [DecidablePred fun H : SimpleGraph.PolarPanel ht d ↦ IsBadPanel ht d H U V] :
    ((Finset.univ.filter fun H : SimpleGraph.PolarPanel ht d ↦
        IsBadPanel ht d H U V).card : ℝ) /
      (Fintype.card (SimpleGraph.PolarPanel ht d) : ℝ) ≤
      20 * (Fintype.card F : ℝ) ^ (-dualPolarAlpha t.paramE) := by
  let _ : Nonempty (SimpleGraph.PolarPanel ht d) := nonempty_polarPanel ht d
  exact (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr (bad_panel_card_le ht hd hUV)

/-- **Uniform bad-panel probability bound**: under `uniformMeasure`
on `SimpleGraph.PolarPanel ht d`, `P(H is bad for (U, V)) ≤ 20 * |F| ^ (-min 1 e)` uniformly over
all fields `F`, `d ≥ 2`, and `U ≠ V`. -/
theorem lem_dual_bad_panel_uniform {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
    (ht : t.AdmissibleField F) {d : ℕ} (hd : 2 ≤ d)
    [MeasurableSpace (SimpleGraph.PolarPanel ht d)]
    [DiscreteMeasurableSpace (SimpleGraph.PolarPanel ht d)]
    {U V : SimpleGraph.PolarGenerator ht d} (hUV : U ≠ V) :
    (@uniformMeasure (SimpleGraph.PolarPanel ht d) _ (nonempty_polarPanel ht d) _).real
        {H : SimpleGraph.PolarPanel ht d | IsBadPanel ht d H U V} ≤
      20 * (Fintype.card F : ℝ) ^ (-dualPolarAlpha t.paramE) := by
  classical
  let _ : Nonempty (SimpleGraph.PolarPanel ht d) := nonempty_polarPanel ht d
  rw [uniformMeasure_real_set]; exact bad_panel_card_div_le ht hd hUV

/-- Uniform constant-`20` `O_{d,e}(q ^ (-α))` statement of . -/
theorem lem_dual_bad_panel.{u} (t : ClassicalPolarType) {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] [Fintype F] (ht : t.AdmissibleField F)
        (U V : SimpleGraph.PolarGenerator ht d), U ≠ V →
        ∀ [DecidablePred fun H : SimpleGraph.PolarPanel ht d ↦ IsBadPanel ht d H U V],
          ((Finset.univ.filter fun H : SimpleGraph.PolarPanel ht d ↦
              IsBadPanel ht d H U V).card : ℝ) /
            (Fintype.card (SimpleGraph.PolarPanel ht d) : ℝ) ≤
            C * (Fintype.card F : ℝ) ^ (-dualPolarAlpha t.paramE) :=
  ⟨20, by norm_num, fun _ _ _ ht _ _ hUV _ ↦ bad_panel_card_div_le ht hd hUV⟩

/-- `Asymptotics.IsBigO` form of  along `Filter.atTop` for any family
of admissible fields and distinct generator pairs. -/
theorem lem_dual_bad_panel_isBigO.{u} (t : ClassicalPolarType) {d : ℕ} (hd : 2 ≤ d)
    (F : AdmissiblePolarOrder t → Type u) [∀ q, Field (F q)] [∀ q, Fintype (F q)]
    (ht : ∀ q, t.AdmissibleField (F q))
    (U V : ∀ q, SimpleGraph.PolarGenerator (ht q) d) (hUV : ∀ q, U q ≠ V q)
    [∀ q, MeasurableSpace (SimpleGraph.PolarPanel (ht q) d)]
    [∀ q, DiscreteMeasurableSpace (SimpleGraph.PolarPanel (ht q) d)] :
    (fun q : AdmissiblePolarOrder t ↦
      (@uniformMeasure (SimpleGraph.PolarPanel (ht q) d) _ (nonempty_polarPanel (ht q) d) _).real
        {H : SimpleGraph.PolarPanel (ht q) d | IsBadPanel (ht q) d H (U q) (V q)})
      =O[Filter.atTop]
      (fun q : AdmissiblePolarOrder t ↦ (Fintype.card (F q) : ℝ) ^ (-dualPolarAlpha t.paramE)) :=
  Asymptotics.IsBigO.of_bound 20 (Filter.Eventually.of_forall fun q ↦ by
    rw [Real.norm_of_nonneg MeasureTheory.measureReal_nonneg,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact lem_dual_bad_panel_uniform (ht q) hd (hUV q))

end BadPanelProbability

/-! ### 4. Union-Bound Upper Bound & Main Theorem -/

section UpperBoundAndMainTheorem

private lemma prod_range_rpow_add {q : ℝ} (hq : 0 < q) (e : ℝ) (d : ℕ) :
    ∏ j ∈ Finset.range d, q ^ (e + (j : ℝ)) = q ^ dualPolarExpA d e := by
  rw [← sum_range_add_eq_dualPolarExpA d e]
  induction d with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, ← Real.rpow_add hq]

/-- Exponential upper bound `|PolarGenerator ht d| ≤ 2 ^ d * |F| ^ dualPolarExpA d t.paramE`. -/
theorem card_polarGenerator_le {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
    (ht : t.AdmissibleField F) (d : ℕ) :
    (Fintype.card (SimpleGraph.PolarGenerator ht d) : ℝ) ≤
      (2 : ℝ) ^ d * (Fintype.card F : ℝ) ^ dualPolarExpA d t.paramE := by
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card : 2 ≤ Fintype.card F)
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  rw [SimpleGraph.natCard_polarGenerator ht d, SimpleGraph.dualPolarResidueCount_def,
    Nat.cast_prod]
  have hterm : ∀ j ∈ Finset.range d,
      ((t.qPowE (Fintype.card F) * Fintype.card F ^ j + 1 : ℕ) : ℝ) ≤
        2 * (Fintype.card F : ℝ) ^ (t.paramE + (j : ℝ)) := fun j _ ↦ by
    push_cast
    rw [ClassicalPolarType.natCast_qPowE_eq_rpow_paramE ht,
      ← Real.rpow_natCast _ j, ← Real.rpow_add hq_pos]
    have := Real.one_le_rpow (by linarith) (add_nonneg (paramE_nonneg t) (Nat.cast_nonneg j))
    linarith
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) hterm).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, prod_range_rpow_add hq_pos]

/-- Explicit union-bound estimate on failure probability for `k` independent uniform panels. -/
theorem thm_dual_upper_prob_le {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
    (ht : t.AdmissibleField F) {d : ℕ} (hd : 2 ≤ d) (k : ℕ)
    [MeasurableSpace (Fin k → SimpleGraph.PolarPanel ht d)]
    [DiscreteMeasurableSpace (Fin k → SimpleGraph.PolarPanel ht d)] :
    (@uniformMeasure (Fin k → SimpleGraph.PolarPanel ht d) _
        ⟨fun _ ↦ (nonempty_polarPanel ht d).some⟩ _).real
        {H : Fin k → SimpleGraph.PolarPanel ht d |
          ¬ (SimpleGraph.dualPolarGraph ht d).IsMetricGenerator
              (⋃ i : Fin k, (SimpleGraph.dualPolarPencil ht d (H i) :
                Set (SimpleGraph.PolarGenerator ht d)))} ≤
      ((4 : ℝ) ^ d * (20 : ℝ) ^ k) *
        (Fintype.card F : ℝ) ^
          (2 * dualPolarExpA d t.paramE - (k : ℝ) * dualPolarAlpha t.paramE) := by
  classical
  let Ω := Fin k → SimpleGraph.PolarPanel ht d
  let _ : Nonempty Ω := ⟨fun _ ↦ (nonempty_polarPanel ht d).some⟩
  let _ : Nonempty (SimpleGraph.PolarPanel ht d) := nonempty_polarPanel ht d
  let q : ℕ := Fintype.card F
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let badAll : Set Ω := {H : Ω | ¬ (SimpleGraph.dualPolarGraph ht d).IsMetricGenerator
    (⋃ i : Fin k, (SimpleGraph.dualPolarPencil ht d (H i) :
      Set (SimpleGraph.PolarGenerator ht d)))}
  let Pairs := Finset.univ.filter fun p : SimpleGraph.PolarGenerator ht d ×
    SimpleGraph.PolarGenerator ht d ↦ p.1 ≠ p.2
  let badPair : SimpleGraph.PolarGenerator ht d × SimpleGraph.PolarGenerator ht d → Set Ω :=
    fun p ↦ {H : Ω | ∀ i : Fin k, IsBadPanel ht d (H i) p.1 p.2}
  have hsub : badAll ⊆ ⋃ p ∈ Pairs, badPair p := fun H (hH : ¬ _) ↦ by
    rw [(SimpleGraph.connected_dualPolarGraph ht d).isMetricGenerator_iff_dist] at hH
    push Not at hH; obtain ⟨U, V, hUV, hdist⟩ := hH
    exact Set.mem_iUnion₂.mpr ⟨(U, V), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUV⟩,
      fun i W hW ↦ hdist W (Set.mem_iUnion.mpr ⟨i, hW⟩)⟩
  have hpair_prob : ∀ p ∈ Pairs, (uniformMeasure Ω).real (badPair p) ≤
      (20 : ℝ) ^ k * (q : ℝ) ^ (-(k : ℝ) * dualPolarAlpha t.paramE) := fun p hp ↦ by
    let B := Finset.univ.filter fun M : SimpleGraph.PolarPanel ht d ↦ IsBadPanel ht d M p.1 p.2
    let Bpow : Finset Ω := Fintype.piFinset fun _ : Fin k ↦ B
    have hev : badPair p = (Bpow : Set Ω) := Set.ext fun H ↦
      ⟨fun hH ↦ Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH i⟩),
        fun hH i ↦ (Finset.mem_filter.mp
          (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hH) i)).2⟩
    have hpow := pow_le_pow_left₀ (by positivity)
      (bad_panel_card_div_le ht hd (Finset.mem_filter.mp hp).2) k
    rw [hev, uniformMeasure_real_finset, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_pow, ← div_pow]
    refine hpow.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ (-dualPolarAlpha t.paramE)) k,
      ← Real.rpow_mul hq_pos.le]; ring_nf
  have hunion := (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le Pairs badPair).trans
      ((Finset.sum_le_sum hpair_prob).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])))
  have hPairs_le : (Pairs.card : ℝ) ≤
      (4 : ℝ) ^ d * (q : ℝ) ^ (2 * dualPolarExpA d t.paramE) := by
    have h1 : (Pairs.card : ℝ) ≤ (Fintype.card (SimpleGraph.PolarGenerator ht d) : ℝ) ^ 2 := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq
        (by rw [Finset.card_univ, Fintype.card_prod, sq])
    refine h1.trans
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) (card_polarGenerator_le ht d) 2).trans_eq ?_)
    rw [mul_pow, ← pow_mul, show (2 : ℝ) ^ (d * 2) = (4 : ℝ) ^ d by
        rw [mul_comm, pow_mul]; norm_num,
      ← Real.rpow_natCast ((q : ℝ) ^ dualPolarExpA d t.paramE) 2,
      ← Real.rpow_mul hq_pos.le]; ring_nf
  refine hunion.trans ((mul_le_mul_of_nonneg_right hPairs_le (by positivity)).trans_eq ?_)
  have hrp : (q : ℝ) ^ (2 * dualPolarExpA d t.paramE) *
      (q : ℝ) ^ (-(k : ℝ) * dualPolarAlpha t.paramE) =
      (q : ℝ) ^ (2 * dualPolarExpA d t.paramE - (k : ℝ) * dualPolarAlpha t.paramE) := by
    rw [← Real.rpow_add hq_pos, sub_eq_add_neg]; ring_nf
  linear_combination ((4 : ℝ) ^ d * (20 : ℝ) ^ k) * hrp

/-- For `0 < t.paramE`, `2 ≤ d`, and `2 * A < k * α`, the failure probability of `k` random
panel pencils is strictly less than `1` for all sufficiently large admissible field orders `q`. -/
theorem thm_dual_upper_prob_lt_one.{u} {t : ClassicalPolarType} (_he : 0 < t.paramE) {d : ℕ}
    (hd : 2 ≤ d) {k : ℕ}
    (hk : 2 * dualPolarExpA d t.paramE < (k : ℝ) * dualPolarAlpha t.paramE) :
    ∃ Q₀ : ℕ, ∀ (F : Type u) [Field F] [Fintype F] (ht : t.AdmissibleField F),
      Q₀ ≤ Fintype.card F →
      ∀ [MeasurableSpace (Fin k → SimpleGraph.PolarPanel ht d)]
        [DiscreteMeasurableSpace (Fin k → SimpleGraph.PolarPanel ht d)],
        (@uniformMeasure (Fin k → SimpleGraph.PolarPanel ht d) _
            ⟨fun _ ↦ (nonempty_polarPanel ht d).some⟩ _).real
            {H : Fin k → SimpleGraph.PolarPanel ht d |
              ¬ (SimpleGraph.dualPolarGraph ht d).IsMetricGenerator
                  (⋃ i : Fin k, (SimpleGraph.dualPolarPencil ht d (H i) :
                    Set (SimpleGraph.PolarGenerator ht d)))} < 1 := by
  have hδ : 0 < (k : ℝ) * dualPolarAlpha t.paramE - 2 * dualPolarExpA d t.paramE := by linarith
  have hlim : Filter.Tendsto (fun q : ℕ ↦ ((4 : ℝ) ^ d * (20 : ℝ) ^ k) *
      (q : ℝ) ^ (2 * dualPolarExpA d t.paramE - (k : ℝ) * dualPolarAlpha t.paramE))
      Filter.atTop (nhds 0) := by
    simpa [neg_sub] using ((tendsto_rpow_neg_atTop hδ).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul ((4 : ℝ) ^ d * (20 : ℝ) ^ k)
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 1 one_pos)
  exact ⟨Q₀, fun F _ _ ht hcard _ _ ↦
    (thm_dual_upper_prob_le ht hd k).trans_lt (hQ₀ (Fintype.card F) hcard)⟩

/-- **Uniform upper bound on metric dimension**: for `0 < t.paramE`,
`d ≥ 2`, and any `k` with `2 * A < k * α`, there exists `Q₀ : ℕ` (independent of `F` and universe
`u`) such that `(dualPolarGraph ht d).metricDim ≤ k * (t.qPowE |F| + 1)` whenever `Q₀ ≤ |F|`. -/
theorem thm_dual_upper_uniform.{u} {t : ClassicalPolarType} (he : 0 < t.paramE) {d : ℕ}
    (hd : 2 ≤ d) {k : ℕ}
    (hk : 2 * dualPolarExpA d t.paramE < (k : ℝ) * dualPolarAlpha t.paramE) :
    ∃ Q₀ : ℕ, ∀ (F : Type u) [Field F] [Fintype F] (ht : t.AdmissibleField F),
      Q₀ ≤ Fintype.card F →
      (SimpleGraph.dualPolarGraph ht d).metricDim ≤ k * (t.qPowE (Fintype.card F) + 1) := by
  obtain ⟨Q₀, hlt1⟩ := thm_dual_upper_prob_lt_one.{u} he hd hk
  refine ⟨Q₀, fun F _ _ ht hcard ↦ ?_⟩
  let Ω := Fin k → SimpleGraph.PolarPanel ht d
  let _ : Nonempty Ω := ⟨fun _ ↦ (nonempty_polarPanel ht d).some⟩
  let _ : MeasurableSpace Ω := ⊤
  have : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  obtain ⟨H, hH⟩ : ∃ H : Ω, (SimpleGraph.dualPolarGraph ht d).IsMetricGenerator
      (⋃ i : Fin k, (SimpleGraph.dualPolarPencil ht d (H i) :
        Set (SimpleGraph.PolarGenerator ht d))) := by
    by_contra hnot; push Not at hnot
    have hlt := hlt1 F ht hcard
    rw [show {H : Ω | ¬ (SimpleGraph.dualPolarGraph ht d).IsMetricGenerator _} = Set.univ from
      Set.eq_univ_iff_forall.mpr hnot, probReal_univ] at hlt
    exact lt_irrefl 1 hlt
  let S := Finset.univ.biUnion fun i : Fin k ↦ SimpleGraph.dualPolarPencil ht d (H i)
  have hS_eq : (S : Set (SimpleGraph.PolarGenerator ht d)) =
      ⋃ i : Fin k, (SimpleGraph.dualPolarPencil ht d (H i) :
        Set (SimpleGraph.PolarGenerator ht d)) := by ext W; simp [S]
  have hS_card : S.card ≤ k * (t.qPowE (Fintype.card F) + 1) :=
    Finset.card_biUnion_le.trans <| by
      simp_rw [SimpleGraph.card_dualPolarPencil ht (by omega : 1 ≤ d), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]; exact le_rfl
  exact (SimpleGraph.metricDim_le_of_isMetricGenerator (hS_eq ▸ hH)).trans hS_card

private lemma norm_le_two_mul_rpow {q : ℕ} (hq : 2 ≤ q) {e : ℝ} (he : 0 ≤ e) {n : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (hn : (n : ℝ) ≤ c * ((q : ℝ) ^ e + 1)) :
    ‖(n : ℝ)‖ ≤ (2 * c) * ‖(q : ℝ) ^ e‖ := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hge : (1 : ℝ) ≤ (q : ℝ) ^ e := Real.one_le_rpow (by linarith) he
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact hn.trans ((mul_le_mul_of_nonneg_left
    (by linarith : (q : ℝ) ^ e + 1 ≤ 2 * (q : ℝ) ^ e) hc).trans_eq (by ring))

/-- **Asymptotic upper bound**: along
`Filter.atTop : Filter (AdmissiblePolarOrder t)`, for `0 < t.paramE`, `d ≥ 2`, and
`2 * A < k * α`, eventually `dualPolarMetricDim t d q ≤ k * (t.qPowE q.1 + 1)`, and in particular
`dualPolarMetricDim t d q = O(q ^ e)`. -/
theorem thm_dual_upper (t : ClassicalPolarType) (he : 0 < t.paramE) (d : ℕ) (hd : 2 ≤ d)
    {k : ℕ} (hk : 2 * dualPolarExpA d t.paramE < (k : ℝ) * dualPolarAlpha t.paramE) :
    (∀ᶠ q : AdmissiblePolarOrder t in Filter.atTop,
        dualPolarMetricDim t d q ≤ k * (t.qPowE q.1 + 1)) ∧
      ((fun q : AdmissiblePolarOrder t ↦ (dualPolarMetricDim t d q : ℝ)) =O[Filter.atTop]
        (fun q : AdmissiblePolarOrder t ↦ (q.1 : ℝ) ^ t.paramE)) := by
  obtain ⟨Q₀, hbound⟩ := thm_dual_upper_uniform.{0} he hd hk
  have hev : ∀ᶠ q : AdmissiblePolarOrder t in Filter.atTop,
      dualPolarMetricDim t d q ≤ k * (t.qPowE q.1 + 1) := by
    filter_upwards [(tendsto_val_admissiblePolarOrder_atTop t).eventually
      (Filter.eventually_ge_atTop Q₀)] with q hq
    obtain ⟨F, _, _, ht, hcard, hdim⟩ := dualPolarMetricDim_eq_metricDim t d q
    simpa only [hcard, hdim] using hbound F ht (hcard.symm ▸ hq)
  refine ⟨hev, Asymptotics.IsBigO.of_bound (2 * (k : ℝ)) ?_⟩
  filter_upwards [hev] with q hq
  obtain ⟨F, _, _, ht, hcard, _⟩ := dualPolarMetricDim_eq_metricDim t d q
  refine norm_le_two_mul_rpow (two_le_coe_admissiblePolarOrder q) he.le (Nat.cast_nonneg k) ?_
  rw [← hcard, ← ClassicalPolarType.natCast_qPowE_eq_rpow_paramE ht, hcard]; exact_mod_cast hq

/-- **Uniform main dual-polar theorem**: two-sided uniform metric
dimension bounds across all admissible finite fields `(F : Type u)`. -/
theorem thm_dual_main_uniform.{u} {t : ClassicalPolarType} (he : 0 < t.paramE) {d : ℕ}
    (hd : 2 ≤ d) :
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∃ Q₀ : ℕ, ∀ (F : Type u) [Field F] [Fintype F] (ht : t.AdmissibleField F),
        Q₀ ≤ Fintype.card F →
        (dualPolarExpA d t.paramE / t.paramE + o (Fintype.card F)) *
            (Fintype.card F : ℝ) ^ t.paramE ≤
          ((SimpleGraph.dualPolarGraph ht d).metricDim : ℝ) ∧
        (SimpleGraph.dualPolarGraph ht d).metricDim ≤
          dualPolarPencilCount d t.paramE * (t.qPowE (Fintype.card F) + 1) := by
  obtain ⟨o, ho, Q₁, hlo⟩ := thm_dual_lower_uniform.{u} he hd
  obtain ⟨Q₂, hhi⟩ := thm_dual_upper_uniform.{u} he hd
    (two_mul_dualPolarExpA_lt_mul_dualPolarAlpha d he)
  exact ⟨o, ho, max Q₁ Q₂, fun F _ _ ht hcard ↦
    ⟨hlo F ht ((le_max_left Q₁ Q₂).trans hcard),
      hhi F ht ((le_max_right Q₁ Q₂).trans hcard)⟩⟩

/-- **Main dual-polar theorem for any admissible field family**: for any
`d ≥ 2`, any positive-`e` classical polar type `t`, and any family of admissible finite fields
`F : AdmissiblePolarOrder t → Type u` of order `q.1`, the metric dimension satisfies the two-sided
`thm:dual-main` bounds and `=Θ[Filter.atTop] (fun q ↦ (q.1 : ℝ) ^ t.paramE)`. -/
theorem thm_dual_main_of_family.{u} {t : ClassicalPolarType} (he : 0 < t.paramE) {d : ℕ}
    (hd : 2 ≤ d) (F : AdmissiblePolarOrder t → Type u) [∀ q, Field (F q)] [∀ q, Fintype (F q)]
    (ht : ∀ q, t.AdmissibleField (F q)) (hcard : ∀ q, Fintype.card (F q) = q.1) :
    (∃ o : AdmissiblePolarOrder t → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ᶠ q in Filter.atTop,
        (dualPolarExpA d t.paramE / t.paramE + o q) * (q.1 : ℝ) ^ t.paramE ≤
          ((SimpleGraph.dualPolarGraph (ht q) d).metricDim : ℝ) ∧
        (SimpleGraph.dualPolarGraph (ht q) d).metricDim ≤
          dualPolarPencilCount d t.paramE * (t.qPowE q.1 + 1)) ∧
    ((fun q : AdmissiblePolarOrder t ↦
        ((SimpleGraph.dualPolarGraph (ht q) d).metricDim : ℝ)) =Θ[Filter.atTop]
      (fun q : AdmissiblePolarOrder t ↦ (q.1 : ℝ) ^ t.paramE)) := by
  obtain ⟨o₀, ho₀, Q₀, hbound⟩ := thm_dual_main_uniform.{u} he hd
  have htwo : ∀ᶠ q : AdmissiblePolarOrder t in Filter.atTop,
      (dualPolarExpA d t.paramE / t.paramE + o₀ q.1) * (q.1 : ℝ) ^ t.paramE ≤
        ((SimpleGraph.dualPolarGraph (ht q) d).metricDim : ℝ) ∧
      (SimpleGraph.dualPolarGraph (ht q) d).metricDim ≤
        dualPolarPencilCount d t.paramE * (t.qPowE q.1 + 1) := by
    filter_upwards [(tendsto_val_admissiblePolarOrder_atTop t).eventually
      (Filter.eventually_ge_atTop Q₀)] with q hq
    simpa only [hcard q] using hbound (F q) (ht q) ((hcard q).symm ▸ hq)
  let c₀ : ℝ := dualPolarExpA d t.paramE / t.paramE
  have hc₀_pos : 0 < c₀ := div_pos (dualPolarExpA_pos (by omega : 1 ≤ d) he) he
  obtain ⟨Q₁, hlo_ev⟩ := thm_dual_lower_uniform_eventually.{u} he hd (ε := c₀ / 2)
    (half_pos hc₀_pos)
  refine ⟨⟨fun q ↦ o₀ q.1, ho₀.comp (tendsto_val_admissiblePolarOrder_atTop t), htwo⟩, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound (2 * (dualPolarPencilCount d t.paramE : ℝ)) ?_
    filter_upwards [htwo] with q hq
    refine norm_le_two_mul_rpow (two_le_coe_admissiblePolarOrder q) he.le (Nat.cast_nonneg _) ?_
    rw [← hcard q, ← ClassicalPolarType.natCast_qPowE_eq_rpow_paramE (ht q), hcard q]
    exact_mod_cast hq.2
  · refine Asymptotics.IsBigO.of_bound (2 / c₀) ?_
    filter_upwards [(tendsto_val_admissiblePolarOrder_atTop t).eventually
      (Filter.eventually_ge_atTop Q₁)] with q hq
    have hlb := hlo_ev (F q) (ht q) ((hcard q).symm ▸ hq)
    have hc₀_ne : c₀ ≠ 0 := hc₀_pos.ne'
    rw [hcard q] at hlb
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hmul := mul_le_mul_of_nonneg_left hlb (by positivity : 0 ≤ 2 / c₀)
    rw [show (2 / c₀) * ((c₀ - c₀ / 2) * (q.1 : ℝ) ^ t.paramE) = (q.1 : ℝ) ^ t.paramE by
      field_simp; ring] at hmul
    exact hmul

/-- **Main dual-polar theorem**: for fixed `d ≥ 2` and classical polar
type `t` with `0 < t.paramE`, along `Filter.atTop : Filter (AdmissiblePolarOrder t)`:
1. `(A / e + o(1)) * q ^ e ≤ dualPolarMetricDim t d q ≤ k_{d, e} * (t.qPowE q + 1)`, and
2. `dualPolarMetricDim t d q = Θ_{d, e}(q ^ e)`. -/
theorem thm_dual_main (t : ClassicalPolarType) (he : 0 < t.paramE) (d : ℕ) (hd : 2 ≤ d) :
    (∃ o : AdmissiblePolarOrder t → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ᶠ q in Filter.atTop,
        (dualPolarExpA d t.paramE / t.paramE + o q) * (q.1 : ℝ) ^ t.paramE ≤
          (dualPolarMetricDim t d q : ℝ) ∧
        dualPolarMetricDim t d q ≤ dualPolarPencilCount d t.paramE * (t.qPowE q.1 + 1)) ∧
    ((fun q : AdmissiblePolarOrder t ↦ (dualPolarMetricDim t d q : ℝ)) =Θ[Filter.atTop]
      (fun q : AdmissiblePolarOrder t ↦ (q.1 : ℝ) ^ t.paramE)) := by
  simp only [dualPolarMetricDim_def]
  exact thm_dual_main_of_family.{0} he hd (canonicalPolarField t)
    (admissibleField_canonicalPolarField t) (card_canonicalPolarField t)

/-- **Symplectic and parabolic specialization (`e = 1`, `k_{d, 1} = d ^ 2 + d + 1`)** of
: for `t = .symplectic` or `t = .parabolic` and `d ≥ 2`,
`(d * (d + 1) / 2 + o(1)) * q ≤ dualPolarMetricDim t d q ≤ (d ^ 2 + d + 1) * (q + 1)` and
`dualPolarMetricDim t d q = Θ_d(q)`. -/
theorem thm_dual_main_symplectic_parabolic {t : ClassicalPolarType}
    (ht : t = .symplectic ∨ t = .parabolic) {d : ℕ} (hd : 2 ≤ d) :
    (∃ o : AdmissiblePolarOrder t → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ᶠ q in Filter.atTop,
        (((d * (d + 1) : ℕ) : ℝ) / 2 + o q) * (q.1 : ℝ) ≤ (dualPolarMetricDim t d q : ℝ) ∧
        dualPolarMetricDim t d q ≤ (d ^ 2 + d + 1) * (q.1 + 1)) ∧
    ((fun q : AdmissiblePolarOrder t ↦ (dualPolarMetricDim t d q : ℝ)) =Θ[Filter.atTop]
      (fun q : AdmissiblePolarOrder t ↦ (q.1 : ℝ))) := by
  have he1 : t.paramE = 1 := by rcases ht with rfl | rfl <;> simp
  have hqpow : ∀ n : ℕ, t.qPowE n = n := fun n ↦ by rcases ht with rfl | rfl <;> simp
  have hA1 : dualPolarExpA d 1 = ((d * (d + 1) : ℕ) : ℝ) / 2 := by
    rw [dualPolarExpA_apply, mul_one, Nat.choose_two_right,
      Nat.cast_div (Nat.dvd_iff_mod_eq_zero.mpr (Nat.even_iff.mp (Nat.even_mul_pred_self d)))
        (by norm_num),
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
  obtain ⟨⟨o, ho, hbound⟩, htheta⟩ := thm_dual_main t (by rw [he1]; exact one_pos) d hd
  refine ⟨⟨o, ho, ?_⟩, ?_⟩
  · filter_upwards [hbound] with q hq
    simpa only [he1, div_one, hA1, Real.rpow_one, dualPolarPencilCount_one, hqpow] using hq
  · simpa only [he1, Real.rpow_one] using htheta

end UpperBoundAndMainTheorem

/-! ### 5. Non-Vacuity Witnesses Across All Five Positive-`e` Classical Types -/

section NonVacuityWitnesses

/-- Intended-domain `d = 2` non-vacuity witness statement for `DualPolarUpper`: positive `e`,
nonempty generators/panels, distinct `U ≠ V` with panel `H` verifying `lem_dual_bad_panel_uniform`
and `rem_dual_gates`, and `=Θ[Filter.atTop]` in `thm_dual_main`. -/
abbrev DualPolarUpperWitness {F : Type*} [Field F] [Fintype F] {t : ClassicalPolarType}
    (ht : t.AdmissibleField F) : Prop :=
  0 < t.paramE ∧ Nonempty (SimpleGraph.PolarGenerator ht 2) ∧
    Nonempty (SimpleGraph.PolarPanel ht 2) ∧
    (∃ (U V : SimpleGraph.PolarGenerator ht 2) (H : SimpleGraph.PolarPanel ht 2),
      let _ : MeasurableSpace (SimpleGraph.PolarPanel ht 2) := ⊤
      have : DiscreteMeasurableSpace (SimpleGraph.PolarPanel ht 2) := ⟨fun _ ↦ trivial⟩
      let _ : Nonempty (SimpleGraph.PolarPanel ht 2) := ⟨H⟩
      U ≠ V ∧ (uniformMeasure (SimpleGraph.PolarPanel ht 2)).real {P | IsBadPanel ht 2 P U V} ≤
          20 * (Fintype.card F : ℝ) ^ (-dualPolarAlpha t.paramE) ∧
      (IsBadPanel ht 2 H U V ↔
        dualPolarGate ht (by decide) H U = dualPolarGate ht (by decide) H V ∧
          (SimpleGraph.dualPolarGraph ht 2).dist U (dualPolarGate ht (by decide) H U) =
            (SimpleGraph.dualPolarGraph ht 2).dist V (dualPolarGate ht (by decide) H V))) ∧
    ((fun q : AdmissiblePolarOrder t ↦ (dualPolarMetricDim t 2 q : ℝ)) =Θ[Filter.atTop]
      (fun q ↦ (q.1 : ℝ) ^ t.paramE))

/-- Generic intended-domain non-vacuity check for rank `d = 2` on any admissible finite field `F`
and positive-`e` classical polar type `t`. -/
theorem dualPolarUpper_witness_of_pos_paramE {F : Type*} [Field F] [Fintype F]
    {t : ClassicalPolarType} (he : 0 < t.paramE) (ht : t.AdmissibleField F) :
    DualPolarUpperWitness ht := by
  let U : SimpleGraph.PolarGenerator ht 2 :=
    ⟨stdGenerator F t 2, isGenerator_stdGenerator ht 2⟩
  let V : SimpleGraph.PolarGenerator ht 2 :=
    ⟨SimpleGraph.oppStdGenerator F t 2, SimpleGraph.isGenerator_oppStdGenerator ht 2⟩
  let H : SimpleGraph.PolarPanel ht 2 := ⟨stdSingularPrefix F t 2 1,
    (isSingularSubspace_stdGenerator ht 2).mono (stdSingularPrefix_le_stdGenerator F t 2 1),
    finrank_stdSingularPrefix t (by decide)⟩
  let _ : MeasurableSpace (SimpleGraph.PolarPanel ht 2) := ⊤
  have : DiscreteMeasurableSpace (SimpleGraph.PolarPanel ht 2) := ⟨fun _ ↦ trivial⟩
  let _ : Nonempty (SimpleGraph.PolarPanel ht 2) := ⟨H⟩
  have hUV : U ≠ V := fun heq ↦ by
    have hbot := SimpleGraph.stdGenerator_inf_oppStdGenerator_eq_bot F t 2
    have h1 : stdGenerator F t 2 = SimpleGraph.oppStdGenerator F t 2 := congrArg Subtype.val heq
    have hdim : Module.finrank F ↥(stdGenerator F t 2) = 2 := U.finrank_eq ht
    rw [← h1, inf_idem] at hbot; rw [hbot, finrank_bot] at hdim; omega
  exact ⟨he, ⟨U⟩, ⟨H⟩, ⟨U, V, H, hUV, lem_dual_bad_panel_uniform ht (by decide) hUV,
    rem_dual_gates ht (by decide) H U V⟩, (thm_dual_main t he 2 (by decide)).2⟩

private lemma exists_gf4_field_sq :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card F = 4 ∧ IsSquare (Fintype.card F) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 2
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num
  exact ⟨F, inferInstance, inferInstance, hcard, hcard ▸ ⟨2, by norm_num⟩⟩

/-- Symplectic non-vacuity witness (`e = 1`) over `ZMod 2` at `d = 2`. -/
theorem exists_dualPolarUpper_witness_symplectic_zmod_two :
    DualPolarUpperWitness SimpleGraph.admissibleField_symplectic_zmod_two :=
  dualPolarUpper_witness_of_pos_paramE (by simp) SimpleGraph.admissibleField_symplectic_zmod_two

/-- Parabolic orthogonal non-vacuity witness (`e = 1`) over `ZMod 2` at `d = 2`. -/
theorem exists_dualPolarUpper_witness_parabolic_zmod_two :
    DualPolarUpperWitness SimpleGraph.admissibleField_parabolic_zmod_two :=
  dualPolarUpper_witness_of_pos_paramE (by simp) SimpleGraph.admissibleField_parabolic_zmod_two

/-- Elliptic orthogonal non-vacuity witness (`e = 2`) over `ZMod 2` at `d = 2`. -/
theorem exists_dualPolarUpper_witness_elliptic_zmod_two :
    DualPolarUpperWitness (ClassicalPolarType.admissibleField_iff.mpr (by decide) :
      ClassicalPolarType.elliptic.AdmissibleField (ZMod 2)) :=
  dualPolarUpper_witness_of_pos_paramE (by simp)
    (ClassicalPolarType.admissibleField_iff.mpr (by decide))

/-- Even-dimensional Hermitian non-vacuity witness (`e = 1 / 2`) over `GaloisField 2 2`
(`|F| = 4`, `IsSquare 4`) at `d = 2`. -/
theorem exists_dualPolarUpper_witness_hermitianEven_gf4 :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F)
      (ht : ClassicalPolarType.hermitianEven.AdmissibleField F),
      Fintype.card F = 4 ∧ IsSquare 4 ∧ DualPolarUpperWitness ht := by
  obtain ⟨F, instF, instFin, hcard, hsq⟩ := exists_gf4_field_sq
  exact ⟨F, instF, instFin, ClassicalPolarType.admissibleField_iff.mpr fun _ ↦ hsq,
    hcard, ⟨2, by norm_num⟩, dualPolarUpper_witness_of_pos_paramE (by simp) _⟩

/-- Odd-dimensional Hermitian non-vacuity witness (`e = 3 / 2`) over `GaloisField 2 2`
(`|F| = 4`, `IsSquare 4`) at `d = 2`. -/
theorem exists_dualPolarUpper_witness_hermitianOdd_gf4 :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F)
      (ht : ClassicalPolarType.hermitianOdd.AdmissibleField F),
      Fintype.card F = 4 ∧ IsSquare 4 ∧ DualPolarUpperWitness ht := by
  obtain ⟨F, instF, instFin, hcard, hsq⟩ := exists_gf4_field_sq
  exact ⟨F, instF, instFin, ClassicalPolarType.admissibleField_iff.mpr fun _ ↦ hsq,
    hcard, ⟨2, by norm_num⟩, dualPolarUpper_witness_of_pos_paramE (by simp) _⟩

end NonVacuityWitnesses

end Papers.arxiv_2608_27788
