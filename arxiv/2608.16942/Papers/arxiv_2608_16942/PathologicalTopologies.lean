module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Istrate, "On the Cauchy-Hamel
   Continuity of Real Functions", arXiv:2608.16942v2, https://arxiv.org/abs/2608.16942v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Topology.Baire.Lemmas
public import Papers.arxiv_2608_16942.Defs

import Mathlib.Data.Finsupp.Encodable
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.WithTopology

/-!
# Pathological Properties of the Topologies $\tau_{\mathbb{Q}}$ and $\tau_{\mathcal{H}}$

This module formalizes the topological properties of $\tau_{\mathbb{Q}}$ and
$\tau_{\mathcal{H}}$ from Gabriel Istrate's paper *"On the Cauchy-Hamel Continuity of Real
Functions"* (`arXiv:2608.16942`), Section `s11_pathological.tex`:

1. **Test #6 (Euclidean nonmeagerness and positive outer Lebesgue measure)**: every nonempty
   $\tau_{\mathbb{Q}}$-open (and hence every nonempty $\tau_{\mathcal{H}}$-open) subset of `ℝ` is
   Euclidean nonmeagre and has nonzero outer Lebesgue measure.
2. **Failure of Baire's theorem in $\tau_{\mathbb{Q}}$ and $\tau_{\mathcal{H}}$**: for every
   Hamel basis `B` of `ℝ` over `ℚ`, the finite-support strata `hamelBoundedSupp B n` are closed
   and nowhere dense in both `tauQ` and `tauH`, making `(ℝ, tauQ)` and `(ℝ, tauH)` meagre in
   themselves.
3. **$Q$-space and $\sigma$-discreteness properties under the Continuum Hypothesis (`CH`)**:
   subsets of `ℚ`-linearly independent sets are `tauQ`-closed, every `ℚ`-linearly independent set
   is `tauH`-closed, and under `Cardinal.ContinuumHypothesis` Banakh–Protasov's countable cover
   of `ℝ \ {0}` by `ℚ`-linearly independent sets implies that `(ℝ, tauQ)` and `(ℝ, tauH)` are
   $Q$-spaces and $\sigma$-discrete spaces, hence not $Q$-set spaces.
4. **Rationals, irrationals, and transcendentals**: `ℝ \ ℚ` and `{x : ℝ | Transcendental ℚ x}` are
   open in both `tauQ` and `tauH`, `(ℝ \ ℚ) ∩ I` is comeagre and proper in every nondegenerate
   Euclidean interval `I`, `ℚ` is nowhere dense in both `tauQ` and `tauH`, and `ℚ` is perfect
   (closed with no isolated points) in `tauQ`.

## Main declarations

* `not_isMeagre_and_volume_ne_zero_of_isOpen_tauQ`,
  `not_isMeagre_and_volume_ne_zero_of_isOpen_tauH`.
* `hamelBoundedSupp_isClosed_tauQ`, `hamelBoundedSupp_interior_eq_empty_tauQ`,
  `hamelBoundedSupp_isNowhereDense_tauQ`, `isMeagre_univ_tauQ`, `isMeagre_univ_withTopology_tauQ`.
* `hamelBoundedSupp_isClosed_tauH`, `hamelBoundedSupp_interior_eq_empty_tauH`,
  `hamelBoundedSupp_isNowhereDense_tauH`, `isMeagre_univ_tauH`, `isMeagre_univ_withTopology_tauH`.
* `isClosed_tauQ_of_subset_linearIndep`, `isClosed_tauH_of_linearIndep`,
  `banach_protasov_partition_rat_linearIndep`,
  `isQSpace_tauQ_of_continuumHypothesis`, `isQSpace_tauH_of_continuumHypothesis`,
  `isSigmaDiscreteSubspace_univ_tauQ_of_continuumHypothesis`,
  `not_isQSetSpace_tauQ_of_continuumHypothesis`,
  `isSigmaDiscreteSubspace_univ_tauH_of_continuumHypothesis`,
  `not_isQSetSpace_tauH_of_continuumHypothesis`.
* `isOpen_irrational_tauQ`, `irrational_inter_interval_comeagre_and_ne`,
  `irrational_inter_openInterval_comeagre_and_ne`,
  `singleton_zero_interval_irrational_inter_not_comeagre`,
  `singleton_sqrt_two_interval_irrational_inter_eq`, `isOpen_irrational_tauH`,
  `isOpen_transcendental_tauQ`, `isOpen_transcendental_tauH`,
  `isNowhereDense_rat_tauQ`, `isClosed_rat_tauQ`, `rat_mem_closure_diff_singleton_tauQ`,
  `isNowhereDense_rat_tauH`.

## Source correspondence

* `s11_pathological.tex`:
  - Test #6 (lines 5–16): `not_isMeagre_and_volume_ne_zero_of_isOpen_tauQ`,
    `not_isMeagre_and_volume_ne_zero_of_isOpen_tauH`.
  - `\label{thm:7.1}`, `\label{prop:7.2}`: `hamelBoundedSupp_isClosed_tauQ`,
    `hamelBoundedSupp_interior_eq_empty_tauQ`, `hamelBoundedSupp_isNowhereDense_tauQ`,
    `isMeagre_univ_tauQ`, `isMeagre_univ_withTopology_tauQ`.
  - `\label{thm:7.3}`, `\label{lem:7.4}`: `hamelBoundedSupp_isClosed_tauH`,
    `hamelBoundedSupp_interior_eq_empty_tauH`, `hamelBoundedSupp_isNowhereDense_tauH`,
    `isMeagre_univ_tauH`, `isMeagre_univ_withTopology_tauH`.
  - `\label{lem:7.6}`: `isClosed_tauQ_of_subset_linearIndep`.
  - `\label{lem:7.7}`: `isClosed_tauH_of_linearIndep`.
  - `\label{thm:7.5}` and Remark (line 148): `banach_protasov_partition_rat_linearIndep`,
    `isQSpace_tauQ_of_continuumHypothesis`, `isQSpace_tauH_of_continuumHypothesis`,
    `isSigmaDiscreteSubspace_univ_tauQ_of_continuumHypothesis`,
    `not_isQSetSpace_tauQ_of_continuumHypothesis`,
    `isSigmaDiscreteSubspace_univ_tauH_of_continuumHypothesis`,
    `not_isQSetSpace_tauH_of_continuumHypothesis`.
  - `\label{thm:7.8}`: `isOpen_irrational_tauQ`, `irrational_inter_interval_comeagre_and_ne`,
    `irrational_inter_openInterval_comeagre_and_ne` (with nondegeneracy hypothesis; see
    Formalization notes below and `singleton_zero_interval_irrational_inter_not_comeagre`,
    `singleton_sqrt_two_interval_irrational_inter_eq`).
  - `\label{thm:7.9}`: `isOpen_irrational_tauH`.
  - `\label{rem:7.10}`: `isOpen_transcendental_tauQ`, `isOpen_transcendental_tauH`.
  - `\label{thm:7.11}` and Remark (line 308): `isNowhereDense_rat_tauQ`, `isClosed_rat_tauQ`,
    `rat_mem_closure_diff_singleton_tauQ`.
  - Rationals nowhere dense in $\tau_{\mathcal{H}}$ (lines 312–328): `isNowhereDense_rat_tauH`.

## Formalization notes

* `s11_pathological.tex`, lines 264–276 (embedded lemmas inside
  the proof of `\label{thm:7.8}`): the text states that `(ℝ \ ℚ) ∩ I` is comeagre in `I` *"for
  every nonempty Euclidean interval `I`"* (line 265), that `(ℝ \ ℚ) ∩ I ≠ I` (line 272), and in
  its proof (line 275) that *"every nonempty interval `I` contains a rational number"*, omitting
  the word *nondegenerate* present elsewhere in the paper (`s02_preliminaries.tex`, line 131;
  `s04_constructions.tex`, lines 51, 63, 132, 142, 232). On singleton intervals `I = {0}` and
  `I = {√2}` these unguarded claims fail (proved formally in
  `singleton_zero_interval_irrational_inter_not_comeagre` and
  `singleton_sqrt_two_interval_irrational_inter_eq`), and
  `irrational_inter_interval_comeagre_and_ne` repairs the gap by requiring
  `(hI_nd : ∃ a ∈ I, ∃ b ∈ I, a < b)`. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2608_16942

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Cardinal Topology

private def withTopologyHomeomorph (t : TopologicalSpace ℝ) :
    @Homeomorph ℝ (WithTopology ℝ t) t inferInstance where
  toEquiv := WithTopology.equiv ℝ t |>.symm
  continuous_toFun := WithTopology.continuous_toTopology t
  continuous_invFun := WithTopology.continuous_ofTopology t

private lemma isMeagre_withTopology_of_isMeagre {t : TopologicalSpace ℝ} {s : Set ℝ}
    (hs : @IsMeagre ℝ t s) :
    IsMeagre (WithTopology.toTopology t '' s) := by
  let e := withTopologyHomeomorph t
  have hind : @Topology.IsInducing ℝ (WithTopology ℝ t) t inferInstance e :=
    @Homeomorph.isInducing ℝ (WithTopology ℝ t) t inferInstance e
  exact @Topology.IsInducing.isMeagre_image ℝ (WithTopology ℝ t) t inferInstance e hind s hs

/-! ### 1. Test #6: Euclidean Nonmeagerness and Positive Outer Lebesgue Measure -/

section TestSix

/-- Every nonempty $\tau_{\mathbb{Q}}$-open subset of `ℝ` is nonmeagre in the Euclidean topology
and has nonzero outer Lebesgue measure. -/
theorem not_isMeagre_and_volume_ne_zero_of_isOpen_tauQ {U : Set ℝ}
    (hU : IsOpen[tauQ] U) (hne : U.Nonempty) :
    ¬ IsMeagre U ∧ MeasureTheory.volume U ≠ 0 := by
  obtain ⟨a, ha⟩ := hne
  have hcov : (Set.univ : Set ℝ) =
      ⋃ q : {q : ℚ // 0 < q}, (fun x : ℝ ↦ a + (q.1 : ℝ) * x) ⁻¹' U := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_preimage, true_iff]
    by_cases hx : x = 0
    · subst hx
      exact ⟨⟨1, one_pos⟩, by simpa using ha⟩
    · obtain ⟨ε, hε, hUε⟩ := (isOpen_tauQ_iff.mp hU) a ha x hx
      obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
      exact ⟨⟨q, Rat.cast_pos.mp hq0⟩, hUε q hq0 hqε⟩
  refine ⟨?_, ?_⟩
  · intro hM
    have hpre : ∀ q : {q : ℚ // 0 < q},
        IsMeagre ((fun x : ℝ ↦ a + (q.1 : ℝ) * x) ⁻¹' U) := by
      intro q
      let e : ℝ ≃ₜ ℝ :=
        (Homeomorph.mulLeft₀ (q.1 : ℝ) (Rat.cast_pos.mpr q.2).ne').trans
          (Homeomorph.addLeft a)
      change IsMeagre (e ⁻¹' U)
      exact hM.preimage_of_isOpenMap e.continuous e.isOpenMap
    have huniv : IsMeagre (Set.univ : Set ℝ) := hcov ▸ isMeagre_iUnion hpre
    exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty huniv
  · intro hV
    have hpre0 : ∀ q : {q : ℚ // 0 < q},
        MeasureTheory.volume ((fun x : ℝ ↦ a + (q.1 : ℝ) * x) ⁻¹' U) = 0 := by
      intro q
      have hpre_eq : (fun x : ℝ ↦ a + (q.1 : ℝ) * x) ⁻¹' U =
          (fun x : ℝ ↦ (q.1 : ℝ) * x) ⁻¹' ((fun y : ℝ ↦ a + y) ⁻¹' U) := rfl
      rw [hpre_eq, Real.volume_preimage_mul_left (Rat.cast_pos.mpr q.2).ne',
        MeasureTheory.measure_preimage_add, hV, mul_zero]
    have huniv0 : MeasureTheory.volume (Set.univ : Set ℝ) = 0 :=
      hcov ▸ measure_iUnion_null hpre0
    rw [Real.volume_univ] at huniv0
    exact ENNReal.top_ne_zero huniv0

/-- Every nonempty $\tau_{\mathcal{H}}$-open subset of `ℝ` is nonmeagre in the Euclidean topology
and has nonzero outer Lebesgue measure. -/
theorem not_isMeagre_and_volume_ne_zero_of_isOpen_tauH {U : Set ℝ}
    (hU : IsOpen[tauH] U) (hne : U.Nonempty) :
    ¬ IsMeagre U ∧ MeasureTheory.volume U ≠ 0 :=
  not_isMeagre_and_volume_ne_zero_of_isOpen_tauQ (isOpen_tauQ_of_isOpen_tauH hU) hne

end TestSix

/-! ### 2. Failure of Baire's Theorem in $\tau_{\mathbb{Q}}$ and $\tau_{\mathcal{H}}$ -/

section Meagerness

private lemma hamelCoord_sum {ι : Type*} (B : Module.Basis ι ℚ ℝ) (b : ι)
    (C : Finset ι) (f : ι → ℝ) :
    hamelCoord B b (∑ c ∈ C, f c) = ∑ c ∈ C, hamelCoord B b (f c) := by
  induction C using Finset.cons_induction with
  | empty => simp
  | cons a C ha ih => simp [Finset.sum_cons, ih]

private lemma hamelCoord_sum_basis {ι : Type*} (B : Module.Basis ι ℚ ℝ)
    {C : Finset ι} {c : ι} (hc : c ∈ C) :
    hamelCoord B c (∑ c' ∈ C, B c') = 1 := by
  classical
  rw [hamelCoord_sum]
  have hterm : ∀ c' ∈ C, hamelCoord B c (B c') = if c' = c then (1 : ℚ) else 0 := by
    intro c' _
    split_ifs with hcc'
    · rw [hcc']; exact hamelCoord_basis_self B c
    · exact hamelCoord_basis_ne B (Ne.symm hcc')
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [hc]

/-- For every Hamel basis `B` and every `n : ℕ`, the bounded-support stratum
`hamelBoundedSupp B n` is $\tau_{\mathbb{Q}}$-closed. -/
theorem hamelBoundedSupp_isClosed_tauQ {ι : Type*} (B : Module.Basis ι ℚ ℝ) (n : ℕ) :
    @IsClosed ℝ tauQ (hamelBoundedSupp B n) := by
  rw [← @isOpen_compl_iff ℝ _ tauQ, isOpen_tauQ_iff]
  intro x hx y _
  have hcard : n + 1 ≤ (hamelSupp B x).card := by
    rw [Set.mem_compl_iff, mem_hamelBoundedSupp, hamelSuppCard_def, not_le] at hx
    exact hx
  have hfin : ∀ S : Finset ι, (∀ b ∈ S, hamelCoord B b x ≠ 0) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < ε →
        ∀ b ∈ S, hamelCoord B b (x + (q : ℝ) * y) ≠ 0 := by
    intro S
    induction S using Finset.cons_induction with
    | empty => intro _; exact ⟨1, zero_lt_one, fun _ _ _ _ hb ↦ False.elim (by simp at hb)⟩
    | cons a S ha ih =>
      intro hS
      obtain ⟨ε₁, hε₁, hε₁_prop⟩ := ih fun b hb ↦ hS b (Finset.mem_cons_of_mem hb)
      have hax : hamelCoord B a x ≠ 0 := hS a (Finset.mem_cons_self a S)
      by_cases hay : hamelCoord B a y = 0
      · refine ⟨ε₁, hε₁, fun q hq0 hq b hb ↦ ?_⟩
        rcases Finset.mem_cons.mp hb with hab | hbS
        · rw [hab]
          simpa [hay] using hax
        · exact hε₁_prop q hq0 hq b hbS
      · have haxR : 0 < |(hamelCoord B a x : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hax)
        have hayR : 0 < |(hamelCoord B a y : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hay)
        let δ : ℝ := |(hamelCoord B a x : ℝ)| / (2 * |(hamelCoord B a y : ℝ)|)
        have hδ : 0 < δ := div_pos haxR (mul_pos two_pos hayR)
        refine ⟨min ε₁ δ, lt_min hε₁ hδ, fun q hq0 hq b hb ↦ ?_⟩
        rcases Finset.mem_cons.mp hb with hab | hbS
        · rw [hab]
          intro hzero
          have hqδ : (q : ℝ) < δ := hq.trans_le (min_le_right _ _)
          have hmul : |(q : ℝ) * (hamelCoord B a y : ℝ)| < |(hamelCoord B a x : ℝ)| / 2 := by
            rw [abs_mul, abs_of_pos hq0]
            calc
              (q : ℝ) * |(hamelCoord B a y : ℝ)| < δ * |(hamelCoord B a y : ℝ)| :=
                mul_lt_mul_of_pos_right hqδ hayR
              _ = |(hamelCoord B a x : ℝ)| / 2 := by
                dsimp [δ]
                field_simp [hayR.ne']
          have hcast : (hamelCoord B a (x + (q : ℝ) * y) : ℝ) = 0 := by
            rw [hzero, Rat.cast_zero]
          rw [hamelCoord_add, hamelCoord_rat_smul, Rat.cast_add, Rat.cast_mul] at hcast
          have heq : (hamelCoord B a x : ℝ) = -((q : ℝ) * (hamelCoord B a y : ℝ)) := by
            linarith
          have habs : |(hamelCoord B a x : ℝ)| = |(q : ℝ) * (hamelCoord B a y : ℝ)| := by
            rw [heq, abs_neg]
          linarith
        · exact hε₁_prop q hq0 (hq.trans_le (min_le_left _ _)) b hbS
  obtain ⟨ε, hε, hε_prop⟩ := hfin (hamelSupp B x) fun b hb ↦ (mem_hamelSupp B).mp hb
  refine ⟨ε, hε, fun q hq0 hq ↦ ?_⟩
  have hsub : hamelSupp B x ⊆ hamelSupp B (x + (q : ℝ) * y) := fun b hb ↦
    (mem_hamelSupp B).mpr (hε_prop q hq0 hq b hb)
  have hle : n + 1 ≤ hamelSuppCard B (x + (q : ℝ) * y) :=
    hcard.trans (Finset.card_le_card hsub)
  rw [Set.mem_compl_iff, mem_hamelBoundedSupp]
  omega

private lemma infinite_of_basis_rat_real {ι : Type*} (B : Module.Basis ι ℚ ℝ) :
    Infinite ι := by
  rw [← not_finite_iff_infinite]
  intro hfin
  have hfin_range : Finite (Set.range B) := Set.finite_range B
  have hinf_range : Infinite (Set.range B) := by
    rw [← Cardinal.aleph0_le_mk_iff, Real.cardinalMk_range_basis_rat_eq_continuum B]
    exact Cardinal.aleph0_lt_continuum.le
  exact hinf_range.not_finite hfin_range

/-- For every Hamel basis `B` and every `n : ℕ`, `hamelBoundedSupp B n` has empty
$\tau_{\mathbb{Q}}$-interior. -/
theorem hamelBoundedSupp_interior_eq_empty_tauQ {ι : Type*} (B : Module.Basis ι ℚ ℝ) (n : ℕ) :
    @interior ℝ tauQ (hamelBoundedSupp B n) = ∅ := by
  have hι : Infinite ι := infinite_of_basis_rat_real B
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  let U : Set ℝ := @interior ℝ tauQ (hamelBoundedSupp B n)
  have hUo : IsOpen[tauQ] U := @isOpen_interior ℝ tauQ _
  have hUsub : U ⊆ hamelBoundedSupp B n := @interior_subset ℝ tauQ _
  have hinf : ((hamelSupp B x : Set ι)ᶜ).Infinite :=
    (Finset.finite_toSet (hamelSupp B x)).infinite_compl
  obtain ⟨C, hCsub, hCcard⟩ := hinf.exists_subset_card_eq (n + 1)
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  let v : ℝ := ∑ c ∈ C, B c
  have hv : v ≠ 0 := by
    obtain ⟨c₀, hc₀⟩ := hCne
    intro hv0
    have h1 := hamelCoord_sum_basis B hc₀
    change hamelCoord B c₀ v = 1 at h1
    rw [hv0, hamelCoord_zero] at h1
    exact zero_ne_one h1
  obtain ⟨ε, hε, hUε⟩ := (isOpen_tauQ_iff.mp hUo) x hx v hv
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
  have hmem : x + (q : ℝ) * v ∈ hamelBoundedSupp B n := hUsub (hUε q hq0 hqε)
  have hC_sub_supp : C ⊆ hamelSupp B (x + (q : ℝ) * v) := by
    intro c hc
    have hc_not : c ∉ hamelSupp B x := by
      have hc' := hCsub hc
      simpa using hc'
    have hcx : hamelCoord B c x = 0 := by
      by_contra hne
      exact hc_not ((mem_hamelSupp B).mpr hne)
    have hq_ne : q ≠ 0 := fun h0 ↦ by simp [h0] at hq0
    rw [mem_hamelSupp, hamelCoord_add, hamelCoord_rat_smul, hcx, zero_add,
      hamelCoord_sum_basis B hc, mul_one]
    exact hq_ne
  have hle : n + 1 ≤ hamelSuppCard B (x + (q : ℝ) * v) := by
    rw [hamelSuppCard_def, ← hCcard]
    exact Finset.card_le_card hC_sub_supp
  rw [mem_hamelBoundedSupp] at hmem
  omega

/-- For every Hamel basis `B` and every `n : ℕ`, `hamelBoundedSupp B n` is nowhere dense in
`(ℝ, tauQ)`. -/
theorem hamelBoundedSupp_isNowhereDense_tauQ {ι : Type*} (B : Module.Basis ι ℚ ℝ) (n : ℕ) :
    @IsNowhereDense ℝ tauQ (hamelBoundedSupp B n) :=
  (@IsClosed.isNowhereDense_iff ℝ tauQ _ (hamelBoundedSupp_isClosed_tauQ B n)).mpr
    (hamelBoundedSupp_interior_eq_empty_tauQ B n)

/-- The space `(ℝ, tauQ)` is meagre in itself. -/
theorem isMeagre_univ_tauQ : @IsMeagre ℝ tauQ Set.univ := by
  let B := Module.Free.chooseBasis ℚ ℝ
  rw [← iUnion_hamelBoundedSupp B]
  exact @isMeagre_iUnion ℝ ℕ tauQ _ _ fun n ↦
    @IsNowhereDense.isMeagre ℝ tauQ _ (hamelBoundedSupp_isNowhereDense_tauQ B n)

/-- `WithTopology ℝ tauQ` is meagre in itself. -/
theorem isMeagre_univ_withTopology_tauQ :
    IsMeagre (Set.univ : Set (WithTopology ℝ tauQ)) := by
  have himg : WithTopology.toTopology tauQ '' (Set.univ : Set ℝ) = Set.univ :=
    Set.image_univ_of_surjective (WithTopology.toTopology_surjective tauQ)
  exact himg ▸ isMeagre_withTopology_of_isMeagre isMeagre_univ_tauQ

/-- For every Hamel basis `B` and every `n : ℕ`, `hamelBoundedSupp B n` is
$\tau_{\mathcal{H}}$-closed. -/
theorem hamelBoundedSupp_isClosed_tauH {ι : Type*} (B : Module.Basis ι ℚ ℝ) (n : ℕ) :
    @IsClosed ℝ tauH (hamelBoundedSupp B n) := by
  rw [← @isOpen_compl_iff ℝ _ tauH, @isOpen_iff_forall_mem_open ℝ tauH]
  intro x hx
  have hcard : n + 1 ≤ (hamelSupp B x).card := by
    rw [Set.mem_compl_iff, mem_hamelBoundedSupp, hamelSuppCard_def, not_le] at hx
    exact hx
  let U : Set ℝ := ⋂ b ∈ hamelSupp B x, (hamelCoordAddMonoidHom B b) ⁻¹' ({(0 : ℝ)}ᶜ : Set ℝ)
  refine ⟨U, ?_, ?_, ?_⟩
  · intro u hu
    rw [Set.mem_compl_iff, mem_hamelBoundedSupp]
    have hsub : hamelSupp B x ⊆ hamelSupp B u := by
      intro b hb
      have hub : (hamelCoordAddMonoidHom B b u) ∈ ({(0 : ℝ)}ᶜ : Set ℝ) := by
        have hu' := Set.mem_iInter.mp hu b
        exact Set.mem_iInter.mp hu' hb
      change (hamelCoord B b u : ℝ) ≠ 0 at hub
      exact (mem_hamelSupp B).mpr (Rat.cast_ne_zero.mp hub)
    have hle : n + 1 ≤ hamelSuppCard B u := hcard.trans (Finset.card_le_card hsub)
    omega
  · have hopen_fin : ∀ S : Finset ι,
        IsOpen[tauH] (⋂ b ∈ S, (hamelCoordAddMonoidHom B b) ⁻¹' ({(0 : ℝ)}ᶜ : Set ℝ)) := by
      intro S
      induction S using Finset.cons_induction with
      | empty =>
        simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
        exact @isOpen_univ ℝ tauH
      | cons a S ha ih =>
        have hcons : (⋂ b ∈ Finset.cons a S ha,
            (hamelCoordAddMonoidHom B b) ⁻¹' ({(0 : ℝ)}ᶜ : Set ℝ)) =
            (hamelCoordAddMonoidHom B a) ⁻¹' ({(0 : ℝ)}ᶜ : Set ℝ) ∩
              ⋂ b ∈ S, (hamelCoordAddMonoidHom B b) ⁻¹' ({(0 : ℝ)}ᶜ : Set ℝ) := by
          ext y
          simp
        rw [hcons]
        refine @IsOpen.inter ℝ tauH _ _ ?_ ih
        exact @IsOpen.preimage ℝ ℝ tauH inferInstance _
          (continuous_tauH_of_addMonoidHom (hamelCoordAddMonoidHom B a))
          ({(0 : ℝ)}ᶜ : Set ℝ) isClosed_singleton.isOpen_compl
    exact hopen_fin (hamelSupp B x)
  · simp only [U, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    intro b hb
    change (hamelCoord B b x : ℝ) ≠ 0
    exact Rat.cast_ne_zero.mpr ((mem_hamelSupp B).mp hb)

/-- For every Hamel basis `B` and every `n : ℕ`, `hamelBoundedSupp B n` has empty
$\tau_{\mathcal{H}}$-interior. -/
theorem hamelBoundedSupp_interior_eq_empty_tauH {ι : Type*} (B : Module.Basis ι ℚ ℝ) (n : ℕ) :
    @interior ℝ tauH (hamelBoundedSupp B n) = ∅ := by
  classical
  have hι : Infinite ι := infinite_of_basis_rat_real B
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  let V : Set ℝ := @interior ℝ tauH (hamelBoundedSupp B n)
  have hVo : IsOpen[tauH] V := @isOpen_interior ℝ tauH _
  have hVsub : V ⊆ hamelBoundedSupp B n := @interior_subset ℝ tauH _
  let W : Set ℝ := (fun w : ℝ ↦ x + w) ⁻¹' V
  have hWo : IsOpen[tauH] W := isOpen_tauH_add_left hVo x
  have h0W : (0 : ℝ) ∈ W := by simpa [W] using hx
  have hWnhds : W ∈ @nhds ℝ tauH 0 := @IsOpen.mem_nhds ℝ tauH _ _ hWo h0W
  obtain ⟨m, H, δ, hδ, hWsub⟩ := mem_nhds_tauH_zero_iff.mp hWnhds
  have hinf : ((hamelSupp B x : Set ι)ᶜ).Infinite :=
    (Finset.finite_toSet (hamelSupp B x)).infinite_compl
  obtain ⟨C, hCsub, hCcard⟩ := hinf.exists_subset_card_eq (n + 1)
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hex_q : ∀ c : ι, ∃ q : ℚ, 0 < q ∧
      ∀ j : Fin m, |(q : ℝ) * H j (B c)| < δ j / ((n : ℝ) + 2) := by
    intro c
    have hfin : ∀ J : Finset (Fin m), ∃ ε : ℝ, 0 < ε ∧
        ∀ j ∈ J, |(1 : ℝ) * H j (B c)| * ε < δ j / ((n : ℝ) + 2) := by
      intro J
      induction J using Finset.cons_induction with
      | empty => exact ⟨1, zero_lt_one, fun _ hj ↦ False.elim (by simp at hj)⟩
      | cons j₀ J hj₀ ih =>
        obtain ⟨ε₁, hε₁, hε₁_prop⟩ := ih
        have hδpos : 0 < δ j₀ / ((n : ℝ) + 2) := div_pos (hδ j₀) (by positivity)
        by_cases hH0 : H j₀ (B c) = 0
        · refine ⟨ε₁, hε₁, fun j hj ↦ ?_⟩
          rcases Finset.mem_cons.mp hj with rfl | hjJ
          · simpa [hH0] using hδpos
          · exact hε₁_prop j hjJ
        · have hHpos : 0 < |H j₀ (B c)| := abs_pos.mpr hH0
          let ε₂ : ℝ := (δ j₀ / ((n : ℝ) + 2)) / (2 * |H j₀ (B c)|)
          have hε₂ : 0 < ε₂ := div_pos hδpos (mul_pos two_pos hHpos)
          refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun j hj ↦ ?_⟩
          rcases Finset.mem_cons.mp hj with rfl | hjJ
          · rw [one_mul]
            calc
              |H j (B c)| * min ε₁ ε₂ ≤ |H j (B c)| * ε₂ :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
              _ = (δ j / ((n : ℝ) + 2)) / 2 := by
                dsimp [ε₂]
                field_simp [hHpos.ne']
              _ < δ j / ((n : ℝ) + 2) := half_lt_self hδpos
          · calc
              |(1 : ℝ) * H j (B c)| * min ε₁ ε₂ ≤ |(1 : ℝ) * H j (B c)| * ε₁ :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)
              _ < δ j / ((n : ℝ) + 2) := hε₁_prop j hjJ
    obtain ⟨ε, hε, hε_prop⟩ := hfin Finset.univ
    obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
    refine ⟨q, Rat.cast_pos.mp hq0, fun j ↦ ?_⟩
    rw [abs_mul, abs_of_pos hq0]
    have hj := hε_prop j (Finset.mem_univ j)
    rw [one_mul] at hj
    calc
      (q : ℝ) * |H j (B c)| ≤ ε * |H j (B c)| :=
        mul_le_mul_of_nonneg_right hqε.le (abs_nonneg _)
      _ = |H j (B c)| * ε := mul_comm _ _
      _ < δ j / ((n : ℝ) + 2) := hj
  choose qf hqf_pos hqf_lt using hex_q
  let w : ℝ := ∑ c ∈ C, (qf c : ℝ) * B c
  have hw_in : w ∈ ⋂ j, H j ⁻¹' Set.Ioo (-δ j) (δ j) := by
    rw [Set.mem_iInter]
    intro j
    rw [Set.mem_preimage, Set.mem_Ioo, ← abs_lt]
    have hHw : H j w = ∑ c ∈ C, (qf c : ℝ) * H j (B c) := by
      dsimp [w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ ↦ Real.addMonoidHom_ratCast_mul (H j) (qf c) (B c)
    rw [hHw]
    calc
      |∑ c ∈ C, (qf c : ℝ) * H j (B c)|
          ≤ ∑ c ∈ C, |(qf c : ℝ) * H j (B c)| := Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _c ∈ C, (δ j / ((n : ℝ) + 2)) :=
        Finset.sum_lt_sum_of_nonempty hCne fun c _ ↦ hqf_lt c j
      _ = ((n : ℝ) + 1) * (δ j / ((n : ℝ) + 2)) := by
        rw [Finset.sum_const, hCcard, nsmul_eq_mul]
        push_cast
        ring
      _ < 1 * δ j := by
        have hlt : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith
        calc
          ((n : ℝ) + 1) * (δ j / ((n : ℝ) + 2))
              = (((n : ℝ) + 1) / ((n : ℝ) + 2)) * δ j := by ring
          _ < 1 * δ j := mul_lt_mul_of_pos_right hlt (hδ j)
      _ = δ j := one_mul _
  have hmem : x + w ∈ hamelBoundedSupp B n := hVsub (hWsub hw_in)
  have hC_sub_supp : C ⊆ hamelSupp B (x + w) := by
    intro c hc
    have hc_not : c ∉ hamelSupp B x := by
      have hc' := hCsub hc
      simpa using hc'
    have hcx : hamelCoord B c x = 0 := by
      by_contra hne
      exact hc_not ((mem_hamelSupp B).mpr hne)
    have hcw : hamelCoord B c w = qf c := by
      dsimp [w]
      rw [hamelCoord_sum]
      have hterm : ∀ c' ∈ C,
          hamelCoord B c ((qf c' : ℝ) * B c') = if c' = c then qf c' else 0 := by
        intro c' _
        rw [hamelCoord_rat_smul]
        split_ifs with hcc'
        · subst hcc'; rw [hamelCoord_basis_self, mul_one]
        · rw [hamelCoord_basis_ne B (Ne.symm hcc'), mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [hc]
    rw [mem_hamelSupp, hamelCoord_add, hcx, zero_add, hcw]
    exact (hqf_pos c).ne'
  have hle : n + 1 ≤ hamelSuppCard B (x + w) := by
    rw [hamelSuppCard_def, ← hCcard]
    exact Finset.card_le_card hC_sub_supp
  rw [mem_hamelBoundedSupp] at hmem
  omega

/-- For every Hamel basis `B` and every `n : ℕ`, `hamelBoundedSupp B n` is nowhere dense in
`(ℝ, tauH)`. -/
theorem hamelBoundedSupp_isNowhereDense_tauH {ι : Type*} (B : Module.Basis ι ℚ ℝ) (n : ℕ) :
    @IsNowhereDense ℝ tauH (hamelBoundedSupp B n) :=
  (@IsClosed.isNowhereDense_iff ℝ tauH _ (hamelBoundedSupp_isClosed_tauH B n)).mpr
    (hamelBoundedSupp_interior_eq_empty_tauH B n)

/-- The space `(ℝ, tauH)` is meagre in itself. -/
theorem isMeagre_univ_tauH : @IsMeagre ℝ tauH Set.univ := by
  let B := Module.Free.chooseBasis ℚ ℝ
  rw [← iUnion_hamelBoundedSupp B]
  exact @isMeagre_iUnion ℝ ℕ tauH _ _ fun n ↦
    @IsNowhereDense.isMeagre ℝ tauH _ (hamelBoundedSupp_isNowhereDense_tauH B n)

/-- `WithTopology ℝ tauH` is meagre in itself. -/
theorem isMeagre_univ_withTopology_tauH :
    IsMeagre (Set.univ : Set (WithTopology ℝ tauH)) := by
  have himg : WithTopology.toTopology tauH '' (Set.univ : Set ℝ) = Set.univ :=
    Set.image_univ_of_surjective (WithTopology.toTopology_surjective tauH)
  exact himg ▸ isMeagre_withTopology_of_isMeagre isMeagre_univ_tauH

end Meagerness

/-! ### 3. Q-Spaces and $\sigma$-Discreteness under the Continuum Hypothesis -/

section QSpaceUnderCH

/-- Every subset `A` of a `ℚ`-linearly independent subset `L ⊆ ℝ` is $\tau_{\mathbb{Q}}$-closed. -/
theorem isClosed_tauQ_of_subset_linearIndep {L A : Set ℝ}
    (hL : LinearIndepOn ℚ id L) (hAL : A ⊆ L) :
    @IsClosed ℝ tauQ A := by
  rw [← @isOpen_compl_iff ℝ _ tauQ, isOpen_tauQ_iff]
  intro x _ y hy
  let S : Submodule ℚ ℝ := Submodule.span ℚ ({x, y} : Set ℝ)
  have hS_fin : Module.Finite ℚ S := Module.Finite.span_of_finite ℚ (Set.toFinite _)
  let f : (L ∩ (S : Set ℝ) : Set ℝ) → S := fun z ↦ ⟨z.1, z.2.2⟩
  have hli_sub : LinearIndependent ℚ ((↑) : (L ∩ (S : Set ℝ) : Set ℝ) → ℝ) :=
    (hL.mono Set.inter_subset_left).linearIndependent
  have hf_comp : S.subtype ∘ f = ((↑) : (L ∩ (S : Set ℝ) : Set ℝ) → ℝ) := rfl
  have hli_S : LinearIndependent ℚ f := hli_sub.of_comp S.subtype
  have hfin_coe : Finite (L ∩ (S : Set ℝ) : Set ℝ) := hli_S.finite
  have hfin_LS : (L ∩ (S : Set ℝ)).Finite := Set.finite_coe_iff.mp hfin_coe
  let φ : ℚ → ℝ := fun q ↦ x + (q : ℝ) * y
  have hφ_inj : Function.Injective φ := by
    intro q₁ q₂ hq
    dsimp [φ] at hq
    have hmul : ((q₁ : ℝ) - (q₂ : ℝ)) * y = 0 := by linarith
    have hq_eq : (q₁ : ℝ) = (q₂ : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hy)
    exact Rat.cast_inj.mp hq_eq
  have hfin_pre : (φ ⁻¹' (L ∩ (S : Set ℝ))).Finite :=
    hfin_LS.preimage hφ_inj.injOn
  have hP_sub : {q : ℚ | 0 < q ∧ φ q ∈ A} ⊆ φ ⁻¹' (L ∩ (S : Set ℝ)) := by
    intro q ⟨_, hqA⟩
    refine ⟨hAL hqA, ?_⟩
    have hxS : x ∈ S := Submodule.subset_span (Set.mem_insert x {y})
    have hyS : y ∈ S := Submodule.subset_span (Set.mem_insert_of_mem x rfl)
    have hqyS : (q : ℝ) * y ∈ S := by
      rw [← Rat.smul_def q y]
      exact S.smul_mem q hyS
    exact S.add_mem hxS hqyS
  have hP_fin : {q : ℚ | 0 < q ∧ φ q ∈ A}.Finite := hfin_pre.subset hP_sub
  by_cases hP_empty : {q : ℚ | 0 < q ∧ φ q ∈ A} = ∅
  · refine ⟨1, zero_lt_one, fun q hq0 _ hqA ↦ ?_⟩
    have hqP : q ∈ {q : ℚ | 0 < q ∧ φ q ∈ A} := ⟨Rat.cast_pos.mp hq0, hqA⟩
    rw [hP_empty] at hqP
    exact False.elim hqP
  · have hP_ne : hP_fin.toFinset.Nonempty := by
      obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr hP_empty
      exact ⟨q, hP_fin.mem_toFinset.mpr hq⟩
    let q₀ : ℚ := hP_fin.toFinset.min' hP_ne
    have hq₀_pos : 0 < q₀ := (hP_fin.mem_toFinset.mp (Finset.min'_mem _ hP_ne)).1
    refine ⟨(q₀ : ℝ), Rat.cast_pos.mpr hq₀_pos, fun q hq0 hq hqA ↦ ?_⟩
    have hq_mem : q ∈ hP_fin.toFinset :=
      hP_fin.mem_toFinset.mpr ⟨Rat.cast_pos.mp hq0, hqA⟩
    have hq₀_le : q₀ ≤ q := Finset.min'_le _ q hq_mem
    have hq₀_leR : (q₀ : ℝ) ≤ (q : ℝ) := Rat.cast_le.mpr hq₀_le
    linarith

/-- Every `ℚ`-linearly independent subset `L ⊆ ℝ` is $\tau_{\mathcal{H}}$-closed. -/
theorem isClosed_tauH_of_linearIndep {L : Set ℝ} (hL : LinearIndepOn ℚ id L) :
    @IsClosed ℝ tauH L := by
  classical
  rw [← @isOpen_compl_iff ℝ _ tauH, @isOpen_iff_forall_mem_open ℝ tauH]
  intro x hxL
  have hxL' : x ∉ L := hxL
  let S : Submodule ℚ ℝ := Submodule.span ℚ (Set.range ((↑) : L → ℝ))
  let b : Module.Basis L ℚ S := Module.Basis.span hL.linearIndependent
  have hb_apply : ∀ l : L, (b l : ℝ) = l.1 := fun l ↦ by
    rw [Module.Basis.span_apply]
  have extend_eval : ∀ (g : L → ℝ),
      ∃ H : ℝ →+ ℝ, (∀ l ∈ L, ∃ hl : l ∈ L, H l = g ⟨l, hl⟩) ∧
        ∀ (c : L →₀ ℚ) (y : ℝ), y = ∑ l ∈ c.support, (c l : ℝ) * l.1 →
          H y = ∑ l ∈ c.support, (c l : ℝ) * g l := by
    intro g
    let f : S →ₗ[ℚ] ℝ := b.constr ℚ g
    obtain ⟨H, hHS⟩ := f.exists_extend
    refine ⟨H.toAddMonoidHom, fun l hl ↦ ⟨hl, ?_⟩, fun c y hy ↦ ?_⟩
    · have hlS : l ∈ S := Submodule.subset_span ⟨⟨l, hl⟩, rfl⟩
      have hbl : b ⟨l, hl⟩ = ⟨l, hlS⟩ := by ext; simp [hb_apply]
      calc
        H l = H (S.subtype ⟨l, hlS⟩) := rfl
        _ = (H ∘ₗ S.subtype) ⟨l, hlS⟩ := rfl
        _ = f ⟨l, hlS⟩ := by rw [hHS]
        _ = f (b ⟨l, hl⟩) := by rw [hbl]
        _ = g ⟨l, hl⟩ := b.constr_basis ℚ g ⟨l, hl⟩
    · subst hy
      change H (∑ l ∈ c.support, (c l : ℝ) * l.1) = ∑ l ∈ c.support, (c l : ℝ) * g l
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [show H ((c l : ℝ) * l.1) = (c l : ℝ) * H l.1 from
        Real.addMonoidHom_ratCast_mul H.toAddMonoidHom (c l) l.1]
      have hlS : l.1 ∈ S := Submodule.subset_span ⟨l, rfl⟩
      have hbl : b l = ⟨l.1, hlS⟩ := by ext; simp [hb_apply]
      have hHl : H l.1 = g l := by
        calc
          H l.1 = H (S.subtype ⟨l.1, hlS⟩) := rfl
          _ = (H ∘ₗ S.subtype) ⟨l.1, hlS⟩ := rfl
          _ = f ⟨l.1, hlS⟩ := by rw [hHS]
          _ = f (b l) := by rw [hbl]
          _ = g l := b.constr_basis ℚ g l
      rw [hHl]
  by_cases hx0 : x = 0
  · subst hx0
    obtain ⟨H, hHL, _⟩ := extend_eval (fun _ : L ↦ (1 : ℝ))
    refine ⟨H ⁻¹' Set.Ioo (-1 / 2) (1 / 2), ?_, ?_, ?_⟩
    · intro l hl hlL
      obtain ⟨_, hHl⟩ := hHL l hlL
      rw [Set.mem_preimage, hHl, Set.mem_Ioo] at hl
      norm_num at hl
    · exact @IsOpen.preimage ℝ ℝ tauH inferInstance H
        (continuous_tauH_of_addMonoidHom H) (Set.Ioo (-1 / 2) (1 / 2)) isOpen_Ioo
    · simp only [Set.mem_preimage, map_zero, Set.mem_Ioo]
      norm_num
  · by_cases hxS : x ∈ S
    · let c : L →₀ ℚ := b.repr ⟨x, hxS⟩
      have hsum_x : x = ∑ l ∈ c.support, (c l : ℝ) * l.1 := by
        have hrepr := congrArg Subtype.val (b.linearCombination_repr ⟨x, hxS⟩)
        rw [Finsupp.linearCombination_apply] at hrepr
        change (∑ l ∈ c.support, c l • b l : S).1 = x at hrepr
        rw [Submodule.coe_sum] at hrepr
        refine hrepr.symm.trans (Finset.sum_congr rfl fun l _ ↦ ?_)
        rw [SetLike.val_smul, Rat.smul_def, hb_apply]
      have hne_c : c ≠ 0 := by
        intro hc0
        rw [hc0, Finsupp.support_zero, Finset.sum_empty] at hsum_x
        exact hx0 hsum_x
      have hsupp_ne : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne_c
      rcases Nat.lt_or_ge c.support.card 2 with hlt2 | hge2
      · have hcard1 : c.support.card = 1 := by
          have hpos : 0 < c.support.card := Finset.card_pos.mpr hsupp_ne
          omega
        obtain ⟨l₀, hl₀⟩ := Finset.card_eq_one.mp hcard1
        have hq0_ne : c l₀ ≠ 1 := by
          intro hq1
          rw [hl₀, Finset.sum_singleton, hq1, Rat.cast_one, one_mul] at hsum_x
          exact hxL' (hsum_x.symm ▸ l₀.2)
        obtain ⟨H, hHL, hHx⟩ := extend_eval (fun _ : L ↦ (1 : ℝ))
        have hHx_eq : H x = (c l₀ : ℝ) := by
          rw [hHx c x hsum_x, hl₀, Finset.sum_singleton, mul_one]
        refine ⟨H ⁻¹' ({(1 : ℝ)}ᶜ : Set ℝ), ?_, ?_, ?_⟩
        · intro l hl hlL
          obtain ⟨_, hHl⟩ := hHL l hlL
          rw [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff] at hl
          exact hl hHl
        · exact @IsOpen.preimage ℝ ℝ tauH inferInstance H
            (continuous_tauH_of_addMonoidHom H) ({(1 : ℝ)}ᶜ : Set ℝ)
            isClosed_singleton.isOpen_compl
        · rw [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, hHx_eq]
          intro h1
          exact hq0_ne (Rat.cast_inj.mp (h1.trans Rat.cast_one.symm))
      · obtain ⟨l₁, hl₁⟩ := hsupp_ne
        have herase_ne : (c.support.erase l₁).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hl₁]
          omega
        obtain ⟨l₂, hl₂_erase⟩ := herase_ne
        have hl₂_ne : l₂ ≠ l₁ := Finset.ne_of_mem_erase hl₂_erase
        have hl₂ : l₂ ∈ c.support := Finset.mem_of_mem_erase hl₂_erase
        have hq₁_ne : (c l₁ : ℝ) ≠ 0 :=
          Rat.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hl₁)
        have hq₂_ne : (c l₂ : ℝ) ≠ 0 :=
          Rat.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hl₂)
        let q₁ : ℝ := c l₁
        let q₂ : ℝ := c l₂
        let F : Finset ℝ := {-q₂ / q₁, (1 - q₂) / q₁, -q₂ / (q₁ - 1)}
        have hdiff_ne : ((Set.univ : Set ℝ) \ (F : Set ℝ)).Nonempty :=
          (Set.infinite_univ.sdiff F.finite_toSet).nonempty
        obtain ⟨t, _, htF⟩ := hdiff_ne
        have htF' : t ∉ F := htF
        let g : L → ℝ := fun l ↦ if l = l₁ then t else if l = l₂ then 1 else 0
        obtain ⟨H, hHL, hHx⟩ := extend_eval g
        have hHx_eq : H x = q₁ * t + q₂ := by
          rw [hHx c x hsum_x, ← Finset.add_sum_erase _ _ hl₁,
            ← Finset.add_sum_erase _ _ hl₂_erase]
          have h0 : ∑ l ∈ (c.support.erase l₁).erase l₂, (c l : ℝ) * g l = 0 := by
            refine Finset.sum_eq_zero fun l hl ↦ ?_
            have hne₂ : l ≠ l₂ := Finset.ne_of_mem_erase hl
            have hne₁ : l ≠ l₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
            simp [g, hne₁, hne₂]
          have hgl₁ : g l₁ = t := by simp [g]
          have hgl₂ : g l₂ = 1 := by simp [g, hl₂_ne]
          rw [hgl₁, hgl₂, h0]
          dsimp [q₁, q₂]
          ring
        have hHx_not : H x ∉ ({0, 1, t} : Set ℝ) := by
          rw [hHx_eq]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rintro (h0 | h1 | ht)
          · have hteq : t = -q₂ / q₁ := by
              rw [eq_div_iff hq₁_ne]
              linarith
            exact htF' (by simp [F, hteq])
          · have hteq : t = (1 - q₂) / q₁ := by
              rw [eq_div_iff hq₁_ne]
              linarith
            exact htF' (by simp [F, hteq])
          · by_cases hq₁1 : q₁ = 1
            · rw [hq₁1, one_mul] at ht
              exact hq₂_ne (by linarith)
            · have hsub1 : q₁ - 1 ≠ 0 := sub_ne_zero.mpr hq₁1
              have hteq : t = -q₂ / (q₁ - 1) := by
                rw [eq_div_iff hsub1]
                linarith
              exact htF' (by simp [F, hteq])
        have hF_closed : IsClosed ({0, 1, t} : Set ℝ) :=
          (Set.Finite.insert 0 (Set.Finite.insert 1 (Set.finite_singleton t))).isClosed
        refine ⟨H ⁻¹' (({0, 1, t} : Set ℝ)ᶜ), ?_, ?_, ?_⟩
        · intro l hl hlL
          obtain ⟨_, hHl⟩ := hHL l hlL
          rw [Set.mem_preimage, Set.mem_compl_iff, hHl] at hl
          apply hl
          dsimp [g]
          split_ifs <;> simp
        · exact @IsOpen.preimage ℝ ℝ tauH inferInstance H
            (continuous_tauH_of_addMonoidHom H) (({0, 1, t} : Set ℝ)ᶜ) hF_closed.isOpen_compl
        · exact hHx_not
    · obtain ⟨H₀, hH₀_sub, hH₀_x⟩ := LinearMap.exists_extend_of_notMem (0 : S →ₗ[ℚ] ℝ) hxS 1
      let H : ℝ →+ ℝ := H₀.toAddMonoidHom
      refine ⟨H ⁻¹' Set.Ioo (1 / 2) (3 / 2), ?_, ?_, ?_⟩
      · intro l hl hlL
        have hlS : l ∈ S := Submodule.subset_span ⟨⟨l, hlL⟩, rfl⟩
        have hHl : H l = 0 := by
          change (H₀ ∘ₗ S.subtype) ⟨l, hlS⟩ = 0
          rw [hH₀_sub]
          rfl
        rw [Set.mem_preimage, hHl, Set.mem_Ioo] at hl
        norm_num at hl
      · exact @IsOpen.preimage ℝ ℝ tauH inferInstance H
          (continuous_tauH_of_addMonoidHom H) (Set.Ioo (1 / 2) (3 / 2)) isOpen_Ioo
      · change H₀ x ∈ Set.Ioo (1 / 2) (3 / 2)
        rw [hH₀_x]
        norm_num

/-- **Banakh–Protasov Partition Theorem**: assuming the Continuum Hypothesis, `ℝ \ {0}` is a
countable union of `ℚ`-linearly independent subsets. -/
theorem banach_protasov_partition_rat_linearIndep (hCH : Cardinal.ContinuumHypothesis) :
    ∃ L : ℕ → Set ℝ, (⋃ n, L n) = ({0} : Set ℝ)ᶜ ∧ ∀ n, LinearIndepOn ℚ id (L n) := by
  classical
  let B₀ := Module.Free.chooseBasis ℚ ℝ
  let I : Type := (Cardinal.aleph.{0} 1).ord.ToType
  have hI_card : #I = Cardinal.aleph.{0} 1 := by
    dsimp [I]
    rw [Cardinal.mk_toType, Cardinal.card_ord]
  have hB₀_card : #(Set.range B₀) = Cardinal.continuum.{0} :=
    Real.cardinalMk_range_basis_rat_eq_continuum B₀
  have hcard_eq : #I = #(Set.range B₀) := by
    rw [hI_card, hB₀_card, Cardinal.continuumHypothesis_iff.mp hCH]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard_eq
  let B : Module.Basis I ℚ ℝ := B₀.reindexRange.reindex e.symm
  let V_lt : I → Submodule ℚ ℝ := fun α ↦ Submodule.span ℚ (B '' Set.Iio α)
  let V_le : I → Submodule ℚ ℝ := fun α ↦ Submodule.span ℚ (B '' Set.Iic α)
  let S : I → Set ℝ := fun α ↦ {x : ℝ | x ∈ V_le α ∧ x ∉ V_lt α}
  have hB_mem : ∀ α : I, B α ∈ S α := by
    intro α
    refine ⟨Submodule.subset_span (Set.mem_image_of_mem B (Set.mem_Iic.mpr le_rfl)), ?_⟩
    rw [B.self_mem_span_image]
    exact lt_irrefl α
  have hV_le_cnt : ∀ α : I, (V_le α : Set ℝ).Countable := by
    intro α
    have hIio_lt : Ordinal.typein ((· < ·) : I → I → Prop) α < Ordinal.omega 1 := by
      rw [← Cardinal.ord_aleph 1]
      exact Ordinal.typein_lt_self α
    have hIio_card : #(Set.Iio α) ≤ Cardinal.aleph0 := by
      change #{y : I // y < α} ≤ Cardinal.aleph0
      rw [← Ordinal.card_typein α, ← Cardinal.lt_aleph_one_iff]
      exact Cardinal.lt_omega_iff_card_lt.mp hIio_lt
    have hIio_cnt : Countable (Set.Iio α) := Cardinal.mk_le_aleph0_iff.mp hIio_card
    have hIic_eq : Set.Iic α = insert α (Set.Iio α) := by
      ext ξ; simp [le_iff_eq_or_lt]
    have hIic_set_cnt : (Set.Iic α).Countable :=
      hIic_eq ▸ (Set.countable_coe_iff.mp hIio_cnt).insert α
    have hIic_cnt : Countable (Set.Iic α) := hIic_set_cnt.to_subtype
    let φ : (Set.Iic α →₀ ℚ) → ℝ := Finsupp.linearCombination ℚ (fun ξ : Set.Iic α ↦ B ξ.1)
    have hrange : Set.range φ = (V_le α : Set ℝ) := by
      dsimp [φ, V_le]
      rw [← LinearMap.coe_range, Finsupp.range_linearCombination, ← Set.image_eq_range]
    have hcnt_finsupp : Countable (Set.Iic α →₀ ℚ) := inferInstance
    rw [← hrange]
    exact Set.countable_range φ
  have hS_cnt : ∀ α : I, Countable (S α) := fun α ↦
    ((hV_le_cnt α).mono fun _ (hx : _ ∈ S α) ↦ hx.1).to_subtype
  have hS_ne : ∀ α : I, Nonempty (S α) := fun α ↦ ⟨⟨B α, hB_mem α⟩⟩
  have hex_enum : ∀ α : I, ∃ f : ℕ → S α, Function.Surjective f := fun α ↦
    @exists_surjective_nat (S α) (hS_ne α) (hS_cnt α)
  choose g hg using hex_enum
  let L : ℕ → Set ℝ := fun n ↦ Set.range (fun α : I ↦ (g α n).1)
  refine ⟨L, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, α, rfl⟩ hx0
      have hx0' : (g α n).1 = 0 := hx0
      exact (g α n).2.2 (hx0'.symm ▸ (V_lt α).zero_mem)
    · intro hx0
      have hsupp_ne : (B.repr x).support.Nonempty := by
        rw [Finsupp.support_nonempty_iff]
        intro hrepr0
        exact hx0 (B.repr.map_eq_zero_iff.mp hrepr0)
      let α : I := (B.repr x).support.max' hsupp_ne
      have hx_le : x ∈ V_le α := by
        rw [B.mem_span_image]
        intro ξ hξ
        exact Finset.le_max' _ ξ hξ
      have hx_not_lt : x ∉ V_lt α := by
        rw [B.mem_span_image]
        intro hsub
        have hlt : α < α := hsub (Finset.max'_mem _ hsupp_ne)
        exact lt_irrefl α hlt
      obtain ⟨n, hn⟩ := hg α ⟨x, hx_le, hx_not_lt⟩
      exact ⟨n, α, congrArg Subtype.val hn⟩
  · intro n
    rw [← linearIndependent_subtype_iff, linearIndependent_iff']
    intro s c hsum
    by_contra hnot
    push Not at hnot
    obtain ⟨x₀, hx₀s, hx₀c⟩ := hnot
    let s' : Finset (L n) := s.filter (fun x ↦ c x ≠ 0)
    have hx₀s' : x₀ ∈ s' := Finset.mem_filter.mpr ⟨hx₀s, hx₀c⟩
    have hex_idx : ∀ x : L n, ∃ α : I, (g α n).1 = x.1 := fun x ↦ x.2
    choose idx hidx using hex_idx
    let M : Finset I := s'.image idx
    have hM_ne : M.Nonempty := ⟨idx x₀, Finset.mem_image_of_mem idx hx₀s'⟩
    let α₀ : I := M.max' hM_ne
    obtain ⟨x_max, hx_max_s', hidx_max⟩ := Finset.mem_image.mp (Finset.max'_mem M hM_ne)
    have hrest_mem : ∀ x ∈ s'.erase x_max, (x : ℝ) ∈ V_lt α₀ := by
      intro x hx
      have hx_s' : x ∈ s' := Finset.mem_of_mem_erase hx
      have hx_ne : x ≠ x_max := Finset.ne_of_mem_erase hx
      have hidx_le : idx x ≤ α₀ := Finset.le_max' M (idx x) (Finset.mem_image_of_mem idx hx_s')
      have hidx_ne : idx x ≠ α₀ := by
        intro heq
        apply hx_ne
        ext
        rw [← hidx x, ← hidx x_max, heq, hidx_max]
      have hidx_lt : idx x < α₀ := lt_of_le_of_ne hidx_le hidx_ne
      have hxS : (x : ℝ) ∈ V_le (idx x) := (hidx x ▸ (g (idx x) n).2.1)
      have hsub : V_le (idx x) ≤ V_lt α₀ :=
        Submodule.span_mono (Set.image_mono fun ξ hξ ↦ lt_of_le_of_lt hξ hidx_lt)
      exact hsub hxS
    have hsum' : ∑ x ∈ s', c x • (x : ℝ) = 0 := by
      rw [← hsum]
      exact Finset.sum_subset (Finset.filter_subset _ s) fun x hxs hxs' ↦ by
        have hcx0 : c x = 0 := by
          by_contra hne
          exact hxs' (Finset.mem_filter.mpr ⟨hxs, hne⟩)
        simp [hcx0]
    rw [← Finset.add_sum_erase s' (fun x ↦ c x • (x : ℝ)) hx_max_s'] at hsum'
    have hrest_sum : ∑ x ∈ s'.erase x_max, c x • (x : ℝ) ∈ V_lt α₀ :=
      Submodule.sum_mem (V_lt α₀) fun x hx ↦ (V_lt α₀).smul_mem (c x) (hrest_mem x hx)
    have hneg_mem : c x_max • (x_max : ℝ) ∈ V_lt α₀ := by
      have heq : c x_max • (x_max : ℝ) = - ∑ x ∈ s'.erase x_max, c x • (x : ℝ) :=
        eq_neg_of_add_eq_zero_left hsum'
      rw [heq]
      exact (V_lt α₀).neg_mem hrest_sum
    have hcx_max_ne : c x_max ≠ 0 := (Finset.mem_filter.mp hx_max_s').2
    have hx_max_mem : (x_max : ℝ) ∈ V_lt α₀ := by
      have hinv := (V_lt α₀).smul_mem (c x_max)⁻¹ hneg_mem
      rwa [smul_smul, inv_mul_cancel₀ hcx_max_ne, one_smul] at hinv
    have hx_max_not : (x_max : ℝ) ∉ V_lt α₀ := by
      rw [← hidx x_max, hidx_max]
      exact (g α₀ n).2.2
    exact hx_max_not hx_max_mem

private lemma isClosed_subset_singleton_zero (s : Set ℝ) (hs : s ⊆ ({0} : Set ℝ)) :
    IsClosed s := by
  by_cases h0 : (0 : ℝ) ∈ s
  · have heq : s = {0} := Set.Subset.antisymm hs (Set.singleton_subset_iff.mpr h0)
    exact heq ▸ isClosed_singleton
  · have heq : s = ∅ := Set.eq_empty_of_forall_notMem fun y hy ↦
      h0 (Set.mem_singleton_iff.mp (hs hy) ▸ hy)
    exact heq ▸ isClosed_empty

/-- Assuming the Continuum Hypothesis, `WithTopology ℝ tauQ` is a $Q$-space. -/
theorem isQSpace_tauQ_of_continuumHypothesis (hCH : Cardinal.ContinuumHypothesis) :
    IsQSpace (WithTopology ℝ tauQ) := by
  rw [isQSpace_iff_forall_exists_isClosed]
  obtain ⟨L, hLcov, hL_indep⟩ := banach_protasov_partition_rat_linearIndep hCH
  intro A
  let A₀ : Set ℝ := WithTopology.toTopology tauQ ⁻¹' A
  let F₀ : ℕ → Set ℝ := Nat.rec (A₀ ∩ {0}) fun n _ ↦ A₀ ∩ L n
  refine ⟨fun n ↦ WithTopology.toTopology tauQ '' F₀ n, fun n ↦ ?_, ?_⟩
  · cases n with
    | zero =>
      rw [WithTopology.isClosed_iff, (WithTopology.toTopology_injective tauQ).preimage_image]
      exact @IsClosed.mono ℝ tauQ inferInstance _
        (isClosed_subset_singleton_zero _ Set.inter_subset_right) tauQ_le_euclidean
    | succ n =>
      rw [WithTopology.isClosed_iff, (WithTopology.toTopology_injective tauQ).preimage_image]
      exact isClosed_tauQ_of_subset_linearIndep (hL_indep n) Set.inter_subset_right
  · ext x
    obtain ⟨y, rfl⟩ := WithTopology.toTopology_surjective tauQ x
    simp only [Set.mem_iUnion, (WithTopology.toTopology_injective tauQ).mem_set_image]
    constructor
    · intro hy
      by_cases hy0 : y = 0
      · exact ⟨0, hy, hy0⟩
      · have hyc : y ∈ ({0} : Set ℝ)ᶜ := hy0
        rw [← hLcov, Set.mem_iUnion] at hyc
        obtain ⟨n, hn⟩ := hyc
        exact ⟨n + 1, hy, hn⟩
    · rintro ⟨n, hn⟩
      cases n with
      | zero => exact hn.1
      | succ n => exact hn.1

/-- Assuming the Continuum Hypothesis, `WithTopology ℝ tauH` is a $Q$-space. -/
theorem isQSpace_tauH_of_continuumHypothesis (hCH : Cardinal.ContinuumHypothesis) :
    IsQSpace (WithTopology ℝ tauH) := by
  rw [isQSpace_iff_forall_exists_isClosed]
  obtain ⟨L, hLcov, hL_indep⟩ := banach_protasov_partition_rat_linearIndep hCH
  intro A
  let A₀ : Set ℝ := WithTopology.toTopology tauH ⁻¹' A
  let F₀ : ℕ → Set ℝ := Nat.rec (A₀ ∩ {0}) fun n _ ↦ A₀ ∩ L n
  refine ⟨fun n ↦ WithTopology.toTopology tauH '' F₀ n, fun n ↦ ?_, ?_⟩
  · cases n with
    | zero =>
      rw [WithTopology.isClosed_iff, (WithTopology.toTopology_injective tauH).preimage_image]
      exact @IsClosed.mono ℝ tauH inferInstance _
        (isClosed_subset_singleton_zero _ Set.inter_subset_right) tauH_le_euclidean
    | succ n =>
      rw [WithTopology.isClosed_iff, (WithTopology.toTopology_injective tauH).preimage_image]
      exact isClosed_tauH_of_linearIndep ((hL_indep n).mono Set.inter_subset_right)
  · ext x
    obtain ⟨y, rfl⟩ := WithTopology.toTopology_surjective tauH x
    simp only [Set.mem_iUnion, (WithTopology.toTopology_injective tauH).mem_set_image]
    constructor
    · intro hy
      by_cases hy0 : y = 0
      · exact ⟨0, hy, hy0⟩
      · have hyc : y ∈ ({0} : Set ℝ)ᶜ := hy0
        rw [← hLcov, Set.mem_iUnion] at hyc
        obtain ⟨n, hn⟩ := hyc
        exact ⟨n + 1, hy, hn⟩
    · rintro ⟨n, hn⟩
      cases n with
      | zero => exact hn.1
      | succ n => exact hn.1

private lemma discreteTopology_of_forall_diff_singleton_isClosed {X : Type*} [TopologicalSpace X]
    {D : Set X} (h : ∀ x ∈ D, IsClosed (D \ {x})) :
    DiscreteTopology D := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨x, hx⟩
  rw [isOpen_induced_iff]
  refine ⟨(D \ {x})ᶜ, (h x hx).isOpen_compl, ?_⟩
  ext ⟨y, hy⟩
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff,
    Subtype.mk.injEq]
  exact ⟨fun hne ↦ by_contra fun hne' ↦ hne ⟨hy, hne'⟩, fun heq ⟨_, hne⟩ ↦ hne heq⟩

/-- Assuming the Continuum Hypothesis, `Set.univ` is a $\sigma$-discrete subspace of
`WithTopology ℝ tauQ`. -/
theorem isSigmaDiscreteSubspace_univ_tauQ_of_continuumHypothesis
    (hCH : Cardinal.ContinuumHypothesis) :
    IsSigmaDiscreteSubspace (Set.univ : Set (WithTopology ℝ tauQ)) := by
  obtain ⟨L, hLcov, hL_indep⟩ := banach_protasov_partition_rat_linearIndep hCH
  let D₀ : ℕ → Set ℝ := Nat.rec {0} fun n _ ↦ L n
  refine ⟨fun n ↦ WithTopology.toTopology tauQ '' D₀ n, ?_, fun n ↦ ?_⟩
  · ext x
    obtain ⟨y, rfl⟩ := WithTopology.toTopology_surjective tauQ x
    simp only [Set.mem_univ, Set.mem_iUnion,
      (WithTopology.toTopology_injective tauQ).mem_set_image, true_iff]
    by_cases hy0 : y = 0
    · exact ⟨0, hy0⟩
    · have hyc : y ∈ ({0} : Set ℝ)ᶜ := hy0
      rw [← hLcov, Set.mem_iUnion] at hyc
      obtain ⟨n, hn⟩ := hyc
      exact ⟨n + 1, hn⟩
  · cases n with
    | zero =>
      dsimp only
      have : Subsingleton (WithTopology.toTopology tauQ '' D₀ 0) :=
        ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ Subtype.ext (by simp [D₀] at ha hb; exact ha.trans hb.symm)⟩
      exact Subsingleton.discreteTopology
    | succ n =>
      refine discreteTopology_of_forall_diff_singleton_isClosed fun x hx ↦ ?_
      obtain ⟨y, hy, rfl⟩ := hx
      have hdiff : (WithTopology.toTopology tauQ '' L n) \ {WithTopology.toTopology tauQ y} =
          WithTopology.toTopology tauQ '' (L n \ {y}) := by
        ext z
        obtain ⟨w, rfl⟩ := WithTopology.toTopology_surjective tauQ z
        simp [(WithTopology.toTopology_injective tauQ).eq_iff]
      rw [hdiff, WithTopology.isClosed_iff,
        (WithTopology.toTopology_injective tauQ).preimage_image]
      exact isClosed_tauQ_of_subset_linearIndep (hL_indep n) Set.sdiff_subset

/-- Assuming the Continuum Hypothesis, `WithTopology ℝ tauQ` is not a $Q$-set space. -/
theorem not_isQSetSpace_tauQ_of_continuumHypothesis (hCH : Cardinal.ContinuumHypothesis) :
    ¬ IsQSetSpace (WithTopology ℝ tauQ) :=
  fun h ↦ h.2 (isSigmaDiscreteSubspace_univ_tauQ_of_continuumHypothesis hCH)

/-- Assuming the Continuum Hypothesis, `Set.univ` is a $\sigma$-discrete subspace of
`WithTopology ℝ tauH`. -/
theorem isSigmaDiscreteSubspace_univ_tauH_of_continuumHypothesis
    (hCH : Cardinal.ContinuumHypothesis) :
    IsSigmaDiscreteSubspace (Set.univ : Set (WithTopology ℝ tauH)) := by
  obtain ⟨L, hLcov, hL_indep⟩ := banach_protasov_partition_rat_linearIndep hCH
  let D₀ : ℕ → Set ℝ := Nat.rec {0} fun n _ ↦ L n
  refine ⟨fun n ↦ WithTopology.toTopology tauH '' D₀ n, ?_, fun n ↦ ?_⟩
  · ext x
    obtain ⟨y, rfl⟩ := WithTopology.toTopology_surjective tauH x
    simp only [Set.mem_univ, Set.mem_iUnion,
      (WithTopology.toTopology_injective tauH).mem_set_image, true_iff]
    by_cases hy0 : y = 0
    · exact ⟨0, hy0⟩
    · have hyc : y ∈ ({0} : Set ℝ)ᶜ := hy0
      rw [← hLcov, Set.mem_iUnion] at hyc
      obtain ⟨n, hn⟩ := hyc
      exact ⟨n + 1, hn⟩
  · cases n with
    | zero =>
      dsimp only
      have : Subsingleton (WithTopology.toTopology tauH '' D₀ 0) :=
        ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ Subtype.ext (by simp [D₀] at ha hb; exact ha.trans hb.symm)⟩
      exact Subsingleton.discreteTopology
    | succ n =>
      refine discreteTopology_of_forall_diff_singleton_isClosed fun x hx ↦ ?_
      obtain ⟨y, hy, rfl⟩ := hx
      have hdiff : (WithTopology.toTopology tauH '' L n) \ {WithTopology.toTopology tauH y} =
          WithTopology.toTopology tauH '' (L n \ {y}) := by
        ext z
        obtain ⟨w, rfl⟩ := WithTopology.toTopology_surjective tauH z
        simp [(WithTopology.toTopology_injective tauH).eq_iff]
      rw [hdiff, WithTopology.isClosed_iff,
        (WithTopology.toTopology_injective tauH).preimage_image]
      exact isClosed_tauH_of_linearIndep ((hL_indep n).mono Set.sdiff_subset)

/-- Assuming the Continuum Hypothesis, `WithTopology ℝ tauH` is not a $Q$-set space. -/
theorem not_isQSetSpace_tauH_of_continuumHypothesis (hCH : Cardinal.ContinuumHypothesis) :
    ¬ IsQSetSpace (WithTopology ℝ tauH) :=
  fun h ↦ h.2 (isSigmaDiscreteSubspace_univ_tauH_of_continuumHypothesis hCH)

end QSpaceUnderCH

/-! ### 4. Rationals, Irrationals, and Transcendentals -/

section RationalsIrrationalsTranscendentals

/-- The set of irrational numbers `ℝ \ ℚ` is $\tau_{\mathbb{Q}}$-open. -/
theorem isOpen_irrational_tauQ : IsOpen[tauQ] (Set.range ((↑) : ℚ → ℝ))ᶜ := by
  rw [isOpen_tauQ_iff]
  intro a ha x hx
  rw [Set.mem_compl_iff] at ha
  by_cases hxQ : x ∈ Set.range ((↑) : ℚ → ℝ)
  · obtain ⟨qx, rfl⟩ := hxQ
    refine ⟨1, zero_lt_one, fun q _ _ ⟨r, hr⟩ ↦ ha ?_⟩
    refine ⟨r - q * qx, ?_⟩
    push_cast
    linarith
  · have hsub : Set.Subsingleton {q : ℚ | a + (q : ℝ) * x ∈ Set.range ((↑) : ℚ → ℝ)} := by
      rintro q₁ ⟨r₁, hr₁⟩ q₂ ⟨r₂, hr₂⟩
      by_contra hne
      apply hxQ
      refine ⟨(r₁ - r₂) / (q₁ - q₂), ?_⟩
      have hqR : ((q₁ : ℝ) - (q₂ : ℝ)) ≠ 0 := sub_ne_zero.mpr (Rat.cast_injective.ne hne)
      push_cast
      rw [div_eq_iff hqR]
      linarith
    by_cases hne : ∃ q₀ : ℚ, a + (q₀ : ℝ) * x ∈ Set.range ((↑) : ℚ → ℝ)
    · obtain ⟨q₀, hq₀⟩ := hne
      by_cases hq₀_pos : (0 : ℝ) < (q₀ : ℝ)
      · refine ⟨(q₀ : ℝ), hq₀_pos, fun q _ hq hmem ↦ ?_⟩
        have heq := hsub hmem hq₀
        subst heq
        exact lt_irrefl _ hq
      · refine ⟨1, zero_lt_one, fun q hq0 _ hmem ↦ ?_⟩
        have heq := hsub hmem hq₀
        subst heq
        exact hq₀_pos hq0
    · push Not at hne
      exact ⟨1, zero_lt_one, fun q _ _ ↦ hne q⟩

/-- For every nondegenerate Euclidean interval `I`, `(ℝ \ ℚ) ∩ I` is comeagre in `I` (with the
subspace Euclidean topology) and strictly smaller than `I`. -/
theorem irrational_inter_interval_comeagre_and_ne {I : Set ℝ}
    (hI_ord : I.OrdConnected) (hI_nd : ∃ a ∈ I, ∃ b ∈ I, a < b) :
    (((↑) : I → ℝ) ⁻¹' ((Set.range ((↑) : ℚ → ℝ))ᶜ ∩ I)) ∈ residual I ∧
      (Set.range ((↑) : ℚ → ℝ))ᶜ ∩ I ≠ I := by
  obtain ⟨a, ha, b, hb, hab⟩ := hI_nd
  have hnd_pt : ∀ y : I, IsNowhereDense ({y} : Set I) := by
    intro y
    rw [isClosed_singleton.isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
    intro z hz
    have hzy : z = y := Set.mem_singleton_iff.mp (interior_subset hz)
    subst hzy
    have hopen_sub : IsOpen ({z} : Set I) := by
      rw [← interior_eq_iff_isOpen, Set.eq_singleton_iff_unique_mem]
      exact ⟨hz, fun w hw ↦ interior_subset hw⟩
    rw [isOpen_induced_iff] at hopen_sub
    obtain ⟨U, hUo, hUeq⟩ := hopen_sub
    have hzU : (z : ℝ) ∈ U := by
      have hz' : z ∈ ((↑) : I → ℝ) ⁻¹' U := hUeq.symm ▸ Set.mem_singleton z
      exact hz'
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo z.1 hzU
    rcases (show a < z.1 ∨ z.1 < b by
        by_contra h
        push Not at h
        linarith) with haz | hzb
    · let w : ℝ := max a (z.1 - ε / 2)
      have hw_lt : w < z.1 := max_lt haz (by linarith)
      have hw_I : w ∈ I := hI_ord.out ha z.2 ⟨le_max_left _ _, hw_lt.le⟩
      have hw_ball : w ∈ Metric.ball z.1 ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hw_lt), neg_sub]
        linarith [le_max_right a (z.1 - ε / 2)]
      have hw_mem : (⟨w, hw_I⟩ : I) ∈ ((↑) : I → ℝ) ⁻¹' U := hball hw_ball
      rw [hUeq, Set.mem_singleton_iff, Subtype.ext_iff] at hw_mem
      exact hw_lt.ne hw_mem
    · let w : ℝ := min b (z.1 + ε / 2)
      have hw_gt : z.1 < w := lt_min hzb (by linarith)
      have hw_I : w ∈ I := hI_ord.out z.2 hb ⟨hw_gt.le, min_le_left _ _⟩
      have hw_ball : w ∈ Metric.ball z.1 ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hw_gt)]
        linarith [min_le_right b (z.1 + ε / 2)]
      have hw_mem : (⟨w, hw_I⟩ : I) ∈ ((↑) : I → ℝ) ⁻¹' U := hball hw_ball
      rw [hUeq, Set.mem_singleton_iff, Subtype.ext_iff] at hw_mem
      exact hw_gt.ne' hw_mem
  let S : Set I := ((↑) : I → ℝ) ⁻¹' Set.range ((↑) : ℚ → ℝ)
  have hS_cnt : S.Countable :=
    (Set.countable_range ((↑) : ℚ → ℝ)).preimage Subtype.val_injective
  have hS_meagre : IsMeagre S := by
    have hS_eq : S = ⋃ y ∈ S, ({y} : Set I) := by
      ext y; simp
    rw [hS_eq]
    exact isMeagre_biUnion hS_cnt fun y _ ↦ (hnd_pt y).isMeagre
  have hSc_eq : Sᶜ = ((↑) : I → ℝ) ⁻¹' ((Set.range ((↑) : ℚ → ℝ))ᶜ ∩ I) := by
    ext ⟨y, hy⟩
    simp [S]
  refine ⟨?_, ?_⟩
  · rw [← hSc_eq]
    exact hS_meagre
  · intro heq
    have hIoo_sub : Set.Ioo a b ⊆ I :=
      Set.Ioo_subset_Icc_self.trans (hI_ord.out ha hb)
    obtain ⟨q, hq_Ioo⟩ := Rat.denseRange_cast.exists_mem_open isOpen_Ioo
      (Set.nonempty_Ioo.mpr hab)
    have hq_I : (q : ℝ) ∈ I := hIoo_sub hq_Ioo
    rw [← heq] at hq_I
    exact hq_I.1 ⟨q, rfl⟩

/-- For every nonempty Euclidean open interval `I`, `(ℝ \ ℚ) ∩ I` is comeagre in `I` and strictly
smaller than `I`. -/
theorem irrational_inter_openInterval_comeagre_and_ne {I : Set ℝ}
    (hI : Real.IsOpenInterval I) :
    (((↑) : I → ℝ) ⁻¹' ((Set.range ((↑) : ℚ → ℝ))ᶜ ∩ I)) ∈ residual I ∧
      (Set.range ((↑) : ℚ → ℝ))ᶜ ∩ I ≠ I := by
  obtain ⟨x, hx⟩ := hI.nonempty
  obtain ⟨a, b, hxab, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI.isOpen.mem_nhds hx)
  refine irrational_inter_interval_comeagre_and_ne hI.ordConnected
    ⟨(a + x) / 2, hab ⟨by linarith [hxab.1], by linarith [hxab.1, hxab.2]⟩,
     (x + b) / 2, hab ⟨by linarith [hxab.1, hxab.2], by linarith [hxab.2]⟩,
     by linarith [hxab.1, hxab.2]⟩

/-- Counterexample to the unguarded claim in `s11_pathological.tex` (line 265) for arbitrary
nonempty Euclidean intervals: the degenerate interval `{(0 : ℝ)}` is `Set.OrdConnected` and
`Set.Nonempty`, yet `(ℝ \ ℚ) ∩ {(0 : ℝ)} = ∅` is not comeagre in `{(0 : ℝ)}`. -/
theorem singleton_zero_interval_irrational_inter_not_comeagre :
    ({(0 : ℝ)} : Set ℝ).OrdConnected ∧ ({(0 : ℝ)} : Set ℝ).Nonempty ∧
      (((↑) : ({(0 : ℝ)} : Set ℝ) → ℝ) ⁻¹'
          ((Set.range ((↑) : ℚ → ℝ))ᶜ ∩ {(0 : ℝ)})) ∉
        residual ({(0 : ℝ)} : Set ℝ) := by
  refine ⟨Set.ordConnected_singleton, Set.singleton_nonempty 0, fun hres ↦ ?_⟩
  have hmem0 :
      ((↑) : ({(0 : ℝ)} : Set ℝ) → ℝ) ⁻¹' ((Set.range ((↑) : ℚ → ℝ))ᶜ ∩ {(0 : ℝ)}) = ∅ := by
    ext ⟨x, hx⟩
    have hx0 : x = 0 := Set.mem_singleton_iff.mp hx
    subst hx0
    simp [Set.mem_range]
  have : Nonempty ({(0 : ℝ)} : Set ℝ) := ⟨⟨0, Set.mem_singleton 0⟩⟩
  have : Finite ({(0 : ℝ)} : Set ℝ) := (Set.finite_singleton (0 : ℝ)).to_subtype
  have : BaireSpace ({(0 : ℝ)} : Set ℝ) := baire_of_finite
  rw [hmem0] at hres
  have hc : closure (∅ : Set ({(0 : ℝ)} : Set ℝ)) = Set.univ :=
    (dense_of_mem_residual hres).closure_eq
  rw [closure_empty] at hc
  exact Set.empty_ne_univ hc

/-- Counterexample to the unguarded claims in `s11_pathological.tex` (lines 272 and 275) for
arbitrary nonempty Euclidean intervals: the degenerate interval `{Real.sqrt 2}` is
`Set.OrdConnected` and `Set.Nonempty`, contains no rational number, and satisfies
`(ℝ \ ℚ) ∩ {Real.sqrt 2} = {Real.sqrt 2}`. -/
theorem singleton_sqrt_two_interval_irrational_inter_eq :
    ({Real.sqrt 2} : Set ℝ).OrdConnected ∧ ({Real.sqrt 2} : Set ℝ).Nonempty ∧
      (¬ ∃ q : ℚ, (q : ℝ) ∈ ({Real.sqrt 2} : Set ℝ)) ∧
      (Set.range ((↑) : ℚ → ℝ))ᶜ ∩ ({Real.sqrt 2} : Set ℝ) = {Real.sqrt 2} := by
  refine ⟨Set.ordConnected_singleton, Set.singleton_nonempty (Real.sqrt 2), ?_, ?_⟩
  · rintro ⟨q, hq⟩
    exact irrational_sqrt_two ⟨q, Set.mem_singleton_iff.mp hq⟩
  · refine Set.inter_eq_right.mpr ?_
    rintro x hx ⟨q, rfl⟩
    exact irrational_sqrt_two ⟨q, Set.mem_singleton_iff.mp hx⟩

/-- The set of irrational numbers `ℝ \ ℚ` is $\tau_{\mathcal{H}}$-open. -/
theorem isOpen_irrational_tauH : IsOpen[tauH] (Set.range ((↑) : ℚ → ℝ))ᶜ := by
  rw [@isOpen_iff_forall_mem_open ℝ tauH]
  intro x hx
  let p : Submodule ℚ ℝ := Submodule.span ℚ ({(1 : ℝ)} : Set ℝ)
  have hxp : x ∉ p := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    rw [Rat.smul_def, mul_one] at hq
    exact hx ⟨q, hq⟩
  obtain ⟨H₀, hH₀_p, hH₀_x⟩ := LinearMap.exists_extend_of_notMem (0 : p →ₗ[ℚ] ℝ) hxp 1
  let H : ℝ →+ ℝ := H₀.toAddMonoidHom
  refine ⟨H ⁻¹' Set.Ioo (1 / 2) (3 / 2), ?_, ?_, ?_⟩
  · rintro y hy ⟨q, rfl⟩
    have h1 : H 1 = 0 := by
      have h1p : (1 : ℝ) ∈ p := Submodule.subset_span (Set.mem_singleton 1)
      change (H₀ ∘ₗ p.subtype) ⟨1, h1p⟩ = 0
      rw [hH₀_p]
      rfl
    have hq0 : H (q : ℝ) = 0 := by
      simpa [h1] using Real.addMonoidHom_ratCast_mul H q 1
    rw [Set.mem_preimage, hq0, Set.mem_Ioo] at hy
    norm_num at hy
  · exact @IsOpen.preimage ℝ ℝ tauH inferInstance H
      (continuous_tauH_of_addMonoidHom H) (Set.Ioo (1 / 2) (3 / 2)) isOpen_Ioo
  · change H₀ x ∈ Set.Ioo (1 / 2) (3 / 2)
    rw [hH₀_x]
    norm_num

/-- The set of real numbers transcendental over `ℚ` is $\tau_{\mathcal{H}}$-open. -/
theorem isOpen_transcendental_tauH : IsOpen[tauH] {x : ℝ | Transcendental ℚ x} := by
  rw [@isOpen_iff_forall_mem_open ℝ tauH]
  intro a ha
  let p : Submodule ℚ ℝ := (Subalgebra.algebraicClosure ℚ ℝ).toSubmodule
  have hap : a ∉ p := by
    intro hmem
    change IsAlgebraic ℚ a at hmem
    exact ha hmem
  obtain ⟨H₀, hH₀_p, hH₀_a⟩ := LinearMap.exists_extend_of_notMem (0 : p →ₗ[ℚ] ℝ) hap 1
  let H : ℝ →+ ℝ := H₀.toAddMonoidHom
  refine ⟨H ⁻¹' Set.Ioo (1 / 2) (3 / 2), ?_, ?_, ?_⟩
  · intro y hy halg
    have hyp : y ∈ p := halg
    have hHy : H y = 0 := by
      change (H₀ ∘ₗ p.subtype) ⟨y, hyp⟩ = 0
      rw [hH₀_p]
      rfl
    rw [Set.mem_preimage, hHy, Set.mem_Ioo] at hy
    norm_num at hy
  · exact @IsOpen.preimage ℝ ℝ tauH inferInstance H
      (continuous_tauH_of_addMonoidHom H) (Set.Ioo (1 / 2) (3 / 2)) isOpen_Ioo
  · change H₀ a ∈ Set.Ioo (1 / 2) (3 / 2)
    rw [hH₀_a]
    norm_num

/-- The set of real numbers transcendental over `ℚ` is $\tau_{\mathbb{Q}}$-open. -/
theorem isOpen_transcendental_tauQ : IsOpen[tauQ] {x : ℝ | Transcendental ℚ x} :=
  isOpen_tauQ_of_isOpen_tauH isOpen_transcendental_tauH

/-- The set of rational numbers `ℚ` is $\tau_{\mathbb{Q}}$-closed. -/
theorem isClosed_rat_tauQ : @IsClosed ℝ tauQ (Set.range ((↑) : ℚ → ℝ)) := by
  rw [← @isOpen_compl_iff ℝ _ tauQ]
  exact isOpen_irrational_tauQ

/-- The set of rational numbers `ℚ` is nowhere dense in `(ℝ, tauQ)`. -/
theorem isNowhereDense_rat_tauQ : @IsNowhereDense ℝ tauQ (Set.range ((↑) : ℚ → ℝ)) := by
  rw [@IsClosed.isNowhereDense_iff ℝ tauQ _ isClosed_rat_tauQ, Set.eq_empty_iff_forall_notMem]
  intro a ha
  let U : Set ℝ := @interior ℝ tauQ (Set.range ((↑) : ℚ → ℝ))
  have hUo : IsOpen[tauQ] U := @isOpen_interior ℝ tauQ _
  have hUsub : U ⊆ Set.range ((↑) : ℚ → ℝ) := @interior_subset ℝ tauQ _
  obtain ⟨q₀, hq₀⟩ := hUsub ha
  have hsqrt_ne : √2 ≠ 0 := by positivity
  obtain ⟨ε, hε, hUε⟩ := (isOpen_tauQ_iff.mp hUo) a ha (√2) hsqrt_ne
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
  obtain ⟨r, hr⟩ := hUsub (hUε q hq0 hqε)
  apply irrational_sqrt_two
  refine ⟨(r - q₀) / q, ?_⟩
  have hqR_ne : (q : ℝ) ≠ 0 := hq0.ne'
  push_cast
  rw [div_eq_iff hqR_ne]
  linarith

/-- Every rational number lies in the $\tau_{\mathbb{Q}}$-closure of `ℚ \ {a}` (so `ℚ` is
perfect in `tauQ`). -/
theorem rat_mem_closure_diff_singleton_tauQ {a : ℝ} (ha : a ∈ Set.range ((↑) : ℚ → ℝ)) :
    a ∈ @closure ℝ tauQ (Set.range ((↑) : ℚ → ℝ) \ {a}) := by
  rw [@mem_closure_iff ℝ tauQ]
  intro U hUo haU
  obtain ⟨q₀, rfl⟩ := ha
  obtain ⟨ε, hε, hUε⟩ := (isOpen_tauQ_iff.mp hUo) (q₀ : ℝ) haU 1 one_ne_zero
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
  refine ⟨(q₀ : ℝ) + (q : ℝ) * 1, hUε q hq0 hqε, ?_, ?_⟩
  · refine ⟨q₀ + q, ?_⟩
    push_cast
    ring
  · rw [Set.mem_singleton_iff]
    linarith

/-- The set of rational numbers `ℚ` is nowhere dense in `(ℝ, tauH)`. -/
theorem isNowhereDense_rat_tauH : @IsNowhereDense ℝ tauH (Set.range ((↑) : ℚ → ℝ)) := by
  obtain ⟨H, h1H, b, hb_self⟩ := Real.exists_hamelBasis_one_mem
  have hsub : Set.range ((↑) : ℚ → ℝ) ⊆ hamelBoundedSupp b 1 := by
    rintro _ ⟨q, rfl⟩
    rw [mem_hamelBoundedSupp, hamelSuppCard_def]
    have hq_eq : (q : ℝ) = (q : ℝ) * b ⟨1, h1H⟩ := by
      rw [hb_self ⟨1, h1H⟩, mul_one]
    have hsupp_sub : hamelSupp b (q : ℝ) ⊆ {⟨1, h1H⟩} := by
      intro x hx
      rw [mem_hamelSupp, hq_eq, hamelCoord_rat_smul] at hx
      have hne : hamelCoord b x (b ⟨1, h1H⟩) ≠ 0 := right_ne_zero_of_mul hx
      rw [Finset.mem_singleton]
      by_contra hne_x
      exact hne (hamelCoord_basis_ne b hne_x)
    exact (Finset.card_le_card hsupp_sub).trans (by simp)
  exact @IsNowhereDense.mono ℝ tauH _ _ hsub (hamelBoundedSupp_isNowhereDense_tauH b 1)

end RationalsIrrationalsTranscendentals

end Papers.arxiv_2608_16942

end
