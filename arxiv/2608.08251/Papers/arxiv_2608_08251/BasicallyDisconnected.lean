module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Kuznetsov, "The Algebra of
   compact-open subsets in the spectrum of the ring $C(T)$ for an infinite compact Hausdorff
   space $T$", arXiv:2608.08251v1, https://arxiv.org/abs/2608.08251v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.MeasureAlgebra
public import PaperLib.Topology.ContinuousMap.FSpace
public import PaperLib.Topology.Spectral.Esakia

import Papers.arxiv_2608_08251.BezoutCriterion

/-!
# Beyond $\beta D$: Basically Disconnected Spaces and Hyperstonean Spectra

This module formalizes Section 5 of Evgeny Kuznetsov,
*The Algebra of compact-open subsets in the spectrum of the ring $C(T)$ for an infinite compact
Hausdorff space $T$* (`arXiv:2608.08251v1`), inside `namespace Papers.arxiv_2608_08251`:

1. **Clopen gluing specializations**: finite clopen gluing (`ContinuousMap.exists_gluing_fin`),
   vanishing-at-infinity countable clopen gluing (`ContinuousMap.exists_gluing_of_tendsto_norm`),
   and bounded countable partition gluing on compact basically disconnected spaces and Stone spaces
   (`ContinuousMap.exists_gluing_of_countablePartition`,
   `ContinuousMap.exists_gluing_stoneSpectrum_of_countablePartition`), together with the local
   compactness instance `TopologicalSpace.Clopens.instCompactSpaceSubtype` on clopen subsets of
   compact spaces.
2. **Cell-based diagonal obstruction on Stone spaces of $\sigma$-complete Boolean algebras**:
   density of a countable partition inside its target basic clopen set
   (`StoneSpectrum.basicSet_subset_closure_iUnion_of_countablePartition`), and the theorem that
   whenever a $\sigma$-complete Boolean algebra $\mathcal{B}$ admits a countable grid,
   `CompactOpens (PrimeSpectrum C(StoneSpectrum B, ℝ))` is not a Heyting lattice
   (`StoneSpectrum.not_isHeytingLattice_compactOpens_primeSpectrum_of_countableGrid`) and its
   Priestley dual is not an Esakia space
   (`StoneSpectrum.not_esakiaSpace_priestleyDual_primeSpectrum_of_countableGrid`).
3. **Hyperstonean Lebesgue measure algebra corollary**: Boolean $\sigma$-completeness of every
   measure algebra (`MeasureTheory.MeasureAlgebra.instIsSigmaComplete`), an explicit dyadic
   countable grid on the Lebesgue measure algebra of $[0, 1]$
   (`MeasureTheory.MeasureAlgebra.dyadicCountableGridIcc`), and failure of the Heyting and Esakia
   properties for the spectrum of $C(\mathrm{Stone}(\mathcal{M}([0,1])))$
   (`MeasureTheory.MeasureAlgebra.not_isHeytingLattice_compactOpens_primeSpectrum_lebesgueIcc`,
   `MeasureTheory.MeasureAlgebra.not_esakiaSpace_priestleyDual_primeSpectrum_lebesgueIcc`).

## Main declarations

- `TopologicalSpace.Clopens.instCompactSpaceSubtype`: compactness of any clopen subset of a
  compact topological space.
- `ContinuousMap.exists_gluing_fin`, `ContinuousMap.exists_gluing_of_tendsto_norm`,
  `ContinuousMap.exists_gluing_of_countablePartition`,
  `ContinuousMap.exists_gluing_stoneSpectrum_of_countablePartition`: finite, vanishing-norm
  countable, and Dedekind $\sigma$-complete clopen gluing theorems.
- `StoneSpectrum.basicSet_subset_closure_iUnion_of_countablePartition`,
  `StoneSpectrum.not_isHeytingLattice_compactOpens_primeSpectrum_of_countableGrid`,
  `StoneSpectrum.not_esakiaSpace_priestleyDual_primeSpectrum_of_countableGrid`: density of
  countable partitions in `StoneSpectrum` and the cell-based diagonal obstruction.
- `MeasureTheory.MeasureAlgebra.instIsSigmaComplete`,
  `MeasureTheory.MeasureAlgebra.dyadicCountableGridIcc`,
  `MeasureTheory.MeasureAlgebra.dyadicCountableGridIcc_row`,
  `MeasureTheory.MeasureAlgebra.not_isHeytingLattice_compactOpens_primeSpectrum_lebesgueIcc`,
  `MeasureTheory.MeasureAlgebra.not_esakiaSpace_priestleyDual_primeSpectrum_lebesgueIcc`:
  $\sigma$-completeness of measure algebras, explicit dyadic grid on $[0, 1]$, and the
  hyperstonean counterexample.

## Source correspondence

- Evgeny Kuznetsov, `arXiv:2608.08251v1`, Section 5:
  - Definition 21 (`def:basically-disconnected`): `TopologicalSpace.IsBasicallyDisconnected` and
    `TopologicalSpace.IsBasicallyDisconnected.zeroDimensionalSpace` (from
    `PaperLib.Topology.Separation.BasicallyDisconnected`).
  - Lemma 22 (`lem:finite-gluing`): `ContinuousMap.gluingFinset` (from
    `PaperLib.Topology.Separation.BasicallyDisconnected`, strictly generalized to arbitrary
    `TopologicalSpace` and `Finset ι`) and `ContinuousMap.exists_gluing_fin`.
  - Lemma 23 (`lem:tail-gluing`): `ContinuousMap.gluingTendstoZero` (from
    `PaperLib.Topology.Separation.BasicallyDisconnected`) and
    `ContinuousMap.exists_gluing_of_tendsto_norm`.
  - Lemma 24 (`lem:sigma-gluing`): `ContinuousMap.gluing_of_isBasicallyDisconnected` (from
    `PaperLib.Topology.Separation.BasicallyDisconnected`) and
    `ContinuousMap.exists_gluing_of_countablePartition`,
    `ContinuousMap.exists_gluing_stoneSpectrum_of_countablePartition`.
  - Definition 25 (`def:F-space`): `TopologicalSpace.IsFSpace` and `TopologicalSpace.isFSpace_iff`
    (from `PaperLib.Topology.ContinuousMap.FSpace`).
  - Lemma 27 (`lem:sigma-complete-implies-bd`):
    `StoneSpectrum.isBasicallyDisconnected_of_isSigmaComplete`
    (from `PaperLib.Topology.Separation.BasicallyDisconnected`).
  - Theorem 28 (`claim:beyond-betaD`):
    `StoneSpectrum.not_isHeytingLattice_compactOpens_primeSpectrum_of_countableGrid` and
    `StoneSpectrum.not_esakiaSpace_priestleyDual_primeSpectrum_of_countableGrid`.
  - Corollary 29 (`cor:hyperstonean`): `MeasureTheory.MeasureAlgebra.instIsSigmaComplete`,
    `MeasureTheory.MeasureAlgebra.dyadicCountableGridIcc`,
    `MeasureTheory.MeasureAlgebra.dyadicCountableGridIcc_row`,
    `MeasureTheory.MeasureAlgebra.not_isHeytingLattice_compactOpens_primeSpectrum_lebesgueIcc`,
    `MeasureTheory.MeasureAlgebra.not_esakiaSpace_priestleyDual_primeSpectrum_lebesgueIcc`.
-/

@[expose] public section

namespace Papers.arxiv_2608_08251

open Filter Set Topology
open scoped Function

/-! ### 1. Clopen gluing specializations -/

namespace TopologicalSpace.Clopens

open _root_.TopologicalSpace

/-- Any clopen subset of a compact space is compact as a subtype. -/
scoped instance instCompactSpaceSubtype {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (K : Clopens T) : CompactSpace K :=
  isCompact_iff_compactSpace.mp K.isClosed.isCompact

end TopologicalSpace.Clopens

open scoped _root_.Papers.arxiv_2608_08251.TopologicalSpace.Clopens

namespace ContinuousMap

open _root_.ContinuousMap

section GluingSpecializations

/-- Finite clopen gluing for a `Fin N`-indexed pairwise disjoint family of clopen sets. -/
theorem exists_gluing_fin {T : Type*} [TopologicalSpace T] {N : ℕ}
    (E : Fin N → TopologicalSpace.Clopens T) (hE : Pairwise (Disjoint on E))
    (φ : ∀ i : Fin N, C(E i, ℝ)) :
    ∃ g : C(T, ℝ), (∀ i (x : E i), g x.1 = φ i x) ∧ (∀ x, (∀ i, x ∉ E i) → g x = 0) := by
  refine ⟨gluingFinset Finset.univ E (hE.set_pairwise _) φ, ?_, ?_⟩
  · intro i x
    exact gluingFinset_apply_of_mem φ (Finset.mem_univ i) x.2
  · intro x hx
    exact gluingFinset_apply_of_notMem φ fun i _ ↦ hx i

/-- Vanishing-norm countable clopen gluing on a compact space: if `E n` are pairwise disjoint
clopen subsets of `T` and `‖φ n‖ → 0`, there is a continuous extension by `0` off `⋃ n, E n`. -/
theorem exists_gluing_of_tendsto_norm {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (E : ℕ → TopologicalSpace.Clopens T) (hE : Pairwise (Disjoint on E))
    (φ : ∀ n : ℕ, C(E n, ℝ)) (hφ : Tendsto (fun n ↦ ‖φ n‖) atTop (𝓝 0)) :
    ∃ g : C(T, ℝ), (∀ n (x : E n), g x.1 = φ n x) ∧ (∀ x, (∀ n, x ∉ E n) → g x = 0) := by
  have hdec : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : E n, |φ n x| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hφ ε hε)
    refine ⟨N, fun n hn x ↦ ?_⟩
    have hnorm : ‖φ n‖ < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg (φ n))] using hN n hn
    have hpt : |φ n x| ≤ ‖φ n‖ := by
      simpa [Real.norm_eq_abs] using (φ n).norm_coe_le_norm x
    exact hpt.trans hnorm.le
  refine ⟨gluingTendstoZero E hE φ hdec, ?_, ?_⟩
  · intro n x
    exact gluingTendstoZero_apply_of_mem E hE φ hdec x.2
  · intro x hx
    exact gluingTendstoZero_apply_of_notMem E hE φ hdec hx

/-- Countable partition gluing on a compact basically disconnected space: uniformly bounded
nonnegative continuous functions on a countable partition of unity of `Clopens T` glue to a
continuous function on `T`. -/
theorem exists_gluing_of_countablePartition {T : Type*} [TopologicalSpace T] [CompactSpace T]
    [TopologicalSpace.IsBasicallyDisconnected T]
    (P : BooleanAlgebra.CountablePartition (TopologicalSpace.Clopens T) ⊤)
    (f : ∀ j : ℕ, C(P.piece j, ℝ)) (hf0 : ∀ j x, 0 ≤ f j x)
    (hf_bdd : BddAbove (Set.range fun j ↦ ‖f j‖)) :
    ∃ φ : C(T, ℝ), ∀ j (x : P.piece j), φ x.1 = f j x := by
  obtain ⟨M, hM⟩ := hf_bdd
  refine gluing_of_isBasicallyDisconnected P.piece P.pairwise_disjoint f hf0 (B := M) fun j x ↦ ?_
  have hpt : |f j x| ≤ ‖f j‖ := by
    simpa [Real.norm_eq_abs] using (f j).norm_coe_le_norm x
  exact (le_abs_self _).trans (hpt.trans (hM (Set.mem_range_self j)))

/-- Stone-spectrum specialization of countable partition gluing for a $\sigma$-complete Boolean
algebra `B`. -/
theorem exists_gluing_stoneSpectrum_of_countablePartition {B : Type*} [BooleanAlgebra B]
    [BooleanAlgebra.IsSigmaComplete B] (P : BooleanAlgebra.CountablePartition B ⊤)
    (f : ∀ j : ℕ, C(StoneSpectrum.basicClopen (P.piece j), ℝ)) (hf0 : ∀ j x, 0 ≤ f j x)
    (hf_bdd : BddAbove (Set.range fun j ↦ ‖f j‖)) :
    ∃ φ : C(StoneSpectrum B, ℝ),
      ∀ j (x : StoneSpectrum.basicClopen (P.piece j)), φ x.1 = f j x := by
  have _ : TopologicalSpace.IsBasicallyDisconnected (StoneSpectrum B) :=
    StoneSpectrum.isBasicallyDisconnected_of_isSigmaComplete
  have hdisj : Pairwise (Disjoint on fun j ↦ StoneSpectrum.basicClopen (P.piece j)) := by
    intro j₁ j₂ hj
    rw [Function.onFun, disjoint_iff]
    apply TopologicalSpace.Clopens.ext
    rw [TopologicalSpace.Clopens.coe_inf, TopologicalSpace.Clopens.coe_bot,
      StoneSpectrum.coe_basicClopen, StoneSpectrum.coe_basicClopen, ← StoneSpectrum.basicSet_inf,
      disjoint_iff.mp (P.disjoint_piece hj), StoneSpectrum.basicSet_bot]
  obtain ⟨M, hM⟩ := hf_bdd
  refine gluing_of_isBasicallyDisconnected (fun j ↦ StoneSpectrum.basicClopen (P.piece j))
    hdisj f hf0 (B := M) fun j x ↦ ?_
  have hpt : |f j x| ≤ ‖f j‖ := by
    simpa [Real.norm_eq_abs] using (f j).norm_coe_le_norm x
  exact (le_abs_self _).trans (hpt.trans (hM (Set.mem_range_self j)))

end GluingSpecializations

end ContinuousMap

/-! ### 2. Cell-based diagonal obstruction on Stone spaces -/

namespace StoneSpectrum

open _root_.StoneSpectrum

section BeyondBetaD

/-- In the Stone spectrum of a $\sigma$-complete Boolean algebra `B`, the union of the basic sets
of a countable partition of `e : B` is dense in `basicSet e`. -/
theorem basicSet_subset_closure_iUnion_of_countablePartition {B : Type*} [BooleanAlgebra B]
    [BooleanAlgebra.IsSigmaComplete B] {e : B} (P : BooleanAlgebra.CountablePartition B e) :
    basicSet e ⊆ closure (⋃ t : ℕ, basicSet (P.piece t)) := by
  intro x hxe
  rw [mem_closure_iff]
  intro U hUo hxU
  obtain ⟨_, ⟨a, rfl⟩, hxa, haU⟩ :=
    isTopologicalBasis_range_basicSet.exists_subset_of_mem_open hxU hUo
  have hx_inf : x ∈ basicSet (a ⊓ e) := by
    rw [basicSet_inf]
    exact ⟨hxa, hxe⟩
  have hne_inf : a ⊓ e ≠ ⊥ := fun hbot ↦ by
    rw [hbot, basicSet_bot] at hx_inf
    exact hx_inf
  have he_eq : e = BooleanAlgebra.cSup P.piece := P.cSup_piece.symm
  have hdist : a ⊓ e = BooleanAlgebra.cSup (fun t ↦ a ⊓ P.piece t) := by
    conv_lhs => rw [he_eq]
    rw [BooleanAlgebra.inf_cSup_eq_cSup_inf]
  have hex_t : ∃ t : ℕ, a ⊓ P.piece t ≠ ⊥ := by
    by_contra! hall
    have hbot : a ⊓ e = ⊥ := by
      rw [hdist]
      simpa only [hall] using (BooleanAlgebra.cSup_const (⊥ : B) (ι := ℕ))
    exact hne_inf hbot
  obtain ⟨t, ht_ne⟩ := hex_t
  have hne_set : (basicSet (a ⊓ P.piece t)).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun hemp ↦
      ht_ne (basicSet_injective (hemp.trans basicSet_bot.symm))
  obtain ⟨y, hy⟩ := hne_set
  rw [basicSet_inf] at hy
  exact ⟨y, haU hy.1, Set.mem_iUnion.mpr ⟨t, hy.2⟩⟩

private lemma basicSet_nonempty_of_ne_bot {B : Type*} [BooleanAlgebra B] {a : B} (ha : a ≠ ⊥) :
    (basicSet a).Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun h ↦ ha (basicSet_injective (h.trans basicSet_bot.symm))

private lemma exp_neg_le_of_pos_le {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (hle : 1 / ε ≤ a) :
    Real.exp (-a) ≤ ε := by
  have h1 : a ≤ Real.exp a := le_of_lt (by linarith [Real.add_one_le_exp a])
  have hinv : (Real.exp a)⁻¹ ≤ a⁻¹ := inv_anti₀ ha h1
  have hε_inv : a⁻¹ ≤ ε := by
    rw [← one_div]
    exact (div_le_iff₀ ha).mpr ((mul_comm a ε) ▸ (div_le_iff₀ hε).mp hle)
  simpa only [Real.exp_neg] using hinv.trans hε_inv

private lemma exp_neg_nat_succ_tendsto_zero (k : ℕ) :
    ∀ ε > 0, ∃ N : ℕ, ∀ t ≥ N, Real.exp (-(((k : ℝ) + 1) * ((t : ℝ) + 1))) ≤ ε := by
  intro ε hε
  refine ⟨Nat.ceil (1 / ε), fun t ht ↦ ?_⟩
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have ht_ge : 1 / ε ≤ (t : ℝ) + 1 :=
    (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast (ht.trans (Nat.le_succ t)))
  have hmul_ge : 1 / ε ≤ ((k : ℝ) + 1) * ((t : ℝ) + 1) := by
    calc
      1 / ε ≤ (t : ℝ) + 1 := ht_ge
      _ = 1 * ((t : ℝ) + 1) := (one_mul _).symm
      _ ≤ ((k : ℝ) + 1) * ((t : ℝ) + 1) := by
        exact mul_le_mul_of_nonneg_right hk_ge (by positivity)
  exact exp_neg_le_of_pos_le (by positivity) hε hmul_ge

private def subCell {B : Type*} [BooleanAlgebra B] (G : BooleanAlgebra.CountableGrid B)
    (j t : ℕ) : TopologicalSpace.Clopens (basicClopen (G.row j)) where
  carrier := Subtype.val ⁻¹' basicSet (G.cell j t)
  isClopen' := (isClopen_basicSet (G.cell j t)).preimage continuous_subtype_val

private lemma subCell_pairwise_disjoint {B : Type*} [BooleanAlgebra B]
    (G : BooleanAlgebra.CountableGrid B) (j : ℕ) : Pairwise (Disjoint on subCell G j) := by
  intro t₁ t₂ ht
  rw [Function.onFun, ← TopologicalSpace.Clopens.coe_disjoint, Set.disjoint_left]
  intro x hx₁ hx₂
  have h1 : x.1 ∈ basicSet (G.cell j t₁) := hx₁
  have h2 : x.1 ∈ basicSet (G.cell j t₂) := hx₂
  have hinf : x.1 ∈ basicSet (G.cell j t₁ ⊓ G.cell j t₂) := by
    rw [basicSet_inf]
    exact ⟨h1, h2⟩
  have hdisj : G.cell j t₁ ⊓ G.cell j t₂ = ⊥ :=
    disjoint_iff.mp (G.cell_pairwise_disjoint' j ht)
  rw [hdisj, basicSet_bot] at hinf
  exact hinf

private noncomputable def rowExponentFn {B : Type*} [BooleanAlgebra B]
    (G : BooleanAlgebra.CountableGrid B) (j : ℕ) (k : ℕ) :
    C(basicClopen (G.row j), ℝ) :=
  ContinuousMap.gluingTendstoZero (subCell G j) (subCell_pairwise_disjoint G j)
    (fun t ↦ ContinuousMap.const _ (Real.exp (-(((k : ℝ) + 1) * ((t : ℝ) + 1)))))
    (fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exp_neg_nat_succ_tendsto_zero k ε hε
      refine ⟨N, fun t ht x ↦ ?_⟩
      simpa only [ContinuousMap.const_apply, abs_of_pos (Real.exp_pos _)] using hN t ht)

private lemma rowExponentFn_nonneg {B : Type*} [BooleanAlgebra B]
    (G : BooleanAlgebra.CountableGrid B) (j k : ℕ) (x : basicClopen (G.row j)) :
    0 ≤ rowExponentFn G j k x := by
  classical
  by_cases hex : ∃ t, x ∈ subCell G j t
  · obtain ⟨t, ht⟩ := hex
    rw [rowExponentFn, ContinuousMap.gluingTendstoZero_apply_of_mem _ _ _ _ ht]
    exact (Real.exp_pos _).le
  · push Not at hex
    rw [rowExponentFn, ContinuousMap.gluingTendstoZero_apply_of_notMem _ _ _ _ hex]

private lemma rowExponentFn_le_one {B : Type*} [BooleanAlgebra B]
    (G : BooleanAlgebra.CountableGrid B) (j k : ℕ) (x : basicClopen (G.row j)) :
    rowExponentFn G j k x ≤ 1 := by
  classical
  by_cases hex : ∃ t, x ∈ subCell G j t
  · obtain ⟨t, ht⟩ := hex
    rw [rowExponentFn, ContinuousMap.gluingTendstoZero_apply_of_mem _ _ _ _ ht]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  · push Not at hex
    rw [rowExponentFn, ContinuousMap.gluingTendstoZero_apply_of_notMem _ _ _ _ hex]
    norm_num

private lemma rowExponentFn_apply_cell {B : Type*} [BooleanAlgebra B]
    (G : BooleanAlgebra.CountableGrid B) (j k t : ℕ) {x : StoneSpectrum B}
    (hx : x ∈ basicSet (G.cell j t)) :
    rowExponentFn G j k ⟨x, basicSet_subset_iff.mpr (G.cell_le_row j t) hx⟩ =
      Real.exp (-(((k : ℝ) + 1) * ((t : ℝ) + 1))) :=
  ContinuousMap.gluingTendstoZero_apply_of_mem _ _ _ _ (by exact hx)

private lemma basicClopen_row_pairwise_disjoint {B : Type*} [BooleanAlgebra B]
    (G : BooleanAlgebra.CountableGrid B) :
    Pairwise (Disjoint on fun j ↦ basicClopen (G.row j)) := by
  intro j₁ j₂ hj
  rw [Function.onFun, disjoint_iff]
  apply TopologicalSpace.Clopens.ext
  rw [TopologicalSpace.Clopens.coe_inf, TopologicalSpace.Clopens.coe_bot,
    coe_basicClopen, coe_basicClopen, ← basicSet_inf,
    disjoint_iff.mp (G.disjoint_row hj), basicSet_bot]

private noncomputable def rowIndicator {B : Type*} [BooleanAlgebra B]
    (G : BooleanAlgebra.CountableGrid B) (j : ℕ) : C(StoneSpectrum B, ℝ) where
  toFun x := by classical exact if x ∈ basicSet (G.row j) then 1 else 0
  continuous_toFun := by
    classical
    refine continuous_of_cover_nhds
      (s := fun b : Bool ↦ if b then basicSet (G.row j) else (basicSet (G.row j))ᶜ)
      (fun x ↦ if hx : x ∈ basicSet (G.row j)
        then ⟨true, (isOpen_basicSet (G.row j)).mem_nhds hx⟩
        else ⟨false, (isClosed_basicSet (G.row j)).isOpen_compl.mem_nhds hx⟩) ?_
    rintro (_ | _)
    · exact continuousOn_const.congr fun _ hx ↦ ite_eq_right hx
    · exact continuousOn_const.congr fun _ hx ↦ ite_eq_left hx

private lemma rowIndicator_apply_of_mem {B : Type*} [BooleanAlgebra B]
    (G : BooleanAlgebra.CountableGrid B) {j : ℕ} {x : StoneSpectrum B}
    (hx : x ∈ basicSet (G.row j)) : rowIndicator G j x = 1 := by
  classical
  exact ite_eq_left hx

private lemma rowIndicator_apply_of_notMem {B : Type*} [BooleanAlgebra B]
    (G : BooleanAlgebra.CountableGrid B) {j : ℕ} {x : StoneSpectrum B}
    (hx : x ∉ basicSet (G.row j)) : rowIndicator G j x = 0 := by
  classical
  exact ite_eq_right hx

private lemma rowIndicator_idempotent {B : Type*} [BooleanAlgebra B]
    (G : BooleanAlgebra.CountableGrid B) (j : ℕ) :
    rowIndicator G j * rowIndicator G j = rowIndicator G j := by
  ext x
  by_cases hx : x ∈ basicSet (G.row j)
  · simp [rowIndicator_apply_of_mem G hx]
  · simp [rowIndicator_apply_of_notMem G hx]

private lemma rowIndicator_pow {B : Type*} [BooleanAlgebra B]
    (G : BooleanAlgebra.CountableGrid B) (j : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    rowIndicator G j ^ m = rowIndicator G j := by
  induction m with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hm)
  | succ n ih =>
    cases n with
    | zero => exact pow_one _
    | succ k =>
      rw [pow_succ, ih (Nat.succ_le_succ (Nat.zero_le k)), rowIndicator_idempotent]

private lemma exists_row_lower_bound {B : Type*} [BooleanAlgebra B]
    (G : BooleanAlgebra.CountableGrid B) {f g k : C(StoneSpectrum B, ℝ)}
    (hrad : ((Ideal.span {g}).radical.colon (Ideal.span {f})).radical =
      (Ideal.span {k}).radical)
    (he_mem : ∀ j : ℕ, rowIndicator G j ∈ (Ideal.span {g}).radical.colon (Ideal.span {f}))
    (j : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ basicSet (G.row j), δ ≤ |k x| := by
  have he_rad : rowIndicator G j ∈ (Ideal.span {k}).radical := hrad ▸ Ideal.le_radical (he_mem j)
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp he_rad
  have he_span : rowIndicator G j ∈ Ideal.span {k} := by
    cases m with
    | zero =>
      rw [pow_zero] at hm
      simpa only [mul_one] using Ideal.mul_mem_left _ (rowIndicator G j) hm
    | succ n =>
      rwa [rowIndicator_pow G j (Nat.succ_le_succ (Nat.zero_le n))] at hm
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp he_span
  obtain ⟨M₀, hM₀⟩ := (isCompact_range b.continuous.abs).bddAbove
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hb_le : ∀ x : StoneSpectrum B, |b x| ≤ M := fun x ↦
    (hM₀ (Set.mem_range_self x)).trans (le_max_left _ _)
  let S : Set ℝ := (fun x : StoneSpectrum B ↦ |k x|) '' basicSet (G.row j)
  have hS_ne : S.Nonempty := (basicSet_nonempty_of_ne_bot (G.row_ne_bot j)).image _
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg _⟩
  have hinv_le : 1 / M ≤ sInf S := by
    refine le_csInf hS_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    have hpt : (1 : ℝ) = k x * b x := by
      have h1 := DFunLike.congr_fun hb x
      rw [ContinuousMap.mul_apply, rowIndicator_apply_of_mem G hx] at h1
      exact h1
    have habs : (1 : ℝ) = |k x| * |b x| := by
      have := congrArg abs hpt
      simpa only [abs_one, abs_mul] using this
    have hle_M : (1 : ℝ) ≤ |k x| * M := habs ▸ mul_le_mul_of_nonneg_left (hb_le x) (abs_nonneg _)
    exact (div_le_iff₀ hM_pos).mpr hle_M
  refine ⟨sInf S, lt_of_lt_of_le (one_div_pos.mpr hM_pos) hinv_le, fun x hx ↦ ?_⟩
  exact csInf_le hS_bdd ⟨x, hx, rfl⟩

private lemma exists_f_g_row_idempotents {B : Type*} [BooleanAlgebra B]
    [BooleanAlgebra.IsSigmaComplete B] (G : BooleanAlgebra.CountableGrid B) :
    ∃ f g : C(StoneSpectrum B, ℝ),
      (∀ j t x, x ∈ basicSet (G.cell j t) → f x = Real.exp (-((t : ℝ) + 1))) ∧
      (∀ j t x, x ∈ basicSet (G.cell j t) →
        g x = Real.exp (-(((j : ℝ) + 1) * ((t : ℝ) + 1)))) ∧
      (∀ j : ℕ, rowIndicator G j ∈ (Ideal.span {g}).radical.colon (Ideal.span {f})) := by
  have _ : TopologicalSpace.IsBasicallyDisconnected (StoneSpectrum B) :=
    isBasicallyDisconnected_of_isSigmaComplete
  obtain ⟨f, hf_row⟩ := ContinuousMap.gluing_of_isBasicallyDisconnected
    (fun j ↦ basicClopen (G.row j)) (basicClopen_row_pairwise_disjoint G)
    (fun j ↦ rowExponentFn G j 0)
    (fun j x ↦ rowExponentFn_nonneg G j 0 x)
    (fun j x ↦ rowExponentFn_le_one G j 0 x)
  obtain ⟨g, hg_row⟩ := ContinuousMap.gluing_of_isBasicallyDisconnected
    (fun j ↦ basicClopen (G.row j)) (basicClopen_row_pairwise_disjoint G)
    (fun j ↦ rowExponentFn G j j)
    (fun j x ↦ rowExponentFn_nonneg G j j x)
    (fun j x ↦ rowExponentFn_le_one G j j x)
  have hf_cell : ∀ j t x, x ∈ basicSet (G.cell j t) →
      f x = Real.exp (-((t : ℝ) + 1)) := fun j t x hx ↦ by
    have hx_row : x ∈ basicSet (G.row j) := basicSet_subset_iff.mpr (G.cell_le_row j t) hx
    rw [hf_row j ⟨x, hx_row⟩, rowExponentFn_apply_cell G j 0 t hx]
    simp
  have hg_cell : ∀ j t x, x ∈ basicSet (G.cell j t) →
      g x = Real.exp (-(((j : ℝ) + 1) * ((t : ℝ) + 1))) := fun j t x hx ↦ by
    have hx_row : x ∈ basicSet (G.row j) := basicSet_subset_iff.mpr (G.cell_le_row j t) hx
    rw [hg_row j ⟨x, hx_row⟩, rowExponentFn_apply_cell G j j t hx]
  have hpow_row : ∀ j : ℕ, ∀ x ∈ basicSet (G.row j), (f ^ (j + 1)) x = g x := by
    intro j x hx
    have hdense : basicSet (G.row j) ⊆ closure (⋃ t : ℕ, basicSet (G.cell j t)) :=
      basicSet_subset_closure_iUnion_of_countablePartition (G.cellPartition j)
    have hsub : (⋃ t : ℕ, basicSet (G.cell j t)) ⊆
        {y : StoneSpectrum B | (f ^ (j + 1)) y = g y} := by
      intro y hy
      obtain ⟨t, hy_t⟩ := Set.mem_iUnion.mp hy
      rw [Set.mem_ofPred_eq, ContinuousMap.pow_apply, hf_cell j t y hy_t, hg_cell j t y hy_t,
        ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hclosed : IsClosed {y : StoneSpectrum B | (f ^ (j + 1)) y = g y} :=
      isClosed_eq (f ^ (j + 1)).continuous g.continuous
    exact closure_minimal hsub hclosed (hdense hx)
  refine ⟨f, g, hf_cell, hg_cell, fun j ↦ ?_⟩
  rw [PrimeSpectrum.mem_radical_span_singleton_colon_iff, Ideal.mem_radical_iff]
  refine ⟨j + 1, Ideal.mem_span_singleton.mpr ⟨rowIndicator G j, ?_⟩⟩
  ext x
  rw [ContinuousMap.pow_apply, ContinuousMap.mul_apply, ContinuousMap.mul_apply, mul_pow]
  by_cases hx : x ∈ basicSet (G.row j)
  · have h1 : rowIndicator G j x = 1 := rowIndicator_apply_of_mem G hx
    rw [h1, one_pow, one_mul, mul_comm, one_mul]
    exact hpow_row j x hx
  · have h0 : rowIndicator G j x = 0 := rowIndicator_apply_of_notMem G hx
    rw [h0, zero_pow (Nat.succ_ne_zero j), zero_mul, mul_zero]

private lemma exists_diagonal_mem_span_k {B : Type*} [BooleanAlgebra B]
    (G : BooleanAlgebra.CountableGrid B) {k : C(StoneSpectrum B, ℝ)} {δ : ℕ → ℝ}
    (hδ_pos : ∀ j : ℕ, 0 < δ j)
    (hδ_le : ∀ j : ℕ, ∀ x ∈ basicSet (G.row j), δ j ≤ |k x|) :
    ∃ (t : ℕ → ℕ) (h : C(StoneSpectrum B, ℝ)),
      (∀ j : ℕ, (j : ℝ) + 1 < (t j : ℝ) + 1) ∧
      (∀ j x, x ∈ basicSet (G.cell j (t j)) → h x = Real.exp (-((t j : ℝ) + 1))) ∧
      h ∈ Ideal.span {k} := by
  let t : ℕ → ℕ := fun j ↦ Nat.floor (((j : ℝ) + 1) + max 0 (-Real.log (δ j))) + 1
  have ht_gt : ∀ j : ℕ, ((j : ℝ) + 1) + max 0 (-Real.log (δ j)) < (t j : ℝ) + 1 := fun j ↦ by
    have h1 : ((j : ℝ) + 1) + max 0 (-Real.log (δ j)) <
        (Nat.floor (((j : ℝ) + 1) + max 0 (-Real.log (δ j))) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : (Nat.floor (((j : ℝ) + 1) + max 0 (-Real.log (δ j))) : ℝ) + 1 ≤ (t j : ℝ) + 1 := by
      simp only [t, Nat.cast_add, Nat.cast_one]
      linarith
    exact h1.trans_le h2
  have ht_gt_j : ∀ j : ℕ, (j : ℝ) + 1 < (t j : ℝ) + 1 := fun j ↦
    (le_add_of_nonneg_right (le_max_left _ _)).trans_lt (ht_gt j)
  have hexp_div : ∀ j : ℕ, Real.exp (-((t j : ℝ) + 1)) / δ j ≤ Real.exp (-((j : ℝ) + 1)) := by
    intro j
    have hlog : (j : ℝ) + 1 - Real.log (δ j) < (t j : ℝ) + 1 := by
      rw [sub_eq_add_neg]
      exact (add_le_add_right (le_max_right 0 (-Real.log (δ j))) ((j : ℝ) + 1)).trans_lt (ht_gt j)
    have hlt : -((t j : ℝ) + 1) < -((j : ℝ) + 1) + Real.log (δ j) := by linarith
    have hexp_lt : Real.exp (-((t j : ℝ) + 1)) < Real.exp (-((j : ℝ) + 1)) * δ j := by
      calc
        Real.exp (-((t j : ℝ) + 1))
            < Real.exp (-((j : ℝ) + 1) + Real.log (δ j)) := Real.exp_lt_exp.mpr hlt
        _ = Real.exp (-((j : ℝ) + 1)) * Real.exp (Real.log (δ j)) := Real.exp_add _ _
        _ = Real.exp (-((j : ℝ) + 1)) * δ j := by rw [Real.exp_log (hδ_pos j)]
    exact ((div_lt_iff₀ (hδ_pos j)).mpr hexp_lt).le
  let D : ℕ → TopologicalSpace.Clopens (StoneSpectrum B) := fun j ↦ basicClopen (G.cell j (t j))
  have hD_disj : Pairwise (Disjoint on D) := fun j₁ j₂ hj ↦ by
    rw [Function.onFun, disjoint_iff]
    apply TopologicalSpace.Clopens.ext
    rw [TopologicalSpace.Clopens.coe_inf, TopologicalSpace.Clopens.coe_bot,
      coe_basicClopen, coe_basicClopen, ← basicSet_inf,
      disjoint_iff.mp (G.disjoint_cell (fun heq ↦ hj (Prod.ext_iff.mp heq).1)), basicSet_bot]
  have hk_ne : ∀ j (x : D j), k x.1 ≠ 0 := fun j x hx0 ↦ by
    have hx_row : x.1 ∈ basicSet (G.row j) := basicSet_subset_iff.mpr (G.cell_le_row j (t j)) x.2
    have hle := hδ_le j x.1 hx_row
    rw [hx0, abs_zero] at hle
    exact (hδ_pos j).not_ge hle
  obtain ⟨h, hh_mem, hh_not⟩ := ContinuousMap.exists_gluing_of_tendsto_norm D hD_disj
    (fun j ↦ ContinuousMap.const _ (Real.exp (-((t j : ℝ) + 1)))) (by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exp_neg_nat_succ_tendsto_zero 0 (ε / 2) (half_pos hε)
      refine eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun x ↦ ?_)
        (half_lt_self hε)
      have hpos_le : Real.exp (-((t j : ℝ) + 1)) ≤ Real.exp (-((j : ℝ) + 1)) :=
        Real.exp_le_exp.mpr (neg_le_neg (ht_gt_j j).le)
      have h1 : Real.exp (-((j : ℝ) + 1)) ≤ ε / 2 := by
        simpa only [Nat.cast_zero, zero_add, one_mul] using hN j hj
      simpa only [ContinuousMap.const_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
        hpos_le.trans h1)
  obtain ⟨q, hq_mem, hq_not⟩ := ContinuousMap.exists_gluing_of_tendsto_norm D hD_disj
    (fun j ↦ ⟨fun x : D j ↦ Real.exp (-((t j : ℝ) + 1)) / k x.1,
      continuous_const.div (k.continuous.comp continuous_subtype_val) (hk_ne j)⟩) (by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exp_neg_nat_succ_tendsto_zero 0 (ε / 2) (half_pos hε)
      refine eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun x ↦ ?_)
        (half_lt_self hε)
      have hx_row : x.1 ∈ basicSet (G.row j) := basicSet_subset_iff.mpr (G.cell_le_row j (t j)) x.2
      have hdiv : Real.exp (-((t j : ℝ) + 1)) / |k x.1| ≤ Real.exp (-((t j : ℝ) + 1)) / δ j :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (hδ_pos j) (hδ_le j x.1 hx_row)
      have h1 : Real.exp (-((j : ℝ) + 1)) ≤ ε / 2 := by
        simpa only [Nat.cast_zero, zero_add, one_mul] using hN j hj
      change |Real.exp (-((t j : ℝ) + 1)) / k x.1| ≤ ε / 2
      rw [abs_div, abs_of_pos (Real.exp_pos _)]
      exact hdiv.trans ((hexp_div j).trans h1))
  refine ⟨t, h, ht_gt_j, fun j x hx ↦ ?_, Ideal.mem_span_singleton.mpr ⟨q, ?_⟩⟩
  · simpa only [ContinuousMap.const_apply] using hh_mem j ⟨x, hx⟩
  · ext x
    rw [ContinuousMap.mul_apply]
    by_cases hex : ∃ j, x ∈ D j
    · obtain ⟨j, hj⟩ := hex
      have hk0 : k x ≠ 0 := hk_ne j ⟨x, hj⟩
      rw [hh_mem j ⟨x, hj⟩, hq_mem j ⟨x, hj⟩]
      change Real.exp (-((t j : ℝ) + 1)) = k x * (Real.exp (-((t j : ℝ) + 1)) / k x)
      rw [mul_div_cancel₀ _ hk0]
    · push Not at hex
      rw [hh_not x hex, hq_not x hex, mul_zero]

private lemma diagonal_growth_contradiction {B : Type*} [BooleanAlgebra B]
    (G : BooleanAlgebra.CountableGrid B) {f g h : C(StoneSpectrum B, ℝ)} {t : ℕ → ℕ}
    (ht_gt_j : ∀ j : ℕ, (j : ℝ) + 1 < (t j : ℝ) + 1)
    (hf_cell : ∀ j t x, x ∈ basicSet (G.cell j t) → f x = Real.exp (-((t : ℝ) + 1)))
    (hg_cell : ∀ j t x, x ∈ basicSet (G.cell j t) →
      g x = Real.exp (-(((j : ℝ) + 1) * ((t : ℝ) + 1))))
    (hh_cell : ∀ j x, x ∈ basicSet (G.cell j (t j)) → h x = Real.exp (-((t j : ℝ) + 1)))
    (hh_rad : h ∈ ((Ideal.span {g}).radical.colon (Ideal.span {f})).radical) : False := by
  obtain ⟨r, hr⟩ := Ideal.mem_radical_iff.mp hh_rad
  rw [PrimeSpectrum.mem_radical_span_singleton_colon_iff, Ideal.mem_radical_iff] at hr
  obtain ⟨m, hm⟩ := hr
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hm
  obtain ⟨M_c, hM_c⟩ := (isCompact_range c.continuous).bddAbove
  let j₀ : ℕ := m * (r + 1) + Nat.ceil (max M_c 0)
  have hj₀_ge : (1 : ℝ) ≤ ((j₀ : ℝ) + 1) - (m : ℝ) * ((r : ℝ) + 1) := by
    have : (m : ℝ) * ((r : ℝ) + 1) ≤ (j₀ : ℝ) := by
      exact_mod_cast Nat.le_add_right (m * (r + 1)) (Nat.ceil (max M_c 0))
    linarith
  have htj₀_gt_Mc : M_c < (t j₀ : ℝ) + 1 := by
    have hceil : M_c ≤ (Nat.ceil (max M_c 0) : ℝ) :=
      (le_max_left M_c 0).trans (Nat.le_ceil _)
    have hj₀_ceil : (Nat.ceil (max M_c 0) : ℝ) ≤ (j₀ : ℝ) := by
      exact_mod_cast Nat.le_add_left (Nat.ceil (max M_c 0)) (m * (r + 1))
    exact (hceil.trans (hj₀_ceil.trans (by linarith))).trans_lt (ht_gt_j j₀)
  obtain ⟨x₀, hx₀⟩ := basicSet_nonempty_of_ne_bot (G.cell_ne_bot j₀ (t j₀))
  have hc_pt : c x₀ * g x₀ = ((h ^ r * f) ^ m) x₀ := by
    have hpt := (DFunLike.congr_fun hc x₀).symm
    rwa [ContinuousMap.mul_apply, mul_comm] at hpt
  have hlhs : ((h ^ r * f) ^ m) x₀ =
      Real.exp (-(((m : ℝ) * ((r : ℝ) + 1)) * ((t j₀ : ℝ) + 1))) := by
    rw [ContinuousMap.pow_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
      hh_cell j₀ x₀ hx₀, hf_cell j₀ (t j₀) x₀ hx₀, ← pow_succ, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hlhs, hg_cell j₀ (t j₀) x₀ hx₀] at hc_pt
  have hc_eq : c x₀ = Real.exp ((((j₀ : ℝ) + 1) - (m : ℝ) * ((r : ℝ) + 1)) * ((t j₀ : ℝ) + 1)) := by
    have hmul : c x₀ = Real.exp (-(((m : ℝ) * ((r : ℝ) + 1)) * ((t j₀ : ℝ) + 1))) *
        Real.exp (((j₀ : ℝ) + 1) * ((t j₀ : ℝ) + 1)) := by
      calc
        c x₀ = c x₀ * (Real.exp (-(((j₀ : ℝ) + 1) * ((t j₀ : ℝ) + 1))) *
            Real.exp (((j₀ : ℝ) + 1) * ((t j₀ : ℝ) + 1))) := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ = (c x₀ * Real.exp (-(((j₀ : ℝ) + 1) * ((t j₀ : ℝ) + 1)))) *
            Real.exp (((j₀ : ℝ) + 1) * ((t j₀ : ℝ) + 1)) := by ring
        _ = _ := by rw [hc_pt]
    rw [hmul, ← Real.exp_add]
    congr 1
    ring
  have h_arg_gt : M_c < (((j₀ : ℝ) + 1) - (m : ℝ) * ((r : ℝ) + 1)) * ((t j₀ : ℝ) + 1) := by
    have h1 : (t j₀ : ℝ) + 1 ≤ (((j₀ : ℝ) + 1) - (m : ℝ) * ((r : ℝ) + 1)) * ((t j₀ : ℝ) + 1) := by
      calc
        (t j₀ : ℝ) + 1 = 1 * ((t j₀ : ℝ) + 1) := (one_mul _).symm
        _ ≤ (((j₀ : ℝ) + 1) - (m : ℝ) * ((r : ℝ) + 1)) * ((t j₀ : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hj₀_ge (by positivity)
    exact htj₀_gt_Mc.trans_le h1
  have hc_gt : M_c < c x₀ := by
    rw [hc_eq]
    have hexp_le := Real.add_one_le_exp
      ((((j₀ : ℝ) + 1) - (m : ℝ) * ((r : ℝ) + 1)) * ((t j₀ : ℝ) + 1))
    linarith
  exact (hM_c (Set.mem_range_self x₀)).not_gt hc_gt

/-- **Generalized diagonal obstruction**: if a $\sigma$-complete Boolean algebra `B` admits a
countable grid, then the lattice of compact open subsets of `PrimeSpectrum C(StoneSpectrum B, ℝ)`
is not a Heyting lattice. -/
theorem not_isHeytingLattice_compactOpens_primeSpectrum_of_countableGrid {B : Type*}
    [BooleanAlgebra B] [BooleanAlgebra.IsSigmaComplete B] (G : BooleanAlgebra.CountableGrid B) :
    ¬ IsHeytingLattice
        (TopologicalSpace.CompactOpens (PrimeSpectrum C(StoneSpectrum B, ℝ))) := by
  classical
  have _ : TopologicalSpace.IsBasicallyDisconnected (StoneSpectrum B) :=
    isBasicallyDisconnected_of_isSigmaComplete
  have _ : IsBezout C(StoneSpectrum B, ℝ) :=
    TopologicalSpace.IsBasicallyDisconnected.isBezout_continuousMap
  intro hHeyt
  obtain ⟨f, g, hf_cell, hg_cell, he_mem⟩ := exists_f_g_row_idempotents G
  obtain ⟨k, hrad⟩ :=
    PrimeSpectrum.isHeytingLattice_compactOpens_iff_exists_radical_colon_eq.mp hHeyt f g
  have hdelta_ex : ∀ j : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ basicSet (G.row j), δ ≤ |k x| :=
    fun j ↦ exists_row_lower_bound G hrad he_mem j
  choose δ hδ_pos hδ_le using hdelta_ex
  obtain ⟨t, h, ht_gt_j, hh_cell, hh_in_k⟩ := exists_diagonal_mem_span_k G hδ_pos hδ_le
  exact diagonal_growth_contradiction G ht_gt_j hf_cell hg_cell hh_cell
    (hrad ▸ Ideal.le_radical hh_in_k)

/-- Esakia-space corollary of the generalized diagonal obstruction: the Priestley dual of
`PrimeSpectrum C(StoneSpectrum B, ℝ)` is not an Esakia space whenever `B` is a $\sigma$-complete
Boolean algebra admitting a countable grid. -/
theorem not_esakiaSpace_priestleyDual_primeSpectrum_of_countableGrid {B : Type*}
    [BooleanAlgebra B] [BooleanAlgebra.IsSigmaComplete B] (G : BooleanAlgebra.CountableGrid B) :
    ¬ EsakiaSpace (TopologicalSpace.PriestleyDual
        (PrimeSpectrum C(StoneSpectrum B, ℝ))) := by
  rw [SpectralSpace.esakiaSpace_priestleyDual_iff_isHeytingLattice_compactOpens]
  exact not_isHeytingLattice_compactOpens_primeSpectrum_of_countableGrid G

end BeyondBetaD

end StoneSpectrum

end Papers.arxiv_2608_08251

end

/-! ### 3. Hyperstonean Lebesgue measure algebra corollary -/

public section

namespace Papers.arxiv_2608_08251

open scoped Function

namespace MeasureTheory.MeasureAlgebra

open _root_.MeasureTheory _root_.MeasureTheory.MeasureAlgebra

/-- Every measure algebra `MeasureTheory.MeasureAlgebra μ` is a $\sigma$-complete Boolean algebra,
with countable suprema given by `MeasureAlgebra.cSup`. -/
scoped instance instIsSigmaComplete {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    BooleanAlgebra.IsSigmaComplete (MeasureAlgebra μ) where
  exists_isLUB_of_countable S hS := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⊥, isLUB_empty_iff.mpr isBot_bot⟩
    · obtain ⟨f, rfl⟩ := hS.exists_eq_range hne
      exact ⟨MeasureAlgebra.cSup f, MeasureAlgebra.isLUB_range_cSup f⟩

private noncomputable def dyadicPt (u v : ℝ) (n : ℕ) : ℝ :=
  v - (1 / 2 : ℝ) ^ n * (v - u)

private lemma dyadicPt_zero (u v : ℝ) : dyadicPt u v 0 = u := by
  simp [dyadicPt]

private lemma dyadicPt_lt_succ {u v : ℝ} (huv : u < v) (n : ℕ) :
    dyadicPt u v n < dyadicPt u v (n + 1) := by
  simp only [dyadicPt]
  have hsub : 0 < v - u := sub_pos.mpr huv
  have hpow : (1 / 2 : ℝ) ^ (n + 1) < (1 / 2 : ℝ) ^ n := by
    rw [pow_succ]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]
  linarith [mul_lt_mul_of_pos_right hpow hsub]

private lemma dyadicPt_strictMono {u v : ℝ} (huv : u < v) : StrictMono (dyadicPt u v) :=
  strictMono_nat_of_lt_succ (dyadicPt_lt_succ huv)

private lemma dyadicPt_ge_left {u v : ℝ} (huv : u < v) (n : ℕ) : u ≤ dyadicPt u v n := by
  simpa only [dyadicPt_zero] using (dyadicPt_strictMono huv).monotone (Nat.zero_le n)

private lemma dyadicPt_lt_right {u v : ℝ} (huv : u < v) (n : ℕ) : dyadicPt u v n < v := by
  simp only [dyadicPt]
  have hpos : 0 < (1 / 2 : ℝ) ^ n * (v - u) :=
    mul_pos (pow_pos (by norm_num) n) (sub_pos.mpr huv)
  linarith

private lemma iUnion_Ico_dyadicPt {u v : ℝ} (huv : u < v) :
    (⋃ n : ℕ, Set.Ico (dyadicPt u v n) (dyadicPt u v (n + 1))) = Set.Ico u v := by
  classical
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ico]
  constructor
  · rintro ⟨n, hn1, hn2⟩
    exact ⟨(dyadicPt_ge_left huv n).trans hn1, hn2.trans (dyadicPt_lt_right huv (n + 1))⟩
  · rintro ⟨hux, hxv⟩
    have hpos : 0 < (v - x) / (v - u) := div_pos (sub_pos.mpr hxv) (sub_pos.mpr huv)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
    let P : ℕ → Prop := fun k ↦ (1 / 2 : ℝ) ^ k < (v - x) / (v - u)
    let k : ℕ := Nat.find (⟨m, hm⟩ : ∃ k, P k)
    have hk : P k := Nat.find_spec (⟨m, hm⟩ : ∃ k, P k)
    have hk0 : k ≠ 0 := fun h0 ↦ by
      have hk' : (1 / 2 : ℝ) ^ k < (v - x) / (v - u) := hk
      rw [h0, pow_zero] at hk'
      have hle : (v - x) / (v - u) ≤ 1 := (div_le_one (sub_pos.mpr huv)).mpr (by linarith)
      exact hk'.not_ge hle
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hlt : n < k := by
      rw [hn]
      exact Nat.lt_succ_self n
    have hn_min : ¬ P n := Nat.find_min (⟨m, hm⟩ : ∃ k, P k) hlt
    have hge : (v - x) / (v - u) ≤ (1 / 2 : ℝ) ^ n := not_lt.mp hn_min
    refine ⟨n, ?_, ?_⟩
    · have h1 := (div_le_iff₀ (sub_pos.mpr huv)).mp hge
      simp only [dyadicPt]
      linarith
    · have hk' : (1 / 2 : ℝ) ^ k < (v - x) / (v - u) := hk
      rw [hn, Nat.succ_eq_add_one] at hk'
      have h3 := (lt_div_iff₀ (sub_pos.mpr huv)).mp hk'
      simp only [dyadicPt]
      linarith

private lemma pairwise_disjoint_Ico_dyadicPt {u v : ℝ} (huv : u < v) :
    Pairwise (Disjoint on fun n ↦ Set.Ico (dyadicPt u v n) (dyadicPt u v (n + 1))) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  intro x ⟨hm1, hm2⟩ ⟨hn1, hn2⟩
  rcases lt_or_gt_of_ne hmn with hlt | hlt
  · have hle : dyadicPt u v (m + 1) ≤ dyadicPt u v n :=
      (dyadicPt_strictMono huv).monotone (Nat.succ_le_of_lt hlt)
    linarith
  · have hle : dyadicPt u v (n + 1) ≤ dyadicPt u v m :=
      (dyadicPt_strictMono huv).monotone (Nat.succ_le_of_lt hlt)
    linarith

private lemma mk_Ico_dyadicPt_ne_bot {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (n : ℕ) :
    MeasureAlgebra.mk ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (Set.Ico (dyadicPt u v n) (dyadicPt u v (n + 1))) measurableSet_Ico ≠ ⊥ := by
  rw [ne_eq, MeasureAlgebra.mk_eq_bot_iff, Measure.restrict_apply measurableSet_Ico]
  have hsub : Set.Ico (dyadicPt u v n) (dyadicPt u v (n + 1)) ⊆ Set.Icc (0 : ℝ) 1 :=
    fun x ⟨hx1, hx2⟩ ↦
      ⟨hu.trans ((dyadicPt_ge_left huv n).trans hx1),
        (hx2.trans (dyadicPt_lt_right huv (n + 1))).le.trans hv⟩
  rw [Set.inter_eq_left.mpr hsub, Real.volume_Ico]
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (dyadicPt_lt_succ huv n))).ne'

/-- Explicit dyadic countable grid on the Lebesgue measure algebra of `[0, 1]`. -/
noncomputable def dyadicCountableGridIcc :
    BooleanAlgebra.CountableGrid
      (MeasureAlgebra ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) :=
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  let rowSet : ℕ → Set ℝ := fun j ↦ Set.Ico (dyadicPt 0 1 j) (dyadicPt 0 1 (j + 1))
  let cellSet : ℕ → ℕ → Set ℝ := fun j t ↦
    Set.Ico (dyadicPt (dyadicPt 0 1 j) (dyadicPt 0 1 (j + 1)) t)
      (dyadicPt (dyadicPt 0 1 j) (dyadicPt 0 1 (j + 1)) (t + 1))
  { row := fun j ↦ MeasureAlgebra.mk μ₀ (rowSet j) measurableSet_Ico
    row_ne_bot' := fun j ↦ mk_Ico_dyadicPt_ne_bot le_rfl zero_lt_one le_rfl j
    row_pairwise_disjoint' := fun j₁ j₂ hj ↦ by
      rw [Function.onFun, MeasureAlgebra.disjoint_mk_iff]
      exact (pairwise_disjoint_Ico_dyadicPt zero_lt_one hj).aedisjoint
    isLUB_row' := by
      have htop : MeasureAlgebra.mk μ₀ (Set.Ico (0 : ℝ) 1) measurableSet_Ico = ⊤ := by
        rw [MeasureAlgebra.mk_eq_top_iff, Measure.restrict_apply measurableSet_Ico.compl]
        have heq : (Set.Ico (0 : ℝ) 1)ᶜ ∩ Set.Icc (0 : ℝ) 1 = {1} := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ico, not_and, not_lt,
            Set.mem_Icc, Set.mem_singleton_iff]
          constructor
          · rintro ⟨h1, h2, h3⟩
            exact le_antisymm h3 (h1 h2)
          · rintro rfl
            exact ⟨fun _ ↦ le_rfl, zero_le_one, le_rfl⟩
        rw [heq, Real.volume_singleton]
      have hmk_eq : MeasureAlgebra.mk μ₀ (⋃ j, rowSet j) (.iUnion fun _ ↦ measurableSet_Ico) =
          MeasureAlgebra.mk μ₀ (Set.Ico (0 : ℝ) 1) measurableSet_Ico := by
        rw [MeasureAlgebra.mk_eq_mk_iff,
          show (⋃ j, rowSet j) = Set.Ico (0 : ℝ) 1 from iUnion_Ico_dyadicPt zero_lt_one,
          symmDiff_self, Set.bot_eq_empty, measure_empty]
      have hlub := MeasureAlgebra.isLUB_range_cSup
        (fun j ↦ MeasureAlgebra.mk μ₀ (rowSet j) measurableSet_Ico)
      rwa [MeasureAlgebra.cSup_mk rowSet (fun _ ↦ measurableSet_Ico), hmk_eq, htop] at hlub
    cell := fun j t ↦ MeasureAlgebra.mk μ₀ (cellSet j t) measurableSet_Ico
    cell_ne_bot' := fun j t ↦
      mk_Ico_dyadicPt_ne_bot (dyadicPt_ge_left zero_lt_one j) (dyadicPt_lt_succ zero_lt_one j)
        (dyadicPt_lt_right zero_lt_one (j + 1)).le t
    cell_pairwise_disjoint' := fun j t₁ t₂ ht ↦ by
      rw [Function.onFun, MeasureAlgebra.disjoint_mk_iff]
      exact (pairwise_disjoint_Ico_dyadicPt (dyadicPt_lt_succ zero_lt_one j) ht).aedisjoint
    isLUB_cell' := fun j ↦ by
      have hmk_eq : MeasureAlgebra.mk μ₀ (⋃ t, cellSet j t) (.iUnion fun _ ↦ measurableSet_Ico) =
          MeasureAlgebra.mk μ₀ (rowSet j) measurableSet_Ico := by
        rw [MeasureAlgebra.mk_eq_mk_iff,
          show (⋃ t, cellSet j t) = rowSet j from
            iUnion_Ico_dyadicPt (dyadicPt_lt_succ zero_lt_one j),
          symmDiff_self, Set.bot_eq_empty, measure_empty]
      have hlub := MeasureAlgebra.isLUB_range_cSup
        (fun t ↦ MeasureAlgebra.mk μ₀ (cellSet j t) measurableSet_Ico)
      rwa [MeasureAlgebra.cSup_mk (cellSet j) (fun _ ↦ measurableSet_Ico), hmk_eq] at hlub }

/-- Explicit dyadic half-open interval formula for the rows of `dyadicCountableGridIcc`. -/
@[simp]
theorem dyadicCountableGridIcc_row (j : ℕ) :
    dyadicCountableGridIcc.row j = MeasureAlgebra.mk
      ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (Set.Ico (1 - (1 / 2 : ℝ) ^ j) (1 - (1 / 2 : ℝ) ^ (j + 1))) measurableSet_Ico := by
  simp only [dyadicCountableGridIcc, dyadicPt, sub_zero, mul_one]

/-- For the Lebesgue measure algebra $\mathcal{M}$ on $[0, 1]$ and its hyperstonean Stone space
$T = \mathrm{Stone}(\mathcal{M})$, the compact opens of $\mathrm{Spec}(C(T))$ do not form a
Heyting lattice. -/
theorem not_isHeytingLattice_compactOpens_primeSpectrum_lebesgueIcc :
    ¬ IsHeytingLattice (TopologicalSpace.CompactOpens (PrimeSpectrum C(StoneSpectrum
        (MeasureAlgebra ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))), ℝ))) :=
  StoneSpectrum.not_isHeytingLattice_compactOpens_primeSpectrum_of_countableGrid
    dyadicCountableGridIcc

/-- For the Lebesgue measure algebra $\mathcal{M}$ on $[0, 1]$ and
$T = \mathrm{Stone}(\mathcal{M})$, the Priestley dual of $\mathrm{Spec}(C(T))$ is not an Esakia
space. -/
theorem not_esakiaSpace_priestleyDual_primeSpectrum_lebesgueIcc :
    ¬ EsakiaSpace (TopologicalSpace.PriestleyDual (PrimeSpectrum C(StoneSpectrum
        (MeasureAlgebra ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))), ℝ))) :=
  StoneSpectrum.not_esakiaSpace_priestleyDual_primeSpectrum_of_countableGrid
    dyadicCountableGridIcc

end MeasureTheory.MeasureAlgebra

end Papers.arxiv_2608_08251

end
