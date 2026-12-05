module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Alvarado, Nicolás Arévalo-Hurtado,
   "The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$", arXiv:2601.05915,
   https://arxiv.org/abs/2601.05915, DOI: https://doi.org/10.3934/dcds.2026169. Original paper
   copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.BirkhoffSum.LevelSet
public import PaperLib.Dynamics.HyperbolicMarkovCoding.HolderPotential
public import Papers.arxiv_2601_05915.SchneiderMap
public import TauCeti.Probability.Process.PathLaw.Shift

/-!
# Symbolic Coding, Bounded-Valuation Subsystems, and Lyapunov Level Sets for $T_p$

Symbolic dynamics, compact bounded-valuation subsystems, and Lyapunov multifractal API for $T_p$
on `↥(IsLocalRing.maximalIdeal ℤ_[p])` under standard Lean axioms:
1. **Full-shift coding**: countability, zero Haar measure, and zero dimension of
   `finiteExpansionSet p`, `dimH Fᶜ = 1`, `schneiderRestrict p`, `codingMap p`, and
   `codingHomeomorph p : (ℕ → SchneiderSymbol p) ≃ₜ ↥((finiteExpansionSet p)ᶜ)`.
2. **Bounded subsystems $(T_{p,n}, p\mathbb{Z}_{p,n})$**: `BoundedSymbol p n` (`n * (p - 1)`),
   compact `boundedValSet p n` and `boundedValSet p n \ finiteExpansionSet p`,
   `boundedCodingHomeomorph p n`, and $p = 2, n = 1$ collapse at `-2`.
3. **Potentials, spectra, and Hölder spaces**: `geomPotential`, `HasLyapunovExp`, `lyapunovExp`,
   `lyapunovLevelSet`, `lyapunovSpectrum`, `boundedLyapunovLevelSet`, `boundedLyapunovSpectrum`,
   `dimH_le_of_prefix_wordCylinder_measure`, `IsPadicHolder`, and `cylinderVar`.

## Main declarations
- `Papers.arxiv_2601_05915.finiteExpansionSet`, `Papers.arxiv_2601_05915.schneiderRestrict`,
  `Papers.arxiv_2601_05915.codingMap`, `Papers.arxiv_2601_05915.codingHomeomorph`.
- `Papers.arxiv_2601_05915.BoundedSymbol`, `Papers.arxiv_2601_05915.toSchneiderSymbol`,
  `Papers.arxiv_2601_05915.boundedValSet`, `Papers.arxiv_2601_05915.schneiderBoundedRestrict`,
  `Papers.arxiv_2601_05915.boundedCodingHomeomorph`,
  `Papers.arxiv_2601_05915.neg_two_mem_maximalIdeal`,
  `Papers.arxiv_2601_05915.boundedValSet_two_one_sdiff_eq`.
- `Papers.arxiv_2601_05915.geomPotential`, `Papers.arxiv_2601_05915.HasLyapunovExp`,
  `Papers.arxiv_2601_05915.lyapunovExp`, `Papers.arxiv_2601_05915.lyapunovLevelSet`,
  `Papers.arxiv_2601_05915.lyapunovSpectrum`,
  `Papers.arxiv_2601_05915.boundedLyapunovLevelSet`,
  `Papers.arxiv_2601_05915.boundedLyapunovSpectrum`,
  `Papers.arxiv_2601_05915.dimH_le_of_prefix_wordCylinder_measure`,
  `Papers.arxiv_2601_05915.IsPadicHolder`, `Papers.arxiv_2601_05915.cylinderVar`,
  `Papers.arxiv_2601_05915.IsPadicHolder.isOneSidedHolder_comp_boundedCodingHomeomorph`.

## Source correspondence
Sections 1--3 of Matias Alvarado and Nicolás Arévalo-Hurtado,
*The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$* (`arXiv:2601.05915`):
- Section 1: `finiteExpansionSet`, `geomPotential`, `HasLyapunovExp`,
  `lyapunovExp`, `hasLyapunovExp_iff_tendsto_sum_iterDigitA`, `lyapunovLevelSet`,
  `lyapunovSpectrum`.
- Section 2: `codingMap`, `iInter_preimage_cylinder1_eq_singleton`, `codingHomeomorph`,
  `IsPadicHolder`, `cylinderVar`.
- Section 3: `BoundedSymbol`, `boundedValSet`, `schneiderBoundedRestrict`,
  `boundedCodingHomeomorph`, `boundedLyapunovLevelSet`, `boundedLyapunovSpectrum`,
  `dimH_le_of_prefix_wordCylinder_measure`.

## Formalization Notes
None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2601_05915

/-! ### Finite-Expansion Set $F$, Coding Map $\pi$, and Full-Shift Conjugacy -/

section FullShiftCoding
variable {p : ℕ} [hp : Fact p.Prime]
variable (p) in
/-- Set $F = \bigcup_{k \in \mathbb{N}} T_p^{-k}(\{0\})$ of points with a finite Schneider
continued-fraction expansion. -/
noncomputable def finiteExpansionSet : Set ↥(IsLocalRing.maximalIdeal ℤ_[p]) :=
  ⋃ k : ℕ, (schneiderMap p)^[k] ⁻¹' {0}
variable (p) in lemma finiteExpansionSet_def :
    finiteExpansionSet p = ⋃ k : ℕ, (schneiderMap p)^[k] ⁻¹' {0} := rfl
@[simp, grind =] theorem mem_finiteExpansionSet_iff {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} :
    x ∈ finiteExpansionSet p ↔ ∃ k : ℕ, (schneiderMap p)^[k] x = 0 := by
  simp [finiteExpansionSet_def]
/-- Membership in the infinite-expansion set `(finiteExpansionSet p)ᶜ` holds iff every forward
iterate under `schneiderMap p` is nonzero. -/
@[grind =] theorem mem_compl_finiteExpansionSet_iff {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} :
    x ∈ (finiteExpansionSet p)ᶜ ↔ ∀ k : ℕ, (schneiderMap p)^[k] x ≠ 0 := by
  simp [finiteExpansionSet_def]
/-- Zero belongs to `finiteExpansionSet p`. -/
theorem zero_mem_finiteExpansionSet :
    (0 : ↥(IsLocalRing.maximalIdeal ℤ_[p])) ∈ finiteExpansionSet p :=
  mem_finiteExpansionSet_iff.mpr ⟨0, rfl⟩
theorem ne_zero_of_mem_compl_finiteExpansionSet {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) : x ≠ 0 :=
  mem_compl_finiteExpansionSet_iff.mp hx 0
theorem schneiderMap_mem_compl_finiteExpansionSet {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) : schneiderMap p x ∈ (finiteExpansionSet p)ᶜ :=
  mem_compl_finiteExpansionSet_iff.mpr fun k ↦ by
    simpa [Function.iterate_succ_apply] using mem_compl_finiteExpansionSet_iff.mp hx (k + 1)
theorem iterate_mem_compl_finiteExpansionSet {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) (k : ℕ) : (schneiderMap p)^[k] x ∈ (finiteExpansionSet p)ᶜ :=
  mem_compl_finiteExpansionSet_iff.mpr fun j ↦ by
    simpa [Function.iterate_add_apply] using mem_compl_finiteExpansionSet_iff.mp hx (j + k)
private lemma countable_preimage_schneiderMap {A : Set ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hA : A.Countable) : (schneiderMap p ⁻¹' A).Countable := by
  have hsub : schneiderMap p ⁻¹' A ⊆ {0} ∪ ⋃ s : SchneiderSymbol p, invBranch s '' A := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Or.inl rfl
    · have hx_mem : x ∈ ({0} : Set ↥(IsLocalRing.maximalIdeal ℤ_[p]))ᶜ := hx0
      rw [← iUnion_cylinder1] at hx_mem; obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx_mem
      exact Or.inr (Set.mem_iUnion.mpr ⟨s, schneiderMap p x, hx,
        invBranch_schneiderMap hs.1 hs.2.1 hs.2.2⟩)
  exact ((Set.countable_singleton 0).union (Set.countable_iUnion fun _ ↦ hA.image _)).mono hsub
section
variable (p)
/-- The finite-expansion set `finiteExpansionSet p` is countable. -/
theorem countable_finiteExpansionSet : (finiteExpansionSet p).Countable := by
  rw [finiteExpansionSet_def]; refine Set.countable_iUnion fun k ↦ ?_
  induction k with
  | zero => exact Set.countable_singleton 0
  | succ _ ih =>
    simpa [Function.iterate_succ, Set.preimage_comp] using countable_preimage_schneiderMap ih
@[simp] theorem dimH_finiteExpansionSet : dimH (finiteExpansionSet p) = 0 :=
  (countable_finiteExpansionSet p).dimH_zero
@[simp] theorem padicHaar_finiteExpansionSet : padicHaar p (finiteExpansionSet p) = 0 :=
  (countable_finiteExpansionSet p).measure_zero (padicHaar p)
@[simp] theorem dimH_compl_finiteExpansionSet : dimH ((finiteExpansionSet p)ᶜ) = 1 := by
  have hd := congrArg dimH (Set.union_compl_self (finiteExpansionSet p))
  rwa [dimH_union, dimH_finiteExpansionSet, zero_max, dimH_univ_maximalIdeal] at hd
/-- Restriction of `schneiderMap p` to `(finiteExpansionSet p)ᶜ`. -/
noncomputable def schneiderRestrict (x : ↥((finiteExpansionSet p)ᶜ)) : ↥((finiteExpansionSet p)ᶜ) :=
  ⟨schneiderMap p x.1, schneiderMap_mem_compl_finiteExpansionSet x.2⟩
lemma schneiderRestrict_def (x : ↥((finiteExpansionSet p)ᶜ)) :
    schneiderRestrict p x = ⟨schneiderMap p x.1, schneiderMap_mem_compl_finiteExpansionSet x.2⟩ :=
  rfl
/-- `schneiderRestrict p` is continuous on `↥((finiteExpansionSet p)ᶜ)`. -/
theorem continuous_schneiderRestrict : Continuous (schneiderRestrict p) :=
  continuous_induced_rng.mpr <|
    continuousOn_schneiderMap_compl_singleton_zero.comp_continuous continuous_subtype_val fun x ↦
      ne_zero_of_mem_compl_finiteExpansionSet x.2
end
@[simp, grind =] theorem coe_schneiderRestrict (x : ↥((finiteExpansionSet p)ᶜ)) :
    (schneiderRestrict p x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) = schneiderMap p x.1 := rfl
@[simp] theorem coe_iterate_schneiderRestrict (k : ℕ) (x : ↥((finiteExpansionSet p)ᶜ)) :
    (((schneiderRestrict p)^[k] x : ↥((finiteExpansionSet p)ᶜ)) :
      ↥(IsLocalRing.maximalIdeal ℤ_[p])) = (schneiderMap p)^[k] x.1 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, coe_schneiderRestrict, Function.iterate_succ_apply]
private lemma ofFn_add_prefix {α : Type*} (ω : ℕ → α) (m d : ℕ) :
    List.ofFn (fun i : Fin (m + d) ↦ ω i.1) =
      List.ofFn (fun i : Fin m ↦ ω i.1) ++ List.ofFn (fun i : Fin d ↦ ω (m + i.1)) := by
  refine List.ext_getElem (by simp) fun j _ _ ↦ ?_
  rw [List.getElem_ofFn]; by_cases hjm : j < m
  · rw [List.getElem_append_left (by simpa using hjm), List.getElem_ofFn]
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hjm), List.getElem_ofFn]
    simp [Nat.add_sub_of_le (Nat.le_of_not_lt hjm)]
private lemma wordBranch_prefix_mem_of_le (ω : ℕ → SchneiderSymbol p) {m k : ℕ} (hmk : m ≤ k) :
    wordBranch (List.ofFn fun i : Fin k ↦ ω i.1) 0 ∈
      wordCylinder (List.ofFn fun i : Fin m ↦ ω i.1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  rw [ofFn_add_prefix, wordBranch_append]; exact wordBranch_mem_wordCylinder _ _
private lemma dist_le_zpow_of_mem_wordCylinder_ofFn {m : ℕ} (f : Fin m → SchneiderSymbol p)
    {x y : ↥(IsLocalRing.maximalIdeal ℤ_[p])} (hx : x ∈ wordCylinder (List.ofFn f))
    (hy : y ∈ wordCylinder (List.ofFn f)) : dist x y ≤ (p : ℝ) ^ (-(m + 1 : ℤ)) := by
  have hlen : m ≤ wordSumA (List.ofFn f) := by simpa using length_le_wordSumA (List.ofFn f)
  exact ((Metric.dist_le_diam_of_mem (isCompact_wordCylinder _).isBounded hx hy).trans_eq
    (diam_wordCylinder _)).trans (zpow_le_zpow_right₀ (Nat.one_lt_cast.mpr hp.out.one_lt).le
      (by omega))
private lemma cauchySeq_wordBranch_prefix (ω : ℕ → SchneiderSymbol p) :
    CauchySeq fun m : ℕ ↦ wordBranch (List.ofFn fun i : Fin m ↦ ω i.1) 0 := by
  rw [Metric.cauchySeq_iff]; intro ε hε; obtain ⟨M, hM⟩ := PadicInt.exists_pow_neg_lt p hε
  refine ⟨M, fun n₁ hn₁ n₂ hn₂ ↦ ((dist_le_zpow_of_mem_wordCylinder_ofFn _
    (wordBranch_prefix_mem_of_le ω hn₁) (wordBranch_prefix_mem_of_le ω hn₂)).trans
      (zpow_le_zpow_right₀ (Nat.one_lt_cast.mpr hp.out.one_lt).le (by omega))).trans_lt hM⟩
variable (p) in
/-- Symbolic coding map $\pi : E^{\mathbb{N}} \to p\mathbb{Z}_p$, defined as the limit of finite
prefix inverse branches `(List.ofFn (fun i : Fin m ↦ ω i.1)).foldr invBranch 0`. -/
noncomputable def codingMap (ω : ℕ → SchneiderSymbol p) : ↥(IsLocalRing.maximalIdeal ℤ_[p]) :=
  limUnder atTop fun m : ℕ ↦ (List.ofFn fun i : Fin m ↦ ω i.1).foldr invBranch 0
variable (p) in lemma codingMap_def (ω : ℕ → SchneiderSymbol p) : codingMap p ω =
      limUnder atTop fun m : ℕ ↦ (List.ofFn fun i : Fin m ↦ ω i.1).foldr invBranch 0 := rfl
/-- Prefix approximations `wordBranch (List.ofFn (fun i : Fin m ↦ ω i.1)) 0` converge to
`codingMap p ω`. -/
theorem tendsto_wordBranch_codingMap (ω : ℕ → SchneiderSymbol p) :
    Tendsto (fun m : ℕ ↦ wordBranch (List.ofFn fun i : Fin m ↦ ω i.1) 0)
      atTop (𝓝 (codingMap p ω)) := by
  obtain ⟨_, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_wordBranch_prefix ω)
  have hfun : (fun m : ℕ ↦ (List.ofFn fun i : Fin m ↦ ω i.1).foldr invBranch 0) =
      fun m : ℕ ↦ wordBranch (List.ofFn fun i : Fin m ↦ ω i.1) 0 :=
    funext fun _ ↦ (wordBranch_def _ _).symm
  rw [codingMap_def, hfun, hz.limUnder_eq]; exact hz
/-- `codingMap p ω` lies in every prefix cylinder `wordCylinder (List.ofFn ...)`. -/
theorem codingMap_mem_wordCylinder_ofFn (ω : ℕ → SchneiderSymbol p) (m : ℕ) :
    codingMap p ω ∈ wordCylinder (List.ofFn fun i : Fin m ↦ ω i.1) :=
  (isClosed_wordCylinder _).mem_of_tendsto (tendsto_wordBranch_codingMap ω) <|
    (eventually_ge_atTop m).mono fun _ hmk ↦ wordBranch_prefix_mem_of_le ω hmk
/-- For every `k : ℕ`, `(schneiderMap p)^[k] (codingMap p ω) ∈ cylinder1 (ω k)`. -/
theorem iterate_codingMap_mem_cylinder1 (ω : ℕ → SchneiderSymbol p) (k : ℕ) :
    (schneiderMap p)^[k] (codingMap p ω) ∈ cylinder1 (ω k) := by
  have hmem := codingMap_mem_wordCylinder_ofFn ω (k + 1); rw [wordCylinder_eq_iInter] at hmem
  have hk := Set.mem_iInter.mp hmem ⟨k, by rw [List.length_ofFn]; exact Nat.lt_succ_self k⟩
  rwa [Set.mem_preimage, List.get_eq_getElem, List.getElem_ofFn] at hk
/-- Exact infinite cylinder intersection formula
`⋂ k : ℕ, (schneiderMap p)^[k] ⁻¹' cylinder1 (ω k) = {codingMap p ω}`. -/
theorem iInter_preimage_cylinder1_eq_singleton (ω : ℕ → SchneiderSymbol p) :
    (⋂ k : ℕ, (schneiderMap p)^[k] ⁻¹' cylinder1 (ω k)) = {codingMap p ω} := by
  ext y; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨fun hy ↦ eq_of_forall_dist_le fun ε hε ↦ ?_,
    fun h ↦ h ▸ iterate_codingMap_mem_cylinder1 ω⟩
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hε
  have hy_mem : y ∈ wordCylinder (List.ofFn fun i : Fin m ↦ ω i.1) := by
    rw [wordCylinder_eq_iInter]; refine Set.mem_iInter.mpr fun j ↦ ?_
    rw [Set.mem_preimage, List.get_eq_getElem, List.getElem_ofFn]; exact hy j.1
  exact ((dist_le_zpow_of_mem_wordCylinder_ofFn _ hy_mem
    (codingMap_mem_wordCylinder_ofFn ω m)).trans
      (zpow_le_zpow_right₀ (Nat.one_lt_cast.mpr hp.out.one_lt).le (by omega))).trans hm.le
/-- Every coded point `codingMap p ω` has an infinite continued-fraction expansion. -/
theorem codingMap_mem_compl_finiteExpansionSet (ω : ℕ → SchneiderSymbol p) :
    codingMap p ω ∈ (finiteExpansionSet p)ᶜ :=
  mem_compl_finiteExpansionSet_iff.mpr fun k ↦ (iterate_codingMap_mem_cylinder1 ω k).1
@[simp, grind =] theorem iterDigitA_codingMap (ω : ℕ → SchneiderSymbol p) (k : ℕ) :
    iterDigitA p k (codingMap p ω) = (ω k).1.1 := (iterate_codingMap_mem_cylinder1 ω k).2.1
@[simp, grind =] theorem iterDigitB_codingMap (ω : ℕ → SchneiderSymbol p) (k : ℕ) :
    iterDigitB p k (codingMap p ω) = (ω k).2.1 := (iterate_codingMap_mem_cylinder1 ω k).2.2
@[simp] theorem digitA_codingMap (ω : ℕ → SchneiderSymbol p) :
    digitA (codingMap p ω) = (ω 0).1.1 := iterDigitA_codingMap ω 0
@[simp] theorem digitB_codingMap (ω : ℕ → SchneiderSymbol p) :
    digitB (codingMap p ω) = (ω 0).2.1 := iterDigitB_codingMap ω 0
@[simp] theorem schneiderMap_codingMap (ω : ℕ → SchneiderSymbol p) :
    schneiderMap p (codingMap p ω) =
      codingMap p (TauCeti.Probability.shift (SchneiderSymbol p) ω) := by
  have hmem : schneiderMap p (codingMap p ω) ∈ ⋂ k : ℕ, (schneiderMap p)^[k] ⁻¹'
        cylinder1 (TauCeti.Probability.shift (SchneiderSymbol p) ω k) :=
    Set.mem_iInter.mpr fun k ↦ by
      rw [Set.mem_preimage, TauCeti.Probability.shift_apply, ← Function.iterate_succ_apply]
      exact iterate_codingMap_mem_cylinder1 ω (k + 1)
  rwa [iInter_preimage_cylinder1_eq_singleton, Set.mem_singleton_iff] at hmem
variable (p) in
/-- `codingMap p` is continuous on `ℕ → SchneiderSymbol p`. -/
theorem continuous_codingMap : Continuous (codingMap p) := by
  rw [continuous_iff_continuousAt]; intro ω₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hε
  have hU : IsOpen (⋂ i : Fin m, (fun ω : ℕ → SchneiderSymbol p ↦ ω i.1) ⁻¹' {ω₀ i.1}) :=
    isOpen_iInter_of_finite fun i ↦ (isOpen_discrete _).preimage (continuous_apply i.1)
  refine Filter.mem_of_superset (hU.mem_nhds (Set.mem_iInter.mpr fun _ ↦ rfl)) fun ω hω ↦ ?_
  have heq : (List.ofFn fun i : Fin m ↦ ω i.1) = List.ofFn fun i : Fin m ↦ ω₀ i.1 :=
    congrArg List.ofFn (funext fun i ↦ Set.mem_iInter.mp hω i)
  exact ((dist_le_zpow_of_mem_wordCylinder_ofFn _ (heq ▸ codingMap_mem_wordCylinder_ofFn ω m)
    (codingMap_mem_wordCylinder_ofFn ω₀ m)).trans
      (zpow_le_zpow_right₀ (Nat.one_lt_cast.mpr hp.out.one_lt).le (by omega))).trans_lt hm
private noncomputable def symmCoordZero (x : ↥((finiteExpansionSet p)ᶜ)) : SchneiderSymbol p :=
  (⟨digitA x.1, one_le_digitA_of_ne_zero (ne_zero_of_mem_compl_finiteExpansionSet x.2)⟩,
    ⟨digitB x.1, one_le_digitB_of_ne_zero (ne_zero_of_mem_compl_finiteExpansionSet x.2),
      digitB_le_sub_one x.1⟩)
private lemma continuous_symm_coord_zero : Continuous (symmCoordZero (p := p)) := by
  rw [continuous_discrete_rng]; intro s
  have hpre : (symmCoordZero (p := p)) ⁻¹' {s} = Subtype.val ⁻¹' cylinder1 s := by
    ext x; rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_preimage, mem_cylinder1_iff]
    exact ⟨fun h ↦ ⟨congrArg (fun u : SchneiderSymbol p ↦ u.1.1) h,
      congrArg (fun u : SchneiderSymbol p ↦ u.2.1) h⟩,
      fun ⟨ha, hb⟩ ↦ Prod.ext (Subtype.ext ha) (Subtype.ext hb)⟩
  rw [hpre]; exact (isOpen_cylinder1 s).preimage continuous_subtype_val
section
variable (p)
/-- Inverse coding map sending `x ∈ (finiteExpansionSet p)ᶜ` to its digit sequence. -/
noncomputable def codingSymm (x : ↥((finiteExpansionSet p)ᶜ)) (k : ℕ) : SchneiderSymbol p :=
  (⟨iterDigitA p k x.1, iterDigitA_def p k x.1 ▸
      one_le_digitA_of_ne_zero (mem_compl_finiteExpansionSet_iff.mp x.2 k)⟩,
    ⟨iterDigitB p k x.1, iterDigitB_def p k x.1 ▸
        one_le_digitB_of_ne_zero (mem_compl_finiteExpansionSet_iff.mp x.2 k),
      iterDigitB_def p k x.1 ▸ digitB_le_sub_one _⟩)
/-- `codingSymm p` is continuous. -/
theorem continuous_codingSymm : Continuous (codingSymm p) :=
  continuous_pi fun k ↦ (continuous_symm_coord_zero.comp
    ((continuous_schneiderRestrict p).iterate k)).congr fun _ ↦ Prod.ext
      (Subtype.ext (by simp [codingSymm, symmCoordZero, iterDigitA_def]))
      (Subtype.ext (by simp [codingSymm, symmCoordZero, iterDigitB_def]))
/-- Topological conjugacy $\pi : E^{\mathbb{N}} \simeq_t p\mathbb{Z}_p \setminus F$. -/
noncomputable def codingHomeomorph : (ℕ → SchneiderSymbol p) ≃ₜ ↥((finiteExpansionSet p)ᶜ) where
  toFun ω := ⟨codingMap p ω, codingMap_mem_compl_finiteExpansionSet ω⟩
  invFun := codingSymm p
  left_inv ω := funext fun k ↦ Prod.ext (Subtype.ext (iterDigitA_codingMap ω k))
    (Subtype.ext (iterDigitB_codingMap ω k))
  right_inv x := Subtype.ext <| by
    have hmem : x.1 ∈ ⋂ k : ℕ, (schneiderMap p)^[k] ⁻¹' cylinder1 (codingSymm p x k) :=
      Set.mem_iInter.mpr fun k ↦
        ⟨mem_compl_finiteExpansionSet_iff.mp x.2 k, iterDigitA_def p k x.1, iterDigitB_def p k x.1⟩
    rw [iInter_preimage_cylinder1_eq_singleton, Set.mem_singleton_iff] at hmem; exact hmem.symm
  continuous_toFun := continuous_induced_rng.mpr (continuous_codingMap p)
  continuous_invFun := continuous_codingSymm p
end
@[simp, grind =] theorem coe_codingHomeomorph_apply (ω : ℕ → SchneiderSymbol p) :
    (codingHomeomorph p ω : ↥(IsLocalRing.maximalIdeal ℤ_[p])) = codingMap p ω := rfl
@[simp, grind =] theorem codingHomeomorph_symm_apply_fst (x : ↥((finiteExpansionSet p)ᶜ))
    (k : ℕ) : (((codingHomeomorph p).symm x k).1 : ℕ) = iterDigitA p k x.1 := rfl
@[simp, grind =] theorem codingHomeomorph_symm_apply_snd (x : ↥((finiteExpansionSet p)ᶜ))
    (k : ℕ) : (((codingHomeomorph p).symm x k).2 : ℕ) = iterDigitB p k x.1 := rfl
/-- Every point `x ∈ (finiteExpansionSet p)ᶜ` lies in its $m$-th symbolic prefix cylinder. -/
theorem mem_wordCylinder_prefix_symm (x : ↥((finiteExpansionSet p)ᶜ)) (m : ℕ) :
    x.1 ∈ wordCylinder (List.ofFn fun i : Fin m ↦ (codingHomeomorph p).symm x i.1) := by
  have heq := congrArg Subtype.val ((codingHomeomorph p).apply_symm_apply x)
  exact heq ▸ codingMap_mem_wordCylinder_ofFn ((codingHomeomorph p).symm x) m
@[simp] theorem codingHomeomorph_shift (ω : ℕ → SchneiderSymbol p) :
    codingHomeomorph p (TauCeti.Probability.shift (SchneiderSymbol p) ω) =
      schneiderRestrict p (codingHomeomorph p ω) := Subtype.ext (schneiderMap_codingMap ω).symm
variable (p) in theorem semiconj_codingHomeomorph : Function.Semiconj (codingHomeomorph p)
    (TauCeti.Probability.shift (SchneiderSymbol p)) (schneiderRestrict p) := codingHomeomorph_shift
/-- Image of a symbolic prefix cylinder under `codingMap p`. -/
theorem image_codingMap_prefix (w : List (SchneiderSymbol p)) :
    codingMap p '' {ω | ∀ i : Fin w.length, ω i.1 = w.get i} =
      wordCylinder w \ finiteExpansionSet p := by
  ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_sdiff]; constructor
  · rintro ⟨ω, hω, rfl⟩
    have hw : (List.ofFn fun i : Fin w.length ↦ ω i.1) = w := by simp [funext hω]
    exact ⟨hw ▸ codingMap_mem_wordCylinder_ofFn ω w.length,
      codingMap_mem_compl_finiteExpansionSet ω⟩
  · rintro ⟨hxw, hxF⟩
    refine ⟨(codingHomeomorph p).symm ⟨x, hxF⟩, fun i ↦ ?_,
      congrArg Subtype.val ((codingHomeomorph p).apply_symm_apply ⟨x, hxF⟩)⟩
    have hi := Set.mem_iInter.mp (wordCylinder_eq_iInter w ▸ hxw) i
    exact Prod.ext (Subtype.ext (by rw [codingHomeomorph_symm_apply_fst, iterDigitA_def, hi.2.1]))
      (Subtype.ext (by rw [codingHomeomorph_symm_apply_snd, iterDigitB_def, hi.2.2]))
end FullShiftCoding

/-! ### Bounded-Valuation Subsystems $(T_{p,n}, p\mathbb{Z}_{p,n})$ and Conjugacy $\pi_n$ -/

section BoundedSubsystems
/-- Finite alphabet $E_n = \{1, \dots, n\} \times \{1, \dots, p - 1\}$ of the $n$-bounded
valuation subsystem. -/
def BoundedSymbol (p n : ℕ) : Type := {a : ℕ // 1 ≤ a ∧ a ≤ n} × {b : ℕ // 1 ≤ b ∧ b ≤ p - 1}
/-- Decidable equality on `BoundedSymbol p n`. -/
instance instDecidableEqBoundedSymbol (p n : ℕ) : DecidableEq (BoundedSymbol p n) :=
  inferInstanceAs (DecidableEq ({a : ℕ // 1 ≤ a ∧ a ≤ n} × {b : ℕ // 1 ≤ b ∧ b ≤ p - 1}))
/-- Finite type instance on `BoundedSymbol p n`. -/
instance instFintypeBoundedSymbol (p n : ℕ) : Fintype (BoundedSymbol p n) :=
  @instFintypeProd {a : ℕ // 1 ≤ a ∧ a ≤ n} {b : ℕ // 1 ≤ b ∧ b ≤ p - 1}
    (Fintype.ofFinset (p := {a : ℕ | 1 ≤ a ∧ a ≤ n}) (Finset.Icc 1 n) fun _ ↦ Finset.mem_Icc)
    (Fintype.ofFinset (p := {b : ℕ | 1 ≤ b ∧ b ≤ p - 1}) (Finset.Icc 1 (p - 1))
      fun _ ↦ Finset.mem_Icc)
/-- Discrete topology on `BoundedSymbol p n`. -/
instance instTopologicalSpaceBoundedSymbol (p n : ℕ) : TopologicalSpace (BoundedSymbol p n) := ⊥
/-- `BoundedSymbol p n` carries the discrete topology. -/
instance instDiscreteTopologyBoundedSymbol (p n : ℕ) : DiscreteTopology (BoundedSymbol p n) := ⟨rfl⟩
/-- Discrete (`⊤`) measurable space on `BoundedSymbol p n`. -/
instance instMeasurableSpaceBoundedSymbol (p n : ℕ) : MeasurableSpace (BoundedSymbol p n) := ⊤
/-- `BoundedSymbol p n` has the discrete measurable space. -/
instance instDiscreteMeasurableSpaceBoundedSymbol (p n : ℕ) :
    DiscreteMeasurableSpace (BoundedSymbol p n) := ⟨fun _ ↦ trivial⟩
/-- `BoundedSymbol p n` is a Borel space for its discrete topology. -/
instance instBorelSpaceBoundedSymbol (p n : ℕ) : BorelSpace (BoundedSymbol p n) :=
  ⟨(borel_eq_top_of_discrete (α := BoundedSymbol p n)).symm⟩
@[simp] theorem card_boundedSymbol (p n : ℕ) : Fintype.card (BoundedSymbol p n) = n * (p - 1) := by
  rw [← Nat.card_eq_fintype_card]
  change Nat.card ({a : ℕ // 1 ≤ a ∧ a ≤ n} × {b : ℕ // 1 ≤ b ∧ b ≤ p - 1}) = _
  have hc (m : ℕ) : Nat.card {k : ℕ // 1 ≤ k ∧ k ≤ m} = m := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_Icc.symm),
      Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Icc]; omega
  rw [Nat.card_prod, hc, hc]
/-- Canonical inclusion of `BoundedSymbol p n` into `SchneiderSymbol p`. -/
def toSchneiderSymbol {p n : ℕ} (s : BoundedSymbol p n) : SchneiderSymbol p :=
  (⟨s.1.1, s.1.2.1⟩, s.2)
lemma toSchneiderSymbol_def {p n : ℕ} (s : BoundedSymbol p n) :
    toSchneiderSymbol s = (⟨s.1.1, s.1.2.1⟩, s.2) := rfl
@[simp, grind =] theorem toSchneiderSymbol_fst {p n : ℕ} (s : BoundedSymbol p n) :
    ((toSchneiderSymbol s).1 : ℕ) = s.1.1 := rfl
@[simp, grind =] theorem toSchneiderSymbol_snd {p n : ℕ} (s : BoundedSymbol p n) :
    ((toSchneiderSymbol s).2 : ℕ) = s.2.1 := rfl
theorem toSchneiderSymbol_injective {p n : ℕ} :
    Function.Injective (toSchneiderSymbol (p := p) (n := n)) :=
  fun _ _ h ↦ Prod.ext (Subtype.ext (congrArg (fun u : SchneiderSymbol p ↦ u.1.1) h))
    (Subtype.ext (congrArg (fun u : SchneiderSymbol p ↦ u.2.1) h))
/-- For prime `p` and `1 ≤ n`, `BoundedSymbol p n` is nonempty. -/
theorem nonempty_boundedSymbol (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (BoundedSymbol p n) :=
  ⟨(⟨1, le_rfl, hn⟩, ⟨1, le_rfl, Nat.le_sub_one_of_lt hp.out.one_lt⟩)⟩
/-- `BoundedSymbol p (n + 1)` is nonempty for every prime `p` and `n : ℕ`. -/
instance instNonemptyBoundedSymbolSucc (p n : ℕ) [Fact p.Prime] :
    Nonempty (BoundedSymbol p (n + 1)) := nonempty_boundedSymbol p (Nat.le_add_left 1 n)
variable {p : ℕ} [hp : Fact p.Prime]
variable (p) in
/-- Bounded-valuation subset $p\mathbb{Z}_{p,n} \subseteq p\mathbb{Z}_p$. -/
def boundedValSet (n : ℕ) : Set ↥(IsLocalRing.maximalIdeal ℤ_[p]) :=
  {x | ∀ k : ℕ, (schneiderMap p)^[k] x ≠ 0 → iterDigitA p k x ≤ n}
variable (p) in lemma boundedValSet_def (n : ℕ) :
    boundedValSet p n = {x | ∀ k : ℕ, (schneiderMap p)^[k] x ≠ 0 → iterDigitA p k x ≤ n} := rfl
@[simp, grind =] theorem mem_boundedValSet_iff {n : ℕ} {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} :
    x ∈ boundedValSet p n ↔ ∀ k : ℕ, (schneiderMap p)^[k] x ≠ 0 → iterDigitA p k x ≤ n := Iff.rfl
private lemma continuousAt_iterate_schneiderMap : ∀ {k : ℕ} {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])},
      (schneiderMap p)^[k] x ≠ 0 → ContinuousAt ((schneiderMap p)^[k]) x
  | 0, _, _ => continuousAt_id
  | k + 1, x, hne => by
    have hk : (schneiderMap p)^[k] x ≠ 0 := fun h0 ↦
      hne (by rw [Function.iterate_succ_apply', h0, schneiderMap_zero])
    rw [Function.iterate_succ']
    exact (continuousAt_schneiderMap hk).comp (continuousAt_iterate_schneiderMap hk)
section
variable (p)
/-- `boundedValSet p n` is closed in `↥(IsLocalRing.maximalIdeal ℤ_[p])`. -/
theorem isClosed_boundedValSet (n : ℕ) : IsClosed (boundedValSet p n) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro x hx
  simp only [Set.mem_compl_iff, mem_boundedValSet_iff, not_forall, not_le] at hx
  obtain ⟨k, hne, hgt⟩ := hx; have hy_mem : (schneiderMap p)^[k] x ∈
      ({0} : Set ↥(IsLocalRing.maximalIdeal ℤ_[p]))ᶜ := hne
  rw [← iUnion_cylinder1] at hy_mem; obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hy_mem
  obtain ⟨r, hr0, hr_sub⟩ := Metric.mem_nhds_iff.mp <|
    (continuousAt_iterate_schneiderMap hne).preimage_mem_nhds ((isOpen_cylinder1 s).mem_nhds hs)
  refine ⟨r, hr0, fun z hz hzb ↦ ?_⟩
  have hzs := hr_sub hz; have hz_le : s.1.1 ≤ n := by
    rw [← hzs.2.1, ← iterDigitA_def]; exact hzb k hzs.1
  have hx_eq : iterDigitA p k x = s.1.1 := by rw [iterDigitA_def, hs.2.1]
  omega
/-- `boundedValSet p n` is compact. -/
theorem isCompact_boundedValSet (n : ℕ) : IsCompact (boundedValSet p n) :=
  (isClosed_boundedValSet p n).isCompact
/-- `boundedValSet p n` is forward-invariant under `schneiderMap p`. -/
theorem mapsTo_schneiderMap_boundedValSet (n : ℕ) :
    MapsTo (schneiderMap p) (boundedValSet p n) (boundedValSet p n) :=
  fun x hx k hne ↦ by
    rw [← iterDigitA_succ]; exact hx (k + 1) (by simpa [Function.iterate_succ_apply] using hne)
/-- Removing `finiteExpansionSet p` preserves `dimH (boundedValSet p n)`. -/
theorem dimH_boundedValSet_eq_sdiff (n : ℕ) :
    dimH (boundedValSet p n) = dimH (boundedValSet p n \ finiteExpansionSet p) := by
  have hu := (Set.sdiff_union_inter (boundedValSet p n) (finiteExpansionSet p)).symm
  have h0 : dimH (boundedValSet p n ∩ finiteExpansionSet p) = 0 :=
    ((countable_finiteExpansionSet p).mono Set.inter_subset_right).dimH_zero
  conv_lhs => rw [hu]
  rw [dimH_union, h0]; simp
end
theorem boundedValSet_mono {n m : ℕ} (hnm : n ≤ m) :
    boundedValSet p n ⊆ boundedValSet p m := fun _ hx k hne ↦ (hx k hne).trans hnm
variable (p) in theorem boundedValSet_subset_succ (n : ℕ) :
    boundedValSet p n ⊆ boundedValSet p (n + 1) := boundedValSet_mono (Nat.le_succ n)
private lemma boundedValSet_sdiff_eq_iInter (n : ℕ) : boundedValSet p n \ finiteExpansionSet p =
      ⋂ m : ℕ, ⋃ w : Fin m → BoundedSymbol p n,
        wordCylinder (List.ofFn fun i : Fin m ↦ toSchneiderSymbol (w i)) := by
  ext x; simp only [Set.mem_sdiff, mem_boundedValSet_iff, ← Set.mem_compl_iff,
    mem_compl_finiteExpansionSet_iff, Set.mem_iInter, Set.mem_iUnion]; constructor
  · rintro ⟨hbdd, hinf⟩ m
    refine ⟨fun i ↦ (⟨iterDigitA p i.1 x,
      iterDigitA_def p i.1 x ▸ one_le_digitA_of_ne_zero (hinf i.1), hbdd i.1 (hinf i.1)⟩,
      ⟨iterDigitB p i.1 x, iterDigitB_def p i.1 x ▸ one_le_digitB_of_ne_zero (hinf i.1),
        iterDigitB_def p i.1 x ▸ digitB_le_sub_one _⟩), ?_⟩
    rw [wordCylinder_eq_iInter]; refine Set.mem_iInter.mpr fun j ↦ ?_
    rw [Set.mem_preimage, List.get_eq_getElem, List.getElem_ofFn]
    exact ⟨hinf j.1, (iterDigitA_def p j.1 x).symm, (iterDigitB_def p j.1 x).symm⟩
  · intro h
    have hk (k : ℕ) : ∃ w : Fin (k + 1) → BoundedSymbol p n,
        (schneiderMap p)^[k] x ∈ cylinder1 (toSchneiderSymbol (w ⟨k, Nat.lt_succ_self k⟩)) := by
      obtain ⟨w, hw⟩ := h (k + 1); rw [wordCylinder_eq_iInter] at hw
      have hi := Set.mem_iInter.mp hw ⟨k, by rw [List.length_ofFn]; exact Nat.lt_succ_self k⟩
      rw [Set.mem_preimage, List.get_eq_getElem, List.getElem_ofFn] at hi; exact ⟨w, hi⟩
    exact ⟨fun k _ ↦ by obtain ⟨w, hi⟩ := hk k; rw [iterDigitA_def, hi.2.1]; exact (w _).1.2.2,
      fun k ↦ (hk k).choose_spec.1⟩
section
variable (p)
/-- `boundedValSet p n \ finiteExpansionSet p` is closed in `↥(IsLocalRing.maximalIdeal ℤ_[p])`. -/
theorem isClosed_boundedValSet_sdiff (n : ℕ) :
    IsClosed (boundedValSet p n \ finiteExpansionSet p) := by
  rw [boundedValSet_sdiff_eq_iInter]
  exact isClosed_iInter fun _ ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_wordCylinder _
/-- `boundedValSet p n \ finiteExpansionSet p` is compact. -/
theorem isCompact_boundedValSet_sdiff (n : ℕ) :
    IsCompact (boundedValSet p n \ finiteExpansionSet p) :=
  (isClosed_boundedValSet_sdiff p n).isCompact
/-- Compact space instance on `↥(boundedValSet p n \ finiteExpansionSet p)`. -/
instance instCompactSpaceBoundedValSetSdiff (n : ℕ) :
    CompactSpace ↥(boundedValSet p n \ finiteExpansionSet p) :=
  isCompact_iff_compactSpace.mp (isCompact_boundedValSet_sdiff p n)
/-- Restriction $T_{p,n}$ of `schneiderMap p` to `↥(boundedValSet p n \ finiteExpansionSet p)`. -/
noncomputable def schneiderBoundedRestrict (n : ℕ)
    (x : ↥(boundedValSet p n \ finiteExpansionSet p)) :
    ↥(boundedValSet p n \ finiteExpansionSet p) :=
  ⟨schneiderMap p x.1, mapsTo_schneiderMap_boundedValSet p n x.2.1,
    schneiderMap_mem_compl_finiteExpansionSet x.2.2⟩
lemma schneiderBoundedRestrict_def (n : ℕ)
    (x : ↥(boundedValSet p n \ finiteExpansionSet p)) : schneiderBoundedRestrict p n x =
      ⟨schneiderMap p x.1, mapsTo_schneiderMap_boundedValSet p n x.2.1,
        schneiderMap_mem_compl_finiteExpansionSet x.2.2⟩ := rfl
/-- `schneiderBoundedRestrict p n` is continuous. -/
theorem continuous_schneiderBoundedRestrict (n : ℕ) : Continuous (schneiderBoundedRestrict p n) :=
  continuous_induced_rng.mpr <|
    continuousOn_schneiderMap_compl_singleton_zero.comp_continuous continuous_subtype_val fun x ↦
      ne_zero_of_mem_compl_finiteExpansionSet x.2.2
/-- Inclusion of `↥(boundedValSet p n \ finiteExpansionSet p)` into `↥((finiteExpansionSet p)ᶜ)`. -/
def boundedIncl (n : ℕ) (x : ↥(boundedValSet p n \ finiteExpansionSet p)) :
    ↥((finiteExpansionSet p)ᶜ) := ⟨x.1, x.2.2⟩
end
@[simp, grind =] theorem coe_schneiderBoundedRestrict {n : ℕ}
    (x : ↥(boundedValSet p n \ finiteExpansionSet p)) :
    (schneiderBoundedRestrict p n x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) = schneiderMap p x.1 := rfl
@[simp] theorem coe_iterate_schneiderBoundedRestrict {n : ℕ} (k : ℕ)
    (x : ↥(boundedValSet p n \ finiteExpansionSet p)) :
    (((schneiderBoundedRestrict p n)^[k] x : ↥(boundedValSet p n \ finiteExpansionSet p)) :
      ↥(IsLocalRing.maximalIdeal ℤ_[p])) = (schneiderMap p)^[k] x.1 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, coe_schneiderBoundedRestrict, Function.iterate_succ_apply]
@[simp, grind =] theorem coe_boundedIncl {n : ℕ} (x : ↥(boundedValSet p n \ finiteExpansionSet p)) :
    (boundedIncl p n x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) = x.1 := rfl
theorem continuous_boundedIncl (n : ℕ) : Continuous (boundedIncl p n) :=
  continuous_induced_rng.mpr continuous_subtype_val
section
variable (p)
/-- Inverse coding map on `↥(boundedValSet p n \ finiteExpansionSet p)`. -/
noncomputable def boundedCodingSymm (n : ℕ)
    (x : ↥(boundedValSet p n \ finiteExpansionSet p)) (k : ℕ) : BoundedSymbol p n :=
  (⟨iterDigitA p k x.1, iterDigitA_def p k x.1 ▸
        one_le_digitA_of_ne_zero (mem_compl_finiteExpansionSet_iff.mp x.2.2 k),
      x.2.1 k (mem_compl_finiteExpansionSet_iff.mp x.2.2 k)⟩,
    ⟨iterDigitB p k x.1, iterDigitB_def p k x.1 ▸
        one_le_digitB_of_ne_zero (mem_compl_finiteExpansionSet_iff.mp x.2.2 k),
      iterDigitB_def p k x.1 ▸ digitB_le_sub_one _⟩)
/-- `boundedCodingSymm p n` is continuous. -/
theorem continuous_boundedCodingSymm (n : ℕ) : Continuous (boundedCodingSymm p n) :=
  continuous_pi fun k ↦ continuous_discrete_rng.mpr fun b ↦ by
    have hcoord : Continuous fun x : ↥(boundedValSet p n \ finiteExpansionSet p) ↦
        (codingHomeomorph p).symm (boundedIncl p n x) k :=
      (continuous_apply k).comp
        ((codingHomeomorph p).symm.continuous.comp (continuous_boundedIncl n))
    convert (isOpen_discrete {toSchneiderSymbol b}).preimage hcoord using 1
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h ▸ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl), fun h ↦
      Prod.ext (Subtype.ext (congrArg (fun u : SchneiderSymbol p ↦ u.1.1) h))
        (Subtype.ext (congrArg (fun u : SchneiderSymbol p ↦ u.2.1) h))⟩
/-- Topological conjugacy $\pi_n : E_n^{\mathbb{N}} \simeq_t p\mathbb{Z}_{p,n} \setminus F$. -/
noncomputable def boundedCodingHomeomorph (n : ℕ) :
    (ℕ → BoundedSymbol p n) ≃ₜ ↥(boundedValSet p n \ finiteExpansionSet p) where
  toFun ω := ⟨codingMap p (fun k ↦ toSchneiderSymbol (ω k)),
    ⟨fun k _ ↦ by simp [(ω k).1.2.2], codingMap_mem_compl_finiteExpansionSet _⟩⟩
  invFun := boundedCodingSymm p n
  left_inv ω := funext fun k ↦ Prod.ext (Subtype.ext (by simp [boundedCodingSymm]))
    (Subtype.ext (by simp [boundedCodingSymm]))
  right_inv x := Subtype.ext <| by
    have hsymm : (fun k ↦ toSchneiderSymbol (boundedCodingSymm p n x k)) =
        (codingHomeomorph p).symm (boundedIncl p n x) :=
      funext fun k ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
    change codingMap p (fun k ↦ toSchneiderSymbol (boundedCodingSymm p n x k)) = x.1; rw [hsymm]
    exact congrArg Subtype.val ((codingHomeomorph p).apply_symm_apply (boundedIncl p n x))
  continuous_toFun := continuous_induced_rng.mpr <| (continuous_codingMap p).comp <|
    continuous_pi fun k ↦
      (continuous_of_discreteTopology (f := toSchneiderSymbol (p := p) (n := n))).comp
        (continuous_apply k)
  continuous_invFun := continuous_boundedCodingSymm p n
end
@[simp, grind =] theorem coe_boundedCodingHomeomorph_apply {n : ℕ} (ω : ℕ → BoundedSymbol p n) :
    (boundedCodingHomeomorph p n ω : ↥(IsLocalRing.maximalIdeal ℤ_[p])) =
      codingMap p (fun k ↦ toSchneiderSymbol (ω k)) := rfl
@[simp, grind =] theorem boundedCodingHomeomorph_symm_apply_fst {n : ℕ}
    (x : ↥(boundedValSet p n \ finiteExpansionSet p)) (k : ℕ) :
    (((boundedCodingHomeomorph p n).symm x k).1 : ℕ) = iterDigitA p k x.1 := rfl
@[simp, grind =] theorem boundedCodingHomeomorph_symm_apply_snd {n : ℕ}
    (x : ↥(boundedValSet p n \ finiteExpansionSet p)) (k : ℕ) :
    (((boundedCodingHomeomorph p n).symm x k).2 : ℕ) = iterDigitB p k x.1 := rfl
/-- Shift conjugacy for `boundedCodingHomeomorph p n` and `schneiderBoundedRestrict p n`. -/
@[simp] theorem boundedCodingHomeomorph_shift {n : ℕ} (ω : ℕ → BoundedSymbol p n) :
    boundedCodingHomeomorph p n (TauCeti.Probability.shift (BoundedSymbol p n) ω) =
      schneiderBoundedRestrict p n (boundedCodingHomeomorph p n ω) := by
  apply Subtype.ext; rw [coe_boundedCodingHomeomorph_apply, coe_schneiderBoundedRestrict,
    coe_boundedCodingHomeomorph_apply, schneiderMap_codingMap]
  rfl
variable (p) in theorem semiconj_boundedCodingHomeomorph (n : ℕ) :
    Function.Semiconj (boundedCodingHomeomorph p n)
      (TauCeti.Probability.shift (BoundedSymbol p n)) (schneiderBoundedRestrict p n) :=
  boundedCodingHomeomorph_shift
/-- `BoundedSymbol 2 1` is a `Subsingleton` (`1 * (2 - 1) = 1`). -/
instance instSubsingletonBoundedSymbolTwoOne : Subsingleton (BoundedSymbol 2 1) :=
  Fintype.card_le_one_iff_subsingleton.mp (by simp)
/-- Proof that `(-2 : ℤ_[2])` lies in `IsLocalRing.maximalIdeal ℤ_[2]`. -/
theorem neg_two_mem_maximalIdeal : (-2 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
  rw [mem_maximalIdeal_iff_norm_lt_one, norm_neg]; exact PadicInt.norm_p_lt_one (p := 2)
private def symTwoOne : SchneiderSymbol 2 := (⟨1, le_rfl⟩, ⟨1, le_rfl, le_rfl⟩)
private lemma invBranch_symTwoOne_neg_two : invBranch symTwoOne
      (⟨(-2 : ℤ_[2]), neg_two_mem_maximalIdeal⟩ : ↥(IsLocalRing.maximalIdeal ℤ_[2])) =
      ⟨(-2 : ℤ_[2]), neg_two_mem_maximalIdeal⟩ := by
  apply Subtype.ext; apply PadicInt.ext; rw [coe_padic_invBranch symTwoOne]
  change (2 : ℚ_[2]) ^ (1 : ℕ) / ((1 : ℚ_[2]) + (-2 : ℚ_[2])) = (-2 : ℚ_[2]); norm_num
@[simp] theorem schneiderMap_neg_two : schneiderMap 2 (⟨(-2 : ℤ_[2]), neg_two_mem_maximalIdeal⟩ :
      ↥(IsLocalRing.maximalIdeal ℤ_[2])) = ⟨(-2 : ℤ_[2]), neg_two_mem_maximalIdeal⟩ := by
  conv_lhs => rw [← invBranch_symTwoOne_neg_two]
  exact schneiderMap_invBranch symTwoOne _
/-- For $p = 2, n = 1$, `boundedValSet 2 1 \ finiteExpansionSet 2` collapses to `{-2}`. -/
theorem boundedValSet_two_one_sdiff_eq : boundedValSet 2 1 \ finiteExpansionSet 2 =
      {⟨(-2 : ℤ_[2]), neg_two_mem_maximalIdeal⟩} := by
  let x₀ : ↥(IsLocalRing.maximalIdeal ℤ_[2]) := ⟨(-2 : ℤ_[2]), neg_two_mem_maximalIdeal⟩
  have hiter : ∀ k : ℕ, (schneiderMap 2)^[k] x₀ = x₀ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ _ ih => rw [Function.iterate_succ_apply', ih]; exact schneiderMap_neg_two
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have : (-2 : ℤ_[2]) = 0 := congrArg Subtype.val h0; norm_num at this
  have ha0 : digitA x₀ = 1 := by
    dsimp only [x₀]; rw [← invBranch_symTwoOne_neg_two, digitA_invBranch symTwoOne]; rfl
  have hx₀_mem : x₀ ∈ boundedValSet 2 1 \ finiteExpansionSet 2 :=
    ⟨fun k _ ↦ by rw [iterDigitA_def, hiter k, ha0],
      mem_compl_finiteExpansionSet_iff.mpr fun k ↦ by rw [hiter k]; exact hx₀_ne⟩
  have hsub := (boundedCodingHomeomorph 2 1).symm.injective.subsingleton
  exact Set.ext fun y ↦ ⟨fun hy ↦ congrArg Subtype.val (hsub.elim ⟨y, hy⟩ ⟨x₀, hx₀_mem⟩),
    fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hx₀_mem⟩
@[simp] theorem dimH_boundedValSet_two_one_sdiff :
    dimH (boundedValSet 2 1 \ finiteExpansionSet 2) = 0 := by
  rw [boundedValSet_two_one_sdiff_eq, dimH_singleton]
end BoundedSubsystems

/-! ### Geometric Potential, Lyapunov Spectra, Cylinder Dimension Bound, and Hölder Spaces -/

section LyapunovAndHolder
variable {p : ℕ} [hp : Fact p.Prime]
section
variable (p)
/-- Geometric potential $\psi(x) = p^{a_1(x)}$ on `↥(IsLocalRing.maximalIdeal ℤ_[p])`. -/
noncomputable def geomPotential (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : ℝ := (p : ℝ) ^ digitA x
lemma geomPotential_def (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    geomPotential p x = (p : ℝ) ^ digitA x := rfl
/-- `geomPotential p x` is strictly positive everywhere. -/
theorem geomPotential_pos (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : 0 < geomPotential p x :=
  pow_pos (Nat.cast_pos.mpr hp.out.pos) _
@[simp, grind =] theorem log_geomPotential (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    Real.log (geomPotential p x) = (digitA x : ℝ) * Real.log p := by
  rw [geomPotential_def, Real.log_pow]
/-- Predicate asserting that Birkhoff averages of $\log \psi$ converge to `α`. -/
def HasLyapunovExp (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) (α : ℝ) : Prop :=
  Tendsto (fun m : ℕ ↦ birkhoffAverage ℝ (schneiderMap p)
    (fun y ↦ Real.log (geomPotential p y)) m x) atTop (𝓝 α)
lemma hasLyapunovExp_def (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) (α : ℝ) :
    HasLyapunovExp p x α = Tendsto (fun m : ℕ ↦ birkhoffAverage ℝ (schneiderMap p)
        (fun y ↦ Real.log (geomPotential p y)) m x) atTop (𝓝 α) := rfl
/-- Totalized Lyapunov exponent $\lambda_p(x)$ via `limUnder atTop` of Birkhoff averages. -/
noncomputable def lyapunovExp (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : ℝ :=
  limUnder atTop fun m : ℕ ↦ birkhoffAverage ℝ (schneiderMap p)
    (fun y ↦ Real.log (geomPotential p y)) m x
lemma lyapunovExp_def (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    lyapunovExp p x = limUnder atTop fun m : ℕ ↦ birkhoffAverage ℝ (schneiderMap p)
      (fun y ↦ Real.log (geomPotential p y)) m x := rfl
end
/-- For `x ≠ 0`, `geomPotential p x` equals the reciprocal of the Haar measure of its length-$1$
cylinder. -/
theorem geomPotential_eq_inv_padicHaar_real_cylinder1
    {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} (hx : x ≠ 0) : geomPotential p x =
      ((padicHaar p).real (cylinder1 (⟨digitA x, one_le_digitA_of_ne_zero hx⟩,
          ⟨digitB x, one_le_digitB_of_ne_zero hx, digitB_le_sub_one x⟩)))⁻¹ := by
  let s : SchneiderSymbol p := (⟨digitA x, one_le_digitA_of_ne_zero hx⟩,
    ⟨digitB x, one_le_digitB_of_ne_zero hx, digitB_le_sub_one x⟩)
  rw [← wordCylinder_singleton s, padicHaar_real_wordCylinder, wordSumA_cons, wordSumA_nil,
    add_zero, zpow_neg, zpow_natCast, inv_inv, geomPotential_def]
@[simp, grind =] theorem hasLyapunovExp_iff_mem_birkhoffLevelSet
    {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} {α : ℝ} : HasLyapunovExp p x α ↔
      x ∈ birkhoffLevelSet (schneiderMap p) (fun y ↦ Real.log (geomPotential p y)) α := Iff.rfl
/-- When `HasLyapunovExp p x α` holds, `lyapunovExp p x = α`. -/
theorem HasLyapunovExp.lyapunovExp_eq {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} {α : ℝ}
    (h : HasLyapunovExp p x α) : lyapunovExp p x = α := h.limUnder_eq
private lemma birkhoffAverage_log_geomPotential_eq (m : ℕ) (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    birkhoffAverage ℝ (schneiderMap p) (fun y ↦ Real.log (geomPotential p y)) m x =
      Real.log p * ((∑ k ∈ Finset.range m, (iterDigitA p k x : ℝ)) / (m : ℝ)) := by
  simp only [birkhoffAverage, birkhoffSum, log_geomPotential, ← iterDigitA_def, smul_eq_mul,
    ← Finset.sum_mul]; ring
/-- Equivalence of `HasLyapunovExp p x α` with asymptotic digit-mean convergence. -/
theorem hasLyapunovExp_iff_tendsto_sum_iterDigitA {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} {α : ℝ} :
    HasLyapunovExp p x α ↔ Tendsto (fun m : ℕ ↦ Real.log p *
        ((∑ k ∈ Finset.range m, (iterDigitA p k x : ℝ)) / (m : ℝ))) atTop (𝓝 α) := by
  simp only [hasLyapunovExp_def, birkhoffAverage_log_geomPotential_eq]
/-- Every `x ∈ (finiteExpansionSet p)ᶜ` with Lyapunov exponent `α` satisfies `Real.log p ≤ α`. -/
theorem HasLyapunovExp.log_le {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} {α : ℝ}
    (hx : x ∈ (finiteExpansionSet p)ᶜ) (hα : HasLyapunovExp p x α) : Real.log p ≤ α := by
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (Nat.one_le_cast.mpr hp.out.one_lt.le)
  refine ge_of_tendsto (hasLyapunovExp_iff_tendsto_sum_iterDigitA.mp hα)
    ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
  have hsum : (m : ℝ) ≤ ∑ k ∈ Finset.range m, (iterDigitA p k x : ℝ) := by
    have h1 := Finset.sum_le_sum (s := Finset.range m) fun k _ ↦
      (Nat.one_le_cast.mpr (iterDigitA_def p k x ▸
        one_le_digitA_of_ne_zero (mem_compl_finiteExpansionSet_iff.mp hx k)) :
          (1 : ℝ) ≤ (iterDigitA p k x : ℝ))
    simpa using h1
  simpa using mul_le_mul_of_nonneg_left
    ((one_le_div (Nat.cast_pos.mpr hm : (0 : ℝ) < m)).mpr hsum) hlog
/-- Every `x ∈ boundedValSet p n \ finiteExpansionSet p` with Lyapunov exponent `α` satisfies
`α ≤ n * Real.log p`. -/
theorem HasLyapunovExp.le_mul_log {n : ℕ} {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} {α : ℝ}
    (hx : x ∈ boundedValSet p n \ finiteExpansionSet p) (hα : HasLyapunovExp p x α) :
    α ≤ (n : ℝ) * Real.log p := by
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (Nat.one_le_cast.mpr hp.out.one_lt.le)
  refine le_of_tendsto (hasLyapunovExp_iff_tendsto_sum_iterDigitA.mp hα)
    ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
  have hsum : ∑ k ∈ Finset.range m, (iterDigitA p k x : ℝ) ≤ (m : ℝ) * (n : ℝ) := by
    have h1 := Finset.sum_le_sum (s := Finset.range m) fun k _ ↦
      (Nat.cast_le.mpr (hx.1 k (mem_compl_finiteExpansionSet_iff.mp hx.2 k)) :
        (iterDigitA p k x : ℝ) ≤ (n : ℝ))
    simpa using h1
  rw [mul_comm (n : ℝ)]
  exact mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (Nat.cast_pos.mpr hm : (0 : ℝ) < m)).mpr (by linarith)) hlog
section
variable (p)
/-- Lyapunov level set $J_p(\alpha)$ on `↥(IsLocalRing.maximalIdeal ℤ_[p])`. -/
def lyapunovLevelSet (α : ℝ) : Set ↥(IsLocalRing.maximalIdeal ℤ_[p]) :=
  {x ∈ (finiteExpansionSet p)ᶜ | HasLyapunovExp p x α}
lemma lyapunovLevelSet_def (α : ℝ) :
    lyapunovLevelSet p α = {x ∈ (finiteExpansionSet p)ᶜ | HasLyapunovExp p x α} := rfl
theorem mapsTo_schneiderMap_lyapunovLevelSet (α : ℝ) :
    MapsTo (schneiderMap p) (lyapunovLevelSet p α) (lyapunovLevelSet p α) :=
  fun _ ⟨hxF, hxα⟩ ↦ ⟨schneiderMap_mem_compl_finiteExpansionSet hxF,
    hasLyapunovExp_iff_mem_birkhoffLevelSet.mpr <|
      mem_birkhoffLevelSet_apply_iff.mpr (hasLyapunovExp_iff_mem_birkhoffLevelSet.mp hxα)⟩
/-- Lyapunov spectrum $L_p(\alpha) = \mathrm{dim}_{\mathrm{H}}(J_p(\alpha))$ valued in `ℝ`. -/
noncomputable def lyapunovSpectrum (α : ℝ) : ℝ := (dimH (lyapunovLevelSet p α)).toReal
lemma lyapunovSpectrum_def (α : ℝ) :
    lyapunovSpectrum p α = (dimH (lyapunovLevelSet p α)).toReal := rfl
@[simp] theorem ofReal_lyapunovSpectrum (α : ℝ) :
    ENNReal.ofReal (lyapunovSpectrum p α) = dimH (lyapunovLevelSet p α) :=
  ENNReal.ofReal_toReal (dimH_lt_top _).ne
theorem lyapunovSpectrum_nonneg (α : ℝ) : 0 ≤ lyapunovSpectrum p α := ENNReal.toReal_nonneg
theorem lyapunovSpectrum_le_one (α : ℝ) : lyapunovSpectrum p α ≤ 1 := by
  rw [lyapunovSpectrum_def]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (dimH_le_one (lyapunovLevelSet p α))
/-- Range bounds `0 ≤ lyapunovSpectrum p α ∧ lyapunovSpectrum p α ≤ 1`. -/
theorem lyapunovSpectrum_bounds (α : ℝ) : 0 ≤ lyapunovSpectrum p α ∧ lyapunovSpectrum p α ≤ 1 :=
  ⟨lyapunovSpectrum_nonneg p α, lyapunovSpectrum_le_one p α⟩
/-- Bounded-valuation Lyapunov level set $J_{p,n}(\alpha)$. -/
def boundedLyapunovLevelSet (n : ℕ) (α : ℝ) : Set ↥(IsLocalRing.maximalIdeal ℤ_[p]) :=
  {x ∈ boundedValSet p n \ finiteExpansionSet p | HasLyapunovExp p x α}
lemma boundedLyapunovLevelSet_def (n : ℕ) (α : ℝ) : boundedLyapunovLevelSet p n α =
      {x ∈ boundedValSet p n \ finiteExpansionSet p | HasLyapunovExp p x α} := rfl
/-- Bounded-valuation Lyapunov spectrum $L_{p,n}(\alpha)$ valued in `ℝ`. -/
noncomputable def boundedLyapunovSpectrum (n : ℕ) (α : ℝ) : ℝ :=
  (dimH (boundedLyapunovLevelSet p n α)).toReal
lemma boundedLyapunovSpectrum_def (n : ℕ) (α : ℝ) :
    boundedLyapunovSpectrum p n α = (dimH (boundedLyapunovLevelSet p n α)).toReal := rfl
@[simp] theorem ofReal_boundedLyapunovSpectrum (n : ℕ) (α : ℝ) :
    ENNReal.ofReal (boundedLyapunovSpectrum p n α) = dimH (boundedLyapunovLevelSet p n α) :=
  ENNReal.ofReal_toReal (dimH_lt_top _).ne
theorem boundedLyapunovSpectrum_nonneg (n : ℕ) (α : ℝ) : 0 ≤ boundedLyapunovSpectrum p n α :=
  ENNReal.toReal_nonneg
theorem boundedLyapunovSpectrum_le_one (n : ℕ) (α : ℝ) : boundedLyapunovSpectrum p n α ≤ 1 := by
  rw [boundedLyapunovSpectrum_def]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (dimH_le_one (boundedLyapunovLevelSet p n α))
/-- Comparison bound `boundedLyapunovSpectrum p n α ≤ lyapunovSpectrum p α`. -/
theorem boundedLyapunovSpectrum_le_lyapunovSpectrum (n : ℕ) (α : ℝ) :
    boundedLyapunovSpectrum p n α ≤ lyapunovSpectrum p α :=
  ENNReal.toReal_mono (dimH_lt_top _).ne <| dimH_mono fun _ hx ↦ ⟨hx.1.2, hx.2⟩
end
@[simp, grind =] theorem mem_lyapunovLevelSet_iff {α : ℝ} {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} :
    x ∈ lyapunovLevelSet p α ↔ x ∈ (finiteExpansionSet p)ᶜ ∧ HasLyapunovExp p x α := Iff.rfl
@[simp, grind =] theorem mem_boundedLyapunovLevelSet_iff {n : ℕ} {α : ℝ}
    {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} : x ∈ boundedLyapunovLevelSet p n α ↔
      x ∈ boundedValSet p n \ finiteExpansionSet p ∧ HasLyapunovExp p x α := Iff.rfl
variable (p) in theorem boundedLyapunovLevelSet_eq_inter (n : ℕ) (α : ℝ) :
    boundedLyapunovLevelSet p n α = boundedValSet p n ∩ lyapunovLevelSet p α := by
  ext x; simp only [mem_boundedLyapunovLevelSet_iff, Set.mem_sdiff, ← Set.mem_compl_iff,
    Set.mem_inter_iff, mem_lyapunovLevelSet_iff, and_assoc]
theorem boundedLyapunovSpectrum_mono {n m : ℕ} (hnm : n ≤ m) (α : ℝ) :
    boundedLyapunovSpectrum p n α ≤ boundedLyapunovSpectrum p m α :=
  ENNReal.toReal_mono (dimH_lt_top _).ne <| dimH_mono fun _ hx ↦
    ⟨⟨boundedValSet_mono hnm hx.1.1, hx.1.2⟩, hx.2⟩
variable (p) in
theorem boundedLyapunovSpectrum_le_succ (n : ℕ) (α : ℝ) :
    boundedLyapunovSpectrum p n α ≤ boundedLyapunovSpectrum p (n + 1) α :=
  boundedLyapunovSpectrum_mono (Nat.le_succ n) α
/-- **Ultrametric prefix-cylinder Hausdorff dimension bound**: if `S ⊆ (finiteExpansionSet p)ᶜ`,
`μ` is a finite Borel measure, `0 ≤ s`, and each `x ∈ S` has arbitrarily long prefix cylinders
`C_m(x)` with `(diam C_m(x)) ^ s ≤ μ.real (C_m(x))`, then `dimH S ≤ ENNReal.ofReal s`. -/
theorem dimH_le_of_prefix_wordCylinder_measure
    {S : Set ↥(IsLocalRing.maximalIdeal ℤ_[p])} (hS : S ⊆ (finiteExpansionSet p)ᶜ)
    (μ : Measure ↥(IsLocalRing.maximalIdeal ℤ_[p])) [IsFiniteMeasure μ] {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ x (hxS : x ∈ S) (M : ℕ), ∃ m ≥ M, Metric.diam (wordCylinder
          (List.ofFn fun i : Fin m ↦ ((codingHomeomorph p).symm ⟨x, hS hxS⟩) i.1)) ^ s ≤
        μ.real (wordCylinder
          (List.ofFn fun i : Fin m ↦ ((codingHomeomorph p).symm ⟨x, hS hxS⟩) i.1))) :
    dimH S ≤ ENNReal.ofReal s := by
  classical
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  let good (M : ℕ) : Set (List (SchneiderSymbol p)) :=
    {w | M ≤ w.length ∧ Metric.diam (wordCylinder w) ^ s ≤ μ.real (wordCylinder w)}
  let minGood (M : ℕ) : Set (List (SchneiderSymbol p)) :=
    {w ∈ good M | ∀ k < w.length, w.take k ∉ good M}
  have heq_of_le {M : ℕ} {u v : ↥(minGood M)} {y} (hlen : u.1.length ≤ v.1.length)
      (hyu : y ∈ wordCylinder u.1) (hyv : y ∈ wordCylinder v.1) : u = v := by
    have heq : u.1 = v.1.take u.1.length := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_wordCylinder_of_length_eq (by simp [hlen]) hne) hyu
        (wordCylinder_subset_take v.1 _ hyv)
    exact (lt_or_eq_of_le hlen).elim (fun hlt ↦ (v.2.2 _ hlt (heq ▸ u.2.1)).elim)
      fun heql ↦ Subtype.ext (by simpa [heql] using heq)
  have hdisj (M : ℕ) : (Set.univ : Set ↥(minGood M)).PairwiseDisjoint
      (fun w : ↥(minGood M) ↦ wordCylinder w.1) := fun u _ v _ huv ↦
    Set.disjoint_left.mpr fun _ hyu hyv ↦ huv <| (le_total u.1.length v.1.length).elim
      (fun hl ↦ heq_of_le hl hyu hyv) fun hl ↦ (heq_of_le hl hyv hyu).symm
  have hcov (M : ℕ) : S ⊆ ⋃ w : ↥(minGood M), wordCylinder w.1 := fun x hxS ↦ by
    let ω := (codingHomeomorph p).symm ⟨x, hS hxS⟩
    have hex : ∃ m : ℕ, (List.ofFn fun i : Fin m ↦ ω i.1) ∈ good M :=
      let ⟨m, hmM, hd⟩ := h x hxS M; ⟨m, by simpa using hmM, hd⟩
    let m₀ := Nat.find hex; let w₀ := List.ofFn fun i : Fin m₀ ↦ ω i.1
    refine Set.mem_iUnion.mpr ⟨⟨w₀, Nat.find_spec hex, fun k hk ↦ ?_⟩,
      mem_wordCylinder_prefix_symm ⟨x, hS hxS⟩ m₀⟩
    have hkm : k < m₀ := List.length_ofFn (f := fun i : Fin m₀ ↦ ω i.1) ▸ hk
    have htake : w₀.take k = List.ofFn fun i : Fin k ↦ ω i.1 :=
      List.ext_getElem (by simp [w₀, hkm.le]) fun _ _ _ ↦ by simp [w₀]
    exact htake ▸ Nat.find_min hex hkm
  have hr : Tendsto (fun M : ℕ ↦ ENNReal.ofReal ((p : ℝ) ^ (-(M + 1 : ℤ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ ↦ (p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ M) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp0.le)
        (inv_lt_one_of_one_lt₀ hp1)).const_mul (p : ℝ)⁻¹
    rw [← ENNReal.ofReal_zero]
    refine ((ENNReal.continuous_ofReal.tendsto 0).comp h1).congr fun M ↦ ?_
    dsimp only [Function.comp_apply]; congr 1; rw [show -(M + 1 : ℤ) = -1 + -(M : ℤ) by omega,
      zpow_add₀ hp0.ne', zpow_neg_one, zpow_neg, zpow_natCast, inv_pow]
  let d : ℝ≥0 := Real.toNNReal s; have hd_coe : (d : ℝ) = s := Real.coe_toNNReal s hs
  have hH_le := Measure.hausdorffMeasure_le_liminf_tsum (d := (d : ℝ)) (s := S)
    (r := fun M : ℕ ↦ ENNReal.ofReal ((p : ℝ) ^ (-(M + 1 : ℤ)))) hr
    (fun M (w : ↥(minGood M)) ↦ wordCylinder w.1) (Eventually.of_forall fun M w ↦ by
      rw [ediam_wordCylinder]; refine ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ hp1.le ?_)
      have := w.2.1.1.trans (length_le_wordSumA w.1); omega) (Eventually.of_forall hcov)
  have htsum_le (M : ℕ) :
      (∑' w : ↥(minGood M), ediam (wordCylinder w.1) ^ (d : ℝ)) ≤ μ Set.univ := by
    refine (Summable.tsum_le_tsum (fun w ↦ ?_) CompleteLattice.summable
      CompleteLattice.summable).trans ((measure_iUnion (fun u v huv ↦ hdisj M trivial trivial huv)
        fun w ↦ measurableSet_wordCylinder w.1).symm.trans_le (measure_mono (Set.subset_univ _)))
    rw [hd_coe, ediam_wordCylinder, ← diam_wordCylinder,
      ENNReal.ofReal_rpow_of_pos (by rw [diam_wordCylinder]; exact zpow_pos hp0 _)]
    exact (ENNReal.ofReal_le_ofReal w.2.1.2).trans_eq (ENNReal.ofReal_toReal (measure_ne_top μ _))
  exact (dimH_le_of_hausdorffMeasure_ne_top
    (((hH_le.trans (Filter.liminf_le_of_frequently_le' (Frequently.of_forall htsum_le))).trans_lt
      (measure_lt_top μ Set.univ)).ne)).trans_eq (by rw [← hd_coe, ENNReal.ofReal_coe_nnreal])
section
variable (p)
/-- $p$-adic metric $\beta$-Hölder continuity predicate on `↥((finiteExpansionSet p)ᶜ)`. -/
def IsPadicHolder (β : ℝ) (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) : Prop :=
  0 < β ∧ β ≤ 1 ∧ ∃ C > 0, ∀ x y, |ρ x - ρ y| ≤ C * dist x y ^ β
lemma isPadicHolder_def (β : ℝ) (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) :
    IsPadicHolder p β ρ = (0 < β ∧ β ≤ 1 ∧ ∃ C > 0, ∀ x y, |ρ x - ρ y| ≤ C * dist x y ^ β) := rfl
/-- Level-$m$ symbolic cylinder variation $\mathrm{Var}_m(\rho)$ on `↥((finiteExpansionSet p)ᶜ)`. -/
noncomputable def cylinderVar (m : ℕ) (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : ↥((finiteExpansionSet p)ᶜ),
    (∀ k < m, iterDigitA p k x.1 = iterDigitA p k y.1 ∧
      iterDigitB p k x.1 = iterDigitB p k y.1) ∧ r = |ρ x - ρ y|}
lemma cylinderVar_def (m : ℕ) (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) :
    cylinderVar p m ρ = sSup {r : ℝ | ∃ x y : ↥((finiteExpansionSet p)ᶜ),
      (∀ k < m, iterDigitA p k x.1 = iterDigitA p k y.1 ∧
        iterDigitB p k x.1 = iterDigitB p k y.1) ∧ r = |ρ x - ρ y|} := rfl
theorem cylinderVar_nonneg (m : ℕ) (ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ) :
    0 ≤ cylinderVar p m ρ :=
  Real.sSup_nonneg fun _ ⟨x, y, _, hr⟩ ↦ hr ▸ abs_nonneg (ρ x - ρ y)
end
@[simp, grind =] theorem isPadicHolder_iff {β : ℝ} {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ} :
    IsPadicHolder p β ρ ↔ 0 < β ∧ β ≤ 1 ∧ ∃ C > 0, ∀ x y, |ρ x - ρ y| ≤ C * dist x y ^ β := Iff.rfl
/-- Every `IsPadicHolder p β ρ` potential is continuous on `↥((finiteExpansionSet p)ᶜ)`. -/
theorem IsPadicHolder.continuous {β : ℝ} {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsPadicHolder p β ρ) : Continuous ρ := by
  obtain ⟨hβ0, _, C, hC, hbound⟩ := hρ; rw [continuous_iff_continuousAt]; intro x₀
  have hcont : Continuous fun r : ℝ ↦ C * r ^ β :=
    continuous_const.mul (Real.continuous_rpow_const hβ0.le)
  have htend : Tendsto (fun r : ℝ ↦ C * r ^ β) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hβ0.ne'] using hcont.tendsto 0
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp (htend (Metric.ball_mem_nhds 0 hε))
  refine ⟨δ, hδ0, fun {x} hx ↦ ?_⟩; rw [Real.dist_eq]
  have hlt : dist (C * dist x x₀ ^ β) 0 < ε := hδ (by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg])
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg hC.le (Real.rpow_nonneg dist_nonneg β))] at hlt
  exact (hbound x x₀).trans_lt hlt
private lemma dist_le_of_prefix_digits_eq {m : ℕ} {x y : ↥((finiteExpansionSet p)ᶜ)}
    (hxy : ∀ k < m, iterDigitA p k x.1 = iterDigitA p k y.1 ∧
      iterDigitB p k x.1 = iterDigitB p k y.1) : dist x y ≤ (p : ℝ) ^ (-(m + 1 : ℤ)) := by
  have hw_eq : (List.ofFn fun i : Fin m ↦ (codingHomeomorph p).symm y i.1) =
      List.ofFn fun i : Fin m ↦ (codingHomeomorph p).symm x i.1 :=
    congrArg List.ofFn (funext fun i ↦ Prod.ext
      (Subtype.ext (by simp [(hxy i.1 i.2).1])) (Subtype.ext (by simp [(hxy i.1 i.2).2])))
  exact dist_le_zpow_of_mem_wordCylinder_ofFn _ (mem_wordCylinder_prefix_symm x m)
    (hw_eq ▸ mem_wordCylinder_prefix_symm y m)
omit hp in
private lemma zpow_neg_rpow_eq_pow (m : ℕ) (β : ℝ) :
    ((p : ℝ) ^ (-(m : ℤ))) ^ β = ((p : ℝ) ^ (-β)) ^ m := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rw [← Real.rpow_intCast, ← Real.rpow_mul hp0, ← Real.rpow_natCast ((p : ℝ) ^ (-β)) m,
    ← Real.rpow_mul hp0]; congr 1; push_cast; ring
/-- Exponential decay of `cylinderVar p m ρ` for `IsPadicHolder p β ρ`. -/
theorem IsPadicHolder.exists_cylinderVar_le {β : ℝ} {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsPadicHolder p β ρ) :
    ∃ C > 0, ∀ m : ℕ, cylinderVar p m ρ ≤ C * ((p : ℝ) ^ (-β)) ^ m := by
  obtain ⟨hβ0, _, C, hC, hbound⟩ := hρ
  refine ⟨C, hC, fun m ↦ Real.sSup_le (fun _ ⟨x, y, hxy, hr⟩ ↦ ?_)
    (mul_nonneg hC.le (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _) m))⟩
  have hd : dist x y ≤ (p : ℝ) ^ (-(m : ℤ)) :=
    (dist_le_of_prefix_digits_eq hxy).trans
      (zpow_le_zpow_right₀ (Nat.one_lt_cast.mpr hp.out.one_lt).le (by omega))
  rw [hr, ← zpow_neg_rpow_eq_pow]
  exact (hbound x y).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd hβ0.le) hC.le)
/-- Summability `Summable (fun m : ℕ ↦ cylinderVar p m ρ)` for `IsPadicHolder p β ρ`. -/
theorem IsPadicHolder.summable_cylinderVar {β : ℝ} {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ}
    (hρ : IsPadicHolder p β ρ) : Summable fun m : ℕ ↦ cylinderVar p m ρ := by
  obtain ⟨C, _, hC⟩ := hρ.exists_cylinderVar_le
  exact Summable.of_nonneg_of_le (fun m ↦ cylinderVar_nonneg p m ρ) hC
    ((summable_geometric_of_lt_one (Real.rpow_nonneg (Nat.cast_nonneg p) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr hp.out.one_lt)
        (neg_lt_zero.mpr hρ.1))).mul_left C)
/-- Pulling back any `IsPadicHolder p β ρ` potential along `boundedCodingHomeomorph p n` yields a
one-sided symbolic `((p : ℝ) ^ (-β))`-Hölder observable on `Dynamics.OneSidedMarkovSpace R`. -/
theorem IsPadicHolder.isOneSidedHolder_comp_boundedCodingHomeomorph {n : ℕ}
    {R : BoundedSymbol p n → BoundedSymbol p n → Prop} {β : ℝ}
    {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ} (hρ : IsPadicHolder p β ρ) :
    Dynamics.IsOneSidedHolder ((p : ℝ) ^ (-β)) (fun ω : Dynamics.OneSidedMarkovSpace R ↦
        ρ (boundedIncl p n (boundedCodingHomeomorph p n ω.1))) := by
  have hθ : 0 < (p : ℝ) ^ (-β) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.out.pos) (-β)
  obtain ⟨hβ0, _, C, hC, hbound⟩ := hρ; obtain ⟨s₀⟩ := instNonemptySchneiderSymbol p
  let x₀ : ↥((finiteExpansionSet p)ᶜ) := codingHomeomorph p (fun _ ↦ s₀)
  set f : Dynamics.OneSidedMarkovSpace R → ℝ :=
    fun ω ↦ ρ (boundedIncl p n (boundedCodingHomeomorph p n ω.1))
  have hsup : BddAbove (Set.range fun ω ↦ |f ω|) := ⟨|ρ x₀| + C * ((p : ℝ)⁻¹) ^ β, by
    rintro _ ⟨ω, rfl⟩; dsimp only [f]
    set x := boundedIncl p n (boundedCodingHomeomorph p n ω.1)
    have h1 : |ρ x| ≤ |ρ x₀| + |ρ x - ρ x₀| := by simpa using abs_add_le (ρ x₀) (ρ x - ρ x₀)
    have h2 := (hbound x x₀).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (dist_le_inv x.1 x₀.1) hβ0.le) hC.le)
    linarith⟩
  refine ⟨hθ, hsup, ⟨C, ?_⟩⟩
  rintro _ ⟨m, rfl⟩; dsimp only; rw [div_le_iff₀ (pow_pos hθ m)]
  refine Real.sSup_le (fun _ ⟨ω₁, ω₂, hagr, hr⟩ ↦ ?_) (mul_nonneg hC.le (pow_nonneg hθ.le m))
  let x₁ := boundedIncl p n (boundedCodingHomeomorph p n ω₁.1)
  let x₂ := boundedIncl p n (boundedCodingHomeomorph p n ω₂.1)
  have hd : dist x₁ x₂ ≤ (p : ℝ) ^ (-(m : ℤ)) :=
    (dist_le_of_prefix_digits_eq fun k hk ↦ by
      have hωk := Dynamics.oneSidedAgreesUpTo_iff.mp hagr k hk; simp [x₁, x₂, hωk]).trans
      (zpow_le_zpow_right₀ (Nat.one_lt_cast.mpr hp.out.one_lt).le (by omega))
  rw [hr, ← zpow_neg_rpow_eq_pow]
  exact (hbound x₁ x₂).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd hβ0.le) hC.le)
/-- On `Dynamics.OneSidedMarkovSpace R` over `BoundedSymbol p n`, the pulled-back geometric
potential `ω ↦ Real.log (geomPotential p (boundedCodingHomeomorph p n ω.1).1)` satisfies
`Dynamics.IsOneSidedHolder θ` for every `θ > 0`. -/
theorem isOneSidedHolder_log_geomPotential_comp_boundedCodingHomeomorph {n : ℕ}
    {R : BoundedSymbol p n → BoundedSymbol p n → Prop} {θ : ℝ} (hθ : 0 < θ) :
    Dynamics.IsOneSidedHolder θ (fun ω : Dynamics.OneSidedMarkovSpace R ↦
      Real.log (geomPotential p (boundedCodingHomeomorph p n ω.1).1)) := by
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (Nat.one_le_cast.mpr hp.out.one_lt.le)
  set g : Dynamics.OneSidedMarkovSpace R → ℝ :=
    fun ω ↦ Real.log (geomPotential p (boundedCodingHomeomorph p n ω.1).1)
  have hg_abs : ∀ ω : Dynamics.OneSidedMarkovSpace R, |g ω| ≤ (n : ℝ) * Real.log p := fun ω ↦ by
    have hg : g ω = ((ω.1 0).1.1 : ℝ) * Real.log p := by simp [g]
    rw [hg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ω.1 0).1.2.2) hlog
  refine ⟨hθ, ⟨(n : ℝ) * Real.log p, by rintro _ ⟨ω, rfl⟩; exact hg_abs ω⟩,
    ⟨2 * (n : ℝ) * Real.log p, ?_⟩⟩
  rintro _ ⟨m, rfl⟩; dsimp only; rcases eq_or_ne m 0 with rfl | hm0
  · rw [pow_zero, div_one]; refine Real.sSup_le (fun _ ⟨ω₁, ω₂, _, hr⟩ ↦ ?_) (by positivity)
    rw [hr]; linarith [abs_sub (g ω₁) (g ω₂), hg_abs ω₁, hg_abs ω₂]
  · have hvar0 : Dynamics.oneSidedVar m g = 0 := le_antisymm
      (Real.sSup_le (fun _ ⟨ω₁, ω₂, hagr, hr⟩ ↦ by
        have h0 := Dynamics.oneSidedAgreesUpTo_iff.mp hagr 0 (Nat.pos_of_ne_zero hm0)
        have h1 : g ω₁ = g ω₂ := by simp [g, h0]
        rw [hr, h1, sub_self, abs_zero]) le_rfl)
      (Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ abs_nonneg _)
    rw [hvar0, zero_div]; positivity

end LyapunovAndHolder

end Papers.arxiv_2601_05915
