module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Ji, Xiaoquan Xu, "Compact localization
   and co-sobriety of Smyth power spaces", arXiv:2610.14446, https://arxiv.org/abs/2610.14446v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactness.StarCompact
public import Mathlib.Topology.Metrizable.Basic
public import Papers.arxiv_2610_14446.CompactLocalization

/-!
# Stable Compact Carriers and Finite Smyth Iterates

This module formalizes Section 5 (*Stable compact carriers and finite iterates*) of Wei Ji and
Xiaoquan Xu, *"Compact localization and co-sobriety of Smyth power spaces"* (`arXiv:2610.14446`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_14446.isStablyCompactSpace_smythPowerIter`: preservation of stable
  compactness under all finite Smyth iterates $P_S^n(X)$.
- `Papers.arxiv_2610_14446.coSoberSpace_smythPowerIter_of_forall_isStablyCompactSpace`
  (`thm:stable-carriers`): if every compact saturated subspace of $X$ is stably compact, then
  $P_S^n(X)$ is co-sober for every $n \ge 1$.
- `Papers.arxiv_2610_14446.coSoberSpace_smythPowerIter_of_forall_t2Space`
  (`cor:Hausdorff-carriers`): if every compact saturated subspace of $X$ is Hausdorff, then
  $P_S^n(X)$ is co-sober for every $n \ge 1$.
- `Papers.arxiv_2610_14446.coSoberSpace_smythPowerIter_of_isK1HausdorffSpace` (`cor:k1`):
  if $X$ is $k_1$-Hausdorff, then $P_S^n(X)$ is co-sober for every $n \ge 1$.
- `Papers.arxiv_2610_14446.coSoberSpace_smythPowerIter_of_t2Space`,
  `Papers.arxiv_2610_14446.coSoberSpace_smythPowerSpace_of_t2Space`,
  `Papers.arxiv_2610_14446.coSoberSpace_smythPowerIter_of_metrizableSpace`,
  `Papers.arxiv_2610_14446.coSoberSpace_smythPowerSpace_of_metrizableSpace`
  (`cor:Hausdorff-metric`): co-sobriety of finite Smyth iterates and $P_S(X)$ for Hausdorff and
  metrizable spaces.
- `Papers.arxiv_2610_14446.quasiSober_smythPowerIter_of_quasiSober`,
  `Papers.arxiv_2610_14446.quasiSober_iff_quasiSober_smythPowerIter`,
  `Papers.arxiv_2610_14446.quasiSober_and_coSoberSpace_smythPowerIter_of_t2Space`
  (`cor:sober-cosober`): sobriety and co-sobriety of $P_S^n(X)$ ($n \ge 1$) for Hausdorff $X$.
- `Papers.arxiv_2610_14446.not_disjoint_open_cocountableTopology`,
  `Papers.arxiv_2610_14446.not_t2Space_cocountableTopology`,
  `Papers.arxiv_2610_14446.isCompact_withTopology_cocountableTopology_iff`,
  `Papers.arxiv_2610_14446.isK1HausdorffSpace_cocountableTopology`,
  `Papers.arxiv_2610_14446.not_quasiSober_cocountableTopology`,
  `Papers.arxiv_2610_14446.coSoberSpace_and_not_quasiSober_smythPowerIter_cocountableTopology`,
  `Papers.arxiv_2610_14446.coSoberSpace_and_not_quasiSober_smythPowerIter_cocountableSetNat`
  (`ex:cocountable`): the co-countable topology on any uncountable set (and `CocountableSetNat`)
  is $k_1$-Hausdorff, non-Hausdorff, and non-sober, so every positive finite Smyth iterate is
  co-sober yet non-sober.
- `Papers.arxiv_2610_14446.isStablyCompactSpace_and_coSoberSpace_smythPowerIter_two_unitInterval`
  (iterate preservation on `[0, 1]`),
  `Papers.arxiv_2610_14446.isStablyCompactSpace_carrier_smythPowerSpace_real`, and
  `Papers.arxiv_2610_14446.coSoberSpace_and_quasiSober_smythPowerIter_real`
  (`thm:stable-carriers` and `cor:sober-cosober` on the non-compact space `ℝ`).
-/

public section

namespace Papers.arxiv_2610_14446

open Filter Function Set Topology TopologicalSpace

/-! ### 1. Stable Compactness of Finite Iterates and Carrier Criteria -/

section StableCompactCarriers

/-- Finite Smyth iterates preserve stable compactness (`IsStablyCompactSpace`). -/
theorem isStablyCompactSpace_smythPowerIter
    (X : Type*) [TopologicalSpace X] [IsStablyCompactSpace X] (n : ℕ) :
    IsStablyCompactSpace (SmythPowerIter X n) := by
  induction n with
  | zero => exact (smythPowerIterZeroHomeomorph X).symm.isStablyCompactSpace
  | succ k ih =>
    have : IsStablyCompactSpace (SmythPowerSpace (SmythPowerIter X k)) :=
      isStablyCompactSpace_smythPowerSpace (SmythPowerIter X k)
    exact (smythPowerIterSuccHomeomorph X k).symm.isStablyCompactSpace

/-- Theorem 5.1 (`thm:stable-carriers`, Finite iterates over stably compact carriers): if every
compact saturated subspace `K` of `X` is stably compact, then `SmythPowerIter X n` is co-sober
for every `n ≥ 1`. -/
theorem coSoberSpace_smythPowerIter_of_forall_isStablyCompactSpace
    {X : Type*} [TopologicalSpace X]
    (hK : ∀ K : SmythPowerSpace X, IsStablyCompactSpace K.carrier)
    {n : ℕ} (hn : 1 ≤ n) :
    CoSoberSpace (SmythPowerIter X n) := by
  refine (coSoberSpace_smythPowerIter_iff_forall_compactSaturated hn).mpr fun K ↦ ?_
  have : IsStablyCompactSpace K.carrier := hK K
  have hsc : IsStablyCompactSpace (SmythPowerIter K.carrier n) :=
    isStablyCompactSpace_smythPowerIter K.carrier n
  have : T0Space (SmythPowerIter K.carrier n) := hsc.toT0Space
  have : LocallyCompactSpace (SmythPowerIter K.carrier n) := hsc.toLocallyCompactSpace
  have : IsCoherentSpace (SmythPowerIter K.carrier n) := hsc.toIsCoherentSpace
  exact coSoberSpace_of_locallyCompact_coherent (SmythPowerIter K.carrier n)

/-- Corollary 5.2 (`cor:Hausdorff-carriers`): if every compact saturated subspace `K` of `X` is
Hausdorff, then `SmythPowerIter X n` is co-sober for every `n ≥ 1`. -/
theorem coSoberSpace_smythPowerIter_of_forall_t2Space
    {X : Type*} [TopologicalSpace X]
    (hK : ∀ K : SmythPowerSpace X, T2Space K.carrier)
    {n : ℕ} (hn : 1 ≤ n) :
    CoSoberSpace (SmythPowerIter X n) := by
  refine coSoberSpace_smythPowerIter_of_forall_isStablyCompactSpace (fun K ↦ ?_) hn
  have : CompactSpace K.carrier := isCompact_iff_compactSpace.mp K.mem_family.2.isCompact
  have : T2Space K.carrier := hK K
  exact IsStablyCompactSpace.of_compactSpace_t2Space

/-- Corollary 5.3 (`cor:k1`): if `X` is $k_1$-Hausdorff, then `SmythPowerIter X n` is co-sober for
every `n ≥ 1`. -/
theorem coSoberSpace_smythPowerIter_of_isK1HausdorffSpace
    {X : Type*} [TopologicalSpace X] [IsK1HausdorffSpace X]
    {n : ℕ} (hn : 1 ≤ n) :
    CoSoberSpace (SmythPowerIter X n) :=
  coSoberSpace_smythPowerIter_of_forall_t2Space
    (fun K ↦ IsK1HausdorffSpace.t2Space_of_isCompact K.mem_family.2.isCompact) hn

/-- Corollary 5.4 (`cor:Hausdorff-metric`, Hausdorff iterates): if `X` is Hausdorff, then
`SmythPowerIter X n` is co-sober for every `n ≥ 1`. -/
theorem coSoberSpace_smythPowerIter_of_t2Space
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {n : ℕ} (hn : 1 ≤ n) :
    CoSoberSpace (SmythPowerIter X n) :=
  have : IsK1HausdorffSpace X := isK1HausdorffSpace_of_t2Space
  coSoberSpace_smythPowerIter_of_isK1HausdorffSpace hn

/-- Corollary 5.4 (`cor:Hausdorff-metric`, Hausdorff first iterate): if `X` is Hausdorff, then
`SmythPowerSpace X` is co-sober. -/
theorem coSoberSpace_smythPowerSpace_of_t2Space
    {X : Type*} [TopologicalSpace X] [T2Space X] :
    CoSoberSpace (SmythPowerSpace X) :=
  have : CoSoberSpace (SmythPowerIter X 1) :=
    coSoberSpace_smythPowerIter_of_t2Space (n := 1) le_rfl
  (smythPowerIterOneHomeomorph X).coSoberSpace

/-- Corollary 5.4 (`cor:Hausdorff-metric`, metrizable iterates): if `X` is metrizable, then
`SmythPowerIter X n` is co-sober for every `n ≥ 1`. -/
theorem coSoberSpace_smythPowerIter_of_metrizableSpace
    {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    {n : ℕ} (hn : 1 ≤ n) :
    CoSoberSpace (SmythPowerIter X n) :=
  coSoberSpace_smythPowerIter_of_t2Space hn

/-- Corollary 5.4 (`cor:Hausdorff-metric`, metrizable first iterate): if `X` is metrizable, then
`SmythPowerSpace X` is co-sober. -/
theorem coSoberSpace_smythPowerSpace_of_metrizableSpace
    {X : Type*} [TopologicalSpace X] [MetrizableSpace X] :
    CoSoberSpace (SmythPowerSpace X) :=
  coSoberSpace_smythPowerSpace_of_t2Space

end StableCompactCarriers

/-! ### 2. Sobriety and Co-Sobriety of Finite Smyth Iterates (`cor:sober-cosober`) -/

section SoberAndCoSober

/-- Finite Smyth iterates preserve quasi-sobriety (`QuasiSober`). -/
theorem quasiSober_smythPowerIter_of_quasiSober
    {X : Type*} [TopologicalSpace X] [QuasiSober X] (n : ℕ) :
    QuasiSober (SmythPowerIter X n) := by
  induction n with
  | zero => exact (smythPowerIterZeroHomeomorph X).isClosedEmbedding.quasiSober
  | succ k ih =>
    have : QuasiSober (SmythPowerSpace (SmythPowerIter X k)) :=
      @quasiSober_smythPowerSpace_of_quasiSober _ _ ih
    exact (smythPowerIterSuccHomeomorph X k).isClosedEmbedding.quasiSober

/-- Repeated application of `thm:sob-smyth`: `X` is quasi-sober if and only if
`SmythPowerIter X n` is quasi-sober. -/
theorem quasiSober_iff_quasiSober_smythPowerIter
    {X : Type*} [TopologicalSpace X] (n : ℕ) :
    QuasiSober X ↔ QuasiSober (SmythPowerIter X n) := by
  induction n with
  | zero =>
    exact ⟨fun _ ↦ (smythPowerIterZeroHomeomorph X).isClosedEmbedding.quasiSober,
      fun _ ↦ (smythPowerIterZeroHomeomorph X).symm.isClosedEmbedding.quasiSober⟩
  | succ k ih =>
    refine ih.trans (quasiSober_iff_quasiSober_smythPowerSpace.trans ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩)
    · exact (smythPowerIterSuccHomeomorph X k).isClosedEmbedding.quasiSober
    · exact (smythPowerIterSuccHomeomorph X k).symm.isClosedEmbedding.quasiSober

/-- Corollary 5.5 (`cor:sober-cosober`): if `X` is Hausdorff, then `SmythPowerIter X n` is both
sober (`QuasiSober`, with `T0Space` supplied by `CoSoberSpace`) and co-sober for every `n ≥ 1`. -/
theorem quasiSober_and_coSoberSpace_smythPowerIter_of_t2Space
    {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ} (hn : 1 ≤ n) :
    QuasiSober (SmythPowerIter X n) ∧ CoSoberSpace (SmythPowerIter X n) :=
  ⟨quasiSober_smythPowerIter_of_quasiSober n, coSoberSpace_smythPowerIter_of_t2Space hn⟩

end SoberAndCoSober

/-! ### 3. Uncountable Co-Countable Spaces (`ex:cocountable`) -/

section CocountableExample

private lemma not_countable_univ_withTopology_cocountableTopology
    (α : Type*) [Uncountable α] :
    ¬ (Set.univ : Set (WithTopology α (cocountableTopology α))).Countable := by
  intro huniv
  have : Countable (WithTopology α (cocountableTopology α)) := countable_univ_iff.mp huniv
  have hcnt : Countable α :=
    (WithTopology.toTopology_injective (cocountableTopology α)).countable
  exact not_countable hcnt

/-- Example 5.6 (`ex:cocountable`): on any uncountable set equipped with the co-countable
topology, no two nonempty open sets are disjoint. -/
theorem not_disjoint_open_cocountableTopology (α : Type*) [Uncountable α]
    {U V : Set (WithTopology α (cocountableTopology α))}
    (hU : IsOpen U) (hUne : U.Nonempty) (hV : IsOpen V) (hVne : V.Nonempty) :
    ¬ Disjoint U V := by
  intro hdisj
  rcases isOpen_withTopology_cocountableTopology_iff.mp hU with rfl | hUc
  · exact not_nonempty_empty hUne
  rcases isOpen_withTopology_cocountableTopology_iff.mp hV with rfl | hVc
  · exact not_nonempty_empty hVne
  have huniv :
      (Set.univ : Set (WithTopology α (cocountableTopology α))) = Uᶜ ∪ Vᶜ := by
    rw [← compl_inter, disjoint_iff_inter_eq_empty.mp hdisj, compl_empty]
  exact not_countable_univ_withTopology_cocountableTopology α (huniv ▸ hUc.union hVc)

/-- Example 5.6 (`ex:cocountable`): the co-countable topology on an uncountable set is not
Hausdorff. -/
theorem not_t2Space_cocountableTopology (α : Type*) [Uncountable α] :
    ¬ T2Space (WithTopology α (cocountableTopology α)) := by
  intro ht2
  let X := WithTopology α (cocountableTopology α)
  have hnt : Nontrivial X :=
    (WithTopology.toTopology_injective (cocountableTopology α)).nontrivial
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ := @t2_separation X _ ht2 x y hxy
  exact not_disjoint_open_cocountableTopology α hUo ⟨x, hxU⟩ hVo ⟨y, hyV⟩ hdisj

/-- Example 5.6 (`ex:cocountable`): in the co-countable topology, a subset is compact if and
only if it is finite. If $K$ is infinite, distinct points $a_0, a_1, \ldots \in K$ yield the open
cover $U_n = X \setminus \{a_m : m \ge n\}$ with no finite subcover. -/
theorem isCompact_withTopology_cocountableTopology_iff {α : Type*}
    {K : Set (WithTopology α (cocountableTopology α))} :
    IsCompact K ↔ K.Finite := by
  refine ⟨fun hK ↦ ?_, Set.Finite.isCompact⟩
  by_contra hinf
  have hKinf : K.Infinite := hinf
  let X := WithTopology α (cocountableTopology α)
  let f : ℕ ↪ K := hKinf.natEmbedding
  let a : ℕ → X := fun n ↦ (f n).1
  have ha_inj : Injective a := Subtype.val_injective.comp f.injective
  let U : ℕ → Set X := fun n ↦ (a '' Set.Ici n)ᶜ
  have hUo : ∀ n : ℕ, IsOpen (U n) := fun n ↦ by
    rw [isOpen_withTopology_cocountableTopology_iff]
    refine Or.inr ?_
    rw [compl_compl]
    exact (Set.countable_range a).mono (image_subset_range a (Set.Ici n))
  have hcov : K ⊆ ⋃ n : ℕ, U n := by
    intro x _
    by_cases hx : ∃ m : ℕ, a m = x
    · obtain ⟨m, rfl⟩ := hx
      refine mem_iUnion.mpr ⟨m + 1, ?_⟩
      rintro ⟨k, hk, heq⟩
      have hkm : k = m := ha_inj heq
      have hmk : m + 1 ≤ k := Set.mem_Ici.mp hk
      omega
    · refine mem_iUnion.mpr ⟨0, ?_⟩
      rintro ⟨k, _, heq⟩
      exact hx ⟨k, heq⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo hcov
  let N : ℕ := t.sup id + 1
  obtain ⟨n, hnt, haN⟩ := mem_iUnion₂.mp (ht (f N).2)
  have hnle : n ≤ t.sup id := Finset.le_sup (f := id) hnt
  exact haN ⟨N, Nat.le_trans hnle (Nat.le_succ _), rfl⟩

/-- Example 5.6 (`ex:cocountable`): every compact subspace of the co-countable topology is finite
and hence Hausdorff, so the space is $k_1$-Hausdorff. -/
theorem isK1HausdorffSpace_cocountableTopology (α : Type*) :
    IsK1HausdorffSpace (WithTopology α (cocountableTopology α)) where
  t2Space_of_isCompact {K} hK := by
    have : T1Space (WithTopology α (cocountableTopology α)) := t1Space_cocountableTopology α
    have hfin : K.Finite := isCompact_withTopology_cocountableTopology_iff.mp hK
    have : Finite K := hfin.to_subtype
    have : DiscreteTopology K :=
      DiscreteTopology.of_finite_of_isClosed_singleton fun _ ↦ isClosed_singleton
    exact inferInstance

/-- Example 5.6 (`ex:cocountable`): the co-countable topology on an uncountable set is not
quasi-sober (the whole space is irreducible closed, yet not the closure of any singleton since
the topology is $T_1$). -/
theorem not_quasiSober_cocountableTopology (α : Type*) [Uncountable α] :
    ¬ QuasiSober (WithTopology α (cocountableTopology α)) := by
  let X := WithTopology α (cocountableTopology α)
  intro hsob
  have hXne : (Set.univ : Set X).Nonempty := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty α)
    exact ⟨WithTopology.toTopology (cocountableTopology α) x₀, trivial⟩
  have hirr : IsIrreducible (Set.univ : Set X) := by
    refine ⟨hXne, fun U V hUo hVo hUne hVne ↦ ?_⟩
    have hU' : U.Nonempty := by simpa [univ_inter] using hUne
    have hV' : V.Nonempty := by simpa [univ_inter] using hVne
    have hUV : (U ∩ V).Nonempty :=
      Set.not_disjoint_iff_nonempty_inter.mp
        (not_disjoint_open_cocountableTopology α hUo hU' hVo hV')
    simpa [univ_inter] using hUV
  obtain ⟨x, hx⟩ := hsob.sober hirr isClosed_univ
  have : T1Space X := t1Space_cocountableTopology α
  rw [isGenericPoint_def, isClosed_singleton.closure_eq] at hx
  exact not_countable_univ_withTopology_cocountableTopology α (hx ▸ countable_singleton x)

/-- Example 5.6 (`ex:cocountable`): for any uncountable set `α` with the co-countable topology and
every `n ≥ 1`, `SmythPowerIter (WithTopology α (cocountableTopology α)) n` is co-sober (by
Corollary 5.3) and not quasi-sober (by repeated Theorem 2.2). -/
theorem coSoberSpace_and_not_quasiSober_smythPowerIter_cocountableTopology
    (α : Type*) [Uncountable α] {n : ℕ} (hn : 1 ≤ n) :
    CoSoberSpace (SmythPowerIter (WithTopology α (cocountableTopology α)) n) ∧
      ¬ QuasiSober (SmythPowerIter (WithTopology α (cocountableTopology α)) n) := by
  have : IsK1HausdorffSpace (WithTopology α (cocountableTopology α)) :=
    isK1HausdorffSpace_cocountableTopology α
  refine ⟨coSoberSpace_smythPowerIter_of_isK1HausdorffSpace hn, fun hsob ↦ ?_⟩
  exact not_quasiSober_cocountableTopology α
    ((quasiSober_iff_quasiSober_smythPowerIter n).mpr hsob)

/-- Concrete `CocountableSetNat` witness for Example 5.6 (`ex:cocountable`): for every `n ≥ 1`,
`SmythPowerIter CocountableSetNat n` is co-sober and not quasi-sober. -/
theorem coSoberSpace_and_not_quasiSober_smythPowerIter_cocountableSetNat
    {n : ℕ} (hn : 1 ≤ n) :
    CoSoberSpace (SmythPowerIter CocountableSetNat n) ∧
      ¬ QuasiSober (SmythPowerIter CocountableSetNat n) := by
  have : IsK1HausdorffSpace CocountableSetNat := isK1HausdorffSpace_cocountableSetNat
  refine ⟨coSoberSpace_smythPowerIter_of_isK1HausdorffSpace hn, fun hsob ↦ ?_⟩
  exact not_quasiSober_cocountableSetNat
    ((quasiSober_iff_quasiSober_smythPowerIter n).mpr hsob)

end CocountableExample

/-! ### 4. Concrete Intended-Domain Examples -/

section ConcreteExamples

/-- Concrete instantiation of stable-compactness preservation
(`isStablyCompactSpace_smythPowerIter`) and co-sobriety on the compact Hausdorff unit interval
`[0, 1]`: the second Smyth iterate `SmythPowerIter (Set.Icc (0 : ℝ) 1) 2` is both stably compact
and co-sober. -/
theorem isStablyCompactSpace_and_coSoberSpace_smythPowerIter_two_unitInterval :
    IsStablyCompactSpace (SmythPowerIter (Set.Icc (0 : ℝ) 1) 2) ∧
      CoSoberSpace (SmythPowerIter (Set.Icc (0 : ℝ) 1) 2) := by
  have : IsStablyCompactSpace (Set.Icc (0 : ℝ) 1) := isStablyCompactSpace_unit_interval
  have hsc : IsStablyCompactSpace (SmythPowerIter (Set.Icc (0 : ℝ) 1) 2) :=
    isStablyCompactSpace_smythPowerIter (Set.Icc (0 : ℝ) 1) 2
  exact ⟨hsc, inferInstance⟩

/-- Every compact saturated subspace `K` of the non-compact Hausdorff space `ℝ` is stably
compact, verifying the carrier hypothesis of Theorem 5.1 (`thm:stable-carriers`) on `ℝ`. -/
theorem isStablyCompactSpace_carrier_smythPowerSpace_real (K : SmythPowerSpace ℝ) :
    IsStablyCompactSpace K.carrier := by
  have : CompactSpace K.carrier := isCompact_iff_compactSpace.mp K.mem_family.2.isCompact
  exact IsStablyCompactSpace.of_compactSpace_t2Space

/-- Concrete instantiation of Theorem 5.1 (`thm:stable-carriers`) and Corollary 5.5
(`cor:sober-cosober`) on the non-compact Hausdorff space `ℝ`: for every `n ≥ 1`,
`SmythPowerIter ℝ n` is both co-sober and sober (`QuasiSober`). -/
theorem coSoberSpace_and_quasiSober_smythPowerIter_real {n : ℕ} (hn : 1 ≤ n) :
    CoSoberSpace (SmythPowerIter ℝ n) ∧ QuasiSober (SmythPowerIter ℝ n) :=
  ⟨coSoberSpace_smythPowerIter_of_forall_isStablyCompactSpace
      isStablyCompactSpace_carrier_smythPowerSpace_real hn,
    quasiSober_smythPowerIter_of_quasiSober n⟩

end ConcreteExamples

end Papers.arxiv_2610_14446
