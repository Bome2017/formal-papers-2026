module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Vejnar, "The converse to Borsuk's
   result on fans fails", arXiv:2604.12517, https://arxiv.org/abs/2604.12517. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12517.DimensionAndCantor
public import Papers.arxiv_2604_12517.QuotientY
public import Papers.arxiv_2604_12517.QuotientZ
public import Mathlib.Topology.Compactification.OnePoint.Basic

import PaperLib.Topology.Dimension.ZeroDimensional

/-!
# The Compact Space `W` and the Quotient Continuum `X`

This module formalizes the construction of the compact metrizable space `W` (via the one-point
compactification of the disjoint union `∐_{s ∈ Λ(f)} Z_s` attached at `yTop f ∈ Y_f`) and the
quotient continuum `X = W / ~` from Section 3 of Vejnar (`arXiv:2604.12517`), directly in the
general setting of an arbitrary continuum `T` admitting an at-most-`2`-to-`1` continuous
surjection `f : cantorSet → T` with countably many `2`-element fibers.

## Main declarations

- `Papers.arxiv_2604_12517.TwoFiberIdx`, `Papers.arxiv_2604_12517.fiberA`,
  `Papers.arxiv_2604_12517.fiberB`, `Papers.arxiv_2604_12517.rF`
- `Papers.arxiv_2604_12517.LambdaIdx`, `Papers.arxiv_2604_12517.CompactW`,
  `Papers.arxiv_2604_12517.wTop`, `Papers.arxiv_2604_12517.wInY`,
  `Papers.arxiv_2604_12517.wInZ`
- `Papers.arxiv_2604_12517.BroomSpace`, `Papers.arxiv_2604_12517.xTop`,
  `Papers.arxiv_2604_12517.xInY`, `Papers.arxiv_2604_12517.xInZ`
- `Papers.arxiv_2604_12517.isClosedEmbedding_xInY`,
  `Papers.arxiv_2604_12517.isClosedEmbedding_xInZ`
- `Papers.arxiv_2604_12517.isMetricContinuum_broomSpace`,
  `Papers.arxiv_2604_12517.smallInductiveDimension_broomSpace`

## Source correspondence

- `main.tex`, Section 3: "The compact space $W$" (lines 208–220),
  "The space $X$ as a quotient of $W$" (lines 232–243), "Verification that everything works"
  (lines 276–284), "The continuum $X$ has dimension 1" (lines 317–323), and "Generalizing the
  whole proof for arbitrary $T$ and $f$" (lines 331–338).
-/

@[expose] public section

namespace Papers.arxiv_2604_12517

open Set Filter Topology TopologicalSpace

section TwoFiberData

/-- The set of points in `T` whose fiber under `f : cantorSet → T` has cardinality `2`. -/
abbrev TwoFiberIdx {T : Type*} (f : cantorSet → T) : Set T :=
  {y : T | (f ⁻¹' {y}).encard = 2}

theorem nonempty_twoFiberIdx {T : Type*} [TopologicalSpace T] [T2Space T] [ConnectedSpace T]
    {f : cantorSet → T} (hf_cont : Continuous f) (hf_surj : Function.Surjective f)
    (hf_le2 : ∀ y : T, (f ⁻¹' {y}).encard ≤ 2)
    (hf_cnt : {y : T | (f ⁻¹' {y}).encard = 2}.Countable) :
    Nonempty (TwoFiberIdx f) :=
  (uncountable_and_twoFibers_nonempty f hf_cont hf_surj hf_le2 hf_cnt).2.2.to_subtype

/-- First chosen point `a_i ∈ f⁻¹(i)` for a two-element fiber `i`. -/
noncomputable def fiberA {T : Type*} (f : cantorSet → T) (i : TwoFiberIdx f) : cantorSet :=
  (Set.encard_eq_two (s := f ⁻¹' {i.1}).mp i.2).choose

/-- Second chosen point `b_i ∈ f⁻¹(i)` for a two-element fiber `i`. -/
noncomputable def fiberB {T : Type*} (f : cantorSet → T) (i : TwoFiberIdx f) : cantorSet :=
  (Set.encard_eq_two (s := f ⁻¹' {i.1}).mp i.2).choose_spec.choose

theorem fiberA_ne_fiberB {T : Type*} (f : cantorSet → T) (i : TwoFiberIdx f) :
    fiberA f i ≠ fiberB f i :=
  (Set.encard_eq_two (s := f ⁻¹' {i.1}).mp i.2).choose_spec.choose_spec.1

theorem preimage_twoFiberIdx {T : Type*} (f : cantorSet → T) (i : TwoFiberIdx f) :
    f ⁻¹' {i.1} = {fiberA f i, fiberB f i} :=
  (Set.encard_eq_two (s := f ⁻¹' {i.1}).mp i.2).choose_spec.choose_spec.2

theorem f_fiberA {T : Type*} (f : cantorSet → T) (i : TwoFiberIdx f) :
    f (fiberA f i) = i.1 := by
  have hmem : fiberA f i ∈ f ⁻¹' {i.1} := by
    rw [preimage_twoFiberIdx]
    exact mem_insert _ _
  exact hmem

theorem f_fiberB {T : Type*} (f : cantorSet → T) (i : TwoFiberIdx f) :
    f (fiberB f i) = i.1 := by
  have hmem : fiberB f i ∈ f ⁻¹' {i.1} := by
    rw [preimage_twoFiberIdx]
    exact mem_insert_of_mem _ (mem_singleton _)
  exact hmem

theorem fiberA_injective {T : Type*} (f : cantorSet → T) :
    Function.Injective (fiberA f) := by
  intro i j hij
  dsimp [TwoFiberIdx] at i j ⊢
  apply Subtype.ext
  rw [← f_fiberA f i, ← f_fiberA f j, hij]

theorem fiberB_injective {T : Type*} (f : cantorSet → T) :
    Function.Injective (fiberB f) := by
  intro i j hij
  dsimp [TwoFiberIdx] at i j ⊢
  apply Subtype.ext
  rw [← f_fiberB f i, ← f_fiberB f j, hij]

theorem fiberA_ne_fiberB_of_all {T : Type*} (f : cantorSet → T) (i j : TwoFiberIdx f) :
    fiberA f i ≠ fiberB f j := by
  intro h
  rcases eq_or_ne i j with rfl | hne
  · exact fiberA_ne_fiberB f i h
  · apply hne
    dsimp [TwoFiberIdx] at i j ⊢
    apply Subtype.ext
    rw [← f_fiberA f i, ← f_fiberB f j, h]

theorem encard_fiber_eq_two_iff {T : Type*} (f : cantorSet → T) (c : cantorSet) :
    (f ⁻¹' {f c}).encard = 2 ↔ ∃ i : TwoFiberIdx f, c = fiberA f i ∨ c = fiberB f i := by
  constructor
  · intro h2
    refine ⟨⟨f c, h2⟩, ?_⟩
    have hc : c ∈ f ⁻¹' {f c} := rfl
    rw [preimage_twoFiberIdx f ⟨f c, h2⟩, mem_insert_iff, mem_singleton_iff] at hc
    exact hc
  · rintro ⟨i, rfl | rfl⟩
    · rw [f_fiberA f i]; exact i.2
    · rw [f_fiberB f i]; exact i.2

/-- Countable injection `TwoFiberIdx f → ℕ`. -/
noncomputable def encodeTwoFiber {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) : TwoFiberIdx f → ℕ :=
  have : Countable (TwoFiberIdx f) := hf_cnt.to_subtype
  let _ : Encodable (TwoFiberIdx f) := Encodable.ofCountable (TwoFiberIdx f)
  Encodable.encode

theorem encodeTwoFiber_injective {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) :
    Function.Injective (encodeTwoFiber f hf_cnt) := by
  dsimp [encodeTwoFiber]
  have : Countable (TwoFiberIdx f) := hf_cnt.to_subtype
  exact @Encodable.encode_injective (TwoFiberIdx f) (Encodable.ofCountable (TwoFiberIdx f))

/-- Chosen threshold heights `r_i ∈ (0, 1)` converging to `1`. -/
noncomputable def rF {T : Type*} (f : cantorSet → T)
    (hf_cnt : {y : T | (f ⁻¹' {y}).encard = 2}.Countable) (i : TwoFiberIdx f) : unitInterval :=
  ⟨1 - 1 / ((encodeTwoFiber f hf_cnt i : ℝ) + 2), by
    have hpos : (0 : ℝ) < (encodeTwoFiber f hf_cnt i : ℝ) + 2 := by positivity
    have hle : 1 / ((encodeTwoFiber f hf_cnt i : ℝ) + 2) ≤ 1 := by
      rw [div_le_one hpos]; linarith
    linarith, by
    have hpos : (0 : ℝ) < (encodeTwoFiber f hf_cnt i : ℝ) + 2 := by positivity
    have hdiv : 0 < 1 / ((encodeTwoFiber f hf_cnt i : ℝ) + 2) := div_pos zero_lt_one hpos
    linarith⟩

theorem rF_pos {T : Type*} (f : cantorSet → T)
    (hf_cnt : {y : T | (f ⁻¹' {y}).encard = 2}.Countable) (i : TwoFiberIdx f) :
    (0 : unitInterval) < rF f hf_cnt i := by
  change (0 : ℝ) < 1 - 1 / ((encodeTwoFiber f hf_cnt i : ℝ) + 2)
  have hpos : (0 : ℝ) < (encodeTwoFiber f hf_cnt i : ℝ) + 2 := by positivity
  have hlt : 1 / ((encodeTwoFiber f hf_cnt i : ℝ) + 2) < 1 := by
    rw [div_lt_one hpos]; linarith
  linarith

theorem rF_lt_one {T : Type*} (f : cantorSet → T)
    (hf_cnt : {y : T | (f ⁻¹' {y}).encard = 2}.Countable) (i : TwoFiberIdx f) :
    rF f hf_cnt i < 1 := by
  change 1 - 1 / ((encodeTwoFiber f hf_cnt i : ℝ) + 2) < (1 : ℝ)
  have hpos : (0 : ℝ) < (encodeTwoFiber f hf_cnt i : ℝ) + 2 := by positivity
  have hdiv : 0 < 1 / ((encodeTwoFiber f hf_cnt i : ℝ) + 2) := div_pos zero_lt_one hpos
  linarith

theorem tendsto_rF_one {T : Type*} (f : cantorSet → T)
    (hf_cnt : {y : T | (f ⁻¹' {y}).encard = 2}.Countable)
    {φ : ℕ → TwoFiberIdx f} (hφ : ∀ i, {n | φ n = i}.Finite) :
    Tendsto (fun n ↦ rF f hf_cnt (φ n)) atTop (𝓝 1) := by
  rw [tendsto_subtype_rng]
  have hsub : Tendsto (fun n : ℕ ↦ 1 / ((encodeTwoFiber f hf_cnt (φ n) : ℝ) + 2))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    let S : Set (TwoFiberIdx f) := {i | encodeTwoFiber f hf_cnt i ≤ M}
    have hS_fin : S.Finite := by
      refine Set.Finite.of_finite_image ?_ (encodeTwoFiber_injective f hf_cnt).injOn
      refine (Set.finite_Iic M).subset ?_
      rintro _ ⟨i, hi, rfl⟩
      exact hi
    have hbad_fin : {n | φ n ∈ S}.Finite := by
      have heq : {n | φ n ∈ S} = ⋃ i ∈ S, {n | φ n = i} := by
        ext n
        exact ⟨fun hn ↦ mem_iUnion.mpr ⟨φ n, mem_iUnion.mpr ⟨hn, rfl⟩⟩, fun hn ↦ by
          obtain ⟨i, hi⟩ := mem_iUnion.mp hn
          obtain ⟨hiS, rfl⟩ := mem_iUnion.mp hi
          exact hiS⟩
      rw [heq]
      exact hS_fin.biUnion fun i _ ↦ hφ i
    obtain ⟨N, hN⟩ := hbad_fin.bddAbove
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    have hn_not : φ n ∉ S := fun hmem ↦ by
      have hle := hN hmem
      omega
    have hgtM : M < encodeTwoFiber f hf_cnt (φ n) := Nat.lt_of_not_ge hn_not
    have hpos : (0 : ℝ) < (encodeTwoFiber f hf_cnt (φ n) : ℝ) + 2 := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos zero_lt_one hpos), div_lt_iff₀ hpos]
    have hM' : (M : ℝ) + 1 ≤ (encodeTwoFiber f hf_cnt (φ n) : ℝ) := by exact_mod_cast hgtM
    have h1 : 1 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
    nlinarith
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((encodeTwoFiber f hf_cnt (φ n) : ℝ) + 2))
      atTop (𝓝 ((1 : ℝ) - 0)) := tendsto_const_nhds.sub hsub
  simpa [rF] using h1

/-- Two-fiber indices for the standard Cantor map `cantorToUnitInterval`. -/
abbrev TwoFiberIdx0 : Type := TwoFiberIdx cantorToUnitInterval

/-- First fiber endpoint `a₀(j)` for `cantorToUnitInterval`. -/
noncomputable abbrev a0 (j : TwoFiberIdx0) : cantorSet :=
  fiberA cantorToUnitInterval j

/-- Second fiber endpoint `b₀(j)` for `cantorToUnitInterval`. -/
noncomputable abbrev b0 (j : TwoFiberIdx0) : cantorSet :=
  fiberB cantorToUnitInterval j

/-- Threshold height `r₀(j) ∈ (0, 1)` for `cantorToUnitInterval`. -/
noncomputable abbrev r0 (j : TwoFiberIdx0) : unitInterval :=
  rF cantorToUnitInterval cantorToUnitInterval_twoFibers_countable j

theorem a0_ne_cantorZero (j : TwoFiberIdx0) : a0 j ≠ cantorZero := by
  intro h
  have h0 : cantorToUnitInterval cantorZero = 0 := by
    have hm : cantorZero ∈ cantorToUnitInterval ⁻¹' {(0 : unitInterval)} := by
      rw [cantorToUnitInterval_preimage_zero]; rfl
    exact hm
  have hj0 : (j : unitInterval) = 0 := by
    dsimp [a0] at h
    rw [← f_fiberA cantorToUnitInterval j, h, h0]
  have h2 : (cantorToUnitInterval ⁻¹' {(0 : unitInterval)}).encard = 2 := by
    rw [← hj0]; exact j.2
  rw [cantorToUnitInterval_preimage_zero, encard_singleton] at h2
  norm_num at h2

theorem a0_ne_cantorOne (j : TwoFiberIdx0) : a0 j ≠ cantorOne := by
  intro h
  have h1 : cantorToUnitInterval cantorOne = 1 := by
    have hm : cantorOne ∈ cantorToUnitInterval ⁻¹' {(1 : unitInterval)} := by
      rw [cantorToUnitInterval_preimage_one]; rfl
    exact hm
  have hj1 : (j : unitInterval) = 1 := by
    dsimp [a0] at h
    rw [← f_fiberA cantorToUnitInterval j, h, h1]
  have h2 : (cantorToUnitInterval ⁻¹' {(1 : unitInterval)}).encard = 2 := by
    rw [← hj1]; exact j.2
  rw [cantorToUnitInterval_preimage_one, encard_singleton] at h2
  norm_num at h2

theorem b0_ne_cantorZero (j : TwoFiberIdx0) : b0 j ≠ cantorZero := by
  intro h
  have h0 : cantorToUnitInterval cantorZero = 0 := by
    have hm : cantorZero ∈ cantorToUnitInterval ⁻¹' {(0 : unitInterval)} := by
      rw [cantorToUnitInterval_preimage_zero]; rfl
    exact hm
  have hj0 : (j : unitInterval) = 0 := by
    dsimp [b0] at h
    rw [← f_fiberB cantorToUnitInterval j, h, h0]
  have h2 : (cantorToUnitInterval ⁻¹' {(0 : unitInterval)}).encard = 2 := by
    rw [← hj0]; exact j.2
  rw [cantorToUnitInterval_preimage_zero, encard_singleton] at h2
  norm_num at h2

theorem b0_ne_cantorOne (j : TwoFiberIdx0) : b0 j ≠ cantorOne := by
  intro h
  have h1 : cantorToUnitInterval cantorOne = 1 := by
    have hm : cantorOne ∈ cantorToUnitInterval ⁻¹' {(1 : unitInterval)} := by
      rw [cantorToUnitInterval_preimage_one]; rfl
    exact hm
  have hj1 : (j : unitInterval) = 1 := by
    dsimp [b0] at h
    rw [← f_fiberB cantorToUnitInterval j, h, h1]
  have h2 : (cantorToUnitInterval ⁻¹' {(1 : unitInterval)}).encard = 2 := by
    rw [← hj1]; exact j.2
  rw [cantorToUnitInterval_preimage_one, encard_singleton] at h2
  norm_num at h2

end TwoFiberData

section CompactSpaceW

/-- Step tag in `ω`: `none` corresponds to `0` (`I₁[1/2, 1]`), and `some j` corresponds to
a two-fiber index `j` of `cantorToUnitInterval` (`I_{b₀(j)}[r₀(j), 1]`). -/
abbrev StepTag : Type := Option TwoFiberIdx0

/-- The tree indexing set `Λ(f) = TwoFiberIdx f × List StepTag`. -/
abbrev LambdaIdx {T : Type*} (f : cantorSet → T) :=
  TwoFiberIdx f × List StepTag

instance instTopologicalSpaceLambdaIdx {T : Type*} (f : cantorSet → T) :
    TopologicalSpace (LambdaIdx f) := ⊥

instance instDiscreteTopologyLambdaIdx {T : Type*} (f : cantorSet → T) :
    DiscreteTopology (LambdaIdx f) := ⟨rfl⟩

/-- The disjoint sum `∐_{s ∈ Λ(f)} Z_s` before one-point compactification. -/
abbrev SigmaZ {T : Type*} (f : cantorSet → T) :=
  LambdaIdx f × QuotientZ

theorem countable_lambdaIdx {T : Type*} (f : cantorSet → T)
    (hf_cnt : {y : T | (f ⁻¹' {y}).encard = 2}.Countable) :
    Countable (LambdaIdx f) := by
  have : Countable (TwoFiberIdx f) := hf_cnt.to_subtype
  have : Countable TwoFiberIdx0 := cantorToUnitInterval_twoFibers_countable.to_subtype
  infer_instance

theorem secondCountableTopology_onePoint_sigmaZ {T : Type*} (f : cantorSet → T)
    (hf_cnt : {y : T | (f ⁻¹' {y}).encard = 2}.Countable) :
    SecondCountableTopology (OnePoint (SigmaZ f)) := by
  have : Countable (LambdaIdx f) := countable_lambdaIdx f hf_cnt
  let Bz := TopologicalSpace.countableBasis QuotientZ
  let B₁ : Set (Set (OnePoint (SigmaZ f))) :=
    ⋃ (s : LambdaIdx f) (B ∈ Bz), {((↑) : SigmaZ f → OnePoint (SigmaZ f)) '' ({s} ×ˢ B)}
  let B₂ : Set (Set (OnePoint (SigmaZ f))) :=
    range fun F : Finset (LambdaIdx f) ↦
      (((↑) : SigmaZ f → OnePoint (SigmaZ f)) '' ((F : Set (LambdaIdx f)) ×ˢ univ))ᶜ
  refine ⟨B₁ ∪ B₂, ?_, ?_⟩
  · refine Countable.union ?_ (countable_range _)
    refine countable_iUnion fun s ↦ ?_
    exact (TopologicalSpace.countable_countableBasis QuotientZ).biUnion fun _ _ ↦
      countable_singleton _
  · refine (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (α := OnePoint (SigmaZ f)) (s := B₁ ∪ B₂) ?_ ?_).eq_generateFrom
    · rintro U (hU₁ | ⟨F, rfl⟩)
      · simp only [B₁, mem_iUnion, mem_singleton_iff] at hU₁
        obtain ⟨s, B, hB, rfl⟩ := hU₁
        exact OnePoint.isOpen_image_coe.mpr
          ((isOpen_discrete ({s} : Set (LambdaIdx f))).prod
            ((TopologicalSpace.isBasis_countableBasis QuotientZ).isOpen hB))
      · refine OnePoint.isOpen_compl_image_coe.mpr ⟨?_, ?_⟩
        · exact (isClosed_discrete _).prod isClosed_univ
        · exact F.finite_toSet.isCompact.prod isCompact_univ
    · intro x U hxU hU
      by_cases hx_inf : x = OnePoint.infty
      · subst hx_inf
        obtain ⟨_, hK_comp⟩ := (OnePoint.isOpen_iff_of_mem hxU).mp hU
        let K : Set (SigmaZ f) := (((↑) : SigmaZ f → OnePoint (SigmaZ f)) ⁻¹' U)ᶜ
        have hFst_fin : (Prod.fst '' K).Finite :=
          isCompact_iff_finite.mp (hK_comp.image continuous_fst)
        let F : Finset (LambdaIdx f) := hFst_fin.toFinset
        let W₀ : Set (OnePoint (SigmaZ f)) :=
          (((↑) : SigmaZ f → OnePoint (SigmaZ f)) '' ((F : Set (LambdaIdx f)) ×ˢ univ))ᶜ
        refine ⟨W₀, Or.inr ⟨F, rfl⟩, OnePoint.infty_notMem_image_coe, ?_⟩
        intro y hyW
        induction y using OnePoint.rec with
        | infty => exact hxU
        | coe sz =>
          by_contra hnot
          have hszK : sz ∈ K := hnot
          have hfst : sz.1 ∈ (F : Set (LambdaIdx f)) := by
            rw [Finset.mem_coe, Finite.mem_toFinset]
            exact ⟨sz, hszK, rfl⟩
          exact hyW ⟨sz, ⟨hfst, trivial⟩, rfl⟩
      · obtain ⟨⟨s, z⟩, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hx_inf
        have hpre_open : IsOpen (((↑) : SigmaZ f → OnePoint (SigmaZ f)) ⁻¹' U) :=
          hU.preimage OnePoint.continuous_coe
        have hslice_open : IsOpen {z' : QuotientZ | ((s, z') : OnePoint (SigmaZ f)) ∈ U} :=
          hpre_open.preimage (Continuous.prodMk_right s)
        obtain ⟨B, hB_mem, hzB, hB_sub⟩ :=
          (TopologicalSpace.isBasis_countableBasis QuotientZ).isOpen_iff.mp
            hslice_open z hxU
        refine ⟨((↑) : SigmaZ f → OnePoint (SigmaZ f)) '' ({s} ×ˢ B),
          Or.inl ?_, ⟨(s, z), ⟨mem_singleton s, hzB⟩, rfl⟩, ?_⟩
        · simp only [B₁, mem_iUnion, mem_singleton_iff]
          exact ⟨s, B, hB_mem, rfl⟩
        · rintro _ ⟨⟨s', z'⟩, ⟨hs', hz'⟩, rfl⟩
          obtain rfl := mem_singleton_iff.mp hs'
          exact hB_sub hz'

/-- Disjoint union `Y_f ⊕ OnePoint (Λ(f) × Z)` prior to identifying `yTop f` with `∞`. -/
abbrev PreW {T : Type*} (f : cantorSet → T) :=
  QuotientY f ⊕ OnePoint (SigmaZ f)

/-- Equivalence relation identifying `Sum.inl (yTop f)` with `Sum.inr OnePoint.infty`. -/
def setoidW {T : Type*} (f : cantorSet → T) : Setoid (PreW f) where
  r x y := x = y ∨
    (x = Sum.inl (yTop f) ∧ y = Sum.inr OnePoint.infty) ∨
    (x = Sum.inr OnePoint.infty ∧ y = Sum.inl (yTop f))
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro x y (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      trans := by
        rintro x y z (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (rfl | ⟨h1, rfl⟩ | ⟨h2, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨h1, rfl⟩)
        · exact Or.inr (Or.inr ⟨h2, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · cases h1
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inl rfl
        · cases h2 }

theorem isClosed_relW {T : Type*} [TopologicalSpace T] [T2Space T] {f : cantorSet → T}
    (hf_cont : Continuous f) :
    IsClosed {pq : PreW f × PreW f | (setoidW f).r pq.1 pq.2} := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have : T2Space (QuotientY f) :=
    t2Space_quotient_of_isClosed_rel (setoidY f) (isClosed_relY hf_cont)
  have heq : {pq : PreW f × PreW f | (setoidW f).r pq.1 pq.2} =
      diagonal (PreW f) ∪
      {(Sum.inl (yTop f), Sum.inr OnePoint.infty)} ∪
      {(Sum.inr OnePoint.infty, Sum.inl (yTop f))} := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_union, diagonal, mem_singleton_iff, Prod.mk.injEq]
    exact or_assoc.symm
  rw [heq]
  exact (isClosed_diagonal.union isClosed_singleton).union isClosed_singleton

/-- The compact metrizable space `W` of Vejnar Section 3. -/
abbrev CompactW {T : Type*} (f : cantorSet → T) :=
  Quotient (setoidW f)

instance instCompactSpaceCompactW {T : Type*} (f : cantorSet → T) :
    CompactSpace (CompactW f) := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have : CompactSpace (QuotientY f) := Quotient.compactSpace
  exact Quotient.compactSpace

theorem t2Space_compactW {T : Type*} [TopologicalSpace T] [T2Space T] {f : cantorSet → T}
    (hf_cont : Continuous f) : T2Space (CompactW f) := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have : T2Space (QuotientY f) :=
    t2Space_quotient_of_isClosed_rel (setoidY f) (isClosed_relY hf_cont)
  exact t2Space_quotient_of_isClosed_rel (setoidW f) (isClosed_relW hf_cont)

theorem secondCountableTopology_compactW {T : Type*} [TopologicalSpace T] [T2Space T]
    {f : cantorSet → T} (hf_cont : Continuous f)
    (hf_cnt : {y : T | (f ⁻¹' {y}).encard = 2}.Countable) :
    SecondCountableTopology (CompactW f) := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have : T2Space (QuotientY f) :=
    t2Space_quotient_of_isClosed_rel (setoidY f) (isClosed_relY hf_cont)
  have : SecondCountableTopology (QuotientY f) :=
    secondCountableTopology_quotient_of_isClosed_rel (setoidY f) (isClosed_relY hf_cont)
  have : SecondCountableTopology (OnePoint (SigmaZ f)) :=
    secondCountableTopology_onePoint_sigmaZ f hf_cnt
  exact secondCountableTopology_quotient_of_isClosed_rel (setoidW f) (isClosed_relW hf_cont)

theorem metrizableSpace_compactW {T : Type*} [TopologicalSpace T] [T2Space T]
    {f : cantorSet → T} (hf_cont : Continuous f)
    (hf_cnt : {y : T | (f ⁻¹' {y}).encard = 2}.Countable) :
    MetrizableSpace (CompactW f) := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have : T2Space (QuotientY f) :=
    t2Space_quotient_of_isClosed_rel (setoidY f) (isClosed_relY hf_cont)
  have : SecondCountableTopology (QuotientY f) :=
    secondCountableTopology_quotient_of_isClosed_rel (setoidY f) (isClosed_relY hf_cont)
  have : SecondCountableTopology (OnePoint (SigmaZ f)) :=
    secondCountableTopology_onePoint_sigmaZ f hf_cnt
  exact metrizableSpace_quotient_of_isClosed_rel (setoidW f) (isClosed_relW hf_cont)

/-- The distinguished vertex `t ∈ W`. -/
noncomputable def wTop {T : Type*} (f : cantorSet → T) : CompactW f :=
  Quotient.mk (setoidW f) (Sum.inl (yTop f))

/-- Canonical inclusion `Y_f → W`. -/
def wInY {T : Type*} (f : cantorSet → T) (y : QuotientY f) : CompactW f :=
  Quotient.mk (setoidW f) (Sum.inl y)

/-- Canonical inclusion `Z_s → W` for `s ∈ Λ(f)`. -/
def wInZ {T : Type*} (f : cantorSet → T) (s : LambdaIdx f) (z : QuotientZ) : CompactW f :=
  Quotient.mk (setoidW f) (Sum.inr (OnePoint.some (s, z)))

theorem wInY_yTop {T : Type*} (f : cantorSet → T) : wInY f (yTop f) = wTop f := rfl

theorem wInY_injective {T : Type*} (f : cantorSet → T) :
    Function.Injective (wInY f) := by
  intro y₁ y₂ h
  have hr : (setoidW f).r (Sum.inl y₁) (Sum.inl y₂) := Quotient.exact h
  rcases hr with heq | ⟨_, h2⟩ | ⟨h1, _⟩
  · exact Sum.inl.inj heq
  · cases h2
  · cases h1

theorem wInZ_injective {T : Type*} (f : cantorSet → T) (s : LambdaIdx f) :
    Function.Injective (wInZ f s) := by
  intro z₁ z₂ h
  have hr : (setoidW f).r (Sum.inr (OnePoint.some (s, z₁))) (Sum.inr (OnePoint.some (s, z₂))) :=
    Quotient.exact h
  rcases hr with heq | ⟨h1, _⟩ | ⟨_, h2⟩
  · exact (Prod.mk.inj (OnePoint.some_eq_iff _ _ |>.mp (Sum.inr.inj heq))).2
  · cases h1
  · cases h2

theorem wInY_ne_wInZ {T : Type*} (f : cantorSet → T) (y : QuotientY f) (s : LambdaIdx f)
    (z : QuotientZ) : wInY f y ≠ wInZ f s z := by
  intro h
  have hr : (setoidW f).r (Sum.inl y) (Sum.inr (OnePoint.some (s, z))) := Quotient.exact h
  rcases hr with heq | ⟨_, h2⟩ | ⟨h1, _⟩
  · cases heq
  · have : (OnePoint.some (s, z) : OnePoint (SigmaZ f)) = OnePoint.infty := Sum.inr.inj h2
    exact OnePoint.coe_ne_infty _ this
  · cases h1

theorem wInZ_eq_iff {T : Type*} (f : cantorSet → T) {s₁ s₂ : LambdaIdx f} {z₁ z₂ : QuotientZ} :
    wInZ f s₁ z₁ = wInZ f s₂ z₂ ↔ s₁ = s₂ ∧ z₁ = z₂ := by
  constructor
  · intro h
    have hr : (setoidW f).r (Sum.inr (OnePoint.some (s₁, z₁))) (Sum.inr (OnePoint.some (s₂, z₂))) :=
      Quotient.exact h
    rcases hr with heq | ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Prod.mk.inj (OnePoint.some_eq_iff _ _ |>.mp (Sum.inr.inj heq))
    · cases h1
    · cases h2
  · rintro ⟨rfl, rfl⟩
    rfl

theorem continuous_wInY {T : Type*} (f : cantorSet → T) :
    Continuous (wInY f) :=
  continuous_quotient_mk'.comp continuous_inl

theorem continuous_wInZ {T : Type*} (f : cantorSet → T) (s : LambdaIdx f) :
    Continuous (wInZ f s) :=
  continuous_quotient_mk'.comp
    (continuous_inr.comp (OnePoint.continuous_coe.comp (Continuous.prodMk_right s)))

/-- A sequence `wInZ f (φ n) (z n)` whose index sequence `φ` visits each `s ∈ Λ(f)` only
finitely many times converges to `wTop f` in `CompactW f`. -/
theorem tendsto_wInZ_wTop {T : Type*} (f : cantorSet → T)
    {φ : ℕ → LambdaIdx f} (hφ : ∀ s, {n | φ n = s}.Finite) (z : ℕ → QuotientZ) :
    Tendsto (fun n ↦ wInZ f (φ n) (z n)) atTop (𝓝 (wTop f)) := by
  have htop_eq : wTop f = Quotient.mk (setoidW f) (Sum.inr OnePoint.infty) :=
    Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
  rw [htop_eq]
  have hcomp : (fun n ↦ Quotient.mk (setoidW f) (Sum.inr (OnePoint.some (φ n, z n)))) =
      (Quotient.mk (setoidW f) ∘ Sum.inr) ∘
        (fun n ↦ (OnePoint.some (φ n, z n) : OnePoint (SigmaZ f))) := rfl
  change Tendsto (fun n ↦ Quotient.mk (setoidW f) (Sum.inr (OnePoint.some (φ n, z n)))) atTop _
  rw [hcomp]
  refine (continuous_quotient_mk'.comp continuous_inr).continuousAt.tendsto.comp ?_
  have hcoc : Tendsto (fun n ↦ (φ n, z n)) atTop (coclosedCompact (SigmaZ f)) := by
    rw [hasBasis_coclosedCompact.tendsto_right_iff]
    rintro K ⟨_, hK_comp⟩
    have hfst_fin : (Prod.fst '' K).Finite :=
      isCompact_iff_finite.mp (hK_comp.image continuous_fst)
    have hbad_fin : {n | φ n ∈ Prod.fst '' K}.Finite := by
      have heq : {n | φ n ∈ Prod.fst '' K} = ⋃ s ∈ Prod.fst '' K, {n | φ n = s} := by
        ext n; simp
      rw [heq]
      exact hfst_fin.biUnion fun s _ ↦ hφ s
    obtain ⟨N, hN⟩ := hbad_fin.bddAbove
    rw [eventually_atTop]
    refine ⟨N + 1, fun n hn hmem ↦ ?_⟩
    have hle := hN ⟨(φ n, z n), hmem, rfl⟩
    omega
  exact OnePoint.tendsto_coe_infty.comp hcoc

end CompactSpaceW

end Papers.arxiv_2604_12517
