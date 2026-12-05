module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Krhac, Frederic P. Schuller,
   "High-resolution decomposition of canonical Hamiltonian systems", arXiv:2607.20740 (v1),
   https://arxiv.org/abs/2607.20740. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20740.LowResPortHamiltonian
public import Papers.arxiv_2607_20740.MultiIndex
public import Papers.arxiv_2607_20740.SolderedBundle
public import Papers.arxiv_2607_20740.SplitMerge

/-!
# High-Resolution Energy Storages, Curve Velocities, and Soldered Port Spaces

This module formalizes Sections 4.1–4.2 of Kaja Krhac and Frederic P. Schuller,
*High-resolution decomposition of canonical Hamiltonian systems* (`arXiv:2607.20740v1`):

1. **High-resolution energy storages (Section 4.1, `eqs. 608–641`)**:
   - Canonical Möbius decomposition `highResEnergyFunction` (`H_{i_1\dots i_r}`) of a Hamiltonian
     `H : T^*(Q_1 \times \dots \times Q_N) \to \mathbb{R}` relative to a zero-energy reference
     configuration `z_0 \in T^*Q_1 \times \dots \times T^*Q_N`.
   - Reconstruction `sum_highResEnergyFunction_eq` (`eq. 608`), lower-rank vanishing
     `highResEnergyFunction_eq_zero_of_eq` (condition (b)), single-factor normalization
     `highResEnergyFunction_singleton_zero` (condition (c)), and uniqueness
     `eq_highResEnergyFunction_of_conditions`.
   - Differential decomposition `hamiltonianDiff_eq_sum_pullback` (`eq. 634`) and induced
     high-resolution curves `highResCurve` (`eq. 640`).
2. **Velocity relations and total port space (Section 4.2, `eqs. 646–716`)**:
   - Factor decomposition `highResCurve_apply` (`eq. 646`), overlap agreement
     `highResCurve_overlap`, and velocity identities `subCurveVelocity_eq_mfderiv` (`eq. 672`),
     `singleCurveVelocity_eq_splitTangentPushforward` (`eq. 677`), and
     `subCurveVelocity_eq_merge` (`eq. 684`).
   - High-resolution port spaces `HighResPortFiber` (`P_{i_1\dots i_r}`, `eq. 623`) and the
     lexicographically soldered total port space `TotalHighResPortFiber` (`eq. 710`).

## Main declarations

- `Papers.«arxiv-2607.20740».TotalConfig`, `Papers.«arxiv-2607.20740».SplitPhaseSpace`,
  `Papers.«arxiv-2607.20740».SubPhaseSpace`, `Papers.«arxiv-2607.20740».embedSubPhase`.
- `Papers.«arxiv-2607.20740».highResEnergyFunction`,
  `Papers.«arxiv-2607.20740».sum_highResEnergyFunction_eq`,
  `Papers.«arxiv-2607.20740».highResEnergyFunction_eq_zero_of_eq`,
  `Papers.«arxiv-2607.20740».eq_highResEnergyFunction_of_conditions`,
  `Papers.«arxiv-2607.20740».hamiltonianDiff_eq_sum_pullback`.
- `Papers.«arxiv-2607.20740».highResCurve`,
  `Papers.«arxiv-2607.20740».sum_highResEnergy_along_curve`,
  `Papers.«arxiv-2607.20740».subCurveVelocity_eq_merge`.
- `Papers.«arxiv-2607.20740».HighResPortFiber`,
  `Papers.«arxiv-2607.20740».TotalHighResPortFiber`,
  `Papers.«arxiv-2607.20740».totalHighResPortFiberEquivSolder`.

## Source correspondence

- `main.tex`: Section 4.1 (`\label{Hdecomp}`, `\label{totalenergy}`,
  `\label{highresportspace}`, `\label{dHdecomp}`, `\label{xii_x}`) and Section 4.2
  (`\label{factorcurve}`, `\label{dxii_x}`, `\label{dotxii_x}`, `\label{dxrels}`, `\label{totalps}`,
  `\label{dxrelsf}`).
-/

@[expose] public section

noncomputable section

open Bundle Finset Manifold TauCeti
open scoped Manifold Topology ContDiff

namespace Papers.arxiv_2607_20740

section HighResCombinatorics

variable {N : ℕ} {E : Fin N → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
  {H : Fin N → Type*} [∀ n, TopologicalSpace (H n)]
  (I : ∀ n, ModelWithCorners ℝ (E n) (H n))
  (Q : Fin N → Type*) [∀ n, TopologicalSpace (Q n)] [∀ n, ChartedSpace (H n) (Q n)]

/-- Total configuration manifold `Q_1 \times \dots \times Q_N`. -/
abbrev TotalConfig : Type _ :=
  ∀ n : Fin N, Q n

/-- Product model with corners on `Q_1 \times \dots \times Q_N`. -/
abbrev totalConfigModel :=
  ModelWithCorners.pi I

theorem totalConfigModel_def :
    totalConfigModel I = ModelWithCorners.pi I :=
  rfl

/-- Split phase space `T^*Q_1 \times \dots \times T^*Q_N`. -/
abbrev SplitPhaseSpace : Type _ :=
  ∀ n : Fin N, CotangentBundle (I n) (Q n)

/-- Product model with corners on `T^*Q_1 \times \dots \times T^*Q_N`. -/
abbrev splitPhaseModel :=
  ModelWithCorners.pi fun n ↦ cotangentModel (I n)

/-- `$r$`-fold sub-phase-space `T^*Q_{i_1} \times \dots \times T^*Q_{i_r}` indexed by
`i \in \mathrm{MultiIndex}\ N\ r`. -/
abbrev SubPhaseSpace {r : ℕ} (i : MultiIndex N r) : Type _ :=
  ∀ a : Fin r, CotangentBundle (I (i.1 a)) (Q (i.1 a))

/-- Product model with corners on `T^*Q_{i_1} \times \dots \times T^*Q_{i_r}`. -/
abbrev subPhaseModel {r : ℕ} (i : MultiIndex N r) :=
  ModelWithCorners.pi fun a : Fin r ↦ cotangentModel (I (i.1 a))

/-! ### Section 4.1: High-resolution decomposition of energy storages (`eqs. 608–641`) -/

/-- Embed a point `w \in T^*Q_{i_1} \times \dots \times T^*Q_{i_r}` into
`T^*Q_1 \times \dots \times T^*Q_N` by filling coordinates outside `i` with a reference point
`z_0`. -/
def embedSubPhase (z₀ : SplitPhaseSpace I Q) {r : ℕ} (i : MultiIndex N r)
    (w : SubPhaseSpace I Q i) (n : Fin N) : CotangentBundle (I n) (Q n) :=
  if h : ∃ a : Fin r, i.1 a = n then h.choose_spec ▸ w h.choose else z₀ n

theorem embedSubPhase_def (z₀ : SplitPhaseSpace I Q) {r : ℕ} (i : MultiIndex N r)
    (w : SubPhaseSpace I Q i) (n : Fin N) :
    embedSubPhase I Q z₀ i w n =
      if h : ∃ a : Fin r, i.1 a = n then h.choose_spec ▸ w h.choose else z₀ n :=
  rfl

@[simp]
theorem embedSubPhase_apply_of_idx (z₀ : SplitPhaseSpace I Q) {r : ℕ} (i : MultiIndex N r)
    (w : SubPhaseSpace I Q i) (a : Fin r) :
    embedSubPhase I Q z₀ i w (i.1 a) = w a := by
  have hex : ∃ b : Fin r, i.1 b = i.1 a := ⟨a, rfl⟩
  have hrec : ∀ (b : Fin r) (hspec : i.1 b = i.1 a),
      (hspec ▸ w b : CotangentBundle (I (i.1 a)) (Q (i.1 a))) = w a := by
    intro b hspec
    have hba : b = a := i.2.injective hspec
    subst hba
    rfl
  dsimp only [embedSubPhase]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hrec hex.choose hex.choose_spec

@[simp]
theorem embedSubPhase_apply_of_notMem (z₀ : SplitPhaseSpace I Q) {r : ℕ} (i : MultiIndex N r)
    (w : SubPhaseSpace I Q i) {n : Fin N} (hn : n ∉ i.toFinset) :
    embedSubPhase I Q z₀ i w n = z₀ n := by
  have hnex : ¬ ∃ a : Fin r, i.1 a = n := by
    rintro ⟨a, ha⟩
    exact hn ((i.mem_toFinset n).mpr ⟨a, ha⟩)
  dsimp only [embedSubPhase]
  exact dite_eq_right_of_eq_false (eq_false hnex)

theorem restrictTuple_embedSubPhase_pointSplit (z₀ z : SplitPhaseSpace I Q) {r : ℕ}
    (i : MultiIndex N r) {J : Finset (Fin N)} (hJi : J ⊆ i.toFinset) :
    restrictTuple J (embedSubPhase I Q z₀ i
      (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) i z)) z₀ =
      restrictTuple J z z₀ := by
  funext n
  by_cases hn : n ∈ J
  · rw [restrictTuple_of_mem hn, restrictTuple_of_mem hn]
    rcases (i.mem_toFinset n).mp (hJi hn) with ⟨a, rfl⟩
    rw [embedSubPhase_apply_of_idx]
    rfl
  · rw [restrictTuple_of_notMem hn, restrictTuple_of_notMem hn]

/-- **High-resolution energy function `H_{i_1\dots i_r}`** (`eq. 608`, conditions (a)–(c)):
constructed via finite-set Möbius inclusion-exclusion on the pulled-back Hamiltonian
`H \circ M^{Q\times}` relative to the reference point `z_0`. -/
def highResEnergyFunction (z₀ : SplitPhaseSpace I Q)
    (Ham : CotangentBundle (totalConfigModel I) (TotalConfig Q) → ℝ)
    {r : ℕ} (i : MultiIndex N r) (w : SubPhaseSpace I Q i) : ℝ :=
  ∑ J ∈ i.toFinset.powerset.filter Finset.Nonempty,
    (-1 : ℤ) ^ (r - J.card) •
      Ham (cotangentBundleMerge I Q (restrictTuple J (embedSubPhase I Q z₀ i w) z₀))

theorem highResEnergyFunction_def (z₀ : SplitPhaseSpace I Q)
    (Ham : CotangentBundle (totalConfigModel I) (TotalConfig Q) → ℝ)
    {r : ℕ} (i : MultiIndex N r) (w : SubPhaseSpace I Q i) :
    highResEnergyFunction I Q z₀ Ham i w =
      ∑ J ∈ i.toFinset.powerset.filter Finset.Nonempty,
        (-1 : ℤ) ^ (r - J.card) •
          Ham (cotangentBundleMerge I Q (restrictTuple J (embedSubPhase I Q z₀ i w) z₀)) :=
  rfl

/-- On the split image `s^{T^*Q}_{i_1\dots i_r}(z)`, `H_{i_1\dots i_r}` coincides with the
Möbius component of `S \mapsto H(M^{Q\times}(\mathrm{restrictTuple}\ S\ z\ z_0))`. -/
theorem highResEnergyFunction_pointSplit_eq_mobiusComponent (z₀ z : SplitPhaseSpace I Q)
    (Ham : CotangentBundle (totalConfigModel I) (TotalConfig Q) → ℝ)
    {r : ℕ} (i : MultiIndex N r) :
    highResEnergyFunction I Q z₀ Ham i
        (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) i z) =
      mobiusComponent
        (fun S ↦ Ham (cotangentBundleMerge I Q (restrictTuple S z z₀))) i.toFinset := by
  dsimp only [highResEnergyFunction]
  rw [mobiusComponent_def, i.card_toFinset]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  have hJi : J ⊆ i.toFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
  rw [restrictTuple_embedSubPhase_pointSplit I Q z₀ z i hJi]

/-- **Hamiltonian decomposition (`eq. 608`, condition (a))**:
`H = \sum_{i \in \mathcal{I}} H_{i_1\dots i_r} \circ s^{T^*Q}_{i_1\dots i_r} \circ S^{Q\times}`
whenever `H(M^{Q\times}(z_0)) = 0` (condition (c)). -/
theorem sum_highResEnergyFunction_eq (z₀ : SplitPhaseSpace I Q)
    (Ham : CotangentBundle (totalConfigModel I) (TotalConfig Q) → ℝ)
    (hH0 : Ham (cotangentBundleMerge I Q z₀) = 0)
    (z : CotangentBundle (totalConfigModel I) (TotalConfig Q)) :
    (∑ α : TotalMultiIndex N,
      highResEnergyFunction I Q z₀ Ham α.2
        (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 (cotangentBundleSplit I Q z))) =
      Ham z := by
  set w := cotangentBundleSplit I Q z
  let Φ : Finset (Fin N) → ℝ := fun S ↦ Ham (cotangentBundleMerge I Q (restrictTuple S w z₀))
  have hΦ0 : Φ ∅ = 0 := by
    dsimp only [Φ]
    rw [restrictTuple_empty]
    exact hH0
  have h1 : (∑ α : TotalMultiIndex N,
      highResEnergyFunction I Q z₀ Ham α.2
        (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 w)) =
      ∑ α : TotalMultiIndex N, mobiusComponent Φ α.2.toFinset :=
    Finset.sum_congr rfl fun α _ ↦
      highResEnergyFunction_pointSplit_eq_mobiusComponent I Q z₀ w Ham α.2
  rw [h1]
  have h2 : (∑ α : TotalMultiIndex N, mobiusComponent Φ α.2.toFinset) =
      ∑ S ∈ Finset.univ.powerset.filter Finset.Nonempty, mobiusComponent Φ S := by
    refine Finset.sum_bij (fun α _ ↦ α.2.toFinset) ?_ ?_ ?_ ?_
    · intro α _
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        (totalMultiIndexEquivNonemptyFinset N α).2⟩
    · intro α₁ _ α₂ _ heq
      exact (totalMultiIndexEquivNonemptyFinset N).injective (Subtype.ext heq)
    · intro S hS
      obtain ⟨_, hSne⟩ := Finset.mem_filter.mp hS
      refine ⟨(totalMultiIndexEquivNonemptyFinset N).symm ⟨S, hSne⟩, Finset.mem_univ _, ?_⟩
      exact congrArg Subtype.val ((totalMultiIndexEquivNonemptyFinset N).apply_symm_apply ⟨S, hSne⟩)
    · intro _ _
      rfl
  rw [h2, sum_mobiusComponent_eq Φ hΦ0 Finset.univ]
  dsimp only [Φ]
  rw [restrictTuple_univ, cotangentBundleMerge_cotangentBundleSplit]

/-- **Lower-rank exclusion (`condition (b)` & `condition (c)`)**: if `H(M^{Q\times}(z_0)) = 0` and
`w` coincides with the reference configuration `z_0` in at least one slot `a : Fin r`, then
`H_{i_1\dots i_r}(w) = 0`. In particular (`r = 1`), `H_n(z_{0,n}) = 0`. -/
theorem highResEnergyFunction_eq_zero_of_eq (z₀ : SplitPhaseSpace I Q)
    (Ham : CotangentBundle (totalConfigModel I) (TotalConfig Q) → ℝ)
    (hH0 : Ham (cotangentBundleMerge I Q z₀) = 0)
    {r : ℕ} (i : MultiIndex N r) (w : SubPhaseSpace I Q i)
    {a : Fin r} (ha : w a = z₀ (i.1 a)) :
    highResEnergyFunction I Q z₀ Ham i w = 0 := by
  have h1 : highResEnergyFunction I Q z₀ Ham i w =
      mobiusComponent (fun S ↦ Ham (cotangentBundleMerge I Q
        (restrictTuple S (embedSubPhase I Q z₀ i w) z₀))) i.toFinset := by
    dsimp only [highResEnergyFunction]
    rw [mobiusComponent_def, i.card_toFinset]
  rw [h1]
  refine mobiusComponent_eq_zero_of_eq (fun z' ↦ Ham (cotangentBundleMerge I Q z'))
    (embedSubPhase I Q z₀ i w) z₀ hH0 i.toFinset ((i.mem_toFinset _).mpr ⟨a, rfl⟩) ?_
  rw [embedSubPhase_apply_of_idx, ha]

/-- Single-factor normalization (`condition (c)`): `H_n(z_{0,n}) = 0`. -/
theorem highResEnergyFunction_singleton_zero [NeZero N] (z₀ : SplitPhaseSpace I Q)
    (Ham : CotangentBundle (totalConfigModel I) (TotalConfig Q) → ℝ)
    (hH0 : Ham (cotangentBundleMerge I Q z₀) = 0) (n : Fin N) :
    highResEnergyFunction I Q z₀ Ham (singletonMultiIndex n).2
        (fun _ : Fin 1 ↦ z₀ n) = 0 :=
  highResEnergyFunction_eq_zero_of_eq I Q z₀ Ham hH0 (singletonMultiIndex n).2
    (fun _ : Fin 1 ↦ z₀ n) (a := ⟨0, Nat.zero_lt_one⟩) rfl

/-- **Uniqueness of the high-resolution energy functions (`conditions (a)–(c)`)**: any family of
functions `G_{i_1\dots i_r}` that sums to `H` along `s^{T^*Q}_{i_1\dots i_r} \circ S^{Q\times}` and
vanishes whenever any argument equals `z_{0, i_a}` coincides identically with
`highResEnergyFunction`. -/
theorem eq_highResEnergyFunction_of_conditions (z₀ : SplitPhaseSpace I Q)
    (Ham : CotangentBundle (totalConfigModel I) (TotalConfig Q) → ℝ)
    (hH0 : Ham (cotangentBundleMerge I Q z₀) = 0)
    (G : ∀ {r : ℕ} (i : MultiIndex N r), SubPhaseSpace I Q i → ℝ)
    (hsum : ∀ z : CotangentBundle (totalConfigModel I) (TotalConfig Q),
      (∑ α : TotalMultiIndex N,
        G α.2 (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 (cotangentBundleSplit I Q z))) =
        Ham z)
    (hzero : ∀ {r : ℕ} (i : MultiIndex N r) (w : SubPhaseSpace I Q i) (a : Fin r),
      w a = z₀ (i.1 a) → G i w = 0)
    {r : ℕ} (hr : 0 < r) (i : MultiIndex N r) (w : SubPhaseSpace I Q i) :
    G i w = highResEnergyFunction I Q z₀ Ham i w := by
  let zFull := embedSubPhase I Q z₀ i w
  have hw_eq : pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) i zFull = w := by
    funext a
    exact embedSubPhase_apply_of_idx I Q z₀ i w a
  rw [← hw_eq, highResEnergyFunction_pointSplit_eq_mobiusComponent I Q z₀ zFull Ham i]
  let gSet : Finset (Fin N) → ℝ := fun S ↦
    if hS : S.Nonempty then
      G ((totalMultiIndexEquivNonemptyFinset N).symm ⟨S, hS⟩).2
        (pointSplit (fun n ↦ CotangentBundle (I n) (Q n))
          ((totalMultiIndexEquivNonemptyFinset N).symm ⟨S, hS⟩).2 zFull)
    else 0
  have hrN : r ≤ N := by
    rw [← i.card_toFinset]
    exact le_trans (Finset.card_le_univ _) (by simp)
  have hg_i : gSet i.toFinset =
      G i (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) i zFull) := by
    have hne : i.toFinset.Nonempty := by
      rw [← Finset.card_pos, i.card_toFinset]
      exact hr
    dsimp only [gSet]
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    have hα : (totalMultiIndexEquivNonemptyFinset N).symm ⟨i.toFinset, hne⟩ =
        ⟨⟨r, Nat.succ_le_of_lt hr, hrN⟩, i⟩ := by
      apply (totalMultiIndexEquivNonemptyFinset N).injective
      rw [(totalMultiIndexEquivNonemptyFinset N).apply_symm_apply]
      rfl
    rw [hα]
  rw [← hg_i]
  have hΦ0 :
      (fun S ↦ Ham (cotangentBundleMerge I Q (restrictTuple S zFull z₀))) ∅ = 0 := by
    dsimp only
    rw [restrictTuple_empty]
    exact hH0
  refine eq_mobiusComponent_of_sum_eq hΦ0
    (fun S ↦ ?_) (by rw [← Finset.card_pos, i.card_toFinset]; exact hr)
  have h1 : (∑ T ∈ S.powerset.filter Finset.Nonempty, gSet T) =
      ∑ α ∈ Finset.univ.filter (fun α : TotalMultiIndex N ↦ α.2.toFinset ⊆ S),
        G α.2 (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 zFull) := by
    refine Finset.sum_bij'
      (fun T (hT : T ∈ S.powerset.filter Finset.Nonempty) ↦
        (totalMultiIndexEquivNonemptyFinset N).symm ⟨T, (Finset.mem_filter.mp hT).2⟩)
      (fun α _ ↦ α.2.toFinset) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      obtain ⟨hTS, hTne⟩ := Finset.mem_filter.mp hT
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have heq :
          ((totalMultiIndexEquivNonemptyFinset N).symm ⟨T, hTne⟩).2.toFinset = T :=
        congrArg Subtype.val
          ((totalMultiIndexEquivNonemptyFinset N).apply_symm_apply ⟨T, hTne⟩)
      rw [heq]
      exact Finset.mem_powerset.mp hTS
    · intro α hα
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.mem_filter.mp hα).2,
          (totalMultiIndexEquivNonemptyFinset N α).2⟩
    · intro T hT
      exact congrArg Subtype.val
        ((totalMultiIndexEquivNonemptyFinset N).apply_symm_apply
          ⟨T, (Finset.mem_filter.mp hT).2⟩)
    · intro α _
      exact (totalMultiIndexEquivNonemptyFinset N).symm_apply_apply α
    · intro T hT
      have hTne := (Finset.mem_filter.mp hT).2
      dsimp only [gSet]
      exact dite_eq_left_of_eq_true (eq_true hTne)
  have h2 :
      (∑ α ∈ Finset.univ.filter (fun α : TotalMultiIndex N ↦ α.2.toFinset ⊆ S),
        G α.2 (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 zFull)) =
      ∑ α : TotalMultiIndex N,
        G α.2 (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2
          (restrictTuple S zFull z₀)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hαS : α.2.toFinset ⊆ S
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hαS h]
      congr 1
      funext a
      rw [pointSplit_apply, pointSplit_apply,
        restrictTuple_of_mem (hαS ((α.2.mem_toFinset _).mpr ⟨a, rfl⟩))]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hαS]
      obtain ⟨n, hnα, hnS⟩ := Finset.not_subset.mp hαS
      obtain ⟨a, rfl⟩ := (α.2.mem_toFinset n).mp hnα
      symm
      refine hzero α.2 _ a ?_
      rw [pointSplit_apply]
      exact restrictTuple_of_notMem hnS
  rw [h1, h2]
  have h3 := hsum (cotangentBundleMerge I Q (restrictTuple S zFull z₀))
  rw [cotangentBundleSplit_cotangentBundleMerge] at h3
  exact h3

/-- **Induced high-resolution curve `x_{i_1\dots i_r}`** (`eq. 640`):
`x_{i_1\dots i_r} := s^{T^*Q}_{i_1\dots i_r} \circ S^{Q\times} \circ x`. -/
def highResCurve (x : ℝ → CotangentBundle (totalConfigModel I) (TotalConfig Q))
    {r : ℕ} (i : MultiIndex N r) (t : ℝ) : SubPhaseSpace I Q i :=
  pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) i (cotangentBundleSplit I Q (x t))

/-- **Total energy conservation across resolutions (`eq. 616`, condition (d))**:
`H(x(t)) = \sum_{i \in \mathcal{I}} H_{i_1\dots i_r}(x_{i_1\dots i_r}(t))`. -/
theorem sum_highResEnergy_along_curve (z₀ : SplitPhaseSpace I Q)
    (Ham : CotangentBundle (totalConfigModel I) (TotalConfig Q) → ℝ)
    (hH0 : Ham (cotangentBundleMerge I Q z₀) = 0)
    (x : ℝ → CotangentBundle (totalConfigModel I) (TotalConfig Q)) (t : ℝ) :
    (∑ α : TotalMultiIndex N,
      highResEnergyFunction I Q z₀ Ham α.2 (highResCurve I Q x α.2 t)) =
      Ham (x t) :=
  sum_highResEnergyFunction_eq I Q z₀ Ham hH0 (x t)

/-! ### Section 4.2: Velocity relations and total port space (`eqs. 646–716`) -/

/-- **Factor curve decomposition (`eq. 646`)**:
`x_{i_1\dots i_r}(t) = (x_{i_1}(t), \dots, x_{i_r}(t))`
where `x_n(t) = (S^{Q\times}(x(t)))_n`. -/
@[simp]
theorem highResCurve_apply (x : ℝ → CotangentBundle (totalConfigModel I) (TotalConfig Q))
    {r : ℕ} (i : MultiIndex N r) (t : ℝ) (a : Fin r) :
    highResCurve I Q x i t a = cotangentBundleSplit I Q (x t) (i.1 a) :=
  rfl

/-- **Overlap consistency (`eq. 667`)**: for `(a, b) \in L_{i, j}`,
`x_{i_1\dots i_r}(t)_a = x_{j_1\dots j_s}(t)_b`. -/
theorem highResCurve_overlap (x : ℝ → CotangentBundle (totalConfigModel I) (TotalConfig Q))
    {r s : ℕ} (i : MultiIndex N r) (j : MultiIndex N s)
    {q : Fin r × Fin s} (hq : q ∈ locationsSet i j) (t : ℝ) :
    highResCurve I Q x i t q.1 =
      ((mem_locationsSet i j q).mp hq) ▸ highResCurve I Q x j t q.2 := by
  have hij : i.1 q.1 = j.1 q.2 := (mem_locationsSet i j q).mp hq
  have h1 : ∀ (m : Fin N) (hm : m = j.1 q.2),
      HEq (hm ▸ highResCurve I Q x j t q.2) (highResCurve I Q x j t q.2) := by
    rintro _ rfl
    exact HEq.rfl
  have h2 : HEq (highResCurve I Q x i t q.1) (highResCurve I Q x j t q.2) := by
    dsimp only [highResCurve]
    rw [pointSplit_apply, pointSplit_apply, hij]
  exact eq_of_heq (h2.trans (h1 (i.1 q.1) hij).symm)

end HighResCombinatorics

section HighResSmooth

variable {N : ℕ} {E : Fin N → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
  {H : Fin N → Type*} [∀ n, TopologicalSpace (H n)]
  (I : ∀ n, ModelWithCorners ℝ (E n) (H n))
  (Q : Fin N → Type*) [∀ n, TopologicalSpace (Q n)] [∀ n, ChartedSpace (H n) (Q n)]
  [∀ n, IsManifold (I n) ∞ (Q n)]

/-- Velocity
`\dot x_{i_1\dots i_r}(t) \in T_{x_{i_1\dots i_r}(t)}(T^*Q_{i_1}\times\dots\times T^*Q_{i_r})`. -/
def subCurveVelocity (x : ℝ → CotangentBundle (totalConfigModel I) (TotalConfig Q))
    {r : ℕ} (i : MultiIndex N r) (t : ℝ) :
    TangentSpace (subPhaseModel I i) (highResCurve I Q x i t) :=
  mfderiv 𝓘(ℝ) (subPhaseModel I i) (highResCurve I Q x i) t ((1 : ℝ) : TangentSpace 𝓘(ℝ) t)

/-- Velocity `\dot x_n(t) \in T_{x_n(t)}(T^*Q_n)` of the `$n$`-th single-factor curve. -/
def singleCurveVelocity (x : ℝ → CotangentBundle (totalConfigModel I) (TotalConfig Q))
    (n : Fin N) (t : ℝ) :
    TangentSpace (cotangentModel (I n)) (cotangentBundleSplit I Q (x t) n) :=
  mfderiv 𝓘(ℝ) (cotangentModel (I n)) (fun s ↦ cotangentBundleSplit I Q (x s) n) t
    ((1 : ℝ) : TangentSpace 𝓘(ℝ) t)

/-- Fiber of the high-resolution port space
`P_{i_1\dots i_r} =`
`T^*(T^*Q_{i_1}\times\dots\times T^*Q_{i_r}) \oplus T(T^*Q_{i_1}\times\dots\times T^*Q_{i_r})`
over `w \in T^*Q_{i_1}\times\dots\times T^*Q_{i_r}` (`eq. 623`). -/
def HighResPortFiber {r : ℕ} (i : MultiIndex N r) (w : SubPhaseSpace I Q i) : Type _ :=
  (TangentSpace (subPhaseModel I i) w →L[ℝ] ℝ) × TangentSpace (subPhaseModel I i) w

instance instAddCommGroupHighResPortFiber {r : ℕ} (i : MultiIndex N r) (w : SubPhaseSpace I Q i) :
    AddCommGroup (HighResPortFiber I Q i w) :=
  Prod.instAddCommGroup

instance instModuleHighResPortFiber {r : ℕ} (i : MultiIndex N r) (w : SubPhaseSpace I Q i) :
    Module ℝ (HighResPortFiber I Q i w) :=
  Prod.instModule

/-- Fiber over `z \in T^*Q_1 \times \dots \times T^*Q_N` of the lexicographically soldered
total high-resolution port space `\bigsolder^{\mathrm{lex}}_{i \in \mathcal{I}} P_{i_1\dots i_r}`
(`eq. 710`). -/
def TotalHighResPortFiber (z : SplitPhaseSpace I Q) : Type _ :=
  ∀ α : TotalMultiIndex N,
    HighResPortFiber I Q α.2 (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 z)

instance instAddCommGroupTotalHighResPortFiber (z : SplitPhaseSpace I Q) :
    AddCommGroup (TotalHighResPortFiber I Q z) :=
  Pi.addCommGroup

instance instModuleTotalHighResPortFiber (z : SplitPhaseSpace I Q) :
    Module ℝ (TotalHighResPortFiber I Q z) :=
  Pi.module _ _ _

@[simp]
theorem TotalHighResPortFiber.add_apply {z : SplitPhaseSpace I Q}
    (p q : TotalHighResPortFiber I Q z) (α : TotalMultiIndex N) :
    (p + q) α = p α + q α :=
  rfl

@[simp]
theorem TotalHighResPortFiber.smul_apply {z : SplitPhaseSpace I Q}
    (c : ℝ) (p : TotalHighResPortFiber I Q z) (α : TotalMultiIndex N) :
    (c • p) α = c • p α :=
  rfl

@[simp]
theorem TotalHighResPortFiber.zero_apply {z : SplitPhaseSpace I Q}
    (α : TotalMultiIndex N) :
    (0 : TotalHighResPortFiber I Q z) α = 0 :=
  rfl

/-- Identification of `TotalHighResPortFiber I Q z` with the fiber over `z` of the
`TotalSolderedBundle` of the high-resolution port projections. -/
def totalHighResPortFiberEquivSolder [NeZero N] (z : SplitPhaseSpace I Q) :
    { w : TotalSolderedBundle
        (U := fun n ↦ CotangentBundle (I n) (Q n))
        (P := fun α : TotalMultiIndex N ↦
          Σ v : SubPhaseSpace I Q α.2, HighResPortFiber I Q α.2 v)
        (fun _ p ↦ p.1) //
      ∀ n : Fin N,
        (w.1 (singletonMultiIndex n)).1 ⟨0, Nat.zero_lt_one⟩ = z n } ≃
      TotalHighResPortFiber I Q z where
  toFun w α :=
    have hproj : (w.val.1 α).1 =
        pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 z := by
      funext k
      have hcomp := w.1.2 α (singletonMultiIndex (α.2.1 k)) (k, ⟨0, Nat.zero_lt_one⟩)
        ((mem_locationsSet α.2 (singletonMultiIndex (α.2.1 k)).2
          (k, ⟨0, Nat.zero_lt_one⟩)).mpr rfl)
      exact hcomp.trans (w.2 (α.2.1 k))
    hproj ▸ (w.val.1 α).2
  invFun p :=
    ⟨⟨fun α ↦ ⟨pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 z, p α⟩,
      fun α₁ α₂ q hq ↦ by
        have hij : α₁.2.1 q.1 = α₂.2.1 q.2 := (mem_locationsSet α₁.2 α₂.2 q).mp hq
        have h1 : ∀ (m : Fin N) (hm : m = α₂.2.1 q.2),
            HEq (hm ▸ pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α₂.2 z q.2)
              (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α₂.2 z q.2) := by
          rintro _ rfl
          exact HEq.rfl
        have h2 : HEq (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α₁.2 z q.1)
            (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α₂.2 z q.2) := by
          rw [pointSplit_apply, pointSplit_apply, hij]
        exact eq_of_heq (h2.trans (h1 (α₁.2.1 q.1) hij).symm)⟩,
     fun _ ↦ rfl⟩
  left_inv w := by
    apply Subtype.ext
    apply TotalSolderedBundle.ext
    intro α
    have hproj : (w.val.1 α).1 =
        pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 z := by
      funext k
      have hcomp := w.1.2 α (singletonMultiIndex (α.2.1 k)) (k, ⟨0, Nat.zero_lt_one⟩)
        ((mem_locationsSet α.2 (singletonMultiIndex (α.2.1 k)).2
          (k, ⟨0, Nat.zero_lt_one⟩)).mpr rfl)
      exact hcomp.trans (w.2 (α.2.1 k))
    have hsigma : ∀ (v : SubPhaseSpace I Q α.2) (p : HighResPortFiber I Q α.2 v)
        (hv : v = pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 z),
        (⟨pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 z, hv ▸ p⟩ :
          Σ u : SubPhaseSpace I Q α.2, HighResPortFiber I Q α.2 u) = ⟨v, p⟩ := by
      rintro _ _ rfl
      rfl
    exact hsigma (w.val.1 α).1 (w.val.1 α).2 hproj
  right_inv _ := rfl

/-- **Differential decomposition (`eq. 634`)**:
`dH_z = \sum_{i \in \mathcal{I}} (s^{T^*Q}_{i_1\dots i_r} \circ S^{Q\times})^* (dH_{i_1\dots i_r})`
when `H` vanishes at `M^{Q\times}(z_0)` and each `H_{i_1\dots i_r}` is differentiable. -/
theorem hamiltonianDiff_eq_sum_pullback (z₀ : SplitPhaseSpace I Q)
    (Ham : CotangentBundle (totalConfigModel I) (TotalConfig Q) → ℝ)
    (hH0 : Ham (cotangentBundleMerge I Q z₀) = 0)
    (z : CotangentBundle (totalConfigModel I) (TotalConfig Q))
    (hdiff : ∀ α : TotalMultiIndex N,
      MDifferentiableAt (subPhaseModel I α.2) 𝓘(ℝ)
        (highResEnergyFunction I Q z₀ Ham α.2)
        (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 (cotangentBundleSplit I Q z))) :
    hamiltonianDiff (totalConfigModel I) (TotalConfig Q) Ham z =
      ∑ α : TotalMultiIndex N,
        (mvfderiv (subPhaseModel I α.2) (highResEnergyFunction I Q z₀ Ham α.2)
            (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2
              (cotangentBundleSplit I Q z))) ∘L
          mfderiv (cotangentModel (totalConfigModel I)) (subPhaseModel I α.2)
            (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 ∘
              cotangentBundleSplit I Q) z := by
  have hcomp_diff : ∀ α : TotalMultiIndex N,
      MDifferentiableAt (cotangentModel (totalConfigModel I)) (subPhaseModel I α.2)
        (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 ∘ cotangentBundleSplit I Q) z :=
    fun α ↦
      ((contMDiff_pointSplit (fun m ↦ cotangentModel (I m))
          (fun m ↦ CotangentBundle (I m) (Q m)) α.2 (k := ∞)).comp
        (contMDiff_cotangentBundleSplit I Q)).mdifferentiable (by simp) z
  have hterm : ∀ α : TotalMultiIndex N,
      HasMFDerivAt (cotangentModel (totalConfigModel I)) 𝓘(ℝ)
        (fun z' ↦ highResEnergyFunction I Q z₀ Ham α.2
          (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 (cotangentBundleSplit I Q z'))) z
        ((mvfderiv (subPhaseModel I α.2) (highResEnergyFunction I Q z₀ Ham α.2)
            (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2
              (cotangentBundleSplit I Q z))) ∘L
          mfderiv (cotangentModel (totalConfigModel I)) (subPhaseModel I α.2)
            (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 ∘
              cotangentBundleSplit I Q) z) := by
    intro α
    have hd1 : HasMFDerivAt (subPhaseModel I α.2) 𝓘(ℝ)
        (highResEnergyFunction I Q z₀ Ham α.2)
        ((pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 ∘ cotangentBundleSplit I Q) z)
        (mvfderiv (subPhaseModel I α.2) (highResEnergyFunction I Q z₀ Ham α.2)
          (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 (cotangentBundleSplit I Q z))) :=
      (hdiff α).hasMFDerivAt
    exact hd1.comp z (hcomp_diff α).hasMFDerivAt
  have hsum := HasMFDerivAt.sum (t := Finset.univ) fun α _ ↦ hterm α
  have hHam_deriv :
      HasMFDerivAt (cotangentModel (totalConfigModel I)) 𝓘(ℝ) Ham z
        (∑ α : TotalMultiIndex N,
          (mvfderiv (subPhaseModel I α.2) (highResEnergyFunction I Q z₀ Ham α.2)
              (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2
                (cotangentBundleSplit I Q z))) ∘L
            mfderiv (cotangentModel (totalConfigModel I)) (subPhaseModel I α.2)
              (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) α.2 ∘
                cotangentBundleSplit I Q) z) := by
    refine hsum.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext fun z' ↦ ?_))
    rw [Finset.sum_apply]
    exact (sum_highResEnergyFunction_eq I Q z₀ Ham hH0 z').symm
  exact hHam_deriv.mfderiv

/-- **Velocity push-forward along `s^{T^*Q}_{i_1\dots i_r} \circ S^{Q\times}` (`eq. 672`)**:
`\dot x_{i_1\dots i_r}(t) = (s^{T^*Q}_{i_1\dots i_r} \circ S^{Q\times})_*(\dot x(t))`. -/
theorem subCurveVelocity_eq_mfderiv
    {x : ℝ → CotangentBundle (totalConfigModel I) (TotalConfig Q)} {t : ℝ}
    (hx : MDifferentiableAt 𝓘(ℝ) (cotangentModel (totalConfigModel I)) x t)
    {r : ℕ} (i : MultiIndex N r) :
    subCurveVelocity I Q x i t =
      mfderiv (cotangentModel (totalConfigModel I)) (subPhaseModel I i)
        (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) i ∘ cotangentBundleSplit I Q)
        (x t) (curveVelocity (totalConfigModel I) (TotalConfig Q) x t) := by
  have hg : MDifferentiableAt (cotangentModel (totalConfigModel I)) (subPhaseModel I i)
      (pointSplit (fun n ↦ CotangentBundle (I n) (Q n)) i ∘ cotangentBundleSplit I Q) (x t) :=
    ((contMDiff_pointSplit (fun m ↦ cotangentModel (I m))
        (fun m ↦ CotangentBundle (I m) (Q m)) i (k := ∞)).comp
      (contMDiff_cotangentBundleSplit I Q)).mdifferentiable (by simp) (x t)
  exact mfderiv_comp_apply t hg hx ((1 : ℝ) : TangentSpace 𝓘(ℝ) t)

/-- **Single-factor velocity splitting (`eq. 677`)**:
`\dot x_n(t) = (S^{T^*Q\times}(S^{Q\times}_* \dot x(t)))_n`. -/
theorem singleCurveVelocity_eq_splitTangentPushforward
    {x : ℝ → CotangentBundle (totalConfigModel I) (TotalConfig Q)} {t : ℝ}
    (hx : MDifferentiableAt 𝓘(ℝ) (cotangentModel (totalConfigModel I)) x t) (n : Fin N) :
    singleCurveVelocity I Q x n t =
      splitTangentPushforward (fun m ↦ cotangentModel (I m))
        (fun m ↦ CotangentBundle (I m) (Q m)) (cotangentBundleSplit I Q (x t))
        (mfderiv (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
          (cotangentBundleSplit I Q) (x t)
          (curveVelocity (totalConfigModel I) (TotalConfig Q) x t)) n := by
  have hS : MDifferentiableAt (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
      (cotangentBundleSplit I Q) (x t) :=
    (contMDiff_cotangentBundleSplit I Q).mdifferentiable (by simp) (x t)
  have hs : MDifferentiableAt (splitPhaseModel I) (cotangentModel (I n))
      (pointSplitSingle (fun m ↦ CotangentBundle (I m) (Q m)) n)
      (cotangentBundleSplit I Q (x t)) :=
    (contMDiff_pointSplitSingle (fun m ↦ cotangentModel (I m))
      (fun m ↦ CotangentBundle (I m) (Q m)) n (k := ∞)).mdifferentiable (by simp) _
  have h1 : singleCurveVelocity I Q x n t =
      mfderiv 𝓘(ℝ) (cotangentModel (I n))
        (pointSplitSingle (fun m ↦ CotangentBundle (I m) (Q m)) n ∘ (cotangentBundleSplit I Q ∘ x))
        t ((1 : ℝ) : TangentSpace 𝓘(ℝ) t) := rfl
  rw [h1, mfderiv_comp_apply t hs (hS.comp t hx) ((1 : ℝ) : TangentSpace 𝓘(ℝ) t),
    mfderiv_comp_apply t hS hx ((1 : ℝ) : TangentSpace 𝓘(ℝ) t),
    splitTangentPushforward_apply, tangentPiProj_apply, curveVelocity_def,
    mfderiv_pointSplitSingle]
  rfl

/-- **Velocity relation across resolutions (`eq. 684`)**:
`\dot x_{i_1\dots i_r}(t) =`
`\sum_{n=1}^N (s^{T^*Q}_{i_1\dots i_r} \circ m^{T^*Q}_n(\overline{x(t)}))_*(\dot x_n(t))`. -/
theorem subCurveVelocity_eq_merge
    {x : ℝ → CotangentBundle (totalConfigModel I) (TotalConfig Q)} {t : ℝ}
    (hx : MDifferentiableAt 𝓘(ℝ) (cotangentModel (totalConfigModel I)) x t)
    {r : ℕ} (i : MultiIndex N r) :
    subCurveVelocity I Q x i t =
      ∑ n : Fin N,
        mfderiv (cotangentModel (I n)) (subPhaseModel I i)
          (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) i ∘
            pointMerge (fun m ↦ CotangentBundle (I m) (Q m)) n (cotangentBundleSplit I Q (x t)))
          (cotangentBundleSplit I Q (x t) n) (singleCurveVelocity I Q x n t) := by
  let z := cotangentBundleSplit I Q (x t)
  have hS : MDifferentiableAt (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
      (cotangentBundleSplit I Q) (x t) :=
    (contMDiff_cotangentBundleSplit I Q).mdifferentiable (by simp) (x t)
  have hs : MDifferentiableAt (splitPhaseModel I) (subPhaseModel I i)
      (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) i) z :=
    (contMDiff_pointSplit (fun m ↦ cotangentModel (I m))
      (fun m ↦ CotangentBundle (I m) (Q m)) i (k := ∞)).mdifferentiable (by simp) z
  have hm : ∀ n : Fin N, MDifferentiableAt (cotangentModel (I n)) (splitPhaseModel I)
      (pointMerge (fun m ↦ CotangentBundle (I m) (Q m)) n z) (z n) :=
    fun n ↦ (contMDiff_pointMerge (fun m ↦ cotangentModel (I m))
      (fun m ↦ CotangentBundle (I m) (Q m)) n z (k := ∞)).mdifferentiable (by simp) (z n)
  rw [subCurveVelocity_eq_mfderiv I Q hx i, mfderiv_comp_apply (x t) hs hS]
  have hvel : mfderiv (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
      (cotangentBundleSplit I Q) (x t)
      (curveVelocity (totalConfigModel I) (TotalConfig Q) x t) =
      mergeTangentPushforward (fun m ↦ cotangentModel (I m))
        (fun m ↦ CotangentBundle (I m) (Q m)) z (fun n ↦ singleCurveVelocity I Q x n t) := by
    have h1 := mergeTangentPushforward_splitTangentPushforward (fun m ↦ cotangentModel (I m))
      (fun m ↦ CotangentBundle (I m) (Q m)) z
      (mfderiv (cotangentModel (totalConfigModel I)) (splitPhaseModel I)
        (cotangentBundleSplit I Q) (x t)
        (curveVelocity (totalConfigModel I) (TotalConfig Q) x t))
    rw [← h1]
    congr 1
    funext n
    exact (singleCurveVelocity_eq_splitTangentPushforward I Q hx n).symm
  rw [hvel, mergeTangentPushforward_apply, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hs_merge : MDifferentiableAt (splitPhaseModel I) (subPhaseModel I i)
      (pointSplit (fun m ↦ CotangentBundle (I m) (Q m)) i)
      (pointMerge (fun m ↦ CotangentBundle (I m) (Q m)) n z (z n)) := by
    rw [pointMerge_self]
    exact hs
  rw [mfderiv_comp_apply (z n) hs_merge (hm n), tangentPiSingle_apply,
    ← mfderiv_pointMerge (fun m ↦ cotangentModel (I m))
    (fun m ↦ CotangentBundle (I m) (Q m)) n z (z n), pointMerge_self]
  dsimp only [z]
  rfl

end HighResSmooth

end Papers.arxiv_2607_20740
