module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pragnya Das, "Piecewise Linear Functions and
   Neural Network Expressivity via Discriminantal Arrangements", arXiv:2604.02480,
   https://arxiv.org/abs/2604.02480. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2604_02480.MatroidStructure

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Independent-Support Function Space and Canonical Basis

Formalization of the repaired matroidal theory of Section 4.2 (`lines 436–519`, Corollary 4.6,
and Canonical Basis Theorem) of Pragnya Das, *Piecewise
Linear Functions and Neural Network Expressivity via Discriminantal Arrangements*
(`arXiv:2604.02480`), defining `indepSupportSpace M` via vanishing of the Möbius transform on all
dependent sets, proving equivalence with shifted circuit constraints, establishing coincidence with
`circuitSpace M` when every finite dependent set is a circuit, and constructing the canonical
isomorphism onto $\mathbb{R}^{\mathcal{I}(M)}$, exact dimension $|\mathcal{I}(M)|$, and canonical
indicator basis $\{\phi_T : T \in \mathcal{I}(M)\}$.

## Main declarations

- **Independent-support space and shifted circuit characterization**:
  - `Papers.arxiv_2604_02480.indepSupportSpace`,
    `Papers.arxiv_2604_02480.indepSupportSpace_def`,
    `Papers.arxiv_2604_02480.mem_indepSupportSpace_iff`,
    `Papers.arxiv_2604_02480.mem_indepSupportSpace_iff_of_ground_univ`,
    `Papers.arxiv_2604_02480.indepSupportSpace_le_circuitSpace`,
    `Papers.arxiv_2604_02480.alphaOp_shift_eq_sum_mobiusTransform`,
    `Papers.arxiv_2604_02480.mem_indepSupportSpace_iff_shifted_circuits`,
    `Papers.arxiv_2604_02480.circuitSpace_eq_indepSupportSpace_of_dep_eq_isCircuit`,
    `Papers.arxiv_2604_02480.unifCircuitSpace_eq_indepSupportSpace_of_le`,
    `Papers.arxiv_2604_02480.topIndicatorFinFour_notMem_indepSupportSpace`.
- **Canonical isomorphism, indicator basis, dimension, and unique decomposition**:
  - `Papers.arxiv_2604_02480.indepSupportEquiv`,
    `Papers.arxiv_2604_02480.indepSupportEquiv_apply`,
    `Papers.arxiv_2604_02480.indepSupportEquiv_symm_apply`,
    `Papers.arxiv_2604_02480.zetaIndicator`,
    `Papers.arxiv_2604_02480.zetaIndicator_def`,
    `Papers.arxiv_2604_02480.zetaIndicator_apply`,
    `Papers.arxiv_2604_02480.mobiusTransform_zetaIndicator`,
    `Papers.arxiv_2604_02480.zetaIndicator_mem_indepSupportSpace`,
    `Papers.arxiv_2604_02480.indepSupportBasis`,
    `Papers.arxiv_2604_02480.indepSupportBasis_apply`,
    `Papers.arxiv_2604_02480.finrank_indepSupportSpace`,
    `Papers.arxiv_2604_02480.finrank_indepSupportSpace_eq_fintypeCard`,
    `Papers.arxiv_2604_02480.finrank_indepSupportSpace_unif`,
    `Papers.arxiv_2604_02480.existsUnique_indepSupport_decomposition`.

## Source correspondence

In `main.tex`:

- Section 4.2 (`lines 436–475`): `indepSupportSpace`,
  `mem_indepSupportSpace_iff_shifted_circuits`, `indepSupportEquiv`, `finrank_indepSupportSpace`.
- Section 4.2 (`lines 477–483`, Corollary 4.6): `finrank_indepSupportSpace_unif`.
- Section 4.2 (`lines 486–519`, Canonical Basis Theorem): `zetaIndicator`, `indepSupportBasis`,
  `existsUnique_indepSupport_decomposition`.

## Formalization Notes

- **Repaired matroidal characterization (`lines 437–498`)**: Requiring
  `mobiusTransform F S = 0` on all dependent subsets `S` of `M.E` — equivalently, when
  `M.E = Set.univ`, requiring the shifted circuit constraints
  `alphaOp C (fun T ↦ F (T ∪ R)) = 0` for every circuit `C` and `Disjoint C R` — yields
  `indepSupportSpace M`, which coincides with `circuitSpace M` when every finite dependent set is a
  circuit (in particular for `n ≤ k + 1`) and satisfies the full isomorphism, dimension, and
  canonical-basis theorems.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2604_02480

/-! ### 1. Repaired Independent-Support Space and Shifted Circuit Characterization -/

section IndepSupportTheory

/-- The subspace of set functions `F : Finset α → ℝ` whose Möbius transform `mobiusTransform F`
vanishes on all dependent finite subsets of the ground set `M.E`. -/
def indepSupportSpace {α : Type*} [DecidableEq α] (M : Matroid α) :
    Submodule ℝ (Finset α → ℝ) where
  carrier :=
    {F | ∀ S : Finset α, (S : Set α) ⊆ M.E → ¬ M.Indep (S : Set α) → mobiusTransform F S = 0}
  zero_mem' S _ _ := by
    rw [mobiusTransform_zero, Pi.zero_apply]
  add_mem' {F G} hF hG S hSE hdep := by
    rw [mobiusTransform_add, Pi.add_apply, hF S hSE hdep, hG S hSE hdep, add_zero]
  smul_mem' r {F} hF S hSE hdep := by
    rw [mobiusTransform_smul, Pi.smul_apply, smul_eq_mul, hF S hSE hdep, mul_zero]

lemma indepSupportSpace_def {α : Type*} [DecidableEq α] (M : Matroid α) :
    (indepSupportSpace M : Set (Finset α → ℝ)) =
      {F | ∀ S : Finset α, (S : Set α) ⊆ M.E → ¬ M.Indep (S : Set α) → mobiusTransform F S = 0} :=
  rfl

@[simp, grind =]
lemma mem_indepSupportSpace_iff {α : Type*} [DecidableEq α] (M : Matroid α)
    (F : Finset α → ℝ) :
    F ∈ indepSupportSpace M ↔
      ∀ S : Finset α, (S : Set α) ⊆ M.E → ¬ M.Indep (S : Set α) → mobiusTransform F S = 0 :=
  Iff.rfl

/-- Simplified membership characterization of `indepSupportSpace M` when `M.E = Set.univ`. -/
theorem mem_indepSupportSpace_iff_of_ground_univ {α : Type*} [DecidableEq α] {M : Matroid α}
    (hME : M.E = Set.univ) (F : Finset α → ℝ) :
    F ∈ indepSupportSpace M ↔ ∀ S : Finset α, ¬ M.Indep (S : Set α) → mobiusTransform F S = 0 := by
  simp [hME]

/-- Every function in `indepSupportSpace M` lies in `circuitSpace M`. -/
theorem indepSupportSpace_le_circuitSpace {α : Type*} [DecidableEq α] (M : Matroid α) :
    indepSupportSpace M ≤ circuitSpace M := by
  intro F hF
  rw [mem_circuitSpace_iff_mobiusTransform]
  intro C hC
  exact hF C hC.subset_ground hC.not_indep

/-- Shifted circuit-operator identity: for disjoint `C, R : Finset α`, evaluating `alphaOp C` on
the shifted function `T ↦ F (T ∪ R)` equals the sum of `mobiusTransform F (C ∪ U)` over all
subsets `U ⊆ R`. -/
theorem alphaOp_shift_eq_sum_mobiusTransform {α : Type*} [DecidableEq α] {C R : Finset α}
    (hCR : Disjoint C R) (F : Finset α → ℝ) :
    alphaOp C (fun T ↦ F (T ∪ R)) = ∑ U ∈ R.powerset, mobiusTransform F (C ∪ U) := by
  induction R using Finset.induction_on generalizing C with
  | empty =>
    simp only [Finset.union_empty, Finset.powerset_empty, Finset.sum_singleton,
      alphaOp_eq_mobiusTransform]
  | insert x R hxR ih =>
    have hxC : x ∉ C := (Finset.disjoint_insert_right.mp hCR).1
    have hCR' : Disjoint C R := (Finset.disjoint_insert_right.mp hCR).2
    have hCxR : Disjoint (insert x C) R := Finset.disjoint_insert_left.mpr ⟨hxR, hCR'⟩
    have hrec := alphaOp_insert_notMem hxC (fun T ↦ F (T ∪ R))
    have hshift : (fun T ↦ F (insert x T ∪ R)) = (fun T ↦ F (T ∪ insert x R)) := by
      ext T
      rw [Finset.insert_union, Finset.union_insert]
    rw [hshift] at hrec
    have hsum_lhs : alphaOp C (fun T ↦ F (T ∪ insert x R)) =
        alphaOp C (fun T ↦ F (T ∪ R)) + alphaOp (insert x C) (fun T ↦ F (T ∪ R)) := by
      linarith
    rw [hsum_lhs, ih hCR', ih hCxR]
    have hdisj : Disjoint R.powerset (R.powerset.image (insert x)) := by
      rw [Finset.disjoint_left]
      intro U hU hUim
      rw [Finset.mem_powerset] at hU
      obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hUim
      exact hxR (hU (Finset.mem_insert_self x V))
    have hinj : Set.InjOn (insert x) (R.powerset : Set (Finset α)) := by
      intro U hU V hV hUV
      rw [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff] at hU hV
      rw [← Finset.erase_insert (fun h ↦ hxR (hU h)), hUV,
        Finset.erase_insert (fun h ↦ hxR (hV h))]
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    congr 1
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [Finset.insert_union, Finset.union_insert]

/-- Shifted-circuit characterization of `indepSupportSpace M` when `M.E = Set.univ`: a function
`F` has Möbius transform supported on independent sets if and only if
`alphaOp C (fun T ↦ F (T ∪ R))` vanishes for every circuit `C` and every `R` disjoint from `C`. -/
theorem mem_indepSupportSpace_iff_shifted_circuits {α : Type*} [DecidableEq α]
    {M : Matroid α} (hME : M.E = Set.univ) (F : Finset α → ℝ) :
    F ∈ indepSupportSpace M ↔
      ∀ C R : Finset α, M.IsCircuit (C : Set α) → Disjoint C R →
        alphaOp C (fun T ↦ F (T ∪ R)) = 0 := by
  rw [mem_indepSupportSpace_iff_of_ground_univ hME]
  constructor
  · intro hF C R hC hCR
    rw [alphaOp_shift_eq_sum_mobiusTransform hCR]
    refine Finset.sum_eq_zero fun U _ ↦ hF (C ∪ U) ?_
    exact fun hIU ↦ hC.not_indep (hIU.subset (by simp))
  · intro hshift S hS
    have haux : ∀ n : ℕ, ∀ S : Finset α, #S = n → ¬ M.Indep (S : Set α) →
        mobiusTransform F S = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro S hnS hSdep
        have hDep : M.Dep (S : Set α) := (M.not_indep_iff (by simp [hME])).mp hSdep
        obtain ⟨Cset, hCS, hC⟩ := hDep.exists_isCircuit_subset
        have hCfin : Cset.Finite := S.finite_toSet.subset hCS
        let C : Finset α := hCfin.toFinset
        have hCcoe : (C : Set α) = Cset := hCfin.coe_toFinset
        have hCsub : C ⊆ S := by
          intro x hx
          exact hCS (by simpa [C] using hx)
        have hCc : M.IsCircuit (C : Set α) := hCcoe ▸ hC
        let R : Finset α := S \ C
        have hCR : Disjoint C R := disjoint_sdiff_self_right
        have hCUR : C ∪ R = S := Finset.union_sdiff_of_subset hCsub
        have hzero : ∑ U ∈ R.powerset, mobiusTransform F (C ∪ U) = 0 := by
          rw [← alphaOp_shift_eq_sum_mobiusTransform hCR]
          exact hshift C R hCc hCR
        have hRmem : R ∈ R.powerset := Finset.mem_powerset.mpr Finset.Subset.rfl
        rw [← Finset.add_sum_erase _ _ hRmem, hCUR] at hzero
        have htail : ∑ U ∈ R.powerset.erase R, mobiusTransform F (C ∪ U) = 0 := by
          refine Finset.sum_eq_zero fun U hU ↦ ?_
          have hUne : U ≠ R := (Finset.mem_erase.mp hU).1
          have hUR : U ⊆ R := Finset.mem_powerset.mp (Finset.mem_erase.mp hU).2
          have hUss : U ⊂ R := ssubset_iff_subset_ne.mpr ⟨hUR, hUne⟩
          have hCUdisj : Disjoint C U := hCR.mono_right hUR
          have hcard_lt : #(C ∪ U) < n := by
            rw [Finset.card_union_of_disjoint hCUdisj, ← hnS, ← hCUR,
              Finset.card_union_of_disjoint hCR]
            exact Nat.add_lt_add_left (Finset.card_lt_card hUss) #C
          have hCUnot : ¬ M.Indep ((C ∪ U : Finset α) : Set α) :=
            fun hI ↦ hCc.not_indep (hI.subset (by simp))
          exact ih #(C ∪ U) hcard_lt (C ∪ U) rfl hCUnot
        rw [htail, add_zero] at hzero
        exact hzero
    exact haux #S S rfl hS

/-- When `M.E = Set.univ` and every dependent finite set of `M` is itself a circuit,
`circuitSpace M` coincides with `indepSupportSpace M`. -/
theorem circuitSpace_eq_indepSupportSpace_of_dep_eq_isCircuit {α : Type*} [DecidableEq α]
    {M : Matroid α} (hME : M.E = Set.univ)
    (hdep : ∀ D : Finset α, M.Dep (D : Set α) → M.IsCircuit (D : Set α)) :
    circuitSpace M = indepSupportSpace M := by
  refine le_antisymm ?_ (indepSupportSpace_le_circuitSpace M)
  intro F hF
  rw [mem_indepSupportSpace_iff_of_ground_univ hME]
  intro S hS
  have hDep : M.Dep (S : Set α) := (M.not_indep_iff (by simp [hME])).mp hS
  exact (mem_circuitSpace_iff_mobiusTransform M F).mp hF S (hdep S hDep)

/-- For uniform matroids with `n ≤ k + 1`, the verbatim circuit-constrained space
`unifCircuitSpace n k` coincides with `indepSupportSpace (discriminantalMatroid n k)`. -/
theorem unifCircuitSpace_eq_indepSupportSpace_of_le {n k : ℕ} (hn : n ≤ k + 1) :
    unifCircuitSpace n k = indepSupportSpace (discriminantalMatroid n k) := by
  rw [unifCircuitSpace_def]
  refine circuitSpace_eq_indepSupportSpace_of_dep_eq_isCircuit
    (discriminantalMatroid_ground n k) fun D hD ↦ ?_
  rw [discriminantalMatroid_dep_iff, Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt] at hD
  have hle : #D ≤ n := by
    simpa [Fintype.card_fin] using (Finset.card_le_univ D)
  rw [discriminantalMatroid_finset_isCircuit_iff]
  omega

/-- Sharpness witness: `topIndicatorFinFour ∈ unifCircuitSpace 4 2` does not lie in
`indepSupportSpace (discriminantalMatroid 4 2)`. -/
theorem topIndicatorFinFour_notMem_indepSupportSpace :
    topIndicatorFinFour ∉ indepSupportSpace (discriminantalMatroid 4 2) := by
  intro hmem
  have hzero := (mem_indepSupportSpace_iff_of_ground_univ (discriminantalMatroid_ground 4 2)
    topIndicatorFinFour).mp hmem Finset.univ dep_univ_discriminantalMatroid_four_two.not_indep
  rw [mobiusTransform_topIndicatorFinFour_univ] at hzero
  norm_num at hzero

/-! ### 2. Canonical Isomorphism, Indicator Basis, and Dimension Formula -/

/-- Canonical `ℝ`-linear isomorphism between `indepSupportSpace M` and `{T // M.Indep ↑T} → ℝ`
when `M.E = Set.univ`, given forward by restricting `mobiusTransform` to independent sets. -/
noncomputable def indepSupportEquiv {α : Type*} [DecidableEq α] {M : Matroid α}
    (hME : M.E = Set.univ) :
    indepSupportSpace M ≃ₗ[ℝ] ({T : Finset α // M.Indep (T : Set α)} → ℝ) where
  toFun F T := mobiusTransform F.1 T.1
  map_add' F G := by
    ext T
    change mobiusTransform (F.1 + G.1) T.1 = mobiusTransform F.1 T.1 + mobiusTransform G.1 T.1
    rw [mobiusTransform_add, Pi.add_apply]
  map_smul' r F := by
    ext T
    change mobiusTransform (r • F.1) T.1 = r * mobiusTransform F.1 T.1
    rw [mobiusTransform_smul, Pi.smul_apply, smul_eq_mul]
  invFun c :=
    ⟨zetaTransform (fun T ↦ @dite ℝ (M.Indep (T : Set α)) (Classical.propDecidable _)
      (fun h ↦ c ⟨T, h⟩) (fun _ ↦ 0)), by
        rw [mem_indepSupportSpace_iff_of_ground_univ hME]
        intro S hS
        rw [mobiusTransform_zetaTransform]
        exact dite_eq_right hS⟩
  left_inv F := by
    apply Subtype.ext
    have hcoeff : (fun T : Finset α ↦
        @dite ℝ (M.Indep (T : Set α)) (Classical.propDecidable _)
          (fun _ ↦ mobiusTransform F.1 T) (fun _ ↦ 0)) = mobiusTransform F.1 := by
      ext T
      split_ifs with hT
      · rfl
      · exact ((mem_indepSupportSpace_iff_of_ground_univ hME F.1).mp F.2 T hT).symm
    change zetaTransform (fun T : Finset α ↦
      @dite ℝ (M.Indep (T : Set α)) (Classical.propDecidable _)
        (fun _ ↦ mobiusTransform F.1 T) (fun _ ↦ 0)) = F.1
    rw [hcoeff, zetaTransform_mobiusTransform]
  right_inv c := by
    ext ⟨T, hT⟩
    change mobiusTransform (zetaTransform (fun S : Finset α ↦
      @dite ℝ (M.Indep (S : Set α)) (Classical.propDecidable _)
        (fun h ↦ c ⟨S, h⟩) (fun _ ↦ 0))) T = c ⟨T, hT⟩
    rw [mobiusTransform_zetaTransform]
    exact dite_eq_left hT

@[simp]
lemma indepSupportEquiv_apply {α : Type*} [DecidableEq α] {M : Matroid α}
    (hME : M.E = Set.univ) (F : indepSupportSpace M)
    (T : {T : Finset α // M.Indep (T : Set α)}) :
    indepSupportEquiv hME F T = mobiusTransform F.1 T.1 := rfl

@[simp]
lemma indepSupportEquiv_symm_apply {α : Type*} [DecidableEq α] {M : Matroid α}
    (hME : M.E = Set.univ) (c : {T : Finset α // M.Indep (T : Set α)} → ℝ)
    (S : Finset α) :
    ((indepSupportEquiv hME).symm c : Finset α → ℝ) S =
      ∑ T ∈ S.powerset, @dite ℝ (M.Indep (T : Set α)) (Classical.propDecidable _)
        (fun h ↦ c ⟨T, h⟩) (fun _ ↦ 0) := by
  change zetaTransform (fun T : Finset α ↦
    @dite ℝ (M.Indep (T : Set α)) (Classical.propDecidable _)
      (fun h ↦ c ⟨T, h⟩) (fun _ ↦ 0)) S = _
  rw [zetaTransform_apply]

/-- The canonical indicator basis function `\phi_T(S) = \mathbf{1}_{T \subseteq S}` on
`Finset α`. -/
def zetaIndicator {α : Type*} [DecidableEq α] (T S : Finset α) : ℝ :=
  if T ⊆ S then 1 else 0

lemma zetaIndicator_def {α : Type*} [DecidableEq α] (T : Finset α) :
    zetaIndicator T = fun S ↦ if T ⊆ S then 1 else 0 := rfl

@[simp, grind =]
lemma zetaIndicator_apply {α : Type*} [DecidableEq α] (T S : Finset α) :
    zetaIndicator T S = if T ⊆ S then 1 else 0 := rfl

/-- The Möbius transform of `zetaIndicator T` is the Kronecker delta at `T`. -/
theorem mobiusTransform_zetaIndicator {α : Type*} [DecidableEq α] (T S : Finset α) :
    mobiusTransform (zetaIndicator T) S = if S = T then 1 else 0 := by
  have hzeta : zetaIndicator T = zetaTransform (fun U ↦ if U = T then 1 else 0) := by
    ext U
    rw [zetaIndicator_apply, zetaTransform_apply]
    by_cases hTU : T ⊆ U
    · rw [ite_eq_left hTU, Finset.sum_eq_single T]
      · simp
      · intro V _ hVT
        simp [hVT]
      · intro hmem
        exact absurd (Finset.mem_powerset.mpr hTU) hmem
    · rw [ite_eq_right hTU]
      symm
      refine Finset.sum_eq_zero fun V hV ↦ ?_
      have hVT : V ≠ T := fun h ↦ hTU (h ▸ Finset.mem_powerset.mp hV)
      simp [hVT]
  rw [hzeta, mobiusTransform_zetaTransform]

/-- For every finite independent set `T` of `M`, `zetaIndicator T` lies in `indepSupportSpace M`.
-/
theorem zetaIndicator_mem_indepSupportSpace {α : Type*} [DecidableEq α] {M : Matroid α}
    {T : Finset α} (hT : M.Indep (T : Set α)) :
    zetaIndicator T ∈ indepSupportSpace M := by
  rw [mem_indepSupportSpace_iff]
  intro S _ hS
  have hne : S ≠ T := fun h ↦ hS (h ▸ hT)
  rw [mobiusTransform_zetaIndicator, ite_eq_right hne]

/-- The canonical basis `\{\phi_T : T \in \mathcal{I}(M)\}` of `indepSupportSpace M` when `α`
is finite and `M.E = Set.univ`. -/
noncomputable def indepSupportBasis {α : Type*} [Finite α] [DecidableEq α] {M : Matroid α}
    (hME : M.E = Set.univ) :
    Module.Basis {T : Finset α // M.Indep (T : Set α)} ℝ (indepSupportSpace M) :=
  let _ : Fintype α := Fintype.ofFinite α
  Module.Basis.ofEquivFun (indepSupportEquiv hME)

@[simp]
lemma indepSupportBasis_apply {α : Type*} [Finite α] [DecidableEq α] {M : Matroid α}
    (hME : M.E = Set.univ) (T : {T : Finset α // M.Indep (T : Set α)}) :
    ((indepSupportBasis hME T : indepSupportSpace M) : Finset α → ℝ) = zetaIndicator T.1 := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  refine congrArg Subtype.val
    (?_ : indepSupportBasis hME T = ⟨zetaIndicator T.1, zetaIndicator_mem_indepSupportSpace T.2⟩)
  apply (indepSupportEquiv hME).injective
  have heq : indepSupportBasis hME T =
      (indepSupportEquiv hME).symm (Pi.single T 1) := by
    change Module.Basis.ofEquivFun (indepSupportEquiv hME) T = _
    rw [Module.Basis.coe_ofEquivFun]
  rw [heq, LinearEquiv.apply_symm_apply]
  ext ⟨S, hS⟩
  rw [indepSupportEquiv_apply, mobiusTransform_zetaIndicator, Pi.single_apply]
  simp only [Subtype.ext_iff]

/-- Exact dimension formula for `indepSupportSpace M` when `α` is finite and `M.E = Set.univ`:
`\dim(\mathrm{indepSupportSpace}\; M) = |\mathcal{I}_{\mathrm{fin}}(M)|`. -/
theorem finrank_indepSupportSpace {α : Type*} [Finite α] [DecidableEq α] {M : Matroid α}
    (hME : M.E = Set.univ) :
    Module.finrank ℝ (indepSupportSpace M) = Nat.card {T : Finset α // M.Indep (T : Set α)} :=
  Module.finrank_eq_nat_card_basis (indepSupportBasis hME)

/-- Variant of `finrank_indepSupportSpace` expressed with `Fintype.card` when a `Fintype`
instance on the finite independent sets is supplied. -/
theorem finrank_indepSupportSpace_eq_fintypeCard {α : Type*} [Finite α] [DecidableEq α]
    {M : Matroid α} (hME : M.E = Set.univ) [Fintype {T : Finset α // M.Indep (T : Set α)}] :
    Module.finrank ℝ (indepSupportSpace M) =
      Fintype.card {T : Finset α // M.Indep (T : Set α)} := by
  rw [finrank_indepSupportSpace hME, Nat.card_eq_fintype_card]

/-- Exact dimension formula for `indepSupportSpace (discriminantalMatroid n k)` for all
`n, k : ℕ`: `\dim = \sum_{i=0}^k \binom{n}{i}`. -/
theorem finrank_indepSupportSpace_unif (n k : ℕ) :
    Module.finrank ℝ (indepSupportSpace (discriminantalMatroid n k)) =
      ∑ i ∈ Finset.range (k + 1), Nat.choose n i := by
  rw [finrank_indepSupportSpace (discriminantalMatroid_ground n k),
    card_indep_discriminantalMatroid_eq]

/-- Unique independent-support decomposition: when `M.E = Set.univ`, every
`F ∈ indepSupportSpace M` admits a unique coefficient family
`c : {T : Finset α // M.Indep (T : Set α)} → ℝ` such that
`F(S) = \sum_{T \subseteq S, T \in \mathcal{I}(M)} c_T` for all `S : Finset α`. -/
theorem existsUnique_indepSupport_decomposition {α : Type*} [DecidableEq α] {M : Matroid α}
    (hME : M.E = Set.univ) {F : Finset α → ℝ} (hF : F ∈ indepSupportSpace M) :
    ∃! c : {T : Finset α // M.Indep (T : Set α)} → ℝ,
      ∀ S : Finset α, F S = ∑ T ∈ S.powerset,
        @dite ℝ (M.Indep (T : Set α)) (Classical.propDecidable _)
          (fun h ↦ c ⟨T, h⟩) (fun _ ↦ 0) := by
  refine ⟨indepSupportEquiv hME ⟨F, hF⟩, ?_, ?_⟩
  · intro S
    have hinv := congrArg Subtype.val ((indepSupportEquiv hME).symm_apply_apply ⟨F, hF⟩)
    have hS := congr_fun hinv S
    rw [indepSupportEquiv_symm_apply] at hS
    exact hS.symm
  · intro c hc
    have hsymm : ((indepSupportEquiv hME).symm c : Finset α → ℝ) = F := by
      ext S
      rw [indepSupportEquiv_symm_apply]
      exact (hc S).symm
    have hsub : (indepSupportEquiv hME).symm c = ⟨F, hF⟩ := Subtype.ext hsymm
    exact (indepSupportEquiv hME).symm_apply_eq.mp hsub

end IndepSupportTheory

end Papers.arxiv_2604_02480

end
