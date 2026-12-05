module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoquan Xu, Wei Ji, "Every countable
   meet-continuous lattice is Scott sober", arXiv:2609.19612, https://arxiv.org/abs/2609.19612v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Papers.arxiv_2609_19612.ProductSobriety

/-!
# Arbitrary Products of Countable Meet-Continuous Lattices

This module formalizes Section 5 of Xiaoquan Xu and Wei Ji,
*"Every countable meet-continuous lattice is Scott sober"* (`arXiv:2609.19612v1`), proving that for
any indexed family `(K_i)_{i ∈ I}` of countable meet-continuous complete lattices, the Scott
topology on `∏_{i ∈ I} K_i` coincides with the product of the factor Scott topologies and the
product Scott space is sober (`thm:arbitrary-products`), and establishing on `Order.DiscretePoset`
that least elements cannot be dropped when passing from finite subproducts to infinite products.

## Main declarations

- `Papers.arxiv_2609_19612.scott_pi_le_pi_scott`,
  `Papers.arxiv_2609_19612.scott_pi_eq_of_countable_meetContinuous`,
  `Papers.arxiv_2609_19612.quasiSober_withScott_pi_of_countable_meetContinuous`,
  `Papers.arxiv_2609_19612.sober_withScott_pi_of_countable_meetContinuous`: arbitrary product
  topology equality and Scott sobriety (`thm:arbitrary-products`).
- `Papers.arxiv_2609_19612.scott_discretePoset_eq_bot`,
  `Papers.arxiv_2609_19612.scott_pi_discretePoset_eq_bot`,
  `Papers.arxiv_2609_19612.scott_pi_discretePoset_eq_pi_scott_of_finite`,
  `Papers.arxiv_2609_19612.scott_pi_discretePoset_bool_ne_pi_scott`: finite-product equality and
  infinite-product failure without least elements on `Order.DiscretePoset Bool` (Section 5 Remark).

## Source correspondence

- `Every_countable_meet_continuous_lattice_is_Scott_sober.tex`:
  - `\label{thm:arbitrary-products}`, `\label{eq:finitecylinder}` (lines 353--374):
    `scott_pi_le_pi_scott`, `scott_pi_eq_of_countable_meetContinuous`,
    `quasiSober_withScott_pi_of_countable_meetContinuous`,
    `sober_withScott_pi_of_countable_meetContinuous`
  - Section 5 discrete two-point remark (lines 376--377):
    `scott_discretePoset_eq_bot`, `scott_pi_discretePoset_eq_bot`,
    `scott_pi_discretePoset_eq_pi_scott_of_finite`, `scott_pi_discretePoset_bool_ne_pi_scott`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19612

open Set Order TopologicalSpace Topology
open CompleteLattice (IsMeetContinuous)

/-! ### Arbitrary Products (`thm:arbitrary-products`) -/

/-- For any family `(K_i)_{i ∈ I}` of preorders, the Scott topology on `∀ i, K i` is finer than
the product of the factor Scott topologies (`∏_i σ(K_i) ⊆ σ(∏_i K_i)`). -/
theorem scott_pi_le_pi_scott {ι : Type*} (K : ι → Type*) [∀ i, Preorder (K i)] :
    scott (∀ i, K i) univ ≤ @Pi.topologicalSpace ι K (fun i ↦ scott (K i) univ) := by
  let tPi : TopologicalSpace (∀ i, K i) := scott (∀ i, K i) univ
  let tFac : ∀ i, TopologicalSpace (K i) := fun i ↦ scott (K i) univ
  have : IsScott (∀ i, K i) univ := ⟨rfl⟩
  intro W hW
  rw [@isOpen_pi_iff ι K tFac] at hW
  rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)]
  refine ⟨?_, ?_⟩
  · intro x y hxy hxW
    obtain ⟨I, u, hu, hsub⟩ := hW x hxW
    refine hsub fun i hi ↦ ?_
    have : IsScott (K i) univ := ⟨rfl⟩
    have hui_up : IsUpperSet (u i) :=
      (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ).mp (hu i hi).1).1
    exact hui_up (hxy i) (hu i hi).2
  · intro D _ hDne hDdir x hxLUB hxW
    obtain ⟨I, u, hu, hsub⟩ := hW x hxW
    have hex_i : ∀ i : ι, ∃ d : ∀ j, K j, i ∈ I → d ∈ D ∧ d i ∈ u i := by
      intro i
      by_cases hiI : i ∈ I
      · have : IsScott (K i) univ := ⟨rfl⟩
        have hui_prop :=
          IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ).mp (hu i hiI).1
        have hDi_lub : IsLUB ((fun z : ∀ j, K j ↦ z i) '' D) (x i) := by
          refine ⟨?_, fun b hb ↦ ?_⟩
          · rintro _ ⟨z, hzD, rfl⟩
            exact hxLUB.1 hzD i
          · classical
            let ub : ∀ j, K j := fun j ↦ if h : j = i then h ▸ b else x j
            have hub : ub ∈ upperBounds D := by
              intro z hzD j
              by_cases hji : j = i
              · subst hji
                simpa [ub] using hb ⟨z, hzD, rfl⟩
              · simp [ub, hji, hxLUB.1 hzD j]
            have hule := hxLUB.2 hub i
            simpa [ub] using hule
        obtain ⟨_, ⟨d, hdD, rfl⟩, hdiU⟩ :=
          hui_prop.2 trivial (hDne.image _) (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h i))
            hDi_lub (hu i hiI).2
        exact ⟨d, fun _ ↦ ⟨hdD, hdiU⟩⟩
      · obtain ⟨d₀, hd₀D⟩ := hDne
        exact ⟨d₀, fun h ↦ absurd h hiI⟩
    choose φ hφ using hex_i
    obtain ⟨d, hdD, hφd⟩ :=
      exists_upperBound_in_directedOn_finset hDne hDdir I φ fun i hi ↦ (hφ i hi).1
    refine ⟨d, hdD, hsub fun i hi ↦ ?_⟩
    have : IsScott (K i) univ := ⟨rfl⟩
    have hui_up : IsUpperSet (u i) :=
      (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ).mp (hu i hi).1).1
    exact hui_up (hφd i hi i) (hφ i hi).2

private def piInsertEquiv {ι : Type*} [DecidableEq ι] (K : ι → Type*) (a : ι) (s : Finset ι)
    (ha : a ∉ s) :
    (∀ i : (insert a s : Finset ι), K i) ≃ (K a × ∀ i : s, K i) where
  toFun x := (x ⟨a, Finset.mem_insert_self a s⟩, fun i ↦ x ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
  invFun p i :=
    if h : i.1 = a then h.symm ▸ p.1
    else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
  left_inv x := by
    funext ⟨i, hi⟩
    by_cases hia : i = a
    · subst hia
      simp
    · simp [hia]
  right_inv p := by
    ext i
    · simp
    · have hia : i.1 ≠ a := fun h ↦ ha (h ▸ i.2)
      simp [hia]

private def piInsertOrderIso {ι : Type*} [DecidableEq ι] (K : ι → Type*) [∀ i, Preorder (K i)]
    (a : ι) (s : Finset ι) (ha : a ∉ s) :
    (∀ i : (insert a s : Finset ι), K i) ≃o (K a × ∀ i : s, K i) where
  toEquiv := piInsertEquiv K a s ha
  map_rel_iff' {x y} := by
    constructor
    · rintro ⟨ha_le, hs_le⟩ ⟨i, hi⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact ha_le
      · exact hs_le ⟨i, his⟩
    · intro hxy
      exact ⟨hxy ⟨a, Finset.mem_insert_self a s⟩,
        fun i ↦ hxy ⟨i.1, Finset.mem_insert_of_mem i.2⟩⟩

private theorem isOpen_scott_orderIso_iff {α β : Type*} [Preorder α] [Preorder β]
    (e : α ≃o β) (W : Set β) :
    IsOpen[scott α univ] (e ⁻¹' W) ↔ IsOpen[scott β univ] W := by
  let _ : TopologicalSpace α := scott α univ
  let _ : TopologicalSpace β := scott β univ
  have : IsScott α univ := ⟨rfl⟩
  have : IsScott β univ := ⟨rfl⟩
  rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ),
    IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)]
  constructor
  · rintro ⟨hup, hinacc⟩
    refine ⟨fun x y hxy hxW ↦ ?_, fun D _ hDne hDdir r hrLUB hrW ↦ ?_⟩
    · have hle : e.symm x ≤ e.symm y := e.symm.monotone hxy
      have hmem : e.symm x ∈ e ⁻¹' W := by
        change e (e.symm x) ∈ W
        rwa [e.apply_symm_apply]
      have hmem' := hup hle hmem
      change e (e.symm y) ∈ W at hmem'
      rwa [e.apply_symm_apply] at hmem'
    · have hLUB' : IsLUB (e.symm '' D) (e.symm r) := e.symm.isLUB_image'.mpr hrLUB
      have hrW' : e.symm r ∈ e ⁻¹' W := by
        change e (e.symm r) ∈ W
        rwa [e.apply_symm_apply]
      have hdir' : DirectedOn (· ≤ ·) (e.symm '' D) :=
        directedOn_image.mpr (hDdir.mono fun _ _ h ↦ e.symm.monotone h)
      obtain ⟨_, ⟨d, hdD, rfl⟩, hdW⟩ :=
        hinacc trivial (hDne.image _) hdir' hLUB' hrW'
      change e (e.symm d) ∈ W at hdW
      rw [e.apply_symm_apply] at hdW
      exact ⟨d, hdD, hdW⟩
  · rintro ⟨hup, hinacc⟩
    refine ⟨fun x y hxy hxW ↦ hup (e.monotone hxy) hxW, fun D _ hDne hDdir r hrLUB hrW ↦ ?_⟩
    have hLUB' : IsLUB (e '' D) (e r) := e.isLUB_image'.mpr hrLUB
    have hdir' : DirectedOn (· ≤ ·) (e '' D) :=
      directedOn_image.mpr (hDdir.mono fun _ _ h ↦ e.monotone h)
    obtain ⟨_, ⟨d, hdD, rfl⟩, hdW⟩ :=
      hinacc trivial (hDne.image _) hdir' hLUB' hrW
    exact ⟨d, hdD, hdW⟩

private theorem scott_pi_finset_eq {ι : Type*} (K : ι → Type*)
    [∀ i, CompleteLattice (K i)] [∀ i, IsMeetContinuous (K i)] [∀ i, Countable (K i)]
    (F : Finset ι) :
    scott (∀ i : F, K i) univ =
      @Pi.topologicalSpace F (fun i : F ↦ K i) (fun i : F ↦ scott (K i) univ) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have : Subsingleton (∀ i : (∅ : Finset ι), K i) :=
      ⟨fun x y ↦ funext fun i ↦ nomatch i.2⟩
    exact Subsingleton.elim _ _
  | @insert a s ha ih =>
    let e := piInsertOrderIso K a s ha
    let pL : TopologicalSpace (∀ i : (insert a s : Finset ι), K i) :=
      @Pi.topologicalSpace (insert a s : Finset ι) (fun i ↦ K i) (fun i ↦ scott (K i) univ)
    let pS : TopologicalSpace (∀ i : s, K i) :=
      @Pi.topologicalSpace s (fun i ↦ K i) (fun i ↦ scott (K i) univ)
    let pR : TopologicalSpace (K a × ∀ i : s, K i) :=
      @instTopologicalSpaceProd (K a) (∀ i : s, K i) (scott (K a) univ) pS
    have hR_eq : scott (K a × ∀ i : s, K i) univ = pR := by
      have h1 := scott_prod_eq_of_countable_meetContinuous (K a) (∀ i : s, K i)
      rw [ih] at h1
      exact h1
    have he_p : @Continuous _ _ pL pR e := by
      let _ : TopologicalSpace (∀ i : (insert a s : Finset ι), K i) := pL
      let _ : TopologicalSpace (∀ i : s, K i) := pS
      let _ : TopologicalSpace (K a) := scott (K a) univ
      let _ : ∀ i : (insert a s : Finset ι), TopologicalSpace (K i.1) :=
        fun i ↦ scott (K i.1) univ
      let _ : ∀ i : s, TopologicalSpace (K i.1) := fun i ↦ scott (K i.1) univ
      exact Continuous.prodMk
        (continuous_apply (⟨a, Finset.mem_insert_self a s⟩ : (insert a s : Finset ι)))
        (continuous_pi fun (i : s) ↦
          continuous_apply (⟨i.1, Finset.mem_insert_of_mem i.2⟩ : (insert a s : Finset ι)))
    have hes_p : @Continuous _ _ pR pL e.symm := by
      refine @continuous_pi _ (insert a s : Finset ι) (fun i ↦ K i) pR
        (fun i ↦ scott (K i) univ) _ fun i ↦ ?_
      by_cases hia : i.1 = a
      · cases i with
        | mk iv hi =>
          dsimp at hia
          subst hia
          have hfun : (fun q : K iv × ∀ j : s, K j ↦ e.symm q ⟨iv, hi⟩) = Prod.fst := by
            funext q
            simp [e, piInsertOrderIso, piInsertEquiv]
          rw [hfun]
          exact @continuous_fst (K iv) (∀ j : s, K j) (scott (K iv) univ) pS
      · let j₀ : s := ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hia⟩
        have hfun : (fun q : K a × ∀ j : s, K j ↦ e.symm q i) = fun q ↦ q.2 j₀ := by
          funext q
          simp [e, piInsertOrderIso, piInsertEquiv, hia, j₀]
        rw [hfun]
        let _ : TopologicalSpace (K a) := scott (K a) univ
        let _ : TopologicalSpace (∀ j : s, K j.1) := pS
        let _ : TopologicalSpace (K a × ∀ j : s, K j.1) := pR
        let _ : ∀ j : s, TopologicalSpace (K j.1) := fun j ↦ scott (K j.1) univ
        exact (continuous_apply j₀).comp continuous_snd
    ext W
    have heqW : e ⁻¹' (e.symm ⁻¹' W) = W := by
      ext x
      simp
    constructor
    · intro hW
      have hW' : (scott (K a × ∀ i : s, K i) univ).IsOpen (e.symm ⁻¹' W) :=
        (isOpen_scott_orderIso_iff e.symm W).mpr hW
      rw [hR_eq] at hW'
      have hW'' : pL.IsOpen (e ⁻¹' (e.symm ⁻¹' W)) := he_p.isOpen_preimage _ hW'
      rwa [heqW] at hW''
    · intro hW
      have hW' : pR.IsOpen (e.symm ⁻¹' W) := hes_p.isOpen_preimage _ hW
      rw [← hR_eq] at hW'
      have hW'' : (scott (∀ i : (insert a s : Finset ι), K i) univ).IsOpen
          (e ⁻¹' (e.symm ⁻¹' W)) :=
        (isOpen_scott_orderIso_iff e (e.symm ⁻¹' W)).mpr hW'
      rwa [heqW] at hW''

private def piRestrictFinset {ι : Type*} (K : ι → Type*) (F : Finset ι) (x : ∀ i, K i) :
    ∀ i : F, K i :=
  fun i ↦ x i.1

private noncomputable def piExtendFinset {ι : Type*} (K : ι → Type*) [∀ i, Bot (K i)]
    (F : Finset ι) (y : ∀ i : F, K i) : ∀ i, K i := by
  classical
  exact fun i ↦ if h : i ∈ F then y ⟨i, h⟩ else ⊥

private noncomputable def truncFinset {ι : Type*} (K : ι → Type*) [∀ i, Bot (K i)]
    (F : Finset ι) (x : ∀ i, K i) : ∀ i, K i :=
  piExtendFinset K F (piRestrictFinset K F x)

private theorem truncFinset_le {ι : Type*} {K : ι → Type*} [∀ i, PartialOrder (K i)]
    [∀ i, OrderBot (K i)] (F : Finset ι) (x : ∀ i, K i) :
    truncFinset K F x ≤ x := by
  classical
  intro i
  by_cases hi : i ∈ F
  · simp [truncFinset, piExtendFinset, piRestrictFinset, hi]
  · simp [truncFinset, piExtendFinset, hi]

private theorem truncFinset_mono {ι : Type*} {K : ι → Type*} [∀ i, PartialOrder (K i)]
    [∀ i, OrderBot (K i)] (x : ∀ i, K i) :
    Monotone (fun F : Finset ι ↦ truncFinset K F x) := by
  classical
  intro F G hFG i
  by_cases hiF : i ∈ F
  · simp [truncFinset, piExtendFinset, piRestrictFinset, hiF, hFG hiF]
  · by_cases hiG : i ∈ G
    · simp [truncFinset, piExtendFinset, hiF, hiG]
    · simp [truncFinset, piExtendFinset, hiF, hiG]

private theorem isLUB_range_truncFinset {ι : Type*} {K : ι → Type*} [∀ i, PartialOrder (K i)]
    [∀ i, OrderBot (K i)] (x : ∀ i, K i) :
    IsLUB (Set.range (fun F : Finset ι ↦ truncFinset K F x)) x := by
  classical
  refine ⟨?_, fun u hu i ↦ ?_⟩
  · rintro _ ⟨F, rfl⟩
    exact truncFinset_le F x
  · have hmem : truncFinset K {i} x ∈ Set.range (fun F : Finset ι ↦ truncFinset K F x) :=
      ⟨{i}, rfl⟩
    have hi : truncFinset K {i} x i = x i := by
      simp [truncFinset, piExtendFinset, piRestrictFinset]
    rw [← hi]
    exact hu hmem i

private theorem isOpen_preimage_piExtendFinset {ι : Type*} {K : ι → Type*}
    [∀ i, CompleteLattice (K i)] (F : Finset ι) {W : Set (∀ i, K i)}
    (hW : IsOpen[scott (∀ i, K i) univ] W) :
    IsOpen[scott (∀ i : F, K i) univ] (piExtendFinset K F ⁻¹' W) := by
  classical
  let _ : TopologicalSpace (∀ i, K i) := scott (∀ i, K i) univ
  let _ : TopologicalSpace (∀ i : F, K i) := scott (∀ i : F, K i) univ
  have : IsScott (∀ i, K i) univ := ⟨rfl⟩
  have : IsScott (∀ i : F, K i) univ := ⟨rfl⟩
  have hW_prop := IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ).mp hW
  rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)]
  refine ⟨fun y₁ y₂ hy hyW ↦ hW_prop.1 (fun i ↦ ?_) hyW, ?_⟩
  · by_cases hi : i ∈ F
    · simp [piExtendFinset, hi, hy ⟨i, hi⟩]
    · simp [piExtendFinset, hi]
  · intro D _ hDne hDdir u huLUB huW
    have hD_lub : IsLUB (piExtendFinset K F '' D) (piExtendFinset K F u) := by
      refine ⟨?_, fun b hb i ↦ ?_⟩
      · rintro _ ⟨d, hdD, rfl⟩ i
        by_cases hi : i ∈ F
        · simp [piExtendFinset, hi, huLUB.1 hdD ⟨i, hi⟩]
        · simp [piExtendFinset, hi]
      · by_cases hi : i ∈ F
        · have hub : piRestrictFinset K F b ∈ upperBounds D := by
            intro d hdD j
            have hbd := hb ⟨d, hdD, rfl⟩ j.1
            simpa [piExtendFinset, j.2, piRestrictFinset] using hbd
          have hu_le : u ⟨i, hi⟩ ≤ b i := huLUB.2 hub ⟨i, hi⟩
          simpa [piExtendFinset, hi] using hu_le
        · simp [piExtendFinset, hi]
    obtain ⟨_, ⟨d, hdD, rfl⟩, hdW⟩ :=
      hW_prop.2 trivial (hDne.image _)
        (directedOn_image.mpr (hDdir.mono fun x y hxy i ↦ by
          by_cases hi : i ∈ F
          · simp [piExtendFinset, hi, hxy ⟨i, hi⟩]
          · simp [piExtendFinset, hi]))
        hD_lub huW
    exact ⟨d, hdD, hdW⟩

/-- **Arbitrary Product Theorem (`thm:arbitrary-products`, topology equality)**: for any family
`(K_i)_{i ∈ I}` of countable meet-continuous complete lattices, the Scott topology on
`∏_{i ∈ I} K_i` equals the product of the factor Scott topologies. -/
theorem scott_pi_eq_of_countable_meetContinuous {ι : Type*} (K : ι → Type*)
    [∀ i, CompleteLattice (K i)] [∀ i, IsMeetContinuous (K i)] [∀ i, Countable (K i)] :
    scott (∀ i, K i) univ = @Pi.topologicalSpace ι K (fun i ↦ scott (K i) univ) := by
  classical
  refine le_antisymm (scott_pi_le_pi_scott K) ?_
  let pPi : TopologicalSpace (∀ i, K i) := @Pi.topologicalSpace ι K (fun i ↦ scott (K i) univ)
  let tPi : TopologicalSpace (∀ i, K i) := scott (∀ i, K i) univ
  have : IsScott (∀ i, K i) univ := ⟨rfl⟩
  intro W hW
  have hW_prop :=
    IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ).mp (hW : tPi.IsOpen W)
  have hW_eq : W = ⋃ F : Finset ι, piRestrictFinset K F ⁻¹' (piExtendFinset K F ⁻¹' W) := by
    ext x
    simp only [mem_iUnion, mem_preimage]
    constructor
    · intro hxW
      have hdir : DirectedOn (· ≤ ·) (Set.range (fun F : Finset ι ↦ truncFinset K F x)) :=
        (truncFinset_mono x).directed_le.directedOn_range
      obtain ⟨_, ⟨F, rfl⟩, hFW⟩ :=
        hW_prop.2 trivial (Set.range_nonempty _) hdir (isLUB_range_truncFinset x) hxW
      exact ⟨F, hFW⟩
    · rintro ⟨F, hFW⟩
      exact hW_prop.1 (truncFinset_le F x) hFW
  rw [hW_eq]
  refine @isOpen_iUnion _ _ pPi _ fun F ↦ ?_
  let pF : TopologicalSpace (∀ i : F, K i) :=
    @Pi.topologicalSpace F (fun i : F ↦ K i) (fun i : F ↦ scott (K i) univ)
  have hopen_tF : (scott (∀ i : F, K i) univ).IsOpen (piExtendFinset K F ⁻¹' W) :=
    isOpen_preimage_piExtendFinset F hW
  rw [scott_pi_finset_eq K F] at hopen_tF
  have hres_cont : @Continuous _ _ pPi pF (piRestrictFinset K F) :=
    @continuous_pi _ F (fun i : F ↦ K i) pPi (fun i : F ↦ scott (K i) univ) _ fun i ↦
      @continuous_apply ι K (fun j ↦ scott (K j) univ) i.1
  exact @Continuous.isOpen_preimage _ _ pPi pF (piRestrictFinset K F) hres_cont _ hopen_tF

private theorem quasiSober_withScott_of_continuous_sup {L : Type*} [CompleteLattice L]
    (hsup : Continuous (fun p : WithScott L × WithScott L ↦
      WithScott.toScott (WithScott.ofScott p.1 ⊔ WithScott.ofScott p.2))) :
    QuasiSober (WithScott L) := by
  refine ⟨fun {A} hAirr hAcl ↦ ?_⟩
  have hA_dir : DirectedOn (· ≤ ·) A := by
    intro x hxA y hyA
    have hxyA : WithScott.toScott (WithScott.ofScott x ⊔ WithScott.ofScott y) ∈ A := by
      by_contra hnot
      have hopen : IsOpen ((fun p : WithScott L × WithScott L ↦
          WithScott.toScott (WithScott.ofScott p.1 ⊔ WithScott.ofScott p.2)) ⁻¹' Aᶜ) :=
        hAcl.isOpen_compl.preimage hsup
      obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := isOpen_prod_iff.mp hopen x y hnot
      obtain ⟨z, hz⟩ := hAirr.isPreirreducible U V hU hV ⟨x, hxA, hxU⟩ ⟨y, hyA, hyV⟩
      have hzz : WithScott.toScott (WithScott.ofScott z ⊔ WithScott.ofScott z) = z := by simp
      have hmem : WithScott.toScott (WithScott.ofScott z ⊔ WithScott.ofScott z) ∉ A :=
        hUV (Set.mk_mem_prod hz.2.1 hz.2.2)
      rw [hzz] at hmem
      exact hmem hz.1
    exact ⟨WithScott.toScott (WithScott.ofScott x ⊔ WithScott.ofScott y), hxyA,
      (le_sup_left : WithScott.ofScott x ≤ WithScott.ofScott x ⊔ WithScott.ofScott y),
      (le_sup_right : WithScott.ofScott y ≤ WithScott.ofScott x ⊔ WithScott.ofScott y)⟩
  let A₀ : Set L := WithScott.ofScott '' A
  have hLUB : IsLUB A (WithScott.toScott (sSup A₀)) :=
    ⟨fun a haA ↦ le_sSup (Set.mem_image_of_mem WithScott.ofScott haA),
     fun b hb ↦ (sSup_le fun y hy ↦ by
       obtain ⟨a, haA, rfl⟩ := hy
       exact hb haA : sSup A₀ ≤ WithScott.ofScott b)⟩
  have hsupA : WithScott.toScott (sSup A₀) ∈ A :=
    (IsScott.dirSupClosed_of_isClosed hAcl) (subset_refl A) hAirr.nonempty hA_dir hLUB
  refine ⟨WithScott.toScott (sSup A₀),
    le_antisymm (hAcl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hsupA)) ?_⟩
  rw [IsScott.closure_singleton]
  intro a haA
  change WithScott.ofScott a ≤ sSup A₀
  exact le_sSup ⟨a, haA, rfl⟩

/-- **Arbitrary Product Theorem (`thm:arbitrary-products`, Scott sobriety)**: for any family
`(K_i)_{i ∈ I}` of countable meet-continuous complete lattices, `Topology.WithScott (∀ i, K i)`
is quasi-sober (and $T_0$, hence sober). -/
theorem quasiSober_withScott_pi_of_countable_meetContinuous {ι : Type*} (K : ι → Type*)
    [∀ i, CompleteLattice (K i)] [∀ i, IsMeetContinuous (K i)] [∀ i, Countable (K i)] :
    QuasiSober (WithScott (∀ i, K i)) := by
  refine quasiSober_withScott_of_continuous_sup ?_
  let tPi : TopologicalSpace (∀ i, K i) := scott (∀ i, K i) univ
  let pPi : TopologicalSpace (∀ i, K i) := @Pi.topologicalSpace ι K (fun i ↦ scott (K i) univ)
  have hpi_eq : tPi = pPi := scott_pi_eq_of_countable_meetContinuous K
  rw [continuous_def]
  intro W hW
  have hW_pi : pPi.IsOpen (WithScott.ofScott ⁻¹' W) := by
    rw [← hpi_eq]
    exact hW
  rw [@isOpen_prod_iff (WithScott (∀ i, K i)) (WithScott (∀ i, K i)) _ _]
  rintro x y hxyW
  obtain ⟨I, u, hu, hsub⟩ :=
    (@isOpen_pi_iff ι K (fun i ↦ scott (K i) univ) (WithScott.ofScott ⁻¹' W)).mp
      hW_pi (WithScott.ofScott x ⊔ WithScott.ofScott y) hxyW
  have hex_i : ∀ i : ι, ∃ uv : Set (K i) × Set (K i),
      i ∈ I → IsOpen[scott (K i) univ] uv.1 ∧ IsOpen[scott (K i) univ] uv.2 ∧
        WithScott.ofScott x i ∈ uv.1 ∧ WithScott.ofScott y i ∈ uv.2 ∧
        ∀ a ∈ uv.1, ∀ b ∈ uv.2, a ⊔ b ∈ u i := by
    intro i
    by_cases hiI : i ∈ I
    · have hjoin_open : IsOpen[scott (K i × K i) univ]
          ((fun q : K i × K i ↦ q.1 ⊔ q.2) ⁻¹' u i) := by
        have hui_prop := by
          let _ : TopologicalSpace (K i) := scott (K i) univ
          have : IsScott (K i) univ := ⟨rfl⟩
          exact IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ).mp (hu i hiI).1
        let _ : TopologicalSpace (K i × K i) := scott (K i × K i) univ
        have : IsScott (K i × K i) univ := ⟨rfl⟩
        rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)]
        refine ⟨fun q₁ q₂ hq hqU ↦ hui_prop.1 (sup_le_sup hq.1 hq.2) hqU,
          fun D _ hDne hDdir q hqLUB hqU ↦ ?_⟩
        have hsup_lub : IsLUB ((fun r : K i × K i ↦ r.1 ⊔ r.2) '' D) (q.1 ⊔ q.2) := by
          refine ⟨?_, fun b hb ↦ ?_⟩
          · rintro _ ⟨r, hrD, rfl⟩
            exact sup_le_sup (hqLUB.1 hrD).1 (hqLUB.1 hrD).2
          · have hub : (b, b) ∈ upperBounds D := fun r hrD ↦
              ⟨le_trans le_sup_left (hb ⟨r, hrD, rfl⟩), le_trans le_sup_right (hb ⟨r, hrD, rfl⟩)⟩
            have hqle := hqLUB.2 hub
            exact sup_le hqle.1 hqle.2
        obtain ⟨_, ⟨r, hrD, rfl⟩, hrU⟩ :=
          hui_prop.2 trivial (hDne.image _)
            (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ sup_le_sup h.1 h.2))
            hsup_lub hqU
        exact ⟨r, hrD, hrU⟩
      have hjoin_prod : IsOpen[@instTopologicalSpaceProd (K i) (K i) (scott (K i) univ)
          (scott (K i) univ)] ((fun q : K i × K i ↦ q.1 ⊔ q.2) ⁻¹' u i) := by
        rw [← scott_prod_eq_of_countable_meetContinuous (K i) (K i)]
        exact hjoin_open
      rw [@isOpen_prod_iff (K i) (K i) (scott (K i) univ) (scott (K i) univ)] at hjoin_prod
      obtain ⟨U_i, V_i, hUi, hVi, hxi, hyi, hUVi⟩ :=
        hjoin_prod (WithScott.ofScott x i) (WithScott.ofScott y i) (hu i hiI).2
      exact ⟨(U_i, V_i),
        fun _ ↦ ⟨hUi, hVi, hxi, hyi, fun a ha b hb ↦ hUVi (Set.mk_mem_prod ha hb)⟩⟩
    · exact ⟨(univ, univ), fun h ↦ absurd h hiI⟩
  choose uv huv using hex_i
  classical
  let U_sec : ∀ i, Set (K i) := fun i ↦ if i ∈ I then (uv i).1 else univ
  let V_sec : ∀ i, Set (K i) := fun i ↦ if i ∈ I then (uv i).2 else univ
  refine ⟨WithScott.ofScott ⁻¹' Set.pi (I : Set ι) U_sec,
    WithScott.ofScott ⁻¹' Set.pi (I : Set ι) V_sec, ?_, ?_, ?_, ?_, ?_⟩
  · change tPi.IsOpen (Set.pi (I : Set ι) U_sec)
    rw [hpi_eq]
    refine @isOpen_set_pi ι K (fun i ↦ scott (K i) univ) (I : Set ι) U_sec
      (Finset.finite_toSet I) fun i hi ↦ ?_
    have hi' : i ∈ I := Finset.mem_coe.mp hi
    change IsOpen[scott (K i) univ] (if i ∈ I then (uv i).1 else univ)
    split_ifs
    exact (huv i hi').1
  · change tPi.IsOpen (Set.pi (I : Set ι) V_sec)
    rw [hpi_eq]
    refine @isOpen_set_pi ι K (fun i ↦ scott (K i) univ) (I : Set ι) V_sec
      (Finset.finite_toSet I) fun i hi ↦ ?_
    have hi' : i ∈ I := Finset.mem_coe.mp hi
    change IsOpen[scott (K i) univ] (if i ∈ I then (uv i).2 else univ)
    split_ifs
    exact (huv i hi').2.1
  · intro i hi
    have hi' : i ∈ I := Finset.mem_coe.mp hi
    change WithScott.ofScott x i ∈ (if i ∈ I then (uv i).1 else univ)
    split_ifs
    exact (huv i hi').2.2.1
  · intro i hi
    have hi' : i ∈ I := Finset.mem_coe.mp hi
    change WithScott.ofScott y i ∈ (if i ∈ I then (uv i).2 else univ)
    split_ifs
    exact (huv i hi').2.2.2.1
  · rintro ⟨a, b⟩ ⟨haU, hbV⟩
    refine hsub fun i hi ↦ ?_
    have hi' : i ∈ I := Finset.mem_coe.mp hi
    have hai : WithScott.ofScott a i ∈ (uv i).1 := by
      have h : WithScott.ofScott a i ∈ (if i ∈ I then (uv i).1 else univ) := haU i hi
      split_ifs at h
      exact h
    have hbi : WithScott.ofScott b i ∈ (uv i).2 := by
      have h : WithScott.ofScott b i ∈ (if i ∈ I then (uv i).2 else univ) := hbV i hi
      split_ifs at h
      exact h
    exact (huv i hi').2.2.2.2 (WithScott.ofScott a i) hai (WithScott.ofScott b i) hbi

/-- **Arbitrary Product Theorem (`thm:arbitrary-products`, full sobriety with unique generic
points)**: for any family `(K_i)_{i ∈ I}` of countable meet-continuous complete lattices,
`Topology.WithScott (∀ i, K i)` is $T_0$ and quasi-sober, and every nonempty irreducible closed
subset is the closure of a unique point. -/
theorem sober_withScott_pi_of_countable_meetContinuous {ι : Type*} (K : ι → Type*)
    [∀ i, CompleteLattice (K i)] [∀ i, IsMeetContinuous (K i)] [∀ i, Countable (K i)] :
    T0Space (WithScott (∀ i, K i)) ∧ QuasiSober (WithScott (∀ i, K i)) ∧
      ∀ ⦃A : Set (WithScott (∀ i, K i))⦄, IsIrreducible A → IsClosed A →
        ∃! q : WithScott (∀ i, K i), A = closure {q} := by
  have hQS := quasiSober_withScott_pi_of_countable_meetContinuous K
  exact ⟨inferInstance, hQS,
    (PaperLib.Topology.WithScott.quasiSober_iff_existsUnique_closure_singleton
      (∀ i, K i)).mp hQS⟩

/-! ### Discrete Two-Point Counterexample Without Least Elements (Section 5 Remark) -/

/-- The Scott topology on any discrete antichain `Order.DiscretePoset α` is discrete (`⊥`). -/
theorem scott_discretePoset_eq_bot (α : Type*) : scott (DiscretePoset α) univ = ⊥ := by
  let _ : TopologicalSpace (DiscretePoset α) := scott (DiscretePoset α) univ
  have : IsScott (DiscretePoset α) univ := ⟨rfl⟩
  rw [eq_bot_iff]
  intro U _
  rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)]
  refine ⟨fun x y hxy hx ↦ ?_, fun D _ hDne _ r hrLUB hrU ↦ ?_⟩
  · rw [DiscretePoset.le_iff] at hxy
    exact hxy ▸ hx
  · obtain ⟨d₀, hd₀D⟩ := hDne
    have hdr : d₀ = r := DiscretePoset.le_iff.mp (hrLUB.1 hd₀D)
    exact ⟨d₀, hd₀D, hdr ▸ hrU⟩

/-- The Scott topology on any order product `ι → Order.DiscretePoset α` of antichains is discrete
(`⊥`), since the product order is again an antichain. -/
theorem scott_pi_discretePoset_eq_bot (ι : Type*) (α : Type*) :
    scott (ι → DiscretePoset α) univ = ⊥ := by
  let _ : TopologicalSpace (ι → DiscretePoset α) := scott (ι → DiscretePoset α) univ
  have : IsScott (ι → DiscretePoset α) univ := ⟨rfl⟩
  rw [eq_bot_iff]
  intro U _
  rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)]
  refine ⟨fun x y hxy hx ↦ ?_, fun D _ hDne _ r hrLUB hrU ↦ ?_⟩
  · have heq : x = y := funext fun i ↦ DiscretePoset.le_iff.mp (hxy i)
    exact heq ▸ hx
  · obtain ⟨d₀, hd₀D⟩ := hDne
    have hdr : d₀ = r := funext fun i ↦ DiscretePoset.le_iff.mp (hrLUB.1 hd₀D i)
    exact ⟨d₀, hd₀D, hdr ▸ hrU⟩

/-- For any finite index type `ι`, the Scott topology on `ι → Order.DiscretePoset α` is discrete
and coincides with the finite product of the factor Scott topologies (Section 5 Remark). -/
theorem scott_pi_discretePoset_eq_pi_scott_of_finite {ι : Type*} [Finite ι] (α : Type*) :
    scott (ι → DiscretePoset α) univ =
      @Pi.topologicalSpace ι (fun _ ↦ DiscretePoset α)
        (fun _ ↦ scott (DiscretePoset α) univ) := by
  have hfac : (fun _ : ι ↦ scott (DiscretePoset α) univ) = fun _ ↦ ⊥ :=
    funext fun _ ↦ scott_discretePoset_eq_bot α
  rw [scott_pi_discretePoset_eq_bot ι α, hfac]
  symm
  rw [eq_bot_iff]
  let pPi : TopologicalSpace (ι → DiscretePoset α) :=
    @Pi.topologicalSpace ι (fun _ ↦ DiscretePoset α) (fun _ ↦ ⊥)
  let _ : TopologicalSpace (ι → DiscretePoset α) := pPi
  let _ : TopologicalSpace (DiscretePoset α) := ⊥
  have : DiscreteTopology (DiscretePoset α) := ⟨rfl⟩
  have hdisc : DiscreteTopology (ι → DiscretePoset α) := inferInstance
  intro U _
  exact isOpen_discrete U

/-- **Necessity of Least Elements (Section 5 Remark)**: when `{0, 1}` (`Bool`) is equipped with
the equality order `Order.DiscretePoset Bool`, every finite product has discrete Scott topology
equal to its product topology, whereas the infinite order product `ℕ → Order.DiscretePoset Bool`
has discrete Scott topology (`⊥`) strictly finer than the non-discrete infinite product topology. -/
theorem scott_pi_discretePoset_bool_ne_pi_scott :
    scott (ℕ → DiscretePoset Bool) univ ≠
      @Pi.topologicalSpace ℕ (fun _ ↦ DiscretePoset Bool)
        (fun _ ↦ scott (DiscretePoset Bool) univ) := by
  have h2 : (fun _ : ℕ ↦ scott (DiscretePoset Bool) univ) = fun _ ↦ ⊥ :=
    funext fun _ ↦ scott_discretePoset_eq_bot Bool
  rw [scott_pi_discretePoset_eq_bot ℕ Bool, h2]
  intro heq
  let p0 : ℕ → DiscretePoset Bool := fun _ ↦ DiscretePoset.of false
  have hopen : (@Pi.topologicalSpace ℕ (fun _ ↦ DiscretePoset Bool) (fun _ ↦ ⊥)).IsOpen {p0} := by
    rw [← heq]
    trivial
  obtain ⟨I, u, hu, hsub⟩ :=
    (@isOpen_pi_iff ℕ (fun _ ↦ DiscretePoset Bool) (fun _ ↦ ⊥) {p0}).mp
      hopen p0 (Set.mem_singleton p0)
  classical
  let m : ℕ := I.sup id + 1
  have hmI : m ∉ I := fun hm ↦ by
    have hle : m ≤ I.sup id := Finset.le_sup (f := id) hm
    omega
  let p1 : ℕ → DiscretePoset Bool :=
    fun n ↦ if n = m then DiscretePoset.of true else DiscretePoset.of false
  have hp1_mem : p1 ∈ Set.pi (I : Set ℕ) u := by
    intro i hi
    have him : i ≠ m := fun h ↦ hmI (h ▸ hi)
    have hp1i : p1 i = p0 i := by
      change (if i = m then DiscretePoset.of true else DiscretePoset.of false) =
        DiscretePoset.of false
      simp [him]
    rw [hp1i]
    exact (hu i hi).2
  have hp1_eq : p1 = p0 := Set.mem_singleton_iff.mp (hsub hp1_mem)
  have hfalse : (true : Bool) = false := by
    have h : (p1 m).val = (p0 m).val := congrArg DiscretePoset.val (congrFun hp1_eq m)
    dsimp [p1, p0] at h
    simp at h
  exact Bool.noConfusion hfalse

end Papers.arxiv_2609_19612
