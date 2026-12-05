module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandeep Kumar, Brij Kishore Tyagi, "On some
   bounds for cardinal invariants of the space of quasicontinuous functions with the topology of
   pointwise convergence", arXiv:2610.33506, https://arxiv.org/abs/2610.33506. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33506.FlooredInvariants

/-!
# Compact–Closed Separation, Character, First Countability, and Pseudocharacter of $Q_p(X, Y)$

Formalization of Lemma 3.1, Theorem 3.3, Corollary 3.4, Corollary 3.5, and Theorem 3.8 of
Section 3 of Mandeep Kumar and Brij Kishore Tyagi, *On some bounds for cardinal invariants of the
space of quasicontinuous functions with the topology of pointwise convergence*
(`arXiv:2610.33506`).

## Main declarations

- `Papers.arxiv_2610_33506.compact_closed_separation`: separation of disjoint nonempty compact
  and closed subsets of a regular space $X$ by a map in $Q_p(X, Y)$.
- `Papers.arxiv_2610_33506.char_pointwiseQuasicontinuousMap_lift`,
  `Papers.arxiv_2610_33506.char_pointwiseQuasicontinuousMap`: exact character formula
  $\chi(Q_p(X, Y)) = |X| \cdot \chi(Y)$ for nonempty Hausdorff $X$ and nontrivial $T_1$ space $Y$.
- `Papers.arxiv_2610_33506.firstCountableTopology_pointwiseQuasicontinuousMap_iff`: $Q_p(X, Y)$
  is first countable if and only if $X$ is countable (for Hausdorff $X$ and nontrivial
  first-countable $T_1$ space $Y$; unlabelled corollary, lines 194–196).
- `Papers.arxiv_2610_33506.tight_pointwiseQuasicontinuousMap_le_lift`,
  `Papers.arxiv_2610_33506.tight_pointwiseQuasicontinuousMap_le`: tightness upper bound
  $t(Q_p(X, Y)) \le |X| \cdot \chi(Y)$.
- `Papers.arxiv_2610_33506.weakLindelofNum_le_pseudochar_pointwiseQuasicontinuousMap_lift`,
  `Papers.arxiv_2610_33506.weakLindelofNum_le_pseudochar_pointwiseQuasicontinuousMap`: weak
  Lindelöf lower bound $wl(X) \le \psi(Q_p(X, Y))$ for regular $X$ and nontrivial $T_1$ space $Y$.

## Source correspondence

- `On_some_bounds_for_cardinal_invariants.tex` (Section 3,
  ):
  -  (lines 154–165): `compact_closed_separation`.
  -  (lines 182–192):
    `char_pointwiseQuasicontinuousMap_lift`, `char_pointwiseQuasicontinuousMap`.
  - Unlabelled corollary (lines 194–196): `firstCountableTopology_pointwiseQuasicontinuousMap_iff`.
  -  (lines 198–203):
    `tight_pointwiseQuasicontinuousMap_le_lift`, `tight_pointwiseQuasicontinuousMap_le`.
  -  (lines 246–257):
    `weakLindelofNum_le_pseudochar_pointwiseQuasicontinuousMap_lift`,
    `weakLindelofNum_le_pseudochar_pointwiseQuasicontinuousMap`.

## Formalization Notes

None.
-/

public section

open Cardinal Filter Function Set TopologicalSpace Topology
open scoped Topology

universe u v

namespace Papers.arxiv_2610_33506

/-! ### Helper lemmas for embeddings and separation -/

private lemma image_eq_singleton_of_forall {α β : Type*} {f : α → β} {s : Set α} {y : β}
    (hs : s.Nonempty) (hf : ∀ z ∈ s, f z = y) : f '' s = {y} := by
  rcases hs with ⟨z₀, hz₀⟩
  exact Set.Subset.antisymm
    (by rintro _ ⟨z, hz, rfl⟩; exact Set.mem_singleton_iff.mpr (hf z hz))
    (by rintro _ rfl; exact ⟨z₀, hz₀, hf z₀ hz₀⟩)

private lemma isEmbedding_spaceCharacter_lift_le {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B] {f : A → B} (hf : IsEmbedding f) :
    Cardinal.lift.{v} (spaceCharacter A) ≤ Cardinal.lift.{u} (spaceCharacter B) := by
  rw [spaceCharacter_def A, Cardinal.lift_iSup (bddAbove_range_pointCharacter A)]
  refine ciSup_le' fun a ↦ ?_
  obtain ⟨ℬ, ⟨hsub, hbase⟩, hcard⟩ := exists_eq_pointCharacter (f a)
  let ℬ' : Set (Set A) := (fun U : Set B ↦ f ⁻¹' U) '' ℬ
  have hsub' : ℬ' ⊆ openNhds a := by
    rintro _ ⟨U, hU, rfl⟩
    have hU' := mem_openNhds_iff.mp (hsub hU)
    rw [mem_openNhds_iff]
    exact ⟨hU'.1.preimage hf.continuous, hU'.2⟩
  have hbase' : ∀ V ∈ openNhds a, ∃ B' ∈ ℬ', B' ⊆ V := by
    intro V hV
    rw [mem_openNhds_iff] at hV
    rcases hf.isInducing.isOpen_iff.mp hV.1 with ⟨W, hWo, rfl⟩
    obtain ⟨U, hUℬ, hUW⟩ := hbase W (mem_openNhds_iff.mpr ⟨hWo, hV.2⟩)
    exact ⟨f ⁻¹' U, Set.mem_image_of_mem _ hUℬ, Set.preimage_mono hUW⟩
  calc
    Cardinal.lift.{v} (pointCharacter a)
        ≤ Cardinal.lift.{v} #ℬ' := Cardinal.lift_le.mpr (pointCharacter_le_of_isBase hsub' hbase')
    _ ≤ Cardinal.lift.{u} #ℬ := Cardinal.mk_image_le_lift
    _ = Cardinal.lift.{u} (pointCharacter (f a)) := congrArg _ hcard
    _ ≤ Cardinal.lift.{u} (spaceCharacter B) :=
      Cardinal.lift_le.mpr (pointCharacter_le_spaceCharacter (f a))

private lemma biInter_openNhds_eq_singleton {Z : Type*} [TopologicalSpace Z] [T1Space Z]
    (z : Z) : (⋂ U ∈ openNhds z, U) = {z} := by
  refine Set.Subset.antisymm ?_ ?_
  · intro w hw
    by_contra hne
    have hmem : ({w}ᶜ : Set Z) ∈ openNhds z :=
      mem_openNhds_iff.mpr ⟨isOpen_compl_singleton, fun hzw ↦ hne hzw.symm⟩
    exact (Set.mem_iInter₂.mp hw ({w}ᶜ) hmem) (Set.mem_singleton w)
  · intro w hw
    rw [Set.mem_singleton_iff.mp hw]
    exact Set.mem_iInter₂.mpr fun _ hU ↦ (mem_openNhds_iff.mp hU).2

/-! ### Lemma 3.1: Compact–closed separation by quasicontinuous maps -/

/-- In a regular topological space $X$, any disjoint nonempty compact subset $K \subseteq X$ and
nonempty closed subset $F \subseteq X$ can be separated by a quasicontinuous function
$f \in Q_p(X, Y)$ taking any prescribed values $y_1, y_2 \in Y$ via $f(K) = \{y_1\}$ and
$f(F) = \{y_2\}$. -/
theorem compact_closed_separation {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X]
    {K F : Set X} (hKne : K.Nonempty) (hKc : IsCompact K) (hFne : F.Nonempty)
    (hFc : IsClosed F) (hdisj : Disjoint K F) (y₁ y₂ : Y) :
    ∃ f : PointwiseQuasicontinuousMap X Y, f '' K = {y₁} ∧ f '' F = {y₂} := by
  rcases exists_quasicontinuousMap_eq_of_isCompact_isClosed hKc hFc hdisj y₁ y₂ with ⟨f, hfK, hfF⟩
  refine ⟨PointwiseQuasicontinuousMap.ofQuasicontinuousMap f, ?_, ?_⟩
  · exact image_eq_singleton_of_forall hKne fun z hz ↦ by
      rw [PointwiseQuasicontinuousMap.ofQuasicontinuousMap_apply]
      exact hfK z hz
  · exact image_eq_singleton_of_forall hFne fun z hz ↦ by
      rw [PointwiseQuasicontinuousMap.ofQuasicontinuousMap_apply]
      exact hfF z hz

/-! ### Theorem 3.3, Corollary 3.4, and Corollary 3.5: Character, first countability, and
tightness of $Q_p(X, Y)$ -/

private lemma char_pointwiseQuasicontinuousMap_le_lift (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] :
    char (PointwiseQuasicontinuousMap X Y) ≤
      Cardinal.lift.{v} #X * Cardinal.lift.{u} (char Y) := by
  have hX0 : Cardinal.lift.{v} #X ≠ 0 :=
    Cardinal.lift_eq_zero.not.mpr (Cardinal.mk_ne_zero X)
  have hYinf : Cardinal.aleph0 ≤ Cardinal.lift.{u} (char Y) :=
    Cardinal.aleph0_le_lift.mpr (aleph0_le_char Y)
  have hmul : Cardinal.lift.{v} #X * Cardinal.lift.{u} (char Y) =
      max (Cardinal.lift.{v} #X) (Cardinal.lift.{u} (char Y)) :=
    Cardinal.mul_eq_max_of_aleph0_le_right hX0 hYinf
  rw [hmul, char_eq_max]
  refine max_le (le_trans hYinf (le_max_right _ _)) ?_
  rw [spaceCharacter_def]
  refine ciSup_le' fun f ↦ ?_
  choose ℬ hℬbase hℬcard using fun x : X ↦ exists_eq_pointCharacter (f x)
  have hBasisY : ∀ x : X, (𝓝 (f x)).HasBasis (fun _ : ↥(ℬ x) ↦ True) (fun b ↦ b.1) := by
    intro x
    rw [Filter.hasBasis_iff]
    intro S
    constructor
    · intro hS
      rcases mem_nhds_iff.mp hS with ⟨U, hUS, hUo, hfxU⟩
      rcases (hℬbase x).2 U (mem_openNhds_iff.mpr ⟨hUo, hfxU⟩) with ⟨B, hBℬ, hBU⟩
      exact ⟨⟨B, hBℬ⟩, trivial, hBU.trans hUS⟩
    · rintro ⟨B, -, hBS⟩
      have hBnhds := mem_openNhds_iff.mp ((hℬbase x).1 B.2)
      exact Filter.mem_of_superset (hBnhds.1.mem_nhds hBnhds.2) hBS
  have hBasisf := PointwiseQuasicontinuousMap.hasBasis_nhds_cylinder_of_hasBasis hBasisY
  let cyl : List (Σ x : X, ↥(ℬ x)) → Set (PointwiseQuasicontinuousMap X Y) :=
    fun l ↦ PointwiseQuasicontinuousMap.cylinder (l.map fun q ↦ (q.1, q.2.1))
  let ℬf : Set (Set (PointwiseQuasicontinuousMap X Y)) := Set.range cyl
  have hsub : ℬf ⊆ openNhds f := by
    rintro _ ⟨l, rfl⟩
    rw [mem_openNhds_iff]
    refine ⟨PointwiseQuasicontinuousMap.isOpen_cylinder fun p hp ↦ ?_, ?_⟩
    · rcases List.mem_map.mp hp with ⟨q, -, rfl⟩
      exact (mem_openNhds_iff.mp ((hℬbase q.1).1 q.2.2)).1
    · rw [PointwiseQuasicontinuousMap.mem_cylinder]
      rintro p hp
      rcases List.mem_map.mp hp with ⟨q, -, rfl⟩
      exact (mem_openNhds_iff.mp ((hℬbase q.1).1 q.2.2)).2
  have hbase : ∀ U ∈ openNhds f, ∃ B ∈ ℬf, B ⊆ U := by
    intro U hU
    have hUnhds : U ∈ 𝓝 f := by
      rw [mem_openNhds_iff] at hU
      exact hU.1.mem_nhds hU.2
    rcases hBasisf.mem_iff.mp hUnhds with ⟨l, -, hlU⟩
    exact ⟨cyl l, Set.mem_range_self l, hlU⟩
  have hle_list : pointCharacter f ≤ #(List (Σ x : X, ↥(ℬ x))) :=
    (pointCharacter_le_of_isBase hsub hbase).trans Cardinal.mk_range_le
  have hsum : #(Σ x : X, ↥(ℬ x)) ≤ max (Cardinal.lift.{v} #X) (Cardinal.lift.{u} (char Y)) := by
    rw [Cardinal.mk_sigma]
    have h1 := Cardinal.sum_le_lift_mk_mul_iSup_lift (fun x : X ↦ #(↥(ℬ x)))
    have hsup : (⨆ x : X, Cardinal.lift.{u} #(↥(ℬ x))) ≤ Cardinal.lift.{u} (char Y) := by
      refine ciSup_le' fun x ↦ ?_
      rw [hℬcard x]
      exact Cardinal.lift_le.mpr ((pointCharacter_le_spaceCharacter (f x)).trans
        (spaceCharacter_le_char Y))
    refine h1.trans ((mul_le_mul' le_rfl hsup).trans_eq ?_)
    exact Cardinal.mul_eq_max_of_aleph0_le_right hX0 hYinf
  have hlist : #(List (Σ x : X, ↥(ℬ x))) ≤
      max (Cardinal.lift.{v} #X) (Cardinal.lift.{u} (char Y)) :=
    (Cardinal.mk_list_le_max _).trans (max_le (le_trans hYinf (le_max_right _ _)) hsum)
  exact hle_list.trans hlist

private lemma lift_mk_le_char_pointwiseQuasicontinuousMap (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [Nontrivial Y] [T1Space Y] :
    Cardinal.lift.{v} #X ≤ char (PointwiseQuasicontinuousMap X Y) := by
  classical
  obtain ⟨y₀, y₁, hyne⟩ := exists_pair_ne Y
  let f : PointwiseQuasicontinuousMap X Y := PointwiseQuasicontinuousMap.const X y₀
  obtain ⟨ℬ, ⟨hℬsub, hℬbase⟩, hℬcard⟩ := exists_eq_pointCharacter f
  choose l hlOpen hlCyl using fun U : ↥ℬ ↦
    (PointwiseQuasicontinuousMap.hasBasis_nhds_cylinder f).mem_iff.mp
      (let hU := mem_openNhds_iff.mp (hℬsub U.2); hU.1.mem_nhds hU.2)
  let A : Set X := ⋃ U : ↥ℬ, ((l U).map Prod.fst).toFinset
  have hAuniv : A = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x₀ ↦ ?_
    by_contra hx₀A
    let O : Set Y := {y₁}ᶜ
    have hOo : IsOpen O := isOpen_compl_singleton
    have hfx₀O : f x₀ ∈ O := by
      rw [Set.mem_compl_iff, Set.mem_singleton_iff, PointwiseQuasicontinuousMap.const_apply]
      exact hyne
    have hSubOpen : PointwiseQuasicontinuousMap.subbaseSet x₀ O ∈ openNhds f :=
      mem_openNhds_iff.mpr ⟨PointwiseQuasicontinuousMap.isOpen_subbaseSet hOo, hfx₀O⟩
    obtain ⟨U₀, hU₀ℬ, hU₀sub⟩ := hℬbase _ hSubOpen
    let U : ↥ℬ := ⟨U₀, hU₀ℬ⟩
    let F : Finset X := ((l U).map Prod.fst).toFinset
    have hx₀F : x₀ ∉ F := fun hx ↦ hx₀A (Set.mem_iUnion.mpr ⟨U, hx⟩)
    obtain ⟨h₀, hh₀⟩ := exists_quasicontinuousMap_eq_on_finset (insert x₀ F)
      (fun x ↦ if x = x₀ then y₁ else f x)
    let h : PointwiseQuasicontinuousMap X Y := PointwiseQuasicontinuousMap.ofQuasicontinuousMap h₀
    have hhx₀ : h x₀ = y₁ := by
      rw [PointwiseQuasicontinuousMap.ofQuasicontinuousMap_apply,
        hh₀ x₀ (Finset.mem_insert_self x₀ F), ite_eq_left rfl]
    have hhCyl : h ∈ PointwiseQuasicontinuousMap.cylinder (l U) := by
      rw [PointwiseQuasicontinuousMap.mem_cylinder]
      intro p hp
      have hpF : p.1 ∈ F := List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hpne : p.1 ≠ x₀ := fun hpeq ↦ hx₀F (hpeq ▸ hpF)
      have hhp : h p.1 = f p.1 := by
        rw [PointwiseQuasicontinuousMap.ofQuasicontinuousMap_apply,
          hh₀ p.1 (Finset.mem_insert_of_mem hpF), ite_eq_right hpne]
      rw [hhp]
      exact (hlOpen U p hp).2
    have hhSub : h ∈ PointwiseQuasicontinuousMap.subbaseSet x₀ O := hU₀sub (hlCyl U hhCyl)
    rw [PointwiseQuasicontinuousMap.mem_subbaseSet, hhx₀] at hhSub
    exact hhSub rfl
  have hAcard : Cardinal.lift.{max u v} #A ≤ max Cardinal.aleph0 #↥ℬ := by
    have hUnion := Cardinal.mk_iUnion_le_lift (fun U : ↥ℬ ↦ (((l U).map Prod.fst).toFinset : Set X))
    have hUfin : (⨆ U : ↥ℬ, Cardinal.lift.{max u v} #(((l U).map Prod.fst).toFinset : Set X)) ≤
        Cardinal.aleph0 := by
      refine ciSup_le' fun U ↦ ?_
      exact Cardinal.lift_le_aleph0.mpr Cardinal.mk_lt_aleph0.le
    have hle1 : Cardinal.lift.{max u v} #A ≤ Cardinal.lift.{u} #↥ℬ * Cardinal.aleph0 :=
      hUnion.trans (mul_le_mul' le_rfl hUfin)
    have hliftB : Cardinal.lift.{u} #↥ℬ = #↥ℬ := Cardinal.lift_id' #↥ℬ
    rw [hliftB] at hle1
    have hle2 : #↥ℬ * Cardinal.aleph0 ≤ max Cardinal.aleph0 #↥ℬ * Cardinal.aleph0 :=
      mul_le_mul' (le_max_right _ _) le_rfl
    have hmul : max Cardinal.aleph0 #↥ℬ * Cardinal.aleph0 = max Cardinal.aleph0 #↥ℬ :=
      Cardinal.mul_eq_left (le_max_left _ _) (le_max_left _ _) Cardinal.aleph0_ne_zero
    exact hle1.trans (hle2.trans_eq hmul)
  have hXeq : Cardinal.lift.{v} #X = Cardinal.lift.{max u v} #A := by
    rw [hAuniv, Cardinal.mk_univ, Cardinal.lift_umax.{u, v}]
  calc
    Cardinal.lift.{v} #X = Cardinal.lift.{max u v} #A := hXeq
    _ ≤ max Cardinal.aleph0 #↥ℬ := hAcard
    _ ≤ char (PointwiseQuasicontinuousMap X Y) := by
      rw [hℬcard, char_eq_max]
      exact max_le_max le_rfl (pointCharacter_le_spaceCharacter f)

/-- Universe-polymorphic character formula for $Q_p(X, Y)$: if $X$ is a nonempty Hausdorff space
and $Y$ is a nontrivial $T_1$-space, then $\chi(Q_p(X, Y)) = \mathrm{lift}(\#X) \cdot
\mathrm{lift}(\chi(Y))$. -/
theorem char_pointwiseQuasicontinuousMap_lift (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [T2Space X] [Nontrivial Y]
    [T1Space Y] :
    char (PointwiseQuasicontinuousMap X Y) =
      Cardinal.lift.{v} #X * Cardinal.lift.{u} (char Y) := by
  refine le_antisymm (char_pointwiseQuasicontinuousMap_le_lift X Y) ?_
  have hX0 : Cardinal.lift.{v} #X ≠ 0 :=
    Cardinal.lift_eq_zero.not.mpr (Cardinal.mk_ne_zero X)
  have hYinf : Cardinal.aleph0 ≤ Cardinal.lift.{u} (char Y) :=
    Cardinal.aleph0_le_lift.mpr (aleph0_le_char Y)
  rw [Cardinal.mul_eq_max_of_aleph0_le_right hX0 hYinf]
  refine max_le (lift_mk_le_char_pointwiseQuasicontinuousMap X Y) ?_
  have hEmb : Cardinal.lift.{u} (spaceCharacter Y) ≤
      spaceCharacter (PointwiseQuasicontinuousMap X Y) := by
    have h := isEmbedding_spaceCharacter_lift_le
      (PointwiseQuasicontinuousMap.isEmbedding_constMap (X := X) (Y := Y))
    rw [Cardinal.lift_umax.{v, u}, Cardinal.lift_id'.{v, u}] at h
    exact h
  rw [char_eq_max, Cardinal.lift_max, Cardinal.lift_aleph0, char_eq_max]
  exact max_le_max le_rfl hEmb

/-- If $X$ is a nonempty Hausdorff space and $Y$ is a nontrivial $T_1$-space in the same universe,
then $\chi(Q_p(X, Y)) = |X| \cdot \chi(Y)$. -/
theorem char_pointwiseQuasicontinuousMap (X Y : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [T2Space X] [Nontrivial Y]
    [T1Space Y] :
    char (PointwiseQuasicontinuousMap X Y) = #X * char Y := by
  simpa using char_pointwiseQuasicontinuousMap_lift X Y

/-- For any Hausdorff space $X$ and nontrivial first-countable $T_1$-space $Y$, the space
$Q_p(X, Y)$ is first countable if and only if $X$ is countable. -/
theorem firstCountableTopology_pointwiseQuasicontinuousMap_iff (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [Nontrivial Y] [T1Space Y]
    [FirstCountableTopology Y] :
    FirstCountableTopology (PointwiseQuasicontinuousMap X Y) ↔ Countable X := by
  by_cases hX : Nonempty X
  · have hYchar : char Y = Cardinal.aleph0 := firstCountableTopology_iff_char_eq_aleph0.mp ‹_›
    rw [firstCountableTopology_iff_char_eq_aleph0, char_pointwiseQuasicontinuousMap_lift X Y,
      hYchar, Cardinal.lift_aleph0,
      Cardinal.mul_eq_max_of_aleph0_le_right
        (Cardinal.lift_eq_zero.not.mpr (Cardinal.mk_ne_zero X)) le_rfl]
    constructor
    · intro hmax
      exact Cardinal.mk_le_aleph0_iff.mp <|
        Cardinal.lift_le_aleph0.mp ((le_max_left _ _).trans_eq hmax)
    · intro hcnt
      have hle : Cardinal.lift.{v} #X ≤ Cardinal.aleph0 :=
        Cardinal.lift_le_aleph0.mpr (Cardinal.mk_le_aleph0_iff.mpr hcnt)
      exact max_eq_right hle
  · have hEmpty : IsEmpty X := not_nonempty_iff.mp hX
    exact iff_of_true inferInstance inferInstance

/-- Universe-polymorphic tightness upper bound: for a nonempty Hausdorff space $X$ and a
nontrivial $T_1$-space $Y$, $t(Q_p(X, Y)) \le \mathrm{lift}(\#X) \cdot \mathrm{lift}(\chi(Y))$. -/
theorem tight_pointwiseQuasicontinuousMap_le_lift (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [T2Space X] [Nontrivial Y]
    [T1Space Y] :
    tight (PointwiseQuasicontinuousMap X Y) ≤
      Cardinal.lift.{v} #X * Cardinal.lift.{u} (char Y) :=
  tight_le_char.trans_eq (char_pointwiseQuasicontinuousMap_lift X Y)

/-- For a nonempty Hausdorff space $X$ and a nontrivial $T_1$-space $Y$ in the same universe,
$t(Q_p(X, Y)) \le |X| \cdot \chi(Y)$. -/
theorem tight_pointwiseQuasicontinuousMap_le (X Y : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [T2Space X] [Nontrivial Y]
    [T1Space Y] :
    tight (PointwiseQuasicontinuousMap X Y) ≤ #X * char Y :=
  tight_le_char.trans_eq (char_pointwiseQuasicontinuousMap X Y)

/-! ### Theorem 3.8: Weak Lindelöf number and pseudocharacter of $Q_p(X, Y)$ -/

/-- Universe-polymorphic weak Lindelöf lower bound: for any regular space $X$ and nontrivial
$T_1$-space $Y$, $\mathrm{lift}(wl(X)) \le \psi(Q_p(X, Y))$. -/
theorem weakLindelofNum_le_pseudochar_pointwiseQuasicontinuousMap_lift (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X] [Nontrivial Y] [T1Space Y] :
    Cardinal.lift.{v} (weakLindelofNum X) ≤ pseudochar (PointwiseQuasicontinuousMap X Y) := by
  let κ : Cardinal.{max u v} := pseudochar (PointwiseQuasicontinuousMap X Y)
  have hκ_inf : Cardinal.aleph0 ≤ κ := aleph0_le_pseudochar _
  rw [weakLindelofNum_eq_max, Cardinal.lift_max, Cardinal.lift_aleph0]
  refine max_le hκ_inf ?_
  by_contra! hlt
  obtain ⟨κ', hκ'lt, hκ'eq⟩ := Cardinal.lt_lift_iff.mp hlt
  refine not_le_of_gt hκ'lt (weakLindelofDegree_le_iff.mpr fun 𝒰 h𝒰 ↦ ?_)
  obtain ⟨y₀, y₁, hyne⟩ := exists_pair_ne Y
  let h₀ : PointwiseQuasicontinuousMap X Y := PointwiseQuasicontinuousMap.const X y₀
  obtain ⟨γ, ⟨hγsub, hγinter⟩, hγcard⟩ := csInf_mem (nonempty_pointPseudocharacter_set h₀)
  have hγle : #γ ≤ κ := by
    rw [hγcard]
    refine (pointPseudocharacter_le_spacePseudocharacter h₀).trans ?_
    dsimp only [κ]
    rw [pseudochar_eq_max]
    exact le_max_right _ _
  choose l hlOpen hlCyl using fun V : ↥γ ↦
    (PointwiseQuasicontinuousMap.hasBasis_nhds_cylinder h₀).mem_iff.mp
      (let hV := mem_openNhds_iff.mp (hγsub V.2); hV.1.mem_nhds hV.2)
  let idx := Σ V : ↥γ, Fin (l V).length
  let pt : idx → X := fun p ↦ ((l p.1).get p.2).1
  choose U hU𝒰 hptU using fun p : idx ↦ h𝒰.exists_mem (pt p)
  let 𝒱 : Set (Set X) := Set.range U
  have hidx_card : #idx ≤ κ := by
    rw [Cardinal.mk_sigma]
    have h1 := Cardinal.sum_le_lift_mk_mul_iSup_lift (fun V : ↥γ ↦ #(Fin (l V).length))
    have hsup : (⨆ V : ↥γ, Cardinal.lift.{max u v} #(Fin (l V).length)) ≤ Cardinal.aleph0 := by
      refine ciSup_le' fun V ↦ ?_
      exact Cardinal.lift_le_aleph0.mpr Cardinal.mk_lt_aleph0.le
    rw [Cardinal.lift_id'] at h1
    have hmul : κ * Cardinal.aleph0 = κ :=
      Cardinal.mul_eq_left hκ_inf hκ_inf Cardinal.aleph0_ne_zero
    exact h1.trans ((mul_le_mul' hγle hsup).trans_eq hmul)
  have h𝒱card : #𝒱 ≤ κ' := by
    refine Cardinal.lift_le.{v}.mp ?_
    have h1 : Cardinal.lift.{max u v} #𝒱 ≤ Cardinal.lift.{u} #idx := Cardinal.mk_range_le_lift
    rw [Cardinal.lift_umax.{u, v}, Cardinal.lift_id'.{u, v}] at h1
    exact h1.trans (hidx_card.trans_eq hκ'eq.symm)
  refine ⟨𝒱, by rintro _ ⟨p, rfl⟩; exact hU𝒰 p, h𝒱card, ?_⟩
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro z
  by_contra hz
  obtain ⟨f, hfz, hfcl⟩ := exists_quasicontinuousMap_eq_of_isClosed isClosed_closure hz y₁ y₀
  let h : PointwiseQuasicontinuousMap X Y := PointwiseQuasicontinuousMap.ofQuasicontinuousMap f
  have hh_inter : h ∈ ⋂ V ∈ γ, V := by
    refine Set.mem_iInter₂.mpr fun V hVγ ↦ hlCyl ⟨V, hVγ⟩ ?_
    rw [PointwiseQuasicontinuousMap.mem_cylinder]
    intro q hq
    rcases List.mem_iff_get.mp hq with ⟨i, hi⟩
    let p : idx := ⟨⟨V, hVγ⟩, i⟩
    have hqpt : q.1 = pt p := congrArg Prod.fst hi.symm
    have hpt_mem : pt p ∈ closure (⋃₀ 𝒱) :=
      subset_closure (Set.mem_sUnion.mpr ⟨U p, Set.mem_range_self p, hptU p⟩)
    have hhq : h q.1 = y₀ := by
      rw [PointwiseQuasicontinuousMap.ofQuasicontinuousMap_apply, hqpt]
      exact hfcl (pt p) hpt_mem
    have h0q : h₀ q.1 = y₀ := PointwiseQuasicontinuousMap.const_apply y₀ q.1
    rw [hhq, ← h0q]
    exact (hlOpen ⟨V, hVγ⟩ q hq).2
  rw [hγinter, biInter_openNhds_eq_singleton h₀, Set.mem_singleton_iff] at hh_inter
  have hzeq : h z = h₀ z := congrArg (fun g : PointwiseQuasicontinuousMap X Y ↦ g z) hh_inter
  rw [PointwiseQuasicontinuousMap.ofQuasicontinuousMap_apply, hfz,
    PointwiseQuasicontinuousMap.const_apply] at hzeq
  exact hyne hzeq.symm

/-- For any regular space $X$ and nontrivial $T_1$-space $Y$ in the same universe,
$wl(X) \le \psi(Q_p(X, Y))$. -/
theorem weakLindelofNum_le_pseudochar_pointwiseQuasicontinuousMap (X Y : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X] [Nontrivial Y] [T1Space Y] :
    weakLindelofNum X ≤ pseudochar (PointwiseQuasicontinuousMap X Y) := by
  simpa using weakLindelofNum_le_pseudochar_pointwiseQuasicontinuousMap_lift X Y

end Papers.arxiv_2610_33506
