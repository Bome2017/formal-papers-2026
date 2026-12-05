module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Cremer, "Selecting the 7th
   Smallest of 16 Elements Takes Exactly 28 Comparisons", arXiv:2610.18740 (v1),
   https://arxiv.org/abs/2610.18740. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18740.Preliminaries
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Compatible Solutions, Down-Set Weights, and Single-Comparison Weight Evolution

Formalizes the first half of Section 5 (`\label{sec:lb}`) of Jonathan Cremer, *Selecting the 7th
Smallest of 16 Elements Takes Exactly 28 Comparisons* (`arXiv:2610.18740v1`):
1. Compatible solutions $C(P)$ (`IsCompatibleSolution`, `compatCount`), characterizations via lower
   sets of size $i - 1$ with minimal complement elements
   (`isCompatibleSolution_iff_downSet_minimal`) and initial lower sets of size $i$ with maximal
   elements (`isCompatibleSolution_iff_initial_maximal`), and the compatible-solution leaf/depth
   lower bound (`compatCount_le_numLeaves`, `clog_compatCount_le_posetSelectionComplexity`).
2. Sized down-sets $\mathcal{D}_j(P)$ (`IsSizedDownSet`), extremal counts $b_P(L), a_P(A)$ (`bVal`,
   `aVal`), fiber sum identities $|C(P)| = \sum_L (b(L) + 1) = \sum_A (a(A) + 1)$
   (`compatCount_eq_sum_bVal`, `compatCount_eq_sum_aVal`), and the Fussenegger--Gabow and combined
   weights $\mathrm{FG}, \mathrm{FG}^\delta, \Phi^*, \psi_L, \psi^\delta_A$ (`fgWeight`,
   `fgDualWeight`, `phiStar`, `phiStarInt`, `psiLower`, `psiInitial`).
3. Single-comparison evolution of $\psi_L$ and $\psi^\delta_A$ (`lem_world_lower`,
   `lem_world_initial`).

## Source correspondence
`selection-7-of-16.tex` (`arXiv:2610.18740v1`, `\label{sec:lb}`,
lines 382--458): lines 386--395 (`IsCompatibleSolution`, `compatCount`,
`isCompatibleSolution_iff_downSet_minimal`, `isCompatibleSolution_iff_initial_maximal`,
`compatCount_le_numLeaves`, `clog_compatCount_le_posetSelectionComplexity`), lines 397--427
(`IsSizedDownSet`, `bVal`, `aVal`, `compatCount_eq_sum_bVal`, `compatCount_eq_sum_aVal`, `fgWeight`,
`fgDualWeight`, `phiStar`, `phiStarInt`, `psiLower`, `psiInitial`), Lemma 4 `\label{lem:world}`,
lines 429--458 (`lem_world_lower`, `lem_world_initial`).
-/

@[expose] public section
universe u
namespace Papers.arxiv_2610_18740
open Order

private lemma po_lt_irrefl' {α : Type u} (P : PartialOrder α) (x : α) : ¬ P.lt x x :=
  @lt_irrefl α P.toPreorder x
private lemma po_lt_trans' {α : Type u} (P : PartialOrder α) {x y z : α} :
    P.lt x y → P.lt y z → P.lt x z := @lt_trans α P.toPreorder _ _ _

section CompatibleSolutions
variable {α : Type u} [Fintype α]

/-- A triple $s = (L, e, U)$ is a compatible solution for $(P, i)$ if $|L| = i - 1$, $1 \le i \le
|\alpha|$, and some linear extension of $P$ lists $L$, then $e$, then $U$. -/
def IsCompatibleSolution (P : PartialOrder α) (i : ℕ) (s : Set α × α × Set α) : Prop :=
  s.1.ncard = i - 1 ∧ ∃ (hi : 1 ≤ i ∧ i ≤ Fintype.card α) (σ : Fin (Fintype.card α) ≃ α),
    @Equiv.IsLinearExtension _ _ _ P.toLE σ ∧
    s.1 = {x : α | σ.symm x < ⟨i - 1, by omega⟩} ∧
    s.2.1 = σ ⟨i - 1, by omega⟩ ∧
    s.2.2 = {x : α | ⟨i - 1, by omega⟩ < σ.symm x}

@[simp, grind =] lemma isCompatibleSolution_iff {P : PartialOrder α} {i : ℕ}
    {s : Set α × α × Set α} : IsCompatibleSolution P i s ↔
      s.1.ncard = i - 1 ∧ ∃ (hi : 1 ≤ i ∧ i ≤ Fintype.card α) (σ : Fin (Fintype.card α) ≃ α),
        @Equiv.IsLinearExtension _ _ _ P.toLE σ ∧
        s.1 = {x : α | σ.symm x < ⟨i - 1, by omega⟩} ∧
        s.2.1 = σ ⟨i - 1, by omega⟩ ∧
        s.2.2 = {x : α | ⟨i - 1, by omega⟩ < σ.symm x} := Iff.rfl

/-- Number $|C(P)|$ of compatible solutions for $(P, i)$. -/
noncomputable def compatCount (P : PartialOrder α) (i : ℕ) : ℕ :=
  Nat.card {s : Set α × α × Set α // IsCompatibleSolution P i s}

lemma compatCount_def (P : PartialOrder α) (i : ℕ) :
    compatCount P i = Nat.card {s : Set α × α × Set α // IsCompatibleSolution P i s} := rfl

lemma compatCount_eq_ncard (P : PartialOrder α) (i : ℕ) :
    compatCount P i = {s : Set α × α × Set α | IsCompatibleSolution P i s}.ncard :=
  Nat.card_coe_set_eq {s : Set α × α × Set α | IsCompatibleSolution P i s}

lemma compatCount_eq_card_toFinset (P : PartialOrder α) (i : ℕ) :
    compatCount P i =
      {s : Set α × α × Set α | IsCompatibleSolution P i s}.toFinite.toFinset.card := by
  rw [compatCount_eq_ncard, Set.ncard_eq_toFinset_card]

/-- Characterization of compatible solutions via lower sets of size $i - 1$ and minimal elements of
the complement. -/
theorem isCompatibleSolution_iff_downSet_minimal (P : PartialOrder α) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) {L : Set α} {x : α} {U : Set α} :
    IsCompatibleSolution P i (L, x, U) ↔
      @IsLowerSet α P.toLE L ∧ L.ncard = i - 1 ∧
        @Minimal α P.toLE (· ∈ Lᶜ) x ∧ U = (L ∪ {x})ᶜ := by
  refine ⟨fun ⟨hcard, _, σ, hσ, hL, hx, hU⟩ ↦ ?_, fun ⟨hL, hcard, hmin, hU⟩ ↦ ?_⟩
  · let k : Fin (Fintype.card α) := ⟨i - 1, by omega⟩
    have hL' : L = {y : α | σ.symm y < k} := hL
    have hx' : x = σ k := hx
    have hU' : U = {y : α | k < σ.symm y} := hU
    refine ⟨fun a b hba ha ↦ ?_, hcard, ⟨?_, fun y hy hyx ↦ ?_⟩, ?_⟩
    · rw [hL'] at ha ⊢
      exact lt_of_le_of_lt (@Equiv.IsLinearExtension.symm_le_of_le _ _ _ P.toLE σ hσ b a hba) ha
    · rw [hL', hx']; simp
    · have hge : k ≤ σ.symm y := not_lt.mp (by simpa [hL'] using hy)
      have hle : σ.symm y ≤ k := by
        simpa [hx'] using @Equiv.IsLinearExtension.symm_le_of_le _ _ _ P.toLE σ hσ y x hyx
      have hy_eq : y = x := by rw [hx']; exact (σ.eq_symm_apply.mp (le_antisymm hge hle)).symm
      exact hy_eq ▸ P.le_refl x
    · ext y; simp only [hU', hL', hx', Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_singleton_iff, not_or, not_lt]
      exact ⟨fun h ↦ ⟨h.le, fun heq ↦ h.ne' (by simp [heq])⟩,
        fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle fun heq ↦ hne (σ.eq_symm_apply.mp heq).symm⟩
  · obtain ⟨hlt, σ, hσ, hL_eq, hx_eq, hU_eq⟩ :=
      exists_isLinearExtension_of_isLowerSet_minimal P hL hmin
    have hfin : (⟨L.ncard, hlt⟩ : Fin (Fintype.card α)) = ⟨i - 1, by omega⟩ := Fin.ext hcard
    rw [hfin] at hL_eq hx_eq hU_eq
    exact ⟨hcard, ⟨hi1, hi2⟩, σ, hσ, hL_eq, hx_eq.symm, hU.trans hU_eq⟩

/-- Dual characterization of compatible solutions via initial lower sets $L \cup \{x\}$ of size $i$
and their maximal elements. -/
theorem isCompatibleSolution_iff_initial_maximal (P : PartialOrder α) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) {L : Set α} {x : α} {U : Set α} :
    IsCompatibleSolution P i (L, x, U) ↔
      @IsLowerSet α P.toLE (L ∪ {x}) ∧ (L ∪ {x}).ncard = i ∧
        x ∉ L ∧ @Maximal α P.toLE (· ∈ L ∪ {x}) x ∧ U = (L ∪ {x})ᶜ := by
  rw [isCompatibleSolution_iff_downSet_minimal P hi1 hi2]
  refine ⟨fun ⟨hL, hcard, hmin, hU⟩ ↦ ?_, fun ⟨hA, hcard, hxL, hmax, hU⟩ ↦ ?_⟩
  · have hxL : x ∉ L := hmin.prop
    have hcardA : (L ∪ {x}).ncard = i := by
      rw [Set.ncard_union_eq (Set.disjoint_singleton_right.mpr hxL), Set.ncard_singleton, hcard]
      omega
    refine ⟨fun a b hba ha ↦ ?_, hcardA, hxL, ⟨Or.inr rfl, fun y hy hxy ↦ ?_⟩, hU⟩
    · rcases ha with haL | ha_eq
      · exact Or.inl (hL hba haL)
      · rw [Set.mem_singleton_iff.mp ha_eq] at hba
        by_cases hbL : b ∈ L
        · exact Or.inl hbL
        · exact Or.inr (P.le_antisymm b x hba (hmin.2 hbL hba))
    · rcases hy with hyL | hy_eq
      · exact (hxL (hL hxy hyL)).elim
      · exact Set.mem_singleton_iff.mp hy_eq ▸ P.le_refl x
  · have hcardL : L.ncard = i - 1 := by
      rw [Set.ncard_union_eq (Set.disjoint_singleton_right.mpr hxL), Set.ncard_singleton] at hcard
      omega
    have hL : @IsLowerSet α P.toLE L := fun a b hba haL ↦ by
      rcases hA hba (Or.inl haL) with hbL | hb_eq
      · exact hbL
      · have hbx : b = x := Set.mem_singleton_iff.mp hb_eq
        have hxa : P.le x a := hbx ▸ hba
        exact (hxL (P.le_antisymm x a hxa (hmax.2 (Or.inl haL) hxa) ▸ haL)).elim
    refine ⟨hL, hcardL, ⟨hxL, fun y hyL hyx ↦ ?_⟩, hU⟩
    rcases hA hyx (Or.inr rfl) with hy_in | hy_eq
    exacts [(hyL hy_in).elim, Set.mem_singleton_iff.mp hy_eq ▸ P.le_refl x]

/-- Reconstructing a compatible solution from an initial lower set $A$ of size $i$ and a maximal
element $x \in A$. -/
theorem isCompatibleSolution_sdiff_singleton_iff (P : PartialOrder α) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) {A : Set α} {x : α} :
    IsCompatibleSolution P i (A \ {x}, x, Aᶜ) ↔
      @IsLowerSet α P.toLE A ∧ A.ncard = i ∧ @Maximal α P.toLE (· ∈ A) x := by
  rw [isCompatibleSolution_iff_initial_maximal P hi1 hi2]
  refine ⟨fun ⟨hA, hcard, _, hmax, hU⟩ ↦ ?_, fun ⟨hA, hcard, hmax⟩ ↦ ?_⟩
  · have hxA : x ∈ A := by
      by_contra hxnot
      have hxcompl : x ∈ Aᶜ := hxnot
      rw [hU] at hxcompl; exact hxcompl (Or.inr rfl)
    have hu : A \ {x} ∪ {x} = A := Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hxA)
    rw [hu] at hA hcard hmax; exact ⟨hA, hcard, hmax⟩
  · have hu : A \ {x} ∪ {x} = A :=
      Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hmax.prop)
    rw [hu]; exact ⟨hA, hcard, fun h ↦ h.2 rfl, hmax, rfl⟩

lemma isCompatibleSolution_mono {P Q : PartialOrder α} (hPQ : ∀ u v, P.le u v → Q.le u v)
    {i : ℕ} {s : Set α × α × Set α} (hs : IsCompatibleSolution Q i s) :
    IsCompatibleSolution P i s := by
  obtain ⟨hcard, hi, σ, hσ, h1, h2, h3⟩ := hs
  exact ⟨hcard, hi, σ, fun _ _ h ↦ hσ (hPQ _ _ h), h1, h2, h3⟩

lemma isCompatibleSolution_addComparison_or {P : PartialOrder α} {x y : α}
    (hxy : Incomparable P x y) {i : ℕ} {s : Set α × α × Set α}
    (hs : IsCompatibleSolution P i s) :
    IsCompatibleSolution (addComparison P hxy.2) i s ∨
      IsCompatibleSolution (addComparison P hxy.1) i s := by
  obtain ⟨hcard, hi, σ, hσ, h1, h2, h3⟩ := hs
  rcases le_total (σ.symm x) (σ.symm y) with hle | hge
  · exact Or.inl ⟨hcard, hi, σ, (isLinearExtension_addComparison_iff P hxy.2 σ).mpr ⟨hσ, hle⟩,
      h1, h2, h3⟩
  · exact Or.inr ⟨hcard, hi, σ, (isLinearExtension_addComparison_iff P hxy.1 σ).mpr ⟨hσ, hge⟩,
      h1, h2, h3⟩

/-- At a solved leaf `ComparisonTree.leaf e` selecting rank $i$, the unique compatible solution is
$(\{x \mid x <_P e\}, e, \{x \mid e <_P x\})$ and $|C(P)| = 1$. -/
theorem compatCount_eq_one_of_leaf_selectsRank {P : PartialOrder α} {i : ℕ} {e : α}
    (hsel : (ComparisonTree.leaf e).SelectsRank P i) :
    {s : Set α × α × Set α | IsCompatibleSolution P i s} =
      {({x : α | P.lt x e}, e, {x : α | P.lt e x})} ∧ compatCount P i = 1 := by
  obtain ⟨hi1, hi2, hpred, hsucc⟩ := (leaf_selectsRank_iff P i e).mp hsel
  let D : Set α := {x : α | P.lt x e}; let U : Set α := {x : α | P.lt e x}
  have hdisj_De : Disjoint D {e} := Set.disjoint_singleton_right.mpr (po_lt_irrefl' P e)
  have hdisj_DU : Disjoint (D ∪ {e}) U := Set.disjoint_left.mpr fun x hx hxU ↦
    hx.elim (fun hxD ↦ po_lt_irrefl' P x (po_lt_trans' P hxD hxU)) fun hxe ↦
      po_lt_irrefl' P x (by dsimp [U] at hxU; rwa [← Set.mem_singleton_iff.mp hxe] at hxU)
  have hpart : D ∪ {e} ∪ U = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ _) <| by
    rw [Set.ncard_union_eq hdisj_DU, Set.ncard_union_eq hdisj_De, Set.ncard_singleton, hpred,
      hsucc, Set.ncard_univ, Nat.card_eq_fintype_card]; omega
  have hU_compl : U = (D ∪ {e})ᶜ := by
    ext x; refine ⟨fun hxU hxDe ↦ Set.disjoint_left.mp hdisj_DU hxDe hxU, fun hxnot ↦ ?_⟩
    exact (hpart.symm ▸ Set.mem_univ x : x ∈ D ∪ {e} ∪ U).resolve_left hxnot
  have hset : {s : Set α × α × Set α | IsCompatibleSolution P i s} = {(D, e, U)} := by
    ext ⟨L, z, W⟩; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    refine ⟨fun ⟨_, _, σ, hσ, hL, hz, hW⟩ ↦ ?_, ?_⟩
    · change L = _ at hL; change z = _ at hz; change W = _ at hW
      have hev := hsel.eval_eq σ hσ; rw [ComparisonTree.eval_leaf] at hev
      have hz_eq : z = e := hz.trans hev.symm
      have hsymm_e : σ.symm e = ⟨i - 1, by omega⟩ := (σ.eq_symm_apply.mpr hev.symm).symm
      have hL_eq : L = D := by
        rw [hL]; ext x; simp only [Set.mem_ofPred_eq, ← hsymm_e, D]
        refine ⟨fun hlt ↦ ?_, fun hlt ↦ @Equiv.IsLinearExtension.symm_lt_of_lt _ _ _ P σ hσ x e hlt⟩
        rcases (hpart.symm ▸ Set.mem_univ x : x ∈ D ∪ {e} ∪ U) with (hxD | rfl) | hxU
        exacts [hxD, (lt_irrefl _ hlt).elim,
          (lt_asymm hlt (@Equiv.IsLinearExtension.symm_lt_of_lt _ _ _ P σ hσ e x hxU)).elim]
      have hW_eq : W = U := by
        rw [hW, hU_compl, ← hL_eq, hL]; ext x
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff,
          not_or, not_lt, ← hsymm_e]
        exact ⟨fun h ↦ ⟨h.le, fun hxe ↦ h.ne' (congr_arg σ.symm hxe)⟩,
          fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle fun h ↦ hne (σ.symm.injective h.symm)⟩
      exact ⟨hL_eq, hz_eq, hW_eq⟩
    · rintro ⟨hL, hz, hW⟩; rw [hL, hz, hW]
      obtain ⟨σ, hσ⟩ := @Equiv.exists_isLinearExtension α P _
      have hev := hsel.eval_eq σ hσ; rw [ComparisonTree.eval_leaf] at hev
      have hsymm_e : σ.symm e = ⟨i - 1, by omega⟩ := (σ.eq_symm_apply.mpr hev.symm).symm
      have hD_eq : D = {x : α | σ.symm x < ⟨i - 1, by omega⟩} := by
        ext x; simp only [Set.mem_ofPred_eq, ← hsymm_e, D]
        refine ⟨fun hlt ↦ @Equiv.IsLinearExtension.symm_lt_of_lt _ _ _ P σ hσ x e hlt, fun hlt ↦ ?_⟩
        rcases (hpart.symm ▸ Set.mem_univ x : x ∈ D ∪ {e} ∪ U) with (hxD | rfl) | hxU
        exacts [hxD, (lt_irrefl _ hlt).elim,
          (lt_asymm hlt (@Equiv.IsLinearExtension.symm_lt_of_lt _ _ _ P σ hσ e x hxU)).elim]
      refine ⟨hpred, ⟨hi1, hi2⟩, σ, hσ, hD_eq, hev, ?_⟩
      change U = {x : α | ⟨i - 1, by omega⟩ < σ.symm x}
      rw [hU_compl, hD_eq]; ext x
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff,
        not_or, not_lt, ← hsymm_e]
      exact ⟨fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle fun h ↦ hne (σ.symm.injective h.symm),
        fun h ↦ ⟨h.le, fun hxe ↦ h.ne' (congr_arg σ.symm hxe)⟩⟩
  exact ⟨hset, by rw [compatCount_eq_ncard, hset, Set.ncard_singleton]⟩

/-- Every comparison tree selecting rank $i$ on $P$ has at least $|C(P)|$ leaves. -/
theorem compatCount_le_numLeaves {P : PartialOrder α} {i : ℕ} {T : ComparisonTree α}
    (hsel : T.SelectsRank P i) : compatCount P i ≤ T.numLeaves := by
  induction T generalizing P with
  | leaf e => rw [(compatCount_eq_one_of_leaf_selectsRank hsel).2, ComparisonTree.numLeaves_leaf]
  | node a b l r ihl ihr =>
    obtain ⟨hi1, hi2⟩ := hsel.1
    by_cases hab : Incomparable P a b
    · have hl : l.SelectsRank (addComparison P hab.2) i :=
        ComparisonTree.selectsRank_iff.mpr ⟨⟨hi1, hi2⟩, fun σ hσ ↦ by
          obtain ⟨hσP, hlt⟩ := (isLinearExtension_addComparison_iff_lt P hab.2 σ).mp hσ
          have hev := hsel.eval_eq σ hσP; rwa [ComparisonTree.eval_node, decide_eq_true hlt] at hev⟩
      have hr : r.SelectsRank (addComparison P hab.1) i :=
        ComparisonTree.selectsRank_iff.mpr ⟨⟨hi1, hi2⟩, fun σ hσ ↦ by
          obtain ⟨hσP, hba⟩ := (isLinearExtension_addComparison_iff P hab.1 σ).mp hσ
          have hev := hsel.eval_eq σ hσP
          rwa [ComparisonTree.eval_node, decide_eq_false (not_lt_of_ge hba)] at hev⟩
      have hsub : {s | IsCompatibleSolution P i s} ⊆
          {s | IsCompatibleSolution (addComparison P hab.2) i s} ∪
            {s | IsCompatibleSolution (addComparison P hab.1) i s} :=
        fun _ hs ↦ isCompatibleSolution_addComparison_or hab hs
      have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      rw [← compatCount_eq_ncard, ← compatCount_eq_ncard, ← compatCount_eq_ncard] at hle
      exact hle.trans (Nat.add_le_add (ihl hl) (ihr hr))
    · classical
      by_cases hba : P.le b a
      · have hr : r.SelectsRank P i := ComparisonTree.selectsRank_iff.mpr ⟨⟨hi1, hi2⟩, fun σ hσ ↦ by
          have hle := @Equiv.IsLinearExtension.symm_le_of_le _ _ _ P.toLE σ hσ b a hba
          have hev := hsel.eval_eq σ hσ
          rwa [ComparisonTree.eval_node, decide_eq_false (not_lt_of_ge hle)] at hev⟩
        exact (ihr hr).trans (Nat.le_add_left _ _)
      · have hab_lt : P.lt a b := (P.lt_iff_le_not_ge a b).mpr
          ⟨Decidable.byContradiction fun hn ↦ hab ⟨hn, hba⟩, hba⟩
        have hl : l.SelectsRank P i := ComparisonTree.selectsRank_iff.mpr ⟨⟨hi1, hi2⟩, fun σ hσ ↦ by
          have hlt := @Equiv.IsLinearExtension.symm_lt_of_lt _ _ _ P σ hσ a b hab_lt
          have hev := hsel.eval_eq σ hσ; rwa [ComparisonTree.eval_node, decide_eq_true hlt] at hev⟩
        exact (ihl hl).trans (Nat.le_add_right _ _)

/-- Compatible-solution lower bound: $\lceil \log_2 |C(P)| \rceil \le V_i(P)$ for
$1 \le i \le |\alpha|$. -/
theorem clog_compatCount_le_posetSelectionComplexity (P : PartialOrder α) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) :
    Nat.clog 2 (compatCount P i) ≤ posetSelectionComplexity P i := by
  obtain ⟨T, hsel, hd⟩ := exists_selectsRank_depth_eq_posetSelectionComplexity P hi1 hi2
  rw [← hd, Nat.clog_le_iff_le_pow one_lt_two]
  exact (compatCount_le_numLeaves hsel).trans T.numLeaves_le_two_pow_depth
end CompatibleSolutions

section Weights
/-- Predicate $S \in \mathcal{D}_j(P)$: $S$ is a lower set of $P$ with $|S| = j$. -/
def IsSizedDownSet {α : Type u} (P : PartialOrder α) (j : ℕ) (S : Set α) : Prop :=
  @IsLowerSet α P.toLE S ∧ S.ncard = j

@[simp, grind =] lemma isSizedDownSet_iff {α : Type u} {P : PartialOrder α} {j : ℕ} {S : Set α} :
    IsSizedDownSet P j S ↔ @IsLowerSet α P.toLE S ∧ S.ncard = j := Iff.rfl

/-- Number of minimal elements of $\alpha \setminus L$ in $P$, minus one ($b_P(L)$). -/
noncomputable def bVal {α : Type u} (P : PartialOrder α) (L : Set α) : ℕ :=
  {x : α | @Minimal α P.toLE (· ∈ Lᶜ) x}.ncard - 1

lemma bVal_def {α : Type u} (P : PartialOrder α) (L : Set α) :
    bVal P L = {x : α | @Minimal α P.toLE (· ∈ Lᶜ) x}.ncard - 1 := rfl

/-- Number of maximal elements of $A$ in $P$, minus one ($a_P(A)$). -/
noncomputable def aVal {α : Type u} (P : PartialOrder α) (A : Set α) : ℕ :=
  {x : α | @Maximal α P.toLE (· ∈ A) x}.ncard - 1

lemma aVal_def {α : Type u} (P : PartialOrder α) (A : Set α) :
    aVal P A = {x : α | @Maximal α P.toLE (· ∈ A) x}.ncard - 1 := rfl

/-- Contribution $\psi_L(Q)$ of a set $L$ in a partial order $Q$: $2^{b_Q(L)}$ if $L$ is a lower
set of $Q$, and $0$ otherwise. -/
noncomputable def psiLower {α : Type u} (Q : PartialOrder α) (L : Set α) : ℕ := by
  classical exact if @IsLowerSet α Q.toLE L then 2 ^ bVal Q L else 0

lemma psiLower_of_isLowerSet {α : Type u} {Q : PartialOrder α} {L : Set α}
    (hL : @IsLowerSet α Q.toLE L) : psiLower Q L = 2 ^ bVal Q L := by
  classical rw [psiLower, ite_eq_left hL]

lemma psiLower_of_not_isLowerSet {α : Type u} {Q : PartialOrder α} {L : Set α}
    (hL : ¬ @IsLowerSet α Q.toLE L) : psiLower Q L = 0 := by
  classical rw [psiLower, ite_eq_right hL]

/-- Dual contribution $\psi^\delta_A(Q)$ of an initial set $A$ in $Q$: $2^{a_Q(A)}$ if $A$ is a
lower set of $Q$, and $0$ otherwise. -/
noncomputable def psiInitial {α : Type u} (Q : PartialOrder α) (A : Set α) : ℕ := by
  classical exact if @IsLowerSet α Q.toLE A then 2 ^ aVal Q A else 0

lemma psiInitial_of_isLowerSet {α : Type u} {Q : PartialOrder α} {A : Set α}
    (hA : @IsLowerSet α Q.toLE A) : psiInitial Q A = 2 ^ aVal Q A := by
  classical rw [psiInitial, ite_eq_left hA]

lemma psiInitial_of_not_isLowerSet {α : Type u} {Q : PartialOrder α} {A : Set α}
    (hA : ¬ @IsLowerSet α Q.toLE A) : psiInitial Q A = 0 := by
  classical rw [psiInitial, ite_eq_right hA]

section FiniteSetHelpers
variable {α : Type u} [Finite α]

lemma ncard_minimal_compl_pos (P : PartialOrder α) {L : Set α} (hne : Lᶜ.Nonempty) :
    1 ≤ {x : α | @Minimal α P.toLE (· ∈ Lᶜ) x}.ncard := by
  obtain ⟨z, hz⟩ := @Set.Finite.exists_minimal α P.toLE
    ⟨fun a b c h1 h2 ↦ P.le_trans c b a h2 h1⟩ Lᶜ (Set.toFinite _) hne
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨z, hz⟩

lemma bVal_add_one (P : PartialOrder α) {L : Set α} (hne : Lᶜ.Nonempty) :
    bVal P L + 1 = {x : α | @Minimal α P.toLE (· ∈ Lᶜ) x}.ncard := by
  have := ncard_minimal_compl_pos P hne; rw [bVal_def]; omega

lemma ncard_maximal_pos (P : PartialOrder α) {A : Set α} (hne : A.Nonempty) :
    1 ≤ {x : α | @Maximal α P.toLE (· ∈ A) x}.ncard := by
  obtain ⟨z, hz⟩ := @Set.Finite.exists_maximal α P.toLE ⟨P.le_trans⟩ A (Set.toFinite _) hne
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨z, hz⟩

lemma aVal_add_one (P : PartialOrder α) {A : Set α} (hne : A.Nonempty) :
    aVal P A + 1 = {x : α | @Maximal α P.toLE (· ∈ A) x}.ncard := by
  have := ncard_maximal_pos P hne; rw [aVal_def]; omega
end FiniteSetHelpers

section FintypeWeights
variable {α : Type u} [Fintype α]

lemma bVal_add_one_of_ncard_lt (P : PartialOrder α) {L : Set α} (hlt : L.ncard < Fintype.card α) :
    bVal P L + 1 = {x : α | @Minimal α P.toLE (· ∈ Lᶜ) x}.ncard := by
  refine bVal_add_one P (Set.nonempty_iff_ne_empty.mpr fun hemp ↦ ?_)
  have hluniv : L = Set.univ := Set.compl_empty_iff.mp hemp
  rw [hluniv, Set.ncard_univ, Nat.card_eq_fintype_card] at hlt; omega

/-- Fussenegger--Gabow lower-set weight $\mathrm{FG}(P) = \sum_{L \in \mathcal{D}_{i-1}(P)}
2^{b_P(L)}$. -/
noncomputable def fgWeight (P : PartialOrder α) (i : ℕ) : ℕ :=
  ∑ L ∈ {L : Set α | IsSizedDownSet P (i - 1) L}.toFinite.toFinset, 2 ^ bVal P L

lemma fgWeight_def (P : PartialOrder α) (i : ℕ) :
    fgWeight P i =
      ∑ L ∈ {L : Set α | IsSizedDownSet P (i - 1) L}.toFinite.toFinset, 2 ^ bVal P L := rfl

/-- Dual Fussenegger--Gabow initial-set weight $\mathrm{FG}^\delta(P) =
\sum_{A \in \mathcal{D}_i(P)} 2^{a_P(A)}$. -/
noncomputable def fgDualWeight (P : PartialOrder α) (i : ℕ) : ℕ :=
  ∑ A ∈ {A : Set α | IsSizedDownSet P i A}.toFinite.toFinset, 2 ^ aVal P A

lemma fgDualWeight_def (P : PartialOrder α) (i : ℕ) :
    fgDualWeight P i =
      ∑ A ∈ {A : Set α | IsSizedDownSet P i A}.toFinite.toFinset, 2 ^ aVal P A := rfl

/-- When $Q$ extends $P$, $\mathrm{FG}(Q)$ equals the sum of $\psi_L(Q)$ over
$\mathcal{D}_{i-1}(P)$. -/
theorem fgWeight_eq_sum_psiLower_of_le {P Q : PartialOrder α} (hPQ : ∀ u v, P.le u v → Q.le u v)
    (i : ℕ) : fgWeight Q i =
      ∑ L ∈ {L : Set α | IsSizedDownSet P (i - 1) L}.toFinite.toFinset, psiLower Q L := by
  rw [fgWeight_def]
  have hcongr : ∑ L ∈ {L : Set α | IsSizedDownSet Q (i - 1) L}.toFinite.toFinset, 2 ^ bVal Q L =
      ∑ L ∈ {L : Set α | IsSizedDownSet Q (i - 1) L}.toFinite.toFinset, psiLower Q L :=
    Finset.sum_congr rfl fun L hL ↦
      (psiLower_of_isLowerSet ((Set.Finite.mem_toFinset _).mp hL).1).symm
  rw [hcongr]
  refine Finset.sum_subset (fun L hL ↦ ?_) (fun L hLP hLQ ↦ ?_)
  · obtain ⟨hLQ, hcard⟩ := (Set.Finite.mem_toFinset _).mp hL
    exact (Set.Finite.mem_toFinset _).mpr ⟨fun a b hba ha ↦ hLQ (hPQ b a hba) ha, hcard⟩
  · obtain ⟨_, hcard⟩ := (Set.Finite.mem_toFinset _).mp hLP
    exact psiLower_of_not_isLowerSet fun h ↦ hLQ ((Set.Finite.mem_toFinset _).mpr ⟨h, hcard⟩)

/-- When $Q$ extends $P$, $\mathrm{FG}^\delta(Q)$ equals the sum of $\psi^\delta_A(Q)$ over
$\mathcal{D}_i(P)$. -/
theorem fgDualWeight_eq_sum_psiInitial_of_le {P Q : PartialOrder α}
    (hPQ : ∀ u v, P.le u v → Q.le u v) (i : ℕ) : fgDualWeight Q i =
      ∑ A ∈ {A : Set α | IsSizedDownSet P i A}.toFinite.toFinset, psiInitial Q A := by
  rw [fgDualWeight_def]
  have hcongr : ∑ A ∈ {A : Set α | IsSizedDownSet Q i A}.toFinite.toFinset, 2 ^ aVal Q A =
      ∑ A ∈ {A : Set α | IsSizedDownSet Q i A}.toFinite.toFinset, psiInitial Q A :=
    Finset.sum_congr rfl fun A hA ↦
      (psiInitial_of_isLowerSet ((Set.Finite.mem_toFinset _).mp hA).1).symm
  rw [hcongr]
  refine Finset.sum_subset (fun A hA ↦ ?_) (fun A hAP hAQ ↦ ?_)
  · obtain ⟨hAQ, hcard⟩ := (Set.Finite.mem_toFinset _).mp hA
    exact (Set.Finite.mem_toFinset _).mpr ⟨fun a b hba ha ↦ hAQ (hPQ b a hba) ha, hcard⟩
  · obtain ⟨_, hcard⟩ := (Set.Finite.mem_toFinset _).mp hAP
    exact psiInitial_of_not_isLowerSet fun h ↦ hAQ ((Set.Finite.mem_toFinset _).mpr ⟨h, hcard⟩)

/-- Fiber sum identity $|C(P)| = \sum_{L \in \mathcal{D}_{i-1}(P)} (b_P(L) + 1)$ for
$1 \le i \le |\alpha|$. -/
theorem compatCount_eq_sum_bVal (P : PartialOrder α) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) : compatCount P i =
      ∑ L ∈ {L : Set α | IsSizedDownSet P (i - 1) L}.toFinite.toFinset, (bVal P L + 1) := by
  classical
  rw [compatCount_eq_card_toFinset]
  let C := {s : Set α × α × Set α | IsCompatibleSolution P i s}.toFinite.toFinset
  let D := {L : Set α | IsSizedDownSet P (i - 1) L}.toFinite.toFinset
  have hmaps : ∀ s ∈ C, s.1 ∈ D := fun ⟨L, x, U⟩ hs ↦ by
    obtain ⟨hL, hcard, _, _⟩ :=
      (isCompatibleSolution_iff_downSet_minimal P hi1 hi2).mp ((Set.Finite.mem_toFinset _).mp hs)
    exact (Set.Finite.mem_toFinset _).mpr ⟨hL, hcard⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun L hL ↦ ?_
  obtain ⟨hL_low, hL_card⟩ := (Set.Finite.mem_toFinset _).mp hL
  rw [bVal_add_one_of_ncard_lt P (by omega : L.ncard < Fintype.card α), Set.ncard_eq_toFinset_card]
  refine Finset.card_bij (fun s _ ↦ s.2.1) (fun ⟨L', x, U⟩ hs ↦ ?_) (fun ⟨L₁, x₁, U₁⟩ hs₁
      ⟨L₂, x₂, U₂⟩ hs₂ h ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨hsC, rfl⟩ := Finset.mem_filter.mp hs
    obtain ⟨_, _, hmin, _⟩ :=
      (isCompatibleSolution_iff_downSet_minimal P hi1 hi2).mp ((Set.Finite.mem_toFinset _).mp hsC)
    exact (Set.Finite.mem_toFinset _).mpr hmin
  · obtain ⟨hsC₁, rfl⟩ := Finset.mem_filter.mp hs₁
    obtain ⟨hsC₂, rfl⟩ := Finset.mem_filter.mp hs₂
    dsimp at h; subst h
    obtain ⟨_, _, _, hU₁⟩ :=
      (isCompatibleSolution_iff_downSet_minimal P hi1 hi2).mp ((Set.Finite.mem_toFinset _).mp hsC₁)
    obtain ⟨_, _, _, hU₂⟩ :=
      (isCompatibleSolution_iff_downSet_minimal P hi1 hi2).mp ((Set.Finite.mem_toFinset _).mp hsC₂)
    rw [hU₁, hU₂]
  · have hmin : @Minimal α P.toLE (· ∈ Lᶜ) x := (Set.Finite.mem_toFinset _).mp hx
    refine ⟨(L, x, (L ∪ {x})ᶜ), Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
      ((isCompatibleSolution_iff_downSet_minimal P hi1 hi2).mpr ⟨hL_low, hL_card, hmin, rfl⟩),
      rfl⟩, rfl⟩

/-- Dual fiber sum identity $|C(P)| = \sum_{A \in \mathcal{D}_i(P)} (a_P(A) + 1)$ for
$1 \le i \le |\alpha|$. -/
theorem compatCount_eq_sum_aVal (P : PartialOrder α) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) : compatCount P i =
      ∑ A ∈ {A : Set α | IsSizedDownSet P i A}.toFinite.toFinset, (aVal P A + 1) := by
  classical
  rw [compatCount_eq_card_toFinset]
  let C := {s : Set α × α × Set α | IsCompatibleSolution P i s}.toFinite.toFinset
  let D := {A : Set α | IsSizedDownSet P i A}.toFinite.toFinset
  have hmaps : ∀ s ∈ C, s.1 ∪ {s.2.1} ∈ D := fun ⟨L, x, U⟩ hs ↦ by
    obtain ⟨hA, hcard, _, _, _⟩ :=
      (isCompatibleSolution_iff_initial_maximal P hi1 hi2).mp ((Set.Finite.mem_toFinset _).mp hs)
    exact (Set.Finite.mem_toFinset _).mpr ⟨hA, hcard⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  obtain ⟨hA_low, hA_card⟩ := (Set.Finite.mem_toFinset _).mp hA
  have hA_ne : A.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  rw [aVal_add_one P hA_ne, Set.ncard_eq_toFinset_card]
  refine Finset.card_bij (fun s _ ↦ s.2.1) (fun ⟨L, x, U⟩ hs ↦ ?_) (fun ⟨L₁, x₁, U₁⟩ hs₁
      ⟨L₂, x₂, U₂⟩ hs₂ h ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨hsC, heq⟩ := Finset.mem_filter.mp hs; dsimp at heq
    obtain ⟨_, _, _, hmax, _⟩ :=
      (isCompatibleSolution_iff_initial_maximal P hi1 hi2).mp ((Set.Finite.mem_toFinset _).mp hsC)
    rw [heq] at hmax; exact (Set.Finite.mem_toFinset _).mpr hmax
  · obtain ⟨hsC₁, heq₁⟩ := Finset.mem_filter.mp hs₁
    obtain ⟨hsC₂, heq₂⟩ := Finset.mem_filter.mp hs₂
    dsimp at h heq₁ heq₂; subst h
    obtain ⟨_, _, hxL₁, _, hU₁⟩ :=
      (isCompatibleSolution_iff_initial_maximal P hi1 hi2).mp ((Set.Finite.mem_toFinset _).mp hsC₁)
    obtain ⟨_, _, hxL₂, _, hU₂⟩ :=
      (isCompatibleSolution_iff_initial_maximal P hi1 hi2).mp ((Set.Finite.mem_toFinset _).mp hsC₂)
    have hL₁ : L₁ = A \ {x₁} := by rw [← heq₁]; ext y; simp; grind
    have hL₂ : L₂ = A \ {x₁} := by rw [← heq₂]; ext y; simp; grind
    rw [hL₁, hL₂, hU₁, heq₁, hU₂, heq₂]
  · have hmax : @Maximal α P.toLE (· ∈ A) x := (Set.Finite.mem_toFinset _).mp hx
    have hu : A \ {x} ∪ {x} = A :=
      Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hmax.prop)
    refine ⟨(A \ {x}, x, Aᶜ), Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
      ((isCompatibleSolution_sdiff_singleton_iff P hi1 hi2).mpr ⟨hA_low, hA_card, hmax⟩), hu⟩, rfl⟩

/-- Bound $|C(P)| \le \mathrm{FG}(P)$ for $1 \le i \le |\alpha|$. -/
theorem compatCount_le_fgWeight (P : PartialOrder α) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) : compatCount P i ≤ fgWeight P i := by
  rw [compatCount_eq_sum_bVal P hi1 hi2, fgWeight_def]
  exact Finset.sum_le_sum fun L _ ↦ Nat.lt_two_pow_self

/-- Bound $|C(P)| \le \mathrm{FG}^\delta(P)$ for $1 \le i \le |\alpha|$. -/
theorem compatCount_le_fgDualWeight (P : PartialOrder α) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) : compatCount P i ≤ fgDualWeight P i := by
  rw [compatCount_eq_sum_aVal P hi1 hi2, fgDualWeight_def]
  exact Finset.sum_le_sum fun A _ ↦ Nat.lt_two_pow_self

/-- Combined leaf-lower-bound weight $\Phi^*(P) = \mathrm{FG}(P) + \mathrm{FG}^\delta(P) - |C(P)|$
in $\mathbb{N}$. -/
noncomputable def phiStar (P : PartialOrder α) (i : ℕ) : ℕ :=
  fgWeight P i + fgDualWeight P i - compatCount P i

lemma phiStar_def (P : PartialOrder α) (i : ℕ) :
    phiStar P i = fgWeight P i + fgDualWeight P i - compatCount P i := rfl

/-- Integer-valued combined weight $\Phi^*(P) = \mathrm{FG}(P) + \mathrm{FG}^\delta(P) - |C(P)|$. -/
noncomputable def phiStarInt (P : PartialOrder α) (i : ℕ) : ℤ :=
  (fgWeight P i : ℤ) + (fgDualWeight P i : ℤ) - (compatCount P i : ℤ)

lemma phiStarInt_def (P : PartialOrder α) (i : ℕ) :
    phiStarInt P i = (fgWeight P i : ℤ) + (fgDualWeight P i : ℤ) - (compatCount P i : ℤ) := rfl

/-- For $1 \le i \le |\alpha|$, `phiStar P i` casts without truncation to `phiStarInt P i`. -/
theorem natCast_phiStar_eq_phiStarInt (P : PartialOrder α) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ Fintype.card α) : ((phiStar P i : ℕ) : ℤ) = phiStarInt P i := by
  have hle := compatCount_le_fgWeight P hi1 hi2
  rw [phiStar_def, phiStarInt_def]; omega
end FintypeWeights
end Weights

section SingleComparisonEvolution
variable {α : Type u}

private lemma psiLower_addComparison_eq_of_mem_left {P : PartialOrder α} {a b : α}
    (hnot : ¬ P.le b a) {L : Set α} (hL : @IsLowerSet α P.toLE L) (ha : a ∈ L) :
    psiLower (addComparison P hnot) L = psiLower P L := by
  have hLQ : @IsLowerSet α (addComparison P hnot).toLE L := fun u v hvu hu ↦
    hvu.elim (fun h ↦ hL h hu) fun ⟨hva, _⟩ ↦ hL hva ha
  have hset : {x : α | @Minimal α (addComparison P hnot).toLE (· ∈ Lᶜ) x} =
      {x : α | @Minimal α P.toLE (· ∈ Lᶜ) x} := by
    ext z; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hzL, hmin⟩ ↦ ⟨hzL, fun u huL huz ↦ ?_⟩,
      fun ⟨hzL, hmin⟩ ↦ ⟨hzL, fun u huL huz ↦ ?_⟩⟩
    · exact (hmin huL (Or.inl huz)).elim id fun ⟨hza, _⟩ ↦ (hzL (hL hza ha)).elim
    · exact Or.inl (hmin huL (huz.elim id fun ⟨hua, _⟩ ↦ (huL (hL hua ha)).elim))
  rw [psiLower_of_isLowerSet hLQ, psiLower_of_isLowerSet hL, bVal_def, bVal_def, hset]

private lemma psiLower_addComparison_eq_zero_of_notMem_mem {P : PartialOrder α} {a b : α}
    (hnot : ¬ P.le b a) {L : Set α} (ha : a ∉ L) (hb : b ∈ L) :
    psiLower (addComparison P hnot) L = 0 :=
  psiLower_of_not_isLowerSet fun hLQ ↦ ha (hLQ (Or.inr ⟨P.le_refl a, P.le_refl b⟩) hb)

private lemma psiLower_le_add_of_notMem [Finite α] {P : PartialOrder α} {x y : α}
    (hxy : Incomparable P x y) {L : Set α} (hL : @IsLowerSet α P.toLE L)
    (hx : x ∉ L) (hy : y ∉ L) :
    psiLower P L ≤ psiLower (addComparison P hxy.2) L + psiLower (addComparison P hxy.1) L := by
  have hL₁ : @IsLowerSet α (addComparison P hxy.2).toLE L := fun u v hvu hu ↦
    hvu.elim (fun h ↦ hL h hu) fun ⟨_, hyu⟩ ↦ (hy (hL hyu hu)).elim
  have hL₂ : @IsLowerSet α (addComparison P hxy.1).toLE L := fun u v hvu hu ↦
    hvu.elim (fun h ↦ hL h hu) fun ⟨_, hxu⟩ ↦ (hx (hL hxu hu)).elim
  rw [psiLower_of_isLowerSet hL, psiLower_of_isLowerSet hL₁, psiLower_of_isLowerSet hL₂]
  by_cases hb0 : bVal P L = 0
  · rw [hb0, pow_zero]
    have h1 : 1 ≤ 2 ^ bVal (addComparison P hxy.2) L := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ bVal (addComparison P hxy.1) L := Nat.one_le_two_pow
    omega
  · have hkeep : ∀ {a b : α} (hnot : ¬ P.le b a), b ∉ L →
        bVal P L - 1 ≤ bVal (addComparison P hnot) L := fun {a b} hnot hb_not ↦ by
      let S := {x : α | @Minimal α P.toLE (· ∈ Lᶜ) x}
      have hsub : S \ {b} ⊆ {x : α | @Minimal α (addComparison P hnot).toLE (· ∈ Lᶜ) x} := by
        intro z ⟨hz_min, hzb⟩
        refine ⟨hz_min.prop, fun u huL huz ↦ ?_⟩
        rcases huz with huz_P | ⟨_, hbz⟩
        · exact Or.inl (hz_min.2 huL huz_P)
        · exact (hzb (P.le_antisymm z b (hz_min.2 hb_not hbz) hbz)).elim
      have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
      have h1 : S.ncard ≤ (S \ {b}).ncard + 1 := by
        by_cases hmem : b ∈ S
        · rw [Set.ncard_sdiff_singleton_add_one hmem]
        · have hsub0 : S ⊆ S \ {b} := fun z hz ↦ ⟨hz, fun hzb ↦ hmem (hzb ▸ hz)⟩
          have hc0 := Set.ncard_le_ncard hsub0 (Set.toFinite _); omega
      have hb_eq : bVal P L + 1 = S.ncard := bVal_add_one P (⟨x, hx⟩ : Lᶜ.Nonempty)
      rw [bVal_def (addComparison P hnot)]; omega
    have hb₁ : 2 ^ (bVal P L - 1) ≤ 2 ^ bVal (addComparison P hxy.2) L :=
      Nat.pow_le_pow_right (by omega) (hkeep hxy.2 hy)
    have hb₂ : 2 ^ (bVal P L - 1) ≤ 2 ^ bVal (addComparison P hxy.1) L :=
      Nat.pow_le_pow_right (by omega) (hkeep hxy.1 hx)
    have hpow : 2 ^ bVal P L = 2 ^ (bVal P L - 1) + 2 ^ (bVal P L - 1) := by
      conv_lhs => rw [show bVal P L = (bVal P L - 1) + 1 by omega, Nat.pow_succ]
      omega
    omega

/-- Directional Case 2 of single-comparison lower-set evolution: if $x \in L$ and $y \notin L$, then
$P + xy$ preserves $\psi_L$ and $P + yx$ zeroes it. -/
theorem psiLower_addComparison_of_mem_notMem {P : PartialOrder α} {x y : α}
    (hxy : Incomparable P x y) {L : Set α} (hL : @IsLowerSet α P.toLE L)
    (hx : x ∈ L) (hy : y ∉ L) :
    psiLower (addComparison P hxy.2) L = psiLower P L ∧
      psiLower (addComparison P hxy.1) L = 0 :=
  ⟨psiLower_addComparison_eq_of_mem_left hxy.2 hL hx,
    psiLower_addComparison_eq_zero_of_notMem_mem hxy.1 hy hx⟩

/-- **Single-comparison evolution of lower-set weights**: for $x \parallel_P y$, $P_1 = P + xy$,
$P_2 = P + yx$, and $L \in \mathcal{D}_{i - 1}(P)$, $\psi_L$ is preserved in both children when
$x, y \in L$, preserved in one child and zeroed in the other when $|\{x, y\} \cap L| = 1$, and
subadditive ($\psi_L(P) \le \psi_L(P_1) + \psi_L(P_2)$) when $x, y \notin L$. -/
theorem lem_world_lower [Finite α] {P : PartialOrder α} {i : ℕ} {x y : α}
    (hxy : Incomparable P x y) {L : Set α} (hL : IsSizedDownSet P (i - 1) L) :
    (x ∈ L → y ∈ L → psiLower (addComparison P hxy.2) L = psiLower P L ∧
      psiLower (addComparison P hxy.1) L = psiLower P L) ∧
    (((x ∈ L ∧ y ∉ L) ∨ (x ∉ L ∧ y ∈ L)) →
      (psiLower (addComparison P hxy.2) L = psiLower P L ∧
        psiLower (addComparison P hxy.1) L = 0) ∨
      (psiLower (addComparison P hxy.2) L = 0 ∧
        psiLower (addComparison P hxy.1) L = psiLower P L)) ∧
    (x ∉ L → y ∉ L →
      psiLower P L ≤ psiLower (addComparison P hxy.2) L + psiLower (addComparison P hxy.1) L) := by
  refine ⟨fun hx hy ↦ ⟨psiLower_addComparison_eq_of_mem_left hxy.2 hL.1 hx,
    psiLower_addComparison_eq_of_mem_left hxy.1 hL.1 hy⟩, fun h ↦ ?_,
    fun hx hy ↦ psiLower_le_add_of_notMem hxy hL.1 hx hy⟩
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Or.inl (psiLower_addComparison_of_mem_notMem hxy hL.1 hx hy)
  · exact Or.inr ⟨psiLower_addComparison_eq_zero_of_notMem_mem hxy.2 hx hy,
      psiLower_addComparison_eq_of_mem_left hxy.1 hL.1 hy⟩

private lemma psiInitial_addComparison_eq_of_notMem_right {P : PartialOrder α} {a b : α}
    (hnot : ¬ P.le b a) {A : Set α} (hA : @IsLowerSet α P.toLE A) (hb : b ∉ A) :
    psiInitial (addComparison P hnot) A = psiInitial P A := by
  have hAQ : @IsLowerSet α (addComparison P hnot).toLE A := fun u v hvu hu ↦
    hvu.elim (fun h ↦ hA h hu) fun ⟨_, hbu⟩ ↦ (hb (hA hbu hu)).elim
  have hset : {x : α | @Maximal α (addComparison P hnot).toLE (· ∈ A) x} =
      {x : α | @Maximal α P.toLE (· ∈ A) x} := by
    ext z; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hzA, hmax⟩ ↦ ⟨hzA, fun u huA hzu ↦ ?_⟩,
      fun ⟨hzA, hmax⟩ ↦ ⟨hzA, fun u huA hzu ↦ ?_⟩⟩
    · exact (hmax huA (Or.inl hzu)).elim id fun ⟨_, hbz⟩ ↦ (hb (hA hbz hzA)).elim
    · exact Or.inl (hmax huA (hzu.elim id fun ⟨_, hbu⟩ ↦ (hb (hA hbu huA)).elim))
  rw [psiInitial_of_isLowerSet hAQ, psiInitial_of_isLowerSet hA, aVal_def, aVal_def, hset]

private lemma psiInitial_addComparison_eq_zero_of_notMem_mem {P : PartialOrder α} {a b : α}
    (hnot : ¬ P.le b a) {A : Set α} (ha : a ∉ A) (hb : b ∈ A) :
    psiInitial (addComparison P hnot) A = 0 :=
  psiInitial_of_not_isLowerSet fun hAQ ↦ ha (hAQ (Or.inr ⟨P.le_refl a, P.le_refl b⟩) hb)

private lemma psiInitial_le_add_of_mem [Finite α] {P : PartialOrder α} {x y : α}
    (hxy : Incomparable P x y) {A : Set α} (hA : @IsLowerSet α P.toLE A)
    (hx : x ∈ A) (hy : y ∈ A) : psiInitial P A ≤
      psiInitial (addComparison P hxy.2) A + psiInitial (addComparison P hxy.1) A := by
  have hA₁ : @IsLowerSet α (addComparison P hxy.2).toLE A := fun u v hvu hu ↦
    hvu.elim (fun h ↦ hA h hu) fun ⟨hvx, _⟩ ↦ hA hvx hx
  have hA₂ : @IsLowerSet α (addComparison P hxy.1).toLE A := fun u v hvu hu ↦
    hvu.elim (fun h ↦ hA h hu) fun ⟨hvy, _⟩ ↦ hA hvy hy
  rw [psiInitial_of_isLowerSet hA, psiInitial_of_isLowerSet hA₁, psiInitial_of_isLowerSet hA₂]
  by_cases ha0 : aVal P A = 0
  · rw [ha0, pow_zero]
    have h1 : 1 ≤ 2 ^ aVal (addComparison P hxy.2) A := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ aVal (addComparison P hxy.1) A := Nat.one_le_two_pow
    omega
  · have hkeep : ∀ {a b : α} (hnot : ¬ P.le b a), a ∈ A →
        aVal P A - 1 ≤ aVal (addComparison P hnot) A := fun {a b} hnot ha_in ↦ by
      let S := {x : α | @Maximal α P.toLE (· ∈ A) x}
      have hsub : S \ {a} ⊆ {x : α | @Maximal α (addComparison P hnot).toLE (· ∈ A) x} := by
        intro z ⟨hz_max, hza⟩
        refine ⟨hz_max.prop, fun u huA hzu ↦ ?_⟩
        rcases hzu with hzu_P | ⟨hza_le, _⟩
        · exact Or.inl (hz_max.2 huA hzu_P)
        · exact (hza (P.le_antisymm z a hza_le (hz_max.2 ha_in hza_le))).elim
      have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
      have h1 : S.ncard ≤ (S \ {a}).ncard + 1 := by
        by_cases hmem : a ∈ S
        · rw [Set.ncard_sdiff_singleton_add_one hmem]
        · have hsub0 : S ⊆ S \ {a} := fun z hz ↦ ⟨hz, fun hza ↦ hmem (hza ▸ hz)⟩
          have hc0 := Set.ncard_le_ncard hsub0 (Set.toFinite _); omega
      have ha_eq : aVal P A + 1 = S.ncard := aVal_add_one P ⟨x, hx⟩
      rw [aVal_def (addComparison P hnot)]; omega
    have ha₁ : 2 ^ (aVal P A - 1) ≤ 2 ^ aVal (addComparison P hxy.2) A :=
      Nat.pow_le_pow_right (by omega) (hkeep hxy.2 hx)
    have ha₂ : 2 ^ (aVal P A - 1) ≤ 2 ^ aVal (addComparison P hxy.1) A :=
      Nat.pow_le_pow_right (by omega) (hkeep hxy.1 hy)
    have hpow : 2 ^ aVal P A = 2 ^ (aVal P A - 1) + 2 ^ (aVal P A - 1) := by
      conv_lhs => rw [show aVal P A = (aVal P A - 1) + 1 by omega, Nat.pow_succ]
      omega
    omega

/-- Directional Case 2 of single-comparison initial-set evolution: if $x \in A$ and $y \notin A$,
then $P + xy$ preserves $\psi^\delta_A$ and $P + yx$ zeroes it. -/
theorem psiInitial_addComparison_of_mem_notMem {P : PartialOrder α} {x y : α}
    (hxy : Incomparable P x y) {A : Set α} (hA : @IsLowerSet α P.toLE A)
    (hx : x ∈ A) (hy : y ∉ A) :
    psiInitial (addComparison P hxy.2) A = psiInitial P A ∧
      psiInitial (addComparison P hxy.1) A = 0 :=
  ⟨psiInitial_addComparison_eq_of_notMem_right hxy.2 hA hy,
    psiInitial_addComparison_eq_zero_of_notMem_mem hxy.1 hy hx⟩

/-- **Single-comparison evolution of initial-set weights**: for $x \parallel_P y$, $P_1 = P + xy$,
$P_2 = P + yx$, and $A \in \mathcal{D}_i(P)$, $\psi^\delta_A$ is preserved in both children when
$x, y \notin A$, preserved in one child and zeroed in the other when $|\{x, y\} \cap A| = 1$, and
subadditive ($\psi^\delta_A(P) \le \psi^\delta_A(P_1) + \psi^\delta_A(P_2)$) when $x, y \in A$. -/
theorem lem_world_initial [Finite α] {P : PartialOrder α} {i : ℕ} {x y : α}
    (hxy : Incomparable P x y) {A : Set α} (hA : IsSizedDownSet P i A) :
    (x ∉ A → y ∉ A → psiInitial (addComparison P hxy.2) A = psiInitial P A ∧
      psiInitial (addComparison P hxy.1) A = psiInitial P A) ∧
    (((x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A)) →
      (psiInitial (addComparison P hxy.2) A = psiInitial P A ∧
        psiInitial (addComparison P hxy.1) A = 0) ∨
      (psiInitial (addComparison P hxy.2) A = 0 ∧
        psiInitial (addComparison P hxy.1) A = psiInitial P A)) ∧
    (x ∈ A → y ∈ A → psiInitial P A ≤
      psiInitial (addComparison P hxy.2) A + psiInitial (addComparison P hxy.1) A) := by
  refine ⟨fun hx hy ↦ ⟨psiInitial_addComparison_eq_of_notMem_right hxy.2 hA.1 hy,
    psiInitial_addComparison_eq_of_notMem_right hxy.1 hA.1 hx⟩, fun h ↦ ?_,
    fun hx hy ↦ psiInitial_le_add_of_mem hxy hA.1 hx hy⟩
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Or.inl (psiInitial_addComparison_of_mem_notMem hxy hA.1 hx hy)
  · exact Or.inr ⟨psiInitial_addComparison_eq_zero_of_notMem_mem hxy.2 hx hy,
      psiInitial_addComparison_eq_of_notMem_right hxy.1 hA.1 hx⟩
end SingleComparisonEvolution

end Papers.arxiv_2610_18740
end
