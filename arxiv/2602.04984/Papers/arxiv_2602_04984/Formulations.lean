module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, Christopher
   Hojny, Marco Lübbecke, "Branch-and-price strikes back for the k-vertex cut problem",
   arXiv:2602.04984, https://arxiv.org/abs/2602.04984v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04984.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Literature Compact and Extended Formulations for the $k$-VCP

Formalizes the compact and clique-extended ILP formulations from Section 1.1 of Ciccarelli,
Furini, Hojny, and Lübbecke (`arXiv:2602.04984v2`):

- **Compact ILP model `\ILPcomp`** (Section 1.1.1): `IsCompactSol`, `compactSolObj`,
  `compactSol_feasible_iff`, and `compactSol_equiv_kVCP`.
- **Extended ILP model `\oldBP`** (Section 1.1.2): `IsExtendedE1Sol`, `extendedE1Obj`,
  `extendedE1_feasible_iff`, `extendedE1_obj_eq_cutCost`, and `extendedE1_equiv_kVCP`.

See `NaturalFormulation.lean` for `\ILPnat`, `\zigbase`, `\zigbases`, and their equivalences.

## Formalization Notes

None for `\ILPcomp` and `\oldBP` in this file. See `NaturalFormulation.lean`,
`Counterexamples.lean`, and `README.md#formalization-notes` for discrepancies in later sections of
`arXiv:2602.04984v2`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2602_04984

section CompactModel

variable {V : Type*} [Fintype V]

/-! ### Compact ILP formulation (`\ILPcomp`, Equations 1a–1e) -/

/-- Feasibility predicates for `\ILPcomp` (`\label{VKSP_CF_1}`–`\label{VKSP_CF_var}`). -/
def IsCompactSol (G : SimpleGraph V) (k : ℕ) (y : Fin k → V → ℝ) : Prop :=
  (∀ i v, y i v = 0 ∨ y i v = 1) ∧
  (∀ v, ∑ i : Fin k, y i v ≤ 1) ∧
  (∀ i : Fin k, ∀ ⦃u v : V⦄, G.Adj u v →
    y i u + ∑ j ∈ Finset.univ.erase i, y j v ≤ 1) ∧
  (∀ i : Fin k, 1 ≤ ∑ v : V, y i v)

/-- Objective function `\label{VKSP_CF_OBJ}` of `\ILPcomp`. -/
def compactSolObj (c : V → ℝ) {k : ℕ} (y : Fin k → V → ℝ) : ℝ :=
  ∑ i : Fin k, ∑ v : V, c v * y i v

private lemma compactSol_sum_col [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {y : Fin k → V → ℝ} (hy : IsCompactSol G k y) (v : V) :
    let V₀ := Finset.univ.filter fun w ↦ ∀ i, y i w = 0
    ∑ i : Fin k, y i v = if v ∈ V₀ᶜ then 1 else 0 := by
  intro V₀
  by_cases hv : v ∈ V₀ᶜ
  · have hne : ∃ i, y i v ≠ 0 := by simpa [V₀] using hv
    obtain ⟨i₀, hi₀⟩ := hne
    have hi1 : y i₀ v = 1 := (hy.1 i₀ v).resolve_left hi₀
    have hrest : ∀ j ∈ Finset.univ.erase i₀, y j v = 0 := fun j hj ↦ by
      by_contra hne0
      have hj1 : y j v = 1 := (hy.1 j v).resolve_left hne0
      have hle : y i₀ v + y j v ≤ ∑ l : Fin k, y l v := by
        have hadd := (Finset.add_sum_erase Finset.univ (fun l ↦ y l v) (Finset.mem_univ i₀)).symm
        have hle' := Finset.single_le_sum (f := fun l ↦ y l v)
          (fun l _ ↦ by rcases hy.1 l v with h | h <;> linarith) hj
        linarith
      linarith [hy.2.1 v]
    have hsum_eq : ∑ i : Fin k, y i v = y i₀ v + ∑ j ∈ Finset.univ.erase i₀, y j v :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
    rw [hsum_eq, hi1, Finset.sum_eq_zero hrest, add_zero]
    simp [hv]
  · have hzero : ∀ i, y i v = 0 := by simpa [V₀] using hv
    simp [hv, hzero]

private lemma compactSol_obj_eq_cutCost {G : SimpleGraph V} (c : V → ℝ) {k : ℕ}
    {y : Fin k → V → ℝ} (hy : IsCompactSol G k y) :
    let V₀ := Finset.univ.filter fun v ↦ ∀ i, y i v = 0
    cutCost c V₀ = (∑ v : V, c v) - compactSolObj c y := by
  classical
  intro V₀
  rw [cutCost_eq_sub_retainedCost]
  congr 1
  rw [compactSolObj, Finset.sum_comm]
  have hsum : ∀ v : V, ∑ i : Fin k, c v * y i v = c v * if v ∈ V₀ᶜ then 1 else 0 := fun v ↦ by
    rw [← Finset.mul_sum, compactSol_sum_col hy v]
  simp_rw [hsum, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  refine (Finset.sum_congr ?_ fun _ _ ↦ rfl).symm
  ext v; simp

theorem compactSol_feasible_iff {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) (V₀ : Finset V) :
    IsKVertexCut G k V₀ ↔
      ∃ y : Fin k → V → ℝ, IsCompactSol G k y ∧
        V₀ = Finset.univ.filter fun v ↦ ∀ i, y i v = 0 := by
  classical
  constructor
  · intro hcut
    obtain ⟨P, hPcard, hPne, hPdisj, hPunion, hPadj⟩ :=
      (isKVertexCut_iff_exists_clusterFamily hk).mp hcut
    let e : Fin k ≃ P := (Fintype.equivFinOfCardEq (by simpa using hPcard)).symm
    let y : Fin k → V → ℝ := fun i v ↦ if v ∈ (e i).1 then 1 else 0
    refine ⟨y, ⟨fun i v ↦ by simp only [y]; split_ifs <;> simp, ?_, ?_, ?_⟩, ?_⟩
    · intro v
      by_cases hv : ∃ i₀ : Fin k, v ∈ (e i₀).1
      · obtain ⟨i₀, hi₀⟩ := hv
        rw [Finset.sum_eq_single i₀]
        · simp [y, hi₀]
        · intro j _ hj0
          have hne_set : (e j).1 ≠ (e i₀).1 := fun h ↦ hj0 (e.injective (Subtype.ext h))
          have hnot : v ∉ (e j).1 := fun hvj ↦
            Finset.disjoint_left.mp (hPdisj (e j).2 (e i₀).2 hne_set) hvj hi₀
          simp [y, hnot]
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      · push Not at hv
        simp [y, hv]
    · intro i u v huv
      by_cases hu : u ∈ (e i).1
      · have hnot : ∀ j ∈ Finset.univ.erase i, v ∉ (e j).1 := by
          intro j hj hvj
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          have hne_set : (e i).1 ≠ (e j).1 := fun h ↦ hne.symm (e.injective (Subtype.ext h))
          exact hPadj (e i).1 (e i).2 (e j).1 (e j).2 hne_set u hu v hvj huv
        have hsum : ∑ j ∈ Finset.univ.erase i, y j v = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [y, hnot j hj]
        simp [y, hu, hsum]
      · have hyi : y i u = 0 := by simp [y, hu]
        rw [hyi, zero_add]
        have hle1 : ∑ j ∈ Finset.univ.erase i, y j v ≤ ∑ j : Fin k, y j v :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ by by_cases h : v ∈ (e j).1 <;> simp [y, h]
        refine hle1.trans ?_
        by_cases hv : ∃ j₀ : Fin k, v ∈ (e j₀).1
        · obtain ⟨j₀, hj₀⟩ := hv
          rw [Finset.sum_eq_single j₀]
          · simp [y, hj₀]
          · intro j _ hj
            have hne_set : (e j).1 ≠ (e j₀).1 := fun h ↦ hj (e.injective (Subtype.ext h))
            have hnot : v ∉ (e j).1 := fun hvj ↦
              Finset.disjoint_left.mp (hPdisj (e j).2 (e j₀).2 hne_set) hvj hj₀
            simp [y, hnot]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · push Not at hv; simp [y, hv]
    · intro i
      obtain ⟨v, hv⟩ := hPne (e i).1 (e i).2
      have hv_pos : (1 : ℝ) ≤ y i v := by simp [y, hv]
      exact hv_pos.trans (Finset.single_le_sum
        (fun w _ ↦ by by_cases h : w ∈ (e i).1 <;> simp [y, h]) (Finset.mem_univ v))
    · ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hv i
        have hnot : v ∉ (e i).1 := fun hvi ↦ by
          have hv_compl : v ∈ V₀ᶜ := hPunion ▸ Finset.mem_biUnion.mpr ⟨(e i).1, (e i).2, hvi⟩
          exact (Finset.mem_compl.mp hv_compl) hv
        simp [y, hnot]
      · intro hzero
        by_contra hv_not
        have hv_compl : v ∈ V₀ᶜ := Finset.mem_compl.mpr hv_not
        rw [← hPunion] at hv_compl
        obtain ⟨S, hSP, hvS⟩ := Finset.mem_biUnion.mp hv_compl
        have h1 : y (e.symm ⟨S, hSP⟩) v = 1 := by simp [y, show v ∈ S from hvS]
        have h0 := hzero (e.symm ⟨S, hSP⟩)
        linarith
  · rintro ⟨y, ⟨h01, hsum1, hadj, hcard⟩, rfl⟩
    let S_i : Fin k → Finset V := fun i ↦ Finset.univ.filter fun v ↦ y i v = 1
    have hy_eq : ∀ i v, v ∈ S_i i ↔ y i v = 1 := fun i v ↦ by simp [S_i]
    have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (S_i i) (S_i j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro v hvi hvj
      have h1 : (2 : ℝ) ≤ y i v + y j v := by
        rw [(hy_eq i v).mp hvi, (hy_eq j v).mp hvj]; norm_num
      have h2 : y i v + y j v ≤ ∑ l : Fin k, y l v := by
        have hsum := Finset.add_sum_erase Finset.univ (fun l ↦ y l v) (Finset.mem_univ i)
        have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        have hle := Finset.single_le_sum (f := fun l ↦ y l v) (fun l _ ↦ by
          rcases h01 l v with h | h <;> linarith) hjmem
        linarith
      linarith [hsum1 v]
    have hinjS : Function.Injective S_i := by
      intro i j hEq
      by_contra hne
      have hne_empty : (S_i i).Nonempty := by
        by_contra hEmp
        rw [Finset.not_nonempty_iff_eq_empty] at hEmp
        have h0 : ∑ v : V, y i v = 0 := Finset.sum_eq_zero fun v _ ↦ by
          rcases h01 i v with h | h
          · exact h
          · exfalso
            have : v ∈ S_i i := (hy_eq i v).mpr h
            rw [hEmp] at this
            exact Finset.notMem_empty v this
        linarith [hcard i]
      obtain ⟨v, hv⟩ := hne_empty
      exact Finset.disjoint_left.mp (hdisj i j hne) hv (hEq ▸ hv)
    let P : Finset (Finset V) := Finset.univ.image S_i
    refine (isKVertexCut_iff_exists_clusterFamily hk).mpr ⟨P, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinjS, Finset.card_univ, Fintype.card_fin]
    · intro S hS
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
      by_contra hEmp
      rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      have h0 : ∑ v : V, y i v = 0 := Finset.sum_eq_zero fun v _ ↦ by
        rcases h01 i v with h | h
        · exact h
        · exfalso
          have : v ∈ S_i i := (hy_eq i v).mpr h
          rw [hEmp] at this
          exact Finset.notMem_empty v this
      linarith [hcard i]
    · intro S₁ hS₁ S₂ hS₂ hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS₁
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS₂
      exact hdisj i j fun h ↦ hne (congrArg S_i h)
    · ext v
      simp only [P, Finset.mem_biUnion, id_eq, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_compl, Finset.mem_filter, not_forall]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, hv⟩
        exact ⟨i, fun h0 ↦ by rw [(hy_eq i v).mp hv] at h0; norm_num at h0⟩
      · rintro ⟨i, hne0⟩
        rcases h01 i v with h0 | h1
        · exact (hne0 h0).elim
        · exact ⟨S_i i, ⟨i, rfl⟩, (hy_eq i v).mpr h1⟩
    · intro S₁ hS₁ S₂ hS₂ hne u hu v hv huv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS₁
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS₂
      have hij : i ≠ j := fun h ↦ hne (congrArg S_i h)
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have hle : y j v ≤ ∑ l ∈ Finset.univ.erase i, y l v :=
        Finset.single_le_sum (f := fun l ↦ y l v)
          (fun l _ ↦ by rcases h01 l v with h | h <;> linarith) hjmem
      have hu1 := (hy_eq i u).mp hu
      have hv1 := (hy_eq j v).mp hv
      linarith [hadj i huv]

/-- Equivalence of `\ILPcomp` and the `k`-VCP (`Section 1.1.1`). -/
theorem compactSol_equiv_kVCP {G : SimpleGraph V} (c : V → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (∀ y, IsCompactSol G k y →
      let V₀ := Finset.univ.filter fun v ↦ ∀ i, y i v = 0
      IsKVertexCut G k V₀ ∧ cutCost c V₀ = (∑ v : V, c v) - compactSolObj c y) ∧
    (∀ V₀, IsKVertexCut G k V₀ →
      ∃ y, IsCompactSol G k y ∧ compactSolObj c y = (∑ v : V, c v) - cutCost c V₀) ∧
    (∀ y, IsCompactSol G k y →
      ((∀ y', IsCompactSol G k y' → compactSolObj c y' ≤ compactSolObj c y) ↔
        IsOptKVertexCut G c k (Finset.univ.filter fun v ↦ ∀ i, y i v = 0))) := by
  classical
  have h1 : ∀ y, IsCompactSol G k y →
      let V₀ := Finset.univ.filter fun v ↦ ∀ i, y i v = 0
      IsKVertexCut G k V₀ ∧ cutCost c V₀ = (∑ v : V, c v) - compactSolObj c y := fun y hy ↦
    ⟨(compactSol_feasible_iff hk _).mpr ⟨y, hy, rfl⟩, compactSol_obj_eq_cutCost c hy⟩
  have h2 : ∀ V₀, IsKVertexCut G k V₀ →
      ∃ y, IsCompactSol G k y ∧ compactSolObj c y = (∑ v : V, c v) - cutCost c V₀ := by
    intro V₀ hcut
    obtain ⟨y, hy, hEq⟩ := (compactSol_feasible_iff hk V₀).mp hcut
    have hcost := compactSol_obj_eq_cutCost c hy
    rw [← hEq] at hcost
    exact ⟨y, hy, by linarith⟩
  refine ⟨h1, h2, fun y hy ↦ ?_⟩
  obtain ⟨hcut, hcost⟩ := h1 y hy
  constructor
  · intro hmax
    refine ⟨hcut, fun V₀' hcut' ↦ ?_⟩
    obtain ⟨y', hy', hcost'⟩ := h2 V₀' hcut'
    linarith [hmax y' hy']
  · rintro ⟨_, hmin⟩ y' hy'
    obtain ⟨hcut', hcost'⟩ := h1 y' hy'
    linarith [hmin _ hcut']

end CompactModel

section ExtendedE1Model

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Extended ILP model `\oldBP` (Equations 2a–2e) -/

/-- Feasibility for `\oldBP` with edge-covering clique family `C'`.
`lam ∅ = 0` enforces canonical zero extension off `𝒮 = nonemptySubsets V`. -/
def IsExtendedE1Sol (C' : Finset (Finset V)) (k : ℕ) (lam : Finset V → ℝ) : Prop :=
  lam ∅ = 0 ∧
  (∀ S ∈ nonemptySubsets V, lam S = 0 ∨ lam S = 1) ∧
  (∑ S ∈ nonemptySubsets V, lam S = k) ∧
  (∀ v : V, ∑ S ∈ vertexSubsets v, lam S ≤ 1) ∧
  (∀ C ∈ C', ∑ S ∈ intersectingSubsets C, lam S ≤ 1)

/-- Objective function `\label{eq:EF_obj}` of `\oldBP`. -/
def extendedE1Obj (c : V → ℝ) (lam : Finset V → ℝ) : ℝ :=
  ∑ S ∈ nonemptySubsets V, (∑ v ∈ S, c v) * lam S

omit [DecidableEq V] in
lemma extendedE1Obj_def (c : V → ℝ) (lam : Finset V → ℝ) :
    extendedE1Obj c lam = ∑ S ∈ nonemptySubsets V, (∑ v ∈ S, c v) * lam S := rfl

/-- Exact correspondence between binary `\oldBP` solutions and `k`-vertex cuts (Section 1.1.2).
-/
theorem extendedE1_feasible_iff {G : SimpleGraph V} {C' : Finset (Finset V)}
    (hC' : IsEdgeCoveringCliques G C') {k : ℕ} (hk : 1 ≤ k) (V₀ : Finset V) :
    IsKVertexCut G k V₀ ↔
      ∃ lam : Finset V → ℝ, IsExtendedE1Sol C' k lam ∧
        V₀ = Finset.univ.filter fun v ↦ ∑ S ∈ vertexSubsets v, lam S = 0 := by
  classical
  constructor
  · intro hcut
    obtain ⟨P, hPcard, hPne, hPdisj, hPunion, hPadj⟩ :=
      (isKVertexCut_iff_exists_clusterFamily hk).mp hcut
    let lam : Finset V → ℝ := fun S ↦ if S ∈ P then 1 else 0
    have hsupp : lam ∅ = 0 := by
      simp only [lam]
      split_ifs with h
      · exact absurd (hPne ∅ h) (by simp)
      · rfl
    refine ⟨lam, ⟨hsupp, fun S _ ↦ by by_cases h : S ∈ P <;> simp [lam, h], ?_, ?_, ?_⟩, ?_⟩
    · have hsub : P ⊆ nonemptySubsets V := fun S hS ↦ mem_nonemptySubsets_iff.mpr (hPne S hS)
      rw [← Finset.sum_subset hsub fun S _ hS ↦ by simp [lam, hS]]
      simp [lam, hPcard]
    · intro v
      by_cases hv : ∃ S₀ ∈ P, v ∈ S₀
      · obtain ⟨S₀, hS₀, hvS₀⟩ := hv
        have hS₀v : S₀ ∈ vertexSubsets v := mem_vertexSubsets_iff.mpr hvS₀
        rw [Finset.sum_eq_single S₀]
        · simp [lam, hS₀]
        · intro S hSv hSne
          have hnot : S ∉ P := fun hSP ↦
            Finset.disjoint_left.mp (hPdisj hSP hS₀ hSne) (mem_vertexSubsets_iff.mp hSv) hvS₀
          simp [lam, hnot]
        · intro h; exact absurd hS₀v h
      · push Not at hv
        exact (Finset.sum_eq_zero fun S hSv ↦ by
          simp [lam, show S ∉ P from fun hSP ↦ hv S hSP (mem_vertexSubsets_iff.mp hSv)]).le.trans
          zero_le_one
    · intro C hC
      by_cases hhit : ∃ S₀ ∈ P, (S₀ ∩ C).Nonempty
      · obtain ⟨S₀, hS₀, u, hu⟩ := hhit
        obtain ⟨huS₀, huC⟩ := Finset.mem_inter.mp hu
        have hS₀C : S₀ ∈ intersectingSubsets C :=
          mem_intersectingSubsets_iff.mpr ⟨hPne S₀ hS₀, ⟨u, hu⟩⟩
        rw [Finset.sum_eq_single S₀]
        · simp [lam, hS₀]
        · intro S hSC hSne
          by_contra hlam
          have hSP : S ∈ P := by by_contra hnot; simp [lam, hnot] at hlam
          obtain ⟨v, hv⟩ := (mem_intersectingSubsets_iff.mp hSC).2
          obtain ⟨hvS, hvC⟩ := Finset.mem_inter.mp hv
          have huv : u ≠ v := fun heq ↦
            Finset.disjoint_left.mp (hPdisj hSP hS₀ hSne) hvS (heq ▸ huS₀)
          exact hPadj S hSP S₀ hS₀ hSne v hvS u huS₀ (hC'.1 C hC hvC huC huv.symm)
        · intro h; exact absurd hS₀C h
      · push Not at hhit
        exact (Finset.sum_eq_zero fun S hSC ↦ by
          simp [lam, show S ∉ P from fun hSP ↦ by
            have := hhit S hSP
            exact (mem_intersectingSubsets_iff.mp hSC).2.ne_empty this]).le.trans zero_le_one
    · ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hv
        exact Finset.sum_eq_zero fun S hSv ↦ by
          by_cases hSP : S ∈ P
          · exfalso
            have hv_compl : v ∈ V₀ᶜ := hPunion ▸ Finset.mem_biUnion.mpr
              ⟨S, hSP, mem_vertexSubsets_iff.mp hSv⟩
            exact (Finset.mem_compl.mp hv_compl) hv
          · simp [lam, hSP]
      · intro hsum
        by_contra hnv
        have hv_compl : v ∈ V₀ᶜ := Finset.mem_compl.mpr hnv
        rw [← hPunion] at hv_compl
        obtain ⟨S₀, hS₀, hvS₀⟩ := Finset.mem_biUnion.mp hv_compl
        have hle : lam S₀ ≤ ∑ S ∈ vertexSubsets v, lam S :=
          Finset.single_le_sum (fun S _ ↦ by by_cases h : S ∈ P <;> simp [lam, h])
            (mem_vertexSubsets_iff.mpr (show v ∈ S₀ from hvS₀))
        have h1 : lam S₀ = 1 := by simp [lam, hS₀]
        linarith
  · rintro ⟨lam, ⟨_, h01, hcard, hvsum, hCsum⟩, rfl⟩
    let P : Finset (Finset V) := (nonemptySubsets V).filter fun S ↦ lam S = 1
    have hP_ne : ∀ S ∈ P, S.Nonempty := fun S hS ↦
      mem_nonemptySubsets_iff.mp (Finset.mem_filter.mp hS).1
    have hPsub : P ⊆ nonemptySubsets V := fun S hS ↦ (Finset.mem_filter.mp hS).1
    have hPcard : P.card = k := by
      have hk_real : (P.card : ℝ) = (k : ℝ) := by
        calc (P.card : ℝ) = ∑ _ ∈ P, (1 : ℝ) := by simp
          _ = ∑ S ∈ P, lam S := Finset.sum_congr rfl fun S hS ↦ ((Finset.mem_filter.mp hS).2).symm
          _ = ∑ S ∈ nonemptySubsets V, lam S := by
            refine Finset.sum_subset hPsub fun S hS hnP ↦ ?_
            rcases h01 S hS with h0 | h1
            · exact h0
            · exact absurd (Finset.mem_filter.mpr ⟨hS, h1⟩) hnP
          _ = (k : ℝ) := hcard
      exact_mod_cast hk_real
    have hPdisj : (P : Set (Finset V)).PairwiseDisjoint id := by
      intro S₁ hS₁ S₂ hS₂ hne
      dsimp only [Function.onFun, id_eq]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      have h1 : lam S₁ = 1 := (Finset.mem_filter.mp hS₁).2
      have h2 : lam S₂ = 1 := (Finset.mem_filter.mp hS₂).2
      have hsub : ({S₁, S₂} : Finset (Finset V)) ⊆ vertexSubsets v := by
        intro S hS
        rcases Finset.mem_insert.mp hS with rfl | hS
        · exact mem_vertexSubsets_iff.mpr hv₁
        · rw [Finset.mem_singleton.mp hS]; exact mem_vertexSubsets_iff.mpr hv₂
      have hle : lam S₁ + lam S₂ ≤ ∑ S ∈ vertexSubsets v, lam S := by
        have hadd := Finset.sum_le_sum_of_subset_of_nonneg (f := lam) hsub fun S hSv _ ↦ by
          rcases h01 S (mem_nonemptySubsets_iff.mpr ⟨v, mem_vertexSubsets_iff.mp hSv⟩)
            with h | h <;> linarith
        simpa [Finset.sum_pair hne] using hadd
      linarith [hvsum v]
    have hPunion : P.biUnion id =
        (Finset.univ.filter fun v ↦ ∑ S ∈ vertexSubsets v, lam S = 0)ᶜ := by
      ext v
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨S, hSP, hvS⟩ hzero
        have hle : lam S ≤ ∑ T ∈ vertexSubsets v, lam T :=
          Finset.single_le_sum (f := lam) (fun T hTv ↦ by
            rcases h01 T (mem_nonemptySubsets_iff.mpr ⟨v, mem_vertexSubsets_iff.mp hTv⟩)
              with h | h <;> linarith)
            (mem_vertexSubsets_iff.mpr hvS)
        have h1 : lam S = 1 := (Finset.mem_filter.mp hSP).2
        linarith
      · intro hne0
        have hex : ∃ S ∈ vertexSubsets v, lam S ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hne0 (Finset.sum_eq_zero hall)
        obtain ⟨S, hSv, hSne0⟩ := hex
        have hS_sub : S ∈ nonemptySubsets V :=
          mem_nonemptySubsets_iff.mpr ⟨v, mem_vertexSubsets_iff.mp hSv⟩
        have h1 : lam S = 1 := (h01 S hS_sub).resolve_left hSne0
        exact ⟨S, Finset.mem_filter.mpr ⟨hS_sub, h1⟩, mem_vertexSubsets_iff.mp hSv⟩
    have hPadj : ∀ S₁ ∈ P, ∀ S₂ ∈ P, S₁ ≠ S₂ → ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v := by
      intro S₁ hS₁ S₂ hS₂ hne u hu v hv hadj
      obtain ⟨C, hCC', huC, hvC⟩ := hC'.2 hadj
      have h1 : lam S₁ = 1 := (Finset.mem_filter.mp hS₁).2
      have h2 : lam S₂ = 1 := (Finset.mem_filter.mp hS₂).2
      have hS₁C : S₁ ∈ intersectingSubsets C :=
        mem_intersectingSubsets_iff.mpr ⟨hP_ne S₁ hS₁, ⟨u, Finset.mem_inter.mpr ⟨hu, huC⟩⟩⟩
      have hS₂C : S₂ ∈ intersectingSubsets C :=
        mem_intersectingSubsets_iff.mpr ⟨hP_ne S₂ hS₂, ⟨v, Finset.mem_inter.mpr ⟨hv, hvC⟩⟩⟩
      have hsub : ({S₁, S₂} : Finset (Finset V)) ⊆ intersectingSubsets C := by
        intro S hS; rcases Finset.mem_insert.mp hS with rfl | hS
        · exact hS₁C
        · rw [Finset.mem_singleton.mp hS]; exact hS₂C
      have hle : lam S₁ + lam S₂ ≤ ∑ S ∈ intersectingSubsets C, lam S := by
        have hadd := Finset.sum_le_sum_of_subset_of_nonneg (f := lam) hsub fun S hSC _ ↦ by
          rcases h01 S (mem_nonemptySubsets_iff.mpr (mem_intersectingSubsets_iff.mp hSC).1)
            with h | h <;> linarith
        simpa [Finset.sum_pair hne] using hadd
      linarith [hCsum C hCC']
    exact (isKVertexCut_iff_exists_clusterFamily hk).mpr ⟨P, hPcard, hP_ne, hPdisj, hPunion, hPadj⟩

/-- Objective equivalence between `\oldBP` (`extendedE1Obj`) and `cutCost`. -/
theorem extendedE1_obj_eq_cutCost {C' : Finset (Finset V)} {k : ℕ}
    {lam : Finset V → ℝ} (hlam : IsExtendedE1Sol C' k lam) (c : V → ℝ) :
    let V₀ := Finset.univ.filter fun v ↦ ∑ S ∈ vertexSubsets v, lam S = 0
    cutCost c V₀ = (∑ v : V, c v) - extendedE1Obj c lam := by
  classical
  intro V₀
  rw [cutCost_eq_sub_retainedCost]
  congr 1
  have hsum_v : ∀ v : V, ∑ S ∈ vertexSubsets v, lam S = if v ∈ V₀ᶜ then 1 else 0 := fun v ↦ by
    by_cases hv : v ∈ V₀ᶜ
    · have hne : ∑ S ∈ vertexSubsets v, lam S ≠ 0 := by simpa [V₀] using hv
      obtain ⟨S₀, hS₀v, hS₀ne⟩ : ∃ S ∈ vertexSubsets v, lam S ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (Finset.sum_eq_zero hall)
      have hS₀_sub : S₀ ∈ nonemptySubsets V :=
        mem_nonemptySubsets_iff.mpr ⟨v, mem_vertexSubsets_iff.mp hS₀v⟩
      have h1 : lam S₀ = 1 := (hlam.2.1 S₀ hS₀_sub).resolve_left hS₀ne
      have hle1 : lam S₀ ≤ ∑ S ∈ vertexSubsets v, lam S :=
        Finset.single_le_sum (f := fun S ↦ lam S) (fun S hSv ↦ by
          rcases hlam.2.1 S (mem_nonemptySubsets_iff.mpr ⟨v, mem_vertexSubsets_iff.mp hSv⟩)
            with h | h <;> linarith) hS₀v
      have hle2 : ∑ S ∈ vertexSubsets v, lam S ≤ 1 := hlam.2.2.2.1 v
      have hsum1 : ∑ S ∈ vertexSubsets v, lam S = 1 := by linarith
      simp [hv, hsum1]
    · have h0 : ∑ S ∈ vertexSubsets v, lam S = 0 := by simpa [V₀] using hv
      simp [hv, h0]
  rw [extendedE1Obj]
  calc ∑ v ∈ V₀ᶜ, c v
      = ∑ v : V, if v ∈ V₀ᶜ then c v else 0 := by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl
    _ = ∑ v : V, c v * (if v ∈ V₀ᶜ then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
    _ = ∑ v : V, c v * ∑ S ∈ vertexSubsets v, lam S := by
        refine Finset.sum_congr rfl fun v _ ↦ by rw [hsum_v v]
    _ = ∑ v : V, ∑ S ∈ vertexSubsets v, c v * lam S := by
        refine Finset.sum_congr rfl fun v _ ↦ Finset.mul_sum _ _ _
    _ = ∑ v : V, ∑ S ∈ nonemptySubsets V, if v ∈ S then c v * lam S else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ by rw [vertexSubsets_def, Finset.sum_filter]
    _ = ∑ S ∈ nonemptySubsets V, ∑ v : V, if v ∈ S then c v * lam S else 0 := Finset.sum_comm
    _ = ∑ S ∈ nonemptySubsets V, ∑ v ∈ S, c v * lam S := by
        refine Finset.sum_congr rfl fun S _ ↦ by rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ S ∈ nonemptySubsets V, (∑ v ∈ S, c v) * lam S := by
        refine Finset.sum_congr rfl fun S _ ↦ (Finset.sum_mul _ _ _).symm

/-- Equivalence of `\oldBP` and the `k`-VCP (`Section 1.1.2`). -/
theorem extendedE1_equiv_kVCP {G : SimpleGraph V} {C' : Finset (Finset V)}
    (hC' : IsEdgeCoveringCliques G C') (c : V → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (∀ lam, IsExtendedE1Sol C' k lam →
      let V₀ := Finset.univ.filter fun v ↦ ∑ S ∈ vertexSubsets v, lam S = 0
      IsKVertexCut G k V₀ ∧ cutCost c V₀ = (∑ v : V, c v) - extendedE1Obj c lam) ∧
    (∀ V₀, IsKVertexCut G k V₀ →
      ∃ lam, IsExtendedE1Sol C' k lam ∧ extendedE1Obj c lam = (∑ v : V, c v) - cutCost c V₀) ∧
    (∀ lam, IsExtendedE1Sol C' k lam →
      ((∀ lam', IsExtendedE1Sol C' k lam' → extendedE1Obj c lam' ≤ extendedE1Obj c lam) ↔
        IsOptKVertexCut G c k (Finset.univ.filter fun v ↦ ∑ S ∈ vertexSubsets v, lam S = 0))) := by
  have h1 : ∀ lam, IsExtendedE1Sol C' k lam →
      let V₀ := Finset.univ.filter fun v ↦ ∑ S ∈ vertexSubsets v, lam S = 0
      IsKVertexCut G k V₀ ∧ cutCost c V₀ = (∑ v : V, c v) - extendedE1Obj c lam :=
    fun lam hlam ↦ ⟨(extendedE1_feasible_iff hC' hk _).mpr ⟨lam, hlam, rfl⟩,
      extendedE1_obj_eq_cutCost hlam c⟩
  have h2 : ∀ V₀, IsKVertexCut G k V₀ →
      ∃ lam, IsExtendedE1Sol C' k lam ∧ extendedE1Obj c lam = (∑ v : V, c v) - cutCost c V₀ := by
    intro V₀ hcut
    obtain ⟨lam, hlam, hEq⟩ := (extendedE1_feasible_iff hC' hk V₀).mp hcut
    have hcost := extendedE1_obj_eq_cutCost hlam c
    rw [← hEq] at hcost
    exact ⟨lam, hlam, by linarith⟩
  refine ⟨h1, h2, fun lam hlam ↦ ?_⟩
  obtain ⟨hcut, hcost⟩ := h1 lam hlam
  constructor
  · intro hmax
    refine ⟨hcut, fun V₀' hcut' ↦ ?_⟩
    obtain ⟨lam', hlam', hcost'⟩ := h2 V₀' hcut'
    linarith [hmax lam' hlam']
  · rintro ⟨_, hmin⟩ lam' hlam'
    obtain ⟨hcut', hcost'⟩ := h1 lam' hlam'
    linarith [hmin _ hcut']

end ExtendedE1Model

end Papers.arxiv_2602_04984
