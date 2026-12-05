module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Azócar Carvajal, Ayush Basu,
   Christian Reiher, Vojtěch Rödl, Giovanne Santos, Mathias Schacht, "Canonical Ramsey theorem
   for graphs with clean intersections", arXiv:2606.16955, https://arxiv.org/abs/2606.16955.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16955.PatternsBranchUnion
public import Mathlib.Order.Sum.Order

/-!
# Color-Forcing Systems for Non-Intersecting Matching Patterns (`separated`, `overtop`)

Formalization of the non-intersecting matching-pattern constructions and color-forcing lemmas in
Section 3.3 of `arXiv:2606.16955`:

* `MatchingBranchIdx`, `matchingBranchCopy`, `matchingBranchCopies`, `matchingBranchGraph`,
  `matchingBranch_isSCycleWith`, `matchingSystem_isIndCopyIn`, `matchingSystem_forcing`,
  `matchingSystem_isConform`: shared branch index type and generic `S`-cycle matching-system
  helpers.
* `SeparatedBase`, `separatedBranchGraph`, `separatedBranchCopies`, `separatedSystemGraph`,
  `separatedSystemCopies`, `separatedBranch_isSCycle`, `extInl_mem_separatedSystemCopies`,
  `separatedSystem_isIndCopyIn`, `separatedSystem_forcing`, `separatedSystem_isConform`
  (`dfn:construct-matching`, `lemma:separated-edges`).
* `OvertopBase`, `overtopBranchGraph`, `overtopBranchCopies`, `overtopSystemGraph`,
  `overtopSystemCopies`, `overtopBranch_isSCycle`, `extInl_mem_overtopSystemCopies`,
  `overtopSystem_isIndCopyIn`, `overtopSystem_forcing`, `overtopSystem_isConform`
  (`dfn:construct-matching` variant, `lemma:overtop-edges`).
-/

public section

namespace Papers.arxiv_2606_16955

open SimpleGraph

/-! ### 1. Shared Branch Index Type and Generic `S`-Cycle System Helpers -/

section SharedHelpers

/-- Branch index type for matching and crossing forcing systems: ordered edges `f` of `F`
distinct from both `e₁` and `e₂`. -/
abbrev MatchingBranchIdx {W : Type*} [LinearOrder W] (F : SimpleGraph W)
    (e₁ e₂ : F.edgeSet) : Type _ :=
  { f : OrderedEdge F // f.toEdgeSet ≠ e₁ ∧ f.toEdgeSet ≠ e₂ }

/-- Cyclic successor of `0` is `1` when `2 ≤ l`. -/
theorem cyclicSucc_zero_eq_one {l : ℕ} (hl : 2 ≤ l) :
    cyclicSucc (⟨0, by omega⟩ : Fin l) = ⟨1, by omega⟩ := by
  apply Fin.ext
  change (0 + 1) % l = 1
  exact Nat.mod_eq_of_lt (by omega)

/-- Cyclic successor of the last element `n + 1` in `Fin (n + 2)` is `0`. -/
theorem cyclicSucc_add_one_last {n : ℕ} :
    cyclicSucc (⟨n + 1, by omega⟩ : Fin (n + 2)) = ⟨0, by omega⟩ := by
  apply Fin.ext
  change (n + 1 + 1) % (n + 2) = 0
  exact Nat.mod_self (n + 2)

/-- Cyclic successor of `i` when `i.1 + 1 < l`. -/
theorem cyclicSucc_succ_eq {l : ℕ} {i : Fin l} (hi : i.1 + 1 < l) :
    cyclicSucc i = ⟨i.1 + 1, hi⟩ := by
  apply Fin.ext
  change (i.1 + 1) % l = i.1 + 1
  exact Nat.mod_eq_of_lt hi

/-- Generic endpoint-validity certificate for matching and crossing skeletons using a tag map. -/
theorem matchingEndpoints_valid {W Af : Type*} [LinearOrder W] [LinearOrder Af]
    {F : SimpleGraph W} {e₁ e₂ : F.edgeSet} {l : ℕ} (hl4 : 4 ≤ l)
    (f : MatchingBranchIdx F e₁ e₂) (ι₀ : W ↪o Af) (x y : Fin l → Af)
    (tag : Af → ℕ) (tx ty : Fin l → ℕ)
    (htag_0 : ∀ w : W, tag (ι₀ w) = 0)
    (htx : ∀ j : Fin l, tag (x j) = tx j)
    (hty : ∀ j : Fin l, tag (y j) = ty j)
    (htx_zero : ∀ j : Fin l, tx j = 0 ↔ j.1 ≤ 1)
    (hty_zero : ∀ j : Fin l, ty j = 0 ↔ j.1 ≤ 1)
    (htx_inj : ∀ i j : Fin l, 2 ≤ i.1 → 2 ≤ j.1 → tx i = tx j → i = j)
    (hty_inj : ∀ i j : Fin l, 2 ≤ i.1 → 2 ≤ j.1 → ty i = ty j → i = j)
    (htxy_ne : ∀ i j : Fin l, 2 ≤ i.1 → 2 ≤ j.1 → tx i ≠ ty j)
    (hx0 : x ⟨0, by omega⟩ = ι₀ (edgeMin f.1.toEdgeSet.1))
    (hy0 : y ⟨0, by omega⟩ = ι₀ (edgeMax f.1.toEdgeSet.1))
    (hx1 : x ⟨1, by omega⟩ = ι₀ (edgeMin e₂.1))
    (hy1 : y ⟨1, by omega⟩ = ι₀ (edgeMax e₂.1)) :
    (∀ i j : Fin l, x i = x j → y i = y j → i = j) ∧
    (∀ i j : Fin l, i ≠ j → (x i = x j ∨ x i = y j ∨ y i = x j ∨ y i = y j) →
      j = cyclicSucc i ∨ i = cyclicSucc j) ∧
    (∀ j : Fin l, ∀ a ∈ ({x j, y j} : Set Af),
      a ∈ Set.range ι₀ ↔ j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩) := by
  let z : Bool → Fin l → Af := fun b i => if b then y i else x i
  let tz : Bool → Fin l → ℕ := fun b i => if b then ty i else tx i
  have htz : ∀ b i, tag (z b i) = tz b i := fun b i => by
    cases b <;> simp [z, tz, htx, hty]
  have htz_zero : ∀ b i, tz b i = 0 ↔ i.1 ≤ 1 := fun b i => by
    cases b <;> simp [tz, htx_zero, hty_zero]
  have htz_ne : ∀ (b₁ b₂ : Bool) {i j : Fin l}, i ≠ j → 2 ≤ i.1 → 2 ≤ j.1 →
      tz b₁ i ≠ tz b₂ j := by
    intro b₁ b₂ i j hij hi hj h
    cases b₁ <;> cases b₂ <;> simp only [tz, Bool.false_eq_true, ↓reduceIte] at h
    · exact hij (htx_inj i j hi hj h)
    · exact htxy_ne i j hi hj h
    · exact htxy_ne j i hj hi h.symm
    · exact hij (hty_inj i j hi hj h)
  have hpair_01 : ∀ i j : Fin l, i ≠ j → ∀ b₁ b₂ : Bool,
      z b₁ i = z b₂ j → i.1 ≤ 1 ∧ j.1 ≤ 1 := by
    intro i j hij b₁ b₂ heq
    have htag : tz b₁ i = tz b₂ j :=
      (htz b₁ i).symm.trans ((congrArg tag heq).trans (htz b₂ j))
    have hle_of_eq : ∀ (ba bb : Bool) (u v : Fin l), u ≠ v → tz ba u = tz bb v → u.1 ≤ 1 := by
      intro ba bb u v huv htu
      by_contra hu
      have hu2 : 2 ≤ u.1 := by omega
      by_cases hv : v.1 ≤ 1
      · exact ((htz_zero ba u).mp (htu.trans ((htz_zero bb v).mpr hv))).not_gt hu2
      · exact htz_ne ba bb huv hu2 (by omega) htu
    exact ⟨hle_of_eq b₁ b₂ i j hij htag, hle_of_eq b₂ b₁ j i hij.symm htag.symm⟩
  have hzero_one_swap : ∀ {i j : Fin l}, i ≠ j → i.1 ≤ 1 → j.1 ≤ 1 →
      (i = ⟨0, by omega⟩ ∧ j = ⟨1, by omega⟩) ∨
      (i = ⟨1, by omega⟩ ∧ j = ⟨0, by omega⟩) := by
    intro i j hij hi1 hj1
    by_cases hi0 : i.1 = 0
    · have : j.1 ≠ 0 := fun h => hij (Fin.ext (hi0.trans h.symm))
      exact Or.inl ⟨Fin.ext hi0, Fin.ext (show j.1 = 1 by omega)⟩
    · have hi_eq : i.1 = 1 := by omega
      have : j.1 ≠ 1 := fun h => hij (Fin.ext (hi_eq.trans h.symm))
      exact Or.inr ⟨Fin.ext hi_eq, Fin.ext (show j.1 = 0 by omega)⟩
  have hconsec : ∀ i j : Fin l, i ≠ j →
      (x i = x j ∨ x i = y j ∨ y i = x j ∨ y i = y j) →
      j = cyclicSucc i ∨ i = cyclicSucc j := by
    intro i j hij hor
    have h01 : i.1 ≤ 1 ∧ j.1 ≤ 1 := by
      rcases hor with h | h | h | h
      · exact hpair_01 i j hij false false h
      · exact hpair_01 i j hij false true h
      · exact hpair_01 i j hij true false h
      · exact hpair_01 i j hij true true h
    have hs0 := cyclicSucc_zero_eq_one (l := l) (by omega)
    rcases hzero_one_swap hij h01.1 h01.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hs0.symm
    · exact Or.inr hs0.symm
  have hinj : ∀ i j : Fin l, x i = x j → y i = y j → i = j := by
    intro i j hxeq hyeq
    by_contra hij
    obtain ⟨hi1, hj1⟩ := hpair_01 i j hij false false hxeq
    apply f.2.2
    apply Subtype.ext
    rw [← mk_edgeMin_edgeMax f.1.toEdgeSet.1, ← mk_edgeMin_edgeMax e₂.1]
    rcases hzero_one_swap hij hi1 hj1 with ⟨hi0, hj1'⟩ | ⟨hi1', hj0⟩
    · rw [hi0, hj1', hx0, hx1] at hxeq; rw [hi0, hj1', hy0, hy1] at hyeq
      rw [ι₀.injective hxeq, ι₀.injective hyeq]
    · rw [hi1', hj0, hx1, hx0] at hxeq; rw [hi1', hj0, hy1, hy0] at hyeq
      rw [ι₀.injective hxeq.symm, ι₀.injective hyeq.symm]
  have hrange : ∀ j : Fin l, ∀ a ∈ ({x j, y j} : Set Af),
      a ∈ Set.range ι₀ ↔ j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := by
    intro j a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    refine ⟨fun ⟨w, hw⟩ => ?_, ?_⟩
    · have ht0 : tag a = 0 := hw ▸ htag_0 w
      have hj1 : j.1 ≤ 1 := by
        rcases ha with rfl | rfl
        · exact (htx_zero j).mp ((htx j).symm.trans ht0)
        · exact (hty_zero j).mp ((hty j).symm.trans ht0)
      by_cases hj0 : j.1 = 0
      · exact Or.inl (Fin.ext hj0)
      · exact Or.inr (Fin.ext (show j.1 = 1 by omega))
    · rintro (rfl | rfl)
      · rcases ha with rfl | rfl <;> [exact ⟨_, hx0.symm⟩; exact ⟨_, hy0.symm⟩]
      · rcases ha with rfl | rfl <;> [exact ⟨_, hx1.symm⟩; exact ⟨_, hy1.symm⟩]
  exact ⟨hinj, hconsec, hrange⟩

/-- Standard tag-function validity for `separated` and `overtop` skeletons. -/
theorem stdTag_valid {l : ℕ} :
    let tx : Fin l → ℕ := fun j => if j.1 ≤ 1 then 0 else 2 * j.1 - 3
    let ty : Fin l → ℕ := fun j => if j.1 ≤ 1 then 0 else 2 * j.1 - 2
    (∀ j : Fin l, tx j = 0 ↔ j.1 ≤ 1) ∧
    (∀ j : Fin l, ty j = 0 ↔ j.1 ≤ 1) ∧
    (∀ i j : Fin l, 2 ≤ i.1 → 2 ≤ j.1 → tx i = tx j → i = j) ∧
    (∀ i j : Fin l, 2 ≤ i.1 → 2 ≤ j.1 → ty i = ty j → i = j) ∧
    (∀ i j : Fin l, 2 ≤ i.1 → 2 ≤ j.1 → tx i ≠ ty j) := by
  refine ⟨fun j => ?_, fun j => ?_, fun i j hi hj h => ?_,
    fun i j hi hj h => ?_, fun i j hi hj h => ?_⟩
  · dsimp only; split_ifs <;> omega
  · dsimp only; split_ifs <;> omega
  · dsimp only at h; split_ifs at h <;> exact Fin.ext (by omega)
  · dsimp only at h; split_ifs at h <;> exact Fin.ext (by omega)
  · dsimp only at h; split_ifs at h <;> omega

/-- Skeleton edge `2` is vertex-disjoint from all other skeleton edges under `stdTag`. -/
theorem stdTag_disjoint_two {Af : Type*} {k : ℕ} (hk : 2 ≤ k)
    (x y : Fin (k + 2) → Af) (tag : Af → ℕ)
    (htx : ∀ j : Fin (k + 2), tag (x j) = if j.1 ≤ 1 then 0 else 2 * j.1 - 3)
    (hty : ∀ j : Fin (k + 2), tag (y j) = if j.1 ≤ 1 then 0 else 2 * j.1 - 2) :
    5 ≤ k + 2 ∨ ∃ k₀ : Fin (k + 2), ∀ j : Fin (k + 2), j ≠ k₀ →
      x k₀ ≠ x j ∧ x k₀ ≠ y j ∧ y k₀ ≠ x j ∧ y k₀ ≠ y j := by
  refine Or.inr ⟨⟨2, by omega⟩, fun j hj => ?_⟩
  have hj_ne : j.1 ≠ 2 := fun h => hj (Fin.ext h)
  have hx2 : tag (x ⟨2, by omega⟩) = 1 := by simp [htx]
  have hy2 : tag (y ⟨2, by omega⟩) = 2 := by simp [hty]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg tag h; rw [hx2, htx] at this; split_ifs at this; omega
  · have := congrArg tag h; rw [hx2, hty] at this; split_ifs at this; omega
  · have := congrArg tag h; rw [hy2, htx] at this; split_ifs at this; omega
  · have := congrArg tag h; rw [hy2, hty] at this; split_ifs at this; omega

/-- The `i`-th copy embedding of a constructive `S`-cycle matching branch system. -/
noncomputable def matchingBranchCopy {W Af : Type*} [LinearOrder W] [LinearOrder Af]
    {l : ℕ} (K : Fin l → Finset W) (ι : Fin l → (W → Af))
    (hmono : ∀ i : Fin l, ∀ a ∈ K i, ∀ b ∈ K i, a < b → ι i a < ι i b)
    (i : Fin l) : W ↪o ExtVert Af (Fin l) W :=
  extCopyMap i (K i) (ι i) (hmono i)

theorem matchingBranchCopy_def {W Af : Type*} [LinearOrder W] [LinearOrder Af]
    {l : ℕ} (K : Fin l → Finset W) (ι : Fin l → (W → Af))
    (hmono : ∀ i : Fin l, ∀ a ∈ K i, ∀ b ∈ K i, a < b → ι i a < ι i b)
    (i : Fin l) :
    matchingBranchCopy K ι hmono i = extCopyMap i (K i) (ι i) (hmono i) := by rfl

@[simp]
theorem matchingBranchCopy_apply {W Af : Type*} [LinearOrder W] [LinearOrder Af]
    {l : ℕ} (K : Fin l → Finset W) (ι : Fin l → (W → Af))
    (hmono : ∀ i : Fin l, ∀ a ∈ K i, ∀ b ∈ K i, a < b → ι i a < ι i b)
    (i : Fin l) (w : W) :
    matchingBranchCopy K ι hmono i w = extCopyMap i (K i) (ι i) (hmono i) w := by rfl

/-- Copy family of a constructive `S`-cycle matching branch system. -/
noncomputable def matchingBranchCopies {W Af : Type*} [LinearOrder W] [LinearOrder Af]
    {l : ℕ} (K : Fin l → Finset W) (ι : Fin l → (W → Af))
    (hmono : ∀ i : Fin l, ∀ a ∈ K i, ∀ b ∈ K i, a < b → ι i a < ι i b) :
    Set (W ↪o ExtVert Af (Fin l) W) :=
  Set.range (matchingBranchCopy K ι hmono)

theorem matchingBranchCopies_def {W Af : Type*} [LinearOrder W] [LinearOrder Af]
    {l : ℕ} (K : Fin l → Finset W) (ι : Fin l → (W → Af))
    (hmono : ∀ i : Fin l, ∀ a ∈ K i, ∀ b ∈ K i, a < b → ι i a < ι i b) :
    matchingBranchCopies K ι hmono = Set.range (matchingBranchCopy K ι hmono) := by rfl

/-- Ambient subgraph of a constructive `S`-cycle matching branch system. -/
noncomputable def matchingBranchGraph {W Af : Type*} [LinearOrder W] [LinearOrder Af]
    (F : SimpleGraph W) {l : ℕ} (K : Fin l → Finset W) (ι : Fin l → (W → Af))
    (hmono : ∀ i : Fin l, ∀ a ∈ K i, ∀ b ∈ K i, a < b → ι i a < ι i b) :
    Subgraph (⊤ : SimpleGraph (ExtVert Af (Fin l) W)) :=
  ⨆ i : Fin l, copySubgraph F (matchingBranchCopy K ι hmono i)

theorem matchingBranchGraph_def {W Af : Type*} [LinearOrder W] [LinearOrder Af]
    (F : SimpleGraph W) {l : ℕ} (K : Fin l → Finset W) (ι : Fin l → (W → Af))
    (hmono : ∀ i : Fin l, ∀ a ∈ K i, ∀ b ∈ K i, a < b → ι i a < ι i b) :
    matchingBranchGraph F K ι hmono =
      ⨆ i : Fin l, copySubgraph F (matchingBranchCopy K ι hmono i) := by rfl

private theorem isSCycleWith_of_four_le {W V : Type*} [LinearOrder W] [LinearOrder V]
    {Z : Subgraph (⊤ : SimpleGraph V)} {F : SimpleGraph W}
    {S : Subgraph (⊤ : SimpleGraph V)} {l : ℕ} {e : Fin l → Sym2 V}
    {φ : Fin l → (W ↪o V)} (hl4 : 4 ≤ l)
    (hdisj : 5 ≤ l ∨ ∃ k₀ : Fin l, ∀ j : Fin l, j ≠ k₀ → ∀ v : V, v ∈ e k₀ → v ∉ e j)
    (hs : IsSCycleSkeleton S e)
    (hsup : Z = ⨆ i : Fin l, copySubgraph F (φ i))
    (hedge : ∀ i j : Fin l,
      e j ∈ (copySubgraph F (φ i)).spanningCoe.edgeSet ↔ j = i ∨ j = cyclicSucc i)
    (hvs : ∀ i : Fin l, Set.range (φ i) ∩ S.verts = {v : V | v ∈ e i ∨ v ∈ e (cyclicSucc i)})
    (hinter : ∀ i j : Fin l, i ≠ j →
      Set.range (φ i) ∩ Set.range (φ j) =
        {v : V | v ∈ e i ∨ v ∈ e (cyclicSucc i)} ∩
        {v : V | v ∈ e j ∨ v ∈ e (cyclicSucc j)}) :
    IsSCycleWith Z F S e φ := by
  by_cases hl5 : 5 ≤ l
  · exact IsSCycleWith.of_five_le hl5 hs hsup hedge hvs hinter
  · rcases hdisj with hl5' | ⟨k₀, hk₀⟩
    · exact (hl5 hl5').elim
    · have hl_eq : l = 4 := by omega
      subst hl_eq
      have hinter_succ : ∀ i : Fin 4,
          Set.range (φ i) ∩ Set.range (φ (cyclicSucc i)) = {v : V | v ∈ e (cyclicSucc i)} := by
        intro i
        rw [hinter i (cyclicSucc i) (cyclicSucc_ne (by omega) i).symm]
        ext v; simp only [Set.mem_inter_iff]
        refine ⟨?_, fun hv => ⟨Or.inr hv, Or.inl hv⟩⟩
        rintro ⟨h1 | h1, h2 | h2⟩
        · exact h2
        · rcases hs.consecutive i (cyclicSucc (cyclicSucc i))
              (cyclicSucc_cyclicSucc_ne (by omega) i).symm ⟨v, h1, h2⟩ with hc | hc
          · exact (cyclicSucc_ne (by omega) _ hc).elim
          · exact (cyclicSucc_three_ne (by omega) i hc.symm).elim
        · exact h1
        · exact h1
      have hsub_s2 : ∀ i : Fin 4,
          (Set.range (φ i) ∩ Set.range (φ (cyclicSucc (cyclicSucc i)))).Subsingleton := by
        intro i
        let s1 := cyclicSucc i; let s2 := cyclicSucc s1; let s3 := cyclicSucc s2
        have hs1v : s1.1 = (i.1 + 1) % 4 := rfl
        have hs2v : s2.1 = (i.1 + 2) % 4 := by simp [s2, s1]
        have hs3v : s3.1 = (i.1 + 3) % 4 := by simp [s3, s2, s1]
        have hs4 : cyclicSucc s3 = i := by
          apply Fin.ext; change (s3.1 + 1) % 4 = i.1; have := i.isLt; rw [hs3v]; omega
        have hij : i ≠ s2 := (cyclicSucc_cyclicSucc_ne (by omega) i).symm
        have h21 : s2 ≠ s1 := cyclicSucc_ne (by omega) s1
        have h30 : s3 ≠ i := cyclicSucc_three_ne (by omega) i
        have h31 : s3 ≠ s1 := cyclicSucc_cyclicSucc_ne (by omega) s1
        have h32 : s3 ≠ s2 := cyclicSucc_ne (by omega) s2
        have hcases : ∀ v ∈ Set.range (φ i) ∩ Set.range (φ s2),
            (v ∈ e i ∧ v ∈ e s3) ∨ (v ∈ e s1 ∧ v ∈ e s2) := by
          intro v hv; rw [hinter i s2 hij] at hv
          rcases hv with ⟨hi | hi, hj | hj⟩
          · rcases hs.consecutive i s2 hij ⟨v, hi, hj⟩ with hc | hc
            · exact (h21 hc).elim
            · exact (h30 hc.symm).elim
          · exact Or.inl ⟨hi, hj⟩
          · exact Or.inr ⟨hi, hj⟩
          · rcases hs.consecutive s1 s3 h31.symm ⟨v, hi, hj⟩ with hc | hc
            · exact (h32 hc).elim
            · rw [hs4] at hc; exact (cyclicSucc_ne (by omega) i hc).elim
        have hk_ne : ∀ {a b : Fin 4} {v : V}, a ≠ b → (k₀ = a ∨ k₀ = b) →
            ¬ (v ∈ e a ∧ v ∈ e b) := by
          rintro a b v hab (rfl | rfl) ⟨ha, hb⟩
          · exact hk₀ b hab.symm v ha hb
          · exact hk₀ a hab v hb ha
        have hk_split : (k₀ = i ∨ k₀ = s3) ∨ (k₀ = s1 ∨ k₀ = s2) := by
          have hklt := k₀.isLt; have hilt := i.isLt
          rcases (by omega :
              k₀.1 = i.1 ∨ k₀.1 = s3.1 ∨ k₀.1 = s1.1 ∨ k₀.1 = s2.1) with h | h | h | h <;>
            simp [Fin.ext h]
        rcases hk_split with h | h
        · exact (hs.mem_inter_subsingleton h21.symm).anti fun v hv =>
            (hcases v hv).resolve_left (hk_ne h30.symm h)
        · exact (hs.mem_inter_subsingleton h30.symm).anti fun v hv =>
            (hcases v hv).resolve_right (hk_ne h21.symm h)
      refine ⟨hs, fun i => ⟨fun w => ?_, fun u v => ?_⟩, hsup, hedge, hvs, hinter⟩
      · rw [hsup, Subgraph.verts_iSup, Set.mem_iUnion]; exact ⟨i, Set.mem_range_self w⟩
      · refine ⟨fun hadj => ?_, fun hadj => ?_⟩
        · rw [hsup, Subgraph.iSup_adj] at hadj; obtain ⟨j, hj⟩ := hadj
          by_cases hij : i = j
          · subst hij; exact (copySubgraph_adj_apply F (φ i) u v).mp hj
          · have hu_in : φ i u ∈ Set.range (φ i) ∩ Set.range (φ j) :=
              ⟨Set.mem_range_self u, hj.fst_mem⟩
            have hv_in : φ i v ∈ Set.range (φ i) ∩ Set.range (φ j) :=
              ⟨Set.mem_range_self v, hj.snd_mem⟩
            have hne : φ i u ≠ φ i v := (copySubgraph F (φ j)).adj_sub hj
            have adj_of_edge : ∀ k : Fin 4, (k = i ∨ k = cyclicSucc i) →
                Set.range (φ i) ∩ Set.range (φ j) = {v : V | v ∈ e k} → F.Adj u v := by
              intro k hk heq
              have hmu : φ i u ∈ e k := (Set.ext_iff.mp heq (φ i u)).mp hu_in
              have hmv : φ i v ∈ e k := (Set.ext_iff.mp heq (φ i v)).mp hv_in
              have hes : e k = s(φ i u, φ i v) := by
                induction hk_eq : e k using Sym2.ind with
                | _ a b =>
                  rw [hk_eq, Sym2.mem_iff] at hmu hmv
                  rcases hmu with rfl | rfl <;> rcases hmv with hvb | hvb
                  · exact (hne hvb.symm).elim
                  · rw [hvb]
                  · rw [hvb, Sym2.eq_swap]
                  · exact (hne hvb.symm).elim
              have heFi := (hedge i k).mpr hk
              rwa [hes, SimpleGraph.mem_edgeSet, Subgraph.spanningCoe_adj,
                copySubgraph_adj_apply] at heFi
            by_cases h1 : j = cyclicSucc i
            · subst h1; exact adj_of_edge (cyclicSucc i) (Or.inr rfl) (hinter_succ i)
            · by_cases h2 : i = cyclicSucc j
              · subst h2; have heq := hinter_succ j; rw [Set.inter_comm] at heq
                exact adj_of_edge (cyclicSucc j) (Or.inl rfl) heq
              · have hcases : j = cyclicSucc (cyclicSucc i) ∨
                    i = cyclicSucc (cyclicSucc j) := by
                  obtain ⟨w, hw⟩ := (⟨φ i u, hu_in⟩ : (Set.range (φ i) ∩ Set.range (φ j)).Nonempty)
                  rw [hinter i j hij] at hw
                  rcases hw with ⟨hwi | hwi, hwj | hwj⟩
                  · rcases hs.consecutive i j hij ⟨w, hwi, hwj⟩ with c | c
                    · exact (h1 c).elim
                    · exact (h2 c).elim
                  · rcases hs.consecutive i (cyclicSucc j) h2 ⟨w, hwi, hwj⟩ with c | c
                    · exact (hij (cyclicSucc_injective c.symm)).elim
                    · exact Or.inr c
                  · rcases hs.consecutive (cyclicSucc i) j (Ne.symm h1) ⟨w, hwi, hwj⟩ with c | c
                    · exact Or.inl c
                    · exact (hij (cyclicSucc_injective c)).elim
                  · have hc : cyclicSucc i ≠ cyclicSucc j :=
                      fun h' => hij (cyclicSucc_injective h')
                    rcases hs.consecutive (cyclicSucc i) (cyclicSucc j) hc ⟨w, hwi, hwj⟩ with
                      c | c
                    · exact (h1 (cyclicSucc_injective c)).elim
                    · exact (h2 (cyclicSucc_injective c)).elim
                rcases hcases with rfl | rfl
                · exact (hne (hsub_s2 i hu_in hv_in)).elim
                · rw [Set.inter_comm] at hu_in hv_in
                  exact (hne (hsub_s2 j hu_in hv_in)).elim
        · rw [hsup, Subgraph.iSup_adj]; exact ⟨i, (copySubgraph_adj_apply F (φ i) u v).mpr hadj⟩

/-- Constructive verification of `IsSCycleWith` for `(matchingBranchGraph F K ι hmono, ...)`,
applicable both for all `l ≥ 5` and for `l = 4` whenever one skeleton edge is vertex-disjoint
from all others. -/
theorem matchingBranch_isSCycleWith {W Af : Type*} [LinearOrder W] [LinearOrder Af]
    (F : SimpleGraph W) {l : ℕ} (hl4 : 4 ≤ l)
    (ι₀ : W ↪o Af) (x y : Fin l → Af)
    (hxy : ∀ j : Fin l, x j < y j)
    (hxy_inj : ∀ i j : Fin l, x i = x j → y i = y j → i = j)
    (hconsec_A : ∀ i j : Fin l, i ≠ j →
      (x i = x j ∨ x i = y j ∨ y i = x j ∨ y i = y j) →
      j = cyclicSucc i ∨ i = cyclicSucc j)
    (hdisj_A : 5 ≤ l ∨ ∃ k₀ : Fin l, ∀ j : Fin l, j ≠ k₀ →
      x k₀ ≠ x j ∧ x k₀ ≠ y j ∧ y k₀ ≠ x j ∧ y k₀ ≠ y j)
    (hS_range_ι₀ : ∀ j : Fin l, ∀ a ∈ ({x j, y j} : Set Af),
      a ∈ Set.range ι₀ ↔ j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩)
    (K : Fin l → Finset W) (ι : Fin l → (W → Af))
    (hmono : ∀ i : Fin l, ∀ a ∈ K i, ∀ b ∈ K i, a < b → ι i a < ι i b)
    (hι0 : ι ⟨0, by omega⟩ = ι₀)
    (hKi_img : ∀ i : Fin l, i ≠ ⟨0, by omega⟩ →
      ι i '' (K i : Set W) = {x i, y i, x (cyclicSucc i), y (cyclicSucc i)})
    (hedge_i : ∀ i : Fin l,
      (∃ g₁ : F.edgeSet, edgeMin g₁.1 ∈ K i ∧ edgeMax g₁.1 ∈ K i ∧
        ι i (edgeMin g₁.1) = x i ∧ ι i (edgeMax g₁.1) = y i) ∧
      (∃ g₂ : F.edgeSet, edgeMin g₂.1 ∈ K i ∧ edgeMax g₂.1 ∈ K i ∧
        ι i (edgeMin g₂.1) = x (cyclicSucc i) ∧ ι i (edgeMax g₂.1) = y (cyclicSucc i))) :
    let xV : Fin l → ExtVert Af (Fin l) W := fun j => extInl (x j)
    let yV : Fin l → ExtVert Af (Fin l) W := fun j => extInl (y j)
    have hxyV : ∀ j : Fin l, xV j ≠ yV j := fun j h => (hxy j).ne (extInl.injective h)
    IsSCycleWith (matchingBranchGraph F K ι hmono) F
      (skeletonOfPairs xV yV hxyV)
      (fun j => s(xV j, yV j))
      (matchingBranchCopy K ι hmono) := by
  intro xV yV hxyV
  let Vf := ExtVert Af (Fin l) W
  let eS : Fin l → Sym2 Vf := fun j => s(xV j, yV j)
  let S : Subgraph (⊤ : SimpleGraph Vf) := skeletonOfPairs xV yV hxyV
  let φ : Fin l → (W ↪o Vf) := matchingBranchCopy K ι hmono
  have hconsecV : ∀ i j : Fin l, i ≠ j → (∃ v : Vf, v ∈ eS i ∧ v ∈ eS j) →
      j = cyclicSucc i ∨ i = cyclicSucc j := by
    intro i j hij ⟨v, hvi, hvj⟩
    simp only [eS, xV, yV, Sym2.mem_iff] at hvi hvj
    apply hconsec_A i j hij
    rcases hvi with rfl | rfl <;> rcases hvj with h2 | h2
    · exact Or.inl (extInl.injective h2)
    · exact Or.inr (Or.inl (extInl.injective h2))
    · exact Or.inr (Or.inr (Or.inl (extInl.injective h2)))
    · exact Or.inr (Or.inr (Or.inr (extInl.injective h2)))
  have hSkel : IsSCycleSkeleton S eS :=
    { three_le := by omega
      mem_edgeSet := fun i => skeletonOfPairs_mem_edgeSet xV yV hxyV i
      edge_inj := by
        intro i j hij
        obtain ⟨hx_eq, hy_eq⟩ := sym2_eq_of_ordered_pair
          ((extInl : Af ↪o Vf).strictMono (hxy i)) ((extInl : Af ↪o Vf).strictMono (hxy j)) hij
        exact hxy_inj i j (extInl.injective hx_eq) (extInl.injective hy_eq)
      edge_surj := fun _ _ hadj => skeletonOfPairs_edge_surj xV yV hxyV hadj
      no_isolated := skeletonOfPairs_no_isolated xV yV hxyV
      consecutive := hconsecV
      at_most_two_edges := fun _ _ _ _ hij hjk hik hi hj hk =>
        IsSCycleSkeleton.at_most_two_edges_of_four_le hl4 hconsecV hij hjk hik hi hj hk }
  have hdisjV : 5 ≤ l ∨ ∃ k₀ : Fin l, ∀ j : Fin l, j ≠ k₀ → ∀ v : Vf, v ∈ eS k₀ → v ∉ eS j := by
    rcases hdisj_A with hl5 | ⟨k₀, hk₀⟩
    · exact Or.inl hl5
    · refine Or.inr ⟨k₀, fun j hj v hv₀ hvj => ?_⟩
      obtain ⟨h1, h2, h3, h4⟩ := hk₀ j hj
      simp only [eS, xV, yV, Sym2.mem_iff] at hv₀ hvj
      rcases hv₀ with rfl | rfl <;> rcases hvj with h | h <;>
        [exact h1 (extInl.injective h); exact h2 (extInl.injective h);
         exact h3 (extInl.injective h); exact h4 (extInl.injective h)]
  have hφi_mem_eq : ∀ (i : Fin l) {w : W} (hw : w ∈ K i) {a : Af} (ha : ι i w = a),
      φ i w = extInl a := fun i _ hw _ ha =>
    (extCopyMap_of_mem (hmono i) hw).trans (congrArg extInl ha)
  have hedge : ∀ i j : Fin l,
      eS j ∈ (copySubgraph F (φ i)).spanningCoe.edgeSet ↔ j = i ∨ j = cyclicSucc i := by
    intro i j
    refine ⟨fun hed => ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeSet, Subgraph.spanningCoe_adj, copySubgraph_adj] at hed
      obtain ⟨u, v, hu, hv, _⟩ := hed
      have huK : u ∈ K i := (extCopyMap_mem_range_extInl_iff (hmono i)).mp ⟨x j, hu.symm⟩
      have hvK : v ∈ K i := (extCopyMap_mem_range_extInl_iff (hmono i)).mp ⟨y j, hv.symm⟩
      have hιu : ι i u = x j := extInl.injective ((extCopyMap_of_mem (hmono i) huK).symm.trans hu)
      have hιv : ι i v = y j := extInl.injective ((extCopyMap_of_mem (hmono i) hvK).symm.trans hv)
      by_cases hi0 : i = ⟨0, by omega⟩
      · subst hi0
        rw [hι0] at hιu
        rcases (hS_range_ι₀ j (x j) (Or.inl rfl)).mp ⟨u, hιu⟩ with h0 | h1
        · exact Or.inl h0
        · right; rw [h1]; exact (cyclicSucc_zero_eq_one (by omega)).symm
      · have hxu : x j ∈ ι i '' (K i : Set W) := ⟨u, huK, hιu⟩
        have hyv : y j ∈ ι i '' (K i : Set W) := ⟨v, hvK, hιv⟩
        rw [hKi_img i hi0] at hxu hyv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxu hyv
        by_cases hji : j = i
        · exact Or.inl hji
        · by_cases hjs : j = cyclicSucc i
          · exact Or.inr hjs
          · exfalso
            have h_in_i : x j = x i ∨ x j = y i ∨ y j = x i ∨ y j = y i := by
              rcases hxu with hx | hx | hx | hx
              · exact Or.inl hx
              · exact Or.inr (Or.inl hx)
              · rcases hyv with hy | hy | hy | hy
                · exact Or.inr (Or.inr (Or.inl hy))
                · exact Or.inr (Or.inr (Or.inr hy))
                · exact absurd (hx.trans hy.symm) (hxy j).ne
                · exact absurd (hxy_inj j (cyclicSucc i) hx hy) hjs
              · rcases hyv with hy | hy | hy | hy
                · exact Or.inr (Or.inr (Or.inl hy))
                · exact Or.inr (Or.inr (Or.inr hy))
                · have hlt := hxy j; rw [hx, hy] at hlt
                  exact absurd (hlt.trans (hxy (cyclicSucc i))) (lt_irrefl _)
                · exact absurd (hx.trans hy.symm) (hxy j).ne
            have h_in_si : x j = x (cyclicSucc i) ∨ x j = y (cyclicSucc i) ∨
                y j = x (cyclicSucc i) ∨ y j = y (cyclicSucc i) := by
              rcases hxu with hx | hx | hx | hx
              · rcases hyv with hy | hy | hy | hy
                · exact absurd (hx.trans hy.symm) (hxy j).ne
                · exact absurd (hxy_inj j i hx hy) hji
                · exact Or.inr (Or.inr (Or.inl hy))
                · exact Or.inr (Or.inr (Or.inr hy))
              · rcases hyv with hy | hy | hy | hy
                · have hlt := hxy j; rw [hx, hy] at hlt
                  exact absurd (hlt.trans (hxy i)) (lt_irrefl _)
                · exact absurd (hx.trans hy.symm) (hxy j).ne
                · exact Or.inr (Or.inr (Or.inl hy))
                · exact Or.inr (Or.inr (Or.inr hy))
              · exact Or.inl hx
              · exact Or.inr (Or.inl hx)
            have h1 : i = cyclicSucc j :=
              (hconsec_A j i hji h_in_i).elim id fun h2 => absurd h2 hjs
            have h2 : j = cyclicSucc (cyclicSucc i) :=
              (hconsec_A j (cyclicSucc i) hjs h_in_si).elim
                (fun h => absurd (cyclicSucc_injective h.symm) hji) id
            have h3 : cyclicSucc (cyclicSucc (cyclicSucc j)) = j := by rw [← h1, ← h2]
            exact cyclicSucc_three_ne hl4 j h3
    · rintro (hj_eq | hj_eq) <;> rw [hj_eq]
      · obtain ⟨g₁, ha, hb, hxa, hyb⟩ := (hedge_i i).1
        exact copySubgraph_mem_edgeSet_of_endpoints F (φ i)
          (edgeMin_adj_edgeMax g₁) (hφi_mem_eq i ha hxa) (hφi_mem_eq i hb hyb)
      · obtain ⟨g₂, ha, hb, hxa, hyb⟩ := (hedge_i i).2
        exact copySubgraph_mem_edgeSet_of_endpoints F (φ i)
          (edgeMin_adj_edgeMax g₂) (hφi_mem_eq i ha hxa) (hφi_mem_eq i hb hyb)
  have hvs : ∀ i : Fin l,
      Set.range (φ i) ∩ S.verts = {v : Vf | v ∈ eS i ∨ v ∈ eS (cyclicSucc i)} := by
    intro i; ext v
    refine ⟨?_, ?_⟩
    · rintro ⟨hvφ, hvS⟩
      obtain ⟨j, hjv⟩ := Set.mem_iUnion.mp (hSkel.no_isolated hvS)
      simp only [Set.mem_ofPred_eq, eS, xV, yV, Sym2.mem_iff] at hjv
      have hmem_case : ∀ {a : Af}, v = extInl a → a ∈ ({x j, y j} : Set Af) →
          v ∈ eS i ∨ v ∈ eS (cyclicSucc i) := by
        intro a rfl ha_mem
        have haK : a ∈ ι i '' (K i : Set W) := by
          obtain ⟨w, hw⟩ := hvφ
          have hwK : w ∈ K i := (extCopyMap_mem_range_extInl_iff (hmono i)).mp ⟨a, hw.symm⟩
          exact ⟨w, hwK, extInl.injective ((extCopyMap_of_mem (hmono i) hwK).symm.trans hw)⟩
        by_cases hi0 : i = ⟨0, by omega⟩
        · subst hi0; rw [hι0] at haK; obtain ⟨w, _, hwa⟩ := haK
          rcases (hS_range_ι₀ j a ha_mem).mp ⟨w, hwa⟩ with h0 | h1
          · left; rw [← h0, Sym2.mem_iff]; exact hjv
          · right; rw [cyclicSucc_zero_eq_one (by omega), ← h1, Sym2.mem_iff]; exact hjv
        · rw [hKi_img i hi0] at haK
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, eS, xV, yV, Sym2.mem_iff] at haK ⊢
          rcases haK with rfl | rfl | rfl | rfl <;> tauto
      rcases hjv with rfl | rfl
      · exact hmem_case rfl (Or.inl rfl)
      · exact hmem_case rfl (Or.inr rfl)
    · intro hv
      have hv_in : ∀ k : Fin l, v ∈ eS k → k = i ∨ k = cyclicSucc i →
          v ∈ Set.range (φ i) ∧ v ∈ S.verts := by
        intro k hvk hk
        have hedS := hSkel.mem_edgeSet k; have hedF := (hedge i k).mpr hk
        simp only [eS, xV, yV, Sym2.mem_iff] at hvk
        rcases hvk with rfl | rfl <;>
          rw [SimpleGraph.mem_edgeSet, Subgraph.spanningCoe_adj] at hedS hedF
        · exact ⟨hedF.fst_mem, hedS.fst_mem⟩
        · exact ⟨hedF.snd_mem, hedS.snd_mem⟩
      exact hv.elim (fun h => hv_in i h (Or.inl rfl)) (fun h => hv_in (cyclicSucc i) h (Or.inr rfl))
  have hinter : ∀ i j : Fin l, i ≠ j →
      Set.range (φ i) ∩ Set.range (φ j) =
        {v : Vf | v ∈ eS i ∨ v ∈ eS (cyclicSucc i)} ∩
        {v : Vf | v ∈ eS j ∨ v ∈ eS (cyclicSucc j)} := by
    intro i j hij
    refine Set.Subset.antisymm ?_ fun v ⟨hvi, hvj⟩ =>
      ⟨((Set.ext_iff.mp (hvs i) v).mpr hvi).1, ((Set.ext_iff.mp (hvs j) v).mpr hvj).1⟩
    intro v ⟨hvi, hvj⟩
    have hv_in_range : v ∈ Set.range (φ i) ∩ Set.range (φ j) := ⟨hvi, hvj⟩
    dsimp only [φ, matchingBranchCopy] at hv_in_range
    rw [range_extCopyMap_inter hij] at hv_in_range
    obtain ⟨a, ⟨ha_i, ha_j⟩, rfl⟩ := hv_in_range
    have hmem_S : ∀ {k : Fin l}, k ≠ ⟨0, by omega⟩ → a ∈ ι k '' (K k : Set W) →
        (extInl a : Vf) ∈ S.verts := by
      intro k hk0 ha_k; rw [hKi_img k hk0] at ha_k
      rcases ha_k with rfl | rfl | rfl | rfl <;>
        [exact (hSkel.mem_edgeSet k).fst_mem; exact (hSkel.mem_edgeSet k).snd_mem;
         exact (hSkel.mem_edgeSet (cyclicSucc k)).fst_mem;
         exact (hSkel.mem_edgeSet (cyclicSucc k)).snd_mem]
    have hvS : (extInl a : Vf) ∈ S.verts :=
      if hj0 : j = ⟨0, by omega⟩ then hmem_S (fun h => hij (h.trans hj0.symm)) ha_i
      else hmem_S hj0 ha_j
    exact ⟨(Set.ext_iff.mp (hvs i) (extInl a)).mp ⟨hvi, hvS⟩,
      (Set.ext_iff.mp (hvs j) (extInl a)).mp ⟨hvj, hvS⟩⟩
  exact isSCycleWith_of_four_le hl4 hdisjV hSkel rfl hedge hvs hinter

/-- Every copy in the free amalgamation of `matchingBranchCopies` is an ordered induced copy of
`F`. -/
theorem matchingSystem_isIndCopyIn {W Af : Type*} [LinearOrder W] [Fintype W]
    [LinearOrder Af] {F : SimpleGraph W} {e₁ e₂ : F.edgeSet} {l : ℕ} (hl : 1 ≤ l)
    (K : MatchingBranchIdx F e₁ e₂ → Fin l → Finset W)
    (ι : MatchingBranchIdx F e₁ e₂ → Fin l → (W → Af))
    (hmono : ∀ f i, ∀ a ∈ K f i, ∀ b ∈ K f i, a < b → ι f i a < ι f i b)
    (x y : MatchingBranchIdx F e₁ e₂ → Fin l → Af)
    (hxy : ∀ f j, x f j < y f j)
    (hSw : ∀ f : MatchingBranchIdx F e₁ e₂,
      let xV : Fin l → ExtVert Af (Fin l) W := fun j => extInl (x f j)
      let yV : Fin l → ExtVert Af (Fin l) W := fun j => extInl (y f j)
      have hxyV : ∀ j : Fin l, xV j ≠ yV j := fun j h => (hxy f j).ne (extInl.injective h)
      IsSCycleWith (matchingBranchGraph F (K f) (ι f) (hmono f)) F
        (skeletonOfPairs xV yV hxyV) (fun j => s(xV j, yV j))
        (matchingBranchCopy (K f) (ι f) (hmono f))) :
    let Bf := fun f => matchingBranchGraph F (K f) (ι f) (hmono f)
    let ℬf := fun f => matchingBranchCopies (K f) (ι f) (hmono f)
    let ψ₀ := fun f => matchingBranchCopy (K f) (ι f) (hmono f) ⟨0, by omega⟩
    ∀ φ ∈ branchUnionCopies ℬf ψ₀, IsIndCopyIn (branchUnionGraph F Bf ψ₀) F φ :=
  branchUnion_isIndCopyIn (fun _ => ⟨⟨0, by omega⟩, rfl⟩)
    (fun f _ ⟨i, hi⟩ => hi ▸ (hSw f).ind_copy i)

/-- Generic color-forcing theorem for matching and crossing branch-union systems. -/
theorem matchingSystem_forcing {W Af C : Type*} [Fintype W] [LinearOrder W]
    [LinearOrder Af] {F : SimpleGraph W} {e₁ e₂ : F.edgeSet} {l : ℕ} (hl4 : 4 ≤ l)
    (ι₀ : W ↪o Af)
    (K : MatchingBranchIdx F e₁ e₂ → Fin l → Finset W)
    (ι : MatchingBranchIdx F e₁ e₂ → Fin l → (W → Af))
    (hmono : ∀ f i, ∀ a ∈ K f i, ∀ b ∈ K f i, a < b → ι f i a < ι f i b)
    (x y : MatchingBranchIdx F e₁ e₂ → Fin l → Af)
    (hxy : ∀ f j, x f j < y f j)
    (hSw : ∀ f : MatchingBranchIdx F e₁ e₂,
      let xV : Fin l → ExtVert Af (Fin l) W := fun j => extInl (x f j)
      let yV : Fin l → ExtVert Af (Fin l) W := fun j => extInl (y f j)
      have hxyV : ∀ j : Fin l, xV j ≠ yV j := fun j h => (hxy f j).ne (extInl.injective h)
      IsSCycleWith (matchingBranchGraph F (K f) (ι f) (hmono f)) F
        (skeletonOfPairs xV yV hxyV) (fun j => s(xV j, yV j))
        (matchingBranchCopy (K f) (ι f) (hmono f)))
    (hK0 : ∀ f, K f ⟨0, by omega⟩ = Finset.univ)
    (hι0 : ∀ f, ι f ⟨0, by omega⟩ = ι₀)
    (hx0 : ∀ f, x f ⟨0, by omega⟩ = ι₀ (edgeMin f.1.toEdgeSet.1))
    (hy0 : ∀ f, y f ⟨0, by omega⟩ = ι₀ (edgeMax f.1.toEdgeSet.1))
    (hx1 : ∀ f, x f ⟨1, by omega⟩ = ι₀ (edgeMin e₂.1))
    (hy1 : ∀ f, y f ⟨1, by omega⟩ = ι₀ (edgeMax e₂.1))
    (hstep_edge : ∀ f (i : Fin l), 1 ≤ i.1 →
      ∃ g₁ g₂ : F.edgeSet, ((g₁ = e₁ ∧ g₂ = e₂) ∨ (g₁ = e₂ ∧ g₂ = e₁)) ∧
        edgeMin g₁.1 ∈ K f i ∧ edgeMax g₁.1 ∈ K f i ∧
        edgeMin g₂.1 ∈ K f i ∧ edgeMax g₂.1 ∈ K f i ∧
        ι f i (edgeMin g₁.1) = x f i ∧ ι f i (edgeMax g₁.1) = y f i ∧
        ι f i (edgeMin g₂.1) = x f (cyclicSucc i) ∧ ι f i (edgeMax g₂.1) = y f (cyclicSucc i)) :
    let Bf := fun f => matchingBranchGraph F (K f) (ι f) (hmono f)
    let ℬf := fun f => matchingBranchCopies (K f) (ι f) (hmono f)
    let ψ₀ := fun f => matchingBranchCopy (K f) (ι f) (hmono f) ⟨0, by omega⟩
    let B := branchUnionGraph F Bf ψ₀
    let ℬ := branchUnionCopies ℬf ψ₀
    ∀ {ψ : B.coe.edgeSet → C},
      IsHomogeneous (copySet B F ℬ) ψ →
      (∃ f₁ ∈ copySet B F ℬ, ψ (f₁.mapEdge e₁) = ψ (f₁.mapEdge e₂)) →
      ∀ g ∈ copySet B F ℬ, IsMonochromatic F (pullbackColoring g.toGraphEmbedding ψ) := by
  intro Bf ℬf ψ₀ B ℬ ψ hhom ⟨f₁, hf₁, heq₁⟩ g hg
  have hψ₀ : ∀ f, ψ₀ f ∈ ℬf f := fun f => ⟨⟨0, by omega⟩, rfl⟩
  have hBf : ∀ f, ∀ φ ∈ ℬf f, IsIndCopyIn (Bf f) F φ :=
    fun f _ ⟨i, hi⟩ => hi ▸ (hSw f).ind_copy i
  have hB : ∀ φ ∈ ℬ, IsIndCopyIn B F φ := branchUnion_isIndCopyIn hψ₀ hBf
  have hφ₀_mem : (extInl : W ↪o ExtVert W (MatchingBranchIdx F e₁ e₂) (ExtVert Af (Fin l) W)) ∈
      ℬ := extInl_mem_branchUnionCopies ℬf ψ₀
  let f₀ := (hB extInl hφ₀_mem).toOrderedIndCopy
  have hf₀_mem : f₀ ∈ copySet B F ℬ := (hB extInl hφ₀_mem).toOrderedIndCopy_mem_copySet hφ₀_mem
  have heq₀ : ψ (f₀.mapEdge e₁) = ψ (f₀.mapEdge e₂) :=
    (hhom f₁ hf₁ f₀ hf₀_mem e₁ e₂).mp heq₁
  have hmono₀ : IsMonochromatic F (pullbackColoring f₀.toGraphEmbedding ψ) := by
    intro a b
    have hcol : ∀ e : F.edgeSet, ψ (f₀.mapEdge e₁) = ψ (f₀.mapEdge e) := by
      intro e
      by_cases he1 : e = e₁
      · subst he1; rfl
      · by_cases he2 : e = e₂
        · subst he2; exact heq₀
        · let fb : MatchingBranchIdx F e₁ e₂ :=
            ⟨OrderedEdge.ofEdgeSet e, by simp [he1], by simp [he2]⟩
          let emb := branchUnionEmb hψ₀ hBf fb
          let χ : (Bf fb).coe.edgeSet → C := pullbackColoring emb ψ
          have hhom_fb : IsHomogeneous (copySet (Bf fb) F (ℬf fb)) χ :=
            branchUnion_pullback_isHomogeneous hψ₀ hBf hhom fb
          have hmap₀ : ∀ e' : F.edgeSet,
              χ ((hBf fb (ψ₀ fb) (hψ₀ fb)).toOrderedIndCopy.mapEdge e') =
                ψ (f₀.mapEdge e') :=
            fun e' => branchUnion_pullback_mapEdge_extInl hψ₀ hBf ψ fb e'
          have hcopy0_eq : (hBf fb (ψ₀ fb) (hψ₀ fb)).toOrderedIndCopy =
              ((hSw fb).ind_copy ⟨0, by omega⟩).toOrderedIndCopy := rfl
          have hφ0_apply : ∀ w : W, ψ₀ fb w = extInl (ι₀ w) := fun w => by
            change matchingBranchCopy (K fb) (ι fb) (hmono fb) ⟨0, by omega⟩ w = extInl (ι₀ w)
            rw [matchingBranchCopy_apply,
              extCopyMap_of_mem (hmono fb ⟨0, by omega⟩) (hK0 fb ▸ Finset.mem_univ w),
              hι0 fb]
          have h0_f : Sym2.map (ψ₀ fb) fb.1.toEdgeSet.1 =
              s(extInl (x fb ⟨0, by omega⟩), extInl (y fb ⟨0, by omega⟩)) :=
            map_edge_eq_of_endpoints (ψ₀ fb) fb.1.toEdgeSet
              ((hφ0_apply _).trans (congrArg extInl (hx0 fb).symm))
              ((hφ0_apply _).trans (congrArg extInl (hy0 fb).symm))
          have h0_e₂ : Sym2.map (ψ₀ fb) e₂.1 =
              s(extInl (x fb ⟨1, by omega⟩), extInl (y fb ⟨1, by omega⟩)) :=
            map_edge_eq_of_endpoints (ψ₀ fb) e₂
              ((hφ0_apply _).trans (congrArg extInl (hx1 fb).symm))
              ((hφ0_apply _).trans (congrArg extInl (hy1 fb).symm))
          have heq_fb : χ (((hSw fb).ind_copy ⟨0, by omega⟩).toOrderedIndCopy.mapEdge e₁) =
              χ (((hSw fb).ind_copy ⟨0, by omega⟩).toOrderedIndCopy.mapEdge e₂) := by
            rw [← hcopy0_eq, hmap₀ e₁, hmap₀ e₂]; exact heq₀
          have hchain := scycle_forcing_chain (by omega) (hSw fb) hhom_fb h0_f h0_e₂
            (fun i hi1 => by
              obtain ⟨g₁, g₂, hpair, h1a, h1b, h2a, h2b, hi1a, hi1b, hi2a, hi2b⟩ :=
                hstep_edge fb i hi1
              have hcol12 :
                  χ (((hSw fb).ind_copy ⟨0, by omega⟩).toOrderedIndCopy.mapEdge g₁) =
                    χ (((hSw fb).ind_copy ⟨0, by omega⟩).toOrderedIndCopy.mapEdge g₂) := by
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact heq_fb
                · exact heq_fb.symm
              have hme : ∀ g : F.edgeSet, edgeMin g.1 ∈ K fb i → edgeMax g.1 ∈ K fb i →
                  ∀ x' y', ι fb i (edgeMin g.1) = x' → ι fb i (edgeMax g.1) = y' →
                  Sym2.map (matchingBranchCopy (K fb) (ι fb) (hmono fb) i) g.1 =
                    s(extInl x', extInl y') := fun g ha hb x' y' hx' hy' =>
                map_edge_eq_of_endpoints _ g
                  ((matchingBranchCopy_apply _ _ _ _ _).trans
                    ((extCopyMap_of_mem (hmono fb i) ha).trans (congrArg extInl hx')))
                  ((matchingBranchCopy_apply _ _ _ _ _).trans
                    ((extCopyMap_of_mem (hmono fb i) hb).trans (congrArg extInl hy')))
              exact ⟨g₁, g₂, hcol12, hme g₁ h1a h1b _ _ hi1a hi1b,
                hme g₂ h2a h2b _ _ hi2a hi2b⟩)
          have he_eq : fb.1.toEdgeSet = e := OrderedEdge.toEdgeSet_ofEdgeSet e
          rw [← hcopy0_eq, hmap₀ e₂, hmap₀ fb.1.toEdgeSet, he_eq] at hchain
          exact heq₀.trans hchain
    exact (hcol a).symm.trans (hcol b)
  exact isMonochromatic_pullback_of_isHomogeneous hhom hf₀_mem hmono₀ hg

/-- Generic `n`-conformity theorem for matching and crossing branch-union systems. -/
theorem matchingSystem_isConform {W Af : Type*} [Fintype W] [LinearOrder W]
    [Finite Af] [LinearOrder Af] {F : SimpleGraph W} {e₁ e₂ : F.edgeSet} {l : ℕ} (hl4 : 4 ≤ l)
    (K : MatchingBranchIdx F e₁ e₂ → Fin l → Finset W)
    (ι : MatchingBranchIdx F e₁ e₂ → Fin l → (W → Af))
    (hmono : ∀ f i, ∀ a ∈ K f i, ∀ b ∈ K f i, a < b → ι f i a < ι f i b)
    (x y : MatchingBranchIdx F e₁ e₂ → Fin l → Af)
    (hxy : ∀ f j, x f j < y f j)
    (hSw : ∀ f : MatchingBranchIdx F e₁ e₂,
      let xV : Fin l → ExtVert Af (Fin l) W := fun j => extInl (x f j)
      let yV : Fin l → ExtVert Af (Fin l) W := fun j => extInl (y f j)
      have hxyV : ∀ j : Fin l, xV j ≠ yV j := fun j h => (hxy f j).ne (extInl.injective h)
      IsSCycleWith (matchingBranchGraph F (K f) (ι f) (hmono f)) F
        (skeletonOfPairs xV yV hxyV) (fun j => s(xV j, yV j))
        (matchingBranchCopy (K f) (ι f) (hmono f)))
    {n : ℕ}
    (hl : max (10 : ℕ∞)
      (max (min (2 * F.eoddGirth + 2) ((4 * n + 4 : ℕ) : ℕ∞))
        ((2 * n + 6 : ℕ) : ℕ∞)) ≤ l) :
    let Bf := fun f => matchingBranchGraph F (K f) (ι f) (hmono f)
    let ℬf := fun f => matchingBranchCopies (K f) (ι f) (hmono f)
    let ψ₀ := fun f => matchingBranchCopy (K f) (ι f) (hmono f) ⟨0, by omega⟩
    IsConform F (branchUnionGraph F Bf ψ₀).coe
      (copySet (branchUnionGraph F Bf ψ₀) F (branchUnionCopies ℬf ψ₀)) n := by
  intro Bf ℬf ψ₀
  have : Fintype Af := Fintype.ofFinite Af
  refine branchUnion_isConform (fun f => ⟨⟨0, by omega⟩, rfl⟩)
    (fun f _ ⟨i, hi⟩ => hi ▸ (hSw f).ind_copy i) (fun f => ?_)
  exact isConform_of_isSCycleWith n (hSw f) hl

end SharedHelpers

/-! ### 2. `separated` Construction (`dfn:construct-matching`, `lemma:separated-edges`) -/

section Separated

/-- Base vertex linear order `W ⊕ₗ (Fin k ×ₗ Bool)` for the `separated` branch construction. -/
abbrev SeparatedBase (W : Type*) (k : ℕ) : Type _ :=
  W ⊕ₗ (Fin k ×ₗ Bool)

private def sepBase {W : Type*} {k : ℕ} (w : W) : SeparatedBase W k :=
  toLex (Sum.inl w)

private def sepPt {W : Type*} {k : ℕ} (i : Fin k) (b : Bool) : SeparatedBase W k :=
  toLex (Sum.inr (toLex (i, b)))

private def sepEmb {W : Type*} [LinearOrder W] (k : ℕ) : W ↪o SeparatedBase W k :=
  OrderEmbedding.ofStrictMono sepBase fun _ _ h => Sum.Lex.inl_lt_inl_iff.mpr h

private def sepTag {W : Type*} {k : ℕ} (z : SeparatedBase W k) : ℕ :=
  match ofLex z with
  | Sum.inl _ => 0
  | Sum.inr p => 1 + 2 * (ofLex p).1.1 + cond (ofLex p).2 1 0

private def separatedX {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂)
    (j : Fin (k + 2)) : SeparatedBase W k :=
  if hj0 : j.1 = 0 then sepBase (edgeMin f.1.toEdgeSet.1)
  else if hj1 : j.1 = 1 then sepBase (edgeMin e₂.1)
  else sepPt ⟨j.1 - 2, by omega⟩ false

private def separatedY {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂)
    (j : Fin (k + 2)) : SeparatedBase W k :=
  if hj0 : j.1 = 0 then sepBase (edgeMax f.1.toEdgeSet.1)
  else if hj1 : j.1 = 1 then sepBase (edgeMax e₂.1)
  else sepPt ⟨j.1 - 2, by omega⟩ true

private def separatedK {W : Type*} [Fintype W] [LinearOrder W] {F : SimpleGraph W}
    (e₁ e₂ : F.edgeSet) (k : ℕ) (i : Fin (k + 2)) : Finset W :=
  if i.1 = 0 then Finset.univ
  else {edgeMin e₁.1, edgeMax e₁.1, edgeMin e₂.1, edgeMax e₂.1}

private noncomputable def separatedIota {W : Type*} [LinearOrder W] (F : SimpleGraph W)
    (e₁ e₂ : F.edgeSet) {k : ℕ} (f : MatchingBranchIdx F e₁ e₂)
    (i : Fin (k + 2)) : W → SeparatedBase W k :=
  if i.1 = 0 then sepBase
  else if i.1 = k + 1 then
    mapFour (edgeMin e₁.1) (edgeMax e₁.1) (edgeMin e₂.1) (edgeMax e₂.1)
      (separatedX k f ⟨0, by omega⟩) (separatedY k f ⟨0, by omega⟩)
      (separatedX k f ⟨k + 1, by omega⟩) (separatedY k f ⟨k + 1, by omega⟩)
  else
    mapFour (edgeMin e₁.1) (edgeMax e₁.1) (edgeMin e₂.1) (edgeMax e₂.1)
      (separatedX k f i) (separatedY k f i)
      (separatedX k f (cyclicSucc i)) (separatedY k f (cyclicSucc i))

private lemma separatedX_zero {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂) :
    separatedX k f ⟨0, by omega⟩ = sepBase (edgeMin f.1.toEdgeSet.1) := by simp [separatedX]

private lemma separatedX_one {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂) :
    separatedX k f ⟨1, by omega⟩ = sepBase (edgeMin e₂.1) := by simp [separatedX]

private lemma separatedX_ge {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂)
    {j : Fin (k + 2)} (hj : 2 ≤ j.1) :
    separatedX k f j = sepPt ⟨j.1 - 2, by omega⟩ false := by
  dsimp only [separatedX]; split_ifs <;> first | rfl | omega

private lemma separatedY_zero {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂) :
    separatedY k f ⟨0, by omega⟩ = sepBase (edgeMax f.1.toEdgeSet.1) := by simp [separatedY]

private lemma separatedY_one {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂) :
    separatedY k f ⟨1, by omega⟩ = sepBase (edgeMax e₂.1) := by simp [separatedY]

private lemma separatedY_ge {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂)
    {j : Fin (k + 2)} (hj : 2 ≤ j.1) :
    separatedY k f j = sepPt ⟨j.1 - 2, by omega⟩ true := by
  dsimp only [separatedY]; split_ifs <;> first | rfl | omega

private lemma separatedIota_last {W : Type*} [LinearOrder W] (F : SimpleGraph W)
    (e₁ e₂ : F.edgeSet) {k : ℕ} (f : MatchingBranchIdx F e₁ e₂)
    {i : Fin (k + 2)} (hil : i.1 = k + 1) :
    separatedIota F e₁ e₂ f i =
      mapFour (edgeMin e₁.1) (edgeMax e₁.1) (edgeMin e₂.1) (edgeMax e₂.1)
        (separatedX k f ⟨0, by omega⟩) (separatedY k f ⟨0, by omega⟩)
        (separatedX k f ⟨k + 1, by omega⟩) (separatedY k f ⟨k + 1, by omega⟩) := by
  dsimp only [separatedIota]; split_ifs <;> first | rfl | omega

private lemma separatedIota_mid {W : Type*} [LinearOrder W] (F : SimpleGraph W)
    (e₁ e₂ : F.edgeSet) {k : ℕ} (f : MatchingBranchIdx F e₁ e₂)
    {i : Fin (k + 2)} (hi0 : i.1 ≠ 0) (hil : i.1 ≠ k + 1) :
    separatedIota F e₁ e₂ f i =
      mapFour (edgeMin e₁.1) (edgeMax e₁.1) (edgeMin e₂.1) (edgeMax e₂.1)
        (separatedX k f i) (separatedY k f i)
        (separatedX k f (cyclicSucc i)) (separatedY k f (cyclicSucc i)) := by
  dsimp only [separatedIota]; split_ifs <;> first | rfl | omega

private lemma separatedX_lt_separatedY {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂) (j : Fin (k + 2)) :
    separatedX k f j < separatedY k f j := by
  dsimp only [separatedX, separatedY]
  split_ifs
  · exact (sepEmb k).strictMono (edgeMin_lt_edgeMax f.1.toEdgeSet)
  · exact (sepEmb k).strictMono (edgeMin_lt_edgeMax e₂)
  · exact Sum.Lex.inr_lt_inr_iff.mpr
      (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, Bool.false_lt_true⟩))

private lemma separatedMono {W : Type*} [Fintype W] [LinearOrder W] (F : SimpleGraph W)
    (e₁ e₂ : F.edgeSet) (hsep : IsSeparatedEdges e₁ e₂) (k : ℕ) (hk : 2 ≤ k)
    (f : MatchingBranchIdx F e₁ e₂) (i : Fin (k + 2))
    (a : W) (ha : a ∈ separatedK e₁ e₂ k i)
    (b : W) (hb : b ∈ separatedK e₁ e₂ k i) (hab : a < b) :
    separatedIota F e₁ e₂ f i a < separatedIota F e₁ e₂ f i b := by
  have hsep' := isSeparatedEdges_iff.mp hsep
  have ha1b1 := edgeMin_lt_edgeMax e₁
  have ha2b2 := edgeMin_lt_edgeMax e₂
  have hy_lt_x : ∀ j : Fin (k + 2), 1 ≤ j.1 → j.1 + 1 < k + 2 →
      separatedY k f j < separatedX k f (cyclicSucc j) := by
    intro j hj1 hj_lt
    rw [cyclicSucc_succ_eq hj_lt]
    by_cases hj_one : j.1 = 1
    · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj_one
      have hyj : separatedY k f j = sepBase (edgeMax e₂.1) := by rw [hj_eq, separatedY_one]
      rw [hyj, separatedX_ge k f (by dsimp; omega)]
      exact Sum.Lex.inl_lt_inr _ _
    · rw [separatedY_ge k f (by omega), separatedX_ge k f (by dsimp; omega)]
      exact Sum.Lex.inr_lt_inr_iff.mpr
        (Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Fin.mk_lt_mk.mpr (by dsimp; omega))))
  have hy0_lt_xl : separatedY k f ⟨0, by omega⟩ < separatedX k f ⟨k + 1, by omega⟩ := by
    rw [separatedY_zero, separatedX_ge k f (by dsimp; omega)]
    exact Sum.Lex.inl_lt_inr _ _
  dsimp only [separatedK, separatedIota] at ha hb ⊢
  split_ifs at ha hb ⊢ with hi0 hil
  · exact (sepEmb k).strictMono hab
  · exact mapFour_strictMono ha1b1 hsep' ha2b2
      (separatedX_lt_separatedY k f ⟨0, by omega⟩) hy0_lt_xl
      (separatedX_lt_separatedY k f ⟨k + 1, by omega⟩) a ha b hb hab
  · exact mapFour_strictMono ha1b1 hsep' ha2b2
      (separatedX_lt_separatedY k f i) (hy_lt_x i (by omega) (by omega))
      (separatedX_lt_separatedY k f (cyclicSucc i)) a ha b hb hab

private lemma separated_hedge_spec {W : Type*} [Fintype W] [LinearOrder W] (F : SimpleGraph W)
    (e₁ e₂ : F.edgeSet) (hsep : IsSeparatedEdges e₁ e₂) (k : ℕ) (hk : 2 ≤ k)
    (f : MatchingBranchIdx F e₁ e₂) (i : Fin (k + 2)) :
    ∃ g₁ g₂ : F.edgeSet,
      (i.1 = 0 ∨ (g₁ = e₁ ∧ g₂ = e₂) ∨ (g₁ = e₂ ∧ g₂ = e₁)) ∧
      edgeMin g₁.1 ∈ separatedK e₁ e₂ k i ∧ edgeMax g₁.1 ∈ separatedK e₁ e₂ k i ∧
      edgeMin g₂.1 ∈ separatedK e₁ e₂ k i ∧ edgeMax g₂.1 ∈ separatedK e₁ e₂ k i ∧
      separatedIota F e₁ e₂ f i (edgeMin g₁.1) = separatedX k f i ∧
      separatedIota F e₁ e₂ f i (edgeMax g₁.1) = separatedY k f i ∧
      separatedIota F e₁ e₂ f i (edgeMin g₂.1) = separatedX k f (cyclicSucc i) ∧
      separatedIota F e₁ e₂ f i (edgeMax g₂.1) = separatedY k f (cyclicSucc i) := by
  have hsep' := isSeparatedEdges_iff.mp hsep
  have ha1b1 := edgeMin_lt_edgeMax e₁
  have ha2b2 := edgeMin_lt_edgeMax e₂
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = ⟨0, Nat.zero_lt_succ (k + 1)⟩ := Fin.ext hi0
    rw [hi_eq]
    refine ⟨f.1.toEdgeSet, e₂, Or.inl rfl, by simp [separatedK], by simp [separatedK],
      by simp [separatedK], by simp [separatedK],
      by simp [separatedIota, separatedX], by simp [separatedIota, separatedY],
      ?_, ?_⟩
    · rw [cyclicSucc_zero_eq_one (by omega), separatedX_one]; simp [separatedIota]
    · rw [cyclicSucc_zero_eq_one (by omega), separatedY_one]; simp [separatedIota]
  · have hmem : edgeMin e₁.1 ∈ separatedK e₁ e₂ k i ∧ edgeMax e₁.1 ∈ separatedK e₁ e₂ k i ∧
        edgeMin e₂.1 ∈ separatedK e₁ e₂ k i ∧ edgeMax e₂.1 ∈ separatedK e₁ e₂ k i := by
      simp [separatedK, hi0]
    by_cases hil : i.1 = k + 1
    · have hi_eq : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext hil
      have hsc : cyclicSucc i = ⟨0, Nat.zero_lt_succ (k + 1)⟩ := by
        rw [hi_eq]; exact cyclicSucc_add_one_last
      obtain ⟨ev1, ev2, ev3, ev4⟩ := mapFour_eval ha1b1 hsep' ha2b2
        (separatedX k f ⟨0, by omega⟩) (separatedY k f ⟨0, by omega⟩)
        (separatedX k f ⟨k + 1, by omega⟩) (separatedY k f ⟨k + 1, by omega⟩)
      refine ⟨e₂, e₁, Or.inr (Or.inr ⟨rfl, rfl⟩), hmem.2.2.1, hmem.2.2.2, hmem.1, hmem.2.1, ?_⟩
      rw [separatedIota_last F e₁ e₂ f hil, hsc, hi_eq]
      exact ⟨ev3, ev4, ev1, ev2⟩
    · obtain ⟨ev1, ev2, ev3, ev4⟩ := mapFour_eval ha1b1 hsep' ha2b2
        (separatedX k f i) (separatedY k f i)
        (separatedX k f (cyclicSucc i)) (separatedY k f (cyclicSucc i))
      refine ⟨e₁, e₂, Or.inr (Or.inl ⟨rfl, rfl⟩), hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, ?_⟩
      rw [separatedIota_mid F e₁ e₂ f hi0 hil]
      exact ⟨ev1, ev2, ev3, ev4⟩

private theorem separatedBranch_isSCycleWith {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hsep : IsSeparatedEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) (f : MatchingBranchIdx F e₁ e₂) :
    let xV : Fin (k + 2) → ExtVert (SeparatedBase W k) (Fin (k + 2)) W :=
      fun j => extInl (separatedX k f j)
    let yV : Fin (k + 2) → ExtVert (SeparatedBase W k) (Fin (k + 2)) W :=
      fun j => extInl (separatedY k f j)
    have hxyV : ∀ j : Fin (k + 2), xV j ≠ yV j :=
      fun j h => (separatedX_lt_separatedY k f j).ne (extInl.injective h)
    IsSCycleWith
      (matchingBranchGraph F (separatedK e₁ e₂ k) (separatedIota F e₁ e₂ f)
        (separatedMono F e₁ e₂ hsep k hk f))
      F (skeletonOfPairs xV yV hxyV) (fun j => s(xV j, yV j))
      (matchingBranchCopy (separatedK e₁ e₂ k) (separatedIota F e₁ e₂ f)
        (separatedMono F e₁ e₂ hsep k hk f)) := by
  have hsep' := isSeparatedEdges_iff.mp hsep
  have ha1b1 := edgeMin_lt_edgeMax e₁
  have ha2b2 := edgeMin_lt_edgeMax e₂
  let tx : Fin (k + 2) → ℕ := fun j => if j.1 ≤ 1 then 0 else 2 * j.1 - 3
  let ty : Fin (k + 2) → ℕ := fun j => if j.1 ≤ 1 then 0 else 2 * j.1 - 2
  obtain ⟨htxz, htyz, htxi, htyi, htxy⟩ := stdTag_valid (l := k + 2)
  have htx : ∀ j : Fin (k + 2), sepTag (separatedX k f j) = tx j := by
    intro j; dsimp only [separatedX, tx]; split_ifs <;> simp [sepTag, sepBase, sepPt] <;> omega
  have hty : ∀ j : Fin (k + 2), sepTag (separatedY k f j) = ty j := by
    intro j; dsimp only [separatedY, ty]; split_ifs <;> simp [sepTag, sepBase, sepPt] <;> omega
  obtain ⟨hinj, hconsec, hrange⟩ := matchingEndpoints_valid (by omega) f (sepEmb k)
    (separatedX k f) (separatedY k f) sepTag tx ty
    (fun _ => rfl) htx hty htxz htyz htxi htyi htxy
    (separatedX_zero k f) (separatedY_zero k f) (separatedX_one k f) (separatedY_one k f)
  have hdisj := stdTag_disjoint_two hk (separatedX k f) (separatedY k f) sepTag htx hty
  refine matchingBranch_isSCycleWith F (by omega) (sepEmb k)
    (separatedX k f) (separatedY k f) (separatedX_lt_separatedY k f) hinj hconsec hdisj
    hrange (separatedK e₁ e₂ k) (separatedIota F e₁ e₂ f) (separatedMono F e₁ e₂ hsep k hk f)
    (by simp [separatedIota]; rfl) ?_ ?_
  · intro i hi0
    have hi0' : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
    have hK_eq : separatedK e₁ e₂ k i =
        {edgeMin e₁.1, edgeMax e₁.1, edgeMin e₂.1, edgeMax e₂.1} := by
      dsimp only [separatedK]; split_ifs <;> first | rfl | omega
    by_cases hil : i.1 = k + 1
    · have hi_eq : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext hil
      have hsc : cyclicSucc i = ⟨0, Nat.zero_lt_succ (k + 1)⟩ := by
        rw [hi_eq]; exact cyclicSucc_add_one_last
      rw [hK_eq, separatedIota_last F e₁ e₂ f hil, mapFour_image ha1b1 hsep' ha2b2, hsc, hi_eq]
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · rw [hK_eq, separatedIota_mid F e₁ e₂ f hi0' hil, mapFour_image ha1b1 hsep' ha2b2]
  · intro i
    obtain ⟨g₁, g₂, _, h1a, h1b, h2a, h2b, hi1a, hi1b, hi2a, hi2b⟩ :=
      separated_hedge_spec F e₁ e₂ hsep k hk f i
    exact ⟨⟨g₁, h1a, h1b, hi1a, hi1b⟩, ⟨g₂, h2a, h2b, hi2a, hi2b⟩⟩

/-- Branch `S`-cycle subgraph for a `separated` pair of edges (`dfn:construct-matching`). -/
noncomputable def separatedBranchGraph {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hsep : IsSeparatedEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) (f : MatchingBranchIdx F e₁ e₂) :
    Subgraph (⊤ : SimpleGraph (ExtVert (SeparatedBase W k) (Fin (k + 2)) W)) :=
  matchingBranchGraph F (separatedK e₁ e₂ k) (separatedIota F e₁ e₂ f)
    (separatedMono F e₁ e₂ hsep k hk f)

/-- Branch `S`-cycle copy family for a `separated` pair of edges (`dfn:construct-matching`). -/
noncomputable def separatedBranchCopies {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hsep : IsSeparatedEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) (f : MatchingBranchIdx F e₁ e₂) :
    Set (W ↪o ExtVert (SeparatedBase W k) (Fin (k + 2)) W) :=
  matchingBranchCopies (separatedK e₁ e₂ k) (separatedIota F e₁ e₂ f)
    (separatedMono F e₁ e₂ hsep k hk f)

/-- Free-amalgamation `F`-system subgraph for a `separated` pair of edges
(`dfn:construct-matching`). -/
noncomputable def separatedSystemGraph {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hsep : IsSeparatedEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) :
    Subgraph (⊤ : SimpleGraph (ExtVert W (MatchingBranchIdx F e₁ e₂)
      (ExtVert (SeparatedBase W k) (Fin (k + 2)) W))) :=
  branchUnionGraph F (separatedBranchGraph F e₁ e₂ hsep k hk)
    (fun f => matchingBranchCopy (separatedK e₁ e₂ k) (separatedIota F e₁ e₂ f)
      (separatedMono F e₁ e₂ hsep k hk f) ⟨0, by omega⟩)

/-- Free-amalgamation copy family for a `separated` pair of edges
(`dfn:construct-matching`). -/
noncomputable def separatedSystemCopies {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hsep : IsSeparatedEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) :
    Set (W ↪o ExtVert W (MatchingBranchIdx F e₁ e₂)
      (ExtVert (SeparatedBase W k) (Fin (k + 2)) W)) :=
  branchUnionCopies (separatedBranchCopies F e₁ e₂ hsep k hk)
    (fun f => matchingBranchCopy (separatedK e₁ e₂ k) (separatedIota F e₁ e₂ f)
      (separatedMono F e₁ e₂ hsep k hk f) ⟨0, by omega⟩)

/-- Each `separated` branch forms an `S`-cycle of length `k + 2`. -/
theorem separatedBranch_isSCycle {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hsep : IsSeparatedEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) (f : MatchingBranchIdx F e₁ e₂) :
    ∃ S, IsSCycle (separatedBranchGraph F e₁ e₂ hsep k hk f) F
      (separatedBranchCopies F e₁ e₂ hsep k hk f) S (k + 2) :=
  ⟨_, _, _, matchingBranchCopies_def _ _ _, separatedBranch_isSCycleWith F e₁ e₂ hsep k hk f⟩

/-- The distinguished base copy `extInl` belongs to `separatedSystemCopies`. -/
theorem extInl_mem_separatedSystemCopies {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hsep : IsSeparatedEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) :
    (extInl : W ↪o ExtVert W (MatchingBranchIdx F e₁ e₂)
      (ExtVert (SeparatedBase W k) (Fin (k + 2)) W)) ∈
      separatedSystemCopies F e₁ e₂ hsep k hk :=
  extInl_mem_branchUnionCopies _ _

/-- Every copy in `separatedSystemCopies` is an ordered induced copy of `F` in
`separatedSystemGraph`. -/
theorem separatedSystem_isIndCopyIn {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hsep : IsSeparatedEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) :
    ∀ φ ∈ separatedSystemCopies F e₁ e₂ hsep k hk,
      IsIndCopyIn (separatedSystemGraph F e₁ e₂ hsep k hk) F φ :=
  matchingSystem_isIndCopyIn (by omega)
    (fun _ => separatedK e₁ e₂ k) (fun f => separatedIota F e₁ e₂ f)
    (separatedMono F e₁ e₂ hsep k hk) (separatedX k) (separatedY k)
    (separatedX_lt_separatedY k) (separatedBranch_isSCycleWith F e₁ e₂ hsep k hk)

/-- Color-forcing lemma for a `separated` pair of edges (`lemma:separated-edges`). -/
theorem separatedSystem_forcing {W C : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hsep : IsSeparatedEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k)
    {ψ : (separatedSystemGraph F e₁ e₂ hsep k hk).coe.edgeSet → C}
    (hhom : IsHomogeneous
      (copySet (separatedSystemGraph F e₁ e₂ hsep k hk) F
        (separatedSystemCopies F e₁ e₂ hsep k hk)) ψ)
    (hf₁ : ∃ f₁ ∈ copySet (separatedSystemGraph F e₁ e₂ hsep k hk) F
        (separatedSystemCopies F e₁ e₂ hsep k hk),
      ψ (f₁.mapEdge e₁) = ψ (f₁.mapEdge e₂)) :
    ∀ g ∈ copySet (separatedSystemGraph F e₁ e₂ hsep k hk) F
        (separatedSystemCopies F e₁ e₂ hsep k hk),
      IsMonochromatic F (pullbackColoring g.toGraphEmbedding ψ) :=
  matchingSystem_forcing (by omega) (sepEmb k)
    (fun _ => separatedK e₁ e₂ k) (fun f => separatedIota F e₁ e₂ f)
    (separatedMono F e₁ e₂ hsep k hk) (separatedX k) (separatedY k)
    (separatedX_lt_separatedY k) (separatedBranch_isSCycleWith F e₁ e₂ hsep k hk)
    (fun _ => rfl) (fun _ => rfl)
    (fun f => separatedX_zero k f) (fun f => separatedY_zero k f)
    (fun f => separatedX_one k f) (fun f => separatedY_one k f)
    (fun f i hi1 =>
      let ⟨g₁, g₂, hpair, h1a, h1b, h2a, h2b, hi1a, hi1b, hi2a, hi2b⟩ :=
        separated_hedge_spec F e₁ e₂ hsep k hk f i
      ⟨g₁, g₂, hpair.resolve_left (by omega), h1a, h1b, h2a, h2b, hi1a, hi1b, hi2a, hi2b⟩)
    hhom hf₁

/-- `n`-conformity of the `separated` system (`lemma:separated-edges`). -/
theorem separatedSystem_isConform {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hsep : IsSeparatedEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) (n : ℕ)
    (hbound : max (8 : ℕ∞)
      (max (min (2 * F.eoddGirth) ((4 * n + 2 : ℕ) : ℕ∞))
        ((2 * n + 4 : ℕ) : ℕ∞)) ≤ k) :
    IsConform F (separatedSystemGraph F e₁ e₂ hsep k hk).coe
      (copySet (separatedSystemGraph F e₁ e₂ hsep k hk) F
        (separatedSystemCopies F e₁ e₂ hsep k hk)) n :=
  matchingSystem_isConform (by omega)
    (fun _ => separatedK e₁ e₂ k) (fun f => separatedIota F e₁ e₂ f)
    (separatedMono F e₁ e₂ hsep k hk) (separatedX k) (separatedY k)
    (separatedX_lt_separatedY k) (separatedBranch_isSCycleWith F e₁ e₂ hsep k hk)
    (scycle_l_bound_of_k_bound F hbound)

end Separated

/-! ### 3. `overtop` Construction (`dfn:construct-matching`, `lemma:overtop-edges`) -/

section Overtop

/-- Base vertex linear order `(Fin k)ᵒᵈ ⊕ₗ (W ⊕ₗ Fin k)` for the `overtop` branch construction. -/
abbrev OvertopBase (W : Type*) (k : ℕ) : Type _ :=
  (Fin k)ᵒᵈ ⊕ₗ (W ⊕ₗ Fin k)

private def overL {W : Type*} {k : ℕ} (i : Fin k) : OvertopBase W k :=
  toLex (Sum.inl (OrderDual.toDual i))

private def overM {W : Type*} {k : ℕ} (w : W) : OvertopBase W k :=
  toLex (Sum.inr (toLex (Sum.inl w)))

private def overR {W : Type*} {k : ℕ} (i : Fin k) : OvertopBase W k :=
  toLex (Sum.inr (toLex (Sum.inr i)))

private def overEmb {W : Type*} [LinearOrder W] (k : ℕ) : W ↪o OvertopBase W k :=
  OrderEmbedding.ofStrictMono overM fun _ _ h =>
    Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inl_iff.mpr h)

private def overTag {W : Type*} {k : ℕ} (z : OvertopBase W k) : ℕ :=
  match ofLex z with
  | Sum.inl i => 1 + 2 * (OrderDual.ofDual i).1
  | Sum.inr p =>
    match ofLex p with
    | Sum.inl _ => 0
    | Sum.inr j => 2 + 2 * j.1

private def overtopX {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂)
    (j : Fin (k + 2)) : OvertopBase W k :=
  if hj0 : j.1 = 0 then overM (edgeMin f.1.toEdgeSet.1)
  else if hj1 : j.1 = 1 then overM (edgeMin e₂.1)
  else overL ⟨j.1 - 2, by omega⟩

private def overtopY {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂)
    (j : Fin (k + 2)) : OvertopBase W k :=
  if hj0 : j.1 = 0 then overM (edgeMax f.1.toEdgeSet.1)
  else if hj1 : j.1 = 1 then overM (edgeMax e₂.1)
  else overR ⟨j.1 - 2, by omega⟩

private def overtopK {W : Type*} [Fintype W] [LinearOrder W] {F : SimpleGraph W}
    (e₁ e₂ : F.edgeSet) (k : ℕ) (i : Fin (k + 2)) : Finset W :=
  if i.1 = 0 then Finset.univ
  else {edgeMin e₂.1, edgeMin e₁.1, edgeMax e₁.1, edgeMax e₂.1}

private noncomputable def overtopIota {W : Type*} [LinearOrder W] (F : SimpleGraph W)
    (e₁ e₂ : F.edgeSet) {k : ℕ} (f : MatchingBranchIdx F e₁ e₂)
    (i : Fin (k + 2)) : W → OvertopBase W k :=
  if i.1 = 0 then overM
  else if i.1 = k + 1 then
    mapFour (edgeMin e₂.1) (edgeMin e₁.1) (edgeMax e₁.1) (edgeMax e₂.1)
      (overtopX k f ⟨k + 1, by omega⟩) (overtopX k f ⟨0, by omega⟩)
      (overtopY k f ⟨0, by omega⟩) (overtopY k f ⟨k + 1, by omega⟩)
  else
    mapFour (edgeMin e₂.1) (edgeMin e₁.1) (edgeMax e₁.1) (edgeMax e₂.1)
      (overtopX k f (cyclicSucc i)) (overtopX k f i)
      (overtopY k f i) (overtopY k f (cyclicSucc i))

private lemma overtopX_zero {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂) :
    overtopX k f ⟨0, by omega⟩ = overM (edgeMin f.1.toEdgeSet.1) := by simp [overtopX]

private lemma overtopX_one {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂) :
    overtopX k f ⟨1, by omega⟩ = overM (edgeMin e₂.1) := by simp [overtopX]

private lemma overtopX_ge {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂)
    {j : Fin (k + 2)} (hj : 2 ≤ j.1) :
    overtopX k f j = overL ⟨j.1 - 2, by omega⟩ := by
  dsimp only [overtopX]; split_ifs <;> first | rfl | omega

private lemma overtopY_zero {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂) :
    overtopY k f ⟨0, by omega⟩ = overM (edgeMax f.1.toEdgeSet.1) := by simp [overtopY]

private lemma overtopY_one {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂) :
    overtopY k f ⟨1, by omega⟩ = overM (edgeMax e₂.1) := by simp [overtopY]

private lemma overtopY_ge {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂)
    {j : Fin (k + 2)} (hj : 2 ≤ j.1) :
    overtopY k f j = overR ⟨j.1 - 2, by omega⟩ := by
  dsimp only [overtopY]; split_ifs <;> first | rfl | omega

private lemma overtopIota_last {W : Type*} [LinearOrder W] (F : SimpleGraph W)
    (e₁ e₂ : F.edgeSet) {k : ℕ} (f : MatchingBranchIdx F e₁ e₂)
    {i : Fin (k + 2)} (hil : i.1 = k + 1) :
    overtopIota F e₁ e₂ f i =
      mapFour (edgeMin e₂.1) (edgeMin e₁.1) (edgeMax e₁.1) (edgeMax e₂.1)
        (overtopX k f ⟨k + 1, by omega⟩) (overtopX k f ⟨0, by omega⟩)
        (overtopY k f ⟨0, by omega⟩) (overtopY k f ⟨k + 1, by omega⟩) := by
  dsimp only [overtopIota]; split_ifs <;> first | rfl | omega

private lemma overtopIota_mid {W : Type*} [LinearOrder W] (F : SimpleGraph W)
    (e₁ e₂ : F.edgeSet) {k : ℕ} (f : MatchingBranchIdx F e₁ e₂)
    {i : Fin (k + 2)} (hi0 : i.1 ≠ 0) (hil : i.1 ≠ k + 1) :
    overtopIota F e₁ e₂ f i =
      mapFour (edgeMin e₂.1) (edgeMin e₁.1) (edgeMax e₁.1) (edgeMax e₂.1)
        (overtopX k f (cyclicSucc i)) (overtopX k f i)
        (overtopY k f i) (overtopY k f (cyclicSucc i)) := by
  dsimp only [overtopIota]; split_ifs <;> first | rfl | omega

private lemma overtopX_lt_overtopY {W : Type*} [LinearOrder W] {F : SimpleGraph W}
    {e₁ e₂ : F.edgeSet} (k : ℕ) (f : MatchingBranchIdx F e₁ e₂) (j : Fin (k + 2)) :
    overtopX k f j < overtopY k f j := by
  dsimp only [overtopX, overtopY]
  split_ifs
  · exact (overEmb k).strictMono (edgeMin_lt_edgeMax f.1.toEdgeSet)
  · exact (overEmb k).strictMono (edgeMin_lt_edgeMax e₂)
  · exact (Sum.Lex.inl_lt_inr _ _ : overL _ < overM (edgeMin e₂.1)).trans
      (Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inr _ _))

private lemma overtopMono {W : Type*} [Fintype W] [LinearOrder W] (F : SimpleGraph W)
    (e₁ e₂ : F.edgeSet) (hov : IsOvertopEdges e₁ e₂) (k : ℕ) (hk : 2 ≤ k)
    (f : MatchingBranchIdx F e₁ e₂) (i : Fin (k + 2))
    (a : W) (ha : a ∈ overtopK e₁ e₂ k i)
    (b : W) (hb : b ∈ overtopK e₁ e₂ k i) (hab : a < b) :
    overtopIota F e₁ e₂ f i a < overtopIota F e₁ e₂ f i b := by
  have hov1 := (isOvertopEdges_iff.mp hov).1
  have hov2 := (isOvertopEdges_iff.mp hov).2
  have ha1b1 := edgeMin_lt_edgeMax e₁
  have hx_lt_step : ∀ j : Fin (k + 2), 1 ≤ j.1 → j.1 + 1 < k + 2 →
      overtopX k f (cyclicSucc j) < overtopX k f j ∧
      overtopY k f j < overtopY k f (cyclicSucc j) := by
    intro j hj1 hj_lt
    rw [cyclicSucc_succ_eq hj_lt]
    by_cases hj_one : j.1 = 1
    · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj_one
      have hxj : overtopX k f j = overM (edgeMin e₂.1) := by rw [hj_eq, overtopX_one]
      have hyj : overtopY k f j = overM (edgeMax e₂.1) := by rw [hj_eq, overtopY_one]
      rw [hxj, hyj, overtopX_ge k f (by dsimp; omega), overtopY_ge k f (by dsimp; omega)]
      exact ⟨Sum.Lex.inl_lt_inr _ _, Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inr _ _)⟩
    · rw [overtopX_ge k f (by dsimp; omega), overtopX_ge k f (by omega),
        overtopY_ge k f (by omega), overtopY_ge k f (by dsimp; omega)]
      exact ⟨Sum.Lex.inl_lt_inl_iff.mpr
          (OrderDual.toDual_lt_toDual.mpr (Fin.mk_lt_mk.mpr (by dsimp; omega))),
        Sum.Lex.inr_lt_inr_iff.mpr
          (Sum.Lex.inr_lt_inr_iff.mpr (Fin.mk_lt_mk.mpr (by dsimp; omega)))⟩
  have hlast_bounds : overtopX k f ⟨k + 1, by omega⟩ < overtopX k f ⟨0, by omega⟩ ∧
      overtopY k f ⟨0, by omega⟩ < overtopY k f ⟨k + 1, by omega⟩ := by
    rw [overtopX_zero, overtopY_zero,
      overtopX_ge k f (by dsimp; omega), overtopY_ge k f (by dsimp; omega)]
    exact ⟨Sum.Lex.inl_lt_inr _ _, Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inr _ _)⟩
  dsimp only [overtopK, overtopIota] at ha hb ⊢
  split_ifs at ha hb ⊢ with hi0 hil
  · exact (overEmb k).strictMono hab
  · exact mapFour_strictMono hov1 ha1b1 hov2
      hlast_bounds.1 (overtopX_lt_overtopY k f ⟨0, by omega⟩) hlast_bounds.2 a ha b hb hab
  · have hs := hx_lt_step i (by omega) (by omega)
    exact mapFour_strictMono hov1 ha1b1 hov2
      hs.1 (overtopX_lt_overtopY k f i) hs.2 a ha b hb hab

private lemma overtop_hedge_spec {W : Type*} [Fintype W] [LinearOrder W] (F : SimpleGraph W)
    (e₁ e₂ : F.edgeSet) (hov : IsOvertopEdges e₁ e₂) (k : ℕ) (hk : 2 ≤ k)
    (f : MatchingBranchIdx F e₁ e₂) (i : Fin (k + 2)) :
    ∃ g₁ g₂ : F.edgeSet,
      (i.1 = 0 ∨ (g₁ = e₁ ∧ g₂ = e₂) ∨ (g₁ = e₂ ∧ g₂ = e₁)) ∧
      edgeMin g₁.1 ∈ overtopK e₁ e₂ k i ∧ edgeMax g₁.1 ∈ overtopK e₁ e₂ k i ∧
      edgeMin g₂.1 ∈ overtopK e₁ e₂ k i ∧ edgeMax g₂.1 ∈ overtopK e₁ e₂ k i ∧
      overtopIota F e₁ e₂ f i (edgeMin g₁.1) = overtopX k f i ∧
      overtopIota F e₁ e₂ f i (edgeMax g₁.1) = overtopY k f i ∧
      overtopIota F e₁ e₂ f i (edgeMin g₂.1) = overtopX k f (cyclicSucc i) ∧
      overtopIota F e₁ e₂ f i (edgeMax g₂.1) = overtopY k f (cyclicSucc i) := by
  have hov1 := (isOvertopEdges_iff.mp hov).1
  have hov2 := (isOvertopEdges_iff.mp hov).2
  have ha1b1 := edgeMin_lt_edgeMax e₁
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = ⟨0, Nat.zero_lt_succ (k + 1)⟩ := Fin.ext hi0
    rw [hi_eq]
    refine ⟨f.1.toEdgeSet, e₂, Or.inl rfl, by simp [overtopK], by simp [overtopK],
      by simp [overtopK], by simp [overtopK],
      by simp [overtopIota, overtopX], by simp [overtopIota, overtopY],
      ?_, ?_⟩
    · rw [cyclicSucc_zero_eq_one (by omega), overtopX_one]; simp [overtopIota]
    · rw [cyclicSucc_zero_eq_one (by omega), overtopY_one]; simp [overtopIota]
  · have hmem : edgeMin e₁.1 ∈ overtopK e₁ e₂ k i ∧ edgeMax e₁.1 ∈ overtopK e₁ e₂ k i ∧
        edgeMin e₂.1 ∈ overtopK e₁ e₂ k i ∧ edgeMax e₂.1 ∈ overtopK e₁ e₂ k i := by
      simp [overtopK, hi0]
    by_cases hil : i.1 = k + 1
    · have hi_eq : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext hil
      have hsc : cyclicSucc i = ⟨0, Nat.zero_lt_succ (k + 1)⟩ := by
        rw [hi_eq]; exact cyclicSucc_add_one_last
      obtain ⟨ev1, ev2, ev3, ev4⟩ := mapFour_eval hov1 ha1b1 hov2
        (overtopX k f ⟨k + 1, by omega⟩) (overtopX k f ⟨0, by omega⟩)
        (overtopY k f ⟨0, by omega⟩) (overtopY k f ⟨k + 1, by omega⟩)
      refine ⟨e₂, e₁, Or.inr (Or.inr ⟨rfl, rfl⟩), hmem.2.2.1, hmem.2.2.2, hmem.1, hmem.2.1, ?_⟩
      rw [overtopIota_last F e₁ e₂ f hil, hsc, hi_eq]
      exact ⟨ev1, ev4, ev2, ev3⟩
    · obtain ⟨ev1, ev2, ev3, ev4⟩ := mapFour_eval hov1 ha1b1 hov2
        (overtopX k f (cyclicSucc i)) (overtopX k f i)
        (overtopY k f i) (overtopY k f (cyclicSucc i))
      refine ⟨e₁, e₂, Or.inr (Or.inl ⟨rfl, rfl⟩), hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, ?_⟩
      rw [overtopIota_mid F e₁ e₂ f hi0 hil]
      exact ⟨ev2, ev3, ev1, ev4⟩

private theorem overtopBranch_isSCycleWith {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hov : IsOvertopEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) (f : MatchingBranchIdx F e₁ e₂) :
    let xV : Fin (k + 2) → ExtVert (OvertopBase W k) (Fin (k + 2)) W :=
      fun j => extInl (overtopX k f j)
    let yV : Fin (k + 2) → ExtVert (OvertopBase W k) (Fin (k + 2)) W :=
      fun j => extInl (overtopY k f j)
    have hxyV : ∀ j : Fin (k + 2), xV j ≠ yV j :=
      fun j h => (overtopX_lt_overtopY k f j).ne (extInl.injective h)
    IsSCycleWith
      (matchingBranchGraph F (overtopK e₁ e₂ k) (overtopIota F e₁ e₂ f)
        (overtopMono F e₁ e₂ hov k hk f))
      F (skeletonOfPairs xV yV hxyV) (fun j => s(xV j, yV j))
      (matchingBranchCopy (overtopK e₁ e₂ k) (overtopIota F e₁ e₂ f)
        (overtopMono F e₁ e₂ hov k hk f)) := by
  have hov1 := (isOvertopEdges_iff.mp hov).1
  have hov2 := (isOvertopEdges_iff.mp hov).2
  have ha1b1 := edgeMin_lt_edgeMax e₁
  let tx : Fin (k + 2) → ℕ := fun j => if j.1 ≤ 1 then 0 else 2 * j.1 - 3
  let ty : Fin (k + 2) → ℕ := fun j => if j.1 ≤ 1 then 0 else 2 * j.1 - 2
  obtain ⟨htxz, htyz, htxi, htyi, htxy⟩ := stdTag_valid (l := k + 2)
  have htx : ∀ j : Fin (k + 2), overTag (overtopX k f j) = tx j := by
    intro j; dsimp only [overtopX, tx]; split_ifs <;> simp [overTag, overM, overL] <;> omega
  have hty : ∀ j : Fin (k + 2), overTag (overtopY k f j) = ty j := by
    intro j; dsimp only [overtopY, ty]; split_ifs <;> simp [overTag, overM, overR] <;> omega
  obtain ⟨hinj, hconsec, hrange⟩ := matchingEndpoints_valid (by omega) f (overEmb k)
    (overtopX k f) (overtopY k f) overTag tx ty
    (fun _ => rfl) htx hty htxz htyz htxi htyi htxy
    (overtopX_zero k f) (overtopY_zero k f) (overtopX_one k f) (overtopY_one k f)
  have hdisj := stdTag_disjoint_two hk (overtopX k f) (overtopY k f) overTag htx hty
  refine matchingBranch_isSCycleWith F (by omega) (overEmb k)
    (overtopX k f) (overtopY k f) (overtopX_lt_overtopY k f) hinj hconsec hdisj
    hrange (overtopK e₁ e₂ k) (overtopIota F e₁ e₂ f) (overtopMono F e₁ e₂ hov k hk f)
    (by simp [overtopIota]; rfl) ?_ ?_
  · intro i hi0
    have hi0' : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
    have hK_eq : overtopK e₁ e₂ k i =
        {edgeMin e₂.1, edgeMin e₁.1, edgeMax e₁.1, edgeMax e₂.1} := by
      dsimp only [overtopK]; split_ifs <;> first | rfl | omega
    by_cases hil : i.1 = k + 1
    · have hi_eq : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext hil
      have hsc : cyclicSucc i = ⟨0, Nat.zero_lt_succ (k + 1)⟩ := by
        rw [hi_eq]; exact cyclicSucc_add_one_last
      rw [hK_eq, overtopIota_last F e₁ e₂ f hil, mapFour_image hov1 ha1b1 hov2, hsc, hi_eq]
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · rw [hK_eq, overtopIota_mid F e₁ e₂ f hi0' hil, mapFour_image hov1 ha1b1 hov2]
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · intro i
    obtain ⟨g₁, g₂, _, h1a, h1b, h2a, h2b, hi1a, hi1b, hi2a, hi2b⟩ :=
      overtop_hedge_spec F e₁ e₂ hov k hk f i
    exact ⟨⟨g₁, h1a, h1b, hi1a, hi1b⟩, ⟨g₂, h2a, h2b, hi2a, hi2b⟩⟩

/-- Branch `S`-cycle subgraph for an `overtop` pair of edges (`dfn:construct-matching`). -/
noncomputable def overtopBranchGraph {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hov : IsOvertopEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) (f : MatchingBranchIdx F e₁ e₂) :
    Subgraph (⊤ : SimpleGraph (ExtVert (OvertopBase W k) (Fin (k + 2)) W)) :=
  matchingBranchGraph F (overtopK e₁ e₂ k) (overtopIota F e₁ e₂ f)
    (overtopMono F e₁ e₂ hov k hk f)

/-- Branch `S`-cycle copy family for an `overtop` pair of edges (`dfn:construct-matching`). -/
noncomputable def overtopBranchCopies {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hov : IsOvertopEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) (f : MatchingBranchIdx F e₁ e₂) :
    Set (W ↪o ExtVert (OvertopBase W k) (Fin (k + 2)) W) :=
  matchingBranchCopies (overtopK e₁ e₂ k) (overtopIota F e₁ e₂ f)
    (overtopMono F e₁ e₂ hov k hk f)

/-- Free-amalgamation `F`-system subgraph for an `overtop` pair of edges
(`dfn:construct-matching`). -/
noncomputable def overtopSystemGraph {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hov : IsOvertopEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) :
    Subgraph (⊤ : SimpleGraph (ExtVert W (MatchingBranchIdx F e₁ e₂)
      (ExtVert (OvertopBase W k) (Fin (k + 2)) W))) :=
  branchUnionGraph F (overtopBranchGraph F e₁ e₂ hov k hk)
    (fun f => matchingBranchCopy (overtopK e₁ e₂ k) (overtopIota F e₁ e₂ f)
      (overtopMono F e₁ e₂ hov k hk f) ⟨0, by omega⟩)

/-- Free-amalgamation copy family for an `overtop` pair of edges
(`dfn:construct-matching`). -/
noncomputable def overtopSystemCopies {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hov : IsOvertopEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) :
    Set (W ↪o ExtVert W (MatchingBranchIdx F e₁ e₂)
      (ExtVert (OvertopBase W k) (Fin (k + 2)) W)) :=
  branchUnionCopies (overtopBranchCopies F e₁ e₂ hov k hk)
    (fun f => matchingBranchCopy (overtopK e₁ e₂ k) (overtopIota F e₁ e₂ f)
      (overtopMono F e₁ e₂ hov k hk f) ⟨0, by omega⟩)

/-- Each `overtop` branch forms an `S`-cycle of length `k + 2`. -/
theorem overtopBranch_isSCycle {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hov : IsOvertopEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) (f : MatchingBranchIdx F e₁ e₂) :
    ∃ S, IsSCycle (overtopBranchGraph F e₁ e₂ hov k hk f) F
      (overtopBranchCopies F e₁ e₂ hov k hk f) S (k + 2) :=
  ⟨_, _, _, matchingBranchCopies_def _ _ _, overtopBranch_isSCycleWith F e₁ e₂ hov k hk f⟩

/-- The distinguished base copy `extInl` belongs to `overtopSystemCopies`. -/
theorem extInl_mem_overtopSystemCopies {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hov : IsOvertopEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) :
    (extInl : W ↪o ExtVert W (MatchingBranchIdx F e₁ e₂)
      (ExtVert (OvertopBase W k) (Fin (k + 2)) W)) ∈
      overtopSystemCopies F e₁ e₂ hov k hk :=
  extInl_mem_branchUnionCopies _ _

/-- Every copy in `overtopSystemCopies` is an ordered induced copy of `F` in
`overtopSystemGraph`. -/
theorem overtopSystem_isIndCopyIn {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hov : IsOvertopEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) :
    ∀ φ ∈ overtopSystemCopies F e₁ e₂ hov k hk,
      IsIndCopyIn (overtopSystemGraph F e₁ e₂ hov k hk) F φ :=
  matchingSystem_isIndCopyIn (by omega)
    (fun _ => overtopK e₁ e₂ k) (fun f => overtopIota F e₁ e₂ f)
    (overtopMono F e₁ e₂ hov k hk) (overtopX k) (overtopY k)
    (overtopX_lt_overtopY k) (overtopBranch_isSCycleWith F e₁ e₂ hov k hk)

/-- Color-forcing lemma for an `overtop` pair of edges (`lemma:overtop-edges`). -/
theorem overtopSystem_forcing {W C : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hov : IsOvertopEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k)
    {ψ : (overtopSystemGraph F e₁ e₂ hov k hk).coe.edgeSet → C}
    (hhom : IsHomogeneous
      (copySet (overtopSystemGraph F e₁ e₂ hov k hk) F
        (overtopSystemCopies F e₁ e₂ hov k hk)) ψ)
    (hf₁ : ∃ f₁ ∈ copySet (overtopSystemGraph F e₁ e₂ hov k hk) F
        (overtopSystemCopies F e₁ e₂ hov k hk),
      ψ (f₁.mapEdge e₁) = ψ (f₁.mapEdge e₂)) :
    ∀ g ∈ copySet (overtopSystemGraph F e₁ e₂ hov k hk) F
        (overtopSystemCopies F e₁ e₂ hov k hk),
      IsMonochromatic F (pullbackColoring g.toGraphEmbedding ψ) :=
  matchingSystem_forcing (by omega) (overEmb k)
    (fun _ => overtopK e₁ e₂ k) (fun f => overtopIota F e₁ e₂ f)
    (overtopMono F e₁ e₂ hov k hk) (overtopX k) (overtopY k)
    (overtopX_lt_overtopY k) (overtopBranch_isSCycleWith F e₁ e₂ hov k hk)
    (fun _ => rfl) (fun _ => rfl)
    (fun f => overtopX_zero k f) (fun f => overtopY_zero k f)
    (fun f => overtopX_one k f) (fun f => overtopY_one k f)
    (fun f i hi1 =>
      let ⟨g₁, g₂, hpair, h1a, h1b, h2a, h2b, hi1a, hi1b, hi2a, hi2b⟩ :=
        overtop_hedge_spec F e₁ e₂ hov k hk f i
      ⟨g₁, g₂, hpair.resolve_left (by omega), h1a, h1b, h2a, h2b, hi1a, hi1b, hi2a, hi2b⟩)
    hhom hf₁

/-- `n`-conformity of the `overtop` system (`lemma:overtop-edges`). -/
theorem overtopSystem_isConform {W : Type*} [Fintype W] [LinearOrder W]
    (F : SimpleGraph W) (e₁ e₂ : F.edgeSet) (hov : IsOvertopEdges e₁ e₂)
    (k : ℕ) (hk : 2 ≤ k) (n : ℕ)
    (hbound : max (8 : ℕ∞)
      (max (min (2 * F.eoddGirth) ((4 * n + 2 : ℕ) : ℕ∞))
        ((2 * n + 4 : ℕ) : ℕ∞)) ≤ k) :
    IsConform F (overtopSystemGraph F e₁ e₂ hov k hk).coe
      (copySet (overtopSystemGraph F e₁ e₂ hov k hk) F
        (overtopSystemCopies F e₁ e₂ hov k hk)) n :=
  matchingSystem_isConform (by omega)
    (fun _ => overtopK e₁ e₂ k) (fun f => overtopIota F e₁ e₂ f)
    (overtopMono F e₁ e₂ hov k hk) (overtopX k) (overtopY k)
    (overtopX_lt_overtopY k) (overtopBranch_isSCycleWith F e₁ e₂ hov k hk)
    (scycle_l_bound_of_k_bound F hbound)

end Overtop

end Papers.arxiv_2606_16955
