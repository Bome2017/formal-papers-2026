module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Ducourtial, "Tuples as sets",
   arXiv:2606.18474, https://arxiv.org/abs/2606.18474v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18474.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Basic

/-!
# Tuples as Sets: Good Pairs, Minimum Depth, Qualitative and Quantitative Bounds

This module formalizes the closure theorems for good pairs, the minimum depth function $\mu(k)$,
its monotonicity and unboundedness over infinite domains, and the step bound $\mu(k+1) \le \mu(k)+1$
from Sections 2, 3, and 5 of Adrian Ducourtial, *Tuples as sets* (`arXiv:2606.18474v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_18474.isGoodPair_succ_succ`: if $(k, n)$ is good, then $(k+1, n+1)$ is good
  (Theorem 2.9).
- `Papers.arxiv_2606_18474.isGoodPair_of_succ_left`: if $(k+1, n)$ is good, then $(k, n)$ is good
  (Theorem 2.10).
- `Papers.arxiv_2606_18474.isGoodPair_succ_right`: if $(k, n)$ is good, then $(k, n+1)$ is good
  (Theorem 2.11).
- `Papers.arxiv_2606_18474.isGoodPair_one_one`: $(1, 1)$ is good (Lemma 2.12).
- `Papers.arxiv_2606_18474.exists_isGoodPair`: for every $k \ge 1$, there is $n \ge 1$ such that
  $(k, n)$ is good (Theorem 2.13).
- `Papers.arxiv_2606_18474.minDepth`: the minimum depth $\mu(k)$ such that $(k, \mu(k))$ is good
  (Definition 2.14), with characterization `isGoodPair_iff_minDepth_le`.
- `Papers.arxiv_2606_18474.minDepth_mono`: $\mu$ is nondecreasing (Theorem 3.1).
- `Papers.arxiv_2606_18474.iterPow2MinusOne`: the iterated tower $c_0 = 2, c_{n+1} = 2^{c_n} - 1$.
- `Papers.arxiv_2606_18474.minDepth_unbounded`: $\mu$ is unbounded when $D_0$ is infinite
  (Theorem 3.2).
- `Papers.arxiv_2606_18474.minDepth_succ_le`: $\mu(k+1) \le \mu(k) + 1$ (Lemma 5.1).

## Source correspondence

- Theorem 2.9 (`thm:diag`): `isGoodPair_succ_succ`.
- Theorem 2.10 (`thm:left`): `isGoodPair_of_succ_left`.
- Theorem 2.11 (`thm:up`): `isGoodPair_succ_right`.
- Lemma 2.12 (`lem:11`): `isGoodPair_one_one`.
- Theorem 2.13 (`thm:ex`): `exists_isGoodPair`.
- Definition 2.14: `minDepth`, `isGoodPair_iff_minDepth_le`.
- Theorem 3.1 (`thm:mon`): `minDepth_mono`.
- Theorem 3.2 (`thm:unb`): `minDepth_unbounded`.
- Lemma 5.1: `minDepth_succ_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_18474

universe u

section GoodPairClosure

variable {D₀ : Type u}

private noncomputable def diagSingleFn {k m : ℕ}
    (g : (Fin k → D₀) → IteratedNonemptyFinset D₀ m) :
    (Fin (k + 1) → D₀) → IteratedNonemptyFinset D₀ (m + 1) :=
  collectFn {fun x : Fin (k + 1) → D₀ ↦ g (Fin.init x)} (Finset.singleton_nonempty _)

private noncomputable def diagPairFn {k m : ℕ}
    (g : (Fin k → D₀) → IteratedNonemptyFinset D₀ m) :
    (Fin (k + 1) → D₀) → IteratedNonemptyFinset D₀ (m + 1) := by
  classical
  exact collectFn
    {fun x : Fin (k + 1) → D₀ ↦ g (Fin.init x),
      fun x : Fin (k + 1) → D₀ ↦ iota D₀ m (x (Fin.last k))}
    (Finset.insert_nonempty _ _)

private lemma diagSingleFn_mem_fnClass {k m : ℕ}
    {g : (Fin k → D₀) → IteratedNonemptyFinset D₀ m}
    (hg : g ∈ fnClass D₀ k m) :
    diagSingleFn g ∈ fnClass D₀ (k + 1) (m + 1) := by
  refine collectFn_mem_fnClass _ fun h hh ↦ ?_
  rw [Finset.mem_singleton.mp hh]
  exact comp_reindex_mem_fnClass hg Fin.castSucc

private lemma diagPairFn_mem_fnClass {k m : ℕ}
    {g : (Fin k → D₀) → IteratedNonemptyFinset D₀ m}
    (hg : g ∈ fnClass D₀ k m) :
    diagPairFn g ∈ fnClass D₀ (k + 1) (m + 1) := by
  classical
  refine collectFn_mem_fnClass _ fun h hh ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl
  · exact comp_reindex_mem_fnClass hg Fin.castSucc
  · exact comp_reindex_mem_fnClass (iota_mem_fnClass D₀ m) (fun _ : Fin 1 ↦ Fin.last k)

private lemma unLevel_diagSingleFn {k m : ℕ}
    (g : (Fin k → D₀) → IteratedNonemptyFinset D₀ m) (x : Fin (k + 1) → D₀) :
    unLevel (diagSingleFn g x) = {g (Fin.init x)} := by
  ext s
  simp [diagSingleFn, eq_comm]

private lemma unLevel_diagPairFn {k m : ℕ} [DecidableEq (IteratedNonemptyFinset D₀ m)]
    (g : (Fin k → D₀) → IteratedNonemptyFinset D₀ m) (x : Fin (k + 1) → D₀) :
    unLevel (diagPairFn g x) = {g (Fin.init x), iota D₀ m (x (Fin.last k))} := by
  ext s
  dsimp only [diagPairFn]
  rw [mem_unLevel_collectFn]
  simp only [@Finset.mem_insert _ (Classical.decEq _), Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro ⟨h, rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩

private lemma diag_singleton_filter_eq {k m : ℕ}
    [DecidableEq ((Fin (k + 1) → D₀) → IteratedNonemptyFinset D₀ (m + 1))]
    [DecidableEq (IteratedNonemptyFinset D₀ (m + 1))]
    (G : Finset ((Fin k → D₀) → IteratedNonemptyFinset D₀ m))
    (hH : (G.image diagSingleFn ∪ G.image diagPairFn).Nonempty)
    (x : Fin (k + 1) → D₀) :
    ((unLevel (collectFn (G.image diagSingleFn ∪ G.image diagPairFn) hH x)).filter
        fun s ↦ (unLevel s).card = 1) =
      G.image fun g ↦ diagSingleFn g x := by
  classical
  ext s
  rw [Finset.mem_filter, Finset.mem_image, mem_unLevel_collectFn]
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨⟨h, hh, rfl⟩, hcard⟩
    rcases hh with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
    · exact ⟨g, hg, rfl⟩
    · rw [unLevel_diagPairFn] at hcard
      have heq : g (Fin.init x) = iota D₀ m (x (Fin.last k)) :=
        Finset.card_le_one_iff.mp hcard.le (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      refine ⟨g, hg, ?_⟩
      ext u
      simp [unLevel_diagSingleFn, unLevel_diagPairFn, heq]
  · rintro ⟨g, hg, rfl⟩
    refine ⟨⟨diagSingleFn g, Or.inl ⟨g, hg, rfl⟩, rfl⟩, ?_⟩
    simp [unLevel_diagSingleFn]

/-- Over any domain $D_0$, if $(k, n)$ is a good pair, then $(k + 1, n + 1)$ is a good pair. -/
theorem isGoodPair_succ_succ {k n : ℕ}
    (h : IsGoodPair D₀ k n) : IsGoodPair D₀ (k + 1) (n + 1) := by
  classical
  rcases h with ⟨_, hn, f, hf, hf_inj⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rcases hf with ⟨G, hG, hG_sub, rfl⟩
  let H := G.image diagSingleFn ∪ G.image diagPairFn
  have hH : H.Nonempty := (hG.image diagSingleFn).mono Finset.subset_union_left
  refine ⟨Nat.le_add_left 1 k, Nat.le_add_left 1 (m + 1), collectFn H hH, ?_, ?_⟩
  · refine collectFn_mem_fnClass hH fun h hh ↦ ?_
    rcases Finset.mem_union.mp hh with hh1 | hh2
    · rcases Finset.mem_image.mp hh1 with ⟨g, hg, rfl⟩
      exact diagSingleFn_mem_fnClass (hG_sub g hg)
    · rcases Finset.mem_image.mp hh2 with ⟨g, hg, rfl⟩
      exact diagPairFn_mem_fnClass (hG_sub g hg)
  · intro x y hxy
    let Sx := (unLevel (collectFn H hH x)).filter fun s ↦ (unLevel s).card = 1
    let Sy := (unLevel (collectFn H hH y)).filter fun s ↦ (unLevel s).card = 1
    have hSx : Sx = G.image fun g ↦ diagSingleFn g x :=
      diag_singleton_filter_eq G hH x
    have hSy : Sy = G.image fun g ↦ diagSingleFn g y :=
      diag_singleton_filter_eq G hH y
    have hS_eq : Sx = Sy := by simp only [Sx, Sy, hxy]
    have h_init : Fin.init x = Fin.init y := by
      apply hf_inj
      ext u
      have hbi : Sx.biUnion unLevel = Sy.biUnion unLevel := congrArg (·.biUnion unLevel) hS_eq
      have hxu : u ∈ Sx.biUnion unLevel ↔ u ∈ unLevel (collectFn G hG (Fin.init x)) := by
        rw [hSx, Finset.mem_biUnion, mem_unLevel_collectFn]
        constructor
        · rintro ⟨_, hx_img, hu_mem⟩
          rcases Finset.mem_image.mp hx_img with ⟨g, hg, rfl⟩
          rw [unLevel_diagSingleFn, Finset.mem_singleton] at hu_mem
          exact ⟨g, hg, hu_mem.symm⟩
        · rintro ⟨g, hg, rfl⟩
          refine ⟨diagSingleFn g x, Finset.mem_image_of_mem _ hg, ?_⟩
          rw [unLevel_diagSingleFn, Finset.mem_singleton]
      have hyu : u ∈ Sy.biUnion unLevel ↔ u ∈ unLevel (collectFn G hG (Fin.init y)) := by
        rw [hSy, Finset.mem_biUnion, mem_unLevel_collectFn]
        constructor
        · rintro ⟨_, hy_img, hu_mem⟩
          rcases Finset.mem_image.mp hy_img with ⟨g, hg, rfl⟩
          rw [unLevel_diagSingleFn, Finset.mem_singleton] at hu_mem
          exact ⟨g, hg, hu_mem.symm⟩
        · rintro ⟨g, hg, rfl⟩
          refine ⟨diagSingleFn g y, Finset.mem_image_of_mem _ hg, ?_⟩
          rw [unLevel_diagSingleFn, Finset.mem_singleton]
      rw [← hxu, hbi, hyu]
    have h_last : x (Fin.last k) = y (Fin.last k) := by
      let Tx := unLevel (collectFn H hH x) \ Sx
      let Ty := unLevel (collectFn H hH y) \ Sy
      have hT_eq : Tx = Ty := by simp only [Tx, Ty, hxy, hS_eq]
      by_cases hTx_empty : Tx = ∅
      · have hTy_empty : Ty = ∅ := hT_eq ▸ hTx_empty
        have hfx_eq : ∀ g ∈ G, g (Fin.init x) = iota D₀ m (x (Fin.last k)) := by
          intro g hg
          by_contra hne
          have hmem_T : diagPairFn g x ∈ Tx := by
            rw [Finset.mem_sdiff, hSx, unLevel_collectFn]
            refine ⟨Finset.mem_image.mpr ⟨diagPairFn g, Finset.mem_union_right _
              (Finset.mem_image_of_mem _ hg), rfl⟩, ?_⟩
            rw [Finset.mem_image]
            rintro ⟨g', _, hg'⟩
            have hun : ({g' (Fin.init x)} : Finset _) =
                {g (Fin.init x), iota D₀ m (x (Fin.last k))} := by
              rw [← unLevel_diagSingleFn, hg', unLevel_diagPairFn]
            have hmem : iota D₀ m (x (Fin.last k)) ∈ ({g' (Fin.init x)} : Finset _) := by
              rw [hun]; simp
            have hmem2 : g (Fin.init x) ∈ ({g' (Fin.init x)} : Finset _) := by
              rw [hun]; simp
            exact hne ((Finset.mem_singleton.mp hmem2).trans (Finset.mem_singleton.mp hmem).symm)
          rw [hTx_empty] at hmem_T
          exact Finset.notMem_empty _ hmem_T
        have hfy_eq : ∀ g ∈ G, g (Fin.init y) = iota D₀ m (y (Fin.last k)) := by
          intro g hg
          by_contra hne
          have hmem_T : diagPairFn g y ∈ Ty := by
            rw [Finset.mem_sdiff, hSy, unLevel_collectFn]
            refine ⟨Finset.mem_image.mpr ⟨diagPairFn g, Finset.mem_union_right _
              (Finset.mem_image_of_mem _ hg), rfl⟩, ?_⟩
            rw [Finset.mem_image]
            rintro ⟨g', _, hg'⟩
            have hun : ({g' (Fin.init y)} : Finset _) =
                {g (Fin.init y), iota D₀ m (y (Fin.last k))} := by
              rw [← unLevel_diagSingleFn, hg', unLevel_diagPairFn]
            have hmem : iota D₀ m (y (Fin.last k)) ∈ ({g' (Fin.init y)} : Finset _) := by
              rw [hun]; simp
            have hmem2 : g (Fin.init y) ∈ ({g' (Fin.init y)} : Finset _) := by
              rw [hun]; simp
            exact hne ((Finset.mem_singleton.mp hmem2).trans (Finset.mem_singleton.mp hmem).symm)
          rw [hTy_empty] at hmem_T
          exact Finset.notMem_empty _ hmem_T
        obtain ⟨g₀, hg₀⟩ := hG
        have h1 : g₀ (Fin.init x) = iota D₀ m (x (Fin.last k)) := hfx_eq g₀ hg₀
        have h2 : g₀ (Fin.init y) = iota D₀ m (y (Fin.last k)) := hfy_eq g₀ hg₀
        rw [← h_init, h1] at h2
        exact iota_injective m h2
      · obtain ⟨t, ht_Tx⟩ := Finset.nonempty_iff_ne_empty.mpr hTx_empty
        have ht_Ty : t ∈ Ty := hT_eq ▸ ht_Tx
        by_contra h_ne_last
        have hiota_ne : iota D₀ m (x (Fin.last k)) ≠ iota D₀ m (y (Fin.last k)) :=
          fun h ↦ h_ne_last (iota_injective m h)
        have htx_pair : ∃ g₁ ∈ G, t = diagPairFn g₁ x := by
          rw [Finset.mem_sdiff, unLevel_collectFn, Finset.mem_image] at ht_Tx
          rcases ht_Tx with ⟨⟨h, hh, rfl⟩, hnotS⟩
          rcases Finset.mem_union.mp hh with hh1 | hh2
          · exfalso
            apply hnotS
            rw [hSx, Finset.mem_image]
            rcases Finset.mem_image.mp hh1 with ⟨g, hg, rfl⟩
            exact ⟨g, hg, rfl⟩
          · rcases Finset.mem_image.mp hh2 with ⟨g₁, hg₁, rfl⟩
            exact ⟨g₁, hg₁, rfl⟩
        have hty_pair : ∃ g₂ ∈ G, t = diagPairFn g₂ y := by
          rw [Finset.mem_sdiff, unLevel_collectFn, Finset.mem_image] at ht_Ty
          rcases ht_Ty with ⟨⟨h, hh, rfl⟩, hnotS⟩
          rcases Finset.mem_union.mp hh with hh1 | hh2
          · exfalso
            apply hnotS
            rw [hSy, Finset.mem_image]
            rcases Finset.mem_image.mp hh1 with ⟨g, hg, rfl⟩
            exact ⟨g, hg, rfl⟩
          · rcases Finset.mem_image.mp hh2 with ⟨g₂, hg₂, rfl⟩
            exact ⟨g₂, hg₂, rfl⟩
        rcases htx_pair with ⟨g₁, hg₁, rfl⟩
        rcases hty_pair with ⟨g₂, hg₂, ht_eq_y⟩
        have hy_mem_tx : iota D₀ m (y (Fin.last k)) ∈ unLevel (diagPairFn g₁ x) := by
          rw [ht_eq_y, unLevel_diagPairFn]
          simp
        rw [unLevel_diagPairFn, Finset.mem_insert, Finset.mem_singleton] at hy_mem_tx
        have hg₁_eq : g₁ (Fin.init x) = iota D₀ m (y (Fin.last k)) := by
          rcases hy_mem_tx with h | h
          · exact h.symm
          · exact absurd h.symm hiota_ne
        have hfx_un : unLevel (collectFn G hG (Fin.init x)) =
            {iota D₀ m (x (Fin.last k)), iota D₀ m (y (Fin.last k))} := by
          ext u
          simp only [unLevel_collectFn, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨g, hg, rfl⟩
            by_cases hgx : g (Fin.init x) = iota D₀ m (x (Fin.last k))
            · exact Or.inl hgx
            · have hmem_Tx : diagPairFn g x ∈ Tx := by
                rw [Finset.mem_sdiff, hSx, unLevel_collectFn]
                refine ⟨Finset.mem_image.mpr ⟨diagPairFn g, Finset.mem_union_right _
                  (Finset.mem_image_of_mem _ hg), rfl⟩, ?_⟩
                rw [Finset.mem_image]
                rintro ⟨g', _, hg'⟩
                have hun : ({g' (Fin.init x)} : Finset _) =
                    {g (Fin.init x), iota D₀ m (x (Fin.last k))} := by
                  rw [← unLevel_diagSingleFn, hg', unLevel_diagPairFn]
                have h1 : iota D₀ m (x (Fin.last k)) ∈ ({g' (Fin.init x)} : Finset _) := by
                  rw [hun]; simp
                have h2 : g (Fin.init x) ∈ ({g' (Fin.init x)} : Finset _) := by
                  rw [hun]; simp
                exact hgx ((Finset.mem_singleton.mp h2).trans
                  (Finset.mem_singleton.mp h1).symm)
              have hmem_Ty : diagPairFn g x ∈ Ty := hT_eq ▸ hmem_Tx
              rw [Finset.mem_sdiff, unLevel_collectFn, Finset.mem_image] at hmem_Ty
              rcases hmem_Ty with ⟨⟨h', hh', hh'_eq⟩, hnotS'⟩
              rcases Finset.mem_union.mp hh' with hh1' | hh2'
              · exfalso
                apply hnotS'
                rw [hSy, Finset.mem_image]
                rcases Finset.mem_image.mp hh1' with ⟨g', hg', hg'_eq⟩
                exact ⟨g', hg', by rw [hg'_eq, hh'_eq]⟩
              · rcases Finset.mem_image.mp hh2' with ⟨g', hg', rfl⟩
                have hy_in : iota D₀ m (y (Fin.last k)) ∈ unLevel (diagPairFn g x) := by
                  rw [← hh'_eq, unLevel_diagPairFn]
                  simp
                rw [unLevel_diagPairFn, Finset.mem_insert, Finset.mem_singleton] at hy_in
                rcases hy_in with h | h
                · exact Or.inr h.symm
                · exact absurd h.symm hiota_ne
          · rintro (rfl | rfl)
            · have hx_in : iota D₀ m (x (Fin.last k)) ∈ unLevel (diagPairFn g₂ y) := by
                rw [← ht_eq_y, unLevel_diagPairFn]
                simp
              rw [unLevel_diagPairFn, Finset.mem_insert, Finset.mem_singleton] at hx_in
              rcases hx_in with h | h
              · exact ⟨g₂, hg₂, by rw [h_init, h]⟩
              · exact absurd h hiota_ne
            · exact ⟨g₁, hg₁, hg₁_eq⟩
        let σ : Equiv.Perm D₀ := Equiv.swap (x (Fin.last k)) (y (Fin.last k))
        have hperm_eq : collectFn G hG (σ ∘ Fin.init x) = collectFn G hG (Fin.init x) := by
          rw [fnClass_perm_comm (collectFn_mem_fnClass hG hG_sub) σ (Fin.init x)]
          ext u
          rw [permLevel_apply, unLevel_mapLevel_succ, hfx_un]
          simp only [Finset.image_insert, Finset.image_singleton, mapLevel_iota, σ,
            Equiv.swap_apply_left, Equiv.swap_apply_right, Finset.mem_insert, Finset.mem_singleton]
          tauto
        have hinit_fix : σ ∘ Fin.init x = Fin.init x := hf_inj hperm_eq
        have hatom_sub := atom_mem_fnClass_subset
          (collectFn_mem_fnClass hG hG_sub) (Fin.init x)
        have hx_in_atom :
            x (Fin.last k) ∈ unLevel (atom D₀ (m + 1) (collectFn G hG (Fin.init x))) := by
          rw [unLevel_atom_succ, Finset.mem_biUnion]
          refine ⟨iota D₀ m (x (Fin.last k)), ?_, ?_⟩
          · rw [hfx_un]
            exact Finset.mem_insert_self _ _
          · rw [atom_iota, unLevel_mkLevel]
            exact Finset.mem_singleton_self _
        rcases hatom_sub (x (Fin.last k)) hx_in_atom with ⟨j, hj⟩
        have hfix_j : σ (Fin.init x j) = Fin.init x j := congrFun hinit_fix j
        simp only [Fin.init_def] at hj hfix_j
        rw [hj] at hfix_j
        simp only [σ, Equiv.swap_apply_left] at hfix_j
        exact h_ne_last hfix_j.symm
    ext i
    refine Fin.lastCases h_last (fun j ↦ congrFun h_init j) i

/-- Over any domain $D_0$, for $k \ge 1$, if $(k + 1, n)$ is a good pair, then $(k, n)$ is a
good pair. -/
theorem isGoodPair_of_succ_left {k n : ℕ} (hk : 1 ≤ k)
    (h : IsGoodPair D₀ (k + 1) n) : IsGoodPair D₀ k n := by
  rcases h with ⟨_, hn, f, hf, hf_inj⟩
  let idx : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  let σ : Fin (k + 1) → Fin k := Fin.lastCases idx id
  refine ⟨hk, hn, fun x : Fin k → D₀ ↦ f (x ∘ σ), comp_reindex_mem_fnClass hf σ, ?_⟩
  intro x y hxy
  have hcomp : x ∘ σ = y ∘ σ := hf_inj hxy
  ext i
  have hi : (x ∘ σ) i.castSucc = (y ∘ σ) i.castSucc := congrFun hcomp i.castSucc
  simpa [σ] using hi

/-- Over any domain $D_0$, if $(k, n)$ is a good pair, then $(k, n + 1)$ is a good pair. -/
theorem isGoodPair_succ_right {k n : ℕ}
    (h : IsGoodPair D₀ k n) : IsGoodPair D₀ k (n + 1) := by
  rcases h with ⟨hk, _, f, hf, hf_inj⟩
  refine ⟨hk, Nat.le_add_left 1 n, collectFn {f} (Finset.singleton_nonempty _), ?_, ?_⟩
  · refine collectFn_mem_fnClass _ fun g hg ↦ ?_
    rw [Finset.mem_singleton.mp hg]
    exact hf
  · intro x y hxy
    classical
    have hun : ({f x} : Finset _) = {f y} := by
      simpa [unLevel_collectFn] using congrArg unLevel hxy
    exact hf_inj (Finset.singleton_injective hun)

/-- Over any domain $D_0$, the pair $(1, 1)$ is good. -/
theorem isGoodPair_one_one (D₀ : Type u) : IsGoodPair D₀ 1 1 := by
  refine ⟨le_rfl, le_rfl, fun x : Fin 1 → D₀ ↦ iota D₀ 1 (x 0), iota_mem_fnClass D₀ 1, ?_⟩
  intro x y hxy
  have hx0 : x 0 = y 0 := iota_injective 1 hxy
  ext i
  rw [Subsingleton.elim i 0]
  exact hx0

/-- Over any domain $D_0$, for every positive integer $k \ge 1$, there exists $n \ge 1$ such
that $(k, n)$ is a good pair. -/
theorem exists_isGoodPair (D₀ : Type u) {k : ℕ} (hk : 1 ≤ k) :
    ∃ n : ℕ, 1 ≤ n ∧ IsGoodPair D₀ k n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  induction m with
  | zero => exact ⟨1, le_rfl, isGoodPair_one_one D₀⟩
  | succ m ih =>
    obtain ⟨n, _, hgood⟩ := ih (Nat.le_add_left 1 m)
    exact ⟨n + 1, Nat.le_add_left 1 n, isGoodPair_succ_succ hgood⟩

end GoodPairClosure

section MinDepth

variable {D₀ : Type u}

/-- For $k \ge 1$, $\mu(k)$ (`minDepth D₀ k hk`) is the least positive integer $n \ge 1$ such
that $(k, n)$ is a good pair over $D_0$. -/
noncomputable def minDepth (D₀ : Type u) (k : ℕ) (hk : 1 ≤ k) : ℕ :=
  let _ := Classical.decPred fun n : ℕ ↦ 1 ≤ n ∧ IsGoodPair D₀ k n
  Nat.find (exists_isGoodPair D₀ hk)

/-- The pair $(k, \mu(k))$ is good for every $k \ge 1$. -/
theorem isGoodPair_minDepth (D₀ : Type u) {k : ℕ} (hk : 1 ≤ k) :
    IsGoodPair D₀ k (minDepth D₀ k hk) :=
  (@Nat.find_spec (fun n ↦ 1 ≤ n ∧ IsGoodPair D₀ k n)
    (Classical.decPred _) (exists_isGoodPair D₀ hk)).2

/-- Minimality of $\mu(k)$: if $(k, n)$ is good with $n \ge 1$, then $\mu(k) \le n$. -/
theorem minDepth_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (h : IsGoodPair D₀ k n) :
    minDepth D₀ k hk ≤ n :=
  @Nat.find_min' (fun m ↦ 1 ≤ m ∧ IsGoodPair D₀ k m)
    (Classical.decPred _) (exists_isGoodPair D₀ hk) n ⟨hn, h⟩

/-- Positivity of $\mu(k)$: $1 \le \mu(k)$ for all $k \ge 1$. -/
theorem one_le_minDepth (D₀ : Type u) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ minDepth D₀ k hk :=
  (@Nat.find_spec (fun n ↦ 1 ≤ n ∧ IsGoodPair D₀ k n)
    (Classical.decPred _) (exists_isGoodPair D₀ hk)).1

/-- For positive integers $k, n \ge 1$, $(k, n)$ is a good pair if and only if $\mu(k) \le n$. -/
theorem isGoodPair_iff_minDepth_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    IsGoodPair D₀ k n ↔ minDepth D₀ k hk ≤ n := by
  constructor
  · exact minDepth_le hk hn
  · intro hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hn hle
    induction d with
    | zero => simpa using isGoodPair_minDepth D₀ hk
    | succ d ih =>
      rw [← Nat.add_assoc]
      exact isGoodPair_succ_right ih

/-- Over any domain $D_0$, $\mu$ is nondecreasing: $k \le \ell$ implies $\mu(k) \le \mu(\ell)$. -/
theorem minDepth_mono (D₀ : Type u) {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) :
    minDepth D₀ k hk ≤ minDepth D₀ l (le_trans hk hkl) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  induction d with
  | zero => simp
  | succ d ih =>
    have hkd : 1 ≤ k + d := le_trans hk (Nat.le_add_right k d)
    have hgood_succ : IsGoodPair D₀ (k + d + 1)
        (minDepth D₀ (k + d + 1) (le_trans hk (Nat.le_add_right k (d + 1)))) :=
      isGoodPair_minDepth D₀ _
    have hgood_kd : IsGoodPair D₀ (k + d)
        (minDepth D₀ (k + d + 1) (le_trans hk (Nat.le_add_right k (d + 1)))) :=
      isGoodPair_of_succ_left hkd hgood_succ
    exact le_trans (ih (Nat.le_add_right k d))
      (minDepth_le hkd (one_le_minDepth D₀ _) hgood_kd)

/-- Over any domain $D_0$, $\mu(k + 1) \le \mu(k) + 1$ for all $k \ge 1$. -/
theorem minDepth_succ_le (D₀ : Type u) {k : ℕ} (hk : 1 ≤ k) :
    minDepth D₀ (k + 1) (Nat.le_add_left 1 k) ≤ minDepth D₀ k hk + 1 := by
  have hgood : IsGoodPair D₀ (k + 1) (minDepth D₀ k hk + 1) :=
    isGoodPair_succ_succ (isGoodPair_minDepth D₀ hk)
  exact minDepth_le (Nat.le_add_left 1 k) (Nat.le_add_left 1 _) hgood

end MinDepth

section Unboundedness

/-- Iterated tower sequence $c_0 = 2$ and $c_{n+1} = 2^{c_n} - 1$, counting the elements at
level $n$ supported on a 2-element subset of $D_0$. -/
def iterPow2MinusOne : ℕ → ℕ
  | 0 => 2
  | n + 1 => 2 ^ iterPow2MinusOne n - 1

@[simp, grind =]
lemma iterPow2MinusOne_zero : iterPow2MinusOne 0 = 2 :=
  rfl

@[simp, grind =]
lemma iterPow2MinusOne_succ (n : ℕ) :
    iterPow2MinusOne (n + 1) = 2 ^ iterPow2MinusOne n - 1 :=
  rfl

private lemma two_le_iterPow2MinusOne : ∀ n : ℕ, 2 ≤ iterPow2MinusOne n
  | 0 => le_rfl
  | n + 1 => by
    have ih := two_le_iterPow2MinusOne n
    have h4 : 4 ≤ 2 ^ iterPow2MinusOne n :=
      le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) ih)
    rw [iterPow2MinusOne_succ]
    omega

private lemma lt_two_pow_self_add_one : ∀ m : ℕ, 2 ≤ m → m + 1 < 2 ^ m
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | m + 3, _ => by
    have ih := lt_two_pow_self_add_one (m + 2) (by omega)
    rw [Nat.two_pow_succ]
    omega

/-- The iterated tower sequence `iterPow2MinusOne` is strictly increasing. -/
theorem iterPow2MinusOne_strictMono : StrictMono iterPow2MinusOne := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hlt := lt_two_pow_self_add_one (iterPow2MinusOne n) (two_le_iterPow2MinusOne n)
  rw [iterPow2MinusOne_succ]
  omega

/-- Restricted finite subhierarchy $D'_n \subseteq D_n$ of elements whose atoms lie inside a
fixed finite subset $A \subseteq D_0$. -/
private noncomputable def restrictedSubhierarchy {D₀ : Type u} (A : Finset D₀) :
    ∀ n : ℕ, Finset (IteratedNonemptyFinset D₀ n)
  | 0 => A
  | n + 1 =>
    let _ := Classical.decEq (IteratedNonemptyFinset D₀ n)
    ((restrictedSubhierarchy A n).powerset.erase ∅).attach.map
      ⟨fun s ↦ mkLevel s.1 (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase s.2)),
        fun _ _ hst ↦ Subtype.ext (mkLevel_inj.mp hst)⟩

private lemma mem_restrictedSubhierarchy_iff {D₀ : Type u} (A : Finset D₀) :
    ∀ (n : ℕ) (s : IteratedNonemptyFinset D₀ n),
      s ∈ restrictedSubhierarchy A n ↔ unLevel (atom D₀ n s) ⊆ A
  | 0, x => by
    simp [restrictedSubhierarchy]
  | n + 1, s => by
    classical
    dsimp only [restrictedSubhierarchy]
    rw [Finset.mem_map]
    simp only [Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨t, ht_mem, rfl⟩ a ha
      have ht_sub : t ⊆ restrictedSubhierarchy A n :=
        Finset.mem_powerset.mp (Finset.mem_of_mem_erase ht_mem)
      rw [mem_unLevel_atom_succ] at ha
      rcases ha with ⟨u, hu, ha_u⟩
      exact (mem_restrictedSubhierarchy_iff A n u).mp (ht_sub hu) ha_u
    · intro hsub
      refine ⟨unLevel s, ?_, mkLevel_unLevel s⟩
      rw [Finset.mem_erase, Finset.mem_powerset]
      refine ⟨(unLevel_nonempty s).ne_empty, fun u hu ↦ ?_⟩
      rw [mem_restrictedSubhierarchy_iff]
      intro a ha
      exact hsub ((mem_unLevel_atom_succ n s a).mpr ⟨u, hu, ha⟩)

private lemma card_restrictedSubhierarchy {D₀ : Type u} {A : Finset D₀} (hA : A.card = 2) :
    ∀ n : ℕ, (restrictedSubhierarchy A n).card = iterPow2MinusOne n
  | 0 => hA
  | n + 1 => by
    classical
    dsimp only [restrictedSubhierarchy]
    rw [Finset.card_map, Finset.card_attach,
      Finset.card_erase_of_mem (Finset.empty_mem_powerset _),
      Finset.card_powerset, card_restrictedSubhierarchy hA n, iterPow2MinusOne_succ]

/-- Over an infinite domain $D_0$, $2^k \le c_{\mu(k)}$ for every $k \ge 1$, where
$c_n = \mathrm{iterPow2MinusOne}(n)$. -/
theorem two_pow_le_iterPow2MinusOne_minDepth (D₀ : Type u) [Infinite D₀]
    {k : ℕ} (hk : 1 ≤ k) :
    2 ^ k ≤ iterPow2MinusOne (minDepth D₀ k hk) := by
  classical
  let emb := Infinite.natEmbedding D₀
  let A : Finset D₀ := {emb 0, emb 1}
  have h01 : emb 0 ≠ emb 1 := fun h ↦ absurd (emb.injective h) (by decide)
  have hA : A.card = 2 := Finset.card_pair h01
  set n := minDepth D₀ k hk
  rcases isGoodPair_minDepth D₀ hk with ⟨_, _, f, hf, hf_inj⟩
  let dom : Finset (Fin k → A) := Finset.univ
  let lift : (Fin k → A) → (Fin k → D₀) := fun x i ↦ (x i).1
  have hlift_inj : Function.Injective lift := by
    intro x y hxy
    ext i
    exact congrFun hxy i
  have hmaps : ∀ x ∈ dom, f (lift x) ∈ restrictedSubhierarchy A n := by
    intro x _
    rw [mem_restrictedSubhierarchy_iff]
    intro a ha
    rcases atom_mem_fnClass_subset hf (lift x) a ha with ⟨i, rfl⟩
    exact (x i).2
  have hcard_le := Finset.card_le_card_of_injOn (fun x ↦ f (lift x)) hmaps
    (fun x _ y _ hxy ↦ hlift_inj (hf_inj hxy))
  have hdom_card : dom.card = 2 ^ k := by
    simp [dom, hA]
  rwa [hdom_card, card_restrictedSubhierarchy hA n] at hcard_le

/-- When $D_0$ is infinite, for every $k \ge 1$ there exists $\ell > k$ with
$\mu(\ell) > \mu(k)$. -/
theorem exists_gt_minDepth (D₀ : Type u) [Infinite D₀] {k : ℕ} (hk : 1 ≤ k) :
    ∃ (l : ℕ) (hl : 1 ≤ l), k < l ∧ minDepth D₀ k hk < minDepth D₀ l hl := by
  let l := max (k + 1) (iterPow2MinusOne (minDepth D₀ k hk) + 1)
  have hl : 1 ≤ l := by omega
  refine ⟨l, hl, by omega, ?_⟩
  by_contra hle
  push Not at hle
  have hpow : 2 ^ l ≤ iterPow2MinusOne (minDepth D₀ l hl) :=
    two_pow_le_iterPow2MinusOne_minDepth D₀ hl
  have hmono : iterPow2MinusOne (minDepth D₀ l hl) ≤ iterPow2MinusOne (minDepth D₀ k hk) :=
    iterPow2MinusOne_strictMono.monotone hle
  have hlt : l < 2 ^ l := Nat.lt_two_pow_self
  omega

/-- When $D_0$ is infinite, the minimum depth function $\mu$ is unbounded. -/
theorem minDepth_unbounded (D₀ : Type u) [Infinite D₀] (M : ℕ) :
    ∃ (k : ℕ) (hk : 1 ≤ k), M < minDepth D₀ k hk := by
  let l := iterPow2MinusOne M + 1
  have hl : 1 ≤ l := by omega
  refine ⟨l, hl, ?_⟩
  by_contra hle
  push Not at hle
  have hpow : 2 ^ l ≤ iterPow2MinusOne (minDepth D₀ l hl) :=
    two_pow_le_iterPow2MinusOne_minDepth D₀ hl
  have hmono : iterPow2MinusOne (minDepth D₀ l hl) ≤ iterPow2MinusOne M :=
    iterPow2MinusOne_strictMono.monotone hle
  have hlt : l < 2 ^ l := Nat.lt_two_pow_self
  omega

end Unboundedness

end Papers.arxiv_2606_18474
