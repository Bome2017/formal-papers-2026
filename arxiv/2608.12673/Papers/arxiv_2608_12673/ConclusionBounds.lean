module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Budden, Adam Gregory, "Weakened
   Gallai-Ramsey Numbers for Books", arXiv:2608.12673, https://arxiv.org/abs/2608.12673.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.BookRamsey
public import PaperLib.Combinatorics.Ramsey.WeakenedGallaiRamsey

/-!
# Section 5: General Budget and Bipartite Comparison Bounds

This module formalizes the general weakened Gallai–Ramsey inequalities from Section 5 of
*Weakened Gallai-Ramsey Numbers for Books*, together with the sharp
repaired book-extension bound and a compiling counterexample to the unguarded claim.

## Main declarations

Inside `namespace Papers.arxiv_2608_12673`:
- `weakenedGallaiRamseyNumber_completeBipartiteGraph_two_le_bookGraph`:
  for `1 ≤ s`, `weakenedGallaiRamseyNumber t s (completeBipartiteGraph (Fin 2) (Fin n)) ≤
  weakenedGallaiRamseyNumber t s (bookGraph n)`.
- `weakenedGallaiRamseyNumber_bookGraph_le_completeBipartiteGraph_two_sub_one`:
  for `2 ≤ s`, `weakenedGallaiRamseyNumber t s (bookGraph n) ≤
  weakenedGallaiRamseyNumber t (s - 1) (completeBipartiteGraph (Fin 2) (Fin n))`.
- `weakenedGallaiRamseyNumber_bookGraph_succ_le_of_lt`:
  for `1 ≤ s` and `n + 2 < weakenedGallaiRamseyNumber t s (bookGraph n)`,
  `weakenedGallaiRamseyNumber t (s + 1) (bookGraph (n + 1)) ≤
  weakenedGallaiRamseyNumber t s (bookGraph n)`.
- `weakenedGallaiRamseyNumber_bookGraph_succ_le_max`:
  for `1 ≤ s`, `weakenedGallaiRamseyNumber t (s + 1) (bookGraph (n + 1)) ≤
  max (n + 3) (weakenedGallaiRamseyNumber t s (bookGraph n))`.
- `weakenedGallaiRamseyNumber_bookGraph_two_eq_four`:
  for `1 ≤ t`, `weakenedGallaiRamseyNumber t 2 (bookGraph 2) = 4`.
- `five_le_weakenedGallaiRamseyNumber_four_three_bookGraph_three`:
  `5 ≤ weakenedGallaiRamseyNumber 4 3 (bookGraph 3)`.
- `exists_lt_weakenedGallaiRamseyNumber_bookGraph_succ`:
  `weakenedGallaiRamseyNumber 4 2 (bookGraph 2) < weakenedGallaiRamseyNumber 4 3 (bookGraph 3)`.
- `not_forall_weakenedGallaiRamseyNumber_bookGraph_succ_le`:
  negation of the unguarded inequality under the standing assumptions `1 ≤ s`, `s + 1 < t`,
  and `2 ≤ n`.

## Source correspondence

Corresponds to Section 5 (`\label{conclusion}`, lines 872–877) of `arXiv:2608.12673`
(`Weakened_Gallai-Ramsey_Numbers_for_Books_-_arXiv.tex`):
- First inequality on line 875 (`gr^t_s(K_{2,n}) ≤ gr^t_s(B_n)`):
  `weakenedGallaiRamseyNumber_completeBipartiteGraph_two_le_bookGraph`.
- Second inequality on line 875 (`gr^t_s(B_n) ≤ gr^t_{s-1}(K_{2,n})`):
  `weakenedGallaiRamseyNumber_bookGraph_le_completeBipartiteGraph_two_sub_one`.
- Repaired book-extension inequality from line 877:
  `weakenedGallaiRamseyNumber_bookGraph_succ_le_of_lt` and
  `weakenedGallaiRamseyNumber_bookGraph_succ_le_max`.

## Formalization Notes

On line 877 of `Weakened_Gallai-Ramsey_Numbers_for_Books_-_arXiv.tex` (`arXiv:2608.12673`), the
proof of `gr^t_{s+1}(B_{n+1}) ≤ gr^t_s(B_n)` appeals to an extra vertex `z` outside a
`B_n`-subgraph, which requires `n + 2 < gr^t_s(B_n)`. When `gr^t_s(B_n) = n + 2`, no extra vertex
exists and `gr^t_{s+1}(B_{n+1}) ≥ n + 3 > gr^t_s(B_n)`. At `(t, s, n) = (4, 2, 2)` (satisfying
`1 ≤ s < t`, `1 ≤ s + 1 < t`, and `n ≥ 2`), `weakenedGallaiRamseyNumber_bookGraph_two_eq_four`
gives `gr^4_2(B_2) = 4` while `five_le_weakenedGallaiRamseyNumber_four_three_bookGraph_three` gives
`5 ≤ gr^4_3(B_3)`, formalized in `exists_lt_weakenedGallaiRamseyNumber_bookGraph_succ`. Adding
`n + 2 < gr^t_s(B_n)` or taking `max (n + 3) (gr^t_s(B_n))` yields the sharp repaired bounds.
-/

public section

namespace Papers.arxiv_2608_12673

open SimpleGraph

private lemma eq_zero_or_one_fin_two (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma top_get_congr {U κ : Type*} (C : TopEdgeLabeling U κ) {a₁ a₂ b₁ b₂ : U}
    (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    C.get a₁ b₁ h₁ = C.get a₂ b₂ h₂ := by subst ha hb; rfl

/-! ### 1. Bipartite Comparison Bounds -/

/-- For every palette size `t`, color budget `1 ≤ s`, and page count `n`,
`gr^t_s(K_{2, n}) ≤ gr^t_s(B_n)`. -/
theorem weakenedGallaiRamseyNumber_completeBipartiteGraph_two_le_bookGraph
    (t s n : ℕ) (hs : 1 ≤ s) :
    weakenedGallaiRamseyNumber t s (completeBipartiteGraph (Fin 2) (Fin n)) ≤
      weakenedGallaiRamseyNumber t s (bookGraph n) :=
  weakenedGallaiRamseyNumber_mono_target hs (completeBipartiteGraph_two_isContained_bookGraph n)

/-- For every palette size `t`, color budget `2 ≤ s`, and page count `n`,
`gr^t_s(B_n) ≤ gr^t_{s - 1}(K_{2, n})`. -/
theorem weakenedGallaiRamseyNumber_bookGraph_le_completeBipartiteGraph_two_sub_one
    (t s n : ℕ) (hs : 2 ≤ s) :
    weakenedGallaiRamseyNumber t s (bookGraph n) ≤
      weakenedGallaiRamseyNumber t (s - 1) (completeBipartiteGraph (Fin 2) (Fin n)) := by
  rw [weakenedGallaiRamseyNumber_le_iff (by omega), isWeakenedGallaiRamsey_top_iff]
  intro C hC
  have hR := isWeakenedGallaiRamsey_top_iff.mp
    (isWeakenedGallaiRamsey_top_weakenedGallaiRamseyNumber t (by omega : 1 ≤ s - 1)
      (completeBipartiteGraph (Fin 2) (Fin n)))
  obtain ⟨f, hf⟩ := hR C hC
  obtain ⟨S, hScard, hSmem⟩ := TopEdgeLabeling.usesAtMostColors_iff.mp hf
  let f' : Copy (bookGraph n) (⊤ : SimpleGraph _) :=
    ⟨⟨f, fun {u v} huv ↦ f.injective.ne ((bookGraph n).ne_of_adj huv)⟩, f.injective⟩
  have h01 : f (.inl 0) ≠ f (.inl 1) := f.injective.ne (by simp)
  let c : Fin t := C.get (f (.inl 0)) (f (.inl 1)) h01
  refine ⟨f', TopEdgeLabeling.usesAtMostColors_iff.mpr ⟨insert c S, ?_, fun u v huv ↦ ?_⟩⟩
  · exact (Finset.card_insert_le c S).trans (by omega)
  · rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂
    · have hi : i₁ ≠ i₂ := bookGraph_adj_inl.mp huv
      rcases eq_zero_or_one_fin_two i₁ with rfl | rfl <;>
        rcases eq_zero_or_one_fin_two i₂ with rfl | rfl
      · exact absurd rfl hi
      · exact Finset.mem_insert_self c S
      · change C.get (f (.inl 1)) (f (.inl 0)) _ ∈ insert c S
        rw [EdgeLabeling.get_comm]
        exact Finset.mem_insert_self c S
      · exact absurd rfl hi
    · exact Finset.mem_insert_of_mem (hSmem (.inl i₁) (.inr j₂) (by simp))
    · exact Finset.mem_insert_of_mem (hSmem (.inr j₁) (.inl i₂) (by simp))
    · exact False.elim (bookGraph_adj_inr.mp huv)

/-! ### 2. Repaired Book-Extension Bounds -/

private lemma weakenedGallaiRamseyNumber_bookGraph_succ_le_of_le_of_lt {t s n q : ℕ}
    (hs : 1 ≤ s) (hle : weakenedGallaiRamseyNumber t s (bookGraph n) ≤ q) (hlt : n + 2 < q) :
    weakenedGallaiRamseyNumber t (s + 1) (bookGraph (n + 1)) ≤ q := by
  rw [weakenedGallaiRamseyNumber_le_iff (by omega), isWeakenedGallaiRamsey_top_iff]
  intro C hC
  have hR := isWeakenedGallaiRamsey_top_iff.mp ((weakenedGallaiRamseyNumber_le_iff hs).mp hle)
  obtain ⟨f, hf⟩ := hR C hC
  obtain ⟨S, hScard, hSmem⟩ := TopEdgeLabeling.usesAtMostColors_iff.mp hf
  have hcard :
      (Finset.univ.image f : Finset (Fin q)).card < (Finset.univ : Finset (Fin q)).card := by
    calc (Finset.univ.image f : Finset (Fin q)).card
        ≤ (Finset.univ : Finset (Fin 2 ⊕ Fin n)).card := Finset.card_image_le
      _ = n + 2 := by simp [Fintype.card_sum, add_comm]
      _ < q := hlt
      _ = (Finset.univ : Finset (Fin q)).card := (Finset.card_fin q).symm
  have hss : Finset.univ.image f ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun h ↦ by rw [h] at hcard; exact lt_irrefl _ hcard⟩
  obtain ⟨z, -, hz_nmem⟩ := Finset.exists_of_ssubset hss
  have hz : ∀ w : Fin 2 ⊕ Fin n, f w ≠ z := fun w hw ↦
    hz_nmem (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, hw⟩)
  let g : Fin 2 ⊕ Fin (n + 1) → Fin q
    | .inl i => f (.inl i)
    | .inr j => if h : j.1 < n then f (.inr ⟨j.1, h⟩) else z
  have hg_inj : Function.Injective g := by
    rintro (i₁ | j₁) (i₂ | j₂) hEq
    · exact congrArg Sum.inl (Sum.inl.inj (f.injective hEq))
    · dsimp [g] at hEq
      split_ifs at hEq with h2
      · exact absurd (f.injective hEq) (by simp)
      · exact False.elim (hz (.inl i₁) hEq)
    · dsimp [g] at hEq
      split_ifs at hEq with h1
      · exact absurd (f.injective hEq) (by simp)
      · exact False.elim (hz (.inl i₂) hEq.symm)
    · by_cases h1 : j₁.1 < n <;> by_cases h2 : j₂.1 < n
      · simp only [g, h1, h2, ↓reduceDIte] at hEq
        have hval : (⟨j₁.1, h1⟩ : Fin n) = ⟨j₂.1, h2⟩ := Sum.inr.inj (f.injective hEq)
        exact congrArg Sum.inr (Fin.ext (congrArg (Fin.val (n := n)) hval))
      · simp only [g, h1, h2, ↓reduceDIte] at hEq
        exact False.elim (hz (.inr ⟨j₁.1, h1⟩) hEq)
      · simp only [g, h1, h2, ↓reduceDIte] at hEq
        exact False.elim (hz (.inr ⟨j₂.1, h2⟩) hEq.symm)
      · exact congrArg Sum.inr (Fin.ext (by omega))
  let f' : Copy (bookGraph (n + 1)) (⊤ : SimpleGraph (Fin q)) :=
    ⟨⟨g, fun {u v} huv ↦ hg_inj.ne ((bookGraph (n + 1)).ne_of_adj huv)⟩, hg_inj⟩
  let x : Fin q := f (.inl 0)
  let y : Fin q := f (.inl 1)
  have hxy : x ≠ y := f.injective.ne (by simp)
  have hxz : x ≠ z := hz (.inl 0)
  have hyz : y ≠ z := hz (.inl 1)
  have hcxy : C.get x y hxy ∈ S := hSmem (.inl 0) (.inl 1) (bookGraph_adj_inl.mpr (by decide))
  let S' : Finset (Fin t) := insert (C.get x z hxz) (insert (C.get y z hyz) S)
  have hS'card : S'.card ≤ s + 1 := by
    rcases TopEdgeLabeling.isGallaiColoring_iff.mp hC hxy hyz hxz.symm with e1 | e2 | e3
    · dsimp [S']
      rw [← e1, Finset.insert_eq_of_mem hcxy]
      exact (Finset.card_insert_le _ _).trans (by omega)
    · have e2' : C.get x z hxz = C.get y z hyz := by rw [EdgeLabeling.get_comm]; exact e2.symm
      dsimp [S']
      rw [e2', Finset.insert_idem]
      exact (Finset.card_insert_le _ _).trans (by omega)
    · have e3' : C.get x z hxz = C.get x y hxy := by rw [EdgeLabeling.get_comm]; exact e3
      dsimp [S']
      rw [e3', Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hcxy)]
      exact (Finset.card_insert_le _ _).trans (by omega)
  refine ⟨f', TopEdgeLabeling.usesAtMostColors_iff.mpr ⟨S', hS'card, fun u v huv ↦ ?_⟩⟩
  have hmem_inl_inr : ∀ (i : Fin 2) (j : Fin (n + 1)) (h : f' (.inl i) ≠ f' (.inr j)),
      C.get (f' (.inl i)) (f' (.inr j)) h ∈ S' := by
    intro i j h
    change C.get (f (.inl i)) (g (.inr j)) _ ∈ S'
    dsimp [g]
    split_ifs with hj
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (hSmem (.inl i) (.inr ⟨j.1, hj⟩) (bookGraph_adj_inl_inr i _)))
    · rcases eq_zero_or_one_fin_two i with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂
  · have hi : i₁ ≠ i₂ := bookGraph_adj_inl.mp huv
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (hSmem (.inl i₁) (.inl i₂) (bookGraph_adj_inl.mpr hi)))
  · exact hmem_inl_inr i₁ j₂ (f'.toHom.map_adj huv)
  · have h' : f' (.inl i₂) ≠ f' (.inr j₁) := (f'.toHom.map_adj huv).symm
    rw [EdgeLabeling.get_comm]
    exact hmem_inl_inr i₂ j₁ h'
  · exact False.elim (bookGraph_adj_inr.mp huv)

/-- Repaired book-extension bound: whenever `1 ≤ s` and `n + 2 < gr^t_s(B_n)`, extending any
`B_n`-copy in `K_{gr^t_s(B_n)}` by an outside vertex yields `gr^t_{s + 1}(B_{n + 1}) ≤ gr^t_s(B_n)`.
-/
theorem weakenedGallaiRamseyNumber_bookGraph_succ_le_of_lt (t s n : ℕ) (hs : 1 ≤ s)
    (hlt : n + 2 < weakenedGallaiRamseyNumber t s (bookGraph n)) :
    weakenedGallaiRamseyNumber t (s + 1) (bookGraph (n + 1)) ≤
      weakenedGallaiRamseyNumber t s (bookGraph n) :=
  weakenedGallaiRamseyNumber_bookGraph_succ_le_of_le_of_lt hs le_rfl hlt

/-- Unconditional repaired book-extension bound: for every `t`, `1 ≤ s`, and `n`,
`gr^t_{s + 1}(B_{n + 1}) ≤ max (n + 3) (gr^t_s(B_n))`. -/
theorem weakenedGallaiRamseyNumber_bookGraph_succ_le_max (t s n : ℕ) (hs : 1 ≤ s) :
    weakenedGallaiRamseyNumber t (s + 1) (bookGraph (n + 1)) ≤
      max (n + 3) (weakenedGallaiRamseyNumber t s (bookGraph n)) :=
  weakenedGallaiRamseyNumber_bookGraph_succ_le_of_le_of_lt hs (le_max_right _ _)
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))

/-! ### 3. Exact Value `gr^t_2(B_2) = 4` and Counterexample at `(t, s, n) = (4, 2, 2)` -/

private def copyBookTwo {V : Type*} (a b c d : V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Copy (bookGraph 2) (⊤ : SimpleGraph V) where
  toHom :=
    { toFun := fun
        | .inl 0 => a
        | .inl 1 => b
        | .inr 0 => c
        | .inr 1 => d
      map_rel' := by
        intro u v h
        rcases u with i | j <;> rcases v with i' | j'
        · rcases eq_zero_or_one_fin_two i with rfl | rfl <;>
            rcases eq_zero_or_one_fin_two i' with rfl | rfl
          · exact False.elim (h rfl)
          · exact hab
          · exact hab.symm
          · exact False.elim (h rfl)
        · rcases eq_zero_or_one_fin_two i with rfl | rfl <;>
            rcases eq_zero_or_one_fin_two j' with rfl | rfl
          exacts [hac, had, hbc, hbd]
        · rcases eq_zero_or_one_fin_two j with rfl | rfl <;>
            rcases eq_zero_or_one_fin_two i' with rfl | rfl
          exacts [hac.symm, hbc.symm, had.symm, hbd.symm]
        · exact False.elim (bookGraph_adj_inr.mp h) }
  injective' u v h := by
    rcases u with i | j <;> rcases v with i' | j'
    · rcases eq_zero_or_one_fin_two i with rfl | rfl <;>
        rcases eq_zero_or_one_fin_two i' with rfl | rfl
      exacts [rfl, absurd h hab, absurd h.symm hab, rfl]
    · rcases eq_zero_or_one_fin_two i with rfl | rfl <;>
        rcases eq_zero_or_one_fin_two j' with rfl | rfl
      exacts [absurd h hac, absurd h had, absurd h hbc, absurd h hbd]
    · rcases eq_zero_or_one_fin_two j with rfl | rfl <;>
        rcases eq_zero_or_one_fin_two i' with rfl | rfl
      exacts [absurd h.symm hac, absurd h.symm hbc, absurd h.symm had, absurd h.symm hbd]
    · rcases eq_zero_or_one_fin_two j with rfl | rfl <;>
        rcases eq_zero_or_one_fin_two j' with rfl | rfl
      exacts [rfl, absurd h hcd, absurd h.symm hcd, rfl]

private lemma copyBookTwo_usesAtMostColors {V κ : Type*} [DecidableEq κ]
    {C : TopEdgeLabeling V κ} {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {c₁ c₂ : κ}
    (h_ab : C.get a b hab ∈ ({c₁, c₂} : Finset κ))
    (h_ac : C.get a c hac ∈ ({c₁, c₂} : Finset κ))
    (h_ad : C.get a d had ∈ ({c₁, c₂} : Finset κ))
    (h_bc : C.get b c hbc ∈ ({c₁, c₂} : Finset κ))
    (h_bd : C.get b d hbd ∈ ({c₁, c₂} : Finset κ)) :
    C.UsesAtMostColors (copyBookTwo a b c d hab hac had hbc hbd hcd) 2 := by
  refine TopEdgeLabeling.usesAtMostColors_iff.mpr ⟨{c₁, c₂}, Finset.card_le_two, fun u v huv ↦ ?_⟩
  rcases u with i | j <;> rcases v with i' | j'
  · rcases eq_zero_or_one_fin_two i with rfl | rfl <;>
      rcases eq_zero_or_one_fin_two i' with rfl | rfl
    · exact False.elim (huv rfl)
    · exact h_ab
    · rw [EdgeLabeling.get_comm]
      exact h_ab
    · exact False.elim (huv rfl)
  · rcases eq_zero_or_one_fin_two i with rfl | rfl <;>
      rcases eq_zero_or_one_fin_two j' with rfl | rfl
    exacts [h_ac, h_ad, h_bc, h_bd]
  · rcases eq_zero_or_one_fin_two j with rfl | rfl <;>
      rcases eq_zero_or_one_fin_two i' with rfl | rfl
    · rw [EdgeLabeling.get_comm]; exact h_ac
    · rw [EdgeLabeling.get_comm]; exact h_bc
    · rw [EdgeLabeling.get_comm]; exact h_ad
    · rw [EdgeLabeling.get_comm]; exact h_bd
  · exact False.elim (bookGraph_adj_inr.mp huv)

private lemma bookTwo_of_fiber_one_three {t : ℕ} {C : TopEdgeLabeling (Fin 4) (Fin t)}
    (hC : C.IsGallaiColoring) {block : Fin 4 → Fin 2} {c_base : Fin t}
    (hcross : ∀ {u v : Fin 4} (h : u ≠ v), block u ≠ block v → C.get u v h = c_base)
    {i j : Fin 2} (hij : i ≠ j)
    (hi : (blockFiber block i).card = 1) (hj : (blockFiber block j).card = 3) :
    ∃ f : Copy (bookGraph 2) (⊤ : SimpleGraph (Fin 4)), C.UsesAtMostColors f 2 := by
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hi
  have hx_blk : block x = i := mem_blockFiber.mp (hx_eq ▸ Finset.mem_singleton_self x)
  obtain ⟨y₀, y₁, y₂, h01, h02, h12, hy_eq⟩ := Finset.card_eq_three.mp hj
  have hy0_blk : block y₀ = j :=
    mem_blockFiber.mp (hy_eq ▸ Finset.mem_insert_self y₀ _)
  have hy1_blk : block y₁ = j :=
    mem_blockFiber.mp (hy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self y₁ _))
  have hy2_blk : block y₂ = j :=
    mem_blockFiber.mp (hy_eq ▸
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂)))
  have hxy0 : x ≠ y₀ := fun h ↦ hij (hx_blk.symm.trans ((congrArg block h).trans hy0_blk))
  have hxy1 : x ≠ y₁ := fun h ↦ hij (hx_blk.symm.trans ((congrArg block h).trans hy1_blk))
  have hxy2 : x ≠ y₂ := fun h ↦ hij (hx_blk.symm.trans ((congrArg block h).trans hy2_blk))
  have hbx0 : block x ≠ block y₀ := by rw [hx_blk, hy0_blk]; exact hij
  have hbx1 : block x ≠ block y₁ := by rw [hx_blk, hy1_blk]; exact hij
  have hbx2 : block x ≠ block y₂ := by rw [hx_blk, hy2_blk]; exact hij
  have hc0 : C.get x y₀ hxy0 = c_base := hcross hxy0 hbx0
  have hc1 : C.get x y₁ hxy1 = c_base := hcross hxy1 hbx1
  have hc2 : C.get x y₂ hxy2 = c_base := hcross hxy2 hbx2
  rcases TopEdgeLabeling.isGallaiColoring_iff.mp hC h01 h12 h02.symm with e1 | e2 | e3
  · refine ⟨copyBookTwo x y₁ y₀ y₂ hxy1 hxy0 hxy2 h01.symm h12 h02,
      copyBookTwo_usesAtMostColors hxy1 hxy0 hxy2 h01.symm h12 h02 (c₁ := c_base)
        (c₂ := C.get y₀ y₁ h01) ?_ ?_ ?_ ?_ ?_⟩
    · rw [hc1]; exact Finset.mem_insert_self _ _
    · rw [hc0]; exact Finset.mem_insert_self _ _
    · rw [hc2]; exact Finset.mem_insert_self _ _
    · rw [EdgeLabeling.get_comm (C := C) y₀ y₁]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rw [← e1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · refine ⟨copyBookTwo x y₂ y₀ y₁ hxy2 hxy0 hxy1 h02.symm h12.symm h01,
      copyBookTwo_usesAtMostColors hxy2 hxy0 hxy1 h02.symm h12.symm h01 (c₁ := c_base)
        (c₂ := C.get y₁ y₂ h12) ?_ ?_ ?_ ?_ ?_⟩
    · rw [hc2]; exact Finset.mem_insert_self _ _
    · rw [hc0]; exact Finset.mem_insert_self _ _
    · rw [hc1]; exact Finset.mem_insert_self _ _
    · rw [← e2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rw [EdgeLabeling.get_comm (C := C) y₁ y₂]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · refine ⟨copyBookTwo x y₀ y₁ y₂ hxy0 hxy1 hxy2 h01 h02 h12,
      copyBookTwo_usesAtMostColors hxy0 hxy1 hxy2 h01 h02 h12 (c₁ := c_base)
        (c₂ := C.get y₀ y₁ h01) ?_ ?_ ?_ ?_ ?_⟩
    · rw [hc0]; exact Finset.mem_insert_self _ _
    · rw [hc1]; exact Finset.mem_insert_self _ _
    · rw [hc2]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rw [EdgeLabeling.get_comm (C := C) y₂ y₀, e3]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- Exact evaluation `gr^t_2(B_2) = 4` for every palette size `1 ≤ t`. -/
theorem weakenedGallaiRamseyNumber_bookGraph_two_eq_four (t : ℕ) (ht : 1 ≤ t) :
    weakenedGallaiRamseyNumber t 2 (bookGraph 2) = 4 := by
  apply le_antisymm
  · rw [weakenedGallaiRamseyNumber_le_iff (by decide), isWeakenedGallaiRamsey_top_iff]
    intro C hC
    obtain ⟨k, block, c₀, c₁, B, hmin⟩ :=
      TopEdgeLabeling.IsGallaiColoring.exists_isMinimalIndexedGallaiPartition hC (by decide)
    have hP := hmin.isIndexedGallaiPartition
    have hk_le : k ≤ 4 := by
      simpa using Fintype.card_le_of_surjective block hP.surjective
    have hk_cases : k = 2 ∨ k = 4 := by
      have hk2 := hP.two_le
      have hk3 := hmin.card_ne_three
      omega
    rcases hk_cases with rfl | rfl
    · let c_base : Fin t := if B.get 0 1 (by decide) = 0 then c₀ else c₁
      have hcross : ∀ {u v : Fin 4} (h : u ≠ v), block u ≠ block v → C.get u v h = c_base := by
        intro u v huv hb
        rw [hP.get_eq huv hb]
        have hB01 : B.get (block u) (block v) hb = B.get 0 1 (by decide) := by
          rcases eq_zero_or_one_fin_two (block u) with hBu | hBu <;>
            rcases eq_zero_or_one_fin_two (block v) with hBv | hBv
          · exact absurd (hBu.trans hBv.symm) hb
          · exact top_get_congr B hb (by decide) hBu hBv
          · exact (top_get_congr B hb (by decide) hBu hBv).trans
              (EdgeLabeling.get_comm (C := B) 0 1 (by decide))
          · exact absurd (hBu.trans hBv.symm) hb
        rw [hB01]
      have hsum : (blockFiber block 0).card + (blockFiber block 1).card = 4 := by
        simpa [Fin.sum_univ_two] using sum_card_blockFiber_eq block
      have hpos0 : 1 ≤ (blockFiber block 0).card :=
        Finset.card_pos.mpr (hP.blockFiber_nonempty 0)
      have hpos1 : 1 ≤ (blockFiber block 1).card :=
        Finset.card_pos.mpr (hP.blockFiber_nonempty 1)
      rcases (by omega :
          ((blockFiber block 0).card = 2 ∧ (blockFiber block 1).card = 2) ∨
          ((blockFiber block 0).card = 1 ∧ (blockFiber block 1).card = 3) ∨
          ((blockFiber block 0).card = 3 ∧ (blockFiber block 1).card = 1)) with
        ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩
      · obtain ⟨a, b, hab, h1_eq⟩ := Finset.card_eq_two.mp hc1
        obtain ⟨c, d, hcd, h0_eq⟩ := Finset.card_eq_two.mp hc0
        have ha1 : block a = 1 := mem_blockFiber.mp (h1_eq ▸ Finset.mem_insert_self a _)
        have hb1 : block b = 1 :=
          mem_blockFiber.mp (h1_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        have hc0' : block c = 0 := mem_blockFiber.mp (h0_eq ▸ Finset.mem_insert_self c _)
        have hd0' : block d = 0 :=
          mem_blockFiber.mp (h0_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d))
        have hac : a ≠ c := fun h ↦ by rw [h, hc0'] at ha1; exact absurd ha1 (by decide)
        have had : a ≠ d := fun h ↦ by rw [h, hd0'] at ha1; exact absurd ha1 (by decide)
        have hbc : b ≠ c := fun h ↦ by rw [h, hc0'] at hb1; exact absurd hb1 (by decide)
        have hbd : b ≠ d := fun h ↦ by rw [h, hd0'] at hb1; exact absurd hb1 (by decide)
        refine ⟨copyBookTwo a b c d hab hac had hbc hbd hcd,
          copyBookTwo_usesAtMostColors hab hac had hbc hbd hcd (c₁ := c_base)
            (c₂ := C.get a b hab) ?_ ?_ ?_ ?_ ?_⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · rw [hcross hac (by rw [ha1, hc0']; decide)]; exact Finset.mem_insert_self _ _
        · rw [hcross had (by rw [ha1, hd0']; decide)]; exact Finset.mem_insert_self _ _
        · rw [hcross hbc (by rw [hb1, hc0']; decide)]; exact Finset.mem_insert_self _ _
        · rw [hcross hbd (by rw [hb1, hd0']; decide)]; exact Finset.mem_insert_self _ _
      · exact bookTwo_of_fiber_one_three hC hcross (by decide : (0 : Fin 2) ≠ 1) hc0 hc1
      · exact bookTwo_of_fiber_one_three hC hcross (by decide : (1 : Fin 2) ≠ 0) hc1 hc0
    · have hinj : Function.Injective block :=
        ((Fintype.bijective_iff_surjective_and_card block).mpr ⟨hP.surjective, rfl⟩).1
      have hmem : ∀ {u v : Fin 4} (h : u ≠ v), C.get u v h ∈ ({c₀, c₁} : Finset (Fin t)) := by
        intro u v huv
        rw [hP.get_eq huv (hinj.ne huv)]
        split_ifs
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      refine ⟨copyBookTwo 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide),
        copyBookTwo_usesAtMostColors (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (c₁ := c₀) (c₂ := c₁) (hmem _) (hmem _) (hmem _) (hmem _) (hmem _)⟩
  · simpa [Fintype.card_sum] using
      card_le_weakenedGallaiRamseyNumber ht (by decide : 1 ≤ 2) (bookGraph 2)

/-- Vertex-cardinality lower bound `5 ≤ gr^4_3(B_3)`. -/
theorem five_le_weakenedGallaiRamseyNumber_four_three_bookGraph_three :
    5 ≤ weakenedGallaiRamseyNumber 4 3 (bookGraph 3) := by
  simpa [Fintype.card_sum] using
    card_le_weakenedGallaiRamseyNumber (t := 4) (s := 3) (by decide) (by decide) (bookGraph 3)

/-- Explicit counterexample to the unguarded inequality `gr^t_{s + 1}(B_{n + 1}) ≤ gr^t_s(B_n)`
at `(t, s, n) = (4, 2, 2)`, satisfying `1 ≤ s < t`, `1 ≤ s + 1 < t`, and `2 ≤ n`. -/
theorem exists_lt_weakenedGallaiRamseyNumber_bookGraph_succ :
    weakenedGallaiRamseyNumber 4 2 (bookGraph 2) <
      weakenedGallaiRamseyNumber 4 3 (bookGraph 3) := by
  rw [weakenedGallaiRamseyNumber_bookGraph_two_eq_four 4 (by decide)]
  exact Nat.lt_of_lt_of_le (by decide) five_le_weakenedGallaiRamseyNumber_four_three_bookGraph_three

/-- Negation of the unguarded universal claim `gr^t_{s + 1}(B_{n + 1}) ≤ gr^t_s(B_n)` under the
standing assumptions `1 ≤ s`, `s + 1 < t`, and `2 ≤ n`. -/
theorem not_forall_weakenedGallaiRamseyNumber_bookGraph_succ_le :
    ¬ ∀ t s n : ℕ, 1 ≤ s → s + 1 < t → 2 ≤ n →
      weakenedGallaiRamseyNumber t (s + 1) (bookGraph (n + 1)) ≤
        weakenedGallaiRamseyNumber t s (bookGraph n) :=
  fun h ↦ absurd (h 4 2 2 (by decide) (by decide) (by decide))
    exists_lt_weakenedGallaiRamseyNumber_bookGraph_succ.not_ge

end Papers.arxiv_2608_12673
