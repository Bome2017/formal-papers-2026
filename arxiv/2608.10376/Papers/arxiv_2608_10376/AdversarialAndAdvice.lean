module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaqiao Li, Ali Mohammad Lavasani, Denis
   Pankratov, "Online Interval Selection on a Simple Chain", arXiv:2608.10376,
   https://arxiv.org/abs/2608.10376, DOI: https://doi.org/10.1016/j.tcs.2026.116195. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2608_10376.Defs
public import Papers.arxiv_2608_10376.OnlineModel
public import Papers.arxiv_2608_10376.PairGapConstruction

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Advice Complexity Lower Bound (`arXiv:2608.10376`)

Formalizes the advice-complexity analysis of Section 3 (`thm:advice_lb`, `arxivmain.tex:460-470`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Disproves the literal `n / 4` lower bound at `n ∈ {1, 2, 4}` using `basicGreedyOnlineAlg`
  (`basicGreedyOnlineAlg_solves_zero_advice_one`, `_two`, `_four`, `advice_lb_literal_false`).
- Proves the sharp repaired lower bound `k - 1 = (n - 5) / 4` bits of advice for every
  `n = 4 * k + 1` with `k ≥ 1` (`advice_lb_repaired`, `advice_lb_repaired_real`), matching the
  construction in `arxivmain.tex:467-470`.

## Main declarations

- `basicGreedyOnlineAlg_solves_zero_advice_one`, `basicGreedyOnlineAlg_solves_zero_advice_two`,
  `basicGreedyOnlineAlg_solves_zero_advice_four`: optimal `0`-advice solutions for `n ∈ {1, 2, 4}`.
- `advice_lb_literal_false`: refutation of the literal `b ≥ n / 4` inequality.
- `advice_lb_repaired`, `advice_lb_repaired_real`: sharp repaired lower bound `k - 1` for
  `n = 4 * k + 1`.

## Source correspondence

- `arxivmain.tex:460-470` (`thm:advice_lb`): `advice_lb_literal_false`, `advice_lb_repaired`,
  `advice_lb_repaired_real`.

## Formalization notes

- Theorem 11 (`thm:advice_lb`, `arxivmain.tex:460-470`): the literal statement claims advice
  complexity at least `n / 4`, which fails for `n ∈ {1, 2, 4}` (`advice_lb_literal_false`); the
  proof construction yields the sharp lower bound `k - 1 = (n - 5) / 4` for `n = 4 * k + 1`
  (`advice_lb_repaired`).
-/

public section

namespace Papers.arxiv_2608_10376

open SimpleGraph

section AdviceComplexity

/-! ### Advice Complexity Disproof and Sharp Repair (`thm:advice_lb`) -/

private def idxPrefI (k : ℕ) (m : Fin k) : Fin (pairPrefix k).length :=
  ⟨2 * m.val, by rw [pairPrefix_length]; omega⟩

private def idxPrefJ (k : ℕ) (m : Fin k) : Fin (pairPrefix k).length :=
  ⟨2 * m.val + 1, by rw [pairPrefix_length]; omega⟩

private lemma pathGreedyFinset_isIndepSet (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    (pathGraph m).IsIndepSet (pathGreedyFinset σ : Set (Fin m)) := by
  have hl := isSimpleChain_canonicalSimpleChain m
  have hind := basicGreedyList_isIndepSet
    (fun i ↦ unitIntervalAt (canonicalSimpleChain m i)) (List.ofFn σ)
  rw [← basicGreedyFinset_def, hl.basicGreedyFinset_eq_pathGreedy σ,
    hl.intervalConflictGraph_eq_pathGraph] at hind
  exact hind

private lemma subset_pathGreedyStep (m : ℕ) (S : Finset (Fin m)) (x : Fin m) :
    S ⊆ pathGreedyStep m S x := by
  rw [pathGreedyStep_def]; split_ifs
  · exact Finset.Subset.rfl
  · exact Finset.subset_insert x S
private lemma subset_foldl_pathGreedyStep (m : ℕ) (π : List (Fin m)) (init : Finset (Fin m)) :
    init ⊆ π.foldl (pathGreedyStep m) init := by
  induction π generalizing init with
  | nil => exact Finset.Subset.rfl
  | cons y ys ih =>
    rw [List.foldl_cons]; exact Finset.Subset.trans (subset_pathGreedyStep m init y) (ih _)

private lemma mem_or_adj_foldl_pathGreedyStep (m : ℕ) (π : List (Fin m))
    (init : Finset (Fin m)) {v : Fin m} (hv : v ∈ π) :
    v ∈ π.foldl (pathGreedyStep m) init ∨
      ∃ j ∈ π.foldl (pathGreedyStep m) init,
        j = v ∨ j.val + 1 = v.val ∨ v.val + 1 = j.val := by
  induction π generalizing init with
  | nil => simp at hv
  | cons y ys ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hv with rfl | hys
    · rw [pathGreedyStep_def]
      by_cases hc : ∃ j ∈ init, j = v ∨ j.val + 1 = v.val ∨ v.val + 1 = j.val
      · simp only [hc, ↓reduceIte]; rcases hc with ⟨j, hj, hrel⟩
        exact Or.inr ⟨j, subset_foldl_pathGreedyStep m ys init hj, hrel⟩
      · simp only [hc, ↓reduceIte]
        exact Or.inl
          (subset_foldl_pathGreedyStep m ys (insert v init) (Finset.mem_insert_self v init))
    · exact ih (pathGreedyStep m init y) hys

private lemma pathGreedyFinset_isMaximal (m : ℕ) (σ : Equiv.Perm (Fin m)) (v : Fin m) :
    v ∈ pathGreedyFinset σ ∨ ∃ j ∈ pathGreedyFinset σ, (pathGraph m).Adj v j := by
  have hv : v ∈ List.ofFn σ := List.mem_ofFn.mpr ⟨σ.symm v, σ.apply_symm_apply v⟩
  rw [pathGreedyFinset_def, pathGreedyList_def]
  rcases mem_or_adj_foldl_pathGreedyStep m (List.ofFn σ) ∅ hv with h | ⟨j, hj, rfl | h1 | h2⟩
  · exact Or.inl h
  · exact Or.inl hj
  · exact Or.inr ⟨j, hj, by rw [pathGraph_adj]; exact Or.inr h1⟩
  · exact Or.inr ⟨j, hj, by rw [pathGraph_adj]; exact Or.inl h2⟩

private lemma basicGreedyOnlineAlg_card_eq_pathGreedy (n : ℕ) {xs : List RealInterval}
    (hlen : xs.length = n) (hchain : IsUnitSimpleChainList xs) :
    ∃ σ : Equiv.Perm (Fin n),
      (basicGreedyOnlineAlg.select xs).card = (pathGreedyFinset σ).card := by
  rw [isUnitSimpleChainList_def] at hchain
  obtain ⟨l, σ₀, hl, hxs⟩ := hchain
  let e : Fin xs.length ≃ Fin n := finCongr hlen
  let I : Fin n → RealInterval := fun i ↦ unitIntervalAt ((l ∘ e.symm) i)
  let σ : Equiv.Perm (Fin n) := e.symm.trans (σ₀.trans e)
  have hxs_eq : xs = List.ofFn fun t : Fin n ↦ I (σ t) := by
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
    simpa [I, σ, e, Fin.getElem_fin] using hxs ⟨i, by omega⟩
  have hsc : IsSimpleChain (l ∘ e.symm) :=
    ⟨fun i j hij ↦ hl.strictMono hij, fun i hi ↦ hl.adj_overlap i (by omega),
      fun i j hij ↦ hl.nonadj_disjoint (e.symm i) (e.symm j) hij⟩
  refine ⟨σ, ?_⟩
  rw [hxs_eq, basicGreedyOnlineAlg_select_card I σ, hsc.basicGreedyFinset_eq_pathGreedy σ]

/-- `basicGreedyOnlineAlg` solves `1`-interval simple chains optimally with `0` advice bits. -/
theorem basicGreedyOnlineAlg_solves_zero_advice_one :
    SolvesOptWithAdvice 1 0 (fun _ ↦ basicGreedyOnlineAlg) := by
  rw [solvesOptWithAdvice_def]; intro xs hlen hchain
  refine ⟨fun i ↦ Fin.elim0 i, ?_⟩
  obtain ⟨σ, hcard⟩ := basicGreedyOnlineAlg_card_eq_pathGreedy 1 hlen hchain
  rw [hcard, pathGraph_indepNum]
  have hle := pathGraph_isIndepSet_card_le (pathGreedyFinset_isIndepSet 1 σ)
  rcases pathGreedyFinset_isMaximal 1 σ ⟨0, by omega⟩ with h0 | ⟨j, _, hadj⟩
  · have hge : 1 ≤ (pathGreedyFinset σ).card := Finset.card_pos.mpr ⟨⟨0, by omega⟩, h0⟩; omega
  · rw [pathGraph_adj] at hadj; omega

/-- `basicGreedyOnlineAlg` solves `2`-interval simple chains optimally with `0` advice bits. -/
theorem basicGreedyOnlineAlg_solves_zero_advice_two :
    SolvesOptWithAdvice 2 0 (fun _ ↦ basicGreedyOnlineAlg) := by
  rw [solvesOptWithAdvice_def]; intro xs hlen hchain
  refine ⟨fun i ↦ Fin.elim0 i, ?_⟩
  obtain ⟨σ, hcard⟩ := basicGreedyOnlineAlg_card_eq_pathGreedy 2 hlen hchain
  rw [hcard, pathGraph_indepNum]
  have hle := pathGraph_isIndepSet_card_le (pathGreedyFinset_isIndepSet 2 σ)
  have hne : (pathGreedyFinset σ).Nonempty := by
    rcases pathGreedyFinset_isMaximal 2 σ ⟨0, by omega⟩ with h0 | ⟨j, hj, _⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
    · exact ⟨j, hj⟩
  have hge : 1 ≤ (pathGreedyFinset σ).card := Finset.card_pos.mpr hne; omega

/-- `basicGreedyOnlineAlg` solves `4`-interval simple chains optimally with `0` advice bits. -/
theorem basicGreedyOnlineAlg_solves_zero_advice_four :
    SolvesOptWithAdvice 4 0 (fun _ ↦ basicGreedyOnlineAlg) := by
  rw [solvesOptWithAdvice_def]; intro xs hlen hchain
  refine ⟨fun i ↦ Fin.elim0 i, ?_⟩
  obtain ⟨σ, hcard⟩ := basicGreedyOnlineAlg_card_eq_pathGreedy 4 hlen hchain
  rw [hcard, pathGraph_indepNum]
  have hle := pathGraph_isIndepSet_card_le (pathGreedyFinset_isIndepSet 4 σ)
  have hge : 2 ≤ (pathGreedyFinset σ).card := by
    by_contra hlt
    rcases (by omega : (pathGreedyFinset σ).card = 0 ∨ (pathGreedyFinset σ).card = 1) with
      h0 | h1
    · rw [Finset.card_eq_zero] at h0
      rcases pathGreedyFinset_isMaximal 4 σ ⟨0, by omega⟩ with hm | ⟨j, hj, _⟩
      · simp [h0] at hm
      · simp [h0] at hj
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
      let v : Fin 4 := ⟨(u.val + 2) % 4, by omega⟩
      rcases pathGreedyFinset_isMaximal 4 σ v with hv | ⟨j, hj, hadj⟩
      · rw [hu, Finset.mem_singleton] at hv
        have := congrArg Fin.val hv; simp only [v] at this; omega
      · rw [hu, Finset.mem_singleton] at hj; subst hj
        rw [pathGraph_adj] at hadj; simp only [v] at hadj; omega
  omega

/-- Refutation of the literal statement of Theorem 11 (`thm:advice_lb`, `arxivmain.tex:460-470`):
the claimed lower bound `(b : ℝ) ≥ (n : ℝ) / 4` is false (refuted at `n = 1, 2, 4` by
`basicGreedyOnlineAlg` with `0` bits of advice). -/
theorem advice_lb_literal_false :
    ¬ (∀ (n b : ℕ) (𝒜 : (Fin b → Bool) → OnlineRevokingAlg),
      SolvesOptWithAdvice n b 𝒜 → (b : ℝ) ≥ (n : ℝ) / 4) := by
  intro h
  have h4 := h 4 0 (fun _ ↦ basicGreedyOnlineAlg) basicGreedyOnlineAlg_solves_zero_advice_four
  norm_num at h4

private lemma chainStream_opt_parity (k : ℕ) (hk : 1 ≤ k) (c : Fin (k - 1) → Bool)
    (extLen : ℕ) (hlen : (chainStream k c extLen).length = 4 * k + 1)
    (A : OnlineRevokingAlg) (hopt : (A.select (chainStream k c extLen)).card = 2 * k + 1)
    (m : Fin k) :
    (∀ hm1 : 2 * m.val < (chainStream k c extLen).length,
      (⟨2 * m.val, hm1⟩ ∈ A.select (chainStream k c extLen) ↔ posI k c m.val % 2 = 0)) ∧
    (∀ hm2 : 2 * m.val + 1 < (chainStream k c extLen).length,
      (⟨2 * m.val + 1, hm2⟩ ∈ A.select (chainStream k c extLen) ↔
        (posI k c m.val + 1) % 2 = 0)) := by
  obtain ⟨l, σ, hl, hxs, hpos⟩ := chainStream_simpleChain_exists k hk c extLen
  obtain ⟨hm1, hm2, hp1, hp2⟩ := hpos m
  let xs := chainStream k c extLen
  have hlen' : xs.length = 2 * (2 * k) + 1 := by dsimp [xs]; omega
  let e : Fin xs.length ≃ Fin (2 * (2 * k) + 1) := finCongr hlen'
  let S := (A.select xs).image (fun t ↦ e (σ t))
  have hS_indep : (pathGraph (2 * (2 * k) + 1)).IsIndepSet (S : Set (Fin (2 * (2 * k) + 1))) := by
    rw [IsIndepSet]; intro u hu v hv huv
    simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv
    rcases hu with ⟨t₁, ht₁, rfl⟩; rcases hv with ⟨t₂, ht₂, rfl⟩
    have hne_t : t₁ ≠ t₂ := fun h ↦ huv (by rw [h])
    have hvalid := A.valid xs ht₁ ht₂ hne_t
    dsimp only at hvalid; rw [intervalConflictGraph_adj] at hvalid
    have hgr := hl.intervalConflictGraph_eq_pathGraph
    intro hadj
    have hadj_p : (pathGraph xs.length).Adj (σ t₁) (σ t₂) := by
      rw [pathGraph_adj] at hadj ⊢; simpa [e] using hadj
    rw [← hgr, intervalConflictGraph_adj, ← hxs t₁, ← hxs t₂] at hadj_p
    exact hvalid ⟨hne_t, hadj_p.2⟩
  have hS_card : S.card = 2 * k + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b hab ↦ σ.injective (e.injective hab))]
    exact hopt
  have huniq := pathGraph_odd_unique_maxIndepSet (2 * k) hS_indep hS_card
  have hmem_iff : ∀ t : Fin xs.length, t ∈ A.select xs ↔ (σ t).val % 2 = 0 := fun t ↦ by
    have h1 : t ∈ A.select xs ↔ e (σ t) ∈ S := by
      simp only [S, Finset.mem_image]
      exact ⟨fun h ↦ ⟨t, h, rfl⟩, fun ⟨t', ht', heq⟩ ↦ by
        have := σ.injective (e.injective heq); rwa [← this]⟩
    rw [h1, huniq (e (σ t))]; simp [e]
  refine ⟨fun hm1' ↦ ?_, fun hm2' ↦ ?_⟩
  · have heq : (⟨2 * m.val, hm1'⟩ : Fin xs.length) = ⟨2 * m.val, hm1⟩ := Fin.ext rfl
    rw [heq, hmem_iff, hp1]
  · have heq : (⟨2 * m.val + 1, hm2'⟩ : Fin xs.length) = ⟨2 * m.val + 1, hm2⟩ := Fin.ext rfl
    rw [heq, hmem_iff, hp2]

private lemma mem_select_pairPrefix_of_chainStream (A : OnlineRevokingAlg)
    {k : ℕ} {c : Fin (k - 1) → Bool} {extLen : ℕ}
    {t : Fin (chainStream k c extLen).length} (ht : t.val < (pairPrefix k).length)
    (hmem : t ∈ A.select (chainStream k c extLen)) :
    (⟨t.val, ht⟩ : Fin (pairPrefix k).length) ∈ A.select (pairPrefix k) := by
  have hcast : ∀ {l₁ l₂ : List RealInterval} (hl : l₁ = l₂) (u : Fin l₁.length),
      u ∈ A.select l₁ → Fin.cast (by rw [hl]) u ∈ A.select l₂ := by
    rintro l₁ _ rfl u hu; exact hu
  have heq : chainStream k c extLen = pairPrefix k ++ (gapSuffix k c ++ tailSuffix k extLen) := by
    rw [chainStream_def, List.append_assoc]
  refine A.mem_select_of_mem_append (gapSuffix k c ++ tailSuffix k extLen) (pairPrefix k)
    ⟨t.val, ht⟩ ?_
  have hle : (pairPrefix k).length ≤
      (pairPrefix k ++ (gapSuffix k c ++ tailSuffix k extLen)).length := by
    rw [List.length_append]; omega
  have h2 : (⟨t.val, ht⟩ : Fin (pairPrefix k).length).castLE hle =
      Fin.cast (by rw [heq]) t := Fin.ext rfl
  rw [h2]; exact hcast heq t hmem

private lemma advice_conflict_of_opp_parity {k : ℕ} (hk : 1 ≤ k) (A : OnlineRevokingAlg)
    {c₁ c₂ : Fin (k - 1) → Bool} {e₁ e₂ : ℕ}
    (hlen1 : (chainStream k c₁ e₁).length = 4 * k + 1)
    (hlen2 : (chainStream k c₂ e₂).length = 4 * k + 1)
    (hopt1 : (A.select (chainStream k c₁ e₁)).card = 2 * k + 1)
    (hopt2 : (A.select (chainStream k c₂ e₂)).card = 2 * k + 1)
    (m : Fin k) (heven1 : posI k c₁ m.val % 2 = 0) (hodd2 : posI k c₂ m.val % 2 = 1) : False := by
  have hm1 : 2 * m.val < (chainStream k c₁ e₁).length := by rw [hlen1]; omega
  have hm2 : 2 * m.val + 1 < (chainStream k c₂ e₂).length := by rw [hlen2]; omega
  have hlen_pref : 2 * m.val + 1 < (pairPrefix k).length := by rw [pairPrefix_length]; omega
  have hi_in : idxPrefI k m ∈ A.select (pairPrefix k) := by
    have := m.isLt
    have hlen_i : 2 * m.val < (pairPrefix k).length := by rw [pairPrefix_length]; omega
    change (⟨2 * m.val, hlen_i⟩ : Fin (pairPrefix k).length) ∈ _
    exact mem_select_pairPrefix_of_chainStream A (t := ⟨2 * m.val, hm1⟩) hlen_i
      ((chainStream_opt_parity k hk c₁ e₁ hlen1 A hopt1 m).1 hm1 |>.mpr heven1)
  have hj_in : idxPrefJ k m ∈ A.select (pairPrefix k) := by
    change (⟨2 * m.val + 1, hlen_pref⟩ : Fin (pairPrefix k).length) ∈ _
    exact mem_select_pairPrefix_of_chainStream A (t := ⟨2 * m.val + 1, hm2⟩) hlen_pref
      ((chainStream_opt_parity k hk c₂ e₂ hlen2 A hopt2 m).2 hm2 |>.mpr (by omega))
  have hne : idxPrefI k m ≠ idxPrefJ k m := fun h ↦ by
    have := congrArg Fin.val h; simp [idxPrefI, idxPrefJ] at this
  have h1 : (pairPrefix k)[(idxPrefI k m).val]'(idxPrefI k m).isLt = pairI m.val :=
    pairPrefix_getElem_even k m.val m.isLt
  have h2 : (pairPrefix k)[(idxPrefJ k m).val]'(idxPrefJ k m).isLt = pairJ m.val :=
    pairPrefix_getElem_odd k m.val m.isLt
  exact A.valid (pairPrefix k) hi_in hj_in hne (by
    simp only [intervalConflictGraph_adj, Fin.getElem_fin, h1, h2]
    exact ⟨hne, pairI_overlaps_pairJ m.val⟩)

/-- Repaired advice complexity lower bound (`thm:advice_lb`, `arxivmain.tex:460-470`): for
`n = 4 * k + 1` (`1 ≤ k`), solving all simple chains of length `n` optimally requires at least
`k - 1` bits of advice. -/
theorem advice_lb_repaired (k b : ℕ) (hk : 1 ≤ k)
    (𝒜 : (Fin b → Bool) → OnlineRevokingAlg)
    (hsolve : SolvesOptWithAdvice (4 * k + 1) b 𝒜) : k - 1 ≤ b := by
  let extLen : (Fin (k - 1) → Bool) → ℕ := fun c ↦
    4 * k + 1 - (pairPrefix k ++ gapSuffix k c).length
  have hpg_len :
      ∀ c : Fin (k - 1) → Bool, (pairPrefix k ++ gapSuffix k c).length ≤ 4 * k + 1 := by
    intro c
    have hle_cnt : (Finset.univ.filter fun i : Fin (k - 1) ↦ c i = true).card ≤ k - 1 := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (k - 1))) (fun i ↦ c i = true)
    rw [List.length_append, pairPrefix_length, gapSuffix_eq_gapSeq, gapSeq_length]; omega
  have hext : ∀ c : Fin (k - 1) → Bool, (chainStream k c (extLen c)).length = 4 * k + 1 := by
    intro c; have hle := hpg_len c
    rw [chainStream_def, List.length_append, tailSuffix_length]; dsimp [extLen]; omega
  rw [solvesOptWithAdvice_def] at hsolve
  have hexists : ∀ c : Fin (k - 1) → Bool,
      ∃ w : Fin b → Bool, ((𝒜 w).select (chainStream k c (extLen c))).card = 2 * k + 1 := by
    intro c
    obtain ⟨w, hw⟩ := hsolve (chainStream k c (extLen c)) (hext c)
      (isUnitSimpleChainList_chainStream k hk c (extLen c))
    rw [pathGraph_indepNum] at hw
    have hopt : (4 * k + 1 + 1) / 2 = 2 * k + 1 := by omega
    exact ⟨w, by simpa [hopt] using hw⟩
  let adv : (Fin (k - 1) → Bool) → (Fin b → Bool) := fun c ↦ Classical.choose (hexists c)
  have hadv_spec : ∀ c : Fin (k - 1) → Bool,
      ((𝒜 (adv c)).select (chainStream k c (extLen c))).card = 2 * k + 1 :=
    fun c ↦ Classical.choose_spec (hexists c)
  have hinj : Function.Injective adv := by
    intro c₁ c₂ heq; by_contra hcne
    let S_diff := Finset.univ.filter fun i : Fin (k - 1) ↦ c₁ i ≠ c₂ i
    have hne : S_diff.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hcne
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ := S_diff.min' hne
    have hi₀_mem : c₁ i₀ ≠ c₂ i₀ := (Finset.mem_filter.mp (S_diff.min'_mem hne)).2
    have hlt_eq : ∀ i : Fin (k - 1), i.val < i₀.val → c₁ i = c₂ i := fun i hi ↦ by
      by_contra hne_i
      exact absurd (S_diff.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩))
        (not_le_of_gt (Fin.lt_def.mpr hi))
    let m : Fin k := ⟨i₀.val + 1, by have := i₀.isLt; omega⟩
    have hpos_split : ∀ c : Fin (k - 1) → Bool,
        posI k c m.val = 3 * (i₀.val + 1) +
          (∑ i : Fin (k - 1), if i.val < i₀.val ∧ c i = true then 1 else 0) +
          (if c i₀ = true then 1 else 0) := fun c ↦ by
      rw [posI_def, Finset.card_filter]
      have hsum : (∑ i : Fin (k - 1), if i.val < m.val ∧ c i = true then 1 else 0) =
          (∑ i : Fin (k - 1), if i.val < i₀.val ∧ c i = true then 1 else 0) +
          (if c i₀ = true then 1 else 0) := by
        have hlast : (if c i₀ = true then 1 else 0) =
            ∑ i : Fin (k - 1), if i = i₀ ∧ c i = true then 1 else 0 := by
          have h1 : (∑ i : Fin (k - 1), if i = i₀ ∧ c i = true then 1 else 0) =
              ∑ i : Fin (k - 1), if i = i₀ then (if c i = true then 1 else 0) else 0 :=
            Finset.sum_congr rfl fun i _ ↦ by by_cases he : i = i₀ <;> simp [he]
          rw [h1]; simp
        rw [hlast, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases he : i = i₀
        · subst he; simp [m]
        · have hne : i.val ≠ i₀.val := fun h ↦ he (Fin.ext h)
          dsimp [m]
          by_cases hlt : i.val < i₀.val <;>
            simp [he, hlt, (by omega : i.val < i₀.val + 1 ↔ i.val < i₀.val)]
      rw [hsum]; dsimp [m]; omega
    have hsum_eq : (∑ i : Fin (k - 1), if i.val < i₀.val ∧ c₁ i = true then 1 else 0) =
        ∑ i : Fin (k - 1), if i.val < i₀.val ∧ c₂ i = true then 1 else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : i.val < i₀.val
        · simp [hi, hlt_eq i hi]
        · simp [hi]
    have hmod : posI k c₁ m.val % 2 ≠ posI k c₂ m.val % 2 := by
      rw [hpos_split c₁, hpos_split c₂, hsum_eq]
      cases h1 : c₁ i₀ <;> cases h2 : c₂ i₀ <;> simp_all <;> omega
    have hspec2 : ((𝒜 (adv c₁)).select (chainStream k c₂ (extLen c₂))).card = 2 * k + 1 := by
      rw [heq]; exact hadv_spec c₂
    rcases Nat.mod_two_eq_zero_or_one (posI k c₁ m.val) with he1 | ho1
    · exact advice_conflict_of_opp_parity hk (𝒜 (adv c₁)) (hext c₁) (hext c₂)
        (hadv_spec c₁) hspec2 m he1 (by omega)
    · exact advice_conflict_of_opp_parity hk (𝒜 (adv c₁)) (hext c₂) (hext c₁)
        hspec2 (hadv_spec c₁) m (by omega) ho1
  have hcard_le := Fintype.card_le_of_injective adv hinj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard_le
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hcard_le

/-- Real-valued form of the repaired advice lower bound: for `n = 4 * k + 1` (`1 ≤ k`),
at least `(n - 5) / 4` bits of advice are required. -/
theorem advice_lb_repaired_real (k b : ℕ) (hk : 1 ≤ k)
    (𝒜 : (Fin b → Bool) → OnlineRevokingAlg)
    (hsolve : SolvesOptWithAdvice (4 * k + 1) b 𝒜) :
    (b : ℝ) ≥ (((4 * k + 1 : ℕ) : ℝ) - 5) / 4 := by
  have hnat : k - 1 ≤ b := advice_lb_repaired k b hk 𝒜 hsolve
  have hreal : ((k - 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hnat
  rw [Nat.cast_sub hk, Nat.cast_one] at hreal
  push_cast
  linarith

end AdviceComplexity

end Papers.arxiv_2608_10376
