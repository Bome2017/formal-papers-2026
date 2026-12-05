module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Jiang, Yuhan Jiang, Yiyang Li, Lujia
   Wang, Aitao Zhang, "Disjoint unions and fixed-parameter algorithms for chromatic villainy",
   arXiv:2610.13556, https://arxiv.org/abs/2610.13556. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13556.CocoverCollapsed
public import Papers.arxiv_2610_13556.VertexCoverPresburger

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# FPT Algorithm for Chromatic Villainy Parameterized by Small Complement Cover (`arXiv:2610.13556`)

Formalizes **Proposition 5.8** (ordinary chromatic villainy $B(G)$) of
Jiang, Jiang, Li, Wang, and Zhang (`arXiv:2610.13556`, Sec. 5.4): given a graph $G$ on $n$
vertices and a subset $U \subseteq V(G)$ of size $|U| \le s$ such that $V(G) \setminus U$ is a
clique and $n - \chi(G) \le e$, `computeVillainyCocover G U` computes $B(G)$ exactly in
$2^{O(se + (s+e)\log(s+e+2))}(n+1)^{O(1)}$ elementary steps (`cocoverAlgorithmSteps_le`).

## Main declarations

- `Papers.arxiv_2610_13556.intPartitions`, `Papers.arxiv_2610_13556.profileOfExcess`:
  canonical integer-partition enumeration of excess color profiles up to color permutation.
- `Papers.arxiv_2610_13556.enumValidCollapsedDescs`,
  `Papers.arxiv_2610_13556.enumProperCollapsedDescs`: bounded enumeration of valid and proper
  singleton-collapsed type descriptions on `(U, V \ U)`.
- `Papers.arxiv_2610_13556.computeVillainyCocover`,
  `Papers.arxiv_2610_13556.computeVillainyCocover_eq`: exact FPT algorithm for $B(G)$.
- `Papers.arxiv_2610_13556.cocoverAlgorithmSteps`, `Papers.arxiv_2610_13556.cocoverFptBound`,
  `Papers.arxiv_2610_13556.cocoverAlgorithmSteps_le`: explicit FPT step-count upper bound.

## Source correspondence & errata

- `chromatic_villainy_unions_recognition.tex` (`arXiv:2610.13556`),
  Sec. 5.4, Proposition 5.8 (, lines 1619–1759). Errata: None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13556

open SimpleGraph Finset

section CocoverAlgorithm

private lemma getD_lt : ∀ (l : List ℕ) (i : ℕ) (h : i < l.length), l.getD i 0 = l[i]
  | [], _, h => by cases h
  | _ :: _, 0, _ => rfl
  | _ :: tl, i + 1, h => getD_lt tl i (Nat.lt_of_succ_lt_succ h)

private lemma getD_ge : ∀ (l : List ℕ) (i : ℕ), l.length ≤ i → l.getD i 0 = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: tl, i + 1, h => getD_ge tl i (Nat.le_of_succ_le_succ h)

/-- Enumerates all nonincreasing partitions of `rem` with parts at most `maxPart`. -/
def intPartitionsAux : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | _ + 1, 0 => []
  | rem + 1, maxPart + 1 =>
      intPartitionsAux (rem + 1) maxPart ++
        if maxPart + 1 ≤ rem + 1 then
          (intPartitionsAux (rem + 1 - (maxPart + 1)) (maxPart + 1)).map ((maxPart + 1) :: ·)
        else []

/-- Enumerates all integer partitions of `d` into positive parts. -/
def intPartitions (d : ℕ) : List (List ℕ) :=
  intPartitionsAux d d

lemma intPartitionsAux_sound : ∀ (rem maxPart : ℕ) {μ : List ℕ},
    μ ∈ intPartitionsAux rem maxPart →
    μ.sum = rem ∧ (∀ x ∈ μ, 1 ≤ x ∧ x ≤ maxPart) ∧ μ.length ≤ rem
  | 0, _, μ, h => by simp only [intPartitionsAux, List.mem_singleton] at h; subst h; simp
  | _ + 1, 0, _, h => by simp [intPartitionsAux] at h
  | rem + 1, maxPart + 1, μ, h => by
    simp only [intPartitionsAux, List.mem_append] at h
    rcases h with h1 | h2
    · obtain ⟨hs, hp, hl⟩ := intPartitionsAux_sound (rem + 1) maxPart h1
      exact ⟨hs, fun x hx ↦ ⟨(hp x hx).1, (hp x hx).2.trans (Nat.le_succ _)⟩, hl⟩
    · split_ifs at h2 with hle
      · rcases List.mem_map.mp h2 with ⟨tl, htl, rfl⟩
        obtain ⟨hs, hp, hl⟩ := intPartitionsAux_sound (rem + 1 - (maxPart + 1)) (maxPart + 1) htl
        exact ⟨by simp; omega, fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hxtl
          · exact ⟨by omega, le_rfl⟩
          · exact hp x hxtl, by simp; omega⟩
      · cases h2

lemma intPartitionsAux_complete : ∀ (n rem maxPart : ℕ), rem + maxPart ≤ n →
    ∀ {μ : List ℕ}, μ.sum = rem → (∀ x ∈ μ, 1 ≤ x ∧ x ≤ maxPart) →
      μ.Pairwise (· ≥ ·) → μ ∈ intPartitionsAux rem maxPart
  | _, 0, _, _, μ, hsum, hpos, _ => by
    cases μ with
    | nil => simp [intPartitionsAux]
    | cons a _ => have := (hpos a List.mem_cons_self).1; simp at hsum; omega
  | _, _ + 1, 0, _, μ, hsum, hpos, _ => by
    cases μ with
    | nil => simp at hsum
    | cons a _ => have := hpos a List.mem_cons_self; omega
  | n, rem + 1, maxPart + 1, hn, μ, hsum, hpos, hpw => by
    simp only [intPartitionsAux, List.mem_append]
    by_cases htop : ∀ x ∈ μ, x ≤ maxPart
    · exact Or.inl (intPartitionsAux_complete n (rem + 1) maxPart (by omega) hsum
        (fun x hx ↦ ⟨(hpos x hx).1, htop x hx⟩) hpw)
    · right; push Not at htop; obtain ⟨x₀, hx₀_mem, hx₀_gt⟩ := htop
      cases μ with
      | nil => cases hx₀_mem
      | cons a as =>
        rw [List.pairwise_cons] at hpw
        have ha_eq : a = maxPart + 1 := by
          have ha_le := (hpos a List.mem_cons_self).2
          rcases List.mem_cons.mp hx₀_mem with rfl | hx₀_as
          · omega
          · have := hpw.1 x₀ hx₀_as; omega
        subst ha_eq; simp only [List.sum_cons] at hsum
        have hle : maxPart + 1 ≤ rem + 1 := by omega
        simp only [hle, ↓reduceIte]
        exact List.mem_map.mpr ⟨as, intPartitionsAux_complete n (rem + 1 - (maxPart + 1))
          (maxPart + 1) (by omega) (by omega)
          (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx)) hpw.2, rfl⟩

lemma intPartitionsAux_length_le : ∀ (rem maxPart : ℕ),
    (intPartitionsAux rem maxPart).length ≤ 2 ^ (rem + maxPart)
  | 0, _ => by
    simp only [intPartitionsAux, List.length_singleton]; exact Nat.one_le_pow _ 2 (by omega)
  | _ + 1, 0 => by simp [intPartitionsAux]
  | rem + 1, maxPart + 1 => by
    simp only [intPartitionsAux, List.length_append]
    have h1 := intPartitionsAux_length_le (rem + 1) maxPart
    split_ifs with hle
    · rw [List.length_map]
      have h2 := intPartitionsAux_length_le (rem + 1 - (maxPart + 1)) (maxPart + 1)
      have hsub : rem + 1 - (maxPart + 1) + (maxPart + 1) = rem + 1 := by omega
      rw [hsub] at h2
      have h2' : 2 ^ (rem + 1) ≤ 2 ^ (rem + 1 + maxPart) :=
        Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      have hpow : 2 ^ (rem + 1 + (maxPart + 1)) = 2 ^ (rem + 1 + maxPart) * 2 := by
        rw [show rem + 1 + (maxPart + 1) = (rem + 1 + maxPart) + 1 by omega, pow_succ]
      omega
    · simp only [List.length_nil, Nat.add_zero]
      exact h1.trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))

lemma intPartitions_length_le (d : ℕ) : (intPartitions d).length ≤ 2 ^ (2 * d) := by
  have h := intPartitionsAux_length_le d d; rwa [show d + d = 2 * d by omega] at h

/-- Canonical profile `Fin k → ℕ` associated with an excess partition `μ` (`μ.length ≤ k`). -/
def profileOfExcess (k : ℕ) (μ : List ℕ) : Fin k → ℕ :=
  fun i ↦ 1 + μ.getD i.1 0

/-- Every positive profile `m : Fin k → ℕ` summing to `n` is a color permutation of
`profileOfExcess k μ` for some `μ ∈ intPartitions (n - k)` with `μ.length ≤ k`. -/
lemma exists_perm_profileOfExcess {k n : ℕ} {m : Fin k → ℕ}
    (hpos : ∀ c, 1 ≤ m c) (hsum : ∑ c : Fin k, m c = n) :
    ∃ μ ∈ intPartitions (n - k), μ.length ≤ k ∧
      ∃ π : Equiv.Perm (Fin k), ∀ c : Fin k, m c = profileOfExcess k μ (π c) := by
  let N : Finset (Fin k) := univ.filter fun c ↦ 2 ≤ m c
  let L : List (Fin k) := N.toList.mergeSort fun a b ↦ decide (m b ≤ m a)
  let μ : List ℕ := L.map fun c ↦ m c - 1
  have hL_perm : L.Perm N.toList := List.mergeSort_perm N.toList _
  have hL_len : L.length = #N := by rw [hL_perm.length_eq, Finset.length_toList]
  have hL_idx_lt : ∀ {c : Fin k}, c ∈ N → L.idxOf c < L.length := fun hcN ↦
    List.idxOf_lt_length_iff.mpr (hL_perm.mem_iff.mpr (Finset.mem_toList.mpr hcN))
  have hlen : μ.length ≤ k := by
    dsimp only [μ]; rw [List.length_map, hL_len]
    exact (Finset.card_le_univ N).trans_eq (Fintype.card_fin k)
  have hμ_sum : μ.sum = n - k := by
    have hsum_N : ∑ c ∈ N, (m c - 1) = ∑ c : Fin k, (m c - 1) :=
      Finset.sum_subset (Finset.subset_univ N) fun c _ hcN ↦ by
        have := hpos c; simp [N] at hcN; omega
    have hsum_all : ∑ c : Fin k, (m c - 1) = n - k := by
      have h1 : ∑ c : Fin k, (m c - 1) + ∑ _c : Fin k, 1 = ∑ c : Fin k, m c := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ ↦ by have := hpos c; omega
      simp [hsum] at h1; omega
    have hlist_sum : μ.sum = ∑ c ∈ N, (m c - 1) := by
      dsimp only [μ]; rw [(hL_perm.map _).sum_eq]
      have htf := List.sum_toFinset (fun c ↦ m c - 1) N.nodup_toList
      rw [Finset.toList_toFinset] at htf; exact htf.symm
    rw [hlist_sum, hsum_N, hsum_all]
  have hμ_pos : ∀ x ∈ μ, 1 ≤ x ∧ x ≤ n - k := by
    intro x hx; rcases List.mem_map.mp hx with ⟨c, hcL, rfl⟩
    have h2 : 2 ≤ m c := (mem_filter.mp (Finset.mem_toList.mp (hL_perm.mem_iff.mp hcL))).2
    exact ⟨by omega, hμ_sum ▸ List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ hx⟩
  have hμ_pw : μ.Pairwise (· ≥ ·) := by
    have hL_sorted : L.Pairwise fun a b ↦ decide (m b ≤ m a) = true :=
      List.pairwise_mergeSort
        (fun _ _ _ h1 h2 ↦ by simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
        (fun _ _ ↦ by simp only [decide_eq_true_eq, Bool.or_eq_true]; omega) N.toList
    dsimp only [μ]; rw [List.pairwise_map]
    exact hL_sorted.imp fun h ↦ by simp only [decide_eq_true_eq] at h; omega
  have hcard_rest : Fintype.card {c : Fin k // c ∉ N} = Fintype.card {i : Fin k // #N ≤ i.1} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h1 : #(univ.filter fun c : Fin k ↦ c ∉ N) = k - #N := by
      have hp :=
        Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (p := (· ∈ N))
      have h2 : (univ.filter fun c : Fin k ↦ c ∈ N) = N := by ext c; simp
      rw [h2, Finset.card_univ, Fintype.card_fin] at hp; omega
    have h2 : #(univ.filter fun i : Fin k ↦ #N ≤ i.1) = k - #N := by
      have hp := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
        (p := fun i : Fin k ↦ i.1 < #N)
      have hnot : (univ.filter fun i : Fin k ↦ ¬ i.1 < #N) =
          univ.filter fun i : Fin k ↦ #N ≤ i.1 := by ext i; simp
      have hlt : #(univ.filter fun i : Fin k ↦ i.1 < #N) = #N := by
        refine (Finset.card_bij (t := Finset.range #N) (fun (i : Fin k) _ ↦ i.1)
          (fun _ hi ↦ Finset.mem_range.mpr (mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun x hx ↦ ?_)).trans (Finset.card_range #N)
        have hxlt := Finset.mem_range.mp hx
        exact ⟨⟨x, hxlt.trans_le ((Finset.card_le_univ N).trans_eq (Fintype.card_fin k))⟩,
          mem_filter.mpr ⟨mem_univ _, hxlt⟩, rfl⟩
      rw [hnot, hlt, Finset.card_univ, Fintype.card_fin] at hp; omega
    exact h1.trans h2.symm
  let e_rest := Fintype.equivOfCardEq hcard_rest
  let f : Fin k → Fin k := fun c ↦
    if hcN : c ∈ N then
      ⟨L.idxOf c, (hL_len ▸ hL_idx_lt hcN).trans_le
        ((Finset.card_le_univ N).trans_eq (Fintype.card_fin k))⟩
    else (e_rest ⟨c, hcN⟩).1
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ heq; dsimp only [f] at heq
    by_cases h1 : c₁ ∈ N <;> by_cases h2 : c₂ ∈ N
    · simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
      rw [← List.getElem_idxOf (hL_idx_lt h1), ← List.getElem_idxOf (hL_idx_lt h2)]; simp only [heq]
    · simp only [h1, h2, ↓reduceDIte] at heq
      have := hL_len ▸ hL_idx_lt h1; have := (e_rest ⟨c₂, h2⟩).2
      have hval := congrArg Fin.val heq; dsimp only at hval; omega
    · simp only [h1, h2, ↓reduceDIte] at heq
      have := hL_len ▸ hL_idx_lt h2; have := (e_rest ⟨c₁, h1⟩).2
      have hval := congrArg Fin.val heq; dsimp only at hval; omega
    · simp only [h1, h2, ↓reduceDIte] at heq
      exact congrArg Subtype.val (e_rest.injective (Subtype.ext heq))
  refine ⟨μ, intPartitionsAux_complete ((n - k) + (n - k)) (n - k) (n - k) le_rfl
    hμ_sum hμ_pos hμ_pw, hlen,
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩),
    fun c ↦ ?_⟩
  change m c = profileOfExcess k μ (f c); dsimp only [f, profileOfExcess]
  by_cases hcN : c ∈ N
  · simp only [hcN, ↓reduceDIte]; have hlt := hL_idx_lt hcN
    have hlt_μ : L.idxOf c < μ.length := by dsimp only [μ]; rw [List.length_map]; exact hlt
    rw [getD_lt μ _ hlt_μ]; dsimp only [μ]; rw [List.getElem_map, List.getElem_idxOf hlt]
    have := hpos c; omega
  · simp only [hcN, ↓reduceDIte]
    have hge : μ.length ≤ (e_rest ⟨c, hcN⟩).1.1 := by
      dsimp only [μ]; rw [List.length_map, hL_len]; exact (e_rest ⟨c, hcN⟩).2
    rw [getD_ge μ _ hge]; have := hpos c; simp [N] at hcN; omega

/-- Enumerates all outside type-count vectors `(Finset V → ℕ)` summing to `rem` supported on
`nonemptyTypes G U` (by mapping each `g : Fin rem → Fin (#(nonemptyTypes G U))` to its fiber
sizes). -/
noncomputable def enumOutsideCountVecs {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (rem : ℕ) : List (Finset V → ℕ) :=
  let tList := (nonemptyTypes G U).toList
  if tList.length = 0 then
    if rem = 0 then [fun _ ↦ 0] else []
  else
    (allFinFuncs rem tList.length).map fun g τ ↦
      if τ ∈ nonemptyTypes G U then
        (let idx := tList.idxOf τ; #(univ.filter fun r : Fin rem ↦ (g r).1 = idx))
      else 0

lemma enumOutsideCountVecs_length_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (rem : ℕ) :
    (enumOutsideCountVecs G U rem).length ≤ (max 1 #(nonemptyTypes G U)) ^ rem := by
  dsimp only [enumOutsideCountVecs]
  have hlen : (nonemptyTypes G U).toList.length = #(nonemptyTypes G U) := Finset.length_toList _
  split_ifs with ht h0
  · subst h0; simp
  · simp
  · rw [List.length_map, length_allFinFuncs, hlen]
    exact Nat.pow_le_pow_left (le_max_right _ _) rem

lemma enumOutsideCountVecs_sound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (rem : ℕ) {vec : Finset V → ℕ}
    (hmem : vec ∈ enumOutsideCountVecs G U rem) :
    ∑ τ ∈ nonemptyTypes G U, vec τ = rem := by
  dsimp only [enumOutsideCountVecs] at hmem
  let tList := (nonemptyTypes G U).toList
  split_ifs at hmem with ht h0
  · subst h0; simp only [List.mem_singleton] at hmem; subst hmem; simp
  · cases hmem
  · rcases List.mem_map.mp hmem with ⟨g, _, rfl⟩
    have hfib : (univ : Finset (Fin rem)) =
        (nonemptyTypes G U).biUnion fun τ ↦
          univ.filter fun r : Fin rem ↦ (g r).1 = tList.idxOf τ := by
      ext r; simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
      have hlt : (g r).1 < tList.length := (g r).2
      exact ⟨tList[(g r).1], Finset.mem_toList.mp (List.getElem_mem hlt),
        (list_idxOf_getElem_of_nodup (Finset.nodup_toList _) (g r).1 hlt).symm⟩
    have hcard := congrArg Finset.card hfib
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion] at hcard
    · dsimp only [tList] at hcard
      have hsum_simp : ∑ τ ∈ nonemptyTypes G U,
          (fun τ ↦ if τ ∈ nonemptyTypes G U then
            #{r | (g r).1 = (nonemptyTypes G U).toList.idxOf τ} else 0) τ =
          ∑ u ∈ nonemptyTypes G U, #{r | (g r).1 = (nonemptyTypes G U).toList.idxOf u} :=
        Finset.sum_congr rfl fun τ hτ ↦ by dsimp only; simp only [hτ, ↓reduceIte]
      rw [hsum_simp, ← hcard]
    · intro τ₁ h1 τ₂ h2 hne
      refine Finset.disjoint_left.mpr fun r hr1 hr2 ↦ ?_
      have heq1 := (mem_filter.mp hr1).2; have heq2 := (mem_filter.mp hr2).2
      have hlt1 : tList.idxOf τ₁ < tList.length :=
        List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr h1)
      have hlt2 : tList.idxOf τ₂ < tList.length :=
        List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr h2)
      have hidx_eq : List.idxOf τ₁ tList = List.idxOf τ₂ tList := heq1.symm.trans heq2
      have hget_eq : tList[List.idxOf τ₁ tList] = tList[List.idxOf τ₂ tList] := by congr 1
      exact hne ((List.getElem_idxOf hlt1).symm.trans (hget_eq.trans (List.getElem_idxOf hlt2)))

lemma enumOutsideCountVecs_complete {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (rem : ℕ) {vec : Finset V → ℕ}
    (hsum : ∑ τ ∈ nonemptyTypes G U, vec τ = rem)
    (hzero : ∀ τ ∉ nonemptyTypes G U, vec τ = 0) :
    vec ∈ enumOutsideCountVecs G U rem := by
  dsimp only [enumOutsideCountVecs]
  let tList := (nonemptyTypes G U).toList
  have hlen : tList.length = #(nonemptyTypes G U) := Finset.length_toList _
  split_ifs with ht h0
  · subst h0; have hemp : nonemptyTypes G U = ∅ := Finset.card_eq_zero.mp (hlen.symm.trans ht)
    rw [List.mem_singleton]; ext τ; exact hzero τ (hemp ▸ notMem_empty τ)
  · have hemp : nonemptyTypes G U = ∅ := Finset.card_eq_zero.mp (hlen.symm.trans ht)
    rw [hemp, Finset.sum_empty] at hsum; exact (h0 hsum.symm).elim
  · rw [List.mem_map]
    let m := tList.length
    have hsum_idx : ∑ i : Fin m, vec tList[i.1] = rem := by
      rw [← hsum]
      refine Finset.sum_bij (fun (i : Fin m) _ ↦ tList[i.1])
        (fun i _ ↦ Finset.mem_toList.mp (List.getElem_mem i.2))
        (fun _ _ _ _ heq ↦ Fin.ext ((List.Nodup.getElem_inj_iff (Finset.nodup_toList _)).mp heq))
        (fun τ hτ ↦ ?_) (fun _ _ ↦ rfl)
      have hidx := List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr hτ)
      exact ⟨⟨tList.idxOf τ, hidx⟩, mem_univ _, List.getElem_idxOf hidx⟩
    let e : Fin rem ≃ Σ i : Fin m, Fin (vec tList[i.1]) :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_sigma, hsum_idx])
    let g : Fin rem → Fin m := fun r ↦ (e r).1
    refine ⟨g, mem_allFinFuncs g, funext fun τ ↦ ?_⟩
    by_cases hτ : τ ∈ nonemptyTypes G U
    · simp only [hτ, ↓reduceIte]
      have hidx_lt : tList.idxOf τ < m := List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr hτ)
      let i₀ : Fin m := ⟨tList.idxOf τ, hidx_lt⟩
      have hbij : #(univ.filter fun r : Fin rem ↦ (g r).1 = tList.idxOf τ) = vec tList[i₀.1] := by
        rw [← Fintype.card_fin (vec tList[i₀.1])]
        refine Finset.card_bij (fun r hr ↦ ⟨(e r).2.1, by
          have hi : (e r).1 = i₀ := Fin.ext (mem_filter.mp hr).2
          simpa [hi] using (e r).2.2⟩) (fun _ _ ↦ mem_univ _) ?_ ?_
        · intro r₁ hr1 r₂ hr2 h
          have hi1 : (e r₁).1 = i₀ := Fin.ext (mem_filter.mp hr1).2
          have hi2 : (e r₂).1 = i₀ := Fin.ext (mem_filter.mp hr2).2
          have hv : (e r₁).2.1 = (e r₂).2.1 := congrArg Fin.val h
          apply e.injective
          rcases h1 : e r₁ with ⟨a1, b1⟩; rcases h2 : e r₂ with ⟨a2, b2⟩
          rw [h1] at hi1 hv; rw [h2] at hi2 hv; subst hi1 hi2; congr 1; ext; exact hv
        · intro j _; refine ⟨e.symm ⟨i₀, j⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
          · dsimp only [g]; rw [e.apply_symm_apply]
          · ext; exact congrArg (fun t : Σ i : Fin m, Fin (vec tList[i.1]) ↦ t.2.1)
              (e.apply_symm_apply ⟨i₀, j⟩)
      dsimp only [i₀] at hbij
      have hget_idx : tList[List.idxOf τ tList] = τ := List.getElem_idxOf hidx_lt
      rw [hget_idx] at hbij; exact hbij
    · simp only [hτ, ↓reduceIte]; exact (hzero τ hτ).symm

/-- Auxiliary enumeration of outside type-count assignments `Fin k → Finset V → ℕ` for a fixed
`core` over the list of non-wildcard colors `cs`. -/
noncomputable def buildDescCounts {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) {k : ℕ} (m : Fin k → ℕ)
    (core : U → Option (Fin k)) : List (Fin k) → List (Fin k → Finset V → ℕ)
  | [] => [fun _ _ ↦ 0]
  | c :: cs =>
      let uCnt := #(univ.filter fun u : U ↦ core u = some c)
      if m c < uCnt then []
      else (enumOutsideCountVecs G U (m c - uCnt)).flatMap fun vec ↦
        (buildDescCounts G U m core cs).map fun rest c' τ ↦ if c' = c then vec τ else rest c' τ

/-- Enumerates all `C : WordDescription U (Option (Fin k))` satisfying
`IsValidCollapsedDesc G U J m C`. -/
noncomputable def enumValidCollapsedDescs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {k : ℕ} (J : Finset (Fin k))
    (m : Fin k → ℕ) : List (WordDescription U (Option (Fin k))) :=
  let labels : List (Option (Fin k)) := none :: J.toList.map some
  let cores : List (U → Option (Fin k)) :=
    (allFinFuncs (#U) labels.length).map fun g u ↦ labels.getD (g (U.equivFin u)).1 none
  cores.flatMap fun core ↦
    (buildDescCounts G U m core J.toList).filterMap fun cCounts ↦
      if ∀ τ ∈ nonemptyTypes G U, ∑ c ∈ J, cCounts c τ ≤ typeSize G U τ then
        some
          { core := core
            counts := fun τ l ↦
              if τ ∈ nonemptyTypes G U then
                match l with
                | some c => if c ∈ J then cCounts c τ else 0
                | none => typeSize G U τ - ∑ c ∈ J, cCounts c τ
              else 0 }
      else none

private lemma sum_map_const_eq {α : Type*} :
    ∀ (l : List α) (a : ℕ), (l.map fun _ ↦ a).sum = l.length * a
  | [], _ => by simp
  | _ :: tl, a => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_const_eq tl a]; ring

lemma buildDescCounts_length_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) {k : ℕ} (m : Fin k → ℕ)
    (core : U → Option (Fin k)) : ∀ (cs : List (Fin k)),
    (buildDescCounts G U m core cs).length ≤ (max 1 #(nonemptyTypes G U)) ^ (cs.map m).sum
  | [] => by simp [buildDescCounts]
  | c :: cs => by
    dsimp only [buildDescCounts]; split_ifs
    · simp
    · rw [List.length_flatMap]
      let vecs := enumOutsideCountVecs G U (m c - #(univ.filter fun u : U ↦ core u = some c))
      let f1 : (Finset V → ℕ) → ℕ := fun vec ↦
        ((buildDescCounts G U m core cs).map
          fun rest c' τ ↦ if c' = c then vec τ else rest c' τ).length
      let f2 : (Finset V → ℕ) → ℕ := fun _ ↦
        (max 1 #(nonemptyTypes G U)) ^ (cs.map m).sum
      have hsum : (vecs.map f1).sum ≤ (vecs.map f2).sum :=
        List.sum_le_sum fun vec _ ↦ by
          dsimp only [f1, f2]; rw [List.length_map]; exact buildDescCounts_length_le G U m core cs
      rw [sum_map_const_eq] at hsum
      have hbase_pos : 0 < max 1 #(nonemptyTypes G U) := by omega
      calc _ ≤ vecs.length * (max 1 #(nonemptyTypes G U)) ^ (cs.map m).sum := hsum
        _ ≤ (max 1 #(nonemptyTypes G U)) ^
              (m c - #(univ.filter fun u : U ↦ core u = some c)) *
            (max 1 #(nonemptyTypes G U)) ^ (cs.map m).sum :=
          Nat.mul_le_mul_right _ (enumOutsideCountVecs_length_le G U _)
        _ ≤ (max 1 #(nonemptyTypes G U)) ^ m c *
            (max 1 #(nonemptyTypes G U)) ^ (cs.map m).sum :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hbase_pos (Nat.sub_le _ _))
        _ = (max 1 #(nonemptyTypes G U)) ^ ((c :: cs).map m).sum := by simp [pow_add]

lemma enumValidCollapsedDescs_length_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {k : ℕ} (J : Finset (Fin k))
    (m : Fin k → ℕ) :
    (enumValidCollapsedDescs G U J m).length ≤
      (#J + 1) ^ #U * (max 1 #(nonemptyTypes G U)) ^ (∑ c ∈ J, m c) := by
  dsimp only [enumValidCollapsedDescs]; rw [List.length_flatMap]
  have hsum_toList : (J.toList.map m).sum = ∑ c ∈ J, m c := by
    have h := (List.sum_toFinset m J.nodup_toList).symm
    rwa [Finset.toList_toFinset] at h
  let labels : List (Option (Fin k)) := none :: J.toList.map some
  let cores : List (U → Option (Fin k)) :=
    (allFinFuncs (#U) labels.length).map fun g u ↦ labels.getD (g (U.equivFin u)).1 none
  let f1 : (U → Option (Fin k)) → ℕ := fun core ↦
    ((buildDescCounts G U m core J.toList).filterMap fun cCounts ↦
      if ∀ τ ∈ nonemptyTypes G U, ∑ c ∈ J, cCounts c τ ≤ typeSize G U τ then
        some
          ({ core := core
             counts := fun τ l ↦
               if τ ∈ nonemptyTypes G U then
                 match l with
                 | some c => if c ∈ J then cCounts c τ else 0
                 | none => typeSize G U τ - ∑ c ∈ J, cCounts c τ
               else 0 } : WordDescription U (Option (Fin k)))
      else none).length
  let f2 : (U → Option (Fin k)) → ℕ := fun _ ↦
    (max 1 #(nonemptyTypes G U)) ^ (∑ c ∈ J, m c)
  change (cores.map f1).sum ≤ (#J + 1) ^ #U * (max 1 #(nonemptyTypes G U)) ^ (∑ c ∈ J, m c)
  have hsum_cores : (cores.map f1).sum ≤ (cores.map f2).sum :=
    List.sum_le_sum fun core _ ↦ (List.length_filterMap_le _ _).trans
      (by have h := buildDescCounts_length_le G U m core J.toList; rwa [hsum_toList] at h)
  rw [sum_map_const_eq] at hsum_cores
  have hcores_len : cores.length = (#J + 1) ^ #U := by
    change (List.map _ (allFinFuncs (#U) _)).length = (#J + 1) ^ #U
    rw [List.length_map, length_allFinFuncs, List.length_cons, List.length_map,
      Finset.length_toList]
  rwa [hcores_len] at hsum_cores

lemma buildDescCounts_sound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) {k : ℕ} (m : Fin k → ℕ)
    (core : U → Option (Fin k)) : ∀ (cs : List (Fin k)) {f : Fin k → Finset V → ℕ},
    f ∈ buildDescCounts G U m core cs →
    ∀ c ∈ cs, #(univ.filter fun u : U ↦ core u = some c) + ∑ τ ∈ nonemptyTypes G U, f c τ = m c
  | [], _, hf, _, hc => by cases hc
  | c :: cs, f, hf, c', hc' => by
    dsimp only [buildDescCounts] at hf; split_ifs at hf with hlt
    · cases hf
    · rw [List.mem_flatMap] at hf; rcases hf with ⟨vec, hvec, hf⟩
      rw [List.mem_map] at hf; rcases hf with ⟨rest, hrest, rfl⟩
      by_cases heq : c' = c
      · subst heq; simp only [↓reduceIte]; rw [enumOutsideCountVecs_sound G U _ hvec]; omega
      · simp only [heq, ↓reduceIte]
        exact buildDescCounts_sound G U m core cs hrest c' ((List.mem_cons.mp hc').resolve_left heq)

lemma enumValidCollapsedDescs_sound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {k : ℕ} (J : Finset (Fin k))
    (m : Fin k → ℕ) {C : WordDescription U (Option (Fin k))}
    (hmem : C ∈ enumValidCollapsedDescs G U J m) :
    IsValidCollapsedDesc G U J m C := by
  dsimp only [enumValidCollapsedDescs] at hmem
  rw [List.mem_flatMap] at hmem; rcases hmem with ⟨core, hcore_mem, hmem⟩
  rw [List.mem_filterMap] at hmem; rcases hmem with ⟨cCounts, hcCounts_mem, hsome⟩
  split_ifs at hsome with hτ_sum; cases Option.some.inj hsome
  have hc1 := buildDescCounts_sound G U m core J.toList hcCounts_mem
  refine ⟨fun τ hτ ↦ ?_, fun τ hτ l ↦ by simp [hτ], fun c hcJ ↦ ?_,
    fun c hcJ ↦ ⟨fun u h ↦ ?_, fun τ ↦ by simp [hcJ]⟩⟩
  · simp only [hτ, ↓reduceIte]; rw [Fintype.sum_option]; dsimp only
    have hJ_sum : (∑ c : Fin k, if c ∈ J then cCounts c τ else 0) = ∑ c ∈ J, cCounts c τ := by
      rw [← Finset.sum_filter]; congr 1; ext c; simp
    rw [hJ_sum]; have hle := hτ_sum τ hτ; omega
  · have hsum_eq : (∑ τ ∈ nonemptyTypes G U, if τ ∈ nonemptyTypes G U then
        if c ∈ J then cCounts c τ else 0 else 0) = ∑ τ ∈ nonemptyTypes G U, cCounts c τ :=
      Finset.sum_congr rfl fun τ hτ ↦ by simp [hτ, hcJ]
    rw [hsum_eq]; exact hc1 c (Finset.mem_toList.mpr hcJ)
  · rcases List.mem_map.mp hcore_mem with ⟨g, _, rfl⟩
    let labels : List (Option (Fin k)) := none :: J.toList.map some
    have hlt : (g (U.equivFin u)).1 < labels.length := (g (U.equivFin u)).2
    have hget : labels.getD (g (U.equivFin u)).1 none = some c := h
    have hmem_l : some c ∈ labels := by
      have hget' : labels[(g (U.equivFin u)).1] = some c := by
        have hdef : ∀ (l : List (Option (Fin k))) (i : ℕ) (hi : i < l.length),
            l.getD i none = l[i] := by
          intro l; induction l with
          | nil => intro _ hi; cases hi
          | cons hd tl ih =>
            intro i hi; cases i with
            | zero => rfl
            | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)
        rwa [hdef labels _ hlt] at hget
      rw [← hget']; exact List.getElem_mem hlt
    simp only [labels, List.mem_cons, List.mem_map, Option.some.injEq, exists_eq_right,
      Finset.mem_toList, reduceCtorEq, false_or] at hmem_l
    exact hcJ hmem_l

lemma enumValidCollapsedDescs_complete {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {k : ℕ} (J : Finset (Fin k))
    (m : Fin k → ℕ) {C : WordDescription U (Option (Fin k))}
    (hvalid : IsValidCollapsedDesc G U J m C) :
    C ∈ enumValidCollapsedDescs G U J m := by
  dsimp only [enumValidCollapsedDescs]; rw [List.mem_flatMap]
  let labels : List (Option (Fin k)) := none :: J.toList.map some
  let g₀ : Fin (#U) → Fin labels.length := fun i ↦
    let l := C.core (U.equivFin.symm i)
    if hl : l ∈ labels then ⟨labels.idxOf l, List.idxOf_lt_length_iff.mpr hl⟩
    else ⟨0, by simp [labels]⟩
  have hcore_eq : (fun u : U ↦ labels.getD (g₀ (U.equivFin u)).1 none) = C.core := by
    ext u
    have hlu : C.core u ∈ labels := by
      cases hcu : C.core u with
      | none => simp [labels]
      | some c =>
        have hcJ : c ∈ J := by by_contra hcJ; exact (hvalid.2.2.2 c hcJ).1 u hcu
        simp [labels, hcJ]
    dsimp only [g₀]; rw [Equiv.symm_apply_apply]; simp only [hlu, ↓reduceDIte]
    have hlt := List.idxOf_lt_length_iff.mpr hlu
    have hdef : ∀ (l : List (Option (Fin k))) (i : ℕ) (hi : i < l.length),
        l.getD i none = l[i] := by
      intro l; induction l with
      | nil => intro _ hi; cases hi
      | cons hd tl ih =>
        intro i hi; cases i with
        | zero => rfl
        | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)
    rw [hdef labels _ hlt, List.getElem_idxOf hlt]
  refine ⟨C.core, List.mem_map.mpr ⟨g₀, mem_allFinFuncs g₀, hcore_eq⟩, List.mem_filterMap.mpr ?_⟩
  let cCounts₀ : Fin k → Finset V → ℕ := fun c τ ↦
    if c ∈ J ∧ τ ∈ nonemptyTypes G U then C.counts τ (some c) else 0
  have hbuild_mem : ∀ (cs : List (Fin k)), cs.Nodup → (∀ c ∈ cs, c ∈ J) →
      (fun c τ ↦ if c ∈ cs ∧ τ ∈ nonemptyTypes G U then C.counts τ (some c) else 0) ∈
      buildDescCounts G U m C.core cs := by
    intro cs; induction cs with
    | nil => intro _ _; simp [buildDescCounts]
    | cons c cs ih =>
      intro hnd hsub; rw [List.nodup_cons] at hnd
      have hcJ : c ∈ J := hsub c List.mem_cons_self
      have hcnt_eq := hvalid.2.2.1 c hcJ
      have hnot_lt : ¬ m c < #(univ.filter fun u : U ↦ C.core u = some c) := by omega
      dsimp only [buildDescCounts]; simp only [hnot_lt, ↓reduceIte, List.mem_flatMap]
      let vec₀ : Finset V → ℕ := fun τ ↦ if τ ∈ nonemptyTypes G U then C.counts τ (some c) else 0
      have hvec₀_sum : ∑ τ ∈ nonemptyTypes G U, vec₀ τ =
          m c - #(univ.filter fun u : U ↦ C.core u = some c) := by
        have h : ∑ τ ∈ nonemptyTypes G U, vec₀ τ =
            ∑ τ ∈ nonemptyTypes G U, C.counts τ (some c) :=
          Finset.sum_congr rfl fun τ hτ ↦ by simp [vec₀, hτ]
        omega
      refine ⟨vec₀, enumOutsideCountVecs_complete G U _ hvec₀_sum
        (fun τ hτ ↦ by simp [vec₀, hτ]), List.mem_map.mpr
        ⟨_, ih hnd.2 (fun c' hc' ↦ hsub c' (List.mem_cons_of_mem _ hc')), ?_⟩⟩
      ext c' τ; by_cases heq : c' = c <;> simp [heq, vec₀, hnd.1]
  have hcCounts₀_eq : cCounts₀ = fun c τ ↦
      if c ∈ J.toList ∧ τ ∈ nonemptyTypes G U then C.counts τ (some c) else 0 := by
    ext c τ; simp [cCounts₀, Finset.mem_toList]
  refine ⟨cCounts₀, hcCounts₀_eq ▸ hbuild_mem J.toList (Finset.nodup_toList J)
    (fun c hc ↦ Finset.mem_toList.mp hc), ?_⟩
  have hτ_le : ∀ τ ∈ nonemptyTypes G U, ∑ c ∈ J, cCounts₀ c τ ≤ typeSize G U τ := by
    intro τ hτ; have hsum_opt := hvalid.1 τ hτ; rw [Fintype.sum_option] at hsum_opt
    have hJ_le :=
      Finset.sum_le_sum_of_subset (f := fun c ↦ C.counts τ (some c)) (Finset.subset_univ J)
    have heq : ∑ c ∈ J, cCounts₀ c τ = ∑ c ∈ J, C.counts τ (some c) :=
      Finset.sum_congr rfl fun c hcJ ↦ by simp [cCounts₀, hcJ, hτ]
    omega
  have hite : (if ∀ τ ∈ nonemptyTypes G U, ∑ c ∈ J, cCounts₀ c τ ≤ typeSize G U τ then
      some ({ core := C.core,
              counts := fun τ l ↦
                if τ ∈ nonemptyTypes G U then
                  match l with
                  | some c => if c ∈ J then cCounts₀ c τ else 0
                  | none => typeSize G U τ - ∑ c ∈ J, cCounts₀ c τ
                else 0 } : WordDescription U (Option (Fin k)))
    else none) =
    some ({ core := C.core,
            counts := fun τ l ↦
              if τ ∈ nonemptyTypes G U then
                match l with
                | some c => if c ∈ J then cCounts₀ c τ else 0
                | none => typeSize G U τ - ∑ c ∈ J, cCounts₀ c τ
              else 0 } : WordDescription U (Option (Fin k))) :=
    ite_eq_left_iff.mpr fun hn ↦ (hn hτ_le).elim
  rw [hite]; congr 1; ext u
  · rfl
  · rename_i l; rename' u => τ; dsimp only; split_ifs with hτ
    · cases l with
      | some c =>
        dsimp only; split_ifs with hcJ
        · simp [cCounts₀, hcJ, hτ]
        · exact ((hvalid.2.2.2 c hcJ).2 τ).symm
      | none =>
        have hsum_opt := hvalid.1 τ hτ; rw [Fintype.sum_option] at hsum_opt
        have hsum_all : (∑ c : Fin k, C.counts τ (some c)) = ∑ c ∈ J, C.counts τ (some c) :=
          (Finset.sum_subset (Finset.subset_univ J) fun c _ hcJ ↦ (hvalid.2.2.2 c hcJ).2 τ).symm
        have heq : ∑ c ∈ J, cCounts₀ c τ = ∑ c ∈ J, C.counts τ (some c) :=
          Finset.sum_congr rfl fun c hcJ ↦ by simp [cCounts₀, hcJ, hτ]
        dsimp only; omega
    · exact (hvalid.2.1 τ hτ l).symm

/-- Enumerates all proper collapsed descriptions `C` (`IsProperCollapsedDesc G U J m' C`). -/
noncomputable def enumProperCollapsedDescs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {k : ℕ} (J : Finset (Fin k))
    (m' : Fin k → ℕ) : List (WordDescription U (Option (Fin k))) :=
  (enumValidCollapsedDescs G U J m').filter fun C ↦ decide (IsProperCollapsedDesc G U J m' C)

lemma enumProperCollapsedDescs_length_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {k : ℕ} (J : Finset (Fin k))
    (m' : Fin k → ℕ) :
    (enumProperCollapsedDescs G U J m').length ≤
      (#J + 1) ^ #U * (max 1 #(nonemptyTypes G U)) ^ (∑ c ∈ J, m' c) :=
  (List.length_filter_le _ _).trans (enumValidCollapsedDescs_length_le G U J m')

lemma enumProperCollapsedDescs_sound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {k : ℕ} (J : Finset (Fin k))
    (m' : Fin k → ℕ) {C : WordDescription U (Option (Fin k))}
    (hmem : C ∈ enumProperCollapsedDescs G U J m') :
    IsProperCollapsedDesc G U J m' C :=
  decide_eq_true_eq.mp (List.mem_filter.mp hmem).2

lemma enumProperCollapsedDescs_complete {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {k : ℕ} (J : Finset (Fin k))
    (m' : Fin k → ℕ) {C : WordDescription U (Option (Fin k))}
    (hprop : IsProperCollapsedDesc G U J m' C) :
    C ∈ enumProperCollapsedDescs G U J m' :=
  List.mem_filter.mpr ⟨enumValidCollapsedDescs_complete G U J m' hprop.1,
    decide_eq_true_eq.mpr hprop⟩

private lemma foldl_min_assoc (a b : ℕ) :
    ∀ (l : List ℕ), l.foldl min (min a b) = min a (l.foldl min b)
  | [] => rfl
  | x :: xs => by
    simp only [List.foldl_cons]
    have hassoc : min (min a b) x = min a (min b x) := Nat.min_assoc a b x
    rw [hassoc, foldl_min_assoc]

/-- Helper relating `List.foldl min` to `Finset.inf'`. -/
private lemma foldl_min_eq_inf' {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ (xs : List α) (x : α),
      (xs.map f).foldl min (f x) = (x :: xs).toFinset.inf' (by simp) f
  | [], x => by simp
  | y :: ys, x => by
    simp only [List.map_cons, List.foldl_cons]
    rw [foldl_min_assoc, foldl_min_eq_inf' f ys y]
    simp only [List.toFinset_cons]
    exact (Finset.inf'_insert (H := by simp) f).symm

/-- Helper relating `List.foldl max 0` to `Finset.sup`. -/
private lemma foldl_max_eq_sup {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ (l : List α) (acc : ℕ), l.foldl (fun a x ↦ max a (f x)) acc = max acc (l.toFinset.sup f)
  | [], _ => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.toFinset_cons, Finset.sup_insert]
    rw [foldl_max_eq_sup f xs (max acc (f x))]; omega

/-- Evaluates `repairRadiusOf G k m` from source valid collapsed descriptions and target proper
collapsed descriptions. -/
def evalRepairRadiusFromDescs {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) {k : ℕ}
    (srcDescs tgtDescs : List (WordDescription U (Option (Fin k)))) : ℕ :=
  srcDescs.foldl (fun acc A ↦
    max acc (match tgtDescs.map (descriptionDist G U A) with
      | [] => 0
      | d :: ds => ds.foldl min d)) 0

lemma evalRepairRadiusFromDescs_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U : Finset V} (hclique : G.IsClique (Uᶜ : Set V))
    {k : ℕ} {m : Fin k → ℕ} (hm_pos : ∀ c, 1 ≤ m c)
    (hm_sum : ∑ c : Fin k, m c = Fintype.card V) (hm : m ∈ feasibleProfilesOf G k) :
    let N := univ.filter fun c : Fin k ↦ 2 ≤ m c
    evalRepairRadiusFromDescs G U
      (enumValidCollapsedDescs G U N m) (enumProperCollapsedDescs G U N m) =
      repairRadiusOf G k m := by
  intro N
  have hsing : ∀ c ∉ N, m c = 1 := fun c hc ↦ by
    have := hm_pos c; simp [N] at hc; omega
  have hJ : ∀ c : Fin k, 2 ≤ m c ∨ 2 ≤ m c → c ∈ N := fun c h ↦
    mem_filter.mpr ⟨mem_univ _, by omega⟩
  let validSrc := (enumValidCollapsedDescs G U N m).toFinset
  let validTgt := (enumProperCollapsedDescs G U N m).toFinset
  have hsrc_iff : ∀ A, A ∈ validSrc ↔ IsValidCollapsedDesc G U N m A := fun A ↦ by
    simp only [validSrc, List.mem_toFinset]
    exact ⟨enumValidCollapsedDescs_sound G U N m, enumValidCollapsedDescs_complete G U N m⟩
  have htgt_iff : ∀ C, C ∈ validTgt ↔ IsProperCollapsedDesc G U N m C := fun C ↦ by
    simp only [validTgt, List.mem_toFinset]
    exact ⟨enumProperCollapsedDescs_sound G U N m, enumProperCollapsedDescs_complete G U N m⟩
  let inner : WordDescription U (Option (Fin k)) → ℕ := fun A ↦
    match (enumProperCollapsedDescs G U N m).map (descriptionDist G U A) with
    | [] => 0
    | d :: ds => ds.foldl min d
  have hinner_eq : ∀ (A : WordDescription U (Option (Fin k))) (hne : validTgt.Nonempty),
      inner A = validTgt.inf' hne fun C ↦ descriptionDist G U A C := fun A hne ↦ by
    dsimp only [inner]
    cases hlist : enumProperCollapsedDescs G U N m with
    | nil =>
      have hemp : validTgt = ∅ := by dsimp [validTgt]; rw [hlist]; rfl
      rcases hne with ⟨x, hx⟩; rw [hemp] at hx; cases hx
    | cons x xs =>
      simp only [List.map_cons]
      have hset : validTgt = (x :: xs).toFinset := by dsimp [validTgt]; rw [hlist]
      simp only [hset]
      exact foldl_min_eq_inf' (descriptionDist G U A) xs x
  have heval_fold : evalRepairRadiusFromDescs G U
      (enumValidCollapsedDescs G U N m) (enumProperCollapsedDescs G U N m) =
      validSrc.sup inner := by
    dsimp only [evalRepairRadiusFromDescs]; rw [foldl_max_eq_sup inner, Nat.zero_max]
  rw [heval_fold]; apply le_antisymm
  · refine Finset.sup_le fun A hA ↦ ?_
    obtain ⟨w, hw_prof, hwA⟩ :=
      exists_wordClass_of_isValidCollapsedDesc G U hm_sum hsing ((hsrc_iff A).mp hA)
    obtain ⟨hne, hdist_eq⟩ := minProperDistWithProfile_eq_inf_collapsedDesc
      hclique hm_pos hm_pos hm_sum hJ hw_prof hm validTgt htgt_iff
    rw [hinner_eq A hne, ← hwA, ← hdist_eq]
    exact Finset.le_sup ((mem_wordClass_iff G k m w).mpr hw_prof)
  · refine Finset.sup_le fun w hw ↦ ?_
    have hw_prof : profile w = m := (mem_wordClass_iff G k m w).mp hw
    let Aw := descriptionOf G U (collapseSingletons N w)
    have hAw_mem : Aw ∈ validSrc :=
      (hsrc_iff Aw).mpr (isValidCollapsedDesc_of_profile G U hw_prof)
    obtain ⟨hne, hdist_eq⟩ := minProperDistWithProfile_eq_inf_collapsedDesc
      hclique hm_pos hm_pos hm_sum hJ hw_prof hm validTgt htgt_iff
    rw [hdist_eq, ← hinner_eq Aw hne]; exact Finset.le_sup hAw_mem

private lemma sum_getD_le_sum (μ : List ℕ) (k : ℕ) :
    ∑ c : Fin k, μ.getD c.1 0 ≤ μ.sum := by
  rw [← List.sum_ofFn]
  by_cases hlk : k ≤ μ.length
  · have htake : List.ofFn (fun c : Fin k ↦ μ.getD c.1 0) = μ.take k := by
      refine List.ext_getElem (by simp; omega) fun i hi1 _ ↦ ?_
      have hilt : i < μ.length := by simp at hi1; omega
      simp only [List.getElem_ofFn, List.getElem_take]
      exact getD_lt μ i hilt
    rw [htake]
    have htd := congrArg List.sum (List.take_append_drop k μ)
    rw [List.sum_append] at htd; omega
  · have happ : List.ofFn (fun c : Fin k ↦ μ.getD c.1 0) =
        μ ++ List.replicate (k - μ.length) 0 := by
      refine List.ext_getElem (by simp; omega) fun i hi1 _ ↦ ?_
      simp only [List.getElem_ofFn, List.getElem_append, List.getElem_replicate]
      split_ifs with hlt
      · exact getD_lt μ i hlt
      · exact getD_ge μ i (Nat.not_lt.mp hlt)
    rw [happ, List.sum_append, List.sum_replicate, smul_eq_mul, Nat.mul_zero, Nat.add_zero]

private lemma sum_getD_eq_sum_of_length_le {μ : List ℕ} {k : ℕ} (hlen : μ.length ≤ k) :
    ∑ c : Fin k, μ.getD c.1 0 = μ.sum := by
  rw [← List.sum_ofFn]
  have happ : List.ofFn (fun c : Fin k ↦ μ.getD c.1 0) =
      μ ++ List.replicate (k - μ.length) 0 := by
    refine List.ext_getElem (by simp; omega) fun i hi1 _ ↦ ?_
    simp only [List.getElem_ofFn, List.getElem_append, List.getElem_replicate]
    split_ifs with hlt
    · exact getD_lt μ i hlt
    · exact getD_ge μ i (Nat.not_lt.mp hlt)
  rw [happ, List.sum_append, List.sum_replicate, smul_eq_mul, Nat.mul_zero, Nat.add_zero]

/-- Evaluates the repair radius contribution of a single excess partition `μ` (`0` if `μ.length > k`
or if the resulting profile has no proper collapsed description). -/
noncomputable def evalVillainyPartition {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (k : ℕ) (μ : List ℕ) : ℕ :=
  if μ.length ≤ k then
    let m := profileOfExcess k μ
    let N := univ.filter fun c : Fin k ↦ 2 ≤ m c
    let tgtDescs := enumProperCollapsedDescs G U N m
    if tgtDescs.isEmpty then 0
    else evalRepairRadiusFromDescs G U (enumValidCollapsedDescs G U N m) tgtDescs
  else 0

/-- **Proposition 5.8 (FPT algorithm for `B(G)`)**: Computes chromatic villainy $B(G)$ when
$V(G) \setminus U$ is a clique. -/
noncomputable def computeVillainyCocover {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  let n := Fintype.card V
  if n = 0 then 0
  else
    let k := computeChromaticNumberCocover G U
    (intPartitions (n - k)).foldl (fun acc μ ↦ max acc (evalVillainyPartition G U k μ)) 0

/-- **Proposition 5.8 (, ordinary villainy correctness)**: When `Uᶜ` is a
clique, `computeVillainyCocover G U = villainy G`. -/
theorem computeVillainyCocover_eq {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (hclique : G.IsClique (Uᶜ : Set V)) :
    computeVillainyCocover G U = villainy G := by
  dsimp only [computeVillainyCocover]; split_ifs with hn0
  · exact (Nat.eq_zero_of_le_zero (hn0 ▸ villainy_le_card G)).symm
  · have hneV : Nonempty V := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hn0)
    have hk : computeChromaticNumberCocover G U = G.chromaticNumber.toNat :=
      computeChromaticNumberCocover_eq G U hclique
    rw [villainy_eq_sup_of_chromaticNumber_toNat G rfl]
    let k := G.chromaticNumber.toNat
    have hk_le_n : k ≤ Fintype.card V :=
      (ENat.toNat_le_toNat G.chromaticNumber_le_card (ENat.natCast_ne_top _)).trans_eq
        (ENat.toNat_natCast _)
    simp only [show computeChromaticNumberCocover G U = k from hk]
    rw [foldl_max_eq_sup (evalVillainyPartition G U k), Nat.zero_max]
    apply le_antisymm
    · refine Finset.sup_le fun μ hμ ↦ ?_
      rw [List.mem_toFinset] at hμ
      dsimp only [evalVillainyPartition]; split_ifs with hlen htgt
      · exact Nat.zero_le _
      · obtain ⟨hμ_sum, _, _⟩ := intPartitionsAux_sound _ _ hμ
        let m := profileOfExcess k μ
        let N := univ.filter fun c : Fin k ↦ 2 ≤ m c
        have hm_pos : ∀ c, 1 ≤ m c := fun c ↦ by dsimp [m, profileOfExcess]; omega
        have hm_sum : ∑ c : Fin k, m c = Fintype.card V := by
          dsimp [m, profileOfExcess]; rw [Finset.sum_add_distrib, sum_getD_eq_sum_of_length_le hlen]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          omega
        have hsing : ∀ c ∉ N, m c = 1 := fun c hc ↦ by
          have := hm_pos c; simp [N] at hc; omega
        cases hlist : enumProperCollapsedDescs G U N m with
        | nil => rw [hlist] at htgt; simp at htgt
        | cons C₀ _ =>
          have hC₀ : C₀ ∈ enumProperCollapsedDescs G U N m := by
            rw [hlist]; exact List.mem_cons_self
          obtain ⟨y₀, hy₀, _⟩ :=
            (exists_properClassOf_iff_isProperCollapsedDesc hclique hm_sum hsing C₀).mpr
              (enumProperCollapsedDescs_sound G U N m hC₀)
          have hm_feas : m ∈ feasibleProfilesOf G k :=
            (mem_feasibleProfilesOf_iff G k m).mpr ⟨y₀, (mem_properClassOf_iff G k m y₀).mp hy₀⟩
          rw [← hlist, evalRepairRadiusFromDescs_eq hclique hm_pos hm_sum hm_feas]
          exact Finset.le_sup hm_feas
      · exact Nat.zero_le _
    · refine Finset.sup_le fun m hm ↦ ?_
      have hm_pos : ∀ c, 1 ≤ m c := feasible_profile_pos G hm
      have hm_sum : ∑ c : Fin k, m c = Fintype.card V :=
        sum_eq_card_of_mem_allProfiles (feasibleProfilesOf_subset_allProfiles G k hm)
      obtain ⟨μ, hμ_mem, hlen, π, hπ_eq⟩ := exists_perm_profileOfExcess hm_pos hm_sum
      let m₀ := profileOfExcess k μ
      have hm₀_feas : m₀ ∈ feasibleProfilesOf G k := by
        obtain ⟨y, hy⟩ := (mem_feasibleProfilesOf_iff G k m).mp hm
        let y' : G.Coloring (Fin k) := Coloring.mk (fun v ↦ π (y v)) fun huv ↦
          π.injective.ne (y.valid huv)
        refine (mem_feasibleProfilesOf_iff G k m₀).mpr ⟨y', funext fun c ↦ ?_⟩
        have hbij : (univ.filter fun v : V ↦ π (y v) = c) =
            univ.filter fun v : V ↦ y v = π.symm c := by
          ext v; simp only [mem_filter, mem_univ, true_and]; exact (Equiv.eq_symm_apply π).symm
        change #(univ.filter fun v : V ↦ π (y v) = c) = m₀ c
        rw [hbij, ← profile_def, hy, hπ_eq (π.symm c), Equiv.apply_symm_apply]
      let N₀ := univ.filter fun c : Fin k ↦ 2 ≤ m₀ c
      have hm₀_pos : ∀ c, 1 ≤ m₀ c := fun c ↦ by dsimp [m₀, profileOfExcess]; omega
      have hm₀_sum : ∑ c : Fin k, m₀ c = Fintype.card V := by
        calc ∑ c : Fin k, m₀ c = ∑ c : Fin k, m₀ (π c) := (Equiv.sum_comp π m₀).symm
          _ = ∑ c : Fin k, m c := Finset.sum_congr rfl fun c _ ↦ (hπ_eq c).symm
          _ = Fintype.card V := hm_sum
      have hsing₀ : ∀ c ∉ N₀, m₀ c = 1 := fun c hc ↦ by
        have := hm₀_pos c; simp [N₀] at hc; omega
      obtain ⟨y₀, hy₀⟩ := (mem_feasibleProfilesOf_iff G k m₀).mp hm₀_feas
      have hC₀_mem : descriptionOf G U (collapseSingletons N₀ y₀) ∈
          enumProperCollapsedDescs G U N₀ m₀ :=
        enumProperCollapsedDescs_complete G U N₀ m₀
          ((exists_properClassOf_iff_isProperCollapsedDesc hclique hm₀_sum hsing₀ _).mp
            ⟨y₀, (mem_properClassOf_iff G k m₀ y₀).mpr hy₀, rfl⟩)
      have hnot_empty : (enumProperCollapsedDescs G U N₀ m₀).isEmpty = false := by
        cases hlist : enumProperCollapsedDescs G U N₀ m₀ with
        | nil => rw [hlist] at hC₀_mem; cases hC₀_mem
        | cons _ _ => rfl
      have hrad_eq : repairRadiusOf G k m = repairRadiusOf G k m₀ := by
        have h := repairRadiusOf_comp_perm G k π.symm m₀
        have heq : (fun c ↦ m₀ (π.symm.symm c)) = m := funext fun c ↦ (hπ_eq c).symm
        rwa [heq] at h
      have heval_μ : evalVillainyPartition G U k μ = repairRadiusOf G k m₀ := by
        by_cases hlen' : μ.length ≤ k
        · dsimp only [evalVillainyPartition]; simp only [hlen', ↓reduceIte]
          change (if (enumProperCollapsedDescs G U N₀ m₀).isEmpty then 0
            else evalRepairRadiusFromDescs G U (enumValidCollapsedDescs G U N₀ m₀)
              (enumProperCollapsedDescs G U N₀ m₀)) = repairRadiusOf G k m₀
          rw [hnot_empty]
          exact evalRepairRadiusFromDescs_eq hclique hm₀_pos hm₀_sum hm₀_feas
        · exact (hlen' hlen).elim
      rw [hrad_eq, ← heval_μ]
      exact Finset.le_sup (List.mem_toFinset.mpr hμ_mem)

/-- Step count for a single excess partition `μ` in `computeVillainyCocover`. -/
noncomputable def villainyPartitionSteps {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (k : ℕ) (μ : List ℕ) : ℕ :=
  if μ.length ≤ k then
    let m := profileOfExcess k μ
    let N := univ.filter fun c : Fin k ↦ 2 ≤ m c
    (enumValidCollapsedDescs G U N m).length *
      ((enumProperCollapsedDescs G U N m).length * (Fintype.card V + 1) ^ 2 + 1) + 1
  else 1

/-- Explicit step count for `computeVillainyCocover`. -/
noncomputable def cocoverAlgorithmSteps {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  let n := Fintype.card V
  let k := computeChromaticNumberCocover G U
  chromaticNumberCocoverSteps G U +
    (intPartitions (n - k)).foldl (fun acc μ ↦ acc + villainyPartitionSteps G U k μ) 0 + 1

/-- Explicit FPT bound $f(s, e) = 16 \cdot 2^{10se + 10(s+e)(\lfloor \log_2(s+e+2) \rfloor + 1)}$
from **Proposition 5.8**. -/
def cocoverFptBound (s e : ℕ) : ℕ :=
  16 * 2 ^ (10 * s * e + 10 * (s + e) * (Nat.log 2 (s + e + 2) + 1))

/-- **Proposition 5.8 (, FPT step bound)**:
`cocoverAlgorithmSteps G U ≤ cocoverFptBound s e * (n + 1) ^ 4` whenever `#U ≤ s` and
`n - χ(G) ≤ e`. -/
theorem cocoverAlgorithmSteps_le {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (hclique : G.IsClique (Uᶜ : Set V)) {s e : ℕ}
    (hs : #U ≤ s) (he : Fintype.card V - G.chromaticNumber.toNat ≤ e) :
    cocoverAlgorithmSteps G U ≤ cocoverFptBound s e * (Fintype.card V + 1) ^ 4 := by
  let n := Fintype.card V
  have hd_le : n - computeChromaticNumberCocover G U ≤ e := by
    rw [computeChromaticNumberCocover_eq G U hclique]; exact he
  let L := Nat.log 2 (s + e + 2) + 1
  have hlog_s : Nat.log 2 (s + 2) + 1 ≤ L :=
    Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have h2e1_le : 2 * e + 1 ≤ 2 ^ (2 * L) := by
    have he1 : e + 1 ≤ 2 ^ L :=
      (Nat.lt_of_lt_of_le (by omega)
        (Nat.lt_pow_succ_log_self (by omega : 1 < 2) (s + e + 2)).le).le
    calc 2 * e + 1 ≤ 2 * (e + 1) := by omega
      _ ≤ 2 * 2 ^ L := Nat.mul_le_mul_left 2 he1
      _ = 2 ^ (L + 1) := (pow_succ' 2 L).symm
      _ ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by omega) (by omega)
  have htypes_le : max 1 #(nonemptyTypes G U) ≤ 2 ^ s :=
    max_le (Nat.one_le_pow s 2 (by omega))
      ((card_nonemptyTypes_le G U).trans (Nat.pow_le_pow_right (by omega) hs))
  let E := 10 * s * e + 10 * (s + e) * L
  let M := 2 ^ (2 * s * L + 2 * s * e)
  let stepB := 4 * 2 ^ (4 * s * L + 4 * s * e) * (n + 1) ^ 2
  have hdesc_le : ∀ (k : ℕ) (μ : List ℕ),
      μ ∈ intPartitions (n - computeChromaticNumberCocover G U) → μ.length ≤ k →
      let m := profileOfExcess k μ
      let N := univ.filter fun c : Fin k ↦ 2 ≤ m c
      (enumValidCollapsedDescs G U N m).length ≤ M := by
    intro k μ hμ hlen_k m N
    obtain ⟨hμ_sum, _, hμ_len⟩ := intPartitionsAux_sound _ _ hμ
    have hN_sub : N ⊆ (Finset.range μ.length).attach.image
        (fun i ↦ ⟨i.1, (Finset.mem_range.mp i.2).trans_le hlen_k⟩) := by
      intro c hc; have h2 : 2 ≤ m c := (mem_filter.mp hc).2; dsimp [m, profileOfExcess] at h2
      have hlt : c.1 < μ.length := by
        by_contra hge; rw [getD_ge μ c.1 (Nat.not_lt.mp hge)] at h2; omega
      exact Finset.mem_image.mpr
        ⟨⟨c.1, Finset.mem_range.mpr hlt⟩, Finset.mem_attach _ _, Fin.ext rfl⟩
    have hN_card : #N ≤ e :=
      ((Finset.card_le_card hN_sub).trans Finset.card_image_le).trans
        (by rw [Finset.card_attach, Finset.card_range]; exact hμ_len.trans hd_le)
    have hsum_N : ∑ c ∈ N, m c ≤ 2 * e := by
      have hsplit : ∑ c ∈ N, m c = (∑ c ∈ N, (m c - 1)) + ∑ _c ∈ N, 1 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c hc ↦ by have := (mem_filter.mp hc).2; omega
      have hex_le : ∑ c ∈ N, (m c - 1) ≤ μ.sum :=
        (Finset.sum_le_sum fun c _ ↦ by dsimp [m, profileOfExcess]; omega).trans
          ((Finset.sum_le_sum_of_subset (Finset.subset_univ N)).trans (sum_getD_le_sum μ k))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsplit; omega
    calc (enumValidCollapsedDescs G U N m).length
        ≤ (#N + 1) ^ #U * (max 1 #(nonemptyTypes G U)) ^ (∑ c ∈ N, m c) :=
          enumValidCollapsedDescs_length_le G U N m
      _ ≤ (2 ^ (2 * L)) ^ s * (2 ^ s) ^ (2 * e) := Nat.mul_le_mul
          (((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hs)).trans
            (Nat.pow_le_pow_left h2e1_le s))
          ((Nat.pow_le_pow_left htypes_le _).trans (Nat.pow_le_pow_right (by omega) hsum_N))
      _ = M := by dsimp only [M]; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  have hstep_fold : ∀ (l : List (List ℕ)) (acc : ℕ),
      (∀ μ ∈ l, μ ∈ intPartitions (n - computeChromaticNumberCocover G U)) →
      l.foldl (fun a μ ↦ a + villainyPartitionSteps G U (computeChromaticNumberCocover G U) μ) acc ≤
      acc + l.length * stepB := by
    intro l; induction l with
    | nil => intro acc _; simp
    | cons μ μs ih =>
      intro acc hmem; simp only [List.foldl_cons, List.length_cons]
      refine (ih _ fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)).trans ?_
      have hpos_n : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (by omega)
      have hstep_le : villainyPartitionSteps G U (computeChromaticNumberCocover G U) μ ≤ stepB := by
        dsimp only [villainyPartitionSteps]; split_ifs with hlen_k
        · have h1 := hdesc_le (computeChromaticNumberCocover G U) μ
            (hmem μ List.mem_cons_self) hlen_k
          have h2 : (enumProperCollapsedDescs G U _ _).length ≤ M :=
            (List.length_filter_le _ _).trans h1
          have hsq : M * M = 2 ^ (4 * s * L + 4 * s * e) := by
            dsimp only [M]; rw [← pow_add]; congr 1; ring
          have hge1 : 1 ≤ 2 ^ (4 * s * L + 4 * s * e) * (n + 1) ^ 2 :=
            Nat.mul_pos (Nat.one_le_pow _ 2 (by omega)) hpos_n
          have hge2 : M ≤ 2 ^ (4 * s * L + 4 * s * e) * (n + 1) ^ 2 := by
            have hpow_le : M ≤ 2 ^ (4 * s * L + 4 * s * e) :=
              Nat.pow_le_pow_right (by omega) (by nlinarith)
            calc M ≤ 2 ^ (4 * s * L + 4 * s * e) * 1 := by simpa using hpow_le
              _ ≤ 2 ^ (4 * s * L + 4 * s * e) * (n + 1) ^ 2 := Nat.mul_le_mul_left _ hpos_n
          calc _ ≤ M * (M * (n + 1) ^ 2 + 1) + 1 := by gcongr
            _ ≤ stepB := by dsimp only [stepB]; nlinarith
        · exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.one_le_pow _ 2 (by omega))) hpos_n
      calc _ ≤ acc + stepB + μs.length * stepB :=
            Nat.add_le_add_right (Nat.add_le_add_left hstep_le acc) _
        _ = acc + (μs.length + 1) * stepB := by ring
  have hchr_exp : s * (Nat.log 2 (s + 2) + 1) ≤ E := by
    have hmul : s * (Nat.log 2 (s + 2) + 1) ≤ (s + e) * L :=
      Nat.mul_le_mul (by omega) hlog_s
    dsimp only [E]; nlinarith
  have hchr_le : chromaticNumberCocoverSteps G U ≤ 4 * 2 ^ E * (n + 1) ^ 4 := by
    refine (chromaticNumberCocoverSteps_le G U hs).trans ?_
    exact Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hchr_exp))
  have hpart_len : (intPartitions (n - computeChromaticNumberCocover G U)).length ≤ 2 ^ (2 * e) :=
    (intPartitions_length_le _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hfold_bound :=
    hstep_fold (intPartitions (n - computeChromaticNumberCocover G U)) 0 fun _ h ↦ h
  rw [Nat.zero_add] at hfold_bound
  have hn2_le : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hexp_le : 2 * e + (4 * s * L + 4 * s * e) ≤ E := by
    have hL1 : 1 ≤ L := by omega
    dsimp only [E]; nlinarith
  have hfold_le : (intPartitions (n - computeChromaticNumberCocover G U)).length * stepB + 1 ≤
      8 * 2 ^ E * (n + 1) ^ 4 := by
    calc (intPartitions (n - computeChromaticNumberCocover G U)).length * stepB + 1
        ≤ 2 ^ (2 * e) * (4 * 2 ^ (4 * s * L + 4 * s * e) * (n + 1) ^ 4) + 1 := by
          dsimp only [stepB]; gcongr
      _ = 4 * (2 ^ (2 * e) * 2 ^ (4 * s * L + 4 * s * e)) * (n + 1) ^ 4 + 1 := by ring
      _ ≤ 4 * 2 ^ E * (n + 1) ^ 4 + 4 * 2 ^ E * (n + 1) ^ 4 :=
          Nat.add_le_add (by rw [← pow_add]; gcongr)
            (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.one_le_pow _ 2 (by omega)))
              (Nat.one_le_pow 4 (n + 1) (by omega)))
      _ = 8 * 2 ^ E * (n + 1) ^ 4 := by ring
  dsimp only [cocoverAlgorithmSteps, cocoverFptBound]
  change chromaticNumberCocoverSteps G U +
    (intPartitions (n - computeChromaticNumberCocover G U)).foldl
      (fun acc μ ↦ acc + villainyPartitionSteps G U (computeChromaticNumberCocover G U) μ) 0 + 1 ≤
    16 * 2 ^ E * (n + 1) ^ 4
  linarith

end CocoverAlgorithm

end Papers.arxiv_2610_13556
