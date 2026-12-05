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

public import Papers.arxiv_2610_13556.CocoverPromotedSymm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# FPT Algorithm for Weak Chromatic Villainy by Small Complement Cover (`arXiv:2610.13556`)

Formalizes the weak chromatic villainy $B_{\mathrm{w}}(G)$ part of
**Proposition 5.8** of Jiang, Jiang, Li, Wang, and Zhang
(`arXiv:2610.13556`, Sec. 5.4): given a graph $G$ on $n$ vertices and a subset $U \subseteq V(G)$
of size $|U| \le s$ such that $V(G) \setminus U$ is a clique and $n - \chi(G) \le e$,
`computeWeakVillainyCocover G U` computes $B_{\mathrm{w}}(G)$ in
$2^{O(se + (s+e)\log(s+e+2))}(n+1)^{O(1)}$ elementary steps (`weakCocoverAlgorithmSteps_le`).

## Main declarations

- `Papers.arxiv_2610_13556.enumTargetExcessVecs`: bounded enumeration of target excess vectors on
  a candidate nonsingleton color set $N'$.
- `Papers.arxiv_2610_13556.evalWeakMinProperDist`,
  `Papers.arxiv_2610_13556.evalWeakMinProperDist_eq`: exact evaluation of `minProperDist G k w`
  via promoted-color symmetry and singleton-collapsed descriptions.
- `Papers.arxiv_2610_13556.computeWeakVillainyCocover`,
  `Papers.arxiv_2610_13556.computeWeakVillainyCocover_eq`: exact FPT algorithm for
  $B_{\mathrm{w}}(G)$.
- `Papers.arxiv_2610_13556.weakCocoverAlgorithmSteps`,
  `Papers.arxiv_2610_13556.weakCocoverFptBound`,
  `Papers.arxiv_2610_13556.weakCocoverAlgorithmSteps_le`: explicit FPT step-count upper bound.

## Source correspondence & errata

- `chromatic_villainy_unions_recognition.tex` (`arXiv:2610.13556`),
  Sec. 5.4, Proposition 5.8 (, lines 1681–1759). Errata: None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13556

open SimpleGraph Finset

section WeakCocoverAlgorithm

/-- Enumerates all target excess vectors `ex : Fin k → ℕ` supported on `N'` with `1 ≤ ex c` for
`c ∈ N'` and `∑ c ∈ N', ex c = d`. -/
noncomputable def enumTargetExcessVecs {k : ℕ} (d : ℕ) (N' : Finset (Fin k)) :
    List (Fin k → ℕ) :=
  if d < #N' then []
  else if #N' = 0 then
    if d = 0 then [fun _ ↦ 0] else []
  else
    let nList := N'.toList
    (allFinFuncs (d - #N') nList.length).map fun g c ↦
      if c ∈ N' then
        1 + #(univ.filter fun r : Fin (d - #N') ↦ (g r).1 = nList.idxOf c)
      else 0

lemma enumTargetExcessVecs_length_le {k : ℕ} (d : ℕ) (N' : Finset (Fin k)) :
    (enumTargetExcessVecs d N').length ≤ (max 1 #N') ^ d := by
  dsimp only [enumTargetExcessVecs]
  split_ifs with hlt h0 hd0
  · simp
  · subst hd0; simp
  · simp
  · rw [List.length_map, length_allFinFuncs, Finset.length_toList]
    exact (Nat.pow_le_pow_left (le_max_right _ _) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.sub_le d #N'))

lemma enumTargetExcessVecs_sound {k : ℕ} (d : ℕ) (N' : Finset (Fin k)) {ex : Fin k → ℕ}
    (hmem : ex ∈ enumTargetExcessVecs d N') :
    (∀ c ∈ N', 1 ≤ ex c) ∧ (∀ c ∉ N', ex c = 0) ∧ ∑ c ∈ N', ex c = d := by
  dsimp only [enumTargetExcessVecs] at hmem
  let nList := N'.toList
  split_ifs at hmem with hlt h0 hd0
  · cases hmem
  · subst hd0; simp only [List.mem_singleton] at hmem; subst hmem
    have hemp : N' = ∅ := Finset.card_eq_zero.mp h0; simp [hemp]
  · cases hmem
  · rcases List.mem_map.mp hmem with ⟨g, _, rfl⟩
    refine ⟨fun c hc ↦ by simp [hc], fun c hc ↦ by simp [hc], ?_⟩
    have hfib : (univ : Finset (Fin (d - #N'))) =
        N'.biUnion fun c ↦ univ.filter fun r : Fin (d - #N') ↦ (g r).1 = nList.idxOf c := by
      ext r; simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
      have hlt_r : (g r).1 < nList.length := (g r).2
      exact ⟨nList[(g r).1], Finset.mem_toList.mp (List.getElem_mem hlt_r),
        (list_idxOf_getElem_of_nodup (Finset.nodup_toList _) (g r).1 hlt_r).symm⟩
    have hcard := congrArg Finset.card hfib
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion] at hcard
    · dsimp only [nList] at hcard
      have hsum_simp : ∑ c ∈ N',
          (fun c ↦ if c ∈ N' then
            1 + #{r | (g r).1 = N'.toList.idxOf c} else 0) c =
          #N' + ∑ c ∈ N', #{r | (g r).1 = N'.toList.idxOf c} := by
        have h1 : ∑ c ∈ N',
            (fun c ↦ if c ∈ N' then 1 + #{r | (g r).1 = N'.toList.idxOf c} else 0) c =
            ∑ c ∈ N', (1 + #{r | (g r).1 = N'.toList.idxOf c}) :=
          Finset.sum_congr rfl fun c hc ↦ by dsimp only; simp [hc]
        rw [h1, Finset.sum_add_distrib]; simp
      omega
    · intro c₁ h1 c₂ h2 hne
      refine Finset.disjoint_left.mpr fun r hr1 hr2 ↦ ?_
      have heq1 := (mem_filter.mp hr1).2; have heq2 := (mem_filter.mp hr2).2
      have hlt1 : nList.idxOf c₁ < nList.length :=
        List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr h1)
      have hlt2 : nList.idxOf c₂ < nList.length :=
        List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr h2)
      have hidx_eq : List.idxOf c₁ nList = List.idxOf c₂ nList := heq1.symm.trans heq2
      have hget_eq : nList[List.idxOf c₁ nList] = nList[List.idxOf c₂ nList] := by congr 1
      exact hne ((List.getElem_idxOf hlt1).symm.trans (hget_eq.trans (List.getElem_idxOf hlt2)))

lemma enumTargetExcessVecs_complete {k : ℕ} (d : ℕ) (N' : Finset (Fin k)) {ex : Fin k → ℕ}
    (hpos : ∀ c ∈ N', 1 ≤ ex c) (hzero : ∀ c ∉ N', ex c = 0) (hsum : ∑ c ∈ N', ex c = d) :
    ex ∈ enumTargetExcessVecs d N' := by
  dsimp only [enumTargetExcessVecs]
  let nList := N'.toList
  have hlen : nList.length = #N' := Finset.length_toList _
  have hle_d : #N' ≤ d := by
    calc #N' = ∑ _c ∈ N', 1 := by simp
      _ ≤ ∑ c ∈ N', ex c := Finset.sum_le_sum hpos
      _ = d := hsum
  split_ifs with hlt h0 hd0
  · omega
  · subst hd0; rw [List.mem_singleton]; ext c
    exact hzero c ((Finset.card_eq_zero.mp h0) ▸ notMem_empty c)
  · have hemp : N' = ∅ := Finset.card_eq_zero.mp h0; rw [hemp, Finset.sum_empty] at hsum; omega
  · rw [List.mem_map]
    let m := nList.length
    have hsum_idx : ∑ i : Fin m, (ex nList[i.1] - 1) = d - #N' := by
      have hsub_sum : ∑ c ∈ N', (ex c - 1) = d - #N' := by
        have h1 : ∑ c ∈ N', (ex c - 1) + ∑ _c ∈ N', 1 = ∑ c ∈ N', ex c := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun c hc ↦ by have := hpos c hc; omega
        simp [hsum] at h1; omega
      rw [← hsub_sum]
      refine Finset.sum_bij (fun (i : Fin m) _ ↦ nList[i.1])
        (fun i _ ↦ Finset.mem_toList.mp (List.getElem_mem i.2))
        (fun _ _ _ _ heq ↦ Fin.ext ((List.Nodup.getElem_inj_iff (Finset.nodup_toList _)).mp heq))
        (fun c hc ↦ ?_) (fun _ _ ↦ rfl)
      have hidx := List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr hc)
      exact ⟨⟨nList.idxOf c, hidx⟩, mem_univ _, List.getElem_idxOf hidx⟩
    let e : Fin (d - #N') ≃ Σ i : Fin m, Fin (ex nList[i.1] - 1) :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_sigma, hsum_idx])
    let g : Fin (d - #N') → Fin m := fun r ↦ (e r).1
    refine ⟨g, mem_allFinFuncs g, funext fun c ↦ ?_⟩
    by_cases hc : c ∈ N'
    · simp only [hc, ↓reduceIte]
      have hidx_lt : nList.idxOf c < m := List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr hc)
      let i₀ : Fin m := ⟨nList.idxOf c, hidx_lt⟩
      have hbij : #(univ.filter fun r : Fin (d - #N') ↦ (g r).1 = nList.idxOf c) =
          ex nList[i₀.1] - 1 := by
        rw [← Fintype.card_fin (ex nList[i₀.1] - 1)]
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
          · ext; exact congrArg (fun t : Σ i : Fin m, Fin (ex nList[i.1] - 1) ↦ t.2.1)
              (e.apply_symm_apply ⟨i₀, j⟩)
      dsimp only [i₀] at hbij
      have hget_idx : nList[List.idxOf c nList] = c := List.getElem_idxOf hidx_lt
      rw [hget_idx] at hbij; dsimp only [nList] at hbij; have := hpos c hc; omega
    · simp only [hc, ↓reduceIte]; exact (hzero c hc).symm

/-- Enumerates all valid outside promoted-star count vectors `h` with `∑ τ, h τ ≤ d` and
`h τ ≤ #((typeClass G U τ).filter fun v ↦ w v ∉ N)`. -/
noncomputable def enumPromotedOutsideVecs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {k : ℕ} (N : Finset (Fin k))
    (w : V → Fin k) (d : ℕ) : List (Finset V → ℕ) :=
  ((List.range (d + 1)).flatMap (enumOutsideCountVecs G U)).filter fun h ↦
    decide (∀ τ ∈ nonemptyTypes G U, h τ ≤ #((typeClass G U τ).filter fun v ↦ w v ∉ N))

/-- Evaluates `minProperDist G k w` for a fixed full-color source word `w` by minimizing over all
canonical target profiles `(N₁, P_U, h, ex)` and proper target collapsed descriptions. -/
noncomputable def evalWeakMinProperDist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {k : ℕ} (N : Finset (Fin k))
    (w : V → Fin k) : ℕ :=
  let d := Fintype.card V - k
  let starU := U.attach.filter fun u : U ↦ w u.1 ∉ N
  let hVecs := enumPromotedOutsideVecs G U N w d
  let dists : List ℕ :=
    N.powerset.toList.flatMap fun N₁ ↦
      starU.powerset.toList.flatMap fun P_U ↦
        hVecs.flatMap fun h ↦
          let N' := N₁ ∪ promotedColorsOf G U N w P_U h
          let J := N ∪ N'
          let wJ := descriptionOf G U (collapseSingletons J w)
          (enumTargetExcessVecs d N').filterMap fun ex ↦
            let m' : Fin k → ℕ := fun c ↦ if c ∈ N' then 1 + ex c else 1
            match (enumProperCollapsedDescs G U J m').map (descriptionDist G U wJ) with
            | [] => none
            | d₀ :: ds => some (ds.foldl min d₀)
  match dists with
  | [] => 0
  | d₀ :: ds => ds.foldl min d₀

private lemma foldl_min_assoc_w (a b : ℕ) :
    ∀ (l : List ℕ), l.foldl min (min a b) = min a (l.foldl min b)
  | [] => rfl
  | x :: xs => by
    simp only [List.foldl_cons]
    have hassoc : min (min a b) x = min a (min b x) := Nat.min_assoc a b x
    rw [hassoc, foldl_min_assoc_w]

private lemma foldl_min_eq_inf'_w {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ (xs : List α) (x : α),
      (xs.map f).foldl min (f x) = (x :: xs).toFinset.inf' (by simp) f
  | [], x => by simp
  | y :: ys, x => by
    simp only [List.map_cons, List.foldl_cons]
    rw [foldl_min_assoc_w, foldl_min_eq_inf'_w f ys y]
    simp only [List.toFinset_cons]
    exact (Finset.inf'_insert (H := by simp) f).symm

private def listMinOrZero_w : List ℕ → ℕ
  | [] => 0
  | d₀ :: ds => ds.foldl min d₀

private lemma foldl_min_list_eq_inf' (l : List ℕ) (hne : l ≠ []) :
    listMinOrZero_w l =
      l.toFinset.inf' (by
        cases l with
        | nil => exact (hne rfl).elim
        | cons x _ => exact ⟨x, List.mem_toFinset.mpr List.mem_cons_self⟩) id := by
  cases l with
  | nil => exact (hne rfl).elim
  | cons d₀ ds =>
    have hmap : ds.map id = ds := List.map_id ds
    have h := foldl_min_eq_inf'_w id ds d₀
    rwa [hmap] at h

/-- Correctness of `evalWeakMinProperDist`: when `G.IsClique (Uᶜ : Set V)`, `k ≤ Fintype.card V`,
`G.Colorable k`, and `w` has profile `m` (singleton outside `N`), `evalWeakMinProperDist G U N w =
minProperDist G k w`. -/
theorem evalWeakMinProperDist_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} (hclique : G.IsClique (Uᶜ : Set V))
    {k : ℕ} (hk_le : k ≤ Fintype.card V) (hc : G.Colorable k)
    {N : Finset (Fin k)} {m : Fin k → ℕ} (hm_pos : ∀ c, 1 ≤ m c)
    (hm_sum : ∑ c : Fin k, m c = Fintype.card V) (hsing : ∀ c ∉ N, m c = 1)
    {w : V → Fin k} (hw : profile w = m) :
    evalWeakMinProperDist G U N w = minProperDist G k w := by
  have _ := hk_le
  let d := Fintype.card V - k
  let starU := U.attach.filter fun u : U ↦ w u.1 ∉ N
  let hVecs := enumPromotedOutsideVecs G U N w d
  let dists : List ℕ :=
    N.powerset.toList.flatMap fun N₁ ↦
      starU.powerset.toList.flatMap fun P_U ↦
        hVecs.flatMap fun h ↦
          let N' := N₁ ∪ promotedColorsOf G U N w P_U h
          let J := N ∪ N'
          let wJ := descriptionOf G U (collapseSingletons J w)
          (enumTargetExcessVecs d N').filterMap fun ex ↦
            let m' : Fin k → ℕ := fun c ↦ if c ∈ N' then 1 + ex c else 1
            match (enumProperCollapsedDescs G U J m').map (descriptionDist G U wJ) with
            | [] => none
            | d₀ :: ds => some (ds.foldl min d₀)
  have hdists_sound : ∀ val ∈ dists, minProperDist G k w ≤ val := by
    intro val hval
    dsimp only [dists] at hval
    rw [List.mem_flatMap] at hval; rcases hval with ⟨N₁, _, hval⟩
    rw [List.mem_flatMap] at hval; rcases hval with ⟨P_U, _, hval⟩
    rw [List.mem_flatMap] at hval; rcases hval with ⟨h, _, hval⟩
    rw [List.mem_filterMap] at hval; rcases hval with ⟨ex, hex_mem, hsome⟩
    let N' := N₁ ∪ promotedColorsOf G U N w P_U h
    let J := N ∪ N'
    let wJ := descriptionOf G U (collapseSingletons J w)
    let m' : Fin k → ℕ := fun c ↦ if c ∈ N' then 1 + ex c else 1
    obtain ⟨hex_pos, _, hex_sum⟩ := enumTargetExcessVecs_sound d N' hex_mem
    have hm'_pos : ∀ c, 1 ≤ m' c := fun c ↦ by dsimp only [m']; split_ifs <;> omega
    have hm'_sum : ∑ c : Fin k, m' c = Fintype.card V := by
      have hsplit : ∑ c : Fin k, m' c = ∑ c ∈ N', (1 + ex c) + ∑ _c ∈ univ \ N', 1 := by
        have h1 : ∑ c : Fin k, m' c = ∑ c ∈ N', m' c + ∑ c ∈ univ \ N', m' c :=
          ((Finset.sum_sdiff (Finset.subset_univ N')).symm).trans (Nat.add_comm _ _)
        rw [h1]
        congr 1
        · exact Finset.sum_congr rfl fun c hc ↦ by simp [m', hc]
        · exact Finset.sum_congr rfl fun c hc ↦ by
            have hcN' : c ∉ N' := (mem_sdiff.mp hc).2
            simp [m', hcN']
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.sum_const, smul_eq_mul, mul_one, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, hex_sum] at hsplit
      have hN'_le : #N' ≤ k := (Finset.card_le_univ N').trans_eq (Fintype.card_fin k)
      omega
    have hsing_J : ∀ c ∉ J, m' c = 1 := fun c hcJ ↦ by
      have hcN' : c ∉ N' := fun h ↦ hcJ (mem_union.mpr (Or.inr h))
      simp [m', hcN']
    have hJ_hyp : ∀ c : Fin k, 2 ≤ m c ∨ 2 ≤ m' c → c ∈ J := fun c h2 ↦ by
      rcases h2 with h2m | h2m'
      · apply mem_union.mpr; left; by_contra hcN; have := hsing c hcN; omega
      · apply mem_union.mpr; right; by_contra hcN'; simp [m', hcN'] at h2m'
    cases hlist : enumProperCollapsedDescs G U J m' with
    | nil => rw [hlist] at hsome; simp at hsome
    | cons C₀ Cs =>
      rw [hlist, List.map_cons] at hsome
      have hval_eq :
          (Cs.map (descriptionDist G U wJ)).foldl min (descriptionDist G U wJ C₀) = val :=
        Option.some.inj hsome
      have hC₀ : C₀ ∈ enumProperCollapsedDescs G U J m' := by rw [hlist]; exact List.mem_cons_self
      obtain ⟨y₀, hy₀, _⟩ :=
        (exists_properClassOf_iff_isProperCollapsedDesc hclique hm'_sum hsing_J C₀).mpr
          (enumProperCollapsedDescs_sound G U J m' hC₀)
      have hm'_feas : m' ∈ feasibleProfilesOf G k :=
        (mem_feasibleProfilesOf_iff G k m').mpr ⟨y₀, (mem_properClassOf_iff G k m' y₀).mp hy₀⟩
      have hvalidC : ∀ C, C ∈ (C₀ :: Cs).toFinset ↔ IsProperCollapsedDesc G U J m' C := fun C ↦ by
        rw [← hlist, List.mem_toFinset]
        exact ⟨enumProperCollapsedDescs_sound G U J m', enumProperCollapsedDescs_complete G U J m'⟩
      have hdist_eq : minProperDistWithProfile G k m' w = val := by
        obtain ⟨_, hmin_eq⟩ := minProperDistWithProfile_eq_inf_collapsedDesc hclique hm_pos hm'_pos
          hm'_sum hJ_hyp hw hm'_feas (C₀ :: Cs).toFinset hvalidC
        rw [hmin_eq, ← hval_eq]
        exact (foldl_min_eq_inf'_w (descriptionDist G U wJ) Cs C₀).symm
      rw [← hdist_eq]
      exact minProperDist_le_minProperDistWithProfile hm'_feas w
  obtain ⟨y, hy_dist⟩ := exists_coloring_hammingDist_eq_minProperDist hc w
  obtain ⟨N₁, hN₁_mem, P_U, hPU_mem, h, hh_sum, hh_zero, hh_le, y', hy'_dist, hN'_eq⟩ :=
    exists_promoted_symm_coloring hclique hm_pos hsing hw hy_dist
  let N' := N₁ ∪ promotedColorsOf G U N w P_U h
  let J := N ∪ N'
  let m' : Fin k → ℕ := profile (y' : V → Fin k)
  let ex : Fin k → ℕ := fun c ↦ if c ∈ N' then m' c - 1 else 0
  have hh_mem : h ∈ hVecs := by
    dsimp only [hVecs, enumPromotedOutsideVecs]
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨∑ τ ∈ nonemptyTypes G U, h τ,
      List.mem_range.mpr (Nat.lt_succ_of_le hh_sum),
      enumOutsideCountVecs_complete G U _ rfl hh_zero⟩, decide_eq_true_eq.mpr hh_le⟩
  have hm'_pos : ∀ c : Fin k, 1 ≤ m' c :=
    coloring_profile_pos_of_minProperDist (hw ▸ hm_pos) (hy'_dist.trans hy_dist)
  have hm'_sum : ∑ c : Fin k, m' c = Fintype.card V :=
    sum_eq_card_of_mem_allProfiles (feasibleProfilesOf_subset_allProfiles G k
      ((mem_feasibleProfilesOf_iff G k _).mpr ⟨y', rfl⟩))
  have hN'_mem : ∀ c : Fin k, 2 ≤ m' c → c ∈ N' := fun c h2 ↦ by
    have hfilt : c ∈ univ.filter fun c : Fin k ↦ 2 ≤ profile (y' : V → Fin k) c :=
      mem_filter.mpr ⟨mem_univ c, h2⟩
    rw [hN'_eq] at hfilt; exact hfilt
  have hex_mem : ex ∈ enumTargetExcessVecs d N' := by
    refine enumTargetExcessVecs_complete d N' (fun c hc ↦ ?_) (fun c hc ↦ by simp [ex, hc]) ?_
    · have hc' : c ∈ univ.filter fun c : Fin k ↦ 2 ≤ profile (y' : V → Fin k) c := by
        rw [hN'_eq]; exact hc
      have h2 : 2 ≤ m' c := (mem_filter.mp hc').2
      simp only [ex, hc, ↓reduceIte]; omega
    · have hsum_all : ∑ c : Fin k, (m' c - 1) = d := by
        have h1 : ∑ c : Fin k, (m' c - 1) + ∑ _c : Fin k, 1 = ∑ c : Fin k, m' c := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun c _ ↦ by have := hm'_pos c; omega
        simp [hm'_sum] at h1; omega
      have hsub : ∑ c ∈ N', ex c = ∑ c : Fin k, (m' c - 1) := by
        have h1 : ∑ c ∈ N', ex c = ∑ c ∈ N', (m' c - 1) :=
          Finset.sum_congr rfl fun c hc ↦ by simp [ex, hc]
        rw [h1]
        exact Finset.sum_subset (Finset.subset_univ N') fun c _ hcN' ↦ by
          have hlt2 : ¬ 2 ≤ m' c := fun h2 ↦ hcN' (hN'_mem c h2)
          have := hm'_pos c; omega
      exact hsub.trans hsum_all
  have hm'_eq : (fun c : Fin k ↦ if c ∈ N' then 1 + ex c else 1) = m' := by
    ext c; by_cases hc : c ∈ N'
    · have := hm'_pos c; simp [ex, hc]; omega
    · have hlt2 : ¬ 2 ≤ m' c := fun h2 ↦ hc (hN'_mem c h2)
      have := hm'_pos c; simp [hc]; omega
  have hsing_J : ∀ c ∉ J, m' c = 1 := fun c hcJ ↦ by
    have hcN' : c ∉ N' := fun h ↦ hcJ (mem_union.mpr (Or.inr h))
    have hlt2 : ¬ 2 ≤ m' c := fun h2 ↦ hcN' (hN'_mem c h2)
    have := hm'_pos c; omega
  have hJ_hyp : ∀ c : Fin k, 2 ≤ m c ∨ 2 ≤ m' c → c ∈ J := fun c h2 ↦ by
    rcases h2 with h2m | h2m'
    · apply mem_union.mpr; left; by_contra hcN; have := hsing c hcN; omega
    · exact mem_union.mpr (Or.inr (hN'_mem c h2m'))
  have hm'_feas : m' ∈ feasibleProfilesOf G k :=
    (mem_feasibleProfilesOf_iff G k m').mpr ⟨y', rfl⟩
  have hC_mem : descriptionOf G U (collapseSingletons J (y' : V → Fin k)) ∈
      enumProperCollapsedDescs G U J m' :=
    enumProperCollapsedDescs_complete G U J m'
      ((exists_properClassOf_iff_isProperCollapsedDesc hclique hm'_sum hsing_J _).mp
        ⟨y', (mem_properClassOf_iff G k m' y').mpr rfl, rfl⟩)
  cases hlist : enumProperCollapsedDescs G U J m' with
  | nil => rw [hlist] at hC_mem; cases hC_mem
  | cons C₀ Cs =>
    let wJ := descriptionOf G U (collapseSingletons J w)
    let val₀ := (Cs.map (descriptionDist G U wJ)).foldl min (descriptionDist G U wJ C₀)
    have hval₀_mem : val₀ ∈ dists := by
      dsimp only [dists]
      refine List.mem_flatMap.mpr ⟨N₁, Finset.mem_toList.mpr hN₁_mem,
        List.mem_flatMap.mpr ⟨P_U, Finset.mem_toList.mpr hPU_mem,
          List.mem_flatMap.mpr ⟨h, hh_mem, List.mem_filterMap.mpr ⟨ex, hex_mem, ?_⟩⟩⟩⟩
      change (match ((enumProperCollapsedDescs G U J
          (fun c ↦ if c ∈ N' then 1 + ex c else 1)).map (descriptionDist G U wJ)) with
        | [] => none | d₀ :: ds => some (ds.foldl min d₀)) = some val₀
      rw [hm'_eq, hlist]; rfl
    have hvalidC : ∀ C, C ∈ (C₀ :: Cs).toFinset ↔ IsProperCollapsedDesc G U J m' C := fun C ↦ by
      rw [← hlist, List.mem_toFinset]
      exact ⟨enumProperCollapsedDescs_sound G U J m', enumProperCollapsedDescs_complete G U J m'⟩
    have hval₀_le : val₀ ≤ minProperDist G k w := by
      have hdist_eq : minProperDistWithProfile G k m' w = val₀ := by
        obtain ⟨_, hmin_eq⟩ := minProperDistWithProfile_eq_inf_collapsedDesc hclique hm_pos hm'_pos
          hm'_sum hJ_hyp hw hm'_feas (C₀ :: Cs).toFinset hvalidC
        rw [hmin_eq]
        exact (foldl_min_eq_inf'_w (descriptionDist G U wJ) Cs C₀).symm
      rw [← hdist_eq, ← hy_dist, ← hy'_dist]
      exact minProperDistWithProfile_le w ((mem_properClassOf_iff G k m' y').mpr rfl)
    have hdists_ne : dists ≠ [] := fun hemp ↦ by rw [hemp] at hval₀_mem; cases hval₀_mem
    have heval_eq : evalWeakMinProperDist G U N w = listMinOrZero_w dists := rfl
    rw [heval_eq, foldl_min_list_eq_inf' dists hdists_ne]
    apply le_antisymm
    · exact (Finset.inf'_le id (List.mem_toFinset.mpr hval₀_mem)).trans hval₀_le
    · exact Finset.le_inf' _ _ fun v hv ↦ hdists_sound v (List.mem_toFinset.mp hv)

/-- Evaluates the maximum of `minProperDist G k w` over all words with canonical excess
partition `μ` in `computeWeakVillainyCocover`. -/
noncomputable def evalWeakVillainyPartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k : ℕ) (μ : List ℕ) : ℕ :=
  if hk : 0 < k then
    if μ.length ≤ k then
      let m := profileOfExcess k μ
      let N := univ.filter fun c : Fin k ↦ 2 ≤ m c
      if (enumProperCollapsedDescs G U N m).isEmpty then 0
      else
        (enumValidCollapsedDescs G U N m).foldl
          (fun acc A ↦
            max acc (evalWeakMinProperDist G U N (repWordOfCollapsedDesc G U hk N A))) 0
    else 0
  else 0

/-- **Proposition 5.8 (, weak villainy FPT algorithm)**:
Computes $B_{\mathrm{w}}(G)$ in $2^{O(se + (s+e)\log(s+e+2))}(n+1)^{O(1)}$ steps when
$V(G) \setminus U$ is a clique, $|U| \le s$, and $n - \chi(G) \le e$. -/
noncomputable def computeWeakVillainyCocover {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  let n := Fintype.card V
  let k := computeChromaticNumberCocover G U
  if n = 0 ∨ n < k then 0
  else (intPartitions (n - k)).foldl (fun acc μ ↦ max acc (evalWeakVillainyPartition G U k μ)) 0

private lemma foldl_max_eq_sup_w {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ (l : List α) (acc : ℕ), l.foldl (fun a x ↦ max a (f x)) acc = max acc (l.toFinset.sup f)
  | [], _ => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.toFinset_cons, Finset.sup_insert]
    rw [foldl_max_eq_sup_w f xs (max acc (f x))]; omega

private lemma getD_ge_w : ∀ (l : List ℕ) (i : ℕ), l.length ≤ i → l.getD i 0 = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: tl, i + 1, h => getD_ge_w tl i (Nat.le_of_succ_le_succ h)

private lemma sum_getD_le_sum_w : ∀ (l : List ℕ) (k : ℕ), (∑ i : Fin k, l.getD i.1 0) ≤ l.sum
  | [], k => by simp
  | x :: xs, 0 => by simp
  | x :: xs, k + 1 => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, List.sum_cons]
    exact Nat.add_le_add_left (sum_getD_le_sum_w xs k) x

private lemma sum_getD_eq_sum_of_length_le_w : ∀ (l : List ℕ) (k : ℕ),
    l.length ≤ k → (∑ i : Fin k, l.getD i.1 0) = l.sum
  | [], k, _ => by simp
  | _ :: _, 0, h => by simp at h
  | x :: xs, k + 1, h => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, List.sum_cons]
    exact congrArg (x + ·) (sum_getD_eq_sum_of_length_le_w xs k (Nat.le_of_succ_le_succ h))

/-- **Proposition 5.8 (, weak villainy correctness)**:
Whenever `V(G) \setminus U` is a clique, `computeWeakVillainyCocover G U = weakVillainy G`. -/
theorem computeWeakVillainyCocover_eq {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (hclique : G.IsClique (Uᶜ : Set V)) :
    computeWeakVillainyCocover G U = weakVillainy G := by
  by_cases hn0 : Fintype.card V = 0
  · have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    have hweak0 : weakVillainy G = 0 := by
      have hle := weakVillainy_le_card G; omega
    dsimp only [computeWeakVillainyCocover]; simp [hweak0]
  · have hneV : Nonempty V := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hn0)
    have hk := computeChromaticNumberCocover_eq G U hclique
    let k := G.chromaticNumber.toNat
    have hk_pos : 0 < k := by
      have hne_top : G.chromaticNumber ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card
      have hc : G.Colorable k := colorable_of_chromaticNumber_ne_top hne_top
      obtain ⟨v⟩ := hneV
      obtain ⟨y⟩ := hc
      exact Fin.pos (y v)
    have hk_le_n : k ≤ Fintype.card V := by
      have hne_top : G.chromaticNumber ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card
      have hcast : ((k : ℕ) : ℕ∞) = G.chromaticNumber := ENat.natCast_toNat hne_top
      have hle := G.chromaticNumber_le_card
      rw [← hcast] at hle; exact Nat.cast_le.mp hle
    have hcond : ¬ (Fintype.card V = 0 ∨ Fintype.card V < computeChromaticNumberCocover G U) := by
      rw [hk]; omega
    have hne_top : G.chromaticNumber ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card
    have hc : G.Colorable k := colorable_of_chromaticNumber_ne_top hne_top
    dsimp only [computeWeakVillainyCocover]
    simp only [hcond, ↓reduceIte]
    rw [hk, foldl_max_eq_sup_w (evalWeakVillainyPartition G U k), Nat.zero_max,
      weakVillainy_eq_sup_of_chromaticNumber_toNat G rfl]
    apply le_antisymm
    · refine Finset.sup_le (α := ℕ) fun μ hμ ↦ ?_
      rw [List.mem_toFinset] at hμ
      obtain ⟨hμ_sum, _, _⟩ := intPartitionsAux_sound _ _ hμ
      dsimp only [evalWeakVillainyPartition]; split_ifs with hlen htgt
      · exact Nat.zero_le _
      · let m := profileOfExcess k μ
        let N := univ.filter fun c : Fin k ↦ 2 ≤ m c
        have hm_pos : ∀ c : Fin k, 1 ≤ m c := fun c ↦ by change 1 ≤ 1 + μ.getD c.1 0; omega
        have hm_sum : ∑ c : Fin k, m c = Fintype.card V := by
          have h1 : ∑ c : Fin k, m c = (∑ c : Fin k, 1) + ∑ c : Fin k, μ.getD c.1 0 := by
            change (∑ c : Fin k, (1 + μ.getD c.1 0)) = _; rw [Finset.sum_add_distrib]
          rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
            sum_getD_eq_sum_of_length_le_w μ k hlen, hμ_sum]; omega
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
          rw [foldl_max_eq_sup_w
            (fun A ↦ evalWeakMinProperDist G U N (repWordOfCollapsedDesc G U hk_pos N A)),
            Nat.zero_max]
          refine (Finset.sup_le fun A hA ↦ ?_).trans (Finset.le_sup hm_feas)
          rw [List.mem_toFinset] at hA
          have hvalidA := enumValidCollapsedDescs_sound G U N m hA
          obtain ⟨hwA_prof, _⟩ := repWordOfCollapsedDesc_spec G U hk_pos hm_sum hsing hvalidA
          rw [evalWeakMinProperDist_eq hclique hk_le_n hc hm_pos hm_sum hsing hwA_prof]
          exact Finset.le_sup ((mem_wordClass_iff G k m _).mpr hwA_prof)
      · exact Nat.zero_le _
    · refine Finset.sup_le (α := ℕ) fun m hm ↦ ?_
      have hm_pos : ∀ c : Fin k, 1 ≤ m c := feasible_profile_pos G hm
      have hm_sum : ∑ c : Fin k, m c = Fintype.card V :=
        sum_eq_card_of_mem_allProfiles (feasibleProfilesOf_subset_allProfiles G k hm)
      obtain ⟨μ, hμ_mem, hlen, π, hπ_eq⟩ := exists_perm_profileOfExcess hm_pos hm_sum
      let m₀ := profileOfExcess k μ
      have hm₀_feas : m₀ ∈ feasibleProfilesOf G k := by
        obtain ⟨y, hy⟩ := (mem_feasibleProfilesOf_iff G k m).mp hm
        let y' : G.Coloring (Fin k) :=
          Coloring.mk (fun v ↦ π (y v)) fun huv hadj ↦ y.valid huv (π.injective hadj)
        refine (mem_feasibleProfilesOf_iff G k m₀).mpr ⟨y', ?_⟩
        change profile (π ∘ y) = m₀
        rw [profile_comp_perm]; ext c
        exact (congrFun hy (π.symm c)).trans ((hπ_eq (π.symm c)).trans (by simp [m₀]))
      let N₀ := univ.filter fun c : Fin k ↦ 2 ≤ m₀ c
      have hm₀_pos : ∀ c : Fin k, 1 ≤ m₀ c := fun c ↦ by change 1 ≤ 1 + μ.getD c.1 0; omega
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
      have hrad_eq : paletteRadius G k m = paletteRadius G k m₀ := by
        have h := paletteRadius_comp_perm G k π.symm m₀
        have heq : (fun c ↦ m₀ (π.symm.symm c)) = m := funext fun c ↦ (hπ_eq c).symm
        rwa [heq] at h
      have heval_μ : evalWeakVillainyPartition G U k μ = paletteRadius G k m₀ := by
        by_cases hlen' : μ.length ≤ k
        · dsimp only [evalWeakVillainyPartition]
          simp only [hk_pos, hlen', ↓reduceDIte, ↓reduceIte]
          change (if (enumProperCollapsedDescs G U N₀ m₀).isEmpty then 0
            else (enumValidCollapsedDescs G U N₀ m₀).foldl
              (fun acc A ↦
                max acc (evalWeakMinProperDist G U N₀ (repWordOfCollapsedDesc G U hk_pos N₀ A)))
              0) = paletteRadius G k m₀
          rw [hnot_empty]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [foldl_max_eq_sup_w
            (fun A ↦ evalWeakMinProperDist G U N₀ (repWordOfCollapsedDesc G U hk_pos N₀ A)),
            Nat.zero_max]
          apply le_antisymm
          · refine Finset.sup_le fun A hA ↦ ?_
            rw [List.mem_toFinset] at hA
            have hvalidA := enumValidCollapsedDescs_sound G U N₀ m₀ hA
            obtain ⟨hwA_prof, _⟩ := repWordOfCollapsedDesc_spec G U hk_pos hm₀_sum hsing₀ hvalidA
            rw [evalWeakMinProperDist_eq hclique hk_le_n hc hm₀_pos hm₀_sum hsing₀ hwA_prof]
            exact Finset.le_sup ((mem_wordClass_iff G k m₀ _).mpr hwA_prof)
          · refine Finset.sup_le fun w hw ↦ ?_
            have hw_prof : profile w = m₀ := (mem_wordClass_iff G k m₀ w).mp hw
            let A := descriptionOf G U (collapseSingletons N₀ w)
            have hA_mem : A ∈ (enumValidCollapsedDescs G U N₀ m₀).toFinset :=
              List.mem_toFinset.mpr
                (enumValidCollapsedDescs_complete G U N₀ m₀
                  (isValidCollapsedDesc_of_profile G U hw_prof))
            obtain ⟨hwA_prof, hwA_desc⟩ := repWordOfCollapsedDesc_spec G U hk_pos hm₀_sum hsing₀
              (isValidCollapsedDesc_of_profile G U hw_prof)
            have hdist_eq :=
              minProperDist_eq_of_collapsed_desc_eq hclique hc hsing₀ hw_prof hwA_prof hwA_desc.symm
            rw [hdist_eq,
              ← evalWeakMinProperDist_eq hclique hk_le_n hc hm₀_pos hm₀_sum hsing₀ hwA_prof]
            exact Finset.le_sup
              (f := fun A ↦
                evalWeakMinProperDist G U N₀ (repWordOfCollapsedDesc G U hk_pos N₀ A))
              hA_mem
        · exact (hlen' hlen).elim
      rw [hrad_eq, ← heval_μ]
      exact Finset.le_sup (α := ℕ) (List.mem_toFinset.mpr hμ_mem)

/-- Step count for evaluating `evalWeakMinProperDist` for one source word `w`. -/
noncomputable def weakMinProperDistSteps {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {k : ℕ} (N : Finset (Fin k))
    (w : V → Fin k) : ℕ :=
  let d := Fintype.card V - k
  let starU := U.attach.filter fun u : U ↦ w u.1 ∉ N
  let hVecs := enumPromotedOutsideVecs G U N w d
  (N.powerset.toList.flatMap fun N₁ ↦
    starU.powerset.toList.flatMap fun P_U ↦
      hVecs.flatMap fun h ↦
        let N' := N₁ ∪ promotedColorsOf G U N w P_U h
        let J := N ∪ N'
        (enumTargetExcessVecs d N').map fun ex ↦
          let m' : Fin k → ℕ := fun c ↦ if c ∈ N' then 1 + ex c else 1
          (enumProperCollapsedDescs G U J m').length * (Fintype.card V + 1) ^ 2 + 1).sum + 1

/-- Step count for a single excess partition `μ` in `computeWeakVillainyCocover`. -/
noncomputable def weakVillainyPartitionSteps {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k : ℕ) (μ : List ℕ) : ℕ :=
  if hk : 0 < k then
    if μ.length ≤ k then
      let m := profileOfExcess k μ
      let N := univ.filter fun c : Fin k ↦ 2 ≤ m c
      ((enumValidCollapsedDescs G U N m).map fun A ↦
        weakMinProperDistSteps G U N (repWordOfCollapsedDesc G U hk N A)).sum + 1
    else 1
  else 1

/-- Explicit step count for `computeWeakVillainyCocover`. -/
noncomputable def weakCocoverAlgorithmSteps {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  let n := Fintype.card V
  let k := computeChromaticNumberCocover G U
  chromaticNumberCocoverSteps G U +
    (intPartitions (n - k)).foldl (fun acc μ ↦ acc + weakVillainyPartitionSteps G U k μ) 0 + 1

/-- Explicit FPT bound
$f_{\mathrm{w}}(s, e) = 64 \cdot 2^{10se + 10(s+e)(\lfloor \log_2(s+e+2) \rfloor + 1)}$
from **Proposition 5.8**. -/
def weakCocoverFptBound (s e : ℕ) : ℕ :=
  64 * 2 ^ (10 * s * e + 10 * (s + e) * (Nat.log 2 (s + e + 2) + 1))

private lemma sum_map_le_const {α : Type*} :
    ∀ (l : List α) (f : α → ℕ) (B : ℕ), (∀ x ∈ l, f x ≤ B) → (l.map f).sum ≤ l.length * B
  | [], _, _, _ => by simp
  | x :: xs, f, B, hB => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hB x List.mem_cons_self
    have h2 := sum_map_le_const xs f B fun y hy ↦ hB y (List.mem_cons_of_mem _ hy)
    calc f x + (xs.map f).sum ≤ B + xs.length * B := Nat.add_le_add h1 h2
      _ = (xs.length + 1) * B := by ring

private lemma length_flatMap_le_const {α β : Type*} :
    ∀ (l : List α) (f : α → List β) (B : ℕ),
      (∀ x ∈ l, (f x).length ≤ B) → (l.flatMap f).length ≤ l.length * B
  | [], _, _, _ => by simp
  | x :: xs, f, B, hB => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hB x List.mem_cons_self
    have h2 := length_flatMap_le_const xs f B fun y hy ↦ hB y (List.mem_cons_of_mem _ hy)
    calc (f x).length + (xs.flatMap f).length ≤ B + xs.length * B := Nat.add_le_add h1 h2
      _ = (xs.length + 1) * B := by ring

/-- **Proposition 5.8 (, weak villainy FPT step bound)**:
`weakCocoverAlgorithmSteps G U ≤ weakCocoverFptBound s e * (n + 1) ^ 4` whenever `#U ≤ s` and
`n - χ(G) ≤ e`. -/
theorem weakCocoverAlgorithmSteps_le {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (hclique : G.IsClique (Uᶜ : Set V)) {s e : ℕ}
    (hs : #U ≤ s) (he : Fintype.card V - G.chromaticNumber.toNat ≤ e) :
    weakCocoverAlgorithmSteps G U ≤ weakCocoverFptBound s e * (Fintype.card V + 1) ^ 4 := by
  let n := Fintype.card V
  let k := computeChromaticNumberCocover G U
  have hd_le : n - k ≤ e := by
    dsimp only [k]; rw [computeChromaticNumberCocover_eq G U hclique]; exact he
  let L := Nat.log 2 (s + e + 2) + 1
  have hlog_s : Nat.log 2 (s + 2) + 1 ≤ L :=
    Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have he1_le : e + 1 ≤ 2 ^ L :=
    (Nat.lt_of_lt_of_le (by omega)
      (Nat.lt_pow_succ_log_self (by omega : 1 < 2) (s + e + 2)).le).le
  have h2e1_le : 2 * e + 1 ≤ 2 ^ (2 * L) := by
    calc 2 * e + 1 ≤ 2 * (e + 1) := by omega
      _ ≤ 2 * 2 ^ L := Nat.mul_le_mul_left 2 he1_le
      _ = 2 ^ (L + 1) := (pow_succ' 2 L).symm
      _ ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by omega) (by omega)
  have htypes_le : max 1 #(nonemptyTypes G U) ≤ 2 ^ s :=
    max_le (Nat.one_le_pow s 2 (by omega))
      ((card_nonemptyTypes_le G U).trans (Nat.pow_le_pow_right (by omega) hs))
  let E := 10 * s * e + 10 * (s + e) * L
  let Msrc := 2 ^ (2 * s * L + 2 * s * e)
  let Mtgt := 2 ^ (2 * s * L + 3 * s * e)
  let Morb := 2 ^ (e + s + L + s * e + e * L)
  let P := 2 ^ (2 * s * L + 2 * s * e + e + s + L + s * e + e * L + 2 * s * L + 3 * s * e)
  let stepB := 8 * P * (n + 1) ^ 2
  have hpos_n : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (by omega)
  have hpart_props : ∀ (μ : List ℕ), μ ∈ intPartitions (n - k) → μ.length ≤ k →
      let m := profileOfExcess k μ;
      let N := univ.filter fun c : Fin k ↦ 2 ≤ m c;
      #N ≤ e ∧ (enumValidCollapsedDescs G U N m).length ≤ Msrc := by
    intro μ hμ hlen_k m N
    obtain ⟨_, _, hμ_len⟩ := intPartitionsAux_sound _ _ hμ
    have hN_sub : N ⊆ (Finset.range μ.length).attach.image
        (fun i ↦ ⟨i.1, (Finset.mem_range.mp i.2).trans_le hlen_k⟩) := by
      intro c hc; have h2 : 2 ≤ m c := (mem_filter.mp hc).2
      change 2 ≤ 1 + μ.getD c.1 0 at h2
      have hlt : c.1 < μ.length := by
        by_contra hge; rw [getD_ge_w μ c.1 (Nat.not_lt.mp hge)] at h2; omega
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
        (Finset.sum_le_sum fun c _ ↦ by change 1 + μ.getD c.1 0 - 1 ≤ μ.getD c.1 0; omega).trans
          ((Finset.sum_le_sum_of_subset (Finset.subset_univ N)).trans (sum_getD_le_sum_w μ k))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsplit; omega
    refine ⟨hN_card, ?_⟩
    calc (enumValidCollapsedDescs G U N m).length
        ≤ (#N + 1) ^ #U * (max 1 #(nonemptyTypes G U)) ^ (∑ c ∈ N, m c) :=
          enumValidCollapsedDescs_length_le G U N m
      _ ≤ (2 ^ (2 * L)) ^ s * (2 ^ s) ^ (2 * e) := Nat.mul_le_mul
          (((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hs)).trans
            (Nat.pow_le_pow_left h2e1_le s))
          ((Nat.pow_le_pow_left htypes_le _).trans (Nat.pow_le_pow_right (by omega) hsum_N))
      _ = Msrc := by dsimp only [Msrc]; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  have hweak_dist_le : ∀ {N : Finset (Fin k)} (hN_card : #N ≤ e) (w : V → Fin k),
      weakMinProperDistSteps G U N w ≤ 2 * Morb * (Mtgt * (n + 1) ^ 2 + 1) := by
    intro N hN_card w
    dsimp only [weakMinProperDistSteps]
    have hN1_len : N.powerset.toList.length ≤ 2 ^ e := by
      rw [Finset.length_toList, Finset.card_powerset]
      exact Nat.pow_le_pow_right (by omega) hN_card
    have hPU_len : (U.attach.filter fun u : U ↦ w u.1 ∉ N).powerset.toList.length ≤ 2 ^ s := by
      rw [Finset.length_toList, Finset.card_powerset]
      have hcard_le : #(U.attach.filter fun u : U ↦ w u.1 ∉ N) ≤ s := by
        calc #(U.attach.filter fun u : U ↦ w u.1 ∉ N) ≤ #U.attach := Finset.card_filter_le _ _
          _ = #U := Finset.card_attach
          _ ≤ s := hs
      exact Nat.pow_le_pow_right (by omega) hcard_le
    have hh_len : (enumPromotedOutsideVecs G U N w (n - k)).length ≤ 2 ^ (L + s * e) := by
      dsimp only [enumPromotedOutsideVecs]
      refine (List.length_filter_le _ _).trans ?_
      have hflat := length_flatMap_le_const (List.range (n - k + 1))
        (enumOutsideCountVecs G U) ((max 1 #(nonemptyTypes G U)) ^ (n - k))
        fun r hr ↦ (enumOutsideCountVecs_length_le G U r).trans
          (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (List.mem_range.mp hr)))
      rw [List.length_range] at hflat
      have hk1_le : n - k + 1 ≤ 2 ^ L := (by omega : n - k + 1 ≤ e + 1).trans he1_le
      calc _ ≤ (n - k + 1) * (max 1 #(nonemptyTypes G U)) ^ (n - k) := hflat
        _ ≤ 2 ^ L * (2 ^ s) ^ e := Nat.mul_le_mul hk1_le
            ((Nat.pow_le_pow_left htypes_le _).trans (Nat.pow_le_pow_right (by omega) hd_le))
        _ = 2 ^ (L + s * e) := by rw [← pow_mul, ← pow_add]
    have hex_len : ∀ (N' : Finset (Fin k)),
        (enumTargetExcessVecs (n - k) N').length ≤ 2 ^ (e * L) := by
      intro N'; dsimp only [enumTargetExcessVecs]
      split_ifs with hlt h0 hd0
      · simp
      · simp [Nat.one_le_pow]
      · simp
      · rw [List.length_map, length_allFinFuncs, Finset.length_toList]
        have hN'_le_e : #N' ≤ e := (Nat.not_lt.mp hlt).trans hd_le
        have hN'_le_2L : #N' ≤ 2 ^ L := hN'_le_e.trans (Nat.le_trans (by omega) he1_le)
        calc (#N') ^ (n - k - #N') ≤ (#N') ^ e :=
              Nat.pow_le_pow_right (by omega) ((Nat.sub_le _ _).trans hd_le)
          _ ≤ (2 ^ L) ^ e := Nat.pow_le_pow_left hN'_le_2L e
          _ = 2 ^ (e * L) := by rw [← pow_mul, Nat.mul_comm L e]
    have hflat_len : (N.powerset.toList.flatMap fun N₁ ↦
        (U.attach.filter fun u : U ↦ w u.1 ∉ N).powerset.toList.flatMap fun P_U ↦
          (enumPromotedOutsideVecs G U N w (n - k)).flatMap fun h ↦
            enumTargetExcessVecs (n - k) (N₁ ∪ promotedColorsOf G U N w P_U h)).length ≤ Morb := by
      refine (length_flatMap_le_const _ _ (2 ^ s * (2 ^ (L + s * e) * 2 ^ (e * L))) fun N₁ _ ↦
        (length_flatMap_le_const _ _ (2 ^ (L + s * e) * 2 ^ (e * L)) fun P_U _ ↦
          (length_flatMap_le_const _ _ (2 ^ (e * L)) fun h _ ↦ hex_len _).trans
            (Nat.mul_le_mul_right _ hh_len)).trans
          (Nat.mul_le_mul_right _ hPU_len)).trans ?_
      calc _ ≤ 2 ^ e * (2 ^ s * (2 ^ (L + s * e) * 2 ^ (e * L))) := Nat.mul_le_mul_right _ hN1_len
        _ = Morb := by dsimp only [Morb]; rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    have hitem_le : ∀ {N' : Finset (Fin k)} {ex : Fin k → ℕ},
        ex ∈ enumTargetExcessVecs (n - k) N' →
        let J := N ∪ N'
        let m' : Fin k → ℕ := fun c ↦ if c ∈ N' then 1 + ex c else 1
        (enumProperCollapsedDescs G U J m').length * (n + 1) ^ 2 + 1 ≤ Mtgt * (n + 1) ^ 2 + 1 := by
      intro N' ex hex J m'
      obtain ⟨hex_pos, _, hex_sum⟩ := enumTargetExcessVecs_sound (n - k) N' hex
      have hN'_le_e : #N' ≤ e := by
        calc #N' = ∑ _c ∈ N', 1 := by simp
          _ ≤ ∑ c ∈ N', ex c := Finset.sum_le_sum hex_pos
          _ = n - k := hex_sum
          _ ≤ e := hd_le
      have hJ_le : #J ≤ 2 * e := (Finset.card_union_le N N').trans (by omega)
      have hsum_J : ∑ c ∈ J, m' c ≤ 3 * e := by
        have hsplit : ∑ c ∈ J, m' c = (∑ c ∈ J, 1) + ∑ c ∈ J, (if c ∈ N' then ex c else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun c _ ↦ by by_cases hc : c ∈ N' <;> simp [m', hc]
        have hex_le : ∑ c ∈ J, (if c ∈ N' then ex c else 0) ≤ ∑ c ∈ N', ex c := by
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset fun c hc ↦ (mem_filter.mp hc).2
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsplit; omega
      have hlen_J : (enumProperCollapsedDescs G U J m').length ≤ Mtgt := by
        calc (enumProperCollapsedDescs G U J m').length
            ≤ (#J + 1) ^ #U * (max 1 #(nonemptyTypes G U)) ^ (∑ c ∈ J, m' c) :=
              enumProperCollapsedDescs_length_le G U J m'
          _ ≤ (2 ^ (2 * L)) ^ s * (2 ^ s) ^ (3 * e) := Nat.mul_le_mul
              (((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hs)).trans
                (Nat.pow_le_pow_left h2e1_le s))
              ((Nat.pow_le_pow_left htypes_le _).trans (Nat.pow_le_pow_right (by omega) hsum_J))
          _ = Mtgt := by dsimp only [Mtgt]; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      gcongr
    have hsum_le : ((N.powerset.toList.flatMap fun N₁ ↦
        (U.attach.filter fun u : U ↦ w u.1 ∉ N).powerset.toList.flatMap fun P_U ↦
          (enumPromotedOutsideVecs G U N w (n - k)).flatMap fun h ↦
            (enumTargetExcessVecs (n - k) (N₁ ∪ promotedColorsOf G U N w P_U h)).map fun ex ↦
              let m' : Fin k → ℕ :=
                fun c ↦ if c ∈ N₁ ∪ promotedColorsOf G U N w P_U h then 1 + ex c else 1
              (enumProperCollapsedDescs G U (N ∪ (N₁ ∪ promotedColorsOf G U N w P_U h)) m').length *
                (n + 1) ^ 2 + 1).sum) ≤ Morb * (Mtgt * (n + 1) ^ 2 + 1) := by
      have hmap_eq : (N.powerset.toList.flatMap fun N₁ ↦
          (U.attach.filter fun u : U ↦ w u.1 ∉ N).powerset.toList.flatMap fun P_U ↦
            (enumPromotedOutsideVecs G U N w (n - k)).flatMap fun h ↦
              (enumTargetExcessVecs (n - k) (N₁ ∪ promotedColorsOf G U N w P_U h)).map fun ex ↦
                let m' : Fin k → ℕ :=
                  fun c ↦ if c ∈ N₁ ∪ promotedColorsOf G U N w P_U h then 1 + ex c else 1
                (enumProperCollapsedDescs G U
                  (N ∪ (N₁ ∪ promotedColorsOf G U N w P_U h)) m').length *
                  (n + 1) ^ 2 + 1) =
          (N.powerset.toList.flatMap fun N₁ ↦
            (U.attach.filter fun u : U ↦ w u.1 ∉ N).powerset.toList.flatMap fun P_U ↦
              (enumPromotedOutsideVecs G U N w (n - k)).flatMap fun h ↦
                (enumTargetExcessVecs (n - k) (N₁ ∪ promotedColorsOf G U N w P_U h)).map
                  fun ex ↦ ⟨N₁ ∪ promotedColorsOf G U N w P_U h, ex⟩).map
            fun p : Finset (Fin k) × (Fin k → ℕ) ↦
              let m' : Fin k → ℕ := fun c ↦ if c ∈ p.1 then 1 + p.2 c else 1
              (enumProperCollapsedDescs G U (N ∪ p.1) m').length * (n + 1) ^ 2 + 1 := by
        simp [List.map_flatMap, Function.comp_def]
      rw [hmap_eq]
      refine (sum_map_le_const _ _ (Mtgt * (n + 1) ^ 2 + 1) fun p hp ↦ ?_).trans
        (Nat.mul_le_mul_right _ ?_)
      · rw [List.mem_flatMap] at hp; rcases hp with ⟨N₁, _, hp⟩
        rw [List.mem_flatMap] at hp; rcases hp with ⟨P_U, _, hp⟩
        rw [List.mem_flatMap] at hp; rcases hp with ⟨h, _, hp⟩
        rw [List.mem_map] at hp; rcases hp with ⟨ex, hex, rfl⟩
        exact hitem_le hex
      · simp only [List.length_flatMap, List.length_map] at hflat_len ⊢
        exact hflat_len
    have h1_le : 1 ≤ Morb * (Mtgt * (n + 1) ^ 2 + 1) :=
      Nat.mul_pos (Nat.one_le_pow _ 2 (by omega)) (by omega)
    calc _ ≤ Morb * (Mtgt * (n + 1) ^ 2 + 1) + Morb * (Mtgt * (n + 1) ^ 2 + 1) :=
          Nat.add_le_add hsum_le h1_le
      _ = 2 * Morb * (Mtgt * (n + 1) ^ 2 + 1) := by ring
  have hstep_fold : ∀ (l : List (List ℕ)) (acc : ℕ),
      (∀ μ ∈ l, μ ∈ intPartitions (n - k)) →
      l.foldl (fun a μ ↦ a + weakVillainyPartitionSteps G U k μ) acc ≤ acc + l.length * stepB := by
    intro l; induction l with
    | nil => intro acc _; simp
    | cons μ μs ih =>
      intro acc hmem; simp only [List.foldl_cons, List.length_cons]
      refine (ih _ fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)).trans ?_
      have hstep_le : weakVillainyPartitionSteps G U k μ ≤ stepB := by
        dsimp only [weakVillainyPartitionSteps]; split_ifs with hk' hlen_k
        · obtain ⟨hN_card, hsrc_len⟩ := hpart_props μ (hmem μ List.mem_cons_self) hlen_k
          let m := profileOfExcess k μ
          let N := univ.filter fun c : Fin k ↦ 2 ≤ m c
          have hsum_w := sum_map_le_const (enumValidCollapsedDescs G U N m)
            (fun A ↦ weakMinProperDistSteps G U N (repWordOfCollapsedDesc G U hk' N A))
            (2 * Morb * (Mtgt * (n + 1) ^ 2 + 1)) fun A _ ↦ hweak_dist_le hN_card _
          have hP_eq : Msrc * (Morb * Mtgt) = P := by
            dsimp only [Msrc, Morb, Mtgt, P]; rw [← pow_add, ← pow_add]; congr 1; ring
          have hMorb_le : Msrc * Morb ≤ P * (n + 1) ^ 2 := by
            have hle : Msrc * Morb ≤ P := by
              dsimp only [Msrc, Morb, P]; rw [← pow_add]
              exact Nat.pow_le_pow_right (by omega) (by omega)
            calc Msrc * Morb ≤ P * 1 := by simpa using hle
              _ ≤ P * (n + 1) ^ 2 := Nat.mul_le_mul_left _ hpos_n
          have h1_P : 1 ≤ P * (n + 1) ^ 2 := Nat.mul_pos (Nat.one_le_pow _ 2 (by omega)) hpos_n
          have hprod : Msrc * (2 * Morb * (Mtgt * (n + 1) ^ 2 + 1)) + 1 ≤ stepB := by
            dsimp only [stepB]
            calc Msrc * (2 * Morb * (Mtgt * (n + 1) ^ 2 + 1)) + 1
                = 2 * (Msrc * (Morb * Mtgt)) * (n + 1) ^ 2 + 2 * (Msrc * Morb) + 1 := by ring
              _ = 2 * P * (n + 1) ^ 2 + 2 * (Msrc * Morb) + 1 := by rw [hP_eq]
              _ ≤ 2 * P * (n + 1) ^ 2 + 2 * (P * (n + 1) ^ 2) + P * (n + 1) ^ 2 := by gcongr
              _ = 5 * P * (n + 1) ^ 2 := by ring
              _ ≤ 8 * P * (n + 1) ^ 2 := by gcongr; omega
          calc ((enumValidCollapsedDescs G U N m).map _).sum + 1
              ≤ (enumValidCollapsedDescs G U N m).length *
                  (2 * Morb * (Mtgt * (n + 1) ^ 2 + 1)) + 1 := Nat.add_le_add_right hsum_w 1
            _ ≤ Msrc * (2 * Morb * (Mtgt * (n + 1) ^ 2 + 1)) + 1 := by gcongr
            _ ≤ stepB := hprod
        · dsimp only [stepB]; have hP1 : 1 ≤ P := Nat.one_le_pow _ 2 (by omega); nlinarith
        · dsimp only [stepB]; have hP1 : 1 ≤ P := Nat.one_le_pow _ 2 (by omega); nlinarith
      calc acc + weakVillainyPartitionSteps G U k μ + μs.length * stepB
          ≤ acc + stepB + μs.length * stepB := by gcongr
        _ = acc + (μs.length + 1) * stepB := by ring
  have hpart_len : (intPartitions (n - k)).length ≤ 2 ^ (2 * e) :=
    (intPartitions_length_le (n - k)).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hexp_le : 2 * e + (2 * s * L + 2 * s * e + e + s + L + s * e + e * L +
      2 * s * L + 3 * s * e) ≤ E + 2 := by
    dsimp only [E]
    have hL_pos : 1 ≤ L := by dsimp only [L]; omega
    by_cases hse : s + e = 0
    · have hs0 : s = 0 := by omega
      have he0 : e = 0 := by omega
      subst hs0 he0; dsimp only [L]
      have hlog0 : Nat.log 2 (0 + 0 + 2) ≤ 1 := by decide
      omega
    · have h1 : s + e ≤ (s + e) * L := Nat.le_mul_of_pos_right _ hL_pos
      have h2 : L ≤ (s + e) * L := Nat.le_mul_of_pos_left _ (by omega)
      nlinarith
  have hfold_bound : (intPartitions (n - k)).foldl
      (fun acc μ ↦ acc + weakVillainyPartitionSteps G U k μ) 0 ≤ 32 * 2 ^ E * (n + 1) ^ 4 := by
    have h1 := (hstep_fold (intPartitions (n - k)) 0 fun _ h ↦ h).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right stepB hpart_len) 0)
    rw [Nat.zero_add] at h1
    have hpow_tot : 2 ^ (2 * e) * P ≤ 4 * 2 ^ E := by
      dsimp only [P]; rw [← pow_add]
      calc 2 ^ (2 * e + (2 * s * L + 2 * s * e + e + s + L + s * e + e * L +
              2 * s * L + 3 * s * e))
          ≤ 2 ^ (E + 2) := Nat.pow_le_pow_right (by omega) hexp_le
        _ = 4 * 2 ^ E := by rw [pow_add]; ring
    have hpoly_n : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    calc (intPartitions (n - k)).foldl _ 0
        ≤ 2 ^ (2 * e) * (8 * P * (n + 1) ^ 2) := h1
      _ = 8 * (2 ^ (2 * e) * P) * (n + 1) ^ 2 := by ring
      _ ≤ 8 * (4 * 2 ^ E) * (n + 1) ^ 4 := by gcongr
      _ = 32 * 2 ^ E * (n + 1) ^ 4 := by ring
  have hchr_bound : chromaticNumberCocoverSteps G U ≤ 4 * 2 ^ E * (n + 1) ^ 4 := by
    have h1 := chromaticNumberCocoverSteps_le G U hs
    have hexp_chr : s * (Nat.log 2 (s + 2) + 1) ≤ E := by
      dsimp only [E]; nlinarith
    exact h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4
      (Nat.pow_le_pow_right (by omega) hexp_chr)))
  have hpos_E : 1 ≤ 2 ^ E * (n + 1) ^ 4 :=
    Nat.mul_pos (Nat.one_le_pow E 2 (by omega)) (Nat.one_le_pow 4 (n + 1) (by omega))
  dsimp only [weakCocoverAlgorithmSteps, weakCocoverFptBound]
  calc chromaticNumberCocoverSteps G U +
        (intPartitions (n - k)).foldl (fun acc μ ↦ acc + weakVillainyPartitionSteps G U k μ) 0 + 1
      ≤ 4 * 2 ^ E * (n + 1) ^ 4 + 32 * 2 ^ E * (n + 1) ^ 4 + 2 ^ E * (n + 1) ^ 4 :=
        Nat.add_le_add (Nat.add_le_add hchr_bound hfold_bound) hpos_E
    _ ≤ 64 * 2 ^ E * (n + 1) ^ 4 := by linarith

end WeakCocoverAlgorithm

end Papers.arxiv_2610_13556
