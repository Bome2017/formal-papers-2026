module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianqiang Li, Zhuowei Liu, "A Hard-Core
   Subshift Whose Sofic Mean Dimension Depends on the Sofic Approximation", arXiv:2607.21398,
   https://arxiv.org/abs/2607.21398. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21398.HardCore
public import Papers.arxiv_2607_21398.UniformRandom
public import Papers.arxiv_2607_21398.BipartiteApprox

/-!
# Asymptotic Freeness of Random Permutations and Approximation Dependence

This module completes the formalization of Xianqiang Li and Zhuowei Liu's
*"A Hard-Core Subshift Whose Sofic Mean Dimension Depends on the Sofic Approximation"*
(`arXiv:2607.21398v1`, `math.DS`):

1. **Asymptotic freeness of uniform random permutations** (`lem:random-free`): path-tracing along
   the reduced word of any nontrivial `w : FreeGroup (Fin 2)` and a first-collision swap injection
   yield `expected_fixCard_le` and convergence in probability (`tendsto_prob_fixCard_div_gt`).
2. **Deterministic uniform approximation** (`prop:uniform-sequence`): intersecting the
   first-moment event `< 9 / 20 * d` from `UniformRandom.lean` with finitely many fixed-point
   bounds gives a strictly increasing sequence `dUnif` and homomorphic sofic approximation
   `sigmaUnif` satisfying `1 / 5 ≤ indepRatioLimsup dUnif sigmaUnif ≤ 9 / 20` (the lower bound via
   the greedy loop-deletion bound `actionGraphIndepNum_ge_sub_loops_div`).
3. **Approximation dependence** (`thm:main`): `approximation_dependence` combines
   `isTopologicallyMixing_hardCoreSubshift 2`, `model_dimension_formula`, `sigmaUnif`, and
   `sigmaBip` to prove `1 / 5 ≤ mdim_{Σ_unif}(X_hc) ≤ 9 / 20 < 1 / 2 = mdim_{Σ_bip}(X_hc)`.

## Main declarations

- `Papers.arxiv_2607_21398.prob_fix_eq_le`,
  `Papers.arxiv_2607_21398.expected_fixCard_le`,
  `Papers.arxiv_2607_21398.tendsto_prob_fixCard_div_gt`: asymptotic freeness of random pairs of
  permutations (`lem:random-free`).
- `Papers.arxiv_2607_21398.dUnif`, `Papers.arxiv_2607_21398.sigmaUnif`,
  `Papers.arxiv_2607_21398.strictMono_dUnif`,
  `Papers.arxiv_2607_21398.isHomSoficApprox_sigmaUnif`,
  `Papers.arxiv_2607_21398.indepRatioLimsup_sigmaUnif_le`,
  `Papers.arxiv_2607_21398.actionGraphIndepNum_ge_sub_loops_div`,
  `Papers.arxiv_2607_21398.one_fifth_le_indepRatioLiminf_sigmaUnif`,
  `Papers.arxiv_2607_21398.one_fifth_le_indepRatioLimsup_sigmaUnif`: deterministic uniform
  sofic approximation (`prop:uniform-sequence`).
- `Papers.arxiv_2607_21398.approximation_dependence`: approximation dependence of sofic mean
  dimension for the topologically mixing hard-core subshift (`thm:main`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.21398v1`):
- `lem:random-free` (lines 728–834): `prob_fix_eq_le`, `expected_fixCard_le`,
  `tendsto_prob_fixCard_div_gt`.
- `prop:uniform-sequence` (lines 836–876): `dUnif`, `sigmaUnif`, `isHomSoficApprox_sigmaUnif`,
  `indepRatioLimsup_sigmaUnif_le`, `actionGraphIndepNum_ge_sub_loops_div`,
  `one_fifth_le_indepRatioLiminf_sigmaUnif`, `one_fifth_le_indepRatioLimsup_sigmaUnif`.
- `thm:main` (lines 141–151, 878–888): `approximation_dependence`.
-/

public section

namespace Papers.arxiv_2607_21398

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Nat Topology _root_.Papers.arxiv_2607_21398

/-! ### 1. Asymptotic freeness of uniform random permutations (`lem:random-free`) -/

section AsymptoticFree

private def permOfLetter {d : ℕ} (p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d))
    (t : Fin 2 × Bool) : Equiv.Perm (Fin d) :=
  let π := if t.1 = 0 then p.1 else p.2
  if t.2 then π else π⁻¹

private lemma permOfLetter_eq_freeGroupTwoPermHom {d : ℕ}
    (p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) (t : Fin 2 × Bool) :
    permOfLetter p t = freeGroupTwoPermHom p (FreeGroup.mk [t]) := by
  have hmk_t : ∀ a : Fin 2, FreeGroup.mk [(a, true)] = FreeGroup.of a := fun _ ↦ rfl
  have hmk_f : ∀ a : Fin 2, FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := fun _ ↦ rfl
  rcases t with ⟨j, b⟩
  fin_cases j <;> cases b <;> simp [permOfLetter, hmk_t, hmk_f]

private lemma permOfLetter_inv_letter {d : ℕ}
    (p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) (t : Fin 2 × Bool) :
    (permOfLetter p t)⁻¹ = permOfLetter p (t.1, !t.2) := by
  rcases t with ⟨g, b⟩
  cases b <;> simp [permOfLetter]

private lemma foldl_permOfLetter_reverse {d : ℕ} (L : List (Fin 2 × Bool))
    (p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) (v : Fin d) :
    L.reverse.foldl (fun x t ↦ permOfLetter p t x) v =
      freeGroupTwoPermHom p (FreeGroup.mk L) v := by
  induction L with
  | nil =>
      change v = freeGroupTwoPermHom p 1 v
      simp
  | cons t L ih =>
      rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      have hmk : FreeGroup.mk (t :: L) = FreeGroup.mk [t] * FreeGroup.mk L := rfl
      rw [hmk, map_mul, Equiv.Perm.mul_apply, permOfLetter_eq_freeGroupTwoPermHom]

private lemma no_inv_adj_reverse {α : Type*} {L : List (α × Bool)}
    (hred : FreeGroup.IsReduced L) {i : ℕ} (hi : i + 1 < L.reverse.length) :
    ¬ (L.reverse[i].1 = L.reverse[i + 1].1 ∧ L.reverse[i].2 = !L.reverse[i + 1].2) := by
  classical
  intro ⟨hgen, hsign⟩
  rw [List.length_reverse] at hi
  let j := L.length - 2 - i
  have hj1 : j + 1 < L.length := by omega
  have hi0 : i < L.length := by omega
  have hrev1 : L.reverse[i]'(by simpa using hi0) = L[j + 1]'hj1 := by
    rw [List.getElem_reverse]
    congr 1
    omega
  have hrev2 : L.reverse[i + 1]'(by simpa using hi) = L[j]'(by omega) := by
    rw [List.getElem_reverse]
    congr 1
    omega
  rw [hrev1, hrev2] at hgen hsign
  have heq : L[j + 1] = (L[j].1, !L[j].2) := Prod.ext hgen hsign
  have hsplit : L = L.take j ++ L[j] :: (L[j].1, !L[j].2) :: L.drop (j + 2) := by
    have hdrop1 : L.drop j = L[j] :: L.drop (j + 1) := List.drop_eq_getElem_cons (by omega)
    have hdrop2 : L.drop (j + 1) = L[j + 1] :: L.drop (j + 2) :=
      List.drop_eq_getElem_cons hj1
    calc L = L.take j ++ L.drop j := (List.take_append_drop j L).symm
      _ = L.take j ++ L[j] :: L[j + 1] :: L.drop (j + 2) := by rw [hdrop1, hdrop2]
      _ = L.take j ++ L[j] :: (L[j].1, !L[j].2) :: L.drop (j + 2) := by rw [heq]
  have hred_eq : FreeGroup.reduce L = L := hred.reduce_eq
  rw [hsplit] at hred_eq
  exact FreeGroup.reduce.not hred_eq

private def pathVertex {d : ℕ} (p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d))
    (v : Fin d) (L : List (Fin 2 × Bool)) (i : ℕ) : Fin d :=
  (L.take i).foldl (fun x t ↦ permOfLetter p t x) v

private lemma pathVertex_zero {d : ℕ} (p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d))
    (v : Fin d) (L : List (Fin 2 × Bool)) : pathVertex p v L 0 = v := by
  simp [pathVertex]

private lemma pathVertex_succ {d : ℕ} (p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d))
    (v : Fin d) (L : List (Fin 2 × Bool)) {i : ℕ} (hi : i < L.length) :
    pathVertex p v L (i + 1) = permOfLetter p L[i] (pathVertex p v L i) := by
  rw [pathVertex, pathVertex, List.take_add_one, List.getElem?_eq_getElem hi,
    Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

private lemma pathVertex_length {d : ℕ} (p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d))
    (v : Fin d) (L : List (Fin 2 × Bool)) :
    pathVertex p v L L.length = L.foldl (fun x t ↦ permOfLetter p t x) v := by
  simp [pathVertex]

private lemma pathVertex_congr {d : ℕ} {p p' : Equiv.Perm (Fin d) × Equiv.Perm (Fin d)}
    {v : Fin d} {L : List (Fin 2 × Bool)} {s : ℕ} (hs : s ≤ L.length)
    (hstep : ∀ k < s, (hk : k < L.length) →
      permOfLetter p' L[k] (pathVertex p v L k) =
        permOfLetter p L[k] (pathVertex p v L k)) :
    ∀ k ≤ s, pathVertex p' v L k = pathVertex p v L k := by
  intro k hk
  induction k with
  | zero => simp [pathVertex_zero]
  | succ k ih =>
      have hkL : k < L.length := by omega
      rw [pathVertex_succ p' v L hkL, pathVertex_succ p v L hkL, ih (by omega)]
      exact hstep k (by omega) hkL

private def swapStepPerm {d : ℕ} (t : Fin 2 × Bool) (a b : Fin d)
    (p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) :
    Equiv.Perm (Fin d) × Equiv.Perm (Fin d) :=
  match t with
  | (0, true) => (Equiv.swap a b * p.1, p.2)
  | (0, false) => (p.1 * Equiv.swap a b, p.2)
  | (1, true) => (p.1, Equiv.swap a b * p.2)
  | (1, false) => (p.1, p.2 * Equiv.swap a b)

private lemma swapStepPerm_involutive {d : ℕ} (t : Fin 2 × Bool) (a b : Fin d)
    (p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) :
    swapStepPerm t a b (swapStepPerm t a b p) = p := by
  rcases t with ⟨j, sgn⟩
  fin_cases j <;> cases sgn <;>
    simp [swapStepPerm, mul_assoc, Equiv.swap_mul_self]

private lemma permOfLetter_swapStepPerm_self {d : ℕ} (t : Fin 2 × Bool) (a b : Fin d)
    (p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) :
    permOfLetter (swapStepPerm t a b p) t = Equiv.swap a b * permOfLetter p t := by
  rcases t with ⟨j, sgn⟩
  fin_cases j <;> cases sgn <;> simp [permOfLetter, swapStepPerm]

private lemma permOfLetter_swapStepPerm_other {d : ℕ} {t t' : Fin 2 × Bool} (a b : Fin d)
    (p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) (h : t'.1 ≠ t.1) :
    permOfLetter (swapStepPerm t a b p) t' = permOfLetter p t' := by
  rcases t with ⟨j, sgn⟩
  rcases t' with ⟨j', sgn'⟩
  fin_cases j <;> fin_cases j' <;> cases sgn <;> cases sgn' <;>
    simp_all [permOfLetter, swapStepPerm]

private lemma permOfLetter_swapStepPerm_opp {d : ℕ} {t t' : Fin 2 × Bool} (a b : Fin d)
    (p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) (h1 : t'.1 = t.1) (h2 : t'.2 ≠ t.2) :
    permOfLetter (swapStepPerm t a b p) t' = permOfLetter p t' * Equiv.swap a b := by
  rcases t with ⟨j, sgn⟩
  rcases t' with ⟨j', sgn'⟩
  fin_cases j <;> fin_cases j' <;> cases sgn <;> cases sgn' <;>
    simp_all [permOfLetter, swapStepPerm]

private def IsFirstCollision {d : ℕ} (p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d))
    (v : Fin d) (L : List (Fin 2 × Bool)) (s : Fin L.length) : Prop :=
  Function.Injective (fun k : Fin (s.1 + 1) ↦ pathVertex p v L k.1) ∧
    ∃ m : Fin (s.1 + 1), pathVertex p v L (s.1 + 1) = pathVertex p v L m.1

private lemma exists_isFirstCollision {d : ℕ} {p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d)}
    {v : Fin d} {L : List (Fin 2 × Bool)} (hL : 0 < L.length)
    (hfix : pathVertex p v L L.length = v) :
    ∃ s : Fin L.length, IsFirstCollision p v L s := by
  classical
  let S : Finset (Fin L.length) := Finset.univ.filter fun s : Fin L.length ↦
    ∃ m : Fin (s.1 + 1), pathVertex p v L (s.1 + 1) = pathVertex p v L m.1
  have hS : S.Nonempty := by
    refine ⟨⟨L.length - 1, Nat.sub_lt hL Nat.one_pos⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_⟩
    have hlen : L.length - 1 + 1 = L.length := Nat.sub_add_cancel hL
    dsimp only
    rw [hlen, hfix, pathVertex_zero]
  let s₀ : Fin L.length := S.min' hS
  have hs₀_mem : s₀ ∈ S := S.min'_mem hS
  have hs₀_ex : ∃ m : Fin (s₀.1 + 1), pathVertex p v L (s₀.1 + 1) = pathVertex p v L m.1 :=
    (Finset.mem_filter.mp hs₀_mem).2
  have hs₀_lt : s₀.1 < L.length := s₀.2
  refine ⟨s₀, ?_, hs₀_ex⟩
  intro a b hab
  have ha_lt : a.1 < s₀.1 + 1 := a.2
  have hb_lt : b.1 < s₀.1 + 1 := b.2
  by_contra hne
  have hlt_or_gt : a.1 < b.1 ∨ b.1 < a.1 := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
  rcases hlt_or_gt with hlt | hlt
  · have hb_pos : 0 < b.1 := by omega
    let s : Fin L.length := ⟨b.1 - 1, by omega⟩
    have hs_lt : s < s₀ :=
      Fin.mk_lt_mk.mpr (Nat.lt_of_lt_of_le (Nat.sub_lt hb_pos Nat.one_pos)
        (Nat.lt_succ_iff.mp hb_lt))
    have hbs : s.1 + 1 = b.1 := Nat.sub_add_cancel hb_pos
    have hs_mem : s ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨a.1, by rw [hbs]; exact hlt⟩, ?_⟩⟩
      simpa [hbs] using hab.symm
    exact not_le_of_gt hs_lt (S.min'_le s hs_mem)
  · have ha_pos : 0 < a.1 := by omega
    let s : Fin L.length := ⟨a.1 - 1, by omega⟩
    have hs_lt : s < s₀ :=
      Fin.mk_lt_mk.mpr (Nat.lt_of_lt_of_le (Nat.sub_lt ha_pos Nat.one_pos)
        (Nat.lt_succ_iff.mp ha_lt))
    have has : s.1 + 1 = a.1 := Nat.sub_add_cancel ha_pos
    have hs_mem : s ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨b.1, by rw [has]; exact hlt⟩, ?_⟩⟩
      simpa [has] using hab
    exact not_le_of_gt hs_lt (S.min'_le s hs_mem)

private lemma pathVertex_swapStepPerm_eq {d : ℕ}
    {p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d)} {v y : Fin d}
    {L : List (Fin 2 × Bool)}
    (hnoinv : ∀ i (hi : i + 1 < L.length), ¬ (L[i].1 = L[i + 1].1 ∧ L[i].2 = !L[i + 1].2))
    {s : Fin L.length} (hp : IsFirstCollision p v L s)
    (hy : ∀ k : Fin (s.1 + 1), y ≠ pathVertex p v L k.1)
    {m : Fin (s.1 + 1)} (hm : pathVertex p v L (s.1 + 1) = pathVertex p v L m.1) :
    let p' := swapStepPerm L[s.1] (pathVertex p v L m.1) y p
    (∀ k ≤ s.1, pathVertex p' v L k = pathVertex p v L k) ∧
      pathVertex p' v L (s.1 + 1) = y := by
  intro p'
  let xm := pathVertex p v L m.1
  have hstep : ∀ k < s.1, (hk : k < L.length) →
      permOfLetter p' L[k] (pathVertex p v L k) = permOfLetter p L[k] (pathVertex p v L k) := by
    intro k hks hkL
    by_cases hgen : L[k].1 = L[s.1].1
    · by_cases hsign : L[k].2 = L[s.1].2
      · have hLk : L[k] = L[s.1] := Prod.ext hgen hsign
        rw [show p' = swapStepPerm L[s.1] xm y p from rfl, hLk,
          permOfLetter_swapStepPerm_self, Equiv.Perm.mul_apply, ← hLk,
          ← pathVertex_succ p v L hkL]
        have hne_y : pathVertex p v L (k + 1) ≠ y :=
          (hy ⟨k + 1, by omega⟩).symm
        have hne_xm : pathVertex p v L (k + 1) ≠ xm := by
          intro heq
          have hk1_eq : (⟨k + 1, by omega⟩ : Fin (s.1 + 1)) = m := hp.1 heq
          have hval : permOfLetter p L[s.1] (pathVertex p v L k) =
              permOfLetter p L[s.1] (pathVertex p v L s.1) := by
            calc permOfLetter p L[s.1] (pathVertex p v L k)
                = permOfLetter p L[k] (pathVertex p v L k) := by rw [hLk]
              _ = pathVertex p v L (k + 1) := (pathVertex_succ p v L hkL).symm
              _ = xm := heq
              _ = pathVertex p v L (s.1 + 1) := hm.symm
              _ = permOfLetter p L[s.1] (pathVertex p v L s.1) := pathVertex_succ p v L s.2
          have hks_eq : pathVertex p v L k = pathVertex p v L s.1 :=
            (permOfLetter p L[s.1]).injective hval
          have hfin : (⟨k, by omega⟩ : Fin (s.1 + 1)) = ⟨s.1, Nat.lt_succ_self _⟩ :=
            hp.1 hks_eq
          have : k = s.1 := congrArg Fin.val hfin
          omega
        exact Equiv.swap_apply_of_ne_of_ne hne_xm hne_y
      · rw [show p' = swapStepPerm L[s.1] xm y p from rfl,
          permOfLetter_swapStepPerm_opp xm y p hgen hsign, Equiv.Perm.mul_apply]
        have hne_y : pathVertex p v L k ≠ y := (hy ⟨k, by omega⟩).symm
        have hne_xm : pathVertex p v L k ≠ xm := by
          intro heq
          have hk_eq : (⟨k, by omega⟩ : Fin (s.1 + 1)) = m := hp.1 heq
          have hinv : permOfLetter p L[s.1] = (permOfLetter p L[k])⁻¹ := by
            have hsign' : L[s.1].2 = !L[k].2 := by
              cases hb1 : L[s.1].2 <;> cases hb2 : L[k].2 <;> simp_all
            have hLseq : L[s.1] = (L[k].1, !L[k].2) := Prod.ext hgen.symm hsign'
            rw [permOfLetter_inv_letter, hLseq]
          have hval : permOfLetter p L[s.1] (pathVertex p v L (k + 1)) =
              permOfLetter p L[s.1] (pathVertex p v L s.1) := by
            calc permOfLetter p L[s.1] (pathVertex p v L (k + 1))
                = (permOfLetter p L[k])⁻¹ (permOfLetter p L[k] (pathVertex p v L k)) := by
                  rw [hinv, pathVertex_succ p v L hkL]
              _ = pathVertex p v L k := (permOfLetter p L[k]).symm_apply_apply _
              _ = xm := heq
              _ = pathVertex p v L (s.1 + 1) := hm.symm
              _ = permOfLetter p L[s.1] (pathVertex p v L s.1) := pathVertex_succ p v L s.2
          have hk1s : pathVertex p v L (k + 1) = pathVertex p v L s.1 :=
            (permOfLetter p L[s.1]).injective hval
          have hfin : (⟨k + 1, by omega⟩ : Fin (s.1 + 1)) = ⟨s.1, Nat.lt_succ_self _⟩ :=
            hp.1 hk1s
          have hk1 : k + 1 = s.1 := congrArg Fin.val hfin
          have helem : L[k + 1]'(by omega) = L[s.1] := by congr 1
          have hgen' : L[k].1 = (L[k + 1]'(by omega)).1 := by rw [helem, hgen]
          have hsign' : L[k].2 = !(L[k + 1]'(by omega)).2 := by
            rw [helem]
            cases hb1 : L[k].2 <;> cases hb2 : L[s.1].2 <;> simp_all
          exact hnoinv k (by omega) ⟨hgen', hsign'⟩
        rw [Equiv.swap_apply_of_ne_of_ne hne_xm hne_y]
    · rw [show p' = swapStepPerm L[s.1] xm y p from rfl,
        permOfLetter_swapStepPerm_other xm y p hgen]
  have hprefix : ∀ k ≤ s.1, pathVertex p' v L k = pathVertex p v L k :=
    pathVertex_congr (Nat.le_of_lt s.2) hstep
  refine ⟨hprefix, ?_⟩
  rw [pathVertex_succ p' v L s.2, hprefix s.1 le_rfl]
  rw [show p' = swapStepPerm L[s.1] xm y p from rfl,
    permOfLetter_swapStepPerm_self, Equiv.Perm.mul_apply, ← pathVertex_succ p v L s.2, hm]
  exact Equiv.swap_apply_left xm y

private lemma card_isFirstCollision_mul_le {d : ℕ} (v : Fin d) {L : List (Fin 2 × Bool)}
    (hnoinv : ∀ i (hi : i + 1 < L.length), ¬ (L[i].1 = L[i + 1].1 ∧ L[i].2 = !L[i + 1].2))
    (s : Fin L.length)
    [DecidablePred fun p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d) ↦ IsFirstCollision p v L s] :
    (Finset.univ.filter fun p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d) ↦
        IsFirstCollision p v L s).card * (d - (s.1 + 1)) ≤
      Fintype.card (Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) * (s.1 + 1) := by
  classical
  let E := Finset.univ.filter fun p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d) ↦
    IsFirstCollision p v L s
  let avail (p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) : Finset (Fin d) :=
    Finset.univ.filter fun y : Fin d ↦ ∀ k : Fin (s.1 + 1), y ≠ pathVertex p v L k.1
  let Dom : Finset (Σ _ : Equiv.Perm (Fin d) × Equiv.Perm (Fin d), Fin d) := E.sigma avail
  have havail_card : ∀ p ∈ E, (avail p).card = d - (s.1 + 1) := by
    intro p hp
    have hinj : Function.Injective (fun k : Fin (s.1 + 1) ↦ pathVertex p v L k.1) :=
      (Finset.mem_filter.mp hp).2.1
    let vis : Finset (Fin d) := Finset.univ.image fun k : Fin (s.1 + 1) ↦ pathVertex p v L k.1
    have hvis_card : vis.card = s.1 + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hav : avail p = Finset.univ \ vis := by
      ext y
      simp [avail, vis, eq_comm]
    rw [hav, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hvis_card]
  have hDom_card : Dom.card = E.card * (d - (s.1 + 1)) := by
    rw [Finset.card_sigma, Finset.sum_congr rfl havail_card, Finset.sum_const, smul_eq_mul]
  let f : (Σ _ : Equiv.Perm (Fin d) × Equiv.Perm (Fin d), Fin d) →
      (Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) × Fin (s.1 + 1) :=
    fun ⟨p, y⟩ ↦
      if hp : IsFirstCollision p v L s then
        let m := Classical.choose hp.2
        (swapStepPerm L[s.1] (pathVertex p v L m.1) y p, m)
      else (p, ⟨0, Nat.zero_lt_succ _⟩)
  have hf_inj : Set.InjOn f (Dom : Set _) := by
    intro ⟨p₁, y₁⟩ h₁ ⟨p₂, y₂⟩ h₂ hfeq
    have hp₁E : p₁ ∈ E := (Finset.mem_sigma.mp h₁).1
    have hp₂E : p₂ ∈ E := (Finset.mem_sigma.mp h₂).1
    have hy₁ : y₁ ∈ avail p₁ := (Finset.mem_sigma.mp h₁).2
    have hy₂ : y₂ ∈ avail p₂ := (Finset.mem_sigma.mp h₂).2
    have hp₁ : IsFirstCollision p₁ v L s := (Finset.mem_filter.mp hp₁E).2
    have hp₂ : IsFirstCollision p₂ v L s := (Finset.mem_filter.mp hp₂E).2
    let m₁ := Classical.choose hp₁.2
    let m₂ := Classical.choose hp₂.2
    have hm₁ : pathVertex p₁ v L (s.1 + 1) = pathVertex p₁ v L m₁.1 := Classical.choose_spec hp₁.2
    have hm₂ : pathVertex p₂ v L (s.1 + 1) = pathVertex p₂ v L m₂.1 := Classical.choose_spec hp₂.2
    have hf₁ : f ⟨p₁, y₁⟩ = (swapStepPerm L[s.1] (pathVertex p₁ v L m₁.1) y₁ p₁, m₁) := by
      simp [f, hp₁, m₁]
    have hf₂ : f ⟨p₂, y₂⟩ = (swapStepPerm L[s.1] (pathVertex p₂ v L m₂.1) y₂ p₂, m₂) := by
      simp [f, hp₂, m₂]
    rw [hf₁, hf₂] at hfeq
    have hp'_eq : swapStepPerm L[s.1] (pathVertex p₁ v L m₁.1) y₁ p₁ =
        swapStepPerm L[s.1] (pathVertex p₂ v L m₂.1) y₂ p₂ := congrArg Prod.fst hfeq
    have hm_eq : m₁ = m₂ := congrArg Prod.snd hfeq
    have htr₁ := pathVertex_swapStepPerm_eq hnoinv hp₁
      (fun k ↦ (Finset.mem_filter.mp hy₁).2 k) hm₁
    have htr₂ := pathVertex_swapStepPerm_eq hnoinv hp₂
      (fun k ↦ (Finset.mem_filter.mp hy₂).2 k) hm₂
    have hy_eq : y₁ = y₂ := by
      calc y₁ = pathVertex (swapStepPerm L[s.1] (pathVertex p₁ v L m₁.1) y₁ p₁) v L (s.1 + 1) :=
              htr₁.2.symm
        _ = pathVertex (swapStepPerm L[s.1] (pathVertex p₂ v L m₂.1) y₂ p₂) v L (s.1 + 1) := by
              rw [hp'_eq]
        _ = y₂ := htr₂.2
    have hxm_eq : pathVertex p₁ v L m₁.1 = pathVertex p₂ v L m₂.1 := by
      have hm₁_le : m₁.1 ≤ s.1 := Nat.lt_succ_iff.mp m₁.2
      have hm₂_le : m₂.1 ≤ s.1 := Nat.lt_succ_iff.mp m₂.2
      calc pathVertex p₁ v L m₁.1
          = pathVertex (swapStepPerm L[s.1] (pathVertex p₁ v L m₁.1) y₁ p₁) v L m₁.1 :=
            (htr₁.1 m₁.1 hm₁_le).symm
        _ = pathVertex (swapStepPerm L[s.1] (pathVertex p₂ v L m₂.1) y₂ p₂) v L m₂.1 := by
            rw [hp'_eq, hm_eq]
        _ = pathVertex p₂ v L m₂.1 := htr₂.1 m₂.1 hm₂_le
    have hp_eq : p₁ = p₂ := by
      calc p₁ = swapStepPerm L[s.1] (pathVertex p₁ v L m₁.1) y₁
            (swapStepPerm L[s.1] (pathVertex p₁ v L m₁.1) y₁ p₁) :=
            (swapStepPerm_involutive _ _ _ _).symm
        _ = swapStepPerm L[s.1] (pathVertex p₂ v L m₂.1) y₂
            (swapStepPerm L[s.1] (pathVertex p₂ v L m₂.1) y₂ p₂) := by
            rw [hp'_eq, hxm_eq, hy_eq]
        _ = p₂ := swapStepPerm_involutive _ _ _ _
    subst hp_eq hy_eq
    rfl
  have hle := Finset.card_le_card_of_injOn f (fun x _ ↦ Finset.mem_univ (f x)) hf_inj
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hDom_card] at hle
  exact hle

private lemma two_mul_sum_range_succ (ℓ : ℕ) :
    2 * ∑ s ∈ Finset.range ℓ, (s + 1) = ℓ * (ℓ + 1) := by
  induction ℓ with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring

/-- Pointwise fixed-point probability bound for a nontrivial word `w : FreeGroup (Fin 2)`. -/
theorem prob_fix_eq_le {w : FreeGroup (Fin 2)} (hw : w ≠ 1) {d : ℕ}
    (hd : w.toWord.length < d) (v : Fin d) :
    (unifPermPairMeasure d).real {p | freeGroupTwoPermHom p w v = v} ≤
      (w.toWord.length * (w.toWord.length + 1) : ℝ) / (2 * (d - w.toWord.length : ℝ)) := by
  classical
  let L : List (Fin 2 × Bool) := w.toWord.reverse
  let ℓ : ℕ := w.toWord.length
  have hLlen : L.length = ℓ := List.length_reverse
  have hℓ_pos : 0 < ℓ := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    apply hw
    rw [← FreeGroup.toWord_eq_nil_iff]
    exact List.length_eq_zero_iff.mp h0
  have hnoinv : ∀ i (hi : i + 1 < L.length), ¬ (L[i].1 = L[i + 1].1 ∧ L[i].2 = !L[i + 1].2) :=
    fun i hi ↦ no_inv_adj_reverse FreeGroup.isReduced_toWord hi
  let FixP : Finset (Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) :=
    Finset.univ.filter fun p ↦ freeGroupTwoPermHom p w v = v
  let E : Fin L.length → Finset (Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) := fun s ↦
    Finset.univ.filter fun p ↦ IsFirstCollision p v L s
  have hsub : FixP ⊆ Finset.univ.biUnion E := by
    intro p hp
    have hfix_hom : freeGroupTwoPermHom p w v = v := (Finset.mem_filter.mp hp).2
    have hfix_path : pathVertex p v L L.length = v := by
      rw [pathVertex_length]
      dsimp only [L]
      rw [foldl_permOfLetter_reverse, FreeGroup.mk_toWord]
      exact hfix_hom
    obtain ⟨s, hs⟩ := exists_isFirstCollision (by omega) hfix_path
    exact Finset.mem_biUnion.mpr
      ⟨s, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
  have hcard_le : FixP.card ≤ ∑ s : Fin L.length, (E s).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hnat : 2 * FixP.card * (d - ℓ) ≤
      Fintype.card (Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) * (ℓ * (ℓ + 1)) := by
    calc 2 * FixP.card * (d - ℓ)
        ≤ 2 * (∑ s : Fin L.length, (E s).card) * (d - ℓ) := by gcongr
      _ = 2 * ∑ s : Fin L.length, (E s).card * (d - ℓ) := by
          rw [mul_assoc, Finset.sum_mul]
      _ ≤ 2 * ∑ s : Fin L.length, (E s).card * (d - (s.1 + 1)) := by
          gcongr with s
          omega
      _ ≤ 2 * ∑ s : Fin L.length,
            Fintype.card (Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) * (s.1 + 1) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun s _ ↦ card_isFirstCollision_mul_le v hnoinv s) (by norm_num)
      _ = Fintype.card (Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) *
            (2 * ∑ s : Fin L.length, (s.1 + 1)) := by
          rw [← Finset.mul_sum]
          ring
      _ = Fintype.card (Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) * (ℓ * (ℓ + 1)) := by
          congr 1
          rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i + 1) L.length, hLlen,
            two_mul_sum_range_succ]
  have hreal_set : {p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d) |
      freeGroupTwoPermHom p w v = v} = (FixP : Set _) := by
    ext p
    simp [FixP]
  rw [hreal_set, unifPermPairMeasure_def, Finset.uniformOn_univ_real_finset]
  have hden1 : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) : ℝ) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hden2 : (0 : ℝ) < 2 * (d - ℓ : ℝ) := by
    have hlt : (ℓ : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hd
    linarith
  have hnatR : (2 : ℝ) * (FixP.card : ℝ) * (d - ℓ : ℝ) ≤
      (Fintype.card (Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) : ℝ) * (ℓ * (ℓ + 1) : ℝ) := by
    have hcast : ((2 * FixP.card * (d - ℓ) : ℕ) : ℝ) ≤
        ((Fintype.card (Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) * (ℓ * (ℓ + 1)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    have hsub_cast : ((d - ℓ : ℕ) : ℝ) = (d : ℝ) - (ℓ : ℝ) := Nat.cast_sub hd.le
    push_cast at hcast
    rwa [hsub_cast] at hcast
  rw [div_le_div_iff₀ hden1 hden2]
  linarith

/-- Expected fixed-point count bound for a nontrivial word `w : FreeGroup (Fin 2)`. -/
theorem expected_fixCard_le {w : FreeGroup (Fin 2)} (hw : w ≠ 1) {d : ℕ}
    (hd : 2 * w.toWord.length ≤ d) :
    ∫ p, ((Finset.univ.filter fun v : Fin d ↦ freeGroupTwoPermHom p w v = v).card : ℝ)
        ∂unifPermPairMeasure d ≤
      (w.toWord.length * (w.toWord.length + 1) : ℝ) := by
  classical
  let ℓ : ℕ := w.toWord.length
  have hℓ_pos : 0 < ℓ := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    apply hw
    rw [← FreeGroup.toWord_eq_nil_iff]
    exact List.length_eq_zero_iff.mp h0
  have hd_gt : ℓ < d := by omega
  have hd_pos : 0 < d := by omega
  have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  rw [unifPermPairMeasure_def, TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul]
  have hsum_eq : ∑ p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d),
      ((Finset.univ.filter fun v : Fin d ↦ freeGroupTwoPermHom p w v = v).card : ℝ) =
      ∑ v : Fin d, ((Finset.univ.filter fun p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d) ↦
        freeGroupTwoPermHom p w v = v).card : ℝ) := by
    simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_comm
  rw [hsum_eq, Finset.mul_sum]
  have hterm : ∀ v : Fin d,
      (Fintype.card (Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) : ℝ)⁻¹ *
        ((Finset.univ.filter fun p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d) ↦
          freeGroupTwoPermHom p w v = v).card : ℝ) ≤
        (ℓ * (ℓ + 1) : ℝ) / (d : ℝ) := by
    intro v
    have hprob := prob_fix_eq_le hw hd_gt v
    have hreal : (unifPermPairMeasure d).real
        {p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d) | freeGroupTwoPermHom p w v = v} =
        (Fintype.card (Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) : ℝ)⁻¹ *
          ((Finset.univ.filter fun p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d) ↦
            freeGroupTwoPermHom p w v = v).card : ℝ) := by
      have hset : {p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d) |
          freeGroupTwoPermHom p w v = v} =
          ((Finset.univ.filter fun p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d) ↦
            freeGroupTwoPermHom p w v = v) : Set _) := by
        ext p
        simp
      rw [hset, unifPermPairMeasure_def, Finset.uniformOn_univ_real_finset, div_eq_inv_mul]
    rw [← hreal]
    refine hprob.trans ?_
    have hden_le : (d : ℝ) ≤ 2 * (d - ℓ : ℝ) := by
      have hd_cast : ((2 * ℓ : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
      push_cast at hd_cast
      linarith
    have hnum_nonneg : (0 : ℝ) ≤ (ℓ * (ℓ + 1) : ℝ) := by positivity
    exact div_le_div_of_nonneg_left hnum_nonneg hd_posR hden_le
  calc ∑ v : Fin d,
        (Fintype.card (Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) : ℝ)⁻¹ *
          ((Finset.univ.filter fun p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d) ↦
            freeGroupTwoPermHom p w v = v).card : ℝ)
      ≤ ∑ _v : Fin d, (ℓ * (ℓ + 1) : ℝ) / (d : ℝ) := Finset.sum_le_sum fun v _ ↦ hterm v
    _ = (d : ℝ) * ((ℓ * (ℓ + 1) : ℝ) / (d : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (ℓ * (ℓ + 1) : ℝ) := mul_div_cancel₀ _ hd_posR.ne'

/-- Convergence in probability of the normalized fixed-point count for any nontrivial
`w : FreeGroup (Fin 2)`. -/
theorem tendsto_prob_fixCard_div_gt {w : FreeGroup (Fin 2)} (hw : w ≠ 1) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun d : ℕ ↦
      (unifPermPairMeasure d).real
        {p | η < ((Finset.univ.filter fun v : Fin d ↦
          freeGroupTwoPermHom p w v = v).card : ℝ) / (d : ℝ)})
      atTop (𝓝 0) := by
  classical
  let ℓ : ℕ := w.toWord.length
  have hℓ_pos : 0 < ℓ := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    apply hw
    rw [← FreeGroup.toWord_eq_nil_iff]
    exact List.length_eq_zero_iff.mp h0
  let bound : ℕ → ℝ := fun d ↦ (ℓ * (ℓ + 1) : ℝ) / (η * (d : ℝ))
  have hbound_zero : Tendsto bound atTop (𝓝 0) := by
    have hmul : Tendsto (fun d : ℕ ↦ η * (d : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hη tendsto_natCast_atTop_atTop
    simpa [bound] using tendsto_const_nhds.div_atTop hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_zero
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop (2 * ℓ)] with d hd
  have hd_pos : 0 < d := by omega
  have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  let f : Equiv.Perm (Fin d) × Equiv.Perm (Fin d) → ℝ := fun p ↦
    ((Finset.univ.filter fun v : Fin d ↦ freeGroupTwoPermHom p w v = v).card : ℝ)
  have hsub : {p | η < f p / (d : ℝ)} ⊆ {p | η * (d : ℝ) ≤ f p} := by
    intro p hp
    exact le_of_lt ((lt_div_iff₀ hd_posR).mp hp)
  have hmeas_le : (unifPermPairMeasure d).real {p | η < f p / (d : ℝ)} ≤
      (unifPermPairMeasure d).real {p | η * (d : ℝ) ≤ f p} :=
    measureReal_mono hsub
  have hmarkov : (η * (d : ℝ)) * (unifPermPairMeasure d).real {p | η * (d : ℝ) ≤ f p} ≤
      ∫ p, f p ∂unifPermPairMeasure d :=
    MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
      (by
        rw [unifPermPairMeasure_def, ← Finset.coe_univ]
        exact Finset.integrable_uniformOn_finset Finset.univ f)
      (η * (d : ℝ))
  have hexp : ∫ p, f p ∂unifPermPairMeasure d ≤ (ℓ * (ℓ + 1) : ℝ) :=
    expected_fixCard_le hw hd
  have hηd_pos : 0 < η * (d : ℝ) := mul_pos hη hd_posR
  exact hmeas_le.trans ((le_div_iff₀' hηd_pos).mpr (hmarkov.trans hexp))

end AsymptoticFree

/-! ### 2. Deterministic uniform approximation (`prop:uniform-sequence`) -/

section UniformSequence

private noncomputable def unifWordSeq : ℕ → FreeGroup (Fin 2) :=
  let _ : Countable (FreeGroup (Fin 2)) :=
    Function.Injective.countable FreeGroup.toWord_injective
  let _ : Countable {w : FreeGroup (Fin 2) // w ≠ 1} := Subtype.countable
  let _ : Nonempty {w : FreeGroup (Fin 2) // w ≠ 1} := ⟨⟨FreeGroup.of 0, FreeGroup.of_ne_one 0⟩⟩
  fun n ↦ (Classical.choose (exists_surjective_nat {w : FreeGroup (Fin 2) // w ≠ 1}) n).1

private lemma unifWordSeq_ne_one (n : ℕ) : unifWordSeq n ≠ 1 := by
  let _ : Countable (FreeGroup (Fin 2)) :=
    Function.Injective.countable FreeGroup.toWord_injective
  let _ : Countable {w : FreeGroup (Fin 2) // w ≠ 1} := Subtype.countable
  let _ : Nonempty {w : FreeGroup (Fin 2) // w ≠ 1} := ⟨⟨FreeGroup.of 0, FreeGroup.of_ne_one 0⟩⟩
  exact (Classical.choose (exists_surjective_nat {w : FreeGroup (Fin 2) // w ≠ 1}) n).2

private lemma exists_unifWordSeq_eq {w : FreeGroup (Fin 2)} (hw : w ≠ 1) :
    ∃ n : ℕ, unifWordSeq n = w := by
  let _ : Countable (FreeGroup (Fin 2)) :=
    Function.Injective.countable FreeGroup.toWord_injective
  let _ : Countable {w : FreeGroup (Fin 2) // w ≠ 1} := Subtype.countable
  let _ : Nonempty {w : FreeGroup (Fin 2) // w ≠ 1} := ⟨⟨FreeGroup.of 0, FreeGroup.of_ne_one 0⟩⟩
  obtain ⟨n, hn⟩ :=
    Classical.choose_spec (exists_surjective_nat {w : FreeGroup (Fin 2) // w ≠ 1}) ⟨w, hw⟩
  exact ⟨n, congrArg Subtype.val hn⟩

private lemma exists_good_permPair (minD n : ℕ) :
    ∃ (d : ℕ) (p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d)),
      minD ≤ d ∧ 0 < d ∧
      (actionGraphIndepNum (freeGroupTwoPermHom p) : ℝ) < (9 / 20 : ℝ) * (d : ℝ) ∧
      ∀ j ≤ n, ((Finset.univ.filter fun v : Fin d ↦
        freeGroupTwoPermHom p (unifWordSeq j) v = v).card : ℝ) / (d : ℝ) ≤
          1 / (2 * ((n : ℝ) + 1)) := by
  classical
  have h1 : ∀ᶠ d : ℕ in atTop,
      (unifPermPairMeasure d).real
        {p | (9 / 20 : ℝ) * (d : ℝ) ≤ (actionGraphIndepNum (freeGroupTwoPermHom p) : ℝ)} <
        (1 / 2 : ℝ) :=
    tendsto_prob_indepNum_ge_nine_twentieths.eventually_lt_const (by norm_num)
  have hη : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
  have h2 : ∀ j ∈ Finset.range (n + 1), ∀ᶠ d : ℕ in atTop,
      (unifPermPairMeasure d).real
        {p | 1 / (2 * ((n : ℝ) + 1)) <
          ((Finset.univ.filter fun v : Fin d ↦
            freeGroupTwoPermHom p (unifWordSeq j) v = v).card : ℝ) / (d : ℝ)} <
        1 / (2 * ((n : ℝ) + 1)) := by
    intro j _
    exact (tendsto_prob_fixCard_div_gt (unifWordSeq_ne_one j) hη).eventually_lt_const hη
  have h2_all : ∀ᶠ d : ℕ in atTop, ∀ j ∈ Finset.range (n + 1),
      (unifPermPairMeasure d).real
        {p | 1 / (2 * ((n : ℝ) + 1)) <
          ((Finset.univ.filter fun v : Fin d ↦
            freeGroupTwoPermHom p (unifWordSeq j) v = v).card : ℝ) / (d : ℝ)} <
        1 / (2 * ((n : ℝ) + 1)) :=
    (Finset.eventually_all (Finset.range (n + 1))).mpr h2
  obtain ⟨d, hd_min, hd_pos, hd_indep, hd_fix⟩ :=
    (eventually_ge_atTop minD |>.and (eventually_ge_atTop 1 |>.and (h1.and h2_all))).exists
  let E_indep : Set (Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) :=
    {p | (9 / 20 : ℝ) * (d : ℝ) ≤ (actionGraphIndepNum (freeGroupTwoPermHom p) : ℝ)}
  let E_fix : ℕ → Set (Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) := fun j ↦
    {p | 1 / (2 * ((n : ℝ) + 1)) <
      ((Finset.univ.filter fun v : Fin d ↦
        freeGroupTwoPermHom p (unifWordSeq j) v = v).card : ℝ) / (d : ℝ)}
  let Bad : Set (Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) :=
    E_indep ∪ ⋃ j ∈ Finset.range (n + 1), E_fix j
  have hbad_lt : (unifPermPairMeasure d).real Bad < 1 := by
    have hle1 : (unifPermPairMeasure d).real Bad ≤
        (unifPermPairMeasure d).real E_indep +
          (unifPermPairMeasure d).real (⋃ j ∈ Finset.range (n + 1), E_fix j) :=
      measureReal_union_le E_indep _
    have hle2 : (unifPermPairMeasure d).real (⋃ j ∈ Finset.range (n + 1), E_fix j) ≤
        ∑ j ∈ Finset.range (n + 1), (unifPermPairMeasure d).real (E_fix j) :=
      measureReal_biUnion_finset_le (Finset.range (n + 1)) E_fix
    have hsum_lt : ∑ j ∈ Finset.range (n + 1), (unifPermPairMeasure d).real (E_fix j) <
        ∑ _j ∈ Finset.range (n + 1), (1 / (2 * ((n : ℝ) + 1))) :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ hd_fix
    have hsum_eq : ∑ _j ∈ Finset.range (n + 1), (1 / (2 * ((n : ℝ) + 1))) = (1 / 2 : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hn]
    linarith
  have hcomp_ne : Badᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    have huniv : (unifPermPairMeasure d).real Bad = 1 := by
      rw [hemp, Measure.real, measure_univ, ENNReal.toReal_one]
    linarith
  obtain ⟨p, hp⟩ := hcomp_ne
  simp only [Bad, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hp
  refine ⟨d, p, hd_min, hd_pos, lt_of_not_ge hp.1, fun j hj ↦ ?_⟩
  exact le_of_not_gt (hp.2 j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

private noncomputable def chooseUnifStep (minD n : ℕ) :
    {dp : Σ d : ℕ, Equiv.Perm (Fin d) × Equiv.Perm (Fin d) //
      minD ≤ dp.1 ∧ 0 < dp.1 ∧
      (actionGraphIndepNum (freeGroupTwoPermHom dp.2) : ℝ) < (9 / 20 : ℝ) * (dp.1 : ℝ) ∧
      ∀ j ≤ n, ((Finset.univ.filter fun v : Fin dp.1 ↦
        freeGroupTwoPermHom dp.2 (unifWordSeq j) v = v).card : ℝ) / (dp.1 : ℝ) ≤
          1 / (2 * ((n : ℝ) + 1))} :=
  let d := Classical.choose (exists_good_permPair minD n)
  let p := Classical.choose (Classical.choose_spec (exists_good_permPair minD n))
  ⟨⟨d, p⟩, Classical.choose_spec (Classical.choose_spec (exists_good_permPair minD n))⟩

private noncomputable def unifStepSeq : ℕ →
    {dp : Σ d : ℕ, Equiv.Perm (Fin d) × Equiv.Perm (Fin d) //
      0 < dp.1 ∧
      (actionGraphIndepNum (freeGroupTwoPermHom dp.2) : ℝ) < (9 / 20 : ℝ) * (dp.1 : ℝ)}
  | 0 =>
      let s := chooseUnifStep 1 0
      ⟨s.1, s.2.2.1, s.2.2.2.1⟩
  | n + 1 =>
      let prev := unifStepSeq n
      let s := chooseUnifStep (prev.1.1 + 1) (n + 1)
      ⟨s.1, s.2.2.1, s.2.2.2.1⟩

/-- Dimension sequence `|V_n|` for the deterministic uniform sofic approximation. -/
noncomputable def dUnif (n : ℕ) : ℕ := (unifStepSeq n).1.1

/-- Homomorphic sofic approximation `Σ_unif` built from uniform random permutations. -/
noncomputable def sigmaUnif (n : ℕ) : FreeGroup (Fin 2) →* Equiv.Perm (Fin (dUnif n)) :=
  freeGroupTwoPermHom (unifStepSeq n).1.2

theorem dUnif_pos (n : ℕ) : 0 < dUnif n := (unifStepSeq n).2.1

theorem strictMono_dUnif : StrictMono dUnif := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  change (unifStepSeq n).1.1 < (unifStepSeq (n + 1)).1.1
  have h := (chooseUnifStep ((unifStepSeq n).1.1 + 1) (n + 1)).2.1
  change (unifStepSeq n).1.1 + 1 ≤ (unifStepSeq (n + 1)).1.1 at h
  omega

private lemma unifStepSeq_fix_le (n j : ℕ) (hj : j ≤ n) :
    ((Finset.univ.filter fun v : Fin (dUnif n) ↦
      sigmaUnif n (unifWordSeq j) v = v).card : ℝ) / (dUnif n : ℝ) ≤
      1 / (2 * ((n : ℝ) + 1)) := by
  cases n with
  | zero =>
      exact (chooseUnifStep 1 0).2.2.2.2 j hj
  | succ m =>
      exact (chooseUnifStep ((unifStepSeq m).1.1 + 1) (m + 1)).2.2.2.2 j hj

theorem actionGraphIndepNum_sigmaUnif_lt (n : ℕ) :
    (actionGraphIndepNum (sigmaUnif n) : ℝ) < (9 / 20 : ℝ) * (dUnif n : ℝ) :=
  (unifStepSeq n).2.2

theorem isHomSoficApprox_sigmaUnif : IsHomSoficApprox dUnif sigmaUnif := by
  have hinf : Infinite (FreeGroup (Fin 2)) := by
    refine Infinite.of_injective (fun k : ℕ ↦ FreeGroup.of (0 : Fin 2) ^ k) fun a b hab ↦ ?_
    have hnorm := congrArg FreeGroup.norm hab
    simpa [FreeGroup.norm_of_pow] using hnorm
  refine isHomSoficApprox_of_infinite dUnif_pos fun w hw ↦ ?_
  obtain ⟨j, hj⟩ := exists_unifWordSeq_eq hw
  have hzero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ (2 : ℝ) * ((n : ℝ) + 1)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_const_nhds.div_atTop hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun n ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop j] with n hn
  simpa [hj] using unifStepSeq_fix_le n j hn

theorem indepRatioLimsup_sigmaUnif_le : indepRatioLimsup dUnif sigmaUnif ≤ 9 / 20 := by
  rw [indepRatioLimsup_def]
  have hbelow : Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun n ↦ (actionGraphIndepNum (sigmaUnif n) : ℝ) / (dUnif n : ℝ)) :=
    ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun n ↦
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))⟩
  refine Filter.limsup_le_of_le hbelow.isCoboundedUnder_le (Eventually.of_forall fun n ↦ ?_)
  have hd : (0 : ℝ) < (dUnif n : ℝ) := Nat.cast_pos.mpr (dUnif_pos n)
  exact (div_le_iff₀ hd).mpr (actionGraphIndepNum_sigmaUnif_lt n).le

private lemma exists_greedy_indep_subset {r : ℕ} {V : Type*} [Finite V]
    (σ : FreeGroup (Fin r) →* Equiv.Perm V) :
    ∀ k : ℕ, ∀ S : Finset V, S.card ≤ k →
      (∀ v ∈ S, ¬ actionGraphLoop σ v) →
      ∃ I : Finset V, I ⊆ S ∧ IsActionGraphIndep σ (I : Set V) ∧
        S.card ≤ (2 * r + 1) * I.card := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  intro k
  induction k with
  | zero =>
      intro S hS _
      have h0 : S.card = 0 := Nat.le_zero.mp hS
      rw [Finset.card_eq_zero.mp h0]
      exact ⟨∅, Finset.Subset.refl _, by simp [isActionGraphIndep_empty σ], by simp⟩
  | succ k ih =>
      intro S hSk hS_noloop
      by_cases hS : S.Nonempty
      · obtain ⟨v, hvS⟩ := hS
        let Nv : Finset V := insert v
          ((Finset.univ.image fun j : Fin r ↦ σ (FreeGroup.of j) v) ∪
            (Finset.univ.image fun j : Fin r ↦ (σ (FreeGroup.of j))⁻¹ v))
        have hNv_card : Nv.card ≤ 2 * r + 1 := by
          calc Nv.card
              ≤ ((Finset.univ.image fun j : Fin r ↦ σ (FreeGroup.of j) v) ∪
                  (Finset.univ.image fun j : Fin r ↦ (σ (FreeGroup.of j))⁻¹ v)).card + 1 :=
                Finset.card_insert_le _ _
            _ ≤ (Finset.univ.image fun j : Fin r ↦ σ (FreeGroup.of j) v).card +
                  (Finset.univ.image fun j : Fin r ↦ (σ (FreeGroup.of j))⁻¹ v).card + 1 := by
                gcongr
                exact Finset.card_union_le _ _
            _ ≤ r + r + 1 := by
                have hc1 : (Finset.univ.image fun j : Fin r ↦ σ (FreeGroup.of j) v).card ≤ r := by
                  simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin r))))
                have hc2 :
                    (Finset.univ.image fun j : Fin r ↦ (σ (FreeGroup.of j))⁻¹ v).card ≤ r := by
                  simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin r))))
                omega
            _ = 2 * r + 1 := by ring
        let S' := S \ Nv
        have hvNv : v ∈ Nv := Finset.mem_insert_self _ _
        have hvS' : v ∉ S' := fun h ↦ (Finset.mem_sdiff.mp h).2 hvNv
        have hS'_ssub : S' ⊂ S := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.sdiff_subset, fun heq ↦ hvS' (heq ▸ hvS)⟩
        have hS'_le : S'.card ≤ k := by
          have hlt := Finset.card_lt_card hS'_ssub
          omega
        obtain ⟨I', hI'S', hI'indep, hI'card⟩ :=
          ih S' hS'_le fun u hu ↦ hS_noloop u (Finset.sdiff_subset hu)
        have hvI' : v ∉ I' := fun h ↦ hvS' (hI'S' h)
        refine ⟨insert v I', Finset.insert_subset_iff.mpr ⟨hvS, hI'S'.trans Finset.sdiff_subset⟩,
          ?_, ?_⟩
        · rw [isActionGraphIndep_iff]
          intro x hx y hy j
          rw [Finset.mem_coe, Finset.mem_insert] at hx hy
          rcases hx with hx_eq | hxI' <;> rcases hy with hy_eq | hyI'
          · intro heq
            rw [hx_eq, hy_eq] at heq
            exact hS_noloop v hvS (actionGraphLoop_iff.mpr ⟨j, heq⟩)
          · intro heq
            rw [hx_eq] at heq
            have hmem : y ∈ Nv := Finset.mem_insert_of_mem <| Finset.mem_union_left _ <|
              Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq⟩
            exact (Finset.mem_sdiff.mp (hI'S' hyI')).2 hmem
          · intro heq
            rw [hy_eq] at heq
            have hinv : x = (σ (FreeGroup.of j))⁻¹ v := by
              rw [← heq]
              exact ((σ (FreeGroup.of j)).symm_apply_apply x).symm
            have hmem : x ∈ Nv := Finset.mem_insert_of_mem <| Finset.mem_union_right _ <|
              Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hinv.symm⟩
            exact (Finset.mem_sdiff.mp (hI'S' hxI')).2 hmem
          · exact isActionGraphIndep_iff.mp hI'indep x hxI' y hyI' j
        · rw [Finset.card_insert_of_notMem hvI']
          have hcard_split : S.card ≤ S'.card + Nv.card := by
            change S.card ≤ (S \ Nv).card + Nv.card
            have := Finset.card_sdiff_add_card_inter S Nv
            have hinter : (S ∩ Nv).card ≤ Nv.card := Finset.card_le_card Finset.inter_subset_right
            omega
          calc S.card ≤ S'.card + Nv.card := hcard_split
            _ ≤ (2 * r + 1) * I'.card + (2 * r + 1) := by omega
            _ = (2 * r + 1) * (I'.card + 1) := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
        exact ⟨∅, Finset.Subset.refl _, by simp [isActionGraphIndep_empty σ], by simp⟩

/-- Greedy loop-deletion lower bound on the independence number of an action graph:
deleting vertices carrying loops leaves an independent set `I` with
`(2 * r + 1) * I.card ≥ |{v | ¬ actionGraphLoop σ v}|`. -/
theorem actionGraphIndepNum_ge_sub_loops_div {r d : ℕ}
    (σ : FreeGroup (Fin r) →* Equiv.Perm (Fin d))
    [DecidablePred fun v : Fin d ↦ ¬ actionGraphLoop σ v] :
    ∃ I : Finset (Fin d), IsActionGraphIndep σ (I : Set (Fin d)) ∧
      (Finset.univ.filter fun v : Fin d ↦ ¬ actionGraphLoop σ v).card ≤ (2 * r + 1) * I.card := by
  let S := Finset.univ.filter fun v : Fin d ↦ ¬ actionGraphLoop σ v
  obtain ⟨I, _, hI_indep, hI_card⟩ :=
    exists_greedy_indep_subset σ S.card S le_rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
  exact ⟨I, hI_indep, hI_card⟩

theorem one_fifth_le_indepRatioLiminf_sigmaUnif :
    (1 / 5 : ℝ) ≤ indepRatioLiminf dUnif sigmaUnif := by
  classical
  let seq : ℕ → ℝ := fun n ↦ (actionGraphIndepNum (sigmaUnif n) : ℝ) / (dUnif n : ℝ)
  let lb : ℕ → ℝ := fun n ↦
    (1 - ((((Finset.univ.filter fun v : Fin (dUnif n) ↦
          sigmaUnif n (FreeGroup.of 0) v = v).card : ℝ) / (dUnif n : ℝ)) +
        (((Finset.univ.filter fun v : Fin (dUnif n) ↦
          sigmaUnif n (FreeGroup.of 1) v = v).card : ℝ) / (dUnif n : ℝ)))) / 5
  have hlb_le : ∀ n, lb n ≤ seq n := by
    intro n
    obtain ⟨I, hI_indep, hI_card⟩ := actionGraphIndepNum_ge_sub_loops_div (sigmaUnif n)
    have hI_le : I.card ≤ actionGraphIndepNum (sigmaUnif n) := hI_indep.card_le_indepNum
    have hloops_sub :
        (Finset.univ.filter fun v : Fin (dUnif n) ↦ actionGraphLoop (sigmaUnif n) v) ⊆
          (Finset.univ.filter fun v : Fin (dUnif n) ↦ sigmaUnif n (FreeGroup.of 0) v = v) ∪
          (Finset.univ.filter fun v : Fin (dUnif n) ↦ sigmaUnif n (FreeGroup.of 1) v = v) := by
      intro v hv
      obtain ⟨j, hj⟩ := actionGraphLoop_iff.mp (Finset.mem_filter.mp hv).2
      fin_cases j
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    have hloop_card :
        (Finset.univ.filter fun v : Fin (dUnif n) ↦ actionGraphLoop (sigmaUnif n) v).card ≤
          (Finset.univ.filter fun v : Fin (dUnif n) ↦ sigmaUnif n (FreeGroup.of 0) v = v).card +
          (Finset.univ.filter fun v : Fin (dUnif n) ↦ sigmaUnif n (FreeGroup.of 1) v = v).card :=
      (Finset.card_le_card hloops_sub).trans (Finset.card_union_le _ _)
    have hcompl_card :
        (Finset.univ.filter fun v : Fin (dUnif n) ↦ ¬ actionGraphLoop (sigmaUnif n) v).card +
          (Finset.univ.filter fun v : Fin (dUnif n) ↦ actionGraphLoop (sigmaUnif n) v).card =
          dUnif n := by
      rw [add_comm]
      simpa using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (dUnif n))))
        (p := fun v ↦ actionGraphLoop (sigmaUnif n) v)
    have hnat : dUnif n ≤ 5 * actionGraphIndepNum (sigmaUnif n) +
        ((Finset.univ.filter fun v : Fin (dUnif n) ↦ sigmaUnif n (FreeGroup.of 0) v = v).card +
          (Finset.univ.filter fun v : Fin (dUnif n) ↦
            sigmaUnif n (FreeGroup.of 1) v = v).card) := by
      omega
    have hnatR : (dUnif n : ℝ) ≤ 5 * (actionGraphIndepNum (sigmaUnif n) : ℝ) +
        (((Finset.univ.filter fun v : Fin (dUnif n) ↦
            sigmaUnif n (FreeGroup.of 0) v = v).card : ℝ) +
          ((Finset.univ.filter fun v : Fin (dUnif n) ↦
            sigmaUnif n (FreeGroup.of 1) v = v).card : ℝ)) := by
      have hc := (Nat.cast_le (α := ℝ)).mpr hnat
      push_cast at hc
      exact hc
    have hd_pos : (0 : ℝ) < (dUnif n : ℝ) := Nat.cast_pos.mpr (dUnif_pos n)
    rw [show lb n = (1 - ((((Finset.univ.filter fun v : Fin (dUnif n) ↦
          sigmaUnif n (FreeGroup.of 0) v = v).card : ℝ) / (dUnif n : ℝ)) +
        (((Finset.univ.filter fun v : Fin (dUnif n) ↦
          sigmaUnif n (FreeGroup.of 1) v = v).card : ℝ) / (dUnif n : ℝ)))) / 5 from rfl]
    rw [show seq n = (actionGraphIndepNum (sigmaUnif n) : ℝ) / (dUnif n : ℝ) from rfl]
    rw [div_le_div_iff₀ (by norm_num) hd_pos]
    have hdiv : ((Finset.univ.filter fun v : Fin (dUnif n) ↦
          sigmaUnif n (FreeGroup.of 0) v = v).card : ℝ) / (dUnif n : ℝ) * (dUnif n : ℝ) =
        ((Finset.univ.filter fun v : Fin (dUnif n) ↦
          sigmaUnif n (FreeGroup.of 0) v = v).card : ℝ) :=
      div_mul_cancel₀ _ hd_pos.ne'
    have hdiv1 : ((Finset.univ.filter fun v : Fin (dUnif n) ↦
          sigmaUnif n (FreeGroup.of 1) v = v).card : ℝ) / (dUnif n : ℝ) * (dUnif n : ℝ) =
        ((Finset.univ.filter fun v : Fin (dUnif n) ↦
          sigmaUnif n (FreeGroup.of 1) v = v).card : ℝ) :=
      div_mul_cancel₀ _ hd_pos.ne'
    nlinarith
  have hfix0 : Tendsto (fun n ↦ (((Finset.univ.filter fun v : Fin (dUnif n) ↦
      sigmaUnif n (FreeGroup.of 0) v = v).card : ℕ) : ℝ) / (dUnif n : ℝ)) atTop (𝓝 0) :=
    isHomSoficApprox_sigmaUnif.tendsto_fix_div (FreeGroup.of_ne_one 0)
  have hfix1 : Tendsto (fun n ↦ (((Finset.univ.filter fun v : Fin (dUnif n) ↦
      sigmaUnif n (FreeGroup.of 1) v = v).card : ℕ) : ℝ) / (dUnif n : ℝ)) atTop (𝓝 0) :=
    isHomSoficApprox_sigmaUnif.tendsto_fix_div (FreeGroup.of_ne_one 1)
  have hlb_lim : Tendsto lb atTop (𝓝 (1 / 5 : ℝ)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hfix0.add hfix1)).div_const (5 : ℝ)
    simpa [lb] using h
  have hseq_bdd_above : Filter.IsBoundedUnder (· ≤ ·) atTop seq := by
    refine ⟨1, Filter.eventually_map.mpr (Eventually.of_forall fun n : ℕ ↦ ?_)⟩
    have hle : (actionGraphIndepNum (sigmaUnif n) : ℝ) ≤ (dUnif n : ℝ) := by
      simpa using (Nat.cast_le (α := ℝ)).mpr (actionGraphIndepNum_le_card (sigmaUnif n))
    exact div_le_one_of_le₀ hle (Nat.cast_nonneg _)
  have hlb_bdd_below : Filter.IsBoundedUnder (· ≥ ·) atTop lb := by
    obtain ⟨M, hM⟩ := hlb_lim.isBoundedUnder_ge
    exact ⟨M, hM⟩
  rw [indepRatioLiminf_def, ← hlb_lim.liminf_eq]
  exact Filter.liminf_le_liminf (Eventually.of_forall hlb_le) hlb_bdd_below
    hseq_bdd_above.isCoboundedUnder_ge

theorem one_fifth_le_indepRatioLimsup_sigmaUnif :
    (1 / 5 : ℝ) ≤ indepRatioLimsup dUnif sigmaUnif :=
  one_fifth_le_indepRatioLiminf_sigmaUnif.trans
    (indepRatioLiminf_le_indepRatioLimsup dUnif sigmaUnif)

end UniformSequence

/-! ### 3. Main Theorem: Approximation Dependence (`thm:main`) -/

section MainTheorem

theorem soficMeanDim_sigmaUnif_eq :
    Dynamics.soficMeanDim (FreeGroup (Fin 2)) (HardCoreSubshift 2) dUnif
        (fun n g ↦ sigmaUnif n g) =
      ((ENNReal.ofReal (indepRatioLimsup dUnif sigmaUnif) : ℝ≥0∞) : WithBot ℝ≥0∞) :=
  (model_dimension_formula isHomSoficApprox_sigmaUnif).1

theorem one_fifth_le_soficMeanDim_sigmaUnif :
    ((ENNReal.ofReal (1 / 5) : ℝ≥0∞) : WithBot ℝ≥0∞) ≤
      Dynamics.soficMeanDim (FreeGroup (Fin 2)) (HardCoreSubshift 2) dUnif
        (fun n g ↦ sigmaUnif n g) := by
  rw [soficMeanDim_sigmaUnif_eq]
  exact WithBot.coe_le_coe.mpr (ENNReal.ofReal_le_ofReal one_fifth_le_indepRatioLimsup_sigmaUnif)

theorem soficMeanDim_sigmaUnif_le_nine_twentieths :
    Dynamics.soficMeanDim (FreeGroup (Fin 2)) (HardCoreSubshift 2) dUnif
        (fun n g ↦ sigmaUnif n g) ≤
      ((ENNReal.ofReal (9 / 20) : ℝ≥0∞) : WithBot ℝ≥0∞) := by
  rw [soficMeanDim_sigmaUnif_eq]
  exact WithBot.coe_le_coe.mpr (ENNReal.ofReal_le_ofReal indepRatioLimsup_sigmaUnif_le)

/-- **Approximation dependence**: the topologically mixing hard-core subshift
`HardCoreSubshift 2` over `F₂` admits two homomorphic sofic approximations `Σ_unif` and `Σ_bip`
whose sofic mean dimensions satisfy
`1 / 5 ≤ mdim_{Σ_unif}(X_hc) ≤ 9 / 20 < 1 / 2 = mdim_{Σ_bip}(X_hc)`, and in particular are
distinct. -/
theorem approximation_dependence :
    MulAction.IsTopologicallyMixing (FreeGroup (Fin 2)) (HardCoreSubshift 2) ∧
    IsHomSoficApprox dUnif sigmaUnif ∧
    IsHomSoficApprox dBip sigmaBip ∧
    ((ENNReal.ofReal (1 / 5) : ℝ≥0∞) : WithBot ℝ≥0∞) ≤
      Dynamics.soficMeanDim (FreeGroup (Fin 2)) (HardCoreSubshift 2) dUnif
        (fun n g ↦ sigmaUnif n g) ∧
    Dynamics.soficMeanDim (FreeGroup (Fin 2)) (HardCoreSubshift 2) dUnif
        (fun n g ↦ sigmaUnif n g) ≤
      ((ENNReal.ofReal (9 / 20) : ℝ≥0∞) : WithBot ℝ≥0∞) ∧
    ((ENNReal.ofReal (9 / 20) : ℝ≥0∞) : WithBot ℝ≥0∞) <
      ((ENNReal.ofReal (1 / 2) : ℝ≥0∞) : WithBot ℝ≥0∞) ∧
    Dynamics.soficMeanDim (FreeGroup (Fin 2)) (HardCoreSubshift 2) dBip
        (fun n g ↦ sigmaBip n g) =
      ((ENNReal.ofReal (1 / 2) : ℝ≥0∞) : WithBot ℝ≥0∞) ∧
    Dynamics.soficMeanDim (FreeGroup (Fin 2)) (HardCoreSubshift 2) dUnif
        (fun n g ↦ sigmaUnif n g) ≠
      Dynamics.soficMeanDim (FreeGroup (Fin 2)) (HardCoreSubshift 2) dBip
        (fun n g ↦ sigmaBip n g) := by
  have hlt : ((ENNReal.ofReal (9 / 20) : ℝ≥0∞) : WithBot ℝ≥0∞) <
      ((ENNReal.ofReal (1 / 2) : ℝ≥0∞) : WithBot ℝ≥0∞) :=
    WithBot.coe_lt_coe.mpr ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
  have hne :
      Dynamics.soficMeanDim (FreeGroup (Fin 2)) (HardCoreSubshift 2) dUnif
          (fun n g ↦ sigmaUnif n g) ≠
        Dynamics.soficMeanDim (FreeGroup (Fin 2)) (HardCoreSubshift 2) dBip
          (fun n g ↦ sigmaBip n g) := by
    rw [soficMeanDim_sigmaBip]
    exact ne_of_lt (soficMeanDim_sigmaUnif_le_nine_twentieths.trans_lt hlt)
  exact ⟨isTopologicallyMixing_hardCoreSubshift 2, isHomSoficApprox_sigmaUnif,
    isHomSoficApprox_sigmaBip, one_fifth_le_soficMeanDim_sigmaUnif,
    soficMeanDim_sigmaUnif_le_nine_twentieths, hlt, soficMeanDim_sigmaBip, hne⟩

end MainTheorem

end Papers.arxiv_2607_21398
