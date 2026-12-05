module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Chukhin, Alexander S. Kulikov, Ivan
   Mihajlin, Alexander Smal, "The Greedy Superstring Algorithm Achieves Ratio 2 for Strings of
   Length 6 Already", arXiv:2608.20018, https://arxiv.org/abs/2608.20018. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20018.Greedy
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower Bound for Length-`k` Strings when `k ≥ 6` (`ρ_k ≥ 2`)

This file formalizes Section 3 of Chukhin, Kulikov, Mihajlin, and Smal (`arXiv:2608.20018`),
establishing:
1. The cyclic-spectrum greedy property (Section 3.1): when `|CSpec_k(u)| = |u|`, every cyclic
   superstring `csubstr_{|u|+k-1}(u, i)` is a valid output of `GREEDY` on `CSpec_k(u)`.
2. Theorem 3.1 (`thm:rhok-lower`): for every `k ≥ 6`, the greedy approximation ratio satisfies
   `ρ_k ≥ 2` (covering both `k = 6` and `k ≥ 7` uniformly via `d = k - 6`).

## Main definitions

* `SymK d t`: finite alphabet `{A, B, Y₀, …, Y_{d-1}, X₀, …, X_{t-1}}`.
* `pWord d t i`, `qWord d t i`: the base strings `ABAAB X_i y` and `AB X_i y`.
* `instK d t`: the `(d + 6)`-SCS instance `⋃ i, CSpec_{d+6}(p_i) ∪ CSpec_{d+6}(q_i)`.
* `optWordK d t`: the common superstring of `instK d t` of length `(2d + 9)t + d + 5`.

## Main results

* `greedyOutput_cspectrum_csubstr`: Section 3.1 cyclic-spectrum greedy property.
* `approxRatio_ge_two`: Theorem 3.1 (`thm:rhok-lower`), `6 ≤ k → (2 : ℝ) ≤ approxRatio k`.
* `approxRatio_six_ge_two`: the `k = 6` specialization `(2 : ℝ) ≤ approxRatio 6`.

## References

* N. Chukhin, A. S. Kulikov, I. Mihajlin, A. Smal, *The Greedy Superstring Algorithm Achieves
  Ratio 2 for Strings of Length 6 Already*, arXiv:2608.20018, Section 3.
-/

namespace Papers.arxiv_2608_20018

public section

/-! ### Section 3.1: Cyclic spectra of strings -/

section CyclicSpectrum

variable {α : Type*}

private theorem cspectrum_eq_image [DecidableEq α] (k : ℕ) (u : List α) :
    cspectrum k u = (Finset.range u.length).image (csubstr k u) := by
  ext x
  simp [mem_cspectrum_iff]

private theorem csubstr_inj_of_card [DecidableEq α] {k : ℕ} {u : List α}
    (hc : (cspectrum k u).card = u.length) :
    Set.InjOn (csubstr k u) (Finset.range u.length : Set ℕ) := by
  apply Finset.injOn_of_card_image_eq
  rw [← cspectrum_eq_image, Finset.card_range]
  exact hc

private theorem hasOverlap_csubstr_next {k r i : ℕ} {u : List α} (hk : 1 ≤ k) (hu : 0 < u.length) :
    HasOverlap (csubstr (k + r) u i) (csubstr k u ((i + r + 1) % u.length)) (k - 1) := by
  rw [hasOverlap_iff]
  have hl1 : (csubstr (k + r) u i).length = k + r := csubstr_length hu
  have hl2 : (csubstr k u ((i + r + 1) % u.length)).length = k := csubstr_length hu
  refine ⟨by omega, by omega, ?_⟩
  apply List.ext_getElem
  · simp [hl1, hl2]; omega
  · intro j hj1 hj2
    rw [List.getElem_drop, List.getElem_take, csubstr_getElem hu, csubstr_getElem hu]
    congr 1
    have hidx : k + r - (k - 1) = r + 1 := by omega
    rw [hl1, hidx, Nat.mod_add_mod]
    congr 1; omega

private theorem overlap_csubstr_next [DecidableEq α] {k r i : ℕ} {u : List α}
    (hk : 1 ≤ k) (hu : 0 < u.length) (hc : (cspectrum k u).card = u.length)
    (hge : 2 ≤ u.length) :
    overlap (csubstr (k + r) u i) (csubstr k u ((i + r + 1) % u.length)) = k - 1 := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    set x := csubstr (k + r) u i
    set y := csubstr k u ((i + r + 1) % u.length)
    have hov := hasOverlap_overlap x y
    rw [hasOverlap_iff] at hov
    have hly : y.length = k := csubstr_length hu
    have hlx : x.length = k + r := csubstr_length hu
    have hwk : overlap x y = k := by omega
    rw [hwk, hlx] at hov
    have heq : csubstr k u ((i + r) % u.length) = y := by
      apply List.ext_getElem
      · rw [csubstr_length hu, hly]
      · intro j hj1 hj2
        have hdrop := congrArg (fun l : List α ↦ l[j]?) hov.2.2
        have hj_drop : j < (x.drop (k + r - k)).length := by
          rw [List.length_drop, hlx]; rw [csubstr_length hu] at hj1; omega
        have hj_take : j < (y.take k).length := by
          rw [List.length_take, hly]; rw [csubstr_length hu] at hj1; omega
        rw [List.getElem?_eq_getElem hj_drop, List.getElem?_eq_getElem hj_take,
          Option.some.injEq, List.getElem_drop, List.getElem_take] at hdrop
        rw [csubstr_getElem hu, ← hdrop, csubstr_getElem hu]
        congr 1
        have hsub : k + r - k = r := by omega
        rw [hsub, Nat.mod_add_mod]
        congr 1; omega
    have hinj := csubstr_inj_of_card hc
    have hmod_eq : (i + r) % u.length = (i + r + 1) % u.length :=
      hinj (Finset.mem_range.mpr (Nat.mod_lt _ hu))
        (Finset.mem_range.mpr (Nat.mod_lt _ hu)) heq
    have h1 : ((i + r) % u.length + 1) % u.length = (i + r + 1) % u.length := by
      rw [Nat.mod_add_mod]
    rw [← hmod_eq] at h1
    set m := (i + r) % u.length
    have hm : m < u.length := Nat.mod_lt _ hu
    by_cases hm1 : m + 1 < u.length
    · rw [Nat.mod_eq_of_lt hm1] at h1; omega
    · have hmu : m + 1 = u.length := by omega
      rw [hmu, Nat.mod_self] at h1; omega
  · exact le_overlap_of_hasOverlap (hasOverlap_csubstr_next hk hu)

private theorem overlapMerge_csubstr_next [DecidableEq α] {k r i : ℕ} {u : List α}
    (hk : 1 ≤ k) (hu : 0 < u.length) (hc : (cspectrum k u).card = u.length)
    (hge : 2 ≤ u.length) :
    overlapMerge (csubstr (k + r) u i) (csubstr k u ((i + r + 1) % u.length)) =
      csubstr (k + r + 1) u i := by
  rw [overlapMerge_eq_append_drop, overlap_csubstr_next hk hu hc hge]
  apply List.ext_getElem
  · rw [List.length_append, List.length_drop, csubstr_length hu, csubstr_length hu,
      csubstr_length hu]
    omega
  · intro j hj1 hj2
    rw [csubstr_getElem hu]
    by_cases hlt : j < k + r
    · have hj_left : j < (csubstr (k + r) u i).length := by rw [csubstr_length hu]; exact hlt
      rw [List.getElem_append_left hj_left, csubstr_getElem hu]
    · have hlen_left : (csubstr (k + r) u i).length = k + r := csubstr_length hu
      have hj_eq : j = k + r := by rw [csubstr_length hu] at hj2; omega
      rw [List.getElem_append_right (by omega), List.getElem_drop, csubstr_getElem hu]
      congr 1
      rw [hlen_left, hj_eq, Nat.mod_add_mod]
      congr 1; omega

/-- Cyclic shift list of `m` length-`k` cyclic substrings of `u` starting from `i`. -/
private def csubstrChain (k : ℕ) (u : List α) (i m : ℕ) : List (List α) :=
  (List.range m).map (fun j ↦ csubstr k u ((i + j) % u.length))

private theorem foldOverlapMerge_append_singleton :
    ∀ (L : List (List α)) (x : List α), L ≠ [] →
      foldOverlapMerge (L ++ [x]) = overlapMerge (foldOverlapMerge L) x
  | [], _, h => absurd rfl h
  | [a], x, _ => by
    rw [List.singleton_append, foldOverlapMerge_cons_cons, foldOverlapMerge_singleton,
      foldOverlapMerge_singleton]
  | a :: b :: rest, x, _ => by
    rw [List.cons_append, List.cons_append, foldOverlapMerge_cons_cons,
      foldOverlapMerge_cons_cons]
    exact foldOverlapMerge_append_singleton (overlapMerge a b :: rest) x (List.cons_ne_nil _ _)
termination_by L => L.length

private theorem foldOverlapMerge_csubstrChain [DecidableEq α] {k : ℕ} {u : List α}
    (hk : 1 ≤ k) (hu : 0 < u.length) (hc : (cspectrum k u).card = u.length) (i : ℕ) :
    ∀ m : ℕ, 1 ≤ m → m ≤ u.length →
      foldOverlapMerge (csubstrChain k u i m) = csubstr (m + k - 1) u i := by
  intro m hm hmu
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have h1 : csubstrChain k u i 1 = [csubstr k u (i % u.length)] := by
        simp [csubstrChain]
      rw [h1, foldOverlapMerge_singleton]
      apply List.ext_getElem
      · rw [csubstr_length hu, csubstr_length hu]; omega
      · intro j hj1 hj2
        rw [csubstr_getElem hu, csubstr_getElem hu]
        congr 1
        rw [Nat.mod_add_mod]
    | succ m' =>
      have hge2 : 2 ≤ u.length := by omega
      have hchain_append : csubstrChain k u i (m' + 2) =
          csubstrChain k u i (m' + 1) ++ [csubstr k u ((i + (m' + 1)) % u.length)] := by
        simp [csubstrChain, List.range_succ, List.map_append]
      rw [hchain_append, foldOverlapMerge_append_singleton _ _ (by simp [csubstrChain]),
        ih (by omega) (by omega)]
      have heq1 : m' + 1 + k - 1 = k + m' := by omega
      have heq2 : m' + 2 + k - 1 = k + m' + 1 := by omega
      rw [heq1, heq2]
      exact overlapMerge_csubstr_next hk hu hc hge2

/-- Inside any reachable pool `T` of a `k`-SCS instance (`k ≥ 1`), if `CSpec_k(u) ⊆ T` and
`|CSpec_k(u)| = |u| ≥ 1`, then `GREEDY` can merge `CSpec_k(u)` into `csubstr_{|u|+k-1}(u, i)`
for any starting position `i < |u|`. -/
theorem greedyReaches_merge_cspectrum [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    {S T : Finset (List α)} (hS : IsKInstance k S) (hreach : GreedyReaches S T)
    {u : List α} (hu : 0 < u.length) (hc : (cspectrum k u).card = u.length)
    (hsub : cspectrum k u ⊆ T) {i : ℕ} (hi : i < u.length) :
    GreedyReaches T (insert (csubstr (u.length + k - 1) u i) (T \ cspectrum k u)) := by
  let L := csubstrChain k u i u.length
  have hL_ne : L ≠ [] := by
    simp only [L, csubstrChain, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
    omega
  have hmod_inj : ∀ j₁ < u.length, ∀ j₂ < u.length,
      (i + j₁) % u.length = (i + j₂) % u.length → j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂ hmod
    have hsub1 : i + j₁ = u.length * ((i + j₁) / u.length) + (i + j₁) % u.length :=
      (Nat.div_add_mod _ _).symm
    have hsub2 : i + j₂ = u.length * ((i + j₂) / u.length) + (i + j₂) % u.length :=
      (Nat.div_add_mod _ _).symm
    have hq1 : (i + j₁) / u.length ≤ 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred hu]; omega
    have hq2 : (i + j₂) / u.length ≤ 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred hu]; omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq1 with h1 | h1 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq2 with h2 | h2 <;>
      simp [h1, h2] at hsub1 hsub2 <;> omega
  have hL_nd : L.Nodup := by
    simp only [L, csubstrChain]
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro j₁ hj₁ j₂ hj₂ heq
    rw [List.mem_range] at hj₁ hj₂
    have hm := csubstr_inj_of_card hc
      (Finset.mem_range.mpr (Nat.mod_lt _ hu))
      (Finset.mem_range.mpr (Nat.mod_lt _ hu)) heq
    exact hmod_inj j₁ hj₁ j₂ hj₂ hm
  have hL_finset : L.toFinset = cspectrum k u := by
    ext x
    simp only [L, csubstrChain, List.mem_toFinset, List.mem_map, List.mem_range, mem_cspectrum_iff]
    constructor
    · rintro ⟨j, _, rfl⟩
      exact ⟨(i + j) % u.length, Nat.mod_lt _ hu, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      refine ⟨(u.length + r - i) % u.length, Nat.mod_lt _ hu, ?_⟩
      congr 1
      rw [Nat.add_mod_mod]
      have : i + (u.length + r - i) = u.length + r := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hr]
  have hL_mem : ∀ x ∈ L, x ∈ T := fun x hx ↦ hsub (hL_finset ▸ List.mem_toFinset.mpr hx)
  have hL_chain : L.IsChain (fun a b ↦ overlap a b = k - 1) := by
    rw [List.isChain_iff_getElem]
    intro j hj
    have hlen : L.length = u.length := by simp [L, csubstrChain]
    have hge2 : 2 ≤ u.length := by omega
    simp only [L, csubstrChain, List.getElem_map, List.getElem_range]
    have h0 := overlap_csubstr_next (r := 0) hk hu hc hge2 (i := (i + j) % u.length)
    have hr1 : csubstr (k + 0) u ((i + j) % u.length) = csubstr k u ((i + j) % u.length) := by
      simp
    have hr2 : ((i + j) % u.length + 0 + 1) % u.length = (i + (j + 1)) % u.length := by
      rw [Nat.add_zero, Nat.mod_add_mod, Nat.add_assoc]
    rw [hr1, hr2] at h0
    exact h0
  have hfold := foldOverlapMerge_csubstrChain hk hu hc i u.length hu le_rfl
  have hres := greedyReaches_foldOverlapMerge_sub_one hk hS L T hreach hL_ne hL_nd hL_mem hL_chain
  rwa [hfold, hL_finset] at hres

/-- **Section 3.1 (Cyclic Spectrum Greedy Property)**: if `k ≥ 1`, `|u| ≥ 1`, and
`|CSpec_k(u)| = |u|`, then for every `0 ≤ i < |u|`, `csubstr_{|u|+k-1}(u, i)` is a valid output
of `GREEDY` on `CSpec_k(u)`. -/
theorem greedyOutput_cspectrum_csubstr [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    {u : List α} (hu : 0 < u.length) (hc : (cspectrum k u).card = u.length)
    {i : ℕ} (hi : i < u.length) :
    GreedyOutput (cspectrum k u) (csubstr (u.length + k - 1) u i) := by
  have hS : IsKInstance k (cspectrum k u) := by
    rw [isKInstance_iff]
    refine ⟨⟨csubstr k u 0, mem_cspectrum_iff.mpr ⟨0, hu, rfl⟩⟩, ?_⟩
    intro s hs
    obtain ⟨r, _, rfl⟩ := mem_cspectrum_iff.mp hs
    exact csubstr_length hu
  have hreach := greedyReaches_merge_cspectrum hk hS (GreedyReaches.refl _) hu hc
    (Finset.Subset.refl _) hi
  rw [Finset.sdiff_self] at hreach
  exact greedyOutput_iff.mpr hreach

end CyclicSpectrum

/-! ### Construction for `k = d + 6 ≥ 6` (`thm:rhok-lower`) -/

/-- Alphabet `{A, B, Y₀, …, Y_{d-1}, X₀, …, X_{t-1}}` used in the `ρ_{d+6} ≥ 2` lower bound. -/
inductive SymK (d t : ℕ) : Type
  | A
  | B
  | Y (j : Fin d)
  | X (i : Fin t)
  deriving DecidableEq

instance instFiniteSymK (d t : ℕ) : Finite (SymK d t) := by
  refine Finite.of_surjective
    (f := fun o : Option (Option (Fin d ⊕ Fin t)) ↦
      match o with
      | none => SymK.A
      | some none => SymK.B
      | some (some (Sum.inl j)) => SymK.Y j
      | some (some (Sum.inr i)) => SymK.X i) ?_
  intro x
  cases x with
  | A => exact ⟨none, rfl⟩
  | B => exact ⟨some none, rfl⟩
  | Y j => exact ⟨some (some (Sum.inl j)), rfl⟩
  | X i => exact ⟨some (some (Sum.inr i)), rfl⟩

/-- The fresh filler string `y = Y₀ Y₁ ⋯ Y_{d-1}` of length `d`. -/
def yWord (d t : ℕ) : List (SymK d t) :=
  (List.finRange d).map SymK.Y

/-- Base string `p_i = ABAAB X_i y` of length `d + 6`. -/
def pWord (d t : ℕ) (i : Fin t) : List (SymK d t) :=
  [.A, .B, .A, .A, .B, .X i] ++ yWord d t

/-- Base string `q_i = AB X_i y` of length `d + 3`. -/
def qWord (d t : ℕ) (i : Fin t) : List (SymK d t) :=
  [.A, .B, .X i] ++ yWord d t

/-- The `(d + 6)`-SCS instance `S_t = ⋃ i, CSpec_{d+6}(p_i) ∪ CSpec_{d+6}(q_i)`. -/
def instK (d t : ℕ) : Finset (List (SymK d t)) :=
  (Finset.univ : Finset (Fin t)).biUnion fun i ↦
    cspectrum (d + 6) (pWord d t i) ∪ cspectrum (d + 6) (qWord d t i)

/-- The repeated prefix/suffix `y ABAAB` of length `d + 5`. -/
private def prefixK (d t : ℕ) : List (SymK d t) :=
  yWord d t ++ [.A, .B, .A, .A, .B]

/-- The block `X_i y AB X_i y ABAAB` of length `2d + 9`. -/
private def blockK (d t : ℕ) (i : Fin t) : List (SymK d t) :=
  [.X i] ++ yWord d t ++ [.A, .B, .X i] ++ yWord d t ++ [.A, .B, .A, .A, .B]

/-- The common superstring `s*_t` of length `(2d + 9)t + d + 5 = (2k - 3)t + k - 1`. -/
def optWordK (d t : ℕ) : List (SymK d t) :=
  prefixK d t ++ (List.finRange t).flatMap (blockK d t)

/-- Greedy Phase-1 merged strings `U_i` (len `2d + 11`) and `V_i` (len `2d + 8`), and Phase-2
merged string `W_i = V_i ⊙ U_i` (len `4d + 18`). -/
private def uK (d t : ℕ) (i : Fin t) : List (SymK d t) :=
  csubstr (2 * d + 11) (pWord d t i) 5

private def vK (d t : ℕ) (i : Fin t) : List (SymK d t) :=
  csubstr (2 * d + 8) (qWord d t i) 1

private noncomputable def wK (d t : ℕ) (i : Fin t) : List (SymK d t) :=
  overlapMerge (vK d t i) (uK d t i)

/-! ### Basic character and length facts for `yWord`, `pWord`, `qWord` -/

private theorem yWord_length (d t : ℕ) : (yWord d t).length = d := by
  simp [yWord]

private theorem pWord_length (d t : ℕ) (i : Fin t) : (pWord d t i).length = d + 6 := by
  simp [pWord, yWord_length]

private theorem qWord_length (d t : ℕ) (i : Fin t) : (qWord d t i).length = d + 3 := by
  simp [qWord, yWord_length]

private theorem yWord_getElem (d t : ℕ) (j : ℕ) (hj : j < (yWord d t).length) :
    (yWord d t)[j] = SymK.Y ⟨j, by rw [yWord_length] at hj; exact hj⟩ := by
  simp [yWord]

private theorem pWord_getElem_eq_X {d t : ℕ} {i j : Fin t} {m : ℕ}
    (hm : m < (pWord d t i).length) :
    (pWord d t i)[m] = SymK.X j ↔ m = 5 ∧ j = i := by
  have hlen : (pWord d t i).length = d + 6 := pWord_length d t i
  by_cases hm6 : m < 6
  · have hm' : m < ([SymK.A, .B, .A, .A, .B, .X i] : List (SymK d t)).length := by simp; omega
    simp only [pWord, List.getElem_append_left hm']
    interval_cases m <;> simp [eq_comm]
  · have hm' : ([SymK.A, .B, .A, .A, .B, .X i] : List (SymK d t)).length ≤ m := by simp; omega
    simp only [pWord, List.getElem_append_right hm', List.length_cons, List.length_nil]
    have hy : (yWord d t)[m - 6]'(by rw [yWord_length]; omega) =
        SymK.Y ⟨m - 6, by omega⟩ := yWord_getElem d t (m - 6) _
    have hne : (yWord d t)[m - 6]'(by rw [yWord_length]; omega) ≠ SymK.X j := by
      rw [hy]; intro h; cases h
    constructor
    · intro h; exact absurd h hne
    · rintro ⟨rfl, _⟩; omega

private theorem qWord_getElem_eq_X {d t : ℕ} {i j : Fin t} {m : ℕ}
    (hm : m < (qWord d t i).length) :
    (qWord d t i)[m] = SymK.X j ↔ m = 2 ∧ j = i := by
  have hlen : (qWord d t i).length = d + 3 := qWord_length d t i
  by_cases hm3 : m < 3
  · have hm' : m < ([SymK.A, .B, .X i] : List (SymK d t)).length := by simp; omega
    simp only [qWord, List.getElem_append_left hm']
    interval_cases m <;> simp [eq_comm]
  · have hm' : ([SymK.A, .B, .X i] : List (SymK d t)).length ≤ m := by simp; omega
    simp only [qWord, List.getElem_append_right hm', List.length_cons, List.length_nil]
    have hy : (yWord d t)[m - 3]'(by rw [yWord_length]; omega) =
        SymK.Y ⟨m - 3, by omega⟩ := yWord_getElem d t (m - 3) _
    have hne : (yWord d t)[m - 3]'(by rw [yWord_length]; omega) ≠ SymK.X j := by
      rw [hy]; intro h; cases h
    constructor
    · intro h; exact absurd h hne
    · rintro ⟨rfl, _⟩; omega

private theorem pWord_getElem_eq_A {d t : ℕ} {i : Fin t} {m : ℕ}
    (hm : m < (pWord d t i).length) :
    (pWord d t i)[m] = SymK.A ↔ m = 0 ∨ m = 2 ∨ m = 3 := by
  have hlen : (pWord d t i).length = d + 6 := pWord_length d t i
  by_cases hm6 : m < 6
  · have hm' : m < ([SymK.A, .B, .A, .A, .B, .X i] : List (SymK d t)).length := by simp; omega
    simp only [pWord, List.getElem_append_left hm']
    interval_cases m <;> simp
  · have hm' : ([SymK.A, .B, .A, .A, .B, .X i] : List (SymK d t)).length ≤ m := by simp; omega
    simp only [pWord, List.getElem_append_right hm', List.length_cons, List.length_nil]
    have hy : (yWord d t)[m - 6]'(by rw [yWord_length]; omega) =
        SymK.Y ⟨m - 6, by omega⟩ := yWord_getElem d t (m - 6) _
    have hne : (yWord d t)[m - 6]'(by rw [yWord_length]; omega) ≠ SymK.A := by
      rw [hy]; intro h; cases h
    constructor
    · intro h; exact absurd h hne
    · intro h; omega

private theorem qWord_getElem_eq_A {d t : ℕ} {i : Fin t} {m : ℕ}
    (hm : m < (qWord d t i).length) :
    (qWord d t i)[m] = SymK.A ↔ m = 0 := by
  have hlen : (qWord d t i).length = d + 3 := qWord_length d t i
  by_cases hm3 : m < 3
  · have hm' : m < ([SymK.A, .B, .X i] : List (SymK d t)).length := by simp; omega
    simp only [qWord, List.getElem_append_left hm']
    interval_cases m <;> simp
  · have hm' : ([SymK.A, .B, .X i] : List (SymK d t)).length ≤ m := by simp; omega
    simp only [qWord, List.getElem_append_right hm', List.length_cons, List.length_nil]
    have hy : (yWord d t)[m - 3]'(by rw [yWord_length]; omega) =
        SymK.Y ⟨m - 3, by omega⟩ := yWord_getElem d t (m - 3) _
    have hne : (yWord d t)[m - 3]'(by rw [yWord_length]; omega) ≠ SymK.A := by
      rw [hy]; intro h; cases h
    constructor
    · intro h; exact absurd h hne
    · intro h; omega

/-! ### Cardinalities and pairwise disjointness of the `2t` cyclic spectra -/

private theorem eq_of_add_mod_eq {M r₁ r₂ pos : ℕ} (hM : 0 < M)
    (h1 : r₁ < M) (h2 : r₂ < M) (hp : pos < M) (hmod : (r₁ + pos) % M = (r₂ + pos) % M) :
    r₁ = r₂ := by
  have hd1 := (Nat.div_add_mod (r₁ + pos) M).symm
  have hd2 := (Nat.div_add_mod (r₂ + pos) M).symm
  have hq1 : (r₁ + pos) / M ≤ 1 := by rw [Nat.div_le_iff_le_mul_add_pred hM]; omega
  have hq2 : (r₂ + pos) / M ≤ 1 := by rw [Nat.div_le_iff_le_mul_add_pred hM]; omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq1 with hq1 | hq1 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq2 with hq2 | hq2 <;>
    simp [hq1, hq2] at hd1 hd2 <;> omega

private theorem card_cspectrum_pWord (d t : ℕ) (i : Fin t) :
    (cspectrum (d + 6) (pWord d t i)).card = (pWord d t i).length := by
  rw [cspectrum_eq_image, Finset.card_image_of_injOn, Finset.card_range]
  intro r₁ hr₁ r₂ hr₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
  have hlen : (pWord d t i).length = d + 6 := pWord_length d t i
  have hpos : 0 < (pWord d t i).length := by omega
  let pos := (d + 6 + 5 - r₁) % (d + 6)
  have hpos_lt : pos < d + 6 := Nat.mod_lt _ (by omega)
  have h1 : (csubstr (d + 6) (pWord d t i) r₁)[pos]'(by rw [csubstr_length hpos]; exact hpos_lt) =
      SymK.X i := by
    rw [csubstr_getElem hpos, pWord_getElem_eq_X]
    refine ⟨?_, rfl⟩
    rw [hlen, Nat.add_mod_mod]
    have : r₁ + (d + 6 + 5 - r₁) = (d + 6) + 5 := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have h2 : (csubstr (d + 6) (pWord d t i) r₂)[pos]'(by rw [csubstr_length hpos]; exact hpos_lt) =
      SymK.X i := by
    have hopt := congrArg (fun l : List (SymK d t) ↦ l[pos]?) heq
    rw [List.getElem?_eq_getElem (by rw [csubstr_length hpos]; exact hpos_lt),
      List.getElem?_eq_getElem (by rw [csubstr_length hpos]; exact hpos_lt),
      Option.some.injEq] at hopt
    rw [← hopt, h1]
  rw [csubstr_getElem hpos, pWord_getElem_eq_X] at h2
  have hmod2 : (r₂ + pos) % (d + 6) = 5 := by rw [← hlen]; exact h2.1
  have hmod1 : (r₁ + pos) % (d + 6) = 5 := by
    rw [Nat.add_mod_mod]
    have : r₁ + (d + 6 + 5 - r₁) = (d + 6) + 5 := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  exact eq_of_add_mod_eq (by omega) (by omega) (by omega) hpos_lt (hmod1.trans hmod2.symm)

private theorem card_cspectrum_qWord (d t : ℕ) (i : Fin t) :
    (cspectrum (d + 6) (qWord d t i)).card = (qWord d t i).length := by
  rw [cspectrum_eq_image, Finset.card_image_of_injOn, Finset.card_range]
  intro r₁ hr₁ r₂ hr₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
  have hlen : (qWord d t i).length = d + 3 := qWord_length d t i
  have hpos : 0 < (qWord d t i).length := by omega
  let pos := (d + 3 + 2 - r₁) % (d + 3)
  have hpos_lt : pos < d + 3 := Nat.mod_lt _ (by omega)
  have hpos_lt6 : pos < d + 6 := by omega
  have h1 : (csubstr (d + 6) (qWord d t i) r₁)[pos]'(by rw [csubstr_length hpos]; exact hpos_lt6) =
      SymK.X i := by
    rw [csubstr_getElem hpos, qWord_getElem_eq_X]
    refine ⟨?_, rfl⟩
    rw [hlen, Nat.add_mod_mod]
    have : r₁ + (d + 3 + 2 - r₁) = (d + 3) + 2 := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have h2 : (csubstr (d + 6) (qWord d t i) r₂)[pos]'(by rw [csubstr_length hpos]; exact hpos_lt6) =
      SymK.X i := by
    have hopt := congrArg (fun l : List (SymK d t) ↦ l[pos]?) heq
    rw [List.getElem?_eq_getElem (by rw [csubstr_length hpos]; exact hpos_lt6),
      List.getElem?_eq_getElem (by rw [csubstr_length hpos]; exact hpos_lt6),
      Option.some.injEq] at hopt
    rw [← hopt, h1]
  rw [csubstr_getElem hpos, qWord_getElem_eq_X] at h2
  have hmod2 : (r₂ + pos) % (d + 3) = 2 := by rw [← hlen]; exact h2.1
  have hmod1 : (r₁ + pos) % (d + 3) = 2 := by
    rw [Nat.add_mod_mod]
    have : r₁ + (d + 3 + 2 - r₁) = (d + 3) + 2 := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  exact eq_of_add_mod_eq (by omega) (by omega) (by omega) hpos_lt (hmod1.trans hmod2.symm)

private theorem mem_csubstr_pWord_X {d t : ℕ} {i j : Fin t} {l r : ℕ}
    (hx : SymK.X j ∈ csubstr l (pWord d t i) r) : j = i := by
  have hpos : 0 < (pWord d t i).length := by rw [pWord_length]; omega
  obtain ⟨m, hm, hget⟩ := List.getElem_of_mem hx
  rw [csubstr_getElem hpos] at hget
  exact (pWord_getElem_eq_X _ |>.mp hget).2

private theorem mem_csubstr_qWord_X {d t : ℕ} {i j : Fin t} {l r : ℕ}
    (hx : SymK.X j ∈ csubstr l (qWord d t i) r) : j = i := by
  have hpos : 0 < (qWord d t i).length := by rw [qWord_length]; omega
  obtain ⟨m, hm, hget⟩ := List.getElem_of_mem hx
  rw [csubstr_getElem hpos] at hget
  exact (qWord_getElem_eq_X _ |>.mp hget).2

private theorem csubstr_pWord_has_X {d t : ℕ} (i : Fin t) {l r : ℕ} (hl : d + 6 ≤ l) :
    SymK.X i ∈ csubstr l (pWord d t i) r := by
  have hlen : (pWord d t i).length = d + 6 := pWord_length d t i
  have hpos : 0 < (pWord d t i).length := by omega
  let m := (d + 6 + 5 - r % (d + 6)) % (d + 6)
  have hm : m < (csubstr l (pWord d t i) r).length := by
    rw [csubstr_length hpos]
    exact lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hl
  rw [← (by
    rw [csubstr_getElem hpos hm, pWord_getElem_eq_X]
    refine ⟨?_, rfl⟩
    rw [hlen, Nat.add_mod_mod, ← Nat.mod_add_mod]
    have hrm : r % (d + 6) < d + 6 := Nat.mod_lt _ (by omega)
    have : r % (d + 6) + (d + 6 + 5 - r % (d + 6)) = (d + 6) + 5 := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] :
    (csubstr l (pWord d t i) r)[m]'hm = SymK.X i)]
  exact List.getElem_mem hm

private theorem csubstr_qWord_has_X {d t : ℕ} (i : Fin t) {l r : ℕ} (hl : d + 3 ≤ l) :
    SymK.X i ∈ csubstr l (qWord d t i) r := by
  have hlen : (qWord d t i).length = d + 3 := qWord_length d t i
  have hpos : 0 < (qWord d t i).length := by omega
  let m := (d + 3 + 2 - r % (d + 3)) % (d + 3)
  have hm : m < (csubstr l (qWord d t i) r).length := by
    rw [csubstr_length hpos]
    exact lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hl
  rw [← (by
    rw [csubstr_getElem hpos hm, qWord_getElem_eq_X]
    refine ⟨?_, rfl⟩
    rw [hlen, Nat.add_mod_mod, ← Nat.mod_add_mod]
    have hrm : r % (d + 3) < d + 3 := Nat.mod_lt _ (by omega)
    have : r % (d + 3) + (d + 3 + 2 - r % (d + 3)) = (d + 3) + 2 := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] :
    (csubstr l (qWord d t i) r)[m]'hm = SymK.X i)]
  exact List.getElem_mem hm

private theorem csubstr_pWord_ne_qWord {d t : ℕ} (i : Fin t) (r₁ r₂ : ℕ) :
    csubstr (d + 6) (pWord d t i) r₁ ≠ csubstr (d + 6) (qWord d t i) r₂ := by
  intro heq
  have hp_len : (pWord d t i).length = d + 6 := pWord_length d t i
  have hq_len : (qWord d t i).length = d + 3 := qWord_length d t i
  have hp_pos : 0 < (pWord d t i).length := by omega
  have hq_pos : 0 < (qWord d t i).length := by omega
  -- Three distinct positions `m0, m2, m3 < d + 6` where `csubstr (d + 6) (pWord d t i) r₁` is `A`
  let m0 := (d + 6 - r₁ % (d + 6)) % (d + 6)
  let m2 := (d + 6 + 2 - r₁ % (d + 6)) % (d + 6)
  let m3 := (d + 6 + 3 - r₁ % (d + 6)) % (d + 6)
  have hrm : r₁ % (d + 6) < d + 6 := Nat.mod_lt _ (by omega)
  have hm0_lt : m0 < d + 6 := Nat.mod_lt _ (by omega)
  have hm2_lt : m2 < d + 6 := Nat.mod_lt _ (by omega)
  have hm3_lt : m3 < d + 6 := Nat.mod_lt _ (by omega)
  have hmod_check : ∀ a : ℕ, a < d + 6 →
      (r₁ + ((d + 6 + a - r₁ % (d + 6)) % (d + 6))) % (d + 6) = a := by
    intro a ha
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
    have : r₁ % (d + 6) + (d + 6 + a - r₁ % (d + 6)) = (d + 6) + a := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt ha]
  have hA_at : ∀ m : ℕ, (hm : m < d + 6) →
      (r₁ + m) % (d + 6) = 0 ∨ (r₁ + m) % (d + 6) = 2 ∨ (r₁ + m) % (d + 6) = 3 →
      (r₂ + m) % (d + 3) = 0 := by
    intro m hm hrmA
    have hpA : (csubstr (d + 6) (pWord d t i) r₁)[m]'(by rw [csubstr_length hp_pos]; exact hm) =
        SymK.A := by
      rw [csubstr_getElem hp_pos, pWord_getElem_eq_A, hp_len]
      exact hrmA
    have hqA : (csubstr (d + 6) (qWord d t i) r₂)[m]'(by rw [csubstr_length hq_pos]; exact hm) =
        SymK.A := by
      have hopt := congrArg (fun l : List (SymK d t) ↦ l[m]?) heq
      rw [List.getElem?_eq_getElem (by rw [csubstr_length hp_pos]; exact hm),
        List.getElem?_eq_getElem (by rw [csubstr_length hq_pos]; exact hm),
        Option.some.injEq] at hopt
      rw [← hopt, hpA]
    rw [csubstr_getElem hq_pos, qWord_getElem_eq_A, hq_len] at hqA
    exact hqA
  have hq0 : (r₂ + m0) % (d + 3) = 0 :=
    hA_at m0 hm0_lt (Or.inl (by simpa [m0] using hmod_check 0 (by omega)))
  have hq2 : (r₂ + m2) % (d + 3) = 0 := hA_at m2 hm2_lt (Or.inr (Or.inl (hmod_check 2 (by omega))))
  have hq3 : (r₂ + m3) % (d + 3) = 0 := hA_at m3 hm3_lt (Or.inr (Or.inr (hmod_check 3 (by omega))))
  have hne02 : m0 ≠ m2 := by
    intro h
    have h0 := hmod_check 0 (by omega)
    have h2 := hmod_check 2 (by omega)
    simp only [Nat.add_zero] at h0
    change (r₁ + m0) % (d + 6) = 0 at h0
    change (r₁ + m2) % (d + 6) = 2 at h2
    rw [h] at h0; omega
  have hne03 : m0 ≠ m3 := by
    intro h
    have h0 := hmod_check 0 (by omega)
    have h3 := hmod_check 3 (by omega)
    simp only [Nat.add_zero] at h0
    change (r₁ + m0) % (d + 6) = 0 at h0
    change (r₁ + m3) % (d + 6) = 3 at h3
    rw [h] at h0; omega
  have hne23 : m2 ≠ m3 := by
    intro h
    have h2 := hmod_check 2 (by omega)
    have h3 := hmod_check 3 (by omega)
    change (r₁ + m2) % (d + 6) = 2 at h2
    change (r₁ + m3) % (d + 6) = 3 at h3
    rw [h] at h2; omega
  -- Distinct `a, b < d + 6` with `(r₂ + a) % (d + 3) = (r₂ + b) % (d + 3) = 0` differ by `d + 3`
  have hdiff : ∀ a b : ℕ, a < d + 6 → b < d + 6 → a ≠ b →
      (r₂ + a) % (d + 3) = 0 → (r₂ + b) % (d + 3) = 0 →
      a + (d + 3) = b ∨ b + (d + 3) = a := by
    intro a b ha hb hab hma hmb
    have hda : (d + 3) ∣ (r₂ + a) := Nat.dvd_of_mod_eq_zero hma
    have hdb : (d + 3) ∣ (r₂ + b) := Nat.dvd_of_mod_eq_zero hmb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · left
      have hdvd : (d + 3) ∣ (b - a) := by
        have hsub : (r₂ + b) - (r₂ + a) = b - a := by omega
        rw [← hsub]
        exact Nat.dvd_sub hdb hda
      obtain ⟨c, hc⟩ := hdvd
      have hc0 : c ≠ 0 := by intro h0; subst h0; simp at hc; omega
      have hc2 : c < 2 := by
        by_contra hge
        have : 2 * (d + 3) ≤ (d + 3) * c := by nlinarith
        omega
      have hc1 : c = 1 := by omega
      subst hc1; omega
    · right
      have hdvd : (d + 3) ∣ (a - b) := by
        have hsub : (r₂ + a) - (r₂ + b) = a - b := by omega
        rw [← hsub]
        exact Nat.dvd_sub hda hdb
      obtain ⟨c, hc⟩ := hdvd
      have hc0 : c ≠ 0 := by intro h0; subst h0; simp at hc; omega
      have hc2 : c < 2 := by
        by_contra hge
        have : 2 * (d + 3) ≤ (d + 3) * c := by nlinarith
        omega
      have hc1 : c = 1 := by omega
      subst hc1; omega
  have h02 := hdiff m0 m2 hm0_lt hm2_lt hne02 hq0 hq2
  have h03 := hdiff m0 m3 hm0_lt hm3_lt hne03 hq0 hq3
  have h23 := hdiff m2 m3 hm2_lt hm3_lt hne23 hq2 hq3
  omega

private theorem disjoint_cspectrum_p_q (d t : ℕ) (i : Fin t) :
    Disjoint (cspectrum (d + 6) (pWord d t i)) (cspectrum (d + 6) (qWord d t i)) := by
  rw [Finset.disjoint_left]
  intro s hsp hsq
  obtain ⟨r₁, _, rfl⟩ := mem_cspectrum_iff.mp hsp
  obtain ⟨r₂, _, heq⟩ := mem_cspectrum_iff.mp hsq
  exact csubstr_pWord_ne_qWord i r₁ r₂ heq.symm

private theorem disjoint_block_spectra {d t : ℕ} {i j : Fin t} (hij : i ≠ j) :
    Disjoint (cspectrum (d + 6) (pWord d t i) ∪ cspectrum (d + 6) (qWord d t i))
      (cspectrum (d + 6) (pWord d t j) ∪ cspectrum (d + 6) (qWord d t j)) := by
  rw [Finset.disjoint_left]
  intro s hsi hsj
  have hXi : SymK.X i ∈ s := by
    rcases Finset.mem_union.mp hsi with hp | hq
    · obtain ⟨r, _, rfl⟩ := mem_cspectrum_iff.mp hp
      exact csubstr_pWord_has_X i le_rfl
    · obtain ⟨r, _, rfl⟩ := mem_cspectrum_iff.mp hq
      exact csubstr_qWord_has_X i (by omega)
  have heq : i = j := by
    rcases Finset.mem_union.mp hsj with hp | hq
    · obtain ⟨r, _, rfl⟩ := mem_cspectrum_iff.mp hp
      exact mem_csubstr_pWord_X hXi
    · obtain ⟨r, _, rfl⟩ := mem_cspectrum_iff.mp hq
      exact mem_csubstr_qWord_X hXi
  exact hij heq

/-! ### Validity and optimal superstring upper bound for `instK d t` -/

/-- `instK d t` is a valid `(d + 6)`-SCS instance for every `t ≥ 1`. -/
theorem isKInstance_instK (d : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    IsKInstance (d + 6) (instK d t) := by
  rw [isKInstance_iff]
  refine ⟨?_, ?_⟩
  · let i0 : Fin t := ⟨0, by omega⟩
    refine ⟨csubstr (d + 6) (pWord d t i0) 0, ?_⟩
    exact Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _,
      Finset.mem_union_left _ (mem_cspectrum_iff.mpr ⟨0, by rw [pWord_length]; omega, rfl⟩)⟩
  · intro s hs
    obtain ⟨i, _, hmem⟩ := Finset.mem_biUnion.mp hs
    rcases Finset.mem_union.mp hmem with hp | hq
    · obtain ⟨r, _, rfl⟩ := mem_cspectrum_iff.mp hp
      exact csubstr_length (by rw [pWord_length]; omega)
    · obtain ⟨r, _, rfl⟩ := mem_cspectrum_iff.mp hq
      exact csubstr_length (by rw [qWord_length]; omega)

/-- Explicit length of `optWordK d t`. -/
theorem optWordK_length (d t : ℕ) : (optWordK d t).length = (2 * d + 9) * t + (d + 5) := by
  have hflat : ∀ (L : List (Fin t)), (L.flatMap (blockK d t)).length = (2 * d + 9) * L.length := by
    intro L
    induction L with
    | nil => simp
    | cons i rest ih =>
      simp only [List.flatMap_cons, List.length_append, blockK, yWord_length, List.length_cons,
        List.length_nil, ih]
      ring
  simp only [optWordK, List.length_append, prefixK, yWord_length, List.length_cons,
    List.length_nil, hflat, List.length_finRange]
  omega

private theorem singleOpt_isInfix_optWordK {d t : ℕ} (i : Fin t) :
    prefixK d t ++ blockK d t i <:+: optWordK d t := by
  have hmem : i ∈ List.finRange t := List.mem_finRange i
  obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem hmem
  have hsuf : ∃ p : List (SymK d t), prefixK d t ++ L₁.flatMap (blockK d t) = p ++ prefixK d t := by
    induction L₁ using List.reverseRecOn with
    | nil => exact ⟨[], by simp⟩
    | append_singleton rest j _ =>
      refine ⟨prefixK d t ++ rest.flatMap (blockK d t) ++
        ([.X j] ++ yWord d t ++ [.A, .B, .X j]), ?_⟩
      simp [List.flatMap_append, blockK, prefixK, List.append_assoc]
  obtain ⟨p, hp⟩ := hsuf
  refine ⟨p, L₂.flatMap (blockK d t), ?_⟩
  have hopt : optWordK d t =
      (prefixK d t ++ L₁.flatMap (blockK d t)) ++ blockK d t i ++ L₂.flatMap (blockK d t) := by
    unfold optWordK
    rw [hL, List.flatMap_append, List.flatMap_cons]
    simp [List.append_assoc]
  rw [hopt, hp]
  simp [List.append_assoc]

private theorem substr_getElem_eq {α : Type*} {k r j : ℕ} {s : List α}
    (hj : j < (substr k s r).length) :
    (substr k s r)[j] =
      s[r + j]'(by rw [substr_eq_take_drop, List.length_take, List.length_drop] at hj; omega) := by
  simp only [substr_eq_take_drop, List.getElem_take, List.getElem_drop]

private theorem csubstr_pWord_isInfix_singleOpt {d t : ℕ} (i : Fin t) {r : ℕ} (hr : r < d + 6) :
    csubstr (d + 6) (pWord d t i) r <:+: prefixK d t ++ blockK d t i := by
  have hp_len : (pWord d t i).length = d + 6 := pWord_length d t i
  have hp_pos : 0 < (pWord d t i).length := by omega
  let W := prefixK d t ++ blockK d t i
  have hW_eq : W = yWord d t ++ [.A, .B, .A, .A, .B, .X i] ++ yWord d t ++
      [.A, .B, .X i] ++ yWord d t ++ [.A, .B, .A, .A, .B] := by
    simp [W, prefixK, blockK, List.append_assoc]
  by_cases hr2 : r ≤ 2
  · have hsub : pWord d t i ++ [.A, .B] <:+: W := by
      refine ⟨yWord d t, [.X i] ++ yWord d t ++ [.A, .B, .A, .A, .B], ?_⟩
      rw [hW_eq, pWord]; simp [List.append_assoc]
    have hcs : csubstr (d + 6) (pWord d t i) r = substr (d + 6) (pWord d t i ++ [.A, .B]) r := by
      apply List.ext_getElem
      · rw [csubstr_length hp_pos, substr_length (by rw [List.length_append, hp_len]; simp; omega)]
      · intro j hj1 hj2
        rw [csubstr_getElem hp_pos, substr_getElem_eq hj2]
        by_cases hlt : r + j < d + 6
        · rw [List.getElem_append_left (by rw [hp_len]; omega)]
          congr 1; rw [hp_len, Nat.mod_eq_of_lt hlt]
        · rw [List.getElem_append_right (by rw [hp_len]; omega)]
          have hge : r + j = d + 6 ∨ r + j = d + 7 := by
            rw [csubstr_length hp_pos] at hj1; omega
          have hmod : (r + j) % (d + 6) = r + j - (d + 6) := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          simp only [hp_len, hmod]
          rcases hge with h | h <;> simp [h, pWord]
    rw [hcs]
    exact (substr_isInfix _ _ _).trans hsub
  · by_cases hr5 : r ≤ 5
    · let seg := [.A, .B, .X i] ++ yWord d t ++ [.A, .B, .A, .A, .B]
      have hsub : seg <:+: W := by
        refine ⟨yWord d t ++ [.A, .B, .A, .A, .B, .X i] ++ yWord d t, [], ?_⟩
        rw [hW_eq]; simp [seg, List.append_assoc]
      have hseg_len : seg.length = d + 8 := by simp [seg, yWord_length]
      have hcs : csubstr (d + 6) (pWord d t i) r = substr (d + 6) seg (r - 3) := by
        apply List.ext_getElem
        · rw [csubstr_length hp_pos, substr_length (by rw [hseg_len]; omega)]
        · intro j hj1 hj2
          rw [csubstr_length hp_pos] at hj1
          rw [csubstr_getElem hp_pos, substr_getElem_eq hj2]
          have hidx_eq : ∀ m : ℕ, (hm : m < d + 8) →
              seg[m]'(by rw [hseg_len]; exact hm) =
                (pWord d t i)[(m + 3) % (d + 6)]'(by
                  rw [hp_len]; exact Nat.mod_lt _ (by omega)) := by
            intro m hm
            by_cases hm3 : m < 3
            · have h1 : seg[m]'(by rw [hseg_len]; exact hm) =
                  ([SymK.A, .B, .X i] : List (SymK d t))[m] := by
                simp only [seg, List.append_assoc]
                rw [List.getElem_append_left (by simp; omega)]
              have hmod : (m + 3) % (d + 6) = m + 3 := Nat.mod_eq_of_lt (by omega)
              have hlt6 : m + 3 <
                  ([SymK.A, .B, .A, .A, .B, .X i] : List (SymK d t)).length := by
                simp; omega
              simp only [h1, hmod, pWord, List.getElem_append_left hlt6]
              interval_cases m <;> rfl
            · by_cases hmd : m < d + 3
              · have h1 : seg[m]'(by rw [hseg_len]; exact hm) =
                    (yWord d t)[m - 3]'(by rw [yWord_length]; omega) := by
                  simp only [seg]
                  rw [List.getElem_append_left (by simp [yWord_length]; omega),
                    List.getElem_append_right (by simp; omega)]
                  rfl
                have hmod : (m + 3) % (d + 6) = m + 3 := Nat.mod_eq_of_lt (by omega)
                have hge6 : ([SymK.A, .B, .A, .A, .B, .X i] : List (SymK d t)).length ≤ m + 3 := by
                  simp; omega
                simp only [h1, hmod, pWord, List.getElem_append_right hge6,
                  List.length_cons, List.length_nil]
                congr 1
              · have h1 : seg[m]'(by rw [hseg_len]; exact hm) =
                    ([SymK.A, .B, .A, .A, .B] : List (SymK d t))[m - (d + 3)]'(by simp; omega) := by
                  simp only [seg]
                  rw [List.getElem_append_right (by simp [yWord_length]; omega)]
                  congr 1; simp [yWord_length]
                have hmod : (m + 3) % (d + 6) = m - (d + 3) := by
                  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                have hlt6 : m - (d + 3) <
                    ([SymK.A, .B, .A, .A, .B, .X i] : List (SymK d t)).length := by
                  simp; omega
                simp only [h1, hmod, pWord, List.getElem_append_left hlt6]
                have hcases : m - (d + 3) = 0 ∨ m - (d + 3) = 1 ∨ m - (d + 3) = 2 ∨
                    m - (d + 3) = 3 ∨ m - (d + 3) = 4 := by omega
                rcases hcases with h | h | h | h | h <;> simp [h]
          rw [hidx_eq (r - 3 + j) (by omega)]
          congr 1; rw [hp_len]; congr 1; omega
      rw [hcs]
      exact (substr_isInfix _ _ _).trans hsub
    · let seg := yWord d t ++ pWord d t i
      have hsub : seg <:+: W := by
        refine ⟨[], [.A, .B, .X i] ++ yWord d t ++ [.A, .B, .A, .A, .B], ?_⟩
        rw [hW_eq]; simp [seg, pWord, List.append_assoc]
      have hseg_len : seg.length = 2 * d + 6 := by simp [seg, yWord_length, hp_len]; omega
      have hcs : csubstr (d + 6) (pWord d t i) r = substr (d + 6) seg (r - 6) := by
        apply List.ext_getElem
        · rw [csubstr_length hp_pos, substr_length (by rw [hseg_len]; omega)]
        · intro j hj1 hj2
          rw [csubstr_length hp_pos] at hj1
          rw [csubstr_getElem hp_pos, substr_getElem_eq hj2]
          by_cases hlt : r - 6 + j < d
          · rw [List.getElem_append_left (by rw [yWord_length]; exact hlt)]
            have hmod : (r + j) % (pWord d t i).length = r + j :=
              Nat.mod_eq_of_lt (by rw [hp_len]; omega)
            have hge6 : ([SymK.A, .B, .A, .A, .B, .X i] : List (SymK d t)).length ≤ r + j := by
              simp; omega
            simp only [hmod]
            simp only [pWord, List.getElem_append_right hge6, List.length_cons, List.length_nil]
            congr 1; omega
          · rw [List.getElem_append_right (by rw [yWord_length]; omega)]
            have hmod : (r + j) % (pWord d t i).length = r - 6 + j - d := by
              rw [hp_len, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            simp only [hmod, yWord_length]
      rw [hcs]
      exact (substr_isInfix _ _ _).trans hsub

private theorem csubstr_qWord_isInfix_singleOpt {d t : ℕ} (i : Fin t) {r : ℕ} (hr : r < d + 3) :
    csubstr (d + 6) (qWord d t i) r <:+: prefixK d t ++ blockK d t i := by
  have hq_len : (qWord d t i).length = d + 3 := qWord_length d t i
  have hq_pos : 0 < (qWord d t i).length := by omega
  let seg := qWord d t i ++ qWord d t i ++ [.A, .B]
  have hsub : seg <:+: prefixK d t ++ blockK d t i := by
    refine ⟨yWord d t ++ [.A, .B, .A], [.A, .A, .B], ?_⟩
    simp [seg, qWord, prefixK, blockK, List.append_assoc]
  have hseg_len : seg.length = 2 * d + 8 := by simp [seg, hq_len]; omega
  have hcs : csubstr (d + 6) (qWord d t i) r = substr (d + 6) seg r := by
    apply List.ext_getElem
    · rw [csubstr_length hq_pos, substr_length (by rw [hseg_len]; omega)]
    · intro j hj1 hj2
      rw [csubstr_length hq_pos] at hj1
      rw [csubstr_getElem hq_pos, substr_getElem_eq hj2]
      have hm_lt : r + j < 2 * d + 8 := by omega
      by_cases h1 : r + j < d + 3
      · simp only [seg, List.append_assoc]
        rw [List.getElem_append_left (by rw [hq_len]; exact h1)]
        congr 1; rw [hq_len, Nat.mod_eq_of_lt h1]
      · by_cases h2 : r + j < 2 * d + 6
        · simp only [seg]
          rw [List.getElem_append_left (by rw [List.length_append, hq_len]; omega),
            List.getElem_append_right (by rw [hq_len]; omega)]
          have hmod : (r + j) % (d + 3) = r + j - (d + 3) := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          simp only [hq_len, hmod]
        · simp only [seg]
          rw [List.getElem_append_right (by rw [List.length_append, hq_len]; omega)]
          have hmod : (r + j) % (d + 3) = r + j - (2 * d + 6) := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
              Nat.mod_eq_of_lt (by omega)]; omega
          have hcases : r + j - (d + 3 + (d + 3)) = 0 ∨ r + j - (d + 3 + (d + 3)) = 1 := by omega
          have hsub_eq : r + j - (2 * d + 6) = r + j - (d + 3 + (d + 3)) := by omega
          simp only [hq_len, hmod, List.length_append, hsub_eq]
          rcases hcases with h | h <;> simp [h, qWord]
  rw [hcs]
  exact (substr_isInfix _ _ _).trans hsub

/-- `optWordK d t` is a common superstring of `instK d t`, hence
`optLen (instK d t) ≤ (2d + 9)t + (d + 5)`. -/
theorem optLen_instK_le (d t : ℕ) :
    optLen (instK d t) ≤ (2 * d + 9) * t + (d + 5) := by
  have hsup : IsCommonSuperstring (instK d t) (optWordK d t) := by
    rw [isCommonSuperstring_iff]
    intro s hs
    obtain ⟨i, _, hmem⟩ := Finset.mem_biUnion.mp hs
    rcases Finset.mem_union.mp hmem with hp | hq
    · obtain ⟨r, hr, rfl⟩ := mem_cspectrum_iff.mp hp
      rw [pWord_length] at hr
      exact (csubstr_pWord_isInfix_singleOpt i hr).trans (singleOpt_isInfix_optWordK i)
    · obtain ⟨r, hr, rfl⟩ := mem_cspectrum_iff.mp hq
      rw [qWord_length] at hr
      exact (csubstr_qWord_isInfix_singleOpt i hr).trans (singleOpt_isInfix_optWordK i)
  exact (optLen_le_of_isCommonSuperstring hsup).trans (optWordK_length d t).le

/-! ### Exact pairwise overlaps among `U_i`, `V_i`, and `W_i` -/

private theorem uK_length (d t : ℕ) (i : Fin t) : (uK d t i).length = 2 * d + 11 :=
  csubstr_length (by rw [pWord_length]; omega)

private theorem vK_length (d t : ℕ) (i : Fin t) : (vK d t i).length = 2 * d + 8 :=
  csubstr_length (by rw [qWord_length]; omega)

private theorem getElem_of_hasOverlap {α : Type*} {p q : List α} {w j : ℕ}
    (hov : HasOverlap p q w) (hj : j < w) :
    p[p.length - w + j]'(by have := (hasOverlap_iff _ _ _).mp hov; omega) =
      q[j]'(by have := (hasOverlap_iff _ _ _).mp hov; omega) := by
  have h := (hasOverlap_iff _ _ _).mp hov
  have hopt := congrArg (fun l : List α ↦ l[j]?) h.2.2
  rw [List.getElem?_eq_getElem (by rw [List.length_drop]; omega),
    List.getElem?_eq_getElem (by rw [List.length_take]; omega),
    Option.some.injEq, List.getElem_drop, List.getElem_take] at hopt
  exact hopt

private theorem uK_getElem {d t j : ℕ} (i : Fin t) (hj : j < (uK d t i).length) :
    (uK d t i)[j] =
      (pWord d t i)[(5 + j) % (pWord d t i).length]'(Nat.mod_lt _ (by rw [pWord_length]; omega)) :=
  csubstr_getElem (by rw [pWord_length]; omega) hj

private theorem vK_getElem {d t j : ℕ} (i : Fin t) (hj : j < (vK d t i).length) :
    (vK d t i)[j] =
      (qWord d t i)[(1 + j) % (qWord d t i).length]'(Nat.mod_lt _ (by rw [qWord_length]; omega)) :=
  csubstr_getElem (by rw [qWord_length]; omega) hj

private theorem uK_getElem_zero (d t : ℕ) (i : Fin t) :
    (uK d t i)[0]'(by rw [uK_length]; omega) = SymK.X i := by
  rw [uK_getElem]
  have hmod : (5 + 0) % (pWord d t i).length = 5 := by
    rw [pWord_length]; exact Nat.mod_eq_of_lt (by omega)
  simp only [hmod]
  exact (pWord_getElem_eq_X _).mpr ⟨rfl, rfl⟩

private theorem uK_getElem_last (d t : ℕ) (i : Fin t) :
    (uK d t i)[2 * d + 10]'(by rw [uK_length]; omega) = SymK.A := by
  rw [uK_getElem]
  have hmod : (5 + (2 * d + 10)) % (pWord d t i).length = 3 := by
    rw [pWord_length]
    have : 5 + (2 * d + 10) = (d + 6) * 2 + 3 := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [hmod]
  exact (pWord_getElem_eq_A _).mpr (Or.inr (Or.inr rfl))

private theorem vK_getElem_zero (d t : ℕ) (i : Fin t) :
    (vK d t i)[0]'(by rw [vK_length]; omega) = SymK.B := by
  rw [vK_getElem]
  have hmod : (1 + 0) % (qWord d t i).length = 1 := by
    rw [qWord_length]; exact Nat.mod_eq_of_lt (by omega)
  simp only [hmod]
  simp [qWord]

private theorem vK_getElem_one (d t : ℕ) (i : Fin t) :
    (vK d t i)[1]'(by rw [vK_length]; omega) = SymK.X i := by
  rw [vK_getElem]
  have hmod : (1 + 1) % (qWord d t i).length = 2 := by
    rw [qWord_length]; exact Nat.mod_eq_of_lt (by omega)
  simp only [hmod]
  exact (qWord_getElem_eq_X _).mpr ⟨rfl, rfl⟩

private theorem vK_getElem_last (d t : ℕ) (i : Fin t) :
    (vK d t i)[2 * d + 7]'(by rw [vK_length]; omega) = SymK.X i := by
  rw [vK_getElem]
  have hmod : (1 + (2 * d + 7)) % (qWord d t i).length = 2 := by
    rw [qWord_length]
    have : 1 + (2 * d + 7) = (d + 3) * 2 + 2 := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [hmod]
  exact (qWord_getElem_eq_X _).mpr ⟨rfl, rfl⟩

private theorem overlap_vK_uK_same (d t : ℕ) (i : Fin t) :
    overlap (vK d t i) (uK d t i) = 1 := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    set w := overlap (vK d t i) (uK d t i)
    have hov : HasOverlap (vK d t i) (uK d t i) w := hasOverlap_overlap (vK d t i) (uK d t i)
    have hlv : (vK d t i).length = 2 * d + 8 := vK_length d t i
    have hlu : (uK d t i).length = 2 * d + 11 := uK_length d t i
    have hw_le : w ≤ 2 * d + 8 := by rw [← hlv]; exact ((hasOverlap_iff _ _ _).mp hov).1
    have h0_eq : (vK d t i)[2 * d + 8 - w]'(by rw [hlv]; omega) = SymK.X i := by
      have h := getElem_of_hasOverlap hov (by omega : 0 < w)
      simp only [hlv, Nat.add_zero] at h
      exact h.trans (uK_getElem_zero d t i)
    rw [vK_getElem, qWord_getElem_eq_X] at h0_eq
    have hmod : (1 + (2 * d + 8 - w)) % (d + 3) = 2 := by
      rw [← qWord_length d t i]; exact h0_eq.1
    have hcases : 2 * d + 8 - w = 1 ∨ 2 * d + 8 - w = d + 4 := by
      set q := (1 + (2 * d + 8 - w)) / (d + 3)
      have hq : q ≤ 2 := by rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
      have hdiv := Nat.div_add_mod (1 + (2 * d + 8 - w)) (d + 3)
      change (d + 3) * q + (1 + (2 * d + 8 - w)) % (d + 3) = 1 + (2 * d + 8 - w) at hdiv
      rw [hmod] at hdiv
      interval_cases q <;> omega
    have hw_ge : d + 4 ≤ w := by omega
    have hcmp : (vK d t i)[2 * d + 8 - w + (d + 3)]'(by rw [hlv]; omega) =
        (uK d t i)[d + 3]'(by rw [hlu]; omega) := by
      have h := getElem_of_hasOverlap hov (by omega : d + 3 < w)
      simp only [hlv] at h
      exact h
    have hv_X : (vK d t i)[2 * d + 8 - w + (d + 3)]'(by rw [hlv]; omega) = SymK.X i := by
      rw [vK_getElem, qWord_getElem_eq_X]
      refine ⟨?_, rfl⟩
      rw [qWord_length]
      have : 1 + (2 * d + 8 - w + (d + 3)) = (1 + (2 * d + 8 - w)) + (d + 3) := by omega
      rw [this, Nat.add_mod_right, hmod]
    have hu_A : (uK d t i)[d + 3]'(by rw [hlu]; omega) = SymK.A := by
      rw [uK_getElem, pWord_getElem_eq_A, pWord_length]
      have : (5 + (d + 3)) % (d + 6) = 2 := by
        have hsum : 5 + (d + 3) = (d + 6) + 2 := by omega
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      exact Or.inr (Or.inl this)
    rw [hv_X, hu_A] at hcmp
    cases hcmp
  · refine le_overlap_of_hasOverlap ((hasOverlap_iff _ _ _).mpr ?_)
    have hlv : (vK d t i).length = 2 * d + 8 := vK_length d t i
    have hlu : (uK d t i).length = 2 * d + 11 := uK_length d t i
    refine ⟨by omega, by omega, ?_⟩
    apply List.ext_getElem
    · simp [hlv, hlu]
    · intro j hj1 hj2
      have hj0 : j = 0 := by simp [hlv] at hj1; omega
      subst hj0
      simp only [List.getElem_drop, List.getElem_take, hlv, Nat.add_zero]
      exact (vK_getElem_last d t i).trans (uK_getElem_zero d t i).symm

private theorem overlap_vK_uK_ne {d t : ℕ} {i j : Fin t} (hij : i ≠ j) :
    overlap (vK d t i) (uK d t j) = 0 := by
  by_contra hne
  have hpos : 0 < overlap (vK d t i) (uK d t j) := Nat.pos_of_ne_zero hne
  have hov := hasOverlap_overlap (vK d t i) (uK d t j)
  have h0 := getElem_of_hasOverlap hov hpos
  rw [uK_getElem_zero] at h0
  have hmem : SymK.X j ∈ vK d t i := h0 ▸ List.getElem_mem _
  exact hij.symm (mem_csubstr_qWord_X hmem)

private theorem overlap_uK_uK_ne {d t : ℕ} {i j : Fin t} (hij : i ≠ j) :
    overlap (uK d t i) (uK d t j) = 0 := by
  by_contra hne
  have hpos : 0 < overlap (uK d t i) (uK d t j) := Nat.pos_of_ne_zero hne
  have hov := hasOverlap_overlap (uK d t i) (uK d t j)
  have h0 := getElem_of_hasOverlap hov hpos
  rw [uK_getElem_zero] at h0
  have hmem : SymK.X j ∈ uK d t i := h0 ▸ List.getElem_mem _
  exact hij.symm (mem_csubstr_pWord_X hmem)

private theorem overlap_vK_vK_ne {d t : ℕ} {i j : Fin t} (hij : i ≠ j) :
    overlap (vK d t i) (vK d t j) = 0 := by
  by_contra hne
  set w := overlap (vK d t i) (vK d t j)
  have hpos : 0 < w := Nat.pos_of_ne_zero hne
  have hov : HasOverlap (vK d t i) (vK d t j) w := hasOverlap_overlap (vK d t i) (vK d t j)
  have hlv_i : (vK d t i).length = 2 * d + 8 := vK_length d t i
  by_cases hw1 : w = 1
  · have h0 := getElem_of_hasOverlap hov hpos
    have hidx : (vK d t i).length - w + 0 = 2 * d + 7 := by rw [hlv_i, hw1]; omega
    simp only [hidx] at h0
    rw [vK_getElem_last, vK_getElem_zero] at h0
    cases h0
  · have h1 := getElem_of_hasOverlap hov (by omega : 1 < w)
    rw [vK_getElem_one] at h1
    have hmem : SymK.X j ∈ vK d t i := h1 ▸ List.getElem_mem _
    exact hij.symm (mem_csubstr_qWord_X hmem)

private theorem overlap_uK_vK (d t : ℕ) (i j : Fin t) :
    overlap (uK d t i) (vK d t j) = 0 := by
  by_contra hne
  set w := overlap (uK d t i) (vK d t j)
  have hpos : 0 < w := Nat.pos_of_ne_zero hne
  have hov : HasOverlap (uK d t i) (vK d t j) w := hasOverlap_overlap (uK d t i) (vK d t j)
  have hlu : (uK d t i).length = 2 * d + 11 := uK_length d t i
  have hlv : (vK d t j).length = 2 * d + 8 := vK_length d t j
  have hw_le : w ≤ 2 * d + 8 := by rw [← hlv]; exact ((hasOverlap_iff _ _ _).mp hov).2.1
  by_cases hw1 : w = 1
  · have h0 := getElem_of_hasOverlap hov hpos
    have hidx : (uK d t i).length - w + 0 = 2 * d + 10 := by rw [hlu, hw1]; omega
    simp only [hidx] at h0
    rw [uK_getElem_last, vK_getElem_zero] at h0
    cases h0
  · have h1_eq : (uK d t i)[2 * d + 11 - w + 1]'(by rw [hlu]; omega) = SymK.X j := by
      have h := getElem_of_hasOverlap hov (by omega : 1 < w)
      simp only [hlu] at h
      exact h.trans (vK_getElem_one d t j)
    rw [uK_getElem, pWord_getElem_eq_X] at h1_eq
    rcases h1_eq with ⟨hmod, rfl⟩
    rw [pWord_length] at hmod
    have hw_eq : w = d + 6 := by
      set q := (5 + (2 * d + 11 - w + 1)) / (d + 6)
      have hq : q ≤ 2 := by rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
      have hdiv := Nat.div_add_mod (5 + (2 * d + 11 - w + 1)) (d + 6)
      change (d + 6) * q + (5 + (2 * d + 11 - w + 1)) % (d + 6) = 5 + (2 * d + 11 - w + 1) at hdiv
      rw [hmod] at hdiv
      interval_cases q <;> omega
    have hcmp : (uK d t j)[2 * d + 9]'(by rw [hlu]; omega) =
        (vK d t j)[d + 4]'(by rw [hlv]; omega) := by
      have h := getElem_of_hasOverlap hov (by omega : d + 4 < w)
      have hidx : (uK d t j).length - w + (d + 4) = 2 * d + 9 := by rw [hlu, hw_eq]; omega
      simp only [hidx] at h
      exact h
    have hu_A : (uK d t j)[2 * d + 9]'(by rw [hlu]; omega) = SymK.A := by
      rw [uK_getElem, pWord_getElem_eq_A, pWord_length]
      have : (5 + (2 * d + 9)) % (d + 6) = 2 := by
        have hsum : 5 + (2 * d + 9) = (d + 6) * 2 + 2 := by omega
        rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      exact Or.inr (Or.inl this)
    have hv_X : (vK d t j)[d + 4]'(by rw [hlv]; omega) = SymK.X j := by
      rw [vK_getElem, qWord_getElem_eq_X, qWord_length]
      refine ⟨?_, rfl⟩
      have hsum : 1 + (d + 4) = (d + 3) + 2 := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hu_A, hv_X] at hcmp
    cases hcmp

private theorem wK_length (d t : ℕ) (i : Fin t) : (wK d t i).length = 4 * d + 18 := by
  unfold wK
  rw [overlapMerge_length, vK_length, uK_length, overlap_vK_uK_same]
  omega

private theorem mem_wK_X {d t : ℕ} {i j : Fin t} (hx : SymK.X j ∈ wK d t i) : j = i := by
  unfold wK at hx
  rw [overlapMerge_eq_append_drop, List.mem_append] at hx
  rcases hx with hv | hu
  · exact mem_csubstr_qWord_X hv
  · exact mem_csubstr_pWord_X (List.mem_of_mem_drop hu)

private theorem uK_has_X (d t : ℕ) (i : Fin t) : SymK.X i ∈ uK d t i :=
  csubstr_pWord_has_X i (by omega)

private theorem vK_has_X (d t : ℕ) (i : Fin t) : SymK.X i ∈ vK d t i :=
  csubstr_qWord_has_X i (by omega)

private theorem wK_has_X (d t : ℕ) (i : Fin t) : SymK.X i ∈ wK d t i := by
  unfold wK
  exact (isInfix_left_overlapMerge _ _).subset (vK_has_X d t i)

private theorem overlap_wK_left_zero {d t : ℕ} {i : Fin t} {y : List (SymK d t)}
    (hyX : ∀ c, c = SymK.X i → c ∉ y) (hov : overlap (uK d t i) y = 0) :
    overlap (wK d t i) y = 0 := by
  have hnot : ¬ uK d t i <:+: y := fun h ↦ hyX (SymK.X i) rfl (h.subset (uK_has_X d t i))
  unfold wK
  rw [overlap_overlapMerge_left hnot, hov]

private theorem overlap_wK_right_zero {d t : ℕ} {i : Fin t} {x : List (SymK d t)}
    (hxX : ∀ c, c = SymK.X i → c ∉ x) (hov : overlap x (vK d t i) = 0) :
    overlap x (wK d t i) = 0 := by
  have hnot : ¬ vK d t i <:+: x := fun h ↦ hxX (SymK.X i) rfl (h.subset (vK_has_X d t i))
  unfold wK
  rw [overlap_overlapMerge_right hnot, hov]

/-! ### Three-phase greedy execution of length `(4d + 18)t` -/

/-- Phase-1 intermediate pool: blocks in `D` have been collapsed into `{uK d t i, vK d t i}`, while
blocks outside `D` still contain their unmerged cyclic spectra. -/
private def phase1Pool (d t : ℕ) (D : Finset (Fin t)) : Finset (List (SymK d t)) :=
  (D.biUnion fun i ↦ {uK d t i, vK d t i}) ∪
    ((Finset.univ \ D).biUnion fun i ↦
      cspectrum (d + 6) (pWord d t i) ∪ cspectrum (d + 6) (qWord d t i))

/-- Phase-2 intermediate pool: blocks in `D` have been merged into `wK d t i`, while blocks outside
`D` remain as `{uK d t i, vK d t i}`. -/
private noncomputable def phase2Pool (d t : ℕ) (D : Finset (Fin t)) : Finset (List (SymK d t)) :=
  (D.image (wK d t)) ∪ ((Finset.univ \ D).biUnion fun i ↦ {uK d t i, vK d t i})

private theorem uK_inj {d t : ℕ} {i j : Fin t} (h : uK d t i = uK d t j) : i = j :=
  mem_csubstr_pWord_X (h ▸ uK_has_X d t i)

private theorem vK_inj {d t : ℕ} {i j : Fin t} (h : vK d t i = vK d t j) : i = j :=
  mem_csubstr_qWord_X (h ▸ vK_has_X d t i)

private theorem wK_inj {d t : ℕ} {i j : Fin t} (h : wK d t i = wK d t j) : i = j :=
  mem_wK_X (h ▸ wK_has_X d t i)

private theorem uK_ne_vK {d t : ℕ} (i j : Fin t) : uK d t i ≠ vK d t j := by
  intro h; have := congrArg List.length h; rw [uK_length, vK_length] at this; omega

private theorem greedyReaches_phase1Pool (d : ℕ) {t : ℕ} (ht : 1 ≤ t) (D : Finset (Fin t)) :
    GreedyReaches (instK d t) (phase1Pool d t D) := by
  induction D using Finset.induction_on with
  | empty =>
    have heq : phase1Pool d t ∅ = instK d t := by simp [phase1Pool, instK]
    rw [heq]
    exact GreedyReaches.refl _
  | @insert i D hi ih =>
    have hS : IsKInstance (d + 6) (instK d t) := isKInstance_instK d ht
    have hi_sdiff : i ∈ Finset.univ \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
    have hsub_p : cspectrum (d + 6) (pWord d t i) ⊆ phase1Pool d t D := fun x hx ↦
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi_sdiff, Finset.mem_union_left _ hx⟩)
    -- Merge `cspectrum (d + 6) (pWord d t i)` → `uK d t i`
    have hstep1 := greedyReaches_merge_cspectrum (k := d + 6) (by omega) hS ih
      (u := pWord d t i) (by rw [pWord_length]; omega) (card_cspectrum_pWord d t i)
      hsub_p (i := 5) (by rw [pWord_length]; omega)
    have hu_eq : csubstr ((pWord d t i).length + (d + 6) - 1) (pWord d t i) 5 = uK d t i := by
      rw [pWord_length]; unfold uK; congr 1; omega
    rw [hu_eq] at hstep1
    let T₁ := insert (uK d t i) (phase1Pool d t D \ cspectrum (d + 6) (pWord d t i))
    have hreach₁ : GreedyReaches (instK d t) T₁ := ih.trans hstep1
    have hsub_q : cspectrum (d + 6) (qWord d t i) ⊆ T₁ := fun x hx ↦ by
      refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, hi_sdiff, Finset.mem_union_right _ hx⟩)
      · exact Finset.disjoint_right.mp (disjoint_cspectrum_p_q d t i) hx
    -- Merge `cspectrum (d + 6) (qWord d t i)` → `vK d t i`
    have hstep2 := greedyReaches_merge_cspectrum (k := d + 6) (by omega) hS hreach₁
      (u := qWord d t i) (by rw [qWord_length]; omega) (card_cspectrum_qWord d t i)
      hsub_q (i := 1) (by rw [qWord_length]; omega)
    have hv_eq : csubstr ((qWord d t i).length + (d + 6) - 1) (qWord d t i) 1 = vK d t i := by
      rw [qWord_length]; unfold vK; congr 1; omega
    rw [hv_eq] at hstep2
    have hfinal_eq : insert (vK d t i) (T₁ \ cspectrum (d + 6) (qWord d t i)) =
        phase1Pool d t (insert i D) := by
      ext x
      simp only [T₁, phase1Pool, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_univ, true_and, not_or]
      constructor
      · intro hx
        rcases hx with rfl | ⟨rfl | ⟨hxD, hxp⟩, hxq⟩
        · exact Or.inl ⟨i, Or.inl rfl, Or.inr rfl⟩
        · exact Or.inl ⟨i, Or.inl rfl, Or.inl rfl⟩
        · rcases hxD with ⟨j, hjD, hjuv⟩ | ⟨j, hjD, hjb⟩
          · exact Or.inl ⟨j, Or.inr hjD, hjuv⟩
          · refine Or.inr ⟨j, ⟨fun hji ↦ ?_, hjD⟩, hjb⟩
            subst hji
            exact hjb.elim hxp hxq
      · intro hx
        have hlen_not_in : ∀ (y : List (SymK d t)), y.length ≠ d + 6 →
            y ∉ cspectrum (d + 6) (pWord d t i) ∧ y ∉ cspectrum (d + 6) (qWord d t i) := by
          intro y hy
          constructor <;> intro hm <;>
            [ (obtain ⟨r, _, rfl⟩ := mem_cspectrum_iff.mp hm;
               exact hy (csubstr_length (by rw [pWord_length]; omega)));
              (obtain ⟨r, _, rfl⟩ := mem_cspectrum_iff.mp hm;
               exact hy (csubstr_length (by rw [qWord_length]; omega))) ]
        rcases hx with ⟨j, rfl | hjD, rfl | rfl⟩ | ⟨j, ⟨hji, hjD⟩, hjb⟩
        · right
          have h := hlen_not_in (uK d t j) (by rw [uK_length]; omega)
          exact ⟨Or.inl rfl, h.2⟩
        · exact Or.inl rfl
        · right
          have h := hlen_not_in (uK d t j) (by rw [uK_length]; omega)
          exact ⟨Or.inr ⟨Or.inl ⟨j, hjD, Or.inl rfl⟩, h.1⟩, h.2⟩
        · right
          have h := hlen_not_in (vK d t j) (by rw [vK_length]; omega)
          exact ⟨Or.inr ⟨Or.inl ⟨j, hjD, Or.inr rfl⟩, h.1⟩, h.2⟩
        · have hdisj := disjoint_block_spectra (d := d) (t := t) (Ne.symm hji)
          have hnoti : x ∉ cspectrum (d + 6) (pWord d t i) ∪ cspectrum (d + 6) (qWord d t i) :=
            Finset.disjoint_right.mp hdisj (by simpa [Finset.mem_union] using hjb)
          rw [Finset.mem_union, not_or] at hnoti
          exact Or.inr ⟨Or.inr ⟨Or.inr ⟨j, hjD, hjb⟩, hnoti.1⟩, hnoti.2⟩
    rw [← hfinal_eq]
    exact ih.trans (hstep1.trans hstep2)

private theorem phase2Pool_max_overlap {d t : ℕ} (D : Finset (Fin t)) :
    ∀ x ∈ phase2Pool d t D, ∀ y ∈ phase2Pool d t D, x ≠ y → overlap x y ≤ 1 := by
  intro x hx y hy hxy
  have hmem_case : ∀ z ∈ phase2Pool d t D,
      (∃ i, z = wK d t i) ∨ (∃ i, z = uK d t i) ∨ (∃ i, z = vK d t i) := by
    intro z hz
    simp only [phase2Pool, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with ⟨i, _, rfl⟩ | ⟨i, _, rfl | rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, rfl⟩)
  -- No index appears in both `D` and `Finset.univ \ D`
  have hdiff_wu : ∀ i j, wK d t i ∈ phase2Pool d t D → uK d t j ∈ phase2Pool d t D → i ≠ j := by
    intro i j hwi huj hij
    subst hij
    simp only [phase2Pool, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hwi huj
    have hiD : i ∈ D := by
      rcases hwi with ⟨k, hkD, hkw⟩ | ⟨k, _, hkw | hkw⟩
      · exact wK_inj hkw ▸ hkD
      · exfalso; have := congrArg List.length hkw; rw [wK_length, uK_length] at this; omega
      · exfalso; have := congrArg List.length hkw; rw [wK_length, vK_length] at this; omega
    have hiNotD : i ∉ D := by
      rcases huj with ⟨k, _, hku⟩ | ⟨k, hkNotD, hku | hku⟩
      · exfalso; have := congrArg List.length hku; rw [wK_length, uK_length] at this; omega
      · exact uK_inj hku ▸ hkNotD
      · exfalso; exact uK_ne_vK i k hku
    exact hiNotD hiD
  have hdiff_wv : ∀ i j, wK d t i ∈ phase2Pool d t D → vK d t j ∈ phase2Pool d t D → i ≠ j := by
    intro i j hwi hvj hij
    subst hij
    simp only [phase2Pool, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hwi hvj
    have hiD : i ∈ D := by
      rcases hwi with ⟨k, hkD, hkw⟩ | ⟨k, _, hkw | hkw⟩
      · exact wK_inj hkw ▸ hkD
      · exfalso; have := congrArg List.length hkw; rw [wK_length, uK_length] at this; omega
      · exfalso; have := congrArg List.length hkw; rw [wK_length, vK_length] at this; omega
    have hiNotD : i ∉ D := by
      rcases hvj with ⟨k, _, hkv⟩ | ⟨k, hkNotD, hkv | hkv⟩
      · exfalso; have := congrArg List.length hkv; rw [wK_length, vK_length] at this; omega
      · exfalso; exact uK_ne_vK k i hkv.symm
      · exact vK_inj hkv ▸ hkNotD
    exact hiNotD hiD
  rcases hmem_case x hx with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases hmem_case y hy with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · -- `wK i, wK j` (`i ≠ j`)
    have hij : i ≠ j := fun h ↦ hxy (by rw [h])
    have h1 : overlap (uK d t i) (wK d t j) = 0 :=
      overlap_wK_right_zero (fun c hc hm ↦ hij (mem_csubstr_pWord_X (hc ▸ hm)).symm)
        (overlap_uK_vK d t i j)
    have h2 : overlap (wK d t i) (wK d t j) = 0 :=
      overlap_wK_left_zero (fun c hc hm ↦ hij (mem_wK_X (hc ▸ hm))) h1
    omega
  · -- `wK i, uK j` (`i ≠ j`)
    have hij : i ≠ j := hdiff_wu i j hx hy
    have h : overlap (wK d t i) (uK d t j) = 0 := overlap_wK_left_zero
      (fun c hc hm ↦ hij (mem_csubstr_pWord_X (hc ▸ hm))) (overlap_uK_uK_ne hij)
    omega
  · -- `wK i, vK j` (`i ≠ j`)
    have hij : i ≠ j := hdiff_wv i j hx hy
    have h : overlap (wK d t i) (vK d t j) = 0 := overlap_wK_left_zero
      (fun c hc hm ↦ hij (mem_csubstr_qWord_X (hc ▸ hm))) (overlap_uK_vK d t i j)
    omega
  · -- `uK i, wK j` (`j ≠ i`)
    have hji : j ≠ i := hdiff_wu j i hy hx
    have h : overlap (uK d t i) (wK d t j) = 0 := overlap_wK_right_zero
      (fun c hc hm ↦ hji (mem_csubstr_pWord_X (hc ▸ hm))) (overlap_uK_vK d t i j)
    omega
  · -- `uK i, uK j` (`i ≠ j`)
    have hij : i ≠ j := fun h ↦ hxy (by rw [h])
    rw [overlap_uK_uK_ne hij]; omega
  · -- `uK i, vK j`
    rw [overlap_uK_vK]; omega
  · -- `vK i, wK j` (`j ≠ i`)
    have hji : j ≠ i := hdiff_wv j i hy hx
    have h : overlap (vK d t i) (wK d t j) = 0 := overlap_wK_right_zero
      (fun c hc hm ↦ hji (mem_csubstr_qWord_X (hc ▸ hm))) (overlap_vK_vK_ne hji.symm)
    omega
  · -- `vK i, uK j`
    by_cases hij : i = j
    · subst hij; rw [overlap_vK_uK_same]
    · rw [overlap_vK_uK_ne hij]; omega
  · -- `vK i, vK j` (`i ≠ j`)
    have hij : i ≠ j := fun h ↦ hxy (by rw [h])
    rw [overlap_vK_vK_ne hij]; omega

private theorem greedyReaches_phase2Pool (d : ℕ) {t : ℕ} (D : Finset (Fin t)) :
    GreedyReaches (phase1Pool d t Finset.univ) (phase2Pool d t D) := by
  induction D using Finset.induction_on with
  | empty =>
    have heq : phase2Pool d t ∅ = phase1Pool d t Finset.univ := by
      simp [phase2Pool, phase1Pool]
    rw [heq]
    exact GreedyReaches.refl _
  | @insert i D hi ih =>
    have hi_sdiff : i ∈ Finset.univ \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
    have hv_mem : vK d t i ∈ phase2Pool d t D :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi_sdiff, by simp⟩)
    have hu_mem : uK d t i ∈ phase2Pool d t D :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi_sdiff, by simp⟩)
    have hstep := greedyStep_of_overlap_eq hv_mem hu_mem (uK_ne_vK i i).symm
      (phase2Pool_max_overlap D) (overlap_vK_uK_same d t i)
    have heq : insert (overlapMerge (vK d t i) (uK d t i))
        (((phase2Pool d t D).erase (vK d t i)).erase (uK d t i)) =
        phase2Pool d t (insert i D) := by
      ext x
      change x ∈ insert (wK d t i) (((phase2Pool d t D).erase (vK d t i)).erase (uK d t i)) ↔ _
      simp only [phase2Pool, Finset.mem_insert, Finset.mem_erase, Finset.mem_union,
        Finset.mem_image, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_singleton, not_or]
      constructor
      · rintro (rfl | ⟨hxu, hxv, ⟨j, hjD, rfl⟩ | ⟨j, hjNotD, rfl | rfl⟩⟩)
        · exact Or.inl ⟨i, Or.inl rfl, rfl⟩
        · exact Or.inl ⟨j, Or.inr hjD, rfl⟩
        · exact Or.inr ⟨j, ⟨fun hji ↦ hxu (by rw [hji]), hjNotD⟩, Or.inl rfl⟩
        · exact Or.inr ⟨j, ⟨fun hji ↦ hxv (by rw [hji]), hjNotD⟩, Or.inr rfl⟩
      · rintro (⟨j, rfl | hjD, rfl⟩ | ⟨j, ⟨hji, hjNotD⟩, rfl | rfl⟩)
        · exact Or.inl rfl
        · refine Or.inr ⟨?_, ?_, Or.inl ⟨j, hjD, rfl⟩⟩ <;> intro h <;>
            have := congrArg List.length h <;> rw [wK_length] at this <;>
            [rw [uK_length] at this; rw [vK_length] at this] <;> omega
        · exact Or.inr ⟨fun h ↦ hji (uK_inj h), uK_ne_vK j i, Or.inr ⟨j, hjNotD, Or.inl rfl⟩⟩
        · exact Or.inr ⟨(uK_ne_vK i j).symm, fun h ↦ hji (vK_inj h),
            Or.inr ⟨j, hjNotD, Or.inr rfl⟩⟩
    rw [heq] at hstep
    exact ih.trans hstep.reaches

/-- For every `d ≥ 0` and `t ≥ 1`, `GREEDY` can output a superstring of `instK d t` of length
`(4d + 18)t = (4(d + 6) - 6)t`. -/
theorem exists_greedyOutput_instK (d : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    ∃ g : List (SymK d t), GreedyOutput (instK d t) g ∧ g.length = (4 * d + 18) * t := by
  have hS : IsKInstance (d + 6) (instK d t) := isKInstance_instK d ht
  let P := phase2Pool d t Finset.univ
  have hreachP : GreedyReaches (instK d t) P :=
    (greedyReaches_phase1Pool d ht Finset.univ).trans (greedyReaches_phase2Pool d Finset.univ)
  have hP_eq : P = (Finset.univ : Finset (Fin t)).image (wK d t) := by
    simp [P, phase2Pool]
  have hPne : P.Nonempty := ⟨wK d t ⟨0, by omega⟩, by
    rw [hP_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hzero : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → overlap x y = 0 := by
    intro x hx y hy hxy
    rw [hP_eq] at hx hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    have hij : i ≠ j := fun h ↦ hxy (by rw [h])
    have h1 : overlap (uK d t i) (wK d t j) = 0 :=
      overlap_wK_right_zero (fun c hc hm ↦ hij (mem_csubstr_pWord_X (hc ▸ hm)).symm)
        (overlap_uK_vK d t i j)
    exact overlap_wK_left_zero (fun c hc hm ↦ hij (mem_wK_X (hc ▸ hm))) h1
  obtain ⟨g, hreachg, hglen⟩ :=
    exists_greedyOutput_of_all_overlap_zero hS hreachP hPne hzero
  have htot : totalLength P = (4 * d + 18) * t := by
    rw [hP_eq, totalLength_eq_sum, Finset.sum_image]
    · calc
        ∑ i : Fin t, (wK d t i).length = ∑ _i : Fin t, (4 * d + 18) :=
          Finset.sum_congr rfl fun i _ ↦ wK_length d t i
        _ = (4 * d + 18) * t := by simp [Nat.mul_comm]
    · intro i _ j _ h; exact wK_inj h
  exact ⟨g, greedyOutput_iff.mpr (hreachP.trans hreachg), hglen.trans htot⟩

/-- **Theorem 3.1 (`thm:rhok-lower`)**: for every `k ≥ 6`, the greedy approximation ratio on
length-`k` strings is at least `2`. -/
theorem approxRatio_ge_two {k : ℕ} (hk : 6 ≤ k) : (2 : ℝ) ≤ approxRatio k := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + 6 := ⟨k - 6, by omega⟩
  have h2 : (2 : ℝ) = ((4 * d + 18 : ℕ) : ℝ) / ((2 * d + 9 : ℕ) : ℝ) := by
    have hne : ((2 * d + 9 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
    push_cast
    ring
  rw [h2]
  refine div_le_of_forall_linear_div_le (a := 4 * d + 18) (b := 2 * d + 9) (c := d + 5)
    (by omega) ?_
  intro t ht
  obtain ⟨g, hg, hglen⟩ := exists_greedyOutput_instK d ht
  have hS : IsKInstance (d + 6) (instK d t) := isKInstance_instK d ht
  have hopt_le : optLen (instK d t) ≤ (2 * d + 9) * t + (d + 5) := optLen_instK_le d t
  have hopt_pos : 0 < optLen (instK d t) := hS.optLen_pos (by omega)
  have hratio : (g.length : ℝ) / (optLen (instK d t) : ℝ) ≤ approxRatio (d + 6) :=
    ratio_le_approxRatio (by omega) hS hg
  have hdiv_le : (((4 * d + 18) * t : ℕ) : ℝ) / (((2 * d + 9) * t + (d + 5) : ℕ) : ℝ) ≤
      (g.length : ℝ) / (optLen (instK d t) : ℝ) := by
    rw [hglen]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (Nat.cast_pos.mpr hopt_pos) (Nat.cast_le.mpr hopt_le)
  exact hdiv_le.trans hratio

/-- Specialization of Theorem 3.1 to `k = 6`: `ρ₆ ≥ 2`. -/
theorem approxRatio_six_ge_two : (2 : ℝ) ≤ approxRatio 6 :=
  approxRatio_ge_two le_rfl

end

end Papers.arxiv_2608_20018
