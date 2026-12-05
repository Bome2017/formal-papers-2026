module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaimei Huang, Yongzhou Wen, Sherry H. F.
   Yan, "Further refinements of Euler-Mahonian statistics for multipermutations",
   arXiv:2601.20201 (v1), https://arxiv.org/abs/2601.20201. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20201.DenForwardExcp

/-!
# The Inverse Removal Map $\psi_{n, g, h}$ and Word Recovery

Inverse removal machinery in Lean with standard axioms for the $(g, \ell)$-refined Denert
bijection on multipermutations (`denPsiLeftmostN`, `denPsiCutLen`, `denPsiExcpBetween`,
`denPsiWord`, `denPsi`, `denPsiWord_mem_multiPerms`, worked examples from Figures 3 and 4, and
the word-recovery theorem `denPsiWord_denPhi`).

## Main declarations

- `Papers.arxiv_2601_20201.denPsiLeftmostN`, `Papers.arxiv_2601_20201.denPsiCutLen`,
  `Papers.arxiv_2601_20201.denPsiExcpBetween`: algorithmic primitives of $\psi_{n, g, h}$.
- `Papers.arxiv_2601_20201.denPsiWord`, `Papers.arxiv_2601_20201.denPsi`,
  `Papers.arxiv_2601_20201.denPsiWord_mem_multiPerms`: inverse removal map $\psi_{n, g, h}$ and
  multipermutation membership.
- `Papers.arxiv_2601_20201.example_denPsi_case1_figure3`,
  `Papers.arxiv_2601_20201.example_denPsi_case2_figure4`: worked examples from Figures 3 and 4.
- `Papers.arxiv_2601_20201.denPsiLeftmostN_denPhi`,
  `Papers.arxiv_2601_20201.denPsiWord_denPhi`: recovery of the leftmost-$n$ space and original
  word under $\psi_{n, g, h} \circ \phi_{n, g, h}$.

## Source correspondence

Source: `den1.31.tex` (`arXiv:2601.20201v1`), Subsection 2.1 (lines
1281–1609): definition of $\psi_{n, g, h}$ (lines 1281–1311), Figure 3 (`\label{case1-psi}`, lines
1313–1434), Figure 4 (`\label{case2-psi}`, lines 1436–1563), and Lemma 2.7
(`\label{lem-psi-den1}`, lines 1570–1609).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_20201

private lemma getElem_congr_idx {α : Type*} (L : List α) {i j : ℕ} (hij : i = j)
    (hi : i < L.length) : L[i]'hi = L[j]'(hij ▸ hi) := by subst hij; rfl

private lemma pairwise_lt_map_range_succ (m : ℕ) :
    ((List.range m).map (· + 1)).Pairwise (· < ·) :=
  List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h ↦ Nat.add_lt_add_right h 1)

private lemma pairwise_lt_getElem_le {L : List ℕ} (hp : L.Pairwise (· < ·)) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (hij : i ≤ j) : L[i] ≤ L[j] :=
  (eq_or_lt_of_le hij).elim (fun h ↦ by subst h; rfl) fun h ↦
    le_of_lt ((List.pairwise_iff_getElem.mp hp) i j hi hj h)

private lemma mem_posList_filter_iff {m : ℕ} {P : ℕ → Bool} {q : ℕ} :
    q ∈ ((List.range m).map (· + 1)).filter P ↔ 1 ≤ q ∧ q ≤ m ∧ P q = true := by
  simp only [List.mem_filter, List.mem_map, List.mem_range]
  exact ⟨fun ⟨⟨_, _, _⟩, hp⟩ ↦ ⟨by omega, by omega, hp⟩,
    fun ⟨_, _, hp⟩ ↦ ⟨⟨q - 1, by omega, by omega⟩, hp⟩⟩

private lemma mem_denPhiNexcpFrom_iff {g h : ℕ} {v : List ℕ} {p q : ℕ} :
    q ∈ denPhiNexcpFrom g h v p ↔ 1 ≤ q ∧ q ≤ v.length ∧ p ≤ q ∧ q ∉ gExcpSet g h v := by
  rw [denPhiNexcpFrom_def, mem_posList_filter_iff]; simp only [decide_eq_true_eq]

private lemma mem_denPhiExcpFrom_iff {g h : ℕ} {v : List ℕ} {y q : ℕ} :
    q ∈ denPhiExcpFrom g h v y ↔ 1 ≤ q ∧ q ≤ v.length ∧ y ≤ q ∧ q ∈ gExcpSet g h v := by
  rw [denPhiExcpFrom_def, mem_posList_filter_iff]; simp only [decide_eq_true_eq]

private lemma sortedWord_snoc_succ {n₀ : ℕ} (k' : Fin n₀ → ℕ) (b : ℕ) :
    sortedWord (Fin.snoc k' (b + 1)) = sortedWord (Fin.snoc k' b) ++ [n₀ + 1] := by
  simp [sortedWord_snoc, List.replicate_succ', List.append_assoc]

private lemma mem_multiPerms_cons_succ {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b : ℕ} {u : List ℕ}
    (hu : u ∈ multiPerms (Fin.snoc k' (b + 1))) :
    u.Perm ((n₀ + 1) :: sortedWord (Fin.snoc k' b)) :=
  (mem_multiPerms_iff.mp hu).trans
    (sortedWord_snoc_succ k' b ▸ List.perm_append_singleton (n₀ + 1) _)

/-! ### 1. Algorithmic Components and Definition of `\psi_{n, g, h}` -/

section DenPsiDefs

/-- The $1$-indexed position $y$ of the leftmost occurrence of `n` in `u`
(`u.length + 1` if `n ∉ u`). -/
def denPsiLeftmostN (n : ℕ) (u : List ℕ) : ℕ := 1 + u.idxOf n

/-- Explicit unfolding of `denPsiLeftmostN`. -/
theorem denPsiLeftmostN_def (n : ℕ) (u : List ℕ) : denPsiLeftmostN n u = 1 + u.idxOf n := rfl

private lemma idxOf_spec_of_mem {n : ℕ} :
    ∀ {u : List ℕ}, n ∈ u → ∃ h : u.idxOf n < u.length, u[u.idxOf n]'h = n ∧
      ∀ j (hj : j < u.idxOf n), u[j]'(lt_trans hj h) ≠ n
  | [], hm => absurd hm List.not_mem_nil
  | a :: as, hm => by
      by_cases han : a = n
      · subst han; exact ⟨by simp, by simp, fun _ hj ↦ by simp at hj⟩
      · obtain ⟨_, hget, hprev⟩ :=
          idxOf_spec_of_mem ((List.mem_cons.mp hm).resolve_left fun h' ↦ han h'.symm)
        have hidx : (a :: as).idxOf n = as.idxOf n + 1 := List.idxOf_cons_ne as han
        refine ⟨by simp [hidx]; omega, by simp [hidx, hget], fun j hj ↦ ?_⟩
        rcases j with _ | j'
        · simpa using han
        · simpa using hprev j' (by rw [hidx] at hj; omega)

/-- Characterization of `denPsiLeftmostN n u` when `n ∈ u`: `1 ≤ y ≤ u.length`, `u[y - 1] = n`,
and no earlier entry equals `n`. -/
theorem denPsiLeftmostN_mem_spec {n : ℕ} {u : List ℕ} (hmem : n ∈ u) :
    let y := denPsiLeftmostN n u
    ∃ hy : 1 ≤ y ∧ y ≤ u.length,
      u[y - 1]'(by omega) = n ∧ ∀ j (hj : j + 1 < y), u[j]'(by omega) ≠ n := by
  dsimp only; obtain ⟨h, hget, hprev⟩ := idxOf_spec_of_mem hmem
  have hy := denPsiLeftmostN_def n u
  exact ⟨⟨by omega, by omega⟩, (getElem_congr_idx u (by omega) _).trans hget,
    fun j hj ↦ hprev j (by omega)⟩

/-- Uniqueness of the leftmost-`n` position: if `1 ≤ y ≤ u.length`, `u[y - 1] = n`, and
`u[j] ≠ n` for all `j + 1 < y`, then `denPsiLeftmostN n u = y`. -/
theorem denPsiLeftmostN_eq_of_first {n : ℕ} {u : List ℕ} {y : ℕ} (hy1 : 1 ≤ y)
    (hy2 : y ≤ u.length) (hget : u[y - 1]'(by omega) = n)
    (hprev : ∀ j (hj : j + 1 < y), u[j]'(by omega) ≠ n) : denPsiLeftmostN n u = y := by
  obtain ⟨_, hget', hprev'⟩ :=
    denPsiLeftmostN_mem_spec (hget ▸ List.getElem_mem (by omega : y - 1 < u.length))
  rcases lt_trichotomy (denPsiLeftmostN n u) y with _ | rfl | _
  · exact absurd hget' (hprev _ (by omega))
  · rfl
  · exact absurd hget (hprev' _ (by omega))

/-- For any $u \in \mathfrak{S}_{M' \cup \{n^{b + 1}\}}$ ($n = n_0 + 1$), the leftmost occurrence
of $n$ lies at a $1$-indexed position $y \in [1, m' + 1]$ with $u[y - 1] = n_0 + 1$. -/
theorem denPsiLeftmostN_bounds_of_mem_multiPerms {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b : ℕ}
    {u : List ℕ} (hu : u ∈ multiPerms (Fin.snoc k' (b + 1))) :
    let y := denPsiLeftmostN (n₀ + 1) u
    1 ≤ y ∧ y ≤ multSum k' + 1 ∧ y ≤ u.length ∧
      ∃ hy : y - 1 < u.length, u[y - 1]'hy = n₀ + 1 := by
  dsimp only; have hu_len : u.length = multSum k' + (b + 1) := by
    rw [length_of_mem_multiPerms hu, multSum_snoc]
  have hcnt : u.count (n₀ + 1) = b + 1 := by
    simpa using count_succ_of_mem_multiPerms hu (Fin.last n₀)
  obtain ⟨⟨hy1, hy_len⟩, hget, hprev⟩ :=
    denPsiLeftmostN_mem_spec (List.count_pos_iff.mp (by omega : 0 < u.count (n₀ + 1)))
  set y := denPsiLeftmostN (n₀ + 1) u
  have hcnt_take : (u.take (y - 1)).count (n₀ + 1) = 0 := List.count_eq_zero.mpr fun ht ↦ by
    obtain ⟨j, hj, hjg⟩ := List.getElem_of_mem ht
    rw [List.getElem_take] at hjg; rw [List.length_take] at hj; exact hprev j (by omega) hjg
  have hsp := congrArg (List.count (n₀ + 1)) (List.take_append_drop (y - 1) u)
  rw [List.count_append, hcnt_take, Nat.zero_add, hcnt] at hsp
  have hdrop := List.count_le_length (a := n₀ + 1) (l := u.drop (y - 1))
  rw [List.length_drop, hu_len] at hdrop; exact ⟨hy1, by omega, hy_len, by omega, hget⟩

/-- When $w \in \mathfrak{S}_{M' \cup \{n^b\}}$, $c \le m'$, $1 \le g$, and $w$ has no $n_0 + 1$
strictly before space $y = \mathrm{gDenSpaceOfLabel}\ k'\ g\ h\ w\ c$, the leftmost $n_0 + 1$ of
$\phi_{n, g, h}(w, c)$ occurs at position $y$. -/
theorem denPsiLeftmostN_denPhi {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h c : ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) (hc : c ≤ multSum k')
    (hno_n : ∀ j : ℕ, (hj : j + 1 < gDenSpaceOfLabel k' g h w c) →
      w[j]'(by
        have := gDenSpaceOfLabel_bounds k' g h w c; have := length_of_mem_multiPerms hw
        rw [multSum_snoc] at *; omega) ≠ n₀ + 1) :
    denPsiLeftmostN (n₀ + 1) (denPhi k' g h w c) = gDenSpaceOfLabel k' g h w c := by
  have hw_len : w.length = multSum k' + b := by rw [length_of_mem_multiPerms hw, multSum_snoc]
  have hy_bnd := gDenSpaceOfLabel_bounds k' g h w c
  refine denPsiLeftmostN_eq_of_first hy_bnd.1 (by rw [length_denPhi]; omega) ?_ fun j hj ↦ ?_
  · by_cases hc0 : c = 0
    · subst hc0; have hy0 := gDenSpaceOfLabel_zero (h := h) hg hw
      have htk : (w.take (multSum k')).length = multSum k' := by
        simp [show multSum k' ≤ w.length by omega]
      rw [List.getElem_of_eq (denPhi_zero_eq_take_append_drop k' g h (by omega)) _,
        getElem_congr_idx _ (by omega : gDenSpaceOfLabel k' g h w 0 - 1 = multSum k') _,
        List.getElem_append_left (by simp [htk]),
        List.getElem_append_right (by omega)]; simp [htk]
    · exact getElem_denPhi_space_of_pos hg hw (Nat.pos_of_ne_zero hc0) hc
  · rw [getElem_denPhi_of_lt_space hg hw hj]; exact hno_n j hj

/-- Greatest integer $\ell \in \{0, \dots, a\}$ in the definition of $\psi_{n, g, h}$ satisfying
$u_{j_\ell} \ge x_{j_{\ell - 1}} + g$ and $u_{j_\ell} \ge h$ with convention $j_0 = y$, where
$j_1 < \dots < j_a$ is `denPhiNexcpFrom g h u (y + 1)` (`0` if no such $\ell$ exists). -/
def denPsiCutLen (g h : ℕ) (u : List ℕ) (y : ℕ) : ℕ :=
  let jList := denPhiNexcpFrom g h u (y + 1)
  match ((List.range jList.length).filter fun z ↦
      decide (u.lexNormalForm.getD ((y :: jList).getD z 0 - 1) 0 + g ≤
        u.getD (jList.getD z 0 - 1) 0 ∧ h ≤ u.getD (jList.getD z 0 - 1) 0)).getLast? with
  | some z => z + 1 | none => 0

/-- Explicit unfolding of `denPsiCutLen`. -/
theorem denPsiCutLen_def (g h : ℕ) (u : List ℕ) (y : ℕ) :
    denPsiCutLen g h u y =
      let jList := denPhiNexcpFrom g h u (y + 1)
      match ((List.range jList.length).filter fun z ↦
          let bjl := u.getD (jList.getD z 0 - 1) 0
          let xPrev := u.lexNormalForm.getD ((y :: jList).getD z 0 - 1) 0
          decide (xPrev + g ≤ bjl ∧ h ≤ bjl)).getLast? with
      | some z => z + 1 | none => 0 := rfl

private lemma getLast?_spec_of_pairwise_lt {L : List ℕ} (hp : L.Pairwise (· < ·)) :
    match L.getLast? with | some z₀ => z₀ ∈ L ∧ ∀ z ∈ L, z ≤ z₀ | none => L = [] := by
  cases hopt : L.getLast? with
  | none => exact List.getLast?_eq_none_iff.mp hopt
  | some z₀ =>
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hopt
    refine ⟨by simp, fun z hz ↦ (List.mem_append.mp hz).elim
      (fun hys ↦ le_of_lt ((List.pairwise_append.mp hp).2.2 z hys z₀ List.mem_cons_self))
      fun hz0 ↦ by rw [List.mem_singleton.mp hz0]⟩

/-- Optimality specification of `denPsiCutLen g h u y`: `ℓ ≤ jList.length`, when `1 ≤ ℓ` index
`ℓ - 1` satisfies the cut condition, and every larger index `< jList.length` fails it. -/
theorem denPsiCutLen_spec (g h : ℕ) (u : List ℕ) (y : ℕ) :
    let jList := denPhiNexcpFrom g h u (y + 1)
    let ℓ := denPsiCutLen g h u y
    ℓ ≤ jList.length ∧
      (1 ≤ ℓ →
        u.lexNormalForm.getD ((y :: jList).getD (ℓ - 1) 0 - 1) 0 + g ≤
          u.getD (jList.getD (ℓ - 1) 0 - 1) 0 ∧
        h ≤ u.getD (jList.getD (ℓ - 1) 0 - 1) 0) ∧
      (∀ z, ℓ ≤ z → z < jList.length →
        ¬ (u.lexNormalForm.getD ((y :: jList).getD z 0 - 1) 0 + g ≤
            u.getD (jList.getD z 0 - 1) 0 ∧
          h ≤ u.getD (jList.getD z 0 - 1) 0)) := by
  dsimp only; set jList := denPhiNexcpFrom g h u (y + 1)
  let P : ℕ → Bool := fun z ↦
    decide (u.lexNormalForm.getD ((y :: jList).getD z 0 - 1) 0 + g ≤
      u.getD (jList.getD z 0 - 1) 0 ∧ h ≤ u.getD (jList.getD z 0 - 1) 0)
  set valid := (List.range jList.length).filter P
  have hspec := getLast?_spec_of_pairwise_lt (L := valid) (List.pairwise_lt_range.filter P)
  rw [show denPsiCutLen g h u y = match valid.getLast? with | some z => z + 1 | none => 0
    from rfl]
  cases hopt : valid.getLast? with
  | none =>
    dsimp only; rw [hopt] at hspec
    refine ⟨Nat.zero_le _, fun h1 ↦ absurd h1 (by omega), fun z _ hz hc ↦ ?_⟩
    have hm : z ∈ valid := List.mem_filter.mpr ⟨List.mem_range.mpr hz, by simpa [P] using hc⟩
    rw [hspec] at hm; exact List.not_mem_nil hm
  | some z₀ =>
    dsimp only; rw [hopt] at hspec
    obtain ⟨hz₀_lt, hz₀_P⟩ := List.mem_filter.mp hspec.1; rw [List.mem_range] at hz₀_lt
    refine ⟨by omega, fun _ ↦ by simpa [P, Nat.add_sub_cancel] using hz₀_P, fun z _ hz hc ↦ ?_⟩
    have := hspec.2 z (List.mem_filter.mpr ⟨List.mem_range.mpr hz, by simpa [P] using hc⟩); omega

/-- Uniqueness characterization of `denPsiCutLen g h u y`. -/
theorem denPsiCutLen_eq_of_spec {g h : ℕ} {u : List ℕ} {y ℓ₀ : ℕ}
    (hle : ℓ₀ ≤ (denPhiNexcpFrom g h u (y + 1)).length)
    (hpos : 1 ≤ ℓ₀ →
      let jList := denPhiNexcpFrom g h u (y + 1)
      u.lexNormalForm.getD ((y :: jList).getD (ℓ₀ - 1) 0 - 1) 0 + g ≤
        u.getD (jList.getD (ℓ₀ - 1) 0 - 1) 0 ∧
      h ≤ u.getD (jList.getD (ℓ₀ - 1) 0 - 1) 0)
    (hmax : ∀ z, ℓ₀ ≤ z → z < (denPhiNexcpFrom g h u (y + 1)).length →
      let jList := denPhiNexcpFrom g h u (y + 1)
      ¬ (u.lexNormalForm.getD ((y :: jList).getD z 0 - 1) 0 + g ≤
          u.getD (jList.getD z 0 - 1) 0 ∧
        h ≤ u.getD (jList.getD z 0 - 1) 0)) :
    denPsiCutLen g h u y = ℓ₀ := by
  obtain ⟨_, h2, h3⟩ := denPsiCutLen_spec g h u y
  rcases lt_trichotomy (denPsiCutLen g h u y) ℓ₀ with _ | rfl | _
  · exact absurd (hpos (by omega)) (h3 (ℓ₀ - 1) (by omega) (by omega))
  · rfl
  · exact absurd (h2 (by omega)) (hmax (denPsiCutLen g h u y - 1) (by omega) (by omega))

/-- Sorted list $i_1 < \dots < i_k$ of $1$-indexed positions in `gExcpSet g h u` satisfying
$y \le i < p$. -/
def denPsiExcpBetween (g h : ℕ) (u : List ℕ) (y p : ℕ) : List ℕ :=
  ((List.range u.length).map (· + 1)).filter fun i ↦ decide (y ≤ i ∧ i < p ∧ i ∈ gExcpSet g h u)

/-- Explicit unfolding of `denPsiExcpBetween`. -/
theorem denPsiExcpBetween_def (g h : ℕ) (u : List ℕ) (y p : ℕ) :
    denPsiExcpBetween g h u y p =
      ((List.range u.length).map (· + 1)).filter fun i ↦
        decide (y ≤ i ∧ i < p ∧ i ∈ gExcpSet g h u) := rfl

private lemma mem_denPsiExcpBetween_iff {g h : ℕ} {u : List ℕ} {y p q : ℕ} :
    q ∈ denPsiExcpBetween g h u y p ↔
      1 ≤ q ∧ q ≤ u.length ∧ y ≤ q ∧ q < p ∧ q ∈ gExcpSet g h u := by
  rw [denPsiExcpBetween_def, mem_posList_filter_iff]; simp only [decide_eq_true_eq]

/-- Word component $w$ of $\psi_{n, g, h}(u) = (w, c)$
($n = n_0 + 1$, $m' = \mathrm{multSum}\ k'$). -/
def denPsiWord {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (u : List ℕ) : List ℕ :=
  let y := denPsiLeftmostN (n₀ + 1) u
  if y = multSum k' + 1 then u.eraseIdx (multSum k')
  else
    let jList := denPhiNexcpFrom g h u (y + 1)
    let ℓ := denPsiCutLen g h u y
    if ℓ = 0 then shiftRemoveLeft u (y :: jList.dropLast)
    else
      let jl := jList.getD (ℓ - 1) y
      let p := denPhiSplitPos g u (u.getD (jl - 1) 0)
      shiftRemoveLeft u (denPsiExcpBetween g h u y p ++ (jList.drop (ℓ - 1)).dropLast)

/-- Explicit unfolding of `denPsiWord`. -/
theorem denPsiWord_def {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (u : List ℕ) :
    denPsiWord k' g h u =
      let y := denPsiLeftmostN (n₀ + 1) u
      if y = multSum k' + 1 then u.eraseIdx (multSum k')
      else
        let jList := denPhiNexcpFrom g h u (y + 1)
        let ℓ := denPsiCutLen g h u y
        if ℓ = 0 then shiftRemoveLeft u (y :: jList.dropLast)
        else
          let jl := jList.getD (ℓ - 1) y
          let p := denPhiSplitPos g u (u.getD (jl - 1) 0)
          shiftRemoveLeft u (denPsiExcpBetween g h u y p ++ (jList.drop (ℓ - 1)).dropLast) := rfl

/-- Terminal-space unfolding of `denPsiWord` (`y = multSum k' + 1`). -/
theorem denPsiWord_of_eq_last {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) {u : List ℕ}
    (hy : denPsiLeftmostN (n₀ + 1) u = multSum k' + 1) :
    denPsiWord k' g h u = u.eraseIdx (multSum k') := by simp [denPsiWord_def, hy]

/-- Case 1 unfolding of `denPsiWord` (`y ≠ multSum k' + 1` and `denPsiCutLen = 0`). -/
theorem denPsiWord_of_cutLen_zero {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) {u : List ℕ}
    (hy : denPsiLeftmostN (n₀ + 1) u ≠ multSum k' + 1)
    (hcut : denPsiCutLen g h u (denPsiLeftmostN (n₀ + 1) u) = 0) :
    denPsiWord k' g h u =
      let y := denPsiLeftmostN (n₀ + 1) u
      shiftRemoveLeft u (y :: (denPhiNexcpFrom g h u (y + 1)).dropLast) := by
  simp [denPsiWord_def, hy, hcut]

/-- Case 2 unfolding of `denPsiWord` (`y ≠ multSum k' + 1` and `denPsiCutLen ≠ 0`). -/
theorem denPsiWord_of_cutLen_pos {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) {u : List ℕ}
    (hy : denPsiLeftmostN (n₀ + 1) u ≠ multSum k' + 1)
    (hcut : denPsiCutLen g h u (denPsiLeftmostN (n₀ + 1) u) ≠ 0) :
    denPsiWord k' g h u =
      let y := denPsiLeftmostN (n₀ + 1) u
      let jList := denPhiNexcpFrom g h u (y + 1)
      let ℓ := denPsiCutLen g h u y
      let jl := jList.getD (ℓ - 1) y
      let p := denPhiSplitPos g u (u.getD (jl - 1) 0)
      shiftRemoveLeft u (denPsiExcpBetween g h u y p ++ (jList.drop (ℓ - 1)).dropLast) := by
  simp [denPsiWord_def, hy, hcut]

/-- Inverse multipermutation removal map
$\psi_{n, g, h} : \mathfrak{S}_N \to \mathfrak{S}_{N'} \times \{0, \dots, m'\}$
($n = n_0 + 1$). -/
def denPsi {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (u : List ℕ) : List ℕ × ℕ :=
  let y := denPsiLeftmostN (n₀ + 1) u
  let w := denPsiWord k' g h u
  (w, if y = multSum k' + 1 then 0 else gDen g h u - gDen g h w)

/-- Explicit unfolding of `denPsi`. -/
theorem denPsi_def {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (u : List ℕ) :
    denPsi k' g h u =
      let y := denPsiLeftmostN (n₀ + 1) u
      let w := denPsiWord k' g h u
      (w, if y = multSum k' + 1 then 0 else gDen g h u - gDen g h w) := rfl

/-- First projection of `denPsi`. -/
@[simp, grind =]
theorem denPsi_fst {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (u : List ℕ) :
    (denPsi k' g h u).1 = denPsiWord k' g h u := rfl

/-- Second projection of `denPsi`. -/
@[simp, grind =]
theorem denPsi_snd {n₀ : ℕ} (k' : Fin n₀ → ℕ) (g h : ℕ) (u : List ℕ) :
    (denPsi k' g h u).2 =
      if denPsiLeftmostN (n₀ + 1) u = multSum k' + 1 then 0
      else gDen g h u - gDen g h (denPsiWord k' g h u) := rfl

private lemma dropLast_eq_of_last_mem {L : List ℕ} {top : ℕ} (hpair : L.Pairwise (· < ·))
    (hle : ∀ q ∈ L, q ≤ top) (htop : top ∈ L) :
    L = L.dropLast ++ [top] ∧ ∀ q ∈ L.dropLast, q < top := by
  obtain ⟨z, hz⟩ :=
    Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr (List.ne_nil_of_mem htop))
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hz
  have hzt : z = top := le_antisymm (hle z (by simp)) ((List.mem_append.mp htop).elim
    (fun hys ↦ le_of_lt ((List.pairwise_append.mp hpair).2.2 top hys z List.mem_cons_self))
    fun hz0 ↦ by rw [List.mem_singleton.mp hz0])
  subst z; rw [List.dropLast_concat]
  exact ⟨rfl, fun q hq ↦ (List.pairwise_append.mp hpair).2.2 q hq top List.mem_cons_self⟩

private lemma shiftRemoveLeft_mem_multiPerms_of_head {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b : ℕ}
    {u posList : List ℕ} (hu : u ∈ multiPerms (Fin.snoc k' (b + 1)))
    (hpair : posList.Pairwise (· < ·)) (hbnd : ∀ q ∈ posList, 1 ≤ q ∧ q ≤ u.length - 1)
    {y : ℕ} (hp0 : (posList ++ [u.length])[0]'(by simp) = y)
    (hy_lt : y - 1 < u.length) (huy : u[y - 1]'hy_lt = n₀ + 1) :
    shiftRemoveLeft u posList ∈ multiPerms (Fin.snoc k' b) := by
  have hinv := shiftInsertRight_shiftRemoveLeft u (by omega) hpair hbnd
  have hp := perm_shiftInsertRight
    (u[(posList ++ [u.length])[0]'(by simp) - 1]'(by rw [hp0]; exact hy_lt))
    (shiftRemoveLeft u posList) hpair fun q hq ↦ by rw [length_shiftRemoveLeft]; exact hbnd q hq
  rw [hinv, (getElem_congr_idx u (by omega) _).trans huy] at hp
  exact mem_multiPerms_iff.mpr (hp.symm.trans (mem_multiPerms_cons_succ hu)).cons_inv

private lemma perm_getElem_cons_eraseIdx :
    ∀ (u : List ℕ) {idx : ℕ} (hidx : idx < u.length), (u[idx]'hidx :: u.eraseIdx idx).Perm u
  | [], _, hidx => absurd hidx (Nat.not_lt_zero _)
  | _ :: _, 0, _ => List.Perm.refl _
  | a :: as, k + 1, hidx => by
      have hk : k < as.length := Nat.lt_of_succ_lt_succ hidx
      simpa using
        (List.Perm.swap a (as[k]'hk) _).trans ((perm_getElem_cons_eraseIdx as hk).cons a)

private lemma denPsiWord_mem_case_pos {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h : ℕ}
    {u : List ℕ} (hu : u ∈ multiPerms (Fin.snoc k' (b + 1)))
    {y : ℕ} (hy1 : 1 ≤ y) (hy_len : y ≤ u.length) (hy_lt : y - 1 < u.length)
    (huy : u[y - 1]'hy_lt = n₀ + 1) (hy_eq : y ≠ multSum k' + 1)
    (hy_def : denPsiLeftmostN (n₀ + 1) u = y) (hℓ0 : denPsiCutLen g h u y ≠ 0)
    (hj_pair : (denPhiNexcpFrom g h u (y + 1)).Pairwise (· < ·))
    (hj_app : denPhiNexcpFrom g h u (y + 1) =
      (denPhiNexcpFrom g h u (y + 1)).dropLast ++ [u.length])
    (hj_drop_bnd : ∀ q ∈ (denPhiNexcpFrom g h u (y + 1)).dropLast, 1 ≤ q ∧ q ≤ u.length - 1) :
    denPsiWord k' g h u ∈ multiPerms (Fin.snoc k' b) := by
  set jList := denPhiNexcpFrom g h u (y + 1); set ℓ := denPsiCutLen g h u y
  rw [denPsiWord_of_cutLen_pos k' g h (hy_def.trans_ne hy_eq) (hy_def ▸ hℓ0)]
  dsimp only; rw [hy_def]
  obtain ⟨hℓ_le, hℓ_pos, _⟩ := denPsiCutLen_spec g h u y
  have hidx_lt : ℓ - 1 < jList.length := by change ℓ ≤ jList.length at hℓ_le; omega
  set jl := jList.getD (ℓ - 1) y
  have hjl_eq : jl = jList[ℓ - 1]'hidx_lt := List.getD_eq_getElem jList y hidx_lt
  obtain ⟨hjl1, hjl2, _, _⟩ := mem_denPhiNexcpFrom_iff.mp (hjl_eq ▸ List.getElem_mem hidx_lt)
  set jPrev := (y :: jList).getD (ℓ - 1) 0
  have hjPrev_bnd : y ≤ jPrev ∧ jPrev ≤ u.length := by
    change y ≤ (y :: jList).getD (ℓ - 1) 0 ∧ (y :: jList).getD (ℓ - 1) 0 ≤ u.length
    rw [List.getD_eq_getElem (y :: jList) 0 (by simp; omega)]
    rcases eq_or_lt_of_le (Nat.zero_le (ℓ - 1)) with h0 | _
    · simp only [← h0, List.getElem_cons_zero]; exact ⟨le_rfl, hy_len⟩
    · obtain ⟨r, hr⟩ : ∃ r, ℓ - 1 = r + 1 := ⟨ℓ - 2, by omega⟩
      have := mem_denPhiNexcpFrom_iff.mp (List.getElem_mem (by omega : r < jList.length))
      simpa [hr] using ⟨by omega, this.2.1⟩
  have hcut : u.lexNormalForm.getD (jPrev - 1) 0 + g ≤ u.getD (jList.getD (ℓ - 1) 0 - 1) 0 ∧
      h ≤ u.getD (jList.getD (ℓ - 1) 0 - 1) 0 := by
    simpa [ℓ, jList, jPrev] using hℓ_pos (by omega)
  rw [(List.getD_eq_getElem jList 0 hidx_lt).trans hjl_eq.symm,
    List.getD_eq_getElem u 0 (by omega),
    List.getD_eq_getElem u.lexNormalForm 0 (by simp; omega)] at hcut
  set p := denPhiSplitPos g u (u.getD (jl - 1) 0)
  have hp_eq : p = denPhiSplitPos g u (u[jl - 1]'(by omega)) := by
    rw [show p = denPhiSplitPos g u (u.getD (jl - 1) 0) from rfl,
      List.getD_eq_getElem u 0 (by omega)]
  have hmono_y : u.lexNormalForm[y - 1]'(by simp; omega) ≤
      u.lexNormalForm[jPrev - 1]'(by simp; omega) :=
    (eq_or_lt_of_le hjPrev_bnd.1).elim (fun _ ↦ le_of_eq (getElem_congr_idx _ (by omega) _))
      fun _ ↦ (List.pairwise_iff_getElem.mp u.pairwise_le_lexNormalForm)
        (y - 1) (jPrev - 1) (by simp; omega) (by simp; omega) (by omega)
  have hbjl_le : u[jl - 1]'(by omega) ≤ n₀ + 1 :=
    (mem_of_mem_multiPerms hu (List.getElem_mem (by omega))).2
  have hx_le : u.lexNormalForm[y - 1]'(by simp; omega) ≤ u[jl - 1]'(by omega) - g := by omega
  have hy_lt_p : y < p := by
    rw [hp_eq, lt_denPhiSplitPos_iff hy1 hy_len]
    change u.lexNormalForm[y - 1]'(by simp; omega) < u[jl - 1]'(by omega) - g + 1; omega
  set iBet := denPsiExcpBetween g h u y p
  have hi_pair : iBet.Pairwise (· < ·) := (pairwise_lt_map_range_succ u.length).filter _
  have hy_in_i : y ∈ iBet := mem_denPsiExcpBetween_iff.mpr ⟨hy1, hy_len, le_rfl, hy_lt_p,
    mem_gExcpSet_iff.mpr ⟨hy1, hy_len, by rw [huy]; omega, by rw [huy]; omega⟩⟩
  have hi_pos : 0 < iBet.length := List.length_pos_of_mem hy_in_i
  obtain ⟨yi, hyi, hyi_get⟩ := List.getElem_of_mem hy_in_i
  have hi0_eq : iBet[0]'hi_pos = y := le_antisymm
    (hyi_get ▸ pairwise_lt_getElem_le hi_pair hi_pos hyi (Nat.zero_le yi))
    (mem_denPsiExcpBetween_iff.mp (List.getElem_mem hi_pos)).2.2.1
  have hlen_app : jList.length = jList.dropLast.length + 1 := by
    simpa using congrArg List.length hj_app
  rw [show (jList.drop (ℓ - 1)).dropLast = jList.dropLast.drop (ℓ - 1) by
    conv_lhs => rw [hj_app]; rw [List.drop_append_of_le_length (by omega), List.dropLast_concat]]
  have hp_le_jl : p ≤ jl := by
    rw [hp_eq, denPhiSplitPos_le_iff hjl1 hjl2]; by_contra hnot
    exact (mem_denPhiNexcpFrom_iff.mp (hjl_eq ▸ List.getElem_mem hidx_lt)).2.2.2
      (mem_gExcpSet_iff.mpr ⟨hjl1, hjl2, by omega, hcut.2⟩)
  have hpair : (iBet ++ jList.dropLast.drop (ℓ - 1)).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨hi_pair, (hj_pair.sublist (List.dropLast_sublist _)).sublist (List.drop_sublist _ _),
      fun a ha b hb ↦ ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hb
    have hdrop_lt : ℓ - 1 + r < jList.dropLast.length := by rw [List.length_drop] at hr; omega
    have hb_eq : (jList.dropLast.drop (ℓ - 1))[r]'hr = jList[ℓ - 1 + r]'(by omega) := by
      rw [List.getElem_drop, List.getElem_of_eq hj_app _, List.getElem_append_left hdrop_lt]
    have hjl_le : jl ≤ jList[ℓ - 1 + r]'(by omega) :=
      hjl_eq ▸ pairwise_lt_getElem_le hj_pair hidx_lt _ (Nat.le_add_right (ℓ - 1) r)
    have ha_lt_p := (mem_denPsiExcpBetween_iff.mp ha).2.2.2.1; omega
  refine shiftRemoveLeft_mem_multiPerms_of_head hu hpair (fun q hq ↦ (List.mem_append.mp hq).elim
    (fun hqi ↦ have := mem_denPsiExcpBetween_iff.mp hqi; ⟨this.1, by omega⟩) fun hqj ↦
    hj_drop_bnd q ((List.drop_sublist _ _).subset hqj)) ?_ hy_lt huy
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi_pos]; exact hi0_eq

/-- Membership $\mathrm{denPsiWord}\ k'\ g\ h\ u \in \mathfrak{S}_{M' \cup \{n^b\}}$ for every
$u \in \mathfrak{S}_{M' \cup \{n^{b + 1}\}}$ when $1 \le g$. -/
theorem denPsiWord_mem_multiPerms {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h : ℕ} (hg : 1 ≤ g)
    {u : List ℕ} (hu : u ∈ multiPerms (Fin.snoc k' (b + 1))) :
    denPsiWord k' g h u ∈ multiPerms (Fin.snoc k' b) := by
  have hu_len : u.length = multSum k' + (b + 1) := by
    rw [length_of_mem_multiPerms hu, multSum_snoc]
  set y := denPsiLeftmostN (n₀ + 1) u
  obtain ⟨hy1, hy_le, hy_len, hy_lt, huy⟩ := denPsiLeftmostN_bounds_of_mem_multiPerms hu
  by_cases hy_eq : y = multSum k' + 1
  · rw [denPsiWord_of_eq_last k' g h hy_eq, mem_multiPerms_iff]
    have hp := perm_getElem_cons_eraseIdx u (by omega : multSum k' < u.length)
    rw [(getElem_congr_idx u (by omega : multSum k' = y - 1) (by omega)).trans huy] at hp
    exact (hp.trans (mem_multiPerms_cons_succ hu)).cons_inv
  · set jList := denPhiNexcpFrom g h u (y + 1)
    have hj_pair : jList.Pairwise (· < ·) := (pairwise_lt_map_range_succ u.length).filter _
    obtain ⟨hj_app, hj_drop_lt⟩ := dropLast_eq_of_last_mem hj_pair
      (fun _ hq ↦ (mem_denPhiNexcpFrom_iff.mp hq).2.1)
      (mem_denPhiNexcpFrom_iff.mpr ⟨by omega, le_rfl, by omega, fun hm ↦ by
        have := (mem_gExcpSet_le_sub_gamma hg hu hm).2; omega⟩)
    have hj_drop_bnd : ∀ q ∈ jList.dropLast, 1 ≤ q ∧ q ≤ u.length - 1 := fun q hq ↦
      ⟨(mem_denPhiNexcpFrom_iff.mp (List.dropLast_sublist jList |>.subset hq)).1,
        by have := hj_drop_lt q hq; omega⟩
    by_cases hℓ0 : denPsiCutLen g h u y = 0
    · rw [denPsiWord_of_cutLen_zero k' g h hy_eq hℓ0]
      have hpair : (y :: jList.dropLast).Pairwise (· < ·) := List.pairwise_cons.mpr ⟨fun q hq ↦ by
        have := (mem_denPhiNexcpFrom_iff.mp (List.dropLast_sublist jList |>.subset hq)).2.2.1
        omega, hj_pair.sublist (List.dropLast_sublist jList)⟩
      exact shiftRemoveLeft_mem_multiPerms_of_head hu hpair (fun q hq ↦
        (List.mem_cons.mp hq).elim (fun e ↦ e ▸ ⟨hy1, by omega⟩) (hj_drop_bnd q)) rfl hy_lt huy
    · exact denPsiWord_mem_case_pos hu hy1 hy_len hy_lt huy hy_eq rfl hℓ0
        hj_pair hj_app hj_drop_bnd

end DenPsiDefs

/-! ### 2. Worked Examples from Figures 3 and 4 -/

section DenPsiExamples

private def imvList : List ℕ → ℕ | [] => 0 | a :: w => w.countP (· ≤ a) + imvList w
private lemma imv_eq_imvList : ∀ w : List ℕ, imv w = imvList w
  | [] => imv_nil | a :: w => (imv_cons a w).trans (congrArg _ (imv_eq_imvList w))
private def invList : List ℕ → ℕ | [] => 0 | a :: w => w.countP (· < a) + invList w
private lemma inv_eq_invList : ∀ w : List ℕ, inv w = invList w
  | [] => inv_nil | a :: w => (inv_cons a w).trans (congrArg _ (inv_eq_invList w))

private lemma gExcpSet_eq_of_lex {g l : ℕ} {w u : List ℕ} (hu : w.lexNormalForm = u)
    (hlen : w.length = u.length) {L : List ℕ} {s : Finset ℕ}
    (hL : ((List.finRange w.length).filter fun idx ↦
      decide (u[idx.1]'(hlen ▸ idx.2) + g ≤ w[idx.1] ∧ l ≤ w[idx.1])).map (·.1 + 1) = L)
    (hs : ∀ x, x ∈ L ↔ x ∈ s) : gExcpSet g l w = s := by
  have hgFin : gExcpFinSet g l w = Finset.univ.filter fun idx : Fin w.length ↦
      u[idx.1]'(hlen ▸ idx.2) + g ≤ w[idx.1] ∧ l ≤ w[idx.1] := by
    ext idx; simp [mem_gExcpFinSet_iff, List.getElem_of_eq hu]
  rw [gExcpSet_def, hgFin]; ext x; simp [← hs, ← hL]

private lemma gDen_eq_of_lex {g l : ℕ} {w s : List ℕ} (hs : w.lexNormalForm = s)
    (hlen : w.length = s.length) :
    let excpIdx := (List.finRange w.length).filter fun idx ↦
      decide (s[idx.1]'(hlen ▸ idx.2) + g ≤ w[idx.1] ∧ l ≤ w[idx.1])
    let nexcIdx := (List.finRange w.length).filter fun idx ↦
      decide ¬ (s[idx.1]'(hlen ▸ idx.2) + g ≤ w[idx.1] ∧ l ≤ w[idx.1])
    gDen g l w = (excpIdx.map fun idx ↦ (idx.1 + 1) +
        w.countP (fun x ↦ w[idx.1] < x + g ∧ x < w[idx.1])).sum +
      imvList (excpIdx.map fun idx ↦ w[idx.1]) + invList (nexcIdx.map fun idx ↦ w[idx.1]) := by
  dsimp only; let p : Fin w.length → Prop := fun i ↦ s[i.1]'(hlen ▸ i.2) + g ≤ w[i.1] ∧ l ≤ w[i.1]
  have hgFin : gExcpFinSet g l w = Finset.univ.filter p := by
    ext idx; simp [mem_gExcpFinSet_iff, p, List.getElem_of_eq hs]
  let excpIdx := (List.finRange w.length).filter fun idx ↦ decide (p idx)
  have hsum : (∑ i ∈ gExcpSet g l w, (i + denGapCount g w i)) = (excpIdx.map fun idx ↦
      (idx.1 + 1) + w.countP (fun x ↦ w[idx.1] < x + g ∧ x < w[idx.1])).sum := by
    rw [gExcpSet_def, hgFin, Finset.sum_image fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h)]
    have hc : (∑ idx ∈ Finset.univ.filter p, (idx.1 + 1 + denGapCount g w (idx.1 + 1))) =
        ∑ idx ∈ excpIdx.toFinset,
          ((idx.1 + 1) + w.countP (fun x ↦ w[idx.1] < x + g ∧ x < w[idx.1])) := by
      rw [show excpIdx.toFinset = Finset.univ.filter p from by ext idx; simp [excpIdx]]
      refine Finset.sum_congr rfl fun idx _ ↦ congrArg (idx.1 + 1 + ·) ?_
      simpa using denGapCount_eq_countP g w (Nat.succ_pos idx.1) idx.2
    exact hc.trans (List.sum_toFinset _ ((List.nodup_finRange w.length).filter _))
  have hexcW : gExcWord g l w = excpIdx.map fun idx ↦ w[idx.1] := by
    rw [gExcWord_def, hgFin, extractSubword_eq_map_filter_finRange]
    exact congrArg (List.map _) (List.filter_congr fun _ _ ↦ by simp)
  have hnexcW : gNexcWord g l w =
      ((List.finRange w.length).filter fun idx ↦ decide (¬ p idx)).map fun idx ↦ w[idx.1] := by
    rw [gNexcWord_def, hgFin, extractSubword_eq_map_filter_finRange]
    exact congrArg (List.map _) (List.filter_congr fun _ _ ↦ by simp)
  rw [gDen_def, hsum, hexcW, hnexcW, imv_eq_imvList, inv_eq_invList]

private lemma gDen_3_3_5121264732165 : gDen 3 3 [5, 1, 2, 1, 2, 6, 4, 7, 3, 2, 1, 6, 5] = 34 := by
  have hlex : ([5, 1, 2, 1, 2, 6, 4, 7, 3, 2, 1, 6, 5] : List ℕ).lexNormalForm =
      [1, 1, 1, 2, 2, 2, 3, 4, 5, 5, 6, 6, 7] :=
    (List.lexNormalForm_eq_iff_perm.mpr (by decide)).trans
      (List.lexNormalForm_eq_self_iff.mpr (by decide))
  rw [gDen_eq_of_lex hlex rfl]
  decide

/-- Concrete evaluation of Case 1 of $\psi_{7, 3, 3}$ on $N = \{1^3, 2^3, 3, 4, 5^2, 6^2, 7^2\}$
and $u = 51217627432165$. -/
theorem example_denPsi_case1_figure3 :
    let k' : Fin 6 → ℕ := ![3, 3, 1, 1, 2, 2]
    let u : List ℕ := [5, 1, 2, 1, 7, 6, 2, 7, 4, 3, 2, 1, 6, 5]
    denPsiLeftmostN 7 u = 5 ∧
      denPhiNexcpFrom 3 3 u 6 = [7, 9, 10, 11, 12, 13, 14] ∧
      denPsiCutLen 3 3 u 5 = 0 ∧
      denPsi k' 3 3 u = ([5, 1, 2, 1, 2, 6, 4, 7, 3, 2, 1, 6, 5], 11) := by
  dsimp only; set k' : Fin 6 → ℕ := ![3, 3, 1, 1, 2, 2]
  set u : List ℕ := [5, 1, 2, 1, 7, 6, 2, 7, 4, 3, 2, 1, 6, 5]
  have hm' : multSum k' = 12 := by rw [multSum_def, Fin.sum_univ_def]; decide
  have hy : denPsiLeftmostN 7 u = 5 := by rw [denPsiLeftmostN_def]; decide
  have hlex : u.lexNormalForm = [1, 1, 1, 2, 2, 2, 3, 4, 5, 5, 6, 6, 7, 7] :=
    (List.lexNormalForm_eq_iff_perm.mpr (by decide)).trans
      (List.lexNormalForm_eq_self_iff.mpr (by decide))
  have hgSet : gExcpSet 3 3 u = {1, 5, 6, 8} :=
    gExcpSet_eq_of_lex hlex rfl (L := [1, 5, 6, 8]) (by decide) (by simp)
  have hj : denPhiNexcpFrom 3 3 u 6 = [7, 9, 10, 11, 12, 13, 14] := by
    rw [denPhiNexcpFrom_def, hgSet]; decide
  have hc : denPsiCutLen 3 3 u 5 = 0 := by
    rw [denPsiCutLen_def]; dsimp only; rw [hj, hlex]; decide
  have hw : denPsiWord k' 3 3 u = [5, 1, 2, 1, 2, 6, 4, 7, 3, 2, 1, 6, 5] := by
    rw [denPsiWord_of_cutLen_zero k' 3 3 (by rw [hy, hm']; decide) (by rw [hy, hc])]
    dsimp only; rw [hy, hj]; decide
  refine ⟨hy, hj, hc, ?_⟩
  rw [denPsi_def]; dsimp only; rw [hy, hm', hw, gDen_eq_of_lex hlex rfl, gDen_3_3_5121264732165]
  decide

/-- Concrete evaluation of Case 2 of $\psi_{7, 3, 3}$ on $N = \{1^3, 2^3, 3, 4, 5^2, 6^2, 7^2\}$
and $u = 71212547632165$. -/
theorem example_denPsi_case2_figure4 :
    let k' : Fin 6 → ℕ := ![3, 3, 1, 1, 2, 2]
    let u : List ℕ := [7, 1, 2, 1, 2, 5, 4, 7, 6, 3, 2, 1, 6, 5]
    denPsiLeftmostN 7 u = 1 ∧
      denPhiNexcpFrom 3 3 u 2 = [2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14] ∧
      denPsiCutLen 3 3 u 1 = 6 ∧
      denPhiSplitPos 3 u 6 = 8 ∧
      denPsiExcpBetween 3 3 u 1 8 = [1, 6] ∧
      denPsi k' 3 3 u = ([5, 1, 2, 1, 2, 6, 4, 7, 3, 2, 1, 6, 5], 7) := by
  dsimp only; set k' : Fin 6 → ℕ := ![3, 3, 1, 1, 2, 2]
  set u : List ℕ := [7, 1, 2, 1, 2, 5, 4, 7, 6, 3, 2, 1, 6, 5]
  have hm' : multSum k' = 12 := by rw [multSum_def, Fin.sum_univ_def]; decide
  have hy : denPsiLeftmostN 7 u = 1 := by rw [denPsiLeftmostN_def]; decide
  have hlex : u.lexNormalForm = [1, 1, 1, 2, 2, 2, 3, 4, 5, 5, 6, 6, 7, 7] :=
    (List.lexNormalForm_eq_iff_perm.mpr (by decide)).trans
      (List.lexNormalForm_eq_self_iff.mpr (by decide))
  have hgSet : gExcpSet 3 3 u = {1, 6, 8} :=
    gExcpSet_eq_of_lex hlex rfl (L := [1, 6, 8]) (by decide) (by simp)
  have hj : denPhiNexcpFrom 3 3 u 2 = [2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14] := by
    rw [denPhiNexcpFrom_def, hgSet]; decide
  have hc : denPsiCutLen 3 3 u 1 = 6 := by
    rw [denPsiCutLen_def]; dsimp only; rw [hj, hlex]; decide
  have hp : denPhiSplitPos 3 u 6 = 8 := by rw [denPhiSplitPos_def, hlex]; decide
  have hi : denPsiExcpBetween 3 3 u 1 8 = [1, 6] := by rw [denPsiExcpBetween_def, hgSet]; decide
  have hw : denPsiWord k' 3 3 u = [5, 1, 2, 1, 2, 6, 4, 7, 3, 2, 1, 6, 5] := by
    rw [denPsiWord_of_cutLen_pos k' 3 3 (by rw [hy, hm']; decide) (by rw [hy, hc]; decide)]
    dsimp only; rw [hy, hj, hc]
    rw [show u.getD (([2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14] : List ℕ).getD 5 1 - 1) 0 = 6 by
      decide, hp, hi]
    decide
  refine ⟨hy, hj, hc, hp, hi, ?_⟩
  rw [denPsi_def]; dsimp only; rw [hy, hm', hw, gDen_eq_of_lex hlex rfl, gDen_3_3_5121264732165]
  decide

end DenPsiExamples

/-! ### 3. Word-Recovery Theorem (`denPsiWord_denPhi`) -/

section DenPsiWordRecovery

private lemma getElem_lexNormalForm_denPhi {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h c : ℕ}
    (hg : 1 ≤ g) {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) (hc : c ≤ multSum k')
    {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ w.length) :
    (denPhi k' g h w c).lexNormalForm[q - 1]'(by simp; omega) =
      w.lexNormalForm[q - 1]'(by simp; omega) := by
  have hlen : q - 1 < (sortedWord (Fin.snoc k' b)).length := by
    rw [length_sortedWord]; have := length_of_mem_multiPerms hw; omega
  rw [List.getElem_of_eq (lexNormalForm_of_mem_multiPerms (denPhi_mem_multiPerms hg hw hc)) _,
    List.getElem_of_eq (sortedWord_snoc_succ k' b) _, List.getElem_append_left hlen,
    List.getElem_of_eq (lexNormalForm_of_mem_multiPerms hw) _]

private lemma denPhiNexcpFrom_denPhi_eq_append {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h c r : ℕ}
    (hg : 1 ≤ g) {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) (hc : c ≤ multSum k')
    (hr : r ≤ w.length + 1)
    (heq_excp : ∀ q, r ≤ q → q ≤ w.length →
      (q ∈ gExcpSet g h (denPhi k' g h w c) ↔ q ∈ gExcpSet g h w)) :
    denPhiNexcpFrom g h (denPhi k' g h w c) r = denPhiNexcpFrom g h w r ++ [w.length + 1] := by
  set u := denPhi k' g h w c; have hu := denPhi_mem_multiPerms (h := h) hg hw hc
  have hw_len : w.length = multSum k' + b := by rw [length_of_mem_multiPerms hw, multSum_snoc]
  have hlast_not : w.length + 1 ∉ gExcpSet g h u := fun hm ↦ by
    have := (mem_gExcpSet_le_sub_gamma hg hu hm).2; omega
  rw [denPhiNexcpFrom_def, denPhiNexcpFrom_def, length_denPhi, List.range_succ, List.map_append,
    List.filter_append]
  congr 1
  · refine List.filter_congr fun q hq ↦ ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at ha
    by_cases hrq : r ≤ a + 1
    · simp [hrq, heq_excp (a + 1) hrq (by omega)]
    · simp [hrq]
  · rw [List.map_singleton, List.filter_singleton,
      decide_eq_true (⟨hr, hlast_not⟩ : r ≤ w.length + 1 ∧ w.length + 1 ∉ gExcpSet g h u)]; rfl

private lemma eq_filter_lt_append_filter_ge :
    ∀ {L : List ℕ}, L.Pairwise (· < ·) → ∀ p : ℕ, L = L.filter (· < p) ++ L.filter (p ≤ ·)
  | [], _, _ => rfl
  | a :: as, hpair, p => by
      obtain ⟨ha_lt, has_pair⟩ := List.pairwise_cons.mp hpair
      by_cases hap : a < p
      · rw [List.filter_cons_of_pos (by simpa using hap),
          List.filter_cons_of_neg (by simp; omega), List.cons_append]
        exact congrArg (a :: ·) (eq_filter_lt_append_filter_ge has_pair p)
      · have hall : ∀ b ∈ a :: as, ¬ b < p := fun b hb ↦
          (List.mem_cons.mp hb).elim (· ▸ hap) fun hm ↦ by have := ha_lt b hm; omega
        rw [List.filter_eq_nil_iff.mpr fun b hb ↦ by simp [hall b hb],
          List.filter_eq_self.mpr fun b hb ↦ by have := hall b hb; simp; omega, List.nil_append]

private lemma filter_lt_eq_take_of_split {L : List ℕ} {n p : ℕ} (hn : n ≤ L.length)
    (hlt : ∀ idx (hidx : idx < n), L[idx]'(lt_of_lt_of_le hidx hn) < p)
    (hge : ∀ idx, n ≤ idx → (hidx : idx < L.length) → p ≤ L[idx]'hidx) :
    L.filter (· < p) = L.take n := by
  conv_lhs => rw [← List.take_append_drop n L, List.filter_append]
  rw [List.filter_eq_self.mpr fun x hx ↦ by
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx; rw [List.getElem_take]
      rw [List.length_take, Nat.min_eq_left hn] at hidx; simpa using hlt idx hidx,
    List.filter_eq_nil_iff.mpr fun x hx ↦ by
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx; rw [List.getElem_drop]
      rw [List.length_drop] at hidx
      have := hge (n + idx) (Nat.le_add_right n idx) (by omega); simp; omega, List.append_nil]

private lemma not_cut_of_shifted_notMem {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h c : ℕ} (hg : 1 ≤ g)
    {w posList jList_u : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) (hc : c ≤ multSum k')
    (hu_eq : denPhi k' g h w c = shiftInsertRight (n₀ + 1) w posList)
    (hpair : posList.Pairwise (· < ·)) (hbnd : ∀ q ∈ posList, 1 ≤ q ∧ q ≤ w.length)
    {y z idx : ℕ} (hz_lt : z < jList_u.length) (hidx : idx < posList.length)
    (hju_bnd : jList_u[z]'hz_lt ≤ (denPhi k' g h w c).length)
    (hprev : (y :: jList_u)[z]'(by simp; omega) = posList[idx]'hidx)
    (hcur : jList_u[z]'hz_lt = (posList ++ [w.length + 1])[idx + 1]'(by simp; omega))
    (hnotS : posList[idx]'hidx ∉ gExcpSet g h w) :
    ¬ ((denPhi k' g h w c).lexNormalForm.getD ((y :: jList_u).getD z 0 - 1) 0 + g ≤
        (denPhi k' g h w c).getD (jList_u.getD z 0 - 1) 0 ∧
      h ≤ (denPhi k' g h w c).getD (jList_u.getD z 0 - 1) 0) := by
  set u := denPhi k' g h w c; have hp_bnd := hbnd (posList[idx]'hidx) (List.getElem_mem hidx)
  have hcur_pos : 1 ≤ jList_u[z]'hz_lt := by
    rw [hcur]; by_cases h1 : idx + 1 < posList.length
    · rw [List.getElem_append_left h1]; exact (hbnd _ (List.getElem_mem h1)).1
    · rw [List.getElem_append_right (by omega)]; simp [show idx + 1 - posList.length = 0 by omega]
  have hu_cur : u[jList_u[z]'hz_lt - 1]'(by omega) = w[posList[idx]'hidx - 1]'(by omega) := by
    rw [List.getElem_of_eq hu_eq _]
    exact (getElem_congr_idx _ (congrArg (· - 1) hcur) _).trans
      (getElem_shiftInsertRight_extPos_succ (n₀ + 1) w hpair hbnd hidx)
  rw [List.getD_eq_getElem jList_u 0 hz_lt,
    List.getD_eq_getElem (y :: jList_u) 0 (by simp; omega),
    List.getD_eq_getElem u 0 (by omega), hu_cur,
    List.getD_eq_getElem u.lexNormalForm 0 (by simp [u]; omega),
    getElem_congr_idx u.lexNormalForm (congrArg (· - 1) hprev) _,
    getElem_lexNormalForm_denPhi hg hw hc hp_bnd.1 hp_bnd.2]
  exact fun hcond ↦ hnotS (mem_gExcpSet_iff.mpr ⟨hp_bnd.1, hp_bnd.2, hcond.1, hcond.2⟩)

private lemma list_split_getElem_eq {α : Type*} {L A B C : List α} {i j : ℕ}
    (h1 : L = A ++ B) (h2 : C = B) (hi : i < L.length) (hj : j < C.length)
    (heq : i - A.length = j) (hge : A.length ≤ i) : L[i]'hi = C[j]'hj := by
  subst h1 h2 heq; exact List.getElem_append_right hge

private lemma denPsiWord_denPhi_case_mem {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h c : ℕ} (hg : 1 ≤ g)
    (hn : max (g + 1) h ≤ n₀ + 1) {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b))
    (hc : c ≤ multSum k') (hc0 : c ≠ 0)
    (hy_left : denPsiLeftmostN (n₀ + 1) (denPhi k' g h w c) = gDenSpaceOfLabel k' g h w c)
    (hy_ne_last : gDenSpaceOfLabel k' g h w c ≠ multSum k' + 1)
    (hyS : gDenSpaceOfLabel k' g h w c ∈ gExcpSet g h w) :
    denPsiWord k' g h (denPhi k' g h w c) = w := by
  set y := gDenSpaceOfLabel k' g h w c; set u := denPhi k' g h w c
  have hw_len : w.length = multSum k' + b := by rw [length_of_mem_multiPerms hw, multSum_snoc]
  have hy_bnd := gDenSpaceOfLabel_bounds k' g h w c
  have hexcp_eq : gExcpSet g h u = gExcpSet g h w := by
    have hle : c ≤ (gExcpSet g h w).card + gammaSum (Fin.snoc k' 0) g :=
      gDenLabel_gDenSpaceOfLabel hg hw hc ▸
        (gDenLabel_le_card_add_gamma_iff k' g h w hy_bnd.1 hy_bnd.2).mpr (Or.inr hyS)
    rw [gExcpSet_denPhi hg hn hw hc, ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot]
  set iList := denPhiExcpFrom g h w y; set kIdx := denPhiStopIdx n₀ g h w y
  set ik := iList.getD kIdx y; set p := denPhiSplitPos g w (w.getD (ik - 1) 0)
  set jList_w := denPhiNexcpFrom g h w p; set posList := iList.take (kIdx + 1) ++ jList_w
  obtain ⟨hi_pos, hk_lt, hi0, hik_excp, hik_lt_p, _, _, hpair, hbnd⟩ :=
    denPhi_case2_posList_props n₀ hyS
  have hu_eq : u = shiftInsertRight (n₀ + 1) w posList := denPhi_of_mem_gExcpSet k' g h w hc0 hyS
  obtain ⟨hik1, hik2, hik_gap, hik_h⟩ := mem_gExcpSet_iff.mp hik_excp
  have hi_pair : iList.Pairwise (· < ·) := (pairwise_lt_map_range_succ w.length).filter _
  have hik_get : iList[kIdx]'hk_lt = ik := (List.getD_eq_getElem iList y hk_lt).symm
  have hy_le_ik : y ≤ ik := ((List.getD_eq_getElem iList 0 hi_pos).symm.trans hi0) ▸
    hik_get ▸ pairwise_lt_getElem_le hi_pair hi_pos hk_lt (Nat.zero_le kIdx)
  have hp_le_w1 : p ≤ w.length + 1 := by
    have hc_le :=
      List.countP_le_length (l := w.lexNormalForm) (p := (· < w.getD (ik - 1) 0 - g + 1))
    rw [List.length_lexNormalForm] at hc_le
    rw [show p = denPhiSplitPos g w (w.getD (ik - 1) 0) from rfl, denPhiSplitPos_def]; omega
  set jList_u := denPhiNexcpFrom g h u (y + 1); set j_lt := jList_u.filter (· < p)
  have hj_ge_eq : jList_u.filter (p ≤ ·) = jList_w ++ [w.length + 1] := by
    refine (?_ : jList_u.filter (p ≤ ·) = denPhiNexcpFrom g h u p).trans
      (denPhiNexcpFrom_denPhi_eq_append hg hw hc hp_le_w1 fun _ _ _ ↦ by rw [hexcp_eq])
    simp only [jList_u, denPhiNexcpFrom_def, List.filter_filter]
    refine List.filter_congr fun q _ ↦ ?_; by_cases hpq : p ≤ q
    · have : y < p := lt_of_le_of_lt hy_le_ik hik_lt_p; simp [hpq, show y + 1 ≤ q by omega]
    · simp [hpq]
  have hj_u_split : jList_u = j_lt ++ (jList_w ++ [w.length + 1]) :=
    hj_ge_eq ▸ eq_filter_lt_append_filter_ge ((pairwise_lt_map_range_succ u.length).filter _) p
  set lIdx := j_lt.length
  have hlen_take : (iList.take (kIdx + 1)).length = kIdx + 1 := by
    rw [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hk_lt)]
  have hlen_ju : jList_u.length = lIdx + jList_w.length + 1 := by
    simp [hj_u_split, lIdx, Nat.add_assoc]
  have hassoc :
      posList ++ [w.length + 1] = iList.take (kIdx + 1) ++ (jList_w ++ [w.length + 1]) := by
    simp [posList, List.append_assoc]
  have hjl_eq_ext : jList_u[lIdx]'(by omega) =
      (posList ++ [w.length + 1])[kIdx + 1]'(by simp [posList, hlen_take]) :=
    (list_split_getElem_eq hj_u_split rfl (by omega) (by simp) (Nat.sub_self lIdx) le_rfl).trans
      (list_split_getElem_eq hassoc rfl _ (by simp) (by simp [hlen_take])
        (by simp [hlen_take])).symm
  have hk_pos : kIdx < posList.length := by
    rw [show posList = iList.take (kIdx + 1) ++ jList_w from rfl, List.length_append, hlen_take]
    omega
  have hju_len_eq : u.length = w.length + 1 := length_denPhi k' g h w c
  have hjl_p := mem_denPhiNexcpFrom_iff.mp (List.getElem_mem (by omega : lIdx < jList_u.length))
  have hik1' : 1 ≤ ik := hik1; have hik2' : ik ≤ w.length := hik2
  have hjl1' : 1 ≤ jList_u[lIdx]'(by omega) := hjl_p.1
  have hjl2' : jList_u[lIdx]'(by omega) ≤ u.length := hjl_p.2.1
  have hu_jl : u[jList_u[lIdx]'(by omega) - 1]'(by omega) = w[ik - 1]'(by omega) := by
    rw [List.getElem_of_eq hu_eq _]
    have hp_k : posList[kIdx]'hk_pos = ik := by
      rw [List.getElem_append_left (by simp [hlen_take]), List.getElem_take]; exact hik_get
    exact ((getElem_congr_idx _ (congrArg (· - 1) hjl_eq_ext) _).trans
      (getElem_shiftInsertRight_extPos_succ (n₀ + 1) w hpair hbnd hk_pos)).trans
      (getElem_congr_idx w (congrArg (· - 1) hp_k) _)
  have hcut_eq : denPsiCutLen g h u y = lIdx + 1 := by
    refine denPsiCutLen_eq_of_spec (by change _ ≤ jList_u.length; omega) (fun _ ↦ ?_)
      fun z _ hz_lt ↦ ?_
    · change u.lexNormalForm.getD ((y :: jList_u).getD (lIdx + 1 - 1) 0 - 1) 0 + g ≤
          u.getD (jList_u.getD (lIdx + 1 - 1) 0 - 1) 0 ∧
        h ≤ u.getD (jList_u.getD (lIdx + 1 - 1) 0 - 1) 0
      simp only [Nat.add_sub_cancel]; rw [List.getD_eq_getElem jList_u 0 (by omega),
        List.getD_eq_getElem (y :: jList_u) 0 (by simp; omega)]
      have hjPrev_bnd : 1 ≤ (y :: jList_u)[lIdx]'(by simp; omega) ∧
          (y :: jList_u)[lIdx]'(by simp; omega) < p := by
        rcases eq_or_lt_of_le (Nat.zero_le lIdx) with h0 | _
        · simp only [← h0, List.getElem_cons_zero]
          exact ⟨hy_bnd.1, lt_of_le_of_lt hy_le_ik hik_lt_p⟩
        · obtain ⟨r, hr⟩ : ∃ r, lIdx = r + 1 := ⟨lIdx - 1, by omega⟩
          have hr_lt : r < j_lt.length := by omega
          obtain ⟨hm_ju, hlt_p⟩ := List.mem_filter.mp (List.getElem_mem hr_lt)
          rw [show (y :: jList_u)[lIdx]'(by simp; omega) = jList_u[r]'(by omega) by simp [hr],
            List.getElem_of_eq hj_u_split _, List.getElem_append_left hr_lt]
          exact ⟨(mem_denPhiNexcpFrom_iff.mp hm_ju).1, by simpa using hlt_p⟩
      have hjPrev_le_w : (y :: jList_u)[lIdx]'(by simp; omega) ≤ w.length :=
        Nat.le_of_lt_succ (lt_of_lt_of_le hjPrev_bnd.2 hp_le_w1)
      rw [List.getD_eq_getElem u 0 (by omega), hu_jl,
        List.getD_eq_getElem u.lexNormalForm 0 (by simp [hju_len_eq]; omega),
        getElem_lexNormalForm_denPhi hg hw hc hjPrev_bnd.1 hjPrev_le_w]
      have hlt_sp := (lt_denPhiSplitPos_iff (val := w.getD (ik - 1) 0)
        hjPrev_bnd.1 hjPrev_le_w).mp hjPrev_bnd.2
      rw [List.getD_eq_getElem w 0 (by omega)] at hlt_sp
      have hw_le_lex : w.lexNormalForm[ik - 1]'(by simp; omega) + g ≤ w[ik - 1]'(by omega) :=
        hik_gap
      exact ⟨by omega, hik_h⟩
    · change z < jList_u.length at hz_lt; set r := z - (lIdx + 1)
      have hr_lt : r < jList_w.length := by omega
      have hidx_pos : kIdx + 1 + r < posList.length := by simp [posList, hlen_take]; omega
      have hp_r : posList[kIdx + 1 + r]'hidx_pos = jList_w[r]'hr_lt := by
        rw [List.getElem_append_right (by simp [hlen_take])]
        exact getElem_congr_idx _ (by simp [hlen_take]) _
      exact not_cut_of_shifted_notMem hg hw hc hu_eq hpair hbnd hz_lt hidx_pos
        (mem_denPhiNexcpFrom_iff.mp (List.getElem_mem hz_lt)).2.1
        (by rw [show (y :: jList_u)[z]'(by simp; omega) = jList_u[lIdx + r]'(by omega) by
              simp [show z = (lIdx + r) + 1 by omega],
            List.getElem_of_eq hj_u_split _, List.getElem_append_right (by omega),
            getElem_congr_idx _ (by omega : lIdx + r - j_lt.length = r) _,
            List.getElem_append_left hr_lt, hp_r])
        ((list_split_getElem_eq hj_u_split rfl hz_lt (by simp; omega)
            (by omega : z - j_lt.length = r + 1) (by omega)).trans
          (list_split_getElem_eq hassoc rfl _ (by simp; omega) (by simp [hlen_take]; omega)
            (by simp [hlen_take]; omega)).symm)
        (hp_r ▸ (mem_denPhiNexcpFrom_iff.mp (List.getElem_mem hr_lt)).2.2.2)
  rw [denPsiWord_of_cutLen_pos k' g h (hy_left.trans_ne hy_ne_last)
    (by rw [hy_left, hcut_eq]; omega)]; dsimp only; rw [hy_left]
  have hwik_le : w.getD (ik - 1) 0 ≤ n₀ + 1 := by
    rw [List.getD_eq_getElem w 0 (by omega)]
    exact (mem_of_mem_multiPerms hw (List.getElem_mem (by omega))).2
  have hp_u_eq : denPhiSplitPos g u
      (u.getD (jList_u.getD (denPsiCutLen g h u y - 1) y - 1) 0) = p := by
    rw [hcut_eq, Nat.add_sub_cancel, List.getD_eq_getElem jList_u y (by omega),
      List.getD_eq_getElem u 0 (by omega), hu_jl, ← List.getD_eq_getElem w 0 (by omega),
      denPhiSplitPos_def, show p = denPhiSplitPos g w (w.getD (ik - 1) 0) from rfl,
      denPhiSplitPos_def, lexNormalForm_of_mem_multiPerms (denPhi_mem_multiPerms hg hw hc),
      lexNormalForm_of_mem_multiPerms hw, sortedWord_snoc_succ, List.countP_append,
      List.countP_singleton, decide_eq_false (by omega : ¬ n₀ + 1 < w.getD (ik - 1) 0 - g + 1)]
    simp
  have hiBet_eq : denPsiExcpBetween g h u y p = iList.take (kIdx + 1) := by
    have hflt_w : denPsiExcpBetween g h u y p = iList.filter (· < p) := by
      have hlast_not_w : w.length + 1 ∉ gExcpSet g h w := fun hm ↦ by
        have := (mem_gExcpSet_le_sub_gamma hg hw hm).2; omega
      rw [denPsiExcpBetween_def, hexcp_eq, length_denPhi, List.range_succ, List.map_append,
        List.filter_append, List.map_singleton, List.filter_singleton, decide_eq_false (fun h3 ↦
          hlast_not_w h3.2.2 : ¬ (y ≤ w.length + 1 ∧ w.length + 1 < p ∧ _))]
      simp only [Bool.cond_false, List.append_nil, iList, denPhiExcpFrom_def, List.filter_filter]
      refine List.filter_congr fun q _ ↦ ?_; by_cases hqp : q < p <;> simp [hqp]
    refine hflt_w.trans (filter_lt_eq_take_of_split (Nat.succ_le_of_lt hk_lt) (fun idx hidx ↦ ?_)
      fun idx _ hidx_lt ↦ ?_)
    · have hle_ik := pairwise_lt_getElem_le hi_pair
        (lt_of_lt_of_le hidx (Nat.succ_le_of_lt hk_lt)) hk_lt (Nat.le_of_lt_succ hidx)
      rw [hik_get] at hle_ik; exact lt_of_le_of_lt hle_ik hik_lt_p
    · have hik_lt_idx : ik < iList[idx]'hidx_lt :=
        hik_get ▸ (List.pairwise_iff_getElem.mp hi_pair) kIdx idx hk_lt hidx_lt (by omega)
      by_contra hlt_p
      exact notMem_gExcpSet_of_gt_ik_lt_p hg hw hyS hik_lt_idx (Nat.lt_of_not_le hlt_p)
        (mem_denPhiExcpFrom_iff.mp (List.getElem_mem hidx_lt)).2.2.2
  change shiftRemoveLeft u (denPsiExcpBetween g h u y
      (denPhiSplitPos g u (u.getD (jList_u.getD (denPsiCutLen g h u y - 1) y - 1) 0)) ++
    (jList_u.drop (denPsiCutLen g h u y - 1)).dropLast) = w
  rw [hp_u_eq, hiBet_eq, show (jList_u.drop (denPsiCutLen g h u y - 1)).dropLast = jList_w by
    rw [hcut_eq, Nat.add_sub_cancel, hj_u_split, List.drop_left, List.dropLast_concat], hu_eq]
  exact shiftRemoveLeft_shiftInsertRight (n₀ + 1) w hpair hbnd

/-- Word-recovery theorem under $\psi_{n, g, h} \circ \phi_{n, g, h}$: for $1 \le g$,
$\max(g + 1, h) \le n_0 + 1$, $w \in \mathfrak{S}_{M' \cup \{n^b\}}$, and $c \le m'$, if $w$ has
no occurrence of $n_0 + 1$ strictly left of space $y = \mathrm{gDenSpaceOfLabel}\ k'\ g\ h\ w\ c$,
then `denPsiWord k' g h (denPhi k' g h w c) = w`. -/
theorem denPsiWord_denPhi {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h c : ℕ} (hg : 1 ≤ g)
    (hn : max (g + 1) h ≤ n₀ + 1) {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b))
    (hc : c ≤ multSum k')
    (hno_n : ∀ j : ℕ, (hj : j + 1 < gDenSpaceOfLabel k' g h w c) →
      w[j]'(by
        have := gDenSpaceOfLabel_bounds k' g h w c; have := length_of_mem_multiPerms hw
        rw [multSum_snoc] at *; omega) ≠ n₀ + 1) :
    denPsiWord k' g h (denPhi k' g h w c) = w := by
  set m' := multSum k'; set y := gDenSpaceOfLabel k' g h w c; set u := denPhi k' g h w c
  have hw_len : w.length = m' + b := by rw [length_of_mem_multiPerms hw, multSum_snoc]
  have hy_bnd := gDenSpaceOfLabel_bounds k' g h w c
  have hlbl_y : gDenLabel k' g h w y = c := gDenLabel_gDenSpaceOfLabel hg hw hc
  have hy_left : denPsiLeftmostN (n₀ + 1) u = y := denPsiLeftmostN_denPhi hg hw hc hno_n
  by_cases hc0 : c = 0
  · subst hc0; rw [denPsiWord_of_eq_last k' g h (hy_left.trans (gDenSpaceOfLabel_zero hg hw))]
    have hu0 : u = w.take m' ++ ((n₀ + 1) :: w.drop m') := by
      simpa [u, m', List.append_assoc] using
        denPhi_zero_eq_take_append_drop k' g h (w := w) (by omega)
    have htk : (w.take m').length = m' := by simp [show m' ≤ w.length by omega]
    change u.eraseIdx m' = w
    rw [hu0, List.eraseIdx_append_of_length_le (le_of_eq htk), htk, Nat.sub_self,
      List.eraseIdx_zero, List.tail_cons, List.take_append_drop]
  · have hy_ne_last : y ≠ m' + 1 := fun heq ↦ by
      rw [heq, gDenLabel_last] at hlbl_y; exact hc0 hlbl_y.symm
    have hy_le_w : y ≤ w.length := by omega
    by_cases hyS : y ∈ gExcpSet g h w
    · exact denPsiWord_denPhi_case_mem hg hn hw hc hc0 hy_left hy_ne_last hyS
    · set jList_w := denPhiNexcpFrom g h w (y + 1); set posList := y :: jList_w
      have hprops := denPhi_case3_posList_props g h w hy_bnd.1 hy_le_w
      have hu_eq : u = shiftInsertRight (n₀ + 1) w posList :=
        denPhi_of_notMem_gExcpSet k' g h w hc0 hyS
      have hj_u_eq : denPhiNexcpFrom g h u (y + 1) = jList_w ++ [w.length + 1] := by
        refine denPhiNexcpFrom_denPhi_eq_append hg hw hc (by omega) fun q _ _ ↦ ?_
        rw [gExcpSet_denPhi hg hn hw hc]; split_ifs
        · rfl
        · simp [show q ≠ gDenSpaceOfLabel k' g h w c by omega]
      set jList_u := denPhiNexcpFrom g h u (y + 1)
      have heq_list : y :: jList_u = posList ++ [w.length + 1] := by
        simp [jList_u, hj_u_eq, posList]
      have hlen_ju_pos : jList_u.length = posList.length := by
        simpa using congrArg List.length heq_list
      have hcut0 : denPsiCutLen g h u y = 0 := by
        refine denPsiCutLen_eq_of_spec (Nat.zero_le _) (fun h1 ↦ absurd h1 (by omega))
          fun z _ hz_lt ↦ ?_
        have hz_pos : z < posList.length := hlen_ju_pos ▸ hz_lt
        exact not_cut_of_shifted_notMem hg hw hc hu_eq hprops.1 hprops.2 hz_lt hz_pos
          (mem_denPhiNexcpFrom_iff.mp (List.getElem_mem hz_lt)).2.1
          (by rw [List.getElem_of_eq heq_list _, List.getElem_append_left hz_pos])
          (by rw [show jList_u[z]'hz_lt = (y :: jList_u)[z + 1]'(by simp; omega) from rfl,
            List.getElem_of_eq heq_list _])
          ((List.mem_cons.mp (List.getElem_mem hz_pos)).elim (· ▸ hyS)
            fun hm ↦ (mem_denPhiNexcpFrom_iff.mp hm).2.2.2)
      rw [denPsiWord_of_cutLen_zero k' g h (hy_left.trans_ne hy_ne_last) (by rw [hy_left, hcut0])]
      dsimp only; rw [hy_left, show denPhiNexcpFrom g h u (y + 1) = jList_w ++ [w.length + 1] from
        hj_u_eq, List.dropLast_concat, hu_eq]
      exact shiftRemoveLeft_shiftInsertRight (n₀ + 1) w hprops.1 hprops.2

end DenPsiWordRecovery

end Papers.arxiv_2601_20201
