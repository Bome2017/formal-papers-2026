module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Daniel Dobak, Vojtěch Rödl,
   Marcelo Sales, "On Ramsey numbers of Steiner systems", arXiv:2603.06799,
   https://arxiv.org/abs/2603.06799. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06799.SteppingUpCases
import PaperLib.Combinatorics.Ramsey.DiagonalBounds
import Mathlib.Tactic

/-!
# Case II Claims, Stepping-Up Induction Step, and Theorem 2.3

This module completes Section 2 of Ayush Basu, Daniel Dobak, Vojtěch Rödl, and Marcelo Sales,
*"On Ramsey numbers of Steiner systems"* (`arXiv:2603.06799`), formalizing the remaining Case II
claims, Proposition 2.10 (`\label{prop: inductionstep}`), the inductive hypothesis `(\star)`
(lines 2990–2997), the uniform 4-coloring existence theorem used in Section 4 (`\label{eq:chi}`),
and Theorem 2.3 (`\label{thm: steppingup}`, lines 350–355):

- **Cases II.1 & II.2** (`claim_caseII12_leftComb`, `claim_caseII12_clique`): when the special edge
  $X^I$ forms either a $(k - 1, 1)$-split or a left comb and $(F, <)$ is monochromatic in color
  $1$, $Y = \{x_0, x_{a_{k-2}}, x_{a_{k-1}}, x_{a_{k-1}+1}, \ldots, x_n\}$ forms a left comb and
  $c$ contains a monochromatic $(k - 1)$-uniform clique of size $n - a_{k-1} + 1 \ge t + 1$ in
  color $2$.
- **Proposition 2.10** (`prop_inductionStep`): if $k \ge 4$, $N \ge n \ge n_k$, $t = n / (8k)$,
  $I$ is $(n, k)$-separated, $I'$ is $(t, k - 1)$-separated, and $c : [N]^{(k-1)} \to \mathbb{Z}_4$
  avoids $\mathcal{F}_{I'}^{(k-1)}(t)$ in colors $\{0, 1\}$ and
  $\mathrm{rev}\,\mathcal{F}_{I'}^{(k-1)}(t)$ in colors $\{2, 3\}$, then
  $\chi_c : [2^N]^{(k)} \to \mathbb{Z}_4$ avoids $\mathcal{F}_I^{(k)}(n)$ in colors $\{0, 1\}$ and
  $\mathrm{rev}\,\mathcal{F}_I^{(k)}(n)$ in colors $\{2, 3\}$.
- **Inductive Hypothesis `(\star)` & Uniform 4-Coloring** (`steppingUp_inductive_star`,
  `exists_four_coloring_avoiding_FFamily_and_revFFamily`): combines Erdős's diagonal Ramsey lower
  bound (`SimpleGraph.two_pow_div_two_lt_cliqueRamsey`) with `prop_baseCase` at $k = 3$ and
  iterates `prop_inductionStep` for $k \ge 4$.
- **Theorem 2.3** (`thm_steppingUp`): for every $k \ge 3$, there exist $b_k > 0$ and $n_0(k)$ such
  that for every $n \ge n_0(k)$, there exists $I \in [n]^{(k-1)}$ (with $1 \in I$) such that
  $[\lfloor t_{k-1}(n^{b_k}) \rfloor] \not\longrightarrow (F, <)_4^k$ for all
  $(F, <) \in \mathcal{F}_I^*(n, k)$.

## Main declarations

- `Papers.«arxiv-2603.06799».claim_caseII12_leftComb`: Claim `\label{claim: CaseII.12St}`.
- `Papers.«arxiv-2603.06799».claim_caseII12_clique`: Case II.1/II.2 clique projection claim
  (lines 2921–2934).
- `Papers.«arxiv-2603.06799».prop_inductionStep`: Proposition 2.10 (`\label{prop: inductionstep}`).
- `Papers.«arxiv-2603.06799».steppingUp_inductive_star`: inductive hypothesis `(\star)`
  (lines 2990–2997).
- `Papers.«arxiv-2603.06799».exists_four_coloring_avoiding_FFamily_and_revFFamily`: uniform
  4-coloring avoiding both $\mathcal{F}_I^{(k)}(n)$ and $\mathrm{rev}\,\mathcal{F}_I^{(k)}(n)$ in
  every color class (`\label{eq:chi}`).
- `Papers.«arxiv-2603.06799».thm_steppingUp`: Theorem 2.3 (`\label{thm: steppingup}`).

## Source correspondence

- `ramsey_steiner.tex`, lines 2890–2936 (`\label{claim: CaseII.12St}` and clique claim):
  `claim_caseII12_leftComb`, `claim_caseII12_clique`.
- `ramsey_steiner.tex`, lines 1528–1542 & 1715–2980 (`\label{prop: inductionstep}`):
  `prop_inductionStep`.
- `ramsey_steiner.tex`, lines 350–355 & 2982–2998 (`\label{thm: steppingup}`, `(\star)`):
  `steppingUp_inductive_star`, `exists_four_coloring_avoiding_FFamily_and_revFFamily`,
  `thm_steppingUp`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_06799

open Finset

universe u

/-! ### 1. Cases II.1 & II.2: `X^I` Is a `(k - 1, 1)`-Split or a Left Comb (Color 1) -/

private lemma delta_base_of_caseII12 {N k n : ℕ} {I : Finset ℕ}
    (hk : 4 ≤ k) (hI : IsSeparatedSet n k I)
    {x : ℕ → Fin (2 ^ N)} (hx : ∀ ⦃i j : ℕ⦄, i < j → j ≤ n → x i < x j)
    (hXI : IsSplit (k - 1) 1 (insert (x 0) (I.image x)) ∨
      IsLeftComb (insert (x 0) (I.image x))) :
    delta (x (sepSeq I n (k - 2))) (x (sepSeq I n (k - 1))) <
      delta (x 0) (x (sepSeq I n (k - 2))) := by
  set XI := insert (x 0) (I.image x)
  set a₂ := sepSeq I n (k - 2)
  set a₁ := sepSeq I n (k - 1)
  have hkn := hI.le
  have ha₂_ge2 : 2 ≤ a₂ := hI.two_le_sepSeq (by omega) (by omega)
  have ha₂_lt_a₁ : a₂ < a₁ := hI.sepSeq_strictMono (by omega) le_rfl
  have ha₁_le_n : a₁ ≤ n := hI.sepSeq_le (by omega)
  have hx0a₂ : x 0 < x a₂ := hx (by omega) (by omega)
  have hxa₂a₁ : x a₂ < x a₁ := hx ha₂_lt_a₁ ha₁_le_n
  have h0_mem : x 0 ∈ XI := Finset.mem_insert_self _ _
  have ha₂_mem : x a₂ ∈ XI :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem x (hI.sepSeq_mem (by omega) (by omega)))
  have ha₁_mem : x a₁ ∈ XI :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem x (hI.sepSeq_mem (by omega) le_rfl))
  rcases hXI with hSp | hLC
  · have hXI_card : #XI = k := card_insert_zero_image_of_isSeparatedSet hI hx
    have hne : XI.Nonempty := ⟨x 0, h0_mem⟩
    have hmin : XI.min' hne = x 0 := by
      refine le_antisymm (Finset.min'_le _ _ h0_mem) (Finset.le_min' _ _ _ fun z hz ↦ ?_)
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact le_rfl
      · rcases Finset.mem_image.mp hz' with ⟨j, hj, rfl⟩
        obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp (hI.subset_Icc hj)
        exact (hx (by omega) hjn).le
    have hmax : XI.max' hne = x a₁ := by
      refine le_antisymm (Finset.max'_le _ _ _ fun z hz ↦ ?_) (Finset.le_max' _ _ ha₁_mem)
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact (hx (by omega) ha₁_le_n).le
      · rcases Finset.mem_image.mp hz' with ⟨j, hj, rfl⟩
        have hj_le : j ≤ a₁ := by
          dsimp [a₁]; rw [hI.sepSeq_max']; exact Finset.le_max' I j hj
        exact le_of_strictMono_le hx hj_le ha₁_le_n
    obtain ⟨hminL, hmaxR⟩ := min'_mem_leftPart_and_max'_mem_rightPart (by omega : 2 ≤ #XI) hne
    rw [hmin] at hminL; rw [hmax] at hmaxR
    have hRcard : #(rightPart XI) = 1 := (isSplit_iff.mp hSp).2.2.2.2.2.2
    have hR_eq : rightPart XI = {x a₁} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmaxR)
        (by rw [hRcard, Finset.card_singleton])).symm
    have ha₂_notR : x a₂ ∉ rightPart XI := by
      rw [hR_eq, Finset.mem_singleton]; exact hxa₂a₁.ne
    have ha₂L : x a₂ ∈ leftPart XI := by
      have hu := (leftPart_union_rightPart_and_max_lt_min (X := XI) (by omega)).1
      rcases Finset.mem_union.mp (hu ▸ ha₂_mem) with hL | hR
      · exact hL
      · exact absurd hR ha₂_notR
    have hLa₂ : IsLeftDesc (gca (x 0) (x a₁)) (leafVertex N (x a₂)) := by
      have h := (mem_leftPart_iff.mp ha₂L).2
      rwa [setGca_of_nonempty hne, hmin, hmax] at h
    rcases delta_trichotomy_of_lt hx0a₂ hxa₂a₁ with ⟨hlt, _, _⟩ | ⟨_, _, hRa₂⟩
    · exact hlt
    · exact absurd hRa₂ hLa₂.not_isRightDesc
  · have hsub : ({x 0, x a₂, x a₁} : Finset (Fin (2 ^ N))) ⊆ XI := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl; exacts [h0_mem, ha₂_mem, ha₁_mem]
    have hcard3 : #({x 0, x a₂, x a₁} : Finset (Fin (2 ^ N))) = 3 :=
      card_triple_of_lt hx0a₂ hxa₂a₁
    exact (isLeftComb_and_isRightComb_triple_iff hx0a₂ hxa₂a₁).1.mp
      (hLC.subset hsub (by omega))

/-- When the special edge $X^I = \{x_0\} \cup \{x_i : i \in I\}$ forms either a $(k - 1, 1)$-split
or a left comb and all $\Omega_I$-edges have color $1$ under `chi4 hk c`, the suffix leaf set
$Y := \{x_0, x_{a_{k-2}}, x_{a_{k-1}}, x_{a_{k-1}+1}, \ldots, x_n\}$ forms a left comb. -/
theorem claim_caseII12_leftComb {N k n : ℕ} {I : Finset ℕ}
    (hk : 4 ≤ k) (hI : IsSeparatedSet n k I)
    {c : {e : Finset (Fin N) // #e = k - 1} → ZMod 4}
    {x : ℕ → Fin (2 ^ N)} (hx : ∀ ⦃i j : ℕ⦄, i < j → j ≤ n → x i < x j)
    {xAux : Finset ℕ → Fin (2 ^ N)}
    (hxAux : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 n).powersetCard (k - 1) →
      x 0 ≤ xAux J ∧ xAux J ≤ x 1)
    (hcol : ∀ ⦃J : Finset ℕ⦄, J ∈ omegaSet k n I →
      ∀ (he : #(insert (xAux J) (J.image x)) = k),
        chi4 hk c ⟨insert (xAux J) (J.image x), he⟩ = 1)
    (hXI : IsSplit (k - 1) 1 (insert (x 0) (I.image x)) ∨
      IsLeftComb (insert (x 0) (I.image x))) :
    IsLeftComb (({x 0, x (sepSeq I n (k - 2))} : Finset (Fin (2 ^ N))) ∪
      (Finset.Icc (sepSeq I n (k - 1)) n).image x) := by
  set a₂ := sepSeq I n (k - 2)
  set a₁ := sepSeq I n (k - 1)
  have ha₂_ge2 : 2 ≤ a₂ := hI.two_le_sepSeq (by omega) (by omega)
  have ha₂_lt_a₁ : a₂ < a₁ := hI.sepSeq_strictMono (by omega) le_rfl
  have ha₁_le_n : a₁ ≤ n := hI.sepSeq_le (by omega)
  have hk_sub_le_a₂ : k - 2 ≤ a₂ := by
    have haux : ∀ r : ℕ, 2 ≤ r → r ≤ k - 2 → r ≤ sepSeq I n r := by
      intro r hr2; induction r, hr2 using Nat.le_induction with
      | base => intro _; rw [hI.sepSeq_two]
      | succ r hr_ge ih =>
        intro hr1
        have hprev := ih (by omega)
        have hlt := hI.sepSeq_strictMono (i := r) (j := r + 1) (by omega) (by omega)
        omega
    exact haux (k - 2) (by omega) le_rfl
  have hbase : delta (x a₂) (x a₁) < delta (x 0) (x a₂) := delta_base_of_caseII12 hk hI hx hXI
  -- Induction on `m` (`a₁ ≤ m ≤ n`):
  let prevIdx : ℕ → ℕ := fun r ↦ if r = a₁ then a₂ else r - 1
  have hind : ∀ m : ℕ, a₁ ≤ m → m ≤ n →
      (∀ r : ℕ, a₁ < r → r ≤ m →
        delta (x (r - 1)) (x r) < delta (x (prevIdx (r - 1))) (x (r - 1))) ∧
      delta (x 0) (x m) = delta (x (prevIdx m)) (x m) := by
    intro m hm0
    induction m, hm0 using Nat.le_induction with
    | base =>
      intro _
      refine ⟨fun r hr1 hr2 ↦ by omega, ?_⟩
      have hx0a₂ : x 0 < x a₂ := hx (by omega) (by omega)
      have hxa₂a₁ : x a₂ < x a₁ := hx ha₂_lt_a₁ ha₁_le_n
      simp only [prevIdx, ↓reduceIte]
      rcases delta_trichotomy_of_lt hx0a₂ hxa₂a₁ with ⟨_, hEq, _⟩ | ⟨hlt, _, _⟩
      · rw [delta_def, delta_def, hEq]
      · omega
    | succ m hm_ge ih =>
      intro hm1_le
      obtain ⟨ih_steps, ih_eq⟩ := ih (by omega)
      let J : Finset ℕ := (Finset.Icc 2 (k - 3)) ∪ {a₂, m, m + 1}
      have ha₂_gt : k - 3 < a₂ := by omega
      have hdisj : Disjoint (Finset.Icc 2 (k - 3)) ({a₂, m, m + 1} : Finset ℕ) := by
        rw [Finset.disjoint_left]
        intro u hu hu'
        have hu_le := (Finset.mem_Icc.mp hu).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
        rcases hu' with rfl | rfl | rfl <;> omega
      have hcard3 : #({a₂, m, m + 1} : Finset ℕ) = 3 :=
        card_triple_of_lt (by omega : a₂ < m) (by omega : m < m + 1)
      have hJ : J ∈ (Finset.Icc 2 n).powersetCard (k - 1) := by
        rw [Finset.mem_powersetCard, Finset.card_union_of_disjoint hdisj, Nat.card_Icc, hcard3]
        refine ⟨fun u hu ↦ ?_, by omega⟩
        rcases Finset.mem_union.mp hu with hu1 | hu2
        · exact Finset.Icc_subset_Icc le_rfl (by omega) hu1
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu2
          rw [Finset.mem_Icc]; rcases hu2 with rfl | rfl | rfl <;> omega
      obtain ⟨hx0J, hxJ1⟩ := hxAux hJ
      set XJ := insert (xAux J) (J.image x)
      have hXJ_card : #XJ = k := card_insert_image_eq_of_le_one hx hJ hxJ1 (by omega)
      have hcolJ := hcol (mem_omegaSet_iff.mpr (Or.inr hJ)) hXJ_card
      have hx0m : x 0 < x m := hx (by omega) (by omega)
      have hxmm1 : x m < x (m + 1) := hx (by omega) hm1_le
      have hxprev_m : x (prevIdx m) < x m := by
        dsimp only [prevIdx]; split_ifs <;> exact hx (by omega) (by omega)
      have hstep : delta (x m) (x (m + 1)) < delta (x (prevIdx m)) (x m) := by
        by_contra hge
        have hlt_del : delta (x (prevIdx m)) (x m) < delta (x m) (x (m + 1)) :=
          lt_of_le_of_ne (Nat.not_lt.mp hge) (delta_ne_of_lt hxprev_m hxmm1)
        have h0m_lt : delta (x 0) (x m) < delta (x m) (x (m + 1)) := by rwa [ih_eq]
        -- Let `u' := gca (x 0) (x m)` (`= gca (x 0) (x (m + 1))`).
        -- Show `{xAux J, x a₂} ⊆ L(u')` and `{x m, x (m + 1)} ⊆ R(u')` (balanced split).
        have hgca_0_m1 : gca (x 0) (x (m + 1)) = gca (x 0) (x m) ∧
            IsRightDesc (gca (x 0) (x (m + 1))) (leafVertex N (x m)) := by
          rcases delta_trichotomy_of_lt hx0m hxmm1 with ⟨hlt', _, _⟩ | ⟨_, hEq, hRm⟩
          · omega
          · exact ⟨hEq, hRm⟩
        obtain ⟨hL0, hRm1⟩ := isLeftDesc_gca_and_isRightDesc_gca (hx0m.trans hxmm1)
        have hLa₂ : IsLeftDesc (gca (x 0) (x (m + 1))) (leafVertex N (x a₂)) := by
          rw [hgca_0_m1.1]
          by_cases hma₁ : m = a₁
          · subst hma₁
            have hx0a₂ : x 0 < x a₂ := hx (by omega) (by omega)
            have hxa₂a₁ : x a₂ < x a₁ := hx ha₂_lt_a₁ ha₁_le_n
            rcases delta_trichotomy_of_lt hx0a₂ hxa₂a₁ with ⟨_, _, hL⟩ | ⟨hlt', _, _⟩
            · exact hL
            · omega
          · have hx0a₂ : x 0 < x a₂ := hx (by omega) (by omega)
            have hxa₂m : x a₂ < x m := hx (by omega) (by omega)
            rcases delta_trichotomy_of_lt hx0a₂ hxa₂m with ⟨_, _, hL⟩ | ⟨_, hEq0, _⟩
            · exact hL
            · exfalso
              have h1 : delta (x 0) (x m) = delta (x 0) (x a₂) := by
                rw [delta_def, delta_def, hEq0]
              have hm_gt : a₁ < m := by omega
              have hpm : prevIdx m = m - 1 := by simp [prevIdx, hma₁]
              -- Also `delta (x (m - 1)) (x m) < ... < delta (x 0) (x a₂)`!
              have hlt_chain : ∀ s : ℕ, a₁ ≤ s → s ≤ m →
                  delta (x (prevIdx s)) (x s) < delta (x 0) (x a₂) := by
                intro s hs0
                induction s, hs0 using Nat.le_induction with
                | base =>
                  intro _; simp only [prevIdx, ↓reduceIte]; exact hbase
                | succ s hs_ge ihs =>
                  intro hs1
                  have hprev := ihs (by omega)
                  have hst := ih_steps (s + 1) (by omega) hs1
                  have hsub1 : s + 1 - 1 = s := by omega
                  have hp1 : prevIdx (s + 1) = s := by
                    have hne : s + 1 ≠ a₁ := by omega
                    simp [prevIdx, hne]
                  rw [hsub1] at hst; rw [hp1]; omega
              have hbad := hlt_chain m hm_ge le_rfl
              omega
        have hx1a₂ : x 1 < x a₂ := hx (by omega) (by omega)
        have hLJ : IsLeftDesc (gca (x 0) (x (m + 1))) (leafVertex N (xAux J)) :=
          isLeftDesc_of_le hL0 hLa₂ hx0J (hxJ1.trans hx1a₂.le)
        have hlt_J_m1 : xAux J < x (m + 1) :=
          lt_of_le_of_lt hxJ1 (hx (by omega) hm1_le)
        have hgca_J_m1 : gca (xAux J) (x (m + 1)) = gca (x 0) (x (m + 1)) :=
          ((eq_gca_iff_isLeftDesc_and_isRightDesc hlt_J_m1).mpr ⟨hLJ, hRm1⟩).symm
        have hXJ_ne : XJ.Nonempty := ⟨xAux J, Finset.mem_insert_self _ _⟩
        have hJ_mem : xAux J ∈ XJ := Finset.mem_insert_self _ _
        have ha₂_mem : x a₂ ∈ XJ :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem x (Finset.mem_union_right _ (by simp)))
        have hm_mem : x m ∈ XJ :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem x (Finset.mem_union_right _ (by simp)))
        have hm1_mem : x (m + 1) ∈ XJ :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem x (Finset.mem_union_right _ (by simp)))
        have hminXJ : XJ.min' hXJ_ne = xAux J := by
          refine le_antisymm (Finset.min'_le _ _ hJ_mem) (Finset.le_min' _ _ _ fun v hv ↦ ?_)
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact le_rfl
          · rcases Finset.mem_image.mp hv' with ⟨u, hu, rfl⟩
            have hu' := Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hJ).1 hu)
            exact hxJ1.trans (hx (by omega) hu'.2).le
        have hmaxXJ : XJ.max' hXJ_ne = x (m + 1) := by
          refine le_antisymm (Finset.max'_le _ _ _ fun v hv ↦ ?_) (Finset.le_max' _ _ hm1_mem)
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact hlt_J_m1.le
          · rcases Finset.mem_image.mp hv' with ⟨u, hu, rfl⟩
            have hu_le : u ≤ m + 1 := by
              rcases Finset.mem_union.mp hu with hu1 | hu2
              · have := (Finset.mem_Icc.mp hu1).2; omega
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hu2
                rcases hu2 with rfl | rfl | rfl <;> omega
            exact le_of_strictMono_le hx hu_le hm1_le
        have hsetGca : setGca XJ = gca (x 0) (x (m + 1)) := by
          rw [setGca_of_nonempty hXJ_ne, hminXJ, hmaxXJ, hgca_J_m1]
        have hJL_mem : xAux J ∈ leftPart XJ := mem_leftPart_iff.mpr ⟨hJ_mem, hsetGca ▸ hLJ⟩
        have ha₂L_mem : x a₂ ∈ leftPart XJ := mem_leftPart_iff.mpr ⟨ha₂_mem, hsetGca ▸ hLa₂⟩
        have hmR_mem : x m ∈ rightPart XJ := mem_rightPart_iff.mpr ⟨hm_mem, hsetGca ▸ hgca_0_m1.2⟩
        have hm1R_mem : x (m + 1) ∈ rightPart XJ := mem_rightPart_iff.mpr ⟨hm1_mem, hsetGca ▸ hRm1⟩
        have hL2 : 2 ≤ #(leftPart XJ) :=
          two_le_card_of_pair_subset (lt_of_le_of_lt hxJ1 hx1a₂).ne (by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl; exacts [hJL_mem, ha₂L_mem])
        have hR2 : 2 ≤ #(rightPart XJ) :=
          two_le_card_of_pair_subset hxmm1.ne (by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl; exacts [hmR_mem, hm1R_mem])
        have hnLC : ¬ IsLeftComb XJ := fun hL ↦ by
          have := (hL.leftPart_and_rightPart hXJ_ne).2.2.2; omega
        have hnRC : ¬ IsRightComb XJ := fun hR ↦ by
          have := (hR.leftPart_and_rightPart hXJ_ne).2.2.1; omega
        have hBS : IsBalancedSplit XJ :=
          isBalancedSplit_iff.mpr ⟨by omega, hnLC, hnRC, hL2, hR2⟩
        rw [chi4_of_isBalancedSplit hk c ⟨XJ, hXJ_card⟩ hBS] at hcolJ
        exact absurd hcolJ (by decide)
      have h0_eq : delta (x 0) (x (m + 1)) = delta (x (prevIdx (m + 1))) (x (m + 1)) := by
        have hp1 : prevIdx (m + 1) = m := by
          have hne : m + 1 ≠ a₁ := by omega
          simp [prevIdx, hne]
        rw [hp1]
        rcases delta_trichotomy_of_lt hx0m hxmm1 with ⟨_, hEq, _⟩ | ⟨hlt', _, _⟩
        · rw [delta_def, delta_def, hEq]
        · omega
      refine ⟨fun r hr1 hr2 ↦ ?_, h0_eq⟩
      rcases eq_or_lt_of_le hr2 with rfl | hrlt
      · simpa only [Nat.add_sub_cancel] using hstep
      · exact ih_steps r hr1 (by omega)
  obtain ⟨hsteps, _⟩ := hind n ha₁_le_n le_rfl
  set len := n - a₁ + 3
  let g : Fin len → Fin (2 ^ N) := fun i ↦
    if i.1 = 0 then x 0
    else if i.1 = 1 then x a₂
    else x (a₁ + (i.1 - 2))
  have hg : StrictMono g := by
    refine fun a b hab ↦ ?_
    rw [Fin.lt_def] at hab
    dsimp only [g]; split_ifs <;> exact hx (by omega) (by omega)
  have hg_img : Finset.univ.image g =
      ({x 0, x a₂} : Finset (Fin (2 ^ N))) ∪ (Finset.Icc a₁ n).image x := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    constructor
    · rintro ⟨i, rfl⟩
      dsimp only [g]
      by_cases h0 : i.1 = 0
      · simp [h0]
      · by_cases h1 : i.1 = 1
        · simp [h1]
        · simp only [h0, h1, ↓reduceIte]
          exact Or.inr ⟨a₁ + (i.1 - 2), ⟨by omega, by omega⟩, rfl⟩
    · rintro ((rfl | rfl) | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨1, by omega⟩, rfl⟩
      · refine ⟨⟨j - a₁ + 2, by omega⟩, ?_⟩
        have h0 : j - a₁ + 2 ≠ 0 := by omega
        have h1 : j - a₁ + 2 ≠ 1 := by omega
        simp only [g, h0, h1, ↓reduceIte]; congr 1; omega
  rw [← hg_img, isLeftComb_image_iff_of_strictMono hg]
  refine ⟨by omega, fun i hi ↦ ?_⟩
  rcases i with _ | _ | i
  · have h0 : g ⟨0, by omega⟩ = x 0 := rfl
    have h1 : g ⟨1, by omega⟩ = x a₂ := rfl
    have h2 : g ⟨2, hi⟩ = x a₁ := by simp [g]
    rw [h0, h1, h2]; exact hbase
  · have h1 : g ⟨1, by omega⟩ = x a₂ := rfl
    have h2 : g ⟨2, by omega⟩ = x a₁ := by simp [g]
    have h3 : g ⟨3, hi⟩ = x (a₁ + 1) := by simp [g]
    rw [h1, h2, h3]
    have hs := hsteps (a₁ + 1) (by omega) (by omega)
    simpa [prevIdx] using hs
  · have hg1 : g ⟨i + 2, by omega⟩ = x (a₁ + i) := by
      have h0 : i + 2 ≠ 0 := by omega
      have h1 : i + 2 ≠ 1 := by omega
      simp only [g, h0, h1, ↓reduceIte, Nat.add_sub_cancel]
    have hg2 : g ⟨i + 3, by omega⟩ = x (a₁ + i + 1) := by
      have h0 : i + 3 ≠ 0 := by omega
      have h1 : i + 3 ≠ 1 := by omega
      simp only [g, h0, h1, ↓reduceIte]; exact congrArg x (by omega)
    have hg3 : g ⟨i + 4, hi⟩ = x (a₁ + i + 2) := by
      have h0 : i + 4 ≠ 0 := by omega
      have h1 : i + 4 ≠ 1 := by omega
      simp only [g, h0, h1, ↓reduceIte]; exact congrArg x (by omega)
    rw [hg1, hg2, hg3]
    have hs := hsteps (a₁ + i + 2) (by omega) (by omega)
    have hne : a₁ + i + 1 ≠ a₁ := by omega
    have he1 : a₁ + i + 2 - 1 = a₁ + i + 1 := by omega
    rw [he1] at hs
    simpa [prevIdx, hne, show a₁ + i + 1 - 1 = a₁ + i by omega] using hs

/-- Under the hypotheses of `claim_caseII12_leftComb` with `2 * k * k ≤ n`, the projection
coloring $c : [N]^{(k-1)} \to \mathbb{Z}_4$ admits a $(k - 1)$-uniformly monochromatic subset $S$
in color $2$ of cardinality $n - a_{k-1} + 1$. -/
theorem claim_caseII12_clique {N k n : ℕ} {I : Finset ℕ}
    (hk : 4 ≤ k) (hI : IsSeparatedSet n k I) (hnk : 2 * k * k ≤ n)
    {c : {e : Finset (Fin N) // #e = k - 1} → ZMod 4}
    {x : ℕ → Fin (2 ^ N)} (hx : ∀ ⦃i j : ℕ⦄, i < j → j ≤ n → x i < x j)
    {xAux : Finset ℕ → Fin (2 ^ N)}
    (hxAux : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 n).powersetCard (k - 1) →
      x 0 ≤ xAux J ∧ xAux J ≤ x 1)
    (hcol : ∀ ⦃J : Finset ℕ⦄, J ∈ omegaSet k n I →
      ∀ (he : #(insert (xAux J) (J.image x)) = k),
        chi4 hk c ⟨insert (xAux J) (J.image x), he⟩ = 1)
    (hXI : IsSplit (k - 1) 1 (insert (x 0) (I.image x)) ∨
      IsLeftComb (insert (x 0) (I.image x))) :
    ∃ S : Finset (Fin N), #S = n - sepSeq I n (k - 1) + 1 ∧
      Finset.IsUniformMono (k - 1) c 2 S := by
  set a₂ := sepSeq I n (k - 2)
  set a₁ := sepSeq I n (k - 1)
  have ha₂_ge2 : 2 ≤ a₂ := hI.two_le_sepSeq (by omega) (by omega)
  have ha₂_lt_a₁ : a₂ < a₁ := hI.sepSeq_strictMono (by omega) le_rfl
  have ha₁_le_n : a₁ ≤ n := hI.sepSeq_le (by omega)
  have hgap : k ≤ n - a₁ := by
    have h1 := hI.nat_gap (by omega : 2 ≤ k - 1) le_rfl
    rw [show k - 1 + 1 = k by omega, hI.sepSeq_last] at h1
    have hdiv : k ≤ n / (2 * k) := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    omega
  set ℓ := n - a₁ + 2
  have hkℓ : k ≤ ℓ := by omega
  let fIdx : ℕ → ℕ := fun i ↦ if i = 0 then 0 else if i = 1 then a₂ else a₁ + (i - 2)
  let y : ℕ → Fin (2 ^ N) := fun i ↦ x (fIdx i)
  have hy_mono : ∀ ⦃i j : ℕ⦄, i < j → j ≤ ℓ → y i < y j := by
    intro i j hij hj; dsimp only [y, fIdx]; split_ifs <;> exact hx (by omega) (by omega)
  have hLC_all := claim_caseII12_leftComb hk hI hx hxAux hcol hXI
  have hY_eq : (Finset.Iic ℓ).image y =
      ({x 0, x a₂} : Finset (Fin (2 ^ N))) ∪ (Finset.Icc a₁ n).image x := by
    ext v
    simp only [Finset.mem_image, Finset.mem_Iic, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_Icc]
    constructor
    · rintro ⟨i, hi, rfl⟩
      dsimp only [y, fIdx]
      by_cases h0 : i = 0
      · simp [h0]
      · by_cases h1 : i = 1
        · simp [h1]
        · simp only [h0, h1, ↓reduceIte]
          exact Or.inr ⟨a₁ + (i - 2), ⟨by omega, by omega⟩, rfl⟩
    · rintro ((rfl | rfl) | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
      · exact ⟨0, by omega, by simp [y, fIdx]⟩
      · exact ⟨1, by omega, by simp [y, fIdx]⟩
      · refine ⟨j - a₁ + 2, by omega, ?_⟩
        have h0 : j - a₁ + 2 ≠ 0 := by omega
        have h1 : j - a₁ + 2 ≠ 1 := by omega
        simp only [y, fIdx, h0, h1, ↓reduceIte]; congr 1; omega
  have hY_LC : IsLeftComb ((Finset.Iic ℓ).image y) := hY_eq ▸ hLC_all
  have hf_map : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 ℓ).powersetCard (k - 1) →
      J.image fIdx ∈ (Finset.Icc 2 n).powersetCard (k - 1) := by
    intro J hJ
    obtain ⟨hJsub, hJcard⟩ := Finset.mem_powersetCard.mp hJ
    refine mem_powersetCard_Icc_two_of_injOn ?_ ?_ ?_ hJcard
    · intro i hi; have hi' := Finset.mem_Icc.mp (hJsub hi)
      dsimp only [fIdx]; split_ifs <;> omega
    · intro i hi; have hi' := Finset.mem_Icc.mp (hJsub hi)
      dsimp only [fIdx]; split_ifs <;> omega
    · intro i hi j hj hEq
      have hi' := Finset.mem_Icc.mp (hJsub hi)
      have hj' := Finset.mem_Icc.mp (hJsub hj)
      dsimp only [fIdx] at hEq; split_ifs at hEq <;> omega
  let yAux : Finset ℕ → Fin (2 ^ N) := fun J ↦ xAux (J.image fIdx)
  have hyAux_bounds : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 ℓ).powersetCard (k - 1) →
      y 0 ≤ yAux J ∧ yAux J ≤ y 1 := by
    intro J hJ
    obtain ⟨h0J, hJ1⟩ := hxAux (hf_map hJ)
    exact ⟨h0J, hJ1.trans (hx (by omega : 1 < a₂) (by omega)).le⟩
  have hcol_proj : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 ℓ).powersetCard (k - 1) →
      ∀ (he : #(insert (yAux J) (J.image y)) = k),
        chi4 hk c ⟨insert (yAux J) (J.image y), he⟩ = 1 := by
    intro J hJ he
    have himg : J.image y = (J.image fIdx).image x := by rw [Finset.image_image]; rfl
    have he' : #(insert (xAux (J.image fIdx)) ((J.image fIdx).image x)) = k := by rwa [← himg]
    have h1 := hcol (mem_omegaSet_iff.mpr (Or.inr (hf_map hJ))) he'
    convert h1 using 2; exact Subtype.ext (by simp [yAux, himg])
  obtain ⟨hcardP, hmonoP⟩ := prop_leftComb_chi4 hk hkℓ c hy_mono hY_LC hyAux_bounds hcol_proj
  have h31 : (3 - 1 : ZMod 4) = 2 := by decide
  rw [h31] at hmonoP
  exact ⟨projFinSet (((Finset.Iic ℓ).image y).erase (y 0)), by omega, hmonoP⟩

/-! ### 2. Proposition 2.10: Stepping-Up Induction Step (`\label{prop: inductionstep}`) -/

private lemma zmod_four_mem_zero_one_or_two_three (β : ZMod 4) :
    (β = 0 ∨ β = 1) ∨ (β = 2 ∨ β = 3) := by
  fin_cases β
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma prop_inductionStep_core {N k n : ℕ} (hk : 4 ≤ k) (hn : 32 * k * k ≤ n)
    {I I' : Finset ℕ} (hI : IsSeparatedSet n k I)
    (hI' : IsSeparatedSet (n / (8 * k)) (k - 1) I')
    (c : {e : Finset (Fin N) // #e = k - 1} → ZMod 4)
    (hc01 : ∀ F' ∈ FFamily.{u} (k - 1) (n / (8 * k)) I', ∀ α : ZMod 4,
      (α = 0 ∨ α = 1) → ¬ ContainsMonoOrdCopy F' c α)
    (hc23 : ∀ F' ∈ revFFamily.{u} (k - 1) (n / (8 * k)) I', ∀ α : ZMod 4,
      (α = 2 ∨ α = 3) → ¬ ContainsMonoOrdCopy F' c α) :
    (∀ F ∈ FFamily.{u} k n I, ∀ α : ZMod 4,
      (α = 0 ∨ α = 1) → ¬ ContainsMonoOrdCopy F (chi4 hk c) α) ∧
    (∀ F ∈ revFFamily.{u} k n I, ∀ α : ZMod 4,
      (α = 2 ∨ α = 3) → ¬ ContainsMonoOrdCopy F (chi4 hk c) α) := by
  set t := n / (8 * k)
  have hnk : 2 * k * k ≤ n := by nlinarith
  have htk : k ≤ t := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have ht_gap4 : 4 * t ≤ n / (2 * k) := by
    have hmul : 8 * k * t ≤ n := Nat.mul_div_le n (8 * k)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have ht_gap1 : t + 1 ≤ n / (2 * k) := by omega
  have ht_gapR : (t : ℝ) + 1 ≤ (n : ℝ) / (2 * k) := by
    have hdiv : ((n / (2 * k) : ℕ) : ℝ) ≤ (n : ℝ) / (2 * k) := by
      have hmul : (n / (2 * k) : ℕ) * (2 * k) ≤ n := Nat.div_mul_le_self n (2 * k)
      have hpos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
      rw [le_div_iff₀ hpos]
      exact_mod_cast hmul
    have hnat : ((t + 1 : ℕ) : ℝ) ≤ ((n / (2 * k) : ℕ) : ℝ) := by exact_mod_cast ht_gap1
    push_cast at hnat; linarith
  -- Any monochromatic `(k - 1)`-clique of size `≥ t + 1` contradicts `hc01` or `hc23`:
  have hnoClique : ∀ (β : ZMod 4) (S : Finset (Fin N)),
      t + 1 ≤ #S → ¬ Finset.IsUniformMono (k - 1) c β S := by
    intro β S hScard hmono
    obtain ⟨hF₁0, hF₂0⟩ := exists_monoOrdCopy_FFamily_and_revFFamily_of_isUniformMono
      (by omega : 1 ≤ k - 1) (by simpa using hI'.mem_powersetCard) hScard hmono
    obtain ⟨F₁, hF₁, hc₁⟩ := exists_mem_FFamily_containsMonoOrdCopy_ulift.{u} hF₁0
    obtain ⟨F₂, hF₂, hc₂⟩ := exists_mem_revFFamily_containsMonoOrdCopy_ulift.{u} hF₂0
    rcases zmod_four_mem_zero_one_or_two_three β with h01 | h23
    · exact hc01 F₁ hF₁ β h01 hc₁
    · exact hc23 F₂ hF₂ β h23 hc₂
  -- Part (a): no monochromatic copy of `F ∈ FFamily.{u} k n I` in colors `{0, 1}`
  have hpartA : ∀ F ∈ FFamily.{u} k n I, ∀ α : ZMod 4,
      (α = 0 ∨ α = 1) → ¬ ContainsMonoOrdCopy F (chi4 hk c) α := by
    intro F hF α hα01 hcopy
    classical
    rcases mem_FFamily_iff.mp hF with ⟨x₀, xAux₀, hxMono, hxI₀, hxAux₀, _, hedges⟩
    rcases containsMonoOrdCopy_iff.mp hcopy with ⟨f, hf⟩
    rw [isMonoOrdCopy_iff] at hf
    let x : ℕ → Fin (2 ^ N) := fun i ↦ f (x₀ i)
    let xAux : Finset ℕ → Fin (2 ^ N) := fun J ↦ f (xAux₀ J)
    have hx : ∀ ⦃i j : ℕ⦄, i < j → j ≤ n → x i < x j := fun _ _ hij hj ↦
      f.strictMono (hxMono hij hj)
    have hxI : xAux I = x 0 := congrArg f hxI₀
    have hxAux : ∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 n).powersetCard (k - 1) →
        x 0 ≤ xAux J ∧ xAux J ≤ x 1 := fun _ hJ ↦
      ⟨f.monotone (hxAux₀ hJ).1, f.monotone (hxAux₀ hJ).2⟩
    have hcol : ∀ ⦃J : Finset ℕ⦄, J ∈ omegaSet k n I →
        ∀ (he : #(insert (xAux J) (J.image x)) = k),
          chi4 hk c ⟨insert (xAux J) (J.image x), he⟩ = α := by
      intro J hJ he
      let eF : Finset F.V := insert (xAux₀ J) (J.image x₀)
      have heF_mem : eF ∈ F.edges := by
        rw [hedges]; exact Finset.mem_image_of_mem _ hJ
      have hmap : insert (xAux J) (J.image x) = eF.map f.toEmbedding := by
        rw [Finset.map_insert, Finset.map_eq_image, Finset.image_image]; rfl
      exact (congrArg (chi4 hk c) (Subtype.ext hmap)).trans (hf eF heF_mem)
    set XI := insert (x 0) (I.image x)
    have hXI_card : #XI = k := card_insert_zero_image_of_isSeparatedSet hI hx
    have hcol_XI : chi4 hk c ⟨XI, hXI_card⟩ = α := by
      have h1 := hcol (self_mem_omegaSet k n I) (by rwa [hxI])
      exact (congrArg (chi4 hk c) (Subtype.ext (by simp [XI, hxI]))).trans h1
    rcases hα01 with rfl | rfl
    · -- Case I (`α = 0`):
      rcases shape_classification_of_card_eq hk hXI_card with hL | hR | hB | hS1 | hS2
      · -- Case I.3: `XI` is a left comb
        rcases claim_caseI3_proj.{u} hk hI hI' htk ht_gap4 hx hxAux hcol hL with
          ⟨F', hF', hc'⟩ | ⟨β, S, hScard, hSmono⟩
        · exact hc01 F' hF' 0 (Or.inl rfl) hc'
        · exact hnoClique β S (by omega) hSmono
      · -- Case I.2: `XI` is a right comb
        obtain ⟨F', hF', hc'⟩ := claim_caseI2_proj_separated.{u} hk hI hI' ht_gapR hnk
          (Or.inl rfl) hx hxI hxAux hcol hR
        exact hc01 F' hF' 0 (Or.inl rfl) hc'
      · -- Case I.1: `XI` is a balanced split
        obtain ⟨F', hF', hc'⟩ := claim_caseI1_proj.{u} hk hI hI' ht_gap1 hnk hx hxAux hcol hB
        exact hc01 F' hF' 0 (Or.inl rfl) hc'
      · -- Impossible: `(k - 1, 1)`-split gives color `1 ≠ 0`
        rw [chi4_of_isSplit_sub_one_one hk c ⟨XI, hXI_card⟩ hS1] at hcol_XI
        exact absurd hcol_XI (by decide)
      · -- Impossible: `(1, k - 1)`-split gives color `2 ≠ 0`
        rw [chi4_of_isSplit_one_sub_one hk c ⟨XI, hXI_card⟩ hS2] at hcol_XI
        exact absurd hcol_XI (by decide)
    · -- Case II (`α = 1`):
      rcases shape_classification_of_card_eq hk hXI_card with hL | hR | hB | hS1 | hS2
      · -- Case II.2: `XI` is a left comb
        obtain ⟨S, hScard, hSmono⟩ :=
          claim_caseII12_clique hk hI hnk hx hxAux hcol (Or.inr hL)
        have hgap : n / (2 * k) ≤ n - sepSeq I n (k - 1) := by
          have h1 := hI.nat_gap (by omega : 2 ≤ k - 1) le_rfl
          rwa [show k - 1 + 1 = k by omega, hI.sepSeq_last] at h1
        exact hnoClique 2 S (by omega) hSmono
      · -- Case II.3: `XI` is a right comb
        obtain ⟨F', hF', hc'⟩ := claim_caseI2_proj_separated.{u} hk hI hI' ht_gapR hnk
          (Or.inr rfl) hx hxI hxAux hcol hR
        exact hc01 F' hF' 1 (Or.inr rfl) hc'
      · -- Impossible: balanced split gives color `0 ≠ 1`
        rw [chi4_of_isBalancedSplit hk c ⟨XI, hXI_card⟩ hB] at hcol_XI
        exact absurd hcol_XI (by decide)
      · -- Case II.1: `XI` is a `(k - 1, 1)`-split
        obtain ⟨S, hScard, hSmono⟩ :=
          claim_caseII12_clique hk hI hnk hx hxAux hcol (Or.inl hS1)
        have hgap : n / (2 * k) ≤ n - sepSeq I n (k - 1) := by
          have h1 := hI.nat_gap (by omega : 2 ≤ k - 1) le_rfl
          rwa [show k - 1 + 1 = k by omega, hI.sepSeq_last] at h1
        exact hnoClique 2 S (by omega) hSmono
      · -- Impossible: `(1, k - 1)`-split gives color `2 ≠ 1`
        rw [chi4_of_isSplit_one_sub_one hk c ⟨XI, hXI_card⟩ hS2] at hcol_XI
        exact absurd hcol_XI (by decide)
  -- Part (b): deduce colors `{2, 3}` on `revFFamily` from Part (a) via leaf reversal
  refine ⟨hpartA, fun F hF α hα23 hcopy ↦ ?_⟩
  have hFrev : F.rev ∈ FFamily.{u} k n I := mem_revFFamily_iff.mp hF
  rcases hα23 with rfl | rfl
  · exact hpartA F.rev hFrev 1 (Or.inr rfl) (hcopy.rev_of_chi4_eq_two hk)
  · exact hpartA F.rev hFrev 0 (Or.inl rfl) (hcopy.rev_of_chi4_eq_three hk)

/-- Stepping-up induction step for $k \ge 4$: there exists $n_k$ such that for all
$N \ge n \ge n_k$, with $t := n / (8k)$, for any $(n, k)$-separated set $I \in [n]^{(k-1)}$ and
$(t, k - 1)$-separated set $I' \in [t]^{(k-2)}$, if $c : [N]^{(k-1)} \to \mathbb{Z}_4$ avoids
$\mathcal{F}_{I'}^{(k-1)}(t)$ in colors $\{0, 1\}$ and $\mathrm{rev}\,\mathcal{F}_{I'}^{(k-1)}(t)$
in colors $\{2, 3\}$, then `chi4 hk c` avoids $\mathcal{F}_I^{(k)}(n)$ in colors $\{0, 1\}$ and
$\mathrm{rev}\,\mathcal{F}_I^{(k)}(n)$ in colors $\{2, 3\}$. -/
theorem prop_inductionStep (k : ℕ) (hk : 4 ≤ k) :
    ∃ n_k : ℕ, ∀ ⦃n N : ℕ⦄, n_k ≤ n → n ≤ N →
      ∀ ⦃I I' : Finset ℕ⦄,
        IsSeparatedSet n k I → IsSeparatedSet (n / (8 * k)) (k - 1) I' →
      ∀ (c : {e : Finset (Fin N) // #e = k - 1} → ZMod 4),
        (∀ F' ∈ FFamily.{u} (k - 1) (n / (8 * k)) I', ∀ α : ZMod 4,
          (α = 0 ∨ α = 1) → ¬ ContainsMonoOrdCopy F' c α) →
        (∀ F' ∈ revFFamily.{u} (k - 1) (n / (8 * k)) I', ∀ α : ZMod 4,
          (α = 2 ∨ α = 3) → ¬ ContainsMonoOrdCopy F' c α) →
        (∀ F ∈ FFamily.{u} k n I, ∀ α : ZMod 4,
          (α = 0 ∨ α = 1) → ¬ ContainsMonoOrdCopy F (chi4 hk c) α) ∧
        (∀ F ∈ revFFamily.{u} k n I, ∀ α : ZMod 4,
          (α = 2 ∨ α = 3) → ¬ ContainsMonoOrdCopy F (chi4 hk c) α) :=
  ⟨32 * k * k, fun _ _ hn _ _ _ hI hI' c hc01 hc23 ↦
    prop_inductionStep_core hk hn hI hI' c hc01 hc23⟩

/-! ### 3. Inductive Hypothesis `(\star)`, Uniform 4-Coloring, and Theorem 2.3 -/

private lemma sq_le_two_pow_of_four_le {m : ℕ} (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm4 ih =>
    have h2m : 2 * m + 1 ≤ m ^ 2 := by nlinarith
    calc (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
      _ ≤ 2 ^ m + 2 ^ m := by omega
      _ = 2 ^ (m + 1) := by ring

private lemma ceil_rpow_half_le_div {n : ℕ} (hn : 16 ≤ n) :
    ⌈(n : ℝ) ^ ((1 : ℝ) / 2)⌉₊ ≤ (n - 1) / 2 := by
  set d := (n - 1) / 2
  have hn_le_sq : n ≤ d ^ 2 := by
    have hd1 : n ≤ 2 * d + 2 := by omega
    have hd7 : 7 ≤ d := by omega
    nlinarith
  have hrpow : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (d : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg d, by exact_mod_cast hn_le_sq⟩
  exact Nat.ceil_le.mpr hrpow

private lemma le_two_pow_ceil_rpow_half {n : ℕ} (hn : 16 ≤ n) :
    n ≤ 2 ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 2)⌉₊ := by
  set m := ⌈(n : ℝ) ^ ((1 : ℝ) / 2)⌉₊
  have hm_rpow : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (m : ℝ) := Nat.le_ceil _
  rw [← Real.sqrt_eq_rpow] at hm_rpow
  have hn_le_m2 : n ≤ m ^ 2 := by
    have hsq : (n : ℝ) ≤ (m : ℝ) ^ 2 := by
      have h := mul_self_le_mul_self (Real.sqrt_nonneg (n : ℝ)) hm_rpow
      rwa [Real.mul_self_sqrt (Nat.cast_nonneg n), ← sq] at h
    exact_mod_cast hsq
  have hm4 : 4 ≤ m := by nlinarith
  exact hn_le_m2.trans (sq_le_two_pow_of_four_le hm4)

/-- Color-split stepping-up lower bound: for every $k \ge 3$, there exist $b_k > 0$ and
$n_0 \ge 2k$ such that for every $n \ge n_0$ and every $(n, k)$-separated set $I \in [n]^{(k-1)}$,
there exists a 4-coloring $c : [\lceil t_{k-1}(n^{b_k}) \rceil]^{(k)} \to \mathbb{Z}_4$ avoiding
$\mathcal{F}_I^{(k)}(n)$ in colors $\{0, 1\}$ and $\mathrm{rev}\,\mathcal{F}_I^{(k)}(n)$ in colors
$\{2, 3\}$. -/
theorem steppingUp_inductive_star (k : ℕ) (hk : 3 ≤ k) :
    ∃ (b_k : ℝ) (n₀ : ℕ), 0 < b_k ∧ 2 * k ≤ n₀ ∧
      ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ ⦃I : Finset ℕ⦄, IsSeparatedSet n k I →
        ∃ c : {e : Finset (Fin ⌈towerReal (k - 1) ((n : ℝ) ^ b_k)⌉₊) // #e = k} → ZMod 4,
          (∀ F₁ ∈ FFamily.{u} k n I, ∀ α : ZMod 4,
            (α = 0 ∨ α = 1) → ¬ ContainsMonoOrdCopy F₁ c α) ∧
          (∀ F₂ ∈ revFFamily.{u} k n I, ∀ α : ZMod 4,
            (α = 2 ∨ α = 3) → ¬ ContainsMonoOrdCopy F₂ c α) := by
  induction k, hk using Nat.le_induction with
  | base =>
    -- Base case `k = 3`: Erdős diagonal Ramsey lower bound + Proposition 2.8 (`prop_baseCase`)
    refine ⟨(1 : ℝ) / 2, 16, by norm_num, by omega, fun n hn I hI ↦ ?_⟩
    have hI_eq : I = {1, 2} := (isSeparatedSet_three_iff (by omega)).mp hI
    subst hI_eq
    set m := ⌈(n : ℝ) ^ ((1 : ℝ) / 2)⌉₊
    set N := 2 ^ m
    have hm_le : m ≤ (n - 1) / 2 := ceil_rpow_half_le_div hn
    have hn_le_N : n ≤ N := le_two_pow_ceil_rpow_half hn
    have hN_lt_R : N < SimpleGraph.cliqueRamsey (n - 1) (n - 1) := by
      have hpow : N ≤ 2 ^ ((n - 1) / 2) := Nat.pow_le_pow_right (by omega) hm_le
      exact lt_of_le_of_lt hpow (SimpleGraph.two_pow_div_two_lt_cliqueRamsey (by omega))
    have hnotRamsey : ¬ Finset.IsHypergraphRamsey₂ 2 (Fin N) (n - 1) (n - 1) := by
      rw [Finset.isHypergraphRamsey₂_two_iff_isEdgeRamsey₂_top]
      exact SimpleGraph.lt_cliqueRamsey_iff.mp hN_lt_R
    rw [Finset.isHypergraphRamsey₂_iff] at hnotRamsey
    push Not at hnotRamsey
    obtain ⟨c₀, hc₀⟩ := hnotRamsey
    have hnoClique : ∀ (β : Fin 2) (S : Finset (Fin N)),
        #S = n - 1 → ¬ Finset.IsUniformMono 2 c₀ β S := by
      intro β S hScard hmono
      fin_cases β
      · exact hc₀.1 S hScard hmono
      · exact hc₀.2 S hScard hmono
    obtain ⟨hA, hB⟩ := prop_baseCase.{u} (t := n - 1) (by omega) (by omega) hn_le_N hnoClique
    have hceil_le : ⌈towerReal (3 - 1) ((n : ℝ) ^ ((1 : ℝ) / 2))⌉₊ ≤ 2 ^ N := by
      refine Nat.ceil_le.mpr ?_
      rw [show 3 - 1 = 2 by decide, towerReal_succ, towerReal_succ, towerReal_zero]
      have h1 : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (m : ℝ) := Nat.le_ceil _
      have h2 : (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 2)) ≤ (N : ℝ) := by
        calc (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 2))
            ≤ (2 : ℝ) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
          _ = ((2 ^ m : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
      calc (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 2)))
          ≤ (2 : ℝ) ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
        _ = ((2 ^ N : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    let cRestr :
        {e : Finset (Fin ⌈towerReal (3 - 1) ((n : ℝ) ^ ((1 : ℝ) / 2))⌉₊) // #e = 3} → ZMod 4 :=
      fun e ↦ chi3 c₀ ⟨e.1.map (Fin.castLEOrderEmb hceil_le).toEmbedding,
        (Finset.card_map _).trans e.2⟩
    exact ⟨cRestr,
      fun F₁ hF₁ α hα hcopy ↦ hA F₁ hF₁ α hα (hcopy.of_castLE hceil_le),
      fun F₂ hF₂ α hα hcopy ↦ hB F₂ hF₂ α hα (hcopy.of_castLE hceil_le)⟩
  | succ k hk_ge ih =>
    -- Inductive step `k → k + 1` (`k + 1 ≥ 4`) using `prop_inductionStep_core`
    obtain ⟨b', n₀', hb'_pos, hn₀'_ge, ih_col⟩ := ih
    have hK4 : 4 ≤ k + 1 := by omega
    have h2K_le : 2 * (k + 1) ≤ 128 * (k + 1) * (k + 1) := by
      calc 2 * (k + 1) ≤ 128 * (k + 1) * 1 := by omega
        _ ≤ 128 * (k + 1) * (k + 1) := Nat.mul_le_mul_left _ (by omega)
    have hn₀_ge2K : 2 * (k + 1) ≤ max (8 * (k + 1) * n₀') (128 * (k + 1) * (k + 1)) :=
      h2K_le.trans (le_max_right _ _)
    refine ⟨b' / 2, max (8 * (k + 1) * n₀') (128 * (k + 1) * (k + 1)),
      by linarith, hn₀_ge2K, fun n hn I hI ↦ ?_⟩
    have hn_left : 8 * (k + 1) * n₀' ≤ n := le_trans (le_max_left _ _) hn
    have hn_right : 128 * (k + 1) * (k + 1) ≤ n := le_trans (le_max_right _ _) hn
    have hn_32 : 32 * (k + 1) * (k + 1) ≤ n :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) hn_right
    set t := n / (8 * (k + 1))
    have ht_ge_n₀' : n₀' ≤ t :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hn_left)
    have ht_ge_16K : 16 * (k + 1) ≤ t :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by
        calc 16 * (k + 1) * (8 * (k + 1)) = 128 * (k + 1) * (k + 1) := by ring
          _ ≤ n := hn_right)
    obtain ⟨I', hI'⟩ := exists_isSeparatedSet hk_ge (hn₀'_ge.trans ht_ge_n₀')
    obtain ⟨c', hc'01, hc'23⟩ := ih_col ht_ge_n₀' hI'
    obtain ⟨hA, hB⟩ := prop_inductionStep_core.{u} hK4 hn_32 hI hI' c' hc'01 hc'23
    let N' := ⌈towerReal (k - 1) ((t : ℝ) ^ b')⌉₊
    -- Check `⌈towerReal k ((n : ℝ) ^ (b' / 2))⌉₊ ≤ 2 ^ N'`:
    have hn_le_t2 : n ≤ t ^ 2 := by
      have hmod : n < 8 * (k + 1) * (t + 1) := Nat.lt_mul_div_succ n (by omega)
      nlinarith
    have hrpow_le : (n : ℝ) ^ (b' / 2) ≤ (t : ℝ) ^ b' := by
      have hsqrt : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (t : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg t, by exact_mod_cast hn_le_t2⟩
      have hmul : (n : ℝ) ^ (b' / 2) = ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ b' := by
        rw [← Real.rpow_mul (Nat.cast_nonneg n)]
        congr 1; ring
      rw [hmul]
      exact Real.rpow_le_rpow (by positivity) hsqrt hb'_pos.le
    have hceil_le : ⌈towerReal k ((n : ℝ) ^ (b' / 2))⌉₊ ≤ 2 ^ N' := by
      refine Nat.ceil_le.mpr ?_
      have hsub : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hsub, towerReal_succ]
      have h1 : towerReal (k - 1) ((n : ℝ) ^ (b' / 2)) ≤ (N' : ℝ) :=
        (towerReal_mono (k - 1) hrpow_le).trans (Nat.le_ceil _)
      calc (2 : ℝ) ^ towerReal (k - 1) ((n : ℝ) ^ (b' / 2))
          ≤ (2 : ℝ) ^ (N' : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        _ = ((2 ^ N' : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    let cRestr :
        {e : Finset (Fin ⌈towerReal k ((n : ℝ) ^ (b' / 2))⌉₊) // #e = k + 1} → ZMod 4 :=
      fun e ↦ chi4 hK4 c' ⟨e.1.map (Fin.castLEOrderEmb hceil_le).toEmbedding,
        (Finset.card_map _).trans e.2⟩
    exact ⟨cRestr,
      fun F₁ hF₁ α hα hcopy ↦ hA F₁ hF₁ α hα (hcopy.of_castLE hceil_le),
      fun F₂ hF₂ α hα hcopy ↦ hB F₂ hF₂ α hα (hcopy.of_castLE hceil_le)⟩

/-- Uniform 4-coloring form of the stepping-up lower bound: for every $k \ge 3$, there exist
$b_k > 0$ and $n_0$ such that for every $n \ge n_0$, there exists $I \in [n]^{(k-1)}$ with
$1 \in I$ and a 4-coloring $\chi : [\lfloor t_{k-1}(n^{b_k}) \rfloor]^{(k)} \to \mathrm{Fin}\,4$
such that no color class $i$ simultaneously contains both a member of $\mathcal{F}_I^{(k)}(n)$ and
a member of $\mathrm{rev}\,\mathcal{F}_I^{(k)}(n)$. -/
theorem exists_four_coloring_avoiding_FFamily_and_revFFamily (k : ℕ) (hk : 3 ≤ k) :
    ∃ (b_k : ℝ) (n₀ : ℕ), 0 < b_k ∧
      ∀ ⦃n : ℕ⦄, n₀ ≤ n →
        ∃ I ∈ (Finset.Icc 1 n).powersetCard (k - 1), 1 ∈ I ∧
          ∃ χ : {e : Finset (Fin ⌊towerReal (k - 1) ((n : ℝ) ^ b_k)⌋₊) // #e = k} → Fin 4,
            ∀ i : Fin 4,
              ¬ ((∃ F₁ ∈ FFamily.{u} k n I, ContainsMonoOrdCopy F₁ χ i) ∧
                 (∃ F₂ ∈ revFFamily.{u} k n I, ContainsMonoOrdCopy F₂ χ i)) := by
  obtain ⟨b_k, n₀, hb_pos, hn₀_ge, hstar⟩ := steppingUp_inductive_star.{u} k hk
  refine ⟨b_k, n₀, hb_pos, fun n hn ↦ ?_⟩
  obtain ⟨I, hI⟩ := exists_isSeparatedSet hk (hn₀_ge.trans hn)
  obtain ⟨c, hc01, hc23⟩ := hstar hn hI
  let x := towerReal (k - 1) ((n : ℝ) ^ b_k)
  have hfl_le : ⌊x⌋₊ ≤ ⌈x⌉₊ := Nat.floor_le_ceil x
  let cRestr : {e : Finset (Fin ⌊x⌋₊) // #e = k} → ZMod 4 :=
    fun e ↦ c ⟨e.1.map (Fin.castLEOrderEmb hfl_le).toEmbedding, (Finset.card_map _).trans e.2⟩
  let toFin4 : ZMod 4 → Fin 4 := fun z ↦ ⟨z.val, z.val_lt⟩
  let χ : {e : Finset (Fin ⌊x⌋₊) // #e = k} → Fin 4 := fun e ↦ toFin4 (cRestr e)
  have htoFin4_inj : Function.Injective toFin4 := by
    intro a b hab
    have hv : a.val = b.val := congrArg Fin.val hab
    fin_cases a <;> fin_cases b <;> first | rfl | cases hv
  refine ⟨I, hI.mem_powersetCard, hI.one_mem, χ, fun i ⟨⟨F₁, hF₁, hcopy₁⟩, ⟨F₂, hF₂, hcopy₂⟩⟩ ↦ ?_⟩
  let α : ZMod 4 := (i.val : ZMod 4)
  have hα_eq : toFin4 α = i := by
    fin_cases i <;> decide
  have hlift₁ : ContainsMonoOrdCopy F₁ c α := by
    rcases containsMonoOrdCopy_iff.mp hcopy₁ with ⟨f, hf⟩
    rw [isMonoOrdCopy_iff] at hf
    have hcR : ContainsMonoOrdCopy F₁ cRestr α :=
      containsMonoOrdCopy_iff.mpr ⟨f, isMonoOrdCopy_iff.mpr fun e he ↦
        htoFin4_inj ((hf e he).trans hα_eq.symm)⟩
    exact hcR.of_castLE hfl_le
  have hlift₂ : ContainsMonoOrdCopy F₂ c α := by
    rcases containsMonoOrdCopy_iff.mp hcopy₂ with ⟨f, hf⟩
    rw [isMonoOrdCopy_iff] at hf
    have hcR : ContainsMonoOrdCopy F₂ cRestr α :=
      containsMonoOrdCopy_iff.mpr ⟨f, isMonoOrdCopy_iff.mpr fun e he ↦
        htoFin4_inj ((hf e he).trans hα_eq.symm)⟩
    exact hcR.of_castLE hfl_le
  rcases zmod_four_mem_zero_one_or_two_three α with h01 | h23
  · exact hc01 F₁ hF₁ α h01 hlift₁
  · exact hc23 F₂ hF₂ α h23 hlift₂

/-- Stepping-up Ramsey lower bound for ordered hypergraphs in $\mathcal{F}_I^*(n, k)$: for every
$k \ge 3$, there exist $b_k > 0$ and $n_0 \in \mathbb{N}$ such that for every $n \ge n_0$, there
exists $I \in [n]^{(k-1)}$ with $1 \in I$ such that for every $(F, <) \in \mathcal{F}_I^*(n, k)$,
$[\lfloor t_{k-1}(n^{b_k}) \rfloor] \not\longrightarrow (F, <)_4^k$. -/
theorem thm_steppingUp (k : ℕ) (hk : 3 ≤ k) :
    ∃ (b_k : ℝ) (n₀ : ℕ), 0 < b_k ∧
      ∀ ⦃n : ℕ⦄, n₀ ≤ n →
        ∃ I ∈ (Finset.Icc 1 n).powersetCard (k - 1), 1 ∈ I ∧
          ∀ F ∈ FStar.{u} k n I,
            ¬ ArrowsOrd ⌊towerReal (k - 1) ((n : ℝ) ^ b_k)⌋₊ F 4 := by
  obtain ⟨b_k, n₀, hb_pos, hχ⟩ := exists_four_coloring_avoiding_FFamily_and_revFFamily.{u} k hk
  refine ⟨b_k, n₀, hb_pos, fun n hn ↦ ?_⟩
  obtain ⟨I, hI, h1I, χ, hnoBoth⟩ := hχ hn
  refine ⟨I, hI, h1I, fun F hF hArr ↦ ?_⟩
  rcases mem_FStar_iff.mp hF with ⟨⟨F₁, hF₁, hemb₁⟩, ⟨F₂, hF₂, hemb₂⟩⟩
  obtain ⟨i, hcopy⟩ := arrowsOrd_iff.mp hArr χ
  exact hnoBoth i ⟨⟨F₁, hF₁, hcopy.of_ordEmbeds hemb₁⟩, ⟨F₂, hF₂, hcopy.of_ordEmbeds hemb₂⟩⟩

end Papers.arxiv_2603_06799
