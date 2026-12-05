module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González Nevado, "Palindromicity
   of multivariate Eulerian polynomials", arXiv:2601.15527, https://arxiv.org/abs/2601.15527.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_15527/README.md.
-/

public import Papers.arxiv_2601_15527.MirrorPalindromicity
public import Papers.arxiv_2601_15527.MultivariateReciprocal

/-!
# Combinatorial Sums, Excedance Twin Corollaries, and Non-Vacuity Witnesses

Formalizes Sections 7 and 8 (Remark 8.2) of Alejandro González Nevado, *Palindromicity of
multivariate Eulerian polynomials* (`arXiv:2601.15527v1`,
`main.tex`, lines 338–391), together with joint intended-domain
non-vacuity witnesses, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_15527.card_exactDescentSet_sdiff_eq_sum_sdiff_union`,
  `Papers.arxiv_2601_15527.sum_sdiff_alpha_eq_sum_subset_alpha_tauSet`,
  `Papers.arxiv_2601_15527.sum_sdiff_tauSet_alpha_eq_sum_subset_alpha`: Corollary 7.1
  combinatorial sum identities for $|R([2, n + 1] \setminus K)| = |R(\tau_n(K))|$.
- `Papers.arxiv_2601_15527.card_exactDescentSet_succ_sdiff_withMaxElem`,
  `Papers.arxiv_2601_15527.hatFactorial_alphaOp_tauSet_succ`,
  `Papers.arxiv_2601_15527.card_exactDescentSet_succ_sdiff_eq_sequential_sums`: Corollary 7.2
  sequential combinatorial sums.
- `Papers.arxiv_2601_15527.sum_sdiff_alpha_withMaxElem_eq`: Corollary 7.3 reordered sums.
- `Papers.arxiv_2601_15527.exactExcedanceMirrorEquiv`,
  `Papers.arxiv_2601_15527.card_exactExcedanceSet_sdiff_eq_tauSet`,
  `Papers.arxiv_2601_15527.card_exactExcedanceSet_sdiff_eq_all_sums`,
  `Papers.arxiv_2601_15527.card_exactExcedanceSet_succ_sdiff_withMaxElem`,
  `Papers.arxiv_2601_15527.card_exactExcedanceSet_succ_sdiff_eq_sequential_sums`: Remark 8.2
  excedance-set bijection and twin corollaries.
- `Papers.arxiv_2601_15527.activeEulerianPoly_real_three_joint_witness`,
  `Papers.arxiv_2601_15527.counterexamplePoly_joint_witness`: joint intended-domain
  non-vacuity witnesses.

## Source correspondence

- `main.tex:342-350`: Corollary 7.1 (Combinatorial sums).
- `main.tex:354-362`: Corollary 7.2 (Sequential combinatorial sums).
- `main.tex:366-374`: Corollary 7.3 (Reordering sums).
- `main.tex:388-390`: Remark 8.2 (Twin corollaries for exact excedance-top sets).
-/

public section

namespace Papers.arxiv_2601_15527

open Polynomial MvPolynomial Equiv

/-! ### Helper lemmas for $\tau_s$, $W^{\max}$, $W^{\min}$, $\alpha$, and $\hat{!}$ -/

private lemma tauMap_involutive_of_mem_Icc {s x : ℕ} (hx : x ∈ Finset.Icc 2 (s + 1)) :
    tauMap s (tauMap s x) = x := by
  have hb := Finset.mem_Icc.mp hx
  simp only [tauMap_apply]; omega

private lemma tauMap_injOn_Icc (s : ℕ) : Set.InjOn (tauMap s) (Finset.Icc 2 (s + 1)) := by
  intro a ha b hb hab
  have ha' := Finset.mem_Icc.mp ha
  have hb' := Finset.mem_Icc.mp hb
  simp only [tauMap_apply] at hab
  omega

private lemma card_tauSet_of_subset_Icc {s : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 2 (s + 1)) : (tauSet s S).card = S.card := by
  rw [tauSet_def]
  exact Finset.card_image_of_injOn ((tauMap_injOn_Icc s).mono (by exact_mod_cast hS))

private lemma tauSet_union (s : ℕ) (A B : Finset ℕ) :
    tauSet s (A ∪ B) = tauSet s A ∪ tauSet s B := by
  simp [tauSet_def, Finset.image_union]

private lemma tauSet_sdiff_of_subset_Icc {s : ℕ} {A B : Finset ℕ}
    (hA : A ⊆ Finset.Icc 2 (s + 1)) (hB : B ⊆ Finset.Icc 2 (s + 1)) :
    tauSet s (A \ B) = tauSet s A \ tauSet s B := by
  ext x
  by_cases hx : x ∈ Finset.Icc 2 (s + 1)
  · have htx : tauMap s x ∈ Finset.Icc 2 (s + 1) := tauMap_mem_Icc hx
    rw [Finset.mem_sdiff, mem_tauSet_iff_of_subset_Icc (Finset.sdiff_subset.trans hA) hx,
      mem_tauSet_iff_of_subset_Icc hA hx, mem_tauSet_iff_of_subset_Icc hB hx, Finset.mem_sdiff]
  · refine iff_of_false ?_ ?_
    · intro hm; exact hx (tauSet_subset_Icc (Finset.sdiff_subset.trans hA) hm)
    · intro hm; exact hx (tauSet_subset_Icc hA (Finset.mem_sdiff.mp hm).1)

private lemma tauSet_subset_iff_of_subset_Icc {s : ℕ} {A B : Finset ℕ}
    (hA : A ⊆ Finset.Icc 2 (s + 1)) (hB : B ⊆ Finset.Icc 2 (s + 1)) :
    tauSet s A ⊆ tauSet s B ↔ A ⊆ B := by
  constructor
  · intro hsub x hx
    have hmem : tauMap s x ∈ tauSet s B := hsub (tauSet_def s A ▸ Finset.mem_image_of_mem _ hx)
    have hinv := (mem_tauSet_iff_of_subset_Icc hB (tauMap_mem_Icc (hA hx))).mp hmem
    rwa [tauMap_involutive_of_mem_Icc (hA hx)] at hinv
  · intro hsub x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (tauSet_def s A ▸ hx)
    exact tauSet_def s B ▸ Finset.mem_image_of_mem _ (hsub hy)

private lemma tauSet_Icc (s : ℕ) : tauSet s (Finset.Icc 2 (s + 1)) = Finset.Icc 2 (s + 1) := by
  refine Finset.Subset.antisymm (tauSet_subset_Icc Finset.Subset.rfl) fun x hx ↦ ?_
  rw [mem_tauSet_iff_of_subset_Icc Finset.Subset.rfl hx]
  exact tauMap_mem_Icc hx

private lemma tauSet_Icc_sdiff {s : ℕ} {K : Finset ℕ} (hK : K ⊆ Finset.Icc 2 (s + 1)) :
    tauSet s (Finset.Icc 2 (s + 1) \ K) = Finset.Icc 2 (s + 1) \ tauSet s K := by
  rw [tauSet_sdiff_of_subset_Icc Finset.Subset.rfl hK, tauSet_Icc]

private lemma card_Icc_two (n : ℕ) : (Finset.Icc 2 (n + 1)).card = n := by
  rw [Nat.card_Icc]; omega

private lemma Icc_sdiff_sdiff_eq_Icc_sdiff_union (n : ℕ) (K J : Finset ℕ) :
    (Finset.Icc 2 (n + 1) \ K) \ J = Finset.Icc 2 (n + 1) \ (K ∪ J) := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto

private lemma card_Icc_sdiff_union {n : ℕ} {K J : Finset ℕ}
    (hK : K ⊆ Finset.Icc 2 (n + 1)) (hJ : J ⊆ Finset.Icc 2 (n + 1)) :
    (Finset.Icc 2 (n + 1) \ (K ∪ J)).card = n - (K ∪ J).card := by
  rw [Finset.card_sdiff_of_subset (Finset.union_subset hK hJ), card_Icc_two]

private lemma filter_tauSet_subset_powerset (n : ℕ) {T : Finset ℕ}
    (hT : T ⊆ Finset.Icc 2 (n + 1)) :
    (Finset.Icc 2 (n + 1)).powerset.filter (fun J ↦ tauSet n J ⊆ T) =
      (tauSet n T).powerset := by
  ext J
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hJI, hsub⟩
    have hinv := (tauSet_subset_iff_of_subset_Icc (tauSet_subset_Icc hJI) hT).mpr hsub
    rwa [tauSet_tauSet hJI] at hinv
  · intro hJ
    have hJI := hJ.trans (tauSet_subset_Icc hT)
    refine ⟨hJI, ?_⟩
    have hinv := (tauSet_subset_iff_of_subset_Icc hJI (tauSet_subset_Icc hT)).mpr hJ
    rwa [tauSet_tauSet hT] at hinv

private lemma tauMap_succ_eq_tauMap_add_one {n i : ℕ} (hi : i ≤ n + 1) :
    tauMap (n + 1) i = tauMap n i + 1 := by
  simp only [tauMap_apply]; omega

private lemma tauSet_succ_eq_image_add_one {n : ℕ} {J : Finset ℕ}
    (hJ : J ⊆ Finset.Icc 2 (n + 1)) :
    tauSet (n + 1) J = (tauSet n J).image (· + 1) := by
  ext x
  simp only [tauSet_def, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hjb := (Finset.mem_Icc.mp (hJ hj)).2
    exact ⟨tauMap n j, ⟨j, hj, rfl⟩, (tauMap_succ_eq_tauMap_add_one hjb).symm⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    have hjb := (Finset.mem_Icc.mp (hJ hj)).2
    exact ⟨j, hj, tauMap_succ_eq_tauMap_add_one hjb⟩

private lemma sort_image_add_one (S : Finset ℕ) :
    (S.image (· + 1)).sort (· ≤ ·) = (S.sort (· ≤ ·)).map (· + 1) := by
  set L := S.sort (· ≤ ·)
  have hnodup : (L.map (· + 1)).Nodup :=
    (S.sort_nodup (· ≤ ·)).map fun _ _ h ↦ Nat.add_right_cancel h
  have hpair : (L.map (· + 1)).Pairwise (· ≤ ·) :=
    (S.pairwise_sort (· ≤ ·)).map _ fun _ _ hab ↦ Nat.add_le_add_right hab 1
  have htoFinset : (L.map (· + 1)).toFinset = S.image (· + 1) := by
    ext y; simp [L]
  rw [← htoFinset]
  exact (List.toFinset_sort (· ≤ ·) hnodup).mpr hpair

private lemma alphaAux_add_one_map_add_one :
    ∀ (xs : List ℕ) (prev : ℕ),
      alphaAux (prev + 1) (xs.map (· + 1)) = alphaAux prev xs
  | [], _ => by simp [alphaAux_nil]
  | x :: xs, prev => by
    rw [List.map_cons, alphaAux_cons, alphaAux_cons, Nat.add_sub_add_right]
    exact congr_arg _ (alphaAux_add_one_map_add_one xs x)

private lemma length_alphaAux (xs : List ℕ) (prev : ℕ) :
    (alphaAux prev xs).length = xs.length := by
  induction xs generalizing prev with
  | nil => rw [alphaAux_nil, List.length_nil]
  | cons x xs ih => simp [alphaAux_cons, ih x]

/-- Step relation for `tauSet` under `hatFactorial ∘ alphaOp`:
$\alpha(\tau_{n+1}(J))\hat{!} = (|J| + 1) \cdot \alpha(\tau_n(J))\hat{!}$ for
$J \subseteq [2, n + 1]$. -/
theorem hatFactorial_alphaOp_tauSet_succ {n : ℕ} {J : Finset ℕ}
    (hJ : J ⊆ Finset.Icc 2 (n + 1)) :
    hatFactorial (alphaOp (tauSet (n + 1) J)) =
      (J.card + 1) * hatFactorial (alphaOp (tauSet n J)) := by
  rw [alphaOp_def, tauSet_succ_eq_image_add_one hJ, sort_image_add_one]
  have hmemL : ∀ x ∈ (tauSet n J).sort (· ≤ ·), 2 ≤ x := fun x hx ↦ by
    have hxS := (Finset.mem_sort (· ≤ ·)).mp hx
    exact (Finset.mem_Icc.mp (tauSet_subset_Icc hJ hxS)).1
  have hlen : ((tauSet n J).sort (· ≤ ·)).length = J.card := by
    rw [Finset.length_sort, card_tauSet_of_subset_Icc hJ]
  rw [alphaOp_def]
  rcases hL : (tauSet n J).sort (· ≤ ·) with _ | ⟨x, xs⟩
  · have hc : J.card = 0 := by rw [← hlen, hL]; rfl
    simp [hc]
  · rw [hL] at hmemL hlen
    have hx2 : 2 ≤ x := hmemL x List.mem_cons_self
    simp only [List.map_cons, alphaAux_cons, alphaAux_add_one_map_add_one,
      hatFactorial_cons, length_alphaAux]
    have hxs_len : xs.length + 2 = J.card + 1 := by
      simp only [List.length_cons] at hlen; omega
    have hdiff : x + 1 - 1 = (x - 1) + 1 := by omega
    rw [hdiff, pow_succ', mul_assoc, hxs_len]

/-- Removing $W^{\max} = W \cup \{n + 2\}$ from $[2, n + 2]$ recovers $[2, n + 1] \setminus W$. -/
theorem Icc_succ_sdiff_withMaxElem (n : ℕ) (W : Finset ℕ) :
    Finset.Icc 2 (n + 2) \ withMaxElem n W = Finset.Icc 2 (n + 1) \ W := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_Icc, withMaxElem_def, Finset.mem_insert]
  constructor
  · rintro ⟨⟨hx2, hxn2⟩, hnot⟩
    push Not at hnot
    exact ⟨⟨hx2, by omega⟩, hnot.2⟩
  · rintro ⟨⟨hx2, hxn1⟩, hxW⟩
    exact ⟨⟨hx2, by omega⟩, fun h ↦ h.elim (by omega) hxW⟩

/-- Under $\tau_n$, augmenting $W \subseteq [2, n + 1]$ by $1$ corresponds to augmenting
$\tau_n(W)$ by $n + 2$: $\tau_n(W^{\min}) = (\tau_n(W))^{\max}$. -/
theorem tauSet_withMinElem (n : ℕ) (W : Finset ℕ) :
    tauSet n (withMinElem W) = withMaxElem n (tauSet n W) := by
  ext x
  simp only [tauSet_def, withMinElem_def, Finset.image_insert, withMaxElem_def, Finset.mem_insert,
    tauMap_apply]
  simp [show n + 3 - 1 = n + 2 by omega]

/-! ### Section 7, Corollary 7.1: Combinatorial sums -/

/-- Inclusion-exclusion expansion of $|R(n, [2, n + 1] \setminus K)|$ in terms of
$|[2, n + 1] \setminus (K \cup J)|$ and $\alpha(J)\hat{!}$. -/
theorem card_exactDescentSet_sdiff_eq_sum_sdiff_union (n : ℕ) {K : Finset ℕ} :
    ((exactDescentSet n (Finset.Icc 2 (n + 1) \ K)).card : ℤ) =
      ∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
        (-1 : ℤ) ^ (Finset.Icc 2 (n + 1) \ (K ∪ J)).card * (hatFactorial (alphaOp J) : ℤ) := by
  have hsub : Finset.Icc 2 (n + 1) \ K ⊆ Finset.Icc 1 (n + 1) :=
    Finset.sdiff_subset.trans (Finset.Icc_subset_Icc_left (by decide))
  rw [card_exactDescentSet_eq_sum n hsub]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [Icc_sdiff_sdiff_eq_Icc_sdiff_union]

/-- Rewriting $|[2, n + 1] \setminus (K \cup J)|$ as $n - |K \cup J|$ inside the alternating sum
when $K \subseteq [2, n + 1]$. -/
theorem sum_sdiff_union_eq_sum_sdiff_card (n : ℕ) {K : Finset ℕ}
    (hK : K ⊆ Finset.Icc 2 (n + 1)) :
    (∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
        (-1 : ℤ) ^ (Finset.Icc 2 (n + 1) \ (K ∪ J)).card * (hatFactorial (alphaOp J) : ℤ)) =
      ∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
        (-1 : ℤ) ^ (n - (K ∪ J).card) * (hatFactorial (alphaOp J) : ℤ) := by
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  have hJsub : J ⊆ Finset.Icc 2 (n + 1) :=
    (Finset.mem_powerset.mp hJ).trans Finset.sdiff_subset
  rw [card_Icc_sdiff_union hK hJsub]

/-- Invariance of the sign exponent $n - |K \cup J|$ under $\tau_n$ on subsets of $[2, n + 1]$. -/
theorem sum_sdiff_card_eq_sum_tauSet_union (n : ℕ) {K : Finset ℕ}
    (hK : K ⊆ Finset.Icc 2 (n + 1)) :
    (∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
        (-1 : ℤ) ^ (n - (K ∪ J).card) * (hatFactorial (alphaOp J) : ℤ)) =
      ∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
        (-1 : ℤ) ^ (n - (tauSet n K ∪ tauSet n J).card) * (hatFactorial (alphaOp J) : ℤ) := by
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  have hJsub : J ⊆ Finset.Icc 2 (n + 1) :=
    (Finset.mem_powerset.mp hJ).trans Finset.sdiff_subset
  rw [← tauSet_union, card_tauSet_of_subset_Icc (Finset.union_subset hK hJsub)]

/-- Reindexing $J \subseteq [2, n + 1] \setminus K$ by the condition
$\tau_n(J) \subseteq [2, n + 1] \setminus \tau_n(K)$ over $J \subseteq [2, n + 1]$. -/
theorem sum_sdiff_tauSet_union_eq_filter (n : ℕ) {K : Finset ℕ}
    (hK : K ⊆ Finset.Icc 2 (n + 1)) :
    (∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
        (-1 : ℤ) ^ (n - (tauSet n K ∪ tauSet n J).card) * (hatFactorial (alphaOp J) : ℤ)) =
      ∑ J ∈ (Finset.Icc 2 (n + 1)).powerset.filter
          (fun J ↦ tauSet n J ⊆ Finset.Icc 2 (n + 1) \ tauSet n K),
        (-1 : ℤ) ^ (n - (tauSet n K ∪ tauSet n J).card) * (hatFactorial (alphaOp J) : ℤ) := by
  congr 1; ext J
  simp only [Finset.mem_powerset, Finset.mem_filter]
  rw [← tauSet_Icc_sdiff hK]
  constructor
  · intro hJ
    have hJI := hJ.trans Finset.sdiff_subset
    exact ⟨hJI, (tauSet_subset_iff_of_subset_Icc hJI Finset.sdiff_subset).mpr hJ⟩
  · rintro ⟨hJI, hsub⟩
    exact (tauSet_subset_iff_of_subset_Icc hJI Finset.sdiff_subset).mp hsub

private lemma tauSet_mem_powerset_of_subset_Icc {n : ℕ} {A B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 2 (n + 1)) (hA : A ∈ B.powerset) :
    tauSet n A ∈ (tauSet n B).powerset := by
  rw [Finset.mem_powerset] at hA ⊢
  exact (tauSet_subset_iff_of_subset_Icc (hA.trans hB) hB).mpr hA

private lemma tauSet_mem_powerset_tauSet_of_subset_Icc {n : ℕ} {A B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 2 (n + 1)) (hA : A ∈ (tauSet n B).powerset) :
    tauSet n A ∈ B.powerset := by
  have h := tauSet_mem_powerset_of_subset_Icc (tauSet_subset_Icc hB) hA
  rwa [tauSet_tauSet hB] at h

private lemma sum_powerset_tauSet_eq {n : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 2 (n + 1)) (f g : Finset ℕ → ℤ)
    (hfg : ∀ J, J ⊆ B → f J = g (tauSet n J)) :
    ∑ J ∈ B.powerset, f J = ∑ S ∈ (tauSet n B).powerset, g S :=
  Finset.sum_nbij' (tauSet n) (tauSet n)
    (fun _ hJ ↦ tauSet_mem_powerset_of_subset_Icc hB hJ)
    (fun _ hS ↦ tauSet_mem_powerset_tauSet_of_subset_Icc hB hS)
    (fun _ hJ ↦ tauSet_tauSet ((Finset.mem_powerset.mp hJ).trans hB))
    (fun _ hS ↦ tauSet_tauSet ((Finset.mem_powerset.mp hS).trans (tauSet_subset_Icc hB)))
    (fun J hJ ↦ hfg J (Finset.mem_powerset.mp hJ))

/-- Reindexing the complement sum via the involution $S = \tau_n(J)$. -/
theorem sum_filter_tauSet_eq_sum_sdiff_tauSet (n : ℕ) {K : Finset ℕ}
    (hK : K ⊆ Finset.Icc 2 (n + 1)) :
    (∑ J ∈ (Finset.Icc 2 (n + 1)).powerset.filter
          (fun J ↦ tauSet n J ⊆ Finset.Icc 2 (n + 1) \ tauSet n K),
        (-1 : ℤ) ^ (n - (tauSet n K ∪ tauSet n J).card) * (hatFactorial (alphaOp J) : ℤ)) =
      ∑ S ∈ (Finset.Icc 2 (n + 1) \ tauSet n K).powerset,
        (-1 : ℤ) ^ (n - (tauSet n K ∪ S).card) * (hatFactorial (alphaOp (tauSet n S)) : ℤ) := by
  rw [filter_tauSet_subset_powerset n Finset.sdiff_subset, ← tauSet_Icc_sdiff hK,
    tauSet_tauSet Finset.sdiff_subset]
  exact sum_powerset_tauSet_eq Finset.sdiff_subset _ _ fun J hJ ↦ by
    rw [tauSet_tauSet (hJ.trans Finset.sdiff_subset)]

/-- Equality between the complement sum over $[2, n + 1] \setminus \tau_n(K)$ and the subset sum
over $\tau_n(K)$, bridged through $|R(n, [2, n + 1] \setminus K)| = |R(n, \tau_n(K))|$. -/
theorem sum_sdiff_tauSet_eq_sum_tauSet_subset (n : ℕ) {K : Finset ℕ}
    (hK : K ⊆ Finset.Icc 2 (n + 1)) :
    (∑ S ∈ (Finset.Icc 2 (n + 1) \ tauSet n K).powerset,
        (-1 : ℤ) ^ (n - (tauSet n K ∪ S).card) * (hatFactorial (alphaOp (tauSet n S)) : ℤ)) =
      ∑ S ∈ (tauSet n K).powerset,
        (-1 : ℤ) ^ (tauSet n K \ S).card * (hatFactorial (alphaOp S) : ℤ) := by
  have h1 : (∑ S ∈ (Finset.Icc 2 (n + 1) \ tauSet n K).powerset,
      (-1 : ℤ) ^ (n - (tauSet n K ∪ S).card) * (hatFactorial (alphaOp (tauSet n S)) : ℤ)) =
      ((exactDescentSet n (Finset.Icc 2 (n + 1) \ K)).card : ℤ) := by
    rw [← sum_filter_tauSet_eq_sum_sdiff_tauSet n hK, ← sum_sdiff_tauSet_union_eq_filter n hK,
      ← sum_sdiff_card_eq_sum_tauSet_union n hK, ← sum_sdiff_union_eq_sum_sdiff_card n hK,
      ← card_exactDescentSet_sdiff_eq_sum_sdiff_union n]
  have h2 : (∑ S ∈ (tauSet n K).powerset,
      (-1 : ℤ) ^ (tauSet n K \ S).card * (hatFactorial (alphaOp S) : ℤ)) =
      ((exactDescentSet n (tauSet n K)).card : ℤ) := by
    have hsub : tauSet n K ⊆ Finset.Icc 1 (n + 1) :=
      (tauSet_subset_Icc hK).trans (Finset.Icc_subset_Icc_left (by decide))
    exact (card_exactDescentSet_eq_sum n hsub).symm
  rw [h1, h2, card_exactDescentSet_sdiff_eq_tauSet n hK]

/-- Reindexing $S \subseteq \tau_n(K)$ via $S = \tau_n(J)$ for $\tau_n(J) \subseteq \tau_n(K)$. -/
theorem sum_tauSet_subset_eq_filter (n : ℕ) {K : Finset ℕ} (hK : K ⊆ Finset.Icc 2 (n + 1)) :
    (∑ S ∈ (tauSet n K).powerset,
        (-1 : ℤ) ^ (tauSet n K \ S).card * (hatFactorial (alphaOp S) : ℤ)) =
      ∑ J ∈ (Finset.Icc 2 (n + 1)).powerset.filter (fun J ↦ tauSet n J ⊆ tauSet n K),
        (-1 : ℤ) ^ (tauSet n K \ tauSet n J).card *
          (hatFactorial (alphaOp (tauSet n J)) : ℤ) := by
  rw [filter_tauSet_subset_powerset n (tauSet_subset_Icc hK), tauSet_tauSet hK]
  exact (sum_powerset_tauSet_eq hK _ _ fun _ _ ↦ rfl).symm

/-- Simplifying the filtered summation domain $\tau_n(J) \subseteq \tau_n(K)$ to $J \subseteq K$. -/
theorem sum_filter_tauSet_subset_eq_sum_subset (n : ℕ) {K : Finset ℕ}
    (hK : K ⊆ Finset.Icc 2 (n + 1)) :
    (∑ J ∈ (Finset.Icc 2 (n + 1)).powerset.filter (fun J ↦ tauSet n J ⊆ tauSet n K),
        (-1 : ℤ) ^ (tauSet n K \ tauSet n J).card *
          (hatFactorial (alphaOp (tauSet n J)) : ℤ)) =
      ∑ J ∈ K.powerset,
        (-1 : ℤ) ^ (tauSet n K \ tauSet n J).card *
          (hatFactorial (alphaOp (tauSet n J)) : ℤ) := by
  congr 1; ext J
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hJI, hsub⟩; exact (tauSet_subset_iff_of_subset_Icc hJI hK).mp hsub
  · intro hJK
    have hJI := hJK.trans hK
    exact ⟨hJI, (tauSet_subset_iff_of_subset_Icc hJI hK).mpr hJK⟩

/-- Cardinality invariance of the sign exponent under $\tau_n$:
$\sum_{J \subseteq K} (-1)^{|\tau_n(K) \setminus \tau_n(J)|} \alpha(\tau_n(J))\hat{!} =
\sum_{J \subseteq K} (-1)^{|K \setminus J|} \alpha(\tau_n(J))\hat{!}$. -/
theorem sum_subset_tauSet_card_eq_sum_subset_card (n : ℕ) {K : Finset ℕ}
    (hK : K ⊆ Finset.Icc 2 (n + 1)) :
    (∑ J ∈ K.powerset,
        (-1 : ℤ) ^ (tauSet n K \ tauSet n J).card *
          (hatFactorial (alphaOp (tauSet n J)) : ℤ)) =
      ∑ J ∈ K.powerset,
        (-1 : ℤ) ^ (K \ J).card * (hatFactorial (alphaOp (tauSet n J)) : ℤ) := by
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  have hJK := Finset.mem_powerset.mp hJ
  rw [← tauSet_sdiff_of_subset_Icc hK (hJK.trans hK),
    card_tauSet_of_subset_Icc (Finset.sdiff_subset.trans hK)]

/-- Substituting $J' = \tau_n(J)$ into the alternating sum over $J \subseteq K$. -/
theorem sum_subset_alpha_tauSet_eq_filter (n : ℕ) {K : Finset ℕ}
    (hK : K ⊆ Finset.Icc 2 (n + 1)) :
    (∑ J ∈ K.powerset,
        (-1 : ℤ) ^ (K \ J).card * (hatFactorial (alphaOp (tauSet n J)) : ℤ)) =
      ∑ J ∈ (Finset.Icc 2 (n + 1)).powerset.filter (fun J ↦ tauSet n J ⊆ K),
        (-1 : ℤ) ^ (K \ tauSet n J).card * (hatFactorial (alphaOp J) : ℤ) := by
  rw [filter_tauSet_subset_powerset n hK]
  exact sum_powerset_tauSet_eq hK _ _ fun J hJ ↦ by rw [tauSet_tauSet (hJ.trans hK)]

/-- Direct link between the $\tau_n$-filtered alternating sum and $|R(n, \tau_n(K))|$. -/
theorem sum_filter_tauSet_le_eq_card_exactDescentSet (n : ℕ) {K : Finset ℕ}
    (hK : K ⊆ Finset.Icc 2 (n + 1)) :
    (∑ J ∈ (Finset.Icc 2 (n + 1)).powerset.filter (fun J ↦ tauSet n J ⊆ K),
        (-1 : ℤ) ^ (K \ tauSet n J).card * (hatFactorial (alphaOp J) : ℤ)) =
      ((exactDescentSet n (tauSet n K)).card : ℤ) := by
  rw [← sum_subset_alpha_tauSet_eq_filter n hK,
    ← sum_subset_tauSet_card_eq_sum_subset_card n hK,
    ← sum_filter_tauSet_subset_eq_sum_subset n hK,
    ← sum_tauSet_subset_eq_filter n hK]
  have hsub : tauSet n K ⊆ Finset.Icc 1 (n + 1) :=
    (tauSet_subset_Icc hK).trans (Finset.Icc_subset_Icc_left (by decide))
  exact (card_exactDescentSet_eq_sum n hsub).symm

/-- Complement-to-subset alternating sum identity:
$\sum_{J \subseteq [2, n + 1] \setminus K} (-1)^{n - |K \cup J|} \alpha(J)\hat{!} =
\sum_{J \subseteq K} (-1)^{|K \setminus J|} \alpha(\tau_n(J))\hat{!}$. -/
theorem sum_sdiff_alpha_eq_sum_subset_alpha_tauSet (n : ℕ) {K : Finset ℕ}
    (hK : K ⊆ Finset.Icc 2 (n + 1)) :
    (∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
        (-1 : ℤ) ^ (n - (K ∪ J).card) * (hatFactorial (alphaOp J) : ℤ)) =
      ∑ J ∈ K.powerset,
        (-1 : ℤ) ^ (K \ J).card * (hatFactorial (alphaOp (tauSet n J)) : ℤ) := by
  rw [← sum_sdiff_union_eq_sum_sdiff_card n hK,
    ← card_exactDescentSet_sdiff_eq_sum_sdiff_union n,
    card_exactDescentSet_sdiff_eq_tauSet n hK,
    ← sum_filter_tauSet_le_eq_card_exactDescentSet n hK,
    ← sum_subset_alpha_tauSet_eq_filter n hK]

/-- Equivalent dual alternating sum identity obtained by applying the involution $\tau_n$:
$\sum_{J \subseteq [2, n + 1] \setminus K} (-1)^{n - |K \cup J|} \alpha(\tau_n(J))\hat{!} =
\sum_{J \subseteq K} (-1)^{|K \setminus J|} \alpha(J)\hat{!}$. -/
theorem sum_sdiff_tauSet_alpha_eq_sum_subset_alpha (n : ℕ) {K : Finset ℕ}
    (hK : K ⊆ Finset.Icc 2 (n + 1)) :
    (∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
        (-1 : ℤ) ^ (n - (K ∪ J).card) * (hatFactorial (alphaOp (tauSet n J)) : ℤ)) =
      ∑ J ∈ K.powerset,
        (-1 : ℤ) ^ (K \ J).card * (hatFactorial (alphaOp J) : ℤ) := by
  have h1 : (∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
      (-1 : ℤ) ^ (n - (K ∪ J).card) * (hatFactorial (alphaOp (tauSet n J)) : ℤ)) =
      ∑ S ∈ (Finset.Icc 2 (n + 1) \ tauSet n K).powerset,
        (-1 : ℤ) ^ (n - (tauSet n K ∪ S).card) * (hatFactorial (alphaOp S) : ℤ) := by
    rw [← tauSet_Icc_sdiff hK]
    exact sum_powerset_tauSet_eq Finset.sdiff_subset _ _ fun J hJ ↦ by
      rw [← tauSet_union,
        card_tauSet_of_subset_Icc (Finset.union_subset hK (hJ.trans Finset.sdiff_subset))]
  rw [h1, sum_sdiff_alpha_eq_sum_subset_alpha_tauSet n (tauSet_subset_Icc hK)]
  exact (sum_powerset_tauSet_eq hK _ _ fun J hJ ↦ by
    rw [tauSet_tauSet (hJ.trans hK), ← tauSet_sdiff_of_subset_Icc hK (hJ.trans hK),
      card_tauSet_of_subset_Icc (Finset.sdiff_subset.trans hK)]).symm

/-- Full 12-way combinatorial sums equality: all 12 alternating sums and exact descent-top
cardinalities equal `((exactDescentSet n (Finset.Icc 2 (n + 1) \ K)).card : ℤ)`. -/
theorem card_exactDescentSet_sdiff_eq_all_sums (n : ℕ) {K : Finset ℕ}
    (hK : K ⊆ Finset.Icc 2 (n + 1)) :
    let q1 : ℤ := ((exactDescentSet n (Finset.Icc 2 (n + 1) \ K)).card : ℤ)
    let q2 : ℤ := ∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
      (-1 : ℤ) ^ (Finset.Icc 2 (n + 1) \ (K ∪ J)).card * (hatFactorial (alphaOp J) : ℤ)
    let q3 : ℤ := ∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
      (-1 : ℤ) ^ (n - (K ∪ J).card) * (hatFactorial (alphaOp J) : ℤ)
    let q4 : ℤ := ∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
      (-1 : ℤ) ^ (n - (tauSet n K ∪ tauSet n J).card) * (hatFactorial (alphaOp J) : ℤ)
    let q5 : ℤ := ∑ J ∈ (Finset.Icc 2 (n + 1)).powerset.filter
        (fun J ↦ tauSet n J ⊆ Finset.Icc 2 (n + 1) \ tauSet n K),
      (-1 : ℤ) ^ (n - (tauSet n K ∪ tauSet n J).card) * (hatFactorial (alphaOp J) : ℤ)
    let q6 : ℤ := ∑ S ∈ (Finset.Icc 2 (n + 1) \ tauSet n K).powerset,
      (-1 : ℤ) ^ (n - (tauSet n K ∪ S).card) * (hatFactorial (alphaOp (tauSet n S)) : ℤ)
    let q7 : ℤ := ∑ S ∈ (tauSet n K).powerset,
      (-1 : ℤ) ^ (tauSet n K \ S).card * (hatFactorial (alphaOp S) : ℤ)
    let q8 : ℤ := ∑ J ∈ (Finset.Icc 2 (n + 1)).powerset.filter
        (fun J ↦ tauSet n J ⊆ tauSet n K),
      (-1 : ℤ) ^ (tauSet n K \ tauSet n J).card * (hatFactorial (alphaOp (tauSet n J)) : ℤ)
    let q9 : ℤ := ∑ J ∈ K.powerset,
      (-1 : ℤ) ^ (tauSet n K \ tauSet n J).card * (hatFactorial (alphaOp (tauSet n J)) : ℤ)
    let q10 : ℤ := ∑ J ∈ K.powerset,
      (-1 : ℤ) ^ (K \ J).card * (hatFactorial (alphaOp (tauSet n J)) : ℤ)
    let q11 : ℤ := ∑ J ∈ (Finset.Icc 2 (n + 1)).powerset.filter (fun J ↦ tauSet n J ⊆ K),
      (-1 : ℤ) ^ (K \ tauSet n J).card * (hatFactorial (alphaOp J) : ℤ)
    let q12 : ℤ := ((exactDescentSet n (tauSet n K)).card : ℤ)
    ∀ q ∈ [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12], q = q1 := by
  intro q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q hq
  have e12 : q1 = q2 := card_exactDescentSet_sdiff_eq_sum_sdiff_union n
  have e23 : q2 = q3 := sum_sdiff_union_eq_sum_sdiff_card n hK
  have e34 : q3 = q4 := sum_sdiff_card_eq_sum_tauSet_union n hK
  have e45 : q4 = q5 := sum_sdiff_tauSet_union_eq_filter n hK
  have e56 : q5 = q6 := sum_filter_tauSet_eq_sum_sdiff_tauSet n hK
  have e67 : q6 = q7 := sum_sdiff_tauSet_eq_sum_tauSet_subset n hK
  have e78 : q7 = q8 := sum_tauSet_subset_eq_filter n hK
  have e89 : q8 = q9 := sum_filter_tauSet_subset_eq_sum_subset n hK
  have e910 : q9 = q10 := sum_subset_tauSet_card_eq_sum_subset_card n hK
  have e1011 : q10 = q11 := sum_subset_alpha_tauSet_eq_filter n hK
  have e1112 : q11 = q12 := sum_filter_tauSet_le_eq_card_exactDescentSet n hK
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact e12.symm
  · exact (e12.trans e23).symm
  · exact (e12.trans (e23.trans e34)).symm
  · exact (e12.trans (e23.trans (e34.trans e45))).symm
  · exact (e12.trans (e23.trans (e34.trans (e45.trans e56)))).symm
  · exact (e12.trans (e23.trans (e34.trans (e45.trans (e56.trans e67))))).symm
  · exact (e12.trans (e23.trans (e34.trans (e45.trans (e56.trans (e67.trans e78)))))).symm
  · exact (e12.trans (e23.trans (e34.trans (e45.trans (e56.trans (e67.trans
      (e78.trans e89))))))).symm
  · exact (e12.trans (e23.trans (e34.trans (e45.trans (e56.trans (e67.trans
      (e78.trans (e89.trans e910)))))))).symm
  · exact (e12.trans (e23.trans (e34.trans (e45.trans (e56.trans (e67.trans
      (e78.trans (e89.trans (e910.trans e1011))))))))).symm
  · exact (e12.trans (e23.trans (e34.trans (e45.trans (e56.trans (e67.trans
      (e78.trans (e89.trans (e910.trans (e1011.trans e1112)))))))))).symm

/-! ### Section 7, Corollary 7.2 & Corollary 7.3: Sequential and reordered sums -/

/-- Exact descent-top level invariance under upper augmentation:
$|R(n + 1, [2, n + 2] \setminus K^{\max})| = |R(n, [2, n + 1] \setminus K)|$. -/
theorem card_exactDescentSet_succ_sdiff_withMaxElem (n : ℕ) (K : Finset ℕ) :
    (exactDescentSet (n + 1) (Finset.Icc 2 (n + 2) \ withMaxElem n K)).card =
      (exactDescentSet n (Finset.Icc 2 (n + 1) \ K)).card := by
  rw [Icc_succ_sdiff_withMaxElem n K]
  exact (card_exactDescentSet_succ n
    (Finset.sdiff_subset.trans (Finset.Icc_subset_Icc_left (by decide)))).symm

private lemma Icc_succ_sdiff_eq_insert (n : ℕ) {K : Finset ℕ} (hK : K ⊆ Finset.Icc 2 (n + 1)) :
    Finset.Icc 2 (n + 2) \ K = insert (n + 2) (Finset.Icc 2 (n + 1) \ K) := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert]
  constructor
  · rintro ⟨⟨hx2, hxn2⟩, hxK⟩
    rcases eq_or_lt_of_le hxn2 with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨hx2, by omega⟩, hxK⟩
  · rintro (rfl | ⟨⟨hx2, hxn1⟩, hxK⟩)
    · exact ⟨⟨by omega, le_rfl⟩, fun h ↦ by have hb := Finset.mem_Icc.mp (hK h); omega⟩
    · exact ⟨⟨hx2, by omega⟩, hxK⟩

private lemma notMem_Icc_sdiff (n : ℕ) (K : Finset ℕ) :
    n + 2 ∉ Finset.Icc 2 (n + 1) \ K := by
  intro h; have hb := Finset.mem_Icc.mp (Finset.sdiff_subset h); omega

private lemma card_exactDescentSet_succ_sdiff_eq_diff_sum (n : ℕ) {K : Finset ℕ}
    (hK : K ⊆ Finset.Icc 2 (n + 1)) :
    ((exactDescentSet (n + 1) (Finset.Icc 2 (n + 2) \ K)).card : ℤ) =
      ∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
        (-1 : ℤ) ^ (n - K.card - J.card) *
          ((hatFactorial (alphaOp (withMaxElem n J)) : ℤ) - (hatFactorial (alphaOp J) : ℤ)) := by
  have hsub : Finset.Icc 2 (n + 2) \ K ⊆ Finset.Icc 1 (n + 2) :=
    Finset.sdiff_subset.trans (Finset.Icc_subset_Icc_left (by decide))
  rw [card_exactDescentSet_eq_sum (n + 1) hsub, Icc_succ_sdiff_eq_insert n hK,
    Finset.powerset_insert]
  set S : Finset ℕ := Finset.Icc 2 (n + 1) \ K
  have hdisj : Disjoint S.powerset (S.powerset.image (insert (n + 2))) := by
    rw [Finset.disjoint_left]
    intro A hA1 hA2
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hA2
    exact notMem_Icc_sdiff n K (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self _ _))
  rw [Finset.sum_union hdisj, Finset.sum_image]
  · have hsum_no : (∑ J ∈ S.powerset,
        (-1 : ℤ) ^ (insert (n + 2) S \ J).card * (hatFactorial (alphaOp J) : ℤ)) =
        ∑ J ∈ S.powerset,
          -((-1 : ℤ) ^ (n - K.card - J.card) * (hatFactorial (alphaOp J) : ℤ)) := by
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      have hJS : J ⊆ S := Finset.mem_powerset.mp hJ
      have hn2J : n + 2 ∉ J := fun h ↦ notMem_Icc_sdiff n K (hJS h)
      have hn2S : n + 2 ∉ S := notMem_Icc_sdiff n K
      have hsdiff_eq : insert (n + 2) S \ J = insert (n + 2) (S \ J) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]; aesop
      have hcardS : S.card = n - K.card := by
        rw [Finset.card_sdiff_of_subset hK, card_Icc_two]
      rw [hsdiff_eq, Finset.card_insert_of_notMem fun h ↦ hn2S (Finset.sdiff_subset h),
        Finset.card_sdiff_of_subset hJS, hcardS, pow_succ]
      ring
    have hsum_yes : (∑ J ∈ S.powerset,
        (-1 : ℤ) ^ (insert (n + 2) S \ insert (n + 2) J).card *
          (hatFactorial (alphaOp (insert (n + 2) J)) : ℤ)) =
        ∑ J ∈ S.powerset,
          (-1 : ℤ) ^ (n - K.card - J.card) * (hatFactorial (alphaOp (withMaxElem n J)) : ℤ) := by
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      have hJS : J ⊆ S := Finset.mem_powerset.mp hJ
      have hn2S : n + 2 ∉ S := notMem_Icc_sdiff n K
      have hsdiff_eq : insert (n + 2) S \ insert (n + 2) J = S \ J := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxS, hnot⟩
          · exact absurd (Or.inl rfl) hnot
          · exact ⟨hxS, fun hxJ ↦ hnot (Or.inr hxJ)⟩
        · rintro ⟨hxS, hxJ⟩
          exact ⟨Or.inr hxS, fun h ↦ h.elim (fun heq ↦ hn2S (heq ▸ hxS)) hxJ⟩
      have hcardS : S.card = n - K.card := by
        rw [Finset.card_sdiff_of_subset hK, card_Icc_two]
      rw [hsdiff_eq, Finset.card_sdiff_of_subset hJS, hcardS, withMaxElem_def]
    rw [hsum_no, hsum_yes, add_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    ring
  · intro A hA B hB hab
    have hn2A : n + 2 ∉ A := fun h ↦ notMem_Icc_sdiff n K (Finset.mem_powerset.mp hA h)
    have hn2B : n + 2 ∉ B := fun h ↦ notMem_Icc_sdiff n K (Finset.mem_powerset.mp hB h)
    have her := congr_arg (fun T : Finset ℕ ↦ T.erase (n + 2)) hab
    rwa [Finset.erase_insert hn2A, Finset.erase_insert hn2B] at her

private lemma sum_diff_eq_tauSet_withMinElem (n : ℕ) {K : Finset ℕ}
    (hK : K ⊆ Finset.Icc 2 (n + 1)) :
    (∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
        (-1 : ℤ) ^ (n - K.card - J.card) *
          ((hatFactorial (alphaOp (withMaxElem n J)) : ℤ) - (hatFactorial (alphaOp J) : ℤ))) =
      ∑ J ∈ (Finset.Icc 2 (n + 1) \ tauSet n K).powerset,
        (-1 : ℤ) ^ (n - K.card - J.card) *
          ((hatFactorial (alphaOp (tauSet n (withMinElem J))) : ℤ) -
            (hatFactorial (alphaOp (tauSet n J)) : ℤ)) := by
  rw [← tauSet_Icc_sdiff hK]
  exact sum_powerset_tauSet_eq Finset.sdiff_subset _ _ fun J hJ ↦ by
    have hJsub : J ⊆ Finset.Icc 2 (n + 1) := hJ.trans Finset.sdiff_subset
    rw [tauSet_withMinElem, tauSet_tauSet hJsub, card_tauSet_of_subset_Icc hJsub]

/-- Sequential combinatorial sums chain: all 6 alternating sums and exact descent-top cardinalities
for $|R(n + 1, [2, n + 2] \setminus K)| = |R(n + 1, \tau_{n+1}(K))|$ coincide. -/
theorem card_exactDescentSet_succ_sdiff_eq_sequential_sums (n : ℕ) {K : Finset ℕ}
    (hK : K ⊆ Finset.Icc 2 (n + 1)) :
    let q1 : ℤ := ((exactDescentSet (n + 1) (Finset.Icc 2 (n + 2) \ K)).card : ℤ)
    let q2 : ℤ := ∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
      (-1 : ℤ) ^ (n - K.card - J.card) *
        ((hatFactorial (alphaOp (withMaxElem n J)) : ℤ) - (hatFactorial (alphaOp J) : ℤ))
    let q3 : ℤ := ∑ J ∈ (Finset.Icc 2 (n + 1) \ tauSet n K).powerset,
      (-1 : ℤ) ^ (n - K.card - J.card) *
        ((hatFactorial (alphaOp (tauSet n (withMinElem J))) : ℤ) -
          (hatFactorial (alphaOp (tauSet n J)) : ℤ))
    let q4 : ℤ := ∑ J ∈ K.powerset,
      (-1 : ℤ) ^ (K.card - J.card) * (hatFactorial (alphaOp (tauSet (n + 1) J)) : ℤ)
    let q5 : ℤ := ∑ J ∈ K.powerset,
      (-1 : ℤ) ^ (K.card - J.card) *
        (((J.card : ℤ) + 1) * (hatFactorial (alphaOp (tauSet n J)) : ℤ))
    let q6 : ℤ := ((exactDescentSet (n + 1) (tauSet (n + 1) K)).card : ℤ)
    ∀ q ∈ [q1, q2, q3, q4, q5, q6], q = q1 := by
  intro q1 q2 q3 q4 q5 q6 q hq
  have hK' : K ⊆ Finset.Icc 2 (n + 2) :=
    hK.trans (Finset.Icc_subset_Icc_right (Nat.le_succ _))
  have e12 : q1 = q2 := card_exactDescentSet_succ_sdiff_eq_diff_sum n hK
  have e23 : q2 = q3 := sum_diff_eq_tauSet_withMinElem n hK
  have e16 : q1 = q6 := by
    dsimp [q1, q6]
    exact_mod_cast card_exactDescentSet_sdiff_eq_tauSet (n + 1) hK'
  have e46 : q4 = q6 := by
    have hsub : tauSet (n + 1) K ⊆ Finset.Icc 1 (n + 2) :=
      (tauSet_subset_Icc hK').trans (Finset.Icc_subset_Icc_left (by decide))
    dsimp [q4, q6]
    rw [card_exactDescentSet_eq_sum (n + 1) hsub]
    exact sum_powerset_tauSet_eq hK' _ _ fun J hJ ↦ by
      rw [← tauSet_sdiff_of_subset_Icc hK' (hJ.trans hK'),
        card_tauSet_of_subset_Icc (Finset.sdiff_subset.trans hK'),
        Finset.card_sdiff_of_subset hJ]
  have e45 : q4 = q5 := by
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    have hJK := (Finset.mem_powerset.mp hJ).trans hK
    rw [hatFactorial_alphaOp_tauSet_succ hJK]
    push_cast; rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact e12.symm
  · exact (e12.trans e23).symm
  · exact (e16.trans e46.symm).symm
  · exact (e16.trans (e46.symm.trans e45)).symm
  · exact e16.symm

/-- Reordered alternating sum identity: for every $n \in \mathbb{N}$ and $K \subseteq [2, n + 1]$,
$\sum_{J \subseteq [2, n + 1] \setminus K} (-1)^{n - |K| + |J|} \alpha(J^{\max})\hat{!} =
\sum_{J \subseteq K} (-1)^{|K| - |J|} (|J| + 2) \alpha(\tau_n(J))\hat{!}$. -/
theorem sum_sdiff_alpha_withMaxElem_eq (n : ℕ) {K : Finset ℕ}
    (hK : K ⊆ Finset.Icc 2 (n + 1)) :
    (∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
        (-1 : ℤ) ^ (n - K.card + J.card) * (hatFactorial (alphaOp (withMaxElem n J)) : ℤ)) =
      ∑ J ∈ K.powerset,
        (-1 : ℤ) ^ (K.card - J.card) *
          (((J.card : ℤ) + 2) * (hatFactorial (alphaOp (tauSet n J)) : ℤ)) := by
  have hseq := card_exactDescentSet_succ_sdiff_eq_sequential_sums n hK
  have hq2 := hseq _ (by simp only [List.mem_cons]; right; left; rfl)
  have hq5 := hseq _ (by simp only [List.mem_cons]; right; right; right; right; left; rfl)
  have heq72 : (∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
      (-1 : ℤ) ^ (n - K.card - J.card) *
        ((hatFactorial (alphaOp (withMaxElem n J)) : ℤ) - (hatFactorial (alphaOp J) : ℤ))) =
      ∑ J ∈ K.powerset, (-1 : ℤ) ^ (K.card - J.card) *
        (((J.card : ℤ) + 1) * (hatFactorial (alphaOp (tauSet n J)) : ℤ)) :=
    hq2.trans hq5.symm
  have heq71 : (∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
      (-1 : ℤ) ^ (n - K.card - J.card) * (hatFactorial (alphaOp J) : ℤ)) =
      ∑ J ∈ K.powerset,
        (-1 : ℤ) ^ (K.card - J.card) * (hatFactorial (alphaOp (tauSet n J)) : ℤ) := by
    have h71 := sum_sdiff_alpha_eq_sum_subset_alpha_tauSet n hK
    have hlhs : (∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
        (-1 : ℤ) ^ (n - K.card - J.card) * (hatFactorial (alphaOp J) : ℤ)) =
        ∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
          (-1 : ℤ) ^ (n - (K ∪ J).card) * (hatFactorial (alphaOp J) : ℤ) := by
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      have hJsub := Finset.mem_powerset.mp hJ
      have hdisj : Disjoint K J := Finset.disjoint_left.mpr fun x hxK hxJ ↦
        (Finset.mem_sdiff.mp (hJsub hxJ)).2 hxK
      rw [Finset.card_union_of_disjoint hdisj, Nat.sub_add_eq]
    have hrhs : (∑ J ∈ K.powerset,
        (-1 : ℤ) ^ (K.card - J.card) * (hatFactorial (alphaOp (tauSet n J)) : ℤ)) =
        ∑ J ∈ K.powerset,
          (-1 : ℤ) ^ (K \ J).card * (hatFactorial (alphaOp (tauSet n J)) : ℤ) := by
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hJ)]
    rw [hlhs, hrhs, h71]
  have hadd := congr_arg₂ (· + ·) heq72 heq71
  have hlhs_add : (∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
      (-1 : ℤ) ^ (n - K.card + J.card) * (hatFactorial (alphaOp (withMaxElem n J)) : ℤ)) =
      (∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
        (-1 : ℤ) ^ (n - K.card - J.card) *
          ((hatFactorial (alphaOp (withMaxElem n J)) : ℤ) - (hatFactorial (alphaOp J) : ℤ))) +
        ∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
          (-1 : ℤ) ^ (n - K.card - J.card) * (hatFactorial (alphaOp J) : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    have hJS : J ⊆ Finset.Icc 2 (n + 1) \ K := Finset.mem_powerset.mp hJ
    have hcard_le : J.card ≤ n - K.card := by
      rw [← card_Icc_two n, ← Finset.card_sdiff_of_subset hK]
      exact Finset.card_le_card hJS
    have hpow : (-1 : ℤ) ^ (n - K.card + J.card) = (-1 : ℤ) ^ (n - K.card - J.card) := by
      have heq : n - K.card + J.card = (n - K.card - J.card) + 2 * J.card := by omega
      rw [heq, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [hpow]; ring
  have hrhs_add : (∑ J ∈ K.powerset,
      (-1 : ℤ) ^ (K.card - J.card) *
        (((J.card : ℤ) + 2) * (hatFactorial (alphaOp (tauSet n J)) : ℤ))) =
      (∑ J ∈ K.powerset, (-1 : ℤ) ^ (K.card - J.card) *
        (((J.card : ℤ) + 1) * (hatFactorial (alphaOp (tauSet n J)) : ℤ))) +
        ∑ J ∈ K.powerset,
          (-1 : ℤ) ^ (K.card - J.card) * (hatFactorial (alphaOp (tauSet n J)) : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    ring
  rw [hlhs_add, hrhs_add, hadd]

/-! ### Section 8, Remark 8.2: Composed bijection and twin corollaries for excedances -/

/-- Composed Riordan and mirror-palindromic bijection
$r(n, [2, n + 1] \setminus K) \xrightarrow{\sim} r(n, \tau_n(K))$. -/
noncomputable def exactExcedanceMirrorEquiv (n : ℕ) {K : Finset ℕ}
    (hK : K ⊆ Finset.Icc 2 (n + 1)) :
    {σ // σ ∈ exactExcedanceSet n (Finset.Icc 2 (n + 1) \ K)} ≃
      {σ // σ ∈ exactExcedanceSet n (tauSet n K)} :=
  (exactExcedanceEquivExactDescent n (Finset.Icc 2 (n + 1) \ K)).trans
    ((exactDescentMirrorEquiv n hK).trans (exactExcedanceEquivExactDescent n (tauSet n K)).symm)

/-- Mirror-palindromic cardinality equality for exact excedance-top sets:
$|r(n, [2, n + 1] \setminus K)| = |r(n, \tau_n(K))|$. -/
theorem card_exactExcedanceSet_sdiff_eq_tauSet (n : ℕ) {K : Finset ℕ}
    (hK : K ⊆ Finset.Icc 2 (n + 1)) :
    (exactExcedanceSet n (Finset.Icc 2 (n + 1) \ K)).card =
      (exactExcedanceSet n (tauSet n K)).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (exactExcedanceMirrorEquiv n hK)

/-- Full 12-way combinatorial sums equality for exact excedance-top sets:
$|r(n, [2, n + 1] \setminus K)| = |r(n, \tau_n(K))|$ and all 12 alternating sums agree. -/
theorem card_exactExcedanceSet_sdiff_eq_all_sums (n : ℕ) {K : Finset ℕ}
    (hK : K ⊆ Finset.Icc 2 (n + 1)) :
    let q1 : ℤ := ((exactExcedanceSet n (Finset.Icc 2 (n + 1) \ K)).card : ℤ)
    let q2 : ℤ := ∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
      (-1 : ℤ) ^ (Finset.Icc 2 (n + 1) \ (K ∪ J)).card * (hatFactorial (alphaOp J) : ℤ)
    let q3 : ℤ := ∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
      (-1 : ℤ) ^ (n - (K ∪ J).card) * (hatFactorial (alphaOp J) : ℤ)
    let q4 : ℤ := ∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
      (-1 : ℤ) ^ (n - (tauSet n K ∪ tauSet n J).card) * (hatFactorial (alphaOp J) : ℤ)
    let q5 : ℤ := ∑ J ∈ (Finset.Icc 2 (n + 1)).powerset.filter
        (fun J ↦ tauSet n J ⊆ Finset.Icc 2 (n + 1) \ tauSet n K),
      (-1 : ℤ) ^ (n - (tauSet n K ∪ tauSet n J).card) * (hatFactorial (alphaOp J) : ℤ)
    let q6 : ℤ := ∑ S ∈ (Finset.Icc 2 (n + 1) \ tauSet n K).powerset,
      (-1 : ℤ) ^ (n - (tauSet n K ∪ S).card) * (hatFactorial (alphaOp (tauSet n S)) : ℤ)
    let q7 : ℤ := ∑ S ∈ (tauSet n K).powerset,
      (-1 : ℤ) ^ (tauSet n K \ S).card * (hatFactorial (alphaOp S) : ℤ)
    let q8 : ℤ := ∑ J ∈ (Finset.Icc 2 (n + 1)).powerset.filter
        (fun J ↦ tauSet n J ⊆ tauSet n K),
      (-1 : ℤ) ^ (tauSet n K \ tauSet n J).card * (hatFactorial (alphaOp (tauSet n J)) : ℤ)
    let q9 : ℤ := ∑ J ∈ K.powerset,
      (-1 : ℤ) ^ (tauSet n K \ tauSet n J).card * (hatFactorial (alphaOp (tauSet n J)) : ℤ)
    let q10 : ℤ := ∑ J ∈ K.powerset,
      (-1 : ℤ) ^ (K \ J).card * (hatFactorial (alphaOp (tauSet n J)) : ℤ)
    let q11 : ℤ := ∑ J ∈ (Finset.Icc 2 (n + 1)).powerset.filter (fun J ↦ tauSet n J ⊆ K),
      (-1 : ℤ) ^ (K \ tauSet n J).card * (hatFactorial (alphaOp J) : ℤ)
    let q12 : ℤ := ((exactExcedanceSet n (tauSet n K)).card : ℤ)
    ∀ q ∈ [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12], q = q1 := by
  intro q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q hq
  have hbridge1 : ((exactExcedanceSet n (Finset.Icc 2 (n + 1) \ K)).card : ℤ) =
      ((exactDescentSet n (Finset.Icc 2 (n + 1) \ K)).card : ℤ) := by
    exact_mod_cast card_exactExcedanceSet_eq_card_exactDescentSet n (Finset.Icc 2 (n + 1) \ K)
  have hbridge12 : ((exactExcedanceSet n (tauSet n K)).card : ℤ) =
      ((exactDescentSet n (tauSet n K)).card : ℤ) := by
    exact_mod_cast card_exactExcedanceSet_eq_card_exactDescentSet n (tauSet n K)
  have hmain := card_exactDescentSet_sdiff_eq_all_sums n hK
  have hstep : ∀ x ∈ [q2, q3, q4, q5, q6, q7, q8, q9, q10, q11], x = q1 := fun x hx ↦
    (hmain x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto)).trans
      hbridge1.symm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact hstep _ (by simp)
  · exact hstep _ (by simp)
  · exact hstep _ (by simp)
  · exact hstep _ (by simp)
  · exact hstep _ (by simp)
  · exact hstep _ (by simp)
  · exact hstep _ (by simp)
  · exact hstep _ (by simp)
  · exact hstep _ (by simp)
  · exact hstep _ (by simp)
  · exact hbridge12.trans ((hmain _ (by simp)).trans hbridge1.symm)

/-- Exact excedance-top level invariance under upper augmentation:
$|r(n + 1, [2, n + 2] \setminus K^{\max})| = |r(n, [2, n + 1] \setminus K)|$. -/
theorem card_exactExcedanceSet_succ_sdiff_withMaxElem (n : ℕ) (K : Finset ℕ) :
    (exactExcedanceSet (n + 1) (Finset.Icc 2 (n + 2) \ withMaxElem n K)).card =
      (exactExcedanceSet n (Finset.Icc 2 (n + 1) \ K)).card := by
  rw [card_exactExcedanceSet_eq_card_exactDescentSet,
    card_exactExcedanceSet_eq_card_exactDescentSet]
  exact card_exactDescentSet_succ_sdiff_withMaxElem n K

/-- Sequential combinatorial sums chain for exact excedance-top sets:
$|r(n + 1, [2, n + 2] \setminus K)| = \dots = |r(n + 1, \tau_{n+1}(K))|$. -/
theorem card_exactExcedanceSet_succ_sdiff_eq_sequential_sums (n : ℕ) {K : Finset ℕ}
    (hK : K ⊆ Finset.Icc 2 (n + 1)) :
    let q1 : ℤ := ((exactExcedanceSet (n + 1) (Finset.Icc 2 (n + 2) \ K)).card : ℤ)
    let q2 : ℤ := ∑ J ∈ (Finset.Icc 2 (n + 1) \ K).powerset,
      (-1 : ℤ) ^ (n - K.card - J.card) *
        ((hatFactorial (alphaOp (withMaxElem n J)) : ℤ) - (hatFactorial (alphaOp J) : ℤ))
    let q3 : ℤ := ∑ J ∈ (Finset.Icc 2 (n + 1) \ tauSet n K).powerset,
      (-1 : ℤ) ^ (n - K.card - J.card) *
        ((hatFactorial (alphaOp (tauSet n (withMinElem J))) : ℤ) -
          (hatFactorial (alphaOp (tauSet n J)) : ℤ))
    let q4 : ℤ := ∑ J ∈ K.powerset,
      (-1 : ℤ) ^ (K.card - J.card) * (hatFactorial (alphaOp (tauSet (n + 1) J)) : ℤ)
    let q5 : ℤ := ∑ J ∈ K.powerset,
      (-1 : ℤ) ^ (K.card - J.card) *
        (((J.card : ℤ) + 1) * (hatFactorial (alphaOp (tauSet n J)) : ℤ))
    let q6 : ℤ := ((exactExcedanceSet (n + 1) (tauSet (n + 1) K)).card : ℤ)
    ∀ q ∈ [q1, q2, q3, q4, q5, q6], q = q1 := by
  intro q1 q2 q3 q4 q5 q6 q hq
  have hbridge1 : ((exactExcedanceSet (n + 1) (Finset.Icc 2 (n + 2) \ K)).card : ℤ) =
      ((exactDescentSet (n + 1) (Finset.Icc 2 (n + 2) \ K)).card : ℤ) := by
    exact_mod_cast card_exactExcedanceSet_eq_card_exactDescentSet (n + 1)
      (Finset.Icc 2 (n + 2) \ K)
  have hbridge6 : ((exactExcedanceSet (n + 1) (tauSet (n + 1) K)).card : ℤ) =
      ((exactDescentSet (n + 1) (tauSet (n + 1) K)).card : ℤ) := by
    exact_mod_cast card_exactExcedanceSet_eq_card_exactDescentSet (n + 1) (tauSet (n + 1) K)
  have hmain := card_exactDescentSet_succ_sdiff_eq_sequential_sums n hK
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact (hmain _ (List.mem_cons_of_mem _ List.mem_cons_self)).trans hbridge1.symm
  · exact (hmain _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))).trans hbridge1.symm
  · exact (hmain _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)))).trans hbridge1.symm
  · exact (hmain _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))).trans hbridge1.symm
  · exact hbridge6.trans ((hmain _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)))))).trans hbridge1.symm)

/-! ### Joint intended-domain non-vacuity witnesses -/

/-- `multivariateEulerianPoly R n` fails `IsStrictlyInAllVars` over any commutative semiring due to
the ghost variable `0 : Fin (n + 1)` ($x_1$). -/
theorem not_isStrictlyInAllVars_multivariateEulerianPoly (R : Type*) [CommSemiring R]
    (n : ℕ) : ¬ IsStrictlyInAllVars (multivariateEulerianPoly R n) := by
  rw [isStrictlyInAllVars_iff]
  intro h
  have h0 : (0 : Fin (n + 1)) ∈ (multivariateEulerianPoly R n).vars := by rw [h]; simp
  exact zero_notMem_vars_multivariateEulerianPoly R n h0

/-- Joint intended-domain non-vacuity witness: `activeEulerianPoly ℝ 3` (in $3$ active variables)
jointly satisfies strict variable appearance, monomialmaximality, completeness,
degree-completeness, nonzero constant evaluation, and mirrorpalindromicity, while
`multivariateEulerianPoly ℝ 3` has ghost variable `0`. -/
theorem activeEulerianPoly_real_three_joint_witness :
    IsStrictlyInAllVars (activeEulerianPoly ℝ 3) ∧
      IsMonomialMaximal (activeEulerianPoly ℝ 3) ∧
      IsCompleteMultiaffine (activeEulerianPoly ℝ 3) ∧
      IsDegreeCompleteMultiaffine (activeEulerianPoly ℝ 3) ∧
      MvPolynomial.eval 0 (activeEulerianPoly ℝ 3) ≠ 0 ∧
      IsMirrorPalindromic (activeEulerianPoly ℝ 3) ∧
      ¬ IsStrictlyInAllVars (multivariateEulerianPoly ℝ 3) := by
  have hev0 : MvPolynomial.eval 0 (activeEulerianPoly ℝ 3) ≠ 0 := by
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, ← finsetExponent_empty]
    exact (isCompleteMultiaffine_iff.mp (isCompleteMultiaffine_activeEulerianPoly ℝ 3)).2 ∅
  exact ⟨isStrictlyInAllVars_activeEulerianPoly ℝ 3,
    isMonomialMaximal_activeEulerianPoly ℝ 3,
    isCompleteMultiaffine_activeEulerianPoly ℝ 3,
    isDegreeCompleteMultiaffine_activeEulerianPoly ℝ 3,
    hev0,
    isMirrorPalindromic_activeEulerianPoly_real 3,
    not_isStrictlyInAllVars_multivariateEulerianPoly ℝ 3⟩

/-- Joint witness for the 3-variable counterexample: `counterexamplePoly` satisfies all hypotheses
(multiaffine, strictly in all 3 variables, monomialmaximal, complete, degree-complete, nonzero at
$0$), yet is not mirrorpalindromic. -/
theorem counterexamplePoly_joint_witness :
    IsStrictlyInAllVars counterexamplePoly ∧
      IsMonomialMaximal counterexamplePoly ∧
      IsCompleteMultiaffine counterexamplePoly ∧
      IsDegreeCompleteMultiaffine counterexamplePoly ∧
      MvPolynomial.eval 0 counterexamplePoly ≠ 0 ∧
      ¬ IsMirrorPalindromic counterexamplePoly := by
  have hev0 : MvPolynomial.eval 0 counterexamplePoly ≠ 0 := by
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, ← finsetExponent_empty]
    exact (isCompleteMultiaffine_iff.mp isCompleteMultiaffine_counterexamplePoly).2 ∅
  exact ⟨isStrictlyInAllVars_counterexamplePoly,
    isMonomialMaximal_counterexamplePoly,
    isCompleteMultiaffine_counterexamplePoly,
    isDegreeCompleteMultiaffine_counterexamplePoly,
    hev0,
    not_isMirrorPalindromic_counterexamplePoly⟩

end Papers.arxiv_2601_15527
