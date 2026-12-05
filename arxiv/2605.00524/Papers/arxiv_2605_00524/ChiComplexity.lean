module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Stan van Hoesel, Valentin
   Michaux, "Optimization and complexity of inertia-type bounds on the independence and
   chromatic numbers of graph powers", arXiv:2605.00524, https://arxiv.org/abs/2605.00524.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.HyperplaneArrangement.FaceSampling
public import PaperLib.Geometry.HyperplaneArrangement.Regions
public import Papers.arxiv_2605_00524.Preliminaries

/-!
# Complexity of the Second Inertia-Type Bound on $\chi_k(G)$ (`arXiv:2605.00524v3`)

This module formalizes post-spectrum sorting/grouping, Corollary 4.3, Theorem 4.6, and
Appendix B.2.1 of Aida Abiad, Stan van Hoesel, and Valentin Michaux, *Optimization and complexity
of inertia-type bounds on the independence and chromatic numbers of graph powers*
(`arXiv:2605.00524v3`):

1. **Spectral sorting and grouping**:
   `sortAndGroupSpectrumCost` sorts eigenvalues descending (`≥`) via
   `HyperplaneArrangement.mergeSortCost` and performs linear run-length grouping, recovering
   `(G.distinctEig, G.distinctEigMult)` from `List.ofFn G.adjEigenvalues` in
   $\mathcal{O}(n \log n)$ operations.
2. **Polynomial time for fixed $k$ (Proposition 4.1 & Corollary 4.3)**:
   the trace-zero subspace `traceZeroSubspace` has dimension $k$ (for nonempty graphs),
   inducing a hyperplane arrangement `chiInducedArrangement` whose face and region
   counts obey Buck's bounds via `HyperplaneArrangement.card_face_le` and
   `HyperplaneArrangement.card_faceOfDim_top_le`. Calling
   `HyperplaneArrangement.sampleArrangementCost (k + 1)` gives `chiSolveFixedKCost`,
   proved exact (`G.chiSolveFixedK k = G.chiInertiaPolyOpt k`) in polynomial time.
3. **Linear-time algorithm for $k = 1$ (Theorem 4.6 & Appendix B.2.1)**:
   exact closed-form formula `chiInertiaPolyOpt_one`, together with
   `chiSolveOneCost` in `≤ 4 * (θ.length + 1)` ops (`≤ 4` from sign counts).
4. **Concrete `[Nontrivial]` witnesses**: $K_3$, $C_4$, and $P_3$.

## Main declarations

* **Spectral preprocessing**: `sortAndGroupSpectrumCost`,
  `sortAndGroupSpectrumCost_def`, `sortAndGroupSpectrumCost_ops_le`,
  `sortAndGroupSpectrumCost_adjEigenvalues_eq_ofFn`.
* **Fixed-$k$ arrangement and solver**: `traceZeroLin`,
  `traceZeroSubspace`, `finrank_traceZeroSubspace_eq`,
  `finrank_traceZeroSubspace_le`, `chiInducedArrangement`,
  `card_pos_neg_const_on_face`, `card_face_chiInducedArrangement_le`,
  `card_faceOfDim_chiInducedArrangement_le`, `chiSolveFixedKCost`,
  `chiSolveFixedK`, `chiSolveFixedKOps`, `chiFixedKCoeff`,
  `chiFixedKExp`, `chiSolveFixedK_eq`, `chiSolveFixedKOps_le`.
* **Degree-one algorithm**: `chiInertiaPolyOpt_bot`,
  `chiInertiaPolyOpt_one_bot`, `chiInertiaPolyOpt_one_of_exists_adj`,
  `chiInertiaPolyOpt_one`, `chiSolveOneCountsCost`,
  `chiSolveOneCost`, `chiSolveOne`,
  `chiSolveOneCountsCost_ops_le`, `chiSolveOneCost_ops_le`,
  `chiSolveOne_eq`.
* **Concrete witnesses**: `sortAndGroup_completeGraph_fin_three`,
  `chiSolveOne_completeGraph_fin_three`,
  `chiInertiaPolyOpt_cycleGraph_four_one`,
  `chiSolveOne_pathGraph_three`.

## Source correspondence

* `FinalPaper.tex` (`arXiv:2605.00524v3`):
  - Section 4.1 (Spectral sorting and grouping):
    `sortAndGroupSpectrumCost`, `sortAndGroupSpectrumCost_ops_le`,
    `sortAndGroupSpectrumCost_adjEigenvalues_eq_ofFn`.
  - Section 4.2, Proposition 4.1 & Corollary 4.3 (Fixed-$k$ polynomial-time algorithm for
    $\nu_k(G)$):
    `traceZeroSubspace`, `finrank_traceZeroSubspace_le`,
    `chiInducedArrangement`, `card_face_chiInducedArrangement_le`,
    `card_faceOfDim_chiInducedArrangement_le`, `chiSolveFixedKCost`,
    `chiSolveFixedK_eq`, `chiSolveFixedKOps_le`.
  - Section 4.3 & Appendix B.2.1, Theorem 4.6 (Linear-time algorithm for $k = 1$):
    `chiInertiaPolyOpt_one`, `chiSolveOneCountsCost`,
    `chiSolveOneCost`, `chiSolveOneCost_ops_le`,
    `chiSolveOne_eq`.
-/

@[expose] public section

open scoped Finset Matrix Polynomial

namespace Papers.arxiv_2605_00524

open SimpleGraph

/-! ### 1. Spectral Sorting and Grouping -/

section SpectralPreprocessing

/-- Auxiliary linear run-length grouping on a descending real list, tracking comparison steps. -/
noncomputable def groupRunsAux : ℝ → ℕ → List ℝ → List (ℝ × ℕ) × ℕ
  | cur, cnt, [] => ([(cur, cnt)], 0)
  | cur, cnt, x :: xs =>
    let rest :=
      if x = cur then groupRunsAux cur (cnt + 1) xs
      else
        let r := groupRunsAux x 1 xs
        ((cur, cnt) :: r.1, r.2)
    (rest.1, rest.2 + 1)

/-- Linear run-length grouping of a sorted real list into `(value, multiplicity)` pairs. -/
noncomputable def groupRunsCost : List ℝ → List (ℝ × ℕ) × ℕ
  | [] => ([], 0)
  | x :: xs => groupRunsAux x 1 xs

private lemma groupRunsAux_ops_le :
    ∀ (cur : ℝ) (cnt : ℕ) (xs : List ℝ), (groupRunsAux cur cnt xs).2 ≤ xs.length
  | _, _, [] => by simp [groupRunsAux]
  | cur, cnt, x :: xs => by
    simp only [groupRunsAux, List.length_cons]
    split_ifs
    · have ih := groupRunsAux_ops_le cur (cnt + 1) xs; omega
    · have ih := groupRunsAux_ops_le x 1 xs; omega

private lemma groupRunsCost_ops_le (xs : List ℝ) : (groupRunsCost xs).2 ≤ xs.length := by
  cases xs with
  | nil => simp [groupRunsCost]
  | cons x xs => exact (groupRunsAux_ops_le x 1 xs).trans (Nat.le_succ _)

private lemma mem_groupRunsAux_fst_iff :
    ∀ (cur : ℝ) (cnt : ℕ) (xs : List ℝ) (θ : ℝ),
      θ ∈ (groupRunsAux cur cnt xs).1.map Prod.fst ↔ θ = cur ∨ θ ∈ xs
  | cur, cnt, [], θ => by simp [groupRunsAux]
  | cur, cnt, x :: xs, θ => by
    simp only [groupRunsAux, List.mem_cons]
    split_ifs with h
    · rw [mem_groupRunsAux_fst_iff cur (cnt + 1) xs θ, h]; tauto
    · simp only [List.map_cons, List.mem_cons, mem_groupRunsAux_fst_iff x 1 xs θ]

private lemma groupRunsAux_pairwise_gt :
    ∀ (cur : ℝ) (cnt : ℕ) (xs : List ℝ),
      (cur :: xs).Pairwise (· ≥ ·) →
      ((groupRunsAux cur cnt xs).1.map Prod.fst).Pairwise (· > ·)
  | cur, cnt, [], _ => by simp [groupRunsAux]
  | cur, cnt, x :: xs, hp => by
    simp only [groupRunsAux]
    split_ifs with h
    · exact groupRunsAux_pairwise_gt cur (cnt + 1) xs (List.Pairwise.cons
        (fun y hy ↦ List.rel_of_pairwise_cons hp (List.mem_cons_of_mem x hy)) hp.tail.tail)
    · have hgt : cur > x :=
        lt_of_le_of_ne (List.rel_of_pairwise_cons hp List.mem_cons_self) h
      refine List.Pairwise.cons (fun z hz ↦ ?_) (groupRunsAux_pairwise_gt x 1 xs hp.tail)
      rcases (mem_groupRunsAux_fst_iff x 1 xs z).mp hz with rfl | hzx
      · exact hgt
      · exact lt_of_le_of_lt (List.rel_of_pairwise_cons hp.tail hzx) hgt

private lemma groupRunsAux_count :
    ∀ (cur : ℝ) (cnt : ℕ) (xs : List ℝ),
      (cur :: xs).Pairwise (· ≥ ·) →
      ∀ (θ : ℝ) (m : ℕ), (θ, m) ∈ (groupRunsAux cur cnt xs).1 →
        m = (if θ = cur then cnt else 0) + xs.count θ
  | cur, cnt, [], _, θ, m, hmem => by
    simp only [groupRunsAux, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩; simp
  | cur, cnt, x :: xs, hp, θ, m, hmem => by
    simp only [groupRunsAux] at hmem
    split_ifs at hmem with h
    · have hp' : (cur :: xs).Pairwise (· ≥ ·) := List.Pairwise.cons
        (fun y hy ↦ List.rel_of_pairwise_cons hp (List.mem_cons_of_mem x hy)) hp.tail.tail
      have ih := groupRunsAux_count cur (cnt + 1) xs hp' θ m hmem
      rw [ih, h]
      by_cases hθ : θ = cur
      · simp [hθ, List.count_cons_self]; omega
      · simp [hθ, List.count_cons_of_ne (Ne.symm hθ)]
    · have hgt : cur > x :=
        lt_of_le_of_ne (List.rel_of_pairwise_cons hp List.mem_cons_self) h
      rcases List.mem_cons.mp hmem with hhead | htail
      · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
        have hnot : θ ∉ xs := fun hy ↦ not_lt_of_ge (List.rel_of_pairwise_cons hp.tail hy) hgt
        simp [List.count_cons_of_ne h, List.count_eq_zero.mpr hnot]
      · have ih := groupRunsAux_count x 1 xs hp.tail θ m htail
        have hmem_fst : θ ∈ (groupRunsAux x 1 xs).1.map Prod.fst :=
          List.mem_map.mpr ⟨(θ, m), htail, rfl⟩
        have hne_cur : θ ≠ cur := by
          rcases (mem_groupRunsAux_fst_iff x 1 xs θ).mp hmem_fst with rfl | hzx
          · exact ne_of_lt hgt
          · exact ne_of_lt (lt_of_le_of_lt (List.rel_of_pairwise_cons hp.tail hzx) hgt)
        rw [ih]; simp only [hne_cur, ↓reduceIte, zero_add]
        by_cases hθx : θ = x
        · simp [hθx, List.count_cons_self]; omega
        · simp [hθx, List.count_cons_of_ne (Ne.symm hθx)]

/-- Sort real eigenvalues descending (`≥`) via `HyperplaneArrangement.mergeSortCost` and group
equal consecutive eigenvalues into `(θ_j, m_j)` pairs, returning both list and op count. -/
noncomputable def sortAndGroupSpectrumCost (eigs : List ℝ) : List (ℝ × ℕ) × ℕ :=
  let sorted := HyperplaneArrangement.mergeSortCost (fun a b : ℝ ↦ decide (b ≤ a)) eigs
  let grouped := groupRunsCost sorted.1
  (grouped.1, sorted.2 + grouped.2)

/-- Definitional unfolding of `sortAndGroupSpectrumCost`. -/
theorem sortAndGroupSpectrumCost_def (eigs : List ℝ) :
    sortAndGroupSpectrumCost eigs =
      let sorted := HyperplaneArrangement.mergeSortCost (fun a b : ℝ ↦ decide (b ≤ a)) eigs
      let grouped := groupRunsCost sorted.1
      (grouped.1, sorted.2 + grouped.2) := rfl

/-- Exact $\mathcal{O}(n \log n)$ operation bound for `sortAndGroupSpectrumCost`. -/
theorem sortAndGroupSpectrumCost_ops_le (eigs : List ℝ) :
    (sortAndGroupSpectrumCost eigs).2 ≤
      5 * (eigs.length + 1) * (Nat.clog 2 (eigs.length + 1) + 1) := by
  rw [sortAndGroupSpectrumCost_def]; dsimp only
  set sorted := HyperplaneArrangement.mergeSortCost (fun a b : ℝ ↦ decide (b ≤ a)) eigs
  have hsort := HyperplaneArrangement.mergeSortCost_ops_le (fun a b : ℝ ↦ decide (b ≤ a)) eigs
  have hgrp : (groupRunsCost sorted.1).2 ≤ (eigs.length + 1) * (Nat.clog 2 (eigs.length + 1) + 1) :=
    calc (groupRunsCost sorted.1).2 ≤ sorted.1.length := groupRunsCost_ops_le sorted.1
      _ = eigs.length := (HyperplaneArrangement.mergeSortCost_perm _ eigs).length_eq
      _ ≤ (eigs.length + 1) * 1 := by omega
      _ ≤ (eigs.length + 1) * (Nat.clog 2 (eigs.length + 1) + 1) :=
          Nat.mul_le_mul_left _ (Nat.succ_pos _)
  linarith

/-- Exact recovery of `(G.distinctEig, G.distinctEigMult)` from `List.ofFn G.adjEigenvalues`
via `sortAndGroupSpectrumCost`. -/
theorem sortAndGroupSpectrumCost_adjEigenvalues_eq_ofFn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (sortAndGroupSpectrumCost (List.ofFn G.adjEigenvalues)).1 =
      List.ofFn fun j : Fin (numDistinctEigenvalues G) ↦
        (distinctEig G j, distinctEigMult G j) := by
  rw [sortAndGroupSpectrumCost_def]; dsimp only
  set sorted := HyperplaneArrangement.mergeSortCost (fun a b : ℝ ↦ decide (b ≤ a))
    (List.ofFn G.adjEigenvalues)
  have hperm : sorted.1.Perm (List.ofFn G.adjEigenvalues) :=
    HyperplaneArrangement.mergeSortCost_perm _ _
  have hpair_ge : sorted.1.Pairwise (· ≥ ·) :=
    HyperplaneArrangement.mergeSortCost_sorted (α := ℝᵒᵈ)
      (le := fun a b : ℝᵒᵈ ↦ decide ((OrderDual.ofDual b : ℝ) ≤ OrderDual.ofDual a))
      (fun a b ↦ by simp) (List.ofFn G.adjEigenvalues)
  rcases hso : sorted.1 with _ | ⟨x, xs⟩
  · have hlen := hperm.length_eq
    rw [hso, List.length_nil, List.length_ofFn] at hlen
    have hnum0 : numDistinctEigenvalues G = 0 := by have := numDistinctEigenvalues_le_card G; omega
    change ([] : List (ℝ × ℕ)) = _
    exact (List.eq_nil_of_length_eq_zero (by simp [hnum0])).symm
  · have hpair_x : (x :: xs).Pairwise (· ≥ ·) := hso ▸ hpair_ge
    change (groupRunsAux x 1 xs).1 = _
    have hfst_gt : ((groupRunsAux x 1 xs).1.map Prod.fst).Pairwise (· > ·) :=
      groupRunsAux_pairwise_gt x 1 xs hpair_x
    have hfst_nodup : ((groupRunsAux x 1 xs).1.map Prod.fst).Nodup :=
      (hfst_gt.imp fun {a b} h ↦ ne_of_gt h).nodup
    have hmem_fst : ∀ θ : ℝ,
        θ ∈ (groupRunsAux x 1 xs).1.map Prod.fst ↔ θ ∈ distinctEigenvaluesList G := fun θ ↦ by
      rw [mem_groupRunsAux_fst_iff, ← List.mem_cons, ← hso, hperm.mem_iff, List.mem_ofFn,
        mem_distinctEigenvaluesList_iff G, G.spectrumMultiset_eq_map_adjEigenvalues,
        Multiset.mem_map]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩
    have hm_eq : (((groupRunsAux x 1 xs).1.map Prod.fst : List ℝ) : Multiset ℝ) =
        (distinctEigenvaluesList G : Multiset ℝ) := by
      rw [Multiset.Nodup.ext (Multiset.coe_nodup.mpr hfst_nodup)
        (Multiset.coe_nodup.mpr (distinctEigenvaluesList_nodup G))]
      intro θ; simpa using hmem_fst θ
    have hfst_eq : (groupRunsAux x 1 xs).1.map Prod.fst = distinctEigenvaluesList G :=
      (Multiset.coe_eq_coe.mp hm_eq).eq_of_pairwise
        (fun _ _ _ _ h1 h2 ↦ (asymm h1 h2).elim) hfst_gt (distinctEigenvaluesList_pairwise_gt G)
    have hlen_eq : (groupRunsAux x 1 xs).1.length = numDistinctEigenvalues G := by
      rw [numDistinctEigenvalues_def G, ← hfst_eq, List.length_map]
    refine List.ext_getElem (hlen_eq.trans (List.length_ofFn).symm) fun idx hidx1 _ ↦ ?_
    have hj : idx < numDistinctEigenvalues G := hlen_eq ▸ hidx1
    let p := (groupRunsAux x 1 xs).1[idx]
    have hp_fst : p.1 = distinctEig G ⟨idx, hj⟩ := by
      rw [distinctEig_def G, ← List.getElem_map (f := Prod.fst)]
      exact List.getElem_of_eq hfst_eq (by simpa using hidx1)
    have hp_cnt := groupRunsAux_count x 1 xs hpair_x p.1 p.2 (List.getElem_mem hidx1)
    have hcnt_all : (if p.1 = x then 1 else 0) + xs.count p.1 = (x :: xs).count p.1 := by
      by_cases hpx : p.1 = x
      · simp [hpx, List.count_cons_self]; omega
      · simp [hpx, List.count_cons_of_ne (Ne.symm hpx)]
    have hcnt_eig : (List.ofFn G.adjEigenvalues).count p.1 = G.eigenvalueMultiplicity p.1 := by
      rw [G.eigenvalueMultiplicity_eq_card_filter_adjEigenvalues, List.count_ofFn]
    have hp_snd : p.2 = distinctEigMult G ⟨idx, hj⟩ := by
      rw [hp_cnt, hcnt_all, ← hso, hperm.count_eq, hcnt_eig, distinctEigMult_def G, hp_fst]
    simp only [List.getElem_ofFn]; exact Prod.ext hp_fst hp_snd

end SpectralPreprocessing

/-! ### 2. Polynomial Time for Fixed $k$ (Corollary 4.3) -/

section FixedK

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The trace linear functional $a \mapsto \sum_{j=0}^d m_j \sum_{r=0}^k a_r \theta_j^r$. -/
noncomputable def traceZeroLin (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ where
  toFun a := ∑ j : Fin (numDistinctEigenvalues G),
    (distinctEigMult G j : ℝ) * ∑ r : Fin (k + 1), a r * (distinctEig G j) ^ r.1
  map_add' _ _ := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c a := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : ∑ r : Fin (k + 1), c * a r * (distinctEig G j) ^ r.1 =
        c * ∑ r : Fin (k + 1), a r * (distinctEig G j) ^ r.1 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ mul_assoc c _ _
    rw [h1]; ring

/-- Definitional unfolding of `traceZeroLin`. -/
theorem traceZeroLin_apply (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (a : Fin (k + 1) → ℝ) :
    traceZeroLin G k a = ∑ j : Fin (numDistinctEigenvalues G),
      (distinctEigMult G j : ℝ) * ∑ r : Fin (k + 1), a r * (distinctEig G j) ^ r.1 := rfl

/-- `G.traceZeroLin k a` equals $\sum_i p_a(\lambda_i)$ for $p_a = \mathrm{coeffPoly}\;a$. -/
theorem traceZeroLin_eq_sum_eval (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (a : Fin (k + 1) → ℝ) :
    traceZeroLin G k a =
      ∑ i : Fin (Fintype.card V), (coeffPoly a).eval (G.adjEigenvalues i) := by
  rw [traceZeroLin_apply, sum_eval_adjEigenvalues_eq_sum_distinctEig G (coeffPoly a)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_coeffPoly]

/-- Evaluating `G.traceZeroLin k` on $e_0$ gives $|V|$. -/
theorem traceZeroLin_single_zero (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    traceZeroLin G k (Pi.single (0 : Fin (k + 1)) (1 : ℝ)) = (Fintype.card V : ℝ) := by
  let e₀ : Fin (k + 1) → ℝ := Pi.single 0 1
  change traceZeroLin G k e₀ = _
  rw [traceZeroLin_apply]
  have hsum : ∀ j : Fin (numDistinctEigenvalues G),
      (∑ r : Fin (k + 1), e₀ r * (distinctEig G j) ^ r.1) = 1 := fun j ↦ by
    rw [Finset.sum_eq_single 0]
    · simp [e₀]
    · intro r _ hr; simp [e₀, hr]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  simp_rw [hsum, mul_one]; exact_mod_cast sum_distinctEigMult G

/-- The trace-zero linear subspace $\{a \in \mathbb{R}^{k+1} : \sum_i p_a(\lambda_i) = 0\}$. -/
noncomputable def traceZeroSubspace (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    Submodule ℝ (Fin (k + 1) → ℝ) :=
  LinearMap.ker (traceZeroLin G k)

/-- Definitional unfolding of `traceZeroSubspace`. -/
theorem traceZeroSubspace_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    traceZeroSubspace G k = LinearMap.ker (traceZeroLin G k) := rfl

/-- Membership in `G.traceZeroSubspace k` coincides with the trace-zero condition on
`coeffPoly a`. -/
@[simp, grind =]
theorem mem_traceZeroSubspace_iff (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (a : Fin (k + 1) → ℝ) :
    a ∈ traceZeroSubspace G k ↔
      ∑ i : Fin (Fintype.card V), (coeffPoly a).eval (G.adjEigenvalues i) = 0 := by
  rw [traceZeroSubspace_def, LinearMap.mem_ker, traceZeroLin_eq_sum_eval]

/-- For every nonempty finite graph, `Module.finrank ℝ (G.traceZeroSubspace k) = k`. -/
theorem finrank_traceZeroSubspace_eq [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    Module.finrank ℝ (traceZeroSubspace G k) = k := by
  have hne : traceZeroLin G k ≠ 0 := fun h0 ↦ by
    have he := congrArg (fun f ↦ f (Pi.single (0 : Fin (k + 1)) (1 : ℝ))) h0
    rw [traceZeroLin_single_zero, LinearMap.zero_apply] at he
    exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) he
  obtain ⟨v, hv⟩ : ∃ v : Fin (k + 1) → ℝ, traceZeroLin G k v ≠ 0 := by
    by_contra h; push Not at h; exact hne (LinearMap.ext h)
  have htop : LinearMap.range (traceZeroLin G k) = ⊤ := Submodule.eq_top_iff'.mpr fun r ↦
    ⟨(r / traceZeroLin G k v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker (traceZeroLin G k)
  rw [htop, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
  rw [traceZeroSubspace_def]; omega

/-- For every nonempty finite graph, `Module.finrank ℝ (G.traceZeroSubspace k) ≤ k`. -/
theorem finrank_traceZeroSubspace_le [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    Module.finrank ℝ (traceZeroSubspace G k) ≤ k :=
  (finrank_traceZeroSubspace_eq G k).le

/-- Linear evaluation functional $a \mapsto p_a(\theta)$ on $\mathbb{R}^{k+1}$. -/
noncomputable def evalEigLin (θ : ℝ) (k : ℕ) : (Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ where
  toFun a := ∑ r : Fin (k + 1), a r * θ ^ r.1
  map_add' _ _ := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply]

/-- The central hyperplane arrangement induced on `G.traceZeroSubspace k` by the linear forms
$a \mapsto p_a(\theta_j)$ for $j \in \mathrm{Fin}\,(G.\mathrm{numDistinctEigenvalues})$. -/
noncomputable def chiInducedArrangement (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    Fin (numDistinctEigenvalues G) → (↥(traceZeroSubspace G k) →ₗ[ℝ] ℝ) × ℝ :=
  fun j ↦ ((evalEigLin (distinctEig G j) k).comp (traceZeroSubspace G k).subtype, 0)

/-- Evaluation of the $j$-th hyperplane of `G.chiInducedArrangement k` at `a`. -/
@[simp, grind =]
theorem eval_chiInducedArrangement (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (j : Fin (numDistinctEigenvalues G)) (a : ↥(traceZeroSubspace G k)) :
    HyperplaneArrangement.eval (chiInducedArrangement G k j) a =
      (coeffPoly a.1).eval (distinctEig G j) := by
  rw [chiInducedArrangement, HyperplaneArrangement.eval_mk, LinearMap.comp_apply,
    Submodule.coe_subtype, sub_zero, eval_coeffPoly]; rfl

/-- On every face of `G.chiInducedArrangement k`, $n_+(p_a)$ and $n_-(p_a)$ are constant. -/
theorem card_pos_neg_const_on_face (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (F : HyperplaneArrangement.Face (chiInducedArrangement G k))
    {a b : ↥(traceZeroSubspace G k)} (ha : a ∈ F.1) (hb : b ∈ F.1) :
    #{i : Fin (Fintype.card V) | 0 < (coeffPoly a.1).eval (G.adjEigenvalues i)} =
      #{i : Fin (Fintype.card V) | 0 < (coeffPoly b.1).eval (G.adjEigenvalues i)} ∧
    #{i : Fin (Fintype.card V) | (coeffPoly a.1).eval (G.adjEigenvalues i) < 0} =
      #{i : Fin (Fintype.card V) | (coeffPoly b.1).eval (G.adjEigenvalues i) < 0} := by
  have hs := (HyperplaneArrangement.signOfFace_eq_signVector ha).symm.trans
    (HyperplaneArrangement.signOfFace_eq_signVector hb)
  have hsgn : ∀ j : Fin (numDistinctEigenvalues G),
      SignType.sign ((coeffPoly a.1).eval (distinctEig G j)) =
        SignType.sign ((coeffPoly b.1).eval (distinctEig G j)) := fun j ↦ by
    simpa [HyperplaneArrangement.signVector_apply] using congrFun hs j
  refine ⟨?_, ?_⟩
  · rw [card_adjEigenvalues_eval_filter_eq_sum_distinctEig G (coeffPoly a.1) (fun x ↦ 0 < x),
      card_adjEigenvalues_eval_filter_eq_sum_distinctEig G (coeffPoly b.1) (fun x ↦ 0 < x)]
    simp_rw [Finset.sum_filter, ← sign_eq_one_iff, hsgn]
  · rw [card_adjEigenvalues_eval_filter_eq_sum_distinctEig G (coeffPoly a.1) (fun x ↦ x < 0),
      card_adjEigenvalues_eval_filter_eq_sum_distinctEig G (coeffPoly b.1) (fun x ↦ x < 0)]
    simp_rw [Finset.sum_filter, ← sign_eq_neg_one_iff, hsgn]

/-- Buck's total face bound for `G.chiInducedArrangement k`: at most
$\sum_{s=0}^k 2^s \binom{n}{s}$ faces. -/
theorem card_face_chiInducedArrangement_le [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    Fintype.card (HyperplaneArrangement.Face (chiInducedArrangement G k)) ≤
      ∑ s ∈ Finset.range (k + 1), 2 ^ s * (Fintype.card V).choose s := by
  have hbuck := HyperplaneArrangement.card_face_le (chiInducedArrangement G k)
  dsimp only at hbuck
  rw [Subsingleton.elim (Fintype.ofFinite (Fin (numDistinctEigenvalues G))) (Fin.fintype _),
    Fintype.card_fin, finrank_traceZeroSubspace_eq G k] at hbuck
  exact hbuck.trans (Finset.sum_le_sum fun s _ ↦
    Nat.mul_le_mul_left _ (Nat.choose_le_choose s (numDistinctEigenvalues_le_card G)))

/-- Buck's full-dimensional region bound for `G.chiInducedArrangement k`: at most
$\sum_{s=0}^k \binom{n}{s}$ regions of dimension $k$. -/
theorem card_faceOfDim_chiInducedArrangement_le [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    Fintype.card (HyperplaneArrangement.FaceOfDim (chiInducedArrangement G k) k) ≤
      ∑ s ∈ Finset.range (k + 1), (Fintype.card V).choose s := by
  have hbuck := HyperplaneArrangement.card_faceOfDim_top_le (chiInducedArrangement G k)
  dsimp only at hbuck
  rw [Subsingleton.elim (Fintype.ofFinite (Fin (numDistinctEigenvalues G))) (Fin.fintype _),
    Fintype.card_fin, finrank_traceZeroSubspace_eq G k] at hbuck
  exact hbuck.trans (Finset.sum_le_sum fun s _ ↦
    Nat.choose_le_choose s (numDistinctEigenvalues_le_card G))

/-- Evaluates trace, $n_+$, and $n_-$ for `a` on `(θ_j, m_j)` pairs. -/
noncomputable def evalFixedKPointCost (k : ℕ) (a : Fin (k + 1) → ℝ) :
    List (ℝ × ℕ) → (ℝ × ℕ × ℕ) × ℕ
  | [] => ((0, 0, 0), 0)
  | (θj, mj) :: rest =>
    let v := ∑ r : Fin (k + 1), a r * θj ^ r.1
    let rRest := evalFixedKPointCost k a rest
    ((rRest.1.1 + (mj : ℝ) * v, if 0 < v then rRest.1.2.1 + mj else rRest.1.2.1,
      if v < 0 then rRest.1.2.2 + mj else rRest.1.2.2), 3 * (k + 1) + 6 + rRest.2)

private lemma evalFixedKPointCost_ops_le (k : ℕ) (a : Fin (k + 1) → ℝ) :
    ∀ L : List (ℝ × ℕ), (evalFixedKPointCost k a L).2 ≤ (3 * (k + 1) + 6) * L.length
  | [] => by simp [evalFixedKPointCost]
  | _ :: rest => by
    simp only [evalFixedKPointCost, List.length_cons]
    have ih := evalFixedKPointCost_ops_le k a rest; linarith

private lemma evalFixedKPointCost_spec (k : ℕ) (a : Fin (k + 1) → ℝ) :
    ∀ L : List (ℝ × ℕ),
      (evalFixedKPointCost k a L).1 =
        ((L.map fun p ↦ (p.2 : ℝ) * (coeffPoly a).eval p.1).sum,
         (L.map fun p ↦ if 0 < (coeffPoly a).eval p.1 then p.2 else 0).sum,
         (L.map fun p ↦ if (coeffPoly a).eval p.1 < 0 then p.2 else 0).sum)
  | [] => by simp [evalFixedKPointCost]
  | (θj, mj) :: rest => by
    have ih := evalFixedKPointCost_spec k a rest
    have hv : (∑ r : Fin (k + 1), a r * θj ^ r.1) = (coeffPoly a).eval θj :=
      (eval_coeffPoly a θj).symm
    simp only [evalFixedKPointCost, List.map_cons, List.sum_cons, hv,
      congrArg Prod.fst ih, congrArg (fun x ↦ x.2.1) ih, congrArg (fun x ↦ x.2.2) ih,
      Prod.mk.injEq]
    refine ⟨by ring, ?_, ?_⟩ <;> split_ifs <;> simp [Nat.add_comm]

/-- Evaluates $1 + n_- / n_+$ when $n_+ > 0$ and trace is zero. -/
noncomputable def evalRatioIfTraceZeroCost (tr : ℝ) (np nn : ℕ) : WithBot ℝ × ℕ :=
  if tr = 0 ∧ 0 < np then (((1 + (nn : ℝ) / (np : ℝ) : ℝ) : WithBot ℝ), 4) else (⊥, 1)

/-- Maximizes $1 + n_- / n_+$ across sampled coefficient vectors with trace zero and $n_+ > 0$. -/
noncomputable def evalFixedKPointsCost (k : ℕ) (pairs : List (ℝ × ℕ)) :
    List (Fin (k + 1) → ℝ) → WithBot ℝ → WithBot ℝ × ℕ
  | [], acc => (acc, 0)
  | a :: rest, acc =>
    let ev := evalFixedKPointCost k a pairs
    let cand := evalRatioIfTraceZeroCost ev.1.1 ev.1.2.1 ev.1.2.2
    let recRes := evalFixedKPointsCost k pairs rest (max acc cand.1)
    (recRes.1, ev.2 + cand.2 + 1 + recRes.2)

private lemma evalFixedKPointsCost_ops_le (k : ℕ) (pairs : List (ℝ × ℕ)) :
    ∀ (pts : List (Fin (k + 1) → ℝ)) (acc : WithBot ℝ),
      (evalFixedKPointsCost k pairs pts acc).2 ≤
        ((3 * (k + 1) + 6) * pairs.length + 5) * pts.length
  | [], _ => by simp [evalFixedKPointsCost]
  | a :: rest, acc => by
    simp only [evalFixedKPointsCost, List.length_cons]
    set ev := evalFixedKPointCost k a pairs
    set cand := evalRatioIfTraceZeroCost ev.1.1 ev.1.2.1 ev.1.2.2
    have hev := evalFixedKPointCost_ops_le k a pairs
    have hrec := evalFixedKPointsCost_ops_le k pairs rest (max acc cand.1)
    have hcand : cand.2 ≤ 4 := by simp [cand, evalRatioIfTraceZeroCost]; split_ifs <;> simp
    nlinarith

private lemma evalFixedKPointsCost_eq_le_and_mem (k : ℕ) (pairs : List (ℝ × ℕ)) :
    ∀ (pts : List (Fin (k + 1) → ℝ)) (acc : WithBot ℝ),
      acc ≤ (evalFixedKPointsCost k pairs pts acc).1 ∧
      (∀ a ∈ pts,
        let ev := (evalFixedKPointCost k a pairs).1
        ev.1 = 0 → 0 < ev.2.1 →
          ((1 + (ev.2.2 : ℝ) / (ev.2.1 : ℝ) : ℝ) : WithBot ℝ) ≤
            (evalFixedKPointsCost k pairs pts acc).1) ∧
      ((evalFixedKPointsCost k pairs pts acc).1 = acc ∨
        ∃ a ∈ pts,
          let ev := (evalFixedKPointCost k a pairs).1
          ev.1 = 0 ∧ 0 < ev.2.1 ∧
          ((1 + (ev.2.2 : ℝ) / (ev.2.1 : ℝ) : ℝ) : WithBot ℝ) =
            (evalFixedKPointsCost k pairs pts acc).1)
  | [], acc => ⟨le_rfl, fun _ h ↦ by simp at h, Or.inl rfl⟩
  | a :: rest, acc => by
    simp only [evalFixedKPointsCost]
    set ev := (evalFixedKPointCost k a pairs).1
    set cand := evalRatioIfTraceZeroCost ev.1 ev.2.1 ev.2.2
    have ih := evalFixedKPointsCost_eq_le_and_mem k pairs rest (max acc cand.1)
    refine ⟨(le_max_left acc cand.1).trans ih.1, ?_, ?_⟩
    · intro b hb htr hnp
      rcases List.mem_cons.mp hb with rfl | hrest
      · have hcond : ev.1 = 0 ∧ 0 < ev.2.1 := ⟨htr, hnp⟩
        have hc : cand.1 = ((1 + (ev.2.2 : ℝ) / (ev.2.1 : ℝ) : ℝ) : WithBot ℝ) := by
          dsimp only [cand, evalRatioIfTraceZeroCost]
          rw [ite_eq_left_iff.mpr fun hno ↦ (hno hcond).elim]
        exact hc ▸ (le_max_right acc cand.1).trans ih.1
      · exact ih.2.1 b hrest htr hnp
    · rcases ih.2.2 with hacc | ⟨b, hb, htr, hnp, hval⟩
      · rw [hacc]
        rcases max_choice acc cand.1 with hmax | hmax
        · exact Or.inl hmax
        · rw [hmax]
          by_cases hcond : ev.1 = 0 ∧ 0 < ev.2.1
          · refine Or.inr ⟨a, List.mem_cons_self, hcond.1, hcond.2, ?_⟩
            dsimp only [cand, evalRatioIfTraceZeroCost]
            rw [ite_eq_left_iff.mpr fun hno ↦ (hno hcond).elim]
          · have hbot : cand.1 = ⊥ := by
              dsimp only [cand, evalRatioIfTraceZeroCost]
              rw [ite_eq_right_iff.mpr fun hyes ↦ (hcond hyes).elim]
            have hle := max_eq_right_iff.mp hmax
            rw [hbot, le_bot_iff] at hle
            exact Or.inl (hbot.trans hle.symm)
      · exact Or.inr ⟨b, List.mem_cons_of_mem a hb, htr, hnp, hval⟩

/-- Trace-zero hyperplane in $\mathbb{R}^{k+1}$ constructed from `(θ, m)`. -/
noncomputable def traceHypFromPairs (θ : List ℝ) (m : List ℕ) (k : ℕ) :
    (Fin (k + 1) → ℝ) × ℝ :=
  (fun r : Fin (k + 1) ↦ ((θ.zip m).map fun p ↦ (p.2 : ℝ) * p.1 ^ r.1).sum, 0)

/-- The `θ.length + 1` hyperplanes (trace-zero hyperplane plus eigenvalue evaluation
hyperplanes) passed to `HyperplaneArrangement.sampleArrangementCost (k + 1)`. -/
noncomputable def chiFixedKHyps (θ : List ℝ) (m : List ℕ) (k : ℕ) :
    List ((Fin (k + 1) → ℝ) × ℝ) :=
  traceHypFromPairs θ m k :: θ.map (fun θj ↦ (fun r : Fin (k + 1) ↦ θj ^ r.1, 0))

/-- Constructive fixed-$k$ arrangement-sampling solver for $\nu_k(G)$. -/
noncomputable def chiSolveFixedKCost (θ : List ℝ) (m : List ℕ) (k : ℕ) : WithBot ℝ × ℕ :=
  let pairs := θ.zip m
  let hyps := chiFixedKHyps θ m k
  let hypBuildOps := (k + 1) * (2 * pairs.length + 1) + (k + 1) * θ.length
  let samp := HyperplaneArrangement.sampleArrangementCost (k + 1) hyps
  let evalRes := evalFixedKPointsCost k pairs samp.1 ⊥
  (evalRes.1, hypBuildOps + samp.2 + evalRes.2)

/-- Definitional unfolding of `chiSolveFixedKCost`. -/
theorem chiSolveFixedKCost_def (θ : List ℝ) (m : List ℕ) (k : ℕ) :
    chiSolveFixedKCost θ m k =
      let pairs := θ.zip m
      let hyps := chiFixedKHyps θ m k
      let hypBuildOps := (k + 1) * (2 * pairs.length + 1) + (k + 1) * θ.length
      let samp := HyperplaneArrangement.sampleArrangementCost (k + 1) hyps
      let evalRes := evalFixedKPointsCost k pairs samp.1 ⊥
      (evalRes.1, hypBuildOps + samp.2 + evalRes.2) := rfl

/-- Fixed-$k$ arrangement-sampling value computed by `chiSolveFixedKCost` on `G`. -/
noncomputable def chiSolveFixedK (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : WithBot ℝ :=
  (chiSolveFixedKCost (List.ofFn (distinctEig G)) (List.ofFn (distinctEigMult G)) k).1

/-- Definitional unfolding of `chiSolveFixedK`. -/
theorem chiSolveFixedK_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    chiSolveFixedK G k =
      (chiSolveFixedKCost (List.ofFn (distinctEig G)) (List.ofFn (distinctEigMult G)) k).1 := rfl

/-- Operation count of `chiSolveFixedKCost` on `G`. -/
noncomputable def chiSolveFixedKOps (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  (chiSolveFixedKCost (List.ofFn (distinctEig G)) (List.ofFn (distinctEigMult G)) k).2

/-- Definitional unfolding of `chiSolveFixedKOps`. -/
theorem chiSolveFixedKOps_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    chiSolveFixedKOps G k =
      (chiSolveFixedKCost (List.ofFn (distinctEig G)) (List.ofFn (distinctEigMult G)) k).2 := rfl

/-- Zipping `List.ofFn G.distinctEig` with `List.ofFn G.distinctEigMult` recovers the pair list. -/
theorem zip_distinctEig_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    (List.ofFn (distinctEig G)).zip (List.ofFn (distinctEigMult G)) =
      List.ofFn fun j : Fin (numDistinctEigenvalues G) ↦
        (distinctEig G j, distinctEigMult G j) :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private lemma evalFixedKPointCost_eq_for_graph (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (a : Fin (k + 1) → ℝ) :
    (evalFixedKPointCost k a ((List.ofFn (distinctEig G)).zip (List.ofFn (distinctEigMult G)))).1 =
      (∑ i : Fin (Fintype.card V), (coeffPoly a).eval (G.adjEigenvalues i),
       #{i : Fin (Fintype.card V) | 0 < (coeffPoly a).eval (G.adjEigenvalues i)},
       #{i : Fin (Fintype.card V) | (coeffPoly a).eval (G.adjEigenvalues i) < 0}) := by
  rw [evalFixedKPointCost_spec, zip_distinctEig_eq]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def, Prod.mk.injEq]
  refine ⟨(sum_eval_adjEigenvalues_eq_sum_distinctEig G (coeffPoly a)).symm, ?_, ?_⟩
  · rw [card_adjEigenvalues_eval_filter_eq_sum_distinctEig G (coeffPoly a) (fun x ↦ 0 < x),
      Finset.sum_filter]
  · rw [card_adjEigenvalues_eval_filter_eq_sum_distinctEig G (coeffPoly a) (fun x ↦ x < 0),
      Finset.sum_filter]

private lemma dotProduct_traceHypFromPairs_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (a : Fin (k + 1) → ℝ) :
    (traceHypFromPairs (List.ofFn (distinctEig G)) (List.ofFn (distinctEigMult G)) k).1 ⬝ᵥ a =
      ∑ i : Fin (Fintype.card V), (coeffPoly a).eval (G.adjEigenvalues i) := by
  simp only [traceHypFromPairs, dotProduct, zip_distinctEig_eq, List.map_ofFn, List.sum_ofFn,
    Function.comp_def]
  rw [← traceZeroLin_eq_sum_eval G, traceZeroLin_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

/-- Exactness of `chiSolveFixedK`: `G.chiSolveFixedK k = G.chiInertiaPolyOpt k`. -/
theorem chiSolveFixedK_eq (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    chiSolveFixedK G k = chiInertiaPolyOpt G k := by
  rw [chiSolveFixedK_def, chiSolveFixedKCost_def]; dsimp only
  set pairs := (List.ofFn (distinctEig G)).zip (List.ofFn (distinctEigMult G))
  set hyps := chiFixedKHyps (List.ofFn (distinctEig G)) (List.ofFn (distinctEigMult G)) k
  set samp := HyperplaneArrangement.sampleArrangementCost (k + 1) hyps
  have hsamp_eq : samp.1 = HyperplaneArrangement.sampleArrangement (k + 1) hyps :=
    (HyperplaneArrangement.sampleArrangement_def (k + 1) hyps).symm
  have hmem := evalFixedKPointsCost_eq_le_and_mem k pairs samp.1 ⊥
  refine le_antisymm ?_ ?_
  · rcases hmem.2.2 with hbot | ⟨a, _, htr, hnp, heq⟩
    · rw [hbot]; exact bot_le
    · rw [← heq]; rw [evalFixedKPointCost_eq_for_graph] at htr hnp ⊢
      exact le_chiInertiaPolyOpt G (coeffPoly_natDegree_le a) htr hnp
  · by_cases hbot : chiInertiaPolyOpt G k = ⊥
    · rw [hbot]; exact bot_le
    · obtain ⟨p, hp_deg, hp_sum, hp_pos, hp_eq⟩ := exists_poly_eq_chiInertiaPolyOpt G hbot
      obtain ⟨a, rfl⟩ := exists_coeffPoly_eq_of_natDegree_le hp_deg
      obtain ⟨y, hy_mem, hy_sgn⟩ :=
        HyperplaneArrangement.exists_mem_sampleArrangement_of_point hyps a
      rw [← hsamp_eq] at hy_mem
      have hy_tr : ∑ i : Fin (Fintype.card V), (coeffPoly y).eval (G.adjEigenvalues i) = 0 := by
        have hsg := hy_sgn _ (List.mem_cons_self :
          traceHypFromPairs (List.ofFn (distinctEig G)) (List.ofFn (distinctEigMult G)) k ∈ hyps)
        have htr_snd : (traceHypFromPairs (List.ofFn (distinctEig G))
            (List.ofFn (distinctEigMult G)) k).2 = 0 := rfl
        rw [HyperplaneArrangement.signOf_def, HyperplaneArrangement.signOf_def, htr_snd,
          sub_zero, sub_zero, dotProduct_traceHypFromPairs_eq G k y,
          dotProduct_traceHypFromPairs_eq G k a, hp_sum, sign_zero, sign_eq_zero_iff] at hsg
        exact hsg
      have hy_eig_sgn : ∀ j : Fin (numDistinctEigenvalues G),
          SignType.sign ((coeffPoly y).eval (distinctEig G j)) =
            SignType.sign ((coeffPoly a).eval (distinctEig G j)) := fun j ↦ by
        let h_j : (Fin (k + 1) → ℝ) × ℝ := (fun r : Fin (k + 1) ↦ (distinctEig G j) ^ r.1, 0)
        have hsg := hy_sgn h_j (List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨distinctEig G j, List.mem_ofFn.mpr ⟨j, rfl⟩, rfl⟩))
        have hdot : ∀ c : Fin (k + 1) → ℝ, h_j.1 ⬝ᵥ c = (coeffPoly c).eval (distinctEig G j) :=
          fun c ↦ by rw [eval_coeffPoly]; exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
        have hj_snd : h_j.2 = 0 := rfl
        rw [HyperplaneArrangement.signOf_def, HyperplaneArrangement.signOf_def, hj_snd,
          sub_zero, sub_zero, hdot y, hdot a] at hsg
        exact hsg
      have hpos_eq :
          #{i : Fin (Fintype.card V) | 0 < (coeffPoly y).eval (G.adjEigenvalues i)} =
            #{i : Fin (Fintype.card V) | 0 < (coeffPoly a).eval (G.adjEigenvalues i)} := by
        rw [card_adjEigenvalues_eval_filter_eq_sum_distinctEig G (coeffPoly y) (fun x ↦ 0 < x),
          card_adjEigenvalues_eval_filter_eq_sum_distinctEig G (coeffPoly a) (fun x ↦ 0 < x)]
        simp_rw [Finset.sum_filter, ← sign_eq_one_iff, hy_eig_sgn]
      have hneg_eq :
          #{i : Fin (Fintype.card V) | (coeffPoly y).eval (G.adjEigenvalues i) < 0} =
            #{i : Fin (Fintype.card V) | (coeffPoly a).eval (G.adjEigenvalues i) < 0} := by
        rw [card_adjEigenvalues_eval_filter_eq_sum_distinctEig G (coeffPoly y) (fun x ↦ x < 0),
          card_adjEigenvalues_eval_filter_eq_sum_distinctEig G (coeffPoly a) (fun x ↦ x < 0)]
        simp_rw [Finset.sum_filter, ← sign_eq_neg_one_iff, hy_eig_sgn]
      have hy_ev := hmem.2.1 y hy_mem
      rw [evalFixedKPointCost_eq_for_graph] at hy_ev
      rw [← hp_eq, ← hpos_eq, ← hneg_eq]; exact hy_ev hy_tr (hpos_eq ▸ hp_pos)

/-- Polynomial-time coefficient (depending only on $k$) for `chiSolveFixedKOps`. -/
def chiFixedKCoeff (k : ℕ) : ℕ :=
  (3 * (k + 1) + 1) +
    2 ^ (HyperplaneArrangement.arrOpsExp (k + 1)) *
      (HyperplaneArrangement.arrOpsCoeff (k + 1) +
        (3 * (k + 1) + 11) * HyperplaneArrangement.arrSampleCoeff (k + 1))

/-- Polynomial-time exponent (depending only on $k$) for `chiSolveFixedKOps`. -/
def chiFixedKExp (k : ℕ) : ℕ :=
  HyperplaneArrangement.arrOpsExp (k + 1)

private lemma arrSampleExp_add_one_le_arrOpsExp :
    ∀ d : ℕ, HyperplaneArrangement.arrSampleExp (d + 1) + 1 ≤
      HyperplaneArrangement.arrOpsExp (d + 1)
  | 0 => by
    rw [HyperplaneArrangement.arrSampleExp_succ, HyperplaneArrangement.arrSampleExp_zero,
      HyperplaneArrangement.arrOpsExp_succ, HyperplaneArrangement.arrOpsExp_zero]
  | d + 1 => by
    have ih := arrSampleExp_add_one_le_arrOpsExp d
    rw [HyperplaneArrangement.arrSampleExp_succ, HyperplaneArrangement.arrOpsExp_succ]; omega

/-- Polynomial-time operation bound for fixed $k$. -/
theorem chiSolveFixedKOps_le (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    chiSolveFixedKOps G k ≤ chiFixedKCoeff k * (Fintype.card V + 1) ^ chiFixedKExp k := by
  rw [chiSolveFixedKOps_def, chiSolveFixedKCost_def]; dsimp only
  set θ := List.ofFn (distinctEig G)
  set m := List.ofFn (distinctEigMult G)
  set pairs := θ.zip m
  set hyps := chiFixedKHyps θ m k
  set n := Fintype.card V
  have hθ_len : θ.length ≤ n := by
    rw [show θ.length = numDistinctEigenvalues G from List.length_ofFn]
    exact numDistinctEigenvalues_le_card G
  have hpairs_len : pairs.length ≤ n := by
    have hp : pairs.length = θ.length := by simp [pairs, θ, m]
    omega
  have hhyps_len : hyps.length + 1 ≤ 2 * (n + 1) := by
    have hlen : hyps.length = θ.length + 1 := by simp [hyps, chiFixedKHyps]
    omega
  have hsamp_ops : (HyperplaneArrangement.sampleArrangementCost (k + 1) hyps).2 ≤
      2 ^ HyperplaneArrangement.arrOpsExp (k + 1) *
        HyperplaneArrangement.arrOpsCoeff (k + 1) * (n + 1) ^ chiFixedKExp k := by
    have hs := HyperplaneArrangement.sampleArrangementOps_le (K := ℝ) (k + 1) hyps
    rw [HyperplaneArrangement.sampleArrangementOps_def] at hs
    calc (HyperplaneArrangement.sampleArrangementCost (k + 1) hyps).2
      _ ≤ HyperplaneArrangement.arrOpsCoeff (k + 1) *
            (hyps.length + 1) ^ HyperplaneArrangement.arrOpsExp (k + 1) := hs
      _ ≤ HyperplaneArrangement.arrOpsCoeff (k + 1) *
            (2 * (n + 1)) ^ HyperplaneArrangement.arrOpsExp (k + 1) := by gcongr
      _ = 2 ^ HyperplaneArrangement.arrOpsExp (k + 1) *
            HyperplaneArrangement.arrOpsCoeff (k + 1) * (n + 1) ^ chiFixedKExp k := by
          rw [mul_pow, chiFixedKExp]; ring
  have hsamp_len : (HyperplaneArrangement.sampleArrangementCost (k + 1) hyps).1.length ≤
      2 ^ HyperplaneArrangement.arrSampleExp (k + 1) *
        HyperplaneArrangement.arrSampleCoeff (k + 1) *
        (n + 1) ^ HyperplaneArrangement.arrSampleExp (k + 1) := by
    have hl := HyperplaneArrangement.length_sampleArrangement_le (K := ℝ) (k + 1) hyps
    rw [HyperplaneArrangement.sampleArrangement_def] at hl
    calc (HyperplaneArrangement.sampleArrangementCost (k + 1) hyps).1.length
      _ ≤ HyperplaneArrangement.arrSampleCoeff (k + 1) *
            (hyps.length + 1) ^ HyperplaneArrangement.arrSampleExp (k + 1) := hl
      _ ≤ HyperplaneArrangement.arrSampleCoeff (k + 1) *
            (2 * (n + 1)) ^ HyperplaneArrangement.arrSampleExp (k + 1) := by gcongr
      _ = 2 ^ HyperplaneArrangement.arrSampleExp (k + 1) *
            HyperplaneArrangement.arrSampleCoeff (k + 1) *
            (n + 1) ^ HyperplaneArrangement.arrSampleExp (k + 1) := by rw [mul_pow]; ring
  have heval_ops : (evalFixedKPointsCost k pairs
      (HyperplaneArrangement.sampleArrangementCost (k + 1) hyps).1 ⊥).2 ≤
      2 ^ HyperplaneArrangement.arrOpsExp (k + 1) *
        ((3 * (k + 1) + 11) * HyperplaneArrangement.arrSampleCoeff (k + 1)) *
        (n + 1) ^ chiFixedKExp k := by
    have hev := evalFixedKPointsCost_ops_le k pairs
      (HyperplaneArrangement.sampleArrangementCost (k + 1) hyps).1 ⊥
    have hcoeff_le : (3 * (k + 1) + 6) * pairs.length + 5 ≤ (3 * (k + 1) + 11) * (n + 1) := by
      nlinarith
    have hexp_le : HyperplaneArrangement.arrSampleExp (k + 1) + 1 ≤ chiFixedKExp k :=
      arrSampleExp_add_one_le_arrOpsExp k
    have h2exp : 2 ^ HyperplaneArrangement.arrSampleExp (k + 1) ≤
        2 ^ HyperplaneArrangement.arrOpsExp (k + 1) :=
      Nat.pow_le_pow_right (by decide) (by have := hexp_le; unfold chiFixedKExp at this; omega)
    have hn_pos : 1 ≤ n + 1 := Nat.succ_pos n
    calc (evalFixedKPointsCost k pairs
          (HyperplaneArrangement.sampleArrangementCost (k + 1) hyps).1 ⊥).2
      _ ≤ ((3 * (k + 1) + 6) * pairs.length + 5) *
            (HyperplaneArrangement.sampleArrangementCost (k + 1) hyps).1.length := hev
      _ ≤ ((3 * (k + 1) + 11) * (n + 1)) *
            (2 ^ HyperplaneArrangement.arrSampleExp (k + 1) *
              HyperplaneArrangement.arrSampleCoeff (k + 1) *
              (n + 1) ^ HyperplaneArrangement.arrSampleExp (k + 1)) :=
          Nat.mul_le_mul hcoeff_le hsamp_len
      _ = 2 ^ HyperplaneArrangement.arrSampleExp (k + 1) *
            ((3 * (k + 1) + 11) * HyperplaneArrangement.arrSampleCoeff (k + 1)) *
            (n + 1) ^ (HyperplaneArrangement.arrSampleExp (k + 1) + 1) := by
          rw [pow_succ']; ring
      _ ≤ 2 ^ HyperplaneArrangement.arrOpsExp (k + 1) *
            ((3 * (k + 1) + 11) * HyperplaneArrangement.arrSampleCoeff (k + 1)) *
            (n + 1) ^ chiFixedKExp k := by gcongr
  have hbuild_ops : (k + 1) * (2 * pairs.length + 1) + (k + 1) * θ.length ≤
      (3 * (k + 1) + 1) * (n + 1) ^ chiFixedKExp k := by
    have h1 : 2 * pairs.length + 1 + θ.length ≤ 3 * (n + 1) := by omega
    have hexp1 : 1 ≤ chiFixedKExp k := by
      have h := arrSampleExp_add_one_le_arrOpsExp k; unfold chiFixedKExp; omega
    calc (k + 1) * (2 * pairs.length + 1) + (k + 1) * θ.length
      _ = (k + 1) * (2 * pairs.length + 1 + θ.length) := by ring
      _ ≤ (k + 1) * (3 * (n + 1)) := Nat.mul_le_mul_left _ h1
      _ = 3 * (k + 1) * (n + 1) ^ 1 := by ring
      _ ≤ (3 * (k + 1) + 1) * (n + 1) ^ chiFixedKExp k :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (Nat.succ_pos n) hexp1)
  have htot := Nat.add_le_add (Nat.add_le_add hbuild_ops hsamp_ops) heval_ops
  refine htot.trans_eq ?_
  rw [chiFixedKCoeff]; ring

end FixedK

/-! ### 3. Linear and Constant-Time Algorithm for $k = 1$ (Theorem 4.6) -/

section DegreeOne

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma eq_linear_of_natDegree_le_one {p : ℝ[X]} (hp : p.natDegree ≤ 1) :
    p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
  obtain ⟨a, rfl⟩ := exists_coeffPoly_eq_of_natDegree_le hp
  rw [coeff_coeffPoly, coeff_coeffPoly, coeffPoly_def, Fin.sum_univ_two]
  simp

private lemma adjEigenvalues_eq_zero_of_eq_bot (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G = ⊥) (i : Fin (Fintype.card V)) :
    G.adjEigenvalues i = 0 := by
  have hev := G.eval_signedAdjCharpoly_adjEigenvalues i
  subst hG
  rw [signedAdjCharpoly_bot, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_X,
    pow_eq_zero_iff'] at hev
  exact neg_eq_zero.mp hev.1

/-- For an edgeless graph `G = ⊥`, $\nu_k(G) = \bot$ for every $k$. -/
theorem chiInertiaPolyOpt_bot (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G = ⊥) (k : ℕ) :
    chiInertiaPolyOpt G k = ⊥ := by
  rw [chiInertiaPolyOpt_eq_bot_iff]
  rintro ⟨p, _, hsum, hpos⟩
  have hconst : ∀ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) = p.eval 0 := fun i ↦ by
    rw [adjEigenvalues_eq_zero_of_eq_bot G hG i]
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
  have hp0_pos : 0 < p.eval 0 := by simpa [hconst i₀] using (Finset.mem_filter.mp hi₀).2
  have hsum_eq : (Fintype.card V : ℝ) * p.eval 0 = 0 := by
    simpa [hconst, Finset.sum_const, nsmul_eq_mul] using hsum
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr i₀.pos
  linarith [mul_pos hcard_pos hp0_pos]

/-- For an edgeless graph `G = ⊥`, $\nu_1(G) = \bot$. -/
theorem chiInertiaPolyOpt_one_bot (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G = ⊥) :
    chiInertiaPolyOpt G 1 = ⊥ :=
  chiInertiaPolyOpt_bot G hG 1

/-- If $\sum_i q(\lambda_i) = 0$ and $n_+(q) > 0$, then also $n_-(q) > 0$. -/
theorem card_neg_pos_of_sum_eval_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℝ[X]} (hqs : ∑ i : Fin (Fintype.card V), q.eval (G.adjEigenvalues i) = 0)
    (hqpos : 0 < #{i : Fin (Fintype.card V) | 0 < q.eval (G.adjEigenvalues i)}) :
    0 < #{i : Fin (Fintype.card V) | q.eval (G.adjEigenvalues i) < 0} := by
  by_contra hzero
  rw [Nat.not_lt, Nat.le_zero, Finset.card_eq_zero] at hzero
  have hnonneg : ∀ i, 0 ≤ q.eval (G.adjEigenvalues i) := fun i ↦ by
    by_contra hlt; push Not at hlt
    have hmem : i ∈ Finset.univ.filter fun j ↦ q.eval (G.adjEigenvalues j) < 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
    rw [hzero] at hmem; exact Finset.notMem_empty i hmem
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnonneg i).mp hqs
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hqpos
  exact (Finset.mem_filter.mp hi₀).2.ne' (hall i₀ (Finset.mem_univ i₀))

private lemma card_pos_and_neg_of_exists_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (hadj : ∃ u v : V, G.Adj u v) :
    0 < #{i : Fin (Fintype.card V) | 0 < G.adjEigenvalues i} ∧
      0 < #{i : Fin (Fintype.card V) | G.adjEigenvalues i < 0} := by
  have hX_pos : 0 < #{i : Fin (Fintype.card V) | 0 < G.adjEigenvalues i} := by
    by_contra hzero
    rw [Nat.not_lt, Nat.le_zero, Finset.card_eq_zero] at hzero
    have hle0 : ∀ i, G.adjEigenvalues i ≤ 0 := fun i ↦ by
      by_contra hlt; push Not at hlt
      have hmem : i ∈ Finset.univ.filter fun j ↦ 0 < G.adjEigenvalues j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      rw [hzero] at hmem; exact Finset.notMem_empty i hmem
    have hall0 : ∀ i, G.adjEigenvalues i = 0 := fun i ↦
      neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ neg_nonneg.mpr (hle0 j)).mp
        (by rw [Finset.sum_neg_distrib, G.sum_adjEigenvalues_eq_zero, neg_zero])
        i (Finset.mem_univ i))
    have htr2 : ∑ i : Fin (Fintype.card V), (Polynomial.X ^ 2).eval (G.adjEigenvalues i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hall0 i]
    rw [← G.trace_aeval_adjMatrix_eq_sum_eval_adjEigenvalues (Polynomial.X ^ 2), Matrix.trace]
      at htr2
    simp only [Matrix.diag_apply, map_pow, Polynomial.aeval_X, adjMatrix_sq_apply_self] at htr2
    obtain ⟨u, v, huv⟩ := hadj
    have hu0 : (G.degree u : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ Nat.cast_nonneg (G.degree w)).mp
        htr2 u (Finset.mem_univ u)
    have hdeg_pos : 0 < (G.degree u : ℝ) := by
      rw [← G.card_neighborFinset_eq_degree u]
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩)
    linarith
  have hX_sum : ∑ i : Fin (Fintype.card V), Polynomial.X.eval (G.adjEigenvalues i) = 0 := by
    simpa using G.sum_adjEigenvalues_eq_zero
  exact ⟨hX_pos, by simpa using card_neg_pos_of_sum_eval_eq_zero G hX_sum (by simpa using hX_pos)⟩

/-- Exact formula for $\nu_1(G)$ when $G$ has at least one edge. -/
theorem chiInertiaPolyOpt_one_of_exists_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (hadj : ∃ u v : V, G.Adj u v) :
    chiInertiaPolyOpt G 1 =
      ((1 + max
        ((#{i : Fin (Fintype.card V) | G.adjEigenvalues i < 0} : ℝ) /
          (#{i : Fin (Fintype.card V) | 0 < G.adjEigenvalues i} : ℝ))
        ((#{i : Fin (Fintype.card V) | 0 < G.adjEigenvalues i} : ℝ) /
          (#{i : Fin (Fintype.card V) | G.adjEigenvalues i < 0} : ℝ)) : ℝ) :
        WithBot ℝ) := by
  obtain ⟨hpos, hneg⟩ := card_pos_and_neg_of_exists_adj G hadj
  obtain ⟨u, _, _⟩ := hadj
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨u⟩).ne'
  refine le_antisymm ?_ ?_
  · by_cases hbot : chiInertiaPolyOpt G 1 = ⊥
    · rw [hbot]; exact bot_le
    · obtain ⟨p, hp_deg, hp_sum, hp_pos, hp_eq⟩ := exists_poly_eq_chiInertiaPolyOpt G hbot
      rw [← hp_eq, WithBot.coe_le_coe]
      have hlin := eq_linear_of_natDegree_le_one hp_deg
      have ha0 : p.coeff 0 = 0 := by
        have hev : ∀ i, p.eval (G.adjEigenvalues i) = p.coeff 0 + p.coeff 1 * G.adjEigenvalues i :=
          fun i ↦ by conv_lhs => rw [hlin]; simp
        simp_rw [hev, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, G.sum_adjEigenvalues_eq_zero, mul_zero, add_zero]
          at hp_sum
        exact (mul_eq_zero.mp hp_sum).resolve_left hcard_ne
      have hp_eval : ∀ i, p.eval (G.adjEigenvalues i) = p.coeff 1 * G.adjEigenvalues i :=
        fun i ↦ by conv_lhs => rw [hlin, ha0]; simp
      rcases lt_trichotomy (p.coeff 1) 0 with hlt | heq | hgt
      · have h1 : #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} =
            #{i : Fin (Fintype.card V) | G.adjEigenvalues i < 0} := by
          congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp_eval]
          exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_pos_of_neg_of_neg hlt h⟩
        have h2 : #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} =
            #{i : Fin (Fintype.card V) | 0 < G.adjEigenvalues i} := by
          congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp_eval]
          exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_neg_of_pos hlt h⟩
        rw [h1, h2]; exact add_le_add le_rfl (le_max_right _ _)
      · exfalso
        have hzero : #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} = 0 := by
          simp [hp_eval, heq]
        omega
      · have h1 : #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} =
            #{i : Fin (Fintype.card V) | 0 < G.adjEigenvalues i} := by
          congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp_eval]
          exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_pos hgt h⟩
        have h2 : #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} =
            #{i : Fin (Fintype.card V) | G.adjEigenvalues i < 0} := by
          congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp_eval]
          exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hgt h⟩
        rw [h1, h2]; exact add_le_add le_rfl (le_max_left _ _)
  · have hX : ((1 +
        (#{i : Fin (Fintype.card V) | G.adjEigenvalues i < 0} : ℝ) /
          (#{i : Fin (Fintype.card V) | 0 < G.adjEigenvalues i} : ℝ) : ℝ) : WithBot ℝ) ≤
        chiInertiaPolyOpt G 1 := by
      simpa using le_chiInertiaPolyOpt G (k := 1) (p := Polynomial.X) (by simp)
        (by simpa using G.sum_adjEigenvalues_eq_zero) (by simpa using hpos)
    have hnegX : ((1 +
        (#{i : Fin (Fintype.card V) | 0 < G.adjEigenvalues i} : ℝ) /
          (#{i : Fin (Fintype.card V) | G.adjEigenvalues i < 0} : ℝ) : ℝ) : WithBot ℝ) ≤
        chiInertiaPolyOpt G 1 := by
      have hsum_neg : ∑ i : Fin (Fintype.card V), (-Polynomial.X).eval (G.adjEigenvalues i) = 0 :=
        by simp [G.sum_adjEigenvalues_eq_zero]
      simpa using le_chiInertiaPolyOpt G (k := 1) (p := -Polynomial.X) (by simp) hsum_neg
        (by simpa using hneg)
    rcases le_total
      ((#{i : Fin (Fintype.card V) | G.adjEigenvalues i < 0} : ℝ) /
        (#{i : Fin (Fintype.card V) | 0 < G.adjEigenvalues i} : ℝ))
      ((#{i : Fin (Fintype.card V) | 0 < G.adjEigenvalues i} : ℝ) /
        (#{i : Fin (Fintype.card V) | G.adjEigenvalues i < 0} : ℝ)) with hle | hle
    · rw [max_eq_right hle]; exact hnegX
    · rw [max_eq_left hle]; exact hX

/-- Complete dichotomy for $\nu_1(G)$: returns $1 + \max(n_- / n_+, n_+ / n_-)$ when $G$ has an
edge, and $\bot$ when $G = \bot$. -/
theorem chiInertiaPolyOpt_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    chiInertiaPolyOpt G 1 =
      if ∃ u v : V, G.Adj u v then
        ((1 + max
          ((#{i : Fin (Fintype.card V) | G.adjEigenvalues i < 0} : ℝ) /
            (#{i : Fin (Fintype.card V) | 0 < G.adjEigenvalues i} : ℝ))
          ((#{i : Fin (Fintype.card V) | 0 < G.adjEigenvalues i} : ℝ) /
            (#{i : Fin (Fintype.card V) | G.adjEigenvalues i < 0} : ℝ)) : ℝ) :
          WithBot ℝ)
      else ⊥ := by
  split_ifs with hadj
  · exact chiInertiaPolyOpt_one_of_exists_adj G hadj
  · exact chiInertiaPolyOpt_one_bot G (eq_bot_iff_forall_not_adj.mpr fun u v h ↦ hadj ⟨u, v, h⟩)

/-- Constant-time ($\mathcal{O}(1)$) degree-one evaluation given pre-tallied `(nPos, nNeg)`. -/
noncomputable def chiSolveOneCountsCost (nPos nNeg : ℕ) : WithBot ℝ × ℕ :=
  if nPos = 0 ∨ nNeg = 0 then (⊥, 2)
  else (((1 + max ((nNeg : ℝ) / (nPos : ℝ)) ((nPos : ℝ) / (nNeg : ℝ)) : ℝ) : WithBot ℝ), 4)

/-- Definitional unfolding of `chiSolveOneCountsCost`. -/
theorem chiSolveOneCountsCost_def (nPos nNeg : ℕ) :
    chiSolveOneCountsCost nPos nNeg =
      if nPos = 0 ∨ nNeg = 0 then (⊥, 2)
      else (((1 + max ((nNeg : ℝ) / (nPos : ℝ)) ((nPos : ℝ) / (nNeg : ℝ)) : ℝ) : WithBot ℝ),
        4) := rfl

/-- Constant operation bound (`≤ 4`) for `chiSolveOneCountsCost`. -/
theorem chiSolveOneCountsCost_ops_le (nPos nNeg : ℕ) :
    (chiSolveOneCountsCost nPos nNeg).2 ≤ 4 := by
  rw [chiSolveOneCountsCost_def]; split_ifs <;> simp

/-- Linear scan tallying `(nPos, nNeg)` over `(θ_j, m_j)` pairs. -/
noncomputable def tallySignsCost : List (ℝ × ℕ) → (ℕ × ℕ) × ℕ
  | [] => ((0, 0), 0)
  | (θj, mj) :: rest =>
    let r := tallySignsCost rest
    ((if 0 < θj then r.1.1 + mj else r.1.1, if θj < 0 then r.1.2 + mj else r.1.2), 3 + r.2)

private lemma tallySignsCost_ops_le :
    ∀ L : List (ℝ × ℕ), (tallySignsCost L).2 ≤ 3 * L.length
  | [] => by simp [tallySignsCost]
  | _ :: rest => by
    simp only [tallySignsCost, List.length_cons]
    have ih := tallySignsCost_ops_le rest; omega

private lemma tallySignsCost_eq :
    ∀ L : List (ℝ × ℕ),
      (tallySignsCost L).1 =
        ((L.map fun p ↦ if 0 < p.1 then p.2 else 0).sum,
         (L.map fun p ↦ if p.1 < 0 then p.2 else 0).sum)
  | [] => by simp [tallySignsCost]
  | (θj, mj) :: rest => by
    have ih := tallySignsCost_eq rest
    simp only [tallySignsCost, List.map_cons, List.sum_cons, congrArg Prod.fst ih,
      congrArg Prod.snd ih, Prod.mk.injEq]
    refine ⟨?_, ?_⟩ <;> split_ifs <;> simp [Nat.add_comm]

/-- Linear-time degree-one solver for $\nu_1(G)$. -/
noncomputable def chiSolveOneCost (θ : List ℝ) (m : List ℕ) : WithBot ℝ × ℕ :=
  let tally := tallySignsCost (θ.zip m)
  let res := chiSolveOneCountsCost tally.1.1 tally.1.2
  (res.1, tally.2 + res.2)

/-- Definitional unfolding of `chiSolveOneCost`. -/
theorem chiSolveOneCost_def (θ : List ℝ) (m : List ℕ) :
    chiSolveOneCost θ m =
      let tally := tallySignsCost (θ.zip m)
      let res := chiSolveOneCountsCost tally.1.1 tally.1.2
      (res.1, tally.2 + res.2) := rfl

/-- Degree-one value computed by `chiSolveOneCost` on `G`. -/
noncomputable def chiSolveOne (G : SimpleGraph V) [DecidableRel G.Adj] : WithBot ℝ :=
  (chiSolveOneCost (List.ofFn (distinctEig G)) (List.ofFn (distinctEigMult G))).1

/-- Definitional unfolding of `chiSolveOne`. -/
theorem chiSolveOne_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    chiSolveOne G =
      (chiSolveOneCost (List.ofFn (distinctEig G)) (List.ofFn (distinctEigMult G))).1 := rfl

/-- Linear operation bound (`≤ 4 * (θ.length + 1)`) for `chiSolveOneCost`. -/
theorem chiSolveOneCost_ops_le (θ : List ℝ) (m : List ℕ) :
    (chiSolveOneCost θ m).2 ≤ 4 * (θ.length + 1) := by
  rw [chiSolveOneCost_def]; dsimp only
  have hzip : (θ.zip m).length ≤ θ.length := by rw [List.length_zip]; exact min_le_left _ _
  have ht := (tallySignsCost_ops_le (θ.zip m)).trans (Nat.mul_le_mul_left 3 hzip)
  have hc := chiSolveOneCountsCost_ops_le (tallySignsCost (θ.zip m)).1.1
    (tallySignsCost (θ.zip m)).1.2
  omega

/-- Exactness of `chiSolveOne`: `G.chiSolveOne = G.chiInertiaPolyOpt 1`. -/
theorem chiSolveOne_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    chiSolveOne G = chiInertiaPolyOpt G 1 := by
  rw [chiSolveOne_def, chiSolveOneCost_def]; dsimp only; rw [chiSolveOneCountsCost_def]
  set z := (List.ofFn (distinctEig G)).zip (List.ofFn (distinctEigMult G))
  have ht := tallySignsCost_eq z
  have hz : z = List.ofFn fun j : Fin (numDistinctEigenvalues G) ↦
      (distinctEig G j, distinctEigMult G j) := zip_distinctEig_eq G
  have hpos_eq : (tallySignsCost z).1.1 =
      #{i : Fin (Fintype.card V) | 0 < G.adjEigenvalues i} := by
    have h1 : (tallySignsCost z).1.1 = (z.map fun p ↦ if 0 < p.1 then p.2 else 0).sum :=
      congrArg Prod.fst ht
    rw [h1, hz, List.map_ofFn, List.sum_ofFn,
      card_adjEigenvalues_filter_eq_sum_distinctEig G (fun x ↦ 0 < x), Finset.sum_filter]
    rfl
  have hneg_eq : (tallySignsCost z).1.2 =
      #{i : Fin (Fintype.card V) | G.adjEigenvalues i < 0} := by
    have h2 : (tallySignsCost z).1.2 = (z.map fun p ↦ if p.1 < 0 then p.2 else 0).sum :=
      congrArg Prod.snd ht
    rw [h2, hz, List.map_ofFn, List.sum_ofFn,
      card_adjEigenvalues_filter_eq_sum_distinctEig G (fun x ↦ x < 0), Finset.sum_filter]
    rfl
  rw [hpos_eq, hneg_eq, chiInertiaPolyOpt_one]
  by_cases hadj : ∃ u v : V, G.Adj u v
  · obtain ⟨hpos, hneg⟩ := card_pos_and_neg_of_exists_adj G hadj
    simp [hadj, hpos.ne', hneg.ne']
  · have hbot : G = ⊥ := eq_bot_iff_forall_not_adj.mpr fun u v h ↦ hadj ⟨u, v, h⟩
    have h0 : #{i : Fin (Fintype.card V) | 0 < G.adjEigenvalues i} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; simp [adjEigenvalues_eq_zero_of_eq_bot G hbot i]
    simp [hadj, h0]

end DegreeOne

/-! ### 4. Concrete `[Nontrivial]` Witnesses ($K_3$, $C_4$, and $P_3$) -/

section Witnesses

/-- Preprocessing witness for $K_3$: `sortAndGroupSpectrumCost` recovers `[(2, 1), (-1, 2)]`. -/
theorem sortAndGroup_completeGraph_fin_three :
    (sortAndGroupSpectrumCost (List.ofFn (completeGraph (Fin 3)).adjEigenvalues)).1 =
      [(2, 1), (-1, 2)] ∧
    (sortAndGroupSpectrumCost (List.ofFn (completeGraph (Fin 3)).adjEigenvalues)).2 ≤
      5 * 4 * (Nat.clog 2 4 + 1) := by
  have h1 := sortAndGroupSpectrumCost_adjEigenvalues_eq_ofFn (completeGraph (Fin 3))
  have h2 := sortAndGroupSpectrumCost_ops_le (List.ofFn (completeGraph (Fin 3)).adjEigenvalues)
  simp only [List.length_ofFn, Fintype.card_fin] at h2
  refine ⟨h1.trans ?_, h2⟩
  refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
  simp only [List.length_ofFn, numDistinctEigenvalues_completeGraph_fin_three] at hi1
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp [distinctEig_completeGraph_fin_three, distinctEigMult_completeGraph_fin_three]

/-- Exact $k = 1$ and fixed-$k$ solver witnesses for $K_3$. -/
theorem chiSolveOne_completeGraph_fin_three :
    chiSolveOne (completeGraph (Fin 3)) = ((3 : ℝ) : WithBot ℝ) ∧
    chiSolveFixedK (completeGraph (Fin 3)) 1 = ((3 : ℝ) : WithBot ℝ) :=
  ⟨(chiSolveOne_eq _).trans chiInertiaPolyOpt_completeGraph_fin_three_one,
   (chiSolveFixedK_eq _ 1).trans chiInertiaPolyOpt_completeGraph_fin_three_one⟩

/-- Exact $k = 1$ value $\nu_1(C_4) = 2$, `chiSolveOne`, and Buck face bound on $C_4$. -/
theorem chiInertiaPolyOpt_cycleGraph_four_one :
    chiInertiaPolyOpt (cycleGraph 4) 1 = ((2 : ℝ) : WithBot ℝ) ∧
    chiSolveOne (cycleGraph 4) = ((2 : ℝ) : WithBot ℝ) ∧
    Module.finrank ℝ (traceZeroSubspace (cycleGraph 4) 2) = 2 ∧
    Fintype.card (HyperplaneArrangement.Face (chiInducedArrangement (cycleGraph 4) 2)) ≤ 33 := by
  let e : Fin 3 ≃ Fin (numDistinctEigenvalues (cycleGraph 4)) :=
    (finCongr numDistinctEigenvalues_cycleGraph_four).symm
  have hpos : #{i : Fin (Fintype.card (Fin 4)) | 0 < (cycleGraph 4).adjEigenvalues i} = 1 := by
    rw [card_adjEigenvalues_filter_eq_sum_distinctEig (cycleGraph 4) (fun x ↦ 0 < x),
      Finset.sum_filter, ← Fintype.sum_equiv e
        (fun j : Fin 3 ↦ if 0 < distinctEig (cycleGraph 4) (e j)
          then distinctEigMult (cycleGraph 4) (e j) else 0)
        (fun j ↦ if 0 < distinctEig (cycleGraph 4) j
          then distinctEigMult (cycleGraph 4) j else 0) (fun _ ↦ rfl), Fin.sum_univ_three]
    simp [e, distinctEig_cycleGraph_four, distinctEigMult_cycleGraph_four]
  have hneg : #{i : Fin (Fintype.card (Fin 4)) | (cycleGraph 4).adjEigenvalues i < 0} = 1 := by
    rw [card_adjEigenvalues_filter_eq_sum_distinctEig (cycleGraph 4) (fun x ↦ x < 0),
      Finset.sum_filter, ← Fintype.sum_equiv e
        (fun j : Fin 3 ↦ if distinctEig (cycleGraph 4) (e j) < 0
          then distinctEigMult (cycleGraph 4) (e j) else 0)
        (fun j ↦ if distinctEig (cycleGraph 4) j < 0
          then distinctEigMult (cycleGraph 4) j else 0) (fun _ ↦ rfl), Fin.sum_univ_three]
    simp [e, distinctEig_cycleGraph_four, distinctEigMult_cycleGraph_four]
  have h1 : chiInertiaPolyOpt (cycleGraph 4) 1 = ((2 : ℝ) : WithBot ℝ) := by
    rw [chiInertiaPolyOpt_one_of_exists_adj _ ⟨0, 1, by decide⟩, hpos, hneg]; norm_num
  have hface := card_face_chiInducedArrangement_le (cycleGraph 4) 2
  have h33 : ∑ s ∈ Finset.range (2 + 1), 2 ^ s * (Fintype.card (Fin 4)).choose s = 33 := by
    decide
  exact ⟨h1, (chiSolveOne_eq _).trans h1, finrank_traceZeroSubspace_eq (cycleGraph 4) 2,
    hface.trans_eq h33⟩

private lemma spectrumMultiset_pathGraph_three :
    (pathGraph 3).spectrumMultiset = ({Real.sqrt 2, 0, -Real.sqrt 2} : Multiset ℝ) := by
  have hchar : ((pathGraph 3).adjMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (Real.sqrt 2)) *
        (Polynomial.X - Polynomial.C (-Real.sqrt 2)) := by
    rw [charpoly_adjMatrix_pathGraph_add_two ℝ 1, charpoly_adjMatrix_pathGraph_two,
      charpoly_adjMatrix_pathGraph_one]
    have hsq : Polynomial.C (Real.sqrt 2) * Polynomial.C (Real.sqrt 2) = Polynomial.C 2 := by
      rw [← Polynomial.C_mul, Real.mul_self_sqrt (by norm_num)]
    calc Polynomial.X * (Polynomial.X ^ 2 - 1) - Polynomial.X
        = Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C 2) := by
          simp only [Polynomial.C_ofNat]; ring
      _ = Polynomial.X * (Polynomial.X ^ 2 -
            Polynomial.C (Real.sqrt 2) * Polynomial.C (Real.sqrt 2)) := by rw [hsq]
      _ = Polynomial.X * (Polynomial.X - Polynomial.C (Real.sqrt 2)) *
            (Polynomial.X - Polynomial.C (-Real.sqrt 2)) := by
          simp only [Polynomial.C_neg]; ring
  rw [spectrumMultiset_def, hchar, Polynomial.roots_mul, Polynomial.roots_mul,
    Polynomial.roots_X, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  · simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    rw [add_comm ({0} : Multiset ℝ), add_assoc]
  · exact mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero _)
  · exact mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero _))
      (Polynomial.X_sub_C_ne_zero _)

private lemma pathGraph_three_distinctEigenvaluesList :
    distinctEigenvaluesList (pathGraph 3) = [Real.sqrt 2, 0, -Real.sqrt 2] := by
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hpair : ([Real.sqrt 2, 0, -Real.sqrt 2] : List ℝ).Pairwise (· > ·) := by
    rw [List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ⟨?_, List.pairwise_singleton _ _⟩⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hpos
      · rw [List.mem_singleton.mp hx']; linarith
    · intro x hx; rw [List.mem_singleton.mp hx]; linarith
  have hnodup : ([Real.sqrt 2, 0, -Real.sqrt 2] : List ℝ).Nodup :=
    (hpair.imp fun {a b} hab ↦ ne_of_gt hab).nodup
  have hm_eq : (distinctEigenvaluesList (pathGraph 3) : Multiset ℝ) =
      ([Real.sqrt 2, 0, -Real.sqrt 2] : Multiset ℝ) := by
    rw [Multiset.Nodup.ext (Multiset.coe_nodup.mpr (distinctEigenvaluesList_nodup (pathGraph 3)))
      (Multiset.coe_nodup.mpr hnodup)]
    intro θ
    rw [Multiset.mem_coe, Multiset.mem_coe, mem_distinctEigenvaluesList_iff (pathGraph 3),
      spectrumMultiset_pathGraph_three]
    simp [Multiset.insert_eq_cons]
  exact (Multiset.coe_eq_coe.mp hm_eq).eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ (asymm h1 h2).elim)
    (distinctEigenvaluesList_pairwise_gt (pathGraph 3)) hpair

/-- Exact $k = 1$ solver witness on $P_3$. -/
theorem chiSolveOne_pathGraph_three :
    chiSolveOne (pathGraph 3) = ((2 : ℝ) : WithBot ℝ) := by
  have hnum : numDistinctEigenvalues (pathGraph 3) = 3 := by
    rw [numDistinctEigenvalues_def, pathGraph_three_distinctEigenvaluesList]; rfl
  let e : Fin 3 ≃ Fin (numDistinctEigenvalues (pathGraph 3)) := (finCongr hnum).symm
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have heig : ∀ j : Fin 3, distinctEig (pathGraph 3) (e j) =
      if j = 0 then Real.sqrt 2 else if j = 1 then 0 else -Real.sqrt 2 := fun j ↦ by
    rw [distinctEig_def]; fin_cases j <;> simp [e, pathGraph_three_distinctEigenvaluesList]
  have hne1 : Real.sqrt 2 ≠ -Real.sqrt 2 := by linarith
  have hne2 : (-Real.sqrt 2 : ℝ) ≠ Real.sqrt 2 := hne1.symm
  have hmult : ∀ j : Fin 3, distinctEigMult (pathGraph 3) (e j) = 1 := fun j ↦ by
    rw [distinctEigMult_def, eigenvalueMultiplicity_def, spectrumMultiset_pathGraph_three, heig j]
    fin_cases j <;> simp [Multiset.insert_eq_cons, hsqrt.ne', hsqrt.ne, hne1, hne2]
  have hpos : #{i : Fin (Fintype.card (Fin 3)) | 0 < (pathGraph 3).adjEigenvalues i} = 1 := by
    rw [card_adjEigenvalues_filter_eq_sum_distinctEig (pathGraph 3) (fun x ↦ 0 < x),
      Finset.sum_filter, ← Fintype.sum_equiv e
        (fun j : Fin 3 ↦ if 0 < distinctEig (pathGraph 3) (e j)
          then distinctEigMult (pathGraph 3) (e j) else 0)
        (fun j ↦ if 0 < distinctEig (pathGraph 3) j
          then distinctEigMult (pathGraph 3) j else 0) (fun _ ↦ rfl),
      Fin.sum_univ_three, heig 0, heig 1, heig 2, hmult 0, hmult 1, hmult 2]
    have hlt2 : ¬ (0 : ℝ) < -Real.sqrt 2 := not_lt_of_ge (neg_nonpos.mpr hsqrt.le)
    simp [hsqrt, hlt2]
  have hneg : #{i : Fin (Fintype.card (Fin 3)) | (pathGraph 3).adjEigenvalues i < 0} = 1 := by
    rw [card_adjEigenvalues_filter_eq_sum_distinctEig (pathGraph 3) (fun x ↦ x < 0),
      Finset.sum_filter, ← Fintype.sum_equiv e
        (fun j : Fin 3 ↦ if distinctEig (pathGraph 3) (e j) < 0
          then distinctEigMult (pathGraph 3) (e j) else 0)
        (fun j ↦ if distinctEig (pathGraph 3) j < 0
          then distinctEigMult (pathGraph 3) j else 0) (fun _ ↦ rfl),
      Fin.sum_univ_three, heig 0, heig 1, heig 2, hmult 0, hmult 1, hmult 2]
    have hlt3 : ¬ Real.sqrt 2 < 0 := not_lt_of_ge hsqrt.le
    have hlt4 : -Real.sqrt 2 < 0 := neg_neg_of_pos hsqrt
    simp [hlt3, hlt4]
  rw [chiSolveOne_eq, chiInertiaPolyOpt_one_of_exists_adj _ ⟨0, 1, by decide⟩, hpos, hneg]
  norm_num

end Witnesses

end Papers.arxiv_2605_00524
