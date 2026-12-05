module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. S. T. Long, N. M. Nam, T. H. Tai, C.
   Tammer, "The Existence and Stability of Generalized Multi-Source Weber Problems",
   arXiv:2607.27900, https://arxiv.org/abs/2607.27900. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27900.GlobalSolutions

/-!
# Local Optimal Solutions of the Generalized Multi-Source Weber Problem

Local optimality, strict local optimality, stability of active center assignments under small
perturbations, and necessary and sufficient single-source optimality conditions for local optimal
solutions of the generalized multi-source Weber problem, formalized from Section 4.2 of V. S. T.
Long, N. M. Nam, T. H. Tai, and C. Tammer, *The Existence and Stability of Generalized Multi-Source
Weber Problems* (`arXiv:2607.27900`).

## Main declarations

- `Papers.arxiv_2607_27900.IsLocalOptimalSol`,
  `Papers.arxiv_2607_27900.IsStrictLocalOptimalSol`,
  `Papers.arxiv_2607_27900.localSolSet`: local and strict local optimal solutions and the local
  optimal solution set $S_k^{\mathrm{loc}}$.
- `Papers.arxiv_2607_27900.attractedIndices`,
  `Papers.arxiv_2607_27900.attainingCenters`: active target index set $I(\overline{x}^j)$ and
  attaining center index set $J_i(\overline{x})$.
- `Papers.arxiv_2607_27900.exists_radius_attainingCenters_eq`: local invariance of
  $J_i(x)$, $I(x^j)$, and $A_{x^j}$ when each $J_i(\overline{x})$ is a singleton.
- `Papers.arxiv_2607_27900.singleSourceWeberObj`,
  `Papers.arxiv_2607_27900.IsGlobalSingleSourceSol`: single-source subproblem objective $f_1^j$
  and global optimality on $I(\overline{x}^j)$.
- `Papers.arxiv_2607_27900.isLocalOptimalSol_of_singleSourceGlobal`,
  `Papers.arxiv_2607_27900.isLocalOptimalSol_iff_singleSourceGlobal_of_convex`: necessary and
  sufficient characterization of local optimal solutions via single-source subproblems.

## Source correspondence

Anchored to `LNTT-Weber_problem-260423.tex` (`arXiv:2607.27900`),
Section 4.2:
- `\label{deflocal}`: `IsLocalOptimalSol`, `isLocalOptimalSol_def`, `isLocalOptimalSol_iff`,
  `IsStrictLocalOptimalSol`, `isStrictLocalOptimalSol_def`, `isStrictLocalOptimalSol_iff`,
  `IsStrictLocalOptimalSol.isLocalOptimalSol`, `localSolSet`, `localSolSet_def`,
  `mem_localSolSet_iff`, `globalSolSet_subset_localSolSet`.
- `\eqref{L.O.Solution_1}`: `attractedIndices`, `mem_attractedIndices_iff`, `attainingCenters`,
  `mem_attainingCenters_iff`.
- `\label{L.O.Solution_2}`: `exists_radius_attainingCenters_eq`.
- `\eqref{single_source_Weber_problem}` & `\label{L.O.Solution_3}`: `singleSourceWeberObj`,
  `singleSourceWeberObj_def`, `IsGlobalSingleSourceSol`, `isGlobalSingleSourceSol_def`,
  `isGlobalSingleSourceSol_iff`, `isLocalOptimalSol_of_singleSourceGlobal`,
  `isLocalOptimalSol_iff_singleSourceGlobal_of_convex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_27900

open Filter Set Topology
open scoped Pointwise NNReal

/-! ### 1. Local and Strict Local Optimal Solutions -/

/-- A point $\overline{x} \in (\mathbb{R}^d)^k$ is a *local optimal solution* of the generalized
multi-source Weber problem if there exists $\varepsilon > 0$ such that
$f_k(\overline{x}, \Omega) \le f_k(x, \Omega)$ for all $x \in \mathbb{B}(\overline{x}; \varepsilon)$
(Definition `\label{deflocal}`). -/
def IsLocalOptimalSol {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) (xbar : CenterSpace d k) : Prop :=
  ∃ ε > 0, ∀ x ∈ Metric.ball xbar ε, weberObj hk F Ω xbar ≤ weberObj hk F Ω x

/-- Definitional unfolding of `IsLocalOptimalSol`. -/
theorem isLocalOptimalSol_def {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) (xbar : CenterSpace d k) :
    IsLocalOptimalSol hk F Ω xbar =
      (∃ ε > 0, ∀ x ∈ Metric.ball xbar ε, weberObj hk F Ω xbar ≤ weberObj hk F Ω x) := rfl

/-- Characterization of `IsLocalOptimalSol`. -/
@[simp, grind =]
theorem isLocalOptimalSol_iff {d m k : ℕ} {hk : 0 < k} {F : Set (Euclid d)}
    {Ω : Fin m → CompactTarget d} {xbar : CenterSpace d k} :
    IsLocalOptimalSol hk F Ω xbar ↔
      ∃ ε > 0, ∀ x ∈ Metric.ball xbar ε, weberObj hk F Ω xbar ≤ weberObj hk F Ω x := Iff.rfl

/-- A point $\overline{x} \in (\mathbb{R}^d)^k$ is a *strict local optimal solution* if there exists
$\varepsilon > 0$ such that $f_k(\overline{x}, \Omega) < f_k(x, \Omega)$ for all
$x \in \mathbb{B}(\overline{x}; \varepsilon) \setminus \{\overline{x}\}$
(Definition `\label{deflocal}`). -/
def IsStrictLocalOptimalSol {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) (xbar : CenterSpace d k) : Prop :=
  ∃ ε > 0, ∀ x ∈ Metric.ball xbar ε \ {xbar}, weberObj hk F Ω xbar < weberObj hk F Ω x

/-- Definitional unfolding of `IsStrictLocalOptimalSol`. -/
theorem isStrictLocalOptimalSol_def {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) (xbar : CenterSpace d k) :
    IsStrictLocalOptimalSol hk F Ω xbar =
      (∃ ε > 0, ∀ x ∈ Metric.ball xbar ε \ {xbar},
        weberObj hk F Ω xbar < weberObj hk F Ω x) := rfl

/-- Characterization of `IsStrictLocalOptimalSol`. -/
@[simp, grind =]
theorem isStrictLocalOptimalSol_iff {d m k : ℕ} {hk : 0 < k} {F : Set (Euclid d)}
    {Ω : Fin m → CompactTarget d} {xbar : CenterSpace d k} :
    IsStrictLocalOptimalSol hk F Ω xbar ↔
      ∃ ε > 0, ∀ x ∈ Metric.ball xbar ε \ {xbar},
        weberObj hk F Ω xbar < weberObj hk F Ω x := Iff.rfl

/-- Every strict local optimal solution is a local optimal solution. -/
theorem IsStrictLocalOptimalSol.isLocalOptimalSol {d m k : ℕ} {hk : 0 < k} {F : Set (Euclid d)}
    {Ω : Fin m → CompactTarget d} {xbar : CenterSpace d k}
    (h : IsStrictLocalOptimalSol hk F Ω xbar) :
    IsLocalOptimalSol hk F Ω xbar := by
  obtain ⟨ε, hε, hstrict⟩ := h
  refine ⟨ε, hε, fun x hx ↦ ?_⟩
  by_cases hxeq : x = xbar
  · subst hxeq; exact le_rfl
  · exact (hstrict x ⟨hx, hxeq⟩).le

/-- The set $S_k^{\mathrm{loc}}(\Omega)$ of all local optimal solutions of the generalized
multi-source Weber problem (Definition `\label{deflocal}`). -/
def localSolSet {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) : Set (CenterSpace d k) :=
  {x : CenterSpace d k | IsLocalOptimalSol hk F Ω x}

/-- Definitional unfolding of `localSolSet`. -/
theorem localSolSet_def {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) :
    localSolSet hk F Ω = {x : CenterSpace d k | IsLocalOptimalSol hk F Ω x} := rfl

/-- Membership characterization for `localSolSet`. -/
@[simp, grind =]
theorem mem_localSolSet_iff {d m k : ℕ} {hk : 0 < k} {F : Set (Euclid d)}
    {Ω : Fin m → CompactTarget d} {x : CenterSpace d k} :
    x ∈ localSolSet hk F Ω ↔ IsLocalOptimalSol hk F Ω x := Iff.rfl

/-- Every global optimal solution is a local optimal solution: $S_k(\Omega) \subseteq
S_k^{\mathrm{loc}}(\Omega)$. -/
theorem globalSolSet_subset_localSolSet {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) :
    globalSolSet hk F Ω ⊆ localSolSet hk F Ω := by
  intro x hx
  refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
  exact (mem_globalSolSet_iff_forall_le.1 hx) y

/-! ### 2. Active Target and Center Index Sets and Perturbation Stability -/

/-- The index set $I(x^j) = \{i \in I \mid \Omega^i \in A_{x^j}\}$ of targets attracted to center
$x^j$ (`\eqref{L.O.Solution_1}`). -/
noncomputable def attractedIndices {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) (x : CenterSpace d k) (j : Fin k) : Finset (Fin m) :=
  by
    classical
    exact Finset.univ.filter fun i : Fin m ↦ Ω i ∈ attractionSet hk F Ω x j

/-- Membership characterization for `attractedIndices`. -/
@[simp, grind =]
theorem mem_attractedIndices_iff {d m k : ℕ} {hk : 0 < k} {F : Set (Euclid d)}
    {Ω : Fin m → CompactTarget d} {x : CenterSpace d k} {j : Fin k} {i : Fin m} :
    i ∈ attractedIndices hk F Ω x j ↔
      minTime F (Ω i) (x.ofLp j) =
        Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
          (fun r : Fin k ↦ minTime F (Ω i) (x.ofLp r)) := by
  classical
  simp only [attractedIndices, Finset.mem_filter, Finset.mem_univ, true_and, mem_attractionSet_iff]
  refine ⟨?_, fun h ↦ ⟨i, rfl, h⟩⟩
  rintro ⟨p, hp, hmin⟩
  have hval : (Ω p : Set (Euclid d)) = (Ω i : Set (Euclid d)) := congrArg SetLike.coe hp
  simp only [minTime_def, hval] at hmin ⊢
  exact hmin

/-- The index set $J_i(x) = \{j \in J_k \mid \Omega^i \in A_{x^j}\}$ of centers achieving the
minimum minimal time to target $\Omega^i$ (`\eqref{L.O.Solution_1}`). -/
noncomputable def attainingCenters {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) (x : CenterSpace d k) (i : Fin m) : Finset (Fin k) :=
  by
    classical
    exact Finset.univ.filter fun j : Fin k ↦ Ω i ∈ attractionSet hk F Ω x j

/-- Membership characterization for `attainingCenters`. -/
@[simp, grind =]
theorem mem_attainingCenters_iff {d m k : ℕ} {hk : 0 < k} {F : Set (Euclid d)}
    {Ω : Fin m → CompactTarget d} {x : CenterSpace d k} {i : Fin m} {j : Fin k} :
    j ∈ attainingCenters hk F Ω x i ↔
      minTime F (Ω i) (x.ofLp j) =
        Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
          (fun r : Fin k ↦ minTime F (Ω i) (x.ofLp r)) := by
  classical
  simp only [attainingCenters, Finset.mem_filter, Finset.mem_univ, true_and, mem_attractionSet_iff]
  refine ⟨?_, fun h ↦ ⟨i, rfl, h⟩⟩
  rintro ⟨p, hp, hmin⟩
  have hval : (Ω p : Set (Euclid d)) = (Ω i : Set (Euclid d)) := congrArg SetLike.coe hp
  simp only [minTime_def, hval] at hmin ⊢
  exact hmin

/-- **Lemma**: Suppose that for every $i \in I$, the index set
$J_i(\overline{x})$ is a singleton. Then there exists $\varepsilon > 0$ such that for any
$x = (x^1, \dots, x^k)$ with $\|x^j - \overline{x}^j\| < \varepsilon$ for all $j \in J_k$:
(a) $J_i(x) = J_i(\overline{x})$ for all $i \in I$; and
(b) $I(x^j) = I(\overline{x}^j)$ and $A_{x^j} = A_{\overline{x}^j}$ for all $j \in J_k$. -/
theorem exists_radius_attainingCenters_eq {d m k : ℕ} [NeZero d] (hk : 0 < k)
    {F : Set (Euclid d)} (hF : VariationalAnalysis.IsAdmissibleDynamics F)
    (Ω : Fin m → CompactTarget d) (xbar : CenterSpace d k)
    (hsingle : ∀ i : Fin m, (attainingCenters hk F Ω xbar i).card = 1) :
    ∃ ε > 0, ∀ x : CenterSpace d k, (∀ j : Fin k, ‖x.ofLp j - xbar.ofLp j‖ < ε) →
      (∀ i : Fin m, attainingCenters hk F Ω x i = attainingCenters hk F Ω xbar i) ∧
      (∀ j : Fin k, attractedIndices hk F Ω x j = attractedIndices hk F Ω xbar j ∧
        attractionSet hk F Ω x j = attractionSet hk F Ω xbar j) := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨1, zero_lt_one, fun x _ ↦ ⟨fun i ↦ Fin.elim0 i, fun j ↦ ⟨?_, ?_⟩⟩⟩
    · ext i; exact Fin.elim0 i
    · ext K
      simp only [mem_attractionSet_iff]
      exact ⟨fun ⟨i, _, _⟩ ↦ Fin.elim0 i, fun ⟨i, _, _⟩ ↦ Fin.elim0 i⟩
  · by_cases hk1 : k = 1
    · subst hk1
      refine ⟨1, zero_lt_one, fun x _ ↦ ?_⟩
      have hJ : ∀ y : CenterSpace d 1, ∀ i : Fin m, attainingCenters Nat.one_pos F Ω y i = {0} := by
        intro y i
        ext j
        fin_cases j
        simp [Finset.univ_unique]
      have hI : ∀ y : CenterSpace d 1, ∀ j : Fin 1,
          attractedIndices Nat.one_pos F Ω y j = Finset.univ := by
        intro y j
        fin_cases j
        ext i
        simp [Finset.univ_unique]
      have hA : ∀ y : CenterSpace d 1, ∀ j : Fin 1,
          attractionSet Nat.one_pos F Ω y j = Set.range Ω := by
        intro y j
        fin_cases j
        ext K
        simp only [mem_attractionSet_iff, Finset.univ_unique, Finset.inf'_singleton, Set.mem_range]
        have h0 : (⟨0, Nat.one_pos⟩ : Fin 1) = default := Subsingleton.elim _ _
        exact ⟨fun ⟨i, hi, _⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi, by rw [h0]⟩⟩
      exact ⟨fun i ↦ by rw [hJ x i, hJ xbar i],
        fun j ↦ ⟨by rw [hI x j, hI xbar j], by rw [hA x j, hA xbar j]⟩⟩
    · have hk2 : 2 ≤ k := by omega
      have hPpos : 0 < setNorm (polarSet F) := setNorm_polarSet_pos hF
      have hj_ex : ∀ i : Fin m, ∃ ji : Fin k, attainingCenters hk F Ω xbar i = {ji} :=
        fun i ↦ Finset.card_eq_one.1 (hsingle i)
      choose j_of hj_of using hj_ex
      have h_strict_i : ∀ i : Fin m, ∀ j : Fin k, j ≠ j_of i →
          minTime F (Ω i) (xbar.ofLp (j_of i)) < minTime F (Ω i) (xbar.ofLp j) := by
        intro i j hj_ne
        have hmem_ji : j_of i ∈ attainingCenters hk F Ω xbar i := by rw [hj_of i]; simp
        have hnot_j : j ∉ attainingCenters hk F Ω xbar i := by rw [hj_of i]; simp [hj_ne]
        rw [mem_attainingCenters_iff] at hmem_ji hnot_j
        have hle : Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
            (fun r : Fin k ↦ minTime F (Ω i) (xbar.ofLp r)) ≤ minTime F (Ω i) (xbar.ofLp j) :=
          Finset.inf'_le _ (Finset.mem_univ j)
        exact lt_of_le_of_ne (hmem_ji.trans_le hle) (fun heq ↦ hnot_j (heq.symm.trans hmem_ji))
      let δ : Fin m → ℝ := fun i ↦
        have hne_erase : (Finset.univ.erase (j_of i)).Nonempty := by
          have hk_card : 1 < (Finset.univ : Finset (Fin k)).card := by
            simpa using (by omega : 1 < k)
          obtain ⟨r, _, hr⟩ := Finset.exists_mem_ne hk_card (j_of i)
          exact ⟨r, Finset.mem_erase.2 ⟨hr, Finset.mem_univ r⟩⟩
        Finset.univ.erase (j_of i) |>.inf' hne_erase
          (fun j : Fin k ↦ minTime F (Ω i) (xbar.ofLp j) - minTime F (Ω i) (xbar.ofLp (j_of i)))
      have hδ_pos : ∀ i : Fin m, 0 < δ i := by
        intro i
        dsimp only [δ]
        rw [Finset.lt_inf'_iff]
        intro j hj
        have hj_ne : j ≠ j_of i := (Finset.mem_erase.1 hj).1
        linarith [h_strict_i i j hj_ne]
      have hm_pos : 0 < m := by omega
      let ε : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hm_pos⟩⟩)
        (fun i : Fin m ↦ δ i / (4 * setNorm (polarSet F)))
      have hε_pos : 0 < ε := by
        dsimp only [ε]
        rw [Finset.lt_inf'_iff]
        intro i _
        have := hδ_pos i
        positivity
      refine ⟨ε, hε_pos, fun x hx ↦ ?_⟩
      have hJ_eq : ∀ i : Fin m, attainingCenters hk F Ω x i = attainingCenters hk F Ω xbar i := by
        intro i
        rw [hj_of i]
        have hε_le : ε ≤ δ i / (4 * setNorm (polarSet F)) :=
          Finset.inf'_le (f := fun p : Fin m ↦ δ p / (4 * setNorm (polarSet F)))
            (Finset.mem_univ i)
        have hlip := lipschitzWith_minTime hF (Ω i)
        have h_pert_ji : minTime F (Ω i) (x.ofLp (j_of i)) <
            minTime F (Ω i) (xbar.ofLp (j_of i)) + δ i / 2 := by
          have h1 := LipschitzWith.dist_le_mul hlip (x.ofLp (j_of i)) (xbar.ofLp (j_of i))
          rw [Real.dist_eq, dist_eq_norm] at h1
          change |minTime F (Ω i) (x.ofLp (j_of i)) - minTime F (Ω i) (xbar.ofLp (j_of i))| ≤
            setNorm (polarSet F) * ‖x.ofLp (j_of i) - xbar.ofLp (j_of i)‖ at h1
          have h2 : ‖x.ofLp (j_of i) - xbar.ofLp (j_of i)‖ < ε := hx (j_of i)
          have h3 : setNorm (polarSet F) * ‖x.ofLp (j_of i) - xbar.ofLp (j_of i)‖ ≤
              setNorm (polarSet F) * (δ i / (4 * setNorm (polarSet F))) :=
            mul_le_mul_of_nonneg_left (h2.le.trans hε_le) hPpos.le
          have h4 : setNorm (polarSet F) * (δ i / (4 * setNorm (polarSet F))) = δ i / 4 := by
            field_simp [hPpos.ne']
          have hδi := hδ_pos i
          linarith [le_abs_self
            (minTime F (Ω i) (x.ofLp (j_of i)) - minTime F (Ω i) (xbar.ofLp (j_of i)))]
        have h_strict_x : ∀ j : Fin k, j ≠ j_of i →
            minTime F (Ω i) (x.ofLp (j_of i)) < minTime F (Ω i) (x.ofLp j) := by
          intro j hj_ne
          have h1 := LipschitzWith.dist_le_mul hlip (xbar.ofLp j) (x.ofLp j)
          rw [Real.dist_eq, dist_eq_norm] at h1
          change |minTime F (Ω i) (xbar.ofLp j) - minTime F (Ω i) (x.ofLp j)| ≤
            setNorm (polarSet F) * ‖xbar.ofLp j - x.ofLp j‖ at h1
          have h2 : ‖xbar.ofLp j - x.ofLp j‖ < ε := by rw [norm_sub_rev]; exact hx j
          have h3 : setNorm (polarSet F) * ‖xbar.ofLp j - x.ofLp j‖ ≤
              setNorm (polarSet F) * (δ i / (4 * setNorm (polarSet F))) :=
            mul_le_mul_of_nonneg_left (h2.le.trans hε_le) hPpos.le
          have h4 : setNorm (polarSet F) * (δ i / (4 * setNorm (polarSet F))) = δ i / 4 := by
            field_simp [hPpos.ne']
          have hδ_le : δ i ≤ minTime F (Ω i) (xbar.ofLp j) - minTime F (Ω i) (xbar.ofLp (j_of i)) :=
            Finset.inf'_le
              (f := fun r : Fin k ↦
                minTime F (Ω i) (xbar.ofLp r) - minTime F (Ω i) (xbar.ofLp (j_of i)))
              (Finset.mem_erase.2 ⟨hj_ne, Finset.mem_univ j⟩)
          have hδi := hδ_pos i
          linarith [le_abs_self (minTime F (Ω i) (xbar.ofLp j) - minTime F (Ω i) (x.ofLp j))]
        ext j
        simp only [mem_attainingCenters_iff, Finset.mem_singleton]
        constructor
        · intro hmin
          by_contra hj_ne
          have hle : Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
              (fun r : Fin k ↦ minTime F (Ω i) (x.ofLp r)) ≤ minTime F (Ω i) (x.ofLp (j_of i)) :=
            Finset.inf'_le _ (Finset.mem_univ (j_of i))
          linarith [h_strict_x j hj_ne]
        · intro hjeq
          subst hjeq
          refine le_antisymm ?_ (Finset.inf'_le _ (Finset.mem_univ (j_of i)))
          rw [Finset.le_inf'_iff]
          intro r _
          by_cases hr : r = j_of i
          · subst hr; exact le_rfl
          · exact (h_strict_x r hr).le
      refine ⟨hJ_eq, fun j ↦ ⟨?_, ?_⟩⟩
      · ext i
        have h1 : j ∈ attainingCenters hk F Ω x i ↔ i ∈ attractedIndices hk F Ω x j := by
          simp
        have h2 : j ∈ attainingCenters hk F Ω xbar i ↔ i ∈ attractedIndices hk F Ω xbar j := by
          simp
        rw [← h1, ← h2, hJ_eq i]
      · ext K
        simp only [mem_attractionSet_iff]
        constructor
        · rintro ⟨i, rfl, hmin⟩
          have hj_mem : j ∈ attainingCenters hk F Ω x i := mem_attainingCenters_iff.2 hmin
          rw [hJ_eq i, mem_attainingCenters_iff] at hj_mem
          exact ⟨i, rfl, hj_mem⟩
        · rintro ⟨i, rfl, hmin⟩
          have hj_mem : j ∈ attainingCenters hk F Ω xbar i := mem_attainingCenters_iff.2 hmin
          rw [← hJ_eq i, mem_attainingCenters_iff] at hj_mem
          exact ⟨i, rfl, hj_mem⟩

/-! ### 3. Single-Source Decomposition and Optimality Conditions -/

/-- Objective function $f_1^j(z) = \sum_{i \in I(\overline{x}^j)} T_F(z, \Omega^i)$ of the
generalized single-source Weber subproblem associated with cluster $I(\overline{x}^j)$
(`\eqref{single_source_Weber_problem}`). -/
noncomputable def singleSourceWeberObj {d m : ℕ} (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) (I_sub : Finset (Fin m)) (z : Euclid d) : ℝ :=
  ∑ i ∈ I_sub, minTime F (Ω i) z

/-- Definitional unfolding of `singleSourceWeberObj`. -/
theorem singleSourceWeberObj_def {d m : ℕ} (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) (I_sub : Finset (Fin m)) (z : Euclid d) :
    singleSourceWeberObj F Ω I_sub z = ∑ i ∈ I_sub, minTime F (Ω i) z := rfl

/-- Global optimality of $\overline{z} \in \mathbb{R}^d$ for the single-source subproblem on
$I_{\mathrm{sub}} \subseteq I$. -/
def IsGlobalSingleSourceSol {d m : ℕ} (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) (I_sub : Finset (Fin m)) (zbar : Euclid d) : Prop :=
  ∀ z : Euclid d, singleSourceWeberObj F Ω I_sub zbar ≤ singleSourceWeberObj F Ω I_sub z

/-- Definitional unfolding of `IsGlobalSingleSourceSol`. -/
theorem isGlobalSingleSourceSol_def {d m : ℕ} (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) (I_sub : Finset (Fin m)) (zbar : Euclid d) :
    IsGlobalSingleSourceSol F Ω I_sub zbar =
      (∀ z : Euclid d,
        singleSourceWeberObj F Ω I_sub zbar ≤ singleSourceWeberObj F Ω I_sub z) := rfl

/-- Characterization of `IsGlobalSingleSourceSol`. -/
@[simp, grind =]
theorem isGlobalSingleSourceSol_iff {d m : ℕ} {F : Set (Euclid d)}
    {Ω : Fin m → CompactTarget d} {I_sub : Finset (Fin m)} {zbar : Euclid d} :
    IsGlobalSingleSourceSol F Ω I_sub zbar ↔
      ∀ z : Euclid d, singleSourceWeberObj F Ω I_sub zbar ≤ singleSourceWeberObj F Ω I_sub z :=
  Iff.rfl

/-- **Theorem (`\label{L.O.Solution_3}`, sufficiency `(a) ⇒ (b)`)**: Let $\overline{x} \in
(\mathbb{R}^d)^k$ and suppose $J_i(\overline{x})$ is a singleton for every $i \in I$. If for every
$j \in J_k$ with $A_{\overline{x}^j} \ne \emptyset$, $\overline{x}^j$ is a global optimal solution
of the single-source Weber problem on $I(\overline{x}^j)$, then $\overline{x}$ is a local optimal
solution of the multi-source Weber problem. -/
theorem isLocalOptimalSol_of_singleSourceGlobal {d m k : ℕ} [NeZero d] (hk : 0 < k)
    {F : Set (Euclid d)} (hF : VariationalAnalysis.IsAdmissibleDynamics F)
    (Ω : Fin m → CompactTarget d) (xbar : CenterSpace d k)
    (hsingle : ∀ i : Fin m, (attainingCenters hk F Ω xbar i).card = 1)
    (hsub : ∀ j : Fin k, IsAttractive hk F Ω xbar j →
      IsGlobalSingleSourceSol F Ω (attractedIndices hk F Ω xbar j) (xbar.ofLp j)) :
    IsLocalOptimalSol hk F Ω xbar := by
  obtain ⟨ε, hε, hstab⟩ := exists_radius_attainingCenters_eq hk hF Ω xbar hsingle
  refine ⟨ε, hε, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hcomp_bound : ∀ j : Fin k, ‖x.ofLp j - xbar.ofLp j‖ < ε :=
    fun j ↦ lt_of_le_of_lt (PiLp.norm_apply_le (x - xbar) j) hx
  obtain ⟨hJ, hI⟩ := hstab x hcomp_bound
  have hj_ex : ∀ i : Fin m, ∃ ji : Fin k, attainingCenters hk F Ω xbar i = {ji} :=
    fun i ↦ Finset.card_eq_one.1 (hsingle i)
  choose j_of hj_of using hj_ex
  have hmin_xbar : ∀ i : Fin m,
      Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
        (fun r : Fin k ↦ minTime F (Ω i) (xbar.ofLp r)) = minTime F (Ω i) (xbar.ofLp (j_of i)) := by
    intro i
    have hmem : j_of i ∈ attainingCenters hk F Ω xbar i := by rw [hj_of i]; simp
    exact (mem_attainingCenters_iff.1 hmem).symm
  have hmin_x : ∀ i : Fin m,
      Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
        (fun r : Fin k ↦ minTime F (Ω i) (x.ofLp r)) = minTime F (Ω i) (x.ofLp (j_of i)) := by
    intro i
    have hmem : j_of i ∈ attainingCenters hk F Ω x i := by rw [hJ i, hj_of i]; simp
    exact (mem_attainingCenters_iff.1 hmem).symm
  have hpart : ∀ y : CenterSpace d k,
      ∑ i : Fin m, minTime F (Ω i) (y.ofLp (j_of i)) =
        ∑ j : Fin k, ∑ i ∈ attractedIndices hk F Ω xbar j, minTime F (Ω i) (y.ofLp j) := by
    intro y
    have h_fib : ∀ i : Fin m, minTime F (Ω i) (y.ofLp (j_of i)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i ∈ attractedIndices hk F Ω xbar j),
          minTime F (Ω i) (y.ofLp j) := by
      intro i
      have hfilt : Finset.univ.filter (fun j : Fin k ↦ i ∈ attractedIndices hk F Ω xbar j) =
          {j_of i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        have h1 : i ∈ attractedIndices hk F Ω xbar j ↔ j ∈ attainingCenters hk F Ω xbar i := by
          simp
        rw [h1, hj_of i, Finset.mem_singleton]
      rw [hfilt, Finset.sum_singleton]
    simp_rw [h_fib]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm (β := ℝ) (s := (Finset.univ : Finset (Fin m)))
      (t := (Finset.univ : Finset (Fin k)))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp
  rw [weberObj_def, weberObj_def]
  simp_rw [hmin_xbar, hmin_x]
  rw [hpart xbar, hpart x]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hattr : IsAttractive hk F Ω xbar j
  · exact hsub j hattr (x.ofLp j)
  · have hemp : attractedIndices hk F Ω xbar j = ∅ := by
      ext i
      simp only [Finset.notMem_empty, iff_false]
      intro hi
      exact hattr ⟨Ω i, ⟨i, rfl, mem_attractedIndices_iff.1 hi⟩⟩
    simp [hemp]

/-- **Theorem (`\label{L.O.Solution_3}`, full equivalence under convexity)**: Suppose each target
$\Omega^i$ is convex and $J_i(\overline{x})$ is a singleton for every $i \in I$. Then
$\overline{x}$ is a local optimal solution of the multi-source Weber problem if and only if for
every $j \in J_k$ with $A_{\overline{x}^j} \ne \emptyset$, $\overline{x}^j$ is a global optimal
solution of the single-source Weber problem on $I(\overline{x}^j)$. -/
theorem isLocalOptimalSol_iff_singleSourceGlobal_of_convex {d m k : ℕ} [NeZero d] (hk : 0 < k)
    {F : Set (Euclid d)} (hF : VariationalAnalysis.IsAdmissibleDynamics F)
    {Ω : Fin m → CompactTarget d} (hΩconv : ∀ i : Fin m, Convex ℝ (Ω i : Set (Euclid d)))
    (xbar : CenterSpace d k)
    (hsingle : ∀ i : Fin m, (attainingCenters hk F Ω xbar i).card = 1) :
    IsLocalOptimalSol hk F Ω xbar ↔
      ∀ j : Fin k, IsAttractive hk F Ω xbar j →
        IsGlobalSingleSourceSol F Ω (attractedIndices hk F Ω xbar j) (xbar.ofLp j) := by
  refine ⟨fun hloc j hattr ↦ ?_, isLocalOptimalSol_of_singleSourceGlobal hk hF Ω xbar hsingle⟩
  obtain ⟨ε₁, hε₁, hmin₁⟩ := hloc
  obtain ⟨ε₂, hε₂, hstab⟩ := exists_radius_attainingCenters_eq hk hF Ω xbar hsingle
  have hk_pos_real : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.2 (Nat.cast_pos.2 hk)
  let ε : ℝ := min (ε₁ / Real.sqrt k) ε₂
  have hε_pos : 0 < ε := lt_min (div_pos hε₁ hk_pos_real) hε₂
  have hlocal_j : ∀ y ∈ Metric.ball (xbar.ofLp j) ε,
      singleSourceWeberObj F Ω (attractedIndices hk F Ω xbar j) (xbar.ofLp j) ≤
        singleSourceWeberObj F Ω (attractedIndices hk F Ω xbar j) y := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    let xhat : CenterSpace d k :=
      WithLp.toLp 2 fun r ↦ if r = j then y else xbar.ofLp r
    have hcomp_bound : ∀ r : Fin k, ‖xhat.ofLp r - xbar.ofLp r‖ < ε := by
      intro r
      by_cases hr : r = j
      · subst hr; simpa [xhat] using hy
      · simp [xhat, hr, hε_pos]
    have hxhat_ball : xhat ∈ Metric.ball xbar ε₁ := by
      rw [Metric.mem_ball, dist_eq_norm, PiLp.norm_eq_of_L2]
      have hsum : ∑ r : Fin k, ‖xhat.ofLp r - xbar.ofLp r‖ ^ 2 ≤ k * ε ^ 2 := by
        calc ∑ r : Fin k, ‖xhat.ofLp r - xbar.ofLp r‖ ^ 2 ≤ ∑ _ : Fin k, ε ^ 2 :=
              Finset.sum_le_sum fun r _ ↦ sq_le_sq.2 (by
                rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hε_pos.le]
                exact (hcomp_bound r).le)
          _ = k * ε ^ 2 := by simp
      have hsq : Real.sqrt (∑ r : Fin k, ‖xhat.ofLp r - xbar.ofLp r‖ ^ 2) ≤ Real.sqrt k * ε := by
        calc Real.sqrt (∑ r : Fin k, ‖xhat.ofLp r - xbar.ofLp r‖ ^ 2)
            ≤ Real.sqrt (k * ε ^ 2) := Real.sqrt_le_sqrt hsum
          _ = Real.sqrt k * ε := by
              rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq hε_pos.le]
      have hε_le₁ : ε ≤ ε₁ / Real.sqrt k := min_le_left _ _
      have hmul : Real.sqrt k * ε ≤ ε₁ := by
        calc Real.sqrt k * ε ≤ Real.sqrt k * (ε₁ / Real.sqrt k) :=
              mul_le_mul_of_nonneg_left hε_le₁ hk_pos_real.le
          _ = ε₁ := mul_div_cancel₀ ε₁ hk_pos_real.ne'
      refine lt_of_lt_of_le ?_ hmul
      by_contra! hge
      have heq_sq : Real.sqrt (∑ r : Fin k, ‖xhat.ofLp r - xbar.ofLp r‖ ^ 2) = Real.sqrt k * ε :=
        le_antisymm hsq hge
      have hsum_eq : ∑ r : Fin k, ‖xhat.ofLp r - xbar.ofLp r‖ ^ 2 = k * ε ^ 2 := by
        have hsq_both := congrArg (fun t ↦ t ^ 2) heq_sq
        dsimp only at hsq_both
        rw [Real.sq_sqrt (Finset.sum_nonneg fun r _ ↦ sq_nonneg _), mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg k)] at hsq_both
        exact hsq_both
      let r₀ : Fin k := ⟨0, hk⟩
      have hlt0 : ‖xhat.ofLp r₀ - xbar.ofLp r₀‖ ^ 2 < ε ^ 2 := sq_lt_sq.2 (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hε_pos.le]
        exact hcomp_bound r₀)
      have hlt_sum : ∑ r : Fin k, ‖xhat.ofLp r - xbar.ofLp r‖ ^ 2 < ∑ _ : Fin k, ε ^ 2 :=
        Finset.sum_lt_sum (fun r _ ↦ sq_le_sq.2 (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hε_pos.le]
          exact (hcomp_bound r).le)) ⟨r₀, Finset.mem_univ r₀, hlt0⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt_sum
      linarith
    have hcomp_bound₂ : ∀ r : Fin k, ‖xhat.ofLp r - xbar.ofLp r‖ < ε₂ :=
      fun r ↦ lt_of_lt_of_le (hcomp_bound r) (min_le_right _ _)
    obtain ⟨hJ, hI⟩ := hstab xhat hcomp_bound₂
    have hle_obj : weberObj hk F Ω xbar ≤ weberObj hk F Ω xhat := hmin₁ _ hxhat_ball
    rw [weberObj_def, weberObj_def] at hle_obj
    let I_j := attractedIndices hk F Ω xbar j
    have hfilt_eq : Finset.univ.filter (fun i ↦ i ∈ I_j) = I_j := by ext i; simp
    have h_split_xbar :
        ∑ i : Fin m, Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
          (fun r : Fin k ↦ minTime F (Ω i) (xbar.ofLp r)) =
        (∑ i ∈ I_j, minTime F (Ω i) (xbar.ofLp j)) +
        ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i ∈ I_j),
          Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
            (fun r : Fin k ↦ minTime F (Ω i) (xbar.ofLp r)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ I_j)]
      congr 1
      rw [hfilt_eq]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact (mem_attractedIndices_iff.1 hi).symm
    have h_split_xhat :
        ∑ i : Fin m, Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
          (fun r : Fin k ↦ minTime F (Ω i) (xhat.ofLp r)) =
        (∑ i ∈ I_j, minTime F (Ω i) y) +
        ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i ∈ I_j),
          Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
            (fun r : Fin k ↦ minTime F (Ω i) (xhat.ofLp r)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ I_j)]
      congr 1
      rw [hfilt_eq]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hmem_bar : j ∈ attainingCenters hk F Ω xbar i :=
        mem_attainingCenters_iff.2 (mem_attractedIndices_iff.1 hi)
      have hmem_hat : j ∈ attainingCenters hk F Ω xhat i := by rw [hJ i]; exact hmem_bar
      have heq := (mem_attainingCenters_iff.1 hmem_hat).symm
      simpa [xhat] using heq
    have h_out :
        ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i ∈ I_j),
          Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
            (fun r : Fin k ↦ minTime F (Ω i) (xbar.ofLp r)) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i ∈ I_j),
          Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
            (fun r : Fin k ↦ minTime F (Ω i) (xhat.ofLp r)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hnot : j ∉ attainingCenters hk F Ω xbar i := by
        have hi_not : ¬ i ∈ I_j := (Finset.mem_filter.1 hi).2
        intro hmem
        exact hi_not (mem_attractedIndices_iff.2 (mem_attainingCenters_iff.1 hmem))
      have hnot_hat : j ∉ attainingCenters hk F Ω xhat i := by rw [hJ i]; exact hnot
      obtain ⟨r₁, _, hr₁⟩ := Finset.exists_mem_eq_inf'
        (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩) (fun r : Fin k ↦ minTime F (Ω i) (xbar.ofLp r))
      have hr₁_ne : r₁ ≠ j := fun h ↦ hnot (mem_attainingCenters_iff.2 (h ▸ hr₁.symm))
      obtain ⟨r₂, _, hr₂⟩ := Finset.exists_mem_eq_inf'
        (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩) (fun r : Fin k ↦ minTime F (Ω i) (xhat.ofLp r))
      have hr₂_ne : r₂ ≠ j := fun h ↦ hnot_hat (mem_attainingCenters_iff.2 (h ▸ hr₂.symm))
      refine le_antisymm ?_ ?_
      · rw [hr₂]
        have h_eq_r₂ : xhat.ofLp r₂ = xbar.ofLp r₂ := by simp [xhat, hr₂_ne]
        rw [h_eq_r₂]
        exact Finset.inf'_le _ (Finset.mem_univ r₂)
      · rw [hr₁]
        have h_eq_r₁ : xbar.ofLp r₁ = xhat.ofLp r₁ := by simp [xhat, hr₁_ne]
        rw [h_eq_r₁]
        exact Finset.inf'_le _ (Finset.mem_univ r₁)
    change ∑ i ∈ I_j, minTime F (Ω i) (xbar.ofLp j) ≤ ∑ i ∈ I_j, minTime F (Ω i) y
    linarith
  have hconv : ConvexOn ℝ Set.univ (singleSourceWeberObj F Ω (attractedIndices hk F Ω xbar j)) := by
    classical
    rw [show singleSourceWeberObj F Ω (attractedIndices hk F Ω xbar j) =
      fun z ↦ ∑ i ∈ attractedIndices hk F Ω xbar j, minTime F (Ω i) z from rfl]
    refine Finset.induction_on (attractedIndices hk F Ω xbar j) ?_ ?_
    · simpa using (convexOn_const (0 : ℝ) convex_univ :
        ConvexOn ℝ Set.univ fun _ : Euclid d ↦ (0 : ℝ))
    · intro i s hi ih
      simp only [Finset.sum_insert hi]
      exact (convexOn_minTime hF (hΩconv i)).add ih
  intro z
  by_contra! hlt
  have hdiff_pos : 0 < ‖z - xbar.ofLp j‖ := by
    rw [norm_pos_iff]
    intro heq
    rw [sub_eq_zero] at heq
    subst heq
    exact (lt_irrefl _) hlt
  let t : ℝ := min (1 / 2) (ε / (2 * ‖z - xbar.ofLp j‖))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let w : Euclid d := (1 - t) • xbar.ofLp j + t • z
  have hw_ball : w ∈ Metric.ball (xbar.ofLp j) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : w - xbar.ofLp j = t • (z - xbar.ofLp j) := by
      dsimp only [w]
      module
    rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    calc t * ‖z - xbar.ofLp j‖ ≤ (ε / (2 * ‖z - xbar.ofLp j‖)) * ‖z - xbar.ofLp j‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ = ε / 2 := by field_simp [hdiff_pos.ne']
      _ < ε := half_lt_self hε_pos
  have hconv_w := hconv.2 (Set.mem_univ (xbar.ofLp j)) (Set.mem_univ z)
    (by linarith : 0 ≤ 1 - t) ht_pos.le (by ring : (1 - t) + t = 1)
  rw [smul_eq_mul, smul_eq_mul] at hconv_w
  have hle_w := hlocal_j w hw_ball
  nlinarith

end Papers.arxiv_2607_27900
