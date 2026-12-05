module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Guo, Tao Hu, Quanyu Tang, "The
   number of Laplacian eigenvalues of trees less than one", arXiv:2610.06899,
   https://arxiv.org/abs/2610.06899v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06899.Defs
import Papers.arxiv_2610_06899.Preliminaries
import Papers.arxiv_2610_06899.Section2_Spectral
import Papers.arxiv_2610_06899.Section3A_Lemmas
import Papers.arxiv_2610_06899.Section3B_Structure
import Papers.arxiv_2610_06899.Section3B_CLemma
import Papers.arxiv_2610_06899.Section4_Sufficiency
import Papers.arxiv_2610_06899.Section4_SmallDiam

/-!
# Characterization of Extremal Laplacian Trees (Corollary 3.11, Theorem 1.4, Corollaries 4.1–4.2)

This module formalizes the complete structural characterization and its immediate corollaries from
Jiaxin Guo, Tao Hu, and Quanyu Tang, *"The number of Laplacian eigenvalues of trees less than
one"* (`arXiv:2610.06899v1`), under standard Lean axioms:

1. **Corollary 3.11 (`cor:d-zero`, lines 673–683)**:
   `isClassOne_or_isClassTwo_of_diam_mod_three_eq_zero` — for a finite tree $T$ of diameter
   $d = 3k$ ($k \ge 2$) with $\mathrm{dist}(w, P) \le 2$ from a diametral path $P$ and
   $m_T[0,1) = \lceil(d+1)/3\rceil$, $T$ belongs to Class (i) or Class (ii).
2. **Theorem 1.4 (`thm:classification-intro`, lines 156–178 & 689–744)**:
   `lapCountLtOne_eq_ceilDivThree_diam_iff` and
   `isExtremalLapTree_iff_isClassOne_or_isClassTwo` — a finite tree $T$ of diameter $d$ satisfies
   $m_T[0,1) = \lceil(d+1)/3\rceil$ if and only if $T$ belongs to Class (i) (caterpillars with
   pendant leaves only at internal vertices of a minimum dominating set of a diametral path) or
   Class (ii) ($d = 3k \ge 6$ with one attached star $K_{1,t}$ at $v_{3r}$ and admissible pendant
   leaves).
3. **Corollary 4.1 (`cor:d-mod-2`, lines 746–756)**:
   `lapCountLtOne_eq_ceilDivThree_diam_iff_mod_three_eq_two` — when $d = 3k + 2$, equality holds
   if and only if $T$ is obtained from $P_{3k+3}$ by attaching pendant leaves only at
   $\{v_1, v_4, \dots, v_{3k+1}\}$.
4. **Corollary 4.2 (`cor:domination-equivalence`, lines 758–770)**:
   `lapCountLtOne_eq_ceilDivThree_diam_iff_dominationNumber_eq` — for every finite tree $T$ of
   diameter $d$, $m_T[0,1) = \lceil(d+1)/3\rceil$ if and only if
   $\gamma(T) = \lceil(d+1)/3\rceil$.
-/

public section

namespace Papers.arxiv_2610_06899

open SimpleGraph Finset

/-! ### 1. Corollary 3.11 (`cor:d-zero`, lines 673–683) -/

/-- **Corollary 3.11 (`cor:d-zero`, lines 673–683)**:
Let `T` be a finite tree of diameter `d = 3 * k` (`k ≥ 2`) with a diametral path `p` such that
every vertex of `T` has distance at most `2` from `p`. If `lapCountLtOne T = ceilDivThree T.diam`,
then `T` belongs to Class (i) or Class (ii) of Theorem 1.4. -/
theorem isClassOne_or_isClassTwo_of_diam_mod_three_eq_zero {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {k : ℕ} (hk : 2 ≤ k) (hd : T.diam = 3 * k)
    {u₀ v₀ : V} {p : T.Walk u₀ v₀} (hp : IsDiametralPath T p)
    (hdist2 : HasMaxDistFromPathTwo T p) (heq : lapCountLtOne T = ceilDivThree T.diam) :
    IsClassOneExtremalTree T ∨ IsClassTwoExtremalTree T :=
  isClassOne_or_isClassTwo_of_avoidsForbiddenC hT hk hd hp hdist2
    (avoidsForbiddenC_of_lapCountLtOne_eq hT hk hd hp heq).1

/-! ### 2. Theorem 1.4 (`thm:classification-intro`, lines 156–178 & 689–744) -/

/-- **Theorem 1.4 (`thm:classification-intro`, lines 156–178 & 689–744)**:
A finite tree `T` of diameter `d` satisfies `lapCountLtOne T = ceilDivThree T.diam` if and only
if `T` belongs to Class (i) (`IsClassOneExtremalTree T`) or Class (ii)
(`IsClassTwoExtremalTree T`). -/
theorem lapCountLtOne_eq_ceilDivThree_diam_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    lapCountLtOne T = ceilDivThree T.diam ↔
      IsClassOneExtremalTree T ∨ IsClassTwoExtremalTree T := by
  constructor
  · intro heq
    by_cases h0 : T.diam = 0
    · exact Or.inl (isClassOneExtremalTree_of_diam_eq_zero hT h0)
    by_cases h1 : T.diam = 1
    · exact Or.inl (isClassOneExtremalTree_of_diam_eq_one hT h1)
    by_cases h3 : T.diam = 3
    · exact Or.inl (isClassOneExtremalTree_of_diam_eq_three hT h3)
    have hExt : IsExtremalLapTree T := (isExtremalLapTree_iff T).mpr ⟨hT, heq⟩
    obtain ⟨u₀, v₀, p, hp⟩ := exists_diametralPath hT
    have hdist2 : HasMaxDistFromPathTwo T p := hasMaxDistFromPathTwo_of_isExtremalLapTree hExt hp
    have hmod : T.diam % 3 = 0 ∨ T.diam % 3 = 1 ∨ T.diam % 3 = 2 := by omega
    rcases hmod with hm0 | hm1 | hm2
    · let k := T.diam / 3
      have hk : 2 ≤ k := by omega
      have hd : T.diam = 3 * k := by omega
      exact isClassOne_or_isClassTwo_of_diam_mod_three_eq_zero hT hk hd hp hdist2 heq
    · let k := T.diam / 3
      have hk : 1 ≤ k := by omega
      have hd : T.diam = 3 * k + 1 := by omega
      exact Or.inl (isClassOneExtremalTree_of_diam_mod_three_eq_one hT hk hp hd hdist2 heq)
    · let k := T.diam / 3
      have hd : T.diam = 3 * k + 2 := by omega
      exact Or.inl (isClassOneExtremalTree_of_diam_mod_three_eq_two hT hp hd hdist2 heq)
  · intro hcls
    exact ((isExtremalLapTree_iff T).mp (isExtremalLapTree_of_isClassOne_or_isClassTwo hcls)).2

/-- **Theorem 1.4 (`IsExtremalLapTree` form)**:
A finite graph `T` is an extremal Laplacian tree (`IsExtremalLapTree T`) if and only if `T`
belongs to Class (i) (`IsClassOneExtremalTree T`) or Class (ii) (`IsClassTwoExtremalTree T`). -/
theorem isExtremalLapTree_iff_isClassOne_or_isClassTwo {V : Type*} [Fintype V]
    {T : SimpleGraph V} :
    IsExtremalLapTree T ↔ IsClassOneExtremalTree T ∨ IsClassTwoExtremalTree T := by
  constructor
  · intro hExt
    obtain ⟨hT, heq⟩ := (isExtremalLapTree_iff T).mp hExt
    exact (lapCountLtOne_eq_ceilDivThree_diam_iff hT).mp heq
  · exact isExtremalLapTree_of_isClassOne_or_isClassTwo

/-! ### 3. Corollary 4.1 (`cor:d-mod-2`, lines 746–756) -/

/-- **Corollary 4.1 (`cor:d-mod-2`, lines 746–756)**:
For a finite tree `T` of diameter `d = 3 * k + 2`, `lapCountLtOne T = ceilDivThree T.diam` holds
if and only if `T` is isomorphic to a caterpillar obtained from $P_{3k+3}$ by attaching pendant
leaves only at the vertices $\{v_1, v_4, \dots, v_{3k+1}\}$. -/
theorem lapCountLtOne_eq_ceilDivThree_diam_iff_mod_three_eq_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {k : ℕ} (hd : T.diam = 3 * k + 2) :
    lapCountLtOne T = ceilDivThree T.diam ↔
      ∃ mult : Fin (3 * k + 3) → ℕ,
        (∀ i : Fin (3 * k + 3), mult i ≠ 0 →
          i.val % 3 = 1 ∧ 1 ≤ i.val ∧ i.val + 1 ≤ 3 * k + 2) ∧
        Nonempty (T ≃g attachPendants (pathGraph (3 * k + 3)) mult) := by
  have huniq := (SimpleGraph.isUniqueMinDominatingSet_iff _ _).mp
    (isUniqueMinDominatingSet_pathGraph_three_mul_add_three k)
  constructor
  · intro heq
    rcases (lapCountLtOne_eq_ceilDivThree_diam_iff hT).mp heq with h1 | h2
    · rw [isClassOneExtremalTree_def] at h1
      obtain ⟨D, mult', hD, hsupp, ⟨e⟩⟩ := h1
      let φ : Fin (T.diam + 1) ≃ Fin (3 * k + 3) := finCongr (by omega)
      let hpathIso : pathGraph (T.diam + 1) ≃g pathGraph (3 * k + 3) :=
        { toEquiv := φ, map_rel_iff' := by intro i j; simp [pathGraph_adj, φ] }
      have hDmap_min : (pathGraph (3 * k + 3)).IsMinDominatingSet (D.map φ.toEmbedding) :=
        (hpathIso.isMinDominatingSet_map_iff D).mpr hD
      have hDmap_eq : D.map φ.toEmbedding = uniqueDomSetD2 k := huniq.2 _ hDmap_min
      let mult : Fin (3 * k + 3) → ℕ := fun i ↦ mult' (φ.symm i)
      refine ⟨mult, fun i hi ↦ ?_,
        ⟨e.trans (attachPendantsCongr hpathIso (fun x ↦ by simp [mult, hpathIso]))⟩⟩
      obtain ⟨hmem, hlo, hhi⟩ := hsupp (φ.symm i) hi
      have himem : i ∈ uniqueDomSetD2 k := by
        rw [← hDmap_eq, Finset.mem_map]
        exact ⟨φ.symm i, hmem, by simp [φ]⟩
      have hmod1 : i.val % 3 = 1 := (mem_uniqueDomSetD2 k i).mp himem
      have hval : (φ.symm i).val = i.val := rfl
      exact ⟨hmod1, by omega, by omega⟩
    · rw [isClassTwoExtremalTree_def] at h2
      obtain ⟨k', _, _, _, _, _, _, _, hd', _, _⟩ := h2
      omega
  · rintro ⟨mult, hsupp, ⟨e⟩⟩
    rw [Iso.lapCountLtOne_eq e, hd]
    refine lapCountLtOne_attachPendants_pathGraph_eq_ceilDivThree (d := 3 * k + 2) huniq.1 ?_
    intro i hi
    obtain ⟨hmod, hlo, hhi⟩ := hsupp i hi
    exact ⟨(mem_uniqueDomSetD2 k i).mpr hmod, hlo, hhi⟩

/-! ### 4. Corollary 4.2 (`cor:domination-equivalence`, lines 758–770) -/

/-- **Corollary 4.2 (`cor:domination-equivalence`, lines 758–770)**:
For every finite tree `T` of diameter `d`, `lapCountLtOne T = ceilDivThree T.diam` if and only if
`T.dominationNumber = ceilDivThree T.diam`. -/
theorem lapCountLtOne_eq_ceilDivThree_diam_iff_dominationNumber_eq {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    lapCountLtOne T = ceilDivThree T.diam ↔ T.dominationNumber = ceilDivThree T.diam := by
  constructor
  · intro heq
    rcases (lapCountLtOne_eq_ceilDivThree_diam_iff hT).mp heq with h1 | h2
    · exact dominationNumber_eq_ceilDivThree_of_isClassOneExtremalTree h1
    · exact dominationNumber_eq_ceilDivThree_of_isClassTwoExtremalTree h2
  · intro hdom
    have hlo := ceilDivThree_diam_le_lapCountLtOne hT
    have hhi := lapCountLtOne_le_dominationNumber T
    omega

end Papers.arxiv_2610_06899
