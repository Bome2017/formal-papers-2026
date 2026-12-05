module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Tomon, "Box-Delaunay graphs of
   large chromatic number", arXiv:2609.01439 (v1), https://arxiv.org/abs/2609.01439v1. Original
   paper copyright (c) 2026 István Tomon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_01439.AnalyticBounds
public import Papers.arxiv_2609_01439.BoxDelaunay
public import Papers.arxiv_2609_01439.MultiLevelHasse
public import Papers.arxiv_2609_01439.NoiseGadget

import PaperLib.Combinatorics.SimpleGraph.Kneser

/-!
# Box-Delaunay Graphs and Two-Dimensional Posets of Large Chromatic Number

Main probabilistic independence bound, dyadic existence theorem, and asymptotic constructions for
István Tomon, *Box-Delaunay graphs of large chromatic number* (`arXiv:2609.01439v1`), proved in
standard Lean axioms.

## Main declarations

- **Finite product sample spaces and multi-level independence bound**:
  - `SliceKey`, `LevelSubsetSample`, `PrefixSampleSpace`, `FullSampleSpace`,
    `prefixGadgetTable`, `samplePerm`: finite uniform probability spaces for the $k$-stage
    randomized permutation process $\pi_0, \dots, \pi_k$ on $\mathrm{Fin}(m^k)$.
  - `prob_isIndepSet_samplePerm_le`: for any $I \subseteq \mathrm{Fin}(m^k)$ ($k > 0$, $m > 0$),
    $\mathbb{P}[I \text{ independent in } \mathrm{Hasse}(\pi_k)] \le
      2^{-|I| k} (|I| m / m^k + 1)^{k m^k / m}$.
  - `exists_dyadic_permHasseGraph_indepNum_le`: for any positive even $k$ and $m = 2^{k / 2}$,
    there exists $\rho_0 \in \mathrm{Equiv.Perm}(\mathrm{Fin}(m^k))$ with
    $\alpha(\mathrm{Hasse}(\rho_0)) \le 6 (m^k / m)$.
- **Main theorems (`\label{thm:main}`, Abstract, and `\label{thm:main1}`)**:
  - `exists_permHasseGraph_indepNum_and_chromaticNumber`,
    `exists_permHasseGraph_indepNum_and_chromaticNumber_logb_two`,
    `exists_permHasseGraph_indepNum_and_chromaticNumber_exp`: for every $n \ge 1$, there exists
    $\pi \in \mathrm{Equiv.Perm}(\mathrm{Fin}\, n)$ whose Hasse diagram $G$ satisfies
    $\alpha(G) \le n \, 2^{-c \sqrt{\log n}}$ and $\chi(G) \ge 2^{c \sqrt{\log n}}$
    (with $c = \mathrm{boxDelaunayExpConst} = 1 / 20 > 0$).
  - `exists_twoDimensionalPoset_hasse_indepNum_and_chromaticNumber`: for every $n \ge 1$, there
    exists a finite two-dimensional poset $P$ of cardinality $n$ whose Hasse diagram $G$ satisfies
    $\alpha(G) \le n \, 2^{-c \sqrt{\log n}}$ and $\chi(G) \ge 2^{c \sqrt{\log n}}$.
  - `exists_boxDelaunayGraph_indepNum_and_chromaticNumber` and
    `exists_boxDelaunayGraphEucl_indepNum_and_chromaticNumber`: for every $n \ge 1$, there exists an
    $n$-element planar set (in $\mathbb{R} \times \mathbb{R}$ and in
    $\mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\, 2)$) whose box-Delaunay graph $G$
    satisfies $\alpha(G) \le n \, 2^{-c \sqrt{\log n}}$ and $\chi(G) \ge 2^{c \sqrt{\log n}}$.

## Source correspondence

Corresponds to `delaunay.tex`:
- Section 2, Lemma 4 (`delaunay.tex`, lines 237–259): `PrefixSampleSpace`, `FullSampleSpace`,
  `samplePerm`, and `prob_isIndepSet_samplePerm_le`.
- Section 2, union bound (`delaunay.tex`, lines 261–268):
  `exists_dyadic_permHasseGraph_indepNum_le`.
- Section 1, Theorem 2 (`\label{thm:main}`, lines 86–88) & Section 2, line 96:
  `exists_permHasseGraph_indepNum_and_chromaticNumber`,
  `exists_permHasseGraph_indepNum_and_chromaticNumber_logb_two`,
  `exists_permHasseGraph_indepNum_and_chromaticNumber_exp`.
- Abstract (`delaunay.tex`, lines 63–65):
  `exists_twoDimensionalPoset_hasse_indepNum_and_chromaticNumber`.
- Section 1, Theorem 1 (`\label{thm:main1}`, lines 74–76):
  `exists_boxDelaunayGraph_indepNum_and_chromaticNumber`,
  `exists_boxDelaunayGraphEucl_indepNum_and_chromaticNumber`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_01439

/-! ### 1. Finite Product Sample Spaces for the Multi-Level Process -/

/-- Index type `(a, s)` of level-`(r + 1)` slices. -/
abbrev SliceKey (k m : ℕ) (r : Fin k) : Type :=
  Fin (m ^ (k - (r.val + 1))) × Fin (m ^ r.val)

/-- Sample space of random gadget subsets `(A^{(r + 1)}_{a, s})` at a single level `r : Fin k`. -/
abbrev LevelSubsetSample (k m : ℕ) (r : Fin k) : Type :=
  SliceKey k m r → Finset (Fin m)

/-- Prefix sample space of random gadget subsets for the first `j` levels (`0 ≤ r < j`). -/
abbrev PrefixSampleSpace (k m j : ℕ) (hj : j ≤ k) : Type :=
  (r : Fin j) → LevelSubsetSample k m ⟨r.val, Nat.lt_of_lt_of_le r.isLt hj⟩

/-- Full sample space of random gadget subsets across all `k` levels. -/
abbrev FullSampleSpace (k m : ℕ) : Type :=
  PrefixSampleSpace k m k le_rfl

/-- Cardinality of `SliceKey k m r` equals `m ^ (k - 1)` whenever `0 < k`. -/
theorem card_sliceKey {k m : ℕ} (hk : 0 < k) (r : Fin k) :
    Fintype.card (SliceKey k m r) = m ^ (k - 1) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← pow_add]
  congr 1
  have hr : r.val < k := r.isLt
  omega

/-- Extend a prefix sample `ω : PrefixSampleSpace k m j hj` to a full `GadgetTable k m` using
`gadgetPerm` on levels `< j` and `1` on remaining levels. -/
def prefixGadgetTable (k m j : ℕ) (hj : j ≤ k) (ω : PrefixSampleSpace k m j hj) :
    GadgetTable k m :=
  fun r a s ↦ if hr : r.val < j then gadgetPerm (ω ⟨r.val, hr⟩ (a, s)) else 1

/-- The permutation `π_k(ω) : Equiv.Perm (Fin (m ^ k))` determined by a full sample
`ω : FullSampleSpace k m`. -/
noncomputable def samplePerm (k m : ℕ) (hm : 0 < m) (ω : FullSampleSpace k m) :
    Equiv.Perm (Fin (m ^ k)) :=
  finalMultiLevelPerm k m hm (prefixGadgetTable k m k le_rfl ω)

/-- Append one level of subset choices `g : LevelSubsetSample k m ⟨j, hj1⟩` to a prefix sample
`ω : PrefixSampleSpace k m j hj`. -/
def consPrefixSample {k m j : ℕ} {hj1 : j + 1 ≤ k}
    (ω : PrefixSampleSpace k m j (Nat.le_of_lt hj1))
    (g : LevelSubsetSample k m ⟨j, hj1⟩) :
    PrefixSampleSpace k m (j + 1) hj1 :=
  fun r ↦ if hr : r.val < j then ω ⟨r.val, hr⟩ else
    have heq : r.val = j := by have := r.isLt; omega
    cast (congrArg (LevelSubsetSample k m) (Fin.ext heq.symm)) g

/-- Canonical equivalence splitting `PrefixSampleSpace k m (j + 1) hj1` into the first `j` levels
and level `j`. -/
def prefixSampleSuccEquiv (k m j : ℕ) (hj1 : j + 1 ≤ k) :
    PrefixSampleSpace k m (j + 1) hj1 ≃
      PrefixSampleSpace k m j (Nat.le_of_lt hj1) × LevelSubsetSample k m ⟨j, hj1⟩ where
  toFun ω :=
    (fun r ↦ ω ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩, ω ⟨j, Nat.lt_succ_self j⟩)
  invFun p := consPrefixSample p.1 p.2
  left_inv ω := by
    funext r
    dsimp only [consPrefixSample]
    split_ifs with hr
    · rfl
    · have heq : r.val = j := by have := r.isLt; omega
      cases r with
      | mk rv hrv =>
        dsimp at heq
        subst heq
        rfl
  right_inv p := by
    rcases p with ⟨ω, g⟩
    ext r q
    · dsimp only [consPrefixSample]
      rw [dite_eq_left r.isLt]
    · dsimp only [consPrefixSample]
      rw [dite_eq_right (Nat.lt_irrefl j)]
      rfl

private lemma multiLevelFun_congr_gadgetTable {k m : ℕ} (hm : 0 < m)
    {β₁ β₂ : GadgetTable k m} {i : ℕ} (hi : i ≤ k)
    (hβ : ∀ r : Fin k, r.val < i → β₁ r = β₂ r) :
    multiLevelFun k m hm β₁ i hi = multiLevelFun k m hm β₂ i hi := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext x
    apply Fin.ext
    have hprev := congrArg Fin.val
      (congrFun (ih (Nat.le_of_lt hi) fun r hr ↦ hβ r (Nat.lt_succ_of_lt hr)) x)
    have hcur : β₁ ⟨i, hi⟩ = β₂ ⟨i, hi⟩ := hβ ⟨i, hi⟩ (Nat.lt_succ_self i)
    rw [multiLevelFun_succ_val, multiLevelFun_succ_val]
    simp only [hprev, hcur]

private lemma multiLevelFun_consPrefixSample {k m j : ℕ} (hm : 0 < m) {hj1 : j + 1 ≤ k}
    (ω : PrefixSampleSpace k m j (Nat.le_of_lt hj1))
    (g : LevelSubsetSample k m ⟨j, hj1⟩) :
    multiLevelFun k m hm (prefixGadgetTable k m (j + 1) hj1 (consPrefixSample ω g)) j
        (Nat.le_of_lt hj1) =
      multiLevelFun k m hm (prefixGadgetTable k m j (Nat.le_of_lt hj1) ω) j
        (Nat.le_of_lt hj1) := by
  refine multiLevelFun_congr_gadgetTable hm (Nat.le_of_lt hj1) fun r hr ↦ ?_
  funext a s
  simp only [prefixGadgetTable, consPrefixSample, dite_eq_left (Nat.lt_succ_of_lt hr),
    dite_eq_left hr]

private lemma levelSliceFinset_consPrefixSample {k m j : ℕ} (hm : 0 < m) {hj1 : j + 1 ≤ k}
    (ω : PrefixSampleSpace k m j (Nat.le_of_lt hj1))
    (g : LevelSubsetSample k m ⟨j, hj1⟩)
    (a : Fin (m ^ (k - (j + 1)))) (s : Fin (m ^ j)) :
    levelSliceFinset k m hm (prefixGadgetTable k m (j + 1) hj1 (consPrefixSample ω g))
        ⟨j, hj1⟩ a s =
      levelSliceFinset k m hm (prefixGadgetTable k m j (Nat.le_of_lt hj1) ω)
        ⟨j, hj1⟩ a s := by
  ext x
  simp only [mem_levelSliceFinset, multiLevelFun_consPrefixSample hm ω g]

private lemma slicePullback_consPrefixSample {k m j : ℕ} (hm : 0 < m) {hj1 : j + 1 ≤ k}
    (ω : PrefixSampleSpace k m j (Nat.le_of_lt hj1))
    (g : LevelSubsetSample k m ⟨j, hj1⟩)
    (a : Fin (m ^ (k - (j + 1)))) (s : Fin (m ^ j))
    (I : Finset (Fin (m ^ k))) :
    slicePullback k m hm (prefixGadgetTable k m (j + 1) hj1 (consPrefixSample ω g))
        ⟨j, hj1⟩ a s I =
      slicePullback k m hm (prefixGadgetTable k m j (Nat.le_of_lt hj1) ω)
        ⟨j, hj1⟩ a s I := by
  ext t
  simp only [mem_slicePullback]
  have h1 := ((levelSliceOrderIso k m hm
    (prefixGadgetTable k m (j + 1) hj1 (consPrefixSample ω g)) ⟨j, hj1⟩ a s).symm t).2
  have h2 := ((levelSliceOrderIso k m hm
    (prefixGadgetTable k m j (Nat.le_of_lt hj1) ω) ⟨j, hj1⟩ a s).symm t).2
  have h1' : ((levelSliceOrderIso k m hm
      (prefixGadgetTable k m (j + 1) hj1 (consPrefixSample ω g)) ⟨j, hj1⟩ a s).symm t).1 ∈
      levelSliceFinset k m hm (prefixGadgetTable k m j (Nat.le_of_lt hj1) ω) ⟨j, hj1⟩ a s := by
    rw [← levelSliceFinset_consPrefixSample hm ω g a s, mem_levelSliceFinset]
    exact h1
  have h2' : ((levelSliceOrderIso k m hm
      (prefixGadgetTable k m j (Nat.le_of_lt hj1) ω) ⟨j, hj1⟩ a s).symm t).1 ∈
      levelSliceFinset k m hm (prefixGadgetTable k m j (Nat.le_of_lt hj1) ω) ⟨j, hj1⟩ a s :=
    mem_levelSliceFinset.mpr h2
  have hmod1 : (((levelSliceOrderIso k m hm
      (prefixGadgetTable k m (j + 1) hj1 (consPrefixSample ω g)) ⟨j, hj1⟩ a s).symm t).1.val /
        m ^ j) % m = t.val :=
    congrArg Fin.val ((levelSliceOrderIso k m hm
      (prefixGadgetTable k m (j + 1) hj1 (consPrefixSample ω g)) ⟨j, hj1⟩ a s).apply_symm_apply t)
  have hmod2 : (((levelSliceOrderIso k m hm
      (prefixGadgetTable k m j (Nat.le_of_lt hj1) ω) ⟨j, hj1⟩ a s).symm t).1.val /
        m ^ j) % m = t.val :=
    congrArg Fin.val ((levelSliceOrderIso k m hm
      (prefixGadgetTable k m j (Nat.le_of_lt hj1) ω) ⟨j, hj1⟩ a s).apply_symm_apply t)
  have hinj := (levelSliceOrderIso k m hm
    (prefixGadgetTable k m j (Nat.le_of_lt hj1) ω) ⟨j, hj1⟩ a s).injective
  have heq_elem :
      ((levelSliceOrderIso k m hm
        (prefixGadgetTable k m (j + 1) hj1 (consPrefixSample ω g)) ⟨j, hj1⟩ a s).symm t).1 =
      ((levelSliceOrderIso k m hm
        (prefixGadgetTable k m j (Nat.le_of_lt hj1) ω) ⟨j, hj1⟩ a s).symm t).1 :=
    congrArg Subtype.val (hinj (Fin.ext (hmod1.trans hmod2.symm) :
      levelSliceOrderIso k m hm (prefixGadgetTable k m j (Nat.le_of_lt hj1) ω) ⟨j, hj1⟩ a s
        ⟨_, mem_levelSliceFinset.mp h1'⟩ =
      levelSliceOrderIso k m hm (prefixGadgetTable k m j (Nat.le_of_lt hj1) ω) ⟨j, hj1⟩ a s
        ⟨_, mem_levelSliceFinset.mp h2'⟩))
  rw [heq_elem]

private lemma slicePullback_consPrefixSample_lt {k m j : ℕ} (hm : 0 < m) {hj1 : j + 1 ≤ k}
    (ω : PrefixSampleSpace k m j (Nat.le_of_lt hj1))
    (g : LevelSubsetSample k m ⟨j, hj1⟩)
    (r : Fin j) (a : Fin (m ^ (k - (r.val + 1)))) (s : Fin (m ^ r.val))
    (I : Finset (Fin (m ^ k))) :
    slicePullback k m hm (prefixGadgetTable k m (j + 1) hj1 (consPrefixSample ω g))
        ⟨r.val, Nat.lt_trans r.isLt hj1⟩ a s I =
      slicePullback k m hm (prefixGadgetTable k m j (Nat.le_of_lt hj1) ω)
        ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_of_lt hj1)⟩ a s I := by
  ext t
  simp only [mem_slicePullback]
  have hrk : r.val < k := Nat.lt_trans r.isLt hj1
  have hfun : multiLevelFun k m hm (prefixGadgetTable k m (j + 1) hj1 (consPrefixSample ω g))
      r.val (Nat.le_of_lt hrk) =
    multiLevelFun k m hm (prefixGadgetTable k m j (Nat.le_of_lt hj1) ω)
      r.val (Nat.le_of_lt hrk) := by
    refine multiLevelFun_congr_gadgetTable hm _ fun q hq ↦ ?_
    funext a' s'
    have hq_lt : q.val < j := lt_trans hq r.isLt
    simp only [prefixGadgetTable, consPrefixSample, dite_eq_left (Nat.lt_succ_of_lt hq_lt),
      dite_eq_left hq_lt]
  have h1 := ((levelSliceOrderIso k m hm
    (prefixGadgetTable k m (j + 1) hj1 (consPrefixSample ω g)) ⟨r.val, hrk⟩ a s).symm t).2
  have h2 := ((levelSliceOrderIso k m hm
    (prefixGadgetTable k m j (Nat.le_of_lt hj1) ω) ⟨r.val, hrk⟩ a s).symm t).2
  have h1' : ((levelSliceOrderIso k m hm
      (prefixGadgetTable k m (j + 1) hj1 (consPrefixSample ω g))
      ⟨r.val, hrk⟩ a s).symm t).1 ∈
      levelSlice k m hm (prefixGadgetTable k m j (Nat.le_of_lt hj1) ω) ⟨r.val, hrk⟩ a s := by
    rcases h1 with ⟨h1a, h1b⟩
    refine ⟨h1a, ?_⟩
    simpa only [hfun] using h1b
  have hmod1 : (((levelSliceOrderIso k m hm
      (prefixGadgetTable k m (j + 1) hj1 (consPrefixSample ω g))
      ⟨r.val, hrk⟩ a s).symm t).1.val / m ^ r.val) % m = t.val :=
    congrArg Fin.val ((levelSliceOrderIso k m hm
      (prefixGadgetTable k m (j + 1) hj1 (consPrefixSample ω g))
      ⟨r.val, hrk⟩ a s).apply_symm_apply t)
  have hmod2 : (((levelSliceOrderIso k m hm
      (prefixGadgetTable k m j (Nat.le_of_lt hj1) ω)
      ⟨r.val, hrk⟩ a s).symm t).1.val / m ^ r.val) % m = t.val :=
    congrArg Fin.val ((levelSliceOrderIso k m hm
      (prefixGadgetTable k m j (Nat.le_of_lt hj1) ω)
      ⟨r.val, hrk⟩ a s).apply_symm_apply t)
  have hinj := (levelSliceOrderIso k m hm
    (prefixGadgetTable k m j (Nat.le_of_lt hj1) ω) ⟨r.val, hrk⟩ a s).injective
  have heq_elem :
      ((levelSliceOrderIso k m hm
        (prefixGadgetTable k m (j + 1) hj1 (consPrefixSample ω g))
        ⟨r.val, hrk⟩ a s).symm t).1 =
      ((levelSliceOrderIso k m hm
        (prefixGadgetTable k m j (Nat.le_of_lt hj1) ω)
        ⟨r.val, hrk⟩ a s).symm t).1 :=
    congrArg Subtype.val (hinj (Fin.ext (hmod1.trans hmod2.symm) :
      levelSliceOrderIso k m hm (prefixGadgetTable k m j (Nat.le_of_lt hj1) ω)
        ⟨r.val, hrk⟩ a s ⟨_, h1'⟩ =
      levelSliceOrderIso k m hm (prefixGadgetTable k m j (Nat.le_of_lt hj1) ω)
        ⟨r.val, hrk⟩ a s ⟨_, h2⟩))
  rw [heq_elem]

/-! ### 2. Level-by-Level Conditioning and Lemma 4 -/

/-- Event `PrefixGood` on `PrefixSampleSpace k m j hj`: for every level `r < j` and every
level-`(r + 1)` slice `(a, s)`, the pulled-back intersection `I ∩ K^{(r + 1)}_{a, s}` is an
independent set in the Hasse diagram of the level-`(r + 1)` noise gadget. -/
def PrefixGood (k m : ℕ) (hm : 0 < m) (I : Finset (Fin (m ^ k))) (j : ℕ) (hj : j ≤ k)
    (ω : PrefixSampleSpace k m j hj) : Prop :=
  ∀ (r : Fin j) (p : SliceKey k m ⟨r.val, Nat.lt_of_lt_of_le r.isLt hj⟩),
    (permHasseGraph (gadgetPerm (ω r p))).IsIndepSet
      (slicePullback k m hm (prefixGadgetTable k m j hj ω)
        ⟨r.val, Nat.lt_of_lt_of_le r.isLt hj⟩ p.1 p.2 I : Set (Fin m))

private noncomputable instance instDecidablePredPrefixGood (k m : ℕ) (hm : 0 < m)
    (I : Finset (Fin (m ^ k))) (j : ℕ) (hj : j ≤ k) :
    DecidablePred (PrefixGood k m hm I j hj) :=
  Classical.decPred _

private lemma prefixGood_consPrefixSample_iff {k m j : ℕ} (hm : 0 < m) {hj1 : j + 1 ≤ k}
    (I : Finset (Fin (m ^ k))) (ω : PrefixSampleSpace k m j (Nat.le_of_lt hj1))
    (g : LevelSubsetSample k m ⟨j, hj1⟩) :
    PrefixGood k m hm I (j + 1) hj1 (consPrefixSample ω g) ↔
      PrefixGood k m hm I j (Nat.le_of_lt hj1) ω ∧
        ∀ p : SliceKey k m ⟨j, hj1⟩,
          (permHasseGraph (gadgetPerm (g p))).IsIndepSet
            (slicePullback k m hm (prefixGadgetTable k m j (Nat.le_of_lt hj1) ω)
              ⟨j, hj1⟩ p.1 p.2 I : Set (Fin m)) := by
  refine ⟨fun h ↦ ⟨fun r p ↦ ?_, fun p ↦ ?_⟩, fun ⟨hprev, hcur⟩ r p ↦ ?_⟩
  · have hr := h ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ p
    dsimp only [consPrefixSample] at hr
    rw [dite_eq_left r.isLt, slicePullback_consPrefixSample_lt hm ω g r p.1 p.2 I] at hr
    exact hr
  · have hj := h ⟨j, Nat.lt_succ_self j⟩ p
    dsimp only [consPrefixSample] at hj
    rw [dite_eq_right (Nat.lt_irrefl j), slicePullback_consPrefixSample hm ω g p.1 p.2 I] at hj
    exact hj
  · by_cases hrj : r.val < j
    · have h1 := hprev ⟨r.val, hrj⟩ p
      dsimp only [consPrefixSample]
      rw [dite_eq_left hrj, slicePullback_consPrefixSample_lt hm ω g ⟨r.val, hrj⟩ p.1 p.2 I]
      exact h1
    · have heq : r.val = j := by have := r.isLt; omega
      cases r with
      | mk rv hrv =>
        dsimp at heq
        subst heq
        dsimp only [consPrefixSample]
        rw [dite_eq_right (Nat.lt_irrefl rv), slicePullback_consPrefixSample hm ω g p.1 p.2 I]
        exact hcur p

private lemma uniformProb_levelStep_le {k m j : ℕ} (hk : 0 < k) (hm : 0 < m)
    {hj1 : j + 1 ≤ k} (I : Finset (Fin (m ^ k)))
    (ω : PrefixSampleSpace k m j (Nat.le_of_lt hj1)) :
    uniformProb (fun g : LevelSubsetSample k m ⟨j, hj1⟩ ↦
      ∀ p : SliceKey k m ⟨j, hj1⟩,
        (permHasseGraph (gadgetPerm (g p))).IsIndepSet
          (slicePullback k m hm (prefixGadgetTable k m j (Nat.le_of_lt hj1) ω)
            ⟨j, hj1⟩ p.1 p.2 I : Set (Fin m))) ≤
      (2 : ℝ) ^ (-(I.card : ℝ)) *
        (((I.card : ℝ) * (m : ℝ)) / ((m ^ k : ℕ) : ℝ) + 1) ^
          (((m ^ k : ℕ) : ℝ) / (m : ℝ)) := by
  classical
  let β := prefixGadgetTable k m j (Nat.le_of_lt hj1) ω
  let idx : Fin k := ⟨j, hj1⟩
  let Q : SliceKey k m idx → Finset (Fin m) → Prop := fun p A ↦
    (permHasseGraph (gadgetPerm A)).IsIndepSet (slicePullback k m hm β idx p.1 p.2 I : Set (Fin m))
  have hfilter_eq :
      (Finset.univ.filter fun g : LevelSubsetSample k m idx ↦ ∀ p, Q p (g p)) =
        Fintype.piFinset fun p ↦ Finset.univ.filter (Q p) := by
    ext g
    simp [Fintype.mem_piFinset]
  have hcard_prod :
      ((Finset.univ.filter fun g : LevelSubsetSample k m idx ↦ ∀ p, Q p (g p)).card : ℝ) /
        (Fintype.card (LevelSubsetSample k m idx) : ℝ) =
      ∏ p : SliceKey k m idx, uniformProb (Q p) := by
    rw [hfilter_eq, Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod,
      ← Finset.prod_div_distrib]
    rfl
  rw [uniformProb_def, hcard_prod]
  have hprob_each : ∀ p : SliceKey k m idx,
      uniformProb (Q p) =
        (((I ∩ levelSliceFinset k m hm β idx p.1 p.2).card : ℝ) + 1) *
          (2 : ℝ) ^ (-((I ∩ levelSliceFinset k m hm β idx p.1 p.2).card : ℝ)) := fun p ↦ by
    rw [prob_isIndepSet_permHasseGraph_gadgetPerm, card_slicePullback k m hm β idx p.1 p.2 I]
  simp_rw [hprob_each, Finset.prod_mul_distrib]
  have hdisj : ((Finset.univ : Finset (SliceKey k m idx)) : Set (SliceKey k m idx)).PairwiseDisjoint
      (fun p ↦ levelSliceFinset k m hm β idx p.1 p.2) := by
    simpa only [Finset.coe_univ] using pairwiseDisjoint_levelSliceFinset k m hm β idx
  have hcov : (I : Set (Fin (m ^ k))) ⊆
      ⋃ p ∈ (Finset.univ : Finset (SliceKey k m idx)),
        (levelSliceFinset k m hm β idx p.1 p.2 : Set (Fin (m ^ k))) := by
    intro x _
    have hx := biUnion_levelSliceFinset k m hm β idx ▸ Finset.mem_univ x
    rcases Finset.mem_biUnion.mp hx with ⟨p, hp, hxp⟩
    exact Set.mem_biUnion hp hxp
  have hsum_nat :
      ∑ p : SliceKey k m idx, (I ∩ levelSliceFinset k m hm β idx p.1 p.2).card = I.card := by
    have hbi : (Finset.univ : Finset (SliceKey k m idx)).biUnion
        (fun p ↦ I ∩ levelSliceFinset k m hm β idx p.1 p.2) = I := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      refine ⟨fun ⟨_, hxI, _⟩ ↦ hxI, fun hxI ↦ ?_⟩
      have hx := biUnion_levelSliceFinset k m hm β idx ▸ Finset.mem_univ x
      rcases Finset.mem_biUnion.mp hx with ⟨p, _, hxp⟩
      exact ⟨p, hxI, hxp⟩
    rw [← Finset.card_biUnion (hdisj.mono fun _ ↦ Finset.inter_subset_right), hbi]
  have hpow_prod :
      ∏ p : SliceKey k m idx,
        (2 : ℝ) ^ (-((I ∩ levelSliceFinset k m hm β idx p.1 p.2).card : ℝ)) =
      (2 : ℝ) ^ (-(I.card : ℝ)) := by
    rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    rw [Finset.sum_neg_distrib]
    congr 1
    exact_mod_cast hsum_nat
  have hS_ne : (Finset.univ : Finset (SliceKey k m idx)).Nonempty :=
    ⟨(⟨0, pow_pos hm _⟩, ⟨0, pow_pos hm _⟩), Finset.mem_univ _⟩
  have hamgm := prod_card_inter_add_one_le Finset.univ hS_ne
    (fun p : SliceKey k m idx ↦ levelSliceFinset k m hm β idx p.1 p.2) I hdisj hcov
  have hS_card : (Finset.univ : Finset (SliceKey k m idx)).card = m ^ (k - 1) := by
    rw [Finset.card_univ, card_sliceKey hk idx]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hpow_eq : ((m ^ k : ℕ) : ℝ) = ((m ^ (k - 1) : ℕ) : ℝ) * (m : ℝ) := by
    have hnat : m ^ k = m ^ (k - 1) * m := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    exact_mod_cast hnat
  have hcard_div : ((m ^ (k - 1) : ℕ) : ℝ) = ((m ^ k : ℕ) : ℝ) / (m : ℝ) := by
    rw [hpow_eq, mul_div_cancel_right₀ _ hm_ne]
  have hbase_eq :
      (I.card : ℝ) / ((m ^ (k - 1) : ℕ) : ℝ) + 1 =
        ((I.card : ℝ) * (m : ℝ)) / ((m ^ k : ℕ) : ℝ) + 1 := by
    rw [hpow_eq]
    field_simp
  rw [hS_card, hbase_eq] at hamgm
  have hpow_rpow :
      (((I.card : ℝ) * (m : ℝ)) / ((m ^ k : ℕ) : ℝ) + 1) ^ (m ^ (k - 1)) =
        (((I.card : ℝ) * (m : ℝ)) / ((m ^ k : ℕ) : ℝ) + 1) ^
          (((m ^ k : ℕ) : ℝ) / (m : ℝ)) := by
    rw [← Real.rpow_natCast, hcard_div]
  rw [hpow_prod, mul_comm]
  exact mul_le_mul_of_nonneg_left (hamgm.trans_eq hpow_rpow)
    (Real.rpow_nonneg (by norm_num) _)

private lemma uniformProb_prefixGood_succ_le {k m j : ℕ} (hk : 0 < k) (hm : 0 < m)
    {hj1 : j + 1 ≤ k} (I : Finset (Fin (m ^ k))) :
    uniformProb (PrefixGood k m hm I (j + 1) hj1) ≤
      uniformProb (PrefixGood k m hm I j (Nat.le_of_lt hj1)) *
        ((2 : ℝ) ^ (-(I.card : ℝ)) *
          (((I.card : ℝ) * (m : ℝ)) / ((m ^ k : ℕ) : ℝ) + 1) ^
            (((m ^ k : ℕ) : ℝ) / (m : ℝ))) := by
  classical
  let e := prefixSampleSuccEquiv k m j hj1
  let P₁ := PrefixGood k m hm I j (Nat.le_of_lt hj1)
  let Q : PrefixSampleSpace k m j (Nat.le_of_lt hj1) →
      LevelSubsetSample k m ⟨j, hj1⟩ → Prop := fun ω g ↦
    ∀ p : SliceKey k m ⟨j, hj1⟩,
      (permHasseGraph (gadgetPerm (g p))).IsIndepSet
        (slicePullback k m hm (prefixGadgetTable k m j (Nat.le_of_lt hj1) ω)
          ⟨j, hj1⟩ p.1 p.2 I : Set (Fin m))
  have hcard_bij :
      (Finset.univ.filter (PrefixGood k m hm I (j + 1) hj1)).card =
        ((Finset.univ.filter P₁).sigma fun ω ↦ Finset.univ.filter (Q ω)).card := by
    refine Finset.card_bij
      (fun ω _ ↦ ⟨(e ω).1, (e ω).2⟩)
      (fun ω hω ↦ ?_)
      (fun ω₁ _ ω₂ _ heq ↦ e.injective (Prod.ext (congrArg Sigma.fst heq)
        (by
          have hsnd := congrArg Sigma.snd heq
          simpa using hsnd)))
      (fun p hp ↦ ?_)
    · have hgood := (Finset.mem_filter.mp hω).2
      have hωeq : consPrefixSample (e ω).1 (e ω).2 = ω := e.symm_apply_apply ω
      rw [← hωeq, prefixGood_consPrefixSample_iff hm I] at hgood
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood.2⟩⟩
    · rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
      have happ : e (e.symm (p.1, p.2)) = (p.1, p.2) := e.apply_symm_apply (p.1, p.2)
      refine ⟨e.symm (p.1, p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · exact (prefixGood_consPrefixSample_iff hm I p.1 p.2).mpr
          ⟨(Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2⟩
      · exact Sigma.ext (congrArg Prod.fst happ) (heq_of_eq (congrArg Prod.snd happ))
  rw [uniformProb_def, hcard_bij, Finset.card_sigma,
    Fintype.card_congr e, Fintype.card_prod, Nat.cast_sum, Nat.cast_mul, Finset.sum_div]
  let c : ℝ := (2 : ℝ) ^ (-(I.card : ℝ)) *
    (((I.card : ℝ) * (m : ℝ)) / ((m ^ k : ℕ) : ℝ) + 1) ^ (((m ^ k : ℕ) : ℝ) / (m : ℝ))
  have hterm : ∀ ω ∈ Finset.univ.filter P₁,
      ((Finset.univ.filter (Q ω)).card : ℝ) /
        ((Fintype.card (PrefixSampleSpace k m j (Nat.le_of_lt hj1)) : ℝ) *
          (Fintype.card (LevelSubsetSample k m ⟨j, hj1⟩) : ℝ)) ≤
      c / (Fintype.card (PrefixSampleSpace k m j (Nat.le_of_lt hj1)) : ℝ) := fun ω _ ↦ by
    have hstep := uniformProb_levelStep_le hk hm (hj1 := hj1) I ω
    rw [uniformProb_def] at hstep
    rw [mul_comm, ← div_div]
    exact div_le_div_of_nonneg_right hstep (Nat.cast_nonneg _)
  calc
    ∑ ω ∈ Finset.univ.filter P₁,
        ((Finset.univ.filter (Q ω)).card : ℝ) /
          ((Fintype.card (PrefixSampleSpace k m j (Nat.le_of_lt hj1)) : ℝ) *
            (Fintype.card (LevelSubsetSample k m ⟨j, hj1⟩) : ℝ))
      ≤ ∑ _ω ∈ Finset.univ.filter P₁,
          c / (Fintype.card (PrefixSampleSpace k m j (Nat.le_of_lt hj1)) : ℝ) :=
        Finset.sum_le_sum hterm
    _ = uniformProb P₁ * c := by
        rw [Finset.sum_const, nsmul_eq_mul, uniformProb_def]
        ring

private lemma uniformProb_prefixGood_le {k m j : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hj : j ≤ k) (I : Finset (Fin (m ^ k))) :
    uniformProb (PrefixGood k m hm I j hj) ≤
      (2 : ℝ) ^ (-((I.card * j : ℕ) : ℝ)) *
        (((I.card : ℝ) * (m : ℝ)) / ((m ^ k : ℕ) : ℝ) + 1) ^
          ((j : ℝ) * ((m ^ k : ℕ) : ℝ) / (m : ℝ)) := by
  classical
  induction j with
  | zero =>
    have hfilter : Finset.univ.filter (PrefixGood k m hm I 0 hj) = Finset.univ :=
      Finset.filter_true_of_mem fun _ _ r ↦ Fin.elim0 r
    have hpos : (Fintype.card (PrefixSampleSpace k m 0 hj) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [uniformProb_def, hfilter, Finset.card_univ, div_self hpos]
    simp
  | succ j ih =>
    have hstep := uniformProb_prefixGood_succ_le hk hm (hj1 := hj) I
    have hih := ih (Nat.le_of_lt hj)
    let f1 : ℝ := (2 : ℝ) ^ (-((I.card * j : ℕ) : ℝ)) *
      (((I.card : ℝ) * (m : ℝ)) / ((m ^ k : ℕ) : ℝ) + 1) ^
        ((j : ℝ) * ((m ^ k : ℕ) : ℝ) / (m : ℝ))
    let f2 : ℝ := (2 : ℝ) ^ (-(I.card : ℝ)) *
      (((I.card : ℝ) * (m : ℝ)) / ((m ^ k : ℕ) : ℝ) + 1) ^ (((m ^ k : ℕ) : ℝ) / (m : ℝ))
    have hf2_nonneg : 0 ≤ f2 := by
      dsimp only [f2]
      exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg (by positivity) _)
    refine hstep.trans ((mul_le_mul_of_nonneg_right hih hf2_nonneg).trans_eq ?_)
    dsimp only [f1, f2]
    have hbase_nonneg : 0 ≤ ((I.card : ℝ) * (m : ℝ)) / ((m ^ k : ℕ) : ℝ) + 1 := by positivity
    calc
      (2 : ℝ) ^ (-((I.card * j : ℕ) : ℝ)) *
          (((I.card : ℝ) * (m : ℝ)) / ((m ^ k : ℕ) : ℝ) + 1) ^
            ((j : ℝ) * ((m ^ k : ℕ) : ℝ) / (m : ℝ)) *
          ((2 : ℝ) ^ (-(I.card : ℝ)) *
            (((I.card : ℝ) * (m : ℝ)) / ((m ^ k : ℕ) : ℝ) + 1) ^
              (((m ^ k : ℕ) : ℝ) / (m : ℝ)))
        = ((2 : ℝ) ^ (-((I.card * j : ℕ) : ℝ)) * (2 : ℝ) ^ (-(I.card : ℝ))) *
            ((((I.card : ℝ) * (m : ℝ)) / ((m ^ k : ℕ) : ℝ) + 1) ^
              ((j : ℝ) * ((m ^ k : ℕ) : ℝ) / (m : ℝ)) *
              (((I.card : ℝ) * (m : ℝ)) / ((m ^ k : ℕ) : ℝ) + 1) ^
                (((m ^ k : ℕ) : ℝ) / (m : ℝ))) := by ring
      _ = (2 : ℝ) ^ (-((I.card * (j + 1) : ℕ) : ℝ)) *
            (((I.card : ℝ) * (m : ℝ)) / ((m ^ k : ℕ) : ℝ) + 1) ^
              (((j + 1 : ℕ) : ℝ) * ((m ^ k : ℕ) : ℝ) / (m : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add_of_nonneg hbase_nonneg (by positivity) (by positivity)]
          congr 1
          · congr 1
            push_cast
            ring
          · congr 1
            push_cast
            ring

/-- **Multi-level slice independence bound**: for `k > 0`, `m > 0`, and any subset
`I : Finset (Fin (m ^ k))`, the uniform probability that `I` is an independent set in
`permHasseGraph (samplePerm k m hm ω)` is at most
`2 ^ (-(|I| * k)) * (|I| * m / m ^ k + 1) ^ (k * m ^ k / m)`. -/
theorem prob_isIndepSet_samplePerm_le {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (I : Finset (Fin (m ^ k))) :
    uniformProb (fun ω : FullSampleSpace k m ↦
      (permHasseGraph (samplePerm k m hm ω)).IsIndepSet (I : Set (Fin (m ^ k)))) ≤
      (2 : ℝ) ^ (-((I.card * k : ℕ) : ℝ)) *
        (((I.card : ℝ) * (m : ℝ)) / ((m ^ k : ℕ) : ℝ) + 1) ^
          ((k : ℝ) * ((m ^ k : ℕ) : ℝ) / (m : ℝ)) := by
  classical
  have hmono :
      uniformProb (fun ω : FullSampleSpace k m ↦
        (permHasseGraph (samplePerm k m hm ω)).IsIndepSet (I : Set (Fin (m ^ k)))) ≤
      uniformProb (PrefixGood k m hm I k le_rfl) := by
    refine uniformProb_mono fun ω hI r p ↦ ?_
    have hpull := isIndepSet_slicePullback k m hm (prefixGadgetTable k m k le_rfl ω) r p.1 p.2 hI
    have htab : prefixGadgetTable k m k le_rfl ω r p.1 p.2 = gadgetPerm (ω r p) := by
      simp [prefixGadgetTable]
    rwa [htab] at hpull
  exact hmono.trans (uniformProb_prefixGood_le hk hm le_rfl I)

/-! ### 3. Union Bound and Existence of Dyadic Permutations -/

/-- For every positive even integer `k` with `m = 2 ^ (k / 2)` and `n = m ^ k`, there exists a
permutation `ρ₀ : Equiv.Perm (Fin n)` whose Hasse diagram has independence number at most
`6 * (n / m)`. -/
theorem exists_dyadic_permHasseGraph_indepNum_le {k : ℕ} (hk_pos : 0 < k) (hk_even : Even k) :
    ∃ ρ₀ : Equiv.Perm (Fin ((2 ^ (k / 2)) ^ k)),
      (permHasseGraph ρ₀).indepNum ≤ 6 * ((2 ^ (k / 2)) ^ k / 2 ^ (k / 2)) := by
  classical
  set m : ℕ := 2 ^ (k / 2)
  set n : ℕ := m ^ k
  set t : ℕ := 6 * (n / m)
  have hm_pos : 0 < m := by positivity
  have hn_pos : 0 < n := by positivity
  by_cases htn : n < t
  · refine ⟨1, ?_⟩
    obtain ⟨J, _, hJ⟩ := (permHasseGraph (1 : Equiv.Perm (Fin n))).exists_isNIndepSet_indepNum
    rw [← hJ]
    exact ((Finset.card_le_univ J).trans_eq (Fintype.card_fin n)).trans htn.le
  · push Not at htn
    have hm_dvd_n : m ∣ n := by
      have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
      dsimp only [n]
      rw [hk_eq, pow_succ]
      exact dvd_mul_left m _
    have htm_eq : t * m = 6 * n := by
      dsimp only [t]
      calc
        6 * (n / m) * m = 6 * (n / m * m) := by ring
        _ = 6 * n := by rw [Nat.div_mul_cancel hm_dvd_n]
    have h6n_le : 6 * (n : ℝ) ≤ (t : ℝ) * (m : ℝ) := by
      have hcast : ((t * m : ℕ) : ℝ) = ((6 * n : ℕ) : ℝ) := by exact_mod_cast htm_eq
      push_cast at hcast
      linarith
    have ht_div : 6 * (n : ℝ) / (m : ℝ) ≤ (t : ℝ) :=
      (div_le_iff₀ (Nat.cast_pos.mpr hm_pos)).mpr h6n_le
    let S : Finset (Finset (Fin n)) := Finset.powersetCard t Finset.univ
    have himp : ∀ ω : FullSampleSpace k m,
        t ≤ (permHasseGraph (samplePerm k m hm_pos ω)).indepNum →
          ∃ I ∈ S, (permHasseGraph (samplePerm k m hm_pos ω)).IsIndepSet (I : Set (Fin n)) := by
      intro ω hle
      obtain ⟨J, hJ_ind, hJ_card⟩ :=
        (permHasseGraph (samplePerm k m hm_pos ω)).exists_isNIndepSet_indepNum
      obtain ⟨I, hIJ, hI_card⟩ := Finset.exists_subset_card_eq (hJ_card.symm ▸ hle)
      exact ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI_card⟩,
        hJ_ind.mono (Finset.coe_subset.mpr hIJ)⟩
    have hunion :
        uniformProb (fun ω : FullSampleSpace k m ↦
          t ≤ (permHasseGraph (samplePerm k m hm_pos ω)).indepNum) ≤
        ∑ I ∈ S, uniformProb (fun ω : FullSampleSpace k m ↦
          (permHasseGraph (samplePerm k m hm_pos ω)).IsIndepSet (I : Set (Fin n))) :=
      (uniformProb_mono himp).trans (uniformProb_biUnion_le S _)
    have heach : ∀ I ∈ S,
        uniformProb (fun ω : FullSampleSpace k m ↦
          (permHasseGraph (samplePerm k m hm_pos ω)).IsIndepSet (I : Set (Fin n))) ≤
        (2 : ℝ) ^ (-((k * t : ℕ) : ℝ) / 2) := fun I hIS ↦ by
      have hI_card : I.card = t := (Finset.mem_powersetCard.mp hIS).2
      have h1 := prob_isIndepSet_samplePerm_le hk_pos hm_pos I
      rw [hI_card] at h1
      exact h1.trans (two_rpow_neg_mul_add_one_rpow_le hm_pos hn_pos h6n_le)
    have hsum_le :
        uniformProb (fun ω : FullSampleSpace k m ↦
          t ≤ (permHasseGraph (samplePerm k m hm_pos ω)).indepNum) ≤
        (n.choose t : ℝ) * (2 : ℝ) ^ (-((k * t : ℕ) : ℝ) / 2) := by
      refine hunion.trans ((Finset.sum_le_sum heach).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hlt_pow :
        uniformProb (fun ω : FullSampleSpace k m ↦
          t ≤ (permHasseGraph (samplePerm k m hm_pos ω)).indepNum) <
        (2 : ℝ) ^ (-(t : ℝ)) :=
      hsum_le.trans_lt (choose_mul_two_rpow_neg_half_lt hk_pos hk_even ht_div)
    have hpow_le_one : (2 : ℝ) ^ (-(t : ℝ)) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (neg_nonpos.mpr (Nat.cast_nonneg t))
      simpa using h
    obtain ⟨ω, hω⟩ := exists_of_uniformProb_lt_one (hlt_pow.trans_le hpow_le_one)
    push Not at hω
    exact ⟨samplePerm k m hm_pos ω, by omega⟩

/-! ### 4. Main Theorems: Permutation Hasse Diagrams, 2D Posets, and Box-Delaunay Graphs -/

/-- **Main Theorem (Permutation Hasse Diagram, `arXiv:2609.01439v1`)**: for every positive integer
`n`, there exists a permutation `π : Equiv.Perm (Fin n)` whose Hasse diagram `G = permHasseGraph π`
satisfies `α(G) ≤ n * 2 ^ (-c * √(log n))` and `χ(G) ≥ 2 ^ (c * √(log n))`, where
`c = boxDelaunayExpConst = 1 / 20 > 0`. -/
theorem exists_permHasseGraph_indepNum_and_chromaticNumber {n : ℕ} (hn : 0 < n) :
    ∃ π : Equiv.Perm (Fin n),
      ((permHasseGraph π).indepNum : ℝ) ≤
        (n : ℝ) * (2 : ℝ) ^ (-boxDelaunayExpConst * Real.sqrt (Real.log (n : ℝ))) ∧
      (2 : ℝ) ^ (boxDelaunayExpConst * Real.sqrt (Real.log (n : ℝ))) ≤
        ((permHasseGraph π).chromaticNumber.toNat : ℝ) := by
  have hindep_only : ∃ π : Equiv.Perm (Fin n),
      ((permHasseGraph π).indepNum : ℝ) ≤
        (n : ℝ) * (2 : ℝ) ^ (-boxDelaunayExpConst * Real.sqrt (Real.log (n : ℝ))) := by
    by_cases hn1 : n = 1
    · subst hn1
      refine ⟨1, ?_⟩
      rw [permHasseGraph_one, indepNum_pathGraph]
      simpa only [Nat.reduceAdd, Nat.div_self zero_lt_two, Nat.cast_one] using
        boxDelaunay_bound_one.1
    · by_cases hn50 : n < 2 ^ 50
      · refine ⟨1, ?_⟩
        rw [permHasseGraph_one, indepNum_pathGraph]
        exact boxDelaunay_bound_small (by omega) hn50
      · push Not at hn50
        obtain ⟨k, hk_pos, hk_even, _, hbound⟩ := exists_even_dyadic_boxDelaunay_bound hn50
        obtain ⟨ρ₀, hρ₀⟩ := exists_dyadic_permHasseGraph_indepNum_le hk_pos hk_even
        let n₀ : ℕ := (2 ^ (k / 2)) ^ k
        have hn₀_pos : 0 < n₀ := by positivity
        let π := directSumTrunc hn₀_pos ρ₀ n
        refine ⟨π, ?_⟩
        have htrunc := indepNum_permHasseGraph_directSumTrunc_le hn₀_pos ρ₀ n
        have hmul : (permHasseGraph π).indepNum ≤
            ((n + n₀ - 1) / n₀) * (6 * (n₀ / 2 ^ (k / 2))) :=
          htrunc.trans (Nat.mul_le_mul_left _ hρ₀)
        have hcast : ((permHasseGraph π).indepNum : ℝ) ≤
            ((((n + n₀ - 1) / n₀) * (6 * (n₀ / 2 ^ (k / 2))) : ℕ) : ℝ) := by
          exact_mod_cast hmul
        rw [Nat.cast_mul] at hcast
        exact hcast.trans hbound
  obtain ⟨π, hα⟩ := hindep_only
  have hα' : ((permHasseGraph π).indepNum : ℝ) ≤
      (n : ℝ) * (2 : ℝ) ^ (-(boxDelaunayExpConst * Real.sqrt (Real.log (n : ℝ)))) := by
    simpa only [neg_mul] using hα
  exact ⟨π, hα, two_rpow_le_of_mul_le hn
    (le_indepNum_mul_toNat_chromaticNumber_permHasseGraph π) hα'⟩

/-- Base-2 logarithm variant of `exists_permHasseGraph_indepNum_and_chromaticNumber`:
`α(G) ≤ n * 2 ^ (-c' * √(logb 2 n))` and `χ(G) ≥ 2 ^ (c' * √(logb 2 n))` with
`c' = boxDelaunayExpConst * √(log 2) > 0`. -/
theorem exists_permHasseGraph_indepNum_and_chromaticNumber_logb_two {n : ℕ} (hn : 0 < n) :
    ∃ π : Equiv.Perm (Fin n),
      ((permHasseGraph π).indepNum : ℝ) ≤
        (n : ℝ) * (2 : ℝ) ^
          (-(boxDelaunayExpConst * Real.sqrt (Real.log 2)) * Real.sqrt (Real.logb 2 (n : ℝ))) ∧
      (2 : ℝ) ^
          ((boxDelaunayExpConst * Real.sqrt (Real.log 2)) * Real.sqrt (Real.logb 2 (n : ℝ))) ≤
        ((permHasseGraph π).chromaticNumber.toNat : ℝ) := by
  obtain ⟨π, hα, hχ⟩ := exists_permHasseGraph_indepNum_and_chromaticNumber hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt := sqrt_log_eq_mul_sqrt_logb_two hn1
  have hexp1 : -boxDelaunayExpConst * Real.sqrt (Real.log (n : ℝ)) =
      -(boxDelaunayExpConst * Real.sqrt (Real.log 2)) * Real.sqrt (Real.logb 2 (n : ℝ)) := by
    rw [hsqrt]
    ring
  have hexp2 : boxDelaunayExpConst * Real.sqrt (Real.log (n : ℝ)) =
      (boxDelaunayExpConst * Real.sqrt (Real.log 2)) * Real.sqrt (Real.logb 2 (n : ℝ)) := by
    rw [hsqrt]
    ring
  exact ⟨π, hexp1 ▸ hα, hexp2 ▸ hχ⟩

/-- Natural-exponential variant matching the abstract:
`α(G) ≤ n * exp(-c' * √(log n))` and `χ(G) ≥ exp(c' * √(log n))` with
`c' = boxDelaunayExpConst * log 2 > 0`. -/
theorem exists_permHasseGraph_indepNum_and_chromaticNumber_exp {n : ℕ} (hn : 0 < n) :
    ∃ π : Equiv.Perm (Fin n),
      ((permHasseGraph π).indepNum : ℝ) ≤
        (n : ℝ) * Real.exp (-(boxDelaunayExpConst * Real.log 2) * Real.sqrt (Real.log (n : ℝ))) ∧
      Real.exp ((boxDelaunayExpConst * Real.log 2) * Real.sqrt (Real.log (n : ℝ))) ≤
        ((permHasseGraph π).chromaticNumber.toNat : ℝ) := by
  obtain ⟨π, hα, hχ⟩ := exists_permHasseGraph_indepNum_and_chromaticNumber hn
  have hrpow1 :
      (2 : ℝ) ^ (-boxDelaunayExpConst * Real.sqrt (Real.log (n : ℝ))) =
        Real.exp (-(boxDelaunayExpConst * Real.log 2) * Real.sqrt (Real.log (n : ℝ))) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hrpow2 :
      (2 : ℝ) ^ (boxDelaunayExpConst * Real.sqrt (Real.log (n : ℝ))) =
        Real.exp ((boxDelaunayExpConst * Real.log 2) * Real.sqrt (Real.log (n : ℝ))) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  exact ⟨π, hrpow1 ▸ hα, hrpow2 ▸ hχ⟩

/-- **Two-Dimensional Poset Theorem**: for every positive integer `n`, there exists a finite
two-dimensional poset `P` of cardinality `n` whose Hasse diagram `G = SimpleGraph.hasse P`
satisfies `α(G) ≤ n * 2 ^ (-c * √(log n))` and `χ(G) ≥ 2 ^ (c * √(log n))`. -/
theorem exists_twoDimensionalPoset_hasse_indepNum_and_chromaticNumber {n : ℕ} (hn : 0 < n) :
    ∃ (P : Type) (_ : PartialOrder P) (_ : Fintype P),
      Fintype.card P = n ∧ IsTwoDimensionalPoset P ∧
      ((SimpleGraph.hasse P).indepNum : ℝ) ≤
        (n : ℝ) * (2 : ℝ) ^ (-boxDelaunayExpConst * Real.sqrt (Real.log (n : ℝ))) ∧
      (2 : ℝ) ^ (boxDelaunayExpConst * Real.sqrt (Real.log (n : ℝ))) ≤
        ((SimpleGraph.hasse P).chromaticNumber.toNat : ℝ) := by
  obtain ⟨π, hα, hχ⟩ := exists_permHasseGraph_indepNum_and_chromaticNumber hn
  have hcard : Fintype.card (DominancePoset π) = n := by
    rw [Fintype.card_congr DominancePoset.toFin, Fintype.card_fin]
  refine ⟨DominancePoset π, inferInstance, inferInstance, hcard,
    isTwoDimensionalPoset_dominancePoset π, ?_, ?_⟩
  · have hα_eq : (SimpleGraph.hasse (DominancePoset π)).indepNum = (permHasseGraph π).indepNum :=
      SimpleGraph.indepNum_eq_of_iso (permHasseGraphIsoDominance π).symm
    rwa [hα_eq]
  · have hχ_eq : (SimpleGraph.hasse (DominancePoset π)).chromaticNumber =
        (permHasseGraph π).chromaticNumber :=
      le_antisymm
        (SimpleGraph.chromaticNumber_mono_of_hom (permHasseGraphIsoDominance π).symm.toHom)
        (SimpleGraph.chromaticNumber_mono_of_hom (permHasseGraphIsoDominance π).toHom)
    rwa [hχ_eq]

/-- **Main Box-Delaunay Theorem (`ℝ × ℝ`)**: for every positive integer `n`, there exists an
`n`-element planar set `P : Finset (ℝ × ℝ)` whose box-Delaunay graph `G = boxDelaunayGraph P`
satisfies `α(G) ≤ n * 2 ^ (-c * √(log n))` and `χ(G) ≥ 2 ^ (c * √(log n))`. -/
theorem exists_boxDelaunayGraph_indepNum_and_chromaticNumber {n : ℕ} (hn : 0 < n) :
    ∃ P : Finset (ℝ × ℝ), P.card = n ∧
      ((boxDelaunayGraph P).indepNum : ℝ) ≤
        (n : ℝ) * (2 : ℝ) ^ (-boxDelaunayExpConst * Real.sqrt (Real.log (n : ℝ))) ∧
      (2 : ℝ) ^ (boxDelaunayExpConst * Real.sqrt (Real.log (n : ℝ))) ≤
        ((boxDelaunayGraph P).chromaticNumber.toNat : ℝ) := by
  obtain ⟨π, hα, hχ⟩ := exists_permHasseGraph_indepNum_and_chromaticNumber hn
  refine ⟨permPointSet π, card_permPointSet π, ?_, ?_⟩
  · have hle : ((boxDelaunayGraph (permPointSet π)).indepNum : ℝ) ≤
        ((permHasseGraph π).indepNum : ℝ) :=
      Nat.cast_le.mpr (indepNum_boxDelaunayGraph_permPointSet_le π)
    exact hle.trans hα
  · have hle : ((permHasseGraph π).chromaticNumber.toNat : ℝ) ≤
        ((boxDelaunayGraph (permPointSet π)).chromaticNumber.toNat : ℝ) :=
      Nat.cast_le.mpr (toNat_chromaticNumber_permHasseGraph_le_boxDelaunayGraph π)
    exact hχ.trans hle

/-- **Main Box-Delaunay Theorem (`EuclideanSpace ℝ (Fin 2)`)**: for every positive integer `n`,
there exists an `n`-element set `P : Finset (EuclideanSpace ℝ (Fin 2))` whose Euclidean
box-Delaunay graph `G = boxDelaunayGraphEucl P` satisfies
`α(G) ≤ n * 2 ^ (-c * √(log n))` and `χ(G) ≥ 2 ^ (c * √(log n))`. -/
theorem exists_boxDelaunayGraphEucl_indepNum_and_chromaticNumber {n : ℕ} (hn : 0 < n) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n ∧
      ((boxDelaunayGraphEucl P).indepNum : ℝ) ≤
        (n : ℝ) * (2 : ℝ) ^ (-boxDelaunayExpConst * Real.sqrt (Real.log (n : ℝ))) ∧
      (2 : ℝ) ^ (boxDelaunayExpConst * Real.sqrt (Real.log (n : ℝ))) ≤
        ((boxDelaunayGraphEucl P).chromaticNumber.toNat : ℝ) := by
  obtain ⟨π, hα, hχ⟩ := exists_permHasseGraph_indepNum_and_chromaticNumber hn
  refine ⟨permPointSetEucl π, card_permPointSetEucl π, ?_, ?_⟩
  · have hle : ((boxDelaunayGraphEucl (permPointSetEucl π)).indepNum : ℝ) ≤
        ((permHasseGraph π).indepNum : ℝ) :=
      Nat.cast_le.mpr (indepNum_boxDelaunayGraphEucl_permPointSetEucl_le π)
    exact hle.trans hα
  · have hle : ((permHasseGraph π).chromaticNumber.toNat : ℝ) ≤
        ((boxDelaunayGraphEucl (permPointSetEucl π)).chromaticNumber.toNat : ℝ) :=
      Nat.cast_le.mpr (toNat_chromaticNumber_permHasseGraph_le_boxDelaunayGraphEucl π)
    exact hχ.trans hle

end Papers.arxiv_2609_01439
