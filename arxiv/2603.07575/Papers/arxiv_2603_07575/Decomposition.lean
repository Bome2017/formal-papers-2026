module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmytro Karvatskyi, "Topological, metric and fractal properties of one family of self-similar sets",
arXiv:2603.07575 (v2), https://arxiv.org/abs/2603.07575. Original paper copyright (c) 2026
Dmytro Karvatskyi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_07575.IntervalContainment
public import Papers.arxiv_2603_07575.OuterSeparation

/-!
# Countable Disjoint Affine Decomposition of $K_l \setminus I_l$, Interior, and Boundary

This module formalizes Lemma 3 and the induced interior and boundary decompositions of $K_l$ from
Section 3 of Dmytro Karvatskyi, *Topological, metric and fractal properties of one family of
self-similar sets* (`arXiv:2603.07575v2`):

- `Papers.arxiv_2603_07575.cantorvalSet_diff_coreInterval`,
  `Papers.arxiv_2603_07575.cantorvalSet_eq_coreInterval_union`,
  `Papers.arxiv_2603_07575.cantorvalOuterMap_image_eq_translate_div`,
  `Papers.arxiv_2603_07575.cantorvalOuterMap_image_cantorvalSet_eq_translate_div`,
  `Papers.arxiv_2603_07575.card_outerSlice`,
  `Papers.arxiv_2603_07575.lemma3_cantorvalSet_diff_coreInterval`: exact countable disjoint
  affine decomposition of $K_l \setminus I_l$ (Lemma 3) with $2l$ isometric copies of
  $(2l + 2)^{-(n + 1)} K_l$ at each depth $n \in \mathbb{N}$.
- `Papers.arxiv_2603_07575.strictMono_cantorvalOuterMap_inl`,
  `Papers.arxiv_2603_07575.tendsto_cantorvalOuterMap_inl`,
  `Papers.arxiv_2603_07575.strictAnti_cantorvalOuterMap_inr`,
  `Papers.arxiv_2603_07575.tendsto_cantorvalOuterMap_inr`: monotone convergence to
  $2l / (2l + 1)$ and $1$.
- `Papers.arxiv_2603_07575.cantorvalSet_inter_image_ambientOpen`,
  `Papers.arxiv_2603_07575.interior_cantorvalSet_inter_image_ambientOpen`,
  `Papers.arxiv_2603_07575.frontier_cantorvalSet_inter_image_ambientOpen`,
  `Papers.arxiv_2603_07575.notMem_interior_cantorvalSet_leftEndpoint`,
  `Papers.arxiv_2603_07575.notMem_interior_cantorvalSet_one`,
  `Papers.arxiv_2603_07575.interior_cantorvalSet_inter_coreInterval`,
  `Papers.arxiv_2603_07575.frontier_cantorvalSet_inter_coreInterval`,
  `Papers.arxiv_2603_07575.interior_cantorvalSet_eq`,
  `Papers.arxiv_2603_07575.frontier_cantorvalSet_eq`: relative openness, non-interiority of
  $\{2l / (2l + 1), 1\}$, and exact decompositions of $\mathrm{int}(K_l)$ and $\mathrm{fr}(K_l)$.
-/

public section

namespace Papers.arxiv_2603_07575

open Dynamics Filter Metric Set
open scoped Topology

/-! ### Section 1: Countable Disjoint Affine Decomposition of $K_l \setminus I_l$ -/

section SetDecomposition

private lemma classify_branch_index (l : ℕ) (i : Fin (2 * l + 2)) :
    i = cantorvalMidLeft l ∨ i = cantorvalMidRight l ∨
      ∃ s : Fin l ⊕ Fin l, i = cantorvalOuterBranch l s := by
  by_cases h1 : i.1 < l
  · exact Or.inr (Or.inr ⟨Sum.inl ⟨i.1, h1⟩, Fin.ext (by rw [cantorvalOuterBranch_inl])⟩)
  · by_cases h2 : i.1 = l
    · exact Or.inl (Fin.ext (by simpa using h2))
    · by_cases h3 : i.1 = l + 1
      · exact Or.inr (Or.inl (Fin.ext (by simpa using h3)))
      · exact Or.inr (Or.inr ⟨Sum.inr ⟨i.1 - (l + 2), by omega⟩,
          Fin.ext (by rw [cantorvalOuterBranch_inr]; dsimp; omega)⟩)

private lemma exists_first_ne_simCodingMap (l : ℕ) (ω : ℕ → Fin (2 * l + 2))
    (m : Fin (2 * l + 2)) (hne : ∃ n : ℕ, ω n ≠ m) :
    ∃ n : ℕ, ω n ≠ m ∧
      simCodingMap (cantorvalIFS l) ω =
        (cantorvalIFS l m)^[n]
          (cantorvalIFS l (ω n) (simCodingMap (cantorvalIFS l) (seqShift^[n + 1] ω))) := by
  classical
  let n := Nat.find hne
  refine ⟨n, Nat.find_spec hne, ?_⟩
  have hpre : seqRestrict ω n = List.replicate n m :=
    List.ext_getElem (by simp) fun k hk _ ↦ by
      have hk_lt : k < n := by simpa using hk
      rw [seqRestrict_getElem hk_lt, List.getElem_replicate]
      exact not_ne_iff.mp (Nat.find_min hne hk_lt)
  conv_lhs =>
    rw [← seqAppendWord_seqRestrict_seqShift ω (n + 1),
      simCodingMap_seqAppendWord (isContractingSimilarity_cantorvalIFS l), seqRestrict_succ_append,
      hpre, wordMap_replicate_append_singleton]

private lemma outerMap_image_cantorvalSet_subset_ambientOpen (l : ℕ) (p : OuterPieceIndex l) :
    cantorvalOuterMap l p '' cantorvalSet l ⊆
      cantorvalOuterMap l p '' cantorvalAmbientOpen l :=
  image_mono ((cantorvalSet_subset_cantorvalHull l).trans (cantorvalHull_subset_ambientOpen l))

/-- Exact countable disjoint affine decomposition:
$K_l \setminus I_l = \bigcup_{p \in \mathbb{N} \times (\mathrm{Fin}\,l \oplus \mathrm{Fin}\,l)}
\phi_p(K_l)$. -/
theorem cantorvalSet_diff_coreInterval (l : ℕ) :
    cantorvalSet l \ cantorvalCoreInterval l =
      ⋃ p : OuterPieceIndex l, cantorvalOuterMap l p '' cantorvalSet l := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hxK, hxI⟩
    rw [cantorvalSet_eq_range_simCodingMap] at hxK
    rcases hxK with ⟨ω, rfl⟩
    have hsim := isContractingSimilarity_cantorvalIFS l
    have hmem_K : ∀ τ : ℕ → Fin (2 * l + 2),
        simCodingMap (cantorvalIFS l) τ ∈ cantorvalSet l :=
      fun τ ↦ (cantorvalSet_eq_range_simCodingMap l).ge (mem_range_self τ)
    rcases classify_branch_index l (ω 0) with hL | hR | ⟨s, hs⟩
    · have hex : ∃ n : ℕ, ω n ≠ cantorvalMidLeft l := by
        by_contra! hall
        rw [show ω = fun _ ↦ cantorvalMidLeft l from funext hall,
          simCodingMap_const_midLeft] at hxI
        exact hxI (mem_cantorvalCoreInterval_iff.mpr
          ⟨le_rfl, (div_le_one (by positivity)).mpr (by linarith)⟩)
      obtain ⟨n, hn_ne, hval⟩ := exists_first_ne_simCodingMap l ω (cantorvalMidLeft l) hex
      by_cases hlt : (ω n).1 < l
      · refine mem_iUnion.mpr ⟨(n, Sum.inl ⟨(ω n).1, hlt⟩),
          simCodingMap (cantorvalIFS l) (seqShift^[n + 1] ω), hmem_K _, ?_⟩
        rw [cantorvalOuterMap_inl,
          show cantorvalOuterBranch l (Sum.inl ⟨(ω n).1, hlt⟩) = ω n from
            Fin.ext (by rw [cantorvalOuterBranch_inl]), hval]
      · have hge : l + 1 ≤ (ω n).1 := by
          have hne_val : (ω n).1 ≠ l := fun hv ↦ hn_ne (Fin.ext (by simpa using hv))
          omega
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
          (by rintro rfl; exact hn_ne hL : n ≠ 0)
        exfalso
        apply hxI
        rw [Function.iterate_succ_apply] at hval
        rw [hval]
        exact (mapsTo_midLeft_coreInterval l).iterate k
          (cantorvalIFS_midLeft_mem_coreInterval_of_ge hge
            (cantorvalSet_subset_cantorvalHull l (hmem_K _)))
    · have hex : ∃ n : ℕ, ω n ≠ cantorvalMidRight l := by
        by_contra! hall
        rw [show ω = fun _ ↦ cantorvalMidRight l from funext hall,
          simCodingMap_const_midRight] at hxI
        exact hxI (mem_cantorvalCoreInterval_iff.mpr
          ⟨(div_le_one (by positivity)).mpr (by linarith), le_rfl⟩)
      obtain ⟨n, hn_ne, hval⟩ := exists_first_ne_simCodingMap l ω (cantorvalMidRight l) hex
      by_cases hle : (ω n).1 ≤ l
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
          (by rintro rfl; exact hn_ne hR : n ≠ 0)
        exfalso
        apply hxI
        rw [Function.iterate_succ_apply] at hval
        rw [hval]
        exact (mapsTo_midRight_coreInterval l).iterate k
          (cantorvalIFS_midRight_mem_coreInterval_of_le hle
            (cantorvalSet_subset_cantorvalHull l (hmem_K _)))
      · have hge2 : l + 2 ≤ (ω n).1 := by
          have hne_val : (ω n).1 ≠ l + 1 := fun hv ↦ hn_ne (Fin.ext (by simpa using hv))
          omega
        let b : Fin l := ⟨(ω n).1 - (l + 2), by omega⟩
        refine mem_iUnion.mpr ⟨(n, Sum.inr b),
          simCodingMap (cantorvalIFS l) (seqShift^[n + 1] ω), hmem_K _, ?_⟩
        rw [cantorvalOuterMap_inr,
          show cantorvalOuterBranch l (Sum.inr b) = ω n from
            Fin.ext (by rw [cantorvalOuterBranch_inr]; dsimp [b]; omega), hval]
    · refine mem_iUnion.mpr ⟨(0, s), simCodingMap (cantorvalIFS l) (seqShift ω), hmem_K _, ?_⟩
      have hval : simCodingMap (cantorvalIFS l) ω =
          cantorvalIFS l (ω 0) (simCodingMap (cantorvalIFS l) (seqShift ω)) := by
        conv_lhs => rw [← seqPrepend_zero_seqShift ω, simCodingMap_seqPrepend hsim]
      rcases s with a | b
      · rw [cantorvalOuterMap_inl, Function.iterate_zero, id_eq, ← hs, hval]
      · rw [cantorvalOuterMap_inr, Function.iterate_zero, id_eq, ← hs, hval]
  · refine iUnion_subset fun p y hy ↦ ⟨image_cantorvalOuterMap_subset_cantorvalSet l p hy, ?_⟩
    exact (image_ambientOpen_subset_diff_coreInterval l p
      (outerMap_image_cantorvalSet_subset_ambientOpen l p hy)).2

/-- Full disjoint decomposition $K_l = I_l \cup \bigcup_p \phi_p(K_l)$. -/
theorem cantorvalSet_eq_coreInterval_union (l : ℕ) :
    cantorvalSet l =
      cantorvalCoreInterval l ∪
        ⋃ p : OuterPieceIndex l, cantorvalOuterMap l p '' cantorvalSet l := by
  rw [← cantorvalSet_diff_coreInterval,
    Set.union_sdiff_cancel (cantorvalCoreInterval_subset_cantorvalSet l)]

/-- Every outer piece image $\phi_p(S)$ is an isometric translate of $(2l + 2)^{-(p.1 + 1)} S$. -/
theorem cantorvalOuterMap_image_eq_translate_div (l : ℕ) (p : OuterPieceIndex l) (S : Set ℝ) :
    cantorvalOuterMap l p '' S =
      (fun x ↦ x + cantorvalOuterMap l p 0) ''
        ((fun y ↦ y / ((2 * l + 2 : ℝ) ^ (p.1 + 1))) '' S) := by
  ext z
  simp only [mem_image, exists_exists_and_eq_and]
  exact exists_congr fun x ↦ and_congr_right fun _ ↦ by
    rw [cantorvalOuterMap_apply_eq_div_add l p x]

/-- Each outer piece copy $\phi_p(K_l)$ is an isometric translate of
$(2l + 2)^{-(p.1 + 1)} K_l$. -/
theorem cantorvalOuterMap_image_cantorvalSet_eq_translate_div (l : ℕ) (p : OuterPieceIndex l) :
    cantorvalOuterMap l p '' cantorvalSet l =
      (fun x ↦ x + cantorvalOuterMap l p 0) ''
        ((fun y ↦ y / ((2 * l + 2 : ℝ) ^ (p.1 + 1))) '' cantorvalSet l) :=
  cantorvalOuterMap_image_eq_translate_div l p (cantorvalSet l)

/-- At each depth $n \in \mathbb{N}$, the slice of outer copies
$\{\phi_{(n, s)}(K_l) : s \in \mathrm{Fin}\,l \oplus \mathrm{Fin}\,l\}$ has exact cardinality
$2l$. -/
theorem card_outerSlice (l n : ℕ) :
    (Finset.univ.image
      (fun s : Fin l ⊕ Fin l ↦ cantorvalOuterMap l (n, s) '' cantorvalSet l)).card = 2 * l := by
  rw [Finset.card_image_of_injective]
  · simp [two_mul]
  · intro s₁ s₂ hEq
    dsimp only at hEq
    by_contra hne
    obtain ⟨x₀, hx₀⟩ := nonempty_cantorvalSet l
    have hmem : cantorvalOuterMap l (n, s₁) x₀ ∈
        cantorvalOuterMap l (n, s₁) '' cantorvalSet l := mem_image_of_mem _ hx₀
    have hmem₂ : cantorvalOuterMap l (n, s₁) x₀ ∈
        cantorvalOuterMap l (n, s₂) '' cantorvalSet l := hEq ▸ hmem
    have hne_pair : (n, s₁) ≠ (n, s₂) := fun h ↦ hne (Prod.mk.inj h).2
    exact Set.disjoint_left.mp (pairwise_disjoint_image_cantorvalSet l hne_pair) hmem hmem₂

/-- Unified decomposition statement for $K_l \setminus I_l$: countable union of pairwise
disjoint affine copies $\phi_p(K_l)$, with $2l$ isometric translates of $(2l + 2)^{-(n + 1)} K_l$ at
each depth $n \in \mathbb{N}$. -/
theorem lemma3_cantorvalSet_diff_coreInterval (l : ℕ) :
    cantorvalSet l \ cantorvalCoreInterval l =
      ⋃ p : OuterPieceIndex l, cantorvalOuterMap l p '' cantorvalSet l ∧
    (Pairwise fun p q : OuterPieceIndex l ↦
      Disjoint (cantorvalOuterMap l p '' cantorvalSet l)
        (cantorvalOuterMap l q '' cantorvalSet l)) ∧
    (∀ n : ℕ, (Finset.univ.image
      (fun s : Fin l ⊕ Fin l ↦
        cantorvalOuterMap l (n, s) '' cantorvalSet l)).card = 2 * l) ∧
    (∀ p : OuterPieceIndex l, cantorvalOuterMap l p '' cantorvalSet l =
      (fun x ↦ x + cantorvalOuterMap l p 0) ''
        ((fun y ↦ y / ((2 * l + 2 : ℝ) ^ (p.1 + 1))) '' cantorvalSet l)) :=
  ⟨cantorvalSet_diff_coreInterval l, pairwise_disjoint_image_cantorvalSet l,
    card_outerSlice l, cantorvalOuterMap_image_cantorvalSet_eq_translate_div l⟩

private lemma div_pow_lt_div_pow_succ {l : ℕ} (n : ℕ) {c : ℝ} (hc : c < 0) :
    c / ((2 * l + 2 : ℝ) ^ n) < c / ((2 * l + 2 : ℝ) ^ (n + 1)) := by
  have hB : (2 : ℝ) ≤ (2 * l + 2 : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * l + 2)
  have hpow : (0 : ℝ) < (2 * l + 2 : ℝ) ^ n := by positivity
  rw [pow_succ, div_lt_div_iff₀ hpow (by positivity)]
  exact mul_lt_mul_of_neg_left (lt_mul_of_one_lt_right hpow (by linarith)) hc

private lemma tendsto_const_add_sub_div_pow (l : ℕ) (c y : ℝ) :
    Tendsto (fun n : ℕ ↦ c + (y - c) / ((2 * l + 2 : ℝ) ^ n)) atTop (𝓝 c) := by
  have hB : (1 : ℝ) < (2 * l + 2 : ℝ) := by exact_mod_cast (by omega : 1 < 2 * l + 2)
  have ht0 : Tendsto (fun n : ℕ ↦ (y - c) * ((1 / (2 * l + 2 : ℝ)) ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one (by positivity)).mpr hB)).const_mul (y - c)
  have hsum := tendsto_const_nhds (x := c).add ht0
  rw [add_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [one_div_pow]; ring

/-- For every $x \in H_l$ and $a \in \mathrm{Fin}\,l$, $n \mapsto \phi_{(n, \mathrm{inl}\,a)}(x)$ is
strictly increasing. -/
theorem strictMono_cantorvalOuterMap_inl (l : ℕ) (a : Fin l) {x : ℝ}
    (hx : x ∈ cantorvalHull l) :
    StrictMono fun n : ℕ ↦ cantorvalOuterMap l (n, Sum.inl a) x := by
  have hy : cantorvalIFS l (cantorvalOuterBranch l (Sum.inl a)) x <
      (2 * l : ℝ) / (2 * l + 1 : ℝ) := by
    have hmem : cantorvalOuterMap l (0, Sum.inl a) x ∈
        cantorvalOuterMap l (0, Sum.inl a) '' cantorvalAmbientOpen l :=
      mem_image_of_mem _ (cantorvalHull_subset_ambientOpen l hx)
    simpa using (image_inl_ambientOpen_subset l 0 a hmem).2
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [cantorvalOuterMap_inl, cantorvalOuterMap_inl, iterate_cantorvalIFS_midLeft_apply,
    iterate_cantorvalIFS_midLeft_apply]
  linarith [div_pow_lt_div_pow_succ (l := l) n (sub_lt_zero.mpr hy)]

/-- For every $x \in \mathbb{R}$ and $a \in \mathrm{Fin}\,l$,
$\phi_{(n, \mathrm{inl}\,a)}(x) \to 2l / (2l + 1)$ as $n \to \infty$. -/
theorem tendsto_cantorvalOuterMap_inl (l : ℕ) (a : Fin l) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ cantorvalOuterMap l (n, Sum.inl a) x) atTop
      (𝓝 ((2 * l : ℝ) / (2 * l + 1 : ℝ))) := by
  simp_rw [cantorvalOuterMap_inl, iterate_cantorvalIFS_midLeft_apply]
  exact tendsto_const_add_sub_div_pow l _ _

/-- For every $x \in H_l$ and $b \in \mathrm{Fin}\,l$, $n \mapsto \phi_{(n, \mathrm{inr}\,b)}(x)$ is
strictly decreasing. -/
theorem strictAnti_cantorvalOuterMap_inr (l : ℕ) (b : Fin l) {x : ℝ}
    (hx : x ∈ cantorvalHull l) :
    StrictAnti fun n : ℕ ↦ cantorvalOuterMap l (n, Sum.inr b) x := by
  have hy : 1 < cantorvalIFS l (cantorvalOuterBranch l (Sum.inr b)) x := by
    have hmem : cantorvalOuterMap l (0, Sum.inr b) x ∈
        cantorvalOuterMap l (0, Sum.inr b) '' cantorvalAmbientOpen l :=
      mem_image_of_mem _ (cantorvalHull_subset_ambientOpen l hx)
    simpa using (image_inr_ambientOpen_subset l 0 b hmem).1
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  rw [cantorvalOuterMap_inr, cantorvalOuterMap_inr, iterate_cantorvalIFS_midRight_apply,
    iterate_cantorvalIFS_midRight_apply]
  have hlt := div_pow_lt_div_pow_succ (l := l) n
    (neg_lt_zero.mpr (sub_pos.mpr hy))
  rw [neg_div, neg_div, neg_lt_neg_iff] at hlt
  linarith

/-- For every $x \in \mathbb{R}$ and $b \in \mathrm{Fin}\,l$,
$\phi_{(n, \mathrm{inr}\,b)}(x) \to 1$ as $n \to \infty$. -/
theorem tendsto_cantorvalOuterMap_inr (l : ℕ) (b : Fin l) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ cantorvalOuterMap l (n, Sum.inr b) x) atTop (𝓝 1) := by
  simp_rw [cantorvalOuterMap_inr, iterate_cantorvalIFS_midRight_apply]
  exact tendsto_const_add_sub_div_pow l _ _

end SetDecomposition

/-! ### Section 2: Relative Openness and Interior / Frontier Decompositions -/

section InteriorAndFrontier

/-- Each outer piece $\phi_p(K_l)$ is isolated inside `Papers.arxiv_2603_07575.cantorvalSet l`
by the open interval $\phi_p(V_l)$: $K_l \cap \phi_p(V_l) = \phi_p(K_l)$. -/
theorem cantorvalSet_inter_image_ambientOpen (l : ℕ) (p : OuterPieceIndex l) :
    cantorvalSet l ∩ (cantorvalOuterMap l p '' cantorvalAmbientOpen l) =
      cantorvalOuterMap l p '' cantorvalSet l := by
  refine Subset.antisymm ?_ ?_
  · rintro y ⟨hyK, hyU⟩
    have hy_diff : y ∈ cantorvalSet l \ cantorvalCoreInterval l :=
      ⟨hyK, (image_ambientOpen_subset_diff_coreInterval l p hyU).2⟩
    rw [cantorvalSet_diff_coreInterval, mem_iUnion] at hy_diff
    rcases hy_diff with ⟨q, hyq⟩
    by_cases hqp : q = p
    · exact hqp ▸ hyq
    · exact (Set.disjoint_left.mp (pairwise_disjoint_image_ambientOpen l hqp)
        (outerMap_image_cantorvalSet_subset_ambientOpen l q hyq) hyU).elim
  · intro y hy
    exact ⟨image_cantorvalOuterMap_subset_cantorvalSet l p hy,
      outerMap_image_cantorvalSet_subset_ambientOpen l p hy⟩

/-- Local commutation of `interior` on each outer piece:
$\mathrm{int}(K_l) \cap \phi_p(V_l) = \phi_p(\mathrm{int}(K_l))$. -/
theorem interior_cantorvalSet_inter_image_ambientOpen (l : ℕ) (p : OuterPieceIndex l) :
    interior (cantorvalSet l) ∩ (cantorvalOuterMap l p '' cantorvalAmbientOpen l) =
      cantorvalOuterMap l p '' interior (cantorvalSet l) := by
  have hU_open : IsOpen (cantorvalOuterMap l p '' cantorvalAmbientOpen l) := by
    rw [← coe_cantorvalOuterHomeomorph]
    exact (cantorvalOuterHomeomorph l p).isOpenMap _ (isOpen_cantorvalAmbientOpen l)
  rw [← hU_open.interior_eq, ← interior_inter, cantorvalSet_inter_image_ambientOpen,
    ← coe_cantorvalOuterHomeomorph, ← (cantorvalOuterHomeomorph l p).image_interior]

/-- Local commutation of `frontier` on each outer piece:
$\mathrm{fr}(K_l) \cap \phi_p(V_l) = \phi_p(\mathrm{fr}(K_l))$. -/
theorem frontier_cantorvalSet_inter_image_ambientOpen (l : ℕ) (p : OuterPieceIndex l) :
    frontier (cantorvalSet l) ∩ (cantorvalOuterMap l p '' cantorvalAmbientOpen l) =
      cantorvalOuterMap l p '' frontier (cantorvalSet l) := by
  have hinj : Function.Injective (cantorvalOuterMap l p) := by
    rw [← coe_cantorvalOuterHomeomorph]
    exact (cantorvalOuterHomeomorph l p).injective
  rw [(isClosed_cantorvalSet l).frontier_eq,
    show (cantorvalSet l \ interior (cantorvalSet l)) ∩
        (cantorvalOuterMap l p '' cantorvalAmbientOpen l) =
      (cantorvalSet l ∩ (cantorvalOuterMap l p '' cantorvalAmbientOpen l)) \
        (interior (cantorvalSet l) ∩ (cantorvalOuterMap l p '' cantorvalAmbientOpen l)) by
      ext; simp only [mem_inter_iff, Set.mem_sdiff]; tauto,
    cantorvalSet_inter_image_ambientOpen, interior_cantorvalSet_inter_image_ambientOpen,
    ← Set.image_sdiff hinj]

private lemma iterate_leftSplitPoint_notMem_cantorvalSet {l : ℕ} (hl : 1 ≤ l) (n : ℕ) :
    (cantorvalIFS l (cantorvalMidLeft l))^[n] (leftSplitPoint l) ∉ cantorvalSet l := by
  have h2l1 : (0 : ℝ) < 2 * l + 1 := by positivity
  have hsplit_lt : leftSplitPoint l < (2 * l : ℝ) / (2 * l + 1 : ℝ) := by
    rw [leftSplitPoint_def, div_lt_div_iff₀ (by positivity) h2l1]
    nlinarith
  have hinjL : Function.Injective (cantorvalIFS l (cantorvalMidLeft l)) :=
    IsContractingSimilarity.injective_wordMap (isContractingSimilarity_cantorvalIFS l)
      [cantorvalMidLeft l]
  set g := (cantorvalIFS l (cantorvalMidLeft l))^[n] (leftSplitPoint l)
  have hg_lt : g < (2 * l : ℝ) / (2 * l + 1 : ℝ) := by
    dsimp only [g]
    rw [iterate_cantorvalIFS_midLeft_apply]
    have : (leftSplitPoint l - (2 * l : ℝ) / (2 * l + 1 : ℝ)) / ((2 * l + 2 : ℝ) ^ n) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith
  intro hgK
  have hg_notI : g ∉ cantorvalCoreInterval l := fun hc ↦ by
    rw [mem_cantorvalCoreInterval_iff] at hc
    linarith [hc.1]
  have hg_diff : g ∈ cantorvalSet l \ cantorvalCoreInterval l := ⟨hgK, hg_notI⟩
  rw [cantorvalSet_diff_coreInterval, mem_iUnion] at hg_diff
  rcases hg_diff with ⟨⟨m, a | b⟩, hy⟩
  · have hyV := outerMap_image_cantorvalSet_subset_ambientOpen l (m, Sum.inl a) hy
    rcases hyV with ⟨x, hxV, hx_eq⟩
    rw [cantorvalOuterMap_inl] at hx_eq
    rcases le_or_gt m n with hmn | hnm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have hiter : g = (cantorvalIFS l (cantorvalMidLeft l))^[m]
          ((cantorvalIFS l (cantorvalMidLeft l))^[k] (leftSplitPoint l)) :=
        Function.iterate_add_apply _ m k _
      have heq_inner : (cantorvalIFS l (cantorvalMidLeft l))^[k] (leftSplitPoint l) =
          cantorvalIFS l (cantorvalOuterBranch l (Sum.inl a)) x :=
        hinjL.iterate m (hx_eq.trans hiter).symm
      have hx0 : cantorvalIFS l (cantorvalOuterBranch l (Sum.inl a)) x < leftSplitPoint l := by
        have hmem0 : cantorvalOuterMap l (0, Sum.inl a) x ∈
            cantorvalOuterMap l (0, Sum.inl a) '' cantorvalAmbientOpen l :=
          mem_image_of_mem _ hxV
        simpa using (image_inl_zero_ambientOpen_subset a hmem0).2
      have hge_split : leftSplitPoint l ≤
          (cantorvalIFS l (cantorvalMidLeft l))^[k] (leftSplitPoint l) := by
        rcases k with _ | k
        · simp
        · rw [iterate_cantorvalIFS_midLeft_apply]
          have hB : (1 : ℝ) ≤ (2 * l + 2 : ℝ) ^ (k + 1) :=
            one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 * l + 2))
          have hdiv : leftSplitPoint l - (2 * l : ℝ) / (2 * l + 1 : ℝ) ≤
              (leftSplitPoint l - (2 * l : ℝ) / (2 * l + 1 : ℝ)) /
                ((2 * l + 2 : ℝ) ^ (k + 1)) := by
            rw [le_div_iff₀ (by positivity)]
            nlinarith
          linarith
      linarith
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - n ≠ 0)
      have hm : m = n + (k + 1) := by omega
      rw [hm, Function.iterate_add_apply] at hx_eq
      have heq_inner : (cantorvalIFS l (cantorvalMidLeft l))^[k + 1]
          (cantorvalIFS l (cantorvalOuterBranch l (Sum.inl a)) x) = leftSplitPoint l :=
        hinjL.iterate n hx_eq
      have hmem_prev := image_inl_ambientOpen_subset l k a (mem_image_of_mem _ hxV)
      have hmem_curr : cantorvalIFS l (cantorvalMidLeft l)
          (cantorvalOuterMap l (k, Sum.inl a) x) ∈
          Set.Ioo (leftSplitPoint l) ((2 * l : ℝ) / (2 * l + 1 : ℝ)) := by
        rw [← image_midLeft_Ioo_eq l]
        exact mem_image_of_mem _ hmem_prev
      rw [cantorvalOuterMap_inl,
        ← Function.iterate_succ_apply' (cantorvalIFS l (cantorvalMidLeft l)),
        heq_inner] at hmem_curr
      exact lt_irrefl _ hmem_curr.1
  · have hyV := outerMap_image_cantorvalSet_subset_ambientOpen l (m, Sum.inr b) hy
    have hgt1 := (image_inr_ambientOpen_subset l m b hyV).1
    have hle1 : (2 * l : ℝ) / (2 * l + 1 : ℝ) ≤ 1 := (div_le_one h2l1).mpr (by linarith)
    linarith

/-- For $l \ge 1$, the left endpoint $2l / (2l + 1)$ of $I_l$ does not belong to
`interior (cantorvalSet l)`. -/
theorem notMem_interior_cantorvalSet_leftEndpoint {l : ℕ} (hl : 1 ≤ l) :
    (2 * l : ℝ) / (2 * l + 1 : ℝ) ∉ interior (cantorvalSet l) := by
  intro hmem
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hmem)
  have htend : Tendsto (fun n : ℕ ↦ (cantorvalIFS l (cantorvalMidLeft l))^[n] (leftSplitPoint l))
      atTop (𝓝 ((2 * l : ℝ) / (2 * l + 1 : ℝ))) := by
    simp_rw [iterate_cantorvalIFS_midLeft_apply]
    exact tendsto_const_add_sub_div_pow l _ _
  obtain ⟨n, hn⟩ := (htend.eventually (Metric.ball_mem_nhds _ hε)).exists
  exact iterate_leftSplitPoint_notMem_cantorvalSet hl n (hball hn)

/-- For $l \ge 1$, the right endpoint $1$ of $I_l$ does not belong to
`interior (cantorvalSet l)`. -/
theorem notMem_interior_cantorvalSet_one {l : ℕ} (hl : 1 ≤ l) :
    (1 : ℝ) ∉ interior (cantorvalSet l) := by
  intro hmem
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hmem)
  apply notMem_interior_cantorvalSet_leftEndpoint hl
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  rw [← sub_mem_cantorvalSet_iff l y]
  apply hball
  rw [Metric.mem_ball, Real.dist_eq] at hy ⊢
  have h2l1 : (2 * l + 1 : ℝ) ≠ 0 := by positivity
  have hid : ((4 * l + 1 : ℝ) / (2 * l + 1 : ℝ) - y) - 1 =
      -(y - (2 * l : ℝ) / (2 * l + 1 : ℝ)) := by field_simp; ring
  rw [hid, abs_neg]
  exact hy

/-- Intersection of `interior (cantorvalSet l)` with $I_l$ for $l \ge 1$. -/
theorem interior_cantorvalSet_inter_coreInterval {l : ℕ} (hl : 1 ≤ l) :
    interior (cantorvalSet l) ∩ cantorvalCoreInterval l =
      Set.Ioo ((2 * l : ℝ) / (2 * l + 1 : ℝ)) 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hx_int, hxI⟩
    rw [mem_cantorvalCoreInterval_iff] at hxI
    refine ⟨lt_of_le_of_ne hxI.1 ?_, lt_of_le_of_ne hxI.2 ?_⟩
    · rintro rfl
      exact notMem_interior_cantorvalSet_leftEndpoint hl hx_int
    · rintro rfl
      exact notMem_interior_cantorvalSet_one hl hx_int
  · refine subset_inter ?_ (cantorvalCoreInterval_def l ▸ Ioo_subset_Icc_self)
    exact interior_maximal
      ((cantorvalCoreInterval_def l ▸ Ioo_subset_Icc_self).trans
        (cantorvalCoreInterval_subset_cantorvalSet l))
      isOpen_Ioo

/-- Intersection of `frontier (cantorvalSet l)` with $I_l$ for $l \ge 1$. -/
theorem frontier_cantorvalSet_inter_coreInterval {l : ℕ} (hl : 1 ≤ l) :
    frontier (cantorvalSet l) ∩ cantorvalCoreInterval l =
      {(2 * l : ℝ) / (2 * l + 1 : ℝ), 1} := by
  have hlt : (2 * l : ℝ) / (2 * l + 1 : ℝ) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  rw [(isClosed_cantorvalSet l).frontier_eq]
  ext x
  have hI_sub := cantorvalCoreInterval_subset_cantorvalSet l
  have h_inter := interior_cantorvalSet_inter_coreInterval hl
  constructor
  · rintro ⟨⟨_, hx_nint⟩, hxI⟩
    have hx_nIoo : x ∉ Set.Ioo ((2 * l : ℝ) / (2 * l + 1 : ℝ)) 1 := fun h ↦
      hx_nint (h_inter ▸ h).1
    rw [mem_cantorvalCoreInterval_iff] at hxI
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx_nIoo
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases hx_nIoo with hle | hge
    · exact Or.inl (le_antisymm hle hxI.1)
    · exact Or.inr (le_antisymm hxI.2 hge)
  · simp only [mem_insert_iff, mem_singleton_iff]
    rintro (rfl | rfl)
    · have hxI : (2 * l : ℝ) / (2 * l + 1 : ℝ) ∈ cantorvalCoreInterval l :=
        mem_cantorvalCoreInterval_iff.mpr ⟨le_rfl, hlt.le⟩
      exact ⟨⟨hI_sub hxI, notMem_interior_cantorvalSet_leftEndpoint hl⟩, hxI⟩
    · have hxI : (1 : ℝ) ∈ cantorvalCoreInterval l :=
        mem_cantorvalCoreInterval_iff.mpr ⟨hlt.le, le_rfl⟩
      exact ⟨⟨hI_sub hxI, notMem_interior_cantorvalSet_one hl⟩, hxI⟩

private lemma set_eq_core_union_of_inter (l : ℕ) {S C : Set ℝ}
    (hS_sub : S ⊆ cantorvalSet l)
    (hS_core : S ∩ cantorvalCoreInterval l = C)
    (hS_out : ∀ p : OuterPieceIndex l,
      S ∩ (cantorvalOuterMap l p '' cantorvalAmbientOpen l) = cantorvalOuterMap l p '' S) :
    S = C ∪ ⋃ p : OuterPieceIndex l, cantorvalOuterMap l p '' S := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    have hxK := hS_sub hx
    rw [cantorvalSet_eq_coreInterval_union, mem_union] at hxK
    rcases hxK with hxI | hxOut
    · exact Or.inl (hS_core ▸ ⟨hx, hxI⟩)
    · rcases mem_iUnion.mp hxOut with ⟨p, hxp⟩
      exact Or.inr (mem_iUnion.mpr ⟨p, (hS_out p) ▸
        ⟨hx, outerMap_image_cantorvalSet_subset_ambientOpen l p hxp⟩⟩)
  · refine union_subset (hS_core ▸ inter_subset_left) (iUnion_subset fun p ↦ ?_)
    rw [← hS_out p]
    exact inter_subset_left

/-- Exact countable disjoint decomposition of `interior (cantorvalSet l)` for $l \ge 1$:
$\mathrm{int}(K_l) = (2l / (2l + 1), 1) \cup \bigcup_p \phi_p(\mathrm{int}(K_l))$. -/
theorem interior_cantorvalSet_eq {l : ℕ} (hl : 1 ≤ l) :
    interior (cantorvalSet l) =
      Set.Ioo ((2 * l : ℝ) / (2 * l + 1 : ℝ)) 1 ∪
        ⋃ p : OuterPieceIndex l, cantorvalOuterMap l p '' interior (cantorvalSet l) :=
  set_eq_core_union_of_inter l interior_subset
    (interior_cantorvalSet_inter_coreInterval hl)
    (interior_cantorvalSet_inter_image_ambientOpen l)

/-- Exact countable decomposition of `frontier (cantorvalSet l)` for $l \ge 1$:
$\mathrm{fr}(K_l) = \{2l / (2l + 1), 1\} \cup \bigcup_p \phi_p(\mathrm{fr}(K_l))$. -/
theorem frontier_cantorvalSet_eq {l : ℕ} (hl : 1 ≤ l) :
    frontier (cantorvalSet l) =
      {(2 * l : ℝ) / (2 * l + 1 : ℝ), 1} ∪
        ⋃ p : OuterPieceIndex l, cantorvalOuterMap l p '' frontier (cantorvalSet l) :=
  set_eq_core_union_of_inter l
    ((isClosed_cantorvalSet l).frontier_eq ▸ sdiff_subset)
    (frontier_cantorvalSet_inter_coreInterval hl)
    (frontier_cantorvalSet_inter_image_ambientOpen l)

end InteriorAndFrontier

end Papers.arxiv_2603_07575
