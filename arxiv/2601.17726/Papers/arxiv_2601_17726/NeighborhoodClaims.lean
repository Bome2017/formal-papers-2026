module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhe Wei, Zhenzhen Lou, Changxiang He, "Signless Laplacian spectral conditions: Forbidden 4-cycle
and star embeddings", arXiv:2601.17726 (v1), https://arxiv.org/abs/2601.17726. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_17726/README.md. -/

public import Papers.arxiv_2601_17726.EdgeSwapClaims

/-!
# Neighborhood Partition, Second-Moment Identity, and Degree/Weight Claims

Formalizes the neighborhood partition around a maximal-weight vertex `uStar`, the second-moment
equation (`\eqref{eq-3}`), and Claims `\label{clm:degree_bound}`, and `\label{clm-10}` from
Section 3 of
Wei, Lou, and He (`arXiv:2601.17726v1`) inside `Papers.arxiv_2601_17726`.

## Main declarations

- `Papers.arxiv_2601_17726.sum_inter_neighborFinset_comm`,
  `Papers.arxiv_2601_17726.degree_eq_of_mem_A`,
  `Papers.arxiv_2601_17726.degree_eq_of_mem_B`,
  `Papers.arxiv_2601_17726.two_mul_card_edgeFinset_eq_partition`.
- `Papers.arxiv_2601_17726.eq_3_second_moment`,
  `Papers.arxiv_2601_17726.claim_degree_bound`,
  `Papers.arxiv_2601_17726.claim_A_size`.
- `Papers.arxiv_2601_17726.claim_8_pendant_count`,
  `Papers.arxiv_2601_17726.claim_9_pendant_weight`,
  `Papers.arxiv_2601_17726.claim_10_degree_and_weight_bound`.

## Source correspondence

Corresponds to Section 3 of
`The_Q-spectral_existation_of_C4-submittied-5.tex`
(`arXiv:2601.17726v1`): `\label{clm:degree_bound}`, `\eqref{eq-3}`, and `\label{clm-10}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_17726

open SimpleGraph
open scoped Matrix

/-! ### 1. Partition Identities and Second-Moment Decomposition -/

section SecondMomentAndSize

private lemma q_pos_bounds {m k : ℕ} {q : ℝ} (hm : 7 * k + 31 ≤ m)
    (hq : (m : ℝ) - (k : ℝ) + 1 / (m : ℝ) ^ 2 < q) :
    (m : ℝ) - (k : ℝ) < q ∧ 0 < q - (k : ℝ) - 2 ∧ 0 < q - 1 := by
  have hmR : 7 * (k : ℝ) + 31 ≤ (m : ℝ) := by exact_mod_cast hm
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hpos_inv : (0 : ℝ) < 1 / (m : ℝ) ^ 2 := by positivity
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Double counting over edges crossing between vertex sets `S` and `T`. -/
theorem sum_inter_neighborFinset_comm {V M : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid M] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) (f : V → V → M) :
    ∑ u ∈ S, ∑ w ∈ G.neighborFinset u ∩ T, f u w =
      ∑ w ∈ T, ∑ u ∈ G.neighborFinset w ∩ S, f u w := by
  have hrew : ∀ (X : Finset V) (u : V) (g : V → M),
      ∑ w ∈ G.neighborFinset u ∩ X, g w = ∑ w ∈ X, if G.Adj u w then g w else 0 := fun X u g ↦ by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext w; simp [Finset.mem_inter, Finset.mem_filter, mem_neighborFinset, and_comm]
  simp_rw [hrew T _ (fun w ↦ f _ w), hrew S _ (fun u ↦ f u _)]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦
    if_congr (G.adj_comm u w) rfl rfl

private lemma neighborFinset_erase_eq_union {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (uStar u : V) :
    (G.neighborFinset u).erase uStar =
      (G.neighborFinset u ∩ G.neighborFinset uStar) ∪
        (G.neighborFinset u ∩ (Finset.univ \ insert uStar (G.neighborFinset uStar))) := by
  ext v; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
    Finset.mem_univ, Finset.mem_insert, true_and]
  have hself : uStar ∉ G.neighborFinset uStar := G.notMem_neighborFinset_self uStar; grind

private lemma disjoint_inter_A_B {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (uStar u : V) :
    Disjoint (G.neighborFinset u ∩ G.neighborFinset uStar)
      (G.neighborFinset u ∩ (Finset.univ \ insert uStar (G.neighborFinset uStar))) :=
  Finset.disjoint_left.mpr fun _ hvA hvB ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hvB).2).2
    (Finset.mem_insert_of_mem (Finset.mem_inter.mp hvA).2)

private lemma sum_neighborFinset_of_mem_A {V M : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid M] (G : SimpleGraph V) [DecidableRel G.Adj] {uStar u : V}
    (hu : u ∈ G.neighborFinset uStar) (f : V → M) :
    ∑ v ∈ G.neighborFinset u, f v =
      f uStar + (∑ v ∈ G.neighborFinset u ∩ G.neighborFinset uStar, f v) +
        (∑ w ∈ G.neighborFinset u ∩ (Finset.univ \ insert uStar (G.neighborFinset uStar)),
          f w) := by
  have huStar_mem : uStar ∈ G.neighborFinset u :=
    (G.mem_neighborFinset u uStar).mpr ((G.mem_neighborFinset uStar u).mp hu).symm
  rw [← Finset.add_sum_erase _ _ huStar_mem, neighborFinset_erase_eq_union G uStar u,
    Finset.sum_union (disjoint_inter_A_B G uStar u), add_assoc]

/-- Degree decomposition for a vertex `u ∈ A = G.neighborFinset uStar` into its edge to `uStar`,
its neighbors in `A`, and its neighbors in `B = V \ ({uStar} ∪ A)`. -/
theorem degree_eq_of_mem_A {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {uStar u : V}
    (hu : u ∈ G.neighborFinset uStar) :
    G.degree u = 1 + (G.neighborFinset u ∩ G.neighborFinset uStar).card +
      (G.neighborFinset u ∩ (Finset.univ \ insert uStar (G.neighborFinset uStar))).card := by
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, card_neighborFinset_eq_degree] using
    sum_neighborFinset_of_mem_A G hu (fun _ ↦ (1 : ℕ))

/-- Degree decomposition for a vertex `w ∈ B = V \ ({uStar} ∪ A)` into its neighbors in `A` and
its neighbors in `B`. -/
theorem degree_eq_of_mem_B {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {uStar w : V}
    (hw : w ∈ Finset.univ \ insert uStar (G.neighborFinset uStar)) :
    G.degree w = (G.neighborFinset w ∩ G.neighborFinset uStar).card +
      (G.neighborFinset w ∩ (Finset.univ \ insert uStar (G.neighborFinset uStar))).card := by
  have huStar_notMem : uStar ∉ G.neighborFinset w := fun h ↦
    (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem
      ((G.mem_neighborFinset uStar w).mpr ((G.mem_neighborFinset w uStar).mp h).symm))
  have heq : G.neighborFinset w = (G.neighborFinset w ∩ G.neighborFinset uStar) ∪
      (G.neighborFinset w ∩ (Finset.univ \ insert uStar (G.neighborFinset uStar))) := by
    rw [← neighborFinset_erase_eq_union G uStar w, Finset.erase_eq_of_notMem huStar_notMem]
  exact (G.card_neighborFinset_eq_degree w).symm.trans ((congrArg Finset.card heq).trans
    (Finset.card_union_of_disjoint (disjoint_inter_A_B G uStar w)))

/-- Handshaking edge-count identity partitioned by `{uStar}`, `A = G.neighborFinset uStar`, and
`B = Finset.univ \ insert uStar A`. -/
theorem two_mul_card_edgeFinset_eq_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (uStar : V) :
    2 * G.edgeFinset.card =
      2 * (G.neighborFinset uStar).card +
        (∑ u ∈ G.neighborFinset uStar, (G.neighborFinset u ∩ G.neighborFinset uStar).card) +
        2 * (∑ u ∈ G.neighborFinset uStar,
          (G.neighborFinset u ∩ (Finset.univ \ insert uStar (G.neighborFinset uStar))).card) +
        (∑ w ∈ Finset.univ \ insert uStar (G.neighborFinset uStar),
          (G.neighborFinset w ∩ (Finset.univ \ insert uStar (G.neighborFinset uStar))).card) := by
  let A := G.neighborFinset uStar; let B := Finset.univ \ insert uStar A
  have huniv : Finset.univ = insert uStar A ∪ B :=
    (Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hduStar : G.degree uStar = A.card := (G.card_neighborFinset_eq_degree uStar).symm
  have hsum_univ : ∑ v : V, G.degree v =
      G.degree uStar + (∑ u ∈ A, G.degree u) + (∑ w ∈ B, G.degree w) := by
    rw [huniv, Finset.sum_union Finset.disjoint_sdiff,
      Finset.sum_insert (G.notMem_neighborFinset_self uStar), add_assoc]
  have hsumA : ∑ u ∈ A, G.degree u =
      A.card + (∑ u ∈ A, (G.neighborFinset u ∩ A).card) +
        (∑ u ∈ A, (G.neighborFinset u ∩ B).card) := by
    calc ∑ u ∈ A, G.degree u
        = ∑ u ∈ A, (1 + (G.neighborFinset u ∩ A).card + (G.neighborFinset u ∩ B).card) :=
          Finset.sum_congr rfl fun u hu ↦ degree_eq_of_mem_A G hu
      _ = A.card + (∑ u ∈ A, (G.neighborFinset u ∩ A).card) +
            (∑ u ∈ A, (G.neighborFinset u ∩ B).card) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hcommAB : ∑ w ∈ B, (G.neighborFinset w ∩ A).card =
      ∑ u ∈ A, (G.neighborFinset u ∩ B).card := by
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
      sum_inter_neighborFinset_comm G B A (fun _ _ ↦ (1 : ℕ))
  have hsumB : ∑ w ∈ B, G.degree w =
      (∑ u ∈ A, (G.neighborFinset u ∩ B).card) + (∑ w ∈ B, (G.neighborFinset w ∩ B).card) := by
    calc ∑ w ∈ B, G.degree w
        = ∑ w ∈ B, ((G.neighborFinset w ∩ A).card + (G.neighborFinset w ∩ B).card) :=
          Finset.sum_congr rfl fun w hw ↦ degree_eq_of_mem_B G hw
      _ = (∑ w ∈ B, (G.neighborFinset w ∩ A).card) + (∑ w ∈ B, (G.neighborFinset w ∩ B).card) :=
          Finset.sum_add_distrib
      _ = (∑ u ∈ A, (G.neighborFinset u ∩ B).card) + (∑ w ∈ B, (G.neighborFinset w ∩ B).card) := by
          rw [hcommAB]
  dsimp only [A, B] at hduStar hsum_univ hsumA hsumB; omega

private lemma sum_neighborFinset_eigenvalue_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} {q : ℝ}
    (heig : G.signlessLapMatrix ℝ *ᵥ x = q • x) (uStar : V) :
    q * ∑ u ∈ G.neighborFinset uStar, x u =
      ((G.neighborFinset uStar).card : ℝ) * x uStar +
        (∑ u ∈ G.neighborFinset uStar, (G.degree u : ℝ) * x u) +
        (∑ u ∈ G.neighborFinset uStar,
          ∑ v ∈ G.neighborFinset u ∩ G.neighborFinset uStar, x v) +
        (∑ w ∈ Finset.univ \ insert uStar (G.neighborFinset uStar),
          ((G.neighborFinset w ∩ G.neighborFinset uStar).card : ℝ) * x w) := by
  let A := G.neighborFinset uStar; let B := Finset.univ \ insert uStar A
  have hrow : ∀ u ∈ A, q * x u = (G.degree u : ℝ) * x u + x uStar +
      (∑ v ∈ G.neighborFinset u ∩ A, x v) + (∑ w ∈ G.neighborFinset u ∩ B, x w) := fun u hu ↦ by
    have h1 := congrFun heig u
    rw [signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul,
      sum_neighborFinset_of_mem_A G hu x] at h1; linarith
  have hcomm : ∑ u ∈ A, ∑ w ∈ G.neighborFinset u ∩ B, x w =
      ∑ w ∈ B, ((G.neighborFinset w ∩ A).card : ℝ) * x w := by
    rw [sum_inter_neighborFinset_comm G A B (fun _ w ↦ x w)]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.mul_sum, Finset.sum_congr rfl hrow]
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcomm]; ring

/-- Second-moment decomposition (`\eqref{eq-3}`) for an eigenvector `x` of `G.signlessLapMatrix ℝ`
with eigenvalue `q` around any vertex `uStar`. -/
theorem eq_3_second_moment {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} {q : ℝ}
    (heig : G.signlessLapMatrix ℝ *ᵥ x = q • x) (uStar : V) :
    q ^ 2 * x uStar =
      ((G.neighborFinset uStar).card : ℝ) ^ 2 * x uStar +
        ((G.neighborFinset uStar).card : ℝ) * x uStar +
        ((G.neighborFinset uStar).card : ℝ) * ∑ u ∈ G.neighborFinset uStar, x u +
        (∑ u ∈ G.neighborFinset uStar, (G.degree u : ℝ) * x u) +
        (∑ u ∈ G.neighborFinset uStar,
          ∑ v ∈ G.neighborFinset u ∩ G.neighborFinset uStar, x v) +
        (∑ w ∈ Finset.univ \ insert uStar (G.neighborFinset uStar),
          ((G.neighborFinset w ∩ G.neighborFinset uStar).card : ℝ) * x w) := by
  have huStar_row := congrFun heig uStar
  rw [signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul,
    ← card_neighborFinset_eq_degree] at huStar_row
  have hmul : q ^ 2 * x uStar =
      ((G.neighborFinset uStar).card : ℝ) * (q * x uStar) +
        q * ∑ u ∈ G.neighborFinset uStar, x u := by
    have := congrArg (q * ·) huStar_row; linarith
  rw [hmul, ← huStar_row, sum_neighborFinset_eigenvalue_eq heig uStar]; ring

private lemma sigma2_and_sigma3_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} {uStar : V}
    (hhalf : ∀ v : V, v ≠ uStar → x v ≤ x uStar / 2) :
    (∑ u ∈ G.neighborFinset uStar,
      ∑ v ∈ G.neighborFinset u ∩ G.neighborFinset uStar, x v ≤
        ((∑ u ∈ G.neighborFinset uStar,
          (G.neighborFinset u ∩ G.neighborFinset uStar).card : ℕ) : ℝ) * (x uStar / 2)) ∧
    (∑ w ∈ Finset.univ \ insert uStar (G.neighborFinset uStar),
      ((G.neighborFinset w ∩ G.neighborFinset uStar).card : ℝ) * x w ≤
        ((∑ u ∈ G.neighborFinset uStar,
          (G.neighborFinset u ∩
            (Finset.univ \ insert uStar (G.neighborFinset uStar))).card : ℕ) : ℝ) *
          (x uStar / 2)) := by
  let A := G.neighborFinset uStar; let B := Finset.univ \ insert uStar A
  have hne_A : ∀ v ∈ A, v ≠ uStar := by rintro v hv rfl; exact G.notMem_neighborFinset_self v hv
  have hne_B : ∀ w ∈ B, w ≠ uStar := by
    rintro w hw rfl; exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_self w A)
  have hS2 : ∑ u ∈ A, ∑ v ∈ G.neighborFinset u ∩ A, x v ≤
      ((∑ u ∈ A, (G.neighborFinset u ∩ A).card : ℕ) : ℝ) * (x uStar / 2) := by
    calc ∑ u ∈ A, ∑ v ∈ G.neighborFinset u ∩ A, x v
        ≤ ∑ u ∈ A, ∑ _v ∈ G.neighborFinset u ∩ A, (x uStar / 2) :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv ↦
            hhalf v (hne_A v (Finset.mem_inter.mp hv).2)
      _ = ((∑ u ∈ A, (G.neighborFinset u ∩ A).card : ℕ) : ℝ) * (x uStar / 2) := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum]
  have hcommAB : (∑ w ∈ B, ((G.neighborFinset w ∩ A).card : ℝ)) =
      ((∑ u ∈ A, (G.neighborFinset u ∩ B).card : ℕ) : ℝ) := by
    exact_mod_cast (by simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
      sum_inter_neighborFinset_comm G B A (fun _ _ ↦ (1 : ℕ)))
  have hS3 : ∑ w ∈ B, ((G.neighborFinset w ∩ A).card : ℝ) * x w ≤
      ((∑ u ∈ A, (G.neighborFinset u ∩ B).card : ℕ) : ℝ) * (x uStar / 2) := by
    calc ∑ w ∈ B, ((G.neighborFinset w ∩ A).card : ℝ) * x w
        ≤ ∑ w ∈ B, ((G.neighborFinset w ∩ A).card : ℝ) * (x uStar / 2) :=
          Finset.sum_le_sum fun w hw ↦
            mul_le_mul_of_nonneg_left (hhalf w (hne_B w hw)) (Nat.cast_nonneg _)
      _ = ((∑ u ∈ A, (G.neighborFinset u ∩ B).card : ℕ) : ℝ) * (x uStar / 2) := by
          rw [← Finset.sum_mul, hcommAB]
  exact ⟨hS2, hS3⟩

/-- **Claim**: if `|A| ≤ m - k - 2`, then
`|A| * ∑_{u ∈ A} x_u ≤ m * x_{u^*}`. -/
theorem claim_degree_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m k : ℕ} {x : V → ℝ} {q : ℝ} {uStar : V}
    (hm_edges : G.edgeFinset.card = m) (hC4 : (cycleGraph 4).Free G) (hm : 7 * k + 31 ≤ m)
    (hq : (m : ℝ) - (k : ℝ) + 1 / (m : ℝ) ^ 2 < q) (hx_pos : ∀ v, 0 < x v)
    (heig : G.signlessLapMatrix ℝ *ᵥ x = q • x) (huStar : ∀ v, x v ≤ x uStar)
    (hA_le : (G.neighborFinset uStar).card ≤ m - k - 2) :
    ((G.neighborFinset uStar).card : ℝ) * ∑ u ∈ G.neighborFinset uStar, x u ≤
      (m : ℝ) * x uStar := by
  have hclm6 : ∀ v : V, v ≠ uStar →
      (G.neighborFinset v ∩ G.neighborFinset uStar).card ≤ 1 ∧ x v < x uStar / 2 :=
    fun v hv ↦ claim_6_adj_A_and_eigenvector hm_edges hC4 hm hq hx_pos heig huStar hv
  obtain ⟨hS2, hS3⟩ := sigma2_and_sigma3_le (G := G) (x := x) (uStar := uStar)
    fun v hv ↦ (hclm6 v hv).2.le
  have hmain := sum_neighborFinset_eigenvalue_eq heig uStar
  have hpart := two_mul_card_edgeFinset_eq_partition G uStar; rw [hm_edges] at hpart
  let A := G.neighborFinset uStar; let B := Finset.univ \ insert uStar A
  let two_eA := ∑ u ∈ A, (G.neighborFinset u ∩ A).card
  let eAB := ∑ u ∈ A, (G.neighborFinset u ∩ B).card
  let two_eB := ∑ w ∈ B, (G.neighborFinset w ∩ B).card
  have hne_A : ∀ u ∈ A, u ≠ uStar := by rintro u hu rfl; exact G.notMem_neighborFinset_self u hu
  have hS1 : ∑ u ∈ A, (G.degree u : ℝ) * x u ≤
      2 * (∑ u ∈ A, x u) + (eAB : ℝ) * (x uStar / 2) := by
    have hterm : ∀ u ∈ A, (G.degree u : ℝ) * x u ≤
        2 * x u + ((G.neighborFinset u ∩ B).card : ℝ) * (x uStar / 2) := fun u hu ↦ by
      have hdA := (hclm6 u (hne_A u hu)).1; have hdeg_eq := degree_eq_of_mem_A G hu
      have hdeg_le : (G.degree u : ℝ) ≤ 2 + ((G.neighborFinset u ∩ B).card : ℝ) := by
        exact_mod_cast (show G.degree u ≤ 2 + (G.neighborFinset u ∩ B).card by
          change (G.neighborFinset u ∩ A).card ≤ 1 at hdA
          change G.degree u = 1 + (G.neighborFinset u ∩ A).card +
            (G.neighborFinset u ∩ B).card at hdeg_eq; omega)
      have hxu_le := (hclm6 u (hne_A u hu)).2.le; have hxu_nn := (hx_pos u).le
      have hdB_nn : (0 : ℝ) ≤ ((G.neighborFinset u ∩ B).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
    simpa only [eAB, Nat.cast_sum] using hsum
  have hpartR : 2 * (m : ℝ) =
      2 * (A.card : ℝ) + (two_eA : ℝ) + 2 * (eAB : ℝ) + (two_eB : ℝ) := by exact_mod_cast hpart
  have heB_nn : (0 : ℝ) ≤ (two_eB : ℝ) := Nat.cast_nonneg _; have hxuStar_pos := hx_pos uStar
  have hq2_le : (q - 2) * ∑ u ∈ A, x u ≤ (m : ℝ) * x uStar := by
    have hmul := mul_le_mul_of_nonneg_right
      (show (A.card : ℝ) + (two_eA : ℝ) / 2 + (eAB : ℝ) ≤ (m : ℝ) by linarith) hxuStar_pos.le
    linarith
  have hA_lt_q2 : (A.card : ℝ) ≤ q - 2 := by
    have hcast : (A.card : ℝ) ≤ ((m - k - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hA_le
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_ofNat] at hcast
    have ⟨hq_gt_mk, _, _⟩ := q_pos_bounds hm hq; linarith
  exact (mul_le_mul_of_nonneg_right hA_lt_q2
    (Finset.sum_nonneg fun u _ ↦ (hx_pos u).le)).trans hq2_le

/-- **Claim**: the neighborhood `A = G.neighborFinset uStar` has exact
cardinality `m - k - 1`. -/
theorem claim_A_size {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m k : ℕ} {x : V → ℝ} {q : ℝ} {uStar : V}
    (hm_edges : G.edgeFinset.card = m) (hC4 : (cycleGraph 4).Free G)
    (hstar : (starGraph (0 : Fin (m - k + 1))).Free G) (hm : 7 * k + 31 ≤ m)
    (hq : (m : ℝ) - (k : ℝ) + 1 / (m : ℝ) ^ 2 < q) (hx_pos : ∀ v, 0 < x v)
    (heig : G.signlessLapMatrix ℝ *ᵥ x = q • x) (huStar : ∀ v, x v ≤ x uStar) :
    (G.neighborFinset uStar).card = m - k - 1 := by
  have hA_upper : (G.neighborFinset uStar).card ≤ m - k - 1 := by
    have h0 := hstar
    rw [show (0 : Fin (m - k + 1)) = ⟨0, by omega⟩ from rfl,
      free_starGraph_iff_forall_degree_lt (by omega)] at h0
    have hlt := h0 uStar; rw [← card_neighborFinset_eq_degree] at hlt; omega
  by_contra hne; have hA_le : (G.neighborFinset uStar).card ≤ m - k - 2 := by omega
  have hdeg_bd := claim_degree_bound hm_edges hC4 hm hq hx_pos heig huStar hA_le
  have hclm6 : ∀ v : V, v ≠ uStar →
      (G.neighborFinset v ∩ G.neighborFinset uStar).card ≤ 1 ∧ x v < x uStar / 2 :=
    fun v hv ↦ claim_6_adj_A_and_eigenvector hm_edges hC4 hm hq hx_pos heig huStar hv
  obtain ⟨hS2, hS3⟩ := sigma2_and_sigma3_le (G := G) (x := x) (uStar := uStar)
    fun v hv ↦ (hclm6 v hv).2.le
  have heq3 := eq_3_second_moment heig uStar
  have hpart := two_mul_card_edgeFinset_eq_partition G uStar; rw [hm_edges] at hpart
  let A := G.neighborFinset uStar; let B := Finset.univ \ insert uStar A
  let two_eA := ∑ u ∈ A, (G.neighborFinset u ∩ A).card
  let eAB := ∑ u ∈ A, (G.neighborFinset u ∩ B).card
  let two_eB := ∑ w ∈ B, (G.neighborFinset w ∩ B).card
  have hne_A : ∀ u ∈ A, u ≠ uStar := by rintro u hu rfl; exact G.notMem_neighborFinset_self u hu
  have hS1 : ∑ u ∈ A, (G.degree u : ℝ) * x u ≤
      ((A.card : ℝ) + (two_eA : ℝ) + (eAB : ℝ)) * (x uStar / 2) := by
    have hsum_nat : ∑ u ∈ A, G.degree u = A.card + two_eA + eAB := by
      calc ∑ u ∈ A, G.degree u
          = ∑ u ∈ A, (1 + (G.neighborFinset u ∩ A).card + (G.neighborFinset u ∩ B).card) :=
            Finset.sum_congr rfl fun u hu ↦ degree_eq_of_mem_A G hu
        _ = A.card + two_eA + eAB := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, two_eA, eAB]
    calc ∑ u ∈ A, (G.degree u : ℝ) * x u
        ≤ ∑ u ∈ A, (G.degree u : ℝ) * (x uStar / 2) :=
          Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left
            (hclm6 u (hne_A u hu)).2.le (Nat.cast_nonneg _)
      _ = ((A.card : ℝ) + (two_eA : ℝ) + (eAB : ℝ)) * (x uStar / 2) := by
          rw [← Finset.sum_mul]; exact congrArg (· * (x uStar / 2)) (by exact_mod_cast hsum_nat)
  have hpartR : 2 * (m : ℝ) =
      2 * (A.card : ℝ) + (two_eA : ℝ) + 2 * (eAB : ℝ) + (two_eB : ℝ) := by exact_mod_cast hpart
  have hA_nn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have heAB_nn : (0 : ℝ) ≤ (eAB : ℝ) := Nat.cast_nonneg _
  have heB_nn : (0 : ℝ) ≤ (two_eB : ℝ) := Nat.cast_nonneg _; have hxuStar_pos := hx_pos uStar
  have hq2_le : q ^ 2 ≤ (A.card : ℝ) ^ 2 + 3 * (m : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right
      (show 3 / 2 * (A.card : ℝ) + (two_eA : ℝ) + (eAB : ℝ) ≤ 2 * (m : ℝ) by linarith)
      hxuStar_pos.le
    exact le_of_mul_le_mul_right (by linarith : q ^ 2 * x uStar ≤ _) hxuStar_pos
  have hA_leR : (A.card : ℝ) ≤ (m : ℝ) - (k : ℝ) - 2 := by
    have hcast : (A.card : ℝ) ≤ ((m - k - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hA_le
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_ofNat] at hcast; exact hcast
  have hmR : 7 * (k : ℝ) + 31 ≤ (m : ℝ) := by exact_mod_cast hm
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  obtain ⟨hq_gt_mk, _, _⟩ := q_pos_bounds hm hq; nlinarith

end SecondMomentAndSize

/-! ### 2. Claims 8, 9, and 10 (Pendant Vertices and Refined Degree/Weight Bounds) -/

section PendantAndDegreeBounds

/-- **Claim 8**: if `|A| = m - k - 1` and `7 * k + 31 ≤ m` in a graph `G` with
`m` edges, then `A = G.neighborFinset uStar` contains at least two vertices of degree `1` in `G`. -/
theorem claim_8_pendant_count {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m k : ℕ} {uStar : V}
    (hm_edges : G.edgeFinset.card = m) (hm : 7 * k + 31 ≤ m)
    (hA : (G.neighborFinset uStar).card = m - k - 1) :
    2 ≤ ((G.neighborFinset uStar).filter fun u ↦ G.degree u = 1).card := by
  classical
  have hpart := two_mul_card_edgeFinset_eq_partition G uStar; rw [hm_edges, hA] at hpart
  let A := G.neighborFinset uStar; let B := Finset.univ \ insert uStar A
  let A₁ := A.filter fun u ↦ G.degree u = 1; let A₂ := A.filter fun u ↦ ¬ G.degree u = 1
  have hcard_split : A₁.card + A₂.card = m - k - 1 :=
    (Finset.card_filter_add_card_filter_not (s := A) (fun u ↦ G.degree u = 1)).trans hA
  have hA₂_le : A₂.card ≤
      (∑ u ∈ A, (G.neighborFinset u ∩ A).card) + (∑ u ∈ A, (G.neighborFinset u ∩ B).card) := by
    rw [← Finset.sum_add_distrib]
    calc A₂.card = ∑ _u ∈ A₂, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ u ∈ A₂, ((G.neighborFinset u ∩ A).card + (G.neighborFinset u ∩ B).card) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          obtain ⟨huA, hne1⟩ := Finset.mem_filter.mp hu; have hdeg := degree_eq_of_mem_A G huA
          exact (show 1 ≤ (G.neighborFinset u ∩ G.neighborFinset uStar).card +
            (G.neighborFinset u ∩
              (Finset.univ \ insert uStar (G.neighborFinset uStar))).card by omega)
      _ ≤ ∑ u ∈ A, ((G.neighborFinset u ∩ A).card + (G.neighborFinset u ∩ B).card) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ A) fun _ _ _ ↦
            Nat.zero_le _
  change 2 ≤ A₁.card
  change A₂.card ≤ (∑ u ∈ A, (G.neighborFinset u ∩ A).card) +
      (∑ u ∈ A, (G.neighborFinset u ∩ B).card) at hA₂_le
  dsimp only [A, B] at hA₂_le; omega

/-- **Claim 9**: every pendant neighbor `u ∈ G.neighborFinset uStar` with
`G.degree u = 1` satisfies `x u = (1 / (q - 1)) * x uStar` (provided `q ≠ 1`). -/
theorem claim_9_pendant_weight {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} {q : ℝ} {uStar u : V}
    (heig : G.signlessLapMatrix ℝ *ᵥ x = q • x) (hq : q ≠ 1)
    (huA : u ∈ G.neighborFinset uStar) (hdeg : G.degree u = 1) :
    x u = (1 / (q - 1)) * x uStar := by
  have huStar_mem : uStar ∈ G.neighborFinset u :=
    (G.mem_neighborFinset u uStar).mpr ((G.mem_neighborFinset uStar u).mp huA).symm
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp ((G.card_neighborFinset_eq_degree u).trans hdeg)
  have hNu : G.neighborFinset u = {uStar} := Finset.mem_singleton.mp (hv ▸ huStar_mem) ▸ hv
  have heq := signlessLap_eigenvalue_eq heig u
  rw [hdeg, Nat.cast_one, hNu, Finset.sum_singleton] at heq
  rw [one_div, inv_mul_eq_div, eq_div_iff (sub_ne_zero.mpr hq), mul_comm]; exact heq

/-- **Claim 10**: if `|A| = m - k - 1`, then every vertex `u ≠ uStar` satisfies
`G.degree u ≤ k + 2` and `x u ≤ ((k + 3) / (2 * (q - k - 2))) * x uStar`. -/
theorem claim_10_degree_and_weight_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m k : ℕ} {x : V → ℝ} {q : ℝ} {uStar u : V}
    (hm_edges : G.edgeFinset.card = m) (hC4 : (cycleGraph 4).Free G) (hm : 7 * k + 31 ≤ m)
    (hq : (m : ℝ) - (k : ℝ) + 1 / (m : ℝ) ^ 2 < q) (hx_pos : ∀ v, 0 < x v)
    (heig : G.signlessLapMatrix ℝ *ᵥ x = q • x) (huStar : ∀ v, x v ≤ x uStar)
    (hA : (G.neighborFinset uStar).card = m - k - 1) (hu : u ≠ uStar) :
    G.degree u ≤ k + 2 ∧
      x u ≤ (((k : ℝ) + 3) / (2 * (q - (k : ℝ) - 2))) * x uStar := by
  have hdu_le : G.degree u ≤ k + 2 := by
    have hsum := degree_add_degree_le_card_edgeFinset_add_one (G := G) hu.symm
    rw [← G.card_neighborFinset_eq_degree uStar, hA, hm_edges] at hsum; omega
  refine ⟨hdu_le, ?_⟩
  have hclm6 : ∀ v : V, v ≠ uStar → x v ≤ x uStar / 2 := fun v hv ↦
    (claim_6_adj_A_and_eigenvector hm_edges hC4 hm hq hx_pos heig huStar hv).2.le
  have hxuStar_pos := hx_pos uStar
  have hsum_le : ∑ v ∈ G.neighborFinset u, x v ≤ ((G.degree u : ℝ) + 1) / 2 * x uStar := by
    by_cases hmem : uStar ∈ G.neighborFinset u
    · rw [← Finset.add_sum_erase _ _ hmem]
      have hpos : 1 ≤ G.degree u :=
        (G.card_neighborFinset_eq_degree u) ▸ Finset.card_pos.mpr ⟨uStar, hmem⟩
      have herase_le : ∑ v ∈ (G.neighborFinset u).erase uStar, x v ≤
          ((G.degree u : ℝ) - 1) * (x uStar / 2) := by
        simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hmem,
          card_neighborFinset_eq_degree, Nat.cast_sub hpos, Nat.cast_one] using
          Finset.sum_le_sum (s := (G.neighborFinset u).erase uStar) fun v hv ↦
            hclm6 v (Finset.mem_erase.mp hv).1
      linarith
    · have hle : ∑ v ∈ G.neighborFinset u, x v ≤ (G.degree u : ℝ) * (x uStar / 2) := by
        simpa only [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul] using
          Finset.sum_le_sum (s := G.neighborFinset u) fun v hv ↦
            hclm6 v (by rintro rfl; exact hmem hv)
      linarith
  have hduR : (G.degree u : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hdu_le
  obtain ⟨_, hqk2_pos, _⟩ := q_pos_bounds hm hq
  have hmul : (q - (k : ℝ) - 2) * x u ≤ ((k : ℝ) + 3) / 2 * x uStar :=
    ((mul_le_mul_of_nonneg_right (by linarith) (hx_pos u).le).trans_eq
      (signlessLap_eigenvalue_eq heig u)).trans
      (hsum_le.trans (mul_le_mul_of_nonneg_right (by linarith) hxuStar_pos.le))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2 * (q - (k : ℝ) - 2))]; linarith

end PendantAndDegreeBounds

end Papers.arxiv_2601_17726
