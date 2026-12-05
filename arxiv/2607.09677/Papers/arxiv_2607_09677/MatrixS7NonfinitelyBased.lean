module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Jiao, Miaomiao Ren, "The finite basis
   problem for matrix semirings $\mathbf{M}_n(S_7)$", arXiv:2607.09677,
   https://arxiv.org/abs/2607.09677v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.HighGirthColoring
public import Papers.arxiv_2607_09677.Defs
public import Papers.arxiv_2607_09677.HypergraphCriterion

/-!
# Nonfinite Basis Property of $\mathbf{M}_n(S_7)$ and $S_{(5,5158)}$ (Section 3)

Formalizes all results of Section 3 of Jun Jiao and Miaomiao Ren,
*"The finite basis problem for matrix semirings $\mathbf{M}_n(S_7)$"* (`arXiv:2607.09677`),
unconditionally under standard Lean axioms: Propositions 3.2–3.6, Theorem 3.7,
Corollary 3.8, and Corollary 3.9 (`S_{(5,5158)}`), discharging
Lemma 3.1 via `gaoJacksonRen_hypergraph_criterion`.
-/

public section

open CategoryTheory FirstOrder FirstOrder.Language
open scoped AddIdempMatrix Hypergraph

namespace Papers.arxiv_2607_09677

/-! ### Basic Matrix Arithmetic in $\mathbf{M}_n(S_7)$ (Propositions 3.2–3.6) -/

section MatrixS7Arithmetic

/-- **Proposition 3.2 (1a)**: `[\infty]_n` is the right additive maximum of `\mathbf{M}_n(S_7)`. -/
theorem add_inftyMat (n : ℕ) (A : Matrix (Fin n) (Fin n) S7) :
    A + inftyMat n = inftyMat n :=
  Matrix.ext fun i j ↦ S7.add_infty (A i j)

/-- **Proposition 3.2 (1b)**: `[\infty]_n` is the left additive maximum of `\mathbf{M}_n(S_7)`. -/
theorem inftyMat_add (n : ℕ) (A : Matrix (Fin n) (Fin n) S7) :
    inftyMat n + A = inftyMat n :=
  Matrix.ext fun i j ↦ S7.infty_add (A i j)

private lemma finsetSum_const_infty (n : ℕ) [NeZero n] :
    AddIdempSemiring.finsetSum (Finset.univ : Finset (Fin n)) Finset.univ_nonempty
      (fun _ ↦ S7.infty) = S7.infty :=
  AddIdempSemiring.natLE_antisymm
    ((AddIdempSemiring.finsetSum_natLE_iff Finset.univ_nonempty _).mpr fun _ _ ↦
      AddIdempSemiring.natLE_refl S7.infty)
    (AddIdempSemiring.natLE_finsetSum Finset.univ_nonempty (fun _ ↦ S7.infty)
      (Finset.mem_univ 0))

/-- **Proposition 3.2 (1c)**: `[\infty]_n` is the right multiplicative zero of
`\mathbf{M}_n(S_7)`. -/
theorem mul_inftyMat (n : ℕ) [NeZero n] (A : Matrix (Fin n) (Fin n) S7) :
    A * inftyMat n = inftyMat n := by
  ext i j
  simp only [AddIdempSemiring.matrix_mul_apply, constMatS7_apply, S7.mul_infty,
    finsetSum_const_infty]

/-- **Proposition 3.2 (1d)**: `[\infty]_n` is the left multiplicative zero of
`\mathbf{M}_n(S_7)`. -/
theorem inftyMat_mul (n : ℕ) [NeZero n] (A : Matrix (Fin n) (Fin n) S7) :
    inftyMat n * A = inftyMat n := by
  ext i j
  simp only [AddIdempSemiring.matrix_mul_apply, constMatS7_apply, S7.infty_mul,
    finsetSum_const_infty]

/-- Additive characterization of `[a]_n`: `A + B = [a]_n` iff `A = [a]_n` and `B = [a]_n`. -/
theorem add_eq_aMat_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) S7} :
    A + B = aMat n ↔ A = aMat n ∧ B = aMat n := by
  rw [← Matrix.ext_iff, ← Matrix.ext_iff, ← Matrix.ext_iff]
  simp only [Matrix.add_apply, constMatS7_apply, S7.add_eq_a_iff, forall_and]

/-- **Proposition 3.2 (2a)**: `[a]_n` is an additive minimal element of `\mathbf{M}_n(S_7)`. -/
theorem eq_aMat_of_add_aMat {n : ℕ} {A : Matrix (Fin n) (Fin n) S7}
    (h : A + aMat n = aMat n) : A = aMat n :=
  (add_eq_aMat_iff.mp h).1

/-- **Proposition 3.2 (2b)**: `[1]_n` is an additive minimal element of `\mathbf{M}_n(S_7)`. -/
theorem eq_oneMat_of_add_oneMat {n : ℕ} {A : Matrix (Fin n) (Fin n) S7}
    (h : A + oneMat n = oneMat n) : A = oneMat n :=
  (add_eq_oneMat_iff.mp h).1

/-- **Proposition 3.2**: Summary of additive extremality, multiplicative absorption, and unit
factorization for `[\infty]_n`, `[a]_n`, and `[1]_n` in `\mathbf{M}_n(S_7)` (`n ≥ 2`). -/
theorem prop3_2 {n : ℕ} [NeZero n] (_hn : 2 ≤ n) :
    (∀ A : Matrix (Fin n) (Fin n) S7,
      A + inftyMat n = inftyMat n ∧ A * inftyMat n = inftyMat n ∧ inftyMat n * A = inftyMat n) ∧
    (∀ A : Matrix (Fin n) (Fin n) S7,
      (A + aMat n = aMat n → A = aMat n) ∧ (A + oneMat n = oneMat n → A = oneMat n)) ∧
    (∀ A B : Matrix (Fin n) (Fin n) S7, A * B = oneMat n → A = oneMat n ∧ B = oneMat n) :=
  ⟨fun A ↦ ⟨add_inftyMat n A, mul_inftyMat n A, inftyMat_mul n A⟩,
   fun _A ↦ ⟨eq_aMat_of_add_aMat, eq_oneMat_of_add_oneMat⟩,
   fun _A _B h ↦ mul_eq_oneMat_iff.mp h⟩

/-- **Proposition 3.3 (1)**: `(AB)_{ij} = 1` iff `A_{ik} = B_{kj} = 1` for all
`k`. -/
theorem matrix_mul_apply_eq_one_iff {n : ℕ} [NeZero n]
    (A B : Matrix (Fin n) (Fin n) S7) (i j : Fin n) :
    (A * B) i j = S7.one ↔ ∀ k : Fin n, A i k = S7.one ∧ B k j = S7.one := by
  rw [AddIdempSemiring.matrix_mul_apply, S7.finsetSum_eq_one_iff Finset.univ_nonempty]
  simp only [Finset.mem_univ, forall_true_left, S7.mul_eq_one_iff]

/-- **Proposition 3.3 (2)**: `(AB)_{ij} = a` iff `{A_{ik}, B_{kj}} = {a, 1}`
for all `k`. -/
theorem matrix_mul_apply_eq_a_iff {n : ℕ} [NeZero n]
    (A B : Matrix (Fin n) (Fin n) S7) (i j : Fin n) :
    (A * B) i j = S7.a ↔
      ∀ k : Fin n, (A i k = S7.one ∧ B k j = S7.a) ∨ (A i k = S7.a ∧ B k j = S7.one) := by
  rw [AddIdempSemiring.matrix_mul_apply, S7.finsetSum_eq_a_iff Finset.univ_nonempty]
  simp only [Finset.mem_univ, forall_true_left, S7.mul_eq_a_iff]

/-- **Corollary 3.4 (1)**: If `AB = C` and every row of `C` contains an entry
equal to `1`, then `A = [1]_n`. -/
theorem eq_oneMat_left_of_forall_row_exists_one {n : ℕ} [NeZero n]
    {A B C : Matrix (Fin n) (Fin n) S7} (hAB : A * B = C)
    (hrow : ∀ i : Fin n, ∃ j : Fin n, C i j = S7.one) :
    A = oneMat n := by
  ext i k
  obtain ⟨j, hj⟩ := hrow i
  rw [← hAB, matrix_mul_apply_eq_one_iff] at hj
  exact (hj k).1

/-- **Corollary 3.4 (2)**: If `AB = C` and every column of `C` contains an
entry equal to `1`, then `B = [1]_n`. -/
theorem eq_oneMat_right_of_forall_col_exists_one {n : ℕ} [NeZero n]
    {A B C : Matrix (Fin n) (Fin n) S7} (hAB : A * B = C)
    (hcol : ∀ j : Fin n, ∃ i : Fin n, C i j = S7.one) :
    B = oneMat n := by
  ext k j
  obtain ⟨i, hi⟩ := hcol j
  rw [← hAB, matrix_mul_apply_eq_one_iff] at hi
  exact (hi k).2

/-- **Corollary 3.4**: If `AB = C` and every row or every column of `C` has an
entry equal to `1`, then `A = [1]_n` or `B = [1]_n`; in particular, an all-`1` row forces
`B = [1]_n` and an all-`1` column forces `A = [1]_n`. -/
theorem corollary3_4 {n : ℕ} [NeZero n] {A B C : Matrix (Fin n) (Fin n) S7} (hAB : A * B = C) :
    ((∀ i : Fin n, ∃ j : Fin n, C i j = S7.one) ∨
      (∀ j : Fin n, ∃ i : Fin n, C i j = S7.one) → A = oneMat n ∨ B = oneMat n) ∧
    ((∃ i₀ : Fin n, ∀ j : Fin n, C i₀ j = S7.one) → B = oneMat n) ∧
    ((∃ j₀ : Fin n, ∀ i : Fin n, C i j₀ = S7.one) → A = oneMat n) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (hrow | hcol)
    · exact Or.inl (eq_oneMat_left_of_forall_row_exists_one hAB hrow)
    · exact Or.inr (eq_oneMat_right_of_forall_col_exists_one hAB hcol)
  · rintro ⟨i₀, hi₀⟩
    exact eq_oneMat_right_of_forall_col_exists_one hAB fun j ↦ ⟨i₀, hi₀ j⟩
  · rintro ⟨j₀, hj₀⟩
    exact eq_oneMat_left_of_forall_row_exists_one hAB fun i ↦ ⟨j₀, hj₀ i⟩

/-- **Proposition 3.5**: If `(ABC)_{ij} = 1` for some `i, j`, then `B = [1]_n`. -/
theorem eq_oneMat_middle_of_mul_mul_apply_eq_one {n : ℕ} [NeZero n]
    {A B C : Matrix (Fin n) (Fin n) S7} {i j : Fin n}
    (h : (A * B * C) i j = S7.one) :
    B = oneMat n := by
  rw [matrix_mul_apply_eq_one_iff] at h
  ext k l
  have hAB : (A * B) i l = S7.one := (h l).1
  rw [matrix_mul_apply_eq_one_iff] at hAB
  exact (hAB k).2

/-- **Proposition 3.6**: If `([1]_n A [1]_n)_{ij} = a` for some `i, j`, then
`A = [a]_n`. -/
theorem eq_aMat_of_oneMat_mul_mul_oneMat_apply_eq_a {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) S7} {i j : Fin n}
    (h : (oneMat n * A * oneMat n) i j = S7.a) :
    A = aMat n := by
  rw [matrix_mul_apply_eq_a_iff] at h
  ext k l
  have h1A : (oneMat n * A) i l = S7.a := by
    rcases h l with ⟨_, h1⟩ | ⟨h2, _⟩
    · simp at h1
    · exact h2
  rw [matrix_mul_apply_eq_a_iff] at h1A
  rcases h1A k with ⟨_, ha⟩ | ⟨h1, _⟩
  · exact ha
  · simp at h1

end MatrixS7Arithmetic

/-! ### Nonfinite Basis Theorem for $\mathbf{M}_n(S_7)$ (Theorem 3.7 & Corollary 3.8) -/

section Theorem3_7

private lemma exists_triple_of_mem_edgeSet {V : Type*} {H : Hypergraph V}
    (hu3 : H.IsUniform 3) {e : Set V} (he : e ∈ E(H)) {v : V} (hv : v ∈ e) :
    ∃ u w : V, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ ({u, v, w} : Set V) = e := by
  classical
  have hfin : e.Finite := Set.finite_of_ncard_ne_zero (by have := (hu3 e he).2; omega)
  have hcard : hfin.toFinset.card = 3 :=
    (Set.ncard_eq_toFinset_card e hfin).symm.trans (hu3 e he).2
  obtain ⟨x, y, z, hxy, hxz, hyz, heq⟩ := Finset.card_eq_three.mp hcard
  have heset : ({x, y, z} : Set V) = e := by
    have hcoe : (({x, y, z} : Finset V) : Set V) = (hfin.toFinset : Set V) :=
      congrArg _ heq.symm
    simpa [Set.Finite.coe_toFinset] using hcoe
  have hv' : v = x ∨ v = y ∨ v = z := by
    rw [← heset] at hv
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hv
  rcases hv' with rfl | rfl | rfl
  · refine ⟨y, z, hxy.symm, hxz, hyz, ?_⟩
    rw [← heset]
    ext a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · exact ⟨x, z, hxy, hyz, hxz, heset⟩
  · refine ⟨x, y, hxz, hyz.symm, hxy, ?_⟩
    rw [← heset]
    ext a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

private lemma edge_triple_natLE_realize {n : ℕ} [NeZero n] {V : Type*}
    (H : Hypergraph V) [Fintype V] [DecidableEq V]
    (hu3 : H.IsUniform 3) (hE : E(H).Nonempty)
    (φ : V → Matrix (Fin n) (Fin n) S7)
    {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (he : ({u, v, w} : Set V) ∈ E(H)) :
    AddIdempSemiring.natLE (φ u * φ v * φ w) ((hypergraphTerm H hu3 hE).realize φ) := by
  rw [AddIdempSemiring.realize_eq_finsetSum_wordSupport]
  have hmem : FreeSemigroup.of u * FreeSemigroup.of v * FreeSemigroup.of w ∈
      (hypergraphTerm H hu3 hE).wordSupport := by
    rw [wordSupport_hypergraphTerm]
    exact (mem_hypergraphWordFinset_iff H _).mpr ⟨u, v, w, huv, hvw, huw, he, rfl⟩
  have hle := AddIdempSemiring.natLE_finsetSum (hypergraphTerm H hu3 hE).wordSupport_nonempty
    (FreeSemigroup.lift φ) hmem
  simpa only [map_mul, FreeSemigroup.lift_of] using hle

private lemma diag_eq_of_triple_mul_apply_eq_a {n : ℕ} [NeZero n]
    {Au Av Aw : Matrix (Fin n) (Fin n) S7} {i j : Fin n}
    (h1 : (Au * Av * Aw) i j = S7.a) (h2 : (Au * Aw * Av) i j = S7.a) (k : Fin n) :
    Av k k = Av j j := by
  rw [matrix_mul_apply_eq_a_iff] at h1 h2
  have hleft : Au i k * Av k k * Aw k j = S7.a := by
    rcases h1 k with ⟨huv, hw⟩ | ⟨huv, hw⟩
    · rw [matrix_mul_apply_eq_one_iff] at huv
      rw [(huv k).1, (huv k).2, hw, S7.one_mul, S7.one_mul]
    · rw [matrix_mul_apply_eq_a_iff] at huv
      rw [hw, S7.mul_one]
      rcases huv k with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv, S7.one_mul]
      · rw [hu, hv, S7.mul_one]
  have hright : Au i k * Aw k j * Av j j = S7.a := by
    rcases h2 j with ⟨huw, hv⟩ | ⟨huw, hv⟩
    · rw [matrix_mul_apply_eq_one_iff] at huw
      rw [(huw k).1, (huw k).2, hv, S7.one_mul, S7.one_mul]
    · rw [matrix_mul_apply_eq_a_iff] at huw
      rw [hv, S7.mul_one]
      rcases huw k with ⟨hu, hw⟩ | ⟨hu, hw⟩
      · rw [hu, hw, S7.one_mul]
      · rw [hu, hw, S7.mul_one]
  have hcomm : (Au i k * Aw k j) * Av k k = (Au i k * Aw k j) * Av j j := by
    calc (Au i k * Aw k j) * Av k k
        = Au i k * (Aw k j * Av k k) := mul_assoc _ _ _
      _ = Au i k * (Av k k * Aw k j) := by rw [mul_comm (Aw k j) (Av k k)]
      _ = Au i k * Av k k * Aw k j := (mul_assoc _ _ _).symm
      _ = S7.a := hleft
      _ = Au i k * Aw k j * Av j j := hright.symm
  refine S7.mul_left_cancel_of_ne_infty hcomm ?_
  rw [hcomm, hright]
  decide

private lemma case3_subcase31_edge_coloring {n : ℕ} [NeZero n]
    {Au Av Aw : Matrix (Fin n) (Fin n) S7} {i j : Fin n}
    (huvw : (Au * Av * Aw) i j = S7.a)
    (hvuw : (Av * Au * Aw) i j = S7.a)
    (huwv : (Au * Aw * Av) i j = S7.a)
    (hAv_ne_infty : ∀ k l : Fin n, Av k l ≠ S7.infty)
    (hAu_ne_infty : ∀ k l : Fin n, Au k l ≠ S7.infty)
    (hAv_diag : ∀ k : Fin n, Av k k = Av j j)
    (hAu_diag : ∀ k : Fin n, Au k k = Au j j)
    {s : Fin n} (hs : Aw s j = S7.a) :
    Au = oneMat n ∧ Av = oneMat n ∧ Aw = aMat n := by
  have h1 : (Au * Av) i s = S7.one := by
    have h := (matrix_mul_apply_eq_a_iff (Au * Av) Aw i j).mp huvw s
    rcases h with ⟨huv, _⟩ | ⟨_, hw1⟩
    · exact huv
    · rw [hs] at hw1; cases hw1
  have h2 : (Av * Au) i s = S7.one := by
    have h := (matrix_mul_apply_eq_a_iff (Av * Au) Aw i j).mp hvuw s
    rcases h with ⟨hvu, _⟩ | ⟨_, hw1⟩
    · exact hvu
    · rw [hs] at hw1; cases hw1
  have hAv_one : Av = oneMat n := by
    have hrow : ∀ p : Fin n, Au i p = S7.one :=
      fun p ↦ ((matrix_mul_apply_eq_one_iff Au Av i s).mp h1 p).1
    have hcol : ∀ p : Fin n, Av p s = S7.one :=
      fun p ↦ ((matrix_mul_apply_eq_one_iff Au Av i s).mp h1 p).2
    have hdiag1 : ∀ l : Fin n, Av l l = S7.one := by
      intro l
      rw [hAv_diag l, ← hAv_diag s, hcol s]
    ext k l
    by_contra hne
    have hka : Av k l = S7.a := by
      have hni := hAv_ne_infty k l
      cases hval : Av k l <;> simp_all
    have huvl : (Au * Av) i l ≠ S7.infty := by
      have h := (matrix_mul_apply_eq_a_iff (Au * Av) Aw i j).mp huvw l
      rcases h with ⟨h1', _⟩ | ⟨ha', _⟩
      · rw [h1']; decide
      · rw [ha']; decide
    rw [AddIdempSemiring.matrix_mul_apply, S7.finsetSum_ne_infty_iff Finset.univ_nonempty] at huvl
    rcases huvl with hall1 | halla
    · have hk := hall1 k (Finset.mem_univ k)
      rw [hrow k, hka, S7.one_mul] at hk
      cases hk
    · have hl := halla l (Finset.mem_univ l)
      rw [hrow l, hdiag1 l, S7.one_mul] at hl
      cases hl
  have hAu_one : Au = oneMat n := by
    have hrow : ∀ p : Fin n, Av i p = S7.one :=
      fun p ↦ ((matrix_mul_apply_eq_one_iff Av Au i s).mp h2 p).1
    have hcol : ∀ p : Fin n, Au p s = S7.one :=
      fun p ↦ ((matrix_mul_apply_eq_one_iff Av Au i s).mp h2 p).2
    have hdiag1 : ∀ l : Fin n, Au l l = S7.one := by
      intro l
      rw [hAu_diag l, ← hAu_diag s, hcol s]
    ext k l
    by_contra hne
    have hka : Au k l = S7.a := by
      have hni := hAu_ne_infty k l
      cases hval : Au k l <;> simp_all
    have hvul : (Av * Au) i l ≠ S7.infty := by
      have h := (matrix_mul_apply_eq_a_iff (Av * Au) Aw i j).mp hvuw l
      rcases h with ⟨h1', _⟩ | ⟨ha', _⟩
      · rw [h1']; decide
      · rw [ha']; decide
    rw [AddIdempSemiring.matrix_mul_apply, S7.finsetSum_ne_infty_iff Finset.univ_nonempty] at hvul
    rcases hvul with hall1 | halla
    · have hk := hall1 k (Finset.mem_univ k)
      rw [hrow k, hka, S7.one_mul] at hk
      cases hk
    · have hl := halla l (Finset.mem_univ l)
      rw [hrow l, hdiag1 l, S7.one_mul] at hl
      cases hl
  have hAw_a : Aw = aMat n := by
    have h := huwv
    rw [hAu_one, hAv_one] at h
    exact eq_aMat_of_oneMat_mul_mul_oneMat_apply_eq_a h
  exact ⟨hAu_one, hAv_one, hAw_a⟩

/-- **Theorem 3.7 (Identity step)**: For any `n ≥ 2` and any finite `3`-uniform hypergraph `H` that
is not `2`-colorable and has no isolated vertices, `\mathbf{M}_n(S_7)` satisfies the identity
`\mathbf{t}_H \approx \mathbf{t}_H + x_{v_0}` for every `v_0 \in V(H)`. -/
theorem matrixS7_satisfies_hypergraphTerm_add_var {n : ℕ} [NeZero n] (_hn : 2 ≤ n)
    {V : Type*} [Fintype V] [DecidableEq V] {H : Hypergraph V}
    (hu3 : H.IsUniform 3) (hE : E(H).Nonempty) (hnoiso : ⋃₀ E(H) = V(H))
    (hnot2 : ¬ H.IsTwoColorable) {v₀ : V} (hv₀ : v₀ ∈ V(H)) :
    SatisfiesEquation (Matrix (Fin n) (Fin n) S7)
      (hypergraphTerm H hu3 hE)
      (AddIdempSemiring.addTerm (hypergraphTerm H hu3 hE) (.var v₀)) := by
  rw [satisfiesEquation_iff]
  intro φ
  rw [AddIdempSemiring.realize_addTerm, Term.realize_var]
  set T : Matrix (Fin n) (Fin n) S7 := (hypergraphTerm H hu3 hE).realize φ
  by_cases hcase1 : ∀ i j : Fin n, T i j = S7.infty
  · have hT : T = inftyMat n := Matrix.ext hcase1
    rw [hT, inftyMat_add]
  · by_cases hcase2 : ∃ i j : Fin n, T i j = S7.one
    · obtain ⟨i, j, hTij⟩ := hcase2
      have hedge1 : ∀ {u v w : V}, u ≠ v → v ≠ w → u ≠ w → ({u, v, w} : Set V) ∈ E(H) →
          φ v = oneMat n := by
        intro u v w huv hvw huw he
        have hle := AddIdempSemiring.matrix_natLE_iff.mp
          (edge_triple_natLE_realize H hu3 hE φ huv hvw huw he) i j
        change (φ u * φ v * φ w) i j + T i j = T i j at hle
        rw [hTij, S7.add_eq_one_iff] at hle
        exact eq_oneMat_middle_of_mul_mul_apply_eq_one hle.1
      have hTv₀ : φ v₀ = oneMat n := by
        have hv₀' : v₀ ∈ ⋃₀ E(H) := hnoiso.symm ▸ hv₀
        obtain ⟨e, he, hv₀e⟩ := hv₀'
        obtain ⟨u, w, huv, hvw, huw, heq⟩ := exists_triple_of_mem_edgeSet hu3 he hv₀e
        exact hedge1 huv hvw huw (heq.symm ▸ he)
      have hT : T = oneMat n := by
        have hz_eq_one : ∀ z ∈ (hypergraphTerm H hu3 hE).wordSupport,
            FreeSemigroup.lift φ z = oneMat n := by
          intro z hz
          rw [wordSupport_hypergraphTerm] at hz
          obtain ⟨u, v, w, huv, hvw, huw, he, rfl⟩ := (mem_hypergraphWordFinset_iff H z).mp hz
          have he2 : ({v, w, u} : Set V) ∈ E(H) := by
            convert he using 1; ext a; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          have he3 : ({w, u, v} : Set V) ∈ E(H) := by
            convert he using 1; ext a; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          have hu : φ u = oneMat n := hedge1 (v := u) huw.symm huv hvw.symm he3
          have hv : φ v = oneMat n := hedge1 (v := v) huv hvw huw he
          have hw : φ w = oneMat n := hedge1 (v := w) hvw huw.symm huv.symm he2
          simp only [map_mul, FreeSemigroup.lift_of, hu, hv, hw, constMatS7_def,
            ← Matrix.constMat_mul, S7.one_mul]
        dsimp only [T]
        rw [AddIdempSemiring.realize_eq_finsetSum_wordSupport]
        refine AddIdempSemiring.natLE_antisymm
          ((AddIdempSemiring.finsetSum_natLE_iff
            (hypergraphTerm H hu3 hE).wordSupport_nonempty (FreeSemigroup.lift φ)).mpr
              fun z hz ↦ hz_eq_one z hz ▸ AddIdempSemiring.natLE_refl _) ?_
        obtain ⟨z₀, hz₀⟩ := (hypergraphTerm H hu3 hE).wordSupport_nonempty
        simpa only [hz_eq_one z₀ hz₀] using AddIdempSemiring.natLE_finsetSum
          (hypergraphTerm H hu3 hE).wordSupport_nonempty (FreeSemigroup.lift φ) hz₀
      rw [hT, hTv₀, AddIdempSemiring.add_self]
    · exfalso
      push Not at hcase1 hcase2
      obtain ⟨i, hne_inf⟩ := hcase1
      obtain ⟨j, hTij_inf⟩ := hne_inf
      have hTij_one : T i j ≠ S7.one := hcase2 i j
      have hTij : T i j = S7.a := by
        cases hval : T i j <;> simp_all
      have hedge_a : ∀ {u v w : V}, u ≠ v → v ≠ w → u ≠ w → ({u, v, w} : Set V) ∈ E(H) →
          (φ u * φ v * φ w) i j = S7.a := by
        intro u v w huv hvw huw he
        have hle := AddIdempSemiring.matrix_natLE_iff.mp
          (edge_triple_natLE_realize H hu3 hE φ huv hvw huw he) i j
        change (φ u * φ v * φ w) i j + T i j = T i j at hle
        rw [hTij, S7.add_eq_a_iff] at hle
        exact hle.1
      have hne_infty : ∀ {x : V}, x ∈ V(H) → ∀ k l : Fin n, φ x k l ≠ S7.infty := by
        intro x hx k l
        have hx' : x ∈ ⋃₀ E(H) := hnoiso.symm ▸ hx
        obtain ⟨e, he, hxe⟩ := hx'
        obtain ⟨u, w, huv, hvw, huw, heq⟩ := exists_triple_of_mem_edgeSet hu3 he hxe
        have ha := hedge_a huv hvw huw (heq.symm ▸ he)
        have h1 := (matrix_mul_apply_eq_a_iff (φ u * φ x) (φ w) i j).mp ha l
        have huv_ni : (φ u * φ x) i l ≠ S7.infty := by
          rcases h1 with ⟨h1', _⟩ | ⟨ha', _⟩
          · rw [h1']; decide
          · rw [ha']; decide
        rw [AddIdempSemiring.matrix_mul_apply,
          S7.finsetSum_ne_infty_iff Finset.univ_nonempty] at huv_ni
        intro hinf
        rcases huv_ni with hall1 | halla
        · have hk := hall1 k (Finset.mem_univ k)
          rw [hinf, S7.mul_infty] at hk
          cases hk
        · have hk := halla k (Finset.mem_univ k)
          rw [hinf, S7.mul_infty] at hk
          cases hk
      have hdiag : ∀ {x : V}, x ∈ V(H) → ∀ k : Fin n, φ x k k = φ x j j := by
        intro x hx k
        have hx' : x ∈ ⋃₀ E(H) := hnoiso.symm ▸ hx
        obtain ⟨e, he, hxe⟩ := hx'
        obtain ⟨u, w, huv, hvw, huw, heq⟩ := exists_triple_of_mem_edgeSet hu3 he hxe
        have he1 : ({u, x, w} : Set V) ∈ E(H) := heq.symm ▸ he
        have he2 : ({u, w, x} : Set V) ∈ E(H) := by
          convert he1 using 1; ext a; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        exact diag_eq_of_triple_mul_apply_eq_a
          (hedge_a huv hvw huw he1) (hedge_a huw hvw.symm huv he2) k
      by_cases hsub31 : ∀ e ∈ E(H), ∃ x ∈ e, ∃ s : Fin n, φ x s j = S7.a
      · apply hnot2
        refine ⟨fun x ↦ decide (φ x = aMat n), fun e he ↦ ?_⟩
        obtain ⟨x, hxe, s, hs⟩ := hsub31 e he
        obtain ⟨u, v, hux, hxv, huv, heq⟩ := exists_triple_of_mem_edgeSet hu3 he hxe
        have he1 : ({u, v, x} : Set V) ∈ E(H) := by
          convert he using 1; rw [← heq]; ext a
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        have he2 : ({v, u, x} : Set V) ∈ E(H) := by
          convert he using 1; rw [← heq]; ext a
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        have he3 : ({u, x, v} : Set V) ∈ E(H) := heq.symm ▸ he
        have ⟨hu1, _, hx_a⟩ := case3_subcase31_edge_coloring
          (hedge_a huv hxv.symm hux he1) (hedge_a huv.symm hux hxv.symm he2)
          (hedge_a hux hxv huv he3)
          (hne_infty (H.mem_vertexSet_of_mem_edgeSet he1 (by simp)))
          (hne_infty (H.mem_vertexSet_of_mem_edgeSet he1 (by simp)))
          (hdiag (H.mem_vertexSet_of_mem_edgeSet he1 (by simp)))
          (hdiag (H.mem_vertexSet_of_mem_edgeSet he1 (by simp))) hs
        have hu_mem : u ∈ e := by rw [← heq]; simp
        refine ⟨u, hu_mem, x, hxe, ?_⟩
        have hne_mat : oneMat n ≠ aMat n := fun h ↦ by
          have h0 := congrFun (congrFun h 0) 0
          simp only [constMatS7_apply] at h0
          cases h0
        simp [hu1, hx_a, hne_mat]
      · push Not at hsub31
        obtain ⟨e, he, hno_a⟩ := hsub31
        have hfin : e.Finite := Set.toFinite e
        have hcard : hfin.toFinset.card = 3 :=
          (Set.ncard_eq_toFinset_card e hfin).symm.trans (hu3 e he).2
        obtain ⟨u, v, w, huv, huw, hvw, heq⟩ := Finset.card_eq_three.mp hcard
        have heset : ({u, v, w} : Set V) = e := by
          have hcoe : (({u, v, w} : Finset V) : Set V) = (hfin.toFinset : Set V) :=
            congrArg _ heq.symm
          simpa [Set.Finite.coe_toFinset] using hcoe
        have hu_mem : u ∈ e := by rw [← heset]; simp
        have hv_mem : v ∈ e := by rw [← heset]; simp
        have hw_mem : w ∈ e := by rw [← heset]; simp
        have hcol1 : ∀ {x : V}, x ∈ e → ∀ s : Fin n, φ x s j = S7.one := by
          intro x hxe s
          have hni := hne_infty (H.mem_vertexSet_of_mem_edgeSet he hxe) s j
          have hna := hno_a x hxe s
          cases hval : φ x s j <;> simp_all
        have ha_uvw := hedge_a huv hvw huw (heset.symm ▸ he)
        have huv_a : (φ u * φ v) i i = S7.a := by
          have h := (matrix_mul_apply_eq_a_iff (φ u * φ v) (φ w) i j).mp ha_uvw i
          rcases h with ⟨_, hwa⟩ | ⟨huva, _⟩
          · rw [hcol1 hw_mem i] at hwa; cases hwa
          · exact huva
        have hu_ii : φ u i i = S7.one := by
          rw [hdiag (H.mem_vertexSet_of_mem_edgeSet he hu_mem) i, hcol1 hu_mem j]
        have hv_ii : φ v i i = S7.one := by
          rw [hdiag (H.mem_vertexSet_of_mem_edgeSet he hv_mem) i, hcol1 hv_mem j]
        have hcontra := (matrix_mul_apply_eq_a_iff (φ u) (φ v) i i).mp huv_a i
        rcases hcontra with ⟨_, hv_a⟩ | ⟨hu_a, _⟩
        · rw [hv_ii] at hv_a; cases hv_a
        · rw [hu_ii] at hu_a; cases hu_a

/-- Every variety `𝒱 \subseteq \mathsf{V}(\mathbf{M}_n(S_7))` (`n ≥ 2`) satisfies the hypergraph
absorption identity `\mathbf{t}_H \approx \mathbf{t}_H + x_{v_0}` for every finite `3`-uniform
non-`2`-colorable hypergraph `H` without isolated vertices. -/
theorem hypergraphTerm_add_var_holds_of_subset_variety_matrixS7
    {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {𝒱 : Set (Bundled.{0} addIdempSemiring.Structure)}
    (h𝒱_sub : 𝒱 ⊆ AddIdempSemiring.variety (Matrix (Fin n) (Fin n) S7)) :
    ∀ (m : ℕ), 2 ≤ m →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (H : Hypergraph V)
        (hu3 : H.IsUniform 3) (hE : E(H).Nonempty),
        ¬ H.IsTwoColorable →
        ((3 * (3 * m).choose 2 : ℕ) : ℕ∞) < H.egirth →
        (∀ v : V, ∃ e ∈ E(H), v ∈ e) →
        ∃ v₀ : V, ∀ A ∈ 𝒱,
          SatisfiesEquation A (hypergraphTerm H hu3 hE)
            (AddIdempSemiring.addTerm (hypergraphTerm H hu3 hE) (Term.var v₀)) := by
  intro m _hm V _ _ H hu3 hE hnot2 _hgirth hnoiso
  have hnoiso' : ⋃₀ E(H) = V(H) := by
    ext v
    simp only [Set.mem_sUnion]
    exact ⟨fun ⟨e, he, hv⟩ ↦ H.mem_vertexSet_of_mem_edgeSet he hv, fun _ ↦ hnoiso v⟩
  obtain ⟨e, he⟩ := id hE
  have hfin : e.Finite := Set.finite_of_ncard_ne_zero (by have := (hu3 e he).2; omega)
  have hcard : hfin.toFinset.card = 3 :=
    (Set.ncard_eq_toFinset_card e hfin).symm.trans (hu3 e he).2
  obtain ⟨v₀, _⟩ := Finset.card_pos.mp (by omega : 0 < hfin.toFinset.card)
  refine ⟨v₀, fun A hA ↦ ?_⟩
  have hv₀V : v₀ ∈ V(H) := hnoiso' ▸ (let ⟨e', he', hv₀e⟩ := hnoiso v₀; ⟨e', he', hv₀e⟩)
  have hmat := matrixS7_satisfies_hypergraphTerm_add_var hn hu3 hE hnoiso' hnot2 hv₀V
  have hA_var := h𝒱_sub hA
  rw [AddIdempSemiring.mem_variety_iff] at hA_var
  let eqV : addIdempSemiring.FinEquation :=
    ⟨Fintype.card V,
      (hypergraphTerm H hu3 hE).relabel (Fintype.equivFin V),
      (AddIdempSemiring.addTerm (hypergraphTerm H hu3 hE) (Term.var v₀)).relabel
        (Fintype.equivFin V)⟩
  have hmat_fin : SatisfiesEquation (Matrix (Fin n) (Fin n) S7) eqV.2.1 eqV.2.2 := by
    rw [satisfiesEquation_iff] at hmat ⊢
    intro v
    simp only [eqV, Term.realize_relabel]
    exact hmat (v ∘ Fintype.equivFin V)
  have hA_fin := hA_var eqV hmat_fin
  rw [satisfiesEquation_iff] at hA_fin ⊢
  intro v
  have h := hA_fin (v ∘ (Fintype.equivFin V).symm)
  simp only [eqV, Term.realize_relabel] at h
  have hv_eq : (v ∘ (Fintype.equivFin V).symm) ∘ Fintype.equivFin V = v :=
    funext fun x ↦ by simp
  rwa [hv_eq] at h

/-- **Theorem 3.7**: Every variety in
`[\mathsf{V}(S_c(abc)), \mathsf{V}(\mathbf{M}_n(S_7))]` (`n ≥ 2`) is nonfinitely based. -/
theorem theorem3_7
    {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {𝒱 : Set (Bundled.{0} addIdempSemiring.Structure)}
    (h𝒱_var : IsEquationalVariety 𝒱)
    (h𝒱_lo : AddIdempSemiring.variety AddIdempSemiring.ScABC ⊆ 𝒱)
    (h𝒱_hi : 𝒱 ⊆ AddIdempSemiring.variety (Matrix (Fin n) (Fin n) S7)) :
    ¬ IsFinitelyBasedClass 𝒱 := by
  classical
  let Hseq : ∀ m : ℕ, Hypergraph (Fin (Fintype.card
      V((Hypergraph.exists_justNonTwoColorable_threeUniform_egirth_gt
        (3 * (3 * m).choose 2)).choose_spec.choose))) := fun m ↦
    let hEx := Hypergraph.exists_justNonTwoColorable_threeUniform_egirth_gt (3 * (3 * m).choose 2)
    let H₀ := hEx.choose_spec.choose
    H₀.transportToUniv (Fintype.equivFin V(H₀))
  have hu3Seq : ∀ m, 2 ≤ m → (Hseq m).IsUniform 3 := fun m _ ↦ by
    let hEx := Hypergraph.exists_justNonTwoColorable_threeUniform_egirth_gt (3 * (3 * m).choose 2)
    let H₀ := hEx.choose_spec.choose
    exact (H₀.transportToUnivIso (Fintype.equivFin V(H₀))).isUniform
      hEx.choose_spec.choose_spec.2.2.1
  have hnot2Seq : ∀ m, 2 ≤ m → ¬ (Hseq m).IsTwoColorable := fun m _ h ↦ by
    let hEx := Hypergraph.exists_justNonTwoColorable_threeUniform_egirth_gt (3 * (3 * m).choose 2)
    let H₀ := hEx.choose_spec.choose
    exact hEx.choose_spec.choose_spec.2.2.2.2.1
      ((H₀.transportToUnivIso (Fintype.equivFin V(H₀))).isTwoColorable_iff.mpr h)
  have hgirthSeq : ∀ m, 2 ≤ m → ((3 * (3 * m).choose 2 : ℕ) : ℕ∞) < (Hseq m).egirth :=
    fun m _ ↦ by
      let hEx := Hypergraph.exists_justNonTwoColorable_threeUniform_egirth_gt (3 * (3 * m).choose 2)
      let H₀ := hEx.choose_spec.choose
      exact (H₀.transportToUnivIso (Fintype.equivFin V(H₀))).egirth_eq ▸
        hEx.choose_spec.choose_spec.2.2.2.1
  have hnoisoSeq : ∀ m, 2 ≤ m →
      ∀ v : Fin (Fintype.card V((Hypergraph.exists_justNonTwoColorable_threeUniform_egirth_gt
        (3 * (3 * m).choose 2)).choose_spec.choose)), ∃ e ∈ E(Hseq m), v ∈ e := fun m _ v ↦ by
    let hEx := Hypergraph.exists_justNonTwoColorable_threeUniform_egirth_gt (3 * (3 * m).choose 2)
    let H₀ := hEx.choose_spec.choose
    let eV := Fintype.equivFin V(H₀)
    let φIso := H₀.transportToUnivIso eV
    have hv₀ : (eV.symm v).1 ∈ ⋃₀ E(H₀) := hEx.choose_spec.choose_spec.2.1.symm ▸ (eV.symm v).2
    obtain ⟨e₀, he₀, hve₀⟩ := Set.mem_sUnion.mp hv₀
    refine ⟨φIso.mapSet e₀, φIso.mapSet_mem_edgeSet he₀, ?_⟩
    have hv_eq : φIso.toEquiv (eV.symm v) = v := Equiv.apply_symm_apply eV v
    exact hv_eq ▸ φIso.apply_mem_mapSet_iff.mpr hve₀
  have hESeq : ∀ m, 2 ≤ m → E(Hseq m).Nonempty := fun m hm ↦ by
    let hEx := Hypergraph.exists_justNonTwoColorable_threeUniform_egirth_gt (3 * (3 * m).choose 2)
    let H₀ := hEx.choose_spec.choose
    obtain ⟨v₀⟩ := hEx.choose_spec.choose_spec.1
    obtain ⟨e, he, _⟩ := hnoisoSeq m hm (Fintype.equivFin V(H₀) ⟨v₀, ‹_›⟩)
    exact ⟨e, he⟩
  exact gaoJacksonRen_hypergraph_criterion _ Hseq hu3Seq hESeq hnot2Seq hgirthSeq hnoisoSeq
    𝒱 h𝒱_var (h𝒱_lo (AddIdempSemiring.mem_variety_iff.mpr fun _ h ↦ h))
    (fun m hm ↦ hypergraphTerm_add_var_holds_of_subset_variety_matrixS7 hn h𝒱_hi m hm (Hseq m)
      (hu3Seq m hm) (hESeq m hm) (hnot2Seq m hm) (hgirthSeq m hm) (hnoisoSeq m hm))

/-- **Theorem 3.7 (Matrix specialization)**: `\mathbf{M}_n(S_7)` (`n ≥ 2`) is nonfinitely based. -/
theorem not_isFinitelyBased_matrixS7
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ¬ IsFinitelyBased addIdempSemiring (Matrix (Fin n) (Fin n) S7) := by
  rw [AddIdempSemiring.isFinitelyBased_iff_isFinitelyBasedClass_variety]
  exact theorem3_7 hn
    (AddIdempSemiring.isEquationalVariety_variety _)
    (variety_scABC_subset_S7.trans (AddIdempSemiring.variety_subset_matrix_fin n S7))
    (Set.Subset.refl _)

/-- **Corollary 3.8 (Interval)**: Every variety in
`[\mathsf{V}(S_7), \mathsf{V}(\mathbf{M}_n(S_7))]` (`n ≥ 2`) is nonfinitely based. -/
theorem corollary3_8_interval
    {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {𝒱 : Set (Bundled.{0} addIdempSemiring.Structure)}
    (h𝒱_var : IsEquationalVariety 𝒱)
    (h𝒱_lo : AddIdempSemiring.variety S7 ⊆ 𝒱)
    (h𝒱_hi : 𝒱 ⊆ AddIdempSemiring.variety (Matrix (Fin n) (Fin n) S7)) :
    ¬ IsFinitelyBasedClass 𝒱 :=
  theorem3_7 hn h𝒱_var (variety_scABC_subset_S7.trans h𝒱_lo) h𝒱_hi

private lemma finsetSum_fin2 {S : Type*} [AddIdempSemiring S] (f : Fin 2 → S) :
    AddIdempSemiring.finsetSum Finset.univ Finset.univ_nonempty f = f 0 + f 1 := by
  refine AddIdempSemiring.natLE_antisymm ?_ ?_
  · refine (AddIdempSemiring.finsetSum_natLE_iff Finset.univ_nonempty f).mpr fun i _ ↦ ?_
    fin_cases i
    · exact AddIdempSemiring.natLE_add_left _ _
    · exact AddIdempSemiring.natLE_add_right _ _
  · exact AddIdempSemiring.add_natLE_iff.mpr
      ⟨AddIdempSemiring.natLE_finsetSum Finset.univ_nonempty f (Finset.mem_univ 0),
       AddIdempSemiring.natLE_finsetSum Finset.univ_nonempty f (Finset.mem_univ 1)⟩

/-- `S_7` satisfies the commutativity identity `xy \approx yx`. -/
theorem satisfiesEquation_S7_mul_comm :
    SatisfiesEquation S7
      (AddIdempSemiring.mulTerm (.var (0 : Fin 2)) (.var (1 : Fin 2)))
      (AddIdempSemiring.mulTerm (.var (1 : Fin 2)) (.var (0 : Fin 2))) := by
  rw [satisfiesEquation_iff]
  intro v
  simp only [AddIdempSemiring.realize_mulTerm, Term.realize_var]
  exact S7.instCommSemigroup.mul_comm (v 0) (v 1)

/-- `\mathbf{M}_2(S_7)` fails the commutativity identity `xy \approx yx`. -/
theorem not_satisfiesEquation_matrix2_S7_mul_comm :
    ¬ SatisfiesEquation (Matrix (Fin 2) (Fin 2) S7)
      (AddIdempSemiring.mulTerm (.var (0 : Fin 2)) (.var (1 : Fin 2)))
      (AddIdempSemiring.mulTerm (.var (1 : Fin 2)) (.var (0 : Fin 2))) := by
  rw [satisfiesEquation_iff]
  push Not
  let A : Matrix (Fin 2) (Fin 2) S7 := Matrix.of fun i _ ↦ if i = 0 then S7.one else S7.infty
  let B : Matrix (Fin 2) (Fin 2) S7 := Matrix.of fun _ j ↦ if j = 0 then S7.one else S7.infty
  refine ⟨fun x ↦ if x = 0 then A else B, fun h ↦ ?_⟩
  simp only [AddIdempSemiring.realize_mulTerm, Term.realize_var, ↓reduceIte,
    Fin.one_eq_zero_iff] at h
  have h00 := congrFun (congrFun h 0) 0
  simp only [AddIdempSemiring.matrix_mul_apply, finsetSum_fin2, Matrix.of_apply,
    ↓reduceIte, Fin.one_eq_zero_iff, A, B] at h00
  cases h00

/-- **Corollary 3.8 (Strict inclusion and ascending chain)**:
`\mathsf{V}(S_7) \subset \mathsf{V}(\mathbf{M}_2(S_7))` and
`\mathsf{V}(\mathbf{M}_n(S_7)) \subseteq \mathsf{V}(\mathbf{M}_{n+1}(S_7))` for all `n ≥ 2`. -/
theorem corollary3_8_chain :
    AddIdempSemiring.variety S7 ⊂ AddIdempSemiring.variety (Matrix (Fin 2) (Fin 2) S7) ∧
    ∀ n : ℕ, [NeZero n] → 2 ≤ n →
      AddIdempSemiring.variety (Matrix (Fin n) (Fin n) S7) ⊆
        AddIdempSemiring.variety (Matrix (Fin (n + 1)) (Fin (n + 1)) S7) := by
  refine ⟨⟨AddIdempSemiring.variety_subset_matrix_fin 2 S7, fun hsub ↦ ?_⟩, fun n _ _ ↦ ?_⟩
  · have hmem : AddIdempSemiring.bundled (Matrix (Fin 2) (Fin 2) S7) ∈
        AddIdempSemiring.variety S7 := hsub (AddIdempSemiring.mem_variety_iff.mpr fun _ h ↦ h)
    rw [AddIdempSemiring.mem_variety_iff] at hmem
    exact not_satisfiesEquation_matrix2_S7_mul_comm
      (hmem ⟨2, AddIdempSemiring.mulTerm (.var 0) (.var 1),
        AddIdempSemiring.mulTerm (.var 1) (.var 0)⟩ satisfiesEquation_S7_mul_comm)
  · exact AddIdempSemiring.variety_matrix_succ_subset n S7

end Theorem3_7

/-! ### Nonfinite Basis Property of $S_{(5,5158)}$ (Corollary 3.9) -/

section Corollary3_9

/-- Canonical embedding `S_7 \hookrightarrow S_{(5,5158)}` onto `{e1, e4, e5}`. -/
def s7ToS5_5158 : S7 ↪[addIdempSemiring] S5_5158 :=
  AddIdempSemiring.mkEmbeddingOfFun
    (fun | .one => .e4 | .a => .e5 | .infty => .e1)
    (fun x y h ↦ by cases x <;> cases y <;> simp_all)
    (fun x y ↦ by cases x <;> cases y <;> rfl)
    (fun x y ↦ by cases x <;> cases y <;> rfl)

/-- `\mathsf{V}(S_7) \subseteq \mathsf{V}(S_{(5,5158)})`. -/
theorem variety_S7_subset_S5_5158 :
    AddIdempSemiring.variety S7 ⊆ AddIdempSemiring.variety S5_5158 := by
  intro A hA
  rw [AddIdempSemiring.mem_variety_iff] at hA ⊢
  intro eq heq
  exact hA eq (s7ToS5_5158.satisfiesEquation heq)

/-- The `2 × 2` matrix `A = \begin{bmatrix} a & a \\ \infty & \infty \end{bmatrix}` over `S_7`. -/
def matA2S7 : Matrix (Fin 2) (Fin 2) S7 :=
  Matrix.of fun i _ ↦ if i = 0 then S7.a else S7.infty

/-- The `2 × 2` matrix `B = \begin{bmatrix} 1 & \infty \\ 1 & \infty \end{bmatrix}` over `S_7`. -/
def matB2S7 : Matrix (Fin 2) (Fin 2) S7 :=
  Matrix.of fun _ j ↦ if j = 0 then S7.one else S7.infty

/-- Product carrier `(\mathbf{M}_2(S_7))^3` used to embed `S_{(5,5158)}`. -/
abbrev Matrix2S7Cube : Type :=
  Matrix (Fin 2) (Fin 2) S7 × Matrix (Fin 2) (Fin 2) S7 × Matrix (Fin 2) (Fin 2) S7

/-- Explicit injective map `S_{(5,5158)} \to (\mathbf{M}_2(S_7))^3`. -/
def s5_5158ToMatrix2S7CubeFun : S5_5158 → Matrix2S7Cube
  | .e1 => (inftyMat 2, inftyMat 2, inftyMat 2)
  | .e2 => (matA2S7, inftyMat 2, inftyMat 2)
  | .e3 => (inftyMat 2, matB2S7, inftyMat 2)
  | .e4 => (oneMat 2, oneMat 2, oneMat 2)
  | .e5 => (aMat 2, inftyMat 2, aMat 2)

/-- `s5_5158ToMatrix2S7CubeFun` is injective. -/
theorem s5_5158ToMatrix2S7CubeFun_injective :
    Function.Injective s5_5158ToMatrix2S7CubeFun := by
  intro x y h
  cases x <;> cases y <;> simp only [s5_5158ToMatrix2S7CubeFun, Prod.mk.injEq] at h <;>
    first | rfl | exfalso
  all_goals
    rcases h with ⟨h1, h2, _⟩
    first
    | exact absurd (congrFun (congrFun h1 0) 0) (by decide)
    | exact absurd (congrFun (congrFun h1 1) 0) (by decide)
    | exact absurd (congrFun (congrFun h2 0) 0) (by decide)

/-- `s5_5158ToMatrix2S7CubeFun` preserves addition. -/
theorem s5_5158ToMatrix2S7CubeFun_add (x y : S5_5158) :
    s5_5158ToMatrix2S7CubeFun (x + y) =
      s5_5158ToMatrix2S7CubeFun x + s5_5158ToMatrix2S7CubeFun y := by
  cases x <;> cases y <;>
    simp only [s5_5158ToMatrix2S7CubeFun, Prod.mk_add_mk] <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

private lemma s5_5158_mul_eq_ite (x y : S5_5158) :
    x * y =
      if x = .e4 ∧ (y = .e3 ∨ y = .e4 ∨ y = .e5) then y
      else if y = .e4 ∧ (x = .e2 ∨ x = .e5) then x
      else .e1 := by
  cases x <;> cases y <;> rfl

/-- `s5_5158ToMatrix2S7CubeFun` preserves multiplication. -/
theorem s5_5158ToMatrix2S7CubeFun_mul (x y : S5_5158) :
    s5_5158ToMatrix2S7CubeFun (x * y) =
      s5_5158ToMatrix2S7CubeFun x * s5_5158ToMatrix2S7CubeFun y := by
  rw [s5_5158_mul_eq_ite]
  cases x <;> cases y <;>
    simp only [↓reduceIte, and_self, or_true, and_true, and_false, or_false,
      reduceCtorEq, s5_5158ToMatrix2S7CubeFun, Prod.mk_mul_mk] <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [AddIdempSemiring.matrix_mul_apply, finsetSum_fin2, matA2S7, matB2S7]

private lemma realize_term_s5_5158ToMatrix2S7CubeFun {α : Type*}
    (t : addIdempSemiring.Term α) (v : α → S5_5158) :
    s5_5158ToMatrix2S7CubeFun (t.realize v) =
      t.realize (fun i ↦ s5_5158ToMatrix2S7CubeFun (v i)) := by
  induction t using AddIdempSemiring.term_ind with
  | var _ => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    rw [AddIdempSemiring.realize_addTerm, AddIdempSemiring.realize_addTerm,
      s5_5158ToMatrix2S7CubeFun_add, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ =>
    rw [AddIdempSemiring.realize_mulTerm, AddIdempSemiring.realize_mulTerm,
      s5_5158ToMatrix2S7CubeFun_mul, ih₁, ih₂]

/-- `\mathsf{V}(S_{(5,5158)}) \subseteq \mathsf{V}(\mathbf{M}_2(S_7))`. -/
theorem variety_S5_5158_subset_matrix2_S7 :
    AddIdempSemiring.variety S5_5158 ⊆
      AddIdempSemiring.variety (Matrix (Fin 2) (Fin 2) S7) := by
  intro A hA
  rw [AddIdempSemiring.mem_variety_iff] at hA ⊢
  intro eq heq
  apply hA eq
  have hprod : SatisfiesEquation Matrix2S7Cube eq.2.1 eq.2.2 :=
    FirstOrder.Language.SatisfiesEquation.prod heq
      (FirstOrder.Language.SatisfiesEquation.prod heq heq)
  rw [satisfiesEquation_iff] at hprod ⊢
  intro v
  apply s5_5158ToMatrix2S7CubeFun_injective
  rw [realize_term_s5_5158ToMatrix2S7CubeFun, realize_term_s5_5158ToMatrix2S7CubeFun]
  exact hprod (fun i ↦ s5_5158ToMatrix2S7CubeFun (v i))

/-- **Corollary 3.9**: `S_{(5,5158)}` is nonfinitely based. -/
theorem corollary3_9 :
    ¬ IsFinitelyBased addIdempSemiring S5_5158 := by
  rw [AddIdempSemiring.isFinitelyBased_iff_isFinitelyBasedClass_variety]
  exact corollary3_8_interval (by decide : 2 ≤ 2)
    (AddIdempSemiring.isEquationalVariety_variety _)
    variety_S7_subset_S5_5158 variety_S5_5158_subset_matrix2_S7

/-- Counterexample showing that for the matrices `A` and `B` written in the proof of Corollary 3.9
of `arXiv:2607.09677`, `A * B ≠ [\infty]_2` (specifically `(A * B)_{0,0} = a`), so the original
mapping `\varphi(2) = (A, [\infty]_2, [\infty]_2)`, `\varphi(3) = (B, B, [\infty]_2)` fails to
preserve `e_2 * e_3 = e_1`; likewise `[a]_2 * B ≠ [\infty]_2`
(`\varphi(5) * \varphi(3) ≠ \varphi(1)`). -/
theorem matA2S7_mul_matB2S7_ne_inftyMat :
    matA2S7 * matB2S7 ≠ inftyMat 2 ∧ aMat 2 * matB2S7 ≠ inftyMat 2 := by
  constructor <;> intro h <;> have h00 := congrFun (congrFun h 0) 0 <;>
    simp only [AddIdempSemiring.matrix_mul_apply, finsetSum_fin2, constMatS7_apply,
      Matrix.of_apply, matA2S7, matB2S7] at h00 <;>
    cases h00

end Corollary3_9

end Papers.arxiv_2607_09677
