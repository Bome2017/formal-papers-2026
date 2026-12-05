module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Pak, Daniel Soskin, "Quantum
   determinants in polynomial time", arXiv:2607.13186 (v1), https://arxiv.org/abs/2607.13186v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13186.CayleyMoore
public import Papers.arxiv_2607_13186.Type3Reduction

/-!
# Moore–Valiant Determinantal and Permanental Equalities

This module establishes the vanishing of every defected clow-sequence family (types `1`, `2`, and
`3`) and the resulting Moore–Valiant determinantal and permanental equalities for right-quantum
(RQ), antisymmetric right-quantum (ARQ), single-parameter $q$-RQ, and multiparameter
$\mathbf{q}$-RQ matrices under standard Lean axioms.

Every nonempty defected family factors via `Type3Reduction` into a left prefix multiplied by the
Moore determinant (or Moore permanent) of a reduced column-zero-replaced matrix `Q`. Applying the
Cayley–Moore equality (`CayleyMoore`) and the equal-columns vanishing theorem (`QuantumMatrices`
and `cper_eq_zero_of_equal_cols` below) collapses every defected family to `0` over arbitrary
rings and `𝕜`-algebras without requiring cancellation of zero divisors.

## Main declarations

- `cper_eq_zero_of_equal_cols`: equal-columns vanishing of `cper` for ARQ matrices over an
  arbitrary ring.
- `sum_defectedFamily_bqWeight_eq_zero_of_isQRQMatrix`,
  `sum_type1_bqWeight_eq_zero_of_isQRQMatrix`, `sum_type2_bqWeight_eq_zero_of_isQRQMatrix`,
  `sum_type3_bqWeight_eq_zero_of_isQRQMatrix`, `defectedSignedBqSum_eq_zero_of_isQRQMatrix`,
  `mdetQ_eq_vdetQ_of_isQRQMatrix`, `mdetQ_eq_vdetQ_qrqGenMatrix`,
  `mdetSingle_eq_vdetSingle_of_isSingleQRQMatrix`: multiparameter $\mathbf{q}$-RQ type-by-type
  vanishing and Moore–Valiant determinantal equality.
- `sum_defectedFamily_weight_eq_zero_of_isRQMatrix`,
  `sum_type1_weight_eq_zero_of_isRQMatrix`, `sum_type2_weight_eq_zero_of_isRQMatrix`,
  `sum_type3_weight_eq_zero_of_isRQMatrix`, `defectedSignedSum_eq_zero_of_isRQMatrix`,
  `mdet_eq_vdet_of_isRQMatrix`, `mdet_eq_vdet_rqGenMatrix`: arbitrary-ring RQ type-by-type
  vanishing and Moore–Valiant determinantal equality.
- `sum_defectedFamily_weight_eq_zero_of_isARQMatrix`, `defectedPerSum_eq_zero_of_isARQMatrix`,
  `mper_eq_vper_of_isARQMatrix`, `mper_eq_vper_arqGenMatrix`: arbitrary-ring ARQ defected-family
  vanishing and Moore–Valiant permanental equality.
- `exists_qrqMatrix_replaceColZero_not_isQRQMatrix`: concrete $3 \times 3$ witness showing that
  replacing column `0` of a $\mathbf{q}$-RQ matrix by column `2` need not remain a $\mathbf{q}$-RQ
  matrix (while it is always biparameter `(replaceColZeroParam k₀ q, q)`-RQ).

## Source correspondence

Formalizes `arXiv:2607.13186v1` (`main.tex`):
- Subsection `ss:clow-rq` (`main.tex:2510-2523`) and Subsection `ss:cancellation`
  (`main.tex:2674-2877`): Lemmas `l:type1`, `l:type2`, `l:type3`
  (`sum_type1_weight_eq_zero_of_isRQMatrix`, `sum_type2_weight_eq_zero_of_isRQMatrix`,
  `sum_type3_weight_eq_zero_of_isRQMatrix`) and Lemma `t:clow-rq` (`mdet_eq_vdet_of_isRQMatrix`,
  `mdet_eq_vdet_rqGenMatrix`).
- Subsection `ss:clow-rqij` (`main.tex:2948-3155`): Lemmas `l:type1-qij`, `l:type2-qij`,
  `l:type3-qij` (`sum_type1_bqWeight_eq_zero_of_isQRQMatrix`,
  `sum_type2_bqWeight_eq_zero_of_isQRQMatrix`, `sum_type3_bqWeight_eq_zero_of_isQRQMatrix`) and
  Theorem `t:clow-rqij` (= Lemma `lem:M-V-det`, `mdetQ_eq_vdetQ_of_isQRQMatrix`,
  `mdetQ_eq_vdetQ_qrqGenMatrix`).

## Formalization Notes

In `arXiv:2607.13186v1` (`\label{l:type3-qij}`, `main.tex:3112-3115`), the proof claims that
replacing column $1$ of a $\mathbf{q}$-RQ matrix $A \in \mathcal{B}_n^{\mathbf{q}}$ with column
$k$ yields a matrix $Q \in \mathcal{B}_n^{\mathbf{q}}$ satisfying the same relations with
parameter $\mathbf{q}$. For $n = 3$, $k = 3$, and $q_{12} = q_{13} = 1$, $q_{23} = 2$, $Q$ does
not satisfy the $\mathbf{q}$-RQ crossing relation on columns $1 < 2$
(`exists_qrqMatrix_replaceColZero_not_isQRQMatrix`), because moving column $k$ left of column $c$
inverts the column parameter to $q_{ck}^{-1}$. Lemma `l:type3-qij` holds as stated via the
biparameter matrix `IsBiparamRQMatrix (replaceColZeroParam k₀ q') q' Q` and
`mdetBiparam_eq_cdetQ_of_isBiparamRQMatrix`.
-/

public section

namespace Papers.arxiv_2607_13186

/-! ### Equal-columns vanishing for ARQ permanents over arbitrary rings -/

section ARQEqualCols

private theorem sum_perm_pair_adj_mv {M : Type*} [AddCommMonoid M] {d : ℕ} (c : Fin d)
    (f : Equiv.Perm (Fin (d + 1)) → M) :
    (∑ σ : Equiv.Perm (Fin (d + 1)), f σ) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (d + 1)) ↦ σ c.castSucc < σ c.succ),
        (f σ + f (σ * Equiv.swap c.castSucc c.succ)) := by
  set τ₀ : Equiv.Perm (Fin (d + 1)) := Equiv.swap c.castSucc c.succ
  set Spos := Finset.univ.filter fun σ : Equiv.Perm (Fin (d + 1)) ↦ σ c.castSucc < σ c.succ
  set Sneg := Finset.univ.filter fun σ : Equiv.Perm (Fin (d + 1)) ↦ ¬ σ c.castSucc < σ c.succ
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun σ : Equiv.Perm (Fin (d + 1)) ↦ σ c.castSucc < σ c.succ)]
  have hbij : ∑ π ∈ Sneg, f π = ∑ σ ∈ Spos, f (σ * τ₀) := by
    symm
    refine Finset.sum_nbij (· * τ₀) ?_ (fun _ _ _ _ hmul ↦ mul_right_cancel hmul) ?_ fun _ _ ↦ rfl
    · intro σ hσ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [τ₀, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact asymm (Finset.mem_filter.mp hσ).2
    · intro π hπ
      have hlt : π c.succ < π c.castSucc := lt_of_le_of_ne
        (le_of_not_gt (Finset.mem_filter.mp hπ).2) (π.injective.ne c.castSucc_lt_succ.ne.symm)
      exact ⟨π * τ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [τ₀, hlt]⟩, by simp [τ₀]⟩
  rw [hbij, ← Finset.sum_add_distrib]

private theorem finRange_split_adj_mv {d : ℕ} (c : Fin d) :
    ∃ u v : List (Fin (d + 1)),
      List.finRange (d + 1) = u ++ c.castSucc :: c.succ :: v ∧
      (∀ k ∈ u, k ≠ c.castSucc ∧ k ≠ c.succ) ∧
      (∀ k ∈ v, k ≠ c.castSucc ∧ k ≠ c.succ) := by
  let u := (List.finRange (d + 1)).take c.val
  let v := (List.finRange (d + 1)).drop (c.val + 2)
  have hc1 : c.val < (List.finRange (d + 1)).length := by simp
  have hc2 : c.val + 1 < (List.finRange (d + 1)).length := by simp
  have hsplit : List.finRange (d + 1) = u ++ c.castSucc :: c.succ :: v := by
    conv_lhs => rw [← List.take_append_drop c.val (List.finRange (d + 1))]
    rw [List.drop_eq_getElem_cons hc1, List.drop_eq_getElem_cons hc2]
    simp only [u, v, List.getElem_finRange]
    congr 1
  refine ⟨u, v, hsplit, ?_, ?_⟩
  · intro k hk
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
    have hi' : i < c.val := lt_of_lt_of_le hi (List.length_take_le _ _)
    simp only [u, List.getElem_take, List.getElem_finRange]
    exact ⟨Fin.ne_of_val_ne (by simp; omega), Fin.ne_of_val_ne (by simp; omega)⟩
  · intro k hk
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
    simp only [v, List.getElem_drop, List.getElem_finRange]
    exact ⟨Fin.ne_of_val_ne (by simp; omega), Fin.ne_of_val_ne (by simp; omega)⟩

private theorem prod_finRange_split_adj_pair_mv {A : Type*} [Semiring A] {d : ℕ} (c : Fin d)
    (M N : Matrix (Fin (d + 1)) (Fin (d + 1)) A) (σ : Equiv.Perm (Fin (d + 1)))
    (hN : ∀ k : Fin (d + 1), k ≠ c.castSucc → k ≠ c.succ → ∀ r, N k r = M k r) :
    ∃ PL PR : A,
      ((List.finRange (d + 1)).map fun k ↦ M k (σ k)).prod =
        PL * (M c.castSucc (σ c.castSucc) * M c.succ (σ c.succ)) * PR ∧
      ((List.finRange (d + 1)).map fun k ↦ M k ((σ * Equiv.swap c.castSucc c.succ) k)).prod =
        PL * (M c.castSucc (σ c.succ) * M c.succ (σ c.castSucc)) * PR ∧
      ((List.finRange (d + 1)).map fun k ↦ N k (σ k)).prod =
        PL * (N c.castSucc (σ c.castSucc) * N c.succ (σ c.succ)) * PR ∧
      ((List.finRange (d + 1)).map fun k ↦ N k ((σ * Equiv.swap c.castSucc c.succ) k)).prod =
        PL * (N c.castSucc (σ c.succ) * N c.succ (σ c.castSucc)) * PR := by
  obtain ⟨u₀, v₀, hsplit, hu₀, hv₀⟩ := finRange_split_adj_mv c
  let PL := (u₀.map fun k ↦ M k (σ k)).prod
  let PR := (v₀.map fun k ↦ M k (σ k)).prod
  have hgen : ∀ (P : Matrix (Fin (d + 1)) (Fin (d + 1)) A) (π : Equiv.Perm (Fin (d + 1))),
      (∀ k ∈ u₀, P k (π k) = M k (σ k)) → (∀ k ∈ v₀, P k (π k) = M k (σ k)) →
      ((List.finRange (d + 1)).map fun k ↦ P k (π k)).prod =
        PL * (P c.castSucc (π c.castSucc) * P c.succ (π c.succ)) * PR := by
    intro P π huP hvP
    rw [hsplit, List.map_append, List.prod_append, List.map_cons, List.map_cons, List.prod_cons,
      List.prod_cons, List.map_congr_left huP, List.map_congr_left hvP]
    simp only [PL, PR, mul_assoc]
  refine ⟨PL, PR, hgen M σ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl), ?_,
    hgen N σ (fun k hk ↦ hN k (hu₀ k hk).1 (hu₀ k hk).2 _)
      (fun k hk ↦ hN k (hv₀ k hk).1 (hv₀ k hk).2 _), ?_⟩
  · simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using
      hgen M (σ * Equiv.swap c.castSucc c.succ)
        (fun k hk ↦ by simp [Equiv.swap_apply_of_ne_of_ne (hu₀ k hk).1 (hu₀ k hk).2])
        (fun k hk ↦ by simp [Equiv.swap_apply_of_ne_of_ne (hv₀ k hk).1 (hv₀ k hk).2])
  · simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using
      hgen N (σ * Equiv.swap c.castSucc c.succ)
        (fun k hk ↦ by simp [Equiv.swap_apply_of_ne_of_ne (hu₀ k hk).1 (hu₀ k hk).2,
          hN k (hu₀ k hk).1 (hu₀ k hk).2])
        (fun k hk ↦ by simp [Equiv.swap_apply_of_ne_of_ne (hv₀ k hk).1 (hv₀ k hk).2,
          hN k (hv₀ k hk).1 (hv₀ k hk).2])

private theorem eq_castSucc_succ_of_not_swap_lt_mv {d : ℕ} (c : Fin d) {k ℓ : Fin (d + 1)}
    (hkℓ : k < ℓ) (hnot : ¬ Equiv.swap c.castSucc c.succ k < Equiv.swap c.castSucc c.succ ℓ) :
    k = c.castSucc ∧ ℓ = c.succ := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def] at hnot
  split_ifs at hnot <;> simp_all [Fin.ext_iff, Fin.lt_def] <;> omega

private theorem cper_eq_zero_of_adj_equal_cols {A : Type*} [Ring A] {d : ℕ}
    {M : Matrix (Fin (d + 1)) (Fin (d + 1)) A} (c : Fin d)
    (hcol : ∀ i j : Fin (d + 1), i < j →
      M c.castSucc j * M c.castSucc i = -(M c.castSucc i * M c.castSucc j))
    (heq : ∀ r : Fin (d + 1), M c.castSucc r = M c.succ r) : cper M = 0 := by
  rw [cper_def, sum_perm_pair_adj_mv c]
  refine Finset.sum_eq_zero fun σ hσ ↦ ?_
  have hlt : σ c.castSucc < σ c.succ := (Finset.mem_filter.mp hσ).2
  obtain ⟨PL, PR, hMσ, hMστ, -, -⟩ := prod_finRange_split_adj_pair_mv c M M σ (fun _ _ _ _ ↦ rfl)
  rw [hMσ, hMστ, ← heq (σ c.succ), ← heq (σ c.castSucc), hcol _ _ hlt, mul_neg, neg_mul,
    add_neg_cancel]

private theorem cper_swap_adj_cols {A : Type*} [Ring A] {d : ℕ}
    {M : Matrix (Fin (d + 1)) (Fin (d + 1)) A} (c : Fin d) (hM : IsARQMatrix M) :
    IsARQMatrix (M.submatrix (Equiv.swap c.castSucc c.succ) id) ∧
    cper (M.submatrix (Equiv.swap c.castSucc c.succ) id) = cper M := by
  rw [isARQMatrix_def] at hM ⊢
  refine ⟨⟨fun k i j hij ↦ hM.1 (Equiv.swap c.castSucc c.succ k) i j hij,
      fun k ℓ i j hij hkℓ ↦ ?_⟩, ?_⟩
  · simp only [Matrix.submatrix_apply, id_eq]
    by_cases hτ : Equiv.swap c.castSucc c.succ k < Equiv.swap c.castSucc c.succ ℓ
    · exact hM.2 _ _ i j hij hτ
    · obtain ⟨rfl, rfl⟩ := eq_castSucc_succ_of_not_swap_lt_mv c hkℓ hτ
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      have hrel := hM.2 c.castSucc c.succ i j hij c.castSucc_lt_succ
      rw [add_comm (M c.castSucc j * M c.succ i), add_comm (M c.succ i * M c.castSucc j)] at hrel
      exact hrel.symm
  · rw [cper_def, cper_def, sum_perm_pair_adj_mv c, sum_perm_pair_adj_mv c]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hlt : σ c.castSucc < σ c.succ := (Finset.mem_filter.mp hσ).2
    obtain ⟨PL, PR, hMσ, hMστ, hNσ, hNστ⟩ :=
      prod_finRange_split_adj_pair_mv c M (M.submatrix (Equiv.swap c.castSucc c.succ) id) σ
        fun k hk1 hk2 r ↦ by simp [Equiv.swap_apply_of_ne_of_ne hk1 hk2]
    have hsub0 : ∀ r, M.submatrix (Equiv.swap c.castSucc c.succ) id c.castSucc r = M c.succ r :=
      fun _ ↦ by rw [Matrix.submatrix_apply, id_eq, Equiv.swap_apply_left]
    have hsub1 : ∀ r, M.submatrix (Equiv.swap c.castSucc c.succ) id c.succ r = M c.castSucc r :=
      fun _ ↦ by rw [Matrix.submatrix_apply, id_eq, Equiv.swap_apply_right]
    rw [hMσ, hMστ, hNσ, hNστ, hsub0, hsub0, hsub1, hsub1, ← add_mul, ← mul_add, ← add_mul,
      ← mul_add, add_comm (M c.succ (σ c.castSucc) * M c.castSucc (σ c.succ)),
      add_comm (M c.castSucc (σ c.castSucc) * M c.succ (σ c.succ)),
      hM.2 c.castSucc c.succ _ _ hlt c.castSucc_lt_succ, add_comm]

/-- Equal-columns theorem for antisymmetric right-quantum matrices over an arbitrary ring `A`: if
`M` is an ARQ matrix with two distinct equal columns `c₁ ≠ c₂`, then `cper M = 0`. -/
theorem cper_eq_zero_of_equal_cols {A : Type*} [Ring A] {n : ℕ} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsARQMatrix M) {c₁ c₂ : Fin n} (hc : c₁ ≠ c₂) (heq : ∀ r : Fin n, M c₁ r = M c₂ r) :
    cper M = 0 := by
  suffices hlt : ∀ (δ : ℕ) {M : Matrix (Fin n) (Fin n) A} {c₁ c₂ : Fin n},
      IsARQMatrix M → c₁ < c₂ → c₂.val - c₁.val = δ → (∀ r, M c₁ r = M c₂ r) → cper M = 0 by
    exact (lt_or_gt_of_ne hc).elim (fun h ↦ hlt _ hM h rfl heq)
      fun h ↦ hlt _ hM h rfl fun r ↦ (heq r).symm
  intro δ; induction δ with
  | zero => intro _ _ _ _ hlt hδ _; omega
  | succ k ih =>
    intro M c₁ c₂ hM hlt hδ heq
    rcases n with _ | d
    · exact Fin.elim0 c₁
    let c : Fin d := ⟨c₁.val, by omega⟩
    have hc_cast : c.castSucc = c₁ := Fin.ext rfl
    rcases eq_or_ne k 0 with rfl | hk
    · have hc_succ : c.succ = c₂ := Fin.ext (by simp [c]; omega)
      rw [isARQMatrix_def] at hM
      exact cper_eq_zero_of_adj_equal_cols c (hM.1 c.castSucc) fun r ↦ by
        rw [hc_cast, hc_succ, heq r]
    · have hc_succ_lt : c.succ < c₂ := Fin.mk_lt_mk.mpr (by omega)
      have hc₂_ne₁ : c₂ ≠ c.castSucc := Fin.ne_of_val_ne (by simp [c]; omega)
      obtain ⟨hM', hper⟩ := cper_swap_adj_cols c hM
      have heq' : ∀ r, M.submatrix (Equiv.swap c.castSucc c.succ) id c.succ r =
          M.submatrix (Equiv.swap c.castSucc c.succ) id c₂ r := fun r ↦ by
        simp only [Matrix.submatrix_apply, id_eq, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hc₂_ne₁ hc_succ_lt.ne.symm]
        rw [hc_cast, heq r]
      have hzero := ih hM' hc_succ_lt (by simp [c]; omega) heq'
      rwa [hper] at hzero

end ARQEqualCols

/-! ### Multiparameter $\mathbf{q}$-RQ Moore–Valiant determinantal equality -/

section QRQMooreValiant

variable {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]

/-- Every defected clow-sequence family `(supp, pref, blk)` has vanishing signed
$\mathbf{q}$-weighted sum for any $\mathbf{q}$-RQ matrix with everywhere-nonzero `q`. -/
theorem sum_defectedFamily_bqWeight_eq_zero_of_isQRQMatrix {n : ℕ}
    {supp : Multiset (Fin n)} {pref : List (Clow n)} {blk : List (Fin n)}
    {q : StrictPair n → 𝕜} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsQRQMatrix q M) (hq : NonzeroParam q) :
    (∑ C : DefectedFamily n supp pref blk,
      (C.1.1.1.sign : ℤ) • clowSeqBqWeight q M C.1.1.1) = 0 := by
  by_cases hne : Nonempty (DefectedFamily n supp pref blk)
  · obtain ⟨C₀⟩ := hne
    obtain ⟨m, ι, k₀, L, hk₀, hfac⟩ := sum_defectedFamily_bqWeight_eq_mul_mdetBiparam C₀ hq M
    rw [hfac]
    have hMsub : IsQRQMatrix (pullbackParam ι q) (M.submatrix ι ι) := hM.submatrix_orderEmb ι
    have hq' : NonzeroParam (pullbackParam ι q) := hq.pullbackParam ι
    have hQ : IsBiparamRQMatrix (replaceColZeroParam k₀ (pullbackParam ι q)) (pullbackParam ι q)
        (replaceColZero k₀ (M.submatrix ι ι)) := isBiparamRQMatrix_replaceColZero k₀ hMsub hq'
    rw [mdetBiparam_eq_cdetQ_of_isBiparamRQMatrix hQ hq']
    obtain ⟨c₁, c₂, hne_c, heq_c⟩ := exists_distinct_equal_cols_replaceColZero hk₀ (M.submatrix ι ι)
    rw [cdetQ_eq_zero_of_biparam_equal_cols hQ (nonzeroParam_replaceColZeroParam k₀ hq') hq' hne_c
      heq_c, mul_zero]
  · exact Finset.sum_eq_zero fun C _ ↦ (hne ⟨C⟩).elim

/-- For any fixed defected `ClowType`, the signed $\mathbf{q}$-weighted sum over all defected clow
sequences of that type vanishes for every $\mathbf{q}$-RQ matrix with everywhere-nonzero `q`. -/
theorem sum_defectedClowSeq_of_clowType_bqWeight_eq_zero_of_isQRQMatrix {n : ℕ} (t : ClowType)
    {q : StrictPair n → 𝕜} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsQRQMatrix q M) (hq : NonzeroParam q) :
    (∑ C ∈ Finset.univ.filter (fun C : DefectedClowSeq n ↦ clowType ⟨C.1.1, C.2⟩ = t),
      (C.1.1.sign : ℤ) • clowSeqBqWeight q M C.1.1) = 0 := by
  rw [sum_defectedClowSeq_filter_clowType_eq_sum_defectedFamily]
  exact Finset.sum_eq_zero fun _ _ ↦ sum_defectedFamily_bqWeight_eq_zero_of_isQRQMatrix hM hq

/-- Vanishing of the signed $\mathbf{q}$-weighted sum of all type-`1` defected clow sequences for
any $\mathbf{q}$-RQ matrix with everywhere-nonzero `q`. -/
theorem sum_type1_bqWeight_eq_zero_of_isQRQMatrix {n : ℕ} {q : StrictPair n → 𝕜}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsQRQMatrix q M) (hq : NonzeroParam q) :
    (∑ C ∈ Finset.univ.filter (fun C : DefectedClowSeq n ↦ clowType ⟨C.1.1, C.2⟩ = .type1),
      (C.1.1.sign : ℤ) • clowSeqBqWeight q M C.1.1) = 0 :=
  sum_defectedClowSeq_of_clowType_bqWeight_eq_zero_of_isQRQMatrix .type1 hM hq

/-- Vanishing of the signed $\mathbf{q}$-weighted sum of all type-`2` defected clow sequences for
any $\mathbf{q}$-RQ matrix with everywhere-nonzero `q`. -/
theorem sum_type2_bqWeight_eq_zero_of_isQRQMatrix {n : ℕ} {q : StrictPair n → 𝕜}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsQRQMatrix q M) (hq : NonzeroParam q) :
    (∑ C ∈ Finset.univ.filter (fun C : DefectedClowSeq n ↦ clowType ⟨C.1.1, C.2⟩ = .type2),
      (C.1.1.sign : ℤ) • clowSeqBqWeight q M C.1.1) = 0 :=
  sum_defectedClowSeq_of_clowType_bqWeight_eq_zero_of_isQRQMatrix .type2 hM hq

/-- Vanishing of the signed $\mathbf{q}$-weighted sum of all type-`3` defected clow sequences for
any $\mathbf{q}$-RQ matrix with everywhere-nonzero `q`. -/
theorem sum_type3_bqWeight_eq_zero_of_isQRQMatrix {n : ℕ} {q : StrictPair n → 𝕜}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsQRQMatrix q M) (hq : NonzeroParam q) :
    (∑ C ∈ Finset.univ.filter (fun C : DefectedClowSeq n ↦ clowType ⟨C.1.1, C.2⟩ = .type3),
      (C.1.1.sign : ℤ) • clowSeqBqWeight q M C.1.1) = 0 :=
  sum_defectedClowSeq_of_clowType_bqWeight_eq_zero_of_isQRQMatrix .type3 hM hq

/-- The signed $\mathbf{q}$-weighted sum over all defected clow sequences vanishes for every
$\mathbf{q}$-RQ matrix with everywhere-nonzero `q`. -/
theorem defectedSignedBqSum_eq_zero_of_isQRQMatrix {n : ℕ} {q : StrictPair n → 𝕜}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsQRQMatrix q M) (hq : NonzeroParam q) :
    defectedSignedBqSum q M = 0 := by
  rw [defectedSignedBqSum_eq_sum_defectedFamily]
  exact Finset.sum_eq_zero fun _ _ ↦ sum_defectedFamily_bqWeight_eq_zero_of_isQRQMatrix hM hq

/-- Multiparameter $\mathbf{q}$-right-quantum Moore–Valiant determinantal equality: for any
$\mathbf{q}$-RQ matrix `M` over a `𝕜`-algebra `A` with everywhere-nonzero `q`,
$\mathrm{Mdet}_{\mathbf{q}}(M) = \mathrm{Vdet}_{\mathbf{q}}(M)$. -/
theorem mdetQ_eq_vdetQ_of_isQRQMatrix {n : ℕ} {q : StrictPair n → 𝕜}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsQRQMatrix q M) (hq : NonzeroParam q) :
    mdetQ q M = vdetQ q M := by
  rw [vdetQ_eq_mdetQ_add_defected, defectedSignedBqSum_eq_zero_of_isQRQMatrix hM hq, add_zero]

/-- Multiparameter $\mathbf{q}$-right-quantum Moore–Valiant determinantal equality in the universal
algebra `QRQAlgebra 𝕜 n q`. -/
theorem mdetQ_eq_vdetQ_qrqGenMatrix {n : ℕ} {q : StrictPair n → 𝕜} (hq : NonzeroParam q) :
    mdetQ q (qrqGenMatrix 𝕜 n q) = vdetQ q (qrqGenMatrix 𝕜 n q) :=
  mdetQ_eq_vdetQ_of_isQRQMatrix (isQRQMatrix_qrqGenMatrix 𝕜 n q) hq

/-- Single-parameter $q$-right-quantum Moore–Valiant determinantal equality: for `q ≠ 0` and any
$q$-RQ matrix `M`, $\mathrm{Mdet}_q(M) = \mathrm{Vdet}_q(M)$. -/
theorem mdetSingle_eq_vdetSingle_of_isSingleQRQMatrix {n : ℕ} {q : 𝕜}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsSingleQRQMatrix q M) (hq : q ≠ 0) :
    mdetSingle q M = vdetSingle q M := by
  rw [← mdetQ_constParam, ← vdetQ_constParam]
  exact mdetQ_eq_vdetQ_of_isQRQMatrix ((isQRQMatrix_constParam_iff q M).mpr hM)
    (nonzeroParam_constParam n hq)

end QRQMooreValiant

/-! ### Arbitrary-ring RQ and ARQ Moore–Valiant equalities -/

section RingMooreValiant

variable {A : Type*} [Ring A]

/-- Every defected clow-sequence family `(supp, pref, blk)` has vanishing signed sum for any RQ
matrix over an arbitrary ring `A`. -/
theorem sum_defectedFamily_weight_eq_zero_of_isRQMatrix {n : ℕ}
    {supp : Multiset (Fin n)} {pref : List (Clow n)} {blk : List (Fin n)}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsRQMatrix M) :
    (∑ C : DefectedFamily n supp pref blk, (C.1.1.1.sign : ℤ) • clowSeqWeight M C.1.1.1) = 0 := by
  by_cases hne : Nonempty (DefectedFamily n supp pref blk)
  · obtain ⟨C₀⟩ := hne
    obtain ⟨m, ι, k₀, L, hk₀, hfac⟩ := sum_defectedFamily_weight_eq_mul_mdet C₀ M
    rw [hfac]
    have hQ : IsRQMatrix (replaceColZero k₀ (M.submatrix ι ι)) :=
      isRQMatrix_replaceColZero k₀ (hM.submatrix_orderEmb ι)
    rw [← cdet_eq_mdet_of_isRQMatrix hQ]
    obtain ⟨c₁, c₂, hne_c, heq_c⟩ := exists_distinct_equal_cols_replaceColZero hk₀ (M.submatrix ι ι)
    rw [cdet_eq_zero_of_equal_cols hQ hne_c heq_c, mul_zero]
  · exact Finset.sum_eq_zero fun C _ ↦ (hne ⟨C⟩).elim

/-- For any fixed defected `ClowType`, the signed sum over all defected clow sequences of that type
vanishes for every RQ matrix over an arbitrary ring `A`. -/
theorem sum_defectedClowSeq_of_clowType_weight_eq_zero_of_isRQMatrix {n : ℕ} (t : ClowType)
    {M : Matrix (Fin n) (Fin n) A} (hM : IsRQMatrix M) :
    (∑ C ∈ Finset.univ.filter (fun C : DefectedClowSeq n ↦ clowType ⟨C.1.1, C.2⟩ = t),
      (C.1.1.sign : ℤ) • clowSeqWeight M C.1.1) = 0 := by
  rw [sum_defectedClowSeq_filter_clowType_eq_sum_defectedFamily]
  exact Finset.sum_eq_zero fun _ _ ↦ sum_defectedFamily_weight_eq_zero_of_isRQMatrix hM

/-- Vanishing of the signed sum of all type-`1` defected clow sequences for any RQ matrix over an
arbitrary ring `A`. -/
theorem sum_type1_weight_eq_zero_of_isRQMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsRQMatrix M) :
    (∑ C ∈ Finset.univ.filter (fun C : DefectedClowSeq n ↦ clowType ⟨C.1.1, C.2⟩ = .type1),
      (C.1.1.sign : ℤ) • clowSeqWeight M C.1.1) = 0 :=
  sum_defectedClowSeq_of_clowType_weight_eq_zero_of_isRQMatrix .type1 hM

/-- Vanishing of the signed sum of all type-`2` defected clow sequences for any RQ matrix over an
arbitrary ring `A`. -/
theorem sum_type2_weight_eq_zero_of_isRQMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsRQMatrix M) :
    (∑ C ∈ Finset.univ.filter (fun C : DefectedClowSeq n ↦ clowType ⟨C.1.1, C.2⟩ = .type2),
      (C.1.1.sign : ℤ) • clowSeqWeight M C.1.1) = 0 :=
  sum_defectedClowSeq_of_clowType_weight_eq_zero_of_isRQMatrix .type2 hM

/-- Vanishing of the signed sum of all type-`3` defected clow sequences for any RQ matrix over an
arbitrary ring `A`. -/
theorem sum_type3_weight_eq_zero_of_isRQMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsRQMatrix M) :
    (∑ C ∈ Finset.univ.filter (fun C : DefectedClowSeq n ↦ clowType ⟨C.1.1, C.2⟩ = .type3),
      (C.1.1.sign : ℤ) • clowSeqWeight M C.1.1) = 0 :=
  sum_defectedClowSeq_of_clowType_weight_eq_zero_of_isRQMatrix .type3 hM

/-- The signed sum over all defected clow sequences vanishes for every RQ matrix over an arbitrary
ring `A`. -/
theorem defectedSignedSum_eq_zero_of_isRQMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsRQMatrix M) : defectedSignedSum M = 0 := by
  rw [defectedSignedSum_eq_sum_defectedFamily]
  exact Finset.sum_eq_zero fun _ _ ↦ sum_defectedFamily_weight_eq_zero_of_isRQMatrix hM

/-- Moore–Valiant determinantal equality for right-quantum (RQ) matrices over an arbitrary ring `A`:
$\mathrm{Mdet}(M) = \mathrm{Vdet}(M)$. -/
theorem mdet_eq_vdet_of_isRQMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) A} (hM : IsRQMatrix M) :
    mdet M = vdet M := by
  rw [vdet_eq_mdet_add_defected, defectedSignedSum_eq_zero_of_isRQMatrix hM, add_zero]

/-- Moore–Valiant determinantal equality in the universal right-quantum algebra `RQAlgebra 𝕜 n`
over any commutative ring `𝕜`. -/
theorem mdet_eq_vdet_rqGenMatrix {𝕜 : Type*} [CommRing 𝕜] {n : ℕ} :
    mdet (rqGenMatrix 𝕜 n) = vdet (rqGenMatrix 𝕜 n) :=
  mdet_eq_vdet_of_isRQMatrix (isRQMatrix_rqGenMatrix 𝕜 n)

/-- Every defected clow-sequence family `(supp, pref, blk)` has vanishing unsigned sum for any ARQ
matrix over an arbitrary ring `A`. -/
theorem sum_defectedFamily_weight_eq_zero_of_isARQMatrix {n : ℕ}
    {supp : Multiset (Fin n)} {pref : List (Clow n)} {blk : List (Fin n)}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsARQMatrix M) :
    (∑ C : DefectedFamily n supp pref blk, clowSeqWeight M C.1.1.1) = 0 := by
  by_cases hne : Nonempty (DefectedFamily n supp pref blk)
  · obtain ⟨C₀⟩ := hne
    obtain ⟨m, ι, k₀, L, hk₀, hfac⟩ := sum_defectedFamily_weight_eq_mul_mper C₀ M
    rw [hfac]
    have hQ : IsARQMatrix (replaceColZero k₀ (M.submatrix ι ι)) :=
      isARQMatrix_replaceColZero k₀ (hM.submatrix_orderEmb ι)
    rw [← cper_eq_mper_of_isARQMatrix hQ]
    obtain ⟨c₁, c₂, hne_c, heq_c⟩ := exists_distinct_equal_cols_replaceColZero hk₀ (M.submatrix ι ι)
    rw [cper_eq_zero_of_equal_cols hQ hne_c heq_c, mul_zero]
  · exact Finset.sum_eq_zero fun C _ ↦ (hne ⟨C⟩).elim

/-- The unsigned sum over all defected clow sequences vanishes for every ARQ matrix over an
arbitrary ring `A`. -/
theorem defectedPerSum_eq_zero_of_isARQMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsARQMatrix M) : defectedPerSum M = 0 := by
  rw [defectedPerSum_eq_sum_defectedFamily]
  exact Finset.sum_eq_zero fun _ _ ↦ sum_defectedFamily_weight_eq_zero_of_isARQMatrix hM

/-- Moore–Valiant permanental equality for antisymmetric right-quantum (ARQ) matrices over an
arbitrary ring `A`: $\mathrm{Mper}(M) = \mathrm{Vper}(M)$. -/
theorem mper_eq_vper_of_isARQMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) A} (hM : IsARQMatrix M) :
    mper M = vper M := by
  rw [vper_eq_mper_add_defected, defectedPerSum_eq_zero_of_isARQMatrix hM, add_zero]

/-- Moore–Valiant permanental equality in the universal antisymmetric right-quantum algebra
`ARQAlgebra 𝕜 n` over any commutative ring `𝕜`. -/
theorem mper_eq_vper_arqGenMatrix {𝕜 : Type*} [CommRing 𝕜] {n : ℕ} :
    mper (arqGenMatrix 𝕜 n) = vper (arqGenMatrix 𝕜 n) :=
  mper_eq_vper_of_isARQMatrix (isARQMatrix_arqGenMatrix 𝕜 n)

end RingMooreValiant

/-! ### Counterexample to `Q ∈ B_n^q` for multiparameter column-zero replacement -/

section ReplaceColZeroCounterexample

/-- Concrete $3 \times 3$ counterexample showing that replacing column `0` of the universal
$\mathbf{q}$-RQ matrix `qrqGenMatrix ℚ 3 q` with column `2` need not satisfy `IsQRQMatrix q`
(for `q (0, 1) = q (0, 2) = 1`, `q (1, 2) = 2`), while it does satisfy the biparameter relation
`IsBiparamRQMatrix (replaceColZeroParam 2 q) q`. -/
theorem exists_qrqMatrix_replaceColZero_not_isQRQMatrix :
    ∃ q : StrictPair 3 → ℚ, NonzeroParam q ∧
      ¬ IsQRQMatrix q (replaceColZero (2 : Fin 3) (qrqGenMatrix ℚ 3 q)) ∧
      IsBiparamRQMatrix (replaceColZeroParam (2 : Fin 3) q) q
        (replaceColZero (2 : Fin 3) (qrqGenMatrix ℚ 3 q)) := by
  let q : StrictPair 3 → ℚ := fun p ↦ if p.1 = (1, 2) then 2 else 1
  have hq : NonzeroParam q := by
    rw [nonzeroParam_iff]
    intro p; simp only [q]; split_ifs <;> decide
  refine ⟨q, hq, ?_, isBiparamRQMatrix_replaceColZero (2 : Fin 3)
    (isQRQMatrix_qrqGenMatrix ℚ 3 q) hq⟩
  let E01 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun u v ↦ if u = 0 ∧ v = 1 then 1 else 0
  let D2 : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun u v ↦ if u = 0 ∧ v = 0 then 2 else if u = 1 ∧ v = 1 then 1 else 0
  have hDE : D2 * E01 = (2 : ℚ) • E01 := by
    ext u v; fin_cases u <;> fin_cases v <;> simp [D2, E01, Matrix.mul_apply]
  have hED : E01 * D2 = E01 := by
    ext u v; fin_cases u <;> fin_cases v <;> simp [D2, E01, Matrix.mul_apply]
  let N : Matrix (Fin 3) (Fin 3) (Matrix (Fin 2) (Fin 2) ℚ) := Matrix.of fun c r ↦
    if c = 2 ∧ r = 0 then E01 else if c = 1 ∧ r = 1 then D2 else 0
  have hN : IsQRQMatrix q N := by
    rw [isQRQMatrix_def]
    refine ⟨fun k i j hij ↦ ?_, fun k ℓ i j hij hkℓ ↦ ?_⟩
    · fin_cases k <;> fin_cases i <;> fin_cases j <;> dsimp at *
      all_goals try exact absurd hij (by decide)
      all_goals simp [N]
    · fin_cases k <;> fin_cases ℓ <;> fin_cases i <;> fin_cases j <;> dsimp at *
      all_goals try exact absurd hij (by decide)
      all_goals try exact absurd hkℓ (by decide)
      all_goals simp [N, q, hDE, hED]
  let φ : QRQAlgebra ℚ 3 q →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ := liftQRQ N hN
  intro hQ
  rw [isQRQMatrix_def] at hQ
  have hrel := congrArg φ (hQ.2 0 1 0 1 (by decide) (by decide))
  simp only [map_sub, map_mul, map_smul, replaceColZero_apply_zero,
    replaceColZero_apply_of_ne_zero (2 : Fin 3) _ (show (1 : Fin 3).val ≠ 0 by decide),
    φ, liftQRQ_qrqGenMatrix] at hrel
  have hq01 : q ⟨(0, 1), by decide⟩ = 1 := by simp [q]
  have hN21 : N 2 1 = 0 := by simp [N]
  have hN10 : N 1 0 = 0 := by simp [N]
  have hN20 : N 2 0 = E01 := by simp [N]
  have hN11 : N 1 1 = D2 := by simp [N]
  rw [hq01, hN21, hN10, hN20, hN11, hED, hDE] at hrel
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 1) hrel
  simp [E01] at hentry

end ReplaceColZeroCounterexample

end Papers.arxiv_2607_13186
