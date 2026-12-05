module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Samberg, YoonHaeng Hur, Yuehaw
   Khoo, Nir Sharon, "Cluster-Aware Matching via Laplacian Optimal Transport", arXiv:2607.16178
   (v1), https://arxiv.org/abs/2607.16178. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16178.GraphPartitions

/-!
# Low-Rank Factorization and Stable Feasible Sets for Laplacian Optimal Transport

Formalizes Section 2.3 and the Appendix A setup of Samberg, Hur, Khoo, and Sharon,
`arXiv:2607.16178v1`, under standard Lean axioms (`main.tex` L245–285, L730–757).

## Main declarations

- **Nonnegative rank**: `nonnegRank_le_of_sum_vecMulVec`, `exists_nonnegRank_decomp`,
  `exists_vecMulVec_of_rank_eq_one_nonneg`.
- **Factorization (`\eqref{eq:lr_ot}`)**: `posProbSimplex`, `lrCouplingSet`, `lrFactoredMatrix`,
  `lrFeasibleSet`, `lrFactoredCouplings`, `lrCouplingSet_eq_lrFactoredCouplings`,
  `image_lrFactoredMatrix_lrFeasibleSet`, `sInf_lrOT_eq_sInf_lrFeasibleSet`.
- **Low-rank LapOT (`\eqref{eq:lr_LapOT}`)**: `lrLapOTObjective`, `lrLapOTStableSet`, `lrLapOTC1`,
  `lrLapOTC2`, `lrLapOTStableSet_eq_inter`, `convex_lrLapOTC1`, `convex_lrLapOTC2`,
  `convex_lrLapOTStableSet`, `isCompact_lrFeasibleSet`, `isCompact_lrLapOTStableSet`,
  `lrLapOTStableSet_nonempty`, `continuousOn_lrLapOTObjective`, `exists_isMinOn_lrLapOTObjective`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_16178

open Matrix
open scoped Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### 1. Nonnegative Rank API -/

private lemma rank_ne_zero_of_ne_zero {ι κ : Type*} [Fintype κ] {R : Matrix ι κ ℝ}
    (hR : R ≠ 0) : R.rank ≠ 0 := by
  classical
  rcases (by by_contra hall; push Not at hall; exact hR (Matrix.ext hall) :
      ∃ i₀ : ι, ∃ j₀ : κ, R i₀ j₀ ≠ 0) with ⟨i₀, j₀, hij⟩
  have hmul : R.mulVecLin (Pi.single j₀ (1 : ℝ)) ≠ 0 := fun hz ↦ by
    have h0 := congrFun hz i₀
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
    rw [Finset.sum_eq_single j₀ (fun _ _ hj ↦ by simp [hj]) (by simp)] at h0
    exact hij (by simpa using h0)
  exact (Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨R.mulVecLin (Pi.single j₀ (1 : ℝ)), ⟨Pi.single j₀ (1 : ℝ), rfl⟩⟩,
      by simpa [Subtype.ext_iff] using hmul⟩).ne'

private lemma exists_nonnegRank_witness_of_sum_vecMulVec {ι κ : Type*} [Fintype κ]
    {M : Matrix ι κ ℝ} {r : ℕ} {u : Fin r → ι → ℝ} {v : Fin r → κ → ℝ}
    (hu : ∀ k i, 0 ≤ u k i) (hv : ∀ k j, 0 ≤ v k j)
    (hM : M = ∑ k : Fin r, Matrix.vecMulVec (u k) (v k)) :
    ∃ m ≤ r, ∃ R : Fin m → Matrix ι κ ℝ,
      (∀ t i j, 0 ≤ R t i j) ∧ (∀ t, (R t).rank = 1) ∧ M = ∑ t, R t := by
  classical
  let S : Finset (Fin r) := Finset.univ.filter fun k ↦ Matrix.vecMulVec (u k) (v k) ≠ 0
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨S.card, by simpa using S.card_le_univ, fun t ↦ Matrix.vecMulVec (u (e t).1) (v (e t).1),
    fun t i j ↦ mul_nonneg (hu _ i) (hv _ j), fun t ↦ le_antisymm (Matrix.rank_vecMulVec_le _ _)
      (Nat.pos_of_ne_zero (rank_ne_zero_of_ne_zero (Finset.mem_filter.mp (e t).2).2)), ?_⟩
  rw [Equiv.sum_comp e (fun s : S ↦ Matrix.vecMulVec (u s.1) (v s.1)),
    Finset.sum_coe_sort S (fun k ↦ Matrix.vecMulVec (u k) (v k)), hM]
  exact (Finset.sum_filter_ne_zero Finset.univ (f := fun k ↦ Matrix.vecMulVec (u k) (v k))).symm

/-- If `M` decomposes as a sum of `r` nonnegative outer products, then `nonnegRank M ≤ r`. -/
theorem nonnegRank_le_of_sum_vecMulVec {ι κ : Type*} [Fintype κ] {M : Matrix ι κ ℝ} {r : ℕ}
    {u : Fin r → ι → ℝ} {v : Fin r → κ → ℝ} (hu : ∀ k i, 0 ≤ u k i) (hv : ∀ k j, 0 ≤ v k j)
    (hM : M = ∑ k : Fin r, Matrix.vecMulVec (u k) (v k)) : nonnegRank M ≤ r := by
  rcases exists_nonnegRank_witness_of_sum_vecMulVec hu hv hM with ⟨m, hm, R, hRnn, hRrank, hRM⟩
  rw [nonnegRank_def]; exact le_trans (Nat.sInf_le ⟨R, hRnn, hRrank, hRM⟩) hm

/-- Every entrywise nonnegative finite matrix admits a decomposition achieving `nonnegRank M`. -/
theorem exists_nonnegRank_decomp {ι κ : Type*} [Finite ι] [Fintype κ] {M : Matrix ι κ ℝ}
    (hM : ∀ i j, 0 ≤ M i j) :
    ∃ R : Fin (nonnegRank M) → Matrix ι κ ℝ,
      (∀ k i j, 0 ≤ R k i j) ∧ (∀ k, (R k).rank = 1) ∧ M = ∑ k, R k := by
  classical
  have instFin : Fintype ι := Fintype.ofFinite ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let u : Fin (Fintype.card ι) → ι → ℝ := fun k i ↦ if i = e k then 1 else 0
  have hMsum : M = ∑ k, Matrix.vecMulVec (u k) (fun j ↦ M (e k) j) := by
    ext i j; simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, u]
    rw [Finset.sum_eq_single (e.symm i) (fun k _ hk ↦ by
      simp [show i ≠ e k from fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])]) (by simp)]; simp
  rcases exists_nonnegRank_witness_of_sum_vecMulVec
      (fun k i ↦ by dsimp [u]; split_ifs <;> norm_num) (fun k j ↦ hM (e k) j) hMsum with
    ⟨m, _, R, hRnn, hRrank, hRM⟩
  rw [nonnegRank_def]; exact Nat.sInf_mem (s := {r : ℕ | ∃ R : Fin r → Matrix ι κ ℝ,
    (∀ k i j, 0 ≤ R k i j) ∧ (∀ k, (R k).rank = 1) ∧ M = ∑ k, R k}) ⟨m, R, hRnn, hRrank, hRM⟩

/-- Any entrywise nonnegative rank-`1` matrix decomposes as `Matrix.vecMulVec u v` with
nonzero, entrywise nonnegative vectors `u` and `v`. -/
theorem exists_vecMulVec_of_rank_eq_one_nonneg {ι κ : Type*} [Fintype κ] {R : Matrix ι κ ℝ}
    (hRnn : ∀ i j, 0 ≤ R i j) (hRrank : R.rank = 1) :
    ∃ (u : ι → ℝ) (v : κ → ℝ),
      (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ v j) ∧ u ≠ 0 ∧ v ≠ 0 ∧ R = Matrix.vecMulVec u v := by
  have hRne : R ≠ 0 := fun h0 ↦ by rw [h0, Matrix.rank_zero] at hRrank; omega
  rcases (by by_contra hall; push Not at hall; exact hRne (Matrix.ext hall) :
      ∃ i₀ : ι, ∃ j₀ : κ, R i₀ j₀ ≠ 0) with ⟨i₀, j₀, hij₀⟩
  have hpos : 0 < R i₀ j₀ := lt_of_le_of_ne (hRnn i₀ j₀) hij₀.symm
  let W : Submodule ℝ (ι → ℝ) := Submodule.span ℝ (Set.range R.col)
  have hfinW : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range R.col)
  have hdimW : Module.finrank ℝ W = 1 := by simpa [W, Matrix.rank_eq_finrank_span_cols] using hRrank
  have heq : Submodule.span ℝ {R.col j₀} = W := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨j₀, rfl⟩)))
    ((finrank_span_singleton fun h0 ↦ hij₀ (congrFun h0 i₀)).trans hdimW.symm)
  refine ⟨fun i ↦ R i j₀, fun j ↦ R i₀ j / R i₀ j₀, fun i ↦ hRnn i j₀,
    fun j ↦ div_nonneg (hRnn i₀ j) hpos.le, Function.ne_iff.mpr ⟨i₀, hij₀⟩,
    Function.ne_iff.mpr ⟨j₀, by simp [div_self hpos.ne']⟩, ?_⟩
  ext i j
  have hj : R.col j ∈ Submodule.span ℝ {R.col j₀} := heq ▸ Submodule.subset_span ⟨j, rfl⟩
  rcases Submodule.mem_span_singleton.mp hj with ⟨c, hc⟩
  have hci₀ : c * R i₀ j₀ = R i₀ j := by simpa [smul_eq_mul, Matrix.col_apply] using congrFun hc i₀
  have hci : c * R i j₀ = R i j := by simpa [smul_eq_mul, Matrix.col_apply] using congrFun hc i
  rw [← hci, (eq_div_iff hpos.ne').mpr hci₀, mul_comm]; rfl

/-! ### 2. Low-Rank Coupling Set and Scetbon Factorization -/

/-- The strictly positive probability simplex $\Delta_r^+$. -/
def posProbSimplex (r : ℕ) : Set (Fin r → ℝ) := {g | g ∈ probSimplex (Fin r) ∧ ∀ k, 0 < g k}

@[simp] theorem mem_posProbSimplex_iff {r : ℕ} {g : Fin r → ℝ} :
    g ∈ posProbSimplex r ↔ g ∈ probSimplex (Fin r) ∧ ∀ k, 0 < g k := by rfl

/-- The set $\Pi_{a, b}(r) = \{P \in \Pi_{a, b} : \mathrm{rk}_+(P) \le r\}$. -/
def lrCouplingSet {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : κ → ℝ) (r : ℕ) :
    Set (Matrix ι κ ℝ) := {P ∈ Matrix.transportPolytope a b | nonnegRank P ≤ r}

@[simp] theorem mem_lrCouplingSet_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} {r : ℕ} {P : Matrix ι κ ℝ} :
    P ∈ lrCouplingSet a b r ↔ P ∈ Matrix.transportPolytope a b ∧ nonnegRank P ≤ r := by rfl

/-- The factored coupling matrix $U \mathrm{diag}(1_r / g) V^\top$. -/
noncomputable def lrFactoredMatrix {ι κ : Type*} {r : ℕ}
    (U : Matrix ι (Fin r) ℝ) (V : Matrix κ (Fin r) ℝ) (g : Fin r → ℝ) : Matrix ι κ ℝ :=
  U * Matrix.diagonal (fun k ↦ (g k)⁻¹) * Vᵀ

theorem lrFactoredMatrix_def {ι κ : Type*} {r : ℕ}
    (U : Matrix ι (Fin r) ℝ) (V : Matrix κ (Fin r) ℝ) (g : Fin r → ℝ) :
    lrFactoredMatrix U V g = U * Matrix.diagonal (fun k ↦ (g k)⁻¹) * Vᵀ := by rfl

@[simp] theorem lrFactoredMatrix_apply {ι κ : Type*} {r : ℕ}
    (U : Matrix ι (Fin r) ℝ) (V : Matrix κ (Fin r) ℝ) (g : Fin r → ℝ) (i : ι) (j : κ) :
    lrFactoredMatrix U V g i j = ∑ k : Fin r, U i k * (g k)⁻¹ * V j k := by
  rw [lrFactoredMatrix_def, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mul_diagonal, Matrix.transpose_apply]

theorem lrFactoredMatrix_eq_sum_vecMulVec {ι κ : Type*} {r : ℕ}
    (U : Matrix ι (Fin r) ℝ) (V : Matrix κ (Fin r) ℝ) (g : Fin r → ℝ) :
    lrFactoredMatrix U V g =
      ∑ k : Fin r, Matrix.vecMulVec (fun i ↦ U i k) (fun j ↦ (g k)⁻¹ * V j k) := by
  ext i j; simp only [lrFactoredMatrix_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma lrFactoredMatrix_transpose {ι κ : Type*} {r : ℕ}
    (U : Matrix ι (Fin r) ℝ) (V : Matrix κ (Fin r) ℝ) (g : Fin r → ℝ) :
    (lrFactoredMatrix U V g)ᵀ = lrFactoredMatrix V U g := by
  ext j i; simp only [Matrix.transpose_apply, lrFactoredMatrix_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The factored low-rank feasible set $\mathcal{C}(a, b, r)$ from `\eqref{eq:lr_feasible_set}`. -/
def lrFeasibleSet {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : κ → ℝ) (r : ℕ) :
    Set (Matrix ι (Fin r) ℝ × Matrix κ (Fin r) ℝ × (Fin r → ℝ)) :=
  {x | (∀ i k, 0 ≤ x.1 i k) ∧ (∀ j k, 0 ≤ x.2.1 j k) ∧ (∀ k, 0 ≤ x.2.2 k) ∧
    x.1 *ᵥ 1 = a ∧ x.2.1 *ᵥ 1 = b ∧ x.1ᵀ *ᵥ 1 = x.2.2 ∧ x.2.1ᵀ *ᵥ 1 = x.2.2}

@[simp] theorem mem_lrFeasibleSet_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} {r : ℕ} {x : Matrix ι (Fin r) ℝ × Matrix κ (Fin r) ℝ × (Fin r → ℝ)} :
    x ∈ lrFeasibleSet a b r ↔ (∀ i k, 0 ≤ x.1 i k) ∧ (∀ j k, 0 ≤ x.2.1 j k) ∧
      (∀ k, 0 ≤ x.2.2 k) ∧ x.1 *ᵥ 1 = a ∧ x.2.1 *ᵥ 1 = b ∧
      x.1ᵀ *ᵥ 1 = x.2.2 ∧ x.2.1ᵀ *ᵥ 1 = x.2.2 := by rfl

/-- Characterization of `(U, V, g) ∈ lrFeasibleSet a b r` via `Matrix.transportPolytope`. -/
theorem mem_lrFeasibleSet_iff_transportPolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} {r : ℕ} {U : Matrix ι (Fin r) ℝ} {V : Matrix κ (Fin r) ℝ}
    {g : Fin r → ℝ} :
    (U, V, g) ∈ lrFeasibleSet a b r ↔
      U ∈ Matrix.transportPolytope a g ∧ V ∈ Matrix.transportPolytope b g := by
  rw [mem_lrFeasibleSet_iff, mem_transportPolytope_iff_mulVec_one,
    mem_transportPolytope_iff_mulVec_one]
  refine ⟨fun ⟨hU0, hV0, _, hUa, hVb, hUg, hVg⟩ ↦ ⟨⟨hU0, hUa, hUg⟩, ⟨hV0, hVb, hVg⟩⟩,
    fun ⟨⟨hU0, hUa, hUg⟩, ⟨hV0, hVb, hVg⟩⟩ ↦ ⟨hU0, hV0, fun k ↦ ?_, hUa, hVb, hUg, hVg⟩⟩
  change 0 ≤ g k; rw [(congrFun hUg k).symm, Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ by simpa using hU0 i k

/-- The union $\bigcup_{g \in \Delta_r^+} \Pi_{a, g, b}$ from `\eqref{eq:lr_ot}`. -/
def lrFactoredCouplings {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (r : ℕ) : Set (Matrix ι κ ℝ) :=
  ⋃ g ∈ posProbSimplex r, {P | ∃ U ∈ Matrix.transportPolytope a g,
    ∃ V ∈ Matrix.transportPolytope b g, P = lrFactoredMatrix U V g}

theorem mem_lrFactoredCouplings_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} {r : ℕ} {P : Matrix ι κ ℝ} :
    P ∈ lrFactoredCouplings a b r ↔ ∃ g ∈ posProbSimplex r, ∃ U ∈ Matrix.transportPolytope a g,
      ∃ V ∈ Matrix.transportPolytope b g, P = lrFactoredMatrix U V g := by
  simp [lrFactoredCouplings]

private lemma lrFactoredMatrix_mulVec_one {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    {U : Matrix ι (Fin r) ℝ} {V : Matrix κ (Fin r) ℝ} {g : Fin r → ℝ} {a : ι → ℝ}
    (hU0 : ∀ i k, 0 ≤ U i k) (hUa : U *ᵥ 1 = a) (hUg : Uᵀ *ᵥ 1 = g) (hVg : Vᵀ *ᵥ 1 = g) :
    lrFactoredMatrix U V g *ᵥ 1 = a := by
  ext i; simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, lrFactoredMatrix_apply]
  rw [Finset.sum_comm]
  have ht : ∀ k : Fin r, (∑ j : κ, U i k * (g k)⁻¹ * V j k) = U i k := fun k ↦ by
    have hcol : ∑ j : κ, V j k = g k := by simpa [Matrix.mulVec, dotProduct] using congrFun hVg k
    rw [← Finset.mul_sum, hcol]
    by_cases hgk : g k = 0
    · have hUi : U i k = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hU0 i' k).mp
        (by simpa [Matrix.mulVec, dotProduct, hgk] using congrFun hUg k) i (Finset.mem_univ i)
      simp [hgk, hUi]
    · rw [mul_assoc, inv_mul_cancel₀ hgk, mul_one]
  simp_rw [ht]; simpa [Matrix.mulVec, dotProduct] using congrFun hUa i

/-- Every `(U, V, g) ∈ lrFeasibleSet a b r` yields a coupling in `lrCouplingSet a b r`. -/
theorem lrFactoredMatrix_mem_lrCouplingSet_of_mem_lrFeasibleSet {ι κ : Type*}
    [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ} {r : ℕ} {U : Matrix ι (Fin r) ℝ}
    {V : Matrix κ (Fin r) ℝ} {g : Fin r → ℝ} (hmem : (U, V, g) ∈ lrFeasibleSet a b r) :
    lrFactoredMatrix U V g ∈ lrCouplingSet a b r := by
  rcases mem_lrFeasibleSet_iff.mp hmem with ⟨hU0, hV0, hg0, hUa, hVb, hUg, hVg⟩
  refine ⟨mem_transportPolytope_iff_mulVec_one.mpr ⟨fun i j ↦ ?_,
    lrFactoredMatrix_mulVec_one hU0 hUa hUg hVg, ?_⟩,
    nonnegRank_le_of_sum_vecMulVec (fun k i ↦ hU0 i k)
      (fun k j ↦ mul_nonneg (inv_nonneg.mpr (hg0 k)) (hV0 j k))
      (lrFactoredMatrix_eq_sum_vecMulVec U V g)⟩
  · rw [lrFactoredMatrix_apply]; exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (hU0 i k) (inv_nonneg.mpr (hg0 k))) (hV0 j k)
  · rw [lrFactoredMatrix_transpose]; exact lrFactoredMatrix_mulVec_one hV0 hVb hVg hUg

private lemma split_first_index_sum {r' r : ℕ} (hr' : 0 < r') (hrr' : r' ≤ r) (f : Fin r' → ℝ) :
    let φ : Fin r → Fin r' := fun k ↦
      if h : k.val ≤ r - r' then ⟨0, hr'⟩ else ⟨k.val - (r - r'), by omega⟩
    let w : Fin r → ℝ := fun k ↦ if k.val ≤ r - r' then ((r - r' + 1 : ℕ) : ℝ)⁻¹ else 1
    ∑ k : Fin r, w k * f (φ k) = ∑ k' : Fin r', f k' := by
  intro φ w; let S : Finset (Fin r) := Finset.univ.filter fun k ↦ k.val ≤ r - r'
  rw [← Finset.sum_add_sum_compl S]
  have hS : ∑ k ∈ S, w k * f (φ k) = f ⟨0, hr'⟩ := by
    have hcard : S.card = r - r' + 1 := by
      rw [← Finset.card_image_of_injective S Fin.val_injective, show S.image Fin.val =
        Finset.range (r - r' + 1) from Finset.ext fun x ↦ by
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range, S]
          exact ⟨fun ⟨k, hk, hkx⟩ ↦ hkx ▸ Nat.lt_succ_of_le hk,
            fun hx ↦ ⟨⟨x, by omega⟩, Nat.le_of_lt_succ hx, rfl⟩⟩, Finset.card_range]
    rw [Finset.sum_congr rfl (fun k hk ↦ show w k * f (φ k) =
        ((r - r' + 1 : ℕ) : ℝ)⁻¹ * f ⟨0, hr'⟩ by simp [w, φ, (Finset.mem_filter.mp hk).2]),
      Finset.sum_const, nsmul_eq_mul, hcard, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
  have hSc : ∑ k ∈ Sᶜ, w k * f (φ k) = ∑ k' ∈ ({⟨0, hr'⟩} : Finset (Fin r'))ᶜ, f k' := by
    refine Finset.sum_bij (fun k _ ↦ φ k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
      (fun k' hk' ↦ ?_) (fun k hk ↦ by simp [w, show ¬ k.val ≤ r - r' by simpa [S] using hk])
    · have hgt : ¬ k.val ≤ r - r' := by simpa [S] using hk
      simp [Finset.mem_compl, Finset.mem_singleton, Fin.ext_iff, φ, hgt]; omega
    · have h1 : ¬ k₁.val ≤ r - r' := by simpa [S] using hk₁
      have h2 : ¬ k₂.val ≤ r - r' := by simpa [S] using hk₂
      dsimp [φ] at heq; split_ifs at heq; simp only [Fin.ext_iff] at heq ⊢; omega
    · have hk'0 : k'.val ≠ 0 := by simpa [Fin.ext_iff] using hk'
      refine ⟨⟨k'.val + (r - r'), by omega⟩, by simp [S]; omega, ?_⟩
      have hgt : ¬ k'.val + (r - r') ≤ r - r' := by omega
      ext; simp [φ, hgt]
  rw [hS, hSc, ← Finset.sum_singleton f ⟨0, hr'⟩, Finset.sum_add_sum_compl]

private lemma sum_pos_of_nonneg_ne_zero {p : Type*} [Fintype p] {q : p → ℝ}
    (hq0 : ∀ x, 0 ≤ q x) (hqne : q ≠ 0) : 0 < ∑ x, q x := by
  rcases Function.ne_iff.mp hqne with ⟨x₀, hx₀⟩
  exact Finset.sum_pos' (fun x _ ↦ hq0 x) ⟨x₀, Finset.mem_univ x₀, lt_of_le_of_ne (hq0 x₀) hx₀.symm⟩

private lemma exists_posFactor_of_nonnegRank_le_of_ne_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} {r : ℕ} {P : Matrix ι κ ℝ}
    (hP : P ∈ Matrix.transportPolytope a b) (hrank : nonnegRank P ≤ r) (hPne : P ≠ 0) :
    ∃ (U : Matrix ι (Fin r) ℝ) (V : Matrix κ (Fin r) ℝ) (g : Fin r → ℝ),
      (∀ k, 0 < g k) ∧ (∑ k, g k = ∑ i, ∑ j, P i j) ∧
      U ∈ Matrix.transportPolytope a g ∧ V ∈ Matrix.transportPolytope b g ∧
      P = lrFactoredMatrix U V g := by
  rcases mem_transportPolytope_iff_mulVec_one.mp hP with ⟨hP0, hPa, hPb⟩
  set r' : ℕ := nonnegRank P
  rcases exists_nonnegRank_decomp hP0 with ⟨R, hRnn, hRrank, hPR⟩
  have hr'_pos : 0 < r' := by
    by_contra h0; exact hPne (hPR.trans (Finset.sum_eq_zero fun k _ ↦ by have := k.isLt; omega))
  choose u v hu0 hv0 hune hvne hRuv using
    fun k : Fin r' ↦ exists_vecMulVec_of_rank_eq_one_nonneg (hRnn k) (hRrank k)
  let α : Fin r' → ℝ := fun k ↦ ∑ i : ι, u k i; let β : Fin r' → ℝ := fun k ↦ ∑ j : κ, v k j
  have hα : ∀ k, 0 < α k := fun k ↦ sum_pos_of_nonneg_ne_zero (hu0 k) (hune k)
  have hβ : ∀ k, 0 < β k := fun k ↦ sum_pos_of_nonneg_ne_zero (hv0 k) (hvne k)
  have hPuv : ∀ i j, P i j = ∑ k : Fin r', u k i * v k j := fun i j ↦ by
    simpa [Matrix.sum_apply, hRuv, Matrix.vecMulVec_apply] using congrFun (congrFun hPR i) j
  let φ : Fin r → Fin r' := fun k ↦
    if h : k.val ≤ r - r' then ⟨0, hr'_pos⟩ else ⟨k.val - (r - r'), by omega⟩
  let w : Fin r → ℝ := fun k ↦ if k.val ≤ r - r' then ((r - r' + 1 : ℕ) : ℝ)⁻¹ else 1
  have hw : ∀ k, 0 < w k := fun k ↦ by
    dsimp [w]; split_ifs; exacts [inv_pos.mpr (Nat.cast_pos.mpr (by omega)), zero_lt_one]
  let g : Fin r → ℝ := fun k ↦ w k * (α (φ k) * β (φ k))
  let U : Matrix ι (Fin r) ℝ := Matrix.of fun i k ↦ w k * (u (φ k) i * β (φ k))
  let V : Matrix κ (Fin r) ℝ := Matrix.of fun j k ↦ w k * (α (φ k) * v (φ k) j)
  refine ⟨U, V, g, fun k ↦ mul_pos (hw k) (mul_pos (hα _) (hβ _)), ?_, ?_, ?_, ?_⟩
  · rw [split_first_index_sum hr'_pos hrank (fun k' ↦ α k' * β k')]
    simp_rw [show ∀ k' : Fin r', α k' * β k' = ∑ i : ι, ∑ j : κ, u k' i * v k' j from
      fun k' ↦ by simp only [α, β, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm], hPuv]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · refine mem_transportPolytope_iff_mulVec_one.mpr
      ⟨fun i k ↦ mul_nonneg (hw k).le (mul_nonneg (hu0 _ i) (hβ _).le), funext fun i ↦ ?_,
      funext fun k ↦ by simp [Matrix.mulVec, dotProduct, U, ← Finset.mul_sum, α, Finset.sum_mul,
        g]⟩
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, U, Matrix.of_apply]
    rw [split_first_index_sum hr'_pos hrank (fun k' ↦ u k' i * β k')]; simp_rw [β, Finset.mul_sum]
    rw [Finset.sum_comm]; exact (Finset.sum_congr rfl fun j _ ↦ (hPuv i j).symm).trans
      (by simpa [Matrix.mulVec, dotProduct] using congrFun hPa i)
  · refine mem_transportPolytope_iff_mulVec_one.mpr
      ⟨fun j k ↦ mul_nonneg (hw k).le (mul_nonneg (hα _).le (hv0 _ j)), funext fun j ↦ ?_,
      funext fun k ↦ by simp [Matrix.mulVec, dotProduct, V, β, Finset.mul_sum, g]⟩
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, V, Matrix.of_apply]
    rw [split_first_index_sum hr'_pos hrank (fun k' ↦ α k' * v k' j)]; simp_rw [α, Finset.sum_mul]
    rw [Finset.sum_comm]; exact (Finset.sum_congr rfl fun i _ ↦ (hPuv i j).symm).trans
      (by simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using congrFun hPb j)
  · ext i j; rw [lrFactoredMatrix_apply, hPuv i j]
    simp_rw [show ∀ k : Fin r, U i k * (g k)⁻¹ * V j k = w k * (u (φ k) i * v (φ k) j) from
      fun k ↦ by dsimp [U, V, g]; field_simp [(hw k).ne', (hα (φ k)).ne', (hβ (φ k)).ne']]
    exact (split_first_index_sum hr'_pos hrank (fun k' ↦ u k' i * v k' j)).symm

/-- Scetbon factorization `\eqref{eq:lr_ot}`: for `a ∈ probSimplex ι`, `b : κ → ℝ`, `r : ℕ`,
`lrCouplingSet a b r = lrFactoredCouplings a b r`. -/
theorem lrCouplingSet_eq_lrFactoredCouplings {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} (ha : a ∈ probSimplex ι) (b : κ → ℝ) (r : ℕ) :
    lrCouplingSet a b r = lrFactoredCouplings a b r := by
  ext P; constructor
  · rintro ⟨hP, hrank⟩
    have hsumP : ∑ i, ∑ j, P i j = 1 := sum_sum_eq_one_of_mem_transportPolytope ha hP
    rcases exists_posFactor_of_nonnegRank_le_of_ne_zero hP hrank
      (fun h0 ↦ by rw [h0] at hsumP; norm_num at hsumP) with ⟨U, V, g, hgpos, hgsum, hU, hV, hPeq⟩
    exact mem_lrFactoredCouplings_iff.mpr ⟨g, mem_posProbSimplex_iff.mpr
      ⟨mem_probSimplex_iff.mpr ⟨fun k ↦ (hgpos k).le, hgsum.trans hsumP⟩, hgpos⟩,
      U, hU, V, hV, hPeq⟩
  · intro hP; rcases mem_lrFactoredCouplings_iff.mp hP with ⟨g, _, U, hU, V, hV, rfl⟩
    exact lrFactoredMatrix_mem_lrCouplingSet_of_mem_lrFeasibleSet
      (mem_lrFeasibleSet_iff_transportPolytope.mpr ⟨hU, hV⟩)

/-- The image of `lrFeasibleSet a b r` under `lrFactoredMatrix` equals `lrCouplingSet a b r`. -/
theorem image_lrFactoredMatrix_lrFeasibleSet {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (r : ℕ) :
    (fun x : Matrix ι (Fin r) ℝ × Matrix κ (Fin r) ℝ × (Fin r → ℝ) ↦
      lrFactoredMatrix x.1 x.2.1 x.2.2) '' lrFeasibleSet a b r = lrCouplingSet a b r := by
  ext P; constructor
  · rintro ⟨⟨U, V, g⟩, hmem, rfl⟩
    exact lrFactoredMatrix_mem_lrCouplingSet_of_mem_lrFeasibleSet hmem
  · rintro ⟨hP, hrank⟩; by_cases hP0 : P = 0
    · subst hP0
      have ha0 : a = 0 := by
        simpa [Matrix.zero_mulVec] using ((mem_transportPolytope_iff_mulVec_one.mp hP).2.1).symm
      have hb0 : b = 0 := by simpa [Matrix.transpose_zero, Matrix.zero_mulVec] using
        ((mem_transportPolytope_iff_mulVec_one.mp hP).2.2).symm
      exact ⟨(0, 0, 0), by simp [mem_lrFeasibleSet_iff, ha0, hb0],
        by ext i j; simp [lrFactoredMatrix_apply]⟩
    · rcases exists_posFactor_of_nonnegRank_le_of_ne_zero hP hrank hP0 with
        ⟨U, V, g, _, _, hU, hV, hPeq⟩
      exact ⟨(U, V, g), mem_lrFeasibleSet_iff_transportPolytope.mpr ⟨hU, hV⟩, hPeq.symm⟩

/-- Reformulation `\eqref{eq:lr_ot}`:
$\inf_{\pi \in \Pi_{a, b}(r)} \langle \pi, C \rangle =
\inf_{(U, V, g) \in \mathcal{C}(a, b, r)} \langle U \mathrm{diag}(1_r / g) V^\top, C \rangle$. -/
theorem sInf_lrOT_eq_sInf_lrFeasibleSet {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (r : ℕ) (C : Matrix ι κ ℝ) :
    sInf ((fun P ↦ ⟪P, C⟫) '' lrCouplingSet a b r) =
      sInf ((fun x : Matrix ι (Fin r) ℝ × Matrix κ (Fin r) ℝ × (Fin r → ℝ) ↦
        ⟪lrFactoredMatrix x.1 x.2.1 x.2.2, C⟫) '' lrFeasibleSet a b r) := by
  rw [← image_lrFactoredMatrix_lrFeasibleSet a b r, Set.image_image]

/-! ### 3. Low-Rank LapOT Objective and Stable Feasible Set -/

/-- The low-rank LapOT objective from `\eqref{eq:lr_LapOT}` and Appendix A. -/
noncomputable def lrLapOTObjective {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (lamX lamY lam : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ)
    (U : Matrix ι (Fin r) ℝ) (V : Matrix κ (Fin r) ℝ) (g : Fin r → ℝ) : ℝ :=
  lapOTQuadObjective lamX lamY C L_X L_Y (lrFactoredMatrix U V g) -
    lam * (matrixEntropy U + matrixEntropy V + vecEntropy g)

theorem lrLapOTObjective_def {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (lamX lamY lam : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ)
    (U : Matrix ι (Fin r) ℝ) (V : Matrix κ (Fin r) ℝ) (g : Fin r → ℝ) :
    lrLapOTObjective lamX lamY lam C L_X L_Y U V g =
      lapOTQuadObjective lamX lamY C L_X L_Y (lrFactoredMatrix U V g) -
        lam * (matrixEntropy U + matrixEntropy V + vecEntropy g) := by rfl

/-- The stabilized feasible set $\mathcal{C}(a, b, r, \alpha)$ (`main.tex` L734). -/
def lrLapOTStableSet {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (r : ℕ) (alpha : ℝ) :
    Set (Matrix ι (Fin r) ℝ × Matrix κ (Fin r) ℝ × (Fin r → ℝ)) :=
  {x ∈ lrFeasibleSet a b r | ∀ k, alpha ≤ x.2.2 k}

theorem mem_lrLapOTStableSet_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} {r : ℕ} {alpha : ℝ}
    {x : Matrix ι (Fin r) ℝ × Matrix κ (Fin r) ℝ × (Fin r → ℝ)} :
    x ∈ lrLapOTStableSet a b r alpha ↔ x ∈ lrFeasibleSet a b r ∧ ∀ k, alpha ≤ x.2.2 k := by rfl

/-- The first Dykstra convex constraint set $\mathcal{C}_1(a, b, r, \alpha)$ (`main.tex` L754). -/
def lrLapOTC1 {ι κ : Type*} (a : ι → ℝ) (b : κ → ℝ) (r : ℕ) (alpha : ℝ) :
    Set (Matrix ι (Fin r) ℝ × Matrix κ (Fin r) ℝ × (Fin r → ℝ)) :=
  {x | (∀ i k, 0 ≤ x.1 i k) ∧ (∀ j k, 0 ≤ x.2.1 j k) ∧ (∀ k, 0 ≤ x.2.2 k) ∧
    x.1 *ᵥ 1 = a ∧ x.2.1 *ᵥ 1 = b ∧ ∀ k, alpha ≤ x.2.2 k}

@[simp] theorem mem_lrLapOTC1_iff {ι κ : Type*}
    {a : ι → ℝ} {b : κ → ℝ} {r : ℕ} {alpha : ℝ}
    {x : Matrix ι (Fin r) ℝ × Matrix κ (Fin r) ℝ × (Fin r → ℝ)} :
    x ∈ lrLapOTC1 a b r alpha ↔ (∀ i k, 0 ≤ x.1 i k) ∧ (∀ j k, 0 ≤ x.2.1 j k) ∧
      (∀ k, 0 ≤ x.2.2 k) ∧ x.1 *ᵥ 1 = a ∧ x.2.1 *ᵥ 1 = b ∧ ∀ k, alpha ≤ x.2.2 k := by rfl

/-- The second Dykstra convex constraint set $\mathcal{C}_2(r)$ (`main.tex` L755). -/
def lrLapOTC2 {ι κ : Type*} [Fintype ι] [Fintype κ] (r : ℕ) :
    Set (Matrix ι (Fin r) ℝ × Matrix κ (Fin r) ℝ × (Fin r → ℝ)) :=
  {x | (∀ i k, 0 ≤ x.1 i k) ∧ (∀ j k, 0 ≤ x.2.1 j k) ∧ (∀ k, 0 ≤ x.2.2 k) ∧
    x.1ᵀ *ᵥ 1 = x.2.2 ∧ x.2.1ᵀ *ᵥ 1 = x.2.2}

@[simp] theorem mem_lrLapOTC2_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    {x : Matrix ι (Fin r) ℝ × Matrix κ (Fin r) ℝ × (Fin r → ℝ)} :
    x ∈ lrLapOTC2 r ↔ (∀ i k, 0 ≤ x.1 i k) ∧ (∀ j k, 0 ≤ x.2.1 j k) ∧
      (∀ k, 0 ≤ x.2.2 k) ∧ x.1ᵀ *ᵥ 1 = x.2.2 ∧ x.2.1ᵀ *ᵥ 1 = x.2.2 := by rfl

/-- Decomposition $\mathcal{C}(a, b, r, \alpha) = \mathcal{C}_1(a, b, r, \alpha) \cap
\mathcal{C}_2(r)$ (`main.tex` L752–756). -/
theorem lrLapOTStableSet_eq_inter {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (r : ℕ) (alpha : ℝ) :
    lrLapOTStableSet a b r alpha = lrLapOTC1 a b r alpha ∩ lrLapOTC2 r := by
  ext x; simp only [Set.mem_inter_iff, mem_lrLapOTStableSet_iff, mem_lrFeasibleSet_iff,
    mem_lrLapOTC1_iff, mem_lrLapOTC2_iff]; tauto

/-- Convexity of $\mathcal{C}_1(a, b, r, \alpha)$. -/
theorem convex_lrLapOTC1 {ι κ : Type*}
    (a : ι → ℝ) (b : κ → ℝ) (r : ℕ) (alpha : ℝ) : Convex ℝ (lrLapOTC1 a b r alpha) := by
  rintro x hx y hy c₁ c₂ hc₁ hc₂ hsum
  rcases mem_lrLapOTC1_iff.mp hx with ⟨hxU, hxV, hxg, hxUa, hxVb, hxgα⟩
  rcases mem_lrLapOTC1_iff.mp hy with ⟨hyU, hyV, hyg, hyUa, hyVb, hygα⟩
  refine mem_lrLapOTC1_iff.mpr ⟨fun i k ↦ add_nonneg (mul_nonneg hc₁ (hxU i k))
    (mul_nonneg hc₂ (hyU i k)), fun j k ↦ add_nonneg (mul_nonneg hc₁ (hxV j k))
    (mul_nonneg hc₂ (hyV j k)), fun k ↦ add_nonneg (mul_nonneg hc₁ (hxg k))
    (mul_nonneg hc₂ (hyg k)),
    by simp [Matrix.add_mulVec, Matrix.smul_mulVec, hxUa, hyUa, ← add_smul, hsum],
    by simp [Matrix.add_mulVec, Matrix.smul_mulVec, hxVb, hyVb, ← add_smul, hsum], fun k ↦ ?_⟩
  simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc alpha = c₁ * alpha + c₂ * alpha := by rw [← add_mul, hsum, one_mul]
    _ ≤ c₁ * x.2.2 k + c₂ * y.2.2 k :=
      add_le_add (mul_le_mul_of_nonneg_left (hxgα k) hc₁) (mul_le_mul_of_nonneg_left (hygα k) hc₂)

/-- Convexity of $\mathcal{C}_2(r)$. -/
theorem convex_lrLapOTC2 {ι κ : Type*} [Fintype ι] [Fintype κ] (r : ℕ) :
    Convex ℝ (lrLapOTC2 (ι := ι) (κ := κ) r) := by
  rintro x hx y hy c₁ c₂ hc₁ hc₂ _
  rcases mem_lrLapOTC2_iff.mp hx with ⟨hxU, hxV, hxg, hxUg, hxVg⟩
  rcases mem_lrLapOTC2_iff.mp hy with ⟨hyU, hyV, hyg, hyUg, hyVg⟩
  refine mem_lrLapOTC2_iff.mpr ⟨fun i k ↦ add_nonneg (mul_nonneg hc₁ (hxU i k))
    (mul_nonneg hc₂ (hyU i k)), fun j k ↦ add_nonneg (mul_nonneg hc₁ (hxV j k))
    (mul_nonneg hc₂ (hyV j k)), fun k ↦ add_nonneg (mul_nonneg hc₁ (hxg k))
    (mul_nonneg hc₂ (hyg k)),
    by simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
      hxUg, hyUg],
    by simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
      hxVg, hyVg]⟩

/-- Convexity of $\mathcal{C}(a, b, r, \alpha)$. -/
theorem convex_lrLapOTStableSet {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (r : ℕ) (alpha : ℝ) : Convex ℝ (lrLapOTStableSet a b r alpha) := by
  rw [lrLapOTStableSet_eq_inter]; exact (convex_lrLapOTC1 a b r alpha).inter (convex_lrLapOTC2 r)

/-- Compactness of `lrFeasibleSet a b r`. -/
theorem isCompact_lrFeasibleSet {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (r : ℕ) : IsCompact (lrFeasibleSet a b r) := by
  let A : ℝ := ∑ i, a i; let B : ℝ := ∑ j, b j
  have hbox : IsCompact ({U : Matrix ι (Fin r) ℝ | ∀ i k, U i k ∈ Set.Icc 0 A} ×ˢ
      ({V : Matrix κ (Fin r) ℝ | ∀ j k, V j k ∈ Set.Icc 0 B} ×ˢ
        (Set.univ.pi fun _ : Fin r ↦ Set.Icc 0 A))) :=
    (IsCompact.matrix isCompact_Icc).prod
      ((IsCompact.matrix isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  have hclosed : IsClosed (lrFeasibleSet a b r) := by
    rw [show lrFeasibleSet a b r =
        (⋂ i, ⋂ k, {x | 0 ≤ x.1 i k}) ∩ (⋂ j, ⋂ k, {x | 0 ≤ x.2.1 j k}) ∩
        (⋂ k, {x | 0 ≤ x.2.2 k}) ∩ (⋂ i, {x | ∑ k, x.1 i k = a i}) ∩
        (⋂ j, {x | ∑ k, x.2.1 j k = b j}) ∩ (⋂ k, {x | ∑ i, x.1 i k = x.2.2 k}) ∩
        (⋂ k, {x | ∑ j, x.2.1 j k = x.2.2 k}) by
      ext x; simp [mem_lrFeasibleSet_iff, funext_iff, Matrix.mulVec, dotProduct, and_assoc]]
    repeat apply IsClosed.inter
    all_goals first
      | exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
          isClosed_le continuous_const (by fun_prop)
      | exact isClosed_iInter fun _ ↦ isClosed_le continuous_const (by fun_prop)
      | exact isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const
      | exact isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) (by fun_prop)
  refine IsCompact.of_isClosed_subset hbox hclosed fun ⟨U, V, g⟩ hmem ↦ ?_
  rcases mem_lrFeasibleSet_iff_transportPolytope.mp hmem with ⟨hU, hV⟩
  rcases Matrix.mem_transportPolytope.mp hU with ⟨hU0, hUm⟩
  rcases Matrix.mem_transportPolytope.mp hV with ⟨hV0, hVm⟩
  have hsumA := hUm.sum_eq; have hsumB := hVm.sum_eq
  rw [Matrix.hasMarginals_def] at hUm hVm
  have hg0 : ∀ k, 0 ≤ g k := fun k ↦ hUm.2 k ▸ Finset.sum_nonneg fun i _ ↦ hU0 i k
  have hgA : ∀ k, g k ≤ A := fun k ↦
    (Finset.single_le_sum (fun k' _ ↦ hg0 k') (Finset.mem_univ k)).trans hsumA.symm.le
  have hgB : ∀ k, g k ≤ B := fun k ↦
    (Finset.single_le_sum (fun k' _ ↦ hg0 k') (Finset.mem_univ k)).trans hsumB.symm.le
  exact ⟨fun i k ↦ ⟨hU0 i k, (Finset.single_le_sum (fun i' _ ↦ hU0 i' k)
      (Finset.mem_univ i)).trans ((hUm.2 k).le.trans (hgA k))⟩,
    fun j k ↦ ⟨hV0 j k, (Finset.single_le_sum (fun j' _ ↦ hV0 j' k)
      (Finset.mem_univ j)).trans ((hVm.2 k).le.trans (hgB k))⟩, fun k _ ↦ ⟨hg0 k, hgA k⟩⟩

/-- Compactness of $\mathcal{C}(a, b, r, \alpha)$. -/
theorem isCompact_lrLapOTStableSet {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (r : ℕ) (alpha : ℝ) : IsCompact (lrLapOTStableSet a b r alpha) := by
  have hclosed : IsClosed {x : Matrix ι (Fin r) ℝ × Matrix κ (Fin r) ℝ × (Fin r → ℝ) |
      ∀ k, alpha ≤ x.2.2 k} := by
    rw [show {x : Matrix ι (Fin r) ℝ × Matrix κ (Fin r) ℝ × (Fin r → ℝ) |
          ∀ k, alpha ≤ x.2.2 k} = ⋂ k : Fin r, {x | alpha ≤ x.2.2 k} by ext; simp]
    exact isClosed_iInter fun k ↦ isClosed_le continuous_const (by fun_prop)
  exact (isCompact_lrFeasibleSet a b r).inter_right hclosed

/-- Nonemptiness of $\mathcal{C}(a, b, r, \alpha)$ for probability marginals `a`, `b`, rank
`0 < r`, and `r * alpha ≤ 1`. -/
theorem lrLapOTStableSet_nonempty {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : a ∈ probSimplex ι) (hb : b ∈ probSimplex κ)
    {r : ℕ} (hr : 0 < r) {alpha : ℝ} (hra : (r : ℝ) * alpha ≤ 1) :
    (lrLapOTStableSet a b r alpha).Nonempty := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  let g : Fin r → ℝ := fun _ ↦ (r : ℝ)⁻¹
  have hg : g ∈ probSimplex (Fin r) :=
    mem_probSimplex_iff.mpr ⟨fun _ ↦ inv_nonneg.mpr hrpos.le, by simp [g, hrpos.ne']⟩
  have hle : ∀ k : Fin r, alpha ≤ g k := fun _ ↦ by
    dsimp [g]; rw [← one_div, le_div_iff₀ hrpos, mul_comm]; exact hra
  exact ⟨(Matrix.vecMulVec a g, Matrix.vecMulVec b g, g), mem_lrLapOTStableSet_iff.mpr
    ⟨mem_lrFeasibleSet_iff_transportPolytope.mpr
      ⟨vecMulVec_mem_transportPolytope ha hg, vecMulVec_mem_transportPolytope hb hg⟩, hle⟩⟩

/-- Continuity of `lrLapOTObjective` on triples `(U, V, g)` with strictly nonzero `g`. -/
theorem continuousOn_lrLapOTObjective {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (lamX lamY lam : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ) :
    ContinuousOn (fun x : Matrix ι (Fin r) ℝ × Matrix κ (Fin r) ℝ × (Fin r → ℝ) ↦
      lrLapOTObjective lamX lamY lam C L_X L_Y x.1 x.2.1 x.2.2) {x | ∀ k, x.2.2 k ≠ 0} := by
  rw [show (fun x : Matrix ι (Fin r) ℝ × Matrix κ (Fin r) ℝ × (Fin r → ℝ) ↦
      lrLapOTObjective lamX lamY lam C L_X L_Y x.1 x.2.1 x.2.2) = fun x ↦
      lapOTObjective lamX lamY 0 C L_X L_Y (lrFactoredMatrix x.1 x.2.1 x.2.2) -
        lam * (matrixEntropy x.1 + matrixEntropy x.2.1 + vecEntropy x.2.2) from
    funext fun x ↦ by simp [lrLapOTObjective_def, lapOTQuadObjective_def, lapOTObjective_def]]
  have hfact : ContinuousOn (fun x : Matrix ι (Fin r) ℝ × Matrix κ (Fin r) ℝ × (Fin r → ℝ) ↦
      lrFactoredMatrix x.1 x.2.1 x.2.2) {x | ∀ k, x.2.2 k ≠ 0} := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    simp_rw [lrFactoredMatrix_apply]
    refine continuousOn_finsetSum Finset.univ fun k _ ↦ ?_
    have hg : ContinuousOn
        (fun x : Matrix ι (Fin r) ℝ × Matrix κ (Fin r) ℝ × (Fin r → ℝ) ↦ (x.2.2 k)⁻¹)
        {x | ∀ k, x.2.2 k ≠ 0} := ContinuousOn.inv₀ (by fun_prop) fun _ hx ↦ hx k
    exact ((Continuous.continuousOn (by fun_prop)).mul hg).mul
      (Continuous.continuousOn (by fun_prop))
  have hent : Continuous (fun x : Matrix ι (Fin r) ℝ × Matrix κ (Fin r) ℝ × (Fin r → ℝ) ↦
      lam * (matrixEntropy x.1 + matrixEntropy x.2.1 + vecEntropy x.2.2)) :=
    continuous_const.mul (((continuous_matrixEntropy.comp continuous_fst).add
      (continuous_matrixEntropy.comp (continuous_fst.comp continuous_snd))).add
      (continuous_vecEntropy.comp (continuous_snd.comp continuous_snd)))
  exact ((continuous_lapOTObjective lamX lamY 0 C L_X L_Y).comp_continuousOn hfact).sub
    hent.continuousOn

/-- Existence of a minimizer for `\eqref{eq:lr_LapOT}` over $\mathcal{C}(a, b, r, \alpha)$ under
probability marginals, `0 < r`, `0 < alpha`, and `r * alpha ≤ 1`. -/
theorem exists_isMinOn_lrLapOTObjective {ι κ : Type*} [Fintype ι] [Fintype κ]
    (lamX lamY lam : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ)
    {a : ι → ℝ} {b : κ → ℝ} (ha : a ∈ probSimplex ι) (hb : b ∈ probSimplex κ)
    {r : ℕ} (hr : 0 < r) {alpha : ℝ} (halpha : 0 < alpha) (hra : (r : ℝ) * alpha ≤ 1) :
    ∃ x ∈ lrLapOTStableSet a b r alpha,
      IsMinOn (fun y ↦ lrLapOTObjective lamX lamY lam C L_X L_Y y.1 y.2.1 y.2.2)
        (lrLapOTStableSet a b r alpha) x := by
  have hsub : lrLapOTStableSet a b r alpha ⊆ {x | ∀ k, x.2.2 k ≠ 0} := fun x hx k ↦
    (lt_of_lt_of_le halpha ((mem_lrLapOTStableSet_iff.mp hx).2 k)).ne'
  exact (isCompact_lrLapOTStableSet a b r alpha).exists_isMinOn
    (lrLapOTStableSet_nonempty ha hb hr hra)
    ((continuousOn_lrLapOTObjective lamX lamY lam C L_X L_Y).mono hsub)

end Papers.arxiv_2607_16178
