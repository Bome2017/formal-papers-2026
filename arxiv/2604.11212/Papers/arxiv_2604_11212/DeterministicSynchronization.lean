module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie-Pierre Béal, Vincent Jugé, Eugene
   Gilburg, Jean Mairesse, Dominique Perrin, "Sofic measures", arXiv:2604.11212 (v2),
   https://arxiv.org/abs/2604.11212v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11212.ExteriorOrderBound
public import PaperLib.Computability.Automata.DeterministicMortality

/-!
# Deterministic Synchronization Delay and Unambiguous Matrix Rank Bounds

Formalization of Remark 5.5 (`\label{remarkSynchro}`, `soficMeasures.tex:874-884`) of
Béal, Jugé, Gilburg, Mairesse, and Perrin, *Sofic measures* (`arXiv:2604.11212` v2), under
standard Lean axioms only:
- **Row-monomial weight-independence**: `IsRowMonomial`, `indicatorZeroOne`,
  `rowMonomial_prod_card_le_one`, `rowMonomial_prod_ne_zero_iff`,
  `rowMonomial_rank_le_one_iff_indicatorZeroOne`, `rowMonomial_exteriorPowerMap_two_eq_zero_iff`,
  and the `Matrix.supportNFA` bridge.
- **Synchronization & delay**: `NFA.IsSynchronizingWordPartial`, `NFA.IsDefinite`,
  `rank_prod_indicatorMatrix_le_one_iff_isSynchronizingWordPartial`,
  `NFA.isSynchronizingWordPartial_iff_isD1DirectingWord`,
  `DFA.toNFA_isSynchronizingWordPartial_iff`, `definite_isDeterministic_synchronizingDelay_le`,
  `definite_dfa_synchronizing_le`, and `definite_dfa_resetThreshold_le`.
- **Unambiguous & weighted**: `isUnambiguous_prod_indicatorMatrix_eq_ite`,
  `definite_isUnambiguous_indicator_rank_le_one`, and `definite_supported_rank_le_one`.
- **Non-vacuity witness**: `deterministicSynchronization_nonvacuous`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_11212

open Matrix Finset

/-! ### 1. Row-Monomial Matrices and Weight Independence -/

/-- A family `T` of `n × n` real matrices is **row-monomial** if each row of each `T a` has at
most one nonzero entry. -/
def IsRowMonomial {α : Type*} {n : ℕ} (T : α → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (a : α) (i : Fin n), (Finset.univ.filter fun j : Fin n ↦ T a i j ≠ 0).card ≤ 1

theorem isRowMonomial_def {α : Type*} {n : ℕ} (T : α → Matrix (Fin n) (Fin n) ℝ) :
    IsRowMonomial T =
      ∀ (a : α) (i : Fin n), (Finset.univ.filter fun j : Fin n ↦ T a i j ≠ 0).card ≤ 1 := by rfl

@[simp] theorem isRowMonomial_iff {α : Type*} {n : ℕ} (T : α → Matrix (Fin n) (Fin n) ℝ) :
    IsRowMonomial T ↔
      ∀ (a : α) (i : Fin n), (Finset.univ.filter fun j : Fin n ↦ T a i j ≠ 0).card ≤ 1 := by rfl

/-- The `{0, 1}` support indicator matrix family associated with `T`. -/
def indicatorZeroOne {α : Type*} {n : ℕ} (T : α → Matrix (Fin n) (Fin n) ℝ) (a : α) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if T a i j ≠ 0 then 1 else 0

theorem indicatorZeroOne_def {α : Type*} {n : ℕ} (T : α → Matrix (Fin n) (Fin n) ℝ) (a : α) :
    indicatorZeroOne T a = Matrix.of fun i j ↦ if T a i j ≠ 0 then 1 else 0 := by rfl

@[simp] theorem indicatorZeroOne_apply {α : Type*} {n : ℕ} (T : α → Matrix (Fin n) (Fin n) ℝ)
    (a : α) (i j : Fin n) :
    indicatorZeroOne T a i j = if T a i j ≠ 0 then 1 else 0 := by rfl

/-- Every entry of `indicatorZeroOne T a` is non-negative. -/
theorem indicatorZeroOne_nonneg {α : Type*} {n : ℕ} (T : α → Matrix (Fin n) (Fin n) ℝ)
    (a : α) (i j : Fin n) : 0 ≤ indicatorZeroOne T a i j := by
  rw [indicatorZeroOne_apply]; split_ifs <;> norm_num

/-- Every row of `indicatorZeroOne T a` has at most one nonzero entry when `IsRowMonomial T`. -/
theorem isRowMonomial_indicatorZeroOne {α : Type*} {n : ℕ}
    {T : α → Matrix (Fin n) (Fin n) ℝ} (hT : IsRowMonomial T) :
    IsRowMonomial (indicatorZeroOne T) := by
  rw [isRowMonomial_iff] at hT ⊢; intro a i
  refine (Finset.card_le_card fun j hj ↦ ?_).trans (hT a i)
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, fun h0 ↦ hj.2 (by simp [indicatorZeroOne_apply, h0])⟩

private lemma mul_zero_row {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {i : Fin n}
    (h0 : ∀ k : Fin n, A i k = 0) (j : Fin n) : (A * B) i j = 0 := by
  rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by simp [h0 k]

private lemma mul_entry_eq_of_unique {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i : Fin n, (Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card ≤ 1)
    {i k : Fin n} (hk : A i k ≠ 0) (j : Fin n) : (A * B) i j = A i k * B k j := by
  have huniq : ∀ k' : Fin n, A i k' ≠ 0 → k' = k := fun k' hk' ↦
    Finset.card_le_one.mp (hA i) k' (Finset.mem_filter.mpr ⟨Finset.mem_univ k', hk'⟩)
      k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · intro k' _ hk'ne
    have hk'0 : A i k' = 0 := by by_contra hne; exact hk'ne (huniq k' hne)
    simp [hk'0]
  · intro hk_not; exact absurd (Finset.mem_univ k) hk_not

private lemma mul_row_card_le_one {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i : Fin n, (Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card ≤ 1)
    (hB : ∀ i : Fin n, (Finset.univ.filter fun j : Fin n ↦ B i j ≠ 0).card ≤ 1) (i : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ (A * B) i j ≠ 0).card ≤ 1 := by
  by_cases hex : ∃ k : Fin n, A i k ≠ 0
  · rcases hex with ⟨k, hk⟩
    refine (Finset.card_le_card fun j hj ↦ ?_).trans (hB k)
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, fun hB0 ↦ hj.2 (by rw [mul_entry_eq_of_unique hA hk j, hB0, mul_zero])⟩
  · push Not at hex
    have hzero : Finset.univ.filter (fun j : Fin n ↦ (A * B) i j ≠ 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro j _; rw [not_not]; exact mul_zero_row hex j
    simp [hzero]

/-- If `T` is row-monomial, then every word product `(w.map T).prod` has at most one nonzero
entry per row. -/
theorem rowMonomial_prod_card_le_one {α : Type*} {n : ℕ}
    {T : α → Matrix (Fin n) (Fin n) ℝ} (hT : IsRowMonomial T) (w : List α) (i : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ (w.map T).prod i j ≠ 0).card ≤ 1 := by
  rw [isRowMonomial_iff] at hT
  induction w generalizing i with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    refine (Finset.card_le_card (t := {i}) fun j hj ↦ ?_).trans (by simp)
    rw [Finset.mem_filter] at hj; by_contra hij
    exact hj.2 (by simp [Ne.symm (Finset.notMem_singleton.mp hij)])
  | cons a w ih => rw [List.map_cons, List.prod_cons]; exact mul_row_card_le_one (hT a) ih i

/-- Entrywise nonzero pattern of products of row-monomial matrices depends only on their
`{0, 1}` support matrices `indicatorZeroOne T`. -/
theorem rowMonomial_prod_ne_zero_iff {α : Type*} {n : ℕ}
    {T : α → Matrix (Fin n) (Fin n) ℝ} (hT : IsRowMonomial T) (w : List α) (i j : Fin n) :
    (w.map T).prod i j ≠ 0 ↔ (w.map (indicatorZeroOne T)).prod i j ≠ 0 := by
  have hT' := (isRowMonomial_iff T).mp hT
  have hInd := (isRowMonomial_iff (indicatorZeroOne T)).mp (isRowMonomial_indicatorZeroOne hT)
  induction w generalizing i j with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    by_cases hex : ∃ k : Fin n, T a i k ≠ 0
    · rcases hex with ⟨k, hk⟩
      have hkI : indicatorZeroOne T a i k ≠ 0 := by simp [indicatorZeroOne_apply, hk]
      rw [mul_entry_eq_of_unique (hT' a) hk j, mul_entry_eq_of_unique (hInd a) hkI j,
        mul_ne_zero_iff, mul_ne_zero_iff, and_iff_right hk, and_iff_right hkI]
      exact ih k j
    · push Not at hex
      have hInd0 : ∀ k : Fin n, indicatorZeroOne T a i k = 0 := fun k ↦ by
        simp [indicatorZeroOne_apply, hex k]
      simp [mul_zero_row hex j, mul_zero_row hInd0 j]

private lemma rank_le_one_of_forall_col_eq_zero {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (h0 : ∀ i j : Fin n, P i j = 0) : P.rank ≤ 1 := by
  have hP : P = Matrix.vecMulVec 0 0 := by ext i j; simp [Matrix.vecMulVec, h0 i j]
  rw [hP]; exact Matrix.rank_vecMulVec_le _ _

private lemma rank_le_one_of_single_col {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (q₀ : Fin n)
    (hq : ∀ i j : Fin n, j ≠ q₀ → P i j = 0) : P.rank ≤ 1 := by
  classical
  have hP : P = Matrix.vecMulVec (fun i ↦ P i q₀) (Pi.single q₀ 1) := by
    ext i j; by_cases hj : j = q₀
    · subst hj; simp [Matrix.vecMulVec]
    · simp [Matrix.vecMulVec, Pi.single_apply, hj, hq i j hj]
  rw [hP]; exact Matrix.rank_vecMulVec_le _ _

private lemma rank_le_one_iff_col_card_le_one {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ i : Fin n, (Finset.univ.filter fun j : Fin n ↦ P i j ≠ 0).card ≤ 1) :
    P.rank ≤ 1 ↔ (Finset.univ.filter fun j : Fin n ↦ ∃ i : Fin n, P i j ≠ 0).card ≤ 1 := by
  classical
  constructor
  · intro hrk; rw [Finset.card_le_one]; intro j₁ hj₁ j₂ hj₂
    rw [Finset.mem_filter] at hj₁ hj₂; by_contra hjne
    rcases hj₁.2 with ⟨i₁, hi₁⟩; rcases hj₂.2 with ⟨i₂, hi₂⟩
    have huniq : ∀ {i a b : Fin n}, P i a ≠ 0 → a ≠ b → P i b = 0 := fun {i _ _} ha hab ↦ by
      by_contra hb; exact hab (Finset.card_le_one.mp (hP i) _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩) _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩))
    have hP12 := huniq hi₁ hjne; have hP21 := huniq hi₂ (Ne.symm hjne)
    let v : Fin n → LinearMap.range P.mulVecLin := fun j ↦
      ⟨P.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩
    let L : (Fin 2 → ℝ) →ₗ[ℝ] LinearMap.range P.mulVecLin :=
      { toFun := fun g ↦ g 0 • v j₁ + g 1 • v j₂
        map_add' := fun g h ↦ by simp [add_smul]; abel
        map_smul' := fun c g ↦ by simp [smul_smul, smul_add] }
    have hL_inj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]; intro g hg
      have hg_val : g 0 • (v j₁).1 + g 1 • (v j₂).1 = 0 := by
        simpa [L] using congrArg Subtype.val hg
      have hv : ∀ i j, (v j).1 i = P i j := fun i j ↦ by
        simp [v, Matrix.mulVec, dotProduct, Pi.single_apply]
      have hg0 : g 0 = 0 := (by
        have hr := congrFun hg_val i₁
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          hv, hP12, mul_zero, add_zero, mul_eq_zero] at hr; exact hr.resolve_right hi₁)
      have hg1 : g 1 = 0 := (by
        have hr := congrFun hg_val i₂
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          hv, hP21, mul_zero, zero_add, mul_eq_zero] at hr; exact hr.resolve_right hi₂)
      ext k; fin_cases k <;> simp [hg0, hg1]
    have hfin := LinearMap.finrank_le_finrank_of_injective hL_inj
    rw [Module.finrank_fin_fun] at hfin; change 2 ≤ P.rank at hfin; omega
  · intro hcard; by_cases hex : ∃ j₀ i₀ : Fin n, P i₀ j₀ ≠ 0
    · rcases hex with ⟨j₀, i₀, hi₀⟩
      refine rank_le_one_of_single_col j₀ fun i j hj ↦ ?_; by_contra hne
      exact hj (Finset.card_le_one.mp hcard j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hne⟩⟩)
        j₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i₀, hi₀⟩⟩))
    · push Not at hex; exact rank_le_one_of_forall_col_eq_zero fun i j ↦ hex j i

/-- **Remark 5.5, rank form**: for row-monomial `T`,
`(w.map T).prod.rank ≤ 1 ↔ (w.map (indicatorZeroOne T)).prod.rank ≤ 1`. -/
theorem rowMonomial_rank_le_one_iff_indicatorZeroOne {α : Type*} {n : ℕ}
    {T : α → Matrix (Fin n) (Fin n) ℝ} (hT : IsRowMonomial T) (w : List α) :
    ((w.map T).prod).rank ≤ 1 ↔ ((w.map (indicatorZeroOne T)).prod).rank ≤ 1 := by
  rw [rank_le_one_iff_col_card_le_one (rowMonomial_prod_card_le_one hT w),
    rank_le_one_iff_col_card_le_one
      (rowMonomial_prod_card_le_one (isRowMonomial_indicatorZeroOne hT) w)]
  refine iff_of_eq (congrArg (· ≤ 1) (congrArg Finset.card ?_))
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact exists_congr fun i ↦ rowMonomial_prod_ne_zero_iff hT w i j

/-- **Remark 5.5, exterior-power form**: vanishing of
`exteriorPower.map 2 (w.map T).prod.mulVecLin` is independent of nonzero weights. -/
theorem rowMonomial_exteriorPowerMap_two_eq_zero_iff {α : Type*} {n : ℕ}
    {T : α → Matrix (Fin n) (Fin n) ℝ} (hT : IsRowMonomial T) (w : List α) :
    exteriorPower.map 2 (w.map T).prod.mulVecLin = 0 ↔
      exteriorPower.map 2 (w.map (indicatorZeroOne T)).prod.mulVecLin = 0 := by
  rw [matrix_exteriorPowerMap_succ_eq_zero_iff_rank_le,
    matrix_exteriorPowerMap_succ_eq_zero_iff_rank_le]
  exact rowMonomial_rank_le_one_iff_indicatorZeroOne hT w

/-- Every row-monomial matrix family `T` has a deterministic support NFA `Matrix.supportNFA T`. -/
theorem isDeterministic_supportNFA_of_isRowMonomial {α : Type*} {n : ℕ}
    {T : α → Matrix (Fin n) (Fin n) ℝ} (hT : IsRowMonomial T) :
    (Matrix.supportNFA T).IsDeterministic := by
  rw [NFA.isDeterministic_iff]; rw [isRowMonomial_iff] at hT
  intro i a j₁ hj₁ j₂ hj₂
  rw [Matrix.supportNFA_step, Set.mem_ofPred_eq] at hj₁ hj₂
  exact Finset.card_le_one.mp (hT a i)
    j₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, ne_of_gt hj₁⟩)
    j₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, ne_of_gt hj₂⟩)

/-- For entrywise non-negative `T`, `indicatorZeroOne T` equals
`(Matrix.supportNFA T).indicatorMatrix (R := ℝ)`. -/
theorem indicatorZeroOne_eq_indicatorMatrix_supportNFA {α : Type*} {n : ℕ}
    {T : α → Matrix (Fin n) (Fin n) ℝ} (hnonneg : ∀ a i j, 0 ≤ T a i j) :
    indicatorZeroOne T = (Matrix.supportNFA T).indicatorMatrix (R := ℝ) := by
  classical
  ext a i j
  rw [indicatorZeroOne_apply, NFA.indicatorMatrix_apply, Matrix.supportNFA_step, Set.mem_ofPred_eq]
  have hiff : T a i j ≠ 0 ↔ 0 < T a i j :=
    ⟨fun h ↦ lt_of_le_of_ne (hnonneg a i j) (Ne.symm h), ne_of_gt⟩
  simp [hiff]

/-- Weight-independence stated in terms of `(Matrix.supportNFA T).indicatorMatrix` for
non-negative row-monomial `T`. -/
theorem rowMonomial_rank_le_one_iff_supportNFA {α : Type*} {n : ℕ}
    {T : α → Matrix (Fin n) (Fin n) ℝ} (hnonneg : ∀ a i j, 0 ≤ T a i j)
    (hT : IsRowMonomial T) (w : List α) :
    ((w.map T).prod).rank ≤ 1 ↔
      ((w.map ((Matrix.supportNFA T).indicatorMatrix (R := ℝ))).prod).rank ≤ 1 := by
  rw [← indicatorZeroOne_eq_indicatorMatrix_supportNFA hnonneg]
  exact rowMonomial_rank_le_one_iff_indicatorZeroOne hT w

/-! ### 2. Synchronization Characterizations for Partial Deterministic Automata and DFAs -/

/-- A word `w` is **synchronizing** for `M : NFA α σ` if `M.evalFrom Set.univ w` has at most one
state. -/
def NFA.IsSynchronizingWordPartial {α σ : Type*} (M : NFA α σ) (w : List α) : Prop :=
  (M.evalFrom Set.univ w).Subsingleton

theorem NFA.isSynchronizingWordPartial_def {α σ : Type*} (M : NFA α σ) (w : List α) :
    NFA.IsSynchronizingWordPartial M w = (M.evalFrom Set.univ w).Subsingleton := by rfl

@[simp] theorem NFA.isSynchronizingWordPartial_iff {α σ : Type*} (M : NFA α σ) (w : List α) :
    NFA.IsSynchronizingWordPartial M w ↔ (M.evalFrom Set.univ w).Subsingleton := by rfl

/-- An automaton `M : NFA α σ` is **definite** if all words of some length `ℓ` are
synchronizing. -/
def NFA.IsDefinite {α σ : Type*} (M : NFA α σ) : Prop :=
  ∃ ℓ : ℕ, ∀ w : List α, w.length = ℓ → NFA.IsSynchronizingWordPartial M w

theorem NFA.isDefinite_def {α σ : Type*} (M : NFA α σ) :
    NFA.IsDefinite M =
      ∃ ℓ : ℕ, ∀ w : List α, w.length = ℓ → NFA.IsSynchronizingWordPartial M w := by rfl

@[simp] theorem NFA.isDefinite_iff {α σ : Type*} (M : NFA α σ) :
    NFA.IsDefinite M ↔
      ∃ ℓ : ℕ, ∀ w : List α, w.length = ℓ → NFA.IsSynchronizingWordPartial M w := by rfl

/-- The `{0, 1}` indicator transition matrices of a deterministic `NFA` are row-monomial. -/
theorem isRowMonomial_indicatorMatrix_of_isDeterministic {α : Type*} {n : ℕ}
    {M : NFA α (Fin n)} (hdet : M.IsDeterministic) :
    IsRowMonomial (M.indicatorMatrix (R := ℝ)) := by
  classical
  rw [NFA.isDeterministic_iff] at hdet; rw [isRowMonomial_iff]; intro a i; rw [Finset.card_le_one]
  intro j₁ hj₁ j₂ hj₂; rw [Finset.mem_filter] at hj₁ hj₂
  have h1 : j₁ ∈ M.step i a := by
    by_contra hn; exact hj₁.2 (by simp [NFA.indicatorMatrix_apply, hn])
  have h2 : j₂ ∈ M.step i a := by
    by_contra hn; exact hj₂.2 (by simp [NFA.indicatorMatrix_apply, hn])
  exact hdet i a h1 h2

private lemma evalFrom_supportNFA_indicatorMatrix {α σ R : Type*}
    [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    (M : NFA α σ) (S : Set σ) (w : List α) :
    (Matrix.supportNFA (M.indicatorMatrix (R := R))).evalFrom S w = M.evalFrom S w := by
  induction w generalizing S with
  | nil => rfl
  | cons a w ih =>
    have hstep :
        (Matrix.supportNFA (M.indicatorMatrix (R := R))).stepSet S a = M.stepSet S a := by
      ext q; simp only [NFA.mem_stepSet, NFA.supportNFA_indicatorMatrix]
    simp [NFA.evalFrom_cons, hstep, ih]

private lemma prod_map_nonneg_real {α : Type*} {n : ℕ} {T : α → Matrix (Fin n) (Fin n) ℝ}
    (hT : ∀ a i j, 0 ≤ T a i j) (w : List α) (i j : Fin n) : 0 ≤ (w.map T).prod i j := by
  induction w generalizing i j with
  | nil => simp only [List.map_nil, List.prod_nil, Matrix.one_apply]; split_ifs <;> norm_num
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hT a i k) (ih k j)

/-- For partial deterministic `M`, the indicator matrix product has rank at most `1` iff `w` is
synchronizing for `M`. -/
theorem rank_prod_indicatorMatrix_le_one_iff_isSynchronizingWordPartial {α : Type*} {n : ℕ}
    {M : NFA α (Fin n)} (hdet : M.IsDeterministic) (w : List α) :
    ((w.map (M.indicatorMatrix (R := ℝ))).prod).rank ≤ 1 ↔ NFA.IsSynchronizingWordPartial M w := by
  have hT := isRowMonomial_indicatorMatrix_of_isDeterministic hdet
  rw [rank_le_one_iff_col_card_le_one (rowMonomial_prod_card_le_one hT w),
    NFA.isSynchronizingWordPartial_iff, Finset.card_le_one]
  have hmem : ∀ j : Fin n,
      (∃ i : Fin n, (w.map (M.indicatorMatrix (R := ℝ))).prod i j ≠ 0) ↔
        j ∈ M.evalFrom Set.univ w := fun j ↦ by
    rw [NFA.mem_evalFrom_iff_exists]; refine exists_congr fun i ↦ ?_; simp only [Set.mem_univ,
      true_and, ← evalFrom_supportNFA_indicatorMatrix (R := ℝ) M {i} w,
      Matrix.mem_evalFrom_supportNFA_iff_pos (M.indicatorMatrix_nonneg (R := ℝ))]
    exact ⟨fun hne ↦ lt_of_le_of_ne
        (prod_map_nonneg_real (M.indicatorMatrix_nonneg (R := ℝ)) w i j) (Ne.symm hne), ne_of_gt⟩
  exact ⟨fun h j₁ hj₁ j₂ hj₂ ↦ h j₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem _).mpr hj₁⟩)
    j₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem _).mpr hj₂⟩),
    fun hsub j₁ hj₁ j₂ hj₂ ↦ hsub ((hmem _).mp (Finset.mem_filter.mp hj₁).2)
      ((hmem _).mp (Finset.mem_filter.mp hj₂).2)⟩

/-- On a nonempty state space, total `NFA` partial synchronization equals `IsD1DirectingWord`. -/
theorem NFA.isSynchronizingWordPartial_iff_isD1DirectingWord {α σ : Type*} [Nonempty σ]
    {M : NFA α σ} (htot : M.IsTotal) (w : List α) :
    NFA.IsSynchronizingWordPartial M w ↔ M.IsD1DirectingWord w := by
  rw [NFA.isD1DirectingWord_iff]; constructor
  · intro hsub; rcases htot.evalFrom_nonempty Set.univ_nonempty w with ⟨q, hq⟩
    have huniv : M.evalFrom Set.univ w = {q} := hsub.eq_singleton_of_mem hq
    refine ⟨q, ?_⟩; rw [NFA.isD1DirectingWordTo_iff]; intro p
    have hp_sub : M.evalFrom {p} w ⊆ {q} := huniv ▸ M.evalFrom_mono (Set.subset_univ {p}) w
    rcases htot.evalFrom_nonempty (Set.singleton_nonempty p) w with ⟨r, hr⟩
    have hrq : r = q := Set.mem_singleton_iff.mp (hp_sub hr); subst hrq
    exact Set.Subset.antisymm hp_sub (Set.singleton_subset_iff.mpr hr)
  · rintro ⟨q, hq⟩; rw [NFA.isD1DirectingWordTo_iff] at hq
    have huniv : M.evalFrom Set.univ w = {q} := by
      ext r; rw [NFA.mem_evalFrom_iff_exists, Set.mem_singleton_iff]
      exact ⟨fun ⟨p, _, hp⟩ ↦ by rwa [hq p, Set.mem_singleton_iff] at hp,
        fun hr ↦ by obtain ⟨p⟩ := ‹Nonempty σ›; exact ⟨p, Set.mem_univ _, by rw [hq p]; exact hr⟩⟩
    rw [NFA.isSynchronizingWordPartial_iff, huniv]; exact Set.subsingleton_singleton

/-- On a nonempty state space, `D.toNFA` synchronization coincides with `D.IsSynchronizingWord`. -/
theorem DFA.toNFA_isSynchronizingWordPartial_iff {α σ : Type*} [Nonempty σ]
    (D : DFA α σ) (w : List α) :
    NFA.IsSynchronizingWordPartial D.toNFA w ↔ D.IsSynchronizingWord w := by
  rw [NFA.isSynchronizingWordPartial_iff_isD1DirectingWord (NFA.isTotal_toNFA D) w,
    NFA.isD1DirectingWord_iff, DFA.isSynchronizingWord_iff]
  refine exists_congr fun q ↦ ?_
  simp only [NFA.isD1DirectingWordTo_iff, DFA.isSynchronizingWordTo_iff, DFA.toNFA_evalFrom_match,
    Set.singleton_eq_singleton_iff]

/-! ### 3. Quadratic `n.choose 2` Synchronization Delay Bound -/

private lemma prod_rank_le_one_choose_of_exists {α : Type*} {n : ℕ}
    (T : α → Matrix (Fin n) (Fin n) ℝ)
    (hk : ∃ ℓ : ℕ, ∀ w : List α, w.length = ℓ → ((w.map T).prod).rank ≤ 1) :
    ∀ w : List α, n.choose 2 ≤ w.length → ((w.map T).prod).rank ≤ 1 := by
  classical
  let S : Set (Matrix (Fin n) (Fin n) ℝ) := Set.range T
  have hdrop : ∃ k : ℕ, ∀ ms : List (Matrix (Fin n) (Fin n) ℝ),
      ms.length = k → (∀ A ∈ ms, A ∈ S) → ms.prod.rank < 2 := by
    obtain ⟨ℓ, hℓ⟩ := hk; refine ⟨ℓ, fun ms hms_len hms_mem ↦ ?_⟩
    have hex : ∀ i : Fin ms.length, ∃ a : α, T a = ms[i.1] := fun i ↦
      hms_mem ms[i.1] (List.getElem_mem i.2)
    let u : List α := List.ofFn fun i : Fin ms.length ↦ Classical.choose (hex i)
    have hu_map : u.map T = ms := List.ext_getElem (by simp [u]) fun i _ hi₂ ↦ by
      simp only [u, List.getElem_map, List.getElem_ofFn]; exact Classical.choose_spec (hex ⟨i, hi₂⟩)
    rw [← hu_map]; exact Nat.lt_succ_of_le (hℓ u (by simp [u, hms_len]))
  intro w hw; rw [← Nat.lt_succ_iff]
  exact prod_rank_lt_choose_of_exists S hdrop (w.map T) (by simpa using hw)
    (fun A hA ↦ by rcases List.mem_map.mp hA with ⟨a, _, rfl⟩; exact ⟨a, rfl⟩)

/-- **Remark 5.5, quadratic delay bound for definite partial DFAs**:
every word of length at least `n.choose 2` is synchronizing for a definite deterministic `NFA` on
`Fin n`. -/
theorem definite_isDeterministic_synchronizingDelay_le {α : Type*} {n : ℕ}
    {M : NFA α (Fin n)} (hdet : M.IsDeterministic) (hdef : NFA.IsDefinite M) :
    ∀ w : List α, n.choose 2 ≤ w.length → NFA.IsSynchronizingWordPartial M w := by
  obtain ⟨ℓ, hℓ⟩ := (NFA.isDefinite_iff M).mp hdef
  intro w hw; rw [← rank_prod_indicatorMatrix_le_one_iff_isSynchronizingWordPartial hdet w]
  exact prod_rank_le_one_choose_of_exists (M.indicatorMatrix (R := ℝ)) ⟨ℓ, fun u hu ↦
    (rank_prod_indicatorMatrix_le_one_iff_isSynchronizingWordPartial hdet u).mpr (hℓ u hu)⟩ w hw

/-- **Corollary, total definite DFAs**: every word of length at least
`n.choose 2` is synchronizing for a definite complete `DFA` on `Fin n` (`0 < n`). -/
theorem definite_dfa_synchronizing_le {α : Type*} {n : ℕ} (hn : 0 < n)
    {D : DFA α (Fin n)} (hdef : NFA.IsDefinite D.toNFA) :
    ∀ w : List α, n.choose 2 ≤ w.length → D.IsSynchronizingWord w := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro w hw; rw [← DFA.toNFA_isSynchronizingWordPartial_iff D w]
  exact definite_isDeterministic_synchronizingDelay_le (NFA.isDeterministic_toNFA D) hdef w hw

/-- A definite complete `DFA` on `Fin n` over a nonempty alphabet (`0 < n`) is synchronizing. -/
theorem definite_dfa_isSynchronizing {α : Type*} {n : ℕ} [Nonempty α] (hn : 0 < n)
    {D : DFA α (Fin n)} (hdef : NFA.IsDefinite D.toNFA) : D.IsSynchronizing := by
  rw [DFA.isSynchronizing_iff]; obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨List.replicate (n.choose 2) a, definite_dfa_synchronizing_le hn hdef _ (by simp)⟩

/-- A definite complete `DFA` on `Fin n` over a nonempty alphabet (`0 < n`) has reset threshold
at most `n.choose 2`. -/
theorem definite_dfa_resetThreshold_le {α : Type*} {n : ℕ} [Nonempty α] (hn : 0 < n)
    {D : DFA α (Fin n)} (hdef : NFA.IsDefinite D.toNFA) : D.resetThreshold ≤ n.choose 2 := by
  rw [DFA.resetThreshold_def]
  obtain ⟨a⟩ := ‹Nonempty α›
  exact Nat.sInf_le ⟨List.replicate (n.choose 2) a, List.length_replicate,
    definite_dfa_synchronizing_le hn hdef _ List.length_replicate.ge⟩

/-! ### 4. Unambiguous Automata and General Weighted Rank Drop -/

private lemma prod_map_indicatorMatrix_real_eq_natCast {α σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : NFA α σ) (w : List α) (i j : σ) :
    ((w.map (M.indicatorMatrix (R := ℝ))).prod) i j =
      (((w.map (M.indicatorMatrix (R := ℕ))).prod) i j : ℝ) := by
  classical
  induction w generalizing i j with
  | nil => simp only [List.map_nil, List.prod_nil, Matrix.one_apply]; split_ifs <;> simp
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply, List.map_cons, List.prod_cons,
      Matrix.mul_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.cast_mul, ih k j, NFA.indicatorMatrix_apply, NFA.indicatorMatrix_apply]
    split_ifs <;> simp

/-- For an unambiguous `NFA` `M`, every word product of `M.indicatorMatrix (R := ℝ)` is `{0, 1}`-
valued with `(i, j)`-entry `1` iff `j ∈ M.evalFrom {i} w`. -/
theorem isUnambiguous_prod_indicatorMatrix_eq_ite {α σ : Type*} [Fintype σ] [DecidableEq σ]
    {M : NFA α σ} (hUnamb : M.IsUnambiguous) (w : List α) (i j : σ)
    [Decidable (j ∈ M.evalFrom {i} w)] :
    ((w.map (M.indicatorMatrix (R := ℝ))).prod) i j =
      if j ∈ M.evalFrom {i} w then 1 else 0 := by
  have hle : ((w.map (M.indicatorMatrix (R := ℕ))).prod) i j ≤ 1 :=
    (NFA.isUnambiguous_iff_prod_indicatorMatrix_le_one M).mp hUnamb w i j
  have hpos : 0 < ((w.map (M.indicatorMatrix (R := ℕ))).prod) i j ↔ j ∈ M.evalFrom {i} w := by
    rw [← Matrix.mem_evalFrom_supportNFA_iff_pos (M.indicatorMatrix_nonneg (R := ℕ)),
      evalFrom_supportNFA_indicatorMatrix (R := ℕ)]
  rw [prod_map_indicatorMatrix_real_eq_natCast]
  split_ifs with hj
  · have hlt := hpos.mpr hj
    simp [show ((w.map (M.indicatorMatrix (R := ℕ))).prod) i j = 1 by omega]
  · have hnot : ¬ (0 < ((w.map (M.indicatorMatrix (R := ℕ))).prod) i j) := by rwa [hpos]
    simp [show ((w.map (M.indicatorMatrix (R := ℕ))).prod) i j = 0 by omega]

private lemma rank_le_one_of_evalFrom_zero {α : Type*} {n : ℕ}
    {M : NFA α (Fin n)} {w : List α} {P : Matrix (Fin n) (Fin n) ℝ}
    (hsync : NFA.IsSynchronizingWordPartial M w)
    (hzero : ∀ i j : Fin n, j ∉ M.evalFrom {i} w → P i j = 0) : P.rank ≤ 1 := by
  have hsub : ∀ i j : Fin n, j ∈ M.evalFrom {i} w → j ∈ M.evalFrom Set.univ w :=
    fun i j hj ↦ M.evalFrom_mono (Set.subset_univ {i}) w hj
  rw [NFA.isSynchronizingWordPartial_iff] at hsync
  rcases (M.evalFrom Set.univ w).eq_empty_or_nonempty with hemp | ⟨q₀, hq₀⟩
  · refine rank_le_one_of_forall_col_eq_zero fun i j ↦ hzero i j fun hj ↦ ?_
    have := hsub i j hj; rw [hemp] at this; exact this
  · have hsing : M.evalFrom Set.univ w = {q₀} := hsync.eq_singleton_of_mem hq₀
    refine rank_le_one_of_single_col q₀ fun i j hj ↦ hzero i j fun hjmem ↦ ?_
    have := hsub i j hjmem; rw [hsing, Set.mem_singleton_iff] at this; exact hj this

/-- In an unambiguous `NFA`, any synchronizing word yields an indicator product of rank `≤ 1`. -/
theorem isSynchronizingWordPartial_indicator_rank_le_one_of_isUnambiguous {α : Type*} {n : ℕ}
    {M : NFA α (Fin n)} (hUnamb : M.IsUnambiguous) {w : List α}
    (hsync : NFA.IsSynchronizingWordPartial M w) :
    ((w.map (M.indicatorMatrix (R := ℝ))).prod).rank ≤ 1 := by
  classical
  refine rank_le_one_of_evalFrom_zero hsync fun i j hj ↦ ?_
  rw [isUnambiguous_prod_indicatorMatrix_eq_ite hUnamb w i j]; simp [hj]

/-- **Remark 5.5, unambiguous indicator case**: if an unambiguous `NFA`
`M` on `Fin n` is definite, then `((w.map (M.indicatorMatrix (R := ℝ))).prod).rank ≤ 1` for all
words of length at least `n.choose 2`. -/
theorem definite_isUnambiguous_indicator_rank_le_one {α : Type*} {n : ℕ}
    {M : NFA α (Fin n)} (hUnamb : M.IsUnambiguous) (hDef : NFA.IsDefinite M) :
    ∀ w : List α, n.choose 2 ≤ w.length →
      ((w.map (M.indicatorMatrix (R := ℝ))).prod).rank ≤ 1 := by
  obtain ⟨ℓ, hℓ⟩ := (NFA.isDefinite_iff M).mp hDef
  exact prod_rank_le_one_choose_of_exists (M.indicatorMatrix (R := ℝ)) ⟨ℓ, fun w hw ↦
    isSynchronizingWordPartial_indicator_rank_le_one_of_isUnambiguous hUnamb (hℓ w hw)⟩

private lemma prod_map_eq_zero_of_not_mem_evalFrom {α : Type*} {n : ℕ}
    (M : NFA α (Fin n)) (T : α → Matrix (Fin n) (Fin n) ℝ)
    (hsupp : ∀ a i j, T a i j ≠ 0 → j ∈ M.step i a) :
    ∀ (w : List α) (i j : Fin n), j ∉ M.evalFrom {i} w → (w.map T).prod i j = 0
  | [], i, j, hj => by have hij : i ≠ j := fun h ↦ hj (by simp [h]); simp [hij]
  | a :: w, i, j, hj => by
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k ∈ M.step i a
    · have hjw : j ∉ M.evalFrom {k} w := fun hmem ↦ hj <| by
        rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
        exact ⟨k, hk, hmem⟩
      rw [prod_map_eq_zero_of_not_mem_evalFrom M T hsupp w k j hjw, mul_zero]
    · have hT0 : T a i k = 0 := by by_contra hne; exact hk (hsupp a i k hne)
      rw [hT0, zero_mul]

/-- Any synchronizing word of `M` produces a product of rank `≤ 1` under any weighting `T`
supported on `M`. -/
theorem isSynchronizingWordPartial_supported_rank_le_one {α : Type*} {n : ℕ}
    {M : NFA α (Fin n)} {T : α → Matrix (Fin n) (Fin n) ℝ}
    (hsupp : ∀ a i j, T a i j ≠ 0 → j ∈ M.step i a) {w : List α}
    (hsync : NFA.IsSynchronizingWordPartial M w) : ((w.map T).prod).rank ≤ 1 :=
  rank_le_one_of_evalFrom_zero hsync (prod_map_eq_zero_of_not_mem_evalFrom M T hsupp w)

/-- **Remark 5.5, weighted form**: for entrywise non-negative `T` whose
support NFA is contained in a definite `NFA` `M` on `Fin n`, every word of length at least
`n.choose 2` satisfies `((w.map T).prod).rank ≤ 1`. -/
theorem definite_supported_rank_le_one {α : Type*} {n : ℕ}
    {M : NFA α (Fin n)} {T : α → Matrix (Fin n) (Fin n) ℝ}
    (hnonneg : ∀ a i j, 0 ≤ T a i j)
    (hsupp : ∀ i a, (Matrix.supportNFA T).step i a ⊆ M.step i a)
    (hDef : NFA.IsDefinite M) :
    ∀ w : List α, n.choose 2 ≤ w.length → ((w.map T).prod).rank ≤ 1 := by
  have hsupp' : ∀ a i j, T a i j ≠ 0 → j ∈ M.step i a := fun a i j hne ↦
    hsupp i a (by simpa [Matrix.supportNFA_step] using lt_of_le_of_ne (hnonneg a i j) (Ne.symm hne))
  obtain ⟨ℓ, hℓ⟩ := (NFA.isDefinite_iff M).mp hDef
  exact prod_rank_le_one_choose_of_exists T
    ⟨ℓ, fun w hw ↦ isSynchronizingWordPartial_supported_rank_le_one hsupp' (hℓ w hw)⟩

/-! ### 5. Joint Standing-Hypothesis Non-Vacuity Witness -/

section StandingNonVacuity

private def definiteWitnessWeight (i : Fin 3) : ℝ :=
  match i.1 with
  | 0 => 1 / 2
  | 1 => 2 / 3
  | _ => 3

private def definiteWitnessDFA : DFA Bool (Fin 3) where
  step i a := match i.1, a with
    | 0, false => 1
    | 1, false => 2
    | _, false => 2
    | _, true => 0
  start := 0
  accept := {2}

private def definiteWitnessMatrix (a : Bool) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if definiteWitnessDFA.step i a = j then definiteWitnessWeight i else 0

/-- Joint non-vacuity witness for Section 5 (Remark 5.5): over the
nonempty alphabet `Bool` and `Fin 3` (`3 ≥ 2`), `D` is a definite complete `DFA` whose underlying
`NFA` is deterministic and unambiguous with `0 < D.resetThreshold ≤ Nat.choose 3 2`, and `T` is a
nonnegative, non-`{0, 1}` row-monomial matrix family supported on `D.toNFA`. -/
theorem deterministicSynchronization_nonvacuous :
    ∃ (D : DFA Bool (Fin 3)) (T : Bool → Matrix (Fin 3) (Fin 3) ℝ),
      NFA.IsDefinite D.toNFA ∧
      D.toNFA.IsDeterministic ∧
      D.toNFA.IsUnambiguous ∧
      IsRowMonomial T ∧
      (∀ a i j, 0 ≤ T a i j) ∧
      (∀ i a, (Matrix.supportNFA T).step i a ⊆ D.toNFA.step i a) ∧
      T false 0 1 = 1 / 2 ∧
      T false 0 1 ≠ 0 ∧
      T false 0 1 ≠ 1 ∧
      T false 1 2 = 2 / 3 ∧
      T false 2 2 = 3 ∧
      D.IsSynchronizing ∧
      0 < D.resetThreshold ∧
      D.resetThreshold ≤ Nat.choose 3 2 ∧
      (∀ w : List Bool, Nat.choose 3 2 ≤ w.length → ((w.map T).prod).rank ≤ 1) := by
  have hdef : NFA.IsDefinite definiteWitnessDFA.toNFA := by
    refine ⟨2, fun w hw ↦ ?_⟩
    match w with
    | [] => simp at hw
    | [_] => simp at hw
    | [a, b] =>
      rw [DFA.toNFA_isSynchronizingWordPartial_iff, DFA.isSynchronizingWord_iff]
      simp only [DFA.isSynchronizingWordTo_iff]
      cases a <;> cases b
      · exact ⟨2, fun p ↦ by fin_cases p <;> rfl⟩
      · exact ⟨0, fun p ↦ by fin_cases p <;> rfl⟩
      · exact ⟨1, fun p ↦ by fin_cases p <;> rfl⟩
      · exact ⟨0, fun p ↦ by fin_cases p <;> rfl⟩
    | _ :: _ :: _ :: _ =>
      simp only [List.length_cons] at hw
      omega
  have hdet : definiteWitnessDFA.toNFA.IsDeterministic :=
    NFA.isDeterministic_toNFA definiteWitnessDFA
  have hunamb : definiteWitnessDFA.toNFA.IsUnambiguous := hdet.isUnambiguous
  have hrow : IsRowMonomial definiteWitnessMatrix := by
    rw [isRowMonomial_iff]
    intro a i
    refine (Finset.card_le_card (t := {definiteWitnessDFA.step i a}) fun j hj ↦ ?_).trans
      (by simp)
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_singleton]
    by_contra hne
    have h0 : definiteWitnessMatrix a i j = 0 := by
      change (if definiteWitnessDFA.step i a = j then definiteWitnessWeight i else 0) = 0
      simp [Ne.symm hne]
    exact hj.2 h0
  have hnonneg : ∀ a i j, 0 ≤ definiteWitnessMatrix a i j := by
    intro a i j
    change 0 ≤ if definiteWitnessDFA.step i a = j then definiteWitnessWeight i else 0
    split_ifs
    · fin_cases i <;> norm_num [definiteWitnessWeight]
    · exact le_rfl
  have hsupp : ∀ i a,
      (Matrix.supportNFA definiteWitnessMatrix).step i a ⊆ definiteWitnessDFA.toNFA.step i a := by
    intro i a j hj
    rw [Matrix.supportNFA_step, Set.mem_ofPred_eq] at hj
    change 0 < (if definiteWitnessDFA.step i a = j then definiteWitnessWeight i else 0) at hj
    split_ifs at hj with heq
    · rw [DFA.toNFA_step, Set.mem_singleton_iff]
      exact heq.symm
    · exact absurd hj (lt_irrefl 0)
  have h01 : definiteWitnessMatrix false 0 1 = 1 / 2 := by
    simp [definiteWitnessMatrix, definiteWitnessDFA, definiteWitnessWeight]
  have h01_ne0 : definiteWitnessMatrix false 0 1 ≠ 0 := by rw [h01]; norm_num
  have h01_ne1 : definiteWitnessMatrix false 0 1 ≠ 1 := by rw [h01]; norm_num
  have h12 : definiteWitnessMatrix false 1 2 = 2 / 3 := by
    simp [definiteWitnessMatrix, definiteWitnessDFA, definiteWitnessWeight]
  have h22 : definiteWitnessMatrix false 2 2 = 3 := by
    simp [definiteWitnessMatrix, definiteWitnessDFA, definiteWitnessWeight]
  have hsync : definiteWitnessDFA.IsSynchronizing :=
    definite_dfa_isSynchronizing (by decide : 0 < 3) hdef
  have hpos_rt : 0 < definiteWitnessDFA.resetThreshold := by
    by_contra h0
    have hrt0 : definiteWitnessDFA.resetThreshold = 0 := by omega
    obtain ⟨w, hw_len, hw_sync⟩ := definiteWitnessDFA.exists_isSynchronizingWord_length_eq hsync
    rw [hrt0, List.length_eq_zero_iff] at hw_len
    subst hw_len
    rw [DFA.isSynchronizingWord_iff] at hw_sync
    obtain ⟨q, hq⟩ := hw_sync
    rw [DFA.isSynchronizingWordTo_iff] at hq
    have hq0 : (0 : Fin 3) = q := hq 0
    have hq1 : (1 : Fin 3) = q := hq 1
    exact absurd (hq0.trans hq1.symm) (by decide)
  have hle_rt : definiteWitnessDFA.resetThreshold ≤ Nat.choose 3 2 :=
    definite_dfa_resetThreshold_le (by decide : 0 < 3) hdef
  have hrank := definite_supported_rank_le_one hnonneg hsupp hdef
  exact ⟨definiteWitnessDFA, definiteWitnessMatrix, hdef, hdet, hunamb, hrow, hnonneg, hsupp,
    h01, h01_ne0, h01_ne1, h12, h22, hsync, hpos_rt, hle_rt, hrank⟩

end StandingNonVacuity

end Papers.arxiv_2604_11212
