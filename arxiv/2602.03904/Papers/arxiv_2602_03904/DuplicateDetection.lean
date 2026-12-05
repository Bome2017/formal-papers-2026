module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debjyoti Chatterjee, Shashi Bajaj
   Mukherjee, "Frequency Sensitive Duplicate Detection Using Multi-Metric Spaces",
   arXiv:2602.03904 (v1), https://arxiv.org/abs/2602.03904. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03904.Multisets
public import Papers.arxiv_2602_03904.MultiReal
public import Papers.arxiv_2602_03904.MultiMetric

/-!
# Frequency-Sensitive Duplicate Detection

Formalizes the multi-metric duplicate detection model, criterion, examples, pairwise algorithm,
complexity counts, blocking/indexing, threshold-based pruning, and sliding-window streaming
detection from Sections 6 and 7 of Chatterjee and Mukherjee, *Frequency Sensitive Duplicate
Detection Using Multi-Metric Spaces* (`arXiv:2602.03904v1`).

## Main declarations

- `Record`: database record over an attribute universe `A`, modeled as `Mset A`.
- `absDiffMult`: multiplicity imbalance function $f(k, \ell) = |k - \ell|$.
- `elemMultiDist` and `recordDist`: elementary multi-distance $R_0^{f(k,\ell)}$ and aggregate
  record distance $\delta(T_i, T_j) = \sum_{a \in A} d(P_a^{C_{T_i}(a)}, P_a^{C_{T_j}(a)})$.
- `recordDist_eq_zero_iff`, `recordDist_symm`, `recordDist_triangle`,
  `recordInducedMultiMetric`, `recordInducedMultiMetric_dist_same_base`, and
  `recordInducedMultiMetric_absDiff_witness`: metric properties of $\delta$ and its realization
  from a multi-metric on a bounding multiset $T$.
- `IsDuplicate`, `IsDuplicate.refl`, `IsDuplicate.symm`, `IsDuplicate.mono_threshold`, and
  `IsDuplicate.mono_func`: duplicate detection criterion $\delta(T_i, T_j) < \varepsilon$,
  reflexivity/symmetry, and monotonicity in threshold $\varepsilon$ and multiplicity penalty $f$.
- `indicatorRecord`, `recordDist_indicator_eq_hamming`, and `recordDist_all_one_eq_zero`:
  classical set-indicator compatibility recovering Hamming distance $R_0^{\#(S_1 \triangle S_2)}$
  and vanishing distance on multiplicity-$1$ records.
- `supportCollapse_example`: Section 6.1 support-collapse example (`main.tex:541-557`).
- `numericalExample_not_duplicate` and `numericalExample_self_duplicate`: Section 7 numerical
  example (`main.tex:606-651`).
- `analyticalExample_retail`: Section 7.1 retail transaction example (`main.tex:659-703`).
- `pairwiseCandidateIndices`, `pairwiseCandidateIndices_length`, `detectDuplicates`,
  `mem_detectDuplicates_iff`, `recordDist_eq_sum_sup_support`, and
  `total_attribute_evaluations_eq`: Section 7.3 Algorithm 1 (`\label{alg:duplicate_detection}`)
  and Section 7.4 $\binom{n}{2}$ pairwise and $\binom{n}{2}m$ attribute comparison counts
  (`main.tex:725-794`).
- `multiplicitySignature`, `multiplicitySignature_injective`,
  `recordDist_absDiff_of_disjoint_support`, `blockRecords`, `blocking_preserves_duplicates`,
  `blocking_nonvacuity_witness`, `sum_block_comparisons_le`, `partialRecordDist`,
  `partialRecordDist_le_recordDist`, and `threshold_pruning_sound`: Section 7.5 blocking,
  within-block comparison bound, and threshold-based pruning (`main.tex:795-856`).
- `slidingWindow`, `streamingStep`, `streamingStep_length_le`, `streamingStep_fst_eq_true_iff`,
  `streamingStep_complete_of_sound_cand`, `streamingExample_steps`, and
  `streamingExample_streamingStep`: Section 7.6 sliding-window streaming duplicate detection and
  analytical example (`main.tex:860-1009`).

## Source correspondence

- Section 6.1 (`main.tex:537-577`): `Record`, `supportCollapse_example`.
- Section 6.2 (`main.tex:579-605`): `absDiffMult`, `elemMultiDist`, `recordDist`,
  `recordDist_eq_zero_iff`, `recordDist_symm`, `recordDist_triangle`,
  `recordInducedMultiMetric`, `recordInducedMultiMetric_dist_same_base`,
  `recordInducedMultiMetric_absDiff_witness`, `IsDuplicate`, `IsDuplicate.refl`,
  `IsDuplicate.symm`.
- Section 7 (`main.tex:606-651`): `numericalExample_not_duplicate`,
  `numericalExample_self_duplicate`.
- Section 7.1 (`main.tex:659-703`): `analyticalExample_retail`.
- Section 7.2 (`main.tex:705-724`): `IsDuplicate.mono_threshold`, `IsDuplicate.mono_func`,
  `indicatorRecord`, `recordDist_indicator_eq_hamming`, `recordDist_all_one_eq_zero`.
- Section 7.3 & 7.4 (`main.tex:725-794`, `\label{alg:duplicate_detection}`):
  `pairwiseCandidateIndices`, `pairwiseCandidateIndices_length`, `detectDuplicates`,
  `mem_detectDuplicates_iff`, `recordDist_eq_sum_sup_support`,
  `total_attribute_evaluations_eq`.
- Section 7.5 (`main.tex:795-856`): `multiplicitySignature`, `multiplicitySignature_injective`,
  `recordDist_absDiff_of_disjoint_support`, `blockRecords`, `blocking_preserves_duplicates`,
  `blocking_nonvacuity_witness`, `sum_block_comparisons_le`, `partialRecordDist`,
  `partialRecordDist_le_recordDist`, `threshold_pruning_sound`.
- Section 7.6 (`main.tex:860-1009`): `slidingWindow`, `streamingStep`, `streamingStep_length_le`,
  `streamingStep_fst_eq_true_iff`, `streamingStep_complete_of_sound_cand`,
  `streamingExample_steps`, `streamingExample_streamingStep`.

## Formalization notes

1. In Section 7 (`main.tex:611-624`), for $T_i = \{a_1^2, a_2^1, a_3^3\}$ and
   $T_j = \{a_1^1, a_2^2, a_3^2\}$, `main.tex:622` evaluates $|C_{T_i}(a_3) - C_{T_j}(a_3)|$ as
   $|3 - 1| = 2$ rather than $|3 - 2| = 1$, obtaining $\delta(T_i, T_j) = R_0^4$ instead of
   $R_0^3$. Since $R_0^3 > R_0^2 = \varepsilon$, $T_i$ and $T_j$ remain non-duplicates
   (`numericalExample_not_duplicate`).
2. In Section 7.6 (`main.tex:947, 982, 991-999`), for $T_1 = \{a^1, b^2, c^0\}$ and
   $T_3 = \{a^0, b^2, c^1\}$ with $\varepsilon = R_0^2$, `main.tex:993-994` sums
   $R_0^1 + R_0^0 + R_0^1 = R_0^3$ instead of $R_0^2$ and writes $\delta(T_3, T_1) > \varepsilon$.
   In fact $\delta(T_3, T_1) = R_0^2 = \varepsilon$, so $\neg(\delta(T_3, T_1) < \varepsilon)$ and
   $T_3$ is still not flagged as a duplicate (`streamingExample_steps`,
   `streamingExample_streamingStep`).
-/

public section

namespace Papers.arxiv_2602_03904

/-- Database record over an attribute universe $A$, modeled as a multiset
$C_T : A \to \mathbb{N}$. -/
abbrev Record (A : Type*) := Mset A

/-- Canonical multiplicity-imbalance mapping $f(k, \ell) = |k - \ell|$. -/
def absDiffMult (k ℓ : ℕ) : ℕ :=
  Int.natAbs ((k : ℤ) - (ℓ : ℤ))

@[simp]
theorem absDiffMult_self (k : ℕ) : absDiffMult k k = 0 := by
  simp [absDiffMult]

theorem absDiffMult_eq_zero_iff {k ℓ : ℕ} : absDiffMult k ℓ = 0 ↔ k = ℓ := by
  unfold absDiffMult
  omega

theorem absDiffMult_comm (k ℓ : ℕ) : absDiffMult k ℓ = absDiffMult ℓ k := by
  unfold absDiffMult
  omega

theorem absDiffMult_triangle (k ℓ m : ℕ) :
    absDiffMult k m ≤ absDiffMult k ℓ + absDiffMult ℓ m := by
  unfold absDiffMult
  omega

/-- Elementary coordinate distance $d(P_a^k, P_a^\ell) = R_0^{f(k,\ell)} \in m(\mathbb{R}^+)$. -/
def elemMultiDist (f : ℕ → ℕ → ℕ) (k ℓ : ℕ) : NonnegMultiReal :=
  NonnegMultiReal.ofNatMult (f k ℓ)

@[simp]
theorem elemMultiDist_val (f : ℕ → ℕ → ℕ) (k ℓ : ℕ) :
    (elemMultiDist f k ℓ).1.val = 0 := by
  unfold elemMultiDist
  rfl

@[simp]
theorem elemMultiDist_mult (f : ℕ → ℕ → ℕ) (k ℓ : ℕ) :
    (elemMultiDist f k ℓ).1.mult = f k ℓ := by
  unfold elemMultiDist
  rfl

/-- Aggregate multi-metric distance between two records over a finite attribute universe $A$:
$\delta(T_i, T_j) = \sum_{a \in A} d(P_a^{C_{T_i}(a)}, P_a^{C_{T_j}(a)})$. -/
noncomputable def recordDist {A : Type*} [Fintype A] (f : ℕ → ℕ → ℕ)
    (T₁ T₂ : Record A) : NonnegMultiReal :=
  ∑ a : A, elemMultiDist f (T₁.count a) (T₂.count a)

theorem recordDist_eq_ofNatMult {A : Type*} [Fintype A] (f : ℕ → ℕ → ℕ) (T₁ T₂ : Record A) :
    recordDist f T₁ T₂ = NonnegMultiReal.ofNatMult (∑ a : A, f (T₁.count a) (T₂.count a)) := by
  classical
  unfold recordDist elemMultiDist
  induction (Finset.univ : Finset A) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, NonnegMultiReal.ofNatMult_add]

theorem recordDist_eq_zero_iff {A : Type*} [Fintype A] {f : ℕ → ℕ → ℕ}
    (hf : ∀ k ℓ, f k ℓ = 0 ↔ k = ℓ) (T₁ T₂ : Record A) :
    recordDist f T₁ T₂ = 0 ↔ T₁ = T₂ := by
  rw [recordDist_eq_ofNatMult, ← NonnegMultiReal.ofNatMult_zero]
  constructor
  · intro h
    have hsum : ∑ a : A, f (T₁.count a) (T₂.count a) = 0 :=
      congrArg (fun u : NonnegMultiReal ↦ u.1.mult) h
    rw [Finset.sum_eq_zero_iff] at hsum
    ext a
    exact (hf _ _).mp (hsum a (Finset.mem_univ a))
  · rintro rfl
    apply Subtype.ext
    ext <;> simp [hf]

theorem recordDist_symm {A : Type*} [Fintype A] {f : ℕ → ℕ → ℕ}
    (hf : ∀ k ℓ, f k ℓ = f ℓ k) (T₁ T₂ : Record A) :
    recordDist f T₁ T₂ = recordDist f T₂ T₁ := by
  simp only [recordDist_eq_ofNatMult, hf]

theorem recordDist_triangle {A : Type*} [Fintype A] {f : ℕ → ℕ → ℕ}
    (hf : ∀ k ℓ m, f k m ≤ f k ℓ + f ℓ m) (T₁ T₂ T₃ : Record A) :
    recordDist f T₁ T₃ ≤ recordDist f T₁ T₂ + recordDist f T₂ T₃ := by
  rw [recordDist_eq_ofNatMult, recordDist_eq_ofNatMult, recordDist_eq_ofNatMult,
    NonnegMultiReal.ofNatMult_add, NonnegMultiReal.ofNatMult_le_ofNatMult_iff,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ ↦ hf _ _ _

/-- Multi-metric on a bounding multiset $T \in [A]^w$ restricting to
$d(P_a^k, P_a^\ell) = R_0^{f(k,\ell)}$ on same-attribute multi points (`main.tex:581-585`). -/
noncomputable def recordInducedMultiMetric {A : Type*} [DecidableEq A] [Nonempty A]
    (T : Mset A) (w : ℕ) (hT : T.IsBounded w) {f : ℕ → ℕ → ℕ}
    (hf0 : ∀ k ℓ, f k ℓ = 0 ↔ k = ℓ) (hfsym : ∀ k ℓ, f k ℓ = f ℓ k)
    (hftri : ∀ k ℓ m, f k m ≤ f k ℓ + f ℓ m) : MultiMetric T w hT where
  dist p q :=
    if multiPointBase p = multiPointBase q then
      elemMultiDist f (multiPointMult p) (multiPointMult q)
    else
      NonnegMultiReal.mkOfNonneg zero_le_one (f (multiPointMult p) (multiPointMult q) + 1)
  dist_eq_zero_iff p q := by
    split_ifs with hbase
    · constructor
      · intro h
        have hm : f (multiPointMult p) (multiPointMult q) = 0 :=
          congrArg (fun u : NonnegMultiReal ↦ u.1.mult) h
        rw [multiPoint_eq_iff]
        exact ⟨hbase, (hf0 _ _).mp hm⟩
      · intro hpq
        rw [multiPoint_eq_iff] at hpq
        apply Subtype.ext
        ext <;> simp [hpq.2, hf0]
    · constructor
      · intro h
        have hv := congrArg (fun u : NonnegMultiReal ↦ u.1.val) h
        simp at hv
      · intro hpq
        rw [multiPoint_eq_iff] at hpq
        exact False.elim (hbase hpq.1)
  dist_symm p q := by
    by_cases hbase : multiPointBase p = multiPointBase q
    · have hbase' : multiPointBase q = multiPointBase p := hbase.symm
      rw [ite_eq_left hbase, ite_eq_left hbase']
      simp only [elemMultiDist, hfsym]
    · have hbase' : multiPointBase q ≠ multiPointBase p := Ne.symm hbase
      rw [ite_eq_right hbase, ite_eq_right hbase']
      simp only [hfsym]
  dist_triangle p q r := by
    by_cases hpq : multiPointBase p = multiPointBase q <;>
      by_cases hqr : multiPointBase q = multiPointBase r
    · have hpr : multiPointBase p = multiPointBase r := hpq.trans hqr
      rw [ite_eq_left hpr, ite_eq_left hpq, ite_eq_left hqr]
      unfold elemMultiDist
      rw [NonnegMultiReal.ofNatMult_add, NonnegMultiReal.ofNatMult_le_ofNatMult_iff]
      exact hftri _ _ _
    · have hpr : multiPointBase p ≠ multiPointBase r := fun h ↦ hqr (hpq.symm.trans h)
      rw [ite_eq_right hpr, ite_eq_left hpq, ite_eq_right hqr, ← Subtype.coe_le_coe]
      change (⟨1, f (multiPointMult p) (multiPointMult r) + 1⟩ : MultiReal) ≤
        ⟨0 + 1, f (multiPointMult p) (multiPointMult q) +
          (f (multiPointMult q) (multiPointMult r) + 1)⟩
      exact MultiReal.le_iff.mpr (Or.inr ⟨by simp, by
        have := hftri (multiPointMult p) (multiPointMult q) (multiPointMult r); dsimp; omega⟩)
    · have hpr : multiPointBase p ≠ multiPointBase r := fun h ↦ hpq (h.trans hqr.symm)
      rw [ite_eq_right hpr, ite_eq_right hpq, ite_eq_left hqr, ← Subtype.coe_le_coe]
      change (⟨1, f (multiPointMult p) (multiPointMult r) + 1⟩ : MultiReal) ≤
        ⟨1 + 0, f (multiPointMult p) (multiPointMult q) + 1 +
          f (multiPointMult q) (multiPointMult r)⟩
      exact MultiReal.le_iff.mpr (Or.inr ⟨by simp, by
        have := hftri (multiPointMult p) (multiPointMult q) (multiPointMult r); dsimp; omega⟩)
    · rw [ite_eq_right hpq, ite_eq_right hqr, ← Subtype.coe_le_coe]
      split_ifs with hpr
      · change (⟨0, f (multiPointMult p) (multiPointMult r)⟩ : MultiReal) ≤
          ⟨1 + 1, (f (multiPointMult p) (multiPointMult q) + 1) +
            (f (multiPointMult q) (multiPointMult r) + 1)⟩
        exact MultiReal.le_iff.mpr (Or.inl (by norm_num))
      · change (⟨1, f (multiPointMult p) (multiPointMult r) + 1⟩ : MultiReal) ≤
          ⟨1 + 1, (f (multiPointMult p) (multiPointMult q) + 1) +
            (f (multiPointMult q) (multiPointMult r) + 1)⟩
        exact MultiReal.le_iff.mpr (Or.inl (by norm_num))

/-- Explicit realization of `elemMultiDist f k ℓ = R_0^{f(k,ℓ)}` on same-base multi points
$P_a^k, P_a^\ell \in T_{pt}$ (`main.tex:583-585`). -/
theorem recordInducedMultiMetric_dist_same_base {A : Type*} [DecidableEq A] [Nonempty A]
    (T : Mset A) (w : ℕ) (hT : T.IsBounded w) {f : ℕ → ℕ → ℕ}
    (hf0 : ∀ k ℓ, f k ℓ = 0 ↔ k = ℓ) (hfsym : ∀ k ℓ, f k ℓ = f ℓ k)
    (hftri : ∀ k ℓ m, f k m ≤ f k ℓ + f ℓ m) {a : A} {k ℓ : ℕ}
    (hk0 : 0 < k) (hkT : k ≤ T.count a) (hℓ0 : 0 < ℓ) (hℓT : ℓ ≤ T.count a) :
    (recordInducedMultiMetric T w hT hf0 hfsym hftri).dist
      ⟨multiPoint a k, Mset.multiPoint_mem_multiPoints hk0 hkT⟩
      ⟨multiPoint a ℓ, Mset.multiPoint_mem_multiPoints hℓ0 hℓT⟩ =
      elemMultiDist f k ℓ := by
  let p : T.multiPoints := ⟨multiPoint a k, Mset.multiPoint_mem_multiPoints hk0 hkT⟩
  let q : T.multiPoints := ⟨multiPoint a ℓ, Mset.multiPoint_mem_multiPoints hℓ0 hℓT⟩
  have hp : multiPointBase p = a ∧ multiPointMult p = k :=
    (multiPoint_inj (multiPointBase_spec p).1).mp (multiPointBase_spec p).2.2.symm
  have hq : multiPointBase q = a ∧ multiPointMult q = ℓ :=
    (multiPoint_inj (multiPointBase_spec q).1).mp (multiPointBase_spec q).2.2.symm
  change (if multiPointBase p = multiPointBase q then
    elemMultiDist f (multiPointMult p) (multiPointMult q)
    else NonnegMultiReal.mkOfNonneg zero_le_one (f (multiPointMult p) (multiPointMult q) + 1)) =
    elemMultiDist f k ℓ
  rw [hp.1, hq.1, ite_eq_left rfl, hp.2, hq.2]

/-- Witness instantiating `recordInducedMultiMetric` with `absDiffMult` on
$T = \{0^2, 1^1, 2^3\} \in [\mathrm{Fin}\,3]^3$: $d(P_2^3, P_2^1) = R_0^2$. -/
theorem recordInducedMultiMetric_absDiff_witness :
    let T : Mset (Fin 3) := ⟨![2, 1, 3]⟩
    let hT : T.IsBounded 3 :=
      (show Mset.compl 3 ⟨![1, 2, 0]⟩ = T from by
        ext x
        fin_cases x <;> simp [T]) ▸ Mset.compl_isBounded 3 ⟨![1, 2, 0]⟩
    let d := recordInducedMultiMetric T 3 hT
      (fun _ _ ↦ absDiffMult_eq_zero_iff) absDiffMult_comm absDiffMult_triangle
    let p : T.multiPoints :=
      ⟨multiPoint (2 : Fin 3) 3, Mset.multiPoint_mem_multiPoints (by decide) (by decide)⟩
    let q : T.multiPoints :=
      ⟨multiPoint (2 : Fin 3) 1, Mset.multiPoint_mem_multiPoints Nat.one_pos (by decide)⟩
    d.dist p q = NonnegMultiReal.ofNatMult 2 := by
  intro T hT d p q
  exact (recordInducedMultiMetric_dist_same_base T 3 hT
    (fun _ _ ↦ absDiffMult_eq_zero_iff) absDiffMult_comm absDiffMult_triangle
    (by decide) (by decide) Nat.one_pos (by decide)).trans rfl

/-- Duplicate detection criterion (`main.tex:594-601`): two records $T_i$ and $T_j$ are
declared duplicates with respect to threshold $\varepsilon \in m(\mathbb{R}^+)$ if
$\delta(T_i, T_j) < \varepsilon$. -/
def IsDuplicate {A : Type*} [Fintype A] (f : ℕ → ℕ → ℕ) (ε : NonnegMultiReal)
    (T₁ T₂ : Record A) : Prop :=
  recordDist f T₁ T₂ < ε

theorem IsDuplicate.refl {A : Type*} [Fintype A] {f : ℕ → ℕ → ℕ}
    (hf : ∀ k, f k k = 0) {ε : NonnegMultiReal} (hε : (0 : NonnegMultiReal) < ε)
    (T : Record A) : IsDuplicate f ε T T := by
  unfold IsDuplicate
  have h0 : recordDist f T T = 0 := by
    rw [recordDist_eq_ofNatMult, ← NonnegMultiReal.ofNatMult_zero]
    congr 1
    simp [hf]
  rwa [h0]

theorem IsDuplicate.symm {A : Type*} [Fintype A] {f : ℕ → ℕ → ℕ}
    (hf : ∀ k ℓ, f k ℓ = f ℓ k) {ε : NonnegMultiReal} {T₁ T₂ : Record A}
    (h : IsDuplicate f ε T₁ T₂) : IsDuplicate f ε T₂ T₁ := by
  unfold IsDuplicate at h ⊢
  rwa [recordDist_symm hf]

/-- Tunable threshold sensitivity (`main.tex:711-712`): enlarging $\varepsilon$ preserves
duplicate classification. -/
theorem IsDuplicate.mono_threshold {A : Type*} [Fintype A] {f : ℕ → ℕ → ℕ}
    {ε₁ ε₂ : NonnegMultiReal} (hε : ε₁ ≤ ε₂) {T₁ T₂ : Record A}
    (h : IsDuplicate f ε₁ T₁ T₂) : IsDuplicate f ε₂ T₁ T₂ :=
  lt_of_lt_of_le h hε

/-- Tunable multiplicity-mapping sensitivity (`main.tex:711-712`): smaller multiplicity penalty
$f_1 \le f_2$ yields broader duplicate acceptance. -/
theorem IsDuplicate.mono_func {A : Type*} [Fintype A] {f₁ f₂ : ℕ → ℕ → ℕ}
    (hf : ∀ k ℓ, f₁ k ℓ ≤ f₂ k ℓ) {ε : NonnegMultiReal} {T₁ T₂ : Record A}
    (h : IsDuplicate f₂ ε T₁ T₂) : IsDuplicate f₁ ε T₁ T₂ := by
  unfold IsDuplicate at h ⊢
  rw [recordDist_eq_ofNatMult] at h ⊢
  exact lt_of_le_of_lt
    (NonnegMultiReal.ofNatMult_le_ofNatMult_iff.mpr (Finset.sum_le_sum fun a _ ↦ hf _ _)) h

section ClassicalCompatibility

/-- Indicator record $\mathbf{1}_S$ representing a crisp subset $S \subseteq A$ with multiplicity
$1$ on $S$ and $0$ elsewhere (`main.tex:713-714`). -/
def indicatorRecord {A : Type*} [DecidableEq A] (S : Finset A) : Record A :=
  ⟨fun a ↦ if a ∈ S then 1 else 0⟩

/-- Compatibility with classical duplicate detection (`main.tex:713-714`): on crisp indicator
records of subsets $S_1, S_2 \subseteq A$, $\delta(\mathbf{1}_{S_1}, \mathbf{1}_{S_2}) =
R_0^{\#(S_1 \triangle S_2)}$ recovers the classical Hamming distance (`main.tex:539`). -/
theorem recordDist_indicator_eq_hamming {A : Type*} [Fintype A] [DecidableEq A]
    (S₁ S₂ : Finset A) :
    recordDist absDiffMult (indicatorRecord S₁) (indicatorRecord S₂) =
      NonnegMultiReal.ofNatMult (symmDiff S₁ S₂).card := by
  rw [recordDist_eq_ofNatMult]
  congr 1
  rw [Finset.card_eq_sum_ones, ← Finset.sum_subset (Finset.subset_univ (symmDiff S₁ S₂))]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_symmDiff] at ha
    rcases ha with ⟨ha₁, ha₂⟩ | ⟨ha₂, ha₁⟩ <;>
      simp [indicatorRecord, absDiffMult, ha₁, ha₂]
  · intro a _ ha
    simp only [Finset.mem_symmDiff, not_or, not_and] at ha
    by_cases ha₁ : a ∈ S₁ <;> by_cases ha₂ : a ∈ S₂ <;>
      simp_all [indicatorRecord, absDiffMult]

/-- When all attributes in both records have multiplicity $1$ (`main.tex:713-714`), the
multi-metric distance vanishes ($\delta(T_1, T_2) = R_0^0$). -/
theorem recordDist_all_one_eq_zero {A : Type*} [Fintype A] {T₁ T₂ : Record A}
    (h₁ : ∀ a, T₁.count a = 1) (h₂ : ∀ a, T₂.count a = 1) :
    recordDist absDiffMult T₁ T₂ = 0 := by
  rw [recordDist_eq_ofNatMult, ← NonnegMultiReal.ofNatMult_zero]
  congr 1
  simp [absDiffMult, h₁, h₂]

end ClassicalCompatibility

section Examples

/-- Section 6.1 support-collapse example (`main.tex:541-557`): $T_1 = \{a^3, b^1\}$ and
$T_2 = \{a^1, b^1\}$ have identical support sets $\{a, b\}$ yet positive multi-metric distance
$\delta(T_1, T_2) = R_0^2 > R_0^0$. -/
theorem supportCollapse_example :
    let T₁ : Record Bool := ⟨fun x ↦ if x then 3 else 1⟩
    let T₂ : Record Bool := ⟨fun x ↦ if x then 1 else 1⟩
    T₁.support = T₂.support ∧
      recordDist absDiffMult T₁ T₂ = NonnegMultiReal.ofNatMult 2 ∧
      0 < recordDist absDiffMult T₁ T₂ := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext x
    cases x <;> simp
  · rw [recordDist_eq_ofNatMult]
    congr 1
  · rw [recordDist_eq_ofNatMult, ← NonnegMultiReal.ofNatMult_zero,
      NonnegMultiReal.ofNatMult_lt_ofNatMult_iff]
    decide

/-- Section 7 numerical example (`main.tex:606-637`): for $T_i = \{a_1^2, a_2^1, a_3^3\}$,
$T_j = \{a_1^1, a_2^2, a_3^2\}$, and threshold $\varepsilon = R_0^2$, the exact multi-metric
distance is $\delta(T_i, T_j) = R_0^3 > \varepsilon$, so $T_i$ and $T_j$ are not duplicates. -/
theorem numericalExample_not_duplicate :
    let Tᵢ : Record (Fin 3) := ⟨![2, 1, 3]⟩
    let Tⱼ : Record (Fin 3) := ⟨![1, 2, 2]⟩
    let ε : NonnegMultiReal := NonnegMultiReal.ofNatMult 2
    recordDist absDiffMult Tᵢ Tⱼ = NonnegMultiReal.ofNatMult 3 ∧
      ε < recordDist absDiffMult Tᵢ Tⱼ ∧
      ¬ IsDuplicate absDiffMult ε Tᵢ Tⱼ := by
  dsimp only [IsDuplicate]
  have hdist : recordDist absDiffMult ⟨![2, 1, 3]⟩ ⟨![1, 2, 2]⟩ =
      NonnegMultiReal.ofNatMult 3 := by
    rw [recordDist_eq_ofNatMult]
    congr 1
  refine ⟨hdist, ?_, ?_⟩
  · rw [hdist, NonnegMultiReal.ofNatMult_lt_ofNatMult_iff]
    decide
  · rw [hdist, NonnegMultiReal.ofNatMult_lt_ofNatMult_iff]
    decide

/-- Section 7 numerical example, duplicate case (`main.tex:639-650`): when
$T_j = \{a_1^2, a_2^1, a_3^3\} = T_i$, $\delta(T_i, T_j) = R_0^0 < \varepsilon = R_0^2$, so
$T_i$ and $T_j$ are declared duplicates. -/
theorem numericalExample_self_duplicate :
    let Tᵢ : Record (Fin 3) := ⟨![2, 1, 3]⟩
    let ε : NonnegMultiReal := NonnegMultiReal.ofNatMult 2
    recordDist absDiffMult Tᵢ Tᵢ = 0 ∧ IsDuplicate absDiffMult ε Tᵢ Tᵢ := by
  dsimp only [IsDuplicate]
  have hdist : recordDist absDiffMult (⟨![2, 1, 3]⟩ : Record (Fin 3)) ⟨![2, 1, 3]⟩ = 0 :=
    (recordDist_eq_zero_iff (fun _ _ ↦ absDiffMult_eq_zero_iff) _ _).mpr rfl
  refine ⟨hdist, ?_⟩
  rw [hdist, ← NonnegMultiReal.ofNatMult_zero, NonnegMultiReal.ofNatMult_lt_ofNatMult_iff]
  decide

/-- Section 7.1 retail analytical example (`main.tex:659-703`):
$T_1 = \{\text{Bread}^2, \text{Milk}^1, \text{Eggs}^3\}$ and
$T_2 = \{\text{Bread}^1, \text{Milk}^1, \text{Eggs}^3\}$ share the exact same support set yet
satisfy $\delta(T_1, T_2) = R_0^1 > R_0^0$, so they are not duplicates for any
$\varepsilon < R_0^1$. -/
theorem analyticalExample_retail :
    let T₁ : Record (Fin 3) := ⟨![2, 1, 3]⟩
    let T₂ : Record (Fin 3) := ⟨![1, 1, 3]⟩
    T₁.support = T₂.support ∧
      recordDist absDiffMult T₁ T₂ = NonnegMultiReal.ofNatMult 1 ∧
      0 < recordDist absDiffMult T₁ T₂ ∧
      ∀ ε < NonnegMultiReal.ofNatMult 1, ¬ IsDuplicate absDiffMult ε T₁ T₂ := by
  dsimp only [IsDuplicate]
  have hdist : recordDist absDiffMult (⟨![2, 1, 3]⟩ : Record (Fin 3)) ⟨![1, 1, 3]⟩ =
      NonnegMultiReal.ofNatMult 1 := by
    rw [recordDist_eq_ofNatMult]
    congr 1
  refine ⟨?_, hdist, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp
  · rw [hdist, ← NonnegMultiReal.ofNatMult_zero, NonnegMultiReal.ofNatMult_lt_ofNatMult_iff]
    decide
  · intro ε hε hdup
    rw [hdist] at hdup
    exact lt_asymm hε hdup

end Examples

section AlgorithmAndComplexity

/-- All strictly ordered index pairs $(i, j)$ with $0 \le i < j < n$ compared by Algorithm 1. -/
def pairwiseCandidateIndices (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i ↦
    ((List.finRange n).filter fun j ↦ decide (i < j)).map fun j ↦ (i, j)

theorem mem_pairwiseCandidateIndices_iff {n : ℕ} {p : Fin n × Fin n} :
    p ∈ pairwiseCandidateIndices n ↔ p.1 < p.2 := by
  simp only [pairwiseCandidateIndices, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    exact hij
  · intro hp
    exact ⟨p.1, p.2, hp, rfl⟩

/-- Exact comparison count (`main.tex:771-774`): Algorithm 1 evaluates $\binom{n}{2}$ pairwise
distances on a database of $n$ records. -/
theorem pairwiseCandidateIndices_length (n : ℕ) :
    (pairwiseCandidateIndices n).length = n.choose 2 := by
  induction n with
  | zero => simp [pairwiseCandidateIndices]
  | succ n ih =>
    have hsplit : pairwiseCandidateIndices (n + 1) =
        ((List.finRange n).map fun j ↦ ((0 : Fin (n + 1)), j.succ)) ++
          (pairwiseCandidateIndices n).map fun p ↦ (p.1.succ, p.2.succ) := by
      unfold pairwiseCandidateIndices
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.map_flatMap]
      congr 1
      · rw [List.filter_cons_of_neg (by simp), List.filter_map]
        have htrue : ((fun j : Fin (n + 1) ↦ decide (0 < j)) ∘ Fin.succ) = fun _ ↦ true := by
          funext j
          simp
        rw [htrue, List.filter_true, List.map_map]
        rfl
      · congr 1
        funext a
        rw [List.filter_cons_of_neg (by simp), List.filter_map]
        have hlt : ((fun j : Fin (n + 1) ↦ decide (a.succ < j)) ∘ Fin.succ) =
            fun j : Fin n ↦ decide (a < j) := by
          funext j
          simp
        rw [hlt, List.map_map, List.map_map]
        rfl
    rw [hsplit, List.length_append, List.length_map, List.length_finRange, List.length_map, ih,
      Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

/-- Algorithm 1 (`\label{alg:duplicate_detection}`, `main.tex:731-751`): pairwise
multi-metric duplicate detection over a database list $D = [T_1, \dots, T_n]$. -/
noncomputable def detectDuplicates {A : Type*} [Fintype A] (f : ℕ → ℕ → ℕ)
    (ε : NonnegMultiReal) (D : List (Record A)) : List (Record A × Record A) := by
  classical
  exact ((pairwiseCandidateIndices D.length).filter fun p ↦
      decide (IsDuplicate f ε (D[p.1]) (D[p.2]))).map
    fun p ↦ (D[p.1], D[p.2])

/-- Soundness and completeness of Algorithm 1 (`detectDuplicates`): a pair of records is
emitted iff it arises from indices $i < j$ satisfying $\delta(T_i, T_j) < \varepsilon$. -/
theorem mem_detectDuplicates_iff {A : Type*} [Fintype A] {f : ℕ → ℕ → ℕ}
    {ε : NonnegMultiReal} {D : List (Record A)} {pair : Record A × Record A} :
    pair ∈ detectDuplicates f ε D ↔
      ∃ (i j : Fin D.length), i < j ∧ IsDuplicate f ε (D[i]) (D[j]) ∧
        pair = (D[i], D[j]) := by
  simp only [detectDuplicates, List.mem_map, List.mem_filter, mem_pairwiseCandidateIndices_iff,
    decide_eq_true_eq, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hij, hdup⟩, rfl⟩
    exact ⟨i, j, hij, hdup, rfl⟩
  · rintro ⟨i, j, hij, hdup, rfl⟩
    exact ⟨i, j, ⟨hij, hdup⟩, rfl⟩

/-- Support-restricted distance evaluation (`main.tex:776-780`): when $f(0, 0) = 0$,
$\delta(T_1, T_2)$ reduces to a sum over the union support
$(T_1 \cup T_2)^* = \{x \in A : 0 < C_{T_1 \cup T_2}(x)\}$. -/
theorem recordDist_eq_sum_sup_support {A : Type*} [Fintype A]
    {f : ℕ → ℕ → ℕ} (hf0 : f 0 0 = 0) (T₁ T₂ : Record A) :
    recordDist f T₁ T₂ =
      ∑ a ∈ (Finset.univ.filter fun x ↦ 0 < (T₁ ⊔ T₂).count x),
        elemMultiDist f (T₁.count a) (T₂.count a) := by
  unfold recordDist
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Mset.max_count,
    not_lt, Nat.le_zero, Nat.max_eq_zero_iff] at ha
  simp [elemMultiDist, ha.1, ha.2, hf0]

/-- Worst-case attribute-evaluation count (`main.tex:771-788`): evaluating $\binom{n}{2}$ pairs
over an attribute universe $A$ of cardinality $m$ requires $\binom{n}{2} m$ attribute
evaluations. -/
theorem total_attribute_evaluations_eq (n m : ℕ) :
    (pairwiseCandidateIndices n).length * m = n.choose 2 * m := by
  rw [pairwiseCandidateIndices_length]

end AlgorithmAndComplexity

section BlockingAndPruning

/-- Multiplicity signature $\Sigma(T) = (C_T(x))_{x \in X}$ of a record (`main.tex:820-823`). -/
def multiplicitySignature {A : Type*} (T : Record A) : A → ℕ :=
  T.count

/-- Multiplicity signatures faithfully preserve record identity (`main.tex:818-824`). -/
theorem multiplicitySignature_injective {A : Type*} {T₁ T₂ : Record A} :
    multiplicitySignature T₁ = multiplicitySignature T₂ ↔ T₁ = T₂ := by
  constructor
  · intro h
    exact Mset.ext h
  · rintro rfl
    rfl

/-- Disjoint-support distance formula (`main.tex:807-808`): if two records $T_1, T_2$ have
disjoint supports, then under $f(k, \ell) = |k - \ell|$ their distance equals
$R_0^{|T_1| + |T_2|}$, so they cannot be duplicates for any $\varepsilon \le R_0^{|T_1| +
  |T_2|}$. -/
theorem recordDist_absDiff_of_disjoint_support {A : Type*} [Fintype A] {T₁ T₂ : Record A}
    (hdisj : Disjoint T₁.support T₂.support) :
    recordDist absDiffMult T₁ T₂ = NonnegMultiReal.ofNatMult (T₁.card + T₂.card) := by
  rw [recordDist_eq_ofNatMult]
  congr 1
  rw [Mset.card_def, Mset.card_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hzero : T₁.count a = 0 ∨ T₂.count a = 0 := by
    by_contra! hpos
    exact Set.disjoint_left.mp hdisj
      (Mset.mem_support_iff.mpr (Nat.pos_of_ne_zero hpos.1))
      (Mset.mem_support_iff.mpr (Nat.pos_of_ne_zero hpos.2))
  rcases hzero with h₁ | h₂
  · simp [absDiffMult, h₁]
  · simp [absDiffMult, h₂]

/-- Block $B_k = \{T_i \in D : \varphi(T_i) = k\}$ induced by a blocking key $\varphi$
(`main.tex:810-815`). -/
def blockRecords {A K : Type*} [DecidableEq K] (φ : Record A → K) (k : K)
    (D : List (Record A)) : List (Record A) :=
  D.filter fun T ↦ decide (φ T = k)

/-- Soundness of blocking (`main.tex:807-815`): if a blocking key $\varphi$ assigns equal keys
to duplicate records, then any duplicate pair $(T_1, T_2)$ in $D$ appears together in the single
block $B_{\varphi(T_1)}$. -/
theorem blocking_preserves_duplicates {A K : Type*} [Fintype A] [DecidableEq K]
    {f : ℕ → ℕ → ℕ} {ε : NonnegMultiReal} {φ : Record A → K}
    (hφ : ∀ T₁ T₂, IsDuplicate f ε T₁ T₂ → φ T₁ = φ T₂)
    {D : List (Record A)} {T₁ T₂ : Record A}
    (hT₁ : T₁ ∈ D) (hT₂ : T₂ ∈ D) (hdup : IsDuplicate f ε T₁ T₂) :
    T₁ ∈ blockRecords φ (φ T₁) D ∧ T₂ ∈ blockRecords φ (φ T₁) D := by
  refine ⟨List.mem_filter.mpr ⟨hT₁, by simp⟩, List.mem_filter.mpr ⟨hT₂, ?_⟩⟩
  simp [hφ T₁ T₂ hdup]

/-- Non-vacuity witness for `blocking_preserves_duplicates`: with threshold
$\varepsilon = R_0^1$, the non-constant blocking key $\varphi(T) = |T|$ on `Record (Fin 2)`
assigns equal keys to all duplicate pairs. -/
theorem blocking_nonvacuity_witness :
    let ε := NonnegMultiReal.ofNatMult 1
    let φ : Record (Fin 2) → ℕ := fun T ↦ T.card
    (∀ T₁ T₂ : Record (Fin 2), IsDuplicate absDiffMult ε T₁ T₂ → φ T₁ = φ T₂) ∧
      (∃ T₁ T₂ : Record (Fin 2), φ T₁ ≠ φ T₂) := by
  intro ε φ
  refine ⟨fun T₁ T₂ hdup ↦ ?_, ⟨0, ⟨![1, 0]⟩, ?_⟩⟩
  · rw [IsDuplicate, recordDist_eq_ofNatMult, NonnegMultiReal.ofNatMult_lt_ofNatMult_iff] at hdup
    have hzero : recordDist absDiffMult T₁ T₂ = 0 := by
      rw [recordDist_eq_ofNatMult, ← NonnegMultiReal.ofNatMult_zero]
      congr 1
      omega
    rw [(recordDist_eq_zero_iff (fun _ _ ↦ absDiffMult_eq_zero_iff) T₁ T₂).mp hzero]
  · simp only [φ, Mset.card_def, Mset.zero_count, Finset.sum_const_zero]
    decide

/-- Optimized comparison bound under blocking (`main.tex:840-848`): if blocks indexed by
$K_0$ have sizes $s_k \le b$ summing to at most $n$, the total number of within-block pairwise
comparisons $\sum_{k \in K_0} \binom{s_k}{2}$ is at most $n \cdot b$. -/
theorem sum_block_comparisons_le {K : Type*} (K₀ : Finset K) (s : K → ℕ) (n b : ℕ)
    (hb : ∀ k ∈ K₀, s k ≤ b) (hn : ∑ k ∈ K₀, s k ≤ n) :
    ∑ k ∈ K₀, (s k).choose 2 ≤ n * b := by
  calc
    ∑ k ∈ K₀, (s k).choose 2 ≤ ∑ k ∈ K₀, s k * b := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      exact le_trans (Nat.choose_two_right (s k) ▸ Nat.div_le_self _ 2)
        (Nat.mul_le_mul_left (s k) (Nat.sub_le _ _ |>.trans (hb k hk)))
    _ = (∑ k ∈ K₀, s k) * b := (Finset.sum_mul K₀ s b).symm
    _ ≤ n * b := Nat.mul_le_mul_right b hn

/-- Partial multi-metric distance $\delta_Y(T_i, T_j) = \sum_{a \in Y} d(P_a^{C_{T_i}(a)},
P_a^{C_{T_j}(a)})$ restricted to an attribute subset $Y \subseteq A$ (`main.tex:831-835`). -/
noncomputable def partialRecordDist {A : Type*} (f : ℕ → ℕ → ℕ) (Y : Finset A)
    (T₁ T₂ : Record A) : NonnegMultiReal :=
  ∑ a ∈ Y, elemMultiDist f (T₁.count a) (T₂.count a)

/-- Partial-sum lower bound (`main.tex:831-835`): for every subset $Y \subseteq A$,
$\delta_Y(T_i, T_j) \le \delta(T_i, T_j)$. -/
theorem partialRecordDist_le_recordDist {A : Type*} [Fintype A] (f : ℕ → ℕ → ℕ)
    (Y : Finset A) (T₁ T₂ : Record A) :
    partialRecordDist f Y T₁ T₂ ≤ recordDist f T₁ T₂ := by
  classical
  unfold partialRecordDist recordDist
  rw [← Finset.sum_sdiff (Finset.subset_univ Y)]
  exact NonnegMultiReal.self_le_add_left _ _

/-- Threshold-based pruning soundness (`main.tex:833-836`): if $\delta_Y(T_i, T_j) \ge \varepsilon$
on some attribute subset $Y \subseteq A$, then $\neg (\delta(T_i, T_j) < \varepsilon)$ and the
pair cannot be duplicates. -/
theorem threshold_pruning_sound {A : Type*} [Fintype A] {f : ℕ → ℕ → ℕ}
    {ε : NonnegMultiReal} {Y : Finset A} {T₁ T₂ : Record A}
    (hprune : ε ≤ partialRecordDist f Y T₁ T₂) :
    ¬ IsDuplicate f ε T₁ T₂ := by
  intro hdup
  exact not_lt_of_ge (le_trans hprune (partialRecordDist_le_recordDist f Y T₁ T₂)) hdup

end BlockingAndPruning

section Streaming

/-- Sliding window $D_t$ retaining at most the $W$ most recent records (`main.tex:880-885`). -/
def slidingWindow {A : Type*} (W : ℕ) (history : List (Record A)) : List (Record A) :=
  history.take W

theorem slidingWindow_length_le {A : Type*} (W : ℕ) (history : List (Record A)) :
    (slidingWindow W history).length ≤ W :=
  List.length_take_le W history

/-- Incremental streaming duplicate-detection step (`main.tex:870-877`): given a candidate
filter `cand`, current window `window`, and incoming record `tNew`, returns `(isDup, nextWindow)`
where `isDup` flags whether any retrieved candidate `t ∈ window` has $\delta(tNew, t) < \varepsilon$
and `nextWindow` inserts `tNew` into the sliding window of capacity `W`. -/
noncomputable def streamingStep {A : Type*} [Fintype A] (f : ℕ → ℕ → ℕ)
    (ε : NonnegMultiReal) (W : ℕ) (cand : Record A → Record A → Bool)
    (window : List (Record A)) (tNew : Record A) : Bool × List (Record A) := by
  classical
  let retrieved := window.filter (cand tNew)
  let isDup := retrieved.any fun t ↦ decide (IsDuplicate f ε tNew t)
  exact (isDup, slidingWindow W (tNew :: window))

theorem streamingStep_length_le {A : Type*} [Fintype A] (f : ℕ → ℕ → ℕ)
    (ε : NonnegMultiReal) (W : ℕ) (cand : Record A → Record A → Bool)
    (window : List (Record A)) (tNew : Record A) :
    (streamingStep f ε W cand window tNew).2.length ≤ W :=
  slidingWindow_length_le W (tNew :: window)

theorem streamingStep_fst_eq_true_iff {A : Type*} [Fintype A] {f : ℕ → ℕ → ℕ}
    {ε : NonnegMultiReal} {W : ℕ} {cand : Record A → Record A → Bool}
    {window : List (Record A)} {tNew : Record A} :
    (streamingStep f ε W cand window tNew).1 = true ↔
      ∃ t ∈ window, cand tNew t = true ∧ IsDuplicate f ε tNew t := by
  simp [streamingStep, List.any_eq_true]

/-- Sound candidate-retrieval completeness (`main.tex:894-900`): if `cand` never filters out an
actual duplicate in `window`, `streamingStep` detects a duplicate iff one exists in `window`. -/
theorem streamingStep_complete_of_sound_cand {A : Type*} [Fintype A] {f : ℕ → ℕ → ℕ}
    {ε : NonnegMultiReal} {W : ℕ} {cand : Record A → Record A → Bool}
    {window : List (Record A)} {tNew : Record A}
    (hcand : ∀ t ∈ window, IsDuplicate f ε tNew t → cand tNew t = true) :
    (streamingStep f ε W cand window tNew).1 = true ↔
      ∃ t ∈ window, IsDuplicate f ε tNew t := by
  rw [streamingStep_fst_eq_true_iff]
  exact ⟨fun ⟨t, ht, _, hdup⟩ ↦ ⟨t, ht, hdup⟩,
    fun ⟨t, ht, hdup⟩ ↦ ⟨t, ht, hcand t ht hdup, hdup⟩⟩

/-- Section 7.6 streaming analytical example (`main.tex:912-1009`): over $X = \{a, b, c\}$ with
$\varepsilon = R_0^2$, arrival of $T_2 = \{a^1, b^1, c^0\}$ after $T_1 = \{a^1, b^2, c^0\}$ yields
$\delta(T_1, T_2) = R_0^1 < \varepsilon$ (duplicate), while arrival of $T_3 = \{a^0, b^2, c^1\}$
has distinct support from $T_1$ and satisfies $\delta(T_3, T_1) = R_0^2 = \varepsilon$, so $T_3$
is not classified as a duplicate. -/
theorem streamingExample_steps :
    let T₁ : Record (Fin 3) := ⟨![1, 2, 0]⟩
    let T₂ : Record (Fin 3) := ⟨![1, 1, 0]⟩
    let T₃ : Record (Fin 3) := ⟨![0, 2, 1]⟩
    let ε : NonnegMultiReal := NonnegMultiReal.ofNatMult 2
    T₂.support = T₁.support ∧
      recordDist absDiffMult T₁ T₂ = NonnegMultiReal.ofNatMult 1 ∧
      IsDuplicate absDiffMult ε T₁ T₂ ∧
      T₃.support ≠ T₁.support ∧
      recordDist absDiffMult T₃ T₁ = NonnegMultiReal.ofNatMult 2 ∧
      ¬ IsDuplicate absDiffMult ε T₃ T₁ := by
  dsimp only [IsDuplicate]
  have hd12 : recordDist absDiffMult (⟨![1, 2, 0]⟩ : Record (Fin 3)) ⟨![1, 1, 0]⟩ =
      NonnegMultiReal.ofNatMult 1 := by
    rw [recordDist_eq_ofNatMult]
    congr 1
  have hd31 : recordDist absDiffMult (⟨![0, 2, 1]⟩ : Record (Fin 3)) ⟨![1, 2, 0]⟩ =
      NonnegMultiReal.ofNatMult 2 := by
    rw [recordDist_eq_ofNatMult]
    congr 1
  refine ⟨?_, hd12, ?_, ?_, hd31, ?_⟩
  · ext i
    fin_cases i <;> simp
  · rw [hd12, NonnegMultiReal.ofNatMult_lt_ofNatMult_iff]
    decide
  · intro hsupp
    have h0 : (0 : Fin 3) ∈ (⟨![0, 2, 1]⟩ : Record (Fin 3)).support := by
      rw [hsupp]
      simp
    simp at h0
  · rw [hd31, NonnegMultiReal.ofNatMult_lt_ofNatMult_iff]
    decide

/-- Streaming execution of the Section 7.6 example (`main.tex:912-1009`) using `streamingStep`
with window size $W = 3$, threshold $\varepsilon = R_0^2$, and support-equality candidate
filtering: `T₁` is inserted with no duplicate, `T₂` is flagged as a duplicate of `T₁`, and `T₃`
is not flagged as a duplicate. -/
theorem streamingExample_streamingStep :
    let T₁ : Record (Fin 3) := ⟨![1, 2, 0]⟩
    let T₂ : Record (Fin 3) := ⟨![1, 1, 0]⟩
    let T₃ : Record (Fin 3) := ⟨![0, 2, 1]⟩
    let ε := NonnegMultiReal.ofNatMult 2
    let cand : Record (Fin 3) → Record (Fin 3) → Bool :=
      fun S T ↦ by classical exact decide (S.support = T.support)
    let s1 := streamingStep absDiffMult ε 3 cand [] T₁
    let s2 := streamingStep absDiffMult ε 3 cand s1.2 T₂
    let s3 := streamingStep absDiffMult ε 3 cand s2.2 T₃
    s1 = (false, [T₁]) ∧ s2 = (true, [T₂, T₁]) ∧ s3 = (false, [T₃, T₂, T₁]) := by
  intro T₁ T₂ T₃ ε cand s1 s2 s3
  obtain ⟨hsupp21, _, hdup12, hsupp31, _, _⟩ := streamingExample_steps
  refine ⟨Prod.ext ?_ rfl, Prod.ext ?_ rfl, Prod.ext ?_ rfl⟩
  · rw [Bool.eq_false_iff]
    intro h
    rw [streamingStep_fst_eq_true_iff] at h
    rcases h with ⟨t, ht, _⟩
    simp at ht
  · rw [streamingStep_fst_eq_true_iff]
    refine ⟨T₁, by change T₁ ∈ [T₁]; simp, ?_, IsDuplicate.symm absDiffMult_comm hdup12⟩
    simpa [cand, decide_eq_true_eq] using hsupp21
  · rw [Bool.eq_false_iff]
    intro h
    rw [streamingStep_fst_eq_true_iff] at h
    rcases h with ⟨t, ht, hcand, _⟩
    have hmem : t = T₂ ∨ t = T₁ := by
      change t ∈ ([T₂, T₁] : List (Record (Fin 3))) at ht
      simpa using ht
    have hsupp3t : T₃.support = t.support := by
      simpa [cand, decide_eq_true_eq] using hcand
    rcases hmem with rfl | rfl
    · exact hsupp31 (hsupp3t.trans hsupp21)
    · exact hsupp31 hsupp3t

end Streaming

end Papers.arxiv_2602_03904
