module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelos Gkekas, Alexandros I. Papadopoulos,
   Petros Andreas Pantazopoulos, Antonios Lalas, Konstantinos Votis, Christos Liaskos,
   "Geometry-Informed Optimization of Binary RIS Configurations for Communication and Sensing",
   arXiv:2608.04133 (v1), https://arxiv.org/abs/2608.04133. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2608_04133.SystemModel

/-!
# Geometric Structure of Optimal Binary RIS Configurations (`arXiv:2608.04133v1`, Section 3.2)

Formalizes the geometric characterization of globally optimal binary phase configurations and the
geometry-informed sampling algorithm for general MIMO systems from Section 3.2 of Gkekas et al.,
"Geometry-Informed Optimization of Binary RIS Configurations for Communication and Sensing"
(`arXiv:2608.04133v1`).

## Main declarations

* `Papers.arxiv_2608_04133.realSgn`: binary real sign function mapping non-negative reals to `+1`
  and negative reals to `-1`, with algebraic and strict sign-mismatch lemmas.
* `Papers.arxiv_2608_04133.inducedConfig`,
  `Papers.arxiv_2608_04133.IsStructurallyAdmissible`: binary configurations induced by the
  signs of inner products with a common direction `v` in a real inner product space, together with
  positive-scaling invariance and antipodal negation.
* `Papers.arxiv_2608_04133.flipConfig`, `Papers.arxiv_2608_04133.signedSum_flipConfig`,
  `Papers.arxiv_2608_04133.norm_signedSum_flipConfig_sq`,
  `Papers.arxiv_2608_04133.norm_signedSum_lt_flipConfig`: single-coordinate sign-flip perturbation
  identities and strict norm-improvement conditions.
* `Papers.arxiv_2608_04133.lemma_essential_x`,
  `Papers.arxiv_2608_04133.isBinaryMax_isStructurallyAdmissible`,
  `Papers.arxiv_2608_04133.signedSum_ne_zero_of_isBinaryMax`: necessary geometric alignment
  condition showing every global norm maximizer is induced by its own optimal signed sum.
* `Papers.arxiv_2608_04133.informedSamplingStep`,
  `Papers.arxiv_2608_04133.informedSampling`,
  `Papers.arxiv_2608_04133.norm_informedSampling_ge_sample`,
  `Papers.arxiv_2608_04133.informedSampling_isStructurallyAdmissible`,
  `Papers.arxiv_2608_04133.informedSampling_isBinaryMax_of_aligned`: geometry-informed sampling
  algorithm over candidate directions, structural admissibility of its output, and optimality
  recovery whenever a sampled direction aligns positively with an optimal signed sum.

## Source correspondence

* `main.tex` (`arXiv:2608.04133v1`), Section 3.2:
  geometric structure of binary norm maximizers in `ℝ^d`.
* `main.tex` (`arXiv:2608.04133v1`), Lemma 1 and Eqs. (15)–(17):
  single-coordinate flip identities and necessary alignment condition for global maximizers.
* `main.tex` (`arXiv:2608.04133v1`), Algorithm 1:
  geometry-informed sampling procedure over direction vectors.
-/

@[expose] public section

namespace Papers.arxiv_2608_04133

open scoped InnerProductSpace

/-! ### Binary Real Sign Function -/

/-- Binary real sign function mapping non-negative reals to `+1` and negative reals to `-1`. -/
noncomputable def realSgn (t : ℝ) : ℤˣ :=
  if 0 ≤ t then 1 else -1

theorem realSgn_def (t : ℝ) : realSgn t = if 0 ≤ t then 1 else -1 :=
  rfl

/-- `realSgn t` equals `1` whenever `0 ≤ t`. -/
@[simp]
theorem realSgn_of_nonneg {t : ℝ} (ht : 0 ≤ t) : realSgn t = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- `realSgn t` equals `-1` whenever `t < 0`. -/
@[simp]
theorem realSgn_of_neg {t : ℝ} (ht : t < 0) : realSgn t = -1 :=
  ite_eq_right_iff.mpr fun h ↦ absurd ht (not_lt.mpr h)

/-- The real cast of `realSgn t` equals `1` when `0 < t`. -/
theorem realSgn_cast_of_pos {t : ℝ} (ht : 0 < t) : ((realSgn t : ℤ) : ℝ) = 1 := by
  rw [realSgn_of_nonneg ht.le]
  norm_num

/-- The real cast of `realSgn t` equals `-1` when `t < 0`. -/
theorem realSgn_cast_of_neg {t : ℝ} (ht : t < 0) : ((realSgn t : ℤ) : ℝ) = -1 := by
  rw [realSgn_of_neg ht]
  norm_num

/-- Multiplying a nonzero real number `t` by `realSgn t` yields `|t|`. -/
theorem realSgn_mul_self_of_ne_zero {t : ℝ} (ht : t ≠ 0) : ((realSgn t : ℤ) : ℝ) * t = |t| := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · rw [realSgn_cast_of_neg hneg, abs_of_neg hneg]
    ring
  · exact absurd rfl ht
  · rw [realSgn_cast_of_pos hpos, abs_of_pos hpos]
    ring

/-- If `t ≠ 0` and `s ≠ realSgn t`, then the product `s * t` is strictly negative. -/
theorem ne_realSgn_mul_lt_zero {t : ℝ} {s : ℤˣ} (ht : t ≠ 0) (hs : s ≠ realSgn t) :
    ((s : ℤ) : ℝ) * t < 0 := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · rw [realSgn_of_neg hneg] at hs
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using hneg
    · exact absurd rfl hs
  · exact absurd rfl ht
  · rw [realSgn_of_nonneg hpos.le] at hs
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact absurd rfl hs
    · norm_num
      exact hpos

/-- Negating a nonzero real number negates `realSgn`. -/
theorem realSgn_neg_of_ne_zero {t : ℝ} (ht : t ≠ 0) : realSgn (-t) = -realSgn t := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have hpos' : 0 < -t := neg_pos.mpr hneg
    rw [realSgn_of_neg hneg, realSgn_of_nonneg hpos'.le, neg_neg]
  · exact absurd rfl ht
  · have hneg' : -t < 0 := neg_lt_zero.mpr hpos
    rw [realSgn_of_nonneg hpos.le, realSgn_of_neg hneg']

/-! ### Direction-Induced Binary Configurations & Structural Admissibility -/

section GeometricStructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Binary configuration induced by projecting `a : Fin K → E` onto a direction `v : E`. -/
noncomputable def inducedConfig {K : ℕ} (a : Fin K → E) (v : E) : BinaryConfig K :=
  fun k ↦ realSgn ⟪a k, v⟫_ℝ

theorem inducedConfig_def {K : ℕ} (a : Fin K → E) (v : E) :
    inducedConfig a v = fun k ↦ realSgn ⟪a k, v⟫_ℝ :=
  rfl

@[simp]
theorem inducedConfig_apply {K : ℕ} (a : Fin K → E) (v : E) (k : Fin K) :
    inducedConfig a v k = realSgn ⟪a k, v⟫_ℝ :=
  rfl

/-- A binary configuration `x` is structurally admissible for `a : Fin K → E` if there exists a
direction `v : E` not orthogonal to any `a k` such that `x = inducedConfig a v`. -/
def IsStructurallyAdmissible {K : ℕ} (a : Fin K → E) (x : BinaryConfig K) : Prop :=
  ∃ v : E, (∀ k, ⟪a k, v⟫_ℝ ≠ 0) ∧ x = inducedConfig a v

@[simp, grind =]
theorem isStructurallyAdmissible_iff {K : ℕ} (a : Fin K → E) (x : BinaryConfig K) :
    IsStructurallyAdmissible a x ↔ ∃ v : E, (∀ k, ⟪a k, v⟫_ℝ ≠ 0) ∧ x = inducedConfig a v :=
  Iff.rfl

/-- Scaling the inducing direction by a positive real scalar preserves `inducedConfig`. -/
theorem inducedConfig_smul_pos {K : ℕ} (a : Fin K → E) (v : E) {c : ℝ} (hc : 0 < c) :
    inducedConfig a (c • v) = inducedConfig a v := by
  funext k
  simp only [inducedConfig_apply, inner_smul_right, realSgn_def, mul_nonneg_iff_of_pos_left hc]

/-- Negating a non-orthogonal inducing direction negates the induced binary configuration. -/
theorem inducedConfig_neg {K : ℕ} (a : Fin K → E) {v : E} (hv : ∀ k, ⟪a k, v⟫_ℝ ≠ 0) :
    inducedConfig a (-v) = -inducedConfig a v := by
  funext k
  simp only [inducedConfig_apply, Pi.neg_apply, inner_neg_right]
  exact realSgn_neg_of_ne_zero (hv k)

/-- Negating a structurally admissible binary configuration preserves structural admissibility. -/
theorem IsStructurallyAdmissible.neg {K : ℕ} {a : Fin K → E} {x : BinaryConfig K}
    (hx : IsStructurallyAdmissible a x) : IsStructurallyAdmissible a (-x) := by
  obtain ⟨v, hv, rfl⟩ := hx
  refine ⟨-v, ?_, (inducedConfig_neg a hv).symm⟩
  intro k hk
  rw [inner_neg_right, neg_eq_zero] at hk
  exact hv k hk

/-! ### Single-Coordinate Flips & Necessary Geometric Condition -/

/-- Flip the `i`-th sign of a binary configuration `x : BinaryConfig K`. -/
def flipConfig {K : ℕ} (x : BinaryConfig K) (i : Fin K) : BinaryConfig K :=
  Function.update x i (-x i)

theorem flipConfig_def {K : ℕ} (x : BinaryConfig K) (i : Fin K) :
    flipConfig x i = Function.update x i (-x i) :=
  rfl

@[simp]
theorem flipConfig_apply_self {K : ℕ} (x : BinaryConfig K) (i : Fin K) :
    flipConfig x i i = -x i := by
  rw [flipConfig_def, Function.update_self]

@[simp]
theorem flipConfig_apply_of_ne {K : ℕ} (x : BinaryConfig K) {i j : Fin K} (hij : j ≠ i) :
    flipConfig x i j = x j := by
  rw [flipConfig_def, Function.update_of_ne hij]

/-- Flipping coordinate `i` changes `signedSum a x` by `- (2 * x i) • a i`. -/
theorem signedSum_flipConfig {K : ℕ} (a : Fin K → E) (x : BinaryConfig K) (i : Fin K) :
    signedSum a (flipConfig x i) = signedSum a x - (2 * ((x i : ℤ) : ℝ)) • a i := by
  rw [signedSum_def, signedSum_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun k ↦ ((x k : ℤ) : ℝ) • a k) (Finset.mem_univ i)]
  have herase :
      ∑ k ∈ Finset.univ.erase i, ((flipConfig x i k : ℤ) : ℝ) • a k =
        ∑ k ∈ Finset.univ.erase i, ((x k : ℤ) : ℝ) • a k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [flipConfig_apply_of_ne x (Finset.ne_of_mem_erase hk)]
  rw [herase, flipConfig_apply_self, Units.val_neg, Int.cast_neg, neg_smul, two_mul, add_smul]
  abel

/-- Squared-norm identity for `signedSum a (flipConfig x i)`. -/
theorem norm_signedSum_flipConfig_sq {K : ℕ} (a : Fin K → E) (x : BinaryConfig K) (i : Fin K) :
    ‖signedSum a (flipConfig x i)‖ ^ 2 =
      ‖signedSum a x‖ ^ 2 + 4 * ‖a i‖ ^ 2 - 4 * ((x i : ℤ) : ℝ) * ⟪a i, signedSum a x⟫_ℝ := by
  rw [signedSum_flipConfig, norm_sub_sq_real, inner_smul_right,
    real_inner_comm (a i) (signedSum a x), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hunit_sq : (((x i : ℤ) : ℝ)) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (x i) with h | h <;> simp [h]
  calc
    ‖signedSum a x‖ ^ 2 - 2 * (2 * ((x i : ℤ) : ℝ) * ⟪a i, signedSum a x⟫_ℝ) +
        (2 * ((x i : ℤ) : ℝ)) ^ 2 * ‖a i‖ ^ 2
      = ‖signedSum a x‖ ^ 2 + 4 * (((x i : ℤ) : ℝ) ^ 2) * ‖a i‖ ^ 2 -
          4 * ((x i : ℤ) : ℝ) * ⟪a i, signedSum a x⟫_ℝ := by ring
    _ = ‖signedSum a x‖ ^ 2 + 4 * ‖a i‖ ^ 2 -
          4 * ((x i : ℤ) : ℝ) * ⟪a i, signedSum a x⟫_ℝ := by rw [hunit_sq]; ring

/-- Flipping coordinate `i` strictly increases `‖signedSum a x‖` whenever `a i ≠ 0` and either
`⟪a i, signedSum a x⟫_ℝ = 0` or `x i ≠ realSgn ⟪a i, signedSum a x⟫_ℝ`. -/
theorem norm_signedSum_lt_flipConfig {K : ℕ} (a : Fin K → E) (x : BinaryConfig K) (i : Fin K)
    (hai : a i ≠ 0)
    (halign : ⟪a i, signedSum a x⟫_ℝ = 0 ∨ x i ≠ realSgn ⟪a i, signedSum a x⟫_ℝ) :
    ‖signedSum a x‖ < ‖signedSum a (flipConfig x i)‖ := by
  have hnorm_pos : 0 < 4 * ‖a i‖ ^ 2 := by
    have ha_pos : 0 < ‖a i‖ := norm_pos_iff.mpr hai
    positivity
  have hsq_lt : ‖signedSum a x‖ ^ 2 < ‖signedSum a (flipConfig x i)‖ ^ 2 := by
    rw [norm_signedSum_flipConfig_sq]
    rcases halign with horth | hmis
    · rw [horth]
      linarith
    · by_cases horth : ⟪a i, signedSum a x⟫_ℝ = 0
      · rw [horth]
        linarith
      · have hneg : ((x i : ℤ) : ℝ) * ⟪a i, signedSum a x⟫_ℝ < 0 :=
          ne_realSgn_mul_lt_zero horth hmis
        nlinarith
  nlinarith [norm_nonneg (signedSum a x), norm_nonneg (signedSum a (flipConfig x i))]

/-- Every globally optimal binary configuration `x` for nonzero vectors `a` has non-vanishing
projections onto `vStar := signedSum a x` and equals `inducedConfig a vStar`. -/
theorem lemma_essential_x {K : ℕ} {a : Fin K → E} (ha : ∀ k, a k ≠ 0)
    {x : BinaryConfig K} (hx : IsBinaryMax a x) :
    (∀ k, ⟪a k, signedSum a x⟫_ℝ ≠ 0) ∧ x = inducedConfig a (signedSum a x) := by
  refine ⟨?_, ?_⟩
  · intro k hk
    have hlt : ‖signedSum a x‖ < ‖signedSum a (flipConfig x k)‖ :=
      norm_signedSum_lt_flipConfig a x k (ha k) (Or.inl hk)
    have hle : ‖signedSum a (flipConfig x k)‖ ≤ ‖signedSum a x‖ :=
      (isBinaryMax_iff a x).mp hx (flipConfig x k)
    linarith
  · funext k
    by_contra hne
    have hlt : ‖signedSum a x‖ < ‖signedSum a (flipConfig x k)‖ :=
      norm_signedSum_lt_flipConfig a x k (ha k) (Or.inr hne)
    have hle : ‖signedSum a (flipConfig x k)‖ ≤ ‖signedSum a x‖ :=
      (isBinaryMax_iff a x).mp hx (flipConfig x k)
    linarith

/-- Every global binary maximizer for a family of nonzero vectors is structurally admissible. -/
theorem isBinaryMax_isStructurallyAdmissible {K : ℕ} {a : Fin K → E} (ha : ∀ k, a k ≠ 0)
    {x : BinaryConfig K} (hx : IsBinaryMax a x) :
    IsStructurallyAdmissible a x :=
  ⟨signedSum a x, lemma_essential_x ha hx⟩

/-- For any nonempty family of nonzero vectors, the optimal signed sum is nonzero. -/
theorem signedSum_ne_zero_of_isBinaryMax {K : ℕ} (hK : 0 < K) {a : Fin K → E}
    (ha : ∀ k, a k ≠ 0) {x : BinaryConfig K} (hx : IsBinaryMax a x) :
    signedSum a x ≠ 0 := by
  intro hz
  have h0 : ⟪a ⟨0, hK⟩, signedSum a x⟫_ℝ ≠ 0 := (lemma_essential_x ha hx).1 ⟨0, hK⟩
  rw [hz, inner_zero_right] at h0
  exact h0 rfl

/-- Every nonempty finite family of nonzero vectors admits a structurally admissible global
binary maximizer. -/
theorem exists_isBinaryMax_isStructurallyAdmissible {K : ℕ} {a : Fin K → E} (ha : ∀ k, a k ≠ 0) :
    ∃ x : BinaryConfig K, IsBinaryMax a x ∧ IsStructurallyAdmissible a x := by
  obtain ⟨x, hx⟩ := exists_isBinaryMax a
  exact ⟨x, hx, isBinaryMax_isStructurallyAdmissible ha hx⟩

/-! ### Geometry-Informed Sampling Algorithm -/

/-- Single update step of the geometry-informed sampling loop: evaluate `inducedConfig a v` and
replace `best` if it strictly increases `‖signedSum a ·‖`. -/
noncomputable def informedSamplingStep {K : ℕ} (a : Fin K → E) (best : BinaryConfig K)
    (v : E) : BinaryConfig K :=
  let cand := inducedConfig a v
  if ‖signedSum a best‖ < ‖signedSum a cand‖ then cand else best

theorem informedSamplingStep_def {K : ℕ} (a : Fin K → E) (best : BinaryConfig K) (v : E) :
    informedSamplingStep a best v =
      let cand := inducedConfig a v
      if ‖signedSum a best‖ < ‖signedSum a cand‖ then cand else best :=
  rfl

/-- `informedSamplingStep` never decreases the signed-sum norm of the running best. -/
theorem norm_signedSum_le_informedSamplingStep_left {K : ℕ} (a : Fin K → E)
    (best : BinaryConfig K) (v : E) :
    ‖signedSum a best‖ ≤ ‖signedSum a (informedSamplingStep a best v)‖ := by
  rw [informedSamplingStep_def]
  dsimp only
  split_ifs with h
  · exact h.le
  · exact le_rfl

/-- `informedSamplingStep` achieves at least the signed-sum norm of `inducedConfig a v`. -/
theorem norm_signedSum_le_informedSamplingStep_right {K : ℕ} (a : Fin K → E)
    (best : BinaryConfig K) (v : E) :
    ‖signedSum a (inducedConfig a v)‖ ≤ ‖signedSum a (informedSamplingStep a best v)‖ := by
  rw [informedSamplingStep_def]
  dsimp only
  split_ifs with h
  · exact le_rfl
  · exact not_lt.mp h

/-- `informedSamplingStep` preserves structural admissibility whenever `v` is non-orthogonal
to every `a k`. -/
theorem informedSamplingStep_isStructurallyAdmissible {K : ℕ} {a : Fin K → E}
    {best : BinaryConfig K} (hbest : IsStructurallyAdmissible a best)
    {v : E} (hv : ∀ k, ⟪a k, v⟫_ℝ ≠ 0) :
    IsStructurallyAdmissible a (informedSamplingStep a best v) := by
  rw [informedSamplingStep_def]
  dsimp only
  split_ifs
  · exact ⟨v, hv, rfl⟩
  · exact hbest

private theorem norm_signedSum_le_foldl_left {K : ℕ} (a : Fin K → E) :
    ∀ (l : List E) (acc : BinaryConfig K),
      ‖signedSum a acc‖ ≤ ‖signedSum a (l.foldl (informedSamplingStep a) acc)‖
  | [], _ => le_rfl
  | v :: vs, acc =>
    (norm_signedSum_le_informedSamplingStep_left a acc v).trans
      (norm_signedSum_le_foldl_left a vs (informedSamplingStep a acc v))

private theorem norm_signedSum_le_foldl_mem {K : ℕ} (a : Fin K → E) :
    ∀ (l : List E) (acc : BinaryConfig K) {v : E}, v ∈ l →
      ‖signedSum a (inducedConfig a v)‖ ≤ ‖signedSum a (l.foldl (informedSamplingStep a) acc)‖
  | [], _, _, hv => by cases hv
  | u :: us, acc, v, hv => by
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact (norm_signedSum_le_informedSamplingStep_right a acc v).trans
        (norm_signedSum_le_foldl_left a us (informedSamplingStep a acc v))
    · exact norm_signedSum_le_foldl_mem a us (informedSamplingStep a acc u) hv'

private theorem foldl_isStructurallyAdmissible {K : ℕ} {a : Fin K → E} :
    ∀ (l : List E) (acc : BinaryConfig K),
      IsStructurallyAdmissible a acc →
      (∀ v ∈ l, ∀ k, ⟪a k, v⟫_ℝ ≠ 0) →
      IsStructurallyAdmissible a (l.foldl (informedSamplingStep a) acc)
  | [], _, hacc, _ => hacc
  | u :: us, acc, hacc, hl =>
    foldl_isStructurallyAdmissible us (informedSamplingStep a acc u)
      (informedSamplingStep_isStructurallyAdmissible hacc (hl u List.mem_cons_self))
      (fun v hv ↦ hl v (List.mem_cons_of_mem u hv))

/-- Geometry-informed sampling algorithm: given `nSamples > 0` sample directions
`vs : Fin nSamples → E`, evaluates `inducedConfig a (vs i)` across all samples and returns a
configuration maximizing `‖signedSum a ·‖` among the sampled directions. -/
noncomputable def informedSampling {K nSamples : ℕ} (hn : 0 < nSamples) (a : Fin K → E)
    (vs : Fin nSamples → E) : BinaryConfig K :=
  (List.ofFn vs).foldl (informedSamplingStep a) (inducedConfig a (vs ⟨0, hn⟩))

theorem informedSampling_def {K nSamples : ℕ} (hn : 0 < nSamples) (a : Fin K → E)
    (vs : Fin nSamples → E) :
    informedSampling hn a vs =
      (List.ofFn vs).foldl (informedSamplingStep a) (inducedConfig a (vs ⟨0, hn⟩)) :=
  rfl

/-- The output of `informedSampling` achieves a signed-sum norm at least as large as that
induced by any sampled direction `vs i`. -/
theorem norm_informedSampling_ge_sample {K nSamples : ℕ} (hn : 0 < nSamples)
    (a : Fin K → E) (vs : Fin nSamples → E) (i : Fin nSamples) :
    ‖signedSum a (inducedConfig a (vs i))‖ ≤ ‖signedSum a (informedSampling hn a vs)‖ := by
  rw [informedSampling_def]
  exact norm_signedSum_le_foldl_mem a (List.ofFn vs) (inducedConfig a (vs ⟨0, hn⟩))
    (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-- If every sampled direction `vs i` has nonzero inner product with every `a k`, then
`informedSampling` returns a structurally admissible binary configuration. -/
theorem informedSampling_isStructurallyAdmissible {K nSamples : ℕ} (hn : 0 < nSamples)
    {a : Fin K → E} {vs : Fin nSamples → E} (hvs : ∀ i k, ⟪a k, vs i⟫_ℝ ≠ 0) :
    IsStructurallyAdmissible a (informedSampling hn a vs) := by
  rw [informedSampling_def]
  refine foldl_isStructurallyAdmissible (List.ofFn vs) (inducedConfig a (vs ⟨0, hn⟩))
    ⟨vs ⟨0, hn⟩, hvs ⟨0, hn⟩, rfl⟩ ?_
  intro v hv
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
  exact hvs i

/-- If some sampled direction `vs i` is a positive scalar multiple of the optimal signed sum
`signedSum a xStar` for a global maximizer `xStar`, then `informedSampling` returns a global
maximizer. -/
theorem informedSampling_isBinaryMax_of_aligned {K nSamples : ℕ} (hn : 0 < nSamples)
    {a : Fin K → E} (ha : ∀ k, a k ≠ 0) {xStar : BinaryConfig K} (hx : IsBinaryMax a xStar)
    {vs : Fin nSamples → E}
    (haligned : ∃ (i : Fin nSamples) (c : ℝ), 0 < c ∧ vs i = c • signedSum a xStar) :
    IsBinaryMax a (informedSampling hn a vs) := by
  obtain ⟨i, c, hc, hvs_i⟩ := haligned
  have hx_eq : xStar = inducedConfig a (signedSum a xStar) := (lemma_essential_x ha hx).2
  have hind : inducedConfig a (vs i) = xStar := by
    rw [hvs_i, inducedConfig_smul_pos a (signedSum a xStar) hc, ← hx_eq]
  have hge : ‖signedSum a xStar‖ ≤ ‖signedSum a (informedSampling hn a vs)‖ := by
    rw [← hind]
    exact norm_informedSampling_ge_sample hn a vs i
  rw [isBinaryMax_iff] at hx ⊢
  intro y
  exact (hx y).trans hge

end GeometricStructure

end Papers.arxiv_2608_04133
