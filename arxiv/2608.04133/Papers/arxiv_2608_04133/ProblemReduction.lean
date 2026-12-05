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

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2608_04133.SystemModel
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex

import Mathlib.Algebra.BigOperators.Fin

/-!
# Optimization Problem Formulation and Reduction (`arXiv:2608.04133v1`, Section 3.1)

Formalizes the three-step reduction of 1-bit RIS SNR maximization to canonical homogeneous
signed-vector norm maximization from Section 3.1 (`\label{sec:optimization}`, Eqs. (6)–(9)) of
Gkekas et al.,
"Geometry-Informed Optimization of Binary RIS Configurations for Communication and Sensing"
(`arXiv:2608.04133v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_04133.complexToRealSignal`, `complexToRealSignal_csiClean`,
  `eq6_complex_to_real_iff`: Step 1 real linear isometry equivalence identifying
  `EuclideanSpace ℂ ι` with `EuclideanSpace ℝ (Fin (2 * Fintype.card ι))` and equivalence between
  maximizing `‖m.csiClean ·‖` and `‖c + signedSum a ·‖` (Eq. (6)).
* `Papers.arxiv_2608_04133.homogenizeVectors`, `extendConfig`, `recoverInhomogeneousMax`,
  `signedSum_homogenizeVectors_extendConfig`, `signedSum_homogenizeVectors_neg_one`,
  `eq7_homogenize_maximizer`: Step 2 homogenization by appending `c` with an auxiliary sign
  variable `x_{N+1} ∈ {+1, -1}` and recovering a maximizer of the inhomogeneous objective from
  any global maximizer of the homogeneous problem (Eq. (7)).
* `Papers.arxiv_2608_04133.nonzeroCount`, `nonzeroEmbed`, `nonzeroVectors`,
  `restrictToNonzero`, `extendFromNonzero`, `signedSum_eq_signedSum_nonzeroVectors`,
  `eq9_nonzero_reduction_iff`: Step 3 filtering of zero vectors via strictly monotone index
  re-indexing onto `Fin K` (`K ≤ N + 1`) and equivalence of global binary maximizers
  (Eqs. (8)–(9)).
* `Papers.arxiv_2608_04133.csiClean_reduction_to_canonical`: end-to-end reduction from a
  `RISChannelModel` to `K ≤ m.ris.numCells + 1` nonzero real channel vectors in
  `EuclideanSpace ℝ (Fin (2 * (m.nT * m.nR)))`.

## Source correspondence

* `main.tex` (`arXiv:2608.04133v1`),
  Subsection "Optimization Problem Formulation", Steps 1–3 and Eqs. (6)–(9).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_04133

/-! ### Step 1: Complex-to-Real Signal Space Isometry (Eq. (6)) -/

/-- Real linear isometry equivalence identifying `EuclideanSpace ℂ ι` with real Euclidean space
`EuclideanSpace ℝ (Fin (2 * Fintype.card ι))` by pairing each complex coordinate's real and
imaginary parts. -/
noncomputable def complexToRealSignal (ι : Type*) [Fintype ι] :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * Fintype.card ι)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ (Fintype.equivFin ι)).trans
    (TauCeti.complexEuclideanRealLinearIsometryEquiv (Fintype.card ι))

theorem complexToRealSignal_def (ι : Type*) [Fintype ι]
    (v : EuclideanSpace ℂ ι) :
    complexToRealSignal ι v =
      TauCeti.complexEuclideanRealLinearIsometryEquiv (Fintype.card ι)
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ (Fintype.equivFin ι) v) :=
  rfl

/-- `complexToRealSignal` preserves Euclidean norms. -/
theorem complexToRealSignal_norm {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℂ ι) :
    ‖complexToRealSignal ι v‖ = ‖v‖ :=
  (complexToRealSignal ι).norm_map v

/-- `complexToRealSignal` maps a complex vector to zero iff the original vector is zero. -/
theorem complexToRealSignal_eq_zero_iff {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℂ ι) :
    complexToRealSignal ι v = 0 ↔ v = 0 :=
  map_eq_zero_iff (complexToRealSignal ι).toLinearEquiv (complexToRealSignal ι).injective

/-- `complexToRealSignal` preserves non-vanishing of vectors. -/
theorem complexToRealSignal_ne_zero_iff {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℂ ι) :
    complexToRealSignal ι v ≠ 0 ↔ v ≠ 0 :=
  not_congr (complexToRealSignal_eq_zero_iff v)

/-- `complexToRealSignal` commutes with signed sums over `BinaryConfig N`. -/
theorem complexToRealSignal_signedSum {ι : Type*} [Fintype ι] {N : ℕ}
    (f : Fin N → EuclideanSpace ℂ ι) (x : BinaryConfig N) :
    complexToRealSignal ι (signedSum f x) =
      signedSum (fun n ↦ complexToRealSignal ι (f n)) x := by
  rw [signedSum_def, signedSum_def, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact (complexToRealSignal ι).map_smul ((x n : ℤ) : ℝ) (f n)

/-- Applying `complexToRealSignal` to the noise-free CSI vector decomposes it into the real
direct-channel vector plus the signed sum of real cascaded RIS channel vectors. -/
theorem complexToRealSignal_csiClean (m : RISChannelModel) (x : BinaryConfig m.ris.numCells) :
    complexToRealSignal (Fin m.nT × Fin m.nR) (m.csiClean x) =
      complexToRealSignal (Fin m.nT × Fin m.nR) m.directChannel +
        signedSum (fun n ↦ complexToRealSignal (Fin m.nT × Fin m.nR) (m.risChannelVec n)) x := by
  rw [m.csiClean_def, map_add, complexToRealSignal_signedSum]

/-- The complex Euclidean norm of the noise-free CSI vector equals the real Euclidean norm of
the transformed signed vector sum. -/
theorem norm_csiClean_eq_norm_real (m : RISChannelModel) (x : BinaryConfig m.ris.numCells) :
    ‖m.csiClean x‖ =
      ‖complexToRealSignal (Fin m.nT × Fin m.nR) m.directChannel +
        signedSum (fun n ↦ complexToRealSignal (Fin m.nT × Fin m.nR) (m.risChannelVec n)) x‖ := by
  rw [← complexToRealSignal_norm, complexToRealSignal_csiClean]

/-- Equivalence between maximizing `‖m.csiClean ·‖` over `BinaryConfig m.ris.numCells` and
maximizing the real Euclidean norm `‖c + signedSum a ·‖` with `c` and `a` obtained via
`complexToRealSignal`. -/
theorem eq6_complex_to_real_iff (m : RISChannelModel) (x : BinaryConfig m.ris.numCells) :
    (∀ y : BinaryConfig m.ris.numCells, ‖m.csiClean y‖ ≤ ‖m.csiClean x‖) ↔
      ∀ y : BinaryConfig m.ris.numCells,
        ‖complexToRealSignal (Fin m.nT × Fin m.nR) m.directChannel +
            signedSum (fun n ↦ complexToRealSignal (Fin m.nT × Fin m.nR) (m.risChannelVec n)) y‖ ≤
          ‖complexToRealSignal (Fin m.nT × Fin m.nR) m.directChannel +
            signedSum (fun n ↦ complexToRealSignal (Fin m.nT × Fin m.nR) (m.risChannelVec n))
              x‖ := by
  simp only [norm_csiClean_eq_norm_real]

/-! ### Step 2: Homogenization (Eq. (7)) -/

/-- Append a constant vector `c` at index `Fin.last N` to form a homogeneous family of `N + 1`
vectors. -/
def homogenizeVectors {E : Type*} {N : ℕ} (c : E) (a : Fin N → E) : Fin (N + 1) → E :=
  Fin.lastCases c a

theorem homogenizeVectors_def {E : Type*} {N : ℕ} (c : E) (a : Fin N → E) :
    homogenizeVectors c a = Fin.lastCases c a :=
  rfl

@[simp, grind =]
theorem homogenizeVectors_last {E : Type*} {N : ℕ} (c : E) (a : Fin N → E) :
    homogenizeVectors c a (Fin.last N) = c :=
  Fin.lastCases_last

@[simp, grind =]
theorem homogenizeVectors_castSucc {E : Type*} {N : ℕ} (c : E) (a : Fin N → E) (n : Fin N) :
    homogenizeVectors c a (Fin.castSucc n) = a n :=
  Fin.lastCases_castSucc n

/-- Extend a binary configuration `x : BinaryConfig N` by appending an auxiliary sign `s : ℤˣ` at
index `Fin.last N`. -/
def extendConfig {N : ℕ} (x : BinaryConfig N) (s : ℤˣ) : BinaryConfig (N + 1) :=
  Fin.lastCases s x

theorem extendConfig_def {N : ℕ} (x : BinaryConfig N) (s : ℤˣ) :
    extendConfig x s = Fin.lastCases s x :=
  rfl

@[simp, grind =]
theorem extendConfig_last {N : ℕ} (x : BinaryConfig N) (s : ℤˣ) :
    extendConfig x s (Fin.last N) = s :=
  Fin.lastCases_last

@[simp, grind =]
theorem extendConfig_castSucc {N : ℕ} (x : BinaryConfig N) (s : ℤˣ) (n : Fin N) :
    extendConfig x s (Fin.castSucc n) = x n :=
  Fin.lastCases_castSucc n

/-- Recover an `N`-bit binary configuration from an `(N + 1)`-bit configuration `y` by keeping the
first `N` coordinates when `y (Fin.last N) = 1` and negating them otherwise. -/
def recoverInhomogeneousMax {N : ℕ} (y : BinaryConfig (N + 1)) : BinaryConfig N :=
  if y (Fin.last N) = 1 then Fin.init y else Fin.init (-y)

theorem recoverInhomogeneousMax_def {N : ℕ} (y : BinaryConfig (N + 1)) :
    recoverInhomogeneousMax y = if y (Fin.last N) = 1 then Fin.init y else Fin.init (-y) :=
  rfl

theorem recoverInhomogeneousMax_of_last_eq_one {N : ℕ} {y : BinaryConfig (N + 1)}
    (hy : y (Fin.last N) = 1) :
    recoverInhomogeneousMax y = Fin.init y :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h hy)

theorem recoverInhomogeneousMax_of_last_eq_neg_one {N : ℕ} {y : BinaryConfig (N + 1)}
    (hy : y (Fin.last N) = -1) :
    recoverInhomogeneousMax y = Fin.init (-y) :=
  ite_eq_right_iff.mpr fun h ↦ False.elim (by rw [hy] at h; exact absurd h (by decide))

/-- Extending `recoverInhomogeneousMax y` by `+1` reproduces `y` if `y (Fin.last N) = 1` and `-y`
otherwise. -/
theorem extendConfig_recoverInhomogeneousMax {N : ℕ} (y : BinaryConfig (N + 1)) :
    extendConfig (recoverInhomogeneousMax y) 1 = if y (Fin.last N) = 1 then y else -y := by
  by_cases hy : y (Fin.last N) = 1
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hy),
      recoverInhomogeneousMax_of_last_eq_one hy]
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [hy]
    · intro n
      simp [Fin.init]
  · have hneg : y (Fin.last N) = -1 := by
      rcases Int.units_eq_one_or (y (Fin.last N)) with h1 | hm1
      · exact False.elim (hy h1)
      · exact hm1
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hy h),
      recoverInhomogeneousMax_of_last_eq_neg_one hneg]
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [hneg]
    · intro n
      simp [Fin.init]

/-- Signed sum of `homogenizeVectors c a` evaluated at `extendConfig x s`. -/
theorem signedSum_homogenizeVectors_extendConfig_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : ℕ} (c : E) (a : Fin N → E) (x : BinaryConfig N) (s : ℤˣ) :
    signedSum (homogenizeVectors c a) (extendConfig x s) =
      ((s : ℤ) : ℝ) • c + signedSum a x := by
  rw [signedSum_def, Fin.sum_univ_castSucc]
  simp only [homogenizeVectors_castSucc, extendConfig_castSucc,
    homogenizeVectors_last, extendConfig_last, signedSum_def, add_comm]

/-- Extending `x` with `+1` recovers `c + signedSum a x` as the homogeneous signed sum. -/
theorem signedSum_homogenizeVectors_extendConfig {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : ℕ} (c : E) (a : Fin N → E) (x : BinaryConfig N) :
    signedSum (homogenizeVectors c a) (extendConfig x 1) = c + signedSum a x := by
  rw [signedSum_homogenizeVectors_extendConfig_apply]
  simp

/-- Extending `x` with `-1` yields `-(c + signedSum a (-x))` as the homogeneous signed sum. -/
theorem signedSum_homogenizeVectors_neg_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : ℕ} (c : E) (a : Fin N → E) (x : BinaryConfig N) :
    signedSum (homogenizeVectors c a) (extendConfig x (-1)) = -(c + signedSum a (-x)) := by
  rw [signedSum_homogenizeVectors_extendConfig_apply, signedSum_neg]
  simp [neg_add_rev, add_comm]

/-- For any `(N + 1)`-bit configuration `y`, the inhomogeneous objective at
`recoverInhomogeneousMax y` has the same norm as the homogeneous objective at `y`. -/
theorem norm_add_signedSum_recoverInhomogeneousMax {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (c : E) (a : Fin N → E) (y : BinaryConfig (N + 1)) :
    ‖c + signedSum a (recoverInhomogeneousMax y)‖ = ‖signedSum (homogenizeVectors c a) y‖ := by
  rw [← signedSum_homogenizeVectors_extendConfig, extendConfig_recoverInhomogeneousMax]
  split_ifs
  · rfl
  · exact norm_signedSum_neg _ _

/-- Any global binary maximizer `y*` of `homogenizeVectors c a` induces via
`recoverInhomogeneousMax y*` a global maximizer of `‖c + signedSum a ·‖`. -/
theorem eq7_homogenize_maximizer {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} {c : E} {a : Fin N → E} {y : BinaryConfig (N + 1)}
    (hy : IsBinaryMax (homogenizeVectors c a) y) :
    ∀ x : BinaryConfig N, ‖c + signedSum a x‖ ≤ ‖c + signedSum a (recoverInhomogeneousMax y)‖ := by
  intro x
  rw [← signedSum_homogenizeVectors_extendConfig c a x, norm_add_signedSum_recoverInhomogeneousMax]
  exact hy (extendConfig x 1)

/-- Conversely, extending a global maximizer `x*` of `‖c + signedSum a ·‖` by `+1` yields a
global binary maximizer of `homogenizeVectors c a`. -/
theorem eq7_extend_maximizer {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} {c : E} {a : Fin N → E} {x : BinaryConfig N}
    (hx : ∀ z : BinaryConfig N, ‖c + signedSum a z‖ ≤ ‖c + signedSum a x‖) :
    IsBinaryMax (homogenizeVectors c a) (extendConfig x 1) := by
  rw [isBinaryMax_iff]
  intro y
  rw [← norm_add_signedSum_recoverInhomogeneousMax, signedSum_homogenizeVectors_extendConfig]
  exact hx (recoverInhomogeneousMax y)

/-! ### Step 3: Zero-Vector Filtering (Eqs. (8)–(9)) -/

/-- Finset of indices `n : Fin M` for which `a n ≠ 0`. -/
noncomputable def nonzeroFinset {E : Type*} [Zero E] {M : ℕ}
    (a : Fin M → E) : Finset (Fin M) := by
  classical
  exact Finset.univ.filter (fun n ↦ a n ≠ 0)

@[simp]
theorem mem_nonzeroFinset_iff {E : Type*} [Zero E] {M : ℕ}
    (a : Fin M → E) (n : Fin M) :
    n ∈ nonzeroFinset a ↔ a n ≠ 0 := by
  classical
  simp [nonzeroFinset]

/-- Number `K` of nonzero vectors in a family `a : Fin M → E`. -/
noncomputable def nonzeroCount {E : Type*} [Zero E] {M : ℕ}
    (a : Fin M → E) : ℕ :=
  (nonzeroFinset a).card

theorem nonzeroCount_def {E : Type*} [Zero E] {M : ℕ}
    (a : Fin M → E) :
    nonzeroCount a = (nonzeroFinset a).card :=
  rfl

/-- The number of nonzero vectors in `a : Fin M → E` is at most `M`. -/
theorem nonzeroCount_le {E : Type*} [Zero E] {M : ℕ}
    (a : Fin M → E) :
    nonzeroCount a ≤ M := by
  simpa [nonzeroCount_def] using (nonzeroFinset a).card_le_univ

/-- Order-preserving embedding of `Fin (nonzeroCount a)` onto the nonzero indices of `a`. -/
noncomputable def nonzeroEmbed {E : Type*} [Zero E] {M : ℕ}
    (a : Fin M → E) : Fin (nonzeroCount a) ↪o Fin M :=
  (nonzeroFinset a).orderEmbOfFin rfl

/-- Every index in the image of `nonzeroEmbed a` corresponds to a nonzero vector. -/
theorem nonzeroEmbed_mem {E : Type*} [Zero E] {M : ℕ}
    (a : Fin M → E) (k : Fin (nonzeroCount a)) :
    a (nonzeroEmbed a k) ≠ 0 :=
  (mem_nonzeroFinset_iff a (nonzeroEmbed a k)).mp ((nonzeroFinset a).orderEmbOfFin_mem rfl k)

/-- An index `n : Fin M` lies in the range of `nonzeroEmbed a` iff `a n ≠ 0`. -/
theorem mem_range_nonzeroEmbed_iff {E : Type*} [Zero E] {M : ℕ}
    (a : Fin M → E) (n : Fin M) :
    n ∈ Set.range (nonzeroEmbed a) ↔ a n ≠ 0 := by
  have hrange : Set.range (nonzeroEmbed a) = (nonzeroFinset a : Set (Fin M)) :=
    Finset.range_orderEmbOfFin (nonzeroFinset a) rfl
  rw [hrange, Finset.mem_coe, mem_nonzeroFinset_iff]

/-- Subfamily consisting solely of the nonzero vectors of `a`, re-indexed in increasing order. -/
noncomputable def nonzeroVectors {E : Type*} [Zero E] {M : ℕ}
    (a : Fin M → E) : Fin (nonzeroCount a) → E :=
  fun k ↦ a (nonzeroEmbed a k)

theorem nonzeroVectors_def {E : Type*} [Zero E] {M : ℕ}
    (a : Fin M → E) :
    nonzeroVectors a = fun k ↦ a (nonzeroEmbed a k) :=
  rfl

@[simp, grind =]
theorem nonzeroVectors_apply {E : Type*} [Zero E] {M : ℕ}
    (a : Fin M → E) (k : Fin (nonzeroCount a)) :
    nonzeroVectors a k = a (nonzeroEmbed a k) :=
  rfl

/-- Every vector in `nonzeroVectors a` is nonzero. -/
theorem nonzeroVectors_ne_zero {E : Type*} [Zero E] {M : ℕ}
    (a : Fin M → E) (k : Fin (nonzeroCount a)) :
    nonzeroVectors a k ≠ 0 :=
  nonzeroEmbed_mem a k

/-- Restrict a binary configuration `x : BinaryConfig M` to the indices of nonzero vectors. -/
noncomputable def restrictToNonzero {E : Type*} [Zero E] {M : ℕ}
    (a : Fin M → E) (x : BinaryConfig M) : BinaryConfig (nonzeroCount a) :=
  fun k ↦ x (nonzeroEmbed a k)

theorem restrictToNonzero_def {E : Type*} [Zero E] {M : ℕ}
    (a : Fin M → E) (x : BinaryConfig M) :
    restrictToNonzero a x = fun k ↦ x (nonzeroEmbed a k) :=
  rfl

@[simp, grind =]
theorem restrictToNonzero_apply {E : Type*} [Zero E] {M : ℕ}
    (a : Fin M → E) (x : BinaryConfig M) (k : Fin (nonzeroCount a)) :
    restrictToNonzero a x k = x (nonzeroEmbed a k) :=
  rfl

/-- Extend a binary configuration `y : BinaryConfig (nonzeroCount a)` back to `BinaryConfig M` by
assigning `y k` at `nonzeroEmbed a k` and `+1` on zero-vector indices. -/
noncomputable def extendFromNonzero {E : Type*} [Zero E] {M : ℕ}
    (a : Fin M → E) (y : BinaryConfig (nonzeroCount a)) : BinaryConfig M := by
  classical
  exact fun n ↦ if h : n ∈ Set.range (nonzeroEmbed a) then y (Classical.choose h) else 1

@[simp]
theorem extendFromNonzero_apply_embed {E : Type*} [Zero E] {M : ℕ}
    (a : Fin M → E) (y : BinaryConfig (nonzeroCount a)) (k : Fin (nonzeroCount a)) :
    extendFromNonzero a y (nonzeroEmbed a k) = y k := by
  classical
  dsimp only [extendFromNonzero]
  split_ifs with h
  · congr 1
    exact (nonzeroEmbed a).injective (Classical.choose_spec h)
  · exact False.elim (h ⟨k, rfl⟩)

theorem extendFromNonzero_apply_of_eq_zero {E : Type*} [Zero E] {M : ℕ}
    (a : Fin M → E) (y : BinaryConfig (nonzeroCount a)) {n : Fin M} (hn : a n = 0) :
    extendFromNonzero a y n = 1 := by
  classical
  dsimp only [extendFromNonzero]
  split_ifs with h
  · exact False.elim ((mem_range_nonzeroEmbed_iff a n).mp h hn)
  · rfl

@[simp]
theorem restrictToNonzero_extendFromNonzero {E : Type*} [Zero E] {M : ℕ}
    (a : Fin M → E) (y : BinaryConfig (nonzeroCount a)) :
    restrictToNonzero a (extendFromNonzero a y) = y := by
  funext k
  rw [restrictToNonzero_apply, extendFromNonzero_apply_embed]

/-- Filtering out zero vectors leaves every signed sum unchanged. -/
theorem signedSum_eq_signedSum_nonzeroVectors {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {M : ℕ} (a : Fin M → E) (x : BinaryConfig M) :
    signedSum a x = signedSum (nonzeroVectors a) (restrictToNonzero a x) := by
  classical
  rw [signedSum_def, signedSum_def]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin M))
    (fun n ↦ a n ≠ 0) (fun n ↦ ((x n : ℤ) : ℝ) • a n)
  have hzero :
      ∑ n ∈ Finset.univ.filter (fun n : Fin M ↦ ¬ a n ≠ 0), ((x n : ℤ) : ℝ) • a n = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have han : a n = 0 := not_not.mp (Finset.mem_filter.mp hn).2
    simp [han]
  rw [← hsplit, hzero, add_zero]
  have hmap :
      Finset.map (nonzeroEmbed a).toEmbedding Finset.univ =
        Finset.univ.filter (fun n : Fin M ↦ a n ≠ 0) := by
    ext n
    simpa only [Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding, true_and,
      Finset.mem_filter, Set.mem_range] using mem_range_nonzeroEmbed_iff a n
  rw [← hmap, Finset.sum_map]
  rfl

/-- Extending a reduced binary configuration preserves its signed sum. -/
theorem signedSum_extendFromNonzero {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {M : ℕ} (a : Fin M → E) (y : BinaryConfig (nonzeroCount a)) :
    signedSum a (extendFromNonzero a y) = signedSum (nonzeroVectors a) y := by
  rw [signedSum_eq_signedSum_nonzeroVectors, restrictToNonzero_extendFromNonzero]

/-- A binary configuration `x : BinaryConfig M` globally maximizes `‖signedSum a ·‖` iff its
restriction `restrictToNonzero a x` globally maximizes `‖signedSum (nonzeroVectors a) ·‖`. -/
theorem eq9_nonzero_reduction_iff {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {M : ℕ} (a : Fin M → E) (x : BinaryConfig M) :
    IsBinaryMax a x ↔ IsBinaryMax (nonzeroVectors a) (restrictToNonzero a x) := by
  simp only [isBinaryMax_iff, signedSum_eq_signedSum_nonzeroVectors a x]
  constructor
  · intro hx y
    rw [← signedSum_extendFromNonzero a y]
    exact hx (extendFromNonzero a y)
  · intro hy x'
    rw [signedSum_eq_signedSum_nonzeroVectors a x']
    exact hy (restrictToNonzero a x')

/-- A reduced configuration `y : BinaryConfig (nonzeroCount a)` globally maximizes
`‖signedSum (nonzeroVectors a) ·‖` iff `extendFromNonzero a y` globally maximizes
`‖signedSum a ·‖`. -/
theorem eq9_nonzero_extend_iff {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {M : ℕ} (a : Fin M → E) (y : BinaryConfig (nonzeroCount a)) :
    IsBinaryMax (nonzeroVectors a) y ↔ IsBinaryMax a (extendFromNonzero a y) := by
  rw [eq9_nonzero_reduction_iff a (extendFromNonzero a y), restrictToNonzero_extendFromNonzero]

/-! ### Complete Reduction from `RISChannelModel` to Canonical Form -/

/-- Real linear isometry equivalence identifying `EuclideanSpace ℂ (Fin m.nT × Fin m.nR)` with
`EuclideanSpace ℝ (Fin (2 * (m.nT * m.nR)))`. -/
noncomputable def RISChannelModel.complexToReal (m : RISChannelModel) :
    EuclideanSpace ℂ (Fin m.nT × Fin m.nR) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * (m.nT * m.nR))) :=
  (complexToRealSignal (Fin m.nT × Fin m.nR)).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by simp)))

theorem RISChannelModel.complexToReal_def (m : RISChannelModel)
    (v : EuclideanSpace ℂ (Fin m.nT × Fin m.nR)) :
    m.complexToReal v =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by simp))
        (complexToRealSignal (Fin m.nT × Fin m.nR) v) :=
  rfl

theorem RISChannelModel.complexToReal_norm (m : RISChannelModel)
    (v : EuclideanSpace ℂ (Fin m.nT × Fin m.nR)) :
    ‖m.complexToReal v‖ = ‖v‖ :=
  m.complexToReal.norm_map v

theorem RISChannelModel.complexToReal_eq_zero_iff (m : RISChannelModel)
    (v : EuclideanSpace ℂ (Fin m.nT × Fin m.nR)) :
    m.complexToReal v = 0 ↔ v = 0 :=
  map_eq_zero_iff m.complexToReal.toLinearEquiv m.complexToReal.injective

theorem RISChannelModel.complexToReal_ne_zero_iff (m : RISChannelModel)
    (v : EuclideanSpace ℂ (Fin m.nT × Fin m.nR)) :
    m.complexToReal v ≠ 0 ↔ v ≠ 0 :=
  not_congr (m.complexToReal_eq_zero_iff v)

theorem RISChannelModel.complexToReal_signedSum (m : RISChannelModel) {N : ℕ}
    (f : Fin N → EuclideanSpace ℂ (Fin m.nT × Fin m.nR)) (x : BinaryConfig N) :
    m.complexToReal (signedSum f x) = signedSum (fun n ↦ m.complexToReal (f n)) x := by
  rw [signedSum_def, signedSum_def, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact m.complexToReal.map_smul ((x n : ℤ) : ℝ) (f n)

theorem RISChannelModel.norm_csiClean_eq_norm_complexToReal (m : RISChannelModel)
    (x : BinaryConfig m.ris.numCells) :
    ‖m.csiClean x‖ =
      ‖m.complexToReal m.directChannel +
        signedSum (fun n ↦ m.complexToReal (m.risChannelVec n)) x‖ := by
  rw [← m.complexToReal_norm, m.csiClean_def, map_add, m.complexToReal_signedSum]

/-- Real channel vector family obtained from `m : RISChannelModel` after complex-to-real
isometry and homogenization with the direct channel vector. -/
noncomputable def RISChannelModel.homogenizedRealVectors (m : RISChannelModel) :
    Fin (m.ris.numCells + 1) → EuclideanSpace ℝ (Fin (2 * (m.nT * m.nR))) :=
  homogenizeVectors
    (m.complexToReal m.directChannel)
    (fun n ↦ m.complexToReal (m.risChannelVec n))

theorem RISChannelModel.homogenizedRealVectors_def (m : RISChannelModel) :
    m.homogenizedRealVectors =
      homogenizeVectors
        (m.complexToReal m.directChannel)
        (fun n ↦ m.complexToReal (m.risChannelVec n)) :=
  rfl

/-- Combined reduction of 1-bit RIS CSI norm maximization to canonical homogeneous nonzero
signed-vector norm maximization: for any `m : RISChannelModel`, filtering zero vectors from
`m.homogenizedRealVectors` produces `K ≤ m.ris.numCells + 1` nonzero vectors in
`EuclideanSpace ℝ (Fin (2 * (m.nT * m.nR)))` whose global binary maximizer `y*` recovers via
`recoverInhomogeneousMax (extendFromNonzero m.homogenizedRealVectors y*)` a global maximizer of
`‖m.csiClean ·‖` over `BinaryConfig m.ris.numCells`. -/
theorem csiClean_reduction_to_canonical (m : RISChannelModel) :
    nonzeroCount m.homogenizedRealVectors ≤ m.ris.numCells + 1 ∧
      (∀ k : Fin (nonzeroCount m.homogenizedRealVectors),
        nonzeroVectors m.homogenizedRealVectors k ≠ 0) ∧
      ∀ y : BinaryConfig (nonzeroCount m.homogenizedRealVectors),
        IsBinaryMax (nonzeroVectors m.homogenizedRealVectors) y →
          ∀ x : BinaryConfig m.ris.numCells,
            ‖m.csiClean x‖ ≤
              ‖m.csiClean
                (recoverInhomogeneousMax (extendFromNonzero m.homogenizedRealVectors y))‖ := by
  refine ⟨nonzeroCount_le m.homogenizedRealVectors,
    nonzeroVectors_ne_zero m.homogenizedRealVectors, ?_⟩
  intro y hy x
  have hyHom :
      IsBinaryMax m.homogenizedRealVectors (extendFromNonzero m.homogenizedRealVectors y) :=
    (eq9_nonzero_extend_iff m.homogenizedRealVectors y).mp hy
  rw [m.norm_csiClean_eq_norm_complexToReal x,
    m.norm_csiClean_eq_norm_complexToReal
      (recoverInhomogeneousMax (extendFromNonzero m.homogenizedRealVectors y))]
  exact eq7_homogenize_maximizer hyHom x

/-- Existence of a globally optimal RIS configuration recovered from a canonical binary maximizer
of `nonzeroVectors m.homogenizedRealVectors`. -/
theorem exists_csiClean_maximizer_via_canonical (m : RISChannelModel) :
    ∃ x : BinaryConfig m.ris.numCells,
      ∀ z : BinaryConfig m.ris.numCells, ‖m.csiClean z‖ ≤ ‖m.csiClean x‖ := by
  obtain ⟨y, hy⟩ := exists_isBinaryMax (nonzeroVectors m.homogenizedRealVectors)
  exact ⟨recoverInhomogeneousMax (extendFromNonzero m.homogenizedRealVectors y),
    (csiClean_reduction_to_canonical m).2.2 y hy⟩

/-! ### Non-Vacuity on Concrete Simulation Setup -/

/-- Every homogenized real channel vector of `sec5SISOChannelModel` is nonzero. -/
theorem sec5SISOChannelModel_homogenizedRealVectors_ne_zero
    (i : Fin (sec5SISOChannelModel.ris.numCells + 1)) :
    sec5SISOChannelModel.homogenizedRealVectors i ≠ 0 := by
  refine Fin.lastCases ?_ ?_ i
  · rw [RISChannelModel.homogenizedRealVectors_def, homogenizeVectors_last,
      sec5SISOChannelModel.complexToReal_ne_zero_iff]
    exact sec5SISOChannelModel_directChannel_ne_zero
  · intro n
    rw [RISChannelModel.homogenizedRealVectors_def, homogenizeVectors_castSucc,
      sec5SISOChannelModel.complexToReal_ne_zero_iff]
    exact sec5SISOChannelModel_risChannelVec_ne_zero n

/-- In `sec5SISOChannelModel`, all `65` (`= 64 + 1`) homogenized real channel vectors survive
zero-vector filtering. -/
theorem sec5SISOChannelModel_nonzeroCount :
    nonzeroCount sec5SISOChannelModel.homogenizedRealVectors =
      sec5SISOChannelModel.ris.numCells + 1 := by
  rw [nonzeroCount_def]
  refine (Finset.card_eq_iff_eq_univ _).mpr ?_
  exact Finset.ext fun i ↦ by simp [sec5SISOChannelModel_homogenizedRealVectors_ne_zero]

end Papers.arxiv_2608_04133
