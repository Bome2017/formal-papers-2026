module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bodhibrata Mukhopadhyay, Sajid Ahmed,
   Mohamed-Slim Alouini, "MJSAC: McCormick Relaxation-based Waveform Design for Joint Sensing
   and Communication", arXiv:2606.11351 (v1), https://arxiv.org/abs/2606.11351v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.CompactFrontier
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Conic.Spectrahedron
public import PaperLib.Optimization.Conic.SymmFrobenius
public import Papers.arxiv_2606_11351.SignalModel
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Beampattern-Invariant Spectrahedron and MJSAC Optimization Geometry

This module formalizes the feasible spectrahedron, entrywise and Frobenius bounds, compactness,
constellation separation bounds, and joint and sequential optimization problems from Section III of
Mukhopadhyay, Ahmed, and Alouini, *MJSAC: McCormick Relaxation-based Waveform Design for Joint
Sensing and Communication* (`arXiv:2606.11351v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `beampatternSpectrahedron`: the set of positive semidefinite `N × N` real matrices matching the
  diagonal entries and subdiagonal traces `(subdiagMatrix N m * R).trace` of a reference covariance
  matrix `R`, together with convexity `convex_beampatternSpectrahedron`, closedness
  `isClosed_beampatternSpectrahedron`, compactness `isCompact_beampatternSpectrahedron`, and
  beampattern invariance `beampattern_eq_of_mem_beampatternSpectrahedron`.
* `beampatternLmiH₀`, `beampatternLmiH`, `mem_beampatternSpectrahedron_iff_mem_spectrahedron`:
  explicit linear matrix inequality pencil realizing `beampatternSpectrahedron R` as the image of
  `Matrix.spectrahedron (beampatternLmiH₀ R) (beampatternLmiH N)`.
* `sq_entry_le_diag_mul_diag_of_posSemidef`,
  `abs_entry_le_sqrt_diag_of_mem_beampatternSpectrahedron`,
  `abs_entry_le_trace_of_mem_beampatternSpectrahedron`,
  `abs_entry_le_one_of_mem_beampatternSpectrahedron`, `frobenius_norm_sq_le_trace_sq_of_posSemidef`,
  `frobenius_norm_le_trace_of_mem_beampatternSpectrahedron`: entrywise and Frobenius norm bounds.
* `frobenius_sub_sq_le_of_posSemidef`,
  `frobenius_sub_le_sqrt_two_of_mem_beampatternSpectrahedron`, `frobenius_cfcSqrt_sub_le_sqrt_two`,
  `frobenius_sub_le_mul_frobenius_cfcSqrt_sub`: pairwise Frobenius separation upper bounds and
  square-root constellation comparison.
* `mjsacJointObjective`, `exists_isMaxOn_mjsacJointObjective`, `mjsacSeqObjective`,
  `mjsacSeqExpandedObjective`, `mjsacSeqObjective_eq_expanded`, `isMaxOn_mjsacSeqObjective_iff`,
  `exists_isMaxOn_mjsacSeqObjective`, `strictConvexOn_mjsacSeqObjective`,
  `mem_extremePoints_of_isMaxOn_mjsacSeqObjective`,
  `mem_frontier_of_isMaxOn_mjsacSeqObjective`: existence, quadratic expansion, strict convexity,
  and extreme-point/boundary attainment for the joint and sequential MJSAC optimization problems.

## Source correspondence

* Section III (Covariance Matrix Design: MJSAC): `beampatternSpectrahedron`, LMI realization,
  entrywise and Frobenius bounds, compactness, pairwise distance bounds `≤ √2` for unit-trace
  matrices and their matrix square roots, and the joint and sequential MJSAC objectives.
-/

@[expose] public section

namespace Papers.arxiv_2606_11351

open scoped Matrix MatrixOrder

/-! ### Beampattern-Invariant Spectrahedron -/

/-- Feasible set of real `N × N` positive semidefinite covariance matrices sharing all diagonal
entries and all `m`-th subdiagonal traces with `R`. -/
def beampatternSpectrahedron {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) :
    Set (Matrix (Fin N) (Fin N) ℝ) :=
  {Z | Z.PosSemidef ∧ (∀ p : Fin N, Z p p = R p p) ∧
    (∀ m : Fin N, (subdiagMatrix N m * Z).trace = (subdiagMatrix N m * R).trace)}

theorem beampatternSpectrahedron_def {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) :
    beampatternSpectrahedron R =
      {Z | Z.PosSemidef ∧ (∀ p : Fin N, Z p p = R p p) ∧
        (∀ m : Fin N, (subdiagMatrix N m * Z).trace = (subdiagMatrix N m * R).trace)} :=
  rfl

@[simp, grind =]
theorem mem_beampatternSpectrahedron_iff {N : ℕ} {R Z : Matrix (Fin N) (Fin N) ℝ} :
    Z ∈ beampatternSpectrahedron R ↔
      Z.PosSemidef ∧ (∀ p : Fin N, Z p p = R p p) ∧
        (∀ m : Fin N, (subdiagMatrix N m * Z).trace = (subdiagMatrix N m * R).trace) :=
  Iff.rfl

/-- Every matrix in `beampatternSpectrahedron R` is symmetric. -/
theorem isSymm_of_mem_beampatternSpectrahedron {N : ℕ} {R Z : Matrix (Fin N) (Fin N) ℝ}
    (hZ : Z ∈ beampatternSpectrahedron R) :
    Z.IsSymm := by
  simpa [Matrix.IsSymm] using hZ.1.isHermitian.eq

/-- Every matrix in `beampatternSpectrahedron R` embeds into the positive semidefinite proper cone
`ProperCone.psdCone (Fin N)`. -/
theorem mem_psdCone_of_mem_beampatternSpectrahedron {N : ℕ} {R Z : Matrix (Fin N) (Fin N) ℝ}
    (hZ : Z ∈ beampatternSpectrahedron R) :
    Matrix.SymmFrobenius.ofIsSymm Z (isSymm_of_mem_beampatternSpectrahedron hZ) ∈
      ProperCone.psdCone (Fin N) :=
  ProperCone.mem_psdCone_iff.mpr hZ.1

/-- Every matrix in `beampatternSpectrahedron R` has trace equal to `R.trace`. -/
theorem trace_eq_of_mem_beampatternSpectrahedron {N : ℕ} {R Z : Matrix (Fin N) (Fin N) ℝ}
    (hZ : Z ∈ beampatternSpectrahedron R) :
    Z.trace = R.trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact Finset.sum_congr rfl fun p _ ↦ hZ.2.1 p

/-- A positive semidefinite matrix `R` belongs to `beampatternSpectrahedron R`. -/
theorem self_mem_beampatternSpectrahedron {N : ℕ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : R.PosSemidef) :
    R ∈ beampatternSpectrahedron R :=
  ⟨hR, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Any matrix in `beampatternSpectrahedron R` generates the exact same radar beampattern as a
symmetric covariance matrix `R` at every angle `θ`. -/
theorem beampattern_eq_of_mem_beampatternSpectrahedron {N : ℕ}
    {R Z : Matrix (Fin N) (Fin N) ℝ} (hR : R.IsSymm)
    (hZ : Z ∈ beampatternSpectrahedron R) (θ : ℝ) :
    beampattern Z θ = beampattern R θ :=
  beampattern_eq_of_trace_subdiagMatrix_eq
    (isSymm_of_mem_beampatternSpectrahedron hZ) hR hZ.2.2 θ

/-- `beampatternSpectrahedron R` is convex. -/
theorem convex_beampatternSpectrahedron {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) :
    Convex ℝ (beampatternSpectrahedron R) := by
  intro Z₁ hZ₁ Z₂ hZ₂ a b ha hb hab
  refine ⟨(hZ₁.1.smul ha).add (hZ₂.1.smul hb), fun p ↦ ?_, fun m ↦ ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hZ₁.2.1 p, hZ₂.2.1 p]
    calc a * R p p + b * R p p = (a + b) * R p p := by ring
      _ = R p p := by rw [hab, one_mul]
  · rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hZ₁.2.2 m, hZ₂.2.2 m]
    calc a * (subdiagMatrix N m * R).trace + b * (subdiagMatrix N m * R).trace
      _ = (a + b) * (subdiagMatrix N m * R).trace := by ring
      _ = (subdiagMatrix N m * R).trace := by rw [hab, one_mul]

/-- `beampatternSpectrahedron R` is closed in `Matrix (Fin N) (Fin N) ℝ`. -/
theorem isClosed_beampatternSpectrahedron {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) :
    IsClosed (beampatternSpectrahedron R) := by
  have hset :
      beampatternSpectrahedron R =
        {Z : Matrix (Fin N) (Fin N) ℝ | Z.PosSemidef} ∩
          (⋂ p : Fin N, {Z : Matrix (Fin N) (Fin N) ℝ | Z p p = R p p}) ∩
          (⋂ m : Fin N,
            {Z : Matrix (Fin N) (Fin N) ℝ |
              (subdiagMatrix N m * Z).trace = (subdiagMatrix N m * R).trace}) := by
    ext Z
    simp only [mem_beampatternSpectrahedron_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, and_assoc]
  rw [hset]
  refine (isClosed_setOfPred_posSemidef.inter (isClosed_iInter fun p ↦ ?_)).inter
    (isClosed_iInter fun m ↦ ?_)
  · exact isClosed_singleton.preimage ((continuous_apply p).comp (continuous_apply p))
  · have hcont : Continuous fun Z : Matrix (Fin N) (Fin N) ℝ ↦ (subdiagMatrix N m * Z).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      fun_prop
    exact isClosed_singleton.preimage hcont

/-! ### Explicit `Matrix.spectrahedron` LMI Realization -/

/-- Constant matrix `H₀` of the linear matrix pencil realizing `beampatternSpectrahedron R`,
fixing the diagonal entries to `R p p` and the last-column off-diagonal entries to the
corresponding subdiagonal traces of `R`. -/
def beampatternLmiH₀ {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun a b ↦
    if a = b then R a a
    else if h : max a.val b.val + 1 = N then
      (subdiagMatrix N ⟨max a.val b.val - min a.val b.val, by omega⟩ * R).trace
    else 0

@[simp, grind =]
theorem beampatternLmiH₀_apply {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) (a b : Fin N) :
    beampatternLmiH₀ R a b =
      if a = b then R a a
      else if h : max a.val b.val + 1 = N then
        (subdiagMatrix N ⟨max a.val b.val - min a.val b.val, by omega⟩ * R).trace
      else 0 :=
  rfl

/-- `beampatternLmiH₀ R` is symmetric for any matrix `R`. -/
theorem isSymm_beampatternLmiH₀ {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) :
    (beampatternLmiH₀ R).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, beampatternLmiH₀_apply]
  by_cases hab : a = b
  · subst hab
    simp
  · have hba : b ≠ a := Ne.symm hab
    simp only [hab, ↓reduceIte, hba, max_comm b.val a.val, min_comm b.val a.val]

/-- Direction matrices `H l` of the linear matrix pencil for `beampatternSpectrahedron R`,
indexed by upper-triangular off-diagonal coordinates `l = ((i, j), hij, hjN)` with `i < j < N - 1`,
perturbing `(i, j)` by `+1` and the last-column partner `(N - 1 - (j - i), N - 1)` by `-1`. -/
def beampatternLmiH (N : ℕ)
    (l : {p : Fin N × Fin N // p.1.val < p.2.val ∧ p.2.val + 1 < N}) :
    Matrix (Fin N) (Fin N) ℝ :=
  let i : Fin N := l.1.1
  let j : Fin N := l.1.2
  let i' : Fin N := ⟨N - 1 - (j.val - i.val), by omega⟩
  let j' : Fin N := ⟨N - 1, by omega⟩
  Matrix.of fun a b ↦
    (if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then (1 : ℝ) else 0) -
      (if (a = i' ∧ b = j') ∨ (a = j' ∧ b = i') then (1 : ℝ) else 0)

@[simp, grind =]
theorem beampatternLmiH_apply (N : ℕ)
    (l : {p : Fin N × Fin N // p.1.val < p.2.val ∧ p.2.val + 1 < N}) (a b : Fin N) :
    beampatternLmiH N l a b =
      (if (a = l.1.1 ∧ b = l.1.2) ∨ (a = l.1.2 ∧ b = l.1.1) then (1 : ℝ) else 0) -
        (if (a = ⟨N - 1 - (l.1.2.val - l.1.1.val), by omega⟩ ∧ b = ⟨N - 1, by omega⟩) ∨
            (a = ⟨N - 1, by omega⟩ ∧ b = ⟨N - 1 - (l.1.2.val - l.1.1.val), by omega⟩)
          then (1 : ℝ) else 0) :=
  rfl

/-- Every pencil matrix `beampatternLmiH N l` is symmetric. -/
theorem isSymm_beampatternLmiH (N : ℕ)
    (l : {p : Fin N × Fin N // p.1.val < p.2.val ∧ p.2.val + 1 < N}) :
    (beampatternLmiH N l).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, beampatternLmiH_apply]
  have h1 :
      ((b = l.1.1 ∧ a = l.1.2) ∨ (b = l.1.2 ∧ a = l.1.1)) ↔
        ((a = l.1.1 ∧ b = l.1.2) ∨ (a = l.1.2 ∧ b = l.1.1)) := by
    tauto
  have h2 :
      ((b = ⟨N - 1 - (l.1.2.val - l.1.1.val), by omega⟩ ∧ a = ⟨N - 1, by omega⟩) ∨
          (b = ⟨N - 1, by omega⟩ ∧ a = ⟨N - 1 - (l.1.2.val - l.1.1.val), by omega⟩)) ↔
        ((a = ⟨N - 1 - (l.1.2.val - l.1.1.val), by omega⟩ ∧ b = ⟨N - 1, by omega⟩) ∨
          (a = ⟨N - 1, by omega⟩ ∧ b = ⟨N - 1 - (l.1.2.val - l.1.1.val), by omega⟩)) := by
    tauto
  simp only [h1, h2]

/-- Extracts the free upper-triangular coordinates `(i, j)` (`i < j < N - 1`) of `Z`. -/
def beampatternLmiCoords {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℝ) :
    {p : Fin N × Fin N // p.1.val < p.2.val ∧ p.2.val + 1 < N} → ℝ :=
  fun l ↦ Z l.1.1 l.1.2

@[simp, grind =]
theorem beampatternLmiCoords_apply {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℝ)
    (l : {p : Fin N × Fin N // p.1.val < p.2.val ∧ p.2.val + 1 < N}) :
    beampatternLmiCoords Z l = Z l.1.1 l.1.2 :=
  rfl

section LmiHelpers

private def lmiIdxMk (N k m : ℕ) (hk : k + m + 1 < N) (hm : 0 < m) :
    {p : Fin N × Fin N // p.1.val < p.2.val ∧ p.2.val + 1 < N} :=
  ⟨(⟨k, by omega⟩, ⟨k + m, by omega⟩), by dsimp; omega, by dsimp; omega⟩

private lemma beampatternLmiH_diag (N : ℕ)
    (l : {p : Fin N × Fin N // p.1.val < p.2.val ∧ p.2.val + 1 < N}) (p : Fin N) :
    beampatternLmiH N l p p = 0 := by
  have hij : l.1.1.val < l.1.2.val := l.2.1
  have hjN : l.1.2.val + 1 < N := l.2.2
  have h1 : ¬ ((p = l.1.1 ∧ p = l.1.2) ∨ (p = l.1.2 ∧ p = l.1.1)) := by
    rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact absurd (congrArg Fin.val h) (by omega)
  have h2 :
      ¬ ((p = ⟨N - 1 - (l.1.2.val - l.1.1.val), by omega⟩ ∧ p = ⟨N - 1, by omega⟩) ∨
          (p = ⟨N - 1, by omega⟩ ∧ p = ⟨N - 1 - (l.1.2.val - l.1.1.val), by omega⟩)) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      have h1' := congrArg Fin.val h1 <;>
      have h2' := congrArg Fin.val h2 <;>
      dsimp at h1' h2' <;>
      omega
  rw [beampatternLmiH_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h2), sub_zero]

private lemma lmiEval_beampatternLmi_diag {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ)
    (u : {p : Fin N × Fin N // p.1.val < p.2.val ∧ p.2.val + 1 < N} → ℝ) (p : Fin N) :
    Matrix.lmiEval (beampatternLmiH₀ R) (beampatternLmiH N) u p p = R p p := by
  rw [Matrix.lmiEval_apply, beampatternLmiH₀_apply]
  simp_rw [beampatternLmiH_diag]
  simp

private lemma lmiEval_beampatternLmi_upper_interior {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ)
    (u : {p : Fin N × Fin N // p.1.val < p.2.val ∧ p.2.val + 1 < N} → ℝ)
    {a b : Fin N} (hab : a.val < b.val) (hbN : b.val + 1 < N) :
    Matrix.lmiEval (beampatternLmiH₀ R) (beampatternLmiH N) u a b = u ⟨(a, b), hab, hbN⟩ := by
  rw [Matrix.lmiEval_apply, beampatternLmiH₀_apply]
  have hne : a ≠ b := Fin.ne_of_lt hab
  have hmax : max a.val b.val + 1 ≠ N := by rw [max_eq_right (le_of_lt hab)]; omega
  simp only [hne, ↓reduceIte]
  split_ifs with h
  · exact absurd h hmax
  · rw [zero_add]
    let l₀ : {p : Fin N × Fin N // p.1.val < p.2.val ∧ p.2.val + 1 < N} := ⟨(a, b), hab, hbN⟩
    have hterm : ∀ l : {p : Fin N × Fin N // p.1.val < p.2.val ∧ p.2.val + 1 < N},
        u l * beampatternLmiH N l a b = if l = l₀ then u l₀ else 0 := by
      intro l
      have hij : l.1.1.val < l.1.2.val := l.2.1
      have hjN : l.1.2.val + 1 < N := l.2.2
      have h2 :
          ¬ ((a = ⟨N - 1 - (l.1.2.val - l.1.1.val), by omega⟩ ∧ b = ⟨N - 1, by omega⟩) ∨
              (a = ⟨N - 1, by omega⟩ ∧ b = ⟨N - 1 - (l.1.2.val - l.1.1.val), by omega⟩)) := by
        rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · have h2' := congrArg Fin.val h2
          dsimp at h2'
          omega
        · have h1' := congrArg Fin.val h1
          dsimp at h1'
          omega
      have h1 :
          ((a = l.1.1 ∧ b = l.1.2) ∨ (a = l.1.2 ∧ b = l.1.1)) ↔ l = l₀ := by
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · rfl
          · omega
        · rintro rfl
          exact Or.inl ⟨rfl, rfl⟩
      rw [beampatternLmiH_apply, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h2), sub_zero]
      by_cases hl : l = l₀
      · subst hl
        simp [l₀]
      · have hnot : ¬ ((a = l.1.1 ∧ b = l.1.2) ∨ (a = l.1.2 ∧ b = l.1.1)) := mt h1.mp hl
        simp [hnot, hl]
    simp_rw [hterm]
    simp [l₀]

private lemma lmiEval_beampatternLmi_last_col {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ)
    (u : {p : Fin N × Fin N // p.1.val < p.2.val ∧ p.2.val + 1 < N} → ℝ)
    {a b : Fin N} (hab : a.val < b.val) (hbN : b.val + 1 = N) :
    Matrix.lmiEval (beampatternLmiH₀ R) (beampatternLmiH N) u a b =
      (subdiagMatrix N ⟨b.val - a.val, by omega⟩ * R).trace -
        ∑ k : Fin (N - 1 - (b.val - a.val)),
          u (lmiIdxMk N k.val (b.val - a.val) (by omega) (by omega)) := by
  rw [Matrix.lmiEval_apply, beampatternLmiH₀_apply]
  have hne : a ≠ b := Fin.ne_of_lt hab
  have hmax_eq : max a.val b.val = b.val := max_eq_right (le_of_lt hab)
  have hmin_eq : min a.val b.val = a.val := min_eq_left (le_of_lt hab)
  have hmax : max a.val b.val + 1 = N := by omega
  simp only [hne, ↓reduceIte]
  split_ifs
  have hm_congr :
      (⟨max a.val b.val - min a.val b.val, by omega⟩ : Fin N) =
        ⟨b.val - a.val, by omega⟩ := by
    ext
    simp [hmax_eq, hmin_eq]
  rw [hm_congr, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  let m : ℕ := b.val - a.val
  have hm_pos : 0 < m := by omega
  let t : Finset {p : Fin N × Fin N // p.1.val < p.2.val ∧ p.2.val + 1 < N} :=
    Finset.univ.filter fun l ↦ l.1.2.val - l.1.1.val = m
  have hterm :
      ∀ l : {p : Fin N × Fin N // p.1.val < p.2.val ∧ p.2.val + 1 < N},
        u l * beampatternLmiH N l a b = if l ∈ t then -u l else 0 := by
    intro l
    have hij : l.1.1.val < l.1.2.val := l.2.1
    have hjN : l.1.2.val + 1 < N := l.2.2
    have h1 : ¬ ((a = l.1.1 ∧ b = l.1.2) ∨ (a = l.1.2 ∧ b = l.1.1)) := by
      rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · have h2v := congrArg Fin.val h2
        omega
      · have h1v := congrArg Fin.val h1
        omega
    have h2 :
        ((a = ⟨N - 1 - (l.1.2.val - l.1.1.val), by omega⟩ ∧ b = ⟨N - 1, by omega⟩) ∨
            (a = ⟨N - 1, by omega⟩ ∧ b = ⟨N - 1 - (l.1.2.val - l.1.1.val), by omega⟩)) ↔
          l ∈ t := by
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, m]
      constructor
      · rintro (⟨h1', _⟩ | ⟨h1', _⟩)
        · have h1v := congrArg Fin.val h1'
          dsimp at h1v
          omega
        · have h1v := congrArg Fin.val h1'
          dsimp at h1v
          omega
      · intro hdiff
        refine Or.inl ⟨?_, ?_⟩ <;> ext <;> dsimp <;> omega
    rw [beampatternLmiH_apply, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h1), zero_sub]
    by_cases hl : l ∈ t
    · simp [hl, h2.mpr hl]
    · have h2not :
          ¬ ((a = ⟨N - 1 - (l.1.2.val - l.1.1.val), by omega⟩ ∧ b = ⟨N - 1, by omega⟩) ∨
              (a = ⟨N - 1, by omega⟩ ∧ b = ⟨N - 1 - (l.1.2.val - l.1.1.val), by omega⟩)) :=
        mt h2.mp hl
      simp [hl, h2not]
  simp_rw [hterm, ← Finset.sum_filter]
  have ht_eq :
      Finset.univ.filter
          (fun l : {p : Fin N × Fin N // p.1.val < p.2.val ∧ p.2.val + 1 < N} ↦ l ∈ t) =
        t := by
    ext l
    simp
  rw [ht_eq]
  refine (Finset.sum_bij'
    (fun (k : Fin (N - 1 - m)) _ ↦ lmiIdxMk N k.val m (by omega) hm_pos)
    (fun (l : {p : Fin N × Fin N // p.1.val < p.2.val ∧ p.2.val + 1 < N}) hl ↦
      ⟨l.1.1.val, by
        have hl' : l.1.2.val - l.1.1.val = m := (Finset.mem_filter.mp hl).2
        have hjN : l.1.2.val + 1 < N := l.2.2
        omega⟩)
    (fun (k : Fin (N - 1 - m)) _ ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [lmiIdxMk]; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ by ext; rfl)
    (fun l hl ↦ by
      have hl' : l.1.2.val - l.1.1.val = m := (Finset.mem_filter.mp hl).2
      ext
      · rfl
      · dsimp [lmiIdxMk]; omega)
    (fun _ _ ↦ rfl)).symm

private lemma trace_subdiagMatrix_mul_split {N : ℕ} (m : Fin N) (hm : 0 < m.val)
    (Z : Matrix (Fin N) (Fin N) ℝ) :
    (subdiagMatrix N m * Z).trace =
      (∑ k : Fin (N - 1 - m.val),
          Z ⟨k.val, by omega⟩ ⟨k.val + m.val, by omega⟩) +
        Z ⟨N - 1 - m.val, by omega⟩ ⟨N - 1, by omega⟩ := by
  rw [trace_subdiagMatrix_mul]
  have hlen : N - m.val = (N - 1 - m.val) + 1 := by omega
  let e : Fin ((N - 1 - m.val) + 1) ≃ Fin (N - m.val) := finCongr hlen.symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : (⟨k.val, by omega⟩ : Fin N) =
        ⟨(e k.castSucc).val, Nat.lt_of_lt_of_le (e k.castSucc).isLt (Nat.sub_le N m)⟩ := by
      ext; simp [e]
    have hk2 : (⟨k.val + m.val, by omega⟩ : Fin N) =
        ⟨(e k.castSucc).val + m.val, Nat.add_lt_of_lt_sub (e k.castSucc).isLt⟩ := by
      ext; simp [e]
    rw [hk1, hk2]
  · have hl1 : (⟨N - 1 - m.val, by omega⟩ : Fin N) =
        ⟨(e (Fin.last (N - 1 - m.val))).val,
          Nat.lt_of_lt_of_le (e (Fin.last (N - 1 - m.val))).isLt (Nat.sub_le N m)⟩ := by
      ext; simp [e]
    have hl2 : (⟨N - 1, by omega⟩ : Fin N) =
        ⟨(e (Fin.last (N - 1 - m.val))).val + m.val,
          Nat.add_lt_of_lt_sub (e (Fin.last (N - 1 - m.val))).isLt⟩ := by
      ext; simp [e]; omega
    rw [hl1, hl2]

private lemma lmiEval_beampatternLmi_trace_subdiagMatrix {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ)
    (u : {p : Fin N × Fin N // p.1.val < p.2.val ∧ p.2.val + 1 < N} → ℝ) (m : Fin N) :
    (subdiagMatrix N m * Matrix.lmiEval (beampatternLmiH₀ R) (beampatternLmiH N) u).trace =
      (subdiagMatrix N m * R).trace := by
  rcases Nat.eq_zero_or_pos m.val with hm0 | hm_pos
  · have : NeZero N := ⟨by omega⟩
    have hm_eq : m = 0 := Fin.ext hm0
    subst hm_eq
    rw [subdiagMatrix_zero_eq_one, Matrix.one_mul, Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_congr rfl fun p _ ↦ lmiEval_beampatternLmi_diag R u p
  · rw [trace_subdiagMatrix_mul_split m hm_pos]
    have hfirst :
        (∑ k : Fin (N - 1 - m.val),
            Matrix.lmiEval (beampatternLmiH₀ R) (beampatternLmiH N) u
              ⟨k.val, by omega⟩ ⟨k.val + m.val, by omega⟩) =
          ∑ k : Fin (N - 1 - m.val), u (lmiIdxMk N k.val m.val (by omega) hm_pos) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact lmiEval_beampatternLmi_upper_interior R u (by dsimp; omega) (by dsimp; omega)
    have hlast :
        Matrix.lmiEval (beampatternLmiH₀ R) (beampatternLmiH N) u
            ⟨N - 1 - m.val, by omega⟩ ⟨N - 1, by omega⟩ =
          (subdiagMatrix N m * R).trace -
            ∑ k : Fin (N - 1 - m.val), u (lmiIdxMk N k.val m.val (by omega) hm_pos) := by
      have hl := lmiEval_beampatternLmi_last_col R u
        (a := ⟨N - 1 - m.val, by omega⟩) (b := ⟨N - 1, by omega⟩)
        (by dsimp; omega) (by dsimp; omega)
      have hm_eq :
          (⟨(⟨N - 1, by omega⟩ : Fin N).val - (⟨N - 1 - m.val, by omega⟩ : Fin N).val,
            by omega⟩ : Fin N) = m := by
        ext
        dsimp
        omega
      convert hl using 2
      · rw [hm_eq]
      · have hlen :
            N - 1 -
                ((⟨N - 1, by omega⟩ : Fin N).val -
                  (⟨N - 1 - m.val, by omega⟩ : Fin N).val) =
              N - 1 - m.val := by
          dsimp
          omega
        let e : Fin (N - 1 - m.val) ≃
            Fin (N - 1 -
              ((⟨N - 1, by omega⟩ : Fin N).val -
                (⟨N - 1 - m.val, by omega⟩ : Fin N).val)) :=
          finCongr hlen.symm
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        ext
        · simp [e, lmiIdxMk]
        · simp [e, lmiIdxMk]; omega
    rw [hfirst, hlast]
    ring

private lemma lmiEval_beampatternLmiCoords_eq {N : ℕ} {R Z : Matrix (Fin N) (Fin N) ℝ}
    (hZ : Z.IsSymm) (hdiag : ∀ p : Fin N, Z p p = R p p)
    (hsub : ∀ m : Fin N, (subdiagMatrix N m * Z).trace = (subdiagMatrix N m * R).trace) :
    Matrix.lmiEval (beampatternLmiH₀ R) (beampatternLmiH N) (beampatternLmiCoords Z) = Z := by
  have hWsymm :
      (Matrix.lmiEval (beampatternLmiH₀ R) (beampatternLmiH N)
        (beampatternLmiCoords Z)).IsSymm :=
    Matrix.isSymm_lmiEval (isSymm_beampatternLmiH₀ R) (isSymm_beampatternLmiH N)
      (beampatternLmiCoords Z)
  have hupper : ∀ a b : Fin N, a.val ≤ b.val →
      Matrix.lmiEval (beampatternLmiH₀ R) (beampatternLmiH N)
        (beampatternLmiCoords Z) a b = Z a b := by
    intro a b hab
    rcases eq_or_lt_of_le hab with heq | hlt
    · have hab_eq : a = b := Fin.ext heq
      subst hab_eq
      rw [lmiEval_beampatternLmi_diag, hdiag]
    · by_cases hbN : b.val + 1 < N
      · rw [lmiEval_beampatternLmi_upper_interior R (beampatternLmiCoords Z) hlt hbN,
          beampatternLmiCoords_apply]
      · have hbN' : b.val + 1 = N := by omega
        rw [lmiEval_beampatternLmi_last_col R (beampatternLmiCoords Z) hlt hbN']
        let m : Fin N := ⟨b.val - a.val, by omega⟩
        have hm_pos : 0 < m.val := by dsimp [m]; omega
        have htr := trace_subdiagMatrix_mul_split m hm_pos Z
        rw [hsub m] at htr
        have ha_eq : (⟨N - 1 - m.val, by omega⟩ : Fin N) = a := by
          ext; dsimp [m]; omega
        have hb_eq : (⟨N - 1, by omega⟩ : Fin N) = b := by
          ext; dsimp; omega
        rw [ha_eq, hb_eq] at htr
        have hsum :
            (∑ k : Fin (N - 1 - (b.val - a.val)),
                beampatternLmiCoords Z
                  (lmiIdxMk N k.val (b.val - a.val) (by omega) (by omega))) =
              ∑ k : Fin (N - 1 - m.val), Z ⟨k.val, by omega⟩ ⟨k.val + m.val, by omega⟩ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [beampatternLmiCoords_apply, lmiIdxMk, m]
        rw [hsum]
        linarith
  ext a b
  rcases le_total a.val b.val with hab | hba
  · exact hupper a b hab
  · rw [← hWsymm.apply a b, ← hZ.apply a b]
    exact hupper b a hba

end LmiHelpers

/-- Forward evaluation equivalence: `Matrix.lmiEval (beampatternLmiH₀ R) (beampatternLmiH N) u`
belongs to `beampatternSpectrahedron R` if and only if `u` belongs to
`Matrix.spectrahedron (beampatternLmiH₀ R) (beampatternLmiH N)`. -/
theorem lmiEval_beampatternLmi_mem_beampatternSpectrahedron_iff {N : ℕ}
    (R : Matrix (Fin N) (Fin N) ℝ)
    (u : {p : Fin N × Fin N // p.1.val < p.2.val ∧ p.2.val + 1 < N} → ℝ) :
    Matrix.lmiEval (beampatternLmiH₀ R) (beampatternLmiH N) u ∈ beampatternSpectrahedron R ↔
      u ∈ Matrix.spectrahedron (beampatternLmiH₀ R) (beampatternLmiH N) := by
  rw [mem_beampatternSpectrahedron_iff, Matrix.mem_spectrahedron_iff]
  exact ⟨fun h ↦ h.1, fun hpsd ↦
    ⟨hpsd, lmiEval_beampatternLmi_diag R u, lmiEval_beampatternLmi_trace_subdiagMatrix R u⟩⟩

/-- Realization of `beampatternSpectrahedron R` as the image of `Matrix.spectrahedron` under the
affine pencil `(beampatternLmiH₀ R, beampatternLmiH N)`. -/
theorem mem_beampatternSpectrahedron_iff_mem_spectrahedron {N : ℕ}
    {R Z : Matrix (Fin N) (Fin N) ℝ} :
    Z ∈ beampatternSpectrahedron R ↔
      ∃ u, u ∈ Matrix.spectrahedron (beampatternLmiH₀ R) (beampatternLmiH N) ∧
        Matrix.lmiEval (beampatternLmiH₀ R) (beampatternLmiH N) u = Z := by
  constructor
  · intro hZ
    refine ⟨beampatternLmiCoords Z, ?_,
      lmiEval_beampatternLmiCoords_eq (isSymm_of_mem_beampatternSpectrahedron hZ) hZ.2.1 hZ.2.2⟩
    rw [Matrix.mem_spectrahedron_iff,
      lmiEval_beampatternLmiCoords_eq (isSymm_of_mem_beampatternSpectrahedron hZ) hZ.2.1 hZ.2.2]
    exact hZ.1
  · rintro ⟨u, hu, rfl⟩
    exact (lmiEval_beampatternLmi_mem_beampatternSpectrahedron_iff R u).mpr hu

/-! ### Entrywise and Frobenius Boundedness and Compactness -/

/-- Every diagonal entry of a real positive semidefinite matrix is nonnegative. -/
theorem diag_nonneg_of_posSemidef {N : ℕ} {Z : Matrix (Fin N) (Fin N) ℝ}
    (hZ : Z.PosSemidef) (p : Fin N) :
    0 ≤ Z p p := by
  have h := hZ.dotProduct_mulVec_nonneg (Pi.single p (1 : ℝ))
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h

/-- Principal `2 × 2` minor bound `Z p q ^ 2 ≤ Z p p * Z q q` for any real positive semidefinite
matrix `Z`. -/
theorem sq_entry_le_diag_mul_diag_of_posSemidef {N : ℕ} {Z : Matrix (Fin N) (Fin N) ℝ}
    (hZ : Z.PosSemidef) (p q : Fin N) :
    Z p q ^ 2 ≤ Z p p * Z q q := by
  have hsymm : Z q p = Z p q := by
    simpa [Matrix.conjTranspose_apply, star_trivial] using
      congrFun (congrFun hZ.isHermitian.eq p) q
  have hquad : ∀ a b : ℝ, 0 ≤ a ^ 2 * Z p p + 2 * a * b * Z p q + b ^ 2 * Z q q := by
    intro a b
    let x : Fin N → ℝ := a • Pi.single p (1 : ℝ) + b • Pi.single q (1 : ℝ)
    have hx := hZ.dotProduct_mulVec_nonneg x
    have hqp : Pi.single q (1 : ℝ) ⬝ᵥ Z.mulVec (Pi.single p (1 : ℝ)) = Z p q := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply, hsymm]
    have hpq : Pi.single p (1 : ℝ) ⬝ᵥ Z.mulVec (Pi.single q (1 : ℝ)) = Z p q := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hpp : Pi.single p (1 : ℝ) ⬝ᵥ Z.mulVec (Pi.single p (1 : ℝ)) = Z p p := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hqq : Pi.single q (1 : ℝ) ⬝ᵥ Z.mulVec (Pi.single q (1 : ℝ)) = Z q q := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hexpand :
        star x ⬝ᵥ Z.mulVec x = a ^ 2 * Z p p + 2 * a * b * Z p q + b ^ 2 * Z q q := by
      simp only [x, star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hpp, hpq, hqp, hqq]
      ring
    linarith
  rcases eq_or_lt_of_le (diag_nonneg_of_posSemidef hZ q) with hqq0 | hqq_pos
  · have hpq0 : Z p q = 0 := by
      by_contra hpq_ne
      have hneg := hquad 1 (-(Z p p + 1) / (2 * Z p q))
      rw [← hqq0] at hneg
      have hcancel : 2 * 1 * (-(Z p p + 1) / (2 * Z p q)) * Z p q = -(Z p p + 1) := by
        field_simp
      linarith
    rw [hpq0, ← hqq0]
    norm_num
  · have hdet := hquad (Z q q) (-Z p q)
    have hfac :
        Z q q ^ 2 * Z p p + 2 * Z q q * (-Z p q) * Z p q + (-Z p q) ^ 2 * Z q q =
          Z q q * (Z p p * Z q q - Z p q ^ 2) := by
      ring
    rw [hfac] at hdet
    nlinarith

/-- Entrywise bound `|Z p q| ≤ √(R p p * R q q)` for `Z ∈ beampatternSpectrahedron R`. -/
theorem abs_entry_le_sqrt_diag_of_mem_beampatternSpectrahedron {N : ℕ}
    {R Z : Matrix (Fin N) (Fin N) ℝ} (hZ : Z ∈ beampatternSpectrahedron R) (p q : Fin N) :
    |Z p q| ≤ Real.sqrt (R p p * R q q) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [← hZ.2.1 p, ← hZ.2.1 q]
  exact sq_entry_le_diag_mul_diag_of_posSemidef hZ.1 p q

/-- Entrywise bound `|Z p q| ≤ R.trace` for `Z ∈ beampatternSpectrahedron R`. -/
theorem abs_entry_le_trace_of_mem_beampatternSpectrahedron {N : ℕ}
    {R Z : Matrix (Fin N) (Fin N) ℝ} (hZ : Z ∈ beampatternSpectrahedron R) (p q : Fin N) :
    |Z p q| ≤ R.trace := by
  have hp_le : Z p p ≤ Z.trace :=
    Finset.single_le_sum (fun i _ ↦ diag_nonneg_of_posSemidef hZ.1 i) (Finset.mem_univ p)
  have hq_le : Z q q ≤ Z.trace :=
    Finset.single_le_sum (fun i _ ↦ diag_nonneg_of_posSemidef hZ.1 i) (Finset.mem_univ q)
  have hsq : Z p q ^ 2 ≤ R.trace ^ 2 := by
    calc Z p q ^ 2 ≤ Z p p * Z q q := sq_entry_le_diag_mul_diag_of_posSemidef hZ.1 p q
      _ ≤ Z.trace * Z.trace :=
          mul_le_mul hp_le hq_le (diag_nonneg_of_posSemidef hZ.1 q)
            ((diag_nonneg_of_posSemidef hZ.1 p).trans hp_le)
      _ = R.trace ^ 2 := by rw [trace_eq_of_mem_beampatternSpectrahedron hZ, sq]
  have htr_nonneg : 0 ≤ R.trace := by
    rw [← trace_eq_of_mem_beampatternSpectrahedron hZ]
    exact (diag_nonneg_of_posSemidef hZ.1 p).trans hp_le
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq htr_nonneg)

/-- Unit-trace entrywise bound `|Z p q| ≤ 1` for `Z ∈ beampatternSpectrahedron R` when
`R.trace = 1`. -/
theorem abs_entry_le_one_of_mem_beampatternSpectrahedron {N : ℕ}
    {R Z : Matrix (Fin N) (Fin N) ℝ} (hZ : Z ∈ beampatternSpectrahedron R)
    (htr : R.trace = 1) (p q : Fin N) :
    |Z p q| ≤ 1 := by
  simpa [htr] using abs_entry_le_trace_of_mem_beampatternSpectrahedron hZ p q

/-- For any real positive semidefinite matrix `Z`, the squared Frobenius norm `‖Z‖_F ^ 2` is
bounded above by `Z.trace ^ 2`. -/
theorem frobenius_norm_sq_le_trace_sq_of_posSemidef {N : ℕ}
    {Z : Matrix (Fin N) (Fin N) ℝ} (hZ : Z.PosSemidef) :
    (open scoped Matrix.Norms.Frobenius in ‖Z‖ ^ 2 ≤ Z.trace ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  calc ∑ p : Fin N, ∑ q : Fin N, Z p q * Z p q
    _ = ∑ p : Fin N, ∑ q : Fin N, Z p q ^ 2 := by
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        ring
    _ ≤ ∑ p : Fin N, ∑ q : Fin N, Z p p * Z q q :=
        Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦
          sq_entry_le_diag_mul_diag_of_posSemidef hZ p q
    _ = (∑ p : Fin N, Z p p) * (∑ q : Fin N, Z q q) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ (Finset.mul_sum _ _ _).symm
    _ = Z.trace ^ 2 := by
        simp only [Matrix.trace, Matrix.diag_apply, sq]

/-- For every `Z ∈ beampatternSpectrahedron R`, the Frobenius norm `‖Z‖_F` is bounded above by
`R.trace`. -/
theorem frobenius_norm_le_trace_of_mem_beampatternSpectrahedron {N : ℕ}
    {R Z : Matrix (Fin N) (Fin N) ℝ} (hZ : Z ∈ beampatternSpectrahedron R) :
    (open scoped Matrix.Norms.Frobenius in ‖Z‖ ≤ R.trace) := by
  open scoped Matrix.Norms.Frobenius in
  have htr_nonneg : 0 ≤ R.trace := by
    rw [← trace_eq_of_mem_beampatternSpectrahedron hZ]
    exact Finset.sum_nonneg fun p _ ↦ diag_nonneg_of_posSemidef hZ.1 p
  have hsq : ‖Z‖ ^ 2 ≤ R.trace ^ 2 := by
    rw [← trace_eq_of_mem_beampatternSpectrahedron hZ]
    exact frobenius_norm_sq_le_trace_sq_of_posSemidef hZ.1
  exact le_of_sq_le_sq hsq htr_nonneg

/-- `beampatternSpectrahedron R` is compact for every `R : Matrix (Fin N) (Fin N) ℝ`. -/
theorem isCompact_beampatternSpectrahedron {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) :
    IsCompact (beampatternSpectrahedron R) := by
  open scoped Matrix.Norms.Frobenius in
  refine (isCompact_closedBall (0 : Matrix (Fin N) (Fin N) ℝ) R.trace).of_isClosed_subset
    (isClosed_beampatternSpectrahedron R) fun Z hZ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact frobenius_norm_le_trace_of_mem_beampatternSpectrahedron hZ

/-! ### Pairwise Distance Upper Bounds and Square-Root Constellation Bridge -/

/-- Squared Frobenius distance bound `‖Z₁ - Z₂‖_F ^ 2 ≤ Z₁.trace ^ 2 + Z₂.trace ^ 2` for any two
real positive semidefinite matrices `Z₁` and `Z₂`. -/
theorem frobenius_sub_sq_le_of_posSemidef {N : ℕ}
    {Z₁ Z₂ : Matrix (Fin N) (Fin N) ℝ} (hZ₁ : Z₁.PosSemidef) (hZ₂ : Z₂.PosSemidef) :
    (open scoped Matrix.Norms.Frobenius in ‖Z₁ - Z₂‖ ^ 2 ≤ Z₁.trace ^ 2 + Z₂.trace ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  have hsymm₁ : Z₁ᵀ = Z₁ := by simpa [Matrix.IsSymm] using hZ₁.isHermitian.eq
  have hsymm₂ : Z₂ᵀ = Z₂ := by simpa [Matrix.IsSymm] using hZ₂.isHermitian.eq
  have htr_nonneg : 0 ≤ (Z₁ * Z₂).trace := hZ₁.trace_mul_nonneg hZ₂
  have hexpand :
      ‖Z₁ - Z₂‖ ^ 2 = ‖Z₁‖ ^ 2 - 2 * (Z₁ * Z₂).trace + ‖Z₂‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul,
      frobenius_norm_sq_eq_trace_transpose_mul, Matrix.transpose_sub, hsymm₁, hsymm₂,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_mul_comm Z₂ Z₁]
    ring
  rw [hexpand]
  linarith [frobenius_norm_sq_le_trace_sq_of_posSemidef hZ₁,
    frobenius_norm_sq_le_trace_sq_of_posSemidef hZ₂]

/-- Pairwise Frobenius separation bound `‖Z₁ - Z₂‖_F ≤ √2` for unit-trace matrices in
`beampatternSpectrahedron R`. -/
theorem frobenius_sub_le_sqrt_two_of_mem_beampatternSpectrahedron {N : ℕ}
    {R Z₁ Z₂ : Matrix (Fin N) (Fin N) ℝ}
    (hZ₁ : Z₁ ∈ beampatternSpectrahedron R) (hZ₂ : Z₂ ∈ beampatternSpectrahedron R)
    (htr : R.trace = 1) :
    (open scoped Matrix.Norms.Frobenius in ‖Z₁ - Z₂‖ ≤ Real.sqrt 2) := by
  open scoped Matrix.Norms.Frobenius in
  have hsq : ‖Z₁ - Z₂‖ ^ 2 ≤ 2 := by
    have h := frobenius_sub_sq_le_of_posSemidef hZ₁.1 hZ₂.1
    rw [trace_eq_of_mem_beampatternSpectrahedron hZ₁,
      trace_eq_of_mem_beampatternSpectrahedron hZ₂, htr] at h
    linarith
  rw [← Real.sqrt_sq (norm_nonneg (Z₁ - Z₂))]
  exact Real.sqrt_le_sqrt hsq

/-- Pairwise Frobenius separation bound `‖CFC.sqrt Z₁ - CFC.sqrt Z₂‖_F ≤ √2` between the
symmetric square-root constellation points of any two unit-trace positive semidefinite matrices
`Z₁` and `Z₂`. -/
theorem frobenius_cfcSqrt_sub_le_sqrt_two {N : ℕ}
    {Z₁ Z₂ : Matrix (Fin N) (Fin N) ℝ} (hZ₁ : Z₁.PosSemidef) (hZ₂ : Z₂.PosSemidef)
    (htr₁ : Z₁.trace = 1) (htr₂ : Z₂.trace = 1) :
    (open scoped Matrix.Norms.Frobenius in ‖CFC.sqrt Z₁ - CFC.sqrt Z₂‖ ≤ Real.sqrt 2) := by
  open scoped Matrix.Norms.Frobenius in
  let S₁ := CFC.sqrt Z₁
  let S₂ := CFC.sqrt Z₂
  have hS₁ : S₁.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Z₁)
  have hS₂ : S₂.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Z₂)
  have hsymm₁ : S₁ᵀ = S₁ := by simpa [Matrix.IsSymm] using hS₁.isHermitian.eq
  have hsymm₂ : S₂ᵀ = S₂ := by simpa [Matrix.IsSymm] using hS₂.isHermitian.eq
  have hmul₁ : S₁ * S₁ = Z₁ := CFC.sqrt_mul_sqrt_self Z₁ hZ₁.nonneg
  have hmul₂ : S₂ * S₂ = Z₂ := CFC.sqrt_mul_sqrt_self Z₂ hZ₂.nonneg
  have htr_nonneg : 0 ≤ (S₁ * S₂).trace := hS₁.trace_mul_nonneg hS₂
  have hsq : ‖S₁ - S₂‖ ^ 2 ≤ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.transpose_sub, hsymm₁, hsymm₂,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_sub, hmul₁, hmul₂, Matrix.trace_mul_comm S₂ S₁, htr₁, htr₂]
    linarith
  rw [← Real.sqrt_sq (norm_nonneg (S₁ - S₂))]
  exact Real.sqrt_le_sqrt hsq

/-- Lipschitz-type Frobenius comparison between two positive semidefinite matrices and their
symmetric square roots: `‖Z₁ - Z₂‖_F ≤ (√Z₁.trace + √Z₂.trace) * ‖CFC.sqrt Z₁ - CFC.sqrt Z₂‖_F`. -/
theorem frobenius_sub_le_mul_frobenius_cfcSqrt_sub {N : ℕ}
    {Z₁ Z₂ : Matrix (Fin N) (Fin N) ℝ} (hZ₁ : Z₁.PosSemidef) (hZ₂ : Z₂.PosSemidef) :
    (open scoped Matrix.Norms.Frobenius in
      ‖Z₁ - Z₂‖ ≤ (Real.sqrt Z₁.trace + Real.sqrt Z₂.trace) * ‖CFC.sqrt Z₁ - CFC.sqrt Z₂‖) := by
  open scoped Matrix.Norms.Frobenius in
  let S₁ := CFC.sqrt Z₁
  let S₂ := CFC.sqrt Z₂
  have hS₁ : S₁.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Z₁)
  have hS₂ : S₂.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Z₂)
  have hsymm₁ : S₁ᵀ = S₁ := by simpa [Matrix.IsSymm] using hS₁.isHermitian.eq
  have hsymm₂ : S₂ᵀ = S₂ := by simpa [Matrix.IsSymm] using hS₂.isHermitian.eq
  have hmul₁ : S₁ * S₁ = Z₁ := CFC.sqrt_mul_sqrt_self Z₁ hZ₁.nonneg
  have hmul₂ : S₂ * S₂ = Z₂ := CFC.sqrt_mul_sqrt_self Z₂ hZ₂.nonneg
  have hnorm₁ : ‖S₁‖ = Real.sqrt Z₁.trace := by
    rw [← Real.sqrt_sq (norm_nonneg S₁), frobenius_norm_sq_eq_trace_transpose_mul, hsymm₁, hmul₁]
  have hnorm₂ : ‖S₂‖ = Real.sqrt Z₂.trace := by
    rw [← Real.sqrt_sq (norm_nonneg S₂), frobenius_norm_sq_eq_trace_transpose_mul, hsymm₂, hmul₂]
  have hdecomp : Z₁ - Z₂ = (S₁ - S₂) * S₁ + S₂ * (S₁ - S₂) := by
    rw [← hmul₁, ← hmul₂, Matrix.sub_mul, Matrix.mul_sub]
    abel
  calc ‖Z₁ - Z₂‖
    _ = ‖(S₁ - S₂) * S₁ + S₂ * (S₁ - S₂)‖ := by rw [hdecomp]
    _ ≤ ‖(S₁ - S₂) * S₁‖ + ‖S₂ * (S₁ - S₂)‖ := norm_add_le _ _
    _ ≤ ‖S₁ - S₂‖ * ‖S₁‖ + ‖S₂‖ * ‖S₁ - S₂‖ :=
        add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
    _ = (Real.sqrt Z₁.trace + Real.sqrt Z₂.trace) * ‖S₁ - S₂‖ := by
        rw [hnorm₁, hnorm₂]
        ring

/-! ### Joint and Sequential MJSAC Optimization Geometry -/

/-- Joint multi-symbol MJSAC objective maximizing the sum of squared Frobenius distances from `R`
and among all pairs `Z i`, `Z j` (`i < j`). -/
noncomputable def mjsacJointObjective {N K : ℕ} (R : Matrix (Fin N) (Fin N) ℝ)
    (Z : Fin K → Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  open scoped Matrix.Norms.Frobenius in
  (∑ i : Fin K, ‖R - Z i‖ ^ 2) +
    ∑ i : Fin K, ∑ j : Fin K, if i < j then ‖Z i - Z j‖ ^ 2 else 0

theorem mjsacJointObjective_def {N K : ℕ} (R : Matrix (Fin N) (Fin N) ℝ)
    (Z : Fin K → Matrix (Fin N) (Fin N) ℝ) :
    mjsacJointObjective R Z =
      open scoped Matrix.Norms.Frobenius in
      (∑ i : Fin K, ‖R - Z i‖ ^ 2) +
        ∑ i : Fin K, ∑ j : Fin K, if i < j then ‖Z i - Z j‖ ^ 2 else 0 :=
  rfl

/-- Existence of a global maximizer for the joint MJSAC optimization problem over the `K`-fold
product of `beampatternSpectrahedron R` whenever `R` is positive semidefinite. -/
theorem exists_isMaxOn_mjsacJointObjective {N K : ℕ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : R.PosSemidef) :
    ∃ Z : Fin K → Matrix (Fin N) (Fin N) ℝ,
      (∀ i, Z i ∈ beampatternSpectrahedron R) ∧
        IsMaxOn (mjsacJointObjective R) {W | ∀ i, W i ∈ beampatternSpectrahedron R} Z := by
  open scoped Matrix.Norms.Frobenius in
  let S : Set (Fin K → Matrix (Fin N) (Fin N) ℝ) :=
    {W | ∀ i, W i ∈ beampatternSpectrahedron R}
  have hS_eq : S = Set.univ.pi fun _ : Fin K ↦ beampatternSpectrahedron R := by
    ext W
    simp [S]
  have hS_compact : IsCompact S := by
    rw [hS_eq]
    exact isCompact_univ_pi fun _ ↦ isCompact_beampatternSpectrahedron R
  have hS_ne : S.Nonempty := ⟨fun _ ↦ R, fun _ ↦ self_mem_beampatternSpectrahedron hR⟩
  have hcont : Continuous (mjsacJointObjective (K := K) R) := by
    have heq : mjsacJointObjective (K := K) R = fun W : Fin K → Matrix (Fin N) (Fin N) ℝ ↦
        (∑ i : Fin K, ‖R - W i‖ ^ 2) +
          ∑ i : Fin K, ∑ j : Fin K, (if i < j then (1 : ℝ) else 0) * ‖W i - W j‖ ^ 2 := by
      ext W
      rw [mjsacJointObjective_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [heq]
    fun_prop
  exact hS_compact.exists_isMaxOn hS_ne hcont.continuousOn

/-- Sequential `k`-th MJSAC subproblem objective maximizing the sum of squared Frobenius distances
from `R` and from the previously chosen matrices `prev : Fin (k - 1) → Matrix (Fin N) (Fin N) ℝ`. -/
noncomputable def mjsacSeqObjective {N k : ℕ} (R : Matrix (Fin N) (Fin N) ℝ)
    (prev : Fin (k - 1) → Matrix (Fin N) (Fin N) ℝ) (Z : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  open scoped Matrix.Norms.Frobenius in
  ‖R - Z‖ ^ 2 + ∑ i : Fin (k - 1), ‖prev i - Z‖ ^ 2

theorem mjsacSeqObjective_def {N k : ℕ} (R : Matrix (Fin N) (Fin N) ℝ)
    (prev : Fin (k - 1) → Matrix (Fin N) (Fin N) ℝ) (Z : Matrix (Fin N) (Fin N) ℝ) :
    mjsacSeqObjective R prev Z =
      open scoped Matrix.Norms.Frobenius in
      ‖R - Z‖ ^ 2 + ∑ i : Fin (k - 1), ‖prev i - Z‖ ^ 2 :=
  rfl

/-- Normalized quadratic expansion of the sequential `k`-th MJSAC subproblem objective obtained by
dropping constant norm terms and scaling by `1 / k`. -/
noncomputable def mjsacSeqExpandedObjective {N : ℕ} (k : ℕ) (R : Matrix (Fin N) (Fin N) ℝ)
    (prev : Fin (k - 1) → Matrix (Fin N) (Fin N) ℝ) (Z : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (∑ p : Fin N, ∑ q : Fin N, Z p q ^ 2) -
    (2 / (k : ℝ)) * ∑ p : Fin N, ∑ q : Fin N, (R p q + ∑ i : Fin (k - 1), prev i p q) * Z p q

theorem mjsacSeqExpandedObjective_def {N : ℕ} (k : ℕ) (R : Matrix (Fin N) (Fin N) ℝ)
    (prev : Fin (k - 1) → Matrix (Fin N) (Fin N) ℝ) (Z : Matrix (Fin N) (Fin N) ℝ) :
    mjsacSeqExpandedObjective k R prev Z =
      (∑ p : Fin N, ∑ q : Fin N, Z p q ^ 2) -
        (2 / (k : ℝ)) *
          ∑ p : Fin N, ∑ q : Fin N, (R p q + ∑ i : Fin (k - 1), prev i p q) * Z p q :=
  rfl

private lemma frobenius_norm_sq_eq_sum_sq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖A‖ ^ 2) = ∑ p : Fin N, ∑ q : Fin N, A p q ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-- Exact algebraic equivalence between `mjsacSeqObjective` and `mjsacSeqExpandedObjective` up to
positive scaling by `k` and additive constant Frobenius norm terms. -/
theorem mjsacSeqObjective_eq_expanded {N k : ℕ} (hk : k ≥ 1)
    (R : Matrix (Fin N) (Fin N) ℝ) (prev : Fin (k - 1) → Matrix (Fin N) (Fin N) ℝ)
    (Z : Matrix (Fin N) (Fin N) ℝ) :
    mjsacSeqObjective R prev Z =
      (k : ℝ) * mjsacSeqExpandedObjective k R prev Z +
        ((open scoped Matrix.Norms.Frobenius in ‖R‖ ^ 2) +
          ∑ i : Fin (k - 1), (open scoped Matrix.Norms.Frobenius in ‖prev i‖ ^ 2)) := by
  open scoped Matrix.Norms.Frobenius in
  have hprev_sub : ∀ i : Fin (k - 1),
      ‖prev i - Z‖ ^ 2 = ∑ p : Fin N, ∑ q : Fin N, (prev i p q - Z p q) ^ 2 :=
    fun i ↦ frobenius_norm_sq_eq_sum_sq (prev i - Z)
  have hprev_norm : ∀ i : Fin (k - 1),
      ‖prev i‖ ^ 2 = ∑ p : Fin N, ∑ q : Fin N, prev i p q ^ 2 :=
    fun i ↦ frobenius_norm_sq_eq_sum_sq (prev i)
  rw [mjsacSeqObjective_def, mjsacSeqExpandedObjective_def, frobenius_norm_sq_eq_sum_sq (R - Z),
    frobenius_norm_sq_eq_sum_sq R]
  simp_rw [hprev_sub, hprev_norm, Matrix.sub_apply]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_card : (1 : ℝ) + ((k - 1 : ℕ) : ℝ) = (k : ℝ) := by
    have hnat : 1 + (k - 1) = k := by omega
    exact_mod_cast hnat
  have hsub_expand : ∀ A : Matrix (Fin N) (Fin N) ℝ,
      (∑ p : Fin N, ∑ q : Fin N, (A p q - Z p q) ^ 2) =
        (∑ p : Fin N, ∑ q : Fin N, A p q ^ 2) -
          2 * (∑ p : Fin N, ∑ q : Fin N, A p q * Z p q) +
          (∑ p : Fin N, ∑ q : Fin N, Z p q ^ 2) := by
    intro A
    have hpt : ∀ p q : Fin N, (A p q - Z p q) ^ 2 = A p q ^ 2 - 2 * (A p q * Z p q) + Z p q ^ 2 :=
      fun p q ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hprev_exp : ∀ i : Fin (k - 1),
      (∑ p : Fin N, ∑ q : Fin N, (prev i p q - Z p q) ^ 2) =
        (∑ p : Fin N, ∑ q : Fin N, prev i p q ^ 2) -
          2 * (∑ p : Fin N, ∑ q : Fin N, prev i p q * Z p q) +
          (∑ p : Fin N, ∑ q : Fin N, Z p q ^ 2) :=
    fun i ↦ hsub_expand (prev i)
  rw [hsub_expand R]
  simp_rw [hprev_exp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hcross :
      (∑ p : Fin N, ∑ q : Fin N, (R p q + ∑ i : Fin (k - 1), prev i p q) * Z p q) =
        (∑ p : Fin N, ∑ q : Fin N, R p q * Z p q) +
          ∑ i : Fin (k - 1), ∑ p : Fin N, ∑ q : Fin N, prev i p q * Z p q := by
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    rw [@Finset.sum_comm _ _ _ _
      (Finset.univ : Finset (Fin (k - 1))) (Finset.univ : Finset (Fin N))]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
  rw [hcross]
  have hcancel : (k : ℝ) * (2 / (k : ℝ)) = 2 := mul_div_cancel₀ 2 hk_ne
  calc
    ((∑ p : Fin N, ∑ q : Fin N, R p q ^ 2) - 2 * (∑ p : Fin N, ∑ q : Fin N, R p q * Z p q) +
        (∑ p : Fin N, ∑ q : Fin N, Z p q ^ 2)) +
      ((∑ i : Fin (k - 1), ∑ p : Fin N, ∑ q : Fin N, prev i p q ^ 2) -
        2 * (∑ i : Fin (k - 1), ∑ p : Fin N, ∑ q : Fin N, prev i p q * Z p q) +
        ((k - 1 : ℕ) : ℝ) * (∑ p : Fin N, ∑ q : Fin N, Z p q ^ 2))
    _ = ((1 : ℝ) + ((k - 1 : ℕ) : ℝ)) * (∑ p : Fin N, ∑ q : Fin N, Z p q ^ 2) -
        ((k : ℝ) * (2 / (k : ℝ))) *
          ((∑ p : Fin N, ∑ q : Fin N, R p q * Z p q) +
            ∑ i : Fin (k - 1), ∑ p : Fin N, ∑ q : Fin N, prev i p q * Z p q) +
        ((∑ p : Fin N, ∑ q : Fin N, R p q ^ 2) +
          ∑ i : Fin (k - 1), ∑ p : Fin N, ∑ q : Fin N, prev i p q ^ 2) := by
        rw [hcancel]
        ring
    _ = (k : ℝ) *
          ((∑ p : Fin N, ∑ q : Fin N, Z p q ^ 2) -
            (2 / (k : ℝ)) *
              ((∑ p : Fin N, ∑ q : Fin N, R p q * Z p q) +
                ∑ i : Fin (k - 1), ∑ p : Fin N, ∑ q : Fin N, prev i p q * Z p q)) +
        ((∑ p : Fin N, ∑ q : Fin N, R p q ^ 2) +
          ∑ i : Fin (k - 1), ∑ p : Fin N, ∑ q : Fin N, prev i p q ^ 2) := by
        rw [hk_card]
        ring

/-- Maximizing `mjsacSeqObjective R prev` over `beampatternSpectrahedron R` is equivalent to
maximizing `mjsacSeqExpandedObjective k R prev` over `beampatternSpectrahedron R`. -/
theorem isMaxOn_mjsacSeqObjective_iff {N k : ℕ} (hk : k ≥ 1)
    (R : Matrix (Fin N) (Fin N) ℝ) (prev : Fin (k - 1) → Matrix (Fin N) (Fin N) ℝ)
    (Z : Matrix (Fin N) (Fin N) ℝ) :
    IsMaxOn (mjsacSeqObjective R prev) (beampatternSpectrahedron R) Z ↔
      IsMaxOn (mjsacSeqExpandedObjective k R prev) (beampatternSpectrahedron R) Z := by
  open scoped Matrix.Norms.Frobenius in
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun h W hW ↦ ?_, fun h W hW ↦ ?_⟩
  · have hle : mjsacSeqObjective R prev W ≤ mjsacSeqObjective R prev Z := h hW
    rw [mjsacSeqObjective_eq_expanded hk R prev W, mjsacSeqObjective_eq_expanded hk R prev Z,
      add_le_add_iff_right, mul_le_mul_iff_right₀ hk_pos] at hle
    exact hle
  · have hle : mjsacSeqExpandedObjective k R prev W ≤ mjsacSeqExpandedObjective k R prev Z := h hW
    change mjsacSeqObjective R prev W ≤ mjsacSeqObjective R prev Z
    rw [mjsacSeqObjective_eq_expanded hk R prev W, mjsacSeqObjective_eq_expanded hk R prev Z,
      add_le_add_iff_right, mul_le_mul_iff_right₀ hk_pos]
    exact hle

/-- Existence of a global maximizer for the sequential `k`-th MJSAC subproblem over
`beampatternSpectrahedron R` whenever `R` is positive semidefinite. -/
theorem exists_isMaxOn_mjsacSeqObjective {N k : ℕ} {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : R.PosSemidef) (prev : Fin (k - 1) → Matrix (Fin N) (Fin N) ℝ) :
    ∃ Z ∈ beampatternSpectrahedron R,
      IsMaxOn (mjsacSeqObjective R prev) (beampatternSpectrahedron R) Z := by
  open scoped Matrix.Norms.Frobenius in
  have hcont : Continuous (mjsacSeqObjective R prev) := by
    rw [funext (mjsacSeqObjective_def R prev)]
    fun_prop
  exact (isCompact_beampatternSpectrahedron R).exists_isMaxOn
    ⟨R, self_mem_beampatternSpectrahedron hR⟩ hcont.continuousOn

private lemma frobenius_norm_sq_sub_convex_comb {N : ℕ}
    (A X Y : Matrix (Fin N) (Fin N) ℝ) {a b : ℝ} (hab : a + b = 1) :
    (open scoped Matrix.Norms.Frobenius in
      a * ‖A - X‖ ^ 2 + b * ‖A - Y‖ ^ 2 - ‖A - (a • X + b • Y)‖ ^ 2 =
        a * b * ‖Y - X‖ ^ 2) := by
  rw [frobenius_norm_sq_eq_sum_sq (A - X), frobenius_norm_sq_eq_sum_sq (A - Y),
    frobenius_norm_sq_eq_sum_sq (A - (a • X + b • Y)), frobenius_norm_sq_eq_sum_sq (Y - X)]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  ring

/-- For `k ≥ 1`, `mjsacSeqObjective R prev` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_mjsacSeqObjective {N k : ℕ} (hk : k ≥ 1)
    (R : Matrix (Fin N) (Fin N) ℝ) (prev : Fin (k - 1) → Matrix (Fin N) (Fin N) ℝ) :
    StrictConvexOn ℝ Set.univ (mjsacSeqObjective R prev) := by
  open scoped Matrix.Norms.Frobenius in
  refine ⟨convex_univ, fun X _ Y _ hXY a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hexpand :
      a * mjsacSeqObjective R prev X + b * mjsacSeqObjective R prev Y -
          mjsacSeqObjective R prev (a • X + b • Y) =
        (k : ℝ) * (a * b * ‖Y - X‖ ^ 2) := by
    simp_rw [mjsacSeqObjective_def]
    have hR := frobenius_norm_sq_sub_convex_comb R X Y hab
    have hprev : ∀ i : Fin (k - 1),
        a * ‖prev i - X‖ ^ 2 + b * ‖prev i - Y‖ ^ 2 -
            ‖prev i - (a • X + b • Y)‖ ^ 2 =
          a * b * ‖Y - X‖ ^ 2 :=
      fun i ↦ frobenius_norm_sq_sub_convex_comb (prev i) X Y hab
    have hk_card : (1 : ℝ) + ((k - 1 : ℕ) : ℝ) = (k : ℝ) := by
      have hnat : 1 + (k - 1) = k := by omega
      exact_mod_cast hnat
    calc
      a * (‖R - X‖ ^ 2 + ∑ i : Fin (k - 1), ‖prev i - X‖ ^ 2) +
          b * (‖R - Y‖ ^ 2 + ∑ i : Fin (k - 1), ‖prev i - Y‖ ^ 2) -
          (‖R - (a • X + b • Y)‖ ^ 2 +
            ∑ i : Fin (k - 1), ‖prev i - (a • X + b • Y)‖ ^ 2)
      _ = (a * ‖R - X‖ ^ 2 + b * ‖R - Y‖ ^ 2 - ‖R - (a • X + b • Y)‖ ^ 2) +
          ∑ i : Fin (k - 1),
            (a * ‖prev i - X‖ ^ 2 + b * ‖prev i - Y‖ ^ 2 -
              ‖prev i - (a • X + b • Y)‖ ^ 2) := by
          simp_rw [mul_add, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          ring
      _ = a * b * ‖Y - X‖ ^ 2 + ∑ _i : Fin (k - 1), a * b * ‖Y - X‖ ^ 2 := by
          rw [hR]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ hprev i
      _ = ((1 : ℝ) + ((k - 1 : ℕ) : ℝ)) * (a * b * ‖Y - X‖ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ = (k : ℝ) * (a * b * ‖Y - X‖ ^ 2) := by rw [hk_card]
  have hnorm_pos : 0 < ‖Y - X‖ ^ 2 := by
    have hne : Y - X ≠ 0 := sub_ne_zero.mpr (Ne.symm hXY)
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff_pos :
      0 < a * mjsacSeqObjective R prev X + b * mjsacSeqObjective R prev Y -
        mjsacSeqObjective R prev (a • X + b • Y) := by
    rw [hexpand]
    positivity
  linarith

/-- Every maximizer of the sequential `k`-th MJSAC subproblem (`k ≥ 1`) over
`beampatternSpectrahedron R` is an extreme point of `beampatternSpectrahedron R`. -/
theorem mem_extremePoints_of_isMaxOn_mjsacSeqObjective {N k : ℕ} (hk : k ≥ 1)
    {R Z : Matrix (Fin N) (Fin N) ℝ} (prev : Fin (k - 1) → Matrix (Fin N) (Fin N) ℝ)
    (hZ : Z ∈ beampatternSpectrahedron R)
    (hmax : IsMaxOn (mjsacSeqObjective R prev) (beampatternSpectrahedron R) Z) :
    Z ∈ (beampatternSpectrahedron R).extremePoints ℝ := by
  refine mem_extremePoints.mpr ⟨hZ, fun X hX Y hY ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  have hXY : X = Y := by
    by_contra hne
    have hstrict :=
      (strictConvexOn_mjsacSeqObjective hk R prev).2 (Set.mem_univ X) (Set.mem_univ Y)
        hne ha hb hab
    simp only [smul_eq_mul] at hstrict
    have hleX : mjsacSeqObjective R prev X ≤ mjsacSeqObjective R prev Z := hmax hX
    have hleY : mjsacSeqObjective R prev Y ≤ mjsacSeqObjective R prev Z := hmax hY
    have hle :
        a * mjsacSeqObjective R prev X + b * mjsacSeqObjective R prev Y ≤
          mjsacSeqObjective R prev Z := by
      calc a * mjsacSeqObjective R prev X + b * mjsacSeqObjective R prev Y
        _ ≤ a * mjsacSeqObjective R prev Z + b * mjsacSeqObjective R prev Z :=
            add_le_add (mul_le_mul_of_nonneg_left hleX ha.le)
              (mul_le_mul_of_nonneg_left hleY hb.le)
        _ = (a + b) * mjsacSeqObjective R prev Z := by ring
        _ = mjsacSeqObjective R prev Z := by rw [hab, one_mul]
    rw [hcomb] at hstrict
    linarith
  subst hXY
  have hXZ : X = Z := by
    calc X = (a + b) • X := by rw [hab, one_smul]
      _ = a • X + b • X := add_smul a b X
      _ = Z := hcomb
  exact ⟨hXZ, hXZ⟩

/-- For `N ≥ 1` and `k ≥ 1`, every maximizer of the sequential `k`-th MJSAC subproblem over
`beampatternSpectrahedron R` lies on the topological frontier of `beampatternSpectrahedron R`. -/
theorem mem_frontier_of_isMaxOn_mjsacSeqObjective {N k : ℕ} (hN : N ≥ 1) (hk : k ≥ 1)
    {R Z : Matrix (Fin N) (Fin N) ℝ} (prev : Fin (k - 1) → Matrix (Fin N) (Fin N) ℝ)
    (hZ : Z ∈ beampatternSpectrahedron R)
    (hmax : IsMaxOn (mjsacSeqObjective R prev) (beampatternSpectrahedron R) Z) :
    Z ∈ frontier (beampatternSpectrahedron R) := by
  open scoped Matrix.Norms.Frobenius in
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact Set.extremePoints_subset_frontier (beampatternSpectrahedron R)
    (mem_extremePoints_of_isMaxOn_mjsacSeqObjective hk prev hZ hmax)

/-! ### Non-Vacuity Benchmark Witness on `Fin 3` -/

/-- Non-vacuity benchmark witness: for the `3 × 3` unit-trace omnidirectional covariance matrix
`R = (1 / 3 : ℝ) • 1`, `beampatternSpectrahedron R` contains a distinct positive semidefinite
matrix `Z ≠ R` generating the identical unit omnidirectional beampattern and satisfying the
Frobenius separation bound `0 < ‖Z - R‖_F ≤ √2`. -/
theorem exists_distinct_mem_beampatternSpectrahedron_fin_three :
    let R : Matrix (Fin 3) (Fin 3) ℝ := (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    ∃ Z ∈ beampatternSpectrahedron R,
      Z ≠ R ∧ R.trace = 1 ∧ (∀ θ : ℝ, beampattern Z θ = 1) ∧
        (open scoped Matrix.Norms.Frobenius in 0 < ‖Z - R‖ ∧ ‖Z - R‖ ≤ Real.sqrt 2) := by
  intro R
  let Z : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1 / 3, 1 / 6, 0], ![1 / 6, 1 / 3, -1 / 6], ![0, -1 / 6, 1 / 3]]
  have hZ_symm : Z.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z]
  have hZ_psd : Z.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hZ_symm) fun x ↦ ?_
    have hq :
        star x ⬝ᵥ Z.mulVec x =
          (1 / 6 : ℝ) * x 0 ^ 2 + (1 / 6 : ℝ) * (x 0 + x 1) ^ 2 +
            (1 / 6 : ℝ) * (x 1 - x 2) ^ 2 + (1 / 6 : ℝ) * x 2 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Z, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      ring
    rw [hq]
    positivity
  have hdiag : ∀ p : Fin 3, Z p p = R p p := by
    intro p
    fin_cases p <;> simp [Z, R]
  have hsub : ∀ m : Fin 3, (subdiagMatrix 3 m * Z).trace = (subdiagMatrix 3 m * R).trace := by
    intro m
    rw [trace_subdiagMatrix_mul, trace_subdiagMatrix_mul]
    fin_cases m <;> simp [Z, R, Fin.sum_univ_three, Fin.sum_univ_two] <;> norm_num
  have hZ_mem : Z ∈ beampatternSpectrahedron R := ⟨hZ_psd, hdiag, hsub⟩
  have hZR_ne : Z ≠ R := by
    intro h
    have h01 : Z 0 1 = R 0 1 := congrFun (congrFun h 0) 1
    simp [Z, R] at h01
  have hR_tr : R.trace = 1 := by
    simp [R, Matrix.trace]
  have hR_symm : R.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R]
  have hbp : ∀ θ : ℝ, beampattern Z θ = 1 := by
    intro θ
    rw [beampattern_eq_of_mem_beampatternSpectrahedron hR_symm hZ_mem θ]
    simpa [R] using beampattern_omni_eq_one 3 θ
  refine ⟨Z, hZ_mem, hZR_ne, hR_tr, hbp, ?_⟩
  open scoped Matrix.Norms.Frobenius in
  exact ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hZR_ne),
    frobenius_sub_le_sqrt_two_of_mem_beampatternSpectrahedron
      hZ_mem (self_mem_beampatternSpectrahedron (by
        have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef := Matrix.PosSemidef.one
        exact h1.smul (by norm_num))) hR_tr⟩

end Papers.arxiv_2606_11351
