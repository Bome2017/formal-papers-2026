module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kalmanovich, Gabriel Nivasch,
   "All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$", arXiv:2610.38864 (v1),
   https://arxiv.org/abs/2610.38864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AllEven.Defs
public import PaperLib.Geometry.Euclidean.AllEven.Basic
public import PaperLib.Geometry.Euclidean.AllEven.Obstructions
public import Papers.arxiv_2610_38864.AllowableSequences.Table2
public import Papers.arxiv_2610_38864.AllowableSequences.SweepAction

/-!
# Geometric Realizations and Extraction of Planar Half-Turn Sequences

Formalization of the geometric half-turn sweep extraction from Appendix A of Kalmanovich and
Nivasch (*All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$*, `arXiv:2610.38864v1`,
`AE_paper_v4.tex`, lines 1154–1222):

* **Geometric realizations (`permAtSeqStep`, `IsGeometricRealization`, `RealizesFlipSeqOnSet`)**:
  connecting a flip-vector sequence to critical-angle block reversals of a planar point tuple,
  together with parallel-secant and distinct-step non-parallelism extraction lemmas.
* **Geometric extraction (`exists_valid_halfTurnSeq_of_not_singlyDetermines`)**: every finite
  planar point set of size $n \ge 2$ without singly-determined directions admits a rotated copy
  realizing a valid non-single-pair flip-vector sequence.
-/

public section

namespace Papers.arxiv_2610_38864

open EuclideanGeometry

/-! ### Geometric Realization of Flip-Vector Sequences -/

section GeometricRealization

/-- The permutation of `{0, …, n - 1}` obtained after applying the first `s` flip vectors of
`seq` to `initialPermList n`. -/
def permAtSeqStep (n : ℕ) (seq : FlipSeq) (s : ℕ) : List ℕ :=
  applyFlipSeq (initialPermList n) (seq.take s)

/-- Definitional unfolding of `permAtSeqStep`. -/
theorem permAtSeqStep_def (n : ℕ) (seq : FlipSeq) (s : ℕ) :
    permAtSeqStep n seq s = applyFlipSeq (initialPermList n) (seq.take s) := by
  rfl

/-- A planar point tuple `pts : Fin n → ℝ²` geometrically realizes a flip-vector sequence `seq` if
its $x$-coordinates are strictly increasing and there exist critical angles
$0 < \alpha_0 < \cdots < \alpha_{m-1} < \pi$ containing every secant critical angle such that at
each step $s$, two indices $i < j$ in the current permutation $\sigma_s$ share the same rotated
$x$-coordinate at $\alpha_s$ if and only if they belong to a common block of `seq[s]!`, in which
case their rotated $y$-coordinates at $\alpha_s$ are strictly increasing. -/
def IsGeometricRealization (n : ℕ) (seq : FlipSeq)
    (pts : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  StrictMono (fun i : Fin n ↦ (pts i) 0) ∧
    ∃ α : Fin seq.length → ℝ,
      (∀ s : Fin seq.length, 0 < α s) ∧
      (∀ s : Fin seq.length, α s < Real.pi) ∧
      StrictMono α ∧
      (∀ i j : Fin n, i ≠ j → critAngle (pts j - pts i) ∈ Set.range α) ∧
      ∀ (s : Fin seq.length) (i j : ℕ) (_hij : i < j) (hj : j < n),
        let perm := permAtSeqStep n seq s.1
        let ai : Fin n := ⟨perm[i]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩
        let bj : Fin n := ⟨perm[j]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩
        (rotX (α s) (pts ai) = rotX (α s) (pts bj) ↔
          ∃ lr ∈ seq[s.1]!, lr.1 ≤ i ∧ j ≤ lr.2) ∧
        ((∃ lr ∈ seq[s.1]!, lr.1 ≤ i ∧ j ≤ lr.2) →
          rotY (α s) (pts ai) < rotY (α s) (pts bj))

/-- A finite planar point set `P` realizes `seq` if some $x$-sorted enumeration of `P` is a
geometric realization of `seq`. -/
def RealizesFlipSeqOnSet (P : Finset (EuclideanSpace ℝ (Fin 2))) (n : ℕ) (seq : FlipSeq) : Prop :=
  ∃ pts : Fin n → EuclideanSpace ℝ (Fin 2),
    IsGeometricRealization n seq pts ∧ Finset.univ.image pts = P

/-- Definitional characterization of `IsGeometricRealization`. -/
theorem isGeometricRealization_iff (n : ℕ) (seq : FlipSeq)
    (pts : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsGeometricRealization n seq pts ↔
      StrictMono (fun i : Fin n ↦ (pts i) 0) ∧
      ∃ α : Fin seq.length → ℝ,
        (∀ s : Fin seq.length, 0 < α s) ∧
        (∀ s : Fin seq.length, α s < Real.pi) ∧
        StrictMono α ∧
        (∀ i j : Fin n, i ≠ j → critAngle (pts j - pts i) ∈ Set.range α) ∧
        ∀ (s : Fin seq.length) (i j : ℕ) (_hij : i < j) (hj : j < n),
          let perm := permAtSeqStep n seq s.1
          let ai : Fin n := ⟨perm[i]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩
          let bj : Fin n := ⟨perm[j]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩
          (rotX (α s) (pts ai) = rotX (α s) (pts bj) ↔
            ∃ lr ∈ seq[s.1]!, lr.1 ≤ i ∧ j ≤ lr.2) ∧
          ((∃ lr ∈ seq[s.1]!, lr.1 ≤ i ∧ j ≤ lr.2) →
            rotY (α s) (pts ai) < rotY (α s) (pts bj)) :=
  Iff.rfl

/-- Definitional characterization of `RealizesFlipSeqOnSet`. -/
@[simp] theorem realizesFlipSeqOnSet_iff (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (n : ℕ) (seq : FlipSeq) :
    RealizesFlipSeqOnSet P n seq ↔
      ∃ pts : Fin n → EuclideanSpace ℝ (Fin 2),
        IsGeometricRealization n seq pts ∧ Finset.univ.image pts = P :=
  Iff.rfl

/-- Any geometric realization `pts` is injective. -/
theorem IsGeometricRealization.injective {n : ℕ} {seq : FlipSeq}
    {pts : Fin n → EuclideanSpace ℝ (Fin 2)} (hreal : IsGeometricRealization n seq pts) :
    Function.Injective pts :=
  fun _ _ h ↦ hreal.1.injective (congrArg (fun p ↦ p 0) h)

/-- Every `RealizesFlipSeqOnSet P n seq` implies `P.card = n`. -/
theorem RealizesFlipSeqOnSet.card_eq {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    {seq : FlipSeq} (hreal : RealizesFlipSeqOnSet P n seq) :
    P.card = n := by
  rcases hreal with ⟨pts, hpts, rfl⟩
  rw [Finset.card_image_of_injective _ hpts.injective, Finset.card_univ, Fintype.card_fin]

/-- Any two pairs of distinct indices lying in blocks of the same flip vector `seq[s]!` determine
parallel secant vectors in `pts`. -/
theorem IsGeometricRealization.areParallelVec_of_blocks {n : ℕ} {seq : FlipSeq}
    {pts : Fin n → EuclideanSpace ℝ (Fin 2)} (hreal : IsGeometricRealization n seq pts)
    (s : Fin seq.length) {lr₁ lr₂ : BlockInterval}
    (hlr₁ : lr₁ ∈ seq[s.1]!) (hlr₂ : lr₂ ∈ seq[s.1]!)
    {i₁ j₁ i₂ j₂ : ℕ} (hi₁ : lr₁.1 ≤ i₁) (hj₁ : j₁ ≤ lr₁.2) (hij₁ : i₁ < j₁) (hn₁ : j₁ < n)
    (hi₂ : lr₂.1 ≤ i₂) (hj₂ : j₂ ≤ lr₂.2) (hij₂ : i₂ < j₂) (hn₂ : j₂ < n)
    (hne₁ : (⟨(permAtSeqStep n seq s.1)[i₁]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₁)⟩ : Fin n) ≠
      ⟨(permAtSeqStep n seq s.1)[j₁]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₁)⟩)
    (hne₂ : (⟨(permAtSeqStep n seq s.1)[i₂]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₂)⟩ : Fin n) ≠
      ⟨(permAtSeqStep n seq s.1)[j₂]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₂)⟩) :
    AreParallelVec
      (pts ⟨(permAtSeqStep n seq s.1)[j₁]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₁)⟩ -
        pts ⟨(permAtSeqStep n seq s.1)[i₁]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₁)⟩)
      (pts ⟨(permAtSeqStep n seq s.1)[j₂]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₂)⟩ -
        pts ⟨(permAtSeqStep n seq s.1)[i₂]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₂)⟩) := by
  have hinj := IsGeometricRealization.injective hreal
  rcases hreal with ⟨_, α, hα_pos, hα_lt_pi, _, _, hstep⟩
  have h1 : rotX (α s)
      (pts ⟨(permAtSeqStep n seq s.1)[j₁]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₁)⟩ -
        pts ⟨(permAtSeqStep n seq s.1)[i₁]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₁)⟩) = 0 := by
    rw [rotX_sub, sub_eq_zero,
      ((hstep s i₁ j₁ hij₁ hn₁).1.mpr ⟨lr₁, hlr₁, hi₁, hj₁⟩).symm]
  have h2 : rotX (α s)
      (pts ⟨(permAtSeqStep n seq s.1)[j₂]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₂)⟩ -
        pts ⟨(permAtSeqStep n seq s.1)[i₂]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₂)⟩) = 0 := by
    rw [rotX_sub, sub_eq_zero,
      ((hstep s i₂ j₂ hij₂ hn₂).1.mpr ⟨lr₂, hlr₂, hi₂, hj₂⟩).symm]
  have hp1 : pts ⟨(permAtSeqStep n seq s.1)[j₁]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₁)⟩ -
      pts ⟨(permAtSeqStep n seq s.1)[i₁]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₁)⟩ ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hne₁.symm (hinj h)
  have hp2 : pts ⟨(permAtSeqStep n seq s.1)[j₂]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₂)⟩ -
      pts ⟨(permAtSeqStep n seq s.1)[i₂]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₂)⟩ ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hne₂.symm (hinj h)
  rw [← critAngle_eq_iff_areParallelVec hp1 hp2,
    ← (rotX_eq_zero_iff_eq_critAngle hp1 (le_of_lt (hα_pos s)) (hα_lt_pi s)).mp h1,
    ← (rotX_eq_zero_iff_eq_critAngle hp2 (le_of_lt (hα_pos s)) (hα_lt_pi s)).mp h2]

/-- Two pairs of distinct indices lying in blocks at strictly distinct steps `s₁ ≠ s₂` cannot
determine parallel secant vectors in `pts`. -/
theorem IsGeometricRealization.not_areParallelVec_of_ne_step {n : ℕ} {seq : FlipSeq}
    {pts : Fin n → EuclideanSpace ℝ (Fin 2)} (hreal : IsGeometricRealization n seq pts)
    {s₁ s₂ : Fin seq.length} (hs : s₁ ≠ s₂)
    {lr₁ : BlockInterval} (hlr₁ : lr₁ ∈ seq[s₁.1]!)
    {lr₂ : BlockInterval} (hlr₂ : lr₂ ∈ seq[s₂.1]!)
    {i₁ j₁ i₂ j₂ : ℕ} (hi₁ : lr₁.1 ≤ i₁) (hj₁ : j₁ ≤ lr₁.2) (hij₁ : i₁ < j₁) (hn₁ : j₁ < n)
    (hi₂ : lr₂.1 ≤ i₂) (hj₂ : j₂ ≤ lr₂.2) (hij₂ : i₂ < j₂) (hn₂ : j₂ < n)
    (hne₁ : (⟨(permAtSeqStep n seq s₁.1)[i₁]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₁)⟩ : Fin n) ≠
      ⟨(permAtSeqStep n seq s₁.1)[j₁]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₁)⟩)
    (hne₂ : (⟨(permAtSeqStep n seq s₂.1)[i₂]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₂)⟩ : Fin n) ≠
      ⟨(permAtSeqStep n seq s₂.1)[j₂]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₂)⟩) :
    ¬ AreParallelVec
      (pts ⟨(permAtSeqStep n seq s₁.1)[j₁]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₁)⟩ -
        pts ⟨(permAtSeqStep n seq s₁.1)[i₁]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₁)⟩)
      (pts ⟨(permAtSeqStep n seq s₂.1)[j₂]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₂)⟩ -
        pts ⟨(permAtSeqStep n seq s₂.1)[i₂]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₂)⟩) := by
  have hinj := IsGeometricRealization.injective hreal
  rcases hreal with ⟨_, α, hα_pos, hα_lt_pi, hα_mono, _, hstep⟩
  have h1 : rotX (α s₁)
      (pts ⟨(permAtSeqStep n seq s₁.1)[j₁]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₁)⟩ -
        pts ⟨(permAtSeqStep n seq s₁.1)[i₁]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₁)⟩) = 0 := by
    rw [rotX_sub, sub_eq_zero,
      ((hstep s₁ i₁ j₁ hij₁ hn₁).1.mpr ⟨lr₁, hlr₁, hi₁, hj₁⟩).symm]
  have h2 : rotX (α s₂)
      (pts ⟨(permAtSeqStep n seq s₂.1)[j₂]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₂)⟩ -
        pts ⟨(permAtSeqStep n seq s₂.1)[i₂]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₂)⟩) = 0 := by
    rw [rotX_sub, sub_eq_zero,
      ((hstep s₂ i₂ j₂ hij₂ hn₂).1.mpr ⟨lr₂, hlr₂, hi₂, hj₂⟩).symm]
  have hp1 : pts ⟨(permAtSeqStep n seq s₁.1)[j₁]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₁)⟩ -
      pts ⟨(permAtSeqStep n seq s₁.1)[i₁]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₁)⟩ ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hne₁.symm (hinj h)
  have hp2 : pts ⟨(permAtSeqStep n seq s₂.1)[j₂]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₂)⟩ -
      pts ⟨(permAtSeqStep n seq s₂.1)[i₂]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn₂)⟩ ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hne₂.symm (hinj h)
  rw [← critAngle_eq_iff_areParallelVec hp1 hp2,
    ← (rotX_eq_zero_iff_eq_critAngle hp1 (le_of_lt (hα_pos s₁)) (hα_lt_pi s₁)).mp h1,
    ← (rotX_eq_zero_iff_eq_critAngle hp2 (le_of_lt (hα_pos s₂)) (hα_lt_pi s₂)).mp h2]
  exact hα_mono.injective.ne hs

end GeometricRealization

/-! ### Geometric Extraction of Valid Half-Turn Sequences -/

section GeometricExtraction

open scoped LinearAlgebra.Projectivization

private def rotLe {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (a b : Fin n) : Prop :=
  rotX θ (pts a) < rotX θ (pts b) ∨ (rotX θ (pts a) = rotX θ (pts b) ∧ a ≤ b)

private def RotIdx {n : ℕ} (_pts : Fin n → EuclideanSpace ℝ (Fin 2)) (_θ : ℝ) := Fin n

private instance instFintypeRotIdx {n : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    Fintype (RotIdx pts θ) :=
  Fin.fintype n

private noncomputable instance instLinearOrderRotIdx {n : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    LinearOrder (RotIdx pts θ) :=
  LinearOrder.lift' (fun i : Fin n ↦ toLex (rotX θ (pts i), i))
    (fun _ _ h ↦ (Prod.ext_iff.mp (Equiv.injective ofLex h)).2)

private noncomputable def rotSortIso {n : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    Fin n ≃o ↥(Finset.univ : Finset (RotIdx pts θ)) :=
  Finset.orderIsoOfFin Finset.univ (Finset.card_fin n)

private noncomputable def rotOrderEquiv {n : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin 2)) (θ : ℝ) : Fin n ≃ Fin n :=
  { toFun := fun i ↦ (rotSortIso pts θ i).1
    invFun := fun i ↦ (rotSortIso pts θ).symm ⟨(i : RotIdx pts θ), Finset.mem_univ _⟩
    left_inv := fun i ↦ by
      dsimp only
      have h : (⟨(rotSortIso pts θ i).1, Finset.mem_univ _⟩ :
          ↥(Finset.univ : Finset (RotIdx pts θ))) = rotSortIso pts θ i := Subtype.ext rfl
      rw [h, OrderIso.symm_apply_apply]
    right_inv := fun i ↦ by
      dsimp only
      exact congrArg Subtype.val
        ((rotSortIso pts θ).apply_symm_apply ⟨(i : RotIdx pts θ), Finset.mem_univ _⟩) }

private theorem rotOrderEquiv_le_iff {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (i j : Fin n) :
    i ≤ j ↔ rotLe pts θ (rotOrderEquiv pts θ i) (rotOrderEquiv pts θ j) := by
  have h : i ≤ j ↔ rotSortIso pts θ i ≤ rotSortIso pts θ j :=
    ((rotSortIso pts θ).map_rel_iff (a := i) (b := j)).symm
  exact h.trans Prod.Lex.le_iff

private noncomputable def permAtAngle {n : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin 2)) (θ : ℝ) : List ℕ :=
  (List.finRange n).map fun i ↦ (rotOrderEquiv pts θ i).1

private theorem permAtAngle_length {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    (permAtAngle pts θ).length = n := by
  simp [permAtAngle]

private theorem permAtAngle_nodup {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    (permAtAngle pts θ).Nodup :=
  (List.nodup_finRange n).map (Fin.val_injective.comp (rotOrderEquiv pts θ).injective)

private theorem permAtAngle_mem_iff {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (k : ℕ) : k ∈ permAtAngle pts θ ↔ k < n := by
  simp only [permAtAngle, List.mem_map, List.mem_finRange, true_and]
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (rotOrderEquiv pts θ i).2, fun hk ↦ ?_⟩
  exact ⟨(rotOrderEquiv pts θ).symm ⟨k, hk⟩, by simp⟩

private theorem permAtAngle_getElem!_eq {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    {i : ℕ} (hi : i < n) : (permAtAngle pts θ)[i]! = (rotOrderEquiv pts θ ⟨i, hi⟩).1 := by
  rw [getElem!_pos _ i (by simp [permAtAngle, hi])]
  simp [permAtAngle]

private theorem permAtAngle_getElem!_lt {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    {i : ℕ} (hi : i < n) : (permAtAngle pts θ)[i]! < n := by
  rw [permAtAngle_getElem!_eq pts θ hi]
  exact (rotOrderEquiv pts θ ⟨i, hi⟩).2

private theorem permAtAngle_index_of_lt {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 2))
    (θ : ℝ) {k : ℕ} (hk : k < n) :
    ∃ idx < n, (permAtAngle pts θ)[idx]! = k := by
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp ((permAtAngle_mem_iff pts θ k).mpr hk)
  rw [permAtAngle_length] at hidx_lt
  refine ⟨idx, hidx_lt, ?_⟩
  rw [getElem!_pos _ idx (by rw [permAtAngle_length]; exact hidx_lt), hidx_eq]

private theorem permAtAngle_rotLe {n : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    {i j : ℕ} (hij : i < j) (hj : j < n) :
    rotLe pts θ
      ⟨(permAtAngle pts θ)[i]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩
      ⟨(permAtAngle pts θ)[j]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ := by
  have hi_eq : (⟨(permAtAngle pts θ)[i]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ : Fin n) =
      rotOrderEquiv pts θ ⟨i, by omega⟩ := by
    ext
    rw [permAtAngle_getElem!_eq pts θ (by omega)]
    exact Nat.mod_eq_of_lt (rotOrderEquiv pts θ ⟨i, by omega⟩).2
  have hj_eq : (⟨(permAtAngle pts θ)[j]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ : Fin n) =
      rotOrderEquiv pts θ ⟨j, hj⟩ := by
    ext
    rw [permAtAngle_getElem!_eq pts θ hj]
    exact Nat.mod_eq_of_lt (rotOrderEquiv pts θ ⟨j, hj⟩).2
  rw [hi_eq, hj_eq]
  exact (rotOrderEquiv_le_iff pts θ ⟨i, by omega⟩ ⟨j, hj⟩).mp (show i ≤ j by omega)

private theorem eq_permAtAngle_of_strictMono {n : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin 2)) (θ : ℝ) {perm : List ℕ}
    (hlen : perm.length = n) (hnodup : perm.Nodup) (hmem : ∀ k ∈ perm, k < n)
    (hmono : ∀ (i j : ℕ) (_hij : i < j) (hj : j < n),
      rotX θ (pts ⟨perm[i]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩) <
        rotX θ (pts ⟨perm[j]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩)) :
    perm = permAtAngle pts θ := by
  have hperm_mem : ∀ k : ℕ, k ∈ perm ↔ k < n := by
    intro k
    refine ⟨hmem k, fun hk ↦ ?_⟩
    have hsub : perm.toFinset ⊆ Finset.range n := fun x hx ↦
      Finset.mem_range.mpr (hmem x (List.mem_toFinset.mp hx))
    have hcard : (Finset.range n).card ≤ perm.toFinset.card := by
      rw [Finset.card_range, List.toFinset_card_of_nodup hnodup, hlen]
    rw [← List.mem_toFinset, Finset.eq_of_subset_of_card_le hsub hcard]
    exact Finset.mem_range.mpr hk
  have hperm : perm.Perm (permAtAngle pts θ) :=
    (List.perm_ext_iff_of_nodup hnodup (permAtAngle_nodup pts θ)).mpr fun k ↦
      (hperm_mem k).trans (permAtAngle_mem_iff pts θ k).symm
  let r : ℕ → ℕ → Prop := fun a b ↦
    if ha : a < n then
      if hb : b < n then rotLe pts θ ⟨a, ha⟩ ⟨b, hb⟩ else True
    else True
  have hp1 : perm.Pairwise r := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi_lt : perm[i] < n := hmem _ (List.getElem_mem _)
    have hj_lt : perm[j] < n := hmem _ (List.getElem_mem _)
    simp only [r, hi_lt, hj_lt, ↓reduceDIte, rotLe]
    have hlt := hmono i j hij (hlen ▸ hj)
    rw [getElem!_pos perm i hi, getElem!_pos perm j hj] at hlt
    have hmi : (⟨perm[i] % n, Nat.mod_lt _ (Nat.zero_lt_of_lt (hlen ▸ hj))⟩ : Fin n) =
        ⟨perm[i], hi_lt⟩ := by ext; exact Nat.mod_eq_of_lt hi_lt
    have hmj : (⟨perm[j] % n, Nat.mod_lt _ (Nat.zero_lt_of_lt (hlen ▸ hj))⟩ : Fin n) =
        ⟨perm[j], hj_lt⟩ := by ext; exact Nat.mod_eq_of_lt hj_lt
    rw [hmi, hmj] at hlt
    exact Or.inl hlt
  have hp2 : (permAtAngle pts θ).Pairwise r := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hlen2 : (permAtAngle pts θ).length = n := permAtAngle_length pts θ
    have hi_lt : (permAtAngle pts θ)[i] < n :=
      (permAtAngle_mem_iff pts θ _).mp (List.getElem_mem _)
    have hj_lt : (permAtAngle pts θ)[j] < n :=
      (permAtAngle_mem_iff pts θ _).mp (List.getElem_mem _)
    simp only [r, hi_lt, hj_lt, ↓reduceDIte]
    have hle := permAtAngle_rotLe pts θ hij (hlen2 ▸ hj)
    rw [getElem!_pos _ i hi, getElem!_pos _ j hj] at hle
    have hmi : (⟨(permAtAngle pts θ)[i] % n, Nat.mod_lt _ (Nat.zero_lt_of_lt (hlen2 ▸ hj))⟩ :
        Fin n) = ⟨(permAtAngle pts θ)[i], hi_lt⟩ := by ext; exact Nat.mod_eq_of_lt hi_lt
    have hmj : (⟨(permAtAngle pts θ)[j] % n, Nat.mod_lt _ (Nat.zero_lt_of_lt (hlen2 ▸ hj))⟩ :
        Fin n) = ⟨(permAtAngle pts θ)[j], hj_lt⟩ := by ext; exact Nat.mod_eq_of_lt hj_lt
    rwa [hmi, hmj] at hle
  refine List.Perm.eq_of_pairwise (fun a b ha hb hr1 hr2 ↦ ?_) hp1 hp2 hperm
  have ha_lt : a < n := hmem a ha
  have hb_lt : b < n := (permAtAngle_mem_iff pts θ b).mp hb
  simp only [r, ha_lt, hb_lt, ↓reduceDIte, rotLe] at hr1 hr2
  rcases hr1 with h1 | ⟨e1, l1⟩
  · rcases hr2 with h2 | ⟨e2, _⟩
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · exact absurd (e2 ▸ h1) (lt_irrefl _)
  · rcases hr2 with h2 | ⟨_, l2⟩
    · exact absurd (e1 ▸ h2) (lt_irrefl _)
    · exact Fin.ext_iff.mp (le_antisymm l1 l2)

private noncomputable def equalRunsAux : ℕ → ℝ → ℕ → List ℝ → FlipVector
  | start, _, cur, [] => if start < cur then [(start, cur)] else []
  | start, val, cur, x :: xs => by
    classical
    exact if x = val then equalRunsAux start val (cur + 1) xs
    else (if start < cur then [(start, cur)] else []) ++ equalRunsAux (cur + 1) x (cur + 1) xs

private noncomputable def equalRuns : List ℝ → FlipVector
  | [] => []
  | x :: xs => equalRunsAux 0 x 0 xs

private theorem equalRunsAux_bounds :
    ∀ (xs : List ℝ) (start cur : ℕ) (val : ℝ),
      start ≤ cur →
      List.Pairwise (fun a b : BlockInterval ↦ a.2 < b.1) (equalRunsAux start val cur xs) ∧
      ∀ lr ∈ equalRunsAux start val cur xs, start ≤ lr.1 ∧ lr.1 < lr.2 ∧ lr.2 ≤ cur + xs.length
  | [], start, cur, _, _ => by
    simp only [equalRunsAux]
    split_ifs with hlt
    · refine ⟨List.pairwise_singleton _ _, fun lr hlr ↦ ?_⟩
      simp only [List.mem_singleton] at hlr; subst hlr; simp [hlt]
    · simp
  | x :: xs, start, cur, val, hsc => by
    simp only [equalRunsAux, List.length_cons]
    split_ifs with hxv hlt
    · obtain ⟨hp, hb⟩ := equalRunsAux_bounds xs start (cur + 1) val (by omega)
      exact ⟨hp, fun lr hlr ↦ let ⟨h1, h2, h3⟩ := hb lr hlr; ⟨h1, h2, by omega⟩⟩
    · obtain ⟨hp, hb⟩ := equalRunsAux_bounds xs (cur + 1) (cur + 1) x le_rfl
      simp only [List.singleton_append, List.pairwise_cons, List.mem_cons]
      refine ⟨⟨fun lr hlr ↦ by obtain ⟨h1, _, _⟩ := hb lr hlr; omega, hp⟩, ?_⟩
      rintro lr (rfl | hlr)
      · exact ⟨le_rfl, hlt, by omega⟩
      · obtain ⟨h1, h2, h3⟩ := hb lr hlr; exact ⟨by omega, h2, by omega⟩
    · obtain ⟨hp, hb⟩ := equalRunsAux_bounds xs (cur + 1) (cur + 1) x le_rfl
      simp only [List.nil_append]
      exact ⟨hp, fun lr hlr ↦ let ⟨h1, h2, h3⟩ := hb lr hlr; ⟨by omega, h2, by omega⟩⟩

private theorem equalRunsAux_mem_iff :
    ∀ (xs : List ℝ) (start cur : ℕ) (val : ℝ),
      start ≤ cur →
      (val :: xs).Pairwise (· ≤ ·) →
      ∀ (i j : ℕ), start ≤ i → i < j → j ≤ cur + xs.length →
        (((val :: xs)[j - cur]! = (val :: xs)[i - cur]!) ↔
          ∃ lr ∈ equalRunsAux start val cur xs, lr.1 ≤ i ∧ j ≤ lr.2)
  | [], start, cur, val, _, _, i, j, hi, hij, hj => by
    simp only [List.length_nil, add_zero] at hj
    have hdiff1 : j - cur = 0 := by omega
    have hdiff2 : i - cur = 0 := by omega
    simp only [hdiff1, hdiff2, true_iff, equalRunsAux]
    split_ifs with hlt
    · exact ⟨(start, cur), by simp, hi, hj⟩
    · omega
  | x :: xs, start, cur, val, hsc, hpair, i, j, hi, hij, hj => by
    simp only [List.length_cons] at hj
    rcases List.pairwise_cons.mp hpair with ⟨hhead, hrest⟩
    simp only [equalRunsAux]
    split_ifs with hxv hlt
    · have hrest' : (val :: xs).Pairwise (· ≤ ·) := hxv ▸ hrest
      have ih := equalRunsAux_mem_iff xs start (cur + 1) val (by omega) hrest' i j hi hij (by omega)
      by_cases hi_le : i ≤ cur
      · have h1 : i - cur = 0 := by omega
        simp only [h1, List.getElem!_cons_zero]
        by_cases hj_le : j ≤ cur
        · have h2 : j - cur = 0 := by omega
          simp only [h2, List.getElem!_cons_zero, true_iff]
          have h2' : j - (cur + 1) = 0 := by omega
          have h1' : i - (cur + 1) = 0 := by omega
          exact ih.mp (by simp [h2', h1'])
        · have h2 : j - cur = (j - (cur + 1)) + 1 := by omega
          have h1' : i - (cur + 1) = 0 := by omega
          rw [h2, List.getElem!_cons_succ, hxv]
          rw [h1', List.getElem!_cons_zero] at ih
          exact ih
      · have h1 : i - cur = (i - (cur + 1)) + 1 := by omega
        have h2 : j - cur = (j - (cur + 1)) + 1 := by omega
        rw [h1, h2, List.getElem!_cons_succ, List.getElem!_cons_succ, hxv]
        exact ih
    · have hv_lt_x : val < x := lt_of_le_of_ne (hhead x (by simp)) (Ne.symm hxv)
      have hv_lt_all : ∀ y ∈ x :: xs, val < y := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hv_lt_x
        · exact lt_of_lt_of_le hv_lt_x ((List.pairwise_cons.mp hrest).1 y hy)
      have ih := equalRunsAux_mem_iff xs (cur + 1) (cur + 1) x le_rfl hrest
      simp only [List.singleton_append, List.mem_cons]
      by_cases hj_le : j ≤ cur
      · have h1 : i - cur = 0 := by omega
        have h2 : j - cur = 0 := by omega
        simp only [h1, h2, List.getElem!_cons_zero, true_iff]
        exact ⟨(start, cur), Or.inl rfl, hi, hj_le⟩
      · by_cases hi_le : i ≤ cur
        · have h1 : i - cur = 0 := by omega
          have h2 : j - cur = (j - (cur + 1)) + 1 := by omega
          rw [h1, h2, List.getElem!_cons_zero, List.getElem!_cons_succ]
          have hj_mem : (x :: xs)[j - (cur + 1)]! ∈ x :: xs := by
            rw [getElem!_pos (x :: xs) (j - (cur + 1)) (by simp; omega)]
            exact List.getElem_mem _
          have hne : (x :: xs)[j - (cur + 1)]! ≠ val := ne_of_gt (hv_lt_all _ hj_mem)
          simp only [hne, false_iff, not_exists, not_and]
          rintro lr (rfl | hlr) hli hlj
          · omega
          · obtain ⟨h1', _, _⟩ := (equalRunsAux_bounds xs (cur + 1) (cur + 1) x le_rfl).2 lr hlr
            omega
        · have h1 : i - cur = (i - (cur + 1)) + 1 := by omega
          have h2 : j - cur = (j - (cur + 1)) + 1 := by omega
          rw [h1, h2, List.getElem!_cons_succ, List.getElem!_cons_succ,
            ih i j (by omega) hij (by omega)]
          exact ⟨fun ⟨lr, hlr, h1', h2'⟩ ↦ ⟨lr, Or.inr hlr, h1', h2'⟩,
            fun ⟨lr, hlr, h1', h2'⟩ ↦ by
              rcases hlr with rfl | hlr
              · omega
              · exact ⟨lr, hlr, h1', h2'⟩⟩
    · have hv_lt_x : val < x := lt_of_le_of_ne (hhead x (by simp)) (Ne.symm hxv)
      have hv_lt_all : ∀ y ∈ x :: xs, val < y := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hv_lt_x
        · exact lt_of_lt_of_le hv_lt_x ((List.pairwise_cons.mp hrest).1 y hy)
      have ih := equalRunsAux_mem_iff xs (cur + 1) (cur + 1) x le_rfl hrest
      simp only [List.nil_append]
      by_cases hj_le : j ≤ cur
      · omega
      · by_cases hi_le : i ≤ cur
        · have h1 : i - cur = 0 := by omega
          have h2 : j - cur = (j - (cur + 1)) + 1 := by omega
          rw [h1, h2, List.getElem!_cons_zero, List.getElem!_cons_succ]
          have hj_mem : (x :: xs)[j - (cur + 1)]! ∈ x :: xs := by
            rw [getElem!_pos (x :: xs) (j - (cur + 1)) (by simp; omega)]
            exact List.getElem_mem _
          have hne : (x :: xs)[j - (cur + 1)]! ≠ val := ne_of_gt (hv_lt_all _ hj_mem)
          simp only [hne, false_iff, not_exists, not_and]
          intro lr hlr hli hlj
          obtain ⟨h1', _, _⟩ := (equalRunsAux_bounds xs (cur + 1) (cur + 1) x le_rfl).2 lr hlr
          omega
        · have h1 : i - cur = (i - (cur + 1)) + 1 := by omega
          have h2 : j - cur = (j - (cur + 1)) + 1 := by omega
          rw [h1, h2, List.getElem!_cons_succ, List.getElem!_cons_succ,
            ih i j (by omega) hij (by omega)]

private theorem equalRuns_spec {keys : List ℝ} (hmono : keys.Pairwise (· ≤ ·)) :
    List.Pairwise (fun a b : BlockInterval ↦ a.2 < b.1) (equalRuns keys) ∧
    (∀ lr ∈ equalRuns keys, lr.1 < lr.2 ∧ lr.2 < keys.length) ∧
    (∀ i j : ℕ, i < j → j < keys.length →
      (keys[i]! = keys[j]! ↔ ∃ lr ∈ equalRuns keys, lr.1 ≤ i ∧ j ≤ lr.2)) := by
  cases keys with
  | nil => simp [equalRuns]
  | cons x xs =>
    obtain ⟨hp, hb⟩ := equalRunsAux_bounds xs 0 0 x le_rfl
    refine ⟨hp, fun lr hlr ↦ ?_, fun i j hij hj ↦ ?_⟩
    · obtain ⟨_, h1, h2⟩ := hb lr hlr; simp only [List.length_cons]; exact ⟨h1, by omega⟩
    · simp only [List.length_cons] at hj
      have hiff := equalRunsAux_mem_iff xs 0 0 x le_rfl hmono i j (Nat.zero_le i) hij (by omega)
      simp only [Nat.sub_zero, eq_comm] at hiff
      simpa [equalRuns] using hiff

private noncomputable def sampleAngles {m : ℕ} (hm_pos : 0 < m) (α : Fin m → ℝ) (s : ℕ) : ℝ :=
  if h0 : s = 0 then 0
  else if hm : s < m then (α ⟨s - 1, by omega⟩ + α ⟨s, hm⟩) / 2
  else (α ⟨m - 1, by omega⟩ + Real.pi) / 2

private theorem sampleAngles_bounds {m : ℕ} (hm_pos : 0 < m) {α : Fin m → ℝ}
    (hα_pos : ∀ s : Fin m, 0 < α s) (hα_lt_pi : ∀ s : Fin m, α s < Real.pi)
    {s : ℕ} (hs : s ≤ m) :
    0 ≤ sampleAngles hm_pos α s ∧ sampleAngles hm_pos α s < Real.pi := by
  simp only [sampleAngles]
  split_ifs with h0 hm
  · exact ⟨le_rfl, Real.pi_pos⟩
  · exact ⟨by linarith [hα_pos ⟨s - 1, by omega⟩, hα_pos ⟨s, hm⟩],
      by linarith [hα_lt_pi ⟨s - 1, by omega⟩, hα_lt_pi ⟨s, hm⟩]⟩
  · exact ⟨by linarith [hα_pos ⟨m - 1, by omega⟩, Real.pi_pos],
      by linarith [hα_lt_pi ⟨m - 1, by omega⟩]⟩

private theorem sampleAngles_lt_angle {m : ℕ} (hm_pos : 0 < m) {α : Fin m → ℝ}
    (hα_pos : ∀ s : Fin m, 0 < α s) (hα_mono : StrictMono α) (s : Fin m) :
    sampleAngles hm_pos α s.1 < α s := by
  simp only [sampleAngles]
  split_ifs with h0 hm
  · exact hα_pos s
  · linarith [hα_mono (show (⟨s.1 - 1, by omega⟩ : Fin m) < s by
      exact Nat.sub_lt (by omega) Nat.one_pos)]
  · exact absurd s.2 hm

private theorem angle_lt_sampleAngles_succ {m : ℕ} (hm_pos : 0 < m) {α : Fin m → ℝ}
    (hα_lt_pi : ∀ s : Fin m, α s < Real.pi) (hα_mono : StrictMono α) (s : Fin m) :
    α s < sampleAngles hm_pos α (s.1 + 1) := by
  have hne0 : s.1 + 1 ≠ 0 := Nat.succ_ne_zero s.1
  simp only [sampleAngles, hne0, ↓reduceDIte]
  split_ifs with hm
  · have h1 : α ⟨s.1 + 1 - 1, by omega⟩ = α s := congrArg α (by ext; simp)
    rw [h1]
    linarith [hα_mono (show s < (⟨s.1 + 1, hm⟩ : Fin m) by exact Nat.lt_succ_self s.1)]
  · have heq : s = ⟨m - 1, by omega⟩ := by ext; dsimp only; have := s.2; omega
    have hlt : α ⟨m - 1, by omega⟩ < Real.pi := heq ▸ hα_lt_pi s
    rw [heq]; linarith

private theorem sampleAngles_mono {m : ℕ} (hm_pos : 0 < m) {α : Fin m → ℝ}
    (hα_pos : ∀ s : Fin m, 0 < α s) (hα_lt_pi : ∀ s : Fin m, α s < Real.pi)
    (hα_mono : StrictMono α) {s₁ s₂ : ℕ} (h12 : s₁ ≤ s₂) (hs₂ : s₂ ≤ m) :
    sampleAngles hm_pos α s₁ ≤ sampleAngles hm_pos α s₂ := by
  have hstep : ∀ k : ℕ, k < m →
      sampleAngles hm_pos α k ≤ sampleAngles hm_pos α (k + 1) := fun k hk ↦
    le_of_lt ((sampleAngles_lt_angle hm_pos hα_pos hα_mono ⟨k, hk⟩).trans
      (angle_lt_sampleAngles_succ hm_pos hα_lt_pi hα_mono ⟨k, hk⟩))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  clear h12
  induction d with
  | zero => simp
  | succ d ih =>
    have hle' : s₁ + d ≤ m := by omega
    exact le_trans (ih hle') (by simpa [Nat.add_assoc] using hstep (s₁ + d) (by omega))

private theorem unique_step_of_mem_Icc {m : ℕ} (hm_pos : 0 < m) {α : Fin m → ℝ}
    (hα_pos : ∀ s : Fin m, 0 < α s) (hα_lt_pi : ∀ s : Fin m, α s < Real.pi)
    (hα_mono : StrictMono α) {s t : Fin m} {θ : ℝ}
    (hθ1 : sampleAngles hm_pos α s.1 ≤ θ) (hθ2 : θ ≤ sampleAngles hm_pos α (s.1 + 1))
    (hαt : α t = θ) :
    t = s := by
  ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := angle_lt_sampleAngles_succ hm_pos hα_lt_pi hα_mono t
    have h2 := sampleAngles_mono hm_pos hα_pos hα_lt_pi hα_mono (show t.1 + 1 ≤ s.1 by omega)
      (Nat.le_of_lt s.2)
    linarith
  · have h1 := sampleAngles_mono hm_pos hα_pos hα_lt_pi hα_mono (show s.1 + 1 ≤ t.1 by omega)
      (Nat.le_of_lt t.2)
    have h2 := sampleAngles_lt_angle hm_pos hα_pos hα_mono t
    linarith

/-- Every finite planar point set $P \subset \mathbb{R}^2$ of size $n \ge 2$ with no
singly-determined direction admits a planar rotation whose flip-vector sequence is valid with no
single-pair flip vectors and geometrically realizes that sequence on the rotated set. -/
theorem exists_valid_halfTurnSeq_of_not_singlyDetermines
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ} (hn : 2 ≤ n) (hcard : P.card = n)
    (hno_single : ∀ ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2)), ¬ SinglyDetermines P ℓ) :
    ∃ (θ₀ : ℝ) (seq : FlipSeq),
      IsValidHalfTurnSeq n seq ∧
      RealizesFlipSeqOnSet (P.map (rotEquiv θ₀).toAffineEquiv.toEquiv.toEmbedding) n seq := by
  classical
  let C₀ : Finset ℝ := P.offDiag.image fun pq ↦ critAngle (pq.2 - pq.1)
  obtain ⟨θ₀, hθ₀_ioo, hθ₀_not_C₀⟩ :=
    ((Set.Ioo_infinite Real.pi_pos).sdiff C₀.finite_toSet).nonempty
  let φ₀ := (rotEquiv θ₀).toAffineEquiv
  let P₀ : Finset (EuclideanSpace ℝ (Fin 2)) := P.map φ₀.toEquiv.toEmbedding
  have hP₀_card : P₀.card = n := (Finset.card_map _).trans hcard
  have hP₀_no_single : ∀ ℓ : ℙ ℝ (EuclideanSpace ℝ (Fin 2)), ¬ SinglyDetermines P₀ ℓ := by
    intro ℓ hsing
    induction ℓ using Projectivization.ind with
    | h u hu =>
      have hu' : φ₀.linear.symm u ≠ 0 := fun h0 ↦
        hu (φ₀.linear.symm.injective (by simpa using h0))
      have hmap : Projectivization.map φ₀.linear.toLinearMap φ₀.linear.injective
          (Projectivization.mk ℝ (φ₀.linear.symm u) hu') = Projectivization.mk ℝ u hu := by
        rw [Projectivization.map_mk]; simp
      rw [← hmap] at hsing
      exact hno_single _ ((singlyDetermines_map_affineEquiv φ₀ P _).mp hsing)
  have hx_inj : Set.InjOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) (P₀ : Set _) := by
    intro p₁ hp₁ p₂ hp₂ hx_eq
    by_contra hpq
    rcases Finset.mem_map.mp hp₁ with ⟨q₁, hq₁, rfl⟩
    rcases Finset.mem_map.mp hp₂ with ⟨q₂, hq₂, rfl⟩
    have hq12 : q₁ ≠ q₂ := fun h ↦ hpq (h ▸ rfl)
    have hx_eq' : (φ₀ q₁) 0 = (φ₀ q₂) 0 := hx_eq
    have hq1 : (φ₀ q₁) 0 = rotX θ₀ q₁ := rotEquiv_apply_zero θ₀ q₁
    have hq2 : (φ₀ q₂) 0 = rotX θ₀ q₂ := rotEquiv_apply_zero θ₀ q₂
    have hrot0 : rotX θ₀ (q₂ - q₁) = 0 := by
      rw [rotX_sub, ← hq1, ← hq2]; linarith [hx_eq']
    have hcrit_eq := (rotX_eq_zero_iff_eq_critAngle (sub_ne_zero.mpr hq12.symm)
      (le_of_lt hθ₀_ioo.1) hθ₀_ioo.2).mp hrot0
    exact hθ₀_not_C₀ (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(q₁, q₂), Finset.mem_offDiag.mpr ⟨hq₁, hq₂, hq12⟩, hcrit_eq.symm⟩))
  let X₀ : Finset ℝ := P₀.image fun p ↦ p 0
  have hX₀_card : X₀.card = n := (Finset.card_image_of_injOn hx_inj).trans hP₀_card
  let eX : Fin n ≃o X₀ := X₀.orderIsoOfFin hX₀_card
  have hex_pt : ∀ i : Fin n, ∃ p ∈ P₀, p 0 = (eX i).1 := fun i ↦ Finset.mem_image.mp (eX i).2
  let pts : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ Classical.choose (hex_pt i)
  have hpts_mem : ∀ i : Fin n, pts i ∈ P₀ := fun i ↦ (Classical.choose_spec (hex_pt i)).1
  have hpts_x : ∀ i : Fin n, (pts i) 0 = (eX i).1 := fun i ↦ (Classical.choose_spec (hex_pt i)).2
  have hpts_x_mono : StrictMono (fun i : Fin n ↦ (pts i) 0) := fun i j hij ↦ by
    dsimp only; rw [hpts_x i, hpts_x j]; exact eX.strictMono hij
  have hpts_inj : Function.Injective pts :=
    fun _ _ h ↦ hpts_x_mono.injective (congrArg (fun p ↦ p 0) h)
  have hpts_img : Finset.univ.image pts = P₀ := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro p hp; rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact hpts_mem i
    · rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_univ, Fintype.card_fin, hP₀_card]
  let CritSet : Finset ℝ :=
    (Finset.univ : Finset (Fin n)).offDiag.image fun ij ↦ critAngle (pts ij.2 - pts ij.1)
  have hCrit_ne : CritSet.Nonempty :=
    ⟨critAngle (pts ⟨1, by omega⟩ - pts ⟨0, by omega⟩),
      Finset.mem_image.mpr ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, by simp⟩, rfl⟩⟩
  let m := CritSet.card
  have hm_pos : 0 < m := Finset.Nonempty.card_pos hCrit_ne
  let eCrit : Fin m ≃o CritSet := CritSet.orderIsoOfFin rfl
  let α : Fin m → ℝ := fun s ↦ (eCrit s).1
  have hα_mono : StrictMono α := fun _ _ hs ↦ eCrit.strictMono hs
  have hcrit_mem : ∀ i j : Fin n, i ≠ j → critAngle (pts j - pts i) ∈ Set.range α := by
    intro i j hij
    have hmem : critAngle (pts j - pts i) ∈ CritSet := Finset.mem_image.mpr
      ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩, rfl⟩
    exact ⟨eCrit.symm ⟨critAngle (pts j - pts i), hmem⟩, by simp [α]⟩
  have hα_bounds : ∀ s : Fin m, 0 < α s ∧ α s < Real.pi := by
    intro s
    rcases Finset.mem_image.mp (eCrit s).2 with ⟨⟨i, j⟩, hij, heq⟩
    have hx0 : (pts j - pts i) 0 ≠ 0 := by
      simp only [PiLp.sub_apply, sub_ne_zero]
      exact hpts_x_mono.injective.ne (Finset.mem_offDiag.mp hij).2.2.symm
    change critAngle (pts j - pts i) = α s at heq
    rw [← heq]
    exact ⟨critAngle_pos_of_zero_ne hx0, critAngle_lt_pi _⟩
  have hα_pos : ∀ s : Fin m, 0 < α s := fun s ↦ (hα_bounds s).1
  have hα_lt_pi : ∀ s : Fin m, α s < Real.pi := fun s ↦ (hα_bounds s).2
  have hno_crit_at_samp : ∀ s : ℕ, s ≤ m → ∀ a b : Fin n, a ≠ b →
      rotX (sampleAngles hm_pos α s) (pts b - pts a) ≠ 0 := by
    intro s hs a b hab hrot0
    have hb := sampleAngles_bounds hm_pos hα_pos hα_lt_pi hs
    have hcrit := (rotX_eq_zero_iff_eq_critAngle (sub_ne_zero.mpr (hpts_inj.ne hab.symm))
      hb.1 hb.2).mp hrot0
    obtain ⟨t, ht⟩ := hcrit_mem a b hab
    rw [← ht] at hcrit
    by_cases hst : s ≤ t.1
    · linarith [sampleAngles_mono hm_pos hα_pos hα_lt_pi hα_mono hst (Nat.le_of_lt t.2),
        sampleAngles_lt_angle hm_pos hα_pos hα_mono t]
    · linarith [angle_lt_sampleAngles_succ hm_pos hα_lt_pi hα_mono t,
        sampleAngles_mono hm_pos hα_pos hα_lt_pi hα_mono (show t.1 + 1 ≤ s by omega) hs]
  have hno_crit_away : ∀ {a b : Fin n}, a ≠ b → ∀ {s : Fin m} {θ₁ θ₂ : ℝ},
      sampleAngles hm_pos α s.1 ≤ θ₁ → θ₁ ≤ θ₂ → θ₂ ≤ sampleAngles hm_pos α (s.1 + 1) →
      critAngle (pts b - pts a) ≠ α s →
      (rotX θ₁ (pts b - pts a) < 0 ↔ rotX θ₂ (pts b - pts a) < 0) := by
    intro a b hab s θ₁ θ₂ h1 h12 h2 hne_α
    have hnot0 : ∀ θ ∈ Set.Icc θ₁ θ₂, rotX θ (pts b - pts a) ≠ 0 := by
      intro θ hθ h0
      have hb1 := (sampleAngles_bounds hm_pos hα_pos hα_lt_pi (Nat.le_of_lt s.2)).1
      have hb2 := (sampleAngles_bounds hm_pos hα_pos hα_lt_pi (show s.1 + 1 ≤ m by omega)).2
      have hcrit := (rotX_eq_zero_iff_eq_critAngle (sub_ne_zero.mpr (hpts_inj.ne hab.symm))
        (by linarith [hθ.1]) (by linarith [hθ.2])).mp h0
      obtain ⟨t, ht⟩ := hcrit_mem a b hab
      have ht_eq := unique_step_of_mem_Icc hm_pos hα_pos hα_lt_pi hα_mono
        (h1.trans hθ.1) (hθ.2.trans h2) (ht.trans hcrit.symm)
      subst ht_eq
      exact hne_α ht.symm
    have hcont : ContinuousOn (fun θ ↦ rotX θ (pts b - pts a)) (Set.Icc θ₁ θ₂) := by
      simp only [rotX_apply]; fun_prop
    constructor
    · intro hlt1; by_contra hge2; push Not at hge2
      obtain ⟨θ', hθ', h0⟩ := intermediate_value_Icc h12 hcont ⟨le_of_lt hlt1, hge2⟩
      exact hnot0 θ' hθ' h0
    · intro hlt2; by_contra hge1; push Not at hge1
      obtain ⟨θ', hθ', h0⟩ := intermediate_value_Icc' h12 hcont ⟨le_of_lt hlt2, hge1⟩
      exact hnot0 θ' hθ' h0
  have hperm_samp_strict : ∀ s : ℕ, s ≤ m → ∀ (i j : ℕ) (_hij : i < j) (hj : j < n),
      rotX (sampleAngles hm_pos α s) (pts ⟨(permAtAngle pts (sampleAngles hm_pos α s))[i]! % n,
        Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩) <
      rotX (sampleAngles hm_pos α s) (pts ⟨(permAtAngle pts (sampleAngles hm_pos α s))[j]! % n,
        Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩) := by
    intro s hs i j hij hj
    rcases permAtAngle_rotLe pts (sampleAngles hm_pos α s) hij hj with hlt | ⟨heq, _⟩
    · exact hlt
    · exfalso
      have hi_lt := permAtAngle_getElem!_lt pts (sampleAngles hm_pos α s) (show i < n by omega)
      have hj_lt := permAtAngle_getElem!_lt pts (sampleAngles hm_pos α s) hj
      have hne_idx : (⟨(permAtAngle pts (sampleAngles hm_pos α s))[i]! % n,
          Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ : Fin n) ≠
          ⟨(permAtAngle pts (sampleAngles hm_pos α s))[j]! % n,
            Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ := by
        intro hfin
        simp only [Fin.mk.injEq] at hfin
        have hm1 : (permAtAngle pts (sampleAngles hm_pos α s))[i]! % n =
            (permAtAngle pts (sampleAngles hm_pos α s))[i]! := Nat.mod_eq_of_lt hi_lt
        have hm2 : (permAtAngle pts (sampleAngles hm_pos α s))[j]! % n =
            (permAtAngle pts (sampleAngles hm_pos α s))[j]! := Nat.mod_eq_of_lt hj_lt
        rw [hm1, hm2,
          permAtAngle_getElem!_eq pts _ (show i < n by omega),
          permAtAngle_getElem!_eq pts _ hj] at hfin
        exact absurd (Fin.ext_iff.mp ((rotOrderEquiv pts _).injective (Fin.ext hfin)))
          (by simp; omega)
      exact hno_crit_at_samp s hs _ _ hne_idx (by rw [rotX_sub, heq, sub_self])
  let stepVec : Fin m → FlipVector := fun s ↦
    equalRuns ((permAtAngle pts (sampleAngles hm_pos α s.1)).map fun k ↦
      rotX (α s) (pts ⟨k % n, Nat.mod_lt _ (by omega)⟩))
  let seq : FlipSeq := (List.finRange m).map stepVec
  have hstep_keys_mono : ∀ s : Fin m,
      ((permAtAngle pts (sampleAngles hm_pos α s.1)).map fun k ↦
        rotX (α s) (pts ⟨k % n, Nat.mod_lt _ (by omega)⟩)).Pairwise (· ≤ ·) := by
    intro s
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.length_map, permAtAngle_length] at hj
    simp only [List.getElem_map,
      ← getElem!_pos (permAtAngle pts (sampleAngles hm_pos α s.1)) i
        (by rw [permAtAngle_length]; omega),
      ← getElem!_pos (permAtAngle pts (sampleAngles hm_pos α s.1)) j
        (by rw [permAtAngle_length]; omega)]
    set a : Fin n :=
      ⟨(permAtAngle pts (sampleAngles hm_pos α s.1))[i]! % n, Nat.mod_lt _ (by omega)⟩
    set b : Fin n :=
      ⟨(permAtAngle pts (sampleAngles hm_pos α s.1))[j]! % n, Nat.mod_lt _ (by omega)⟩
    have hlt_before := hperm_samp_strict s.1 (Nat.le_of_lt s.2) i j hij hj
    have hab : a ≠ b := fun h ↦ by
      have ha_eq : (⟨(permAtAngle pts (sampleAngles hm_pos α s.1))[i]! % n,
          Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ : Fin n) = a := rfl
      have hb_eq : (⟨(permAtAngle pts (sampleAngles hm_pos α s.1))[j]! % n,
          Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ : Fin n) = b := rfl
      rw [ha_eq, hb_eq, h] at hlt_before
      exact lt_irrefl _ hlt_before
    by_contra hgt; push Not at hgt
    have hne_α : critAngle (pts b - pts a) ≠ α s := fun hcrit ↦ by
      have h0 := rotX_critAngle (pts b - pts a); rw [hcrit, rotX_sub] at h0; linarith
    have hiff := hno_crit_away hab le_rfl (le_of_lt (sampleAngles_lt_angle hm_pos hα_pos hα_mono s))
      (le_of_lt (angle_lt_sampleAngles_succ hm_pos hα_lt_pi hα_mono s)) hne_α
    have h1 := hiff.mpr (by rw [rotX_sub]; linarith)
    rw [rotX_sub] at h1; linarith
  have hstep_valid : ∀ s : Fin m, IsValidFlipVector n (stepVec s) := by
    intro s
    obtain ⟨hp, hb, hiff⟩ := equalRuns_spec (hstep_keys_mono s)
    refine ⟨?_, hp, fun lr hlr ↦ ?_⟩
    · rcases Finset.mem_image.mp (eCrit s).2 with ⟨⟨a, b⟩, hab, heq⟩
      have hab_ne : a ≠ b := (Finset.mem_offDiag.mp hab).2.2
      change critAngle (pts b - pts a) = α s at heq
      have hrot0 : rotX (α s) (pts b) = rotX (α s) (pts a) := by
        have := rotX_critAngle (pts b - pts a); rw [heq, rotX_sub, sub_eq_zero] at this; exact this
      obtain ⟨ia, hia_lt, hia_eq⟩ := permAtAngle_index_of_lt pts (sampleAngles hm_pos α s.1) a.2
      obtain ⟨ib, hib_lt, hib_eq⟩ := permAtAngle_index_of_lt pts (sampleAngles hm_pos α s.1) b.2
      have hiab : ia ≠ ib := fun h ↦ hab_ne (Fin.ext (hia_eq.symm.trans (h ▸ hib_eq)))
      have ha' : (⟨(permAtAngle pts (sampleAngles hm_pos α s.1))[ia]! % n,
          Nat.mod_lt _ (by omega)⟩ : Fin n) = a := by ext; simp [hia_eq, Nat.mod_eq_of_lt a.2]
      have hb' : (⟨(permAtAngle pts (sampleAngles hm_pos α s.1))[ib]! % n,
          Nat.mod_lt _ (by omega)⟩ : Fin n) = b := by ext; simp [hib_eq, Nat.mod_eq_of_lt b.2]
      have hkey_eq : ∀ u w : ℕ, u < n → w < n →
          (⟨(permAtAngle pts (sampleAngles hm_pos α s.1))[u]! % n, Nat.mod_lt _ (by omega)⟩ :
            Fin n) = a →
          (⟨(permAtAngle pts (sampleAngles hm_pos α s.1))[w]! % n, Nat.mod_lt _ (by omega)⟩ :
            Fin n) = b →
          (((permAtAngle pts (sampleAngles hm_pos α s.1)).map fun k ↦
            rotX (α s) (pts ⟨k % n, Nat.mod_lt _ (by omega)⟩))[u]!) =
          (((permAtAngle pts (sampleAngles hm_pos α s.1)).map fun k ↦
            rotX (α s) (pts ⟨k % n, Nat.mod_lt _ (by omega)⟩))[w]!) := by
        intro u w hu hw hau hbw
        rw [getElem!_pos _ u (by simp [permAtAngle_length, hu]),
          getElem!_pos _ w (by simp [permAtAngle_length, hw]),
          List.getElem_map, List.getElem_map,
          ← getElem!_pos (permAtAngle pts _) u (by rw [permAtAngle_length]; exact hu),
          ← getElem!_pos (permAtAngle pts _) w (by rw [permAtAngle_length]; exact hw),
          hau, hbw, hrot0]
      intro hemp
      rcases lt_or_gt_of_ne hiab with hlt | hgt
      · obtain ⟨lr, hlr, _, _⟩ :=
          (hiff ia ib hlt (by simp [permAtAngle_length, hib_lt])).mp
            (hkey_eq ia ib hia_lt hib_lt ha' hb')
        simp [stepVec, hemp] at hlr
      · obtain ⟨lr, hlr, _, _⟩ :=
          (hiff ib ia hgt (by simp [permAtAngle_length, hia_lt])).mp
            (hkey_eq ia ib hia_lt hib_lt ha' hb').symm
        simp [stepVec, hemp] at hlr
    · obtain ⟨h1, h2⟩ := hb lr hlr; rw [List.length_map, permAtAngle_length] at h2; exact ⟨h1, h2⟩
  have hstep_same_block_iff : ∀ (s : Fin m) (i j : ℕ) (_hij : i < j) (hj : j < n),
      (rotX (α s) (pts ⟨(permAtAngle pts (sampleAngles hm_pos α s.1))[i]! % n,
        Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩) =
       rotX (α s) (pts ⟨(permAtAngle pts (sampleAngles hm_pos α s.1))[j]! % n,
        Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩) ↔
       ∃ lr ∈ stepVec s, lr.1 ≤ i ∧ j ≤ lr.2) := by
    intro s i j hij hj
    obtain ⟨_, _, hiff⟩ := equalRuns_spec (hstep_keys_mono s)
    have hiff' := hiff i j hij (by simp [permAtAngle_length, hj])
    rw [getElem!_pos _ i (by simp [permAtAngle_length]; omega),
      getElem!_pos _ j (by simp [permAtAngle_length, hj]),
      List.getElem_map, List.getElem_map,
      ← getElem!_pos (permAtAngle pts (sampleAngles hm_pos α s.1)) i
        (by rw [permAtAngle_length]; omega),
      ← getElem!_pos (permAtAngle pts (sampleAngles hm_pos α s.1)) j
        (by rw [permAtAngle_length]; omega)]
      at hiff'
    exact hiff'
  have hstep_rotY_lt : ∀ (s : Fin m) (i j : ℕ) (_hij : i < j) (hj : j < n),
      (∃ lr ∈ stepVec s, lr.1 ≤ i ∧ j ≤ lr.2) →
      rotY (α s) (pts ⟨(permAtAngle pts (sampleAngles hm_pos α s.1))[i]! % n,
        Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩) <
      rotY (α s) (pts ⟨(permAtAngle pts (sampleAngles hm_pos α s.1))[j]! % n,
        Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩) := by
    intro s i j hij hj hblk
    set a : Fin n := ⟨(permAtAngle pts (sampleAngles hm_pos α s.1))[i]! % n,
      Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩
    set b : Fin n := ⟨(permAtAngle pts (sampleAngles hm_pos α s.1))[j]! % n,
      Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩
    have hrotX0 : rotX (α s) (pts b - pts a) = 0 := by
      rw [rotX_sub, (hstep_same_block_iff s i j hij hj).mpr hblk, sub_self]
    have hlt_before : rotX (sampleAngles hm_pos α s.1) (pts a) <
        rotX (sampleAngles hm_pos α s.1) (pts b) :=
      hperm_samp_strict s.1 (Nat.le_of_lt s.2) i j hij hj
    have hu0_pos : 0 < (pts b - pts a) 0 := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt_x
      · have hab : a = b := hpts_x_mono.injective (by simp only [PiLp.sub_apply] at heq; linarith)
        rw [hab] at hlt_before
        exact lt_irrefl _ hlt_before
      · have hcrit_ba : critAngle (pts a - pts b) = α s :=
          ((rotX_eq_zero_iff_eq_critAngle (sub_ne_zero.mpr (hpts_inj.ne (fun h ↦ by
            rw [h] at hlt_before; exact lt_irrefl _ hlt_before)))
            (le_of_lt (hα_pos s)) (hα_lt_pi s)).mp
            (by rw [rotX_sub, (hstep_same_block_iff s i j hij hj).mpr hblk, sub_self])).symm
        have hpos_ab := rotX_pos_of_lt_critAngle (show 0 < (pts a - pts b) 0 by
          simp only [PiLp.sub_apply] at hlt_x ⊢; linarith)
          (sampleAngles_bounds hm_pos hα_pos hα_lt_pi (Nat.le_of_lt s.2)).1
          (hcrit_ba ▸ sampleAngles_lt_angle hm_pos hα_pos hα_mono s)
        rw [rotX_sub] at hpos_ab; linarith
    have hcrit_eq : α s = critAngle (pts b - pts a) :=
      (rotX_eq_zero_iff_eq_critAngle (fun h0 ↦ by
        have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h0
        simp only [PiLp.zero_apply] at this
        linarith)
        (le_of_lt (hα_pos s)) (hα_lt_pi s)).mp hrotX0
    have hy := rotY_pos_of_zero_lt hu0_pos
    rw [← hcrit_eq, rotY_sub] at hy; linarith
  have hstep_no_single : ∀ s : Fin m, ¬ FlipVector.IsSinglePair (stepVec s) := by
    intro s ⟨l, hsingle⟩
    have hl1_lt : l + 1 < n := ((hstep_valid s).2.2 (l, l + 1) (by simp [hsingle])).2
    set a : Fin n := ⟨(permAtAngle pts (sampleAngles hm_pos α s.1))[l]! % n,
      Nat.mod_lt _ (Nat.zero_lt_of_lt hl1_lt)⟩
    set b : Fin n := ⟨(permAtAngle pts (sampleAngles hm_pos α s.1))[l + 1]! % n,
      Nat.mod_lt _ (Nat.zero_lt_of_lt hl1_lt)⟩
    have hab : a ≠ b := by
      intro hfin
      simp only [a, b, Fin.mk.injEq] at hfin
      have hlt_l := permAtAngle_getElem!_lt pts (sampleAngles hm_pos α s.1) (show l < n by omega)
      have hlt_l1 := permAtAngle_getElem!_lt pts (sampleAngles hm_pos α s.1) hl1_lt
      have hm1 : (permAtAngle pts (sampleAngles hm_pos α s.1))[l]! % n =
          (permAtAngle pts (sampleAngles hm_pos α s.1))[l]! := Nat.mod_eq_of_lt hlt_l
      have hm2 : (permAtAngle pts (sampleAngles hm_pos α s.1))[l + 1]! % n =
          (permAtAngle pts (sampleAngles hm_pos α s.1))[l + 1]! := Nat.mod_eq_of_lt hlt_l1
      rw [hm1, hm2,
        permAtAngle_getElem!_eq pts _ (show l < n by omega),
        permAtAngle_getElem!_eq pts _ hl1_lt] at hfin
      exact absurd (Fin.ext_iff.mp ((rotOrderEquiv pts _).injective (Fin.ext hfin))) (by simp)
    have hrot_ab : rotX (α s) (pts a) = rotX (α s) (pts b) :=
      (hstep_same_block_iff s l (l + 1) (by omega) hl1_lt).mpr
        ⟨(l, l + 1), by simp [hsingle], le_rfl, le_rfl⟩
    have hcrit_ab : critAngle (pts b - pts a) = α s :=
      ((rotX_eq_zero_iff_eq_critAngle (sub_ne_zero.mpr (hpts_inj.ne hab.symm))
        (le_of_lt (hα_pos s)) (hα_lt_pi s)).mp (by rw [rotX_sub, hrot_ab, sub_self])).symm
    apply hP₀_no_single
      (Projectivization.mk ℝ (pts b - pts a) (sub_ne_zero.mpr (hpts_inj.ne hab.symm)))
    rw [singlyDetermines_iff]
    refine ⟨pts a, hpts_mem a, pts b, hpts_mem b, hpts_inj.ne hab, rfl,
      fun p' hp' q' hq' hpq' hdir ↦ ?_⟩
    rcases Finset.mem_image.mp (hpts_img ▸ hp') with ⟨a', _, rfl⟩
    rcases Finset.mem_image.mp (hpts_img ▸ hq') with ⟨b', _, rfl⟩
    have hab' : a' ≠ b' := fun h ↦ hpq' (h ▸ rfl)
    have hpar : AreParallelVec (pts b' - pts a') (pts b - pts a) :=
      (projectivization_mk_eq_iff_areParallelVec _ _ _ _).mp hdir
    have hcrit' : critAngle (pts b' - pts a') = α s :=
      ((critAngle_eq_iff_areParallelVec (sub_ne_zero.mpr (hpts_inj.ne hab'.symm))
        (sub_ne_zero.mpr (hpts_inj.ne hab.symm))).mpr hpar).trans hcrit_ab
    have hrot' : rotX (α s) (pts a') = rotX (α s) (pts b') := by
      have := (rotX_eq_zero_iff_eq_critAngle (sub_ne_zero.mpr (hpts_inj.ne hab'.symm))
        (le_of_lt (hα_pos s)) (hα_lt_pi s)).mpr hcrit'.symm
      rw [rotX_sub, sub_eq_zero] at this; exact this.symm
    obtain ⟨ia, hia_lt, hia_eq⟩ := permAtAngle_index_of_lt pts (sampleAngles hm_pos α s.1) a'.2
    obtain ⟨ib, hib_lt, hib_eq⟩ := permAtAngle_index_of_lt pts (sampleAngles hm_pos α s.1) b'.2
    have ha'_fin : (⟨(permAtAngle pts (sampleAngles hm_pos α s.1))[ia]! % n,
        Nat.mod_lt _ (by omega)⟩ : Fin n) = a' := by ext; simp [hia_eq, Nat.mod_eq_of_lt a'.2]
    have hb'_fin : (⟨(permAtAngle pts (sampleAngles hm_pos α s.1))[ib]! % n,
        Nat.mod_lt _ (by omega)⟩ : Fin n) = b' := by ext; simp [hib_eq, Nat.mod_eq_of_lt b'.2]
    rcases lt_or_gt_of_ne (fun h : ia = ib ↦ hab' (Fin.ext (hia_eq.symm.trans (h ▸ hib_eq)))) with
      hlt | hgt
    · obtain ⟨lr, hlr, _, _⟩ := (hstep_same_block_iff s ia ib hlt hib_lt).mp (by
        rw [ha'_fin, hb'_fin]; exact hrot')
      simp only [hsingle, List.mem_singleton] at hlr; subst hlr
      have hia_l : ia = l := by omega
      have hib_l1 : ib = l + 1 := by omega
      subst hia_l hib_l1; rw [← ha'_fin, ← hb'_fin]; exact Or.inl ⟨rfl, rfl⟩
    · obtain ⟨lr, hlr, _, _⟩ := (hstep_same_block_iff s ib ia hgt hia_lt).mp (by
        rw [ha'_fin, hb'_fin]; exact hrot'.symm)
      simp only [hsingle, List.mem_singleton] at hlr; subst hlr
      have hib_l : ib = l := by omega
      have hia_l1 : ia = l + 1 := by omega
      subst hib_l hia_l1; rw [← ha'_fin, ← hb'_fin]; exact Or.inr ⟨rfl, rfl⟩
  have hstep_app : ∀ s : Fin m,
      isApplicable (permAtAngle pts (sampleAngles hm_pos α s.1)) (stepVec s) := by
    intro s lr hlr k hk
    have hlr_b := (hstep_valid s).2.2 lr hlr
    obtain ⟨j', hj'_lt, hj'_eq⟩ := List.mem_iff_getElem.mp hk
    rw [List.length_drop, List.length_range] at hj'_lt
    rw [List.getElem_drop, List.getElem_range] at hj'_eq
    have hk_lt_n : k + 1 < n := by omega
    have hlt_y := hstep_rotY_lt s k (k + 1) (by omega) hk_lt_n ⟨lr, hlr, by omega, by omega⟩
    set a : Fin n := ⟨(permAtAngle pts (sampleAngles hm_pos α s.1))[k]! % n,
      Nat.mod_lt _ (Nat.zero_lt_of_lt hk_lt_n)⟩
    set b : Fin n := ⟨(permAtAngle pts (sampleAngles hm_pos α s.1))[k + 1]! % n,
      Nat.mod_lt _ (Nat.zero_lt_of_lt hk_lt_n)⟩
    have hrotX0 : rotX (α s) (pts b - pts a) = 0 := by
      rw [rotX_sub, (hstep_same_block_iff s k (k + 1) (by omega) hk_lt_n).mpr
        ⟨lr, hlr, by omega, by omega⟩, sub_self]
    have hy := sin_mul_rotY_eq (α s) (pts b - pts a)
    rw [hrotX0, mul_zero, sub_zero] at hy
    have hsin_α : 0 < Real.sin (α s) := Real.sin_pos_of_pos_of_lt_pi (hα_pos s) (hα_lt_pi s)
    have hrotY_pos : 0 < rotY (α s) (pts b - pts a) := by rw [rotY_sub]; linarith
    have hu0_pos : 0 < (pts b - pts a) 0 := by nlinarith
    have hab_lt : a < b := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · simp [heq] at hu0_pos
      · have := hpts_x_mono hgt; simp only [PiLp.sub_apply] at hu0_pos; linarith
    have hka := permAtAngle_getElem!_lt pts (sampleAngles hm_pos α s.1) (show k < n by omega)
    have hkb := permAtAngle_getElem!_lt pts (sampleAngles hm_pos α s.1) hk_lt_n
    simp only [a, b, Fin.lt_def] at hab_lt
    have hm1 : (permAtAngle pts (sampleAngles hm_pos α s.1))[k]! % n =
        (permAtAngle pts (sampleAngles hm_pos α s.1))[k]! := Nat.mod_eq_of_lt hka
    have hm2 : (permAtAngle pts (sampleAngles hm_pos α s.1))[k + 1]! % n =
        (permAtAngle pts (sampleAngles hm_pos α s.1))[k + 1]! := Nat.mod_eq_of_lt hkb
    rwa [hm1, hm2] at hab_lt
  have hstep_trans : ∀ s : Fin m,
      applyFlipVector (permAtAngle pts (sampleAngles hm_pos α s.1)) (stepVec s) =
        permAtAngle pts (sampleAngles hm_pos α (s.1 + 1)) := by
    intro s
    have hperm_s :=
      applyFlipVector_perm (hstep_valid s) (permAtAngle pts (sampleAngles hm_pos α s.1))
    refine eq_permAtAngle_of_strictMono pts (sampleAngles hm_pos α (s.1 + 1))
      (hperm_s.length_eq.trans (permAtAngle_length pts _))
      (hperm_s.nodup_iff.mpr (permAtAngle_nodup pts _))
      (fun k hk ↦ (permAtAngle_mem_iff pts _ k).mp (hperm_s.mem_iff.mp hk))
      (fun i j hij hj ↦ ?_)
    have hlen_s : (permAtAngle pts (sampleAngles hm_pos α s.1)).length = n :=
      permAtAngle_length pts _
    rw [applyFlipVector_getElem! (hstep_valid s) hlen_s (by omega),
      applyFlipVector_getElem! (hstep_valid s) hlen_s hj]
    set fi := flipIndex (stepVec s) i
    set fj := flipIndex (stepVec s) j
    have hfi_lt : fi < n := flipIndex_lt (hstep_valid s) (by omega)
    have hfj_lt : fj < n := flipIndex_lt (hstep_valid s) hj
    have hfi_inv : flipIndex (stepVec s) fi = i := flipIndex_invol (hstep_valid s) i
    have hfj_inv : flipIndex (stepVec s) fj = j := flipIndex_invol (hstep_valid s) j
    set a : Fin n := ⟨(permAtAngle pts (sampleAngles hm_pos α s.1))[fi]! % n,
      Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩
    set b : Fin n := ⟨(permAtAngle pts (sampleAngles hm_pos α s.1))[fj]! % n,
      Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩
    have hfi_ne_fj : fi ≠ fj := fun heq ↦ by
      have := congrArg (flipIndex (stepVec s)) heq; omega
    have hab : a ≠ b := by
      intro hfin
      simp only [a, b, Fin.mk.injEq] at hfin
      have h1 := permAtAngle_getElem!_lt pts (sampleAngles hm_pos α s.1) hfi_lt
      have h2 := permAtAngle_getElem!_lt pts (sampleAngles hm_pos α s.1) hfj_lt
      have hm1 : (permAtAngle pts (sampleAngles hm_pos α s.1))[fi]! % n =
          (permAtAngle pts (sampleAngles hm_pos α s.1))[fi]! := Nat.mod_eq_of_lt h1
      have hm2 : (permAtAngle pts (sampleAngles hm_pos α s.1))[fj]! % n =
          (permAtAngle pts (sampleAngles hm_pos α s.1))[fj]! := Nat.mod_eq_of_lt h2
      rw [hm1, hm2,
        permAtAngle_getElem!_eq pts _ hfi_lt, permAtAngle_getElem!_eq pts _ hfj_lt] at hfin
      exact hfi_ne_fj (Fin.ext_iff.mp ((rotOrderEquiv pts _).injective (Fin.ext hfin)))
    by_cases hsame : rotX (α s) (pts a) = rotX (α s) (pts b)
    · have hfj_lt_fi : fj < fi := by
        rcases lt_or_gt_of_ne hfi_ne_fj with hlt | hgt
        · exfalso
          obtain ⟨lr, hlr, hfi1, hfj2⟩ := (hstep_same_block_iff s fi fj hlt hfj_lt).mp hsame
          have hfi_eq := flipIndex_eq_sub_of_mem (hstep_valid s).2.1 hlr ⟨hfi1, by omega⟩
          have hfj_eq := flipIndex_eq_sub_of_mem (hstep_valid s).2.1 hlr ⟨by omega, hfj2⟩
          omega
        · exact hgt
      have hlt_before := hperm_samp_strict s.1 (Nat.le_of_lt s.2) fj fi hfj_lt_fi hfi_lt
      have hrotX0 : rotX (α s) (pts a - pts b) = 0 := by rw [rotX_sub, hsame, sub_self]
      have hu0_pos : 0 < (pts a - pts b) 0 := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt_x
        · exact hab (hpts_x_mono.injective (by simp only [PiLp.sub_apply] at heq; linarith)).symm
        · have hcrit_ba : critAngle (pts b - pts a) = α s :=
            ((rotX_eq_zero_iff_eq_critAngle (sub_ne_zero.mpr (hpts_inj.ne hab.symm))
              (le_of_lt (hα_pos s)) (hα_lt_pi s)).mp (by rw [rotX_sub, hsame, sub_self])).symm
          have hpos_ba := rotX_pos_of_lt_critAngle (show 0 < (pts b - pts a) 0 by
            simp only [PiLp.sub_apply] at hlt_x ⊢; linarith)
            (sampleAngles_bounds hm_pos hα_pos hα_lt_pi (Nat.le_of_lt s.2)).1
            (hcrit_ba ▸ sampleAngles_lt_angle hm_pos hα_pos hα_mono s)
          rw [rotX_sub] at hpos_ba; linarith
      have hcrit_ab : critAngle (pts a - pts b) = α s :=
        ((rotX_eq_zero_iff_eq_critAngle (sub_ne_zero.mpr (hpts_inj.ne hab))
          (le_of_lt (hα_pos s)) (hα_lt_pi s)).mp hrotX0).symm
      have hneg := rotX_neg_of_critAngle_lt hu0_pos
        (hcrit_ab ▸ angle_lt_sampleAngles_succ hm_pos hα_lt_pi hα_mono s)
        (sampleAngles_bounds hm_pos hα_pos hα_lt_pi (show s.1 + 1 ≤ m by omega)).2
      rw [rotX_sub] at hneg; linarith
    · have hfi_lt_fj : fi < fj := by
        have hnot_same : ∀ lr ∈ stepVec s, ¬ (lr.1 ≤ fi ∧ fi ≤ lr.2 ∧ lr.1 ≤ fj ∧ fj ≤ lr.2) := by
          rintro lr hlr ⟨h1, h2, h3, h4⟩
          rcases lt_or_gt_of_ne hfi_ne_fj with hlt | hgt
          · exact hsame ((hstep_same_block_iff s fi fj hlt hfj_lt).mpr ⟨lr, hlr, h1, h4⟩)
          · exact hsame ((hstep_same_block_iff s fj fi hgt hfi_lt).mpr ⟨lr, hlr, h3, h2⟩).symm
        have hiff := flipIndex_lt_iff_of_not_same_block (hstep_valid s) hfi_lt hfj_lt hnot_same
        rw [hfi_inv, hfj_inv] at hiff
        exact hiff.mp hij
      have hlt_at_α : rotX (α s) (pts a) < rotX (α s) (pts b) := by
        have hle := List.pairwise_iff_getElem.mp (hstep_keys_mono s) fi fj
          (by simp [hlen_s, hfi_lt]) (by simp [hlen_s, hfj_lt]) hfi_lt_fj
        simp only [List.getElem_map,
          ← getElem!_pos (permAtAngle pts (sampleAngles hm_pos α s.1)) fi
            (by rw [hlen_s]; exact hfi_lt),
          ← getElem!_pos (permAtAngle pts (sampleAngles hm_pos α s.1)) fj
            (by rw [hlen_s]; exact hfj_lt)] at hle
        exact lt_of_le_of_ne hle hsame
      have hne_α : critAngle (pts a - pts b) ≠ α s := fun hcrit ↦ by
        have h0 := rotX_critAngle (pts a - pts b); rw [hcrit, rotX_sub] at h0; linarith
      have hiff := hno_crit_away hab.symm
        (le_of_lt (sampleAngles_lt_angle hm_pos hα_pos hα_mono s))
        (le_of_lt (angle_lt_sampleAngles_succ hm_pos hα_lt_pi hα_mono s))
        le_rfl hne_α
      have h2 := hiff.mp (by rw [rotX_sub]; linarith)
      rw [rotX_sub] at h2; linarith
  have hperm_at_step : ∀ s : ℕ, s ≤ m →
      permAtSeqStep n seq s = permAtAngle pts (sampleAngles hm_pos α s) := by
    intro s
    induction s with
    | zero =>
      intro _
      simp only [permAtSeqStep, List.take_zero, applyFlipSeq_def, List.foldl_nil, sampleAngles,
        ↓reduceDIte]
      refine eq_permAtAngle_of_strictMono pts 0 (by simp [initialPermList_def])
        List.nodup_range (fun k hk ↦ List.mem_range.mp hk) (fun i j hij hj ↦ ?_)
      simp only [initialPermList_def, getElem!_pos (List.range n) i (by simp; omega),
        getElem!_pos (List.range n) j (by simp; omega), List.getElem_range]
      have hmi : (⟨i % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ : Fin n) = ⟨i, by omega⟩ := by
        ext; exact Nat.mod_eq_of_lt (by omega)
      have hmj : (⟨j % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ : Fin n) = ⟨j, hj⟩ := by
        ext; exact Nat.mod_eq_of_lt hj
      rw [hmi, hmj]
      simp only [rotX_apply, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero]
      exact hpts_x_mono (show i < j by omega)
    | succ s ih =>
      intro hs
      have htake : seq.take (s + 1) = seq.take s ++ [stepVec ⟨s, by omega⟩] := by
        have hlen : s < seq.length := by simp [seq]; omega
        rw [List.take_add_one, List.getElem?_eq_getElem hlen]; simp [seq]
      simp only [permAtSeqStep, htake, applyFlipSeq_def, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      change applyFlipVector (permAtSeqStep n seq s) (stepVec ⟨s, by omega⟩) = _
      rw [ih (by omega), hstep_trans ⟨s, by omega⟩]
  have hperm_m_final : permAtAngle pts (sampleAngles hm_pos α m) = finalPermList n := by
    symm
    refine eq_permAtAngle_of_strictMono pts (sampleAngles hm_pos α m) (by simp [finalPermList_def])
      (List.nodup_reverse.mpr List.nodup_range)
      (fun k hk ↦ List.mem_range.mp (List.mem_reverse.mp hk))
      (fun i j hij hj ↦ ?_)
    have hfin_i : (finalPermList n)[i]! = n - 1 - i := by
      rw [finalPermList_def, getElem!_pos _ i (by simp; omega), List.getElem_reverse]
      simp only [List.length_range, List.getElem_range]
    have hfin_j : (finalPermList n)[j]! = n - 1 - j := by
      rw [finalPermList_def, getElem!_pos _ j (by simp; omega), List.getElem_reverse]
      simp only [List.length_range, List.getElem_range]
    simp only [hfin_i, hfin_j]
    have hmi : (⟨(n - 1 - i) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ : Fin n) =
        ⟨n - 1 - i, by omega⟩ := by ext; exact Nat.mod_eq_of_lt (by omega)
    have hmj : (⟨(n - 1 - j) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ : Fin n) =
        ⟨n - 1 - j, by omega⟩ := by ext; exact Nat.mod_eq_of_lt (by omega)
    rw [hmi, hmj]
    set a : Fin n := ⟨n - 1 - i, by omega⟩
    set b : Fin n := ⟨n - 1 - j, by omega⟩
    have hba : b < a := show n - 1 - j < n - 1 - i by omega
    obtain ⟨t, ht⟩ := hcrit_mem b a (ne_of_lt hba)
    have ht_lt_θm : critAngle (pts a - pts b) < sampleAngles hm_pos α m := by
      have h1 := angle_lt_sampleAngles_succ hm_pos hα_lt_pi hα_mono t
      have h2 := sampleAngles_mono hm_pos hα_pos hα_lt_pi hα_mono (show t.1 + 1 ≤ m by omega) le_rfl
      linarith
    have hneg := rotX_neg_of_critAngle_lt
      (show 0 < (pts a - pts b) 0 by have := hpts_x_mono hba; simp only [PiLp.sub_apply]; linarith)
      ht_lt_θm (sampleAngles_bounds hm_pos hα_pos hα_lt_pi le_rfl).2
    rw [rotX_sub] at hneg; linarith
  have hlen_seq : seq.length = m := by simp [seq]
  refine ⟨θ₀, seq, ?_, pts, ⟨hpts_x_mono, ?_⟩, hpts_img⟩
  · rw [isValidHalfTurnSeq_def, isValidHalfTurnSeqFrom_iff_steps]
    refine ⟨?_, fun s hs ↦ ?_, ?_⟩
    · simp only [seq, List.mem_map, List.mem_finRange, true_and]
      rintro _ ⟨s, rfl⟩
      exact ⟨hstep_valid s, hstep_no_single s⟩
    · have hs' : s < m := hlen_seq ▸ hs
      have hget : seq[s]! = stepVec ⟨s, hs'⟩ := by
        rw [getElem!_pos seq s hs]; simp [seq]
      change isApplicable (permAtSeqStep n seq s) seq[s]!
      rw [hperm_at_step s (Nat.le_of_lt hs'), hget]
      exact hstep_app ⟨s, hs'⟩
    · rw [← List.take_length (l := seq), hlen_seq, ← permAtSeqStep_def,
        hperm_at_step m le_rfl, hperm_m_final]
  · let α' : Fin seq.length → ℝ := fun s ↦ α ⟨s.1, hlen_seq ▸ s.2⟩
    refine ⟨α', fun s ↦ hα_pos _, fun s ↦ hα_lt_pi _,
      fun s₁ s₂ hs ↦ hα_mono hs,
      fun i j hij ↦ ?_, fun s i j hij hj ↦ ?_⟩
    · obtain ⟨t, ht⟩ := hcrit_mem i j hij
      exact ⟨⟨t.1, hlen_seq.symm ▸ t.2⟩, by simp [α', ht]⟩
    · have hperm_eq : permAtSeqStep n seq s.1 = permAtAngle pts (sampleAngles hm_pos α s.1) :=
        hperm_at_step s.1 (by omega)
      have hseq_eq : seq[s.1]! = stepVec ⟨s.1, hlen_seq ▸ s.2⟩ := by
        rw [getElem!_pos seq s.1 s.2]; simp [seq]
      dsimp only
      have h1 : (⟨(permAtSeqStep n seq s.1)[i]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ :
          Fin n) = ⟨(permAtAngle pts (sampleAngles hm_pos α s.1))[i]! % n,
          Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ := by ext; simp [hperm_eq]
      have h2 : (⟨(permAtSeqStep n seq s.1)[j]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ :
          Fin n) = ⟨(permAtAngle pts (sampleAngles hm_pos α s.1))[j]! % n,
          Nat.mod_lt _ (Nat.zero_lt_of_lt hj)⟩ := by ext; simp [hperm_eq]
      rw [h1, h2, hseq_eq]
      exact ⟨hstep_same_block_iff ⟨s.1, hlen_seq ▸ s.2⟩ i j hij hj,
        hstep_rotY_lt ⟨s.1, hlen_seq ▸ s.2⟩ i j hij hj⟩

end GeometricExtraction

end Papers.arxiv_2610_38864
