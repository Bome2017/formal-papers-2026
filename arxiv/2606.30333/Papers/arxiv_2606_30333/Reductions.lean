module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debraj Banerjee, Santanu Mahapatra, Kunal N. Chaudhury,
"Local-Minima-Preserving Continuous Relaxation of Ising Problems",
arXiv:2606.30333 (v1), https://arxiv.org/abs/2606.30333.
Original paper copyright (c) 2026 by the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2606_30333.IsingModel

/-!
# Homogeneous Ising Reduction, MAX-CUT / GW-SDP, and Number Partitioning

Combinatorial reductions and semidefinite relaxation bounds connecting external-field Ising models,
MAX-CUT, Goemans–Williamson SDP feasibility, and the Number Partitioning Problem (NPP) to the
homogeneous Ising formulation (in `namespace Papers.arxiv_2606_30333`):

1. Augmentation of an `n`-spin external-field Ising model `(J, h)` to an `(n + 1)`-spin
   homogeneous Ising coupling matrix `Papers.arxiv_2606_30333.homCouplingMatrix`, preserving
   coupling structure and global minima
   (`Papers.arxiv_2606_30333.isingExtEnergy_min_of_homCouplingMatrix_min`).
2. Spin-cut bijection (`Papers.arxiv_2606_30333.cutSpin`, `Papers.arxiv_2606_30333.spinToCut`),
   the weighted graph cut value `Papers.arxiv_2606_30333.cutValue`, `SimpleGraph` weighted
   adjacency matrices, the exact Ising energy equivalence
   `Papers.arxiv_2606_30333.cutValue_eq_sub_isingEnergy`, one-flip cut optimality, and the GW-SDP
   relaxation lower bound `Papers.arxiv_2606_30333.gwSdp_le_spin_quad`.
3. Number Partitioning discriminant `Papers.arxiv_2606_30333.nppDiscriminant`, NPP coupling
   matrix `Papers.arxiv_2606_30333.nppCoupling`, exact squared-discriminant identity, and
   one-element exchange optimality `Papers.arxiv_2606_30333.isOneFlipLocalMin_npp_iff`.

## Main declarations

- `Papers.arxiv_2606_30333.homCouplingMatrix`,
  `Papers.arxiv_2606_30333.isCouplingMatrix_homCouplingMatrix`,
  `Papers.arxiv_2606_30333.isingEnergy_homCouplingMatrix_snoc`,
  `Papers.arxiv_2606_30333.isingExtEnergy_smul_eq_isingEnergy_hom`,
  `Papers.arxiv_2606_30333.isingExtEnergy_min_of_homCouplingMatrix_min`,
  `Papers.arxiv_2606_30333.isingEnergy_hom_min_of_isingExtEnergy_min`.
- `Papers.arxiv_2606_30333.cutSpin`, `Papers.arxiv_2606_30333.spinToCut`,
  `Papers.arxiv_2606_30333.cutValue`, `Papers.arxiv_2606_30333.graphAdjacencyMatrix`,
  `Papers.arxiv_2606_30333.cutValue_eq_sub_isingEnergy`,
  `Papers.arxiv_2606_30333.isOneFlipLocalMin_maxCut_iff`.
- `Papers.arxiv_2606_30333.dotProduct_mulVec_eq_trace_mul_vecMulVec`,
  `Papers.arxiv_2606_30333.IsGWSdpFeasible`,
  `Papers.arxiv_2606_30333.isGWSdpFeasible_vecMulVec_self`,
  `Papers.arxiv_2606_30333.gwSdp_le_spin_quad`,
  `Papers.arxiv_2606_30333.cutValue_le_gwSdp_bound`.
- `Papers.arxiv_2606_30333.nppDiscriminant`, `Papers.arxiv_2606_30333.nppCoupling`,
  `Papers.arxiv_2606_30333.isCouplingMatrix_nppCoupling`,
  `Papers.arxiv_2606_30333.nppDiscriminant_sq_eq`,
  `Papers.arxiv_2606_30333.isOneFlipLocalMin_npp_iff`.

## Source correspondence

- `\label{rem:hom_ising}`, Appendix A.
- `\label{eq:maxcut}`, Appendix C.
- `\label{eq:npp}`, `\label{eq:ising_npp_J}`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2606_30333

/-! ### Reduction of external-field Ising models to homogeneous Ising models -/

section HomogeneousReduction

variable {n : ℕ}

/-- Augmented `(n + 1) × (n + 1)` homogeneous coupling matrix absorbing the external field `h`:
top-left `J`, last column/row `h`, and bottom-right entry `0`. -/
def homCouplingMatrix (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases 0 h j) (fun i' ↦ Fin.lastCases (h i') (J i') j) i

/-- Definitional formula for `homCouplingMatrix`. -/
theorem homCouplingMatrix_def (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) :
    homCouplingMatrix J h = Matrix.of fun i j ↦
      Fin.lastCases (Fin.lastCases 0 h j) (fun i' ↦ Fin.lastCases (h i') (J i') j) i := rfl

@[simp, grind =]
theorem homCouplingMatrix_castSucc_castSucc (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ)
    (i j : Fin n) :
    homCouplingMatrix J h i.castSucc j.castSucc = J i j := by
  simp [homCouplingMatrix_def]

@[simp, grind =]
theorem homCouplingMatrix_castSucc_last (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ)
    (i : Fin n) :
    homCouplingMatrix J h i.castSucc (Fin.last n) = h i := by
  simp [homCouplingMatrix_def]

@[simp, grind =]
theorem homCouplingMatrix_last_castSucc (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ)
    (j : Fin n) :
    homCouplingMatrix J h (Fin.last n) j.castSucc = h j := by
  simp [homCouplingMatrix_def]

@[simp, grind =]
theorem homCouplingMatrix_last_last (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) :
    homCouplingMatrix J h (Fin.last n) (Fin.last n) = 0 := by
  simp [homCouplingMatrix_def]

/-- Augmentation preserves `IsCouplingMatrix`. -/
theorem isCouplingMatrix_homCouplingMatrix {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsCouplingMatrix J) (h : Fin n → ℝ) : IsCouplingMatrix (homCouplingMatrix J h) := by
  refine ⟨?_, fun i ↦ Fin.lastCases (by simp) (fun i' ↦ by simp [hJ.diag_zero i']) i⟩
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j' => simp
  | cast i' =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j' => simpa using (hJ.apply_comm i' j').symm

/-- Expansion of the augmented homogeneous Ising energy on `Fin.snoc s t`. -/
theorem isingEnergy_homCouplingMatrix_snoc (J : Matrix (Fin n) (Fin n) ℝ) (h s : Fin n → ℝ)
    (t : ℝ) :
    isingEnergy (homCouplingMatrix J h) (Fin.snoc s t) =
      -(1 / 2 : ℝ) * (s ⬝ᵥ (J *ᵥ s)) - t * (h ⬝ᵥ s) := by
  have hquad : Fin.snoc s t ⬝ᵥ (homCouplingMatrix J h *ᵥ Fin.snoc s t) =
      s ⬝ᵥ (J *ᵥ s) + 2 * t * (h ⬝ᵥ s) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      homCouplingMatrix_castSucc_castSucc, homCouplingMatrix_castSucc_last,
      homCouplingMatrix_last_castSucc, homCouplingMatrix_last_last, zero_mul, add_zero]
    have hcross : (∑ i : Fin n, s i * (∑ j : Fin n, J i j * s j + h i * t)) =
        (∑ i : Fin n, s i * ∑ j : Fin n, J i j * s j) + t * ∑ i : Fin n, h i * s i := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hlast : t * ∑ j : Fin n, h j * s j = t * ∑ j : Fin n, h j * s j := rfl
    rw [hcross, hlast]
    ring
  rw [isingEnergy_def, hquad]
  ring

/-- Exact energy equivalence `E(t • s) = E_hom(Fin.snoc s t)` whenever `t ∈ {-1, 1}`. -/
theorem isingExtEnergy_smul_eq_isingEnergy_hom (J : Matrix (Fin n) (Fin n) ℝ) (h s : Fin n → ℝ)
    {t : ℝ} (ht : t = 1 ∨ t = -1) :
    isingExtEnergy J h (t • s) = isingEnergy (homCouplingMatrix J h) (Fin.snoc s t) := by
  have ht2 : t ^ 2 = 1 := by rcases ht with rfl | rfl <;> norm_num
  rw [isingExtEnergy_def, isingEnergy_homCouplingMatrix_snoc]
  have hquad : (t • s) ⬝ᵥ (J *ᵥ (t • s)) = t ^ 2 * (s ⬝ᵥ (J *ᵥ s)) := by
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  have hlin : h ⬝ᵥ (t • s) = t * (h ⬝ᵥ s) := by
    simp only [dotProduct_smul, smul_eq_mul]
  rw [hquad, hlin, ht2, one_mul]

/-- **Homogeneous ground-state reduction**: if `σ₀` minimizes
`isingEnergy (homCouplingMatrix J h)` over `{-1, 1}^{n+1}`, then `t₀ • s₀` (with
`s₀ = Fin.init σ₀` and `t₀ = σ₀ (Fin.last n)`) minimizes `isingExtEnergy J h` over `{-1, 1}^n`. -/
theorem isingExtEnergy_min_of_homCouplingMatrix_min (J : Matrix (Fin n) (Fin n) ℝ)
    (h : Fin n → ℝ) {σ₀ : Fin (n + 1) → ℝ} (hσ₀ : Optimization.Qubo.IsIsingSpinVec σ₀)
    (hmin : ∀ σ, Optimization.Qubo.IsIsingSpinVec σ →
      isingEnergy (homCouplingMatrix J h) σ₀ ≤ isingEnergy (homCouplingMatrix J h) σ) :
    Optimization.Qubo.IsIsingSpinVec (σ₀ (Fin.last n) • Fin.init σ₀) ∧
      ∀ s, Optimization.Qubo.IsIsingSpinVec s →
        isingExtEnergy J h (σ₀ (Fin.last n) • Fin.init σ₀) ≤ isingExtEnergy J h s := by
  let t₀ : ℝ := σ₀ (Fin.last n)
  let s₀ : Fin n → ℝ := Fin.init σ₀
  have ht₀ : t₀ = 1 ∨ t₀ = -1 := hσ₀ (Fin.last n)
  have hs₀ : Optimization.Qubo.IsIsingSpinVec s₀ := fun i ↦ hσ₀ i.castSucc
  have hsnoc : Fin.snoc s₀ t₀ = σ₀ := Fin.snoc_init_self σ₀
  have hspin : Optimization.Qubo.IsIsingSpinVec (t₀ • s₀) := fun i ↦ by
    rcases ht₀ with h1 | hm1 <;> rcases hs₀ i with h2 | hm2
    · left; simp [h1, h2]
    · right; simp [h1, hm2]
    · right; simp [hm1, h2]
    · left; simp [hm1, hm2]
  refine ⟨hspin, fun s hs ↦ ?_⟩
  have hs1 : Optimization.Qubo.IsIsingSpinVec (Fin.snoc s (1 : ℝ)) := fun i ↦
    Fin.lastCases (Or.inl (by simp)) (fun i' ↦ by simpa using hs i') i
  have h1 : isingExtEnergy J h (t₀ • s₀) = isingEnergy (homCouplingMatrix J h) σ₀ := by
    rw [isingExtEnergy_smul_eq_isingEnergy_hom J h s₀ ht₀, hsnoc]
  have h2 : isingExtEnergy J h s = isingEnergy (homCouplingMatrix J h) (Fin.snoc s (1 : ℝ)) := by
    simpa only [one_smul] using
      isingExtEnergy_smul_eq_isingEnergy_hom J h s (Or.inl rfl)
  rw [h1, h2]
  exact hmin _ hs1

/-- **Converse ground-state reduction**: if `s₀` minimizes `isingExtEnergy J h` over `{-1, 1}^n`,
then `Fin.snoc s₀ 1` minimizes `isingEnergy (homCouplingMatrix J h)` over `{-1, 1}^{n+1}`. -/
theorem isingEnergy_hom_min_of_isingExtEnergy_min (J : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ)
    {s₀ : Fin n → ℝ} (hs₀ : Optimization.Qubo.IsIsingSpinVec s₀)
    (hmin : ∀ s, Optimization.Qubo.IsIsingSpinVec s →
      isingExtEnergy J h s₀ ≤ isingExtEnergy J h s) :
    Optimization.Qubo.IsIsingSpinVec (Fin.snoc s₀ (1 : ℝ)) ∧
      ∀ σ, Optimization.Qubo.IsIsingSpinVec σ →
        isingEnergy (homCouplingMatrix J h) (Fin.snoc s₀ (1 : ℝ)) ≤
          isingEnergy (homCouplingMatrix J h) σ := by
  have hspin : Optimization.Qubo.IsIsingSpinVec (Fin.snoc s₀ (1 : ℝ)) := fun i ↦
    Fin.lastCases (Or.inl (by simp)) (fun i' ↦ by simpa using hs₀ i') i
  refine ⟨hspin, fun σ hσ ↦ ?_⟩
  let t : ℝ := σ (Fin.last n)
  let s : Fin n → ℝ := Fin.init σ
  have ht : t = 1 ∨ t = -1 := hσ (Fin.last n)
  have hs : Optimization.Qubo.IsIsingSpinVec s := fun i ↦ hσ i.castSucc
  have hts : Optimization.Qubo.IsIsingSpinVec (t • s) := fun i ↦ by
    rcases ht with h1 | hm1 <;> rcases hs i with h2 | hm2
    · left; simp [h1, h2]
    · right; simp [h1, hm2]
    · right; simp [hm1, h2]
    · left; simp [hm1, hm2]
  have h1 : isingEnergy (homCouplingMatrix J h) (Fin.snoc s₀ (1 : ℝ)) = isingExtEnergy J h s₀ := by
    simpa only [one_smul] using
      (isingExtEnergy_smul_eq_isingEnergy_hom J h s₀ (Or.inl rfl)).symm
  have h2 : isingEnergy (homCouplingMatrix J h) σ = isingExtEnergy J h (t • s) := by
    rw [← Fin.snoc_init_self σ]
    exact (isingExtEnergy_smul_eq_isingEnergy_hom J h s ht).symm
  rw [h1, h2]
  exact hmin _ hts

end HomogeneousReduction

/-! ### Spin-cut encoding, MAX-CUT reduction, and GW-SDP relaxation -/

section MaxCutAndSdp

variable {n : ℕ}

/-- Spin encoding of a vertex subset `A ⊆ Fin n`: `+1` on `A` and `-1` on `Aᶜ`. -/
def cutSpin (A : Finset (Fin n)) : Fin n → ℝ := fun i ↦ if i ∈ A then 1 else -1

/-- Definitional formula for `cutSpin`. -/
theorem cutSpin_def (A : Finset (Fin n)) :
    cutSpin A = fun i ↦ if i ∈ A then 1 else -1 := rfl

@[simp, grind =]
theorem cutSpin_apply (A : Finset (Fin n)) (i : Fin n) :
    cutSpin A i = if i ∈ A then 1 else -1 := rfl

/-- `cutSpin A` is always an Ising spin vector. -/
theorem isIsingSpinVec_cutSpin (A : Finset (Fin n)) :
    Optimization.Qubo.IsIsingSpinVec (cutSpin A) := fun i ↦ by
  rw [cutSpin_apply]
  split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Subset recovered from a spin vector `s` by taking coordinates equal to `1`. -/
noncomputable def spinToCut (s : Fin n → ℝ) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ s i = 1

/-- Definitional formula for `spinToCut`. -/
theorem spinToCut_def (s : Fin n → ℝ) :
    spinToCut s = by classical exact Finset.univ.filter fun i ↦ s i = 1 := rfl

@[simp]
theorem spinToCut_cutSpin (A : Finset (Fin n)) : spinToCut (cutSpin A) = A := by
  classical
  ext i
  rw [spinToCut_def, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, cutSpin_apply]
  split_ifs with hi
  · simp [hi]
  · simp only [hi, iff_false]
    norm_num

/-- Recovering an Ising spin vector from its induced cut subset. -/
theorem cutSpin_spinToCut {s : Fin n → ℝ} (hs : Optimization.Qubo.IsIsingSpinVec s) :
    cutSpin (spinToCut s) = s := by
  classical
  ext i
  rw [cutSpin_apply, spinToCut_def]
  split_ifs with hi
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi.symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hs i with h1 | hm1
    · exact absurd h1 hi
    · exact hm1.symm

/-- Toggling vertex `i` in `A` (`symmDiff A {i}`) equals flipping spin `i` in `cutSpin A`. -/
theorem cutSpin_symmDiff_singleton (A : Finset (Fin n)) (i : Fin n) :
    cutSpin (symmDiff A {i}) = flipSpin (cutSpin A) i := by
  ext j
  by_cases hj : j = i
  · subst hj
    rw [flipSpin_apply_self, cutSpin_apply, cutSpin_apply]
    by_cases hmem : j ∈ A <;> simp [Finset.mem_symmDiff, hmem]
  · rw [flipSpin_apply_of_ne _ hj, cutSpin_apply, cutSpin_apply]
    by_cases hmem : j ∈ A <;> simp [Finset.mem_symmDiff, hmem, hj]

/-- Cut value `∑_{i ∈ A} ∑_{j ∉ A} W i j` for a weight matrix `W`. -/
def cutValue (W : Matrix (Fin n) (Fin n) ℝ) (A : Finset (Fin n)) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ Aᶜ, W i j

/-- Definitional formula for `cutValue`. -/
theorem cutValue_def (W : Matrix (Fin n) (Fin n) ℝ) (A : Finset (Fin n)) :
    cutValue W A = ∑ i ∈ A, ∑ j ∈ Aᶜ, W i j := rfl

/-- Weighted adjacency matrix induced by a `SimpleGraph (Fin n)` and weight map `w`. -/
noncomputable def graphAdjacencyMatrix (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := by
  classical exact Matrix.of fun i j ↦ if G.Adj i j then w i j else 0

/-- Definitional formula for `graphAdjacencyMatrix`. -/
theorem graphAdjacencyMatrix_def (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → ℝ) :
    graphAdjacencyMatrix G w = by
      classical exact Matrix.of fun i j ↦ if G.Adj i j then w i j else 0 := rfl

/-- For a symmetric edge-weight function on `G`, `-(1 / 2) • graphAdjacencyMatrix G w` is an
Ising coupling matrix. -/
theorem isCouplingMatrix_neg_half_graphAdjacencyMatrix (G : SimpleGraph (Fin n))
    {w : Fin n → Fin n → ℝ} (hw : ∀ i j, G.Adj i j → w i j = w j i) :
    IsCouplingMatrix (-(1 / 2 : ℝ) • graphAdjacencyMatrix G w) := by
  classical
  refine isCouplingMatrix_smul _ ⟨?_, fun i ↦ ?_⟩
  · ext i j
    simp only [graphAdjacencyMatrix_def, Matrix.transpose_apply, Matrix.of_apply]
    by_cases hadj : G.Adj j i
    · have hadj' : G.Adj i j := (G.adj_comm j i).mp hadj
      simp [hadj, hadj', hw j i hadj]
    · have hadj' : ¬ G.Adj i j := fun h ↦ hadj ((G.adj_comm i j).mp h)
      simp [hadj, hadj']
  · simp [graphAdjacencyMatrix_def]

private lemma sum_compl_add {α : Type*} [AddCommMonoid α] (A : Finset (Fin n)) (f : Fin n → α) :
    (∑ i ∈ A, f i) + (∑ i ∈ Aᶜ, f i) = ∑ i : Fin n, f i :=
  Finset.sum_add_sum_compl A f

/-- **MAX-CUT to Ising equivalence**: for any symmetric weight matrix `W`,
`cutValue W A = (1 / 4) * ∑ i, ∑ j, W i j - isingEnergy (-(1 / 2) • W) (cutSpin A)`. -/
theorem cutValue_eq_sub_isingEnergy {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (A : Finset (Fin n)) :
    cutValue W A =
      (1 / 4 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, W i j) -
        isingEnergy (-(1 / 2 : ℝ) • W) (cutSpin A) := by
  have hsymm : ∀ i j, W j i = W i j := fun i j ↦ congrFun (congrFun hW i) j
  have hcut_rev : cutValue W A = ∑ i ∈ Aᶜ, ∑ j ∈ A, W i j := by
    rw [cutValue_def, Finset.sum_comm (s := A) (t := Aᶜ) (f := fun i j ↦ W i j)]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ (hsymm i j).symm
  have hid :
      (1 / 4 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, W i j * (1 - cutSpin A i * cutSpin A j)) =
        cutValue W A := by
    have hsplit : ∀ i : Fin n,
        (∑ j : Fin n, W i j * (1 - cutSpin A i * cutSpin A j)) =
          (∑ j ∈ A, W i j * (1 - cutSpin A i * cutSpin A j)) +
            (∑ j ∈ Aᶜ, W i j * (1 - cutSpin A i * cutSpin A j)) :=
      fun i ↦ (sum_compl_add A _).symm
    have houter :
        (∑ i : Fin n, ∑ j : Fin n, W i j * (1 - cutSpin A i * cutSpin A j)) =
          (∑ i ∈ A, ∑ j ∈ Aᶜ, W i j * 2) + (∑ i ∈ Aᶜ, ∑ j ∈ A, W i j * 2) := by
      rw [← sum_compl_add A]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hsplit i]
        have hAA : ∑ j ∈ A, W i j * (1 - cutSpin A i * cutSpin A j) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [hi, hj]
        have hAc : ∑ j ∈ Aᶜ, W i j * (1 - cutSpin A i * cutSpin A j) = ∑ j ∈ Aᶜ, W i j * 2 :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hj' : j ∉ A := Finset.mem_compl.mp hj
            simp only [cutSpin_apply, hi, ↓reduceIte, hj']
            ring
        rw [hAA, zero_add, hAc]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' : i ∉ A := Finset.mem_compl.mp hi
        rw [hsplit i]
        have hAcA : ∑ j ∈ A, W i j * (1 - cutSpin A i * cutSpin A j) = ∑ j ∈ A, W i j * 2 :=
          Finset.sum_congr rfl fun j hj ↦ by
            simp only [cutSpin_apply, hi', ↓reduceIte, hj]
            ring
        have hAcAc : ∑ j ∈ Aᶜ, W i j * (1 - cutSpin A i * cutSpin A j) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hj' : j ∉ A := Finset.mem_compl.mp hj
            simp [hi', hj']
        rw [hAcA, hAcAc, add_zero]
    rw [houter]
    have h1 : ∑ i ∈ A, ∑ j ∈ Aᶜ, W i j * 2 = 2 * cutValue W A := by
      simp only [cutValue_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ i ∈ Aᶜ, ∑ j ∈ A, W i j * 2 = 2 * cutValue W A := by
      rw [hcut_rev]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2]
    ring
  have hquad :
      (1 / 4 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, W i j * (1 - cutSpin A i * cutSpin A j)) =
        (1 / 4 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, W i j) -
          isingEnergy (-(1 / 2 : ℝ) • W) (cutSpin A) := by
    have hsum_sub :
        (∑ i : Fin n, ∑ j : Fin n, W i j * (1 - cutSpin A i * cutSpin A j)) =
          (∑ i : Fin n, ∑ j : Fin n, W i j) -
            (cutSpin A ⬝ᵥ (W *ᵥ cutSpin A)) := by
      have hdot : cutSpin A ⬝ᵥ (W *ᵥ cutSpin A) =
          ∑ i : Fin n, ∑ j : Fin n, W i j * (cutSpin A i * cutSpin A j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hdot, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_sub, isingEnergy_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  exact hid.symm.trans hquad

/-- **One-flip local optimality for MAX-CUT**: for any symmetric weight matrix `W`, `cutSpin A` is
a one-flip local minimum of the MAX-CUT Ising Hamiltonian iff moving any single vertex between `A`
and `Aᶜ` cannot increase `cutValue W`. -/
theorem isOneFlipLocalMin_maxCut_iff {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (A : Finset (Fin n)) :
    IsOneFlipLocalMin (-(1 / 2 : ℝ) • W) (cutSpin A) ↔
      ∀ i : Fin n, cutValue W (symmDiff A {i}) ≤ cutValue W A := by
  constructor
  · intro hmin i
    have hs := isIsingSpinVec_cutSpin A
    have hmem : flipSpin (cutSpin A) i ∈ hammingBallOne (cutSpin A) :=
      flipSpin_mem_hammingBallOne hs i
    have hle := hmin.2 _ hmem
    rw [← cutSpin_symmDiff_singleton A i] at hle
    have hcut1 := cutValue_eq_sub_isingEnergy hW A
    have hcut2 := cutValue_eq_sub_isingEnergy hW (symmDiff A {i})
    linarith
  · intro hcut
    refine ⟨isIsingSpinVec_cutSpin A, fun s' hs' ↦ ?_⟩
    rcases (mem_hammingBallOne_iff_eq_or_flipSpin (isIsingSpinVec_cutSpin A)).mp hs' with
      rfl | ⟨i, rfl⟩
    · exact le_rfl
    · rw [← cutSpin_symmDiff_singleton A i]
      have hcut1 := cutValue_eq_sub_isingEnergy hW A
      have hcut2 := cutValue_eq_sub_isingEnergy hW (symmDiff A {i})
      linarith [hcut i]

/-- Matrix trace identity `s ⬝ᵥ (W *ᵥ s) = (W * Matrix.vecMulVec s s).trace`. -/
theorem dotProduct_mulVec_eq_trace_mul_vecMulVec (W : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n → ℝ) :
    s ⬝ᵥ (W *ᵥ s) = (W * Matrix.vecMulVec s s).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Goemans–Williamson SDP feasibility: `X` is positive semidefinite with unit diagonal
`X i i = 1`. -/
def IsGWSdpFeasible (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.PosSemidef ∧ ∀ i, X i i = 1

/-- Definitional formula for `IsGWSdpFeasible`. -/
theorem isGWSdpFeasible_def (X : Matrix (Fin n) (Fin n) ℝ) :
    IsGWSdpFeasible X = (X.PosSemidef ∧ ∀ i, X i i = 1) := rfl

@[simp, grind =]
theorem isGWSdpFeasible_iff (X : Matrix (Fin n) (Fin n) ℝ) :
    IsGWSdpFeasible X ↔ X.PosSemidef ∧ ∀ i, X i i = 1 := Iff.rfl

/-- Every spin vector `s ∈ {-1, 1}^n` lifts to a GW-SDP feasible rank-one matrix
`Matrix.vecMulVec s s`. -/
theorem isGWSdpFeasible_vecMulVec_self {s : Fin n → ℝ} (hs : Optimization.Qubo.IsIsingSpinVec s) :
    IsGWSdpFeasible (Matrix.vecMulVec s s) := by
  refine ⟨?_, fun i ↦ ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j
      simp [Matrix.vecMulVec_apply, mul_comm]
    · have hsq : star x ⬝ᵥ (Matrix.vecMulVec s s *ᵥ x) = (x ⬝ᵥ s) ^ 2 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
        calc
          ∑ i, x i * ∑ j, s i * s j * x j =
              ∑ i, ∑ j, (x i * s i) * (x j * s j) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (∑ i, x i * s i) * (∑ j, x j * s j) := (Finset.sum_mul_sum _ _ _ _).symm
          _ = (∑ i, x i * s i) ^ 2 := (sq _).symm
      rw [hsq]
      exact sq_nonneg _
  · simp [Matrix.vecMulVec_apply, ← sq, hs.sq_eq_one i]

/-- **GW-SDP relaxation lower bound**: any GW-SDP optimal matrix `X` satisfies
`(W * X).trace ≤ s ⬝ᵥ (W *ᵥ s)` for every spin vector `s ∈ {-1, 1}^n`. -/
theorem gwSdp_le_spin_quad (W X : Matrix (Fin n) (Fin n) ℝ)
    (hopt : ∀ Y, IsGWSdpFeasible Y → (W * X).trace ≤ (W * Y).trace)
    {s : Fin n → ℝ} (hs : Optimization.Qubo.IsIsingSpinVec s) :
    (W * X).trace ≤ s ⬝ᵥ (W *ᵥ s) := by
  rw [dotProduct_mulVec_eq_trace_mul_vecMulVec]
  exact hopt (Matrix.vecMulVec s s) (isGWSdpFeasible_vecMulVec_self hs)

/-- **GW-SDP upper bound on MAX-CUT**: any GW-SDP optimal matrix `X` upper bounds `cutValue W A`. -/
theorem cutValue_le_gwSdp_bound {W X : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (hopt : ∀ Y, IsGWSdpFeasible Y → (W * X).trace ≤ (W * Y).trace) (A : Finset (Fin n)) :
    cutValue W A ≤ (1 / 4 : ℝ) * ((∑ i : Fin n, ∑ j : Fin n, W i j) - (W * X).trace) := by
  have hle := gwSdp_le_spin_quad W X hopt (isIsingSpinVec_cutSpin A)
  rw [cutValue_eq_sub_isingEnergy hW A, isingEnergy_def, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  linarith

end MaxCutAndSdp

/-! ### Number Partitioning Problem (NPP) reduction -/

section NumberPartitioning

variable {n : ℕ}

/-- Partition discriminant `|∑_{i ∈ A} a i - ∑_{i ∉ A} a i|` for NPP. -/
def nppDiscriminant (a : Fin n → ℝ) (A : Finset (Fin n)) : ℝ :=
  |(∑ i ∈ A, a i) - (∑ i ∈ Aᶜ, a i)|

/-- Definitional formula for `nppDiscriminant`. -/
theorem nppDiscriminant_def (a : Fin n → ℝ) (A : Finset (Fin n)) :
    nppDiscriminant a A = |(∑ i ∈ A, a i) - (∑ i ∈ Aᶜ, a i)| := rfl

/-- Ising coupling matrix `-(a aᵀ - Diag(a ⊙ a))` for the Number Partitioning Problem. -/
def nppCoupling (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -(Matrix.vecMulVec a a - Matrix.diagonal fun i ↦ a i * a i)

/-- Definitional formula for `nppCoupling`. -/
theorem nppCoupling_def (a : Fin n → ℝ) :
    nppCoupling a = -(Matrix.vecMulVec a a - Matrix.diagonal fun i ↦ a i * a i) := rfl

/-- `nppCoupling a` is always a symmetric zero-diagonal coupling matrix. -/
theorem isCouplingMatrix_nppCoupling (a : Fin n → ℝ) : IsCouplingMatrix (nppCoupling a) := by
  refine ⟨?_, fun i ↦ ?_⟩
  · ext i j
    simp only [nppCoupling_def, Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply,
      Matrix.vecMulVec_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij, mul_comm]
  · simp [nppCoupling_def, Matrix.vecMulVec_apply]

/-- Sum identity `∑ i, a i * cutSpin A i = ∑_{i ∈ A} a i - ∑_{i ∉ A} a i`. -/
theorem dotProduct_cutSpin_eq_sub (a : Fin n → ℝ) (A : Finset (Fin n)) :
    a ⬝ᵥ cutSpin A = (∑ i ∈ A, a i) - (∑ i ∈ Aᶜ, a i) := by
  rw [dotProduct, ← sum_compl_add A]
  have h1 : ∑ i ∈ A, a i * cutSpin A i = ∑ i ∈ A, a i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  have h2 : ∑ i ∈ Aᶜ, a i * cutSpin A i = -∑ i ∈ Aᶜ, a i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ by
      have hi' : i ∉ A := Finset.mem_compl.mp hi
      simp [hi']
  rw [h1, h2, sub_eq_add_neg]

/-- **NPP squared-discriminant to Ising identity**:
`(nppDiscriminant a A) ^ 2 = 2 * isingEnergy (nppCoupling a) (cutSpin A) + ∑ i, a i ^ 2`. -/
theorem nppDiscriminant_sq_eq (a : Fin n → ℝ) (A : Finset (Fin n)) :
    (nppDiscriminant a A) ^ 2 =
      2 * isingEnergy (nppCoupling a) (cutSpin A) + ∑ i : Fin n, a i ^ 2 := by
  have hquad1 : cutSpin A ⬝ᵥ (Matrix.vecMulVec a a *ᵥ cutSpin A) = (a ⬝ᵥ cutSpin A) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
    calc
      ∑ i, cutSpin A i * ∑ j, a i * a j * cutSpin A j =
          ∑ i, ∑ j, (a i * cutSpin A i) * (a j * cutSpin A j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ i, a i * cutSpin A i) * (∑ j, a j * cutSpin A j) := (Finset.sum_mul_sum _ _ _ _).symm
      _ = (∑ i, a i * cutSpin A i) ^ 2 := (sq _).symm
  have hquad2 :
      cutSpin A ⬝ᵥ ((Matrix.diagonal fun i ↦ a i * a i) *ᵥ cutSpin A) = ∑ i : Fin n, a i ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : cutSpin A i ^ 2 = 1 := (isIsingSpinVec_cutSpin A).sq_eq_one i
    calc
      cutSpin A i * (a i * a i * cutSpin A i) = (a i ^ 2) * (cutSpin A i ^ 2) := by ring
      _ = a i ^ 2 := by rw [hsq, mul_one]
  have hcomb : cutSpin A ⬝ᵥ (nppCoupling a *ᵥ cutSpin A) =
      -((a ⬝ᵥ cutSpin A) ^ 2 - ∑ i : Fin n, a i ^ 2) := by
    rw [nppCoupling_def, Matrix.neg_mulVec, dotProduct_neg, Matrix.sub_mulVec, dotProduct_sub,
      hquad1, hquad2]
  rw [nppDiscriminant_def, sq_abs, ← dotProduct_cutSpin_eq_sub, isingEnergy_def, hcomb]
  ring

/-- **One-flip local optimality for NPP**: `cutSpin A` is a one-flip local minimum of
`nppCoupling a` iff moving any single element between `A` and `Aᶜ` cannot decrease
`nppDiscriminant a`. -/
theorem isOneFlipLocalMin_npp_iff (a : Fin n → ℝ) (A : Finset (Fin n)) :
    IsOneFlipLocalMin (nppCoupling a) (cutSpin A) ↔
      ∀ i : Fin n, nppDiscriminant a A ≤ nppDiscriminant a (symmDiff A {i}) := by
  constructor
  · intro hmin i
    have hle := hmin.2 _ (flipSpin_mem_hammingBallOne (isIsingSpinVec_cutSpin A) i)
    rw [← cutSpin_symmDiff_singleton A i] at hle
    have h1 := nppDiscriminant_sq_eq a A
    have h2 := nppDiscriminant_sq_eq a (symmDiff A {i})
    have hsq : (nppDiscriminant a A) ^ 2 ≤ (nppDiscriminant a (symmDiff A {i})) ^ 2 := by linarith
    exact le_of_sq_le_sq hsq (abs_nonneg _)
  · intro hnpp
    refine ⟨isIsingSpinVec_cutSpin A, fun s' hs' ↦ ?_⟩
    rcases (mem_hammingBallOne_iff_eq_or_flipSpin (isIsingSpinVec_cutSpin A)).mp hs' with
      rfl | ⟨i, rfl⟩
    · exact le_rfl
    · rw [← cutSpin_symmDiff_singleton A i]
      have h1 := nppDiscriminant_sq_eq a A
      have h2 := nppDiscriminant_sq_eq a (symmDiff A {i})
      have hsq : (nppDiscriminant a A) ^ 2 ≤ (nppDiscriminant a (symmDiff A {i})) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hnpp i) 2
      linarith

end NumberPartitioning

end Papers.arxiv_2606_30333
