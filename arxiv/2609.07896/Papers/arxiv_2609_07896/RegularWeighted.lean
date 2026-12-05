module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Koshelev, "Modularity in planted
   partition model", arXiv:2609.07896, https://arxiv.org/abs/2609.07896, DOI:
   https://doi.org/10.1007/s10287-023-00466-y. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2609_07896.Modularity

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Regular Weighted Graphs, Spectral Mixing, and Spectral Modularity Bound

This module formalizes Section 2 of Mikhail Koshelev, *Modularity in planted partition model*
(`arXiv:2609.07896`):

1. **Spectrum of symmetric weighted graphs (`spectrum`)**: weight matrix `weightMatrix`, ordered
   real eigenvalues `spectrum` (`λ₁ ≥ λ₂ ≥ … ≥ λₙ`), Perron–Frobenius row-sum bounds
   `min_i deg(i) ≤ λ₁ ≤ max_i deg(i)`, top eigenvalue `λ₁ = d` for `d`-regular weighted graphs,
   second-largest eigenvalue magnitude `secondEigenvalue`, and `(n, d, λ)`-weighted graphs
   (`IsNDLambdaGraph`).
2. **Weighted Expander Mixing Lemma (`IsNDLambdaGraph.abs_interWeight_sub_le`)**: for any subsets
   `A, B ⊆ V` of an `(n, d, λ)`-weighted graph,
   `|e(A, B) - d |A| |B| / n| ≤ (λ / n) √(|A| |B| (n - |A|) (n - |B|))`.
3. **Spectral Modularity Upper Bound (`IsNDLambdaGraph.modularity_le_div`)**: for any `(n, d, λ)`
   weighted graph with `n > 0` and `d > 0`, `q*(G) ≤ λ / d`.

## Main declarations

- `weightMatrix`, `isHermitian_weightMatrix`, `spectrum`, `spectrum_antitone`,
  `inf_weightedDegree_le_spectrum_zero`, `spectrum_zero_le_sup_weightedDegree`,
  `spectrum_zero_eq_of_isRegularWeight`.
- `secondEigenvalue`, `IsNDLambdaGraph`, `isNDLambdaGraph_iff`,
  `IsNDLambdaGraph.abs_interWeight_sub_le`, `IsNDLambdaGraph.interWeight_compl_ge`,
  `IsNDLambdaGraph.interWeight_compl_le`, `IsNDLambdaGraph.modularity_le_div`.

## Source correspondence

`main.tex` (Section 2, lines 166–233):
- Definition 2.1 (`main.tex:178-180`): `weightMatrix`, `spectrum`.
- Perron–Frobenius & `(n, d, λ)`-weighted graphs (`main.tex:182-188`):
  `abs_spectrum_le_spectrum_zero`, `inf_weightedDegree_le_spectrum_zero`,
  `spectrum_zero_le_sup_weightedDegree`, `spectrum_zero_eq_of_isRegularWeight`,
  `secondEigenvalue`, `IsNDLambdaGraph`.
- Lemma 2.1 (`\label{econc}`, `main.tex:195-200`): `IsNDLambdaGraph.abs_interWeight_sub_le`.
- Lemma 2.2 (`\label{modb}`, `main.tex:215-220`): `IsNDLambdaGraph.modularity_le_div`.
-/

public section

namespace Papers.arxiv_2609_07896

open Finset Matrix WeightedGraph
open scoped BigOperators RealInnerProductSpace

/-! ### 1. Weight Matrix, Ordered Spectrum, and Perron–Frobenius Bounds -/

section WeightMatrix

variable {V : Type*}

/-- Symmetric weight matrix `W_{u, v} = w(u, v)` of a weighted graph on `V`. -/
def weightMatrix (w : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.of w

/-- Definitional expansion of `weightMatrix`. -/
theorem weightMatrix_def (w : V → V → ℝ) : weightMatrix w = Matrix.of w := by
  rfl

@[simp, grind =]
theorem weightMatrix_apply (w : V → V → ℝ) (u v : V) : weightMatrix w u v = w u v := by
  rfl

/-- Every symmetric weight `w` defines a real Hermitian matrix `weightMatrix w`. -/
theorem isHermitian_weightMatrix {w : V → V → ℝ} (hw : IsSymmWeight w) :
    (weightMatrix w).IsHermitian := by
  ext u v
  simp [conjTranspose_apply, hw.symm v u]

end WeightMatrix

section Spectrum

variable {V : Type*} [Fintype V]

/-- Ordered real spectrum `λ₁ ≥ λ₂ ≥ … ≥ λₙ` of a finite symmetric weighted graph `(V, w)`. -/
noncomputable def spectrum {w : V → V → ℝ} (hw : IsSymmWeight w) :
    Fin (Fintype.card V) → ℝ :=
  let _ := Classical.decEq V
  (isHermitian_weightMatrix hw).eigenvalues₀

/-- Definitional equality for `spectrum` with an arbitrary `DecidableEq V`. -/
theorem spectrum_def [DecidableEq V] {w : V → V → ℝ} (hw : IsSymmWeight w) :
    spectrum hw = (isHermitian_weightMatrix hw).eigenvalues₀ := by
  unfold spectrum
  have hd : Classical.decEq V = ‹DecidableEq V› := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  exact hd ▸ rfl

/-- The ordered spectrum `spectrum hw` is antitone (`λ₁ ≥ λ₂ ≥ … ≥ λₙ`). -/
theorem spectrum_antitone {w : V → V → ℝ} (hw : IsSymmWeight w) :
    Antitone (spectrum hw) := by
  classical
  rw [spectrum_def]
  exact (isHermitian_weightMatrix hw).eigenvalues₀_antitone

/-- On a nonempty finite vertex set, the largest eigenvalue `spectrum hw 0` equals
`Matrix.perronRoot (weightMatrix w)`. -/
theorem spectrum_zero_eq_perronRoot [Nonempty V] {w : V → V → ℝ} (hw : IsSymmWeight w) :
    spectrum hw ⟨0, Fintype.card_pos⟩ = Matrix.perronRoot (weightMatrix w) := by
  classical
  rw [spectrum_def]
  exact (isHermitian_weightMatrix hw).eigenvalues₀_zero_eq_perronRoot hw.nonneg

/-- Every eigenvalue of a nonnegative symmetric weighted graph has absolute value at most the
largest eigenvalue `spectrum hw 0`. -/
theorem abs_spectrum_le_spectrum_zero [Nonempty V] {w : V → V → ℝ} (hw : IsSymmWeight w)
    (j : Fin (Fintype.card V)) :
    |spectrum hw j| ≤ spectrum hw ⟨0, Fintype.card_pos⟩ := by
  classical
  rw [spectrum_zero_eq_perronRoot, spectrum_def]
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hj : (isHermitian_weightMatrix hw).eigenvalues (e j) =
      (isHermitian_weightMatrix hw).eigenvalues₀ j := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [← hj]
  exact (isHermitian_weightMatrix hw).abs_eigenvalues_le_perronRoot (e j)

/-- Lower row-sum bound `min_v deg_w(v) ≤ λ₁` on the largest eigenvalue. -/
theorem inf_weightedDegree_le_spectrum_zero [Nonempty V] {w : V → V → ℝ} (hw : IsSymmWeight w) :
    Finset.univ.inf' Finset.univ_nonempty (weightedDegree w) ≤
      spectrum hw ⟨0, Fintype.card_pos⟩ := by
  classical
  rw [spectrum_zero_eq_perronRoot]
  let m := Finset.univ.inf' Finset.univ_nonempty (weightedDegree w)
  let ones : V → ℝ := fun _ ↦ 1
  have hones_dot : ones ⬝ᵥ ones = (Fintype.card V : ℝ) := by
    simp [ones, dotProduct]
  have hpos : 0 < ones ⬝ᵥ ones := by
    rw [hones_dot]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hray := (isHermitian_weightMatrix hw).dotProduct_mulVec_le_perronRoot_mul_dotProduct ones
  have hlow : m * (ones ⬝ᵥ ones) ≤ ones ⬝ᵥ (weightMatrix w *ᵥ ones) := by
    rw [hones_dot]
    have hsum : ones ⬝ᵥ (weightMatrix w *ᵥ ones) = ∑ u : V, weightedDegree w u := by
      simp [ones, dotProduct, mulVec, weightedDegree_eq_sum]
    rw [hsum]
    calc
      m * (Fintype.card V : ℝ) = ∑ _u : V, m := by simp [mul_comm]
      _ ≤ ∑ u : V, weightedDegree w u :=
        Finset.sum_le_sum fun u _ ↦ Finset.inf'_le (weightedDegree w) (Finset.mem_univ u)
  exact le_of_mul_le_mul_right (hlow.trans hray) hpos

/-- Upper row-sum bound `λ₁ ≤ max_v deg_w(v)` on the largest eigenvalue. -/
theorem spectrum_zero_le_sup_weightedDegree [Nonempty V] {w : V → V → ℝ} (hw : IsSymmWeight w) :
    spectrum hw ⟨0, Fintype.card_pos⟩ ≤
      Finset.univ.sup' Finset.univ_nonempty (weightedDegree w) := by
  classical
  rw [spectrum_zero_eq_perronRoot]
  let hH := isHermitian_weightMatrix hw
  obtain ⟨i₀, hi₀⟩ := hH.exists_eigenvalues_eq_perronRoot hw.nonneg
  let v : V → ℝ := ⇑(hH.eigenvectorBasis i₀)
  have hv_norm : ∑ u : V, v u ^ 2 = 1 := by
    have h1 := hH.eigenvectorBasis.orthonormal.1 i₀
    rw [EuclideanSpace.norm_eq] at h1
    have hsq := congrArg (· ^ 2) h1
    rw [Real.sq_sqrt (Finset.sum_nonneg fun u _ ↦ sq_nonneg _), one_pow] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  obtain ⟨uₘ, _, huₘ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun u : V ↦ |v u|)
  have vmax_pos : 0 < |v uₘ| := by
    by_contra hle
    push Not at hle
    have hall : ∀ u : V, v u = 0 := fun u ↦ by
      have habs : |v u| ≤ |v uₘ| := huₘ ▸ Finset.le_sup' (fun x : V ↦ |v x|) (Finset.mem_univ u)
      exact abs_eq_zero.mp (le_antisymm (habs.trans hle) (abs_nonneg _))
    simp [hall] at hv_norm
  have heig : (weightMatrix w *ᵥ v) uₘ = Matrix.perronRoot (weightMatrix w) * v uₘ := by
    have hmv := congrFun (hH.mulVec_eigenvectorBasis i₀) uₘ
    simpa [v, hi₀] using hmv
  have hroot_nn : 0 ≤ Matrix.perronRoot (weightMatrix w) := Matrix.perronRoot_nonneg _
  have hineq : Matrix.perronRoot (weightMatrix w) * |v uₘ| ≤
      weightedDegree w uₘ * |v uₘ| := by
    calc
      Matrix.perronRoot (weightMatrix w) * |v uₘ| =
          |Matrix.perronRoot (weightMatrix w) * v uₘ| := by
        rw [abs_mul, abs_of_nonneg hroot_nn]
      _ = |∑ y : V, w uₘ y * v y| := by
        rw [← heig]
        rfl
      _ ≤ ∑ y : V, |w uₘ y * v y| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : V, w uₘ y * |v y| := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hw.nonneg uₘ y)]
      _ ≤ ∑ y : V, w uₘ y * |v uₘ| := by
        refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ (hw.nonneg uₘ y)
        exact huₘ ▸ Finset.le_sup' (fun x : V ↦ |v x|) (Finset.mem_univ y)
      _ = weightedDegree w uₘ * |v uₘ| := by
        rw [← Finset.sum_mul, weightedDegree_eq_sum]
  exact (le_of_mul_le_mul_right hineq vmax_pos).trans
    (Finset.le_sup' (weightedDegree w) (Finset.mem_univ uₘ))

/-- On a nonempty `d`-regular weighted graph, the top eigenvalue `spectrum _ 0` equals `d`. -/
theorem spectrum_zero_eq_of_isRegularWeight [Nonempty V] {w : V → V → ℝ} {d : ℝ}
    (hreg : IsRegularWeight w d) :
    spectrum hreg.1 ⟨0, Fintype.card_pos⟩ = d := by
  refine le_antisymm ?_ ?_
  · exact (spectrum_zero_le_sup_weightedDegree hreg.1).trans (by simp [hreg.2])
  · exact (le_of_eq (by simp [hreg.2])).trans (inf_weightedDegree_le_spectrum_zero hreg.1)

/-- Second-largest eigenvalue magnitude `λ := max_{j ≥ 1} |spectrum hw j|` (equal to `0` when
`|V| ≤ 1`). -/
noncomputable def secondEigenvalue {w : V → V → ℝ} (hw : IsSymmWeight w) : ℝ :=
  if h : 2 ≤ Fintype.card V then
    (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ 0 < (j : ℕ)).sup'
      ⟨⟨1, h⟩, by simp⟩ (fun j ↦ |spectrum hw j|)
  else 0

/-- Definitional expansion of `secondEigenvalue`. -/
theorem secondEigenvalue_def {w : V → V → ℝ} (hw : IsSymmWeight w) :
    secondEigenvalue hw =
      if h : 2 ≤ Fintype.card V then
        (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ 0 < (j : ℕ)).sup'
          ⟨⟨1, h⟩, by simp⟩ (fun j ↦ |spectrum hw j|)
      else 0 := by
  rfl

/-- Nonnegativity of `secondEigenvalue`. -/
theorem secondEigenvalue_nonneg {w : V → V → ℝ} (hw : IsSymmWeight w) :
    0 ≤ secondEigenvalue hw := by
  rw [secondEigenvalue_def]
  split_ifs with h
  · exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun j : Fin (Fintype.card V) ↦ |spectrum hw j|)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ ⟨1, h⟩, Nat.zero_lt_one⟩))
  · rfl

/-- Every nontrivial eigenvalue (`j > 0`) has absolute value at most `secondEigenvalue hw`. -/
theorem abs_spectrum_le_secondEigenvalue {w : V → V → ℝ} (hw : IsSymmWeight w)
    {j : Fin (Fintype.card V)} (hj : 0 < (j : ℕ)) :
    |spectrum hw j| ≤ secondEigenvalue hw := by
  have h2 : 2 ≤ Fintype.card V := by omega
  simp only [secondEigenvalue_def, h2, ↓reduceDIte]
  exact Finset.le_sup' (fun i : Fin (Fintype.card V) ↦ |spectrum hw i|)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- On a nonempty finite vertex set, `secondEigenvalue hw` is at most the top eigenvalue
`spectrum hw 0`. -/
theorem secondEigenvalue_le_spectrum_zero [Nonempty V] {w : V → V → ℝ} (hw : IsSymmWeight w) :
    secondEigenvalue hw ≤ spectrum hw ⟨0, Fintype.card_pos⟩ := by
  rw [secondEigenvalue_def]
  split_ifs with h
  · exact Finset.sup'_le _ _ fun j _ ↦ abs_spectrum_le_spectrum_zero hw j
  · have hpos : 0 ≤ Matrix.perronRoot (weightMatrix w) := Matrix.perronRoot_nonneg _
    rwa [spectrum_zero_eq_perronRoot]

/-- On a nonempty `d`-regular weighted graph, `secondEigenvalue` is at most `d`. -/
theorem secondEigenvalue_le_of_isRegularWeight [Nonempty V] {w : V → V → ℝ} {d : ℝ}
    (hreg : IsRegularWeight w d) :
    secondEigenvalue hreg.1 ≤ d :=
  (secondEigenvalue_le_spectrum_zero hreg.1).trans_eq (spectrum_zero_eq_of_isRegularWeight hreg)

end Spectrum

/-! ### 2. `(n, d, λ)`-Weighted Graphs and Spectral Mixing -/

section NDLambda

variable {V : Type*} [Fintype V]

/-- A finite weighted graph `(V, w)` is an `(n, d, λ)`-weighted graph if `|V| = n`, `w` is a
nonnegative symmetric loopless graph weight (`IsGraphWeight w`) regular of degree `d`, `0 ≤ λ`, and
every nontrivial eigenvalue has magnitude at most `λ` (`secondEigenvalue ≤ λ`). -/
def IsNDLambdaGraph (w : V → V → ℝ) (n : ℕ) (d lam : ℝ) : Prop :=
  ∃ hw : IsGraphWeight w,
    Fintype.card V = n ∧ (∀ v, weightedDegree w v = d) ∧ 0 ≤ lam ∧
      secondEigenvalue hw.isSymmWeight ≤ lam

/-- Definitional expansion of `IsNDLambdaGraph`. -/
theorem isNDLambdaGraph_def (w : V → V → ℝ) (n : ℕ) (d lam : ℝ) :
    IsNDLambdaGraph w n d lam =
      ∃ hw : IsGraphWeight w,
        Fintype.card V = n ∧ (∀ v, weightedDegree w v = d) ∧ 0 ≤ lam ∧
          secondEigenvalue hw.isSymmWeight ≤ lam := by
  rfl

@[simp, grind =]
theorem isNDLambdaGraph_iff (w : V → V → ℝ) (n : ℕ) (d lam : ℝ) :
    IsNDLambdaGraph w n d lam ↔
      ∃ hw : IsGraphWeight w,
        Fintype.card V = n ∧ (∀ v, weightedDegree w v = d) ∧ 0 ≤ lam ∧
          secondEigenvalue hw.isSymmWeight ≤ lam := by
  rfl

/-- Underlying loopless nonnegative symmetric weight proof of an `(n, d, λ)`-weighted graph. -/
theorem IsNDLambdaGraph.isGraphWeight {w : V → V → ℝ} {n : ℕ} {d lam : ℝ}
    (h : IsNDLambdaGraph w n d lam) : IsGraphWeight w :=
  h.choose

/-- Symmetric weight proof of an `(n, d, λ)`-weighted graph. -/
theorem IsNDLambdaGraph.isSymmWeight {w : V → V → ℝ} {n : ℕ} {d lam : ℝ}
    (h : IsNDLambdaGraph w n d lam) : IsSymmWeight w :=
  h.isGraphWeight.isSymmWeight

/-- Vertex-count identity `Fintype.card V = n` of an `(n, d, λ)`-weighted graph. -/
theorem IsNDLambdaGraph.card_eq {w : V → V → ℝ} {n : ℕ} {d lam : ℝ}
    (h : IsNDLambdaGraph w n d lam) : Fintype.card V = n :=
  h.choose_spec.1

/-- Regularity `weightedDegree w v = d` at every vertex of an `(n, d, λ)`-weighted graph. -/
theorem IsNDLambdaGraph.weightedDegree_eq {w : V → V → ℝ} {n : ℕ} {d lam : ℝ}
    (h : IsNDLambdaGraph w n d lam) (v : V) : weightedDegree w v = d :=
  h.choose_spec.2.1 v

/-- `IsRegularWeight w d` projection of an `(n, d, λ)`-weighted graph. -/
theorem IsNDLambdaGraph.isRegularWeight {w : V → V → ℝ} {n : ℕ} {d lam : ℝ}
    (h : IsNDLambdaGraph w n d lam) : IsRegularWeight w d :=
  ⟨h.isSymmWeight, h.weightedDegree_eq⟩

/-- Nonnegativity `0 ≤ lam` of the spectral parameter of an `(n, d, λ)`-weighted graph. -/
theorem IsNDLambdaGraph.lam_nonneg {w : V → V → ℝ} {n : ℕ} {d lam : ℝ}
    (h : IsNDLambdaGraph w n d lam) : 0 ≤ lam :=
  h.choose_spec.2.2.1

/-- Bound `secondEigenvalue ≤ lam` of an `(n, d, λ)`-weighted graph. -/
theorem IsNDLambdaGraph.secondEigenvalue_le {w : V → V → ℝ} {n : ℕ} {d lam : ℝ}
    (h : IsNDLambdaGraph w n d lam) : secondEigenvalue h.isSymmWeight ≤ lam :=
  h.choose_spec.2.2.2

/-- Nonnegativity `0 ≤ d` of the regular degree when `n > 0`. -/
theorem IsNDLambdaGraph.deg_nonneg {w : V → V → ℝ} {n : ℕ} {d lam : ℝ}
    (h : IsNDLambdaGraph w n d lam) (hn : 0 < n) : 0 ≤ d := by
  have : Nonempty V := Fintype.card_pos_iff.mp (h.card_eq ▸ hn)
  obtain ⟨v⟩ := ‹Nonempty V›
  rw [← h.weightedDegree_eq v]
  exact weightedDegree_nonneg h.isGraphWeight v

/-- Canonical `(n, d, λ)`-weighted graph certificate with `λ = secondEigenvalue`. -/
theorem isNDLambdaGraph_of_isGraphWeight {w : V → V → ℝ} (hw : IsGraphWeight w) {d : ℝ}
    (hreg : ∀ v, weightedDegree w v = d) :
    IsNDLambdaGraph w (Fintype.card V) d (secondEigenvalue hw.isSymmWeight) :=
  ⟨hw, rfl, hreg, secondEigenvalue_nonneg hw.isSymmWeight, le_rfl⟩

/-- Key mean-zero operator norm bound: for any `d`-regular nonnegative symmetric weight `w` and any
mean-zero vector `r : V → ℝ` (`∑ u, r u = 0`),
`(weightMatrix w *ᵥ r) ⬝ᵥ (weightMatrix w *ᵥ r) ≤ secondEigenvalue ^ 2 * (r ⬝ᵥ r)`. -/
private lemma mulVec_dotProduct_le_secondEigenvalue_sq [Nonempty V] {w : V → V → ℝ} {d : ℝ}
    (hreg : IsRegularWeight w d) {r : V → ℝ} (hr : ∑ u : V, r u = 0) :
    (weightMatrix w *ᵥ r) ⬝ᵥ (weightMatrix w *ᵥ r) ≤
      secondEigenvalue hreg.1 ^ 2 * (r ⬝ᵥ r) := by
  classical
  let hH := isHermitian_weightMatrix hreg.1
  let b := hH.eigenvectorBasis
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have heig_e : ∀ j : Fin (Fintype.card V), hH.eigenvalues (e j) = spectrum hreg.1 j := by
    intro j
    rw [spectrum_def]
    simp [Matrix.IsHermitian.eigenvalues, e]
  let c : V → ℝ := fun i ↦ b.repr (WithLp.toLp 2 r) i
  have hparseval_r : r ⬝ᵥ r = ∑ i : V, c i ^ 2 := by
    have hinner : ⟪WithLp.toLp 2 r, WithLp.toLp 2 r⟫ = r ⬝ᵥ r := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; rfl
    have hp := b.sum_sq_norm_inner_right (WithLp.toLp 2 r)
    simp_rw [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs] at hp
    rw [← hinner, real_inner_self_eq_norm_sq, ← hp]
  have hWr : weightMatrix w *ᵥ r =
      ∑ i : V, (c i * hH.eigenvalues i) • (⇑(b i) : V → ℝ) := by
    have hr_sum : r = ∑ i : V, c i • (⇑(b i) : V → ℝ) := by
      ext u
      simpa [c] using congrArg (fun x : EuclideanSpace ℝ V ↦ x u)
        (b.sum_repr (WithLp.toLp 2 r)).symm
    conv_lhs => rw [hr_sum]
    rw [mulVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mulVec_smul, hH.mulVec_eigenvectorBasis, smul_smul]
  have hparseval_Wr : (weightMatrix w *ᵥ r) ⬝ᵥ (weightMatrix w *ᵥ r) =
      ∑ i : V, (c i * hH.eigenvalues i) ^ 2 := by
    have hortho : ∀ i j : V, (⇑(b i) : V → ℝ) ⬝ᵥ (⇑(b j) : V → ℝ) =
        if i = j then 1 else 0 := by
      intro i j
      have ho := b.orthonormal
      rw [orthonormal_iff_ite] at ho
      have hin := ho i j
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hin
    rw [hWr, sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_sum]
    simp_rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, hortho i]
    rw [Finset.sum_eq_single i]
    · simp [sq]
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  let i₀ : V := e ⟨0, Fintype.card_pos⟩
  have hi₀_eig : hH.eigenvalues i₀ = d := by
    rw [heig_e, spectrum_zero_eq_of_isRegularWeight hreg]
  by_cases hextra : ∃ i : V, i ≠ i₀ ∧ hH.eigenvalues i = d
  · obtain ⟨i₁, hi₁_ne, hi₁_eig⟩ := hextra
    have hj₁_pos : 0 < ((e.symm i₁) : ℕ) := by
      by_contra h0
      have hj0 : e.symm i₁ = ⟨0, Fintype.card_pos⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
      exact hi₁_ne (by simpa [i₀] using congrArg e hj0)
    have hd_le_lam : |d| ≤ secondEigenvalue hreg.1 := by
      have hspec : spectrum hreg.1 (e.symm i₁) = d := by
        rw [← heig_e, Equiv.apply_symm_apply, hi₁_eig]
      calc
        |d| = |spectrum hreg.1 (e.symm i₁)| := congrArg abs hspec.symm
        _ ≤ secondEigenvalue hreg.1 := abs_spectrum_le_secondEigenvalue hreg.1 hj₁_pos
    rw [hparseval_Wr, hparseval_r, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi_le : |hH.eigenvalues i| ≤ secondEigenvalue hreg.1 := by
      have h1 : |hH.eigenvalues i| ≤ d := by
        have hspec : hH.eigenvalues i = spectrum hreg.1 (e.symm i) := by
          rw [← heig_e, Equiv.apply_symm_apply]
        calc
          |hH.eigenvalues i| = |spectrum hreg.1 (e.symm i)| := congrArg abs hspec
          _ ≤ spectrum hreg.1 ⟨0, Fintype.card_pos⟩ :=
            abs_spectrum_le_spectrum_zero hreg.1 (e.symm i)
          _ = d := spectrum_zero_eq_of_isRegularWeight hreg
      exact h1.trans ((le_abs_self d).trans hd_le_lam)
    rw [mul_pow, ← sq_abs (hH.eigenvalues i), mul_comm (c i ^ 2)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) hi_le 2) (sq_nonneg _)
  · push Not at hextra
    let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
    have hperp_ones : ∀ i : V, i ≠ i₀ → ⟪b i, ones⟫ = 0 := by
      intro i hi
      have hne : hH.eigenvalues i ≠ d := hextra i hi
      have hsym : hH.eigenvalues i * ⟪b i, ones⟫ = d * ⟪b i, ones⟫ := by
        have h1 : ⟪WithLp.toLp 2 (weightMatrix w *ᵥ ⇑(b i)), ones⟫ =
            hH.eigenvalues i * ⟪b i, ones⟫ := by
          have hvec : WithLp.toLp 2 (weightMatrix w *ᵥ ⇑(b i)) = hH.eigenvalues i • b i := by
            rw [hH.mulVec_eigenvectorBasis i]
            ext u
            simp [b]
          rw [hvec, inner_smul_left, conj_trivial]
        have h2 : ⟪WithLp.toLp 2 (weightMatrix w *ᵥ ⇑(b i)), ones⟫ =
            d * ⟪b i, ones⟫ := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, ones]
          calc
            ∑ u : V, (1 : ℝ) * (weightMatrix w *ᵥ ⇑(b i)) u
                = ∑ u : V, ∑ v : V, w u v * (b i) v := by simp [mulVec, dotProduct]
            _ = ∑ v : V, (b i) v * ∑ u : V, w v u := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun u _ ↦ by rw [hreg.1.symm u v, mul_comm]
            _ = ∑ v : V, (b i) v * d :=
                Finset.sum_congr rfl fun v _ ↦ by rw [← weightedDegree_eq_sum, hreg.2 v]
            _ = d * ∑ v : V, 1 * (b i) v := by
                rw [← Finset.sum_mul, mul_comm]; simp
        linarith
      exact mul_eq_zero.mp (show (hH.eigenvalues i - d) * ⟪b i, ones⟫ = 0 by linarith)
        |>.resolve_left (sub_ne_zero.mpr hne)
    have hones_repr : ones = ⟪b i₀, ones⟫ • b i₀ := by
      conv_lhs => rw [← b.sum_repr ones]
      rw [Finset.sum_eq_single i₀]
      · simp [b.repr_apply_apply]
      · intro i _ hi
        rw [b.repr_apply_apply, hperp_ones i hi, zero_smul]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hb0_ne : ⟪b i₀, ones⟫ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hones_repr
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have hv1 : ones v₀ = 1 := rfl
      rw [hones_repr] at hv1
      simp at hv1
    have hc0 : c i₀ = 0 := by
      have hr_ones : ⟪ones, WithLp.toLp 2 r⟫ = 0 := by
        simp [ones, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hr]
      rw [hones_repr, inner_smul_left, conj_trivial] at hr_ones
      change b.repr (WithLp.toLp 2 r) i₀ = 0
      rw [b.repr_apply_apply]
      exact (mul_eq_zero.mp hr_ones).resolve_left hb0_ne
    rw [hparseval_Wr, hparseval_r, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i = i₀
    · subst hi
      simp [hc0]
    · have hj_pos : 0 < ((e.symm i) : ℕ) := by
        by_contra h0
        have hj0 : e.symm i = ⟨0, Fintype.card_pos⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
        exact hi (by simpa [i₀] using congrArg e hj0)
      have hi_le : |hH.eigenvalues i| ≤ secondEigenvalue hreg.1 := by
        have hspec : hH.eigenvalues i = spectrum hreg.1 (e.symm i) := by
          rw [← heig_e, Equiv.apply_symm_apply]
        rw [hspec]
        exact abs_spectrum_le_secondEigenvalue hreg.1 hj_pos
      rw [mul_pow, ← sq_abs (hH.eigenvalues i), mul_comm (c i ^ 2)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) hi_le 2) (sq_nonneg _)

/-- **Weighted Expander Mixing Lemma**: in any `(n, d, λ)`-weighted graph with `n > 0` and any
vertex subsets `A, B ⊆ V`, `|e(A, B) - d |A| |B| / n| ≤ (λ / n) √(|A| |B| (n - |A|) (n - |B|))`. -/
theorem IsNDLambdaGraph.abs_interWeight_sub_le {w : V → V → ℝ} {n : ℕ} {d lam : ℝ}
    (hG : IsNDLambdaGraph w n d lam) (hn : 0 < n) (A B : Finset V) :
    |interWeight w A B - d * (A.card : ℝ) * (B.card : ℝ) / (n : ℝ)| ≤
      lam / (n : ℝ) *
        Real.sqrt ((A.card : ℝ) * (B.card : ℝ) *
          ((n : ℝ) - (A.card : ℝ)) * ((n : ℝ) - (B.card : ℝ))) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (hG.card_eq ▸ hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let χA : V → ℝ := fun u ↦ if u ∈ A then 1 else 0
  let χB : V → ℝ := fun u ↦ if u ∈ B then 1 else 0
  let rA : V → ℝ := fun u ↦ χA u - (A.card : ℝ) / (n : ℝ)
  let rB : V → ℝ := fun u ↦ χB u - (B.card : ℝ) / (n : ℝ)
  have hsum_χA : ∑ u : V, χA u = (A.card : ℝ) := by simp [χA]
  have hsum_χB : ∑ u : V, χB u = (B.card : ℝ) := by simp [χB]
  have hrA_zero : ∑ u : V, rA u = 0 := by
    simp only [rA, Finset.sum_sub_distrib, hsum_χA, Finset.sum_const, Finset.card_univ,
      hG.card_eq, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hn_pos.ne', sub_self]
  have hrB_zero : ∑ u : V, rB u = 0 := by
    simp only [rB, Finset.sum_sub_distrib, hsum_χB, Finset.sum_const, Finset.card_univ,
      hG.card_eq, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hn_pos.ne', sub_self]
  have hrA_norm : rA ⬝ᵥ rA = (A.card : ℝ) * ((n : ℝ) - A.card) / (n : ℝ) := by
    have hχA2 : ∑ u : V, χA u ^ 2 = (A.card : ℝ) := by
      have h1 : ∀ u : V, χA u ^ 2 = χA u := fun u ↦ by simp only [χA]; split_ifs <;> norm_num
      simp_rw [h1, hsum_χA]
    have hcalc : ∑ u : V, (χA u - (A.card : ℝ) / (n : ℝ)) ^ 2 =
        (∑ u : V, χA u ^ 2) - 2 * ((A.card : ℝ) / (n : ℝ)) * (∑ u : V, χA u) +
          (n : ℝ) * ((A.card : ℝ) / (n : ℝ)) ^ 2 := by
      have hpoint : ∀ u : V, (χA u - (A.card : ℝ) / (n : ℝ)) ^ 2 =
          χA u ^ 2 - 2 * ((A.card : ℝ) / (n : ℝ)) * χA u + ((A.card : ℝ) / (n : ℝ)) ^ 2 :=
        fun u ↦ by ring
      simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, hG.card_eq, nsmul_eq_mul]
    change ∑ u : V, rA u * rA u = _
    simp_rw [← sq]
    rw [hcalc, hχA2, hsum_χA]
    field_simp [hn_pos.ne']
    ring
  have hrB_norm : rB ⬝ᵥ rB = (B.card : ℝ) * ((n : ℝ) - B.card) / (n : ℝ) := by
    have hχB2 : ∑ u : V, χB u ^ 2 = (B.card : ℝ) := by
      have h1 : ∀ u : V, χB u ^ 2 = χB u := fun u ↦ by simp only [χB]; split_ifs <;> norm_num
      simp_rw [h1, hsum_χB]
    have hcalc : ∑ u : V, (χB u - (B.card : ℝ) / (n : ℝ)) ^ 2 =
        (∑ u : V, χB u ^ 2) - 2 * ((B.card : ℝ) / (n : ℝ)) * (∑ u : V, χB u) +
          (n : ℝ) * ((B.card : ℝ) / (n : ℝ)) ^ 2 := by
      have hpoint : ∀ u : V, (χB u - (B.card : ℝ) / (n : ℝ)) ^ 2 =
          χB u ^ 2 - 2 * ((B.card : ℝ) / (n : ℝ)) * χB u + ((B.card : ℝ) / (n : ℝ)) ^ 2 :=
        fun u ↦ by ring
      simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, hG.card_eq, nsmul_eq_mul]
    change ∑ u : V, rB u * rB u = _
    simp_rw [← sq]
    rw [hcalc, hχB2, hsum_χB]
    field_simp [hn_pos.ne']
    ring
  have hinter_eq : interWeight w A B - d * (A.card : ℝ) * (B.card : ℝ) / (n : ℝ) =
      rA ⬝ᵥ (weightMatrix w *ᵥ rB) := by
    have hχWχ : interWeight w A B = χA ⬝ᵥ (weightMatrix w *ᵥ χB) := by
      rw [interWeight_def, dotProduct]
      simp_rw [χA, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [mulVec, dotProduct, χB, mul_ite, mul_one, mul_zero]
    have hW_const : weightMatrix w *ᵥ (fun _ : V ↦ (B.card : ℝ) / (n : ℝ)) =
        fun _ : V ↦ d * ((B.card : ℝ) / (n : ℝ)) := by
      ext u
      simp [mulVec, dotProduct, ← Finset.sum_mul, ← weightedDegree_eq_sum,
        hG.weightedDegree_eq u]
    have hrB_split : rB = χB - fun _ : V ↦ (B.card : ℝ) / (n : ℝ) := rfl
    have hrA_split : rA = χA - fun _ : V ↦ (A.card : ℝ) / (n : ℝ) := rfl
    have hWrB_zero : ∑ u : V, (weightMatrix w *ᵥ rB) u = 0 := by
      calc
        ∑ u : V, ∑ v : V, w u v * rB v = ∑ v : V, rB v * ∑ u : V, w v u := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ by rw [hG.isGraphWeight.symm u v, mul_comm]
        _ = ∑ v : V, rB v * d :=
          Finset.sum_congr rfl fun v _ ↦ by rw [← weightedDegree_eq_sum, hG.weightedDegree_eq v]
        _ = (∑ v : V, rB v) * d := (Finset.sum_mul _ _ _).symm
        _ = 0 := by rw [hrB_zero, zero_mul]
    rw [hrA_split, sub_dotProduct]
    have hconst_WrB : (fun _ : V ↦ (A.card : ℝ) / (n : ℝ)) ⬝ᵥ (weightMatrix w *ᵥ rB) = 0 := by
      simp [dotProduct, ← Finset.mul_sum, hWrB_zero]
    rw [hconst_WrB, sub_zero, hrB_split, mulVec_sub, dotProduct_sub, hW_const, ← hχWχ]
    have hχA_const : χA ⬝ᵥ (fun _ : V ↦ d * ((B.card : ℝ) / (n : ℝ))) =
        d * (A.card : ℝ) * (B.card : ℝ) / (n : ℝ) := by
      simp [dotProduct, ← Finset.sum_mul, hsum_χA]
      ring
    rw [hχA_const]
  have hcs : (rA ⬝ᵥ (weightMatrix w *ᵥ rB)) ^ 2 ≤
      (rA ⬝ᵥ rA) * ((weightMatrix w *ᵥ rB) ⬝ᵥ (weightMatrix w *ᵥ rB)) := by
    let uA : EuclideanSpace ℝ V := WithLp.toLp 2 rA
    let uWB : EuclideanSpace ℝ V := WithLp.toLp 2 (weightMatrix w *ᵥ rB)
    have hin := abs_real_inner_le_norm uA uWB
    have hsq : |⟪uA, uWB⟫| ^ 2 ≤ (‖uA‖ * ‖uWB‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hin 2
    rw [sq_abs, mul_pow, ← real_inner_self_eq_norm_sq uA, ← real_inner_self_eq_norm_sq uWB] at hsq
    have h1 : ⟪uA, uWB⟫ = rA ⬝ᵥ (weightMatrix w *ᵥ rB) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have h2 : ⟪uA, uA⟫ = rA ⬝ᵥ rA := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have h3 : ⟪uWB, uWB⟫ = (weightMatrix w *ᵥ rB) ⬝ᵥ (weightMatrix w *ᵥ rB) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rwa [h1, h2, h3] at hsq
  have hspec_bound := mulVec_dotProduct_le_secondEigenvalue_sq hG.isRegularWeight hrB_zero
  have hlam2 : secondEigenvalue hG.isSymmWeight ^ 2 ≤ lam ^ 2 :=
    pow_le_pow_left₀ (secondEigenvalue_nonneg hG.isSymmWeight) hG.secondEigenvalue_le 2
  have hAn : (A.card : ℝ) ≤ n := by
    rw [← hG.card_eq]; exact_mod_cast Finset.card_le_univ A
  have hBn : (B.card : ℝ) ≤ n := by
    rw [← hG.card_eq]; exact_mod_cast Finset.card_le_univ B
  have hprod_nn : 0 ≤ (A.card : ℝ) * (B.card : ℝ) *
      ((n : ℝ) - A.card) * ((n : ℝ) - B.card) := by
    have : 0 ≤ (n : ℝ) - A.card := sub_nonneg.mpr hAn
    have : 0 ≤ (n : ℝ) - B.card := sub_nonneg.mpr hBn
    positivity
  have hsq_final : (interWeight w A B - d * (A.card : ℝ) * (B.card : ℝ) / (n : ℝ)) ^ 2 ≤
      (lam / (n : ℝ) * Real.sqrt ((A.card : ℝ) * (B.card : ℝ) *
        ((n : ℝ) - A.card) * ((n : ℝ) - B.card))) ^ 2 := by
    rw [hinter_eq]
    calc
      (rA ⬝ᵥ (weightMatrix w *ᵥ rB)) ^ 2
          ≤ (rA ⬝ᵥ rA) * ((weightMatrix w *ᵥ rB) ⬝ᵥ (weightMatrix w *ᵥ rB)) := hcs
      _ ≤ (rA ⬝ᵥ rA) * (secondEigenvalue hG.isSymmWeight ^ 2 * (rB ⬝ᵥ rB)) :=
          mul_le_mul_of_nonneg_left hspec_bound
            (Finset.sum_nonneg fun u _ ↦ mul_self_nonneg (rA u))
      _ ≤ (rA ⬝ᵥ rA) * (lam ^ 2 * (rB ⬝ᵥ rB)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hlam2
              (Finset.sum_nonneg fun u _ ↦ mul_self_nonneg (rB u)))
            (Finset.sum_nonneg fun u _ ↦ mul_self_nonneg (rA u))
      _ = (lam / (n : ℝ)) ^ 2 *
            ((A.card : ℝ) * (B.card : ℝ) * ((n : ℝ) - A.card) * ((n : ℝ) - B.card)) := by
          rw [hrA_norm, hrB_norm]
          field_simp [hn_pos.ne']
      _ = (lam / (n : ℝ) * Real.sqrt ((A.card : ℝ) * (B.card : ℝ) *
            ((n : ℝ) - A.card) * ((n : ℝ) - B.card))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hprod_nn]
  have hrhs_nn : 0 ≤ lam / (n : ℝ) * Real.sqrt ((A.card : ℝ) * (B.card : ℝ) *
      ((n : ℝ) - A.card) * ((n : ℝ) - B.card)) := by
    have := hG.lam_nonneg
    positivity
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_final hrhs_nn)

/-- Cut lower bound in an `(n, d, λ)`-weighted graph: for any `A ⊆ V` with `n > 0`,
`e(A, Aᶜ) ≥ (d - λ) |A| (n - |A|) / n`. -/
theorem IsNDLambdaGraph.interWeight_compl_ge [DecidableEq V] {w : V → V → ℝ} {n : ℕ} {d lam : ℝ}
    (hG : IsNDLambdaGraph w n d lam) (hn : 0 < n) (A : Finset V) :
    (d - lam) * (A.card : ℝ) * ((n : ℝ) - A.card) / (n : ℝ) ≤ interWeight w A Aᶜ := by
  have hcompl : (Aᶜ.card : ℝ) = (n : ℝ) - A.card := by
    have hle : A.card ≤ Fintype.card V := Finset.card_le_univ A
    rw [Finset.card_compl, Nat.cast_sub hle, hG.card_eq]
  have hmix := (abs_le.mp (hG.abs_interWeight_sub_le hn A Aᶜ)).1
  rw [hcompl, sub_sub_cancel] at hmix
  have hAn : 0 ≤ (A.card : ℝ) * ((n : ℝ) - A.card) :=
    mul_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.mpr (by rw [← hG.card_eq]; exact_mod_cast Finset.card_le_univ A))
  have hsqrt : Real.sqrt ((A.card : ℝ) * ((n : ℝ) - A.card) * ((n : ℝ) - A.card) * A.card) =
      (A.card : ℝ) * ((n : ℝ) - A.card) := by
    have hsq : (A.card : ℝ) * ((n : ℝ) - A.card) * ((n : ℝ) - A.card) * A.card =
        ((A.card : ℝ) * ((n : ℝ) - A.card)) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq hAn]
  rw [hsqrt] at hmix
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have halg : d * (A.card : ℝ) * ((n : ℝ) - A.card) / (n : ℝ) -
      lam / (n : ℝ) * ((A.card : ℝ) * ((n : ℝ) - A.card)) =
      (d - lam) * (A.card : ℝ) * ((n : ℝ) - A.card) / (n : ℝ) := by
    field_simp [hn_pos.ne']
  linarith

/-- Cut upper bound in an `(n, d, λ)`-weighted graph: for any `A ⊆ V` with `n > 0`,
`e(A, Aᶜ) ≤ (d + λ) |A| (n - |A|) / n`. -/
theorem IsNDLambdaGraph.interWeight_compl_le [DecidableEq V] {w : V → V → ℝ} {n : ℕ} {d lam : ℝ}
    (hG : IsNDLambdaGraph w n d lam) (hn : 0 < n) (A : Finset V) :
    interWeight w A Aᶜ ≤ (d + lam) * (A.card : ℝ) * ((n : ℝ) - A.card) / (n : ℝ) := by
  have hcompl : (Aᶜ.card : ℝ) = (n : ℝ) - A.card := by
    have hle : A.card ≤ Fintype.card V := Finset.card_le_univ A
    rw [Finset.card_compl, Nat.cast_sub hle, hG.card_eq]
  have hmix := (abs_le.mp (hG.abs_interWeight_sub_le hn A Aᶜ)).2
  rw [hcompl, sub_sub_cancel] at hmix
  have hAn : 0 ≤ (A.card : ℝ) * ((n : ℝ) - A.card) :=
    mul_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.mpr (by rw [← hG.card_eq]; exact_mod_cast Finset.card_le_univ A))
  have hsqrt : Real.sqrt ((A.card : ℝ) * ((n : ℝ) - A.card) * ((n : ℝ) - A.card) * A.card) =
      (A.card : ℝ) * ((n : ℝ) - A.card) := by
    have hsq : (A.card : ℝ) * ((n : ℝ) - A.card) * ((n : ℝ) - A.card) * A.card =
        ((A.card : ℝ) * ((n : ℝ) - A.card)) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq hAn]
  rw [hsqrt] at hmix
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have halg : d * (A.card : ℝ) * ((n : ℝ) - A.card) / (n : ℝ) +
      lam / (n : ℝ) * ((A.card : ℝ) * ((n : ℝ) - A.card)) =
      (d + lam) * (A.card : ℝ) * ((n : ℝ) - A.card) / (n : ℝ) := by
    field_simp [hn_pos.ne']
  linarith

/-- **Spectral Modularity Bound**: for any `(n, d, λ)`-weighted graph with `n > 0` and `d > 0`,
`q*(G) ≤ λ / d`. -/
theorem IsNDLambdaGraph.modularity_le_div {w : V → V → ℝ} {n : ℕ} {d lam : ℝ}
    (hG : IsNDLambdaGraph w n d lam) (hn : 0 < n) (hd : 0 < d) :
    modularity w ≤ lam / d := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (hG.card_eq ▸ hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2tot : 2 * totalWeight w = d * (n : ℝ) := by
    rw [two_mul_totalWeight_of_isRegularWeight hG.isRegularWeight, hG.card_eq]
  have htot0 : totalWeight w ≠ 0 := by linarith [mul_pos hd hn_pos]
  rw [modularity_le_iff]
  intro P
  rw [partitionModularity_def, edgeContribution_eq_one_sub htot0,
    degreeTax_of_isRegularWeight hG.isRegularWeight hd, hG.card_eq]
  have hsum_card : ∑ A ∈ P.parts, (A.card : ℝ) = (n : ℝ) := by
    have hc := P.sum_card_parts
    rw [Finset.card_univ, hG.card_eq] at hc
    exact_mod_cast hc
  have hcut_sum :
      ∑ A ∈ P.parts, (d - lam) * (A.card : ℝ) * ((n : ℝ) - A.card) / (d * (n : ℝ) ^ 2) ≤
        ∑ A ∈ P.parts, interWeight w A Aᶜ / (2 * totalWeight w) := by
    rw [h2tot]
    refine Finset.sum_le_sum fun A _ ↦ ?_
    have hlow := hG.interWeight_compl_ge hn A
    have hdn : 0 < d * (n : ℝ) := mul_pos hd hn_pos
    have hdiv := div_le_div_of_nonneg_right hlow hdn.le
    convert hdiv using 1
    field_simp [hn_pos.ne', hd.ne']
  have hid : 1 -
      (∑ A ∈ P.parts, (d - lam) * (A.card : ℝ) * ((n : ℝ) - A.card) / (d * (n : ℝ) ^ 2)) -
      (∑ A ∈ P.parts, (A.card : ℝ) ^ 2 / (n : ℝ) ^ 2) =
      lam / d - ∑ A ∈ P.parts, lam * (A.card : ℝ) ^ 2 / (d * (n : ℝ) ^ 2) := by
    have h1 : ∑ A ∈ P.parts,
        ((d - lam) * (A.card : ℝ) * ((n : ℝ) - A.card) / (d * (n : ℝ) ^ 2) +
          (A.card : ℝ) ^ 2 / (n : ℝ) ^ 2 -
          lam * (A.card : ℝ) ^ 2 / (d * (n : ℝ) ^ 2)) =
        ((d - lam) / (d * (n : ℝ))) * ∑ A ∈ P.parts, (A.card : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      field_simp [hd.ne', hn_pos.ne']
      ring
    rw [hsum_card] at h1
    have h2 : (d - lam) / (d * (n : ℝ)) * (n : ℝ) = 1 - lam / d := by
      field_simp [hd.ne', hn_pos.ne']
    rw [h2] at h1
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1
    linarith
  have hrem_nn : 0 ≤ ∑ A ∈ P.parts, lam * (A.card : ℝ) ^ 2 / (d * (n : ℝ) ^ 2) :=
    Finset.sum_nonneg fun A _ ↦
      div_nonneg (mul_nonneg hG.lam_nonneg (sq_nonneg _)) (by positivity)
  linarith

end NDLambda

end Papers.arxiv_2609_07896
