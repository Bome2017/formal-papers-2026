module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Jürgen Hemmer, Florian Plaswig,
   Daniel Durstewitz, "A Minimal Interpretable Architecture for Zero-Shot Reconstruction of
   Dynamical Systems", arXiv:2607.14937 (v1), https://arxiv.org/abs/2607.14937. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Finset.Sort

/-!
# Core Definitions for DynaBase

Defines the nearest-neighbor context lookup $\tau(\bm{z})$, Voronoi state-space partition,
general recursive affine nearest-neighbor maps, the two-parameter DynaBase map $f_{\alpha,\beta}$,
its one-parameter self-consistent reduction $f_\alpha$, orthogonal group action on Euclidean
state space, and discrete-time trajectories.

## Main declarations

- `Papers.«arxiv-2607.14937».ctxIdx0`, `Papers.«arxiv-2607.14937».ctxIdx1`: canonical embeddings of
  prefix indices $s \in \{0, \dots, T_C - 2\}$ as $s$ and $s + 1$ in `Fin T_C`.
- `Papers.«arxiv-2607.14937».nnIndex`: Euclidean nearest-neighbor context lookup $\tau(\bm{z})$
  with smallest-index tie-breaking.
- `Papers.«arxiv-2607.14937».voronoiCell`: Voronoi cell $V_s = \{\bm{z} \mid \tau(\bm{z}) = s\}$.
- `Papers.«arxiv-2607.14937».recursiveAffineNN`: general recursive affine nearest-neighbor map.
- `Papers.«arxiv-2607.14937».dynaBase`: two-parameter DynaBase update $f_{\alpha,\beta}$.
- `Papers.«arxiv-2607.14937».selfConsistentDynaBase`: one-parameter self-consistent DynaBase
  update $f_\alpha$.
- `Papers.«arxiv-2607.14937».dynaBaseOrbit`: discrete-time rollout of a state-space map.

## Source correspondence

- `arXiv:2607.14937v1`, Section 3.2 (`eq:linear-general`, `eq:tau`), Section 3.3
  (`eq:dynabase`, `eq:self-consistent-one-param`), Section 3.4 (`eq:linear-regression`),
  Section 4.3 (`sec:results-forecasting-strategy`), and Section B (`sec:proofs`).
-/

public section

namespace Papers.arxiv_2607_14937

open scoped BigOperators Matrix

/-- Embeds a prefix context index $s < T_C - 1$ into `Fin T_C` as $s$. -/
@[expose] def ctxIdx0 {T_C : ℕ} (hT : 2 ≤ T_C) (s : Fin (T_C - 1)) : Fin T_C :=
  ⟨s.1, by omega⟩

/-- Embeds a prefix context index $s < T_C - 1$ into `Fin T_C` as $s + 1$. -/
@[expose] def ctxIdx1 {T_C : ℕ} (hT : 2 ≤ T_C) (s : Fin (T_C - 1)) : Fin T_C :=
  ⟨s.1 + 1, by omega⟩

@[simp]
theorem val_ctxIdx0 {T_C : ℕ} (hT : 2 ≤ T_C) (s : Fin (T_C - 1)) :
    (ctxIdx0 hT s).1 = s.1 :=
  rfl

@[simp]
theorem val_ctxIdx1 {T_C : ℕ} (hT : 2 ≤ T_C) (s : Fin (T_C - 1)) :
    (ctxIdx1 hT s).1 = s.1 + 1 :=
  rfl

/-- Action of an orthogonal matrix $Q \in O(N)$ on $\mathbb{R}^N$. -/
noncomputable def orthAction {N : ℕ} (Q : Matrix.orthogonalGroup (Fin N) ℝ)
    (z : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (Q.1.mulVec (WithLp.ofLp z))

@[simp]
theorem orthAction_apply {N : ℕ} (Q : Matrix.orthogonalGroup (Fin N) ℝ)
    (z : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    orthAction Q z i = ∑ j : Fin N, Q.1 i j * z j := by
  simp [orthAction, Matrix.mulVec, dotProduct]

@[simp]
theorem orthAction_zero {N : ℕ} (Q : Matrix.orthogonalGroup (Fin N) ℝ) :
    orthAction Q 0 = 0 := by
  ext i
  simp [orthAction]

@[simp]
theorem orthAction_add {N : ℕ} (Q : Matrix.orthogonalGroup (Fin N) ℝ)
    (x y : EuclideanSpace ℝ (Fin N)) :
    orthAction Q (x + y) = orthAction Q x + orthAction Q y := by
  ext i
  simp [orthAction, Matrix.mulVec_add]

@[simp]
theorem orthAction_sub {N : ℕ} (Q : Matrix.orthogonalGroup (Fin N) ℝ)
    (x y : EuclideanSpace ℝ (Fin N)) :
    orthAction Q (x - y) = orthAction Q x - orthAction Q y := by
  ext i
  simp [orthAction, Matrix.mulVec_sub]

@[simp]
theorem orthAction_smul {N : ℕ} (Q : Matrix.orthogonalGroup (Fin N) ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    orthAction Q (c • x) = c • orthAction Q x := by
  ext i
  simp [orthAction, Matrix.mulVec_smul]

/-- Orthogonal transformations preserve the Euclidean norm on $\mathbb{R}^N$. -/
@[simp]
theorem norm_orthAction {N : ℕ} (Q : Matrix.orthogonalGroup (Fin N) ℝ)
    (z : EuclideanSpace ℝ (Fin N)) :
    ‖orthAction Q z‖ = ‖z‖ := by
  have hQ : (Q.1)ᵀ * Q.1 = 1 := (Unitary.mem_iff.mp Q.2).1
  have hsq : ‖orthAction Q z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [orthAction_apply, sq]
    calc
      ∑ i : Fin N, (∑ j : Fin N, Q.1 i j * z j) * (∑ k : Fin N, Q.1 i k * z k)
          = ∑ j : Fin N, ∑ k : Fin N, (∑ i : Fin N, Q.1 i j * Q.1 i k) * (z j * z k) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ j : Fin N, ∑ k : Fin N, ((Q.1)ᵀ * Q.1) j k * (z j * z k) := by
            simp [Matrix.mul_apply]
      _ = ∑ j : Fin N, z j * z j := by
            rw [hQ]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Matrix.one_apply]
  nlinarith [norm_nonneg (orthAction Q z), norm_nonneg z]

/-- Nearest-neighbor index $\tau(\bm{z}) \in \{0, \dots, T_C - 2\}$ minimizing the Euclidean
distance $\|\bm{c}_s - \bm{z}\|_2$ over prefix context indices $s < T_C - 1$, breaking ties by
the smallest index. -/
noncomputable def nnIndex {N T_C : ℕ} (C : Fin T_C → EuclideanSpace ℝ (Fin N))
    (hT : 2 ≤ T_C) (z : EuclideanSpace ℝ (Fin N)) : Fin (T_C - 1) :=
  let _ : Nonempty (Fin (T_C - 1)) := ⟨⟨0, by omega⟩⟩
  let minDist : ℝ :=
    Finset.univ.inf' Finset.univ_nonempty (fun s : Fin (T_C - 1) ↦ ‖C (ctxIdx0 hT s) - z‖)
  let minimizers : Finset (Fin (T_C - 1)) :=
    Finset.univ.filter (fun s : Fin (T_C - 1) ↦ ‖C (ctxIdx0 hT s) - z‖ = minDist)
  have hne : minimizers.Nonempty := by
    obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun s : Fin (T_C - 1) ↦ ‖C (ctxIdx0 hT s) - z‖)
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs.symm⟩⟩
  minimizers.min' hne

/-- Distance at `nnIndex` equals the minimum distance over all prefix context points. -/
theorem norm_sub_nnIndex_eq_inf' {N T_C : ℕ} (C : Fin T_C → EuclideanSpace ℝ (Fin N))
    (hT : 2 ≤ T_C) (z : EuclideanSpace ℝ (Fin N)) :
    ‖C (ctxIdx0 hT (nnIndex C hT z)) - z‖ =
      let _ : Nonempty (Fin (T_C - 1)) := ⟨⟨0, by omega⟩⟩
      Finset.univ.inf' Finset.univ_nonempty (fun s : Fin (T_C - 1) ↦ ‖C (ctxIdx0 hT s) - z‖) := by
  let _ : Nonempty (Fin (T_C - 1)) := ⟨⟨0, by omega⟩⟩
  have hmem : nnIndex C hT z ∈ Finset.univ.filter (fun s : Fin (T_C - 1) ↦
      ‖C (ctxIdx0 hT s) - z‖ =
        Finset.univ.inf' Finset.univ_nonempty (fun s : Fin (T_C - 1) ↦ ‖C (ctxIdx0 hT s) - z‖)) :=
    Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hmem).2

/-- `nnIndex` achieves minimal Euclidean distance among all prefix context indices. -/
theorem nnIndex_le {N T_C : ℕ} (C : Fin T_C → EuclideanSpace ℝ (Fin N))
    (hT : 2 ≤ T_C) (z : EuclideanSpace ℝ (Fin N)) (s : Fin (T_C - 1)) :
    ‖C (ctxIdx0 hT (nnIndex C hT z)) - z‖ ≤ ‖C (ctxIdx0 hT s) - z‖ := by
  let _ : Nonempty (Fin (T_C - 1)) := ⟨⟨0, by omega⟩⟩
  rw [norm_sub_nnIndex_eq_inf']
  exact Finset.inf'_le (fun r : Fin (T_C - 1) ↦ ‖C (ctxIdx0 hT r) - z‖) (Finset.mem_univ s)

/-- Tie-breaking rule: any index attaining the minimal distance is at least `nnIndex`. -/
theorem nnIndex_min_of_eq {N T_C : ℕ} (C : Fin T_C → EuclideanSpace ℝ (Fin N))
    (hT : 2 ≤ T_C) (z : EuclideanSpace ℝ (Fin N)) (s : Fin (T_C - 1))
    (hs : ‖C (ctxIdx0 hT s) - z‖ = ‖C (ctxIdx0 hT (nnIndex C hT z)) - z‖) :
    nnIndex C hT z ≤ s := by
  let _ : Nonempty (Fin (T_C - 1)) := ⟨⟨0, by omega⟩⟩
  rw [norm_sub_nnIndex_eq_inf'] at hs
  exact Finset.min'_le _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)

/-- Characterization of `nnIndex C hT z = s₀`. -/
theorem nnIndex_eq_iff {N T_C : ℕ} (C : Fin T_C → EuclideanSpace ℝ (Fin N))
    (hT : 2 ≤ T_C) (z : EuclideanSpace ℝ (Fin N)) (s₀ : Fin (T_C - 1)) :
    nnIndex C hT z = s₀ ↔
      (∀ s : Fin (T_C - 1), ‖C (ctxIdx0 hT s₀) - z‖ ≤ ‖C (ctxIdx0 hT s) - z‖) ∧
        (∀ s : Fin (T_C - 1), ‖C (ctxIdx0 hT s) - z‖ = ‖C (ctxIdx0 hT s₀) - z‖ → s₀ ≤ s) := by
  constructor
  · rintro rfl
    exact ⟨nnIndex_le C hT z, nnIndex_min_of_eq C hT z⟩
  · rintro ⟨hle, hmin⟩
    apply le_antisymm
    · apply nnIndex_min_of_eq C hT z s₀
      exact le_antisymm (hle (nnIndex C hT z)) (nnIndex_le C hT z s₀)
    · exact hmin (nnIndex C hT z)
        (le_antisymm (nnIndex_le C hT z s₀) (hle (nnIndex C hT z)))

/-- Exact match at `s₀` with no earlier duplicate selects `nnIndex = s₀`. -/
theorem nnIndex_eq_of_eq {N T_C : ℕ} (C : Fin T_C → EuclideanSpace ℝ (Fin N))
    (hT : 2 ≤ T_C) (s₀ : Fin (T_C - 1))
    (hdistinct : ∀ s : Fin (T_C - 1), s < s₀ → C (ctxIdx0 hT s) ≠ C (ctxIdx0 hT s₀)) :
    nnIndex C hT (C (ctxIdx0 hT s₀)) = s₀ := by
  rw [nnIndex_eq_iff]
  refine ⟨fun s ↦ by simp, fun s hs ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  simp only [sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at hs
  exact hdistinct s hlt hs

/-- Orthogonal transformations leave the nearest-neighbor index invariant. -/
theorem nnIndex_orthogonal {N T_C : ℕ} (Q : Matrix.orthogonalGroup (Fin N) ℝ)
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    (z : EuclideanSpace ℝ (Fin N)) :
    nnIndex (fun i ↦ orthAction Q (C i)) hT (orthAction Q z) = nnIndex C hT z := by
  rw [nnIndex_eq_iff]
  refine ⟨fun s ↦ ?_, fun s hs ↦ ?_⟩
  · simpa only [← orthAction_sub, norm_orthAction] using nnIndex_le C hT z s
  · simp only [← orthAction_sub, norm_orthAction] at hs
    exact nnIndex_min_of_eq C hT z s hs

/-- Joint spatial translations leave the nearest-neighbor index invariant. -/
theorem nnIndex_translate {N T_C : ℕ} (v : EuclideanSpace ℝ (Fin N))
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    (z : EuclideanSpace ℝ (Fin N)) :
    nnIndex (fun i ↦ C i + v) hT (z + v) = nnIndex C hT z := by
  rw [nnIndex_eq_iff]
  refine ⟨fun s ↦ ?_, fun s hs ↦ ?_⟩
  · simpa only [add_sub_add_right_eq_sub] using nnIndex_le C hT z s
  · simp only [add_sub_add_right_eq_sub] at hs
    exact nnIndex_min_of_eq C hT z s hs

/-- Voronoi cell $V_s = \{\bm{z} \in \mathbb{R}^N \mid \tau(\bm{z}) = s\}$ induced by the
nearest-neighbor lookup. -/
def voronoiCell {N T_C : ℕ} (C : Fin T_C → EuclideanSpace ℝ (Fin N))
    (hT : 2 ≤ T_C) (s : Fin (T_C - 1)) : Set (EuclideanSpace ℝ (Fin N)) :=
  {z | nnIndex C hT z = s}

@[simp]
theorem mem_voronoiCell_iff {N T_C : ℕ} (C : Fin T_C → EuclideanSpace ℝ (Fin N))
    (hT : 2 ≤ T_C) (s : Fin (T_C - 1)) (z : EuclideanSpace ℝ (Fin N)) :
    z ∈ voronoiCell C hT s ↔ nnIndex C hT z = s :=
  Iff.rfl

/-- Distinct Voronoi cells are pairwise disjoint. -/
theorem voronoiCell_pairwiseDisjoint {N T_C : ℕ} (C : Fin T_C → EuclideanSpace ℝ (Fin N))
    (hT : 2 ≤ T_C) :
    Pairwise fun s₁ s₂ ↦ Disjoint (voronoiCell C hT s₁) (voronoiCell C hT s₂) := by
  intro s₁ s₂ hne
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  exact hne (hz₁.symm.trans hz₂)

/-- The Voronoi cells partition $\mathbb{R}^N$. -/
theorem iUnion_voronoiCell {N T_C : ℕ} (C : Fin T_C → EuclideanSpace ℝ (Fin N))
    (hT : 2 ≤ T_C) :
    (⋃ s : Fin (T_C - 1), voronoiCell C hT s) = Set.univ := by
  ext z
  simp only [Set.mem_iUnion, mem_voronoiCell_iff, Set.mem_univ, iff_true]
  exact ⟨nnIndex C hT z, rfl⟩

/-- General recursive affine nearest-neighbor map
$f_{\mathrm{Linear}}(\bm{z}, \bm{C}) = \bm{A}\bm{z} + \bm{B}^{(1)}\bm{c}_{\tau(\bm{z})}
+ \bm{B}^{(2)}\bm{c}_{\tau(\bm{z})+1} + \tilde{\bm{h}}$. -/
@[expose] noncomputable def recursiveAffineNN {N T_C : ℕ}
    (A B₁ B₂ : Matrix (Fin N) (Fin N) ℝ) (h : EuclideanSpace ℝ (Fin N))
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    (z : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (A.mulVec (WithLp.ofLp z)) +
    WithLp.toLp 2 (B₁.mulVec (WithLp.ofLp (C (ctxIdx0 hT (nnIndex C hT z))))) +
    WithLp.toLp 2 (B₂.mulVec (WithLp.ofLp (C (ctxIdx1 hT (nnIndex C hT z))))) + h

/-- Definitional expansion of `recursiveAffineNN`. -/
theorem recursiveAffineNN_def {N T_C : ℕ}
    (A B₁ B₂ : Matrix (Fin N) (Fin N) ℝ) (h : EuclideanSpace ℝ (Fin N))
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    (z : EuclideanSpace ℝ (Fin N)) :
    recursiveAffineNN A B₁ B₂ h C hT z =
      WithLp.toLp 2 (A.mulVec (WithLp.ofLp z)) +
        WithLp.toLp 2 (B₁.mulVec (WithLp.ofLp (C (ctxIdx0 hT (nnIndex C hT z))))) +
        WithLp.toLp 2 (B₂.mulVec (WithLp.ofLp (C (ctxIdx1 hT (nnIndex C hT z))))) + h :=
  rfl

/-- Two-parameter DynaBase update rule
$f_{\alpha,\beta}(\bm{z}) = \alpha \bm{z} + \beta \bm{c}_{\tau(\bm{z})}
+ (1 - \alpha - \beta) \bm{c}_{\tau(\bm{z})+1}$. -/
@[expose] noncomputable def dynaBase {N T_C : ℕ} (C : Fin T_C → EuclideanSpace ℝ (Fin N))
    (hT : 2 ≤ T_C) (α β : ℝ) (z : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  α • z + β • C (ctxIdx0 hT (nnIndex C hT z)) +
    (1 - α - β) • C (ctxIdx1 hT (nnIndex C hT z))

/-- Definitional expansion of `dynaBase`. -/
theorem dynaBase_def {N T_C : ℕ} (C : Fin T_C → EuclideanSpace ℝ (Fin N))
    (hT : 2 ≤ T_C) (α β : ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    dynaBase C hT α β z =
      α • z + β • C (ctxIdx0 hT (nnIndex C hT z)) +
        (1 - α - β) • C (ctxIdx1 hT (nnIndex C hT z)) :=
  rfl

/-- Inside Voronoi cell $V_s = \{\bm{z} \mid \tau(\bm{z}) = s\}$, DynaBase restricts to the
strictly affine map $\bm{z} \mapsto \alpha \bm{z} + \tilde{\bm{c}}_s$ with cell offset
$\tilde{\bm{c}}_s = \beta \bm{c}_s + (1 - \alpha - \beta) \bm{c}_{s+1}$. -/
theorem dynaBase_eq_on_voronoiCell {N T_C : ℕ} (C : Fin T_C → EuclideanSpace ℝ (Fin N))
    (hT : 2 ≤ T_C) (α β : ℝ) (s : Fin (T_C - 1))
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ voronoiCell C hT s) :
    dynaBase C hT α β z =
      α • z + (β • C (ctxIdx0 hT s) + (1 - α - β) • C (ctxIdx1 hT s)) := by
  have hs : nnIndex C hT z = s := hz
  simp only [dynaBase_def, hs]
  abel

/-- Reparameterized form used for one-step linear regression (`eq:linear-regression`). -/
theorem dynaBase_reparam {N T_C : ℕ} (C : Fin T_C → EuclideanSpace ℝ (Fin N))
    (hT : 2 ≤ T_C) (α β : ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    dynaBase C hT α β z - C (ctxIdx1 hT (nnIndex C hT z)) =
      α • (z - C (ctxIdx1 hT (nnIndex C hT z))) +
        β • (C (ctxIdx0 hT (nnIndex C hT z)) - C (ctxIdx1 hT (nnIndex C hT z))) := by
  simp only [dynaBase]
  module

/-- One-parameter self-consistent DynaBase update rule
$f_\alpha(\bm{z}) = \alpha (\bm{z} - \bm{c}_{\tau(\bm{z})}) + \bm{c}_{\tau(\bm{z})+1}$. -/
@[expose] noncomputable def selfConsistentDynaBase {N T_C : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C) (α : ℝ)
    (z : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  α • (z - C (ctxIdx0 hT (nnIndex C hT z))) + C (ctxIdx1 hT (nnIndex C hT z))

/-- Definitional expansion of `selfConsistentDynaBase`. -/
theorem selfConsistentDynaBase_def {N T_C : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C) (α : ℝ)
    (z : EuclideanSpace ℝ (Fin N)) :
    selfConsistentDynaBase C hT α z =
      α • (z - C (ctxIdx0 hT (nnIndex C hT z))) + C (ctxIdx1 hT (nnIndex C hT z)) :=
  rfl

/-- The self-consistent map $f_\alpha$ is the $\beta = -\alpha$ slice of $f_{\alpha,\beta}$. -/
theorem selfConsistentDynaBase_eq_dynaBase {N T_C : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C) (α : ℝ)
    (z : EuclideanSpace ℝ (Fin N)) :
    selfConsistentDynaBase C hT α z = dynaBase C hT α (-α) z := by
  simp only [selfConsistentDynaBase, dynaBase]
  module

/-- Self-consistency: on distinct context points $\bm{c}_i$ ($i < T_C - 1$),
$f_\alpha(\bm{c}_i) = \bm{c}_{i+1}$ for every $\alpha \in \mathbb{R}$. -/
theorem selfConsistentDynaBase_context {N T_C : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C) (α : ℝ)
    (s : Fin (T_C - 1))
    (hdistinct : ∀ r : Fin (T_C - 1), r < s → C (ctxIdx0 hT r) ≠ C (ctxIdx0 hT s)) :
    selfConsistentDynaBase C hT α (C (ctxIdx0 hT s)) = C (ctxIdx1 hT s) := by
  simp [selfConsistentDynaBase, nnIndex_eq_of_eq C hT s hdistinct]

/-- Self-consistency reduction (`eq:self-consistent-one-param`): at a context point $\bm{c}_s$
with no earlier duplicate and $\bm{c}_s \ne \bm{c}_{s+1}$, exact one-step recovery
$f_{\alpha,\beta}(\bm{c}_s) = \bm{c}_{s+1}$ holds if and only if $\beta = -\alpha$. -/
theorem selfConsistent_iff_beta_eq_neg_alpha {N T_C : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C) (α β : ℝ)
    (s : Fin (T_C - 1))
    (hdistinct : ∀ r : Fin (T_C - 1), r < s → C (ctxIdx0 hT r) ≠ C (ctxIdx0 hT s))
    (hstep : C (ctxIdx0 hT s) ≠ C (ctxIdx1 hT s)) :
    dynaBase C hT α β (C (ctxIdx0 hT s)) = C (ctxIdx1 hT s) ↔ β = -α := by
  rw [dynaBase_def, nnIndex_eq_of_eq C hT s hdistinct]
  constructor
  · intro heq
    have hsub : (α + β) • (C (ctxIdx0 hT s) - C (ctxIdx1 hT s)) = 0 := by
      calc
        (α + β) • (C (ctxIdx0 hT s) - C (ctxIdx1 hT s))
            = (α • C (ctxIdx0 hT s) + β • C (ctxIdx0 hT s) +
                (1 - α - β) • C (ctxIdx1 hT s)) - C (ctxIdx1 hT s) := by module
        _ = 0 := sub_eq_zero.mpr heq
    rcases smul_eq_zero.mp hsub with hab | hdiff
    · linarith
    · exact absurd (sub_eq_zero.mp hdiff) hstep
  · rintro rfl
    module

/-- At $\alpha = 0$, $f_0(\bm{z}) = \bm{c}_{\tau(\bm{z})+1}$ snaps directly to the successor
of the nearest neighbor. -/
@[simp]
theorem selfConsistentDynaBase_zero {N T_C : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    (z : EuclideanSpace ℝ (Fin N)) :
    selfConsistentDynaBase C hT 0 z = C (ctxIdx1 hT (nnIndex C hT z)) := by
  simp [selfConsistentDynaBase]

/-- At $\alpha = 1$, $f_1(\bm{z}) - \bm{z} = \bm{c}_{\tau(\bm{z})+1} - \bm{c}_{\tau(\bm{z})}$
implements a forward-Euler flow-mimicry increment. -/
theorem selfConsistentDynaBase_one_sub {N T_C : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    (z : EuclideanSpace ℝ (Fin N)) :
    selfConsistentDynaBase C hT 1 z - z =
      C (ctxIdx1 hT (nnIndex C hT z)) - C (ctxIdx0 hT (nnIndex C hT z)) := by
  simp only [selfConsistentDynaBase, one_smul]
  abel

/-- Discrete-time trajectory $\bm{z}_t = f^{[t]}(\bm{z}_0)$ generated by iterating a map $f$. -/
def dynaBaseOrbit {X : Type*} (f : X → X) (z₀ : X) (t : ℕ) : X :=
  f^[t] z₀

@[simp]
theorem dynaBaseOrbit_zero {X : Type*} (f : X → X) (z₀ : X) :
    dynaBaseOrbit f z₀ 0 = z₀ := by
  simp [dynaBaseOrbit]

@[simp]
theorem dynaBaseOrbit_succ {X : Type*} (f : X → X) (z₀ : X) (t : ℕ) :
    dynaBaseOrbit f z₀ (t + 1) = f (dynaBaseOrbit f z₀ t) := by
  simp [dynaBaseOrbit, Function.iterate_succ_apply']

end Papers.arxiv_2607_14937
