module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliasghar Sarizadeh, "Equicontinuity of the
   Hutchinson operator $F$ and sensitivity of $F_-$", arXiv:2601.18530,
   https://arxiv.org/abs/2601.18530. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Sets.Compacts
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Definitions and Basic API for Hutchinson Equicontinuity and Sensitivity

Core definitions from Section 1 of Sarizadeh (`arXiv:2601.18530`) for an iterated function system
$\mathcal{F} = \{f_1, \dots, f_k\}$ of homeomorphisms on a compact metric space $(X, d)$, its
inverse system $\mathcal{F}_- = \{f_1^{-1}, \dots, f_k^{-1}\}$, the Hutchinson operator $F$ on
nonempty compact subsets $\mathcal{K}(X)$, the supremum Hausdorff metric $d_F$, and equicontinuity
and sensitivity of $F$.

## Main declarations
- `Papers.arxiv_2601_18530.invIFS`: inverse IFS $\mathcal{F}_- = \{f_i^{-1}\}$.
- `Papers.arxiv_2601_18530.wordMap`, `Papers.arxiv_2601_18530.invWordMap`: word compositions
  $f_\omega^n$ and $f_\omega^{-n}$.
- `Papers.arxiv_2601_18530.hutchinsonOpOfHomeo`: Hutchinson operator $F : \mathcal{K}(X) \to
  \mathcal{K}(X)$ built on `Dynamics.hutchinsonOp`.
- `Papers.arxiv_2601_18530.hutchinsonSupDist`, `Papers.arxiv_2601_18530.WithHutchinsonDist`:
  metric $d_F(x_1, x_2) = \sup_{n \in \mathbb{N}} d_H(F^n(x_1), F^n(x_2))$ and type synonym
  equipping $X$ with $d_F$.
- `Papers.arxiv_2601_18530.IsSensitivePoint`, `Papers.arxiv_2601_18530.IsEquicontinuousPoint`,
  `Papers.arxiv_2601_18530.eqSet`, `Papers.arxiv_2601_18530.IsEquicontinuousOp`,
  `Papers.arxiv_2601_18530.IsSensitiveOp`: pointwise and global equicontinuity and sensitivity.
- `Papers.arxiv_2601_18530.IsSymmetricIFS`, `Papers.arxiv_2601_18530.IsPhaseSpaceAttractor`,
  `Papers.arxiv_2601_18530.IsMinimalIFS`: symmetry, attractor, and minimality predicates.
-/

@[expose] public section

namespace Papers.arxiv_2601_18530

open TopologicalSpace Metric Filter

section IFSDefinitions

variable {ι X : Type*}

/-- The inverse iterated function system $\mathcal{F}_- = \{f_1^{-1}, \dots, f_k^{-1}\}$ of a
collection $\mathcal{F} = \{f_1, \dots, f_k\}$ of homeomorphisms. -/
abbrev invIFS [TopologicalSpace X] (f : ι → X ≃ₜ X) : ι → X ≃ₜ X :=
  fun i ↦ (f i).symm

/-- Evaluation of `invIFS`. -/
@[simp] lemma invIFS_apply [TopologicalSpace X] (f : ι → X ≃ₜ X) (i : ι) :
    invIFS f i = (f i).symm := rfl

/-- Double inversion restores the original IFS. -/
@[simp] lemma invIFS_invIFS [TopologicalSpace X] (f : ι → X ≃ₜ X) :
    invIFS (invIFS f) = f := by
  ext i x; rfl

/-- Word composition $f_\omega^n(x) = f_{\omega_{n-1}} \circ \dots \circ f_{\omega_0}(x)$ with
$f_\omega^0 = \mathrm{id}_X$. -/
def wordMap [TopologicalSpace X] (f : ι → X ≃ₜ X) (ω : ℕ → ι) : ℕ → X → X
  | 0, x => x
  | n + 1, x => f (ω n) (wordMap f ω n x)

/-- At length `0`, `wordMap f ω 0` is the identity. -/
@[simp] lemma wordMap_zero [TopologicalSpace X] (f : ι → X ≃ₜ X) (ω : ℕ → ι) (x : X) :
    wordMap f ω 0 x = x := rfl

/-- Step recurrence for `wordMap`. -/
@[simp] lemma wordMap_succ [TopologicalSpace X] (f : ι → X ≃ₜ X) (ω : ℕ → ι) (n : ℕ) (x : X) :
    wordMap f ω (n + 1) x = f (ω n) (wordMap f ω n x) := rfl

/-- Each word map `wordMap f ω n` is continuous. -/
lemma continuous_wordMap [TopologicalSpace X] (f : ι → X ≃ₜ X) (ω : ℕ → ι) (n : ℕ) :
    Continuous (wordMap f ω n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact (f (ω n)).continuous.comp ih

/-- Inverse word composition $f_\omega^{-n}(x) = f_{\omega_{n-1}}^{-1} \circ \dots \circ
f_{\omega_0}^{-1}(x)$. -/
def invWordMap [TopologicalSpace X] (f : ι → X ≃ₜ X) (ω : ℕ → ι) (n : ℕ) : X → X :=
  wordMap (invIFS f) ω n

/-- Definitional unfolding of `invWordMap`. -/
lemma invWordMap_def [TopologicalSpace X] (f : ι → X ≃ₜ X) (ω : ℕ → ι) (n : ℕ) :
    invWordMap f ω n = wordMap (invIFS f) ω n := rfl

/-- At length `0`, `invWordMap f ω 0` is the identity. -/
@[simp] lemma invWordMap_zero [TopologicalSpace X] (f : ι → X ≃ₜ X) (ω : ℕ → ι) (x : X) :
    invWordMap f ω 0 x = x := rfl

/-- Step recurrence for `invWordMap`. -/
@[simp] lemma invWordMap_succ [TopologicalSpace X] (f : ι → X ≃ₜ X) (ω : ℕ → ι) (n : ℕ) (x : X) :
    invWordMap f ω (n + 1) x = (f (ω n)).symm (invWordMap f ω n x) := rfl

/-- The Hutchinson operator $F : \mathcal{K}(X) \to \mathcal{K}(X)$ of a finite nonempty IFS of
homeomorphisms, defined via `Dynamics.hutchinsonOp`. -/
noncomputable def hutchinsonOpOfHomeo [Fintype ι] [Nonempty ι] [TopologicalSpace X]
    (f : ι → X ≃ₜ X) : NonemptyCompacts X → NonemptyCompacts X :=
  Dynamics.hutchinsonOp (fun i ↦ (f i : X → X)) (fun i ↦ (f i).continuous)

/-- Underlying set of `hutchinsonOpOfHomeo f K`. -/
@[simp] lemma coe_hutchinsonOpOfHomeo [Fintype ι] [Nonempty ι] [TopologicalSpace X]
    (f : ι → X ≃ₜ X) (K : NonemptyCompacts X) :
    (hutchinsonOpOfHomeo f K : Set X) = ⋃ i : ι, f i '' (K : Set X) :=
  Dynamics.coe_hutchinsonOp (fun i ↦ (f i : X → X)) (fun i ↦ (f i).continuous) K

/-- Membership in `hutchinsonOpOfHomeo f K`. -/
@[simp] lemma mem_hutchinsonOpOfHomeo [Fintype ι] [Nonempty ι] [TopologicalSpace X]
    (f : ι → X ≃ₜ X) (K : NonemptyCompacts X) {x : X} :
    x ∈ hutchinsonOpOfHomeo f K ↔ ∃ i : ι, ∃ y ∈ K, f i y = x :=
  Dynamics.mem_hutchinsonOp (fun i ↦ (f i : X → X)) (fun i ↦ (f i).continuous) K

/-- Monotonicity of `hutchinsonOpOfHomeo`. -/
lemma hutchinsonOpOfHomeo_mono [Fintype ι] [Nonempty ι] [TopologicalSpace X]
    (f : ι → X ≃ₜ X) {A B : NonemptyCompacts X} (hAB : A ≤ B) :
    hutchinsonOpOfHomeo f A ≤ hutchinsonOpOfHomeo f B :=
  Dynamics.hutchinsonOp_mono (fun i ↦ (f i : X → X)) (fun i ↦ (f i).continuous) hAB

/-- Monotonicity of iterates of `hutchinsonOpOfHomeo`. -/
lemma hutchinsonOpOfHomeo_iterate_mono [Fintype ι] [Nonempty ι] [TopologicalSpace X]
    (f : ι → X ≃ₜ X) (n : ℕ) {A B : NonemptyCompacts X} (hAB : A ≤ B) :
    (hutchinsonOpOfHomeo f)^[n] A ≤ (hutchinsonOpOfHomeo f)^[n] B := by
  induction n generalizing A B with
  | zero => exact hAB
  | succ n ih =>
      simp only [Function.iterate_succ_apply]
      exact ih (hutchinsonOpOfHomeo_mono f hAB)

/-- Every word image `wordMap f ω n x` belongs to the `n`-th iterate `F^n({x})`. -/
lemma wordMap_mem_hutchinsonOp_iterate [Fintype ι] [Nonempty ι] [TopologicalSpace X]
    (f : ι → X ≃ₜ X) (ω : ℕ → ι) (n : ℕ) (x : X) :
    wordMap f ω n x ∈ ((hutchinsonOpOfHomeo f)^[n] {x} : Set X) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', SetLike.mem_coe, mem_hutchinsonOpOfHomeo]
      exact ⟨ω n, wordMap f ω n x, ih, rfl⟩

/-- Conversely, every point of `F^n({x})` is `wordMap f ω n x` for some word `ω : ℕ → ι`. -/
lemma exists_word_of_mem_hutchinsonOp_iterate [Fintype ι] [Nonempty ι] [TopologicalSpace X]
    (f : ι → X ≃ₜ X) (n : ℕ) (x y : X)
    (hy : y ∈ ((hutchinsonOpOfHomeo f)^[n] {x} : Set X)) :
    ∃ ω : ℕ → ι, wordMap f ω n x = y := by
  induction n generalizing y with
  | zero =>
      simp only [Function.iterate_zero_apply, NonemptyCompacts.coe_singleton,
        Set.mem_singleton_iff] at hy
      exact ⟨fun _ ↦ Classical.arbitrary ι, hy.symm⟩
  | succ n ih =>
      rw [Function.iterate_succ_apply', SetLike.mem_coe, mem_hutchinsonOpOfHomeo] at hy
      rcases hy with ⟨i, z, hz, rfl⟩
      obtain ⟨ω, rfl⟩ := ih z hz
      refine ⟨fun k ↦ if k = n then i else ω k, ?_⟩
      have hagree : wordMap f (fun k ↦ if k = n then i else ω k) n x = wordMap f ω n x := by
        have hcongr : ∀ (m : ℕ) (ω₁ ω₂ : ℕ → ι),
            (∀ k < m, ω₁ k = ω₂ k) → wordMap f ω₁ m x = wordMap f ω₂ m x := by
          intro m ω₁ ω₂ hω
          induction m with
          | zero => rfl
          | succ m ihm =>
              simp only [wordMap_succ]
              rw [hω m (Nat.lt_succ_self m),
                ihm (fun k hk ↦ hω k (Nat.lt_succ_of_lt hk))]
        exact hcongr n _ _ (fun k hk ↦ by simp [hk.ne])
      simp only [wordMap_succ, ↓reduceIte, hagree]

/-- An IFS of homeomorphisms is symmetric if the inverse of every generator belongs to the IFS. -/
def IsSymmetricIFS [TopologicalSpace X] (f : ι → X ≃ₜ X) : Prop :=
  ∀ i : ι, ∃ j : ι, f j = (f i).symm

/-- The phase space $X$ is an attractor for $\mathcal{F}$ if $d_H(F^n(K), X) \to 0$ as
$n \to \infty$ for every nonempty compact subset $K \subseteq X$. -/
def IsPhaseSpaceAttractor [Fintype ι] [Nonempty ι] [MetricSpace X]
    (f : ι → X ≃ₜ X) : Prop :=
  ∀ K : NonemptyCompacts X,
    Tendsto
      (fun n : ℕ ↦ Metric.hausdorffDist
        (((hutchinsonOpOfHomeo f)^[n] K : NonemptyCompacts X) : Set X) Set.univ)
      atTop (nhds 0)

/-- An IFS $\mathcal{F}$ is minimal if the forward orbit of every point $x \in X$ is dense. -/
def IsMinimalIFS [TopologicalSpace X] (f : ι → X ≃ₜ X) : Prop :=
  ∀ x : X, Dense {y : X | ∃ (n : ℕ) (ω : ℕ → ι), wordMap f ω n x = y}

end IFSDefinitions

section HutchinsonMetric

variable {X : Type*}

/-- The supremum Hausdorff distance $d_F(x_1, x_2) := \sup_{n \in \mathbb{N}} d_H(F^n(x_1),
F^n(x_2))$ induced by a map $F : \mathcal{K}(X) \to \mathcal{K}(X)$ (Equation (1.1)). -/
noncomputable def hutchinsonSupDist [PseudoMetricSpace X]
    (F : NonemptyCompacts X → NonemptyCompacts X) (x₁ x₂ : X) : ℝ :=
  ⨆ n : ℕ, Metric.hausdorffDist
    ((F^[n] {x₁} : NonemptyCompacts X) : Set X)
    ((F^[n] {x₂} : NonemptyCompacts X) : Set X)

/-- Definitional unfolding of `hutchinsonSupDist`. -/
lemma hutchinsonSupDist_def [PseudoMetricSpace X]
    (F : NonemptyCompacts X → NonemptyCompacts X) (x₁ x₂ : X) :
    hutchinsonSupDist F x₁ x₂ =
      ⨆ n : ℕ, Metric.hausdorffDist
        ((F^[n] {x₁} : NonemptyCompacts X) : Set X)
        ((F^[n] {x₂} : NonemptyCompacts X) : Set X) := rfl

section MetricBounds

variable [MetricSpace X] (F : NonemptyCompacts X → NonemptyCompacts X)

/-- Upper bound for `hutchinsonSupDist` from a uniform iterate bound. -/
lemma hutchinsonSupDist_le_of_forall {x₁ x₂ : X} {c : ℝ}
    (h : ∀ n : ℕ, Metric.hausdorffDist
      ((F^[n] {x₁} : NonemptyCompacts X) : Set X)
      ((F^[n] {x₂} : NonemptyCompacts X) : Set X) ≤ c) :
    hutchinsonSupDist F x₁ x₂ ≤ c := by
  rw [hutchinsonSupDist_def]
  exact ciSup_le h

/-- Symmetry of `hutchinsonSupDist`. -/
lemma hutchinsonSupDist_comm (x₁ x₂ : X) :
    hutchinsonSupDist F x₁ x₂ = hutchinsonSupDist F x₂ x₁ := by
  simp only [hutchinsonSupDist_def, Metric.hausdorffDist_comm]

end MetricBounds

section CompactBounds

variable [MetricSpace X] [CompactSpace X] (F : NonemptyCompacts X → NonemptyCompacts X)

/-- On a compact metric space, the sequence $n \mapsto d_H(F^n(\{x_1\}), F^n(\{x_2\}))$ is
bounded above by $\mathrm{diam}(X)$. -/
lemma bddAbove_range_hausdorffDist_iterate (x₁ x₂ : X) :
    BddAbove (Set.range fun n : ℕ ↦ Metric.hausdorffDist
      ((F^[n] {x₁} : NonemptyCompacts X) : Set X)
      ((F^[n] {x₂} : NonemptyCompacts X) : Set X)) := by
  refine ⟨Metric.diam (Set.univ : Set X), ?_⟩
  rintro _ ⟨n, rfl⟩
  have h1 : (((F^[n] {x₁} : NonemptyCompacts X) : Set X)).Nonempty :=
    (F^[n] {x₁}).nonempty
  have h2 : (((F^[n] {x₂} : NonemptyCompacts X) : Set X)).Nonempty :=
    (F^[n] {x₂}).nonempty
  calc Metric.hausdorffDist ((F^[n] {x₁} : NonemptyCompacts X) : Set X)
          ((F^[n] {x₂} : NonemptyCompacts X) : Set X)
      ≤ Metric.diam (((F^[n] {x₁} : NonemptyCompacts X) : Set X) ∪
          ((F^[n] {x₂} : NonemptyCompacts X) : Set X)) :=
        Metric.hausdorffDist_le_diam h1 (F^[n] {x₁}).isCompact.isBounded
          h2 (F^[n] {x₂}).isCompact.isBounded
    _ ≤ Metric.diam (Set.univ : Set X) :=
        Metric.diam_mono (Set.subset_univ _) (isCompact_univ.isBounded)

/-- Every iterate Hausdorff distance is bounded above by `hutchinsonSupDist`. -/
lemma hausdorffDist_iterate_le_hutchinsonSupDist (x₁ x₂ : X) (n : ℕ) :
    Metric.hausdorffDist
      ((F^[n] {x₁} : NonemptyCompacts X) : Set X)
      ((F^[n] {x₂} : NonemptyCompacts X) : Set X) ≤
      hutchinsonSupDist F x₁ x₂ :=
  le_ciSup (bddAbove_range_hausdorffDist_iterate F x₁ x₂) n

/-- `hutchinsonSupDist` is non-negative. -/
lemma hutchinsonSupDist_nonneg (x₁ x₂ : X) : 0 ≤ hutchinsonSupDist F x₁ x₂ :=
  le_trans Metric.hausdorffDist_nonneg (hausdorffDist_iterate_le_hutchinsonSupDist F x₁ x₂ 0)

/-- `hutchinsonSupDist F x x = 0`. -/
@[simp] lemma hutchinsonSupDist_self (x : X) : hutchinsonSupDist F x x = 0 := by
  refine le_antisymm (hutchinsonSupDist_le_of_forall F fun n ↦ ?_)
    (hutchinsonSupDist_nonneg F x x)
  rw [Metric.hausdorffDist_self_zero]

/-- Triangle inequality for `hutchinsonSupDist`. -/
lemma hutchinsonSupDist_triangle (x₁ x₂ x₃ : X) :
    hutchinsonSupDist F x₁ x₃ ≤ hutchinsonSupDist F x₁ x₂ + hutchinsonSupDist F x₂ x₃ := by
  refine hutchinsonSupDist_le_of_forall F fun n ↦ ?_
  have hfin : Metric.hausdorffEDist
      ((F^[n] {x₁} : NonemptyCompacts X) : Set X)
      ((F^[n] {x₂} : NonemptyCompacts X) : Set X) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (F^[n] {x₁}).nonempty (F^[n] {x₂}).nonempty
      (F^[n] {x₁}).isCompact.isBounded (F^[n] {x₂}).isCompact.isBounded
  calc Metric.hausdorffDist ((F^[n] {x₁} : NonemptyCompacts X) : Set X)
          ((F^[n] {x₃} : NonemptyCompacts X) : Set X)
      ≤ Metric.hausdorffDist ((F^[n] {x₁} : NonemptyCompacts X) : Set X)
          ((F^[n] {x₂} : NonemptyCompacts X) : Set X) +
        Metric.hausdorffDist ((F^[n] {x₂} : NonemptyCompacts X) : Set X)
          ((F^[n] {x₃} : NonemptyCompacts X) : Set X) :=
        Metric.hausdorffDist_triangle hfin
    _ ≤ hutchinsonSupDist F x₁ x₂ + hutchinsonSupDist F x₂ x₃ :=
        add_le_add (hausdorffDist_iterate_le_hutchinsonSupDist F x₁ x₂ n)
          (hausdorffDist_iterate_le_hutchinsonSupDist F x₂ x₃ n)

/-- The base metric `dist x₁ x₂` is dominated by `hutchinsonSupDist F x₁ x₂` (via `n = 0`). -/
lemma dist_le_hutchinsonSupDist (x₁ x₂ : X) :
    dist x₁ x₂ ≤ hutchinsonSupDist F x₁ x₂ := by
  have h0 := hausdorffDist_iterate_le_hutchinsonSupDist F x₁ x₂ 0
  simpa using h0

/-- Definiteness of `hutchinsonSupDist`. -/
lemma eq_of_hutchinsonSupDist_eq_zero {x₁ x₂ : X} (h : hutchinsonSupDist F x₁ x₂ = 0) :
    x₁ = x₂ := by
  have hle := dist_le_hutchinsonSupDist F x₁ x₂
  rw [h] at hle
  exact dist_le_zero.mp hle

end CompactBounds

/-- Type synonym for $X$ equipped with the Hutchinson supremum metric $d_F$. -/
def WithHutchinsonDist {X : Type*} [TopologicalSpace X]
    (_F : NonemptyCompacts X → NonemptyCompacts X) : Type _ :=
  X

/-- The identity map $\mathrm{id}_X : (X, d) \to (X, d_F)$ as a function into
`WithHutchinsonDist F`. -/
def toHutchinsonDist {X : Type*} [TopologicalSpace X]
    (F : NonemptyCompacts X → NonemptyCompacts X) (x : X) :
    WithHutchinsonDist F :=
  x

/-- Bijection inverse of `toHutchinsonDist`. -/
def ofHutchinsonDist {X : Type*} [TopologicalSpace X]
    {F : NonemptyCompacts X → NonemptyCompacts X}
    (x : WithHutchinsonDist F) : X :=
  x

@[simp] lemma ofHutchinsonDist_toHutchinsonDist {X : Type*} [TopologicalSpace X]
    (F : NonemptyCompacts X → NonemptyCompacts X) (x : X) :
    ofHutchinsonDist (toHutchinsonDist F x) = x := rfl

@[simp] lemma toHutchinsonDist_ofHutchinsonDist {X : Type*} [TopologicalSpace X]
    (F : NonemptyCompacts X → NonemptyCompacts X) (x : WithHutchinsonDist F) :
    toHutchinsonDist F (ofHutchinsonDist x) = x := rfl

/-- `MetricSpace` instance on `WithHutchinsonDist F` given by $d_F(x_1, x_2) =
\sup_{n \in \mathbb{N}} d_H(F^n(x_1), F^n(x_2))$. -/
noncomputable instance instMetricSpaceWithHutchinsonDist [MetricSpace X] [CompactSpace X]
    (F : NonemptyCompacts X → NonemptyCompacts X) :
    MetricSpace (WithHutchinsonDist F) where
  dist x₁ x₂ := hutchinsonSupDist F (ofHutchinsonDist x₁) (ofHutchinsonDist x₂)
  dist_self x := hutchinsonSupDist_self F (ofHutchinsonDist x)
  dist_comm x₁ x₂ := hutchinsonSupDist_comm F (ofHutchinsonDist x₁) (ofHutchinsonDist x₂)
  dist_triangle x₁ x₂ x₃ :=
    hutchinsonSupDist_triangle F (ofHutchinsonDist x₁) (ofHutchinsonDist x₂) (ofHutchinsonDist x₃)
  edist_dist x₁ x₂ :=
    (ENNReal.ofReal_eq_coe_nnreal (hutchinsonSupDist_nonneg F _ _)).symm
  eq_of_dist_eq_zero h := eq_of_hutchinsonSupDist_eq_zero F h

/-- Distance in `WithHutchinsonDist F` equals `hutchinsonSupDist F`. -/
@[simp] lemma dist_toHutchinsonDist [MetricSpace X] [CompactSpace X]
    (F : NonemptyCompacts X → NonemptyCompacts X) (x₁ x₂ : X) :
    dist (toHutchinsonDist F x₁) (toHutchinsonDist F x₂) = hutchinsonSupDist F x₁ x₂ := rfl

section EquicontinuityAndSensitivity

variable [MetricSpace X] [CompactSpace X] (F : NonemptyCompacts X → NonemptyCompacts X)

/-- A point $x \in X$ is a sensitive point of $F$ if $\mathrm{id}_X : (X, d) \to (X, d_F)$ is
discontinuous at $x$. -/
def IsSensitivePoint (x : X) : Prop :=
  ¬ ContinuousAt (toHutchinsonDist F) x

/-- A point $x \in X$ is an equicontinuous point of $F$ if $\mathrm{id}_X : (X, d) \to (X, d_F)$ is
continuous at $x$. -/
def IsEquicontinuousPoint (x : X) : Prop :=
  ContinuousAt (toHutchinsonDist F) x

/-- The set $\mathrm{Eq}(F)$ of all equicontinuous points of $F$. -/
def eqSet : Set X :=
  {x : X | IsEquicontinuousPoint F x}

/-- The Hutchinson operator $F$ is equicontinuous if $\mathrm{Eq}(F) = X$. -/
def IsEquicontinuousOp : Prop :=
  eqSet F = Set.univ

/-- The Hutchinson operator $F$ is sensitive if there exists $\varepsilon > 0$ such that every
nonempty open subset $U \subseteq X$ has $d_F$-diameter at least $\varepsilon$. -/
def IsSensitiveOp : Prop :=
  ∃ ε > 0, ∀ U : Set X, IsOpen U → U.Nonempty →
    ε ≤ Metric.diam ((toHutchinsonDist F) '' U)

/-- `IsEquicontinuousPoint F x` holds iff `toHutchinsonDist F` is continuous at `x`. -/
@[simp] lemma isEquicontinuousPoint_iff (x : X) :
    IsEquicontinuousPoint F x ↔ ContinuousAt (toHutchinsonDist F) x := Iff.rfl

/-- `IsSensitivePoint F x` holds iff `toHutchinsonDist F` is not continuous at `x`. -/
@[simp] lemma isSensitivePoint_iff (x : X) :
    IsSensitivePoint F x ↔ ¬ ContinuousAt (toHutchinsonDist F) x := Iff.rfl

/-- `IsEquicontinuousOp F` holds iff every point $x \in X$ is an equicontinuous point of $F$. -/
lemma isEquicontinuousOp_iff_forall :
    IsEquicontinuousOp F ↔ ∀ x : X, IsEquicontinuousPoint F x := by
  simp [IsEquicontinuousOp, eqSet, Set.eq_univ_iff_forall]

/-- $\varepsilon$-$\delta$ characterization of `IsEquicontinuousOp F`. -/
lemma isEquicontinuousOp_iff :
    IsEquicontinuousOp F ↔
      ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ y : X, dist y x < δ → hutchinsonSupDist F y x < ε := by
  rw [isEquicontinuousOp_iff_forall]
  simp only [IsEquicontinuousPoint, Metric.continuousAt_iff, dist_toHutchinsonDist]

/-- An equicontinuous point precludes global sensitivity of $F$. -/
lemma not_isSensitiveOp_of_isEquicontinuousPoint {x : X} (hx : IsEquicontinuousPoint F x) :
    ¬ IsSensitiveOp F := by
  rintro ⟨ε, hε, hsens⟩
  rw [IsEquicontinuousPoint, Metric.continuousAt_iff] at hx
  obtain ⟨δ, hδ, hball⟩ := hx (ε / 3) (by linarith)
  have hopen : IsOpen (Metric.ball x δ) := Metric.isOpen_ball
  have hne : (Metric.ball x δ).Nonempty := ⟨x, Metric.mem_ball_self hδ⟩
  have hdiam := hsens (Metric.ball x δ) hopen hne
  have hsub : ∀ a ∈ (toHutchinsonDist F) '' Metric.ball x δ,
      ∀ b ∈ (toHutchinsonDist F) '' Metric.ball x δ, dist a b ≤ 2 * (ε / 3) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    calc dist (toHutchinsonDist F u) (toHutchinsonDist F v)
        ≤ dist (toHutchinsonDist F u) (toHutchinsonDist F x) +
          dist (toHutchinsonDist F x) (toHutchinsonDist F v) := dist_triangle _ _ _
      _ = dist (toHutchinsonDist F u) (toHutchinsonDist F x) +
          dist (toHutchinsonDist F v) (toHutchinsonDist F x) := by
            rw [dist_comm (toHutchinsonDist F x)]
      _ ≤ ε / 3 + ε / 3 := add_le_add (hball hu).le (hball hv).le
      _ = 2 * (ε / 3) := by ring
  have hdiam_le : Metric.diam ((toHutchinsonDist F) '' Metric.ball x δ) ≤ 2 * (ε / 3) :=
    Metric.diam_le_of_forall_dist_le (by positivity) hsub
  linarith

/-- Pointwise $\varepsilon$-$\delta$ criterion for `IsSensitivePoint F x`. -/
lemma isSensitivePoint_of_exists_jump {x : X} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ δ > 0, ∃ y : X, dist y x < δ ∧ ∃ n : ℕ,
      ε ≤ Metric.hausdorffDist
        ((F^[n] {y} : NonemptyCompacts X) : Set X)
        ((F^[n] {x} : NonemptyCompacts X) : Set X)) :
    IsSensitivePoint F x := by
  intro hcont
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont ε hε
  obtain ⟨y, hyx, n, hn⟩ := h δ hδ
  have hlt := hball hyx
  rw [dist_toHutchinsonDist] at hlt
  linarith [hausdorffDist_iterate_le_hutchinsonSupDist F y x n]

end EquicontinuityAndSensitivity

end HutchinsonMetric

end Papers.arxiv_2601_18530
