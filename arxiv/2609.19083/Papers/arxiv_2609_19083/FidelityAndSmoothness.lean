module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus M. Noack, Maher B. Alghalayini, Mark
   D. Risser, "A General Kernel Framework for Non-CND Distance Measures Using |D|-Dimensional
   Sparse Landmark Embeddings", arXiv:2609.19083 (v2), https://arxiv.org/abs/2609.19083.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19083.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local Geometric Fidelity and Smoothness of SLE Embeddings and Kernels

This module formalizes two structural properties of Sparse Landmark Embeddings (SLE) and
SLE-RBF kernels from `arXiv:2609.19083v2` under standard Lean axioms:

1. **Local geometric fidelity (Section 4.3, Proposition 1 & Appendix A.2)**: two inputs map to
   the same bump-function embedding vector if and only if their distances agree at every landmark
   within reach (`min (d x x_i) (d x' x_i) < r_i`). In particular, when local distance profiles
   separate points, the embedding is injective.
2. **Continuity and `C^∞` smoothness (Appendix A.9, Theorem 8)**:
   * `sleBump a r β` is globally `C^∞` (`ContDiff ℝ n` for every `n : ℕ∞`) on `ℝ` whenever
     `0 < r` and `0 < β`, via `expNegInvGlue`.
   * On any topological space `X`, `bumpEmbedding`, `sleEmbedding`, `sleStationaryEmbedding`,
     `sleNsEmbedding`, and the associated SLE-RBF kernels are continuous when the landmark
     distance profiles are continuous.
   * On any real normed space `E`, these embeddings and SLE-RBF kernels are jointly `C^∞` on
     `E × E` (and `C^∞` in each argument separately) whenever the landmark distance profiles are
     `C^∞`.
   * On any real inner product space `E` with Euclidean distance `d(x, y) = ‖x - y‖` (or `dist`),
     `sleBump (a i) (r i) (β i) ‖x - x_i‖` depends only on `‖x - x_i‖ ^ 2 = ⟪x - x_i, x - x_i⟫_ℝ`
     and is therefore globally `C^∞` on `E`—even at the landmark centers `x = x_i` where `‖·‖`
     fails to be differentiable.

## Main declarations

* `Papers.arxiv_2609_19083.bumpEmbedding_eq_iff_local_dist`,
  `Papers.arxiv_2609_19083.sleEmbedding_eq_iff_local_dist`,
  `Papers.arxiv_2609_19083.sleStationaryEmbedding_eq_iff_local_dist`,
  `Papers.arxiv_2609_19083.sleNsEmbedding_eq_iff_local_dist`: exact local distance-profile
  characterization of embedding equality.
* `Papers.arxiv_2609_19083.sleEmbedding_injective_of_local_dist_separates`: global injectivity
  when local distance profiles separate points.
* `Papers.arxiv_2609_19083.contDiff_sleBump`,
  `Papers.arxiv_2609_19083.continuous_bumpEmbedding`,
  `Papers.arxiv_2609_19083.continuous_sleRbfKernel`,
  `Papers.arxiv_2609_19083.continuous_sleNsRbfKernel`: global `C^∞` smoothness of `sleBump` and
  topological continuity of embeddings and kernels.
* `Papers.arxiv_2609_19083.contDiff_bumpEmbedding`,
  `Papers.arxiv_2609_19083.contDiff_sleEmbedding`,
  `Papers.arxiv_2609_19083.contDiff_rbfKernel`,
  `Papers.arxiv_2609_19083.contDiff_sleRbfKernel`,
  `Papers.arxiv_2609_19083.contDiff_sleNsRbfKernel`: joint and coordinate-wise `C^∞` smoothness.
* `Papers.arxiv_2609_19083.contDiff_sleEmbedding_norm`,
  `Papers.arxiv_2609_19083.contDiff_sleRbfKernel_norm`: global `C^∞` smoothness for Euclidean
  norm distances on inner product spaces.

## Source correspondence

`sle_paper_revised.tex` (`arXiv:2609.19083v2`):
* Section 4.3, Proposition 1 (`prop:injective`, lines 349–365) and Appendix A.2 (`app:geo_proof`,
  lines 686–711).
* Appendix A.9, Theorem 8 (`thm:smooth`, lines 913–933) and Section 4.4 (line 413).
* Appendix B (`app:ns_kernel`, lines 966–1050) for non-stationary embeddings and kernels.
-/

public section

namespace Papers.arxiv_2609_19083

/-! ### Local Geometric Fidelity -/

/-- Local geometric fidelity for general bump-function embeddings: two inputs have identical bump
embeddings if and only if their distances agree at every landmark within reach
(`min (d x x_i) (d x' x_i) < r_i`). -/
theorem bumpEmbedding_eq_iff_local_dist {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (r : Fin m → ℝ) (b : Fin m → ℝ → ℝ)
    (hb_anti : ∀ i, StrictAntiOn (b i) (Set.Ico 0 (r i)))
    (hb_pos : ∀ i t, 0 ≤ t → t < r i → 0 < b i t)
    (hb_zero : ∀ i t, r i ≤ t → b i t = 0)
    {x x' : X} (hdx : ∀ i, 0 ≤ d x (landmarks i))
    (hdx' : ∀ i, 0 ≤ d x' (landmarks i)) :
    bumpEmbedding d landmarks b x = bumpEmbedding d landmarks b x' ↔
      ∀ i : Fin m,
        min (d x (landmarks i)) (d x' (landmarks i)) < r i →
          d x (landmarks i) = d x' (landmarks i) := by
  have hcoord :
      bumpEmbedding d landmarks b x = bumpEmbedding d landmarks b x' ↔
        ∀ i : Fin m, b i (d x (landmarks i)) = b i (d x' (landmarks i)) := by
    constructor
    · intro h i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) h
      simpa only [bumpEmbedding_apply] using hi
    · intro h
      apply WithLp.ofLp_injective 2
      funext i
      simpa only [bumpEmbedding_apply] using h i
  rw [hcoord]
  constructor
  · intro heq i hmin
    have hlt_or : d x (landmarks i) < r i ∨ d x' (landmarks i) < r i := min_lt_iff.mp hmin
    rcases hlt_or with hlt | hlt'
    · have hpos : 0 < b i (d x (landmarks i)) := hb_pos i _ (hdx i) hlt
      have hpos' : 0 < b i (d x' (landmarks i)) := (heq i) ▸ hpos
      have hlt' : d x' (landmarks i) < r i := by
        by_contra hnot
        have hle : r i ≤ d x' (landmarks i) := not_lt.mp hnot
        rw [hb_zero i _ hle] at hpos'
        exact lt_irrefl 0 hpos'
      exact (hb_anti i).injOn ⟨hdx i, hlt⟩ ⟨hdx' i, hlt'⟩ (heq i)
    · have hpos' : 0 < b i (d x' (landmarks i)) := hb_pos i _ (hdx' i) hlt'
      have hpos : 0 < b i (d x (landmarks i)) := (heq i).symm ▸ hpos'
      have hlt : d x (landmarks i) < r i := by
        by_contra hnot
        have hle : r i ≤ d x (landmarks i) := not_lt.mp hnot
        rw [hb_zero i _ hle] at hpos
        exact lt_irrefl 0 hpos
      exact (hb_anti i).injOn ⟨hdx i, hlt⟩ ⟨hdx' i, hlt'⟩ (heq i)
  · intro hloc i
    by_cases hmin : min (d x (landmarks i)) (d x' (landmarks i)) < r i
    · rw [hloc i hmin]
    · have hle_min : r i ≤ min (d x (landmarks i)) (d x' (landmarks i)) := not_lt.mp hmin
      have hle : r i ≤ d x (landmarks i) := hle_min.trans (min_le_left _ _)
      have hle' : r i ≤ d x' (landmarks i) := hle_min.trans (min_le_right _ _)
      rw [hb_zero i _ hle, hb_zero i _ hle']

/-- Local geometric fidelity specialized to `sleEmbedding` with per-landmark parameters
`(a_i, r_i, β_i)`. -/
theorem sleEmbedding_eq_iff_local_dist {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) (hr : ∀ i, 0 < r i) (hβ : ∀ i, 0 < β i)
    {x x' : X} (hdx : ∀ i, 0 ≤ d x (landmarks i))
    (hdx' : ∀ i, 0 ≤ d x' (landmarks i)) :
    sleEmbedding d landmarks a r β x = sleEmbedding d landmarks a r β x' ↔
      ∀ i : Fin m,
        min (d x (landmarks i)) (d x' (landmarks i)) < r i →
          d x (landmarks i) = d x' (landmarks i) := by
  simp only [sleEmbedding_def]
  exact bumpEmbedding_eq_iff_local_dist d landmarks r (fun i t ↦ sleBump (a i) (r i) (β i) t)
    (fun i ↦ sleBump_strictAntiOn (ha i) (hr i) (hβ i))
    (fun i t ht0 htr ↦ sleBump_pos_of_lt_of_nonneg t (ha i) ht0 htr)
    (fun i t hrt ↦ sleBump_of_le t hrt) hdx hdx'

/-- Local geometric fidelity specialized to the stationary embedding `sleStationaryEmbedding`. -/
theorem sleStationaryEmbedding_eq_iff_local_dist {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) {a r β : ℝ} (ha : 0 < a) (hr : 0 < r) (hβ : 0 < β)
    {x x' : X} (hdx : ∀ i, 0 ≤ d x (landmarks i))
    (hdx' : ∀ i, 0 ≤ d x' (landmarks i)) :
    sleStationaryEmbedding d landmarks a r β x = sleStationaryEmbedding d landmarks a r β x' ↔
      ∀ i : Fin m,
        min (d x (landmarks i)) (d x' (landmarks i)) < r →
          d x (landmarks i) = d x' (landmarks i) := by
  simp only [sleStationaryEmbedding_def]
  exact sleEmbedding_eq_iff_local_dist d landmarks (fun _ ↦ a) (fun _ ↦ r) (fun _ ↦ β)
    (fun _ ↦ ha) (fun _ ↦ hr) (fun _ ↦ hβ) hdx hdx'

/-- Local geometric fidelity specialized to the non-stationary embedding `sleNsEmbedding`. -/
theorem sleNsEmbedding_eq_iff_local_dist {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β : X → ℝ)
    (ha : ∀ i, 0 < a (landmarks i)) (hr : ∀ i, 0 < r (landmarks i))
    (hβ : ∀ i, 0 < β (landmarks i))
    {x x' : X} (hdx : ∀ i, 0 ≤ d x (landmarks i))
    (hdx' : ∀ i, 0 ≤ d x' (landmarks i)) :
    sleNsEmbedding d landmarks a r β x = sleNsEmbedding d landmarks a r β x' ↔
      ∀ i : Fin m,
        min (d x (landmarks i)) (d x' (landmarks i)) < r (landmarks i) →
          d x (landmarks i) = d x' (landmarks i) := by
  simp only [sleNsEmbedding_def]
  exact sleEmbedding_eq_iff_local_dist d landmarks
    (fun i ↦ a (landmarks i)) (fun i ↦ r (landmarks i)) (fun i ↦ β (landmarks i))
    ha hr hβ hdx hdx'

/-- Global injectivity of `bumpEmbedding` when local distance profiles separate distinct points. -/
theorem bumpEmbedding_injective_of_local_dist_separates {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (r : Fin m → ℝ) (b : Fin m → ℝ → ℝ)
    (hb_anti : ∀ i, StrictAntiOn (b i) (Set.Ico 0 (r i)))
    (hb_pos : ∀ i t, 0 ≤ t → t < r i → 0 < b i t)
    (hb_zero : ∀ i t, r i ≤ t → b i t = 0)
    (hd_nonneg : ∀ x i, 0 ≤ d x (landmarks i))
    (hsep : ∀ x x' : X,
      (∀ i : Fin m,
        min (d x (landmarks i)) (d x' (landmarks i)) < r i →
          d x (landmarks i) = d x' (landmarks i)) →
      x = x') :
    Function.Injective (bumpEmbedding d landmarks b) := by
  intro x x' h
  exact hsep x x' ((bumpEmbedding_eq_iff_local_dist d landmarks r b hb_anti hb_pos hb_zero
    (hd_nonneg x) (hd_nonneg x')).mp h)

/-- Global injectivity of `sleEmbedding` when local distance profiles separate distinct points. -/
theorem sleEmbedding_injective_of_local_dist_separates {X : Type*} {m : ℕ} (d : X → X → ℝ)
    (landmarks : Fin m → X) (a r β : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) (hr : ∀ i, 0 < r i) (hβ : ∀ i, 0 < β i)
    (hd_nonneg : ∀ x i, 0 ≤ d x (landmarks i))
    (hsep : ∀ x x' : X,
      (∀ i : Fin m,
        min (d x (landmarks i)) (d x' (landmarks i)) < r i →
          d x (landmarks i) = d x' (landmarks i)) →
      x = x') :
    Function.Injective (sleEmbedding d landmarks a r β) := by
  intro x x' h
  exact hsep x x' ((sleEmbedding_eq_iff_local_dist d landmarks a r β ha hr hβ
    (hd_nonneg x) (hd_nonneg x')).mp h)

/-- Global injectivity of `sleStationaryEmbedding` when local distance profiles separate distinct
points. -/
theorem sleStationaryEmbedding_injective_of_local_dist_separates {X : Type*} {m : ℕ}
    (d : X → X → ℝ) (landmarks : Fin m → X) {a r β : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hβ : 0 < β)
    (hd_nonneg : ∀ x i, 0 ≤ d x (landmarks i))
    (hsep : ∀ x x' : X,
      (∀ i : Fin m,
        min (d x (landmarks i)) (d x' (landmarks i)) < r →
          d x (landmarks i) = d x' (landmarks i)) →
      x = x') :
    Function.Injective (sleStationaryEmbedding d landmarks a r β) := by
  intro x x' h
  exact hsep x x' ((sleStationaryEmbedding_eq_iff_local_dist d landmarks ha hr hβ
    (hd_nonneg x) (hd_nonneg x')).mp h)

/-- Global injectivity of `sleNsEmbedding` when local distance profiles separate distinct points. -/
theorem sleNsEmbedding_injective_of_local_dist_separates {X : Type*} {m : ℕ}
    (d : X → X → ℝ) (landmarks : Fin m → X) (a r β : X → ℝ)
    (ha : ∀ i, 0 < a (landmarks i)) (hr : ∀ i, 0 < r (landmarks i))
    (hβ : ∀ i, 0 < β (landmarks i))
    (hd_nonneg : ∀ x i, 0 ≤ d x (landmarks i))
    (hsep : ∀ x x' : X,
      (∀ i : Fin m,
        min (d x (landmarks i)) (d x' (landmarks i)) < r (landmarks i) →
          d x (landmarks i) = d x' (landmarks i)) →
      x = x') :
    Function.Injective (sleNsEmbedding d landmarks a r β) := by
  intro x x' h
  exact hsep x x' ((sleNsEmbedding_eq_iff_local_dist d landmarks a r β ha hr hβ
    (hd_nonneg x) (hd_nonneg x')).mp h)

/-! ### Global Smoothness of `sleBump` and Continuity -/

/-- The normalized bump function `sleBump a r β` is globally `C^n` on `ℝ` for every `n : ℕ∞`
(in particular `C^∞` for `n = ⊤`) whenever `0 < r` and `0 < β`, via `sleBump_eq_expNegInvGlue`. -/
theorem contDiff_sleBump {a r β : ℝ} (hr : 0 < r) (hβ : 0 < β) {n : ℕ∞} :
    ContDiff ℝ n (sleBump a r β) := by
  have heq : sleBump a r β =
      fun t : ℝ ↦ a * Real.exp β * expNegInvGlue ((1 - (t / r) ^ 2) / β) :=
    funext (sleBump_eq_expNegInvGlue hr hβ)
  rw [heq]
  refine contDiff_const.mul (expNegInvGlue.contDiff.comp ?_)
  exact (contDiff_const.sub ((contDiff_id.div_const r).pow 2)).div_const β

/-- Continuity of `sleBump a r β` on `ℝ` when `0 < r` and `0 < β`. -/
theorem continuous_sleBump {a r β : ℝ} (hr : 0 < r) (hβ : 0 < β) :
    Continuous (sleBump a r β) :=
  (contDiff_sleBump (a := a) hr hβ (n := 0)).continuous

/-- Continuity of `bumpEmbedding` on any topological space when each bump function and each
landmark distance profile `x ↦ d x (landmarks i)` is continuous. -/
theorem continuous_bumpEmbedding {X : Type*} [TopologicalSpace X] {m : ℕ}
    (d : X → X → ℝ) (landmarks : Fin m → X) (b : Fin m → ℝ → ℝ)
    (hb : ∀ i, Continuous (b i))
    (hd : ∀ i, Continuous (fun x ↦ d x (landmarks i))) :
    Continuous (bumpEmbedding d landmarks b) := by
  have heq : bumpEmbedding d landmarks b =
      fun x ↦ WithLp.toLp 2 (fun i : Fin m ↦ b i (d x (landmarks i))) :=
    funext (bumpEmbedding_def d landmarks b)
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp
    (continuous_pi fun i ↦ (hb i).comp (hd i))

/-- Continuity of `sleEmbedding` on a topological space when `0 < r i`, `0 < β i`, and each
landmark distance profile `x ↦ d x (landmarks i)` is continuous. -/
theorem continuous_sleEmbedding {X : Type*} [TopologicalSpace X] {m : ℕ}
    (d : X → X → ℝ) (landmarks : Fin m → X) (a r β : Fin m → ℝ)
    (hr : ∀ i, 0 < r i) (hβ : ∀ i, 0 < β i)
    (hd : ∀ i, Continuous (fun x ↦ d x (landmarks i))) :
    Continuous (sleEmbedding d landmarks a r β) := by
  have heq : sleEmbedding d landmarks a r β =
      bumpEmbedding d landmarks (fun i t ↦ sleBump (a i) (r i) (β i) t) :=
    funext (sleEmbedding_def d landmarks a r β)
  rw [heq]
  exact continuous_bumpEmbedding d landmarks (fun i t ↦ sleBump (a i) (r i) (β i) t)
    (fun i ↦ continuous_sleBump (hr i) (hβ i)) hd

/-- Continuity of `sleStationaryEmbedding` on a topological space. -/
theorem continuous_sleStationaryEmbedding {X : Type*} [TopologicalSpace X] {m : ℕ}
    (d : X → X → ℝ) (landmarks : Fin m → X) {a r β : ℝ}
    (hr : 0 < r) (hβ : 0 < β)
    (hd : ∀ i, Continuous (fun x ↦ d x (landmarks i))) :
    Continuous (sleStationaryEmbedding d landmarks a r β) := by
  have heq : sleStationaryEmbedding d landmarks a r β =
      sleEmbedding d landmarks (fun _ ↦ a) (fun _ ↦ r) (fun _ ↦ β) :=
    funext (sleStationaryEmbedding_def d landmarks a r β)
  rw [heq]
  exact continuous_sleEmbedding d landmarks (fun _ ↦ a) (fun _ ↦ r) (fun _ ↦ β)
    (fun _ ↦ hr) (fun _ ↦ hβ) hd

/-- Continuity of `sleNsEmbedding` on a topological space. -/
theorem continuous_sleNsEmbedding {X : Type*} [TopologicalSpace X] {m : ℕ}
    (d : X → X → ℝ) (landmarks : Fin m → X) (a r β : X → ℝ)
    (hr : ∀ i, 0 < r (landmarks i)) (hβ : ∀ i, 0 < β (landmarks i))
    (hd : ∀ i, Continuous (fun x ↦ d x (landmarks i))) :
    Continuous (sleNsEmbedding d landmarks a r β) := by
  have heq : sleNsEmbedding d landmarks a r β =
      sleEmbedding d landmarks (fun i ↦ a (landmarks i)) (fun i ↦ r (landmarks i))
        (fun i ↦ β (landmarks i)) :=
    funext (sleNsEmbedding_def d landmarks a r β)
  rw [heq]
  exact continuous_sleEmbedding d landmarks
    (fun i ↦ a (landmarks i)) (fun i ↦ r (landmarks i)) (fun i ↦ β (landmarks i))
    hr hβ hd

/-- Joint continuity of `rbfKernel` on `F × F` for any seminormed group `F`. -/
theorem continuous_rbfKernel {F : Type*} [SeminormedAddCommGroup F] (σ ℓ : ℝ) :
    Continuous (fun p : F × F ↦ rbfKernel σ ℓ p.1 p.2) := by
  simp only [rbfKernel_def]
  refine continuous_const.mul (Real.continuous_exp.comp (Continuous.neg ?_))
  exact (((continuous_fst.sub continuous_snd).norm).pow 2).div_const (2 * ℓ ^ 2)

/-- Joint continuity of `composedKernel h φ` on `X × X` from joint continuity of `h` and continuity
of `φ`. -/
theorem continuous_composedKernel {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {h : Y → Y → ℝ} {φ : X → Y}
    (hh : Continuous (fun p : Y × Y ↦ h p.1 p.2)) (hφ : Continuous φ) :
    Continuous (fun p : X × X ↦ composedKernel h φ p.1 p.2) := by
  simp only [composedKernel_def]
  exact hh.comp ((hφ.comp continuous_fst).prodMk (hφ.comp continuous_snd))

/-- Joint continuity of `sleRbfKernel` on `X × X`. -/
theorem continuous_sleRbfKernel {X : Type*} [TopologicalSpace X] {m : ℕ}
    (d : X → X → ℝ) (landmarks : Fin m → X) (a r β : Fin m → ℝ) (σ ℓ : ℝ)
    (hr : ∀ i, 0 < r i) (hβ : ∀ i, 0 < β i)
    (hd : ∀ i, Continuous (fun x ↦ d x (landmarks i))) :
    Continuous (fun p : X × X ↦ sleRbfKernel d landmarks a r β σ ℓ p.1 p.2) := by
  simp only [sleRbfKernel_def, ← composedKernel_def]
  exact continuous_composedKernel (continuous_rbfKernel σ ℓ)
    (continuous_sleEmbedding d landmarks a r β hr hβ hd)

/-- Joint continuity of `sleStationaryRbfKernel` on `X × X`. -/
theorem continuous_sleStationaryRbfKernel {X : Type*} [TopologicalSpace X] {m : ℕ}
    (d : X → X → ℝ) (landmarks : Fin m → X) (a r β σ ℓ : ℝ)
    (hr : 0 < r) (hβ : 0 < β)
    (hd : ∀ i, Continuous (fun x ↦ d x (landmarks i))) :
    Continuous (fun p : X × X ↦ sleStationaryRbfKernel d landmarks a r β σ ℓ p.1 p.2) := by
  simp only [sleStationaryRbfKernel_def, ← composedKernel_def]
  exact continuous_composedKernel (continuous_rbfKernel σ ℓ)
    (continuous_sleStationaryEmbedding d landmarks hr hβ hd)

/-- Joint continuity of `sleNsRbfKernel` on `X × X`. -/
theorem continuous_sleNsRbfKernel {X : Type*} [TopologicalSpace X] {m : ℕ}
    (d : X → X → ℝ) (landmarks : Fin m → X) (a r β : X → ℝ) (σ ℓ : ℝ)
    (hr : ∀ i, 0 < r (landmarks i)) (hβ : ∀ i, 0 < β (landmarks i))
    (hd : ∀ i, Continuous (fun x ↦ d x (landmarks i))) :
    Continuous (fun p : X × X ↦ sleNsRbfKernel d landmarks a r β σ ℓ p.1 p.2) := by
  simp only [sleNsRbfKernel_def, ← composedKernel_def]
  exact continuous_composedKernel (continuous_rbfKernel σ ℓ)
    (continuous_sleNsEmbedding d landmarks a r β hr hβ hd)

/-- Joint continuity of `sleNsVarRbfKernel` on `X × X` when `σ` and the landmark distance
profiles are continuous. -/
theorem continuous_sleNsVarRbfKernel {X : Type*} [TopologicalSpace X] {m : ℕ}
    (d : X → X → ℝ) (landmarks : Fin m → X) (a r β σ : X → ℝ) (ℓ : ℝ)
    (hr : ∀ i, 0 < r (landmarks i)) (hβ : ∀ i, 0 < β (landmarks i))
    (hσ : Continuous σ)
    (hd : ∀ i, Continuous (fun x ↦ d x (landmarks i))) :
    Continuous (fun p : X × X ↦ sleNsVarRbfKernel d landmarks a r β σ ℓ p.1 p.2) := by
  simp only [sleNsVarRbfKernel_def]
  have hφ : Continuous (sleNsEmbedding d landmarks a r β) :=
    continuous_sleNsEmbedding d landmarks a r β hr hβ hd
  refine ((hσ.comp continuous_fst).mul (hσ.comp continuous_snd)).mul ?_
  refine Real.continuous_exp.comp (Continuous.neg ?_)
  exact ((((hφ.comp continuous_fst).sub (hφ.comp continuous_snd)).norm).pow 2).div_const
    (2 * ℓ ^ 2)

/-! ### `C^∞` Smoothness on Real Normed Spaces -/

/-- `C^n` smoothness (including `C^∞` for `n = ∞`) of `bumpEmbedding` on a real normed space `E`
when each bump function `b i` and each landmark distance profile `x ↦ d x (landmarks i)` is
`C^n`. -/
theorem contDiff_bumpEmbedding {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (d : E → E → ℝ) (landmarks : Fin m → E) (b : Fin m → ℝ → ℝ) {n : WithTop ℕ∞}
    (hb : ∀ i, ContDiff ℝ n (b i))
    (hd : ∀ i, ContDiff ℝ n (fun x : E ↦ d x (landmarks i))) :
    ContDiff ℝ n (bumpEmbedding d landmarks b) := by
  have heq : bumpEmbedding d landmarks b = fun x ↦
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm
        (fun i ↦ b i (d x (landmarks i))) :=
    funext (bumpEmbedding_def d landmarks b)
  rw [heq]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ (hb i).comp (hd i))

/-- `C^n` smoothness (in particular `C^∞` for `n = ⊤`) of `sleEmbedding` on a real normed space
`E` when `0 < r i`, `0 < β i`, and each landmark distance profile is `C^n`. -/
theorem contDiff_sleEmbedding {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (d : E → E → ℝ) (landmarks : Fin m → E) (a r β : Fin m → ℝ)
    (hr : ∀ i, 0 < r i) (hβ : ∀ i, 0 < β i) {n : ℕ∞}
    (hd : ∀ i, ContDiff ℝ n (fun x : E ↦ d x (landmarks i))) :
    ContDiff ℝ n (sleEmbedding d landmarks a r β) := by
  have heq : sleEmbedding d landmarks a r β =
      bumpEmbedding d landmarks (fun i t ↦ sleBump (a i) (r i) (β i) t) :=
    funext (sleEmbedding_def d landmarks a r β)
  rw [heq]
  exact contDiff_bumpEmbedding d landmarks (fun i t ↦ sleBump (a i) (r i) (β i) t)
    (fun i ↦ contDiff_sleBump (hr i) (hβ i)) hd

/-- `C^n` smoothness (in particular `C^∞` for `n = ⊤`) of `sleStationaryEmbedding` on a real
normed space `E`. -/
theorem contDiff_sleStationaryEmbedding {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (d : E → E → ℝ) (landmarks : Fin m → E) {a r β : ℝ}
    (hr : 0 < r) (hβ : 0 < β) {n : ℕ∞}
    (hd : ∀ i, ContDiff ℝ n (fun x : E ↦ d x (landmarks i))) :
    ContDiff ℝ n (sleStationaryEmbedding d landmarks a r β) := by
  have heq : sleStationaryEmbedding d landmarks a r β =
      sleEmbedding d landmarks (fun _ ↦ a) (fun _ ↦ r) (fun _ ↦ β) :=
    funext (sleStationaryEmbedding_def d landmarks a r β)
  rw [heq]
  exact contDiff_sleEmbedding d landmarks (fun _ ↦ a) (fun _ ↦ r) (fun _ ↦ β)
    (fun _ ↦ hr) (fun _ ↦ hβ) hd

/-- `C^n` smoothness (in particular `C^∞` for `n = ⊤`) of `sleNsEmbedding` on a real normed space
`E`. -/
theorem contDiff_sleNsEmbedding {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (d : E → E → ℝ) (landmarks : Fin m → E) (a r β : E → ℝ)
    (hr : ∀ i, 0 < r (landmarks i)) (hβ : ∀ i, 0 < β (landmarks i)) {n : ℕ∞}
    (hd : ∀ i, ContDiff ℝ n (fun x : E ↦ d x (landmarks i))) :
    ContDiff ℝ n (sleNsEmbedding d landmarks a r β) := by
  have heq : sleNsEmbedding d landmarks a r β =
      sleEmbedding d landmarks (fun i ↦ a (landmarks i)) (fun i ↦ r (landmarks i))
        (fun i ↦ β (landmarks i)) :=
    funext (sleNsEmbedding_def d landmarks a r β)
  rw [heq]
  exact contDiff_sleEmbedding d landmarks
    (fun i ↦ a (landmarks i)) (fun i ↦ r (landmarks i)) (fun i ↦ β (landmarks i))
    hr hβ hd

/-- Joint smoothness of `rbfKernel σ ℓ` on `F × F` for any real inner product space `F` and any
order `n : WithTop ℕ∞` (using `‖z - z'‖ ^ 2 = ⟪z - z', z - z'⟫_ℝ`). -/
theorem contDiff_rbfKernel {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (σ ℓ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : F × F ↦ rbfKernel σ ℓ p.1 p.2) := by
  simp only [rbfKernel_def]
  refine contDiff_const.mul (ContDiff.exp (ContDiff.neg ?_))
  exact ((contDiff_fst.sub contDiff_snd).norm_sq ℝ).div_const (2 * ℓ ^ 2)

/-- Joint `C^n` smoothness of a composed kernel `composedKernel h φ` on `E × E` when `h` is
jointly `C^n` on `F × F` and `φ : E → F` is `C^n`. -/
theorem contDiff_composedKernel {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h : F → F → ℝ} {φ : E → F} {n : WithTop ℕ∞}
    (hh : ContDiff ℝ n (fun p : F × F ↦ h p.1 p.2)) (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n (fun p : E × E ↦ composedKernel h φ p.1 p.2) := by
  simp only [composedKernel_def]
  exact hh.comp ((hφ.comp contDiff_fst).prodMk (hφ.comp contDiff_snd))

/-- Joint `C^n` smoothness (in particular `C^∞` for `n = ⊤`) of `sleRbfKernel` on `E × E`. -/
theorem contDiff_sleRbfKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (d : E → E → ℝ) (landmarks : Fin m → E) (a r β : Fin m → ℝ) (σ ℓ : ℝ)
    (hr : ∀ i, 0 < r i) (hβ : ∀ i, 0 < β i) {n : ℕ∞}
    (hd : ∀ i, ContDiff ℝ n (fun x : E ↦ d x (landmarks i))) :
    ContDiff ℝ n (fun p : E × E ↦ sleRbfKernel d landmarks a r β σ ℓ p.1 p.2) := by
  simp only [sleRbfKernel_def, ← composedKernel_def]
  exact contDiff_composedKernel (contDiff_rbfKernel σ ℓ)
    (contDiff_sleEmbedding d landmarks a r β hr hβ hd)

/-- Smoothness of `sleRbfKernel` in its first argument for fixed `x' : E`. -/
theorem contDiff_sleRbfKernel_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (d : E → E → ℝ) (landmarks : Fin m → E) (a r β : Fin m → ℝ) (σ ℓ : ℝ)
    (hr : ∀ i, 0 < r i) (hβ : ∀ i, 0 < β i) {n : ℕ∞}
    (hd : ∀ i, ContDiff ℝ n (fun x : E ↦ d x (landmarks i))) (x' : E) :
    ContDiff ℝ n (fun x : E ↦ sleRbfKernel d landmarks a r β σ ℓ x x') :=
  (contDiff_sleRbfKernel d landmarks a r β σ ℓ hr hβ hd).comp
    (contDiff_id.prodMk contDiff_const)

/-- Smoothness of `sleRbfKernel` in its second argument for fixed `x : E`. -/
theorem contDiff_sleRbfKernel_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (d : E → E → ℝ) (landmarks : Fin m → E) (a r β : Fin m → ℝ) (σ ℓ : ℝ)
    (hr : ∀ i, 0 < r i) (hβ : ∀ i, 0 < β i) {n : ℕ∞}
    (hd : ∀ i, ContDiff ℝ n (fun x : E ↦ d x (landmarks i))) (x : E) :
    ContDiff ℝ n (fun x' : E ↦ sleRbfKernel d landmarks a r β σ ℓ x x') :=
  (contDiff_sleRbfKernel d landmarks a r β σ ℓ hr hβ hd).comp
    (contDiff_const.prodMk contDiff_id)

/-- Joint `C^n` smoothness (in particular `C^∞` for `n = ⊤`) of `sleStationaryRbfKernel` on
`E × E`. -/
theorem contDiff_sleStationaryRbfKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (d : E → E → ℝ) (landmarks : Fin m → E) (a r β σ ℓ : ℝ)
    (hr : 0 < r) (hβ : 0 < β) {n : ℕ∞}
    (hd : ∀ i, ContDiff ℝ n (fun x : E ↦ d x (landmarks i))) :
    ContDiff ℝ n (fun p : E × E ↦ sleStationaryRbfKernel d landmarks a r β σ ℓ p.1 p.2) := by
  simp only [sleStationaryRbfKernel_def, ← composedKernel_def]
  exact contDiff_composedKernel (contDiff_rbfKernel σ ℓ)
    (contDiff_sleStationaryEmbedding d landmarks hr hβ hd)

/-- Joint `C^n` smoothness (in particular `C^∞` for `n = ⊤`) of `sleNsRbfKernel` on `E × E`. -/
theorem contDiff_sleNsRbfKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (d : E → E → ℝ) (landmarks : Fin m → E) (a r β : E → ℝ) (σ ℓ : ℝ)
    (hr : ∀ i, 0 < r (landmarks i)) (hβ : ∀ i, 0 < β (landmarks i)) {n : ℕ∞}
    (hd : ∀ i, ContDiff ℝ n (fun x : E ↦ d x (landmarks i))) :
    ContDiff ℝ n (fun p : E × E ↦ sleNsRbfKernel d landmarks a r β σ ℓ p.1 p.2) := by
  simp only [sleNsRbfKernel_def, ← composedKernel_def]
  exact contDiff_composedKernel (contDiff_rbfKernel σ ℓ)
    (contDiff_sleNsEmbedding d landmarks a r β hr hβ hd)

/-- Smoothness of `sleNsRbfKernel` in its first argument for fixed `x' : E`. -/
theorem contDiff_sleNsRbfKernel_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (d : E → E → ℝ) (landmarks : Fin m → E) (a r β : E → ℝ) (σ ℓ : ℝ)
    (hr : ∀ i, 0 < r (landmarks i)) (hβ : ∀ i, 0 < β (landmarks i)) {n : ℕ∞}
    (hd : ∀ i, ContDiff ℝ n (fun x : E ↦ d x (landmarks i))) (x' : E) :
    ContDiff ℝ n (fun x : E ↦ sleNsRbfKernel d landmarks a r β σ ℓ x x') :=
  (contDiff_sleNsRbfKernel d landmarks a r β σ ℓ hr hβ hd).comp
    (contDiff_id.prodMk contDiff_const)

/-- Smoothness of `sleNsRbfKernel` in its second argument for fixed `x : E`. -/
theorem contDiff_sleNsRbfKernel_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (d : E → E → ℝ) (landmarks : Fin m → E) (a r β : E → ℝ) (σ ℓ : ℝ)
    (hr : ∀ i, 0 < r (landmarks i)) (hβ : ∀ i, 0 < β (landmarks i)) {n : ℕ∞}
    (hd : ∀ i, ContDiff ℝ n (fun x : E ↦ d x (landmarks i))) (x : E) :
    ContDiff ℝ n (fun x' : E ↦ sleNsRbfKernel d landmarks a r β σ ℓ x x') :=
  (contDiff_sleNsRbfKernel d landmarks a r β σ ℓ hr hβ hd).comp
    (contDiff_const.prodMk contDiff_id)

/-- Joint `C^n` smoothness of `sleNsVarRbfKernel` on `E × E` when `σ` and the landmark distance
profiles are `C^n`. -/
theorem contDiff_sleNsVarRbfKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (d : E → E → ℝ) (landmarks : Fin m → E) (a r β σ : E → ℝ) (ℓ : ℝ)
    (hr : ∀ i, 0 < r (landmarks i)) (hβ : ∀ i, 0 < β (landmarks i)) {n : ℕ∞}
    (hσ : ContDiff ℝ n σ)
    (hd : ∀ i, ContDiff ℝ n (fun x : E ↦ d x (landmarks i))) :
    ContDiff ℝ n (fun p : E × E ↦ sleNsVarRbfKernel d landmarks a r β σ ℓ p.1 p.2) := by
  simp only [sleNsVarRbfKernel_def]
  have hφ : ContDiff ℝ (n : WithTop ℕ∞) (sleNsEmbedding d landmarks a r β) :=
    contDiff_sleNsEmbedding d landmarks a r β hr hβ hd
  refine ((hσ.comp contDiff_fst).mul (hσ.comp contDiff_snd)).mul ?_
  refine ContDiff.exp (ContDiff.neg ?_)
  exact (((hφ.comp contDiff_fst).sub (hφ.comp contDiff_snd)).norm_sq ℝ).div_const (2 * ℓ ^ 2)

/-! ### Global `C^∞` Smoothness for Euclidean Norm Distances -/

/-- Global `C^n` smoothness (in particular `C^∞` for `n = ⊤`) of `x ↦ sleBump a r β ‖x - c‖` on
any real inner product space `E`, including at the center `x = c` where `‖x - c‖` fails to be
differentiable, because `sleBump` depends on `‖x - c‖` only through `‖x - c‖ ^ 2`. -/
theorem contDiff_sleBump_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a r β : ℝ} (hr : 0 < r) (hβ : 0 < β) (c : E) {n : ℕ∞} :
    ContDiff ℝ n (fun x : E ↦ sleBump a r β ‖x - c‖) := by
  have heq : (fun x : E ↦ sleBump a r β ‖x - c‖) =
      fun x : E ↦ a * Real.exp β * expNegInvGlue ((1 - ‖x - c‖ ^ 2 / r ^ 2) / β) := by
    ext x
    rw [sleBump_eq_expNegInvGlue hr hβ, div_pow]
  rw [heq]
  refine contDiff_const.mul (expNegInvGlue.contDiff.comp ?_)
  have hsq : ContDiff ℝ (n : WithTop ℕ∞) (fun x : E ↦ ‖x - c‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  exact (contDiff_const.sub (hsq.div_const (r ^ 2))).div_const β

/-- Global `C^n` smoothness of `x ↦ sleBump a r β (dist x c)` on a real inner product space. -/
theorem contDiff_sleBump_dist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a r β : ℝ} (hr : 0 < r) (hβ : 0 < β) (c : E) {n : ℕ∞} :
    ContDiff ℝ n (fun x : E ↦ sleBump a r β (dist x c)) := by
  simpa only [dist_eq_norm] using contDiff_sleBump_norm (a := a) hr hβ c (n := n)

/-- Global `C^n` smoothness (in particular `C^∞` for `n = ⊤`) of `sleEmbedding` with Euclidean norm
distance `d(x, y) = ‖x - y‖` on a real inner product space `E`. -/
theorem contDiff_sleEmbedding_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (landmarks : Fin m → E) (a r β : Fin m → ℝ)
    (hr : ∀ i, 0 < r i) (hβ : ∀ i, 0 < β i) {n : ℕ∞} :
    ContDiff ℝ n (sleEmbedding (fun x y : E ↦ ‖x - y‖) landmarks a r β) :=
  contDiff_euclidean.mpr fun i ↦ by
    simpa only [sleEmbedding_apply] using
      contDiff_sleBump_norm (a := a i) (hr i) (hβ i) (landmarks i) (n := n)

/-- Global `C^n` smoothness of `sleEmbedding` with `dist` on a real inner product space `E`. -/
theorem contDiff_sleEmbedding_dist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (landmarks : Fin m → E) (a r β : Fin m → ℝ)
    (hr : ∀ i, 0 < r i) (hβ : ∀ i, 0 < β i) {n : ℕ∞} :
    ContDiff ℝ n (sleEmbedding (dist : E → E → ℝ) landmarks a r β) :=
  contDiff_euclidean.mpr fun i ↦ by
    simpa only [sleEmbedding_apply] using
      contDiff_sleBump_dist (a := a i) (hr i) (hβ i) (landmarks i) (n := n)

/-- Global `C^n` smoothness of `sleStationaryEmbedding` with Euclidean norm distance on `E`. -/
theorem contDiff_sleStationaryEmbedding_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (landmarks : Fin m → E) {a r β : ℝ}
    (hr : 0 < r) (hβ : 0 < β) {n : ℕ∞} :
    ContDiff ℝ n (sleStationaryEmbedding (fun x y : E ↦ ‖x - y‖) landmarks a r β) := by
  have heq : sleStationaryEmbedding (fun x y : E ↦ ‖x - y‖) landmarks a r β =
      sleEmbedding (fun x y : E ↦ ‖x - y‖) landmarks (fun _ ↦ a) (fun _ ↦ r) (fun _ ↦ β) :=
    funext (sleStationaryEmbedding_def (fun x y : E ↦ ‖x - y‖) landmarks a r β)
  rw [heq]
  exact contDiff_sleEmbedding_norm landmarks (fun _ ↦ a) (fun _ ↦ r) (fun _ ↦ β)
    (fun _ ↦ hr) (fun _ ↦ hβ)

/-- Global `C^n` smoothness of `sleNsEmbedding` with Euclidean norm distance on `E`. -/
theorem contDiff_sleNsEmbedding_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (landmarks : Fin m → E) (a r β : E → ℝ)
    (hr : ∀ i, 0 < r (landmarks i)) (hβ : ∀ i, 0 < β (landmarks i)) {n : ℕ∞} :
    ContDiff ℝ n (sleNsEmbedding (fun x y : E ↦ ‖x - y‖) landmarks a r β) := by
  have heq : sleNsEmbedding (fun x y : E ↦ ‖x - y‖) landmarks a r β =
      sleEmbedding (fun x y : E ↦ ‖x - y‖) landmarks
        (fun i ↦ a (landmarks i)) (fun i ↦ r (landmarks i)) (fun i ↦ β (landmarks i)) :=
    funext (sleNsEmbedding_def (fun x y : E ↦ ‖x - y‖) landmarks a r β)
  rw [heq]
  exact contDiff_sleEmbedding_norm landmarks
    (fun i ↦ a (landmarks i)) (fun i ↦ r (landmarks i)) (fun i ↦ β (landmarks i)) hr hβ

/-- Joint global `C^n` smoothness (in particular `C^∞` for `n = ⊤`) of `sleRbfKernel` with
Euclidean norm distance `d(x, y) = ‖x - y‖` on `E × E`. -/
theorem contDiff_sleRbfKernel_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (landmarks : Fin m → E) (a r β : Fin m → ℝ) (σ ℓ : ℝ)
    (hr : ∀ i, 0 < r i) (hβ : ∀ i, 0 < β i) {n : ℕ∞} :
    ContDiff ℝ n
      (fun p : E × E ↦ sleRbfKernel (fun x y : E ↦ ‖x - y‖) landmarks a r β σ ℓ p.1 p.2) := by
  simp only [sleRbfKernel_def, ← composedKernel_def]
  exact contDiff_composedKernel (contDiff_rbfKernel σ ℓ)
    (contDiff_sleEmbedding_norm landmarks a r β hr hβ)

/-- Joint global `C^n` smoothness of `sleRbfKernel` with `dist` on `E × E`. -/
theorem contDiff_sleRbfKernel_dist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (landmarks : Fin m → E) (a r β : Fin m → ℝ) (σ ℓ : ℝ)
    (hr : ∀ i, 0 < r i) (hβ : ∀ i, 0 < β i) {n : ℕ∞} :
    ContDiff ℝ n
      (fun p : E × E ↦ sleRbfKernel (dist : E → E → ℝ) landmarks a r β σ ℓ p.1 p.2) := by
  simp only [sleRbfKernel_def, ← composedKernel_def]
  exact contDiff_composedKernel (contDiff_rbfKernel σ ℓ)
    (contDiff_sleEmbedding_dist landmarks a r β hr hβ)

/-- Joint global `C^n` smoothness of `sleStationaryRbfKernel` with Euclidean norm distance on
`E × E`. -/
theorem contDiff_sleStationaryRbfKernel_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (landmarks : Fin m → E) (a r β σ ℓ : ℝ)
    (hr : 0 < r) (hβ : 0 < β) {n : ℕ∞} :
    ContDiff ℝ n (fun p : E × E ↦
      sleStationaryRbfKernel (fun x y : E ↦ ‖x - y‖) landmarks a r β σ ℓ p.1 p.2) := by
  simp only [sleStationaryRbfKernel_def, ← composedKernel_def]
  exact contDiff_composedKernel (contDiff_rbfKernel σ ℓ)
    (contDiff_sleStationaryEmbedding_norm landmarks hr hβ)

/-- Joint global `C^n` smoothness of `sleNsRbfKernel` with Euclidean norm distance on `E × E`. -/
theorem contDiff_sleNsRbfKernel_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (landmarks : Fin m → E) (a r β : E → ℝ) (σ ℓ : ℝ)
    (hr : ∀ i, 0 < r (landmarks i)) (hβ : ∀ i, 0 < β (landmarks i)) {n : ℕ∞} :
    ContDiff ℝ n
      (fun p : E × E ↦ sleNsRbfKernel (fun x y : E ↦ ‖x - y‖) landmarks a r β σ ℓ p.1 p.2) := by
  simp only [sleNsRbfKernel_def, ← composedKernel_def]
  exact contDiff_composedKernel (contDiff_rbfKernel σ ℓ)
    (contDiff_sleNsEmbedding_norm landmarks a r β hr hβ)

end Papers.arxiv_2609_19083
