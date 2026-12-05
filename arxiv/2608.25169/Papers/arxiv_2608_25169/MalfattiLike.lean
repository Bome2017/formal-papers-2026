module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazushi Ahara, "ChatGPT solved the dynamic
   construction problem of Malfatti circles", arXiv:2608.25169,
   https://arxiv.org/abs/2608.25169. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25169.Modules
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# General N-Circle LC–CC Dynamical System, Gradient Structure, and Zero-Error Stability

This module formalizes the general `N`-circle simultaneous Line–Circle (LC) and Circle–Circle (CC)
discrete dynamical system on `EuclideanSpace ℝ (Fin (3 * N))`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_25169.circleCenterProj`, `Papers.arxiv_2608_25169.circleRadiusProj`,
  `Papers.arxiv_2608_25169.circleCenterEmbed`, `Papers.arxiv_2608_25169.circleRadiusEmbed`,
  `Papers.arxiv_2608_25169.mkCircleSystemState`:
  canonical coordinate projections, adjoint embeddings, and state constructors on
  `EuclideanSpace ℝ (Fin (3 * N))`.
* `Papers.arxiv_2608_25169.sysLCError`, `Papers.arxiv_2608_25169.sysLCCorrection`,
  `Papers.arxiv_2608_25169.sysCCError`, `Papers.arxiv_2608_25169.sysCCCorrection`,
  `Papers.arxiv_2608_25169.lcccUpdate`, `Papers.arxiv_2608_25169.lcccEnergyF`,
  `Papers.arxiv_2608_25169.lcccEnergyEq`:
  simultaneous `N`-circle LC–CC update map, unweighted squared-error energy `F`, and step-weighted
  energy `E_q`.
* `Papers.arxiv_2608_25169.lcccRegularSet`, `Papers.arxiv_2608_25169.sysLCGradVec`,
  `Papers.arxiv_2608_25169.sysCCGradVec`, `Papers.arxiv_2608_25169.lcccGradF`:
  open non-degenerate configuration domain, explicit constraint gradients, gradient-descent
  representation `T_q(X) = X - (1 - q) ∇ F(X)`, smoothness, and critical-point equivalence.
* `Papers.arxiv_2608_25169.lcccMatrixM`,
  `Papers.arxiv_2608_25169.hasFDerivAt_lcccUpdate_of_zero_error`,
  `Papers.arxiv_2608_25169.lccc_localGeometricConvergence_of_posDef`,
  `Papers.arxiv_2608_25169.lccc_not_isLocallyAsymptoticallyStable_of_lt_threshold`:
  zero-error constraint Gram matrix `M`, exact linearization `I - (1 - q) M`, local geometric
  convergence and asymptotic stability for `1 - 2 / λ_max(M) < q < 1`, and threshold sharpness.

## Source correspondence

* Section 2.1 (`malfatti_2026.tex`, lines 185–348): simultaneous update map `T_q`, gradient
  identities `ΔX^LC = -((1-q)/2) l ∇l` and `ΔX^CC = -((1-q)/4) c ∇c`, contact-error energy
  `E_q` and `F`, global minimizers, and zero-error linearization `I - (1 - q) M`.
* Section 2.2 (`malfatti_2026.tex`, lines 545–706): eigenvalue stability range
  `1 - 2 / λ_max(M) < q < 1` and its sharpness.
* Section 3.3 (`malfatti_2026.tex`, lines 829–865): general `N`-circle LC–CC stability analysis on
  `3N`-dimensional state space, positive definiteness of `M`, isolated fixed points, and spectral
  stability condition.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2608_25169

/-! ### 1. N-Circle State Coordinates on `EuclideanSpace ℝ (Fin (3 * N))` -/

private lemma centerIdx0_lt {N : ℕ} (i : Fin N) : 3 * i.1 < 3 * N := by omega
private lemma centerIdx1_lt {N : ℕ} (i : Fin N) : 3 * i.1 + 1 < 3 * N := by omega
private lemma radiusIdx_lt {N : ℕ} (i : Fin N) : 3 * i.1 + 2 < 3 * N := by omega

private def centerIdx0 {N : ℕ} (i : Fin N) : Fin (3 * N) := ⟨3 * i.1, centerIdx0_lt i⟩
private def centerIdx1 {N : ℕ} (i : Fin N) : Fin (3 * N) := ⟨3 * i.1 + 1, centerIdx1_lt i⟩
private def radiusIdx {N : ℕ} (i : Fin N) : Fin (3 * N) := ⟨3 * i.1 + 2, radiusIdx_lt i⟩

private lemma centerIdx0_ne_centerIdx1 {N : ℕ} (i j : Fin N) :
    centerIdx0 i ≠ centerIdx1 j := by
  simp [centerIdx0, centerIdx1, Fin.ext_iff]; omega

private lemma centerIdx0_ne_radiusIdx {N : ℕ} (i j : Fin N) :
    centerIdx0 i ≠ radiusIdx j := by
  simp [centerIdx0, radiusIdx, Fin.ext_iff]; omega

private lemma centerIdx1_ne_radiusIdx {N : ℕ} (i j : Fin N) :
    centerIdx1 i ≠ radiusIdx j := by
  simp [centerIdx1, radiusIdx, Fin.ext_iff]; omega

private lemma centerIdx0_inj {N : ℕ} {i j : Fin N} (h : centerIdx0 i = centerIdx0 j) :
    i = j := by
  ext; simp only [centerIdx0, Fin.ext_iff] at h; omega

private lemma centerIdx1_inj {N : ℕ} {i j : Fin N} (h : centerIdx1 i = centerIdx1 j) :
    i = j := by
  ext; simp only [centerIdx1, Fin.ext_iff] at h; omega

private lemma radiusIdx_inj {N : ℕ} {i j : Fin N} (h : radiusIdx i = radiusIdx j) :
    i = j := by
  ext; simp only [radiusIdx, Fin.ext_iff] at h; omega

private lemma fin3N_cases {N : ℕ} (k : Fin (3 * N)) :
    ∃ i : Fin N, k = centerIdx0 i ∨ k = centerIdx1 i ∨ k = radiusIdx i := by
  have hi : k.1 / 3 < N := by omega
  refine ⟨⟨k.1 / 3, hi⟩, ?_⟩
  have hm : k.1 % 3 = 0 ∨ k.1 % 3 = 1 ∨ k.1 % 3 = 2 := by omega
  rcases hm with h0 | h1 | h2
  · left; ext; simp [centerIdx0]; omega
  · right; left; ext; simp [centerIdx1]; omega
  · right; right; ext; simp [radiusIdx]; omega

private noncomputable def circleCenterProjLM (N : ℕ) (i : Fin N) :
    EuclideanSpace ℝ (Fin (3 * N)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun X := WithLp.toLp 2 (fun a : Fin 2 ↦ if a = 0 then X (centerIdx0 i) else X (centerIdx1 i))
  map_add' X Y := by ext a; fin_cases a <;> simp
  map_smul' c X := by ext a; fin_cases a <;> simp

/-- Continuous linear projection extracting circle `i`'s planar center from a `3N`-state. -/
noncomputable def circleCenterProj (N : ℕ) (i : Fin N) :
    EuclideanSpace ℝ (Fin (3 * N)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (circleCenterProjLM N i).toContinuousLinearMap

theorem circleCenterProj_def (N : ℕ) (i : Fin N) (X : EuclideanSpace ℝ (Fin (3 * N))) :
    circleCenterProj N i X =
      WithLp.toLp 2 (fun a : Fin 2 ↦
        if a = 0 then X ⟨3 * i.1, by omega⟩ else X ⟨3 * i.1 + 1, by omega⟩) := by
  rfl

@[simp]
theorem circleCenterProj_apply_zero (N : ℕ) (i : Fin N) (X : EuclideanSpace ℝ (Fin (3 * N))) :
    circleCenterProj N i X 0 = X ⟨3 * i.1, by omega⟩ := by
  rfl

@[simp]
theorem circleCenterProj_apply_one (N : ℕ) (i : Fin N) (X : EuclideanSpace ℝ (Fin (3 * N))) :
    circleCenterProj N i X 1 = X ⟨3 * i.1 + 1, by omega⟩ := by
  rfl

private noncomputable def circleRadiusProjLM (N : ℕ) (i : Fin N) :
    EuclideanSpace ℝ (Fin (3 * N)) →ₗ[ℝ] ℝ where
  toFun X := X (radiusIdx i)
  map_add' X Y := by simp
  map_smul' c X := by simp

/-- Continuous linear projection extracting circle `i`'s radius from a `3N`-state. -/
noncomputable def circleRadiusProj (N : ℕ) (i : Fin N) :
    EuclideanSpace ℝ (Fin (3 * N)) →L[ℝ] ℝ :=
  (circleRadiusProjLM N i).toContinuousLinearMap

theorem circleRadiusProj_def (N : ℕ) (i : Fin N) (X : EuclideanSpace ℝ (Fin (3 * N))) :
    circleRadiusProj N i X = X ⟨3 * i.1 + 2, by omega⟩ := by
  rfl

private noncomputable def circleCenterEmbedLM (N : ℕ) (i : Fin N) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin (3 * N)) where
  toFun p :=
    p 0 • EuclideanSpace.single (centerIdx0 i) (1 : ℝ) +
      p 1 • EuclideanSpace.single (centerIdx1 i) (1 : ℝ)
  map_add' p q := by simp [add_smul]; abel
  map_smul' c p := by simp [smul_add, smul_smul]

/-- Continuous linear embedding placing a 2D vector into circle `i`'s center slot. -/
noncomputable def circleCenterEmbed (N : ℕ) (i : Fin N) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (3 * N)) :=
  (circleCenterEmbedLM N i).toContinuousLinearMap

theorem circleCenterEmbed_def (N : ℕ) (i : Fin N) (p : EuclideanSpace ℝ (Fin 2)) :
    circleCenterEmbed N i p =
      p 0 • EuclideanSpace.single ⟨3 * i.1, by omega⟩ (1 : ℝ) +
        p 1 • EuclideanSpace.single ⟨3 * i.1 + 1, by omega⟩ (1 : ℝ) := by
  rfl

private noncomputable def circleRadiusEmbedLM (N : ℕ) (i : Fin N) :
    ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin (3 * N)) where
  toFun s := s • EuclideanSpace.single (radiusIdx i) (1 : ℝ)
  map_add' s t := by simp [add_smul]
  map_smul' c s := by simp [smul_smul]

/-- Continuous linear embedding placing a scalar into circle `i`'s radius slot. -/
noncomputable def circleRadiusEmbed (N : ℕ) (i : Fin N) :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin (3 * N)) :=
  (circleRadiusEmbedLM N i).toContinuousLinearMap

theorem circleRadiusEmbed_def (N : ℕ) (i : Fin N) (s : ℝ) :
    circleRadiusEmbed N i s = s • EuclideanSpace.single ⟨3 * i.1 + 2, by omega⟩ (1 : ℝ) := by
  rfl

/-- Constructs a `3N`-dimensional circle-system state from center and radius families. -/
noncomputable def mkCircleSystemState {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 2)) (r : Fin N → ℝ) : EuclideanSpace ℝ (Fin (3 * N)) :=
  ∑ i : Fin N, (circleCenterEmbed N i (P i) + circleRadiusEmbed N i (r i))

theorem mkCircleSystemState_def {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 2)) (r : Fin N → ℝ) :
    mkCircleSystemState P r =
      ∑ i : Fin N, (circleCenterEmbed N i (P i) + circleRadiusEmbed N i (r i)) := by
  rfl

@[simp]
theorem circleCenterProj_circleCenterEmbed_self (N : ℕ) (i : Fin N)
    (p : EuclideanSpace ℝ (Fin 2)) :
    circleCenterProj N i (circleCenterEmbed N i p) = p := by
  ext a; fin_cases a
  · simp [circleCenterProj_def, circleCenterEmbed_def,
      show (⟨3 * i.1 + 1, centerIdx1_lt i⟩ : Fin (3 * N)) ≠ ⟨3 * i.1, centerIdx0_lt i⟩ from
        (centerIdx0_ne_centerIdx1 i i).symm]
  · simp [circleCenterProj_def, circleCenterEmbed_def,
      show (⟨3 * i.1, centerIdx0_lt i⟩ : Fin (3 * N)) ≠ ⟨3 * i.1 + 1, centerIdx1_lt i⟩ from
        centerIdx0_ne_centerIdx1 i i]

@[simp]
theorem circleCenterProj_circleCenterEmbed_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (p : EuclideanSpace ℝ (Fin 2)) :
    circleCenterProj N i (circleCenterEmbed N j p) = 0 := by
  have h00 : centerIdx0 j ≠ centerIdx0 i := fun h ↦ hij (centerIdx0_inj h).symm
  have h11 : centerIdx1 j ≠ centerIdx1 i := fun h ↦ hij (centerIdx1_inj h).symm
  ext a; fin_cases a
  · simp [circleCenterProj_def, circleCenterEmbed_def,
      show (⟨3 * j.1, centerIdx0_lt j⟩ : Fin (3 * N)) ≠ ⟨3 * i.1, centerIdx0_lt i⟩ from h00,
      show (⟨3 * j.1 + 1, centerIdx1_lt j⟩ : Fin (3 * N)) ≠ ⟨3 * i.1, centerIdx0_lt i⟩ from
        (centerIdx0_ne_centerIdx1 i j).symm]
  · simp [circleCenterProj_def, circleCenterEmbed_def,
      show (⟨3 * j.1, centerIdx0_lt j⟩ : Fin (3 * N)) ≠ ⟨3 * i.1 + 1, centerIdx1_lt i⟩ from
        centerIdx0_ne_centerIdx1 j i,
      show (⟨3 * j.1 + 1, centerIdx1_lt j⟩ : Fin (3 * N)) ≠ ⟨3 * i.1 + 1, centerIdx1_lt i⟩ from
        h11]

@[simp]
theorem circleCenterProj_circleRadiusEmbed (N : ℕ) (i j : Fin N) (s : ℝ) :
    circleCenterProj N i (circleRadiusEmbed N j s) = 0 := by
  ext a; fin_cases a
  · simp [circleCenterProj_def, circleRadiusEmbed_def,
      show (⟨3 * j.1 + 2, radiusIdx_lt j⟩ : Fin (3 * N)) ≠ ⟨3 * i.1, centerIdx0_lt i⟩ from
        (centerIdx0_ne_radiusIdx i j).symm]
  · simp [circleCenterProj_def, circleRadiusEmbed_def,
      show (⟨3 * j.1 + 2, radiusIdx_lt j⟩ : Fin (3 * N)) ≠ ⟨3 * i.1 + 1, centerIdx1_lt i⟩ from
        (centerIdx1_ne_radiusIdx i j).symm]

@[simp]
theorem circleRadiusProj_circleRadiusEmbed_self (N : ℕ) (i : Fin N) (s : ℝ) :
    circleRadiusProj N i (circleRadiusEmbed N i s) = s := by
  simp [circleRadiusProj_def, circleRadiusEmbed_def]

@[simp]
theorem circleRadiusProj_circleRadiusEmbed_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) (s : ℝ) :
    circleRadiusProj N i (circleRadiusEmbed N j s) = 0 := by
  have h : radiusIdx j ≠ radiusIdx i := fun h' ↦ hij (radiusIdx_inj h').symm
  simp [circleRadiusProj_def, circleRadiusEmbed_def,
    show (⟨3 * j.1 + 2, radiusIdx_lt j⟩ : Fin (3 * N)) ≠ ⟨3 * i.1 + 2, radiusIdx_lt i⟩ from h]

@[simp]
theorem circleRadiusProj_circleCenterEmbed (N : ℕ) (i j : Fin N)
    (p : EuclideanSpace ℝ (Fin 2)) :
    circleRadiusProj N i (circleCenterEmbed N j p) = 0 := by
  simp [circleRadiusProj_def, circleCenterEmbed_def,
    show (⟨3 * j.1, centerIdx0_lt j⟩ : Fin (3 * N)) ≠ ⟨3 * i.1 + 2, radiusIdx_lt i⟩ from
      centerIdx0_ne_radiusIdx j i,
    show (⟨3 * j.1 + 1, centerIdx1_lt j⟩ : Fin (3 * N)) ≠ ⟨3 * i.1 + 2, radiusIdx_lt i⟩ from
      centerIdx1_ne_radiusIdx j i]

@[simp]
theorem circleCenterProj_mkCircleSystemState {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 2)) (r : Fin N → ℝ) (i : Fin N) :
    circleCenterProj N i (mkCircleSystemState P r) = P i := by
  rw [mkCircleSystemState_def, map_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [map_add, circleCenterProj_circleCenterEmbed_of_ne hji.symm,
      circleCenterProj_circleRadiusEmbed, add_zero]
  · simp

@[simp]
theorem circleRadiusProj_mkCircleSystemState {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 2)) (r : Fin N → ℝ) (i : Fin N) :
    circleRadiusProj N i (mkCircleSystemState P r) = r i := by
  rw [mkCircleSystemState_def, map_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [map_add, circleRadiusProj_circleCenterEmbed,
      circleRadiusProj_circleRadiusEmbed_of_ne hji.symm, zero_add]
  · simp

@[simp]
theorem mkCircleSystemState_proj {N : ℕ} (X : EuclideanSpace ℝ (Fin (3 * N))) :
    mkCircleSystemState (fun i ↦ circleCenterProj N i X) (fun i ↦ circleRadiusProj N i X) = X := by
  ext k
  obtain ⟨i, rfl | rfl | rfl⟩ := fin3N_cases k
  · calc (mkCircleSystemState (fun i ↦ circleCenterProj N i X)
        (fun i ↦ circleRadiusProj N i X)) (centerIdx0 i)
      _ = circleCenterProj N i (mkCircleSystemState (fun i ↦ circleCenterProj N i X)
            (fun i ↦ circleRadiusProj N i X)) 0 := (circleCenterProj_apply_zero _ _ _).symm
      _ = X (centerIdx0 i) := by simp [centerIdx0]
  · calc (mkCircleSystemState (fun i ↦ circleCenterProj N i X)
        (fun i ↦ circleRadiusProj N i X)) (centerIdx1 i)
      _ = circleCenterProj N i (mkCircleSystemState (fun i ↦ circleCenterProj N i X)
            (fun i ↦ circleRadiusProj N i X)) 1 := (circleCenterProj_apply_one _ _ _).symm
      _ = X (centerIdx1 i) := by simp [centerIdx1]
  · calc (mkCircleSystemState (fun i ↦ circleCenterProj N i X)
        (fun i ↦ circleRadiusProj N i X)) (radiusIdx i)
      _ = circleRadiusProj N i (mkCircleSystemState (fun i ↦ circleCenterProj N i X)
            (fun i ↦ circleRadiusProj N i X)) := (circleRadiusProj_def _ _ _).symm
      _ = X (radiusIdx i) := by rw [circleRadiusProj_mkCircleSystemState, circleRadiusProj_def]; rfl

theorem inner_circleCenterEmbed_left (N : ℕ) (i : Fin N)
    (p : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin (3 * N))) :
    ⟪circleCenterEmbed N i p, v⟫ = ⟪p, circleCenterProj N i v⟫ := by
  rw [circleCenterEmbed_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
    PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply]
  simp only [conj_trivial, one_mul, circleCenterProj_apply_zero, circleCenterProj_apply_one]
  ring

theorem inner_circleCenterEmbed_right (N : ℕ) (i : Fin N)
    (v : EuclideanSpace ℝ (Fin (3 * N))) (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, circleCenterEmbed N i p⟫ = ⟪circleCenterProj N i v, p⟫ := by
  rw [real_inner_comm, inner_circleCenterEmbed_left, real_inner_comm]

theorem inner_circleRadiusEmbed_left (N : ℕ) (i : Fin N) (s : ℝ)
    (v : EuclideanSpace ℝ (Fin (3 * N))) :
    ⟪circleRadiusEmbed N i s, v⟫ = s * circleRadiusProj N i v := by
  rw [circleRadiusEmbed_def, real_inner_smul_left, EuclideanSpace.inner_single_left,
    circleRadiusProj_def]
  simp

theorem inner_circleRadiusEmbed_right (N : ℕ) (i : Fin N)
    (v : EuclideanSpace ℝ (Fin (3 * N))) (s : ℝ) :
    ⟪v, circleRadiusEmbed N i s⟫ = circleRadiusProj N i v * s := by
  rw [real_inner_comm, inner_circleRadiusEmbed_left, mul_comm]

@[simp]
theorem norm_sq_circleCenterEmbed (N : ℕ) (i : Fin N) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖circleCenterEmbed N i p‖ ^ 2 = ‖p‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_circleCenterEmbed_left,
    circleCenterProj_circleCenterEmbed_self, real_inner_self_eq_norm_sq]

@[simp]
theorem norm_sq_circleRadiusEmbed (N : ℕ) (i : Fin N) (s : ℝ) :
    ‖circleRadiusEmbed N i s‖ ^ 2 = s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_circleRadiusEmbed_left,
    circleRadiusProj_circleRadiusEmbed_self, sq]

theorem inner_circleSystem_eq_sum {N : ℕ} (X Y : EuclideanSpace ℝ (Fin (3 * N))) :
    ⟪X, Y⟫ = ∑ i : Fin N,
      (⟪circleCenterProj N i X, circleCenterProj N i Y⟫ +
        circleRadiusProj N i X * circleRadiusProj N i Y) := by
  conv_lhs => rw [← mkCircleSystemState_proj X, mkCircleSystemState_def]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_add_left, inner_circleCenterEmbed_left, inner_circleRadiusEmbed_left]

theorem norm_sq_circleSystem_eq_sum {N : ℕ} (X : EuclideanSpace ℝ (Fin (3 * N))) :
    ‖X‖ ^ 2 = ∑ i : Fin N, (‖circleCenterProj N i X‖ ^ 2 + (circleRadiusProj N i X) ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_circleSystem_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_self_eq_norm_sq, sq, sq]

theorem circleSystem_ext_iff {N : ℕ} {X Y : EuclideanSpace ℝ (Fin (3 * N))} :
    X = Y ↔ (∀ i : Fin N, circleCenterProj N i X = circleCenterProj N i Y) ∧
      (∀ i : Fin N, circleRadiusProj N i X = circleRadiusProj N i Y) := by
  refine ⟨fun h ↦ h ▸ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, fun ⟨hc, hr⟩ ↦ ?_⟩
  rw [← mkCircleSystemState_proj X, ← mkCircleSystemState_proj Y,
    show (fun i ↦ circleCenterProj N i X) = fun i ↦ circleCenterProj N i Y from funext hc,
    show (fun i ↦ circleRadiusProj N i X) = fun i ↦ circleRadiusProj N i Y from funext hr]

/-! ### 2. Simultaneous N-Circle LC–CC Update, Contact Errors, and Energy Functionals -/

/-- Signed LC contact error for constraint `(i, L)` on a `3N`-circle state `X`. -/
noncomputable def sysLCError {N : ℕ}
    (e : Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin (3 * N))) : ℝ :=
  lcContactError e.2 (circleCenterProj N e.1 X) (circleRadiusProj N e.1 X)

theorem sysLCError_def {N : ℕ}
    (e : Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin (3 * N))) :
    sysLCError e X =
      lcContactError e.2 (circleCenterProj N e.1 X) (circleRadiusProj N e.1 X) := by
  rfl

/-- State correction vector produced by one LC constraint `e = (i, L)` with parameter `q`. -/
noncomputable def sysLCCorrection {N : ℕ} (q : ℝ)
    (e : Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin (3 * N))) : EuclideanSpace ℝ (Fin (3 * N)) :=
  let d := sysLCError e X
  let coef := (1 - q) * d / 2
  circleCenterEmbed N e.1 (coef • lineUnitNormal e.2 (circleCenterProj N e.1 X)) -
    circleRadiusEmbed N e.1 coef

theorem sysLCCorrection_def {N : ℕ} (q : ℝ)
    (e : Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin (3 * N))) :
    sysLCCorrection q e X =
      circleCenterEmbed N e.1
          (((1 - q) * sysLCError e X / 2) • lineUnitNormal e.2 (circleCenterProj N e.1 X)) -
        circleRadiusEmbed N e.1 ((1 - q) * sysLCError e X / 2) := by
  rfl

/-- Signed CC contact error for pair `(i, j)` on a `3N`-circle state `X`. -/
noncomputable def sysCCError {N : ℕ} (e : Fin N × Fin N)
    (X : EuclideanSpace ℝ (Fin (3 * N))) : ℝ :=
  ccContactError
    (circleCenterProj N e.1 X) (circleRadiusProj N e.1 X)
    (circleCenterProj N e.2 X) (circleRadiusProj N e.2 X)

theorem sysCCError_def {N : ℕ} (e : Fin N × Fin N)
    (X : EuclideanSpace ℝ (Fin (3 * N))) :
    sysCCError e X =
      ccContactError
        (circleCenterProj N e.1 X) (circleRadiusProj N e.1 X)
        (circleCenterProj N e.2 X) (circleRadiusProj N e.2 X) := by
  rfl

/-- State correction vector produced by one CC constraint `e = (i, j)` with parameter `q`. -/
noncomputable def sysCCCorrection {N : ℕ} (q : ℝ) (e : Fin N × Fin N)
    (X : EuclideanSpace ℝ (Fin (3 * N))) : EuclideanSpace ℝ (Fin (3 * N)) :=
  let d := sysCCError e X
  let α := (1 - q) / 4 * d
  let u := ccUnitDir (circleCenterProj N e.1 X) (circleCenterProj N e.2 X)
  (circleCenterEmbed N e.1 (α • u) + circleRadiusEmbed N e.1 α) +
    (circleCenterEmbed N e.2 (-(α • u)) + circleRadiusEmbed N e.2 α)

theorem sysCCCorrection_def {N : ℕ} (q : ℝ) (e : Fin N × Fin N)
    (X : EuclideanSpace ℝ (Fin (3 * N))) :
    sysCCCorrection q e X =
      (circleCenterEmbed N e.1
          (((1 - q) / 4 * sysCCError e X) •
            ccUnitDir (circleCenterProj N e.1 X) (circleCenterProj N e.2 X)) +
        circleRadiusEmbed N e.1 ((1 - q) / 4 * sysCCError e X)) +
      (circleCenterEmbed N e.2
          (-(((1 - q) / 4 * sysCCError e X) •
            ccUnitDir (circleCenterProj N e.1 X) (circleCenterProj N e.2 X))) +
        circleRadiusEmbed N e.2 ((1 - q) / 4 * sysCCError e X)) := by
  rfl

/-- Simultaneous `N`-circle LC–CC update map `T_q(X)` for constraint lists `lcList`, `ccList`. -/
noncomputable def lcccUpdate {N : ℕ}
    (lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ccList : List (Fin N × Fin N)) (q : ℝ) (X : EuclideanSpace ℝ (Fin (3 * N))) :
    EuclideanSpace ℝ (Fin (3 * N)) :=
  X + (lcList.map (fun e ↦ sysLCCorrection q e X)).sum +
    (ccList.map (fun e ↦ sysCCCorrection q e X)).sum

theorem lcccUpdate_def {N : ℕ}
    (lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ccList : List (Fin N × Fin N)) (q : ℝ) (X : EuclideanSpace ℝ (Fin (3 * N))) :
    lcccUpdate lcList ccList q X =
      X + (lcList.map (fun e ↦ sysLCCorrection q e X)).sum +
        (ccList.map (fun e ↦ sysCCCorrection q e X)).sum := by
  rfl

theorem circleCenterProj_add_sysLCCorrection_self {N : ℕ} (q : ℝ)
    (e : Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin (3 * N))) :
    circleCenterProj N e.1 (X + sysLCCorrection q e X) =
      lcCenterStep e.2 q (circleCenterProj N e.1 X) (circleRadiusProj N e.1 X) := by
  simp [sysLCCorrection_def, lcCenterStep_def, sysLCError_def]

theorem circleRadiusProj_add_sysLCCorrection_self {N : ℕ} (q : ℝ)
    (e : Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin (3 * N))) :
    circleRadiusProj N e.1 (X + sysLCCorrection q e X) =
      lcRadiusStep e.2 q (circleCenterProj N e.1 X) (circleRadiusProj N e.1 X) := by
  simp [sysLCCorrection_def, lcRadiusStep_def, sysLCError_def, sub_eq_add_neg]

theorem circleCenterProj_add_sysLCCorrection_of_ne {N : ℕ} (q : ℝ)
    {e : Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} {k : Fin N} (hk : k ≠ e.1)
    (X : EuclideanSpace ℝ (Fin (3 * N))) :
    circleCenterProj N k (X + sysLCCorrection q e X) = circleCenterProj N k X := by
  simp [sysLCCorrection_def, hk]

theorem circleRadiusProj_add_sysLCCorrection_of_ne {N : ℕ} (q : ℝ)
    {e : Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} {k : Fin N} (hk : k ≠ e.1)
    (X : EuclideanSpace ℝ (Fin (3 * N))) :
    circleRadiusProj N k (X + sysLCCorrection q e X) = circleRadiusProj N k X := by
  simp [sysLCCorrection_def, hk]

theorem circleCenterProj_add_sysCCCorrection_fst {N : ℕ} (q : ℝ)
    {e : Fin N × Fin N} (he : e.1 ≠ e.2) (X : EuclideanSpace ℝ (Fin (3 * N))) :
    circleCenterProj N e.1 (X + sysCCCorrection q e X) =
      ccCenterLeftStep q (circleCenterProj N e.1 X) (circleRadiusProj N e.1 X)
        (circleCenterProj N e.2 X) (circleRadiusProj N e.2 X) := by
  simp [sysCCCorrection_def, ccCenterLeftStep_def, sysCCError_def, he]

theorem circleRadiusProj_add_sysCCCorrection_fst {N : ℕ} (q : ℝ)
    {e : Fin N × Fin N} (he : e.1 ≠ e.2) (X : EuclideanSpace ℝ (Fin (3 * N))) :
    circleRadiusProj N e.1 (X + sysCCCorrection q e X) =
      ccRadiusLeftStep q (circleCenterProj N e.1 X) (circleRadiusProj N e.1 X)
        (circleCenterProj N e.2 X) (circleRadiusProj N e.2 X) := by
  simp [sysCCCorrection_def, ccRadiusLeftStep_def, sysCCError_def, he]

theorem circleCenterProj_add_sysCCCorrection_snd {N : ℕ} (q : ℝ)
    {e : Fin N × Fin N} (he : e.1 ≠ e.2) (X : EuclideanSpace ℝ (Fin (3 * N))) :
    circleCenterProj N e.2 (X + sysCCCorrection q e X) =
      ccCenterRightStep q (circleCenterProj N e.1 X) (circleRadiusProj N e.1 X)
        (circleCenterProj N e.2 X) (circleRadiusProj N e.2 X) := by
  simp [sysCCCorrection_def, ccCenterRightStep_def, sysCCError_def, he.symm, sub_eq_add_neg]

theorem circleRadiusProj_add_sysCCCorrection_snd {N : ℕ} (q : ℝ)
    {e : Fin N × Fin N} (he : e.1 ≠ e.2) (X : EuclideanSpace ℝ (Fin (3 * N))) :
    circleRadiusProj N e.2 (X + sysCCCorrection q e X) =
      ccRadiusRightStep q (circleCenterProj N e.1 X) (circleRadiusProj N e.1 X)
        (circleCenterProj N e.2 X) (circleRadiusProj N e.2 X) := by
  simp [sysCCCorrection_def, ccRadiusRightStep_def, sysCCError_def, he.symm]

theorem circleCenterProj_add_sysCCCorrection_of_ne {N : ℕ} (q : ℝ)
    {e : Fin N × Fin N} {k : Fin N} (hk1 : k ≠ e.1) (hk2 : k ≠ e.2)
    (X : EuclideanSpace ℝ (Fin (3 * N))) :
    circleCenterProj N k (X + sysCCCorrection q e X) = circleCenterProj N k X := by
  simp [sysCCCorrection_def, hk1, hk2]

theorem circleRadiusProj_add_sysCCCorrection_of_ne {N : ℕ} (q : ℝ)
    {e : Fin N × Fin N} {k : Fin N} (hk1 : k ≠ e.1) (hk2 : k ≠ e.2)
    (X : EuclideanSpace ℝ (Fin (3 * N))) :
    circleRadiusProj N k (X + sysCCCorrection q e X) = circleRadiusProj N k X := by
  simp [sysCCCorrection_def, hk1, hk2]

/-- Unweighted contact-error energy `F(X) = (1/4) ∑ l_k(X)^2 + (1/8) ∑ c_{ij}(X)^2`. -/
noncomputable def lcccEnergyF {N : ℕ}
    (lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ccList : List (Fin N × Fin N)) (X : EuclideanSpace ℝ (Fin (3 * N))) : ℝ :=
  (1 / 4 : ℝ) * (lcList.map (fun e ↦ sysLCError e X ^ 2)).sum +
    (1 / 8 : ℝ) * (ccList.map (fun e ↦ sysCCError e X ^ 2)).sum

theorem lcccEnergyF_def {N : ℕ}
    (lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ccList : List (Fin N × Fin N)) (X : EuclideanSpace ℝ (Fin (3 * N))) :
    lcccEnergyF lcList ccList X =
      (1 / 4 : ℝ) * (lcList.map (fun e ↦ sysLCError e X ^ 2)).sum +
        (1 / 8 : ℝ) * (ccList.map (fun e ↦ sysCCError e X ^ 2)).sum := by
  rfl

/-- Step-weighted contact-error energy `E_q(X) = (1 - q) * F(X)`. -/
noncomputable def lcccEnergyEq {N : ℕ}
    (lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ccList : List (Fin N × Fin N)) (q : ℝ) (X : EuclideanSpace ℝ (Fin (3 * N))) : ℝ :=
  (1 - q) * lcccEnergyF lcList ccList X

theorem lcccEnergyEq_def {N : ℕ}
    (lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ccList : List (Fin N × Fin N)) (q : ℝ) (X : EuclideanSpace ℝ (Fin (3 * N))) :
    lcccEnergyEq lcList ccList q X = (1 - q) * lcccEnergyF lcList ccList X := by
  rfl

private lemma list_sum_nonneg_of_sq {α : Type*} (l : List α) (f : α → ℝ) :
    0 ≤ (l.map (fun a ↦ f a ^ 2)).sum :=
  List.sum_nonneg fun _ hx ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact sq_nonneg _

private lemma list_sum_sq_eq_zero_iff {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map (fun a ↦ f a ^ 2)).sum = 0 ↔ ∀ a ∈ l, f a = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h0 : 0 ≤ f a ^ 2 := sq_nonneg _
    have h1 : 0 ≤ (l.map (fun b ↦ f b ^ 2)).sum := list_sum_nonneg_of_sq l f
    simp only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro hs
      have ha : f a ^ 2 = 0 := by linarith
      have hl : (l.map (fun b ↦ f b ^ 2)).sum = 0 := by linarith
      exact ⟨sq_eq_zero_iff.mp ha, ih.mp hl⟩
    · intro ⟨ha, hl⟩
      rw [ha, ih.mpr hl]
      norm_num

theorem lcccEnergyF_nonneg {N : ℕ}
    (lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ccList : List (Fin N × Fin N)) (X : EuclideanSpace ℝ (Fin (3 * N))) :
    0 ≤ lcccEnergyF lcList ccList X := by
  rw [lcccEnergyF_def]
  have h1 := list_sum_nonneg_of_sq lcList (fun e ↦ sysLCError e X)
  have h2 := list_sum_nonneg_of_sq ccList (fun e ↦ sysCCError e X)
  positivity

theorem lcccEnergyEq_nonneg {N : ℕ}
    (lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ccList : List (Fin N × Fin N)) {q : ℝ} (hq : q ≤ 1)
    (X : EuclideanSpace ℝ (Fin (3 * N))) :
    0 ≤ lcccEnergyEq lcList ccList q X := by
  rw [lcccEnergyEq_def]
  exact mul_nonneg (sub_nonneg.mpr hq) (lcccEnergyF_nonneg lcList ccList X)

theorem lcccEnergyF_eq_zero_iff {N : ℕ}
    (lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ccList : List (Fin N × Fin N)) (X : EuclideanSpace ℝ (Fin (3 * N))) :
    lcccEnergyF lcList ccList X = 0 ↔
      (∀ e ∈ lcList, sysLCError e X = 0) ∧ (∀ e ∈ ccList, sysCCError e X = 0) := by
  rw [lcccEnergyF_def]
  have h1 := list_sum_nonneg_of_sq lcList (fun e ↦ sysLCError e X)
  have h2 := list_sum_nonneg_of_sq ccList (fun e ↦ sysCCError e X)
  refine ⟨fun h ↦ ?_, fun ⟨hlc, hcc⟩ ↦ ?_⟩
  · have hz1 : (lcList.map (fun e ↦ sysLCError e X ^ 2)).sum = 0 := by linarith
    have hz2 : (ccList.map (fun e ↦ sysCCError e X ^ 2)).sum = 0 := by linarith
    exact ⟨(list_sum_sq_eq_zero_iff lcList (fun e ↦ sysLCError e X)).mp hz1,
      (list_sum_sq_eq_zero_iff ccList (fun e ↦ sysCCError e X)).mp hz2⟩
  · rw [(list_sum_sq_eq_zero_iff lcList (fun e ↦ sysLCError e X)).mpr hlc,
      (list_sum_sq_eq_zero_iff ccList (fun e ↦ sysCCError e X)).mpr hcc]
    ring

theorem lcccUpdate_isFixedPt_of_zero_error {N : ℕ}
    {lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    {ccList : List (Fin N × Fin N)} {X : EuclideanSpace ℝ (Fin (3 * N))}
    (hlc : ∀ e ∈ lcList, sysLCError e X = 0)
    (hcc : ∀ e ∈ ccList, sysCCError e X = 0) (q : ℝ) :
    Function.IsFixedPt (lcccUpdate lcList ccList q) X := by
  change lcccUpdate lcList ccList q X = X
  rw [lcccUpdate_def]
  have hsum1 : (lcList.map (fun e ↦ sysLCCorrection q e X)).sum = 0 := by
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    simp [sysLCCorrection_def, hlc e he]
  have hsum2 : (ccList.map (fun e ↦ sysCCCorrection q e X)).sum = 0 := by
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    simp [sysCCCorrection_def, hcc e he]
  rw [hsum1, hsum2, add_zero, add_zero]

theorem lcccEnergyF_isMinOn_of_zero_error {N : ℕ}
    {lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    {ccList : List (Fin N × Fin N)} {X : EuclideanSpace ℝ (Fin (3 * N))}
    (hlc : ∀ e ∈ lcList, sysLCError e X = 0)
    (hcc : ∀ e ∈ ccList, sysCCError e X = 0) (Y : EuclideanSpace ℝ (Fin (3 * N))) :
    lcccEnergyF lcList ccList X ≤ lcccEnergyF lcList ccList Y := by
  rw [(lcccEnergyF_eq_zero_iff lcList ccList X).mpr ⟨hlc, hcc⟩]
  exact lcccEnergyF_nonneg lcList ccList Y

/-! ### 3. Regular Open Domain, Explicit Gradients, Gradient-Descent Identity & Smoothness -/

/-- Open locus of `3N`-states where every LC center avoids its line and every CC pair has
distinct centers. -/
def lcccRegularSet {N : ℕ}
    (lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ccList : List (Fin N × Fin N)) : Set (EuclideanSpace ℝ (Fin (3 * N))) :=
  {X | (∀ e ∈ lcList, circleCenterProj N e.1 X ∉ e.2) ∧
    (∀ e ∈ ccList, circleCenterProj N e.1 X ≠ circleCenterProj N e.2 X)}

theorem mem_lcccRegularSet_iff {N : ℕ}
    (lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ccList : List (Fin N × Fin N)) (X : EuclideanSpace ℝ (Fin (3 * N))) :
    X ∈ lcccRegularSet lcList ccList ↔
      (∀ e ∈ lcList, circleCenterProj N e.1 X ∉ e.2) ∧
        (∀ e ∈ ccList, circleCenterProj N e.1 X ≠ circleCenterProj N e.2 X) := by
  rfl

private lemma isOpen_iInter_list {E α : Type*} [TopologicalSpace E]
    (l : List α) (s : α → Set E) (hs : ∀ a ∈ l, IsOpen (s a)) :
    IsOpen (⋂ a ∈ l, s a) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have heq : (⋂ x ∈ a :: l, s x) = s a ∩ (⋂ x ∈ l, s x) := by
      ext y; simp [Set.mem_iInter]
    rw [heq]
    exact (hs a List.mem_cons_self).inter (ih fun b hb ↦ hs b (List.mem_cons_of_mem a hb))

theorem isOpen_lcccRegularSet {N : ℕ}
    (lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ccList : List (Fin N × Fin N)) :
    IsOpen (lcccRegularSet lcList ccList) := by
  have heq : lcccRegularSet lcList ccList =
      (⋂ e ∈ lcList, {X : EuclideanSpace ℝ (Fin (3 * N)) | circleCenterProj N e.1 X ∉ e.2}) ∩
        (⋂ e ∈ ccList, {X : EuclideanSpace ℝ (Fin (3 * N)) |
          circleCenterProj N e.1 X ≠ circleCenterProj N e.2 X}) := by
    ext X
    simp [mem_lcccRegularSet_iff]
  rw [heq]
  refine IsOpen.inter (isOpen_iInter_list lcList _ fun e _ ↦ ?_)
    (isOpen_iInter_list ccList _ fun e _ ↦ ?_)
  · have hclosed : IsClosed (e.2 : Set (EuclideanSpace ℝ (Fin 2))) :=
      e.2.isClosed_of_finiteDimensional
    exact hclosed.isOpen_compl.preimage (circleCenterProj N e.1).continuous
  · have hclosed : IsClosed {X : EuclideanSpace ℝ (Fin (3 * N)) |
        circleCenterProj N e.1 X = circleCenterProj N e.2 X} :=
      isClosed_eq (circleCenterProj N e.1).continuous (circleCenterProj N e.2).continuous
    simpa [Set.compl_ofPred] using hclosed.isOpen_compl

/-- Explicit state-space gradient vector of `sysLCError e` on `lcccRegularSet`. -/
noncomputable def sysLCGradVec {N : ℕ}
    (e : Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin (3 * N))) : EuclideanSpace ℝ (Fin (3 * N)) :=
  circleCenterEmbed N e.1 (-lineUnitNormal e.2 (circleCenterProj N e.1 X)) +
    circleRadiusEmbed N e.1 1

theorem sysLCGradVec_def {N : ℕ}
    (e : Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin (3 * N))) :
    sysLCGradVec e X =
      circleCenterEmbed N e.1 (-lineUnitNormal e.2 (circleCenterProj N e.1 X)) +
        circleRadiusEmbed N e.1 1 := by
  rfl

/-- Explicit state-space gradient vector of `sysCCError e` on `lcccRegularSet`. -/
noncomputable def sysCCGradVec {N : ℕ} (e : Fin N × Fin N)
    (X : EuclideanSpace ℝ (Fin (3 * N))) : EuclideanSpace ℝ (Fin (3 * N)) :=
  let u := ccUnitDir (circleCenterProj N e.1 X) (circleCenterProj N e.2 X)
  (circleCenterEmbed N e.1 (-u) - circleRadiusEmbed N e.1 1) +
    (circleCenterEmbed N e.2 u - circleRadiusEmbed N e.2 1)

theorem sysCCGradVec_def {N : ℕ} (e : Fin N × Fin N)
    (X : EuclideanSpace ℝ (Fin (3 * N))) :
    sysCCGradVec e X =
      (circleCenterEmbed N e.1
          (-ccUnitDir (circleCenterProj N e.1 X) (circleCenterProj N e.2 X)) -
        circleRadiusEmbed N e.1 1) +
      (circleCenterEmbed N e.2
          (ccUnitDir (circleCenterProj N e.1 X) (circleCenterProj N e.2 X)) -
        circleRadiusEmbed N e.2 1) := by
  rfl

theorem inner_sysLCGradVec {N : ℕ}
    (e : Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (X v : EuclideanSpace ℝ (Fin (3 * N))) :
    ⟪sysLCGradVec e X, v⟫ =
      circleRadiusProj N e.1 v -
        ⟪lineUnitNormal e.2 (circleCenterProj N e.1 X), circleCenterProj N e.1 v⟫ := by
  rw [sysLCGradVec_def, inner_add_left, inner_circleCenterEmbed_left,
    inner_circleRadiusEmbed_left, inner_neg_left, one_mul]
  ring

theorem inner_sysCCGradVec {N : ℕ} (e : Fin N × Fin N)
    (X v : EuclideanSpace ℝ (Fin (3 * N))) :
    ⟪sysCCGradVec e X, v⟫ =
      ⟪ccUnitDir (circleCenterProj N e.1 X) (circleCenterProj N e.2 X),
          circleCenterProj N e.2 v - circleCenterProj N e.1 v⟫ -
        circleRadiusProj N e.1 v - circleRadiusProj N e.2 v := by
  rw [sysCCGradVec_def, inner_add_left, inner_sub_left, inner_sub_left,
    inner_circleCenterEmbed_left, inner_circleRadiusEmbed_left,
    inner_circleCenterEmbed_left, inner_circleRadiusEmbed_left,
    inner_neg_left, inner_sub_right, one_mul]
  ring

theorem norm_sq_sysLCGradVec {N : ℕ}
    {e : Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : (e.2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {X : EuclideanSpace ℝ (Fin (3 * N))} (hX : circleCenterProj N e.1 X ∉ e.2) :
    ‖sysLCGradVec e X‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sysLCGradVec]
  have h1 : circleRadiusProj N e.1 (sysLCGradVec e X) = 1 := by
    simp [sysLCGradVec_def]
  have h2 : circleCenterProj N e.1 (sysLCGradVec e X) =
      -lineUnitNormal e.2 (circleCenterProj N e.1 X) := by
    simp [sysLCGradVec_def]
  rw [h1, h2, inner_neg_right, real_inner_self_eq_norm_sq, norm_lineUnitNormal hL hX]
  norm_num

theorem norm_sq_sysCCGradVec {N : ℕ} {e : Fin N × Fin N} (he : e.1 ≠ e.2)
    {X : EuclideanSpace ℝ (Fin (3 * N))}
    (hX : circleCenterProj N e.1 X ≠ circleCenterProj N e.2 X) :
    ‖sysCCGradVec e X‖ ^ 2 = 4 := by
  rw [← real_inner_self_eq_norm_sq, inner_sysCCGradVec]
  have hr1 : circleRadiusProj N e.1 (sysCCGradVec e X) = -1 := by
    simp [sysCCGradVec_def, he]
  have hr2 : circleRadiusProj N e.2 (sysCCGradVec e X) = -1 := by
    simp [sysCCGradVec_def, he.symm]
  have hc1 : circleCenterProj N e.1 (sysCCGradVec e X) =
      -ccUnitDir (circleCenterProj N e.1 X) (circleCenterProj N e.2 X) := by
    simp [sysCCGradVec_def, he]
  have hc2 : circleCenterProj N e.2 (sysCCGradVec e X) =
      ccUnitDir (circleCenterProj N e.1 X) (circleCenterProj N e.2 X) := by
    simp [sysCCGradVec_def, he.symm]
  set u := ccUnitDir (circleCenterProj N e.1 X) (circleCenterProj N e.2 X)
  rw [hr1, hr2, hc1, hc2, inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq,
    norm_ccUnitDir hX]
  norm_num

theorem sysLCCorrection_eq_neg_smul_grad {N : ℕ} (q : ℝ)
    (e : Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin (3 * N))) :
    sysLCCorrection q e X =
      -((1 - q) / 2 * sysLCError e X) • sysLCGradVec e X := by
  set coef := (1 - q) * sysLCError e X / 2
  rw [sysLCCorrection_def, sysLCGradVec_def, show (1 - q) / 2 * sysLCError e X = coef by ring,
    neg_smul, smul_add, neg_add, ← map_smul, ← map_smul, sub_eq_add_neg]
  congr 1
  · simp [← map_neg, coef]
  · simp [coef]

theorem sysCCCorrection_eq_neg_smul_grad {N : ℕ} (q : ℝ) (e : Fin N × Fin N)
    (X : EuclideanSpace ℝ (Fin (3 * N))) :
    sysCCCorrection q e X =
      -((1 - q) / 4 * sysCCError e X) • sysCCGradVec e X := by
  set α := (1 - q) / 4 * sysCCError e X
  set u := ccUnitDir (circleCenterProj N e.1 X) (circleCenterProj N e.2 X)
  rw [sysCCCorrection_def, sysCCGradVec_def, neg_smul, smul_add, smul_sub, smul_sub,
    neg_add, neg_sub, neg_sub]
  simp only [← map_smul, ← map_neg, smul_neg, neg_neg, smul_eq_mul, mul_one,
    sub_eq_add_neg]
  change (circleCenterEmbed N e.1 (α • u) + circleRadiusEmbed N e.1 α) +
      (circleCenterEmbed N e.2 (-(α • u)) + circleRadiusEmbed N e.2 α) =
    (circleRadiusEmbed N e.1 α + circleCenterEmbed N e.1 (α • u)) +
      (circleRadiusEmbed N e.2 α + circleCenterEmbed N e.2 (-(α • u)))
  abel

theorem hasGradientAt_sysLCError {N : ℕ}
    {e : Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : (e.2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {X : EuclideanSpace ℝ (Fin (3 * N))} (hX : circleCenterProj N e.1 X ∉ e.2) :
    HasGradientAt (sysLCError e) (sysLCGradVec e X) X := by
  have heq : sysLCError e = fun Y ↦ circleRadiusProj N e.1 Y -
      linePointDist e.2 (circleCenterProj N e.1 Y) :=
    funext fun Y ↦ by simp [sysLCError_def, lcContactError_def]
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  have hrad : HasFDerivAt (fun Y ↦ circleRadiusProj N e.1 Y)
      (circleRadiusProj N e.1) X := (circleRadiusProj N e.1).hasFDerivAt
  have hdist : HasFDerivAt (fun Y ↦ linePointDist e.2 (circleCenterProj N e.1 Y))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (lineUnitNormal e.2 (circleCenterProj N e.1 X))).comp (circleCenterProj N e.1)) X :=
    (hasGradientAt_linePointDist hL hX).hasFDerivAt.comp X (circleCenterProj N e.1).hasFDerivAt
  refine (hrad.sub hdist).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, inner_sysLCGradVec]

theorem hasGradientAt_sysCCError {N : ℕ} {e : Fin N × Fin N}
    {X : EuclideanSpace ℝ (Fin (3 * N))}
    (hX : circleCenterProj N e.1 X ≠ circleCenterProj N e.2 X) :
    HasGradientAt (sysCCError e) (sysCCGradVec e X) X := by
  have heq : sysCCError e = fun Y ↦
      ‖circleCenterProj N e.2 Y - circleCenterProj N e.1 Y‖ -
        circleRadiusProj N e.1 Y - circleRadiusProj N e.2 Y :=
    funext fun Y ↦ by simp [sysCCError_def, ccContactError_def]
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  have hsub : HasFDerivAt
      (fun Y ↦ circleCenterProj N e.2 Y - circleCenterProj N e.1 Y)
      (circleCenterProj N e.2 - circleCenterProj N e.1) X :=
    (circleCenterProj N e.2 - circleCenterProj N e.1).hasFDerivAt
  have hnorm0 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖p‖)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (ccUnitDir (circleCenterProj N e.1 X) (circleCenterProj N e.2 X)))
      (circleCenterProj N e.2 X - circleCenterProj N e.1 X) := by
    simpa [ccUnitDir_def] using (hasGradientAt_norm_sub (sub_ne_zero.mpr hX.symm)).hasFDerivAt
  have hnorm : HasFDerivAt
      (fun Y ↦ ‖circleCenterProj N e.2 Y - circleCenterProj N e.1 Y‖)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (ccUnitDir (circleCenterProj N e.1 X) (circleCenterProj N e.2 X))).comp
        (circleCenterProj N e.2 - circleCenterProj N e.1)) X :=
    hnorm0.comp X hsub
  refine ((hnorm.sub (circleRadiusProj N e.1).hasFDerivAt).sub
    (circleRadiusProj N e.2).hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, inner_sysCCGradVec, inner_sub_right]

/-- Explicit state-space gradient vector `∇ F(X)` of the contact-error energy `F`. -/
noncomputable def lcccGradF {N : ℕ}
    (lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ccList : List (Fin N × Fin N)) (X : EuclideanSpace ℝ (Fin (3 * N))) :
    EuclideanSpace ℝ (Fin (3 * N)) :=
  (1 / 2 : ℝ) • (lcList.map (fun e ↦ sysLCError e X • sysLCGradVec e X)).sum +
    (1 / 4 : ℝ) • (ccList.map (fun e ↦ sysCCError e X • sysCCGradVec e X)).sum

theorem lcccGradF_def {N : ℕ}
    (lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ccList : List (Fin N × Fin N)) (X : EuclideanSpace ℝ (Fin (3 * N))) :
    lcccGradF lcList ccList X =
      (1 / 2 : ℝ) • (lcList.map (fun e ↦ sysLCError e X • sysLCGradVec e X)).sum +
        (1 / 4 : ℝ) • (ccList.map (fun e ↦ sysCCError e X • sysCCGradVec e X)).sum := by
  rfl

private theorem hasGradientAt_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {g x : E} (hf : HasGradientAt f g x) :
    HasGradientAt (fun y ↦ f y ^ 2) ((2 * f x) • g) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * f x) (f x) := by
    simpa using hasDerivAt_pow 2 (f x)
  refine (hsq.comp_hasFDerivAt x hf.hasFDerivAt).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

private theorem hasGradientAt_list_sum {E α : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (l : List α) (f : α → E → ℝ) (g : α → E) (x : E)
    (hf : ∀ a ∈ l, HasGradientAt (f a) (g a) x) :
    HasGradientAt (fun y ↦ (l.map (fun a ↦ f a y)).sum) (l.map g).sum x := by
  induction l with
  | nil =>
    simpa using (hasFDerivAt_const (0 : ℝ) x).hasGradientAt
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := hf a List.mem_cons_self
    have hl := ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb)
    rw [hasGradientAt_iff_hasFDerivAt]
    convert ha.hasFDerivAt.add hl.hasFDerivAt using 1
    simp

private lemma list_sum_two_mul_smul {α E : Type*} [AddCommGroup E] [Module ℝ E]
    (l : List α) (f : α → ℝ) (g : α → E) :
    (l.map (fun a ↦ (2 * f a) • g a)).sum = (2 : ℝ) • (l.map (fun a ↦ f a • g a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, smul_add]
    rw [mul_smul]

theorem hasGradientAt_lcccEnergyF {N : ℕ}
    {lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    {ccList : List (Fin N × Fin N)}
    (hLC_ne : ∀ e ∈ lcList, (e.2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {X : EuclideanSpace ℝ (Fin (3 * N))} (hX : X ∈ lcccRegularSet lcList ccList) :
    HasGradientAt (lcccEnergyF lcList ccList) (lcccGradF lcList ccList X) X := by
  have heq : lcccEnergyF lcList ccList =
      fun Y ↦ (1 / 4 : ℝ) * (lcList.map (fun e ↦ sysLCError e Y ^ 2)).sum +
        (1 / 8 : ℝ) * (ccList.map (fun e ↦ sysCCError e Y ^ 2)).sum :=
    funext fun Y ↦ lcccEnergyF_def lcList ccList Y
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  have h1 : HasGradientAt (fun Y ↦ (lcList.map (fun e ↦ sysLCError e Y ^ 2)).sum)
      (lcList.map (fun e ↦ (2 * sysLCError e X) • sysLCGradVec e X)).sum X :=
    hasGradientAt_list_sum lcList (fun e Y ↦ sysLCError e Y ^ 2)
      (fun e ↦ (2 * sysLCError e X) • sysLCGradVec e X) X fun e he ↦
        hasGradientAt_sq (hasGradientAt_sysLCError (hLC_ne e he) (hX.1 e he))
  have h2 : HasGradientAt (fun Y ↦ (ccList.map (fun e ↦ sysCCError e Y ^ 2)).sum)
      (ccList.map (fun e ↦ (2 * sysCCError e X) • sysCCGradVec e X)).sum X :=
    hasGradientAt_list_sum ccList (fun e Y ↦ sysCCError e Y ^ 2)
      (fun e ↦ (2 * sysCCError e X) • sysCCGradVec e X) X fun e he ↦
        hasGradientAt_sq (hasGradientAt_sysCCError (hX.2 e he))
  have hsum := ((h1.hasFDerivAt.const_smul (1 / 4 : ℝ)).add
    (h2.hasFDerivAt.const_smul (1 / 8 : ℝ)))
  refine hsum.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, lcccGradF_def,
    inner_add_left, real_inner_smul_left, smul_eq_mul]
  rw [list_sum_two_mul_smul lcList (fun e ↦ sysLCError e X) (fun e ↦ sysLCGradVec e X),
    list_sum_two_mul_smul ccList (fun e ↦ sysCCError e X) (fun e ↦ sysCCGradVec e X),
    real_inner_smul_left, real_inner_smul_left]
  ring

theorem gradient_lcccEnergyF {N : ℕ}
    {lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    {ccList : List (Fin N × Fin N)}
    (hLC_ne : ∀ e ∈ lcList, (e.2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {X : EuclideanSpace ℝ (Fin (3 * N))} (hX : X ∈ lcccRegularSet lcList ccList) :
    gradient (lcccEnergyF lcList ccList) X = lcccGradF lcList ccList X :=
  (hasGradientAt_lcccEnergyF hLC_ne hX).gradient

theorem hasGradientAt_lcccEnergyEq {N : ℕ}
    {lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    {ccList : List (Fin N × Fin N)}
    (hLC_ne : ∀ e ∈ lcList, (e.2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (q : ℝ) {X : EuclideanSpace ℝ (Fin (3 * N))} (hX : X ∈ lcccRegularSet lcList ccList) :
    HasGradientAt (lcccEnergyEq lcList ccList q) ((1 - q) • lcccGradF lcList ccList X) X := by
  have heq : lcccEnergyEq lcList ccList q = fun Y ↦ (1 - q) * lcccEnergyF lcList ccList Y :=
    funext fun Y ↦ lcccEnergyEq_def lcList ccList q Y
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  refine ((hasGradientAt_lcccEnergyF hLC_ne hX).hasFDerivAt.const_smul (1 - q)).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

theorem lcccUpdate_eq_sub_smul_lcccGradF {N : ℕ}
    (lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ccList : List (Fin N × Fin N)) (q : ℝ) (X : EuclideanSpace ℝ (Fin (3 * N))) :
    lcccUpdate lcList ccList q X = X - (1 - q) • lcccGradF lcList ccList X := by
  rw [lcccUpdate_def, lcccGradF_def, smul_add, smul_smul, smul_smul]
  have hlc : (lcList.map (fun e ↦ sysLCCorrection q e X)).sum =
      -((1 - q) * (1 / 2 : ℝ)) •
        (lcList.map (fun e ↦ sysLCError e X • sysLCGradVec e X)).sum := by
    induction lcList with
    | nil => simp
    | cons e l ih =>
      calc (List.map (fun e ↦ sysLCCorrection q e X) (e :: l)).sum
        _ = sysLCCorrection q e X + (List.map (fun e ↦ sysLCCorrection q e X) l).sum := by simp
        _ = -((1 - q) / 2 * sysLCError e X) • sysLCGradVec e X +
              -((1 - q) * (1 / 2 : ℝ)) •
                (List.map (fun e ↦ sysLCError e X • sysLCGradVec e X) l).sum := by
            rw [sysLCCorrection_eq_neg_smul_grad, ih]
        _ = -((1 - q) * (1 / 2 : ℝ)) •
              (List.map (fun e ↦ sysLCError e X • sysLCGradVec e X) (e :: l)).sum := by
            simp only [List.map_cons, List.sum_cons, smul_add, neg_smul]
            congr 1
            rw [← neg_smul, ← neg_smul, smul_smul]
            congr 1
            ring
  have hcc : (ccList.map (fun e ↦ sysCCCorrection q e X)).sum =
      -((1 - q) * (1 / 4 : ℝ)) •
        (ccList.map (fun e ↦ sysCCError e X • sysCCGradVec e X)).sum := by
    induction ccList with
    | nil => simp
    | cons e l ih =>
      calc (List.map (fun e ↦ sysCCCorrection q e X) (e :: l)).sum
        _ = sysCCCorrection q e X + (List.map (fun e ↦ sysCCCorrection q e X) l).sum := by simp
        _ = -((1 - q) / 4 * sysCCError e X) • sysCCGradVec e X +
              -((1 - q) * (1 / 4 : ℝ)) •
                (List.map (fun e ↦ sysCCError e X • sysCCGradVec e X) l).sum := by
            rw [sysCCCorrection_eq_neg_smul_grad, ih]
        _ = -((1 - q) * (1 / 4 : ℝ)) •
              (List.map (fun e ↦ sysCCError e X • sysCCGradVec e X) (e :: l)).sum := by
            simp only [List.map_cons, List.sum_cons, smul_add, neg_smul]
            congr 1
            rw [← neg_smul, ← neg_smul, smul_smul]
            congr 1
            ring
  rw [hlc, hcc, neg_smul, neg_smul, sub_eq_add_neg]
  abel

theorem lcccUpdate_fun_eq {N : ℕ}
    (lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ccList : List (Fin N × Fin N)) (q : ℝ) :
    lcccUpdate lcList ccList q = fun Y ↦
      Y - (1 - q) • ((1 / 2 : ℝ) •
        (lcList.map (fun e ↦ sysLCError e Y • sysLCGradVec e Y)).sum +
        (1 / 4 : ℝ) • (ccList.map (fun e ↦ sysCCError e Y • sysCCGradVec e Y)).sum) :=
  funext fun Y ↦ by rw [lcccUpdate_eq_sub_smul_lcccGradF, lcccGradF_def]

theorem lcccUpdate_eq_sub_smul_gradient {N : ℕ}
    {lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    {ccList : List (Fin N × Fin N)}
    (hLC_ne : ∀ e ∈ lcList, (e.2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (q : ℝ) {X : EuclideanSpace ℝ (Fin (3 * N))} (hX : X ∈ lcccRegularSet lcList ccList) :
    lcccUpdate lcList ccList q X = X - (1 - q) • gradient (lcccEnergyF lcList ccList) X := by
  rw [gradient_lcccEnergyF hLC_ne hX, lcccUpdate_eq_sub_smul_lcccGradF]

theorem lcccUpdate_eq_sub_gradient_Eq {N : ℕ}
    {lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    {ccList : List (Fin N × Fin N)}
    (hLC_ne : ∀ e ∈ lcList, (e.2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (q : ℝ) {X : EuclideanSpace ℝ (Fin (3 * N))} (hX : X ∈ lcccRegularSet lcList ccList) :
    lcccUpdate lcList ccList q X = X - gradient (lcccEnergyEq lcList ccList q) X := by
  rw [(hasGradientAt_lcccEnergyEq hLC_ne q hX).gradient, lcccUpdate_eq_sub_smul_lcccGradF]

theorem isFixedPt_lcccUpdate_iff_lcccGradF_eq_zero {N : ℕ}
    {lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    {ccList : List (Fin N × Fin N)} {q : ℝ} (hq : q ≠ 1)
    (X : EuclideanSpace ℝ (Fin (3 * N))) :
    Function.IsFixedPt (lcccUpdate lcList ccList q) X ↔ lcccGradF lcList ccList X = 0 := by
  change lcccUpdate lcList ccList q X = X ↔ _
  rw [lcccUpdate_eq_sub_smul_lcccGradF, sub_eq_self, smul_eq_zero]
  simp [sub_ne_zero.mpr hq.symm]

theorem isFixedPt_lcccUpdate_iff_gradient_eq_zero {N : ℕ}
    {lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    {ccList : List (Fin N × Fin N)}
    (hLC_ne : ∀ e ∈ lcList, (e.2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {q : ℝ} (hq : q ≠ 1) {X : EuclideanSpace ℝ (Fin (3 * N))}
    (hX : X ∈ lcccRegularSet lcList ccList) :
    Function.IsFixedPt (lcccUpdate lcList ccList q) X ↔
      gradient (lcccEnergyF lcList ccList) X = 0 := by
  rw [gradient_lcccEnergyF hLC_ne hX, isFixedPt_lcccUpdate_iff_lcccGradF_eq_zero hq]

private theorem contDiffAt_sysLCGrad {N : ℕ}
    {e : Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : (e.2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {X : EuclideanSpace ℝ (Fin (3 * N))} (hX : circleCenterProj N e.1 X ∉ e.2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun Y ↦ sysLCError e Y • sysLCGradVec e Y) X := by
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) (circleCenterProj N e.1) X :=
    (circleCenterProj N e.1).contDiff.contDiffAt
  have hr : ContDiffAt ℝ (⊤ : ℕ∞) (circleRadiusProj N e.1) X :=
    (circleRadiusProj N e.1).contDiff.contDiffAt
  have hd : ContDiffAt ℝ (⊤ : ℕ∞) (fun Y ↦ linePointDist e.2 (circleCenterProj N e.1 Y)) X :=
    (contDiffAt_linePointDist hL hX).comp X hc
  have hu : ContDiffAt ℝ (⊤ : ℕ∞) (fun Y ↦ lineUnitNormal e.2 (circleCenterProj N e.1 Y)) X :=
    (contDiffAt_lineUnitNormal hL hX).comp X hc
  have herr : ContDiffAt ℝ (⊤ : ℕ∞) (sysLCError e) X := by
    have heq : sysLCError e = fun Y ↦ circleRadiusProj N e.1 Y -
        linePointDist e.2 (circleCenterProj N e.1 Y) :=
      funext fun Y ↦ by simp [sysLCError_def, lcContactError_def]
    rw [heq]; exact hr.sub hd
  have hgrad : ContDiffAt ℝ (⊤ : ℕ∞) (sysLCGradVec e) X := by
    have heq : sysLCGradVec e = fun Y ↦
        circleCenterEmbed N e.1 (-lineUnitNormal e.2 (circleCenterProj N e.1 Y)) +
          circleRadiusEmbed N e.1 1 :=
      funext fun Y ↦ sysLCGradVec_def e Y
    rw [heq]
    exact ((circleCenterEmbed N e.1).contDiff.contDiffAt.comp X hu.neg).add contDiffAt_const
  exact herr.smul hgrad

private theorem contDiffAt_sysCCGrad {N : ℕ} {e : Fin N × Fin N}
    {X : EuclideanSpace ℝ (Fin (3 * N))}
    (hX : circleCenterProj N e.1 X ≠ circleCenterProj N e.2 X) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun Y ↦ sysCCError e Y • sysCCGradVec e Y) X := by
  have hc1 : ContDiffAt ℝ (⊤ : ℕ∞) (circleCenterProj N e.1) X :=
    (circleCenterProj N e.1).contDiff.contDiffAt
  have hc2 : ContDiffAt ℝ (⊤ : ℕ∞) (circleCenterProj N e.2) X :=
    (circleCenterProj N e.2).contDiff.contDiffAt
  have hr1 : ContDiffAt ℝ (⊤ : ℕ∞) (circleRadiusProj N e.1) X :=
    (circleRadiusProj N e.1).contDiff.contDiffAt
  have hr2 : ContDiffAt ℝ (⊤ : ℕ∞) (circleRadiusProj N e.2) X :=
    (circleRadiusProj N e.2).contDiff.contDiffAt
  have hdist : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun Y ↦ ‖circleCenterProj N e.2 Y - circleCenterProj N e.1 Y‖) X :=
    (hc2.sub hc1).norm ℝ (sub_ne_zero.mpr hX.symm)
  have hu : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun Y ↦ ccUnitDir (circleCenterProj N e.1 Y) (circleCenterProj N e.2 Y)) X := by
    change ContDiffAt ℝ (⊤ : ℕ∞)
      ((fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ccUnitDir p.1 p.2) ∘
        fun Y ↦ (circleCenterProj N e.1 Y, circleCenterProj N e.2 Y)) X
    exact (contDiffAt_ccUnitDir
      (p := (circleCenterProj N e.1 X, circleCenterProj N e.2 X)) hX).comp X (hc1.prodMk hc2)
  have herr : ContDiffAt ℝ (⊤ : ℕ∞) (sysCCError e) X := by
    have heq : sysCCError e = fun Y ↦
        ‖circleCenterProj N e.2 Y - circleCenterProj N e.1 Y‖ -
          circleRadiusProj N e.1 Y - circleRadiusProj N e.2 Y :=
      funext fun Y ↦ by simp [sysCCError_def, ccContactError_def]
    rw [heq]; exact (hdist.sub hr1).sub hr2
  have hgrad : ContDiffAt ℝ (⊤ : ℕ∞) (sysCCGradVec e) X := by
    have heq : sysCCGradVec e = fun Y ↦
        (circleCenterEmbed N e.1
            (-ccUnitDir (circleCenterProj N e.1 Y) (circleCenterProj N e.2 Y)) -
          circleRadiusEmbed N e.1 1) +
        (circleCenterEmbed N e.2
            (ccUnitDir (circleCenterProj N e.1 Y) (circleCenterProj N e.2 Y)) -
          circleRadiusEmbed N e.2 1) :=
      funext fun Y ↦ sysCCGradVec_def e Y
    rw [heq]
    exact (((circleCenterEmbed N e.1).contDiff.contDiffAt.comp X hu.neg).sub contDiffAt_const).add
      (((circleCenterEmbed N e.2).contDiff.contDiffAt.comp X hu).sub contDiffAt_const)
  exact herr.smul hgrad

private theorem contDiffAt_list_sum {E F α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}
    (l : List α) (f : α → E → F) {x : E} (hf : ∀ a ∈ l, ContDiffAt ℝ n (f a) x) :
    ContDiffAt ℝ n (fun y ↦ (l.map (fun a ↦ f a y)).sum) x := by
  induction l with
  | nil => simpa using contDiffAt_const
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf a List.mem_cons_self).add (ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb))

theorem contDiffOn_lcccUpdate {N : ℕ}
    (lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ccList : List (Fin N × Fin N))
    (hLC_ne : ∀ e ∈ lcList, (e.2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) (q : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (lcccUpdate lcList ccList q) (lcccRegularSet lcList ccList) := by
  intro X hX
  rw [lcccUpdate_fun_eq]
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun Y ↦ (lcList.map (fun e ↦ sysLCError e Y • sysLCGradVec e Y)).sum) X :=
    contDiffAt_list_sum lcList (fun e Y ↦ sysLCError e Y • sysLCGradVec e Y)
      fun e he ↦ contDiffAt_sysLCGrad (hLC_ne e he) (hX.1 e he)
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun Y ↦ (ccList.map (fun e ↦ sysCCError e Y • sysCCGradVec e Y)).sum) X :=
    contDiffAt_list_sum ccList (fun e Y ↦ sysCCError e Y • sysCCGradVec e Y)
      fun e he ↦ contDiffAt_sysCCGrad (hX.2 e he)
  exact (contDiffAt_id.sub ((contDiffAt_const (c := 1 - q)).smul
    (((contDiffAt_const (c := (1 / 2 : ℝ))).smul h1).add
      ((contDiffAt_const (c := (1 / 4 : ℝ))).smul h2)))).contDiffWithinAt

/-! ### 4. Linearization Matrix `M` and Section 3.3 Zero-Error Stability Theorem -/

/-- Constraint gradient Gram matrix `M = (1/2) ∑ g_LC g_LCᵀ + (1/4) ∑ g_CC g_CCᵀ`. -/
noncomputable def lcccMatrixM {N : ℕ}
    (lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ccList : List (Fin N × Fin N)) (X : EuclideanSpace ℝ (Fin (3 * N))) :
    Matrix (Fin (3 * N)) (Fin (3 * N)) ℝ :=
  (1 / 2 : ℝ) • (lcList.map (fun e ↦
    Matrix.vecMulVec (sysLCGradVec e X).ofLp (sysLCGradVec e X).ofLp)).sum +
  (1 / 4 : ℝ) • (ccList.map (fun e ↦
    Matrix.vecMulVec (sysCCGradVec e X).ofLp (sysCCGradVec e X).ofLp)).sum

theorem lcccMatrixM_def {N : ℕ}
    (lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ccList : List (Fin N × Fin N)) (X : EuclideanSpace ℝ (Fin (3 * N))) :
    lcccMatrixM lcList ccList X =
      (1 / 2 : ℝ) • (lcList.map (fun e ↦
        Matrix.vecMulVec (sysLCGradVec e X).ofLp (sysLCGradVec e X).ofLp)).sum +
      (1 / 4 : ℝ) • (ccList.map (fun e ↦
        Matrix.vecMulVec (sysCCGradVec e X).ofLp (sysCCGradVec e X).ofLp)).sum := by
  rfl

lemma isHermitian_vecMulVec_real {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    (Matrix.vecMulVec w.ofLp w.ofLp).IsHermitian := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

lemma isHermitian_list_sum {d : ℕ} (l : List (Matrix (Fin d) (Fin d) ℝ))
    (hl : ∀ A ∈ l, A.IsHermitian) : l.sum.IsHermitian := by
  induction l with
  | nil => exact Matrix.isHermitian_zero
  | cons A l ih =>
    rw [List.sum_cons]
    exact (hl A List.mem_cons_self).add (ih fun B hb ↦ hl B (List.mem_cons_of_mem A hb))

theorem isHermitian_lcccMatrixM {N : ℕ}
    (lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ccList : List (Fin N × Fin N)) (X : EuclideanSpace ℝ (Fin (3 * N))) :
    (lcccMatrixM lcList ccList X).IsHermitian := by
  rw [lcccMatrixM_def]
  have h1 : (lcList.map (fun e ↦
      Matrix.vecMulVec (sysLCGradVec e X).ofLp (sysLCGradVec e X).ofLp)).sum.IsHermitian :=
    isHermitian_list_sum _ fun A hA ↦ by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hA; exact isHermitian_vecMulVec_real _
  have h2 : (ccList.map (fun e ↦
      Matrix.vecMulVec (sysCCGradVec e X).ofLp (sysCCGradVec e X).ofLp)).sum.IsHermitian :=
    isHermitian_list_sum _ fun A hA ↦ by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hA; exact isHermitian_vecMulVec_real _
  exact (h1.smul (IsSelfAdjoint.all (1 / 2 : ℝ))).add (h2.smul (IsSelfAdjoint.all (1 / 4 : ℝ)))

lemma toEuclideanLin_vecMulVec {d : ℕ} (a b v : EuclideanSpace ℝ (Fin d)) :
    (Matrix.vecMulVec a.ofLp b.ofLp).toEuclideanLin v = ⟪b, v⟫ • a := by
  ext i
  change ∑ j : Fin d, Matrix.vecMulVec a.ofLp b.ofLp i j * v j = ⟪b, v⟫ * a i
  simp_rw [Matrix.vecMulVec_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

lemma toEuclideanLin_list_sum {d : ℕ} (l : List (Matrix (Fin d) (Fin d) ℝ))
    (v : EuclideanSpace ℝ (Fin d)) :
    l.sum.toEuclideanLin v = (l.map (fun A ↦ A.toEuclideanLin v)).sum := by
  induction l with
  | nil => simp
  | cons A l ih => simp [ih]

theorem toEuclideanLin_lcccMatrixM {N : ℕ}
    (lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ccList : List (Fin N × Fin N)) (X v : EuclideanSpace ℝ (Fin (3 * N))) :
    (lcccMatrixM lcList ccList X).toEuclideanLin v =
      (1 / 2 : ℝ) • (lcList.map (fun e ↦ ⟪sysLCGradVec e X, v⟫ • sysLCGradVec e X)).sum +
      (1 / 4 : ℝ) • (ccList.map (fun e ↦ ⟪sysCCGradVec e X, v⟫ • sysCCGradVec e X)).sum := by
  rw [lcccMatrixM_def, map_add, map_smul, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, toEuclideanLin_list_sum, toEuclideanLin_list_sum,
    List.map_map, List.map_map]
  have h1 : (lcList.map ((fun A ↦ A.toEuclideanLin v) ∘ fun e ↦
      Matrix.vecMulVec (sysLCGradVec e X).ofLp (sysLCGradVec e X).ofLp)).sum =
      (lcList.map (fun e ↦ ⟪sysLCGradVec e X, v⟫ • sysLCGradVec e X)).sum := by
    congr 1; exact List.map_congr_left fun e _ ↦ toEuclideanLin_vecMulVec _ _ _
  have h2 : (ccList.map ((fun A ↦ A.toEuclideanLin v) ∘ fun e ↦
      Matrix.vecMulVec (sysCCGradVec e X).ofLp (sysCCGradVec e X).ofLp)).sum =
      (ccList.map (fun e ↦ ⟪sysCCGradVec e X, v⟫ • sysCCGradVec e X)).sum := by
    congr 1; exact List.map_congr_left fun e _ ↦ toEuclideanLin_vecMulVec _ _ _
  rw [h1, h2]

lemma inner_list_sum_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (l : List E) :
    ⟪v, l.sum⟫ = (l.map (fun u ↦ ⟪v, u⟫)).sum := by
  induction l with
  | nil => simp
  | cons u l ih => simp [inner_add_right, ih]

theorem inner_toEuclideanLin_lcccMatrixM {N : ℕ}
    (lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ccList : List (Fin N × Fin N)) (X v : EuclideanSpace ℝ (Fin (3 * N))) :
    ⟪v, (lcccMatrixM lcList ccList X).toEuclideanLin v⟫ =
      (1 / 2 : ℝ) * (lcList.map (fun e ↦ ⟪sysLCGradVec e X, v⟫ ^ 2)).sum +
      (1 / 4 : ℝ) * (ccList.map (fun e ↦ ⟪sysCCGradVec e X, v⟫ ^ 2)).sum := by
  rw [toEuclideanLin_lcccMatrixM, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, inner_list_sum_right, inner_list_sum_right,
    List.map_map, List.map_map]
  have h1 : (lcList.map ((fun u ↦ ⟪v, u⟫) ∘
      fun e ↦ ⟪sysLCGradVec e X, v⟫ • sysLCGradVec e X)).sum =
      (lcList.map (fun e ↦ ⟪sysLCGradVec e X, v⟫ ^ 2)).sum := by
    congr 1; refine List.map_congr_left fun e _ ↦ ?_
    simp [real_inner_smul_right, real_inner_comm, sq]
  have h2 : (ccList.map ((fun u ↦ ⟪v, u⟫) ∘
      fun e ↦ ⟪sysCCGradVec e X, v⟫ • sysCCGradVec e X)).sum =
      (ccList.map (fun e ↦ ⟪sysCCGradVec e X, v⟫ ^ 2)).sum := by
    congr 1; refine List.map_congr_left fun e _ ↦ ?_
    simp [real_inner_smul_right, real_inner_comm, sq]
  rw [h1, h2]

theorem posSemidef_lcccMatrixM {N : ℕ}
    (lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ccList : List (Fin N × Fin N)) (X : EuclideanSpace ℝ (Fin (3 * N))) :
    (lcccMatrixM lcList ccList X).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_lcccMatrixM lcList ccList X, fun x ↦ ?_⟩
  set v : EuclideanSpace ℝ (Fin (3 * N)) := WithLp.toLp 2 x
  have hquad : star x ⬝ᵥ ((lcccMatrixM lcList ccList X).mulVec x) =
      ⟪v, (lcccMatrixM lcList ccList X).toEuclideanLin v⟫ := by
    simp only [v, dotProduct, Matrix.mulVec, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, star_trivial]
    change ∑ i, x i * ∑ j, lcccMatrixM lcList ccList X i j * x j =
      ∑ i, (∑ j, lcccMatrixM lcList ccList X i j * x j) * x i
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hquad, inner_toEuclideanLin_lcccMatrixM]
  have h1 := list_sum_nonneg_of_sq lcList (fun e ↦ ⟪sysLCGradVec e X, v⟫)
  have h2 := list_sum_nonneg_of_sq ccList (fun e ↦ ⟪sysCCGradVec e X, v⟫)
  positivity

theorem posDef_lcccMatrixM_iff {N : ℕ}
    (lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (ccList : List (Fin N × Fin N)) (X : EuclideanSpace ℝ (Fin (3 * N))) :
    (lcccMatrixM lcList ccList X).PosDef ↔
      ∀ v : EuclideanSpace ℝ (Fin (3 * N)),
        (∀ e ∈ lcList, ⟪sysLCGradVec e X, v⟫ = 0) →
        (∀ e ∈ ccList, ⟪sysCCGradVec e X, v⟫ = 0) → v = 0 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hquad_fn : ∀ w : EuclideanSpace ℝ (Fin (3 * N)),
      star w.ofLp ⬝ᵥ ((lcccMatrixM lcList ccList X).mulVec w.ofLp) =
        ⟪w, (lcccMatrixM lcList ccList X).toEuclideanLin w⟫ := by
    intro w
    simp only [dotProduct, Matrix.mulVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      star_trivial]
    change ∑ i, w.ofLp i * ∑ j, lcccMatrixM lcList ccList X i j * w.ofLp j =
      ∑ i, (∑ j, lcccMatrixM lcList ccList X i j * w.ofLp j) * w.ofLp i
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  refine ⟨fun ⟨_, hpos⟩ v hlc hcc ↦ ?_, fun hker ↦ ⟨isHermitian_lcccMatrixM lcList ccList X, ?_⟩⟩
  · by_contra hv
    have hv' : v.ofLp ≠ 0 := fun h0 ↦ hv (WithLp.ofLp_injective 2 h0)
    have hlt := hpos hv'
    rw [hquad_fn v, inner_toEuclideanLin_lcccMatrixM,
      (list_sum_sq_eq_zero_iff lcList (fun e ↦ ⟪sysLCGradVec e X, v⟫)).mpr hlc,
      (list_sum_sq_eq_zero_iff ccList (fun e ↦ ⟪sysCCGradVec e X, v⟫)).mpr hcc] at hlt
    linarith
  · intro x hx
    set v : EuclideanSpace ℝ (Fin (3 * N)) := WithLp.toLp 2 x
    have hv : v ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
    have hlt := hquad_fn v
    change star x ⬝ᵥ ((lcccMatrixM lcList ccList X).mulVec x) =
      ⟪v, (lcccMatrixM lcList ccList X).toEuclideanLin v⟫ at hlt
    rw [hlt, inner_toEuclideanLin_lcccMatrixM]
    have h1 := list_sum_nonneg_of_sq lcList (fun e ↦ ⟪sysLCGradVec e X, v⟫)
    have h2 := list_sum_nonneg_of_sq ccList (fun e ↦ ⟪sysCCGradVec e X, v⟫)
    by_contra! hle
    have hz1 : (lcList.map (fun e ↦ ⟪sysLCGradVec e X, v⟫ ^ 2)).sum = 0 := by linarith
    have hz2 : (ccList.map (fun e ↦ ⟪sysCCGradVec e X, v⟫ ^ 2)).sum = 0 := by linarith
    exact hv (hker v ((list_sum_sq_eq_zero_iff lcList (fun e ↦ ⟪sysLCGradVec e X, v⟫)).mp hz1)
      ((list_sum_sq_eq_zero_iff ccList (fun e ↦ ⟪sysCCGradVec e X, v⟫)).mp hz2))

/-- Continuous linear rank-one operator sending `v` to `⟪b, v⟫ • a`. -/
noncomputable def rankOneCLM {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) b).smulRight a

theorem rankOneCLM_apply {d : ℕ} (a b v : EuclideanSpace ℝ (Fin d)) :
    rankOneCLM a b v = ⟪b, v⟫ • a := by
  simp [rankOneCLM, ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply]

private lemma hasFDerivAt_zero_err_smul_grad {d : ℕ}
    {err : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xstar : EuclideanSpace ℝ (Fin d)}
    (herr : HasGradientAt err (grad xstar) xstar) (herr0 : err xstar = 0)
    (hgrad_cont : ContinuousAt grad xstar) :
    HasFDerivAt (fun Y ↦ err Y • grad Y) (rankOneCLM (grad xstar) (grad xstar)) xstar := by
  have h1 : HasFDerivAt (fun Y ↦ (err Y - err xstar) • (grad Y - grad xstar))
      (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) xstar := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨C, hC_pos, hC⟩ := herr.hasFDerivAt.isBigO_sub.exists_pos
    have hδ : ∀ᶠ Y in nhds xstar, ‖grad Y - grad xstar‖ ≤ c / C := by
      have ht := (Metric.tendsto_nhds.mp hgrad_cont.tendsto) (c / C) (div_pos hc hC_pos)
      filter_upwards [ht] with Y hY
      rw [dist_eq_norm] at hY
      exact hY.le
    filter_upwards [hC.bound, hδ] with Y hY1 hY2
    simp only [sub_self, zero_smul, zero_apply, sub_zero]
    calc ‖(err Y - err xstar) • (grad Y - grad xstar)‖
      _ = ‖err Y - err xstar‖ * ‖grad Y - grad xstar‖ := norm_smul _ _
      _ ≤ (C * ‖Y - xstar‖) * (c / C) :=
          mul_le_mul hY1 hY2 (norm_nonneg _) (mul_nonneg hC_pos.le (norm_nonneg _))
      _ = c * ‖Y - xstar‖ := by field_simp [hC_pos.ne']
  have h2 : HasFDerivAt (fun Y ↦ err Y • grad xstar)
      (rankOneCLM (grad xstar) (grad xstar)) xstar :=
    herr.hasFDerivAt.smul_const (grad xstar)
  have hcomb := (h1.add h2).congr_fderiv (zero_add _)
  refine hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y ↦ ?_)
  simp [herr0, smul_sub]

private theorem continuousAt_sysLCGradVec {N : ℕ}
    {e : Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : (e.2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {X : EuclideanSpace ℝ (Fin (3 * N))} (hX : circleCenterProj N e.1 X ∉ e.2) :
    ContinuousAt (sysLCGradVec e) X := by
  have heq : sysLCGradVec e = fun Y ↦
      circleCenterEmbed N e.1 (-lineUnitNormal e.2 (circleCenterProj N e.1 Y)) +
        circleRadiusEmbed N e.1 1 :=
    funext fun Y ↦ sysLCGradVec_def e Y
  have hcont_u : ContinuousAt (fun Y ↦ lineUnitNormal e.2 (circleCenterProj N e.1 Y)) X :=
    (contDiffAt_lineUnitNormal hL hX).continuousAt.comp
      (circleCenterProj N e.1).continuous.continuousAt
  rw [heq]
  exact ((circleCenterEmbed N e.1).continuous.continuousAt.comp hcont_u.neg).add continuousAt_const

private theorem continuousAt_sysCCGradVec {N : ℕ} {e : Fin N × Fin N}
    {X : EuclideanSpace ℝ (Fin (3 * N))}
    (hX : circleCenterProj N e.1 X ≠ circleCenterProj N e.2 X) :
    ContinuousAt (sysCCGradVec e) X := by
  have hc1 : ContinuousAt (circleCenterProj N e.1) X :=
    (circleCenterProj N e.1).continuous.continuousAt
  have hc2 : ContinuousAt (circleCenterProj N e.2) X :=
    (circleCenterProj N e.2).continuous.continuousAt
  have hcont_u : ContinuousAt
      (fun Y ↦ ccUnitDir (circleCenterProj N e.1 Y) (circleCenterProj N e.2 Y)) X := by
    have hcomp : (fun Y ↦ ccUnitDir (circleCenterProj N e.1 Y) (circleCenterProj N e.2 Y)) =
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ccUnitDir p.1 p.2) ∘
          (fun Y ↦ (circleCenterProj N e.1 Y, circleCenterProj N e.2 Y)) := rfl
    rw [hcomp]
    exact ContinuousAt.comp
      (contDiffAt_ccUnitDir (p := (circleCenterProj N e.1 X, circleCenterProj N e.2 X))
        hX).continuousAt (hc1.prodMk hc2)
  have heq : sysCCGradVec e = fun Y ↦
      (circleCenterEmbed N e.1
          (-ccUnitDir (circleCenterProj N e.1 Y) (circleCenterProj N e.2 Y)) -
        circleRadiusEmbed N e.1 1) +
      (circleCenterEmbed N e.2
          (ccUnitDir (circleCenterProj N e.1 Y) (circleCenterProj N e.2 Y)) -
        circleRadiusEmbed N e.2 1) :=
    funext fun Y ↦ sysCCGradVec_def e Y
  rw [heq]
  exact (((circleCenterEmbed N e.1).continuous.continuousAt.comp hcont_u.neg).sub
    continuousAt_const).add
    (((circleCenterEmbed N e.2).continuous.continuousAt.comp hcont_u).sub continuousAt_const)

lemma hasFDerivAt_list_sum {E F α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : List α) (f : α → E → F) (f' : α → (E →L[ℝ] F)) (x : E)
    (hf : ∀ a ∈ l, HasFDerivAt (f a) (f' a) x) :
    HasFDerivAt (fun y ↦ (l.map (fun a ↦ f a y)).sum) (l.map f').sum x := by
  induction l with
  | nil => simpa using hasFDerivAt_const (0 : F) x
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf a List.mem_cons_self).add (ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb))

lemma list_sum_rankOneCLM_apply {d : ℕ} {α : Type*} (l : List α)
    (g : α → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    (l.map (fun a ↦ rankOneCLM (g a) (g a))).sum v =
      (l.map (fun a ↦ ⟪g a, v⟫ • g a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, add_apply, ih, rankOneCLM_apply]

theorem hasFDerivAt_lcccUpdate_of_zero_error {N : ℕ}
    {lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    {ccList : List (Fin N × Fin N)}
    (hLC_ne : ∀ e ∈ lcList, (e.2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {Xstar : EuclideanSpace ℝ (Fin (3 * N))} (hX_reg : Xstar ∈ lcccRegularSet lcList ccList)
    (hlc : ∀ e ∈ lcList, sysLCError e Xstar = 0)
    (hcc : ∀ e ∈ ccList, sysCCError e Xstar = 0) (q : ℝ) :
    HasFDerivAt (lcccUpdate lcList ccList q)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (3 * N))) -
        (1 - q) • (lcccMatrixM lcList ccList Xstar).toEuclideanLin.toContinuousLinearMap)
      Xstar := by
  rw [lcccUpdate_fun_eq]
  have h1 := hasFDerivAt_list_sum lcList (fun e Y ↦ sysLCError e Y • sysLCGradVec e Y)
    (fun e ↦ rankOneCLM (sysLCGradVec e Xstar) (sysLCGradVec e Xstar)) Xstar fun e he ↦
      hasFDerivAt_zero_err_smul_grad (hasGradientAt_sysLCError (hLC_ne e he) (hX_reg.1 e he))
        (hlc e he) (continuousAt_sysLCGradVec (hLC_ne e he) (hX_reg.1 e he))
  have h2 := hasFDerivAt_list_sum ccList (fun e Y ↦ sysCCError e Y • sysCCGradVec e Y)
    (fun e ↦ rankOneCLM (sysCCGradVec e Xstar) (sysCCGradVec e Xstar)) Xstar fun e he ↦
      hasFDerivAt_zero_err_smul_grad (hasGradientAt_sysCCError (hX_reg.2 e he))
        (hcc e he) (continuousAt_sysCCGradVec (hX_reg.2 e he))
  have htot := (hasFDerivAt_id Xstar).sub
    (((h1.const_smul (1 / 2 : ℝ)).add (h2.const_smul (1 / 4 : ℝ))).const_smul (1 - q))
  refine htot.congr_fderiv ?_
  ext v
  simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, add_apply,
    LinearMap.coe_toContinuousLinearMap', toEuclideanLin_lcccMatrixM,
    list_sum_rankOneCLM_apply]

/-- General `N`-circle local geometric convergence, local asymptotic stability, and isolated
fixed-point theorem for positive-definite LC–CC configurations. -/
theorem lccc_localGeometricConvergence_of_posDef {N : ℕ} [NeZero N]
    {lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    {ccList : List (Fin N × Fin N)}
    (hLC_ne : ∀ e ∈ lcList, (e.2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {Xstar : EuclideanSpace ℝ (Fin (3 * N))} (hX_reg : Xstar ∈ lcccRegularSet lcList ccList)
    (hlc : ∀ e ∈ lcList, sysLCError e Xstar = 0)
    (hcc : ∀ e ∈ ccList, sysCCError e Xstar = 0)
    (hPos : (lcccMatrixM lcList ccList Xstar).PosDef)
    {q : ℝ}
    (hq_low :
      1 - 2 / symmMaxEigenvalue (lcccMatrixM lcList ccList Xstar)
        (isHermitian_lcccMatrixM lcList ccList Xstar) < q)
    (hq_high : q < 1) :
    HasLocalGeometricConvergence (lcccUpdate lcList ccList q) Xstar ∧
      IsLocallyAsymptoticallyStableFixedPt (lcccUpdate lcList ccList q) Xstar ∧
      ∃ U : Set (EuclideanSpace ℝ (Fin (3 * N))),
        IsOpen U ∧ Xstar ∈ U ∧
        ∀ X ∈ U, Function.IsFixedPt (lcccUpdate lcList ccList q) X → X = Xstar := by
  have : NeZero (3 * N) := ⟨by have := NeZero.ne N; omega⟩
  have hfix : Function.IsFixedPt (lcccUpdate lcList ccList q) Xstar :=
    lcccUpdate_isFixedPt_of_zero_error hlc hcc q
  have hderiv := hasFDerivAt_lcccUpdate_of_zero_error hLC_ne hX_reg hlc hcc q
  have hnorm : ‖fderiv ℝ (lcccUpdate lcList ccList q) Xstar‖ < 1 := by
    rw [hderiv.fderiv]
    exact norm_id_sub_smul_toEuclideanLin_lt_one (lcccMatrixM lcList ccList Xstar)
      (isHermitian_lcccMatrixM lcList ccList Xstar) hPos hq_low hq_high
  have hmain := hasLocalGeometricConvergence_of_contDiffOn_norm_fderiv_lt_one hfix
    (isOpen_lcccRegularSet lcList ccList) hX_reg
    ((contDiffOn_lcccUpdate lcList ccList hLC_ne q).of_le (by simp)) hnorm
  exact ⟨hmain.1, hmain.1.isLocallyAsymptoticallyStableFixedPt, hmain.2⟩

/-- Sharpness of the lower contraction-parameter threshold for the general `N`-circle LC–CC
system. -/
theorem lccc_not_isLocallyAsymptoticallyStable_of_lt_threshold {N : ℕ} [NeZero N]
    {lcList : List (Fin N × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    {ccList : List (Fin N × Fin N)}
    (hLC_ne : ∀ e ∈ lcList, (e.2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {Xstar : EuclideanSpace ℝ (Fin (3 * N))} (hX_reg : Xstar ∈ lcccRegularSet lcList ccList)
    (hlc : ∀ e ∈ lcList, sysLCError e Xstar = 0)
    (hcc : ∀ e ∈ ccList, sysCCError e Xstar = 0)
    (hPos : (lcccMatrixM lcList ccList Xstar).PosDef)
    {q : ℝ}
    (hq :
      q < 1 - 2 / symmMaxEigenvalue (lcccMatrixM lcList ccList Xstar)
        (isHermitian_lcccMatrixM lcList ccList Xstar)) :
    ¬ IsLocallyAsymptoticallyStableFixedPt (lcccUpdate lcList ccList q) Xstar := by
  have : NeZero (3 * N) := ⟨by have := NeZero.ne N; omega⟩
  exact not_isLocallyAsymptoticallyStableFixedPt_of_lt_threshold
    (isHermitian_lcccMatrixM lcList ccList Xstar) hPos hq
    (lcccUpdate_isFixedPt_of_zero_error hlc hcc q)
    (hasFDerivAt_lcccUpdate_of_zero_error hLC_ne hX_reg hlc hcc q)

end Papers.arxiv_2608_25169
