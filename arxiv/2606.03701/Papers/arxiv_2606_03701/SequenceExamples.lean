module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Roy, "Polyhedral norms and smooth
   Hahn-Banach extension", arXiv:2606.03701, https://arxiv.org/abs/2606.03701, DOI:
   https://doi.org/10.1090/proc/17812. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.SequenceBall
public import PaperLib.Analysis.PolyhedralBanach.SmoothPoint
public import Papers.arxiv_2606_03701.MainTheorems

/-!
# Three-Dimensional Sequence-Space Examples for Smooth Hahn--Banach Extensions

Formalization of the three geometric cases in Example 4.2 of Saikat Roy,
*Polyhedral norms and smooth Hahn--Banach extension* (`arXiv:2606.03701`,
`Manuscript.tex`):

1. **Case (A)** (`X = ℓ₁³`, `Y = {(x, y, z) : z = 0}`): `ext(B_Y) ⊆ ext(B_X)`, so every smooth
   functional on `Y` admits a norm-preserving smooth Hahn--Banach extension to `X`.
2. **Case (B)** (`X = ℓ_∞³`, `Y = {(x, y, z) : z = 0}`): `ext(B_Y) ∩ ext(B_X) = ∅`, so no smooth
   functional on `Y` admits a norm-preserving smooth Hahn--Banach extension to `X`.
3. **Case (C)** (`X = ℓ₁³`, `Y = {(x, y, z) : y + z = 0}`): the intersection `ext(B_Y) ∩ ext(B_X)`
   is `{±(1, 0, 0)}`, so a smooth functional `f` on `Y` admits a norm-preserving smooth Hahn--Banach
   extension to `X` if and only if `A_f = {(1, 0, 0)}` or `A_f = {(-1, 0, 0)}` (witnessed by both
   an extendable and a non-extendable smooth functional on `Y`).

## Main declarations

- `Papers.arxiv_2606_03701.l1ThreeSubspaceZZero`,
  `l1ThreeSubspaceZZeroEquiv`, `extremePoints_closedBall_l1ThreeSubspaceZZero`,
  `extremePoints_l1ThreeSubspaceZZero_subset`,
  `example_l1Three_zZero_forall_smooth_extension`: Case (A).
- `Papers.arxiv_2606_03701.lInftyThreeSubspaceZZero`,
  `lInftyThreeSubspaceZZeroEquiv`, `extremePoints_closedBall_lInftyThreeSubspaceZZero`,
  `lInftyThreeSubspaceZZero_disjoint_extremePoints`,
  `example_lInftyThree_zZero_no_smooth_extension`: Case (B).
- `Papers.arxiv_2606_03701.l1ThreeSubspaceYAddZZero`,
  `l1ThreeSubspaceYAddZZeroEquiv`, `l1ThreeSubspaceYAddZZeroE0`,
  `l1ThreeSubspaceYAddZZeroHalf`, `extremePoints_closedBall_l1ThreeSubspaceYAddZZero`,
  `inter_extremePoints_l1ThreeSubspaceYAddZZero`,
  `example_l1Three_yAddZZero_smooth_extension_iff`,
  `example_l1Three_yAddZZero_witnesses`: Case (C).

## Source correspondence

- Specification file: `Manuscript.tex`
  (`arXiv:2606.03701`, Section 4, lines 358–557).
- Example 4.2 Case (A) (line 361): `l1ThreeSubspaceZZero`,
  `extremePoints_l1ThreeSubspaceZZero_subset`, `example_l1Three_zZero_forall_smooth_extension`.
- Example 4.2 Case (B) (line 367): `lInftyThreeSubspaceZZero`,
  `lInftyThreeSubspaceZZero_disjoint_extremePoints`,
  `example_lInftyThree_zZero_no_smooth_extension`.
- Example 4.2 Case (C) (lines 552–556): `l1ThreeSubspaceYAddZZero`,
  `extremePoints_closedBall_l1ThreeSubspaceYAddZZero`,
  `inter_extremePoints_l1ThreeSubspaceYAddZZero`,
  `example_l1Three_yAddZZero_smooth_extension_iff`, `example_l1Three_yAddZZero_witnesses`.
-/

public section

open Metric Set

namespace Papers.arxiv_2606_03701

/-! ### Case (A): `X = ℓ₁³` and `Y = {(x, y, z) : z = 0}` -/

/-- The subspace `Y = {(x, y, z) ∈ ℓ₁³ | z = 0}` inside `PiLp 1 (fun _ : Fin 3 ↦ ℝ)`. -/
@[expose] def l1ThreeSubspaceZZero : Submodule ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) where
  carrier := {v | v 2 = 0}
  zero_mem' := rfl
  add_mem' {u v} hu hv := by
    change u 2 = 0 at hu; change v 2 = 0 at hv
    change (u + v) 2 = 0; rw [PiLp.add_apply, hu, hv, add_zero]
  smul_mem' c {v} hv := by
    change v 2 = 0 at hv
    change (c • v) 2 = 0; rw [PiLp.smul_apply, smul_eq_mul, hv, mul_zero]

@[simp]
theorem mem_l1ThreeSubspaceZZero_iff {v : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    v ∈ l1ThreeSubspaceZZero ↔ v 2 = 0 :=
  Iff.rfl

/-- `l1ThreeSubspaceZZero` is nontrivial (`≠ ⊥`). -/
theorem l1ThreeSubspaceZZero_ne_bot : l1ThreeSubspaceZZero ≠ ⊥ := by
  intro h
  have hmem : PiLp.basisFun 1 ℝ (Fin 3) 0 ∈ l1ThreeSubspaceZZero := by
    simp [PiLp.basisFun_apply]
  rw [h, Submodule.mem_bot] at hmem
  have h0 := congrArg (fun v : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ v 0) hmem
  simp [PiLp.basisFun_apply] at h0

/-- Linear isometric equivalence between `l1ThreeSubspaceZZero` and `ℓ₁²`. -/
@[expose] noncomputable def l1ThreeSubspaceZZeroEquiv :
    l1ThreeSubspaceZZero ≃ₗᵢ[ℝ] PiLp 1 (fun _ : Fin 2 ↦ ℝ) where
  toFun v := WithLp.toLp 1 ![v.1 0, v.1 1]
  invFun w := ⟨WithLp.toLp 1 ![w 0, w 1, 0], rfl⟩
  map_add' u v := by ext i; fin_cases i <;> rfl
  map_smul' c u := by ext i; fin_cases i <;> rfl
  left_inv v := by
    apply Subtype.ext; ext i
    fin_cases i
    · rfl
    · rfl
    · exact v.2.symm
  right_inv w := by ext i; fin_cases i <;> rfl
  norm_map' v := by
    have hv2 : v.1 2 = 0 := v.2
    change ‖WithLp.toLp 1 ![v.1 0, v.1 1]‖ = ‖v.1‖
    rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, Fin.sum_univ_two, Fin.sum_univ_three]
    simp [hv2]

@[simp]
theorem l1ThreeSubspaceZZeroEquiv_apply (v : l1ThreeSubspaceZZero) :
    l1ThreeSubspaceZZeroEquiv v = WithLp.toLp 1 ![v.1 0, v.1 1] :=
  rfl

@[simp]
theorem coe_l1ThreeSubspaceZZeroEquiv_symm_apply (w : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    (l1ThreeSubspaceZZeroEquiv.symm w : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) =
      WithLp.toLp 1 ![w 0, w 1, 0] :=
  rfl

/-- The extreme points of the closed unit ball of `l1ThreeSubspaceZZero` are `{±e₀, ±e₁}`. -/
theorem extremePoints_closedBall_l1ThreeSubspaceZZero :
    (Metric.closedBall (0 : l1ThreeSubspaceZZero) 1).extremePoints ℝ =
      {⟨PiLp.basisFun 1 ℝ (Fin 3) 0, by simp [PiLp.basisFun_apply]⟩,
       -⟨PiLp.basisFun 1 ℝ (Fin 3) 0, by simp [PiLp.basisFun_apply]⟩,
       ⟨PiLp.basisFun 1 ℝ (Fin 3) 1, by simp [PiLp.basisFun_apply]⟩,
       -⟨PiLp.basisFun 1 ℝ (Fin 3) 1, by simp [PiLp.basisFun_apply]⟩} := by
  let e := l1ThreeSubspaceZZeroEquiv
  have he_symm (w : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
      (e.symm w : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) = WithLp.toLp 1 ![w 0, w 1, 0] := rfl
  have he_apply (u : l1ThreeSubspaceZZero) :
      e u = WithLp.toLp 1 ![u.1 0, u.1 1] := rfl
  have hball : e '' Metric.closedBall (0 : l1ThreeSubspaceZZero) 1 =
      Metric.closedBall (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) 1 := by
    ext w
    exact ⟨by rintro ⟨v, hv, rfl⟩; simpa [e.norm_map] using hv,
      fun hw ↦ ⟨e.symm w, by simpa [e.symm.norm_map] using hw, e.apply_symm_apply w⟩⟩
  have himg : e '' (Metric.closedBall (0 : l1ThreeSubspaceZZero) 1).extremePoints ℝ =
      (Metric.closedBall (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) 1).extremePoints ℝ := by
    simpa [hball] using image_extremePoints e.toLinearEquiv
      (Metric.closedBall (0 : l1ThreeSubspaceZZero) 1)
  ext v
  have hmem : v ∈ (Metric.closedBall (0 : l1ThreeSubspaceZZero) 1).extremePoints ℝ ↔
      e v ∈ (Metric.closedBall (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) 1).extremePoints ℝ := by
    rw [← himg]
    exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, by rintro ⟨w, hw, hwe⟩; rwa [← e.injective hwe]⟩
  rw [hmem, NormedSpace.mem_extremePoints_closedBall_piLp_one_iff_exists_basisFun]
  constructor
  · rintro ⟨i, c, hc, heq⟩
    rw [Real.norm_eq_abs, abs_eq zero_le_one] at hc
    have hveq : v = e.symm (c • PiLp.basisFun 1 ℝ (Fin 2) i) :=
      e.injective (heq.trans (e.apply_symm_apply _).symm)
    rw [hveq]
    fin_cases i <;> rcases hc with rfl | rfl
    · left; apply Subtype.ext; ext j; rw [he_symm]; fin_cases j <;> simp [PiLp.basisFun_apply]
    · right; left; apply Subtype.ext; ext j; rw [he_symm]; fin_cases j <;>
        simp [PiLp.basisFun_apply]
    · right; right; left; apply Subtype.ext; ext j; rw [he_symm]; fin_cases j <;>
        simp [PiLp.basisFun_apply]
    · right; right; right; apply Subtype.ext; ext j; rw [he_symm]; fin_cases j <;>
        simp [PiLp.basisFun_apply]
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨0, 1, by simp, ?_⟩; ext j; rw [he_apply]; fin_cases j <;> simp [PiLp.basisFun_apply]
    · refine ⟨0, -1, by simp, ?_⟩; ext j; rw [he_apply]; fin_cases j <;> simp [PiLp.basisFun_apply]
    · refine ⟨1, 1, by simp, ?_⟩; ext j; rw [he_apply]; fin_cases j <;> simp [PiLp.basisFun_apply]
    · refine ⟨1, -1, by simp, ?_⟩; ext j; rw [he_apply]; fin_cases j <;> simp [PiLp.basisFun_apply]

/-- Every extreme point of `B_Y` for `Y = {(x, y, z) ∈ ℓ₁³ | z = 0}` is an extreme point of
`B_{ℓ₁³}`. -/
theorem extremePoints_l1ThreeSubspaceZZero_subset :
    Subtype.val '' (Metric.closedBall (0 : l1ThreeSubspaceZZero) 1).extremePoints ℝ ⊆
      (Metric.closedBall (0 : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) 1).extremePoints ℝ := by
  rintro _ ⟨v, hv, rfl⟩
  rw [extremePoints_closedBall_l1ThreeSubspaceZZero] at hv
  rw [NormedSpace.mem_extremePoints_closedBall_piLp_one_iff_exists_basisFun]
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨0, 1, by simp, by simp⟩
  · exact ⟨0, -1, by simp, by simp⟩
  · exact ⟨1, 1, by simp, by simp⟩
  · exact ⟨1, -1, by simp, by simp⟩

/-- In `X = ℓ₁³` and `Y = {(x, y, z) | z = 0}`, `ext(B_Y) ⊆ ext(B_X)`, so every smooth functional
on `Y` admits a norm-preserving smooth Hahn--Banach extension to `X`. -/
theorem example_l1Three_zZero_forall_smooth_extension :
    NormedSpace.IsPolyhedral (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) ∧
      Subtype.val '' (Metric.closedBall (0 : l1ThreeSubspaceZZero) 1).extremePoints ℝ ⊆
        (Metric.closedBall (0 : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) 1).extremePoints ℝ ∧
      ∀ f ∈ NormedSpace.smoothPoints (StrongDual ℝ l1ThreeSubspaceZZero),
        ∃ g ∈ NormedSpace.smoothPoints (StrongDual ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ))),
          g.comp l1ThreeSubspaceZZero.subtypeL = f ∧ ‖g‖ = ‖f‖ := by
  refine ⟨NormedSpace.isPolyhedral_piLp_one_real, extremePoints_l1ThreeSubspaceZZero_subset, ?_⟩
  exact (forall_smooth_exists_extension_iff_extremePoints_subset
    NormedSpace.isPolyhedral_piLp_one_real l1ThreeSubspaceZZero_ne_bot).mpr
    extremePoints_l1ThreeSubspaceZZero_subset

/-! ### Case (B): `X = ℓ_∞³` and `Y = {(x, y, z) : z = 0}` -/

/-- The subspace `Y = {(x, y, z) ∈ ℓ_∞³ | z = 0}` inside `Fin 3 → ℝ`. -/
@[expose] def lInftyThreeSubspaceZZero : Submodule ℝ (Fin 3 → ℝ) where
  carrier := {v | v 2 = 0}
  zero_mem' := rfl
  add_mem' {u v} hu hv := by
    change u 2 = 0 at hu; change v 2 = 0 at hv
    change (u + v) 2 = 0; rw [Pi.add_apply, hu, hv, add_zero]
  smul_mem' c {v} hv := by
    change v 2 = 0 at hv
    change (c • v) 2 = 0; rw [Pi.smul_apply, smul_eq_mul, hv, mul_zero]

@[simp]
theorem mem_lInftyThreeSubspaceZZero_iff {v : Fin 3 → ℝ} :
    v ∈ lInftyThreeSubspaceZZero ↔ v 2 = 0 :=
  Iff.rfl

/-- `lInftyThreeSubspaceZZero` is nontrivial (`≠ ⊥`). -/
theorem lInftyThreeSubspaceZZero_ne_bot : lInftyThreeSubspaceZZero ≠ ⊥ := by
  intro h
  have hmem : (![1, 0, 0] : Fin 3 → ℝ) ∈ lInftyThreeSubspaceZZero := rfl
  rw [h, Submodule.mem_bot] at hmem
  have h0 := congrFun hmem 0
  norm_num at h0

/-- Linear isometric equivalence between `lInftyThreeSubspaceZZero` and `(Fin 2 → ℝ, ‖·‖_∞)`. -/
@[expose] noncomputable def lInftyThreeSubspaceZZeroEquiv :
    lInftyThreeSubspaceZZero ≃ₗᵢ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![v.1 0, v.1 1]
  invFun w := ⟨![w 0, w 1, 0], rfl⟩
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv v := by
    apply Subtype.ext; ext i
    fin_cases i
    · rfl
    · rfl
    · exact v.2.symm
  right_inv _ := by ext i; fin_cases i <;> rfl
  norm_map' v := by
    have hv2 : v.1 2 = 0 := v.2
    change ‖(![v.1 0, v.1 1] : Fin 2 → ℝ)‖ = ‖v.1‖
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i; fin_cases i
      · exact norm_le_pi_norm v.1 0
      · exact norm_le_pi_norm v.1 1
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i; fin_cases i
      · exact norm_le_pi_norm (![v.1 0, v.1 1] : Fin 2 → ℝ) 0
      · exact norm_le_pi_norm (![v.1 0, v.1 1] : Fin 2 → ℝ) 1
      · simp [hv2]

@[simp]
theorem lInftyThreeSubspaceZZeroEquiv_apply (v : lInftyThreeSubspaceZZero) :
    lInftyThreeSubspaceZZeroEquiv v = ![v.1 0, v.1 1] :=
  rfl

@[simp]
theorem coe_lInftyThreeSubspaceZZeroEquiv_symm_apply (w : Fin 2 → ℝ) :
    (lInftyThreeSubspaceZZeroEquiv.symm w : Fin 3 → ℝ) = ![w 0, w 1, 0] :=
  rfl

/-- The extreme points of the closed unit ball of `lInftyThreeSubspaceZZero` are
`{(±1, ±1, 0)}`. -/
theorem extremePoints_closedBall_lInftyThreeSubspaceZZero :
    (Metric.closedBall (0 : lInftyThreeSubspaceZZero) 1).extremePoints ℝ =
      {⟨![1, 1, 0], rfl⟩, ⟨![1, -1, 0], rfl⟩, ⟨![-1, 1, 0], rfl⟩, ⟨![-1, -1, 0], rfl⟩} := by
  let e := lInftyThreeSubspaceZZeroEquiv
  have he0 : ∀ u : lInftyThreeSubspaceZZero, e u 0 = u.1 0 := fun _ ↦ rfl
  have he1 : ∀ u : lInftyThreeSubspaceZZero, e u 1 = u.1 1 := fun _ ↦ rfl
  have hball : e '' Metric.closedBall (0 : lInftyThreeSubspaceZZero) 1 =
      Metric.closedBall (0 : Fin 2 → ℝ) 1 := by
    ext w
    exact ⟨by rintro ⟨v, hv, rfl⟩; simpa [e.norm_map] using hv,
      fun hw ↦ ⟨e.symm w, by simpa [e.symm.norm_map] using hw, e.apply_symm_apply w⟩⟩
  have himg : e '' (Metric.closedBall (0 : lInftyThreeSubspaceZZero) 1).extremePoints ℝ =
      (Metric.closedBall (0 : Fin 2 → ℝ) 1).extremePoints ℝ := by
    simpa [hball] using image_extremePoints e.toLinearEquiv
      (Metric.closedBall (0 : lInftyThreeSubspaceZZero) 1)
  ext v
  have hmem : v ∈ (Metric.closedBall (0 : lInftyThreeSubspaceZZero) 1).extremePoints ℝ ↔
      e v ∈ (Metric.closedBall (0 : Fin 2 → ℝ) 1).extremePoints ℝ := by
    rw [← himg]
    exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, by rintro ⟨w, hw, hwe⟩; rwa [← e.injective hwe]⟩
  rw [hmem, NormedSpace.mem_extremePoints_closedBall_pi_iff]
  simp only [Fin.forall_fin_two, Real.norm_eq_abs, abs_eq zero_le_one, mem_insert_iff,
    mem_singleton_iff, Subtype.ext_iff]
  have hv2 : v.1 2 = 0 := v.2
  constructor
  · rintro ⟨(h0 | h0), (h1 | h1)⟩ <;> rw [he0] at h0 <;> rw [he1] at h1
    · left; ext i; fin_cases i <;> simp [h0, h1, hv2]
    · right; left; ext i; fin_cases i <;> simp [h0, h1, hv2]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1, hv2]
    · right; right; right; ext i; fin_cases i <;> simp [h0, h1, hv2]
  · rintro (h | h | h | h) <;>
      · have h0 := congrFun h 0; have h1 := congrFun h 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        rw [he0, he1]; simp [h0, h1]

/-- No extreme point of `B_Y` for `Y = {(x, y, z) ∈ ℓ_∞³ | z = 0}` is an extreme point of
`B_{ℓ_∞³}`. -/
theorem lInftyThreeSubspaceZZero_disjoint_extremePoints :
    Disjoint
      (Subtype.val '' (Metric.closedBall (0 : lInftyThreeSubspaceZZero) 1).extremePoints ℝ)
      ((Metric.closedBall (0 : Fin 3 → ℝ) 1).extremePoints ℝ) := by
  rw [Set.disjoint_left]
  rintro _ ⟨v, -, rfl⟩ hvX
  have h2 : |(v : Fin 3 → ℝ) 2| = 1 := by
    simpa [Real.norm_eq_abs] using NormedSpace.mem_extremePoints_closedBall_pi_iff.mp hvX 2
  have hv2 : (v : Fin 3 → ℝ) 2 = 0 := v.2
  rw [hv2, abs_zero] at h2
  norm_num at h2

/-- In `X = ℓ_∞³` and `Y = {(x, y, z) | z = 0}`, `ext(B_Y)` and `ext(B_X)` are disjoint, smooth
functionals exist on `Y`, and no smooth functional on `Y` admits a norm-preserving smooth
Hahn--Banach extension to `X`. -/
theorem example_lInftyThree_zZero_no_smooth_extension :
    NormedSpace.IsPolyhedral (Fin 3 → ℝ) ∧
      Disjoint
        (Subtype.val '' (Metric.closedBall (0 : lInftyThreeSubspaceZZero) 1).extremePoints ℝ)
        ((Metric.closedBall (0 : Fin 3 → ℝ) 1).extremePoints ℝ) ∧
      (∃ f : StrongDual ℝ lInftyThreeSubspaceZZero,
        f ∈ NormedSpace.smoothPoints (StrongDual ℝ lInftyThreeSubspaceZZero)) ∧
      ∀ f ∈ NormedSpace.smoothPoints (StrongDual ℝ lInftyThreeSubspaceZZero),
        ¬ ∃ g ∈ NormedSpace.smoothPoints (StrongDual ℝ (Fin 3 → ℝ)),
          g.comp lInftyThreeSubspaceZZero.subtypeL = f ∧ ‖g‖ = ‖f‖ := by
  refine ⟨NormedSpace.isPolyhedral_pi_real, lInftyThreeSubspaceZZero_disjoint_extremePoints, ?_, ?_⟩
  · let f : StrongDual ℝ lInftyThreeSubspaceZZero :=
      LinearMap.mkContinuous
        ({ toFun := fun v ↦ (v.1 0 + v.1 1) / 2
           map_add' := fun u v ↦ by
             change ((u.1 0 + v.1 0) + (u.1 1 + v.1 1)) / 2 = _; ring
           map_smul' := fun c v ↦ by
             change (c * v.1 0 + c * v.1 1) / 2 = c * ((v.1 0 + v.1 1) / 2); ring } :
          lInftyThreeSubspaceZZero →ₗ[ℝ] ℝ)
        1 fun v ↦ by
          rw [one_mul, Real.norm_eq_abs]
          change |(v.1 0 + v.1 1) / 2| ≤ ‖v‖
          rw [abs_div, abs_two]
          have h0 : |v.1 0| ≤ ‖v‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm v.1 0
          have h1 : |v.1 1| ≤ ‖v‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm v.1 1
          linarith [abs_add_le (v.1 0) (v.1 1)]
    let x₀ : lInftyThreeSubspaceZZero := ⟨![1, 1, 0], rfl⟩
    have hx₀_norm : ‖x₀‖ = 1 := le_antisymm
      (by change ‖(![1, 1, 0] : Fin 3 → ℝ)‖ ≤ 1
          rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro i; fin_cases i <;> norm_num)
      (by have h := norm_le_pi_norm (x₀ : Fin 3 → ℝ) 0
          simpa [x₀] using h)
    have hfn : ‖f‖ = 1 := le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) <| by
      have hop := f.le_opNorm x₀
      have hfx : f x₀ = 1 := by
        change ((1 : ℝ) + 1) / 2 = 1; norm_num
      rwa [hfx, hx₀_norm, mul_one, Real.norm_eq_abs, abs_one] at hop
    refine ⟨f, NormedSpace.mem_smoothPoints_strongDual_iff.mpr
      ⟨hfn, x₀, mem_sphere_zero_iff_norm.mpr hx₀_norm, ?_⟩⟩
    ext v
    rw [StrongDual.mem_absNormAttainmentSet_iff, hfn, mem_singleton_iff]
    refine ⟨fun ⟨hvn, hfv⟩ ↦ ?_, fun h ↦ h ▸ ⟨hx₀_norm, by
        change ((1 : ℝ) + 1) / 2 = 1; norm_num⟩⟩
    have hv1 : ‖v.1‖ = 1 := hvn
    have h0_le : v.1 0 ≤ 1 := (le_abs_self _).trans <| by
      simpa [Real.norm_eq_abs, hv1] using norm_le_pi_norm v.1 0
    have h1_le : v.1 1 ≤ 1 := (le_abs_self _).trans <| by
      simpa [Real.norm_eq_abs, hv1] using norm_le_pi_norm v.1 1
    have hsum : (v.1 0 + v.1 1) / 2 = 1 := hfv
    apply Subtype.ext; ext i
    fin_cases i
    · change v.1 0 = 1; linarith
    · change v.1 1 = 1; linarith
    · exact v.2
  · intro f hf hex
    obtain ⟨y₀, -, hy₀Y, hy₀X⟩ :=
      (exists_smooth_hahnBanach_extension_iff NormedSpace.isPolyhedral_pi_real
        lInftyThreeSubspaceZZero hf).mp hex
    exact (Set.disjoint_left.mp lInftyThreeSubspaceZZero_disjoint_extremePoints)
      ⟨y₀, hy₀Y, rfl⟩ hy₀X

/-! ### Case (C): `X = ℓ₁³` and `Y = {(x, y, z) : y + z = 0}` -/

/-- The subspace `Y = {(x, y, z) ∈ ℓ₁³ | y + z = 0}` inside `PiLp 1 (fun _ : Fin 3 ↦ ℝ)`. -/
@[expose] def l1ThreeSubspaceYAddZZero : Submodule ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) where
  carrier := {v | v 1 + v 2 = 0}
  zero_mem' := by change (0 : ℝ) + 0 = 0; norm_num
  add_mem' {u v} hu hv := by
    change u 1 + u 2 = 0 at hu; change v 1 + v 2 = 0 at hv
    change (u 1 + v 1) + (u 2 + v 2) = 0; linarith
  smul_mem' c {v} hv := by
    change v 1 + v 2 = 0 at hv
    change c * v 1 + c * v 2 = 0; linear_combination c * hv

@[simp]
theorem mem_l1ThreeSubspaceYAddZZero_iff {v : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} :
    v ∈ l1ThreeSubspaceYAddZZero ↔ v 1 + v 2 = 0 :=
  Iff.rfl

/-- `l1ThreeSubspaceYAddZZero` is nontrivial (`≠ ⊥`). -/
theorem l1ThreeSubspaceYAddZZero_ne_bot : l1ThreeSubspaceYAddZZero ≠ ⊥ := by
  intro h
  have hmem : PiLp.basisFun 1 ℝ (Fin 3) 0 ∈ l1ThreeSubspaceYAddZZero := by
    simp [PiLp.basisFun_apply]
  rw [h, Submodule.mem_bot] at hmem
  have h0 := congrArg (fun v : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ v 0) hmem
  simp [PiLp.basisFun_apply] at h0

/-- Linear isometric equivalence between `l1ThreeSubspaceYAddZZero` and `ℓ₁²` sending
`(x, y, -y)` to `(x, 2y)`. -/
@[expose] noncomputable def l1ThreeSubspaceYAddZZeroEquiv :
    l1ThreeSubspaceYAddZZero ≃ₗᵢ[ℝ] PiLp 1 (fun _ : Fin 2 ↦ ℝ) where
  toFun v := WithLp.toLp 1 ![v.1 0, 2 * v.1 1]
  invFun w := ⟨WithLp.toLp 1 ![w 0, w 1 / 2, -(w 1 / 2)], by simp⟩
  map_add' u v := by
    ext i; fin_cases i
    · rfl
    · change 2 * (u.1 1 + v.1 1) = 2 * u.1 1 + 2 * v.1 1; ring
  map_smul' c u := by
    ext i; fin_cases i
    · rfl
    · change 2 * (c * u.1 1) = c * (2 * u.1 1); ring
  left_inv v := by
    have hv : v.1 1 + v.1 2 = 0 := v.2
    apply Subtype.ext; ext i
    fin_cases i
    · rfl
    · simp
    · simp; linarith
  right_inv w := by
    ext i; fin_cases i
    · rfl
    · simp; ring
  norm_map' v := by
    have hv : v.1 2 = -v.1 1 := eq_neg_of_add_eq_zero_right v.2
    change ‖WithLp.toLp 1 ![v.1 0, 2 * v.1 1]‖ = ‖v.1‖
    rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, Fin.sum_univ_two, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, hv, abs_neg, abs_mul,
      abs_two]
    ring

@[simp]
theorem l1ThreeSubspaceYAddZZeroEquiv_apply (v : l1ThreeSubspaceYAddZZero) :
    l1ThreeSubspaceYAddZZeroEquiv v = WithLp.toLp 1 ![v.1 0, 2 * v.1 1] :=
  rfl

@[simp]
theorem coe_l1ThreeSubspaceYAddZZeroEquiv_symm_apply (w : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
    (l1ThreeSubspaceYAddZZeroEquiv.symm w : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) =
      WithLp.toLp 1 ![w 0, w 1 / 2, -(w 1 / 2)] :=
  rfl

/-- The unit extreme vector `(1, 0, 0)` in `l1ThreeSubspaceYAddZZero`. -/
@[expose] noncomputable def l1ThreeSubspaceYAddZZeroE0 : l1ThreeSubspaceYAddZZero :=
  ⟨PiLp.basisFun 1 ℝ (Fin 3) 0, by simp [PiLp.basisFun_apply]⟩

/-- The unit extreme vector `(0, 1/2, -1/2)` in `l1ThreeSubspaceYAddZZero`. -/
@[expose] noncomputable def l1ThreeSubspaceYAddZZeroHalf : l1ThreeSubspaceYAddZZero :=
  ⟨WithLp.toLp 1 ![0, 1 / 2, -(1 / 2)], by simp⟩

/-- The extreme points of the closed unit ball of `l1ThreeSubspaceYAddZZero` are
`{±(1, 0, 0), ±(0, 1/2, -1/2)}`. -/
theorem extremePoints_closedBall_l1ThreeSubspaceYAddZZero :
    (Metric.closedBall (0 : l1ThreeSubspaceYAddZZero) 1).extremePoints ℝ =
      {l1ThreeSubspaceYAddZZeroE0, -l1ThreeSubspaceYAddZZeroE0,
       l1ThreeSubspaceYAddZZeroHalf, -l1ThreeSubspaceYAddZZeroHalf} := by
  let e := l1ThreeSubspaceYAddZZeroEquiv
  have he_symm (w : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :
      (e.symm w : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) =
        WithLp.toLp 1 ![w 0, w 1 / 2, -(w 1 / 2)] := rfl
  have he_apply (u : l1ThreeSubspaceYAddZZero) :
      e u = WithLp.toLp 1 ![u.1 0, 2 * u.1 1] := rfl
  have hball : e '' Metric.closedBall (0 : l1ThreeSubspaceYAddZZero) 1 =
      Metric.closedBall (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) 1 := by
    ext w
    exact ⟨by rintro ⟨v, hv, rfl⟩; simpa [e.norm_map] using hv,
      fun hw ↦ ⟨e.symm w, by simpa [e.symm.norm_map] using hw, e.apply_symm_apply w⟩⟩
  have himg : e '' (Metric.closedBall (0 : l1ThreeSubspaceYAddZZero) 1).extremePoints ℝ =
      (Metric.closedBall (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) 1).extremePoints ℝ := by
    simpa [hball] using image_extremePoints e.toLinearEquiv
      (Metric.closedBall (0 : l1ThreeSubspaceYAddZZero) 1)
  ext v
  have hmem : v ∈ (Metric.closedBall (0 : l1ThreeSubspaceYAddZZero) 1).extremePoints ℝ ↔
      e v ∈ (Metric.closedBall (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) 1).extremePoints ℝ := by
    rw [← himg]
    exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, by rintro ⟨w, hw, hwe⟩; rwa [← e.injective hwe]⟩
  rw [hmem, NormedSpace.mem_extremePoints_closedBall_piLp_one_iff_exists_basisFun]
  constructor
  · rintro ⟨i, c, hc, heq⟩
    rw [Real.norm_eq_abs, abs_eq zero_le_one] at hc
    have hveq : v = e.symm (c • PiLp.basisFun 1 ℝ (Fin 2) i) :=
      e.injective (heq.trans (e.apply_symm_apply _).symm)
    rw [hveq]
    fin_cases i <;> rcases hc with rfl | rfl
    · left; apply Subtype.ext; ext j; rw [he_symm]; fin_cases j <;>
        norm_num [l1ThreeSubspaceYAddZZeroE0, PiLp.basisFun_apply]
    · right; left; apply Subtype.ext; ext j; rw [he_symm]; fin_cases j <;>
        norm_num [l1ThreeSubspaceYAddZZeroE0, PiLp.basisFun_apply]
    · right; right; left; apply Subtype.ext; ext j; rw [he_symm]; fin_cases j <;>
        norm_num [l1ThreeSubspaceYAddZZeroHalf, PiLp.basisFun_apply]
    · right; right; right; apply Subtype.ext; ext j; rw [he_symm]; fin_cases j <;>
        norm_num [l1ThreeSubspaceYAddZZeroHalf, PiLp.basisFun_apply]
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨0, 1, by simp, ?_⟩; ext j; rw [he_apply]; fin_cases j <;>
        norm_num [l1ThreeSubspaceYAddZZeroE0, PiLp.basisFun_apply]
    · refine ⟨0, -1, by simp, ?_⟩; ext j; rw [he_apply]; fin_cases j <;>
        norm_num [l1ThreeSubspaceYAddZZeroE0, PiLp.basisFun_apply]
    · refine ⟨1, 1, by simp, ?_⟩; ext j; rw [he_apply]; fin_cases j <;>
        norm_num [l1ThreeSubspaceYAddZZeroHalf, PiLp.basisFun_apply]
    · refine ⟨1, -1, by simp, ?_⟩; ext j; rw [he_apply]; fin_cases j <;>
        norm_num [l1ThreeSubspaceYAddZZeroHalf, PiLp.basisFun_apply]

/-- `(1, 0, 0)` and `(-1, 0, 0)` are the unique extreme points of `B_Y` (for
`Y = {(x, y, z) ∈ ℓ₁³ | y + z = 0}`) that are also extreme points of `B_{ℓ₁³}`. -/
theorem inter_extremePoints_l1ThreeSubspaceYAddZZero :
    (Subtype.val '' (Metric.closedBall (0 : l1ThreeSubspaceYAddZZero) 1).extremePoints ℝ) ∩
        (Metric.closedBall (0 : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) 1).extremePoints ℝ =
      {(l1ThreeSubspaceYAddZZeroE0 : PiLp 1 (fun _ : Fin 3 ↦ ℝ)),
       -(l1ThreeSubspaceYAddZZeroE0 : PiLp 1 (fun _ : Fin 3 ↦ ℝ))} := by
  ext x
  simp only [mem_inter_iff, mem_image, extremePoints_closedBall_l1ThreeSubspaceYAddZZero,
    mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨v, (rfl | rfl | rfl | rfl), rfl⟩, hxX⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      obtain ⟨i₀, hi₀, _⟩ := NormedSpace.mem_extremePoints_closedBall_piLp_one_iff.mp hxX
      fin_cases i₀ <;> norm_num [l1ThreeSubspaceYAddZZeroHalf] at hi₀
    · exfalso
      obtain ⟨i₀, hi₀, _⟩ := NormedSpace.mem_extremePoints_closedBall_piLp_one_iff.mp hxX
      fin_cases i₀ <;> norm_num [l1ThreeSubspaceYAddZZeroHalf] at hi₀
  · rintro (rfl | rfl)
    · refine ⟨⟨l1ThreeSubspaceYAddZZeroE0, Or.inl rfl, rfl⟩, ?_⟩
      exact NormedSpace.mem_extremePoints_closedBall_piLp_one_iff_exists_basisFun.mpr
        ⟨0, 1, by simp, by simp [l1ThreeSubspaceYAddZZeroE0]⟩
    · refine ⟨⟨-l1ThreeSubspaceYAddZZeroE0, Or.inr (Or.inl rfl), rfl⟩, ?_⟩
      exact NormedSpace.mem_extremePoints_closedBall_piLp_one_iff_exists_basisFun.mpr
        ⟨0, -1, by simp, by simp [l1ThreeSubspaceYAddZZeroE0]⟩

/-- For `X = ℓ₁³` and `Y = {(x, y, z) | y + z = 0}`, a smooth linear functional `f` on `Y` admits
a norm-preserving smooth Hahn--Banach extension to `X` if and only if `A_f = {(1, 0, 0)}` or
`A_f = {(-1, 0, 0)}`. -/
theorem example_l1Three_yAddZZero_smooth_extension_iff
    {f : StrongDual ℝ l1ThreeSubspaceYAddZZero}
    (hf : f ∈ NormedSpace.smoothPoints (StrongDual ℝ l1ThreeSubspaceYAddZZero)) :
    (∃ g ∈ NormedSpace.smoothPoints (StrongDual ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ))),
      g.comp l1ThreeSubspaceYAddZZero.subtypeL = f ∧ ‖g‖ = ‖f‖) ↔
      f.absNormAttainmentSet = {l1ThreeSubspaceYAddZZeroE0} ∨
        f.absNormAttainmentSet = {-l1ThreeSubspaceYAddZZeroE0} := by
  obtain ⟨-, y₀, -, hy₀_att⟩ := NormedSpace.mem_smoothPoints_strongDual_iff.mp hf
  rw [exists_smooth_hahnBanach_extension_iff NormedSpace.isPolyhedral_piLp_one_real
    l1ThreeSubspaceYAddZZero hf, hy₀_att]
  constructor
  · rintro ⟨y₁, hy₁_mem, hy₁Y, hy₁X⟩
    have hy₁_eq : y₁ = y₀ := mem_singleton_iff.mp hy₁_mem
    subst hy₁_eq
    have hinter : (y₁ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) ∈
        ({(l1ThreeSubspaceYAddZZeroE0 : PiLp 1 (fun _ : Fin 3 ↦ ℝ)),
          -(l1ThreeSubspaceYAddZZeroE0 : PiLp 1 (fun _ : Fin 3 ↦ ℝ))} :
          Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) := by
      rw [← inter_extremePoints_l1ThreeSubspaceYAddZZero]
      exact ⟨⟨y₁, hy₁Y, rfl⟩, hy₁X⟩
    rcases hinter with h | h
    · left; exact congrArg singleton (Subtype.ext h)
    · right; exact congrArg singleton (Subtype.ext h)
  · rintro (h | h)
    · have hy₀_eq : y₀ = l1ThreeSubspaceYAddZZeroE0 :=
        mem_singleton_iff.mp (h ▸ mem_singleton y₀)
      refine ⟨l1ThreeSubspaceYAddZZeroE0, hy₀_eq ▸ mem_singleton _, ?_, ?_⟩
      · rw [extremePoints_closedBall_l1ThreeSubspaceYAddZZero]; exact Or.inl rfl
      · exact NormedSpace.mem_extremePoints_closedBall_piLp_one_iff_exists_basisFun.mpr
          ⟨0, 1, by simp, by simp [l1ThreeSubspaceYAddZZeroE0]⟩
    · have hy₀_eq : y₀ = -l1ThreeSubspaceYAddZZeroE0 :=
        mem_singleton_iff.mp (h ▸ mem_singleton y₀)
      refine ⟨-l1ThreeSubspaceYAddZZeroE0, hy₀_eq ▸ mem_singleton _, ?_, ?_⟩
      · rw [extremePoints_closedBall_l1ThreeSubspaceYAddZZero]; exact Or.inr (Or.inl rfl)
      · exact NormedSpace.mem_extremePoints_closedBall_piLp_one_iff_exists_basisFun.mpr
          ⟨0, -1, by simp, by simp [l1ThreeSubspaceYAddZZeroE0]⟩

/-- Explicit positive and negative smooth-functional witnesses on
`Y = {(x, y, z) ∈ ℓ₁³ | y + z = 0}`: `v ↦ v 0` attains its norm uniquely at `(1, 0, 0)` and
extends smoothly, whereas `v ↦ 2 * v 1` attains its norm uniquely at `(0, 1/2, -1/2)` and does
not extend smoothly. -/
theorem example_l1Three_yAddZZero_witnesses :
    ∃ fPos fNeg : StrongDual ℝ l1ThreeSubspaceYAddZZero,
      fPos ∈ NormedSpace.smoothPoints (StrongDual ℝ l1ThreeSubspaceYAddZZero) ∧
      fPos.absNormAttainmentSet = {l1ThreeSubspaceYAddZZeroE0} ∧
      (∃ g ∈ NormedSpace.smoothPoints (StrongDual ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ))),
        g.comp l1ThreeSubspaceYAddZZero.subtypeL = fPos ∧ ‖g‖ = ‖fPos‖) ∧
      fNeg ∈ NormedSpace.smoothPoints (StrongDual ℝ l1ThreeSubspaceYAddZZero) ∧
      fNeg.absNormAttainmentSet = {l1ThreeSubspaceYAddZZeroHalf} ∧
      ¬ ∃ g ∈ NormedSpace.smoothPoints (StrongDual ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ))),
        g.comp l1ThreeSubspaceYAddZZero.subtypeL = fNeg ∧ ‖g‖ = ‖fNeg‖ := by
  let fPos : StrongDual ℝ l1ThreeSubspaceYAddZZero :=
    LinearMap.mkContinuous
      ({ toFun := fun v ↦ v.1 0
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : l1ThreeSubspaceYAddZZero →ₗ[ℝ] ℝ)
      1 fun v ↦ by
        rw [one_mul, Real.norm_eq_abs]
        change |v.1 0| ≤ ‖v.1‖
        rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs]
        linarith [abs_nonneg (v.1 1), abs_nonneg (v.1 2)]
  let fNeg : StrongDual ℝ l1ThreeSubspaceYAddZZero :=
    LinearMap.mkContinuous
      ({ toFun := fun v ↦ 2 * v.1 1
         map_add' := fun u v ↦ by change 2 * (u.1 1 + v.1 1) = 2 * u.1 1 + 2 * v.1 1; ring
         map_smul' := fun c v ↦ by change 2 * (c * v.1 1) = c * (2 * v.1 1); ring } :
          l1ThreeSubspaceYAddZZero →ₗ[ℝ] ℝ)
      1 fun v ↦ by
        have hv : v.1 2 = -v.1 1 := eq_neg_of_add_eq_zero_right v.2
        rw [one_mul, Real.norm_eq_abs]
        change |2 * v.1 1| ≤ ‖v.1‖
        rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, hv, abs_neg, abs_mul, abs_two]
        linarith [abs_nonneg (v.1 0)]
  have he0_norm : ‖l1ThreeSubspaceYAddZZeroE0‖ = 1 := by
    change ‖(l1ThreeSubspaceYAddZZeroE0 : PiLp 1 (fun _ : Fin 3 ↦ ℝ))‖ = 1
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]
    simp [l1ThreeSubspaceYAddZZeroE0, PiLp.basisFun_apply]
  have hhalf_norm : ‖l1ThreeSubspaceYAddZZeroHalf‖ = 1 := by
    change ‖(l1ThreeSubspaceYAddZZeroHalf : PiLp 1 (fun _ : Fin 3 ↦ ℝ))‖ = 1
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]
    norm_num [l1ThreeSubspaceYAddZZeroHalf]
  have hfPos_val : fPos l1ThreeSubspaceYAddZZeroE0 = 1 := by
    change (l1ThreeSubspaceYAddZZeroE0 : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) 0 = 1
    simp [l1ThreeSubspaceYAddZZeroE0, PiLp.basisFun_apply]
  have hfPos_norm : ‖fPos‖ = 1 := le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) <| by
    have hop := fPos.le_opNorm l1ThreeSubspaceYAddZZeroE0
    rwa [hfPos_val, he0_norm, mul_one, Real.norm_eq_abs, abs_one] at hop
  have hfNeg_norm : ‖fNeg‖ = 1 := le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) <| by
    have hop := fNeg.le_opNorm l1ThreeSubspaceYAddZZeroHalf
    have hval : fNeg l1ThreeSubspaceYAddZZeroHalf = 1 := by
      change 2 * (1 / 2 : ℝ) = 1; norm_num
    rwa [hval, hhalf_norm, mul_one, Real.norm_eq_abs, abs_one] at hop
  have hfPos_att : fPos.absNormAttainmentSet = {l1ThreeSubspaceYAddZZeroE0} := by
    ext v
    rw [StrongDual.mem_absNormAttainmentSet_iff, hfPos_norm, mem_singleton_iff]
    refine ⟨fun ⟨hvn, hfv⟩ ↦ ?_, fun h ↦ h ▸ ⟨he0_norm, hfPos_val⟩⟩
    have hsum : |v.1 0| + |v.1 1| + |v.1 2| = 1 := by
      simpa [PiLp.norm_eq_of_L1, Fin.sum_univ_three, Real.norm_eq_abs, add_assoc] using hvn
    have hv0 : v.1 0 = 1 := hfv
    have hv1 : v.1 1 = 0 := abs_eq_zero.mp <| by
      rw [hv0, abs_one] at hsum; linarith [abs_nonneg (v.1 1), abs_nonneg (v.1 2)]
    have hv2 : v.1 2 = 0 := abs_eq_zero.mp <| by
      rw [hv0, abs_one, hv1, abs_zero] at hsum; linarith
    apply Subtype.ext; ext i; fin_cases i <;>
      simp [l1ThreeSubspaceYAddZZeroE0, PiLp.basisFun_apply, hv0, hv1, hv2]
  have hfNeg_att : fNeg.absNormAttainmentSet = {l1ThreeSubspaceYAddZZeroHalf} := by
    ext v
    rw [StrongDual.mem_absNormAttainmentSet_iff, hfNeg_norm, mem_singleton_iff]
    refine ⟨fun ⟨hvn, hfv⟩ ↦ ?_, fun h ↦ h ▸ ⟨hhalf_norm, by
        change 2 * (1 / 2 : ℝ) = 1; norm_num⟩⟩
    have hv : v.1 2 = -v.1 1 := eq_neg_of_add_eq_zero_right v.2
    have hsum : |v.1 0| + |v.1 1| + |v.1 2| = 1 := by
      simpa [PiLp.norm_eq_of_L1, Fin.sum_univ_three, Real.norm_eq_abs, add_assoc] using hvn
    have hv1 : v.1 1 = 1 / 2 := by change 2 * v.1 1 = 1 at hfv; linarith
    have hv2 : v.1 2 = -(1 / 2) := by rw [hv, hv1]
    have hv0 : v.1 0 = 0 := abs_eq_zero.mp <| by
      rw [hv1, hv2] at hsum; norm_num at hsum; linarith
    apply Subtype.ext; ext i; fin_cases i <;>
      simp [l1ThreeSubspaceYAddZZeroHalf, hv0, hv1, hv2]
  have hfPos_sm : fPos ∈ NormedSpace.smoothPoints (StrongDual ℝ l1ThreeSubspaceYAddZZero) :=
    NormedSpace.mem_smoothPoints_strongDual_iff.mpr
      ⟨hfPos_norm, l1ThreeSubspaceYAddZZeroE0, mem_sphere_zero_iff_norm.mpr he0_norm, hfPos_att⟩
  have hfNeg_sm : fNeg ∈ NormedSpace.smoothPoints (StrongDual ℝ l1ThreeSubspaceYAddZZero) :=
    NormedSpace.mem_smoothPoints_strongDual_iff.mpr
      ⟨hfNeg_norm, l1ThreeSubspaceYAddZZeroHalf, mem_sphere_zero_iff_norm.mpr hhalf_norm, hfNeg_att⟩
  refine ⟨fPos, fNeg, hfPos_sm, hfPos_att,
    (example_l1Three_yAddZZero_smooth_extension_iff hfPos_sm).mpr (Or.inl hfPos_att),
    hfNeg_sm, hfNeg_att, ?_⟩
  rw [example_l1Three_yAddZZero_smooth_extension_iff hfNeg_sm, hfNeg_att]
  rintro (h | h)
  · have hmem : l1ThreeSubspaceYAddZZeroHalf = l1ThreeSubspaceYAddZZeroE0 :=
      mem_singleton_iff.mp (h ▸ mem_singleton _)
    have h0 := congrArg (fun u : l1ThreeSubspaceYAddZZero ↦ u.1 0) hmem
    norm_num [l1ThreeSubspaceYAddZZeroHalf, l1ThreeSubspaceYAddZZeroE0, PiLp.basisFun_apply] at h0
  · have hmem : l1ThreeSubspaceYAddZZeroHalf = -l1ThreeSubspaceYAddZZeroE0 :=
      mem_singleton_iff.mp (h ▸ mem_singleton _)
    have h0 := congrArg (fun u : l1ThreeSubspaceYAddZZero ↦ u.1 0) hmem
    norm_num [l1ThreeSubspaceYAddZZeroHalf, l1ThreeSubspaceYAddZZeroE0, PiLp.basisFun_apply] at h0

end Papers.arxiv_2606_03701
