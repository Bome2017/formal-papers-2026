module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Luhao Xue, Xiaoming Yuan, and
   Hangrui Yue, "Optimization on Affine-Transversal Hilbert Submanifolds: Part I -- Theoretical
   Foundations", arXiv:2607.10861, https://arxiv.org/abs/2607.10861. Original paper copyright
   (c) 2026 Yongcun Song, Luhao Xue, Xiaoming Yuan, and Hangrui Yue, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2607_10861.Transversality

import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Uniform Coercivity, Uniform Submersion, and Transverse Angle Bounds

Formalization of Sections 5.1 and 5.2 of Yongcun Song, Luhao Xue, Xiaoming Yuan, and Hangrui Yue,
*Optimization on Affine-Transversal Hilbert Submanifolds: Part I -- Theoretical Foundations*
(`arXiv:2607.10861`, `Part_I_Final.tex`):

1. **Lax--Milgram invertibility and uniform inverse bounds (§5.1, §5.2)**:
   Pointwise invertibility and operator-norm estimate `‖L_x⁻¹‖ ≤ 1 / C` from coercivity of the
   possibly non-self-adjoint coupling operator `L_x = B P_x B^*`, implication
   `IsUniformlyCoercive P B → IsCouplingInvertible P B`, and uniform boundedness of `‖L_x⁻¹‖` on
   bounded feasible subsets.
2. **Inf--sup characterization of uniform submersion (Definition 5.1, §5.1)**:
   Equivalence between `IsUniformSubmersion M B S` (`‖S_x^* δ‖ ≥ γ ‖δ‖`) and the inf--sup lower
   bound `infSupRestrictedOp M B x ≥ γ` over nonzero `δ ∈ Y` and `v ∈ T_x M`.
3. **Transverse angle interpretation (Remark 5.2, §5.1)**:
   Closed-range identity `range B^* = (ker B)^⊥`, the transverse-angle sine
   `transverseAngleSin M B x`, two-sided equivalence constants `C_B` and `‖B‖`, and equivalence with
   uniform submersion.
4. **Orthogonal-projection equivalence (Proposition 5.1, §5.1)**:
   Exact constant correspondence `γ_S = √C_S`, `C_S = γ_S^2` and equivalence between
   `IsUniformlyCoercive P B` and uniform submersion on bounded feasible subsets when `P_x` is
   self-adjoint.

## Main declarations

- `Papers.arxiv_2607_10861.couplingOp_isInvertible_of_coercive`
- `Papers.arxiv_2607_10861.IsUniformlyCoercive.uniform_opNorm_inverse_le`
- `Papers.arxiv_2607_10861.IsUniformlyCoercive.isCouplingInvertible`
- `Papers.arxiv_2607_10861.IsUniformlyCoercive.exists_opNorm_inverse_le`
- `Papers.arxiv_2607_10861.infSupRestrictedOp`
- `Papers.arxiv_2607_10861.le_infSupRestrictedOp_iff`
- `Papers.arxiv_2607_10861.isUniformSubmersion_iff_infSup`
- `Papers.arxiv_2607_10861.range_adjoint_eq_orth_ker`
- `Papers.arxiv_2607_10861.transverseAngleSin`
- `Papers.arxiv_2607_10861.transverseAngleSin_eq_infSup_adjoint`
- `Papers.arxiv_2607_10861.transverseAngleSin_bounds`
- `Papers.arxiv_2607_10861.isUniformSubmersion_iff_transverseAngleSin`
- `Papers.arxiv_2607_10861.coercive_iff_norm_adjoint_ge_sqrt`
- `Papers.arxiv_2607_10861.norm_adjoint_ge_iff_coercive_sq`
- `Papers.arxiv_2607_10861.isUniformlyCoercive_iff_uniformSubmersion`

## Source correspondence

- Assumption 5.1 and `(5.3)`: `couplingOp_isInvertible_of_coercive`,
  `IsUniformlyCoercive.uniform_opNorm_inverse_le`, `IsUniformlyCoercive.isCouplingInvertible`.
- Section 5.2 uniform bound `(5.11)`: `IsUniformlyCoercive.exists_opNorm_inverse_le`.
- Definition 5.1 `(5.4) ↔ (5.5)`: `infSupRestrictedOp`, `isUniformSubmersion_iff_infSup`.
- Remark 5.2: `range_adjoint_eq_orth_ker`, `transverseAngleSin`, `transverseAngleSin_bounds`,
  `isUniformSubmersion_iff_transverseAngleSin`.
- Proposition 5.1: `coercive_iff_norm_adjoint_ge_sqrt`, `norm_adjoint_ge_iff_coercive_sq`,
  `isUniformlyCoercive_iff_uniformSubmersion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10861

open scoped InnerProductSpace

section UniformCoercivity

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-! ### Lax--Milgram Invertibility and Uniform Inverse Bounds -/

/-- Pointwise Lax--Milgram invertibility and inverse operator-norm bound `(5.3)` for `L_x`:
if `C > 0` and `C * ‖δ‖ ^ 2 ≤ ⟪L_x δ, δ⟫_ℝ` for all `δ : Y`, then `L_x` is boundedly invertible and
`‖L_x.inverse‖ ≤ 1 / C`. No self-adjointness assumption on `P_x` is required. -/
theorem couplingOp_isInvertible_of_coercive {M : EmbeddedHilbertSubmanifold E}
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {x : E} {C : ℝ} (hC : 0 < C)
    (hcoer : ∀ δ : Y, C * ‖δ‖ ^ 2 ≤ ⟪couplingOp P B x δ, δ⟫_ℝ) :
    (couplingOp P B x).IsInvertible ∧ ‖(couplingOp P B x).inverse‖ ≤ 1 / C := by
  let Bform : Y →L[ℝ] Y →L[ℝ] ℝ :=
    (innerSL ℝ : Y →L[ℝ] Y →L[ℝ] ℝ).bilinearComp (couplingOp P B x) (ContinuousLinearMap.id ℝ Y)
  have hBcoer : IsCoercive Bform := by
    refine ⟨C, hC, fun δ ↦ ?_⟩
    change C * ‖δ‖ * ‖δ‖ ≤ ⟪couplingOp P B x δ, δ⟫_ℝ
    simpa [mul_assoc, sq] using hcoer δ
  let e := hBcoer.continuousLinearEquivOfBilin
  have heq : (e : Y →L[ℝ] Y) = couplingOp P B x := by
    ext1 u
    refine ext_inner_right ℝ fun v ↦ ?_
    change ⟪hBcoer.continuousLinearEquivOfBilin u, v⟫_ℝ = ⟪couplingOp P B x u, v⟫_ℝ
    rw [hBcoer.continuousLinearEquivOfBilin_apply]
    rfl
  have hInv : (couplingOp P B x).IsInvertible := ⟨e, heq⟩
  refine ⟨hInv, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η ↦ ?_
  let δ : Y := (couplingOp P B x).inverse η
  have hLδ : couplingOp P B x δ = η := hInv.self_apply_inverse η
  have hbound : C * ‖δ‖ ^ 2 ≤ ‖η‖ * ‖δ‖ := by
    calc
      C * ‖δ‖ ^ 2 ≤ ⟪couplingOp P B x δ, δ⟫_ℝ := hcoer δ
      _ = ⟪η, δ⟫_ℝ := by rw [hLδ]
      _ ≤ ‖η‖ * ‖δ‖ := real_inner_le_norm η δ
  by_cases hδ : δ = 0
  · change ‖δ‖ ≤ 1 / C * ‖η‖
    rw [hδ, norm_zero]
    positivity
  · have hpos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ
    have hmul : C * ‖δ‖ ≤ ‖η‖ := by nlinarith
    change ‖δ‖ ≤ 1 / C * ‖η‖
    rw [one_div]
    exact (le_inv_mul_iff₀ hC).mpr hmul

/-- Under Assumption 5.1 (`IsUniformlyCoercive P B`), on every bounded subset `S ⊆ feasibleSet M B`,
there exists `C > 0` such that `L_x` is invertible and `‖L_x⁻¹‖ ≤ 1 / C` uniformly on `S`. -/
theorem IsUniformlyCoercive.uniform_opNorm_inverse_le {M : EmbeddedHilbertSubmanifold E}
    {P : SubmanifoldProjection M} {B : AffineConstraint E Y}
    (hCoer : IsUniformlyCoercive P B) {S : Set E} (hSf : S ⊆ feasibleSet M B)
    (hSb : Bornology.IsBounded S) :
    ∃ C > 0, ∀ x ∈ S, (couplingOp P B x).IsInvertible ∧ ‖(couplingOp P B x).inverse‖ ≤ 1 / C := by
  obtain ⟨C, hC, hbound⟩ := hCoer S hSf hSb
  exact ⟨C, hC, fun x hx ↦ couplingOp_isInvertible_of_coercive P B hC (hbound x hx)⟩

/-- Uniform coercivity (Assumption 5.1) implies pointwise invertibility of `L_x` on
`feasibleSet M B` (Assumption 3.1). -/
theorem IsUniformlyCoercive.isCouplingInvertible {M : EmbeddedHilbertSubmanifold E}
    {P : SubmanifoldProjection M} {B : AffineConstraint E Y}
    (hCoer : IsUniformlyCoercive P B) : IsCouplingInvertible P B := by
  intro x hx
  obtain ⟨C, hC, hbound⟩ :=
    hCoer {x} (Set.singleton_subset_iff.mpr hx) Bornology.isBounded_singleton
  exact (couplingOp_isInvertible_of_coercive P B hC (hbound x rfl)).1

/-- Section 5.2 uniform inverse bound `(5.11)`: under `IsUniformlyCoercive P B`, every bounded
subset `S ⊆ feasibleSet M B` admits a constant `K_L > 0` with `‖L_x.inverse‖ ≤ K_L` for all
`x ∈ S`. -/
theorem IsUniformlyCoercive.exists_opNorm_inverse_le {M : EmbeddedHilbertSubmanifold E}
    {P : SubmanifoldProjection M} {B : AffineConstraint E Y}
    (hCoer : IsUniformlyCoercive P B) {S : Set E} (hSf : S ⊆ feasibleSet M B)
    (hSb : Bornology.IsBounded S) :
    ∃ K_L > 0, ∀ x ∈ S, (couplingOp P B x).IsInvertible ∧ ‖(couplingOp P B x).inverse‖ ≤ K_L := by
  obtain ⟨C, hC, hbound⟩ := hCoer.uniform_opNorm_inverse_le hSf hSb
  exact ⟨1 / C, one_div_pos.mpr hC, hbound⟩

/-! ### Definition 5.1: Inf--Sup Characterization of Uniform Submersion -/

/-- The inf--sup constant of `S_x = B|_{T_x M}` at `x`:
`inf_{δ ∈ Y, δ ≠ 0} sup_{v ∈ T_x M, v ≠ 0} |⟪δ, B v⟫_ℝ| / (‖δ‖ * ‖v‖)`. -/
noncomputable def infSupRestrictedOp (M : EmbeddedHilbertSubmanifold E)
    (B : AffineConstraint E Y) (x : E) : ℝ :=
  sInf ((fun δ : Y ↦
    sSup ((fun v : E ↦ |⟪δ, B.op v⟫_ℝ| / (‖δ‖ * ‖v‖)) ''
      {v : E | v ∈ M.tangentSpace x ∧ v ≠ 0})) '' {δ : Y | δ ≠ 0})

/-- Defining formula for `infSupRestrictedOp`. -/
theorem infSupRestrictedOp_def (M : EmbeddedHilbertSubmanifold E) (B : AffineConstraint E Y)
    (x : E) :
    infSupRestrictedOp M B x =
      sInf ((fun δ : Y ↦
        sSup ((fun v : E ↦ |⟪δ, B.op v⟫_ℝ| / (‖δ‖ * ‖v‖)) ''
          {v : E | v ∈ M.tangentSpace x ∧ v ≠ 0})) '' {δ : Y | δ ≠ 0}) :=
  rfl

omit [CompleteSpace E] in
private theorem bddAbove_innerRatio_image (T : Set E) (z : E) :
    BddAbove ((fun v : E ↦ |⟪z, v⟫_ℝ| / ‖v‖) '' T) := by
  refine ⟨‖z‖, ?_⟩
  rintro _ ⟨v, _, rfl⟩
  by_cases hv : v = 0
  · simp [hv]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    refine div_le_of_le_mul₀ hv_pos.le (norm_nonneg z) ?_
    exact abs_real_inner_le_norm z v

omit [CompleteSpace E] in
private theorem bddAbove_scaledInnerRatio_image (T : Set E) (z : E) {a : ℝ} (ha : 0 ≤ a) :
    BddAbove ((fun v : E ↦ |⟪z, v⟫_ℝ| / (a * ‖v‖)) '' T) := by
  by_cases ha0 : a = 0
  · refine ⟨0, ?_⟩
    rintro _ ⟨v, _, rfl⟩
    simp [ha0]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    refine ⟨‖z‖ / a, ?_⟩
    rintro _ ⟨v, _, rfl⟩
    by_cases hv : v = 0
    · dsimp only
      rw [hv, inner_zero_right, abs_zero, zero_div]
      exact div_nonneg (norm_nonneg z) ha_pos.le
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      calc
        |⟪z, v⟫_ℝ| / (a * ‖v‖) ≤ (‖z‖ * ‖v‖) / (a * ‖v‖) := by
          gcongr
          exact abs_real_inner_le_norm z v
        _ = ‖z‖ / a := by
          field_simp

private theorem sSup_const_mul_image {α : Type*} (T : Set α) (f : α → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hbdd : BddAbove (f '' T)) :
    sSup ((fun a ↦ c * f a) '' T) = c * sSup (f '' T) := by
  by_cases hT : T.Nonempty
  · by_cases hc0 : c = 0
    · subst hc0
      have himg : (fun a ↦ (0 : ℝ) * f a) '' T = {0} := by
        ext y
        simp only [Set.mem_image, zero_mul, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨hT.some, hT.some_mem, hy.symm⟩⟩
      rw [himg, csSup_singleton, zero_mul]
    · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      have hbdd_mul : BddAbove ((fun a ↦ c * f a) '' T) := by
        obtain ⟨M, hM⟩ := hbdd
        refine ⟨c * M, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        exact mul_le_mul_of_nonneg_left (hM ⟨a, ha, rfl⟩) hc
      refine le_antisymm ?_ ?_
      · refine csSup_le (hT.image _) ?_
        rintro _ ⟨a, ha, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨a, ha, rfl⟩) hc
      · rw [← le_inv_mul_iff₀ hc_pos]
        refine csSup_le (hT.image _) ?_
        rintro _ ⟨a, ha, rfl⟩
        rw [le_inv_mul_iff₀ hc_pos]
        exact le_csSup hbdd_mul ⟨a, ha, rfl⟩
  · have hTe : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hT
    simp [hTe]

omit [CompleteSpace E] in
private theorem sSup_div_innerRatio_eq (T : Set E) (z : E) {a : ℝ} (ha : 0 < a) :
    sSup ((fun v : E ↦ |⟪z, v⟫_ℝ| / (a * ‖v‖)) '' T) =
      a⁻¹ * sSup ((fun v : E ↦ |⟪z, v⟫_ℝ| / ‖v‖) '' T) := by
  have hfun : (fun v : E ↦ |⟪z, v⟫_ℝ| / (a * ‖v‖)) =
      (fun v : E ↦ a⁻¹ * (|⟪z, v⟫_ℝ| / ‖v‖)) := by
    ext v
    ring
  rw [hfun]
  exact sSup_const_mul_image T (fun v : E ↦ |⟪z, v⟫_ℝ| / ‖v‖) (inv_nonneg.mpr ha.le)
    (bddAbove_innerRatio_image T z)

omit [CompleteSpace E] in
private theorem sSup_innerRatio_nonneg (T : Set E) (z : E) :
    0 ≤ sSup ((fun v : E ↦ |⟪z, v⟫_ℝ| / ‖v‖) '' T) := by
  by_cases hT : T.Nonempty
  · exact le_csSup_of_le (bddAbove_innerRatio_image T z) ⟨hT.some, hT.some_mem, rfl⟩
      (by positivity)
  · simp [Set.not_nonempty_iff_eq_empty.mp hT]

omit [CompleteSpace E] in
private theorem sSup_scaledInnerRatio_nonneg (T : Set E) (z : E) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ sSup ((fun v : E ↦ |⟪z, v⟫_ℝ| / (a * ‖v‖)) '' T) := by
  by_cases hT : T.Nonempty
  · exact le_csSup_of_le (bddAbove_scaledInnerRatio_image T z ha) ⟨hT.some, hT.some_mem, rfl⟩
      (by positivity)
  · simp [Set.not_nonempty_iff_eq_empty.mp hT]

private theorem sSup_innerRatio_eq_norm_adjoint {M : EmbeddedHilbertSubmanifold E}
    (B : AffineConstraint E Y) {x : E} (hx : x ∈ M.carrier) (δ : Y) :
    sSup ((fun v : E ↦ |⟪δ, B.op v⟫_ℝ| / ‖v‖) '' {v : E | v ∈ M.tangentSpace x ∧ v ≠ 0}) =
      ‖(restrictedTangentOp M B x).adjoint δ‖ := by
  let Sx := restrictedTangentOp M B x
  let z : (M.tangentSpace x).topologicalClosure := Sx.adjoint δ
  have hz_mem : (z : E) ∈ M.tangentSpace x :=
    (M.topologicalClosure_tangentSpace hx).le z.2
  have hinner : ∀ v : E, v ∈ M.tangentSpace x → ⟪δ, B.op v⟫_ℝ = ⟪(z : E), v⟫_ℝ := by
    intro v hv
    let vs : (M.tangentSpace x).topologicalClosure := ⟨v, Submodule.le_topologicalClosure _ hv⟩
    calc
      ⟪δ, B.op v⟫_ℝ = ⟪δ, Sx vs⟫_ℝ := rfl
      _ = ⟪Sx.adjoint δ, vs⟫_ℝ := (ContinuousLinearMap.adjoint_inner_left Sx vs δ).symm
      _ = ⟪(z : E), v⟫_ℝ := Submodule.coe_inner _ _ _
  by_cases hz : z = 0
  · have hzero : ∀ v ∈ {v : E | v ∈ M.tangentSpace x ∧ v ≠ 0}, |⟪δ, B.op v⟫_ℝ| / ‖v‖ = 0 := by
      intro v hv
      rw [hinner v hv.1, hz]
      simp
    have hnorm : ‖Sx.adjoint δ‖ = 0 := by
      change ‖z‖ = 0
      simp [hz]
    rw [hnorm]
    by_cases hne : {v : E | v ∈ M.tangentSpace x ∧ v ≠ 0}.Nonempty
    · have himg : (fun v : E ↦ |⟪δ, B.op v⟫_ℝ| / ‖v‖) ''
          {v : E | v ∈ M.tangentSpace x ∧ v ≠ 0} = {0} := by
        ext y
        simp only [Set.mem_image, Set.mem_singleton_iff]
        refine ⟨fun ⟨v, hv, hy⟩ ↦ ?_, fun hy ↦ ⟨hne.some, hne.some_mem, ?_⟩⟩
        · rw [← hy, hzero v hv]
        · rw [hy, hzero hne.some hne.some_mem]
      rw [himg, csSup_singleton]
    · have he : {v : E | v ∈ M.tangentSpace x ∧ v ≠ 0} = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hne
      simp [he]
  · have hzE : (z : E) ≠ 0 := fun h0 ↦ hz (Subtype.ext h0)
    have hmem : (z : E) ∈ {v : E | v ∈ M.tangentSpace x ∧ v ≠ 0} := ⟨hz_mem, hzE⟩
    have hbdd : BddAbove ((fun v : E ↦ |⟪δ, B.op v⟫_ℝ| / ‖v‖) ''
        {v : E | v ∈ M.tangentSpace x ∧ v ≠ 0}) := by
      refine ⟨‖z‖, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      dsimp only
      rw [hinner v hv.1]
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv.2
      refine div_le_of_le_mul₀ hv_pos.le (norm_nonneg z) ?_
      change |⟪(z : E), v⟫_ℝ| ≤ ‖(z : E)‖ * ‖v‖
      exact abs_real_inner_le_norm (z : E) v
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, ⟨(z : E), hmem, rfl⟩⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      dsimp only
      rw [hinner v hv.1]
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv.2
      refine div_le_of_le_mul₀ hv_pos.le (norm_nonneg z) ?_
      change |⟪(z : E), v⟫_ℝ| ≤ ‖(z : E)‖ * ‖v‖
      exact abs_real_inner_le_norm (z : E) v
    · have hval : |⟪δ, B.op (z : E)⟫_ℝ| / ‖(z : E)‖ = ‖z‖ := by
        rw [hinner (z : E) hz_mem, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _),
          sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hzE)]
        rfl
      calc
        ‖Sx.adjoint δ‖ = ‖z‖ := rfl
        _ = |⟪δ, B.op (z : E)⟫_ℝ| / ‖(z : E)‖ := hval.symm
        _ ≤ sSup ((fun v : E ↦ |⟪δ, B.op v⟫_ℝ| / ‖v‖) ''
              {v : E | v ∈ M.tangentSpace x ∧ v ≠ 0}) :=
          le_csSup hbdd ⟨(z : E), hmem, rfl⟩

/-- At a manifold point `x ∈ M.carrier` and nonzero `δ : Y`, the inner supremum in
`infSupRestrictedOp M B x` equals `‖(restrictedTangentOp M B x).adjoint δ‖ / ‖δ‖`. -/
theorem sSup_restrictedTangentOp_eq_norm_adjoint_div {M : EmbeddedHilbertSubmanifold E}
    (B : AffineConstraint E Y) {x : E} (hx : x ∈ M.carrier) {δ : Y} (hδ : δ ≠ 0) :
    sSup ((fun v : E ↦ |⟪δ, B.op v⟫_ℝ| / (‖δ‖ * ‖v‖)) ''
        {v : E | v ∈ M.tangentSpace x ∧ v ≠ 0}) =
      ‖(restrictedTangentOp M B x).adjoint δ‖ / ‖δ‖ := by
  have hfun : (fun v : E ↦ |⟪δ, B.op v⟫_ℝ| / (‖δ‖ * ‖v‖)) =
      (fun v : E ↦ |⟪B.op.adjoint δ, v⟫_ℝ| / (‖δ‖ * ‖v‖)) := by
    ext v
    rw [ContinuousLinearMap.adjoint_inner_left]
  have hfun' : (fun v : E ↦ |⟪δ, B.op v⟫_ℝ| / ‖v‖) =
      (fun v : E ↦ |⟪B.op.adjoint δ, v⟫_ℝ| / ‖v‖) := by
    ext v
    rw [ContinuousLinearMap.adjoint_inner_left]
  rw [hfun, sSup_div_innerRatio_eq _ (B.op.adjoint δ) (norm_pos_iff.mpr hδ), ← hfun',
    sSup_innerRatio_eq_norm_adjoint B hx δ, inv_mul_eq_div]

/-- Nonnegativity of `infSupRestrictedOp M B x`. -/
theorem infSupRestrictedOp_nonneg (M : EmbeddedHilbertSubmanifold E) (B : AffineConstraint E Y)
    (x : E) : 0 ≤ infSupRestrictedOp M B x := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨δ, _, rfl⟩
  dsimp only
  have hfun : (fun v : E ↦ |⟪δ, B.op v⟫_ℝ| / (‖δ‖ * ‖v‖)) =
      (fun v : E ↦ |⟪B.op.adjoint δ, v⟫_ℝ| / (‖δ‖ * ‖v‖)) := by
    ext v
    rw [ContinuousLinearMap.adjoint_inner_left]
  rw [hfun]
  exact sSup_scaledInnerRatio_nonneg _ (B.op.adjoint δ) (norm_nonneg δ)

/-- Pointwise characterization of `γ ≤ infSupRestrictedOp M B x` when `Y` is nontrivial and
`x ∈ M.carrier`. -/
theorem le_infSupRestrictedOp_iff {M : EmbeddedHilbertSubmanifold E} {B : AffineConstraint E Y}
    [Nontrivial Y] {x : E} (hx : x ∈ M.carrier) (γ : ℝ) :
    γ ≤ infSupRestrictedOp M B x ↔
      ∀ δ : Y, γ * ‖δ‖ ≤ ‖(restrictedTangentOp M B x).adjoint δ‖ := by
  let S : Set ℝ := (fun δ : Y ↦
    sSup ((fun v : E ↦ |⟪δ, B.op v⟫_ℝ| / (‖δ‖ * ‖v‖)) ''
      {v : E | v ∈ M.tangentSpace x ∧ v ≠ 0})) '' {δ : Y | δ ≠ 0}
  obtain ⟨δ₀, hδ₀⟩ := exists_ne (0 : Y)
  have hS_ne : S.Nonempty := ⟨_, ⟨δ₀, hδ₀, rfl⟩⟩
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨δ, _, rfl⟩
    dsimp only
    have hfun : (fun v : E ↦ |⟪δ, B.op v⟫_ℝ| / (‖δ‖ * ‖v‖)) =
        (fun v : E ↦ |⟪B.op.adjoint δ, v⟫_ℝ| / (‖δ‖ * ‖v‖)) := by
      ext v
      rw [ContinuousLinearMap.adjoint_inner_left]
    rw [hfun]
    exact sSup_scaledInnerRatio_nonneg _ (B.op.adjoint δ) (norm_nonneg δ)
  change γ ≤ sInf S ↔ _
  rw [le_csInf_iff hS_bdd hS_ne]
  constructor
  · intro h δ
    by_cases hδ : δ = 0
    · simp [hδ]
    · have hle := h _ ⟨δ, hδ, rfl⟩
      dsimp only at hle
      rw [sSup_restrictedTangentOp_eq_norm_adjoint_div B hx hδ] at hle
      exact (le_div_iff₀ (norm_pos_iff.mpr hδ)).mp hle
  · rintro h _ ⟨δ, hδ, rfl⟩
    dsimp only
    rw [sSup_restrictedTangentOp_eq_norm_adjoint_div B hx hδ]
    exact (le_div_iff₀ (norm_pos_iff.mpr hδ)).mpr (h δ)

/-- Equivalence `(5.4) ↔ (5.5)` in Definition 5.1 (`def:uniform-submersion`): when `Y` is
nontrivial and `S ⊆ M.carrier`, uniform submersion on `S` is equivalent to a positive uniform
lower bound on `infSupRestrictedOp M B x` over `x ∈ S`. -/
theorem isUniformSubmersion_iff_infSup {M : EmbeddedHilbertSubmanifold E}
    {B : AffineConstraint E Y} [Nontrivial Y] {S : Set E} (hSM : S ⊆ M.carrier) :
    IsUniformSubmersion M B S ↔ ∃ γ > 0, ∀ x ∈ S, γ ≤ infSupRestrictedOp M B x := by
  simp_rw [isUniformSubmersion_def]
  constructor
  · rintro ⟨γ, hγ, hbound⟩
    exact ⟨γ, hγ, fun x hx ↦ (le_infSupRestrictedOp_iff (hSM hx) γ).mpr (hbound x hx)⟩
  · rintro ⟨γ, hγ, hbound⟩
    exact ⟨γ, hγ, fun x hx ↦ (le_infSupRestrictedOp_iff (hSM hx) γ).mp (hbound x hx)⟩

/-! ### Remark 5.2: Transverse Angle Interpretation -/

/-- Because `B.op` is surjective, `B.op.adjoint` is bounded below and hence has closed range equal
to `(ker B.op)^⊥`. -/
theorem range_adjoint_eq_orth_ker (B : AffineConstraint E Y) :
    LinearMap.range (B.op.adjoint : Y →ₗ[ℝ] E) = (LinearMap.ker (B.op : E →ₗ[ℝ] Y))ᗮ := by
  obtain ⟨C_B, hCB, hbound⟩ := B.adjoint_bounded_below
  have hanti : AntilipschitzWith ⟨C_B⁻¹, inv_nonneg.mpr hCB.le⟩ B.op.adjoint := by
    refine ContinuousLinearMap.antilipschitz_of_bound B.op.adjoint fun δ ↦ ?_
    change ‖δ‖ ≤ C_B⁻¹ * ‖B.op.adjoint δ‖
    exact (le_inv_mul_iff₀ hCB).mpr (hbound δ)
  have hclosed := ContinuousLinearMap.closed_range_of_antilipschitz hanti
  have horth := ContinuousLinearMap.orthogonal_ker B.op
  change (B.op.adjoint).range = B.op.kerᗮ
  rw [horth, hclosed]

/-- The range of `B.op.adjoint` is a closed subspace of `E`. -/
theorem isClosed_range_adjoint (B : AffineConstraint E Y) :
    IsClosed (LinearMap.range (B.op.adjoint : Y →ₗ[ℝ] E) : Set E) := by
  rw [range_adjoint_eq_orth_ker]
  exact Submodule.isClosed_orthogonal _

/-- The sine of the transverse angle between `T_x M` and `ker(B)` (Remark 5.2):
`sin θ(T_x M, ker B) = inf_{z ∈ (ker B)^⊥, z ≠ 0} sup_{v ∈ T_x M, v ≠ 0} |⟪z, v⟫| / (‖z‖ ‖v‖)`. -/
noncomputable def transverseAngleSin (M : EmbeddedHilbertSubmanifold E)
    (B : AffineConstraint E Y) (x : E) : ℝ :=
  sInf ((fun z : E ↦
    sSup ((fun v : E ↦ |⟪z, v⟫_ℝ| / (‖z‖ * ‖v‖)) ''
      {v : E | v ∈ M.tangentSpace x ∧ v ≠ 0})) ''
    {z : E | z ∈ (LinearMap.ker (B.op : E →ₗ[ℝ] Y))ᗮ ∧ z ≠ 0})

/-- Defining formula for `transverseAngleSin`. -/
theorem transverseAngleSin_def (M : EmbeddedHilbertSubmanifold E) (B : AffineConstraint E Y)
    (x : E) :
    transverseAngleSin M B x =
      sInf ((fun z : E ↦
        sSup ((fun v : E ↦ |⟪z, v⟫_ℝ| / (‖z‖ * ‖v‖)) ''
          {v : E | v ∈ M.tangentSpace x ∧ v ≠ 0})) ''
        {z : E | z ∈ (LinearMap.ker (B.op : E →ₗ[ℝ] Y))ᗮ ∧ z ≠ 0}) :=
  rfl

/-- Adjoint reparametrization of `transverseAngleSin` using `Ran(B^*) = (ker B)^⊥`. -/
theorem transverseAngleSin_eq_infSup_adjoint (M : EmbeddedHilbertSubmanifold E)
    (B : AffineConstraint E Y) (x : E) :
    transverseAngleSin M B x =
      sInf ((fun δ : Y ↦
        sSup ((fun v : E ↦ |⟪δ, B.op v⟫_ℝ| / (‖B.op.adjoint δ‖ * ‖v‖)) ''
          {v : E | v ∈ M.tangentSpace x ∧ v ≠ 0})) '' {δ : Y | δ ≠ 0}) := by
  rw [transverseAngleSin_def]
  congr 1
  ext r
  constructor
  · rintro ⟨z, ⟨hz_orth, hz0⟩, rfl⟩
    have hz_ran : z ∈ LinearMap.range (B.op.adjoint : Y →ₗ[ℝ] E) := by
      rwa [range_adjoint_eq_orth_ker]
    obtain ⟨δ, hδz⟩ := hz_ran
    change B.op.adjoint δ = z at hδz
    have hδ0 : δ ≠ 0 := by
      rintro rfl
      apply hz0
      simpa using hδz.symm
    refine ⟨δ, hδ0, ?_⟩
    dsimp only
    congr 1
    ext s
    simp only [Set.mem_image]
    refine ⟨fun ⟨v, hv, hvs⟩ ↦ ⟨v, hv, ?_⟩, fun ⟨v, hv, hvs⟩ ↦ ⟨v, hv, ?_⟩⟩
    · rw [← hvs, ← hδz, ContinuousLinearMap.adjoint_inner_left]
    · rw [← hvs, ← hδz, ContinuousLinearMap.adjoint_inner_left]
  · rintro ⟨δ, hδ0, rfl⟩
    obtain ⟨C_B, hCB, hbound⟩ := B.adjoint_bounded_below
    have hz0 : B.op.adjoint δ ≠ 0 := by
      intro hz
      have hle : C_B * ‖δ‖ ≤ 0 := by simpa [hz] using hbound δ
      have hpos : 0 < C_B * ‖δ‖ := mul_pos hCB (norm_pos_iff.mpr hδ0)
      linarith
    have hz_orth : B.op.adjoint δ ∈ (LinearMap.ker (B.op : E →ₗ[ℝ] Y))ᗮ := by
      rw [← range_adjoint_eq_orth_ker]
      exact LinearMap.mem_range_self _ δ
    refine ⟨B.op.adjoint δ, ⟨hz_orth, hz0⟩, ?_⟩
    dsimp only
    congr 1
    ext s
    simp only [Set.mem_image]
    refine ⟨fun ⟨v, hv, hvs⟩ ↦ ⟨v, hv, ?_⟩, fun ⟨v, hv, hvs⟩ ↦ ⟨v, hv, ?_⟩⟩
    · rw [← hvs, ContinuousLinearMap.adjoint_inner_left]
    · rw [← hvs, ContinuousLinearMap.adjoint_inner_left]

/-- Nonnegativity of `transverseAngleSin M B x`. -/
theorem transverseAngleSin_nonneg (M : EmbeddedHilbertSubmanifold E) (B : AffineConstraint E Y)
    (x : E) : 0 ≤ transverseAngleSin M B x := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨z, _, rfl⟩
  exact sSup_scaledInnerRatio_nonneg _ z (norm_nonneg z)

/-- Upper bound `transverseAngleSin M B x ≤ 1` when `Y` is nontrivial. -/
theorem transverseAngleSin_le_one (M : EmbeddedHilbertSubmanifold E) (B : AffineConstraint E Y)
    [Nontrivial Y] (x : E) : transverseAngleSin M B x ≤ 1 := by
  obtain ⟨δ₀, hδ₀⟩ := exists_ne (0 : Y)
  obtain ⟨C_B, hCB, hbound⟩ := B.adjoint_bounded_below
  have hz0 : B.op.adjoint δ₀ ≠ 0 := by
    intro hz
    have hle : C_B * ‖δ₀‖ ≤ 0 := by simpa [hz] using hbound δ₀
    have hpos : 0 < C_B * ‖δ₀‖ := mul_pos hCB (norm_pos_iff.mpr hδ₀)
    linarith
  have hz_orth : B.op.adjoint δ₀ ∈ (LinearMap.ker (B.op : E →ₗ[ℝ] Y))ᗮ := by
    rw [← range_adjoint_eq_orth_ker]
    exact LinearMap.mem_range_self _ δ₀
  have hS_bdd : BddBelow ((fun z : E ↦
      sSup ((fun v : E ↦ |⟪z, v⟫_ℝ| / (‖z‖ * ‖v‖)) ''
        {v : E | v ∈ M.tangentSpace x ∧ v ≠ 0})) ''
      {z : E | z ∈ (LinearMap.ker (B.op : E →ₗ[ℝ] Y))ᗮ ∧ z ≠ 0}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact sSup_scaledInnerRatio_nonneg _ z (norm_nonneg z)
  have hle_sup : sSup ((fun v : E ↦ |⟪B.op.adjoint δ₀, v⟫_ℝ| /
        (‖B.op.adjoint δ₀‖ * ‖v‖)) '' {v : E | v ∈ M.tangentSpace x ∧ v ≠ 0}) ≤ 1 := by
    by_cases hT : {v : E | v ∈ M.tangentSpace x ∧ v ≠ 0}.Nonempty
    · refine csSup_le (hT.image _) ?_
      rintro _ ⟨v, hv, rfl⟩
      have hpos : 0 < ‖B.op.adjoint δ₀‖ * ‖v‖ :=
        mul_pos (norm_pos_iff.mpr hz0) (norm_pos_iff.mpr hv.2)
      exact (div_le_one hpos).mpr (abs_real_inner_le_norm _ _)
    · simp [Set.not_nonempty_iff_eq_empty.mp hT]
  exact (csInf_le hS_bdd ⟨B.op.adjoint δ₀, ⟨hz_orth, hz0⟩, rfl⟩).trans hle_sup

/-- Remark 5.2 quantitative equivalence between the inf--sup constant `infSupRestrictedOp M B x`
and `transverseAngleSin M B x`:
`C_B * sin θ(T_x M, ker B) ≤ infSupRestrictedOp M B x ≤ ‖B.op‖ * sin θ(T_x M, ker B)`. -/
theorem transverseAngleSin_bounds (M : EmbeddedHilbertSubmanifold E)
    {B : AffineConstraint E Y} [Nontrivial Y] (x : E) {C_B : ℝ} (hCB : 0 < C_B)
    (hBB : ∀ δ : Y, C_B * ‖δ‖ ≤ ‖B.op.adjoint δ‖) :
    C_B * transverseAngleSin M B x ≤ infSupRestrictedOp M B x ∧
      infSupRestrictedOp M B x ≤ ‖B.op‖ * transverseAngleSin M B x := by
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : Y)
  obtain ⟨e₀, he₀⟩ := B.surjective y₀
  have hBne : B.op ≠ 0 := by
    intro h0
    apply hy₀
    simpa [h0] using he₀.symm
  have hBpos : 0 < ‖B.op‖ := norm_pos_iff.mpr hBne
  let T : Set E := {v : E | v ∈ M.tangentSpace x ∧ v ≠ 0}
  let g : Y → ℝ := fun δ ↦ sSup ((fun v : E ↦ |⟪B.op.adjoint δ, v⟫_ℝ| / ‖v‖) '' T)
  let A : Y → ℝ := fun δ ↦
    sSup ((fun v : E ↦ |⟪δ, B.op v⟫_ℝ| / (‖δ‖ * ‖v‖)) '' T)
  let S : Y → ℝ := fun δ ↦
    sSup ((fun v : E ↦ |⟪δ, B.op v⟫_ℝ| / (‖B.op.adjoint δ‖ * ‖v‖)) '' T)
  have hg_nonneg : ∀ δ : Y, 0 ≤ g δ := fun δ ↦ sSup_innerRatio_nonneg T (B.op.adjoint δ)
  have hA_eq : ∀ δ : Y, δ ≠ 0 → A δ = ‖δ‖⁻¹ * g δ := by
    intro δ hδ
    have hfun : (fun v : E ↦ |⟪δ, B.op v⟫_ℝ| / (‖δ‖ * ‖v‖)) =
        (fun v : E ↦ |⟪B.op.adjoint δ, v⟫_ℝ| / (‖δ‖ * ‖v‖)) := by
      ext v
      rw [ContinuousLinearMap.adjoint_inner_left]
    change sSup ((fun v : E ↦ |⟪δ, B.op v⟫_ℝ| / (‖δ‖ * ‖v‖)) '' T) = _
    rw [hfun]
    exact sSup_div_innerRatio_eq T (B.op.adjoint δ) (norm_pos_iff.mpr hδ)
  have hS_eq : ∀ δ : Y, δ ≠ 0 → S δ = ‖B.op.adjoint δ‖⁻¹ * g δ := by
    intro δ hδ
    have hadj_pos : 0 < ‖B.op.adjoint δ‖ :=
      lt_of_lt_of_le (mul_pos hCB (norm_pos_iff.mpr hδ)) (hBB δ)
    have hfun : (fun v : E ↦ |⟪δ, B.op v⟫_ℝ| / (‖B.op.adjoint δ‖ * ‖v‖)) =
        (fun v : E ↦ |⟪B.op.adjoint δ, v⟫_ℝ| / (‖B.op.adjoint δ‖ * ‖v‖)) := by
      ext v
      rw [ContinuousLinearMap.adjoint_inner_left]
    change sSup ((fun v : E ↦ |⟪δ, B.op v⟫_ℝ| / (‖B.op.adjoint δ‖ * ‖v‖)) '' T) = _
    rw [hfun]
    exact sSup_div_innerRatio_eq T (B.op.adjoint δ) hadj_pos
  have hpoint_low : ∀ δ : Y, δ ≠ 0 → C_B * S δ ≤ A δ := by
    intro δ hδ
    rw [hA_eq δ hδ, hS_eq δ hδ, ← mul_assoc]
    have hadj_pos : 0 < ‖B.op.adjoint δ‖ :=
      lt_of_lt_of_le (mul_pos hCB (norm_pos_iff.mpr hδ)) (hBB δ)
    have hcoeff : C_B * ‖B.op.adjoint δ‖⁻¹ ≤ ‖δ‖⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ hadj_pos, inv_mul_eq_div, le_div_iff₀ (norm_pos_iff.mpr hδ)]
      exact hBB δ
    exact mul_le_mul_of_nonneg_right hcoeff (hg_nonneg δ)
  have hpoint_high : ∀ δ : Y, δ ≠ 0 → A δ ≤ ‖B.op‖ * S δ := by
    intro δ hδ
    rw [hA_eq δ hδ, hS_eq δ hδ, ← mul_assoc]
    have hadj_pos : 0 < ‖B.op.adjoint δ‖ :=
      lt_of_lt_of_le (mul_pos hCB (norm_pos_iff.mpr hδ)) (hBB δ)
    have hadj_le : ‖B.op.adjoint δ‖ ≤ ‖B.op‖ * ‖δ‖ := by
      calc
        ‖B.op.adjoint δ‖ ≤ ‖B.op.adjoint‖ * ‖δ‖ := ContinuousLinearMap.le_opNorm _ δ
        _ = ‖B.op‖ * ‖δ‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
    have hcoeff : ‖δ‖⁻¹ ≤ ‖B.op‖ * ‖B.op.adjoint δ‖⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hadj_pos, inv_mul_eq_div, div_le_iff₀ (norm_pos_iff.mpr hδ)]
      exact hadj_le
    exact mul_le_mul_of_nonneg_right hcoeff (hg_nonneg δ)
  obtain ⟨δ₀, hδ₀⟩ := exists_ne (0 : Y)
  have hAne : (A '' {δ : Y | δ ≠ 0}).Nonempty := ⟨A δ₀, ⟨δ₀, hδ₀, rfl⟩⟩
  have hSne : (S '' {δ : Y | δ ≠ 0}).Nonempty := ⟨S δ₀, ⟨δ₀, hδ₀, rfl⟩⟩
  have hSbdd : BddBelow (S '' {δ : Y | δ ≠ 0}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨δ, _, rfl⟩
    have hfun : (fun v : E ↦ |⟪δ, B.op v⟫_ℝ| / (‖B.op.adjoint δ‖ * ‖v‖)) =
        (fun v : E ↦ |⟪B.op.adjoint δ, v⟫_ℝ| / (‖B.op.adjoint δ‖ * ‖v‖)) := by
      ext v
      rw [ContinuousLinearMap.adjoint_inner_left]
    change 0 ≤ sSup ((fun v : E ↦ |⟪δ, B.op v⟫_ℝ| / (‖B.op.adjoint δ‖ * ‖v‖)) '' T)
    rw [hfun]
    exact sSup_scaledInnerRatio_nonneg T (B.op.adjoint δ) (norm_nonneg _)
  have hsin_eq : transverseAngleSin M B x = sInf (S '' {δ : Y | δ ≠ 0}) :=
    transverseAngleSin_eq_infSup_adjoint M B x
  have hinf_eq : infSupRestrictedOp M B x = sInf (A '' {δ : Y | δ ≠ 0}) := rfl
  constructor
  · rw [hinf_eq, hsin_eq]
    refine le_csInf hAne ?_
    rintro _ ⟨δ, hδ, rfl⟩
    calc
      C_B * sInf (S '' {δ : Y | δ ≠ 0}) ≤ C_B * S δ :=
        mul_le_mul_of_nonneg_left (csInf_le hSbdd ⟨δ, hδ, rfl⟩) hCB.le
      _ ≤ A δ := hpoint_low δ hδ
  · rw [hinf_eq, hsin_eq, ← div_le_iff₀' hBpos]
    refine le_csInf hSne ?_
    rintro _ ⟨δ, hδ, rfl⟩
    rw [div_le_iff₀' hBpos]
    have hAbdd : BddBelow (A '' {δ : Y | δ ≠ 0}) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨δ', _, rfl⟩
      have hfun : (fun v : E ↦ |⟪δ', B.op v⟫_ℝ| / (‖δ'‖ * ‖v‖)) =
          (fun v : E ↦ |⟪B.op.adjoint δ', v⟫_ℝ| / (‖δ'‖ * ‖v‖)) := by
        ext v
        rw [ContinuousLinearMap.adjoint_inner_left]
      change 0 ≤ sSup ((fun v : E ↦ |⟪δ', B.op v⟫_ℝ| / (‖δ'‖ * ‖v‖)) '' T)
      rw [hfun]
      exact sSup_scaledInnerRatio_nonneg T (B.op.adjoint δ') (norm_nonneg _)
    exact (csInf_le hAbdd ⟨δ, hδ, rfl⟩).trans (hpoint_high δ hδ)

/-- Uniform submersion on `S ⊆ M.carrier` is equivalent to `transverseAngleSin M B x` being
uniformly bounded away from zero on `S` (Remark 5.2). -/
theorem isUniformSubmersion_iff_transverseAngleSin {M : EmbeddedHilbertSubmanifold E}
    {B : AffineConstraint E Y} [Nontrivial Y] {S : Set E} (hSM : S ⊆ M.carrier) :
    IsUniformSubmersion M B S ↔ ∃ θ > 0, ∀ x ∈ S, θ ≤ transverseAngleSin M B x := by
  rw [isUniformSubmersion_iff_infSup hSM]
  obtain ⟨C_B, hCB, hBB⟩ := B.adjoint_bounded_below
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : Y)
  obtain ⟨e₀, he₀⟩ := B.surjective y₀
  have hBne : B.op ≠ 0 := fun h0 ↦ hy₀ (by simpa [h0] using he₀.symm)
  have hBpos : 0 < ‖B.op‖ := norm_pos_iff.mpr hBne
  constructor
  · rintro ⟨γ, hγ, hbound⟩
    refine ⟨γ / ‖B.op‖, div_pos hγ hBpos, fun x hx ↦ ?_⟩
    have hhigh := (transverseAngleSin_bounds M x hCB hBB).2
    exact (div_le_iff₀' hBpos).mpr ((hbound x hx).trans hhigh)
  · rintro ⟨θ, hθ, hbound⟩
    refine ⟨C_B * θ, mul_pos hCB hθ, fun x hx ↦ ?_⟩
    have hlow := (transverseAngleSin_bounds M x hCB hBB).1
    exact (mul_le_mul_of_nonneg_left (hbound x hx) hCB.le).trans hlow

/-! ### Proposition 5.1: Orthogonal-Projection Equivalence -/

/-- Pointwise equivalence between coercivity of `L_x` with constant `C ≥ 0` and the submersion
lower bound for `S_x^*` with constant `√C` when `P_x` is self-adjoint at `x ∈ M.carrier`. -/
theorem coercive_iff_norm_adjoint_ge_sqrt {M : EmbeddedHilbertSubmanifold E}
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {x : E} (hx : x ∈ M.carrier)
    (hSA : IsSelfAdjoint (P.proj x)) {C : ℝ} (hC : 0 ≤ C) :
    (∀ δ : Y, C * ‖δ‖ ^ 2 ≤ ⟪couplingOp P B x δ, δ⟫_ℝ) ↔
      ∀ δ : Y, Real.sqrt C * ‖δ‖ ≤ ‖(restrictedTangentOp M B x).adjoint δ‖ := by
  refine forall_congr' fun δ ↦ ?_
  rw [inner_couplingOp_self_eq_norm_adjoint_sq P B hx hSA δ]
  have hsq : C * ‖δ‖ ^ 2 = (Real.sqrt C * ‖δ‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC]
  rw [hsq]
  exact sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg δ))
    (norm_nonneg ((restrictedTangentOp M B x).adjoint δ))

/-- Pointwise equivalence between the submersion lower bound for `S_x^*` with constant `γ ≥ 0`
and coercivity of `L_x` with constant `γ ^ 2` when `P_x` is self-adjoint at `x ∈ M.carrier`. -/
theorem norm_adjoint_ge_iff_coercive_sq {M : EmbeddedHilbertSubmanifold E}
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {x : E} (hx : x ∈ M.carrier)
    (hSA : IsSelfAdjoint (P.proj x)) {γ : ℝ} (hγ : 0 ≤ γ) :
    (∀ δ : Y, γ * ‖δ‖ ≤ ‖(restrictedTangentOp M B x).adjoint δ‖) ↔
      ∀ δ : Y, γ ^ 2 * ‖δ‖ ^ 2 ≤ ⟪couplingOp P B x δ, δ⟫_ℝ := by
  refine forall_congr' fun δ ↦ ?_
  rw [inner_couplingOp_self_eq_norm_adjoint_sq P B hx hSA δ, ← mul_pow]
  exact (sq_le_sq₀ (mul_nonneg hγ (norm_nonneg δ))
    (norm_nonneg ((restrictedTangentOp M B x).adjoint δ))).symm

/-- On any subset `S ⊆ M.carrier` where `P_x` is self-adjoint, uniform coercivity of `L_x` on `S`
is equivalent to `IsUniformSubmersion M B S`. -/
theorem isUniformSubmersion_iff_coercive_on {M : EmbeddedHilbertSubmanifold E}
    {P : SubmanifoldProjection M} {B : AffineConstraint E Y} {S : Set E} (hSM : S ⊆ M.carrier)
    (hSA : ∀ x ∈ S, IsSelfAdjoint (P.proj x)) :
    (∃ C > 0, ∀ x ∈ S, ∀ δ : Y, C * ‖δ‖ ^ 2 ≤ ⟪couplingOp P B x δ, δ⟫_ℝ) ↔
      IsUniformSubmersion M B S := by
  constructor
  · rintro ⟨C, hC, hbound⟩
    refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, fun x hx ↦ ?_⟩
    exact (coercive_iff_norm_adjoint_ge_sqrt P B (hSM hx) (hSA x hx) hC.le).mp (hbound x hx)
  · rintro ⟨γ, hγ, hbound⟩
    refine ⟨γ ^ 2, sq_pos_of_pos hγ, fun x hx ↦ ?_⟩
    exact (norm_adjoint_ge_iff_coercive_sq P B (hSM hx) (hSA x hx) hγ.le).mp (hbound x hx)

/-- Proposition 5.1 (`prop:equivalence-uniform-coercivity-submersion`): when `P_x` is the
orthogonal projection onto `T_x M` at every `x ∈ feasibleSet M B`, `IsUniformlyCoercive P B` is
equivalent to `IsUniformSubmersion M B S` holding on every bounded subset `S ⊆ feasibleSet M B`. -/
theorem isUniformlyCoercive_iff_uniformSubmersion {M : EmbeddedHilbertSubmanifold E}
    {P : SubmanifoldProjection M} {B : AffineConstraint E Y}
    (hSA : ∀ x ∈ feasibleSet M B, IsSelfAdjoint (P.proj x)) :
    IsUniformlyCoercive P B ↔
      ∀ S : Set E, S ⊆ feasibleSet M B → Bornology.IsBounded S → IsUniformSubmersion M B S := by
  rw [isUniformlyCoercive_def]
  refine forall₃_congr fun S hSf _ ↦ ?_
  exact isUniformSubmersion_iff_coercive_on (hSf.trans (feasibleSet_subset M B))
    fun x hx ↦ hSA x (hSf hx)

/-- Combined characterization under self-adjoint `P_x` and nontrivial `Y`: `IsUniformlyCoercive P B`
holds if and only if `infSupRestrictedOp M B x` is uniformly bounded away from zero on every
bounded subset `S ⊆ feasibleSet M B`. -/
theorem isUniformlyCoercive_iff_infSup {M : EmbeddedHilbertSubmanifold E}
    {P : SubmanifoldProjection M} {B : AffineConstraint E Y} [Nontrivial Y]
    (hSA : ∀ x ∈ feasibleSet M B, IsSelfAdjoint (P.proj x)) :
    IsUniformlyCoercive P B ↔
      ∀ S : Set E, S ⊆ feasibleSet M B → Bornology.IsBounded S →
        ∃ γ > 0, ∀ x ∈ S, γ ≤ infSupRestrictedOp M B x := by
  rw [isUniformlyCoercive_iff_uniformSubmersion hSA]
  refine forall₃_congr fun S hSf _ ↦ ?_
  exact isUniformSubmersion_iff_infSup (hSf.trans (feasibleSet_subset M B))

end UniformCoercivity

end Papers.arxiv_2607_10861
