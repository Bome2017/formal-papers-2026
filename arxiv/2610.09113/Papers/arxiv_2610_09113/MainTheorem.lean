module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomasz Kobos, "Finite-dimensional normed spaces without small-norm hyperplane projections",
arXiv:2610.09113 (2026-10-06; UniformLowerBoundVer2.tex), https://arxiv.org/abs/2610.09113.
Original paper copyright (c) 2026 Tomasz Kobos, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 and
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2610_09113/README.md. -/

public import PaperLib.Analysis.Normed.ProjectionRigidity.RigidNormedSpace
public import Papers.arxiv_2610_09113.ShadySpaces

/-!
# Dimension-Independent Projection Bounds and Section 3 Concluding Remarks

Formalization of the main theorem, the Abstract hyperplane and codimension-`k`
lower bounds, the Frobenius and `ℓ_∞`-direct-sum proof assembly from Section 2, the Section 3
question and method obstruction, and concrete intended-domain witnesses from Tomasz Kobos,
*"Finite-dimensional normed spaces without small-norm hyperplane projections"* (`arXiv:2610.09113`,
2026-10-06; `UniformLowerBoundVer2.tex`).

## Main declarations

- `Papers.arxiv_2610_09113.pairSpace`, `Papers.arxiv_2610_09113.pairSpace_def`,
  `Papers.arxiv_2610_09113.pairSpace_zero`, `Papers.arxiv_2610_09113.pairSpace_one`,
  `Papers.arxiv_2610_09113.pairIndex`, `Papers.arxiv_2610_09113.pairIndex_def`,
  `Papers.arxiv_2610_09113.pairIndex_castAdd`,
  `Papers.arxiv_2610_09113.pairIndex_natAdd`: two-space coordinate indexing for finite
  `ℓ_∞`-direct sums of `(k + 2)`- and `(k + 3)`-dimensional model spaces.
- `Papers.arxiv_2610_09113.frobenius_coin_consecutive`,
  `Papers.arxiv_2610_09113.frobenius_coin_three_four`: Frobenius representation
  `n = a * (k + 2) + b * (k + 3)` for all `n ≥ (k + 1) * (k + 2)` and its hyperplane
  specialization `n = 3 * a + 4 * b` for `n ≥ 6`.
- `Papers.arxiv_2610_09113.exists_isShadyInCodim_piLp_top_copies`: uniform codimension-`k`
  shadiness of arbitrary nonempty finite `ℓ_∞`-direct sums of two model spaces of dimensions
  `k + 2` and `k + 3`.
- `Papers.arxiv_2610_09113.theorem_proj`,
  `Papers.arxiv_2610_09113.theorem_proj_linearMap`,
  `Papers.arxiv_2610_09113.theorem_proj_idempotent`,
  `theorem_proj_relativeProjectionConstant`: main theorem establishing a dimension-independent
  lower bound `c_k > 1` across all
  dimensions `n ≥ k + 2`, in retraction, algebraic linear projection, idempotent operator, and
  relative-projection-constant forms.
- `Papers.arxiv_2610_09113.abstract_hyperplane_lower_bound`,
  `Papers.arxiv_2610_09113.abstract_hyperplane_lower_bound_linearMap`: Abstract hyperplane
  (`k = 1`, `n ≥ 3`) uniform lower bound.
- `Papers.arxiv_2610_09113.AllDimShadyQuestion`,
  `Papers.arxiv_2610_09113.allDimShadyQuestion_def`,
  `Papers.arxiv_2610_09113.allDimShadyQuestion_implies_hyperplane_bound`,
  `Papers.arxiv_2610_09113.allDimShadyQuestion_dim_two_sharpness`,
  `Papers.arxiv_2610_09113.piLp_top_pair_proper_oneComplemented_summand`: Section 3 open question
  on simultaneous bounds for `2 ≤ dim Y ≤ n - 1`, its hyperplane implication, dimension-`2`
  sharpness, and the structural obstruction showing why finite `ℓ_∞`-sums admit proper
  `1`-complemented summands.
- `Papers.arxiv_2610_09113.nonvacuity_rigid_degreeSixSpace_fin_three_four`,
  `Papers.arxiv_2610_09113.nonvacuity_linfty_sum_six_dim`: concrete intended-domain witnesses in
  dimensions `3`, `4`, and `6` jointly satisfying the hypotheses of `lemma_shady_transfer`,
  `lemma_fix`, and `theorem_proj`.

## Source correspondence

Corresponds to `UniformLowerBoundVer2.tex`:
- Abstract (L64): `Papers.arxiv_2610_09113.abstract_hyperplane_lower_bound`,
  `Papers.arxiv_2610_09113.abstract_hyperplane_lower_bound_linearMap`,
  `Papers.arxiv_2610_09113.theorem_proj`.
- Section 1, `\label{thmproj}` (L99–L102) & Section 2 proof (L177–L182):
  `Papers.arxiv_2610_09113.frobenius_coin_consecutive`,
  `Papers.arxiv_2610_09113.exists_isShadyInCodim_piLp_top_copies`,
  `Papers.arxiv_2610_09113.theorem_proj`,
  `Papers.arxiv_2610_09113.theorem_proj_linearMap`,
  `Papers.arxiv_2610_09113.theorem_proj_idempotent`,
  `Papers.arxiv_2610_09113.theorem_proj_relativeProjectionConstant`.
- Section 3 Concluding remarks & Question (L184–L195):
  `Papers.arxiv_2610_09113.frobenius_coin_three_four`,
  `Papers.arxiv_2610_09113.AllDimShadyQuestion`,
  `Papers.arxiv_2610_09113.allDimShadyQuestion_implies_hyperplane_bound`,
  `Papers.arxiv_2610_09113.allDimShadyQuestion_dim_two_sharpness`,
  `Papers.arxiv_2610_09113.piLp_top_pair_proper_oneComplemented_summand`.

## Formalization Notes

None.
-/

public section

open Finset Module PaperLib
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_09113

universe u

section FrobeniusAndBlockSums

/-- **Frobenius coin representation for consecutive integers `k + 2` and `k + 3`.** Every integer
`n ≥ (k + 1) * (k + 2)` can be written as `n = a * (k + 2) + b * (k + 3)` for nonnegative integers
`a, b : ℕ`. -/
theorem frobenius_coin_consecutive (k : ℕ) {n : ℕ} (hn : (k + 1) * (k + 2) ≤ n) :
    ∃ a b : ℕ, n = a * (k + 2) + b * (k + 3) := by
  let q : ℕ := n / (k + 2)
  let r : ℕ := n % (k + 2)
  have hq : k + 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).2 hn
  have hr : r < k + 2 := Nat.mod_lt n (by omega)
  have hr_le : r ≤ q := by omega
  refine ⟨q - r, r, ?_⟩
  have hdiv : (k + 2) * q + r = n := Nat.div_add_mod n (k + 2)
  calc n = (k + 2) * q + r := hdiv.symm
    _ = ((q - r) + r) * (k + 2) + r := by rw [Nat.sub_add_cancel hr_le, mul_comm]
    _ = (q - r) * (k + 2) + r * (k + 3) := by ring

/-- **Hyperplane Frobenius representation (`k = 1`).** Every integer `n ≥ 6` can be written in the
form `n = 3 * a + 4 * b` for nonnegative integers `a, b : ℕ`. -/
theorem frobenius_coin_three_four {n : ℕ} (hn : 6 ≤ n) :
    ∃ a b : ℕ, n = 3 * a + 4 * b := by
  obtain ⟨a, b, hab⟩ := frobenius_coin_consecutive 1 (by simpa using hn)
  exact ⟨a, b, by linarith⟩

private def uliftLinearIsometryEquiv (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ULift.{u} X ≃ₗᵢ[ℝ] X where
  toFun := ULift.down
  invFun := ULift.up
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Two-space family on `Fin 2`, evaluating to `V₀` at index `0` and `V₁` at index `1`. -/
@[expose] def pairSpace (V₀ V₁ : Type u) (j : Fin 2) : Type u :=
  Nat.casesOn j.1 V₀ fun _ ↦ V₁

/-- Defining formula for `Papers.arxiv_2610_09113.pairSpace`. -/
theorem pairSpace_def (V₀ V₁ : Type u) (j : Fin 2) :
    pairSpace V₀ V₁ j = Nat.casesOn j.1 V₀ fun _ ↦ V₁ :=
  rfl

/-- Evaluation of `Papers.arxiv_2610_09113.pairSpace` at `0 : Fin 2`. -/
@[simp]
theorem pairSpace_zero (V₀ V₁ : Type u) : pairSpace V₀ V₁ 0 = V₀ :=
  rfl

/-- Evaluation of `Papers.arxiv_2610_09113.pairSpace` at `1 : Fin 2`. -/
@[simp]
theorem pairSpace_one (V₀ V₁ : Type u) : pairSpace V₀ V₁ 1 = V₁ :=
  rfl

/-- `NormedAddCommGroup` structure on `Papers.arxiv_2610_09113.pairSpace V₀ V₁ j`. -/
noncomputable instance instNormedAddCommGroupPairSpace {V₀ V₁ : Type u}
    [inst₀ : NormedAddCommGroup V₀] [inst₁ : NormedAddCommGroup V₁] :
    ∀ j : Fin 2, NormedAddCommGroup (pairSpace V₀ V₁ j)
  | ⟨0, _⟩ => inst₀
  | ⟨_ + 1, _⟩ => inst₁

/-- `NormedSpace ℝ` structure on `Papers.arxiv_2610_09113.pairSpace V₀ V₁ j`. -/
noncomputable instance instNormedSpacePairSpace {V₀ V₁ : Type u}
    [NormedAddCommGroup V₀] [inst₀ : NormedSpace ℝ V₀]
    [NormedAddCommGroup V₁] [inst₁ : NormedSpace ℝ V₁] :
    ∀ j : Fin 2, NormedSpace ℝ (pairSpace V₀ V₁ j)
  | ⟨0, _⟩ => inst₀
  | ⟨_ + 1, _⟩ => inst₁

/-- `FiniteDimensional ℝ` structure on `Papers.arxiv_2610_09113.pairSpace V₀ V₁ j`. -/
instance instFiniteDimensionalPairSpace {V₀ V₁ : Type u}
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [inst₀ : FiniteDimensional ℝ V₀]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [inst₁ : FiniteDimensional ℝ V₁] :
    ∀ j : Fin 2, FiniteDimensional ℝ (pairSpace V₀ V₁ j)
  | ⟨0, _⟩ => inst₀
  | ⟨_ + 1, _⟩ => inst₁

/-- `Nontrivial` structure on `Papers.arxiv_2610_09113.pairSpace V₀ V₁ j`. -/
instance instNontrivialPairSpace {V₀ V₁ : Type u}
    [inst₀ : Nontrivial V₀] [inst₁ : Nontrivial V₁] :
    ∀ j : Fin 2, Nontrivial (pairSpace V₀ V₁ j)
  | ⟨0, _⟩ => inst₀
  | ⟨_ + 1, _⟩ => inst₁

/-- Index selector mapping the first `a` coordinates of `Fin (a + b)` to `0` and the remaining `b`
coordinates to `1`. -/
@[expose] def pairIndex (a b : ℕ) (i : Fin (a + b)) : Fin 2 :=
  if i.1 < a then 0 else 1

/-- Defining formula for `Papers.arxiv_2610_09113.pairIndex`. -/
theorem pairIndex_def (a b : ℕ) (i : Fin (a + b)) :
    pairIndex a b i = if i.1 < a then 0 else 1 :=
  rfl

/-- Evaluation of `Papers.arxiv_2610_09113.pairIndex` on the left `Fin a` block. -/
@[simp, grind =]
theorem pairIndex_castAdd (a b : ℕ) (i : Fin a) :
    pairIndex a b (Fin.castAdd b i) = 0 := by
  simp [pairIndex_def, i.isLt]

/-- Evaluation of `Papers.arxiv_2610_09113.pairIndex` on the right `Fin b` block. -/
@[simp, grind =]
theorem pairIndex_natAdd (a b : ℕ) (j : Fin b) :
    pairIndex a b (Fin.natAdd a j) = 1 := by
  simp [pairIndex_def]

private theorem finrank_piLp_top_pair (V₀ V₁ : Type u)
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    (a b : ℕ) :
    Module.finrank ℝ
        (PiLp ⊤ (fun i : Fin (a + b) ↦ pairSpace V₀ V₁ (pairIndex a b i))) =
      a * Module.finrank ℝ V₀ + b * Module.finrank ℝ V₁ := by
  let F : Fin (a + b) → Type u := fun i ↦ pairSpace V₀ V₁ (pairIndex a b i)
  have heq := (PiLp.continuousLinearEquiv ⊤ ℝ F).toLinearEquiv.finrank_eq
  rw [heq, Module.finrank_pi_fintype, Fin.sum_univ_add]
  have hleft : (∑ i : Fin a, Module.finrank ℝ (F (Fin.castAdd b i))) =
      a * Module.finrank ℝ V₀ := by
    have hterm : ∀ i : Fin a, Module.finrank ℝ (F (Fin.castAdd b i)) =
        Module.finrank ℝ V₀ := fun i ↦
      congrArg (fun j : Fin 2 ↦ Module.finrank ℝ (pairSpace V₀ V₁ j)) (pairIndex_castAdd a b i)
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hright : (∑ j : Fin b, Module.finrank ℝ (F (Fin.natAdd a j))) =
      b * Module.finrank ℝ V₁ := by
    have hterm : ∀ j : Fin b, Module.finrank ℝ (F (Fin.natAdd a j)) =
        Module.finrank ℝ V₁ := fun j ↦
      congrArg (fun k : Fin 2 ↦ Module.finrank ℝ (pairSpace V₀ V₁ k)) (pairIndex_natAdd a b j)
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  rw [hleft, hright]

/-- **Uniform codimension-`k` shadiness of `ℓ_∞`-direct sums of `(k + 2)`- and `(k + 3)`-dim
model spaces.** Given two spaces `V₀, V₁` of dimensions `k + 2` and `k + 3` that are shady in
codimension `k ≥ 1`, there exists `c_star > 1` (depending only on `k, V₀, V₁`) such that every
nonempty finite `ℓ_∞`-sum of `a` copies of `V₀` and `b` copies of `V₁` has dimension
`a * (k + 2) + b * (k + 3)` and is `c_star`-shady in codimension `k`. -/
theorem exists_isShadyInCodim_piLp_top_copies (k : ℕ) (hk : 1 ≤ k)
    (V₀ V₁ : Type u) [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    (hdim₀ : Module.finrank ℝ V₀ = k + 2) (hdim₁ : Module.finrank ℝ V₁ = k + 3)
    (hshady₀ : ∃ c > 1, NormedSpace.IsShadyInCodim c k V₀)
    (hshady₁ : ∃ c > 1, NormedSpace.IsShadyInCodim c k V₁) :
    ∃ c_star : ℝ, 1 < c_star ∧
      ∀ a b : ℕ, 1 ≤ a + b →
        let X := PiLp ⊤ (fun i : Fin (a + b) ↦ pairSpace V₀ V₁ (pairIndex a b i))
        Module.finrank ℝ X = a * (k + 2) + b * (k + 3) ∧
          NormedSpace.IsShadyInCodim c_star k X := by
  have hdimV : ∀ j : Fin 2, k + 2 ≤ Module.finrank ℝ (pairSpace V₀ V₁ j) := by
    rintro ⟨_ | _, _⟩
    · change k + 2 ≤ Module.finrank ℝ V₀; omega
    · change k + 2 ≤ Module.finrank ℝ V₁; omega
  have hshadyV : ∀ j : Fin 2, ∃ c > 1, NormedSpace.IsShadyInCodim c k (pairSpace V₀ V₁ j) := by
    rintro ⟨_ | _, _⟩
    · exact hshady₀
    · exact hshady₁
  obtain ⟨c_star, hc_star_gt, htransfer⟩ :=
    lemma_shady_transfer hk (pairSpace V₀ V₁) hdimV hshadyV
  refine ⟨c_star, hc_star_gt, fun a b hab ↦ ?_⟩
  let X := PiLp ⊤ (fun i : Fin (a + b) ↦ pairSpace V₀ V₁ (pairIndex a b i))
  have hdimX : Module.finrank ℝ X = a * (k + 2) + b * (k + 3) := by
    simpa [X, hdim₀, hdim₁] using finrank_piLp_top_pair V₀ V₁ a b
  have hdimX_ge : k + 2 ≤ Module.finrank ℝ X := by
    rw [hdimX]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have hb : 1 ≤ b := by omega
      calc k + 2 ≤ k + 3 := by omega
        _ = 1 * (k + 3) := (one_mul _).symm
        _ ≤ b * (k + 3) := Nat.mul_le_mul_right _ hb
        _ = 0 * (k + 2) + b * (k + 3) := by simp
    · calc k + 2 = 1 * (k + 2) := (one_mul _).symm
        _ ≤ a * (k + 2) := Nat.mul_le_mul_right _ ha
        _ ≤ a * (k + 2) + b * (k + 3) := Nat.le_add_right _ _
  refine ⟨hdimX, htransfer hdimX_ge rfl fun x hx ↦ ?_⟩
  obtain ⟨i, W, hxW, hW_1c, -, hW_iso⟩ :=
    exists_isOneComplemented_summand_piLp_top
      (fun i : Fin (a + b) ↦ pairSpace V₀ V₁ (pairIndex a b i)) hx
  exact ⟨pairIndex a b i, W, hxW, hW_1c, hW_iso⟩

end FrobeniusAndBlockSums

section MainTheorems

/-- **Dimension-independent codimension-`k` projection lower bound.** For every integer `k ≥ 1`,
there exists a constant `c > 1` (depending only on `k`) such that for every integer `n ≥ k + 2`,
there exists an `n`-dimensional real normed space `X` that is `c`-shady in codimension `k`.

Constructed from degree-`6` rigid spaces `V_{k+2}, V_{k+3}` in
`PaperLib.Analysis.ProjectionRigidity.RigidNormedSpace`, `frobenius_coin_consecutive`,
`exists_isShadyInCodim_piLp_top_copies`, and the finite minimum over `k + 2 ≤ n < (k + 1)(k + 2)`.
-/
theorem theorem_proj (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 1 < c ∧
      ∀ n : ℕ, k + 2 ≤ n →
        ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
            (_ : FiniteDimensional ℝ X),
          Module.finrank ℝ X = n ∧ NormedSpace.IsShadyInCodim c k X := by
  obtain ⟨t₀, c₀, hc₀, hshady₀⟩ :=
    NormedSpace.exists_degreeSixSpace_isShadyInCodim (k := k) (n := k + 2) le_rfl
  obtain ⟨t₁, c₁, hc₁, hshady₁⟩ :=
    NormedSpace.exists_degreeSixSpace_isShadyInCodim (k := k) (n := k + 3) (by omega)
  let V₀ : Type u := ULift.{u} (NormedSpace.DegreeSixSpace
    (fun q : NormedSpace.GridNonzero (k + 2) ↦ NormedSpace.gridVec q.1) t₀)
  let V₁ : Type u := ULift.{u} (NormedSpace.DegreeSixSpace
    (fun q : NormedSpace.GridNonzero (k + 3) ↦ NormedSpace.gridVec q.1) t₁)
  let e₀ := uliftLinearIsometryEquiv.{u} (NormedSpace.DegreeSixSpace
    (fun q : NormedSpace.GridNonzero (k + 2) ↦ NormedSpace.gridVec q.1) t₀)
  let e₁ := uliftLinearIsometryEquiv.{u} (NormedSpace.DegreeSixSpace
    (fun q : NormedSpace.GridNonzero (k + 3) ↦ NormedSpace.gridVec q.1) t₁)
  have hdim₀ : Module.finrank ℝ V₀ = k + 2 :=
    e₀.toLinearEquiv.finrank_eq.trans (NormedSpace.finrank_degreeSixSpace _ _)
  have hdim₁ : Module.finrank ℝ V₁ = k + 3 :=
    e₁.toLinearEquiv.finrank_eq.trans (NormedSpace.finrank_degreeSixSpace _ _)
  have hshady₀' : NormedSpace.IsShadyInCodim c₀ k V₀ :=
    (LinearIsometryEquiv.isShadyInCodim_iff e₀).2 hshady₀
  have hshady₁' : NormedSpace.IsShadyInCodim c₁ k V₁ :=
    (LinearIsometryEquiv.isShadyInCodim_iff e₁).2 hshady₁
  obtain ⟨c_star, hc_star_gt, hblocks⟩ :=
    exists_isShadyInCodim_piLp_top_copies k hk V₀ V₁ hdim₀ hdim₁
      ⟨c₀, hc₀, hshady₀'⟩ ⟨c₁, hc₁, hshady₁'⟩
  have hsmall_exists : ∀ m : {m : ℕ // k + 2 ≤ m},
      ∃ (t : NormedSpace.GridNonzero m.1 → ℝ≥0) (c : ℝ), 1 < c ∧
        NormedSpace.IsShadyInCodim c k
          (NormedSpace.DegreeSixSpace
            (fun q : NormedSpace.GridNonzero m.1 ↦ NormedSpace.gridVec q.1) t) :=
    fun m ↦ NormedSpace.exists_degreeSixSpace_isShadyInCodim m.2
  choose t_small c_small hc_small_gt hshady_small using hsmall_exists
  let S : Finset ℕ := Finset.Ico (k + 2) ((k + 1) * (k + 2))
  have hS_ne : S.Nonempty := ⟨k + 2, Finset.mem_Ico.2 ⟨le_rfl, by nlinarith⟩⟩
  let c_map : ℕ → ℝ := fun m ↦ if hm : k + 2 ≤ m then c_small ⟨m, hm⟩ else c_star
  let c : ℝ := min c_star (S.inf' hS_ne c_map)
  have hc_inf_gt : 1 < S.inf' hS_ne c_map := by
    rw [Finset.lt_inf'_iff]
    intro m hm
    have hm_ge : k + 2 ≤ m := (Finset.mem_Ico.1 hm).1
    simpa [c_map, hm_ge] using hc_small_gt ⟨m, hm_ge⟩
  refine ⟨c, lt_min hc_star_gt hc_inf_gt, fun n hn ↦ ?_⟩
  by_cases hlt : n < (k + 1) * (k + 2)
  · have hnS : n ∈ S := Finset.mem_Ico.2 ⟨hn, hlt⟩
    have hc_le : c ≤ c_small ⟨n, hn⟩ := by
      calc c ≤ S.inf' hS_ne c_map := min_le_right _ _
        _ ≤ c_map n := Finset.inf'_le c_map hnS
        _ = c_small ⟨n, hn⟩ := by simp [c_map, hn]
    let e := uliftLinearIsometryEquiv.{u} (NormedSpace.DegreeSixSpace
      (fun q : NormedSpace.GridNonzero n ↦ NormedSpace.gridVec q.1) (t_small ⟨n, hn⟩))
    exact ⟨ULift.{u} (NormedSpace.DegreeSixSpace
        (fun q : NormedSpace.GridNonzero n ↦ NormedSpace.gridVec q.1) (t_small ⟨n, hn⟩)),
      inferInstance, inferInstance, inferInstance,
      e.toLinearEquiv.finrank_eq.trans (NormedSpace.finrank_degreeSixSpace _ _),
      (LinearIsometryEquiv.isShadyInCodim_iff e).2 ((hshady_small ⟨n, hn⟩).mono hc_le)⟩
  · obtain ⟨a, b, hab⟩ := frobenius_coin_consecutive k (not_lt.1 hlt)
    have hab_pos : 1 ≤ a + b := by
      by_contra h0
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      rw [ha0, hb0] at hab
      omega
    obtain ⟨hdimX, hshadyX⟩ := hblocks a b hab_pos
    exact ⟨_, inferInstance, inferInstance, inferInstance, hdimX.trans hab.symm,
      hshadyX.mono (min_le_left _ _)⟩

/-- **Dimension-independent codimension-`k` lower bound (algebraic linear maps).** For every
`k ≥ 1`, there exists `c > 1` such that for every `n ≥ k + 2`, there exists an `n`-dimensional real
normed space `X` in which every algebraic linear projection `P : X →ₗ[ℝ] Y` onto a subspace `Y`
with `n - k ≤ dim Y ≤ n - 1` satisfies `‖P.toContinuousLinearMap‖ ≥ c`. -/
theorem theorem_proj_linearMap (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 1 < c ∧
      ∀ n : ℕ, k + 2 ≤ n →
        ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
            (_ : FiniteDimensional ℝ X),
          Module.finrank ℝ X = n ∧
            ∀ (Y : Submodule ℝ X),
              n - k ≤ Module.finrank ℝ Y → Module.finrank ℝ Y ≤ n - 1 →
              ∀ P : X →ₗ[ℝ] Y, (∀ y : Y, P y = y) → c ≤ ‖P.toContinuousLinearMap‖ := by
  obtain ⟨c, hc, hmain⟩ := theorem_proj.{u} k hk
  refine ⟨c, hc, fun n hn ↦ ?_⟩
  obtain ⟨X, instG, instS, instFD, hdimX, hshadyX⟩ := hmain n hn
  refine ⟨X, instG, instS, instFD, hdimX, fun Y hlo hhi P hP ↦ ?_⟩
  have hshady_lin := (isShadyInCodim_iff_linearMap (c := c) (k := k) (X := X)).1 hshadyX
  exact hshady_lin Y (by omega) (by omega) P hP

/-- **Dimension-independent codimension-`k` lower bound (idempotent operators).** For every `k ≥ 1`,
there exists `c > 1` such that for every `n ≥ k + 2`, there exists an `n`-dimensional real normed
space `X` in which every idempotent operator `P : X →L[ℝ] X` with `n - k ≤ dim (range P) ≤ n - 1`
satisfies `c ≤ ‖P‖`. -/
theorem theorem_proj_idempotent (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 1 < c ∧
      ∀ n : ℕ, k + 2 ≤ n →
        ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
            (_ : FiniteDimensional ℝ X),
          Module.finrank ℝ X = n ∧
            ∀ P : X →L[ℝ] X, IsIdempotentElem P →
              n - k ≤ Module.finrank ℝ (LinearMap.range P.toLinearMap) →
              Module.finrank ℝ (LinearMap.range P.toLinearMap) ≤ n - 1 →
              c ≤ ‖P‖ := by
  obtain ⟨c, hc, hmain⟩ := theorem_proj.{u} k hk
  refine ⟨c, hc, fun n hn ↦ ?_⟩
  obtain ⟨X, instG, instS, instFD, hdimX, hshadyX⟩ := hmain n hn
  refine ⟨X, instG, instS, instFD, hdimX, fun P hP_idem hlo hhi ↦ ?_⟩
  exact (isShadyInCodim_iff_idempotent (c := c) (k := k) (X := X)).1 hshadyX P hP_idem
    (by omega) (by omega)

/-- **Dimension-independent codimension-`k` lower bound (relative projection constant).** For every
`k ≥ 1`, there exists `c > 1` such that for every `n ≥ k + 2`, there exists an `n`-dimensional real
normed space `X` in which every subspace `Y ⊆ X` with `n - k ≤ dim Y ≤ n - 1` satisfies
`ENNReal.ofReal c ≤ Y.relativeProjectionConstant`. -/
theorem theorem_proj_relativeProjectionConstant (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 1 < c ∧
      ∀ n : ℕ, k + 2 ≤ n →
        ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
            (_ : FiniteDimensional ℝ X),
          Module.finrank ℝ X = n ∧
            ∀ (Y : Submodule ℝ X),
              n - k ≤ Module.finrank ℝ Y → Module.finrank ℝ Y ≤ n - 1 →
              ENNReal.ofReal c ≤ Y.relativeProjectionConstant := by
  obtain ⟨c, hc, hmain⟩ := theorem_proj.{u} k hk
  refine ⟨c, hc, fun n hn ↦ ?_⟩
  obtain ⟨X, instG, instS, instFD, hdimX, hshadyX⟩ := hmain n hn
  refine ⟨X, instG, instS, instFD, hdimX, fun Y hlo hhi ↦ ?_⟩
  have hshady_rpc :=
    (NormedSpace.isShadyInCodim_iff_le_relativeProjectionConstant (zero_le_one.trans hc.le)
      (k := k) (X := X)).1 hshadyX
  exact hshady_rpc Y (by omega) (by omega)

/-- **Uniform lower bound for hyperplane projections (`k = 1`).** There exists an absolute constant
`c > 1` such that for every `n ≥ 3`, there exists an `n`-dimensional real normed space `X` for
which every continuous linear projection `P : X →L[ℝ] Y` onto a hyperplane `Y ⊆ X` (`dim Y + 1 = n`)
satisfies `‖P‖ ≥ c`. -/
theorem abstract_hyperplane_lower_bound :
    ∃ c : ℝ, 1 < c ∧
      ∀ n : ℕ, 3 ≤ n →
        ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
            (_ : FiniteDimensional ℝ X),
          Module.finrank ℝ X = n ∧
            ∀ (Y : Submodule ℝ X), Module.finrank ℝ Y + 1 = n →
              ∀ P : X →L[ℝ] Y, (∀ y : Y, P y = y) → c ≤ ‖P‖ := by
  obtain ⟨c, hc, hmain⟩ := theorem_proj.{u} 1 le_rfl
  refine ⟨c, hc, fun n hn ↦ ?_⟩
  obtain ⟨X, instG, instS, instFD, hdimX, hshadyX⟩ := hmain n (by omega)
  refine ⟨X, instG, instS, instFD, hdimX, fun Y hY P hP ↦ ?_⟩
  exact (isShadyInCodim_one_iff_hyperplane (c := c) (X := X)).1 hshadyX Y (by omega) P hP

/-- **Uniform lower bound for algebraic hyperplane projections (`k = 1`).** Variant of
`Papers.arxiv_2610_09113.abstract_hyperplane_lower_bound` quantified over all algebraic linear
projections `P : X →ₗ[ℝ] Y` onto hyperplanes `Y ⊆ X`. -/
theorem abstract_hyperplane_lower_bound_linearMap :
    ∃ c : ℝ, 1 < c ∧
      ∀ n : ℕ, 3 ≤ n →
        ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
            (_ : FiniteDimensional ℝ X),
          Module.finrank ℝ X = n ∧
            ∀ (Y : Submodule ℝ X), Module.finrank ℝ Y + 1 = n →
              ∀ P : X →ₗ[ℝ] Y, (∀ y : Y, P y = y) → c ≤ ‖P.toContinuousLinearMap‖ := by
  obtain ⟨c, hc, hmain⟩ := abstract_hyperplane_lower_bound.{u}
  refine ⟨c, hc, fun n hn ↦ ?_⟩
  obtain ⟨X, instG, instS, instFD, hdimX, hhyp⟩ := hmain n hn
  exact ⟨X, instG, instS, instFD, hdimX, fun Y hY P hP ↦ hhyp Y hY P.toContinuousLinearMap hP⟩

end MainTheorems

section ConcludingRemarksAndWitnesses

/-- **Simultaneous intermediate-dimension projection bound predicate.** Formalizes the open
question asking whether there exists `c > 1` such that for every `n ≥ 3`, some `n`-dimensional real
normed space `X` satisfies `‖P‖ ≥ c` for every continuous linear projection `P : X →L[ℝ] Y` onto
any subspace `Y ⊆ X` with `2 ≤ dim Y ≤ n - 1`. -/
def AllDimShadyQuestion : Prop :=
  ∃ c : ℝ, 1 < c ∧
    ∀ n : ℕ, 3 ≤ n →
      ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : FiniteDimensional ℝ X),
        Module.finrank ℝ X = n ∧
          ∀ (Y : Submodule ℝ X), 2 ≤ Module.finrank ℝ Y → Module.finrank ℝ Y + 1 ≤ n →
            ∀ P : X →L[ℝ] Y, (∀ y : Y, P y = y) → c ≤ ‖P‖

/-- Defining formula for `Papers.arxiv_2610_09113.AllDimShadyQuestion`. -/
theorem allDimShadyQuestion_def :
    AllDimShadyQuestion.{u} ↔
      ∃ c : ℝ, 1 < c ∧
        ∀ n : ℕ, 3 ≤ n →
          ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
              (_ : FiniteDimensional ℝ X),
            Module.finrank ℝ X = n ∧
              ∀ (Y : Submodule ℝ X), 2 ≤ Module.finrank ℝ Y → Module.finrank ℝ Y + 1 ≤ n →
                ∀ P : X →L[ℝ] Y, (∀ y : Y, P y = y) → c ≤ ‖P‖ :=
  Iff.rfl

/-- An affirmative answer to `AllDimShadyQuestion` recovers the hyperplane uniform lower bound
(`IsShadyInCodim c 1 X`) across all `n ≥ 3`. -/
theorem allDimShadyQuestion_implies_hyperplane_bound (hQ : AllDimShadyQuestion.{u}) :
    ∃ c : ℝ, 1 < c ∧
      ∀ n : ℕ, 3 ≤ n →
        ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
            (_ : FiniteDimensional ℝ X),
          Module.finrank ℝ X = n ∧ NormedSpace.IsShadyInCodim c 1 X := by
  obtain ⟨c, hc, h⟩ := hQ
  refine ⟨c, hc, fun n hn ↦ ?_⟩
  obtain ⟨X, instG, instS, instFD, hdimX, hall⟩ := h n hn
  refine ⟨X, instG, instS, instFD, hdimX, ?_⟩
  rw [isShadyInCodim_one_iff_hyperplane]
  intro Y hY P hP
  exact hall Y (by omega) (by omega) P hP

/-- **Dimension-`2` sharpness for `AllDimShadyQuestion`.** No `2`-dimensional real normed space
has any proper subspace `Y` satisfying `2 ≤ dim Y ≤ n - 1`, and every `1`-dimensional subspace
is `1`-complemented by Hahn–Banach. -/
theorem allDimShadyQuestion_dim_two_sharpness {c : ℝ} (hc : 1 < c) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (hdim : Module.finrank ℝ X = 2) :
    (¬ ∃ Y : Submodule ℝ X, 2 ≤ Module.finrank ℝ Y ∧ Module.finrank ℝ Y + 1 ≤ 2) ∧
      ¬ NormedSpace.IsShadyInCodim c 1 X := by
  refine ⟨fun ⟨Y, hlo, hhi⟩ ↦ by omega, ?_⟩
  exact not_isShadyInCodim_of_finrank_eq_succ le_rfl hc hdim

/-- **Proper `1`-complemented summand in nontrivial `ℓ_∞`-direct sums.** Any `ℓ_∞`-direct sum of
`a` copies of `V₀` and `b` copies of `V₁` with `a + b ≥ 2` (where each summand appearing with
positive multiplicity is nontrivial) contains a proper `1`-complemented subspace `W ≠ ⊤` linearly
isometric to `V₀` or `V₁` (and thus cannot avoid small-norm projections in both dimensions
`dim V₀` and `dim V₁` simultaneously). -/
theorem piLp_top_pair_proper_oneComplemented_summand
    {V₀ V₁ : Type u} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    {a b : ℕ} (hab : 2 ≤ a + b)
    (hV₀ : a = 0 ∨ Nontrivial V₀) (hV₁ : b = 0 ∨ Nontrivial V₁) :
    let X := PiLp ⊤ (fun i : Fin (a + b) ↦ pairSpace V₀ V₁ (pairIndex a b i))
    ∃ W : Submodule ℝ X,
      W ≠ ⊤ ∧ W.IsOneComplemented ∧ W.relativeProjectionConstant = 1 ∧
        (Nonempty (W ≃ₗᵢ[ℝ] V₀) ∨ Nonempty (W ≃ₗᵢ[ℝ] V₁)) := by
  intro X
  let i₀ : Fin (a + b) := ⟨0, by omega⟩
  let j₀ : Fin (a + b) := ⟨1, by omega⟩
  have hij : j₀ ≠ i₀ := fun h ↦ by simp [i₀, j₀] at h
  have hnt : ∀ k : Fin (a + b), Nontrivial (pairSpace V₀ V₁ (pairIndex a b k)) := fun k ↦ by
    rw [pairIndex_def]
    split_ifs with hlt
    · exact hV₀.resolve_left (by omega)
    · exact hV₁.resolve_left (by omega)
  have : Nontrivial (pairSpace V₀ V₁ (pairIndex a b j₀)) := hnt j₀
  obtain ⟨W, hW_top, hW_1c, hW_iso⟩ :=
    NormedSpace.exists_isOneComplemented_proper_summand_piLp_top
      (fun i : Fin (a + b) ↦ pairSpace V₀ V₁ (pairIndex a b i)) i₀ hij
  have hW_nt : Nontrivial W := by
    obtain ⟨e⟩ := hW_iso
    have := hnt i₀
    exact e.symm.injective.nontrivial
  refine ⟨W, hW_top, hW_1c, hW_1c.relativeProjectionConstant_eq_one, ?_⟩
  have htransport : ∀ j : Fin 2, Nonempty (W ≃ₗᵢ[ℝ] pairSpace V₀ V₁ j) →
      Nonempty (W ≃ₗᵢ[ℝ] V₀) ∨ Nonempty (W ≃ₗᵢ[ℝ] V₁) := by
    rintro ⟨_ | _, _⟩ h
    · exact Or.inl h
    · exact Or.inr h
  exact htransport (pairIndex a b i₀) hW_iso

/-- **Concrete intended-domain non-vacuity witness in dimensions `3` and `4`.** The degree-`6`
perturbed Euclidean spaces `V₃` (dimension `3`) and `V₄` (dimension `4`) jointly satisfy every
hypothesis of `lemma_shady_transfer`, `lemma_fix`, and `exists_isShadyInCodim_piLp_top_copies` in
codimension `k = 1`. -/
theorem nonvacuity_rigid_degreeSixSpace_fin_three_four :
    ∃ (t₃ : NormedSpace.GridNonzero 3 → ℝ≥0) (t₄ : NormedSpace.GridNonzero 4 → ℝ≥0) (c : ℝ),
      let V₃ := NormedSpace.DegreeSixSpace
        (fun q : NormedSpace.GridNonzero 3 ↦ NormedSpace.gridVec q.1) t₃
      let V₄ := NormedSpace.DegreeSixSpace
        (fun q : NormedSpace.GridNonzero 4 ↦ NormedSpace.gridVec q.1) t₄
      1 < c ∧
      Module.finrank ℝ V₃ = 3 ∧ Module.finrank ℝ V₄ = 4 ∧
      NormedSpace.IsShadyInCodim c 1 V₃ ∧ NormedSpace.IsShadyInCodim c 1 V₄ ∧
      (∃ δ > 0, ∀ T : V₃ →L[ℝ] V₃,
        2 ≤ Module.finrank ℝ (LinearMap.ker (T - 1).toLinearMap) →
        1 ≤ ‖T - 1‖ → 1 + δ ≤ ‖T‖) := by
  obtain ⟨t₃, c₃, hc₃, hshady₃⟩ :=
    NormedSpace.exists_degreeSixSpace_isShadyInCodim (k := 1) (n := 3) le_rfl
  obtain ⟨t₄, c₄, hc₄, hshady₄⟩ :=
    NormedSpace.exists_degreeSixSpace_isShadyInCodim (k := 1) (n := 4) (by omega)
  let V₃ := NormedSpace.DegreeSixSpace
    (fun q : NormedSpace.GridNonzero 3 ↦ NormedSpace.gridVec q.1) t₃
  let V₄ := NormedSpace.DegreeSixSpace
    (fun q : NormedSpace.GridNonzero 4 ↦ NormedSpace.gridVec q.1) t₄
  obtain ⟨δ, hδ, hrig⟩ :=
    lemma_fix le_rfl hc₃ (NormedSpace.finrank_degreeSixSpace _ _) hshady₃
  refine ⟨t₃, t₄, min c₃ c₄, lt_min hc₃ hc₄,
    NormedSpace.finrank_degreeSixSpace _ _, NormedSpace.finrank_degreeSixSpace _ _,
    hshady₃.mono (min_le_left _ _), hshady₄.mono (min_le_right _ _), δ, hδ,
    fun T hfix hdiff ↦ hrig T (by omega) hdiff⟩

/-- **Concrete `6`-dimensional `ℓ_∞`-sum witness.** Using a `3`-dimensional `c₃`-shady
`DegreeSixSpace` `V₃`, the `6`-dimensional direct sum `X = V₃ ⊕_∞ V₃` is `c`-shady in
codimension `1` for some `c > 1` and simultaneously contains a proper `3`-dimensional
`1`-complemented subspace `W ⊆ X` (`2 ≤ dim W ≤ 5`, `W.relativeProjectionConstant = 1`). -/
theorem nonvacuity_linfty_sum_six_dim :
    ∃ (t₃ : NormedSpace.GridNonzero 3 → ℝ≥0) (c : ℝ),
      let V₃ := NormedSpace.DegreeSixSpace
        (fun q : NormedSpace.GridNonzero 3 ↦ NormedSpace.gridVec q.1) t₃
      let X := PiLp ⊤ (fun _ : Fin 2 ↦ V₃)
      1 < c ∧
      Module.finrank ℝ X = 6 ∧
      NormedSpace.IsShadyInCodim c 1 X ∧
      ∃ W : Submodule ℝ X,
        W ≠ ⊤ ∧ W.IsOneComplemented ∧ W.relativeProjectionConstant = 1 ∧
        Module.finrank ℝ W = 3 ∧ Nonempty (W ≃ₗᵢ[ℝ] V₃) := by
  obtain ⟨t₃, c₃, hc₃, hshady₃⟩ :=
    NormedSpace.exists_degreeSixSpace_isShadyInCodim (k := 1) (n := 3) le_rfl
  let V₃ := NormedSpace.DegreeSixSpace
    (fun q : NormedSpace.GridNonzero 3 ↦ NormedSpace.gridVec q.1) t₃
  let X := PiLp ⊤ (fun _ : Fin 2 ↦ V₃)
  obtain ⟨c, hc, htransfer⟩ :=
    lemma_shady_transfer (k := 1) (m := 1) le_rfl (fun _ ↦ V₃)
      (fun _ ↦ by dsimp [V₃]; rw [NormedSpace.finrank_degreeSixSpace])
      (fun _ ↦ ⟨c₃, hc₃, hshady₃⟩)
  have hdimX : Module.finrank ℝ X = 6 := by
    have heq := (PiLp.continuousLinearEquiv ⊤ ℝ (fun _ : Fin 2 ↦ V₃)).toLinearEquiv.finrank_eq
    rw [heq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    dsimp [V₃]
    rw [NormedSpace.finrank_degreeSixSpace]
  have hshadyX : NormedSpace.IsShadyInCodim c 1 X := by
    refine htransfer (by omega) rfl fun x hx ↦ ?_
    obtain ⟨_, W, hxW, hW_1c, -, hW_iso⟩ :=
      exists_isOneComplemented_summand_piLp_top (fun _ : Fin 2 ↦ V₃) hx
    exact ⟨0, W, hxW, hW_1c, hW_iso⟩
  have hntV₃ : Nontrivial V₃ := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    dsimp [V₃]
    rw [NormedSpace.finrank_degreeSixSpace]
    omega)
  obtain ⟨W, hW_top, hW_1c, ⟨eW⟩⟩ :=
    NormedSpace.exists_isOneComplemented_proper_summand_piLp_top (fun _ : Fin 2 ↦ V₃)
      (0 : Fin 2) (by decide : (1 : Fin 2) ≠ 0)
  have hW_nt : Nontrivial W := eW.symm.injective.nontrivial
  have hW_dim : Module.finrank ℝ W = 3 := by
    rw [eW.toLinearEquiv.finrank_eq]
    exact NormedSpace.finrank_degreeSixSpace _ _
  exact ⟨t₃, c, hc, hdimX, hshadyX, W, hW_top, hW_1c, hW_1c.relativeProjectionConstant_eq_one,
    hW_dim, ⟨eW⟩⟩

end ConcludingRemarksAndWitnesses

end Papers.arxiv_2610_09113
