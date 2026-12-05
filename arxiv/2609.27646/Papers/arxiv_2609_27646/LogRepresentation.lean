module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bang-Yen Chen, Sharief Deshmukh, Nasser Bin
   Turki, Alina-Daniela Vîlcu, Gabriel-Eduard Vîlcu, "A Rigidity Theorem for Flat Graph
   Hypersurfaces of Variable-Returns-to-Scale Cobb--Douglas Production Functions",
   arXiv:2609.27646, https://arxiv.org/abs/2609.27646. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27646.LogCoordinates
public import Papers.arxiv_2609_27646.VrsWitnesses

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Structural Logarithmic Representation of VRS Cobb--Douglas Models

Formalization of the exponent-field reduction and logarithmic structural representation from
Section 3 (`\label{S3}`, lines 375–608) of Bang-Yen Chen, Sharief Deshmukh, Nasser Bin Turki,
Alina-Daniela Vîlcu, and Gabriel-Eduard Vîlcu, *A Rigidity Theorem for Flat Graph Hypersurfaces of
Variable-Returns-to-Scale Cobb--Douglas Production Functions* (`arXiv:2609.27646`):

1. **Reduction of degree-zero exponent fields**:
   `Papers.arxiv_2609_27646.logExponentField`, well-definedness independent of the scale
   coordinate `v`, `C²` regularity on `Papers.arxiv_2609_27646.logRatioDomain`, uniqueness on `D`,
   and `Papers.arxiv_2609_27646.IsVrsCobbDouglas.exists_logExponentField`.
2. **Logarithmic return-to-scale index and structural representation**: `logReturnToScale`
   (`\eqref{functionR}`, `\eqref{return-index-log}`),
   `Papers.arxiv_2609_27646.logBaseFun` (`\eqref{functionH}`),
   `Papers.arxiv_2609_27646.IsVrsCobbDouglas.log_eq_logBaseFun_add_logReturnToScale_mul`
   (`\eqref{rigidity-log-form}`), and
   `Papers.arxiv_2609_27646.IsVrsCobbDouglas.exists_logRepresentation`.
3. **Intended-domain non-vacuity checks (`n = 3`)**: explicit evaluation of
   `Papers.arxiv_2609_27646.logReturnToScale` and `Papers.arxiv_2609_27646.logBaseFun` on
   `Papers.arxiv_2609_27646.witnessDomain3` for `Papers.arxiv_2609_27646.witnessExpSq3`.

## Main declarations

- `Papers.arxiv_2609_27646.logExponentField`,
  `Papers.arxiv_2609_27646.logExponentField_eq_of_mem`,
  `Papers.arxiv_2609_27646.logExponentField_comp_logRatioCoord`,
  `Papers.arxiv_2609_27646.contDiffOn_logExponentField`,
  `Papers.arxiv_2609_27646.logExponentField_eq_unique`,
  `Papers.arxiv_2609_27646.IsVrsCobbDouglas.exists_logExponentField`.
- `Papers.arxiv_2609_27646.logReturnToScale`,
  `Papers.arxiv_2609_27646.contDiffOn_logReturnToScale`,
  `Papers.arxiv_2609_27646.logReturnToScale_comp_logRatioCoord`.
- `Papers.arxiv_2609_27646.logBaseFun`,
  `Papers.arxiv_2609_27646.contDiffOn_logBaseFun`,
  `Papers.arxiv_2609_27646.IsVrsCobbDouglas.log_eq_logBaseFun_add_logReturnToScale_mul`,
  `Papers.arxiv_2609_27646.IsVrsCobbDouglas.logBaseFun_eq_unique`,
  `Papers.arxiv_2609_27646.IsVrsCobbDouglas.exists_logRepresentation`.
- `Papers.arxiv_2609_27646.logReturnToScale_witnessExpSq3_eq_two`,
  `Papers.arxiv_2609_27646.logBaseFun_witnessExpSq3_eq`.

## Source correspondence

From `A_Rigidity_Theorem_for_Flat_Graph_Hypersurfaces.tex`
(Section 3, lines 375–608):
- Exponent-field reduction: `Papers.arxiv_2609_27646.logExponentField`,
  `Papers.arxiv_2609_27646.IsVrsCobbDouglas.exists_logExponentField`.
- Logarithmic return-to-scale index (`\eqref{functionR}`, `\eqref{return-index-log}`):
  `Papers.arxiv_2609_27646.logReturnToScale`,
  `Papers.arxiv_2609_27646.logReturnToScale_comp_logRatioCoord`.
- Structural logarithmic representation (`\label{thm:logrepresentation}`,
  `\eqref{rigidity-log-form}`, `\eqref{functionH}`): `Papers.arxiv_2609_27646.logBaseFun`,
  `Papers.arxiv_2609_27646.IsVrsCobbDouglas.log_eq_logBaseFun_add_logReturnToScale_mul`,
  `Papers.arxiv_2609_27646.IsVrsCobbDouglas.exists_logRepresentation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_27646

open Filter Set Topology
open scoped ContDiff

noncomputable section

/-! ### Reduction of exponent fields (Proposition 3.1) -/

section PropositionF

/-- Reduced exponent field `F_α : ℝ^{n-1} → ℝ` on the logarithmic ratio domain `D`, defined by
evaluating `f α` at any point `expFromLogCoords (u, v) ∈ U`. -/
def logExponentField {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (α : Fin n)
    (u : EuclideanSpace ℝ (Fin (n - 1))) : ℝ :=
  @dite ℝ (∃ v : ℝ, expFromLogCoords (u, v) ∈ U) (Classical.propDecidable _)
    (fun h ↦ f α (expFromLogCoords (u, h.choose))) (fun _ ↦ 0)

/-- Unfolding identity for `Papers.arxiv_2609_27646.logExponentField`. -/
theorem logExponentField_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (α : Fin n) :
    logExponentField U f α = fun u ↦
      @dite ℝ (∃ v : ℝ, expFromLogCoords (u, v) ∈ U) (Classical.propDecidable _)
        (fun h ↦ f α (expFromLogCoords (u, h.choose))) (fun _ ↦ 0) :=
  rfl

/-- **Scale invariance of `logExponentField`**: for any degree-zero homogeneous function `f α` on
`U`, `logExponentField U f α u = f α (expFromLogCoords (u, v))` for every `v` such that
`expFromLogCoords (u, v) ∈ U`, independently of the choice of `v`. -/
theorem logExponentField_eq_of_mem {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {α : Fin n}
    (hf_hom : IsHomogeneousOn U 0 (f α))
    {u : EuclideanSpace ℝ (Fin (n - 1))} {v : ℝ} (huv : expFromLogCoords (u, v) ∈ U) :
    logExponentField U f α u = f α (expFromLogCoords (u, v)) := by
  classical
  have hex : ∃ w : ℝ, expFromLogCoords (u, w) ∈ U := ⟨v, huv⟩
  rw [logExponentField_def]
  dsimp only
  simp only [dite_eq_iff]
  left
  refine ⟨hex, ?_⟩
  have hshift : expFromLogCoords (u, hex.choose) =
      Real.exp (hex.choose - v) • expFromLogCoords (u, v) :=
    expFromLogCoords_shift_scale u v hex.choose
  have heq := hf_hom (expFromLogCoords (u, v)) huv (Real.exp (hex.choose - v))
    (Real.exp_pos _) (hshift ▸ hex.choose_spec)
  rw [← hshift, Real.rpow_zero, one_mul] at heq
  exact heq

/-- For `x ∈ U ⊆ posOrthant n` and `f α` homogeneous of degree zero on `U`,
`logExponentField U f α (logRatioCoord hn x) = f α x`. -/
theorem logExponentField_comp_logRatioCoord {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : U ⊆ posOrthant n)
    {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {α : Fin n}
    (hf_hom : IsHomogeneousOn U 0 (f α)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    logExponentField U f α (logRatioCoord hn x) = f α x := by
  have hx_eq : expFromLogCoords (logRatioCoord hn x, logScaleCoord hn x) = x :=
    expFromLogCoords_logCoord hn (hU hx)
  have hmem : expFromLogCoords (logRatioCoord hn x, logScaleCoord hn x) ∈ U := by
    rwa [hx_eq]
  rw [logExponentField_eq_of_mem hf_hom hmem, hx_eq]

/-- If `U ⊆ posOrthant n` is open and `f α` is `C²` and degree-zero homogeneous on `U`, then
`logExponentField U f α` is `C²` on `logRatioDomain hn U`. -/
theorem contDiffOn_logExponentField {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_sub : U ⊆ posOrthant n)
    {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {α : Fin n}
    (hf_cd : ContDiffOn ℝ 2 (f α) U) (hf_hom : IsHomogeneousOn U 0 (f α)) :
    ContDiffOn ℝ 2 (logExponentField U f α) (logRatioDomain hn U) := by
  intro u₀ hu₀
  obtain ⟨v₀, hv₀⟩ := (mem_logRatioDomain_iff hn hU_sub).mp hu₀
  let B : Set (EuclideanSpace ℝ (Fin (n - 1))) :=
    {u | expFromLogCoords (u, v₀) ∈ U}
  have hB_open : IsOpen B :=
    hU_open.preimage (continuous_expFromLogCoords.comp (continuous_id.prodMk continuous_const))
  have hu₀B : u₀ ∈ B := hv₀
  have hcd_slice : ContDiffOn ℝ 2 (fun u : EuclideanSpace ℝ (Fin (n - 1)) ↦
      f α (expFromLogCoords (u, v₀))) B := by
    have h_exp : ContDiffOn ℝ 2 (fun u : EuclideanSpace ℝ (Fin (n - 1)) ↦
        expFromLogCoords (n := n) (u, v₀)) B :=
      ((contDiff_expFromLogCoords.of_le (by simp)).comp
        (contDiff_id.prodMk contDiff_const)).contDiffOn
    exact hf_cd.comp h_exp fun _ hu ↦ hu
  have heq : logExponentField U f α =ᶠ[𝓝[logRatioDomain hn U] u₀]
      fun u ↦ f α (expFromLogCoords (u, v₀)) := by
    filter_upwards [nhdsWithin_le_nhds (hB_open.mem_nhds hu₀B)] with u huB
    exact logExponentField_eq_of_mem hf_hom huB
  exact ((hcd_slice.contDiffAt (hB_open.mem_nhds hu₀B)).contDiffWithinAt).congr_of_eventuallyEq
    heq (logExponentField_eq_of_mem hf_hom hv₀)

/-- Uniqueness of `Papers.arxiv_2609_27646.logExponentField`: any function `F' : ℝ^{n-1} → ℝ`
satisfying `f α x = F' (logRatioCoord hn x)` for all `x ∈ U` coincides with
`logExponentField U f α` throughout `logRatioDomain hn U`. -/
theorem logExponentField_eq_unique {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_sub : U ⊆ posOrthant n)
    {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {α : Fin n}
    (hf_hom : IsHomogeneousOn U 0 (f α))
    {F' : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hF' : ∀ x ∈ U, f α x = F' (logRatioCoord hn x)) :
    Set.EqOn F' (logExponentField U f α) (logRatioDomain hn U) := by
  intro u huD
  obtain ⟨v, hv⟩ := (mem_logRatioDomain_iff hn hU_sub).mp huD
  have h1 := hF' (expFromLogCoords (u, v)) hv
  rw [logRatioCoord_expFromLogCoords hn (u, v)] at h1
  rw [← h1, logExponentField_eq_of_mem hf_hom hv]

/-- **Reduction of variable exponent fields to ratio coordinates**: for each exponent field `f α`
of a variable-returns-to-scale Cobb--Douglas model on `U ⊆ posOrthant n`, there exists a `C²`
function `F_α` on `D = logRatioDomain hn U`, unique on `D`, satisfying
`f α x = F_α (logRatioCoord hn x)` for all `x ∈ U`. -/
theorem IsVrsCobbDouglas.exists_logExponentField {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} {A : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {Y : EuclideanSpace ℝ (Fin n) → ℝ}
    (hY : IsVrsCobbDouglas U A f Y) (α : Fin n) :
    ∃ F : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
      ContDiffOn ℝ 2 F (logRatioDomain hn U) ∧
      (∀ x ∈ U, f α x = F (logRatioCoord hn x)) ∧
      ∀ F' : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
        ContDiffOn ℝ 2 F' (logRatioDomain hn U) →
        (∀ x ∈ U, f α x = F' (logRatioCoord hn x)) →
        Set.EqOn F' F (logRatioDomain hn U) :=
  ⟨logExponentField U f α,
    contDiffOn_logExponentField hn hY.isOpen hY.subset_posOrthant (hY.contDiffOn_f α)
      (hY.isHomogeneousOn_f α),
    fun _ hx ↦ (logExponentField_comp_logRatioCoord hn hY.subset_posOrthant
      (hY.isHomogeneousOn_f α) hx).symm,
    fun _ _ hF' ↦ logExponentField_eq_unique hn hY.subset_posOrthant
      (hY.isHomogeneousOn_f α) hF'⟩

end PropositionF

/-! ### Logarithmic return-to-scale index and structural representation (Theorem 3.1) -/

section TheoremLogRepresentation

/-- Logarithmic form of the local return-to-scale index:
`R(u) = ∑ α, logExponentField U f α u`. -/
def logReturnToScale {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin (n - 1))) : ℝ :=
  ∑ α : Fin n, logExponentField U f α u

/-- Unfolding identity for `Papers.arxiv_2609_27646.logReturnToScale`. -/
theorem logReturnToScale_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) :
    logReturnToScale U f = fun u ↦ ∑ α : Fin n, logExponentField U f α u :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2609_27646.logReturnToScale`. -/
@[simp]
theorem logReturnToScale_apply {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin (n - 1))) :
    logReturnToScale U f u = ∑ α : Fin n, logExponentField U f α u :=
  rfl

/-- `Papers.arxiv_2609_27646.logReturnToScale U f` is `C²` on `logRatioDomain hn U`. -/
theorem contDiffOn_logReturnToScale {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_sub : U ⊆ posOrthant n)
    {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cd : ∀ α : Fin n, ContDiffOn ℝ 2 (f α) U)
    (hf_hom : ∀ α : Fin n, IsHomogeneousOn U 0 (f α)) :
    ContDiffOn ℝ 2 (logReturnToScale U f) (logRatioDomain hn U) := by
  rw [logReturnToScale_def]
  exact ContDiffOn.sum fun α _ ↦
    contDiffOn_logExponentField hn hU_open hU_sub (hf_cd α) (hf_hom α)

/-- `R(logRatioCoord hn x) = r(x)` for every `x ∈ U`. -/
theorem logReturnToScale_comp_logRatioCoord {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_sub : U ⊆ posOrthant n)
    {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_hom : ∀ α : Fin n, IsHomogeneousOn U 0 (f α))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    logReturnToScale U f (logRatioCoord hn x) = localReturnToScaleIndex f x := by
  rw [logReturnToScale_apply, localReturnToScaleIndex_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  exact logExponentField_comp_logRatioCoord hn hU_sub (hf_hom α) hx

/-- Logarithmic base function `H(u) = Real.log A + ∑ i : Fin (n - 1), u_i * F_i(u)`. -/
def logBaseFun {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (A : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin (n - 1))) : ℝ :=
  Real.log A +
    ∑ i : Fin (n - 1), u i * logExponentField U f (Fin.castLE (Nat.sub_le n 1) i) u

/-- Unfolding identity for `Papers.arxiv_2609_27646.logBaseFun`. -/
theorem logBaseFun_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (A : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) :
    logBaseFun U A f = fun u ↦ Real.log A +
      ∑ i : Fin (n - 1), u i * logExponentField U f (Fin.castLE (Nat.sub_le n 1) i) u :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2609_27646.logBaseFun`. -/
@[simp]
theorem logBaseFun_apply {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (A : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin (n - 1))) :
    logBaseFun U A f u = Real.log A +
      ∑ i : Fin (n - 1), u i * logExponentField U f (Fin.castLE (Nat.sub_le n 1) i) u :=
  rfl

/-- `Papers.arxiv_2609_27646.logBaseFun U A f` is `C²` on `logRatioDomain hn U`. -/
theorem contDiffOn_logBaseFun {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_sub : U ⊆ posOrthant n)
    (A : ℝ) {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cd : ∀ α : Fin n, ContDiffOn ℝ 2 (f α) U)
    (hf_hom : ∀ α : Fin n, IsHomogeneousOn U 0 (f α)) :
    ContDiffOn ℝ 2 (logBaseFun U A f) (logRatioDomain hn U) := by
  rw [logBaseFun_def]
  refine contDiffOn_const.add (ContDiffOn.sum fun i _ ↦ ?_)
  let pi : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] ℝ := EuclideanSpace.proj i
  exact pi.contDiff.contDiffOn.mul
    (contDiffOn_logExponentField hn hU_open hU_sub (hf_cd _) (hf_hom _))

private lemma sum_fin_split_last {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ) :
    (∑ α : Fin n, g α) =
      (∑ i : Fin (n - 1), g (Fin.castLE (Nat.sub_le n 1) i)) +
        g ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
  have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  let e : Fin n ≃ Fin ((n - 1) + 1) := finCongr hn_eq
  rw [← Equiv.sum_comp e.symm g, Fin.sum_univ_castSucc]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
  · exact congrArg g (Fin.ext (by simp [e]))
  · exact congrArg g (Fin.ext (by simp [e]))

/-- **Structural logarithmic representation**: for any variable-returns-to-scale Cobb--Douglas
production function `Y` on `U ⊆ posOrthant n`,
`Real.log (Y x) = logBaseFun U A f (logRatioCoord hn x) +
  logReturnToScale U f (logRatioCoord hn x) * logScaleCoord hn x`
for every `x ∈ U`. -/
theorem IsVrsCobbDouglas.log_eq_logBaseFun_add_logReturnToScale_mul {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} {A : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {Y : EuclideanSpace ℝ (Fin n) → ℝ}
    (hY : IsVrsCobbDouglas U A f Y) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    Real.log (Y x) =
      logBaseFun U A f (logRatioCoord hn x) +
        logReturnToScale U f (logRatioCoord hn x) * logScaleCoord hn x := by
  have hxPos : ∀ α : Fin n, 0 < x α := hY.subset_posOrthant hx
  have hlog : Real.log (Y x) = Real.log A + ∑ α : Fin n, f α x * Real.log (x α) :=
    hY.log_eq hx
  have hF_eq : ∀ α : Fin n, f α x = logExponentField U f α (logRatioCoord hn x) := fun α ↦
    (logExponentField_comp_logRatioCoord hn hY.subset_posOrthant (hY.isHomogeneousOn_f α) hx).symm
  have hsplit_sum :
      (∑ α : Fin n, logExponentField U f α (logRatioCoord hn x) * Real.log (x α)) =
        (∑ i : Fin (n - 1),
          logExponentField U f (Fin.castLE (Nat.sub_le n 1) i) (logRatioCoord hn x) *
            (logRatioCoord hn x i + logScaleCoord hn x)) +
          logExponentField U f ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ (logRatioCoord hn x) *
            logScaleCoord hn x := by
    rw [sum_fin_split_last hn]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [logRatioCoord_apply, logScaleCoord_apply,
      Real.log_div (hxPos _).ne' (hxPos _).ne', sub_add_cancel]
  have hR_split :
      logReturnToScale U f (logRatioCoord hn x) =
        (∑ i : Fin (n - 1),
          logExponentField U f (Fin.castLE (Nat.sub_le n 1) i) (logRatioCoord hn x)) +
          logExponentField U f ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ (logRatioCoord hn x) := by
    rw [logReturnToScale_apply, sum_fin_split_last hn]
  rw [hlog]
  simp_rw [hF_eq]
  rw [hsplit_sum, logBaseFun_apply, hR_split]
  have hsum_split :
      (∑ i : Fin (n - 1),
        logExponentField U f (Fin.castLE (Nat.sub_le n 1) i) (logRatioCoord hn x) *
          (logRatioCoord hn x i + logScaleCoord hn x)) =
        (∑ i : Fin (n - 1), logRatioCoord hn x i *
          logExponentField U f (Fin.castLE (Nat.sub_le n 1) i) (logRatioCoord hn x)) +
          (∑ i : Fin (n - 1),
            logExponentField U f (Fin.castLE (Nat.sub_le n 1) i) (logRatioCoord hn x)) *
            logScaleCoord hn x := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum_split]
  ring

/-- Uniqueness of `Papers.arxiv_2609_27646.logBaseFun`: any function `H' : ℝ^{n-1} → ℝ`
satisfying `Real.log (Y x) = H' (logRatioCoord hn x) +
  logReturnToScale U f (logRatioCoord hn x) * logScaleCoord hn x`
for all `x ∈ U` agrees with `logBaseFun U A f` on `logRatioDomain hn U`. -/
theorem IsVrsCobbDouglas.logBaseFun_eq_unique {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} {A : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {Y : EuclideanSpace ℝ (Fin n) → ℝ}
    (hY : IsVrsCobbDouglas U A f Y) {H' : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hH' : ∀ x ∈ U, Real.log (Y x) =
      H' (logRatioCoord hn x) +
        logReturnToScale U f (logRatioCoord hn x) * logScaleCoord hn x) :
    Set.EqOn H' (logBaseFun U A f) (logRatioDomain hn U) := by
  intro u huD
  obtain ⟨v, hv⟩ := (mem_logRatioDomain_iff hn hY.subset_posOrthant).mp huD
  have h1 := hH' (expFromLogCoords (u, v)) hv
  have h2 := hY.log_eq_logBaseFun_add_logReturnToScale_mul hn hv
  rw [logRatioCoord_expFromLogCoords hn (u, v),
    logScaleCoord_expFromLogCoords hn (u, v)] at h1 h2
  linarith

/-- **Structural logarithmic representation theorem**: for a variable-returns-to-scale
Cobb--Douglas production function `Y` on `U ⊆ posOrthant n`, there exists a `C²` function `H` on
`D = logRatioDomain hn U`, unique on `D`, such that
`Real.log (Y x) = H (logRatioCoord hn x) +
  logReturnToScale U f (logRatioCoord hn x) * logScaleCoord hn x`
for all `x ∈ U`. -/
theorem IsVrsCobbDouglas.exists_logRepresentation {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} {A : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {Y : EuclideanSpace ℝ (Fin n) → ℝ}
    (hY : IsVrsCobbDouglas U A f Y) :
    ∃ H : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
      ContDiffOn ℝ 2 H (logRatioDomain hn U) ∧
      (∀ x ∈ U, Real.log (Y x) =
        H (logRatioCoord hn x) +
          logReturnToScale U f (logRatioCoord hn x) * logScaleCoord hn x) ∧
      ∀ H' : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
        ContDiffOn ℝ 2 H' (logRatioDomain hn U) →
        (∀ x ∈ U, Real.log (Y x) =
          H' (logRatioCoord hn x) +
            logReturnToScale U f (logRatioCoord hn x) * logScaleCoord hn x) →
        Set.EqOn H' H (logRatioDomain hn U) :=
  ⟨logBaseFun U A f,
    contDiffOn_logBaseFun hn hY.isOpen hY.subset_posOrthant A hY.contDiffOn_f
      hY.isHomogeneousOn_f,
    fun _ hx ↦ hY.log_eq_logBaseFun_add_logReturnToScale_mul hn hx,
    fun _ _ hH' ↦ hY.logBaseFun_eq_unique hn hH'⟩

end TheoremLogRepresentation

/-! ### Intended-domain non-vacuity checks (`n = 3`) -/

section NonVacuityWitness

/-- On `witnessDomain3` with variable exponents `witnessExpSq3` representing
`(x₀ + x₁ + x₂)²`, the logarithmic return-to-scale index `logReturnToScale` is identically `2` on
`logRatioDomain (by decide) witnessDomain3`. -/
theorem logReturnToScale_witnessExpSq3_eq_two {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ logRatioDomain (by decide : 0 < 3) witnessDomain3) :
    logReturnToScale witnessDomain3 witnessExpSq3 u = 2 := by
  obtain ⟨x, hx, rfl⟩ := (logRatioDomain_eq_image (by decide : 0 < 3) witnessDomain3).subset hu
  rw [logReturnToScale_comp_logRatioCoord (by decide : 0 < 3) witnessDomain3_subset_posOrthant
    isVrsCobbDouglas_witnessPowerLinear3.isHomogeneousOn_f hx,
    localReturnToScaleIndex_witnessExpSq3_apply]

/-- On `witnessDomain3` with variable exponents `witnessExpSq3` representing
`(x₀ + x₁ + x₂)²`, the logarithmic base function `logBaseFun` equals
`2 * Real.log (Real.exp (u 0) + Real.exp (u 1) + 1)` on `logRatioDomain (by decide) witnessDomain3`.
-/
theorem logBaseFun_witnessExpSq3_eq {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ logRatioDomain (by decide : 0 < 3) witnessDomain3) :
    logBaseFun witnessDomain3 1 witnessExpSq3 u =
      2 * Real.log (Real.exp (u 0) + Real.exp (u 1) + 1) := by
  have hY := isVrsCobbDouglas_witnessPowerLinear3
  obtain ⟨v, hv⟩ := (mem_logRatioDomain_iff (by decide : 0 < 3)
    witnessDomain3_subset_posOrthant).mp hu
  let x : EuclideanSpace ℝ (Fin 3) := expFromLogCoords (u, v)
  have hx0 : x 0 = Real.exp (u 0 + v) := by
    simpa [x] using expFromLogCoords_apply_cast (n := 3) (u, v) (0 : Fin 2)
  have hx1 : x 1 = Real.exp (u 1 + v) := by
    simpa [x] using expFromLogCoords_apply_cast (n := 3) (u, v) (1 : Fin 2)
  have hx2 : x 2 = Real.exp v := by
    simpa [x] using expFromLogCoords_apply_last (by decide : 0 < 3) (u, v)
  have hSumPos : 0 < Real.exp (u 0) + Real.exp (u 1) + 1 := by positivity
  have hArgPos : 0 < x 0 + x 1 + x 2 := by
    rw [hx0, hx1, hx2]
    positivity
  have hlog : Real.log ((x 0 + x 1 + x 2) ^ 2) =
      logBaseFun witnessDomain3 1 witnessExpSq3 u + 2 * v := by
    have hrep := hY.log_eq_logBaseFun_add_logReturnToScale_mul (by decide : 0 < 3) hv
    rw [logRatioCoord_expFromLogCoords (by decide : 0 < 3) (u, v),
      logScaleCoord_expFromLogCoords (by decide : 0 < 3) (u, v),
      logReturnToScale_witnessExpSq3_eq_two hu] at hrep
    exact hrep
  have hfactor : x 0 + x 1 + x 2 = (Real.exp (u 0) + Real.exp (u 1) + 1) * Real.exp v := by
    rw [hx0, hx1, hx2, Real.exp_add, Real.exp_add]
    ring
  rw [Real.log_pow, hfactor, Real.log_mul hSumPos.ne' (Real.exp_pos v).ne', Real.log_exp] at hlog
  push_cast at hlog
  linarith

end NonVacuityWitness

end

end Papers.arxiv_2609_27646
