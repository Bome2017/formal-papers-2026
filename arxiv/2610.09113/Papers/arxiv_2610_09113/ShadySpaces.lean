module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomasz Kobos, "Finite-dimensional normed spaces without small-norm hyperplane projections",
arXiv:2610.09113 (2026-10-06; UniformLowerBoundVer2.tex), https://arxiv.org/abs/2610.09113.
Original paper copyright (c) 2026 Tomasz Kobos, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 and
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2610_09113/README.md. -/

public import PaperLib.Analysis.Normed.ProjectionRigidity.OperatorRigidity
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Shady Normed Spaces, Fixed-Point Rigidity, and $\ell_\infty$-Sum Summands

Formalization of the definitions, characterizations, and structural lemmas from Sections 1–2 of
Tomasz Kobos, *"Finite-dimensional normed spaces without small-norm hyperplane projections"*
(`arXiv:2610.09113`, 2026-10-06; `UniformLowerBoundVer2.tex`).

## Main declarations

- `Papers.arxiv_2610_09113.relativeProjectionConstant_eq_ofReal_sInf`: identification of
  `Submodule.relativeProjectionConstant Y` with `ENNReal.ofReal (sInf ...)` of operator norms of
  linear retractions onto `Y` in a finite-dimensional real normed space.
- `Papers.arxiv_2610_09113.isShadyInCodim_iff_nat_bounds`,
  `Papers.arxiv_2610_09113.isShadyInCodim_iff_idempotent`,
  `Papers.arxiv_2610_09113.isShadyInCodim_iff_linearMap`,
  `Papers.arxiv_2610_09113.isShadyInCodim_one_iff_hyperplane`: equivalent formulations of
  `c`-shadiness in codimension `k` (`NormedSpace.IsShadyInCodim`) via `ℕ`-interval dimension
  bounds, idempotent endomorphisms, algebraic linear retractions, and hyperplanes (`k = 1`).
- `Papers.arxiv_2610_09113.isOneComplemented_of_codim_eq_finrank_sub_one`,
  `Papers.arxiv_2610_09113.not_isShadyInCodim_of_finrank_eq_succ`: Hahn–Banach sharpness at
  `n = k + 1`.
- `Papers.arxiv_2610_09113.lemma_fix`, `Papers.arxiv_2610_09113.lemma_fix_linearMap`:
  Dor–Gleit–Lazar fixed-point rigidity (`lemfix`) for continuous and algebraic linear endomorphisms
  on a finite-dimensional `c`-shady space.
- `Papers.arxiv_2610_09113.lemma_shady_transfer`,
  `Papers.arxiv_2610_09113.lemma_shady_transfer_relProjConst`: codimension-`k` shadiness transfer
  (`lemshady`) from `1`-complemented isometric copies of finitely many finite-dimensional spaces.
- `Papers.arxiv_2610_09113.exists_isOneComplemented_summand_piLp_top`: the `ℓ_∞`-sum summand
  lemma showing every nonzero vector in a finite `PiLp ⊤` direct sum belongs to a `1`-complemented
  subspace linearly isometric to one of the summands.

## Source correspondence

Corresponds to `UniformLowerBoundVer2.tex`:
- Section 1 (L75–L78, L96, L104):
  `Papers.arxiv_2610_09113.relativeProjectionConstant_eq_ofReal_sInf`,
  `Papers.arxiv_2610_09113.isShadyInCodim_iff_nat_bounds`,
  `Papers.arxiv_2610_09113.isShadyInCodim_iff_idempotent`,
  `Papers.arxiv_2610_09113.isShadyInCodim_iff_linearMap`,
  `Papers.arxiv_2610_09113.isShadyInCodim_one_iff_hyperplane`,
  `Papers.arxiv_2610_09113.isOneComplemented_of_codim_eq_finrank_sub_one`,
  `Papers.arxiv_2610_09113.not_isShadyInCodim_of_finrank_eq_succ`.
- Section 2, `\label{lemfix}` (L118–L128): `Papers.arxiv_2610_09113.lemma_fix`,
  `Papers.arxiv_2610_09113.lemma_fix_linearMap`.
- Section 2, `\label{lemshady}` (L132–L152): `Papers.arxiv_2610_09113.lemma_shady_transfer`,
  `Papers.arxiv_2610_09113.lemma_shady_transfer_relProjConst`.
- Section 2, unlabelled `ℓ_∞`-sum lemma (L162–L173):
  `Papers.arxiv_2610_09113.exists_isOneComplemented_summand_piLp_top`.

## Formalization Notes

None.
-/

public section

open Module PaperLib Set
open scoped ENNReal

namespace Papers.arxiv_2610_09113

section ShadinessEquivalences

private lemma isIdempotentElem_comp_retraction {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Y : Submodule ℝ X} {R : X →L[ℝ] Y} (hR : ∀ y : Y, R y = y) :
    IsIdempotentElem (Y.subtypeL.comp R) ∧
      LinearMap.range (Y.subtypeL.comp R).toLinearMap = Y ∧
      ‖Y.subtypeL.comp R‖ ≤ ‖R‖ := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    exact congrArg Subtype.val (hR (R x))
  · ext x
    rw [LinearMap.mem_range]
    exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ (R z).2, fun hx ↦ ⟨x, congrArg Subtype.val (hR ⟨x, hx⟩)⟩⟩
  · refine (ContinuousLinearMap.opNorm_comp_le Y.subtypeL R).trans ?_
    have hsub : ‖Y.subtypeL‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by rw [one_mul]; exact le_rfl
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsub (norm_nonneg R)

/-- In a finite-dimensional real normed space `X`, `Submodule.relativeProjectionConstant Y`
equals `ENNReal.ofReal` of the real infimum of operator norms of continuous linear retractions
onto `Y`, matching `\lambda(Y, X) = \inf \{ \|P\| : P : X \to Y \text{ projection} \}`. -/
theorem relativeProjectionConstant_eq_ofReal_sInf {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] (Y : Submodule ℝ X) :
    Y.relativeProjectionConstant =
      ENNReal.ofReal (sInf {r : ℝ | ∃ P : X →L[ℝ] Y, (∀ y : Y, P y = y) ∧ r = ‖P‖}) := by
  classical
  let S : Set ℝ := {r : ℝ | ∃ P : X →L[ℝ] Y, (∀ y : Y, P y = y) ∧ r = ‖P‖}
  have hS_ne : S.Nonempty := by
    obtain ⟨K, hYK⟩ := Submodule.exists_isCompl Y
    let Rlin : X →ₗ[ℝ] Y := Y.projectionOnto K hYK
    let R : X →L[ℝ] Y := Rlin.toContinuousLinearMap
    refine ⟨‖R‖, R, fun y ↦ ?_, rfl⟩
    exact Submodule.projectionOnto_apply_left hYK y
  have hS_bdd : BddBelow S := ⟨0, fun r ⟨P, _, hr⟩ ↦ hr ▸ norm_nonneg P⟩
  have hne_top : Y.relativeProjectionConstant ≠ ⊤ := by
    obtain ⟨r₀, P₀, hP₀, rfl⟩ := hS_ne
    exact ne_top_of_le_ne_top eNorm_ne_top
      (Submodule.relativeProjectionConstant_le_of_retraction P₀ hP₀)
  refine le_antisymm ?_ ?_
  · rw [← ENNReal.ofReal_toReal hne_top]
    refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨r, ⟨P, hP, rfl⟩, hr⟩ := Real.lt_sInf_add_pos hS_ne hε
    have hle : Y.relativeProjectionConstant ≤ ENNReal.ofReal ‖P‖ :=
      (Submodule.relativeProjectionConstant_le_of_retraction P hP).trans_eq (ofReal_norm P).symm
    have htoReal : Y.relativeProjectionConstant.toReal ≤ ‖P‖ := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rwa [ENNReal.toReal_ofReal (norm_nonneg P)] at h1
    exact htoReal.trans hr.le
  · rw [Submodule.le_relativeProjectionConstant_iff]
    intro P hP
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (csInf_le hS_bdd ⟨P, hP, rfl⟩)

/-- For a real normed space `X` with `k ≤ Module.finrank ℝ X` and `1 ≤ Module.finrank ℝ X`,
`NormedSpace.IsShadyInCodim c k X` is equivalent to the `ℕ`-interval condition
`Module.finrank ℝ X - k ≤ Module.finrank ℝ Y ≤ Module.finrank ℝ X - 1`. -/
theorem isShadyInCodim_iff_nat_bounds {c : ℝ} {k : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hk : k ≤ Module.finrank ℝ X) (hpos : 1 ≤ Module.finrank ℝ X) :
    NormedSpace.IsShadyInCodim c k X ↔
      ∀ (Y : Submodule ℝ X),
        Module.finrank ℝ X - k ≤ Module.finrank ℝ Y →
        Module.finrank ℝ Y ≤ Module.finrank ℝ X - 1 →
        ∀ (P : X →L[ℝ] Y), (∀ y : Y, P y = y) → c ≤ ‖P‖ := by
  rw [NormedSpace.isShadyInCodim_iff]
  constructor
  · intro h Y hlo hhi P hP
    exact h Y (by omega) (by omega) P hP
  · intro h Y hlo hhi P hP
    exact h Y (by omega) (by omega) P hP

/-- Equivalence between `NormedSpace.IsShadyInCodim c k X` and lower-bounding the operator norm of
every idempotent continuous linear projection `P : X →L[ℝ] X` whose range has codimension between
`1` and `k`. -/
theorem isShadyInCodim_iff_idempotent {c : ℝ} {k : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace.IsShadyInCodim c k X ↔
      ∀ (P : X →L[ℝ] X), IsIdempotentElem P →
        Module.finrank ℝ X ≤ Module.finrank ℝ (LinearMap.range P.toLinearMap) + k →
        Module.finrank ℝ (LinearMap.range P.toLinearMap) + 1 ≤ Module.finrank ℝ X →
        c ≤ ‖P‖ := by
  rw [NormedSpace.isShadyInCodim_iff]
  constructor
  · intro h P hP_idem hlo hhi
    let Y : Submodule ℝ X := LinearMap.range P.toLinearMap
    let R : X →L[ℝ] Y := P.codRestrict Y fun x ↦ LinearMap.mem_range_self P.toLinearMap x
    have hR : ∀ y : Y, R y = y := fun y ↦ Subtype.ext <| by
      obtain ⟨z, hz⟩ := y.2
      change P (y : X) = (y : X)
      rw [← hz]
      exact congrArg (fun f : X →L[ℝ] X ↦ f z) hP_idem.eq
    have hR_le : ‖R‖ ≤ ‖P‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun x ↦ P.le_opNorm x
    exact (h Y hlo hhi R hR).trans hR_le
  · intro h Y hlo hhi R hR
    obtain ⟨hP_idem, hP_range, hP_le⟩ := isIdempotentElem_comp_retraction hR
    rw [← hP_range] at hlo hhi
    exact (h (Y.subtypeL.comp R) hP_idem hlo hhi).trans hP_le

/-- In a finite-dimensional real normed space `X`, `NormedSpace.IsShadyInCodim c k X` is
equivalent to requiring `c ≤ ‖P.toContinuousLinearMap‖` for every algebraic linear projection
`P : X →ₗ[ℝ] Y` onto a subspace `Y` of codimension between `1` and `k`. -/
theorem isShadyInCodim_iff_linearMap {c : ℝ} {k : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    NormedSpace.IsShadyInCodim c k X ↔
      ∀ (Y : Submodule ℝ X),
        Module.finrank ℝ X ≤ Module.finrank ℝ Y + k →
        Module.finrank ℝ Y + 1 ≤ Module.finrank ℝ X →
        ∀ (P : X →ₗ[ℝ] Y), (∀ y : Y, P y = y) → c ≤ ‖P.toContinuousLinearMap‖ := by
  rw [NormedSpace.isShadyInCodim_iff]
  constructor
  · intro h Y hlo hhi P hP
    exact h Y hlo hhi P.toContinuousLinearMap hP
  · intro h Y hlo hhi P hP
    exact h Y hlo hhi P.toLinearMap hP

/-- Hyperplane (`k = 1`) specialization of `NormedSpace.IsShadyInCodim`: `X` is `c`-shady in
codimension `1` iff every continuous linear retraction onto a subspace `Y` with
`Module.finrank ℝ Y + 1 = Module.finrank ℝ X` has norm at least `c`. -/
theorem isShadyInCodim_one_iff_hyperplane {c : ℝ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace.IsShadyInCodim c 1 X ↔
      ∀ (Y : Submodule ℝ X), Module.finrank ℝ Y + 1 = Module.finrank ℝ X →
        ∀ (P : X →L[ℝ] Y), (∀ y : Y, P y = y) → c ≤ ‖P‖ := by
  rw [NormedSpace.isShadyInCodim_iff]
  constructor
  · intro h Y hdim P hP
    exact h Y (by omega) (by omega) P hP
  · intro h Y hlo hhi P hP
    exact h Y (by omega) P hP

end ShadinessEquivalences

section SharpnessAtSucc

/-- **Hahn–Banach sharpness at `n = k + 1`.** If a real normed space `X` has dimension `k + 1`,
then every subspace `Y ⊆ X` satisfying `dim Y + k = dim X` is `1`-dimensional and hence
`1`-complemented with relative projection constant `1`. -/
theorem isOneComplemented_of_codim_eq_finrank_sub_one {k : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (hdim : Module.finrank ℝ X = k + 1)
    {Y : Submodule ℝ X} (hcodim : Module.finrank ℝ Y + k = Module.finrank ℝ X) :
    Y.IsOneComplemented ∧ Y.relativeProjectionConstant = 1 := by
  have hY1 : Module.finrank ℝ Y = 1 := by omega
  have h1c : Y.IsOneComplemented := Submodule.isOneComplemented_of_finrank_eq_one hY1
  have hnt : Nontrivial Y := Module.nontrivial_of_finrank_pos (hY1 ▸ zero_lt_one)
  exact ⟨h1c, h1c.relativeProjectionConstant_eq_one⟩

/-- No `(k + 1)`-dimensional real normed space can be `c`-shady in codimension `k` for `k ≥ 1`
and `c > 1`. -/
theorem not_isShadyInCodim_of_finrank_eq_succ {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 1 < c)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (hdim : Module.finrank ℝ X = k + 1) :
    ¬ NormedSpace.IsShadyInCodim c k X :=
  NormedSpace.not_isShadyInCodim_of_one_le_finrank_le_succ hk hc (by omega) (by omega)

end SharpnessAtSucc

section SectionTwoLemmas

/-- **Fixed-point operator rigidity (continuous operators).** Let `k ≥ 1`, `c > 1`, and let `X`
be a finite-dimensional real normed space of dimension `n` that is `c`-shady in codimension `k`.
Then there exists `δ > 0` such that every continuous linear operator `T : X →L[ℝ] X` with
`dim (ker (T - I)) ≥ (n : ℤ) - k` and `‖T - I‖ ≥ 1` satisfies `‖T‖ ≥ 1 + δ`. -/
theorem lemma_fix {k n : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 1 < c) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hn : Module.finrank ℝ X = n) (hshady : NormedSpace.IsShadyInCodim c k X) :
    ∃ δ > 0, ∀ T : X →L[ℝ] X,
      (n : ℤ) - k ≤ Module.finrank ℝ (LinearMap.ker (T - 1).toLinearMap) →
      1 ≤ ‖T - 1‖ → 1 + δ ≤ ‖T‖ := by
  obtain ⟨δ, hδ, hrig⟩ := NormedSpace.exists_one_add_lt_norm_of_isShadyInCodim hk hc hshady
  refine ⟨δ, hδ, fun T hfix hdiff ↦ hrig T (hn ▸ hfix) hdiff⟩

/-- **Fixed-point operator rigidity (algebraic linear maps).** Given `k ≥ 1`, `c > 1`, and a
finite-dimensional `c`-shady real normed space `X` of dimension `n`, there exists `δ > 0` such
that every linear map `T : X →ₗ[ℝ] X` with `dim (ker (T - id)) ≥ (n : ℤ) - k` and `‖T - I‖ ≥ 1`
satisfies `‖T‖ ≥ 1 + δ`. -/
theorem lemma_fix_linearMap {k n : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 1 < c) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hn : Module.finrank ℝ X = n) (hshady : NormedSpace.IsShadyInCodim c k X) :
    ∃ δ > 0, ∀ T : X →ₗ[ℝ] X,
      (n : ℤ) - k ≤ Module.finrank ℝ (LinearMap.ker (T - LinearMap.id)) →
      1 ≤ ‖T.toContinuousLinearMap - 1‖ → 1 + δ ≤ ‖T.toContinuousLinearMap‖ := by
  obtain ⟨δ, hδ, hrig⟩ := lemma_fix hk hc hn hshady
  refine ⟨δ, hδ, fun T hfix hdiff ↦ hrig T.toContinuousLinearMap ?_ hdiff⟩
  have hker : LinearMap.ker (T.toContinuousLinearMap - 1).toLinearMap =
      LinearMap.ker (T - LinearMap.id) := by
    ext x
    rfl
  rwa [hker]

/-- **Uniform codimension-`k` shadiness transfer (`1`-complemented formulation).** Let `k ≥ 1` and
let `V : Fin m → Type*` be finite-dimensional real normed spaces with `dim (V i) ≥ k + 2`, each
shady in codimension `k`. Then there exists `c > 1` (depending only on `k`, `m`, `V`) such that
every `n`-dimensional real normed space `X` (`n ≥ k + 2`) in which every nonzero `x ∈ X` lies in a
`1`-complemented subspace linearly isometric to some `V i` is `c`-shady in codimension `k`. -/
theorem lemma_shady_transfer {k m : ℕ} (hk : 1 ≤ k) (V : Fin m → Type*)
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
    (hdimV : ∀ i, k + 2 ≤ Module.finrank ℝ (V i))
    (hshadyV : ∀ i, ∃ c > 1, NormedSpace.IsShadyInCodim c k (V i)) :
    ∃ c : ℝ, 1 < c ∧
      ∀ {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X],
        k + 2 ≤ n → Module.finrank ℝ X = n →
          (∀ x : X, x ≠ 0 → ∃ (i : Fin m) (W : Submodule ℝ X),
            x ∈ W ∧ W.IsOneComplemented ∧ Nonempty (W ≃ₗᵢ[ℝ] V i)) →
          NormedSpace.IsShadyInCodim c k X := by
  obtain ⟨c, hc, htransfer⟩ :=
    NormedSpace.exists_isShadyInCodim_of_forall_isOneComplemented_isometry k hk V hdimV hshadyV
  exact ⟨c, hc, fun hn hdimX hcover ↦ htransfer (hdimX ▸ hn) hcover⟩

/-- **Uniform codimension-`k` shadiness transfer (relative projection constant formulation).**
Variant of `Papers.arxiv_2610_09113.lemma_shady_transfer` expressing the `1`-complementation
hypothesis on each covering subspace `W ⊆ X` as `W.relativeProjectionConstant = 1`. -/
theorem lemma_shady_transfer_relProjConst {k m : ℕ} (hk : 1 ≤ k) (V : Fin m → Type*)
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
    (hdimV : ∀ i, k + 2 ≤ Module.finrank ℝ (V i))
    (hshadyV : ∀ i, ∃ c > 1, NormedSpace.IsShadyInCodim c k (V i)) :
    ∃ c : ℝ, 1 < c ∧
      ∀ {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X],
        k + 2 ≤ n → Module.finrank ℝ X = n →
          (∀ x : X, x ≠ 0 → ∃ (i : Fin m) (W : Submodule ℝ X),
            x ∈ W ∧ W.relativeProjectionConstant = 1 ∧ Nonempty (W ≃ₗᵢ[ℝ] V i)) →
          NormedSpace.IsShadyInCodim c k X := by
  obtain ⟨c, hc, htransfer⟩ :=
    NormedSpace.exists_isShadyInCodim_of_forall_relativeProjectionConstant_eq_one_isometry
      k hk V hdimV hshadyV
  exact ⟨c, hc, fun hn hdimX hcover ↦ htransfer (hdimX ▸ hn) hcover⟩

/-- **Isometric `1`-complemented summands in `ℓ_∞`-direct sums.** For any family `V : Fin m → Type*`
of real normed spaces, every nonzero vector `x` in the `ℓ_∞`-direct sum `PiLp ⊤ V` belongs to a
`1`-complemented subspace `W ⊆ PiLp ⊤ V` with `W.relativeProjectionConstant = 1` that is linearly
isometric to `V i` for some `i : Fin m`. -/
theorem exists_isOneComplemented_summand_piLp_top {m : ℕ} (V : Fin m → Type*)
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {x : PiLp ⊤ V} (hx : x ≠ 0) :
    ∃ (i : Fin m) (W : Submodule ℝ (PiLp ⊤ V)),
      x ∈ W ∧ W.IsOneComplemented ∧ W.relativeProjectionConstant = 1 ∧ Nonempty (W ≃ₗᵢ[ℝ] V i) :=
  NormedSpace.exists_isOneComplemented_linearIsometryEquiv_piLp_top V hx

end SectionTwoLemmas

end Papers.arxiv_2610_09113
