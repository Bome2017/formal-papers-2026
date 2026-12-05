module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhu, "On a Conjecture of D. B.
   Shapiro", arXiv:2606.10391, https://arxiv.org/abs/2606.10391. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_10391/README.md.
-/

public import Papers.arxiv_2606_10391.Defs

/-!
# Restrictions of Composition Formulas and Coordinate Support Lemmas

This module formalizes Section 3 of Jun Zhu's *On a Conjecture of D. B. Shapiro*
(`arXiv:2606.10391`):

- `Papers.arxiv_2606_10391.IsRestriction`: restriction of a composition formula
  `F : ℝ^h × ℝ^{m₁} → ℝ^{m₂}` to subspaces `X ⊆ ℝ^h`, `Y ⊆ ℝ^{m₁}`, `Z ⊆ ℝ^{m₂}` up to
  orthogonal equivalences `α, β, γ`, together with dimension bounds and equivalence invariance.
- `Papers.arxiv_2606_10391.padZeros` and
  `Papers.arxiv_2606_10391.exists_formulaEquiv_restricts_prefix`: extension of orthonormal bases
  of `X, Y, Z` to ambient orthonormal bases so that `F` restricts on prefix coordinates to `f`.
- `Papers.arxiv_2606_10391.bilinCoeff`, `Papers.arxiv_2606_10391.Appears`, and the three
  parts of Lemma 2 (`lemma2_one`, `lemma2_two`, `lemma2_three`) governing monomial occurrences and
  sign-canceling rectangles in extensions of integral composition formulas.

## Main declarations

- `Papers.arxiv_2606_10391.IsRestriction`: subspace restriction up to orthogonal equivalence.
- `Papers.arxiv_2606_10391.exists_formulaEquiv_restricts_prefix`: prefix-coordinate normal form
  for a restriction of a bilinear map.
- `Papers.arxiv_2606_10391.lemma2_one`: unique appearance of `x_i y_j` (`i < r`, `j < s`).
- `Papers.arxiv_2606_10391.lemma2_two`: paired rectangle occurrence and sign cancellation
  `c_{ij} c_{i'j'} = -c_{ij'} c_{i'j}`.
- `Papers.arxiv_2606_10391.lemma2_three`: every coordinate `z_k` contains some `x_i y_j` term
  for each `x_i`.

## Source correspondence

- `On_a_Conjecture_of_Shapiro.tex` (Section 3, lines 136–205):
  - Lines 137–154: `IsRestriction`, `IsRestriction.le_dims`, `IsRestriction.isNormedBilinearMap`.
  - Lines 156–167: `padZeros`, `exists_formulaEquiv_restricts_prefix`, `bilinCoeff`, `Appears`.
  - Lines 169–204 (Lemma 2): `lemma2_one`, `lemma2_two`, `lemma2_three`.

## Formalization Notes

None in this section. (In Lemma 2(2), the statement refers to two distinct terms `x_i y_j` and
`x_{i'} y_{j'}` in `z_k`, formalized explicitly as `(i', j') ≠ (i, j)`.)
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2606_10391

/-! ### Subspace restrictions and orthogonal invariance -/

section RestrictionDef

/-- A bilinear map `f : ℝ^r × ℝ^s → ℝ^n` is a *restriction* of `F : ℝ^h × ℝ^{m₁} → ℝ^{m₂}`
if there exist subspaces `X ⊆ ℝ^h`, `Y ⊆ ℝ^{m₁}`, `Z ⊆ ℝ^{m₂}` and linear isometries
`α : ℝ^r ≃ₗᵢ[ℝ] X`, `β : ℝ^s ≃ₗᵢ[ℝ] Y`, `γ : ℝ^n ≃ₗᵢ[ℝ] Z` satisfying
`(γ (f x y) : ℝ^{m₂}) = F (α x) (β y)` for all `x, y`. -/
def IsRestriction {r s n h m₁ m₂ : ℕ}
    (f : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] EuclideanSpace ℝ (Fin m₁) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m₂)) : Prop :=
  ∃ (X : Submodule ℝ (EuclideanSpace ℝ (Fin h)))
    (Y : Submodule ℝ (EuclideanSpace ℝ (Fin m₁)))
    (Z : Submodule ℝ (EuclideanSpace ℝ (Fin m₂)))
    (α : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] X)
    (β : EuclideanSpace ℝ (Fin s) ≃ₗᵢ[ℝ] Y)
    (γ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] Z),
    ∀ x y, (γ (f x y) : EuclideanSpace ℝ (Fin m₂)) = F (α x) (β y)

/-- Definitional unfolding of `IsRestriction`. -/
theorem isRestriction_def {r s n h m₁ m₂ : ℕ}
    (f : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] EuclideanSpace ℝ (Fin m₁) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m₂)) :
    IsRestriction f F =
      ∃ (X : Submodule ℝ (EuclideanSpace ℝ (Fin h)))
        (Y : Submodule ℝ (EuclideanSpace ℝ (Fin m₁)))
        (Z : Submodule ℝ (EuclideanSpace ℝ (Fin m₂)))
        (α : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] X)
        (β : EuclideanSpace ℝ (Fin s) ≃ₗᵢ[ℝ] Y)
        (γ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] Z),
        ∀ x y, (γ (f x y) : EuclideanSpace ℝ (Fin m₂)) = F (α x) (β y) := rfl

/-- Dimension bounds implied by `IsRestriction f F`. -/
theorem IsRestriction.le_dims {r s n h m₁ m₂ : ℕ}
    {f : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] EuclideanSpace ℝ (Fin m₁) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m₂)}
    (hfF : IsRestriction f F) : r ≤ h ∧ s ≤ m₁ ∧ n ≤ m₂ := by
  rcases hfF with ⟨X, Y, Z, α, β, γ, _⟩
  have hr : r = Module.finrank ℝ X := by
    simpa [finrank_euclideanSpace_fin] using α.toLinearEquiv.finrank_eq
  have hs : s = Module.finrank ℝ Y := by
    simpa [finrank_euclideanSpace_fin] using β.toLinearEquiv.finrank_eq
  have hn : n = Module.finrank ℝ Z := by
    simpa [finrank_euclideanSpace_fin] using γ.toLinearEquiv.finrank_eq
  refine ⟨?_, ?_, ?_⟩
  · rw [hr]
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le X
  · rw [hs]
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le Y
  · rw [hn]
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le Z

/-- A restriction of a normed bilinear map is itself a normed bilinear map. -/
theorem IsRestriction.isNormedBilinearMap {r s n h m₁ m₂ : ℕ}
    {f : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] EuclideanSpace ℝ (Fin m₁) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m₂)}
    (hfF : IsRestriction f F) (hF : IsNormedBilinearMap F) : IsNormedBilinearMap f := by
  rcases hfF with ⟨X, Y, Z, α, β, γ, hcomm⟩
  intro x y
  calc
    ‖f x y‖ = ‖γ (f x y)‖ := (γ.norm_map _).symm
    _ = ‖(γ (f x y) : EuclideanSpace ℝ (Fin m₂))‖ := rfl
    _ = ‖F (α x) (β y)‖ := by rw [hcomm x y]
    _ = ‖(α x : EuclideanSpace ℝ (Fin h))‖ * ‖(β y : EuclideanSpace ℝ (Fin m₁))‖ := hF _ _
    _ = ‖α x‖ * ‖β y‖ := rfl
    _ = ‖x‖ * ‖y‖ := by rw [α.norm_map, β.norm_map]

/-- `IsRestriction` is invariant under `FormulaEquiv` on the left. -/
theorem IsRestriction.formulaEquiv_left {r s n h m₁ m₂ : ℕ}
    {f g : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] EuclideanSpace ℝ (Fin m₁) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m₂)}
    (hfg : FormulaEquiv f g) (hgF : IsRestriction g F) : IsRestriction f F := by
  rcases hfg with ⟨α₁, β₁, γ₁, hcomm1⟩
  rcases hgF with ⟨X, Y, Z, α₂, β₂, γ₂, hcomm2⟩
  refine ⟨X, Y, Z, α₁.symm.trans α₂, β₁.symm.trans β₂, γ₁.symm.trans γ₂, fun x y ↦ ?_⟩
  have h1 := hcomm1 (α₁.symm x) (β₁.symm y)
  simp only [LinearIsometryEquiv.apply_symm_apply] at h1
  have h2 : γ₁.symm (f x y) = g (α₁.symm x) (β₁.symm y) := by
    rw [← h1, LinearIsometryEquiv.symm_apply_apply]
  simp only [LinearIsometryEquiv.trans_apply, h2, hcomm2]

/-- `IsRestriction` is invariant under `FormulaEquiv` on the right. -/
theorem IsRestriction.formulaEquiv_right {r s n h m₁ m₂ : ℕ}
    {f : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)}
    {F G : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] EuclideanSpace ℝ (Fin m₁) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m₂)}
    (hFG : FormulaEquiv F G) (hfF : IsRestriction f F) : IsRestriction f G := by
  rcases hFG with ⟨α₁, β₁, γ₁, hcomm1⟩
  rcases hfF with ⟨X, Y, Z, α₂, β₂, γ₂, hcomm2⟩
  let mapSub : ∀ {d : ℕ} (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
      (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
      S ≃ₗᵢ[ℝ] S.map e.toLinearMap := fun e S ↦
    { toFun := fun v ↦ ⟨e v.1, Submodule.mem_map_of_mem v.2⟩
      invFun := fun w ↦ ⟨e.symm w.1, by
        rcases Submodule.mem_map.mp w.2 with ⟨u, hu, huw⟩
        have : e.symm w.1 = u := by
          rw [← huw]
          exact e.symm_apply_apply u
        rwa [this]⟩
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1)
      map_add' := fun u v ↦ Subtype.ext (e.map_add u.1 v.1)
      map_smul' := fun c v ↦ Subtype.ext (e.map_smul c v.1)
      norm_map' := fun v ↦ e.norm_map v.1 }
  refine ⟨X.map α₁.symm.toLinearMap, Y.map β₁.symm.toLinearMap,
    Z.map γ₁.symm.toLinearMap,
    α₂.trans (mapSub α₁.symm X), β₂.trans (mapSub β₁.symm Y),
    γ₂.trans (mapSub γ₁.symm Z), fun x y ↦ ?_⟩
  change γ₁.symm (γ₂ (f x y)) = G (α₁.symm (α₂ x)) (β₁.symm (β₂ y))
  rw [hcomm2]
  have h := hcomm1 (α₁.symm (α₂ x)) (β₁.symm (β₂ y))
  simp only [LinearIsometryEquiv.apply_symm_apply] at h
  rw [← h, LinearIsometryEquiv.symm_apply_apply]

end RestrictionDef

/-! ### Extending subspace isometries to prefix coordinates -/

section PrefixCoordinates

/-- Zero-padding linear isometry from `ℝ^r` into `ℝ^h` for `r ≤ h`. -/
def padZeros {r h : ℕ} (hr : r ≤ h) :
    EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin h) where
  toFun x := WithLp.toLp 2 fun i ↦ if hi : i.val < r then x ⟨i.val, hi⟩ else 0
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 (fun i : Fin h ↦ if hi : i.val < r then x ⟨i.val, hi⟩ else 0)‖ ^ 2 =
        ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have h1 : ∀ i : Fin h,
          ‖(if hi : i.val < r then x ⟨i.val, hi⟩ else (0 : ℝ))‖ ^ 2 =
            if hi : i.val < r then (x ⟨i.val, hi⟩) ^ 2 else 0 := by
        intro i
        split_ifs with hi
        · simp [Real.norm_eq_abs, sq_abs]
        · simp
      simp_rw [h1]
      have hrw : (∑ i : Fin h,
            if hi : i.val < r then (x ⟨i.val, hi⟩) ^ 2 else (0 : ℝ)) =
          ∑ a : Fin (r + (h - r)),
            if hi : a.val < r then (x ⟨a.val, hi⟩) ^ 2 else (0 : ℝ) :=
        Fintype.sum_equiv (finCongr (Nat.add_sub_of_le hr)).symm _ _ fun _ ↦ rfl
      rw [hrw, Fin.sum_univ_add]
      have hleft : (∑ i : Fin r,
            if hi : (Fin.castAdd (h - r) i).val < r then
              (x ⟨(Fin.castAdd (h - r) i).val, hi⟩) ^ 2 else (0 : ℝ)) =
          ∑ i : Fin r, ‖x i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [i.isLt, Real.norm_eq_abs, sq_abs]
      have hright : (∑ i : Fin (h - r),
            if hi : (Fin.natAdd r i).val < r then
              (x ⟨(Fin.natAdd r i).val, hi⟩) ^ 2 else (0 : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp
      rw [hleft, hright, add_zero]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp]
theorem padZeros_apply_lt {r h : ℕ} (hr : r ≤ h) (x : EuclideanSpace ℝ (Fin r))
    {i : Fin h} (hi : i.val < r) : padZeros hr x i = x ⟨i.val, hi⟩ := by
  change (if hi' : i.val < r then x ⟨i.val, hi'⟩ else 0) = x ⟨i.val, hi⟩
  split_ifs
  rfl

@[simp]
theorem padZeros_apply_ge {r h : ℕ} (hr : r ≤ h) (x : EuclideanSpace ℝ (Fin r))
    {i : Fin h} (hi : r ≤ i.val) : padZeros hr x i = 0 := by
  change (if hi' : i.val < r then x ⟨i.val, hi'⟩ else 0) = 0
  have hnot : ¬ i.val < r := Nat.not_lt.mpr hi
  split_ifs
  rfl

@[simp]
theorem padZeros_stdBasis {r h : ℕ} (hr : r ≤ h) (i : Fin r) :
    padZeros hr (stdBasis r i) = stdBasis h (Fin.castLE hr i) := by
  ext j
  by_cases hj : j.val < r
  · rw [padZeros_apply_lt hr _ hj, stdBasis_apply, stdBasis_apply]
    have heq : (⟨j.val, hj⟩ : Fin r) = i ↔ j = Fin.castLE hr i := by
      simp [Fin.ext_iff]
    simp [heq]
  · rw [padZeros_apply_ge hr _ (Nat.le_of_not_lt hj), stdBasis_apply]
    have hne : j ≠ Fin.castLE hr i := by
      intro hjeq
      apply hj
      rw [hjeq]
      exact i.isLt
    simp [hne]

/-- Extending an isometric equivalence `α : ℝ^r ≃ₗᵢ[ℝ] X` (`X ⊆ ℝ^h`) to an ambient orthogonal
automorphism `α' : ℝ^h ≃ₗᵢ[ℝ] ℝ^h` agreeing with `α` on `padZeros hr`. -/
private lemma exists_linearIsometryEquiv_extends_subspace {r h : ℕ}
    (X : Submodule ℝ (EuclideanSpace ℝ (Fin h)))
    (α : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] X) :
    ∃ (hr : r ≤ h) (α' : EuclideanSpace ℝ (Fin h) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin h)),
      ∀ x, α' (padZeros hr x) = (α x : EuclideanSpace ℝ (Fin h)) := by
  have hr_eq : r = Module.finrank ℝ X := by
    simpa [finrank_euclideanSpace_fin] using α.toLinearEquiv.finrank_eq
  have hr : r ≤ h := by
    rw [hr_eq]
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le X
  let s : Set (Fin h) := {i | i.val < r}
  let v : Fin h → EuclideanSpace ℝ (Fin h) :=
    fun i ↦ if hi : i.val < r then (α (stdBasis r ⟨i.val, hi⟩) : EuclideanSpace ℝ (Fin h)) else 0
  have hv_ortho : Orthonormal ℝ (s.domRestrict v) := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hi : (i : Fin h).val < r := i.2
      change ‖v i‖ = 1
      simp only [v, hi, ↓reduceDIte]
      change ‖α (stdBasis r ⟨(i : Fin h).val, hi⟩)‖ = 1
      rw [α.norm_map, norm_stdBasis]
    · have hi : (i : Fin h).val < r := i.2
      have hj : (j : Fin h).val < r := j.2
      have hne : (⟨(i : Fin h).val, hi⟩ : Fin r) ≠ ⟨(j : Fin h).val, hj⟩ := by
        intro h1
        apply hij
        ext
        simpa using congrArg Fin.val h1
      change ⟪v i, v j⟫ = 0
      simp only [v, hi, hj, ↓reduceDIte]
      change ⟪α (stdBasis r ⟨(i : Fin h).val, hi⟩), α (stdBasis r ⟨(j : Fin h).val, hj⟩)⟫ = 0
      rw [α.inner_map_map, inner_stdBasis_ne hne]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin h)) = Fintype.card (Fin h) := by
    simp
  obtain ⟨b, hb⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq hcard
  refine ⟨hr, b.repr.symm, fun x ↦ ?_⟩
  have hx : x = ∑ i : Fin r, x i • stdBasis r i := by
    ext j
    simp [Finset.sum_apply, stdBasis_apply]
  rw [hx, map_sum, map_sum, map_sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, map_smul, Submodule.coe_smul]
  congr 1
  rw [padZeros_stdBasis]
  have hsingle : stdBasis h (Fin.castLE hr i) = (EuclideanSpace.basisFun (Fin h) ℝ)
      (Fin.castLE hr i) := by
    rw [EuclideanSpace.basisFun_apply]
    rfl
  rw [hsingle]
  have hrepr : b.repr.symm ((EuclideanSpace.basisFun (Fin h) ℝ) (Fin.castLE hr i)) =
      b (Fin.castLE hr i) := by
    have heq : (EuclideanSpace.basisFun (Fin h) ℝ) (Fin.castLE hr i) =
        b.repr (b (Fin.castLE hr i)) := by
      ext j
      simp [OrthonormalBasis.repr_self, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    rw [heq, b.repr.symm_apply_apply]
  rw [hrepr, hb (Fin.castLE hr i) i.isLt]
  simp [v, i.isLt]

/-- If `f` is a restriction of `F`, then `F` is orthogonally equivalent to a map `F'` whose
restriction to the prefix coordinate subspaces is literally `f` (zero-padded). -/
theorem exists_formulaEquiv_restricts_prefix {r s n h m₁ m₂ : ℕ}
    {f : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] EuclideanSpace ℝ (Fin m₁) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m₂)}
    (hfF : IsRestriction f F) :
    ∃ (hr : r ≤ h) (hs : s ≤ m₁) (hn : n ≤ m₂)
      (F' : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] EuclideanSpace ℝ (Fin m₁) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin m₂)),
      FormulaEquiv F F' ∧
        ∀ x y, F' (padZeros hr x) (padZeros hs y) = padZeros hn (f x y) := by
  rcases hfF with ⟨X, Y, Z, α, β, γ, hcomm⟩
  obtain ⟨hr, α', hα'⟩ := exists_linearIsometryEquiv_extends_subspace X α
  obtain ⟨hs, β', hβ'⟩ := exists_linearIsometryEquiv_extends_subspace Y β
  obtain ⟨hn, γ', hγ'⟩ := exists_linearIsometryEquiv_extends_subspace Z γ
  let F' : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] EuclideanSpace ℝ (Fin m₁) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m₂) :=
    LinearMap.mk₂ ℝ (fun x y ↦ γ'.symm (F (α' x) (β' y)))
      (fun x₁ x₂ y ↦ by simp [map_add])
      (fun c x y ↦ by simp [map_smul])
      (fun x y₁ y₂ ↦ by simp [map_add])
      (fun c x y ↦ by simp [map_smul])
  refine ⟨hr, hs, hn, F', ⟨α', β', γ', fun x y ↦ ?_⟩, fun x y ↦ ?_⟩
  · change γ' (γ'.symm (F (α' x) (β' y))) = F (α' x) (β' y)
    exact γ'.apply_symm_apply _
  · change γ'.symm (F (α' (padZeros hr x)) (β' (padZeros hs y))) = padZeros hn (f x y)
    rw [hα' x, hβ' y, ← hcomm x y, ← hγ' (f x y), γ'.symm_apply_apply]

end PrefixCoordinates

/-! ### Coordinate coefficients, term appearances, and Lemma 2 -/

section Lemma2

/-- The coefficient of `x_i y_j` in the `k`-th output coordinate `z_k` of a bilinear map `F`. -/
noncomputable def bilinCoeff {h m₁ m₂ : ℕ}
    (F : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] EuclideanSpace ℝ (Fin m₁) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m₂))
    (i : Fin h) (j : Fin m₁) (k : Fin m₂) : ℝ :=
  F (stdBasis h i) (stdBasis m₁ j) k

/-- Definitional unfolding of `bilinCoeff`. -/
theorem bilinCoeff_def {h m₁ m₂ : ℕ}
    (F : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] EuclideanSpace ℝ (Fin m₁) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m₂))
    (i : Fin h) (j : Fin m₁) (k : Fin m₂) :
    bilinCoeff F i j k = F (stdBasis h i) (stdBasis m₁ j) k := rfl

/-- Evaluation of `F x y` in coordinate `k` in terms of `bilinCoeff F`. -/
theorem bilinCoeff_eval {h m₁ m₂ : ℕ}
    (F : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] EuclideanSpace ℝ (Fin m₁) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m₂))
    (x : EuclideanSpace ℝ (Fin h)) (y : EuclideanSpace ℝ (Fin m₁)) (k : Fin m₂) :
    F x y k = ∑ i : Fin h, ∑ j : Fin m₁, bilinCoeff F i j k * x i * y j := by
  have hx : x = ∑ i : Fin h, x i • stdBasis h i := by
    ext a; simp [Finset.sum_apply, stdBasis_apply]
  have hy : y = ∑ j : Fin m₁, y j • stdBasis m₁ j := by
    ext b; simp [Finset.sum_apply, stdBasis_apply]
  conv_lhs => rw [hx, hy]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m₁)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [bilinCoeff_def]
  ring

/-- `Appears F i j k` means that `x_i y_j` appears in `z_k` with nonzero coefficient. -/
def Appears {h m₁ m₂ : ℕ}
    (F : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] EuclideanSpace ℝ (Fin m₁) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m₂))
    (i : Fin h) (j : Fin m₁) (k : Fin m₂) : Prop :=
  bilinCoeff F i j k ≠ 0

/-- Characterization of `Appears`. -/
theorem appears_iff {h m₁ m₂ : ℕ}
    (F : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] EuclideanSpace ℝ (Fin m₁) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m₂))
    (i : Fin h) (j : Fin m₁) (k : Fin m₂) :
    Appears F i j k ↔ bilinCoeff F i j k ≠ 0 := Iff.rfl

private lemma inner_basis_eq_sum_bilinCoeff {h m₁ m₂ : ℕ}
    (F : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] EuclideanSpace ℝ (Fin m₁) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m₂))
    (i i' : Fin h) (j j' : Fin m₁) :
    ⟪F (stdBasis h i) (stdBasis m₁ j), F (stdBasis h i') (stdBasis m₁ j')⟫ =
      ∑ k : Fin m₂, bilinCoeff F i j k * bilinCoeff F i' j' k := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, bilinCoeff_def, mul_comm]

/-- If `F` restricts on prefix coordinates to an integer composition formula `B`, then every
prefix basis product `x_i y_j` (`i < r`, `j < s`) has its exact integer coefficients in `z_0, ...,
z_{n-1}` and `0` in `z_n, ..., z_{m₂-1}`. -/
lemma bilinCoeff_of_restricts_prefix_int {r s n h m₁ m₂ : ℕ}
    {hr : r ≤ h} {hs : s ≤ m₁} {hn : n ≤ m₂}
    {B : (Fin r → ℤ) →ₗ[ℤ] (Fin s → ℤ) →ₗ[ℤ] (Fin n → ℤ)}
    {F : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] EuclideanSpace ℝ (Fin m₁) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m₂)}
    (hres : ∀ x y, F (padZeros hr x) (padZeros hs y) = padZeros hn (realOfIntBilin B x y))
    (i : Fin h) (hi : i.val < r) (j : Fin m₁) (hj : j.val < s) (k : Fin m₂) :
    bilinCoeff F i j k =
      if hk : k.val < n then
        ((B (Pi.single ⟨i.val, hi⟩ (1 : ℤ)) (Pi.single ⟨j.val, hj⟩ (1 : ℤ)) ⟨k.val, hk⟩ : ℤ) : ℝ)
      else 0 := by
  have hi_eq : stdBasis h i = padZeros hr (stdBasis r ⟨i.val, hi⟩) := by
    rw [padZeros_stdBasis]
    rfl
  have hj_eq : stdBasis m₁ j = padZeros hs (stdBasis s ⟨j.val, hj⟩) := by
    rw [padZeros_stdBasis]
    rfl
  rw [bilinCoeff_def, hi_eq, hj_eq, hres]
  by_cases hk : k.val < n
  · simp only [hk, ↓reduceDIte, padZeros_apply_lt hn _ hk, realOfIntBilin_stdBasis]
  · simp only [hk, ↓reduceDIte, padZeros_apply_ge hn _ (Nat.le_of_not_lt hk)]

/-- **Lemma 2 (1)**: If `F` is a bilinear map extending an `[r, s, n]_ℤ` formula on prefix
coordinates, then every `x_i y_j` with `i < r` and `j < s` appears in a unique `z_k` (with
`k < n` and coefficient `±1`), and does not appear in any other `z_{k'}`. -/
theorem lemma2_one {r s n h m : ℕ}
    {hr : r ≤ h} {hs : s ≤ m} {hn : n ≤ m}
    {B : (Fin r → ℤ) →ₗ[ℤ] (Fin s → ℤ) →ₗ[ℤ] (Fin n → ℤ)}
    (hB : IsIntComposition B)
    {F : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m)}
    (hres : ∀ x y, F (padZeros hr x) (padZeros hs y) = padZeros hn (realOfIntBilin B x y))
    {i : Fin h} (hi : i.val < r) {j : Fin m} (hj : j.val < s) :
    ∃! k : Fin m, Appears F i j k := by
  obtain ⟨⟨k₀, hk₀_ne, hk₀_uniq⟩, hk₀_pm_all⟩ :=
    coeff_pm_one_and_unique_of_isIntComposition hB ⟨i.val, hi⟩ ⟨j.val, hj⟩
  have hk₀_pm := hk₀_pm_all k₀ hk₀_ne
  refine ⟨Fin.castLE hn k₀, ?_, fun k hk ↦ ?_⟩
  · dsimp only
    rw [appears_iff, bilinCoeff_of_restricts_prefix_int hres i hi j hj]
    simp only [Fin.val_castLE, k₀.isLt, ↓reduceDIte]
    have hne : (B (Pi.single ⟨i.val, hi⟩ 1) (Pi.single ⟨j.val, hj⟩ 1) k₀ : ℝ) ≠ 0 := by
      rcases hk₀_pm with h1 | h1 <;> simp [h1]
    simpa [Fin.castLE] using hne
  · dsimp only at hk
    rw [appears_iff, bilinCoeff_of_restricts_prefix_int hres i hi j hj] at hk
    by_cases hkn : k.val < n
    · simp only [hkn, ↓reduceDIte] at hk
      have hne : B (Pi.single ⟨i.val, hi⟩ 1) (Pi.single ⟨j.val, hj⟩ 1) ⟨k.val, hkn⟩ ≠ 0 := by
        exact_mod_cast hk
      have heq := hk₀_uniq ⟨k.val, hkn⟩ hne
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · simp only [hkn, ↓reduceDIte] at hk
      exact absurd rfl hk

/-- Uniqueness form of Lemma 2 (1): if `x_i y_j` (`i < r`, `j < s`) appears in `z_k`, then it
does not appear in any `z_{k'}` with `k' ≠ k` (and has coefficient `±1` in `z_k`). -/
theorem lemma2_one_unique {r s n h m : ℕ}
    {hr : r ≤ h} {hs : s ≤ m} {hn : n ≤ m}
    {B : (Fin r → ℤ) →ₗ[ℤ] (Fin s → ℤ) →ₗ[ℤ] (Fin n → ℤ)}
    (hB : IsIntComposition B)
    {F : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m)}
    (hres : ∀ x y, F (padZeros hr x) (padZeros hs y) = padZeros hn (realOfIntBilin B x y))
    {i : Fin h} (hi : i.val < r) {j : Fin m} (hj : j.val < s)
    {k k' : Fin m} (hk : Appears F i j k) (hk' : Appears F i j k') : k = k' := by
  obtain ⟨k₀, _, huniq⟩ := lemma2_one hB hres hi hj
  exact (huniq k hk).trans (huniq k' hk').symm

/-- Coefficient `±1` property for prefix terms `x_i y_j` (`i < r`, `j < s`). -/
theorem lemma2_one_coeff_pm_one {r s n h m : ℕ}
    {hr : r ≤ h} {hs : s ≤ m} {hn : n ≤ m}
    {B : (Fin r → ℤ) →ₗ[ℤ] (Fin s → ℤ) →ₗ[ℤ] (Fin n → ℤ)}
    (hB : IsIntComposition B)
    {F : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m)}
    (hres : ∀ x y, F (padZeros hr x) (padZeros hs y) = padZeros hn (realOfIntBilin B x y))
    {i : Fin h} (hi : i.val < r) {j : Fin m} (hj : j.val < s)
    {k : Fin m} (hk : Appears F i j k) :
    bilinCoeff F i j k = 1 ∨ bilinCoeff F i j k = -1 := by
  obtain ⟨⟨k₀, hk₀_ne, _⟩, hk₀_pm_all⟩ :=
    coeff_pm_one_and_unique_of_isIntComposition hB ⟨i.val, hi⟩ ⟨j.val, hj⟩
  have hk₀_pm := hk₀_pm_all k₀ hk₀_ne
  have hk_eq : k = Fin.castLE hn k₀ := by
    obtain ⟨k₁, _, huniq⟩ := lemma2_one hB hres hi hj
    have h0 := huniq (Fin.castLE hn k₀) (by
      dsimp only
      rw [appears_iff, bilinCoeff_of_restricts_prefix_int hres i hi j hj]
      simp only [Fin.val_castLE, k₀.isLt, ↓reduceDIte]
      rcases hk₀_pm with h1 | h1 <;> simp [h1])
    exact (huniq k hk).trans h0.symm
  subst hk_eq
  rw [bilinCoeff_of_restricts_prefix_int hres i hi j hj]
  simp only [Fin.val_castLE, k₀.isLt, ↓reduceDIte]
  rcases hk₀_pm with h1 | h1 <;> [left; right] <;> simp [h1]

/-- **Lemma 2 (2)**: If two distinct terms `x_i y_j` (with `i < r`, `j < s`) and `x_{i'} y_{j'}`
(with `i' < r` or `j' < s`) appear in `z_k`, then `x_i y_{j'}` and `x_{i'} y_j` appear together in
a unique `z_{k'}`, and their coefficients satisfy `c_{ij} c_{i'j'} = - c_{ij'} c_{i'j}`. -/
theorem lemma2_two {r s n h m : ℕ}
    {hr : r ≤ h} {hs : s ≤ m} {hn : n ≤ m}
    {B : (Fin r → ℤ) →ₗ[ℤ] (Fin s → ℤ) →ₗ[ℤ] (Fin n → ℤ)}
    (hB : IsIntComposition B)
    {F : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m)}
    (hF : IsNormedBilinearMap F)
    (hres : ∀ x y, F (padZeros hr x) (padZeros hs y) = padZeros hn (realOfIntBilin B x y))
    {i i' : Fin h} {j j' : Fin m} {k : Fin m}
    (hi : i.val < r) (hj : j.val < s)
    (hneq : (i, j) ≠ (i', j')) (hpre : i'.val < r ∨ j'.val < s)
    (h1 : Appears F i j k) (h2 : Appears F i' j' k) :
    (∃! k' : Fin m, Appears F i j' k' ∧ Appears F i' j k') ∧
      ∀ k' : Fin m, Appears F i j' k' → Appears F i' j k' →
        bilinCoeff F i j k * bilinCoeff F i' j' k =
          -(bilinCoeff F i j' k' * bilinCoeff F i' j k') := by
  have hi_ne : i ≠ i' := by
    intro hii'
    subst hii'
    have hjj' : j ≠ j' := fun h ↦ hneq (Prod.ext rfl h)
    have horth := hF.inner_basis_eq_zero_of_ne_right i hjj'
    rw [inner_basis_eq_sum_bilinCoeff] at horth
    have hsingle : (∑ l : Fin m, bilinCoeff F i j l * bilinCoeff F i j' l) =
        bilinCoeff F i j k * bilinCoeff F i j' k := by
      refine Finset.sum_eq_single k (fun l _ hlk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k) h)
      have hl0 : bilinCoeff F i j l = 0 := by
        by_contra hne
        exact hlk (lemma2_one_unique hB hres hi hj hne h1)
      rw [hl0, zero_mul]
    rw [hsingle] at horth
    exact mul_ne_zero h1 h2 horth
  have hj_ne : j ≠ j' := by
    intro hjj'
    subst hjj'
    have horth := hF.inner_basis_eq_zero_of_ne_left hi_ne j
    rw [inner_basis_eq_sum_bilinCoeff] at horth
    have hsingle : (∑ l : Fin m, bilinCoeff F i j l * bilinCoeff F i' j l) =
        bilinCoeff F i j k * bilinCoeff F i' j k := by
      refine Finset.sum_eq_single k (fun l _ hlk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k) h)
      have hl0 : bilinCoeff F i j l = 0 := by
        by_contra hne
        exact hlk (lemma2_one_unique hB hres hi hj hne h1)
      rw [hl0, zero_mul]
    rw [hsingle] at horth
    exact mul_ne_zero h1 h2 horth
  have hskew := hF.inner_basis_add_flip_eq_zero hi_ne hj_ne
  rw [inner_basis_eq_sum_bilinCoeff, inner_basis_eq_sum_bilinCoeff] at hskew
  have hfst : (∑ l : Fin m, bilinCoeff F i j l * bilinCoeff F i' j' l) =
      bilinCoeff F i j k * bilinCoeff F i' j' k := by
    refine Finset.sum_eq_single k (fun l _ hlk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k) h)
    have hl0 : bilinCoeff F i j l = 0 := by
      by_contra hne
      exact hlk (lemma2_one_unique hB hres hi hj hne h1)
    rw [hl0, zero_mul]
  rw [hfst] at hskew
  rcases hpre with hi' | hj'
  · obtain ⟨k', hk', hk'_uniq⟩ := lemma2_one hB hres hi' hj
    have hsnd : (∑ l : Fin m, bilinCoeff F i j' l * bilinCoeff F i' j l) =
        bilinCoeff F i j' k' * bilinCoeff F i' j k' := by
      refine Finset.sum_eq_single k' (fun l _ hlk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k') h)
      have hl0 : bilinCoeff F i' j l = 0 := by
        by_contra hne
        exact hlk (hk'_uniq l hne)
      rw [hl0, mul_zero]
    rw [hsnd] at hskew
    have hprod_ne : bilinCoeff F i j' k' * bilinCoeff F i' j k' ≠ 0 := by
      have hnz : bilinCoeff F i j k * bilinCoeff F i' j' k ≠ 0 := mul_ne_zero h1 h2
      intro h0
      rw [h0, add_zero] at hskew
      exact hnz hskew
    refine ⟨⟨k', ⟨left_ne_zero_of_mul hprod_ne, hk'⟩, fun l ⟨_, hl2⟩ ↦ hk'_uniq l hl2⟩,
      fun l _ hl2 ↦ ?_⟩
    rw [hk'_uniq l hl2]
    linarith
  · obtain ⟨k', hk', hk'_uniq⟩ := lemma2_one hB hres hi hj'
    have hsnd : (∑ l : Fin m, bilinCoeff F i j' l * bilinCoeff F i' j l) =
        bilinCoeff F i j' k' * bilinCoeff F i' j k' := by
      refine Finset.sum_eq_single k' (fun l _ hlk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k') h)
      have hl0 : bilinCoeff F i j' l = 0 := by
        by_contra hne
        exact hlk (hk'_uniq l hne)
      rw [hl0, zero_mul]
    rw [hsnd] at hskew
    have hprod_ne : bilinCoeff F i j' k' * bilinCoeff F i' j k' ≠ 0 := by
      have hnz : bilinCoeff F i j k * bilinCoeff F i' j' k ≠ 0 := mul_ne_zero h1 h2
      intro h0
      rw [h0, add_zero] at hskew
      exact hnz hskew
    refine ⟨⟨k', ⟨hk', right_ne_zero_of_mul hprod_ne⟩, fun l ⟨hl1, _⟩ ↦ hk'_uniq l hl1⟩,
      fun l hl1 _ ↦ ?_⟩
    rw [hk'_uniq l hl1]
    linarith

/-- **Lemma 2 (3)**: For any normed bilinear map `F : ℝ^h × ℝ^m → ℝ^m`, every output coordinate
`z_k` contains a term `x_i y_j` for every `x_i`. -/
theorem lemma2_three {h m : ℕ}
    {F : EuclideanSpace ℝ (Fin h) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m)}
    (hF : IsNormedBilinearMap F) (k : Fin m) (i : Fin h) :
    ∃ j : Fin m, Appears F i j k := by
  let Fx : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := F (stdBasis h i)
  have hFx_inj : Function.Injective Fx := by
    intro y₁ y₂ heq
    have hsub : Fx (y₁ - y₂) = 0 := by
      rw [map_sub, heq, sub_self]
    have hnorm : ‖Fx (y₁ - y₂)‖ = ‖y₁ - y₂‖ := by
      change ‖F (stdBasis h i) (y₁ - y₂)‖ = ‖y₁ - y₂‖
      rw [hF, norm_stdBasis, one_mul]
    rw [hsub, norm_zero] at hnorm
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm.symm)
  have hFx_surj : Function.Surjective Fx := LinearMap.surjective_of_injective hFx_inj
  obtain ⟨y, hy⟩ := hFx_surj (stdBasis m k)
  have hcoord : F (stdBasis h i) y k = 1 := by
    change Fx y k = 1
    rw [hy, stdBasis_apply]
    simp
  have hexp : F (stdBasis h i) y k = ∑ j : Fin m, bilinCoeff F i j k * y j := by
    have hy_sum : y = ∑ j : Fin m, y j • stdBasis m j := by
      ext b; simp [Finset.sum_apply, stdBasis_apply]
    conv_lhs => rw [hy_sum]
    simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      smul_eq_mul, bilinCoeff_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexp] at hcoord
  by_contra hnone
  push Not at hnone
  have hzero : (∑ j : Fin m, bilinCoeff F i j k * y j) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj0 : bilinCoeff F i j k = 0 := by
      simpa [Appears] using hnone j
    rw [hj0, zero_mul]
  rw [hzero] at hcoord
  norm_num at hcoord

end Lemma2

end Papers.arxiv_2606_10391
