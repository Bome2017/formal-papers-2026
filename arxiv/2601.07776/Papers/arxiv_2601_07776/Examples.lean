module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Casals, "On wall-crossing coordinates
   in Cerf theory", arXiv:2601.07776v1, https://arxiv.org/abs/2601.07776. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07776.ComparisonLemma

/-!
# Explicit Examples of Bruhat Numbers, Cluster Variables, and Continuants

This module formalizes Section 3 (`2_Examples.tex`), Figure 1 (`0_introduction.tex`), and
Remark 2.5(i) (`1_Coordinates.tex`) of `arXiv:2601.07776v1`:
- `§3.1` (`Remark 3.1`): `SL₂(K)` open-Bruhat and Borel factorizations, Bruhat numbers, the
  2-stranded Comparison Lemma, and signed Euler continuants.
- `§3.2` (`β = σ₁σ₂σ₁σ₂σ₁²σ₂²σ₁` at `k = 7`): `∂₇`, `B`, `A₇ = δ`, southwest minors, repaired
  open-Bruhat factorization `∂₇ = U₁ W₀ diag(δ, Δ₂/δ, -Δ₂⁻¹) U₂`, and Bruhat numbers.
- `§3.3` (`β = σ₁σ₂σ₃σ₁σ₃σ₂σ₁σ₃σ₂²σ₁` at `k = 7`): `∂₇`, `B`, `A₇ = δ₃`, southwest minors,
  Bruhat numbers, and a concrete `ℚ`-witness.
- Figure 1 & Remark 2.5(i): 16-crossing braid word and non-polynomiality of `β₂(∂₁(t))`.
-/

public section

namespace Papers.arxiv_2601_07776

open Matrix TauCeti

universe u

section Helpers

private theorem mul_pinningP_apply {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (i : Fin (n - 1)) (w : R) (r c : Fin n) :
    (M * pinningP R n i w) r c =
      if c.val = i.val then -M r ⟨i.val + 1, by omega⟩
      else if c.val = i.val + 1 then M r ⟨i.val, by omega⟩ + w * M r ⟨i.val + 1, by omega⟩
      else M r c := by
  have hlu := lowerStrand_ne_upperStrand i
  change (M * pinningP R n i w) r c =
    if c.val = i.val then -M r (upperStrand i)
    else if c.val = i.val + 1 then M r (lowerStrand i) + w * M r (upperStrand i)
    else M r c
  rw [Matrix.mul_apply]
  split_ifs with h1 h2
  · have hc : c = lowerStrand i := Fin.ext h1
    rw [Finset.sum_eq_single (upperStrand i) (fun k _ hk ↦ by
      by_cases hkl : k = lowerStrand i
      · subst hkl; simp [hc]
      · simp [hc, hkl, hk, hlu]) (by simp)]
    simp [hc, hlu.symm]
  · have hc : c = upperStrand i := Fin.ext h2
    rw [Finset.sum_eq_add (lowerStrand i) (upperStrand i) hlu (fun k _ hk ↦ by
      simp [hc, hlu.symm, hk.1, hk.2, Matrix.one_apply_ne hk.2])
      (by simp) (by simp)]
    simp [hc, hlu.symm]; ring
  · have hn1 : c ≠ lowerStrand i := fun h ↦ h1 (congrArg Fin.val h)
    have hn2 : c ≠ upperStrand i := fun h ↦ h2 (congrArg Fin.val h)
    rw [Finset.sum_eq_single c (fun k _ hk ↦ by
      simp [hn1, hn2, Matrix.one_apply_ne hk]) (by simp)]
    simp [hn1, hn2]

private theorem pinningB_mul_apply {R : Type u} [CommRing R] {n : ℕ} {i : Fin (n - 1)} (w : R)
    (M : Matrix (Fin n) (Fin n) R) (r c : Fin n) :
    (pinningB R n i w * M) r c =
      if r.val = i.val then w * M ⟨i.val, by omega⟩ c - M ⟨i.val + 1, by omega⟩ c
      else if r.val = i.val + 1 then M ⟨i.val, by omega⟩ c
      else M r c := by
  have hlu := lowerStrand_ne_upperStrand i
  change (pinningB R n i w * M) r c =
    if r.val = i.val then w * M (lowerStrand i) c - M (upperStrand i) c
    else if r.val = i.val + 1 then M (lowerStrand i) c
    else M r c
  rw [Matrix.mul_apply]
  split_ifs with h1 h2
  · have hr : r = lowerStrand i := Fin.ext h1
    rw [Finset.sum_eq_add (lowerStrand i) (upperStrand i) hlu (fun k _ hk ↦ by
      simp [hr, hlu, hk.1, hk.2, Matrix.one_apply_ne hk.1.symm])
      (by simp) (by simp)]
    simp [hr, hlu.symm]; ring
  · have hr : r = upperStrand i := Fin.ext h2
    rw [Finset.sum_eq_single (lowerStrand i) (fun k _ hk ↦ by
      by_cases hku : k = upperStrand i
      · subst hku; simp [hr, hlu.symm]
      · simp [hr, hlu.symm, hk, hku, Matrix.one_apply_ne (Ne.symm hku)]) (by simp)]
    simp [hr, hlu.symm]
  · have hn1 : r ≠ lowerStrand i := fun h ↦ h1 (congrArg Fin.val h)
    have hn2 : r ≠ upperStrand i := fun h ↦ h2 (congrArg Fin.val h)
    rw [Finset.sum_eq_single r (fun k _ hk ↦ by
      simp [hn1, hn2, Matrix.one_apply_ne hk.symm]) (by simp)]
    simp [hn1, hn2]

private theorem pinningP_entry {R : Type u} [CommRing R] {n : ℕ} (i : Fin (n - 1)) (w : R)
    (r c : Fin n) :
    pinningP R n i w r c =
      if r.val = i.val ∧ c.val = i.val then 0
      else if r.val = i.val ∧ c.val = i.val + 1 then 1
      else if r.val = i.val + 1 ∧ c.val = i.val then -1
      else if r.val = i.val + 1 ∧ c.val = i.val + 1 then w
      else if r = c then 1 else 0 := by
  simp only [pinningP_apply, Fin.ext_iff, val_lowerStrand, val_upperStrand, Matrix.one_apply]

private theorem pinningB_entry {R : Type u} [CommRing R] {n : ℕ} (i : Fin (n - 1)) (w : R)
    (r c : Fin n) :
    pinningB R n i w r c =
      if r.val = i.val ∧ c.val = i.val then w
      else if r.val = i.val ∧ c.val = i.val + 1 then -1
      else if r.val = i.val + 1 ∧ c.val = i.val then 1
      else if r.val = i.val + 1 ∧ c.val = i.val + 1 then 0
      else if r = c then 1 else 0 := by
  simp only [pinningB_apply, Fin.ext_iff, val_lowerStrand, val_upperStrand, Matrix.one_apply]

private theorem nwMinor_eq_of_eq {R : Type u} [CommRing R] {n m₁ m₂ : ℕ}
    (h : m₁ = m₂) (h₁ : m₁ ≤ n) (h₂ : m₂ ≤ n) (M : Matrix (Fin n) (Fin n) R) :
    nwMinor m₁ h₁ M = nwMinor m₂ h₂ M := by
  subst h; rfl

private theorem braidMatrix_congr {R : Type u} [CommRing R] {n : ℕ}
    {β₁ β₂ : PositiveBraidWord n} (h : β₁ = β₂) (z₁ : Fin β₁.length → R)
    (z₂ : Fin β₂.length → R) (hz : ∀ j : Fin β₁.length, z₁ j = z₂ ⟨j.val, h ▸ j.isLt⟩) :
    braidMatrix R β₁ z₁ = braidMatrix R β₂ z₂ := by
  subst h; congr 1; exact funext hz

private theorem differentialMatrix_congr {R : Type u} [CommRing R] {n : ℕ}
    {β₁ β₂ : PositiveBraidWord n} (h : β₁ = β₂) (z₁ : Fin β₁.length → R)
    (z₂ : Fin β₂.length → R) (hz : ∀ j : Fin β₁.length, z₁ j = z₂ ⟨j.val, h ▸ j.isLt⟩) :
    differentialMatrix R β₁ z₁ = differentialMatrix R β₂ z₂ := by
  subst h; congr 1; exact funext hz

private theorem swMinor_fin3_1 {R : Type u} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    swMinor 1 (by decide) M = M 2 0 := by
  rw [swMinor_def, Matrix.det_fin_one, Matrix.submatrix_apply]; rfl

private theorem swMinor_fin3_2 {R : Type u} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    swMinor 2 (by decide) M = M 1 0 * M 2 1 - M 1 1 * M 2 0 := by
  rw [swMinor_def, Matrix.det_fin_two]; rfl

private theorem swMinor_fin4_1 {R : Type u} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    swMinor 1 (by decide) M = M 3 0 := by
  rw [swMinor_def, Matrix.det_fin_one, Matrix.submatrix_apply]; rfl

private theorem swMinor_fin4_2 {R : Type u} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    swMinor 2 (by decide) M = M 2 0 * M 3 1 - M 2 1 * M 3 0 := by
  rw [swMinor_def, Matrix.det_fin_two]; rfl

private theorem swMinor_fin4_3 {R : Type u} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    swMinor 3 (by decide) M =
      M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 -
        M 1 2 * M 2 1 * M 3 0 + M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 := by
  rw [swMinor_def, Matrix.det_fin_three]
  change M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 +
      M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0 = _
  ring

private theorem nwMinor_fin3_2 {R : Type u} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    nwMinor 2 (by decide) M = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
  rw [nwMinor_def, Matrix.det_fin_two]; rfl

private theorem nwMinor_fin4_1 {R : Type u} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    nwMinor 1 (by decide) M = M 0 0 := by
  rw [nwMinor_def, Matrix.det_fin_one, Matrix.submatrix_apply]; rfl

private noncomputable def toUpperUnitriangularGroup {K : Type u} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hM : M.IsUpperUnitriangular) :
    upperUnitriangularGroup (Fin n) K :=
  ⟨hM.toGL, UpperUnitriangularGroup.mem_iff.mpr (by rw [IsUpperUnitriangular.coe_toGL]; exact hM)⟩

private theorem coe_toUpperUnitriangularGroup {K : Type u} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hM : M.IsUpperUnitriangular) :
    ((toUpperUnitriangularGroup M hM : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = M :=
  IsUpperUnitriangular.coe_toGL hM

private theorem isUpperUnitriangular_fin3 {K : Type u} [Field K] (a b c : K) :
    (!![(1 : K), a, b; 0, 1, c; 0, 0, 1]).IsUpperUnitriangular := by
  refine (Matrix.isUpperUnitriangular_def _).mpr ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · fin_cases i <;> simp

private theorem openBruhatProd_apply {K : Type u} [Field K] {n : ℕ}
    (U₁ : upperUnitriangularGroup (Fin n) K) (d : Fin n → Kˣ)
    (U₂ : upperUnitriangularGroup (Fin n) K) (r c : Fin n) :
    (((U₁ : GL (Fin n) K) * permutationGL (k := K) Fin.revPerm * diagGL d *
        (U₂ : GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) r c =
      ∑ k : Fin n, ((U₁ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) r (Fin.rev k) * (d k : K) *
        ((U₂ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) k c := by
  have hW : (permutationGL (k := K) (Fin.revPerm : Equiv.Perm (Fin n)) :
      Matrix (Fin n) (Fin n) K) = longestUnsigned K n := by
    rw [permutationGL_coe, Equiv.Perm.inv_def, Fin.revPerm_symm]
    exact (longestUnsigned_eq_permMatrix (R := K) n).symm
  rw [Units.val_mul, Units.val_mul, Units.val_mul, hW, diagGL_coe, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal, mul_longestUnsigned_apply]

end Helpers

/-! ### Section 3.1: The 2-stranded case `β = σ₁^l` and `SL₂` Bruhat factorizations -/

section TwoStranded

variable {K : Type u} [Field K]

/-- Elementary upper-unitriangular `2 × 2` matrix `[[1, x], [0, 1]]` in
`upperUnitriangularGroup (Fin 2) K`. -/
def sl2Unipotent (x : K) : upperUnitriangularGroup (Fin 2) K :=
  ⟨pinningXGL 2 0 x, UpperUnitriangularGroup.mem_iff.mpr
    (by rw [coe_pinningXGL]; exact pinningX_isUpperUnitriangular 2 0 x)⟩

/-- Matrix entries of `sl2Unipotent x`. -/
@[simp]
theorem coe_sl2Unipotent (x : K) :
    ((sl2Unipotent x : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = !![1, x; 0, 1] := by
  change ((pinningXGL 2 0 x : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = _
  rw [coe_pinningXGL]
  ext r c
  fin_cases r <;> fin_cases c <;> simp [pinningX_apply, Fin.ext_iff]

/-- Explicit open-Bruhat factorization in `SL₂(K)` for `g = [[a, b], [c, d]]` with `c ≠ 0`
(`2_Examples.tex`, eq. `(3.1)`): `[[1, a/c], [0, 1]] · W₀ · diag(c, -c⁻¹) · [[1, d/c], [0, 1]]`. -/
theorem sl2_openBruhat_factorization (g : SpecialLinearGroup (Fin 2) K)
    (hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0) :
    let a := (g : Matrix (Fin 2) (Fin 2) K) 0 0
    let c := (g : Matrix (Fin 2) (Fin 2) K) 1 0
    let d := (g : Matrix (Fin 2) (Fin 2) K) 1 1
    (g : GL (Fin 2) K) =
      (sl2Unipotent (a / c) : GL (Fin 2) K) * permutationGL (k := K) Fin.revPerm *
        diagGL ![Units.mk0 c hc, -Units.mk0 c⁻¹ (inv_ne_zero hc)] *
        (sl2Unipotent (d / c) : GL (Fin 2) K) := by
  dsimp only
  have hdet : (g : Matrix (Fin 2) (Fin 2) K).det = 1 := g.prop
  rw [Matrix.det_fin_two] at hdet
  have hprod : (g : Matrix (Fin 2) (Fin 2) K) 0 1 * (g : Matrix (Fin 2) (Fin 2) K) 1 0 =
      (g : Matrix (Fin 2) (Fin 2) K) 0 0 * (g : Matrix (Fin 2) (Fin 2) K) 1 1 - 1 := by
    linear_combination -hdet
  apply Units.ext
  ext r c'
  change (g : Matrix (Fin 2) (Fin 2) K) r c' = _
  rw [openBruhatProd_apply, Fin.sum_univ_two]
  fin_cases r <;> fin_cases c' <;> simp [coe_sl2Unipotent, Fin.rev]
  · field_simp
  · field_simp; rw [hprod]; ring
  · field_simp

/-- Any `g ∈ SL₂(K)` with `g 1 0 ≠ 0` lies in `U w₀ T U`, with Bruhat numbers `β₁(g) = g 1 0`
and `β₂(g) = -(g 1 0)⁻¹` (`2_Examples.tex`, eq. `(3.1)`). -/
theorem sl2_inOpenBruhatCell_and_bruhatNumbers (g : SpecialLinearGroup (Fin 2) K)
    (hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0) :
    InOpenBruhatCell (g : GL (Fin 2) K) ∧
      bruhatNumber (g : GL (Fin 2) K) 0 = (g : Matrix (Fin 2) (Fin 2) K) 1 0 ∧
      bruhatNumber (g : GL (Fin 2) K) 1 = -((g : Matrix (Fin 2) (Fin 2) K) 1 0)⁻¹ := by
  have hfac := sl2_openBruhat_factorization g hc
  dsimp only at hfac
  refine ⟨(inOpenBruhatCell_def _).mpr ⟨_, _, _, hfac⟩, ?_, ?_⟩ <;>
    rw [hfac, bruhatNumber_spec] <;> simp

/-- Explicit Borel factorization in `SL₂(K)` for `g = [[a, b], [0, d]]` (`2_Examples.tex`,
eq. `(3.2)`): `g = diag(a, a⁻¹) · [[1, b/a], [0, 1]]`, and `g ∉ U w₀ T U`. -/
theorem sl2_borel_factorization (g : SpecialLinearGroup (Fin 2) K)
    (hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0) :
    ∃ (ha : (g : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0),
      (g : GL (Fin 2) K) =
        diagGL ![Units.mk0 ((g : Matrix (Fin 2) (Fin 2) K) 0 0) ha,
          Units.mk0 ((g : Matrix (Fin 2) (Fin 2) K) 0 0)⁻¹ (inv_ne_zero ha)] *
          (sl2Unipotent ((g : Matrix (Fin 2) (Fin 2) K) 0 1 /
            (g : Matrix (Fin 2) (Fin 2) K) 0 0) : GL (Fin 2) K) ∧
      ¬ InOpenBruhatCell (g : GL (Fin 2) K) := by
  have hdet : (g : Matrix (Fin 2) (Fin 2) K).det = 1 := g.prop
  rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
  have ha : (g : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  refine ⟨ha, ?_, ?_⟩
  · apply Units.ext
    ext r c'
    change (g : Matrix (Fin 2) (Fin 2) K) r c' = _
    rw [Units.val_mul, diagGL_coe, coe_sl2Unipotent, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c'
    · simp
    · simpa using (mul_div_cancel₀ ((g : Matrix (Fin 2) (Fin 2) K) 0 1) ha).symm
    · simp [hc]
    · simpa using eq_inv_of_mul_eq_one_right hdet
  · intro hopen
    have hne := (inOpenBruhatCell_iff_forall_swMinor_ne_zero (g : GL (Fin 2) K)).mp hopen 1
      (by decide)
    apply hne
    rw [swMinor_def, Matrix.det_fin_one, Matrix.submatrix_apply]
    change (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
    exact hc

/-- The 2-stranded positive braid word `β = σ₁^l` on `2` strands (`2_Examples.tex`, §3.1). -/
abbrev twoStrandWord (l : ℕ) : PositiveBraidWord 2 := List.replicate l 0

theorem twoStrandWord_def (l : ℕ) : twoStrandWord l = List.replicate l 0 := rfl

theorem length_twoStrandWord (l : ℕ) : (twoStrandWord l).length = l := List.length_replicate

/-- For `β = σ₁^l` (`n = 2`), `A_{k+1}(z) = -(∂_{k+1}(z))_{1, 0} = (∂_{k+1}^{Ex2.1}(z))_{1, 0}`,
and when `(∂_{k+1})_{1, 0} ≠ 0`, `∂_{k+1}(z) ∈ U w₀ T U` and `A_{k+1}(z) = -β₁(∂_{k+1}(z))`. -/
theorem twoStrand_comparisonLemma (l : ℕ) (z : Fin (twoStrandWord l).length → K)
    (k : Fin (twoStrandWord l).length) :
    clusterVarEval K (twoStrandWord l) z k =
      -(iteratedDifferential K (twoStrandWord l) z (k.val + 1) 1 0) ∧
    clusterVarEval K (twoStrandWord l) z k =
      iteratedDifferentialEx21 K (twoStrandWord l) z (k.val + 1) 1 0 ∧
    (iteratedDifferential K (twoStrandWord l) z (k.val + 1) 1 0 ≠ 0 →
      InOpenBruhatCell (iteratedDifferentialGL (twoStrandWord l) z (k.val + 1)) ∧
      clusterVarEval K (twoStrandWord l) z k =
        -bruhatNumber (iteratedDifferentialGL (twoStrandWord l) z (k.val + 1)) 0) := by
  have h10 : iteratedDifferential K (twoStrandWord l) z (k.val + 1) 1 0 =
      -clusterVarEval K (twoStrandWord l) z k := by
    have hsw : swMinor 1 (by decide : 1 ≤ 2)
        (iteratedDifferential K (twoStrandWord l) z (k.val + 1)) =
        iteratedDifferential K (twoStrandWord l) z (k.val + 1) 1 0 := by
      rw [swMinor_def, Matrix.det_fin_one, Matrix.submatrix_apply]; rfl
    have hidx : ((twoStrandWord l)[k]).val + 1 = 1 := by simp [Fin.eq_zero]
    rw [← hsw, iteratedDifferential_def, swMinor_mul_longestPinningP,
      seMinor_differentialMatrix_eq_nwMinor_braidMatrix, clusterVarEval_def,
      nwMinor_eq_of_eq hidx _ (by decide : 1 ≤ 2)]
    norm_num
  have hcl : clusterVarEval K (twoStrandWord l) z k =
      -(iteratedDifferential K (twoStrandWord l) z (k.val + 1) 1 0) := by rw [h10, neg_neg]
  have hex : clusterVarEval K (twoStrandWord l) z k =
      iteratedDifferentialEx21 K (twoStrandWord l) z (k.val + 1) 1 0 := by
    have hsm := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 1 0)
      (iteratedDifferential_eq_smul_ex21 (R := K) (twoStrandWord l) z (k.val + 1))
    simp only [Matrix.smul_apply, smul_eq_mul] at hsm
    rw [hcl, hsm, show (-1 : K) ^ (2 - 1) = -1 by norm_num, neg_one_mul, neg_neg]
  refine ⟨hcl, hex, fun hc ↦ ?_⟩
  let gSL : SpecialLinearGroup (Fin 2) K :=
    ⟨iteratedDifferential K (twoStrandWord l) z (k.val + 1), det_iteratedDifferential _ _ _⟩
  obtain ⟨hopen, hb0, _⟩ := sl2_inOpenBruhatCell_and_bruhatNumbers gSL hc
  have hg : (gSL : GL (Fin 2) K) = iteratedDifferentialGL (twoStrandWord l) z (k.val + 1) :=
    Units.ext (by rw [coe_iteratedDifferentialGL]; rfl)
  rw [hg] at hopen hb0
  exact ⟨hopen, by rw [hcl, hb0]⟩

/-- Signed Euler continuants (`[] ↦ 1`, `[x] ↦ x`, `x :: y :: xs ↦ x · K(y :: xs) - K(xs)`),
computing `A_{k+1}(z)` in the 2-stranded case (`2_Examples.tex`, Remark 3.1). -/
@[expose] def eulerContinuant {R : Type u} [CommRing R] : List R → R
  | [] => 1
  | [x] => x
  | x :: y :: xs => x * eulerContinuant (y :: xs) - eulerContinuant xs

@[simp] theorem eulerContinuant_nil {R : Type u} [CommRing R] :
    eulerContinuant ([] : List R) = 1 := rfl
@[simp] theorem eulerContinuant_singleton {R : Type u} [CommRing R] (x : R) :
    eulerContinuant [x] = x := rfl
@[simp] theorem eulerContinuant_cons_cons {R : Type u} [CommRing R] (x y : R) (xs : List R) :
    eulerContinuant (x :: y :: xs) = x * eulerContinuant (y :: xs) - eulerContinuant xs := rfl

private theorem braidMatrix_twoStrandWord_entries {R : Type u} [CommRing R] :
    ∀ (m : ℕ) (w : Fin (m + 1) → R),
      braidMatrix R (twoStrandWord (m + 1)) (w ∘ Fin.cast (length_twoStrandWord (m + 1))) 0 0 =
        eulerContinuant (List.ofFn w) ∧
      braidMatrix R (twoStrandWord (m + 1)) (w ∘ Fin.cast (length_twoStrandWord (m + 1))) 1 0 =
        eulerContinuant (List.ofFn fun j : Fin m ↦ w j.succ)
  | 0, w => by
    have h1 : twoStrandWord 1 = [(0 : Fin 1)] := rfl
    rw [braidMatrix_congr h1 (w ∘ Fin.cast (length_twoStrandWord 1)) w (fun _ ↦ rfl),
      braidMatrix_cons, braidMatrix_nil, Matrix.mul_one]
    simp [Fin.ext_iff, List.ofFn_succ]
  | m + 1, w => by
    have hcons : twoStrandWord (m + 2) = 0 :: twoStrandWord (m + 1) := List.replicate_succ
    obtain ⟨h0, h1⟩ := braidMatrix_twoStrandWord_entries m (fun j ↦ w j.succ)
    let w' : Fin (0 :: twoStrandWord (m + 1)).length → R :=
      fun j ↦ w ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (by rw [← hcons, length_twoStrandWord])⟩
    rw [braidMatrix_congr hcons (w ∘ Fin.cast (length_twoStrandWord (m + 2))) w' (fun _ ↦ rfl),
      braidMatrix_cons, pinningB_mul_apply, pinningB_mul_apply]
    have htl : (fun j : Fin (twoStrandWord (m + 1)).length ↦ w' j.succ) =
        (fun i ↦ w i.succ) ∘ Fin.cast (length_twoStrandWord (m + 1)) := rfl
    rw [htl, show w' 0 = w 0 from rfl]
    constructor
    · simp only [Fin.val_zero, ↓reduceIte, Fin.mk_zero, Nat.zero_add,
        Fin.mk_one, h0, h1, List.ofFn_succ, eulerContinuant_cons_cons]
    · simp only [Fin.val_one, Fin.val_zero, Nat.one_ne_zero, ↓reduceIte, Fin.mk_zero, h0]

/-- **Remark 3.1 (`2_Examples.tex`)**: for `β = σ₁^l`, `A_{k+1}(z) = eulerContinuant [z₀, …, z_k]`.
-/
theorem twoStrand_clusterVar_eq_eulerContinuant {R : Type u} [CommRing R] (l : ℕ)
    (z : Fin (twoStrandWord l).length → R) (k : Fin (twoStrandWord l).length) :
    clusterVarEval R (twoStrandWord l) z k =
      eulerContinuant (List.ofFn fun j : Fin (k.val + 1) ↦
        z ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩) := by
  have hk : k.val + 1 ≤ l := Nat.lt_of_lt_of_eq k.isLt (length_twoStrandWord l)
  have htake : (twoStrandWord l).take (k.val + 1) = twoStrandWord (k.val + 1) := by
    change (List.replicate l (0 : Fin 1)).take (k.val + 1) = List.replicate (k.val + 1) 0
    rw [List.take_replicate, min_eq_left hk]
  have hidx : ((twoStrandWord l)[k]).val + 1 = 1 := by simp [Fin.eq_zero]
  let w : Fin (k.val + 1) → R := fun j ↦ z ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩
  have hmat := braidMatrix_congr htake
    (takeCoords R z ((twoStrandWord l).take (k.val + 1)).length
      (List.length_take.le.trans (Nat.min_le_right _ _)))
    (w ∘ Fin.cast (length_twoStrandWord (k.val + 1))) (fun j ↦ by simp [takeCoords_apply, w])
  rw [clusterVarEval_def, nwMinor_eq_of_eq hidx _ (by decide : 1 ≤ 2), nwMinor_def,
    Matrix.det_fin_one, Matrix.submatrix_apply, hmat]
  exact (braidMatrix_twoStrandWord_entries k.val w).1

end TwoStranded

/-! ### Section 3.2: The 3-stranded example `β = σ₁σ₂σ₁σ₂σ₁²σ₂²σ₁` at `k = 7` -/

section ThreeStranded

/-- The 3-stranded braid word `β = σ₁σ₂σ₁σ₂σ₁²σ₂²σ₁` of length `9` (`2_Examples.tex`, §3.2). -/
abbrev threeStrandWord : PositiveBraidWord 3 := [0, 1, 0, 1, 0, 0, 1, 1, 0]

theorem threeStrandWord_def : threeStrandWord = [0, 1, 0, 1, 0, 0, 1, 1, 0] := rfl

/-- Cluster polynomial `δ = -z₅z₆z₂ + z₄z₇z₂ + z₂ + z₆ - z₃z₇` (`2_Examples.tex:88`). -/
def threeStrandDelta {R : Type u} [CommRing R] (z : Fin 9 → R) : R :=
  -z 4 * z 5 * z 1 + z 3 * z 6 * z 1 + z 1 + z 5 - z 2 * z 6

theorem threeStrandDelta_def {R : Type u} [CommRing R] (z : Fin 9 → R) :
    threeStrandDelta z = -z 4 * z 5 * z 1 + z 3 * z 6 * z 1 + z 1 + z 5 - z 2 * z 6 := by
  rw [threeStrandDelta]

/-- Minor numerator `Δ₂ = z₅z₆z₂ - z₂ + z₁z₃ + z₁z₄z₆ - z₁z₃z₅z₆ - z₆` (`2_Examples.tex:100`). -/
def threeStrandDelta2 {R : Type u} [CommRing R] (z : Fin 9 → R) : R :=
  z 4 * z 5 * z 1 - z 1 + z 0 * z 2 + z 0 * z 3 * z 5 - z 0 * z 2 * z 4 * z 5 - z 5

theorem threeStrandDelta2_def {R : Type u} [CommRing R] (z : Fin 9 → R) :
    threeStrandDelta2 z =
      z 4 * z 5 * z 1 - z 1 + z 0 * z 2 + z 0 * z 3 * z 5 - z 0 * z 2 * z 4 * z 5 - z 5 := by
  rw [threeStrandDelta2]

/-- Explicit formula for the Morse differential `∂₇` in Section 3.2 (`2_Examples.tex:82-86`). -/
theorem threeStrandDifferential7_eq {R : Type u} [CommRing R] (z : Fin 9 → R) :
    iteratedDifferential R threeStrandWord z 7 =
      !![z 1 * z 4 - 1, z 0 * z 4, z 4;
         z 1 * z 3 - z 2, z 0 * z 3 - 1, z 3;
         z 1 - (z 1 * z 4 - 1) * z 5 + (z 1 * z 3 - z 2) * z 6,
           -z 4 * z 5 * z 0 + z 0 - (1 - z 0 * z 3) * z 6, -z 4 * z 5 + z 3 * z 6 + 1] := by
  have htake : threeStrandWord.take 7 = [0, 1, 0, 1, 0, 0, 1] := rfl
  let w : Fin ([0, 1, 0, 1, 0, 0, 1] : PositiveBraidWord 3).length → R :=
    fun j ↦ z ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩
  have hdm := differentialMatrix_congr (R := R) htake
    (takeCoords R z (threeStrandWord.take 7).length
      (List.length_take.le.trans (Nat.min_le_right _ _))) w (fun _ ↦ rfl)
  rw [iteratedDifferential_def, hdm]
  simp only [differentialMatrix_cons, differentialMatrix_nil, Matrix.one_mul]
  ext r c
  rw [mul_longestPinningP_apply]
  fin_cases r <;> fin_cases c <;>
    simp [w, mul_pinningP_apply, Fin.ext_iff] <;> ring

/-- Explicit formula for `B_{β≤7}(z₁, …, z₇)` in Section 3.2 (`2_Examples.tex:115-119`). -/
theorem threeStrandBraidMatrix7_eq {R : Type u} [CommRing R] (z : Fin 9 → R) :
    braidMatrix R (threeStrandWord.take 7)
        (takeCoords R z (threeStrandWord.take 7).length
          (List.length_take.le.trans (Nat.min_le_right _ _))) =
      !![z 1 - z 0 * z 2 + (-z 1 * z 4 + z 0 * (z 2 * z 4 - z 3) + 1) * z 5,
           z 0 + (z 1 * z 4 + z 0 * (z 3 - z 2 * z 4) - 1) * z 6,
           -z 1 * z 4 + z 0 * (z 2 * z 4 - z 3) + 1;
         z 2 * (z 4 * z 5 - 1) - z 3 * z 5, (z 3 - z 2 * z 4) * z 6 + 1, z 2 * z 4 - z 3;
         z 4 * z 5 - 1, -z 4 * z 6, z 4] := by
  have htake : threeStrandWord.take 7 = [0, 1, 0, 1, 0, 0, 1] := rfl
  let w : Fin ([0, 1, 0, 1, 0, 0, 1] : PositiveBraidWord 3).length → R :=
    fun j ↦ z ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩
  have hbm := braidMatrix_congr htake
    (takeCoords R z (threeStrandWord.take 7).length
      (List.length_take.le.trans (Nat.min_le_right _ _))) w (fun _ ↦ rfl)
  rw [hbm]
  simp only [braidMatrix_cons, braidMatrix_nil, Matrix.mul_one]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [w, pinningB_mul_apply, Fin.ext_iff] <;> ring

/-- The 7th initial cluster variable `A₇(z₁, …, z₇)` for `threeStrandWord` equals `δ`. -/
theorem threeStrand_clusterVar7_eq_delta {R : Type u} [CommRing R] (z : Fin 9 → R) :
    clusterVarEval R threeStrandWord z ⟨6, by decide⟩ = threeStrandDelta z := by
  rw [clusterVarEval_def, nwMinor_eq_of_eq (by decide) _ (by decide : 2 ≤ 3),
    threeStrandBraidMatrix7_eq, nwMinor_fin3_2, threeStrandDelta_def]
  simp; ring

/-- First two southwest minors of `∂₇` in Section 3.2: `Δ^sw_1(∂₇) = δ` and `Δ^sw_2(∂₇) = -Δ₂`. -/
theorem threeStrand_swMinors7 {R : Type u} [CommRing R] (z : Fin 9 → R) :
    swMinor 1 (by decide) (iteratedDifferential R threeStrandWord z 7) = threeStrandDelta z ∧
    swMinor 2 (by decide) (iteratedDifferential R threeStrandWord z 7) = -threeStrandDelta2 z := by
  refine ⟨?_, ?_⟩
  · rw [swMinor_fin3_1, threeStrandDifferential7_eq, threeStrandDelta_def]; simp; ring
  · rw [swMinor_fin3_2, threeStrandDifferential7_eq, threeStrandDelta2_def]; simp; ring

/-- Repaired open-Bruhat factorization `∂₇ = U₁ · W₀ · diag(δ, Δ₂/δ, -Δ₂⁻¹) · U₂` in Section 3.2
(correcting the misplaced `δ⁻¹` scalars and signs in `2_Examples.tex:90-110`). -/
theorem threeStrand_repaired_bruhat_factorization {K : Type u} [Field K] (z : Fin 9 → K)
    (h1 : threeStrandDelta z ≠ 0) (h2 : threeStrandDelta2 z ≠ 0) :
    let δ := threeStrandDelta z
    let Δ₂ := threeStrandDelta2 z
    ∃ U₁ U₂ : upperUnitriangularGroup (Fin 3) K,
      ((U₁ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) =
        !![1, ((z 1 * z 4 - 1) * z 6 + z 0 * (z 3 * z 6 - z 2 * z 4 * z 6 + 1)) / Δ₂,
             (z 1 * z 4 - 1) / δ;
           0, 1, (z 1 * z 3 - z 2) / δ; 0, 0, 1] ∧
      ((U₂ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) =
        !![1, (-z 4 * z 5 * z 0 + z 0 - (1 - z 0 * z 3) * z 6) / δ,
             (-z 4 * z 5 + z 3 * z 6 + 1) / δ;
           0, 1, (z 3 * z 5 + z 2 * (1 - z 4 * z 5)) / Δ₂; 0, 0, 1] ∧
      iteratedDifferentialGL threeStrandWord z 7 =
        (U₁ : GL (Fin 3) K) * permutationGL (k := K) Fin.revPerm *
          diagGL ![Units.mk0 δ h1, Units.mk0 (Δ₂ / δ) (div_ne_zero h2 h1),
            -Units.mk0 Δ₂⁻¹ (inv_ne_zero h2)] * (U₂ : GL (Fin 3) K) := by
  dsimp only
  generalize hδ_def : threeStrandDelta z = δ, hΔ₂_def : threeStrandDelta2 z = Δ₂ at h1 h2 ⊢
  let M₁ : Matrix (Fin 3) (Fin 3) K :=
    !![1, ((z 1 * z 4 - 1) * z 6 + z 0 * (z 3 * z 6 - z 2 * z 4 * z 6 + 1)) / Δ₂,
         (z 1 * z 4 - 1) / δ;
       0, 1, (z 1 * z 3 - z 2) / δ; 0, 0, 1]
  let M₂ : Matrix (Fin 3) (Fin 3) K :=
    !![1, (-z 4 * z 5 * z 0 + z 0 - (1 - z 0 * z 3) * z 6) / δ,
         (-z 4 * z 5 + z 3 * z 6 + 1) / δ;
       0, 1, (z 3 * z 5 + z 2 * (1 - z 4 * z 5)) / Δ₂; 0, 0, 1]
  let U₁ := toUpperUnitriangularGroup M₁ (isUpperUnitriangular_fin3 _ _ _)
  let U₂ := toUpperUnitriangularGroup M₂ (isUpperUnitriangular_fin3 _ _ _)
  refine ⟨U₁, U₂, coe_toUpperUnitriangularGroup M₁ _, coe_toUpperUnitriangularGroup M₂ _, ?_⟩
  have hd_val (k : Fin 3) : ((![Units.mk0 δ h1, Units.mk0 (Δ₂ / δ) (div_ne_zero h2 h1),
      -Units.mk0 Δ₂⁻¹ (inv_ne_zero h2)] k : Kˣ) : K) = ![δ, Δ₂ / δ, -Δ₂⁻¹] k := by
    fin_cases k <;> simp
  apply Units.ext
  rw [coe_iteratedDifferentialGL, threeStrandDifferential7_eq]
  ext r c
  rw [openBruhatProd_apply]
  simp_rw [hd_val]
  rw [Fin.sum_univ_three]
  dsimp only [U₁, U₂]
  rw [coe_toUpperUnitriangularGroup, coe_toUpperUnitriangularGroup]
  fin_cases r <;> fin_cases c
  all_goals
    simp [M₁, M₂, Fin.rev]
    field_simp [h1, h2]
  all_goals
    simp only [← hδ_def, ← hΔ₂_def, threeStrandDelta_def, threeStrandDelta2_def]
    ring

/-- On `δ ≠ 0` and `Δ₂ ≠ 0`, `∂₇ ∈ U w₀ T U` with Bruhat numbers `β₁ = δ`, `β₂ = Δ₂ / δ`,
`β₃ = -Δ₂⁻¹`, and `(-1)^{⌊1/2⌋ + 1·2} β₁ = δ` (`2_Examples.tex`, §3.2). -/
theorem threeStrand_bruhatNumbers7 {K : Type u} [Field K] (z : Fin 9 → K)
    (h1 : threeStrandDelta z ≠ 0) (h2 : threeStrandDelta2 z ≠ 0) :
    InOpenBruhatCell (iteratedDifferentialGL threeStrandWord z 7) ∧
    bruhatNumber (iteratedDifferentialGL threeStrandWord z 7) 0 = threeStrandDelta z ∧
    bruhatNumber (iteratedDifferentialGL threeStrandWord z 7) 1 =
      threeStrandDelta2 z / threeStrandDelta z ∧
    bruhatNumber (iteratedDifferentialGL threeStrandWord z 7) 2 = -(threeStrandDelta2 z)⁻¹ ∧
    (-1 : K) ^ (1 / 2 + 1 * 2) *
      ∏ j : Fin 1, bruhatNumber (iteratedDifferentialGL threeStrandWord z 7)
        (nwIdx (by decide : 1 ≤ 3) j) = threeStrandDelta z := by
  obtain ⟨U₁, U₂, _, _, hfac⟩ := threeStrand_repaired_bruhat_factorization z h1 h2
  have hb0 : bruhatNumber (iteratedDifferentialGL threeStrandWord z 7) 0 = threeStrandDelta z := by
    rw [hfac, bruhatNumber_spec]; simp
  refine ⟨(inOpenBruhatCell_def _).mpr ⟨U₁, U₂, _, hfac⟩, hb0, ?_, ?_, ?_⟩
  · rw [hfac, bruhatNumber_spec]; simp
  · rw [hfac, bruhatNumber_spec]; simp
  · rw [Fin.prod_univ_one, show (-1 : K) ^ (1 / 2 + 1 * 2) = 1 by norm_num, one_mul]; exact hb0

/-- Concrete `ℚ`-witness for Section 3.2 at `z = ![0, 1, 0, 0, 0, 0, 0, 0, 0]`. -/
theorem threeStrand_example_openBruhat_witness :
    let z : Fin 9 → ℚ := ![0, 1, 0, 0, 0, 0, 0, 0, 0]
    InOpenBruhatCell (iteratedDifferentialGL threeStrandWord z 7) ∧
    clusterVarEval ℚ threeStrandWord z ⟨6, by decide⟩ = 1 ∧
    bruhatNumber (iteratedDifferentialGL threeStrandWord z 7) 0 = 1 ∧
    bruhatNumber (iteratedDifferentialGL threeStrandWord z 7) 1 = -1 ∧
    bruhatNumber (iteratedDifferentialGL threeStrandWord z 7) 2 = 1 := by
  intro z
  have hd1 : threeStrandDelta z = 1 := by simp [threeStrandDelta_def, z]
  have hd2 : threeStrandDelta2 z = -1 := by simp [threeStrandDelta2_def, z]
  obtain ⟨hopen, hb0, hb1, hb2, _⟩ := threeStrand_bruhatNumbers7 z
    (by rw [hd1]; norm_num) (by rw [hd2]; norm_num)
  refine ⟨hopen, ?_, ?_, ?_, ?_⟩
  · rw [threeStrand_clusterVar7_eq_delta, hd1]
  · rw [hb0, hd1]
  · rw [hb1, hd1, hd2]; norm_num
  · rw [hb2, hd2]; norm_num

end ThreeStranded

/-! ### Section 3.3: The 4-stranded example `β = σ₁σ₂σ₃σ₁σ₃σ₂σ₁σ₃σ₂²σ₁` at `k = 7` -/

section FourStranded

/-- The 4-stranded braid word `β = σ₁σ₂σ₃σ₁σ₃σ₂σ₁σ₃σ₂²σ₁` of length `11` (`§3.3`). -/
abbrev fourStrandWord : PositiveBraidWord 4 := [0, 1, 2, 0, 2, 1, 0, 2, 1, 1, 0]

theorem fourStrandWord_def : fourStrandWord = [0, 1, 2, 0, 2, 1, 0, 2, 1, 1, 0] := rfl

/-- First southwest minor polynomial `δ₁ = 1 - z₃z₅` in Section 3.3 (`2_Examples.tex:136`). -/
def fourStrandDelta1 {R : Type u} [CommRing R] (z : Fin 11 → R) : R := 1 - z 2 * z 4

theorem fourStrandDelta1_def {R : Type u} [CommRing R] (z : Fin 11 → R) :
    fourStrandDelta1 z = 1 - z 2 * z 4 := by rw [fourStrandDelta1]

/-- Second southwest minor polynomial `δ₂ = z₄(1 - z₃z₅) + z₂z₆` (`2_Examples.tex:136`). -/
def fourStrandDelta2 {R : Type u} [CommRing R] (z : Fin 11 → R) : R :=
  z 3 * (1 - z 2 * z 4) + z 1 * z 5

theorem fourStrandDelta2_def {R : Type u} [CommRing R] (z : Fin 11 → R) :
    fourStrandDelta2 z = z 3 * (1 - z 2 * z 4) + z 1 * z 5 := by rw [fourStrandDelta2]

/-- Cluster polynomial `δ₃ = z₃z₅ - z₂z₇ + z₁(z₄z₇ - z₆) - 1` (`2_Examples.tex:136`). -/
def fourStrandDelta3 {R : Type u} [CommRing R] (z : Fin 11 → R) : R :=
  z 2 * z 4 - z 1 * z 6 + z 0 * (z 3 * z 6 - z 5) - 1

theorem fourStrandDelta3_def {R : Type u} [CommRing R] (z : Fin 11 → R) :
    fourStrandDelta3 z = z 2 * z 4 - z 1 * z 6 + z 0 * (z 3 * z 6 - z 5) - 1 := by
  rw [fourStrandDelta3]

/-- Explicit formula for the Morse differential `∂₇` in Section 3.3 (`2_Examples.tex:127-132`). -/
theorem fourStrandDifferential7_eq {R : Type u} [CommRing R] (z : Fin 11 → R) :
    iteratedDifferential R fourStrandWord z 7 =
      !![-z 2, -z 1, -z 0, -1;
         -z 2 * z 6, -z 1 * z 6 - 1, -z 0 * z 6, -z 6;
         -z 2 * z 5, -z 3 - z 1 * z 5, -z 0 * z 5 - 1, -z 5;
         1 - z 2 * z 4, -z 1 * z 4, -z 0 * z 4, -z 4] := by
  have htake : fourStrandWord.take 7 = [0, 1, 2, 0, 2, 1, 0] := rfl
  let w : Fin ([0, 1, 2, 0, 2, 1, 0] : PositiveBraidWord 4).length → R :=
    fun j ↦ z ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩
  have hdm := differentialMatrix_congr (R := R) htake
    (takeCoords R z (fourStrandWord.take 7).length
      (List.length_take.le.trans (Nat.min_le_right _ _))) w (fun _ ↦ rfl)
  rw [iteratedDifferential_def, hdm]
  simp only [differentialMatrix_cons, differentialMatrix_nil, Matrix.one_mul]
  ext r c
  rw [mul_longestPinningP_apply]
  fin_cases r <;> fin_cases c <;>
    simp [w, mul_pinningP_apply, Fin.ext_iff] <;> ring

/-- Explicit formula for `B_{β≤7}(z₁, …, z₇)` in Section 3.3 (`2_Examples.tex:152-157`). -/
theorem fourStrandBraidMatrix7_eq {R : Type u} [CommRing R] (z : Fin 11 → R) :
    braidMatrix R (fourStrandWord.take 7)
        (takeCoords R z (fourStrandWord.take 7).length
          (List.length_take.le.trans (Nat.min_le_right _ _))) =
      !![z 2 * z 4 - z 1 * z 6 + z 0 * (z 3 * z 6 - z 5) - 1, z 1 - z 0 * z 3, z 0, -z 2;
         z 3 * z 6 - z 5, -z 3, 1, 0;
         z 6, -1, 0, 0;
         z 4, 0, 0, -1] := by
  have htake : fourStrandWord.take 7 = [0, 1, 2, 0, 2, 1, 0] := rfl
  let w : Fin ([0, 1, 2, 0, 2, 1, 0] : PositiveBraidWord 4).length → R :=
    fun j ↦ z ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩
  have hbm := braidMatrix_congr htake
    (takeCoords R z (fourStrandWord.take 7).length
      (List.length_take.le.trans (Nat.min_le_right _ _))) w (fun _ ↦ rfl)
  rw [hbm]
  simp only [braidMatrix_cons, braidMatrix_nil, Matrix.mul_one]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [w, pinningB_mul_apply, Fin.ext_iff] <;> ring

/-- The 7th initial cluster variable `A₇(z₁, …, z₇)` for `fourStrandWord` equals `δ₃`. -/
theorem fourStrand_clusterVar7_eq_delta3 {R : Type u} [CommRing R] (z : Fin 11 → R) :
    clusterVarEval R fourStrandWord z ⟨6, by decide⟩ = fourStrandDelta3 z := by
  rw [clusterVarEval_def, nwMinor_eq_of_eq (by decide) _ (by decide : 1 ≤ 4),
    fourStrandBraidMatrix7_eq, nwMinor_fin4_1, fourStrandDelta3_def]
  simp

/-- First three southwest minors of `∂₇` in Section 3.3:
`Δ^sw_1(∂₇) = δ₁`, `Δ^sw_2(∂₇) = δ₂`, and `Δ^sw_3(∂₇) = -δ₃`. -/
theorem fourStrand_swMinors7 {R : Type u} [CommRing R] (z : Fin 11 → R) :
    swMinor 1 (by decide) (iteratedDifferential R fourStrandWord z 7) = fourStrandDelta1 z ∧
    swMinor 2 (by decide) (iteratedDifferential R fourStrandWord z 7) = fourStrandDelta2 z ∧
    swMinor 3 (by decide) (iteratedDifferential R fourStrandWord z 7) = -fourStrandDelta3 z := by
  refine ⟨?_, ?_, ?_⟩
  · rw [swMinor_fin4_1, fourStrandDifferential7_eq, fourStrandDelta1_def]; simp
  · rw [swMinor_fin4_2, fourStrandDifferential7_eq, fourStrandDelta2_def]; simp; ring
  · rw [swMinor_fin4_3, fourStrandDifferential7_eq, fourStrandDelta3_def]; simp; ring

/-- On `δ₁, δ₂, δ₃ ≠ 0`, `∂₇ ∈ U w₀ T U` with Bruhat numbers `β₁ = δ₁`, `β₂ = -δ₂ / δ₁`,
`β₃ = -δ₃ / δ₂`, `β₄ = δ₃⁻¹`, and `(-1)^{⌊3/2⌋ + 3·3} β₁β₂β₃ = δ₃` (`2_Examples.tex`, §3.3). -/
theorem fourStrand_bruhatNumbers7 {K : Type u} [Field K] (z : Fin 11 → K)
    (h1 : fourStrandDelta1 z ≠ 0) (h2 : fourStrandDelta2 z ≠ 0) (h3 : fourStrandDelta3 z ≠ 0) :
    InOpenBruhatCell (iteratedDifferentialGL fourStrandWord z 7) ∧
    bruhatNumber (iteratedDifferentialGL fourStrandWord z 7) 0 = fourStrandDelta1 z ∧
    bruhatNumber (iteratedDifferentialGL fourStrandWord z 7) 1 =
      -fourStrandDelta2 z / fourStrandDelta1 z ∧
    bruhatNumber (iteratedDifferentialGL fourStrandWord z 7) 2 =
      -fourStrandDelta3 z / fourStrandDelta2 z ∧
    bruhatNumber (iteratedDifferentialGL fourStrandWord z 7) 3 = (fourStrandDelta3 z)⁻¹ ∧
    (-1 : K) ^ (3 / 2 + 3 * 3) *
      ∏ j : Fin 3, bruhatNumber (iteratedDifferentialGL fourStrandWord z 7)
        (nwIdx (by decide : 3 ≤ 4) j) = fourStrandDelta3 z := by
  obtain ⟨hsw1, hsw2, hsw3⟩ := fourStrand_swMinors7 (R := K) z
  have hopen : InOpenBruhatCell (iteratedDifferentialGL fourStrandWord z 7) := by
    rw [inOpenBruhatCell_iteratedDifferentialGL_iff]
    intro m hm
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl | rfl | rfl
    · simp
    · rwa [hsw1]
    · rwa [hsw2]
    · rw [hsw3]; exact neg_ne_zero.mpr h3
    · rw [swMinor_self, det_iteratedDifferential]; exact one_ne_zero
  have hb0 : bruhatNumber (iteratedDifferentialGL fourStrandWord z 7) 0 = fourStrandDelta1 z := by
    rw [bruhatNumber_eq_swMinor_div hopen 0]; simp [hsw1]
  have hb1 : bruhatNumber (iteratedDifferentialGL fourStrandWord z 7) 1 =
      -fourStrandDelta2 z / fourStrandDelta1 z := by
    rw [bruhatNumber_eq_swMinor_div hopen 1]; simp [hsw1, hsw2]
  have hb2 : bruhatNumber (iteratedDifferentialGL fourStrandWord z 7) 2 =
      -fourStrandDelta3 z / fourStrandDelta2 z := by
    rw [bruhatNumber_eq_swMinor_div hopen 2]; simp [hsw2, hsw3]
  refine ⟨hopen, hb0, hb1, hb2, ?_, ?_⟩
  · rw [bruhatNumber_eq_swMinor_div hopen 3]
    change (-1 : K) ^ 3 * swMinor 4 (le_refl 4) _ / swMinor 3 (by decide) _ = _
    rw [coe_iteratedDifferentialGL, swMinor_self, det_iteratedDifferential, hsw3]; norm_num
  · rw [Fin.prod_univ_three]
    change (-1 : K) ^ (3 / 2 + 3 * 3) * (bruhatNumber _ 0 * bruhatNumber _ 1 * bruhatNumber _ 2) = _
    rw [hb0, hb1, hb2, show (-1 : K) ^ (3 / 2 + 3 * 3) = 1 by norm_num, one_mul]
    field_simp [h1, h2]

/-- Concrete `ℚ`-witness for Section 3.3 at `z = ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]`. -/
theorem fourStrand_example_openBruhat_witness :
    let z : Fin 11 → ℚ := ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
    InOpenBruhatCell (iteratedDifferentialGL fourStrandWord z 7) ∧
    clusterVarEval ℚ fourStrandWord z ⟨6, by decide⟩ = -1 ∧
    bruhatNumber (iteratedDifferentialGL fourStrandWord z 7) 0 = 1 ∧
    bruhatNumber (iteratedDifferentialGL fourStrandWord z 7) 1 = -1 ∧
    bruhatNumber (iteratedDifferentialGL fourStrandWord z 7) 2 = 1 ∧
    bruhatNumber (iteratedDifferentialGL fourStrandWord z 7) 3 = -1 := by
  intro z
  have hd1 : fourStrandDelta1 z = 1 := by simp [fourStrandDelta1_def, z]
  have hd2 : fourStrandDelta2 z = 1 := by simp [fourStrandDelta2_def, z]
  have hd3 : fourStrandDelta3 z = -1 := by simp [fourStrandDelta3_def, z]
  obtain ⟨hopen, hb0, hb1, hb2, hb3, _⟩ := fourStrand_bruhatNumbers7 z
    (by rw [hd1]; norm_num) (by rw [hd2]; norm_num) (by rw [hd3]; norm_num)
  refine ⟨hopen, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fourStrand_clusterVar7_eq_delta3, hd3]
  · rw [hb0, hd1]
  · rw [hb1, hd1, hd2]; norm_num
  · rw [hb2, hd2, hd3]; norm_num
  · rw [hb3, hd3]; norm_num

end FourStranded

/-! ### Figure 1 and Remark 2.5(i) -/

section Fig1AndRemark25

/-- The 4-stranded positive braid word `(σ₁σ₂σ₃)² σ₁σ₂σ₁σ₃ (σ₁σ₂σ₁)²` from Figure 1. -/
abbrev fig1BraidWord : PositiveBraidWord 4 :=
  [0, 1, 2, 0, 1, 2, 0, 1, 0, 2, 0, 1, 0, 0, 1, 0]

theorem fig1BraidWord_def :
    fig1BraidWord = [0, 1, 2, 0, 1, 2, 0, 1, 0, 2, 0, 1, 0, 0, 1, 0] := rfl

theorem fig1BraidWord_length : fig1BraidWord.length = 16 := rfl

/-- **Remark 2.5(i) (`1_Coordinates.tex`)**: individual Bruhat numbers are genuine rational
functions; for `β = [σ₁]` on `2` strands, `β₂(∂₁(t)) = t⁻¹` is not a polynomial in `t`. -/
theorem remark2_5_bruhatNumber_not_polynomial :
    ¬ ∃ p : MvPolynomial (Fin 1) ℚ, ∀ t : ℚ, t ≠ 0 →
      MvPolynomial.eval ![t] p =
        bruhatNumber (iteratedDifferentialGL ([0] : PositiveBraidWord 2) ![t] 1) 1 := by
  rintro ⟨p, hp⟩
  have hval (t : ℚ) (ht : t ≠ 0) :
      bruhatNumber (iteratedDifferentialGL ([0] : PositiveBraidWord 2) ![t] 1) 1 = t⁻¹ := by
    let gSL : SpecialLinearGroup (Fin 2) ℚ :=
      ⟨iteratedDifferential ℚ ([0] : PositiveBraidWord 2) ![t] 1, det_iteratedDifferential _ _ _⟩
    have hc : (gSL : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = -t := by
      change iteratedDifferential ℚ ([0] : PositiveBraidWord 2) ![t] 1 1 0 = -t
      have hdm : differentialMatrix ℚ (([0] : PositiveBraidWord 2).take 1)
          (takeCoords ℚ ![t] (([0] : PositiveBraidWord 2).take 1).length
            (List.length_take.le.trans (Nat.min_le_right _ _))) =
          differentialMatrix ℚ [0] ![t] :=
        differentialMatrix_congr rfl _ _ (fun j ↦ by fin_cases j; rfl)
      rw [iteratedDifferential_def, mul_longestPinningP_apply, hdm,
        differentialMatrix_cons, differentialMatrix_nil, Matrix.one_mul, pinningP_entry]
      simp
    obtain ⟨_, _, hb1⟩ :=
      sl2_inOpenBruhatCell_and_bruhatNumbers gSL (by rw [hc]; exact neg_ne_zero.mpr ht)
    have hg : (gSL : GL (Fin 2) ℚ) =
        iteratedDifferentialGL ([0] : PositiveBraidWord 2) ![t] 1 :=
      Units.ext (by rw [coe_iteratedDifferentialGL]; rfl)
    rw [← hg, hb1, hc, inv_neg, neg_neg]
  have hq (p₀ : MvPolynomial (Fin 1) ℚ) (t : ℚ) :
      (MvPolynomial.eval₂ Polynomial.C (fun _ : Fin 1 ↦ Polynomial.X) p₀).eval t =
        MvPolynomial.eval ![t] p₀ := by
    induction p₀ using MvPolynomial.induction_on with
    | C a => simp
    | add p₁ p₂ h₁ h₂ => simp [MvPolynomial.eval₂_add, h₁, h₂]
    | mul_X p₁ i h₁ => fin_cases i; simp [MvPolynomial.eval₂_mul, h₁]
  let f : Polynomial ℚ :=
    Polynomial.X * MvPolynomial.eval₂ Polynomial.C (fun _ : Fin 1 ↦ Polynomial.X) p - 1
  have hroot (k : ℕ) : f.IsRoot ((k : ℚ) + 1) := by
    have hne : (k : ℚ) + 1 ≠ 0 := by positivity
    simp only [f, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_one, hq p, hp _ hne, hval _ hne]
    field_simp [hne]; ring
  have hf0 : f = 0 := by
    by_contra hne
    let s : Finset ℚ := (Finset.range (f.natDegree + 1)).image (fun k : ℕ ↦ (k : ℚ) + 1)
    have hcard : s.card = f.natDegree + 1 := by
      rw [Finset.card_image_of_injective _
        (fun a b hab ↦ by exact_mod_cast add_right_cancel hab), Finset.card_range]
    have hle : s.card ≤ f.roots.card := by
      refine le_trans (Finset.card_le_card fun x hx ↦ ?_) (Multiset.toFinset_card_le _)
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hroot k))
    have hdeg := Polynomial.card_roots' f
    omega
  have hev0 := congrArg (Polynomial.eval 0) hf0
  simp [f] at hev0

end Fig1AndRemark25

end Papers.arxiv_2601_07776
