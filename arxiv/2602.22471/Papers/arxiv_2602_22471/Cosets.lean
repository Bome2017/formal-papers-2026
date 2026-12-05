module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuhide Matsuda, "Analogue of the theta
   group $\Gamma_\theta$", arXiv:2602.22471, https://arxiv.org/abs/2602.22471v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2602_22471.Basic
public import Mathlib.NumberTheory.ModularForms.Cusps

import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Coset Decompositions and Cusps for `\Gamma_{\theta, 3}` and `\Gamma_{\theta, 4}`

This module formalizes Section 5 of Kazuhide Matsuda, "Analogue of the theta group
$\Gamma_\theta$" (`arXiv:2602.22471v3`), proved under standard Lean axioms.

For level $N = 3$, we construct the 12 explicit representatives `gamma3PmRep` of
$\mathrm{SL}_2(\mathbb{Z}) / \pm\Gamma(3)$ and the 6 explicit right coset representatives
`gammaTheta3Rep` of $\Gamma_{\theta, 3} \backslash \mathrm{SL}_2(\mathbb{Z})$, deduce
$[\mathrm{SL}_2(\mathbb{Z}) : \Gamma_{\theta, 3}] = 6$, prove that $\infty$ and $-1$
represent the two distinct $\Gamma_{\theta, 3}$-orbits on $\mathbb{P}^1(\mathbb{Q})$, and
classify the elliptic elements of $\Gamma_{\theta, 3}$ up to conjugacy as $\pm S$ and
$\pm \begin{pmatrix} -3 & -2 \\ 5 & 3 \end{pmatrix}$ (Theorem 5.2).

For level $N = 4$, we construct the 24 explicit representatives `gamma4PmRep` of
$\mathrm{SL}_2(\mathbb{Z}) / \pm\Gamma(4)$ and the 6 explicit right coset representatives
`gammaTheta4Rep` of $\Gamma_{\theta, 4} \backslash \mathrm{SL}_2(\mathbb{Z})$, deduce
$[\mathrm{SL}_2(\mathbb{Z}) : \Gamma_{\theta, 4}] = 6$, prove that $\infty$ and $-1$
represent the two distinct $\Gamma_{\theta, 4}$-orbits on $\mathbb{P}^1(\mathbb{Q})$, and
classify the elliptic elements of $\Gamma_{\theta, 4}$ up to conjugacy as $\pm S$ and
$\pm \begin{pmatrix} 2 & -5 \\ 1 & -2 \end{pmatrix}$ (Theorem 5.4).

## Main declarations

- `mkSL2Z`: constructor for elements of `SL(2, ℤ)` from four integer entries with `a * d - b * c
  = 1`, with `mkSL2Z_def` and entry `@[simp]` lemmas.
- `IsElliptic`, `isElliptic_iff_trace_mem`, `isElliptic_iff_fixedPoint_and_ne_pm_one`,
  `exists_conj_eq_pm_S_of_trace_zero`: elliptic elements of `SL(2, ℤ)` characterized by trace
  and upper-half-plane fixed points, and `SL(2, ℤ)`-conjugacy of trace-zero matrices to `±S`.
- `gamma3PmRep`, `existsUnique_gamma3PmRep`, `existsUnique_gamma3PmRep_center_sup_Gamma`: the 12
  representatives of `SL(2, ℤ)` modulo `±Γ(3)`.
- `gammaTheta3Rep`, `existsUnique_gammaTheta3Rep`, `gammaThetaLevel_three_right_coset_decomp`,
  `gammaThetaLevel_three_right_coset_pairwiseDisjoint`, `index_gammaThetaLevel_three`: the 6
  right coset representatives of `gammaThetaLevel 3` in `SL(2, ℤ)` and index `6`.
- `cusp_orbits_gammaThetaLevel_three`, `not_gammaThetaLevel_three_equiv_infty_neg_one`: cusp
  orbits `{∞, -1}` for `gammaThetaLevel 3`.
- `elliptic3Mat`, `trace_eq_zero_of_mem_gammaThetaLevel_three_of_isElliptic`,
  `elliptic_gammaThetaLevel_three`, `not_equiv_S_elliptic3Mat_gammaThetaLevel_three`,
  `not_conj_S_neg_S`, `not_conj_elliptic3Mat_neg`: classification and non-equivalence of
  elliptic elements in `gammaThetaLevel 3` (Theorem 5.2).
- `gamma4PmRep`, `existsUnique_gamma4PmRep`, `existsUnique_gamma4PmRep_center_sup_Gamma`: the 24
  representatives of `SL(2, ℤ)` modulo `±Γ(4)`.
- `gammaTheta4Rep`, `existsUnique_gammaTheta4Rep`, `gammaThetaLevel_four_right_coset_decomp`,
  `gammaThetaLevel_four_right_coset_pairwiseDisjoint`, `index_gammaThetaLevel_four`: the 6 right
  coset representatives of `gammaThetaLevel 4` in `SL(2, ℤ)` and index `6`.
- `cusp_orbits_gammaThetaLevel_four`, `not_gammaThetaLevel_four_equiv_infty_neg_one`: cusp orbits
  `{∞, -1}` for `gammaThetaLevel 4`.
- `elliptic4Mat`, `trace_eq_zero_of_mem_gammaThetaLevel_four_of_isElliptic`,
  `elliptic_gammaThetaLevel_four`, `not_equiv_S_elliptic4Mat_gammaThetaLevel_four`,
  `not_conj_elliptic4Mat_neg`: classification and non-equivalence of elliptic elements in
  `gammaThetaLevel 4` (Theorem 5.4).

## Source correspondence

- Section 5.1 (Coset decomposition of $\Gamma(1)$ modulo $\Gamma_{\theta,3}$): `gamma3PmRep`,
  `existsUnique_gamma3PmRep`, `gammaTheta3Rep`, `existsUnique_gammaTheta3Rep`,
  `gammaThetaLevel_three_right_coset_decomp`, `index_gammaThetaLevel_three`,
  `cusp_orbits_gammaThetaLevel_three`, `not_gammaThetaLevel_three_equiv_infty_neg_one`
  (Theorem 5.1); `elliptic3Mat`, `elliptic_gammaThetaLevel_three`,
  `not_equiv_S_elliptic3Mat_gammaThetaLevel_three`, `not_conj_S_neg_S`,
  `not_conj_elliptic3Mat_neg` (Theorem 5.2).
- Section 5.2 (Coset decomposition of $\Gamma(1)$ modulo $\Gamma_{\theta,4}$): `gamma4PmRep`,
  `existsUnique_gamma4PmRep`, `gammaTheta4Rep`, `existsUnique_gammaTheta4Rep`,
  `gammaThetaLevel_four_right_coset_decomp`, `index_gammaThetaLevel_four`,
  `cusp_orbits_gammaThetaLevel_four`, `not_gammaThetaLevel_four_equiv_infty_neg_one`
  (Theorem 5.3); `elliptic4Mat`, `elliptic_gammaThetaLevel_four`,
  `not_equiv_S_elliptic4Mat_gammaThetaLevel_four`, `not_conj_elliptic4Mat_neg` (Theorem 5.4).

## Formalization notes

None.
-/

public section

open Matrix Matrix.SpecialLinearGroup OnePoint
open scoped MatrixGroups UpperHalfPlane

namespace Papers.arxiv_2602_22471

/-! ### Matrix Constructor and Shared Coset / Cusp Helpers -/

section Helpers

/-- Construct an element of `SL(2, ℤ)` from four integer entries satisfying `a * d - b * c = 1`. -/
@[expose]
def mkSL2Z (a b c d : ℤ) (h : a * d - b * c = 1) : SL(2, ℤ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => a
      | 0, 1 => b
      | 1, 0 => c
      | 1, 1 => d,
    by simpa [Matrix.det_fin_two] using h⟩

/-- Matrix-level definition of `mkSL2Z`. -/
theorem mkSL2Z_def (a b c d : ℤ) (h : a * d - b * c = 1) :
    (mkSL2Z a b c d h : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => a
        | 0, 1 => b
        | 1, 0 => c
        | 1, 1 => d := rfl

@[simp]
theorem mkSL2Z_apply_zero_zero (a b c d : ℤ) (h : a * d - b * c = 1) :
    mkSL2Z a b c d h 0 0 = a := rfl

@[simp]
theorem mkSL2Z_apply_zero_one (a b c d : ℤ) (h : a * d - b * c = 1) :
    mkSL2Z a b c d h 0 1 = b := rfl

@[simp]
theorem mkSL2Z_apply_one_zero (a b c d : ℤ) (h : a * d - b * c = 1) :
    mkSL2Z a b c d h 1 0 = c := rfl

@[simp]
theorem mkSL2Z_apply_one_one (a b c d : ℤ) (h : a * d - b * c = 1) :
    mkSL2Z a b c d h 1 1 = d := rfl

@[simp]
theorem mkSL2Z_one : mkSL2Z 1 0 0 1 rfl = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Characterization of membership in `Subgroup.center SL(2, ℤ) ⊔ CongruenceSubgroup.Gamma N`
via the reduction homomorphism `lambdaHom N`. -/
theorem mem_center_sup_Gamma_iff (N : ℕ) (M : SL(2, ℤ)) :
    M ∈ Subgroup.center SL(2, ℤ) ⊔ CongruenceSubgroup.Gamma N ↔
      lambdaHom N M = 1 ∨ lambdaHom N M = -1 := by
  constructor
  · intro hM
    let H : Subgroup SL(2, ℤ) :=
      { carrier := { A : SL(2, ℤ) | lambdaHom N A = 1 ∨ lambdaHom N A = -1 }
        one_mem' := .inl (map_one _)
        mul_mem' := fun {A B} hA hB ↦ by
          rw [Set.mem_ofPred_eq] at hA hB ⊢
          rcases hA with hA | hA <;> rcases hB with hB | hB <;> simp [map_mul, hA, hB]
        inv_mem' := fun {A} hA ↦ by
          rw [Set.mem_ofPred_eq] at hA ⊢
          rcases hA with hA | hA <;> simp [map_inv, hA] }
    have hle : Subgroup.center SL(2, ℤ) ⊔ CongruenceSubgroup.Gamma N ≤ H := by
      refine sup_le ?_ ?_
      · intro A hA
        rcases mem_center_iff_eq_one_or_eq_neg_one.mp hA with rfl | rfl
        · exact .inl (map_one _)
        · exact .inr (by simp)
      · intro A hA
        exact .inl (mem_ker_lambdaHom_iff_mem_Gamma.mpr hA)
    exact hle hM
  · rintro (h | h)
    · exact Subgroup.mem_sup_right (mem_ker_lambdaHom_iff_mem_Gamma.mp h)
    · have hneg : -M ∈ CongruenceSubgroup.Gamma N := by
        rw [← mem_ker_lambdaHom_iff_mem_Gamma, MonoidHom.mem_ker, lambdaHom_neg, h, neg_neg]
      have hcenter : (-1 : SL(2, ℤ)) ∈ Subgroup.center SL(2, ℤ) :=
        mem_center_iff_eq_one_or_eq_neg_one.mpr (.inr rfl)
      have hprod : (-1 : SL(2, ℤ)) * (-M) = M := by simp
      rw [← hprod]
      exact (Subgroup.center SL(2, ℤ) ⊔ CongruenceSubgroup.Gamma N).mul_mem
        (Subgroup.mem_sup_left hcenter) (Subgroup.mem_sup_right hneg)

/-- Two matrices lie in the same coset of `±Γ(N)` iff their `lambdaHom N` images agree up to
sign. -/
theorem mul_inv_mem_center_sup_Gamma_iff (N : ℕ) (M R : SL(2, ℤ)) :
    M * R⁻¹ ∈ Subgroup.center SL(2, ℤ) ⊔ CongruenceSubgroup.Gamma N ↔
      lambdaHom N M = lambdaHom N R ∨ lambdaHom N M = -(lambdaHom N R) := by
  rw [mem_center_sup_Gamma_iff, map_mul, map_inv]
  constructor
  · rintro (h | h)
    · exact .inl (mul_inv_eq_one.mp h)
    · right
      have h' := congrArg (· * lambdaHom N R) h
      simpa [mul_assoc] using h'
  · rintro (h | h)
    · exact .inl (by rw [h, mul_inv_cancel])
    · exact .inr (by rw [h, neg_mul, mul_inv_cancel])

private abbrev ZModQuad (N : ℕ) := ZMod N × ZMod N × ZMod N × ZMod N

private def negQuad {N : ℕ} (v : ZModQuad N) : ZModQuad N :=
  (-v.1, -v.2.1, -v.2.2.1, -v.2.2.2)

private def zmodMatEqPm {N : ℕ} (u v : ZModQuad N) : Prop :=
  u = v ∨ u = negQuad v

private instance {N : ℕ} (u v : ZModQuad N) : Decidable (zmodMatEqPm u v) :=
  inferInstanceAs (Decidable (u = v ∨ u = negQuad v))

private def sl2ToZModQuad (N : ℕ) (M : SL(2, ℤ)) : ZModQuad N :=
  ((M 0 0 : ZMod N), (M 0 1 : ZMod N), (M 1 0 : ZMod N), (M 1 1 : ZMod N))

private lemma sl2ToZModQuad_det {N : ℕ} (M : SL(2, ℤ)) :
    let q := sl2ToZModQuad N M
    q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 1 := by
  have h := congrArg (Int.cast : ℤ → ZMod N) (fin_two_mul_sub_mul_eq_one M)
  simpa [sl2ToZModQuad] using h

private lemma lambdaHom_eq_pm_iff_zmodMatEqPm {N : ℕ} (M R : SL(2, ℤ)) :
    (lambdaHom N M = lambdaHom N R ∨ lambdaHom N M = -(lambdaHom N R)) ↔
      zmodMatEqPm (sl2ToZModQuad N M) (sl2ToZModQuad N R) := by
  constructor
  · rintro (h | h)
    · left
      have h00 := congrArg (fun A : SL(2, ZMod N) ↦ A 0 0) h
      have h01 := congrArg (fun A : SL(2, ZMod N) ↦ A 0 1) h
      have h10 := congrArg (fun A : SL(2, ZMod N) ↦ A 1 0) h
      have h11 := congrArg (fun A : SL(2, ZMod N) ↦ A 1 1) h
      simp only [coe_lambdaHom] at h00 h01 h10 h11
      simp [sl2ToZModQuad, h00, h01, h10, h11]
    · right
      have h00 := congrArg (fun A : SL(2, ZMod N) ↦ A 0 0) h
      have h01 := congrArg (fun A : SL(2, ZMod N) ↦ A 0 1) h
      have h10 := congrArg (fun A : SL(2, ZMod N) ↦ A 1 0) h
      have h11 := congrArg (fun A : SL(2, ZMod N) ↦ A 1 1) h
      simp only [coe_neg, Matrix.neg_apply, coe_lambdaHom] at h00 h01 h10 h11
      simp [sl2ToZModQuad, negQuad, h00, h01, h10, h11]
  · rintro (h | h)
    · left
      ext i j
      fin_cases i <;> fin_cases j <;> simp_all [sl2ToZModQuad]
    · right
      ext i j
      fin_cases i <;> fin_cases j <;> simp_all [sl2ToZModQuad, negQuad]

private lemma existsUnique_pmRep_of_lookup {N K : ℕ}
    (rep : Fin K → SL(2, ℤ)) (entries : Fin K → ZModQuad N)
    (hrep : ∀ i, sl2ToZModQuad N (rep i) = entries i)
    (lookup : ZModQuad N → Fin K)
    (hlookup_rep : ∀ i, lookup (entries i) = i ∧ lookup (negQuad (entries i)) = i)
    (hvalid : ∀ a b c d : ZMod N, a * d - b * c = 1 →
      zmodMatEqPm (a, b, c, d) (entries (lookup (a, b, c, d))))
    (M : SL(2, ℤ)) :
    ∃! i : Fin K,
      lambdaHom N M = lambdaHom N (rep i) ∨ lambdaHom N M = -(lambdaHom N (rep i)) := by
  simp_rw [lambdaHom_eq_pm_iff_zmodMatEqPm, hrep]
  refine ⟨lookup (sl2ToZModQuad N M), ?_, ?_⟩
  · exact hvalid _ _ _ _ (sl2ToZModQuad_det M)
  · intro j hj
    rcases hj with hj | hj
    · rw [hj, (hlookup_rep j).1]
    · rw [hj, (hlookup_rep j).2]

private lemma existsUnique_thetaRep_of_pmRep {N K L : ℕ}
    (pmRep : Fin K → SL(2, ℤ)) (thetaRep : Fin L → SL(2, ℤ))
    (hpm : ∀ M : SL(2, ℤ), ∃! j : Fin K,
      lambdaHom N M = lambdaHom N (pmRep j) ∨ lambdaHom N M = -(lambdaHom N (pmRep j)))
    (hcover : ∀ j : Fin K, ∃ i : Fin L, pmRep j * (thetaRep i)⁻¹ ∈ gammaThetaLevel N)
    (hdisj : ∀ i₁ i₂ : Fin L, thetaRep i₁ * (thetaRep i₂)⁻¹ ∈ gammaThetaLevel N → i₁ = i₂)
    (M : SL(2, ℤ)) :
    ∃! i : Fin L, M * (thetaRep i)⁻¹ ∈ gammaThetaLevel N := by
  obtain ⟨j, hj, -⟩ := hpm M
  obtain ⟨i, hi⟩ := hcover j
  refine ⟨i, ?_, ?_⟩
  · have hmul : lambdaHom N (M * (thetaRep i)⁻¹) = lambdaHom N (pmRep j * (thetaRep i)⁻¹) ∨
        lambdaHom N (M * (thetaRep i)⁻¹) = -(lambdaHom N (pmRep j * (thetaRep i)⁻¹)) := by
      rcases hj with hj | hj
      · left; simp [map_mul, hj]
      · right; simp [map_mul, hj, neg_mul]
    exact (mem_gammaThetaLevel_of_lambdaHom_eq hmul).mpr hi
  · intro i' hi'
    have hmem : thetaRep i' * (thetaRep i)⁻¹ ∈ gammaThetaLevel N := by
      have h1 : (M * (thetaRep i')⁻¹)⁻¹ * (M * (thetaRep i)⁻¹) ∈ gammaThetaLevel N :=
        (gammaThetaLevel N).mul_mem ((gammaThetaLevel N).inv_mem hi')
          ((mem_gammaThetaLevel_of_lambdaHom_eq (by
            rcases hj with hj | hj
            · left; simp [map_mul, hj]
            · right; simp [map_mul, hj, neg_mul])).mpr hi)
      simpa [mul_assoc] using h1
    exact hdisj i' i hmem

private lemma right_coset_decomp_of_existsUnique {H : Subgroup SL(2, ℤ)} {L : ℕ}
    (rep : Fin L → SL(2, ℤ)) (hrep : ∀ M : SL(2, ℤ), ∃! i : Fin L, M * (rep i)⁻¹ ∈ H) :
    (Set.univ : Set SL(2, ℤ)) = ⋃ i : Fin L, (fun g ↦ g * rep i) '' (H : Set SL(2, ℤ)) := by
  ext M
  simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe, true_iff]
  obtain ⟨i, hi, -⟩ := hrep M
  exact ⟨i, M * (rep i)⁻¹, hi, by simp⟩

private lemma right_coset_pairwiseDisjoint_of_existsUnique {H : Subgroup SL(2, ℤ)} {L : ℕ}
    (rep : Fin L → SL(2, ℤ)) (hrep : ∀ M : SL(2, ℤ), ∃! i : Fin L, M * (rep i)⁻¹ ∈ H) :
    Pairwise fun i j : Fin L ↦
      Disjoint ((fun g ↦ g * rep i) '' (H : Set SL(2, ℤ)))
        ((fun g ↦ g * rep j) '' (H : Set SL(2, ℤ))) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, heq⟩
  dsimp only at heq
  obtain ⟨k, _, hk⟩ := hrep (g₁ * rep i)
  have hi : k = i := (hk i (by simpa [mul_assoc] using hg₁)).symm
  have hj : k = j := (hk j (by rw [← heq]; simpa [mul_assoc] using hg₂)).symm
  exact hij (hi.symm.trans hj)

private lemma index_eq_of_existsUnique_right_coset {H : Subgroup SL(2, ℤ)} {L : ℕ}
    (rep : Fin L → SL(2, ℤ)) (hrep : ∀ M : SL(2, ℤ), ∃! i : Fin L, M * (rep i)⁻¹ ∈ H) :
    H.index = L := by
  have hbij : Function.Bijective (fun i : Fin L ↦ QuotientGroup.mk (s := H) (rep i)⁻¹) := by
    constructor
    · intro i j hij
      rw [QuotientGroup.eq] at hij
      have hij' : rep i * (rep j)⁻¹ ∈ H := by simpa using hij
      obtain ⟨k, _, hk⟩ := hrep (rep i)
      have hi : k = i := (hk i (by simp)).symm
      have hj : k = j := (hk j hij').symm
      exact hi.symm.trans hj
    · intro q
      induction q using Quotient.inductionOn' with | h M =>
      obtain ⟨i, hi, -⟩ := hrep M⁻¹
      refine ⟨i, QuotientGroup.eq.mpr ?_⟩
      have hinv := H.inv_mem hi
      simpa [mul_assoc] using hinv
  rw [Subgroup.index, ← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_fin]

private lemma cusp_orbits_of_existsUnique_right_coset {H : Subgroup SL(2, ℤ)} {L : ℕ}
    (rep : Fin L → SL(2, ℤ)) (hrep : ∀ M : SL(2, ℤ), ∃! i : Fin L, M * (rep i)⁻¹ ∈ H)
    (hcusp : ∀ i : Fin L,
      (mapGL ℚ (rep i)) • (∞ : OnePoint ℚ) = ∞ ∨
        (mapGL ℚ (rep i)) • (∞ : OnePoint ℚ) = ((-1 : ℚ) : OnePoint ℚ))
    (c : OnePoint ℚ) :
    (∃ g ∈ H, (mapGL ℚ g) • (∞ : OnePoint ℚ) = c) ∨
      (∃ g ∈ H, (mapGL ℚ g) • ((-1 : ℚ) : OnePoint ℚ) = c) := by
  obtain ⟨M, rfl⟩ := OnePoint.exists_mem_SL2 ℤ c
  obtain ⟨i, hi, -⟩ := hrep M
  have hM : M * (rep i)⁻¹ * rep i = M := by simp
  have hsmul : (mapGL ℚ (M * (rep i)⁻¹)) • ((mapGL ℚ (rep i)) • (∞ : OnePoint ℚ)) =
      (mapGL ℚ M) • (∞ : OnePoint ℚ) := by
    rw [← mul_smul, ← map_mul, hM]
  rcases hcusp i with h | h
  · left
    exact ⟨M * (rep i)⁻¹, hi, by rwa [h] at hsmul⟩
  · right
    exact ⟨M * (rep i)⁻¹, hi, by rwa [h] at hsmul⟩

private lemma not_gammaThetaLevel_equiv_infty_neg_one (N : ℕ)
    (hquad : ∀ c : ZMod N, (2 : ZMod N) * c ^ 2 ≠ 1) :
    ¬ ∃ g ∈ gammaThetaLevel N, (mapGL ℚ g) • (∞ : OnePoint ℚ) = ((-1 : ℚ) : OnePoint ℚ) := by
  rintro ⟨g, hg, hsmul⟩
  rw [OnePoint.smul_infty_eq_ite] at hsmul
  split_ifs at hsmul with hc
  · exact OnePoint.infty_ne_coe _ hsmul
  · have hcc : (g 1 0 : ℚ) ≠ 0 := by simpa using hc
    have hq : (g 0 0 : ℚ) / (g 1 0 : ℚ) = -1 := by
      simpa using OnePoint.coe_eq_coe.mp hsmul
    have h00_q : (g 0 0 : ℚ) = -(g 1 0 : ℚ) := by
      rw [div_eq_iff hcc] at hq
      linarith
    have h00_z : g 0 0 = -g 1 0 := by exact_mod_cast h00_q
    rw [mem_gammaThetaLevel_iff] at hg
    have ha : (g 0 0 : ZMod N) = -(g 1 0 : ZMod N) := by simp [h00_z]
    have hd : (g 1 1 : ZMod N) = -(g 1 0 : ZMod N) := hg.1.symm.trans ha
    have hb : (g 0 1 : ZMod N) = -(g 1 0 : ZMod N) := hg.2
    have hdet : (g 0 0 : ZMod N) * (g 1 1 : ZMod N) - (g 0 1 : ZMod N) * (g 1 0 : ZMod N) = 1 := by
      have h := congrArg (Int.cast : ℤ → ZMod N) (fin_two_mul_sub_mul_eq_one g)
      simpa using h
    rw [ha, hd, hb] at hdet
    have h2 : (2 : ZMod N) * (g 1 0 : ZMod N) ^ 2 = 1 := by
      calc (2 : ZMod N) * (g 1 0 : ZMod N) ^ 2
          = (-(g 1 0 : ZMod N)) * (-(g 1 0 : ZMod N)) - (-(g 1 0 : ZMod N)) * (g 1 0 : ZMod N) := by
            ring
        _ = 1 := hdet
    exact hquad (g 1 0 : ZMod N) h2

end Helpers

/-! ### Elliptic Elements of `SL(2, ℤ)` -/

section Elliptic

/-- An element `E : SL(2, ℤ)` is elliptic if `|tr E| < 2`. -/
def IsElliptic (E : SL(2, ℤ)) : Prop := |E 0 0 + E 1 1| < 2

theorem isElliptic_iff (E : SL(2, ℤ)) : IsElliptic E ↔ |E 0 0 + E 1 1| < 2 := Iff.rfl

/-- Elliptic elements are precisely those of trace `-1`, `0`, or `1`. -/
theorem isElliptic_iff_trace_mem (E : SL(2, ℤ)) :
    IsElliptic E ↔ E 0 0 + E 1 1 = -1 ∨ E 0 0 + E 1 1 = 0 ∨ E 0 0 + E 1 1 = 1 := by
  rw [isElliptic_iff, abs_lt]
  omega

@[simp]
theorem isElliptic_neg (E : SL(2, ℤ)) : IsElliptic (-E) ↔ IsElliptic E := by
  simp only [isElliptic_iff, coe_neg, Matrix.neg_apply, ← neg_add, abs_neg]

/-- Conjugation preserves the trace of `E : SL(2, ℤ)`. -/
theorem trace_conj (g E : SL(2, ℤ)) :
    (g * E * g⁻¹) 0 0 + (g * E * g⁻¹) 1 1 = E 0 0 + E 1 1 := by
  have hdet := fin_two_mul_sub_mul_eq_one g
  simp only [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, inv_apply_zero_zero,
    inv_apply_zero_one, inv_apply_one_zero, inv_apply_one_one]
  linear_combination (E 0 0 + E 1 1) * hdet

@[simp]
theorem isElliptic_conj (g E : SL(2, ℤ)) : IsElliptic (g * E * g⁻¹) ↔ IsElliptic E := by
  rw [isElliptic_iff, isElliptic_iff, trace_conj]

private lemma smul_eq_self_iff (E : SL(2, ℤ)) (τ : ℍ) :
    E • τ = τ ↔
      (E 1 0 : ℂ) * (τ : ℂ) ^ 2 + ((E 1 1 : ℂ) - (E 0 0 : ℂ)) * (τ : ℂ) - (E 0 1 : ℂ) = 0 := by
  have hden : (E 1 0 : ℂ) * (τ : ℂ) + (E 1 1 : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero, Complex.zero_im, UpperHalfPlane.coe_im] at him
    have hc0 : E 1 0 = 0 := by
      by_contra hc
      exact mul_ne_zero (Int.cast_ne_zero.mpr hc) τ.im_ne_zero him
    rw [hc0, Int.cast_zero, zero_mul, zero_add] at h0
    have hd0 : E 1 1 = 0 := Int.cast_eq_zero.mp h0
    have hdet := fin_two_mul_sub_mul_eq_one E
    rw [hc0, hd0, mul_zero, mul_zero, sub_zero] at hdet
    exact absurd hdet (by decide)
  rw [UpperHalfPlane.ext_iff, UpperHalfPlane.coe_specialLinearGroup_apply]
  have hcast : ∀ n : ℤ, ((algebraMap ℤ ℝ n : ℝ) : ℂ) = (n : ℂ) := fun n ↦ by simp
  rw [hcast, hcast, hcast, hcast, div_eq_iff hden]
  constructor
  · intro h; linear_combination -h
  · intro h; linear_combination -h

private lemma bottom_left_ne_zero_of_isElliptic {E : SL(2, ℤ)} (hE : IsElliptic E) :
    E 1 0 ≠ 0 := by
  intro hc
  have hdet := fin_two_mul_sub_mul_eq_one E
  rw [hc, mul_zero, sub_zero] at hdet
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨ha, hd⟩ | ⟨ha, hd⟩ <;>
    rw [isElliptic_iff, ha, hd] at hE <;> norm_num at hE

/-- An element `E : SL(2, ℤ)` is elliptic if and only if it fixes some point in `ℍ` and is not
`±1`. -/
theorem isElliptic_iff_fixedPoint_and_ne_pm_one (E : SL(2, ℤ)) :
    IsElliptic E ↔ (∃ τ : ℍ, E • τ = τ) ∧ E ≠ 1 ∧ E ≠ -1 := by
  constructor
  · intro hEll
    refine ⟨?_, ?_, ?_⟩
    · have hc0 : E 1 0 ≠ 0 := bottom_left_ne_zero_of_isElliptic hEll
      have hcR : (E 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc0
      have hcC : (E 1 0 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc0
      have htr2 : (E 0 0 + E 1 1) ^ 2 < 4 := by
        rw [isElliptic_iff] at hEll
        nlinarith [sq_abs (E 0 0 + E 1 1), abs_nonneg (E 0 0 + E 1 1)]
      have hdisc_pos : 0 < (4 - ((E 0 0 + E 1 1 : ℤ) : ℝ) ^ 2) := by
        have hlt : ((E 0 0 + E 1 1 : ℤ) : ℝ) ^ 2 < 4 := by exact_mod_cast htr2
        linarith
      set s : ℝ := Real.sqrt (4 - ((E 0 0 + E 1 1 : ℤ) : ℝ) ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
      have hs_sq : s ^ 2 = 4 - ((E 0 0 + E 1 1 : ℤ) : ℝ) ^ 2 :=
        Real.sq_sqrt hdisc_pos.le
      set x : ℝ := ((E 0 0 - E 1 1 : ℤ) : ℝ) / (2 * (E 1 0 : ℝ))
      set y : ℝ := s / (2 * |(E 1 0 : ℝ)|)
      have hy_pos : 0 < y := div_pos hs_pos (mul_pos (by norm_num) (abs_pos.mpr hcR))
      let τ : ℍ := UpperHalfPlane.mk ((x : ℂ) + (y : ℂ) * Complex.I) (by simp [hy_pos])
      refine ⟨τ, (smul_eq_self_iff E τ).mpr ?_⟩
      have hlin : 2 * (E 1 0 : ℂ) * (τ : ℂ) + ((E 1 1 : ℂ) - (E 0 0 : ℂ)) =
          (((E 1 0 : ℝ) / |(E 1 0 : ℝ)| * s : ℝ) : ℂ) * Complex.I := by
        have hx : (2 * (E 1 0 : ℂ)) * (x : ℂ) = (E 0 0 : ℂ) - (E 1 1 : ℂ) := by
          push_cast [x]
          field_simp [hcC]
        have hy : (2 * (E 1 0 : ℂ)) * (y : ℂ) =
            (((E 1 0 : ℝ) / |(E 1 0 : ℝ)| * s : ℝ) : ℂ) := by
          have habsR : |(E 1 0 : ℝ)| ≠ 0 := abs_ne_zero.mpr hcR
          have habsC : ((|(E 1 0 : ℝ)| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr habsR
          simp only [y, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
            Complex.ofReal_intCast]
          field_simp [habsC]
        change 2 * (E 1 0 : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) +
            ((E 1 1 : ℂ) - (E 0 0 : ℂ)) = _
        calc 2 * (E 1 0 : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) +
                ((E 1 1 : ℂ) - (E 0 0 : ℂ))
            = (2 * (E 1 0 : ℂ) * (x : ℂ) + ((E 1 1 : ℂ) - (E 0 0 : ℂ))) +
                (2 * (E 1 0 : ℂ) * (y : ℂ)) * Complex.I := by ring
          _ = (((E 1 0 : ℝ) / |(E 1 0 : ℝ)| * s : ℝ) : ℂ) * Complex.I := by
            rw [hx, hy]; ring
      have hsq : (2 * (E 1 0 : ℂ) * (τ : ℂ) + ((E 1 1 : ℂ) - (E 0 0 : ℂ))) ^ 2 =
          ((E 0 0 : ℂ) + (E 1 1 : ℂ)) ^ 2 - 4 := by
        rw [hlin, mul_pow, Complex.I_sq, mul_neg_one]
        have hsign : ((E 1 0 : ℝ) / |(E 1 0 : ℝ)|) ^ 2 = 1 := by
          rw [div_pow, sq_abs, div_self (pow_ne_zero 2 hcR)]
        have hreal : ((E 1 0 : ℝ) / |(E 1 0 : ℝ)| * s) ^ 2 =
            4 - ((E 0 0 + E 1 1 : ℤ) : ℝ) ^ 2 := by
          rw [mul_pow, hsign, one_mul, hs_sq]
        have hcplx : ((((E 1 0 : ℝ) / |(E 1 0 : ℝ)| * s : ℝ) : ℂ)) ^ 2 =
            4 - ((E 0 0 : ℂ) + (E 1 1 : ℂ)) ^ 2 := by
          exact_mod_cast hreal
        rw [hcplx]
        ring
      have hdetC : (E 0 0 : ℂ) * (E 1 1 : ℂ) - (E 0 1 : ℂ) * (E 1 0 : ℂ) = 1 := by
        exact_mod_cast fin_two_mul_sub_mul_eq_one E
      have h4c : (4 * (E 1 0 : ℂ)) *
          ((E 1 0 : ℂ) * (τ : ℂ) ^ 2 + ((E 1 1 : ℂ) - (E 0 0 : ℂ)) * (τ : ℂ) -
            (E 0 1 : ℂ)) = 0 := by
        linear_combination hsq + 4 * hdetC
      exact (mul_eq_zero.mp h4c).resolve_left (mul_ne_zero (by norm_num) hcC)
    · intro h1
      rw [isElliptic_iff, h1] at hEll
      norm_num at hEll
    · intro hneg
      rw [isElliptic_iff, hneg] at hEll
      norm_num at hEll
  · rintro ⟨⟨τ, hτ⟩, h1, hneg⟩
    rw [smul_eq_self_iff] at hτ
    have hdet := fin_two_mul_sub_mul_eq_one E
    have hc0 : E 1 0 ≠ 0 := by
      intro hc
      rw [hc, mul_zero, sub_zero] at hdet
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨ha, hd⟩ | ⟨ha, hd⟩
      · rw [hc, ha, hd, Int.cast_one, Int.cast_zero, sub_self, zero_mul, zero_mul,
          zero_add, zero_sub, neg_eq_zero, Int.cast_eq_zero] at hτ
        apply h1
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hτ, hc, hd]
      · rw [hc, ha, hd, Int.cast_neg, Int.cast_one, Int.cast_zero, sub_self, zero_mul,
          zero_mul, zero_add, zero_sub, neg_eq_zero, Int.cast_eq_zero] at hτ
        apply hneg
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hτ, hc, hd]
    set w : ℂ := 2 * (E 1 0 : ℂ) * (τ : ℂ) + ((E 1 1 : ℂ) - (E 0 0 : ℂ))
    have hw_im : w.im ≠ 0 := by
      have him : w.im = 2 * (E 1 0 : ℝ) * τ.im := by
        simp [w]
      rw [him]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hc0)) τ.im_ne_zero
    have hdetC : (E 0 0 : ℂ) * (E 1 1 : ℂ) - (E 0 1 : ℂ) * (E 1 0 : ℂ) = 1 := by
      exact_mod_cast hdet
    have hw2 : w ^ 2 = ((((E 0 0 + E 1 1 : ℤ) ^ 2 - 4 : ℤ) : ℝ) : ℂ) := by
      dsimp [w]
      push_cast
      linear_combination 4 * (E 1 0 : ℂ) * hτ - 4 * hdetC
    have hw2_im : (w ^ 2).im = 0 := by
      rw [hw2, Complex.ofReal_im]
    have hw_re : w.re = 0 := by
      have him2 : (w ^ 2).im = 2 * w.re * w.im := by
        rw [sq, Complex.mul_im]; ring
      rw [him2] at hw2_im
      have := mul_eq_zero.mp hw2_im
      rcases this with h | h
      · exact (mul_eq_zero.mp h).resolve_left (by norm_num)
      · exact absurd h hw_im
    have hw2_re : (w ^ 2).re = -w.im ^ 2 := by
      rw [sq, Complex.mul_re, hw_re]; ring
    have hw2_re' : (w ^ 2).re = ((E 0 0 + E 1 1 : ℤ) ^ 2 - 4 : ℝ) := by
      rw [hw2, Complex.ofReal_re]
      push_cast
      rfl
    have hltR : ((E 0 0 + E 1 1 : ℤ) ^ 2 - 4 : ℝ) < 0 := by
      rw [← hw2_re', hw2_re]
      exact neg_lt_zero.mpr (sq_pos_of_ne_zero hw_im)
    have hltZ : (E 0 0 + E 1 1) ^ 2 < 4 := by
      have : ((E 0 0 + E 1 1 : ℤ) : ℝ) ^ 2 < 4 := by linarith
      exact_mod_cast this
    rw [isElliptic_iff]
    nlinarith [sq_abs (E 0 0 + E 1 1), abs_nonneg (E 0 0 + E 1 1)]

/-- Every trace-zero matrix `E : SL(2, ℤ)` is `SL(2, ℤ)`-conjugate to `ModularGroup.S` or
`-ModularGroup.S`. -/
theorem exists_conj_eq_pm_S_of_trace_zero {E : SL(2, ℤ)} (htr : E 0 0 + E 1 1 = 0) :
    ∃ M : SL(2, ℤ), M * E * M⁻¹ = ModularGroup.S ∨ M * E * M⁻¹ = -ModularGroup.S := by
  have hc0 : E 1 0 ≠ 0 :=
    bottom_left_ne_zero_of_isElliptic ((isElliptic_iff E).mpr (by rw [htr]; norm_num))
  have hcR : (E 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc0
  have hcC : (E 1 0 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc0
  let z₀ : ℂ := ((E 0 0 : ℂ) / (E 1 0 : ℂ)) + ((1 / |(E 1 0 : ℝ)| : ℝ) : ℂ) * Complex.I
  have hz₀_im : 0 < z₀.im := by
    have hdiv : ((E 0 0 : ℂ) / (E 1 0 : ℂ)).im = 0 := by
      have : ((E 0 0 : ℂ) / (E 1 0 : ℂ)) = (((E 0 0 : ℝ) / (E 1 0 : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, Complex.ofReal_im]
    simp [z₀, hdiv, hcR]
  let τ₀ : ℍ := UpperHalfPlane.mk z₀ hz₀_im
  have hfix : E • τ₀ = τ₀ := by
    rw [smul_eq_self_iff]
    have hd : (E 1 1 : ℂ) = -(E 0 0 : ℂ) := by
      have : E 1 1 = -E 0 0 := by omega
      exact_mod_cast this
    have hdetC : (E 0 0 : ℂ) * (E 1 1 : ℂ) - (E 0 1 : ℂ) * (E 1 0 : ℂ) = 1 := by
      exact_mod_cast fin_two_mul_sub_mul_eq_one E
    have hlin : (E 1 0 : ℂ) * (τ₀ : ℂ) - (E 0 0 : ℂ) =
        (((E 1 0 : ℝ) / |(E 1 0 : ℝ)| : ℝ) : ℂ) * Complex.I := by
      have habsR : |(E 1 0 : ℝ)| ≠ 0 := abs_ne_zero.mpr hcR
      have habsC : ((|(E 1 0 : ℝ)| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr habsR
      change (E 1 0 : ℂ) * ((E 0 0 : ℂ) / (E 1 0 : ℂ) +
          ((1 / |(E 1 0 : ℝ)| : ℝ) : ℂ) * Complex.I) - (E 0 0 : ℂ) = _
      simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_intCast]
      field_simp [hcC, habsC]
      ring
    have hsq : ((E 1 0 : ℂ) * (τ₀ : ℂ) - (E 0 0 : ℂ)) ^ 2 = -1 := by
      rw [hlin, mul_pow, Complex.I_sq, mul_neg_one]
      have hsign : ((E 1 0 : ℝ) / |(E 1 0 : ℝ)|) ^ 2 = 1 := by
        rw [div_pow, sq_abs, div_self (pow_ne_zero 2 hcR)]
      have hcplx : ((((E 1 0 : ℝ) / |(E 1 0 : ℝ)| : ℝ) : ℂ)) ^ 2 = 1 := by
        exact_mod_cast hsign
      rw [hcplx]
    have hmul : (E 1 0 : ℂ) *
        ((E 1 0 : ℂ) * (τ₀ : ℂ) ^ 2 + ((E 1 1 : ℂ) - (E 0 0 : ℂ)) * (τ₀ : ℂ) -
          (E 0 1 : ℂ)) = 0 := by
      linear_combination hsq + hdetC + ((E 1 0 : ℂ) * (τ₀ : ℂ) - (E 0 0 : ℂ)) * hd
    exact (mul_eq_zero.mp hmul).resolve_left hcC
  obtain ⟨M, hM⟩ := ModularGroup.exists_smul_mem_fd τ₀
  have hfix' : (M * E * M⁻¹) • (M • τ₀) = M • τ₀ := by
    rw [mul_smul, mul_smul, inv_smul_smul, hfix]
  have htr' : (M * E * M⁻¹) 0 0 + (M * E * M⁻¹) 1 1 = 0 := by
    rw [trace_conj, htr]
  have htr_ne : ∀ {A : SL(2, ℤ)},
      (M * E * M⁻¹ = A ∨ M * E * M⁻¹ = -A) → A 0 0 + A 1 1 ≠ 0 → False := by
    intro A hA hne
    rcases hA with hA | hA
    · rw [hA] at htr'; exact hne htr'
    · rw [hA] at htr'
      apply hne
      simp only [coe_neg, Matrix.neg_apply] at htr'
      omega
  rcases ModularGroup.cases_of_mem_fd_smul_mem_fd hM (hfix' ▸ hM) with
    h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd h (htr_ne · (by simp))
  · exact absurd h (htr_ne · (by simp [ModularGroup.coe_T]))
  · exact absurd h (htr_ne · (by simp [inv_apply_zero_zero, inv_apply_one_one, ModularGroup.coe_T]))
  · exact ⟨M, h⟩
  · exact absurd h (htr_ne · (by
      simp [ModularGroup.coe_T, ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two]))
  · exact absurd h (htr_ne · (by
      simp [ModularGroup.coe_T, ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two]))
  · exact absurd h (htr_ne · (by
      simp [ModularGroup.coe_T, ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two]))
  · exact absurd h (htr_ne · (by
      simp [ModularGroup.coe_T, ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two]))
  · exact absurd h (htr_ne · (by
      simp [ModularGroup.coe_T, ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two]))
  · exact absurd h (htr_ne · (by
      simp [ModularGroup.coe_T, ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two]))

end Elliptic

/-! ### Section 5.1: Coset Decomposition of `\Gamma(1)` Modulo `\Gamma_{\theta, 3}` -/

section LevelThree

/-- The 12 explicit representatives of `SL(2, ℤ)` modulo `±Γ(3)` from Section 5.1 of Matsuda. -/
@[expose]
def gamma3PmRep (i : Fin 12) : SL(2, ℤ) :=
  match i with
  | 0 => mkSL2Z 1 0 0 1 (by decide)
  | 1 => mkSL2Z 1 1 0 1 (by decide)
  | 2 => mkSL2Z 1 (-1) 0 1 (by decide)
  | 3 => mkSL2Z 1 (-1) 1 0 (by decide)
  | 4 => mkSL2Z 1 0 1 1 (by decide)
  | 5 => mkSL2Z 0 (-1) 1 0 (by decide)
  | 6 => mkSL2Z 0 (-1) 1 1 (by decide)
  | 7 => mkSL2Z 0 1 (-1) 1 (by decide)
  | 8 => mkSL2Z 1 1 (-1) 0 (by decide)
  | 9 => mkSL2Z 1 0 (-1) 1 (by decide)
  | 10 => mkSL2Z 1 1 1 2 (by decide)
  | 11 => mkSL2Z 1 (-1) (-1) 2 (by decide)

/-- Definitional equation for `gamma3PmRep`. -/
theorem gamma3PmRep_def (i : Fin 12) :
    gamma3PmRep i = match i with
      | 0 => mkSL2Z 1 0 0 1 (by decide)
      | 1 => mkSL2Z 1 1 0 1 (by decide)
      | 2 => mkSL2Z 1 (-1) 0 1 (by decide)
      | 3 => mkSL2Z 1 (-1) 1 0 (by decide)
      | 4 => mkSL2Z 1 0 1 1 (by decide)
      | 5 => mkSL2Z 0 (-1) 1 0 (by decide)
      | 6 => mkSL2Z 0 (-1) 1 1 (by decide)
      | 7 => mkSL2Z 0 1 (-1) 1 (by decide)
      | 8 => mkSL2Z 1 1 (-1) 0 (by decide)
      | 9 => mkSL2Z 1 0 (-1) 1 (by decide)
      | 10 => mkSL2Z 1 1 1 2 (by decide)
      | 11 => mkSL2Z 1 (-1) (-1) 2 (by decide) := by
  fin_cases i <;> rfl

@[simp]
theorem gamma3PmRep_zero : gamma3PmRep 0 = 1 := mkSL2Z_one

private def gamma3Entries (i : Fin 12) : ZModQuad 3 :=
  match i with
  | 0 => (1, 0, 0, 1)
  | 1 => (1, 1, 0, 1)
  | 2 => (1, -1, 0, 1)
  | 3 => (1, -1, 1, 0)
  | 4 => (1, 0, 1, 1)
  | 5 => (0, -1, 1, 0)
  | 6 => (0, -1, 1, 1)
  | 7 => (0, 1, -1, 1)
  | 8 => (1, 1, -1, 0)
  | 9 => (1, 0, -1, 1)
  | 10 => (1, 1, 1, 2)
  | 11 => (1, -1, -1, 2)

private lemma sl2ToZModQuad_gamma3PmRep (i : Fin 12) :
    sl2ToZModQuad 3 (gamma3PmRep i) = gamma3Entries i := by
  fin_cases i <;> rfl

private def gamma3Lookup (q : ZModQuad 3) : Fin 12 :=
  ((List.finRange 12).find? fun i : Fin 12 ↦ decide (zmodMatEqPm q (gamma3Entries i))).getD 0

private lemma gamma3Lookup_rep (i : Fin 12) :
    gamma3Lookup (gamma3Entries i) = i ∧ gamma3Lookup (negQuad (gamma3Entries i)) = i := by
  revert i
  decide

private lemma gamma3Lookup_valid (a b c d : ZMod 3) (h : a * d - b * c = 1) :
    zmodMatEqPm (a, b, c, d) (gamma3Entries (gamma3Lookup (a, b, c, d))) := by
  revert a b c d h
  decide

/-- Every matrix `M : SL(2, ℤ)` agrees modulo `3` up to sign with a unique representative
`gamma3PmRep i` (`i : Fin 12`). -/
theorem existsUnique_gamma3PmRep (M : SL(2, ℤ)) :
    ∃! i : Fin 12,
      lambdaHom 3 M = lambdaHom 3 (gamma3PmRep i) ∨
        lambdaHom 3 M = -(lambdaHom 3 (gamma3PmRep i)) :=
  existsUnique_pmRep_of_lookup gamma3PmRep gamma3Entries sl2ToZModQuad_gamma3PmRep
    gamma3Lookup gamma3Lookup_rep gamma3Lookup_valid M

/-- Coset version of `existsUnique_gamma3PmRep` in `SL(2, ℤ) / ±Γ(3)`. -/
theorem existsUnique_gamma3PmRep_center_sup_Gamma (M : SL(2, ℤ)) :
    ∃! i : Fin 12,
      M * (gamma3PmRep i)⁻¹ ∈ Subgroup.center SL(2, ℤ) ⊔ CongruenceSubgroup.Gamma 3 := by
  simpa only [mul_inv_mem_center_sup_Gamma_iff] using existsUnique_gamma3PmRep M

/-- The 6 explicit right coset representatives of `gammaThetaLevel 3` in `SL(2, ℤ)` from
Section 5.1 of Matsuda. -/
@[expose]
def gammaTheta3Rep (i : Fin 6) : SL(2, ℤ) :=
  match i with
  | 0 => mkSL2Z 1 0 0 1 (by decide)
  | 1 => mkSL2Z 1 1 0 1 (by decide)
  | 2 => mkSL2Z 1 2 0 1 (by decide)
  | 3 => mkSL2Z 1 0 (-1) 1 (by decide)
  | 4 => mkSL2Z 1 1 (-1) 0 (by decide)
  | 5 => mkSL2Z (-1) 1 1 (-2) (by decide)

/-- Definitional equation for `gammaTheta3Rep`. -/
theorem gammaTheta3Rep_def (i : Fin 6) :
    gammaTheta3Rep i = match i with
      | 0 => mkSL2Z 1 0 0 1 (by decide)
      | 1 => mkSL2Z 1 1 0 1 (by decide)
      | 2 => mkSL2Z 1 2 0 1 (by decide)
      | 3 => mkSL2Z 1 0 (-1) 1 (by decide)
      | 4 => mkSL2Z 1 1 (-1) 0 (by decide)
      | 5 => mkSL2Z (-1) 1 1 (-2) (by decide) := by
  fin_cases i <;> rfl

@[simp]
theorem gammaTheta3Rep_zero : gammaTheta3Rep 0 = 1 := mkSL2Z_one

private lemma gamma3PmRep_cover_gammaTheta3Rep (j : Fin 12) :
    ∃ i : Fin 6, gamma3PmRep j * (gammaTheta3Rep i)⁻¹ ∈ gammaThetaLevel 3 := by
  refine ⟨![0, 1, 2, 3, 4, 0, 1, 2, 4, 3, 5, 5] j, ?_⟩
  rw [mem_gammaThetaLevel_iff]
  fin_cases j <;> decide

private lemma gammaTheta3Rep_disjoint (i₁ i₂ : Fin 6)
    (h : gammaTheta3Rep i₁ * (gammaTheta3Rep i₂)⁻¹ ∈ gammaThetaLevel 3) : i₁ = i₂ := by
  rw [mem_gammaThetaLevel_iff] at h
  fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | exact absurd h (by decide)

/-- Every `M : SL(2, ℤ)` belongs to a unique right coset `Γ_{θ, 3} * gammaTheta3Rep i`
(`i : Fin 6`). -/
theorem existsUnique_gammaTheta3Rep (M : SL(2, ℤ)) :
    ∃! i : Fin 6, M * (gammaTheta3Rep i)⁻¹ ∈ gammaThetaLevel 3 :=
  existsUnique_thetaRep_of_pmRep gamma3PmRep gammaTheta3Rep existsUnique_gamma3PmRep
    gamma3PmRep_cover_gammaTheta3Rep gammaTheta3Rep_disjoint M

/-- Explicit right coset decomposition of `SL(2, ℤ)` modulo `gammaThetaLevel 3`. -/
theorem gammaThetaLevel_three_right_coset_decomp :
    (Set.univ : Set SL(2, ℤ)) =
      ⋃ i : Fin 6, (fun g ↦ g * gammaTheta3Rep i) '' (gammaThetaLevel 3 : Set SL(2, ℤ)) :=
  right_coset_decomp_of_existsUnique gammaTheta3Rep existsUnique_gammaTheta3Rep

/-- Pairwise disjointness of the 6 right cosets `Γ_{θ, 3} * gammaTheta3Rep i`. -/
theorem gammaThetaLevel_three_right_coset_pairwiseDisjoint :
    Pairwise fun i j : Fin 6 ↦
      Disjoint ((fun g ↦ g * gammaTheta3Rep i) '' (gammaThetaLevel 3 : Set SL(2, ℤ)))
        ((fun g ↦ g * gammaTheta3Rep j) '' (gammaThetaLevel 3 : Set SL(2, ℤ))) :=
  right_coset_pairwiseDisjoint_of_existsUnique gammaTheta3Rep existsUnique_gammaTheta3Rep

/-- The index of `gammaThetaLevel 3` in `SL(2, ℤ)` is `6`. -/
@[simp]
theorem index_gammaThetaLevel_three : (gammaThetaLevel 3).index = 6 :=
  index_eq_of_existsUnique_right_coset gammaTheta3Rep existsUnique_gammaTheta3Rep

private lemma gammaTheta3Rep_smul_infty (i : Fin 6) :
    (mapGL ℚ (gammaTheta3Rep i)) • (∞ : OnePoint ℚ) = ∞ ∨
      (mapGL ℚ (gammaTheta3Rep i)) • (∞ : OnePoint ℚ) = ((-1 : ℚ) : OnePoint ℚ) := by
  fin_cases i <;> simp [gammaTheta3Rep, OnePoint.smul_infty_eq_ite]

/-- Every cusp `c : OnePoint ℚ` is `gammaThetaLevel 3`-equivalent to either `∞` or `-1`. -/
theorem cusp_orbits_gammaThetaLevel_three (c : OnePoint ℚ) :
    (∃ g ∈ gammaThetaLevel 3, (mapGL ℚ g) • (∞ : OnePoint ℚ) = c) ∨
      (∃ g ∈ gammaThetaLevel 3, (mapGL ℚ g) • ((-1 : ℚ) : OnePoint ℚ) = c) :=
  cusp_orbits_of_existsUnique_right_coset gammaTheta3Rep existsUnique_gammaTheta3Rep
    gammaTheta3Rep_smul_infty c

/-- The cusps `∞` and `-1` are inequivalent under `gammaThetaLevel 3`. -/
theorem not_gammaThetaLevel_three_equiv_infty_neg_one :
    ¬ ∃ g ∈ gammaThetaLevel 3, (mapGL ℚ g) • (∞ : OnePoint ℚ) = ((-1 : ℚ) : OnePoint ℚ) :=
  not_gammaThetaLevel_equiv_infty_neg_one 3 (by decide)

/-- The non-`±S` elliptic representative `[[-3, -2], [5, 3]]` of `gammaThetaLevel 3` from
Theorem 5.2 of Matsuda. -/
@[expose]
def elliptic3Mat : SL(2, ℤ) := mkSL2Z (-3) (-2) 5 3 (by decide)

/-- Definitional equation for `elliptic3Mat`. -/
theorem elliptic3Mat_def : elliptic3Mat = mkSL2Z (-3) (-2) 5 3 (by decide) := rfl

/-- `elliptic3Mat` belongs to `gammaThetaLevel 3`. -/
theorem elliptic3Mat_mem_gammaThetaLevel_three : elliptic3Mat ∈ gammaThetaLevel 3 := by
  rw [mem_gammaThetaLevel_iff]
  decide

/-- `elliptic3Mat` is elliptic. -/
@[simp]
theorem isElliptic_elliptic3Mat : IsElliptic elliptic3Mat := by
  rw [isElliptic_iff]
  decide

/-- `ModularGroup.S` is elliptic. -/
@[simp]
theorem isElliptic_S : IsElliptic ModularGroup.S := by
  rw [isElliptic_iff, ModularGroup.coe_S]
  decide

/-- Every elliptic element of `gammaThetaLevel 3` has trace zero. -/
theorem trace_eq_zero_of_mem_gammaThetaLevel_three_of_isElliptic {E : SL(2, ℤ)}
    (hE : E ∈ gammaThetaLevel 3) (hEll : IsElliptic E) : E 0 0 + E 1 1 = 0 := by
  have hnot_pm : ∀ s : ℤ, s = -1 ∨ s = 1 → E 0 0 + E 1 1 = s → False := by
    intro s hs htr
    rw [mem_gammaThetaLevel_iff] at hE
    have hdet := fin_two_mul_sub_mul_eq_one E
    have hmod3 : (E 0 0 : ZMod 3) ≠ 0 := by
      intro ha
      have hd : (E 1 1 : ZMod 3) = 0 := hE.1.symm.trans ha
      have hsum : ((E 0 0 + E 1 1 : ℤ) : ZMod 3) = 0 := by push_cast; rw [ha, hd]; simp
      rw [htr] at hsum
      rcases hs with rfl | rfl <;> exact absurd hsum (by decide)
    have hdet3 : ((E 0 0 * E 1 1 - E 0 1 * E 1 0 : ℤ) : ZMod 3) = 1 := by rw [hdet]; simp
    push_cast at hdet3
    rw [hE.1, hE.2] at hdet3
    have hc3 : (E 1 0 : ZMod 3) = 0 := by
      have hsq3 : ∀ x : ZMod 3, x ≠ 0 → x ^ 2 = 1 := by decide
      have ha2 : (E 1 1 : ZMod 3) ^ 2 = 1 := hsq3 _ (by rwa [← hE.1])
      have hc2 : (E 1 0 : ZMod 3) ^ 2 = 0 := by linear_combination hdet3 - ha2
      exact sq_eq_zero_iff.mp hc2
    have hb3 : (E 0 1 : ZMod 3) = 0 := by rw [hE.2, hc3, neg_zero]
    have hdvd_b : (3 : ℤ) ∣ E 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hb3
    have hdvd_c : (3 : ℤ) ∣ E 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hc3
    have hdvd_ad : (3 : ℤ) ∣ E 0 0 - E 1 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by push_cast; rw [hE.1, sub_self])
    have h9bc : (9 : ℤ) ∣ E 0 1 * E 1 0 := by
      obtain ⟨k₁, hk₁⟩ := hdvd_b
      obtain ⟨k₂, hk₂⟩ := hdvd_c
      exact ⟨k₁ * k₂, by rw [hk₁, hk₂]; ring⟩
    have h9sub : (9 : ℤ) ∣ (E 0 0 - E 1 1) ^ 2 := by
      obtain ⟨k, hk⟩ := hdvd_ad
      exact ⟨k ^ 2, by rw [hk]; ring⟩
    have hid : 4 * (1 + E 0 1 * E 1 0) = (E 0 0 + E 1 1) ^ 2 - (E 0 0 - E 1 1) ^ 2 := by
      linear_combination -4 * hdet
    rw [htr] at hid
    rcases hs with rfl | rfl <;> omega
  rcases (isElliptic_iff_trace_mem E).mp hEll with htr | htr | htr
  · exact absurd htr (hnot_pm (-1) (.inl rfl))
  · exact htr
  · exact absurd htr (hnot_pm 1 (.inr rfl))

private lemma gammaTheta3Rep_conj_S (i : Fin 6) :
    (i = 0 ∧ gammaTheta3Rep i * ModularGroup.S * (gammaTheta3Rep i)⁻¹ = ModularGroup.S) ∨
      (i = 5 ∧ gammaTheta3Rep i * ModularGroup.S * (gammaTheta3Rep i)⁻¹ = elliptic3Mat) ∨
      gammaTheta3Rep i * ModularGroup.S * (gammaTheta3Rep i)⁻¹ ∉ gammaThetaLevel 3 := by
  fin_cases i
  · left; refine ⟨rfl, ?_⟩; simp
  · right; right; rw [mem_gammaThetaLevel_iff]; decide
  · right; right; rw [mem_gammaThetaLevel_iff]; decide
  · right; right; rw [mem_gammaThetaLevel_iff]; decide
  · right; right; rw [mem_gammaThetaLevel_iff]; decide
  · right; left; refine ⟨rfl, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Classification of elliptic elements of `gammaThetaLevel 3` up to `gammaThetaLevel 3`-conjugacy
(Theorem 5.2 of Matsuda). -/
theorem elliptic_gammaThetaLevel_three :
    ∀ E : SL(2, ℤ), E ∈ gammaThetaLevel 3 ∧ IsElliptic E ↔
      ∃ g ∈ gammaThetaLevel 3,
        g * E * g⁻¹ = ModularGroup.S ∨ g * E * g⁻¹ = -ModularGroup.S ∨
          g * E * g⁻¹ = elliptic3Mat ∨ g * E * g⁻¹ = -elliptic3Mat := by
  intro E
  constructor
  · rintro ⟨hE, hEll⟩
    have htr : E 0 0 + E 1 1 = 0 :=
      trace_eq_zero_of_mem_gammaThetaLevel_three_of_isElliptic hE hEll
    obtain ⟨M, hM⟩ := exists_conj_eq_pm_S_of_trace_zero htr
    obtain ⟨i, hi, -⟩ := existsUnique_gammaTheta3Rep M⁻¹
    have hg : gammaTheta3Rep i * M ∈ gammaThetaLevel 3 := by
      have hinv := (gammaThetaLevel 3).inv_mem hi
      simpa [_root_.mul_inv_rev] using hinv
    have hconj : (gammaTheta3Rep i * M) * E * (gammaTheta3Rep i * M)⁻¹ =
        gammaTheta3Rep i * (M * E * M⁻¹) * (gammaTheta3Rep i)⁻¹ := by
      simp [mul_assoc, _root_.mul_inv_rev]
    have hmem : (gammaTheta3Rep i * M) * E * (gammaTheta3Rep i * M)⁻¹ ∈ gammaThetaLevel 3 :=
      (gammaThetaLevel 3).mul_mem ((gammaThetaLevel 3).mul_mem hg hE)
        ((gammaThetaLevel 3).inv_mem hg)
    rcases gammaTheta3Rep_conj_S i with ⟨_, hS⟩ | ⟨_, hE3⟩ | hnot
    · refine ⟨gammaTheta3Rep i * M, hg, ?_⟩
      rcases hM with hM | hM
      · left; rw [hconj, hM, hS]
      · right; left; rw [hconj, hM]; simp [hS]
    · refine ⟨gammaTheta3Rep i * M, hg, ?_⟩
      rcases hM with hM | hM
      · right; right; left; rw [hconj, hM, hE3]
      · right; right; right; rw [hconj, hM]; simp [hE3]
    · exfalso
      rcases hM with hM | hM
      · rw [hconj, hM] at hmem; exact hnot hmem
      · rw [hconj, hM] at hmem
        simp only [mul_neg, neg_mul, neg_mem_gammaThetaLevel_iff] at hmem
        exact hnot hmem
  · rintro ⟨g, hg, h⟩
    have hmem_conj : g * E * g⁻¹ ∈ gammaThetaLevel 3 := by
      rcases h with h | h | h | h
      · rw [h]; exact S_mem_gammaThetaLevel 3
      · rw [h, neg_mem_gammaThetaLevel_iff]; exact S_mem_gammaThetaLevel 3
      · rw [h]; exact elliptic3Mat_mem_gammaThetaLevel_three
      · rw [h, neg_mem_gammaThetaLevel_iff]; exact elliptic3Mat_mem_gammaThetaLevel_three
    have hmem : E ∈ gammaThetaLevel 3 := by
      have h1 := (gammaThetaLevel 3).mul_mem ((gammaThetaLevel 3).inv_mem hg)
        ((gammaThetaLevel 3).mul_mem hmem_conj hg)
      simpa [mul_assoc] using h1
    have hEll_conj : IsElliptic (g * E * g⁻¹) := by
      rcases h with h | h | h | h <;> rw [h] <;> simp
    exact ⟨hmem, (isElliptic_conj g E).mp hEll_conj⟩

/-- `ModularGroup.S` and `elliptic3Mat` are not `gammaThetaLevel 3`-equivalent up to sign
(Theorem 5.2 of Matsuda). -/
theorem not_equiv_S_elliptic3Mat_gammaThetaLevel_three :
    ¬ ∃ g ∈ gammaThetaLevel 3,
      g * ModularGroup.S = elliptic3Mat * g ∨ -(g * ModularGroup.S) = elliptic3Mat * g := by
  rintro ⟨g, hg, h | h⟩
  · have h00 := congrArg (fun X : SL(2, ℤ) ↦ X 0 0) h
    have h01 := congrArg (fun X : SL(2, ℤ) ↦ X 0 1) h
    simp only [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S, elliptic3Mat,
      mkSL2Z_apply_zero_zero, mkSL2Z_apply_zero_one] at h00 h01
    norm_num at h00 h01
    have hc2 : 2 * g 1 0 = -3 * g 0 0 - g 0 1 := by linear_combination h00
    have hd2 : 2 * g 1 1 = g 0 0 - 3 * g 0 1 := by linear_combination h01
    rw [mem_gammaThetaLevel_iff] at hg
    have h3 : (3 : ZMod 3) = 0 := by decide
    have ha3 : (g 0 0 : ZMod 3) = 0 := by
      have h2 : (2 : ZMod 3) * (g 0 0 : ZMod 3) = (g 0 0 : ZMod 3) := by
        calc (2 : ZMod 3) * (g 0 0 : ZMod 3)
            = (2 : ZMod 3) * (g 1 1 : ZMod 3) := by rw [hg.1]
          _ = ((2 * g 1 1 : ℤ) : ZMod 3) := by push_cast; rfl
          _ = ((g 0 0 - 3 * g 0 1 : ℤ) : ZMod 3) := by rw [hd2]
          _ = (g 0 0 : ZMod 3) - (3 : ZMod 3) * (g 0 1 : ZMod 3) := by push_cast; rfl
          _ = (g 0 0 : ZMod 3) := by rw [h3, zero_mul, sub_zero]
      linear_combination h2
    have hb3 : (g 0 1 : ZMod 3) = 0 := by
      have h2 : (2 : ZMod 3) * (g 0 1 : ZMod 3) = (g 0 1 : ZMod 3) := by
        calc (2 : ZMod 3) * (g 0 1 : ZMod 3)
            = -((2 : ZMod 3) * (g 1 0 : ZMod 3)) := by rw [hg.2]; ring
          _ = -((2 * g 1 0 : ℤ) : ZMod 3) := by push_cast; rfl
          _ = -((-3 * g 0 0 - g 0 1 : ℤ) : ZMod 3) := by rw [hc2]
          _ = (3 : ZMod 3) * (g 0 0 : ZMod 3) + (g 0 1 : ZMod 3) := by push_cast; ring
          _ = (g 0 1 : ZMod 3) := by rw [h3, zero_mul, zero_add]
      linear_combination h2
    have hdet := congrArg (Int.cast : ℤ → ZMod 3) (fin_two_mul_sub_mul_eq_one g)
    push_cast at hdet
    rw [ha3, hb3, zero_mul, zero_mul, sub_self] at hdet
    exact absurd hdet (by decide)
  · have h00 := congrArg (fun X : SL(2, ℤ) ↦ X 0 0) h
    have h01 := congrArg (fun X : SL(2, ℤ) ↦ X 0 1) h
    simp only [coe_neg, Matrix.neg_apply, coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      ModularGroup.coe_S, elliptic3Mat, mkSL2Z_apply_zero_zero,
      mkSL2Z_apply_zero_one] at h00 h01
    norm_num at h00 h01
    have hc2 : 2 * g 1 0 = -3 * g 0 0 + g 0 1 := by linear_combination h00
    have hd2 : 2 * g 1 1 = -g 0 0 - 3 * g 0 1 := by linear_combination h01
    have hdet := fin_two_mul_sub_mul_eq_one g
    have hsum : g 0 0 ^ 2 + g 0 1 ^ 2 = -2 := by
      have h4 : 2 * (g 0 0 ^ 2 + g 0 1 ^ 2) = -4 * (g 0 0 * g 1 1 - g 0 1 * g 1 0) := by
        calc 2 * (g 0 0 ^ 2 + g 0 1 ^ 2)
            = -2 * (g 0 0 * (-g 0 0 - 3 * g 0 1) - g 0 1 * (-3 * g 0 0 + g 0 1)) := by ring
          _ = -2 * (g 0 0 * (2 * g 1 1) - g 0 1 * (2 * g 1 0)) := by rw [hc2, hd2]
          _ = -4 * (g 0 0 * g 1 1 - g 0 1 * g 1 0) := by ring
      rw [hdet] at h4
      omega
    nlinarith [sq_nonneg (g 0 0), sq_nonneg (g 0 1)]

/-- `ModularGroup.S` is not `SL(2, ℤ)`-conjugate to `-ModularGroup.S`. -/
theorem not_conj_S_neg_S :
    ¬ ∃ g : SL(2, ℤ), g * ModularGroup.S = (-ModularGroup.S) * g := by
  rintro ⟨g, h⟩
  have h00 := congrArg (fun X : SL(2, ℤ) ↦ X 0 0) h
  have h01 := congrArg (fun X : SL(2, ℤ) ↦ X 0 1) h
  simp only [coe_neg, Matrix.neg_apply, coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    ModularGroup.coe_S] at h00 h01
  norm_num at h00 h01
  have hbc : g 0 1 = g 1 0 := by linear_combination h00
  have had : g 0 0 = -g 1 1 := by linear_combination -h01
  have hdet := fin_two_mul_sub_mul_eq_one g
  rw [hbc, had] at hdet
  nlinarith [sq_nonneg (g 1 0), sq_nonneg (g 1 1)]

/-- `elliptic3Mat` is not `SL(2, ℤ)`-conjugate to `-elliptic3Mat`. -/
theorem not_conj_elliptic3Mat_neg :
    ¬ ∃ g : SL(2, ℤ), g * elliptic3Mat = (-elliptic3Mat) * g := by
  rintro ⟨g, h⟩
  have h00 := congrArg (fun X : SL(2, ℤ) ↦ X 0 0) h
  have h01 := congrArg (fun X : SL(2, ℤ) ↦ X 0 1) h
  simp only [coe_neg, Matrix.neg_apply, coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    elliptic3Mat, mkSL2Z_apply_zero_zero, mkSL2Z_apply_zero_one, mkSL2Z_apply_one_zero,
    mkSL2Z_apply_one_one] at h00 h01
  have hc2 : 2 * g 1 0 = -6 * g 0 0 + 5 * g 0 1 := by linear_combination -h00
  have hd : g 1 1 = -g 0 0 := by
    have : 2 * g 1 1 = -2 * g 0 0 := by linear_combination -h01
    omega
  have hdet := fin_two_mul_sub_mul_eq_one g
  have h4 : (2 * g 0 0 - 3 * g 0 1) ^ 2 + g 0 1 ^ 2 = -4 := by
    calc (2 * g 0 0 - 3 * g 0 1) ^ 2 + g 0 1 ^ 2
        = -(4 * (g 0 0 * g 1 1) - 2 * g 0 1 * (2 * g 1 0)) := by rw [hc2, hd]; ring
      _ = -4 * (g 0 0 * g 1 1 - g 0 1 * g 1 0) := by ring
      _ = -4 := by rw [hdet]; ring
  nlinarith [sq_nonneg (2 * g 0 0 - 3 * g 0 1), sq_nonneg (g 0 1)]

end LevelThree

/-! ### Section 5.2: Coset Decomposition of `\Gamma(1)` Modulo `\Gamma_{\theta, 4}` -/

section LevelFour

/-- The 24 explicit representatives of `SL(2, ℤ)` modulo `±Γ(4)` from Section 5.2 of Matsuda. -/
@[expose]
def gamma4PmRep (i : Fin 24) : SL(2, ℤ) :=
  match i.1 with
  | 0 => mkSL2Z 1 0 0 1 (by decide)
  | 1 => mkSL2Z 1 0 2 1 (by decide)
  | 2 => mkSL2Z 1 2 0 1 (by decide)
  | 3 => mkSL2Z 1 2 2 5 (by decide)
  | 4 => mkSL2Z 0 (-1) 1 0 (by decide)
  | 5 => mkSL2Z 0 (-1) 1 2 (by decide)
  | 6 => mkSL2Z 2 (-1) 1 0 (by decide)
  | 7 => mkSL2Z 2 3 1 2 (by decide)
  | 8 => mkSL2Z 1 1 0 1 (by decide)
  | 9 => mkSL2Z 1 (-1) 0 1 (by decide)
  | 10 => mkSL2Z 1 1 2 3 (by decide)
  | 11 => mkSL2Z 1 (-1) 2 (-1) (by decide)
  | 12 => mkSL2Z 2 1 1 1 (by decide)
  | 13 => mkSL2Z (-2) 1 1 (-1) (by decide)
  | 14 => mkSL2Z 0 (-1) 1 (-1) (by decide)
  | 15 => mkSL2Z 0 (-1) 1 1 (by decide)
  | 16 => mkSL2Z 1 1 1 2 (by decide)
  | 17 => mkSL2Z (-1) 1 1 (-2) (by decide)
  | 18 => mkSL2Z (-1) (-1) 1 0 (by decide)
  | 19 => mkSL2Z 1 (-1) 1 0 (by decide)
  | 20 => mkSL2Z 1 0 1 1 (by decide)
  | 21 => mkSL2Z (-1) 0 1 (-1) (by decide)
  | 22 => mkSL2Z 1 (-2) 1 (-1) (by decide)
  | _ => mkSL2Z (-1) (-2) 1 1 (by decide)

/-- Definitional equation for `gamma4PmRep`. -/
theorem gamma4PmRep_def (i : Fin 24) :
    gamma4PmRep i = match i.1 with
      | 0 => mkSL2Z 1 0 0 1 (by decide)
      | 1 => mkSL2Z 1 0 2 1 (by decide)
      | 2 => mkSL2Z 1 2 0 1 (by decide)
      | 3 => mkSL2Z 1 2 2 5 (by decide)
      | 4 => mkSL2Z 0 (-1) 1 0 (by decide)
      | 5 => mkSL2Z 0 (-1) 1 2 (by decide)
      | 6 => mkSL2Z 2 (-1) 1 0 (by decide)
      | 7 => mkSL2Z 2 3 1 2 (by decide)
      | 8 => mkSL2Z 1 1 0 1 (by decide)
      | 9 => mkSL2Z 1 (-1) 0 1 (by decide)
      | 10 => mkSL2Z 1 1 2 3 (by decide)
      | 11 => mkSL2Z 1 (-1) 2 (-1) (by decide)
      | 12 => mkSL2Z 2 1 1 1 (by decide)
      | 13 => mkSL2Z (-2) 1 1 (-1) (by decide)
      | 14 => mkSL2Z 0 (-1) 1 (-1) (by decide)
      | 15 => mkSL2Z 0 (-1) 1 1 (by decide)
      | 16 => mkSL2Z 1 1 1 2 (by decide)
      | 17 => mkSL2Z (-1) 1 1 (-2) (by decide)
      | 18 => mkSL2Z (-1) (-1) 1 0 (by decide)
      | 19 => mkSL2Z 1 (-1) 1 0 (by decide)
      | 20 => mkSL2Z 1 0 1 1 (by decide)
      | 21 => mkSL2Z (-1) 0 1 (-1) (by decide)
      | 22 => mkSL2Z 1 (-2) 1 (-1) (by decide)
      | _ => mkSL2Z (-1) (-2) 1 1 (by decide) := by
  fin_cases i <;> rfl

@[simp]
theorem gamma4PmRep_zero : gamma4PmRep 0 = 1 := mkSL2Z_one

private def gamma4Entries (i : Fin 24) : ZModQuad 4 :=
  match i.1 with
  | 0 => (1, 0, 0, 1)
  | 1 => (1, 0, 2, 1)
  | 2 => (1, 2, 0, 1)
  | 3 => (1, 2, 2, 5)
  | 4 => (0, -1, 1, 0)
  | 5 => (0, -1, 1, 2)
  | 6 => (2, -1, 1, 0)
  | 7 => (2, 3, 1, 2)
  | 8 => (1, 1, 0, 1)
  | 9 => (1, -1, 0, 1)
  | 10 => (1, 1, 2, 3)
  | 11 => (1, -1, 2, -1)
  | 12 => (2, 1, 1, 1)
  | 13 => (-2, 1, 1, -1)
  | 14 => (0, -1, 1, -1)
  | 15 => (0, -1, 1, 1)
  | 16 => (1, 1, 1, 2)
  | 17 => (-1, 1, 1, -2)
  | 18 => (-1, -1, 1, 0)
  | 19 => (1, -1, 1, 0)
  | 20 => (1, 0, 1, 1)
  | 21 => (-1, 0, 1, -1)
  | 22 => (1, -2, 1, -1)
  | _ => (-1, -2, 1, 1)

private lemma sl2ToZModQuad_gamma4PmRep (i : Fin 24) :
    sl2ToZModQuad 4 (gamma4PmRep i) = gamma4Entries i := by
  fin_cases i <;> rfl

private def gamma4Lookup (q : ZModQuad 4) : Fin 24 :=
  ((List.finRange 24).find? fun i : Fin 24 ↦ decide (zmodMatEqPm q (gamma4Entries i))).getD 0

private lemma gamma4Lookup_rep (i : Fin 24) :
    gamma4Lookup (gamma4Entries i) = i ∧ gamma4Lookup (negQuad (gamma4Entries i)) = i := by
  revert i
  decide

private lemma gamma4Lookup_valid (a b c d : ZMod 4) (h : a * d - b * c = 1) :
    zmodMatEqPm (a, b, c, d) (gamma4Entries (gamma4Lookup (a, b, c, d))) := by
  fin_cases a <;> revert b c d h <;> decide

/-- Every matrix `M : SL(2, ℤ)` agrees modulo `4` up to sign with a unique representative
`gamma4PmRep i` (`i : Fin 24`). -/
theorem existsUnique_gamma4PmRep (M : SL(2, ℤ)) :
    ∃! i : Fin 24,
      lambdaHom 4 M = lambdaHom 4 (gamma4PmRep i) ∨
        lambdaHom 4 M = -(lambdaHom 4 (gamma4PmRep i)) :=
  existsUnique_pmRep_of_lookup gamma4PmRep gamma4Entries sl2ToZModQuad_gamma4PmRep
    gamma4Lookup gamma4Lookup_rep gamma4Lookup_valid M

/-- Coset version of `existsUnique_gamma4PmRep` in `SL(2, ℤ) / ±Γ(4)`. -/
theorem existsUnique_gamma4PmRep_center_sup_Gamma (M : SL(2, ℤ)) :
    ∃! i : Fin 24,
      M * (gamma4PmRep i)⁻¹ ∈ Subgroup.center SL(2, ℤ) ⊔ CongruenceSubgroup.Gamma 4 := by
  simpa only [mul_inv_mem_center_sup_Gamma_iff] using existsUnique_gamma4PmRep M

/-- The 6 explicit right coset representatives of `gammaThetaLevel 4` in `SL(2, ℤ)` from
Section 5.2 of Matsuda. -/
@[expose]
def gammaTheta4Rep (i : Fin 6) : SL(2, ℤ) :=
  match i with
  | 0 => mkSL2Z 1 0 0 1 (by decide)
  | 1 => mkSL2Z 1 1 0 1 (by decide)
  | 2 => mkSL2Z 1 2 0 1 (by decide)
  | 3 => mkSL2Z 1 (-1) 0 1 (by decide)
  | 4 => mkSL2Z (-1) 0 1 (-1) (by decide)
  | 5 => mkSL2Z (-1) (-1) 1 0 (by decide)

/-- Definitional equation for `gammaTheta4Rep`. -/
theorem gammaTheta4Rep_def (i : Fin 6) :
    gammaTheta4Rep i = match i with
      | 0 => mkSL2Z 1 0 0 1 (by decide)
      | 1 => mkSL2Z 1 1 0 1 (by decide)
      | 2 => mkSL2Z 1 2 0 1 (by decide)
      | 3 => mkSL2Z 1 (-1) 0 1 (by decide)
      | 4 => mkSL2Z (-1) 0 1 (-1) (by decide)
      | 5 => mkSL2Z (-1) (-1) 1 0 (by decide) := by
  fin_cases i <;> rfl

@[simp]
theorem gammaTheta4Rep_zero : gammaTheta4Rep 0 = 1 := mkSL2Z_one

private lemma gamma4PmRep_cover_gammaTheta4Rep (j : Fin 24) :
    ∃ i : Fin 6, gamma4PmRep j * (gammaTheta4Rep i)⁻¹ ∈ gammaThetaLevel 4 := by
  refine ⟨![0, 2, 2, 0, 0, 2, 2, 0, 1, 3, 3, 1, 3, 1, 3, 1, 4, 5, 5, 4, 5, 4, 5, 4] j, ?_⟩
  rw [mem_gammaThetaLevel_iff]
  fin_cases j <;> decide

private lemma gammaTheta4Rep_disjoint (i₁ i₂ : Fin 6)
    (h : gammaTheta4Rep i₁ * (gammaTheta4Rep i₂)⁻¹ ∈ gammaThetaLevel 4) : i₁ = i₂ := by
  rw [mem_gammaThetaLevel_iff] at h
  fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | exact absurd h (by decide)

/-- Every `M : SL(2, ℤ)` belongs to a unique right coset `Γ_{θ, 4} * gammaTheta4Rep i`
(`i : Fin 6`). -/
theorem existsUnique_gammaTheta4Rep (M : SL(2, ℤ)) :
    ∃! i : Fin 6, M * (gammaTheta4Rep i)⁻¹ ∈ gammaThetaLevel 4 :=
  existsUnique_thetaRep_of_pmRep gamma4PmRep gammaTheta4Rep existsUnique_gamma4PmRep
    gamma4PmRep_cover_gammaTheta4Rep gammaTheta4Rep_disjoint M

/-- Explicit right coset decomposition of `SL(2, ℤ)` modulo `gammaThetaLevel 4`. -/
theorem gammaThetaLevel_four_right_coset_decomp :
    (Set.univ : Set SL(2, ℤ)) =
      ⋃ i : Fin 6, (fun g ↦ g * gammaTheta4Rep i) '' (gammaThetaLevel 4 : Set SL(2, ℤ)) :=
  right_coset_decomp_of_existsUnique gammaTheta4Rep existsUnique_gammaTheta4Rep

/-- Pairwise disjointness of the 6 right cosets `Γ_{θ, 4} * gammaTheta4Rep i`. -/
theorem gammaThetaLevel_four_right_coset_pairwiseDisjoint :
    Pairwise fun i j : Fin 6 ↦
      Disjoint ((fun g ↦ g * gammaTheta4Rep i) '' (gammaThetaLevel 4 : Set SL(2, ℤ)))
        ((fun g ↦ g * gammaTheta4Rep j) '' (gammaThetaLevel 4 : Set SL(2, ℤ))) :=
  right_coset_pairwiseDisjoint_of_existsUnique gammaTheta4Rep existsUnique_gammaTheta4Rep

/-- The index of `gammaThetaLevel 4` in `SL(2, ℤ)` is `6`. -/
@[simp]
theorem index_gammaThetaLevel_four : (gammaThetaLevel 4).index = 6 :=
  index_eq_of_existsUnique_right_coset gammaTheta4Rep existsUnique_gammaTheta4Rep

private lemma gammaTheta4Rep_smul_infty (i : Fin 6) :
    (mapGL ℚ (gammaTheta4Rep i)) • (∞ : OnePoint ℚ) = ∞ ∨
      (mapGL ℚ (gammaTheta4Rep i)) • (∞ : OnePoint ℚ) = ((-1 : ℚ) : OnePoint ℚ) := by
  fin_cases i <;> simp [gammaTheta4Rep, OnePoint.smul_infty_eq_ite]

/-- Every cusp `c : OnePoint ℚ` is `gammaThetaLevel 4`-equivalent to either `∞` or `-1`. -/
theorem cusp_orbits_gammaThetaLevel_four (c : OnePoint ℚ) :
    (∃ g ∈ gammaThetaLevel 4, (mapGL ℚ g) • (∞ : OnePoint ℚ) = c) ∨
      (∃ g ∈ gammaThetaLevel 4, (mapGL ℚ g) • ((-1 : ℚ) : OnePoint ℚ) = c) :=
  cusp_orbits_of_existsUnique_right_coset gammaTheta4Rep existsUnique_gammaTheta4Rep
    gammaTheta4Rep_smul_infty c

/-- The cusps `∞` and `-1` are inequivalent under `gammaThetaLevel 4`. -/
theorem not_gammaThetaLevel_four_equiv_infty_neg_one :
    ¬ ∃ g ∈ gammaThetaLevel 4, (mapGL ℚ g) • (∞ : OnePoint ℚ) = ((-1 : ℚ) : OnePoint ℚ) :=
  not_gammaThetaLevel_equiv_infty_neg_one 4 (by decide)

/-- The non-`±S` elliptic representative `[[2, -5], [1, -2]]` of `gammaThetaLevel 4` from
Theorem 5.4 of Matsuda. -/
@[expose]
def elliptic4Mat : SL(2, ℤ) := mkSL2Z 2 (-5) 1 (-2) (by decide)

/-- Definitional equation for `elliptic4Mat`. -/
theorem elliptic4Mat_def : elliptic4Mat = mkSL2Z 2 (-5) 1 (-2) (by decide) := rfl

/-- `elliptic4Mat` belongs to `gammaThetaLevel 4`. -/
theorem elliptic4Mat_mem_gammaThetaLevel_four : elliptic4Mat ∈ gammaThetaLevel 4 := by
  rw [mem_gammaThetaLevel_iff]
  decide

/-- `elliptic4Mat` is elliptic. -/
@[simp]
theorem isElliptic_elliptic4Mat : IsElliptic elliptic4Mat := by
  rw [isElliptic_iff]
  decide

/-- Every elliptic element of `gammaThetaLevel 4` has trace zero. -/
theorem trace_eq_zero_of_mem_gammaThetaLevel_four_of_isElliptic {E : SL(2, ℤ)}
    (hE : E ∈ gammaThetaLevel 4) (hEll : IsElliptic E) : E 0 0 + E 1 1 = 0 := by
  rw [mem_gammaThetaLevel_iff_modEq] at hE
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hE.1
  have hk' : E 1 1 - E 0 0 = 4 * k := by simpa using hk
  have h2 : (2 : ℤ) ∣ E 0 0 + E 1 1 := by
    refine ⟨E 0 0 + 2 * k, ?_⟩
    linarith [hk']
  rcases (isElliptic_iff_trace_mem E).mp hEll with htr | htr | htr <;> omega

private lemma gammaTheta4Rep_conj_S (i : Fin 6) :
    (i = 0 ∧ gammaTheta4Rep i * ModularGroup.S * (gammaTheta4Rep i)⁻¹ = ModularGroup.S) ∨
      (i = 2 ∧ gammaTheta4Rep i * ModularGroup.S * (gammaTheta4Rep i)⁻¹ = elliptic4Mat) ∨
      gammaTheta4Rep i * ModularGroup.S * (gammaTheta4Rep i)⁻¹ ∉ gammaThetaLevel 4 := by
  fin_cases i
  · left; refine ⟨rfl, ?_⟩; simp
  · right; right; rw [mem_gammaThetaLevel_iff]; decide
  · right; left; refine ⟨rfl, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> decide
  · right; right; rw [mem_gammaThetaLevel_iff]; decide
  · right; right; rw [mem_gammaThetaLevel_iff]; decide
  · right; right; rw [mem_gammaThetaLevel_iff]; decide

/-- Classification of elliptic elements of `gammaThetaLevel 4` up to `gammaThetaLevel 4`-conjugacy
(Theorem 5.4 of Matsuda). -/
theorem elliptic_gammaThetaLevel_four :
    ∀ E : SL(2, ℤ), E ∈ gammaThetaLevel 4 ∧ IsElliptic E ↔
      ∃ g ∈ gammaThetaLevel 4,
        g * E * g⁻¹ = ModularGroup.S ∨ g * E * g⁻¹ = -ModularGroup.S ∨
          g * E * g⁻¹ = elliptic4Mat ∨ g * E * g⁻¹ = -elliptic4Mat := by
  intro E
  constructor
  · rintro ⟨hE, hEll⟩
    have htr : E 0 0 + E 1 1 = 0 :=
      trace_eq_zero_of_mem_gammaThetaLevel_four_of_isElliptic hE hEll
    obtain ⟨M, hM⟩ := exists_conj_eq_pm_S_of_trace_zero htr
    obtain ⟨i, hi, -⟩ := existsUnique_gammaTheta4Rep M⁻¹
    have hg : gammaTheta4Rep i * M ∈ gammaThetaLevel 4 := by
      have hinv := (gammaThetaLevel 4).inv_mem hi
      simpa [_root_.mul_inv_rev] using hinv
    have hconj : (gammaTheta4Rep i * M) * E * (gammaTheta4Rep i * M)⁻¹ =
        gammaTheta4Rep i * (M * E * M⁻¹) * (gammaTheta4Rep i)⁻¹ := by
      simp [mul_assoc, _root_.mul_inv_rev]
    have hmem : (gammaTheta4Rep i * M) * E * (gammaTheta4Rep i * M)⁻¹ ∈ gammaThetaLevel 4 :=
      (gammaThetaLevel 4).mul_mem ((gammaThetaLevel 4).mul_mem hg hE)
        ((gammaThetaLevel 4).inv_mem hg)
    rcases gammaTheta4Rep_conj_S i with ⟨_, hS⟩ | ⟨_, hE4⟩ | hnot
    · refine ⟨gammaTheta4Rep i * M, hg, ?_⟩
      rcases hM with hM | hM
      · left; rw [hconj, hM, hS]
      · right; left; rw [hconj, hM]; simp [hS]
    · refine ⟨gammaTheta4Rep i * M, hg, ?_⟩
      rcases hM with hM | hM
      · right; right; left; rw [hconj, hM, hE4]
      · right; right; right; rw [hconj, hM]; simp [hE4]
    · exfalso
      rcases hM with hM | hM
      · rw [hconj, hM] at hmem; exact hnot hmem
      · rw [hconj, hM] at hmem
        simp only [mul_neg, neg_mul, neg_mem_gammaThetaLevel_iff] at hmem
        exact hnot hmem
  · rintro ⟨g, hg, h⟩
    have hmem_conj : g * E * g⁻¹ ∈ gammaThetaLevel 4 := by
      rcases h with h | h | h | h
      · rw [h]; exact S_mem_gammaThetaLevel 4
      · rw [h, neg_mem_gammaThetaLevel_iff]; exact S_mem_gammaThetaLevel 4
      · rw [h]; exact elliptic4Mat_mem_gammaThetaLevel_four
      · rw [h, neg_mem_gammaThetaLevel_iff]; exact elliptic4Mat_mem_gammaThetaLevel_four
    have hmem : E ∈ gammaThetaLevel 4 := by
      have h1 := (gammaThetaLevel 4).mul_mem ((gammaThetaLevel 4).inv_mem hg)
        ((gammaThetaLevel 4).mul_mem hmem_conj hg)
      simpa [mul_assoc] using h1
    have hEll_conj : IsElliptic (g * E * g⁻¹) := by
      rcases h with h | h | h | h <;> rw [h] <;> simp
    exact ⟨hmem, (isElliptic_conj g E).mp hEll_conj⟩

/-- `ModularGroup.S` and `elliptic4Mat` are not `gammaThetaLevel 4`-equivalent up to sign
(Theorem 5.4 of Matsuda). -/
theorem not_equiv_S_elliptic4Mat_gammaThetaLevel_four :
    ¬ ∃ g ∈ gammaThetaLevel 4,
      g * ModularGroup.S = elliptic4Mat * g ∨ -(g * ModularGroup.S) = elliptic4Mat * g := by
  rintro ⟨g, hg, h | h⟩
  · have h00 := congrArg (fun X : SL(2, ℤ) ↦ X 0 0) h
    have h01 := congrArg (fun X : SL(2, ℤ) ↦ X 0 1) h
    simp only [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S, elliptic4Mat,
      mkSL2Z_apply_zero_zero, mkSL2Z_apply_zero_one] at h00 h01
    norm_num at h00 h01
    have hc5 : 5 * g 1 0 = 2 * g 0 0 - g 0 1 := by linear_combination h00
    have hd5 : 5 * g 1 1 = g 0 0 + 2 * g 0 1 := by linear_combination h01
    rw [mem_gammaThetaLevel_iff] at hg
    have h5mod4 : (5 : ZMod 4) = 1 := by decide
    have hd4 : (g 1 1 : ZMod 4) = (g 0 0 : ZMod 4) + (2 : ZMod 4) * (g 0 1 : ZMod 4) := by
      calc (g 1 1 : ZMod 4)
          = (5 : ZMod 4) * (g 1 1 : ZMod 4) := by rw [h5mod4, one_mul]
        _ = ((5 * g 1 1 : ℤ) : ZMod 4) := by push_cast; rfl
        _ = ((g 0 0 + 2 * g 0 1 : ℤ) : ZMod 4) := by rw [hd5]
        _ = (g 0 0 : ZMod 4) + (2 : ZMod 4) * (g 0 1 : ZMod 4) := by push_cast; rfl
    have h2b4 : (2 : ZMod 4) * (g 0 1 : ZMod 4) = 0 := by
      calc (2 : ZMod 4) * (g 0 1 : ZMod 4)
          = (g 1 1 : ZMod 4) - (g 0 0 : ZMod 4) := by rw [hd4]; ring
        _ = 0 := by rw [hg.1, sub_self]
    have hc4 : (g 1 0 : ZMod 4) = (2 : ZMod 4) * (g 0 0 : ZMod 4) - (g 0 1 : ZMod 4) := by
      calc (g 1 0 : ZMod 4)
          = (5 : ZMod 4) * (g 1 0 : ZMod 4) := by rw [h5mod4, one_mul]
        _ = ((5 * g 1 0 : ℤ) : ZMod 4) := by push_cast; rfl
        _ = ((2 * g 0 0 - g 0 1 : ℤ) : ZMod 4) := by rw [hc5]
        _ = (2 : ZMod 4) * (g 0 0 : ZMod 4) - (g 0 1 : ZMod 4) := by push_cast; rfl
    have h2a4 : (2 : ZMod 4) * (g 0 0 : ZMod 4) = 0 := by
      calc (2 : ZMod 4) * (g 0 0 : ZMod 4)
          = (g 1 0 : ZMod 4) + (g 0 1 : ZMod 4) := by rw [hc4]; ring
        _ = 0 := by rw [hg.2]; ring
    have ha2 : (g 0 0 : ZMod 2) = 0 := by
      have h2aZ : (4 : ℤ) ∣ 2 * g 0 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (by
        push_cast; exact h2a4)
      have h2Z : (2 : ℤ) ∣ g 0 0 := by omega
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2Z
    have hb2 : (g 0 1 : ZMod 2) = 0 := by
      have h2bZ : (4 : ℤ) ∣ 2 * g 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp (by
        push_cast; exact h2b4)
      have h2Z : (2 : ℤ) ∣ g 0 1 := by omega
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2Z
    have hdet := congrArg (Int.cast : ℤ → ZMod 2) (fin_two_mul_sub_mul_eq_one g)
    push_cast at hdet
    rw [ha2, hb2, zero_mul, zero_mul, sub_self] at hdet
    exact absurd hdet (by decide)
  · have h00 := congrArg (fun X : SL(2, ℤ) ↦ X 0 0) h
    have h01 := congrArg (fun X : SL(2, ℤ) ↦ X 0 1) h
    simp only [coe_neg, Matrix.neg_apply, coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      ModularGroup.coe_S, elliptic4Mat, mkSL2Z_apply_zero_zero,
      mkSL2Z_apply_zero_one] at h00 h01
    norm_num at h00 h01
    have hc5 : 5 * g 1 0 = 2 * g 0 0 + g 0 1 := by linear_combination h00
    have hd5 : 5 * g 1 1 = -g 0 0 + 2 * g 0 1 := by linear_combination h01
    have hdet := fin_two_mul_sub_mul_eq_one g
    have h5 : g 0 0 ^ 2 + g 0 1 ^ 2 = -5 := by
      calc g 0 0 ^ 2 + g 0 1 ^ 2
          = -(g 0 0 * (5 * g 1 1) - g 0 1 * (5 * g 1 0)) := by rw [hc5, hd5]; ring
        _ = -5 * (g 0 0 * g 1 1 - g 0 1 * g 1 0) := by ring
        _ = -5 := by rw [hdet]; ring
    nlinarith [sq_nonneg (g 0 0), sq_nonneg (g 0 1)]

/-- `elliptic4Mat` is not `SL(2, ℤ)`-conjugate to `-elliptic4Mat`. -/
theorem not_conj_elliptic4Mat_neg :
    ¬ ∃ g : SL(2, ℤ), g * elliptic4Mat = (-elliptic4Mat) * g := by
  rintro ⟨g, h⟩
  have h00 := congrArg (fun X : SL(2, ℤ) ↦ X 0 0) h
  have h01 := congrArg (fun X : SL(2, ℤ) ↦ X 0 1) h
  simp only [coe_neg, Matrix.neg_apply, coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    elliptic4Mat, mkSL2Z_apply_zero_zero, mkSL2Z_apply_zero_one, mkSL2Z_apply_one_zero,
    mkSL2Z_apply_one_one] at h00 h01
  have hc5 : 5 * g 1 0 = 4 * g 0 0 + g 0 1 := by linear_combination -h00
  have hd : g 1 1 = -g 0 0 := by
    have : 5 * g 1 1 = -5 * g 0 0 := by linear_combination -h01
    omega
  have hdet := fin_two_mul_sub_mul_eq_one g
  have h5 : (2 * g 0 0 + g 0 1) ^ 2 + g 0 0 ^ 2 = -5 := by
    calc (2 * g 0 0 + g 0 1) ^ 2 + g 0 0 ^ 2
        = -(5 * (g 0 0 * g 1 1) - g 0 1 * (5 * g 1 0)) := by rw [hc5, hd]; ring
      _ = -5 * (g 0 0 * g 1 1 - g 0 1 * g 1 0) := by ring
      _ = -5 := by rw [hdet]; ring
  nlinarith [sq_nonneg (2 * g 0 0 + g 0 1), sq_nonneg (g 0 0)]

end LevelFour

end Papers.arxiv_2602_22471
