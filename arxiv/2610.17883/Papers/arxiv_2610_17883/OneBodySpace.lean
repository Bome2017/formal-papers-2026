module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Kwaśnicki, Marcin Napiórkowski,
   Sören Petrat, Michał Pietruszka, "Dynamics of low energy wave packets in the one-dimensional
   quantum Heisenberg ferromagnet", arXiv:2610.17883 (v1), https://arxiv.org/abs/2610.17883.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17883.Defs
public import Papers.arxiv_2610_17883.SpectralAnalysis

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Papers.arxiv_2610_17883.SingularOperators
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# One-Body Hilbert Space, Cosine Modes, and Effective Hamiltonian `h_{Λ,K}`

This module formalizes Section 2.2 of
`arXiv:2610.17883v1`, including Definition 2.1, Remark 2.2(a)–(c), and the one-body Hamiltonian
`h_{Λ,K}` (`\eqref{eq_onebody_Ham}`).

## Main declarations

- `Papers.arxiv_2610_17883.RLset`, `IsOneBodySymm`, `OneBodySpace`, `isOneBodySymm_iff_rev`,
  `mem_oneBodySpace_iff`, `mem_oneBodySpace_iff_rev`: symmetry index set `\mathcal{R}_L` and
  one-body Hilbert space `\mathcal{H}_{K,L}^{(1)}` (Definition 2.1, `\eqref{H_1_def}`).
- `Papers.arxiv_2610_17883.extendOneBodyFn`, `extendOneBodyFn_zero`, `extendOneBodyFn_add_L`,
  `extendOneBodyFn_neg`, `extendOneBodyFn_eq_apply`, `extendOneBodyFn_fin`,
  `isOneBodySymm_of_int_symm`, `extendOneBodyFn_of_int_symm`, `remark_2_2_a_converse`:
  extension to `\mathbb{Z}` satisfying `\eqref{eq:symmetries_of_f}` and its converse
  (Remark 2.2(a)).
- `Papers.arxiv_2610_17883.oneBodySpaceEquiv`, `finrank_oneBodySpace`,
  `finrank_oneBodySpace_eq`: explicit linear equivalence and dimension formula
  `\eqref{appendix_J_def}` (Remark 2.2(b)).
- `Papers.arxiv_2610_17883.oneBodyHamOp`, `oneBodyHamOp_apply`, `oneBodyHamOp_mem_oneBodySpace`,
  `oneBodyHamOp_isSelfAdjoint`, `oneBodyHamSubOp`, `oneBodyHamSubOp_isSelfAdjoint`:
  one-body Hamiltonian `h_{Λ,K}` (`\eqref{eq_onebody_Ham}`) as `hDeltaCLM L (deltaParam L K)` and
  its self-adjoint restriction to `OneBodySpace L K`.
- `Papers.arxiv_2610_17883.cosModeVec`, `cosModeVec_mem_oneBodySpace`, `inner_cosModeVec_eq`,
  `cosModeVec_linearIndependent`, `span_cosModeVec_eq_top`, `oneBodyHamOp_cosModeVec_sub`:
  relative cosine modes, exact Gram matrix, linear independence and spanning (Remark 2.2(c)),
  and exact boundary-defect formula under `h_{Λ,K}`.

## Source correspondence

- `Spin_waves_dynamics_12102026_v3_MK_SP_MN.tex`:
  Section 2.2 (`\label{sec_onebody_discussion_time_evolution}`, lines 480–570): Definition 2.1
  (`\eqref{H_1_def}`), Remark 2.2(a)–(c) (`\eqref{eq:symmetries_of_f}`,
  `\eqref{appendix_J_def}`), and `\eqref{eq_onebody_Ham}`.

## Formalization Notes

None for the definitions and results in Section 2.2 formalized in this file.
-/

public section

namespace Papers.arxiv_2610_17883

open scoped BigOperators InnerProductSpace Matrix

/-! ### Private Algebraic and Trigonometric Helpers -/

section Helpers

private lemma neg_one_zpow_mul_self (K : ℤ) : ((-1 : ℂ) ^ K) * ((-1 : ℂ) ^ K) = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show K + K = 2 * K by ring, zpow_mul]; norm_num

private lemma neg_one_zpow_neg (m : ℤ) : (-1 : ℂ) ^ (-m) = (-1 : ℂ) ^ m := by
  rw [zpow_neg]; exact inv_eq_of_mul_eq_one_right (neg_one_zpow_mul_self m)

private lemma neg_one_zpow_of_even {K : ℤ} (hK : Even K) : (-1 : ℂ) ^ K = 1 := by
  rcases hK with ⟨r, rfl⟩; rw [show r + r = 2 * r by ring, zpow_mul]; norm_num

private lemma neg_one_zpow_of_not_even {K : ℤ} (hK : ¬ Even K) : (-1 : ℂ) ^ K = -1 := by
  rcases Int.not_even_iff_odd.mp hK with ⟨r, rfl⟩
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul, zpow_one]; norm_num

private lemma neg_one_zpow_real_eq (K : ℤ) : (((-1 : ℝ) ^ K : ℝ) : ℂ) = (-1 : ℂ) ^ K := by
  by_cases hK : Even K
  · rcases hK with ⟨r, rfl⟩; rw [show r + r = 2 * r by ring, zpow_mul, zpow_mul]; norm_num
  · rcases Int.not_even_iff_odd.mp hK with ⟨r, rfl⟩
    rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      zpow_mul, zpow_mul, zpow_one, zpow_one]; norm_num

private lemma mem_relMomentaSet_rep {L : ℕ} {K : ℤ} {k : ℚ} (hk : k ∈ relMomentaSet L K) :
    (Even K ∧ ∃ m : ℕ, 2 * m < L ∧ k = (m : ℚ)) ∨
      (¬ Even K ∧ ∃ m : ℕ, 2 * m + 1 < L ∧ k = (m : ℚ) + 1 / 2) := by
  rw [relMomentaSet_def] at hk
  by_cases hL : Even L <;> by_cases hK : Even K <;>
    simp only [hL, hK, ↓reduceIte, Finset.mem_image, Finset.mem_range] at hk <;>
    rcases hk with ⟨m, hm, rfl⟩
  · exact Or.inl ⟨hK, m, by omega, rfl⟩
  · exact Or.inr ⟨hK, m, by omega, rfl⟩
  · exact Or.inl ⟨hK, m, by omega, rfl⟩
  · rcases Nat.not_even_iff_odd.mp hL with ⟨q, rfl⟩; exact Or.inr ⟨hK, m, by omega, rfl⟩

private lemma mem_relMomentaSet_two_le {L : ℕ} {K : ℤ} {k : ℚ}
    (hk : k ∈ relMomentaSet L K) : 2 ≤ L := by
  rw [relMomentaSet_def] at hk
  split_ifs at hk <;>
  · rcases Finset.mem_image.mp hk with ⟨m, hm, _⟩; rw [Finset.mem_range] at hm; omega

private lemma mem_relMomentaSet_nonneg {L : ℕ} {K : ℤ} {k : ℚ}
    (hk : k ∈ relMomentaSet L K) : 0 ≤ k := by
  rcases mem_relMomentaSet_rep hk with ⟨_, m, _, rfl⟩ | ⟨_, m, _, rfl⟩ <;> positivity

private lemma cos_two_pi_mul_of_mem_relMomentaSet {L : ℕ} {K : ℤ} {k : ℚ}
    (hk : k ∈ relMomentaSet L K) : Real.cos (2 * Real.pi * (k : ℝ)) = (-1 : ℝ) ^ K := by
  rcases mem_relMomentaSet_rep hk with ⟨hK, m, _, rfl⟩ | ⟨hK, m, _, rfl⟩
  · rcases hK with ⟨r, rfl⟩; rw [show r + r = 2 * r by ring, zpow_mul]; norm_num
    simpa [mul_comm, mul_assoc] using Real.cos_nat_mul_two_pi m
  · rcases Int.not_even_iff_odd.mp hK with ⟨r, rfl⟩
    rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul, zpow_one]; push_cast
    rw [show 2 * Real.pi * ((m : ℝ) + 1 / 2) = (m : ℝ) * (2 * Real.pi) + Real.pi by ring,
      Real.cos_add_pi, Real.cos_nat_mul_two_pi]; norm_num

private lemma sin_two_pi_mul_of_mem_relMomentaSet {L : ℕ} {K : ℤ} {k : ℚ}
    (hk : k ∈ relMomentaSet L K) : Real.sin (2 * Real.pi * (k : ℝ)) = 0 := by
  rcases mem_relMomentaSet_rep hk with ⟨_, m, _, rfl⟩ | ⟨_, m, _, rfl⟩
  · rw [show 2 * Real.pi * ((m : ℚ) : ℝ) = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
  · rw [show 2 * Real.pi * (((m : ℚ) + 1 / 2 : ℚ) : ℝ) =
        ((2 * m + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]

private lemma sum_cos_two_pi_mul_div {L : ℕ} (hL : 1 ≤ L) (n : ℤ) :
    ∑ m ∈ Finset.range L, Real.cos (2 * Real.pi * (n : ℝ) * (m : ℝ) / (L : ℝ)) =
      if (L : ℤ) ∣ n then (L : ℝ) else 0 := by
  have hL_ne : (L : ℂ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (L : ℂ))
  have hterm : ∀ m : ℕ, Real.cos (2 * Real.pi * (n : ℝ) * (m : ℝ) / (L : ℝ)) = (z ^ m).re :=
    fun m ↦ by
      dsimp [z]; rw [← Complex.exp_nat_mul,
        show (m : ℂ) * (2 * Real.pi * Complex.I * (n : ℂ) / (L : ℂ)) =
          (((2 * Real.pi * (n : ℝ) * (m : ℝ) / (L : ℝ) : ℝ)) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
  simp_rw [hterm, ← Complex.re_sum]
  by_cases hdiv : (L : ℤ) ∣ n
  · rcases hdiv with ⟨q, hq⟩
    have hz : z = 1 := by
      dsimp [z]; have hqc : (n : ℂ) = (L : ℂ) * (q : ℂ) := by exact_mod_cast hq
      rw [show 2 * Real.pi * Complex.I * (n : ℂ) / (L : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) by rw [hqc]; field_simp [hL_ne],
        Complex.exp_int_mul_two_pi_mul_I]
    simp [hz, hq]
  · simp only [hdiv, ↓reduceIte]
    have hz_ne : z ≠ 1 := fun hz1 ↦ by
      rcases Complex.exp_eq_one_iff.mp hz1 with ⟨q, hq⟩
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h' := congrArg (fun w ↦ w * (L : ℂ)) hq
      rw [div_mul_cancel₀ _ hL_ne] at h'
      have hnc : (n : ℂ) = ((L : ℤ) * q : ℤ) := by
        simpa [Int.cast_mul] using mul_left_cancel₀ h2pi (by linear_combination h')
      exact hdiv ⟨q, Int.cast_injective hnc⟩
    have hzL : z ^ L = 1 := by
      dsimp [z]; rw [← Complex.exp_nat_mul,
        show (L : ℂ) * (2 * Real.pi * Complex.I * (n : ℂ) / (L : ℂ)) =
          (n : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hL_ne],
        Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hz_ne, hzL, sub_self, zero_div, Complex.zero_re]

end Helpers

/-! ### 1. Definition 2.1: Symmetry Index Set `\mathcal{R}_L` and Space `\mathcal{H}_{K,L}^{(1)}` -/

section OneBodyHilbertSpace

/-- Symmetry index set `\mathcal{R}_L` from Definition 2.1:
`{0, 1, ..., L/2 - 1}` for even `L`, and `{1/2, 3/2, ..., L/2 - 1}` for odd `L`. -/
def RLset (L : ℕ) : Finset ℚ :=
  if Even L then Finset.image (fun m : ℕ ↦ (m : ℚ)) (Finset.range (L / 2))
  else Finset.image (fun m : ℕ ↦ (m : ℚ) + 1 / 2) (Finset.range ((L - 1) / 2))

theorem RLset_def (L : ℕ) :
    RLset L =
      if Even L then Finset.image (fun m : ℕ ↦ (m : ℚ)) (Finset.range (L / 2))
      else Finset.image (fun m : ℕ ↦ (m : ℚ) + 1 / 2) (Finset.range ((L - 1) / 2)) := by rfl

/-- Reflection symmetry condition `\eqref{symmetryR}` defining `\mathcal{H}_{K,L}^{(1)}`
(`\eqref{H_1_def}`): `f(L/2 + R) = (-1)^K f(L/2 - R)` for all `R ∈ \mathcal{R}_L`. -/
def IsOneBodySymm (L : ℕ) (K : ℤ) (f : Fin (L - 1) → ℂ) : Prop :=
  ∀ R ∈ RLset L, ∀ i j : Fin (L - 1),
    (i.1 : ℚ) + 1 = (L : ℚ) / 2 + R → (j.1 : ℚ) + 1 = (L : ℚ) / 2 - R →
    f i = (-1 : ℂ) ^ K * f j

theorem isOneBodySymm_def (L : ℕ) (K : ℤ) (f : Fin (L - 1) → ℂ) :
    IsOneBodySymm L K f ↔
      ∀ R ∈ RLset L, ∀ i j : Fin (L - 1),
        (i.1 : ℚ) + 1 = (L : ℚ) / 2 + R → (j.1 : ℚ) + 1 = (L : ℚ) / 2 - R →
        f i = (-1 : ℂ) ^ K * f j :=
  Iff.rfl

/-- Equivalence of the `\mathcal{R}_L`-symmetry condition `\eqref{H_1_def}` with reversal parity
`f(i.rev) = (-1)^K f(i)` on `Fin (L - 1)`. -/
theorem isOneBodySymm_iff_rev {L : ℕ} {K : ℤ} {f : Fin (L - 1) → ℂ} :
    IsOneBodySymm L K f ↔ ∀ i : Fin (L - 1), f i.rev = (-1 : ℂ) ^ K * f i := by
  constructor
  · intro hf i
    have hL : 2 ≤ L := by have := i.2; omega
    have hhalf : ∀ j : Fin (L - 1), 2 * (j.1 + 1) ≤ L → f j.rev = (-1 : ℂ) ^ K * f j := by
      intro j hj
      have hjrev_q : (j.rev.1 : ℚ) + 1 = (L : ℚ) - ((j.1 : ℚ) + 1) := by
        rw [Fin.val_rev, Nat.cast_sub j.2, Nat.cast_sub (by omega : 1 ≤ L)]; push_cast; ring
      have hmem : (L : ℚ) / 2 - ((j.1 : ℚ) + 1) ∈ RLset L := by
        rw [RLset_def]
        by_cases hLe : Even L
        · rcases hLe with ⟨q, rfl⟩
          simp only [Even.add_self, ↓reduceIte, Finset.mem_image, Finset.mem_range]
          refine ⟨q - 1 - j.1, by omega, ?_⟩
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        · rcases Nat.not_even_iff_odd.mp hLe with ⟨q, rfl⟩
          simp only [Nat.not_even_iff_odd.mpr ⟨q, rfl⟩, ↓reduceIte, Finset.mem_image,
            Finset.mem_range]
          refine ⟨q - 1 - j.1, by omega, ?_⟩
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      exact hf _ hmem j.rev j (by rw [hjrev_q]; ring) (by ring)
    by_cases hle : 2 * (i.1 + 1) ≤ L
    · exact hhalf i hle
    · have h := hhalf i.rev (by rw [Fin.val_rev]; omega); rw [Fin.rev_rev] at h
      calc f i.rev = ((-1 : ℂ) ^ K * (-1 : ℂ) ^ K) * f i.rev := by
            rw [neg_one_zpow_mul_self, one_mul]
        _ = (-1 : ℂ) ^ K * f i := by rw [mul_assoc, ← h]
  · intro hrev R _ i j hi hj
    have hL : 2 ≤ L := by have := i.2; omega
    have hsum : i.1 + j.1 + 2 = L := by exact_mod_cast (by push_cast; linarith :
      ((i.1 + j.1 + 2 : ℕ) : ℚ) = (L : ℚ))
    rw [show i = j.rev from Fin.ext (by rw [Fin.val_rev]; omega)]; exact hrev j

/-- One-body Hilbert space `\mathcal{H}_{K,L}^{(1)}` (`\eqref{H_1_def}`) as a submodule of
`EuclideanSpace ℂ (Fin (L - 1))`, inheriting the standard `\ell^2` inner product. -/
def OneBodySpace (L : ℕ) (K : ℤ) : Submodule ℂ (EuclideanSpace ℂ (Fin (L - 1))) where
  carrier := {f | IsOneBodySymm L K f.ofLp}
  add_mem' := fun {f g} hf hg R hR i j hi hj ↦ by
    simp only [WithLp.ofLp_add, Pi.add_apply, mul_add]; rw [hf R hR i j hi hj, hg R hR i j hi hj]
  zero_mem' := fun _ _ _ _ _ _ ↦ by simp
  smul_mem' := fun c {f} hf R hR i j hi hj ↦ by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; rw [hf R hR i j hi hj]; ring

theorem mem_oneBodySpace_iff {L : ℕ} {K : ℤ} {f : EuclideanSpace ℂ (Fin (L - 1))} :
    f ∈ OneBodySpace L K ↔ IsOneBodySymm L K f.ofLp := Iff.rfl

theorem mem_oneBodySpace_iff_rev {L : ℕ} {K : ℤ} {f : EuclideanSpace ℂ (Fin (L - 1))} :
    f ∈ OneBodySpace L K ↔ ∀ i : Fin (L - 1), f.ofLp i.rev = (-1 : ℂ) ^ K * f.ofLp i :=
  mem_oneBodySpace_iff.trans isOneBodySymm_iff_rev

end OneBodyHilbertSpace

/-! ### 2. Remark 2.2(a): Extension to `\mathbb{Z}` and Converse -/

section IntegerExtension

/-- Extension of `f : Fin (L - 1) → ℂ` to `\mathbb{Z}` satisfying `\eqref{eq:symmetries_of_f}`
(Remark 2.2(a)): zero on multiples of `L`, and `(-1)^{K q} f(r)` on `X = L q + r` with
`1 ≤ r ≤ L - 1`. -/
noncomputable def extendOneBodyFn (L : ℕ) (K : ℤ) (f : Fin (L - 1) → ℂ) (X : ℤ) : ℂ :=
  if h : 1 ≤ L ∧ X % (L : ℤ) ≠ 0 then
    (-1 : ℂ) ^ (K * (X / (L : ℤ))) * f ⟨(X % (L : ℤ) - 1).toNat, by
      have := Int.emod_nonneg X (by omega : (L : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos X (by omega : (0 : ℤ) < L); omega⟩
  else 0

theorem extendOneBodyFn_def (L : ℕ) (K : ℤ) (f : Fin (L - 1) → ℂ) (X : ℤ) :
    extendOneBodyFn L K f X =
      if h : 1 ≤ L ∧ X % (L : ℤ) ≠ 0 then
        (-1 : ℂ) ^ (K * (X / (L : ℤ))) * f ⟨(X % (L : ℤ) - 1).toNat, by
          have := Int.emod_nonneg X (by omega : (L : ℤ) ≠ 0)
          have := Int.emod_lt_of_pos X (by omega : (0 : ℤ) < L); omega⟩
      else 0 := by rfl

@[simp]
theorem extendOneBodyFn_zero (L : ℕ) (K : ℤ) (f : Fin (L - 1) → ℂ) :
    extendOneBodyFn L K f 0 = 0 := by rw [extendOneBodyFn_def]; simp

/-- Pseudo-periodicity `F(X + L) = (-1)^K F(X)` from `\eqref{eq:symmetries_of_f}`. -/
theorem extendOneBodyFn_add_L (L : ℕ) (K : ℤ) (f : Fin (L - 1) → ℂ) (X : ℤ) :
    extendOneBodyFn L K f (X + L) = (-1 : ℂ) ^ K * extendOneBodyFn L K f X := by
  rw [extendOneBodyFn_def, extendOneBodyFn_def]
  by_cases hL : 1 ≤ L
  · have hmod : (X + L) % (L : ℤ) = X % (L : ℤ) := Int.add_emod_right X L
    have hdiv : (X + L) / (L : ℤ) = X / (L : ℤ) + 1 :=
      Int.add_ediv_of_dvd_right (dvd_refl (L : ℤ)) |>.trans (by rw [Int.ediv_self (by omega)])
    by_cases hr : X % (L : ℤ) = 0
    · simp [hL, hmod, hr]
    · have h1 : 1 ≤ L ∧ (X + L) % (L : ℤ) ≠ 0 := ⟨hL, by rw [hmod]; exact hr⟩
      have h2 : 1 ≤ L ∧ X % (L : ℤ) ≠ 0 := ⟨hL, hr⟩
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2), hdiv]
      have hidx : (⟨((X + L) % (L : ℤ) - 1).toNat, by
            have := Int.emod_nonneg (X + L) (by omega : (L : ℤ) ≠ 0)
            have := Int.emod_lt_of_pos (X + L) (by omega : (0 : ℤ) < L); omega⟩ : Fin (L - 1)) =
          ⟨(X % (L : ℤ) - 1).toNat, by
            have := Int.emod_nonneg X (by omega : (L : ℤ) ≠ 0)
            have := Int.emod_lt_of_pos X (by omega : (0 : ℤ) < L); omega⟩ :=
        Fin.ext (by simp [hmod])
      rw [hidx, mul_add, mul_one, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring
  · simp [hL]

/-- Evenness `F(-X) = F(X)` from `\eqref{eq:symmetries_of_f}` for `f` satisfying `IsOneBodySymm`. -/
theorem extendOneBodyFn_neg {L : ℕ} {K : ℤ} {f : Fin (L - 1) → ℂ}
    (hf : IsOneBodySymm L K f) (X : ℤ) :
    extendOneBodyFn L K f (-X) = extendOneBodyFn L K f X := by
  rw [extendOneBodyFn_def, extendOneBodyFn_def]
  by_cases hL : 1 ≤ L
  · have hLpos : (0 : ℤ) < L := by omega
    have hr0 := Int.emod_nonneg X hLpos.ne'; have hrL := Int.emod_lt_of_pos X hLpos
    have hdecomp : (L : ℤ) * (X / (L : ℤ)) + X % (L : ℤ) = X := Int.mul_ediv_add_emod X L
    by_cases hr : X % (L : ℤ) = 0
    · have hneg_mod : (-X) % (L : ℤ) = 0 := by
        rw [show -X = (L : ℤ) * (-(X / (L : ℤ))) by linarith, Int.mul_emod_right]
      simp [hL, hr, hneg_mod]
    · have hneg_eq : -X = (L : ℤ) * (-(X / (L : ℤ)) - 1) + ((L : ℤ) - X % (L : ℤ)) := by linarith
      have hneg_mod : (-X) % (L : ℤ) = (L : ℤ) - X % (L : ℤ) := by
        conv_lhs => rw [hneg_eq]
        rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      have hneg_div : (-X) / (L : ℤ) = -(X / (L : ℤ)) - 1 := by
        conv_lhs => rw [hneg_eq]
        rw [Int.mul_add_ediv_left (-(X / (L : ℤ)) - 1) ((L : ℤ) - X % (L : ℤ)) hLpos.ne',
          Int.ediv_eq_zero_of_lt (by omega : 0 ≤ (L : ℤ) - X % (L : ℤ)) (by omega), add_zero]
      have h1 : 1 ≤ L ∧ (-X) % (L : ℤ) ≠ 0 := ⟨hL, by omega⟩
      have h2 : 1 ≤ L ∧ X % (L : ℤ) ≠ 0 := ⟨hL, hr⟩
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2), hneg_div]
      let i : Fin (L - 1) := ⟨(X % (L : ℤ) - 1).toNat, by omega⟩
      have hidx : (⟨((-X) % (L : ℤ) - 1).toNat, by
            have := Int.emod_nonneg (-X) hLpos.ne'
            have := Int.emod_lt_of_pos (-X) hLpos; omega⟩ : Fin (L - 1)) = i.rev := by
        ext; change ((-X) % (L : ℤ) - 1).toNat = L - 1 - (i.1 + 1); dsimp [i]; omega
      rw [hidx, isOneBodySymm_iff_rev.mp hf i, ← mul_assoc,
        ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
        show K * (-(X / (L : ℤ)) - 1) + K = -(K * (X / (L : ℤ))) by ring, neg_one_zpow_neg]
  · simp [hL]

/-- Agreement of `extendOneBodyFn` with `f` on `{1, ..., L - 1}`. -/
theorem extendOneBodyFn_eq_apply {L : ℕ} (K : ℤ) (f : Fin (L - 1) → ℂ) {X : ℤ}
    (h1 : 1 ≤ X) (h2 : X < (L : ℤ)) :
    extendOneBodyFn L K f X = f ⟨(X - 1).toNat, by omega⟩ := by
  have hmod : X % (L : ℤ) = X := Int.emod_eq_of_lt (by omega) h2
  have hdiv : X / (L : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) h2
  have hcond : 1 ≤ L ∧ X % (L : ℤ) ≠ 0 := ⟨by omega, by omega⟩
  rw [extendOneBodyFn_def, dite_eq_left_of_eq_true (eq_true hcond), hdiv, mul_zero, zpow_zero,
    one_mul]
  congr 1; ext; simp [hmod]

@[simp]
theorem extendOneBodyFn_fin {L : ℕ} (K : ℤ) (f : Fin (L - 1) → ℂ) (i : Fin (L - 1)) :
    extendOneBodyFn L K f ((i.1 : ℤ) + 1) = f i := by
  rw [extendOneBodyFn_eq_apply K f (by omega) (by have := i.2; omega)]; congr 1; ext; simp

/-- Converse (Remark 2.2(a), symmetry part): restricting any even, `(-1)^K`-pseudo-periodic
function on `\mathbb{Z}` to `{1, ..., L - 1}` yields an element satisfying `IsOneBodySymm`. -/
theorem isOneBodySymm_of_int_symm {L : ℕ} (K : ℤ) {F : ℤ → ℂ}
    (hneg : ∀ X : ℤ, F (-X) = F X) (hper : ∀ X : ℤ, F (X + L) = (-1 : ℂ) ^ K * F X) :
    IsOneBodySymm L K (fun i : Fin (L - 1) ↦ F ((i.1 : ℤ) + 1)) :=
  isOneBodySymm_iff_rev.mpr fun i ↦ by
    have hval : ((i.rev.1 : ℤ) + 1) = -((i.1 : ℤ) + 1) + (L : ℤ) := by
      rw [Fin.val_rev]; have := i.2; omega
    rw [hval, hper, hneg]

/-- Converse (Remark 2.2(a), reconstruction part): any `(-1)^K`-pseudo-periodic function `F` on
`\mathbb{Z}` with `F 0 = 0` coincides with the extension of its restriction to `{1, ..., L - 1}`. -/
theorem extendOneBodyFn_of_int_symm {L : ℕ} (hL : 1 ≤ L) (K : ℤ) {F : ℤ → ℂ}
    (hper : ∀ X : ℤ, F (X + L) = (-1 : ℂ) ^ K * F X) (hzero : F 0 = 0) (X : ℤ) :
    extendOneBodyFn L K (fun i : Fin (L - 1) ↦ F ((i.1 : ℤ) + 1)) X = F X := by
  have hshift : ∀ q r : ℤ, F (r + (L : ℤ) * q) = (-1 : ℂ) ^ (K * q) * F r := fun q ↦ by
    induction q using Int.induction_on with
    | zero => intro r; simp
    | succ n ih =>
      intro r
      rw [show r + (L : ℤ) * ((n : ℤ) + 1) = (r + (L : ℤ) * (n : ℤ)) + (L : ℤ) by ring,
        hper, ih r, mul_add, mul_one, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring
    | pred n ih =>
      intro r
      have hstep := hper (r + (L : ℤ) * (-(n : ℤ) - 1))
      rw [show r + (L : ℤ) * (-(n : ℤ) - 1) + (L : ℤ) = r + (L : ℤ) * (-(n : ℤ)) by ring,
        ih r] at hstep
      calc F (r + (L : ℤ) * (-(n : ℤ) - 1))
          = ((-1 : ℂ) ^ K * (-1 : ℂ) ^ K) * F (r + (L : ℤ) * (-(n : ℤ) - 1)) := by
              rw [neg_one_zpow_mul_self, one_mul]
        _ = (-1 : ℂ) ^ (-K) * ((-1 : ℂ) ^ (K * -(n : ℤ)) * F r) := by
            rw [neg_one_zpow_neg]; linear_combination -((-1 : ℂ) ^ K) * hstep
        _ = (-1 : ℂ) ^ (K * (-(n : ℤ) - 1)) * F r := by
            rw [← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; congr 2; ring
  have hr0 := Int.emod_nonneg X (by omega : (L : ℤ) ≠ 0)
  have hX : X = X % (L : ℤ) + (L : ℤ) * (X / (L : ℤ)) := by
    have := Int.mul_ediv_add_emod X L; linarith
  rw [extendOneBodyFn_def]
  by_cases hr : X % (L : ℤ) = 0
  · simp only [hL, hr, ne_eq, not_true_eq_false, and_false, ↓reduceDIte]
    conv_rhs => rw [hX, hshift, hr, hzero, mul_zero]
  · simp only [hL, hr, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
    conv_rhs => rw [hX, hshift]
    congr 2; omega

/-- **Remark 2.2(a) (converse)**: every `F : ℤ → ℂ` satisfying `\eqref{eq:symmetries_of_f}`
restricts to an element of `OneBodySpace L K` whose extension recovers `F`. -/
theorem remark_2_2_a_converse {L : ℕ} (hL : 1 ≤ L) (K : ℤ) {F : ℤ → ℂ}
    (hneg : ∀ X : ℤ, F (-X) = F X) (hper : ∀ X : ℤ, F (X + L) = (-1 : ℂ) ^ K * F X)
    (hzero : F 0 = 0) :
    IsOneBodySymm L K (fun i : Fin (L - 1) ↦ F ((i.1 : ℤ) + 1)) ∧
      ∀ X : ℤ, extendOneBodyFn L K (fun i : Fin (L - 1) ↦ F ((i.1 : ℤ) + 1)) X = F X :=
  ⟨isOneBodySymm_of_int_symm K hneg hper, extendOneBodyFn_of_int_symm hL K hper hzero⟩

end IntegerExtension

/-! ### 3. Remark 2.2(b): Dimension Formula `\eqref{appendix_J_def}` -/

section Dimension

private lemma card_relMomentaSet_le (L : ℕ) (K : ℤ) : (relMomentaSet L K).card ≤ L - 1 := by
  rw [card_relMomentaSet]; split_ifs <;> omega

private lemma card_relMomentaSet_mid {L : ℕ} {K : ℤ} {i : Fin (L - 1)} :
    (¬ i.1 < (relMomentaSet L K).card → ¬ i.rev.1 < (relMomentaSet L K).card →
        i.rev = i ∧ ¬ Even K) ∧
      (i.1 < (relMomentaSet L K).card → i.rev.1 < (relMomentaSet L K).card →
        i.rev = i ∧ Even K) := by
  constructor <;> intro h1 h2 <;>
  · rw [card_relMomentaSet] at h1 h2; rw [Fin.val_rev] at h2
    by_cases hL : Even L
    · rcases hL with ⟨q, rfl⟩
      by_cases hK : Even K <;> simp only [Even.add_self, ↓reduceIte, hK] at h1 h2
      · first | omega | exact ⟨Fin.ext (by rw [Fin.val_rev]; omega), hK⟩
      · first | omega | exact ⟨Fin.ext (by rw [Fin.val_rev]; omega), hK⟩
    · rcases Nat.not_even_iff_odd.mp hL with ⟨q, rfl⟩
      simp only [Nat.not_even_iff_odd.mpr ⟨q, rfl⟩, ↓reduceIte] at h1 h2; omega

/-- Explicit linear equivalence `OneBodySpace L K ≃ₗ[ℂ] (Fin (relMomentaSet L K).card → ℂ)`
restricting `f ∈ \mathcal{H}_{K,L}^{(1)}` to its independent degrees of freedom (Remark 2.2(b)). -/
noncomputable def oneBodySpaceEquiv (L : ℕ) (K : ℤ) :
    OneBodySpace L K ≃ₗ[ℂ] (Fin (relMomentaSet L K).card → ℂ) where
  toFun f j := f.1.ofLp ⟨j.1, lt_of_lt_of_le j.2 (card_relMomentaSet_le L K)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    ⟨WithLp.toLp 2 fun i : Fin (L - 1) ↦
        if h1 : i.1 < (relMomentaSet L K).card then v ⟨i.1, h1⟩
        else if h2 : i.rev.1 < (relMomentaSet L K).card then (-1 : ℂ) ^ K * v ⟨i.rev.1, h2⟩
        else 0,
      mem_oneBodySpace_iff_rev.mpr fun i ↦ by
        change (if h1 : i.rev.1 < _ then _ else _) = (-1 : ℂ) ^ K * (if h1 : i.1 < _ then _ else _)
        by_cases h1 : i.1 < (relMomentaSet L K).card <;>
          by_cases h2 : i.rev.1 < (relMomentaSet L K).card
        · obtain ⟨hrev, hK⟩ := card_relMomentaSet_mid.2 h1 h2
          simp only [h1, h2, ↓reduceDIte, neg_one_zpow_of_even hK, one_mul]
          congr 1; exact Fin.ext (show i.rev.1 = i.1 from congrArg Fin.val hrev)
        · simp only [h1, h2, Fin.rev_rev, ↓reduceDIte]
        · simp only [h1, h2, ↓reduceDIte]
          rw [← mul_assoc, neg_one_zpow_mul_self, one_mul]
        · simp only [h1, h2, Fin.rev_rev, ↓reduceDIte, mul_zero]⟩
  left_inv f := by
    ext i; dsimp only
    by_cases h1 : i.1 < (relMomentaSet L K).card
    · simp [h1]
    · by_cases h2 : i.rev.1 < (relMomentaSet L K).card
      · simp only [h1, h2, ↓reduceDIte]
        have hidx : (⟨i.rev.1, lt_of_lt_of_le h2 (card_relMomentaSet_le L K)⟩ : Fin (L - 1)) =
            i.rev := Fin.ext rfl
        rw [hidx, mem_oneBodySpace_iff_rev.mp f.2 i, ← mul_assoc, neg_one_zpow_mul_self, one_mul]
      · simp only [h1, h2, ↓reduceDIte]
        obtain ⟨hrev, hK⟩ := card_relMomentaSet_mid.1 h1 h2
        have hsym := mem_oneBodySpace_iff_rev.mp f.2 i
        rw [hrev, neg_one_zpow_of_not_even hK, neg_one_mul] at hsym
        exact ((mul_eq_zero.mp (by linear_combination hsym : (2 : ℂ) * f.1.ofLp i = 0)).resolve_left
          (by norm_num)).symm
  right_inv v := by ext j; dsimp only; simp [j.2]

/-- **Remark 2.2(b)**: `\dim \mathcal{H}_{K,L}^{(1)} = |\mathcal{K}_K|`. -/
theorem finrank_oneBodySpace (L : ℕ) (K : ℤ) :
    Module.finrank ℂ (OneBodySpace L K) = (relMomentaSet L K).card := by
  rw [(oneBodySpaceEquiv L K).finrank_eq, Module.finrank_fin_fun]

/-- **Remark 2.2(b), `\eqref{appendix_J_def}`**: explicit dimension formula for
`\mathcal{H}_{K,L}^{(1)}` in terms of the parities of `L` and `K`. -/
theorem finrank_oneBodySpace_eq (L : ℕ) (K : ℤ) :
    Module.finrank ℂ (OneBodySpace L K) =
      if Even L then if Even K then L / 2 else L / 2 - 1 else (L - 1) / 2 := by
  rw [finrank_oneBodySpace, card_relMomentaSet]

end Dimension

/-! ### 4. One-Body Hamiltonian `h_{Λ,K}` (`\eqref{eq_onebody_Ham}`) -/

section OneBodyHamiltonian

/-- Effective one-body Hamiltonian `h_{Λ,K}` (`\eqref{eq_onebody_Ham}`) on
`EuclideanSpace ℂ (Fin (L - 1))`, identified with `hDeltaCLM L (deltaParam L K)`. -/
noncomputable def oneBodyHamOp (L : ℕ) (K : ℤ) :
    EuclideanSpace ℂ (Fin (L - 1)) →L[ℂ] EuclideanSpace ℂ (Fin (L - 1)) :=
  hDeltaCLM L (deltaParam L K)

theorem oneBodyHamOp_def (L : ℕ) (K : ℤ) :
    oneBodyHamOp L K = hDeltaCLM L (deltaParam L K) := by rfl

private lemma hDeltaMat_rev_rev (L : ℕ) (δ : ℝ) (i j : Fin (L - 1)) :
    hDeltaMat L δ i.rev j.rev = hDeltaMat L δ i j := by
  rw [hDeltaMat_def, Matrix.symTridiag_def, Matrix.of_apply, Matrix.of_apply]
  have hdiag : hDeltaDiag L i.rev = hDeltaDiag L i := by
    simp only [hDeltaDiag_def, Fin.val_rev]; have hL : 2 ≤ L := by have := i.2; omega
    by_cases h0 : i.1 = 0
    · simp [h0, show L - 1 - (0 + 1) + 1 = L - 1 by omega]
    · by_cases hl : i.1 + 1 = L - 1
      · simp [hl]
      · simp [h0, hl, show L - 1 - (i.1 + 1) ≠ 0 by omega,
          show L - 1 - (i.1 + 1) + 1 ≠ L - 1 by omega]
  by_cases hij : i = j
  · subst hij; simp [hdiag]
  · have hrev_ne : i.rev ≠ j.rev := fun h ↦ hij (Fin.rev_injective h)
    simp only [hij, hrev_ne, ↓reduceIte, Fin.val_rev]
    have hi := i.2; have hj := j.2
    by_cases h1 : i.1 + 1 = j.1
    · simp [h1, show L - 1 - (j.1 + 1) + 1 = L - 1 - (i.1 + 1) by omega]
    · by_cases h2 : j.1 + 1 = i.1
      · simp [h1, h2, show L - 1 - (i.1 + 1) + 1 = L - 1 - (j.1 + 1) by omega]
      · simp [h1, h2, show L - 1 - (i.1 + 1) + 1 ≠ L - 1 - (j.1 + 1) by omega,
          show L - 1 - (j.1 + 1) + 1 ≠ L - 1 - (i.1 + 1) by omega]

/-- Explicit pointwise action of `oneBodyHamOp L K` matching all three cases of
`\eqref{eq_onebody_Ham}` for `L ≥ 3`. -/
theorem oneBodyHamOp_apply {L : ℕ} (hL : 3 ≤ L) (K : ℤ)
    (f : EuclideanSpace ℂ (Fin (L - 1))) (i : Fin (L - 1)) :
    (oneBodyHamOp L K f).ofLp i =
      if h0 : i.1 = 0 then
        f.ofLp i - (Real.cos (Real.pi * (K : ℝ) / L) : ℂ) * f.ofLp ⟨1, by omega⟩
      else if hlast : i.1 + 1 = L - 1 then
        f.ofLp i - (Real.cos (Real.pi * (K : ℝ) / L) : ℂ) * f.ofLp ⟨i.1 - 1, by omega⟩
      else
        2 * f.ofLp i - (Real.cos (Real.pi * (K : ℝ) / L) : ℂ) *
          (f.ofLp ⟨i.1 + 1, by omega⟩ + f.ofLp ⟨i.1 - 1, by omega⟩) := by
  rw [oneBodyHamOp_def, hDeltaCLM_def]
  have happly : (Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((hDeltaMat L (deltaParam L K)).map Complex.ofReal) f).ofLp i =
      (((hDeltaMat L (deltaParam L K) *ᵥ (fun j ↦ (f.ofLp j).re)) i : ℝ) : ℂ) +
        Complex.I * (((hDeltaMat L (deltaParam L K) *ᵥ (fun j ↦ (f.ofLp j).im)) i : ℝ) : ℂ) := by
    rw [Matrix.toEuclideanCLM_apply_apply]
    simp only [Matrix.map_apply, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [show f j = f.ofLp j from rfl, (Complex.re_add_im (f.ofLp j)).symm]
    ring
  rw [happly, hDeltaMat_mulVec_apply hL, hDeltaMat_mulVec_apply hL, deltaParam_def]
  split_ifs with h0 hlast
  · simp only [Complex.ofReal_sub, Complex.ofReal_mul]
    linear_combination Complex.re_add_im (f.ofLp i) -
      (Real.cos (Real.pi * (K : ℝ) / L) : ℂ) * Complex.re_add_im (f.ofLp ⟨1, by omega⟩)
  · simp only [Complex.ofReal_sub, Complex.ofReal_mul]
    linear_combination Complex.re_add_im (f.ofLp i) -
      (Real.cos (Real.pi * (K : ℝ) / L) : ℂ) * Complex.re_add_im (f.ofLp ⟨i.1 - 1, by omega⟩)
  · simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination 2 * Complex.re_add_im (f.ofLp i) -
      (Real.cos (Real.pi * (K : ℝ) / L) : ℂ) *
        (Complex.re_add_im (f.ofLp ⟨i.1 - 1, by omega⟩) +
          Complex.re_add_im (f.ofLp ⟨i.1 + 1, by omega⟩))

/-- `OneBodySpace L K` is invariant under `oneBodyHamOp L K`. -/
theorem oneBodyHamOp_mem_oneBodySpace {L : ℕ} {K : ℤ} {f : EuclideanSpace ℂ (Fin (L - 1))}
    (hf : f ∈ OneBodySpace L K) : oneBodyHamOp L K f ∈ OneBodySpace L K := by
  rw [mem_oneBodySpace_iff_rev] at hf ⊢
  intro i
  rw [oneBodyHamOp_def, hDeltaCLM_def, Matrix.toEuclideanCLM_apply_apply,
    Matrix.toEuclideanCLM_apply_apply, Finset.mul_sum, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.revPerm_apply, Matrix.map_apply, hDeltaMat_rev_rev]
  change ((hDeltaMat L (deltaParam L K) i j : ℝ) : ℂ) * f.ofLp j.rev =
    (-1 : ℂ) ^ K * (((hDeltaMat L (deltaParam L K) i j : ℝ) : ℂ) * f.ofLp j)
  rw [hf j]; ring

/-- `oneBodyHamOp L K` is self-adjoint on `EuclideanSpace ℂ (Fin (L - 1))`. -/
theorem oneBodyHamOp_isSelfAdjoint (L : ℕ) (K : ℤ) : IsSelfAdjoint (oneBodyHamOp L K) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', oneBodyHamOp_def, hDeltaCLM_def,
    Matrix.adjoint_toEuclideanCLM]
  congr 1; ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  rw [(isSymm_hDeltaMat L (deltaParam L K)).apply i j]

/-- Restriction of `oneBodyHamOp L K` to the invariant one-body subspace `OneBodySpace L K`. -/
noncomputable def oneBodyHamSubOp (L : ℕ) (K : ℤ) : OneBodySpace L K →L[ℂ] OneBodySpace L K :=
  ContinuousLinearMap.codRestrict ((oneBodyHamOp L K).comp (OneBodySpace L K).subtypeL)
    (OneBodySpace L K) (fun f ↦ oneBodyHamOp_mem_oneBodySpace f.2)

theorem oneBodyHamSubOp_def (L : ℕ) (K : ℤ) :
    oneBodyHamSubOp L K =
      ContinuousLinearMap.codRestrict ((oneBodyHamOp L K).comp (OneBodySpace L K).subtypeL)
        (OneBodySpace L K) (fun f ↦ oneBodyHamOp_mem_oneBodySpace f.2) := by rfl

@[simp]
theorem oneBodyHamSubOp_apply (L : ℕ) (K : ℤ) (f : OneBodySpace L K) :
    ((oneBodyHamSubOp L K f : OneBodySpace L K) : EuclideanSpace ℂ (Fin (L - 1))) =
      oneBodyHamOp L K f := by rfl

/-- `oneBodyHamSubOp L K` is self-adjoint on `OneBodySpace L K`. -/
theorem oneBodyHamSubOp_isSelfAdjoint (L : ℕ) (K : ℤ) : IsSelfAdjoint (oneBodyHamSubOp L K) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪oneBodyHamOp L K x.1, y.1⟫_ℂ = ⟪x.1, oneBodyHamOp L K y.1⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (oneBodyHamOp_isSelfAdjoint L K)]

end OneBodyHamiltonian

/-! ### 5. Relative Cosine Modes and Remark 2.2(c) -/

section CosineModes

/-- Relative cosine mode vector `X ↦ cos(2π k X / L)` on `{1, ..., L - 1}` (Remark 2.2(c)). -/
noncomputable def cosModeVec (L : ℕ) (k : ℚ) : EuclideanSpace ℂ (Fin (L - 1)) :=
  WithLp.toLp 2 fun i : Fin (L - 1) ↦
    (Real.cos (2 * Real.pi * (k : ℝ) * (i.1 + 1 : ℝ) / L) : ℂ)

theorem cosModeVec_def (L : ℕ) (k : ℚ) :
    cosModeVec L k = WithLp.toLp 2 fun i : Fin (L - 1) ↦
      (Real.cos (2 * Real.pi * (k : ℝ) * (i.1 + 1 : ℝ) / L) : ℂ) := by rfl

@[simp]
theorem cosModeVec_apply (L : ℕ) (k : ℚ) (i : Fin (L - 1)) :
    (cosModeVec L k).ofLp i = (Real.cos (2 * Real.pi * (k : ℝ) * (i.1 + 1 : ℝ) / L) : ℂ) := by rfl

/-- Every relative cosine mode `cosModeVec L k` with `k ∈ relMomentaSet L K` belongs to
`OneBodySpace L K` (Remark 2.2(c)). -/
theorem cosModeVec_mem_oneBodySpace {L : ℕ} {K : ℤ} {k : ℚ} (hk : k ∈ relMomentaSet L K) :
    cosModeVec L k ∈ OneBodySpace L K := by
  have hL : 2 ≤ L := mem_relMomentaSet_two_le hk
  have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  rw [mem_oneBodySpace_iff_rev]
  intro i
  simp only [cosModeVec_apply, ← neg_one_zpow_real_eq, ← Complex.ofReal_mul]
  congr 1
  have hrev : (i.rev.1 + 1 : ℝ) = (L : ℝ) - (i.1 + 1 : ℝ) := by
    rw [Fin.val_rev, Nat.cast_sub i.2, Nat.cast_sub (by omega : 1 ≤ L)]; push_cast; ring
  rw [show 2 * Real.pi * (k : ℝ) * (i.rev.1 + 1 : ℝ) / (L : ℝ) =
      2 * Real.pi * (k : ℝ) - 2 * Real.pi * (k : ℝ) * (i.1 + 1 : ℝ) / (L : ℝ) by
        rw [hrev]; field_simp [hL_ne],
    Real.cos_sub, cos_two_pi_mul_of_mem_relMomentaSet hk,
    sin_two_pi_mul_of_mem_relMomentaSet hk, zero_mul, add_zero]

/-- Exact Gram inner product between relative cosine modes `cosModeVec L k` and `cosModeVec L k'`
for `k, k' ∈ relMomentaSet L K`. -/
theorem inner_cosModeVec_eq {L : ℕ} {K : ℤ} {k k' : ℚ}
    (hk : k ∈ relMomentaSet L K) (hk' : k' ∈ relMomentaSet L K) :
    ⟪cosModeVec L k, cosModeVec L k'⟫_ℂ =
      ((L : ℝ) / 2 * ((if k + k' = 0 then 1 else 0) + (if k = k' then 1 else 0)) - 1 : ℂ) := by
  have hL : 2 ≤ L := mem_relMomentaSet_two_le hk
  have hinner : ⟪cosModeVec L k, cosModeVec L k'⟫_ℂ =
      ((∑ i : Fin (L - 1), Real.cos (2 * Real.pi * (k : ℝ) * (i.1 + 1 : ℝ) / L) *
          Real.cos (2 * Real.pi * (k' : ℝ) * (i.1 + 1 : ℝ) / L) : ℝ) : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [cosModeVec_apply, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul]
    congr 1; ring
  have hrhs : ((L : ℝ) / 2 *
        ((if k + k' = 0 then (1 : ℂ) else 0) + (if k = k' then 1 else 0)) - 1 : ℂ) =
      (((L : ℝ) / 2 *
        ((if k + k' = 0 then (1 : ℝ) else 0) + (if k = k' then 1 else 0)) - 1 : ℝ) : ℂ) := by
    split_ifs <;> push_cast <;> rfl
  rw [hinner, hrhs]; congr 1
  have hrange : ∑ i : Fin (L - 1), Real.cos (2 * Real.pi * (k : ℝ) * (i.1 + 1 : ℝ) / L) *
          Real.cos (2 * Real.pi * (k' : ℝ) * (i.1 + 1 : ℝ) / L) =
      (∑ m ∈ Finset.range L, Real.cos (2 * Real.pi * (k : ℝ) * (m : ℝ) / L) *
          Real.cos (2 * Real.pi * (k' : ℝ) * (m : ℝ) / L)) - 1 := by
    rw [show Finset.range L = Finset.range ((L - 1) + 1) by congr 1; omega, Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one, add_sub_cancel_right]
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; rfl
  have hprod : ∀ m : ℕ, Real.cos (2 * Real.pi * (k : ℝ) * (m : ℝ) / L) *
          Real.cos (2 * Real.pi * (k' : ℝ) * (m : ℝ) / L) =
        (1 / 2 : ℝ) * (Real.cos (2 * Real.pi * ((k : ℝ) + (k' : ℝ)) * (m : ℝ) / L) +
          Real.cos (2 * Real.pi * ((k : ℝ) - (k' : ℝ)) * (m : ℝ) / L)) := fun m ↦ by
    have hadd := Real.cos_add (2 * Real.pi * (k : ℝ) * (m : ℝ) / L)
      (2 * Real.pi * (k' : ℝ) * (m : ℝ) / L)
    have hsub := Real.cos_sub (2 * Real.pi * (k : ℝ) * (m : ℝ) / L)
      (2 * Real.pi * (k' : ℝ) * (m : ℝ) / L)
    rw [show 2 * Real.pi * (k : ℝ) * (m : ℝ) / L + 2 * Real.pi * (k' : ℝ) * (m : ℝ) / L =
        2 * Real.pi * ((k : ℝ) + (k' : ℝ)) * (m : ℝ) / L by ring] at hadd
    rw [show 2 * Real.pi * (k : ℝ) * (m : ℝ) / L - 2 * Real.pi * (k' : ℝ) * (m : ℝ) / L =
        2 * Real.pi * ((k : ℝ) - (k' : ℝ)) * (m : ℝ) / L by ring] at hsub
    linarith
  rw [hrange]; simp_rw [hprod, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hint_pair : ∃ n₁ n₂ : ℤ, (k : ℝ) + (k' : ℝ) = (n₁ : ℝ) ∧ (k : ℝ) - (k' : ℝ) = (n₂ : ℝ) ∧
      ((L : ℤ) ∣ n₁ ↔ k + k' = 0) ∧ ((L : ℤ) ∣ n₂ ↔ k = k') := by
    rcases mem_relMomentaSet_rep hk with ⟨hK, m, hm, rfl⟩ | ⟨hK, m, hm, rfl⟩ <;>
      rcases mem_relMomentaSet_rep hk' with ⟨hK', m', hm', rfl⟩ | ⟨hK', m', hm', rfl⟩
    · refine ⟨(m : ℤ) + (m' : ℤ), (m : ℤ) - (m' : ℤ), by push_cast; rfl, by push_cast; rfl,
        ⟨fun ⟨q, hq⟩ ↦ ?_, fun h0 ↦ ?_⟩, ⟨fun ⟨q, hq⟩ ↦ ?_, fun heq ↦ ?_⟩⟩
      · have hq0 : q = 0 := by nlinarith
        subst hq0; have : m = 0 ∧ m' = 0 := by omega
        simp [this.1, this.2]
      · have : m + m' = 0 := by exact_mod_cast h0
        rw [show (m : ℤ) + (m' : ℤ) = 0 by omega]; exact dvd_zero _
      · have hq0 : q = 0 := by nlinarith
        subst hq0; simp [show m = m' by omega]
      · simp [show m = m' by exact_mod_cast heq]
    · exact absurd hK hK'
    · exact absurd hK' hK
    · refine ⟨(m : ℤ) + (m' : ℤ) + 1, (m : ℤ) - (m' : ℤ), by push_cast; ring, by push_cast; ring,
        ⟨fun ⟨q, hq⟩ ↦ ?_, fun h0 ↦ ?_⟩, ⟨fun ⟨q, hq⟩ ↦ ?_, fun heq ↦ ?_⟩⟩
      · have hq0 : q = 0 := by nlinarith
        subst hq0; omega
      · exfalso
        have : (0 : ℚ) < ((m : ℚ) + 1 / 2) + ((m' : ℚ) + 1 / 2) := by positivity
        linarith
      · have hq0 : q = 0 := by nlinarith
        subst hq0; simp [show m = m' by omega]
      · simp [show m = m' by exact_mod_cast (by linarith : (m : ℚ) = (m' : ℚ))]
  rcases hint_pair with ⟨n₁, n₂, hn₁, hn₂, hd₁, hd₂⟩
  rw [hn₁, hn₂, sum_cos_two_pi_mul_div (by omega) n₁, sum_cos_two_pi_mul_div (by omega) n₂]
  simp only [hd₁, hd₂]; split_ifs <;> ring

private lemma sum_inv_cosWeight_lt_one {L : ℕ} (hL : 2 ≤ L) (K : ℤ) :
    (∑ k ∈ relMomentaSet L K, (if k = 0 then (L : ℝ) else (L : ℝ) / 2)⁻¹) < 1 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  by_cases h0mem : (0 : ℚ) ∈ relMomentaSet L K
  · rw [← Finset.add_sum_erase _ _ h0mem]
    have herase : ∑ q ∈ (relMomentaSet L K).erase 0, (if q = 0 then (L : ℝ) else (L : ℝ) / 2)⁻¹ =
        (((relMomentaSet L K).card - 1 : ℕ) : ℝ) * (2 / (L : ℝ)) := by
      have hcongr : ∑ q ∈ (relMomentaSet L K).erase 0, (if q = 0 then (L : ℝ) else (L : ℝ) / 2)⁻¹ =
          ∑ _q ∈ (relMomentaSet L K).erase 0, (2 / (L : ℝ)) :=
        Finset.sum_congr rfl fun q hq ↦ by
          simp only [(Finset.mem_erase.mp hq).1, ↓reduceIte, inv_div]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem h0mem]
    have hcard_le : 2 * (relMomentaSet L K).card ≤ L := by
      rw [card_relMomentaSet]; split_ifs <;> omega
    have hcard_r : 2 * ((relMomentaSet L K).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hcard_le
    rw [herase, Nat.cast_sub (Finset.one_le_card.mpr ⟨0, h0mem⟩), Nat.cast_one]
    simp only [↓reduceIte]
    rw [show (L : ℝ)⁻¹ + (((relMomentaSet L K).card : ℝ) - 1) * (2 / (L : ℝ)) =
        (2 * ((relMomentaSet L K).card : ℝ) - 1) / (L : ℝ) by field_simp [hL_pos.ne']; ring,
      div_lt_one hL_pos]; linarith
  · have hconst : ∑ q ∈ relMomentaSet L K, (if q = 0 then (L : ℝ) else (L : ℝ) / 2)⁻¹ =
        ((relMomentaSet L K).card : ℝ) * (2 / (L : ℝ)) := by
      have hcongr : ∑ q ∈ relMomentaSet L K, (if q = 0 then (L : ℝ) else (L : ℝ) / 2)⁻¹ =
          ∑ _q ∈ relMomentaSet L K, (2 / (L : ℝ)) :=
        Finset.sum_congr rfl fun q hq ↦ by
          have hq0 : q ≠ 0 := fun h ↦ h0mem (h ▸ hq); simp only [hq0, ↓reduceIte, inv_div]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard_lt : 2 * (relMomentaSet L K).card < L := by
      have hKodd : ¬ Even K := fun hK ↦ h0mem <| by
        rw [relMomentaSet_def]
        by_cases hLe : Even L
        · simp only [hLe, hK, ↓reduceIte, Finset.mem_image, Finset.mem_range]
          exact ⟨0, by omega, by simp⟩
        · simp only [hLe, hK, ↓reduceIte, Finset.mem_image, Finset.mem_range]
          rcases Nat.not_even_iff_odd.mp hLe with ⟨q, rfl⟩; exact ⟨0, by omega, by simp⟩
      rw [card_relMomentaSet]
      by_cases hLe : Even L
      · simp only [hLe, hKodd, ↓reduceIte]; omega
      · simp only [hLe, ↓reduceIte]; rcases Nat.not_even_iff_odd.mp hLe with ⟨q, rfl⟩; omega
    have hcard_r : 2 * ((relMomentaSet L K).card : ℝ) < (L : ℝ) := by exact_mod_cast hcard_lt
    rw [hconst, show ((relMomentaSet L K).card : ℝ) * (2 / (L : ℝ)) =
        (2 * ((relMomentaSet L K).card : ℝ)) / (L : ℝ) by ring, div_lt_one hL_pos]
    exact hcard_r

/-- **Remark 2.2(c) (linear independence)**: the relative cosine modes
`{cosModeVec L k | k ∈ relMomentaSet L K}` are linearly independent over `ℂ`. -/
theorem cosModeVec_linearIndependent (L : ℕ) (K : ℤ) :
    LinearIndependent ℂ (fun k : {k // k ∈ relMomentaSet L K} ↦ cosModeVec L k.1) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  by_cases hempty : IsEmpty {k // k ∈ relMomentaSet L K}
  · intro k; exact hempty.elim k
  obtain ⟨k₀⟩ := not_isEmpty_iff.mp hempty
  have hL : 2 ≤ L := mem_relMomentaSet_two_le k₀.2
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  let w : ℚ → ℝ := fun q ↦ if q = 0 then (L : ℝ) else (L : ℝ) / 2
  have hw_pos : ∀ q, 0 < w q := fun q ↦ by dsimp [w]; split_ifs <;> positivity
  have hgram : ∀ k k' : {k // k ∈ relMomentaSet L K},
      ⟪cosModeVec L k.1, cosModeVec L k'.1⟫_ℂ = (if k = k' then (w k.1 : ℂ) else 0) - 1 := by
    intro k k'; rw [inner_cosModeVec_eq k.2 k'.2]
    have hk0 := mem_relMomentaSet_nonneg k.2; have hk'0 := mem_relMomentaSet_nonneg k'.2
    by_cases hkk' : k = k'
    · subst hkk'
      by_cases h0 : k.1 = 0
      · simp [w, h0]; ring
      · simp [w, h0, show k.1 + k.1 ≠ 0 by linarith [lt_of_le_of_ne hk0 (Ne.symm h0)]]
    · have hne : k.1 ≠ k'.1 := fun h ↦ hkk' (Subtype.ext h)
      simp [hkk', hne, show k.1 + k'.1 ≠ 0 from fun h0 ↦ hne (by linarith)]
  have h0_inner : (⟪∑ k : {k // k ∈ relMomentaSet L K}, c k • cosModeVec L k.1,
      ∑ k' : {k // k ∈ relMomentaSet L K}, c k' • cosModeVec L k'.1⟫_ℂ).re = 0 := by
    rw [hc, inner_zero_left, Complex.zero_re]
  have hmul_conj : ∀ z : ℂ, (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hexpand : (⟪∑ k : {k // k ∈ relMomentaSet L K}, c k • cosModeVec L k.1,
      ∑ k' : {k // k ∈ relMomentaSet L K}, c k' • cosModeVec L k'.1⟫_ℂ).re =
      (∑ k : {k // k ∈ relMomentaSet L K}, w k.1 * ‖c k‖ ^ 2) -
        ‖∑ k : {k // k ∈ relMomentaSet L K}, c k‖ ^ 2 := by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hgram, mul_sub, mul_one,
      Finset.sum_sub_distrib, mul_ite, mul_zero, Complex.sub_re, Complex.re_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [show c k * ((starRingEnd ℂ) (c k) * (w k.1 : ℂ)) =
          (w k.1 : ℂ) * ((starRingEnd ℂ) (c k) * c k) by ring, Complex.re_ofReal_mul, hmul_conj]
    · rw [← Complex.re_sum, ← Finset.sum_mul, ← map_sum, mul_comm, hmul_conj]
  have hcs : ‖∑ k : {k // k ∈ relMomentaSet L K}, c k‖ ^ 2 ≤
      (∑ k : {k // k ∈ relMomentaSet L K}, (w k.1)⁻¹) *
        (∑ k : {k // k ∈ relMomentaSet L K}, w k.1 * ‖c k‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ _) 2).trans ?_
    convert Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k : {k // k ∈ relMomentaSet L K} ↦ (Real.sqrt (w k.1))⁻¹)
      (fun k : {k // k ∈ relMomentaSet L K} ↦ Real.sqrt (w k.1) * ‖c k‖) using 1
    · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hw_pos k.1)), one_mul]
    · congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
      · rw [inv_pow, Real.sq_sqrt (hw_pos k.1).le]
      · rw [mul_pow, Real.sq_sqrt (hw_pos k.1).le]
  have hsum_inv_lt : (∑ k : {k // k ∈ relMomentaSet L K}, (w k.1)⁻¹) < 1 := by
    rw [Finset.sum_coe_sort (relMomentaSet L K) (fun q ↦ (w q)⁻¹)]
    exact sum_inv_cosWeight_lt_one hL K
  have hsum_zero : ∑ k : {k // k ∈ relMomentaSet L K}, w k.1 * ‖c k‖ ^ 2 = 0 := by
    have hnonneg : 0 ≤ ∑ k : {k // k ∈ relMomentaSet L K}, w k.1 * ‖c k‖ ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw_pos k.1).le (sq_nonneg _)
    nlinarith [hexpand, h0_inner, hcs, hsum_inv_lt]
  intro k
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ mul_nonneg (hw_pos j.1).le (sq_nonneg _))).mp hsum_zero k (Finset.mem_univ k)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left (hw_pos k.1).ne'))

/-- **Remark 2.2(c) (spanning)**: the relative cosine modes
`{cosModeVec L k | k ∈ relMomentaSet L K}` span `OneBodySpace L K`. -/
theorem span_cosModeVec_eq_top (L : ℕ) (K : ℤ) :
    Submodule.span ℂ (Set.range fun k : {k // k ∈ relMomentaSet L K} ↦
        (⟨cosModeVec L k.1, cosModeVec_mem_oneBodySpace k.2⟩ : OneBodySpace L K)) = ⊤ := by
  let v : {k // k ∈ relMomentaSet L K} → OneBodySpace L K :=
    fun k ↦ ⟨cosModeVec L k.1, cosModeVec_mem_oneBodySpace k.2⟩
  have hlin : LinearIndependent ℂ v :=
    LinearIndependent.of_comp (OneBodySpace L K).subtype (cosModeVec_linearIndependent L K)
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [finrank_span_eq_card hlin, Fintype.card_coe, finrank_oneBodySpace]

/-- Boundary-defect formula for the action of `h_{Λ,K}` on a relative cosine mode
`cosModeVec L k` (`L ≥ 3`, `k ∈ relMomentaSet L K`):
`(h_{Λ,K} c_k)(X) - E_{K,k} c_k(X) = Γ_{K,k} (δ_{X,1} + (-1)^K δ_{X,L-1})`. -/
theorem oneBodyHamOp_cosModeVec_sub {L : ℕ} (hL : 3 ≤ L) {K : ℤ} {k : ℚ}
    (hk : k ∈ relMomentaSet L K) (i : Fin (L - 1)) :
    (oneBodyHamOp L K (cosModeVec L k)).ofLp i -
        (freePairEnergy L 1 K k : ℂ) * (cosModeVec L k).ofLp i =
      (wavePacketGamma L K k : ℂ) *
        ((if i.1 = 0 then (1 : ℂ) else 0) +
          (-1 : ℂ) ^ K * (if i.1 + 1 = L - 1 then 1 else 0)) := by
  have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  let θ : ℝ := 2 * Real.pi * (k : ℝ) / (L : ℝ)
  have hrec : ∀ x : ℝ,
      Real.cos (θ * (x + 1)) + Real.cos (θ * (x - 1)) = 2 * Real.cos θ * Real.cos (θ * x) :=
    fun x ↦ by
      have h := Real.cos_add_cos (θ * (x + 1)) (θ * (x - 1))
      rw [show (θ * (x + 1) + θ * (x - 1)) / 2 = θ * x by ring,
        show (θ * (x + 1) - θ * (x - 1)) / 2 = θ by ring] at h; linarith
  have hcos_arg : ∀ m : ℕ, 2 * Real.pi * (k : ℝ) * (m + 1 : ℝ) / (L : ℝ) = θ * (m + 1 : ℝ) :=
    fun m ↦ by dsimp [θ]; ring
  rw [oneBodyHamOp_apply hL, freePairEnergy_half_spin, wavePacketGamma_def]
  simp only [cosModeVec_apply, hcos_arg]
  by_cases h0 : i.1 = 0
  · have hnotlast : 1 ≠ L - 1 := by omega
    simp only [h0, ↓reduceDIte, ↓reduceIte, Nat.cast_zero, zero_add, Nat.cast_one, hnotlast,
      mul_zero, add_zero, mul_one]
    have hr := hrec 1
    rw [show (1 : ℝ) - 1 = 0 by ring, show (1 : ℝ) + 1 = 2 by ring, mul_zero, Real.cos_zero,
      mul_one] at hr
    norm_cast; rw [show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num]; dsimp [θ] at hr ⊢
    linear_combination -Real.cos (Real.pi * (K : ℝ) / (L : ℝ)) * hr
  · by_cases hlast : i.1 + 1 = L - 1
    · simp only [h0, hlast, ↓reduceDIte, ↓reduceIte, zero_add, mul_one]
      rw [← neg_one_zpow_real_eq]; norm_cast
      have hi_cast : ((i.1 + 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
        rw [hlast, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
      have hip_cast : ((i.1 - 1 + 1 : ℕ) : ℝ) = (L : ℝ) - 2 := by
        rw [show i.1 - 1 + 1 = L - 2 by omega, Nat.cast_sub (by omega : 2 ≤ L), Nat.cast_ofNat]
      have hr := hrec ((L : ℝ) - 1)
      rw [show ((L : ℝ) - 1) + 1 = (L : ℝ) by ring,
        show ((L : ℝ) - 1) - 1 = (L : ℝ) - 2 by ring] at hr
      have hcosL : Real.cos (θ * (L : ℝ)) = (-1 : ℝ) ^ K := by
        rw [show θ * (L : ℝ) = 2 * Real.pi * (k : ℝ) by dsimp [θ]; field_simp [hL_ne]]
        exact cos_two_pi_mul_of_mem_relMomentaSet hk
      have hcosLm1 : Real.cos (θ * ((L : ℝ) - 1)) = (-1 : ℝ) ^ K * Real.cos θ := by
        rw [show θ * ((L : ℝ) - 1) = 2 * Real.pi * (k : ℝ) - θ by dsimp [θ]; field_simp [hL_ne],
          Real.cos_sub, cos_two_pi_mul_of_mem_relMomentaSet hk,
          sin_two_pi_mul_of_mem_relMomentaSet hk, zero_mul, add_zero]
      rw [hi_cast, hip_cast, show (((Int.negSucc 0 : ℤ) : ℝ)) = -1 by norm_num]
      dsimp [θ] at hr hcosL hcosLm1 ⊢
      linear_combination -Real.cos (Real.pi * (K : ℝ) / (L : ℝ)) * hr +
        Real.cos (Real.pi * (K : ℝ) / (L : ℝ)) * hcosL - hcosLm1
    · simp only [h0, hlast, ↓reduceDIte, ↓reduceIte, mul_zero, add_zero]; norm_cast
      have hi_cast : ((i.1 + 1 : ℕ) : ℝ) = (i.1 : ℝ) + 1 := by push_cast; rfl
      have hip_cast : ((i.1 - 1 + 1 : ℕ) : ℝ) = ((i.1 : ℝ) + 1) - 1 := by
        rw [show i.1 - 1 + 1 = i.1 by omega]; ring
      have hin_cast : ((i.1 + 1 + 1 : ℕ) : ℝ) = ((i.1 : ℝ) + 1) + 1 := by push_cast; ring
      have hr := hrec ((i.1 : ℝ) + 1)
      rw [hi_cast, hip_cast, hin_cast]; dsimp [θ] at hr ⊢
      linear_combination -Real.cos (Real.pi * (K : ℝ) / (L : ℝ)) * hr

end CosineModes

end Papers.arxiv_2610_17883
