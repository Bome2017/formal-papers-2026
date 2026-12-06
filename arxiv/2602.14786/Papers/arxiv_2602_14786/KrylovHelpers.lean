module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Badahmane, Issa Ezzagouri, Xian-Ming
   GU, "A randomized global GMRES method for linear systems with multiple right-hand sides",
   arXiv:2602.14786v3, https://arxiv.org/abs/2602.14786. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Modified Gram–Schmidt Orthogonalization Helpers

Self-contained Mathlib-backed sequential Modified Gram–Schmidt orthogonalization helpers for
`Papers.arxiv_2602_14786`.

## Main definitions

- `Papers.arxiv_2602_14786.mgsRes`: sequential Modified Gram–Schmidt residual sequence.
- `Papers.arxiv_2602_14786.mgsCoeff`: Modified Gram–Schmidt orthogonalization coefficients.
- `Papers.arxiv_2602_14786.mgsFinalRes`: final Modified Gram–Schmidt residual.
-/

public section

namespace Papers.arxiv_2602_14786

open scoped InnerProductSpace

section MGS

variable (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Sequential Modified Gram–Schmidt residual sequence on an inner product space. -/
@[nolint defsWithUnderscore]
def mgsRes {j : ℕ} (q : Fin j → E) (w : E) : Fin (j + 1) → E :=
  Fin.induction w (fun i prev ↦ prev - ⟪q i, prev⟫_𝕜 • q i)

@[simp, grind =]
theorem mgsRes_zero {j : ℕ} (q : Fin j → E) (w : E) : mgsRes 𝕜 q w 0 = w := by rfl

/-- Modified Gram–Schmidt orthogonalization coefficient $h_i = \langle q_i, w^{(i)} \rangle$. -/
@[nolint defsWithUnderscore]
def mgsCoeff {j : ℕ} (q : Fin j → E) (w : E) (i : Fin j) : 𝕜 :=
  ⟪q i, mgsRes 𝕜 q w i.castSucc⟫_𝕜

theorem mgsCoeff_def {j : ℕ} (q : Fin j → E) (w : E) (i : Fin j) :
    mgsCoeff 𝕜 q w i = ⟪q i, mgsRes 𝕜 q w i.castSucc⟫_𝕜 := by rfl

@[simp, grind =]
theorem mgsRes_succ {j : ℕ} (q : Fin j → E) (w : E) (i : Fin j) :
    mgsRes 𝕜 q w i.succ = mgsRes 𝕜 q w i.castSucc - mgsCoeff 𝕜 q w i • q i := by
  simp [mgsRes, mgsCoeff]

/-- Final Modified Gram–Schmidt residual $w^{(j)}$. -/
@[nolint defsWithUnderscore]
def mgsFinalRes {j : ℕ} (q : Fin j → E) (w : E) : E :=
  mgsRes 𝕜 q w (Fin.last j)

theorem mgsFinalRes_eq {j : ℕ} (q : Fin j → E) (w : E) :
    mgsFinalRes 𝕜 q w = mgsRes 𝕜 q w (Fin.last j) := by rfl

theorem eq_sum_mgsCoeff_smul_add_mgsFinalRes {j : ℕ} (q : Fin j → E) (w : E) :
    w = (∑ i : Fin j, mgsCoeff 𝕜 q w i • q i) + mgsFinalRes 𝕜 q w := by
  suffices ∀ k : Fin (j + 1),
      w = (∑ i ∈ Finset.univ.filter (fun t : Fin j ↦ (t : ℕ) < (k : ℕ)),
        mgsCoeff 𝕜 q w i • q i) + mgsRes 𝕜 q w k by
    simpa [mgsFinalRes] using this (Fin.last j)
  intro k
  refine Fin.inductionOn k (by simp) fun i ih ↦ ?_
  have hfilter : Finset.univ.filter (fun t : Fin j ↦ (t : ℕ) < (i.succ : ℕ)) =
      insert i (Finset.univ.filter (fun t : Fin j ↦ (t : ℕ) < (i.castSucc : ℕ))) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff, le_iff_eq_or_lt, Fin.ext_iff]
  have hnotmem : i ∉ Finset.univ.filter (fun t : Fin j ↦ (t : ℕ) < (i.castSucc : ℕ)) := by simp
  rw [hfilter, Finset.sum_insert hnotmem, mgsRes_succ]
  conv_lhs => rw [ih]
  abel

theorem mgsFinalRes_eq_sub_sum {j : ℕ} (q : Fin j → E) (w : E) :
    mgsFinalRes 𝕜 q w = w - ∑ i : Fin j, mgsCoeff 𝕜 q w i • q i := by
  have h := eq_sum_mgsCoeff_smul_add_mgsFinalRes 𝕜 q w
  exact eq_sub_of_add_eq' h.symm

theorem inner_mgsFinalRes_eq_zero {j : ℕ} {q : Fin j → E} (hq : Orthonormal 𝕜 q) (w : E)
    (i : Fin j) : ⟪q i, mgsFinalRes 𝕜 q w⟫_𝕜 = 0 := by
  suffices ∀ k : Fin (j + 1), ∀ t : Fin j, (t : ℕ) < k → ⟪q t, mgsRes 𝕜 q w k⟫_𝕜 = 0 from
    this (Fin.last j) i i.2
  intro k
  refine Fin.inductionOn k (fun t ht ↦ absurd ht (Nat.not_lt_zero _)) fun r ih t ht ↦ ?_
  rw [mgsRes_succ, inner_sub_right, inner_smul_right]
  by_cases htr : t = r
  · subst htr
    simp [mgsCoeff, hq.1 t]
  · have horth : ⟪q t, q r⟫_𝕜 = 0 := by
      have h := orthonormal_iff_ite.mp hq t r
      simpa [htr] using h
    have hlt : (t : ℕ) < (r.castSucc : ℕ) := by
      have hle : (t : ℕ) ≤ r := Nat.lt_succ_iff.mp ht
      exact lt_of_le_of_ne hle (fun h ↦ htr (Fin.ext h))
    simp [horth, ih t hlt]

end MGS

end Papers.arxiv_2602_14786
