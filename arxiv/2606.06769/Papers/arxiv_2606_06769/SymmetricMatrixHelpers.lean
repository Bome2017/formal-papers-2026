module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "Sequential testing of
   conditionally constrained hypotheses", arXiv:2606.06769 (v2),
   https://arxiv.org/abs/2606.06769v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Symmetric Matrix Trace Inner Product and Spectral Helpers (`sec:examples`)

Vectorization (`symPack`, `symUnpack`) identifying the space of `d × d` real symmetric matrices
with `ℝ^{d(d+1)/2}` under the trace inner product `⟨A, B⟩ = Tr(AB)`, together with spectral
decomposition and positive-semidefiniteness helpers for the Section 6 covariance-bound and
axial-concentration examples of `arXiv:2606.06769v2`.

## Main declarations

- `Papers.arxiv_2606_06769.symDim`, `Papers.arxiv_2606_06769.symIdxEquiv`:
  dimension `d * (d + 1) / 2` and indexing equivalence for upper-triangular pairs `i ≤ j`.
- `Papers.arxiv_2606_06769.symPack`, `Papers.arxiv_2606_06769.symUnpack`:
  isometric isomorphism between real symmetric matrices and `Fin (symDim d) → ℝ`.
- `Papers.arxiv_2606_06769.symPack_dotProduct_symPack`,
  `Papers.arxiv_2606_06769.dotProduct_symPack_vecMulVec`,
  `Papers.arxiv_2606_06769.symPack_vecMulVec_dotProduct_symPack`:
  trace inner product and quadratic form identities.
- `Papers.arxiv_2606_06769.trace_mul_eq_sum_eigenvalues`,
  `Papers.arxiv_2606_06769.eq_sum_eigenvalues_vecMulVec`,
  `Papers.arxiv_2606_06769.posSemidef_le_smul_one_iff`:
  spectral decomposition and positive-semidefinite order helpers for real symmetric matrices.
-/

public section

open Matrix

namespace Papers.arxiv_2606_06769

section PackingDimension

/-- Dimension `d * (d + 1) / 2` of the space of `d × d` real symmetric matrices. -/
@[expose] def symDim (d : ℕ) : ℕ := d * (d + 1) / 2

theorem symDim_def (d : ℕ) : symDim d = d * (d + 1) / 2 := rfl

@[simp] theorem symDim_zero : symDim 0 = 0 := rfl

@[simp] theorem symDim_three : symDim 3 = 6 := rfl

private lemma symDim_succ (d : ℕ) : symDim (d + 1) = symDim d + (d + 1) := by
  dsimp [symDim]
  rw [show (d + 1) * (d + 1 + 1) = d * (d + 1) + 2 * (d + 1) by ring,
    Nat.add_mul_div_left _ _ (by decide)]

private def symIdxSuccEquiv (d : ℕ) :
    {p : Fin (d + 1) × Fin (d + 1) // p.1 ≤ p.2} ≃
      {p : Fin d × Fin d // p.1 ≤ p.2} ⊕ Fin (d + 1) where
  toFun p :=
    if h1 : p.1.1 = 0 then Sum.inr p.1.2
    else
      have h2 : p.1.2 ≠ 0 := ne_of_gt (lt_of_lt_of_le (Fin.pos_iff_ne_zero.mpr h1) p.2)
      Sum.inl ⟨(p.1.1.pred h1, p.1.2.pred h2), by
        simpa only [Fin.le_def, Fin.val_pred] using Nat.sub_le_sub_right p.2 1⟩
  invFun
    | Sum.inl p => ⟨(Fin.succ p.1.1, Fin.succ p.1.2), Fin.succ_le_succ_iff.mpr p.2⟩
    | Sum.inr b => ⟨(0, b), Fin.zero_le b⟩
  left_inv p := by
    rcases p with ⟨⟨a, b⟩, hab⟩
    dsimp only
    split_ifs with h1
    · exact Subtype.ext (Prod.ext h1.symm rfl)
    · have h2 : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (Fin.pos_iff_ne_zero.mpr h1) hab)
      exact Subtype.ext (Prod.ext (Fin.succ_pred a h1) (Fin.succ_pred b h2))
  right_inv q := by
    rcases q with ⟨⟨i, j⟩, hij⟩ | b
    · dsimp only
      split_ifs with h
      · exact absurd h (Fin.succ_ne_zero i)
      · rfl
    · dsimp only
      split_ifs with h
      · rfl
      · exact absurd rfl h

private lemma card_symIdx (d : ℕ) :
    Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} = symDim d := by
  induction d with
  | zero => simp [Fintype.card_eq_zero]
  | succ d ih =>
    rw [Fintype.card_congr (symIdxSuccEquiv d), Fintype.card_sum, ih, Fintype.card_fin,
      symDim_succ]

/-- Canonical enumeration of upper-triangular index pairs `(i, j)` with `i ≤ j`. -/
noncomputable def symIdxEquiv (d : ℕ) :
    {p : Fin d × Fin d // p.1 ≤ p.2} ≃ Fin (symDim d) :=
  Fintype.equivFinOfCardEq (card_symIdx d)

end PackingDimension

section SymPackUnpack

/-- Isometric packing of the upper triangle of a `d × d` matrix into `Fin (symDim d) → ℝ`. -/
noncomputable def symPack {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : Fin (symDim d) → ℝ :=
  fun k ↦
    let p := (symIdxEquiv d).symm k
    if p.1.1 = p.1.2 then A p.1.1 p.1.1 else Real.sqrt 2 * A p.1.1 p.1.2

theorem symPack_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (k : Fin (symDim d)) :
    symPack A k =
      let p := (symIdxEquiv d).symm k
      if p.1.1 = p.1.2 then A p.1.1 p.1.1 else Real.sqrt 2 * A p.1.1 p.1.2 := by
  rfl

theorem symPack_symIdxEquiv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) {i j : Fin d}
    (hij : i ≤ j) :
    symPack A (symIdxEquiv d ⟨(i, j), hij⟩) =
      if i = j then A i i else Real.sqrt 2 * A i j := by
  simp [symPack]

/-- Unpacking a vector in `Fin (symDim d) → ℝ` into a `d × d` symmetric matrix. -/
noncomputable def symUnpack {d : ℕ} (v : Fin (symDim d) → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    let idx := symIdxEquiv d ⟨(min i j, max i j), min_le_max⟩
    if i = j then v idx else (Real.sqrt 2)⁻¹ * v idx

theorem symUnpack_apply {d : ℕ} (v : Fin (symDim d) → ℝ) (i j : Fin d) :
    symUnpack v i j =
      let idx := symIdxEquiv d ⟨(min i j, max i j), min_le_max⟩
      if i = j then v idx else (Real.sqrt 2)⁻¹ * v idx := by
  rfl

@[simp]
theorem isSymm_symUnpack {d : ℕ} (v : Fin (symDim d) → ℝ) : (symUnpack v).IsSymm := by
  ext i j
  simp only [transpose_apply, symUnpack_apply, min_comm, max_comm, eq_comm]

@[simp]
theorem symPack_symUnpack {d : ℕ} (v : Fin (symDim d) → ℝ) : symPack (symUnpack v) = v := by
  ext k
  rw [symPack_apply]
  set p := (symIdxEquiv d).symm k
  have hp : (⟨(min p.1.1 p.1.2, max p.1.1 p.1.2), min_le_max⟩ :
      {q : Fin d × Fin d // q.1 ≤ q.2}) = p :=
    Subtype.ext (Prod.ext (min_eq_left p.2) (max_eq_right p.2))
  dsimp only
  split_ifs with h
  · rw [symUnpack_apply]
    have hpp : (⟨(min p.1.1 p.1.1, max p.1.1 p.1.1), min_le_max⟩ :
        {q : Fin d × Fin d // q.1 ≤ q.2}) = p := by
      simpa [h] using hp
    dsimp only
    rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, hpp,
      (symIdxEquiv d).apply_symm_apply k]
  · rw [symUnpack_apply]
    dsimp only
    rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h, hp,
      (symIdxEquiv d).apply_symm_apply k]
    have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    rw [mul_inv_cancel_left₀ hsqrt]

theorem symUnpack_symPack {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    symUnpack (symPack A) = A := by
  ext i j
  rw [symUnpack_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hmin : min i j = i := min_eq_left hij.le
    have hmax : max i j = j := max_eq_right hij.le
    have hp : (⟨(min i j, max i j), min_le_max⟩ : {q : Fin d × Fin d // q.1 ≤ q.2}) =
        ⟨(i, j), hij.le⟩ := Subtype.ext (Prod.ext hmin hmax)
    dsimp only
    rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hij.ne, hp, symPack_symIdxEquiv A hij.le,
      ite_eq_right_iff.mpr fun heq ↦ absurd heq hij.ne]
    have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    rw [inv_mul_cancel_left₀ hsqrt]
  · simp [symPack_symIdxEquiv]
  · have hmin : min i j = j := min_eq_right hji.le
    have hmax : max i j = i := max_eq_left hji.le
    have hp : (⟨(min i j, max i j), min_le_max⟩ : {q : Fin d × Fin d // q.1 ≤ q.2}) =
        ⟨(j, i), hji.le⟩ := Subtype.ext (Prod.ext hmin hmax)
    dsimp only
    rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hji.ne', hp, symPack_symIdxEquiv A hji.le,
      ite_eq_right_iff.mpr fun heq ↦ absurd heq hji.ne]
    have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    rw [inv_mul_cancel_left₀ hsqrt, hA.apply i j]

@[simp]
theorem symPack_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    symPack (A + B) = symPack A + symPack B := by
  ext k
  simp only [symPack_apply, Pi.add_apply, Matrix.add_apply]
  split_ifs <;> ring

@[simp]
theorem symPack_smul {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    symPack (c • A) = c • symPack A := by
  ext k
  simp only [symPack_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

@[simp]
theorem symPack_zero {d : ℕ} : symPack (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  ext k
  simp only [symPack_apply, Pi.zero_apply, Matrix.zero_apply]
  split_ifs <;> ring

theorem symPack_injOn {d : ℕ} :
    Set.InjOn (symPack (d := d)) {A : Matrix (Fin d) (Fin d) ℝ | A.IsSymm} := by
  intro A hA B hB hab
  have h := congrArg symUnpack hab
  rwa [symUnpack_symPack hA, symUnpack_symPack hB] at h

theorem symPack_eq_iff {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    symPack A = symPack B ↔ A = B :=
  ⟨fun h ↦ symPack_injOn hA hB h, congrArg symPack⟩

@[simp]
theorem symUnpack_add {d : ℕ} (u v : Fin (symDim d) → ℝ) :
    symUnpack (u + v) = symUnpack u + symUnpack v := by
  ext i j
  simp only [symUnpack_apply, Pi.add_apply, Matrix.add_apply]
  split_ifs <;> ring

@[simp]
theorem symUnpack_smul {d : ℕ} (c : ℝ) (v : Fin (symDim d) → ℝ) :
    symUnpack (c • v) = c • symUnpack v := by
  ext i j
  simp only [symUnpack_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

@[simp]
theorem symUnpack_zero {d : ℕ} : symUnpack (0 : Fin (symDim d) → ℝ) = 0 := by
  ext i j
  simp only [symUnpack_apply, Pi.zero_apply, Matrix.zero_apply]
  split_ifs <;> ring

@[continuity, fun_prop]
theorem continuous_symPack {d : ℕ} : Continuous (symPack (d := d)) := by
  refine continuous_pi fun k ↦ ?_
  simp only [symPack]
  split_ifs
  · exact (continuous_apply _).comp (continuous_apply _)
  · exact continuous_const.mul ((continuous_apply _).comp (continuous_apply _))

@[fun_prop]
theorem measurable_symPack {d : ℕ} : Measurable (symPack (d := d)) := by
  refine Measurable.of_eval fun k ↦ ?_
  simp only [symPack]
  split_ifs
  · exact Matrix.measurable_apply
  · exact measurable_const.mul Matrix.measurable_apply

@[continuity, fun_prop]
theorem continuous_symUnpack {d : ℕ} : Continuous (symUnpack (d := d)) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [symUnpack, Matrix.of_apply]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const.mul (continuous_apply _)

@[fun_prop]
theorem measurable_symUnpack {d : ℕ} : Measurable (symUnpack (d := d)) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [symUnpack, Matrix.of_apply]
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const.mul (measurable_pi_apply _)

@[simp]
theorem isSymm_vecMulVec_self {d : ℕ} (x : Fin d → ℝ) :
    (Matrix.vecMulVec x x).IsSymm := by
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

@[continuity, fun_prop]
theorem continuous_symPack_vecMulVec (d : ℕ) :
    Continuous fun x : Fin d → ℝ ↦ symPack (Matrix.vecMulVec x x) :=
  continuous_symPack.comp <| continuous_matrix fun i j ↦
    (continuous_apply i).mul (continuous_apply j)

@[fun_prop]
theorem measurable_symPack_vecMulVec (d : ℕ) :
    Measurable fun x : Fin d → ℝ ↦ symPack (Matrix.vecMulVec x x) :=
  measurable_symPack.comp <| Measurable.of_eval_matrix _ fun i j ↦
    (measurable_pi_apply i).mul (measurable_pi_apply j)

end SymPackUnpack

section TraceInnerProduct

theorem symPack_dotProduct_symPack {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    symPack A ⬝ᵥ symPack B = (A * B).trace := by
  let f : Fin d × Fin d → ℝ := fun p ↦ A p.1 p.2 * B p.1 p.2
  have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hterm : ∀ p : {q : Fin d × Fin d // q.1 ≤ q.2},
      symPack A (symIdxEquiv d p) * symPack B (symIdxEquiv d p) =
        f p.1 + if p.1.1 = p.1.2 then 0 else f p.1 := by
    intro ⟨⟨i, j⟩, hij⟩
    rw [symPack_symIdxEquiv A hij, symPack_symIdxEquiv B hij]
    by_cases heq : i = j
    · subst heq; simp [f]
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h heq, f]
      calc (Real.sqrt 2 * A i j) * (Real.sqrt 2 * B i j)
          = (Real.sqrt 2 * Real.sqrt 2) * (A i j * B i j) := by ring
        _ = 2 * (A i j * B i j) := by rw [hsqrt]
        _ = A i j * B i j + A i j * B i j := by ring
  have hsum_lhs : symPack A ⬝ᵥ symPack B =
      (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≤ p.2), f p) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2), f p) := by
    rw [dotProduct, ← (symIdxEquiv d).sum_comp]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib,
      ← Finset.sum_subtype (Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≤ p.2))
        (fun _ ↦ by simp) f,
      ← Finset.sum_subtype (Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≤ p.2))
        (fun _ ↦ by simp) (fun p : Fin d × Fin d ↦ if p.1 = p.2 then 0 else f p)]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    congr 1
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne, fun hlt ↦ ⟨hlt.le, hlt.ne⟩⟩
  have hswap : ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2), f p =
      ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ ¬ p.1 ≤ p.2), f p := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp ⊢
      exact hp
    · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      injection h with h1 h2
      exact Prod.ext h2 h1
    · rintro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp
      exact ⟨(j, i), by simp [hp], rfl⟩
    · intro ⟨i, j⟩ _
      simp only [f, hA.apply i j, hB.apply i j]
  rw [hsum_lhs, hswap, Finset.sum_filter_add_sum_filter_not]
  rw [Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [f, hB.apply i j]

private lemma mul_vecMulVec_self {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    M * Matrix.vecMulVec x x = Matrix.vecMulVec (M *ᵥ x) x := by
  ext i k
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
    mul_assoc]

theorem symPack_vecMulVec_dotProduct_symPack {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (x : Fin d → ℝ) :
    symPack A ⬝ᵥ symPack (Matrix.vecMulVec x x) = x ⬝ᵥ (A *ᵥ x) := by
  rw [symPack_dotProduct_symPack hA (isSymm_vecMulVec_self x), mul_vecMulVec_self,
    Matrix.trace_vecMulVec, dotProduct_comm]

theorem dotProduct_symPack_vecMulVec {d : ℕ} {v : Fin (symDim d) → ℝ} (x : Fin d → ℝ) :
    v ⬝ᵥ symPack (Matrix.vecMulVec x x) = x ⬝ᵥ (symUnpack v *ᵥ x) := by
  conv_lhs => rw [← symPack_symUnpack v]
  exact symPack_vecMulVec_dotProduct_symPack (isSymm_symUnpack v) x

end TraceInnerProduct

section SpectralAndPSD

theorem dotProduct_eigenvectorBasis_eq_zero_of_ne {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) {i j : Fin d} (hij : i ≠ j) :
    ⇑((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis i) ⬝ᵥ
      ⇑((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis j) = 0 := by
  have horth := (orthonormal_iff_ite.mp
    (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis.orthonormal) j i
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij.symm] at horth
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using horth

theorem dotProduct_eigenvectorBasis_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (i : Fin d) :
    ⇑((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis i) ⬝ᵥ
      ⇑((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis i) = 1 := by
  have horth := (orthonormal_iff_ite.mp
    (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis.orthonormal) i i
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at horth
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using horth

theorem sum_eigenvectorBasis_vecMulVec {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    ∑ i : Fin d,
      Matrix.vecMulVec ⇑((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis i)
        ⇑((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis i) = 1 := by
  let hAh := Matrix.isHermitian_iff_isSymm.mpr hA
  let U : Matrix (Fin d) (Fin d) ℝ := hAh.eigenvectorUnitary
  have hU : U * star U = 1 := Unitary.coe_mul_star_self hAh.eigenvectorUnitary
  ext r s
  have hrs := congrFun (congrFun hU r) s
  simpa [U, Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.sum_apply,
    Matrix.vecMulVec_apply, IsHermitian.eigenvectorUnitary_apply] using hrs

theorem eq_sum_eigenvalues_vecMulVec {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    A = ∑ i : Fin d, (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i •
      Matrix.vecMulVec ⇑((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis i)
        ⇑((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis i) := by
  let hAh := Matrix.isHermitian_iff_isSymm.mpr hA
  ext r s
  have hspec := congrFun (congrFun hAh.spectral_theorem r) s
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, Matrix.star_apply,
    IsHermitian.eigenvectorUnitary_apply, star_trivial, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul] at hspec ⊢
  rw [hspec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma trace_vecMulVec_mul {d : ℕ} (u : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    (Matrix.vecMulVec u u * M).trace = u ⬝ᵥ (M *ᵥ u) := by
  rw [Matrix.trace_mul_comm, mul_vecMulVec_self, Matrix.trace_vecMulVec, dotProduct_comm]

theorem trace_mul_eq_sum_eigenvalues {d : ℕ} {A M : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    (A * M).trace = ∑ i : Fin d, (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i *
      (⇑((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis i) ⬝ᵥ
        M *ᵥ ⇑((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis i)) := by
  conv_lhs => rw [eq_sum_eigenvalues_vecMulVec hA, Finset.sum_mul]
  simp only [Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    trace_vecMulVec_mul]

theorem sum_eigenvectorBasis_dotProduct_mulVec {d : ℕ} {A M : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) :
    ∑ i : Fin d, (⇑((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis i) ⬝ᵥ
      M *ᵥ ⇑((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis i)) = M.trace := by
  conv_rhs => rw [← Matrix.one_mul M, ← sum_eigenvectorBasis_vecMulVec hA, Finset.sum_mul]
  simp only [Matrix.trace_sum, trace_vecMulVec_mul]

theorem posSemidef_le_smul_one_iff {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {ρ : ℝ}
    (hM : M.IsSymm) :
    (ρ • (1 : Matrix (Fin d) (Fin d) ℝ) - M).PosSemidef ↔
      ∀ x : Fin d → ℝ, x ⬝ᵥ (M *ᵥ x) ≤ ρ * (x ⬝ᵥ x) := by
  have hh : (ρ • (1 : Matrix (Fin d) (Fin d) ℝ) - M).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_one.smul ρ).sub hM)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, h⟩ x ↦ ?_, fun h ↦ ⟨hh, fun x ↦ ?_⟩⟩
  · have hx := h x
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at hx
    linarith
  · have hx := h x
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    linarith

@[simp]
theorem posSemidef_vecMulVec_self {d : ℕ} (x : Fin d → ℝ) :
    (Matrix.vecMulVec x x).PosSemidef := by
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star x

end SpectralAndPSD

end Papers.arxiv_2606_06769
