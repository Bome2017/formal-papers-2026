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

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2601_07776.BraidDifferential
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.BruhatCell
public import TauCeti.LinearAlgebra.Matrix.LDU

/-!
# Principal Minors, Open Bruhat Cell Factorization, and Bruhat Numbers

This module formalizes the northwest (`Δ^nw_m`), southeast (`Δ^se_m`), and southwest (`Δ^sw_m`)
principal minors of `n × n` matrices, proves the minor transformation identities across the longest
element `∂₀ = P_{w₀}(0)` and matrix inversion (`SLₙ`), and constructs the open Bruhat cell
`U w₀ T U ⊆ GLₙ(K)` and the Bruhat numbers `β₁(g), …, βₙ(g)` over a field `K`.

## Main definitions

* `Papers.arxiv_2601_07776.nwMinor`, `seMinor`, `swMinor`: the `m × m` northwest (leading),
  southeast (trailing), and southwest (lower-left) principal minors of
  `M : Matrix (Fin n) (Fin n) R`.
* `Papers.arxiv_2601_07776.InOpenBruhatCell`: membership of `g : GL (Fin n) K` in the open
  Bruhat cell `U w₀ T U`, i.e., `g = u₁ * P_{w₀} * diagGL d * u₂` with `u₁, u₂` upper
  unitriangular and `d : Fin n → Kˣ`.
* `Papers.arxiv_2601_07776.bruhatNumber`: the `j`-th Bruhat number `β_{j+1}(g) = d j ∈ Kˣ`
  (`j : Fin n`) extracted from the unique torus middle factor in the open Bruhat cell.

## Main results

* `Papers.arxiv_2601_07776.swMinor_mul_longestUnsigned`, `swMinor_mul_longestPinningP`, and
  `swMinor_mul_longestDiffEx21`: `Δ^sw_m(M W₀) = (-1)^{m(m-1)/2} Δ^se_m(M)`,
  `Δ^sw_m(M P_{w₀}(0)) = (-1)^{m(n-1)} Δ^se_m(M)`, and `Δ^sw_m(M ∂₀^{Ex2.1}) = Δ^se_m(M)`.
* `Papers.arxiv_2601_07776.seMinor_eq_det_mul_nwMinor_inv` and
  `seMinor_eq_nwMinor_inv_of_det_eq_one`: Jacobi's complementary minor identity
  `Δ^se_m(M) = (det M) · Δ^nw_{n-m}(M⁻¹)`, specializing to `Δ^se_m(M) = Δ^nw_{n-m}(M⁻¹)` on `SLₙ`.
* `Papers.arxiv_2601_07776.inOpenBruhatCell_iff_forall_swMinor_ne_zero`: `g ∈ U w₀ T U` if and
  only if all southwest principal minors `Δ^sw_m(g)` (`0 ≤ m ≤ n`) are nonzero.
* `Papers.arxiv_2601_07776.bruhatNumber_mul_left_upperUnitriangular`: left multiplication by an
  upper unitriangular matrix (such as a handleslide `xᵢ(-z)`) preserves Bruhat numbers.
* `Papers.arxiv_2601_07776.prod_bruhatNumber_eq_swMinor` and `bruhatNumber_eq_swMinor_div`:
  `∏_{j=1}^m β_j(g) = (-1)^{m(m-1)/2} Δ^sw_m(g)` and
  `β_{j+1}(g) = (-1)^j Δ^sw_{j+1}(g) / Δ^sw_j(g)`.

## Source correspondence

* Section 2.2 (`1_Coordinates.tex`, Example 2.2, `ex:minors`): `Δ^sw_i`, `Δ^se_i`, `Δ^nw_i`, and
  the southwest minor identity on the open Bruhat cell.
* Section 2.3 (`1_Coordinates.tex`, Remark 2.3(i) and Lemma 2.4, `prop:bruhatnumbers`,
  `eq:bruhatnumbers`): invariance of Bruhat numbers under handleslides and product formula.
* Section 2.4 (`1_Coordinates.tex`, steps (2)–(3) of `ssec:proof_comparisonlemma`): minor
  identities across `w₀` and matrix inversion.
-/

public section

namespace Papers.arxiv_2601_07776

open Matrix TauCeti OrderDual

universe u

/-! ### Index embeddings and corner principal minors `Δ^nw_m`, `Δ^se_m`, `Δ^sw_m` -/

/-- The top/left `m` indices `{0, …, m - 1}` inside `Fin n` for `m ≤ n`. -/
@[expose] def nwIdx {m n : ℕ} (hm : m ≤ n) (a : Fin m) : Fin n :=
  ⟨a.val, by omega⟩

/-- The bottom/right `m` indices `{n - m, …, n - 1}` inside `Fin n` for `m ≤ n`. -/
@[expose] def seIdx {m n : ℕ} (hm : m ≤ n) (a : Fin m) : Fin n :=
  ⟨n - m + a.val, by omega⟩

@[simp]
theorem val_nwIdx {m n : ℕ} (hm : m ≤ n) (a : Fin m) : (nwIdx hm a : ℕ) = a.val := by
  rfl

@[simp]
theorem val_seIdx {m n : ℕ} (hm : m ≤ n) (a : Fin m) : (seIdx hm a : ℕ) = n - m + a.val := by
  rfl

theorem strictMono_nwIdx {m n : ℕ} (hm : m ≤ n) : StrictMono (nwIdx hm) := by
  intro a b hab
  rw [Fin.lt_def, val_nwIdx, val_nwIdx]
  exact hab

theorem strictMono_seIdx {m n : ℕ} (hm : m ≤ n) : StrictMono (seIdx hm) := by
  intro a b hab
  simp only [Fin.lt_def, val_seIdx] at hab ⊢
  omega

theorem rev_nwIdx_eq_seIdx_rev {m n : ℕ} (hm : m ≤ n) (b : Fin m) :
    Fin.rev (nwIdx hm b) = seIdx hm (Fin.rev b) := by
  have hb := b.isLt
  ext
  rw [Fin.val_rev, val_nwIdx, val_seIdx, Fin.val_rev]
  omega

theorem rev_seIdx_eq_nwIdx_rev {m n : ℕ} (hm : m ≤ n) (b : Fin m) :
    Fin.rev (seIdx hm b) = nwIdx hm (Fin.rev b) := by
  have hb := b.isLt
  ext
  rw [Fin.val_rev, val_seIdx, val_nwIdx, Fin.val_rev]
  omega

section PrincipalMinors

variable {R : Type u} [CommRing R]

/-- The `m`-th northwest (leading) principal minor `Δ^nw_m(M)` of `M : Matrix (Fin n) (Fin n) R`.
-/
def nwMinor {n : ℕ} (m : ℕ) (hm : m ≤ n) (M : Matrix (Fin n) (Fin n) R) : R :=
  (M.submatrix (nwIdx hm) (nwIdx hm)).det

/-- The `m`-th southeast (trailing) principal minor `Δ^se_m(M)` of `M : Matrix (Fin n) (Fin n) R`.
-/
def seMinor {n : ℕ} (m : ℕ) (hm : m ≤ n) (M : Matrix (Fin n) (Fin n) R) : R :=
  (M.submatrix (seIdx hm) (seIdx hm)).det

/-- The `m`-th southwest (lower-left) principal minor `Δ^sw_m(M)` of
`M : Matrix (Fin n) (Fin n) R`. -/
def swMinor {n : ℕ} (m : ℕ) (hm : m ≤ n) (M : Matrix (Fin n) (Fin n) R) : R :=
  (M.submatrix (seIdx hm) (nwIdx hm)).det

theorem nwMinor_def {n : ℕ} (m : ℕ) (hm : m ≤ n) (M : Matrix (Fin n) (Fin n) R) :
    nwMinor m hm M = (M.submatrix (nwIdx hm) (nwIdx hm)).det := by
  rw [nwMinor]

theorem seMinor_def {n : ℕ} (m : ℕ) (hm : m ≤ n) (M : Matrix (Fin n) (Fin n) R) :
    seMinor m hm M = (M.submatrix (seIdx hm) (seIdx hm)).det := by
  rw [seMinor]

theorem swMinor_def {n : ℕ} (m : ℕ) (hm : m ≤ n) (M : Matrix (Fin n) (Fin n) R) :
    swMinor m hm M = (M.submatrix (seIdx hm) (nwIdx hm)).det := by
  rw [swMinor]

@[simp]
theorem nwMinor_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    nwMinor 0 (Nat.zero_le n) M = 1 := by
  simp [nwMinor_def]

@[simp]
theorem seMinor_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    seMinor 0 (Nat.zero_le n) M = 1 := by
  simp [seMinor_def]

@[simp]
theorem swMinor_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    swMinor 0 (Nat.zero_le n) M = 1 := by
  simp [swMinor_def]

@[simp]
theorem nwMinor_one {n : ℕ} (m : ℕ) (hm : m ≤ n) :
    nwMinor m hm (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  have hsub : ((1 : Matrix (Fin n) (Fin n) R).submatrix (nwIdx hm) (nwIdx hm)) = 1 := by
    ext a b
    simp [Matrix.one_apply, Fin.ext_iff]
  rw [nwMinor_def, hsub, det_one]

@[simp]
theorem seMinor_one {n : ℕ} (m : ℕ) (hm : m ≤ n) :
    seMinor m hm (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  have hsub : ((1 : Matrix (Fin n) (Fin n) R).submatrix (seIdx hm) (seIdx hm)) = 1 := by
    ext a b
    have ha := a.isLt
    have hb := b.isLt
    simp only [submatrix_apply, Matrix.one_apply, Fin.ext_iff, val_seIdx]
    congr 1
    exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  rw [seMinor_def, hsub, det_one]

@[simp]
theorem nwMinor_self {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    nwMinor n (le_refl n) M = M.det := by
  have hsub : M.submatrix (nwIdx (le_refl n)) (nwIdx (le_refl n)) = M := by
    ext a b
    rfl
  rw [nwMinor_def, hsub]

@[simp]
theorem seMinor_self {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    seMinor n (le_refl n) M = M.det := by
  have hsub : M.submatrix (seIdx (le_refl n)) (seIdx (le_refl n)) = M := by
    ext a b
    simp [seIdx]
  rw [seMinor_def, hsub]

@[simp]
theorem swMinor_self {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    swMinor n (le_refl n) M = M.det := by
  have hsub : M.submatrix (seIdx (le_refl n)) (nwIdx (le_refl n)) = M := by
    ext a b
    simp [seIdx, nwIdx]
  rw [swMinor_def, hsub]

@[simp]
theorem nwMinor_map {S : Type*} [CommRing S] (f : R →+* S) {n : ℕ} (m : ℕ) (hm : m ≤ n)
    (M : Matrix (Fin n) (Fin n) R) :
    nwMinor m hm (M.map f) = f (nwMinor m hm M) := by
  rw [nwMinor_def, nwMinor_def, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.submatrix_map]

@[simp]
theorem seMinor_map {S : Type*} [CommRing S] (f : R →+* S) {n : ℕ} (m : ℕ) (hm : m ≤ n)
    (M : Matrix (Fin n) (Fin n) R) :
    seMinor m hm (M.map f) = f (seMinor m hm M) := by
  rw [seMinor_def, seMinor_def, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.submatrix_map]

@[simp]
theorem swMinor_map {S : Type*} [CommRing S] (f : R →+* S) {n : ℕ} (m : ℕ) (hm : m ≤ n)
    (M : Matrix (Fin n) (Fin n) R) :
    swMinor m hm (M.map f) = f (swMinor m hm M) := by
  rw [swMinor_def, swMinor_def, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.submatrix_map]

/-- Parity identity `(-1)^{m(m-1)/2} = (-1)^{⌊m/2⌋}` connecting the sign in Lemma 2.4 (`ρ₁(k)`)
and the Comparison Lemma (`0_introduction.tex`, eq. (1.1)). -/
theorem neg_one_pow_choose_two_eq_div_two (m : ℕ) :
    (-1 : R) ^ (m * (m - 1) / 2) = (-1 : R) ^ (m / 2) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih _ =>
    have h1 : (k + 2) * (k + 2 - 1) / 2 = k * (k - 1) / 2 + (2 * k + 1) := by
      cases k with
      | zero => simp
      | succ k' =>
        have hsub1 : k' + 1 + 2 - 1 = k' + 2 := by omega
        have hsub2 : k' + 1 - 1 = k' := by omega
        rw [hsub1, hsub2]
        have heq : (k' + 1 + 2) * (k' + 2) =
            (k' + 1) * k' + (2 * (k' + 1) + 1) * 2 := by ring
        rw [heq, Nat.add_mul_div_right _ _ (by decide)]
    have h2 : (k + 2) / 2 = k / 2 + 1 := by omega
    rw [h1, h2, pow_add, pow_add, ih, pow_add, pow_mul]
    norm_num

/-- Right multiplication by the unsigned permutation matrix `W₀` relates southwest and southeast
principal minors by `Δ^sw_m(M W₀) = (-1)^{m(m-1)/2} Δ^se_m(M)`. -/
theorem swMinor_mul_longestUnsigned {n : ℕ} (m : ℕ) (hm : m ≤ n)
    (M : Matrix (Fin n) (Fin n) R) :
    swMinor m hm (M * longestUnsigned R n) =
      (-1 : R) ^ (m * (m - 1) / 2) * seMinor m hm M := by
  have hsub :
      (M * longestUnsigned R n).submatrix (seIdx hm) (nwIdx hm) =
        (M.submatrix (seIdx hm) (seIdx hm)).submatrix id (Fin.revPerm : Equiv.Perm (Fin m)) := by
    ext a b
    simp [mul_longestUnsigned_apply, rev_nwIdx_eq_seIdx_rev]
  rw [swMinor_def, hsub, ← det_transpose, transpose_submatrix, det_permute, det_transpose,
    seMinor_def, Fin.sign_revPerm, Nat.choose_two_right]
  simp

/-- Right multiplication by the `Example 2.1` differential `∂₀^{Ex2.1}` satisfies
`Δ^sw_m(M ∂₀^{Ex2.1}) = Δ^se_m(M)`. -/
theorem swMinor_mul_longestDiffEx21 {n : ℕ} (m : ℕ) (hm : m ≤ n)
    (M : Matrix (Fin n) (Fin n) R) :
    swMinor m hm (M * longestDiffEx21 R n) = seMinor m hm M := by
  have hsub :
      (M * longestDiffEx21 R n).submatrix (seIdx hm) (nwIdx hm) =
        Matrix.of fun a b : Fin m ↦
          (-1 : R) ^ b.val *
            ((M.submatrix (seIdx hm) (seIdx hm)).submatrix id
              (Fin.revPerm : Equiv.Perm (Fin m))) a b := by
    ext a b
    simp [mul_longestDiffEx21_apply, rev_nwIdx_eq_seIdx_rev]
  rw [swMinor_def, hsub, Matrix.det_mul_row (fun b : Fin m ↦ (-1 : R) ^ b.val),
    ← det_transpose, transpose_submatrix, det_permute, det_transpose, Fin.sign_revPerm,
    Nat.choose_two_right]
  have hsum : (∑ b : Fin m, b.val) = m * (m - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) m, Finset.sum_range_id]
  rw [Finset.prod_pow_eq_pow_sum, hsum]
  simp only [seMinor_def]
  have hsign : ((((-1 : ℤˣ) ^ (m * (m - 1) / 2) : ℤˣ) : ℤ) : R) =
      (-1 : R) ^ (m * (m - 1) / 2) := by simp
  rw [hsign, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Right multiplication by the canonical pinning lift `∂₀ = P_{w₀}(0)` (`1_Coordinates.tex`,
eq. (2.7)) satisfies `Δ^sw_m(M P_{w₀}(0)) = (-1)^{m(n-1)} Δ^se_m(M)` (step (2) of §2.4). -/
theorem swMinor_mul_longestPinningP {n : ℕ} (m : ℕ) (hm : m ≤ n)
    (M : Matrix (Fin n) (Fin n) R) :
    swMinor m hm (M * longestPinningP R n) =
      (-1 : R) ^ (m * (n - 1)) * seMinor m hm M := by
  have hsm :
      ((-1 : R) ^ (n - 1) • (M * longestDiffEx21 R n)).submatrix (seIdx hm) (nwIdx hm) =
        (-1 : R) ^ (n - 1) • (M * longestDiffEx21 R n).submatrix (seIdx hm) (nwIdx hm) := by
    ext a b
    simp
  rw [longestPinningP_eq_smul_longestDiffEx21, Matrix.mul_smul, swMinor_def, hsm,
    Matrix.det_smul, Fintype.card_fin, ← swMinor_def, swMinor_mul_longestDiffEx21,
    ← pow_mul, mul_comm (n - 1) m]

/-- **Jacobi complementary minor identity**: if `M * N = 1` in `Mat_{n × n}(R)`, then
`Δ^se_m(M) = (det M) · Δ^nw_{n-m}(N)`. -/
theorem seMinor_eq_det_mul_nwMinor_inv {n : ℕ} (m : ℕ) (hm : m ≤ n)
    (M N : Matrix (Fin n) (Fin n) R) (hMN : M * N = 1) :
    seMinor m hm M = M.det * nwMinor (n - m) (by omega) N := by
  let k := n - m
  have hkm : k + m = n := by omega
  let e : Fin k ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr hkm)
  have he_inl (a : Fin k) : e (Sum.inl a) = nwIdx (by omega : k ≤ n) a := by
    ext
    simp [e, k]
  have he_inr (b : Fin m) : e (Sum.inr b) = seIdx hm b := by
    ext
    simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
      Fin.val_natAdd, val_seIdx, k]
  let M' : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) R := M.submatrix e e
  let N' : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) R := N.submatrix e e
  have hM'N' : M' * N' = 1 := by
    dsimp only [M', N']
    rw [submatrix_mul_equiv M N e e e, hMN, submatrix_one_equiv]
  have hM'_det : M'.det = M.det := det_submatrix_equiv_self e M
  have hM'_eq : M' = Matrix.fromBlocks (M'.toBlocks₁₁) (M'.toBlocks₁₂)
      (M'.toBlocks₂₁) (M'.toBlocks₂₂) := (Matrix.fromBlocks_toBlocks M').symm
  have hN'_eq : N' = Matrix.fromBlocks (N'.toBlocks₁₁) (N'.toBlocks₁₂)
      (N'.toBlocks₂₁) (N'.toBlocks₂₂) := (Matrix.fromBlocks_toBlocks N').symm
  rw [hM'_eq, hN'_eq, Matrix.fromBlocks_multiply] at hM'N'
  have h11 : M'.toBlocks₁₁ * N'.toBlocks₁₁ + M'.toBlocks₁₂ * N'.toBlocks₂₁ = 1 := by
    ext i j
    have := congrFun (congrFun (congrArg Matrix.toBlocks₁₁ hM'N') i) j
    simpa [Matrix.toBlocks₁₁, Matrix.one_apply] using this
  have h21 : M'.toBlocks₂₁ * N'.toBlocks₁₁ + M'.toBlocks₂₂ * N'.toBlocks₂₁ = 0 := by
    ext i j
    have := congrFun (congrFun (congrArg Matrix.toBlocks₂₁ hM'N') i) j
    simpa [Matrix.toBlocks₂₁, Matrix.one_apply, Fin.ext_iff] using this
  have hprod :
      M' * Matrix.fromBlocks (N'.toBlocks₁₁) 0 (N'.toBlocks₂₁) 1 =
        Matrix.fromBlocks 1 (M'.toBlocks₁₂) 0 (M'.toBlocks₂₂) := by
    conv_lhs => rw [hM'_eq]
    rw [Matrix.fromBlocks_multiply]
    simp [h11, h21]
  have hdet := congrArg Matrix.det hprod
  rw [det_mul, hM'_det, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁] at hdet
  simp only [det_one, mul_one, one_mul] at hdet
  have hN11 : N'.toBlocks₁₁.det = nwMinor k (by omega : k ≤ n) N := by
    rw [nwMinor_def]
    congr 1
  have hM22 : M'.toBlocks₂₂.det = seMinor m hm M := by
    rw [seMinor_def]
    congr 1
  rw [hN11, hM22] at hdet
  exact hdet.symm

/-- On `SLₙ(R)` (`det M = 1`), `Δ^se_m(M) = Δ^nw_{n-m}(M⁻¹)` (step (3) of Section 2.4). -/
theorem seMinor_eq_nwMinor_inv_of_det_eq_one {n : ℕ} (m : ℕ) (hm : m ≤ n)
    (M N : Matrix (Fin n) (Fin n) R) (hM : M.det = 1) (hMN : M * N = 1) :
    seMinor m hm M = nwMinor (n - m) (by omega) N := by
  rw [seMinor_eq_det_mul_nwMinor_inv m hm M N hMN, hM, one_mul]

/-- Applied to `M = P_β(z)` and `N = B_β(z)`: `Δ^se_m(P_β(z)) = Δ^nw_{n-m}(B_β(z))`. -/
theorem seMinor_differentialMatrix_eq_nwMinor_braidMatrix {n : ℕ} (β : PositiveBraidWord n)
    (z : Fin β.length → R) (m : ℕ) (hm : m ≤ n) :
    seMinor m hm (differentialMatrix R β z) = nwMinor (n - m) (by omega) (braidMatrix R β z) :=
  seMinor_eq_nwMinor_inv_of_det_eq_one m hm _ _ (det_differentialMatrix β z)
    (differentialMatrix_mul_braidMatrix β z)

end PrincipalMinors

/-! ### Open Bruhat cell `U w₀ T U` and Bruhat numbers `β₁(g), …, βₙ(g)` -/

section OpenBruhatCell

variable {K : Type u} [Field K]

/-- Membership of `g : GL (Fin n) K` in the open Bruhat cell `U w₀ T U`, i.e.,
`g = u₁ * P_{w₀} * diagGL d * u₂` for upper unitriangular `u₁, u₂` and invertible diagonal
entries `d : Fin n → Kˣ`. -/
def InOpenBruhatCell {n : ℕ} (g : GL (Fin n) K) : Prop :=
  ∃ (u₁ u₂ : upperUnitriangularGroup (Fin n) K) (d : Fin n → Kˣ),
    g = (u₁ : GL (Fin n) K) * permutationGL (k := K) Fin.revPerm * diagGL d *
      (u₂ : GL (Fin n) K)

/-- Right multiplication by an upper unitriangular matrix preserves southwest principal minors. -/
theorem swMinor_mul_of_isUpperUnitriangular {n : ℕ} (m : ℕ) (hm : m ≤ n)
    (X U : Matrix (Fin n) (Fin n) K) (hU : U.IsUpperUnitriangular) :
    swMinor m hm (X * U) = swMinor m hm X := by
  have hsub :
      (X * U).submatrix (seIdx hm) (nwIdx hm) =
        X.submatrix (seIdx hm) (nwIdx hm) * U.submatrix (nwIdx hm) (nwIdx hm) := by
    ext a b
    simp only [submatrix_apply, Matrix.mul_apply]
    symm
    rw [← Finset.sum_image (f := fun k ↦ X (seIdx hm a) k * U k (nwIdx hm b))
      (strictMono_nwIdx hm).injective.injOn]
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    have hge : m ≤ k.val := by
      by_contra hlt
      push Not at hlt
      have hmem : nwIdx hm ⟨k.val, hlt⟩ = k := by ext; rfl
      rw [← hmem] at hk
      exact hk (Finset.mem_image_of_mem (nwIdx hm) (Finset.mem_univ _))
    have hlt : nwIdx hm b < k := by
      rw [Fin.lt_def, val_nwIdx]
      omega
    have h0 : U k (nwIdx hm b) = 0 := hU.isUpperTriangular hlt
    rw [h0, mul_zero]
  have hUdet : (U.submatrix (nwIdx hm) (nwIdx hm)).det = 1 :=
    (hU.submatrix (strictMono_nwIdx hm)).det_eq_one
  rw [swMinor_def, hsub, det_mul, hUdet, mul_one, ← swMinor_def]

/-- Left multiplication by an upper unitriangular matrix preserves southwest principal minors
(Remark 2.3(i)). -/
theorem swMinor_of_isUpperUnitriangular_mul {n : ℕ} (m : ℕ) (hm : m ≤ n)
    (U X : Matrix (Fin n) (Fin n) K) (hU : U.IsUpperUnitriangular) :
    swMinor m hm (U * X) = swMinor m hm X := by
  have hsub :
      (U * X).submatrix (seIdx hm) (nwIdx hm) =
        U.submatrix (seIdx hm) (seIdx hm) * X.submatrix (seIdx hm) (nwIdx hm) := by
    ext a b
    simp only [submatrix_apply, Matrix.mul_apply]
    symm
    rw [← Finset.sum_image (f := fun k ↦ U (seIdx hm a) k * X k (nwIdx hm b))
      (strictMono_seIdx hm).injective.injOn]
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    have hlt_val : k.val < n - m := by
      by_contra hge
      have hle : n - m ≤ k.val := Nat.not_lt.mp hge
      have hsub_lt : k.val - (n - m) < m := by omega
      have hmem : seIdx hm ⟨k.val - (n - m), hsub_lt⟩ = k := by
        ext
        simp only [val_seIdx]
        omega
      rw [← hmem] at hk
      exact hk (Finset.mem_image_of_mem (seIdx hm) (Finset.mem_univ _))
    have hlt : k < seIdx hm a := by
      rw [Fin.lt_def, val_seIdx]
      omega
    have h0 : U (seIdx hm a) k = 0 := hU.isUpperTriangular hlt
    rw [h0, zero_mul]
  have hUdet : (U.submatrix (seIdx hm) (seIdx hm)).det = 1 :=
    (hU.submatrix (strictMono_seIdx hm)).det_eq_one
  rw [swMinor_def, hsub, det_mul, hUdet, one_mul, ← swMinor_def]

/-- Southwest principal minor of a normal-form element `u₁ * P_{w₀} * diagGL d * u₂`
(Example 2.2). -/
theorem swMinor_openBruhat_normalForm {n : ℕ}
    (u₁ u₂ : upperUnitriangularGroup (Fin n) K) (d : Fin n → Kˣ) (m : ℕ) (hm : m ≤ n) :
    swMinor m hm (((u₁ : GL (Fin n) K) * permutationGL (k := K) Fin.revPerm * diagGL d *
        (u₂ : GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (-1 : K) ^ (m * (m - 1) / 2) * ∏ j : Fin m, (d (nwIdx hm j) : K) := by
  rw [Units.val_mul, swMinor_mul_of_isUpperUnitriangular m hm _ _
      (UpperUnitriangularGroup.isUpperUnitriangular u₂),
    Units.val_mul, Units.val_mul, Matrix.mul_assoc, swMinor_of_isUpperUnitriangular_mul m hm _ _
      (UpperUnitriangularGroup.isUpperUnitriangular u₁)]
  have hW : (permutationGL (k := K) (Fin.revPerm : Equiv.Perm (Fin n)) :
      Matrix (Fin n) (Fin n) K) = longestUnsigned K n := by
    rw [permutationGL_coe, Equiv.Perm.inv_def, Fin.revPerm_symm, ← longestUnsigned_eq_permMatrix]
  rw [hW, diagGL_coe]
  have hsub :
      (longestUnsigned K n * Matrix.diagonal fun j ↦ (d j : K)).submatrix (seIdx hm) (nwIdx hm) =
        (Fin.revPerm : Equiv.Perm (Fin m)).permMatrix K *
          Matrix.diagonal fun j : Fin m ↦ (d (nwIdx hm j) : K) := by
    ext a b
    simp only [submatrix_apply, Matrix.mul_diagonal, longestUnsigned_apply,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Fin.revPerm_apply,
      Option.mem_def, Option.some.injEq]
    by_cases ha : a = b.rev
    · subst ha
      rw [rev_nwIdx_eq_seIdx_rev, Fin.rev_rev, ite_eq_left rfl, ite_eq_left rfl]
    · have ha' : a.rev ≠ b := fun h ↦ ha (Fin.rev_eq_iff.mp h)
      have hne : seIdx hm a ≠ (nwIdx hm b).rev := by
        rw [rev_nwIdx_eq_seIdx_rev]
        exact fun h ↦ ha ((strictMono_seIdx hm).injective h)
      rw [ite_eq_right hne, ite_eq_right ha', zero_mul]
  rw [swMinor_def, hsub, det_mul, Matrix.det_permutation, Matrix.det_diagonal, Fin.sign_revPerm,
    Nat.choose_two_right]
  simp

/-- Example 2.2 (`1_Coordinates.tex`, `ex:minors`): on `M = u₁ w₀ diag(d) u₂ ∈ U w₀ T U`,
`Δ^sw_m(M) = (-1)^{m(m-1)/2} Δ^nw_m(diag(d))`. -/
theorem swMinor_openBruhat_normalForm_eq_nwMinor {n : ℕ}
    (u₁ u₂ : upperUnitriangularGroup (Fin n) K) (d : Fin n → Kˣ) (m : ℕ) (hm : m ≤ n) :
    swMinor m hm (((u₁ : GL (Fin n) K) * permutationGL (k := K) Fin.revPerm * diagGL d *
        (u₂ : GL (Fin n) K) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (-1 : K) ^ (m * (m - 1) / 2) * nwMinor m hm (diagGL d : Matrix (Fin n) (Fin n) K) := by
  rw [swMinor_openBruhat_normalForm, nwMinor_def, diagGL_coe]
  have hsub : (Matrix.diagonal fun j : Fin n ↦ (d j : K)).submatrix (nwIdx hm) (nwIdx hm) =
      Matrix.diagonal fun j : Fin m ↦ (d (nwIdx hm j) : K) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · have hne : nwIdx hm a ≠ nwIdx hm b := fun h ↦ hab ((strictMono_nwIdx hm).injective h)
      simp [hab, hne]
  rw [hsub, Matrix.det_diagonal]

/-- Uniqueness of the diagonal Bruhat factor `d : Fin n → Kˣ` in `U w₀ T U`. -/
theorem diag_eq_of_openBruhat_eq {n : ℕ}
    {u₁ u₂ u₁' u₂' : upperUnitriangularGroup (Fin n) K} {d d' : Fin n → Kˣ}
    (h : (u₁ : GL (Fin n) K) * permutationGL (k := K) Fin.revPerm * diagGL d *
          (u₂ : GL (Fin n) K) =
        (u₁' : GL (Fin n) K) * permutationGL (k := K) Fin.revPerm * diagGL d' *
          (u₂' : GL (Fin n) K)) :
    d = d' := by
  have hprod (m : ℕ) (hm : m ≤ n) :
      ∏ j : Fin m, (d (nwIdx hm j) : K) = ∏ j : Fin m, (d' (nwIdx hm j) : K) := by
    have hsw := congrArg (fun g : GL (Fin n) K ↦
      swMinor m hm (g : Matrix (Fin n) (Fin n) K)) h
    rw [swMinor_openBruhat_normalForm, swMinor_openBruhat_normalForm] at hsw
    have hsign : ((-1 : K) ^ (m * (m - 1) / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_left_cancel₀ hsign hsw
  funext j
  have h1 := hprod (j.val + 1) (by omega)
  have h0 := hprod j.val (by omega)
  rw [Fin.prod_univ_castSucc] at h1
  conv_rhs at h1 => rw [Fin.prod_univ_castSucc]
  have hcast :
      (∏ i : Fin j.val, (d (nwIdx (by omega : j.val + 1 ≤ n) i.castSucc) : K)) =
        ∏ i : Fin j.val, (d (nwIdx (by omega : j.val ≤ n) i) : K) := rfl
  have hcast' :
      (∏ i : Fin j.val, (d' (nwIdx (by omega : j.val + 1 ≤ n) i.castSucc) : K)) =
        ∏ i : Fin j.val, (d' (nwIdx (by omega : j.val ≤ n) i) : K) := rfl
  rw [hcast, hcast', h0] at h1
  have hne : (∏ i : Fin j.val, (d' (nwIdx (by omega : j.val ≤ n) i) : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (d' _).ne_zero
  have hj : (d ⟨j.val, by omega⟩ : K) = (d' ⟨j.val, by omega⟩ : K) :=
    mul_left_cancel₀ hne h1
  exact Units.ext hj

/-- `g : GL (Fin n) K` lies in the open Bruhat cell `U w₀ T U` if and only if all of its
southwest principal minors `Δ^sw_m(g)` (`0 ≤ m ≤ n`) are nonzero. -/
theorem inOpenBruhatCell_iff_forall_swMinor_ne_zero {n : ℕ} (g : GL (Fin n) K) :
    InOpenBruhatCell g ↔
      ∀ (m : ℕ) (hm : m ≤ n), swMinor m hm (g : Matrix (Fin n) (Fin n) K) ≠ 0 := by
  constructor
  · rintro ⟨u₁, u₂, d, rfl⟩ m hm
    rw [swMinor_openBruhat_normalForm]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (d _).ne_zero)
  · intro hsw
    let W₀ : GL (Fin n) K := permutationGL (k := K) Fin.revPerm
    have hW₀_coe : (W₀ : Matrix (Fin n) (Fin n) K) = longestUnsigned K n := by
      rw [permutationGL_coe, Equiv.Perm.inv_def, Fin.revPerm_symm, ← longestUnsigned_eq_permMatrix]
    have hW₀_inv : W₀⁻¹ = W₀ := by
      apply inv_eq_of_mul_eq_one_left
      apply Units.ext
      rw [Units.val_mul, Units.val_one, hW₀_coe, longestUnsigned_mul_longestUnsigned]
    let N : Matrix (Fin n) (Fin n) K := ((W₀⁻¹ * g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
    have hN_apply (r c : Fin n) : N r c = (g : Matrix (Fin n) (Fin n) K) (Fin.rev r) c := by
      change ((W₀⁻¹ * g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) r c = _
      rw [hW₀_inv, Units.val_mul, hW₀_coe, Matrix.mul_apply, Finset.sum_eq_single (Fin.rev r)]
      · simp [longestUnsigned_apply]
      · intro k _ hk
        rw [longestUnsigned_apply, ite_eq_right (fun h ↦ absurd (Fin.rev_eq_iff.mp h.symm) hk),
          zero_mul]
      · simp
    have hN_lead (i : Fin n) :
        IsUnit (N.toSquareBlockProp (fun j : Fin n ↦ j ≤ i)).det := by
      rw [isUnit_iff_ne_zero]
      let m := i.val + 1
      have hm : m ≤ n := by omega
      let e : Fin m ≃ {j : Fin n // j ≤ i} :=
        { toFun := fun a ↦ ⟨nwIdx hm a, by rw [Fin.le_def]; simp only [val_nwIdx]; omega⟩
          invFun := fun j ↦ ⟨j.1.val, by have := j.2; rw [Fin.le_def] at this; omega⟩
          left_inv := fun a ↦ by ext; rfl
          right_inv := fun j ↦ by ext; rfl }
      have hdet1 :
          (N.toSquareBlockProp (fun j : Fin n ↦ j ≤ i)).det =
            (N.submatrix (nwIdx hm) (nwIdx hm)).det := by
        rw [← det_submatrix_equiv_self e]
        rfl
      have hsub :
          N.submatrix (nwIdx hm) (nwIdx hm) =
            ((g : Matrix (Fin n) (Fin n) K).submatrix (seIdx hm) (nwIdx hm)).submatrix
              (Fin.revPerm : Equiv.Perm (Fin m)) id := by
        ext a b
        simp [hN_apply, rev_nwIdx_eq_seIdx_rev]
      rw [hdet1, hsub, det_permute, Fin.sign_revPerm, Nat.choose_two_right]
      have hsign : ((((-1 : ℤˣ) ^ (m * (m - 1) / 2) : ℤˣ) : ℤ) : K) =
          (-1 : K) ^ (m * (m - 1) / 2) := by
        push_cast
        rfl
      rw [hsign, ← swMinor_def]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (hsw m hm)
    obtain ⟨L, D, U, hL, hD₁, hD₂, hU, hDdet, hN_eq⟩ :=
      (Matrix.exists_blockLDU_iff (b := id) N).mp hN_lead
    have hU_unitri : U.IsUpperUnitriangular := by
      have hU' := Matrix.blockUnitriangular_iff.mp hU
      exact (Matrix.isUpperUnitriangular_def _).mpr
        ⟨fun r c hcr ↦ hU'.1 hcr, fun r ↦ by simpa using hU'.2 (rfl : id r = id r)⟩
    have hL' := Matrix.blockUnitriangular_iff.mp hL
    have hL_lower : ∀ r c : Fin n, r < c → L r c = 0 := fun r c hrc ↦
      hL'.1 (OrderDual.toDual_lt_toDual.mpr hrc)
    have hL_diag : ∀ r : Fin n, L r r = 1 := fun r ↦ by
      simpa using hL'.2 (rfl : (OrderDual.toDual ∘ id) r = (OrderDual.toDual ∘ id) r)
    let U₁M : Matrix (Fin n) (Fin n) K :=
      longestUnsigned K n * L * longestUnsigned K n
    have hU₁M_unitri : U₁M.IsUpperUnitriangular := by
      refine (Matrix.isUpperUnitriangular_def _).mpr ⟨fun r c hcr ↦ ?_, fun r ↦ ?_⟩
      · have hentry : U₁M r c = L (Fin.rev r) (Fin.rev c) := by
          dsimp only [U₁M]
          rw [mul_longestUnsigned_apply, Matrix.mul_apply, Finset.sum_eq_single (Fin.rev r)]
          · simp [longestUnsigned_apply]
          · intro k _ hk
            rw [longestUnsigned_apply,
              ite_eq_right (fun h ↦ absurd (Fin.rev_eq_iff.mp h.symm) hk), zero_mul]
          · simp
        rw [hentry]
        exact hL_lower _ _ (Fin.rev_lt_rev.mpr hcr)
      · have hentry : U₁M r r = L (Fin.rev r) (Fin.rev r) := by
          dsimp only [U₁M]
          rw [mul_longestUnsigned_apply, Matrix.mul_apply, Finset.sum_eq_single (Fin.rev r)]
          · simp [longestUnsigned_apply]
          · intro k _ hk
            rw [longestUnsigned_apply,
              ite_eq_right (fun h ↦ absurd (Fin.rev_eq_iff.mp h.symm) hk), zero_mul]
          · simp
        rw [hentry, hL_diag]
    have hD_diag : D = Matrix.diagonal fun r : Fin n ↦ D r r := by
      ext r c
      by_cases hrc : r = c
      · subst hrc; simp
      · rw [Matrix.diagonal_apply_ne _ hrc]
        rcases lt_or_gt_of_ne hrc with hlt | hgt
        · exact hD₂ (OrderDual.toDual_lt_toDual.mpr hlt)
        · exact hD₁ hgt
    have hD_prod : ∏ r : Fin n, D r r = D.det := by
      rw [hD_diag, Matrix.det_diagonal]
      simp
    have hD_unit : ∀ r : Fin n, IsUnit (D r r) := by
      rw [← hD_prod, IsUnit.prod_iff] at hDdet
      exact fun r ↦ hDdet r (Finset.mem_univ r)
    let u₁ : upperUnitriangularGroup (Fin n) K :=
      ⟨hU₁M_unitri.toGL, UpperUnitriangularGroup.mem_iff.mpr (by simpa using hU₁M_unitri)⟩
    let u₂ : upperUnitriangularGroup (Fin n) K :=
      ⟨hU_unitri.toGL, UpperUnitriangularGroup.mem_iff.mpr (by simpa using hU_unitri)⟩
    let d : Fin n → Kˣ := fun r ↦ (hD_unit r).unit
    refine ⟨u₁, u₂, d, Units.ext ?_⟩
    have hgN : (g : Matrix (Fin n) (Fin n) K) = longestUnsigned K n * N := by
      have : g = W₀ * (W₀⁻¹ * g) := by group
      rw [this, Units.val_mul, hW₀_coe]
    rw [hgN, hN_eq, Units.val_mul, Units.val_mul, Units.val_mul]
    simp only [u₁, u₂, IsUpperUnitriangular.coe_toGL, U₁M, diagGL_coe]
    have hd_eq : (Matrix.diagonal fun r ↦ (d r : K)) = D := by
      rw [hD_diag]
      ext r c
      by_cases hrc : r = c <;> simp [hrc, d]
    rw [hd_eq, ← hW₀_coe]
    calc (W₀ : Matrix (Fin n) (Fin n) K) * (L * D * U)
        = ((W₀ : Matrix (Fin n) (Fin n) K) * L * 1) * D * U := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = ((W₀ : Matrix (Fin n) (Fin n) K) * L *
            ((W₀ : Matrix (Fin n) (Fin n) K) * (W₀ : Matrix (Fin n) (Fin n) K))) * D * U := by
          rw [hW₀_coe, longestUnsigned_mul_longestUnsigned]
      _ = (W₀ : Matrix (Fin n) (Fin n) K) * L * (W₀ : Matrix (Fin n) (Fin n) K) *
            (W₀ : Matrix (Fin n) (Fin n) K) * D * U := by
          simp only [Matrix.mul_assoc]

/-- The `j`-th Bruhat number `β_{j+1}(g)` (`j : Fin n`) of `g : GL (Fin n) K` in the open Bruhat
cell `U w₀ T U`, defined as the `j`-th diagonal entry of the torus factor `T` (and `0` outside
the open Bruhat cell). -/
noncomputable def bruhatNumber {n : ℕ} (g : GL (Fin n) K) (j : Fin n) : K := by
  classical
  exact if h : InOpenBruhatCell g then
    (Classical.choose (Classical.choose_spec (Classical.choose_spec h)) j : K)
  else 0

/-- Definitional unfolding of `InOpenBruhatCell`. -/
theorem inOpenBruhatCell_def {n : ℕ} (g : GL (Fin n) K) :
    InOpenBruhatCell g ↔
      ∃ (u₁ u₂ : upperUnitriangularGroup (Fin n) K) (d : Fin n → Kˣ),
        g = (u₁ : GL (Fin n) K) * permutationGL (k := K) Fin.revPerm * diagGL d *
          (u₂ : GL (Fin n) K) :=
  Iff.rfl

/-- Outside the open Bruhat cell `U w₀ T U`, `bruhatNumber g j` defaults to `0`. -/
theorem bruhatNumber_eq_zero_of_not_mem {n : ℕ} {g : GL (Fin n) K} (hg : ¬ InOpenBruhatCell g)
    (j : Fin n) : bruhatNumber g j = 0 := by
  classical
  rw [bruhatNumber, dite_eq_right_iff.mpr fun h ↦ absurd h hg]

/-- On any normal-form decomposition `g = u₁ * P_{w₀} * diagGL d * u₂`, `bruhatNumber g j = d j`. -/
theorem bruhatNumber_spec {n : ℕ} (u₁ u₂ : upperUnitriangularGroup (Fin n) K)
    (d : Fin n → Kˣ) (j : Fin n) :
    bruhatNumber ((u₁ : GL (Fin n) K) * permutationGL (k := K) Fin.revPerm * diagGL d *
      (u₂ : GL (Fin n) K)) j = (d j : K) := by
  classical
  have hmem : InOpenBruhatCell ((u₁ : GL (Fin n) K) * permutationGL (k := K) Fin.revPerm *
      diagGL d * (u₂ : GL (Fin n) K)) := ⟨u₁, u₂, d, rfl⟩
  simp only [bruhatNumber, hmem, ↓reduceDIte]
  have hd := diag_eq_of_openBruhat_eq
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hmem)))
  exact congrArg Units.val (congrFun hd j).symm

theorem bruhatNumber_ne_zero {n : ℕ} {g : GL (Fin n) K} (hg : InOpenBruhatCell g) (j : Fin n) :
    bruhatNumber g j ≠ 0 := by
  obtain ⟨u₁, u₂, d, rfl⟩ := hg
  rw [bruhatNumber_spec]
  exact (d j).ne_zero

/-- Left multiplication by an upper unitriangular matrix (such as a handleslide `xᵢ(-z)`) leaves
membership in the open Bruhat cell and all Bruhat numbers invariant (Remark 2.3(i)). -/
theorem inOpenBruhatCell_mul_left_upperUnitriangular_iff {n : ℕ}
    (u : upperUnitriangularGroup (Fin n) K) (g : GL (Fin n) K) :
    InOpenBruhatCell ((u : GL (Fin n) K) * g) ↔ InOpenBruhatCell g := by
  constructor
  · rintro ⟨u₁, u₂, d, h⟩
    refine ⟨u⁻¹ * u₁, u₂, d, ?_⟩
    rw [Subgroup.coe_mul, InvMemClass.coe_inv]
    calc g = (u : GL (Fin n) K)⁻¹ * ((u : GL (Fin n) K) * g) := by group
      _ = (u : GL (Fin n) K)⁻¹ * (u₁ : GL (Fin n) K) *
            permutationGL (k := K) Fin.revPerm * diagGL d * (u₂ : GL (Fin n) K) := by
          rw [h]; group
  · rintro ⟨u₁, u₂, d, rfl⟩
    refine ⟨u * u₁, u₂, d, ?_⟩
    rw [Subgroup.coe_mul]
    group

theorem bruhatNumber_mul_left_upperUnitriangular {n : ℕ}
    (u : upperUnitriangularGroup (Fin n) K) (g : GL (Fin n) K) (j : Fin n) :
    bruhatNumber ((u : GL (Fin n) K) * g) j = bruhatNumber g j := by
  by_cases hg : InOpenBruhatCell g
  · obtain ⟨u₁, u₂, d, rfl⟩ := hg
    have hmul :
        (u : GL (Fin n) K) * ((u₁ : GL (Fin n) K) * permutationGL (k := K) Fin.revPerm *
          diagGL d * (u₂ : GL (Fin n) K)) =
        ((u * u₁ : upperUnitriangularGroup (Fin n) K) : GL (Fin n) K) *
          permutationGL (k := K) Fin.revPerm * diagGL d * (u₂ : GL (Fin n) K) := by
      rw [Subgroup.coe_mul]; group
    rw [hmul, bruhatNumber_spec, bruhatNumber_spec]
  · have hnot : ¬ InOpenBruhatCell ((u : GL (Fin n) K) * g) :=
      mt (inOpenBruhatCell_mul_left_upperUnitriangular_iff u g).mp hg
    rw [bruhatNumber_eq_zero_of_not_mem hnot, bruhatNumber_eq_zero_of_not_mem hg]

/-- **Product of the first `m` Bruhat numbers** (Example 2.2 & Lemma 2.4, eq. (2.8)):
for `g ∈ U w₀ T U`, `∏_{j=1}^m β_j(g) = (-1)^{m(m-1)/2} Δ^sw_m(g)`. -/
theorem prod_bruhatNumber_eq_swMinor {n : ℕ} {g : GL (Fin n) K} (hg : InOpenBruhatCell g)
    (m : ℕ) (hm : m ≤ n) :
    ∏ j : Fin m, bruhatNumber g (nwIdx hm j) =
      (-1 : K) ^ (m * (m - 1) / 2) * swMinor m hm (g : Matrix (Fin n) (Fin n) K) := by
  obtain ⟨u₁, u₂, d, rfl⟩ := hg
  simp_rw [bruhatNumber_spec]
  rw [swMinor_openBruhat_normalForm, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- **Minor-ratio formula for individual Bruhat numbers**: for `g ∈ U w₀ T U` and `j : Fin n`,
`β_{j+1}(g) = (-1)^j · Δ^sw_{j+1}(g) / Δ^sw_j(g)`. -/
theorem bruhatNumber_eq_swMinor_div {n : ℕ} {g : GL (Fin n) K} (hg : InOpenBruhatCell g)
    (j : Fin n) :
    bruhatNumber g j =
      (-1 : K) ^ j.val * swMinor (j.val + 1) (by omega) (g : Matrix (Fin n) (Fin n) K) /
        swMinor j.val (by omega) (g : Matrix (Fin n) (Fin n) K) := by
  have hj := j.isLt
  have h1 := prod_bruhatNumber_eq_swMinor hg (j.val + 1) (by omega)
  have h0 := prod_bruhatNumber_eq_swMinor hg j.val (by omega)
  have hsw0 : swMinor j.val (by omega) (g : Matrix (Fin n) (Fin n) K) ≠ 0 :=
    (inOpenBruhatCell_iff_forall_swMinor_ne_zero g).mp hg j.val (by omega)
  rw [Fin.prod_univ_castSucc] at h1
  have hcast :
      (∏ i : Fin j.val, bruhatNumber g (nwIdx (by omega : j.val + 1 ≤ n) i.castSucc)) =
        ∏ i : Fin j.val, bruhatNumber g (nwIdx (by omega : j.val ≤ n) i) := rfl
  have hlast : nwIdx (by omega : j.val + 1 ≤ n) (Fin.last j.val) = j := by
    ext; simp [nwIdx]
  rw [hcast, hlast, h0] at h1
  have hpow : (j.val + 1) * (j.val + 1 - 1) / 2 = j.val * (j.val - 1) / 2 + j.val := by
    cases h : j.val with
    | zero => simp
    | succ k =>
      have heq : (k + 1 + 1) * (k + 1) = (k + 1) * k + (k + 1) * 2 := by ring
      simp only [Nat.add_sub_cancel]
      rw [heq, Nat.add_mul_div_right _ _ (by decide)]
  rw [hpow, pow_add] at h1
  have hs0 : (-1 : K) ^ (j.val * (j.val - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hlhs : ((-1 : K) ^ (j.val * (j.val - 1) / 2) *
      swMinor j.val (by omega) (g : Matrix (Fin n) (Fin n) K)) * bruhatNumber g j =
      ((-1 : K) ^ (j.val * (j.val - 1) / 2) *
      swMinor j.val (by omega) (g : Matrix (Fin n) (Fin n) K)) *
        ((-1 : K) ^ j.val * swMinor (j.val + 1) (by omega) (g : Matrix (Fin n) (Fin n) K) /
          swMinor j.val (by omega) (g : Matrix (Fin n) (Fin n) K)) := by
    rw [h1]
    field_simp [hs0, hsw0]
  exact mul_left_cancel₀ (mul_ne_zero hs0 hsw0) hlhs

end OpenBruhatCell

end Papers.arxiv_2601_07776
