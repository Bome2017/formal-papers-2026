module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Pak, Daniel Soskin, "Quantum
   determinants in polynomial time", arXiv:2607.13186 (v1), https://arxiv.org/abs/2607.13186v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13186.ClowInvolution
public import Papers.arxiv_2607_13186.Factorization

/-!
# Unified Defected-Family Support Compression and Weight Factorization

Unified combinatorial compression bijection and exact weight factorization for defected
clow-sequence families across all three defected types (`type1`, `type2`, `type3`) under standard
Lean axioms.

## Main declarations

`DefectedFamily`, `defectedFamilyKey`, `defectedPerSum`, `vper_eq_mper_add_defected`,
`sum_defectedClowSeq_eq_sum_defectedFamily`,
`sum_defectedClowSeq_filter_clowType_eq_sum_defectedFamily`, `replaceColZero`,
`replaceColZeroParam`, `nonzeroParam_replaceColZeroParam`, `isBiparamRQMatrix_replaceColZero`,
`isRQMatrix_replaceColZero`, `isARQMatrix_replaceColZero`,
`mdetBiparam_replaceColZeroParam_eq_mdetQ`, `defectedTailVerts`, `defectedSupportFinset`,
`defectedReducedDim`, `defectedOrderEmb`, `defectedFamilyEquivCycleDecomp`,
`sum_defectedFamily_bqWeight_eq_mul_mdetBiparam`, `sum_defectedFamily_weight_eq_mul_mdet`,
`sum_defectedFamily_weight_eq_mul_mper`.

## Source correspondence

Formalizes the support-compression and prefix-factorization reductions in `arXiv:2607.13186v1`
(`main.tex`, `\label{ss:cancellation}` and `\label{ss:clow-rqij}`).

## Formalization Notes

In `arXiv:2607.13186v1` (`\label{l:type3-qij}`, `main.tex:3112-3115`), the proof states that
replacing column $1$ of a $\mathbf{q}$-RQ matrix with column $k$ produces a $\mathbf{q}$-RQ matrix.
Here `isBiparamRQMatrix_replaceColZero` establishes the exact biparameter relation
`IsBiparamRQMatrix (replaceColZeroParam k₀ q) q (replaceColZero k₀ M)` (see
`README.md#formalization-notes` and
`MooreValiant.lean` for the $3 \times 3$ counterexample).
-/

public section

namespace Papers.arxiv_2607_13186

private theorem prefixClows_eq_take {n : ℕ} (C : NonNodupClowSeq n) :
    prefixClows C = C.1.clows.take (defectClowIdx C).val := rfl
private theorem defectBlockPrefix_eq_take {n : ℕ} (C : NonNodupClowSeq n) :
    defectBlockPrefix C = (C.1.clows[defectClowIdx C]).verts.take ((defectPosIdx C).val + 1) := rfl
private theorem clowType_eq_ite {n : ℕ} (C : NonNodupClowSeq n) :
    clowType C = if 1 < (defectPosIdx C).val then .type1
      else if 0 < (defectClowIdx C).val then .type2 else .type3 := rfl
private theorem suffixVerts_eq_flatten {n : ℕ} (clows : List (Clow n)) (p : ℕ) :
    ClowSeq.suffixVerts clows p = ((clows.drop p).map Clow.verts).flatten := rfl

/-! ### Defected clow-sequence families and fiberwise sum partitions -/

/-- Fiber of defected clow sequences sharing multiset `supp`, prefix `pref`, and block `blk`. -/
abbrev DefectedFamily (n : ℕ) (supp : Multiset (Fin n)) (pref : List (Clow n))
    (blk : List (Fin n)) : Type :=
  {C : DefectedClowSeq n // (C.1.1.lambdaWord : Multiset (Fin n)) = supp ∧
    prefixClows ⟨C.1.1, C.2⟩ = pref ∧ defectBlockPrefix ⟨C.1.1, C.2⟩ = blk}
/-- Partition key `(supp, pref, blk)` assigning each defected clow sequence to its family. -/
def defectedFamilyKey {n : ℕ} (C : DefectedClowSeq n) :
    Multiset (Fin n) × List (Clow n) × List (Fin n) :=
  ((C.1.1.lambdaWord : Multiset (Fin n)), prefixClows ⟨C.1.1, C.2⟩,
    defectBlockPrefix ⟨C.1.1, C.2⟩)
theorem defectedFamilyKey_def {n : ℕ} (C : DefectedClowSeq n) :
    defectedFamilyKey C = ((C.1.1.lambdaWord : Multiset (Fin n)),
      prefixClows ⟨C.1.1, C.2⟩, defectBlockPrefix ⟨C.1.1, C.2⟩) := by rfl
/-- `defectedFamilyKey` is invariant under the defected involution `mvInvolutionN`. -/
@[simp] theorem defectedFamilyKey_mvInvolutionN {n : ℕ} (C : DefectedClowSeq n) :
    defectedFamilyKey (mvInvolutionN n C) = defectedFamilyKey C := by
  have hsub : (⟨(mvInvolutionN n C).1.1, (mvInvolutionN n C).2⟩ : NonNodupClowSeq n) =
      mvInvolution ⟨C.1.1, C.2⟩ := Subtype.ext (coe_mvInvolutionN C)
  exact Prod.ext (Quot.sound (by rw [coe_mvInvolutionN]; exact lambdaWord_perm_mvInvolution _))
    (Prod.ext (by simp only [defectedFamilyKey_def, hsub, prefixClows_mvInvolution])
      (by simp only [defectedFamilyKey_def, hsub, defectBlockPrefix_mvInvolution]))
/-- The length of `prefixClows C` equals `(defectClowIdx C).val`. -/
theorem length_prefixClows {n : ℕ} (C : NonNodupClowSeq n) :
    (prefixClows C).length = (defectClowIdx C).val := by
  rw [prefixClows_eq_take, List.length_take]; exact Nat.min_eq_left (defectClowIdx C).isLt.le
/-- The length of `defectBlockPrefix C` equals `(defectPosIdx C).val + 1`. -/
theorem length_defectBlockPrefix {n : ℕ} (C : NonNodupClowSeq n) :
    (defectBlockPrefix C).length = (defectPosIdx C).val + 1 := by
  rw [defectBlockPrefix_eq_take, List.length_take]
  exact Nat.min_eq_left (Nat.succ_le_of_lt (defectPosIdx C).isLt)
/-- `clowType C` depends only on `(prefixClows C).length` and `(defectBlockPrefix C).length`. -/
theorem clowType_eq_of_lengths {n : ℕ} (C : NonNodupClowSeq n) :
    clowType C = if 2 < (defectBlockPrefix C).length then .type1
      else if 0 < (prefixClows C).length then .type2 else .type3 := by
  rw [clowType_eq_ite, length_prefixClows, length_defectBlockPrefix]
  simp [show (1 < (defectPosIdx C).val) ↔ (2 < (defectPosIdx C).val + 1) by omega]
/-- Two defected clow sequences with the same `defectedFamilyKey` have the same `clowType`. -/
theorem clowType_eq_of_defectedFamilyKey_eq {n : ℕ} {C₁ C₂ : DefectedClowSeq n}
    (h : defectedFamilyKey C₁ = defectedFamilyKey C₂) :
    clowType ⟨C₁.1.1, C₁.2⟩ = clowType ⟨C₂.1.1, C₂.2⟩ := by
  simp only [defectedFamilyKey_def, Prod.mk.injEq] at h
  rw [clowType_eq_of_lengths, clowType_eq_of_lengths, h.2.1, h.2.2]
/-- Unsigned sum of weights over defected clow sequences $\mathcal{C}_n^{\circ}$. -/
noncomputable def defectedPerSum {A : Type*} [Semiring A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) : A := ∑ C : DefectedClowSeq n, clowSeqWeight M C.1.1
theorem defectedPerSum_def {A : Type*} [Semiring A] {n : ℕ} (M : Matrix (Fin n) (Fin n) A) :
    defectedPerSum M = ∑ C : DefectedClowSeq n, clowSeqWeight M C.1.1 := by rfl
/-- Decomposition of `vper` into `mper` plus the unsigned sum over defected clow sequences. -/
theorem vper_eq_mper_add_defected {A : Type*} [Semiring A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) : vper M = mper M + defectedPerSum M := by
  rw [vper_def, mper_def, defectedPerSum_def]
  exact sum_clowSeqN_eq_sum_cycleDecomp_add_sum_defected (fun C ↦ clowSeqWeight M C.1)
/-- Fiberwise decomposition of any finite sum over `DefectedClowSeq n` into `DefectedFamily`
fibers indexed by `defectedFamilyKey`. -/
theorem sum_defectedClowSeq_eq_sum_defectedFamily {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : DefectedClowSeq n → M) :
    (∑ C : DefectedClowSeq n, f C) = ∑ k ∈ Finset.univ.image (@defectedFamilyKey n),
      ∑ C : DefectedFamily n k.1 k.2.1 k.2.2, f C.1 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := @defectedFamilyKey n)
    (t := Finset.univ.image (@defectedFamilyKey n))
    (fun C _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ C))]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_subtype (Finset.univ.filter fun C ↦
    defectedFamilyKey C = k) (fun C ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, defectedFamilyKey_def,
        Prod.ext_iff]) f
/-- Fiberwise decomposition of any finite sum over defected clow sequences of a fixed `ClowType`
into full `DefectedFamily` fibers. -/
theorem sum_defectedClowSeq_filter_clowType_eq_sum_defectedFamily {M : Type*} [AddCommMonoid M]
    {n : ℕ} (t : ClowType) (f : DefectedClowSeq n → M) :
    (∑ C ∈ Finset.univ.filter (fun C : DefectedClowSeq n ↦ clowType ⟨C.1.1, C.2⟩ = t), f C) =
      ∑ k ∈ (Finset.univ.filter (fun C : DefectedClowSeq n ↦
          clowType ⟨C.1.1, C.2⟩ = t)).image (@defectedFamilyKey n),
        ∑ C : DefectedFamily n k.1 k.2.1 k.2.2, f C.1 := by
  let S := Finset.univ.filter (fun C : DefectedClowSeq n ↦ clowType ⟨C.1.1, C.2⟩ = t)
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (g := @defectedFamilyKey n)
    (t := S.image (@defectedFamilyKey n)) (fun C hC ↦ Finset.mem_image_of_mem _ hC)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨C₀, hC₀S, rfl⟩ := Finset.mem_image.mp hk
  refine Finset.sum_subtype (S.filter fun C ↦ defectedFamilyKey C = defectedFamilyKey C₀)
    (fun C ↦ ?_) f
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, hk⟩ ↦ by simpa only [defectedFamilyKey_def, Prod.ext_iff] using hk, fun h ↦ by
    have hk : defectedFamilyKey C = defectedFamilyKey C₀ := by
      simp only [defectedFamilyKey_def, Prod.ext_iff]; exact h
    exact ⟨(clowType_eq_of_defectedFamilyKey_eq hk).trans (Finset.mem_filter.mp hC₀S).2, hk⟩⟩
/-- Fiberwise decomposition of `defectedSignedBqSum` over `DefectedFamily`. -/
theorem defectedSignedBqSum_eq_sum_defectedFamily {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]
    {n : ℕ} (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    defectedSignedBqSum q M = ∑ k ∈ Finset.univ.image (@defectedFamilyKey n),
      ∑ C : DefectedFamily n k.1 k.2.1 k.2.2, (C.1.1.1.sign : ℤ) • clowSeqBqWeight q M C.1.1.1 :=
  defectedSignedBqSum_def q M ▸ sum_defectedClowSeq_eq_sum_defectedFamily _
/-- Fiberwise decomposition of `defectedSignedSum` over `DefectedFamily`. -/
theorem defectedSignedSum_eq_sum_defectedFamily {A : Type*} [Ring A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) :
    defectedSignedSum M = ∑ k ∈ Finset.univ.image (@defectedFamilyKey n),
      ∑ C : DefectedFamily n k.1 k.2.1 k.2.2, (C.1.1.1.sign : ℤ) • clowSeqWeight M C.1.1.1 :=
  defectedSignedSum_def M ▸ sum_defectedClowSeq_eq_sum_defectedFamily _
/-- Fiberwise decomposition of `defectedPerSum` over `DefectedFamily`. -/
theorem defectedPerSum_eq_sum_defectedFamily {A : Type*} [Semiring A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) :
    defectedPerSum M = ∑ k ∈ Finset.univ.image (@defectedFamilyKey n),
      ∑ C : DefectedFamily n k.1 k.2.1 k.2.2, clowSeqWeight M C.1.1.1 :=
  defectedPerSum_def M ▸ sum_defectedClowSeq_eq_sum_defectedFamily _

/-! ### Column-zero replacement matrix and biparameter array -/

/-- Extracting a principal submatrix along `ι : Fin m ↪o Fin n` preserves `IsRQMatrix`. -/
theorem IsRQMatrix.submatrix_orderEmb {A : Type*} [Ring A] {m n : ℕ}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsRQMatrix M) (ι : Fin m ↪o Fin n) :
    IsRQMatrix (M.submatrix ι ι) := by
  rw [isRQMatrix_def] at hM ⊢
  exact ⟨fun _ _ _ h ↦ hM.1 _ _ _ (ι.strictMono h),
    fun _ _ _ _ h₁ h₂ ↦ hM.2 _ _ _ _ (ι.strictMono h₁) (ι.strictMono h₂)⟩
/-- Extracting a principal submatrix along `ι : Fin m ↪o Fin n` preserves `IsARQMatrix`. -/
theorem IsARQMatrix.submatrix_orderEmb {A : Type*} [Ring A] {m n : ℕ}
    {M : Matrix (Fin n) (Fin n) A} (hM : IsARQMatrix M) (ι : Fin m ↪o Fin n) :
    IsARQMatrix (M.submatrix ι ι) := by
  rw [isARQMatrix_def] at hM ⊢
  exact ⟨fun _ _ _ h ↦ hM.1 _ _ _ (ι.strictMono h),
    fun _ _ _ _ h₁ h₂ ↦ hM.2 _ _ _ _ (ι.strictMono h₁) (ι.strictMono h₂)⟩

/-- Matrix obtained from `M` by replacing column `0` with column `k₀` (columns first, rows
second). -/
def replaceColZero {A : Type*} {m : ℕ} (k₀ : Fin m) (M : Matrix (Fin m) (Fin m) A) :
    Matrix (Fin m) (Fin m) A := Matrix.of fun c r ↦ if c.val = 0 then M k₀ r else M c r
theorem replaceColZero_def {A : Type*} {m : ℕ} (k₀ : Fin m) (M : Matrix (Fin m) (Fin m) A) :
    replaceColZero k₀ M = Matrix.of fun c r ↦ if c.val = 0 then M k₀ r else M c r := by rfl
@[simp] theorem replaceColZero_apply_zero {A : Type*} {m : ℕ} [NeZero m] (k₀ : Fin m)
    (M : Matrix (Fin m) (Fin m) A) (r : Fin m) : replaceColZero k₀ M 0 r = M k₀ r := by
  simp [replaceColZero]
/-- Entry of `replaceColZero k₀ M` in column `c` with `c.val = 0`. -/
theorem replaceColZero_apply_of_val_eq_zero {A : Type*} {m : ℕ} (k₀ : Fin m)
    (M : Matrix (Fin m) (Fin m) A) {c : Fin m} (hc : c.val = 0) (r : Fin m) :
    replaceColZero k₀ M c r = M k₀ r := by simp [replaceColZero, hc]
/-- Entry of `replaceColZero k₀ M` in any column `c` with `c.val ≠ 0`. -/
theorem replaceColZero_apply_of_ne_zero {A : Type*} {m : ℕ} (k₀ : Fin m)
    (M : Matrix (Fin m) (Fin m) A) {c : Fin m} (hc : c.val ≠ 0) (r : Fin m) :
    replaceColZero k₀ M c r = M c r := by simp [replaceColZero, hc]
/-- Columns `0` and `k₀` of `replaceColZero k₀ M` are identically equal. -/
theorem replaceColZero_col_eq {A : Type*} {m : ℕ} (k₀ : Fin m) (M : Matrix (Fin m) (Fin m) A)
    (r : Fin m) :
    replaceColZero k₀ M ⟨0, Nat.zero_lt_of_lt k₀.isLt⟩ r = replaceColZero k₀ M k₀ r := by
  by_cases hk : k₀.val = 0 <;> simp [replaceColZero, hk]
/-- When `0 < k₀.val`, `replaceColZero k₀ M` has two distinct equal columns (`0` and `k₀`). -/
theorem exists_distinct_equal_cols_replaceColZero {A : Type*} {m : ℕ} {k₀ : Fin m}
    (hk₀ : 0 < k₀.val) (M : Matrix (Fin m) (Fin m) A) :
    ∃ c₁ c₂ : Fin m, c₁ ≠ c₂ ∧ ∀ r : Fin m,
      replaceColZero k₀ M c₁ r = replaceColZero k₀ M c₂ r :=
  ⟨⟨0, Nat.zero_lt_of_lt k₀.isLt⟩, k₀, Fin.ne_of_val_ne hk₀.ne, replaceColZero_col_eq k₀ M⟩

/-- Adapted column parameter array for `replaceColZero k₀ M`: pairs `(0, d)` use `(q_{d,k₀})⁻¹`
for `d < k₀`, `q_{k₀,d}` for `k₀ < d`, and `1` for `d = k₀`; pairs with `0 < c` retain `q`. -/
def replaceColZeroParam {𝕜 : Type*} [Inv 𝕜] [One 𝕜] {m : ℕ} (k₀ : Fin m)
    (q : StrictPair m → 𝕜) : StrictPair m → 𝕜 := fun p ↦
  if p.1.1.val = 0 then
    if h1 : p.1.2 < k₀ then (q ⟨(p.1.2, k₀), h1⟩)⁻¹
    else if h2 : k₀ < p.1.2 then q ⟨(k₀, p.1.2), h2⟩ else 1
  else q p
theorem replaceColZeroParam_def {𝕜 : Type*} [Inv 𝕜] [One 𝕜] {m : ℕ} (k₀ : Fin m)
    (q : StrictPair m → 𝕜) : replaceColZeroParam k₀ q = fun p ↦
      if p.1.1.val = 0 then
        if h1 : p.1.2 < k₀ then (q ⟨(p.1.2, k₀), h1⟩)⁻¹
        else if h2 : k₀ < p.1.2 then q ⟨(k₀, p.1.2), h2⟩ else 1
      else q p := by rfl
/-- On strict pairs `(c, d)` with `c.val ≠ 0`, `replaceColZeroParam k₀ q` agrees with `q`. -/
theorem replaceColZeroParam_apply_of_ne_zero {𝕜 : Type*} [Inv 𝕜] [One 𝕜] {m : ℕ} (k₀ : Fin m)
    (q : StrictPair m → 𝕜) {p : StrictPair m} (hp : p.1.1.val ≠ 0) :
    replaceColZeroParam k₀ q p = q p := by simp [replaceColZeroParam, hp]
/-- `replaceColZeroParam` preserves everywhere-nonvanishing of parameters. -/
theorem nonzeroParam_replaceColZeroParam {𝕜 : Type*} [GroupWithZero 𝕜] {m : ℕ} (k₀ : Fin m)
    {q : StrictPair m → 𝕜} (hq : NonzeroParam q) : NonzeroParam (replaceColZeroParam k₀ q) := by
  rw [nonzeroParam_iff] at hq ⊢; intro p; simp only [replaceColZeroParam]
  split_ifs <;> first | exact inv_ne_zero (hq _) | exact one_ne_zero | exact hq _

private theorem replaceColZero_col_cases {A : Type*} {m : ℕ} (k₀ : Fin m)
    (M : Matrix (Fin m) (Fin m) A) {P : (Fin m → A) → Prop} (hM : ∀ k : Fin m, P (M k)) :
    ∀ k : Fin m, P (replaceColZero k₀ M k) := fun k ↦ by
  by_cases hk : k.val = 0
  · convert hM k₀ using 1; exact funext fun r ↦ replaceColZero_apply_of_val_eq_zero k₀ M hk r
  · convert hM k using 1; exact funext fun r ↦ replaceColZero_apply_of_ne_zero k₀ M hk r

private theorem replaceColZero_pair_cases {A : Type*} {m : ℕ} (k₀ : Fin m)
    (M : Matrix (Fin m) (Fin m) A) {P : ∀ c d : Fin m, c < d → (Fin m → A) → (Fin m → A) → Prop}
    (hlt : ∀ {c d : Fin m} (hcd : c < d), c.val = 0 → d < k₀ → P c d hcd (M k₀) (M d))
    (heq : ∀ {c : Fin m} (hck : c < k₀), c.val = 0 → P c k₀ hck (M k₀) (M k₀))
    (hgt : ∀ {c d : Fin m} (hcd : c < d), c.val = 0 → k₀ < d → P c d hcd (M k₀) (M d))
    (hne : ∀ {c d : Fin m} (hcd : c < d), c.val ≠ 0 → P c d hcd (M c) (M d)) :
    ∀ c d : Fin m, (hcd : c < d) → P c d hcd (replaceColZero k₀ M c) (replaceColZero k₀ M d) := by
  intro c d hcd
  have hd : replaceColZero k₀ M d = M d := funext fun r ↦
    replaceColZero_apply_of_ne_zero k₀ M (show d.val ≠ 0 by have := Fin.lt_def.mp hcd; omega) r
  rw [hd]
  by_cases hc0 : c.val = 0
  · have hc : replaceColZero k₀ M c = M k₀ := funext fun r ↦
      replaceColZero_apply_of_val_eq_zero k₀ M hc0 r
    rw [hc]
    rcases lt_trichotomy d k₀ with h | rfl | h
    · exact hlt hcd hc0 h
    · exact heq hcd hc0
    · exact hgt hcd hc0 h
  · have hc : replaceColZero k₀ M c = M c := funext fun r ↦
      replaceColZero_apply_of_ne_zero k₀ M hc0 r
    rw [hc]
    exact hne hcd hc0

/-- Replacing column `0` of a $\mathbf{q}$-RQ matrix by column `k₀` produces a biparameter
`(replaceColZeroParam k₀ q, q)`-RQ matrix. -/
theorem isBiparamRQMatrix_replaceColZero {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {m : ℕ}
    (k₀ : Fin m) {q : StrictPair m → 𝕜} {M : Matrix (Fin m) (Fin m) A}
    (hM : IsQRQMatrix q M) (hq : NonzeroParam q) :
    IsBiparamRQMatrix (replaceColZeroParam k₀ q) q (replaceColZero k₀ M) := by
  rw [isQRQMatrix_def] at hM; rw [nonzeroParam_iff] at hq; rw [isBiparamRQMatrix_def]
  refine ⟨fun k i j hij ↦ replaceColZero_col_cases k₀ M
      (P := fun col ↦ ∀ i j, (hij : i < j) → col j * col i = q ⟨(i, j), hij⟩ • (col i * col j))
      hM.1 k i j hij, fun c d i j hij hcd ↦ ?_⟩
  refine replaceColZero_pair_cases k₀ M
    (P := fun c d hcd col1 col2 ↦ col1 j * col2 i - q ⟨(i, j), hij⟩ • (col1 i * col2 j) =
      (replaceColZeroParam k₀ q ⟨(c, d), hcd⟩ * q ⟨(i, j), hij⟩) • (col2 i * col1 j) -
        replaceColZeroParam k₀ q ⟨(c, d), hcd⟩ • (col2 j * col1 i))
    (fun {c d} hcd hc0 hlt ↦ ?_) (fun {c} hck hc0 ↦ ?_) (fun {c d} hcd hc0 hgt ↦ ?_)
    (fun {c d} hcd hc0 ↦ ?_) c d hcd
  · rw [show replaceColZeroParam k₀ q ⟨(c, d), hcd⟩ = (q ⟨(d, k₀), hlt⟩)⁻¹ by
      simp [replaceColZeroParam, hc0, hlt]]
    have hneg : q ⟨(i, j), hij⟩ • (M d i * M k₀ j) - M d j * M k₀ i =
        q ⟨(d, k₀), hlt⟩ • (M k₀ j * M d i - q ⟨(i, j), hij⟩ • (M k₀ i * M d j)) := by
      rw [smul_sub, smul_smul, ← neg_sub (M d j * M k₀ i), hM.2 d k₀ i j hij hlt, neg_sub]
    have hs := congrArg ((q ⟨(d, k₀), hlt⟩)⁻¹ • ·) hneg
    rw [inv_smul_smul₀ (hq ⟨(d, k₀), hlt⟩), smul_sub, smul_smul] at hs; exact hs.symm
  · rw [show replaceColZeroParam k₀ q ⟨(c, k₀), hck⟩ = 1 by simp [replaceColZeroParam, hc0],
      one_mul, one_smul, hM.1 k₀ i j hij, sub_self]
  · rw [show replaceColZeroParam k₀ q ⟨(c, d), hcd⟩ = q ⟨(k₀, d), hgt⟩ by
      simp [replaceColZeroParam, hc0, asymm hgt, hgt]]
    exact hM.2 k₀ d i j hij hgt
  · rw [replaceColZeroParam_apply_of_ne_zero k₀ q (p := ⟨(c, d), hcd⟩) hc0]
    exact hM.2 c d i j hij hcd

/-- Replacing column `0` of an RQ matrix over any ring by column `k₀` preserves `IsRQMatrix`. -/
theorem isRQMatrix_replaceColZero {A : Type*} [Ring A] {m : ℕ} (k₀ : Fin m)
    {M : Matrix (Fin m) (Fin m) A} (hM : IsRQMatrix M) : IsRQMatrix (replaceColZero k₀ M) := by
  rw [isRQMatrix_def] at hM ⊢
  refine ⟨fun k i j hij ↦ replaceColZero_col_cases k₀ M
      (P := fun col ↦ ∀ i j, i < j → col j * col i = col i * col j) hM.1 k i j hij,
    fun c d i j hij hcd ↦ replaceColZero_pair_cases k₀ M
      (P := fun _ _ _ col1 col2 ↦
        col1 i * col2 j - col1 j * col2 i = col2 j * col1 i - col2 i * col1 j)
      (fun _ _ hlt ↦ by simpa only [neg_sub] using (congrArg Neg.neg (hM.2 _ k₀ i j hij hlt)).symm)
      (fun _ _ ↦ by rw [hM.1 k₀ i j hij, sub_self])
      (fun _ _ hgt ↦ hM.2 k₀ _ i j hij hgt)
      (fun hcd _ ↦ hM.2 _ _ i j hij hcd) c d hcd⟩

/-- Replacing column `0` of an ARQ matrix over any ring by column `k₀` preserves `IsARQMatrix`. -/
theorem isARQMatrix_replaceColZero {A : Type*} [Ring A] {m : ℕ} (k₀ : Fin m)
    {M : Matrix (Fin m) (Fin m) A} (hM : IsARQMatrix M) : IsARQMatrix (replaceColZero k₀ M) := by
  rw [isARQMatrix_def] at hM ⊢
  refine ⟨fun k i j hij ↦ replaceColZero_col_cases k₀ M
      (P := fun col ↦ ∀ i j, i < j → col j * col i = -(col i * col j)) hM.1 k i j hij,
    fun c d i j hij hcd ↦ replaceColZero_pair_cases k₀ M
      (P := fun _ _ _ col1 col2 ↦
        col1 j * col2 i + col1 i * col2 j = col2 i * col1 j + col2 j * col1 i)
      (fun _ _ hlt ↦ by
        have hrel := hM.2 _ k₀ i j hij hlt
        rw [add_comm (M _ j * M k₀ i), add_comm (M k₀ i * M _ j)] at hrel; exact hrel.symm)
      (fun _ _ ↦ by rw [hM.1 k₀ i j hij, neg_add_cancel, add_neg_cancel])
      (fun _ _ hgt ↦ hM.2 k₀ _ i j hij hgt)
      (fun hcd _ ↦ hM.2 _ _ i j hij hcd) c d hcd⟩
/-- On every canonical cycle decomposition `D : CycleDecomp m`, `clowSeqBiparamWeight` with
column parameter `replaceColZeroParam k₀ q` equals `clowSeqBqWeight q`. -/
theorem clowSeqBiparamWeight_replaceColZeroParam_cycleDecomp {𝕜 A : Type*} [Field 𝕜] [Ring A]
    [Algebra 𝕜 A] {m : ℕ} (k₀ : Fin m) (q : StrictPair m → 𝕜) (M : Matrix (Fin m) (Fin m) A)
    (D : CycleDecomp m) :
    clowSeqBiparamWeight (replaceColZeroParam k₀ q) q M D.1.1 = clowSeqBqWeight q M D.1.1 := by
  rw [clowSeqBiparamWeight_eq_smul_clowSeqWeight, clowSeqBqWeight_eq_smul_clowSeqWeight]; congr 2
  have hm : 0 < m := Nat.zero_lt_of_lt k₀.isLt
  obtain ⟨tail, hlam, htail⟩ :=
    head_first_permEquivCycleDecomp hm ((permEquivCycleDecomp m).symm D)
  rw [← (permEquivCycleDecomp m).apply_symm_apply D, hlam, bqInvProd_cons, bqInvProd_cons]
  have hones : ∀ r : StrictPair m → 𝕜,
      (tail.map fun x ↦ if h : x < ⟨0, hm⟩ then r ⟨(x, ⟨0, hm⟩), h⟩ else 1) =
        List.replicate tail.length 1 := fun r ↦ List.ext_getElem (by simp) fun i hi₁ _ ↦ by
    simp only [List.length_map] at hi₁
    rw [List.getElem_map, List.getElem_replicate,
      dite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (Fin.mk_le_mk.mpr (Nat.zero_le _)))]
  rw [hones _, hones _, List.prod_replicate, one_pow, one_mul, one_mul, bqInvProd_def,
    bqInvProd_def]
  exact Finset.prod_congr rfl fun p _ ↦ replaceColZeroParam_apply_of_ne_zero k₀ q
    (Fin.lt_def.mp (htail (tail.get p.1.2) (List.get_mem tail p.1.2))).ne'
/-- The biparameter Moore determinant with column parameter `replaceColZeroParam k₀ q` equals
`mdetQ q`. -/
theorem mdetBiparam_replaceColZeroParam_eq_mdetQ {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]
    {m : ℕ} (k₀ : Fin m) (q : StrictPair m → 𝕜) (M : Matrix (Fin m) (Fin m) A) :
    mdetBiparam (replaceColZeroParam k₀ q) q M = mdetQ q M := by
  rw [mdetBiparam_def, mdetQ_def]
  exact Finset.sum_congr rfl fun D _ ↦ by rw [clowSeqBiparamWeight_replaceColZeroParam_cycleDecomp]

/-! ### Support compression bijection on a nonempty defected family -/

/-- Tail vertex list after `defectPosIdx C` in the defected clow followed by later clows. -/
def defectedTailVerts {n : ℕ} (C : NonNodupClowSeq n) : List (Fin n) :=
  (C.1.clows[defectClowIdx C]).verts.drop ((defectPosIdx C).val + 1) ++
    ClowSeq.suffixVerts C.1.clows ((defectClowIdx C).val + 1)
theorem defectedTailVerts_def {n : ℕ} (C : NonNodupClowSeq n) :
    defectedTailVerts C = (C.1.clows[defectClowIdx C]).verts.drop ((defectPosIdx C).val + 1) ++
      ClowSeq.suffixVerts C.1.clows ((defectClowIdx C).val + 1) := by rfl
private theorem clows_eq_prefix_cons_drop {n : ℕ} (C : NonNodupClowSeq n) :
    C.1.clows = prefixClows C ++
      (C.1.clows[defectClowIdx C]) :: C.1.clows.drop ((defectClowIdx C).val + 1) := by
  have hd : C.1.clows.drop (defectClowIdx C).val =
      (C.1.clows[defectClowIdx C]) :: C.1.clows.drop ((defectClowIdx C).val + 1) := by
    simpa only [Fin.getElem_fin] using List.drop_eq_getElem_cons (defectClowIdx C).isLt
  rw [prefixClows_eq_take, ← hd, List.take_append_drop]
private theorem lambdaWord_eq_pref_append_blk_append_tail {n : ℕ} (C : NonNodupClowSeq n) :
    C.1.lambdaWord = ((prefixClows C).map Clow.verts).flatten ++ defectBlockPrefix C ++
      defectedTailVerts C := by
  rw [ClowSeq.lambdaWord_def, show (@Clow.lambdaWord n) = Clow.verts from
    funext Clow.lambdaWord_def]
  conv_lhs => rw [clows_eq_prefix_cons_drop C]
  rw [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
    defectedTailVerts_def, suffixVerts_eq_flatten, defectBlockPrefix_eq_take, List.append_assoc,
    ← List.append_assoc ((C.1.clows[defectClowIdx C]).verts.take _), List.take_append_drop]
/-- The tail vertex list `defectedTailVerts C` is duplicate-free. -/
theorem nodup_defectedTailVerts {n : ℕ} (C : NonNodupClowSeq n) : (defectedTailVerts C).Nodup :=
  ((eq_defectPosIdx_iff C (defectPosIdx C)).mp rfl).2
/-- The repeated vertex at `defectPosIdx C` appears in `defectedTailVerts C`. -/
theorem defectVert_mem_defectedTailVerts {n : ℕ} (C : NonNodupClowSeq n) :
    (C.1.clows[defectClowIdx C]).verts[defectPosIdx C] ∈ defectedTailVerts C :=
  ((eq_defectPosIdx_iff C (defectPosIdx C)).mp rfl).1
/-- Every vertex in `defectedTailVerts C` is strictly greater than the defected clow head. -/
theorem defectHead_lt_of_mem_defectedTailVerts {n : ℕ} (C : NonNodupClowSeq n) {x : Fin n}
    (hx : x ∈ defectedTailVerts C) : (C.1.clows[defectClowIdx C]).head < x := by
  rw [defectedTailVerts_def, List.mem_append] at hx
  rcases hx with hdrop | hsuf
  · have hsub : List.Sublist ((C.1.clows[defectClowIdx C]).verts.drop ((defectPosIdx C).val + 1))
        (C.1.clows[defectClowIdx C]).verts.tail := by
      rw [← List.drop_one]
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ (defectPosIdx C).val + 1 by omega)
      rw [hk, ← List.drop_drop]; exact List.drop_sublist k _
    exact (C.1.clows[defectClowIdx C]).head_lt_tail x (hsub.subset hdrop)
  · exact head_lt_of_mem_suffixVerts_succ C.1 (defectClowIdx C).isLt hsuf
/-- `defectBlockPrefix C` decomposes as `h :: mid ++ [e']` with `h < x` for `x ∈ mid` and
`h < e'`. -/
theorem defectBlockPrefix_decomp {n : ℕ} (C : NonNodupClowSeq n) :
    ∃ mid : List (Fin n),
      defectBlockPrefix C = (C.1.clows[defectClowIdx C]).head :: mid ++
          [(C.1.clows[defectClowIdx C]).verts[defectPosIdx C]] ∧
        (∀ x ∈ mid, (C.1.clows[defectClowIdx C]).head < x) ∧
        (C.1.clows[defectClowIdx C]).head <
          (C.1.clows[defectClowIdx C]).verts[defectPosIdx C] := by
  set Cp := C.1.clows[defectClowIdx C]; set j := defectPosIdx C
  have hj_pos : 0 < j.val := defectPosIdx_pos C; have hj_lt : j.val < Cp.verts.length := j.isLt
  have htake : Cp.verts.take (j.val + 1) = Cp.verts.take j.val ++ [Cp.verts[j]] := by
    simpa only [Fin.getElem_fin] using List.take_succ_eq_append_getElem hj_lt
  have hpre_ne : Cp.verts.take j.val ≠ [] := fun hnil ↦ by
    have hlen := congr_arg List.length hnil
    rw [List.length_take, Nat.min_eq_left hj_lt.le, List.length_nil] at hlen; omega
  have hhd_pre : (Cp.verts.take j.val).head hpre_ne = Cp.head := by
    rw [List.head_eq_getElem, List.getElem_take]; exact Cp.verts_getElem_zero
  let mid := (Cp.verts.take j.val).tail
  refine ⟨mid, by rw [defectBlockPrefix_eq_take, htake, ← List.cons_head_tail hpre_ne, hhd_pre,
      List.cons_append], fun x hx ↦ Cp.head_lt_tail x ?_, ?_⟩
  · rcases hverts : Cp.verts with _ | ⟨a, t⟩
    · exact absurd hverts Cp.verts_ne_nil
    · rcases hj : j.val with _ | k
      · omega
      · exact List.mem_of_mem_take (by simpa [mid, hverts, hj] using hx)
  · have hlt1 : j.val - 1 < (Cp.verts.drop 1).length := by rw [List.length_drop]; omega
    have hget : (Cp.verts.drop 1)[j.val - 1]'hlt1 = Cp.verts[j] := by
      rw [List.getElem_drop]; simp [Nat.add_sub_cancel' hj_pos]
    exact Cp.head_lt_tail _ (by rw [← List.drop_one, ← hget]; exact List.getElem_mem hlt1)
/-- Active compressed vertex set `insert h (defectedTailVerts C).toFinset`. -/
def defectedSupportFinset {n : ℕ} (C : NonNodupClowSeq n) : Finset (Fin n) :=
  insert (C.1.clows[defectClowIdx C]).head (defectedTailVerts C).toFinset
theorem defectedSupportFinset_def {n : ℕ} (C : NonNodupClowSeq n) :
    defectedSupportFinset C =
      insert (C.1.clows[defectClowIdx C]).head (defectedTailVerts C).toFinset := by rfl
/-- Reduced dimension `m = (defectedSupportFinset C).card` of the compressed problem. -/
def defectedReducedDim {n : ℕ} (C : NonNodupClowSeq n) : ℕ := (defectedSupportFinset C).card
theorem defectedReducedDim_def {n : ℕ} (C : NonNodupClowSeq n) :
    defectedReducedDim C = (defectedSupportFinset C).card := by rfl
/-- Strictly monotone embedding `Fin (defectedReducedDim C) ↪o Fin n` of
`defectedSupportFinset C`. -/
def defectedOrderEmb {n : ℕ} (C : NonNodupClowSeq n) : Fin (defectedReducedDim C) ↪o Fin n :=
  (defectedSupportFinset C).orderEmbOfFin (defectedReducedDim_def C).symm
theorem defectedOrderEmb_def {n : ℕ} (C : NonNodupClowSeq n) :
    defectedOrderEmb C =
      (defectedSupportFinset C).orderEmbOfFin (defectedReducedDim_def C).symm := by rfl
private theorem defectedTailVerts_perm_of_family {n : ℕ} {supp : Multiset (Fin n)}
    {pref : List (Clow n)} {blk : List (Fin n)} (C₁ C₂ : DefectedFamily n supp pref blk) :
    (defectedTailVerts ⟨C₁.1.1.1, C₁.1.2⟩).Perm (defectedTailVerts ⟨C₂.1.1.1, C₂.1.2⟩) := by
  have h1 := lambdaWord_eq_pref_append_blk_append_tail ⟨C₁.1.1.1, C₁.1.2⟩
  have h2 := lambdaWord_eq_pref_append_blk_append_tail ⟨C₂.1.1.1, C₂.1.2⟩
  rw [C₁.2.2.1, C₁.2.2.2] at h1; rw [C₂.2.2.1, C₂.2.2.2] at h2
  have hperm := Multiset.coe_eq_coe.mp (C₁.2.1.trans C₂.2.1.symm); rw [h1, h2] at hperm
  exact (List.perm_append_left_iff ((pref.map Clow.verts).flatten ++ blk)).mp hperm
private theorem defectHead_eq_of_family {n : ℕ} {supp : Multiset (Fin n)} {pref : List (Clow n)}
    {blk : List (Fin n)} (C₁ C₂ : DefectedFamily n supp pref blk) :
    (C₁.1.1.1.clows[defectClowIdx ⟨C₁.1.1.1, C₁.1.2⟩]).head =
      (C₂.1.1.1.clows[defectClowIdx ⟨C₂.1.1.1, C₂.1.2⟩]).head := by
  obtain ⟨_, h₁, _, _⟩ := defectBlockPrefix_decomp ⟨C₁.1.1.1, C₁.1.2⟩
  obtain ⟨_, h₂, _, _⟩ := defectBlockPrefix_decomp ⟨C₂.1.1.1, C₂.1.2⟩
  rw [C₁.2.2.2] at h₁; rw [C₂.2.2.2] at h₂; simpa using congr_arg List.head? (h₁.symm.trans h₂)
/-- The length of `defectedTailVerts C` equals `defectedReducedDim C - 1`. -/
theorem length_defectedTailVerts {n : ℕ} (C : NonNodupClowSeq n) :
    (defectedTailVerts C).length = defectedReducedDim C - 1 := by
  rw [defectedReducedDim_def, defectedSupportFinset_def]
  have hnotmem : (C.1.clows[defectClowIdx C]).head ∉ (defectedTailVerts C).toFinset := by
    rw [List.mem_toFinset]
    exact fun hmem ↦ lt_irrefl _ (defectHead_lt_of_mem_defectedTailVerts C hmem)
  rw [Finset.card_insert_of_notMem hnotmem,
    List.toFinset_card_of_nodup (nodup_defectedTailVerts C)]; omega
/-- The reduced dimension `defectedReducedDim C` is at least `2`. -/
theorem two_le_defectedReducedDim {n : ℕ} (C : NonNodupClowSeq n) : 2 ≤ defectedReducedDim C := by
  have := List.length_pos_of_mem (defectVert_mem_defectedTailVerts C)
  have := length_defectedTailVerts C; omega
/-- The range of `defectedOrderEmb C` is `defectedSupportFinset C`. -/
theorem range_defectedOrderEmb {n : ℕ} (C : NonNodupClowSeq n) :
    Set.range (defectedOrderEmb C) = (defectedSupportFinset C : Set (Fin n)) :=
  Finset.range_orderEmbOfFin (defectedSupportFinset C) (defectedReducedDim_def C).symm
/-- The minimum element `0` maps under `defectedOrderEmb C` to the defected clow head. -/
theorem defectedOrderEmb_zero {n : ℕ} (C : NonNodupClowSeq n) :
    defectedOrderEmb C ⟨0, by have := two_le_defectedReducedDim C; omega⟩ =
      (C.1.clows[defectClowIdx C]).head := by
  have hm : 0 < defectedReducedDim C := by have := two_le_defectedReducedDim C; omega
  obtain ⟨i, hi⟩ : (C.1.clows[defectClowIdx C]).head ∈ Set.range (defectedOrderEmb C) := by
    rw [range_defectedOrderEmb, Finset.mem_coe, defectedSupportFinset_def]
    exact Finset.mem_insert_self _ _
  have h0_mem : defectedOrderEmb C ⟨0, hm⟩ ∈ defectedSupportFinset C := by
    rw [← Finset.mem_coe, ← range_defectedOrderEmb]; exact Set.mem_range_self _
  refine le_antisymm (hi ▸ (defectedOrderEmb C).monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))) ?_
  rw [defectedSupportFinset_def, Finset.mem_insert, List.mem_toFinset] at h0_mem
  exact h0_mem.elim (fun h ↦ h.symm.le) (fun h ↦ (defectHead_lt_of_mem_defectedTailVerts C h).le)
/-- There exists `k₀ : Fin (defectedReducedDim C)` with `0 < k₀.val` mapping to the repeated
vertex at `defectPosIdx C`. -/
theorem exists_defectVert_preimage {n : ℕ} (C : NonNodupClowSeq n) :
    ∃ k₀ : Fin (defectedReducedDim C), 0 < k₀.val ∧
      defectedOrderEmb C k₀ = (C.1.clows[defectClowIdx C]).verts[defectPosIdx C] := by
  obtain ⟨k₀, hk₀⟩ : (C.1.clows[defectClowIdx C]).verts[defectPosIdx C] ∈
      Set.range (defectedOrderEmb C) := by
    rw [range_defectedOrderEmb, Finset.mem_coe, defectedSupportFinset_def]
    exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (defectVert_mem_defectedTailVerts C))
  have hm : 0 < defectedReducedDim C := by have := two_le_defectedReducedDim C; omega
  have hlt : defectedOrderEmb C ⟨0, hm⟩ < defectedOrderEmb C k₀ := by
    rw [defectedOrderEmb_zero, hk₀]
    exact defectHead_lt_of_mem_defectedTailVerts C (defectVert_mem_defectedTailVerts C)
  exact ⟨k₀, Fin.lt_def.mp ((defectedOrderEmb C).lt_iff_lt.mp hlt), hk₀⟩

private theorem clow_lambdaWord_eq_verts {n : ℕ} : (@Clow.lambdaWord n) = Clow.verts :=
  funext Clow.lambdaWord_def
private theorem cycleDecomp_clows_ne_nil {m : ℕ} (hm : 0 < m) (D : CycleDecomp m) :
    D.1.1.clows ≠ [] := fun hnil ↦ by
  have : D.1.1.totalLen = 0 := by simp [ClowSeq.totalLen_def, hnil]
  have := D.1.2; omega
private theorem cycleDecomp_head_clows_head {m : ℕ} (hm : 0 < m) (D : CycleDecomp m) :
    (D.1.1.clows.head (cycleDecomp_clows_ne_nil hm D)).head = ⟨0, hm⟩ := by
  obtain ⟨_, hlam, _⟩ := head_first_permEquivCycleDecomp hm ((permEquivCycleDecomp m).symm D)
  rw [(permEquivCycleDecomp m).apply_symm_apply D, ClowSeq.lambdaWord_def,
    ← List.cons_head_tail (cycleDecomp_clows_ne_nil hm D), List.map_cons, List.flatten_cons,
    Clow.lambdaWord_def] at hlam
  conv_lhs at hlam =>
    rw [(D.1.1.clows.head (cycleDecomp_clows_ne_nil hm D)).verts_eq_head_cons_tail]
  exact (List.cons.inj hlam).1
private theorem cycleDecomp_lambdaWord_cons {m : ℕ} (hm : 0 < m) (D : CycleDecomp m) :
    D.1.1.lambdaWord =
      ⟨0, hm⟩ :: ((D.1.1.clows.head (cycleDecomp_clows_ne_nil hm D)).verts.tail ++
        (D.1.1.clows.tail.map Clow.verts).flatten) := by
  rw [ClowSeq.lambdaWord_def, clow_lambdaWord_eq_verts]
  conv_lhs => rw [← List.cons_head_tail (cycleDecomp_clows_ne_nil hm D)]
  rw [List.map_cons, List.flatten_cons]
  conv_lhs => rw [(D.1.1.clows.head (cycleDecomp_clows_ne_nil hm D)).verts_eq_head_cons_tail]
  rw [cycleDecomp_head_clows_head hm D, List.cons_append]
private def expandHeadClow {m n : ℕ} (ι : Fin m ↪o Fin n) (hm : 0 < m)
    {h e' : Fin n} {mid : List (Fin n)} (hι0 : ι ⟨0, hm⟩ = h)
    (hmid : ∀ x ∈ mid, h < x) (he' : h < e') (c₀ : Clow m) (hc₀ : c₀.head = ⟨0, hm⟩) :
    Clow n where
  verts := (h :: mid ++ [e']) ++ c₀.verts.tail.map ι
  verts_ne_nil := by simp
  head_lt_tail x hx := by
    simp only [List.cons_append, List.head_cons, List.tail_cons, List.mem_append,
      List.mem_singleton, List.mem_map] at hx ⊢
    rcases hx with (hxm | rfl) | ⟨y, hy, rfl⟩
    · exact hmid x hxm
    · exact he'
    · rw [← hι0]; exact ι.strictMono (hc₀ ▸ c₀.head_lt_tail y hy)
private def expandClowSeq {m n : ℕ} (ι : Fin m ↪o Fin n) (hm : 0 < m)
    (pref : List (Clow n)) {h e' : Fin n} {mid : List (Fin n)}
    (hι0 : ι ⟨0, hm⟩ = h) (hmid : ∀ x ∈ mid, h < x) (he' : h < e')
    (hpref_pw : (pref.map Clow.head).Pairwise (· < ·)) (hpref_lt : ∀ Q ∈ pref, Q.head < h)
    (D : CycleDecomp m) : ClowSeq n where
  clows := pref ++ expandHeadClow ι hm hι0 hmid he'
      (D.1.1.clows.head (cycleDecomp_clows_ne_nil hm D)) (cycleDecomp_head_clows_head hm D) ::
    D.1.1.clows.tail.map (Clow.mapOrderEmb ι)
  heads_strictMono := by
    have hD_pw := D.1.1.heads_strictMono
    rw [← List.cons_head_tail (cycleDecomp_clows_ne_nil hm D), List.map_cons,
      List.pairwise_cons, cycleDecomp_head_clows_head hm D] at hD_pw
    have hrest_pw : ((expandHeadClow ι hm hι0 hmid he'
          (D.1.1.clows.head (cycleDecomp_clows_ne_nil hm D)) (cycleDecomp_head_clows_head hm D) ::
        D.1.1.clows.tail.map (Clow.mapOrderEmb ι)).map Clow.head).Pairwise (· < ·) := by
      rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun y hy ↦ ?_, ?_⟩
      · simp only [List.map_map, Function.comp_def, Clow.head_mapOrderEmb] at hy
        obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hy
        change h < ι Q.head; rw [← hι0]
        exact ι.strictMono (hD_pw.1 Q.head (List.mem_map_of_mem hQ))
      · rw [show (D.1.1.clows.tail.map (Clow.mapOrderEmb ι)).map Clow.head =
            (D.1.1.clows.tail.map Clow.head).map ι by
          simp [List.map_map, Function.comp_def, Clow.head_mapOrderEmb], List.pairwise_map]
        exact hD_pw.2.imp fun hlt ↦ ι.strictMono hlt
    rw [List.map_append, List.pairwise_append]
    refine ⟨hpref_pw, hrest_pw, fun a ha b hb ↦ ?_⟩
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp ha; rw [List.map_cons, List.mem_cons] at hb
    exact hb.elim (fun heq ↦ heq ▸ hpref_lt Q hQ)
      (fun hb' ↦ (hpref_lt Q hQ).trans ((List.pairwise_cons.mp hrest_pw).1 b hb'))
private theorem expandClowSeq_props {m n : ℕ} (ι : Fin m ↪o Fin n) (hm : 0 < m)
    (pref : List (Clow n)) {h e' : Fin n} {mid : List (Fin n)} {k₀ : Fin m}
    (hι0 : ι ⟨0, hm⟩ = h) (hk₀_pos : 0 < k₀.val) (hιk : ι k₀ = e')
    (hmid : ∀ x ∈ mid, h < x) (he' : h < e')
    (hpref_pw : (pref.map Clow.head).Pairwise (· < ·)) (hpref_lt : ∀ Q ∈ pref, Q.head < h)
    (D : CycleDecomp m) :
    let seq := expandClowSeq ι hm pref hι0 hmid he' hpref_pw hpref_lt D
    seq.lambdaWord =
      (pref.map Clow.verts).flatten ++ (h :: mid ++ [e']) ++ D.1.1.lambdaWord.tail.map ι ∧
    ∃ hnn : ¬ seq.lambdaWord.Nodup,
      prefixClows ⟨seq, hnn⟩ = pref ∧ defectBlockPrefix ⟨seq, hnn⟩ = h :: mid ++ [e'] := by
  intro seq; let c₀ := D.1.1.clows.head (cycleDecomp_clows_ne_nil hm D)
  let cDef := expandHeadClow ι hm hι0 hmid he' c₀ (cycleDecomp_head_clows_head hm D)
  let restN := D.1.1.clows.tail.map (Clow.mapOrderEmb ι)
  have htail_map : c₀.verts.tail.map ι ++ (restN.map Clow.verts).flatten =
      D.1.1.lambdaWord.tail.map ι := by
    rw [cycleDecomp_lambdaWord_cons hm D, List.tail_cons, List.map_append, List.map_flatten]
    congr 1; simp [restN, List.map_map, Function.comp_def, Clow.verts_mapOrderEmb]
  have hD_cons : D.1.1.lambdaWord = ⟨0, hm⟩ :: D.1.1.lambdaWord.tail := by
    rw [cycleDecomp_lambdaWord_cons hm D, List.tail_cons]
  have hnd_tail : (D.1.1.lambdaWord.tail.map ι).Nodup := by
    have hnd := D.2; rw [hD_cons, List.nodup_cons] at hnd
    exact (List.nodup_map_iff ι.injective).mpr hnd.2
  have he'_mem : e' ∈ D.1.1.lambdaWord.tail.map ι := by
    have hperm : D.1.1.lambdaWord.Perm (List.finRange m) := by
      simpa using perm_lambdaWord_permEquivCycleDecomp ((permEquivCycleDecomp m).symm D)
    have hk := hperm.mem_iff.mpr (List.mem_finRange k₀); rw [hD_cons, List.mem_cons] at hk
    exact hιk ▸ List.mem_map_of_mem (hk.resolve_left (Fin.ne_of_val_ne hk₀_pos.ne'))
  have hlam : seq.lambdaWord =
      (pref.map Clow.verts).flatten ++ (h :: mid ++ [e']) ++ D.1.1.lambdaWord.tail.map ι := by
    rw [ClowSeq.lambdaWord_def, clow_lambdaWord_eq_verts]
    change ((pref ++ cDef :: restN).map Clow.verts).flatten = _
    rw [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons]
    change (pref.map Clow.verts).flatten ++
      (((h :: mid ++ [e']) ++ c₀.verts.tail.map ι) ++ (restN.map Clow.verts).flatten) = _
    rw [List.append_assoc (h :: mid ++ [e']), htail_map, ← List.append_assoc]
  have hnn : ¬ seq.lambdaWord.Nodup := fun hnd ↦ by
    rw [hlam] at hnd
    have h1 := (List.nodup_append.mp (by simpa [List.append_assoc] using hnd)).2.1
    exact (List.nodup_cons.mp (List.nodup_append.mp (show
      ((h :: mid) ++ e' :: D.1.1.lambdaWord.tail.map ι).Nodup
        by simpa [List.append_assoc] using h1)).2.1).1 he'_mem
  refine ⟨hlam, hnn, ?_⟩
  let seqNN : NonNodupClowSeq n := ⟨seq, hnn⟩
  have hp_lt : pref.length < seq.clows.length := by simp [seq, expandClowSeq]
  have hp_eq : defectClowIdx seqNN = ⟨pref.length, hp_lt⟩ := by
    rw [eq_defectClowIdx_iff]
    refine ⟨fun hnd ↦ ?_, ?_⟩
    · have hsuf_p : ClowSeq.suffixVerts seq.clows pref.length =
          (h :: mid) ++ e' :: D.1.1.lambdaWord.tail.map ι := by
        simp only [suffixVerts_eq_flatten, seq, expandClowSeq, List.drop_left, List.map_cons,
          List.flatten_cons]
        change ((h :: mid ++ [e']) ++ c₀.verts.tail.map ι) ++ (restN.map Clow.verts).flatten = _
        rw [List.append_assoc (h :: mid ++ [e']), htail_map]; simp [List.append_assoc]
      rw [hsuf_p] at hnd; exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 he'_mem
    · rw [show ClowSeq.suffixVerts seq.clows (pref.length + 1) = (restN.map Clow.verts).flatten by
        simp [suffixVerts_eq_flatten, seq, expandClowSeq, restN, List.drop_succ_cons]]
      rw [← htail_map] at hnd_tail; exact (List.nodup_append.mp hnd_tail).2.1
  have hget_p : seq.clows[defectClowIdx seqNN] = cDef := by
    change seq.clows[(defectClowIdx seqNN).val] = cDef; simp [hp_eq, seq, expandClowSeq, cDef, c₀]
  have hj_lt : mid.length + 1 < (seq.clows[defectClowIdx seqNN]).verts.length := by
    rw [hget_p]; simp [cDef, expandHeadClow]
  have hj_eq : defectPosIdx seqNN = ⟨mid.length + 1, hj_lt⟩ := by
    rw [eq_defectPosIdx_iff]
    have hv : (seq.clows[defectClowIdx seqNN]).verts =
        (h :: mid) ++ e' :: c₀.verts.tail.map ι := by rw [hget_p]; simp [cDef, expandHeadClow]
    change (seq.clows[defectClowIdx seqNN]).verts[mid.length + 1]'hj_lt ∈ _ ∧ _
    rw [show (seq.clows[defectClowIdx seqNN]).verts[mid.length + 1]'hj_lt = e' by
        simp only [hv, show mid.length + 1 = (h :: mid).length from rfl,
          List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero],
      show (seq.clows[defectClowIdx seqNN]).verts.drop (mid.length + 1 + 1) =
          c₀.verts.tail.map ι by
        rw [hv, show mid.length + 1 = (h :: mid).length from rfl, List.drop_append]; simp,
      show ClowSeq.suffixVerts seq.clows ((defectClowIdx seqNN).val + 1) =
          (restN.map Clow.verts).flatten by
        simp [suffixVerts_eq_flatten, hp_eq, seq, expandClowSeq, restN, List.drop_succ_cons],
      htail_map]
    exact ⟨he'_mem, hnd_tail⟩
  refine ⟨by rw [prefixClows_eq_take, hp_eq]; exact List.take_left, ?_⟩
  rw [defectBlockPrefix_eq_take, congr_arg Fin.val hj_eq]; dsimp only; rw [hget_p]
  change ((h :: mid ++ [e']) ++ c₀.verts.tail.map ι).take (mid.length + 1 + 1) = _
  rw [← show (h :: mid ++ [e']).length = mid.length + 1 + 1 by simp]; exact List.take_left
private noncomputable def compressDefectedAux {n : ℕ} {supp : Multiset (Fin n)}
    {pref : List (Clow n)} {blk : List (Fin n)} (C₀ C : DefectedFamily n supp pref blk) :
    {D : CycleDecomp (defectedReducedDim ⟨C₀.1.1.1, C₀.1.2⟩) //
      (D.1.1.mapOrderEmb (defectedOrderEmb ⟨C₀.1.1.1, C₀.1.2⟩)).clows =
        ⟨(C.1.1.1.clows[defectClowIdx ⟨C.1.1.1, C.1.2⟩]).head ::
            (C.1.1.1.clows[defectClowIdx ⟨C.1.1.1, C.1.2⟩]).verts.drop
              ((defectPosIdx ⟨C.1.1.1, C.1.2⟩).val + 1), List.cons_ne_nil _ _,
          fun x hx ↦ defectHead_lt_of_mem_defectedTailVerts ⟨C.1.1.1, C.1.2⟩
            (List.mem_append_left _ hx)⟩ ::
          C.1.1.1.clows.drop ((defectClowIdx ⟨C.1.1.1, C.1.2⟩).val + 1)} := by
  let C₀' : NonNodupClowSeq n := ⟨C₀.1.1.1, C₀.1.2⟩
  let C' : NonNodupClowSeq n := ⟨C.1.1.1, C.1.2⟩
  let m := defectedReducedDim C₀'; let ι := defectedOrderEmb C₀'
  let p := defectClowIdx C'; let j := defectPosIdx C'; let Cp := C'.1.clows[p]
  let c₀' : Clow n := ⟨Cp.head :: Cp.verts.drop (j.val + 1), List.cons_ne_nil _ _,
    fun x hx ↦ defectHead_lt_of_mem_defectedTailVerts C' (List.mem_append_left _ hx)⟩
  let seq' : ClowSeq n := ⟨c₀' :: C'.1.clows.drop (p.val + 1), by
    have hdrop : C'.1.clows.drop p.val = Cp :: C'.1.clows.drop (p.val + 1) := by
      change C'.1.clows.drop p.val = C'.1.clows[p.val] :: C'.1.clows.drop (p.val + 1)
      exact List.drop_eq_getElem_cons p.isLt
    have hpw : ((C'.1.clows.drop p.val).map Clow.head).Pairwise (· < ·) := by
      rw [List.map_drop]; exact C'.1.heads_strictMono.drop
    rw [hdrop, List.map_cons] at hpw; simpa [c₀', Clow.head_def] using hpw⟩
  have hlam_seq' : seq'.lambdaWord = Cp.head :: defectedTailVerts C' := by
    rw [ClowSeq.lambdaWord_def, clow_lambdaWord_eq_verts, defectedTailVerts_def,
      suffixVerts_eq_flatten]; rfl
  have hex := (ClowSeq.exists_mapOrderEmb_eq_iff ι seq').mpr fun x hx ↦ by
    rw [hlam_seq', List.mem_cons] at hx
    rcases hx with rfl | hxt
    · exact ⟨⟨0, by have := two_le_defectedReducedDim C₀'; omega⟩,
        by rw [defectedOrderEmb_zero, ← defectHead_eq_of_family C C₀]⟩
    · rw [range_defectedOrderEmb, Finset.mem_coe, defectedSupportFinset_def]
      exact Finset.mem_insert_of_mem
        (List.mem_toFinset.mpr ((defectedTailVerts_perm_of_family C C₀).subset hxt))
  let D : ClowSeq m := hex.choose; have hD_map : D.mapOrderEmb ι = seq' := hex.choose_spec
  have hnd_D : D.lambdaWord.Nodup := (D.nodup_lambdaWord_mapOrderEmb ι).mp (hD_map.symm ▸ by
    rw [hlam_seq', List.nodup_cons]
    exact ⟨fun hm ↦ lt_irrefl _ (defectHead_lt_of_mem_defectedTailVerts C' hm),
      nodup_defectedTailVerts C'⟩)
  have hlen_D : D.totalLen = m := by
    have h1 : D.totalLen = seq'.lambdaWord.length := by
      rw [← D.totalLen_mapOrderEmb ι, hD_map, ← seq'.length_lambdaWord]
    have h2 : (defectedTailVerts C').length = m - 1 :=
      (defectedTailVerts_perm_of_family C C₀).length_eq.trans (length_defectedTailVerts C₀')
    have := two_le_defectedReducedDim C₀'; rw [h1, hlam_seq', List.length_cons, h2]; omega
  exact ⟨⟨⟨D, hlen_D⟩, hnd_D⟩, congr_arg ClowSeq.clows hD_map⟩
private noncomputable def expandDefected {n : ℕ} {supp : Multiset (Fin n)}
    {pref : List (Clow n)} {blk : List (Fin n)} (C₀ : DefectedFamily n supp pref blk)
    (D : CycleDecomp (defectedReducedDim ⟨C₀.1.1.1, C₀.1.2⟩)) :
    DefectedFamily n supp pref blk :=
  let C₀' : NonNodupClowSeq n := ⟨C₀.1.1.1, C₀.1.2⟩
  let m := defectedReducedDim C₀'; let ι := defectedOrderEmb C₀'
  let hm : 0 < m := by have := two_le_defectedReducedDim C₀'; omega
  let hblk_dec := defectBlockPrefix_decomp C₀'; let hk₀ := exists_defectVert_preimage C₀'
  have hpf : (pref.map Clow.head).Pairwise (· < ·) ∧
      ∀ Q ∈ pref, Q.head < (C₀'.1.clows[defectClowIdx C₀']).head := ⟨by
      have hp := C₀'.1.heads_strictMono.take (i := (defectClowIdx C₀').val)
      rw [← List.map_take, ← prefixClows_eq_take, C₀.2.2.1] at hp; exact hp,
    fun Q hQ ↦ by
      have hpw := C₀'.1.heads_strictMono; have hcl := clows_eq_prefix_cons_drop C₀'
      rw [C₀.2.2.1] at hcl; rw [hcl, List.map_append, List.map_cons, List.pairwise_append] at hpw
      exact hpw.2.2 Q.head (List.mem_map_of_mem hQ) _ List.mem_cons_self⟩
  let seq := expandClowSeq ι hm pref (defectedOrderEmb_zero C₀')
    hblk_dec.choose_spec.2.1 hblk_dec.choose_spec.2.2 hpf.1 hpf.2 D
  have hprops := expandClowSeq_props ι hm pref (defectedOrderEmb_zero C₀')
    hk₀.choose_spec.1 hk₀.choose_spec.2 hblk_dec.choose_spec.2.1 hblk_dec.choose_spec.2.2
    hpf.1 hpf.2 D
  have htail_perm : (D.1.1.lambdaWord.tail.map ι).Perm (defectedTailVerts C₀') := by
    have hD_cons : D.1.1.lambdaWord = ⟨0, hm⟩ :: D.1.1.lambdaWord.tail := by
      rw [cycleDecomp_lambdaWord_cons hm D, List.tail_cons]
    have hnd := D.2; rw [hD_cons, List.nodup_cons] at hnd
    refine (List.perm_ext_iff_of_nodup ((List.nodup_map_iff ι.injective).mpr hnd.2)
      (nodup_defectedTailVerts C₀')).mpr fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have hmem_s : ι y ∈ defectedSupportFinset C₀' := by
        rw [← Finset.mem_coe, ← range_defectedOrderEmb]; exact Set.mem_range_self y
      rw [defectedSupportFinset_def, Finset.mem_insert, List.mem_toFinset] at hmem_s
      exact hmem_s.resolve_left fun heq ↦
        hnd.1 ((ι.injective (heq.trans (defectedOrderEmb_zero C₀').symm)) ▸ hy)
    · obtain ⟨y, rfl⟩ : x ∈ Set.range ι := by
        rw [range_defectedOrderEmb, Finset.mem_coe, defectedSupportFinset_def]
        exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx)
      have hperm : D.1.1.lambdaWord.Perm (List.finRange m) := by
        simpa using perm_lambdaWord_permEquivCycleDecomp ((permEquivCycleDecomp m).symm D)
      have hy_lam := hperm.mem_iff.mpr (List.mem_finRange y); rw [hD_cons, List.mem_cons] at hy_lam
      refine List.mem_map_of_mem (hy_lam.resolve_left fun heq ↦ ?_)
      have hlt := defectHead_lt_of_mem_defectedTailVerts C₀' hx
      rw [heq, defectedOrderEmb_zero C₀'] at hlt; exact lt_irrefl _ hlt
  have hseq_perm : seq.lambdaWord.Perm C₀'.1.lambdaWord := by
    have hC₀_lam := lambdaWord_eq_pref_append_blk_append_tail C₀'
    rw [C₀.2.2.1, hblk_dec.choose_spec.1] at hC₀_lam; rw [hprops.1, hC₀_lam]
    exact List.Perm.append_left _ htail_perm
  have hseq_len : seq.totalLen = n := by
    rw [← seq.length_lambdaWord, hseq_perm.length_eq, C₀'.1.length_lambdaWord, C₀.1.1.2]
  ⟨⟨⟨seq, hseq_len⟩, hprops.2.choose⟩, (Multiset.coe_eq_coe.mpr hseq_perm).trans C₀.2.1,
    hprops.2.choose_spec.1,
    hprops.2.choose_spec.2.trans (hblk_dec.choose_spec.1.symm.trans C₀.2.2.2)⟩
private theorem expandDefected_clows_eq {n : ℕ} {supp : Multiset (Fin n)}
    {pref : List (Clow n)} {blk : List (Fin n)} (C₀ : DefectedFamily n supp pref blk)
    (D : CycleDecomp (defectedReducedDim ⟨C₀.1.1.1, C₀.1.2⟩)) :
    let C₀' : NonNodupClowSeq n := ⟨C₀.1.1.1, C₀.1.2⟩
    let hm : 0 < defectedReducedDim C₀' := by have := two_le_defectedReducedDim C₀'; omega
    let ι := defectedOrderEmb C₀'
    let c₀ := D.1.1.clows.head (cycleDecomp_clows_ne_nil hm D)
    ∃ cDef : Clow n, cDef.verts = blk ++ c₀.verts.tail.map ι ∧
      (expandDefected C₀ D).1.1.1.clows =
        pref ++ cDef :: D.1.1.clows.tail.map (Clow.mapOrderEmb ι) := by
  let C₀' : NonNodupClowSeq n := ⟨C₀.1.1.1, C₀.1.2⟩
  let hm : 0 < defectedReducedDim C₀' := by have := two_le_defectedReducedDim C₀'; omega
  let hblk_dec := defectBlockPrefix_decomp C₀'
  exact ⟨expandHeadClow (defectedOrderEmb C₀') hm (defectedOrderEmb_zero C₀')
      hblk_dec.choose_spec.2.1 hblk_dec.choose_spec.2.2
      (D.1.1.clows.head (cycleDecomp_clows_ne_nil hm D)) (cycleDecomp_head_clows_head hm D),
    congrArg (· ++ _) (hblk_dec.choose_spec.1.symm.trans C₀.2.2.2), rfl⟩

/-- Support-compression bijection from any nonempty `DefectedFamily n supp pref blk` (witnessed
by `C₀`) onto canonical cycle decompositions `CycleDecomp (defectedReducedDim C₀)`. -/
noncomputable def defectedFamilyEquivCycleDecomp {n : ℕ} {supp : Multiset (Fin n)}
    {pref : List (Clow n)} {blk : List (Fin n)} (C₀ : DefectedFamily n supp pref blk) :
    DefectedFamily n supp pref blk ≃ CycleDecomp (defectedReducedDim ⟨C₀.1.1.1, C₀.1.2⟩) where
  toFun C := (compressDefectedAux C₀ C).1
  invFun := expandDefected C₀
  left_inv C := by
    let C₀' : NonNodupClowSeq n := ⟨C₀.1.1.1, C₀.1.2⟩
    let C' : NonNodupClowSeq n := ⟨C.1.1.1, C.1.2⟩
    let ι := defectedOrderEmb C₀'; let D := (compressDefectedAux C₀ C).1
    have hm : 0 < defectedReducedDim C₀' := by have := two_le_defectedReducedDim C₀'; omega
    let c₀ := D.1.1.clows.head (cycleDecomp_clows_ne_nil hm D)
    obtain ⟨cDef, hcDef_verts, hexp_clows⟩ := expandDefected_clows_eq C₀ D
    have hcomp_map := (compressDefectedAux C₀ C).2
    rw [ClowSeq.clows_mapOrderEmb, ← List.cons_head_tail (cycleDecomp_clows_ne_nil hm D),
      List.map_cons] at hcomp_map
    obtain ⟨hc₀_map, hrest_map⟩ := List.cons.inj hcomp_map
    have hc₀_tl : c₀.verts.tail.map ι =
        (C'.1.clows[defectClowIdx C']).verts.drop ((defectPosIdx C').val + 1) := by
      simpa [Clow.verts_mapOrderEmb, List.map_tail] using
        congr_arg (fun c : Clow n ↦ c.verts.tail) hc₀_map
    have hcDef_eq : cDef = C'.1.clows[defectClowIdx C'] := by
      ext1; exact hcDef_verts.trans ((congrArg₂ (· ++ ·) C.2.2.2.symm hc₀_tl).trans
        (by rw [defectBlockPrefix_eq_take, List.take_append_drop]))
    ext1; ext1; ext1; ext1
    exact hexp_clows.trans ((congrArg₂ (· ++ ·) C.2.2.1.symm (congrArg₂ List.cons hcDef_eq
      hrest_map)).trans (clows_eq_prefix_cons_drop C').symm)
  right_inv D := by
    let C₀' : NonNodupClowSeq n := ⟨C₀.1.1.1, C₀.1.2⟩; let ι := defectedOrderEmb C₀'
    have hm : 0 < defectedReducedDim C₀' := by have := two_le_defectedReducedDim C₀'; omega
    let c₀ := D.1.1.clows.head (cycleDecomp_clows_ne_nil hm D)
    obtain ⟨cDef, hcDef_verts, hexp_clows⟩ := expandDefected_clows_eq C₀ D
    let E := expandDefected C₀ D; let E' : NonNodupClowSeq n := ⟨E.1.1.1, E.1.2⟩
    have hp_val : (defectClowIdx E').val = pref.length := by rw [← length_prefixClows E', E.2.2.1]
    have hj_val : (defectPosIdx E').val + 1 = blk.length := by
      rw [← length_defectBlockPrefix E', E.2.2.2]
    have hget_p : E'.1.clows[defectClowIdx E'] = cDef := by
      change E.1.1.1.clows[(defectClowIdx E').val] = cDef; simp [hp_val, E, hexp_clows]
    have hdrop_c : E.1.1.1.clows.drop ((defectClowIdx E').val + 1) =
        D.1.1.clows.tail.map (Clow.mapOrderEmb ι) := by
      rw [hp_val]; change (expandDefected C₀ D).1.1.1.clows.drop (pref.length + 1) = _
      rw [hexp_clows, List.drop_append, List.drop_eq_nil_of_le (Nat.le_succ _), List.nil_append]
      simp [ι]; rfl
    have hmap_eq : (compressDefectedAux C₀ E).1.1.1.mapOrderEmb ι = D.1.1.mapOrderEmb ι := by
      ext1; rw [(compressDefectedAux C₀ E).2, ClowSeq.clows_mapOrderEmb,
        ← List.cons_head_tail (cycleDecomp_clows_ne_nil hm D), List.map_cons, hdrop_c]
      congr 1; ext1
      change (E.1.1.1.clows[defectClowIdx E']).head ::
        (E.1.1.1.clows[defectClowIdx E']).verts.drop ((defectPosIdx E').val + 1) =
        (c₀.mapOrderEmb ι).verts
      rw [hj_val, hget_p, hcDef_verts, List.drop_left, ← hget_p, defectHead_eq_of_family E C₀,
        ← defectedOrderEmb_zero C₀', ← cycleDecomp_head_clows_head hm D, Clow.verts_mapOrderEmb]
      conv_rhs => rw [c₀.verts_eq_head_cons_tail, List.map_cons]
    exact Subtype.ext (Subtype.ext (ClowSeq.mapOrderEmb_injective ι hmap_eq))

/-! ### Exact weight factorization theorems for defected families -/

private theorem sign_expandDefected {n : ℕ} {supp : Multiset (Fin n)} {pref : List (Clow n)}
    {blk : List (Fin n)} (C₀ : DefectedFamily n supp pref blk)
    (D : CycleDecomp (defectedReducedDim ⟨C₀.1.1.1, C₀.1.2⟩)) :
    (expandDefected C₀ D).1.1.1.sign =
      ((-1 : ℤˣ) ^ (n - (defectedReducedDim ⟨C₀.1.1.1, C₀.1.2⟩) - pref.length)) * D.1.1.sign := by
  let C₀' : NonNodupClowSeq n := ⟨C₀.1.1.1, C₀.1.2⟩; let m := defectedReducedDim C₀'
  have hm : 0 < m := by have := two_le_defectedReducedDim C₀'; omega
  obtain ⟨_, _, hexp_clows⟩ := expandDefected_clows_eq C₀ D
  have hlen_D : D.1.1.clows.tail.length + 1 = D.1.1.clows.length := by
    have := List.length_tail (l := D.1.1.clows)
    have := List.length_pos_of_ne_nil (cycleDecomp_clows_ne_nil hm D); omega
  have hnum_E : (expandDefected C₀ D).1.1.1.numClows = pref.length + D.1.1.numClows := by
    rw [ClowSeq.numClows_def, ClowSeq.numClows_def, hexp_clows, List.length_append,
      List.length_cons, List.length_map, hlen_D]
  have hle_D : D.1.1.numClows ≤ m := D.1.1.numClows_le_totalLen.trans_eq D.1.2
  have hle_pm : pref.length + m ≤ n := by
    have hlen_all := congr_arg List.length (lambdaWord_eq_pref_append_blk_append_tail C₀')
    rw [C₀'.1.length_lambdaWord, C₀.1.1.2, C₀.2.2.1, List.length_append, List.length_append,
      length_defectedTailVerts C₀', length_defectBlockPrefix C₀'] at hlen_all
    have hpref_le : ∀ l : List (Clow n), l.length ≤ (l.map Clow.verts).flatten.length := fun l ↦ by
      induction l with
      | nil => exact le_rfl
      | cons c cs ih =>
        simp only [List.length_cons, List.map_cons, List.flatten_cons, List.length_append]
        have := c.len_pos; rw [Clow.len_def] at this; omega
    have := hpref_le pref; have := defectPosIdx_pos C₀'; have := two_le_defectedReducedDim C₀'
    omega
  rw [ClowSeq.sign_def, ClowSeq.sign_def, (expandDefected C₀ D).1.1.2, hnum_E, D.1.2,
    show n - (pref.length + D.1.1.numClows) = (n - m - pref.length) + (m - D.1.1.numClows) by
      omega, pow_add]
private theorem biwordProd_replaceColZero_of_ne_zero {A : Type*} [Semiring A] {m : ℕ}
    (k₀ : Fin m) (N : Matrix (Fin m) (Fin m) A) :
    ∀ (u v : List (Fin m)), (∀ x ∈ u, x.val ≠ 0) →
      biwordProd (replaceColZero k₀ N) u v = biwordProd N u v
  | [], _, _ | _ :: _, [], _ => by simp
  | a :: u, b :: v, hu => by
      simp only [biwordProd_cons, replaceColZero_apply_of_ne_zero _ _ (hu a List.mem_cons_self)]
      exact congrArg (N a b * ·)
        (biwordProd_replaceColZero_of_ne_zero k₀ N u v fun z hz ↦ hu z (List.mem_cons_of_mem a hz))
private theorem biwordProd_mapOrderEmb {A : Type*} [Semiring A] {m n : ℕ} (ι : Fin m ↪o Fin n)
    (M : Matrix (Fin n) (Fin n) A) :
    ∀ (u v : List (Fin m)), biwordProd M (u.map ι) (v.map ι) = biwordProd (M.submatrix ι ι) u v
  | [], _ | _ :: _, [] => by simp
  | a :: u, b :: v => by
      simp only [List.map_cons, biwordProd_cons, Matrix.submatrix_apply]
      exact congrArg (M (ι a) (ι b) * ·) (biwordProd_mapOrderEmb ι M u v)
private theorem clowWeight_expandDefected_head {A : Type*} [Semiring A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) {m : ℕ} (ι : Fin m ↪o Fin n) (hm : 0 < m)
    {k₀ : Fin m} {h e' : Fin n} {mid : List (Fin n)} (hι0 : ι ⟨0, hm⟩ = h) (hιk : ι k₀ = e')
    {c₀ : Clow m} (hc₀ : c₀.head = ⟨0, hm⟩) (cDef : Clow n)
    (hcDef : cDef.verts = (h :: mid ++ [e']) ++ c₀.verts.tail.map ι) :
    clowWeight M cDef = biwordProd M (h :: mid) (mid ++ [e']) *
      clowWeight (replaceColZero k₀ (M.submatrix ι ι)) c₀ := by
  have hlam : cDef.lambdaWord = (h :: mid) ++ (e' :: c₀.verts.tail.map ι) := by
    rw [Clow.lambdaWord_def, hcDef]; simp
  have hmu : cDef.muWord = (mid ++ [e']) ++ (c₀.verts.tail.map ι ++ [h]) := by
    rw [Clow.muWord_def, Clow.head_def]; simp [hcDef, List.append_assoc]
  rw [clowWeight_eq_biwordProd, hlam, hmu, biwordProd_append M (by simp)]; congr 1
  have hc₀_v : c₀.verts = ⟨0, hm⟩ :: c₀.verts.tail := hc₀ ▸ c₀.verts_eq_head_cons_tail
  rw [clowWeight_eq_biwordProd, Clow.lambdaWord_def, Clow.muWord_def, hc₀, hc₀_v]
  rcases htl : c₀.verts.tail with _ | ⟨y, ys⟩
  · simp [biwordProd_cons, replaceColZero_apply_of_val_eq_zero, Matrix.submatrix_apply, hι0, hιk]
  · simp only [List.tail_cons, List.map_cons, List.cons_append, biwordProd_cons,
      replaceColZero_apply_of_val_eq_zero k₀ (M.submatrix ι ι) (c := ⟨0, hm⟩) rfl,
      Matrix.submatrix_apply, hιk]
    congr 1
    rw [← show (ys ++ [(⟨0, hm⟩ : Fin m)]).map ι = ys.map ι ++ [h] by simp [hι0],
      ← List.map_cons, biwordProd_mapOrderEmb]
    exact (biwordProd_replaceColZero_of_ne_zero k₀ (M.submatrix ι ι) (y :: ys) (ys ++ [⟨0, hm⟩])
      fun x hx ↦ (Fin.lt_def.mp (by
        have hlt : ⟨0, hm⟩ < x := hc₀ ▸ c₀.head_lt_tail x (htl.symm ▸ hx)
        exact hlt)).ne').symm
private theorem clowWeight_replaceColZero_of_pos_head {A : Type*} [Semiring A] {m : ℕ}
    (k₀ : Fin m) (N : Matrix (Fin m) (Fin m) A) {c : Clow m} (hc : 0 < c.head.val) :
    clowWeight (replaceColZero k₀ N) c = clowWeight N c := by
  rw [clowWeight_eq_biwordProd, clowWeight_eq_biwordProd]
  exact biwordProd_replaceColZero_of_ne_zero k₀ N c.lambdaWord c.muWord fun x hx ↦ by
    have := Fin.le_def.mp (c.head_le_of_mem x hx); omega
private theorem cycleDecomp_tail_head_pos {m : ℕ} (hm : 0 < m) (D : CycleDecomp m)
    {Q : Clow m} (hQ : Q ∈ D.1.1.clows.tail) : 0 < Q.head.val := by
  have hpw := D.1.1.heads_strictMono
  rw [← List.cons_head_tail (cycleDecomp_clows_ne_nil hm D), List.map_cons, List.pairwise_cons,
    cycleDecomp_head_clows_head hm D] at hpw
  exact Fin.lt_def.mp (hpw.1 Q.head (List.mem_map_of_mem hQ))
private theorem clowSeqWeight_expandDefected {A : Type*} [Semiring A] {n : ℕ}
    {supp : Multiset (Fin n)} {pref : List (Clow n)} {blk : List (Fin n)}
    (C₀ : DefectedFamily n supp pref blk) (M : Matrix (Fin n) (Fin n) A) :
    let C₀' : NonNodupClowSeq n := ⟨C₀.1.1.1, C₀.1.2⟩
    let m := defectedReducedDim C₀'; let ι := defectedOrderEmb C₀'
    ∃ (k₀ : Fin m) (L : A), 0 < k₀.val ∧ ∀ D : CycleDecomp m,
      clowSeqWeight M (expandDefected C₀ D).1.1.1 =
        L * clowSeqWeight (replaceColZero k₀ (M.submatrix ι ι)) D.1.1 := by
  let C₀' : NonNodupClowSeq n := ⟨C₀.1.1.1, C₀.1.2⟩
  let m := defectedReducedDim C₀'; let ι := defectedOrderEmb C₀'
  have hm : 0 < m := by have := two_le_defectedReducedDim C₀'; omega
  obtain ⟨k₀, hk₀_pos, hk₀_eq⟩ := exists_defectVert_preimage C₀'
  obtain ⟨mid, hblk_dec, _, _⟩ := defectBlockPrefix_decomp C₀'
  refine ⟨k₀, (pref.map (clowWeight M)).prod * biwordProd M
      ((C₀'.1.clows[defectClowIdx C₀']).head :: mid)
      (mid ++ [(C₀'.1.clows[defectClowIdx C₀']).verts[defectPosIdx C₀']]), hk₀_pos, fun D ↦ ?_⟩
  obtain ⟨cDef, hcDef_verts, hexp_clows⟩ := expandDefected_clows_eq C₀ D
  have hrest_wt : (D.1.1.clows.tail.map (Clow.mapOrderEmb ι)).map (clowWeight M) =
      D.1.1.clows.tail.map (clowWeight (replaceColZero k₀ (M.submatrix ι ι))) := by
    rw [List.map_map]; exact List.map_congr_left fun Q hQ ↦ by
      rw [Function.comp_apply, clowWeight_mapOrderEmb,
        clowWeight_replaceColZero_of_pos_head k₀ _ (cycleDecomp_tail_head_pos hm D hQ)]
  rw [clowSeqWeight_eq_listProd_clowWeight, clowSeqWeight_eq_listProd_clowWeight, hexp_clows]
  conv_rhs => rw [← List.cons_head_tail (cycleDecomp_clows_ne_nil hm D)]
  rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons, List.map_cons,
    List.prod_cons, hrest_wt, clowWeight_expandDefected_head M ι hm (defectedOrderEmb_zero C₀')
      hk₀_eq (cycleDecomp_head_clows_head hm D) cDef
      (hcDef_verts.trans (congrArg (· ++ _) (C₀.2.2.2.symm.trans hblk_dec)))]
  simp only [mul_assoc]; rfl

/-- Unified signed multiparameter $\mathbf{q}$-weight factorization for any nonempty defected
clow family over any field `𝕜`, `𝕜`-algebra `A`, nonzero `q`, and arbitrary matrix `M`. -/
theorem sum_defectedFamily_bqWeight_eq_mul_mdetBiparam {𝕜 A : Type*} [Field 𝕜] [Ring A]
    [Algebra 𝕜 A] {n : ℕ} {supp : Multiset (Fin n)} {pref : List (Clow n)} {blk : List (Fin n)}
    (C₀ : DefectedFamily n supp pref blk) {q : StrictPair n → 𝕜} (hq : NonzeroParam q)
    (M : Matrix (Fin n) (Fin n) A) :
    ∃ (m : ℕ) (ι : Fin m ↪o Fin n) (k₀ : Fin m) (L : A), 0 < k₀.val ∧
      (∑ C : DefectedFamily n supp pref blk,
        (C.1.1.1.sign : ℤ) • clowSeqBqWeight q M C.1.1.1) =
        L * mdetBiparam (replaceColZeroParam k₀ (pullbackParam ι q)) (pullbackParam ι q)
          (replaceColZero k₀ (M.submatrix ι ι)) := by
  let C₀' : NonNodupClowSeq n := ⟨C₀.1.1.1, C₀.1.2⟩
  let m := defectedReducedDim C₀'; let ι := defectedOrderEmb C₀'; let q' := pullbackParam ι q
  have hm : 0 < m := by have := two_le_defectedReducedDim C₀'; omega
  obtain ⟨k₀, hk₀_pos, hk₀_eq⟩ := exists_defectVert_preimage C₀'
  obtain ⟨mid, hblk_dec, _, _⟩ := defectBlockPrefix_decomp C₀'
  let h := (C₀'.1.clows[defectClowIdx C₀']).head
  let e' := (C₀'.1.clows[defectClowIdx C₀']).verts[defectPosIdx C₀']
  let L₀ : A := (pref.map (clowBqWeight q M)).prod *
    (((mid ++ [e']).map fun x ↦ if hx : h < x then (q ⟨(h, x), hx⟩)⁻¹ else 1).prod •
      biwordProd M (h :: mid) (mid ++ [e']))
  refine ⟨m, ι, k₀, (((-1 : ℤˣ) ^ (n - m - pref.length) : ℤˣ) : ℤ) • L₀, hk₀_pos, ?_⟩
  rw [← (defectedFamilyEquivCycleDecomp C₀).symm.sum_comp, mdetBiparam_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  have hwt : clowSeqBqWeight q M (expandDefected C₀ D).1.1.1 =
      L₀ * clowSeqBiparamWeight (replaceColZeroParam k₀ q') q'
        (replaceColZero k₀ (M.submatrix ι ι)) D.1.1 := by
    rw [clowSeqBiparamWeight_replaceColZeroParam_cycleDecomp]
    let c₀ := D.1.1.clows.head (cycleDecomp_clows_ne_nil hm D)
    have hc₀_hd : c₀.head = ⟨0, hm⟩ := cycleDecomp_head_clows_head hm D
    obtain ⟨cDef, hcDef_verts, hexp_clows⟩ := expandDefected_clows_eq C₀ D
    have hrest_wt : (D.1.1.clows.tail.map (Clow.mapOrderEmb ι)).map (clowBqWeight q M) =
        D.1.1.clows.tail.map (clowBqWeight q' (replaceColZero k₀ (M.submatrix ι ι))) := by
      rw [List.map_map]; exact List.map_congr_left fun Q hQ ↦ by
        rw [Function.comp_apply, clowBqWeight_mapOrderEmb, clowBqWeight_eq_smul_clowWeight,
          clowBqWeight_eq_smul_clowWeight,
          clowWeight_replaceColZero_of_pos_head k₀ _ (cycleDecomp_tail_head_pos hm D hQ)]
    have hcDef_v : cDef.verts = (h :: mid ++ [e']) ++ c₀.verts.tail.map ι :=
      hcDef_verts.trans (congrArg (· ++ _) (C₀.2.2.2.symm.trans hblk_dec))
    have hι0 : ι ⟨0, hm⟩ = h := defectedOrderEmb_zero C₀'
    have hhead_wt : clowBqWeight q M cDef =
        (((mid ++ [e']).map fun x ↦ if hx : h < x then (q ⟨(h, x), hx⟩)⁻¹ else 1).prod •
            biwordProd M (h :: mid) (mid ++ [e'])) *
          clowBqWeight q' (replaceColZero k₀ (M.submatrix ι ι)) c₀ := by
      rw [clowBqWeight_eq_prod_tail hq M cDef,
        clowBqWeight_eq_prod_tail (hq.pullbackParam ι) _ c₀,
        show cDef.head = h by rw [Clow.head_def]; simp [hcDef_v],
        show cDef.verts.tail = (mid ++ [e']) ++ c₀.verts.tail.map ι by simp [hcDef_v],
        List.map_append, List.prod_append,
        clowWeight_expandDefected_head M ι hm hι0 hk₀_eq hc₀_hd cDef hcDef_v,
        show ((c₀.verts.tail.map ι).map fun x ↦
              if hx : h < x then (q ⟨(h, x), hx⟩)⁻¹ else 1).prod =
            (c₀.verts.tail.map fun x ↦
              if hx : c₀.head < x then (q' ⟨(c₀.head, x), hx⟩)⁻¹ else 1).prod by
          rw [List.map_map]; exact congrArg List.prod (List.map_congr_left fun x _ ↦ by
            simp only [Function.comp_apply, hc₀_hd, ← hι0, ι.lt_iff_lt, q', pullbackParam_apply]),
        smul_mul_smul_comm]
    rw [clowSeqBqWeight_eq_listProd_clowBqWeight hq,
      clowSeqBqWeight_eq_listProd_clowBqWeight (hq.pullbackParam ι), hexp_clows]
    conv_rhs => rw [← List.cons_head_tail (cycleDecomp_clows_ne_nil hm D)]
    rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons, List.map_cons,
      List.prod_cons, hrest_wt, hhead_wt]; simp only [L₀, q', c₀, mul_assoc]
  change ((expandDefected C₀ D).1.1.1.sign : ℤ) •
      clowSeqBqWeight q M (expandDefected C₀ D).1.1.1 = _
  rw [sign_expandDefected C₀ D, hwt, Units.val_mul, mul_zsmul, smul_mul_assoc, mul_smul_comm]
/-- Unified signed weight factorization for any nonempty defected clow family over an arbitrary
ring `A` and any matrix `M`. -/
theorem sum_defectedFamily_weight_eq_mul_mdet {A : Type*} [Ring A] {n : ℕ}
    {supp : Multiset (Fin n)} {pref : List (Clow n)} {blk : List (Fin n)}
    (C₀ : DefectedFamily n supp pref blk) (M : Matrix (Fin n) (Fin n) A) :
    ∃ (m : ℕ) (ι : Fin m ↪o Fin n) (k₀ : Fin m) (L : A), 0 < k₀.val ∧
      (∑ C : DefectedFamily n supp pref blk,
        (C.1.1.1.sign : ℤ) • clowSeqWeight M C.1.1.1) =
        L * mdet (replaceColZero k₀ (M.submatrix ι ι)) := by
  let C₀' : NonNodupClowSeq n := ⟨C₀.1.1.1, C₀.1.2⟩; let m := defectedReducedDim C₀'
  obtain ⟨k₀, L₀, hk₀_pos, hwt⟩ := clowSeqWeight_expandDefected C₀ M
  refine ⟨m, defectedOrderEmb C₀', k₀, (((-1 : ℤˣ) ^ (n - m - pref.length) : ℤˣ) : ℤ) • L₀,
    hk₀_pos, ?_⟩
  rw [← (defectedFamilyEquivCycleDecomp C₀).symm.sum_comp, mdet_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  change ((expandDefected C₀ D).1.1.1.sign : ℤ) • clowSeqWeight M (expandDefected C₀ D).1.1.1 = _
  rw [sign_expandDefected C₀ D, hwt D, Units.val_mul, mul_zsmul, smul_mul_assoc, mul_smul_comm]
/-- Unified unsigned (permanent) weight factorization for any nonempty defected clow family over
an arbitrary semiring `A` and any matrix `M`. -/
theorem sum_defectedFamily_weight_eq_mul_mper {A : Type*} [Semiring A] {n : ℕ}
    {supp : Multiset (Fin n)} {pref : List (Clow n)} {blk : List (Fin n)}
    (C₀ : DefectedFamily n supp pref blk) (M : Matrix (Fin n) (Fin n) A) :
    ∃ (m : ℕ) (ι : Fin m ↪o Fin n) (k₀ : Fin m) (L : A), 0 < k₀.val ∧
      (∑ C : DefectedFamily n supp pref blk, clowSeqWeight M C.1.1.1) =
        L * mper (replaceColZero k₀ (M.submatrix ι ι)) := by
  let C₀' : NonNodupClowSeq n := ⟨C₀.1.1.1, C₀.1.2⟩
  obtain ⟨k₀, L₀, hk₀_pos, hwt⟩ := clowSeqWeight_expandDefected C₀ M
  refine ⟨defectedReducedDim C₀', defectedOrderEmb C₀', k₀, L₀, hk₀_pos, ?_⟩
  rw [← (defectedFamilyEquivCycleDecomp C₀).symm.sum_comp, mper_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun D _ ↦ hwt D

end Papers.arxiv_2607_13186
