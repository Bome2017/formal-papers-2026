module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Hainzl, Riccardo Panza, "A simple
   derivation of the zero-temperature BCS functional from the reduced BCS Hamiltonian",
   arXiv:2609.04060 (v1), https://arxiv.org/abs/2609.04060. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04060.Defs
public import PaperLib.Analysis.InnerProductSpace.Pseudofermion.Basic

/-!
# Canonical Anticommutation Relations, Pair Operators, and Commutator Bounds

Formalization of the fermionic canonical anticommutation relations (CAR), Cooper-pair operator
algebra, and operator commutator bounds on `FockSpace` for the reduced BCS Hamiltonian under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_04060.annihilate_fockBasisVec`,
  `Papers.arxiv_2609_04060.create_fockBasisVec`,
  `Papers.arxiv_2609_04060.annihilate_fockVacuum`: explicit occupation-number basis actions of
  the fermionic annihilation and creation operators.
* `Papers.arxiv_2609_04060.annihilate_anticomm`,
  `Papers.arxiv_2609_04060.create_anticomm`,
  `Papers.arxiv_2609_04060.annihilate_create_anticomm_self`,
  `Papers.arxiv_2609_04060.annihilate_create_anticomm_ne`,
  `Papers.arxiv_2609_04060.annihilate_isFermionCAR`: full CAR algebra and membership in
  `ContinuousLinearMap.IsFermionCAR`.
* `Papers.arxiv_2609_04060.numOp_fockBasisVec`,
  `Papers.arxiv_2609_04060.norm_one_sub_pair_numOp_le`,
  `Papers.arxiv_2609_04060.pairAnnihilate_comm`,
  `Papers.arxiv_2609_04060.pairCreate_comm`,
  `Papers.arxiv_2609_04060.pairAnnihilate_pairCreate_comm_ne`,
  `Papers.arxiv_2609_04060.pairAnnihilate_pairCreate_comm_self`: number-operator spectral bounds
  and Cooper-pair commutation relations.
* `Papers.arxiv_2609_04060.pairFieldRe`, `Papers.arxiv_2609_04060.pairFieldIm`,
  `Papers.arxiv_2609_04060.norm_comm_pairFieldRe_pairFieldIm_le`,
  `Papers.arxiv_2609_04060.comm_kineticTrunc_pairAnnihilate`,
  `Papers.arxiv_2609_04060.norm_double_comm_bcsHamTrunc_le`: real and imaginary parts of the
  collective pair field $Z = X + iY$ and the commutator estimates of Lemma 4.2 (`lem:commutators`).

## Source correspondence

Corresponds to `BCS_HP.tex` (`arXiv:2609.04060v1`), Section 1
(CAR and pair operators), Section 4 (`eq:XY`, Lemma 4.2 `lem:commutators`), and Appendix B
(`app:commutators`).

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Papers.arxiv_2609_04060

/-! ### Basis-Vector Actions and Operator Extensionality -/

/-- Action of the annihilation operator `annihilate i` on an occupation-number basis vector
`|S⟩`. -/
lemma annihilate_fockBasisVec (i : Mode) (S : Finset Mode) :
    annihilate i (fockBasisVec S) =
      if i ∈ S then fermionSign i S • fockBasisVec (S.erase i) else 0 := by
  ext T; simp only [annihilate_apply, fockBasisVec_apply]
  by_cases hiS : i ∈ S
  · simp only [hiS, ↓reduceIte, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hiT : i ∈ T
    · simp [hiT, show T ≠ S.erase i from fun h ↦ Finset.notMem_erase i S (h ▸ hiT)]
    · simp only [hiT, not_false_eq_true, ↓reduceIte]
      by_cases hT : T = S.erase i
      · subst hT; simp [Finset.insert_erase hiS]
      · simp [hT, show insert i T ≠ S from fun h ↦ hT (by rw [← h, Finset.erase_insert hiT])]
  · simp only [hiS, ↓reduceIte, lp.coeFn_zero, Pi.zero_apply]
    by_cases hiT : i ∈ T
    · simp [hiT]
    · simp only [hiT, not_false_eq_true, ↓reduceIte]
      split_ifs with hins
      · exact absurd (hins ▸ Finset.mem_insert_self i T) hiS
      · simp

private lemma inner_fockBasisVec_left (S : Finset Mode) (ψ : FockSpace) :
    inner ℂ (fockBasisVec S) ψ = ψ S := by
  simp [fockBasisVec_def, lp.inner_single_left]

/-- Coordinate action of the creation operator `create i` on `FockSpace`. -/
lemma create_apply (i : Mode) (ψ : FockSpace) (S : Finset Mode) :
    (create i ψ) S = if i ∈ S then fermionSign i S * ψ (S.erase i) else 0 := by
  have h : inner ℂ (fockBasisVec S) (create i ψ) =
      if i ∈ S then fermionSign i S * ψ (S.erase i) else 0 := by
    rw [create_def, ContinuousLinearMap.adjoint_inner_right, annihilate_fockBasisVec]
    split_ifs with hiS
    · rw [inner_smul_left, ← Complex.star_def, star_fermionSign, inner_fockBasisVec_left]
    · simp
  simpa only [inner_fockBasisVec_left] using h

/-- Action of the creation operator `create i` on an occupation-number basis vector `|S⟩`. -/
lemma create_fockBasisVec (i : Mode) (S : Finset Mode) :
    create i (fockBasisVec S) =
      if i ∉ S then fermionSign i (insert i S) • fockBasisVec (insert i S) else 0 := by
  ext T; simp only [create_apply, fockBasisVec_apply]
  by_cases hiS : i ∈ S
  · simp only [hiS, not_true_eq_false, ↓reduceIte, lp.coeFn_zero, Pi.zero_apply]
    split_ifs with hiT herase
    · exact absurd (herase ▸ hiS) (Finset.notMem_erase i T)
    · simp
    · simp
  · simp only [hiS, not_false_eq_true, ↓reduceIte, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hiT : i ∈ T
    · simp only [hiT, ↓reduceIte]
      by_cases hT : T = insert i S
      · subst hT; simp [Finset.erase_insert hiS]
      · simp [hT, show T.erase i ≠ S from fun h ↦ hT (by rw [← h, Finset.insert_erase hiT])]
    · simp [hiT, show T ≠ insert i S from fun h ↦ hiT (h ▸ Finset.mem_insert_self i S)]

/-- The annihilation operator annihilates the Fock vacuum `|Ω⟩`. -/
@[simp]
lemma annihilate_fockVacuum (i : Mode) : annihilate i fockVacuum = 0 := by
  simp [fockVacuum_def, annihilate_fockBasisVec]

/-- Two bounded linear operators on `FockSpace` agree if they agree on all basis vectors
`fockBasisVec S`. -/
lemma fockOp_ext {A B : FockSpace →L[ℂ] FockSpace}
    (h : ∀ S : Finset Mode, A (fockBasisVec S) = B (fockBasisVec S)) : A = B := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  have hsingle : ∀ S : Finset Mode, ψ S • fockBasisVec S = lp.single 2 S (ψ S) := fun S ↦ by
    rw [fockBasisVec_def, ← lp.single_smul, smul_eq_mul, mul_one]
  have hsum : HasSum (fun S : Finset Mode ↦ ψ S • fockBasisVec S) ψ := by
    simp_rw [hsingle]; exact lp.hasSum_single ENNReal.ofNat_ne_top ψ
  have hA : HasSum (fun S : Finset Mode ↦ ψ S • A (fockBasisVec S)) (A ψ) := by
    simpa only [Function.comp_def, map_smul] using hsum.map A A.continuous
  have hB : HasSum (fun S : Finset Mode ↦ ψ S • B (fockBasisVec S)) (B ψ) := by
    simpa only [Function.comp_def, map_smul] using hsum.map B B.continuous
  simp_rw [h] at hA; exact hA.unique hB

private lemma adjoint_smul_clm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (c : ℂ) (A : H →L[ℂ] H) : (c • A).adjoint = star c • A.adjoint := by
  rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint]

/-! ### Canonical Anticommutation Relations (CAR) -/

private noncomputable def modeFilter (i : Mode) (S : Finset Mode) : Finset Mode :=
  @Finset.filter Mode (fun j ↦ @LT.lt Mode instLinearOrderMode.toLT j i)
    (fun j ↦ @LinearOrder.toDecidableLT Mode instLinearOrderMode j i) S

private lemma mem_modeFilter {i j : Mode} {S : Finset Mode} :
    j ∈ modeFilter i S ↔ j ∈ S ∧ @LT.lt Mode instLinearOrderMode.toLT j i := by
  unfold modeFilter
  exact Finset.mem_filter

private lemma fermionSign_eq (i : Mode) (S : Finset Mode) :
    fermionSign i S = (-1 : ℂ) ^ (modeFilter i S).card := by
  rw [fermionSign_def]; dsimp [modeFilter]
  congr 2
  ext j
  rw [@Finset.mem_filter Mode _ (fun k ↦ Classical.propDecidable _),
    @Finset.mem_filter Mode _ (fun k ↦ @LinearOrder.toDecidableLT Mode instLinearOrderMode k i)]

private lemma fermionSign_insert_self (i : Mode) (S : Finset Mode) :
    fermionSign i (insert i S) = fermionSign i S := by
  rw [fermionSign_eq, fermionSign_eq]
  congr 2
  ext j
  simp only [mem_modeFilter, Finset.mem_insert]
  refine ⟨?_, fun ⟨hj, hlt⟩ ↦ ⟨Or.inr hj, hlt⟩⟩
  rintro ⟨rfl | hj, hlt⟩
  · exact absurd hlt (@lt_irrefl Mode instLinearOrderMode.toPreorder _)
  · exact ⟨hj, hlt⟩

private lemma fermionSign_insert_of_lt {i j : Mode} (hij : @LT.lt Mode instLinearOrderMode.toLT i j)
    {S : Finset Mode} (hi : i ∉ S) : fermionSign j (insert i S) = -fermionSign j S := by
  rw [fermionSign_eq, fermionSign_eq]
  have hfilt : modeFilter j (insert i S) = insert i (modeFilter j S) := by
    ext k
    simp only [mem_modeFilter, Finset.mem_insert]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | hk, hlt⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hk, hlt⟩
    · rintro (rfl | ⟨hk, hlt⟩)
      · exact ⟨Or.inl rfl, hij⟩
      · exact ⟨Or.inr hk, hlt⟩
  rw [hfilt, Finset.card_insert_of_notMem (by simp [mem_modeFilter, hi]), pow_succ]
  ring

private lemma fermionSign_insert_of_gt {i j : Mode} (hji : @LT.lt Mode instLinearOrderMode.toLT j i)
    (S : Finset Mode) : fermionSign j (insert i S) = fermionSign j S := by
  rw [fermionSign_eq, fermionSign_eq]
  congr 2
  ext k
  simp only [mem_modeFilter, Finset.mem_insert]
  refine ⟨?_, fun ⟨hk, hlt⟩ ↦ ⟨Or.inr hk, hlt⟩⟩
  rintro ⟨rfl | hk, hlt⟩
  · exact absurd (@lt_trans Mode instLinearOrderMode.toPreorder j _ j hji hlt)
      (@lt_irrefl Mode instLinearOrderMode.toPreorder _)
  · exact ⟨hk, hlt⟩

private lemma fermionSign_anticomm {i j : Mode} (hij : i ≠ j) {S : Finset Mode}
    (hi : i ∉ S) (hj : j ∉ S) :
    fermionSign i (insert j S) * fermionSign j S +
      fermionSign j (insert i S) * fermionSign i S = 0 := by
  rcases @lt_or_gt_of_ne Mode instLinearOrderMode i j hij with hlt | hgt
  · rw [fermionSign_insert_of_gt hlt S, fermionSign_insert_of_lt hlt hi]; ring
  · rw [fermionSign_insert_of_lt hgt hj, fermionSign_insert_of_gt hgt S]; ring

/-- Nilpotency `a_i^2 = 0` of fermionic annihilation operators. -/
@[simp]
lemma annihilate_comp_self (i : Mode) : annihilate i ∘L annihilate i = 0 := by
  refine fockOp_ext fun S ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, annihilate_fockBasisVec, zero_apply]
  split_ifs with hi
  · simp [annihilate_fockBasisVec]
  · simp

/-- Nilpotency `(a_i^*)^2 = 0` of fermionic creation operators. -/
@[simp]
lemma create_comp_self (i : Mode) : create i ∘L create i = 0 := by
  apply ContinuousLinearMap.adjoint.injective
  rw [ContinuousLinearMap.adjoint_comp, create_adjoint, annihilate_comp_self, map_zero]

/-- Anticommutation `{a_i, a_j} = 0` of fermionic annihilation operators. -/
lemma annihilate_anticomm (i j : Mode) :
    annihilate i ∘L annihilate j + annihilate j ∘L annihilate i = 0 := by
  by_cases hij : i = j
  · subst hij; rw [annihilate_comp_self, add_zero]
  refine fockOp_ext fun S ↦ ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply, annihilate_fockBasisVec, zero_apply]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · have hi' : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
    have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
    have herase_comm : (S.erase j).erase i = (S.erase i).erase j := by ext x; simp [and_left_comm]
    simp only [hi, hj, ↓reduceIte, map_smul, annihilate_fockBasisVec, hi', hj', smul_smul,
      herase_comm, ← add_smul]
    set S₀ := (S.erase j).erase i
    have hSj : S.erase j = insert i S₀ := (Finset.insert_erase hi').symm
    have hSi : S.erase i = insert j S₀ := by rw [← Finset.insert_erase hj', ← herase_comm]
    have hS_j : S = insert j (insert i S₀) := by rw [← hSj, Finset.insert_erase hj]
    have hS_i : S = insert i (insert j S₀) := by rw [← hSi, Finset.insert_erase hi]
    have h1 : fermionSign j S * fermionSign i (S.erase j) =
        fermionSign j (insert i S₀) * fermionSign i S₀ := by
      rw [hSj, hS_j, fermionSign_insert_self, fermionSign_insert_self]
    have h2 : fermionSign i S * fermionSign j (S.erase i) =
        fermionSign i (insert j S₀) * fermionSign j S₀ := by
      rw [hSi, hS_i, fermionSign_insert_self, fermionSign_insert_self]
    have hj0 : j ∉ S₀ := by
      rw [show S₀ = (S.erase i).erase j from herase_comm]
      exact Finset.notMem_erase j _
    rw [h1, h2, add_comm, fermionSign_anticomm hij (Finset.notMem_erase i _) hj0, zero_smul]
  · simp [hi, hj, annihilate_fockBasisVec,
      show j ∉ S.erase i from fun h ↦ hj (Finset.mem_of_mem_erase h)]
  · simp [hi, hj, annihilate_fockBasisVec,
      show i ∉ S.erase j from fun h ↦ hi (Finset.mem_of_mem_erase h)]
  · simp [hi, hj]

/-- Anticommutation `{a_i^*, a_j^*} = 0` of fermionic creation operators. -/
lemma create_anticomm (i j : Mode) :
    create i ∘L create j + create j ∘L create i = 0 := by
  apply ContinuousLinearMap.adjoint.injective
  rw [map_add, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    create_adjoint, create_adjoint, add_comm, annihilate_anticomm, map_zero]

/-- Diagonal canonical anticommutation relation `{a_i, a_i^*} = 1`. -/
lemma annihilate_create_anticomm_self (i : Mode) :
    annihilate i ∘L create i + create i ∘L annihilate i = 1 := by
  refine fockOp_ext fun S ↦ ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply, create_fockBasisVec,
    annihilate_fockBasisVec, one_apply_eq_self]
  by_cases hi : i ∈ S
  · simp [hi, create_fockBasisVec, Finset.insert_erase hi, smul_smul]
  · simp [hi, annihilate_fockBasisVec, Finset.erase_insert hi, smul_smul]

/-- Off-diagonal canonical anticommutation relation `{a_i, a_j^*} = 0` for `i ≠ j`. -/
lemma annihilate_create_anticomm_ne {i j : Mode} (hij : i ≠ j) :
    annihilate i ∘L create j + create j ∘L annihilate i = 0 := by
  refine fockOp_ext fun S ↦ ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply, create_fockBasisVec,
    annihilate_fockBasisVec, zero_apply]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · simp [hi, hj, Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩, create_fockBasisVec]
  · have hi_ins : i ∈ insert j S := Finset.mem_insert_of_mem hi
    have hj_er : j ∉ S.erase i := fun h ↦ hj (Finset.mem_of_mem_erase h)
    have herase_comm : (insert j S).erase i = insert j (S.erase i) := by
      ext k; simp only [Finset.mem_erase, Finset.mem_insert]
      refine ⟨?_, ?_⟩
      · rintro ⟨hki, rfl | hk⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hki, hk⟩
      · rintro (rfl | ⟨hki, hk⟩)
        · exact ⟨Ne.symm hij, Or.inl rfl⟩
        · exact ⟨hki, Or.inr hk⟩
    simp only [hi, hj, not_false_eq_true, ↓reduceIte, map_smul, annihilate_fockBasisVec,
      hi_ins, create_fockBasisVec, hj_er, smul_smul, herase_comm, ← add_smul]
    set S₀ := S.erase i
    have hi0 : i ∉ S₀ := Finset.notMem_erase i S
    have hS : S = insert i S₀ := (Finset.insert_erase hi).symm
    have hsign : fermionSign j (insert j S) * fermionSign i (insert j S) +
        fermionSign i S * fermionSign j (insert j S₀) = 0 := by
      have hj_ins : fermionSign j (insert j S) = fermionSign j (insert i S₀) := by
        rw [fermionSign_insert_self j S, hS]
      have hi_ins_sign : fermionSign i (insert j S) = fermionSign i (insert j S₀) := by
        rw [hS, Finset.insert_comm j i S₀, fermionSign_insert_self i (insert j S₀)]
      have hi_S : fermionSign i S = fermionSign i S₀ := by
        rw [hS, fermionSign_insert_self i S₀]
      rw [hj_ins, hi_ins_sign, hi_S]
      rcases @lt_or_gt_of_ne Mode instLinearOrderMode i j hij with hlt | hgt
      · rw [fermionSign_insert_of_lt hlt hi0, fermionSign_insert_of_gt hlt S₀,
          fermionSign_insert_self j S₀]; ring
      · rw [fermionSign_insert_of_gt hgt S₀, fermionSign_insert_of_lt hgt hj_er,
          fermionSign_insert_self j S₀]; ring
    rw [hsign, zero_smul]
  · simp [hi, hj]
  · simp [hi, hj, show i ∉ insert j S by simp [hij, hi], annihilate_fockBasisVec]

section
open PaperLib

/-- Every mode annihilation operator `annihilate i` satisfies `ContinuousLinearMap.IsFermionCAR`. -/
theorem annihilate_isFermionCAR (i : Mode) :
    ContinuousLinearMap.IsFermionCAR (annihilate i) :=
  ⟨annihilate_create_anticomm_self i, annihilate_comp_self i⟩

end

/-! ### Number Operators and Cooper-Pair Algebra -/

/-- Action of the mode occupation number operator `numOp i = a_i^* a_i` on basis vectors `|S⟩`. -/
lemma numOp_fockBasisVec (i : Mode) (S : Finset Mode) :
    numOp i (fockBasisVec S) = if i ∈ S then fockBasisVec S else 0 := by
  simp only [numOp_def, ContinuousLinearMap.comp_apply, annihilate_fockBasisVec]
  split_ifs with hi
  · simp [create_fockBasisVec, Finset.insert_erase hi, smul_smul]
  · simp

/-- Each occupation number operator `numOp i` is self-adjoint. -/
@[simp]
lemma adjoint_numOp (i : Mode) : (numOp i).adjoint = numOp i := by
  rw [numOp_def, ContinuousLinearMap.adjoint_comp, create_adjoint, create_def]

/-- Operator norm bound `‖1 - n_{p,↑} - n_{-p,↓}‖ ≤ 1`. -/
lemma norm_one_sub_pair_numOp_le (n : Fin 3 → ℤ) :
    ‖(1 : FockSpace →L[ℂ] FockSpace) - numOp (n, true) - numOp (-n, false)‖ ≤ 1 := by
  let T : FockSpace →L[ℂ] FockSpace :=
    (1 : FockSpace →L[ℂ] FockSpace) - numOp (n, true) - numOp (-n, false)
  let c : Finset Mode → ℂ := fun S ↦
    1 - (if (n, true) ∈ S then 1 else 0) - (if (-n, false) ∈ S then 1 else 0)
  have hc_norm : ∀ S : Finset Mode, ‖c S‖ ≤ 1 := fun S ↦ by dsimp [c]; split_ifs <;> norm_num
  have hT_basis : ∀ S : Finset Mode, T (fockBasisVec S) = c S • fockBasisVec S := fun S ↦ by
    simp only [T, c, sub_apply, one_apply_eq_self, numOp_fockBasisVec, sub_smul, one_smul]
    split_ifs <;> simp
  have h1_adj : (1 : FockSpace →L[ℂ] FockSpace).adjoint = 1 := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_one]
  have hT_adj : T.adjoint = T := by simp only [T, map_sub, h1_adj, adjoint_numOp]
  have hT_apply : ∀ (ψ : FockSpace) (S : Finset Mode), (T ψ) S = star (c S) * ψ S := fun ψ S ↦ by
    have h : inner ℂ (fockBasisVec S) (T ψ) = star (c S) * ψ S := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hT_adj, hT_basis, inner_smul_left,
        ← Complex.star_def, inner_fockBasisVec_left]
    simpa only [inner_fockBasisVec_left] using h
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 : ‖T ψ‖ ^ (2 : ℝ≥0∞).toReal = ∑' S : Finset Mode, ‖(T ψ) S‖ ^ (2 : ℝ≥0∞).toReal :=
    lp.norm_rpow_eq_tsum hp2 (T ψ)
  have h2 : ‖ψ‖ ^ (2 : ℝ≥0∞).toReal = ∑' S : Finset Mode, ‖ψ S‖ ^ (2 : ℝ≥0∞).toReal :=
    lp.norm_rpow_eq_tsum hp2 ψ
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  rw [h1, h2]
  refine Summable.tsum_le_tsum (fun S ↦ ?_)
    (by simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp (T ψ)).summable hp2)
    (by simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp ψ).summable hp2)
  rw [hT_apply, norm_mul, norm_star, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [norm_nonneg (c S), hc_norm S])

/-- Cooper-pair annihilation operators commute: `[b_n, b_m] = 0`. -/
lemma pairAnnihilate_comm (n m : Fin 3 → ℤ) :
    Commute (pairAnnihilate n) (pairAnnihilate m) := by
  change pairAnnihilate n ∘L pairAnnihilate m = pairAnnihilate m ∘L pairAnnihilate n
  have hanti : ∀ i j : Mode, annihilate i ∘L annihilate j = -(annihilate j ∘L annihilate i) :=
    fun i j ↦ eq_neg_of_add_eq_zero_left (annihilate_anticomm i j)
  rw [pairAnnihilate_def, pairAnnihilate_def]
  calc (annihilate (-n, false) ∘L annihilate (n, true)) ∘L
          (annihilate (-m, false) ∘L annihilate (m, true))
      = annihilate (-n, false) ∘L (annihilate (n, true) ∘L annihilate (-m, false)) ∘L
          annihilate (m, true) := by simp only [ContinuousLinearMap.comp_assoc]
    _ = -((annihilate (-n, false) ∘L annihilate (-m, false)) ∘L
          (annihilate (n, true) ∘L annihilate (m, true))) := by
        rw [hanti (n, true) (-m, false)]
        simp only [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.neg_comp,
          ContinuousLinearMap.comp_neg]
    _ = (annihilate (-m, false) ∘L annihilate (m, true)) ∘L
          (annihilate (-n, false) ∘L annihilate (n, true)) := by
        rw [hanti (-n, false) (-m, false), hanti (n, true) (m, true)]
        simp only [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.neg_comp,
          ContinuousLinearMap.comp_neg, neg_neg]
        rw [← ContinuousLinearMap.comp_assoc (annihilate (-n, false)) (annihilate (m, true)),
          hanti (-n, false) (m, true)]
        simp only [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.neg_comp,
          ContinuousLinearMap.comp_neg, neg_neg]

/-- Cooper-pair creation operators commute: `[b_n^*, b_m^*] = 0`. -/
lemma pairCreate_comm (n m : Fin 3 → ℤ) :
    Commute (pairCreate n) (pairCreate m) := by
  change pairCreate n ∘L pairCreate m = pairCreate m ∘L pairCreate n
  apply ContinuousLinearMap.adjoint.injective
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    pairCreate_adjoint, pairCreate_adjoint]
  exact pairAnnihilate_comm m n

/-- Distinct Cooper-pair annihilation and creation operators commute: `[b_n, b_m^*] = 0` for
`n ≠ m`. -/
lemma pairAnnihilate_pairCreate_comm_ne {L μ : ℝ} {n m : Fin 3 → ℤ}
    (_hL : 0 < L) (_hμ : 1 < μ) (_hn : n ∈ shellFinset L μ) (_hm : m ∈ shellFinset L μ)
    (hnm : n ≠ m) :
    Commute (pairAnnihilate n) (pairCreate m) := by
  change pairAnnihilate n ∘L pairCreate m = pairCreate m ∘L pairAnnihilate n
  have hanti : ∀ {i j : Mode}, i ≠ j →
      annihilate i ∘L create j = -(create j ∘L annihilate i) :=
    fun hij ↦ eq_neg_of_add_eq_zero_left (annihilate_create_anticomm_ne hij)
  have h1 : (n, true) ≠ (m, true) := fun h ↦ hnm (Prod.mk.inj h).1
  have h2 : (n, true) ≠ (-m, false) := fun h ↦ by cases (Prod.mk.inj h).2
  have h3 : (-n, false) ≠ (m, true) := fun h ↦ by cases (Prod.mk.inj h).2
  have h4 : (-n, false) ≠ (-m, false) := fun h ↦ hnm (neg_inj.mp (Prod.mk.inj h).1)
  rw [pairAnnihilate_def, pairCreate_eq_comp]
  calc (annihilate (-n, false) ∘L annihilate (n, true)) ∘L
          (create (m, true) ∘L create (-m, false))
      = -((annihilate (-n, false) ∘L create (m, true)) ∘L
          (annihilate (n, true) ∘L create (-m, false))) := by
        simp only [ContinuousLinearMap.comp_assoc]
        rw [← ContinuousLinearMap.comp_assoc (annihilate (n, true)) (create (m, true)), hanti h1]
        simp only [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.neg_comp,
          ContinuousLinearMap.comp_neg]
    _ = -(create (m, true) ∘L (annihilate (-n, false) ∘L create (-m, false)) ∘L
          annihilate (n, true)) := by
        rw [hanti h3, hanti h2]
        simp only [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.neg_comp,
          ContinuousLinearMap.comp_neg, neg_neg]
    _ = (create (m, true) ∘L create (-m, false)) ∘L
          (annihilate (-n, false) ∘L annihilate (n, true)) := by
        rw [hanti h4]
        simp only [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.neg_comp,
          ContinuousLinearMap.comp_neg, neg_neg]

/-- Same-momentum Cooper-pair commutator `[b_n, b_n^*] = 1 - n_{n,↑} - n_{-n,↓}`. -/
lemma pairAnnihilate_pairCreate_comm_self {L μ : ℝ} {n : Fin 3 → ℤ}
    (_hL : 0 < L) (_hμ : 1 < μ) (_hn : n ∈ shellFinset L μ) :
    pairAnnihilate n ∘L pairCreate n - pairCreate n ∘L pairAnnihilate n =
      1 - numOp (n, true) - numOp (-n, false) := by
  have hanti : ∀ {i j : Mode}, i ≠ j →
      annihilate i ∘L create j = -(create j ∘L annihilate i) :=
    fun hij ↦ eq_neg_of_add_eq_zero_left (annihilate_create_anticomm_ne hij)
  have hself : ∀ i : Mode, annihilate i ∘L create i = 1 - numOp i := fun i ↦ by
    rw [numOp_def]; exact eq_sub_of_add_eq (annihilate_create_anticomm_self i)
  have h12 : (n, true) ≠ (-n, false) := fun h ↦ by cases (Prod.mk.inj h).2
  have h21 : (-n, false) ≠ (n, true) := fun h ↦ by cases (Prod.mk.inj h).2
  rw [pairAnnihilate_def, pairCreate_eq_comp]
  have hprod : (annihilate (-n, false) ∘L annihilate (n, true)) ∘L
        (create (n, true) ∘L create (-n, false)) =
      1 - numOp (n, true) - numOp (-n, false) +
        (create (n, true) ∘L create (-n, false)) ∘L
          (annihilate (-n, false) ∘L annihilate (n, true)) := by
    calc (annihilate (-n, false) ∘L annihilate (n, true)) ∘L
            (create (n, true) ∘L create (-n, false))
        = annihilate (-n, false) ∘L (1 - numOp (n, true)) ∘L create (-n, false) := by
          simp only [ContinuousLinearMap.comp_assoc]
          rw [← ContinuousLinearMap.comp_assoc (annihilate (n, true)) (create (n, true)),
            hself (n, true)]
      _ = (1 - numOp (-n, false)) -
            create (n, true) ∘L (1 - numOp (-n, false)) ∘L annihilate (n, true) := by
          simp only [numOp_def, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
            ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
            ContinuousLinearMap.comp_assoc]
          rw [← ContinuousLinearMap.comp_assoc (annihilate (-n, false)) (create (n, true)),
            hanti h21]
          simp only [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc]
          rw [hanti h12]
          simp only [ContinuousLinearMap.comp_neg, neg_neg]
          rw [← ContinuousLinearMap.comp_assoc (annihilate (-n, false)) (create (-n, false)),
            hself (-n, false), numOp_def]
          simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
            ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
            ContinuousLinearMap.comp_assoc]
      _ = 1 - numOp (n, true) - numOp (-n, false) +
            (create (n, true) ∘L create (-n, false)) ∘L
              (annihilate (-n, false) ∘L annihilate (n, true)) := by
          simp only [numOp_def, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
            ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
            ContinuousLinearMap.comp_assoc]
          abel
  exact sub_eq_of_eq_add hprod

private lemma norm_pairAnnihilate_le (n : Fin 3 → ℤ) : ‖pairAnnihilate n‖ ≤ 1 := by
  rw [pairAnnihilate_def]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by nlinarith [norm_annihilate_le (-n, false), norm_annihilate_le (n, true),
      norm_nonneg (annihilate (-n, false)), norm_nonneg (annihilate (n, true))])

private lemma norm_pairCreate_le (n : Fin 3 → ℤ) : ‖pairCreate n‖ ≤ 1 := by
  rw [pairCreate_def, LinearIsometryEquiv.norm_map]; exact norm_pairAnnihilate_le n

/-! ### Commutator Bounds (Lemma 4.2 / Appendix B) -/

/-- Operator commutator `[A, B] := A ∘L B - B ∘L A` on `FockSpace`. -/
def comm (A B : FockSpace →L[ℂ] FockSpace) : FockSpace →L[ℂ] FockSpace := A ∘L B - B ∘L A

private def commOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →L[ℂ] H) : H →L[ℂ] H := A ∘L B - B ∘L A

section AbstractComm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma commOp_self (A : H →L[ℂ] H) : commOp A A = 0 := sub_self _
private lemma commOp_antisymm (A B : H →L[ℂ] H) : commOp B A = -commOp A B := (neg_sub _ _).symm
private lemma commOp_one_left (B : H →L[ℂ] H) : commOp (1 : H →L[ℂ] H) B = 0 := by
  simp [commOp, ContinuousLinearMap.one_def]
private lemma commOp_add_left (A B C : H →L[ℂ] H) :
    commOp (A + B) C = commOp A C + commOp B C := by
  simp only [commOp, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]; abel
private lemma commOp_sub_left (A B C : H →L[ℂ] H) :
    commOp (A - B) C = commOp A C - commOp B C := by
  simp only [commOp, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel
private lemma commOp_add_right (A B C : H →L[ℂ] H) :
    commOp A (B + C) = commOp A B + commOp A C := by
  simp only [commOp, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]; abel
private lemma commOp_sub_right (A B C : H →L[ℂ] H) :
    commOp A (B - C) = commOp A B - commOp A C := by
  simp only [commOp, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel
private lemma commOp_smul_left (c : ℂ) (A B : H →L[ℂ] H) :
    commOp (c • A) B = c • commOp A B := by
  simp only [commOp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_sub]
private lemma commOp_smul_right (c : ℂ) (A B : H →L[ℂ] H) :
    commOp A (c • B) = c • commOp A B := by
  simp only [commOp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_sub]
private lemma commOp_neg_left (A B : H →L[ℂ] H) : commOp (-A) B = -commOp A B := by
  simp only [commOp, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg]; abel
private lemma commOp_comp_left (A B C : H →L[ℂ] H) :
    commOp (A ∘L B) C = A ∘L commOp B C + commOp A C ∘L B := by
  simp only [commOp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_assoc]; abel
private lemma commOp_comp_right (A B C : H →L[ℂ] H) :
    commOp A (B ∘L C) = B ∘L commOp A C + commOp A B ∘L C := by
  simp only [commOp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_assoc]; abel

private lemma commOp_sum_left {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] H) (B : H →L[ℂ] H) :
    commOp (∑ i ∈ s, f i) B = ∑ i ∈ s, commOp (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [commOp]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, commOp_add_left, ih]

private lemma commOp_sum_right {ι : Type*} (s : Finset ι) (A : H →L[ℂ] H) (f : ι → H →L[ℂ] H) :
    commOp A (∑ i ∈ s, f i) = ∑ i ∈ s, commOp A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [commOp]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, commOp_add_right, ih]

end AbstractComm

/-- Real part $X := \frac{Z + Z^*}{2}$ of the collective pair field $Z$. -/
def pairFieldRe (L μ g : ℝ) : FockSpace →L[ℂ] FockSpace :=
  ((1 / 2 : ℝ) : ℂ) • (pairFieldZ L μ g + (pairFieldZ L μ g).adjoint)

/-- Imaginary part $Y := \frac{Z - Z^*}{2i}$ of the collective pair field $Z$. -/
def pairFieldIm (L μ g : ℝ) : FockSpace →L[ℂ] FockSpace :=
  ((-Complex.I / 2 : ℂ)) • (pairFieldZ L μ g - (pairFieldZ L μ g).adjoint)

/-- `pairFieldRe L μ g` is self-adjoint (`X^* = X`). -/
lemma isSelfAdjoint_pairFieldRe (L μ g : ℝ) : IsSelfAdjoint (pairFieldRe L μ g) := by
  change (pairFieldRe L μ g).adjoint = pairFieldRe L μ g
  rw [pairFieldRe, adjoint_smul_clm, map_add, ContinuousLinearMap.adjoint_adjoint,
    Complex.star_def, Complex.conj_ofReal, add_comm]

/-- `pairFieldIm L μ g` is self-adjoint (`Y^* = Y`). -/
lemma isSelfAdjoint_pairFieldIm (L μ g : ℝ) : IsSelfAdjoint (pairFieldIm L μ g) := by
  change (pairFieldIm L μ g).adjoint = pairFieldIm L μ g
  rw [pairFieldIm, adjoint_smul_clm, map_sub, ContinuousLinearMap.adjoint_adjoint,
    ← neg_sub (pairFieldZ L μ g) (pairFieldZ L μ g).adjoint, smul_neg, ← neg_smul]
  congr 1; simp only [star_div₀, star_neg, Complex.star_def, Complex.conj_I, star_ofNat]; ring

/-- Polar decomposition `X + i Y = Z` of the collective pair field. -/
lemma pairFieldRe_add_I_pairFieldIm (L μ g : ℝ) :
    pairFieldRe L μ g + Complex.I • pairFieldIm L μ g = pairFieldZ L μ g := by
  simp only [pairFieldRe, pairFieldIm, smul_smul, smul_add, smul_sub]
  have h1 : Complex.I * (-Complex.I / 2) = ((1 / 2 : ℝ) : ℂ) := by
    calc Complex.I * (-Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
      _ = ((1 / 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I]; norm_num
  have hhalf : ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1 := by push_cast; norm_num
  rw [h1, add_add_sub_cancel, ← add_smul, hhalf, one_smul]

private lemma pairFieldZ_adjoint_eq (L μ g : ℝ) :
    (pairFieldZ L μ g).adjoint =
      ((g / (Real.sqrt μ * L ^ 3) : ℝ) : ℂ) • ∑ n ∈ shellFinset L μ, pairCreate n := by
  rw [pairFieldZ_def, adjoint_smul_clm, Complex.star_def, Complex.conj_ofReal, map_sum]; rfl

private lemma comm_pairFieldZ_adjoint {L μ g : ℝ} (hL : 0 < L) (hμ : 1 < μ) :
    commOp (pairFieldZ L μ g) (pairFieldZ L μ g).adjoint =
      (((g / (Real.sqrt μ * L ^ 3)) ^ 2 : ℝ) : ℂ) • ∑ n ∈ shellFinset L μ,
        ((1 : FockSpace →L[ℂ] FockSpace) - numOp (n, true) - numOp (-n, false)) := by
  have hc2 : ((g / (Real.sqrt μ * L ^ 3) : ℝ) : ℂ) * ((g / (Real.sqrt μ * L ^ 3) : ℝ) : ℂ) =
      (((g / (Real.sqrt μ * L ^ 3)) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [pairFieldZ_adjoint_eq, pairFieldZ_def, commOp_smul_left, commOp_smul_right, smul_smul, hc2]
  congr 1; rw [commOp_sum_left]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [commOp_sum_right, Finset.sum_eq_single n]
  · exact pairAnnihilate_pairCreate_comm_self hL hμ hn
  · intro m hm hmn
    exact sub_eq_zero.mpr (pairAnnihilate_pairCreate_comm_ne hL hμ hn hm (Ne.symm hmn)).eq
  · intro hn'; exact absurd hn hn'

/-- Operator norm bound on `[X, Y]` (Lemma 4.2, eq. `eq:XY-commutator`). -/
theorem norm_comm_pairFieldRe_pairFieldIm_le {L μ g : ℝ}
    (hL : 0 < L) (hμ : 1 < μ) (_hg : 0 < g) :
    ‖pairFieldRe L μ g ∘L pairFieldIm L μ g - pairFieldIm L μ g ∘L pairFieldRe L μ g‖ ≤
      (1 / 2) * (g / (Real.sqrt μ * L ^ 3)) ^ 2 * (shellFinset L μ).card := by
  change ‖commOp (pairFieldRe L μ g) (pairFieldIm L μ g)‖ ≤ _
  have hcomm : commOp (pairFieldRe L μ g) (pairFieldIm L μ g) =
      (Complex.I / 2 : ℂ) • commOp (pairFieldZ L μ g) (pairFieldZ L μ g).adjoint := by
    dsimp only [pairFieldRe, pairFieldIm]
    rw [commOp_smul_left, commOp_smul_right, commOp_add_left, commOp_sub_right, commOp_sub_right,
      commOp_self, commOp_self, commOp_antisymm (pairFieldZ L μ g) (pairFieldZ L μ g).adjoint]
    have hsub : -commOp (pairFieldZ L μ g) (pairFieldZ L μ g).adjoint +
        -commOp (pairFieldZ L μ g) (pairFieldZ L μ g).adjoint =
        (-2 : ℂ) • commOp (pairFieldZ L μ g) (pairFieldZ L μ g).adjoint := by
      rw [← neg_add, ← two_smul ℂ, neg_smul]
    simp only [zero_sub, sub_zero]
    rw [hsub, smul_smul, smul_smul]; congr 1; push_cast; ring
  rw [hcomm, comm_pairFieldZ_adjoint hL hμ, smul_smul, norm_smul]
  have hnorm_coeff :
      ‖(Complex.I / 2 : ℂ) * (((g / (Real.sqrt μ * L ^ 3)) ^ 2 : ℝ) : ℂ)‖ =
        (1 / 2) * (g / (Real.sqrt μ * L ^ 3)) ^ 2 := by
    rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [hnorm_coeff]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun n _ ↦ norm_one_sub_pair_numOp_le n).trans (by simp))

private lemma kineticTrunc_fockBasisVec (L μ M : ℝ) (S : Finset Mode) :
    kineticTrunc L μ M (fockBasisVec S) =
      ((∑ i ∈ S.filter (fun i ↦ i.1 ∈ latticeBox L M ∧ ‖latticePoint L i.1‖ ^ 2 ≤ M),
        modeEnergy L μ i.1 : ℝ) : ℂ) • fockBasisVec S := by
  ext T
  simp only [kineticTrunc_apply, fockBasisVec_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h; simp
  · simp

@[simp]
private lemma adjoint_kineticTrunc (L μ M : ℝ) :
    (kineticTrunc L μ M).adjoint = kineticTrunc L μ M := by
  refine fockOp_ext fun S ↦ ?_; ext T
  have h : inner ℂ (fockBasisVec T) ((kineticTrunc L μ M).adjoint (fockBasisVec S)) =
      inner ℂ (fockBasisVec T) (kineticTrunc L μ M (fockBasisVec S)) := by
    rw [ContinuousLinearMap.adjoint_inner_right, kineticTrunc_fockBasisVec,
      kineticTrunc_fockBasisVec, inner_smul_left, Complex.conj_ofReal,
      inner_smul_right, inner_fockBasisVec]
    split_ifs with hTS
    · subst hTS; rfl
    · simp
  simpa only [inner_fockBasisVec_left] using h

/-- Commutator `[T_{\le M}, b_n] = -2(|p_L(n)|^2 - \mu) b_n` for $n \in \Omega_{L,\mu}$ and
$M \ge \mu + 1$. -/
lemma comm_kineticTrunc_pairAnnihilate {L μ M : ℝ} {n : Fin 3 → ℤ}
    (hL : 0 < L) (_hμ : 1 < μ) (hn : n ∈ shellFinset L μ) (hM : μ + 1 ≤ M) :
    kineticTrunc L μ M ∘L pairAnnihilate n - pairAnnihilate n ∘L kineticTrunc L μ M =
      ((-2 * modeEnergy L μ n : ℝ) : ℂ) • pairAnnihilate n := by
  let P : Mode → Prop := fun i ↦ i.1 ∈ latticeBox L M ∧ ‖latticePoint L i.1‖ ^ 2 ≤ M
  have hnorm_n : ‖latticePoint L n‖ ^ 2 ≤ M := by
    have h1 : |‖latticePoint L n‖ ^ 2 - μ| ≤ 1 := (mem_shellFinset_iff hL).mp hn
    linarith [le_abs_self (‖latticePoint L n‖ ^ 2 - μ)]
  have hPn : P (n, true) := ⟨mem_latticeBox_of_norm_sq_le hL (by linarith), hnorm_n⟩
  have hPneg : P (-n, false) := ⟨mem_latticeBox_of_norm_sq_le hL (by simpa using by linarith),
    by simpa using hnorm_n⟩
  refine fockOp_ext fun S ↦ ?_
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, pairAnnihilate_def,
    kineticTrunc_fockBasisVec, map_smul]
  by_cases h1 : (n, true) ∈ S
  · have h12 : (n, true) ≠ (-n, false) := fun h ↦ by cases (Prod.mk.inj h).2
    by_cases h2 : (-n, false) ∈ S
    · have h2' : (-n, false) ∈ S.erase (n, true) := Finset.mem_erase.mpr ⟨Ne.symm h12, h2⟩
      set S' := (S.erase (n, true)).erase (-n, false)
      have herase_comm : (S.erase (n, true)).erase (-n, false) =
          (S.erase (-n, false)).erase (n, true) := by ext x; simp [and_left_comm]
      have h1S' : (n, true) ∉ S' := by dsimp [S']; rw [herase_comm]; exact Finset.notMem_erase _ _
      have h2S' : (-n, false) ∉ S' := Finset.notMem_erase _ _
      have hS_eq : S = insert (n, true) (insert (-n, false) S') := by
        rw [← Finset.insert_erase h1]; congr 1; exact (Finset.insert_erase h2').symm
      have hfilt : S.filter P = insert (n, true) (insert (-n, false) (S'.filter P)) := by
        nth_rw 1 [hS_eq]; simp [Finset.filter_insert, hPn, hPneg]
      have henergy :
          (∑ i ∈ S.filter P, modeEnergy L μ i.1) - (∑ i ∈ S'.filter P, modeEnergy L μ i.1) =
            2 * modeEnergy L μ n := by
        rw [hfilt, Finset.sum_insert (by simp [h12, h1S']), Finset.sum_insert (by simp [h2S'])]
        simp only [modeEnergy_neg]; ring
      simp only [annihilate_fockBasisVec, h1, ↓reduceIte, map_smul, h2',
        kineticTrunc_fockBasisVec, smul_smul, ← sub_smul]
      congr 1
      set α := fermionSign (n, true) S * fermionSign (-n, false) (S.erase (n, true))
      have hdiff : ((∑ i ∈ S'.filter P, modeEnergy L μ i.1 : ℝ) : ℂ) -
          ((∑ i ∈ S.filter P, modeEnergy L μ i.1 : ℝ) : ℂ) =
          ((-2 * modeEnergy L μ n : ℝ) : ℂ) := by
        exact_mod_cast (show (∑ i ∈ S'.filter P, modeEnergy L μ i.1) -
          (∑ i ∈ S.filter P, modeEnergy L μ i.1) = -2 * modeEnergy L μ n by linarith)
      calc α * ((∑ i ∈ S'.filter P, modeEnergy L μ i.1 : ℝ) : ℂ) -
            ((∑ i ∈ S.filter P, modeEnergy L μ i.1 : ℝ) : ℂ) * α
          = (((∑ i ∈ S'.filter P, modeEnergy L μ i.1 : ℝ) : ℂ) -
              ((∑ i ∈ S.filter P, modeEnergy L μ i.1 : ℝ) : ℂ)) * α := by ring
        _ = ((-2 * modeEnergy L μ n : ℝ) : ℂ) * α := by rw [hdiff]
    · simp [annihilate_fockBasisVec, h1,
        show (-n, false) ∉ S.erase (n, true) from fun h ↦ h2 (Finset.mem_of_mem_erase h)]
  · simp [annihilate_fockBasisVec, h1]

private lemma comm_kineticTrunc_pairCreate {L μ M : ℝ} {n : Fin 3 → ℤ}
    (hL : 0 < L) (hμ : 1 < μ) (hn : n ∈ shellFinset L μ) (hM : μ + 1 ≤ M) :
    commOp (kineticTrunc L μ M) (pairCreate n) =
      ((2 * modeEnergy L μ n : ℝ) : ℂ) • pairCreate n := by
  have h := congrArg ContinuousLinearMap.adjoint (comm_kineticTrunc_pairAnnihilate hL hμ hn hM)
  simp only [map_sub, ContinuousLinearMap.adjoint_comp, adjoint_kineticTrunc,
    adjoint_smul_clm, Complex.star_def, Complex.conj_ofReal] at h
  rw [pairCreate_def, commOp_antisymm, commOp, h, ← neg_smul]; congr 1; push_cast; ring

private lemma comm_numOp_annihilate_self (i : Mode) :
    commOp (numOp i) (annihilate i) = -annihilate i := by
  have hself : annihilate i ∘L create i = 1 - numOp i := by
    rw [numOp_def]; exact eq_sub_of_add_eq (annihilate_create_anticomm_self i)
  rw [commOp, numOp_def, ContinuousLinearMap.comp_assoc, annihilate_comp_self,
    ContinuousLinearMap.comp_zero, zero_sub, ← ContinuousLinearMap.comp_assoc, hself,
    ContinuousLinearMap.sub_comp, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
    numOp_def, ContinuousLinearMap.comp_assoc, annihilate_comp_self,
    ContinuousLinearMap.comp_zero, sub_zero]

private lemma comm_numOp_annihilate_ne {i j : Mode} (hij : i ≠ j) :
    commOp (numOp i) (annihilate j) = 0 := by
  have ha : annihilate i ∘L annihilate j = -(annihilate j ∘L annihilate i) :=
    eq_neg_of_add_eq_zero_left (annihilate_anticomm i j)
  have hc : create i ∘L annihilate j = -(annihilate j ∘L create i) :=
    eq_neg_of_add_eq_zero_right (annihilate_create_anticomm_ne (Ne.symm hij))
  rw [commOp, numOp_def, ContinuousLinearMap.comp_assoc, ha]
  simp only [ContinuousLinearMap.comp_neg, ← ContinuousLinearMap.comp_assoc]
  rw [hc]; simp [ContinuousLinearMap.comp_assoc]

private lemma comm_numOp_create_self (i : Mode) : commOp (numOp i) (create i) = create i := by
  have h := congrArg ContinuousLinearMap.adjoint (comm_numOp_annihilate_self i)
  simp only [commOp, map_sub, ContinuousLinearMap.adjoint_comp, adjoint_numOp, map_neg] at h
  rw [commOp_antisymm, commOp, create_def, h, neg_neg]

private lemma comm_numOp_create_ne {i j : Mode} (hij : i ≠ j) :
    commOp (numOp i) (create j) = 0 := by
  have h := congrArg ContinuousLinearMap.adjoint (comm_numOp_annihilate_ne hij)
  simp only [commOp, map_sub, ContinuousLinearMap.adjoint_comp, adjoint_numOp, map_zero] at h
  rw [commOp_antisymm, commOp, create_def, h, neg_zero]

private lemma comm_pairNumOp_pairAnnihilate_self (p : Fin 3 → ℤ) :
    commOp ((1 : FockSpace →L[ℂ] FockSpace) - numOp (p, true) - numOp (-p, false))
      (pairAnnihilate p) = (2 : ℂ) • pairAnnihilate p := by
  have h12 : (p, true) ≠ (-p, false) := fun h ↦ by cases (Prod.mk.inj h).2
  have h21 : (-p, false) ≠ (p, true) := fun h ↦ by cases (Prod.mk.inj h).2
  rw [pairAnnihilate_def, commOp_sub_left, commOp_sub_left, commOp_one_left, zero_sub,
    commOp_comp_right, commOp_comp_right, comm_numOp_annihilate_self, comm_numOp_annihilate_ne h12,
    comm_numOp_annihilate_ne h21, comm_numOp_annihilate_self]
  simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp, add_zero, zero_add]
  rw [neg_neg, sub_neg_eq_add, ← two_smul ℂ]

private lemma comm_pairNumOp_pairAnnihilate_ne {p q : Fin 3 → ℤ} (hpq : p ≠ q) :
    commOp ((1 : FockSpace →L[ℂ] FockSpace) - numOp (p, true) - numOp (-p, false))
      (pairAnnihilate q) = 0 := by
  have h1 : (p, true) ≠ (-q, false) := fun h ↦ by cases (Prod.mk.inj h).2
  have h2 : (p, true) ≠ (q, true) := fun h ↦ hpq (Prod.mk.inj h).1
  have h3 : (-p, false) ≠ (-q, false) := fun h ↦ hpq (neg_inj.mp (Prod.mk.inj h).1)
  have h4 : (-p, false) ≠ (q, true) := fun h ↦ by cases (Prod.mk.inj h).2
  rw [pairAnnihilate_def, commOp_sub_left, commOp_sub_left, commOp_one_left, zero_sub,
    commOp_comp_right, commOp_comp_right, comm_numOp_annihilate_ne h1, comm_numOp_annihilate_ne h2,
    comm_numOp_annihilate_ne h3, comm_numOp_annihilate_ne h4]
  simp

private lemma comm_pairNumOp_pairCreate_self (p : Fin 3 → ℤ) :
    commOp ((1 : FockSpace →L[ℂ] FockSpace) - numOp (p, true) - numOp (-p, false))
      (pairCreate p) = (-2 : ℂ) • pairCreate p := by
  have h12 : (p, true) ≠ (-p, false) := fun h ↦ by cases (Prod.mk.inj h).2
  have h21 : (-p, false) ≠ (p, true) := fun h ↦ by cases (Prod.mk.inj h).2
  rw [pairCreate_eq_comp, commOp_sub_left, commOp_sub_left, commOp_one_left, zero_sub,
    commOp_comp_right, commOp_comp_right, comm_numOp_create_self, comm_numOp_create_ne h12,
    comm_numOp_create_ne h21, comm_numOp_create_self]
  simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero, zero_add]
  module

private lemma comm_pairNumOp_pairCreate_ne {p q : Fin 3 → ℤ} (hpq : p ≠ q) :
    commOp ((1 : FockSpace →L[ℂ] FockSpace) - numOp (p, true) - numOp (-p, false))
      (pairCreate q) = 0 := by
  have h1 : (p, true) ≠ (q, true) := fun h ↦ hpq (Prod.mk.inj h).1
  have h2 : (p, true) ≠ (-q, false) := fun h ↦ by cases (Prod.mk.inj h).2
  have h3 : (-p, false) ≠ (q, true) := fun h ↦ by cases (Prod.mk.inj h).2
  have h4 : (-p, false) ≠ (-q, false) := fun h ↦ hpq (neg_inj.mp (Prod.mk.inj h).1)
  rw [pairCreate_eq_comp, commOp_sub_left, commOp_sub_left, commOp_one_left, zero_sub,
    commOp_comp_right, commOp_comp_right, comm_numOp_create_ne h1, comm_numOp_create_ne h2,
    comm_numOp_create_ne h3, comm_numOp_create_ne h4]
  simp

/-- Abstract Hilbert-space double-commutator estimate for `H = T + W` and
`A = α • Z + star α • Z^*`, avoiding `lp` subtype unfolding during norm bounds. -/
private lemma norm_double_comm_abstract
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (T W Z : H →L[ℂ] H)
    (b Δ : ι → H →L[ℂ] H) (ε : ι → ℝ) (c : ℝ) (hc : 0 < c) {α : ℂ} (hα : ‖α‖ ≤ 1 / 2)
    (hZ : Z = (c : ℂ) • ∑ n ∈ s, b n) (hZ_adj : Z.adjoint = (c : ℂ) • ∑ n ∈ s, (b n).adjoint)
    (hW : W = -(((c⁻¹ : ℝ) : ℂ) • (Z.adjoint ∘L Z)))
    (hZZ : commOp Z Z.adjoint = (((c ^ 2 : ℝ) : ℂ)) • ∑ n ∈ s, Δ n)
    (hTb : ∀ n ∈ s, commOp T (b n) = ((-2 * ε n : ℝ) : ℂ) • b n)
    (hTb_adj : ∀ n ∈ s, commOp T (b n).adjoint = ((2 * ε n : ℝ) : ℂ) • (b n).adjoint)
    (hbb : ∀ n m, commOp (b n) (b m) = 0)
    (hbb_adj : ∀ n m, commOp (b n).adjoint (b m).adjoint = 0)
    (hbb_cross : ∀ n ∈ s, ∀ m ∈ s, commOp (b n) (b m).adjoint = if n = m then Δ n else 0)
    (hΔb : ∀ p ∈ s, ∀ q ∈ s, commOp (Δ p) (b q) = if p = q then (2 : ℂ) • b p else 0)
    (hΔb_adj : ∀ p ∈ s, ∀ q ∈ s,
      commOp (Δ p) (b q).adjoint = if p = q then (-2 : ℂ) • (b p).adjoint else 0)
    (hb_norm : ∀ n ∈ s, ‖b n‖ ≤ 1) (hΔ_norm : ∀ n ∈ s, ‖Δ n‖ ≤ 1) (hε_norm : ∀ n ∈ s, |ε n| ≤ 1) :
    let A := α • Z + star α • Z.adjoint
    let N := (s.card : ℝ)
    ‖commOp A (commOp (T + W) A)‖ ≤ c ^ 2 * N + (5 / 2) * c ^ 3 * N ^ 2 := by
  intro A N
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hstar_α : ‖star α‖ ≤ 1 / 2 := by simpa using hα
  have hb_adj_norm : ∀ n ∈ s, ‖(b n).adjoint‖ ≤ 1 := fun n hn ↦ by
    rw [LinearIsometryEquiv.norm_map]; exact hb_norm n hn
  have hZ_norm : ‖Z‖ ≤ c * N := by
    rw [hZ, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_of_lt hc)]
    exact mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans ((Finset.sum_le_sum hb_norm).trans (by simp [N]))) (le_of_lt hc)
  have hZadj_norm : ‖Z.adjoint‖ ≤ c * N := by rw [LinearIsometryEquiv.norm_map]; exact hZ_norm
  have hC_norm : ‖commOp Z Z.adjoint‖ ≤ c ^ 2 * N := by
    rw [hZZ, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg c)]
    exact mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans ((Finset.sum_le_sum hΔ_norm).trans (by simp [N]))) (sq_nonneg c)
  have hTA : commOp T A =
      ((2 : ℂ) * (c : ℂ)) • ∑ n ∈ s, ((ε n : ℝ) : ℂ) • (star α • (b n).adjoint - α • b n) := by
    dsimp [A]; rw [hZ_adj, hZ, commOp_add_right, commOp_smul_right, commOp_smul_right,
      commOp_smul_right, commOp_smul_right, commOp_sum_right, commOp_sum_right, ← smul_smul]
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [hTb n hn, hTb_adj n hn]; push_cast; module
  have hATA : commOp A (commOp T A) =
      ((4 : ℂ) * α * star α * (((c ^ 2 : ℝ) : ℂ))) • ∑ n ∈ s, ((ε n : ℝ) : ℂ) • Δ n := by
    rw [hTA]; dsimp [A]; rw [hZ_adj, hZ, commOp_smul_right, commOp_add_left,
      commOp_smul_left, commOp_smul_left, commOp_smul_left, commOp_smul_left,
      commOp_sum_left, commOp_sum_left]
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    have hinner :
        ∑ m ∈ s,
          (α • ((c : ℂ) • commOp (b m) (∑ n ∈ s, ((ε n : ℝ) : ℂ) •
            (star α • (b n).adjoint - α • b n))) +
           star α • ((c : ℂ) • commOp (b m).adjoint (∑ n ∈ s, ((ε n : ℝ) : ℂ) •
            (star α • (b n).adjoint - α • b n)))) =
        ∑ n ∈ s, ((2 : ℂ) * α * star α * (c : ℂ)) • (((ε n : ℝ) : ℂ) • Δ n) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [commOp_sum_right, commOp_sum_right, Finset.sum_eq_single m, Finset.sum_eq_single m]
      · rw [commOp_smul_right, commOp_smul_right, commOp_sub_right, commOp_sub_right,
          commOp_smul_right, commOp_smul_right, commOp_smul_right, commOp_smul_right,
          hbb m m, hbb_adj m m, commOp_antisymm (b m) (b m).adjoint, hbb_cross m hm m hm]
        simp only [↓reduceIte]; module
      · intro n hn hnm
        rw [commOp_smul_right, commOp_sub_right, commOp_smul_right, commOp_smul_right,
          hbb_adj m n, commOp_antisymm (b n) (b m).adjoint, hbb_cross n hn m hm,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnm)]; simp
      · intro hm'; exact absurd hm hm'
      · intro n hn hnm
        rw [commOp_smul_right, commOp_sub_right, commOp_smul_right, commOp_smul_right,
          hbb m n, hbb_cross m hm n hn,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hnm)]; simp
      · intro hm'; exact absurd hm hm'
    have hinner' :
        ∑ m ∈ s,
          (α • ((c : ℂ) • commOp (b m) (∑ n ∈ s, (ε n : ℝ) •
            ((starRingEnd ℂ) α • (b n).adjoint - α • b n))) +
           (starRingEnd ℂ) α • ((c : ℂ) • commOp (b m).adjoint (∑ n ∈ s, (ε n : ℝ) •
            ((starRingEnd ℂ) α • (b n).adjoint - α • b n)))) =
        ∑ n ∈ s, ((2 : ℂ) * α * (starRingEnd ℂ) α * (c : ℂ)) • ((ε n : ℝ) • Δ n) := by
      simpa only [Complex.star_def, Complex.coe_smul] using hinner
    rw [← Finset.smul_sum, hinner', Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smul_smul]; congr 1; push_cast; ring
  have hATA_norm : ‖commOp A (commOp T A)‖ ≤ c ^ 2 * N := by
    rw [hATA, norm_smul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg c)]
    have hcoeff : 4 * ‖α‖ * ‖star α‖ * c ^ 2 ≤ c ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg c)
        (by nlinarith [norm_nonneg α, norm_nonneg (star α), hα, hstar_α])
    have hsum_le : ∑ n ∈ s, ‖((ε n : ℝ) : ℂ) • Δ n‖ ≤ ∑ _n ∈ s, (1 : ℝ) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (hε_norm n hn) (hΔ_norm n hn) (norm_nonneg _) zero_le_one).trans
        (by norm_num)
    exact mul_le_mul hcoeff ((norm_sum_le _ _).trans (hsum_le.trans (by simp [N])))
      (norm_nonneg _) (sq_nonneg c)
  have hWZ : commOp W Z = ((c⁻¹ : ℝ) : ℂ) • (commOp Z Z.adjoint ∘L Z) := by
    rw [hW, commOp_neg_left, commOp_smul_left, commOp_comp_left, commOp_self,
      ContinuousLinearMap.comp_zero, zero_add, commOp_antisymm Z Z.adjoint,
      ContinuousLinearMap.neg_comp, smul_neg, neg_neg]
  have hWZ_adj : commOp W Z.adjoint = -(((c⁻¹ : ℝ) : ℂ) • (Z.adjoint ∘L commOp Z Z.adjoint)) := by
    rw [hW, commOp_neg_left, commOp_smul_left, commOp_comp_left, commOp_self,
      ContinuousLinearMap.zero_comp, add_zero]
  have hWA : commOp W A = ((c⁻¹ : ℝ) : ℂ) •
      (α • (commOp Z Z.adjoint ∘L Z) - star α • (Z.adjoint ∘L commOp Z Z.adjoint)) := by
    dsimp [A]; rw [commOp_add_right, commOp_smul_right, commOp_smul_right, hWZ, hWZ_adj, smul_neg]
    module
  have hAZ : commOp A Z = -(star α • commOp Z Z.adjoint) := by
    dsimp [A]; rw [commOp_add_left, commOp_smul_left, commOp_smul_left, commOp_self, smul_zero,
      zero_add, commOp_antisymm Z Z.adjoint, smul_neg]
  have hAZ_adj : commOp A Z.adjoint = α • commOp Z Z.adjoint := by
    dsimp [A]; rw [commOp_add_left, commOp_smul_left, commOp_smul_left, commOp_self, smul_zero,
      add_zero]
  have hAC : commOp A (commOp Z Z.adjoint) =
      ((2 : ℂ) * (((c ^ 3 : ℝ) : ℂ))) • ∑ p ∈ s, (star α • (b p).adjoint - α • b p) := by
    dsimp [A]; rw [hZZ, hZ_adj, hZ, commOp_add_left, commOp_smul_left, commOp_smul_left,
      commOp_smul_left, commOp_smul_left, commOp_smul_right, commOp_smul_right, commOp_sum_right,
      commOp_sum_right]
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [commOp_sum_left, commOp_sum_left, Finset.sum_eq_single p, Finset.sum_eq_single p]
    · rw [commOp_antisymm (Δ p) (b p), commOp_antisymm (Δ p) (b p).adjoint,
        hΔb p hp p hp, hΔb_adj p hp p hp]
      simp only [↓reduceIte, smul_neg, smul_smul]; push_cast; module
    · intro q hq hqp
      rw [commOp_antisymm (Δ p) (b q).adjoint, hΔb_adj p hp q hq,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hqp)]; simp
    · intro hp'; exact absurd hp hp'
    · intro q hq hqp
      rw [commOp_antisymm (Δ p) (b q), hΔb p hp q hq,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hqp)]; simp
    · intro hp'; exact absurd hp hp'
  have hAC_norm : ‖commOp A (commOp Z Z.adjoint)‖ ≤ 2 * c ^ 3 * N := by
    rw [hAC, norm_smul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (le_of_lt hc) 3)]
    have hle : ∑ p ∈ s, ‖star α • (b p).adjoint - α • b p‖ ≤ ∑ _p ∈ s, (1 : ℝ) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      calc ‖star α • (b p).adjoint - α • b p‖
          ≤ ‖star α • (b p).adjoint‖ + ‖α • b p‖ := norm_sub_le _ _
        _ = ‖star α‖ * ‖(b p).adjoint‖ + ‖α‖ * ‖b p‖ := by simp only [norm_smul]
        _ ≤ (1 / 2) * 1 + (1 / 2) * 1 := add_le_add
            (mul_le_mul hstar_α (hb_adj_norm p hp) (norm_nonneg _) (by norm_num))
            (mul_le_mul hα (hb_norm p hp) (norm_nonneg _) (by norm_num))
        _ = 1 := by norm_num
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (hle.trans (by simp [N])))
      (by positivity)
  have hAWA_norm : ‖commOp A (commOp W A)‖ ≤ (5 / 2) * c ^ 3 * N ^ 2 := by
    rw [hWA, commOp_smul_right, commOp_sub_right, commOp_smul_right, commOp_smul_right,
      commOp_comp_right, commOp_comp_right, hAZ, hAZ_adj, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    set C := commOp Z Z.adjoint
    have hrew :
        α • (C ∘L (-(star α • C)) + commOp A C ∘L Z) -
          star α • (Z.adjoint ∘L commOp A C + (α • C) ∘L C) =
        α • (commOp A C ∘L Z) - star α • (Z.adjoint ∘L commOp A C) -
          ((2 : ℂ) * α * star α) • (C ∘L C) := by
      simp only [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.smul_comp]; module
    have hbrack :
        ‖α • (C ∘L (-(star α • C)) + commOp A C ∘L Z) -
          star α • (Z.adjoint ∘L commOp A C + (α • C) ∘L C)‖ ≤ (5 / 2) * c ^ 4 * N ^ 2 := by
      rw [hrew]
      have h1 := norm_sub_le (α • (commOp A C ∘L Z) - star α • (Z.adjoint ∘L commOp A C))
        (((2 : ℂ) * α * star α) • (C ∘L C))
      have h2 := norm_sub_le (α • (commOp A C ∘L Z)) (star α • (Z.adjoint ∘L commOp A C))
      simp only [norm_smul, norm_mul, Complex.norm_ofNat] at h1 h2
      calc ‖α • (commOp A C ∘L Z) - star α • (Z.adjoint ∘L commOp A C) -
              ((2 : ℂ) * α * star α) • (C ∘L C)‖
          ≤ ‖α‖ * ‖commOp A C ∘L Z‖ + ‖star α‖ * ‖Z.adjoint ∘L commOp A C‖ +
              2 * ‖α‖ * ‖star α‖ * ‖C ∘L C‖ := by linarith
        _ ≤ ‖α‖ * (‖commOp A C‖ * ‖Z‖) + ‖star α‖ * (‖Z.adjoint‖ * ‖commOp A C‖) +
              2 * ‖α‖ * ‖star α‖ * (‖C‖ * ‖C‖) := by
            gcongr <;> exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (1 / 2) * ((2 * c ^ 3 * N) * (c * N)) + (1 / 2) * ((c * N) * (2 * c ^ 3 * N)) +
              2 * (1 / 2) * (1 / 2) * ((c ^ 2 * N) * (c ^ 2 * N)) := by gcongr
        _ = (5 / 2) * c ^ 4 * N ^ 2 := by ring
    calc c⁻¹ * ‖α • (C ∘L (-(star α • C)) + commOp A C ∘L Z) -
            star α • (Z.adjoint ∘L commOp A C + (α • C) ∘L C)‖
        ≤ c⁻¹ * ((5 / 2) * c ^ 4 * N ^ 2) := mul_le_mul_of_nonneg_left hbrack (by positivity)
      _ = (5 / 2) * c ^ 3 * N ^ 2 := by
          have : c⁻¹ * ((5 / 2) * c ^ 4 * N ^ 2) = (5 / 2) * (c⁻¹ * c) * c ^ 3 * N ^ 2 := by ring
          rw [this, inv_mul_cancel₀ hc_ne]; ring
  rw [commOp_add_left T W A, commOp_add_right]
  exact (norm_add_le _ _).trans (add_le_add hATA_norm hAWA_norm)

/-- Double commutator bound `‖[X, [H, X]]‖ + ‖[Y, [H, Y]]‖ ≤ 7(c^2 N + c^3 N^2)` (Lemma 4.2, eq.
`eq:double-commutator`). -/
theorem norm_double_comm_bcsHamTrunc_le {L μ g M : ℝ}
    (hL : 0 < L) (hμ : 1 < μ) (hg : 0 < g) (hM : μ + 1 ≤ M) :
    let H := bcsHamTrunc L μ g M
    let X := pairFieldRe L μ g
    let Y := pairFieldIm L μ g
    let c := g / (Real.sqrt μ * L ^ 3)
    let N := ((shellFinset L μ).card : ℝ)
    ‖comm X (comm H X)‖ + ‖comm Y (comm H Y)‖ ≤ 7 * (c ^ 2 * N + c ^ 3 * N ^ 2) := by
  intro H X Y c N
  have hc_pos : 0 < c := by positivity
  have hH : H = kineticTrunc L μ M + interactionOp L μ g := bcsHamTrunc_def L μ g M
  have hW : interactionOp L μ g =
      -(((c⁻¹ : ℝ) : ℂ) • ((pairFieldZ L μ g).adjoint ∘L pairFieldZ L μ g)) := by
    rw [interactionOp_def]; congr 3; dsimp [c]; rw [inv_div]
  have hstep : ∀ {α : ℂ}, ‖α‖ ≤ 1 / 2 →
      ‖commOp (α • pairFieldZ L μ g + star α • (pairFieldZ L μ g).adjoint)
        (commOp H (α • pairFieldZ L μ g + star α • (pairFieldZ L μ g).adjoint))‖ ≤
        c ^ 2 * N + (5 / 2) * c ^ 3 * N ^ 2 := by
    intro α hα
    rw [hH]
    exact norm_double_comm_abstract (shellFinset L μ) (kineticTrunc L μ M) (interactionOp L μ g)
      (pairFieldZ L μ g) pairAnnihilate
      (fun n ↦ (1 : FockSpace →L[ℂ] FockSpace) - numOp (n, true) - numOp (-n, false))
      (modeEnergy L μ) c hc_pos hα (pairFieldZ_def L μ g) (pairFieldZ_adjoint_eq L μ g) hW
      (comm_pairFieldZ_adjoint hL hμ)
      (fun n hn ↦ comm_kineticTrunc_pairAnnihilate hL hμ hn hM)
      (fun n hn ↦ comm_kineticTrunc_pairCreate hL hμ hn hM)
      (fun n m ↦ sub_eq_zero.mpr (pairAnnihilate_comm n m).eq)
      (fun n m ↦ sub_eq_zero.mpr (pairCreate_comm n m).eq)
      (fun n hn m hm ↦ by
        by_cases hnm : n = m
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnm h)]; subst hnm
          exact pairAnnihilate_pairCreate_comm_self hL hμ hn
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnm)]
          exact sub_eq_zero.mpr (pairAnnihilate_pairCreate_comm_ne hL hμ hn hm hnm).eq)
      (fun p _ q _ ↦ by
        by_cases hpq : p = q
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpq h)]; subst hpq
          exact comm_pairNumOp_pairAnnihilate_self p
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpq)]
          exact comm_pairNumOp_pairAnnihilate_ne hpq)
      (fun p _ q _ ↦ by
        by_cases hpq : p = q
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpq h)]; subst hpq
          exact comm_pairNumOp_pairCreate_self p
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpq)]
          exact comm_pairNumOp_pairCreate_ne hpq)
      (fun n _ ↦ norm_pairAnnihilate_le n) (fun n _ ↦ norm_one_sub_pair_numOp_le n)
      (fun n hn ↦ (mem_shellFinset_iff hL).mp hn)
  have hX_eq : X = ((1 / 2 : ℝ) : ℂ) • pairFieldZ L μ g +
      star ((1 / 2 : ℝ) : ℂ) • (pairFieldZ L μ g).adjoint := by
    change pairFieldRe L μ g = _
    rw [pairFieldRe, smul_add, Complex.star_def, Complex.conj_ofReal]
  have hY_eq : Y = (-Complex.I / 2 : ℂ) • pairFieldZ L μ g +
      star (-Complex.I / 2 : ℂ) • (pairFieldZ L μ g).adjoint := by
    change pairFieldIm L μ g = _
    rw [pairFieldIm, smul_sub, sub_eq_add_neg]; congr 1; rw [← neg_smul]; congr 1
    simp only [star_div₀, star_neg, Complex.star_def, Complex.conj_I, star_ofNat]; ring
  have hαX : ‖((1 / 2 : ℝ) : ℂ)‖ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have hαY : ‖(-Complex.I / 2 : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat]
  have hX_norm : ‖comm X (comm H X)‖ ≤ c ^ 2 * N + (5 / 2) * c ^ 3 * N ^ 2 := by
    change ‖commOp X (commOp H X)‖ ≤ _; rw [hX_eq]; exact hstep hαX
  have hY_norm : ‖comm Y (comm H Y)‖ ≤ c ^ 2 * N + (5 / 2) * c ^ 3 * N ^ 2 := by
    change ‖commOp Y (commOp H Y)‖ ≤ _; rw [hY_eq]; exact hstep hαY
  have h1 : 0 ≤ c ^ 2 * N := mul_nonneg (sq_nonneg c) (Nat.cast_nonneg _)
  have h2 : 0 ≤ c ^ 3 * N ^ 2 := mul_nonneg (pow_nonneg (le_of_lt hc_pos) 3) (sq_nonneg N)
  linarith [add_le_add hX_norm hY_norm]

end Papers.arxiv_2609_04060
