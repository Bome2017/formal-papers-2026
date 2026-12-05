module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Yuan Li, "Quantum bootstrap product
   codes", arXiv:2601.22363 (v1), https://arxiv.org/abs/2601.22363. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22363.BootstrapFork

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Künneth Contracting Homotopy and Tensor-Product Homology

Formalizes the local and global contracting homotopy and the Künneth theorem for tensor products of
classical binary linear codes (`arXiv:2601.22363v1`):

1. **Local contracting homotopy (`localProj`, `localHomotopy`)**:
   chain homotopy `δ_ext ∘ h + h ∘ δ_ext = id - π` on `LocalSpace Bit Check` induced by a
   complementary decomposition `D : C.Decomp`.
2. **Global contracting homotopy (`tpHomologyProj`, `tpHomotopy`)**:
   global tensor-product homotopy `∂^{TP} ∘ H + H ∘ ∂^{TP} = id - Π` raising chain degree by `1`.
3. **Künneth theorem (`tpHomology_kunneth_equiv`, `finrank_tpHomology_kunneth`)**:
   exact linear equivalence `H_q(C^{TP}) ≃ ⨁_{|S|=q} (⊗_{i∈S} ker δ_i) ⊗ (⊗_{j∉S} coker δ_j)`,
   dimension formula, and specialization `dim H_q((C^{1D})^p) = Nat.choose p q`.

## Main declarations

* `Papers.arxiv_2601_22363.localProj`, `localHomotopy`, `localHomotopy_eq`.
* `Papers.arxiv_2601_22363.tpHomologyProj`, `tpHomotopyTerm`, `tpHomotopy`,
  `tpBoundaryMap_comp_tpHomotopy_add`, `tpHomotopy_mem_tpChainGroup`.
* `Papers.arxiv_2601_22363.tpDiffDown`, `tpDiffUp`, `tpHomology`, `KunnethSector`,
  `tpHomology_kunneth_equiv`, `finrank_tpHomology_kunneth`, `finrank_tpHomology_rep1D`.

## Source correspondence

* `QBP20260129.tex:182, 232-247`: Künneth formula for `C^{TP}` and constant code dimension
  `Nat.choose p q` of `p`-D HGP codes built from `C^{1D}`.
-/

public section

namespace Papers.arxiv_2601_22363

open Finset Module PiTensorProduct
open scoped TensorProduct

/-! ### 1. Local Contracting Homotopy -/

section KunnethHomotopy

section LocalHomotopy

variable {Bit Check : Type*} {C : ClassicalCode Bit Check}

/-- Local projection `π : LocalSpace → LocalSpace` onto `ker δ ⊕ Q` induced by `D : C.Decomp`. -/
noncomputable def localProj (D : C.Decomp) :
    LocalSpace Bit Check →ₗ[ZMod 2] LocalSpace Bit Check :=
  (C.codeSubspace.projection D.W D.isCompl_W).prodMap
    (D.Q.projection C.syndromeImage D.isCompl_Q.symm)

@[simp, grind =]
theorem localProj_apply (D : C.Decomp) (b : Bit → ZMod 2) (c : Check → ZMod 2) :
    localProj D (b, c) =
      (C.codeSubspace.projection D.W D.isCompl_W b,
        D.Q.projection C.syndromeImage D.isCompl_Q.symm c) := (rfl)

@[simp]
theorem localProj_comp_localProj (D : C.Decomp) :
    (localProj D).comp (localProj D) = localProj D :=
  LinearMap.ext fun ⟨_, _⟩ ↦ by simp [Submodule.projection_apply_of_mem_left]

@[simp]
theorem extDiff_comp_localProj (D : C.Decomp) : (extDiff C).comp (localProj D) = 0 :=
  LinearMap.ext fun ⟨b, _⟩ ↦ by
    simp [((ClassicalCode.mem_codeSubspace_iff C _).mp
      (Submodule.projection_apply_mem D.isCompl_W b))]

@[simp]
theorem localProj_comp_extDiff (D : C.Decomp) : (localProj D).comp (extDiff C) = 0 :=
  LinearMap.ext fun ⟨b, _⟩ ↦ by
    simp [(Submodule.projection_apply_eq_zero_iff D.isCompl_Q.symm).mpr
      (by rw [ClassicalCode.syndromeImage_def]; exact ⟨b, rfl⟩)]

/-- Local contracting homotopy `h : (b, c) ↦ (isoRange⁻¹ (projR c), 0)`. -/
noncomputable def localHomotopy (D : C.Decomp) :
    LocalSpace Bit Check →ₗ[ZMod 2] LocalSpace Bit Check :=
  (LinearMap.inl (ZMod 2) (Bit → ZMod 2) (Check → ZMod 2)).comp (D.W.subtype.comp
    (D.isoRange.symm.toLinearMap.comp ((C.syndromeImage.projectionOnto D.Q D.isCompl_Q).comp
      (LinearMap.snd (ZMod 2) (Bit → ZMod 2) (Check → ZMod 2)))))

@[simp, grind =]
theorem localHomotopy_apply (D : C.Decomp) (b : Bit → ZMod 2) (c : Check → ZMod 2) :
    localHomotopy D (b, c) =
      ((D.isoRange.symm (C.syndromeImage.projectionOnto D.Q D.isCompl_Q c) : Bit → ZMod 2),
        0) := (rfl)

@[simp]
theorem localHomotopy_snd (D : C.Decomp) (v : LocalSpace Bit Check) :
    (localHomotopy D v).2 = 0 := (rfl)

/-- Local contracting homotopy identity: `δ_ext ∘ h + h ∘ δ_ext = id - π`. -/
theorem localHomotopy_eq (D : C.Decomp) :
    (extDiff C).comp (localHomotopy D) + (localHomotopy D).comp (extDiff C) =
      LinearMap.id - localProj D := LinearMap.ext fun ⟨b, c⟩ ↦ by
  have hmem : C.δ b ∈ C.syndromeImage := by rw [ClassicalCode.syndromeImage_def]; exact ⟨b, rfl⟩
  have hsub : C.syndromeImage.projectionOnto D.Q D.isCompl_Q (C.δ b) = D.isoRange
      ⟨D.W.projection C.codeSubspace D.isCompl_W.symm b,
        Submodule.projection_apply_mem D.isCompl_W.symm b⟩ := Subtype.ext <| by
    rw [Submodule.coe_projectionOnto_apply, Submodule.projection_apply_of_mem_left D.isCompl_Q hmem,
      ClassicalCode.Decomp.isoRange_apply]
    have hδ := congrArg C.δ (Submodule.projection_add_projection_eq_self D.isCompl_W b)
    rw [map_add, (ClassicalCode.mem_codeSubspace_iff C _).mp
      (Submodule.projection_apply_mem D.isCompl_W b), zero_add] at hδ
    exact hδ.symm
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    localHomotopy_apply, extDiff_apply, localProj_apply, ClassicalCode.Decomp.δ_isoRange_symm,
    Submodule.coe_projectionOnto_apply, hsub, LinearEquiv.symm_apply_apply, Prod.mk_add_mk,
    add_zero, zero_add]
  ext i
  · exact congrFun (eq_sub_of_add_eq' (Submodule.projection_add_projection_eq_self D.isCompl_W b)) i
  · exact congrFun (eq_sub_of_add_eq (Submodule.projection_add_projection_eq_self D.isCompl_Q c)) i

@[simp]
theorem localHomotopy_comp_extDiff_comp_localHomotopy (D : C.Decomp) :
    (localHomotopy D).comp ((extDiff C).comp (localHomotopy D)) = localHomotopy D :=
  LinearMap.ext fun ⟨_, c⟩ ↦ by
    simp only [LinearMap.comp_apply, localHomotopy_apply, extDiff_apply,
      ClassicalCode.Decomp.δ_isoRange_symm, Submodule.coe_projectionOnto_apply]
    congr 3
    exact Subtype.ext (Submodule.projection_apply_of_mem_left D.isCompl_Q
      (Submodule.projection_apply_mem D.isCompl_Q c))

end LocalHomotopy

/-! ### 2. Global Contracting Homotopy -/

section GlobalHomotopy

variable {p : ℕ} {Bit Check : Fin p → Type*} {C : Π i : Fin p, ClassicalCode (Bit i) (Check i)}

private lemma tprod_eq_zero_of {R ι : Type*} [CommSemiring R] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] {f : Π i, M i} {k : ι} (hk : f k = 0) :
    (⨂ₜ[R] i, f i) = 0 := by
  classical
  rw [show f = Function.update f k 0 from funext fun i ↦
    if hik : i = k then by subst hik; simp [hk] else by simp [hik],
    (PiTensorProduct.tprod R).map_update_zero]

private lemma piMap_eq_zero_of {M N : Fin p → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module (ZMod 2) (M i)] [∀ i, AddCommMonoid (N i)] [∀ i, Module (ZMod 2) (N i)]
    (f : Π i : Fin p, M i →ₗ[ZMod 2] N i) {j : Fin p} (hj : f j = 0) :
    PiTensorProduct.map f = 0 :=
  PiTensorProduct.ext (MultilinearMap.ext fun _ ↦
    by simpa using tprod_eq_zero_of (R := ZMod 2) (k := j) (by simp [hj]))

/-- Global homology projector `Π = ⨂_i π_i` on `GlobalSpace Bit Check`. -/
noncomputable def tpHomologyProj (D : Π i : Fin p, (C i).Decomp) :
    GlobalSpace Bit Check →ₗ[ZMod 2] GlobalSpace Bit Check :=
  PiTensorProduct.map fun i ↦ localProj (D i)

@[simp]
theorem tpHomologyProj_tprod (D : Π i : Fin p, (C i).Decomp)
    (v : Π i : Fin p, LocalSpace (Bit i) (Check i)) :
    tpHomologyProj D (⨂ₜ[ZMod 2] i, v i) = ⨂ₜ[ZMod 2] i, localProj (D i) (v i) :=
  PiTensorProduct.map_tprod _ v

@[simp]
theorem tpHomologyProj_comp_self (D : Π i : Fin p, (C i).Decomp) :
    (tpHomologyProj D).comp (tpHomologyProj D) = tpHomologyProj D := by
  rw [tpHomologyProj, ← PiTensorProduct.map_comp]
  exact congrArg PiTensorProduct.map (funext fun i ↦ localProj_comp_localProj (D i))

@[simp]
theorem tpBoundaryMap_comp_tpHomologyProj (D : Π i : Fin p, (C i).Decomp) :
    (tpBoundaryMap C).comp (tpHomologyProj D) = 0 := by
  classical
  rw [tpBoundaryMap_def, tpBoundaryPoly_eq_sum_delta, map_sum, ← Module.End.mul_eq_comp,
    Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Module.End.mul_eq_comp, polyRep_delta, monomialOp_def, tpHomologyProj,
    ← PiTensorProduct.map_comp]
  exact piMap_eq_zero_of _ (j := i) (by simp)

/-- `j`-th term `(⨂_{i < j} π_i) ⊗ h_j ⊗ (⨂_{i > j} id)` of the Künneth homotopy. -/
noncomputable def tpHomotopyTerm (D : Π i : Fin p, (C i).Decomp) (j : Fin p) :
    GlobalSpace Bit Check →ₗ[ZMod 2] GlobalSpace Bit Check :=
  PiTensorProduct.map fun i ↦
    if i < j then localProj (D i) else if i = j then localHomotopy (D i) else LinearMap.id

/-- Global contracting homotopy `H = ∑ j, (⨂_{i < j} π_i) ⊗ h_j ⊗ (⨂_{i > j} id)`. -/
noncomputable def tpHomotopy (D : Π i : Fin p, (C i).Decomp) :
    GlobalSpace Bit Check →ₗ[ZMod 2] GlobalSpace Bit Check :=
  ∑ j : Fin p, tpHomotopyTerm D j

private noncomputable def tpPrefixProj (D : Π i : Fin p, (C i).Decomp) (m : ℕ) :
    GlobalSpace Bit Check →ₗ[ZMod 2] GlobalSpace Bit Check :=
  PiTensorProduct.map fun i ↦ if i.1 < m then localProj (D i) else LinearMap.id

private lemma mon_comp_term_eq (D : Π i : Fin p, (C i).Decomp) (j : Fin p) :
    (monomialOp C {j}).comp (tpHomotopyTerm D j) +
      (tpHomotopyTerm D j).comp (monomialOp C {j}) =
      tpPrefixProj D j.1 - tpPrefixProj D (j.1 + 1) := by
  classical
  refine PiTensorProduct.ext (MultilinearMap.ext fun v ↦ ?_)
  let g := fun k ↦ if k < j then localProj (D k) (v k) else v k
  have hupd (f : Π k : Fin p, LocalSpace (Bit k) (Check k) →ₗ[ZMod 2] LocalSpace (Bit k) (Check k))
      (hf : ∀ k ≠ j, f k = if k < j then localProj (D k) else LinearMap.id) :
      PiTensorProduct.map f (⨂ₜ[ZMod 2] k, v k) =
        ⨂ₜ[ZMod 2] k, Function.update g j (f j (v j)) k := by
    rw [PiTensorProduct.map_tprod]
    congr 1
    funext k
    by_cases hkj : k = j
    · subst hkj; simp
    · by_cases hlt : k < j <;> simp [g, hkj, hf k hkj, hlt]
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply, LinearMap.sub_apply,
    monomialOp_def, tpHomotopyTerm, tpPrefixProj, ← PiTensorProduct.map_comp]
  rw [hupd _ (fun k hk ↦ by by_cases h : k < j <;> simp [hk, h]),
    hupd _ (fun k hk ↦ by by_cases h : k < j <;> simp [hk, h]),
    hupd _ (fun k _ ↦ by by_cases h : k < j <;> simp [h, Fin.val_fin_lt]),
    hupd _ (fun k hk ↦ by
      have hlt : k.1 < j.1 + 1 ↔ k < j := by
        rw [Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.val_fin_lt, or_iff_left (Fin.val_ne_of_ne hk)]
      by_cases h : k < j <;> simp [hlt, h]),
    ← (PiTensorProduct.tprod (ZMod 2)).map_update_add,
    ← (PiTensorProduct.tprod (ZMod 2)).map_update_sub]
  congr 2
  simpa [Finset.mem_singleton, lt_self_iff_false, Nat.lt_succ_self] using
    LinearMap.congr_fun (localHomotopy_eq (D j)) (v j)

/-- **Global contracting homotopy identity**: `∂^{TP} ∘ H + H ∘ ∂^{TP} = id - Π`. -/
theorem tpBoundaryMap_comp_tpHomotopy_add (D : Π i : Fin p, (C i).Decomp) :
    (tpBoundaryMap C).comp (tpHomotopy D) + (tpHomotopy D).comp (tpBoundaryMap C) =
      LinearMap.id - tpHomologyProj D := by
  have hcomm : (tpBoundaryMap C).comp (tpHomotopy D) + (tpHomotopy D).comp (tpBoundaryMap C) =
      ∑ i : Fin p, ∑ j : Fin p, ((monomialOp C {i}).comp (tpHomotopyTerm D j) +
        (tpHomotopyTerm D j).comp (monomialOp C {i})) := LinearMap.ext fun v ↦ by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply, tpBoundaryMap_def,
      tpBoundaryPoly_eq_sum_delta, map_sum, polyRep_delta, tpHomotopy]
    rw [Finset.sum_comm (f := fun j i ↦ monomialOp C {i} (tpHomotopyTerm D j v)),
      ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
  have hdiag (i : Fin p) : (∑ j : Fin p, ((monomialOp C {i}).comp (tpHomotopyTerm D j) +
      (tpHomotopyTerm D j).comp (monomialOp C {i}))) =
      tpPrefixProj D i.1 - tpPrefixProj D (i.1 + 1) := by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i) h)]
    · exact mon_comp_term_eq D i
    · rcases lt_trichotomy i j with hij | rfl | hji'
      · rw [monomialOp_def, tpHomotopyTerm, ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp,
          piMap_eq_zero_of _ (j := i) (by simp [hij]),
          piMap_eq_zero_of _ (j := i) (by simp [hij]), add_zero]
      · exact absurd rfl hji
      · have heq : (monomialOp C {i}).comp (tpHomotopyTerm D j) =
            (tpHomotopyTerm D j).comp (monomialOp C {i}) := by
          rw [monomialOp_def, tpHomotopyTerm, ← PiTensorProduct.map_comp,
            ← PiTensorProduct.map_comp]
          exact congrArg PiTensorProduct.map (funext fun k ↦ by
            by_cases hki : k = i <;> simp [hki, not_lt.mpr hji'.le, hji'.ne'])
        rw [heq]
        ext x
        simp [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide]
  rw [hcomm]
  simp_rw [hdiag,
    Fin.sum_univ_eq_sum_range (fun k ↦ tpPrefixProj D k - tpPrefixProj D (k + 1)) p,
    Finset.sum_range_sub' (tpPrefixProj D) p]
  rw [show tpPrefixProj D 0 = LinearMap.id from by simp [tpPrefixProj, PiTensorProduct.map_id],
    show tpPrefixProj D p = tpHomologyProj D from
      congrArg PiTensorProduct.map (funext fun i ↦ by simp [i.2])]

/-- `tpHomotopy D` maps `tpChainGroup Bit Check q` into `tpChainGroup Bit Check (q + 1)`. -/
theorem tpHomotopy_mem_tpChainGroup [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (D : Π i : Fin p, (C i).Decomp) (q : ℕ) {v : GlobalSpace Bit Check}
    (hv : v ∈ tpChainGroup Bit Check q) : tpHomotopy D v ∈ tpChainGroup Bit Check (q + 1) := by
  classical
  refine (show tpChainGroup Bit Check q ≤
      (tpChainGroup Bit Check (q + 1)).comap (tpHomotopy D) from ?_) hv
  rw [tpChainGroup_def, Submodule.span_le]
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  change tpHomotopy D (globalBasis x) ∈ tpChainGroup Bit Check (q + 1)
  rw [tpHomotopy, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [globalBasis_apply, tpHomotopyTerm, PiTensorProduct.map_tprod]
  by_cases hj : j ∈ bitSupport x
  · obtain ⟨b, hxb⟩ := (mem_bitSupport_iff x j).mp hj
    rw [tprod_eq_zero_of (k := j) (by simp [hxb,
      Submodule.projectionOnto_apply_of_mem_right (D j).isCompl_Q (D j).Q.zero_mem])]
    exact Submodule.zero_mem _
  · rw [tpChainGroup_eq_iSup_sector]
    refine Submodule.mem_iSup_of_mem (insert j (bitSupport x)) (Submodule.mem_iSup_of_mem
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_insert_of_notMem hj, hx]⟩) (tprod_mem_sectorSubmodule _ _ ?_ ?_))
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hix
      · simp
      · obtain ⟨b, hxb⟩ := (mem_bitSupport_iff x i).mp hix
        have hij : i ≠ j := fun h ↦ hj (h ▸ hix)
        by_cases hlt : i < j <;> simp [hlt, hij, hxb]
    · intro k hk
      have hkj : k ≠ j := fun h ↦ hk (h ▸ Finset.mem_insert_self _ _)
      cases hxk : x k
      · exact absurd ((mem_bitSupport_iff x k).mpr ⟨_, hxk⟩)
          (fun h ↦ hk (Finset.mem_insert_of_mem h))
      · by_cases hlt : k < j <;> simp [hlt, hkj]

end GlobalHomotopy

/-! ### 3. Künneth Homology Isomorphism and Dimension Formula -/

section KunnethHomology

variable {p : ℕ} {Bit Check : Fin p → Type*}

/-- Boundary operator `∂_q^{TP} : C_q^{TP} → GlobalSpace`. -/
noncomputable def tpDiffDown [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (q : ℕ) :
    tpChainGroup Bit Check q →ₗ[ZMod 2] GlobalSpace Bit Check :=
  (tpBoundaryMap C).domRestrict (tpChainGroup Bit Check q)

/-- Incoming boundary operator `∂_{q+1}^{TP} : C_{q+1}^{TP} → C_q^{TP}`. -/
noncomputable def tpDiffUp [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (q : ℕ) :
    tpChainGroup Bit Check (q + 1) →ₗ[ZMod 2] tpChainGroup Bit Check q :=
  ((tpBoundaryMap C).domRestrict (tpChainGroup Bit Check (q + 1))).codRestrict
    (tpChainGroup Bit Check q) fun v ↦ tpBoundaryMap_mem_tpChainGroup C q v.2

/-- Evaluation of `tpDiffDown C q v`. -/
@[simp]
theorem tpDiffDown_apply [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (q : ℕ)
    (v : tpChainGroup Bit Check q) :
    tpDiffDown C q v = tpBoundaryMap C v.1 := (rfl)

/-- Coercion of `tpDiffUp C q v` into `GlobalSpace Bit Check`. -/
@[simp]
theorem coe_tpDiffUp_apply [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (q : ℕ)
    (v : tpChainGroup Bit Check (q + 1)) :
    (tpDiffUp C q v : GlobalSpace Bit Check) = tpBoundaryMap C v.1 := (rfl)

/-- Homology group `H_q(C^{TP}) = ker ∂_q^{TP} / im ∂_{q+1}^{TP}`. -/
noncomputable abbrev tpHomology [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (q : ℕ) : Type _ :=
  LinearMap.ker (tpDiffDown C q) ⧸
    (LinearMap.range (tpDiffUp C q)).comap (LinearMap.ker (tpDiffDown C q)).subtype

/-- Künneth summand `(⨂_{i ∈ S} ker δ_i) ⊗ (⨂_{j ∉ S} (C_0^j / im δ_j))` for sector `S`. -/
noncomputable abbrev KunnethSector (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    (S : Finset (Fin p)) : Type _ :=
  (⨂[ZMod 2] i : S, (C i.1).codeSubspace) ⊗[ZMod 2]
    (⨂[ZMod 2] j : ↥(Sᶜ), ((Check j.1 → ZMod 2) ⧸ (C j.1).syndromeImage))

section KunnethPrivate

variable {C : Π i : Fin p, ClassicalCode (Bit i) (Check i)}

private def sectorEquivIdx (S : Finset (Fin p)) : Fin p ≃ S ⊕ ↥(Sᶜ) where
  toFun k := if hk : k ∈ S then .inl ⟨k, hk⟩ else .inr ⟨k, Finset.mem_compl.mpr hk⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv k := by by_cases hk : k ∈ S <;> simp [hk]
  right_inv
    | .inl ⟨k, hk⟩ => by simp [hk]
    | .inr ⟨k, hk⟩ => by simp [Finset.mem_compl.mp hk]

private noncomputable def splitEquiv (Bit Check : Fin p → Type*) (S : Finset (Fin p)) :
    GlobalSpace Bit Check ≃ₗ[ZMod 2]
      (⨂[ZMod 2] i : S, LocalSpace (Bit i.1) (Check i.1)) ⊗[ZMod 2]
        (⨂[ZMod 2] j : ↥(Sᶜ), LocalSpace (Bit j.1) (Check j.1)) :=
  (PiTensorProduct.reindex (ZMod 2) _ (sectorEquivIdx S)).trans
    (PiTensorProduct.tmulEquivDep (ZMod 2) _).symm

private lemma splitEquiv_tprod (S : Finset (Fin p))
    (v : Π i : Fin p, LocalSpace (Bit i) (Check i)) :
    splitEquiv Bit Check S (⨂ₜ[ZMod 2] i, v i) =
      (⨂ₜ[ZMod 2] i : S, v i.1) ⊗ₜ[ZMod 2] (⨂ₜ[ZMod 2] j : ↥(Sᶜ), v j.1) := by
  simp [splitEquiv]; rfl

private lemma splitEquiv_symm_tmul (S : Finset (Fin p))
    (a : Π i : S, LocalSpace (Bit i.1) (Check i.1))
    (b : Π j : ↥(Sᶜ), LocalSpace (Bit j.1) (Check j.1)) :
    (splitEquiv Bit Check S).symm ((⨂ₜ[ZMod 2] i, a i) ⊗ₜ[ZMod 2] (⨂ₜ[ZMod 2] j, b j)) =
      ⨂ₜ[ZMod 2] k, if hk : k ∈ S then a ⟨k, hk⟩ else b ⟨k, Finset.mem_compl.mpr hk⟩ := by
  apply (splitEquiv Bit Check S).injective
  rw [LinearEquiv.apply_symm_apply, splitEquiv_tprod]
  congr 2 <;> funext i <;> [simp [i.2]; simp [Finset.mem_compl.mp i.2]]

private noncomputable def kunnethProjMap (D : Π i : Fin p, (C i).Decomp) (S : Finset (Fin p)) :
    GlobalSpace Bit Check →ₗ[ZMod 2] KunnethSector C S :=
  (TensorProduct.map
    (PiTensorProduct.map fun i : S ↦
      ((C i.1).codeSubspace.projectionOnto (D i.1).W (D i.1).isCompl_W).comp (LinearMap.fst _ _ _))
    (PiTensorProduct.map fun j : ↥(Sᶜ) ↦
      (C j.1).syndromeImage.mkQ.comp (LinearMap.snd _ _ _))).comp
    (splitEquiv Bit Check S).toLinearMap

private noncomputable def kunnethLiftMap (D : Π i : Fin p, (C i).Decomp) (S : Finset (Fin p)) :
    KunnethSector C S →ₗ[ZMod 2] GlobalSpace Bit Check :=
  (splitEquiv Bit Check S).symm.toLinearMap.comp (TensorProduct.map
    (PiTensorProduct.map fun i : S ↦ (LinearMap.inl _ _ _).comp (C i.1).codeSubspace.subtype)
    (PiTensorProduct.map fun j : ↥(Sᶜ) ↦ (LinearMap.inr _ _ _).comp ((Submodule.subtype _).comp
      ((C j.1).syndromeImage.quotientEquivOfIsCompl (D j.1).Q (D j.1).isCompl_Q).toLinearMap)))

private lemma kunnethProjMap_tprod (D : Π i : Fin p, (C i).Decomp) (S : Finset (Fin p))
    (v : Π i : Fin p, LocalSpace (Bit i) (Check i)) :
    kunnethProjMap D S (⨂ₜ[ZMod 2] i, v i) =
      (⨂ₜ[ZMod 2] i : S, (C i.1).codeSubspace.projectionOnto (D i.1).W (D i.1).isCompl_W
        (v i.1).1) ⊗ₜ[ZMod 2] (⨂ₜ[ZMod 2] j : ↥(Sᶜ), (C j.1).syndromeImage.mkQ (v j.1).2) := by
  simp [kunnethProjMap, splitEquiv_tprod]

private lemma kunnethLiftMap_tmul (D : Π i : Fin p, (C i).Decomp) (S : Finset (Fin p))
    (u : Π i : S, (C i.1).codeSubspace)
    (q : Π j : ↥(Sᶜ), (Check j.1 → ZMod 2) ⧸ (C j.1).syndromeImage) :
    kunnethLiftMap D S ((⨂ₜ[ZMod 2] i : S, u i) ⊗ₜ[ZMod 2] (⨂ₜ[ZMod 2] j : ↥(Sᶜ), q j)) =
      ⨂ₜ[ZMod 2] k, if hk : k ∈ S then ((u ⟨k, hk⟩ : Bit k → ZMod 2), 0) else
        (0, ((C k).syndromeImage.quotientEquivOfIsCompl (D k).Q (D k).isCompl_Q
          (q ⟨k, Finset.mem_compl.mpr hk⟩) : Check k → ZMod 2)) := by
  simp only [kunnethLiftMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.map_tmul, PiTensorProduct.map_tprod, LinearMap.inl_apply, LinearMap.inr_apply,
    Submodule.coe_subtype, splitEquiv_symm_tmul]

private lemma sectorTensor_ext {E : Type*} [AddCommMonoid E] [Module (ZMod 2) E]
    {ι₁ ι₂ : Type*} {M₁ : ι₁ → Type*} {M₂ : ι₂ → Type*}
    [∀ i, AddCommMonoid (M₁ i)] [∀ i, Module (ZMod 2) (M₁ i)]
    [∀ j, AddCommMonoid (M₂ j)] [∀ j, Module (ZMod 2) (M₂ j)]
    {f g : (⨂[ZMod 2] i, M₁ i) ⊗[ZMod 2] (⨂[ZMod 2] j, M₂ j) →ₗ[ZMod 2] E}
    (h : ∀ (u : Π i, M₁ i) (q : Π j, M₂ j),
      f ((⨂ₜ[ZMod 2] i, u i) ⊗ₜ[ZMod 2] (⨂ₜ[ZMod 2] j, q j)) =
        g ((⨂ₜ[ZMod 2] i, u i) ⊗ₜ[ZMod 2] (⨂ₜ[ZMod 2] j, q j))) : f = g := by
  refine TensorProduct.ext' fun x y ↦ ?_
  induction x using PiTensorProduct.induction_on with
  | smul_tprod _ u =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod _ q =>
      rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul, map_smul,
        map_smul, h u q]
    | add _ _ ih1 ih2 => simp only [TensorProduct.tmul_add, map_add, ih1, ih2]
  | add _ _ ih1 ih2 => simp only [TensorProduct.add_tmul, map_add, ih1, ih2]

private lemma kunnethLiftMap_mem_sector [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (D : Π i : Fin p, (C i).Decomp) (S : Finset (Fin p)) (z : KunnethSector C S) :
    kunnethLiftMap D S z ∈ sectorSubmodule Bit Check S := by
  have h0 : (sectorSubmodule Bit Check S).mkQ.comp (kunnethLiftMap D S) = 0 :=
    sectorTensor_ext fun u q ↦ by
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, kunnethLiftMap_tmul]
      exact tprod_mem_sectorSubmodule S _ (fun i hi ↦ by simp [hi]) (fun j hj ↦ by simp [hj])
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun h0 z)

private lemma kunnethLiftMap_comp_tpBoundary_zero (D : Π i : Fin p, (C i).Decomp)
    (S : Finset (Fin p)) : (tpBoundaryMap C).comp (kunnethLiftMap D S) = 0 := by
  refine sectorTensor_ext fun u q ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, kunnethLiftMap_tmul, tpBoundaryMap_def,
    tpBoundaryPoly_eq_sum_delta, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [polyRep_delta, monomialOp_tprod]
  refine tprod_eq_zero_of (k := k) ?_
  by_cases hk : k ∈ S
  · simp [hk, (ClassicalCode.mem_codeSubspace_iff (C k) _).mp (u ⟨k, hk⟩).2]
  · simp [hk]

private lemma kunnethProj_comp_lift_eq_id (D : Π i : Fin p, (C i).Decomp) (S : Finset (Fin p)) :
    (kunnethProjMap D S).comp (kunnethLiftMap D S) = LinearMap.id := by
  refine sectorTensor_ext fun u q ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, kunnethLiftMap_tmul, kunnethProjMap_tprod]
  congr 1 <;> [congr 1; congr 1] <;> funext i <;>
    simp [i.2, Submodule.projectionOnto_apply_of_mem_left, Finset.mem_compl.mp]

private lemma kunnethProj_comp_lift_of_ne (D : Π i : Fin p, (C i).Decomp)
    {S T : Finset (Fin p)} (hST : S ≠ T) (hcard : S.card = T.card) :
    (kunnethProjMap D S).comp (kunnethLiftMap D T) = 0 := by
  have ⟨k, hkS, hkT⟩ : ∃ k : Fin p, k ∈ S ∧ k ∉ T := by
    by_contra h
    push Not at h
    exact hST (Finset.eq_of_subset_of_card_le h hcard.ge)
  refine sectorTensor_ext fun u q ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, kunnethLiftMap_tmul, kunnethProjMap_tprod]
  rw [tprod_eq_zero_of (k := ⟨k, hkS⟩) (by simp [hkT]), TensorProduct.zero_tmul]

private lemma kunnethProjMap_comp_tpBoundary (D : Π i : Fin p, (C i).Decomp)
    (S : Finset (Fin p)) : (kunnethProjMap D S).comp (tpBoundaryMap C) = 0 := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun w ↦ ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    tpBoundaryMap_def, tpBoundaryPoly_eq_sum_delta, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [polyRep_delta, monomialOp_tprod, kunnethProjMap_tprod]
  by_cases hk : k ∈ S
  · rw [tprod_eq_zero_of (k := ⟨k, hk⟩) (by simp [extDiff_def]), TensorProduct.zero_tmul]
  · have h0 : (⨂ₜ[ZMod 2] j : ↥(Sᶜ), (C j.1).syndromeImage.mkQ
        ((if j.1 ∈ ({k} : Finset (Fin p)) then extDiff (C j.1) (w j.1) else w j.1).2)) = 0 :=
      tprod_eq_zero_of (k := ⟨k, Finset.mem_compl.mpr hk⟩) (by
        simp only [Finset.mem_singleton, ↓reduceIte, extDiff_def]
        exact (Submodule.Quotient.mk_eq_zero _).mpr
          (by rw [ClassicalCode.syndromeImage_def]; exact ⟨_, rfl⟩))
    rw [h0, TensorProduct.tmul_zero]

private lemma kunnethLift_sum_proj_eq [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (D : Π i : Fin p, (C i).Decomp) (q : ℕ) {v : GlobalSpace Bit Check}
    (hv : v ∈ tpChainGroup Bit Check q) :
    ∑ S : (Finset.univ : Finset (Fin p)).powersetCard q,
      kunnethLiftMap D S.1 (kunnethProjMap D S.1 v) = tpHomologyProj D v := by
  classical
  have hsub : tpChainGroup Bit Check q ≤ LinearMap.eqLocus
      (∑ S : (Finset.univ : Finset (Fin p)).powersetCard q,
        (kunnethLiftMap D S.1).comp (kunnethProjMap D S.1)) (tpHomologyProj D) := by
    rw [tpChainGroup_def, Submodule.span_le]
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    change _ = tpHomologyProj D (globalBasis x)
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    have hT : bitSupport x ∈ (Finset.univ : Finset (Fin p)).powersetCard q :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hx⟩
    rw [Finset.sum_eq_single ⟨bitSupport x, hT⟩ _ (fun h ↦ absurd (Finset.mem_univ _) h)]
    · rw [globalBasis_apply, kunnethProjMap_tprod, kunnethLiftMap_tmul, tpHomologyProj_tprod]
      congr 1
      funext k
      by_cases hk : k ∈ bitSupport x
      · obtain ⟨_, hxb⟩ := (mem_bitSupport_iff x k).mp hk
        simp [hk, hxb, Submodule.coe_projectionOnto_apply]
      · cases hxk : x k with
        | inl b => exact absurd ((mem_bitSupport_iff x k).mpr ⟨b, hxk⟩) hk
        | inr _ => simp [hk, hxk]
    · rintro ⟨S, hS⟩ _ hST
      have ⟨k, hkS, hkT⟩ : ∃ k : Fin p, k ∈ S ∧ k ∉ bitSupport x := by
        by_contra hnone
        push Not at hnone
        exact hST (Subtype.ext (Finset.eq_of_subset_of_card_le hnone
          ((Finset.mem_powersetCard.mp hS).2.trans hx.symm).ge))
      rw [globalBasis_apply, kunnethProjMap_tprod]
      have hkx : (localSpaceBasis (Bit k) (Check k) (x k)).1 = 0 := by
        cases hxk : x k with
        | inl b => exact absurd ((mem_bitSupport_iff x k).mpr ⟨b, hxk⟩) hkT
        | inr _ => simp
      rw [tprod_eq_zero_of (k := ⟨k, hkS⟩) (by simp [hkx]), TensorProduct.zero_tmul, map_zero]
  simpa [LinearMap.sum_apply, LinearMap.comp_apply] using LinearMap.mem_eqLocus.mp (hsub hv)

end KunnethPrivate

/-- **Künneth theorem for `C^{TP}`**: `H_q(C^{TP}) ≃ ⨁_{|S|=q} KunnethSector C S`. -/
noncomputable def tpHomology_kunneth_equiv [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (q : ℕ) :
    tpHomology C q ≃ₗ[ZMod 2]
      Π S : (Finset.univ : Finset (Fin p)).powersetCard q, KunnethSector C S.1 := by
  classical
  let D : Π i : Fin p, (C i).Decomp := fun i ↦ ClassicalCode.Decomp.ofCode (C i)
  let N := (LinearMap.range (tpDiffUp C q)).comap (LinearMap.ker (tpDiffDown C q)).subtype
  let fwdPre : LinearMap.ker (tpDiffDown C q) →ₗ[ZMod 2]
      Π S : (Finset.univ : Finset (Fin p)).powersetCard q, KunnethSector C S.1 :=
    { toFun := fun z S ↦ kunnethProjMap D S.1 z.1.1
      map_add' := fun x y ↦ funext fun S ↦ map_add _ x.1.1 y.1.1
      map_smul' := fun r x ↦ funext fun S ↦ map_smul _ r x.1.1 }
  have hker : N ≤ LinearMap.ker fwdPre := fun z ⟨u, hu⟩ ↦ funext fun S ↦ by
    have hu' : tpBoundaryMap C u.1 = z.1.1 := congrArg Subtype.val hu
    change kunnethProjMap D S.1 z.1.1 = 0
    rw [← hu']
    exact LinearMap.congr_fun (kunnethProjMap_comp_tpBoundary D S.1) u.1
  let bwd : (Π S : (Finset.univ : Finset (Fin p)).powersetCard q, KunnethSector C S.1) →ₗ[ZMod 2]
      tpHomology C q :=
    { toFun := fun f ↦ N.mkQ ⟨⟨∑ S, kunnethLiftMap D S.1 (f S), by
        rw [tpChainGroup_eq_iSup_sector]
        exact Submodule.sum_mem _ fun S _ ↦ Submodule.mem_iSup_of_mem S.1
          (Submodule.mem_iSup_of_mem S.2 (kunnethLiftMap_mem_sector D S.1 (f S)))⟩, by
        rw [LinearMap.mem_ker]
        change tpBoundaryMap C (∑ S, kunnethLiftMap D S.1 (f S)) = 0
        rw [map_sum]
        exact Finset.sum_eq_zero fun S _ ↦
          LinearMap.congr_fun (kunnethLiftMap_comp_tpBoundary_zero D S.1) (f S)⟩
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]; rfl
      map_smul' := fun _ _ ↦ by simp only [Pi.smul_apply, map_smul, ← Finset.smul_sum]; rfl }
  refine LinearEquiv.ofLinearMap (N.liftQ fwdPre hker) bwd ?_ ?_
  · refine LinearMap.ext fun f ↦ funext fun S ↦ ?_
    change kunnethProjMap D S.1 (∑ T, kunnethLiftMap D T.1 (f T)) = f S
    rw [map_sum, Finset.sum_eq_single S (fun ⟨T, hT⟩ _ hTS ↦
      LinearMap.congr_fun (kunnethProj_comp_lift_of_ne D (fun h ↦ hTS (Subtype.ext h.symm))
        (by rw [(Finset.mem_powersetCard.mp S.2).2, (Finset.mem_powersetCard.mp hT).2])) _)
      (fun h ↦ absurd (Finset.mem_univ S) h)]
    exact LinearMap.congr_fun (kunnethProj_comp_lift_eq_id D S.1) (f S)
  · refine LinearMap.ext fun x ↦ ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective N x
    rw [LinearMap.comp_apply, Submodule.liftQ_apply]
    refine Eq.symm ((Submodule.Quotient.eq N).mpr ?_)
    have hhom := LinearMap.congr_fun (tpBoundaryMap_comp_tpHomotopy_add (C := C) D) z.1.1
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      show tpBoundaryMap C z.1.1 = 0 from z.2, map_zero, add_zero, LinearMap.sub_apply,
      LinearMap.id_apply] at hhom
    refine ⟨⟨tpHomotopy D z.1.1, tpHomotopy_mem_tpChainGroup D q z.1.2⟩, Subtype.ext ?_⟩
    change tpBoundaryMap C (tpHomotopy D z.1.1) =
      z.1.1 - ∑ S : (Finset.univ : Finset (Fin p)).powersetCard q,
        kunnethLiftMap D S.1 (kunnethProjMap D S.1 z.1.1)
    rw [kunnethLift_sum_proj_eq D q z.1.2, hhom]

/-- **Künneth dimension formula**:
`dim H_q(C^{TP}) = ∑_{|S| = q} (∏_{i ∈ S} dim ker δ_i) * (∏_{j ∉ S} (|Check j| - dim im δ_j))`. -/
theorem finrank_tpHomology_kunneth [∀ i, Finite (Bit i)] [∀ i, Fintype (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (q : ℕ) :
    Module.finrank (ZMod 2) (tpHomology C q) =
      ∑ S ∈ (Finset.univ : Finset (Fin p)).powersetCard q,
        (∏ i ∈ S, Module.finrank (ZMod 2) (C i).codeSubspace) *
          (∏ j ∈ Finset.univ \ S,
            (Fintype.card (Check j) - Module.finrank (ZMod 2) (C j).syndromeImage)) := by
  classical
  let secBasis (S : Finset (Fin p)) : Basis _ (ZMod 2) (KunnethSector C S) :=
    (Basis.piTensorProduct fun i : S ↦ Module.finBasis (ZMod 2) (C i.1).codeSubspace).tensorProduct
      (Basis.piTensorProduct fun j : ↥(Sᶜ) ↦
        Module.finBasis (ZMod 2) ((Check j.1 → ZMod 2) ⧸ (C j.1).syndromeImage))
  rw [(tpHomology_kunneth_equiv C q).finrank_eq, Module.finrank_eq_card_basis
      (Pi.basis fun S : (Finset.univ : Finset (Fin p)).powersetCard q ↦ secBasis S.1),
    Fintype.card_sigma, ← Finset.sum_coe_sort ((Finset.univ : Finset (Fin p)).powersetCard q)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  simp only [Fintype.card_fin, Finset.compl_eq_univ_sdiff]
  rw [Finset.prod_coe_sort (s := S) (f := fun i ↦ Module.finrank (ZMod 2) (C i).codeSubspace),
    Finset.prod_coe_sort (s := Finset.univ \ S)
      (f := fun j ↦ Module.finrank (ZMod 2) ((Check j → ZMod 2) ⧸ (C j).syndromeImage))]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Submodule.finrank_quotient, Module.finrank_fintype_fun_eq_card]

/-- For `p` copies of `rep1DCode L` (`[NeZero L]`), `dim H_q(C^{TP}) = Nat.choose p q`. -/
theorem finrank_tpHomology_rep1D (p L q : ℕ) [NeZero L] :
    Module.finrank (ZMod 2) (tpHomology (fun _ : Fin p ↦ rep1DCode L) q) = Nat.choose p q := by
  rw [finrank_tpHomology_kunneth]
  have h1 : Module.finrank (ZMod 2) (rep1DCode L).codeSubspace = 1 := finrank_ker_rep1DCode L
  have h2 : L - Module.finrank (ZMod 2) (rep1DCode L).syndromeImage = 1 := by
    rw [finrank_range_rep1DCode L]; have := NeZero.pos L; omega
  simp [h1, h2]

end KunnethHomology

end KunnethHomotopy

end Papers.arxiv_2601_22363
