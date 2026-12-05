module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Yuan Li, "Quantum bootstrap product
   codes", arXiv:2601.22363 (v1), https://arxiv.org/abs/2601.22363. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22363.BootstrapAlgorithm
public import Papers.arxiv_2601_22363.KunnethHomology

/-!
# Classification of `(p, q, q - 1)` QBP Solutions and HGP Homology Equivalence

Formalizes the Koszul/interior-derivation classification of `(p, q, q - 1)` bootstrap solutions
and equivalence with `p`-dimensional hypergraph product homology (`arXiv:2601.22363v1`):

1. **Interior derivation and Koszul homotopy (`interiorDeriv`, `interiorDeriv_elemSym_homotopy`)**:
   Cartan antiderivation identity `ι_{i₀} (δ^j ξ) + δ^j ι_{i₀} ξ = δ_{j,i₀} ξ` on `PolyAlg p`.
2. **Exact `(p, q, q - 1)` classification (`hgpBranch`, `solSpace_hgp_eq_span`)**:
   proves `V_sol(I) = span {elemSym I 1}` for `|I| = q + 1`, `V_sol(I) = V_red(I)` and
   `Subsingleton (primSpace p q (q - 1) I)` for `|I| > q + 1`, and `finrank primSpace = 1` at
   `|I| = q + 1`.
3. **Homology equivalence (`iSup_range_hgpBranch_eq`, `qbpHomology1_hgp_equiv_tpHomology`)**:
   identifies `qbpHomology1` of the `(p, q, q - 1)` HGP branches with `tpHomology C q`, yielding
   constant logical dimension `Nat.choose p q` for `p` copies of `rep1DCode L`.

## Main declarations

* `Papers.arxiv_2601_22363.interiorDeriv`, `interiorDeriv_elemSym_homotopy`.
* `Papers.arxiv_2601_22363.elemSym_one_mem_solSpace`, `solSpace_hgp_eq_span`,
  `finrank_solSpace_hgp_base`, `hgpBranch`.
* `Papers.arxiv_2601_22363.solSpace_hgp_eq_redSpace`, `primSpace_hgp_subsingleton`,
  `primSpace_hgp_base_finrank`.
* `Papers.arxiv_2601_22363.iSup_range_hgpBranch_eq`, `range_branch_le_hgpBranches`,
  `qbpHomology1_hgp_equiv_tpHomology`, `logicalDim_qbpHGP_rep1D`.

## Source correspondence

* `QBP20260129.tex:182, 232-247, 1198-1203` (Fig. 5): `(p, q, q - 1)` QBP reduction to `p`-D
  hypergraph product codes and constant code dimension `Nat.choose p q` for `C^{1D}` inputs.
-/

public section

namespace Papers.arxiv_2601_22363

open Finset Module

/-! ### 1. Interior Derivation & Koszul Homotopy -/

section QBPClassification

section InteriorDeriv

/-- Interior derivation `ι_i : PolyAlg p →ₗ[ZMod 2] PolyAlg p`. -/
noncomputable def interiorDeriv {p : ℕ} (i : Fin p) : PolyAlg p →ₗ[ZMod 2] PolyAlg p :=
  (polyBasis p).constr (ZMod 2) fun S ↦ if i ∈ S then monomial (S.erase i) else 0

@[simp]
theorem interiorDeriv_monomial {p : ℕ} (i : Fin p) (S : Finset (Fin p)) :
    interiorDeriv i (monomial S) = if i ∈ S then monomial (S.erase i) else 0 := by
  classical
  rw [interiorDeriv, monomial_def, Module.Basis.constr_basis]

theorem interiorDeriv_mem_supportSubalg {p : ℕ} (i : Fin p) {I : Finset (Fin p)} {ξ : PolyAlg p}
    (hξ : ξ ∈ supportSubalg I) : interiorDeriv i ξ ∈ supportSubalg I := by
  classical
  rw [poly_eq_sum_polySupp ξ, map_sum]
  refine Submodule.sum_mem _ fun S hS ↦ ?_
  rw [interiorDeriv_monomial]
  split_ifs
  · exact (monomial_mem_supportSubalg_iff I _).mpr
      ((Finset.erase_subset i S).trans ((mem_supportSubalg_iff I ξ).mp hξ S hS))
  · exact Submodule.zero_mem _

theorem interiorDeriv_mem_polyGrade {p d : ℕ} (i : Fin p) {ξ : PolyAlg p}
    (hξ : ξ ∈ polyGrade p d) : interiorDeriv i ξ ∈ polyGrade p (d - 1) := by
  classical
  rw [poly_eq_sum_polySupp ξ, map_sum]
  refine Submodule.sum_mem _ fun S hS ↦ ?_
  rw [interiorDeriv_monomial]
  split_ifs with hiS
  · exact (by rw [Finset.card_erase_of_mem hiS, (mem_polyGrade_iff d ξ).mp hξ S hS] :
      (S.erase i).card = d - 1) ▸ monomial_mem_polyGrade (S.erase i)
  · exact Submodule.zero_mem _

/-- Cartan antiderivation identity: `ι_{i₀} (δ^j * ξ) + δ^j * ι_{i₀} ξ = δ_{j, i₀} ξ`. -/
theorem interiorDeriv_delta_antideriv {p : ℕ} (i₀ j : Fin p) (ξ : PolyAlg p) :
    interiorDeriv i₀ (delta p j * ξ) + delta p j * interiorDeriv i₀ ξ =
      if j = i₀ then ξ else 0 := by
  classical
  let L : PolyAlg p →ₗ[ZMod 2] PolyAlg p :=
    (interiorDeriv i₀).comp (LinearMap.mulLeft (ZMod 2) (delta p j)) +
      (LinearMap.mulLeft (ZMod 2) (delta p j)).comp (interiorDeriv i₀)
  by_cases hj : j = i₀
  · subst hj
    have hL : L = LinearMap.id := (polyBasis p).ext fun S ↦ by
      simp only [L, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        LinearMap.id_apply, ← monomial_def]
      by_cases hiS : j ∈ S
      · simp [delta_mul_monomial_of_mem hiS, hiS, delta_mul_monomial_of_notMem,
          Finset.insert_erase hiS]
      · simp [delta_mul_monomial_of_notMem hiS, hiS]
    simpa [L] using LinearMap.congr_fun hL ξ
  · have hL : L = 0 := (polyBasis p).ext fun S ↦ by
      simp only [L, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        LinearMap.zero_apply, ← monomial_def]
      by_cases hjS : j ∈ S <;> by_cases hiS : i₀ ∈ S
      · simp [delta_mul_monomial_of_mem hjS, hiS, delta_mul_monomial_of_mem,
          Finset.mem_erase.mpr ⟨hj, hjS⟩]
      · simp [delta_mul_monomial_of_mem hjS, hiS]
      · have hj_er : j ∉ S.erase i₀ := fun h ↦ hjS (Finset.mem_of_mem_erase h)
        simp [delta_mul_monomial_of_notMem hjS, hiS, delta_mul_monomial_of_notMem hj_er,
          Finset.erase_insert_of_ne hj, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide]
      · simp [Ne.symm hj, delta_mul_monomial_of_notMem hjS, hiS]
    simpa [L, hj] using LinearMap.congr_fun hL ξ

/-- **Koszul homotopy identity** on `PolyAlg p`: for `i₀ ∈ I`,
`ι_{i₀} (elemSym I 1 * ξ) + elemSym I 1 * ι_{i₀} ξ = ξ`. -/
theorem interiorDeriv_elemSym_homotopy {p : ℕ} {I : Finset (Fin p)} {i₀ : Fin p} (hi₀ : i₀ ∈ I)
    (ξ : PolyAlg p) :
    interiorDeriv i₀ (elemSym I 1 * ξ) + elemSym I 1 * interiorDeriv i₀ ξ = ξ := by
  classical
  rw [elemSym_one, Finset.sum_mul, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  simp_rw [interiorDeriv_delta_antideriv]
  rw [Finset.sum_eq_single i₀ (fun j _ hji ↦ by simp [hji]) (fun h ↦ absurd hi₀ h)]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

end InteriorDeriv

/-! ### 2. `(p, q, q - 1)` Bootstrap Solution Classification -/

section Classification

/-- For `1 ≤ q` and `I.card = q + 1`, `elemSym I 1 ∈ solSpace p q (q - 1) I`. -/
theorem elemSym_one_mem_solSpace {p q : ℕ} (hq : 1 ≤ q) {I : Finset (Fin p)}
    (hI : I.card = q + 1) : elemSym I 1 ∈ solSpace p q (q - 1) I := by
  rw [mem_solSpace_iff, mem_polySubspace_iff, tauPoly_eq_elemSym,
    show I.card - q = 1 by omega, show q - (q - 1) = 1 by omega]
  refine ⟨⟨elemSym_mem_supportSubalg I 1, elemSym_mem_polyGrade I 1⟩, ?_⟩
  rw [elemSym_one]
  simpa [Finset.sum_mul] using
    sum_delta_sq_zero (p := p) (fun i ↦ if i ∈ I then (1 : ZMod 2) else 0)

/-- Exact classification at `|I| = q + 1` (`1 ≤ q`):
`solSpace p q (q - 1) I = ZMod 2 ∙ elemSym I 1`. -/
theorem solSpace_hgp_eq_span {p q : ℕ} (hq : 1 ≤ q) {I : Finset (Fin p)} (hI : I.card = q + 1) :
    solSpace p q (q - 1) I = Submodule.span (ZMod 2) {elemSym I 1} := by
  refine le_antisymm ?_
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (elemSym_one_mem_solSpace hq hI))
  intro ξ hξ
  rw [mem_solSpace_iff, mem_polySubspace_iff, tauPoly_eq_elemSym, show q - (q - 1) = 1 by omega]
    at hξ
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  have hhom := interiorDeriv_elemSym_homotopy hi₀ ξ
  rw [hξ.2, map_zero, zero_add] at hhom
  have hdeg0 : interiorDeriv i₀ ξ ∈ polyGrade p 0 :=
    (show I.card - q - 1 = 0 by omega) ▸ interiorDeriv_mem_polyGrade i₀ hξ.1.2
  have hcoeff : interiorDeriv i₀ ξ = polyCoeff (interiorDeriv i₀ ξ) ∅ • (1 : PolyAlg p) := by
    rw [← monomial_empty p]
    conv_lhs => rw [poly_eq_sum_univ (interiorDeriv i₀ ξ)]
    refine Finset.sum_eq_single ∅ (fun S _ hSne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
    by_contra hnz
    exact hSne (Finset.card_eq_zero.mp ((mem_polyGrade_iff 0 _).mp hdeg0 S
      (by rw [mem_polySupp_iff]; exact fun h ↦ hnz (by simp [h]))))
  rw [← hhom, hcoeff, mul_smul_comm, mul_one]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- `solSpace p q (q - 1) I` is 1-dimensional when `1 ≤ q` and `I.card = q + 1`. -/
theorem finrank_solSpace_hgp_base {p q : ℕ} (hq : 1 ≤ q) {I : Finset (Fin p)}
    (hI : I.card = q + 1) : Module.finrank (ZMod 2) (solSpace p q (q - 1) I) = 1 := by
  rw [solSpace_hgp_eq_span hq hI]
  refine finrank_span_singleton fun h0 ↦ ?_
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  have h1 : polyCoeff (elemSym I 1) {i₀} = 1 := by
    classical
    rw [elemSym_one]
    simp_rw [← monomial_singleton, polyCoeff_def, ← Module.Basis.coord_apply,
      map_sum, Module.Basis.coord_apply, ← polyCoeff_def, polyCoeff_monomial]
    rw [Finset.sum_eq_single i₀ (fun j _ hji ↦ by simp [Finset.singleton_injective.ne hji])
      (fun h ↦ absurd hi₀ h)]
    simp
  rw [h0, polyCoeff_zero] at h1
  exact zero_ne_one h1

/-- Canonical `(p, q, q - 1)` HGP bootstrap branch `∂_2^I = elemSym I 1` for `|I| = q + 1`. -/
noncomputable def hgpBranch {p q : ℕ} (hq : 1 ≤ q) {I : Finset (Fin p)} (hI : I.card = q + 1) :
    BootstrapBranch p q (q - 1) where
  support := I
  poly := elemSym I 1
  support_card_gt := by omega
  mem_supportSubalg := elemSym_mem_supportSubalg I 1
  mem_polyGrade := by rw [show I.card - q = 1 by omega]; exact elemSym_mem_polyGrade I 1
  bootstrap_eq := by
    rw [restrictPoly_qbpBoundary1Poly]
    have h := ((mem_solSpace_iff p q (q - 1) I (elemSym I 1)).mp
      (elemSym_one_mem_solSpace hq hI)).2
    rwa [tauPoly_eq_elemSym] at h

@[simp]
theorem hgpBranch_support {p q : ℕ} (hq : 1 ≤ q) {I : Finset (Fin p)}
    (hI : I.card = q + 1) : (hgpBranch hq hI).support = I := (rfl)

@[simp]
theorem hgpBranch_poly {p q : ℕ} (hq : 1 ≤ q) {I : Finset (Fin p)}
    (hI : I.card = q + 1) : (hgpBranch hq hI).poly = elemSym I 1 := (rfl)

/-- Decomposition of higher-degree `(p, q, q - 1)` solutions (`|I| > q + 1`, `1 ≤ q`). -/
theorem solSpace_hgp_higher_decomp {p q : ℕ} (hq : 1 ≤ q) {I : Finset (Fin p)}
    (_hI : q + 1 < I.card) {i₀ : Fin p} (hi₀ : i₀ ∈ I) {ξ : PolyAlg p}
    (hξ : ξ ∈ solSpace p q (q - 1) I) :
    ξ = elemSym I 1 * interiorDeriv i₀ ξ ∧
      ξ = ∑ S ∈ I.powersetCard (I.card - q - 1),
        polyCoeff (interiorDeriv i₀ ξ) S • (elemSym (I \ S) 1 * monomial S) := by
  classical
  rw [mem_solSpace_iff, mem_polySubspace_iff, tauPoly_eq_elemSym, show q - (q - 1) = 1 by omega]
    at hξ
  have hhom := interiorDeriv_elemSym_homotopy hi₀ ξ
  rw [hξ.2, map_zero, zero_add] at hhom
  refine ⟨hhom.symm, ?_⟩
  let η := interiorDeriv i₀ ξ
  have hη_eq : η = ∑ S ∈ I.powersetCard (I.card - q - 1), polyCoeff η S • monomial S := by
    conv_lhs => rw [poly_eq_sum_univ η]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ ?_
    rw [not_not.mp ((mem_polySupp_iff η S).not.mp fun hm ↦ hS (Finset.mem_powersetCard.mpr
      ⟨(mem_supportSubalg_iff I η).mp (interiorDeriv_mem_supportSubalg i₀ hξ.1.1) S hm,
       (mem_polyGrade_iff _ η).mp (interiorDeriv_mem_polyGrade i₀ hξ.1.2) S hm⟩)), zero_smul]
  conv_lhs => rw [← hhom]; change elemSym I 1 * η
  rw [hη_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSI : S ⊆ I := (Finset.mem_powersetCard.mp hS).1
  rw [mul_smul_comm]
  congr 1
  conv_lhs => rw [← Finset.sdiff_sdiff_eq_self hSI]
  rw [elemSym_mul_monomial_sdiff (Finset.sdiff_subset : I \ S ⊆ I), Finset.sdiff_sdiff_eq_self hSI]

/-- For `|I| > q + 1` (`1 ≤ q`), every solution is redundant: `solSpace = redSpace`. -/
theorem solSpace_hgp_eq_redSpace {p q : ℕ} (hq : 1 ≤ q) {I : Finset (Fin p)}
    (hI : q + 1 < I.card) : solSpace p q (q - 1) I = redSpace p q (q - 1) I := by
  refine le_antisymm ?_ (redSpace_le_solSpace p q (q - 1) I)
  intro ξ hξ
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  rw [(solSpace_hgp_higher_decomp hq hI hi₀ hξ).2]
  refine Submodule.sum_mem _ fun S hS ↦ Submodule.smul_mem _ _ ?_
  obtain ⟨hSI, hScard⟩ := Finset.mem_powersetCard.mp hS
  have hJI : I \ S ⊂ I := ⟨Finset.sdiff_subset, fun hsub ↦ by
    obtain ⟨x, hxS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact (Finset.mem_sdiff.mp (hsub (hSI hxS))).2 hxS⟩
  have hJcard : (I \ S).card = q + 1 := by rw [Finset.card_sdiff_of_subset hSI]; omega
  rw [show elemSym (I \ S) 1 * monomial S = embedMap (I \ S) I (elemSym (I \ S) 1) by
    rw [embedMap_apply, Finset.sdiff_sdiff_eq_self hSI], redSpace_def]
  exact Submodule.mem_iSup_of_mem ⟨I \ S, hJI, by omega⟩
    ⟨elemSym (I \ S) 1, elemSym_one_mem_solSpace hq hJcard, rfl⟩

/-- Primitive solution space `primSpace p q (q - 1) I` vanishes (`Subsingleton`) for
`|I| > q + 1`. -/
theorem primSpace_hgp_subsingleton {p q : ℕ} (hq : 1 ≤ q) {I : Finset (Fin p)}
    (hI : q + 1 < I.card) : Subsingleton (primSpace p q (q - 1) I) := by
  have htop : (redSpace p q (q - 1) I).comap (solSpace p q (q - 1) I).subtype = ⊤ :=
    top_unique fun x _ ↦ (solSpace_hgp_eq_redSpace hq hI).le x.2
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  exact (Submodule.Quotient.eq _).mpr (htop ▸ trivial)

/-- Primitive solution space `primSpace p q (q - 1) I` has dimension `1` when `|I| = q + 1`. -/
theorem primSpace_hgp_base_finrank {p q : ℕ} (hq : 1 ≤ q) {I : Finset (Fin p)}
    (hI : I.card = q + 1) : Module.finrank (ZMod 2) (primSpace p q (q - 1) I) = 1 := by
  have hred : redSpace p q (q - 1) I = ⊥ := by
    rw [redSpace_def, eq_bot_iff]
    exact iSup_le fun ⟨J, hJI, _⟩ ↦ absurd (Finset.card_lt_card hJI) (by omega)
  have hprim := primitiveComplementEquivPrimSpace (p := p) (q := q) (w := q - 1) (I := I)
    (P := solSpace p q (q - 1) I) (by rw [hred]; exact disjoint_bot_left)
    (by rw [hred, bot_sup_eq])
  rw [← hprim.finrank_eq]
  exact finrank_solSpace_hgp_base hq hI

end Classification

/-! ### 3. `(p, q, q - 1)` QBP Equivalence with `C^{TP}` Homology -/

section HGPEquivalence

variable {p q : ℕ} {Bit Check : Fin p → Type*}

/-- Image equality: `⨆_{|I| = q + 1} range ((hgpBranch I).branchMap C) = range ∂_{q+1}^{TP}`. -/
theorem iSup_range_hgpBranch_eq [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (hq : 1 ≤ q) :
    (⨆ I : {I : Finset (Fin p) // I.card = q + 1},
      LinearMap.range ((hgpBranch hq I.2).branchMap C)) = LinearMap.range (tpDiffUp C q) := by
  refine le_antisymm (iSup_le fun ⟨I, hI⟩ _ ⟨v, hv⟩ ↦ ?_) ?_
  · subst hv
    refine ⟨⟨v.1, by simpa [hI] using (hgpBranch hq hI).domain_le_tpChainGroup Bit Check v.2⟩,
      Subtype.ext ?_⟩
    have hv_sec : (v : GlobalSpace Bit Check) ∈ sectorSubmodule Bit Check I := v.2
    rw [coe_tpDiffUp_apply, BootstrapBranch.coe_branchMap_apply, hgpBranch_poly, tpBoundaryMap_def,
      tpBoundaryPoly_def, polyRep_restrictPoly_on_sector C (Subset.refl I) _ hv_sec,
      restrictPoly_elemSym_univ]
  · have hsub : tpChainGroup Bit Check (q + 1) ≤
        ((⨆ I : {I : Finset (Fin p) // I.card = q + 1},
          LinearMap.range ((hgpBranch hq I.2).branchMap C)).map
            (tpChainGroup Bit Check q).subtype).comap (tpBoundaryMap C) := by
      rw [tpChainGroup_def, Submodule.span_le]
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      have hx_sec : globalBasis x ∈ sectorSubmodule Bit Check (bitSupport x) := by
        rw [sectorSubmodule_def]; exact Submodule.subset_span ⟨⟨x, rfl⟩, rfl⟩
      have hx_dom : globalBasis x ∈ (hgpBranch hq hx).domain Bit Check := hx_sec
      refine ⟨(hgpBranch hq hx).branchMap C ⟨globalBasis x, hx_dom⟩,
        Submodule.mem_iSup_of_mem ⟨bitSupport x, hx⟩ ⟨⟨globalBasis x, hx_dom⟩, rfl⟩, ?_⟩
      change ((hgpBranch hq hx).branchMap C ⟨globalBasis x, hx_dom⟩ : GlobalSpace Bit Check) =
        tpBoundaryMap C (globalBasis x)
      rw [tpBoundaryMap_def, tpBoundaryPoly_def,
        polyRep_restrictPoly_on_sector C (Subset.refl _) _ hx_sec, restrictPoly_elemSym_univ,
        ← hgpBranch_poly hq hx, BootstrapBranch.coe_branchMap_apply]
    rintro _ ⟨u, rfl⟩
    obtain ⟨y, hy, hy_eq⟩ := hsub u.2
    have hy_coe : (y : GlobalSpace Bit Check) = (tpDiffUp C q u : GlobalSpace Bit Check) := by
      rw [coe_tpDiffUp_apply]
      exact hy_eq
    exact (Subtype.ext hy_coe : y = tpDiffUp C q u) ▸ hy

/-- Every `(p, q, q - 1)` bootstrap branch has image inside the degree-`(q + 1)` HGP branches
(`QBP20260129.tex:246`). -/
theorem range_branch_le_hgpBranches [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (hq : 1 ≤ q)
    (b : BootstrapBranch p q (q - 1)) :
    LinearMap.range (b.branchMap C) ≤
      ⨆ I : {I : Finset (Fin p) // I.card = q + 1},
        LinearMap.range ((hgpBranch hq I.2).branchMap C) := by
  let P : Finset (Fin p) → Submodule (ZMod 2) (PolyAlg p) :=
    fun J ↦ if J.card = q + 1 then solSpace p q (q - 1) J else ⊥
  have hP : ∀ J : Finset (Fin p), q < J.card →
      solSpace p q (q - 1) J = redSpace p q (q - 1) J ⊔ P J := fun J hJ ↦ by
    by_cases hJ1 : J.card = q + 1
    · have hred : redSpace p q (q - 1) J = ⊥ := by
        rw [redSpace_def, eq_bot_iff]
        exact iSup_le fun ⟨K, hKJ, _⟩ ↦ absurd (Finset.card_lt_card hKJ) (by omega)
      simp [P, hJ1, hred]
    · simp [P, hJ1, solSpace_hgp_eq_redSpace hq (by omega : q + 1 < J.card)]
  have hb_sol : b.poly ∈ solSpace p q (q - 1) b.support :=
    (mem_solSpace_iff_isBootstrapSolution b.support_card_gt b.poly).mpr b.isBootstrapSolution
  have him := solSpace_image_le_primitive C P hP b.support_card_gt hb_sol
  have hb_eq : branchOfSol b.support_card_gt hb_sol = b := by ext <;> simp
  rw [hb_eq] at him
  refine le_trans him (iSup_le fun b' ↦ iSup_le fun _ ↦ iSup_le fun hb'P ↦ ?_)
  by_cases hcard : b'.support.card = q + 1
  · have hmem : b'.poly ∈ solSpace p q (q - 1) b'.support := by simpa [P, hcard] using hb'P
    rw [solSpace_hgp_eq_span hq hcard] at hmem
    refine qbp_branch_redundant_same_support C
      (fun I : {I : Finset (Fin p) // I.card = q + 1} ↦ hgpBranch hq I.2) b'
      (Submodule.span_mono (fun _ h ↦ ?_) hmem)
    rcases Set.mem_singleton_iff.mp h with rfl
    exact ⟨⟨b'.support, hcard⟩, hgpBranch_support hq hcard, hgpBranch_poly hq hcard⟩
  · have hbot : b'.poly = 0 := by simpa [P, hcard] using hb'P
    rintro _ ⟨v, rfl⟩
    exact (Subtype.ext (by rw [BootstrapBranch.coe_branchMap_apply, hbot, map_zero]; rfl) :
      b'.branchMap C v = 0) ▸ Submodule.zero_mem _

/-- Exact length-3 homology equivalence between `(p, q, q - 1)` QBP and `tpHomology C q`. -/
noncomputable def qbpHomology1_hgp_equiv_tpHomology [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i)) (hq : 1 ≤ q) :
    qbpHomology1 C (Nat.sub_le q 1)
        (fun I : {I : Finset (Fin p) // I.card = q + 1} ↦ hgpBranch hq I.2) ≃ₗ[ZMod 2]
      tpHomology C q := by
  have hker_eq : LinearMap.ker (qbpBoundary1 C q (q - 1) (Nat.sub_le q 1)) =
      LinearMap.ker (tpDiffDown C q) := by
    ext v
    simp only [LinearMap.mem_ker, tpDiffDown_apply, tpBoundaryMap_def, tpBoundaryPoly_def]
    have hpoly : qbpBoundary1Poly p q (q - 1) = elemSym Finset.univ 1 := by
      rw [qbpBoundary1Poly_def, show q - (q - 1) = 1 by omega]
    refine ⟨fun hv ↦ ?_, fun hv ↦ Subtype.ext (by
      rw [coe_qbpBoundary1_apply, hpoly, Submodule.coe_zero]
      exact hv)⟩
    have h0 : ((qbpBoundary1 C q (q - 1) (Nat.sub_le q 1) v :
        qbpXCheckSpace Bit Check (q - 1)) : GlobalSpace Bit Check) = 0 := by
      rw [hv, Submodule.coe_zero]
    rwa [coe_qbpBoundary1_apply, hpoly] at h0
  exact Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hker_eq)
    (by ext ⟨v, _⟩; simp [iSup_range_hgpBranch_eq C hq])

/-- Logical qubit count of `(p, q, q - 1)` QBP of `p` copies of `rep1DCode L` is `Nat.choose p q`,
independent of `L` (`QBP20260129.tex:182, 246`). -/
theorem logicalDim_qbpHGP_rep1D (p q L : ℕ) [NeZero L] (hq : 1 ≤ q) :
    (qbpForkComplex (fun _ : Fin p ↦ rep1DCode L) (Nat.sub_le q 1)
      (fun I : {I : Finset (Fin p) // I.card = q + 1} ↦ hgpBranch hq I.2)).toCSSCode.logicalDim =
      Nat.choose p q := by
  classical
  rw [logicalDim_qbpForkComplex, (qbpHomology1_hgp_equiv_tpHomology _ hq).finrank_eq,
    finrank_tpHomology_rep1D]

end HGPEquivalence

end QBPClassification

end Papers.arxiv_2601_22363
