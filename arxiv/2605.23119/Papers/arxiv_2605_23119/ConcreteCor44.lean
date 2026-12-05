module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guanmin Guo and Ruihu Li, "Construction of EAQECCs with imperfect ebits", arXiv:2605.23119 (v1,
2026-05-22), https://arxiv.org/abs/2605.23119. Original paper copyright (c) 2026 Guanmin Guo and
Ruihu Li, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2605_23119.ConcreteBobCodes
public import Papers.arxiv_2605_23119.Constructions
public import Papers.arxiv_2605_23119.TernaryAlgebraicCodes
public import Papers.arxiv_2605_23119.TernaryRSConstructions

/-!
# Corollary 4.4: Unconditional Ternary EAQECC-Ne Constructions (`arXiv:2605.23119v1`)

Unconditional formalization of all five ternary combination EAQECCs-Ne in Corollary 4.4 of
Guanmin Guo and Ruihu Li, *Construction of EAQECCs with imperfect ebits* (`arXiv:2605.23119v1`),
verified under standard Lean axioms: `corollary_4_4_case1`–`5`.
-/

public section

namespace Papers.arxiv_2605_23119

private lemma transportSymplecticSubspace {F : Type*} [Field F]
    {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂] (e₀ : J₁ ≃ J₂)
    (S : Submodule F (SymplecticSpace F J₁)) {l c d : ℕ}
    (hl : Module.finrank F (symplecticRadical S) = l)
    (hS : Module.finrank F S = l + 2 * c)
    (hdist : ∀ w ∈ symplecticDual S, w ∉ symplecticRadical S → d ≤ symplecticWeight w)
    (hwit : ∃ w₀ ∈ symplecticDual S, w₀ ∉ symplecticRadical S ∧ symplecticWeight w₀ = d) :
    ∃ S' : Submodule F (SymplecticSpace F J₂),
      Module.finrank F (symplecticRadical S') = l ∧
      Module.finrank F S' = l + 2 * c ∧
      (∀ w ∈ symplecticDual S', w ∉ symplecticRadical S' → d ≤ symplecticWeight w) ∧
      ∃ w₀ ∈ symplecticDual S', w₀ ∉ symplecticRadical S' ∧ symplecticWeight w₀ = d := by
  classical
  obtain ⟨w₀, hw₀_dual, hw₀_not, hw₀_wt⟩ := hwit
  let L : SymplecticSpace F J₁ ≃ₗ[F] SymplecticSpace F J₂ :=
    { toFun := fun x ↦ (x.1 ∘ e₀.symm, x.2 ∘ e₀.symm)
      invFun := fun y ↦ (y.1 ∘ e₀, y.2 ∘ e₀)
      left_inv := fun x ↦ by ext i <;> simp
      right_inv := fun y ↦ by ext j <;> simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinner : ∀ x y, symplecticInner (L x) (L y) = symplecticInner x y := fun x y ↦ by
    simp only [symplecticInner_def]
    exact Fintype.sum_equiv e₀.symm _ _ fun _ ↦ rfl
  have hweight : ∀ x, symplecticWeight (L x) = symplecticWeight x := fun x ↦ by
    simp only [symplecticWeight_def]
    exact Finset.card_bij (fun j _ ↦ e₀.symm j) (fun _ hj ↦ by simpa [L] using hj)
      (fun _ _ _ _ h ↦ e₀.symm.injective h)
      (fun i hi ↦ ⟨e₀ i, by simpa [L] using hi, by simp⟩)
  let S' : Submodule F (SymplecticSpace F J₂) := S.map L.toLinearMap
  have hdual_map : (symplecticDual S).map L.toLinearMap = symplecticDual S' := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; rw [mem_symplecticDual_iff]; rintro z ⟨x', hx', rfl⟩
      change symplecticInner (L x) (L x') = 0
      rw [hinner]; exact mem_symplecticDual_iff.mp hx x' hx'
    · intro hy; refine ⟨L.symm y, mem_symplecticDual_iff.mpr fun x hx ↦ ?_, L.apply_symm_apply y⟩
      rw [← hinner, L.apply_symm_apply]; exact mem_symplecticDual_iff.mp hy (L x) ⟨x, hx, rfl⟩
  have hrad_map : (symplecticRadical S).map L.toLinearMap = symplecticRadical S' := by
    rw [symplecticRadical_def, Submodule.map_inf _ L.injective, hdual_map, symplecticRadical_def]
  refine ⟨S', by rw [← hrad_map, LinearEquiv.finrank_map_eq, hl],
    by rw [← hS]; exact LinearEquiv.finrank_map_eq L S, fun w hw hnot ↦ ?_,
    L w₀, hdual_map ▸ ⟨w₀, hw₀_dual, rfl⟩, fun hmem ↦ hw₀_not ?_, by rw [hweight, hw₀_wt]⟩
  · rw [← L.apply_symm_apply w, hweight]
    refine hdist (L.symm w) ?_ fun hmem ↦ hnot (hrad_map ▸ ⟨L.symm w, hmem, L.apply_symm_apply w⟩)
    rw [← hdual_map] at hw; obtain ⟨x, hx, hxw⟩ := hw; simpa [← hxw] using hx
  · rw [← hrad_map] at hmem; obtain ⟨x, hx, hxw⟩ := hmem; exact L.injective hxw ▸ hx

private lemma additiveData_combine {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 3) (ZMod 3)} (hαβ : FiniteField.IsTraceDualBasis 3 α β)
    {t m l k d1 d2 : ℕ}
    (C C' : Submodule (ZMod 3) (Fin 10 → GF9)) (E : Submodule (ZMod 3) (Fin t → GF9))
    (G : Fin l → (Fin 10 → GF9)) (hG_li : LinearIndependent (ZMod 3) G)
    (hG_span : Submodule.span (ZMod 3) (Set.range G) = C)
    (G' : Fin (2 * k) → (Fin 10 → GF9)) (hG'_li : LinearIndependent (ZMod 3) G')
    (hG'_span : Submodule.span (ZMod 3) (Set.range G') = C')
    (EMat : Fin (2 * k) → (Fin t → GF9)) (hE_li : LinearIndependent (ZMod 3) EMat)
    (hE_span : Submodule.span (ZMod 3) (Set.range EMat) = E)
    (hdisj : Disjoint C C')
    (hso : C ⊔ C' ≤ additiveAltDual (ZMod 3) GF9 ω9 C)
    (hacd : IsAltComplementaryDual (ZMod 3) GF9 ω9
      (Submodule.span (ZMod 3) (Set.range fun i : Fin (2 * k) ↦ Sum.elim (G' i) (EMat i))))
    (hd1 : Set.hammingMinDist
      ((C ⊔ C' : Submodule (ZMod 3) (Fin 10 → GF9)) : Set (Fin 10 → GF9)) = d1)
    (hd2 : Set.hammingMinDist (E : Set (Fin t → GF9)) = d2)
    {w : Fin 10 ⊕ Fin t → GF9}
    (hw_M : w ∈ Submodule.span (ZMod 3) (Set.range fun i : Fin l ↦ Sum.elim (G i) 0) ⊔
      Submodule.span (ZMod 3) (Set.range fun i : Fin (2 * k) ↦ Sum.elim (G' i) (EMat i)))
    (hw_not_M₀ : w ∉ Submodule.span (ZMod 3) (Set.range fun i : Fin l ↦ Sum.elim (G i) 0))
    (hw_wt : hammingNorm w = d1 + d2)
    (n c d codeK finK : ℕ) (hn : 10 + t = n) (hc : 10 + t - l - k = c) (hd : d1 + d2 = d)
    (hk : n - c - l = codeK) (hfin : 3 ^ codeK = finK)
    (hbob : ∃ (𝒮b : Subgroup (Matrix.quditPauliGroup α β (Fin m)))
      (Sb : Submodule (ZMod 3) (SymplecticSpace (ZMod 3) (Fin m))),
      pauliTau hαβ '' (𝒮b : Set _) = (Sb : Set (SymplecticSpace (ZMod 3) (Fin m))) ∧
      (∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V) ∧ Disjoint 𝒮b (Subgroup.center _) ∧
      IsSymplecticIsotropic Sb ∧ Module.finrank (ZMod 3) Sb + c = Fintype.card (Fin m) ∧
      stabilizerDistance hαβ 𝒮b = 3) :
    ∃ Q : EAQECCNe hαβ (Fin n) (Fin m),
      IsFaithfulMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      IsProperlyMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      Q.numEbits = c ∧ Q.bobLogicalDim = c ∧ Q.codeDim = codeK ∧
      Module.finrank ℂ (stabilizerCodeSpace Q.jointStabilizer) = finK ∧
      eaStabilizerDistance hαβ Q.aliceStabilizer = d ∧
      stabilizerDistance hαβ Q.bobStabilizer = 3 := by
  let M₀ : Submodule (ZMod 3) (Fin 10 ⊕ Fin t → GF9) :=
    Submodule.span (ZMod 3) (Set.range fun i : Fin l ↦ Sum.elim (G i) 0)
  let Mₑ : Submodule (ZMod 3) (Fin 10 ⊕ Fin t → GF9) :=
    Submodule.span (ZMod 3) (Set.range fun i : Fin (2 * k) ↦ Sum.elim (G' i) (EMat i))
  let M : Submodule (ZMod 3) (Fin 10 ⊕ Fin t → GF9) := M₀ ⊔ Mₑ
  let eJ := phiLinearEquiv (ZMod 3) GF9 finrank_gf9 ω9_sq_sub_quadConj_sq_ne_zero (Fin 10 ⊕ Fin t)
  obtain ⟨_, 𝒮_ea, S_ea, hS_ea_eq, htau_ea, hl_ea, hdim_ea, _, hdist_ea, _⟩ :=
    theorem_6_combining_additive_codes hαβ finrank_gf9 ω9_sq_sub_quadConj_sq_ne_zero
      C C' E G hG_li hG_span G' hG'_li hG'_span EMat hE_li hE_span hdisj hso hacd
  change S_ea = (additiveAltDual (ZMod 3) GF9 ω9 M).comap eJ.toLinearMap at hS_ea_eq
  rw [Fintype.card_fin, Fintype.card_fin, hc] at hdim_ea
  obtain ⟨_, _, _, _, _, hAI_tau, _, _, _, _⟩ := pauli_subgroup_decomp hαβ 𝒮_ea S_ea htau_ea
  have hdist_S : ∀ x ∈ symplecticDual S_ea, x ∉ symplecticRadical S_ea →
      d ≤ symplecticWeight x := by
    intro x hx_dual hx_not_rad
    let U : Matrix.quditPauliGroup α β (Fin 10 ⊕ Fin t) := pauliLiftGroupElem x
    have hU_tau : pauliTau hαβ U = x := pauliTau_pauliLiftGroupElem hαβ x
    have hU_cent : U ∈ pauliCentralizer 𝒮_ea := by
      rw [pauliCentralizer_eq_preimage_symplecticDual hαβ 𝒮_ea S_ea htau_ea, hU_tau]
      exact hx_dual
    have hU_not : pauliTau hαβ U ∉
        pauliTau hαβ '' ((𝒮_ea ⊓ pauliCentralizer 𝒮_ea :
          Subgroup (Matrix.quditPauliGroup α β (Fin 10 ⊕ Fin t))) :
          Set (Matrix.quditPauliGroup α β (Fin 10 ⊕ Fin t))) := by
      rw [hAI_tau, hU_tau, SetLike.mem_coe]
      exact hx_not_rad
    have hle := hdist_ea U hU_cent hU_not
    rw [hd1, hd2, hd, pauliWeight_def, hU_tau] at hle
    exact hle
  have hS_ea_map : S_ea.map eJ.toLinearMap = additiveAltDual (ZMod 3) GF9 ω9 M := by
    rw [hS_ea_eq]
    exact Submodule.map_comap_eq_of_surjective eJ.surjective _
  have hdual_Sea : (symplecticDual S_ea).map eJ.toLinearMap = M := by
    rw [map_symplecticDual_phiLinearEquiv (ZMod 3) GF9 finrank_gf9
      ω9_sq_sub_quadConj_sq_ne_zero S_ea, hS_ea_map]
    exact additiveAltDual_additiveAltDual finrank_gf9 ω9_sq_sub_quadConj_sq_ne_zero M
  let x₀ := eJ.symm w
  have hx₀_dual : x₀ ∈ symplecticDual S_ea := by
    have hw' : eJ x₀ ∈ (symplecticDual S_ea).map eJ.toLinearMap := by
      rw [eJ.apply_symm_apply, hdual_Sea]
      exact hw_M
    obtain ⟨y, hy, hyx⟩ := hw'
    exact eJ.injective hyx ▸ hy
  have hx₀_not_rad : x₀ ∉ symplecticRadical S_ea := by
    intro hx₀_rad
    have hw_alt : w ∈ additiveAltDual (ZMod 3) GF9 ω9 M := by
      rw [← hS_ea_map]
      exact ⟨x₀, (symplecticRadical_def S_ea ▸ hx₀_rad).1, eJ.apply_symm_apply w⟩
    obtain ⟨w₀, hw₀, wₑ, hwₑ, hw_eq⟩ := Submodule.mem_sup.mp hw_M
    have hw₀_orth : ∀ u ∈ Mₑ, traceAlternatingInner (ZMod 3) GF9 ω9 u w₀ = 0 := by
      intro u hu
      obtain ⟨a, ha⟩ := Submodule.mem_span_range_iff_exists_fun (ZMod 3) |>.mp hw₀
      obtain ⟨b, hb⟩ := Submodule.mem_span_range_iff_exists_fun (ZMod 3) |>.mp hu
      have hw₀_elim : w₀ = Sum.elim (∑ i : Fin l, a i • G i) (0 : Fin t → GF9) := by
        rw [← ha]; ext z; rcases z with j | j <;> simp
      have hu_elim : u = Sum.elim (∑ i : Fin (2 * k), b i • G' i)
          (∑ i : Fin (2 * k), b i • EMat i) := by
        rw [← hb]; ext z; rcases z with j | j <;> simp
      have h1 : ∑ i : Fin l, a i • G i ∈ C := by
        rw [← hG_span]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have h2 : ∑ i : Fin (2 * k), b i • G' i ∈ C ⊔ C' := Submodule.mem_sup_right (by
        rw [← hG'_span]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      have htr_sum : traceAlternatingInner (ZMod 3) GF9 ω9 u w₀ =
          traceAlternatingInner (ZMod 3) GF9 ω9
            (∑ i : Fin (2 * k), b i • G' i) (∑ i : Fin l, a i • G i) := by
        rw [hw₀_elim, hu_elim]
        simp only [traceAlternatingInner_def, hermitianInner_def, Fintype.sum_sum_type,
          Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, map_zero, mul_zero, Finset.sum_const_zero,
          add_zero]
      rw [htr_sum, traceAlternatingInner_neg_swap finrank_gf9 ω9_sq_sub_quadConj_sq_ne_zero,
        neg_eq_zero]
      exact (mem_additiveAltDual_iff (ZMod 3) GF9 ω9 C _).mp (hso h2) _ h1
    have hwₑ_dual : wₑ ∈ additiveAltDual (ZMod 3) GF9 ω9 Mₑ := by
      rw [mem_additiveAltDual_iff]
      intro u hu
      have htot : traceAlternatingInner (ZMod 3) GF9 ω9 u w = 0 :=
        (mem_additiveAltDual_iff (ZMod 3) GF9 ω9 M w).mp hw_alt u (Submodule.mem_sup_right hu)
      have hbil : (traceAlternatingBilinForm (ZMod 3) GF9 ω9 (Fin 10 ⊕ Fin t)) u (w₀ + wₑ) = 0 :=
        hw_eq.symm ▸ htot
      rw [map_add] at hbil
      change traceAlternatingInner (ZMod 3) GF9 ω9 u w₀ +
        traceAlternatingInner (ZMod 3) GF9 ω9 u wₑ = 0 at hbil
      rwa [hw₀_orth u hu, zero_add] at hbil
    have hwₑ0 : wₑ = 0 := Submodule.disjoint_def.mp hacd wₑ hwₑ hwₑ_dual
    exact hw_not_M₀ (by rwa [← hw_eq, hwₑ0, add_zero])
  have hx₀_wt : symplecticWeight x₀ = d := by
    rw [← hammingNorm_phiMap (ZMod 3) GF9 finrank_gf9 ω9_sq_sub_quadConj_sq_ne_zero x₀]
    change hammingNorm (eJ x₀) = d
    rw [eJ.apply_symm_apply, hw_wt, hd]
  obtain ⟨S', hl', hdim', hdist', hwit'⟩ :=
    transportSymplecticSubspace (finSumFinEquiv.trans (finCongr hn))
      S_ea hl_ea hdim_ea hdist_S ⟨x₀, hx₀_dual, hx₀_not_rad, hx₀_wt⟩
  obtain ⟨Q, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    combine_symplecticSubspace_with_bob hαβ S' hl' hdim' hdist' hwit' hbob
  exact ⟨Q, h1, h2, h3, h4, by rwa [Fintype.card_fin, hk] at h5,
    by rwa [Fintype.card_fin, hk, Nat.card_zmod, hfin] at h6, h7, h8⟩

/-- **Corollary 4.4, Code 1**: unconditional constructive existence of a faithful properly matching
combination EAQECC-Ne `[[11, 1, 7; 2]]_3 + [[6, 2, 3]]_3`. -/
theorem corollary_4_4_case1 {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 3) (ZMod 3)} (hαβ : FiniteField.IsTraceDualBasis 3 α β) :
    ∃ Q : EAQECCNe hαβ (Fin 11) (Fin 6),
      IsFaithfulMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      IsProperlyMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      Q.numEbits = 2 ∧ Q.bobLogicalDim = 2 ∧ Q.codeDim = 1 ∧
      Module.finrank ℂ (stabilizerCodeSpace Q.jointStabilizer) = 3 ∧
      eaStabilizerDistance hαβ Q.aliceStabilizer = 7 ∧
      stabilizerDistance hαβ Q.bobStabilizer = 3 := by
  obtain ⟨C, C', E, G, G', EMat, hG_li, hG_span, hG'_li, hG'_span, hE_li, hE_span, hdisj, hso,
    hacd, hd1, hd2, w, hw_M, hw_not_M₀, hw_wt⟩ := exists_cor44_11_data
  exact additiveData_combine hαβ (k := 1) C C' E G hG_li hG_span G' hG'_li hG'_span EMat hE_li
    hE_span hdisj hso hacd hd1 hd2 hw_M hw_not_M₀ hw_wt 11 2 7 1 3 rfl rfl rfl rfl rfl
    (exists_bob_6_2_3_ternary hαβ)

/-- **Corollary 4.4, Code 2**: unconditional constructive existence of a faithful properly matching
combination EAQECC-Ne `[[26, 2, 11; 2]]_3 + [[6, 2, 3]]_3`. -/
theorem corollary_4_4_case2 {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 3) (ZMod 3)} (hαβ : FiniteField.IsTraceDualBasis 3 α β) :
    ∃ Q : EAQECCNe hαβ (Fin 26) (Fin 6),
      IsFaithfulMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      IsProperlyMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      Q.numEbits = 2 ∧ Q.bobLogicalDim = 2 ∧ Q.codeDim = 2 ∧
      Module.finrank ℂ (stabilizerCodeSpace Q.jointStabilizer) = 9 ∧
      eaStabilizerDistance hαβ Q.aliceStabilizer = 11 ∧
      stabilizerDistance hαβ Q.bobStabilizer = 3 := by
  obtain ⟨S, hl, hdim, hdist, hwit⟩ := exists_cor44_26_symplectic
  obtain ⟨Q, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    combine_symplecticSubspace_with_bob hαβ S hl
      (hdim : Module.finrank (ZMod 3) S = 22 + 2 * 2)
      hdist hwit (exists_bob_6_2_3_ternary hαβ)
  exact ⟨Q, h1, h2, h3, h4, by rwa [Fintype.card_fin] at h5,
    by rwa [Fintype.card_fin, Nat.card_zmod] at h6, h7, h8⟩

/-- **Corollary 4.4, Code 3**: unconditional constructive existence of a faithful properly matching
combination EAQECC-Ne `[[28, 2, 11; 4]]_3 + [[8, 4, 3]]_3`. -/
theorem corollary_4_4_case3 {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 3) (ZMod 3)} (hαβ : FiniteField.IsTraceDualBasis 3 α β) :
    ∃ Q : EAQECCNe hαβ (Fin 28) (Fin 8),
      IsFaithfulMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      IsProperlyMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      Q.numEbits = 4 ∧ Q.bobLogicalDim = 4 ∧ Q.codeDim = 2 ∧
      Module.finrank ℂ (stabilizerCodeSpace Q.jointStabilizer) = 9 ∧
      eaStabilizerDistance hαβ Q.aliceStabilizer = 11 ∧
      stabilizerDistance hαβ Q.bobStabilizer = 3 := by
  obtain ⟨S, hl, hdim, hdist, hwit⟩ := exists_cor44_28_4_symplectic
  obtain ⟨Q, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    combine_symplecticSubspace_with_bob hαβ S hl
      (hdim : Module.finrank (ZMod 3) S = 22 + 2 * 4)
      hdist hwit (exists_bob_8_4_3_ternary hαβ)
  exact ⟨Q, h1, h2, h3, h4, by rwa [Fintype.card_fin] at h5,
    by rwa [Fintype.card_fin, Nat.card_zmod] at h6, h7, h8⟩

/-- **Corollary 4.4, Code 4**: unconditional constructive existence of a faithful properly matching
combination EAQECC-Ne `[[14, 2, 9; 6]]_3 + [[10, 6, 3]]_3`. -/
theorem corollary_4_4_case4 {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 3) (ZMod 3)} (hαβ : FiniteField.IsTraceDualBasis 3 α β) :
    ∃ Q : EAQECCNe hαβ (Fin 14) (Fin 10),
      IsFaithfulMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      IsProperlyMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      Q.numEbits = 6 ∧ Q.bobLogicalDim = 6 ∧ Q.codeDim = 2 ∧
      Module.finrank ℂ (stabilizerCodeSpace Q.jointStabilizer) = 9 ∧
      eaStabilizerDistance hαβ Q.aliceStabilizer = 9 ∧
      stabilizerDistance hαβ Q.bobStabilizer = 3 := by
  obtain ⟨C, C', E, G, G', EMat, hG_li, hG_span, hG'_li, hG'_span, hE_li, hE_span, hdisj, hso,
    hacd, hd1, hd2, w, hw_M, hw_not_M₀, hw_wt⟩ := exists_cor44_14_data
  exact additiveData_combine hαβ (k := 2) C C' E G hG_li hG_span G' hG'_li hG'_span EMat hE_li
    hE_span hdisj hso hacd hd1 hd2 hw_M hw_not_M₀ hw_wt 14 6 9 2 9 rfl rfl rfl rfl rfl
    (exists_bob_10_6_3_ternary hαβ)

/-- **Corollary 4.4, Code 5**: unconditional constructive existence of a faithful properly matching
combination EAQECC-Ne `[[28, 2, 13; 6]]_3 + [[10, 6, 3]]_3`. -/
theorem corollary_4_4_case5 {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 3) (ZMod 3)} (hαβ : FiniteField.IsTraceDualBasis 3 α β) :
    ∃ Q : EAQECCNe hαβ (Fin 28) (Fin 10),
      IsFaithfulMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      IsProperlyMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      Q.numEbits = 6 ∧ Q.bobLogicalDim = 6 ∧ Q.codeDim = 2 ∧
      Module.finrank ℂ (stabilizerCodeSpace Q.jointStabilizer) = 9 ∧
      eaStabilizerDistance hαβ Q.aliceStabilizer = 13 ∧
      stabilizerDistance hαβ Q.bobStabilizer = 3 := by
  obtain ⟨S, hl, hdim, hdist, hwit⟩ := exists_cor44_28_6_symplectic
  obtain ⟨Q, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    combine_symplecticSubspace_with_bob hαβ S hl
      (hdim : Module.finrank (ZMod 3) S = 20 + 2 * 6)
      hdist hwit (exists_bob_10_6_3_ternary hαβ)
  exact ⟨Q, h1, h2, h3, h4, by rwa [Fintype.card_fin] at h5,
    by rwa [Fintype.card_fin, Nat.card_zmod] at h6, h7, h8⟩

end Papers.arxiv_2605_23119
