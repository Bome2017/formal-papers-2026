module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guanmin Guo and Ruihu Li, "Construction of EAQECCs with imperfect ebits", arXiv:2605.23119 (v1,
2026-05-22), https://arxiv.org/abs/2605.23119. Original paper copyright (c) 2026 Guanmin Guo and
Ruihu Li, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2605_23119.ConcreteBobCodes
public import Papers.arxiv_2605_23119.PairDoubledCodes

/-!
# Proposition 4.2(1): Four Infinite Binary EAQECC-Ne Families (`arXiv:2605.23119v1`)

Unconditional formalization of all four infinite binary families (`m ≥ 2`) in Proposition 4.2(1)
of Guanmin Guo and Ruihu Li, *Construction of EAQECCs with imperfect ebits* (`arXiv:2605.23119v1`),
verified under standard Lean axioms: `proposition_4_2_part1_case1`–`4`.
-/

public section

namespace Papers.arxiv_2605_23119

/-! ### Proposition 4.2(1): Four Infinite Binary Families (`m ≥ 2`) -/

section Part1

private lemma transportPairDoubled (p t n : ℕ) (hp : 1 ≤ p) (hodd : (p + 1 + t) % 2 = 1)
    (hn : 2 * p + t = n) :
    ∃ S : Submodule (ZMod 2) (SymplecticSpace (ZMod 2) (Fin n)),
      Module.finrank (ZMod 2) (symplecticRadical S) = 2 * p - 2 ∧
      Module.finrank (ZMod 2) S = (2 * p - 2) + 2 * (t + 1) ∧
      (∀ w ∈ symplecticDual S, w ∉ symplecticRadical S → p + t + 1 ≤ symplecticWeight w) ∧
      ∃ w₀ ∈ symplecticDual S, w₀ ∉ symplecticRadical S ∧ symplecticWeight w₀ = p + t + 1 := by
  classical
  obtain ⟨S, hrad, hS, hdist, w₀, hw₀_dual, hw₀_not, hw₀_wt⟩ :=
    exists_pairDoubled_symplecticSubspace p t hp hodd
  let e₀ : Fin (2 * p + t) ≃ Fin n := finCongr hn
  let L : SymplecticSpace (ZMod 2) (Fin (2 * p + t)) ≃ₗ[ZMod 2] SymplecticSpace (ZMod 2) (Fin n) :=
    { toFun := fun x ↦ (x.1 ∘ e₀.symm, x.2 ∘ e₀.symm), invFun := fun y ↦ (y.1 ∘ e₀, y.2 ∘ e₀)
      left_inv := fun x ↦ by ext i <;> simp [e₀], right_inv := fun y ↦ by ext j <;> simp [e₀]
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hinner : ∀ x y, symplecticInner (L x) (L y) = symplecticInner x y := fun x y ↦ by
    simp only [symplecticInner_def]; exact Fintype.sum_equiv e₀.symm _ _ fun _ ↦ rfl
  have hweight : ∀ x, symplecticWeight (L x) = symplecticWeight x := fun x ↦ by
    simp only [symplecticWeight_def]
    exact Finset.card_bij (fun j _ ↦ e₀.symm j) (fun _ hj ↦ by simpa [L] using hj)
      (fun _ _ _ _ h ↦ e₀.symm.injective h) (fun i hi ↦ ⟨e₀ i, by simpa [L] using hi, by simp⟩)
  let S' : Submodule (ZMod 2) (SymplecticSpace (ZMod 2) (Fin n)) := S.map L.toLinearMap
  have hdual_map : (symplecticDual S).map L.toLinearMap = symplecticDual S' := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; rw [mem_symplecticDual_iff]; rintro z ⟨x', hx', rfl⟩
      change symplecticInner (L x) (L x') = 0
      rw [hinner]; exact mem_symplecticDual_iff.mp hx x' hx'
    · intro hy; refine ⟨L.symm y, mem_symplecticDual_iff.mpr fun x hx ↦ ?_, L.apply_symm_apply y⟩
      rw [← hinner, L.apply_symm_apply]; exact mem_symplecticDual_iff.mp hy (L x) ⟨x, hx, rfl⟩
  have hrad_map : (symplecticRadical S).map L.toLinearMap = symplecticRadical S' := by
    rw [symplecticRadical_def, Submodule.map_inf _ L.injective, hdual_map, symplecticRadical_def]
  refine ⟨S', by rw [← hrad_map, LinearEquiv.finrank_map_eq, hrad],
    by rw [← hS]; exact LinearEquiv.finrank_map_eq L S, fun w hw hnot ↦ ?_,
    L w₀, hdual_map ▸ ⟨w₀, hw₀_dual, rfl⟩, fun hmem ↦ hw₀_not ?_, by rw [hweight, hw₀_wt]⟩
  · rw [← L.apply_symm_apply w, hweight]
    refine hdist (L.symm w) ?_ fun hmem ↦ hnot (hrad_map ▸ ⟨L.symm w, hmem, L.apply_symm_apply w⟩)
    rw [← hdual_map] at hw; obtain ⟨x, hx, hxw⟩ := hw; simpa [← hxw] using hx
  · rw [← hrad_map] at hmem; obtain ⟨x, hx, hxw⟩ := hmem; exact L.injective hxw ▸ hx

private lemma part1_combine {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 2) (ZMod 2)} (hαβ : FiniteField.IsTraceDualBasis 2 α β)
    (p t : ℕ) {n m c d : ℕ} (hp : 1 ≤ p) (hodd : (p + 1 + t) % 2 = 1) (hn : 2 * p + t = n)
    (hc : t + 1 = c) (hd : p + t + 1 = d) (hk : n - c - (2 * p - 2) = 1)
    (hbob : ∃ (𝒮b : Subgroup (Matrix.quditPauliGroup α β (Fin m)))
      (Sb : Submodule (ZMod 2) (SymplecticSpace (ZMod 2) (Fin m))),
      pauliTau hαβ '' (𝒮b : Set _) = (Sb : Set (SymplecticSpace (ZMod 2) (Fin m))) ∧
      (∀ U ∈ 𝒮b, ∀ V ∈ 𝒮b, Commute U V) ∧ Disjoint 𝒮b (Subgroup.center _) ∧
      IsSymplecticIsotropic Sb ∧ Module.finrank (ZMod 2) Sb + c = Fintype.card (Fin m) ∧
      stabilizerDistance hαβ 𝒮b = 3) :
    ∃ Q : EAQECCNe hαβ (Fin n) (Fin m),
      IsFaithfulMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      IsProperlyMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      Q.numEbits = c ∧ Q.bobLogicalDim = c ∧ Q.codeDim = 1 ∧
      Module.finrank ℂ (stabilizerCodeSpace Q.jointStabilizer) = 2 ∧
      eaStabilizerDistance hαβ Q.aliceStabilizer = d ∧
      stabilizerDistance hαβ Q.bobStabilizer = 3 := by
  obtain ⟨S, hrad, hdim, hdist, hwit⟩ := transportPairDoubled p t n hp hodd hn
  rw [hc] at hdim; rw [hd] at hdist hwit
  obtain ⟨Q, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    combine_symplecticSubspace_with_bob hαβ S hrad hdim hdist hwit hbob
  exact ⟨Q, h1, h2, h3, h4, by rwa [Fintype.card_fin, hk] at h5,
    by rwa [Fintype.card_fin, hk, Nat.card_zmod, pow_one] at h6, h7, h8⟩

/-- **Proposition 4.2(1), Family 1**: for `m ≥ 2`, constructive existence of a faithful properly
matching combination EAQECC-Ne `[[4m, 1, 2m + 1; 1]]_2 + [[5, 1, 3]]_2`. -/
theorem proposition_4_2_part1_case1 {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 2) (ZMod 2)}
    (hαβ : FiniteField.IsTraceDualBasis 2 α β) (m : ℕ) (hm : 2 ≤ m) :
    ∃ Q : EAQECCNe hαβ (Fin (4 * m)) (Fin 5),
      IsFaithfulMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      IsProperlyMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      Q.numEbits = 1 ∧ Q.bobLogicalDim = 1 ∧ Q.codeDim = 1 ∧
      Module.finrank ℂ (stabilizerCodeSpace Q.jointStabilizer) = 2 ∧
      eaStabilizerDistance hαβ Q.aliceStabilizer = 2 * m + 1 ∧
      stabilizerDistance hαβ Q.bobStabilizer = 3 :=
  part1_combine hαβ (2 * m) 0 (by omega) (by omega) (by omega) rfl (by omega) (by omega)
    (exists_bob_5_1_3_binary hαβ)

/-- **Proposition 4.2(1), Family 2**: for `m ≥ 2`, constructive existence of a faithful properly
matching combination EAQECC-Ne `[[4m + 1, 1, 2m + 3; 4]]_2 + [[10, 4, 3]]_2`. -/
theorem proposition_4_2_part1_case2 {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 2) (ZMod 2)}
    (hαβ : FiniteField.IsTraceDualBasis 2 α β) (m : ℕ) (hm : 2 ≤ m) :
    ∃ Q : EAQECCNe hαβ (Fin (4 * m + 1)) (Fin 10),
      IsFaithfulMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      IsProperlyMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      Q.numEbits = 4 ∧ Q.bobLogicalDim = 4 ∧ Q.codeDim = 1 ∧
      Module.finrank ℂ (stabilizerCodeSpace Q.jointStabilizer) = 2 ∧
      eaStabilizerDistance hαβ Q.aliceStabilizer = 2 * m + 3 ∧
      stabilizerDistance hαβ Q.bobStabilizer = 3 :=
  part1_combine hαβ (2 * m - 1) 3 (by omega) (by omega) (by omega) rfl (by omega) (by omega)
    (exists_bob_10_4_3_binary hαβ)

/-- **Proposition 4.2(1), Family 3**: for `m ≥ 2`, constructive existence of a faithful properly
matching combination EAQECC-Ne `[[4m + 2, 1, 2m + 3; 3]]_2 + [[8, 3, 3]]_2`. -/
theorem proposition_4_2_part1_case3 {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 2) (ZMod 2)}
    (hαβ : FiniteField.IsTraceDualBasis 2 α β) (m : ℕ) (hm : 2 ≤ m) :
    ∃ Q : EAQECCNe hαβ (Fin (4 * m + 2)) (Fin 8),
      IsFaithfulMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      IsProperlyMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      Q.numEbits = 3 ∧ Q.bobLogicalDim = 3 ∧ Q.codeDim = 1 ∧
      Module.finrank ℂ (stabilizerCodeSpace Q.jointStabilizer) = 2 ∧
      eaStabilizerDistance hαβ Q.aliceStabilizer = 2 * m + 3 ∧
      stabilizerDistance hαβ Q.bobStabilizer = 3 :=
  part1_combine hαβ (2 * m) 2 (by omega) (by omega) (by omega) rfl (by omega) (by omega)
    (exists_bob_8_3_3_binary hαβ)

/-- **Proposition 4.2(1), Family 4**: for `m ≥ 2`, constructive existence of a faithful properly
matching combination EAQECC-Ne `[[4m + 3, 1, 2m + 3; 2]]_2 + [[8, 2, 3]]_2`. -/
theorem proposition_4_2_part1_case4 {I : Type*} [Fintype I] [DecidableEq I]
    {α β : Module.Basis I (ZMod 2) (ZMod 2)}
    (hαβ : FiniteField.IsTraceDualBasis 2 α β) (m : ℕ) (hm : 2 ≤ m) :
    ∃ Q : EAQECCNe hαβ (Fin (4 * m + 3)) (Fin 8),
      IsFaithfulMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      IsProperlyMatchingSubgroup hαβ Q.aliceStabilizer Q.bobStabilizer ∧
      Q.numEbits = 2 ∧ Q.bobLogicalDim = 2 ∧ Q.codeDim = 1 ∧
      Module.finrank ℂ (stabilizerCodeSpace Q.jointStabilizer) = 2 ∧
      eaStabilizerDistance hαβ Q.aliceStabilizer = 2 * m + 3 ∧
      stabilizerDistance hαβ Q.bobStabilizer = 3 :=
  part1_combine hαβ (2 * m + 1) 1 (by omega) (by omega) (by omega) rfl (by omega) (by omega)
    (exists_bob_8_2_3_binary hαβ)

end Part1

end Papers.arxiv_2605_23119
