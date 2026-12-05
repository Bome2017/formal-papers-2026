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
public import Papers.arxiv_2609_04060.FockAlgebra

/-!
# BCS Product Trial States and Variational Upper Bound

Formalization of Section 3 (`sec:upper`) of Hainzl--Panza (`arXiv:2609.04060v1`), constructing
the Fermi-sea background state $\Psi_{\mathrm{FS}}^{\mathrm{out}}$ outside the interacting
shell $\Omega_{L,\mu}$ and the BCS product state $\Psi[u,v]$ inside $\Omega_{L,\mu}$, computing
its one-particle and pair expectation values, evaluating its reduced BCS quadratic form
(`lem:product-energy`), and deducing the finite-volume variational upper bound
$E_0(L,\mu) \le E_{\mathrm{FS}}(L,\mu) + E^{\mathrm{BCS}}_{L,\mu}$.

## Main declarations

* `Papers.arxiv_2609_04060.fermiSeaOutFinset`, `Papers.arxiv_2609_04060.fermiSeaOutState`,
  `Papers.arxiv_2609_04060.bcsProductState`: the inactive Fermi-sea product state
  $\Psi_{\mathrm{FS}}^{\mathrm{out}}$ and the BCS product state $\Psi[u,v]$.
* `Papers.arxiv_2609_04060.norm_bcsProductState`,
  `Papers.arxiv_2609_04060.bcsProductState_inFormDomain`,
  `Papers.arxiv_2609_04060.inner_bcsProductState_numOp_up`,
  `Papers.arxiv_2609_04060.inner_bcsProductState_numOp_down`,
  `Papers.arxiv_2609_04060.inner_bcsProductState_pairAnnihilate`,
  `Papers.arxiv_2609_04060.inner_bcsProductState_pairCreate_pairAnnihilate`: normalization,
  form-domain membership, and exact expectation values in $\Psi[u,v]$.
* `Papers.arxiv_2609_04060.bcsQuadForm_bcsProductState`,
  `Papers.arxiv_2609_04060.groundStateEnergy_le_fermiSea_add_bcsMinEnergyFin`: exact energy
  of $\Psi[u,v]$ and the variational upper bound on $E_0(L,\mu)$.
-/

public section
noncomputable section

open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Papers.arxiv_2609_04060

/-! ### Fock-Basis Expansion and Pair Commutation Relations -/

private lemma mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simp [← starRingEnd_apply, RCLike.mul_conj]

private lemma mul_starRingEnd_self (z : ℂ) : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simp [RCLike.mul_conj]

private lemma notMem_erase_of_nodup {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → ∀ a : α, a ∉ l.erase a
  | [], _, _ => by simp
  | x :: xs, hnd, a => by
    rw [List.nodup_cons] at hnd
    simp only [List.erase_cons, beq_iff_eq]
    split_ifs with hxa
    · subst hxa; exact hnd.1
    · simp only [List.mem_cons, not_or]; exact ⟨Ne.symm hxa, notMem_erase_of_nodup hnd.2 a⟩

private lemma lp_single_eq_smul_fockBasisVec (S : Finset Mode) (c : ℂ) :
    lp.single 2 S c = c • fockBasisVec S := by
  ext T; simp only [lp.single_apply, Pi.single_apply, lp.coeFn_smul, Pi.smul_apply,
    fockBasisVec_apply, smul_eq_mul]; split_ifs <;> ring

private lemma hasSum_fockBasisVec (ψ : FockSpace) :
    HasSum (fun S : Finset Mode ↦ ψ S • fockBasisVec S) ψ := by
  simpa [lp_single_eq_smul_fockBasisVec] using (lp.hasSum_single (by norm_num) ψ)

private lemma fock_apply_eq_inner (ψ : FockSpace) (T : Finset Mode) :
    ψ T = inner ℂ (fockBasisVec T) ψ := by
  have hsum : HasSum (fun S : Finset Mode ↦ inner ℂ (fockBasisVec T) (ψ S • fockBasisVec S))
      (inner ℂ (fockBasisVec T) ψ) := by
    simpa [Function.comp_def] using
      (hasSum_fockBasisVec ψ).map (innerSL ℂ (fockBasisVec T))
        (innerSL ℂ (fockBasisVec T)).continuous
  have hsingle : HasSum (fun S : Finset Mode ↦ inner ℂ (fockBasisVec T) (ψ S • fockBasisVec S))
      (ψ T) := by
    have h0 : HasSum (fun S : Finset Mode ↦ inner ℂ (fockBasisVec T) (ψ S • fockBasisVec S))
        (inner ℂ (fockBasisVec T) (ψ T • fockBasisVec T)) :=
      hasSum_single T fun S hST ↦ by
        simp [inner_smul_right, inner_fockBasisVec, Ne.symm hST]
    simpa [inner_smul_right, inner_fockBasisVec] using h0
  exact hsingle.unique hsum

private lemma clm_eq_of_fockBasisVec {A B : FockSpace →L[ℂ] FockSpace}
    (h : ∀ S : Finset Mode, A (fockBasisVec S) = B (fockBasisVec S)) : A = B := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  have hA : HasSum (fun S : Finset Mode ↦ ψ S • A (fockBasisVec S)) (A ψ) := by
    simpa [Function.comp_def, map_smul] using (hasSum_fockBasisVec ψ).map A A.continuous
  have hB : HasSum (fun S : Finset Mode ↦ ψ S • A (fockBasisVec S)) (B ψ) := by
    simpa [Function.comp_def, map_smul, h] using (hasSum_fockBasisVec ψ).map B B.continuous
  exact hA.unique hB

private lemma annihilate_fockBasisVec_of_mem {i : Mode} {S : Finset Mode} (hi : i ∈ S) :
    annihilate i (fockBasisVec S) = fermionSign i S • fockBasisVec (S.erase i) := by
  ext T
  simp only [annihilate_apply, fockBasisVec_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hiT : i ∈ T
  · simp [hiT, show T ≠ S.erase i from fun h ↦ Finset.notMem_erase i S (h ▸ hiT)]
  · simp only [hiT, not_false_eq_true, ↓reduceIte]
    by_cases hTS : T = S.erase i
    · subst hTS
      rw [Finset.insert_erase hi]
      simp
    · have hins : insert i T ≠ S := fun h ↦ hTS (by rw [← h, Finset.erase_insert hiT])
      simp [hins, hTS]

private lemma annihilate_fockBasisVec_of_notMem {i : Mode} {S : Finset Mode} (hi : i ∉ S) :
    annihilate i (fockBasisVec S) = 0 := by
  ext T
  simp only [annihilate_apply, fockBasisVec_apply, lp.coeFn_zero, Pi.zero_apply]
  by_cases hiT : i ∈ T
  · simp [hiT]
  · have hins : insert i T ≠ S := fun h ↦ hi (h ▸ Finset.mem_insert_self i T)
    simp [hiT, hins]

private lemma create_fockBasisVec_of_notMem {i : Mode} {S : Finset Mode} (hi : i ∉ S) :
    create i (fockBasisVec S) = fermionSign i (insert i S) • fockBasisVec (insert i S) := by
  ext T; rw [fock_apply_eq_inner, create_def, ContinuousLinearMap.adjoint_inner_right]
  by_cases hiT : i ∈ T
  · rw [annihilate_fockBasisVec_of_mem hiT, inner_smul_left, starRingEnd_apply, star_fermionSign,
      inner_fockBasisVec, lp.coeFn_smul, Pi.smul_apply, fockBasisVec_apply, smul_eq_mul]
    by_cases hTS : T = insert i S
    · simp [hTS, Finset.erase_insert hi]
    · simp [hTS, show T.erase i ≠ S from fun h ↦ hTS (by rw [← h, Finset.insert_erase hiT])]
  · rw [annihilate_fockBasisVec_of_notMem hiT, inner_zero_left, lp.coeFn_smul, Pi.smul_apply,
      fockBasisVec_apply, smul_eq_mul]
    simp [show T ≠ insert i S from fun h ↦ hiT (h ▸ Finset.mem_insert_self i S)]

private lemma create_fockBasisVec_of_mem {i : Mode} {S : Finset Mode} (hi : i ∈ S) :
    create i (fockBasisVec S) = 0 := by
  ext T; rw [fock_apply_eq_inner, create_def, ContinuousLinearMap.adjoint_inner_right,
    lp.coeFn_zero, Pi.zero_apply]
  by_cases hiT : i ∈ T
  · rw [annihilate_fockBasisVec_of_mem hiT, inner_smul_left, inner_fockBasisVec]
    simp [show T.erase i ≠ S from fun h ↦ Finset.notMem_erase i T (h ▸ hi)]
  · rw [annihilate_fockBasisVec_of_notMem hiT, inner_zero_left]

private lemma numOp_fockBasisVec_of_mem {i : Mode} {S : Finset Mode} (hi : i ∈ S) :
    numOp i (fockBasisVec S) = fockBasisVec S := by
  rw [numOp_def, ContinuousLinearMap.comp_apply, annihilate_fockBasisVec_of_mem hi, map_smul,
    create_fockBasisVec_of_notMem (Finset.notMem_erase i S), smul_smul, Finset.insert_erase hi,
    fermionSign_mul_self, one_smul]

private lemma numOp_fockBasisVec_of_notMem {i : Mode} {S : Finset Mode} (hi : i ∉ S) :
    numOp i (fockBasisVec S) = 0 := by
  rw [numOp_def, ContinuousLinearMap.comp_apply, annihilate_fockBasisVec_of_notMem hi, map_zero]

private lemma create_comp_create_anticomm {i j : Mode} (_hij : i ≠ j) :
    create i ∘L create j = -(create j ∘L create i) :=
  eq_neg_of_add_eq_zero_left (create_anticomm i j)

private lemma create_comp_annihilate_anticomm {i j : Mode} (hij : i ≠ j) :
    create i ∘L annihilate j = -(annihilate j ∘L create i) :=
  eq_neg_of_add_eq_zero_right (annihilate_create_anticomm_ne (Ne.symm hij))

private lemma clm_comm_comp_comp_of_anticomm (A B C D : FockSpace →L[ℂ] FockSpace)
    (hAC : A ∘L C = -(C ∘L A)) (hAD : A ∘L D = -(D ∘L A))
    (hBC : B ∘L C = -(C ∘L B)) (hBD : B ∘L D = -(D ∘L B)) :
    (A ∘L B) ∘L (C ∘L D) = (C ∘L D) ∘L (A ∘L B) := by
  calc
    (A ∘L B) ∘L (C ∘L D) = A ∘L ((B ∘L C) ∘L D) := by simp only [ContinuousLinearMap.comp_assoc]
    _ = -(A ∘L (C ∘L (B ∘L D))) := by rw [hBC]; simp [ContinuousLinearMap.comp_assoc]
    _ = ((A ∘L C) ∘L D) ∘L B := by rw [hBD]; simp [ContinuousLinearMap.comp_assoc]
    _ = -(C ∘L ((A ∘L D) ∘L B)) := by rw [hAC]; simp [ContinuousLinearMap.comp_assoc]
    _ = (C ∘L D) ∘L (A ∘L B) := by rw [hAD]; simp [ContinuousLinearMap.comp_assoc]

private def pairModes (n : Fin 3 → ℤ) : Finset Mode := {(n, true), (-n, false)}

private lemma disjoint_pairModes_of_ne {n m : Fin 3 → ℤ} (hnm : n ≠ m) :
    Disjoint (pairModes n) (pairModes m) := by
  rw [Finset.disjoint_left]; intro i hi1 hi2
  simp only [pairModes, Finset.mem_insert, Finset.mem_singleton] at hi1 hi2
  rcases hi1 with rfl | rfl <;> rcases hi2 with h | h <;> simp_all

private def pairSign (n : Fin 3 → ℤ) (S : Finset Mode) : ℂ :=
  fermionSign (-n, false) (insert (-n, false) S) *
    fermionSign (n, true) (insert (n, true) (insert (-n, false) S))

private lemma pairSign_mul_self (n : Fin 3 → ℤ) (S : Finset Mode) :
    pairSign n S * pairSign n S = 1 := by
  dsimp [pairSign]; linear_combination
    fermionSign (n, true) (insert (n, true) (insert (-n, false) S)) ^ 2 *
      fermionSign_mul_self (-n, false) (insert (-n, false) S) +
      fermionSign_mul_self (n, true) (insert (n, true) (insert (-n, false) S))

private lemma pairCreate_fockBasisVec_of_disjoint {n : Fin 3 → ℤ} {S : Finset Mode}
    (hdisj : Disjoint (pairModes n) S) :
    pairCreate n (fockBasisVec S) = pairSign n S • fockBasisVec (S ∪ pairModes n) := by
  have hdown : (-n, false) ∉ S := Finset.disjoint_left.mp hdisj (by simp [pairModes])
  have hup : (n, true) ∉ S := Finset.disjoint_left.mp hdisj (by simp [pairModes])
  have hunion : insert (n, true) (insert (-n, false) S) = S ∪ pairModes n := by
    ext x; simp only [pairModes, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]; aesop
  rw [pairCreate_eq_comp, ContinuousLinearMap.comp_apply, create_fockBasisVec_of_notMem hdown,
    map_smul, create_fockBasisVec_of_notMem (by simp [hup]), smul_smul, pairSign, hunion]

private lemma pairCreate_fockBasisVec_of_not_disjoint {n : Fin 3 → ℤ} {S : Finset Mode}
    (hndisj : ¬ Disjoint (pairModes n) S) : pairCreate n (fockBasisVec S) = 0 := by
  rw [pairCreate_eq_comp, ContinuousLinearMap.comp_apply]
  by_cases hdown : (-n, false) ∈ S
  · rw [create_fockBasisVec_of_mem hdown, map_zero]
  · have hup : (n, true) ∈ S := by
      rcases Finset.not_disjoint_iff.mp hndisj with ⟨i, hi1, hi2⟩
      simp only [pairModes, Finset.mem_insert, Finset.mem_singleton] at hi1
      rcases hi1 with rfl | rfl
      · exact hi2
      · exact (hdown hi2).elim
    rw [create_fockBasisVec_of_notMem hdown, map_smul,
      create_fockBasisVec_of_mem (Finset.mem_insert_of_mem hup), smul_zero]

private lemma pairAnnihilate_fockBasisVec_of_subset {n : Fin 3 → ℤ} {S : Finset Mode}
    (hsub : pairModes n ⊆ S) :
    pairAnnihilate n (fockBasisVec S) =
      pairSign n (S \ pairModes n) • fockBasisVec (S \ pairModes n) := by
  set S₀ := S \ pairModes n
  have hup : (n, true) ∈ S := hsub (by simp [pairModes])
  have hdown : (-n, false) ∈ S := hsub (by simp [pairModes])
  have herase_up : S.erase (n, true) = insert (-n, false) S₀ := by
    ext x
    simp only [S₀, pairModes, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨hne, hx⟩
      by_cases hxd : x = (-n, false)
      · exact Or.inl hxd
      · exact Or.inr ⟨hx, by simp [hne, hxd]⟩
    · rintro (rfl | ⟨hx, hnot⟩)
      · exact ⟨by simp, hdown⟩
      · simp only [not_or] at hnot
        exact ⟨hnot.1, hx⟩
  have herase_both : (insert (-n, false) S₀).erase (-n, false) = S₀ :=
    Finset.erase_insert (by simp [S₀, pairModes])
  have hins_both : insert (n, true) (insert (-n, false) S₀) = S := by
    rw [← herase_up, Finset.insert_erase hup]
  rw [pairAnnihilate_def, ContinuousLinearMap.comp_apply, annihilate_fockBasisVec_of_mem hup,
    map_smul, herase_up, annihilate_fockBasisVec_of_mem (Finset.mem_insert_self _ _),
    herase_both, smul_smul, pairSign, hins_both, mul_comm]

private lemma pairAnnihilate_fockBasisVec_of_not_subset {n : Fin 3 → ℤ} {S : Finset Mode}
    (hnsub : ¬ pairModes n ⊆ S) : pairAnnihilate n (fockBasisVec S) = 0 := by
  rw [pairAnnihilate_def, ContinuousLinearMap.comp_apply]
  by_cases hup : (n, true) ∈ S
  · have hdown : (-n, false) ∉ S := fun hd ↦ hnsub fun x hx ↦ by
      simp only [pairModes, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [annihilate_fockBasisVec_of_mem hup, map_smul,
      annihilate_fockBasisVec_of_notMem (by simp [hdown]), smul_zero]
  · rw [annihilate_fockBasisVec_of_notMem hup, map_zero]

private lemma pairCreate_comp_pairCreate (n m : Fin 3 → ℤ) :
    pairCreate n ∘L pairCreate m = pairCreate m ∘L pairCreate n := by
  by_cases hnm : n = m
  · subst hnm; rfl
  · rw [pairCreate_eq_comp n, pairCreate_eq_comp m]
    exact clm_comm_comp_comp_of_anticomm _ _ _ _
      (create_comp_create_anticomm (by simp [hnm])) (create_comp_create_anticomm (by simp))
      (create_comp_create_anticomm (by simp)) (create_comp_create_anticomm (by simp [hnm]))

private lemma pairCreate_comp_pairAnnihilate_of_ne {n m : Fin 3 → ℤ} (hnm : n ≠ m) :
    pairCreate n ∘L pairAnnihilate m = pairAnnihilate m ∘L pairCreate n := by
  rw [pairCreate_eq_comp n, pairAnnihilate_def]
  exact clm_comm_comp_comp_of_anticomm _ _ _ _
    (create_comp_annihilate_anticomm (by simp)) (create_comp_annihilate_anticomm (by simp [hnm]))
    (create_comp_annihilate_anticomm (by simp [hnm])) (create_comp_annihilate_anticomm (by simp))

private lemma pairCreate_comp_numOp_of_notMem {n : Fin 3 → ℤ} {i : Mode}
    (hi : i ∉ pairModes n) : pairCreate n ∘L numOp i = numOp i ∘L pairCreate n := by
  rw [pairCreate_eq_comp n, numOp_def]
  exact clm_comm_comp_comp_of_anticomm _ _ _ _
    (create_comp_create_anticomm fun h ↦ hi (h ▸ by simp [pairModes]))
    (create_comp_annihilate_anticomm fun h ↦ hi (h ▸ by simp [pairModes]))
    (create_comp_create_anticomm fun h ↦ hi (h ▸ by simp [pairModes]))
    (create_comp_annihilate_anticomm fun h ↦ hi (h ▸ by simp [pairModes]))

/-! ### Support Properties and Single-Mode BCS Factorization -/

private def SupportedOnSubsets (ψ : FockSpace) (M : Finset Mode) : Prop :=
  ∀ S : Finset Mode, ψ S ≠ 0 → S ⊆ M

private lemma supportedOnSubsets_fockBasisVec {S M : Finset Mode} (hSM : S ⊆ M) :
    SupportedOnSubsets (fockBasisVec S) M := by
  intro T hT; simp only [fockBasisVec_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
    Decidable.not_not] at hT; exact hT ▸ hSM

private lemma supportedOnSubsets_smul {c : ℂ} {ψ : FockSpace} {M : Finset Mode}
    (hψ : SupportedOnSubsets ψ M) : SupportedOnSubsets (c • ψ) M := fun S hS ↦
  hψ S (by simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero,
    not_or] at hS; exact hS.2)

private lemma supportedOnSubsets_add {ψ φ : FockSpace} {M : Finset Mode}
    (hψ : SupportedOnSubsets ψ M) (hφ : SupportedOnSubsets φ M) :
    SupportedOnSubsets (ψ + φ) M := fun S hS ↦
  if h1 : ψ S = 0 then hφ S fun h2 ↦ hS (by simp [h1, h2]) else hψ S h1

private lemma clm_apply_eq_of_supportedOnSubsets {A B : FockSpace →L[ℂ] FockSpace}
    {ψ : FockSpace} {M : Finset Mode} (hψ : SupportedOnSubsets ψ M)
    (hAB : ∀ S ⊆ M, A (fockBasisVec S) = B (fockBasisVec S)) : A ψ = B ψ := by
  have hA : HasSum (fun S : Finset Mode ↦ ψ S • A (fockBasisVec S)) (A ψ) := by
    simpa [Function.comp_def, map_smul] using (hasSum_fockBasisVec ψ).map A A.continuous
  have hB : HasSum (fun S : Finset Mode ↦ ψ S • B (fockBasisVec S)) (B ψ) := by
    simpa [Function.comp_def, map_smul] using (hasSum_fockBasisVec ψ).map B B.continuous
  have hfn : (fun S : Finset Mode ↦ ψ S • B (fockBasisVec S)) =
      fun S : Finset Mode ↦ ψ S • A (fockBasisVec S) := funext fun S ↦ by
    by_cases hψS : ψ S = 0
    · simp [hψS]
    · rw [hAB S (hψ S hψS)]
  rw [hfn] at hB; exact hA.unique hB

private lemma supportedOnSubsets_pairCreate {n : Fin 3 → ℤ} {ψ : FockSpace} {M : Finset Mode}
    (hψ : SupportedOnSubsets ψ M) : SupportedOnSubsets (pairCreate n ψ) (M ∪ pairModes n) := by
  intro T hT; by_contra hTsub; apply hT; rw [fock_apply_eq_inner]
  have hsum : HasSum (fun S : Finset Mode ↦
      inner ℂ (fockBasisVec T) (ψ S • pairCreate n (fockBasisVec S)))
      (inner ℂ (fockBasisVec T) (pairCreate n ψ)) := by
    have h0 : HasSum (fun S : Finset Mode ↦ ψ S • pairCreate n (fockBasisVec S))
        (pairCreate n ψ) := by
      simpa [Function.comp_def, map_smul] using
        (hasSum_fockBasisVec ψ).map (pairCreate n) (pairCreate n).continuous
    simpa [Function.comp_def] using
      h0.map (innerSL ℂ (fockBasisVec T)) (innerSL ℂ (fockBasisVec T)).continuous
  have hfn : (fun S : Finset Mode ↦
      inner ℂ (fockBasisVec T) (ψ S • pairCreate n (fockBasisVec S))) =
      fun _ : Finset Mode ↦ (0 : ℂ) := funext fun S ↦ by
    by_cases hψS : ψ S = 0
    · simp [hψS]
    · by_cases hdisj : Disjoint (pairModes n) S
      · rw [pairCreate_fockBasisVec_of_disjoint hdisj, inner_smul_right, inner_smul_right,
          inner_fockBasisVec]
        simp [show T ≠ S ∪ pairModes n from fun h ↦
          hTsub (h ▸ Finset.union_subset_union_left (hψ S hψS))]
      · rw [pairCreate_fockBasisVec_of_not_disjoint hdisj, smul_zero, inner_zero_right]
  rw [hfn] at hsum; exact hsum.unique hasSum_zero

private lemma pairAnnihilate_eq_zero_of_disjoint {n : Fin 3 → ℤ} {ψ : FockSpace} {M : Finset Mode}
    (hψ : SupportedOnSubsets ψ M) (hdisj : Disjoint (pairModes n) M) :
    pairAnnihilate n ψ = 0 := by
  change pairAnnihilate n ψ = (0 : FockSpace →L[ℂ] FockSpace) ψ
  refine clm_apply_eq_of_supportedOnSubsets hψ fun S hSM ↦ ?_
  have hmem : (n, true) ∈ pairModes n := by simp [pairModes]
  rw [pairAnnihilate_fockBasisVec_of_not_subset fun hsub ↦
    Finset.disjoint_left.mp hdisj hmem (hSM (hsub hmem)), zero_apply]

private lemma pairAnnihilate_pairCreate_of_disjoint {n : Fin 3 → ℤ} {ψ : FockSpace}
    {M : Finset Mode} (hψ : SupportedOnSubsets ψ M) (hdisj : Disjoint (pairModes n) M) :
    pairAnnihilate n (pairCreate n ψ) = ψ := by
  change (pairAnnihilate n ∘L pairCreate n) ψ = ContinuousLinearMap.id ℂ FockSpace ψ
  refine clm_apply_eq_of_supportedOnSubsets hψ fun S hSM ↦ ?_
  have hdisjS : Disjoint (pairModes n) S := hdisj.mono_right hSM
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    pairCreate_fockBasisVec_of_disjoint hdisjS, map_smul,
    pairAnnihilate_fockBasisVec_of_subset Finset.subset_union_right,
    Finset.union_sdiff_cancel_right hdisjS.symm, smul_smul, pairSign_mul_self, one_smul]

private lemma numOp_eq_zero_of_notMem {i : Mode} {ψ : FockSpace} {M : Finset Mode}
    (hψ : SupportedOnSubsets ψ M) (hi : i ∉ M) : numOp i ψ = 0 := by
  change numOp i ψ = (0 : FockSpace →L[ℂ] FockSpace) ψ
  refine clm_apply_eq_of_supportedOnSubsets hψ fun S hSM ↦ ?_
  rw [numOp_fockBasisVec_of_notMem (fun h ↦ hi (hSM h)), zero_apply]

private lemma numOp_pairCreate_of_mem_of_disjoint {n : Fin 3 → ℤ} {i : Mode}
    (hi : i ∈ pairModes n) {ψ : FockSpace} {M : Finset Mode}
    (hψ : SupportedOnSubsets ψ M) (hdisj : Disjoint (pairModes n) M) :
    numOp i (pairCreate n ψ) = pairCreate n ψ := by
  change (numOp i ∘L pairCreate n) ψ = pairCreate n ψ
  refine clm_apply_eq_of_supportedOnSubsets hψ fun S hSM ↦ ?_
  rw [ContinuousLinearMap.comp_apply, pairCreate_fockBasisVec_of_disjoint (hdisj.mono_right hSM),
    map_smul, numOp_fockBasisVec_of_mem (Finset.mem_union_right S hi)]

private def bcsFactor (u v : (Fin 3 → ℤ) → ℂ) (n : Fin 3 → ℤ) : FockSpace →L[ℂ] FockSpace :=
  u n • ContinuousLinearMap.id ℂ FockSpace + v n • pairCreate n

private lemma bcsFactor_apply (u v : (Fin 3 → ℤ) → ℂ) (n : Fin 3 → ℤ) (ψ : FockSpace) :
    bcsFactor u v n ψ = u n • ψ + v n • pairCreate n ψ := rfl

private lemma bcsFactor_comp_bcsFactor (u v : (Fin 3 → ℤ) → ℂ) (n m : Fin 3 → ℤ) :
    bcsFactor u v n ∘L bcsFactor u v m = bcsFactor u v m ∘L bcsFactor u v n := by
  ext ψ
  have hp := DFunLike.congr_fun (pairCreate_comp_pairCreate n m) ψ
  simp only [ContinuousLinearMap.comp_apply] at hp
  simp only [bcsFactor_apply, ContinuousLinearMap.comp_apply, map_add, map_smul, smul_add,
    smul_smul, hp, mul_comm (u n) (u m), mul_comm (u n) (v m), mul_comm (v n) (u m),
    mul_comm (v n) (v m)]; abel

private lemma bcsFactor_comp_pairAnnihilate_of_ne (u v : (Fin 3 → ℤ) → ℂ) {n m : Fin 3 → ℤ}
    (hnm : n ≠ m) :
    bcsFactor u v m ∘L pairAnnihilate n = pairAnnihilate n ∘L bcsFactor u v m := by
  ext ψ
  have hp := DFunLike.congr_fun (pairCreate_comp_pairAnnihilate_of_ne (Ne.symm hnm)) ψ
  simp only [ContinuousLinearMap.comp_apply] at hp
  simp only [bcsFactor_apply, ContinuousLinearMap.comp_apply, map_add, map_smul, hp]

private lemma bcsFactor_comp_numOp_of_notMem (u v : (Fin 3 → ℤ) → ℂ) {m : Fin 3 → ℤ} {i : Mode}
    (hi : i ∉ pairModes m) :
    bcsFactor u v m ∘L numOp i = numOp i ∘L bcsFactor u v m := by
  ext ψ
  have hp := DFunLike.congr_fun (pairCreate_comp_numOp_of_notMem hi) ψ
  simp only [ContinuousLinearMap.comp_apply] at hp
  simp only [bcsFactor_apply, ContinuousLinearMap.comp_apply, map_add, map_smul, hp]

private lemma foldr_bcsFactor_perm (u v : (Fin 3 → ℤ) → ℂ) (ψ₀ : FockSpace)
    {l₁ l₂ : List (Fin 3 → ℤ)} (hp : l₁.Perm l₂) :
    l₁.foldr (fun n ψ ↦ bcsFactor u v n ψ) ψ₀ = l₂.foldr (fun n ψ ↦ bcsFactor u v n ψ) ψ₀ := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [List.foldr_cons, ih]
  | swap x y _ =>
    simp only [List.foldr_cons]; exact DFunLike.congr_fun (bcsFactor_comp_bcsFactor u v y x) _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private lemma norm_bcsFactor_of_disjoint {u v : (Fin 3 → ℤ) → ℂ} {n : Fin 3 → ℤ}
    {ψ : FockSpace} {M : Finset Mode} (hψ : SupportedOnSubsets ψ M)
    (hdisj : Disjoint (pairModes n) M) (huv : ‖u n‖ ^ 2 + ‖v n‖ ^ 2 = 1) :
    ‖bcsFactor u v n ψ‖ = ‖ψ‖ := by
  have horth : inner ℂ ψ (pairCreate n ψ) = 0 := by
    rw [pairCreate_def, ContinuousLinearMap.adjoint_inner_right,
      pairAnnihilate_eq_zero_of_disjoint hψ hdisj, inner_zero_left]
  have hnorm_pair : inner ℂ (pairCreate n ψ) (pairCreate n ψ) = inner ℂ ψ ψ := by
    conv_lhs => arg 3; rw [pairCreate_def]
    rw [ContinuousLinearMap.adjoint_inner_right, pairAnnihilate_pairCreate_of_disjoint hψ hdisj]
  have hL : ((‖bcsFactor u v n ψ‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ (bcsFactor u v n ψ) (bcsFactor u v n ψ) := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have hR : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = inner ℂ ψ ψ := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have hsq_c : ((‖bcsFactor u v n ψ‖ ^ 2 : ℝ) : ℂ) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hL, hR, bcsFactor_apply, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, horth, ← inner_conj_symm (pairCreate n ψ) ψ, horth,
      map_zero, hnorm_pair]
    have hu : star (u n) * u n = ((‖u n‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, mul_star_self]
    have hv : star (v n) * v n = ((‖v n‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, mul_star_self]
    calc
      star (u n) * (u n * inner ℂ ψ ψ) + star (u n) * (v n * 0) +
          (star (v n) * (u n * 0) + star (v n) * (v n * inner ℂ ψ ψ))
        = (star (u n) * u n + star (v n) * v n) * inner ℂ ψ ψ := by ring
      _ = (((‖u n‖ ^ 2 + ‖v n‖ ^ 2 : ℝ)) : ℂ) * inner ℂ ψ ψ := by rw [hu, hv, Complex.ofReal_add]
      _ = inner ℂ ψ ψ := by rw [huv, Complex.ofReal_one, one_mul]
  have hsq : ‖bcsFactor u v n ψ‖ ^ 2 = ‖ψ‖ ^ 2 := Complex.ofReal_inj.mp hsq_c
  nlinarith [norm_nonneg (bcsFactor u v n ψ), norm_nonneg ψ]

/-! ### Fermi Sea Outside the Shell & BCS Product States -/

/-- Modes strictly below the Fermi level and outside the interacting shell $\Omega_{L,\mu}$. -/
def fermiSeaOutFinset (L μ : ℝ) : Finset (Fin 3 → ℤ) :=
  (fermiSeaFinset L μ) \ (shellFinset L μ)

/-- Free Fermi sea state $\Psi_{\mathrm{FS}}^{\mathrm{out}}$ on modes outside $\Omega_{L,\mu}$. -/
def fermiSeaOutState (L μ : ℝ) : FockSpace :=
  (fermiSeaOutFinset L μ).toList.foldr (fun n ψ ↦ pairCreate n ψ) fockVacuum

/-- BCS product trial state $\Psi[u,v]$ on $\mathcal{F}_f$. -/
def bcsProductState (L μ : ℝ) (u v : (Fin 3 → ℤ) → ℂ) : FockSpace :=
  (shellFinset L μ).toList.foldr (fun n ψ ↦ u n • ψ + v n • pairCreate n ψ) (fermiSeaOutState L μ)

private lemma bcsProductState_eq_foldr (L μ : ℝ) (u v : (Fin 3 → ℤ) → ℂ) :
    bcsProductState L μ u v =
      (shellFinset L μ).toList.foldr (fun n ψ ↦ bcsFactor u v n ψ) (fermiSeaOutState L μ) := rfl

private lemma foldr_pairCreate_spec :
    ∀ ns : List (Fin 3 → ℤ), ns.Nodup →
      ∃ ε : ℂ, ‖ε‖ = 1 ∧
        ns.foldr (fun n ψ ↦ pairCreate n ψ) fockVacuum =
          ε • fockBasisVec (ns.toFinset.biUnion pairModes)
  | [], _ => ⟨1, norm_one, by simp [fockVacuum]⟩
  | n :: ns, hnd => by
    rw [List.nodup_cons] at hnd
    obtain ⟨ε, hε, ih⟩ := foldr_pairCreate_spec ns hnd.2
    have hdisj : Disjoint (pairModes n) (ns.toFinset.biUnion pairModes) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun m hm ↦ disjoint_pairModes_of_ne fun h ↦ hnd.1 (h ▸ List.mem_toFinset.mp hm)
    refine ⟨ε * pairSign n (ns.toFinset.biUnion pairModes), by simp [hε, pairSign], ?_⟩
    simp only [List.foldr_cons, ih, map_smul, pairCreate_fockBasisVec_of_disjoint hdisj,
      smul_smul, List.toFinset_cons, Finset.biUnion_insert, Finset.union_comm]

private lemma fermiSeaOutState_eq_smul_basis (L μ : ℝ) :
    ∃ ε : ℂ, ‖ε‖ = 1 ∧
      fermiSeaOutState L μ = ε • fockBasisVec ((fermiSeaOutFinset L μ).biUnion pairModes) := by
  obtain ⟨ε, hε, heq⟩ :=
    foldr_pairCreate_spec (fermiSeaOutFinset L μ).toList (Finset.nodup_toList _)
  exact ⟨ε, hε, by simpa [fermiSeaOutState, Finset.toList_toFinset] using heq⟩

private lemma fermiSeaOutState_supported (L μ : ℝ) :
    SupportedOnSubsets (fermiSeaOutState L μ) ((fermiSeaOutFinset L μ).biUnion pairModes) := by
  obtain ⟨ε, _, heq⟩ := fermiSeaOutState_eq_smul_basis L μ
  rw [heq]; exact supportedOnSubsets_smul (supportedOnSubsets_fockBasisVec (Finset.Subset.refl _))

private lemma norm_fermiSeaOutState (L μ : ℝ) : ‖fermiSeaOutState L μ‖ = 1 := by
  obtain ⟨ε, hε, heq⟩ := fermiSeaOutState_eq_smul_basis L μ
  rw [heq, norm_smul, hε, norm_fockBasisVec, mul_one]

private lemma foldr_bcsFactor_supported_and_norm (u v : (Fin 3 → ℤ) → ℂ)
    {M : Finset Mode} {ψ₀ : FockSpace} (hψ₀ : SupportedOnSubsets ψ₀ M) (hnorm₀ : ‖ψ₀‖ = 1) :
    ∀ ns : List (Fin 3 → ℤ), ns.Nodup →
      Disjoint (ns.toFinset.biUnion pairModes) M →
      (∀ n ∈ ns, ‖u n‖ ^ 2 + ‖v n‖ ^ 2 = 1) →
      SupportedOnSubsets (ns.foldr (fun n ψ ↦ bcsFactor u v n ψ) ψ₀)
        (M ∪ ns.toFinset.biUnion pairModes) ∧
      ‖ns.foldr (fun n ψ ↦ bcsFactor u v n ψ) ψ₀‖ = 1
  | [], _, _, _ => ⟨by simpa using hψ₀, hnorm₀⟩
  | n :: ns, hnd, hdisj, huv => by
    rw [List.nodup_cons] at hnd
    have hdisj_ns : Disjoint (ns.toFinset.biUnion pairModes) M :=
      hdisj.mono_left (Finset.biUnion_subset_biUnion_of_subset_left _
        (by simp [Finset.subset_insert]))
    obtain ⟨hsupp_ns, hnorm_ns⟩ := foldr_bcsFactor_supported_and_norm u v hψ₀ hnorm₀ ns hnd.2
      hdisj_ns (fun m hm ↦ huv m (List.mem_cons_of_mem n hm))
    have hdisj_all : Disjoint (pairModes n) (M ∪ ns.toFinset.biUnion pairModes) := by
      refine Finset.disjoint_union_right.mpr
        ⟨hdisj.mono_left (Finset.subset_biUnion_of_mem pairModes (by simp)), ?_⟩
      rw [Finset.disjoint_biUnion_right]
      exact fun m hm ↦ disjoint_pairModes_of_ne fun h ↦ hnd.1 (h ▸ List.mem_toFinset.mp hm)
    refine ⟨?_, ?_⟩
    · simp only [List.foldr_cons, bcsFactor_apply, List.toFinset_cons, Finset.biUnion_insert]
      rw [show M ∪ (pairModes n ∪ ns.toFinset.biUnion pairModes) =
        (M ∪ ns.toFinset.biUnion pairModes) ∪ pairModes n by
          ext x; simp only [Finset.mem_union]; tauto]
      exact supportedOnSubsets_add
        (supportedOnSubsets_smul fun S hS ↦ (hsupp_ns S hS).trans Finset.subset_union_left)
        (supportedOnSubsets_smul (supportedOnSubsets_pairCreate hsupp_ns))
    · simp only [List.foldr_cons]
      rw [norm_bcsFactor_of_disjoint hsupp_ns hdisj_all (huv n (List.mem_cons_self ..)), hnorm_ns]

private lemma shell_disjoint_fermiSeaOut (L μ : ℝ) :
    Disjoint ((shellFinset L μ).toList.toFinset.biUnion pairModes)
      ((fermiSeaOutFinset L μ).biUnion pairModes) := by
  rw [Finset.toList_toFinset, Finset.disjoint_biUnion_left]
  intro n hn; rw [Finset.disjoint_biUnion_right]
  exact fun m hm ↦ disjoint_pairModes_of_ne fun h ↦ (Finset.mem_sdiff.mp hm).2 (h ▸ hn)

private lemma bcsProductState_supported_and_norm {L μ : ℝ} {u v : (Fin 3 → ℤ) → ℂ}
    (huv : ∀ n ∈ shellFinset L μ, ‖u n‖ ^ 2 + ‖v n‖ ^ 2 = 1) :
    SupportedOnSubsets (bcsProductState L μ u v)
      ((fermiSeaOutFinset L μ ∪ shellFinset L μ).biUnion pairModes) ∧
    ‖bcsProductState L μ u v‖ = 1 := by
  obtain ⟨hsupp, hnorm⟩ := foldr_bcsFactor_supported_and_norm u v (fermiSeaOutState_supported L μ)
    (norm_fermiSeaOutState L μ) (shellFinset L μ).toList (Finset.nodup_toList _)
    (shell_disjoint_fermiSeaOut L μ) (fun n hn ↦ huv n (Finset.mem_toList.mp hn))
  rw [Finset.toList_toFinset] at hsupp
  rw [bcsProductState_eq_foldr]
  refine ⟨fun S hS ↦ (hsupp S hS).trans ?_, hnorm⟩
  intro x hx
  simp only [Finset.mem_union, Finset.mem_biUnion] at hx ⊢
  rcases hx with ⟨n, hn, hxn⟩ | ⟨n, hn, hxn⟩
  · exact ⟨n, Or.inl hn, hxn⟩
  · exact ⟨n, Or.inr hn, hxn⟩

/-- The BCS product state $\Psi[u,v]$ has unit norm when $|u_p|^2 + |v_p|^2 = 1$ on
$\Omega_{L,\mu}$. -/
theorem norm_bcsProductState {L μ : ℝ} {u v : (Fin 3 → ℤ) → ℂ}
    (huv : ∀ n ∈ shellFinset L μ, ‖u n‖ ^ 2 + ‖v n‖ ^ 2 = 1) :
    ‖bcsProductState L μ u v‖ = 1 :=
  (bcsProductState_supported_and_norm huv).2

/-- The BCS product state $\Psi[u,v]$ is nonzero. -/
theorem bcsProductState_ne_zero {L μ : ℝ} {u v : (Fin 3 → ℤ) → ℂ}
    (huv : ∀ n ∈ shellFinset L μ, ‖u n‖ ^ 2 + ‖v n‖ ^ 2 = 1) :
    bcsProductState L μ u v ≠ 0 := fun h0 ↦ by
  have h1 := norm_bcsProductState huv; rw [h0, norm_zero] at h1; norm_num at h1

/-- The BCS product state $\Psi[u,v]$ lies in the kinetic quadratic form domain
`InFormDomain L μ`. -/
theorem bcsProductState_inFormDomain {L μ : ℝ} {u v : (Fin 3 → ℤ) → ℂ}
    (huv : ∀ n ∈ shellFinset L μ, ‖u n‖ ^ 2 + ‖v n‖ ^ 2 = 1) :
    InFormDomain L μ (bcsProductState L μ u v) := by
  have hsupp := (bcsProductState_supported_and_norm huv).1
  let M := (fermiSeaOutFinset L μ ∪ shellFinset L μ).biUnion pairModes
  refine summable_of_ne_finset_zero (s := M.powerset) fun S hS ↦ ?_
  have hnot : ¬ S ⊆ M := by simpa [Finset.mem_powerset] using hS
  have hzero : (bcsProductState L μ u v) S = 0 := by by_contra hne; exact hnot (hsupp S hne)
  simp [hzero]

private lemma foldr_bcsFactor_erase_front (u v : (Fin 3 → ℤ) → ℂ)
    {M : Finset Mode} {ψ₀ : FockSpace} (hψ₀ : SupportedOnSubsets ψ₀ M) (hnorm₀ : ‖ψ₀‖ = 1)
    {ns : List (Fin 3 → ℤ)} (hnd : ns.Nodup) (hdisj : Disjoint (ns.toFinset.biUnion pairModes) M)
    (huv : ∀ m ∈ ns, ‖u m‖ ^ 2 + ‖v m‖ ^ 2 = 1) {n : Fin 3 → ℤ} (hn : n ∈ ns) :
    let ψ' := (ns.erase n).foldr (fun m ψ ↦ bcsFactor u v m ψ) ψ₀
    ‖ψ'‖ = 1 ∧
      SupportedOnSubsets ψ' (M ∪ (ns.erase n).toFinset.biUnion pairModes) ∧
      Disjoint (pairModes n) (M ∪ (ns.erase n).toFinset.biUnion pairModes) ∧
      ns.foldr (fun m ψ ↦ bcsFactor u v m ψ) ψ₀ = bcsFactor u v n ψ' := by
  have hsub_erase : (ns.erase n).toFinset ⊆ ns.toFinset := fun k hk ↦
    List.mem_toFinset.mpr (List.mem_of_mem_erase (List.mem_toFinset.mp hk))
  obtain ⟨hsupp', hnorm'⟩ := foldr_bcsFactor_supported_and_norm u v hψ₀ hnorm₀ (ns.erase n)
    (hnd.erase n) (hdisj.mono_left (Finset.biUnion_subset_biUnion_of_subset_left _ hsub_erase))
    (fun m hm ↦ huv m (List.mem_of_mem_erase hm))
  have hdisj_n : Disjoint (pairModes n) (M ∪ (ns.erase n).toFinset.biUnion pairModes) := by
    refine Finset.disjoint_union_right.mpr
      ⟨hdisj.mono_left (Finset.subset_biUnion_of_mem pairModes (List.mem_toFinset.mpr hn)), ?_⟩
    rw [Finset.disjoint_biUnion_right]
    exact fun m hm ↦ disjoint_pairModes_of_ne (n := n) (m := m) fun h ↦ by
      have hm' : m ∈ ns.erase n := List.mem_toFinset.mp hm
      subst h
      exact notMem_erase_of_nodup hnd n hm'
  refine ⟨hnorm', hsupp', hdisj_n, ?_⟩
  rw [foldr_bcsFactor_perm u v ψ₀ (List.perm_cons_erase hn), List.foldr_cons]

private lemma bcsProductState_factor_front {L μ : ℝ} {u v : (Fin 3 → ℤ) → ℂ}
    {n : Fin 3 → ℤ} (hn : n ∈ shellFinset L μ)
    (huv : ∀ m ∈ shellFinset L μ, ‖u m‖ ^ 2 + ‖v m‖ ^ 2 = 1) :
    ∃ ψ' : FockSpace, ‖ψ'‖ = 1 ∧
      (∃ M' : Finset Mode, SupportedOnSubsets ψ' M' ∧ Disjoint (pairModes n) M') ∧
      bcsProductState L μ u v = bcsFactor u v n ψ' := by
  obtain ⟨hnorm', hsupp', hdisj_n, heq⟩ := foldr_bcsFactor_erase_front u v
    (fermiSeaOutState_supported L μ) (norm_fermiSeaOutState L μ) (Finset.nodup_toList _)
    (shell_disjoint_fermiSeaOut L μ) (fun m hm ↦ huv m (Finset.mem_toList.mp hm))
    (Finset.mem_toList.mpr hn)
  exact ⟨_, hnorm', ⟨_, hsupp', hdisj_n⟩, heq⟩

private lemma pairAnnihilate_bcsFactor_of_disjoint (u v : (Fin 3 → ℤ) → ℂ) {n : Fin 3 → ℤ}
    {ψ : FockSpace} {M : Finset Mode} (hψ : SupportedOnSubsets ψ M)
    (hdisj : Disjoint (pairModes n) M) :
    pairAnnihilate n (bcsFactor u v n ψ) = v n • ψ := by
  rw [bcsFactor_apply, map_add, map_smul, map_smul,
    pairAnnihilate_eq_zero_of_disjoint hψ hdisj,
    pairAnnihilate_pairCreate_of_disjoint hψ hdisj, smul_zero, zero_add]

private lemma inner_bcsProductState_numOp_pairMode {L μ : ℝ} {u v : (Fin 3 → ℤ) → ℂ}
    {n : Fin 3 → ℤ} (hn : n ∈ shellFinset L μ) {i : Mode} (hi : i ∈ pairModes n)
    (huv : ∀ m ∈ shellFinset L μ, ‖u m‖ ^ 2 + ‖v m‖ ^ 2 = 1) :
    inner ℂ (bcsProductState L μ u v) (numOp i (bcsProductState L μ u v)) =
      ((‖v n‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨ψ', hnorm', ⟨M', hsupp', hdisj'⟩, hfac⟩ := bcsProductState_factor_front hn huv
  have horth : inner ℂ ψ' (pairCreate n ψ') = 0 := by
    rw [pairCreate_def, ContinuousLinearMap.adjoint_inner_right,
      pairAnnihilate_eq_zero_of_disjoint hsupp' hdisj', inner_zero_left]
  have hpair_self : inner ℂ (pairCreate n ψ') (pairCreate n ψ') = 1 := by
    conv_lhs => arg 3; rw [pairCreate_def]
    rw [ContinuousLinearMap.adjoint_inner_right,
      pairAnnihilate_pairCreate_of_disjoint hsupp' hdisj']
    simp [inner_self_eq_norm_sq_to_K, hnorm']
  rw [hfac, bcsFactor_apply, map_add, map_smul, map_smul,
    numOp_eq_zero_of_notMem hsupp' (Finset.disjoint_left.mp hdisj' hi),
    numOp_pairCreate_of_mem_of_disjoint hi hsupp' hdisj', smul_zero, zero_add,
    inner_add_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    horth, hpair_self, mul_zero, mul_zero, zero_add, mul_one, mul_comm, mul_starRingEnd_self]

/-- Spin-up occupation expectation
$\langle \Psi[u,v], a^*_{p,\uparrow} a_{p,\uparrow} \Psi[u,v]\rangle = |v_p|^2$. -/
theorem inner_bcsProductState_numOp_up {L μ : ℝ} {u v : (Fin 3 → ℤ) → ℂ}
    {n : Fin 3 → ℤ} (hn : n ∈ shellFinset L μ)
    (huv : ∀ m ∈ shellFinset L μ, ‖u m‖ ^ 2 + ‖v m‖ ^ 2 = 1) :
    inner ℂ (bcsProductState L μ u v) (numOp (n, true) (bcsProductState L μ u v)) =
      ((‖v n‖ ^ 2 : ℝ) : ℂ) :=
  inner_bcsProductState_numOp_pairMode hn (by simp [pairModes]) huv

/-- Spin-down occupation expectation
$\langle \Psi[u,v], a^*_{-p,\downarrow} a_{-p,\downarrow} \Psi[u,v]\rangle = |v_p|^2$. -/
theorem inner_bcsProductState_numOp_down {L μ : ℝ} {u v : (Fin 3 → ℤ) → ℂ}
    {n : Fin 3 → ℤ} (hn : n ∈ shellFinset L μ)
    (huv : ∀ m ∈ shellFinset L μ, ‖u m‖ ^ 2 + ‖v m‖ ^ 2 = 1) :
    inner ℂ (bcsProductState L μ u v) (numOp (-n, false) (bcsProductState L μ u v)) =
      ((‖v n‖ ^ 2 : ℝ) : ℂ) :=
  inner_bcsProductState_numOp_pairMode hn (by simp [pairModes]) huv

/-- Pair annihilation expectation $\langle \Psi[u,v], b_p \Psi[u,v]\rangle = \overline{u_p} v_p$. -/
theorem inner_bcsProductState_pairAnnihilate {L μ : ℝ} {u v : (Fin 3 → ℤ) → ℂ}
    {n : Fin 3 → ℤ} (hn : n ∈ shellFinset L μ)
    (huv : ∀ m ∈ shellFinset L μ, ‖u m‖ ^ 2 + ‖v m‖ ^ 2 = 1) :
    inner ℂ (bcsProductState L μ u v) (pairAnnihilate n (bcsProductState L μ u v)) =
      star (u n) * v n := by
  obtain ⟨ψ', hnorm', ⟨M', hsupp', hdisj'⟩, hfac⟩ := bcsProductState_factor_front hn huv
  have horth : inner ℂ (pairCreate n ψ') ψ' = 0 := by
    rw [← inner_conj_symm, pairCreate_def, ContinuousLinearMap.adjoint_inner_right,
      pairAnnihilate_eq_zero_of_disjoint hsupp' hdisj', inner_zero_left, map_zero]
  have hself : inner ℂ ψ' ψ' = 1 := by simp [inner_self_eq_norm_sq_to_K, hnorm']
  rw [hfac, pairAnnihilate_bcsFactor_of_disjoint u v hsupp' hdisj', bcsFactor_apply,
    inner_add_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    hself, horth, starRingEnd_apply]
  ring

/-- Pair-pair correlation
$\langle \Psi[u,v], b_p^* b_q \Psi[u,v]\rangle =
u_p \overline{v_p} \overline{u_q} v_q + \delta_{pq} |v_p|^4$. -/
theorem inner_bcsProductState_pairCreate_pairAnnihilate {L μ : ℝ} {u v : (Fin 3 → ℤ) → ℂ}
    {n m : Fin 3 → ℤ} (hn : n ∈ shellFinset L μ) (hm : m ∈ shellFinset L μ)
    (huv : ∀ k ∈ shellFinset L μ, ‖u k‖ ^ 2 + ‖v k‖ ^ 2 = 1) :
    inner ℂ (bcsProductState L μ u v)
        ((pairCreate n ∘L pairAnnihilate m) (bcsProductState L μ u v)) =
      (u n * star (v n)) * (star (u m) * v m) +
        if n = m then ((‖v n‖ ^ 4 : ℝ) : ℂ) else 0 := by
  rw [ContinuousLinearMap.comp_apply, pairCreate_def, ContinuousLinearMap.adjoint_inner_right]
  by_cases hnm : n = m
  · subst hnm
    obtain ⟨ψ', hnorm', ⟨M', hsupp', hdisj'⟩, hfac⟩ := bcsProductState_factor_front hn huv
    have hself : inner ℂ ψ' ψ' = 1 := by simp [inner_self_eq_norm_sq_to_K, hnorm']
    have h1 : inner ℂ (pairAnnihilate n (bcsProductState L μ u v))
        (pairAnnihilate n (bcsProductState L μ u v)) = ((‖v n‖ ^ 2 : ℝ) : ℂ) := by
      rw [hfac, pairAnnihilate_bcsFactor_of_disjoint u v hsupp' hdisj', inner_smul_left,
        inner_smul_right, hself, mul_one, mul_comm, mul_starRingEnd_self]
    rw [h1, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    have hv : star (v n) * v n = ((‖v n‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, mul_star_self]
    symm; calc
      (u n * star (v n)) * (star (u n) * v n) + ((‖v n‖ ^ 4 : ℝ) : ℂ)
        = (u n * star (u n)) * (star (v n) * v n) + ((‖v n‖ ^ 4 : ℝ) : ℂ) := by ring
      _ = (((‖u n‖ ^ 2 + ‖v n‖ ^ 2) * ‖v n‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_star_self, hv]; push_cast; ring
      _ = ((‖v n‖ ^ 2 : ℝ) : ℂ) := by rw [huv n hn, one_mul]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hnm h).elim), add_zero]
    have hdisj0 := shell_disjoint_fermiSeaOut L μ
    obtain ⟨_, _, hdisj_n1, hfac1⟩ := foldr_bcsFactor_erase_front u v
      (fermiSeaOutState_supported L μ) (norm_fermiSeaOutState L μ) (Finset.nodup_toList _) hdisj0
      (fun k hk ↦ huv k (Finset.mem_toList.mp hk)) (Finset.mem_toList.mpr hn)
    let ns1 := (shellFinset L μ).toList.erase n
    have hdisj1 : Disjoint (ns1.toFinset.biUnion pairModes)
        ((fermiSeaOutFinset L μ).biUnion pairModes) :=
      hdisj0.mono_left (Finset.biUnion_subset_biUnion_of_subset_left _ fun k hk ↦
        List.mem_toFinset.mpr (List.mem_of_mem_erase (List.mem_toFinset.mp hk)))
    obtain ⟨hnorm'', hsupp'', hdisj_m, hfac2_sub⟩ := foldr_bcsFactor_erase_front u v
      (fermiSeaOutState_supported L μ) (norm_fermiSeaOutState L μ)
      ((Finset.nodup_toList _).erase n) hdisj1
      (fun k hk ↦ huv k (Finset.mem_toList.mp (List.mem_of_mem_erase hk)))
      ((List.mem_erase_of_ne (Ne.symm hnm)).mpr (Finset.mem_toList.mpr hm))
    let ψ'' := (ns1.erase m).foldr (fun k ψ ↦ bcsFactor u v k ψ) (fermiSeaOutState L μ)
    have hdisj_n : Disjoint (pairModes n)
        ((fermiSeaOutFinset L μ).biUnion pairModes ∪ (ns1.erase m).toFinset.biUnion pairModes) :=
      hdisj_n1.mono_right (Finset.union_subset_union_right
        (Finset.biUnion_subset_biUnion_of_subset_left _ fun k hk ↦
          List.mem_toFinset.mpr (List.mem_of_mem_erase (List.mem_toFinset.mp hk))))
    have hfac2 : bcsProductState L μ u v = bcsFactor u v n (bcsFactor u v m ψ'') := by
      rw [bcsProductState_eq_foldr, hfac1, hfac2_sub]
    have hann_n : pairAnnihilate n (bcsProductState L μ u v) =
        (v n * u m) • ψ'' + (v n * v m) • pairCreate m ψ'' := by
      rw [hfac2, ← ContinuousLinearMap.comp_apply (bcsFactor u v n), bcsFactor_comp_bcsFactor,
        ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.comp_apply (pairAnnihilate n) (bcsFactor u v m),
        ← bcsFactor_comp_pairAnnihilate_of_ne u v hnm, ContinuousLinearMap.comp_apply,
        pairAnnihilate_bcsFactor_of_disjoint u v hsupp'' hdisj_n]
      simp only [bcsFactor_apply, map_smul, smul_add, smul_smul]; rfl
    have hann_m : pairAnnihilate m (bcsProductState L μ u v) =
        (u n * v m) • ψ'' + (v n * v m) • pairCreate n ψ'' := by
      rw [hfac2, ← ContinuousLinearMap.comp_apply (pairAnnihilate m) (bcsFactor u v n),
        ← bcsFactor_comp_pairAnnihilate_of_ne u v (Ne.symm hnm), ContinuousLinearMap.comp_apply,
        pairAnnihilate_bcsFactor_of_disjoint u v hsupp'' hdisj_m]
      simp only [bcsFactor_apply, map_smul, smul_add, smul_smul, mul_comm (v m)]; rfl
    have horth_n : inner ℂ ψ'' (pairCreate n ψ'') = 0 := by
      rw [pairCreate_def, ContinuousLinearMap.adjoint_inner_right,
        pairAnnihilate_eq_zero_of_disjoint hsupp'' hdisj_n, inner_zero_left]
    have horth_m : inner ℂ (pairCreate m ψ'') ψ'' = 0 := by
      rw [← inner_conj_symm, pairCreate_def, ContinuousLinearMap.adjoint_inner_right,
        pairAnnihilate_eq_zero_of_disjoint hsupp'' hdisj_m, inner_zero_left, map_zero]
    have horth_mn : inner ℂ (pairCreate m ψ'') (pairCreate n ψ'') = 0 := by
      conv_lhs => arg 3; rw [pairCreate_def]
      rw [ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.comp_apply (pairAnnihilate n) (pairCreate m),
        ← pairCreate_comp_pairAnnihilate_of_ne (Ne.symm hnm), ContinuousLinearMap.comp_apply,
        pairAnnihilate_eq_zero_of_disjoint hsupp'' hdisj_n, map_zero, inner_zero_left]
    have hnorm_ψ'' : ‖ψ''‖ = 1 := hnorm''
    have hself : inner ℂ ψ'' ψ'' = 1 := by simp [inner_self_eq_norm_sq_to_K, hnorm_ψ'']
    rw [hann_n, hann_m, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      hself, horth_n, horth_m, horth_mn, starRingEnd_apply, starRingEnd_apply, star_mul, star_mul]
    ring

/-! ### Product-State Energy Evaluation and Upper Bound -/

private lemma re_inner_numOp_eq_tsum (i : Mode) (ψ : FockSpace) :
    RCLike.re (inner ℂ ψ (numOp i ψ)) =
      ∑' S : Finset Mode, if i ∈ S then ‖ψ S‖ ^ 2 else 0 := by
  have h1 : inner ℂ ψ (numOp i ψ) = inner ℂ (annihilate i ψ) (annihilate i ψ) := by
    rw [numOp_def, ContinuousLinearMap.comp_apply, create_def,
      ContinuousLinearMap.adjoint_inner_right]
  have hp2 : 0 < (2 : ENNReal).toReal := by norm_num
  have hnorm := lp.norm_rpow_eq_tsum hp2 (annihilate i ψ)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
  have hre : RCLike.re (inner ℂ (annihilate i ψ) (annihilate i ψ)) = ‖annihilate i ψ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
  rw [h1, hre, hnorm]
  let e : {S : Finset Mode // i ∉ S} ≃ {T : Finset Mode // i ∈ T} :=
    { toFun := fun S ↦ ⟨insert i S.1, Finset.mem_insert_self i S.1⟩
      invFun := fun T ↦ ⟨T.1.erase i, Finset.notMem_erase i T.1⟩
      left_inv := fun S ↦ Subtype.ext (Finset.erase_insert S.2)
      right_inv := fun T ↦ Subtype.ext (Finset.insert_erase T.2) }
  have hsub1 : ∑' S : Finset Mode, ‖(annihilate i ψ) S‖ ^ 2 =
      ∑' S : {S : Finset Mode // i ∉ S}, ‖ψ (insert i S.1)‖ ^ 2 := by
    have heq : (fun S : Finset Mode ↦ ‖(annihilate i ψ) S‖ ^ 2) =
        {S : Finset Mode | i ∉ S}.indicator (fun S ↦ ‖ψ (insert i S)‖ ^ 2) := by
      ext S; by_cases hi : i ∈ S <;> simp [annihilate_apply, Set.indicator, hi]
    rw [heq]; exact (tsum_subtype {S : Finset Mode | i ∉ S} (fun S ↦ ‖ψ (insert i S)‖ ^ 2)).symm
  have hsub2 : (∑' T : Finset Mode, if i ∈ T then ‖ψ T‖ ^ 2 else 0) =
      ∑' T : {T : Finset Mode // i ∈ T}, ‖ψ T.1‖ ^ 2 := by
    have heq : (fun T : Finset Mode ↦ if i ∈ T then ‖ψ T‖ ^ 2 else 0) =
        {T : Finset Mode | i ∈ T}.indicator (fun T ↦ ‖ψ T‖ ^ 2) := by
      ext T; by_cases hi : i ∈ T <;> simp [Set.indicator, hi]
    rw [heq]; exact (tsum_subtype {T : Finset Mode | i ∈ T} (fun T ↦ ‖ψ T‖ ^ 2)).symm
  rw [hsub1, hsub2]; exact e.tsum_eq (fun T : {T : Finset Mode // i ∈ T} ↦ ‖ψ T.1‖ ^ 2)

private lemma kineticForm_eq_sum_numOp {L μ : ℝ} {ψ : FockSpace} {M : Finset Mode}
    (hψ : SupportedOnSubsets ψ M) :
    kineticForm L μ ψ = ∑ i ∈ M, modeEnergy L μ i.1 * RCLike.re (inner ℂ ψ (numOp i ψ)) := by
  rw [kineticForm_def]
  have htsum_eq : ∀ f : Finset Mode → ℝ, (∀ S, ψ S = 0 → f S = 0) →
      ∑' S : Finset Mode, f S = ∑ S ∈ M.powerset, f S := fun f hf ↦ tsum_eq_sum fun S hS ↦ by
    have hnot : ¬ S ⊆ M := by simpa [Finset.mem_powerset] using hS
    exact hf S (by by_contra hne; exact hnot (hψ S hne))
  rw [htsum_eq _ (fun S hS ↦ by simp [hS])]
  have hbasis : ∀ S ∈ M.powerset, basisKineticEnergy L μ S * ‖ψ S‖ ^ 2 =
      ∑ i ∈ M, if i ∈ S then modeEnergy L μ i.1 * ‖ψ S‖ ^ 2 else 0 := by
    intro S hS; rw [Finset.mem_powerset] at hS
    rw [basisKineticEnergy_def, Finset.sum_mul, ← Finset.sum_filter]
    congr 1; ext x; simp only [Finset.mem_filter]; have := @hS x; tauto
  calc
    ∑ S ∈ M.powerset, basisKineticEnergy L μ S * ‖ψ S‖ ^ 2
      = ∑ S ∈ M.powerset, ∑ i ∈ M, if i ∈ S then modeEnergy L μ i.1 * ‖ψ S‖ ^ 2 else 0 :=
        Finset.sum_congr rfl hbasis
    _ = ∑ i ∈ M, ∑ S ∈ M.powerset, if i ∈ S then modeEnergy L μ i.1 * ‖ψ S‖ ^ 2 else 0 :=
        Finset.sum_comm
    _ = ∑ i ∈ M, modeEnergy L μ i.1 * ∑ S ∈ M.powerset, if i ∈ S then ‖ψ S‖ ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> ring
    _ = ∑ i ∈ M, modeEnergy L μ i.1 * RCLike.re (inner ℂ ψ (numOp i ψ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [re_inner_numOp_eq_tsum, htsum_eq _ (fun S hS ↦ by simp [hS])]

private lemma foldr_bcsFactor_comm_op (u v : (Fin 3 → ℤ) → ℂ) (A : FockSpace →L[ℂ] FockSpace)
    (φ : FockSpace) :
    ∀ ns : List (Fin 3 → ℤ),
      (∀ m ∈ ns, bcsFactor u v m ∘L A = A ∘L bcsFactor u v m) →
      A (ns.foldr (fun m ψ ↦ bcsFactor u v m ψ) φ) =
        ns.foldr (fun m ψ ↦ bcsFactor u v m ψ) (A φ)
  | [], _ => rfl
  | m :: ms, hcomm => by
    simp only [List.foldr_cons]
    rw [← ContinuousLinearMap.comp_apply A (bcsFactor u v m),
      ← hcomm m (List.mem_cons_self ..), ContinuousLinearMap.comp_apply,
      foldr_bcsFactor_comm_op u v A φ ms (fun k hk ↦ hcomm k (List.mem_cons_of_mem m hk))]

private lemma inner_bcsProductState_numOp_out {L μ : ℝ} {u v : (Fin 3 → ℤ) → ℂ}
    (huv : ∀ m ∈ shellFinset L μ, ‖u m‖ ^ 2 + ‖v m‖ ^ 2 = 1)
    {n : Fin 3 → ℤ} (hn : n ∈ fermiSeaOutFinset L μ) {i : Mode} (hi : i ∈ pairModes n) :
    inner ℂ (bcsProductState L μ u v) (numOp i (bcsProductState L μ u v)) = 1 := by
  have hcomm : ∀ m ∈ (shellFinset L μ).toList,
      bcsFactor u v m ∘L numOp i = numOp i ∘L bcsFactor u v m := fun m hm ↦
    bcsFactor_comp_numOp_of_notMem u v fun him ↦ Finset.disjoint_left.mp
      (disjoint_pairModes_of_ne (n := n) (m := m) fun h ↦
        (Finset.mem_sdiff.mp hn).2 (h.symm ▸ Finset.mem_toList.mp hm)) hi him
  have hcomm_fold : numOp i (bcsProductState L μ u v) = bcsProductState L μ u v := by
    rw [bcsProductState_eq_foldr,
      foldr_bcsFactor_comm_op u v (numOp i) (fermiSeaOutState L μ) _ hcomm]
    obtain ⟨ε, _, heq⟩ := fermiSeaOutState_eq_smul_basis L μ
    rw [heq, map_smul, numOp_fockBasisVec_of_mem (Finset.mem_biUnion.mpr ⟨n, hn, hi⟩)]
  simp [hcomm_fold, inner_self_eq_norm_sq_to_K, norm_bcsProductState huv]

private lemma kineticForm_bcsProductState {L μ : ℝ} (hL : 0 < L) {u v : (Fin 3 → ℤ) → ℂ}
    (huv : ∀ n ∈ shellFinset L μ, ‖u n‖ ^ 2 + ‖v n‖ ^ 2 = 1) :
    kineticForm L μ (bcsProductState L μ u v) =
      fermiSeaEnergyFin L μ +
        2 * ∑ n ∈ shellFinset L μ,
          modeEnergy L μ n * (‖v n‖ ^ 2 - if ‖latticePoint L n‖ ^ 2 < μ then 1 else 0) := by
  let ψ := bcsProductState L μ u v
  have hdisj_sets : Disjoint (fermiSeaOutFinset L μ) (shellFinset L μ) := Finset.sdiff_disjoint
  rw [kineticForm_eq_sum_numOp (bcsProductState_supported_and_norm huv).1,
    Finset.sum_biUnion (fun _ _ _ _ hnm ↦ disjoint_pairModes_of_ne hnm),
    Finset.sum_union hdisj_sets]
  have hpair_sum : ∀ n : Fin 3 → ℤ,
      ∑ i ∈ pairModes n, modeEnergy L μ i.1 * RCLike.re (inner ℂ ψ (numOp i ψ)) =
        modeEnergy L μ n *
          (RCLike.re (inner ℂ ψ (numOp (n, true) ψ)) +
            RCLike.re (inner ℂ ψ (numOp (-n, false) ψ))) := fun n ↦ by
    simp only [pairModes, Finset.sum_pair (show (n, true) ≠ (-n, false) by simp), modeEnergy_neg]
    ring
  have hout_sum :
      ∑ n ∈ fermiSeaOutFinset L μ,
        ∑ i ∈ pairModes n, modeEnergy L μ i.1 * RCLike.re (inner ℂ ψ (numOp i ψ)) =
      2 * ∑ n ∈ fermiSeaOutFinset L μ, modeEnergy L μ n := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [hpair_sum, inner_bcsProductState_numOp_out huv hn (by simp [pairModes]),
      inner_bcsProductState_numOp_out huv hn (by simp [pairModes])]
    simp only [RCLike.re_to_complex, Complex.one_re]; ring
  have hshell_sum :
      ∑ n ∈ shellFinset L μ,
        ∑ i ∈ pairModes n, modeEnergy L μ i.1 * RCLike.re (inner ℂ ψ (numOp i ψ)) =
      2 * ∑ n ∈ shellFinset L μ, modeEnergy L μ n * ‖v n‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [hpair_sum, inner_bcsProductState_numOp_up hn huv, inner_bcsProductState_numOp_down hn huv]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]; ring
  rw [hout_sum, hshell_sum]
  have hfs_split :
      ∑ n ∈ fermiSeaFinset L μ, modeEnergy L μ n =
        (∑ n ∈ fermiSeaOutFinset L μ, modeEnergy L μ n) +
          ∑ n ∈ shellFinset L μ,
            modeEnergy L μ n * (if ‖latticePoint L n‖ ^ 2 < μ then 1 else 0) := by
    have hunion : fermiSeaFinset L μ =
        fermiSeaOutFinset L μ ∪ (fermiSeaFinset L μ ∩ shellFinset L μ) := by
      ext n; simp only [fermiSeaOutFinset, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hdisj_fs : Disjoint (fermiSeaOutFinset L μ) (fermiSeaFinset L μ ∩ shellFinset L μ) :=
      Finset.disjoint_left.mpr fun n hn1 hn2 ↦
        (Finset.mem_sdiff.mp hn1).2 (Finset.mem_inter.mp hn2).2
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj_fs]; congr 1
    have hfilter : (shellFinset L μ).filter (fun n ↦ ‖latticePoint L n‖ ^ 2 < μ) =
        fermiSeaFinset L μ ∩ shellFinset L μ := by
      ext n; simp only [Finset.mem_filter, Finset.mem_inter, mem_fermiSeaFinset_iff hL]; tauto
    rw [← hfilter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
  rw [fermiSeaEnergyFin_def, hfs_split, mul_add, add_assoc]
  congr 1; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

private lemma re_inner_bcsProductState_interactionOp {L μ g : ℝ} (hL : 0 < L) (hμ : 1 < μ)
    (hg : 0 < g) {u v : (Fin 3 → ℤ) → ℂ}
    (huv : ∀ n ∈ shellFinset L μ, ‖u n‖ ^ 2 + ‖v n‖ ^ 2 = 1) :
    RCLike.re (inner ℂ (bcsProductState L μ u v) (interactionOp L μ g (bcsProductState L μ u v))) =
      -(g / (Real.sqrt μ * L ^ 3)) * ‖∑ n ∈ shellFinset L μ, star (u n) * v n‖ ^ 2 -
        (g / (Real.sqrt μ * L ^ 3)) * ∑ n ∈ shellFinset L μ, (‖v n‖ ^ 2) ^ 2 := by
  let ψ := bcsProductState L μ u v
  let c : ℝ := g / (Real.sqrt μ * L ^ 3)
  have hZ_adj : (pairFieldZ L μ g).adjoint = ((c : ℂ) • ∑ n ∈ shellFinset L μ, pairCreate n) := by
    refine ContinuousLinearMap.ext fun φ ↦ ext_inner_left ℂ fun η ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, pairFieldZ_def]
    simp only [smul_apply, sum_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum,
      Complex.conj_ofReal]
    dsimp [c]; congr 1; exact Finset.sum_congr rfl fun n _ ↦ by
      rw [pairCreate_def, ContinuousLinearMap.adjoint_inner_right]
  have hinter :
      inner ℂ ψ (interactionOp L μ g ψ) =
        -(((Real.sqrt μ * L ^ 3 / g : ℝ) : ℂ) * ((c : ℂ) * (c : ℂ))) *
          ∑ n ∈ shellFinset L μ, ∑ m ∈ shellFinset L μ,
            inner ℂ ψ ((pairCreate n ∘L pairAnnihilate m) ψ) := by
    rw [interactionOp_def, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
      hZ_adj, pairFieldZ_def]
    simp only [sum_apply, smul_apply, inner_neg_right, inner_smul_right, inner_sum, map_sum,
      map_smul, ← Finset.mul_sum, ContinuousLinearMap.comp_apply]
    rw [Finset.sum_comm]; ring
  have hconst : ((Real.sqrt μ * L ^ 3 / g : ℝ) : ℂ) * ((c : ℂ) * (c : ℂ)) = (c : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1; dsimp [c]
    have hμ0 : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hL0 : L ≠ 0 := hL.ne'; have hg0 : g ≠ 0 := hg.ne'
    field_simp
  rw [hinter, hconst]
  have hdouble :
      (∑ n ∈ shellFinset L μ, ∑ m ∈ shellFinset L μ,
          inner ℂ ψ ((pairCreate n ∘L pairAnnihilate m) ψ)) =
        ((‖∑ n ∈ shellFinset L μ, star (u n) * v n‖ ^ 2 : ℝ) : ℂ) +
          ((∑ n ∈ shellFinset L μ, (‖v n‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
    calc
      ∑ n ∈ shellFinset L μ, ∑ m ∈ shellFinset L μ,
          inner ℂ ψ ((pairCreate n ∘L pairAnnihilate m) ψ)
        = ∑ n ∈ shellFinset L μ, ∑ m ∈ shellFinset L μ,
            ((u n * star (v n)) * (star (u m) * v m) +
              if n = m then ((‖v n‖ ^ 4 : ℝ) : ℂ) else 0) :=
          Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun m hm ↦
            inner_bcsProductState_pairCreate_pairAnnihilate hn hm huv
      _ = (∑ n ∈ shellFinset L μ, u n * star (v n)) * (∑ m ∈ shellFinset L μ, star (u m) * v m) +
            ∑ n ∈ shellFinset L μ, ((‖v n‖ ^ 4 : ℝ) : ℂ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_mul_sum]
          congr 1; exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]
      _ = ((‖∑ n ∈ shellFinset L μ, star (u n) * v n‖ ^ 2 : ℝ) : ℂ) +
            ((∑ n ∈ shellFinset L μ, (‖v n‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
          have hconj : (∑ n ∈ shellFinset L μ, u n * star (v n)) =
              star (∑ n ∈ shellFinset L μ, star (u n) * v n) := by
            simp only [star_sum, star_mul, star_star, mul_comm (u _)]
          rw [hconj, mul_comm (star (∑ n ∈ shellFinset L μ, star (u n) * v n)),
            mul_star_self, Complex.ofReal_sum]
          congr 2; funext n; congr 1; ring
  rw [hdouble, neg_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
    RCLike.re_to_complex, Complex.ofReal_re]
  dsimp [c]; ring

/-- **Lemma 3.1 (`lem:product-energy`)**: Exact reduced BCS quadratic form evaluated in the
BCS product trial state $\Psi[u,v]$. -/
theorem bcsQuadForm_bcsProductState {L μ g : ℝ} (hL : 0 < L) (hμ : 1 < μ) (hg : 0 < g)
    {u v : (Fin 3 → ℤ) → ℂ} (huv : ∀ n ∈ shellFinset L μ, ‖u n‖ ^ 2 + ‖v n‖ ^ 2 = 1) :
    let γ : (Fin 3 → ℤ) → ℝ := fun n ↦ ‖v n‖ ^ 2
    let α : (Fin 3 → ℤ) → ℂ := fun n ↦ star (u n) * v n
    bcsQuadForm L μ g (bcsProductState L μ u v) =
      fermiSeaEnergyFin L μ + bcsFunctionalFin L μ g γ α -
        (g / (Real.sqrt μ * L ^ 3)) * ∑ n ∈ shellFinset L μ, (γ n) ^ 2 := by
  dsimp only
  rw [bcsQuadForm_def, kineticForm_bcsProductState hL huv,
    re_inner_bcsProductState_interactionOp hL hμ hg huv, bcsFunctionalFin_def]
  ring

private lemma bddBelow_groundStateSet {L μ g : ℝ} (hL : 0 < L) :
    BddBelow {E : ℝ | ∃ ψ : FockSpace, ψ ≠ 0 ∧ InFormDomain L μ ψ ∧
      E = bcsQuadForm L μ g ψ / ‖ψ‖ ^ 2} := by
  let B : Finset Mode := (fermiSeaFinset L μ) ×ˢ (Finset.univ : Finset Bool)
  let C_T : ℝ := ∑ i ∈ B, |modeEnergy L μ i.1|
  refine ⟨-(C_T + ‖interactionOp L μ g‖), ?_⟩
  rintro E ⟨ψ, hψ0, hdom, rfl⟩
  have hnorm_pos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ0)
  have hp2 : 0 < (2 : ENNReal).toReal := by norm_num
  have hsumm_norm : Summable (fun S : Finset Mode ↦ ‖ψ S‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp ψ).summable hp2
  have hnorm_tsum : ∑' S : Finset Mode, ‖ψ S‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum hp2 ψ
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h; exact h.symm
  have hbasis_lb : ∀ S : Finset Mode, -C_T ≤ basisKineticEnergy L μ S := by
    intro S
    rw [basisKineticEnergy_def, ← Finset.sum_filter_add_sum_filter_not S
      (fun i ↦ ‖latticePoint L i.1‖ ^ 2 < μ)]
    have hpos_part : 0 ≤ ∑ i ∈ S.filter (fun i ↦ ¬ ‖latticePoint L i.1‖ ^ 2 < μ),
        modeEnergy L μ i.1 := Finset.sum_nonneg fun i hi ↦ by
      rw [Finset.mem_filter, not_lt] at hi; rw [modeEnergy_def]; linarith
    have hsub : S.filter (fun i ↦ ‖latticePoint L i.1‖ ^ 2 < μ) ⊆ B := fun i hi ↦ by
      rw [Finset.mem_filter] at hi
      exact Finset.mem_product.mpr ⟨(mem_fermiSeaFinset_iff hL).mpr hi.2, Finset.mem_univ _⟩
    have habs : |∑ i ∈ S.filter (fun i ↦ ‖latticePoint L i.1‖ ^ 2 < μ), modeEnergy L μ i.1| ≤ C_T :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _)
    linarith [neg_abs_le (∑ i ∈ S.filter (fun i ↦ ‖latticePoint L i.1‖ ^ 2 < μ),
      modeEnergy L μ i.1)]
  have hkin_lb : -C_T * ‖ψ‖ ^ 2 ≤ kineticForm L μ ψ := by
    rw [kineticForm_def, ← hnorm_tsum, ← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun S ↦ mul_le_mul_of_nonneg_right (hbasis_lb S) (sq_nonneg _))
      (hsumm_norm.mul_left (-C_T))
      (Summable.of_norm (hdom.congr fun S ↦ by simp [Real.norm_eq_abs]))
  have hinter_lb : -‖interactionOp L μ g‖ * ‖ψ‖ ^ 2 ≤
      RCLike.re (inner ℂ ψ (interactionOp L μ g ψ)) := by
    have hcs : |RCLike.re (inner ℂ ψ (interactionOp L μ g ψ))| ≤
        ‖interactionOp L μ g‖ * ‖ψ‖ ^ 2 := by
      calc
        |RCLike.re (inner ℂ ψ (interactionOp L μ g ψ))|
          ≤ ‖inner ℂ ψ (interactionOp L μ g ψ)‖ := RCLike.abs_re_le_norm _
        _ ≤ ‖ψ‖ * ‖interactionOp L μ g ψ‖ := norm_inner_le_norm _ _
        _ ≤ ‖ψ‖ * (‖interactionOp L μ g‖ * ‖ψ‖) :=
            mul_le_mul_of_nonneg_left ((interactionOp L μ g).le_opNorm ψ) (norm_nonneg _)
        _ = ‖interactionOp L μ g‖ * ‖ψ‖ ^ 2 := by ring
    linarith [neg_abs_le (RCLike.re (inner ℂ ψ (interactionOp L μ g ψ)))]
  rw [le_div_iff₀ hnorm_pos, bcsQuadForm_def]; linarith

private lemma exists_admissibleDensityFin_le_bcsScalarEnergyFin {L μ g : ℝ}
    (hL : 0 < L) (hμ : 1 < μ) (hg : 0 < g) (Δ : ℂ) :
    ∃ γ : (Fin 3 → ℤ) → ℝ, ∃ α : (Fin 3 → ℤ) → ℂ,
      IsAdmissibleDensityFin L μ γ α ∧
      bcsFunctionalFin L μ g γ α ≤ bcsScalarEnergyFin L μ g Δ := by
  by_cases hΔ : Δ = 0
  · subst hΔ
    refine ⟨fun n ↦ if ‖latticePoint L n‖ ^ 2 < μ then 1 else 0, fun _ ↦ 0, ?_, ?_⟩
    · intro n _; dsimp only; split_ifs <;> simp
    · simp [bcsFunctionalFin_def, bcsScalarEnergyFin_def, Real.sqrt_sq_eq_abs]
  · have hΔ_pos : 0 < ‖Δ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hΔ)
    let E : (Fin 3 → ℤ) → ℝ := fun n ↦ Real.sqrt (modeEnergy L μ n ^ 2 + ‖Δ‖ ^ 2)
    have hE_pos : ∀ n, 0 < E n := fun n ↦
      Real.sqrt_pos.mpr (by linarith [sq_nonneg (modeEnergy L μ n)])
    have hE_sq : ∀ n, E n ^ 2 = modeEnergy L μ n ^ 2 + ‖Δ‖ ^ 2 := fun n ↦
      Real.sq_sqrt (by linarith [sq_nonneg (modeEnergy L μ n)])
    let γ : (Fin 3 → ℤ) → ℝ := fun n ↦ (1 - modeEnergy L μ n / E n) / 2
    let α : (Fin 3 → ℤ) → ℂ := fun n ↦ Δ / (2 * (E n : ℂ))
    refine ⟨γ, α, ?_, ?_⟩
    · intro n _; have hEn := hE_pos n; have hEsq := hE_sq n
      have habs_le : |modeEnergy L μ n| ≤ E n := by
        rw [← sq_le_sq₀ (abs_nonneg _) hEn.le, sq_abs, hEsq]; linarith
      have hdiv_ge : -1 ≤ modeEnergy L μ n / E n := by
        rw [le_div_iff₀ hEn]; linarith [neg_abs_le (modeEnergy L μ n)]
      have hdiv_le : modeEnergy L μ n / E n ≤ 1 := by
        rw [div_le_iff₀ hEn]; linarith [le_abs_self (modeEnergy L μ n)]
      refine ⟨⟨by dsimp [γ]; linarith, by dsimp [γ]; linarith⟩, ?_⟩
      dsimp [α, γ]; rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hEn.le, div_pow, mul_pow]
      have hne : E n ≠ 0 := hEn.ne'; field_simp; linarith
    · let c : ℝ := g / (Real.sqrt μ * L ^ 3)
      have hμ0 : 0 < Real.sqrt μ := Real.sqrt_pos.mpr (by linarith)
      let Sα : ℂ := ∑ n ∈ shellFinset L μ, α n
      have hsq_nonneg : 0 ≤ (Real.sqrt μ * L ^ 3 / g) * ‖Δ - (c : ℂ) * Sα‖ ^ 2 := by positivity
      have hnorm_expand :
          ‖Δ - (c : ℂ) * Sα‖ ^ 2 =
            ‖Δ‖ ^ 2 - 2 * c * RCLike.re (star Δ * Sα) + c ^ 2 * ‖Sα‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_sub]
        simp [Complex.normSq_apply, Complex.mul_re]; ring
      have hquad :
          -c * ‖Sα‖ ^ 2 ≤
            (Real.sqrt μ * L ^ 3 / g) * ‖Δ‖ ^ 2 - 2 * RCLike.re (star Δ * Sα) := by
        rw [hnorm_expand] at hsq_nonneg
        have hL0 := hL.ne'; have hg0 := hg.ne'; have hμne := hμ0.ne'
        have hmul : (Real.sqrt μ * L ^ 3 / g) * c = 1 := by dsimp [c]; field_simp
        have hmul2 : (Real.sqrt μ * L ^ 3 / g) * c ^ 2 = c := by
          calc
            (Real.sqrt μ * L ^ 3 / g) * c ^ 2 = ((Real.sqrt μ * L ^ 3 / g) * c) * c := by ring
            _ = c := by rw [hmul, one_mul]
        have hlin :
            (Real.sqrt μ * L ^ 3 / g) *
                (‖Δ‖ ^ 2 - 2 * c * RCLike.re (star Δ * Sα) + c ^ 2 * ‖Sα‖ ^ 2) =
              (Real.sqrt μ * L ^ 3 / g) * ‖Δ‖ ^ 2 - 2 * RCLike.re (star Δ * Sα) + c * ‖Sα‖ ^ 2 := by
          calc
            (Real.sqrt μ * L ^ 3 / g) *
                (‖Δ‖ ^ 2 - 2 * c * RCLike.re (star Δ * Sα) + c ^ 2 * ‖Sα‖ ^ 2)
              = (Real.sqrt μ * L ^ 3 / g) * ‖Δ‖ ^ 2 -
                  2 * ((Real.sqrt μ * L ^ 3 / g) * c) * RCLike.re (star Δ * Sα) +
                  ((Real.sqrt μ * L ^ 3 / g) * c ^ 2) * ‖Sα‖ ^ 2 := by ring
            _ = (Real.sqrt μ * L ^ 3 / g) * ‖Δ‖ ^ 2 -
                  2 * RCLike.re (star Δ * Sα) + c * ‖Sα‖ ^ 2 := by
                  rw [hmul, hmul2]; ring
        linarith
      have hre_sum : 2 * RCLike.re (star Δ * Sα) = ∑ n ∈ shellFinset L μ, ‖Δ‖ ^ 2 / E n := by
        dsimp [Sα]; simp only [Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        dsimp [α]; have hEn := (hE_pos n).ne'
        have hprod : starRingEnd ℂ Δ * (Δ / (2 * (E n : ℂ))) =
            ((‖Δ‖ ^ 2 / (2 * E n) : ℝ) : ℂ) := by
          rw [← mul_div_assoc, mul_comm (starRingEnd ℂ Δ) Δ, mul_starRingEnd_self]
          push_cast; rfl
        rw [hprod, Complex.ofReal_re]; field_simp
      have hkin_term :
          2 * ∑ n ∈ shellFinset L μ,
              modeEnergy L μ n * (γ n - if ‖latticePoint L n‖ ^ 2 < μ then 1 else 0) =
            ∑ n ∈ shellFinset L μ, (|modeEnergy L μ n| - modeEnergy L μ n ^ 2 / E n) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hEn := (hE_pos n).ne'; dsimp [γ]; rw [modeEnergy_def]
        split_ifs with hlt
        · rw [abs_of_neg (by linarith)]; field_simp; ring
        · rw [abs_of_nonneg (by linarith)]; field_simp; ring
      have hsum_eq :
          (∑ n ∈ shellFinset L μ, (|modeEnergy L μ n| - modeEnergy L μ n ^ 2 / E n)) -
              ∑ n ∈ shellFinset L μ, ‖Δ‖ ^ 2 / E n =
            ∑ n ∈ shellFinset L μ,
              (|modeEnergy L μ n| - Real.sqrt (|modeEnergy L μ n| ^ 2 + ‖Δ‖ ^ 2)) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hdiv : (modeEnergy L μ n ^ 2 + ‖Δ‖ ^ 2) / E n = E n := by
          rw [← hE_sq n, sq, mul_div_cancel_right₀ _ (hE_pos n).ne']
        have hsub : (|modeEnergy L μ n| - modeEnergy L μ n ^ 2 / E n) - ‖Δ‖ ^ 2 / E n =
            |modeEnergy L μ n| - (modeEnergy L μ n ^ 2 + ‖Δ‖ ^ 2) / E n := by ring
        rw [hsub, hdiv]; dsimp [E]; rw [sq_abs]
      rw [bcsFunctionalFin_def, bcsScalarEnergyFin_def]
      linarith [hkin_term, hquad, hre_sum, hsum_eq]

/-- **Upper bound in Theorem 1.1 / Lemma 3.1 (`lem:product-energy`)**:
$E_0(L,\mu) \le E_{\mathrm{FS}}(L,\mu) + E^{\mathrm{BCS}}_{L,\mu}$. -/
theorem groundStateEnergy_le_fermiSea_add_bcsMinEnergyFin {L μ g : ℝ}
    (hL : 0 < L) (hμ : 1 < μ) (hg : 0 < g) :
    groundStateEnergy L μ g ≤ fermiSeaEnergyFin L μ + bcsMinEnergyFin L μ g := by
  have hpointwise : ∀ Δ : ℂ,
      groundStateEnergy L μ g - fermiSeaEnergyFin L μ ≤ bcsScalarEnergyFin L μ g Δ := by
    intro Δ
    obtain ⟨γ, α, hadm, hfunc⟩ := exists_admissibleDensityFin_le_bcsScalarEnergyFin hL hμ hg Δ
    let u : (Fin 3 → ℤ) → ℂ := fun n ↦ ((Real.sqrt (1 - γ n) : ℝ) : ℂ)
    let v : (Fin 3 → ℤ) → ℂ := fun n ↦
      if ‖α n‖ = 0 then ((Real.sqrt (γ n) : ℝ) : ℂ)
      else (α n / ((‖α n‖ : ℝ) : ℂ)) * ((Real.sqrt (γ n) : ℝ) : ℂ)
    have hγ_eq : ∀ n ∈ shellFinset L μ, ‖v n‖ ^ 2 = γ n := by
      intro n hn; obtain ⟨⟨hγ0, _⟩, _⟩ := hadm n hn; dsimp [v]
      split_ifs with hα
      · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hγ0]
      · rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self hα, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt hγ0]
    have huv : ∀ n ∈ shellFinset L μ, ‖u n‖ ^ 2 + ‖v n‖ ^ 2 = 1 := by
      intro n hn; obtain ⟨⟨_, hγ1⟩, _⟩ := hadm n hn
      have hu : ‖u n‖ ^ 2 = 1 - γ n := by
        dsimp [u]
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
      linarith [hγ_eq n hn]
    have hα_eq : ∀ n ∈ shellFinset L μ, star (u n) * v n = α n := by
      intro n hn; obtain ⟨⟨_, hγ1⟩, hαγ⟩ := hadm n hn; dsimp [u, v]
      simp only [Complex.conj_ofReal]
      split_ifs with hα
      · have hα0 : α n = 0 := norm_eq_zero.mp hα
        rw [hα0, norm_zero, zero_pow two_ne_zero] at hαγ
        rcases mul_eq_zero.mp hαγ.symm with h0 | h1
        · simp [h0, hα0]
        · have : 1 - γ n = 0 := h1; simp [this, hα0]
      · calc
          ((Real.sqrt (1 - γ n) : ℝ) : ℂ) *
              ((α n / ((‖α n‖ : ℝ) : ℂ)) * ((Real.sqrt (γ n) : ℝ) : ℂ))
            = (((Real.sqrt (1 - γ n) * Real.sqrt (γ n) : ℝ) : ℂ) / ((‖α n‖ : ℝ) : ℂ)) * α n := by
                push_cast; ring
          _ = (((‖α n‖ : ℝ) : ℂ) / ((‖α n‖ : ℝ) : ℂ)) * α n := by
                rw [← Real.sqrt_mul (by linarith), mul_comm (1 - γ n), ← hαγ,
                  Real.sqrt_sq (norm_nonneg _)]
          _ = α n := by rw [div_self (Complex.ofReal_ne_zero.mpr hα), one_mul]
    have hfunc_eq :
        bcsFunctionalFin L μ g (fun n ↦ ‖v n‖ ^ 2) (fun n ↦ star (u n) * v n) =
          bcsFunctionalFin L μ g γ α := by
      simp only [bcsFunctionalFin_def]; congr 1
      · congr 1; exact Finset.sum_congr rfl fun n hn ↦ by rw [hγ_eq n hn]
      · congr 3; exact Finset.sum_congr rfl fun n hn ↦ hα_eq n hn
    let ψ := bcsProductState L μ u v
    have hmem : bcsQuadForm L μ g ψ ∈
        {E : ℝ | ∃ φ : FockSpace, φ ≠ 0 ∧ InFormDomain L μ φ ∧
          E = bcsQuadForm L μ g φ / ‖φ‖ ^ 2} := by
      refine ⟨ψ, bcsProductState_ne_zero huv, bcsProductState_inFormDomain huv, ?_⟩
      rw [norm_bcsProductState huv, one_pow, div_one]
    have hgs : groundStateEnergy L μ g ≤ bcsQuadForm L μ g ψ :=
      csInf_le (bddBelow_groundStateSet hL) hmem
    have hprod := bcsQuadForm_bcsProductState hL hμ hg huv
    dsimp only at hprod; rw [hfunc_eq] at hprod
    have hμ0 : 0 < Real.sqrt μ := Real.sqrt_pos.mpr (by linarith)
    have hnonneg : 0 ≤ (g / (Real.sqrt μ * L ^ 3)) * ∑ n ∈ shellFinset L μ, (‖v n‖ ^ 2) ^ 2 := by
      positivity
    linarith
  have hle_inf : groundStateEnergy L μ g - fermiSeaEnergyFin L μ ≤ bcsMinEnergyFin L μ g := by
    rw [bcsMinEnergyFin_def]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨Δ, rfl⟩
    exact hpointwise Δ
  linarith

end Papers.arxiv_2609_04060
