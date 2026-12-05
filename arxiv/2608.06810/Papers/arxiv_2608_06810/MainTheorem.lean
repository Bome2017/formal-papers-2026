module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xucheng Bu, Lihua Feng, Lu Lu, Rongrong Lu,
   "A Spectral Hilton--Milner--Frankl Theorem for $t$-Intersecting Families", arXiv:2608.06810,
   https://arxiv.org/abs/2608.06810. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_06810/README.md.
-/

public import Papers.arxiv_2608_06810.Asymptotics
public import Papers.arxiv_2608_06810.KernelReduction
public import Papers.arxiv_2608_06810.SpectralBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Spectral Hilton--Milner--Frankl Theorem and Asymptotics (`arXiv:2608.06810`)

Completes the proof of the main theorem (`thm:main`), the exact low-dimensional variational
representations (`eq:LambdaH`, `eq:LambdaA`), the finite-`n` sufficient comparison certificates
(`prop:certificates`), and the `n → ∞` asymptotic ratio and phase transition (`eq:ratio-asymptotic`)
from Section 4 of `arXiv:2608.06810`:

1. **Finite-`n` bounds, certificates, and variational formulas** (under standard Lean axioms):
   `pureMH_le_lpRadius_hiltonMilnerT`, `pureMA_le_lpRadius_franklT`,
   `lpRadius_franklT_le_pureMA_add`, `lpRadius_hiltonMilnerT_le_pureMH_add`,
   `certificate_hiltonMilner_gt_frankl`, `certificate_frankl_gt_hiltonMilner`,
   `spectralRadius_hiltonMilnerT_eq`, and `spectralRadius_franklT_eq`.
2. **Main finite-`n` extremal theorem** (`thm:main`, under standard Lean axioms):
   `spectral_hilton_milner_frankl_bound`, `spectral_hilton_milner_frankl_eq_iff`,
   `spectral_hilton_milner_frankl_case_lt_left`, `spectral_hilton_milner_frankl_case_lt_right`,
   `spectral_hilton_milner_frankl_case_eq`, `spectral_hilton_milner_frankl`, and the intended-domain
   joint non-vacuity witness `exists_nontrivial_witness_k3_t1`.
3. **Asymptotic comparison as `n → ∞`**:
   `tendsto_lpRadius_hiltonMilnerT_div`, `tendsto_lpRadius_franklT_div`, `tendsto_lpRadius_ratio`,
   `tendsto_spectralRadius_ratio`, `eventually_hiltonMilnerT_lt_franklT_of_lt_kappa`, and
   `eventually_franklT_lt_hiltonMilnerT_of_gt_kappa` under standard Lean axioms, together with
   `eventually_hiltonMilnerT_lt_franklT_of_le_floor` and
   `eventually_franklT_lt_hiltonMilnerT_of_ceil_le` via Mihăilescu's Catalan theorem.

## Source correspondence

`SpectraHMFtheoremFinal.tex` (`arXiv:2608.06810`):
- , , :
  `spectralRadius_hiltonMilnerT_eq`, `spectralRadius_franklT_eq`,
  `pureMH_le_lpRadius_hiltonMilnerT`, `pureMA_le_lpRadius_franklT`,
  `lpRadius_franklT_le_pureMA_add`, `lpRadius_hiltonMilnerT_le_pureMH_add`,
  `certificate_hiltonMilner_gt_frankl`, `certificate_frankl_gt_hiltonMilner`.
- , :
  `spectral_hilton_milner_frankl`, `spectral_hilton_milner_frankl_bound`,
  `spectral_hilton_milner_frankl_eq_iff`, `spectral_hilton_milner_frankl_case_lt_left`,
  `spectral_hilton_milner_frankl_case_lt_right`, `spectral_hilton_milner_frankl_case_eq`.
- :
  `tendsto_lpRadius_hiltonMilnerT_div`, `tendsto_lpRadius_franklT_div`, `tendsto_lpRadius_ratio`,
  `tendsto_spectralRadius_ratio`, `eventually_hiltonMilnerT_lt_franklT_of_lt_kappa`,
  `eventually_franklT_lt_hiltonMilnerT_of_gt_kappa`,
  `eventually_hiltonMilnerT_lt_franklT_of_le_floor`,
  `eventually_franklT_lt_hiltonMilnerT_of_ceil_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_06810

open Finset Filter TauCeti

/-! ### 1. Finite-`n` Variational Formulas and Sufficient Certificates -/

section VariationalAndCertificates

private lemma lpRadius_biUnion_tStar_le {n k t B : ℕ} {G : UniformHypergraph k (Fin n)}
    {C : Finset (Finset (Fin n))} (hk : 1 ≤ k) (htk : t + 2 ≤ k) (hC : #C ≤ B)
    (hCsize : ∀ T ∈ C, #T = t + 2) (hsub : G.edges ⊆ C.biUnion fun T ↦ (tStar T k).edges) :
    lpRadius k G ≤
      (B : ℝ) * constZ (k - t - 1) k * (n : ℝ) ^ (((k - t - 2 : ℕ) : ℝ) * thetaVal k) := by
  have hZ_nn : 0 ≤ constZ (k - t - 1) k * (n : ℝ) ^ (((k - t - 2 : ℕ) : ℝ) * thetaVal k) :=
    mul_nonneg (constZ_pos hk).le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  calc lpRadius k G
      ≤ ∑ T ∈ C, lpRadius k (tStar T k) := lpRadius_le_sum_of_edges_subset_biUnion hk hsub
    _ ≤ ∑ _T ∈ C, constZ (k - t - 1) k * (n : ℝ) ^ (((k - t - 2 : ℕ) : ℝ) * thetaVal k) :=
        Finset.sum_le_sum fun T hT ↦ by
          simpa [Fintype.card_fin] using lpRadius_tStar_le_constZ (hCsize T hT) htk
    _ = (#C : ℝ) * (constZ (k - t - 1) k * (n : ℝ) ^ (((k - t - 2 : ℕ) : ℝ) * thetaVal k)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (B : ℝ) * (constZ (k - t - 1) k * (n : ℝ) ^ (((k - t - 2 : ℕ) : ℝ) * thetaVal k)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hC) hZ_nn
    _ = (B : ℝ) * constZ (k - t - 1) k * (n : ℝ) ^ (((k - t - 2 : ℕ) : ℝ) * thetaVal k) :=
        (mul_assoc _ _ _).symm

private lemma lpRadius_le_of_sdiff_biUnion_tStar {n k t B : ℕ}
    {G M : UniformHypergraph k (Fin n)} {C : Finset (Finset (Fin n))}
    (hk : 1 ≤ k) (htk : t + 2 ≤ k) (hC : #C ≤ B) (hCsize : ∀ T ∈ C, #T = t + 2)
    (hsub : G.edges \ M.edges ⊆ C.biUnion fun T ↦ (tStar T k).edges) :
    lpRadius k G ≤ lpRadius k M +
      (B : ℝ) * constZ (k - t - 1) k * (n : ℝ) ^ (((k - t - 2 : ℕ) : ℝ) * thetaVal k) := by
  let HC : UniformHypergraph k (Fin n) :=
    ⟨C.biUnion fun T ↦ (tStar T k).edges, fun e he ↦ by
      obtain ⟨T, _, heT⟩ := Finset.mem_biUnion.mp he; exact (tStar T k).edge_card e heT⟩
  have hG : G.edges ⊆ M.edges ∪ HC.edges := fun e he ↦
    if heM : e ∈ M.edges then Finset.mem_union_left _ heM
    else Finset.mem_union_right _ (hsub (Finset.mem_sdiff.mpr ⟨he, heM⟩))
  exact (lpRadius_le_add_of_edges_subset_union hk hG).trans
    (add_le_add le_rfl (lpRadius_biUnion_tStar_le hk htk hC hCsize Subset.rfl))

private lemma lpRadius_pureProductLayer_hiltonMilner_eq {n k t : ℕ} (htk : t + 1 ≤ k)
    (hkn : k + 1 ≤ n) :
    lpRadius k (pureProductLayer (rStar (initFinset n t) (hiltonMilnerCoreY n k t) (t + 1))
      (initFinset n (k + 1)) k) = pureMH n k t := by
  have hX : #(initFinset n t) = t := card_initFinset (by omega)
  have hY : #(hiltonMilnerCoreY n k t) = k - t + 1 := card_hiltonMilnerCoreY (by omega) hkn
  have hXY : Disjoint (initFinset n t) (hiltonMilnerCoreY n k t) :=
    disjoint_initFinset_hiltonMilnerCoreY n k t
  have hU : initFinset n t ∪ hiltonMilnerCoreY n k t ⊆ initFinset n (k + 1) := by
    intro i hi; simp only [Finset.mem_union, mem_initFinset, mem_hiltonMilnerCoreY] at hi ⊢; omega
  rw [lpRadius_pureProductLayer_rStar_eq_constH0 hX hY hXY htk hU, Fintype.card_fin,
    card_initFinset hkn, ← Nat.sub_sub, pureMH_def]

private lemma lpRadius_pureProductLayer_frankl_eq {n k t : ℕ} (htk : t + 1 ≤ k)
    (htn : t + 2 ≤ n) :
    lpRadius k (pureProductLayer (completePlusOne (initFinset n (t + 2)) (t + 1))
      (initFinset n (t + 2)) k) = pureMA n k t := by
  have hZ : #(initFinset n (t + 2)) = t + 2 := card_initFinset htn
  rw [lpRadius_pureProductLayer_completePlusOne hZ htk Subset.rfl, Fintype.card_fin, hZ,
    ← Nat.sub_sub, pureMA_def]

/-- Pure product-layer lower bound `M_H ≤ λ(H_{n,k,t})` for the Hilton--Milner family. -/
theorem pureMH_le_lpRadius_hiltonMilnerT {n k t : ℕ} (ht : 1 ≤ t) (htk : t + 2 ≤ k)
    (hkn : k + 1 ≤ n) :
    pureMH n k t ≤ lpRadius k (hiltonMilnerT n k t) := by
  have hk1 : 1 ≤ k := ht.trans (Nat.le_of_add_right_le htk)
  rw [← lpRadius_pureProductLayer_hiltonMilner_eq (by omega) hkn]
  exact lpRadius_mono hk1 (pureProductLayer_hiltonMilner_edges_subset (by omega) hkn)

/-- Pure product-layer lower bound `M_A ≤ λ(A_{n,k,t})` for the Frankl family. -/
theorem pureMA_le_lpRadius_franklT {n k t : ℕ} (ht : 1 ≤ t) (htk : t + 2 ≤ k)
    (htn : t + 2 ≤ n) :
    pureMA n k t ≤ lpRadius k (franklT n k t) := by
  have hk1 : 1 ≤ k := ht.trans (Nat.le_of_add_right_le htk)
  rw [← lpRadius_pureProductLayer_frankl_eq (by omega) htn]
  exact lpRadius_mono hk1 (pureProductLayer_frankl_edges_subset n k t)

/-- Pure product-layer plus `(t + 2)`-star upper bound on `λ(A_{n,k,t})`. -/
theorem lpRadius_franklT_le_pureMA_add {n k t : ℕ} (ht : 1 ≤ t) (htk : t + 2 ≤ k)
    (htn : t + 2 ≤ n) :
    lpRadius k (franklT n k t) ≤
      pureMA n k t + constZ (k - t - 1) k * (n : ℝ) ^ (((k - t - 2 : ℕ) : ℝ) * thetaVal k) := by
  have hk1 : 1 ≤ k := ht.trans (Nat.le_of_add_right_le htk)
  set Z := initFinset n (t + 2)
  have h := lpRadius_le_of_sdiff_biUnion_tStar (B := 1) (G := franklT n k t)
    (M := pureProductLayer (completePlusOne Z (t + 1)) Z k) (C := {Z}) hk1 htk
    (Finset.card_singleton Z).le (fun T hT ↦ (Finset.mem_singleton.mp hT) ▸ card_initFinset htn)
    (by simpa using franklT_sdiff_pureProductLayer_subset_tStar n k t)
  rwa [lpRadius_pureProductLayer_frankl_eq (by omega) htn, Nat.cast_one, one_mul] at h

/-- Pure product-layer plus residual stars and exceptional edges upper bound on `λ(H_{n,k,t})`. -/
theorem lpRadius_hiltonMilnerT_le_pureMH_add {n k t : ℕ} (ht : 1 ≤ t) (htk : t + 2 ≤ k)
    (hkn : k + 1 ≤ n) :
    lpRadius k (hiltonMilnerT n k t) ≤
      pureMH n k t + (constBS k t : ℝ) * constZ (k - t - 1) k *
        (n : ℝ) ^ (((k - t - 2 : ℕ) : ℝ) * thetaVal k) +
        ((k.factorial * t : ℕ) : ℝ) ^ thetaVal k := by
  have hk1 : 1 ≤ k := ht.trans (Nat.le_of_add_right_le htk)
  set M := pureProductLayer (rStar (initFinset n t) (hiltonMilnerCoreY n k t) (t + 1))
    (initFinset n (k + 1)) k
  obtain ⟨C, E, hCcard, hCsize, hEcard, hEsize, hcov⟩ :=
    hiltonMilnerT_sdiff_pureProductLayer_cover (by omega : t ≤ k) hkn
  let HC : UniformHypergraph k (Fin n) :=
    ⟨C.biUnion fun T ↦ (tStar T k).edges, fun e he ↦ by
      obtain ⟨T, _, heT⟩ := Finset.mem_biUnion.mp he; exact (tStar T k).edge_card e heT⟩
  let HE : UniformHypergraph k (Fin n) := ⟨E, hEsize⟩
  let HCE : UniformHypergraph k (Fin n) :=
    ⟨HC.edges ∪ HE.edges, fun e he ↦
      (Finset.mem_union.mp he).elim (HC.edge_card e) (HE.edge_card e)⟩
  have hsub1 : (hiltonMilnerT n k t).edges ⊆ M.edges ∪ HCE.edges := fun e he ↦
    if heM : e ∈ M.edges then Finset.mem_union_left _ heM
    else Finset.mem_union_right _ (hcov (Finset.mem_sdiff.mpr ⟨he, heM⟩))
  have hHC := lpRadius_biUnion_tStar_le (G := HC) hk1 htk hCcard hCsize Subset.rfl
  have hHE : lpRadius k HE ≤ ((k.factorial * t : ℕ) : ℝ) ^ thetaVal k :=
    (lpRadius_le_card_edges_rpow hk1 HE).trans (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Nat.mul_le_mul_left k.factorial hEcard)) (thetaVal_nonneg hk1))
  calc lpRadius k (hiltonMilnerT n k t)
      ≤ lpRadius k M + lpRadius k HCE := lpRadius_le_add_of_edges_subset_union hk1 hsub1
    _ ≤ lpRadius k M + (lpRadius k HC + lpRadius k HE) :=
        add_le_add le_rfl (lpRadius_le_add_of_edges_subset_union hk1 Subset.rfl)
    _ = lpRadius k M + lpRadius k HC + lpRadius k HE := (add_assoc _ _ _).symm
    _ ≤ _ := by
        rw [lpRadius_pureProductLayer_hiltonMilner_eq (by omega) hkn]
        exact add_le_add (add_le_add le_rfl hHC) hHE

/-- Sufficient finite-`n` certificate for `ρ(A_{n,k,t}) < ρ(H_{n,k,t})` (`prop:certificates`). -/
theorem certificate_hiltonMilner_gt_frankl {n k t : ℕ} (ht : 1 ≤ t) (htk : t + 2 ≤ k)
    (hkn : k + 1 ≤ n)
    (hcert : pureMA n k t + constZ (k - t - 1) k *
      (n : ℝ) ^ (((k - t - 2 : ℕ) : ℝ) * thetaVal k) < pureMH n k t) :
    (franklT n k t).toHypergraph.spectralRadius k <
      (hiltonMilnerT n k t).toHypergraph.spectralRadius k :=
  (spectralRadius_lt_iff_lpRadius_lt (by omega) _ _).mpr
    ((lpRadius_franklT_le_pureMA_add ht htk (by omega)).trans_lt
      (hcert.trans_le (pureMH_le_lpRadius_hiltonMilnerT ht htk hkn)))

/-- Sufficient finite-`n` certificate for `ρ(H_{n,k,t}) < ρ(A_{n,k,t})` (`prop:certificates`). -/
theorem certificate_frankl_gt_hiltonMilner {n k t : ℕ} (ht : 1 ≤ t) (htk : t + 2 ≤ k)
    (hkn : k + 1 ≤ n)
    (hcert : pureMH n k t + (constBS k t : ℝ) * constZ (k - t - 1) k *
        (n : ℝ) ^ (((k - t - 2 : ℕ) : ℝ) * thetaVal k) +
        ((k.factorial * t : ℕ) : ℝ) ^ thetaVal k < pureMA n k t) :
    (hiltonMilnerT n k t).toHypergraph.spectralRadius k <
      (franklT n k t).toHypergraph.spectralRadius k :=
  (spectralRadius_lt_iff_lpRadius_lt (by omega) _ _).mpr
    ((lpRadius_hiltonMilnerT_le_pureMH_add ht htk hkn).trans_lt
      (hcert.trans_le (pureMA_le_lpRadius_franklT ht htk (by omega))))

private lemma spectralRadius_eq_mul_sSup_objVal {k : ℕ} {V : Type*} [Fintype V] (hk : 2 ≤ k)
    (H : UniformHypergraph k V) :
    H.toHypergraph.spectralRadius k =
      (k : ℝ) * sSup (objVal H '' Hypermatrix.unitSphereNonneg k V) := by
  have hlp := lpRadius_eq_mul_spectralRadius hk H
  rw [lpRadius_def, ← Nat.mul_factorial_pred (by omega : k ≠ 0), Nat.cast_mul, mul_assoc] at hlp
  have hpos : (0 : ℝ) < ((k - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact (mul_left_cancel₀ hpos.ne' (by linarith)).symm

private lemma sSup_objVal_eq_of_isMaxOn {k : ℕ} {V : Type*} [Fintype V]
    {H : UniformHypergraph k V} {S : Set ℝ} {x₀ : V → ℝ}
    (hx₀ : x₀ ∈ Hypermatrix.unitSphereNonneg k V)
    (hmax : IsMaxOn (objVal H) (Hypermatrix.unitSphereNonneg k V) x₀)
    (hsub : S ⊆ objVal H '' Hypermatrix.unitSphereNonneg k V) (hmem : objVal H x₀ ∈ S) :
    sSup (objVal H '' Hypermatrix.unitSphereNonneg k V) = sSup S := by
  have hg₁ : IsGreatest (objVal H '' Hypermatrix.unitSphereNonneg k V) (objVal H x₀) :=
    ⟨⟨x₀, hx₀, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩
  have hg₂ : IsGreatest S (objVal H x₀) := ⟨hmem, fun y hy ↦ hg₁.2 (hsub hy)⟩
  rw [hg₁.csSup_eq, hg₂.csSup_eq]

private lemma map_swap_eq_of_mem_iff {V : Type*} [DecidableEq V] {S : Finset V} {u v : V}
    (h : u ∈ S ↔ v ∈ S) : S.map (Equiv.swap u v).toEmbedding = S := by
  ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  have hmem : ∀ w, Equiv.swap u v w ∈ S ↔ w ∈ S := fun w ↦ by
    rcases eq_or_ne w u with rfl | hwu
    · simpa using h.symm
    · rcases eq_or_ne w v with rfl | hwv
      · simpa using h
      · simp [Equiv.swap_apply_of_ne_of_ne hwu hwv]
  exact ⟨fun ⟨w, hw, hweq⟩ ↦ hweq ▸ (hmem w).mpr hw,
    fun hz ↦ ⟨Equiv.swap u v z, (hmem z).mpr hz, by simp⟩⟩

private lemma hiltonMilnerT_mapEquiv_swap_eq {n k t : ℕ} (htk : t ≤ k) (hkn : k + 1 ≤ n)
    {u v : Fin n} (huX : u ∈ initFinset n t ↔ v ∈ initFinset n t)
    (huY : u ∈ hiltonMilnerCoreY n k t ↔ v ∈ hiltonMilnerCoreY n k t) :
    (hiltonMilnerT n k t).mapEquiv (Equiv.swap u v) = hiltonMilnerT n k t := by
  let σ := (Equiv.swap u v).toEmbedding
  have hX_map : (initFinset n t).map σ = initFinset n t := map_swap_eq_of_mem_iff huX
  have hY_map : (hiltonMilnerCoreY n k t).map σ = hiltonMilnerCoreY n k t :=
    map_swap_eq_of_mem_iff huY
  have huU : u ∈ initFinset n (k + 1) ↔ v ∈ initFinset n (k + 1) := by
    have hU : ∀ z : Fin n, z ∈ initFinset n (k + 1) ↔
        z ∈ initFinset n t ∨ z ∈ hiltonMilnerCoreY n k t := fun z ↦ by
      simp only [mem_initFinset, mem_hiltonMilnerCoreY]; omega
    rw [hU, hU, huX, huY]
  have hU_map : (initFinset n (k + 1)).map σ = initFinset n (k + 1) := map_swap_eq_of_mem_iff huU
  have hinvol : ∀ F : Finset (Fin n), (F.map σ).map σ = F := fun F ↦ by ext z; simp [σ]
  apply UniformHypergraph.ext; ext F
  rw [UniformHypergraph.mem_mapEquiv_edges_iff, Equiv.symm_swap,
    mem_edges_hiltonMilnerT htk hkn, mem_edges_hiltonMilnerT htk hkn, Finset.card_map]
  have hsubX : initFinset n t ⊆ F.map σ ↔ initFinset n t ⊆ F := by
    nth_rw 1 [← hX_map]; exact Finset.map_subset_map
  have hneY : (F.map σ ∩ hiltonMilnerCoreY n k t).Nonempty ↔
      (F ∩ hiltonMilnerCoreY n k t).Nonempty := by
    nth_rw 1 [← hY_map, ← Finset.map_inter]; exact Finset.map_nonempty
  have hex : (∃ j ∈ initFinset n t, F.map σ = (initFinset n (k + 1)).erase j) ↔
      ∃ j ∈ initFinset n t, F = (initFinset n (k + 1)).erase j :=
    ⟨fun ⟨j, hjX, heq⟩ ↦ ⟨Equiv.swap u v j, hX_map ▸ Finset.mem_map_of_mem σ hjX, by
      have h1 := congrArg (Finset.map σ) heq; rwa [hinvol, Finset.map_erase, hU_map] at h1⟩,
     fun ⟨j, hjX, hF⟩ ↦ ⟨Equiv.swap u v j, hX_map ▸ Finset.mem_map_of_mem σ hjX, by
      rw [hF, Finset.map_erase, hU_map]; rfl⟩⟩
  rw [hsubX, hneY, hex]

private lemma franklT_mapEquiv_swap_eq {n k t : ℕ} {u v : Fin n}
    (huZ : u ∈ initFinset n (t + 2) ↔ v ∈ initFinset n (t + 2)) :
    (franklT n k t).mapEquiv (Equiv.swap u v) = franklT n k t := by
  let σ := (Equiv.swap u v).toEmbedding
  have hZ_map : (initFinset n (t + 2)).map σ = initFinset n (t + 2) := map_swap_eq_of_mem_iff huZ
  apply UniformHypergraph.ext; ext F
  rw [UniformHypergraph.mem_mapEquiv_edges_iff, Equiv.symm_swap, mem_edges_franklT,
    mem_edges_franklT, Finset.card_map]
  have hinter : #(F.map σ ∩ initFinset n (t + 2)) = #(F ∩ initFinset n (t + 2)) := by
    nth_rw 1 [← hZ_map, ← Finset.map_inter]; exact Finset.card_map _
  rw [hinter]

private lemma exists_const_on_finset {V : Type*} (S : Finset V) (x : V → ℝ)
    (hx : ∀ u ∈ S, ∀ v ∈ S, x u = x v) (hnn : ∀ v, 0 ≤ x v) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ v ∈ S, x v = a := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · exact ⟨0, le_rfl, fun _ hv ↦ (Finset.notMem_empty _ hv).elim⟩
  · exact ⟨x u₀, hnn u₀, fun v hv ↦ hx v hv u₀ hu₀⟩

private def threeLayer {V : Type*} [DecidableEq V] (U₀ A B : Finset V) (p q : ℕ) :
    Finset (Finset V) :=
  (A.powersetCard p ×ˢ B.powersetCard q).image fun d ↦ U₀ ∪ d.1 ∪ d.2

private lemma inter_threeLayer_blocks {V : Type*} [DecidableEq V] {U₀ A B S D : Finset V}
    (hUA : Disjoint U₀ A) (hUB : Disjoint U₀ B) (hAB : Disjoint A B)
    (hSA : S ⊆ A) (hDB : D ⊆ B) :
    (U₀ ∪ S ∪ D) ∩ A = S ∧ (U₀ ∪ S ∪ D) ∩ B = D := by
  refine ⟨?_, ?_⟩ <;> ext v <;> simp only [Finset.mem_inter, Finset.mem_union]
  · refine ⟨?_, fun hvS ↦ ⟨Or.inl (Or.inr hvS), hSA hvS⟩⟩
    rintro ⟨(hvU | hvS) | hvD, hvA⟩
    · exact (Finset.disjoint_left.mp hUA hvU hvA).elim
    · exact hvS
    · exact (Finset.disjoint_right.mp hAB (hDB hvD) hvA).elim
  · refine ⟨?_, fun hvD ↦ ⟨Or.inr hvD, hDB hvD⟩⟩
    rintro ⟨(hvU | hvS) | hvD, hvB⟩
    · exact (Finset.disjoint_left.mp hUB hvU hvB).elim
    · exact (Finset.disjoint_left.mp hAB (hSA hvS) hvB).elim
    · exact hvD

private lemma mem_threeLayer_iff {V : Type*} [Fintype V] [DecidableEq V]
    {U₀ A B : Finset V} {p q : ℕ} (k : ℕ) (hUA : Disjoint U₀ A) (hUB : Disjoint U₀ B)
    (hAB : Disjoint A B) (huniv : U₀ ∪ A ∪ B = Finset.univ) (hcard : #U₀ + p + q = k)
    {H : Finset V} :
    H ∈ threeLayer U₀ A B p q ↔ #H = k ∧ U₀ ⊆ H ∧ #(H ∩ A) = p := by
  simp only [threeLayer, Finset.mem_image, Finset.mem_product, Finset.mem_powersetCard, Prod.exists]
  constructor
  · rintro ⟨S, D, ⟨⟨hSA, hSp⟩, ⟨hDB, hDq⟩⟩, rfl⟩
    have hd1 : Disjoint U₀ S := hUA.mono_right hSA
    have hd2 : Disjoint (U₀ ∪ S) D :=
      (Finset.disjoint_union_left.mpr ⟨hUB, hAB.mono_left hSA⟩).mono_right hDB
    obtain ⟨hiA, _⟩ := inter_threeLayer_blocks hUA hUB hAB hSA hDB
    refine ⟨?_, Finset.subset_union_left.trans Finset.subset_union_left, by rw [hiA]; exact hSp⟩
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hSp, hDq, hcard]
  · rintro ⟨hHk, hUH, hHAp⟩
    have hdecomp : U₀ ∪ (H ∩ A) ∪ (H ∩ B) = H := by
      ext v; simp only [Finset.mem_union, Finset.mem_inter]
      refine ⟨fun hv ↦ hv.elim (fun h ↦ h.elim (fun h' ↦ hUH h') And.left) And.left, fun hvH ↦ ?_⟩
      rcases Finset.mem_union.mp (huniv.symm ▸ Finset.mem_univ v) with hvUA | hvB
      · exact Or.inl ((Finset.mem_union.mp hvUA).elim Or.inl fun hvA ↦ Or.inr ⟨hvH, hvA⟩)
      · exact Or.inr ⟨hvH, hvB⟩
    have hd1 : Disjoint U₀ (H ∩ A) := hUA.mono_right Finset.inter_subset_right
    have hd2 : Disjoint (U₀ ∪ (H ∩ A)) (H ∩ B) :=
      (Finset.disjoint_union_left.mpr ⟨hUB, hAB.mono_left Finset.inter_subset_right⟩).mono_right
        Finset.inter_subset_right
    have hc := congrArg Finset.card hdecomp
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hHAp, hHk] at hc
    exact ⟨H ∩ A, H ∩ B, ⟨⟨Finset.inter_subset_right, hHAp⟩,
      ⟨Finset.inter_subset_right, by omega⟩⟩, hdecomp⟩

private lemma sum_prod_threeLayer {V : Type*} [DecidableEq V] {U₀ A B : Finset V} {p q : ℕ}
    (hUA : Disjoint U₀ A) (hUB : Disjoint U₀ B) (hAB : Disjoint A B)
    {x : V → ℝ} {u a b : ℝ} (hxU : ∀ v ∈ U₀, x v = u) (hxA : ∀ v ∈ A, x v = a)
    (hxB : ∀ v ∈ B, x v = b) :
    ∑ H ∈ threeLayer U₀ A B p q, ∏ v ∈ H, x v =
      (((#A).choose p : ℕ) : ℝ) * (((#B).choose q : ℕ) : ℝ) * u ^ #U₀ * a ^ p * b ^ q := by
  let P : Finset (Finset V × Finset V) := A.powersetCard p ×ˢ B.powersetCard q
  have hinj : Set.InjOn (fun d : Finset V × Finset V ↦ U₀ ∪ d.1 ∪ d.2) (P : Set _) := by
    rintro ⟨S₁, D₁⟩ hp₁ ⟨S₂, D₂⟩ hp₂ heq
    dsimp only at heq
    obtain ⟨hS₁, hD₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
    obtain ⟨hS₂, hD₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
    obtain ⟨hiA₁, hiB₁⟩ := inter_threeLayer_blocks hUA hUB hAB
      (Finset.mem_powersetCard.mp hS₁).1 (Finset.mem_powersetCard.mp hD₁).1
    obtain ⟨hiA₂, hiB₂⟩ := inter_threeLayer_blocks hUA hUB hAB
      (Finset.mem_powersetCard.mp hS₂).1 (Finset.mem_powersetCard.mp hD₂).1
    exact Prod.ext
      (by have := congrArg (· ∩ A) heq; rwa [hiA₁, hiA₂] at this)
      (by have := congrArg (· ∩ B) heq; rwa [hiB₁, hiB₂] at this)
  rw [threeLayer, show A.powersetCard p ×ˢ B.powersetCard q = P from rfl, Finset.sum_image hinj]
  have hval : ∀ d ∈ P, ∏ v ∈ (U₀ ∪ d.1 ∪ d.2), x v = u ^ #U₀ * a ^ p * b ^ q := by
    rintro ⟨S, D⟩ hd
    obtain ⟨hS, hD⟩ := Finset.mem_product.mp hd
    obtain ⟨hSA, hSp⟩ := Finset.mem_powersetCard.mp hS
    obtain ⟨hDB, hDq⟩ := Finset.mem_powersetCard.mp hD
    have hd1 : Disjoint U₀ S := hUA.mono_right hSA
    have hd2 : Disjoint (U₀ ∪ S) D :=
      (Finset.disjoint_union_left.mpr ⟨hUB, hAB.mono_left hSA⟩).mono_right hDB
    rw [Finset.prod_union hd2, Finset.prod_union hd1,
      Finset.prod_congr rfl (fun v hv ↦ hxU v hv),
      Finset.prod_congr rfl (fun v hv ↦ hxA v (hSA hv)),
      Finset.prod_congr rfl (fun v hv ↦ hxB v (hDB hv)),
      Finset.prod_const, Finset.prod_const, Finset.prod_const, hSp, hDq]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, show #P = _ from Finset.card_product _ _,
    Finset.card_powersetCard, Finset.card_powersetCard, nsmul_eq_mul]
  push_cast; ring

private lemma objVal_hiltonMilnerT_threeBlock {n k t : ℕ} (htk : t + 2 ≤ k)
    (hkn : k + 1 ≤ n) {x : Fin n → ℝ} {a b c : ℝ}
    (hxX : ∀ v ∈ initFinset n t, x v = a)
    (hxY : ∀ v ∈ hiltonMilnerCoreY n k t, x v = b)
    (hxW : ∀ v ∈ Finset.univ \ initFinset n (k + 1), x v = c) :
    objVal (hiltonMilnerT n k t) x =
      a ^ t * (∑ j ∈ Finset.Icc 1 (k - t),
          (((k - t + 1).choose j : ℕ) : ℝ) * (((n - k - 1).choose (k - t - j) : ℕ) : ℝ) *
            b ^ j * c ^ (k - t - j)) +
        (t : ℝ) * a ^ (t - 1) * b ^ (k - t + 1) := by
  have htk_le : t ≤ k := (Nat.le_add_right t 2).trans htk
  set X := initFinset n t; set Y := hiltonMilnerCoreY n k t
  set U := initFinset n (k + 1); set W := Finset.univ \ U
  have hX : #X = t := card_initFinset (by omega)
  have hY : #Y = k - t + 1 := card_hiltonMilnerCoreY htk_le hkn
  have hU : #U = k + 1 := card_initFinset hkn
  have hW : #W = n - k - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin, hU]
    omega
  have hXY : Disjoint X Y := disjoint_initFinset_hiltonMilnerCoreY n k t
  have hXY_eq : X ∪ Y = U := by
    ext i; simp only [X, Y, U, Finset.mem_union, mem_initFinset, mem_hiltonMilnerCoreY]; omega
  have hUW : Disjoint U W := disjoint_sdiff_self_right
  have hXW : Disjoint X W := hUW.mono_left (hXY_eq ▸ Finset.subset_union_left)
  have hYW : Disjoint Y W := hUW.mono_left (hXY_eq ▸ Finset.subset_union_right)
  have huniv : X ∪ Y ∪ W = Finset.univ := hXY_eq ▸ Finset.union_sdiff_of_subset (subset_univ U)
  rw [objVal_def, ← Finset.sum_filter_add_sum_filter_not (hiltonMilnerT n k t).edges (X ⊆ ·)]
  set E₁ := (hiltonMilnerT n k t).edges.filter (X ⊆ ·)
  set E₂ := (hiltonMilnerT n k t).edges.filter (fun H ↦ ¬ X ⊆ H)
  have hE₂_eq : E₂ = X.image fun j ↦ U.erase j := by
    ext H; rw [Finset.mem_filter, Finset.mem_image, mem_edges_hiltonMilnerT htk_le hkn]
    exact ⟨fun ⟨h, hnot⟩ ↦ h.elim (fun ⟨_, hXH, _⟩ ↦ (hnot hXH).elim)
        fun ⟨j, hjX, hH⟩ ↦ ⟨j, hjX, hH.symm⟩,
      fun ⟨j, hjX, hH⟩ ↦ hH ▸ ⟨Or.inr ⟨j, hjX, rfl⟩, fun hs ↦ Finset.notMem_erase j U (hs hjX)⟩⟩
  have hsum_E₂ : ∑ H ∈ E₂, ∏ v ∈ H, x v = (t : ℝ) * a ^ (t - 1) * b ^ (k - t + 1) := by
    have hinj : Set.InjOn (fun j ↦ U.erase j) X := fun j₁ hj₁ j₂ _ heq ↦ by
      change U.erase j₁ = U.erase j₂ at heq
      by_contra hne
      have hj₁U : j₁ ∈ U := hXY_eq ▸ Finset.mem_union_left Y hj₁
      exact Finset.notMem_erase j₁ U (heq ▸ Finset.mem_erase.mpr ⟨hne, hj₁U⟩)
    rw [hE₂_eq, Finset.sum_image hinj]
    have hterm : ∀ j ∈ X, ∏ v ∈ U.erase j, x v = a ^ (t - 1) * b ^ (k - t + 1) := fun j hjX ↦ by
      have hjY : j ∉ Y := Finset.disjoint_left.mp hXY hjX
      have herase : U.erase j = X.erase j ∪ Y := by
        rw [← hXY_eq]; ext v; simp only [Finset.mem_erase, Finset.mem_union]
        exact ⟨fun ⟨hne, hv⟩ ↦ hv.elim (fun h ↦ Or.inl ⟨hne, h⟩) Or.inr,
          fun hv ↦ hv.elim (fun ⟨hne, h⟩ ↦ ⟨hne, Or.inl h⟩)
            fun h ↦ ⟨fun hvj ↦ hjY (hvj ▸ h), Or.inr h⟩⟩
      rw [herase, Finset.prod_union (hXY.mono_left (Finset.erase_subset j X)),
        Finset.prod_congr rfl (fun v hv ↦ hxX v (Finset.erase_subset j X hv)),
        Finset.prod_congr rfl (fun v hv ↦ hxY v hv), Finset.prod_const, Finset.prod_const,
        Finset.card_erase_of_mem hjX, hX, hY]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hX, nsmul_eq_mul, mul_assoc]
  have hE₁_mem : ∀ H : Finset (Fin n), H ∈ E₁ ↔ #H = k ∧ X ⊆ H ∧ (H ∩ Y).Nonempty := fun H ↦ by
    rw [Finset.mem_filter, mem_edges_hiltonMilnerT htk_le hkn]
    exact ⟨fun ⟨h, hXH⟩ ↦ h.elim id fun ⟨j, hjX, hH⟩ ↦
      (Finset.notMem_erase j U (hH ▸ hXH hjX)).elim, fun h ↦ ⟨Or.inl h, h.2.1⟩⟩
  have hmaps : ∀ H ∈ E₁, #(H ∩ Y) ∈ Finset.Icc 1 (k - t) := fun H hH ↦ by
    obtain ⟨hHk, hXH, hHY⟩ := (hE₁_mem H).mp hH
    have hle := Finset.card_le_card (Finset.union_subset hXH (Finset.inter_subset_left (s₂ := Y)))
    rw [Finset.card_union_of_disjoint (hXY.mono_right Finset.inter_subset_right), hX, hHk] at hle
    exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hHY, by omega⟩
  have hsum_E₁ : ∑ H ∈ E₁, ∏ v ∈ H, x v =
      a ^ t * ∑ j ∈ Finset.Icc 1 (k - t),
        (((k - t + 1).choose j : ℕ) : ℝ) * (((n - k - 1).choose (k - t - j) : ℕ) : ℝ) *
          b ^ j * c ^ (k - t - j) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    have hfib : E₁.filter (fun H ↦ #(H ∩ Y) = j) = threeLayer X Y W j (k - t - j) := by
      ext H
      rw [Finset.mem_filter, hE₁_mem,
        mem_threeLayer_iff k hXY hXW hYW huniv (by rw [hX]; omega)]
      exact ⟨fun ⟨⟨hHk, hXH, _⟩, hHYj⟩ ↦ ⟨hHk, hXH, hHYj⟩,
        fun ⟨hHk, hXH, hHYj⟩ ↦ ⟨⟨hHk, hXH, Finset.card_pos.mp (by omega)⟩, hHYj⟩⟩
    rw [hfib, sum_prod_threeLayer hXY hXW hYW hxX hxY hxW, hX, hY, hW]; ring
  rw [hsum_E₁, hsum_E₂]

/-- Three-parameter variational representation of `ρ(H_{n,k,t})` (`eq:LambdaH`, standard Lean
axioms). -/
theorem spectralRadius_hiltonMilnerT_eq {n k t : ℕ} (ht : 1 ≤ t) (htk : t + 2 ≤ k)
    (hkn : k + 1 ≤ n) :
    (hiltonMilnerT n k t).toHypergraph.spectralRadius k =
      (k : ℝ) * sSup { val : ℝ | ∃ a b c : ℝ,
        0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
        (t : ℝ) * a ^ k + ((k - t + 1 : ℕ) : ℝ) * b ^ k + ((n - k - 1 : ℕ) : ℝ) * c ^ k = 1 ∧
        val = a ^ t * (∑ j ∈ Finset.Icc 1 (k - t),
            (((k - t + 1).choose j : ℕ) : ℝ) * (((n - k - 1).choose (k - t - j) : ℕ) : ℝ) *
              b ^ j * c ^ (k - t - j)) +
          (t : ℝ) * a ^ (t - 1) * b ^ (k - t + 1) } := by
  have hk3 : 3 ≤ k := (Nat.add_le_add_right ht 2).trans htk
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [spectralRadius_eq_mul_sSup_objVal (by omega) (hiltonMilnerT n k t)]
  congr 1
  set X := initFinset n t; set Y := hiltonMilnerCoreY n k t
  set U := initFinset n (k + 1); set W := Finset.univ \ U
  have hX : #X = t := card_initFinset (by omega)
  have hY : #Y = k - t + 1 := card_hiltonMilnerCoreY (by omega) hkn
  have hU : #U = k + 1 := card_initFinset hkn
  have hW : #W = n - k - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin, hU]
    omega
  have hXY : Disjoint X Y := disjoint_initFinset_hiltonMilnerCoreY n k t
  have hXY_eq : X ∪ Y = U := by
    ext i; simp only [X, Y, U, Finset.mem_union, mem_initFinset, mem_hiltonMilnerCoreY]; omega
  have hUW : Disjoint U W := disjoint_sdiff_self_right
  have huniv : U ∪ W = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ U)
  have hsum_three : ∀ (x : Fin n → ℝ) (a b c : ℝ),
      (∀ v ∈ X, x v = a) → (∀ v ∈ Y, x v = b) → (∀ v ∈ W, x v = c) →
      ∑ v : Fin n, x v ^ k =
        (t : ℝ) * a ^ k + ((k - t + 1 : ℕ) : ℝ) * b ^ k + ((n - k - 1 : ℕ) : ℝ) * c ^ k := by
    intro x a b c hxX hxY hxW
    rw [← huniv, Finset.sum_union hUW, ← hXY_eq, Finset.sum_union hXY,
      Finset.sum_congr rfl (fun v hv ↦ congrArg (· ^ k) (hxX v hv)),
      Finset.sum_congr rfl (fun v hv ↦ congrArg (· ^ k) (hxY v hv)),
      Finset.sum_congr rfl (fun v hv ↦ congrArg (· ^ k) (hxW v hv)),
      Finset.sum_const, Finset.sum_const, Finset.sum_const, hX, hY, hW,
      nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
  obtain ⟨x₀, hx₀, hmax, hswap⟩ :=
    exists_isMaxOn_lpRadius_swap_eq (hiltonMilnerT n k t) (by omega) le_rfl
  obtain ⟨a, ha, hx₀X⟩ := exists_const_on_finset X x₀
    (fun u hu v hv ↦ hswap u v (hiltonMilnerT_mapEquiv_swap_eq (by omega) hkn
      (iff_of_true hu hv) (iff_of_false (Finset.disjoint_left.mp hXY hu)
        (Finset.disjoint_left.mp hXY hv)))) hx₀.1
  obtain ⟨b, hb, hx₀Y⟩ := exists_const_on_finset Y x₀
    (fun u hu v hv ↦ hswap u v (hiltonMilnerT_mapEquiv_swap_eq (by omega) hkn
      (iff_of_false (Finset.disjoint_right.mp hXY hu) (Finset.disjoint_right.mp hXY hv))
      (iff_of_true hu hv))) hx₀.1
  obtain ⟨c, hc, hx₀W⟩ := exists_const_on_finset W x₀
    (fun u hu v hv ↦ hswap u v (hiltonMilnerT_mapEquiv_swap_eq (by omega) hkn
      (iff_of_false (fun h ↦ (Finset.mem_sdiff.mp hu).2 (hXY_eq ▸ Finset.mem_union_left Y h))
        (fun h ↦ (Finset.mem_sdiff.mp hv).2 (hXY_eq ▸ Finset.mem_union_left Y h)))
      (iff_of_false (fun h ↦ (Finset.mem_sdiff.mp hu).2 (hXY_eq ▸ Finset.mem_union_right X h))
        (fun h ↦ (Finset.mem_sdiff.mp hv).2 (hXY_eq ▸ Finset.mem_union_right X h))))) hx₀.1
  refine sSup_objVal_eq_of_isMaxOn hx₀ hmax (fun _ ↦ ?_)
    ⟨a, b, c, ha, hb, hc, (hsum_three x₀ a b c hx₀X hx₀Y hx₀W).symm.trans hx₀.2,
      objVal_hiltonMilnerT_threeBlock htk hkn hx₀X hx₀Y hx₀W⟩
  rintro ⟨a', b', c', ha', hb', hc', hnorm, rfl⟩
  let x : Fin n → ℝ := fun v ↦ if v ∈ X then a' else if v ∈ Y then b' else c'
  have hxX : ∀ v ∈ X, x v = a' := fun v hv ↦ by simp [x, hv]
  have hxY : ∀ v ∈ Y, x v = b' := fun v hv ↦ by simp [x, hv, Finset.disjoint_right.mp hXY hv]
  have hxW : ∀ v ∈ W, x v = c' := fun v hv ↦ by
    have hvU : v ∉ U := (Finset.mem_sdiff.mp hv).2
    have hvX : v ∉ X := fun h ↦ hvU (hXY_eq ▸ Finset.mem_union_left Y h)
    have hvY : v ∉ Y := fun h ↦ hvU (hXY_eq ▸ Finset.mem_union_right X h)
    simp [x, hvX, hvY]
  exact ⟨x, ⟨fun v ↦ by dsimp [x]; split_ifs <;> assumption,
    (hsum_three x a' b' c' hxX hxY hxW).trans hnorm⟩,
    objVal_hiltonMilnerT_threeBlock htk hkn hxX hxY hxW⟩

private lemma objVal_franklT_twoBlock {n k t : ℕ} (htk : t + 2 ≤ k) (hkn : k + 1 ≤ n)
    {x : Fin n → ℝ} {a c : ℝ}
    (hxZ : ∀ v ∈ initFinset n (t + 2), x v = a)
    (hxW : ∀ v ∈ Finset.univ \ initFinset n (t + 2), x v = c) :
    objVal (franklT n k t) x =
      ((t + 2 : ℕ) : ℝ) * (((n - t - 2).choose (k - t - 1) : ℕ) : ℝ) *
          a ^ (t + 1) * c ^ (k - t - 1) +
        (((n - t - 2).choose (k - t - 2) : ℕ) : ℝ) * a ^ (t + 2) * c ^ (k - t - 2) := by
  set Z := initFinset n (t + 2); set W := Finset.univ \ Z
  have hZ : #Z = t + 2 := card_initFinset (by omega)
  have hW : #W = n - t - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Z), Finset.card_univ, Fintype.card_fin, hZ]
    omega
  have hZW : Disjoint Z W := disjoint_sdiff_self_right
  have huniv : Z ∪ W = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ Z)
  rw [objVal_def,
    ← Finset.sum_filter_add_sum_filter_not (franklT n k t).edges (fun A ↦ #(A ∩ Z) = t + 1)]
  have hE₁ : ((franklT n k t).edges.filter fun A ↦ #(A ∩ Z) = t + 1) =
      threeLayer ∅ Z W (t + 1) (k - t - 1) := by
    ext A
    rw [Finset.mem_filter, mem_edges_franklT, show initFinset n (t + 2) = Z from rfl,
      mem_threeLayer_iff k (Finset.disjoint_empty_left Z) (Finset.disjoint_empty_left W) hZW
        (by simpa using huniv) (by simp; omega)]
    exact ⟨fun ⟨⟨hAk, _⟩, hAZ⟩ ↦ ⟨hAk, Finset.empty_subset A, hAZ⟩,
      fun ⟨hAk, _, hAZ⟩ ↦ ⟨⟨hAk, hAZ.ge⟩, hAZ⟩⟩
  have hE₂ : ((franklT n k t).edges.filter fun A ↦ ¬ #(A ∩ Z) = t + 1) =
      threeLayer Z ∅ W 0 (k - t - 2) := by
    ext A
    rw [Finset.mem_filter, mem_edges_franklT, show initFinset n (t + 2) = Z from rfl,
      mem_threeLayer_iff k (Finset.disjoint_empty_right Z) hZW (Finset.disjoint_empty_left W)
        (by simpa using huniv) (by rw [hZ]; omega)]
    refine ⟨fun ⟨⟨hAk, hAZ_ge⟩, hne⟩ ↦ ?_, fun ⟨hAk, hZA, _⟩ ↦ ?_⟩
    · have hAZ_le : #(A ∩ Z) ≤ t + 2 := hZ ▸ Finset.card_le_card Finset.inter_subset_right
      have hAZ_eq : A ∩ Z = Z :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact ⟨hAk, hAZ_eq ▸ Finset.inter_subset_left, by simp⟩
    · rw [Finset.inter_eq_right.mpr hZA, hZ]; exact ⟨⟨hAk, by omega⟩, by omega⟩
  rw [hE₁, hE₂,
    sum_prod_threeLayer (Finset.disjoint_empty_left Z) (Finset.disjoint_empty_left W) hZW
      (u := 1) (fun _ hv ↦ (Finset.notMem_empty _ hv).elim) hxZ hxW,
    sum_prod_threeLayer (Finset.disjoint_empty_right Z) hZW (Finset.disjoint_empty_left W)
      hxZ (a := 1) (fun _ hv ↦ (Finset.notMem_empty _ hv).elim) hxW,
    hZ, hW, Finset.card_empty, Nat.choose_succ_self_right, Nat.choose_zero_right]
  push_cast; ring

/-- Two-parameter variational representation of `ρ(A_{n,k,t})` (`eq:LambdaA`, standard Lean
axioms). -/
theorem spectralRadius_franklT_eq {n k t : ℕ} (ht : 1 ≤ t) (htk : t + 2 ≤ k) (hkn : k + 1 ≤ n) :
    (franklT n k t).toHypergraph.spectralRadius k =
      (k : ℝ) * sSup { val : ℝ | ∃ a c : ℝ,
        0 ≤ a ∧ 0 ≤ c ∧
        ((t + 2 : ℕ) : ℝ) * a ^ k + ((n - t - 2 : ℕ) : ℝ) * c ^ k = 1 ∧
        val = ((t + 2 : ℕ) : ℝ) * (((n - t - 2).choose (k - t - 1) : ℕ) : ℝ) *
            a ^ (t + 1) * c ^ (k - t - 1) +
          (((n - t - 2).choose (k - t - 2) : ℕ) : ℝ) * a ^ (t + 2) * c ^ (k - t - 2) } := by
  have hk3 : 3 ≤ k := (Nat.add_le_add_right ht 2).trans htk
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [spectralRadius_eq_mul_sSup_objVal (by omega) (franklT n k t)]
  congr 1
  set Z := initFinset n (t + 2); set W := Finset.univ \ Z
  have hZ : #Z = t + 2 := card_initFinset (by omega)
  have hW : #W = n - t - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Z), Finset.card_univ, Fintype.card_fin, hZ]
    omega
  have hZW : Disjoint Z W := disjoint_sdiff_self_right
  have huniv : Z ∪ W = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ Z)
  have hsum_two : ∀ (x : Fin n → ℝ) (a c : ℝ),
      (∀ v ∈ Z, x v = a) → (∀ v ∈ W, x v = c) →
      ∑ v : Fin n, x v ^ k = ((t + 2 : ℕ) : ℝ) * a ^ k + ((n - t - 2 : ℕ) : ℝ) * c ^ k := by
    intro x a c hxZ hxW
    rw [← huniv, Finset.sum_union hZW,
      Finset.sum_congr rfl (fun v hv ↦ congrArg (· ^ k) (hxZ v hv)),
      Finset.sum_congr rfl (fun v hv ↦ congrArg (· ^ k) (hxW v hv)),
      Finset.sum_const, Finset.sum_const, hZ, hW, nsmul_eq_mul, nsmul_eq_mul]
  obtain ⟨x₀, hx₀, hmax, hswap⟩ :=
    exists_isMaxOn_lpRadius_swap_eq (franklT n k t) (by omega) le_rfl
  obtain ⟨a, ha, hx₀Z⟩ := exists_const_on_finset Z x₀
    (fun u hu v hv ↦ hswap u v (franklT_mapEquiv_swap_eq (iff_of_true hu hv))) hx₀.1
  obtain ⟨c, hc, hx₀W⟩ := exists_const_on_finset W x₀
    (fun u hu v hv ↦ hswap u v (franklT_mapEquiv_swap_eq
      (iff_of_false (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hv).2))) hx₀.1
  refine sSup_objVal_eq_of_isMaxOn hx₀ hmax (fun _ ↦ ?_)
    ⟨a, c, ha, hc, (hsum_two x₀ a c hx₀Z hx₀W).symm.trans hx₀.2,
      objVal_franklT_twoBlock htk hkn hx₀Z hx₀W⟩
  rintro ⟨a', c', ha', hc', hnorm, rfl⟩
  let x : Fin n → ℝ := fun v ↦ if v ∈ Z then a' else c'
  have hxZ : ∀ v ∈ Z, x v = a' := fun v hv ↦ by simp [x, hv]
  have hxW : ∀ v ∈ W, x v = c' := fun v hv ↦ by simp [x, (Finset.mem_sdiff.mp hv).2]
  exact ⟨x, ⟨fun v ↦ by dsimp [x]; split_ifs <;> assumption,
    (hsum_two x a' c' hxZ hxW).trans hnorm⟩, objVal_franklT_twoBlock htk hkn hxZ hxW⟩

end VariationalAndCertificates

/-! ### 2. Main Finite-`n` Extremal Theorem (`thm:main`) -/

section MainExtremalTheorem

private lemma rpow_d_theta_eq {n k t : ℕ} (htk : t + 2 ≤ k) (hn : 1 ≤ n) :
    (n : ℝ) ^ (((k - t - 1 : ℕ) : ℝ) * thetaVal k) =
      (n : ℝ) ^ (((k - t - 2 : ℕ) : ℝ) * thetaVal k) * (n : ℝ) ^ thetaVal k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsub : ((k - t - 1 : ℕ) : ℝ) = ((k - t - 2 : ℕ) : ℝ) + 1 := by
    have : k - t - 1 = (k - t - 2) + 1 := by omega
    exact_mod_cast this
  rw [hsub, add_one_mul, Real.rpow_add hn_pos]

private lemma star_error_absorb {n k t B : ℕ} {Δ : ℝ} (htk : t + 2 ≤ k) (hn : 1 ≤ n)
    (hΔ : 0 < Δ)
    (habs : 4 * (B : ℝ) * constZ (k - t - 1) k / Δ ≤ (n : ℝ) ^ thetaVal k) :
    (B : ℝ) * constZ (k - t - 1) k * (n : ℝ) ^ (((k - t - 2 : ℕ) : ℝ) * thetaVal k) ≤
      (Δ / 4) * (n : ℝ) ^ (((k - t - 1 : ℕ) : ℝ) * thetaVal k) := by
  have h1 : 4 * (B : ℝ) * constZ (k - t - 1) k ≤ (n : ℝ) ^ thetaVal k * Δ :=
    (div_le_iff₀ hΔ).mp habs
  have h2 : (B : ℝ) * constZ (k - t - 1) k ≤ (Δ / 4) * (n : ℝ) ^ thetaVal k := by linarith
  rw [rpow_d_theta_eq htk hn]
  exact (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans_eq (by ring)

private lemma maximal_strict_or_iso {n k t : ℕ} {G : UniformHypergraph k (Fin n)}
    (hmax : IsMaximalTIntersecting G t) (hnt : G.edges.IsNontriviallyTIntersecting t)
    (ht1 : 1 ≤ t) (htk : t + 2 ≤ k) (hn : 100 * 2 ^ k * k ^ 7 ≤ n) :
    lpRadius k G <
      max (lpRadius k (franklT n k t)) (lpRadius k (hiltonMilnerT n k t)) ∨
    G.IsIso (franklT n k t) ∨ G.IsIso (hiltonMilnerT n k t) := by
  have hk3 : 3 ≤ k := (Nat.add_le_add_right ht1 2).trans htk
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hn_2k, habs_lu_H, habs_lu_A, habs_star_loss, habs_B0, habs_BR_BS, habs_BR_1⟩ :=
    absorption_inequalities hk3 ht1 htk hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ (((k - t - 1 : ℕ) : ℝ) * thetaVal k) :=
    Real.rpow_pos_of_pos hn_pos _
  have hH0_pos : 0 < constH0 k t := constH0_pos hk1
  have hbeta_H := betaCoeff_lower (d := k - t - 1) (k := k) (u := k + 1) (n := n)
    hk1 hn_2k (by omega)
  rw [← Nat.sub_sub n k 1] at hbeta_H
  have htV : t ≤ Fintype.card (Fin n) := by simp only [Fintype.card_fin]; omega
  have htau_ge := tTransversalNum_ge_succ_of_isNontriviallyTIntersecting htV hnt
  have htau_cases : G.tTransversalNum t = (t + 1 : ℕ∞) ∨ (t + 2 : ℕ∞) ≤ G.tTransversalNum t := by
    cases hτ : G.tTransversalNum t with
    | top => exact Or.inr le_top
    | coe m =>
      rw [hτ, show (t + 1 : ℕ∞) = ((t + 1 : ℕ) : ℕ∞) by push_cast; rfl, Nat.cast_le] at htau_ge
      rcases eq_or_lt_of_le htau_ge with rfl | hgt
      · left; push_cast; rfl
      · right; rw [show (t + 2 : ℕ∞) = ((t + 2 : ℕ) : ℕ∞) by push_cast; rfl, Nat.cast_le]; omega
  rcases htau_cases with htau_eq | htau_ge2
  · have h2k : 2 * k + 2 ≤ Fintype.card (Fin n) := by simp only [Fintype.card_fin]; omega
    obtain ⟨_, ⟨CR, hCR_card, hCR_size, hCR_cov⟩, hclass⟩ :=
      cover_kernel_case_eq h2k hmax hnt htau_eq
    set K := kernelOf G (t + 1) t
    rcases hclass with ⟨Z, hZ, hKZ⟩ | ⟨X, Y, hX, hY, hXY, hKXY⟩
    · by_cases hKeq : K.edges = (completePlusOne Z (t + 1)).edges
      · exact Or.inr (Or.inl (isIso_franklT_of_kernel_eq_completePlusOne hmax ht1 hZ
          (UniformHypergraph.ext hKeq)))
      · left
        have hss : K.edges ⊂ (completePlusOne Z (t + 1)).edges :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hKZ, hKeq⟩
        set MK := pureProductLayer K Z k
        have hG_sdiff : G.edges \ MK.edges ⊆
            (insert Z CR).biUnion fun T ↦ (tStar T k).edges := fun e he ↦ by
          obtain ⟨heG, heM⟩ := Finset.mem_sdiff.mp he
          by_cases heL : e ∈ (liftOf K k).edges
          · exact Finset.mem_biUnion.mpr ⟨Z, Finset.mem_insert_self Z CR,
              liftOf_sdiff_pureProductLayer_completePlusOne hKZ hZ
                (Finset.mem_sdiff.mpr ⟨heL, heM⟩)⟩
          · obtain ⟨T, hTCR, heT⟩ :=
              Finset.mem_biUnion.mp (hCR_cov (Finset.mem_sdiff.mpr ⟨heG, heL⟩))
            exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_insert_of_mem hTCR, heT⟩
        have hlossT_pos : 0 < lossT k t := lossT_pos hk3 ht1 htk
        have hG_le : lpRadius k G ≤ lpRadius k MK +
            (lossT k t / 4) * (n : ℝ) ^ (((k - t - 1 : ℕ) : ℝ) * thetaVal k) :=
          (lpRadius_le_of_sdiff_biUnion_tStar hk1 htk
            ((Finset.card_insert_le Z CR).trans (Nat.add_le_add_right hCR_card 1))
            (fun T hT ↦ (Finset.mem_insert.mp hT).elim (fun h ↦ h ▸ hZ) (hCR_size T))
            hG_sdiff).trans (add_le_add le_rfl (star_error_absorb htk hn1 hlossT_pos habs_BR_1))
        have hMK_le : lpRadius k MK ≤
            pureMA n k t - lossT k t * betaCoeff (k - t - 1) k (n - t - 2) := by
          have h := lpRadius_pureProductLayer_proper_completePlusOne_le (t := t) (k := k) hZ ht1
            (by omega) (fun E hE ↦ (mem_edges_completePlusOne.mp (hKZ hE)).1) hss Subset.rfl
          have hZ2 : #Z = t + 2 := hZ
          rw [Fintype.card_fin, hZ2, ← Nat.sub_sub n t 2] at h
          linarith [pureMA_def n k t]
        have hbeta_A := betaCoeff_lower (d := k - t - 1) (k := k) (u := t + 2) (n := n)
          hk1 (by omega) (by omega)
        rw [← Nat.sub_sub n t 2] at hbeta_A
        have hlu_half : 1 / 2 ≤ 1 - luBound (k - t - 1) k (t + 2) / (n : ℝ) := by
          have : luBound (k - t - 1) k (t + 2) / (n : ℝ) ≤ 1 / 2 :=
            (div_le_div_iff₀ hn_pos (by norm_num)).mpr (by linarith)
          linarith
        have hloss_beta : (lossT k t / 2) * (n : ℝ) ^ (((k - t - 1 : ℕ) : ℝ) * thetaVal k) ≤
            lossT k t * betaCoeff (k - t - 1) k (n - t - 2) := by
          have h1 := mul_le_mul_of_nonneg_left hlu_half hrpow_pos.le
          have h2 := mul_le_mul_of_nonneg_left (h1.trans hbeta_A) hlossT_pos.le
          linarith
        have hpos : 0 < (lossT k t / 4) * (n : ℝ) ^ (((k - t - 1 : ℕ) : ℝ) * thetaVal k) :=
          by positivity
        exact ((by linarith : lpRadius k G < pureMA n k t).trans_le
          (pureMA_le_lpRadius_franklT ht1 htk (by omega))).trans_le (le_max_left _ _)
    · by_cases hKeq : K.edges = (rStar X Y (t + 1)).edges
      · exact Or.inr (Or.inr (isIso_hiltonMilnerT_of_kernel_eq_rStar hmax hnt ht1 (by omega)
          hX hY hXY (UniformHypergraph.ext hKeq)))
      · left
        have hss : K.edges ⊂ (rStar X Y (t + 1)).edges :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hKXY, hKeq⟩
        set U := X ∪ Y; set MK := pureProductLayer K U k
        obtain ⟨CS, hCS_card, hCS_size, hCS_cov⟩ :=
          liftOf_sdiff_pureProductLayer_rStar hKXY hXY hX hY
        have hG_sdiff : G.edges \ MK.edges ⊆ (CR ∪ CS).biUnion fun T ↦ (tStar T k).edges :=
          fun e he ↦ by
            obtain ⟨heG, heM⟩ := Finset.mem_sdiff.mp he
            by_cases heL : e ∈ (liftOf K k).edges
            · obtain ⟨T, hTCS, heT⟩ :=
                Finset.mem_biUnion.mp (hCS_cov (Finset.mem_sdiff.mpr ⟨heL, heM⟩))
              exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_union_right _ hTCS, heT⟩
            · obtain ⟨T, hTCR, heT⟩ :=
                Finset.mem_biUnion.mp (hCR_cov (Finset.mem_sdiff.mpr ⟨heG, heL⟩))
              exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_union_left _ hTCR, heT⟩
        have hlossS_pos : 0 < lossS k t := lossS_pos hk3 ht1 htk
        have hG_le : lpRadius k G ≤ lpRadius k MK +
            (lossS k t / 4) * (n : ℝ) ^ (((k - t - 1 : ℕ) : ℝ) * thetaVal k) :=
          (lpRadius_le_of_sdiff_biUnion_tStar hk1 htk
            ((Finset.card_union_le CR CS).trans (Nat.add_le_add hCR_card hCS_card))
            (fun T hT ↦ (Finset.mem_union.mp hT).elim (hCR_size T) (hCS_size T))
            hG_sdiff).trans (add_le_add le_rfl (star_error_absorb htk hn1 hlossS_pos habs_BR_BS))
        have hH0_sub_nn : 0 ≤ constH0 k t - lossS k t := by
          rw [constH0_def, lossS_def]
          linarith [mul_nonneg (constP_pos (d := k - t - 1) hk1).le
            (Real.rpow_nonneg (Nat.cast_nonneg (k - t)) (thetaVal k)),
            show constP (k - t - 1) k * ((k - t + 1 : ℕ) : ℝ) ^ thetaVal k -
                constP (k - t - 1) k *
                  (((k - t + 1 : ℕ) : ℝ) ^ thetaVal k - ((k - t : ℕ) : ℝ) ^ thetaVal k) =
              constP (k - t - 1) k * ((k - t : ℕ) : ℝ) ^ thetaVal k by ring]
        have hMK_le : lpRadius k MK ≤
            (constH0 k t - lossS k t) * (n : ℝ) ^ (((k - t - 1 : ℕ) : ℝ) * thetaVal k) :=
          (lpRadius_pureProductLayer_proper_rStar_le (k := k) hX hY hXY (by omega) hss
            Subset.rfl).trans (mul_le_mul_of_nonneg_left
              (by simpa [Fintype.card_fin] using
                betaCoeff_le_pow (d := k - t - 1) hk1 (Nat.sub_le n #U)) hH0_sub_nn)
        have hlu_S : constH0 k t * (luBound (k - t - 1) k (k + 1) / (n : ℝ)) ≤ lossS k t / 2 := by
          have h1 := (div_le_iff₀ hlossS_pos).mp habs_star_loss
          rw [mul_div_assoc', div_le_div_iff₀ hn_pos (by norm_num)]; linarith
        have hH_lower :
            (constH0 k t - lossS k t / 2) * (n : ℝ) ^ (((k - t - 1 : ℕ) : ℝ) * thetaVal k) ≤
              lpRadius k (hiltonMilnerT n k t) :=
          ((mul_le_mul_of_nonneg_right
            (by linarith : constH0 k t - lossS k t / 2 ≤
              constH0 k t * (1 - luBound (k - t - 1) k (k + 1) / (n : ℝ)))
            hrpow_pos.le).trans_eq (by ring)).trans
            ((mul_le_mul_of_nonneg_left hbeta_H hH0_pos.le).trans
              (pureMH_le_lpRadius_hiltonMilnerT ht1 htk (by omega)))
        have hpos : 0 < (lossS k t / 4) * (n : ℝ) ^ (((k - t - 1 : ℕ) : ℝ) * thetaVal k) :=
          by positivity
        exact (by linarith : lpRadius k G < lpRadius k (hiltonMilnerT n k t)).trans_le
          (le_max_right _ _)
  · left
    obtain ⟨C, hC_card, hC_size, hC_cov⟩ := cover_kernel_case_ge hmax hnt htau_ge2 htV
    have hG_le : lpRadius k G ≤
        (constH0 k t / 4) * (n : ℝ) ^ (((k - t - 1 : ℕ) : ℝ) * thetaVal k) :=
      (lpRadius_biUnion_tStar_le hk1 htk hC_card hC_size hC_cov).trans
        (star_error_absorb htk hn1 hH0_pos habs_B0)
    have hlu_half : 1 / 2 ≤ 1 - luBound (k - t - 1) k (k + 1) / (n : ℝ) := by
      have : luBound (k - t - 1) k (k + 1) / (n : ℝ) ≤ 1 / 2 :=
        (div_le_div_iff₀ hn_pos (by norm_num)).mpr (by linarith)
      linarith
    have hH_lower :
        (constH0 k t / 2) * (n : ℝ) ^ (((k - t - 1 : ℕ) : ℝ) * thetaVal k) ≤
          lpRadius k (hiltonMilnerT n k t) :=
      ((by ring : (constH0 k t / 2) * (n : ℝ) ^ (((k - t - 1 : ℕ) : ℝ) * thetaVal k) =
          constH0 k t * ((n : ℝ) ^ (((k - t - 1 : ℕ) : ℝ) * thetaVal k) * (1 / 2))).le.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlu_half hrpow_pos.le)
          hH0_pos.le)).trans
        ((mul_le_mul_of_nonneg_left hbeta_H hH0_pos.le).trans
          (pureMH_le_lpRadius_hiltonMilnerT ht1 htk (by omega)))
    have hpos : 0 < (constH0 k t / 4) * (n : ℝ) ^ (((k - t - 1 : ℕ) : ℝ) * thetaVal k) :=
      by positivity
    exact (by linarith : lpRadius k G < lpRadius k (hiltonMilnerT n k t)).trans_le
      (le_max_right _ _)

private lemma isIso_of_subset_of_lpRadius_eq {k : ℕ} {V : Type*} [Fintype V]
    {F G H : UniformHypergraph k V} (hk : 1 ≤ k) (hsub : F.edges ⊆ G.edges) (hiso : G.IsIso H)
    (hconn : H.toHypergraph.primalGraph.Connected) (hlp : lpRadius k F = lpRadius k G) :
    F.IsIso H := by
  obtain ⟨φ⟩ := UniformHypergraph.isIso_iff.mp hiso
  have hsub_map : (F.mapEquiv φ.toEquiv).edges ⊆ H.edges := fun e he ↦ by
    have heF := UniformHypergraph.mem_mapEquiv_edges_iff.mp he
    have hmap : (e.map φ.toEquiv.symm.toEmbedding).map φ.toEquiv.toEmbedding = e := by ext v; simp
    have hmem := φ.map_mem_edges_iff.mpr (hsub heF)
    rwa [hmap] at hmem
  have heq_map : (F.mapEquiv φ.toEquiv).edges = H.edges := by
    by_contra hne
    have hlt := lpRadius_lt_of_ssubset hk (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_map, hne⟩) hconn
    rw [lpRadius_mapEquiv, hlp, ← iso_lpRadius_eq hiso] at hlt
    exact lt_irrefl _ hlt
  refine UniformHypergraph.isIso_iff.mpr ⟨⟨φ.toEquiv, fun e _ ↦ ?_⟩⟩
  rw [← heq_map, UniformHypergraph.map_mem_mapEquiv_edges_iff]

private lemma lpRadius_max_eq {n k t : ℕ} (hk2 : 2 ≤ k) :
    max (lpRadius k (franklT n k t)) (lpRadius k (hiltonMilnerT n k t)) =
      ((k - 1).factorial : ℝ) * max ((franklT n k t).toHypergraph.spectralRadius k)
        ((hiltonMilnerT n k t).toHypergraph.spectralRadius k) := by
  rw [lpRadius_eq_mul_spectralRadius hk2, lpRadius_eq_mul_spectralRadius hk2,
    mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]

/-- Main spectral Hilton--Milner--Frankl upper bound (`thm:main`, `eq:main-bound`, standard Lean
axioms). -/
theorem spectral_hilton_milner_frankl_bound {n k t : ℕ} (F : UniformHypergraph k (Fin n))
    (hnt : F.edges.IsNontriviallyTIntersecting t) (ht1 : 1 ≤ t) (htk : t + 2 ≤ k)
    (hn : 100 * 2 ^ k * k ^ 7 ≤ n) :
    F.toHypergraph.spectralRadius k ≤
      max ((franklT n k t).toHypergraph.spectralRadius k)
        ((hiltonMilnerT n k t).toHypergraph.spectralRadius k) := by
  have hk3 : 3 ≤ k := (Nat.add_le_add_right ht1 2).trans htk
  obtain ⟨hn_2k, _, _, _, _, _, _⟩ := absorption_inequalities hk3 ht1 htk hn
  obtain ⟨G, hFG, hGmax, hGnt⟩ :=
    exists_maximal_isNontriviallyTIntersecting F (by simp only [Fintype.card_fin]; omega) hnt
  have hFG_lp : lpRadius k F ≤ lpRadius k G := lpRadius_mono (by omega) hFG
  have hlp_max : lpRadius k F ≤
      max (lpRadius k (franklT n k t)) (lpRadius k (hiltonMilnerT n k t)) := by
    rcases maximal_strict_or_iso hGmax hGnt ht1 htk hn with hlt | hisoA | hisoH
    · exact hFG_lp.trans hlt.le
    · exact (hFG_lp.trans_eq (iso_lpRadius_eq hisoA)).trans (le_max_left _ _)
    · exact (hFG_lp.trans_eq (iso_lpRadius_eq hisoH)).trans (le_max_right _ _)
  rw [lpRadius_eq_mul_spectralRadius (by omega), lpRadius_max_eq (by omega)] at hlp_max
  exact le_of_mul_le_mul_left hlp_max (Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- Complete equality characterization in the spectral Hilton--Milner--Frankl theorem (`thm:main`,
standard Lean axioms). -/
theorem spectral_hilton_milner_frankl_eq_iff {n k t : ℕ} (F : UniformHypergraph k (Fin n))
    (hnt : F.edges.IsNontriviallyTIntersecting t) (ht1 : 1 ≤ t) (htk : t + 2 ≤ k)
    (hn : 100 * 2 ^ k * k ^ 7 ≤ n) :
    F.toHypergraph.spectralRadius k =
      max ((franklT n k t).toHypergraph.spectralRadius k)
        ((hiltonMilnerT n k t).toHypergraph.spectralRadius k) ↔
      (F.IsIso (franklT n k t) ∧
        (hiltonMilnerT n k t).toHypergraph.spectralRadius k ≤
          (franklT n k t).toHypergraph.spectralRadius k) ∨
      (F.IsIso (hiltonMilnerT n k t) ∧
        (franklT n k t).toHypergraph.spectralRadius k ≤
          (hiltonMilnerT n k t).toHypergraph.spectralRadius k) := by
  have hk3 : 3 ≤ k := (Nat.add_le_add_right ht1 2).trans htk
  have hk2 : 2 ≤ k := by omega
  constructor
  · intro heq_spec
    have heq_lp : lpRadius k F =
        max (lpRadius k (franklT n k t)) (lpRadius k (hiltonMilnerT n k t)) := by
      rw [lpRadius_eq_mul_spectralRadius hk2, heq_spec, lpRadius_max_eq hk2]
    obtain ⟨hn_2k, _, _, _, _, _, _⟩ := absorption_inequalities hk3 ht1 htk hn
    obtain ⟨G, hFG, hGmax, hGnt⟩ :=
      exists_maximal_isNontriviallyTIntersecting F (by simp only [Fintype.card_fin]; omega) hnt
    have hFG_lp : lpRadius k F ≤ lpRadius k G := lpRadius_mono (by omega) hFG
    have hle_maxA := le_max_left (lpRadius k (franklT n k t)) (lpRadius k (hiltonMilnerT n k t))
    have hle_maxH := le_max_right (lpRadius k (franklT n k t)) (lpRadius k (hiltonMilnerT n k t))
    rcases maximal_strict_or_iso hGmax hGnt ht1 htk hn with hlt | hisoA | hisoH
    · exfalso; linarith
    · have hGA : lpRadius k G = lpRadius k (franklT n k t) := iso_lpRadius_eq hisoA
      exact Or.inl ⟨isIso_of_subset_of_lpRadius_eq (by omega) hFG hisoA
          (franklT_primalGraph_connected ht1 htk (by omega)) (by linarith),
        (spectralRadius_le_iff_lpRadius_le hk2 _ _).mpr (by linarith)⟩
    · have hGH : lpRadius k G = lpRadius k (hiltonMilnerT n k t) := iso_lpRadius_eq hisoH
      exact Or.inr ⟨isIso_of_subset_of_lpRadius_eq (by omega) hFG hisoH
          (hiltonMilnerT_primalGraph_connected ht1 htk (by omega)) (by linarith),
        (spectralRadius_le_iff_lpRadius_le hk2 _ _).mpr (by linarith)⟩
  · rintro (⟨hisoA, hle⟩ | ⟨hisoH, hle⟩)
    · rw [iso_spectralRadius_eq hk2 hisoA, max_eq_left hle]
    · rw [iso_spectralRadius_eq hk2 hisoH, max_eq_right hle]

/-- Item `(i)` (Frankl-dominant branch) of `thm:main`: when `ρ(H_{n,k,t}) < ρ(A_{n,k,t})`, equality
holds if and only if `F` is isomorphic to `franklT n k t`. -/
theorem spectral_hilton_milner_frankl_case_lt_left {n k t : ℕ} (F : UniformHypergraph k (Fin n))
    (hnt : F.edges.IsNontriviallyTIntersecting t) (ht1 : 1 ≤ t) (htk : t + 2 ≤ k)
    (hn : 100 * 2 ^ k * k ^ 7 ≤ n)
    (hlt : (hiltonMilnerT n k t).toHypergraph.spectralRadius k <
      (franklT n k t).toHypergraph.spectralRadius k) :
    F.toHypergraph.spectralRadius k =
      max ((franklT n k t).toHypergraph.spectralRadius k)
        ((hiltonMilnerT n k t).toHypergraph.spectralRadius k) ↔
      F.IsIso (franklT n k t) := by
  rw [spectral_hilton_milner_frankl_eq_iff F hnt ht1 htk hn]
  exact ⟨fun h ↦ h.elim And.left fun ⟨_, hle⟩ ↦ absurd hlt (not_lt_of_ge hle),
    fun hiso ↦ Or.inl ⟨hiso, hlt.le⟩⟩

/-- Item `(i)` (Hilton--Milner-dominant branch) of `thm:main`: when `ρ(A_{n,k,t}) < ρ(H_{n,k,t})`,
equality holds if and only if `F` is isomorphic to `hiltonMilnerT n k t`. -/
theorem spectral_hilton_milner_frankl_case_lt_right {n k t : ℕ} (F : UniformHypergraph k (Fin n))
    (hnt : F.edges.IsNontriviallyTIntersecting t) (ht1 : 1 ≤ t) (htk : t + 2 ≤ k)
    (hn : 100 * 2 ^ k * k ^ 7 ≤ n)
    (hlt : (franklT n k t).toHypergraph.spectralRadius k <
      (hiltonMilnerT n k t).toHypergraph.spectralRadius k) :
    F.toHypergraph.spectralRadius k =
      max ((franklT n k t).toHypergraph.spectralRadius k)
        ((hiltonMilnerT n k t).toHypergraph.spectralRadius k) ↔
      F.IsIso (hiltonMilnerT n k t) := by
  rw [spectral_hilton_milner_frankl_eq_iff F hnt ht1 htk hn]
  exact ⟨fun h ↦ h.elim (fun ⟨_, hle⟩ ↦ absurd hlt (not_lt_of_ge hle)) And.left,
    fun hiso ↦ Or.inr ⟨hiso, hlt.le⟩⟩

/-- Item `(ii)` of `thm:main`: when `ρ(A_{n,k,t}) = ρ(H_{n,k,t})`, equality holds if and only if
`F` is isomorphic to either `franklT n k t` or `hiltonMilnerT n k t`. -/
theorem spectral_hilton_milner_frankl_case_eq {n k t : ℕ} (F : UniformHypergraph k (Fin n))
    (hnt : F.edges.IsNontriviallyTIntersecting t) (ht1 : 1 ≤ t) (htk : t + 2 ≤ k)
    (hn : 100 * 2 ^ k * k ^ 7 ≤ n)
    (heq : (franklT n k t).toHypergraph.spectralRadius k =
      (hiltonMilnerT n k t).toHypergraph.spectralRadius k) :
    F.toHypergraph.spectralRadius k =
      max ((franklT n k t).toHypergraph.spectralRadius k)
        ((hiltonMilnerT n k t).toHypergraph.spectralRadius k) ↔
      F.IsIso (franklT n k t) ∨ F.IsIso (hiltonMilnerT n k t) := by
  rw [spectral_hilton_milner_frankl_eq_iff F hnt ht1 htk hn]
  exact ⟨fun h ↦ h.elim (Or.inl ∘ And.left) (Or.inr ∘ And.left),
    fun h ↦ h.elim (fun hA ↦ Or.inl ⟨hA, heq.ge⟩) (fun hH ↦ Or.inr ⟨hH, heq.le⟩)⟩

/-- Combined finite-`n` spectral Hilton--Milner--Frankl theorem (`thm:main`, standard Lean axioms)
bundling the extremal inequality and complete equality characterization. -/
theorem spectral_hilton_milner_frankl {n k t : ℕ} (F : UniformHypergraph k (Fin n))
    (hnt : F.edges.IsNontriviallyTIntersecting t) (ht1 : 1 ≤ t) (htk : t + 2 ≤ k)
    (hn : 100 * 2 ^ k * k ^ 7 ≤ n) :
    F.toHypergraph.spectralRadius k ≤
      max ((franklT n k t).toHypergraph.spectralRadius k)
        ((hiltonMilnerT n k t).toHypergraph.spectralRadius k) ∧
    (F.toHypergraph.spectralRadius k =
      max ((franklT n k t).toHypergraph.spectralRadius k)
        ((hiltonMilnerT n k t).toHypergraph.spectralRadius k) ↔
      (F.IsIso (franklT n k t) ∧
        (hiltonMilnerT n k t).toHypergraph.spectralRadius k ≤
          (franklT n k t).toHypergraph.spectralRadius k) ∨
      (F.IsIso (hiltonMilnerT n k t) ∧
        (franklT n k t).toHypergraph.spectralRadius k ≤
          (hiltonMilnerT n k t).toHypergraph.spectralRadius k)) :=
  ⟨spectral_hilton_milner_frankl_bound F hnt ht1 htk hn,
    spectral_hilton_milner_frankl_eq_iff F hnt ht1 htk hn⟩

/-- Concrete intended-domain joint non-vacuity witness at `k = 3`, `t = 1`, and
`n = 100 * 2 ^ 3 * 3 ^ 7` verifying simultaneous satisfiability of all hypotheses of
`spectral_hilton_milner_frankl` on both `franklT n 3 1` and `hiltonMilnerT n 3 1`. -/
theorem exists_nontrivial_witness_k3_t1 :
    ∃ (n k t : ℕ) (F H : UniformHypergraph k (Fin n)),
      k = 3 ∧ t = 1 ∧ n = 100 * 2 ^ 3 * 3 ^ 7 ∧
      Nontrivial (Fin n) ∧ 1 ≤ t ∧ t + 2 ≤ k ∧ 100 * 2 ^ k * k ^ 7 ≤ n ∧
      F = franklT n k t ∧ H = hiltonMilnerT n k t ∧
      F.edges.IsNontriviallyTIntersecting t ∧ H.edges.IsNontriviallyTIntersecting t ∧
      0 < F.toHypergraph.spectralRadius k ∧ 0 < H.toHypergraph.spectralRadius k := by
  let n : ℕ := 100 * 2 ^ 3 * 3 ^ 7
  have hbeta_pos : ∀ m : ℕ, 1 ≤ m → 0 < betaCoeff 1 3 m := fun m hm ↦ by
    rw [betaCoeff_def, Nat.choose_one_right, Nat.factorial_one, Nat.cast_one, one_mul]
    exact mul_pos (Nat.cast_pos.mpr hm) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _)
  refine ⟨n, 3, 1, franklT n 3 1, hiltonMilnerT n 3 1, rfl, rfl, rfl,
    ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩, by decide, by decide, le_rfl, rfl, rfl,
    franklT_isNontriviallyTIntersecting (by decide) (by decide) (by decide),
    hiltonMilnerT_isNontriviallyTIntersecting (by decide) (by decide) (by decide), ?_, ?_⟩
  · have hA : 0 < pureMA n 3 1 := by
      rw [pureMA_def]; exact mul_pos (constA0_pos (by decide)) (hbeta_pos _ (by decide))
    have hlp := hA.trans_le (pureMA_le_lpRadius_franklT (by decide) (by decide) (by decide))
    rw [lpRadius_eq_mul_spectralRadius (by decide)] at hlp
    exact pos_of_mul_pos_right hlp (Nat.cast_nonneg _)
  · have hH : 0 < pureMH n 3 1 := by
      rw [pureMH_def]; exact mul_pos (constH0_pos (by decide)) (hbeta_pos _ (by decide))
    have hlp := hH.trans_le (pureMH_le_lpRadius_hiltonMilnerT (by decide) (by decide) (by decide))
    rw [lpRadius_eq_mul_spectralRadius (by decide)] at hlp
    exact pos_of_mul_pos_right hlp (Nat.cast_nonneg _)

end MainExtremalTheorem

/-! ### 3. Asymptotic Comparison as `n → ∞` (`eq:ratio-asymptotic`, `thm:main`) -/

section AsymptoticComparison

private lemma tendsto_const_div_nat_rpow {α : ℝ} (c : ℝ) (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ c / (n : ℝ) ^ α) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)

private lemma thetaVal_pos {k : ℕ} (hk : 2 ≤ k) : 0 < thetaVal k := by
  rw [thetaVal_def]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact div_pos (by linarith) (by linarith)

private lemma tendsto_div_of_betaCoeff_sandwich {k t u : ℕ} {f : ℕ → ℝ} {C₀ C₁ C₂ : ℝ}
    (ht : 1 ≤ t) (htk : t + 2 ≤ k) (hu : u ≤ k + 1) (hC₀ : 0 ≤ C₀)
    (hlo : ∀ n, k + 1 ≤ n → C₀ * betaCoeff (k - t - 1) k (n - u) ≤ f n)
    (hhi : ∀ n, k + 1 ≤ n → f n ≤ C₀ * betaCoeff (k - t - 1) k (n - u) +
      C₁ * (n : ℝ) ^ (((k - t - 2 : ℕ) : ℝ) * thetaVal k) + C₂) :
    Tendsto (fun n : ℕ ↦ f n / (n : ℝ) ^ (((k - t - 1 : ℕ) : ℝ) * thetaVal k))
      atTop (nhds C₀) := by
  have hk1 : 1 ≤ k := ht.trans (Nat.le_of_add_right_le htk)
  have hθ : 0 < thetaVal k := thetaVal_pos (by omega)
  have hdθ : 0 < ((k - t - 1 : ℕ) : ℝ) * thetaVal k := mul_pos (Nat.cast_pos.mpr (by omega)) hθ
  let lo : ℕ → ℝ := fun n ↦ C₀ * (1 - luBound (k - t - 1) k u / (n : ℝ))
  let hi : ℕ → ℝ := fun n ↦ C₀ + C₁ / (n : ℝ) ^ thetaVal k +
    C₂ / (n : ℝ) ^ (((k - t - 1 : ℕ) : ℝ) * thetaVal k)
  have hlo_lim : Tendsto lo atTop (nhds C₀) := by
    have hdiv := tendsto_const_nhds (x := luBound (k - t - 1) k u).div_atTop
      tendsto_natCast_atTop_atTop
    simpa [lo] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).const_mul C₀
  have hhi_lim : Tendsto hi atTop (nhds C₀) := by
    simpa [hi] using (tendsto_const_nhds.add (tendsto_const_div_nat_rpow C₁ hθ)).add
      (tendsto_const_div_nat_rpow C₂ hdθ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
    (eventually_atTop.mpr ⟨2 * (k + 1), fun n hn ↦ ?_⟩)
    (eventually_atTop.mpr ⟨k + 1, fun n hn ↦ ?_⟩)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ (((k - t - 1 : ℕ) : ℝ) * thetaVal k) :=
      Real.rpow_pos_of_pos hn_pos _
    have hb := betaCoeff_lower (d := k - t - 1) (k := k) (u := u) (n := n) hk1 (by omega) (by omega)
    refine (le_div_iff₀ hrpow_pos).mpr ?_
    exact ((by ring : lo n * (n : ℝ) ^ (((k - t - 1 : ℕ) : ℝ) * thetaVal k) =
        C₀ * ((n : ℝ) ^ (((k - t - 1 : ℕ) : ℝ) * thetaVal k) *
          (1 - luBound (k - t - 1) k u / (n : ℝ)))).le.trans
      (mul_le_mul_of_nonneg_left hb hC₀)).trans (hlo n (by omega))
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ (((k - t - 1 : ℕ) : ℝ) * thetaVal k) :=
      Real.rpow_pos_of_pos hn_pos _
    have hM_le : C₀ * betaCoeff (k - t - 1) k (n - u) ≤
        C₀ * (n : ℝ) ^ (((k - t - 1 : ℕ) : ℝ) * thetaVal k) :=
      mul_le_mul_of_nonneg_left (betaCoeff_le_pow hk1 (Nat.sub_le n u)) hC₀
    have hup := div_le_div_of_nonneg_right
      ((hhi n hn).trans (add_le_add (add_le_add hM_le le_rfl) le_rfl)) hrpow_pos.le
    refine hup.trans_eq ?_
    dsimp [hi]
    rw [add_div, add_div, mul_div_cancel_right₀ _ hrpow_pos.ne', rpow_d_theta_eq htk (by omega)]
    have h1 : (n : ℝ) ^ (((k - t - 2 : ℕ) : ℝ) * thetaVal k) ≠ 0 :=
      (Real.rpow_pos_of_pos hn_pos _).ne'
    have h2 : (n : ℝ) ^ thetaVal k ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    field_simp [h1, h2]

/-- Asymptotic limit `λ(H_{n,k,t}) / n^(d θ) → H_0` as `n → ∞` under standard Lean axioms. -/
theorem tendsto_lpRadius_hiltonMilnerT_div {k t : ℕ} (ht : 1 ≤ t) (htk : t + 2 ≤ k) :
    Tendsto
      (fun n : ℕ ↦
        lpRadius k (hiltonMilnerT n k t) / (n : ℝ) ^ (((k - t - 1 : ℕ) : ℝ) * thetaVal k))
      atTop (nhds (constH0 k t)) :=
  tendsto_div_of_betaCoeff_sandwich ht htk (u := k + 1)
    (C₁ := (constBS k t : ℝ) * constZ (k - t - 1) k)
    (C₂ := ((k.factorial * t : ℕ) : ℝ) ^ thetaVal k) le_rfl (constH0_pos (by omega)).le
    (fun n hn ↦ by
      rw [← Nat.sub_sub n k 1, ← pureMH_def]; exact pureMH_le_lpRadius_hiltonMilnerT ht htk hn)
    (fun n hn ↦ by
      rw [← Nat.sub_sub n k 1, ← pureMH_def]; exact lpRadius_hiltonMilnerT_le_pureMH_add ht htk hn)

/-- Asymptotic limit `λ(A_{n,k,t}) / n^(d θ) → A_0` as `n → ∞` under standard Lean axioms. -/
theorem tendsto_lpRadius_franklT_div {k t : ℕ} (ht : 1 ≤ t) (htk : t + 2 ≤ k) :
    Tendsto
      (fun n : ℕ ↦
        lpRadius k (franklT n k t) / (n : ℝ) ^ (((k - t - 1 : ℕ) : ℝ) * thetaVal k))
      atTop (nhds (constA0 k t)) :=
  tendsto_div_of_betaCoeff_sandwich ht htk (u := t + 2)
    (C₁ := constZ (k - t - 1) k) (C₂ := 0) (by omega) (constA0_pos (by omega)).le
    (fun n hn ↦ by
      rw [← Nat.sub_sub n t 2, ← pureMA_def]
      exact pureMA_le_lpRadius_franklT ht htk (by omega))
    (fun n hn ↦ by
      rw [← Nat.sub_sub n t 2, ← pureMA_def, add_zero]
      exact lpRadius_franklT_le_pureMA_add ht htk (by omega))

/-- Asymptotic `λ`-spectral ratio `λ(A_{n,k,t}) / λ(H_{n,k,t}) → exp(Φ_t(k) / k)`
(`eq:ratio-asymptotic`, standard Lean axioms). -/
theorem tendsto_lpRadius_ratio {k t : ℕ} (ht : 1 ≤ t) (htk : t + 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ lpRadius k (franklT n k t) / lpRadius k (hiltonMilnerT n k t))
      atTop (nhds (Real.exp (phiFun t (k : ℝ) / (k : ℝ)))) := by
  have hquot := (tendsto_lpRadius_franklT_div ht htk).div
    (tendsto_lpRadius_hiltonMilnerT_div ht htk) (constH0_pos (by omega)).ne'
  rw [constA0_div_constH0_eq_exp ht htk] at hquot
  refine hquot.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  exact div_div_div_cancel_right₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne' _ _

/-- Asymptotic `ρ`-spectral ratio `ρ(A_{n,k,t}) / ρ(H_{n,k,t}) → exp(Φ_t(k) / k)`
(`eq:ratio-asymptotic`, standard Lean axioms). -/
theorem tendsto_spectralRadius_ratio {k t : ℕ} (ht : 1 ≤ t) (htk : t + 2 ≤ k) :
    Tendsto
      (fun n : ℕ ↦ (franklT n k t).toHypergraph.spectralRadius k /
        (hiltonMilnerT n k t).toHypergraph.spectralRadius k)
      atTop (nhds (Real.exp (phiFun t (k : ℝ) / (k : ℝ)))) := by
  have hk2 : 2 ≤ k := by omega
  have hfac_ne : (((k - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  refine (tendsto_lpRadius_ratio ht htk).congr fun n ↦ ?_
  rw [lpRadius_eq_mul_spectralRadius hk2, lpRadius_eq_mul_spectralRadius hk2,
    mul_div_mul_left _ _ hfac_ne]

private lemma eventually_hiltonMilnerT_lt_franklT_of_phiFun_pos {k t : ℕ} (ht : 1 ≤ t)
    (htk : t + 2 ≤ k) (hpos : 0 < phiFun t (k : ℝ)) :
    ∀ᶠ n in atTop,
      (hiltonMilnerT n k t).toHypergraph.spectralRadius k <
        (franklT n k t).toHypergraph.spectralRadius k := by
  have hk1 : 1 ≤ k := ht.trans (Nat.le_of_add_right_le htk)
  have hexp_gt : 1 < Real.exp (phiFun t (k : ℝ) / (k : ℝ)) :=
    Real.one_lt_exp_iff.mpr (div_pos hpos (Nat.cast_pos.mpr hk1))
  rw [← constA0_div_constH0_eq_exp ht htk, one_lt_div (constH0_pos hk1)] at hexp_gt
  have hev := (tendsto_lpRadius_hiltonMilnerT_div ht htk).eventually_lt
    (tendsto_lpRadius_franklT_div ht htk) hexp_gt
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  exact (spectralRadius_lt_iff_lpRadius_lt (by omega) _ _).mpr
    ((div_lt_div_iff_of_pos_right (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _)).mp hn)

private lemma eventually_franklT_lt_hiltonMilnerT_of_phiFun_neg {k t : ℕ} (ht : 1 ≤ t)
    (htk : t + 2 ≤ k) (hneg : phiFun t (k : ℝ) < 0) :
    ∀ᶠ n in atTop,
      (franklT n k t).toHypergraph.spectralRadius k <
        (hiltonMilnerT n k t).toHypergraph.spectralRadius k := by
  have hk1 : 1 ≤ k := ht.trans (Nat.le_of_add_right_le htk)
  have hexp_lt : Real.exp (phiFun t (k : ℝ) / (k : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hneg (Nat.cast_pos.mpr hk1))
  rw [← constA0_div_constH0_eq_exp ht htk, div_lt_one (constH0_pos hk1)] at hexp_lt
  have hev := (tendsto_lpRadius_franklT_div ht htk).eventually_lt
    (tendsto_lpRadius_hiltonMilnerT_div ht htk) hexp_lt
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  exact (spectralRadius_lt_iff_lpRadius_lt (by omega) _ _).mpr
    ((div_lt_div_iff_of_pos_right (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _)).mp hn)

/-- For fixed `1 ≤ t` and `t + 2 ≤ k` with `(k : ℝ) < κ_t`, the Frankl family has strictly larger
asymptotic spectral radius than the Hilton--Milner family (`thm:main`, standard Lean axioms). -/
theorem eventually_hiltonMilnerT_lt_franklT_of_lt_kappa {k t : ℕ} (ht : 1 ≤ t)
    (htk : t + 2 ≤ k) (hlt : (k : ℝ) < kappaTransition t) :
    ∀ᶠ n in atTop,
      (hiltonMilnerT n k t).toHypergraph.spectralRadius k <
        (franklT n k t).toHypergraph.spectralRadius k := by
  have hk1 : (t : ℝ) + 1 < (k : ℝ) := by
    simpa [Nat.cast_add] using (show ((t + 1 : ℕ) : ℝ) < (k : ℝ) by exact_mod_cast (by omega))
  exact eventually_hiltonMilnerT_lt_franklT_of_phiFun_pos ht htk (phiFun_pos_of_lt_kappa ht hk1 hlt)

/-- For fixed `1 ≤ t` and `t + 2 ≤ k` with `κ_t < (k : ℝ)`, the Hilton--Milner family has strictly
larger asymptotic spectral radius than the Frankl family (`thm:main`, standard Lean axioms). -/
theorem eventually_franklT_lt_hiltonMilnerT_of_gt_kappa {k t : ℕ} (ht : 1 ≤ t)
    (htk : t + 2 ≤ k) (hgt : kappaTransition t < (k : ℝ)) :
    ∀ᶠ n in atTop,
      (franklT n k t).toHypergraph.spectralRadius k <
        (hiltonMilnerT n k t).toHypergraph.spectralRadius k :=
  eventually_franklT_lt_hiltonMilnerT_of_phiFun_neg ht htk (phiFun_neg_of_gt_kappa ht hgt)

/-- Integer-threshold asymptotic dominance of `franklT n k t` for `t + 2 ≤ k ≤ ⌊κ_t⌋` (`thm:main`,
using `Nat.mihailescu_catalan` via `phiFun_pos_of_le_floor_kappa`). -/
theorem eventually_hiltonMilnerT_lt_franklT_of_le_floor {k t : ℕ} (ht : 1 ≤ t)
    (htk : t + 2 ≤ k) (hle : k ≤ Nat.floor (kappaTransition t)) :
    ∀ᶠ n in atTop,
      (hiltonMilnerT n k t).toHypergraph.spectralRadius k <
        (franklT n k t).toHypergraph.spectralRadius k :=
  eventually_hiltonMilnerT_lt_franklT_of_phiFun_pos ht htk
    (phiFun_pos_of_le_floor_kappa ht htk hle)

/-- Integer-threshold asymptotic dominance of `hiltonMilnerT n k t` for `⌈κ_t⌉ ≤ k` (`thm:main`,
using `Nat.mihailescu_catalan` via `phiFun_neg_of_ceil_le_kappa`). -/
theorem eventually_franklT_lt_hiltonMilnerT_of_ceil_le {k t : ℕ} (ht : 1 ≤ t)
    (htk : t + 2 ≤ k) (hle : Nat.ceil (kappaTransition t) ≤ k) :
    ∀ᶠ n in atTop,
      (franklT n k t).toHypergraph.spectralRadius k <
        (hiltonMilnerT n k t).toHypergraph.spectralRadius k :=
  eventually_franklT_lt_hiltonMilnerT_of_phiFun_neg ht htk
    (phiFun_neg_of_ceil_le_kappa ht hle)

end AsymptoticComparison

end Papers.arxiv_2608_06810
