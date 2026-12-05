module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain E. Cappell, Edward Y. Miller,
   "Maslov Indicies In Symplectic Geometry Revisited", arXiv:2609.03061,
   https://arxiv.org/abs/2609.03061. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03061.CircleCrossing
public import Papers.arxiv_2609_03061.FirstKindEigenvalues

import PaperLib.Analysis.Spectral.RieszPerturbation
import PaperLib.KnotTheory.TristramLevine.Nullity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Continuity of the Salamon–Zehnder Map and the `±1`-Free Symplectic Locus

This module formalizes continuity of the Salamon–Zehnder map $\rho : \mathrm{Sp}(2n, \mathbb{R})
\to S^1$, single-valuedness of $\rho^2$ on the $\pm 1$-free locus
$X = \mathrm{Sp}(2n, \mathbb{R}) \setminus (\mathrm{Sp}_1 \cup \mathrm{Sp}_{-1})$, vanishing of
the degree of $\rho$ on loops in $X$, and the erratum witness showing that a connected component
of $X \subset \mathrm{SL}(2, \mathbb{R})$ need not be simply connected, from Sylvain E. Cappell
and Edward Y. Miller, *Maslov Indicies In Symplectic Geometry Revisited* (`arXiv:2609.03061v1`),
under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_03061

open Complex Filter Matrix Polynomial Set Topology
open scoped unitInterval

section ContinuityAndLocusX

private def symplecticCLM {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) : (n ⊕ n → ℂ) →L[ℂ] (n ⊕ n → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (M.1.map Complex.ofReal))

private lemma charpoly_symplecticCLM {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) :
    (symplecticCLM M).toLinearMap.charpoly = (M.1.map Complex.ofReal).charpoly :=
  Matrix.charpoly_toLin' (M.1.map Complex.ofReal)

private lemma continuous_symplecticCLM {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (symplecticCLM (n := n)) := by
  let L : Matrix (n ⊕ n) (n ⊕ n) ℝ →ₗ[ℝ] ((n ⊕ n → ℂ) →L[ℂ] (n ⊕ n → ℂ)) :=
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap (Matrix.toLin' (A.map Complex.ofReal))
      map_add' := fun A B ↦ by
        ext v k; simp only [add_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
          Pi.add_apply, mulVec, dotProduct, Matrix.map_apply, Matrix.add_apply, Complex.ofReal_add,
          add_mul, Finset.sum_add_distrib]
      map_smul' := fun r A ↦ by
        ext v k; simp only [smul_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
          Pi.smul_apply, Complex.real_smul, mulVec, dotProduct, Matrix.map_apply, Matrix.smul_apply,
          smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  exact (LinearMap.continuous_of_finiteDimensional L).comp continuous_subtype_val

private lemma pow_sub_eq_zero_imp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} {z : ℂ} (hz : z ∉ spectrum ℂ T) {k : ℕ} {x : E}
    (hx : ((T - algebraMap ℂ (E →L[ℂ] E) z) ^ k) x = 0) : x = 0 := by
  have hu : IsUnit (T - algebraMap ℂ (E →L[ℂ] E) z) := by
    rw [show T - algebraMap ℂ _ z = -(algebraMap ℂ _ z - T) by abel]
    exact IsUnit.neg (spectrum.notMem_iff.mp hz)
  obtain ⟨U, hU⟩ := hu.pow k
  have h1 := DFunLike.congr_fun (Units.inv_mul U) x
  rw [mul_apply_eq_comp, one_apply_eq_self, hU, hx, map_zero] at h1; exact h1.symm

private lemma range_rieszProjection_eq_biSup {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) {W : Set ℂ} [DecidablePred (· ∈ W)] {C : TauCeti.Contour.Cycle}
    (hC : ((symplecticCLM M).toLinearMap.toPMap ⊤).IsSpectralCycle W C) :
    LinearMap.range (((symplecticCLM M).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap =
      ⨆ z ∈ (M.1.map Complex.ofReal).charpoly.roots.toFinset.filter (· ∈ W),
        symplecticGenEigenspace M.1 z := by
  set T : (n ⊕ n → ℂ) →L[ℂ] (n ⊕ n → ℂ) := symplecticCLM M
  let alg : ℂ → ((n ⊕ n → ℂ) →L[ℂ] (n ⊕ n → ℂ)) := algebraMap ℂ ((n ⊕ n → ℂ) →L[ℂ] (n ⊕ n → ℂ))
  set P := (T.toLinearMap.toPMap ⊤).rieszProjection C
  set Rm := LinearMap.range P.toLinearMap; set Km := LinearMap.ker P.toLinearMap
  set R := (M.1.map Complex.ofReal).charpoly.roots.toFinset
  have hcompl := LinearPMap.isCompl_range_ker_rieszProjection hC
  have hcomm_sub (z : ℂ) : ∀ m x, P (((T - alg z) ^ m) x) = ((T - alg z) ^ m) (P x) := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro x
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      change P (T (((T - alg z) ^ m) x) - z • ((T - alg z) ^ m) x) =
        T (((T - alg z) ^ m) (P x)) - z • ((T - alg z) ^ m) (P x)
      have hcomm : P (T (((T - alg z) ^ m) x)) = T (P (((T - alg z) ^ m) x)) :=
        LinearPMap.rieszProjection_apply_comm hC.isIn_resolventSet
          ⟨((T - alg z) ^ m) x, Submodule.mem_top⟩
      rw [map_sub, map_smul, hcomm, ih]
  have hker_mem {z : ℂ} {v : n ⊕ n → ℂ} (hv : v ∈ symplecticGenEigenspace M.1 z) :
      ((T - alg z) ^ (2 * Fintype.card n)) v = 0 := by
    have hpow : ∀ m x, ((T - alg z) ^ m) x = ((T.toLinearMap - z • 1) ^ m) x := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro x
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
        change T (((T - alg z) ^ m) x) - z • ((T - alg z) ^ m) x =
          T.toLinearMap (((T.toLinearMap - z • 1) ^ m) x) - z • ((T.toLinearMap - z • 1) ^ m) x
        rw [ih]; rfl
    rw [hpow]
    rw [symplecticGenEigenspace_def, Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
      Module.finrank_pi, Fintype.card_sum, ← two_mul, Module.End.mem_genEigenspace_nat] at hv
    exact hv
  have hP_proj {u w v : n ⊕ n → ℂ} (hu : u ∈ Rm) (hw : w ∈ Km) (huv : u + w = v) : P v = u := by
    obtain ⟨y, hy⟩ := hu
    have hPy : P u = u := by
      rw [← hy]; exact LinearPMap.rieszProjection_apply_idem hC y
    rw [← huv, map_add, hPy, show P w = 0 from hw, add_zero]
  have hsub_R : ∀ z ∈ R, z ∈ W → symplecticGenEigenspace M.1 z ≤ Rm := by
    intro z _ hzW v hv
    obtain ⟨u, hu, w, hw, huv⟩ := Submodule.mem_sup.mp
      (hcompl.codisjoint.eq_top ▸ Submodule.mem_top : v ∈ Rm ⊔ Km)
    let A_K : Km →L[ℂ] Km := (T.comp Km.subtypeL).codRestrict Km fun x ↦
      (LinearPMap.isInvariant_ker_rieszProjection hC.isIn_resolventSet).apply_mem
        ⟨(x : n ⊕ n → ℂ), Submodule.mem_top⟩ x.2
    have hAK_eq : A_K.toLinearMap.toPMap ⊤ = LinearPMap.spectralPartOnKer hC.isIn_resolventSet :=
      LinearPMap.ext (by
          ext x
          change True ↔ x ∈ (LinearPMap.spectralPartOnKer hC.isIn_resolventSet).domain
          rw [LinearPMap.mem_spectralPartOnKer_domain]; exact ⟨fun _ ↦ ⟨⟩, fun _ ↦ ⟨⟩⟩)
        fun x _ hy ↦ Subtype.ext (by
          change (A_K x : n ⊕ n → ℂ) = _; rw [LinearPMap.coe_spectralPartOnKer_apply]; rfl)
    have hz_not : z ∉ spectrum ℂ A_K := by
      rw [← ContinuousLinearMap.spectrum_toPMap_top, hAK_eq,
        LinearPMap.spectrum_spectralPartOnKer hC]; exact fun h ↦ h.2 hzW
    have hcoe : ∀ m (x : Km), ((((A_K - algebraMap ℂ _ z) ^ m) x : Km) : n ⊕ n → ℂ) =
        ((T - alg z) ^ m) x.1 := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro x
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
        change (A_K (((A_K - algebraMap ℂ _ z) ^ m) x) : n ⊕ n → ℂ) -
            z • (((A_K - algebraMap ℂ _ z) ^ m) x : n ⊕ n → ℂ) =
          T (((T - alg z) ^ m) x.1) - z • ((T - alg z) ^ m) x.1
        have hAK_app : (A_K (((A_K - algebraMap ℂ _ z) ^ m) x) : n ⊕ n → ℂ) =
            T (((A_K - algebraMap ℂ _ z) ^ m) x : Km).1 := rfl
        rw [hAK_app, ih]
    have hw_eq : w = v - P v := by rw [hP_proj hu hw huv, ← huv]; abel
    have hw0 : (⟨w, hw⟩ : Km) = 0 := pow_sub_eq_zero_imp hz_not (Subtype.ext <| by
      change ((((A_K - algebraMap ℂ _ z) ^ (2 * Fintype.card n)) ⟨w, hw⟩ : Km) : n ⊕ n → ℂ) = 0
      rw [hcoe (2 * Fintype.card n) ⟨w, hw⟩]
      change ((T - alg z) ^ (2 * Fintype.card n)) w = 0
      rw [hw_eq, map_sub, ← hcomm_sub, hker_mem hv, map_zero, sub_zero])
    have hw_zero : w = 0 := congrArg Subtype.val hw0
    rw [← huv, hw_zero, add_zero]; exact hu
  have hsub_K : ∀ z ∈ R, z ∉ W → symplecticGenEigenspace M.1 z ≤ Km := by
    intro z _ hzW v hv
    obtain ⟨u, hu, w, hw, huv⟩ := Submodule.mem_sup.mp
      (hcompl.codisjoint.eq_top ▸ Submodule.mem_top : v ∈ Rm ⊔ Km)
    let A_R := LinearPMap.spectralPartOnRange hC
    have hz_not : z ∉ spectrum ℂ A_R := by
      rw [LinearPMap.spectrum_spectralPartOnRange hC]; exact hzW
    have hcoe : ∀ m (x : Rm), ((((A_R - algebraMap ℂ _ z) ^ m) x : Rm) : n ⊕ n → ℂ) =
        ((T - alg z) ^ m) x.1 := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro x
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
        change (A_R (((A_R - algebraMap ℂ _ z) ^ m) x) : n ⊕ n → ℂ) -
            z • (((A_R - algebraMap ℂ _ z) ^ m) x : n ⊕ n → ℂ) =
          T (((T - alg z) ^ m) x.1) - z • ((T - alg z) ^ m) x.1
        have hAR : (A_R (((A_R - algebraMap ℂ _ z) ^ m) x) : n ⊕ n → ℂ) =
            T ((((A_R - algebraMap ℂ _ z) ^ m) x : Rm) : n ⊕ n → ℂ) := by
          dsimp only [A_R]; rw [LinearPMap.coe_spectralPartOnRange_apply]; rfl
        rw [hAR, ih]
    have hu0 : (⟨u, hu⟩ : Rm) = 0 := pow_sub_eq_zero_imp hz_not (Subtype.ext <| by
      change ((((A_R - algebraMap ℂ _ z) ^ (2 * Fintype.card n)) ⟨u, hu⟩ : Rm) : n ⊕ n → ℂ) = 0
      rw [hcoe (2 * Fintype.card n) ⟨u, hu⟩]
      change ((T - alg z) ^ (2 * Fintype.card n)) u = 0
      rw [← hP_proj hu hw huv, ← hcomm_sub, hker_mem hv, map_zero])
    have hu_zero : u = 0 := congrArg Subtype.val hu0
    rw [← huv, hu_zero, zero_add]; exact hw
  set E_W := ⨆ z ∈ R.filter (· ∈ W), symplecticGenEigenspace M.1 z
  set E_notW := ⨆ z ∈ R.filter (· ∉ W), symplecticGenEigenspace M.1 z
  have hEW_le : E_W ≤ Rm := iSup₂_le fun z hz ↦
    hsub_R z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2
  have hsup_top : E_W ⊔ E_notW = ⊤ := by
    rw [eq_top_iff, ← iSup_symplecticGenEigenspace_roots_eq_top M.1]; refine iSup₂_le fun z hz ↦ ?_
    by_cases hzW : z ∈ W
    · exact le_sup_of_le_left (le_biSup _ (Finset.mem_filter.mpr ⟨hz, hzW⟩))
    · exact le_sup_of_le_right (le_biSup _ (Finset.mem_filter.mpr ⟨hz, hzW⟩))
  refine le_antisymm (fun x hxR ↦ ?_) hEW_le
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp
    (hsup_top ▸ Submodule.mem_top : x ∈ E_W ⊔ E_notW)
  have hwR : w ∈ Rm := by simpa using Rm.sub_mem hxR (hEW_le hu)
  have hEnotW_le : E_notW ≤ Km :=
    iSup₂_le fun z hz ↦ hsub_K z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2
  rw [hcompl.disjoint.le_bot ⟨hwR, hEnotW_le hw⟩, add_zero]; exact hu

private lemma sum_rootMult_filter_eq_countP (p : ℂ[X]) (P : ℂ → Prop) [DecidablePred P] :
    ∑ z ∈ p.roots.toFinset.filter P, p.rootMultiplicity z = p.roots.countP P := by
  simp_rw [← Polynomial.count_roots]
  rw [Multiset.countP_eq_card_filter, ← Multiset.toFinset_sum_count_eq (p.roots.filter P),
    Multiset.toFinset_filter]
  exact Finset.sum_congr rfl fun z hz ↦
    (Multiset.count_filter_of_pos (Finset.mem_filter.mp hz).2).symm

private lemma finrank_biSup_of_supIndep {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (s : Finset ι) (W : ι → Submodule ℂ V) (hind : s.SupIndep W) :
    Module.finrank ℂ ↥(⨆ i ∈ s, W i) = ∑ i ∈ s, Module.finrank ℂ (W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    have hdisj : Disjoint (W a) (⨆ i ∈ s, W i) := by
      rw [← Finset.sup_eq_iSup]
      exact (Finset.supIndep_iff_disjoint_erase.mp hind a (Finset.mem_insert_self a s)).mono_right
        (by rw [Finset.erase_insert ha])
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (W a) (⨆ i ∈ s, W i)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup
    rw [hsup, ih (hind.subset (Finset.subset_insert a s))]

private lemma kreinMatrixOn_det_ne_zero {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] (M : Matrix.symplecticGroup n ℝ) {μ : ℂ} (hμ1 : ‖μ‖ = 1)
    (b : Module.Basis ι ℂ (symplecticGenEigenspace M.1 μ)) : (kreinMatrixOn b).det ≠ 0 := by
  rw [← Matrix.nullity_eq_zero_iff_det_ne_zero, Matrix.nullity_def, Submodule.finrank_eq_zero,
    LinearMap.ker_eq_bot']
  intro c hc
  have hc0 : b.equivFun.symm c = 0 := Subtype.ext <|
    symplecticSesquilinear_nondegenerate_on_unit_genEigenspace M.2 hμ1 (b.equivFun.symm c).2
      fun w hw ↦ by
        have hk := kreinHermitian_basis_repr b ⟨w, hw⟩ (b.equivFun.symm c)
        rw [b.equivFun.apply_symm_apply, show kreinMatrixOn b *ᵥ c = 0 from hc,
          dotProduct_zero, kreinHermitian_apply] at hk
        rw [symplecticSesquilinear_conj_symm,
          (mul_eq_zero.mp hk).resolve_left Complex.I_ne_zero, star_zero, neg_zero]
  have h1 := congrArg b.equivFun hc0; rwa [b.equivFun.apply_symm_apply, map_zero] at h1

private lemma posInertia_eq_card_pos_eigenvalues₀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    hA.posInertia =
      (Finset.univ.filter fun k : Fin (Fintype.card ι) ↦ 0 < hA.eigenvalues₀ k).card := by
  rw [hA.posInertia_def]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  rw [← Finset.card_map e.symm.toEmbedding]; congr 1; ext k
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply]
  exact ⟨fun ⟨j, hj, hjk⟩ ↦ by
      rw [← hjk, ← hA.eigenvalues_apply_equivOfCardEq]; simpa [e] using hj,
    fun hk ↦ ⟨e k, by rwa [hA.eigenvalues_apply_equivOfCardEq], e.symm_apply_apply k⟩⟩

private lemma exists_gap_abs_eigenvalues₀_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hdet : A.det ≠ 0) :
    ∃ δ > 0, ∀ i : Fin (Fintype.card ι), δ ≤ |hA.eigenvalues₀ i| := by
  have heig_ne : ∀ i : Fin (Fintype.card ι), hA.eigenvalues₀ i ≠ 0 := fun i hi ↦ by
    have hrank := hA.rank_eq_card_non_zero_eigenvalues₀
    have hsum := A.rank_add_nullity
    rw [(Matrix.nullity_eq_zero_iff_det_ne_zero _).mpr hdet, add_zero, hrank] at hsum
    have hlt := Fintype.card_subtype_compl (fun j : Fin (Fintype.card ι) ↦ hA.eigenvalues₀ j ≠ 0)
    have hpos : 0 < Fintype.card {j : Fin (Fintype.card ι) // ¬hA.eigenvalues₀ j ≠ 0} :=
      Fintype.card_pos_iff.mpr ⟨⟨i, not_not.mpr hi⟩⟩
    rw [Fintype.card_fin] at hlt
    omega
  by_cases hne : Nonempty (Fin (Fintype.card ι))
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ
      (fun i : Fin (Fintype.card ι) ↦ |hA.eigenvalues₀ i|) Finset.univ_nonempty
    exact ⟨|hA.eigenvalues₀ i₀|, abs_pos.mpr (heig_ne i₀), fun i ↦ hi₀ i (Finset.mem_univ i)⟩
  · exact ⟨1, zero_lt_one, fun i ↦ False.elim (hne ⟨i⟩)⟩

private lemma finrank_range_rieszProjection_circle_eventually_eq {n : Type*} [Fintype n]
    [DecidableEq n] (M₀ : Matrix.symplecticGroup n ℝ) {μ₀ : ℂ} {r ρ : ℝ}
    (hρ0 : 0 < ρ) (hρr : ρ < r)
    (hball : Metric.ball μ₀ r ∩ ((symplecticCLM M₀).toLinearMap.toPMap ⊤).spectrum = {μ₀}) :
    ∀ᶠ M in 𝓝 M₀,
      Module.finrank ℂ (LinearMap.range (((symplecticCLM M).toLinearMap.toPMap ⊤).rieszProjection
        (TauCeti.Contour.circleCycle μ₀ ρ)).toLinearMap) =
      Module.finrank ℂ (symplecticGenEigenspace M₀.1 μ₀) := by
  classical
  set C := TauCeti.Contour.circleCycle μ₀ ρ
  have hC₀ : ((symplecticCLM M₀).toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C :=
    LinearPMap.isSpectralCycle_circleCycle hball hρ0 hρr
  obtain ⟨rad, hrad0, -, hrad_sep⟩ := TauCeti.exists_pos_closedBall_subset_and_lt_dist
    (T := (symplecticCLM M₀).toLinearMap.charpoly.roots.toFinset)
    (U := fun _ ↦ Set.univ) (fun _ _ ↦ univ_mem)
  let ε₁ := min rad (min (ρ / 2) ((r - ρ) / 2))
  have hε₁0 : 0 < ε₁ := lt_min hrad0 (lt_min (half_pos hρ0) (half_pos (sub_pos.mpr hρr)))
  filter_upwards [ContinuousLinearMap.eventually_isSpectralCycle_of_tendsto
      (continuous_symplecticCLM.tendsto M₀) hC₀,
    ContinuousLinearMap.eventually_countP_roots_charpoly_mem_ball_of_tendsto
      (continuous_symplecticCLM.tendsto M₀) hε₁0 (fun z hz w hw hzw ↦ by
        have hs := hrad_sep z (Multiset.mem_toFinset.mpr hz) w (Multiset.mem_toFinset.mpr hw) hzw
        rw [dist_eq_norm] at hs; linarith [min_le_left rad (min (ρ / 2) ((r - ρ) / 2))])]
    with M hCM ⟨hcnt, hall_close⟩
  rw [range_rieszProjection_eq_biSup M hCM]
  have hSM_eq : (M.1.map Complex.ofReal).charpoly.roots.toFinset.filter
      (· ∈ spectrum ℂ (symplecticCLM M) ∩
        {z : ℂ | z ∉ TauCeti.Contour.Cycle.trace C ∧
          TauCeti.Contour.Cycle.windingNumber z C = 1}) =
      (M.1.map Complex.ofReal).charpoly.roots.toFinset.filter (· ∈ Metric.ball μ₀ ε₁) := by
    ext z; simp only [Finset.mem_filter, Multiset.mem_toFinset, Metric.mem_ball]; constructor
    · rintro ⟨hz_rt, _, _, hwind⟩
      obtain ⟨w, hw_rt, hzw⟩ := hall_close z (by rwa [charpoly_symplecticCLM])
      by_cases hwμ : w = μ₀
      · subst hwμ; refine ⟨hz_rt, ?_⟩; simpa [dist_eq_norm] using hzw
      · have hw_out : r ≤ ‖w - μ₀‖ := by
          by_contra! hlt
          have hw_spec : w ∈ ((symplecticCLM M₀).toLinearMap.toPMap ⊤).spectrum := by
            rw [ContinuousLinearMap.spectrum_toPMap_top,
              ContinuousLinearMap.mem_spectrum_iff_mem_roots_charpoly]; exact hw_rt
          exact hwμ (Set.mem_singleton_iff.mp
            (hball ▸ ⟨by simpa [dist_eq_norm] using hlt, hw_spec⟩))
        have hε₁_le : ε₁ ≤ (r - ρ) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        have hz_gt : ρ < dist z μ₀ := by
          have htri : ‖w - μ₀‖ ≤ ‖z - w‖ + ‖z - μ₀‖ := by
            simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub w z μ₀
          rw [dist_eq_norm]; linarith
        exact False.elim (zero_ne_one
          ((TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hρ0.le
            hz_gt).symm.trans hwind))
    · rintro ⟨hz_rt, hz_lt⟩
      have hlt_ρ : dist z μ₀ < ρ := lt_trans hz_lt
        (lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hρ0))
      refine ⟨hz_rt, by
        rw [ContinuousLinearMap.mem_spectrum_iff_mem_roots_charpoly, charpoly_symplecticCLM]
        exact hz_rt, ?_, TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hlt_ρ⟩
      rw [TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos hρ0, Metric.mem_sphere]
      exact ne_of_lt hlt_ρ
  rw [hSM_eq]
  rw [finrank_biSup_of_supIndep _ (symplecticGenEigenspace M.1)
    (iSupIndep.supIndep' _ (Module.End.independent_maxGenEigenspace
      (Matrix.toLin' (M.1.map Complex.ofReal))))]
  simp_rw [finrank_symplecticGenEigenspace]
  rw [sum_rootMult_filter_eq_countP]
  have hc := hcnt μ₀ (by
    have h2 := (show μ₀ ∈ Metric.ball μ₀ r ∩ ((symplecticCLM M₀).toLinearMap.toPMap ⊤).spectrum
      by rw [hball]; exact Set.mem_singleton μ₀).2
    rwa [ContinuousLinearMap.spectrum_toPMap_top,
      ContinuousLinearMap.mem_spectrum_iff_mem_roots_charpoly] at h2)
  rw [charpoly_symplecticCLM, charpoly_symplecticCLM] at hc
  rw [hc, ← finrank_symplecticGenEigenspace]

private lemma kreinPosDim_riesz_eventually_eq {n : Type*} [Fintype n] [DecidableEq n]
    (M₀ : Matrix.symplecticGroup n ℝ) {μ₀ : ℂ} (hμ₀1 : ‖μ₀‖ = 1) {r ρ : ℝ}
    (hρ0 : 0 < ρ) (hρr : ρ < r)
    (hball : Metric.ball μ₀ r ∩ ((symplecticCLM M₀).toLinearMap.toPMap ⊤).spectrum = {μ₀}) :
    ∀ᶠ M in 𝓝 M₀,
      kreinPosDim (LinearMap.range (((symplecticCLM M).toLinearMap.toPMap ⊤).rieszProjection
        (TauCeti.Contour.circleCycle μ₀ ρ)).toLinearMap) =
      kreinPosDim (symplecticGenEigenspace M₀.1 μ₀) := by
  classical
  set C := TauCeti.Contour.circleCycle μ₀ ρ
  have hC₀ : ((symplecticCLM M₀).toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C :=
    LinearPMap.isSpectralCycle_circleCycle hball hρ0 hρr
  set P₀ := ((symplecticCLM M₀).toLinearMap.toPMap ⊤).rieszProjection C
  have hμ₀_rt : μ₀ ∈ (M₀.1.map Complex.ofReal).charpoly.roots := by
    have h2 := (show μ₀ ∈ Metric.ball μ₀ r ∩ ((symplecticCLM M₀).toLinearMap.toPMap ⊤).spectrum
      by rw [hball]; exact Set.mem_singleton μ₀).2
    rwa [ContinuousLinearMap.spectrum_toPMap_top,
      ContinuousLinearMap.mem_spectrum_iff_mem_roots_charpoly, charpoly_symplecticCLM] at h2
  have hR₀ : LinearMap.range P₀.toLinearMap = symplecticGenEigenspace M₀.1 μ₀ := by
    rw [range_rieszProjection_eq_biSup M₀ hC₀,
      show (M₀.1.map Complex.ofReal).charpoly.roots.toFinset.filter (· ∈ ({μ₀} : Set ℂ)) = {μ₀} by
        ext z; simp only [Finset.mem_filter, Multiset.mem_toFinset, Set.mem_singleton_iff,
          Finset.mem_singleton]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hμ₀_rt, h⟩⟩,
      Finset.iSup_singleton]
  let W₀ := symplecticGenEigenspace M₀.1 μ₀
  let b₀ := Module.finBasis ℂ W₀; let ι := Fin (Module.finrank ℂ W₀)
  have hH₀ := isHermitian_kreinMatrixOn b₀
  have hdet₀ : (kreinMatrixOn b₀).det ≠ 0 := kreinMatrixOn_det_ne_zero M₀ hμ₀1 b₀
  obtain ⟨δ, hδ0, hδ_le⟩ := exists_gap_abs_eigenvalues₀_of_det_ne_zero hH₀ hdet₀
  have hC₀_in : C.IsIn (resolventSet ℂ (symplecticCLM M₀)) :=
    TauCeti.Contour.Cycle.isIn_iff.mpr fun z hz ↦
      (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff _ z).mp
        (TauCeti.Contour.Cycle.isIn_iff.mp hC₀.isIn_resolventSet hz)
  have hP_tend : Tendsto (fun M ↦ ((symplecticCLM M).toLinearMap.toPMap ⊤).rieszProjection C)
      (𝓝 M₀) (𝓝 P₀) :=
    ContinuousLinearMap.tendsto_rieszProjection_of_tendsto
      (continuous_symplecticCLM.tendsto M₀) hC₀_in
  have hvec_tend (i : ι) : Tendsto
      (fun M ↦ (((symplecticCLM M).toLinearMap.toPMap ⊤).rieszProjection C) (b₀ i : n ⊕ n → ℂ))
      (𝓝 M₀) (𝓝 (b₀ i : n ⊕ n → ℂ)) := by
    have hp0 : P₀ (b₀ i : n ⊕ n → ℂ) = (b₀ i : n ⊕ n → ℂ) := by
      obtain ⟨y, hy⟩ : (b₀ i : n ⊕ n → ℂ) ∈ LinearMap.range P₀.toLinearMap := hR₀ ▸ (b₀ i).2
      rw [← hy]; exact LinearPMap.rieszProjection_apply_idem hC₀ y
    have h := ((ContinuousLinearMap.apply ℂ (n ⊕ n → ℂ) (b₀ i : n ⊕ n → ℂ)).continuous.tendsto
      P₀).comp hP_tend
    change Tendsto _ (𝓝 M₀) (𝓝 (P₀ _)) at h; rwa [hp0] at h
  let G : Matrix.symplecticGroup n ℝ → Matrix ι ι ℂ := fun M ↦ Matrix.of fun i j ↦
    kreinHermitian
      ((((symplecticCLM M).toLinearMap.toPMap ⊤).rieszProjection C) (b₀ i : n ⊕ n → ℂ))
      ((((symplecticCLM M).toLinearMap.toPMap ⊤).rieszProjection C) (b₀ j : n ⊕ n → ℂ))
  have hG_entry (i j : ι) : Tendsto (fun M ↦ G M i j) (𝓝 M₀) (𝓝 (kreinMatrixOn b₀ i j)) := by
    have hcont_kh : Continuous (fun p : (n ⊕ n → ℂ) × (n ⊕ n → ℂ) ↦ kreinHermitian p.1 p.2) := by
      simp only [kreinHermitian_apply, symplecticSesquilinear_eq_sum]; fun_prop
    exact (hcont_kh.tendsto ((b₀ i : n ⊕ n → ℂ), (b₀ j : n ⊕ n → ℂ))).comp
      ((hvec_tend i).prodMk_nhds (hvec_tend j))
  have hG_tend : Tendsto G (𝓝 M₀) (𝓝 (kreinMatrixOn b₀)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hG_entry i j
  have hev_det : ∀ᶠ M in 𝓝 M₀, (G M).det ≠ 0 :=
    (((continuous_id.matrix_det).tendsto (kreinMatrixOn b₀)).comp hG_tend).eventually
      (isOpen_ne.mem_nhds hdet₀)
  let ε_mat := δ / (2 * (Fintype.card ι + 1 : ℝ))
  have hentries : ∀ᶠ M in 𝓝 M₀, ∀ i j : ι, ‖G M i j - kreinMatrixOn b₀ i j‖ ≤ ε_mat := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    exact (tendsto_iff_norm_sub_tendsto_zero.mp (hG_entry i j)).eventually
      (Iic_mem_nhds (div_pos hδ0 (by positivity)))
  filter_upwards [hev_det, finrank_range_rieszProjection_circle_eventually_eq M₀ hρ0 hρr hball,
    hentries] with M hdetM hdimM hentM
  set RM := LinearMap.range (((symplecticCLM M).toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap
  let vM : ι → RM := fun i ↦ ⟨_, ⟨(b₀ i : n ⊕ n → ℂ), rfl⟩⟩
  have hli_RM : LinearIndependent ℂ vM := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hGc : G M *ᵥ c = 0 := by
      ext i; simp only [mulVec, dotProduct, Pi.zero_apply, G, Matrix.of_apply]
      have hsum_eq : ∑ j : ι, c j • (vM j : n ⊕ n → ℂ) = 0 := by
        simpa [Submodule.coe_sum] using congrArg (Subtype.val : RM → _) hc
      have h0 : kreinHermitian (vM i : n ⊕ n → ℂ) (∑ j : ι, c j • (vM j : n ⊕ n → ℂ)) = 0 := by
        rw [hsum_eq, kreinHermitian_apply, symplecticSesquilinear_apply, mulVec_zero,
          dotProduct_zero, mul_zero]
      rw [kreinHermitian_sum_right] at h0
      exact (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans h0
    have hnull : (G M).nullity = 0 := (Matrix.nullity_eq_zero_iff_det_ne_zero _).mpr hdetM
    rw [Matrix.nullity_def, Submodule.finrank_eq_zero, LinearMap.ker_eq_bot'] at hnull
    exact congrFun (hnull c hGc)
  let bM : Module.Basis ι ℂ RM := Module.Basis.mk hli_RM
    (hli_RM.span_eq_top_of_card_eq_finrank' (by simpa [ι] using hdimM.symm)).ge
  have hbM_mat : kreinMatrixOn bM = G M := by
    ext i j
    simp only [kreinMatrixOn_apply, bM, G, Matrix.of_apply, Module.Basis.mk_apply]; rfl
  rw [kreinPosDim_eq_posInertia bM, kreinPosDim_eq_posInertia b₀]
  set hHM := isHermitian_kreinMatrixOn bM
  have hiff : ∀ k : Fin (Fintype.card ι), 0 < hHM.eigenvalues₀ k ↔ 0 < hH₀.eigenvalues₀ k := by
    intro k
    have hle := hHM.abs_eigenvalues₀_sub_le_of_entry_le hH₀ (ε := ε_mat)
      (fun i j ↦ by rw [hbM_mat]; exact hentM i j) k
    have hlt : |hHM.eigenvalues₀ k - hH₀.eigenvalues₀ k| < δ := lt_of_le_of_lt hle (by
      dsimp [ε_mat]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [show (0 : ℝ) ≤ Fintype.card ι by positivity])
    have hk_gap := hδ_le k; have hk_diff := abs_lt.mp hlt
    constructor <;> intro hpos
    · by_contra hle0; push Not at hle0; rw [abs_of_nonpos hle0] at hk_gap; linarith
    · rw [abs_of_pos hpos] at hk_gap; linarith
  rw [posInertia_eq_card_pos_eigenvalues₀ hHM, posInertia_eq_card_pos_eigenvalues₀ hH₀]
  congr 1; ext k; simp [hiff k]

private lemma sum_firstKindMult_ball_eventually_eq {n : Type*} [Fintype n] [DecidableEq n]
    (M₀ : Matrix.symplecticGroup n ℝ) (μ₀ : ℂ)
    (hμ₀ : μ₀ ∈ (M₀.1.map Complex.ofReal).charpoly.roots) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 3)
    [DecidablePred (· ∈ Metric.ball μ₀ r)]
    (hsep_all : ∀ z ∈ (M₀.1.map Complex.ofReal).charpoly.roots,
      ∀ w ∈ (M₀.1.map Complex.ofReal).charpoly.roots, z ≠ w → 2 * r ≤ ‖z - w‖)
    (hr_lt : ‖μ₀‖ < 1 → r < 1 - ‖μ₀‖) (hr_gt : 1 < ‖μ₀‖ → r < ‖μ₀‖ - 1) :
    ∀ᶠ M in 𝓝 M₀,
      (∑ z ∈ (M.1.map Complex.ofReal).charpoly.roots.toFinset.filter (· ∈ Metric.ball μ₀ r),
        firstKindMult M z) = firstKindMult M₀ μ₀ := by
  classical
  have hsep_half : ∀ z ∈ (symplecticCLM M₀).toLinearMap.charpoly.roots,
      ∀ w ∈ (symplecticCLM M₀).toLinearMap.charpoly.roots, z ≠ w → 2 * (r / 2) ≤ ‖z - w‖ := by
    rw [charpoly_symplecticCLM]
    exact fun z hz w hw hzw ↦ le_trans (by linarith) (hsep_all z hz w hw hzw)
  have hμ₀_clm : μ₀ ∈ (symplecticCLM M₀).toLinearMap.charpoly.roots := by
    rwa [charpoly_symplecticCLM]
  have hcnt_ev := ContinuousLinearMap.eventually_countP_roots_charpoly_mem_ball_of_tendsto
    (continuous_symplecticCLM.tendsto M₀) (half_pos hr0) hsep_half
  have hball_eq_half : ∀ᶠ M in 𝓝 M₀,
      (M.1.map Complex.ofReal).charpoly.roots.toFinset.filter (· ∈ Metric.ball μ₀ r) =
      (M.1.map Complex.ofReal).charpoly.roots.toFinset.filter (· ∈ Metric.ball μ₀ (r / 2)) := by
    filter_upwards [hcnt_ev] with M ⟨_, hall⟩
    ext z; simp only [Finset.mem_filter, Multiset.mem_toFinset, Metric.mem_ball]
    refine ⟨fun ⟨hz, hzr⟩ ↦ ⟨hz, ?_⟩, fun ⟨hz, hzr⟩ ↦ ⟨hz, lt_trans hzr (half_lt_self hr0)⟩⟩
    obtain ⟨w, hw, hzw⟩ := hall z (by rwa [charpoly_symplecticCLM])
    by_cases hwμ : w = μ₀
    · subst hwμ; simpa [dist_eq_norm] using hzw
    · have hge := hsep_all w (by rwa [charpoly_symplecticCLM] at hw) μ₀ hμ₀ hwμ
      have htri : ‖w - μ₀‖ ≤ ‖z - w‖ + ‖z - μ₀‖ := by
        simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub w z μ₀
      rw [dist_eq_norm] at hzr; linarith
  rcases lt_trichotomy ‖μ₀‖ 1 with hlt | heq | hgt
  · filter_upwards [hcnt_ev, hball_eq_half] with M ⟨hcnt, _⟩ hfeq
    rw [hfeq, firstKindMult_of_norm_lt_one M₀ hlt, finrank_symplecticGenEigenspace]
    have hnorm_lt : ∀ z ∈ (M.1.map Complex.ofReal).charpoly.roots.toFinset.filter
        (· ∈ Metric.ball μ₀ (r / 2)), ‖z‖ < 1 := fun z hz ↦ by
      have hdist : ‖z - μ₀‖ < r / 2 := by simpa [dist_eq_norm] using (Finset.mem_filter.mp hz).2
      have := norm_sub_norm_le z μ₀; linarith [hr_lt hlt]
    calc (∑ z ∈ (M.1.map Complex.ofReal).charpoly.roots.toFinset.filter
            (· ∈ Metric.ball μ₀ (r / 2)), firstKindMult M z)
        = ∑ z ∈ (M.1.map Complex.ofReal).charpoly.roots.toFinset.filter
            (· ∈ Metric.ball μ₀ (r / 2)), (M.1.map Complex.ofReal).charpoly.rootMultiplicity z :=
          Finset.sum_congr rfl fun z hz ↦ by
            rw [firstKindMult_of_norm_lt_one M (hnorm_lt z hz), finrank_symplecticGenEigenspace]
      _ = ((M.1.map Complex.ofReal).charpoly.roots.countP (· ∈ Metric.ball μ₀ (r / 2))) :=
          sum_rootMult_filter_eq_countP _ _
      _ = (M₀.1.map Complex.ofReal).charpoly.rootMultiplicity μ₀ := by
          have hc := hcnt μ₀ hμ₀_clm; rwa [charpoly_symplecticCLM, charpoly_symplecticCLM] at hc
  · have hball_iso :
        Metric.ball μ₀ r ∩ ((symplecticCLM M₀).toLinearMap.toPMap ⊤).spectrum = {μ₀} := by
      ext z; simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_singleton_iff,
        ContinuousLinearMap.spectrum_toPMap_top,
        ContinuousLinearMap.mem_spectrum_iff_mem_roots_charpoly, charpoly_symplecticCLM]
      exact ⟨fun ⟨hzr, hz_rt⟩ ↦ by_contra fun hne ↦ by
          have := hsep_all z hz_rt μ₀ hμ₀ hne; rw [dist_eq_norm] at hzr; linarith,
        fun h ↦ by subst h; exact ⟨by simpa using hr0, hμ₀⟩⟩
    have hC₀ : ((symplecticCLM M₀).toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀}
        (TauCeti.Contour.circleCycle μ₀ (3 * r / 4)) :=
      LinearPMap.isSpectralCycle_circleCycle hball_iso (by linarith) (by linarith)
    filter_upwards [kreinPosDim_riesz_eventually_eq M₀ heq (ρ := 3 * r / 4) (by linarith)
        (by linarith) hball_iso,
      ContinuousLinearMap.eventually_isSpectralCycle_of_tendsto
        (continuous_symplecticCLM.tendsto M₀) hC₀, hball_eq_half] with M hkrein hCM hfeq
    rw [firstKindMult_of_norm_eq_one M₀ heq, ← hkrein, range_rieszProjection_eq_biSup M hCM]
    set B := (M.1.map Complex.ofReal).charpoly.roots.toFinset.filter (· ∈ Metric.ball μ₀ r)
    have hfilt_eq : (M.1.map Complex.ofReal).charpoly.roots.toFinset.filter
        (· ∈ spectrum ℂ (symplecticCLM M) ∩
          {z : ℂ | z ∉ TauCeti.Contour.Cycle.trace (TauCeti.Contour.circleCycle μ₀ (3 * r / 4)) ∧
            TauCeti.Contour.Cycle.windingNumber z
              (TauCeti.Contour.circleCycle μ₀ (3 * r / 4)) = 1}) = B := by
      ext z; simp only [B, Finset.mem_filter, Multiset.mem_toFinset]; constructor
      · rintro ⟨hz_rt, _, _, hwind⟩; refine ⟨hz_rt, ?_⟩; by_contra hnot
        have hgt_34 : 3 * r / 4 < dist z μ₀ := by
          have : r ≤ dist z μ₀ := not_lt.mp (Metric.mem_ball.not.mp hnot); linarith
        exact zero_ne_one ((TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist
          (by linarith : (0 : ℝ) ≤ 3 * r / 4) hgt_34).symm.trans hwind)
      · rintro ⟨hz_rt, hzr⟩
        have hzB : z ∈ B := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hz_rt, hzr⟩
        rw [hfeq] at hzB
        have hlt_34 : dist z μ₀ < 3 * r / 4 :=
          lt_trans (Metric.mem_ball.mp (Finset.mem_filter.mp hzB).2) (by linarith)
        refine ⟨hz_rt, by
          rw [ContinuousLinearMap.mem_spectrum_iff_mem_roots_charpoly, charpoly_symplecticCLM]
          exact hz_rt, ?_, TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hlt_34⟩
        rw [TauCeti.Contour.Cycle.trace_circleCycle, abs_of_pos (by linarith), Metric.mem_sphere]
        exact ne_of_lt hlt_34
    rw [hfilt_eq]
    have hB_inv : ∀ z ∈ B, (star z)⁻¹ ∈ B := by
      intro z hz
      have hz' := hz; rw [hfeq] at hz'
      have hzr : ‖z - μ₀‖ < r / 2 := by simpa [dist_eq_norm] using (Finset.mem_filter.mp hz').2
      have hz_rt := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1
      have hz_norm : 5 / 6 < ‖z‖ := by
        have := norm_sub_norm_le μ₀ z; rw [norm_sub_rev, heq] at this; linarith
      have hz0 : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz_norm; linarith
      refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
        (star_inv_mem_roots_symplectic M hz_rt), Metric.mem_ball.mpr ?_⟩
      rw [dist_eq_norm]
      have hμ_inv : μ₀ = (star μ₀)⁻¹ := eq_inv_of_mul_eq_one_right (by
        rw [Complex.star_def, Complex.conj_mul', heq]; norm_num)
      have hμ0 : μ₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at heq; norm_num at heq
      have hsub : (star z)⁻¹ - μ₀ = (star μ₀ - star z) / (star z * star μ₀) := by
        conv_lhs => rw [hμ_inv]
        rw [inv_sub_inv (star_ne_zero.mpr hz0) (star_ne_zero.mpr hμ0)]
      rw [hsub, norm_div, norm_mul, ← star_sub, norm_star, norm_star, norm_star, heq, mul_one,
        norm_sub_rev, div_lt_iff₀ (by linarith)]; nlinarith
    exact sum_firstKindMult_eq_kreinPosDim_biSup M (Finset.filter_subset _ _) hB_inv
  · filter_upwards [hball_eq_half] with M _
    rw [firstKindMult_of_one_lt_norm M₀ hgt]
    refine Finset.sum_eq_zero fun z hz ↦ firstKindMult_of_one_lt_norm M ?_
    have hzr : ‖z - μ₀‖ < r := by simpa [dist_eq_norm] using (Finset.mem_filter.mp hz).2
    have := norm_sub_norm_le μ₀ z; rw [norm_sub_rev] at this; linarith [hr_gt hgt]

private lemma exists_good_root_radius {n : Type*} [Fintype n] [DecidableEq n]
    (M₀ : Matrix.symplecticGroup n ℝ) :
    ∃ r > 0, r < 1 / 3 ∧
      (∀ z ∈ (M₀.1.map Complex.ofReal).charpoly.roots,
        ∀ w ∈ (M₀.1.map Complex.ofReal).charpoly.roots, z ≠ w → 2 * r ≤ ‖z - w‖) ∧
      (∀ z ∈ (M₀.1.map Complex.ofReal).charpoly.roots, ‖z‖ < 1 → r < 1 - ‖z‖) ∧
      (∀ z ∈ (M₀.1.map Complex.ofReal).charpoly.roots, 1 < ‖z‖ → r < ‖z‖ - 1) := by
  classical
  set R := (M₀.1.map Complex.ofReal).charpoly.roots.toFinset
  obtain ⟨r₁, hr₁0, -, hsep⟩ := TauCeti.exists_pos_closedBall_subset_and_lt_dist
    (T := R) (U := fun _ ↦ Set.univ) (fun _ _ ↦ univ_mem)
  obtain ⟨r₂, hr₂0, hr₂_le⟩ : ∃ r₂ > 0, ∀ z ∈ R, r₂ ≤ if ‖z‖ = 1 then 1 else |‖z‖ - 1| := by
    by_cases hR : R.Nonempty
    · obtain ⟨z₀, hz₀, hmin⟩ := Finset.exists_min_image R (fun z ↦ if ‖z‖ = 1 then 1 else |‖z‖ - 1|)
        hR
      refine ⟨_, ?_, fun z hz ↦ hmin z hz⟩
      by_cases h1 : ‖z₀‖ = 1
      · simp [h1]
      · simp [h1, sub_ne_zero.mpr h1]
    · exact ⟨1, zero_lt_one, fun z hz ↦ False.elim (hR ⟨z, hz⟩)⟩
  let r := min (min r₁ (1 / 4)) (r₂ / 2)
  have hr0 : 0 < r := lt_min (lt_min hr₁0 (by norm_num)) (half_pos hr₂0)
  have hr_r₁ : r ≤ r₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr_r₂ : r < r₂ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂0)
  refine ⟨r, hr0, lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by norm_num),
    fun z hz w hw hzw ↦ by
      have hs := hsep z (Multiset.mem_toFinset.mpr hz) w (Multiset.mem_toFinset.mpr hw) hzw
      rw [dist_eq_norm] at hs; linarith,
    fun z hz hlt ↦ ?_, fun z hz hgt ↦ ?_⟩
  · have h := hr₂_le z (Multiset.mem_toFinset.mpr hz)
    rw [ite_eq_right (ne_of_lt hlt), abs_of_neg (sub_neg.mpr hlt)] at h; linarith
  · have h := hr₂_le z (Multiset.mem_toFinset.mpr hz)
    rw [ite_eq_right (ne_of_gt hgt), abs_of_pos (sub_pos.mpr hgt)] at h; linarith

private lemma eventually_roots_ball_partition {n : Type*} [Fintype n] [DecidableEq n]
    (M₀ : Matrix.symplecticGroup n ℝ) {r : ℝ} (hr0 : 0 < r)
    [∀ μ₀ : ℂ, DecidablePred (· ∈ Metric.ball μ₀ r)]
    (hsep : ∀ z ∈ (M₀.1.map Complex.ofReal).charpoly.roots,
      ∀ w ∈ (M₀.1.map Complex.ofReal).charpoly.roots, z ≠ w → 2 * r ≤ ‖z - w‖) :
    ∀ᶠ M in 𝓝 M₀,
      let R := (M.1.map Complex.ofReal).charpoly.roots.toFinset
      R = ((M₀.1.map Complex.ofReal).charpoly.roots.toFinset).biUnion
            (fun μ₀ ↦ R.filter (· ∈ Metric.ball μ₀ r)) ∧
      ((M₀.1.map Complex.ofReal).charpoly.roots.toFinset : Set ℂ).PairwiseDisjoint
            (fun μ₀ ↦ R.filter (· ∈ Metric.ball μ₀ r)) := by
  have hsep_clm : ∀ z ∈ (symplecticCLM M₀).toLinearMap.charpoly.roots,
      ∀ w ∈ (symplecticCLM M₀).toLinearMap.charpoly.roots, z ≠ w → 2 * r ≤ ‖z - w‖ := by
    rw [charpoly_symplecticCLM]; exact hsep
  filter_upwards [ContinuousLinearMap.eventually_countP_roots_charpoly_mem_ball_of_tendsto
      (continuous_symplecticCLM.tendsto M₀) hr0 hsep_clm] with M ⟨_, hall⟩
  refine ⟨?_, fun μ₁ hμ₁ μ₂ hμ₂ hne ↦ Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_⟩
  · ext z; simp only [Finset.mem_biUnion, Finset.mem_filter, Multiset.mem_toFinset, Metric.mem_ball]
    refine ⟨fun hz ↦ ?_, fun ⟨_, _, hz, _⟩ ↦ hz⟩
    obtain ⟨w, hw, hzw⟩ := hall z (by rwa [charpoly_symplecticCLM])
    exact ⟨w, by rwa [charpoly_symplecticCLM] at hw, hz, by simpa [dist_eq_norm] using hzw⟩
  · have h1 : ‖z - μ₁‖ < r := by simpa [dist_eq_norm] using (Finset.mem_filter.mp hz₁).2
    have h2 : ‖z - μ₂‖ < r := by simpa [dist_eq_norm] using (Finset.mem_filter.mp hz₂).2
    have hge := hsep μ₁ (Multiset.mem_toFinset.mp hμ₁) μ₂ (Multiset.mem_toFinset.mp hμ₂) hne
    have htri : ‖μ₁ - μ₂‖ ≤ ‖z - μ₁‖ + ‖z - μ₂‖ := by
      simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub μ₁ z μ₂
    linarith

/-- **Continuity of the Salamon–Zehnder map `ρ : Sp(2n, ℝ) → S¹`**. -/
theorem continuous_salamonZehnderRho {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (salamonZehnderRho (n := n)) := by
  classical
  rw [continuous_iff_continuousAt]; intro M₀
  obtain ⟨r, hr0, hr1, hsep, hr_lt, hr_gt⟩ := exists_good_root_radius M₀
  set R₀ := (M₀.1.map Complex.ofReal).charpoly.roots.toFinset
  have hprod_ball_tend : ∀ μ₀ ∈ R₀, Tendsto
      (fun M ↦ ∏ z ∈ (M.1.map Complex.ofReal).charpoly.roots.toFinset.filter (· ∈ Metric.ball μ₀ r),
        (complexNormalizeToCircle z) ^ firstKindMult M z)
      (𝓝 M₀) (𝓝 ((complexNormalizeToCircle μ₀) ^ firstKindMult M₀ μ₀)) := by
    intro μ₀ hμ₀
    have hμ₀_rt := Multiset.mem_toFinset.mp hμ₀
    have hμ0 : μ₀ ≠ 0 := fun h ↦ zero_notMem_roots_symplectic M₀ (h ▸ hμ₀_rt)
    have hnorm_cont : ContinuousAt (fun z ↦ (complexNormalizeToCircle z : ℂ)) μ₀ :=
      (continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hμ0))).congr
          (Filter.eventually_of_mem (isOpen_ne.mem_nhds hμ0) fun z hz ↦
            (coe_complexNormalizeToCircle_of_ne_zero hz).symm)
    rw [Metric.tendsto_nhds]; intro ε hε
    let m₀ := firstKindMult M₀ μ₀; let η := ε / (m₀ + 1 : ℝ)
    obtain ⟨δ, hδ0, hδ_cont⟩ := Metric.continuousAt_iff.mp hnorm_cont η (div_pos hε (by positivity))
    let r' := min r δ
    have hsep' : ∀ z ∈ (symplecticCLM M₀).toLinearMap.charpoly.roots,
        ∀ w ∈ (symplecticCLM M₀).toLinearMap.charpoly.roots, z ≠ w → 2 * r' ≤ ‖z - w‖ := by
      rw [charpoly_symplecticCLM]
      exact fun z hz w hw hzw ↦ le_trans (by linarith [min_le_left r δ]) (hsep z hz w hw hzw)
    filter_upwards [sum_firstKindMult_ball_eventually_eq M₀ μ₀ hμ₀_rt hr0 hr1 hsep
        (hr_lt μ₀ hμ₀_rt) (hr_gt μ₀ hμ₀_rt),
      ContinuousLinearMap.eventually_countP_roots_charpoly_mem_ball_of_tendsto
        (continuous_symplecticCLM.tendsto M₀) (lt_min hr0 hδ0) hsep'] with M hsum ⟨_, hall⟩
    set B := (M.1.map Complex.ofReal).charpoly.roots.toFinset.filter (· ∈ Metric.ball μ₀ r)
    have hclose : ∀ z ∈ B, ‖(complexNormalizeToCircle z : ℂ) - (complexNormalizeToCircle μ₀ : ℂ)‖ <
        η := fun z hz ↦ by
      obtain ⟨w, hw, hzw⟩ := hall z (by
        rw [charpoly_symplecticCLM]; exact Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1)
      have hw_eq : w = μ₀ := by
        by_contra hne
        have hge := hsep w (by rwa [charpoly_symplecticCLM] at hw) μ₀ hμ₀_rt hne
        have hzr : ‖z - μ₀‖ < r := by simpa [dist_eq_norm] using (Finset.mem_filter.mp hz).2
        have htri : ‖w - μ₀‖ ≤ ‖z - w‖ + ‖z - μ₀‖ := by
          simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub w z μ₀
        linarith [min_le_left r δ]
      subst hw_eq
      rw [← dist_eq_norm]
      exact hδ_cont (lt_of_lt_of_le (by simpa [dist_eq_norm] using hzw) (min_le_right r δ))
    have hdist_prod : ∀ (S : Finset ℂ) (f : ℂ → ℂ) (a : ℂ) (k : ℂ → ℕ),
        ‖a‖ = 1 → (∀ x ∈ S, ‖f x‖ = 1) → (∀ x ∈ S, ‖f x - a‖ ≤ η) →
        ‖(∏ x ∈ S, f x ^ k x) - (∏ x ∈ S, a ^ k x)‖ ≤ (∑ x ∈ S, k x : ℝ) * η := by
      intro S f a k ha hf hfa; induction S using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
        have hpow_le : ∀ m : ℕ, ‖f x ^ m - a ^ m‖ ≤ (m : ℝ) * η := fun m ↦ by
          induction m with
          | zero => simp
          | succ m ihm =>
            calc ‖f x ^ (m + 1) - a ^ (m + 1)‖
                = ‖(f x - a) * f x ^ m + a * (f x ^ m - a ^ m)‖ := by congr 1; ring
              _ ≤ ‖f x - a‖ * ‖f x‖ ^ m + ‖a‖ * ‖f x ^ m - a ^ m‖ :=
                  (norm_add_le _ _).trans (by rw [norm_mul, norm_mul, norm_pow])
              _ ≤ η * 1 ^ m + 1 * ((m : ℝ) * η) := by
                  rw [hf x (Finset.mem_insert_self x s), ha]; gcongr
                  exact hfa x (Finset.mem_insert_self x s)
              _ = ((m + 1 : ℕ) : ℝ) * η := by push_cast; ring
        have hP_norm : ‖∏ y ∈ s, f y ^ k y‖ = 1 := by
          rw [norm_prod]; exact Finset.prod_eq_one fun y hy ↦ by
            rw [norm_pow, hf y (Finset.mem_insert_of_mem hy), one_pow]
        calc ‖f x ^ k x * ∏ y ∈ s, f y ^ k y - a ^ k x * ∏ y ∈ s, a ^ k y‖
            = ‖(f x ^ k x - a ^ k x) * (∏ y ∈ s, f y ^ k y) +
                a ^ k x * ((∏ y ∈ s, f y ^ k y) - (∏ y ∈ s, a ^ k y))‖ := by congr 1; ring
          _ ≤ ‖f x ^ k x - a ^ k x‖ * ‖∏ y ∈ s, f y ^ k y‖ +
                ‖a ^ k x‖ * ‖(∏ y ∈ s, f y ^ k y) - (∏ y ∈ s, a ^ k y)‖ :=
              (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
          _ ≤ ((k x : ℝ) * η) * 1 + 1 * ((∑ y ∈ s, k y : ℝ) * η) := by
              rw [hP_norm, norm_pow, ha, one_pow]; gcongr
              · exact hpow_le (k x)
              · exact ih (fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))
                  (fun y hy ↦ hfa y (Finset.mem_insert_of_mem hy))
          _ = ((k x : ℝ) + ∑ y ∈ s, (k y : ℝ)) * η := by ring
    change dist ((∏ z ∈ B, complexNormalizeToCircle z ^ firstKindMult M z : Circle) : ℂ)
      (complexNormalizeToCircle μ₀ ^ firstKindMult M₀ μ₀ : ℂ) < ε
    rw [Complex.dist_eq]
    have hprod_coe : ((∏ z ∈ B, complexNormalizeToCircle z ^ firstKindMult M z : Circle) : ℂ) =
        ∏ z ∈ B, (complexNormalizeToCircle z : ℂ) ^ firstKindMult M z := by
      have h1 : ∀ S : Finset ℂ,
          ((∏ z ∈ S, complexNormalizeToCircle z ^ firstKindMult M z : Circle) : ℂ) =
          ∏ z ∈ S, (complexNormalizeToCircle z : ℂ) ^ firstKindMult M z := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert z s hz ih => simp [hz, ih]
      exact h1 B
    have hpow_coe : ((complexNormalizeToCircle μ₀ ^ firstKindMult M₀ μ₀ : Circle) : ℂ) =
        (complexNormalizeToCircle μ₀ : ℂ) ^ firstKindMult M₀ μ₀ := rfl
    have hpow_sum : (complexNormalizeToCircle μ₀ : ℂ) ^ firstKindMult M₀ μ₀ =
        ∏ z ∈ B, (complexNormalizeToCircle μ₀ : ℂ) ^ firstKindMult M z := by
      rw [Finset.prod_pow_eq_pow_sum, hsum]
    change ‖((∏ z ∈ B, complexNormalizeToCircle z ^ firstKindMult M z : Circle) : ℂ) -
        ((complexNormalizeToCircle μ₀ ^ firstKindMult M₀ μ₀ : Circle) : ℂ)‖ < ε
    rw [hprod_coe, hpow_coe, hpow_sum]
    have hle := hdist_prod B (fun z ↦ (complexNormalizeToCircle z : ℂ))
      (complexNormalizeToCircle μ₀ : ℂ) (firstKindMult M) (Circle.norm_coe _)
      (fun _ _ ↦ Circle.norm_coe _) (fun z hz ↦ (hclose z hz).le)
    rw [← Nat.cast_sum, hsum] at hle
    exact lt_of_le_of_lt hle (by
      dsimp [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [show (0 : ℝ) ≤ m₀ by positivity])
  refine ((salamonZehnderRho_eq_prod_roots M₀ ▸ tendsto_finsetProd R₀ hprod_ball_tend)).congr' ?_
  filter_upwards [eventually_roots_ball_partition M₀ hr0 hsep] with M ⟨hpart, hdisj⟩
  rw [salamonZehnderRho_eq_prod_roots M]
  conv_rhs => rw [hpart, Finset.prod_biUnion hdisj]

/-- The locus `Sp_lam(2n, ℝ) ⊆ Sp(2n, ℝ)` of symplectic matrices having `lam` as an eigenvalue. -/
def symplecticEigenLocus (n : Type*) [Fintype n] [DecidableEq n] (lam : ℂ) :
    Set (Matrix.symplecticGroup n ℝ) :=
  {M | lam ∈ (M.1.map Complex.ofReal).charpoly.roots}

/-- The `±1`-free symplectic locus `X = Sp(2n, ℝ) \ (Sp_1 ∪ Sp_{-1})`. -/
def symplecticNoPlusMinusOne (n : Type*) [Fintype n] [DecidableEq n] :
    Set (Matrix.symplecticGroup n ℝ) :=
  (symplecticEigenLocus n 1 ∪ symplecticEigenLocus n (-1))ᶜ

/-- Single-valued angle lift of `ρ²` on the `±1`-free locus `X`: sum of `2 * m_μ * arg(μ / ‖μ‖)`
over non-real eigenvalues `μ` (real eigenvalues contribute `0` because `(±1)² = 1`). -/
def rhoSqLiftOnX {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) : ℝ :=
  ∑ μ ∈ (M.1.map Complex.ofReal).charpoly.roots.toFinset,
    if μ.im = 0 then 0 else (firstKindMult M μ : ℝ) * (2 * Complex.arg (μ / ‖μ‖))

private lemma circle_exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Circle.exp (∑ i ∈ s, f i) = ∏ i ∈ s, Circle.exp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Circle.exp_add, ih]

/-- Exponential identity `Circle.exp (rhoSqLiftOnX M) = (salamonZehnderRho M)²`. -/
theorem exp_rhoSqLiftOnX {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) :
    Circle.exp (rhoSqLiftOnX M) = salamonZehnderRho M ^ 2 := by
  classical
  rw [rhoSqLiftOnX, salamonZehnderRho_eq_prod_roots, ← Finset.prod_pow, circle_exp_sum]
  refine Finset.prod_congr rfl fun μ hμ ↦ ?_
  have hμ0 : μ ≠ 0 := fun h ↦ zero_notMem_roots_symplectic M (h ▸ Multiset.mem_toFinset.mp hμ)
  split_ifs with him
  · rw [Circle.exp_zero, ← pow_mul, mul_comm, pow_mul]
    have hsq1 : complexNormalizeToCircle μ ^ 2 = 1 := by
      apply Subtype.ext; rw [Circle.coe_pow, coe_complexNormalizeToCircle_of_ne_zero hμ0,
        Circle.coe_one]
      have hμ_re : μ = (μ.re : ℂ) := Complex.ext rfl (by simpa using him)
      have hre0 : μ.re ≠ 0 := fun h ↦ hμ0 (by rw [hμ_re, h, Complex.ofReal_zero])
      rw [hμ_re, Complex.norm_real, Real.norm_eq_abs, div_pow, ← Complex.ofReal_pow,
        ← Complex.ofReal_pow, sq_abs, div_self (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hre0))]
    rw [hsq1, one_pow]
  · rw [show (firstKindMult M μ : ℝ) * (2 * Complex.arg (μ / ‖μ‖)) =
        ((firstKindMult M μ * 2 : ℕ) : ℝ) * Complex.arg (μ / ‖μ‖) by push_cast; ring,
      Circle.exp_natCast_mul, ← pow_mul]
    congr 1; rw [← coe_complexNormalizeToCircle_of_ne_zero hμ0, Circle.exp_arg]

/-- Continuity of `rhoSqLiftOnX` on `symplecticNoPlusMinusOne n`. -/
theorem continuousOn_rhoSqLiftOnX {n : Type*} [Fintype n] [DecidableEq n] :
    ContinuousOn (rhoSqLiftOnX (n := n)) (symplecticNoPlusMinusOne n) := by
  classical
  intro M₀ hM₀
  have h1_not : (1 : ℂ) ∉ (M₀.1.map Complex.ofReal).charpoly.roots := fun h ↦ hM₀ (Or.inl h)
  have hm1_not : (-1 : ℂ) ∉ (M₀.1.map Complex.ofReal).charpoly.roots := fun h ↦ hM₀ (Or.inr h)
  obtain ⟨r₀, hr₀0, hr₀1, hsep₀, hr₀_lt, hr₀_gt⟩ := exists_good_root_radius M₀
  set R₀ := (M₀.1.map Complex.ofReal).charpoly.roots.toFinset
  obtain ⟨r_im, hr_im0, hr_im_le⟩ : ∃ r_im > 0, ∀ μ ∈ R₀, μ.im ≠ 0 → r_im ≤ |μ.im| := by
    by_cases hR : R₀.Nonempty
    · obtain ⟨μ₁, hμ₁, hmin⟩ := Finset.exists_min_image R₀
        (fun μ ↦ if μ.im = 0 then 1 else |μ.im|) hR
      refine ⟨_, ?_, fun μ hμ him ↦ by simpa [him] using hmin μ hμ⟩
      by_cases h : μ₁.im = 0
      · simp [h]
      · simp [h]
    · exact ⟨1, zero_lt_one, fun μ hμ _ ↦ False.elim (hR ⟨μ, hμ⟩)⟩
  let r := min r₀ (r_im / 2)
  have hr0 : 0 < r := lt_min hr₀0 (half_pos hr_im0)
  have hr_le : r ≤ r₀ := min_le_left _ _
  have hsep : ∀ z ∈ (M₀.1.map Complex.ofReal).charpoly.roots,
      ∀ w ∈ (M₀.1.map Complex.ofReal).charpoly.roots, z ≠ w → 2 * r ≤ ‖z - w‖ :=
    fun z hz w hw hzw ↦ le_trans (by linarith) (hsep₀ z hz w hw hzw)
  have hball_tend : ∀ μ₀ ∈ R₀, Tendsto
      (fun M ↦ ∑ z ∈ (M.1.map Complex.ofReal).charpoly.roots.toFinset.filter (· ∈ Metric.ball μ₀ r),
        if z.im = 0 then 0 else (firstKindMult M z : ℝ) * (2 * Complex.arg (z / ‖z‖)))
      (𝓝 M₀)
      (𝓝 (if μ₀.im = 0 then 0 else (firstKindMult M₀ μ₀ : ℝ) * (2 * Complex.arg (μ₀ / ‖μ₀‖)))) := by
    intro μ₀ hμ₀
    have hμ₀_rt := Multiset.mem_toFinset.mp hμ₀
    have hμ0 : μ₀ ≠ 0 := fun h ↦ zero_notMem_roots_symplectic M₀ (h ▸ hμ₀_rt)
    by_cases him₀ : μ₀.im = 0
    · rw [ite_eq_left him₀]
      have hnorm_ne1 : ‖μ₀‖ ≠ 1 := fun h1 ↦ by
        have hre_abs : |μ₀.re| = 1 := by
          have : μ₀ = (μ₀.re : ℂ) := Complex.ext rfl (by simpa using him₀)
          rw [this, Complex.norm_real, Real.norm_eq_abs] at h1; exact h1
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hre_abs with h | h
        · exact h1_not (by
            rwa [show μ₀ = 1 from Complex.ext (by simpa using h) (by simpa using him₀)] at hμ₀_rt)
        · exact hm1_not (by
            rwa [show μ₀ = -1 from Complex.ext (by simpa using h) (by simpa using him₀)] at hμ₀_rt)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_roots_ball_partition M₀ hr0 hsep] with M _
      symm; set B := (M.1.map Complex.ofReal).charpoly.roots.toFinset.filter (· ∈ Metric.ball μ₀ r)
      have hB_star : ∀ z ∈ B, star z ∈ B := fun z hz ↦ by
        refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
          (star_mem_roots_symplectic M (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1)),
          Metric.mem_ball.mpr ?_⟩
        have hμ_star : star μ₀ = μ₀ := Complex.ext (by simp) (by simp [him₀])
        rw [dist_eq_norm, ← hμ_star, ← star_sub, norm_star]
        simpa [dist_eq_norm] using (Finset.mem_filter.mp hz).2
      have hmult_star : ∀ z ∈ B, firstKindMult M (star z) = firstKindMult M z := fun z hz ↦ by
        have hzr : ‖z - μ₀‖ < r := by simpa [dist_eq_norm] using (Finset.mem_filter.mp hz).2
        rcases lt_or_gt_of_ne hnorm_ne1 with hlt | hgt
        · have hzlt : ‖z‖ < 1 := by have := norm_sub_norm_le z μ₀; linarith [hr₀_lt μ₀ hμ₀_rt hlt]
          rw [firstKindMult_of_norm_lt_one M (by rwa [norm_star]),
            firstKindMult_of_norm_lt_one M hzlt, finrank_symplecticGenEigenspace,
            finrank_symplecticGenEigenspace,
            show M.1.map Complex.ofReal = M.1.map Complex.ofRealHom from rfl,
            M.1.charpoly_map Complex.ofRealHom]
          have hconj : Polynomial.map (starRingEnd ℂ) (Polynomial.map Complex.ofRealHom
              M.1.charpoly) = Polynomial.map Complex.ofRealHom M.1.charpoly := by
            rw [Polynomial.map_map]; congr 1; ext x; simp
          conv_lhs => rw [← hconj]
          exact (Polynomial.eq_rootMultiplicity_map (starRingEnd ℂ).injective z).symm
        · have hzgt : 1 < ‖z‖ := by
            have := norm_sub_norm_le μ₀ z; rw [norm_sub_rev] at this
            linarith [hr₀_gt μ₀ hμ₀_rt hgt]
          rw [firstKindMult_of_one_lt_norm M (by rwa [norm_star]),
            firstKindMult_of_one_lt_norm M hzgt]
      set f : ℂ → ℝ := fun z ↦
        if z.im = 0 then 0 else (firstKindMult M z : ℝ) * (2 * Complex.arg (z / ‖z‖))
      have hneg_star : ∀ z ∈ B, f (star z) = -f z := fun z hz ↦ by
        dsimp only [f]; by_cases hzim : z.im = 0
        · simp [hzim]
        · have hne_im : (star z).im ≠ 0 := by simpa using hzim
          rw [ite_eq_right hne_im, ite_eq_right hzim, hmult_star z hz, norm_star]
          have harg_star : Complex.arg (star z / (‖z‖ : ℂ)) = -Complex.arg (z / (‖z‖ : ℂ)) := by
            rw [show star z / (‖z‖ : ℂ) = star (z / (‖z‖ : ℂ)) by simp, Complex.star_def,
              Complex.arg_conj, ite_eq_right fun hpi ↦ hzim ?_]
            have hne_pi := Complex.arg_eq_pi_iff.mp hpi
            have hzn : 0 < ‖z‖ := norm_pos_iff.mpr fun h0 ↦ hzim (by simp [h0])
            have him_div : (z / (‖z‖ : ℂ)).im = z.im / ‖z‖ := by simp [Complex.div_ofReal_im]
            rw [him_div, div_eq_zero_iff] at hne_pi; exact hne_pi.2.resolve_right hzn.ne'
          rw [harg_star]; ring
      have h2 : ∑ z ∈ B, f z = -(∑ z ∈ B, f z) := calc
        ∑ z ∈ B, f z = ∑ z ∈ B, f (star z) :=
          (Finset.sum_bij (fun z _ ↦ star z) hB_star (fun _ _ _ _ h ↦ star_injective h)
            (fun z hz ↦ ⟨star z, hB_star z hz, star_star z⟩) (fun _ _ ↦ rfl)).symm
        _ = ∑ z ∈ B, -f z := Finset.sum_congr rfl hneg_star
        _ = -(∑ z ∈ B, f z) := Finset.sum_neg_distrib f
      linarith
    · rw [ite_eq_right him₀]
      have harg_cont : ContinuousAt (fun z : ℂ ↦ 2 * Complex.arg (z / ‖z‖)) μ₀ := by
        have hslit : μ₀ / (‖μ₀‖ : ℂ) ∈ Complex.slitPlane := Or.inr (by
          simp [Complex.div_ofReal_im, him₀, norm_ne_zero_iff.mpr hμ0])
        have hdiv : ContinuousAt (fun z : ℂ ↦ z / (‖z‖ : ℂ)) μ₀ :=
          continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
            (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hμ0))
        exact continuousAt_const.mul (ContinuousAt.comp (f := fun z : ℂ ↦ z / ‖z‖)
          (Complex.continuousAt_arg hslit) hdiv)
      rw [Metric.tendsto_nhds]; intro ε hε
      let m₀ := firstKindMult M₀ μ₀; let η := ε / (m₀ + 1 : ℝ)
      obtain ⟨δ, hδ0, hδ_cont⟩ := Metric.continuousAt_iff.mp harg_cont η
        (div_pos hε (by positivity))
      let r' := min r δ
      have hsep' : ∀ z ∈ (symplecticCLM M₀).toLinearMap.charpoly.roots,
          ∀ w ∈ (symplecticCLM M₀).toLinearMap.charpoly.roots, z ≠ w → 2 * r' ≤ ‖z - w‖ := by
        rw [charpoly_symplecticCLM]
        exact fun z hz w hw hzw ↦ le_trans (by linarith [min_le_left r δ]) (hsep z hz w hw hzw)
      filter_upwards [sum_firstKindMult_ball_eventually_eq M₀ μ₀ hμ₀_rt hr0
          (lt_of_le_of_lt hr_le hr₀1) hsep (fun h ↦ lt_of_le_of_lt hr_le (hr₀_lt μ₀ hμ₀_rt h))
          (fun h ↦ lt_of_le_of_lt hr_le (hr₀_gt μ₀ hμ₀_rt h)),
        ContinuousLinearMap.eventually_countP_roots_charpoly_mem_ball_of_tendsto
          (continuous_symplecticCLM.tendsto M₀) (lt_min hr0 hδ0) hsep'] with M hsum ⟨_, hall⟩
      set B := (M.1.map Complex.ofReal).charpoly.roots.toFinset.filter (· ∈ Metric.ball μ₀ r)
      have hclose : ∀ z ∈ B, z.im ≠ 0 ∧
          |2 * Complex.arg (z / ‖z‖) - 2 * Complex.arg (μ₀ / ‖μ₀‖)| < η := fun z hz ↦ by
        obtain ⟨w, hw, hzw⟩ := hall z (by
          rw [charpoly_symplecticCLM]; exact Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1)
        have hw_eq : w = μ₀ := by
          by_contra hne
          have hge := hsep w (by rwa [charpoly_symplecticCLM] at hw) μ₀ hμ₀_rt hne
          have hzr : ‖z - μ₀‖ < r := by simpa [dist_eq_norm] using (Finset.mem_filter.mp hz).2
          have htri : ‖w - μ₀‖ ≤ ‖z - w‖ + ‖z - μ₀‖ := by
            simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub w z μ₀
          linarith [min_le_left r δ]
        subst hw_eq
        refine ⟨fun hzim ↦ ?_, ?_⟩
        · have hlt_r : ‖z - w‖ < r := lt_of_lt_of_le hzw (min_le_left r δ)
          have him_le : |w.im| ≤ ‖z - w‖ := by
            have := Complex.abs_im_le_norm (z - w); simpa [hzim] using this
          have := hr_im_le w hμ₀ him₀; linarith [min_le_right r₀ (r_im / 2)]
        · simpa [Real.dist_eq] using
            hδ_cont (lt_of_lt_of_le (by simpa [dist_eq_norm] using hzw) (min_le_right r δ))
      have hlhs : (∑ z ∈ B, if z.im = 0 then 0 else
            (firstKindMult M z : ℝ) * (2 * Complex.arg (z / ‖z‖))) -
            (m₀ : ℝ) * (2 * Complex.arg (μ₀ / ‖μ₀‖)) =
          ∑ z ∈ B, (firstKindMult M z : ℝ) *
            (2 * Complex.arg (z / ‖z‖) - 2 * Complex.arg (μ₀ / ‖μ₀‖)) := by
        rw [show (m₀ : ℝ) * (2 * Complex.arg (μ₀ / ‖μ₀‖)) =
            ∑ z ∈ B, (firstKindMult M z : ℝ) * (2 * Complex.arg (μ₀ / ‖μ₀‖)) by
          rw [← Finset.sum_mul, ← Nat.cast_sum, hsum], ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun z hz ↦ by rw [ite_eq_right (hclose z hz).1]; ring
      rw [Real.dist_eq, hlhs]
      calc |∑ z ∈ B, (firstKindMult M z : ℝ) *
              (2 * Complex.arg (z / ‖z‖) - 2 * Complex.arg (μ₀ / ‖μ₀‖))|
          ≤ ∑ z ∈ B, |(firstKindMult M z : ℝ) *
              (2 * Complex.arg (z / ‖z‖) - 2 * Complex.arg (μ₀ / ‖μ₀‖))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ z ∈ B, (firstKindMult M z : ℝ) * η := Finset.sum_le_sum fun z hz ↦ by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_left (hclose z hz).2.le (Nat.cast_nonneg _)
        _ = (m₀ : ℝ) * η := by rw [← Finset.sum_mul, ← Nat.cast_sum, hsum]
        _ < ε := by
            dsimp [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith [show (0 : ℝ) ≤ m₀ by positivity]
  refine ((tendsto_finsetSum R₀ hball_tend).congr' ?_).mono_left nhdsWithin_le_nhds
  filter_upwards [eventually_roots_ball_partition M₀ hr0 hsep] with M ⟨hpart, hdisj⟩
  rw [rhoSqLiftOnX]
  conv_rhs => rw [hpart, Finset.sum_biUnion hdisj]

/-- **Endpoint dependence of `∫ (ρ²)` in `X`**: any two continuous paths in
`symplecticNoPlusMinusOne n` with the same endpoints have equal pullback integrals of `ρ²`. -/
theorem circlePullbackIntegral_rho_sq_eq_of_path_in_X {n : Type*} [Fintype n] [DecidableEq n]
    {a b : ℝ} (hab : a ≤ b) {P Q : ℝ → Matrix.symplecticGroup n ℝ}
    (hP : ContinuousOn P (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (hPX : ∀ t ∈ Icc a b, P t ∈ symplecticNoPlusMinusOne n)
    (hQX : ∀ t ∈ Icc a b, Q t ∈ symplecticNoPlusMinusOne n)
    (ha : P a = Q a) (hb : P b = Q b) :
    circlePullbackIntegral a b (fun t ↦ salamonZehnderRho (P t) ^ 2) =
      circlePullbackIntegral a b (fun t ↦ salamonZehnderRho (Q t) ^ 2) := by
  rw [circlePullbackIntegral_eq_lift_sub hab (continuousOn_rhoSqLiftOnX.comp hP hPX)
      (fun t _ ↦ exp_rhoSqLiftOnX (P t)),
    circlePullbackIntegral_eq_lift_sub hab (continuousOn_rhoSqLiftOnX.comp hQ hQX)
      (fun t _ ↦ exp_rhoSqLiftOnX (Q t))]
  simp only [Function.comp_apply, ha, hb]

/-- **Vanishing of `Circle.degree` of `ρ² ∘ γ` for loops in `X`**. -/
theorem degree_rho_sq_eq_zero_of_loop_in_X {n : Type*} [Fintype n] [DecidableEq n]
    {M₀ : Matrix.symplecticGroup n ℝ} (γ : Path M₀ M₀)
    (hγX : ∀ t : I, γ t ∈ symplecticNoPlusMinusOne n) :
    Circle.degree (γ.map ((continuous_pow 2).comp continuous_salamonZehnderRho)) = 0 := by
  refine Circle.degree_eq_of_sub_eq _ (θ := fun t ↦ rhoSqLiftOnX (γ t))
    (continuousOn_rhoSqLiftOnX.comp_continuous γ.continuous hγX)
    (fun t ↦ exp_rhoSqLiftOnX (γ t)) (n := 0) ?_
  simp [γ.source, γ.target]

/-- **Vanishing of `Circle.degree` of `ρ ∘ γ` for loops in `X`** (Section 6). -/
theorem degree_rho_eq_zero_of_loop_in_X {n : Type*} [Fintype n] [DecidableEq n]
    {M₀ : Matrix.symplecticGroup n ℝ} (γ : Path M₀ M₀)
    (hγX : ∀ t : I, γ t ∈ symplecticNoPlusMinusOne n) :
    Circle.degree (γ.map continuous_salamonZehnderRho) = 0 := by
  have h2 := degree_rho_sq_eq_zero_of_loop_in_X γ hγX
  have heq : Circle.degree (γ.map ((continuous_pow 2).comp continuous_salamonZehnderRho)) =
      2 * Circle.degree (γ.map continuous_salamonZehnderRho) := by
    simpa using (Circle.degree_map_pow (γ.map continuous_salamonZehnderRho) 2)
  omega

/-- **Erratum witness (Section 6)**: the connected component of `diag(2, 2⁻¹)` in
`symplecticNoPlusMinusOne (Fin 1)` is not simply connected (exhibiting a non-contractible loop
`t ↦ R(π t) diag(2, 2⁻¹) R(-π t)` detected by a degree-`1` circle map on the hyperbolic component
`{M ∈ X | 2 < trace(M)}`). -/
theorem not_simplyConnected_component_symplecticNoPlusMinusOne_fin_one :
    ∃ (M₀ : Matrix.symplecticGroup (Fin 1) ℝ) (γ : Path M₀ M₀),
      (∀ t : I, γ t ∈ symplecticNoPlusMinusOne (Fin 1)) ∧
      ¬∃ H : Path.Homotopy γ (Path.refl M₀),
        ∀ p : I × I, H p ∈ symplecticNoPlusMinusOne (Fin 1) := by
  let M₀_mat : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 ((2 : ℝ)⁻¹ • 1)
  have hM₀_sp : M₀_mat ∈ Matrix.symplecticGroup (Fin 1) ℝ := by
    rw [mem_symplecticGroup_iff_symplecticJ]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [M₀_mat, symplecticJ_eq_neg_J, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type]
  let M₀ : Matrix.symplecticGroup (Fin 1) ℝ := ⟨M₀_mat, hM₀_sp⟩
  let rotU : ℝ → Matrix.unitaryGroup (Fin 1) ℂ := fun θ ↦
    ⟨Matrix.diagonal (fun _ ↦ (Circle.exp θ : ℂ)), by
      rw [Matrix.mem_unitaryGroup_iff']; ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, Complex.conj_mul']⟩
  have hrot_cont : Continuous fun θ : ℝ ↦ unitaryInclusion (rotU θ) :=
    continuous_unitaryInclusion.comp (Continuous.subtype_mk
      (continuous_pi fun _ ↦ continuous_pi fun _ ↦ by
        simp only [Matrix.diagonal_apply]; split_ifs
        · exact continuous_subtype_val.comp Circle.isCoveringMap_exp.continuous
        · exact continuous_const) _)
  let γ_fun : I → Matrix.symplecticGroup (Fin 1) ℝ := fun t ↦
    unitaryInclusion (rotU (Real.pi * t)) * M₀ * unitaryInclusion (rotU (-(Real.pi * t)))
  have hrot_pi : unitaryInclusion (rotU (Real.pi * (1 : I))) =
      ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩ := by
    apply Subtype.ext; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [rotU, Matrix.realify_apply_inl_inl, Matrix.realify_apply_inl_inr,
        Matrix.realify_apply_inr_inl, Matrix.realify_apply_inr_inr, Circle.coe_exp,
        Complex.exp_pi_mul_I]
  have hrot_neg_pi : unitaryInclusion (rotU (-(Real.pi * (1 : I)))) =
      ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩ := by
    apply Subtype.ext; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [rotU, Matrix.realify_apply_inl_inl, Matrix.realify_apply_inl_inr,
        Matrix.realify_apply_inr_inl, Matrix.realify_apply_inr_inr, Circle.coe_exp,
        Complex.exp_neg, Complex.exp_pi_mul_I]
  let γ : Path M₀ M₀ :=
    { toFun := γ_fun
      continuous_toFun := ((hrot_cont.comp (by fun_prop)).mul continuous_const).mul
        (hrot_cont.comp (by fun_prop))
      source' := by
        have h0 : unitaryInclusion (rotU 0) = 1 := by
          apply Subtype.ext; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
            simp [rotU, Matrix.realify_apply_inl_inl, Matrix.realify_apply_inl_inr,
              Matrix.realify_apply_inr_inl, Matrix.realify_apply_inr_inr]
        simp [γ_fun, h0]
      target' := by
        apply Subtype.ext
        change (unitaryInclusion (rotU (Real.pi * (1 : I)))).1 * M₀.1 *
          (unitaryInclusion (rotU (-(Real.pi * (1 : I))))).1 = M₀.1
        rw [hrot_pi, hrot_neg_pi]; simp }
  have hdet1 (M : Matrix.symplecticGroup (Fin 1) ℝ) :
      M.1 (.inl 0) (.inl 0) * M.1 (.inr 0) (.inr 0) -
        M.1 (.inl 0) (.inr 0) * M.1 (.inr 0) (.inl 0) = 1 := by
    have hsp := congrFun (congrFun (mem_symplecticGroup_iff_symplecticJ.mp M.2) (.inl 0)) (.inr 0)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.transpose_apply,
      symplecticJ_eq_neg_J, Matrix.J, Matrix.neg_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.one_apply_eq] at hsp; linarith
  have hmemX_iff (M : Matrix.symplecticGroup (Fin 1) ℝ) :
      M ∈ symplecticNoPlusMinusOne (Fin 1) ↔
        M.1 (.inl 0) (.inl 0) + M.1 (.inr 0) (.inr 0) ≠ 2 ∧
        M.1 (.inl 0) (.inl 0) + M.1 (.inr 0) (.inr 0) ≠ -2 := by
    let e2 : Fin 2 ≃ Fin 1 ⊕ Fin 1 :=
      { toFun := fun i ↦ if i = 0 then .inl 0 else .inr 0
        invFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun x ↦ by rcases x with i | i <;> fin_cases i <;> rfl }
    have hrt (c : ℝ) : (c : ℂ) ∈ (M.1.map Complex.ofReal).charpoly.roots ↔
        c ^ 2 - (M.1 (.inl 0) (.inl 0) + M.1 (.inr 0) (.inr 0)) * c + 1 = 0 := by
      rw [Polynomial.mem_roots (M.1.map Complex.ofReal).charpoly_monic.ne_zero,
        ← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero, not_not, ← Matrix.det_submatrix_equiv_self e2, Matrix.det_fin_two]
      have he0 : e2 0 = .inl 0 := rfl; have he1 : e2 1 = .inr 0 := rfl
      simp only [Matrix.submatrix_apply, he0, he1, Matrix.sub_apply, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, ↓reduceIte, Sum.inl_ne_inr,
        Sum.inr_ne_inl, smul_eq_mul, mul_one, mul_zero, zero_sub]
      have hd : ((M.1 (.inl 0) (.inl 0) * M.1 (.inr 0) (.inr 0) -
          M.1 (.inl 0) (.inr 0) * M.1 (.inr 0) (.inl 0) : ℝ) : ℂ) = 1 := by exact_mod_cast hdet1 M
      have heq : ((c : ℂ) - M.1 (.inl 0) (.inl 0)) * ((c : ℂ) - M.1 (.inr 0) (.inr 0)) -
          (-(M.1 (.inl 0) (.inr 0) : ℂ)) * (-(M.1 (.inr 0) (.inl 0) : ℂ)) =
          ((c ^ 2 - (M.1 (.inl 0) (.inl 0) + M.1 (.inr 0) (.inr 0)) * c + 1 : ℝ) : ℂ) := by
        push_cast at hd ⊢; linear_combination hd
      rw [heq, Complex.ofReal_eq_zero]
    have h1 := hrt 1; have hm1 := hrt (-1)
    rw [Complex.ofReal_one] at h1; rw [Complex.ofReal_neg, Complex.ofReal_one] at hm1
    change ¬((1 : ℂ) ∈ (M.1.map Complex.ofReal).charpoly.roots ∨
        (-1 : ℂ) ∈ (M.1.map Complex.ofReal).charpoly.roots) ↔ _
    rw [h1, hm1, not_or]
    constructor <;> rintro ⟨h1', h2'⟩ <;>
      exact ⟨fun h ↦ h1' (by linarith), fun h ↦ h2' (by linarith)⟩
  have hγ_tr (t : I) : (γ t).1 (.inl 0) (.inl 0) + (γ t).1 (.inr 0) (.inr 0) = 5 / 2 := by
    change ((unitaryInclusion (rotU (Real.pi * t))).1 * M₀.1 *
        (unitaryInclusion (rotU (-(Real.pi * t)))).1) (.inl 0) (.inl 0) +
      ((unitaryInclusion (rotU (Real.pi * t))).1 * M₀.1 *
        (unitaryInclusion (rotU (-(Real.pi * t)))).1) (.inr 0) (.inr 0) = 5 / 2
    simp only [coe_unitaryInclusion, rotU, M₀, M₀_mat, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_one, Matrix.realify_apply_inl_inl, Matrix.realify_apply_inl_inr,
      Matrix.realify_apply_inr_inl, Matrix.realify_apply_inr_inr, Matrix.diagonal_apply_eq,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply,
      smul_eq_mul, mul_one, RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
    linear_combination (5 / 2 : ℝ) * Real.cos_sq_add_sin_sq (Real.pi * t)
  refine ⟨M₀, γ, fun t ↦ (hmemX_iff (γ t)).mpr ⟨by linarith [hγ_tr t], by linarith [hγ_tr t]⟩,
    fun ⟨H, hHX⟩ ↦ ?_⟩
  let tr : Matrix.symplecticGroup (Fin 1) ℝ → ℝ :=
    fun M ↦ M.1 (.inl 0) (.inl 0) + M.1 (.inr 0) (.inr 0)
  have hEntry (a b : Fin 1 ⊕ Fin 1) : Continuous fun p : I × I ↦ (H p).1 a b :=
    (continuous_subtype_val.comp H.continuous).matrix_elem a b
  have htr_cont : Continuous fun p : I × I ↦ tr (H p) :=
    (hEntry (.inl 0) (.inl 0)).add (hEntry (.inr 0) (.inr 0))
  have hH_gt2 : ∀ p : I × I, 2 < tr (H p) := by
    have hne2 : ∀ p : I × I, tr (H p) ≠ 2 := fun p ↦ ((hmemX_iff (H p)).mp (hHX p)).1
    have h00 : 2 < tr (H (0, 0)) := by
      have : H (0, 0) = γ 0 := H.apply_zero 0
      rw [this]; change (γ 0).1 (.inl 0) (.inl 0) + (γ 0).1 (.inr 0) (.inr 0) > 2
      linarith [hγ_tr 0]
    intro p; by_contra hle; push Not at hle
    have hmem : (2 : ℝ) ∈ (fun q : I × I ↦ tr (H q)) '' Set.univ :=
      (isPreconnected_univ.image _ htr_cont.continuousOn).Icc_subset
        ⟨p, Set.mem_univ p, rfl⟩ ⟨(0, 0), Set.mem_univ _, rfl⟩
        ⟨(lt_of_le_of_ne hle (hne2 p)).le, h00.le⟩
    obtain ⟨q, _, hq⟩ := hmem; exact hne2 q hq
  let zMap : Matrix.symplecticGroup (Fin 1) ℝ → ℂ := fun M ↦
    Complex.equivRealProdCLM.symm
      ((M.1 (.inl 0) (.inl 0) - M.1 (.inr 0) (.inr 0)) / 2,
       (M.1 (.inl 0) (.inr 0) + M.1 (.inr 0) (.inl 0)) / 2)
  have hz_ne0 : ∀ p : I × I, zMap (H p) ≠ 0 := fun p h0 ↦ by
    let a := (H p).1 (.inl 0) (.inl 0)
    let b := (H p).1 (.inl 0) (.inr 0)
    let c := (H p).1 (.inr 0) (.inl 0)
    let d := (H p).1 (.inr 0) (.inr 0)
    have hre : a = d := by
      have := congrArg Complex.re h0
      simp only [zMap, Complex.equivRealProdCLM_symm_apply, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero,
        add_zero, Complex.zero_re] at this
      change (a - d) / 2 = 0 at this; linarith
    have him : b = -c := by
      have := congrArg Complex.im h0
      simp only [zMap, Complex.equivRealProdCLM_symm_apply, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero,
        zero_add, Complex.zero_im] at this
      change (b + c) / 2 = 0 at this; linarith
    have hd' : a * d - b * c = 1 := hdet1 (H p)
    have hgt' : 2 < a + d := hH_gt2 p
    have h1 : 1 < d := by linarith [hre, hgt']
    have hdd : 1 < d * d := by nlinarith [h1]
    have hcc : 0 ≤ c * c := mul_self_nonneg c
    have hd_sub : d * d + c * c = 1 := by linear_combination hd' - d * hre + c * him
    linarith
  have hz_cont : Continuous fun p : I × I ↦ zMap (H p) :=
    Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk
      (((hEntry (.inl 0) (.inl 0)).sub (hEntry (.inr 0) (.inr 0))).div_const 2)
      (((hEntry (.inl 0) (.inr 0)).add (hEntry (.inr 0) (.inl 0))).div_const 2))
  have hz_mem (p : I × I) : zMap (H p) / ‖zMap (H p)‖ ∈ Submonoid.unitSphere ℂ := by
    simp [Submonoid.unitSphere, hz_ne0 p]
  let F : C(I × I, Circle) :=
    { toFun := fun p ↦ ⟨zMap (H p) / ‖zMap (H p)‖, hz_mem p⟩
      continuous_toFun := Continuous.subtype_mk
        (hz_cont.div (Complex.continuous_ofReal.comp hz_cont.norm)
          fun p ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hz_ne0 p))) hz_mem }
  have hF_top (t : I) : F (0, t) = Circle.expLoop t := by
    rw [Circle.expLoop_apply]; apply Subtype.ext
    have hH0 : H (0, t) = γ t := H.apply_zero t
    have hz_eval : zMap (γ t) = ((3 / 4 : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * t) : ℂ) := by
      dsimp [zMap, γ, γ_fun]
      apply Complex.ext
      · simp only [Complex.equivRealProdCLM_symm_apply, coe_unitaryInclusion, rotU, M₀, M₀_mat,
          Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.realify_apply_inl_inl,
          Matrix.realify_apply_inl_inr, Matrix.realify_apply_inr_inl,
          Matrix.realify_apply_inr_inr, Matrix.diagonal_apply_eq, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply, smul_eq_mul, mul_one,
          RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, Circle.coe_exp,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
          Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        rw [show 2 * Real.pi * (t : ℝ) = 2 * (Real.pi * (t : ℝ)) by ring, Real.cos_two_mul']
        ring
      · simp only [Complex.equivRealProdCLM_symm_apply, coe_unitaryInclusion, rotU, M₀, M₀_mat,
          Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.realify_apply_inl_inl,
          Matrix.realify_apply_inl_inr, Matrix.realify_apply_inr_inl,
          Matrix.realify_apply_inr_inr, Matrix.diagonal_apply_eq, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply, smul_eq_mul, mul_one,
          RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, Circle.coe_exp,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
          Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
        rw [show 2 * Real.pi * (t : ℝ) = 2 * (Real.pi * (t : ℝ)) by ring, Real.sin_two_mul]
        ring
    change zMap (H (0, t)) / ‖zMap (H (0, t))‖ = (Circle.exp (2 * Real.pi * t) : ℂ)
    rw [hH0, hz_eval, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4), Circle.norm_coe, mul_one,
      mul_div_cancel_left₀ _ (by norm_num)]
  have hF_bot (t : I) : F (1, t) = Path.refl (1 : Circle) t := by
    apply Subtype.ext
    have hH1 : H (1, t) = M₀ := H.apply_one t
    have hz0 : zMap M₀ = ((3 / 4 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [zMap, M₀, M₀_mat, Complex.equivRealProdCLM_symm_apply]; norm_num
      · simp [zMap, M₀, M₀_mat, Complex.equivRealProdCLM_symm_apply]
    change zMap (H (1, t)) / ‖zMap (H (1, t))‖ = 1
    rw [hH1, hz0, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4),
      div_self (by norm_num)]
  have hdeg := Circle.degree_eq_of_homotopy Circle.expLoop (Path.refl 1) F hF_top hF_bot
    (fun s ↦ by
      have h0 : H (s, 0) = M₀ := (H.prop' s 0 (Or.inl rfl)).trans γ.source
      have h1 : H (s, 1) = M₀ := (H.prop' s 1 (Or.inr rfl)).trans γ.target
      apply Subtype.ext; change zMap (H (s, 0)) / _ = zMap (H (s, 1)) / _; rw [h0, h1])
  rw [Circle.degree_expLoop, Circle.degree_refl] at hdeg; exact one_ne_zero hdeg

end ContinuityAndLocusX

end Papers.arxiv_2609_03061
