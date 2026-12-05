module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Joye, Marco Merkli, "The contact
   temperature of arbitrary quantum states", arXiv:2606.31969 (v1),
   https://arxiv.org/abs/2606.31969. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Quantum.PositiveDataProcessing
public import Papers.arxiv_2606_31969.Basic

/-!
# Reduced Thermal Quantum Channels, Bohr Reduction, and Associated Stochastic Matrices

Formalization of general reduced thermal quantum channels for bipartite systems
`\mathcal{H} \otimes \mathcal{H}_{\mathrm{R}}` with `\dim \mathcal{H} = d < \infty` and
`\dim \mathcal{H}_{\mathrm{R}} \le \infty` under standard Lean axioms, from Joye and Merkli,
*The contact temperature of arbitrary quantum states* (`arXiv:2606.31969v1`), Section 5; see
`Papers.arxiv-2606.31969.ThermalFreeEnergy` for the dual thermal
channel, Hilbert–Schmidt adjoint intertwining, Perron–Frobenius spectral gap, homogeneous channels,
free-energy monotonicity, and Landauer's bound.

## Main declarations

- **Bipartite reservoir model and CPTP channel**: `bipartiteTotalHamiltonian`,
  `IsEnergyConservingUnitary`, `reservoirPartition`, `reservoirGibbsWeight`,
  `thermalKrausBlock`, `reducedThermalChannel`, complete positivity
  (`Matrix.IsCompletelyPositiveMap`), trace preservation, `Matrix.IsQuantumChannel`, Gibbs
  invariance, conjugate-transpose symmetry, and closed unit-disk spectral bounds.
- **Diagonal/off-diagonal reduction**: `diagSubspace`, `offDiagSubspace`,
  `hamiltonianEvolution`, `hamiltonianCommutator`, `HasDistinctNonzeroBohrEnergies`
  (with concrete witnesses `hasDistinctNonzeroBohrEnergies_finTwo`,
  `hasDistinctNonzeroBohrEnergies_finThree`), and `coherenceEigenvalue`.
- **Associated stochastic matrix**: `channelStochasticMatrix` and `reducedThermalChannel_diagonal`.

## Source correspondence

- `\label{hamilts}`, `\label{14.1}`:
  `bipartiteTotalHamiltonian`, `IsEnergyConservingUnitary`, `isEnergyConservingUnitary_iff`,
  `reducedThermalChannel`, `reducedThermalChannel_eq_partialTraceRight`,
  `isPositiveMap_idTensorMap_reducedThermalChannel`,
  `isCompletelyPositiveMap_reducedThermalChannel`, `isPositiveMap_reducedThermalChannel`,
  `isTracePreservingMap_reducedThermalChannel`, `isQuantumChannel_reducedThermalChannel`,
  `reducedThermalChannel_systemGibbs`, `reducedThermalChannel_conjTranspose`,
  `star_mem_spectrum_reducedThermalChannel_iff`,
  `norm_le_one_of_mem_spectrum_reducedThermalChannel`, `one_mem_spectrum_reducedThermalChannel`.
- `\label{bhdec}`, `\label{phiprop}`: `diagSubspace`, `offDiagSubspace`,
  `isCompl_diagSubspace_offDiagSubspace`, `trace_conjTranspose_mul_eq_zero_of_diag_offDiag`,
  `reducedThermalChannel_hamiltonianEvolution`, `reducedThermalChannel_hamiltonianCommutator`,
  `diagSubspace_invariant_reducedThermalChannel`, `offDiagSubspace_invariant_reducedThermalChannel`,
  `hasDistinctNonzeroBohrEnergies_finTwo`, `hasDistinctNonzeroBohrEnergies_finThree`,
  `reducedThermalChannel_single_eq_smul`, `norm_coherenceEigenvalue_le_one`,
  `coherenceEigenvalue_eq_star_swap`.
- `\label{Gabs}`, `\label{matelGF}`:
  `channelStochasticMatrix`, `channelStochasticMatrix_eq_tsum`, `sum_channelStochasticMatrix_col`,
  `transpose_channelStochasticMatrix_mulVec_one`,
  `channelStochasticMatrix_mulVec_population_systemGibbs`, `reducedThermalChannel_diagonal`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Kronecker LinearPMap Matrix lp

namespace Papers.arxiv_2606_31969

private lemma matrix_eq_sum_single {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    X = ∑ i : Fin d, ∑ j : Fin d, X i j • Matrix.single i j (1 : ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [hjb]
    · simp
  · intro i _ hia; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hia]
  · simp

/-! ### 1. Bipartite Reservoir Model, Energy Conservation, and Reduced Thermal Channel -/

section BipartiteChannel

variable {d : ℕ} {κ H_tot : Type*} [NormedAddCommGroup H_tot] [InnerProductSpace ℂ H_tot]

/-- Unbounded bipartite total Hamiltonian `H_{\mathrm{tot}} = H + H_{\mathrm{R}}` with joint
eigenvalues `\varepsilon_j + \eta_r` in the product eigenbasis `\psi_{\mathrm{tot}}`. -/
def bipartiteTotalHamiltonian (ε : Fin d → ℝ) (ηR : κ → ℝ)
    (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) : H_tot →ₗ.[ℂ] H_tot :=
  LinearPMap.unitaryConj ψtot.repr.symm
    (MeasureTheory.lpDiagonalOp (fun q : Fin d × κ ↦ ((ε q.1 + ηR q.2 : ℝ) : ℂ)))

theorem bipartiteTotalHamiltonian_def (ε : Fin d → ℝ) (ηR : κ → ℝ)
    (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) :
    bipartiteTotalHamiltonian ε ηR ψtot =
      LinearPMap.unitaryConj ψtot.repr.symm
        (MeasureTheory.lpDiagonalOp (fun q : Fin d × κ ↦ ((ε q.1 + ηR q.2 : ℝ) : ℂ))) := by rfl

/-- Domain characterization of `bipartiteTotalHamiltonian` in the joint eigenbasis. -/
theorem mem_bipartiteTotalHamiltonian_domain_iff (ε : Fin d → ℝ) (ηR : κ → ℝ)
    (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (x : H_tot) :
    x ∈ (bipartiteTotalHamiltonian ε ηR ψtot).domain ↔
      Summable (fun q : Fin d × κ ↦ |ε q.1 + ηR q.2| ^ 2 * ‖⟪ψtot q, x⟫_ℂ‖ ^ 2) := by
  rw [bipartiteTotalHamiltonian_def, LinearPMap.mem_unitaryConj_domain_iff]
  simp only [LinearIsometryEquiv.symm_symm, MeasureTheory.lpDiagonalOp_domain,
    MeasureTheory.mem_lpDiagonalOpDomain_iff_summable, HilbertBasis.repr_apply_apply,
    Complex.norm_real, Real.norm_eq_abs]

/-- Self-adjointness of `bipartiteTotalHamiltonian` on a complete joint Hilbert space. -/
theorem isSelfAdjoint_bipartiteTotalHamiltonian [CompleteSpace H_tot]
    (ε : Fin d → ℝ) (ηR : κ → ℝ) (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) :
    IsSelfAdjoint (bipartiteTotalHamiltonian ε ηR ψtot) := by
  rw [bipartiteTotalHamiltonian_def]
  exact (MeasureTheory.isSelfAdjoint_hilbertBasis_diagonalOp_iff ψtot _).mpr
    fun q ↦ Complex.ofReal_im (ε q.1 + ηR q.2)

/-- Every joint basis state `\psi_{\mathrm{tot}}(q)` lies in the domain of
`bipartiteTotalHamiltonian`. -/
theorem bipartiteBasis_mem_domain (ε : Fin d → ℝ) (ηR : κ → ℝ)
    (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (q : Fin d × κ) :
    ψtot q ∈ (bipartiteTotalHamiltonian ε ηR ψtot).domain := by
  classical
  rw [bipartiteTotalHamiltonian_def, LinearPMap.mem_unitaryConj_domain_iff]
  simp only [LinearIsometryEquiv.symm_symm, ψtot.repr_self, MeasureTheory.lpDiagonalOp_domain]
  exact MeasureTheory.lpDiagonalOp_single_mem _ q 1

/-- Action of `bipartiteTotalHamiltonian` on the joint eigenbasis state `\psi_{\mathrm{tot}}(q)`. -/
@[simp]
theorem bipartiteTotalHamiltonian_apply_basis (ε : Fin d → ℝ) (ηR : κ → ℝ)
    (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (q : Fin d × κ) :
    bipartiteTotalHamiltonian ε ηR ψtot ⟨ψtot q, bipartiteBasis_mem_domain ε ηR ψtot q⟩ =
      ((ε q.1 + ηR q.2 : ℝ) : ℂ) • ψtot q := by
  classical
  have hmem : ψtot q ∈ (LinearPMap.unitaryConj ψtot.repr.symm
      (MeasureTheory.lpDiagonalOp (fun p : Fin d × κ ↦ ((ε p.1 + ηR p.2 : ℝ) : ℂ)))).domain :=
    bipartiteBasis_mem_domain ε ηR ψtot q
  have heval : bipartiteTotalHamiltonian ε ηR ψtot
      ⟨ψtot q, bipartiteBasis_mem_domain ε ηR ψtot q⟩ =
      LinearPMap.unitaryConj ψtot.repr.symm
        (MeasureTheory.lpDiagonalOp (fun p : Fin d × κ ↦ ((ε p.1 + ηR p.2 : ℝ) : ℂ)))
        ⟨ψtot q, hmem⟩ := rfl
  have hmem' : ψtot.repr.symm.symm (ψtot q) ∈
      (MeasureTheory.lpDiagonalOp (fun p : Fin d × κ ↦ ((ε p.1 + ηR p.2 : ℝ) : ℂ))).domain :=
    LinearPMap.mem_unitaryConj_domain_iff.mp hmem
  rw [heval, LinearPMap.unitaryConj_apply]
  have hsingle :
      MeasureTheory.lpDiagonalOp (fun p : Fin d × κ ↦ ((ε p.1 + ηR p.2 : ℝ) : ℂ))
          ⟨ψtot.repr.symm.symm (ψtot q), hmem'⟩ =
        ((ε q.1 + ηR q.2 : ℝ) : ℂ) • lp.single (E := fun _ : Fin d × κ ↦ ℂ) 2 q 1 := by
    convert MeasureTheory.lpDiagonalOp_single
      (fun p : Fin d × κ ↦ ((ε p.1 + ηR p.2 : ℝ) : ℂ)) q 1 using 2
    ext p; simp [ψtot.repr_self]
  rw [hsingle, map_smul, ψtot.repr_symm_single]

private lemma inner_bipartiteTotalHamiltonian_basis (ε : Fin d → ℝ) (ηR : κ → ℝ)
    (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (p : Fin d × κ)
    (x : (bipartiteTotalHamiltonian ε ηR ψtot).domain) :
    ⟪ψtot p, bipartiteTotalHamiltonian ε ηR ψtot x⟫_ℂ =
      ((ε p.1 + ηR p.2 : ℝ) : ℂ) * ⟪ψtot p, (x : H_tot)⟫_ℂ := by
  classical
  have hmem : (x : H_tot) ∈ (LinearPMap.unitaryConj ψtot.repr.symm
      (MeasureTheory.lpDiagonalOp (fun q : Fin d × κ ↦ ((ε q.1 + ηR q.2 : ℝ) : ℂ)))).domain := x.2
  have heval : bipartiteTotalHamiltonian ε ηR ψtot x =
      LinearPMap.unitaryConj ψtot.repr.symm
        (MeasureTheory.lpDiagonalOp (fun q : Fin d × κ ↦ ((ε q.1 + ηR q.2 : ℝ) : ℂ)))
        ⟨(x : H_tot), hmem⟩ := rfl
  rw [heval, LinearPMap.unitaryConj_apply, ← ψtot.repr.inner_map_map, ψtot.repr.apply_symm_apply,
    ψtot.repr_self, lp.inner_single_left, MeasureTheory.lpDiagonalOp_apply]
  simp only [LinearIsometryEquiv.symm_symm, ψtot.repr_apply_apply, RCLike.inner_apply, map_one,
    mul_one]

/-- Energy-conserving unitary operator `V` on `H_tot`: `V` preserves the domain of
`bipartiteTotalHamiltonian` and commutes with it on its domain (`[H_{\mathrm{tot}}, V] = 0`). -/
def IsEnergyConservingUnitary (ε : Fin d → ℝ) (ηR : κ → ℝ)
    (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (V : H_tot ≃ₗᵢ[ℂ] H_tot) : Prop :=
  ∀ (x : H_tot) (hx : x ∈ (bipartiteTotalHamiltonian ε ηR ψtot).domain),
    ∃ hVx : V x ∈ (bipartiteTotalHamiltonian ε ηR ψtot).domain,
      bipartiteTotalHamiltonian ε ηR ψtot ⟨V x, hVx⟩ =
        V (bipartiteTotalHamiltonian ε ηR ψtot ⟨x, hx⟩)

theorem isEnergyConservingUnitary_def (ε : Fin d → ℝ) (ηR : κ → ℝ)
    (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (V : H_tot ≃ₗᵢ[ℂ] H_tot) :
    IsEnergyConservingUnitary ε ηR ψtot V =
      ∀ (x : H_tot) (hx : x ∈ (bipartiteTotalHamiltonian ε ηR ψtot).domain),
        ∃ hVx : V x ∈ (bipartiteTotalHamiltonian ε ηR ψtot).domain,
          bipartiteTotalHamiltonian ε ηR ψtot ⟨V x, hVx⟩ =
            V (bipartiteTotalHamiltonian ε ηR ψtot ⟨x, hx⟩) := by rfl

private lemma hasSum_lp_norm_sq {ι : Type*} (f : lp (fun _ : ι ↦ ℂ) 2) :
    HasSum (fun i ↦ ‖f i‖ ^ 2) (‖f‖ ^ 2) := by
  have h := (lp.hasSum_inner (𝕜 := ℂ) f f).mapL (RCLike.reCLM (K := ℂ))
  have hlim : (RCLike.reCLM (K := ℂ)) ⟪f, f⟫_ℂ = ‖f‖ ^ 2 := by
    rw [RCLike.reCLM_apply, inner_self_eq_norm_sq]
  rw [hlim] at h
  exact h.congr_fun fun i ↦ by rw [RCLike.reCLM_apply, inner_self_eq_norm_sq]

private lemma memLp_shell_ite {ι : Type*} (P : ι → Prop) [DecidablePred P]
    (f : lp (fun _ : ι ↦ ℂ) 2) :
    Memℓp (fun q ↦ if P q then f q else 0) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine ((lp.memℓp f).summable (by norm_num)).of_nonneg_of_le (fun _ ↦ by positivity) fun q ↦ ?_
  split_ifs <;> simp

private def lpShellProj {ι : Type*} (P : ι → Prop) [DecidablePred P] :
    lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun q ↦ if P q then f q else 0, memLp_shell_ite P f⟩
      map_add' := fun f g ↦ by ext q; simp only [lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c f ↦ by
        ext q; simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp }
    1 fun f ↦ by
      rw [one_mul]
      let g : lp (fun _ : ι ↦ ℂ) 2 := ⟨fun q ↦ if P q then f q else 0, memLp_shell_ite P f⟩
      change ‖g‖ ≤ ‖f‖
      have hle : ‖g‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [← (hasSum_lp_norm_sq g).tsum_eq, ← (hasSum_lp_norm_sq f).tsum_eq]
        refine Summable.tsum_le_tsum (fun q ↦ ?_) (hasSum_lp_norm_sq g).summable
          (hasSum_lp_norm_sq f).summable
        change ‖if P q then f q else 0‖ ^ 2 ≤ ‖f q‖ ^ 2
        split_ifs <;> simp
      nlinarith [norm_nonneg g, norm_nonneg f]

/-- Matrix-element selection-rule characterization of `[H_{\mathrm{tot}}, V] = 0`: `V` commutes
with `bipartiteTotalHamiltonian` on its domain if and only if all transitions between distinct
joint energies `\varepsilon_i + \eta_r \neq \varepsilon_k + \eta_s` vanish. -/
theorem isEnergyConservingUnitary_iff (ε : Fin d → ℝ) (ηR : κ → ℝ)
    (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (V : H_tot ≃ₗᵢ[ℂ] H_tot) :
    IsEnergyConservingUnitary ε ηR ψtot V ↔
      ∀ p q : Fin d × κ, ε p.1 + ηR p.2 ≠ ε q.1 + ηR q.2 → ⟪ψtot p, V (ψtot q)⟫_ℂ = 0 := by
  classical
  let E : Fin d × κ → ℝ := fun q ↦ ε q.1 + ηR q.2
  refine ⟨fun hV p q hpq ↦ ?_, fun hsel x hx ↦ ?_⟩
  · obtain ⟨hVq, hcomm⟩ := hV (ψtot q) (bipartiteBasis_mem_domain ε ηR ψtot q)
    have h1' : (E q : ℂ) * ⟪ψtot p, V (ψtot q)⟫_ℂ = (E p : ℂ) * ⟪ψtot p, V (ψtot q)⟫_ℂ :=
      (inner_bipartiteTotalHamiltonian_basis ε ηR ψtot p ⟨V (ψtot q), hVq⟩).symm.trans
        (by rw [hcomm, bipartiteTotalHamiltonian_apply_basis, map_smul, inner_smul_right]) |>.symm
    have hsub : ((E p - E q : ℝ) : ℂ) * ⟪ψtot p, V (ψtot q)⟫_ℂ = 0 := by
      push_cast; linear_combination -h1'
    exact (mul_eq_zero.mp hsub).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hpq))
  · let U : lp (fun _ : Fin d × κ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : Fin d × κ ↦ ℂ) 2 :=
      ψtot.repr.symm.trans (V.trans ψtot.repr)
    let Uclm : lp (fun _ : Fin d × κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d × κ ↦ ℂ) 2 :=
      U.toContinuousLinearEquiv
    have hcomm_proj (e : ℝ) (f : lp (fun _ : Fin d × κ ↦ ℂ) 2) :
        lpShellProj (fun q ↦ E q = e) (U f) = U (lpShellProj (fun q ↦ E q = e) f) := by
      have hsingle (q : Fin d × κ) (c : ℂ) :
          lpShellProj (fun p ↦ E p = e) (U (lp.single 2 q c)) =
            U (lpShellProj (fun p ↦ E p = e) (lp.single 2 q c)) := by
        ext p
        have hls : lpShellProj (fun r ↦ E r = e) (lp.single 2 q c) =
            if E q = e then lp.single 2 q c else 0 := by
          ext r; change (if E r = e then (lp.single 2 q c : _ → ℂ) r else 0) = _
          by_cases hrq : r = q
          · subst hrq; split_ifs <;> simp
          · split_ifs <;> simp [lp.single_apply, hrq]
        rw [hls]
        change (if E p = e then U (lp.single 2 q c) p else 0) = _
        have hUq : U (lp.single 2 q c) p = c * ⟪ψtot p, V (ψtot q)⟫_ℂ := by
          have hsmul : lp.single (E := fun _ : Fin d × κ ↦ ℂ) 2 q c =
              c • lp.single 2 q (1 : ℂ) := by
            simpa using lp.single_smul (E := fun _ : Fin d × κ ↦ ℂ) 2 q c (1 : ℂ)
          simp only [U, LinearIsometryEquiv.trans_apply, hsmul, map_smul, ψtot.repr_symm_single]
          rw [lp.coeFn_smul, Pi.smul_apply, ψtot.repr_apply_apply, smul_eq_mul]
        split_ifs with hpe hqe hqe
        · rfl
        · rw [hUq, hsel p q (by intro h; exact hqe (h.symm.trans hpe)), mul_zero, map_zero,
            lp.coeFn_zero, Pi.zero_apply]
        · rw [hUq, hsel p q (by intro h; exact hpe (h.trans hqe)), mul_zero]
        · simp
      have hs := lp.hasSum_single (E := fun _ : Fin d × κ ↦ ℂ) ENNReal.ofNat_ne_top f
      exact (hs.mapL ((lpShellProj (fun q ↦ E q = e)).comp Uclm)).unique
        ((hs.mapL (Uclm.comp (lpShellProj (fun q ↦ E q = e)))).congr_fun fun q ↦ by
          simp only [ContinuousLinearMap.comp_apply, Uclm, ContinuousLinearEquiv.coe_coe,
            LinearIsometryEquiv.coe_toContinuousLinearEquiv]
          exact hsingle q (f q))
    let f : lp (fun _ : Fin d × κ ↦ ℂ) 2 := ψtot.repr x
    have hf_sum : Summable (fun q : Fin d × κ ↦ |E q| ^ 2 * ‖f q‖ ^ 2) := by
      simpa [f, E, ψtot.repr_apply_apply] using
        (mem_bipartiteTotalHamiltonian_domain_iff ε ηR ψtot x).mp hx
    have hVx : V x ∈ (bipartiteTotalHamiltonian ε ηR ψtot).domain := by
      rw [mem_bipartiteTotalHamiltonian_domain_iff]
      have hUf : ∀ p, ‖⟪ψtot p, V x⟫_ℂ‖ ^ 2 = ‖(U f) p‖ ^ 2 := fun p ↦ by
        simp [U, f, ψtot.repr_apply_apply]
      simp_rw [hUf]
      refine summable_of_sum_le (c := ∑' p : Fin d × κ, |E p| ^ 2 * ‖f p‖ ^ 2)
        (fun _ ↦ by positivity) fun F ↦ ?_
      rw [← Finset.sum_fiberwise_of_maps_to (g := E) (t := F.image E)
        (fun p hp ↦ Finset.mem_image_of_mem E hp)]
      have hfib : ∀ e ∈ F.image E,
          (∑ p ∈ F with E p = e, |E p| ^ 2 * ‖(U f) p‖ ^ 2) ≤
            ∑' p : Fin d × κ, if E p = e then |E p| ^ 2 * ‖f p‖ ^ 2 else 0 := by
        intro e _
        have h1 : (∑ p ∈ F with E p = e, |E p| ^ 2 * ‖(U f) p‖ ^ 2) ≤
            |e| ^ 2 * ∑' p : Fin d × κ, ‖(lpShellProj (fun q ↦ E q = e) (U f)) p‖ ^ 2 := by
          have heq : (∑ p ∈ F with E p = e, |E p| ^ 2 * ‖(U f) p‖ ^ 2) =
              |e| ^ 2 * ∑ p ∈ F with E p = e,
                ‖(lpShellProj (fun q ↦ E q = e) (U f)) p‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hpe : E p = e := (Finset.mem_filter.mp hp).2
            change |E p| ^ 2 * ‖(U f) p‖ ^ 2 = |e| ^ 2 * ‖if E p = e then (U f) p else 0‖ ^ 2
            simp [hpe]
          rw [heq]
          exact mul_le_mul_of_nonneg_left
            ((hasSum_lp_norm_sq (lpShellProj (fun q ↦ E q = e) (U f))).summable.sum_le_tsum _
              fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
        have hnorm : (∑' p : Fin d × κ, ‖(lpShellProj (fun q ↦ E q = e) (U f)) p‖ ^ 2) =
            ∑' p : Fin d × κ, ‖(lpShellProj (fun q ↦ E q = e) f) p‖ ^ 2 := by
          rw [(hasSum_lp_norm_sq _).tsum_eq, (hasSum_lp_norm_sq _).tsum_eq, hcomm_proj, U.norm_map]
        rw [hnorm, ← tsum_mul_left] at h1
        refine h1.trans (le_of_eq (tsum_congr fun p ↦ ?_))
        change |e| ^ 2 * ‖if E p = e then f p else 0‖ ^ 2 = _
        split_ifs with hpe <;> simp [hpe]
      have hsum_e : ∀ e : ℝ, Summable
          (fun p : Fin d × κ ↦ if E p = e then |E p| ^ 2 * ‖f p‖ ^ 2 else 0) := fun e ↦
        hf_sum.of_nonneg_of_le (fun p ↦ by split_ifs <;> positivity)
          fun p ↦ by split_ifs <;> [exact le_rfl; positivity]
      calc ∑ e ∈ F.image E, ∑ p ∈ F with E p = e, |E p| ^ 2 * ‖(U f) p‖ ^ 2
          ≤ ∑ e ∈ F.image E, ∑' p : Fin d × κ,
              if E p = e then |E p| ^ 2 * ‖f p‖ ^ 2 else 0 := Finset.sum_le_sum hfib
        _ = ∑' p : Fin d × κ, ∑ e ∈ F.image E,
              if E p = e then |E p| ^ 2 * ‖f p‖ ^ 2 else 0 :=
            (Summable.tsum_finsetSum fun e _ ↦ hsum_e e).symm
        _ ≤ ∑' p : Fin d × κ, |E p| ^ 2 * ‖f p‖ ^ 2 := by
            refine Summable.tsum_le_tsum (fun p ↦ ?_) (summable_sum fun e _ ↦ hsum_e e) hf_sum
            by_cases hp : E p ∈ F.image E
            · rw [Finset.sum_eq_single (E p)]
              · simp
              · intro e _ hep; simp [hep.symm]
              · intro h; exact (h hp).elim
            · rw [Finset.sum_eq_zero fun e he ↦
                ite_eq_right_iff.mpr fun (h : E p = e) ↦ (hp (h ▸ he)).elim]
              positivity
    refine ⟨hVx, ψtot.repr.injective ?_⟩
    ext p
    rw [ψtot.repr_apply_apply, ψtot.repr_apply_apply,
      inner_bipartiteTotalHamiltonian_basis ε ηR ψtot p ⟨V x, hVx⟩]
    have hVp : ⟪ψtot p, V x⟫_ℂ = ⟪V.symm (ψtot p), x⟫_ℂ := by
      rw [← V.inner_map_map (V.symm (ψtot p)) x, V.apply_symm_apply]
    have hVHx : ⟪ψtot p, V (bipartiteTotalHamiltonian ε ηR ψtot ⟨x, hx⟩)⟫_ℂ =
        ⟪V.symm (ψtot p), bipartiteTotalHamiltonian ε ηR ψtot ⟨x, hx⟩⟫_ℂ := by
      rw [← V.inner_map_map (V.symm (ψtot p)) _, V.apply_symm_apply]
    rw [hVp, hVHx]
    have hx_uc : x ∈ (LinearPMap.unitaryConj ψtot.repr.symm
        (MeasureTheory.lpDiagonalOp (fun q ↦ (E q : ℂ)))).domain := hx
    have hx' : f ∈ (MeasureTheory.lpDiagonalOp (fun q ↦ (E q : ℂ))).domain :=
      LinearPMap.mem_unitaryConj_domain_iff.mp hx_uc
    let g := ψtot.repr (V.symm (ψtot p))
    have hg_vanish : ∀ q, E q ≠ E p → g q = 0 := fun q hqp ↦ by
      rw [show g q = ⟪ψtot q, V.symm (ψtot p)⟫_ℂ from ψtot.repr_apply_apply _ _,
        ← V.inner_map_map (ψtot q) (V.symm (ψtot p)), V.apply_symm_apply,
        ← inner_conj_symm, hsel p q hqp.symm, map_zero]
    have hlhs : ⟪V.symm (ψtot p), x⟫_ℂ = ⟪g, f⟫_ℂ := (ψtot.repr.inner_map_map _ _).symm
    have heval_Hx : bipartiteTotalHamiltonian ε ηR ψtot ⟨x, hx⟩ =
        LinearPMap.unitaryConj ψtot.repr.symm
          (MeasureTheory.lpDiagonalOp (fun q ↦ (E q : ℂ))) ⟨x, hx_uc⟩ := rfl
    have hrhs : ⟪V.symm (ψtot p), bipartiteTotalHamiltonian ε ηR ψtot ⟨x, hx⟩⟫_ℂ =
        ⟪g, MeasureTheory.lpDiagonalOp (fun q ↦ (E q : ℂ)) ⟨f, hx'⟩⟫_ℂ := by
      rw [heval_Hx, LinearPMap.unitaryConj_apply, ← ψtot.repr.inner_map_map,
        ψtot.repr.apply_symm_apply]
      rfl
    rw [hlhs, hrhs, lp.inner_eq_tsum, lp.inner_eq_tsum,
      ← (lp.summable_inner (𝕜 := ℂ) g f).tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    simp only [MeasureTheory.lpDiagonalOp_apply, RCLike.inner_apply]
    by_cases hqp : E q = E p
    · rw [hqp]; ring
    · rw [hg_vanish q hqp, map_zero]; ring

/-- Symmetry of `IsEnergyConservingUnitary` under taking the adjoint unitary `V.symm`. -/
theorem IsEnergyConservingUnitary.symm {ε : Fin d → ℝ} {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot}
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) :
    IsEnergyConservingUnitary ε ηR ψtot V.symm := by
  rw [isEnergyConservingUnitary_iff] at hV ⊢
  intro p q hpq
  rw [← V.inner_map_map (ψtot p) (V.symm (ψtot q)), V.apply_symm_apply,
    ← inner_conj_symm, hV q p hpq.symm, map_zero]

/-- Reservoir partition function `Z_{\beta,\mathrm{R}} = \sum_r e^{-\beta \eta_r}`. -/
def reservoirPartition (ηR : κ → ℝ) (β : ℝ) : ℝ :=
  ∑' r : κ, Real.exp (-β * ηR r)

theorem reservoirPartition_def (ηR : κ → ℝ) (β : ℝ) :
    reservoirPartition ηR β = ∑' r : κ, Real.exp (-β * ηR r) := by rfl

theorem reservoirPartition_nonneg (ηR : κ → ℝ) (β : ℝ) :
    0 ≤ reservoirPartition ηR β :=
  tsum_nonneg fun _ ↦ (Real.exp_pos _).le

theorem reservoirPartition_pos [Nonempty κ] {ηR : κ → ℝ} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r))) :
    0 < reservoirPartition ηR β := by
  obtain ⟨r₀⟩ := ‹Nonempty κ›
  exact hZ.tsum_pos (fun _ ↦ (Real.exp_pos _).le) r₀ (Real.exp_pos _)

/-- Reservoir Gibbs occupation probability `e^{-\beta \eta_s} / Z_{\beta,\mathrm{R}}`. -/
def reservoirGibbsWeight (ηR : κ → ℝ) (β : ℝ) (s : κ) : ℝ :=
  Real.exp (-β * ηR s) / reservoirPartition ηR β

theorem reservoirGibbsWeight_def (ηR : κ → ℝ) (β : ℝ) :
    reservoirGibbsWeight ηR β = fun s ↦ Real.exp (-β * ηR s) / reservoirPartition ηR β := by rfl

@[simp, grind =]
theorem reservoirGibbsWeight_apply (ηR : κ → ℝ) (β : ℝ) (s : κ) :
    reservoirGibbsWeight ηR β s = Real.exp (-β * ηR s) / reservoirPartition ηR β := by rfl

theorem reservoirGibbsWeight_nonneg (ηR : κ → ℝ) (β : ℝ) (s : κ) :
    0 ≤ reservoirGibbsWeight ηR β s :=
  div_nonneg (Real.exp_pos _).le (reservoirPartition_nonneg ηR β)

theorem summable_reservoirGibbsWeight (ηR : κ → ℝ) (β : ℝ) :
    Summable (reservoirGibbsWeight ηR β) := by
  by_cases hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r))
  · simpa [reservoirGibbsWeight_def, div_eq_mul_inv] using hZ.mul_right (reservoirPartition ηR β)⁻¹
  · have h0 : reservoirGibbsWeight ηR β = 0 := by
      ext s
      rw [reservoirGibbsWeight_apply, reservoirPartition_def, tsum_eq_zero_of_not_summable hZ,
        div_zero, Pi.zero_apply]
    rw [h0]; exact summable_zero

theorem tsum_reservoirGibbsWeight [Nonempty κ] {ηR : κ → ℝ} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r))) :
    (∑' s : κ, reservoirGibbsWeight ηR β s) = 1 := by
  simp_rw [reservoirGibbsWeight_apply, div_eq_mul_inv]
  rw [tsum_mul_right, ← reservoirPartition_def, mul_inv_cancel₀ (reservoirPartition_pos hZ).ne']

/-- Reservoir Kraus block `K_{r,s}` of the joint unitary `V` between reservoir eigenstates `s` and
`r`, with entries `(K_{r,s})_{i,k} = \langle \psi_i \otimes \chi_r | V (\psi_k \otimes \chi_s)
\rangle`. -/
def thermalKrausBlock (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (r s : κ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i k ↦ ⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ

theorem thermalKrausBlock_def (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (r s : κ) :
    thermalKrausBlock ψtot V r s = Matrix.of fun i k ↦ ⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ := by rfl

@[simp, grind =]
theorem thermalKrausBlock_apply (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (r s : κ) (i k : Fin d) :
    thermalKrausBlock ψtot V r s i k = ⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ := by rfl

/-- Action of a Kraus block sandwich `K_{r,s} |\psi_a\rangle\langle\psi_b| K_{r,s}^*` on matrix
units. -/
theorem thermalKrausBlock_single_sandwich_apply (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (r s : κ) (a b i j : Fin d) :
    (thermalKrausBlock ψtot V r s * Matrix.single a b (1 : ℂ) *
      (thermalKrausBlock ψtot V r s)ᴴ) i j =
      ⟪ψtot (i, r), V (ψtot (a, s))⟫_ℂ * star ⟪ψtot (j, r), V (ψtot (b, s))⟫_ℂ := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
    thermalKrausBlock_apply]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka; simp [hka.symm]
    · simp
  · intro l _ hlb
    exact mul_eq_zero_of_left (Finset.sum_eq_zero fun _ _ ↦ by simp [hlb.symm]) _
  · simp

/-- Bessel inequality over the reservoir index `r : κ` for expansion coefficients of `x : H_tot` in
the joint eigenbasis `ψtot`. -/
theorem summable_norm_sq_kraus_row (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot)
    (x : H_tot) (i : Fin d) :
    Summable (fun r : κ ↦ ‖⟪ψtot (i, r), x⟫_ℂ‖ ^ 2) ∧
      (∑' r : κ, ‖⟪ψtot (i, r), x⟫_ℂ‖ ^ 2) ≤ ‖x‖ ^ 2 := by
  have htot := hasSum_lp_norm_sq (ψtot.repr x)
  rw [ψtot.repr.norm_map] at htot
  have hprod := (summable_prod_of_nonneg (f := fun p : Fin d × κ ↦ ‖(ψtot.repr x) p‖ ^ 2)
    (fun _ ↦ sq_nonneg _)).mp htot.summable
  have hfin : (∑' j : Fin d, ∑' r : κ, ‖(ψtot.repr x) (j, r)‖ ^ 2) =
      ∑ j : Fin d, ∑' r : κ, ‖(ψtot.repr x) (j, r)‖ ^ 2 := tsum_fintype _
  refine ⟨by simpa [ψtot.repr_apply_apply] using hprod.1 i, ?_⟩
  rw [← htot.tsum_eq, htot.summable.tsum_prod, hfin]
  exact (le_of_eq (tsum_congr fun r ↦ by simp [ψtot.repr_apply_apply])).trans
    (Finset.single_le_sum (fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- Absolute summability and unit norm bound over `r : κ` for products of joint unitary matrix
elements at fixed initial reservoir state `s`. -/
theorem summable_kraus_pair (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (i j k l : Fin d) (s : κ) :
    Summable (fun r : κ ↦
        ‖⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ * star ⟪ψtot (j, r), V (ψtot (l, s))⟫_ℂ‖) ∧
      (∑' r : κ,
        ‖⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ * star ⟪ψtot (j, r), V (ψtot (l, s))⟫_ℂ‖) ≤ 1 := by
  obtain ⟨hs1, hle1⟩ := summable_norm_sq_kraus_row ψtot (V (ψtot (k, s))) i
  obtain ⟨hs2, hle2⟩ := summable_norm_sq_kraus_row ψtot (V (ψtot (l, s))) j
  rw [V.norm_map, ψtot.orthonormal.norm_eq_one, one_pow] at hle1 hle2
  have hdom := (hs1.add hs2).div_const 2
  have hpwise (r : κ) :
      ‖⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ * star ⟪ψtot (j, r), V (ψtot (l, s))⟫_ℂ‖ ≤
        (‖⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ‖ ^ 2 + ‖⟪ψtot (j, r), V (ψtot (l, s))⟫_ℂ‖ ^ 2) / 2 := by
    rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ‖ -
      ‖⟪ψtot (j, r), V (ψtot (l, s))⟫_ℂ‖)]
  have hsum := hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpwise
  refine ⟨hsum, (Summable.tsum_le_tsum hpwise hsum hdom).trans ?_⟩
  rw [tsum_div_const, hs1.tsum_add hs2]; linarith

/-- Entrywise absolute summability over `r : κ` of `K_{r,s} X K_{r,s}^*` at fixed `s : κ`. -/
theorem summable_kraus_sandwich_inner (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (X : Matrix (Fin d) (Fin d) ℂ) (s : κ) (i j : Fin d) :
    Summable (fun r : κ ↦
        ‖(thermalKrausBlock ψtot V r s * X * (thermalKrausBlock ψtot V r s)ᴴ) i j‖) ∧
      (∑' r : κ,
        ‖(thermalKrausBlock ψtot V r s * X * (thermalKrausBlock ψtot V r s)ᴴ) i j‖) ≤
        ∑ k : Fin d, ∑ l : Fin d, ‖X k l‖ := by
  have hterm (k l : Fin d) := (summable_kraus_pair ψtot V i j k l s).1.mul_left ‖X k l‖
  have hdom : Summable fun r : κ ↦ ∑ k : Fin d, ∑ l : Fin d, ‖X k l‖ *
      ‖⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ * star ⟪ψtot (j, r), V (ψtot (l, s))⟫_ℂ‖ :=
    summable_sum fun k _ ↦ summable_sum fun l _ ↦ hterm k l
  have hpwise (r : κ) :
      ‖(thermalKrausBlock ψtot V r s * X * (thermalKrausBlock ψtot V r s)ᴴ) i j‖ ≤
        ∑ k : Fin d, ∑ l : Fin d, ‖X k l‖ *
          ‖⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ * star ⟪ψtot (j, r), V (ψtot (l, s))⟫_ℂ‖ := by
    have hexp : (thermalKrausBlock ψtot V r s * X * (thermalKrausBlock ψtot V r s)ᴴ) i j =
        ∑ k : Fin d, ∑ l : Fin d, X k l *
          (⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ * star ⟪ψtot (j, r), V (ψtot (l, s))⟫_ℂ) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, thermalKrausBlock_apply,
        Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp]
    exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ ↦
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ ↦ by rw [norm_mul]
  have hsum := hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpwise
  refine ⟨hsum, (Summable.tsum_le_tsum hpwise hsum hdom).trans ?_⟩
  rw [Summable.tsum_finsetSum fun k _ ↦ summable_sum fun l _ ↦ hterm k l]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Summable.tsum_finsetSum fun l _ ↦ hterm k l]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [tsum_mul_left]
  exact mul_le_of_le_one_right (norm_nonneg _) (summable_kraus_pair ψtot V i j k l s).2

/-- Absolute joint summability over `(s, r) : κ × κ` of the Gibbs-weighted Kraus sandwich series
defining `reducedThermalChannel`. -/
theorem summable_reservoirGibbsWeight_kraus (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot)
    (ηR : κ → ℝ) (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    Summable (fun p : κ × κ ↦
      ‖(reservoirGibbsWeight ηR β p.1 : ℂ) *
        (thermalKrausBlock ψtot V p.2 p.1 * X * (thermalKrausBlock ψtot V p.2 p.1)ᴴ) i j‖) := by
  rw [summable_prod_of_nonneg fun _ ↦ norm_nonneg _]
  have hnorm_w (s : κ) : ‖(reservoirGibbsWeight ηR β s : ℂ)‖ = reservoirGibbsWeight ηR β s := by
    rw [Complex.norm_real, Real.norm_of_nonneg (reservoirGibbsWeight_nonneg ηR β s)]
  refine ⟨fun s ↦ ?_, ?_⟩
  · simp_rw [norm_mul, hnorm_w]
    exact (summable_kraus_sandwich_inner ψtot V X s i j).1.mul_left _
  · simp_rw [norm_mul, hnorm_w, tsum_mul_left]
    exact ((summable_reservoirGibbsWeight ηR β).mul_right
      (∑ k : Fin d, ∑ l : Fin d, ‖X k l‖)).of_nonneg_of_le
      (fun s ↦ mul_nonneg (reservoirGibbsWeight_nonneg ηR β s)
        (tsum_nonneg fun _ ↦ norm_nonneg _)) fun s ↦
      mul_le_mul_of_nonneg_left (summable_kraus_sandwich_inner ψtot V X s i j).2
        (reservoirGibbsWeight_nonneg ηR β s)

/-- Summability over the initial reservoir index `s : κ` of the outer Kraus series defining
`reducedThermalChannel`. -/
theorem summable_outer_kraus (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    Summable (fun s : κ ↦ (reservoirGibbsWeight ηR β s : ℂ) *
      ∑' r : κ, (thermalKrausBlock ψtot V r s * X * (thermalKrausBlock ψtot V r s)ᴴ) i j) := by
  refine Summable.of_norm (((summable_reservoirGibbsWeight ηR β).mul_right
    (∑ k : Fin d, ∑ l : Fin d, ‖X k l‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun s ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (reservoirGibbsWeight_nonneg ηR β s)]
  exact mul_le_mul_of_nonneg_left
    ((norm_tsum_le_tsum_norm (summable_kraus_sandwich_inner ψtot V X s i j).1).trans
      (summable_kraus_sandwich_inner ψtot V X s i j).2)
    (reservoirGibbsWeight_nonneg ηR β s)

/-- Reduced thermal quantum channel `\Phi(X) = \mathrm{Tr}_{\mathrm{R}}(V (X \otimes \tau_\beta)
V^*)` on `Matrix (Fin d) (Fin d) ℂ`, defined for reservoirs of finite or infinite dimension. -/
def reducedThermalChannel (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun X := Matrix.of fun i j ↦
    ∑' s : κ, (reservoirGibbsWeight ηR β s : ℂ) *
      ∑' r : κ, (thermalKrausBlock ψtot V r s * X * (thermalKrausBlock ψtot V r s)ᴴ) i j
  map_add' X Y := by
    ext i j; simp only [Matrix.of_apply, Matrix.add_apply]
    rw [← (summable_outer_kraus ψtot ηR V β X i j).tsum_add
      (summable_outer_kraus ψtot ηR V β Y i j)]
    refine tsum_congr fun s ↦ ?_
    rw [← mul_add, ← ((summable_kraus_sandwich_inner ψtot V X s i j).1.of_norm).tsum_add
      ((summable_kraus_sandwich_inner ψtot V Y s i j).1.of_norm)]
    exact congrArg _ (tsum_congr fun r ↦ by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c X := by
    ext i j; simp only [Matrix.of_apply, RingHom.id_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← (summable_outer_kraus ψtot ηR V β X i j).tsum_mul_left]
    refine tsum_congr fun s ↦ ?_
    have hmul (r : κ) :
        (thermalKrausBlock ψtot V r s * (c • X) * (thermalKrausBlock ψtot V r s)ᴴ) i j =
          c * (thermalKrausBlock ψtot V r s * X * (thermalKrausBlock ψtot V r s)ᴴ) i j := by simp
    simp_rw [hmul, ((summable_kraus_sandwich_inner ψtot V X s i j).1.of_norm).tsum_mul_left]
    ring

theorem reducedThermalChannel_def (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    reducedThermalChannel ψtot ηR V β X =
      Matrix.of fun i j ↦
        ∑' s : κ, (reservoirGibbsWeight ηR β s : ℂ) *
          ∑' r : κ, (thermalKrausBlock ψtot V r s * X * (thermalKrausBlock ψtot V r s)ᴴ) i j := by
  rfl

@[simp, grind =]
theorem reducedThermalChannel_apply (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    reducedThermalChannel ψtot ηR V β X i j =
      ∑' s : κ, (reservoirGibbsWeight ηR β s : ℂ) *
        ∑' r : κ, (thermalKrausBlock ψtot V r s * X * (thermalKrausBlock ψtot V r s)ᴴ) i j := by
  rfl

/-- Fubini interchange of the reservoir summation indices `(s, r)` in `reducedThermalChannel`. -/
theorem reducedThermalChannel_apply_swap (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot)
    (ηR : κ → ℝ) (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    reducedThermalChannel ψtot ηR V β X i j =
      ∑' r : κ, ∑' s : κ, (reservoirGibbsWeight ηR β s : ℂ) *
        (thermalKrausBlock ψtot V r s * X * (thermalKrausBlock ψtot V r s)ᴴ) i j := by
  rw [reducedThermalChannel_apply]
  let F : κ → κ → ℂ := fun s r ↦ (reservoirGibbsWeight ηR β s : ℂ) *
    (thermalKrausBlock ψtot V r s * X * (thermalKrausBlock ψtot V r s)ᴴ) i j
  have hF : Summable (Function.uncurry F) :=
    (summable_reservoirGibbsWeight_kraus ψtot ηR V β X i j).of_norm
  exact (tsum_congr fun s ↦
    ((summable_kraus_sandwich_inner ψtot V X s i j).1.of_norm.tsum_mul_left _).symm).trans
    hF.tsum_comm.symm

/-! #### Finite-Reservoir Partial-Trace Compatibility -/

/-- When the reservoir Hilbert space is finite-dimensional (`[Fintype κ]`), `reducedThermalChannel`
coincides with the matrix right partial trace `\mathrm{Tr}_{\mathrm{R}}(V (X \otimes \tau_\beta)
V^*)`. -/
theorem reducedThermalChannel_eq_partialTraceRight [Fintype κ] [DecidableEq κ]
    (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ) (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    let Vmat : Matrix (Fin d × κ) (Fin d × κ) ℂ := Matrix.of fun p q ↦ ⟪ψtot p, V (ψtot q)⟫_ℂ
    let τmat : Matrix κ κ ℂ := Matrix.diagonal fun s ↦ (reservoirGibbsWeight ηR β s : ℂ)
    reducedThermalChannel ψtot ηR V β X =
      Matrix.partialTraceRight (Vmat * (X ⊗ₖ τmat) * Vmatᴴ) := by
  intro Vmat τmat; ext i j
  rw [reducedThermalChannel_apply, Matrix.partialTraceRight_apply]
  simp only [tsum_fintype, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Vmat, τmat,
    Matrix.of_apply, Matrix.diagonal_apply, thermalKrausBlock_apply, Fintype.sum_prod_type]
  calc ∑ s : κ, (reservoirGibbsWeight ηR β s : ℂ) *
          ∑ l : Fin d, (∑ k : Fin d, ⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ * X k l) *
            star ⟪ψtot (j, r), V (ψtot (l, s))⟫_ℂ
      = ∑ l : Fin d, ∑ s : κ, (∑ k : Fin d,
          ⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ * (X k l * (reservoirGibbsWeight ηR β s : ℂ))) *
            star ⟪ψtot (j, r), V (ψtot (l, s))⟫_ℂ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun s' _ ↦ congrArg (· * _) ?_
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single s']
        · simp
        · intro s _ hss'; simp [hss']
        · simp

/-! #### Complete Positivity, Trace Preservation, Gibbs Invariance, and Spectrum -/

private lemma posSemidef_of_entrywise_hasSum {ι k : Type*}
    {A : ι → Matrix k k ℂ} {B : Matrix k k ℂ}
    (hsum : ∀ p q : k, HasSum (fun i ↦ A i p q) (B p q)) (hA : ∀ i, (A i).PosSemidef) :
    B.PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext p q
    have h1 := (hsum q p).mapL (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at h1
    have h2 : HasSum (fun i ↦ (starRingEnd ℂ) (A i q p)) (B p q) :=
      (hsum p q).congr_fun fun i ↦ by
        simpa [Matrix.conjTranspose_apply] using congrArg (fun Z : Matrix k k ℂ ↦ Z p q) (hA i).1.eq
    simpa [Matrix.conjTranspose_apply] using h1.unique h2
  · have hquad : HasSum (fun i ↦ x.sum fun p xp ↦ x.sum fun q xq ↦ star xp * A i p q * xq)
        (x.sum fun p xp ↦ x.sum fun q xq ↦ star xp * B p q * xq) := by
      simp only [Finsupp.sum]
      exact hasSum_sum fun p _ ↦ hasSum_sum fun q _ ↦
        ((hsum p q).mul_left (star (x p))).mul_right (x q)
    have hre := hquad.mapL Complex.reCLM
    have him : HasSum (fun _ : ι ↦ (0 : ℝ))
        (x.sum fun p xp ↦ x.sum fun q xq ↦ star xp * B p q * xq).im :=
      (hquad.mapL Complex.imCLM).congr_fun fun i ↦ (Complex.nonneg_iff.mp ((hA i).2 x)).2
    rw [Complex.nonneg_iff]
    refine ⟨?_, (him.unique hasSum_zero).symm⟩
    have hre_eq : (x.sum fun p xp ↦ x.sum fun q xq ↦ star xp * B p q * xq).re =
        ∑' i, (x.sum fun p xp ↦ x.sum fun q xq ↦ star xp * A i p q * xq).re :=
      hre.tsum_eq.symm
    rw [hre_eq]
    exact tsum_nonneg fun i ↦ (Complex.nonneg_iff.mp ((hA i).2 x)).1

/-- Complete positivity of `reducedThermalChannel`: for every `n`, the amplified map
`\mathrm{id}_n \otimes \Phi` (`Matrix.idTensorMap (Fin n)`) preserves positive semidefiniteness. -/
theorem isPositiveMap_idTensorMap_reducedThermalChannel
    (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ) (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ)
    (n : ℕ) :
    Matrix.IsPositiveMap (Matrix.idTensorMap (Fin n) (reducedThermalChannel ψtot ηR V β)) := by
  intro M hM
  let Q : κ → κ → Matrix (Fin n × Fin d) (Fin n × Fin d) ℂ := fun r s ↦
    ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ thermalKrausBlock ψtot V r s) * M *
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ thermalKrausBlock ψtot V r s)ᴴ
  have hQ_apply (r s : κ) (p q : Fin n × Fin d) : Q r s p q =
      (thermalKrausBlock ψtot V r s * M.submatrix (p.1, ·) (q.1, ·) *
        (thermalKrausBlock ψtot V r s)ᴴ) p.2 q.2 := by
    rcases p with ⟨a, i⟩; rcases q with ⟨b, j⟩
    simp only [Q, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.submatrix_apply, Fintype.sum_prod_type]
    refine (Finset.sum_eq_single b (fun b' _ hb' ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [hb'.symm]) (by simp)).trans ?_
    simp only [↓reduceIte, one_mul]
    refine Finset.sum_congr rfl fun l _ ↦ congrArg (· * _) ?_
    exact (Finset.sum_eq_single a (fun a' _ ha' ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [ha'.symm]) (by simp)).trans (by simp)
  let S : κ → Matrix (Fin n × Fin d) (Fin n × Fin d) ℂ :=
    fun s ↦ Matrix.of fun p q ↦ ∑' r : κ, Q r s p q
  have hS_pos (s : κ) : (S s).PosSemidef :=
    posSemidef_of_entrywise_hasSum (A := fun r ↦ Q r s)
      (fun p q ↦ by
        have hlim : S s p q = ∑' r : κ,
            (thermalKrausBlock ψtot V r s * M.submatrix (p.1, ·) (q.1, ·) *
              (thermalKrausBlock ψtot V r s)ᴴ) p.2 q.2 :=
          tsum_congr fun r ↦ hQ_apply r s p q
        rw [hlim]
        exact (summable_kraus_sandwich_inner ψtot V
          (M.submatrix (p.1, ·) (q.1, ·)) s p.2 q.2).1.of_norm.hasSum.congr_fun
          fun r ↦ hQ_apply r s p q)
      (fun r ↦ hM.mul_mul_conjTranspose_same
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ thermalKrausBlock ψtot V r s))
  refine posSemidef_of_entrywise_hasSum (A := fun s ↦ reservoirGibbsWeight ηR β s • S s)
    (fun p q ↦ ?_) (fun s ↦ (hS_pos s).smul (reservoirGibbsWeight_nonneg ηR β s))
  rw [Matrix.idTensorMap_apply, reducedThermalChannel_apply]
  exact (summable_outer_kraus ψtot ηR V β
    (M.submatrix (p.1, ·) (q.1, ·)) p.2 q.2).hasSum.congr_fun fun s ↦ by
      simp only [S, Matrix.smul_apply, Matrix.of_apply, Complex.real_smul]
      exact congrArg _ (tsum_congr fun r ↦ hQ_apply r s p q)

/-- Complete positivity (`Matrix.IsCompletelyPositiveMap`) of `reducedThermalChannel`. -/
theorem isCompletelyPositiveMap_reducedThermalChannel
    (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ) (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) :
    Matrix.IsCompletelyPositiveMap (reducedThermalChannel ψtot ηR V β) :=
  fun n ↦ isPositiveMap_idTensorMap_reducedThermalChannel ψtot ηR V β n

/-- Positivity of `reducedThermalChannel`. -/
theorem isPositiveMap_reducedThermalChannel (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot)
    (ηR : κ → ℝ) (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) :
    Matrix.IsPositiveMap (reducedThermalChannel ψtot ηR V β) :=
  (isCompletelyPositiveMap_reducedThermalChannel ψtot ηR V β).isPositiveMap

/-- Conjugate-transpose equivariance `\Phi(X^*) = (\Phi(X))^*` of `reducedThermalChannel`. -/
@[simp]
theorem reducedThermalChannel_conjTranspose (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot)
    (ηR : κ → ℝ) (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    reducedThermalChannel ψtot ηR V β Xᴴ = (reducedThermalChannel ψtot ηR V β X)ᴴ :=
  (isPositiveMap_reducedThermalChannel ψtot ηR V β).isStarPreservingMap X

/-- Trace preservation of `reducedThermalChannel` under finite reservoir partition function. -/
theorem isTracePreservingMap_reducedThermalChannel [Nonempty κ]
    (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) {ηR : κ → ℝ} (V : H_tot ≃ₗᵢ[ℂ] H_tot) {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r))) :
    Matrix.IsTracePreservingMap (reducedThermalChannel ψtot ηR V β) := by
  classical
  intro X
  have hs_trace (s : κ) :
      (∑ i : Fin d, ∑' r : κ,
        (thermalKrausBlock ψtot V r s * X * (thermalKrausBlock ψtot V r s)ᴴ) i i) = X.trace := by
    have hinner_s (i : Fin d) :
        (∑' r : κ, (thermalKrausBlock ψtot V r s * X * (thermalKrausBlock ψtot V r s)ᴴ) i i) =
          ∑ k : Fin d, ∑ l : Fin d, X k l * ∑' r : κ,
            ⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ * star ⟪ψtot (i, r), V (ψtot (l, s))⟫_ℂ := by
      have hkl (k l : Fin d) := (summable_kraus_pair ψtot V i i k l s).1.of_norm
      have hexp (r : κ) :
          (thermalKrausBlock ψtot V r s * X * (thermalKrausBlock ψtot V r s)ᴴ) i i =
            ∑ k : Fin d, ∑ l : Fin d, X k l *
              (⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ * star ⟪ψtot (i, r), V (ψtot (l, s))⟫_ℂ) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, thermalKrausBlock_apply,
          Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      calc ∑' r : κ, (thermalKrausBlock ψtot V r s * X * (thermalKrausBlock ψtot V r s)ᴴ) i i
          = ∑' r : κ, ∑ k : Fin d, ∑ l : Fin d, X k l *
              (⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ * star ⟪ψtot (i, r), V (ψtot (l, s))⟫_ℂ) :=
            tsum_congr hexp
        _ = ∑ k : Fin d, ∑' r : κ, ∑ l : Fin d, X k l *
              (⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ * star ⟪ψtot (i, r), V (ψtot (l, s))⟫_ℂ) :=
            Summable.tsum_finsetSum fun k _ ↦ summable_sum fun l _ ↦ (hkl k l).mul_left (X k l)
        _ = _ := Finset.sum_congr rfl fun k _ ↦
            (Summable.tsum_finsetSum fun l _ ↦ (hkl k l).mul_left (X k l)).trans
              (Finset.sum_congr rfl fun l _ ↦ (hkl k l).tsum_mul_left (X k l))
    have horth (k l : Fin d) :
        (∑ i : Fin d, ∑' r : κ,
          ⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ * star ⟪ψtot (i, r), V (ψtot (l, s))⟫_ℂ) =
          if l = k then 1 else 0 := by
      have hparseval := ψtot.hasSum_inner_mul_inner (V (ψtot (l, s))) (V (ψtot (k, s)))
      rw [V.inner_map_map, orthonormal_iff_ite.mp ψtot.orthonormal] at hparseval
      have hfin : (∑' i : Fin d, ∑' r : κ,
          ⟪V (ψtot (l, s)), ψtot (i, r)⟫_ℂ * ⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ) =
          ∑ i : Fin d, ∑' r : κ,
            ⟪V (ψtot (l, s)), ψtot (i, r)⟫_ℂ * ⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ := tsum_fintype _
      have htsum := hparseval.tsum_eq
      rw [hparseval.summable.tsum_prod, hfin] at htsum
      refine (Finset.sum_congr rfl fun i _ ↦ tsum_congr fun r ↦ ?_).trans
        (htsum.trans (by by_cases hlk : l = k <;> simp [hlk]))
      rw [← inner_conj_symm (V (ψtot (l, s))), RCLike.star_def, mul_comm]
    calc ∑ i : Fin d, ∑' r : κ,
            (thermalKrausBlock ψtot V r s * X * (thermalKrausBlock ψtot V r s)ᴴ) i i
        = ∑ k : Fin d, ∑ l : Fin d, X k l * ∑ i : Fin d, ∑' r : κ,
            ⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ * star ⟪ψtot (i, r), V (ψtot (l, s))⟫_ℂ := by
          simp_rw [hinner_s]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
      _ = X.trace := by simp_rw [horth]; simp [Matrix.trace]
  change (∑ i : Fin d, reducedThermalChannel ψtot ηR V β X i i) = X.trace
  simp_rw [reducedThermalChannel_apply]
  rw [← Summable.tsum_finsetSum fun i _ ↦ summable_outer_kraus ψtot ηR V β X i i]
  simp_rw [← Finset.mul_sum, hs_trace, tsum_mul_right, ← Complex.ofReal_tsum,
    tsum_reservoirGibbsWeight hZ, Complex.ofReal_one, one_mul]

/-- `reducedThermalChannel` is a quantum channel (CPTP map) under finite reservoir partition
function. -/
theorem isQuantumChannel_reducedThermalChannel [Nonempty κ]
    (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) {ηR : κ → ℝ} (V : H_tot ≃ₗᵢ[ℂ] H_tot) {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r))) :
    Matrix.IsQuantumChannel (reducedThermalChannel ψtot ηR V β) :=
  ⟨isCompletelyPositiveMap_reducedThermalChannel ψtot ηR V β,
    isTracePreservingMap_reducedThermalChannel ψtot V hZ⟩

/-- Invariance of the system Gibbs state `systemGibbs ε β` under `reducedThermalChannel` when `V`
conserves total energy. -/
theorem reducedThermalChannel_systemGibbs [Nonempty κ] {ε : Fin d → ℝ} {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) :
    reducedThermalChannel ψtot ηR V β (systemGibbs ε β) = systemGibbs ε β := by
  classical
  have hsel := (isEnergyConservingUnitary_iff ε ηR ψtot V).mp hV
  let Zsys : ℝ := ∑ m : Fin d, Real.exp (-β * ε m)
  ext i j
  rw [reducedThermalChannel_apply_swap]
  have hr_eval (r : κ) :
      (∑' s : κ, (reservoirGibbsWeight ηR β s : ℂ) *
        (thermalKrausBlock ψtot V r s * systemGibbs ε β *
          (thermalKrausBlock ψtot V r s)ᴴ) i j) =
        ((Real.exp (-β * ε i) / Zsys : ℝ) : ℂ) * (reservoirGibbsWeight ηR β r : ℂ) *
          (if i = j then 1 else 0) := by
    have hterm_eq (s : κ) :
        (reservoirGibbsWeight ηR β s : ℂ) *
          (thermalKrausBlock ψtot V r s * systemGibbs ε β *
            (thermalKrausBlock ψtot V r s)ᴴ) i j =
          ((Real.exp (-β * ε i) / Zsys : ℝ) : ℂ) * (reservoirGibbsWeight ηR β r : ℂ) *
            ∑ k : Fin d, ⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ *
              star ⟪ψtot (j, r), V (ψtot (k, s))⟫_ℂ := by
      have hk_collapse : (thermalKrausBlock ψtot V r s * systemGibbs ε β *
          (thermalKrausBlock ψtot V r s)ᴴ) i j =
          ∑ k : Fin d, ((Real.exp (-β * ε k) / Zsys : ℝ) : ℂ) *
            (⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ * star ⟪ψtot (j, r), V (ψtot (k, s))⟫_ℂ) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, thermalKrausBlock_apply,
          systemGibbs_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte, Zsys]; ring
        · intro l _ hlk; simp [hlk]
        · simp
      rw [hk_collapse, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases he : ε i + ηR r = ε k + ηR s
      · have hreal : reservoirGibbsWeight ηR β s * (Real.exp (-β * ε k) / Zsys) =
            (Real.exp (-β * ε i) / Zsys) * reservoirGibbsWeight ηR β r := by
          simp only [reservoirGibbsWeight_apply]
          have hexp : Real.exp (-β * ηR s) * Real.exp (-β * ε k) =
              Real.exp (-β * ε i) * Real.exp (-β * ηR r) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1; linear_combination -β * he.symm
          calc (Real.exp (-β * ηR s) / reservoirPartition ηR β) * (Real.exp (-β * ε k) / Zsys)
              = (Real.exp (-β * ηR s) * Real.exp (-β * ε k)) /
                  (reservoirPartition ηR β * Zsys) := div_mul_div_comm _ _ _ _
            _ = (Real.exp (-β * ε i) * Real.exp (-β * ηR r)) /
                  (Zsys * reservoirPartition ηR β) := by rw [hexp, mul_comm Zsys]
            _ = _ := (div_mul_div_comm _ _ _ _).symm
        have hcoe := congrArg Complex.ofReal hreal
        simp only [Complex.ofReal_mul] at hcoe
        rw [← mul_assoc, hcoe, mul_assoc]
      · rw [hsel (i, r) (k, s) he]; simp
    simp_rw [hterm_eq, tsum_mul_left]; congr 1
    have hparseval := ψtot.hasSum_inner_mul_inner (V.symm (ψtot (i, r))) (V.symm (ψtot (j, r)))
    rw [V.symm.inner_map_map, orthonormal_iff_ite.mp ψtot.orthonormal] at hparseval
    have hfin : (∑' k : Fin d, ∑' s : κ,
        ⟪V.symm (ψtot (i, r)), ψtot (k, s)⟫_ℂ * ⟪ψtot (k, s), V.symm (ψtot (j, r))⟫_ℂ) =
        ∑ k : Fin d, ∑' s : κ,
          ⟪V.symm (ψtot (i, r)), ψtot (k, s)⟫_ℂ * ⟪ψtot (k, s), V.symm (ψtot (j, r))⟫_ℂ :=
      tsum_fintype _
    have htsum := hparseval.tsum_eq
    rw [hparseval.summable.tsum_prod, hfin] at htsum
    have h1 (k : Fin d) (s : κ) :
        ⟪V.symm (ψtot (i, r)), ψtot (k, s)⟫_ℂ = ⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ := by
      rw [← V.inner_map_map (V.symm (ψtot (i, r))), V.apply_symm_apply]
    have h2 (k : Fin d) (s : κ) :
        ⟪ψtot (k, s), V.symm (ψtot (j, r))⟫_ℂ = star ⟪ψtot (j, r), V (ψtot (k, s))⟫_ℂ := by
      rw [← V.inner_map_map (ψtot (k, s)) (V.symm (ψtot (j, r))), V.apply_symm_apply,
        ← inner_conj_symm, RCLike.star_def]
    have hrow_sum (k : Fin d) : Summable (fun s : κ ↦
        ⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ * star ⟪ψtot (j, r), V (ψtot (k, s))⟫_ℂ) :=
      ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hparseval.summable.norm).1 k
        |>.of_norm.congr fun s ↦ by rw [h1, h2]
    rw [Summable.tsum_finsetSum fun k _ ↦ hrow_sum k]
    exact (Finset.sum_congr rfl fun k _ ↦ tsum_congr fun s ↦ by rw [h1, h2]).trans
      (htsum.trans (by by_cases hij : i = j <;> simp [hij]))
  simp_rw [hr_eval]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one, tsum_mul_left, systemGibbs_apply, ← Complex.ofReal_tsum,
      tsum_reservoirGibbsWeight hZ, Complex.ofReal_one, Zsys]
  · simp [hij]

/-- Conjugate symmetry of the spectrum of `reducedThermalChannel`. -/
theorem star_mem_spectrum_reducedThermalChannel_iff
    (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ) (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ)
    (z : ℂ) :
    star z ∈ spectrum ℂ (reducedThermalChannel ψtot ηR V β) ↔
      z ∈ spectrum ℂ (reducedThermalChannel ψtot ηR V β) := by
  have himp (w : ℂ) (hw : w ∈ spectrum ℂ (reducedThermalChannel ψtot ηR V β)) :
      star w ∈ spectrum ℂ (reducedThermalChannel ψtot ηR V β) := by
    rw [← Module.End.hasEigenvalue_iff_mem_spectrum] at hw ⊢
    obtain ⟨X, hX⟩ := hw.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := Xᴴ) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff, reducedThermalChannel_conjTranspose, hX.apply_eq_smul,
        Matrix.conjTranspose_smul]
    · intro h0; exact hX.2 (by simpa using congrArg Matrix.conjTranspose h0)
  exact ⟨fun h ↦ by simpa using himp (star z) h, himp z⟩

private lemma mem_spectrum_adjointMap_of_mem_spectrum
    {Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    {z : ℂ} (hz : z ∈ spectrum ℂ Φ) : z ∈ spectrum ℂ (Matrix.adjointMap Φ) := by
  obtain ⟨X, hX⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hz).exists_hasEigenvector
  by_contra hnot
  obtain ⟨u, hu⟩ := spectrum.notMem_iff.mp hnot
  let Y : Matrix (Fin d) (Fin d) ℂ := (↑u⁻¹ : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)) Xᴴ
  have huY : z • Y - Matrix.adjointMap Φ Y = Xᴴ := by
    have h1 : (u : Module.End ℂ (Matrix (Fin d) (Fin d) ℂ)) Y = Xᴴ := by
      change (u * u⁻¹ : (Module.End ℂ _)ˣ).val Xᴴ = Xᴴ; simp
    rw [hu] at h1
    simpa [LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one] using h1
  have htr : (Xᴴ * X).trace = 0 := by
    rw [← huY, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_mul_adjointMap_eq, hX.apply_eq_smul,
      Matrix.mul_smul, Matrix.smul_mul, sub_self]
  exact hX.2 (Matrix.conjTranspose_mul_self_eq_zero.mp
    ((Matrix.posSemidef_conjTranspose_mul_self X).trace_eq_zero_iff.mp htr))

section SpectralRadiusBound

open scoped Matrix.Norms.L2Operator

private lemma norm_le_one_of_mem_spectrum_of_positive_tracePreserving
    {Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (hΦp : Matrix.IsPositiveMap Φ) (hΦt : Matrix.IsTracePreservingMap Φ)
    {z : ℂ} (hz : z ∈ spectrum ℂ Φ) : ‖z‖ ≤ 1 := by
  have hz' := mem_spectrum_adjointMap_of_mem_spectrum hz
  obtain ⟨W, hW⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hz').exists_hasEigenvector
  have hWpos : 0 < ‖W‖ := norm_pos_iff.mpr hW.2
  have hle : ‖z‖ * ‖W‖ ≤ 1 * ‖W‖ := by
    rw [one_mul, ← norm_smul, ← hW.apply_eq_smul]
    exact Matrix.l2_opNorm_map_le_of_isPositiveMap_isUnitalMap
      (Matrix.isPositiveMap_adjointMap_iff.mpr hΦp) (Matrix.isUnitalMap_adjointMap_iff.mpr hΦt) W
  exact le_of_mul_le_mul_right hle hWpos

end SpectralRadiusBound

/-- Closed unit-disk inclusion `\sigma(\Phi) \subseteq \{z \in \mathbb{C} : |z| \le 1\}` for the
spectrum of `reducedThermalChannel`. -/
theorem norm_le_one_of_mem_spectrum_reducedThermalChannel [Nonempty κ]
    (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) {ηR : κ → ℝ} (V : H_tot ≃ₗᵢ[ℂ] H_tot) {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    {z : ℂ} (hz : z ∈ spectrum ℂ (reducedThermalChannel ψtot ηR V β)) :
    ‖z‖ ≤ 1 :=
  norm_le_one_of_mem_spectrum_of_positive_tracePreserving
    (isPositiveMap_reducedThermalChannel ψtot ηR V β)
    (isTracePreservingMap_reducedThermalChannel ψtot V hZ) hz

/-- Peripheral eigenvalue `1 \in \sigma(\Phi)` for an energy-conserving `reducedThermalChannel` on
a nonempty system. -/
theorem one_mem_spectrum_reducedThermalChannel [NeZero d] [Nonempty κ] {ε : Fin d → ℝ}
    {ηR : κ → ℝ} {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) :
    (1 : ℂ) ∈ spectrum ℂ (reducedThermalChannel ψtot ηR V β) := by
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum]
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := systemGibbs ε β) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff, one_smul]
    exact reducedThermalChannel_systemGibbs hZ hV
  · intro h0
    have htr := (isDensityMatrix_systemGibbs ε β).trace
    rw [h0, Matrix.trace_zero] at htr
    exact zero_ne_one htr

end BipartiteChannel

/-! ### 2. Diagonal/Off-Diagonal Decomposition and Bohr-Frequency Reduction -/

section BohrReduction

variable {d : ℕ} {κ H_tot : Type*} [NormedAddCommGroup H_tot] [InnerProductSpace ℂ H_tot]

/-- Subspace `\mathcal{D}` of `d × d` complex matrices that are diagonal in the system energy
eigenbasis. -/
def diagSubspace (d : ℕ) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) where
  carrier := {X | ∀ j k : Fin d, j ≠ k → X j k = 0}
  add_mem' hX hY j k hjk := by simp [hX j k hjk, hY j k hjk]
  zero_mem' _ _ _ := rfl
  smul_mem' _ _ hX j k hjk := by simp [hX j k hjk]

theorem diagSubspace_def (d : ℕ) :
    (diagSubspace d : Set (Matrix (Fin d) (Fin d) ℂ)) =
      {X | ∀ j k : Fin d, j ≠ k → X j k = 0} := by rfl

@[simp, grind =]
theorem mem_diagSubspace_iff {X : Matrix (Fin d) (Fin d) ℂ} :
    X ∈ diagSubspace d ↔ ∀ j k : Fin d, j ≠ k → X j k = 0 := by rfl

/-- Subspace `\mathcal{O}` of `d × d` complex matrices with vanishing diagonal in the system
energy eigenbasis. -/
def offDiagSubspace (d : ℕ) : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) where
  carrier := {X | ∀ j : Fin d, X j j = 0}
  add_mem' hX hY j := by simp [hX j, hY j]
  zero_mem' _ := rfl
  smul_mem' _ _ hX j := by simp [hX j]

theorem offDiagSubspace_def (d : ℕ) :
    (offDiagSubspace d : Set (Matrix (Fin d) (Fin d) ℂ)) =
      {X | ∀ j : Fin d, X j j = 0} := by rfl

@[simp, grind =]
theorem mem_offDiagSubspace_iff {X : Matrix (Fin d) (Fin d) ℂ} :
    X ∈ offDiagSubspace d ↔ ∀ j : Fin d, X j j = 0 := by rfl

/-- Direct-sum decomposition `\mathcal{B}(\mathcal{H}) = \mathcal{D} \oplus \mathcal{O}`. -/
theorem isCompl_diagSubspace_offDiagSubspace (d : ℕ) :
    IsCompl (diagSubspace d) (offDiagSubspace d) := by
  refine ⟨disjoint_iff.mpr (Submodule.eq_bot_iff _ |>.mpr fun X ⟨hD, hO⟩ ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun X _ ↦ ?_)⟩
  · ext j k; by_cases hjk : j = k
    · subst hjk; exact hO j
    · exact hD j k hjk
  · refine Submodule.mem_sup.mpr ⟨Matrix.diagonal fun j ↦ X j j, ?_,
      X - Matrix.diagonal fun j ↦ X j j, ?_, add_sub_cancel _ _⟩
    · intro j k hjk; simp [hjk]
    · intro j; simp

/-- Hilbert–Schmidt orthogonality `\mathrm{Tr}(X^* Y) = 0` between `diagSubspace d` and
`offDiagSubspace d`. -/
theorem trace_conjTranspose_mul_eq_zero_of_diag_offDiag
    {X Y : Matrix (Fin d) (Fin d) ℂ} (hX : X ∈ diagSubspace d) (hY : Y ∈ offDiagSubspace d) :
    (Xᴴ * Y).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hkj : k = j
  · subst hkj; simp [hY k]
  · simp [hX k j hkj]

/-- Unitary system time evolution `\mathcal{U}_t(X) = e^{-i t H} X e^{i t H}`. -/
def hamiltonianEvolution (ε : Fin d → ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun X :=
    Matrix.diagonal (fun j ↦ Complex.exp (-Complex.I * t * ε j)) * X *
      Matrix.diagonal (fun j ↦ Complex.exp (Complex.I * t * ε j))
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

theorem hamiltonianEvolution_def (ε : Fin d → ℝ) (t : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    hamiltonianEvolution ε t X =
      Matrix.diagonal (fun j ↦ Complex.exp (-Complex.I * t * ε j)) * X *
        Matrix.diagonal (fun j ↦ Complex.exp (Complex.I * t * ε j)) := by rfl

@[simp, grind =]
theorem hamiltonianEvolution_apply (ε : Fin d → ℝ) (t : ℝ) (X : Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin d) :
    hamiltonianEvolution ε t X i j =
      Complex.exp (-Complex.I * t * ε i) * X i j * Complex.exp (Complex.I * t * ε j) := by
  simp [hamiltonianEvolution_def, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- System Hamiltonian commutator superoperator `\mathcal{L}(X) = [H, X] = H X - X H`. -/
def hamiltonianCommutator (ε : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun X := systemHamiltonianMatrix ε * X - X * systemHamiltonianMatrix ε
  map_add' X Y := by noncomm_ring
  map_smul' c X := by simp [smul_sub]

theorem hamiltonianCommutator_def (ε : Fin d → ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    hamiltonianCommutator ε X = systemHamiltonianMatrix ε * X - X * systemHamiltonianMatrix ε := by
  rfl

@[simp, grind =]
theorem hamiltonianCommutator_apply (ε : Fin d → ℝ) (X : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    hamiltonianCommutator ε X i j = ((ε i - ε j : ℝ) : ℂ) * X i j := by
  rw [hamiltonianCommutator_def, systemHamiltonianMatrix_def, Matrix.sub_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  push_cast; ring

/-- Time-evolution covariance `\Phi(\mathcal{U}_t(X)) = \mathcal{U}_t(\Phi(X))` of
`reducedThermalChannel` under energy conservation. -/
theorem reducedThermalChannel_hamiltonianEvolution {ε : Fin d → ℝ} {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot}
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) (β t : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    reducedThermalChannel ψtot ηR V β (hamiltonianEvolution ε t X) =
      hamiltonianEvolution ε t (reducedThermalChannel ψtot ηR V β X) := by
  have hsel := (isEnergyConservingUnitary_iff ε ηR ψtot V).mp hV
  ext i j
  rw [reducedThermalChannel_apply, hamiltonianEvolution_apply, reducedThermalChannel_apply]
  let c : ℂ := Complex.exp (-Complex.I * t * ε i) * Complex.exp (Complex.I * t * ε j)
  have hmul : Complex.exp (-Complex.I * t * ε i) *
      (∑' s : κ, (reservoirGibbsWeight ηR β s : ℂ) *
        ∑' r : κ, (thermalKrausBlock ψtot V r s * X * (thermalKrausBlock ψtot V r s)ᴴ) i j) *
      Complex.exp (Complex.I * t * ε j) =
      c * ∑' s : κ, (reservoirGibbsWeight ηR β s : ℂ) *
        ∑' r : κ, (thermalKrausBlock ψtot V r s * X * (thermalKrausBlock ψtot V r s)ᴴ) i j := by
    dsimp [c]; ring
  rw [hmul, ← (summable_outer_kraus ψtot ηR V β X i j).tsum_mul_left]
  refine tsum_congr fun s ↦ ?_
  rw [← mul_left_comm (reservoirGibbsWeight ηR β s : ℂ),
    ← ((summable_kraus_sandwich_inner ψtot V X s i j).1.of_norm).tsum_mul_left]
  congr 1; refine tsum_congr fun r ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, thermalKrausBlock_apply,
    hamiltonianEvolution_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hik : ε i + ηR r = ε k + ηR s
  · by_cases hjl : ε j + ηR r = ε l + ηR s
    · have hexp : Complex.exp (-Complex.I * t * ε k) * Complex.exp (Complex.I * t * ε l) = c := by
        have hdiff : (ε k - ε l : ℂ) = (ε i - ε j : ℂ) := by
          exact_mod_cast (by linarith : ε k - ε l = ε i - ε j)
        dsimp [c]; rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; linear_combination (-Complex.I * (t : ℂ)) * hdiff
      calc ⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ *
            (Complex.exp (-Complex.I * t * ε k) * X k l * Complex.exp (Complex.I * t * ε l)) *
            star ⟪ψtot (j, r), V (ψtot (l, s))⟫_ℂ
          = (Complex.exp (-Complex.I * t * ε k) * Complex.exp (Complex.I * t * ε l)) *
              (⟪ψtot (i, r), V (ψtot (k, s))⟫_ℂ * X k l *
                star ⟪ψtot (j, r), V (ψtot (l, s))⟫_ℂ) := by ring
        _ = _ := by rw [hexp]
    · rw [hsel (j, r) (l, s) hjl]; simp
  · rw [hsel (i, r) (k, s) hik]; simp

/-- Commutator covariance `\Phi([H, X]) = [H, \Phi(X)]` of `reducedThermalChannel` under energy
conservation. -/
theorem reducedThermalChannel_hamiltonianCommutator {ε : Fin d → ℝ} {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot}
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) (β : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    reducedThermalChannel ψtot ηR V β (hamiltonianCommutator ε X) =
      hamiltonianCommutator ε (reducedThermalChannel ψtot ηR V β X) := by
  have hsel := (isEnergyConservingUnitary_iff ε ηR ψtot V).mp hV
  ext i j
  rw [reducedThermalChannel_apply, hamiltonianCommutator_apply, reducedThermalChannel_apply,
    ← (summable_outer_kraus ψtot ηR V β X i j).tsum_mul_left]
  refine tsum_congr fun s ↦ ?_
  rw [← mul_left_comm (reservoirGibbsWeight ηR β s : ℂ),
    ← ((summable_kraus_sandwich_inner ψtot V X s i j).1.of_norm).tsum_mul_left]
  congr 1; refine tsum_congr fun r ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, thermalKrausBlock_apply,
    hamiltonianCommutator_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hik : ε i + ηR r = ε k + ηR s
  · by_cases hjl : ε j + ηR r = ε l + ηR s
    · have hdiff : ((ε k - ε l : ℝ) : ℂ) = ((ε i - ε j : ℝ) : ℂ) := by
        exact_mod_cast (by linarith : ε k - ε l = ε i - ε j)
      rw [hdiff]; ring
    · rw [hsel (j, r) (l, s) hjl]; simp
  · rw [hsel (i, r) (k, s) hik]; simp

private lemma reducedThermalChannel_single_eq_zero_of_bohr_ne {ε : Fin d → ℝ} {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot}
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) (β : ℝ) {i j k l : Fin d}
    (hne : ε i - ε j ≠ ε k - ε l) :
    reducedThermalChannel ψtot ηR V β (Matrix.single k l 1) i j = 0 := by
  have hcomm_mat : hamiltonianCommutator ε (Matrix.single k l (1 : ℂ)) =
      ((ε k - ε l : ℝ) : ℂ) • Matrix.single k l (1 : ℂ) := by
    ext a b
    rw [hamiltonianCommutator_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    split_ifs with hab
    · rcases hab with ⟨rfl, rfl⟩; ring
    · simp
  have hcov := congrArg (fun Z : Matrix (Fin d) (Fin d) ℂ ↦ Z i j)
    (reducedThermalChannel_hamiltonianCommutator hV β (Matrix.single k l 1))
  rw [hcomm_mat, map_smul, Matrix.smul_apply, smul_eq_mul, hamiltonianCommutator_apply] at hcov
  have hsub : (((ε i - ε j) - (ε k - ε l) : ℝ) : ℂ) *
      reducedThermalChannel ψtot ηR V β (Matrix.single k l 1) i j = 0 := by
    push_cast at hcov ⊢; linear_combination -hcov
  exact (mul_eq_zero.mp hsub).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))

/-- If all system eigenvalues `\varepsilon_j` are simple (`Function.Injective ε`) and `V` is
energy-conserving, `reducedThermalChannel` leaves `diagSubspace d` invariant. -/
theorem diagSubspace_invariant_reducedThermalChannel {ε : Fin d → ℝ} (hε : Function.Injective ε)
    {ηR : κ → ℝ} {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot}
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) (β : ℝ) :
    ∀ X ∈ diagSubspace d, reducedThermalChannel ψtot ηR V β X ∈ diagSubspace d := by
  intro X hX i j hij
  rw [matrix_eq_sum_single X, map_sum, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [map_sum, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hkl : k = l
  · subst hkl
    rw [map_smul, Matrix.smul_apply, smul_eq_mul,
      reducedThermalChannel_single_eq_zero_of_bohr_ne hV β
        (by rw [sub_self]; exact sub_ne_zero.mpr fun h ↦ hij (hε h)), mul_zero]
  · rw [hX k l hkl, zero_smul, map_zero, Matrix.zero_apply]

/-- If all system eigenvalues `\varepsilon_j` are simple (`Function.Injective ε`) and `V` is
energy-conserving, `reducedThermalChannel` leaves `offDiagSubspace d` invariant. -/
theorem offDiagSubspace_invariant_reducedThermalChannel {ε : Fin d → ℝ}
    (hε : Function.Injective ε) {ηR : κ → ℝ} {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot}
    {V : H_tot ≃ₗᵢ[ℂ] H_tot} (hV : IsEnergyConservingUnitary ε ηR ψtot V) (β : ℝ) :
    ∀ X ∈ offDiagSubspace d, reducedThermalChannel ψtot ηR V β X ∈ offDiagSubspace d := by
  intro X hX i
  rw [matrix_eq_sum_single X, map_sum, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [map_sum, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hkl : k = l
  · subst hkl; rw [hX k, zero_smul, map_zero, Matrix.zero_apply]
  · rw [map_smul, Matrix.smul_apply, smul_eq_mul,
      reducedThermalChannel_single_eq_zero_of_bohr_ne hV β
        (by rw [sub_self]; exact (sub_ne_zero.mpr fun h ↦ hkl (hε h)).symm), mul_zero]

/-- Nondegeneracy condition on nonzero Bohr transition frequencies: for `i ≠ j` and `k ≠ l`,
`\varepsilon_i - \varepsilon_j = \varepsilon_k - \varepsilon_l` implies `(i, j) = (k, l)`. -/
def HasDistinctNonzeroBohrEnergies (ε : Fin d → ℝ) : Prop :=
  ∀ i j k l : Fin d, i ≠ j → k ≠ l → ε i - ε j = ε k - ε l → i = k ∧ j = l

theorem hasDistinctNonzeroBohrEnergies_def (ε : Fin d → ℝ) :
    HasDistinctNonzeroBohrEnergies ε =
      ∀ i j k l : Fin d, i ≠ j → k ≠ l → ε i - ε j = ε k - ε l → i = k ∧ j = l := by rfl

@[simp, grind =]
theorem hasDistinctNonzeroBohrEnergies_iff {ε : Fin d → ℝ} :
    HasDistinctNonzeroBohrEnergies ε ↔
      ∀ i j k l : Fin d, i ≠ j → k ≠ l → ε i - ε j = ε k - ε l → i = k ∧ j = l := by rfl

/-- Concrete two-level witness (`\varepsilon = (0, 1)`) for `HasDistinctNonzeroBohrEnergies`. -/
theorem hasDistinctNonzeroBohrEnergies_finTwo :
    HasDistinctNonzeroBohrEnergies (![0, 1] : Fin 2 → ℝ) := by
  let f : Fin 2 → ℤ := fun i ↦ if i = 0 then 0 else 1
  have hz : ∀ i j k l : Fin 2, i ≠ j → k ≠ l → f i - f j = f k - f l → i = k ∧ j = l := by
    decide
  have hcoe : ∀ x : Fin 2, (![0, 1] : Fin 2 → ℝ) x = (f x : ℝ) := fun x ↦ by
    fin_cases x <;> simp [f]
  intro i j k l hij hkl heq
  apply hz i j k l hij hkl
  exact Int.cast_injective (α := ℝ) (by simpa only [Int.cast_sub, ← hcoe] using heq)

/-- Concrete three-level witness (`\varepsilon = (0, 1/2, 2)`, as in `finThree_commensurate_spec`)
whose six nonzero Bohr frequencies `\pm 1/2, \pm 3/2, \pm 2` are pairwise distinct. -/
theorem hasDistinctNonzeroBohrEnergies_finThree :
    HasDistinctNonzeroBohrEnergies (![0, 1 / 2, 2] : Fin 3 → ℝ) := by
  let f : Fin 3 → ℤ := fun i ↦ if i = 0 then 0 else if i = 1 then 1 else 4
  have hz : ∀ i j k l : Fin 3, i ≠ j → k ≠ l → f i - f j = f k - f l → i = k ∧ j = l := by
    decide
  have hcoe : ∀ x : Fin 3, 2 * (![0, 1 / 2, 2] : Fin 3 → ℝ) x = (f x : ℝ) := fun x ↦ by
    fin_cases x <;> norm_num [f]
  intro i j k l hij hkl heq
  apply hz i j k l hij hkl
  have h2 : (2 : ℝ) * ((![0, 1 / 2, 2] : Fin 3 → ℝ) i - (![0, 1 / 2, 2] : Fin 3 → ℝ) j) =
      2 * ((![0, 1 / 2, 2] : Fin 3 → ℝ) k - (![0, 1 / 2, 2] : Fin 3 → ℝ) l) :=
    congrArg (2 * ·) heq
  simp only [mul_sub, hcoe] at h2
  exact Int.cast_injective (α := ℝ) (by simpa only [Int.cast_sub] using h2)

/-- Off-diagonal coherence multiplier `z_{j,k} = \langle \psi_j | \Phi(|\psi_j\rangle\langle\psi_k|)
| \psi_k \rangle` of `reducedThermalChannel`. -/
def coherenceEigenvalue (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) (j k : Fin d) : ℂ :=
  reducedThermalChannel ψtot ηR V β (Matrix.single j k 1) j k

theorem coherenceEigenvalue_def (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) (j k : Fin d) :
    coherenceEigenvalue ψtot ηR V β j k =
      reducedThermalChannel ψtot ηR V β (Matrix.single j k 1) j k := by rfl

/-- Explicit Kraus-series expansion of `coherenceEigenvalue`. -/
theorem coherenceEigenvalue_eq_tsum (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) (j k : Fin d) :
    coherenceEigenvalue ψtot ηR V β j k =
      ∑' s : κ, (reservoirGibbsWeight ηR β s : ℂ) *
        ∑' r : κ, ⟪ψtot (j, r), V (ψtot (j, s))⟫_ℂ * star ⟪ψtot (k, r), V (ψtot (k, s))⟫_ℂ := by
  rw [coherenceEigenvalue_def, reducedThermalChannel_apply]
  exact tsum_congr fun s ↦ congrArg _
    (tsum_congr fun r ↦ thermalKrausBlock_single_sandwich_apply ψtot V r s j k j k)

/-- Conjugate symmetry `z_{j,k} = \overline{z_{k,j}}` of `coherenceEigenvalue`. -/
theorem coherenceEigenvalue_eq_star_swap (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) (j k : Fin d) :
    coherenceEigenvalue ψtot ηR V β j k = star (coherenceEigenvalue ψtot ηR V β k j) := by
  have hsingle : (Matrix.single k j (1 : ℂ))ᴴ = Matrix.single j k (1 : ℂ) := by
    ext a b; simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
  rw [coherenceEigenvalue_def, ← hsingle, reducedThermalChannel_conjTranspose,
    Matrix.conjTranspose_apply, ← coherenceEigenvalue_def]

/-- Under simple system energies and distinct nonzero Bohr energies, every off-diagonal matrix unit
`|\psi_j\rangle\langle\psi_k|` (`j \neq k`) is an eigenvector of `reducedThermalChannel` with
eigenvalue `coherenceEigenvalue ψtot ηR V β j k`. -/
theorem reducedThermalChannel_single_eq_smul {ε : Fin d → ℝ} (hε : Function.Injective ε)
    (hBohr : HasDistinctNonzeroBohrEnergies ε) {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot}
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) (β : ℝ) {j k : Fin d} (hjk : j ≠ k) :
    reducedThermalChannel ψtot ηR V β (Matrix.single j k 1) =
      coherenceEigenvalue ψtot ηR V β j k • Matrix.single j k 1 := by
  ext a b
  by_cases hab : j = a ∧ k = b
  · rcases hab with ⟨rfl, rfl⟩; simp [coherenceEigenvalue_def]
  · rw [Matrix.smul_apply, Matrix.single_apply, ite_eq_right_iff.mpr fun h ↦ (hab h).elim,
      smul_zero]
    refine reducedThermalChannel_single_eq_zero_of_bohr_ne hV β fun heq ↦ ?_
    by_cases hab_eq : a = b
    · subst hab_eq; rw [sub_self] at heq; exact hjk (hε (sub_eq_zero.mp heq.symm))
    · obtain ⟨rfl, rfl⟩ := hBohr a b j k hab_eq hjk heq
      exact hab ⟨rfl, rfl⟩

/-- Under simple system energies, distinct nonzero Bohr energies, and finite reservoir partition
function, `‖coherenceEigenvalue ψtot ηR V β j k‖ ≤ 1` for `j ≠ k`. -/
theorem norm_coherenceEigenvalue_le_one [Nonempty κ] {ε : Fin d → ℝ}
    (hε : Function.Injective ε) (hBohr : HasDistinctNonzeroBohrEnergies ε) {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) {j k : Fin d} (hjk : j ≠ k) :
    ‖coherenceEigenvalue ψtot ηR V β j k‖ ≤ 1 := by
  refine norm_le_one_of_mem_spectrum_reducedThermalChannel ψtot V hZ ?_
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum]
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := Matrix.single j k (1 : ℂ)) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    exact reducedThermalChannel_single_eq_smul hε hBohr hV β hjk
  · intro h0; simpa using congrArg (fun Z : Matrix (Fin d) (Fin d) ℂ ↦ Z j k) h0

end BohrReduction

/-! ### 3. Associated Stochastic Matrix on Energy Populations -/

section StochasticMatrix

variable {d : ℕ} {κ H_tot : Type*} [NormedAddCommGroup H_tot] [InnerProductSpace ℂ H_tot]

/-- Associated real transition matrix `G` of `reducedThermalChannel` on energy eigenstates, with
entries `G_{j,j'} = \mathrm{Re}([\Phi(|\psi_{j'}\rangle\langle\psi_{j'}|)]_{j,j})`. -/
def channelStochasticMatrix (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j j' ↦
    RCLike.re (reducedThermalChannel ψtot ηR V β (Matrix.single j' j' 1) j j)

theorem channelStochasticMatrix_def (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) :
    channelStochasticMatrix ψtot ηR V β =
      Matrix.of fun j j' ↦
        RCLike.re (reducedThermalChannel ψtot ηR V β (Matrix.single j' j' 1) j j) := by rfl

@[simp, grind =]
theorem channelStochasticMatrix_apply (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) (j j' : Fin d) :
    channelStochasticMatrix ψtot ηR V β j j' =
      RCLike.re (reducedThermalChannel ψtot ηR V β (Matrix.single j' j' 1) j j) := by rfl

private lemma reducedThermalChannel_single_diag_eq (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot)
    (ηR : κ → ℝ) (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) (j j' : Fin d) :
    reducedThermalChannel ψtot ηR V β (Matrix.single j' j' 1) j j =
      ((∑' s : κ, reservoirGibbsWeight ηR β s *
        ∑' r : κ, ‖⟪ψtot (j, r), V (ψtot (j', s))⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [reducedThermalChannel_apply, Complex.ofReal_tsum]
  refine tsum_congr fun s ↦ ?_
  rw [Complex.ofReal_mul, Complex.ofReal_tsum]
  congr 1; refine tsum_congr fun r ↦ ?_
  rw [thermalKrausBlock_single_sandwich_apply, RCLike.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

/-- Explicit transition-probability series formula
`G_{j,j'} = \sum_s \frac{e^{-\beta \eta_s}}{Z_{\beta,\mathrm{R}}} \sum_r |V_{jr, j's}|^2`. -/
theorem channelStochasticMatrix_eq_tsum (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) (j j' : Fin d) :
    channelStochasticMatrix ψtot ηR V β j j' =
      ∑' s : κ, reservoirGibbsWeight ηR β s *
        ∑' r : κ, ‖⟪ψtot (j, r), V (ψtot (j', s))⟫_ℂ‖ ^ 2 := by
  rw [channelStochasticMatrix_apply, reducedThermalChannel_single_diag_eq]
  exact Complex.ofReal_re _

/-- Real-valuedness of the diagonal matrix-unit entries of `reducedThermalChannel`. -/
theorem coe_channelStochasticMatrix_apply (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) (j j' : Fin d) :
    (channelStochasticMatrix ψtot ηR V β j j' : ℂ) =
      reducedThermalChannel ψtot ηR V β (Matrix.single j' j' 1) j j := by
  rw [channelStochasticMatrix_eq_tsum, reducedThermalChannel_single_diag_eq]

/-- Nonnegativity of all entries of `channelStochasticMatrix`. -/
theorem channelStochasticMatrix_nonneg (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) (ηR : κ → ℝ)
    (V : H_tot ≃ₗᵢ[ℂ] H_tot) (β : ℝ) (j j' : Fin d) :
    0 ≤ channelStochasticMatrix ψtot ηR V β j j' := by
  rw [channelStochasticMatrix_eq_tsum]
  exact tsum_nonneg fun s ↦ mul_nonneg (reservoirGibbsWeight_nonneg ηR β s)
    (tsum_nonneg fun _ ↦ sq_nonneg _)

/-- Column-stochasticity `\sum_j G_{j,j'} = 1` of `channelStochasticMatrix`. -/
theorem sum_channelStochasticMatrix_col [Nonempty κ]
    (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) {ηR : κ → ℝ} (V : H_tot ≃ₗᵢ[ℂ] H_tot) {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r))) (j' : Fin d) :
    ∑ j : Fin d, channelStochasticMatrix ψtot ηR V β j j' = 1 := by
  have htr := isTracePreservingMap_reducedThermalChannel ψtot V hZ (Matrix.single j' j' (1 : ℂ))
  have hre := congrArg RCLike.re (htr.trans (by simp [Matrix.trace] :
    (Matrix.single j' j' (1 : ℂ)).trace = 1))
  simpa [Matrix.trace, map_sum] using hre

/-- Constant-one fixed vector `G^{\mathsf{T}} \mathbf{1} = \mathbf{1}` of the transposed stochastic
matrix. -/
theorem transpose_channelStochasticMatrix_mulVec_one [Nonempty κ]
    (ψtot : HilbertBasis (Fin d × κ) ℂ H_tot) {ηR : κ → ℝ} (V : H_tot ≃ₗᵢ[ℂ] H_tot) {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r))) :
    (channelStochasticMatrix ψtot ηR V β)ᵀ *ᵥ (fun _ : Fin d ↦ (1 : ℝ)) =
      fun _ : Fin d ↦ (1 : ℝ) := by
  ext j'; simpa [Matrix.mulVec, dotProduct] using sum_channelStochasticMatrix_col ψtot V hZ j'

/-- Gibbs-population invariance `G v_\beta = v_\beta` of `channelStochasticMatrix` under energy
conservation. -/
theorem channelStochasticMatrix_mulVec_population_systemGibbs [Nonempty κ] {ε : Fin d → ℝ}
    {ηR : κ → ℝ} {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot} {β : ℝ}
    (hZ : Summable (fun r : κ ↦ Real.exp (-β * ηR r)))
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) :
    channelStochasticMatrix ψtot ηR V β *ᵥ population (systemGibbs ε β) =
      population (systemGibbs ε β) := by
  let p : Fin d → ℝ := population (systemGibbs ε β)
  have hdecomp : systemGibbs ε β =
      ∑ j' : Fin d, (p j' : ℂ) • Matrix.single j' j' (1 : ℂ) := by
    conv_lhs => rw [matrix_eq_sum_single (systemGibbs ε β)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [p, systemGibbs_apply, ↓reduceIte, population_systemGibbs]
    · intro j' _ hji; simp [systemGibbs_apply, hji.symm]
    · simp
  ext j
  have hinv := congrArg (fun Z : Matrix (Fin d) (Fin d) ℂ ↦ Z j j)
    (reducedThermalChannel_systemGibbs hZ hV)
  conv_lhs at hinv => rw [hdecomp]
  rw [map_sum, Matrix.sum_apply] at hinv
  have hlhs : (∑ x : Fin d, reducedThermalChannel ψtot ηR V β
      ((p x : ℂ) • Matrix.single x x (1 : ℂ)) j j) =
      ((∑ x : Fin d, channelStochasticMatrix ψtot ηR V β j x * p x : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, ← coe_channelStochasticMatrix_apply,
      Complex.ofReal_mul, mul_comm]
  rw [hlhs] at hinv
  have hre := congrArg RCLike.re hinv
  rw [RCLike.re_eq_complex_re, Complex.ofReal_re] at hre
  simpa [Matrix.mulVec, dotProduct, p, population_def] using hre

/-- Representation of `reducedThermalChannel` on diagonal matrices by `channelStochasticMatrix`. -/
theorem reducedThermalChannel_diagonal {ε : Fin d → ℝ} (hε : Function.Injective ε) {ηR : κ → ℝ}
    {ψtot : HilbertBasis (Fin d × κ) ℂ H_tot} {V : H_tot ≃ₗᵢ[ℂ] H_tot}
    (hV : IsEnergyConservingUnitary ε ηR ψtot V) (β : ℝ) (v : Fin d → ℂ) :
    reducedThermalChannel ψtot ηR V β (Matrix.diagonal v) =
      Matrix.diagonal ((channelStochasticMatrix ψtot ηR V β).map Complex.ofReal *ᵥ v) := by
  have hdiag_mem : Matrix.diagonal v ∈ diagSubspace d := fun a b hab ↦ by simp [hab]
  have hinv := diagSubspace_invariant_reducedThermalChannel hε hV β (Matrix.diagonal v) hdiag_mem
  have hv_sum : Matrix.diagonal v = ∑ j' : Fin d, v j' • Matrix.single j' j' (1 : ℂ) := by
    conv_lhs => rw [matrix_eq_sum_single (Matrix.diagonal v)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j' _ hji; simp [hji.symm]
    · simp
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [hv_sum, map_sum, Matrix.sum_apply, Matrix.diagonal_apply_eq]
    simp only [map_smul, Matrix.smul_apply, smul_eq_mul, ← coe_channelStochasticMatrix_apply,
      Matrix.mulVec, dotProduct, Matrix.map_apply, mul_comm]
  · rw [hinv i j hij, Matrix.diagonal_apply_ne _ hij]

end StochasticMatrix

end Papers.arxiv_2606_31969

end
