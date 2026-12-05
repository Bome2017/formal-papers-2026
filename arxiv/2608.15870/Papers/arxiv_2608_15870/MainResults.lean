module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artus Krohn-Grimberghe, "A certified lower
   bound on the quantum-capacity threshold of the depolarizing channel", arXiv:2608.15870,
   https://arxiv.org/abs/2608.15870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15870.BlockFormula
public import Papers.arxiv_2608_15870.Soundness

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Certificate Soundness, Confinement, Separation, and Capacity Threshold (Theorems 5 & 6)

This module establishes the end-to-end verification soundness theorem and the main results of
arXiv:2608.15870:

- **Exact-arithmetic spectral and endpoint certificates** (`SpectralCertificate`,
  `EndpointCertificate`, `spectralCertificate_entropy_bounds`,
  `endpointCertificate_coherentInfo_bounds`, `endpointCertificate_pos`,
  `endpointCertificate_neg`): formalizes the full verification chain of Section 5 and
  Appendices A–C and E without floating-point assumptions.
- **Theorem 5 (`thm:confinement`)**: `confinement_and_separation_general`,
  `confinement_and_separation` (at `n = 45` with exact rational brackets `4057/62500`,
  `16229/250000`, `16239/250000`, `203/3125` and separation `> 1/25000`), and the
  certificate-driven form `confinement_and_separation_of_certificates`.
- **Corollary 6 (`cor:threshold`)**: `threshold_lower_bound_general`, `threshold_lower_bound`
  (`Q(𝒟_p) ≥ f_A(p) / 45 > 0` for all `p ∈ [0, 16239/250000]`), and
  `threshold_lower_bound_of_certificate`.
- **Unconditional non-degenerate ground witnesses** (`witness_endpointCertificate_bell`,
  `witness_confinement_and_separation`): concrete quantum-state instantiations certifying joint
  non-vacuity of the certificate and confinement/threshold theorems under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_15870

open Matrix
open scoped ComplexOrder

/-! ### Exact-arithmetic spectral and endpoint certificate soundness -/

/-- A verified spectral enclosure record for an exact Hermitian matrix `C` (Appendices A–C),
recording the fenced hints (`center`, `basis`), Frobenius/Gram/transform bounds, disjoint inflated
Gershgorin spectral components, and directed von Neumann entropy bounds. -/
structure SpectralCertificate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (κ : Type*) [Fintype κ] where
  /-- Rounded Hermitian center matrix `B`. -/
  center : Matrix ι ι ℂ
  /-- Candidate approximate eigenbasis `V`. -/
  basis : Matrix ι ι ℂ
  /-- Upper bound `M` on `‖C - B‖_F`. -/
  centerErr : ℝ
  /-- Upper bound `δ < 1` on the Gram defect `‖Vᴴ V - I‖_F`. -/
  gramDefect : ℝ
  /-- Row-wise upper bounds `s_i` on off-diagonal `ℓ¹` sums of `Vᴴ B V`. -/
  rowOffDiag : ι → ℝ
  /-- Upper bound `ε` on the assembled transform error `M + ρ(δ) ‖B‖_F (1 + ‖V‖₂)`. -/
  transformErr : ℝ
  /-- Lower endpoints of the merged spectral components. -/
  compLower : κ → ℝ
  /-- Upper endpoints of the merged spectral components. -/
  compUpper : κ → ℝ
  /-- Row partition assigning each matrix row to a spectral component. -/
  compRows : κ → Finset ι
  /-- Certified lower bound on the von Neumann entropy `S(C)` (in bits). -/
  entropyLower : ℝ
  /-- Certified upper bound on the von Neumann entropy `S(C)` (in bits). -/
  entropyUpper : ℝ
  /-- `B` is Hermitian. -/
  center_isHermitian : center.IsHermitian
  /-- Conversion check: `‖C - B‖_F ≤ M`. -/
  center_err_le : frobeniusNorm (C - center) ≤ centerErr
  /-- Gram check: `‖Vᴴ V - I‖_F ≤ δ`. -/
  gram_defect_le : frobeniusNorm (basisᴴ * basis - 1) ≤ gramDefect
  /-- Strict invertibility threshold `δ < 1`. -/
  gram_defect_lt_one : gramDefect < 1
  /-- Off-diagonal row-sum bounds on `T = Vᴴ B V`. -/
  rowOffDiag_ge :
    ∀ i : ι, ∑ j ∈ Finset.univ.erase i, ‖(basisᴴ * center * basis) i j‖ ≤ rowOffDiag i
  /-- Transform-error fence from the Appendix A Corollary. -/
  transformErr_ge :
    transformErrorBound centerErr gramDefect (frobeniusNorm center) (l2OpNorm basis) ≤ transformErr
  /-- Each row's inflated Gershgorin interval lies inside its assigned component interval. -/
  comp_subset :
    ∀ c : κ, ∀ i ∈ compRows c,
      inflatedGershgorinInterval (basisᴴ * center * basis) rowOffDiag transformErr i ⊆
        Set.Icc (compLower c) (compUpper c)
  /-- Every component interval is disjoint from all inflated Gershgorin intervals outside it. -/
  comp_disjoint :
    ∀ c : κ, ∀ i ∉ compRows c,
      Disjoint (Set.Icc (compLower c) (compUpper c))
        (inflatedGershgorinInterval (basisᴴ * center * basis) rowOffDiag transformErr i)
  /-- Merged component intervals are pairwise disjoint. -/
  comp_pairwise_disjoint :
    Pairwise fun c₁ c₂ ↦
      Disjoint (Set.Icc (compLower c₁) (compUpper c₁)) (Set.Icc (compLower c₂) (compUpper c₂))
  /-- Every row belongs to some spectral component. -/
  comp_cover : ∀ i : ι, ∃ c : κ, i ∈ compRows c
  /-- Directed lower entropy bound summed over clipped components. -/
  entropyLower_le :
    entropyLower ≤
      ∑ c : κ, ((compRows c).card : ℝ) *
        entropyIntervalLower (max 0 (compLower c)) (min 1 (compUpper c))
  /-- Directed upper entropy bound summed over clipped components. -/
  entropyUpper_ge :
    (∑ c : κ, ((compRows c).card : ℝ) *
        entropyIntervalUpper (max 0 (compLower c)) (min 1 (compUpper c))) ≤
      entropyUpper

/-- **Spectral certificate soundness (Lemmas A1–A3 & Corollary)**: For any positive semidefinite
matrix `C` of real trace at most `1`, a valid `SpectralCertificate C κ` certifies
`cert.entropyLower ≤ S(C) ≤ cert.entropyUpper` (in bits). -/
theorem spectralCertificate_entropy_bounds {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) (hC_tr : C.trace.re ≤ 1)
    (cert : SpectralCertificate C κ) :
    cert.entropyLower ≤ Cslib.Quantum.vonNeumannEntropy C ∧
      Cslib.Quantum.vonNeumannEntropy C ≤ cert.entropyUpper := by
  obtain ⟨_, U, ⟨hU_mem, hU_eq, _⟩, _⟩ :=
    polar_factor_perturbation cert.basis cert.gram_defect_le cert.gram_defect_lt_one
  have htr_b := transform_error_bound hC.isHermitian cert.center_isHermitian cert.center_err_le
    cert.gram_defect_le cert.gram_defect_lt_one hU_mem hU_eq
  let T : Matrix ι ι ℂ := cert.basisᴴ * cert.center * cert.basis
  let E : Matrix ι ι ℂ := Uᴴ * C * U - T
  have hTE : T + E = Uᴴ * C * U := by simp [E]
  have hUCU_psd : (Uᴴ * C * U).PosSemidef := hC.conjTranspose_mul_mul_same U
  have hTE_psd : (T + E).PosSemidef := by rwa [hTE]
  have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU_mem
  have hTE_tr : (T + E).trace.re ≤ 1 := by
    have htr_eq : (Uᴴ * C * U).trace = C.trace := by
      rw [trace_mul_cycle, hUU, Matrix.one_mul]
    rw [hTE, htr_eq]
    exact hC_tr
  have hE_le : l2OpNorm E ≤ cert.transformErr := htr_b.2.2.2.trans cert.transformErr_ge
  let a' : κ → ℝ := fun c ↦ max 0 (cert.compLower c)
  let b' : κ → ℝ := fun c ↦ min 1 (cert.compUpper c)
  have hclip_sub (c : κ) : Set.Icc (a' c) (b' c) ⊆ Set.Icc (cert.compLower c) (cert.compUpper c) :=
    fun x hx ↦ ⟨(le_max_right 0 (cert.compLower c)).trans hx.1,
      hx.2.trans (min_le_right 1 (cert.compUpper c))⟩
  have hdisj' : Pairwise fun c₁ c₂ ↦ Disjoint (Set.Icc (a' c₁) (b' c₁)) (Set.Icc (a' c₂) (b' c₂)) :=
    fun c₁ c₂ hne ↦ (cert.comp_pairwise_disjoint hne).mono (hclip_sub c₁) (hclip_sub c₂)
  have heig01 (i : ι) : hTE_psd.isHermitian.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 :=
    eigenvalues_mem_Icc_zero_one hTE_psd hTE_tr i
  have hcov' (i : ι) : ∃ c : κ, hTE_psd.isHermitian.eigenvalues i ∈ Set.Icc (a' c) (b' c) := by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp
      (eigenvalue_mem_iUnion_inflatedGershgorin hTE_psd.isHermitian hE_le cert.rowOffDiag_ge i)
    obtain ⟨c, hc⟩ := cert.comp_cover j
    have hraw := cert.comp_subset c j hc hj
    exact ⟨c, ⟨max_le (heig01 i).1 hraw.1, le_min (heig01 i).2 hraw.2⟩⟩
  have hcard' (c : κ) :
      (Finset.univ.filter fun i : ι ↦
          hTE_psd.isHermitian.eigenvalues i ∈ Set.Icc (a' c) (b' c)).card =
        (cert.compRows c).card := by
    have hfilt :
        (Finset.univ.filter fun i : ι ↦
            hTE_psd.isHermitian.eigenvalues i ∈ Set.Icc (a' c) (b' c)) =
          Finset.univ.filter fun i : ι ↦
            hTE_psd.isHermitian.eigenvalues i ∈ Set.Icc (cert.compLower c) (cert.compUpper c) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hi ↦ hclip_sub c hi,
        fun hi ↦ ⟨max_le (heig01 i).1 hi.1, le_min (heig01 i).2 hi.2⟩⟩
    rw [hfilt]
    exact card_eigenvalues_mem_Icc_of_inflatedGershgorin hTE_psd.isHermitian hE_le
      cert.rowOffDiag_ge (cert.compRows c) (cert.comp_subset c) (cert.comp_disjoint c)
  have henc := vonNeumannEntropy_enclosure hTE_psd a' b' (fun c ↦ (cert.compRows c).card)
    (fun c ↦ le_max_left 0 _) (fun c ↦ min_le_left 1 _) hdisj' hcov' hcard'
  have hS_eq : Cslib.Quantum.vonNeumannEntropy (T + E) = Cslib.Quantum.vonNeumannEntropy C := by
    rw [hTE]
    have hV : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hUU
    have hconj : Uᴴ * C * (Uᴴ)ᴴ = Uᴴ * C * U := by rw [conjTranspose_conjTranspose]
    rw [← hconj]
    exact Cslib.Quantum.vonNeumannEntropy_conj_isometry hV hC.isHermitian
  rw [hS_eq] at henc
  exact ⟨cert.entropyLower_le.trans henc.1, henc.2.trans cert.entropyUpper_ge⟩

/-- A complete endpoint certificate (Appendices B–C) for a rank-two Dicke input `(ψ, N)` at noise
parameter `p`, bundling verified spectral certificates for every Schur–Weyl sector block `B_f`
and its reference partial trace `Tr_ref B_f` together with directed coherent-information bounds. -/
structure EndpointCertificate (n : ℕ) (p : ℝ) (ψ : Fin 2 → Fin (n + 1) → ℂ) (N : ℝ) where
  /-- Number of merged spectral components for each joint block `B_f`. -/
  jointNumComps : Sector n → ℕ
  /-- Number of merged spectral components for each partial-trace block `Tr_ref B_f`. -/
  outNumComps : Sector n → ℕ
  /-- Spectral certificate for each joint sector block `B_f`. -/
  jointCert : ∀ s : Sector n, SpectralCertificate (sectorBlock n p ψ N s) (Fin (jointNumComps s))
  /-- Spectral certificate for each output sector block `Tr_ref B_f`. -/
  outCert :
    ∀ s : Sector n,
      SpectralCertificate (Cslib.Quantum.partialTraceLeft (sectorBlock n p ψ N s))
        (Fin (outNumComps s))
  /-- Certified lower bound on `I_c(ρ_ψ, 𝒟_p^{⊗ n})` (in bits). -/
  coherentLower : ℝ
  /-- Certified upper bound on `I_c(ρ_ψ, 𝒟_p^{⊗ n})` (in bits). -/
  coherentUpper : ℝ
  /-- Multiplicity-weighted directed lower-bound assembly check. -/
  coherentLower_le :
    coherentLower ≤
      ∑ s : Sector n, (spechtDim n s.1 : ℝ) *
        ((outCert s).entropyLower - (jointCert s).entropyUpper)
  /-- Multiplicity-weighted directed upper-bound assembly check. -/
  coherentUpper_ge :
    (∑ s : Sector n, (spechtDim n s.1 : ℝ) *
        ((outCert s).entropyUpper - (jointCert s).entropyLower)) ≤
      coherentUpper

/-- **Endpoint certificate soundness (Theorem E + Appendices A–C)**: Any valid
`EndpointCertificate n p ψ N` for a normalized rank-two Dicke state at `p ∈ [0, 1/3]` certifies
`cert.coherentLower ≤ I_c(ρ_ψ, 𝒟_p^{⊗ n}) ≤ cert.coherentUpper`. -/
theorem endpointCertificate_coherentInfo_bounds {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3)
    {ψ : Fin 2 → Fin (n + 1) → ℂ} {N : ℝ} (hN : 0 < N) (hnorm : dickeNormSq n ψ = N)
    (cert : EndpointCertificate n p ψ N) :
    cert.coherentLower ≤ depolarizingCoherentInfo n p (dickeRankTwoState n ψ N) ∧
      depolarizingCoherentInfo n p (dickeRankTwoState n ψ N) ≤ cert.coherentUpper := by
  have hE := exact_block_formula hp0 hp1 ψ hN hnorm
  dsimp only at hE
  rw [hE.2.2.2.2]
  constructor
  · refine cert.coherentLower_le.trans (Finset.sum_le_sum fun s _ ↦ ?_)
    have hjoint := spectralCertificate_entropy_bounds (hE.2.1 s).1 (hE.2.2.2.1 s).1
      (cert.jointCert s)
    have hout := spectralCertificate_entropy_bounds (hE.2.1 s).2 (hE.2.2.2.1 s).2 (cert.outCert s)
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · refine (Finset.sum_le_sum fun s _ ↦ ?_).trans cert.coherentUpper_ge
    have hjoint := spectralCertificate_entropy_bounds (hE.2.1 s).1 (hE.2.2.2.1 s).1
      (cert.jointCert s)
    have hout := spectralCertificate_entropy_bounds (hE.2.1 s).2 (hE.2.2.2.1 s).2 (cert.outCert s)
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

/-- Positive sign certification from an `EndpointCertificate` with `0 < cert.coherentLower`. -/
theorem endpointCertificate_pos {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3)
    {ψ : Fin 2 → Fin (n + 1) → ℂ} {N : ℝ} (hN : 0 < N) (hnorm : dickeNormSq n ψ = N)
    (cert : EndpointCertificate n p ψ N) (hpos : 0 < cert.coherentLower) :
    0 < depolarizingCoherentInfo n p (dickeRankTwoState n ψ N) :=
  hpos.trans_le (endpointCertificate_coherentInfo_bounds hp0 hp1 hN hnorm cert).1

/-- Negative sign certification from an `EndpointCertificate` with `cert.coherentUpper < 0`. -/
theorem endpointCertificate_neg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 3)
    {ψ : Fin 2 → Fin (n + 1) → ℂ} {N : ℝ} (hN : 0 < N) (hnorm : dickeNormSq n ψ = N)
    (cert : EndpointCertificate n p ψ N) (hneg : cert.coherentUpper < 0) :
    depolarizingCoherentInfo n p (dickeRankTwoState n ψ N) < 0 :=
  (endpointCertificate_coherentInfo_bounds hp0 hp1 hN hnorm cert).2.trans_lt hneg

/-! ### Theorem 5: Confinement and separation -/

private lemma zero_confinement_of_bracket {n : ℕ}
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb4 : b ≤ 1 / 4)
    (ha_pos : 0 < depolarizingCoherentInfo n a ρ)
    (hb_neg : depolarizingCoherentInfo n b ρ < 0) :
    (∀ p ∈ Set.Icc (0 : ℝ) (1 / 4), depolarizingCoherentInfo n p ρ = 0 → p ∈ Set.Ioo a b) ∧
      ∃ p ∈ Set.Icc (0 : ℝ) (1 / 4), depolarizingCoherentInfo n p ρ = 0 := by
  have hmono := depolarizingCoherentInfo_antitone n ρ hρ
  constructor
  · intro p hp hp0
    have hgt : a < p := by
      by_contra hle
      have hpa : p ≤ a := not_lt.mp hle
      have hge := hmono hp ⟨ha0, hab.le.trans hb4⟩ hpa
      linarith
    have hlt : p < b := by
      by_contra hge
      have hbp : b ≤ p := not_lt.mp hge
      have hle := hmono ⟨ha0.trans hab.le, hb4⟩ hp hbp
      linarith
    exact ⟨hgt, hlt⟩
  · have hcont : ContinuousOn (fun p ↦ depolarizingCoherentInfo n p ρ) (Set.Icc a b) :=
      (continuousOn_depolarizingCoherentInfo n ρ hρ).mono fun p hp ↦
        ⟨ha0.trans hp.1, hp.2.trans (hb4.trans (by norm_num))⟩
    have h0mem : (0 : ℝ) ∈ Set.Icc (depolarizingCoherentInfo n b ρ)
        (depolarizingCoherentInfo n a ρ) := ⟨hb_neg.le, ha_pos.le⟩
    obtain ⟨p, hpab, hp0⟩ := intermediate_value_Icc' hab.le hcont h0mem
    exact ⟨p, ⟨ha0.trans hpab.1, hpab.2.trans hb4⟩, hp0⟩

/-- **Theorem 5 (`thm:confinement`, general form)**: For any `n`, any two `n`-qubit density
matrices `ρ_R, ρ_A`, and brackets `0 ≤ aR < bR ≤ aA < bA ≤ 1/4` with `I_c(ρ_R, aR) > 0`,
`I_c(ρ_R, bR) < 0`, `I_c(ρ_A, aA) > 0`, and `I_c(ρ_A, bA) < 0`:
1. every zero of `p ↦ I_c(ρ_R, p)` on `[0, 1/4]` lies in `(aR, bR)`;
2. every zero of `p ↦ I_c(ρ_A, p)` on `[0, 1/4]` lies in `(aA, bA)`;
3. both zero sets on `[0, 1/4]` are nonempty;
4. every zero of `ρ_A` exceeds every zero of `ρ_R` by strictly more than `aA - bR`. -/
theorem confinement_and_separation_general {n : ℕ}
    {ρ_R ρ_A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hR : Cslib.Quantum.IsDensityMatrix ρ_R) (hA : Cslib.Quantum.IsDensityMatrix ρ_A)
    {aR bR aA bA : ℝ} (haR : 0 ≤ aR) (hR_lt : aR < bR) (hsep : bR ≤ aA)
    (hA_lt : aA < bA) (hbA : bA ≤ 1 / 4)
    (hRa : 0 < depolarizingCoherentInfo n aR ρ_R)
    (hRb : depolarizingCoherentInfo n bR ρ_R < 0)
    (hAa : 0 < depolarizingCoherentInfo n aA ρ_A)
    (hAb : depolarizingCoherentInfo n bA ρ_A < 0) :
    (∀ p ∈ Set.Icc (0 : ℝ) (1 / 4), depolarizingCoherentInfo n p ρ_R = 0 → p ∈ Set.Ioo aR bR) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) (1 / 4), depolarizingCoherentInfo n p ρ_A = 0 → p ∈ Set.Ioo aA bA) ∧
      ((∃ p ∈ Set.Icc (0 : ℝ) (1 / 4), depolarizingCoherentInfo n p ρ_R = 0) ∧
        (∃ p ∈ Set.Icc (0 : ℝ) (1 / 4), depolarizingCoherentInfo n p ρ_A = 0)) ∧
      (∀ pR ∈ Set.Icc (0 : ℝ) (1 / 4), depolarizingCoherentInfo n pR ρ_R = 0 →
        ∀ pA ∈ Set.Icc (0 : ℝ) (1 / 4), depolarizingCoherentInfo n pA ρ_A = 0 →
          aA - bR < pA - pR) := by
  have hcR := zero_confinement_of_bracket hR haR hR_lt (hsep.trans (hA_lt.le.trans hbA)) hRa hRb
  have hcA := zero_confinement_of_bracket hA (haR.trans (hR_lt.le.trans hsep)) hA_lt hbA hAa hAb
  refine ⟨hcR.1, hcA.1, ⟨hcR.2, hcA.2⟩, ?_⟩
  intro pR hpR h0R pA hpA h0A
  have h1 := (hcR.1 pR hpR h0R).2
  have h2 := (hcA.1 pA hpA h0A).1
  linarith

/-- **Theorem 5 (`thm:confinement`, `n = 45` exact rational specialization)**:
On `[0, 1/4]`, given the four certified endpoint signs of Fact 4 for 45-qubit states `ρ_R, ρ_A`:
1. every zero of `f_R` lies in `(4057/62500, 16229/250000)`;
2. every zero of `f_A` lies in `(16239/250000, 203/3125)`;
3. both zero sets are nonempty;
4. every zero of `f_A` exceeds every zero of `f_R` by more than `1/25000`. -/
theorem confinement_and_separation
    {ρ_R ρ_A : Matrix (Fin 45 → Fin 2) (Fin 45 → Fin 2) ℂ}
    (hR : Cslib.Quantum.IsDensityMatrix ρ_R) (hA : Cslib.Quantum.IsDensityMatrix ρ_A)
    (hR_pos : 0 < depolarizingCoherentInfo 45 (4057 / 62500) ρ_R)
    (hR_neg : depolarizingCoherentInfo 45 (16229 / 250000) ρ_R < 0)
    (hA_pos : 0 < depolarizingCoherentInfo 45 (16239 / 250000) ρ_A)
    (hA_neg : depolarizingCoherentInfo 45 (203 / 3125) ρ_A < 0) :
    (∀ p ∈ Set.Icc (0 : ℝ) (1 / 4),
        depolarizingCoherentInfo 45 p ρ_R = 0 → p ∈ Set.Ioo (4057 / 62500) (16229 / 250000)) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) (1 / 4),
        depolarizingCoherentInfo 45 p ρ_A = 0 → p ∈ Set.Ioo (16239 / 250000) (203 / 3125)) ∧
      ((∃ p ∈ Set.Icc (0 : ℝ) (1 / 4), depolarizingCoherentInfo 45 p ρ_R = 0) ∧
        (∃ p ∈ Set.Icc (0 : ℝ) (1 / 4), depolarizingCoherentInfo 45 p ρ_A = 0)) ∧
      (∀ pR ∈ Set.Icc (0 : ℝ) (1 / 4), depolarizingCoherentInfo 45 pR ρ_R = 0 →
        ∀ pA ∈ Set.Icc (0 : ℝ) (1 / 4), depolarizingCoherentInfo 45 pA ρ_A = 0 →
          (1 / 25000 : ℝ) < pA - pR) := by
  have h := confinement_and_separation_general hR hA
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hR_pos hR_neg hA_pos hA_neg
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  intro pR hpR h0R pA hpA h0A
  have hgap := h.2.2.2 pR hpR h0R pA hpA h0A
  linarith

/-- **Theorem 5 (`thm:confinement`, certificate-driven form)**: Derives all four conclusions of
Theorem 5 directly from four `EndpointCertificate`s at the exact rationals of Fact 4. -/
theorem confinement_and_separation_of_certificates
    {ψ_R ψ_A : Fin 2 → Fin 46 → ℂ} {N_R N_A : ℝ}
    (hNR : 0 < N_R) (hnormR : dickeNormSq 45 ψ_R = N_R)
    (hNA : 0 < N_A) (hnormA : dickeNormSq 45 ψ_A = N_A)
    (certR_pos : EndpointCertificate 45 (4057 / 62500) ψ_R N_R)
    (certR_neg : EndpointCertificate 45 (16229 / 250000) ψ_R N_R)
    (certA_pos : EndpointCertificate 45 (16239 / 250000) ψ_A N_A)
    (certA_neg : EndpointCertificate 45 (203 / 3125) ψ_A N_A)
    (hR_pos : 0 < certR_pos.coherentLower) (hR_neg : certR_neg.coherentUpper < 0)
    (hA_pos : 0 < certA_pos.coherentLower) (hA_neg : certA_neg.coherentUpper < 0) :
    let ρ_R := dickeRankTwoState 45 ψ_R N_R
    let ρ_A := dickeRankTwoState 45 ψ_A N_A
    (∀ p ∈ Set.Icc (0 : ℝ) (1 / 4),
        depolarizingCoherentInfo 45 p ρ_R = 0 → p ∈ Set.Ioo (4057 / 62500) (16229 / 250000)) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) (1 / 4),
        depolarizingCoherentInfo 45 p ρ_A = 0 → p ∈ Set.Ioo (16239 / 250000) (203 / 3125)) ∧
      ((∃ p ∈ Set.Icc (0 : ℝ) (1 / 4), depolarizingCoherentInfo 45 p ρ_R = 0) ∧
        (∃ p ∈ Set.Icc (0 : ℝ) (1 / 4), depolarizingCoherentInfo 45 p ρ_A = 0)) ∧
      (∀ pR ∈ Set.Icc (0 : ℝ) (1 / 4), depolarizingCoherentInfo 45 pR ρ_R = 0 →
        ∀ pA ∈ Set.Icc (0 : ℝ) (1 / 4), depolarizingCoherentInfo 45 pA ρ_A = 0 →
          (1 / 25000 : ℝ) < pA - pR) :=
  confinement_and_separation
    (isDensityMatrix_dickeRankTwoState hNR hnormR)
    (isDensityMatrix_dickeRankTwoState hNA hnormA)
    (endpointCertificate_pos (by norm_num) (by norm_num) hNR hnormR certR_pos hR_pos)
    (endpointCertificate_neg (by norm_num) (by norm_num) hNR hnormR certR_neg hR_neg)
    (endpointCertificate_pos (by norm_num) (by norm_num) hNA hnormA certA_pos hA_pos)
    (endpointCertificate_neg (by norm_num) (by norm_num) hNA hnormA certA_neg hA_neg)

/-! ### Corollary 6: Certified quantum-capacity threshold lower bound -/

/-- **Corollary 6 (`cor:threshold`, general form)**: For any `n > 0`, any `p₀ ∈ [0, 1/4]`, and any
`n`-qubit density matrix `ρ` with `I_c(ρ, 𝒟_{p₀}^{⊗ n}) > 0`, every `p ∈ [0, p₀]` satisfies
`0 < I_c(ρ, 𝒟_p^{⊗ n}) / n ≤ Q(𝒟_p)`. -/
theorem threshold_lower_bound_general {n : ℕ} (hn : 0 < n) {p₀ : ℝ}
    (hp0 : 0 ≤ p₀) (hp4 : p₀ ≤ 1 / 4)
    {ρ : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (hpos : 0 < depolarizingCoherentInfo n p₀ ρ) :
    ∀ p ∈ Set.Icc (0 : ℝ) p₀,
      0 < depolarizingCoherentInfo n p ρ / (n : ℝ) ∧
        depolarizingCoherentInfo n p ρ / (n : ℝ) ≤ quantumCapacity p := by
  intro p hp
  have hp_le4 : p ≤ 1 / 4 := hp.2.trans hp4
  have hmono := depolarizingCoherentInfo_antitone n ρ hρ ⟨hp.1, hp_le4⟩ ⟨hp0, hp4⟩ hp.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨div_pos (hpos.trans_le hmono) hn_pos, ?_⟩
  exact depolarizingCoherentInfo_div_le_quantumCapacity hn hp.1 (hp_le4.trans (by norm_num)) hρ

/-- **Corollary 6 (`cor:threshold`, `n = 45` exact rational specialization)**:
Given `f_A(16239/250000) > 0` for a 45-qubit state `ρ_A`, every `p ∈ [0, 16239/250000]` satisfies
`Q(𝒟_p) ≥ f_A(p) / 45 > 0`. -/
theorem threshold_lower_bound
    {ρ_A : Matrix (Fin 45 → Fin 2) (Fin 45 → Fin 2) ℂ}
    (hA : Cslib.Quantum.IsDensityMatrix ρ_A)
    (hA_pos : 0 < depolarizingCoherentInfo 45 (16239 / 250000) ρ_A) :
    ∀ p ∈ Set.Icc (0 : ℝ) (16239 / 250000),
      0 < depolarizingCoherentInfo 45 p ρ_A / 45 ∧
        depolarizingCoherentInfo 45 p ρ_A / 45 ≤ quantumCapacity p :=
  threshold_lower_bound_general (by norm_num) (by norm_num) (by norm_num) hA hA_pos

/-- **Corollary 6 (`cor:threshold`, certificate-driven form)**: Derives
`Q(𝒟_p) ≥ f_A(p) / 45 > 0` for all `p ∈ [0, 16239/250000]` directly from an
`EndpointCertificate` with `0 < certA_pos.coherentLower`. -/
theorem threshold_lower_bound_of_certificate
    {ψ_A : Fin 2 → Fin 46 → ℂ} {N_A : ℝ}
    (hNA : 0 < N_A) (hnormA : dickeNormSq 45 ψ_A = N_A)
    (certA_pos : EndpointCertificate 45 (16239 / 250000) ψ_A N_A)
    (hA_pos : 0 < certA_pos.coherentLower) :
    ∀ p ∈ Set.Icc (0 : ℝ) (16239 / 250000),
      0 < depolarizingCoherentInfo 45 p (dickeRankTwoState 45 ψ_A N_A) / 45 ∧
        depolarizingCoherentInfo 45 p (dickeRankTwoState 45 ψ_A N_A) / 45 ≤ quantumCapacity p :=
  threshold_lower_bound
    (isDensityMatrix_dickeRankTwoState hNA hnormA)
    (endpointCertificate_pos (by norm_num) (by norm_num) hNA hnormA certA_pos hA_pos)

/-! ### Unconditional non-degenerate ground witnesses -/

private lemma sector_one_eq_one (s : Sector 1) : s.1 = 1 := by
  have h1 := sector_two_mul_ge s
  have h2 := sector_le s
  omega

private def bellPayload : Fin 2 → Fin 2 → ℂ := fun r k ↦ if r = k then 1 else 0

private lemma bell_sectorBlock_eq (s : Sector 1) (r c : Fin 2) (i j : Fin (2 * s.1 - 1 + 1)) :
    sectorBlock 1 0 bellPayload 2 s (r, i) (c, j) =
      if r.1 = i.1 ∧ c.1 = j.1 then (1 / 2 : ℂ) else 0 := by
  have hfin2 (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
  rw [sectorBlock_apply, Fin.sum_univ_two]
  simp only [bellPayload]
  rcases hfin2 r with rfl | rfl <;> rcases hfin2 c with rfl | rfl <;>
    simp [sectorKernel_one_zero] <;> split_ifs <;> norm_num

/-- **Unconditional non-degenerate certificate witness**: For the `n = 1` Bell-purified rank-two
Dicke state (`ψ = I₂`, `N = 2`, which purifies `I/2`) at `p = 0`, there exists an explicit
`EndpointCertificate 1 0 ψ 2` with `coherentLower = 1 > 0`, certifying `I_c > 0` and
`1 ≤ Q(𝒟_0)` unconditionally under standard Lean axioms. -/
theorem witness_endpointCertificate_bell :
    let ψ : Fin 2 → Fin 2 → ℂ := fun r k ↦ if r = k then 1 else 0
    dickeNormSq 1 ψ = 2 ∧
      ∃ cert : EndpointCertificate 1 0 ψ 2,
        cert.coherentLower = 1 ∧
        0 < depolarizingCoherentInfo 1 0 (dickeRankTwoState 1 ψ 2) ∧
        1 ≤ quantumCapacity 0 := by
  change dickeNormSq 1 bellPayload = 2 ∧
    ∃ cert : EndpointCertificate 1 0 bellPayload 2,
      cert.coherentLower = 1 ∧
      0 < depolarizingCoherentInfo 1 0 (dickeRankTwoState 1 bellPayload 2) ∧
      1 ≤ quantumCapacity 0
  have hnorm : dickeNormSq 1 bellPayload = 2 := by
    rw [dickeNormSq_eq_sum_rows, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [bellPayload]
    norm_num
  have hs2_sq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hstar_s2 : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by simp
  -- Build the `SpectralCertificate` for `B_s` and `Tr_ref B_s` for any `s : Sector 1`.
  let mkJointCert (s : Sector 1) :
      SpectralCertificate (sectorBlock 1 0 bellPayload 2 s) (Fin 2) := by
    have hs1 : s.1 = 1 := sector_one_eq_one s
    let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    let V : Matrix (Fin 2 × Fin (2 * s.1 - 1 + 1)) (Fin 2 × Fin (2 * s.1 - 1 + 1)) ℂ :=
      Matrix.of fun a b ↦
        if a.1.1 = 0 ∧ a.2.1 = 0 ∧ b.1.1 = 0 ∧ b.2.1 = 0 then s2
        else if a.1.1 = 1 ∧ a.2.1 = 1 ∧ b.1.1 = 0 ∧ b.2.1 = 0 then s2
        else if a.1.1 = 0 ∧ a.2.1 = 0 ∧ b.1.1 = 1 ∧ b.2.1 = 1 then s2
        else if a.1.1 = 1 ∧ a.2.1 = 1 ∧ b.1.1 = 1 ∧ b.2.1 = 1 then -s2
        else if a.1.1 = 0 ∧ a.2.1 = 1 ∧ b.1.1 = 0 ∧ b.2.1 = 1 then 1
        else if a.1.1 = 1 ∧ a.2.1 = 0 ∧ b.1.1 = 1 ∧ b.2.1 = 0 then 1
        else 0
    have hB_herm : (sectorBlock 1 0 bellPayload 2 s).IsHermitian := by
      ext ⟨r, i⟩ ⟨c, j⟩
      rw [conjTranspose_apply, bell_sectorBlock_eq, bell_sectorBlock_eq]
      by_cases h : c.1 = j.1 ∧ r.1 = i.1
      · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩]; norm_num
      · have h' : ¬(r.1 = i.1 ∧ c.1 = j.1) := fun h1 ↦ h ⟨h1.2, h1.1⟩
        rw [ite_eq_right h, ite_eq_right h', star_zero]
    let i0 : Fin (2 * s.1 - 1 + 1) := ⟨0, by omega⟩
    let i1 : Fin (2 * s.1 - 1 + 1) := ⟨1, by omega⟩
    have hne01 : i0 ≠ i1 := by
      intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    have hsum_fin (f : Fin (2 * s.1 - 1 + 1) → ℂ) :
        ∑ x : Fin (2 * s.1 - 1 + 1), f x = f i0 + f i1 := by
      have huniv : (Finset.univ : Finset (Fin (2 * s.1 - 1 + 1))) = {i0, i1} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
          Fin.ext_iff, i0, i1]
        have := x.2; omega
      rw [huniv, Finset.sum_pair hne01]
    have hfin_cases (i : Fin (2 * s.1 - 1 + 1)) : i = i0 ∨ i = i1 := by
      have := i.2
      rcases Nat.lt_or_eq_of_le (show i.1 ≤ 1 by omega) with h | h
      · left; exact Fin.ext (by dsimp [i0]; omega)
      · right; exact Fin.ext (by dsimp [i1]; omega)
    have hV_unit : Vᴴ * V = 1 := by
      ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [hsum_fin, Fin.sum_univ_two]
      fin_cases r₁ <;> fin_cases r₂ <;> rcases hfin_cases i₁ with rfl | rfl <;>
        rcases hfin_cases i₂ with rfl | rfl <;>
        simp [V, conjTranspose_apply, i0, i1, Matrix.one_apply, s2, hstar_s2] <;>
        linear_combination (2 : ℂ) * hs2_sq
    have hVBV : Vᴴ * sectorBlock 1 0 bellPayload 2 s * V =
        diagonal fun a : Fin 2 × Fin (2 * s.1 - 1 + 1) ↦
          if a.1.1 = 0 ∧ a.2.1 = 0 then (1 : ℂ) else 0 := by
      ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [Matrix.mul_apply, Fintype.sum_prod_type, hsum_fin, Fin.sum_univ_two,
        bell_sectorBlock_eq]
      fin_cases r₁ <;> fin_cases r₂ <;> rcases hfin_cases i₁ with rfl | rfl <;>
        rcases hfin_cases i₂ with rfl | rfl <;>
        simp [V, conjTranspose_apply, i0, i1, s2, hstar_s2]
      linear_combination (2 : ℂ) * hs2_sq
    let p00 : Fin 2 × Fin (2 * s.1 - 1 + 1) := (0, ⟨0, by omega⟩)
    let rows : Fin 2 → Finset (Fin 2 × Fin (2 * s.1 - 1 + 1)) := fun c ↦
      if c = 0 then {p00} else Finset.univ.erase p00
    let lo : Fin 2 → ℝ := fun c ↦ if c = 0 then 1 else 0
    let hi : Fin 2 → ℝ := fun c ↦ if c = 0 then 1 else 0
    have hint (a : Fin 2 × Fin (2 * s.1 - 1 + 1)) :
        inflatedGershgorinInterval (Vᴴ * sectorBlock 1 0 bellPayload 2 s * V) (fun _ ↦ 0) 0 a =
          if a = p00 then Set.Icc 1 1 else Set.Icc 0 0 := by
      rw [inflatedGershgorinInterval_zero_radius, hVBV, diagonal_apply_eq]
      by_cases ha : a = p00
      · subst ha; simp [p00]
      · have hne : ¬(a.1.1 = 0 ∧ a.2.1 = 0) := by
          intro h; apply ha; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
        rw [ite_eq_right hne, ite_eq_right ha, Complex.zero_re]
    have hfin2 (c : Fin 2) : c = 0 ∨ c = 1 := by fin_cases c <;> simp
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    exact
      { center := sectorBlock 1 0 bellPayload 2 s
        basis := V
        centerErr := 0
        gramDefect := 0
        rowOffDiag := fun _ ↦ 0
        transformErr := 0
        compLower := lo
        compUpper := hi
        compRows := rows
        entropyLower := 0
        entropyUpper := 0
        center_isHermitian := hB_herm
        center_err_le := by rw [sub_self, frobeniusNorm_zero]
        gram_defect_le := by rw [hV_unit, sub_self, frobeniusNorm_zero]
        gram_defect_lt_one := by norm_num
        rowOffDiag_ge := fun a ↦ by
          rw [hVBV]
          refine le_of_eq (Finset.sum_eq_zero fun b hb ↦ ?_)
          rw [diagonal_apply_ne _ (Finset.ne_of_mem_erase hb).symm, norm_zero]
        transformErr_ge := by rw [transformErrorBound_zero]
        comp_subset := fun c a ha ↦ by
          rw [hint a]
          rcases hfin2 c with rfl | rfl
          · have ha' : a = p00 := by simpa [rows] using ha
            simp [ha', lo, hi]
          · have ha' : a ≠ p00 := by simpa [rows, h10] using ha
            simp [ha', lo, hi, h10]
        comp_disjoint := fun c a ha ↦ by
          rw [hint a]
          rcases hfin2 c with rfl | rfl
          · have ha' : a ≠ p00 := by simpa [rows] using ha
            rw [ite_eq_right ha']
            simp only [lo, hi, ↓reduceIte, Set.disjoint_left, Set.mem_Icc]
            intro x hx1 hx2; linarith
          · have ha' : a = p00 := by simpa [rows, h10] using ha
            rw [ite_eq_left ha']
            simp only [lo, hi, h10, ↓reduceIte, Set.disjoint_left, Set.mem_Icc]
            intro x hx1 hx2; linarith
        comp_pairwise_disjoint := by
          intro c₁ c₂ hne
          rcases hfin2 c₁ with rfl | rfl <;> rcases hfin2 c₂ with rfl | rfl
          · exact absurd rfl hne
          · simp only [lo, hi, ↓reduceIte, h10, Set.disjoint_left, Set.mem_Icc]
            intro x hx1 hx2; linarith
          · simp only [lo, hi, ↓reduceIte, h10, Set.disjoint_left, Set.mem_Icc]
            intro x hx1 hx2; linarith
          · exact absurd rfl hne
        comp_cover := fun a ↦ by
          by_cases ha : a = p00
          · exact ⟨0, by simp [rows, ha]⟩
          · exact ⟨1, by simp [rows, ha, h10]⟩
        entropyLower_le := by
          rw [Fin.sum_univ_two]
          simp only [lo, hi, ↓reduceIte, h10,
            max_eq_right (by norm_num : (0 : ℝ) ≤ 1), min_self, max_self,
            min_eq_right (by norm_num : (0 : ℝ) ≤ 1), entropyIntervalLower_self,
            binaryEntropyTerm_one, binaryEntropyTerm_zero, mul_zero, add_zero, le_refl]
        entropyUpper_ge := by
          rw [Fin.sum_univ_two]
          simp only [lo, hi, ↓reduceIte, h10,
            max_eq_right (by norm_num : (0 : ℝ) ≤ 1), min_self, max_self,
            min_eq_right (by norm_num : (0 : ℝ) ≤ 1),
            entropyIntervalUpper_self_of_ge (by norm_num : (367880 / 10 ^ 6 : ℝ) ≤ 1),
            entropyIntervalUpper_self_of_le (by norm_num : (0 : ℝ) ≤ 367879 / 10 ^ 6),
            binaryEntropyTerm_one, binaryEntropyTerm_zero, mul_zero, add_zero, le_refl] }
  let mkOutCert (s : Sector 1) :
      SpectralCertificate (Cslib.Quantum.partialTraceLeft (sectorBlock 1 0 bellPayload 2 s))
        (Fin 1) := by
    have hs1 : s.1 = 1 := sector_one_eq_one s
    have hpt_eq :
        Cslib.Quantum.partialTraceLeft (sectorBlock 1 0 bellPayload 2 s) =
          diagonal fun _ : Fin (2 * s.1 - 1 + 1) ↦ (1 / 2 : ℂ) := by
      ext i j
      rw [partialTraceLeft_sectorBlock_apply, Fin.sum_univ_two, bell_sectorBlock_eq,
        bell_sectorBlock_eq]
      have hi : i.1 = 0 ∨ i.1 = 1 := by have := i.2; omega
      have hj : j.1 = 0 ∨ j.1 = 1 := by have := j.2; omega
      by_cases hij : i = j
      · subst hij
        rw [diagonal_apply_eq]
        rcases hi with h | h <;> simp [h]
      · rw [diagonal_apply_ne _ hij]
        have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        rcases hi with h1 | h1 <;> rcases hj with h2 | h2 <;> simp [h1, h2] at hne ⊢
    have hpt_herm :
        (Cslib.Quantum.partialTraceLeft (sectorBlock 1 0 bellPayload 2 s)).IsHermitian := by
      rw [hpt_eq]
      refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
      ext i; norm_num
    have hcard_dim : (Finset.univ : Finset (Fin (2 * s.1 - 1 + 1))).card = 2 := by
      simp [hs1]
    exact
      { center := Cslib.Quantum.partialTraceLeft (sectorBlock 1 0 bellPayload 2 s)
        basis := 1
        centerErr := 0
        gramDefect := 0
        rowOffDiag := fun _ ↦ 0
        transformErr := 0
        compLower := fun _ ↦ 1 / 2
        compUpper := fun _ ↦ 1 / 2
        compRows := fun _ ↦ Finset.univ
        entropyLower := 1
        entropyUpper := 1
        center_isHermitian := hpt_herm
        center_err_le := by rw [sub_self, frobeniusNorm_zero]
        gram_defect_le := by rw [conjTranspose_one, Matrix.mul_one, sub_self, frobeniusNorm_zero]
        gram_defect_lt_one := by norm_num
        rowOffDiag_ge := fun i ↦ by
          rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hpt_eq]
          refine le_of_eq (Finset.sum_eq_zero fun j hj ↦ ?_)
          rw [diagonal_apply_ne _ (Finset.ne_of_mem_erase hj).symm, norm_zero]
        transformErr_ge := by rw [transformErrorBound_zero]
        comp_subset := fun _ i _ ↦ by
          rw [inflatedGershgorinInterval_zero_radius, conjTranspose_one, Matrix.one_mul,
            Matrix.mul_one, hpt_eq, diagonal_apply_eq]
          norm_num
        comp_disjoint := fun _ i hi ↦ absurd (Finset.mem_univ i) hi
        comp_pairwise_disjoint := fun c₁ c₂ hne ↦ absurd (Subsingleton.elim c₁ c₂) hne
        comp_cover := fun _ ↦ ⟨0, Finset.mem_univ _⟩
        entropyLower_le := by
          rw [Fin.sum_univ_one, hcard_dim]
          have hmax : max (0 : ℝ) (1 / 2) = 1 / 2 := max_eq_right (by norm_num)
          have hmin : min (1 : ℝ) (1 / 2) = 1 / 2 := min_eq_right (by norm_num)
          rw [hmax, hmin, entropyIntervalLower_self, binaryEntropyTerm_half]
          norm_num
        entropyUpper_ge := by
          rw [Fin.sum_univ_one, hcard_dim]
          have hmax : max (0 : ℝ) (1 / 2) = 1 / 2 := max_eq_right (by norm_num)
          have hmin : min (1 : ℝ) (1 / 2) = 1 / 2 := min_eq_right (by norm_num)
          rw [hmax, hmin,
            entropyIntervalUpper_self_of_ge (by norm_num : (367880 / 10 ^ 6 : ℝ) ≤ 1 / 2),
            binaryEntropyTerm_half]
          norm_num }
  have hsec_univ :
      (Finset.univ : Finset (Sector 1)) = {⟨1, mem_sector_iff.mpr ⟨by omega, le_rfl⟩⟩} := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (sector_one_eq_one s)
  let cert : EndpointCertificate 1 0 bellPayload 2 :=
    { jointNumComps := fun _ ↦ 2
      outNumComps := fun _ ↦ 1
      jointCert := mkJointCert
      outCert := mkOutCert
      coherentLower := 1
      coherentUpper := 1
      coherentLower_le := by
        rw [hsec_univ, Finset.sum_singleton]
        change (1 : ℝ) ≤ (spechtDim 1 1 : ℝ) * (1 - 0)
        rw [spechtDim_self]
        norm_num
      coherentUpper_ge := by
        rw [hsec_univ, Finset.sum_singleton]
        change (spechtDim 1 1 : ℝ) * (1 - 0) ≤ (1 : ℝ)
        rw [spechtDim_self]
        norm_num }
  have hbounds := endpointCertificate_coherentInfo_bounds (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < 2) hnorm cert
  have hpos : 0 < depolarizingCoherentInfo 1 0 (dickeRankTwoState 1 bellPayload 2) := by
    have h1 : (1 : ℝ) ≤ depolarizingCoherentInfo 1 0 (dickeRankTwoState 1 bellPayload 2) :=
      hbounds.1
    linarith
  have hQ : 1 ≤ quantumCapacity 0 := by
    have hle := depolarizingCoherentInfo_div_le_quantumCapacity (n := 1) (p := 0) (by norm_num)
      (by norm_num) (by norm_num) (isDensityMatrix_dickeRankTwoState (by norm_num) hnorm)
    have h1 : (1 : ℝ) ≤ depolarizingCoherentInfo 1 0 (dickeRankTwoState 1 bellPayload 2) :=
      hbounds.1
    simp only [Nat.cast_one, div_one] at hle
    linarith
  exact ⟨hnorm, cert, rfl, hpos, hQ⟩

private lemma sum_fun1_two {α : Type} [AddCommMonoid α] (f : (Fin 1 → Fin 2) → α) :
    ∑ x : Fin 1 → Fin 2, f x = f (fun _ ↦ 0) + f (fun _ ↦ 1) := by
  have hne : (fun _ : Fin 1 ↦ (0 : Fin 2)) ≠ (fun _ : Fin 1 ↦ (1 : Fin 2)) := fun h ↦ by
    have := congr_fun h 0
    simp at this
  have huniv : (Finset.univ : Finset (Fin 1 → Fin 2)) = {fun _ ↦ 0, fun _ ↦ 1} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h0 : x 0 = 0 ∨ x 0 = 1 := by have := (x 0).2; omega
    rcases h0 with h | h
    · left; funext i; rw [Subsingleton.elim i 0]; exact h
    · right; funext i; rw [Subsingleton.elim i 0]; exact h
  rw [huniv, Finset.sum_pair hne]

/-- **Unconditional non-degenerate confinement & threshold witness**:
Concrete single-qubit density matrices `ρ_R = diag(25/34, 9/34)` and `ρ_A = I/2` satisfy all
hypotheses of `confinement_and_separation_general` with brackets `[0, 1/16]` and `[1/16, 1/8]`,
and `ρ_A` witnesses `threshold_lower_bound_general` on `[0, 1/16]` unconditionally under standard
Lean axioms. -/
theorem witness_confinement_and_separation :
    ∃ ρ_R ρ_A : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ,
      Cslib.Quantum.IsDensityMatrix ρ_R ∧
      Cslib.Quantum.IsDensityMatrix ρ_A ∧
      ρ_R ≠ ρ_A ∧
      (∀ p ∈ Set.Icc (0 : ℝ) (1 / 4),
        depolarizingCoherentInfo 1 p ρ_R = 0 → p ∈ Set.Ioo (0 : ℝ) (1 / 16)) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) (1 / 4),
        depolarizingCoherentInfo 1 p ρ_A = 0 → p ∈ Set.Ioo (1 / 16 : ℝ) (1 / 8)) ∧
      ((∃ p ∈ Set.Icc (0 : ℝ) (1 / 4), depolarizingCoherentInfo 1 p ρ_R = 0) ∧
        (∃ p ∈ Set.Icc (0 : ℝ) (1 / 4), depolarizingCoherentInfo 1 p ρ_A = 0)) ∧
      (∀ pR ∈ Set.Icc (0 : ℝ) (1 / 4), depolarizingCoherentInfo 1 pR ρ_R = 0 →
        ∀ pA ∈ Set.Icc (0 : ℝ) (1 / 4), depolarizingCoherentInfo 1 pA ρ_A = 0 →
          pR < pA) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) (1 / 16), 0 < quantumCapacity p) := by
  let x0 : Fin 1 → Fin 2 := fun _ ↦ 0
  let x1 : Fin 1 → Fin 2 := fun _ ↦ 1
  have hx01 : x0 ≠ x1 := fun h ↦ by
    have := congr_fun h 0
    simp [x0, x1] at this
  have hfun1_cases (x : Fin 1 → Fin 2) : x = x0 ∨ x = x1 := by
    have h0 : x 0 = 0 ∨ x 0 = 1 := by have := (x 0).2; omega
    rcases h0 with h | h
    · left; funext i; rw [Subsingleton.elim i 0]; exact h
    · right; funext i; rw [Subsingleton.elim i 0]; exact h
  let ρ_R : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ :=
    diagonal fun x ↦ if x 0 = 0 then ((25 / 34 : ℝ) : ℂ) else ((9 / 34 : ℝ) : ℂ)
  let ρ_A : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ := singleQubitMaximallyMixed
  have hR_dm : Cslib.Quantum.IsDensityMatrix ρ_R := by
    refine ⟨posSemidef_diagonal_iff.mpr fun x ↦ ?_, ?_⟩
    · split_ifs <;> exact_mod_cast (by norm_num : (0 : ℝ) ≤ _)
    · rw [Matrix.trace_diagonal, sum_fun1_two]
      norm_num
  have hA_dm : Cslib.Quantum.IsDensityMatrix ρ_A := isDensityMatrix_singleQubitMaximallyMixed
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Sign of `I_c(ρ_A, 1/16) > 0` via `2^48 < 13^13`.
  have hAa : 0 < depolarizingCoherentInfo 1 (1 / 16) ρ_A := by
    rw [depolarizingCoherentInfo_maximallyMixed (by norm_num) (by norm_num)]
    have h1 : (1 - 3 * (1 / 16 : ℝ)) = 13 / 16 := by norm_num
    rw [h1, Real.negMulLog, Real.negMulLog, Real.log_div (by norm_num) (by norm_num),
      one_div, Real.log_inv]
    have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    rw [hlog16, sub_pos, div_lt_one hlog2_pos]
    have hpow : (2 : ℝ) ^ (48 : ℕ) < (13 : ℝ) ^ (13 : ℕ) := by norm_num
    have hlog_lt := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog_lt
    push_cast at hlog_lt
    linarith
  -- Sign of `I_c(ρ_A, 1/8) < 0` via `5^5 < 2^16`.
  have hAb : depolarizingCoherentInfo 1 (1 / 8) ρ_A < 0 := by
    rw [depolarizingCoherentInfo_maximallyMixed (by norm_num) (by norm_num)]
    have h1 : (1 - 3 * (1 / 8 : ℝ)) = 5 / 8 := by norm_num
    rw [h1, Real.negMulLog, Real.negMulLog, Real.log_div (by norm_num) (by norm_num),
      one_div, Real.log_inv]
    have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    rw [hlog8, sub_neg, one_lt_div hlog2_pos]
    have hpow : (5 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (16 : ℕ) := by norm_num
    have hlog_lt := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog_lt
    push_cast at hlog_lt
    linarith
  -- Explicit purification `Ψ_R = (5/√34)|00⟩ + (3/√34)|11⟩` of `ρ_R`.
  let s34 : ℂ := ((Real.sqrt 34 : ℝ) : ℂ)⁻¹
  have hs34_sq : (((Real.sqrt 34 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 34 : ℂ) := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hstar_s34 : star (((Real.sqrt 34 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 34 : ℝ) : ℂ)⁻¹ := by simp
  let Ψ_R : EuclideanSpace ℂ ((Fin 1 → Fin 2) × (Fin 1 → Fin 2)) :=
    WithLp.toLp 2 fun q ↦
      if q.1 = q.2 then
        if q.1 0 = 0 then 5 * s34 else 3 * s34
      else 0
  have hΨ_pt : Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState Ψ_R) = ρ_R := by
    ext x y
    rw [Cslib.Quantum.partialTraceLeft_apply, sum_fun1_two]
    simp only [Cslib.Quantum.pureState_apply, Ψ_R, ρ_R]
    rcases hfun1_cases x with rfl | rfl <;> rcases hfun1_cases y with rfl | rfl <;>
      simp [x0, x1, hx01, hx01.symm, s34, hstar_s34]
    · linear_combination (25 : ℂ) * hs34_sq
    · linear_combination (9 : ℂ) * hs34_sq
  -- Explicit affine evaluation of `𝒟_p` on single-qubit matrices.
  have hD_affine (p : ℝ) (A : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ) (a b : Fin 1 → Fin 2) :
      depolarizingPower 1 p A a b =
        (1 - 4 * (p : ℂ)) * A a b +
          2 * (p : ℂ) * (A x0 x0 + A x1 x1) * (if a = b then 1 else 0) := by
    let A2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ A (fun _ ↦ i) (fun _ ↦ j)
    have hA_eq : A = Matrix.of fun u v ↦ ∏ _t : Fin 1, A2 (u _t) (v _t) := by
      ext u v
      simp only [of_apply, Fin.prod_univ_one, A2]
      congr 1 <;> funext t <;> rw [Subsingleton.elim t 0]
    conv_lhs => rw [hA_eq, depolarizingPower_tensorProd]
    rw [of_apply, Fin.prod_univ_one, depolarizingChannel_eq_affine]
    have htr : A2.trace = A x0 x0 + A x1 x1 := by
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, A2, x0, x1]
    have h1_iff : (a 0 = b 0) ↔ (a = b) := by
      constructor
      · intro h; funext t; rw [Subsingleton.elim t 0]; exact h
      · intro h; rw [h]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, htr, h1_iff,
      A2, of_apply]
    have ha_eq : (fun _ : Fin 1 ↦ a 0) = a := funext fun t ↦ by rw [Subsingleton.elim t 0]
    have hb_eq : (fun _ : Fin 1 ↦ b 0) = b := funext fun t ↦ by rw [Subsingleton.elim t 0]
    rw [ha_eq, hb_eq]
    split_ifs <;> push_cast <;> ring
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  -- Sign of `I_c(ρ_R, 0) = S(ρ_R) > 0`.
  have hRa : 0 < depolarizingCoherentInfo 1 0 ρ_R := by
    rw [depolarizingCoherentInfo_eq_of_purification (by norm_num) (by norm_num)
      hR_dm.posSemidef Ψ_R hΨ_pt]
    have hD0 (A : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ) : depolarizingPower 1 0 A = A := by
      ext a b
      rw [hD_affine 0 A a b]
      simp
    have hID0 :
        idTensorDepolarizingPower (Fin 1 → Fin 2) 1 0 (Cslib.Quantum.pureState Ψ_R) =
          Cslib.Quantum.pureState Ψ_R := by
      ext ⟨r, x⟩ ⟨c, y⟩
      rw [idTensorDepolarizingPower_apply, hD0, submatrix_apply]
    have hΨ_norm : ‖Ψ_R‖ = 1 := by
      have hsq : ‖Ψ_R‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, sum_fun1_two, sum_fun1_two,
          sum_fun1_two]
        have hne_fn : (fun _ : Fin 1 ↦ (0 : Fin 2)) ≠ (fun _ : Fin 1 ↦ (1 : Fin 2)) := hx01
        simp only [Ψ_R, s34, hne_fn, hne_fn.symm, ↓reduceIte, h10, norm_zero,
          zero_pow two_ne_zero, add_zero, zero_add, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 34)]
        norm_num
      nlinarith [norm_nonneg Ψ_R]
    rw [hD0, hID0, Cslib.Quantum.vonNeumannEntropy_pureState hΨ_norm, sub_zero]
    rw [show ρ_R = diagonal (fun x : Fin 1 → Fin 2 ↦
        (((if x 0 = 0 then (25 / 34 : ℝ) else 9 / 34) : ℝ) : ℂ)) from by
        ext a b; by_cases h : a = b <;> simp [ρ_R, h]; split_ifs <;> norm_num]
    rw [Cslib.Quantum.vonNeumannEntropy_diagonal, sum_fun1_two]
    simp only [↓reduceIte, h10]
    refine div_pos (add_pos ?_ ?_) hlog2_pos
    · rw [Real.negMulLog]
      have hlt : Real.log (25 / 34 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      nlinarith
    · rw [Real.negMulLog]
      have hlt : Real.log (9 / 34 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      nlinarith
  -- Sign of `I_c(ρ_R, 1/16) < 0` via exact rational spectrum `{25/272, 9/272, 225/272, 13/272}`.
  have hRb : depolarizingCoherentInfo 1 (1 / 16) ρ_R < 0 := by
    rw [depolarizingCoherentInfo_eq_of_purification (by norm_num) (by norm_num)
      hR_dm.posSemidef Ψ_R hΨ_pt]
    have hD_eval (A : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ) (a b : Fin 1 → Fin 2) :
        depolarizingPower 1 (1 / 16) A a b =
          (3 / 4 : ℂ) * A a b + (1 / 8 : ℂ) * (A x0 x0 + A x1 x1) * (if a = b then 1 else 0) := by
      rw [hD_affine (1 / 16) A a b]
      push_cast
      ring
    -- Output entropy `S(𝒟_{1/16}(ρ_R)) = H(23/34, 11/34)`.
    have hout_eq :
        depolarizingPower 1 (1 / 16) ρ_R =
          diagonal fun x : Fin 1 → Fin 2 ↦
            (((if x 0 = 0 then (23 / 34 : ℝ) else (11 / 34 : ℝ)) : ℝ) : ℂ) := by
      ext a b
      rw [hD_eval]
      rcases hfun1_cases a with rfl | rfl <;> rcases hfun1_cases b with rfl | rfl <;>
        simp [ρ_R, x0, x1, hx01, hx01.symm] <;> norm_num
    have hSout :
        Cslib.Quantum.vonNeumannEntropy (depolarizingPower 1 (1 / 16) ρ_R) =
          (Real.negMulLog (23 / 34) + Real.negMulLog (11 / 34)) / Real.log 2 := by
      rw [hout_eq, Cslib.Quantum.vonNeumannEntropy_diagonal, sum_fun1_two]
      simp
    -- Joint entropy `S((id ⊗ 𝒟_{1/16})(|Ψ_R⟩⟨Ψ_R|)) = H(225/272, 25/272, 9/272, 13/272)`.
    let s106 : ℂ := ((Real.sqrt 106 : ℝ) : ℂ)⁻¹
    have hs106_sq : (((Real.sqrt 106 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 106 : ℂ) := by
      rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hstar_s106 : star (((Real.sqrt 106 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 106 : ℝ) : ℂ)⁻¹ := by simp
    let UR : Matrix ((Fin 1 → Fin 2) × (Fin 1 → Fin 2)) ((Fin 1 → Fin 2) × (Fin 1 → Fin 2)) ℂ :=
      Matrix.of fun a b ↦
        if a = (x0, x0) ∧ b = (x0, x0) then 9 * s106
        else if a = (x1, x1) ∧ b = (x0, x0) then 5 * s106
        else if a = (x0, x0) ∧ b = (x1, x1) then -5 * s106
        else if a = (x1, x1) ∧ b = (x1, x1) then 9 * s106
        else if a = (x0, x1) ∧ b = (x0, x1) then 1
        else if a = (x1, x0) ∧ b = (x1, x0) then 1
        else 0
    have hUR_unit : URᴴ * UR = 1 := by
      ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_fun1_two, sum_fun1_two, sum_fun1_two]
      rcases hfun1_cases r₁ with rfl | rfl <;> rcases hfun1_cases i₁ with rfl | rfl <;>
        rcases hfun1_cases r₂ with rfl | rfl <;> rcases hfun1_cases i₂ with rfl | rfl <;>
        simp [UR, s106, conjTranspose_apply, hx01, hx01.symm, hstar_s106, x0, x1]
      · linear_combination (106 : ℂ) * hs106_sq
      · ring
      · ring
      · linear_combination (106 : ℂ) * hs106_sq
    let ev : (Fin 1 → Fin 2) × (Fin 1 → Fin 2) → ℝ := fun a ↦
      if a = (x0, x0) then 225 / 272
      else if a = (x0, x1) then 25 / 272
      else if a = (x1, x0) then 9 / 272
      else 13 / 272
    have hΩ_diag :
        idTensorDepolarizingPower (Fin 1 → Fin 2) 1 (1 / 16) (Cslib.Quantum.pureState Ψ_R) =
          UR * diagonal (fun a ↦ (ev a : ℂ)) * URᴴ := by
      ext ⟨r, x⟩ ⟨c, y⟩
      rw [idTensorDepolarizingPower_apply, hD_eval, submatrix_apply, submatrix_apply,
        submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type, sum_fun1_two, sum_fun1_two,
        sum_fun1_two]
      simp_rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_fun1_two]
      rcases hfun1_cases r with rfl | rfl <;> rcases hfun1_cases x with rfl | rfl <;>
        rcases hfun1_cases c with rfl | rfl <;> rcases hfun1_cases y with rfl | rfl <;>
        simp [UR, s106, s34, ev, Ψ_R, Cslib.Quantum.pureState_apply, conjTranspose_apply,
          x0, x1, hx01, hx01.symm, hstar_s106, hstar_s34]
      · linear_combination (175 / 8 : ℂ) * hs34_sq - (9275 / 136 : ℂ) * hs106_sq
      · linear_combination (45 / 4 : ℂ) * hs34_sq - (2385 / 68 : ℂ) * hs106_sq
      · linear_combination (25 / 8 : ℂ) * hs34_sq
      · linear_combination (9 / 8 : ℂ) * hs34_sq
      · linear_combination (45 / 4 : ℂ) * hs34_sq - (2385 / 68 : ℂ) * hs106_sq
      · linear_combination (63 / 8 : ℂ) * hs34_sq - (3339 / 136 : ℂ) * hs106_sq
    have hev_herm : (diagonal fun a ↦ (ev a : ℂ)).IsHermitian := by
      refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
      ext a; simp
    have hSjoint :
        Cslib.Quantum.vonNeumannEntropy
            (idTensorDepolarizingPower (Fin 1 → Fin 2) 1 (1 / 16)
              (Cslib.Quantum.pureState Ψ_R)) =
          (Real.negMulLog (225 / 272) + Real.negMulLog (25 / 272) +
            Real.negMulLog (9 / 272) + Real.negMulLog (13 / 272)) / Real.log 2 := by
      rw [hΩ_diag, Cslib.Quantum.vonNeumannEntropy_conj_isometry hUR_unit hev_herm,
        Cslib.Quantum.vonNeumannEntropy_diagonal, Fintype.sum_prod_type, sum_fun1_two,
        sum_fun1_two, sum_fun1_two]
      simp only [ev, x0, x1, hx01, hx01.symm, Prod.mk.injEq, and_self, ↓reduceIte, and_false,
        false_and]
      ring
    rw [hSout, hSjoint, sub_neg, div_lt_div_iff_of_pos_right hlog2_pos]
    simp only [Real.negMulLog]
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
    have h272 : Real.log (272 : ℝ) = 3 * Real.log 2 + Real.log 34 := by
      rw [show (272 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * 34 by norm_num,
        Real.log_mul (by positivity) (by norm_num), Real.log_pow]
      push_cast; ring
    have h225 : Real.log (225 : ℝ) = 2 * Real.log 3 + 2 * Real.log 5 := by
      rw [show (225 : ℝ) = (3 : ℝ) ^ (2 : ℕ) * (5 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    have h25 : Real.log (25 : ℝ) = 2 * Real.log 5 := by
      rw [show (25 : ℝ) = (5 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    have h9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    rw [h272, h225, h25, h9]
    have hbase : (3 : ℝ) ^ (117 : ℕ) * (5 : ℝ) ^ (125 : ℕ) * (13 : ℝ) ^ (3 : ℕ) * 2 <
        (2 : ℝ) ^ (204 : ℕ) * (23 : ℝ) ^ (46 : ℕ) * (11 : ℝ) ^ (22 : ℕ) := by norm_num
    have hpow4 := pow_lt_pow_left₀ hbase (by positivity) (by norm_num : 4 ≠ 0)
    have hlog_ineq :
        468 * Real.log 3 + 500 * Real.log 5 + 13 * Real.log 13 <
          816 * Real.log 2 + 184 * Real.log 23 + 88 * Real.log 11 := by
      have hlog4 := Real.log_lt_log (by positivity) hpow4
      have hlog13 : Real.log (13 : ℝ) < 4 * Real.log 2 := by
        have hlt : (13 : ℝ) < (2 : ℝ) ^ (4 : ℕ) := by norm_num
        have hl := Real.log_lt_log (by norm_num) hlt
        rw [Real.log_pow] at hl
        push_cast at hl
        exact hl
      rw [Real.log_pow, Real.log_pow,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow,
        Real.log_pow, Real.log_pow, Real.log_pow] at hlog4
      push_cast at hlog4
      linarith
    linarith
  have hne : ρ_R ≠ ρ_A := by
    intro h
    rw [h] at hRb
    linarith
  have hconf := confinement_and_separation_general hR_dm hA_dm
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hRa hRb hAa hAb
  have hcap := threshold_lower_bound_general (n := 1) (by norm_num) (by norm_num) (by norm_num)
    hA_dm hAa
  refine ⟨ρ_R, ρ_A, hR_dm, hA_dm, hne, hconf.1, hconf.2.1, hconf.2.2.1, ?_, ?_⟩
  · intro pR hpR h0R pA hpA h0A
    have h := hconf.2.2.2 pR hpR h0R pA hpA h0A
    linarith
  · intro p hp
    exact (hcap p hp).1.trans_le (hcap p hp).2

end Papers.arxiv_2608_15870
