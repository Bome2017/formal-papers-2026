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

public import Papers.arxiv_2606_31969.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Intertwining

import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

/-!
# Infinite-Bath Joint System-Thermometer Model and Energy Flows

Formalization of the composite system-thermometer Hilbert space, uncoupled Hamiltonian, lifted
system observables, factorized initial state, energy-conserving thermal processes, and system-bath
heat flows from Joye and Merkli, *The contact temperature of arbitrary quantum states*
(`arXiv:2606.31969v1`), Sections 2.3–2.4; see
`Papers.arxiv-2606.31969.JointShellProcess` for the total-energy shell decomposition, uniformity
and Haar randomness, and reduced thermal channel.

## Main declarations

- **Commensurability lower bound**: `IsCommensurateSpectrum.nat_le_of_pos`.
- **Joint Hilbert space and uncoupled Hamiltonian**: `JointSpace`, `jointBasis`, `jointHamiltonian`,
  `jointDomain`, `mem_jointDomain_iff_summable`, `mem_jointDomain_iff_summable_bath`,
  `dense_jointDomain`, `isSelfAdjoint_jointHamiltonian`, `isClosed_jointHamiltonian`,
  `jointHamiltonian_apply_basis`.
- **Lifted observables and factorized state**: `liftSystemOp`, `liftSystemHamiltonian`,
  `jointProductState`, `isPositive_jointProductState`, `jointProductState_mem_traceClass`,
  `operatorTrace_jointProductState`, `operatorTrace_jointProductState_eq_one`,
  `operatorTrace_liftSystemOp_single_comp`, `hasSum_inner_jointProductState_single`.
- **Thermal processes and energy flows**: `IsThermalProcess`,
  `IsThermalProcess.inner_basis_eq_zero_of_ne`, `isThermalProcess_iff_inner_eq_zero`,
  `isThermalProcess_iff_shell_inner_eq_zero`, `energyFlowA`,
  `energyFlowA_eq_re_operatorTrace_sub_densityOp`, `energyFlowA_add_const`, `energyFlowB`,
  `postInteraction_apply_mem_jointDomain`, `summable_postInteraction_bathEnergy`,
  `energyFlowA_add_energyFlowB`, `energyFlowA_systemGibbs`.

## Source correspondence

- `\label{sec:model}`: `IsCommensurateSpectrum.nat_le_of_pos`, `JointSpace`, `jointBasis`,
  `jointHamiltonian`, `jointDomain`, `mem_jointDomain_iff_summable_bath`, `liftSystemOp`,
  `liftSystemHamiltonian`, `jointProductState`.
- `\label{m1}`: `IsThermalProcess`, `IsThermalProcess.inner_basis_eq_zero_of_ne`,
  `isThermalProcess_iff_inner_eq_zero`, `isThermalProcess_iff_shell_inner_eq_zero`.
- `\label{EvarA}`: `energyFlowA`, `energyFlowA_eq_re_operatorTrace_sub_densityOp`,
  `energyFlowA_add_const`, `energyFlowB`, `postInteraction_apply_mem_jointDomain`,
  `summable_postInteraction_bathEnergy`, `energyFlowA_add_energyFlowB`, `energyFlowA_systemGibbs`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Topology UniformSpace
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace LinearPMap Matrix lp

namespace Papers.arxiv_2606_31969

/-! ### 1. Commensurability Step Lower Bound -/

private lemma strictMono_fin_nat_le {d : ℕ} {l : Fin d → ℕ} (hl : StrictMono l) :
    ∀ (k : ℕ) (hk : k < d), k ≤ l ⟨k, hk⟩
  | 0, _ => Nat.zero_le _
  | k + 1, hk =>
      have ih := strictMono_fin_nat_le hl k (Nat.lt_of_succ_lt hk)
      Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (hl (by simp [Fin.lt_def])))

/-- Under the commensurability condition `(S)`, every excited level `s` with `0 < s.1` forces the
inverse bath spacing `N` to be at least `s.1 / (ε s - ε 0)`. -/
theorem IsCommensurateSpectrum.nat_le_of_pos {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {s : Fin d} (hs : 0 < s.1) :
    (s.1 : ℝ) / (ε s - ε 0) ≤ N := by
  obtain ⟨hN, _, l, hl_mono, _, hε⟩ := isCommensurateSpectrum_iff.mp hS
  have hsl : s.1 ≤ l s := strictMono_fin_nat_le hl_mono s.1 s.2
  have hl_pos : (0 : ℝ) < (l s : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le hs hsl)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdiff : ε s - ε 0 = (l s : ℝ) / (N : ℝ) := by linarith [hε s]
  rw [div_le_iff₀ (by rw [hdiff]; exact div_pos hl_pos hN_pos), hdiff,
    mul_div_cancel₀ _ hN_pos.ne']
  exact_mod_cast hsl

/-! ### 2. Infinite-Bath Joint Hilbert Space and Uncoupled Hamiltonian -/

/-- Canonical concrete Hilbert space `\ell^2(\mathrm{Fin}\, d \times (\mathbb{N} \times`
`\mathrm{Fin}\, m_{\mathrm{B}}), \mathbb{C})` for the composite system-thermometer complex. -/
abbrev JointSpace (d m_B : ℕ) : Type := lp (fun _ : Fin d × (ℕ × Fin m_B) ↦ ℂ) 2

/-- Canonical orthonormal Hilbert basis of `JointSpace d m_B`. -/
def jointBasis (d m_B : ℕ) : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ (JointSpace d m_B) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (JointSpace d m_B))

theorem jointBasis_def (d m_B : ℕ) :
    jointBasis d m_B = HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (JointSpace d m_B)) := by
  rfl

@[simp, grind =]
theorem jointBasis_apply (d m_B : ℕ) (q : Fin d × (ℕ × Fin m_B)) :
    jointBasis d m_B q = lp.single (E := fun _ : Fin d × (ℕ × Fin m_B) ↦ ℂ) 2 q (1 : ℂ) := by
  rw [← (jointBasis d m_B).repr_symm_single]; rfl

section JointHamiltonian

variable {d m_B : ℕ} {H_AB : Type*} [NormedAddCommGroup H_AB] [InnerProductSpace ℂ H_AB]

/-- Uncoupled joint Hamiltonian `H_{\mathrm{AB}} = H_{\mathrm{A}} + H_{\mathrm{B}}` acting on `H_AB`
with eigenvalues `\varepsilon_j + \eta_k` in the product eigenbasis `ψAB`. -/
def jointHamiltonian (ε : Fin d → ℝ) (η : ℕ → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) : H_AB →ₗ.[ℂ] H_AB :=
  LinearPMap.unitaryConj ψAB.repr.symm
    (MeasureTheory.lpDiagonalOp (fun q : Fin d × (ℕ × Fin m_B) ↦ ((ε q.1 + η q.2.1 : ℝ) : ℂ)))

theorem jointHamiltonian_def (ε : Fin d → ℝ) (η : ℕ → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) :
    jointHamiltonian ε η ψAB = LinearPMap.unitaryConj ψAB.repr.symm
      (MeasureTheory.lpDiagonalOp (fun q : Fin d × (ℕ × Fin m_B) ↦ ((ε q.1 + η q.2.1 : ℝ) : ℂ))) :=
  by rfl

/-- Domain `\mathrm{dom}(H_{\mathrm{AB}})` of the uncoupled joint Hamiltonian. -/
def jointDomain (ε : Fin d → ℝ) (η : ℕ → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) : Submodule ℂ H_AB :=
  (jointHamiltonian ε η ψAB).domain

theorem jointDomain_def (ε : Fin d → ℝ) (η : ℕ → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) :
    jointDomain ε η ψAB = (jointHamiltonian ε η ψAB).domain := by rfl

@[simp, grind =]
theorem mem_jointDomain_iff (ε : Fin d → ℝ) (η : ℕ → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (x : H_AB) :
    x ∈ jointDomain ε η ψAB ↔ x ∈ (jointHamiltonian ε η ψAB).domain := by rfl

/-- Characterization of `jointDomain` by square-summability against the total energies
`\varepsilon_j + \eta_k`. -/
theorem mem_jointDomain_iff_summable (ε : Fin d → ℝ) (η : ℕ → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (x : H_AB) :
    x ∈ jointDomain ε η ψAB ↔
      Summable (fun q : Fin d × (ℕ × Fin m_B) ↦ |ε q.1 + η q.2.1| ^ 2 * ‖⟪ψAB q, x⟫_ℂ‖ ^ 2) := by
  rw [jointDomain_def, jointHamiltonian_def, LinearPMap.mem_unitaryConj_domain_iff]
  simp only [LinearIsometryEquiv.symm_symm, MeasureTheory.lpDiagonalOp_domain,
    MeasureTheory.mem_lpDiagonalOpDomain_iff_summable, HilbertBasis.repr_apply_apply,
    Complex.norm_real, Real.norm_eq_abs]

private lemma summable_norm_inner_sq (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (x : H_AB) : Summable (fun q : Fin d × (ℕ × Fin m_B) ↦ ‖⟪ψAB q, x⟫_ℂ‖ ^ 2) := by
  refine ((lp.memℓp (ψAB.repr x)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).congr fun q ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, HilbertBasis.repr_apply_apply]

/-- Equivalence of `jointDomain` with
`\mathcal{H}_{\mathrm{A}} \otimes \mathrm{dom}(H_{\mathrm{B}})` via bath-energy
square-summability. -/
theorem mem_jointDomain_iff_summable_bath (ε : Fin d → ℝ) (η : ℕ → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (x : H_AB) :
    x ∈ jointDomain ε η ψAB ↔
      Summable (fun q : Fin d × (ℕ × Fin m_B) ↦ |η q.2.1| ^ 2 * ‖⟪ψAB q, x⟫_ℂ‖ ^ 2) := by
  rw [mem_jointDomain_iff_summable]
  let M : ℝ := ∑ i : Fin d, |ε i|
  have hM : ∀ i : Fin d, |ε i| ≤ M := fun i ↦
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (ε j)) (Finset.mem_univ i)
  have hx := summable_norm_inner_sq ψAB x
  refine ⟨fun htot ↦ ?_, fun hbath ↦ ?_⟩
  · refine ((htot.mul_left 2).add (hx.mul_left (2 * M ^ 2))).of_nonneg_of_le
      (fun _ ↦ by positivity) fun q ↦ ?_
    have htri : |η q.2.1| ≤ |ε q.1 + η q.2.1| + M := by
      have h1 : |η q.2.1| = |(ε q.1 + η q.2.1) - ε q.1| := by ring_nf
      exact h1 ▸ (abs_sub _ _).trans (add_le_add_right (hM q.1) _)
    have hsq : |η q.2.1| ^ 2 ≤ 2 * |ε q.1 + η q.2.1| ^ 2 + 2 * M ^ 2 := by
      nlinarith [abs_nonneg (η q.2.1), sq_nonneg (|ε q.1 + η q.2.1| - M)]
    nlinarith [sq_nonneg ‖⟪ψAB q, x⟫_ℂ‖]
  · refine ((hbath.mul_left 2).add (hx.mul_left (2 * M ^ 2))).of_nonneg_of_le
      (fun _ ↦ by positivity) fun q ↦ ?_
    have htri : |ε q.1 + η q.2.1| ≤ |η q.2.1| + M := by
      linarith [abs_add_le (ε q.1) (η q.2.1), hM q.1]
    have hsq : |ε q.1 + η q.2.1| ^ 2 ≤ 2 * |η q.2.1| ^ 2 + 2 * M ^ 2 := by
      nlinarith [abs_nonneg (ε q.1 + η q.2.1), sq_nonneg (|η q.2.1| - M)]
    nlinarith [sq_nonneg ‖⟪ψAB q, x⟫_ℂ‖]

/-- Density of `jointDomain` in the joint Hilbert space `H_AB`. -/
theorem dense_jointDomain (ε : Fin d → ℝ) (η : ℕ → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) :
    Dense (jointDomain ε η ψAB : Set H_AB) := by
  rw [jointDomain_def, jointHamiltonian_def, LinearPMap.dense_unitaryConj_domain_iff]
  exact MeasureTheory.lpDiagonalOp_denseDomain _

/-- Self-adjointness of the uncoupled joint Hamiltonian `jointHamiltonian` on a complete joint
Hilbert space. -/
theorem isSelfAdjoint_jointHamiltonian [CompleteSpace H_AB] (ε : Fin d → ℝ) (η : ℕ → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) :
    IsSelfAdjoint (jointHamiltonian ε η ψAB) := by
  rw [jointHamiltonian_def]
  exact (MeasureTheory.isSelfAdjoint_hilbertBasis_diagonalOp_iff ψAB _).mpr
    fun q ↦ Complex.ofReal_im (ε q.1 + η q.2.1)

/-- Closedness of the uncoupled joint Hamiltonian `jointHamiltonian`. -/
theorem isClosed_jointHamiltonian (ε : Fin d → ℝ) (η : ℕ → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) :
    (jointHamiltonian ε η ψAB).IsClosed := by
  rw [jointHamiltonian_def, LinearPMap.isClosed_unitaryConj_iff]
  exact MeasureTheory.lpDiagonalOp_isClosed _

/-- Every basis vector `ψAB q` belongs to the domain of `jointHamiltonian`. -/
theorem jointBasis_mem_domain (ε : Fin d → ℝ) (η : ℕ → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (q : Fin d × (ℕ × Fin m_B)) :
    ψAB q ∈ (jointHamiltonian ε η ψAB).domain := by
  classical
  rw [jointHamiltonian_def, LinearPMap.mem_unitaryConj_domain_iff]
  simp only [LinearIsometryEquiv.symm_symm, ψAB.repr_self, MeasureTheory.lpDiagonalOp_domain]
  exact MeasureTheory.lpDiagonalOp_single_mem _ q 1

/-- Every basis vector `ψAB q` belongs to `jointDomain`. -/
theorem jointBasis_mem_jointDomain (ε : Fin d → ℝ) (η : ℕ → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (q : Fin d × (ℕ × Fin m_B)) :
    ψAB q ∈ jointDomain ε η ψAB := by
  exact jointBasis_mem_domain ε η ψAB q

/-- Eigenvalue action of `jointHamiltonian` on the basis states `ψAB q`. -/
@[simp]
theorem jointHamiltonian_apply_basis (ε : Fin d → ℝ) (η : ℕ → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (q : Fin d × (ℕ × Fin m_B)) :
    jointHamiltonian ε η ψAB ⟨ψAB q, jointBasis_mem_domain ε η ψAB q⟩ =
      ((ε q.1 + η q.2.1 : ℝ) : ℂ) • ψAB q := by
  classical
  let Λ : Fin d × (ℕ × Fin m_B) → ℂ := fun r ↦ ((ε r.1 + η r.2.1 : ℝ) : ℂ)
  have hmem : ψAB q ∈ (LinearPMap.unitaryConj ψAB.repr.symm
      (MeasureTheory.lpDiagonalOp Λ)).domain := jointBasis_mem_domain ε η ψAB q
  have heval : jointHamiltonian ε η ψAB ⟨ψAB q, jointBasis_mem_domain ε η ψAB q⟩ =
      LinearPMap.unitaryConj ψAB.repr.symm (MeasureTheory.lpDiagonalOp Λ) ⟨ψAB q, hmem⟩ := rfl
  rw [heval, LinearPMap.unitaryConj_apply]
  have hmem' := LinearPMap.mem_unitaryConj_domain_iff.mp hmem
  have hsingle : MeasureTheory.lpDiagonalOp Λ ⟨ψAB.repr.symm.symm (ψAB q), hmem'⟩ =
      Λ q • lp.single (E := fun _ : Fin d × (ℕ × Fin m_B) ↦ ℂ) 2 q 1 := by
    convert MeasureTheory.lpDiagonalOp_single Λ q 1 using 2; ext r; simp [ψAB.repr_self]
  rw [hsingle, map_smul, ψAB.repr_symm_single]

private lemma inner_jointHamiltonian_basis_left (ε : Fin d → ℝ) (η : ℕ → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (x : (jointHamiltonian ε η ψAB).domain) (q : Fin d × (ℕ × Fin m_B)) :
    ⟪ψAB q, jointHamiltonian ε η ψAB x⟫_ℂ =
      ((ε q.1 + η q.2.1 : ℝ) : ℂ) * ⟪ψAB q, (x : H_AB)⟫_ℂ := by
  let Λ : Fin d × (ℕ × Fin m_B) → ℂ := fun r ↦ ((ε r.1 + η r.2.1 : ℝ) : ℂ)
  have hmem : (x : H_AB) ∈ (LinearPMap.unitaryConj ψAB.repr.symm
      (MeasureTheory.lpDiagonalOp Λ)).domain := x.2
  have heval : jointHamiltonian ε η ψAB x =
      LinearPMap.unitaryConj ψAB.repr.symm (MeasureTheory.lpDiagonalOp Λ) ⟨x, hmem⟩ := rfl
  rw [heval, LinearPMap.unitaryConj_apply, ← ψAB.repr_apply_apply]
  simp only [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.symm_symm,
    MeasureTheory.lpDiagonalOp_apply, ψAB.repr_apply_apply, Λ]

end JointHamiltonian

/-! ### 3. Lifted System Operators and Factorized Initial State -/

section LiftedAndProduct

private lemma memℓp_sliceProj {d : ℕ} {ι : Type*} (j : Fin d)
    (f : lp (fun _ : Fin d × ι ↦ ℂ) 2) :
    Memℓp (fun p : ι ↦ f (j, p)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  exact ((lp.memℓp f).summable (by norm_num)).comp_injective fun _ _ h ↦ (Prod.mk.inj h).2

private def lpSliceProj {d : ℕ} {ι : Type*} (j : Fin d) :
    lp (fun _ : Fin d × ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun p ↦ f (j, p), memℓp_sliceProj j f⟩
      map_add' := fun _ _ ↦ by ext p; rfl
      map_smul' := fun _ _ ↦ by ext p; rfl }
    1 fun f ↦ by
      change ‖(⟨fun p ↦ f (j, p), memℓp_sliceProj j f⟩ : lp (fun _ : ι ↦ ℂ) 2)‖ ≤ 1 * ‖f‖
      rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
        lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_ofNat]
      have hf : Summable fun q : Fin d × ι ↦ ‖f q‖ ^ (2 : ℝ) :=
        (lp.memℓp f).summable (by norm_num)
      refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) ?_ (by norm_num)
      rw [hf.tsum_prod, tsum_fintype (f := fun i : Fin d ↦ ∑' p : ι, ‖f (i, p)‖ ^ (2 : ℝ))]
      exact Finset.single_le_sum (f := fun i : Fin d ↦ ∑' p : ι, ‖f (i, p)‖ ^ (2 : ℝ))
        (fun _ _ ↦ tsum_nonneg fun _ ↦ by positivity) (Finset.mem_univ j)

private lemma memℓp_sliceEmbed {d : ℕ} {ι : Type*} (i : Fin d)
    (g : lp (fun _ : ι ↦ ℂ) 2) :
    Memℓp (fun q : Fin d × ι ↦ if q.1 = i then g q.2 else 0) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hg : Summable fun p : ι ↦ ‖g p‖ ^ (2 : ℝ) := (lp.memℓp g).summable (by norm_num)
  rw [summable_prod_of_nonneg fun _ ↦ by positivity]
  refine ⟨fun i' ↦ ?_, (hasSum_fintype _).summable⟩
  by_cases hi : i' = i
  · subst hi
    simpa using hg
  · simp [hi]

private def lpSliceEmbed {d : ℕ} {ι : Type*} (i : Fin d) :
    lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d × ι ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨fun q ↦ if q.1 = i then g q.2 else 0, memℓp_sliceEmbed i g⟩
      map_add' := fun f g ↦ by
        ext q
        change (if q.1 = i then f q.2 + g q.2 else 0) =
          (if q.1 = i then f q.2 else 0) + (if q.1 = i then g q.2 else 0)
        split_ifs <;> simp
      map_smul' := fun c g ↦ by
        ext q
        change (if q.1 = i then c * g q.2 else 0) = c * (if q.1 = i then g q.2 else 0)
        split_ifs <;> simp }
    1 fun g ↦ by
      change ‖(⟨fun q ↦ if q.1 = i then g q.2 else 0, memℓp_sliceEmbed i g⟩ :
        lp (fun _ : Fin d × ι ↦ ℂ) 2)‖ ≤ 1 * ‖g‖
      rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
        lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_ofNat]
      have hfg : Summable fun q : Fin d × ι ↦
          ‖(if q.1 = i then g q.2 else 0 : ℂ)‖ ^ (2 : ℝ) :=
        (memℓp_sliceEmbed i g).summable (by norm_num)
      have hsum_eq : (∑' q : Fin d × ι, ‖(if q.1 = i then g q.2 else 0 : ℂ)‖ ^ (2 : ℝ)) =
          ∑' p : ι, ‖g p‖ ^ (2 : ℝ) := by
        rw [hfg.tsum_prod, tsum_fintype (f := fun i' : Fin d ↦
          ∑' p : ι, ‖(if i' = i then g p else 0 : ℂ)‖ ^ (2 : ℝ)), Finset.sum_eq_single i]
        · simp
        · intro i' _ hi'
          simp [hi']
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      exact le_of_eq (congrArg (fun s : ℝ ↦ s ^ (1 / (2 : ℝ))) hsum_eq)

variable {d m_B : ℕ} {H_AB : Type*} [NormedAddCommGroup H_AB] [InnerProductSpace ℂ H_AB]

private def sliceProjCLM (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (j : Fin d) :
    H_AB →L[ℂ] ThermometerSpace m_B :=
  (lpSliceProj j).comp (ψAB.repr.toContinuousLinearEquiv : H_AB →L[ℂ] JointSpace d m_B)

private def sliceEmbedCLM (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (i : Fin d) :
    ThermometerSpace m_B →L[ℂ] H_AB :=
  (ψAB.repr.symm.toContinuousLinearEquiv : JointSpace d m_B →L[ℂ] H_AB).comp (lpSliceEmbed i)

private lemma sliceProjCLM_apply_embed (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (i j : Fin d) (y : ThermometerSpace m_B) :
    sliceProjCLM ψAB i (sliceEmbedCLM ψAB j y) = if i = j then y else 0 := by
  ext p
  simp only [sliceProjCLM, sliceEmbedCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.apply_symm_apply]
  by_cases hij : i = j
  · subst hij; simp [lpSliceProj, lpSliceEmbed]
  · simp [lpSliceProj, lpSliceEmbed, hij]

private lemma sliceProjCLM_comp_sliceEmbedCLM (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (i j : Fin d) :
    sliceProjCLM ψAB i ∘L sliceEmbedCLM ψAB j =
      if i = j then ContinuousLinearMap.id ℂ (ThermometerSpace m_B) else 0 := by
  ext y; rw [ContinuousLinearMap.comp_apply, sliceProjCLM_apply_embed]; split_ifs <;> simp

private lemma sum_sliceEmbedCLM_comp_sliceProjCLM
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) :
    (∑ i : Fin d, sliceEmbedCLM ψAB i ∘L sliceProjCLM ψAB i) =
      ContinuousLinearMap.id ℂ H_AB := by
  ext x; apply ψAB.repr.injective; ext ⟨i₀, p⟩
  simp only [sum_apply, map_sum, lp.coeFn_sum, Finset.sum_apply, sliceEmbedCLM, sliceProjCLM,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.apply_symm_apply,
    ContinuousLinearMap.id_apply]
  rw [Finset.sum_eq_single i₀]
  · simp [lpSliceEmbed, lpSliceProj]
  · intro i _ hi; simp [lpSliceEmbed, lpSliceProj, hi.symm]
  · exact fun hi₀ ↦ (hi₀ (Finset.mem_univ i₀)).elim

private lemma sliceProjCLM_apply_basis (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (j i : Fin d) (p : ℕ × Fin m_B) :
    sliceProjCLM ψAB j (ψAB (i, p)) = if j = i then thermometerBasis m_B p else 0 := by
  classical
  ext p'
  simp only [sliceProjCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ψAB.repr_self, lpSliceProj,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte, thermometerBasis_apply, lp.single_apply]
    by_cases hpp : p' = p
    · subst hpp; simp
    · rw [Pi.single_eq_of_ne (M := fun _ ↦ ℂ) (i := (j, p)) (i' := (j, p'))
          (fun h ↦ hpp (Prod.mk.inj h).2) (1 : ℂ),
        Pi.single_eq_of_ne (M := fun _ ↦ ℂ) (i := p) (i' := p') hpp (1 : ℂ)]
  · simp only [hji, ↓reduceIte, lp.coeFn_zero, Pi.zero_apply, lp.single_apply]
    exact Pi.single_eq_of_ne (M := fun _ ↦ ℂ) (i := (i, p)) (i' := (j, p'))
      (fun h ↦ hji (Prod.mk.inj h).1) (1 : ℂ)

private lemma sliceEmbedCLM_apply_basis (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (i : Fin d) (p : ℕ × Fin m_B) :
    sliceEmbedCLM ψAB i (thermometerBasis m_B p) = ψAB (i, p) := by
  classical
  apply ψAB.repr.injective; ext ⟨i', p'⟩
  simp only [sliceEmbedCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.apply_symm_apply,
    ψAB.repr_self, thermometerBasis_apply, lpSliceEmbed, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, lp.single_apply]
  by_cases hi : i' = i
  · subst hi; simp only [↓reduceIte]
    by_cases hp : p' = p
    · subst hp; simp
    · rw [Pi.single_eq_of_ne (M := fun _ ↦ ℂ) (i := p) (i' := p') hp (1 : ℂ),
        Pi.single_eq_of_ne (M := fun _ ↦ ℂ) (i := (i', p)) (i' := (i', p'))
          (fun h ↦ hp (Prod.mk.inj h).2) (1 : ℂ)]
  · simp only [hi, ↓reduceIte]
    exact (Pi.single_eq_of_ne (M := fun _ ↦ ℂ) (i := (i, p)) (i' := (i', p'))
      (fun h ↦ hi (Prod.mk.inj h).1) (1 : ℂ)).symm

private lemma adjoint_sliceEmbedCLM [CompleteSpace H_AB]
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (i : Fin d) :
    ContinuousLinearMap.adjoint (sliceEmbedCLM ψAB i) = sliceProjCLM ψAB i := by
  refine Eq.symm ((ContinuousLinearMap.eq_adjoint_iff
    (sliceProjCLM ψAB i) (sliceEmbedCLM ψAB i)).mpr fun x y ↦ ?_)
  simp only [sliceEmbedCLM, sliceProjCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [← ψAB.repr.inner_map_map, LinearIsometryEquiv.apply_symm_apply, lp.inner_eq_tsum,
    lp.inner_eq_tsum]
  have hs := lp.summable_inner (𝕜 := ℂ) (ψAB.repr x) (lpSliceEmbed i y)
  rw [hs.tsum_prod, tsum_fintype (f := fun i' : Fin d ↦
    ∑' p : ℕ × Fin m_B, ⟪(ψAB.repr x) (i', p), (lpSliceEmbed i y) (i', p)⟫_ℂ),
    Finset.sum_eq_single i]
  · refine (tsum_congr fun p ↦ ?_).symm; simp [lpSliceEmbed, lpSliceProj]
  · intro i' _ hi'; simp [lpSliceEmbed, hi']
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

/-- Internal tensor-product lift `M \otimes T` on `H_AB` for `M : Matrix (Fin d) (Fin d) ℂ` and
`T : ThermometerSpace m_B →L[ℂ] ThermometerSpace m_B`. -/
private def matrixLift (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (T : ThermometerSpace m_B →L[ℂ] ThermometerSpace m_B)
    (M : Matrix (Fin d) (Fin d) ℂ) : H_AB →L[ℂ] H_AB :=
  ∑ i : Fin d, ∑ j : Fin d, M i j • (sliceEmbedCLM ψAB i ∘L T ∘L sliceProjCLM ψAB j)

private lemma matrixLift_comp (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (T₁ T₂ : ThermometerSpace m_B →L[ℂ] ThermometerSpace m_B)
    (M N : Matrix (Fin d) (Fin d) ℂ) :
    matrixLift ψAB T₁ M ∘L matrixLift ψAB T₂ N = matrixLift ψAB (T₁ ∘L T₂) (M * N) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hlhs : (matrixLift ψAB T₁ M ∘L matrixLift ψAB T₂ N) x =
      ∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin d,
        (M i k * N k j) • sliceEmbedCLM ψAB i (T₁ (T₂ (sliceProjCLM ψAB j x))) := by
    simp only [matrixLift, ContinuousLinearMap.comp_apply, sum_apply, smul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_sum, map_smul, sliceProjCLM_apply_embed, Finset.smul_sum, smul_smul]
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk; exact Finset.sum_eq_zero fun j _ ↦ by simp [hlk.symm]
    · exact fun hk ↦ (hk (Finset.mem_univ k)).elim
  rw [hlhs]
  simp only [matrixLift, sum_apply, smul_apply, ContinuousLinearMap.comp_apply, Matrix.mul_apply,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

private lemma matrixLift_apply_basis (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (T : ThermometerSpace m_B →L[ℂ] ThermometerSpace m_B)
    (M : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) (p : ℕ × Fin m_B) :
    matrixLift ψAB T M (ψAB (j, p)) =
      ∑ i : Fin d, M i j • sliceEmbedCLM ψAB i (T (thermometerBasis m_B p)) := by
  simp only [matrixLift, sum_apply, smul_apply, ContinuousLinearMap.comp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · rw [sliceProjCLM_apply_basis]; simp
  · intro j' _ hj'; rw [sliceProjCLM_apply_basis]; simp [hj']
  · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

private lemma adjoint_matrixLift [CompleteSpace H_AB]
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (T : ThermometerSpace m_B →L[ℂ] ThermometerSpace m_B) (M : Matrix (Fin d) (Fin d) ℂ) :
    ContinuousLinearMap.adjoint (matrixLift ψAB T M) =
      matrixLift ψAB (ContinuousLinearMap.adjoint T) Mᴴ := by
  have hadj_proj : ∀ j : Fin d,
      ContinuousLinearMap.adjoint (sliceProjCLM ψAB j) = sliceEmbedCLM ψAB j := fun j ↦ by
    rw [← adjoint_sliceEmbedCLM ψAB j, ContinuousLinearMap.adjoint_adjoint]
  simp only [matrixLift, map_sum, map_smulₛₗ, ContinuousLinearMap.adjoint_comp,
    adjoint_sliceEmbedCLM, hadj_proj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.conjTranspose_apply, ContinuousLinearMap.comp_assoc]

/-- Bounded operator `M \otimes I_{\mathrm{B}}` on `H_AB` lifting a `d × d` system matrix `M` with
respect to `ψAB`. -/
def liftSystemOp (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (M : Matrix (Fin d) (Fin d) ℂ) : H_AB →L[ℂ] H_AB :=
  matrixLift ψAB (ContinuousLinearMap.id ℂ (ThermometerSpace m_B)) M

@[simp]
theorem liftSystemOp_zero (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) :
    liftSystemOp ψAB (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by simp [liftSystemOp, matrixLift]

@[simp]
theorem liftSystemOp_one (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) :
    liftSystemOp ψAB (1 : Matrix (Fin d) (Fin d) ℂ) = ContinuousLinearMap.id ℂ H_AB := by
  simp only [liftSystemOp, matrixLift, ContinuousLinearMap.id_comp]
  have h1 : ∀ i : Fin d,
      (∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℂ) i j •
        (sliceEmbedCLM ψAB i ∘L sliceProjCLM ψAB j)) =
      sliceEmbedCLM ψAB i ∘L sliceProjCLM ψAB i := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
  simp_rw [h1]
  exact sum_sliceEmbedCLM_comp_sliceProjCLM ψAB

@[simp]
theorem liftSystemOp_add (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (M N : Matrix (Fin d) (Fin d) ℂ) :
    liftSystemOp ψAB (M + N) = liftSystemOp ψAB M + liftSystemOp ψAB N := by
  simp only [liftSystemOp, matrixLift, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

@[simp]
theorem liftSystemOp_smul (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (c : ℂ) (M : Matrix (Fin d) (Fin d) ℂ) :
    liftSystemOp ψAB (c • M) = c • liftSystemOp ψAB M := by
  simp only [liftSystemOp, matrixLift, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private lemma liftSystemOp_single_one (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (i₀ j₀ : Fin d) :
    liftSystemOp ψAB (Matrix.single i₀ j₀ (1 : ℂ)) =
      sliceEmbedCLM ψAB i₀ ∘L sliceProjCLM ψAB j₀ := by
  simp only [liftSystemOp, matrixLift, ContinuousLinearMap.id_comp]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [hj.symm]
    · exact fun hj₀ ↦ (hj₀ (Finset.mem_univ j₀)).elim
  · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]
  · exact fun hi₀ ↦ (hi₀ (Finset.mem_univ i₀)).elim

theorem liftSystemOp_eq_sum_single (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    liftSystemOp ψAB M =
      ∑ i : Fin d, ∑ j : Fin d, M i j • liftSystemOp ψAB (Matrix.single i j (1 : ℂ)) := by
  simp_rw [liftSystemOp_single_one]; simp [liftSystemOp, matrixLift]

theorem liftSystemOp_apply_basis (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (M : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) (p : ℕ × Fin m_B) :
    liftSystemOp ψAB M (ψAB (j, p)) = ∑ i : Fin d, M i j • ψAB (i, p) := by
  rw [liftSystemOp, matrixLift_apply_basis]
  simp_rw [ContinuousLinearMap.id_apply, sliceEmbedCLM_apply_basis]

@[simp]
theorem liftSystemOp_mul (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (M N : Matrix (Fin d) (Fin d) ℂ) :
    liftSystemOp ψAB (M * N) = liftSystemOp ψAB M ∘L liftSystemOp ψAB N := by
  simp [liftSystemOp, matrixLift_comp]

@[simp, grind =]
theorem inner_liftSystemOp_basis (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (M : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) (p p' : ℕ × Fin m_B) :
    ⟪ψAB (i, p), liftSystemOp ψAB M (ψAB (j, p'))⟫_ℂ = if p = p' then M i j else 0 := by
  classical
  rw [liftSystemOp_apply_basis, inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_right]
    by_cases hpp : p = p'
    · subst hpp; rw [inner_self_eq_norm_sq_to_K, ψAB.orthonormal.1 (i, p)]; simp
    · rw [ψAB.orthonormal.2 (fun h ↦ hpp (Prod.mk.inj h).2)]; simp [hpp]
  · intro i' _ hi'; rw [inner_smul_right, ψAB.orthonormal.2 (fun h ↦ hi' (Prod.mk.inj h).1.symm)]
    simp
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

theorem adjoint_liftSystemOp [CompleteSpace H_AB]
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (M : Matrix (Fin d) (Fin d) ℂ) :
    ContinuousLinearMap.adjoint (liftSystemOp ψAB M) = liftSystemOp ψAB Mᴴ := by
  simp [liftSystemOp, adjoint_matrixLift, ContinuousLinearMap.adjoint_id]

/-- Bounded lifted system Hamiltonian `H_{\mathrm{A}} \otimes I_{\mathrm{B}}` on `H_AB`. -/
def liftSystemHamiltonian (ε : Fin d → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) : H_AB →L[ℂ] H_AB :=
  liftSystemOp ψAB (systemHamiltonianMatrix ε)

theorem liftSystemHamiltonian_def (ε : Fin d → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) :
    liftSystemHamiltonian ε ψAB = liftSystemOp ψAB (systemHamiltonianMatrix ε) := by rfl

@[simp, grind =]
theorem liftSystemHamiltonian_apply_basis (ε : Fin d → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (q : Fin d × (ℕ × Fin m_B)) :
    liftSystemHamiltonian ε ψAB (ψAB q) = (ε q.1 : ℂ) • ψAB q := by
  rcases q with ⟨j, p⟩
  rw [liftSystemHamiltonian_def, liftSystemOp_apply_basis, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

/-- Factorized initial system-bath operator `X \otimes \tau_\beta` on `H_AB`. -/
def jointProductState (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (X : Matrix (Fin d) (Fin d) ℂ) (η : ℕ → ℝ) (β : ℝ) : H_AB →L[ℂ] H_AB :=
  matrixLift ψAB (bathGibbsOp η (thermometerBasis m_B) β) X

@[simp]
theorem jointProductState_zero (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (η : ℕ → ℝ) (β : ℝ) :
    jointProductState ψAB (0 : Matrix (Fin d) (Fin d) ℂ) η β = 0 := by
  simp [jointProductState, matrixLift]

@[simp]
theorem jointProductState_add (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (X Y : Matrix (Fin d) (Fin d) ℂ) (η : ℕ → ℝ) (β : ℝ) :
    jointProductState ψAB (X + Y) η β =
      jointProductState ψAB X η β + jointProductState ψAB Y η β := by
  simp only [jointProductState, matrixLift, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

@[simp]
theorem jointProductState_smul (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (c : ℂ) (X : Matrix (Fin d) (Fin d) ℂ) (η : ℕ → ℝ) (β : ℝ) :
    jointProductState ψAB (c • X) η β = c • jointProductState ψAB X η β := by
  simp only [jointProductState, matrixLift, Matrix.smul_apply, smul_eq_mul, mul_smul,
    Finset.smul_sum]

theorem jointProductState_apply_basis (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (X : Matrix (Fin d) (Fin d) ℂ) (η : ℕ → ℝ) (β : ℝ) (j : Fin d) (p : ℕ × Fin m_B) :
    jointProductState ψAB X η β (ψAB (j, p)) =
      ∑ i : Fin d, (X i j * (bathGibbsWeight m_B η β p.1 : ℂ)) • ψAB (i, p) := by
  rcases p with ⟨k, m⟩
  rw [jointProductState, matrixLift_apply_basis]
  simp_rw [bathGibbsOp_apply_basis, map_smul, sliceEmbedCLM_apply_basis, smul_smul]

@[simp, grind =]
theorem inner_jointProductState_basis (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (X : Matrix (Fin d) (Fin d) ℂ) (η : ℕ → ℝ) (β : ℝ) (i j : Fin d) (p p' : ℕ × Fin m_B) :
    ⟪ψAB (i, p), jointProductState ψAB X η β (ψAB (j, p'))⟫_ℂ =
      if p = p' then X i j * (bathGibbsWeight m_B η β p.1 : ℂ) else 0 := by
  classical
  rw [jointProductState_apply_basis, inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_right]
    by_cases hpp : p = p'
    · subst hpp; rw [inner_self_eq_norm_sq_to_K, ψAB.orthonormal.1 (i, p)]; simp
    · rw [ψAB.orthonormal.2 (fun h ↦ hpp (Prod.mk.inj h).2)]; simp [hpp]
  · intro i' _ hi'; rw [inner_smul_right, ψAB.orthonormal.2 (fun h ↦ hi' (Prod.mk.inj h).1.symm)]
    simp
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

theorem liftSystemOp_comp_jointProductState (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (M X : Matrix (Fin d) (Fin d) ℂ) (η : ℕ → ℝ) (β : ℝ) :
    liftSystemOp ψAB M ∘L jointProductState ψAB X η β = jointProductState ψAB (M * X) η β := by
  simp [liftSystemOp, jointProductState, matrixLift_comp]

theorem jointProductState_comp_liftSystemOp (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (X N : Matrix (Fin d) (Fin d) ℂ) (η : ℕ → ℝ) (β : ℝ) :
    jointProductState ψAB X η β ∘L liftSystemOp ψAB N = jointProductState ψAB (X * N) η β := by
  simp [liftSystemOp, jointProductState, matrixLift_comp]

section CompleteProduct

variable [CompleteSpace H_AB]

theorem adjoint_jointProductState (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (X : Matrix (Fin d) (Fin d) ℂ) (η : ℕ → ℝ) (β : ℝ) :
    ContinuousLinearMap.adjoint (jointProductState ψAB X η β) =
      jointProductState ψAB Xᴴ η β := by
  rw [jointProductState, adjoint_matrixLift,
    (isSelfAdjoint_bathGibbsOp η (thermometerBasis m_B) β).adjoint_eq]
  rfl

private lemma isPositive_jointProductState_one
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (η : ℕ → ℝ) (β : ℝ) :
    (jointProductState ψAB (1 : Matrix (Fin d) (Fin d) ℂ) η β).IsPositive := by
  have hsa : IsSelfAdjoint (jointProductState ψAB (1 : Matrix (Fin d) (Fin d) ℂ) η β) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_jointProductState,
      Matrix.conjTranspose_one]
  refine ⟨hsa.isSymmetric, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  change 0 ≤ RCLike.re ⟪jointProductState ψAB 1 η β x, x⟫_ℂ
  rw [← inner_conj_symm (jointProductState ψAB 1 η β x) x, RCLike.conj_re]
  simp only [jointProductState, matrixLift, sum_apply, smul_apply, inner_sum,
    ← RCLike.reCLM_apply, map_sum]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.one_apply_eq, one_smul, ContinuousLinearMap.comp_apply, RCLike.reCLM_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_sliceEmbedCLM]
    exact (isPositive_bathGibbsOp η (thermometerBasis m_B) β).re_inner_self_nonneg _
  · simp [hij]

/-- Positivity of the factorized state `jointProductState` whenever `\rho` is positive
semidefinite. -/
theorem isPositive_jointProductState (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef) (η : ℕ → ℝ) (β : ℝ) :
    (jointProductState ψAB ρ η β).IsPositive := by
  obtain ⟨B, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hρ
  have hfac : jointProductState ψAB (Bᴴ * B) η β =
      ContinuousLinearMap.adjoint (liftSystemOp ψAB B) ∘L
        jointProductState ψAB 1 η β ∘L liftSystemOp ψAB B := by
    rw [adjoint_liftSystemOp, jointProductState_comp_liftSystemOp, Matrix.one_mul,
      liftSystemOp_comp_jointProductState]
  rw [hfac]
  have hsa : IsSelfAdjoint
      (ContinuousLinearMap.adjoint (liftSystemOp ψAB B) ∘L
        jointProductState ψAB 1 η β ∘L liftSystemOp ψAB B) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      adjoint_jointProductState, Matrix.conjTranspose_one, ContinuousLinearMap.comp_assoc]
  refine ⟨hsa.isSymmetric, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  change 0 ≤ RCLike.re ⟪(ContinuousLinearMap.adjoint (liftSystemOp ψAB B) ∘L
    jointProductState ψAB 1 η β ∘L liftSystemOp ψAB B) x, x⟫_ℂ
  rw [← inner_conj_symm _ x, RCLike.conj_re]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  exact (isPositive_jointProductState_one ψAB η β).re_inner_self_nonneg _

private lemma comp_left_mem_traceClass {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (L : F →L[ℂ] G) {T : E →L[ℂ] F}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E F).finiteSubmodule) :
    L ∘L T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E G).finiteSubmodule :=
  TauCeti.mem_nuclearOperators_iff_mem_traceClass.mp
    (TauCeti.comp_left_mem_nuclearOperators L
      (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mpr hT))

private lemma comp_right_mem_traceClass {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {T : F →L[ℂ] G}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge F G).finiteSubmodule)
    (R : E →L[ℂ] F) :
    T ∘L R ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E G).finiteSubmodule :=
  TauCeti.mem_nuclearOperators_iff_mem_traceClass.mp
    (TauCeti.comp_right_mem_nuclearOperators
      (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mpr hT) R)

private lemma comp_sandwich_mem_traceClass {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) (T : E →L[ℂ] E) (R : F →L[ℂ] E)
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E E).finiteSubmodule) :
    L ∘L T ∘L R ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge F F).finiteSubmodule :=
  comp_left_mem_traceClass L (comp_right_mem_traceClass hT R)

private lemma matrixLift_mem_traceClass (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    {T : ThermometerSpace m_B →L[ℂ] ThermometerSpace m_B}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (ThermometerSpace m_B) (ThermometerSpace m_B)).finiteSubmodule)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    matrixLift ψAB T X ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H_AB H_AB).finiteSubmodule :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (comp_sandwich_mem_traceClass (sliceEmbedCLM ψAB i) T
      (sliceProjCLM ψAB j) hT)

private lemma operatorTrace_smul_any {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (c : ℂ) (T : H →L[ℂ] H) :
    (c • T).operatorTrace = c * T.operatorTrace := by
  rw [ContinuousLinearMap.operatorTrace_def, ContinuousLinearMap.operatorTrace_def]
  simp only [smul_apply, inner_smul_right, tsum_mul_left]

private lemma operatorTrace_finset_sum_of_mem_traceClass {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (s : Finset ι) (f : ι → H →L[ℂ] H)
    (hf : ∀ i ∈ s, f i ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    (∑ i ∈ s, f i).operatorTrace = ∑ i ∈ s, (f i).operatorTrace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ContinuousLinearMap.operatorTrace_def]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has,
      ContinuousLinearMap.operatorTrace_add_of_mem_traceClass (hf a (Finset.mem_insert_self a s))
        (Submodule.sum_mem _ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma operatorTrace_matrixLift (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    {T : ThermometerSpace m_B →L[ℂ] ThermometerSpace m_B}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (ThermometerSpace m_B) (ThermometerSpace m_B)).finiteSubmodule)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    (matrixLift ψAB T X).operatorTrace = X.trace * T.operatorTrace := by
  rw [matrixLift, operatorTrace_finset_sum_of_mem_traceClass]
  · simp_rw [Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [operatorTrace_finset_sum_of_mem_traceClass]
    · rw [Finset.sum_eq_single i]
      · rw [operatorTrace_smul_any, ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass
            (comp_right_mem_traceClass hT (sliceProjCLM ψAB i)) (sliceEmbedCLM ψAB i)]
        have hassoc : (T ∘L sliceProjCLM ψAB i) ∘L sliceEmbedCLM ψAB i =
            T ∘L (sliceProjCLM ψAB i ∘L sliceEmbedCLM ψAB i) := rfl
        rw [hassoc, sliceProjCLM_comp_sliceEmbedCLM]; simp
      · intro j _ hji
        rw [operatorTrace_smul_any, ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass
            (comp_right_mem_traceClass hT (sliceProjCLM ψAB j)) (sliceEmbedCLM ψAB i)]
        have hassoc : (T ∘L sliceProjCLM ψAB j) ∘L sliceEmbedCLM ψAB i =
            T ∘L (sliceProjCLM ψAB j ∘L sliceEmbedCLM ψAB i) := rfl
        rw [hassoc, sliceProjCLM_comp_sliceEmbedCLM]
        simp [hji, ContinuousLinearMap.operatorTrace_def]
      · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
    · exact fun j _ ↦ Submodule.smul_mem _ _
        (comp_sandwich_mem_traceClass (sliceEmbedCLM ψAB i) T (sliceProjCLM ψAB j) hT)
  · exact fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (comp_sandwich_mem_traceClass (sliceEmbedCLM ψAB i) T (sliceProjCLM ψAB j) hT)

private lemma bathGibbsOp_mem_traceClass_uncond (η : ℕ → ℝ) (β : ℝ) :
    bathGibbsOp η (thermometerBasis m_B) β ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (ThermometerSpace m_B) (ThermometerSpace m_B)).finiteSubmodule := by
  by_cases hsum : Summable fun k : ℕ ↦ Real.exp (-β * η k)
  · exact bathGibbsOp_mem_traceClass (thermometerBasis m_B) hsum
  · have hp0 : bathPartition m_B η β = 0 := by
      rw [bathPartition_def, tsum_eq_zero_of_not_summable hsum, mul_zero]
    have hzero : bathGibbsOp η (thermometerBasis m_B) β = 0 := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      have hs := ((thermometerBasis m_B).hasSum_repr x).mapL
        (bathGibbsOp η (thermometerBasis m_B) β)
      refine (hs.congr_fun fun ⟨k, m⟩ ↦ ?_).unique hasSum_zero
      have hw0 : bathGibbsWeight m_B η β k = 0 := by rw [bathGibbsWeight_def, hp0, div_zero]
      rw [map_smul, bathGibbsOp_apply_basis, hw0, Complex.ofReal_zero, zero_smul, smul_zero]
    rw [hzero]; exact Submodule.zero_mem _

/-- Left composition of any trace-class joint operator with `liftSystemOp ψAB M` stays in the
trace class. -/
theorem liftSystemOp_comp_mem_traceClass (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (M : Matrix (Fin d) (Fin d) ℂ) {T : H_AB →L[ℂ] H_AB}
    (hT : T ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H_AB H_AB).finiteSubmodule) :
    liftSystemOp ψAB M ∘L T ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H_AB H_AB).finiteSubmodule := by
  exact comp_left_mem_traceClass (liftSystemOp ψAB M) hT

private lemma inner_liftSystemOp_single_comp_basis
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (T : H_AB →L[ℂ] H_AB) (i j r : Fin d) (p : ℕ × Fin m_B) :
    ⟪ψAB (r, p), (liftSystemOp ψAB (Matrix.single j i (1 : ℂ)) ∘L T) (ψAB (r, p))⟫_ℂ =
      if r = j then ⟪ψAB (i, p), T (ψAB (j, p))⟫_ℂ else 0 := by
  rw [liftSystemOp_single_one, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, adjoint_sliceEmbedCLM, sliceProjCLM_apply_basis]
  by_cases hrj : r = j
  · subst hrj
    simp only [↓reduceIte, ← adjoint_sliceEmbedCLM ψAB i, ContinuousLinearMap.adjoint_inner_right,
      sliceEmbedCLM_apply_basis]
  · simp [Ne.symm hrj, hrj]

/-- Summability of the bath-basis diagonal pairings `p ↦ ⟪ψAB (i, p), T (ψAB (j, p))⟫_ℂ` for any
trace-class operator `T` on `H_AB`. -/
theorem summable_inner_slice_of_mem_traceClass
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {T : H_AB →L[ℂ] H_AB}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H_AB H_AB).finiteSubmodule)
    (i j : Fin d) :
    Summable fun p : ℕ × Fin m_B ↦ ⟪ψAB (i, p), T (ψAB (j, p))⟫_ℂ := by
  have hS := liftSystemOp_comp_mem_traceClass ψAB (Matrix.single j i (1 : ℂ)) hT
  have hnorm := (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hS ψAB).of_norm
  refine (hnorm.comp_injective (i := fun p : ℕ × Fin m_B ↦ (j, p))
    fun _ _ h ↦ (Prod.mk.inj h).2).congr fun p ↦ ?_
  dsimp only [Function.comp_apply]
  rw [inner_liftSystemOp_single_comp_basis, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

/-- Partial-trace identity expressing the operator trace of
`liftSystemOp ψAB (Matrix.single j i 1) ∘L T` as the bath-index series
`∑' p, ⟪ψAB (i, p), T (ψAB (j, p))⟫_ℂ`. -/
theorem operatorTrace_liftSystemOp_single_comp
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {T : H_AB →L[ℂ] H_AB}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H_AB H_AB).finiteSubmodule)
    (i j : Fin d) :
    (liftSystemOp ψAB (Matrix.single j i (1 : ℂ)) ∘L T).operatorTrace =
      ∑' p : ℕ × Fin m_B, ⟪ψAB (i, p), T (ψAB (j, p))⟫_ℂ := by
  have hS := liftSystemOp_comp_mem_traceClass ψAB (Matrix.single j i (1 : ℂ)) hT
  have hs := (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hS ψAB).of_norm
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hS ψAB,
    hs.tsum_prod, tsum_fintype (f := fun r : Fin d ↦
      ∑' p : ℕ × Fin m_B,
        ⟪ψAB (r, p), (liftSystemOp ψAB (Matrix.single j i (1 : ℂ)) ∘L T) (ψAB (r, p))⟫_ℂ),
    Finset.sum_eq_single j]
  · refine tsum_congr fun p ↦ ?_
    rw [inner_liftSystemOp_single_comp_basis, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  · intro r _ hrj
    refine (tsum_congr fun p ↦ ?_).trans tsum_zero
    rw [inner_liftSystemOp_single_comp_basis]; simp [hrj]
  · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

/-- Bath-eigenbasis expansion of the matrix element of
`jointProductState ψAB (Matrix.single i' j' 1) η β` between arbitrary vectors `x, y ∈ H_AB`. -/
theorem hasSum_inner_jointProductState_single
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (i' j' : Fin d)
    (η : ℕ → ℝ) (β : ℝ) (x y : H_AB) :
    HasSum
      (fun p' : ℕ × Fin m_B ↦
        (bathGibbsWeight m_B η β p'.1 : ℂ) * ⟪x, ψAB (i', p')⟫_ℂ * ⟪ψAB (j', p'), y⟫_ℂ)
      ⟪x, jointProductState ψAB (Matrix.single i' j' (1 : ℂ)) η β y⟫_ℂ := by
  have hsingle : jointProductState ψAB (Matrix.single i' j' (1 : ℂ)) η β =
      sliceEmbedCLM ψAB i' ∘L bathGibbsOp η (thermometerBasis m_B) β ∘L sliceProjCLM ψAB j' := by
    simp only [jointProductState, matrixLift]
    rw [Finset.sum_eq_single i']
    · rw [Finset.sum_eq_single j']
      · simp
      · intro j _ hj; simp [hj.symm]
      · exact fun hj' ↦ (hj' (Finset.mem_univ j')).elim
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]
    · exact fun hi' ↦ (hi' (Finset.mem_univ i')).elim
  rw [hsingle, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, adjoint_sliceEmbedCLM]
  have hs := ((thermometerBasis m_B).hasSum_repr (sliceProjCLM ψAB j' y)).mapL
    ((innerSL ℂ (sliceProjCLM ψAB i' x)).comp (bathGibbsOp η (thermometerBasis m_B) β))
  refine hs.congr_fun fun ⟨k, m⟩ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul,
    bathGibbsOp_apply_basis, (thermometerBasis m_B).repr_apply_apply, smul_eq_mul]
  have h1 : ⟪thermometerBasis m_B (k, m), sliceProjCLM ψAB j' y⟫_ℂ = ⟪ψAB (j', (k, m)), y⟫_ℂ := by
    rw [← adjoint_sliceEmbedCLM ψAB j', ContinuousLinearMap.adjoint_inner_right,
      sliceEmbedCLM_apply_basis]
  have h2 : ⟪sliceProjCLM ψAB i' x, thermometerBasis m_B (k, m)⟫_ℂ = ⟪x, ψAB (i', (k, m))⟫_ℂ := by
    rw [← adjoint_sliceEmbedCLM ψAB i', ContinuousLinearMap.adjoint_inner_left,
      sliceEmbedCLM_apply_basis]
  rw [h1, h2]; ring

/-- Trace-class membership of the factorized state `jointProductState`. -/
theorem jointProductState_mem_traceClass (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (X : Matrix (Fin d) (Fin d) ℂ) (η : ℕ → ℝ) (β : ℝ) :
    jointProductState ψAB X η β ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H_AB H_AB).finiteSubmodule := by
  exact matrixLift_mem_traceClass ψAB (bathGibbsOp_mem_traceClass_uncond η β) X

/-- Operator trace of `jointProductState ψAB X η β` equals `X.trace` when the bath partition
series converges and `m_B > 0`. -/
theorem operatorTrace_jointProductState [NeZero m_B]
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (X : Matrix (Fin d) (Fin d) ℂ) {η : ℕ → ℝ} {β : ℝ}
    (hsum : Summable fun k : ℕ ↦ Real.exp (-β * η k)) :
    (jointProductState ψAB X η β).operatorTrace = X.trace := by
  rw [jointProductState, operatorTrace_matrixLift ψAB (bathGibbsOp_mem_traceClass_uncond η β) X,
    operatorTrace_bathGibbsOp (thermometerBasis m_B) hsum, mul_one]

/-- Normalization of `jointProductState ψAB ρ η β` to unit trace for any system density matrix
`\rho` when `m_B > 0` and the bath partition series converges. -/
theorem operatorTrace_jointProductState_eq_one [NeZero m_B]
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix) {η : ℕ → ℝ} {β : ℝ}
    (hsum : Summable fun k : ℕ ↦ Real.exp (-β * η k)) :
    (jointProductState ψAB ρ η β).operatorTrace = 1 := by
  rw [operatorTrace_jointProductState ψAB ρ hsum, hρ.trace]

end CompleteProduct

end LiftedAndProduct

/-! ### 4. Thermal Processes, Selection Rule, and System-Bath Energy Flows -/

section ThermalProcessAndFlow

variable {d m_B : ℕ} {H_AB : Type*} [NormedAddCommGroup H_AB] [InnerProductSpace ℂ H_AB]

/-- A unitary operator `U` on `H_AB` is a thermal process (`[U, H_{\mathrm{AB}}] = 0`) if it
preserves `jointDomain` and intertwines `jointHamiltonian` with itself on `jointDomain`. -/
def IsThermalProcess (ε : Fin d → ℝ) (η : ℕ → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (U : H_AB ≃ₗᵢ[ℂ] H_AB) : Prop :=
  (jointHamiltonian ε η ψAB).Intertwines (jointHamiltonian ε η ψAB)
    U.toLinearIsometry.toContinuousLinearMap

theorem isThermalProcess_def (ε : Fin d → ℝ) (η : ℕ → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (U : H_AB ≃ₗᵢ[ℂ] H_AB) :
    IsThermalProcess ε η ψAB U =
      (jointHamiltonian ε η ψAB).Intertwines (jointHamiltonian ε η ψAB)
        U.toLinearIsometry.toContinuousLinearMap := by rfl

theorem IsThermalProcess.mem_jointDomain {ε : Fin d → ℝ} {η : ℕ → ℝ}
    {ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB} {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsThermalProcess ε η ψAB U) {x : H_AB} (hx : x ∈ jointDomain ε η ψAB) :
    U x ∈ jointDomain ε η ψAB := by
  exact LinearPMap.Intertwines.mem_domain hU ⟨x, hx⟩

theorem IsThermalProcess.commute_jointHamiltonian {ε : Fin d → ℝ} {η : ℕ → ℝ}
    {ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB} {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsThermalProcess ε η ψAB U) (x : (jointHamiltonian ε η ψAB).domain) :
    jointHamiltonian ε η ψAB
        ⟨U x, (mem_jointDomain_iff ε η ψAB (U x)).mp
          (hU.mem_jointDomain ((mem_jointDomain_iff ε η ψAB x).mpr x.2))⟩ =
      U (jointHamiltonian ε η ψAB x) := by
  exact (LinearPMap.Intertwines.apply_eq hU x).symm

/-- Energy-conservation selection rule: any thermal process `U` has vanishing matrix elements
between product eigenstates of distinct total uncoupled energy. -/
theorem IsThermalProcess.inner_basis_eq_zero_of_ne {ε : Fin d → ℝ} {η : ℕ → ℝ}
    {ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB} {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsThermalProcess ε η ψAB U) {p q : Fin d × (ℕ × Fin m_B)}
    (hne : ε p.1 + η p.2.1 ≠ ε q.1 + η q.2.1) :
    ⟪ψAB p, U (ψAB q)⟫_ℂ = 0 := by
  have heq := congrArg (fun z ↦ ⟪ψAB p, z⟫_ℂ)
    (LinearPMap.Intertwines.apply_eq hU ⟨ψAB q, jointBasis_mem_domain ε η ψAB q⟩)
  simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    jointHamiltonian_apply_basis, map_smul, inner_smul_right,
    inner_jointHamiltonian_basis_left] at heq
  have hsub : (((ε p.1 + η p.2.1) - (ε q.1 + η q.2.1) : ℝ) : ℂ) * ⟪ψAB p, U (ψAB q)⟫_ℂ = 0 := by
    push_cast at heq ⊢
    linear_combination -heq
  rcases mul_eq_zero.mp hsub with hscalar | hzero
  · exact (hne (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hscalar))).elim
  · exact hzero

/-- Matrix-element characterization of thermal processes: a unitary `U` intertwines
`jointHamiltonian` if and only if all transitions between distinct total energies vanish. -/
theorem isThermalProcess_iff_inner_eq_zero (ε : Fin d → ℝ) (η : ℕ → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (U : H_AB ≃ₗᵢ[ℂ] H_AB) :
    IsThermalProcess ε η ψAB U ↔
      ∀ p q : Fin d × (ℕ × Fin m_B),
        ε p.1 + η p.2.1 ≠ ε q.1 + η q.2.1 → ⟪ψAB p, U (ψAB q)⟫_ℂ = 0 := by
  refine ⟨fun hU _ _ hne ↦ hU.inner_basis_eq_zero_of_ne hne, fun hsel ↦ ?_⟩
  let Uc : H_AB →L[ℂ] H_AB := U.toLinearIsometry.toContinuousLinearMap
  have hcoord : ∀ (x : (jointHamiltonian ε η ψAB).domain) (p : Fin d × (ℕ × Fin m_B)),
      ((ε p.1 + η p.2.1 : ℝ) : ℂ) * ⟪ψAB p, U (x : H_AB)⟫_ℂ =
        ⟪ψAB p, U (jointHamiltonian ε η ψAB x)⟫_ℂ := by
    intro x p
    have hs1 := ((ψAB.hasSum_repr (x : H_AB)).mapL
      ((innerSL ℂ (ψAB p)).comp Uc)).mul_left ((ε p.1 + η p.2.1 : ℝ) : ℂ)
    have hs2 := (ψAB.hasSum_repr (jointHamiltonian ε η ψAB x)).mapL ((innerSL ℂ (ψAB p)).comp Uc)
    refine hs1.unique (hs2.congr_fun fun q ↦ ?_)
    simp only [Uc, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      map_smul, ψAB.repr_apply_apply, inner_jointHamiltonian_basis_left, smul_eq_mul]
    by_cases he : ε p.1 + η p.2.1 = ε q.1 + η q.2.1
    · rw [he]; ring
    · rw [hsel p q he]; simp
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← mem_jointDomain_iff, mem_jointDomain_iff_summable]
    refine (summable_norm_inner_sq ψAB (U (jointHamiltonian ε η ψAB x))).congr fun p ↦ ?_
    simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
    rw [← hcoord x p, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  · apply ψAB.repr.injective; ext p
    simp only [ψAB.repr_apply_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, inner_jointHamiltonian_basis_left, ← hcoord x p]

/-- Under the commensurability relation `\varepsilon_s = \varepsilon_0 + l_s / N` and
`\eta_k = k / N` with `0 < N`, a unitary `U` is a thermal process if and only if its matrix
elements vanish between states in different integer total-energy shells `l_j + k`. -/
theorem isThermalProcess_iff_shell_inner_eq_zero [NeZero d] {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ}
    (hN : 0 < N) (hη : ∀ k : ℕ, η k = (k : ℝ) / N) {l : Fin d → ℕ}
    (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (U : H_AB ≃ₗᵢ[ℂ] H_AB) :
    IsThermalProcess ε η ψAB U ↔
      ∀ p q : Fin d × (ℕ × Fin m_B),
        l p.1 + p.2.1 ≠ l q.1 + q.2.1 → ⟪ψAB p, U (ψAB q)⟫_ℂ = 0 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have heq_iff : ∀ p q : Fin d × (ℕ × Fin m_B),
      ε p.1 + η p.2.1 = ε q.1 + η q.2.1 ↔ l p.1 + p.2.1 = l q.1 + q.2.1 := by
    intro p q
    rw [hε p.1, hη p.2.1, hε q.1, hη q.2.1, add_assoc, add_assoc, ← add_div, ← add_div]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact_mod_cast (div_left_inj₀ hN_ne).mp (add_left_cancel h)
    · have h1 : (l p.1 : ℝ) + (p.2.1 : ℝ) = (l q.1 : ℝ) + (q.2.1 : ℝ) := by exact_mod_cast h
      rw [h1]
  rw [isThermalProcess_iff_inner_eq_zero]
  simp_rw [not_congr (heq_iff _ _)]

theorem IsThermalProcess.symm {ε : Fin d → ℝ} {η : ℕ → ℝ}
    {ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB} {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsThermalProcess ε η ψAB U) : IsThermalProcess ε η ψAB U.symm := by
  rw [isThermalProcess_iff_inner_eq_zero] at hU ⊢
  intro p q hne
  have hflip : ⟪ψAB p, U.symm (ψAB q)⟫_ℂ = star ⟪ψAB q, U (ψAB p)⟫_ℂ := by
    rw [← U.inner_map_map (ψAB p) (U.symm (ψAB q)), U.apply_symm_apply, ← inner_conj_symm]; rfl
  rw [hflip, hU q p hne.symm, star_zero]

/-- Bath energy flow
`Q_{\mathrm{B}}(\beta) = \mathrm{Tr}(U (\rho \otimes \tau_\beta) U^* H_{\mathrm{B}}) -`
`\mathrm{Tr}(\tau_\beta H_{\mathrm{B}})` expressed in the product eigenbasis `ψAB`. -/
def energyFlowB (η : ℕ → ℝ) (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (U : H_AB ≃ₗᵢ[ℂ] H_AB) (ρ : Matrix (Fin d) (Fin d) ℂ) (β : ℝ) : ℝ :=
  (∑' q : Fin d × (ℕ × Fin m_B),
      η q.2.1 * RCLike.re ⟪ψAB q,
        (U.toLinearIsometry.toContinuousLinearMap ∘L jointProductState ψAB ρ η β ∘L
          U.symm.toLinearIsometry.toContinuousLinearMap) (ψAB q)⟫_ℂ) -
    ∑' p : ℕ × Fin m_B, η p.1 * bathGibbsWeight m_B η β p.1

theorem energyFlowB_def (η : ℕ → ℝ) (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (U : H_AB ≃ₗᵢ[ℂ] H_AB) (ρ : Matrix (Fin d) (Fin d) ℂ) (β : ℝ) :
    energyFlowB η ψAB U ρ β =
      (∑' q : Fin d × (ℕ × Fin m_B),
          η q.2.1 * RCLike.re ⟪ψAB q,
            (U.toLinearIsometry.toContinuousLinearMap ∘L jointProductState ψAB ρ η β ∘L
              U.symm.toLinearIsometry.toContinuousLinearMap) (ψAB q)⟫_ℂ) -
        ∑' p : ℕ × Fin m_B, η p.1 * bathGibbsWeight m_B η β p.1 := by rfl

section CompleteFlow

variable [CompleteSpace H_AB]

/-- System energy flow
`Q_{\mathrm{A}}(\beta) = \mathrm{Tr}(U (\rho \otimes \tau_\beta) U^* H_{\mathrm{A}}) -`
`\mathrm{Tr}(\rho H_{\mathrm{A}})` resulting from thermal contact with the bath at inverse
temperature `\beta`. -/
def energyFlowA (ε : Fin d → ℝ) (η : ℕ → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (U : H_AB ≃ₗᵢ[ℂ] H_AB) (ρ : Matrix (Fin d) (Fin d) ℂ) (β : ℝ) : ℝ :=
  RCLike.re (U.toLinearIsometry.toContinuousLinearMap ∘L jointProductState ψAB ρ η β ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap ∘L liftSystemHamiltonian ε ψAB).operatorTrace -
    RCLike.re (ρ * systemHamiltonianMatrix ε).trace

theorem energyFlowA_def (ε : Fin d → ℝ) (η : ℕ → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (U : H_AB ≃ₗᵢ[ℂ] H_AB) (ρ : Matrix (Fin d) (Fin d) ℂ) (β : ℝ) :
    energyFlowA ε η ψAB U ρ β =
      RCLike.re (U.toLinearIsometry.toContinuousLinearMap ∘L jointProductState ψAB ρ η β ∘L
          U.symm.toLinearIsometry.toContinuousLinearMap ∘L
            liftSystemHamiltonian ε ψAB).operatorTrace -
        RCLike.re (ρ * systemHamiltonianMatrix ε).trace := by rfl

/-- Bridge expressing the initial system energy term in `energyFlowA` via the Hilbert-space
operator trace of `densityOp ψA ρ ∘L systemHamiltonian ε ψA`. -/
theorem energyFlowA_eq_re_operatorTrace_sub_densityOp {H_A : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    (ε : Fin d → ℝ) (η : ℕ → ℝ) (ψA : OrthonormalBasis (Fin d) ℂ H_A)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (U : H_AB ≃ₗᵢ[ℂ] H_AB) (ρ : Matrix (Fin d) (Fin d) ℂ) (β : ℝ) :
    energyFlowA ε η ψAB U ρ β =
      RCLike.re (U.toLinearIsometry.toContinuousLinearMap ∘L jointProductState ψAB ρ η β ∘L
          U.symm.toLinearIsometry.toContinuousLinearMap ∘L
            liftSystemHamiltonian ε ψAB).operatorTrace -
        RCLike.re (densityOp ψA ρ ∘L systemHamiltonian ε ψA).operatorTrace := by
  rw [energyFlowA_def, systemHamiltonian_def, ← densityOp_mul, operatorTrace_densityOp]

/-- Trace-class membership of the unitarily evolved joint state `U (X \otimes \tau_\beta) U^*`. -/
theorem postInteraction_mem_traceClass (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (U : H_AB ≃ₗᵢ[ℂ] H_AB) (X : Matrix (Fin d) (Fin d) ℂ) (η : ℕ → ℝ) (β : ℝ) :
    U.toLinearIsometry.toContinuousLinearMap ∘L jointProductState ψAB X η β ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H_AB H_AB).finiteSubmodule := by
  exact comp_sandwich_mem_traceClass U.toLinearIsometry.toContinuousLinearMap
    (jointProductState ψAB X η β) U.symm.toLinearIsometry.toContinuousLinearMap
    (jointProductState_mem_traceClass ψAB X η β)

/-- Unitary invariance of the operator trace on `jointProductState`. -/
theorem operatorTrace_postInteraction (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (U : H_AB ≃ₗᵢ[ℂ] H_AB) (X : Matrix (Fin d) (Fin d) ℂ) (η : ℕ → ℝ) (β : ℝ) :
    (U.toLinearIsometry.toContinuousLinearMap ∘L jointProductState ψAB X η β ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap).operatorTrace =
      (jointProductState ψAB X η β).operatorTrace := by
  rw [ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass
    (comp_right_mem_traceClass (jointProductState_mem_traceClass ψAB X η β)
      U.symm.toLinearIsometry.toContinuousLinearMap)
    U.toLinearIsometry.toContinuousLinearMap]
  congr 1; ext x; simp

/-- Invariance of `energyFlowA` under uniform shifts `\varepsilon_j \mapsto \varepsilon_j + \alpha`
of the system Hamiltonian spectrum. -/
theorem energyFlowA_add_const [NeZero m_B] (ε : Fin d → ℝ) (α : ℝ) {η : ℕ → ℝ}
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (U : H_AB ≃ₗᵢ[ℂ] H_AB) {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix)
    {β : ℝ} (hsum : Summable fun k : ℕ ↦ Real.exp (-β * η k)) :
    energyFlowA (fun j ↦ ε j + α) η ψAB U ρ β = energyFlowA ε η ψAB U ρ β := by
  have hmat : systemHamiltonianMatrix (fun j ↦ ε j + α) =
      systemHamiltonianMatrix ε + (α : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hlift : liftSystemHamiltonian (fun j ↦ ε j + α) ψAB =
      liftSystemHamiltonian ε ψAB + (α : ℂ) • ContinuousLinearMap.id ℂ H_AB := by
    rw [liftSystemHamiltonian_def, hmat, liftSystemOp_add, liftSystemOp_smul, liftSystemOp_one,
      ← liftSystemHamiltonian_def]
  let σ := U.toLinearIsometry.toContinuousLinearMap ∘L jointProductState ψAB ρ η β ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap
  have hσ := postInteraction_mem_traceClass ψAB U ρ η β
  have hσH := comp_right_mem_traceClass hσ (liftSystemHamiltonian ε ψAB)
  have heq : (U.toLinearIsometry.toContinuousLinearMap ∘L jointProductState ψAB ρ η β ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap ∘L
        liftSystemHamiltonian (fun j ↦ ε j + α) ψAB) =
      (σ ∘L liftSystemHamiltonian ε ψAB) + (α : ℂ) • σ := by ext x; simp [σ, hlift]
  rw [energyFlowA_def, energyFlowA_def, heq,
    ContinuousLinearMap.operatorTrace_add_of_mem_traceClass hσH (Submodule.smul_mem _ _ hσ),
    operatorTrace_smul_any, operatorTrace_postInteraction,
    operatorTrace_jointProductState_eq_one ψAB hρ hsum, mul_one, hmat, mul_add,
    Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, hρ.trace, smul_eq_mul,
    mul_one]
  change ((σ ∘L liftSystemHamiltonian ε ψAB).operatorTrace + (α : ℂ)).re -
      ((ρ * systemHamiltonianMatrix ε).trace + (α : ℂ)).re =
    ((σ ∘L liftSystemHamiltonian ε ψAB).operatorTrace).re -
      ((ρ * systemHamiltonianMatrix ε).trace).re
  simp only [Complex.add_re, Complex.ofReal_re]; ring

/-- When `\sum_k |\eta_k|^2 e^{-\beta \eta_k} < \infty` and `U` is a thermal process, the
post-interaction state `U (X \otimes \tau_\beta) U^*` maps all of `H_AB` into `jointDomain`. -/
theorem postInteraction_apply_mem_jointDomain {ε : Fin d → ℝ} {η : ℕ → ℝ}
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    {U : H_AB ≃ₗᵢ[ℂ] H_AB} (hU : IsThermalProcess ε η ψAB U)
    (X : Matrix (Fin d) (Fin d) ℂ) {β : ℝ}
    (hsum2 : Summable fun k : ℕ ↦ |η k| ^ 2 * Real.exp (-β * η k)) (x : H_AB) :
    (U.toLinearIsometry.toContinuousLinearMap ∘L jointProductState ψAB X η β ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap) x ∈ jointDomain ε η ψAB := by
  refine hU.mem_jointDomain ?_
  change (∑ i : Fin d, ∑ j : Fin d,
    X i j • (sliceEmbedCLM ψAB i ∘L bathGibbsOp η (thermometerBasis m_B) β ∘L
      sliceProjCLM ψAB j)) (U.symm x) ∈ jointDomain ε η ψAB
  simp only [sum_apply, smul_apply]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  rw [mem_jointDomain_iff_summable_bath]
  let y := bathGibbsOp η (thermometerBasis m_B) β (sliceProjCLM ψAB j (U.symm x))
  have hy := (mem_bathDomain_iff_summable η (thermometerBasis m_B) y).mp
    (bathGibbsOp_apply_mem_bathDomain (thermometerBasis m_B) hsum2 _)
  rw [summable_prod_of_nonneg fun _ ↦ by positivity]
  refine ⟨fun i' ↦ hy.of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦ ?_,
    (hasSum_fintype _).summable⟩
  have hle : ‖⟪ψAB (i', p), sliceEmbedCLM ψAB i y⟫_ℂ‖ ≤ ‖⟪thermometerBasis m_B p, y⟫_ℂ‖ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_sliceEmbedCLM, sliceProjCLM_apply_basis]
    by_cases hi' : i' = i
    · subst hi'; simp
    · simp [Ne.symm hi']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) (sq_nonneg _)

private def bathEnergyGibbsSeq {η : ℕ → ℝ} (hη0 : ∀ k, 0 ≤ η k) {β : ℝ}
    (hsum1 : Summable fun k : ℕ ↦ |η k| * Real.exp (-β * η k)) : ℓ^∞(ℕ × Fin m_B, ℂ) :=
  ⟨fun p ↦ ((η p.1 * bathGibbsWeight m_B η β p.1 : ℝ) : ℂ), by
    have hsumw : Summable fun k : ℕ ↦ η k * bathGibbsWeight m_B η β k := by
      refine (hsum1.mul_right (bathPartition m_B η β)⁻¹).congr fun k ↦ ?_
      rw [abs_of_nonneg (hη0 k), bathGibbsWeight_def, div_eq_mul_inv]; ring
    change Memℓp _ ∞; rw [memℓp_infty_iff]
    refine ⟨∑' k : ℕ, η k * bathGibbsWeight m_B η β k, ?_⟩
    rintro _ ⟨p, rfl⟩; dsimp only
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hη0 p.1) (bathGibbsWeight_nonneg m_B η β p.1))]
    exact hsumw.le_tsum p.1 fun k _ ↦ mul_nonneg (hη0 k) (bathGibbsWeight_nonneg m_B η β k)⟩

private def bathEnergyGibbsCLM {η : ℕ → ℝ} (hη0 : ∀ k, 0 ≤ η k) {β : ℝ}
    (hsum1 : Summable fun k : ℕ ↦ |η k| * Real.exp (-β * η k)) :
    ThermometerSpace m_B →L[ℂ] ThermometerSpace m_B :=
  lp.diagonalCLM (p := 2) (bathEnergyGibbsSeq (m_B := m_B) hη0 hsum1)

private lemma bathEnergyGibbsCLM_apply_basis {η : ℕ → ℝ} (hη0 : ∀ k, 0 ≤ η k) {β : ℝ}
    (hsum1 : Summable fun k : ℕ ↦ |η k| * Real.exp (-β * η k)) (p : ℕ × Fin m_B) :
    bathEnergyGibbsCLM (m_B := m_B) hη0 hsum1 (thermometerBasis m_B p) =
      ((η p.1 * bathGibbsWeight m_B η β p.1 : ℝ) : ℂ) • thermometerBasis m_B p := by
  classical
  rw [bathEnergyGibbsCLM, thermometerBasis_apply, lp.diagonalCLM_single]
  ext p'; simp [bathEnergyGibbsSeq, lp.single_apply, Pi.single_apply]

private lemma bathEnergyGibbsCLM_mem_traceClass_and_trace {η : ℕ → ℝ} (hη0 : ∀ k, 0 ≤ η k) {β : ℝ}
    (hsum1 : Summable fun k : ℕ ↦ |η k| * Real.exp (-β * η k)) :
    bathEnergyGibbsCLM (m_B := m_B) hη0 hsum1 ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          (ThermometerSpace m_B) (ThermometerSpace m_B)).finiteSubmodule ∧
      (bathEnergyGibbsCLM (m_B := m_B) hη0 hsum1).operatorTrace =
        ((∑' p : ℕ × Fin m_B, η p.1 * bathGibbsWeight m_B η β p.1 : ℝ) : ℂ) := by
  have hsum_prod : Summable fun p : ℕ × Fin m_B ↦ η p.1 * bathGibbsWeight m_B η β p.1 := by
    rw [summable_prod_of_nonneg fun p ↦ mul_nonneg (hη0 p.1) (bathGibbsWeight_nonneg m_B η β p.1)]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype (f := fun _ : Fin m_B ↦ _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    refine ((hsum1.mul_right (bathPartition m_B η β)⁻¹).mul_left (m_B : ℝ)).congr fun k ↦ ?_
    rw [abs_of_nonneg (hη0 k), bathGibbsWeight_def, div_eq_mul_inv]; ring
  have hpos : (bathEnergyGibbsCLM (m_B := m_B) hη0 hsum1).IsPositive :=
    (lp.isPositive_diagonalCLM_iff (bathEnergyGibbsSeq (m_B := m_B) hη0 hsum1)).mpr fun p ↦ by
      change (0 : ℂ) ≤ ((η p.1 * bathGibbsWeight m_B η β p.1 : ℝ) : ℂ)
      exact_mod_cast mul_nonneg (hη0 p.1) (bathGibbsWeight_nonneg m_B η β p.1)
  have hdiag : (fun p : ℕ × Fin m_B ↦
        ⟪thermometerBasis m_B p,
          bathEnergyGibbsCLM (m_B := m_B) hη0 hsum1 (thermometerBasis m_B p)⟫_ℂ) =
      fun p ↦ ((η p.1 * bathGibbsWeight m_B η β p.1 : ℝ) : ℂ) := by
    ext p
    rw [bathEnergyGibbsCLM_apply_basis, inner_smul_right, inner_self_eq_norm_sq_to_K,
      (thermometerBasis m_B).orthonormal.1 p]; simp
  have htc : bathEnergyGibbsCLM (m_B := m_B) hη0 hsum1 ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (ThermometerSpace m_B) (ThermometerSpace m_B)).finiteSubmodule := by
    rw [← hpos.summable_re_inner_iff_mem_traceClass (thermometerBasis m_B)]
    exact hsum_prod.congr fun p ↦ by rw [congrFun hdiag p]; exact (Complex.ofReal_re _).symm
  refine ⟨htc, ?_⟩
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass htc
    (thermometerBasis m_B), hdiag]
  exact (Complex.ofRealCLM.map_tsum hsum_prod).symm

private lemma exists_postInteraction_bathTraceOp {ε : Fin d → ℝ} {η : ℕ → ℝ}
    (hη0 : ∀ k, 0 ≤ η k) (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    {U : H_AB ≃ₗᵢ[ℂ] H_AB} (hU : IsThermalProcess ε η ψAB U)
    (ρ : Matrix (Fin d) (Fin d) ℂ) {β : ℝ}
    (hsum1 : Summable fun k : ℕ ↦ |η k| * Real.exp (-β * η k))
    (hsum2 : Summable fun k : ℕ ↦ |η k| ^ 2 * Real.exp (-β * η k)) :
    ∃ W : H_AB →L[ℂ] H_AB,
      W ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H_AB H_AB).finiteSubmodule ∧
      (∀ q : Fin d × (ℕ × Fin m_B),
        ⟪ψAB q, W (ψAB q)⟫_ℂ =
          (η q.2.1 : ℂ) * ⟪ψAB q,
            (U.toLinearIsometry.toContinuousLinearMap ∘L jointProductState ψAB ρ η β ∘L
              U.symm.toLinearIsometry.toContinuousLinearMap) (ψAB q)⟫_ℂ) ∧
      W.operatorTrace =
        (ρ * systemHamiltonianMatrix ε).trace *
            (bathGibbsOp η (thermometerBasis m_B) β).operatorTrace +
          ρ.trace * ((∑' p : ℕ × Fin m_B, η p.1 * bathGibbsWeight m_B η β p.1 : ℝ) : ℂ) -
          (U.toLinearIsometry.toContinuousLinearMap ∘L jointProductState ψAB ρ η β ∘L
            U.symm.toLinearIsometry.toContinuousLinearMap ∘L
              liftSystemHamiltonian ε ψAB).operatorTrace := by
  let τE := bathEnergyGibbsCLM (m_B := m_B) hη0 hsum1
  obtain ⟨hτE_tc, hτE_tr⟩ := bathEnergyGibbsCLM_mem_traceClass_and_trace (m_B := m_B) hη0 hsum1
  let Uc := U.toLinearIsometry.toContinuousLinearMap
  let Us := U.symm.toLinearIsometry.toContinuousLinearMap
  let σ₀ := jointProductState ψAB ρ η β
  let σ := Uc ∘L σ₀ ∘L Us
  let K := liftSystemHamiltonian ε ψAB ∘L σ₀ + matrixLift ψAB τE ρ
  let W := Uc ∘L K ∘L Us - liftSystemHamiltonian ε ψAB ∘L σ
  have hHσ₀_tc := comp_left_mem_traceClass (liftSystemHamiltonian ε ψAB)
    (jointProductState_mem_traceClass ψAB ρ η β)
  have hK_tc := Submodule.add_mem _ hHσ₀_tc (matrixLift_mem_traceClass ψAB hτE_tc ρ)
  have hUK_tc := comp_sandwich_mem_traceClass Uc K Us hK_tc
  have hHσ_tc := comp_left_mem_traceClass (liftSystemHamiltonian ε ψAB)
    (postInteraction_mem_traceClass ψAB U ρ η β)
  refine ⟨W, Submodule.sub_mem _ hUK_tc hHσ_tc, fun q ↦ ?_, ?_⟩
  · have hid_th : IsThermalProcess ε η ψAB (LinearIsometryEquiv.refl ℂ H_AB) :=
      ⟨fun x ↦ x.2, fun _ ↦ rfl⟩
    have hσ₀_dom : ∀ y : H_AB, σ₀ y ∈ (jointHamiltonian ε η ψAB).domain := fun y ↦
      postInteraction_apply_mem_jointDomain ψAB hid_th ρ hsum2 y
    have hK_eq : ∀ y : H_AB, K y = jointHamiltonian ε η ψAB ⟨σ₀ y, hσ₀_dom y⟩ := by
      intro y; apply ψAB.repr.injective; ext r
      rw [ψAB.repr_apply_apply, ψAB.repr_apply_apply, inner_jointHamiltonian_basis_left]
      have hs := (ψAB.hasSum_repr y).mapL ((innerSL ℂ (ψAB r)).comp K)
      have hs' := ((ψAB.hasSum_repr y).mapL ((innerSL ℂ (ψAB r)).comp σ₀)).mul_left
        ((ε r.1 + η r.2.1 : ℝ) : ℂ)
      refine hs.unique (hs'.congr_fun fun ⟨j', p'⟩ ↦ ?_)
      dsimp only [K, σ₀, τE]
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul, inner_smul_right,
        ψAB.repr_apply_apply, add_apply, inner_add_right, jointProductState_apply_basis, map_sum,
        liftSystemHamiltonian_apply_basis, matrixLift_apply_basis, bathEnergyGibbsCLM_apply_basis,
        sliceEmbedCLM_apply_basis, smul_smul, inner_sum, smul_eq_mul]
      rw [Finset.sum_eq_single r.1, Finset.sum_eq_single r.1, Finset.sum_eq_single r.1]
      · by_cases hp : r.2 = p'
        · have hrp : r = (r.1, p') := Prod.ext rfl hp
          rw [← hrp, inner_self_eq_norm_sq_to_K, ψAB.orthonormal.1 r, ← hp]; push_cast; ring
        · rw [ψAB.orthonormal.2 (fun h ↦ hp (congrArg Prod.snd h))]; simp
      · intro i' _ hi'; rw [ψAB.orthonormal.2 (fun h ↦ hi' (congrArg Prod.fst h).symm)]; simp
      · exact fun h ↦ (h (Finset.mem_univ r.1)).elim
      · intro i' _ hi'; rw [ψAB.orthonormal.2 (fun h ↦ hi' (congrArg Prod.fst h).symm)]; simp
      · exact fun h ↦ (h (Finset.mem_univ r.1)).elim
      · intro i' _ hi'; rw [ψAB.orthonormal.2 (fun h ↦ hi' (congrArg Prod.fst h).symm)]; simp
      · exact fun h ↦ (h (Finset.mem_univ r.1)).elim
    have hUK_apply : (Uc ∘L K ∘L Us) (ψAB q) =
        jointHamiltonian ε η ψAB
          ⟨σ (ψAB q), LinearPMap.Intertwines.mem_domain hU ⟨σ₀ (U.symm (ψAB q)), hσ₀_dom _⟩⟩ := by
      change U (K (U.symm (ψAB q))) = _; rw [hK_eq (U.symm (ψAB q))]
      exact LinearPMap.Intertwines.apply_eq hU ⟨σ₀ (U.symm (ψAB q)), hσ₀_dom _⟩
    have hH_adj : ContinuousLinearMap.adjoint (liftSystemHamiltonian ε ψAB) =
        liftSystemHamiltonian ε ψAB := by
      rw [liftSystemHamiltonian_def, adjoint_liftSystemOp]
      congr 1; ext i j; by_cases hij : i = j <;> simp [Matrix.conjTranspose_apply, hij, eq_comm]
    dsimp only [W]
    rw [sub_apply, inner_sub_right, hUK_apply, inner_jointHamiltonian_basis_left]
    have h2 : ⟪ψAB q, (liftSystemHamiltonian ε ψAB ∘L σ) (ψAB q)⟫_ℂ =
        (ε q.1 : ℂ) * ⟪ψAB q, σ (ψAB q)⟫_ℂ := by
      rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, hH_adj,
        liftSystemHamiltonian_apply_basis, inner_smul_left, Complex.conj_ofReal]
    rw [h2]; dsimp only [σ, σ₀, Uc, Us]; push_cast; ring
  · have hsub_eq : W = Uc ∘L K ∘L Us + ((-1 : ℂ) • (liftSystemHamiltonian ε ψAB ∘L σ)) := by
      ext x; simp [W, sub_eq_add_neg]
    rw [hsub_eq, ContinuousLinearMap.operatorTrace_add_of_mem_traceClass hUK_tc
      (Submodule.smul_mem _ _ hHσ_tc), operatorTrace_smul_any,
      ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass
        (comp_right_mem_traceClass hK_tc Us) Uc]
    have hK_id : (K ∘L Us) ∘L Uc = K := by ext x; simp [Uc, Us]
    rw [hK_id, ContinuousLinearMap.operatorTrace_add_of_mem_traceClass hHσ₀_tc
      (matrixLift_mem_traceClass ψAB hτE_tc ρ)]
    have hHσ₀_eq : liftSystemHamiltonian ε ψAB ∘L σ₀ =
        matrixLift ψAB (bathGibbsOp η (thermometerBasis m_B) β)
          (systemHamiltonianMatrix ε * ρ) := by
      dsimp only [σ₀]
      rw [liftSystemHamiltonian_def, liftSystemOp_comp_jointProductState, jointProductState]
    rw [hHσ₀_eq, operatorTrace_matrixLift ψAB (bathGibbsOp_mem_traceClass_uncond η β),
      Matrix.trace_mul_comm, operatorTrace_matrixLift ψAB hτE_tc ρ, hτE_tr,
      ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass
        (postInteraction_mem_traceClass ψAB U ρ η β) (liftSystemHamiltonian ε ψAB)]
    simp only [ContinuousLinearMap.comp_assoc]; ring

/-- Under `IsCommensurateSpectrum` and `0 < \beta`, the post-interaction bath energy expectation
series in `energyFlowB` is summable for every thermal process `U`. -/
theorem summable_postInteraction_bathEnergy [NeZero d]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    {U : H_AB ≃ₗᵢ[ℂ] H_AB} (hU : IsThermalProcess ε η ψAB U)
    (ρ : Matrix (Fin d) (Fin d) ℂ) {β : ℝ} (hβ : 0 < β) :
    Summable fun q : Fin d × (ℕ × Fin m_B) ↦
      η q.2.1 * RCLike.re ⟪ψAB q,
        (U.toLinearIsometry.toContinuousLinearMap ∘L jointProductState ψAB ρ η β ∘L
          U.symm.toLinearIsometry.toContinuousLinearMap) (ψAB q)⟫_ℂ := by
  obtain ⟨W, hW_tc, hW_diag, _⟩ := exists_postInteraction_bathTraceOp hS.nonneg_bathEnergies ψAB hU
    ρ (hS.summable_energy_boltzmann hβ) (hS.summable_sq_energy_boltzmann hβ)
  refine (ContinuousLinearMap.summable_re_inner_of_mem_traceClass hW_tc ψAB).congr fun q ↦ ?_
  rw [hW_diag q]; change ((η q.2.1 : ℂ) * _).re = _; simp [Complex.mul_re]

/-- Conservation of total energy `Q_{\mathrm{A}}(\beta) + Q_{\mathrm{B}}(\beta) = 0` for any
thermal process `U` and initial system density matrix `\rho` at `0 < \beta`. -/
theorem energyFlowA_add_energyFlowB [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    {U : H_AB ≃ₗᵢ[ℂ] H_AB} (hU : IsThermalProcess ε η ψAB U)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix) {β : ℝ} (hβ : 0 < β) :
    energyFlowA ε η ψAB U ρ β + energyFlowB η ψAB U ρ β = 0 := by
  obtain ⟨W, hW_tc, hW_diag, hW_tr⟩ := exists_postInteraction_bathTraceOp hS.nonneg_bathEnergies
    ψAB hU ρ (hS.summable_energy_boltzmann hβ) (hS.summable_sq_energy_boltzmann hβ)
  have htsum : (∑' q : Fin d × (ℕ × Fin m_B),
      η q.2.1 * RCLike.re ⟪ψAB q,
        (U.toLinearIsometry.toContinuousLinearMap ∘L jointProductState ψAB ρ η β ∘L
          U.symm.toLinearIsometry.toContinuousLinearMap) (ψAB q)⟫_ℂ) =
      RCLike.re W.operatorTrace := by
    rw [← ContinuousLinearMap.tsum_re_inner_eq_re_operatorTrace_of_mem_traceClass hW_tc ψAB]
    refine tsum_congr fun q ↦ ?_
    rw [hW_diag q]; change _ = ((η q.2.1 : ℂ) * _).re; simp [Complex.mul_re]
  rw [energyFlowA_def, energyFlowB_def, htsum, hW_tr,
    operatorTrace_bathGibbsOp (thermometerBasis m_B) (hS.summable_boltzmann hβ), hρ.trace,
    mul_one, one_mul]
  let trH := (U.toLinearIsometry.toContinuousLinearMap ∘L jointProductState ψAB ρ η β ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap ∘L liftSystemHamiltonian ε ψAB).operatorTrace
  change trH.re - ((ρ * systemHamiltonianMatrix ε).trace).re +
    ((((ρ * systemHamiltonianMatrix ε).trace +
      ((∑' p : ℕ × Fin m_B, η p.1 * bathGibbsWeight m_B η β p.1 : ℝ) : ℂ) - trH).re) -
      ∑' p : ℕ × Fin m_B, η p.1 * bathGibbsWeight m_B η β p.1) = 0
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]; ring

/-- Invariance of the joint product Gibbs state `\gamma_\beta \otimes \tau_\beta` under conjugation
by any thermal process `U`. -/
theorem postInteraction_systemGibbs_eq (ε : Fin d → ℝ) (η : ℕ → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    {U : H_AB ≃ₗᵢ[ℂ] H_AB} (hU : IsThermalProcess ε η ψAB U) (β : ℝ) :
    U.toLinearIsometry.toContinuousLinearMap ∘L jointProductState ψAB (systemGibbs ε β) η β ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap =
      jointProductState ψAB (systemGibbs ε β) η β := by
  let Γ := jointProductState ψAB (systemGibbs ε β) η β
  let Uc := U.toLinearIsometry.toContinuousLinearMap
  let c : ℝ → ℂ := fun E ↦
    ((Real.exp (-β * E) / ((∑ r : Fin d, Real.exp (-β * ε r)) * bathPartition m_B η β) : ℝ) : ℂ)
  have hΓ_basis : ∀ q : Fin d × (ℕ × Fin m_B), Γ (ψAB q) = c (ε q.1 + η q.2.1) • ψAB q := by
    rintro ⟨j, p⟩; dsimp only [Γ]
    rw [jointProductState_apply_basis, Finset.sum_eq_single j]
    · rw [systemGibbs_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), bathGibbsWeight_def]
      congr 1; simp only [c, ← Complex.ofReal_mul]; congr 1
      rw [div_mul_div_comm, ← Real.exp_add]; congr 2; ring
    · intro i _ hij; rw [systemGibbs_apply]; simp [hij]
    · exact fun hj ↦ (hj (Finset.mem_univ j)).elim
  have hΓ_sa : ContinuousLinearMap.adjoint Γ = Γ := by
    dsimp only [Γ]; rw [adjoint_jointProductState]; congr 1; ext i j
    rw [Matrix.conjTranspose_apply, systemGibbs_apply, systemGibbs_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, RCLike.star_def]
      exact Complex.conj_ofReal _
    · simp [hij, Ne.symm hij]
  have hcomm_basis : ∀ p q : Fin d × (ℕ × Fin m_B),
      ⟪ψAB p, Uc (Γ (ψAB q))⟫_ℂ = ⟪ψAB p, Γ (Uc (ψAB q))⟫_ℂ := by
    intro p q
    have hrhs : ⟪ψAB p, Γ (Uc (ψAB q))⟫_ℂ = c (ε p.1 + η p.2.1) * ⟪ψAB p, Uc (ψAB q)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hΓ_sa, hΓ_basis p, inner_smul_left]
      have hconj : star (c (ε p.1 + η p.2.1)) = c (ε p.1 + η p.2.1) := Complex.conj_ofReal _
      rw [RCLike.star_def] at hconj; rw [hconj]
    rw [hrhs, hΓ_basis q, map_smul, inner_smul_right]
    by_cases he : ε p.1 + η p.2.1 = ε q.1 + η q.2.1
    · rw [he]
    · dsimp only [Uc, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry]
      rw [hU.inner_basis_eq_zero_of_ne he, mul_zero, mul_zero]
  have hcomm : Uc ∘L Γ = Γ ∘L Uc := by
    refine ContinuousLinearMap.ext fun x ↦ ψAB.repr.injective ?_
    ext p; rw [ψAB.repr_apply_apply, ψAB.repr_apply_apply]
    have hs1 := (ψAB.hasSum_repr x).mapL ((innerSL ℂ (ψAB p)).comp (Uc ∘L Γ))
    have hs2 := (ψAB.hasSum_repr x).mapL ((innerSL ℂ (ψAB p)).comp (Γ ∘L Uc))
    exact hs1.unique (hs2.congr_fun fun q ↦ by simp [hcomm_basis p q])
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have := DFunLike.congr_fun hcomm (U.symm x)
  simpa [Γ, Uc] using this

/-- Vanishing of the energy flow `energyFlowA` when the system is initialized in its Gibbs
equilibrium state `systemGibbs ε β` at the same inverse temperature `\beta` as the bath. -/
theorem energyFlowA_systemGibbs (ε : Fin d → ℝ) (η : ℕ → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    {U : H_AB ≃ₗᵢ[ℂ] H_AB} (hU : IsThermalProcess ε η ψAB U)
    {β : ℝ} [NeZero m_B] (hsum : Summable fun k : ℕ ↦ Real.exp (-β * η k)) :
    energyFlowA ε η ψAB U (systemGibbs ε β) β = 0 := by
  have hpost : U.toLinearIsometry.toContinuousLinearMap ∘L
      jointProductState ψAB (systemGibbs ε β) η β ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap ∘L liftSystemHamiltonian ε ψAB =
      jointProductState ψAB (systemGibbs ε β * systemHamiltonianMatrix ε) η β := by
    have h1 := congrArg (· ∘L liftSystemHamiltonian ε ψAB)
      (postInteraction_systemGibbs_eq ε η ψAB hU β)
    simpa only [ContinuousLinearMap.comp_assoc, liftSystemHamiltonian_def,
      jointProductState_comp_liftSystemOp] using h1
  rw [energyFlowA_def, hpost, operatorTrace_jointProductState ψAB _ hsum, sub_self]

end CompleteFlow

end ThermalProcessAndFlow

end Papers.arxiv_2606_31969

end
