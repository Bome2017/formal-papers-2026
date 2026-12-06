module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v3), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12165.IMPSRepresentation
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.PNat.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extended Virtual Fock Space and Comparison with Estienne–Papić–Regnault–Bernevig Modes

Formalization of Appendix B (*Comparison with previous constructions*) of Severin Schraven and
Simone Warzel, *"Fractional Quantum Hall States: Infinite Matrix Product Representation and its
Implications"* (`arXiv:2601.12165v3`), proved under standard Lean axioms.

## Main declarations

- `ExtFock`, `extFockKet`, `ExtFockVac`, `ExtFockCore`, `toExtFock`, `extCoreKet`,
  `extCoreVac`, `extCoreBasis`, `denseRange_toExtFock`, `extSectorIncl`, `extSectorProj`,
  `extSectorCoreIncl`, `extSectorCoreProj`, `extProjOp`, `extProjCLM`.
- `extFiberOp`, `extAnnihilMode`, `extCreateMode`, `extZeroMode`, `shiftUnitEquiv`, `shiftUnit`,
  `extShiftCore`, `extWOp`, `estienneMode`, `estienneMode_sector_apply`.
- `estienneProd`, `extWListProd`, `inner_extCoreVac_estienneProd_eq_wListProd`,
  `inner_extCoreVac_estienneProd_eq_wProd`, `inner_extCoreVac_estienneProd_perm`,
  `erratum_permutation_sign_disproof`.
- `estienneMode_mul_estienneMode`, `estienneMode_comm_of_even`,
  `estienneMode_anticomm_of_odd`, `erratum_remark_L2290_witness`,
  `erratum_remark_L2290_disproof`, `erratum_remark_L2293_at_zero`,
  `erratum_remark_L2293_at_neg_two_q`, `erratum_remark_non_anticomm_disproof`.

## Formalization Notes

1. In the mode-product permutation identity at the end of Appendix B.2, the right-hand side
   omitted the minus signs on the indices $k_j$ (printing $V_{k_1 - h} \cdots V_{k_N - h}$
   instead of $V_{-k_1 - h} \cdots V_{-k_N - h}$); the corrected identity holds identically,
   while the un-negated version fails at $q = 1, N = 2, \mathbf{k} = (0, 1), \sigma = 1$.
2. In the final Remark of Appendix B.2, the intermediate calculation dropped the $-\ell$ shift in
   $W_{k - \ell}$ (printing $W_{m - q - \ell} W_k |2q + \ell\rangle$, disproved at
   $q = 1, m = 2, k = 0, \ell = 1$), misprinted $|\ell\rangle = |-2q\rangle$ as $|0\rangle$
   in the displayed evaluation (falsifying both chains at $\ell = 0$ and at $\ell = -2q$), and
   claimed that $V_{-m-h}$ fails to (anti)commute, whereas directly from the definition
   $V_{-m-h} = \sum_{N \in \mathbb{Z}} W_{m-N} T P_N$ and the exchange identity for $W_m$,
   $V_{-m-h} V_{-k-h} = (-1)^q V_{-k-h} V_{-m-h}$ holds identically on the entire dense core.
-/

public section

namespace Papers.arxiv_2601_12165

open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

section ExtendedVirtualFockSpace

/-- Extended virtual Hilbert space $\mathcal{G} = \bigoplus_{N \in \mathbb{Z}} \mathcal{H}$. -/
abbrev ExtFock : Type := lp (fun _ : ℤ ↦ VirtualFock) 2

/-- Sector-`N` occupation-number ket $|N; p\rangle$ in `ExtFock`. -/
def extFockKet (N : ℤ) (p : ℕ+ →₀ ℕ) : ExtFock := lp.single 2 N (fockKet p)

/-- Defining equation for `extFockKet`. -/
theorem extFockKet_def (N : ℤ) (p : ℕ+ →₀ ℕ) :
    extFockKet N p = lp.single 2 N (fockKet p) := by rfl

/-- Sector-`N` vacuum vector $|N\rangle$ in `ExtFock`. -/
def ExtFockVac (N : ℤ) : ExtFock := extFockKet N 0

/-- Defining equation for `ExtFockVac`. -/
theorem extFockVac_def (N : ℤ) : ExtFockVac N = extFockKet N 0 := by rfl

/-- Inner product of two sector kets in `ExtFock`. -/
@[simp] theorem inner_extFockKet (N M : ℤ) (p r : ℕ+ →₀ ℕ) :
    ⟪extFockKet N p, extFockKet M r⟫_ℂ = if (N, p) = (M, r) then 1 else 0 := by
  classical
  rw [extFockKet_def, extFockKet_def, lp.inner_single_left, lp.single_apply, Pi.single_apply]
  by_cases hN : N = M
  · subst hN
    simp only [↓reduceIte, inner_fockKet, Prod.mk.injEq, true_and]
  · simp [hN]

/-- The family of sector occupation kets `extFockKet` is orthonormal in `ExtFock`. -/
theorem orthonormal_extFockKet :
    Orthonormal ℂ (fun np : ℤ × (ℕ+ →₀ ℕ) ↦ extFockKet np.1 np.2) := by
  classical
  exact orthonormal_iff_ite.mpr fun np mr ↦ inner_extFockKet np.1 mr.1 np.2 mr.2

/-- Dense algebraic core $\mathcal{G}_0 = \bigoplus_{N \in \mathbb{Z}} \mathcal{G}_{0,N}$ inside
`ExtFock`. -/
abbrev ExtFockCore : Submodule ℂ ExtFock :=
  Submodule.span ℂ (Set.range fun np : ℤ × (ℕ+ →₀ ℕ) ↦ extFockKet np.1 np.2)

/-- Canonical isometric embedding $\mathcal{G}_0 \hookrightarrow \mathcal{G}$. -/
def toExtFock : ExtFockCore →ₗᵢ[ℂ] ExtFock := ExtFockCore.subtypeₗᵢ

/-- Coercion of `toExtFock x` equals the underlying vector in `ExtFock`. -/
theorem toExtFock_apply (x : ExtFockCore) : toExtFock x = (x : ExtFock) := by rfl

/-- Sector-`N` occupation-number ket $|N; p\rangle$ viewed in `ExtFockCore`. -/
def extCoreKet (N : ℤ) (p : ℕ+ →₀ ℕ) : ExtFockCore :=
  ⟨extFockKet N p, Submodule.subset_span ⟨(N, p), rfl⟩⟩

/-- Sector-`N` vacuum $|N\rangle$ viewed in `ExtFockCore`. -/
def extCoreVac (N : ℤ) : ExtFockCore := extCoreKet N 0

/-- Defining equation `extCoreVac N = extCoreKet N 0`. -/
theorem extCoreVac_def (N : ℤ) : extCoreVac N = extCoreKet N 0 := by rfl

/-- Image of `extCoreKet N p` under `toExtFock` is `extFockKet N p`. -/
@[simp] theorem toExtFock_extCoreKet (N : ℤ) (p : ℕ+ →₀ ℕ) :
    toExtFock (extCoreKet N p) = extFockKet N p := by rfl

/-- Image of `extCoreVac N` under `toExtFock` is `ExtFockVac N`. -/
@[simp] theorem toExtFock_extCoreVac (N : ℤ) :
    toExtFock (extCoreVac N) = ExtFockVac N := by rfl

/-- Canonical algebraic basis of `ExtFockCore` indexed by `ℤ × (ℕ+ →₀ ℕ)`. -/
def extCoreBasis : Module.Basis (ℤ × (ℕ+ →₀ ℕ)) ℂ ExtFockCore :=
  Module.Basis.span orthonormal_extFockKet.linearIndependent

/-- Evaluating `extCoreBasis` at `np` yields `extCoreKet np.1 np.2`. -/
@[simp] theorem extCoreBasis_apply (np : ℤ × (ℕ+ →₀ ℕ)) :
    extCoreBasis np = extCoreKet np.1 np.2 := by
  rw [extCoreBasis, Module.Basis.span_apply]; rfl

/-- Inner product of two core sector kets. -/
theorem inner_extCoreKet (N M : ℤ) (p r : ℕ+ →₀ ℕ) :
    ⟪toExtFock (extCoreKet N p), toExtFock (extCoreKet M r)⟫_ℂ =
      if (N, p) = (M, r) then 1 else 0 :=
  inner_extFockKet N M p r

/-- Any core vacuum `extCoreVac N` is nonzero. -/
theorem extCoreVac_ne_zero (N : ℤ) : extCoreVac N ≠ 0 := by
  intro h
  have h1 := inner_extCoreKet N N 0 0
  rw [← extCoreVac_def, h, map_zero, inner_zero_left] at h1
  simp at h1

/-- Finite basis expansion of `x : ExtFockCore` in `extCoreKet`. -/
theorem sum_extCoreBasis_repr (x : ExtFockCore) :
    ∑ np ∈ (extCoreBasis.repr x).support, extCoreBasis.repr x np • extCoreKet np.1 np.2 = x := by
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum, extCoreBasis_apply] using
    extCoreBasis.linearCombination_repr x

/-- Algebraic inner-product formula on `ExtFockCore` in basis coordinates. -/
theorem inner_toExtFock_eq (x y : ExtFockCore) :
    ⟪toExtFock x, toExtFock y⟫_ℂ =
      (extCoreBasis.repr x).sum fun np c ↦ starRingEnd ℂ c * extCoreBasis.repr y np := by
  have hrep (z : ExtFockCore) :
      toExtFock z =
        Finsupp.linearCombination ℂ (fun np : ℤ × (ℕ+ →₀ ℕ) ↦ extFockKet np.1 np.2)
          (extCoreBasis.repr z) := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, toExtFock_extCoreKet] using
      (congrArg toExtFock (extCoreBasis.linearCombination_repr z)).symm
  rw [hrep x, hrep y, orthonormal_extFockKet.inner_finsupp_eq_sum_left]

/-- Isometric inclusion $\mathcal{H} \hookrightarrow \mathcal{G}$ into the `N`-th sector. -/
def extSectorIncl (N : ℤ) : VirtualFock →ₗᵢ[ℂ] ExtFock where
  toLinearMap := lp.lsingle (E := fun _ : ℤ ↦ VirtualFock) 2 N
  norm_map' v := lp.norm_single (E := fun _ : ℤ ↦ VirtualFock) (by norm_num) N v

/-- Evaluation formula for `extSectorIncl`. -/
@[simp] theorem extSectorIncl_apply (N : ℤ) (v : VirtualFock) :
    extSectorIncl N v = lp.single 2 N v := by rfl

/-- Bounded coordinate projection $\mathcal{G} \to \mathcal{H}$ onto the `N`-th sector. -/
def extSectorProj (N : ℤ) : ExtFock →L[ℂ] VirtualFock :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  lp.evalCLM ℂ (fun _ : ℤ ↦ VirtualFock) 2 N

/-- Evaluation formula for `extSectorProj`. -/
@[simp] theorem extSectorProj_apply (N : ℤ) (v : ExtFock) :
    extSectorProj N v = v N := by rfl

/-- Dense range of `toExtFock : ExtFockCore →ₗᵢ[ℂ] ExtFock` in `ExtFock`. -/
theorem denseRange_toExtFock : DenseRange toExtFock := by
  rw [denseRange_iff_closure_range,
    show Set.range toExtFock = (ExtFockCore : Set ExtFock) from by ext v; simp [toExtFock],
    ← Submodule.topologicalClosure_coe, Set.eq_univ_iff_forall]
  intro v
  rw [SetLike.mem_coe]
  have hsingle (N : ℤ) : lp.single 2 N (v N) ∈ ExtFockCore.topologicalClosure := by
    have hle : VirtualFockCore ≤
        Submodule.comap (extSectorIncl N).toLinearMap ExtFockCore := by
      rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact Submodule.subset_span ⟨(N, p), (extFockKet_def N p).symm⟩
    have htop : (⊤ : Submodule ℂ VirtualFock) ≤
        Submodule.comap (extSectorIncl N).toLinearMap ExtFockCore.topologicalClosure := by
      have hcl : VirtualFockCore.topologicalClosure = ⊤ := by
        simpa only [coe_fockHilbertBasis] using fockHilbertBasis.dense_span
      rw [← hcl]
      exact Submodule.topologicalClosure_minimal VirtualFockCore
        (hle.trans (Submodule.comap_mono (Submodule.le_topologicalClosure ExtFockCore)))
        (ExtFockCore.isClosed_topologicalClosure.preimage (extSectorIncl N).continuous)
    exact htop trivial
  have hs := lp.hasSum_single (E := fun _ : ℤ ↦ VirtualFock)
    (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) v
  exact ExtFockCore.isClosed_topologicalClosure.mem_of_tendsto hs
    (Filter.Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun N _ ↦ hsingle N)

/-- Core inclusion $\mathcal{H}_0 \to \mathcal{G}_{0,N} \subseteq \mathcal{G}_0$ into
sector `N`. -/
def extSectorCoreIncl (N : ℤ) : VirtualFockCore →ₗ[ℂ] ExtFockCore :=
  coreBasis.constr ℂ fun p ↦ extCoreKet N p

/-- Evaluation of `extSectorCoreIncl` on `coreKet p`. -/
@[simp] theorem extSectorCoreIncl_coreKet (N : ℤ) (p : ℕ+ →₀ ℕ) :
    extSectorCoreIncl N (coreKet p) = extCoreKet N p := by
  rw [extSectorCoreIncl, ← coreBasis_apply]; exact coreBasis.constr_basis ℂ _ p

/-- Evaluation of `extSectorCoreIncl` on `coreVac`. -/
theorem extSectorCoreIncl_coreVac (N : ℤ) :
    extSectorCoreIncl N coreVac = extCoreVac N := by
  rw [coreVac_def, extSectorCoreIncl_coreKet, extCoreVac_def]

/-- Compatibility of `extSectorCoreIncl N` with `extSectorIncl N`. -/
@[simp] theorem toExtFock_extSectorCoreIncl (N : ℤ) (v : VirtualFockCore) :
    toExtFock (extSectorCoreIncl N v) = extSectorIncl N (toFock v) := by
  rw [← sum_coreBasis_repr v]
  simp only [map_sum, map_smul, extSectorCoreIncl_coreKet, toExtFock_extCoreKet,
    extSectorIncl_apply, toFock_coreKet, extFockKet_def]

/-- Injectivity of `extSectorCoreIncl N`. -/
theorem extSectorCoreIncl_injective (N : ℤ) : Function.Injective (extSectorCoreIncl N) := by
  intro u v huv
  have h := congrArg toExtFock huv
  simp only [toExtFock_extSectorCoreIncl] at h
  exact toFock.injective ((extSectorIncl N).injective h)

/-- Inner product of two sector-embedded core vectors. -/
theorem inner_extSectorCoreIncl (N M : ℤ) (u v : VirtualFockCore) :
    ⟪toExtFock (extSectorCoreIncl N u), toExtFock (extSectorCoreIncl M v)⟫_ℂ =
      if N = M then ⟪toFock u, toFock v⟫_ℂ else 0 := by
  rw [toExtFock_extSectorCoreIncl, toExtFock_extSectorCoreIncl, extSectorIncl_apply,
    extSectorIncl_apply, lp.inner_single_left, lp.single_apply, Pi.single_apply]
  split_ifs with hN
  · subst hN; rfl
  · simp

/-- Core projection $\mathcal{G}_0 \to \mathcal{H}_0$ onto sector `N`. -/
def extSectorCoreProj (N : ℤ) : ExtFockCore →ₗ[ℂ] VirtualFockCore :=
  extCoreBasis.constr ℂ fun np ↦ if np.1 = N then coreKet np.2 else 0

/-- Evaluation of `extSectorCoreProj` on `extCoreKet M p`. -/
@[simp] theorem extSectorCoreProj_extCoreKet (N M : ℤ) (p : ℕ+ →₀ ℕ) :
    extSectorCoreProj N (extCoreKet M p) = if M = N then coreKet p else 0 := by
  simpa [extSectorCoreProj] using
    extCoreBasis.constr_basis ℂ (fun np : ℤ × (ℕ+ →₀ ℕ) ↦ if np.1 = N then coreKet np.2 else 0)
      (M, p)

/-- Compatibility of `extSectorCoreProj N` with `extSectorProj N`. -/
@[simp] theorem toFock_extSectorCoreProj (N : ℤ) (x : ExtFockCore) :
    toFock (extSectorCoreProj N x) = extSectorProj N (toExtFock x) := by
  rw [← sum_extCoreBasis_repr x]
  simp only [map_sum, map_smul, extSectorCoreProj_extCoreKet, toExtFock_extCoreKet,
    extSectorProj_apply, extFockKet_def, lp.single_apply, Pi.single_apply]
  refine Finset.sum_congr rfl fun np _ ↦ ?_
  by_cases h : np.1 = N
  · subst h; simp
  · simp [h, Ne.symm h]

/-- `extSectorCoreProj N` is left inverse to `extSectorCoreIncl M` when `M = N`. -/
@[simp] theorem extSectorCoreProj_extSectorCoreIncl (N M : ℤ) (v : VirtualFockCore) :
    extSectorCoreProj N (extSectorCoreIncl M v) = if M = N then v else 0 := by
  apply toFock.injective
  rw [toFock_extSectorCoreProj, toExtFock_extSectorCoreIncl, extSectorProj_apply,
    extSectorIncl_apply, lp.single_apply, Pi.single_apply]
  by_cases h : M = N
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Algebraic projection $P_N : \mathcal{G}_0 \to \mathcal{G}_0$ onto the `N`-th sector. -/
def extProjOp (N : ℤ) : Module.End ℂ ExtFockCore :=
  extSectorCoreIncl N ∘ₗ extSectorCoreProj N

/-- Unfolding lemma for `extProjOp`. -/
theorem extProjOp_def (N : ℤ) :
    extProjOp N = extSectorCoreIncl N ∘ₗ extSectorCoreProj N := by rfl

/-- Evaluation of `extProjOp N` on `extCoreKet M p`. -/
@[simp] theorem extProjOp_extCoreKet (N M : ℤ) (p : ℕ+ →₀ ℕ) :
    extProjOp N (extCoreKet M p) = if M = N then extCoreKet N p else 0 := by
  rw [extProjOp_def, LinearMap.comp_apply, extSectorCoreProj_extCoreKet]
  split_ifs with h
  · subst h; simp
  · simp

/-- Evaluation of `extProjOp N` on a sector-embedded vector `extSectorCoreIncl M v`. -/
@[simp] theorem extProjOp_extSectorCoreIncl (N M : ℤ) (v : VirtualFockCore) :
    extProjOp N (extSectorCoreIncl M v) = if M = N then extSectorCoreIncl N v else 0 := by
  rw [extProjOp_def, LinearMap.comp_apply, extSectorCoreProj_extSectorCoreIncl]
  split_ifs <;> simp

/-- Orthogonality and idempotence $P_N P_M = \delta_{N,M} P_N$ on `ExtFockCore`. -/
theorem extProjOp_mul_extProjOp (N M : ℤ) :
    extProjOp N * extProjOp M = if N = M then extProjOp N else 0 := by
  refine extCoreBasis.ext fun kp ↦ ?_
  rcases kp with ⟨K, p⟩
  simp only [extCoreBasis_apply, mul_apply_eq_comp, extProjOp_extCoreKet]
  by_cases hNM : N = M
  · subst hNM; by_cases hK : K = N <;> simp [hK]
  · by_cases hKM : K = M
    · subst hKM; simp [hNM, Ne.symm hNM]
    · simp [hNM, hKM]

/-- Symmetry of $P_N$ with respect to the inner product on `ExtFockCore`. -/
theorem inner_extProjOp_left (N : ℤ) (x y : ExtFockCore) :
    ⟪toExtFock (extProjOp N x), toExtFock y⟫_ℂ = ⟪toExtFock x, toExtFock (extProjOp N y)⟫_ℂ := by
  rw [← sum_extCoreBasis_repr x, ← sum_extCoreBasis_repr y]
  simp only [map_sum, map_smul, extProjOp_extCoreKet, toExtFock_extCoreKet, sum_inner,
    inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun kp _ ↦ congrArg _ <| Finset.sum_congr rfl fun mr _ ↦ ?_
  rcases kp with ⟨K, p⟩; rcases mr with ⟨M, r⟩
  by_cases hK : K = N <;> by_cases hM : M = N
  · subst hK hM; simp
  · subst hK; simp [hM]
  · subst hM; simp [hK, Ne.symm hK]
  · simp [hK, hM]

/-- Bounded orthogonal projection $P_N : \mathcal{G} \to \mathcal{G}$ onto the `N`-th sector. -/
def extProjCLM (N : ℤ) : ExtFock →L[ℂ] ExtFock :=
  (extSectorIncl N).toContinuousLinearMap.comp (extSectorProj N)

/-- Evaluation of `extProjCLM`. -/
@[simp] theorem extProjCLM_apply (N : ℤ) (v : ExtFock) :
    extProjCLM N v = lp.single 2 N (v N) := by rfl

/-- Compatibility of `extProjOp N` with the bounded projection `extProjCLM N`. -/
@[simp] theorem toExtFock_extProjOp (N : ℤ) (x : ExtFockCore) :
    toExtFock (extProjOp N x) = extProjCLM N (toExtFock x) := by
  rw [extProjOp_def, LinearMap.comp_apply, toExtFock_extSectorCoreIncl, toFock_extSectorCoreProj,
    extProjCLM_apply, extSectorProj_apply, extSectorIncl_apply]

/-- Finite set of active sector indices appearing in `x : ExtFockCore`. -/
def sectorSupport (x : ExtFockCore) : Finset ℤ :=
  (extCoreBasis.repr x).support.image Prod.fst

/-- `extProjOp N x = 0` outside `sectorSupport x`. -/
theorem extProjOp_eq_zero_of_notMem_sectorSupport {x : ExtFockCore} {N : ℤ}
    (hN : N ∉ sectorSupport x) : extProjOp N x = 0 := by
  rw [← sum_extCoreBasis_repr x, map_sum]
  refine Finset.sum_eq_zero fun np hnp ↦ ?_
  have hne : np.1 ≠ N := fun h ↦ hN (Finset.mem_image.mpr ⟨np, hnp, h⟩)
  rw [map_smul, extProjOp_extCoreKet, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), smul_zero]

/-- Finite sector decomposition $\sum_{N \in S} P_N x = x$ whenever `sectorSupport x ⊆ S`. -/
theorem sum_extProjOp (x : ExtFockCore) {S : Finset ℤ} (hS : sectorSupport x ⊆ S) :
    ∑ N ∈ S, extProjOp N x = x := by
  conv_lhs => rw [← sum_extCoreBasis_repr x]
  simp only [map_sum, map_smul, extProjOp_extCoreKet]
  rw [Finset.sum_comm]
  conv_rhs => rw [← sum_extCoreBasis_repr x]
  refine Finset.sum_congr rfl fun np hnp ↦ ?_
  have hmem : np.1 ∈ S := hS (Finset.mem_image.mpr ⟨np, hnp, rfl⟩)
  rw [Finset.sum_eq_single np.1 (fun N _ hN ↦ by simp [hN.symm]) (fun h ↦ absurd hmem h)]
  simp

/-- Infinite-sum sector decomposition $\sum_{N \in \mathbb{Z}} P_N x = x$ on `ExtFockCore`. -/
theorem tsum_extProjOp (x : ExtFockCore) : ∑' N : ℤ, extProjOp N x = x := by
  rw [tsum_eq_sum (s := sectorSupport x) fun N hN ↦ extProjOp_eq_zero_of_notMem_sectorSupport hN]
  exact sum_extProjOp x Finset.Subset.rfl

end ExtendedVirtualFockSpace

section ExtendedModeOperators

/-- Lift a sector-indexed family `F : ℤ → End ℂ VirtualFockCore` fiberwise to `ExtFockCore`. -/
def extFiberOp (F : ℤ → Module.End ℂ VirtualFockCore) : Module.End ℂ ExtFockCore :=
  extCoreBasis.constr ℂ fun np ↦ extSectorCoreIncl np.1 (F np.1 (coreKet np.2))

/-- Unfolding lemma for `extFiberOp`. -/
theorem extFiberOp_def (F : ℤ → Module.End ℂ VirtualFockCore) :
    extFiberOp F =
      extCoreBasis.constr ℂ fun np ↦ extSectorCoreIncl np.1 (F np.1 (coreKet np.2)) := by
  rfl

/-- Action of `extFiberOp F` on a basis ket `extCoreKet N p`. -/
@[simp] theorem extFiberOp_extCoreKet (F : ℤ → Module.End ℂ VirtualFockCore)
    (N : ℤ) (p : ℕ+ →₀ ℕ) :
    extFiberOp F (extCoreKet N p) = extSectorCoreIncl N (F N (coreKet p)) := by
  simpa [extFiberOp] using
    extCoreBasis.constr_basis ℂ
      (fun np : ℤ × (ℕ+ →₀ ℕ) ↦ extSectorCoreIncl np.1 (F np.1 (coreKet np.2))) (N, p)

/-- Action of `extFiberOp F` on a sector-embedded vector `extSectorCoreIncl N v`. -/
@[simp] theorem extFiberOp_extSectorCoreIncl (F : ℤ → Module.End ℂ VirtualFockCore)
    (N : ℤ) (v : VirtualFockCore) :
    extFiberOp F (extSectorCoreIncl N v) = extSectorCoreIncl N (F N v) := by
  rw [← sum_coreBasis_repr v]
  simp only [map_sum, map_smul, extSectorCoreIncl_coreKet, extFiberOp_extCoreKet]

/-- `extFiberOp` sends the constant identity family to `1`. -/
@[simp] theorem extFiberOp_one : extFiberOp (fun _ ↦ (1 : Module.End ℂ VirtualFockCore)) = 1 := by
  refine extCoreBasis.ext fun np ↦ ?_
  simp

/-- `extFiberOp` is multiplicative in the sector family. -/
theorem extFiberOp_mul (F G : ℤ → Module.End ℂ VirtualFockCore) :
    extFiberOp (fun N ↦ F N * G N) = extFiberOp F * extFiberOp G := by
  refine extCoreBasis.ext fun np ↦ ?_
  simp [mul_apply_eq_comp]

/-- `extFiberOp` commutes with every sector projection `extProjOp N`. -/
theorem extFiberOp_comm_extProjOp (F : ℤ → Module.End ℂ VirtualFockCore) (N : ℤ) :
    extFiberOp F * extProjOp N = extProjOp N * extFiberOp F := by
  refine extCoreBasis.ext fun kp ↦ ?_
  rcases kp with ⟨K, p⟩
  simp only [extCoreBasis_apply, mul_apply_eq_comp, extProjOp_extCoreKet, extFiberOp_extCoreKet]
  by_cases hK : K = N
  · subst hK; simp
  · simp [hK]

/-- Bosonic annihilation operator $a_n$ ($n \in \mathbb{N}_+$) extended to `ExtFockCore`. -/
def extAnnihilMode (n : ℕ+) : Module.End ℂ ExtFockCore :=
  extFiberOp fun _ ↦ annihilMode n

/-- Defining equation for `extAnnihilMode`. -/
theorem extAnnihilMode_def (n : ℕ+) :
    extAnnihilMode n = extFiberOp fun _ ↦ annihilMode n := by rfl

/-- Bosonic creation operator $a_n^*$ ($n \in \mathbb{N}_+$) extended to `ExtFockCore`. -/
def extCreateMode (n : ℕ+) : Module.End ℂ ExtFockCore :=
  extFiberOp fun _ ↦ createMode n

/-- Defining equation for `extCreateMode`. -/
theorem extCreateMode_def (n : ℕ+) :
    extCreateMode n = extFiberOp fun _ ↦ createMode n := by rfl

/-- Zero-mode operator $a_0$ on `ExtFockCore`, acting on sector `N` by
$(N/\sqrt{q})\mathbf{1}$. -/
def extZeroMode (q : ℕ) : Module.End ℂ ExtFockCore :=
  extFiberOp fun N ↦ ((N : ℂ) / Real.sqrt q) • 1

/-- Defining equation for `extZeroMode`. -/
theorem extZeroMode_def (q : ℕ) :
    extZeroMode q = extFiberOp fun N ↦ ((N : ℂ) / Real.sqrt q) • 1 := by rfl

/-- Annihilation modes annihilate every sector vacuum: $a_n |N\rangle = 0$. -/
theorem extAnnihilMode_extCoreVac (N : ℤ) (n : ℕ+) :
    extAnnihilMode n (extCoreVac N) = 0 := by
  rw [extAnnihilMode_def, ← extSectorCoreIncl_coreVac, extFiberOp_extSectorCoreIncl,
    annihilMode_coreVac, map_zero]

/-- Action of `extZeroMode q` on any vector in sector `N`. -/
@[simp] theorem extZeroMode_extSectorCoreIncl (q : ℕ) (N : ℤ) (v : VirtualFockCore) :
    extZeroMode q (extSectorCoreIncl N v) = ((N : ℂ) / Real.sqrt q) • extSectorCoreIncl N v := by
  rw [extZeroMode_def, extFiberOp_extSectorCoreIncl, LinearMap.smul_apply, one_apply_eq_self,
    map_smul]

/-- Eigenvalue equation $a_0 |N\rangle = (N / \sqrt{q}) |N\rangle$. -/
theorem extZeroMode_extCoreVac (q : ℕ) (N : ℤ) :
    extZeroMode q (extCoreVac N) = ((N : ℂ) / Real.sqrt q) • extCoreVac N := by
  rw [← extSectorCoreIncl_coreVac, extZeroMode_extSectorCoreIncl]

/-- Cleared-denominator eigenvalue identity $\sqrt{q}\, a_0 |N\rangle = N |N\rangle$ for
`1 ≤ q`. -/
theorem sqrt_smul_extZeroMode_extCoreVac (q : ℕ) (hq : 1 ≤ q) (N : ℤ) :
    (Real.sqrt q : ℂ) • extZeroMode q (extCoreVac N) = (N : ℂ) • extCoreVac N := by
  have hsqrt : (Real.sqrt q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)).ne'
  rw [extZeroMode_extCoreVac, smul_smul, mul_div_cancel₀ _ hsqrt]

/-- Extended annihilation operators commute pairwise on `ExtFockCore`. -/
theorem extAnnihilMode_comm (n m : ℕ+) :
    extAnnihilMode n * extAnnihilMode m = extAnnihilMode m * extAnnihilMode n := by
  simp only [extAnnihilMode_def, ← extFiberOp_mul, annihilMode_comm]

/-- Extended creation operators commute pairwise on `ExtFockCore`. -/
theorem extCreateMode_comm (n m : ℕ+) :
    extCreateMode n * extCreateMode m = extCreateMode m * extCreateMode n := by
  simp only [extCreateMode_def, ← extFiberOp_mul, createMode_comm]

/-- Extended canonical commutation relation $[a_n, a_m^*] = n \delta_{n,m} \mathbf{1}$. -/
theorem extAnnihilMode_createMode_commutator (n m : ℕ+) :
    extAnnihilMode n * extCreateMode m - extCreateMode m * extAnnihilMode n =
      (if n = m then (n : ℂ) else 0) • (1 : Module.End ℂ ExtFockCore) := by
  refine extCoreBasis.ext fun np ↦ ?_
  rcases np with ⟨N, p⟩
  simp only [extCoreBasis_apply, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    one_apply_eq_self, extAnnihilMode_def, extCreateMode_def, extFiberOp_extCoreKet]
  have hcr := congrArg (· (coreKet p)) (annihilMode_createMode_commutator n m)
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    one_apply_eq_self] at hcr
  rw [← extSectorCoreIncl_coreKet, extFiberOp_extSectorCoreIncl, extFiberOp_extSectorCoreIncl,
    ← map_sub, hcr, map_smul]

/-- Formal adjoint relation $\langle a_n x, y \rangle = \langle x, a_n^* y \rangle$ on
`ExtFockCore`. -/
theorem inner_extAnnihilMode_left (n : ℕ+) (x y : ExtFockCore) :
    ⟪toExtFock (extAnnihilMode n x), toExtFock y⟫_ℂ =
      ⟪toExtFock x, toExtFock (extCreateMode n y)⟫_ℂ := by
  rw [← sum_extCoreBasis_repr x, ← sum_extCoreBasis_repr y]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    extAnnihilMode_def, extCreateMode_def, extFiberOp_extCoreKet]
  simp only [← extSectorCoreIncl_coreKet]
  refine Finset.sum_congr rfl fun kp _ ↦ congrArg _ <| Finset.sum_congr rfl fun mr _ ↦ ?_
  rcases kp with ⟨K, p⟩; rcases mr with ⟨M, r⟩
  rw [inner_extSectorCoreIncl, inner_extSectorCoreIncl]
  by_cases hMK : M = K
  · subst hMK; simp only [↓reduceIte, inner_annihilMode_left]
  · simp [hMK]

private lemma createMode_pow_coreKet (n : ℕ+) (c : ℕ) (r : ℕ+ →₀ ℕ) (hr : r n = 0) :
    ∃ α : ℝ, 0 < α ∧
      (createMode n ^ c) (coreKet r) = (α : ℂ) • coreKet (r + Finsupp.single n c) := by
  induction c with
  | zero => exact ⟨1, one_pos, by simp⟩
  | succ c ih =>
    obtain ⟨α, hα, hpow⟩ := ih
    rw [pow_succ', mul_apply_eq_comp, hpow, map_smul, createMode_coreKet, Finsupp.coe_add,
      Pi.add_apply, hr, zero_add, Finsupp.single_eq_same, smul_smul, ← Complex.ofReal_mul]
    have hpos : 0 < Real.sqrt ((n : ℕ) * (c + 1)) :=
      Real.sqrt_pos.mpr (by positivity)
    refine ⟨Real.sqrt ((n : ℕ) * (c + 1)) * α, mul_pos hpos hα, ?_⟩
    rw [add_assoc, ← Finsupp.single_add, mul_comm α _]

private lemma createMode_pow_prod_comm (n : ℕ+) (c : ℕ) :
    ∀ {K : ℕ} (f : Fin K → ℕ+) (g : Fin K → ℕ),
      (List.ofFn fun j : Fin K ↦ createMode (f j) ^ g j).prod * createMode n ^ c =
        createMode n ^ c * (List.ofFn fun j : Fin K ↦ createMode (f j) ^ g j).prod
  | 0, _, _ => by simp
  | K + 1, f, g => by
    rw [List.ofFn_succ, List.prod_cons, mul_assoc,
      createMode_pow_prod_comm n c (fun j ↦ f j.succ) (fun j ↦ g j.succ), ← mul_assoc,
      (Commute.pow_pow (createMode_comm (f 0) n) (g 0) c).eq, mul_assoc]

private lemma coreKet_eq_smul_prod_createMode (p : ℕ+ →₀ ℕ) :
    ∃ (L : ℕ) (c : ℂ), c ≠ 0 ∧
      coreKet p = c •
        (List.ofFn fun k : Fin L ↦
          createMode k.1.succPNat ^ p k.1.succPNat).prod coreVac := by
  let L : ℕ := p.support.sup fun m : ℕ+ ↦ (m : ℕ)
  have hprefix : ∀ (k : ℕ), ∃ (α : ℝ), 0 < α ∧
      (List.ofFn fun j : Fin k ↦
        createMode j.1.succPNat ^ p j.1.succPNat).prod coreVac =
      (α : ℂ) • coreKet (p.filter fun m : ℕ+ ↦ (m : ℕ) ≤ k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨1, one_pos, ?_⟩
      simp only [List.ofFn_zero, List.prod_nil, one_apply_eq_self, Complex.ofReal_one, one_smul,
        coreVac_def]
      congr 1; ext m; simp
    | succ k ih =>
      obtain ⟨α, hα, hih⟩ := ih
      rw [List.ofFn_succ', List.prod_concat]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [createMode_pow_prod_comm, mul_apply_eq_comp, hih, map_smul]
      have hzero : (p.filter fun m : ℕ+ ↦ (m : ℕ) ≤ k) k.succPNat = 0 := by
        simp [Nat.succPNat_coe]
      obtain ⟨β, hβ, hpow⟩ := createMode_pow_coreKet k.succPNat (p k.succPNat) _ hzero
      rw [hpow, smul_smul, ← Complex.ofReal_mul]
      refine ⟨α * β, mul_pos hα hβ, ?_⟩
      congr 2
      ext m
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.filter_apply, Finsupp.single_apply]
      by_cases hm : k.succPNat = m
      · subst hm; simp [Nat.succPNat_coe]
      · have hne : (m : ℕ) ≠ k + 1 := fun h ↦
          hm (PNat.coe_inj.mp (by rw [Nat.succPNat_coe]; exact h.symm))
        simp only [hm, ↓reduceIte, add_zero]
        by_cases hle : (m : ℕ) ≤ k
        · simp [hle, Nat.le_succ_of_le hle]
        · have hle2 : ¬ (m : ℕ) ≤ k + 1 := by omega
          simp [hle, hle2]
  obtain ⟨α, hα, hL⟩ := hprefix L
  have hfilt : p.filter (fun m : ℕ+ ↦ (m : ℕ) ≤ L) = p := by
    ext m
    by_cases hm : p m = 0
    · simp [Finsupp.filter_apply, hm]
    · have hle : (m : ℕ) ≤ L := Finset.le_sup (f := fun r : ℕ+ ↦ (r : ℕ))
        (Finsupp.mem_support_iff.mpr hm)
      simp [hle]
  rw [hfilt] at hL
  refine ⟨L, (α⁻¹ : ℂ), inv_ne_zero (Complex.ofReal_ne_zero.mpr hα.ne'), ?_⟩
  rw [hL, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hα.ne'), one_smul]

private lemma extCreateMode_pow (n : ℕ+) (c : ℕ) :
    extCreateMode n ^ c = extFiberOp fun _ ↦ createMode n ^ c := by
  induction c with
  | zero => simp
  | succ c ih => rw [pow_succ, pow_succ, ih, extCreateMode_def, ← extFiberOp_mul]

/-- Every basis ket `extCoreKet N p` is a nonzero scalar multiple of a creation-mode monomial
acting on the sector vacuum `extCoreVac N`. -/
theorem extCoreKet_eq_smul_prod_extCreateMode_extCoreVac (N : ℤ) (p : ℕ+ →₀ ℕ) :
    ∃ (L : ℕ) (c : ℂ), c ≠ 0 ∧
      extCoreKet N p = c •
        (List.ofFn fun k : Fin L ↦
          extCreateMode k.1.succPNat ^ p k.1.succPNat).prod (extCoreVac N) := by
  obtain ⟨L, c, hc, hket⟩ := coreKet_eq_smul_prod_createMode p
  have hcomm : ∀ {K : ℕ} (f : Fin K → Module.End ℂ VirtualFockCore) (v : VirtualFockCore),
      (List.ofFn fun k : Fin K ↦ extFiberOp fun _ ↦ f k).prod (extSectorCoreIncl N v) =
        extSectorCoreIncl N ((List.ofFn f).prod v) := by
    intro K f v
    induction K with
    | zero => simp
    | succ K ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, mul_apply_eq_comp,
        mul_apply_eq_comp, ih, extFiberOp_extSectorCoreIncl]
  have hfun : (fun k : Fin L ↦ extCreateMode k.1.succPNat ^ p k.1.succPNat) =
      fun k : Fin L ↦ extFiberOp fun _ ↦ createMode k.1.succPNat ^ p k.1.succPNat :=
    funext fun k ↦ extCreateMode_pow _ _
  refine ⟨L, c, hc, ?_⟩
  rw [← extSectorCoreIncl_coreKet, hket, map_smul, ← extSectorCoreIncl_coreVac]
  congr 1
  rw [hfun]
  exact (hcomm (fun k : Fin L ↦ createMode k.1.succPNat ^ p k.1.succPNat) coreVac).symm

end ExtendedModeOperators

section ShiftAndEstienneModes

private lemma memℓp_shift (q : ℤ) (v : ExtFock) : Memℓp (fun N : ℤ ↦ v (N - q)) 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  refine memℓp_gen ?_
  have hs := ((lp.memℓp v).summable hp).comp_injective (Equiv.subRight q).injective
  exact hs

/-- Unitary shift equivalence $T : \mathcal{G} \xrightarrow{\sim} \mathcal{G}$ mapping
$|N\rangle \mapsto |N + q\rangle$. -/
def shiftUnitEquiv (q : ℕ) : ExtFock ≃ₗᵢ[ℂ] ExtFock where
  toFun v := ⟨fun N : ℤ ↦ v (N - q), memℓp_shift (q : ℤ) v⟩
  invFun v := ⟨fun N : ℤ ↦ v (N + q), show Memℓp (fun N : ℤ ↦ v (N + q)) 2 from by
    simpa [sub_neg_eq_add] using memℓp_shift (-(q : ℤ)) v⟩
  left_inv v := lp.ext (funext fun N ↦ by change v (N + q - q) = v N; simp)
  right_inv v := lp.ext (funext fun N ↦ by change v (N - q + q) = v N; simp)
  map_add' _ _ := lp.ext rfl
  map_smul' _ _ := lp.ext rfl
  norm_map' v := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    congr 1
    exact (Equiv.subRight (q : ℤ)).tsum_eq (fun N : ℤ ↦ ‖v N‖ ^ (2 : ℝ≥0∞).toReal)

/-- Unitary shift isometry $T : \mathcal{G} \to \mathcal{G}$ mapping
$|N\rangle \mapsto |N + q\rangle$. -/
def shiftUnit (q : ℕ) : ExtFock →ₗᵢ[ℂ] ExtFock := (shiftUnitEquiv q).toLinearIsometry

/-- Coordinate formula for `shiftUnit q`. -/
@[simp] theorem shiftUnit_apply (q : ℕ) (v : ExtFock) (N : ℤ) :
    shiftUnit q v N = v (N - q) := by rfl

/-- `shiftUnit q` is surjective (unitary) on `ExtFock`. -/
theorem shiftUnit_surjective (q : ℕ) : Function.Surjective (shiftUnit q) :=
  (shiftUnitEquiv q).surjective

/-- `shiftUnit q` preserves inner products on `ExtFock`. -/
theorem inner_shiftUnit (q : ℕ) (u v : ExtFock) :
    ⟪shiftUnit q u, shiftUnit q v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (shiftUnit q).inner_map_map u v

/-- `shiftUnit q` shifts sector inclusions: $T \circ \iota_N = \iota_{N + q}$. -/
theorem shiftUnit_extSectorIncl (q : ℕ) (N : ℤ) (u : VirtualFock) :
    shiftUnit q (extSectorIncl N u) = extSectorIncl (N + q) u := by
  ext M
  simp only [shiftUnit_apply, extSectorIncl_apply, lp.single_apply, Pi.single_apply,
    sub_eq_iff_eq_add]

/-- Action of `shiftUnit q` on sector vacua: $T |N\rangle = |N + q\rangle$. -/
@[simp] theorem shiftUnit_extFockVac (q : ℕ) (N : ℤ) :
    shiftUnit q (ExtFockVac N) = ExtFockVac (N + q) := by
  have hv : fockVac = fockKet 0 := rfl
  rw [extFockVac_def, extFockVac_def, extFockKet_def, extFockKet_def, ← hv,
    ← extSectorIncl_apply, ← extSectorIncl_apply, shiftUnit_extSectorIncl]

/-- Algebraic shift operator $T : \mathcal{G}_0 \to \mathcal{G}_0$ mapping
$|N; p\rangle \mapsto |N + q; p\rangle$. -/
def extShiftCore (q : ℕ) : Module.End ℂ ExtFockCore :=
  extCoreBasis.constr ℂ fun np ↦ extCoreKet (np.1 + q) np.2

/-- Defining equation for `extShiftCore`. -/
theorem extShiftCore_def (q : ℕ) :
    extShiftCore q = extCoreBasis.constr ℂ fun np ↦ extCoreKet (np.1 + q) np.2 := by rfl

/-- Action of `extShiftCore q` on `extCoreKet N p`. -/
@[simp] theorem extShiftCore_extCoreKet (q : ℕ) (N : ℤ) (p : ℕ+ →₀ ℕ) :
    extShiftCore q (extCoreKet N p) = extCoreKet (N + q) p := by
  simpa [extShiftCore] using
    extCoreBasis.constr_basis ℂ (fun np : ℤ × (ℕ+ →₀ ℕ) ↦ extCoreKet (np.1 + q) np.2) (N, p)

/-- Action of `extShiftCore q` on `extCoreVac N`: $T |N\rangle = |N + q\rangle$. -/
@[simp] theorem extShiftCore_extCoreVac (q : ℕ) (N : ℤ) :
    extShiftCore q (extCoreVac N) = extCoreVac (N + q) := by
  rw [extCoreVac_def, extShiftCore_extCoreKet, ← extCoreVac_def]

/-- Action of `extShiftCore q` on any sector-embedded vector. -/
@[simp] theorem extShiftCore_extSectorCoreIncl (q : ℕ) (N : ℤ) (v : VirtualFockCore) :
    extShiftCore q (extSectorCoreIncl N v) = extSectorCoreIncl (N + q) v := by
  rw [← sum_coreBasis_repr v, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [map_smul, extSectorCoreIncl_coreKet, extShiftCore_extCoreKet]

/-- Compatibility of `extShiftCore q` with the unitary operator `shiftUnit q`. -/
@[simp] theorem toExtFock_extShiftCore (q : ℕ) (x : ExtFockCore) :
    toExtFock (extShiftCore q x) = shiftUnit q (toExtFock x) := by
  rw [← sum_extCoreBasis_repr x]
  simp only [map_sum, map_smul, extShiftCore_extCoreKet, toExtFock_extCoreKet]
  refine Finset.sum_congr rfl fun np _ ↦ ?_
  congr 1
  simpa [extFockKet_def] using (shiftUnit_extSectorIncl q np.1 (fockKet np.2)).symm

/-- `extShiftCore q` preserves inner products on `ExtFockCore`. -/
theorem inner_extShiftCore (q : ℕ) (x y : ExtFockCore) :
    ⟪toExtFock (extShiftCore q x), toExtFock (extShiftCore q y)⟫_ℂ =
      ⟪toExtFock x, toExtFock y⟫_ℂ := by
  rw [toExtFock_extShiftCore, toExtFock_extShiftCore, inner_shiftUnit]

/-- `extShiftCore q` commutes with every sector-independent fiberwise operator. -/
theorem extShiftCore_comm_extFiberOp_const (q : ℕ) (A : Module.End ℂ VirtualFockCore) :
    extShiftCore q * extFiberOp (fun _ ↦ A) = extFiberOp (fun _ ↦ A) * extShiftCore q := by
  refine extCoreBasis.ext fun np ↦ ?_
  rcases np with ⟨N, p⟩
  simp only [extCoreBasis_apply, mul_apply_eq_comp, extFiberOp_extCoreKet,
    extShiftCore_extSectorCoreIncl, extShiftCore_extCoreKet]

/-- Commutation $[T, a_n^*] = 0$ on `ExtFockCore`. -/
theorem extShiftCore_comm_extCreateMode (q : ℕ) (n : ℕ+) :
    extShiftCore q * extCreateMode n = extCreateMode n * extShiftCore q :=
  extShiftCore_comm_extFiberOp_const q (createMode n)

/-- Commutation $[T, a_n] = 0$ on `ExtFockCore`. -/
theorem extShiftCore_comm_extAnnihilMode (q : ℕ) (n : ℕ+) :
    extShiftCore q * extAnnihilMode n = extAnnihilMode n * extShiftCore q :=
  extShiftCore_comm_extFiberOp_const q (annihilMode n)

/-- Commutation relation $[a_0, T] = \sqrt{q}\, T$ for `1 ≤ q`. -/
theorem extZeroMode_shift_commutator (q : ℕ) (hq : 1 ≤ q) :
    extZeroMode q * extShiftCore q - extShiftCore q * extZeroMode q =
      (Real.sqrt q : ℂ) • extShiftCore q := by
  have hsqrt : (Real.sqrt q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)).ne'
  refine extCoreBasis.ext fun np ↦ ?_
  rcases np with ⟨N, p⟩
  simp only [extCoreBasis_apply, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    ← extSectorCoreIncl_coreKet, extShiftCore_extSectorCoreIncl, extZeroMode_extSectorCoreIncl,
    map_smul, ← sub_smul]
  congr 1
  push_cast
  calc
    ((N : ℂ) + (q : ℂ)) / Real.sqrt q - (N : ℂ) / Real.sqrt q
      = (q : ℂ) / Real.sqrt q := by ring
    _ = ((Real.sqrt q : ℂ) * Real.sqrt q) / Real.sqrt q := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg q),
          Complex.ofReal_natCast]
    _ = Real.sqrt q := mul_div_cancel_right₀ _ hsqrt

/-- Vertex operator $W_m$ extended fiberwise to `ExtFockCore`. -/
def extWOp (q : ℕ) (m : ℤ) : Module.End ℂ ExtFockCore :=
  extFiberOp fun _ ↦ WOp q m

/-- Defining equation for `extWOp`. -/
theorem extWOp_def (q : ℕ) (m : ℤ) : extWOp q m = extFiberOp fun _ ↦ WOp q m := by rfl

/-- Action of `extWOp q m` on a sector-embedded vector. -/
@[simp] theorem extWOp_extSectorCoreIncl (q : ℕ) (m N : ℤ) (v : VirtualFockCore) :
    extWOp q m (extSectorCoreIncl N v) = extSectorCoreIncl N (WOp q m v) :=
  extFiberOp_extSectorCoreIncl (fun _ ↦ WOp q m) N v

/-- Commutation $[T, W_m] = 0$ on `ExtFockCore`. -/
theorem extShiftCore_comm_extWOp (q q' : ℕ) (m : ℤ) :
    extShiftCore q * extWOp q' m = extWOp q' m * extShiftCore q :=
  extShiftCore_comm_extFiberOp_const q (WOp q' m)

/-- Commutation $[P_N, W_m] = 0$ on `ExtFockCore`. -/
theorem extProjOp_comm_extWOp (q : ℕ) (m N : ℤ) :
    extProjOp N * extWOp q m = extWOp q m * extProjOp N :=
  (extFiberOp_comm_extProjOp (fun _ ↦ WOp q m) N).symm

/-- Exchange relation $W_m W_k = (-1)^q W_{k-q} W_{m+q}$ lifted to `ExtFockCore`. -/
theorem extWOp_mul_extWOp (q : ℕ) (m k : ℤ) :
    extWOp q m * extWOp q k = (-1 : ℂ) ^ q • (extWOp q (k - q) * extWOp q (m + q)) := by
  refine extCoreBasis.ext fun np ↦ ?_
  rcases np with ⟨N, p⟩
  simp only [extCoreBasis_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    ← extSectorCoreIncl_coreKet, extWOp_extSectorCoreIncl]
  rw [wOp_wOp_apply, map_smul]

/-- Estienne–Papić–Regnault–Bernevig vertex-operator mode
$V_{-m-h} = \sum_{N \in \mathbb{Z}} W_{m-N} T P_N$ on `ExtFockCore`. -/
def estienneMode (q : ℕ) (m : ℤ) : Module.End ℂ ExtFockCore where
  toFun x := ∑' N : ℤ, extWOp q (m - N) (extShiftCore q (extProjOp N x))
  map_add' x y := by
    let S := sectorSupport x ∪ sectorSupport y
    have hsum (z : ExtFockCore) (hz : sectorSupport z ⊆ S) :
        (∑' N : ℤ, extWOp q (m - N) (extShiftCore q (extProjOp N z))) =
          ∑ N ∈ S, extWOp q (m - N) (extShiftCore q (extProjOp N z)) :=
      tsum_eq_sum fun N hN ↦ by
        rw [extProjOp_eq_zero_of_notMem_sectorSupport (fun h ↦ hN (hz h)), map_zero, map_zero]
    rw [hsum x Finset.subset_union_left, hsum y Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    have hxy : ∑' N : ℤ, extWOp q (m - N) (extShiftCore q (extProjOp N (x + y))) =
        ∑ N ∈ S, extWOp q (m - N) (extShiftCore q (extProjOp N (x + y))) :=
      tsum_eq_sum fun N hN ↦ by
        have hx0 := extProjOp_eq_zero_of_notMem_sectorSupport
          (fun h ↦ hN (Finset.mem_union_left _ h))
        have hy0 := extProjOp_eq_zero_of_notMem_sectorSupport
          (fun h ↦ hN (Finset.mem_union_right _ h))
        rw [map_add, hx0, hy0, zero_add, map_zero, map_zero]
    rw [hxy]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    simp only [map_add]
  map_smul' c x := by
    have hsm (z : ExtFockCore) :
        (∑' N : ℤ, extWOp q (m - N) (extShiftCore q (extProjOp N z))) =
          ∑ N ∈ sectorSupport z, extWOp q (m - N) (extShiftCore q (extProjOp N z)) :=
      tsum_eq_sum fun N hN ↦ by
        rw [extProjOp_eq_zero_of_notMem_sectorSupport hN, map_zero, map_zero]
    have hcx : (∑' N : ℤ, extWOp q (m - N) (extShiftCore q (extProjOp N (c • x)))) =
        ∑ N ∈ sectorSupport x, extWOp q (m - N) (extShiftCore q (extProjOp N (c • x))) :=
      tsum_eq_sum fun N hN ↦ by
        rw [map_smul, extProjOp_eq_zero_of_notMem_sectorSupport hN, smul_zero, map_zero, map_zero]
    rw [hcx, hsm x, Finset.smul_sum]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    simp only [RingHom.id_apply, map_smul]

/-- Defining evaluation formula for `estienneMode`. -/
theorem estienneMode_apply (q : ℕ) (m : ℤ) (x : ExtFockCore) :
    estienneMode q m x = ∑' N : ℤ, extWOp q (m - N) (extShiftCore q (extProjOp N x)) := by rfl

/-- Sector action $V_{-m-h} w_N = W_{m-N} T w_N$ for any vector `w_N` in sector `N`. -/
theorem estienneMode_sector_apply (q : ℕ) (m N : ℤ) {w : ExtFockCore} (hw : extProjOp N w = w) :
    estienneMode q m w = extWOp q (m - N) (extShiftCore q w) := by
  rw [estienneMode_apply, tsum_eq_single N]
  · rw [hw]
  · intro M hM
    have hM0 : extProjOp M w = 0 := by
      have hmul := congrArg (· w) (extProjOp_mul_extProjOp M N)
      simpa [mul_apply_eq_comp, hw, hM] using hmul
    rw [hM0, map_zero, map_zero]

/-- Action of `estienneMode q m` on a sector-embedded vector `extSectorCoreIncl N v`. -/
@[simp] theorem estienneMode_extSectorCoreIncl (q : ℕ) (m N : ℤ) (v : VirtualFockCore) :
    estienneMode q m (extSectorCoreIncl N v) = extSectorCoreIncl (N + q) (WOp q (m - N) v) := by
  rw [estienneMode_sector_apply q m N (by simp), extShiftCore_extSectorCoreIncl,
    extWOp_extSectorCoreIncl]

/-- Action of `estienneMode q m` on a sector vacuum `extCoreVac ℓ`. -/
@[simp] theorem estienneMode_extCoreVac (q : ℕ) (m ℓ : ℤ) :
    estienneMode q m (extCoreVac ℓ) = extWOp q (m - ℓ) (extCoreVac (ℓ + q)) := by
  rw [← extSectorCoreIncl_coreVac, estienneMode_extSectorCoreIncl, ← extSectorCoreIncl_coreVac,
    extWOp_extSectorCoreIncl]

/-- Exact composition $V_{-m-h} V_{-k-h} | \ell \rangle = W_{m - q - \ell} W_{k - \ell}
|2q + \ell\rangle$. -/
theorem estienneMode_estienneMode_extCoreVac (q : ℕ) (m k ℓ : ℤ) :
    estienneMode q m (estienneMode q k (extCoreVac ℓ)) =
      extWOp q (m - q - ℓ) (extWOp q (k - ℓ) (extCoreVac (2 * q + ℓ))) := by
  rw [← extSectorCoreIncl_coreVac, estienneMode_extSectorCoreIncl, estienneMode_extSectorCoreIncl,
    ← extSectorCoreIncl_coreVac, extWOp_extSectorCoreIncl, extWOp_extSectorCoreIncl]
  rw [show (ℓ + q + q : ℤ) = 2 * q + ℓ by ring, show m - (ℓ + q) = m - q - ℓ by ring]

end ShiftAndEstienneModes

section ModeProductsAndPermutation

/-- Ordered product $V_{-k_0 - h} \cdots V_{-k_{N-1} - h}$ on `ExtFockCore`. -/
def estienneProd (q : ℕ) {N : ℕ} (k : Fin N → ℤ) : Module.End ℂ ExtFockCore :=
  (List.ofFn fun i : Fin N ↦ estienneMode q (k i)).prod

/-- Unfolding lemma for `estienneProd`. -/
theorem estienneProd_def (q : ℕ) {N : ℕ} (k : Fin N → ℤ) :
    estienneProd q k = (List.ofFn fun i : Fin N ↦ estienneMode q (k i)).prod := by rfl

/-- Empty product of Estienne mode operators equals `1`. -/
@[simp] theorem estienneProd_zero (q : ℕ) (k : Fin 0 → ℤ) : estienneProd q k = 1 := by
  simp [estienneProd]

/-- Head-tail decomposition of `estienneProd`. -/
theorem estienneProd_succ (q : ℕ) {N : ℕ} (k : Fin (N + 1) → ℤ) :
    estienneProd q k = estienneMode q (k 0) * estienneProd q (fun i ↦ k i.succ) := by
  simp [estienneProd, List.ofFn_succ]

/-- Fiberwise lift of the ordered product `wListProd q m` to `ExtFockCore`. -/
def extWListProd (q : ℕ) {N : ℕ} (m : Fin N → ℤ) : Module.End ℂ ExtFockCore :=
  extFiberOp fun _ ↦ wListProd q m

/-- Unfolding lemma for `extWListProd`. -/
theorem extWListProd_def (q : ℕ) {N : ℕ} (m : Fin N → ℤ) :
    extWListProd q m = extFiberOp fun _ ↦ wListProd q m := by rfl

/-- Action of `extWListProd q m` on a sector-embedded vector. -/
@[simp] theorem extWListProd_extSectorCoreIncl (q : ℕ) {N : ℕ} (m : Fin N → ℤ) (M : ℤ)
    (v : VirtualFockCore) :
    extWListProd q m (extSectorCoreIncl M v) = extSectorCoreIncl M (wListProd q m v) :=
  extFiberOp_extSectorCoreIncl _ M v

/-- Sector action of `estienneProd q k` on any vector in sector `M`. -/
theorem estienneProd_extSectorCoreIncl (q : ℕ) :
    ∀ {N : ℕ} (k : Fin N → ℤ) (M : ℤ) (v : VirtualFockCore),
      estienneProd q k (extSectorCoreIncl M v) =
        extSectorCoreIncl (M + (q : ℤ) * N)
          (wListProd q (fun i : Fin N ↦ k i - (M + (q : ℤ) * (N - 1 - i.1))) v)
  | 0, k, M, v => by simp
  | N + 1, k, M, v => by
    rw [estienneProd_succ, mul_apply_eq_comp,
      estienneProd_extSectorCoreIncl q (fun i ↦ k i.succ) M v,
      estienneMode_extSectorCoreIncl, wListProd_succ, mul_apply_eq_comp]
    have hsec : M + (q : ℤ) * N + q = M + (q : ℤ) * ((N + 1 : ℕ) : ℤ) := by push_cast; ring
    have h0 : k 0 - (M + (q : ℤ) * N) =
        k 0 - (M + (q : ℤ) * ((N + 1 : ℕ) - 1 - ((0 : Fin (N + 1)).1 : ℤ))) := by
      simp
    have htail : (fun i : Fin N ↦ k i.succ - (M + (q : ℤ) * ((N : ℤ) - 1 - i.1))) =
        fun i : Fin N ↦
          k i.succ - (M + (q : ℤ) * (((N + 1 : ℕ) : ℤ) - 1 - (i.succ.1 : ℤ))) := by
      funext i; simp only [Fin.val_succ]; push_cast; ring
    rw [hsec, h0, htail]

/-- Exact link between `estienneProd` matrix elements and `wListProd` vacuum expectations. -/
theorem inner_extCoreVac_estienneProd_eq_wListProd (q N : ℕ) (k : Fin N → ℤ) :
    ⟪toExtFock (extCoreVac (q * N)), toExtFock (estienneProd q k (extCoreVac 0))⟫_ℂ =
      ⟪fockVac, toFock (wListProd q (fun i ↦ k i - (q : ℤ) * (N - 1 - i.1)) coreVac)⟫_ℂ := by
  rw [← extSectorCoreIncl_coreVac 0, estienneProd_extSectorCoreIncl, zero_add,
    ← extSectorCoreIncl_coreVac (q * N), inner_extSectorCoreIncl]
  simp only [↓reduceIte, zero_add]
  rfl

/-- Intermediate form of the mode-product inner product in sector `q * N` using `extWListProd`. -/
theorem inner_extCoreVac_estienneProd_eq_extWListProd (q N : ℕ) (k : Fin N → ℤ) :
    ⟪toExtFock (extCoreVac (q * N)), toExtFock (estienneProd q k (extCoreVac 0))⟫_ℂ =
      ⟪toExtFock (extCoreVac (q * N)),
        toExtFock (extWListProd q (fun i ↦ k i - (q : ℤ) * (N - 1 - i.1))
          (extCoreVac (q * N)))⟫_ℂ := by
  rw [inner_extCoreVac_estienneProd_eq_wListProd, ← extSectorCoreIncl_coreVac (q * N),
    extWListProd_extSectorCoreIncl, inner_extSectorCoreIncl]
  simp only [↓reduceIte]
  rfl

/-- Exact link between `estienneProd` matrix elements and shifted `wProd` vacuum expectations. -/
theorem inner_extCoreVac_estienneProd_eq_wProd (q N : ℕ) (k : Fin N → ℤ) :
    ⟪toExtFock (extCoreVac (q * N)), toExtFock (estienneProd q k (extCoreVac 0))⟫_ℂ =
      (-1 : ℂ) ^ (q * (N * (N - 1) / 2)) * ⟪fockVac, toFock (wProd q k coreVac)⟫_ℂ := by
  rw [inner_extCoreVac_estienneProd_eq_wListProd, wListProd_shifted_eq_wProd,
    LinearMap.smul_apply, map_smul, inner_smul_right]

/-- Repaired permutation symmetry for Estienne mode products:
$\langle qN | V_{-k_{\sigma(1)}-h} \cdots V_{-k_{\sigma(N)}-h} | 0 \rangle =
\mathrm{sgn}(\sigma)^q \langle qN | V_{-k_1-h} \cdots V_{-k_N-h} | 0 \rangle$. -/
theorem inner_extCoreVac_estienneProd_perm (q N : ℕ) (k : Fin N → ℤ) (σ : Equiv.Perm (Fin N)) :
    ⟪toExtFock (extCoreVac (q * N)), toExtFock (estienneProd q (k ∘ σ) (extCoreVac 0))⟫_ℂ =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q *
        ⟪toExtFock (extCoreVac (q * N)), toExtFock (estienneProd q k (extCoreVac 0))⟫_ℂ := by
  rw [inner_extCoreVac_estienneProd_eq_wProd, inner_extCoreVac_estienneProd_eq_wProd]
  have hp := congrArg (fun T : Module.End ℂ VirtualFockCore ↦ ⟪fockVac, toFock (T coreVac)⟫_ℂ)
    (wProd_perm q k σ)
  simp only [LinearMap.smul_apply, map_smul, inner_smul_right] at hp
  rw [hp]
  have hsgn : (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q) * (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q) = 1 := by
    rw [← mul_pow]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  calc
    (-1 : ℂ) ^ (q * (N * (N - 1) / 2)) * ⟪fockVac, toFock (wProd q (k ∘ σ) coreVac)⟫_ℂ
      = (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q * (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q)) *
          ((-1 : ℂ) ^ (q * (N * (N - 1) / 2)) *
            ⟪fockVac, toFock (wProd q (k ∘ σ) coreVac)⟫_ℂ) := by
        rw [hsgn, one_mul]
    _ = ((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q *
          ((-1 : ℂ) ^ (q * (N * (N - 1) / 2)) *
            (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ q *
              ⟪fockVac, toFock (wProd q (k ∘ σ) coreVac)⟫_ℂ)) := by
        ring

/-- Concrete witness disproving the un-negated right-hand side printed in Appendix B's
permutation equation: at $q = 1, N = 2, \mathbf{k} = (0, 1), \sigma = 1$, the left-hand side is
$-1$ while replacing $-k_j$ by $+k_j$ on the right-hand side yields $0$. -/
theorem erratum_permutation_sign_disproof :
    let k : Fin 2 → ℤ := ![0, 1]
    let σ : Equiv.Perm (Fin 2) := 1
    ⟪toExtFock (extCoreVac ((1 : ℤ) * 2)),
        toExtFock (estienneProd 1 (k ∘ σ) (extCoreVac 0))⟫_ℂ ≠
      ((Equiv.Perm.sign σ : ℤ) : ℂ) ^ 1 *
        ⟪toExtFock (extCoreVac ((1 : ℤ) * 2)),
          toExtFock (estienneProd 1 (-k) (extCoreVac 0))⟫_ℂ := by
  intro k σ
  have hL : ⟪toExtFock (extCoreVac ((1 : ℤ) * 2)),
      toExtFock (estienneProd 1 (k ∘ σ) (extCoreVac 0))⟫_ℂ = (-1 : ℂ) := by
    rw [show ((1 : ℤ) * 2) = ((1 : ℕ) : ℤ) * ((2 : ℕ) : ℤ) by norm_num,
      inner_extCoreVac_estienneProd_eq_wListProd, inner_fockVac_wListProd_coreVac]
    let e₀ : { p : Fin 2 × Fin 2 // p.1 < p.2 } := ⟨(0, 1), by decide⟩
    let ℓ₀ : { p : Fin 2 × Fin 2 // p.1 < p.2 } → Fin 2 := fun _ ↦ 1
    have he0 : ∀ e : { p : Fin 2 × Fin 2 // p.1 < p.2 }, e = e₀ := by
      rintro ⟨⟨a, b⟩, hab⟩
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | rfl
    have hcond : ∀ ℓ : { p : Fin 2 × Fin 2 // p.1 < p.2 } → Fin 2,
        (∀ s : Fin 2, (k ∘ σ) s - ((1 : ℕ) : ℤ) * (((2 : ℕ) : ℤ) - 1 - s.1) +
            ((∑ u ∈ Finset.Ioi s, if h : s < u then ((ℓ ⟨(s, u), h⟩ : ℕ) : ℤ) else 0) -
              ∑ t ∈ Finset.Iio s, if h : t < s then ((ℓ ⟨(t, s), h⟩ : ℕ) : ℤ) else 0) = 0) ↔
          ℓ = ℓ₀ := by
      intro ℓ
      rw [Fin.forall_fin_two]
      have hIoi0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
      have hIio0 : Finset.Iio (0 : Fin 2) = ∅ := by decide
      have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
      have hIio1 : Finset.Iio (1 : Fin 2) = {0} := by decide
      have hlt01 : (0 : Fin 2) < 1 := by decide
      simp only [Function.comp_apply, Equiv.Perm.one_apply, k, σ, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, hIoi0, hIio0, hIoi1, hIio1,
        Finset.sum_singleton, Finset.sum_empty, Fin.val_zero, Fin.val_one, hlt01, ↓reduceDIte]
      constructor
      · intro h
        have he : ((ℓ ⟨(0, 1), hlt01⟩ : ℕ) : ℤ) = ((ℓ e₀ : ℕ) : ℤ) := rfl
        rw [he] at h
        have hlt : (ℓ e₀ : ℕ) < 2 := (ℓ e₀).isLt
        have hval : (ℓ e₀ : ℕ) = 1 := by omega
        funext e
        rw [he0 e]
        exact Fin.ext (by simpa [ℓ₀] using hval)
      · intro h
        rw [h]
        simp [ℓ₀]
    rw [Fintype.sum_eq_single ℓ₀]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hcond ℓ₀).mpr rfl) h),
        Finset.prod_eq_single e₀ (fun e _ he ↦ absurd (he0 e) he)
          (fun h ↦ absurd (Finset.mem_univ e₀) h)]
      simp [ℓ₀]
    · intro ℓ hℓ
      exact ite_eq_right_iff.mpr (fun h ↦ absurd ((hcond ℓ).mp h) hℓ)
  have hR : ⟪toExtFock (extCoreVac ((1 : ℤ) * 2)),
      toExtFock (estienneProd 1 (-k) (extCoreVac 0))⟫_ℂ = 0 := by
    rw [show ((1 : ℤ) * 2) = ((1 : ℕ) : ℤ) * ((2 : ℕ) : ℤ) by norm_num,
      inner_extCoreVac_estienneProd_eq_wListProd]
    exact wListProd_shifted_inner_eq_zero_of_exists_neg 1 2 (-k) ⟨1, by decide⟩
  rw [hL, hR, mul_zero]
  norm_num

end ModeProductsAndPermutation

section CommutationAndRemarkErrata

/-- Directly from `V_{-m-h} = ∑_N W_{m-N} T P_N` and `W_a W_b = (-1)^q W_{b-q} W_{a+q}`,
the Estienne mode operators satisfy exact graded (anti)commutation on `ExtFockCore`:
$V_{-m-h} V_{-k-h} = (-1)^q V_{-k-h} V_{-m-h}$. -/
theorem estienneMode_mul_estienneMode (q : ℕ) (m k : ℤ) :
    estienneMode q m * estienneMode q k =
      (-1 : ℂ) ^ q • (estienneMode q k * estienneMode q m) := by
  refine extCoreBasis.ext fun np ↦ ?_
  rcases np with ⟨N, p⟩
  simp only [extCoreBasis_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    ← extSectorCoreIncl_coreKet, estienneMode_extSectorCoreIncl]
  have hw := congrArg (· (coreKet p)) (wOp_mul_wOp q (m - (N + q)) (k - N))
  simp only [mul_apply_eq_comp, LinearMap.smul_apply] at hw
  rw [hw, map_smul, show k - N - q = k - (N + q) by ring, show m - (N + q) + q = m - N by ring]

/-- For even `q`, the mode operators $V_{-m-h}$ commute pairwise on `ExtFockCore`. -/
theorem estienneMode_comm_of_even {q : ℕ} (hq : Even q) (m k : ℤ) :
    estienneMode q m * estienneMode q k = estienneMode q k * estienneMode q m := by
  rw [estienneMode_mul_estienneMode, hq.neg_one_pow, one_smul]

/-- For odd `q`, the mode operators $V_{-m-h}$ anticommute pairwise on `ExtFockCore`. -/
theorem estienneMode_anticomm_of_odd {q : ℕ} (hq : Odd q) (m k : ℤ) :
    estienneMode q m * estienneMode q k = -(estienneMode q k * estienneMode q m) := by
  rw [estienneMode_mul_estienneMode, hq.neg_one_pow, neg_one_smul]

private lemma wOp_coreVac (q : ℕ) (m : ℤ) : WOp q m coreVac = DMinus q m coreVac := by
  rw [wOp_apply_eq_sum q m coreVac (N := 0) (by rw [maxMomentum_coreVac])]
  simp

private lemma wOp_coreVac_of_neg (q : ℕ) {m : ℤ} (hm : m < 0) : WOp q m coreVac = 0 := by
  rw [wOp_coreVac, dMinus_of_neg q hm, LinearMap.zero_apply]

private lemma wOp_zero_coreVac (q : ℕ) : WOp q 0 coreVac = coreVac := by
  rw [wOp_coreVac, dMinus_zero, one_apply_eq_self]

/-- Concrete witness disproving the intermediate Remark identity
$V_{-m-h} V_{-k-h} |\ell\rangle = W_{m - q - \ell} W_k |2q + \ell\rangle$ (which dropped $-\ell$
in $W_{k-\ell}$) at $q = 1, m = 2, k = 0, \ell = 1$: the left-hand side is $0$ while the
right-hand side is $|3\rangle \neq 0$. -/
theorem erratum_remark_L2290_witness :
    estienneMode 1 2 (estienneMode 1 0 (extCoreVac 1)) ≠
      extWOp 1 (2 - 1 - 1) (extWOp 1 0 (extCoreVac (2 * 1 + 1))) := by
  rw [estienneMode_estienneMode_extCoreVac, show (2 : ℤ) * ↑(1 : ℕ) + 1 = 3 by norm_num,
    show (2 : ℤ) * 1 + 1 = 3 by norm_num, ← extSectorCoreIncl_coreVac 3,
    extWOp_extSectorCoreIncl, extWOp_extSectorCoreIncl, extWOp_extSectorCoreIncl,
    extWOp_extSectorCoreIncl]
  rw [show (2 : ℤ) - ↑(1 : ℕ) - 1 = 0 by norm_num, show (2 : ℤ) - 1 - 1 = 0 by norm_num,
    show (0 : ℤ) - 1 = -1 by norm_num, wOp_coreVac_of_neg 1 (by norm_num), map_zero, map_zero,
    wOp_zero_coreVac, wOp_zero_coreVac, extSectorCoreIncl_coreVac]
  exact (extCoreVac_ne_zero _).symm

/-- Negation of the universally quantified intermediate Remark formula dropping $-\ell$. -/
theorem erratum_remark_L2290_disproof :
    ¬ ∀ (q : ℕ) (m k ℓ : ℤ),
      estienneMode q m (estienneMode q k (extCoreVac ℓ)) =
        extWOp q (m - q - ℓ) (extWOp q k (extCoreVac (2 * q + ℓ))) := by
  intro h
  exact erratum_remark_L2290_witness (h 1 2 0 1)

/-- Disproof of the ket-`0` evaluation claimed in the Remark of Appendix B.2: for every `1 ≤ q`,
both $V_{0-h} V_{-(-q)-h} |0\rangle$ and $V_{-(-q)-h} V_{0-h} |0\rangle$ equal $0$ (they
agree rather than differing, and $V_{-(-q)-h} V_{0-h} |0\rangle \neq W_0 W_0 |0\rangle$). -/
theorem erratum_remark_L2293_at_zero (q : ℕ) (hq : 1 ≤ q) :
    estienneMode q 0 (estienneMode q (-(q : ℤ)) (extCoreVac 0)) = 0 ∧
      estienneMode q (-(q : ℤ)) (estienneMode q 0 (extCoreVac 0)) = 0 ∧
      extWOp q 0 (extWOp q 0 (extCoreVac 0)) = extCoreVac 0 ∧
      estienneMode q (-(q : ℤ)) (estienneMode q 0 (extCoreVac 0)) ≠
        extWOp q 0 (extWOp q 0 (extCoreVac 0)) ∧
      estienneMode q (-(q : ℤ)) (estienneMode q 0 (extCoreVac 0)) ≠
        extWOp q 0 (extWOp q 0 (extCoreVac (2 * (q : ℤ)))) := by
  have hqneg : -(q : ℤ) < 0 := by omega
  have hq2neg : -(q : ℤ) - (q : ℤ) < 0 := by omega
  have h1 : estienneMode q 0 (estienneMode q (-(q : ℤ)) (extCoreVac 0)) = 0 := by
    rw [estienneMode_estienneMode_extCoreVac, ← extSectorCoreIncl_coreVac,
      extWOp_extSectorCoreIncl, extWOp_extSectorCoreIncl,
      show (-(q : ℤ) - 0 : ℤ) = -(q : ℤ) by ring, wOp_coreVac_of_neg q hqneg, map_zero, map_zero]
  have h2 : estienneMode q (-(q : ℤ)) (estienneMode q 0 (extCoreVac 0)) = 0 := by
    rw [← extSectorCoreIncl_coreVac, estienneMode_extSectorCoreIncl, sub_zero, zero_add,
      wOp_zero_coreVac, estienneMode_extSectorCoreIncl, wOp_coreVac_of_neg q hq2neg, map_zero]
  have h3 : extWOp q 0 (extWOp q 0 (extCoreVac 0)) = extCoreVac 0 := by
    rw [← extSectorCoreIncl_coreVac, extWOp_extSectorCoreIncl, extWOp_extSectorCoreIncl,
      wOp_zero_coreVac, wOp_zero_coreVac, extSectorCoreIncl_coreVac]
  have h4 : extWOp q 0 (extWOp q 0 (extCoreVac (2 * (q : ℤ)))) = extCoreVac (2 * (q : ℤ)) := by
    rw [← extSectorCoreIncl_coreVac, extWOp_extSectorCoreIncl, extWOp_extSectorCoreIncl,
      wOp_zero_coreVac, wOp_zero_coreVac, extSectorCoreIncl_coreVac]
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · rw [h2, h3]; exact (extCoreVac_ne_zero 0).symm
  · rw [h2, h4]; exact (extCoreVac_ne_zero (2 * (q : ℤ))).symm

private lemma dMinusAdj_1_1_single21 :
    dMinusAdj 1 1 (coreKet (Finsupp.single (2 : ℕ+) 1)) = 0 := by
  have h01 : (0 : ℤ) ≤ 1 := by norm_num
  rw [dMinusAdj_def, dExpInt_def, ite_eq_left_iff.mpr (fun h ↦ absurd h01 h),
    Int.toNat_one, dExpSeries_of_ne_zero _ _ one_ne_zero, Finset.Icc_self, Finset.sum_singleton]
  simp only [LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun j hj ↦ ?_)
  have hj1 : j 0 = 1 := by
    have hsum := (mem_momentumComps_iff.mp hj).2
    rw [Fin.sum_univ_one] at hsum
    exact PNat.coe_inj.mp hsum
  rw [modeProd_succ, modeProd_zero, mul_one, hj1]
  simp [annihilMode_coreKet, Finsupp.single_eq_of_ne (by decide : (1 : ℕ+) ≠ 2)]

private lemma dMinusAdj_1_2_single21 :
    dMinusAdj 1 2 (coreKet (Finsupp.single (2 : ℕ+) 1)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • coreVac := by
  let u := coreKet (Finsupp.single (2 : ℕ+) 1)
  rw [dMinusAdj_def, dExpInt_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num : (0 : ℤ) ≤ 2) h),
    show (2 : ℤ).toNat = 2 from rfl, dExpSeries_of_ne_zero _ _ (by decide)]
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  have hk2 : ∑ j ∈ momentumComps 2 2,
      (∏ s : Fin 2, (1 / (j s : ℂ))) • modeProd annihilMode j u = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : j 1 = 1 := by
      have hsum := (mem_momentumComps_iff.mp hj).2
      rw [Fin.sum_univ_two] at hsum
      have h0 := (j 0).pos; have h1 := (j 1).pos
      have h1c : ((1 : ℕ+) : ℕ) = 1 := rfl
      exact PNat.coe_inj.mp (by rw [h1c]; omega)
    have hj1' : j (Fin.succ 0) = 1 := hj1
    rw [modeProd_succ, modeProd_succ, modeProd_zero, mul_one, mul_apply_eq_comp, hj1']
    have ha : annihilMode 1 u = 0 := by
      simp [u, annihilMode_coreKet, Finsupp.single_eq_of_ne (by decide : (1 : ℕ+) ≠ 2)]
    rw [ha, map_zero, smul_zero]
  have hm12 : momentumComps 1 2 = {fun _ : Fin 1 ↦ (2 : ℕ+)} := by
    ext j
    simp only [mem_momentumComps_iff, Finset.mem_singleton, Fin.sum_univ_one]
    constructor
    · rintro ⟨_, hsum⟩; funext s; fin_cases s; exact PNat.coe_inj.mp hsum
    · intro h; subst h; exact ⟨fun _ ↦ le_rfl, rfl⟩
  rw [hk2, smul_zero, add_zero, hm12, Finset.sum_singleton, Fin.prod_univ_one, modeProd_succ,
    modeProd_zero, mul_one]
  have ha2 : annihilMode 2 u = (Real.sqrt 2 : ℂ) • coreVac := by
    simp [u, coreVac_def, annihilMode_coreKet, Finsupp.single_eq_same]
  rw [ha2, smul_smul, smul_smul]
  congr 1
  simp only [Real.sqrt_one, Complex.ofReal_one, one_pow, one_div, Nat.factorial_one, Nat.cast_one,
    div_one, one_mul, PNat.val_ofNat, Nat.cast_ofNat, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

private lemma dPlus_1_2_dMinus_1_2_coreVac :
    DPlus 1 2 (DMinus 1 2 coreVac) = 0 := by
  have h := congrArg (· coreVac) (dPlus_mul_dMinus 1 2 2)
  simpa [mul_apply_eq_comp, Finset.sum_range_succ] using h

/-- Disproof of the Remark evaluation at the intended parameter choice
$q = 1, m = 0, k = -1, \ell = -2$ (so $2q + \ell = 0$): $V_{0-h} V_{1-h} |-2\rangle \neq 0$,
$V_{1-h} V_{0-h} |-2\rangle \neq |0\rangle$, and the two operators anticommute on $|-2\rangle$. -/
theorem erratum_remark_L2293_at_neg_two_q :
    estienneMode 1 0 (estienneMode 1 (-1) (extCoreVac (-2))) ≠ 0 ∧
      estienneMode 1 (-1) (estienneMode 1 0 (extCoreVac (-2))) ≠ extCoreVac 0 ∧
      estienneMode 1 0 (estienneMode 1 (-1) (extCoreVac (-2))) =
        -(estienneMode 1 (-1) (estienneMode 1 0 (extCoreVac (-2)))) := by
  let u := coreKet (Finsupp.single (2 : ℕ+) 1)
  have h2mem : toFock (WOp 1 2 coreVac) ∈ momentumSubspace 2 := by
    have h0 : toFock coreVac ∈ momentumSubspace 0 := by
      rw [coreVac_def]; exact coreKet_mem_momentumSubspace 0
    have h2int := wOp_mem_momentumSubspace 1 2 0 h0
    rw [mem_momentumSubspace_iff]
    intro p hp
    exact Int.ofNat.inj ((mem_momentumSubspaceInt_iff ((0 : ℕ) + 2 : ℤ) _).mp h2int p hp)
  have hxmem : toFock (WOp 1 0 (WOp 1 2 coreVac)) ∈ momentumSubspace 2 := by
    have hxint := wOp_mem_momentumSubspace 1 0 2 h2mem
    rw [mem_momentumSubspace_iff]
    intro p hp
    exact Int.ofNat.inj ((mem_momentumSubspaceInt_iff ((2 : ℕ) + 0 : ℤ) _).mp hxint p hp)
  have hsum0 : WOp 1 0 (WOp 1 2 coreVac) =
      ∑ ℓ ∈ ({0, 1, 2} : Finset ℤ), DMinus 1 (0 + ℓ) (DPlus 1 ℓ (WOp 1 2 coreVac)) := by
    rw [wOp_apply_eq_tsum 1 0 (WOp 1 2 coreVac)]
    refine tsum_eq_sum fun ℓ hℓ ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hℓ
    by_cases hneg : ℓ < 0
    · rw [dPlus_of_neg 1 hneg, LinearMap.zero_apply, map_zero]
    · have hgt : (2 : ℤ) < ℓ := by omega
      have hd := dPlus_mem_momentumSubspace 1 ℓ 2 h2mem
      rw [momentumSubspaceInt_of_neg (by omega), Submodule.mem_bot] at hd
      rw [toFock.injective (hd.trans (map_zero toFock).symm), map_zero]
  have hw_inner :
      ⟪toFock u, toFock (WOp 1 0 (WOp 1 2 coreVac))⟫_ℂ = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [hsum0, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [zero_add]
    rw [wOp_coreVac, dPlus_zero, one_apply_eq_self, dPlus_1_2_dMinus_1_2_coreVac,
      map_zero, add_zero, map_add, inner_add_right, ← inner_dMinusAdj_left, dMinusAdj_zero,
      one_apply_eq_self]
    dsimp only [u]
    rw [← inner_dMinusAdj_left, dMinusAdj_1_2_single21, map_smul, inner_smul_left,
      ← inner_dMinusAdj_left, dMinusAdj_1_1_single21, map_zero, inner_zero_left, add_zero]
    have hvac : ⟪toFock coreVac, toFock coreVac⟫_ℂ = 1 := by
      rw [coreVac_def, inner_coreKet]; simp
    rw [hvac, mul_one, Complex.conj_ofReal]
  have h02_ne : WOp 1 0 (WOp 1 2 coreVac) ≠ 0 := by
    intro h0
    rw [h0, map_zero, inner_zero_right] at hw_inner
    have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
    exact hpos.ne' (Complex.ofReal_inj.mp hw_inner.symm)
  have h02_ne_vac : WOp 1 0 (WOp 1 2 coreVac) ≠ coreVac := by
    intro hvac
    have hvac0 : toFock coreVac = fockVac := rfl
    have h0 : fockVac ∈ momentumSubspace 0 := by
      rw [← hvac0, coreVac_def]; exact coreKet_mem_momentumSubspace 0
    have hz := inner_eq_zero_of_mem_momentumSubspace (by decide : 0 ≠ 2) h0 hxmem
    rw [hvac, ← hvac0, coreVac_def, inner_coreKet] at hz
    simp at hz
  have hB : estienneMode 1 (-1) (estienneMode 1 0 (extCoreVac (-2))) =
      extSectorCoreIncl 0 (WOp 1 0 (WOp 1 2 coreVac)) := by
    rw [estienneMode_estienneMode_extCoreVac, show (2 : ℤ) * ↑(1 : ℕ) + -2 = 0 by norm_num,
      ← extSectorCoreIncl_coreVac 0, extWOp_extSectorCoreIncl, extWOp_extSectorCoreIncl,
      show (-1 : ℤ) - ↑(1 : ℕ) - -2 = 0 by norm_num, show (0 : ℤ) - -2 = 2 by norm_num]
  have hanti : estienneMode 1 0 (estienneMode 1 (-1) (extCoreVac (-2))) =
      -(estienneMode 1 (-1) (estienneMode 1 0 (extCoreVac (-2)))) := by
    have hmul := congrArg (· (extCoreVac (-2))) (estienneMode_mul_estienneMode 1 0 (-1))
    simpa [mul_apply_eq_comp] using hmul
  refine ⟨?_, ?_, hanti⟩
  · rw [hanti, neg_ne_zero, hB]
    intro h0
    exact h02_ne (extSectorCoreIncl_injective 0 (h0.trans (map_zero _).symm))
  · rw [hB, ← extSectorCoreIncl_coreVac 0]
    exact fun h ↦ h02_ne_vac (extSectorCoreIncl_injective 0 h)

/-- Disproof of the non-(anti)commutation claim in the Remark of Appendix B.2: for every `q : ℕ`
and every `m, k : ℤ`, `estienneMode q m` and `estienneMode q k` satisfy graded (anti)commutation
`V_{-m-h} V_{-k-h} = (-1)^q V_{-k-h} V_{-m-h}` (commuting for even `q` and anticommuting for
odd `q`). -/
theorem erratum_remark_non_anticomm_disproof :
    (¬ ∃ (q : ℕ) (m k : ℤ),
      estienneMode q m * estienneMode q k ≠
        (-1 : ℂ) ^ q • (estienneMode q k * estienneMode q m)) ∧
    (¬ ∃ (q : ℕ) (m k : ℤ),
      estienneMode q m * estienneMode q k ≠ estienneMode q k * estienneMode q m ∧
      estienneMode q m * estienneMode q k ≠ -(estienneMode q k * estienneMode q m)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨q, m, k, hne⟩
    exact hne (estienneMode_mul_estienneMode q m k)
  · rintro ⟨q, m, k, hc, ha⟩
    rcases Nat.even_or_odd q with hev | hod
    · exact hc (estienneMode_comm_of_even hev m k)
    · exact ha (estienneMode_anticomm_of_odd hod m k)

end CommutationAndRemarkErrata

end

end Papers.arxiv_2601_12165
