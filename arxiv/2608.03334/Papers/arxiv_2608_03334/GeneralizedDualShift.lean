module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Ranjan Bhuia, "Nearly invariant
   subspaces and weighted dual truncated Toeplitz operators", arXiv:2608.03334,
   https://arxiv.org/abs/2608.03334. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03334.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The Generalized Dual Shift on Complements of Nearly Invariant Subspaces

Formalization of Section 5 of Sudip Ranjan Bhuia, *Nearly invariant subspaces and weighted dual
truncated Toeplitz operators* (`arXiv:2608.03334`), proved under standard Lean axioms, together
with a joint intended-domain non-vacuity witness for non-inner extremal multipliers.

## Main declarations

* `Papers.arxiv_2608_03334.classical_modelSpace_commutator_starProjection_shift` — classical
  model-space commutator $[P_u, M_z] = 1 \otimes \bar z - u \otimes \bar z u$.
* `Papers.arxiv_2608_03334.commutator_starProjection_shift`,
  `Papers.arxiv_2608_03334.commutator_shift_starProjection`,
  `Papers.arxiv_2608_03334.finrank_range_commutator_starProjection_shift_le_two`, and
  `Papers.arxiv_2608_03334.finrank_range_commutator_shift_starProjection_le_two` — Lemma 5.1
  (`lem:commutators`), expressing $[P_{\mathcal{M}}, M_z]$ and $[M_{\bar z}, P_{\mathcal{M}}]$
  as differences of two rank-one operators and showing rank at most $2$.
* `Papers.arxiv_2608_03334.shiftDefectDelta1`,
  `Papers.arxiv_2608_03334.shiftDefectDelta2`,
  `Papers.arxiv_2608_03334.shift_defect_eq`, and
  `Papers.arxiv_2608_03334.finrank_range_shift_defect_le_four` — Theorem 5.2
  (`thm:shift_defect`), proving $S_{\mathcal{M}^\perp}^* D_\varphi^{\mathcal{M}}
  S_{\mathcal{M}^\perp} - D_\varphi^{\mathcal{M}} = \Delta_1 + \Delta_2$ with rank at most $4$.
* `Papers.arxiv_2608_03334.generalizedDualShift_action`,
  `Papers.arxiv_2608_03334.generalizedDualShift_sub_shift_eq`,
  `Papers.arxiv_2608_03334.finrank_range_generalizedDualShift_sub_shift_le_two`, and
  `Papers.arxiv_2608_03334.classicalDualShift_action_of_eval_zero` — Proposition 5.3
  (`prop:dual_shift_action`) and the classical single-rank-one reduction when $u(0) = 0$.
* `Papers.arxiv_2608_03334.exists_nonInner_nearlyInvariant_witness` — joint non-vacuity witness
  for a nonconstant inner function $u$ with $u(0) = 0$ and a nonzero proper nearly
  $S^*$-invariant subspace $\mathcal{M} = h K_u$ whose extremal multiplier $h$ is not inner.
-/

namespace Papers.arxiv_2608_03334

open MeasureTheory Complex Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

/-! ### Private algebraic, projection, and finite-rank helpers -/

private lemma clm_eq_of_fourierBasis_eq {S T : L2T →L[ℂ] L2T}
    (h : ∀ n : ℤ, S (fourierBasis (T := 1) n) = T (fourierBasis (T := 1) n)) : S = T := by
  have hker : Submodule.span ℂ (Set.range (fourierBasis (T := 1))) ≤
      LinearMap.ker (S - T).toLinearMap :=
    Submodule.span_le.mpr fun x ⟨n, hn⟩ ↦ by
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        sub_apply, ← hn, h n, sub_self]
  have hclosed : IsClosed (LinearMap.ker (S - T).toLinearMap : Set L2T) :=
    isClosed_singleton.preimage (S - T).continuous
  have htop : (Submodule.span ℂ (Set.range (fourierBasis (T := 1)))).topologicalClosure ≤
      LinearMap.ker (S - T).toLinearMap :=
    Submodule.topologicalClosure_minimal _ hker hclosed
  rw [(fourierBasis (T := 1)).dense_span] at htop
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hf : f ∈ LinearMap.ker (S - T).toLinearMap := htop (by trivial)
  exact sub_eq_zero.mp hf

private lemma finiteDimensional_and_finrank_range_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {n : ℕ} (T : F →L[ℂ] E) (v : Fin n → E)
    (hmem : ∀ f : F, T f ∈ Submodule.span ℂ (Set.range v)) :
    FiniteDimensional ℂ (LinearMap.range T.toLinearMap) ∧
      Module.finrank ℂ (LinearMap.range T.toLinearMap) ≤ n := by
  have hle : LinearMap.range T.toLinearMap ≤ Submodule.span ℂ (Set.range v) := by
    rintro _ ⟨f, rfl⟩
    exact hmem f
  have hfd : FiniteDimensional ℂ (Submodule.span ℂ (Set.range v)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  refine ⟨Submodule.finiteDimensional_of_le hle, ?_⟩
  have h1 : Module.finrank ℂ (LinearMap.range T.toLinearMap) ≤
      Module.finrank ℂ (Submodule.span ℂ (Set.range v)) := Submodule.finrank_mono hle
  have h2 : Module.finrank ℂ (Submodule.span ℂ (Set.range v)) ≤ Fintype.card (Fin n) :=
    finrank_range_le_card v
  exact h1.trans (h2.trans (Fintype.card_fin n).le)

private lemma fourierLp_neg_one_mul_one :
    fourierLp (T := 1) ∞ (-1) * fourierLp (T := 1) ∞ 1 = 1 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_mul (fourierLp (T := 1) ∞ (-1)) (fourierLp (T := 1) ∞ 1),
    coeFn_fourierLp (T := 1) ∞ (-1), coeFn_fourierLp (T := 1) ∞ 1,
    Lp.coeFn_one (E := ℂ) (μ := haarT)] with t hmul hm1 h1 ho
  rw [hmul, Pi.mul_apply, hm1, h1, ho, Pi.one_apply, ← fourier_add, neg_add_cancel, fourier_zero]

private lemma multiplicationOperator_fourierLp_neg_one_comp_one :
    Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1)) ∘L
        Lp.multiplicationOperator (fourierLp (T := 1) ∞ 1) =
      ContinuousLinearMap.id ℂ L2T := by
  have h1 : (1 : LinfT) = algebraMap ℂ LinfT 1 := (map_one _).symm
  rw [Lp.multiplicationOperator_comp_multiplicationOperator, fourierLp_neg_one_mul_one, h1,
    Lp.multiplicationOperator_algebraMap, one_smul]

private lemma multiplicationOperator_fourierLp_fourierBasis (m n : ℤ) :
    Lp.multiplicationOperator (fourierLp (T := 1) ∞ m) (fourierBasis (T := 1) n) =
      fourierBasis (T := 1) (m + n) := by
  rw [Lp.multiplicationOperator_apply, TauCeti.fourierLp_smul_fourierBasis]

private lemma starProjection_hardySubmodule_fourierBasis (n : ℤ) :
    TauCeti.hardySubmodule.starProjection (fourierBasis (T := 1) n) =
      if 0 ≤ n then fourierBasis (T := 1) n else 0 := by
  split_ifs with hn
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact Submodule.starProjection_eq_self_iff.mpr (TauCeti.fourierBasis_mem_hardySubmodule k)
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n - 1)
    have hnk : n = -(k : ℤ) - 1 := by omega
    rw [hnk, Submodule.starProjection_apply_eq_zero_iff]
    exact TauCeti.fourierBasis_mem_hardySubmodule_orthogonal k

private lemma starProjection_hardySubmodule_commutator_shift :
    TauCeti.hardySubmodule.starProjection ∘L
        Lp.multiplicationOperator (fourierLp (T := 1) ∞ 1) -
      Lp.multiplicationOperator (fourierLp (T := 1) ∞ 1) ∘L
        TauCeti.hardySubmodule.starProjection =
      InnerProductSpace.rankOne ℂ (fourierBasis (T := 1) 0) (fourierBasis (T := 1) (-1)) := by
  refine clm_eq_of_fourierBasis_eq fun n ↦ ?_
  rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    multiplicationOperator_fourierLp_fourierBasis 1 n, add_comm 1 n,
    starProjection_hardySubmodule_fourierBasis (n + 1),
    starProjection_hardySubmodule_fourierBasis n, InnerProductSpace.rankOne_apply,
    ← HilbertBasis.repr_apply_apply, HilbertBasis.repr_self, lp.coeFn_single, Pi.single_apply]
  rcases lt_trichotomy n (-1) with hlt | rfl | hgt
  · have hn1 : ¬ (0 ≤ n + 1) := by omega
    have hn0 : ¬ (0 ≤ n) := by omega
    have hne : (-1 : ℤ) ≠ n := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hn1 h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hn0 h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), map_zero, sub_self, zero_smul]
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega))),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), map_zero, sub_zero, one_smul]
    norm_num
  · have hn1 : 0 ≤ n + 1 := by omega
    have hn0 : 0 ≤ n := by omega
    have hne : (-1 : ℤ) ≠ n := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn1)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hn0)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)),
      zero_smul, multiplicationOperator_fourierLp_fourierBasis 1 n, add_comm 1 n, sub_self]

private lemma starProjection_ambientModelSpace_eq (u : LinfT) (hu : TauCeti.IsInnerMultiplier u) :
    (ambientModelSpace u).starProjection =
      TauCeti.hardySubmodule.starProjection -
        Lp.multiplicationOperator u ∘L TauCeti.hardySubmodule.starProjection ∘L
          Lp.multiplicationOperator (star u) := by
  refine ContinuousLinearMap.ext fun g ↦ ?_
  let y : TauCeti.HardySpace := TauCeti.hardySubmodule.orthogonalProjectionOnto g
  let k : HardyModelSpace.hardyModelSpace u :=
    (HardyModelSpace.hardyModelSpace u).orthogonalProjectionOnto y
  have hpu : (ambientModelSpace u).starProjection g = ((k : TauCeti.HardySpace) : L2T) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨k.1, k.2, rfl⟩ ?_
    rintro _ ⟨m, hm, rfl⟩
    rw [← inner_conj_symm, inner_sub_right]
    have h1 : ⟪TauCeti.hardySubmodule.subtype m, g⟫_ℂ = ⟪m, y⟫_ℂ :=
      (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left m g).symm
    have h2 : ⟪TauCeti.hardySubmodule.subtype m, ((k : TauCeti.HardySpace) : L2T)⟫_ℂ =
        ⟪m, y⟫_ℂ := by
      let m' : HardyModelSpace.hardyModelSpace u := ⟨m, hm⟩
      change ⟪m', k⟫_ℂ = ⟪m, y⟫_ℂ
      exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left m' y
    rw [h1, h2, sub_self, map_zero]
  have hk_coe : (k : TauCeti.HardySpace) =
      y - TauCeti.toeplitz u (TauCeti.toeplitz (star u) y) := by
    have h1 : (k : TauCeti.HardySpace) = (HardyModelSpace.hardyModelSpace u).starProjection y := rfl
    rwa [HardyModelSpace.starProjection_hardyModelSpace_of_isInnerMultiplier hu,
      sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at h1
  have hstaru_eq : ((TauCeti.toeplitz (star u) y : TauCeti.HardySpace) : L2T) =
      TauCeti.hardySubmodule.starProjection (Lp.multiplicationOperator (star u) g) := by
    rw [TauCeti.coe_toeplitz_apply, ← Lp.multiplicationOperator_apply]
    have hdiff : Lp.multiplicationOperator (star u) (g - (y : L2T)) ∈ TauCeti.hardySubmoduleᗮ := by
      rw [Submodule.mem_orthogonal]
      intro x hx
      have hadj : Lp.multiplicationOperator (E := ℂ) (star u) =
          ContinuousLinearMap.adjoint (Lp.multiplicationOperator (E := ℂ) u) :=
        (Lp.adjoint_multiplicationOperator u).symm
      change ⟪x, Lp.multiplicationOperator (star u) (g - (y : L2T))⟫_ℂ = 0
      rw [hadj, ContinuousLinearMap.adjoint_inner_right]
      have hux : Lp.multiplicationOperator u x ∈ TauCeti.hardySubmodule := by
        rw [← TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra
          hu.mem_hardyMultiplierAlgebra ⟨x, hx⟩]
        exact (TauCeti.toeplitz u ⟨x, hx⟩).2
      have hy_orth : g - (y : L2T) ∈ TauCeti.hardySubmoduleᗮ :=
        Submodule.sub_starProjection_mem_orthogonal g
      exact (Submodule.mem_orthogonal TauCeti.hardySubmodule _).mp hy_orth _ hux
    have hproj0 : TauCeti.hardySubmodule.starProjection
        (Lp.multiplicationOperator (star u) (g - (y : L2T))) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff TauCeti.hardySubmodule).mpr hdiff
    rw [map_sub, map_sub, sub_eq_zero] at hproj0
    exact hproj0.symm
  have htu : ((TauCeti.toeplitz u (TauCeti.toeplitz (star u) y) : TauCeti.HardySpace) : L2T) =
      Lp.multiplicationOperator u
        (TauCeti.hardySubmodule.starProjection (Lp.multiplicationOperator (star u) g)) := by
    rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hu.mem_hardyMultiplierAlgebra,
      hstaru_eq]
  rw [hpu]
  change ((k : TauCeti.HardySpace) : L2T) = _
  rw [hk_coe, Submodule.coe_sub, htu]
  simp only [sub_apply, ContinuousLinearMap.comp_apply]
  rfl

private lemma adjoint_hittIsometryCLM_fourierBasis {u : LinfT} {h : TauCeti.HardySpace}
    {M : Submodule ℂ TauCeti.HardySpace}
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M) (n : ℤ) :
    ((ContinuousLinearMap.adjoint (hittIsometryCLM hmul) (fourierBasis (T := 1) n) :
        TauCeti.HardySpace) : L2T) =
      (ambientModelSpace u).starProjection
        (Lp.multiplicationOperator (fourierLp (T := 1) ∞ n) (star (h : L2T))) := by
  let k := ContinuousLinearMap.adjoint (hittIsometryCLM hmul) (fourierBasis (T := 1) n)
  let g := Lp.multiplicationOperator (fourierLp (T := 1) ∞ n) (star (h : L2T))
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨k.1, k.2, rfl⟩ ?_
  rintro _ ⟨m, hm, rfl⟩
  rw [← inner_conj_symm, inner_sub_right]
  let m' : HardyModelSpace.hardyModelSpace u := ⟨m, hm⟩
  have hL : ⟪TauCeti.hardySubmodule.subtype m, ((k : TauCeti.HardySpace) : L2T)⟫_ℂ = ⟪m', k⟫_ℂ :=
    rfl
  rw [hL, ContinuousLinearMap.adjoint_inner_right, hittIsometryCLM_apply, L2.inner_def,
    L2.inner_def]
  have hint :
      (∫ t, ⟪((m : L2T) t), g t⟫_ℂ ∂haarT) =
        ∫ t, ⟪((hittIsometry hmul m' : L2T) t),
          ((fourierBasis (T := 1) n : L2T) t)⟫_ℂ ∂haarT := by
    refine integral_congr_ae ?_
    filter_upwards [hittIsometry_ae hmul m',
      Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ n) (star (h : L2T)),
      coeFn_fourierLp (T := 1) ∞ n, Lp.coeFn_star (h : L2T),
      coeFn_fourierLp (T := 1) 2 n] with t hVm hg hfn hsh hf2n
    rw [hVm, hg, hfn, hsh, coe_fourierBasis, hf2n]
    simp only [RCLike.inner_apply, RCLike.star_def, Pi.star_apply, smul_eq_mul, map_mul]
    ring
  change (starRingEnd ℂ) (∫ t, ⟪(m : L2T) t, g t⟫_ℂ ∂haarT -
    ∫ t, ⟪(hittIsometry hmul m' : L2T) t, (fourierBasis (T := 1) n : L2T) t⟫_ℂ ∂haarT) = 0
  rw [hint, sub_self, map_zero]

private lemma fourierLp_one_mul_fourierLp (n : ℤ) :
    fourierLp (T := 1) ∞ 1 * fourierLp (T := 1) ∞ n = fourierLp (T := 1) ∞ (n + 1) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_mul (fourierLp (T := 1) ∞ 1) (fourierLp (T := 1) ∞ n),
    coeFn_fourierLp (T := 1) ∞ 1, coeFn_fourierLp (T := 1) ∞ n,
    coeFn_fourierLp (T := 1) ∞ (n + 1)] with t hmul h1 hn hn1
  rw [hmul, Pi.mul_apply, h1, hn, hn1, ← fourier_add, add_comm 1 n]

private lemma inner_fourierBasis_neg_one_mul_star_h (h : TauCeti.HardySpace) (n : ℤ) :
    ⟪fourierBasis (T := 1) (-1),
        Lp.multiplicationOperator (fourierLp (T := 1) ∞ n) (star (h : L2T))⟫_ℂ =
      ⟪Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1)) (h : L2T),
        fourierBasis (T := 1) n⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourierLp (T := 1) 2 (-1),
    Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ n) (star (h : L2T)),
    coeFn_fourierLp (T := 1) ∞ n, Lp.coeFn_star (h : L2T),
    Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ (-1)) (h : L2T),
    coeFn_fourierLp (T := 1) ∞ (-1), coeFn_fourierLp (T := 1) 2 n]
    with t h2m1 hg_t hn_t hsh hlm1 hm1_t h2n
  rw [coe_fourierBasis, h2m1, hg_t, hn_t, hsh, hlm1, hm1_t, h2n]
  simp only [RCLike.inner_apply, RCLike.star_def, Pi.star_apply, smul_eq_mul, map_mul]
  ring

private lemma inner_mul_u_fourierBasis_neg_one_mul_star_h (u : LinfT) (h : TauCeti.HardySpace)
    (n : ℤ) :
    ⟪Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
          (Lp.multiplicationOperator u (fourierBasis (T := 1) 0)),
        Lp.multiplicationOperator (fourierLp (T := 1) ∞ n) (star (h : L2T))⟫_ℂ =
      ⟪Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
          (Lp.multiplicationOperator u (h : L2T)),
        fourierBasis (T := 1) n⟫_ℂ := by
  have haeL : (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
      (Lp.multiplicationOperator u (fourierBasis (T := 1) 0)) : L2T) =ᵐ[haarT]
      fun t ↦ fourier (T := 1) (-1) t * u t := by
    filter_upwards [Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ (-1))
        (Lp.multiplicationOperator u (fourierBasis (T := 1) 0)),
      Lp.multiplicationOperator_ae u (fourierBasis (T := 1) 0),
      coeFn_fourierLp (T := 1) ∞ (-1), coeFn_fourierLp (T := 1) 2 0]
      with t h1 h2 hm1 h20
    rw [h1, h2, coe_fourierBasis, h20, fourier_zero, hm1, smul_eq_mul, smul_eq_mul, mul_one]
  have haeR : (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
      (Lp.multiplicationOperator u (h : L2T)) : L2T) =ᵐ[haarT]
      fun t ↦ fourier (T := 1) (-1) t * (u t * (h : L2T) t) := by
    filter_upwards [Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ (-1))
        (Lp.multiplicationOperator u (h : L2T)),
      Lp.multiplicationOperator_ae u (h : L2T),
      coeFn_fourierLp (T := 1) ∞ (-1)] with t h1 h2 hm1
    rw [h1, h2, hm1, smul_eq_mul, smul_eq_mul]
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [haeL, haeR,
    Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ n) (star (h : L2T)),
    coeFn_fourierLp (T := 1) ∞ n, Lp.coeFn_star (h : L2T),
    coeFn_fourierLp (T := 1) 2 n] with t hL hR hg_t hn_t hsh h2n
  rw [hL, hR, hg_t, hn_t, hsh, coe_fourierBasis, h2n]
  simp only [RCLike.inner_apply, RCLike.star_def, Pi.star_apply, smul_eq_mul, map_mul]
  ring

/-! ### Section 5, Lemma 5.1: Commutators with $M_z$ and $M_{\bar z}$ -/

/-- Classical model-space commutator identity:
$[P_u, M_z] = 1 \otimes \bar z - u \otimes \bar z u$ on $L^2(\mathbb{T})$. -/
theorem classical_modelSpace_commutator_starProjection_shift (u : LinfT)
    (hu : TauCeti.IsInnerMultiplier u) :
    (ambientModelSpace u).starProjection ∘L Lp.multiplicationOperator (fourierLp (T := 1) ∞ 1) -
        Lp.multiplicationOperator (fourierLp (T := 1) ∞ 1) ∘L
          (ambientModelSpace u).starProjection =
      InnerProductSpace.rankOne ℂ (fourierBasis (T := 1) 0) (fourierBasis (T := 1) (-1)) -
        InnerProductSpace.rankOne ℂ
          (Lp.multiplicationOperator u (fourierBasis (T := 1) 0))
          (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
            (Lp.multiplicationOperator u (fourierBasis (T := 1) 0))) := by
  let Mz := Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1)
  let Pplus := TauCeti.hardySubmodule.starProjection
  have hcomm_u : Lp.multiplicationOperator u ∘L Mz = Mz ∘L Lp.multiplicationOperator u := by
    simpa only [ContinuousLinearMap.mul_def] using
      (Lp.commute_multiplicationOperator (E := ℂ) u (fourierLp (T := 1) ∞ 1)).eq
  have hcomm_star_u : Lp.multiplicationOperator (star u) ∘L Mz =
      Mz ∘L Lp.multiplicationOperator (star u) := by
    simpa only [ContinuousLinearMap.mul_def] using
      (Lp.commute_multiplicationOperator (E := ℂ) (star u) (fourierLp (T := 1) ∞ 1)).eq
  rw [starProjection_ambientModelSpace_eq u hu]
  have hsub :
      (Pplus - Lp.multiplicationOperator u ∘L Pplus ∘L Lp.multiplicationOperator (star u)) ∘L Mz -
        Mz ∘L
          (Pplus - Lp.multiplicationOperator u ∘L Pplus ∘L Lp.multiplicationOperator (star u)) =
      (Pplus ∘L Mz - Mz ∘L Pplus) -
        Lp.multiplicationOperator u ∘L (Pplus ∘L Mz - Mz ∘L Pplus) ∘L
          Lp.multiplicationOperator (star u) := by
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.comp_assoc]
    rw [hcomm_star_u, ← ContinuousLinearMap.comp_assoc Mz (Lp.multiplicationOperator u),
      ← hcomm_u]
    abel
  have hswap : Lp.multiplicationOperator u (fourierBasis (T := 1) (-1)) =
      Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
        (Lp.multiplicationOperator u (fourierBasis (T := 1) 0)) := by
    have h1 : fourierBasis (T := 1) (-1) =
        Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1)) (fourierBasis (T := 1) 0) := by
      rw [multiplicationOperator_fourierLp_fourierBasis (-1) 0, add_zero]
    rw [h1, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply]
    simpa only [ContinuousLinearMap.mul_def] using congrArg (fun T : L2T →L[ℂ] L2T ↦
      T (fourierBasis (T := 1) 0))
      (Lp.commute_multiplicationOperator (E := ℂ) u (fourierLp (T := 1) ∞ (-1))).eq
  rw [hsub, starProjection_hardySubmodule_commutator_shift]
  congr 1
  refine ContinuousLinearMap.ext fun g ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply, map_smul]
  rw [← Lp.adjoint_multiplicationOperator u, ContinuousLinearMap.adjoint_inner_right, hswap]

/-- **Lemma 5.1 (Part 1)** (`lem:commutators`, `main.tex:2065-2131`):
$[P_{\mathcal{M}}, M_z] = h \otimes \bar z h - h u \otimes \bar z h u$ on $L^2(\mathbb{T})$. -/
theorem commutator_starProjection_shift (u : LinfT) (hu : TauCeti.IsInnerMultiplier u)
    (h : TauCeti.HardySpace) (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M) :
    (ambientSubspace M).starProjection ∘L Lp.multiplicationOperator (fourierLp (T := 1) ∞ 1) -
        Lp.multiplicationOperator (fourierLp (T := 1) ∞ 1) ∘L (ambientSubspace M).starProjection =
      InnerProductSpace.rankOne ℂ (h : L2T)
          (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1)) (h : L2T)) -
        InnerProductSpace.rankOne ℂ (Lp.multiplicationOperator u (h : L2T))
          (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
            (Lp.multiplicationOperator u (h : L2T))) := by
  refine clm_eq_of_fourierBasis_eq fun n ↦ Lp.ext ?_
  let Mz := Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1)
  let V := hittIsometryCLM hmul
  let g := Lp.multiplicationOperator (fourierLp (T := 1) ∞ n) (star (h : L2T))
  have hg1 : Lp.multiplicationOperator (fourierLp (T := 1) ∞ (n + 1)) (star (h : L2T)) = Mz g := by
    rw [← ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_comp_multiplicationOperator,
      fourierLp_one_mul_fourierLp]
  have hk_n := adjoint_hittIsometryCLM_fourierBasis hmul n
  have hk_n1 := adjoint_hittIsometryCLM_fourierBasis hmul (n + 1)
  rw [hg1] at hk_n1
  have hPM_n_eq : (ambientSubspace M).starProjection (fourierBasis (T := 1) n) =
      hittIsometry hmul (ContinuousLinearMap.adjoint V (fourierBasis (T := 1) n)) :=
    (hittIsometryCLM_adjoint_apply hmul (fourierBasis (T := 1) n)).symm
  have hPM_n1_eq : (ambientSubspace M).starProjection (Mz (fourierBasis (T := 1) n)) =
      hittIsometry hmul (ContinuousLinearMap.adjoint V (fourierBasis (T := 1) (n + 1))) := by
    have hmz : Mz (fourierBasis (T := 1) n) = fourierBasis (T := 1) (n + 1) := by
      rw [multiplicationOperator_fourierLp_fourierBasis 1 n, add_comm 1 n]
    rw [hmz]
    exact (hittIsometryCLM_adjoint_apply hmul (fourierBasis (T := 1) (n + 1))).symm
  have hPM_n_ae : ((ambientSubspace M).starProjection (fourierBasis (T := 1) n) : L2T) =ᵐ[haarT]
      fun t ↦ (h : L2T) t * ((ambientModelSpace u).starProjection g) t := by
    rw [hPM_n_eq]
    filter_upwards [hittIsometry_ae hmul (ContinuousLinearMap.adjoint V (fourierBasis (T := 1) n))]
      with t ht
    rw [ht, hk_n]
  have hPM_n1_ae :
      ((ambientSubspace M).starProjection (Mz (fourierBasis (T := 1) n)) : L2T) =ᵐ[haarT]
        fun t ↦ (h : L2T) t * ((ambientModelSpace u).starProjection (Mz g)) t := by
    rw [hPM_n1_eq]
    filter_upwards [hittIsometry_ae hmul
        (ContinuousLinearMap.adjoint V (fourierBasis (T := 1) (n + 1)))] with t ht
    rw [ht, hk_n1]
  have hcomm_u := congrArg (fun T : L2T →L[ℂ] L2T ↦ T g)
    (classical_modelSpace_commutator_starProjection_shift u hu)
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.rankOne_apply] at hcomm_u
  rw [inner_fourierBasis_neg_one_mul_star_h,
    inner_mul_u_fourierBasis_neg_one_mul_star_h] at hcomm_u
  let c1 := ⟪Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1)) (h : L2T),
    fourierBasis (T := 1) n⟫_ℂ
  let c2 := ⟪Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
    (Lp.multiplicationOperator u (h : L2T)), fourierBasis (T := 1) n⟫_ℂ
  have hPu_ae :
      ((ambientModelSpace u).starProjection (Mz g) : L2T) -
          Mz ((ambientModelSpace u).starProjection g) =
        c1 • fourierBasis (T := 1) 0 -
          c2 • Lp.multiplicationOperator u (fourierBasis (T := 1) 0) := hcomm_u
  have hPu_fn : (fun t ↦ ((ambientModelSpace u).starProjection (Mz g) : L2T) t -
      (Mz ((ambientModelSpace u).starProjection g) : L2T) t) =ᵐ[haarT]
      fun t ↦ c1 - c2 * u t := by
    have hcoe := Lp.coeFn_sub ((ambientModelSpace u).starProjection (Mz g))
      (Mz ((ambientModelSpace u).starProjection g))
    rw [hPu_ae] at hcoe
    filter_upwards [hcoe,
      Lp.coeFn_sub (c1 • fourierBasis (T := 1) 0)
        (c2 • Lp.multiplicationOperator u (fourierBasis (T := 1) 0)),
      Lp.coeFn_smul c1 (fourierBasis (T := 1) 0),
      Lp.coeFn_smul c2 (Lp.multiplicationOperator u (fourierBasis (T := 1) 0)),
      coeFn_fourierLp (T := 1) 2 0,
      Lp.multiplicationOperator_ae u (fourierBasis (T := 1) 0)]
      with t hL hR hsm1 hsm2 h20 hu0
    have hval := hL.symm.trans hR
    rw [Pi.sub_apply, Pi.sub_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, hu0, coe_fourierBasis, h20, fourier_zero, smul_eq_mul, mul_one, mul_one] at hval
    exact hval
  have hLHS : (((ambientSubspace M).starProjection ∘L Mz -
      Mz ∘L (ambientSubspace M).starProjection) (fourierBasis (T := 1) n) : L2T) =ᵐ[haarT]
      fun t ↦ (h : L2T) t * (c1 - c2 * u t) := by
    filter_upwards [Lp.coeFn_sub
        ((ambientSubspace M).starProjection (Mz (fourierBasis (T := 1) n)))
        (Mz ((ambientSubspace M).starProjection (fourierBasis (T := 1) n))),
      hPM_n1_ae,
      Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ 1)
        ((ambientSubspace M).starProjection (fourierBasis (T := 1) n)),
      hPM_n_ae, coeFn_fourierLp (T := 1) ∞ 1,
      Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ 1)
        ((ambientModelSpace u).starProjection g),
      hPu_fn] with t hsubL h1 hMz1 h0 h1t hMzU hPu
    change ((ambientSubspace M).starProjection (Mz (fourierBasis (T := 1) n)) -
      Mz ((ambientSubspace M).starProjection (fourierBasis (T := 1) n)) : L2T) t = _
    rw [hsubL, Pi.sub_apply, h1, hMz1, smul_eq_mul, h0, h1t]
    have h2 : (Mz ((ambientModelSpace u).starProjection g) : L2T) t =
        fourier (T := 1) 1 t * ((ambientModelSpace u).starProjection g : L2T) t := by
      rw [hMzU, smul_eq_mul, h1t]
    rw [← hPu, h2]
    ring
  have hRHS : ((InnerProductSpace.rankOne ℂ (h : L2T)
        (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1)) (h : L2T)) -
      InnerProductSpace.rankOne ℂ (Lp.multiplicationOperator u (h : L2T))
        (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
          (Lp.multiplicationOperator u (h : L2T)))) (fourierBasis (T := 1) n) : L2T) =ᵐ[haarT]
      fun t ↦ (h : L2T) t * (c1 - c2 * u t) := by
    filter_upwards [Lp.coeFn_sub (c1 • (h : L2T)) (c2 • Lp.multiplicationOperator u (h : L2T)),
      Lp.coeFn_smul c1 (h : L2T),
      Lp.coeFn_smul c2 (Lp.multiplicationOperator u (h : L2T)),
      Lp.multiplicationOperator_ae u (h : L2T)] with t hsub hsm1 hsm2 huh
    change (c1 • (h : L2T) - c2 • Lp.multiplicationOperator u (h : L2T)) t = _
    rw [hsub, Pi.sub_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, huh, smul_eq_mul]
    ring
  exact hLHS.trans hRHS.symm

/-- **Lemma 5.1 (Part 2)** (`lem:commutators`, `main.tex:2065-2131`):
$[M_{\bar z}, P_{\mathcal{M}}] = \bar z h \otimes h - \bar z h u \otimes h u$ on
$L^2(\mathbb{T})$. -/
theorem commutator_shift_starProjection (u : LinfT) (hu : TauCeti.IsInnerMultiplier u)
    (h : TauCeti.HardySpace) (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M) :
    Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1)) ∘L (ambientSubspace M).starProjection -
        (ambientSubspace M).starProjection ∘L
          Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1)) =
      InnerProductSpace.rankOne ℂ
          (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1)) (h : L2T)) (h : L2T) -
        InnerProductSpace.rankOne ℂ
          (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
            (Lp.multiplicationOperator u (h : L2T)))
          (Lp.multiplicationOperator u (h : L2T)) := by
  have hadj := congrArg ContinuousLinearMap.adjoint
    (commutator_starProjection_shift u hu h M hmul)
  have hP : ContinuousLinearMap.adjoint (ambientSubspace M).starProjection =
      (ambientSubspace M).starProjection :=
    (isSelfAdjoint_starProjection (ambientSubspace M)).adjoint_eq
  simpa only [map_sub, ContinuousLinearMap.adjoint_comp, hP,
    Lp.adjoint_multiplicationOperator, TauCeti.star_fourierLp,
    InnerProductSpace.adjoint_rankOne] using hadj

/-- **Lemma 5.1 (Rank bound 1)**: $[P_{\mathcal{M}}, M_z]$ has finite rank at most $2$. -/
theorem finrank_range_commutator_starProjection_shift_le_two (u : LinfT)
    (hu : TauCeti.IsInnerMultiplier u) (h : TauCeti.HardySpace)
    (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M) :
    FiniteDimensional ℂ (LinearMap.range
        (((ambientSubspace M).starProjection ∘L
          Lp.multiplicationOperator (fourierLp (T := 1) ∞ 1) -
        Lp.multiplicationOperator (fourierLp (T := 1) ∞ 1) ∘L
          (ambientSubspace M).starProjection).toLinearMap)) ∧
      Module.finrank ℂ (LinearMap.range
        (((ambientSubspace M).starProjection ∘L
          Lp.multiplicationOperator (fourierLp (T := 1) ∞ 1) -
        Lp.multiplicationOperator (fourierLp (T := 1) ∞ 1) ∘L
          (ambientSubspace M).starProjection).toLinearMap)) ≤ 2 := by
  rw [commutator_starProjection_shift u hu h M hmul]
  let v : Fin 2 → L2T := ![(h : L2T), Lp.multiplicationOperator u (h : L2T)]
  refine finiteDimensional_and_finrank_range_le _ v fun f ↦ ?_
  rw [sub_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, sub_eq_add_neg, ← neg_smul]
  refine Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- **Lemma 5.1 (Rank bound 2)**: $[M_{\bar z}, P_{\mathcal{M}}]$ has finite rank at most $2$. -/
theorem finrank_range_commutator_shift_starProjection_le_two (u : LinfT)
    (hu : TauCeti.IsInnerMultiplier u) (h : TauCeti.HardySpace)
    (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M) :
    FiniteDimensional ℂ (LinearMap.range
        ((Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1)) ∘L
          (ambientSubspace M).starProjection -
        (ambientSubspace M).starProjection ∘L
          Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))).toLinearMap)) ∧
      Module.finrank ℂ (LinearMap.range
        ((Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1)) ∘L
          (ambientSubspace M).starProjection -
        (ambientSubspace M).starProjection ∘L
          Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))).toLinearMap)) ≤ 2 := by
  rw [commutator_shift_starProjection u hu h M hmul]
  let v : Fin 2 → L2T :=
    ![Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1)) (h : L2T),
      Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
        (Lp.multiplicationOperator u (h : L2T))]
  refine finiteDimensional_and_finrank_range_le _ v fun f ↦ ?_
  rw [sub_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, sub_eq_add_neg, ← neg_smul]
  refine Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-! ### Section 5, Theorem 5.2: Shift defect identity for $D_\varphi^{\mathcal{M}}$ -/

/-- First rank-at-most-two defect term $\Delta_1$ in Theorem 5.2 (`thm:shift_defect`). -/
noncomputable def shiftDefectDelta1 (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (u : LinfT) (h : TauCeti.HardySpace) (φ : LinfT) :
    ↥(ambientSubspace M)ᗮ →L[ℂ] ↥(ambientSubspace M)ᗮ :=
  - InnerProductSpace.rankOne ℂ
      ((ambientSubspace M)ᗮ.orthogonalProjectionOnto
        (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1)) (h : L2T)))
      ((ambientSubspace M)ᗮ.orthogonalProjectionOnto
        (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
          (Lp.multiplicationOperator (star φ) (h : L2T)))) +
    InnerProductSpace.rankOne ℂ
      ((ambientSubspace M)ᗮ.orthogonalProjectionOnto
        (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
          (Lp.multiplicationOperator u (h : L2T))))
      ((ambientSubspace M)ᗮ.orthogonalProjectionOnto
        (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
          (Lp.multiplicationOperator (star φ)
            (Lp.multiplicationOperator u (h : L2T)))))

/-- Definitional formula for `shiftDefectDelta1`. -/
theorem shiftDefectDelta1_def (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (u : LinfT) (h : TauCeti.HardySpace) (φ : LinfT) :
    shiftDefectDelta1 M u h φ =
      - InnerProductSpace.rankOne ℂ
          ((ambientSubspace M)ᗮ.orthogonalProjectionOnto
            (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1)) (h : L2T)))
          ((ambientSubspace M)ᗮ.orthogonalProjectionOnto
            (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
              (Lp.multiplicationOperator (star φ) (h : L2T)))) +
        InnerProductSpace.rankOne ℂ
          ((ambientSubspace M)ᗮ.orthogonalProjectionOnto
            (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
              (Lp.multiplicationOperator u (h : L2T))))
          ((ambientSubspace M)ᗮ.orthogonalProjectionOnto
            (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
              (Lp.multiplicationOperator (star φ)
                (Lp.multiplicationOperator u (h : L2T))))) := by
  rfl

/-- Pointwise application formula for `shiftDefectDelta1`. -/
@[simp]
theorem shiftDefectDelta1_apply (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (u : LinfT) (h : TauCeti.HardySpace) (φ : LinfT) (f : ↥(ambientSubspace M)ᗮ) :
    shiftDefectDelta1 M u h φ f =
      -(⟪Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
            (Lp.multiplicationOperator (star φ) (h : L2T)), (f : L2T)⟫_ℂ •
          (ambientSubspace M)ᗮ.orthogonalProjectionOnto
            (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1)) (h : L2T))) +
        ⟪Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
            (Lp.multiplicationOperator (star φ)
              (Lp.multiplicationOperator u (h : L2T))), (f : L2T)⟫_ℂ •
          (ambientSubspace M)ᗮ.orthogonalProjectionOnto
            (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
              (Lp.multiplicationOperator u (h : L2T))) := by
  rw [shiftDefectDelta1_def]
  simp only [add_apply, neg_apply, InnerProductSpace.rankOne_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]

/-- Second rank-at-most-two defect term $\Delta_2$ in Theorem 5.2 (`thm:shift_defect`). -/
noncomputable def shiftDefectDelta2 (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (u : LinfT) (h : TauCeti.HardySpace) (φ : LinfT) :
    ↥(ambientSubspace M)ᗮ →L[ℂ] ↥(ambientSubspace M)ᗮ :=
  - InnerProductSpace.rankOne ℂ
      (ContinuousLinearMap.adjoint (generalizedDualShift M)
        ((ambientSubspace M)ᗮ.orthogonalProjectionOnto
          (Lp.multiplicationOperator φ (h : L2T))))
      ((ambientSubspace M)ᗮ.orthogonalProjectionOnto
        (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1)) (h : L2T))) +
    InnerProductSpace.rankOne ℂ
      (ContinuousLinearMap.adjoint (generalizedDualShift M)
        ((ambientSubspace M)ᗮ.orthogonalProjectionOnto
          (Lp.multiplicationOperator φ (Lp.multiplicationOperator u (h : L2T)))))
      ((ambientSubspace M)ᗮ.orthogonalProjectionOnto
        (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
          (Lp.multiplicationOperator u (h : L2T))))

/-- Definitional formula for `shiftDefectDelta2`. -/
theorem shiftDefectDelta2_def (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (u : LinfT) (h : TauCeti.HardySpace) (φ : LinfT) :
    shiftDefectDelta2 M u h φ =
      - InnerProductSpace.rankOne ℂ
          (ContinuousLinearMap.adjoint (generalizedDualShift M)
            ((ambientSubspace M)ᗮ.orthogonalProjectionOnto
              (Lp.multiplicationOperator φ (h : L2T))))
          ((ambientSubspace M)ᗮ.orthogonalProjectionOnto
            (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1)) (h : L2T))) +
        InnerProductSpace.rankOne ℂ
          (ContinuousLinearMap.adjoint (generalizedDualShift M)
            ((ambientSubspace M)ᗮ.orthogonalProjectionOnto
              (Lp.multiplicationOperator φ (Lp.multiplicationOperator u (h : L2T)))))
          ((ambientSubspace M)ᗮ.orthogonalProjectionOnto
            (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
              (Lp.multiplicationOperator u (h : L2T)))) := by
  rfl

/-- Pointwise application formula for `shiftDefectDelta2`. -/
@[simp]
theorem shiftDefectDelta2_apply (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (u : LinfT) (h : TauCeti.HardySpace) (φ : LinfT) (f : ↥(ambientSubspace M)ᗮ) :
    shiftDefectDelta2 M u h φ f =
      -(⟪Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1)) (h : L2T), (f : L2T)⟫_ℂ •
          (ambientSubspace M)ᗮ.orthogonalProjectionOnto
            (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
              (((ambientSubspace M)ᗮ.orthogonalProjectionOnto
                (Lp.multiplicationOperator φ (h : L2T)) : ↥(ambientSubspace M)ᗮ) : L2T))) +
        ⟪Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
            (Lp.multiplicationOperator u (h : L2T)), (f : L2T)⟫_ℂ •
          (ambientSubspace M)ᗮ.orthogonalProjectionOnto
            (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
              (((ambientSubspace M)ᗮ.orthogonalProjectionOnto
                (Lp.multiplicationOperator φ
                  (Lp.multiplicationOperator u (h : L2T))) : ↥(ambientSubspace M)ᗮ) : L2T)) := by
  rw [shiftDefectDelta2_def]
  simp only [add_apply, neg_apply, InnerProductSpace.rankOne_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    adjoint_generalizedDualShift, weightedDTTO_apply]

/-- Pointwise application formula for `shiftDefectDelta2` expressed with
$S_{\mathcal{M}^\perp}^*$. -/
theorem shiftDefectDelta2_apply_adjoint (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (u : LinfT) (h : TauCeti.HardySpace) (φ : LinfT) (f : ↥(ambientSubspace M)ᗮ) :
    shiftDefectDelta2 M u h φ f =
      -(⟪Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1)) (h : L2T), (f : L2T)⟫_ℂ •
          ContinuousLinearMap.adjoint (generalizedDualShift M)
            ((ambientSubspace M)ᗮ.orthogonalProjectionOnto
              (Lp.multiplicationOperator φ (h : L2T)))) +
        ⟪Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
            (Lp.multiplicationOperator u (h : L2T)), (f : L2T)⟫_ℂ •
          ContinuousLinearMap.adjoint (generalizedDualShift M)
            ((ambientSubspace M)ᗮ.orthogonalProjectionOnto
              (Lp.multiplicationOperator φ (Lp.multiplicationOperator u (h : L2T)))) := by
  rw [shiftDefectDelta2_def]
  simp only [add_apply, neg_apply, InnerProductSpace.rankOne_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]

/-! ### Section 5, Proposition 5.3: Action of the generalized dual shift -/

/-- **Proposition 5.3** (`prop:dual_shift_action`, `main.tex:2304-2358`):
explicit formula for $D_z^{\mathcal{M}} f$ on $f \in \mathcal{M}^\perp$. -/
theorem generalizedDualShift_action (u : LinfT) (hu : TauCeti.IsInnerMultiplier u)
    (h : TauCeti.HardySpace) (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M)
    (f : ↥(ambientSubspace M)ᗮ) :
    (generalizedDualShift M f : L2T) =
      Lp.multiplicationOperator (fourierLp (T := 1) ∞ 1) (f : L2T) -
        ⟪Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1)) (h : L2T), (f : L2T)⟫_ℂ •
          (h : L2T) +
        ⟪Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
            (Lp.multiplicationOperator u (h : L2T)), (f : L2T)⟫_ℂ •
          Lp.multiplicationOperator u (h : L2T) := by
  have hPM_f : (ambientSubspace M).starProjection (f : L2T) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff (ambientSubspace M)).mpr f.2
  have hcomm := congrArg (fun T : L2T →L[ℂ] L2T ↦ T (f : L2T))
    (commutator_starProjection_shift u hu h M hmul)
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.rankOne_apply, hPM_f, map_zero, sub_zero] at hcomm
  rw [generalizedDualShift_def, coe_weightedDTTO_apply, Submodule.starProjection_orthogonal',
    sub_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, hcomm]
  abel

/-- Operator form of **Proposition 5.3** (`main.tex:2359-2367`):
$S_{\mathcal{M}^\perp} - M_z|_{\mathcal{M}^\perp} = - h \otimes P_{\mathcal{M}^\perp}(\bar z h) +
h u \otimes P_{\mathcal{M}^\perp}(\bar z h u)$ as bounded operators $\mathcal{M}^\perp \to
L^2(\mathbb{T})$. -/
theorem generalizedDualShift_sub_shift_eq (u : LinfT) (hu : TauCeti.IsInnerMultiplier u)
    (h : TauCeti.HardySpace) (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M) :
    (ambientSubspace M)ᗮ.subtypeL ∘L generalizedDualShift M -
        Lp.multiplicationOperator (fourierLp (T := 1) ∞ 1) ∘L (ambientSubspace M)ᗮ.subtypeL =
      - InnerProductSpace.rankOne ℂ (h : L2T)
          ((ambientSubspace M)ᗮ.orthogonalProjectionOnto
            (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1)) (h : L2T))) +
        InnerProductSpace.rankOne ℂ (Lp.multiplicationOperator u (h : L2T))
          ((ambientSubspace M)ᗮ.orthogonalProjectionOnto
            (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
              (Lp.multiplicationOperator u (h : L2T)))) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [sub_apply, add_apply, neg_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, InnerProductSpace.rankOne_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  rw [generalizedDualShift_action u hu h M hmul f]
  abel

/-- **Proposition 5.3 (Rank bound)** (`main.tex:2368-2372`):
$S_{\mathcal{M}^\perp} - M_z|_{\mathcal{M}^\perp}$ has finite rank at most $2$. -/
theorem finrank_range_generalizedDualShift_sub_shift_le_two (u : LinfT)
    (hu : TauCeti.IsInnerMultiplier u) (h : TauCeti.HardySpace)
    (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M) :
    FiniteDimensional ℂ (LinearMap.range
        (((ambientSubspace M)ᗮ.subtypeL ∘L generalizedDualShift M -
          Lp.multiplicationOperator (fourierLp (T := 1) ∞ 1) ∘L
            (ambientSubspace M)ᗮ.subtypeL).toLinearMap)) ∧
      Module.finrank ℂ (LinearMap.range
        (((ambientSubspace M)ᗮ.subtypeL ∘L generalizedDualShift M -
          Lp.multiplicationOperator (fourierLp (T := 1) ∞ 1) ∘L
            (ambientSubspace M)ᗮ.subtypeL).toLinearMap)) ≤ 2 := by
  rw [generalizedDualShift_sub_shift_eq u hu h M hmul]
  let v : Fin 2 → L2T := ![(h : L2T), Lp.multiplicationOperator u (h : L2T)]
  refine finiteDimensional_and_finrank_range_le _ v fun f ↦ ?_
  rw [add_apply, neg_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, ← neg_smul]
  refine Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- **Theorem 5.2** (`thm:shift_defect`, `main.tex:2148-2281`):
$S_{\mathcal{M}^\perp}^* D_\varphi^{\mathcal{M}} S_{\mathcal{M}^\perp} -
D_\varphi^{\mathcal{M}} = \Delta_1 + \Delta_2$. -/
theorem shift_defect_eq (u : LinfT) (hu : TauCeti.IsInnerMultiplier u)
    (h : TauCeti.HardySpace) (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M) (φ : LinfT) :
    ContinuousLinearMap.adjoint (generalizedDualShift M) ∘L weightedDTTO M φ ∘L
        generalizedDualShift M - weightedDTTO M φ =
      shiftDefectDelta1 M u h φ + shiftDefectDelta2 M u h φ := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  let Mz := Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1)
  let Mzbar := Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1))
  let Pperp := (ambientSubspace M)ᗮ.orthogonalProjectionOnto
  let Sstar := ContinuousLinearMap.adjoint (generalizedDualShift M)
  have hf_action : (generalizedDualShift M f : L2T) =
      Mz (f : L2T) - ⟪Mzbar (h : L2T), (f : L2T)⟫_ℂ • (h : L2T) +
        ⟪Mzbar (Lp.multiplicationOperator u (h : L2T)), (f : L2T)⟫_ℂ •
          Lp.multiplicationOperator u (h : L2T) :=
    generalizedDualShift_action u hu h M hmul f
  have hSstar_main : Sstar (Pperp (Lp.multiplicationOperator φ (Mz (f : L2T)))) =
      weightedDTTO M φ f + shiftDefectDelta1 M u h φ f := by
    apply Subtype.ext
    dsimp only [Sstar]
    rw [Submodule.coe_add, adjoint_generalizedDualShift, coe_weightedDTTO_apply,
      coe_weightedDTTO_apply, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_orthogonal_val (Lp.multiplicationOperator φ (Mz (f : L2T))),
      map_sub, map_sub]
    have hkill : (ambientSubspace M)ᗮ.starProjection
        ((ambientSubspace M).starProjection
          (Mzbar (Lp.multiplicationOperator φ (Mz (f : L2T))))) = 0 :=
      Submodule.starProjection_orthogonal_apply_eq_zero (Submodule.starProjection_apply_mem _ _)
    have hcancel : Mzbar (Lp.multiplicationOperator φ (Mz (f : L2T))) =
        Lp.multiplicationOperator φ (f : L2T) := by
      have hcomm : Lp.multiplicationOperator (E := ℂ) φ (Mz (f : L2T)) =
          Mz (Lp.multiplicationOperator φ (f : L2T)) := by
        have hEq : Lp.multiplicationOperator (E := ℂ) φ ∘L Mz =
            Mz ∘L Lp.multiplicationOperator φ := by
          simpa only [ContinuousLinearMap.mul_def] using
            (Lp.commute_multiplicationOperator (E := ℂ) φ (fourierLp (T := 1) ∞ 1)).eq
        exact congrArg (fun T : L2T →L[ℂ] L2T ↦ T (f : L2T)) hEq
      dsimp only [Mz, Mzbar] at hcomm ⊢
      rw [hcomm, ← ContinuousLinearMap.comp_apply,
        multiplicationOperator_fourierLp_neg_one_comp_one, ContinuousLinearMap.id_apply]
    have hcomm_bar := congrArg (fun T : L2T →L[ℂ] L2T ↦
        T (Lp.multiplicationOperator φ (Mz (f : L2T))))
      (commutator_shift_starProjection u hu h M hmul)
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      InnerProductSpace.rankOne_apply] at hcomm_bar
    have hPM_shift : Mzbar ((ambientSubspace M).starProjection
          (Lp.multiplicationOperator φ (Mz (f : L2T)))) =
        (ambientSubspace M).starProjection
            (Mzbar (Lp.multiplicationOperator φ (Mz (f : L2T)))) +
          (⟪(h : L2T), Lp.multiplicationOperator φ (Mz (f : L2T))⟫_ℂ • Mzbar (h : L2T) -
            ⟪Lp.multiplicationOperator u (h : L2T),
                Lp.multiplicationOperator φ (Mz (f : L2T))⟫_ℂ •
              Mzbar (Lp.multiplicationOperator u (h : L2T))) := by
      dsimp only [Mzbar]
      exact (eq_add_of_sub_eq hcomm_bar).trans (add_comm _ _)
    have hMz_adj : ContinuousLinearMap.adjoint Mz = Mzbar := by
      dsimp only [Mz, Mzbar]
      rw [Lp.adjoint_multiplicationOperator, TauCeti.star_fourierLp]
    have hadj1 : ⟪(h : L2T), Lp.multiplicationOperator φ (Mz (f : L2T))⟫_ℂ =
        ⟪Mzbar (Lp.multiplicationOperator (star φ) (h : L2T)), (f : L2T)⟫_ℂ := by
      symm
      rw [← hMz_adj, ContinuousLinearMap.adjoint_inner_left,
        ← Lp.adjoint_multiplicationOperator φ, ContinuousLinearMap.adjoint_inner_left]
    have hadj2 : ⟪Lp.multiplicationOperator u (h : L2T),
          Lp.multiplicationOperator φ (Mz (f : L2T))⟫_ℂ =
        ⟪Mzbar (Lp.multiplicationOperator (star φ) (Lp.multiplicationOperator u (h : L2T))),
          (f : L2T)⟫_ℂ := by
      symm
      rw [← hMz_adj, ContinuousLinearMap.adjoint_inner_left,
        ← Lp.adjoint_multiplicationOperator φ, ContinuousLinearMap.adjoint_inner_left]
    rw [hPM_shift, map_add, hkill, zero_add, hcancel, hadj1, hadj2, map_sub, map_smul, map_smul,
      shiftDefectDelta1_apply]
    simp only [Mzbar, Submodule.coe_add, Submodule.coe_neg, Submodule.coe_smul,
      Submodule.coe_orthogonalProjectionOnto_apply]
    abel
  rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    weightedDTTO_apply, hf_action, map_add, map_sub, map_smul, map_smul, map_add, map_sub,
    map_smul, map_smul, map_add, map_sub, map_smul, map_smul, hSstar_main, add_apply,
    shiftDefectDelta2_apply_adjoint]
  abel

/-- **Theorem 5.2 (Rank bound)** (`thm:shift_defect`, `main.tex:2175-2180`):
$S_{\mathcal{M}^\perp}^* D_\varphi^{\mathcal{M}} S_{\mathcal{M}^\perp} -
D_\varphi^{\mathcal{M}}$ has finite rank at most $4$. -/
theorem finrank_range_shift_defect_le_four (u : LinfT) (hu : TauCeti.IsInnerMultiplier u)
    (h : TauCeti.HardySpace) (M : Submodule ℂ TauCeti.HardySpace) [CompleteSpace M]
    (hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M) (φ : LinfT) :
    FiniteDimensional ℂ (LinearMap.range
        ((ContinuousLinearMap.adjoint (generalizedDualShift M) ∘L weightedDTTO M φ ∘L
          generalizedDualShift M - weightedDTTO M φ).toLinearMap)) ∧
      Module.finrank ℂ (LinearMap.range
        ((ContinuousLinearMap.adjoint (generalizedDualShift M) ∘L weightedDTTO M φ ∘L
          generalizedDualShift M - weightedDTTO M φ).toLinearMap)) ≤ 4 := by
  rw [shift_defect_eq u hu h M hmul φ]
  let Pperp := (ambientSubspace M)ᗮ.orthogonalProjectionOnto
  let Sstar := ContinuousLinearMap.adjoint (generalizedDualShift M)
  let v : Fin 4 → ↥(ambientSubspace M)ᗮ :=
    ![Pperp (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1)) (h : L2T)),
      Pperp (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
        (Lp.multiplicationOperator u (h : L2T))),
      Sstar (Pperp (Lp.multiplicationOperator φ (h : L2T))),
      Sstar (Pperp (Lp.multiplicationOperator φ (Lp.multiplicationOperator u (h : L2T))))]
  refine finiteDimensional_and_finrank_range_le _ v fun f ↦ ?_
  rw [add_apply, shiftDefectDelta1_apply, shiftDefectDelta2_apply_adjoint]
  refine Submodule.add_mem _
    (Submodule.add_mem _
      (Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
    (Submodule.add_mem _
      (Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩)))

/-- **Remark (lines 2373–2399)**: when $h \equiv 1$ and $u(0) = 0$, the second correction term
vanishes because $\bar z u \in \mathcal{K}_u$, recovering the classical rank-one formula
$D_z^u f = z f - \langle f, \bar z \rangle 1$ for $f \in \mathcal{K}_u^\perp$. -/
theorem classicalDualShift_action_of_eval_zero (u : LinfT) (hu : TauCeti.IsInnerMultiplier u)
    (hu0 : (TauCeti.toeplitz u (TauCeti.hardyBasis 0)).diskFunction 0 = 0)
    (f : ↥(ambientModelSpace u)ᗮ) :
    (classicalDTTO u (fourierLp (T := 1) ∞ 1) f : L2T) =
      Lp.multiplicationOperator (fourierLp (T := 1) ∞ 1) (f : L2T) -
        ⟪fourierBasis (T := 1) (-1), (f : L2T)⟫_ℂ • fourierBasis (T := 1) 0 := by
  let K := HardyModelSpace.hardyModelSpace u
  have hmul : IsIsometricMultiplier (TauCeti.hardyBasis 0) K K := by
    rw [isIsometricMultiplier_iff]
    refine ⟨fun k hk ↦ ⟨k, hk, ?_, rfl⟩, fun g hg ↦ ⟨g, hg, ?_⟩⟩ <;>
    · filter_upwards [coeFn_fourierLp (T := 1) 2 0] with t h0
      rw [TauCeti.coe_hardyBasis, coe_fourierBasis, Nat.cast_zero, h0, fourier_zero, one_mul]
  let f' : ↥(ambientSubspace K)ᗮ := ⟨(f : L2T), f.2⟩
  have hact := generalizedDualShift_action u hu (TauCeti.hardyBasis 0) K hmul f'
  have hcls : (classicalDTTO u (fourierLp (T := 1) ∞ 1) f : L2T) =
      (generalizedDualShift K f' : L2T) := by
    rw [classicalDTTO_apply, generalizedDualShift_def, weightedDTTO_apply]
    rfl
  let tu0 := TauCeti.toeplitz u (TauCeti.hardyBasis 0)
  let w := ContinuousLinearMap.adjoint TauCeti.hardyShift tu0
  have hw_mem : w ∈ K := by
    rw [HardyModelSpace.mem_hardyModelSpace_iff]
    intro g
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hcomm : TauCeti.hardyShift (TauCeti.toeplitz u g) =
        TauCeti.toeplitz u (TauCeti.hardyShift g) := by
      have hEq : TauCeti.toeplitz (fourierLp (T := 1) ∞ 1) * TauCeti.toeplitz u =
          TauCeti.toeplitz u * TauCeti.toeplitz (fourierLp (T := 1) ∞ 1) :=
        ((TauCeti.commute_toeplitz_fourierLp_one_iff u).mpr
          hu.mem_hardyMultiplierAlgebra).eq.symm
      rw [TauCeti.hardyShift_def]
      exact congrArg (fun T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace ↦ T g) hEq
    rw [hcomm]
    have hlin := (LinearIsometry.mk (TauCeti.toeplitz u).toLinearMap
      (TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier hu)).inner_map_map
      (TauCeti.hardyShift g) (TauCeti.hardyBasis 0)
    change ⟪TauCeti.toeplitz u (TauCeti.hardyShift g), tu0⟫_ℂ =
      ⟪TauCeti.hardyShift g, TauCeti.hardyBasis 0⟫_ℂ at hlin
    rw [hlin]
    rw [← inner_conj_symm, ← HilbertBasis.repr_apply_apply, TauCeti.hardyBasis_repr,
      TauCeti.coe_hardyShift_apply, TauCeti.fourierCoeff_fourierLp_smul, Nat.cast_zero, zero_sub,
      TauCeti.HardySpace.fourierCoeff_eq_zero g (by norm_num), map_zero]
  have htu0_repr : TauCeti.hardyBasis.repr tu0 0 = 0 := by
    have hev : tu0.diskFunction 0 = ⟪TauCeti.hardyBasis 0, tu0⟫_ℂ := by
      have hk0 : TauCeti.HardySpace.reproducingKernel ⟨0, Metric.mem_ball_self zero_lt_one⟩ =
          TauCeti.hardyBasis 0 := by
        apply TauCeti.hardyBasis.repr.injective
        ext n
        rw [TauCeti.HardySpace.hardyBasis_repr_reproducingKernel, map_zero, HilbertBasis.repr_self,
          lp.coeFn_single, Pi.single_apply]
        rcases n with _ | k <;> simp
      rw [← hk0, TauCeti.HardySpace.inner_reproducingKernel]
    rw [HilbertBasis.repr_apply_apply, ← hev, hu0]
  have hw_coe : (w : L2T) =
      Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
        (Lp.multiplicationOperator u ((TauCeti.hardyBasis 0 : TauCeti.HardySpace) : L2T)) := by
    have hshift : TauCeti.hardyShift w = tu0 := by
      rw [HardyModelSpace.hardyShift_adjoint_hardyShift, htu0_repr, zero_smul, sub_zero]
    have hcoe_shift : Lp.multiplicationOperator (fourierLp (T := 1) ∞ 1) (w : L2T) =
        Lp.multiplicationOperator u ((TauCeti.hardyBasis 0 : TauCeti.HardySpace) : L2T) := by
      rw [Lp.multiplicationOperator_apply, ← TauCeti.coe_hardyShift_apply w, hshift,
        ← TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hu.mem_hardyMultiplierAlgebra]
    calc (w : L2T)
        = (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1)) ∘L
            Lp.multiplicationOperator (fourierLp (T := 1) ∞ 1)) (w : L2T) := by
          rw [multiplicationOperator_fourierLp_neg_one_comp_one, ContinuousLinearMap.id_apply]
      _ = Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
            (Lp.multiplicationOperator u ((TauCeti.hardyBasis 0 : TauCeti.HardySpace) : L2T)) := by
          rw [ContinuousLinearMap.comp_apply, hcoe_shift]
  have horth : ⟪Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
        (Lp.multiplicationOperator u ((TauCeti.hardyBasis 0 : TauCeti.HardySpace) : L2T)),
      (f' : L2T)⟫_ℂ = 0 := by
    rw [← hw_coe]
    exact f.2 (w : L2T) ⟨w, hw_mem, rfl⟩
  have hm1 : Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
      ((TauCeti.hardyBasis 0 : TauCeti.HardySpace) : L2T) = fourierBasis (T := 1) (-1) := by
    rw [TauCeti.coe_hardyBasis, Nat.cast_zero,
      multiplicationOperator_fourierLp_fourierBasis (-1) 0, add_zero]
  rw [hcls, hact, horth, zero_smul, add_zero, hm1, TauCeti.coe_hardyBasis, Nat.cast_zero]

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness: $u(z) = z$ is a nonconstant inner function with
$u(0) = 0$, $\mathcal{M} = \mathrm{span}\{h\}$ for $h(z) = \frac{1 + z}{\sqrt{2}}$ is a nonzero
proper nearly $S^*$-invariant subspace with extremal function $h$ and isometric multiplier
$\mathcal{M} = h \mathcal{K}_u$, and $h$ is not inner. -/
theorem exists_nonInner_nearlyInvariant_witness :
    ∃ (u : LinfT) (h : TauCeti.HardySpace) (M : Submodule ℂ TauCeti.HardySpace),
      TauCeti.IsInnerMultiplier u ∧
        (¬ ∃ c : Circle, u = (c : ℂ) • 1) ∧
        (TauCeti.toeplitz u (TauCeti.hardyBasis 0)).diskFunction 0 = 0 ∧
        M ≠ ⊥ ∧
        M ≠ ⊤ ∧
        IsNearlyBackwardShiftInvariant M ∧
        IsExtremalFunction M h ∧
        IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M ∧
        ¬ (∃ hInf : LinfT, TauCeti.IsInnerMultiplier hInf ∧ (h : L2T) =ᵐ[haarT] hInf) := by
  let u : LinfT := fourierLp (T := 1) ∞ 1
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let h : TauCeti.HardySpace := c • (TauCeti.hardyBasis 0 + TauCeti.hardyBasis 1)
  let M : Submodule ℂ TauCeti.HardySpace := Submodule.span ℂ {h}
  have hu : TauCeti.IsInnerMultiplier u := by
    simpa [u] using TauCeti.isInnerMultiplier_fourierLp_natCast 1
  have hu_nonconst : ¬ ∃ c₀ : Circle, u = (c₀ : ℂ) • 1 := by
    rintro ⟨c₀, hc₀⟩
    have hbot : HardyModelSpace.hardyModelSpace u = ⊥ :=
      (HardyModelSpace.hardyModelSpace_eq_bot_iff_exists_circle_smul_one hu).mpr ⟨c₀, hc₀⟩
    have h0 : TauCeti.hardyBasis 0 ∈ HardyModelSpace.hardyModelSpace u :=
      HardyModelSpace.hardyBasis_zero_mem_hardyModelSpace_fourierLp_one
    rw [hbot, Submodule.mem_bot] at h0
    have hn := congrArg norm h0
    rw [TauCeti.hardyBasis.orthonormal.norm_eq_one, norm_zero] at hn
    exact one_ne_zero hn
  have hu0 : (TauCeti.toeplitz u (TauCeti.hardyBasis 0)).diskFunction 0 = 0 := by
    change (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1) (TauCeti.hardyBasis 0)).diskFunction 0 = 0
    rw [TauCeti.toeplitz_fourierLp_one_hardyBasis, TauCeti.HardySpace.diskFunction_hardyBasis]
    simp
  have hnorm_sum_sq : ‖TauCeti.hardyBasis 0 + TauCeti.hardyBasis 1‖ ^ 2 = 2 := by
    have horth : ⟪TauCeti.hardyBasis 0, TauCeti.hardyBasis 1⟫_ℂ = 0 :=
      TauCeti.hardyBasis.orthonormal.inner_eq_zero (by norm_num)
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq,
      TauCeti.hardyBasis.orthonormal.norm_eq_one, TauCeti.hardyBasis.orthonormal.norm_eq_one]
    norm_num
  have hnorm_sum : ‖TauCeti.hardyBasis 0 + TauCeti.hardyBasis 1‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sum_sq]
  have hc_pos : 0 < (Real.sqrt 2 : ℝ)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hnorm_h : ‖h‖ = 1 := by
    change ‖c • (TauCeti.hardyBasis 0 + TauCeti.hardyBasis 1)‖ = 1
    rw [norm_smul, hnorm_sum]
    dsimp only [c]
    rw [Complex.norm_of_nonneg hc_pos.le, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
  have hM_ne : M ≠ ⊥ := by
    intro hbot
    have hhM : h ∈ M := Submodule.subset_span (Set.mem_singleton h)
    rw [hbot, Submodule.mem_bot] at hhM
    have hn := congrArg norm hhM
    rw [hnorm_h, norm_zero] at hn
    exact one_ne_zero hn
  have hM_proper : M ≠ ⊤ := by
    intro htop
    have h2 : TauCeti.hardyBasis 2 ∈ M := htop ▸ Submodule.mem_top
    rw [Submodule.mem_span_singleton] at h2
    obtain ⟨α, hα⟩ := h2
    have hr := congrArg (fun x : TauCeti.HardySpace ↦ TauCeti.hardyBasis.repr x 2) hα
    simp only [h, map_smul, map_add, lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, HilbertBasis.repr_self, lp.coeFn_single, Pi.single_apply] at hr
    norm_num at hr
  have hh_eval0 : h.diskFunction 0 = c := by
    simp only [h, TauCeti.HardySpace.diskFunction_smul,
      TauCeti.HardySpace.diskFunction_add _ _ (by norm_num : ‖(0 : ℂ)‖ < 1),
      TauCeti.HardySpace.diskFunction_hardyBasis]
    simp
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    exact Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hzero_of_mem_eval0 : ∀ f ∈ M, f.diskFunction 0 = 0 → f = 0 := by
    intro f hfM hf0
    rw [Submodule.mem_span_singleton] at hfM
    obtain ⟨α, rfl⟩ := hfM
    rw [TauCeti.HardySpace.diskFunction_smul, hh_eval0, mul_eq_zero] at hf0
    rcases hf0 with rfl | hc0
    · simp
    · exact False.elim (hc_ne hc0)
  have hM_closed : IsClosed (M : Set TauCeti.HardySpace) := by
    have : FiniteDimensional ℂ M := FiniteDimensional.span_singleton ℂ h
    exact M.isClosed_of_finiteDimensional
  have hM_inv : IsNearlyBackwardShiftInvariant M := by
    rw [isNearlyBackwardShiftInvariant_iff]
    refine ⟨hM_closed, fun f hfM hf0 ↦ ?_⟩
    rw [hzero_of_mem_eval0 f hfM hf0, map_zero]
    exact M.zero_mem
  have hExt : IsExtremalFunction M h := by
    rw [isExtremalFunction_iff]
    refine ⟨Submodule.subset_span (Set.mem_singleton h), hnorm_h, ?_, ?_, ?_⟩
    · rw [hh_eval0]
      dsimp only [c]
      rw [Complex.ofReal_re]
      exact hc_pos
    · rw [hh_eval0]
      dsimp only [c]
      rw [Complex.ofReal_im]
    · intro f hfM hf0
      rw [hzero_of_mem_eval0 f hfM hf0, inner_zero_left]
  have hmul : IsIsometricMultiplier h (HardyModelSpace.hardyModelSpace u) M := by
    have hKu : HardyModelSpace.hardyModelSpace u = Submodule.span ℂ {TauCeti.hardyBasis 0} := by
      have h1 : u = fourierLp (T := 1) ∞ ((1 : ℕ) : ℤ) := rfl
      rw [h1, HardyModelSpace.hardyModelSpace_fourierLp_natCast 1]
      congr 1
      ext x
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, rfl⟩
        rw [Fin.eq_zero j]
        rfl
      · rintro rfl
        exact ⟨0, rfl⟩
    rw [isIsometricMultiplier_iff]
    constructor
    · intro k hk
      rw [hKu, Submodule.mem_span_singleton] at hk
      obtain ⟨α, rfl⟩ := hk
      refine ⟨α • h, Submodule.smul_mem M α (Submodule.subset_span (Set.mem_singleton h)), ?_, ?_⟩
      · filter_upwards [Lp.coeFn_smul α (h : L2T), Lp.coeFn_smul α
            ((TauCeti.hardyBasis 0 : TauCeti.HardySpace) : L2T),
          coeFn_fourierLp (T := 1) 2 0] with t hs1 hs2 h0
        change (α • (h : L2T)) t = (h : L2T) t * (α • (TauCeti.hardyBasis 0 : TauCeti.HardySpace) :
          L2T) t
        rw [hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          TauCeti.coe_hardyBasis 0, coe_fourierBasis, Nat.cast_zero, h0, fourier_zero,
          mul_one, mul_comm]
      · rw [norm_smul α h, norm_smul α (TauCeti.hardyBasis 0), hnorm_h,
          TauCeti.hardyBasis.orthonormal.norm_eq_one]
    · intro f hf
      rw [Submodule.mem_span_singleton] at hf
      obtain ⟨α, rfl⟩ := hf
      refine ⟨α • TauCeti.hardyBasis 0, ?_, ?_⟩
      · rw [hKu]
        exact Submodule.smul_mem _ α (Submodule.subset_span (Set.mem_singleton _))
      · filter_upwards [Lp.coeFn_smul α (h : L2T), Lp.coeFn_smul α
            ((TauCeti.hardyBasis 0 : TauCeti.HardySpace) : L2T),
          coeFn_fourierLp (T := 1) 2 0] with t hs1 hs2 h0
        change (α • (h : L2T)) t = (h : L2T) t * (α • (TauCeti.hardyBasis 0 : TauCeti.HardySpace) :
          L2T) t
        rw [hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          TauCeti.coe_hardyBasis 0, coe_fourierBasis, Nat.cast_zero, h0, fourier_zero,
          mul_one, mul_comm]
  have hnot_inner :
      ¬ (∃ hInf : LinfT, TauCeti.IsInnerMultiplier hInf ∧ (h : L2T) =ᵐ[haarT] hInf) := by
    rintro ⟨hInf, hhInf, hae⟩
    have hzero : ⟪(h : L2T), Lp.multiplicationOperator u (h : L2T)⟫_ℂ = 0 := by
      have heq1 : ⟪(h : L2T), Lp.multiplicationOperator u (h : L2T)⟫_ℂ =
          ⟪fourierBasis (T := 1) 0, fourierBasis (T := 1) 1⟫_ℂ := by
        rw [L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hae, hhInf.ae_norm_eq_one,
          Lp.multiplicationOperator_ae u (h : L2T), coeFn_fourierLp (T := 1) ∞ 1,
          coeFn_fourierLp (T := 1) 2 0, coeFn_fourierLp (T := 1) 2 1]
          with t ht hnorm1 hmult hu1 h20 h21
        have hmul1 : starRingEnd ℂ (hInf t) * hInf t = 1 := by
          rw [Complex.conj_mul', ← Complex.ofReal_pow, hnorm1, one_pow, Complex.ofReal_one]
        rw [ht, hmult, ht, hu1, coe_fourierBasis, h20, h21, fourier_zero]
        simp only [RCLike.inner_apply, smul_eq_mul, map_one, mul_one]
        calc fourier (T := 1) 1 t * hInf t * starRingEnd ℂ (hInf t)
            = (starRingEnd ℂ (hInf t) * hInf t) * fourier (T := 1) 1 t := by ring
          _ = fourier (T := 1) 1 t := by rw [hmul1, one_mul]
      rw [heq1, (fourierBasis (T := 1)).orthonormal.inner_eq_zero (by norm_num)]
    have hhalf : ⟪(h : L2T), Lp.multiplicationOperator u (h : L2T)⟫_ℂ = (1 / 2 : ℂ) := by
      have hshift : Lp.multiplicationOperator u (h : L2T) = (TauCeti.hardyShift h : L2T) := by
        rw [TauCeti.coe_hardyShift_apply h, ← Lp.multiplicationOperator_apply]
      rw [hshift]
      change ⟪h, TauCeti.hardyShift h⟫_ℂ = (1 / 2 : ℂ)
      have hsh : TauCeti.hardyShift h = c • (TauCeti.hardyBasis 1 + TauCeti.hardyBasis 2) := by
        simp only [h, map_smul, map_add, TauCeti.hardyShift_hardyBasis]
      rw [hsh]
      simp only [h, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right]
      have h01 : ⟪TauCeti.hardyBasis 0, TauCeti.hardyBasis 1⟫_ℂ = 0 :=
        TauCeti.hardyBasis.orthonormal.inner_eq_zero (by norm_num)
      have h02 : ⟪TauCeti.hardyBasis 0, TauCeti.hardyBasis 2⟫_ℂ = 0 :=
        TauCeti.hardyBasis.orthonormal.inner_eq_zero (by norm_num)
      have h11 : ⟪TauCeti.hardyBasis 1, TauCeti.hardyBasis 1⟫_ℂ = 1 := by simp
      have h12 : ⟪TauCeti.hardyBasis 1, TauCeti.hardyBasis 2⟫_ℂ = 0 :=
        TauCeti.hardyBasis.orthonormal.inner_eq_zero (by norm_num)
      rw [h01, h02, h11, h12]
      have hcc : starRingEnd ℂ c * c = (1 / 2 : ℂ) := by
        dsimp only [c]
        rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt (by norm_num)]
        push_cast
        norm_num
      calc c * (starRingEnd ℂ c * (0 + 1) + starRingEnd ℂ c * (0 + 0))
          = starRingEnd ℂ c * c := by ring
        _ = (1 / 2 : ℂ) := hcc
    rw [hzero] at hhalf
    norm_num at hhalf
  exact ⟨u, h, M, hu, hu_nonconst, hu0, hM_ne, hM_proper, hM_inv, hExt, hmul, hnot_inner⟩

end

end Papers.arxiv_2608_03334
