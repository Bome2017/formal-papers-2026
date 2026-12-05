module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Dózsa, Andrea Angino, Rolf Krause,
   Matthias Voigt, "Norm-optimal model order reduction in reproducing kernel Hilbert spaces",
   arXiv:2610.28224, https://arxiv.org/abs/2610.28224. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2610_28224.GmtOrthonormal
public import Papers.arxiv_2610_28224.GmtSystems
public import Papers.arxiv_2610_28224.GmtTransformCore
public import Papers.arxiv_2610_28224.ModelSpace

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Weak-to-Strong GMT Projection Error Bounds

Formalization of the projection error theorems (`thm:ProjErr`, `thm:weakProj`, `thm:ProjErrEco`)
from Section 5.3 of *Norm-optimal model order reduction in reproducing kernel Hilbert spaces*
(`arXiv:2610.28224`).

## Main declarations

- `gmtOrthoComp`, `gmtOrthoComp_coe`: orthogonal complement `(V_n^\lambda)^\perp` inside
  `V_{n+r}^\mu`.
- `projPerpEquiv`, `projBridgeOp`, `gmtTransformPerp`: restricted projection isomorphism
  `P_{V_n^\perp}|_{V_r} : V_r \simeq_L V_n^\perp`, bridge operator `\mathcal{Q}`, and restricted
  GMT isometry `\mathcal{F}_{V_n}^\perp` (`eq:opers`).
- `weakRom_eq_bridge_add`, `projErr_infDist_le`, `weakProj_attainment`, `projErrEco_le`:
  graph decomposition `eq:wr`, weak-to-strong distance bound (`thm:ProjErr`), best-approximation
  attainment (`thm:weakProj`), and economical direct-projection error bound (`thm:ProjErrEco`).
-/

@[expose] public section
noncomputable section

open Complex Filter InnerProductSpace Metric Set Submodule Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2610_28224

section ProjectionErrorBounds

/-- Orthogonal complement `(V_n^\lambda)^\perp = V_{n+r}^\mu \ominus V_n^\lambda` inside
`V_{n+r}^\mu` (`thm:ProjErr`). -/
def gmtOrthoComp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] {n r : ℕ} (lam : Fin n → ↥Ω) (lamtilde : Fin r → ↥Ω)
    (fb : ↥Ω) : ClosedSubmodule ℂ H :=
  ⟨(gmtSubspace H Ω (concatTuple lam lamtilde fb) (n + r) : Submodule ℂ H) ⊓
      (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H)ᗮ,
    (gmtSubspace H Ω (concatTuple lam lamtilde fb) (n + r)).isClosed.inter
      (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H).isClosed_orthogonal⟩

variable {Ω Ωhat : Set ℂ}
variable {H Hhat : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H ↥Ω ℂ]
variable [NormedAddCommGroup Hhat] [InnerProductSpace ℂ Hhat] [CompleteSpace Hhat]
variable [RKHS ℂ Hhat ↥Ωhat ℂ]

theorem gmtOrthoComp_coe {n r : ℕ} (lam : Fin n → ↥Ω) (lamtilde : Fin r → ↥Ω) (fb : ↥Ω) :
    (gmtOrthoComp H Ω lam lamtilde fb : Submodule ℂ H) =
      (gmtSubspace H Ω (concatTuple lam lamtilde fb) (n + r) : Submodule ℂ H) ⊓
        (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H)ᗮ := rfl

theorem gmtOrthoComp_eq_span {n r : ℕ} {lam : Fin n → ↥Ω} {lamtilde : Fin r → ↥Ω}
    {fb : ↥Ω} (hli_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec H Ω (concatTuple lam lamtilde fb) k)) :
    (gmtOrthoComp H Ω lam lamtilde fb : Submodule ℂ H) =
      Submodule.span ℂ (Set.range fun j : Fin r ↦
        gmtFun H Ω (concatTuple lam lamtilde fb) (n + j.1)) := by
  let μ := concatTuple lam lamtilde fb
  let Vn := (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H)
  have hVn_eq : Vn = (gmtSubspace H Ω μ n : Submodule ℂ H) :=
    congrArg ClosedSubmodule.toSubmodule
      (gmtSubspace_congr_le (n := n) (m := n) le_rfl
        (fun j hj ↦ extendTuple_eq_concatTuple_of_lt lam lamtilde fb fb hj))
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [gmtOrthoComp_coe] at hx
    rcases hx with ⟨hx_nr, hx_orth⟩
    have hproj := gmtPartialSum_eq_starProjection hli_nr le_rfl x
    rw [Submodule.starProjection_eq_self_iff.mpr hx_nr, gmtPartialSum_def] at hproj
    have hsplit : ∑ k : Fin (n + r), ⟪gmtFun H Ω μ k, x⟫_ℂ • gmtFun H Ω μ k =
        (∑ k : Fin n, ⟪gmtFun H Ω μ k, x⟫_ℂ • gmtFun H Ω μ k) +
          ∑ j : Fin r, ⟪gmtFun H Ω μ (n + j.1), x⟫_ℂ • gmtFun H Ω μ (n + j.1) := by
      simp [Fin.sum_univ_add]
    have hzero_n : ∀ k : Fin n, ⟪gmtFun H Ω μ k, x⟫_ℂ = 0 := fun k ↦ by
      have hk_mem : gmtFun H Ω μ k ∈ Vn := by
        rw [hVn_eq, ← span_gmtFun_eq_gmtSubspace]
        exact Submodule.subset_span ⟨k, rfl⟩
      exact (Submodule.mem_orthogonal Vn x).mp hx_orth _ hk_mem
    rw [← hproj, hsplit, Finset.sum_eq_zero (fun k _ ↦ by rw [hzero_n k, zero_smul]), zero_add]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← span_gmtFun_eq_gmtSubspace]
      exact Submodule.subset_span ⟨⟨n + j.1, by omega⟩, rfl⟩
    · change gmtFun H Ω μ (n + j.1) ∈ Vnᗮ
      rw [hVn_eq, ← span_gmtFun_eq_gmtSubspace, Submodule.mem_orthogonal]
      intro w hw
      rw [Submodule.mem_span_range_iff_exists_fun] at hw
      obtain ⟨c, rfl⟩ := hw
      rw [sum_inner]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : k.1 ≠ n + j.1 := by omega
      rw [inner_smul_left, gmtFun_inner_eq_ite hli_nr (by omega) (by omega)]
      simp [hne]

theorem finrank_gmtOrthoComp {n r : ℕ} {lam : Fin n → ↥Ω} {lamtilde : Fin r → ↥Ω}
    {fb : ↥Ω} (hli_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec H Ω (concatTuple lam lamtilde fb) k)) :
    Module.finrank ℂ (gmtOrthoComp H Ω lam lamtilde fb : Submodule ℂ H) = r := by
  rw [gmtOrthoComp_eq_span hli_nr]
  have hon : Orthonormal ℂ (fun j : Fin r ↦ gmtFun H Ω (concatTuple lam lamtilde fb) (n + j.1)) :=
    (gmtFun_orthonormal hli_nr).comp (fun j : Fin r ↦ ⟨n + j.1, by omega⟩)
      fun _ _ h ↦ Fin.ext (by simp [Fin.ext_iff] at h; omega)
  rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin]

theorem gmtInputVec_concatTuple_add_of_disjoint {n r : ℕ} {lam : Fin n → ↥Ω}
    {lamtilde : Fin r → ↥Ω} {fb : ↥Ω}
    (hli_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec H Ω (concatTuple lam lamtilde fb) k))
    (hdisj : (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H) ⊓
      (gmtSubspace H Ω (extendTuple lamtilde fb) r : Submodule ℂ H) = ⊥) :
    (∀ (i : Fin n) (j : Fin r), lam i ≠ lamtilde j) ∧
      (∀ j : Fin r, gmtInputVec H Ω (concatTuple lam lamtilde fb) (n + j.1) =
        gmtInputVec H Ω (extendTuple lamtilde fb) j.1) := by
  classical
  have hdisj_pts : ∀ (i : Fin n) (j : Fin r), lam i ≠ lamtilde j := by
    intro i j heq
    let i₀_nat := Nat.find (p := fun k ↦ ∃ hk : k < n, lam ⟨k, hk⟩ = lam i)
      ⟨i.1, i.2, rfl⟩
    have hi₀_spec := Nat.find_spec (p := fun k ↦ ∃ hk : k < n, lam ⟨k, hk⟩ = lam i)
      ⟨i.1, i.2, rfl⟩
    let j₀_nat := Nat.find (p := fun k ↦ ∃ hk : k < r, lamtilde ⟨k, hk⟩ = lam i)
      ⟨j.1, j.2, heq.symm⟩
    have hj₀_spec := Nat.find_spec (p := fun k ↦ ∃ hk : k < r, lamtilde ⟨k, hk⟩ = lam i)
      ⟨j.1, j.2, heq.symm⟩
    have hocc_n : gmtOccCount (extendTuple lam fb) i₀_nat = 0 := by
      refine gmtOccCount_eq_zero_of_lt fun a ha heqa ↦ ?_
      rw [extendTuple_of_lt _ _ (ha.trans hi₀_spec.1), extendTuple_of_lt _ _ hi₀_spec.1,
        hi₀_spec.2] at heqa
      exact Nat.find_min (p := fun k ↦ ∃ hk : k < n, lam ⟨k, hk⟩ = lam i)
        ⟨i.1, i.2, rfl⟩ ha ⟨ha.trans hi₀_spec.1, heqa⟩
    have hocc_r : gmtOccCount (extendTuple lamtilde fb) j₀_nat = 0 := by
      refine gmtOccCount_eq_zero_of_lt fun a ha heqa ↦ ?_
      rw [extendTuple_of_lt _ _ (ha.trans hj₀_spec.1), extendTuple_of_lt _ _ hj₀_spec.1,
        hj₀_spec.2] at heqa
      exact Nat.find_min (p := fun k ↦ ∃ hk : k < r, lamtilde ⟨k, hk⟩ = lam i)
        ⟨j.1, j.2, heq.symm⟩ ha ⟨ha.trans hj₀_spec.1, heqa⟩
    have hker_n : RKHS.scalarKer H (lam i) ∈
        (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H) := by
      have hv := gmtInputVec_eq_scalarKer_of_occCount_eq_zero (H := H) (Ω := Ω) hocc_n
      rw [extendTuple_of_lt _ _ hi₀_spec.1, hi₀_spec.2] at hv
      rw [← hv]
      exact gmtInputVec_mem_gmtSubspace hi₀_spec.1
    have hker_r : RKHS.scalarKer H (lam i) ∈
        (gmtSubspace H Ω (extendTuple lamtilde fb) r : Submodule ℂ H) := by
      have hv := gmtInputVec_eq_scalarKer_of_occCount_eq_zero (H := H) (Ω := Ω) hocc_r
      rw [extendTuple_of_lt _ _ hj₀_spec.1, hj₀_spec.2] at hv
      rw [← hv]
      exact gmtInputVec_mem_gmtSubspace hj₀_spec.1
    have hker0 : RKHS.scalarKer H (lam i) = 0 := by
      have hmem : RKHS.scalarKer H (lam i) ∈ (⊥ : Submodule ℂ H) :=
        hdisj ▸ ⟨hker_n, hker_r⟩
      simpa using hmem
    have hocc_c : gmtOccCount (concatTuple lam lamtilde fb) i₀_nat = 0 := by
      rw [← gmtOccCount_congr_le
        (fun k hk ↦ extendTuple_eq_concatTuple_of_lt lam lamtilde fb fb hk) hi₀_spec.1]
      exact hocc_n
    have hker_c : gmtInputVec H Ω (concatTuple lam lamtilde fb) i₀_nat = 0 := by
      rw [gmtInputVec_eq_scalarKer_of_occCount_eq_zero hocc_c,
        concatTuple_of_lt _ _ _ hi₀_spec.1, hi₀_spec.2, hker0]
    exact hli_nr.ne_zero ⟨i₀_nat, hi₀_spec.1.trans_le (Nat.le_add_right n r)⟩ hker_c
  refine ⟨hdisj_pts, fun j ↦ ?_⟩
  have hocc_eq : gmtOccCount (concatTuple lam lamtilde fb) (n + j.1) =
      gmtOccCount (extendTuple lamtilde fb) j.1 := by
    rw [gmtOccCount_def, gmtOccCount_def]
    refine Finset.card_bij (fun k _ ↦ k - n) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      have hge : n ≤ k := by
        by_contra hlt
        rw [not_le] at hlt
        rw [concatTuple_of_lt _ _ _ hlt, concatTuple_add] at hk
        exact hdisj_pts ⟨k, hlt⟩ j hk.2
      have hklt : k - n < j.1 := by omega
      refine ⟨hklt, ?_⟩
      rw [extendTuple_of_lt _ _ (hklt.trans j.2), extendTuple_of_lt _ _ j.2]
      rw [concatTuple_of_ge_lt _ _ _ hge (by omega), concatTuple_add] at hk
      exact hk.2
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_range] at ha hb
      have ha_ge : n ≤ a := by
        by_contra hlt
        rw [not_le] at hlt
        rw [concatTuple_of_lt _ _ _ hlt, concatTuple_add] at ha
        exact hdisj_pts ⟨a, hlt⟩ j ha.2
      have hb_ge : n ≤ b := by
        by_contra hlt
        rw [not_le] at hlt
        rw [concatTuple_of_lt _ _ _ hlt, concatTuple_add] at hb
        exact hdisj_pts ⟨b, hlt⟩ j hb.2
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨n + k, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have hk_r : k < r := hk.1.trans j.2
      change concatTuple lam lamtilde fb (n + (⟨k, hk_r⟩ : Fin r).1) =
        concatTuple lam lamtilde fb (n + j.1)
      rw [concatTuple_add, concatTuple_add]
      simpa [extendTuple_of_lt _ _ hk_r, extendTuple_of_lt _ _ j.2] using hk.2
  rw [gmtInputVec_def, gmtInputVec_def, hocc_eq, concatTuple_add, extendTuple_of_lt _ _ j.2]

theorem finrank_gmtSubspace_right {n r : ℕ} {lam : Fin n → ↥Ω}
    {lamtilde : Fin r → ↥Ω} {fb : ↥Ω}
    (hli_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec H Ω (concatTuple lam lamtilde fb) k))
    (hdisj : (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H) ⊓
      (gmtSubspace H Ω (extendTuple lamtilde fb) r : Submodule ℂ H) = ⊥) :
    Module.finrank ℂ (gmtSubspace H Ω (extendTuple lamtilde fb) r : Submodule ℂ H) = r := by
  have heq := (gmtInputVec_concatTuple_add_of_disjoint hli_nr hdisj).2
  have hli_r : LinearIndependent ℂ (fun j : Fin r ↦
      gmtInputVec H Ω (extendTuple lamtilde fb) j.1) := by
    have hfun : (fun j : Fin r ↦ gmtInputVec H Ω (extendTuple lamtilde fb) j.1) =
        fun j : Fin r ↦ gmtInputVec H Ω (concatTuple lam lamtilde fb) (n + j.1) :=
      funext fun j ↦ (heq j).symm
    rw [hfun]
    exact hli_nr.comp (fun j : Fin r ↦ ⟨n + j.1, by omega⟩)
      fun _ _ h ↦ Fin.ext (by simp [Fin.ext_iff] at h; omega)
  rw [gmtSubspace_coe, finrank_span_eq_card hli_r, Fintype.card_fin]

/-- Restricted orthogonal projection `P_{V_n^\perp}|_{V_r} : V_r \simeq_L V_n^\perp`
(`thm:ProjErr` part (a)). -/
def projPerpEquiv {n r : ℕ} (lam : Fin n → ↥Ω) (lamtilde : Fin r → ↥Ω) (fb : ↥Ω)
    (hli_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec H Ω (concatTuple lam lamtilde fb) k))
    (hdisj : (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H) ⊓
      (gmtSubspace H Ω (extendTuple lamtilde fb) r : Submodule ℂ H) = ⊥) :
    (gmtSubspace H Ω (extendTuple lamtilde fb) r : Submodule ℂ H) ≃L[ℂ]
      (gmtOrthoComp H Ω lam lamtilde fb : Submodule ℂ H) :=
  let Vr := (gmtSubspace H Ω (extendTuple lamtilde fb) r : Submodule ℂ H)
  let Vp := (gmtOrthoComp H Ω lam lamtilde fb : Submodule ℂ H)
  have _ : FiniteDimensional ℂ Vr :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have _ : FiniteDimensional ℂ
      (gmtSubspace H Ω (concatTuple lam lamtilde fb) (n + r) : Submodule ℂ H) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have _ : FiniteDimensional ℂ Vp :=
    Submodule.finiteDimensional_of_le inf_le_left
  have _ : CompleteSpace Vp := (gmtOrthoComp H Ω lam lamtilde fb).isClosed.completeSpace_coe
  let f : Vr →ₗ[ℂ] Vp :=
    { toFun := fun v ↦ ⟨Vp.starProjection v.1, Submodule.starProjection_apply_mem Vp v.1⟩
      map_add' := fun u v ↦ by ext1; simp
      map_smul' := fun c u ↦ by ext1; simp }
  have hfin : Module.finrank ℂ Vr = Module.finrank ℂ Vp :=
    (finrank_gmtSubspace_right hli_nr hdisj).trans (finrank_gmtOrthoComp hli_nr).symm
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv_p : Vp.starProjection v.1 = 0 := congrArg Subtype.val hv
    have hv_nr : v.1 ∈ (gmtSubspace H Ω (concatTuple lam lamtilde fb) (n + r) : Submodule ℂ H) :=
      gmtSubspace_extendTuple_le_concatTuple_right lam lamtilde fb fb v.2
    let Vn := (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H)
    have _ : CompleteSpace Vn := (gmtSubspace H Ω (extendTuple lam fb) n).isClosed.completeSpace_coe
    have hsplit : v.1 = Vn.starProjection v.1 + Vp.starProjection v.1 := by
      have horth_v : v.1 - Vn.starProjection v.1 ∈ Vp := by
        refine ⟨Submodule.sub_mem _ hv_nr ?_, Submodule.sub_starProjection_mem_orthogonal v.1⟩
        exact gmtSubspace_extendTuple_le_concatTuple_left lam lamtilde fb fb
          (Submodule.starProjection_apply_mem Vn v.1)
      have hpeq : Vp.starProjection v.1 = v.1 - Vn.starProjection v.1 :=
        Submodule.eq_starProjection_of_mem_orthogonal' horth_v
          ((Submodule.mem_orthogonal Vp _).mpr fun w hw ↦
            inner_eq_zero_symm.mp ((Submodule.mem_orthogonal Vn w).mp hw.2 _
              (Submodule.starProjection_apply_mem Vn v.1)))
          (by abel)
      rw [hpeq]
      abel
    rw [hv_p, add_zero] at hsplit
    have hv_n : v.1 ∈ Vn := hsplit ▸ Submodule.starProjection_apply_mem Vn v.1
    have hv_bot : v.1 ∈ (⊥ : Submodule ℂ H) := hdisj ▸ ⟨hv_n, v.2⟩
    ext1
    simpa using hv_bot
  have hbij : Function.Bijective f :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  let e := LinearEquiv.ofBijective f hbij
  { toLinearEquiv := e
    continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }

/-- Bridge operator `\mathcal{Q} = P_{V_n} \circ (P_{V_n^\perp}|_{V_r})^{-1} : V_n^\perp \to V_n`
(`eq:opers`, `thm:ProjErr`). -/
def projBridgeOp {n r : ℕ} (lam : Fin n → ↥Ω) (lamtilde : Fin r → ↥Ω) (fb : ↥Ω)
    (hli_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec H Ω (concatTuple lam lamtilde fb) k))
    (hdisj : (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H) ⊓
      (gmtSubspace H Ω (extendTuple lamtilde fb) r : Submodule ℂ H) = ⊥) :
    (gmtOrthoComp H Ω lam lamtilde fb : Submodule ℂ H) →L[ℂ]
      (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H) :=
  let Vn := (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H)
  let Vr := (gmtSubspace H Ω (extendTuple lamtilde fb) r : Submodule ℂ H)
  have _ : CompleteSpace Vn := (gmtSubspace H Ω (extendTuple lam fb) n).isClosed.completeSpace_coe
  let projN : Vr →L[ℂ] Vn :=
    ContinuousLinearMap.codRestrict (Vn.starProjection.comp Vr.subtypeL) Vn
      fun v ↦ Submodule.starProjection_apply_mem Vn v.1
  projN.comp (projPerpEquiv lam lamtilde fb hli_nr hdisj).symm.toContinuousLinearMap

private lemma projBridgeOp_graph_eq {n r : ℕ} {lam : Fin n → ↥Ω} {lamtilde : Fin r → ↥Ω}
    {fb : ↥Ω} (hli_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec H Ω (concatTuple lam lamtilde fb) k))
    (hdisj : (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H) ⊓
      (gmtSubspace H Ω (extendTuple lamtilde fb) r : Submodule ℂ H) = ⊥)
    (h : (gmtOrthoComp H Ω lam lamtilde fb : Submodule ℂ H)) :
    ((projBridgeOp lam lamtilde fb hli_nr hdisj h :
        (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H)) : H) + (h : H) ∈
      (gmtSubspace H Ω (extendTuple lamtilde fb) r : Submodule ℂ H) := by
  let e := projPerpEquiv lam lamtilde fb hli_nr hdisj
  let v := e.symm h
  let Vn := (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H)
  let Vp := (gmtOrthoComp H Ω lam lamtilde fb : Submodule ℂ H)
  have _ : CompleteSpace Vn := (gmtSubspace H Ω (extendTuple lam fb) n).isClosed.completeSpace_coe
  have _ : CompleteSpace Vp := (gmtOrthoComp H Ω lam lamtilde fb).isClosed.completeSpace_coe
  have hv_p : Vp.starProjection v.1 = (h : H) := congrArg Subtype.val (e.apply_symm_apply h)
  have hv_nr : v.1 ∈ (gmtSubspace H Ω (concatTuple lam lamtilde fb) (n + r) : Submodule ℂ H) :=
    gmtSubspace_extendTuple_le_concatTuple_right lam lamtilde fb fb v.2
  have horth_v : v.1 - Vn.starProjection v.1 ∈ Vp := by
    refine ⟨Submodule.sub_mem _ hv_nr ?_, Submodule.sub_starProjection_mem_orthogonal v.1⟩
    exact gmtSubspace_extendTuple_le_concatTuple_left lam lamtilde fb fb
      (Submodule.starProjection_apply_mem Vn v.1)
  have hpeq : Vp.starProjection v.1 = v.1 - Vn.starProjection v.1 :=
    Submodule.eq_starProjection_of_mem_orthogonal' horth_v
      ((Submodule.mem_orthogonal Vp _).mpr fun w hw ↦
        inner_eq_zero_symm.mp ((Submodule.mem_orthogonal Vn w).mp hw.2 _
          (Submodule.starProjection_apply_mem Vn v.1)))
      (by abel)
  have hsum : ((projBridgeOp lam lamtilde fb hli_nr hdisj h : Vn) : H) + (h : H) = v.1 := by
    change Vn.starProjection v.1 + (h : H) = v.1
    rw [← hv_p, hpeq]
    abel
  rw [hsum]
  exact v.2

/-- Restricted GMT transformation `\mathcal{F}_{V_n}^\perp : V_n^\perp \simeqₗᵢ \hat{V}_n^\perp`
(`thm:ProjErr`). -/
def gmtTransformPerp {n r : ℕ} (lam : Fin n → ↥Ω) (lamtilde : Fin r → ↥Ω)
    (lamHat : Fin n → ↥Ωhat) (lamtildeHat : Fin r → ↥Ωhat) (fb : ↥Ω) (fbHat : ↥Ωhat)
    (hli_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec H Ω (concatTuple lam lamtilde fb) k))
    (hliHat_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec Hhat Ωhat (concatTuple lamHat lamtildeHat fbHat) k)) :
    (gmtOrthoComp H Ω lam lamtilde fb : Submodule ℂ H) ≃ₗᵢ[ℂ]
      (gmtOrthoComp Hhat Ωhat lamHat lamtildeHat fbHat : Submodule ℂ Hhat) :=
  let Fnr := gmtTransform H Hhat Ω Ωhat (concatTuple lam lamtilde fb)
    (concatTuple lamHat lamtildeHat fbHat) (n + r) hli_nr hliHat_nr
  have hmem_nr : ∀ h : (gmtOrthoComp H Ω lam lamtilde fb : Submodule ℂ H),
      h.1 ∈ (gmtSubspace H Ω (concatTuple lam lamtilde fb) (n + r) : Submodule ℂ H) :=
    fun h ↦ h.2.1
  have hmemHat_nr : ∀ h : (gmtOrthoComp Hhat Ωhat lamHat lamtildeHat fbHat : Submodule ℂ Hhat),
      h.1 ∈ (gmtSubspace Hhat Ωhat
        (concatTuple lamHat lamtildeHat fbHat) (n + r) : Submodule ℂ Hhat) :=
    fun h ↦ h.2.1
  have hmap : ∀ h : (gmtOrthoComp H Ω lam lamtilde fb : Submodule ℂ H),
      (Fnr ⟨h.1, hmem_nr h⟩ : Hhat) ∈
        (gmtOrthoComp Hhat Ωhat lamHat lamtildeHat fbHat : Submodule ℂ Hhat) := fun h ↦ by
    have hmem : h.1 ∈ Submodule.span ℂ (Set.range fun j : Fin r ↦
        gmtFun H Ω (concatTuple lam lamtilde fb) (n + j.1)) := by
      rw [← gmtOrthoComp_eq_span hli_nr]; exact h.2
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hsub : (⟨h.1, hmem_nr h⟩ :
        (gmtSubspace H Ω (concatTuple lam lamtilde fb) (n + r) : Submodule ℂ H)) =
        ∑ j : Fin r, c j • ⟨gmtFun H Ω (concatTuple lam lamtilde fb) (n + j.1), by
          rw [← span_gmtFun_eq_gmtSubspace]
          exact Submodule.subset_span ⟨⟨n + j.1, by omega⟩, rfl⟩⟩ := by
      ext1; simpa [Submodule.coe_sum, Submodule.coe_smul] using hc.symm
    have hval : (Fnr ⟨h.1, hmem_nr h⟩ : Hhat) =
        ∑ j : Fin r, c j • gmtFun Hhat Ωhat (concatTuple lamHat lamtildeHat fbHat) (n + j.1) := by
      nth_rw 1 [hsub]
      simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [gmtTransform_apply_gmtFun hli_nr hliHat_nr ⟨n + j.1, by omega⟩]
    rw [gmtOrthoComp_eq_span hliHat_nr, hval]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hsymm : ∀ h : (gmtOrthoComp Hhat Ωhat lamHat lamtildeHat fbHat : Submodule ℂ Hhat),
      (Fnr.symm ⟨h.1, hmemHat_nr h⟩ : H) ∈
        (gmtOrthoComp H Ω lam lamtilde fb : Submodule ℂ H) := fun h ↦ by
    have hmem : h.1 ∈ Submodule.span ℂ (Set.range fun j : Fin r ↦
        gmtFun Hhat Ωhat (concatTuple lamHat lamtildeHat fbHat) (n + j.1)) := by
      rw [← gmtOrthoComp_eq_span hliHat_nr]; exact h.2
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hsub : (⟨h.1, hmemHat_nr h⟩ : (gmtSubspace Hhat Ωhat
        (concatTuple lamHat lamtildeHat fbHat) (n + r) : Submodule ℂ Hhat)) =
        ∑ j : Fin r, c j • ⟨gmtFun Hhat Ωhat
            (concatTuple lamHat lamtildeHat fbHat) (n + j.1), by
          rw [← span_gmtFun_eq_gmtSubspace]
          exact Submodule.subset_span ⟨⟨n + j.1, by omega⟩, rfl⟩⟩ := by
      ext1; simpa [Submodule.coe_sum, Submodule.coe_smul] using hc.symm
    have hval : (Fnr.symm ⟨h.1, hmemHat_nr h⟩ : H) =
        ∑ j : Fin r, c j • gmtFun H Ω (concatTuple lam lamtilde fb) (n + j.1) := by
      nth_rw 1 [hsub]
      simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [gmtTransform_symm_apply_gmtFun hli_nr hliHat_nr ⟨n + j.1, by omega⟩]
    rw [gmtOrthoComp_eq_span hli_nr, hval]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let Vnr := (gmtSubspace H Ω (concatTuple lam lamtilde fb) (n + r) : Submodule ℂ H)
  let VnrHat := (gmtSubspace Hhat Ωhat
    (concatTuple lamHat lamtildeHat fbHat) (n + r) : Submodule ℂ Hhat)
  { toFun := fun h ↦ ⟨Fnr ⟨h.1, hmem_nr h⟩, hmap h⟩
    invFun := fun h ↦ ⟨Fnr.symm ⟨h.1, hmemHat_nr h⟩, hsymm h⟩
    left_inv := fun h ↦ Subtype.ext <|
      congrArg (Subtype.val : Vnr → H) (Fnr.symm_apply_apply ⟨h.1, hmem_nr h⟩)
    right_inv := fun h ↦ Subtype.ext <|
      congrArg (Subtype.val : VnrHat → Hhat) (Fnr.apply_symm_apply ⟨h.1, hmemHat_nr h⟩)
    map_add' := fun a b ↦ Subtype.ext <|
      congrArg (Subtype.val : VnrHat → Hhat) (Fnr.map_add ⟨a.1, hmem_nr a⟩ ⟨b.1, hmem_nr b⟩)
    map_smul' := fun c a ↦ Subtype.ext <|
      congrArg (Subtype.val : VnrHat → Hhat) (Fnr.map_smul c ⟨a.1, hmem_nr a⟩)
    norm_map' := fun h ↦ Fnr.norm_map ⟨h.1, hmem_nr h⟩ }

/-- Graph representation `eq:wr` of `W_r = \mathcal{F}_{V_{n+r}^\mu}^{-1}[\hat{V}_r]`:
every `Fweak ∈ W_r` decomposes as
`\mathcal{F}_{V_n}^{-1} \hat{\mathcal{Q}} \mathcal{F}_{V_n}^\perp h + h`
for `h ∈ V_n^\perp` with `‖h‖ ≤ ‖Fweak‖`. -/
theorem weakRom_eq_bridge_add {n r : ℕ} {lam : Fin n → ↥Ω} {lamtilde : Fin r → ↥Ω}
    {lamHat : Fin n → ↥Ωhat} {lamtildeHat : Fin r → ↥Ωhat} {fb : ↥Ω} {fbHat : ↥Ωhat}
    (hli_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec H Ω (concatTuple lam lamtilde fb) k))
    (hliHat_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec Hhat Ωhat (concatTuple lamHat lamtildeHat fbHat) k))
    (hdisjHat : (gmtSubspace Hhat Ωhat (extendTuple lamHat fbHat) n : Submodule ℂ Hhat) ⊓
      (gmtSubspace Hhat Ωhat (extendTuple lamtildeHat fbHat) r : Submodule ℂ Hhat) = ⊥)
    {Fhat : Hhat} (hFhat : Fhat ∈
      (gmtSubspace Hhat Ωhat (extendTuple lamtildeHat fbHat) r : Submodule ℂ Hhat)) :
    let hFhat_nr : Fhat ∈ (gmtSubspace Hhat Ωhat
        (concatTuple lamHat lamtildeHat fbHat) (n + r) : Submodule ℂ Hhat) :=
      gmtSubspace_extendTuple_le_concatTuple_right lamHat lamtildeHat fbHat fbHat hFhat
    let Fweak := weakRom lam lamtilde lamHat lamtildeHat fb fbHat hli_nr hliHat_nr hFhat_nr
    let Fn := gmtTransform H Hhat Ω Ωhat (extendTuple lam fb) (extendTuple lamHat fbHat) n
      (linearIndependent_extendTuple_of_concat hli_nr)
      (linearIndependent_extendTuple_of_concat hliHat_nr)
    let Qhat := projBridgeOp lamHat lamtildeHat fbHat hliHat_nr hdisjHat
    let FnPerp := gmtTransformPerp lam lamtilde lamHat lamtildeHat fb fbHat hli_nr hliHat_nr
    ∃ h : (gmtOrthoComp H Ω lam lamtilde fb : Submodule ℂ H),
      Fweak = (Fn.symm (Qhat (FnPerp h)) : H) + (h : H) ∧ ‖h‖ ≤ ‖Fweak‖ := by
  intro hFhat_nr Fweak Fn Qhat FnPerp
  let VnHat := (gmtSubspace Hhat Ωhat (extendTuple lamHat fbHat) n : Submodule ℂ Hhat)
  let VpHat := (gmtOrthoComp Hhat Ωhat lamHat lamtildeHat fbHat : Submodule ℂ Hhat)
  let Vp := (gmtOrthoComp H Ω lam lamtilde fb : Submodule ℂ H)
  have _ : CompleteSpace VnHat :=
    (gmtSubspace Hhat Ωhat (extendTuple lamHat fbHat) n).isClosed.completeSpace_coe
  have _ : CompleteSpace VpHat :=
    (gmtOrthoComp Hhat Ωhat lamHat lamtildeHat fbHat).isClosed.completeSpace_coe
  have _ : CompleteSpace Vp := (gmtOrthoComp H Ω lam lamtilde fb).isClosed.completeSpace_coe
  let hhat : VpHat := ⟨VpHat.starProjection Fhat, Submodule.starProjection_apply_mem VpHat Fhat⟩
  have hFhat_dec : Fhat = ((Qhat hhat : VnHat) : Hhat) + (hhat : Hhat) := by
    have hev :
        (projPerpEquiv lamHat lamtildeHat fbHat hliHat_nr hdisjHat) ⟨Fhat, hFhat⟩ = hhat := by
      ext1; rfl
    have hsymm : (projPerpEquiv lamHat lamtildeHat fbHat hliHat_nr hdisjHat).symm hhat =
        ⟨Fhat, hFhat⟩ :=
      (projPerpEquiv lamHat lamtildeHat fbHat hliHat_nr hdisjHat).symm_apply_eq.mpr hev.symm
    change Fhat = (VnHat.starProjection
        ((projPerpEquiv lamHat lamtildeHat fbHat hliHat_nr hdisjHat).symm hhat).1 : Hhat) +
        (hhat : Hhat)
    rw [hsymm]
    have hpeq : VpHat.starProjection Fhat = Fhat - VnHat.starProjection Fhat := by
      have horth_f : Fhat - VnHat.starProjection Fhat ∈ VpHat := by
        refine ⟨Submodule.sub_mem _ hFhat_nr ?_,
          Submodule.sub_starProjection_mem_orthogonal Fhat⟩
        exact gmtSubspace_extendTuple_le_concatTuple_left lamHat lamtildeHat fbHat fbHat
          (Submodule.starProjection_apply_mem _ Fhat)
      exact Submodule.eq_starProjection_of_mem_orthogonal' horth_f
        ((Submodule.mem_orthogonal VpHat _).mpr fun w hw ↦
          inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ w).mp hw.2 _
            (Submodule.starProjection_apply_mem _ Fhat)))
        (by abel)
    have hh_eq : (hhat : Hhat) = VpHat.starProjection Fhat := rfl
    rw [hh_eq, hpeq]
    abel
  let h : Vp := FnPerp.symm hhat
  have hh_eq : FnPerp h = hhat := FnPerp.apply_symm_apply hhat
  have hQ_eq : (Fn.symm (Qhat hhat) : H) =
      ((gmtTransform H Hhat Ω Ωhat (concatTuple lam lamtilde fb)
          (concatTuple lamHat lamtildeHat fbHat) (n + r) hli_nr hliHat_nr).symm
        ⟨(Qhat hhat : Hhat), gmtSubspace_extendTuple_le_concatTuple_left lamHat lamtildeHat
          fbHat fbHat (Qhat hhat).2⟩ : H) := by
    let Tnr := gmtTransform H Hhat Ω Ωhat (concatTuple lam lamtilde fb)
      (concatTuple lamHat lamtildeHat fbHat) (n + r) hli_nr hliHat_nr
    let x := (Fn.symm (Qhat hhat) : H)
    have hx_n : x ∈ (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H) :=
      (Fn.symm (Qhat hhat)).2
    have hcc := gmtTransform_concat_eq (fb := fb) (fb' := fb) (fbH := fbHat) (fbH' := fbHat)
      hli_nr hliHat_nr hx_n
    have hx_hat : (Fn ⟨x, hx_n⟩ : Hhat) = (Qhat hhat : Hhat) :=
      congrArg Subtype.val (Fn.apply_symm_apply (Qhat hhat))
    have hnr_hat : (Tnr ⟨x,
        gmtSubspace_extendTuple_le_concatTuple_left lam lamtilde fb fb hx_n⟩ : Hhat) =
        (Qhat hhat : Hhat) := hcc.trans hx_hat
    have heq_nr : Tnr.symm ⟨(Qhat hhat : Hhat), gmtSubspace_extendTuple_le_concatTuple_left
          lamHat lamtildeHat fbHat fbHat (Qhat hhat).2⟩ =
        ⟨x, gmtSubspace_extendTuple_le_concatTuple_left lam lamtilde fb fb hx_n⟩ :=
      Tnr.symm_apply_eq.mpr (Subtype.ext hnr_hat.symm)
    exact congrArg Subtype.val heq_nr.symm
  have hFweak_eq : Fweak = (Fn.symm (Qhat (FnPerp h)) : H) + (h : H) := by
    rw [hh_eq, hQ_eq]
    dsimp only [Fweak]
    rw [weakRom_def]
    have hsplit : (⟨Fhat, hFhat_nr⟩ : (gmtSubspace Hhat Ωhat
          (concatTuple lamHat lamtildeHat fbHat) (n + r) : Submodule ℂ Hhat)) =
        ⟨(Qhat hhat : Hhat), gmtSubspace_extendTuple_le_concatTuple_left lamHat lamtildeHat
            fbHat fbHat (Qhat hhat).2⟩ +
          ⟨(hhat : Hhat), hhat.2.1⟩ := by
      ext1; exact hFhat_dec
    rw [hsplit, map_add]
    rfl
  refine ⟨h, hFweak_eq, ?_⟩
  have hperp : (Fn.symm (Qhat (FnPerp h)) : H) ∈ Vpᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    exact inner_eq_zero_symm.mp (hw.2 _ (Fn.symm (Qhat (FnPerp h))).2)
  have hp : Vp.starProjection Fweak = (h : H) :=
    Submodule.eq_starProjection_of_mem_orthogonal' h.2 hperp (hFweak_eq.trans (add_comm _ _))
  calc ‖h‖ = ‖(h : H)‖ := rfl
    _ = ‖Vp.starProjection Fweak‖ := by rw [hp]
    _ ≤ ‖Fweak‖ := Submodule.norm_starProjection_apply_le _ Fweak

/-- Operator discrepancy norm `‖Q̂ ∘ F_n^⊥ - F_n ∘ Q‖` bounding weak-to-strong projection error
(`eq:VrErr`). -/
def gmtBridgeDiscrepancy {n r : ℕ} (lam : Fin n → ↥Ω) (lamtilde : Fin r → ↥Ω)
    (lamHat : Fin n → ↥Ωhat) (lamtildeHat : Fin r → ↥Ωhat) (fb : ↥Ω) (fbHat : ↥Ωhat)
    (hli_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec H Ω (concatTuple lam lamtilde fb) k))
    (hliHat_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec Hhat Ωhat (concatTuple lamHat lamtildeHat fbHat) k))
    (hdisj : (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H) ⊓
      (gmtSubspace H Ω (extendTuple lamtilde fb) r : Submodule ℂ H) = ⊥)
    (hdisjHat : (gmtSubspace Hhat Ωhat (extendTuple lamHat fbHat) n : Submodule ℂ Hhat) ⊓
      (gmtSubspace Hhat Ωhat (extendTuple lamtildeHat fbHat) r : Submodule ℂ Hhat) = ⊥) : ℝ :=
  let Fn := gmtTransform H Hhat Ω Ωhat (extendTuple lam fb) (extendTuple lamHat fbHat) n
    (linearIndependent_extendTuple_of_concat hli_nr)
    (linearIndependent_extendTuple_of_concat hliHat_nr)
  let Q := projBridgeOp lam lamtilde fb hli_nr hdisj
  let Qhat := projBridgeOp lamHat lamtildeHat fbHat hliHat_nr hdisjHat
  let FnPerp := gmtTransformPerp lam lamtilde lamHat lamtildeHat fb fbHat hli_nr hliHat_nr
  ‖Qhat.comp FnPerp.toLinearIsometry.toContinuousLinearMap -
    Fn.toLinearIsometry.toContinuousLinearMap.comp Q‖

theorem gmtBridgeDiscrepancy_def {n r : ℕ} (lam : Fin n → ↥Ω) (lamtilde : Fin r → ↥Ω)
    (lamHat : Fin n → ↥Ωhat) (lamtildeHat : Fin r → ↥Ωhat) (fb : ↥Ω) (fbHat : ↥Ωhat)
    (hli_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec H Ω (concatTuple lam lamtilde fb) k))
    (hliHat_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec Hhat Ωhat (concatTuple lamHat lamtildeHat fbHat) k))
    (hdisj : (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H) ⊓
      (gmtSubspace H Ω (extendTuple lamtilde fb) r : Submodule ℂ H) = ⊥)
    (hdisjHat : (gmtSubspace Hhat Ωhat (extendTuple lamHat fbHat) n : Submodule ℂ Hhat) ⊓
      (gmtSubspace Hhat Ωhat (extendTuple lamtildeHat fbHat) r : Submodule ℂ Hhat) = ⊥) :
    gmtBridgeDiscrepancy lam lamtilde lamHat lamtildeHat fb fbHat hli_nr hliHat_nr hdisj
        hdisjHat =
      let Fn := gmtTransform H Hhat Ω Ωhat (extendTuple lam fb) (extendTuple lamHat fbHat) n
        (linearIndependent_extendTuple_of_concat hli_nr)
        (linearIndependent_extendTuple_of_concat hliHat_nr)
      let Q := projBridgeOp lam lamtilde fb hli_nr hdisj
      let Qhat := projBridgeOp lamHat lamtildeHat fbHat hliHat_nr hdisjHat
      let FnPerp := gmtTransformPerp lam lamtilde lamHat lamtildeHat fb fbHat hli_nr hliHat_nr
      ‖Qhat.comp FnPerp.toLinearIsometry.toContinuousLinearMap -
        Fn.toLinearIsometry.toContinuousLinearMap.comp Q‖ := rfl

/-- Weak-to-strong projection error bound (`thm:ProjErr` part (b)):
`dist (Fweak, V_r) ≤ ‖Qhat ∘ F_n^\perp - F_n ∘ Q‖ * ‖Fweak‖`. -/
theorem projErr_infDist_le {n r : ℕ} {lam : Fin n → ↥Ω} {lamtilde : Fin r → ↥Ω}
    {lamHat : Fin n → ↥Ωhat} {lamtildeHat : Fin r → ↥Ωhat} {fb : ↥Ω} {fbHat : ↥Ωhat}
    (hli_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec H Ω (concatTuple lam lamtilde fb) k))
    (hliHat_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec Hhat Ωhat (concatTuple lamHat lamtildeHat fbHat) k))
    (hdisj : (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H) ⊓
      (gmtSubspace H Ω (extendTuple lamtilde fb) r : Submodule ℂ H) = ⊥)
    (hdisjHat : (gmtSubspace Hhat Ωhat (extendTuple lamHat fbHat) n : Submodule ℂ Hhat) ⊓
      (gmtSubspace Hhat Ωhat (extendTuple lamtildeHat fbHat) r : Submodule ℂ Hhat) = ⊥)
    {Fhat : Hhat} (hFhat : Fhat ∈
      (gmtSubspace Hhat Ωhat (extendTuple lamtildeHat fbHat) r : Submodule ℂ Hhat)) :
    let hFhat_nr :=
      gmtSubspace_extendTuple_le_concatTuple_right lamHat lamtildeHat fbHat fbHat hFhat
    let Fweak := weakRom lam lamtilde lamHat lamtildeHat fb fbHat hli_nr hliHat_nr hFhat_nr
    Metric.infDist Fweak (gmtSubspace H Ω (extendTuple lamtilde fb) r : Set H) ≤
      gmtBridgeDiscrepancy lam lamtilde lamHat lamtildeHat fb fbHat
        hli_nr hliHat_nr hdisj hdisjHat * ‖Fweak‖ := by
  intro hFhat_nr Fweak
  let Fn := gmtTransform H Hhat Ω Ωhat (extendTuple lam fb) (extendTuple lamHat fbHat) n
    (linearIndependent_extendTuple_of_concat hli_nr)
    (linearIndependent_extendTuple_of_concat hliHat_nr)
  let Q := projBridgeOp lam lamtilde fb hli_nr hdisj
  let Qhat := projBridgeOp lamHat lamtildeHat fbHat hliHat_nr hdisjHat
  let FnPerp := gmtTransformPerp lam lamtilde lamHat lamtildeHat fb fbHat hli_nr hliHat_nr
  obtain ⟨h, hFweak_eq, hh_le⟩ :=
    weakRom_eq_bridge_add hli_nr hliHat_nr hdisjHat hFhat
  let v₀ : H := ((Q h : (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H)) : H) + (h : H)
  have hv₀_mem : v₀ ∈ (gmtSubspace H Ω (extendTuple lamtilde fb) r : Submodule ℂ H) :=
    projBridgeOp_graph_eq hli_nr hdisj h
  have hdist_le : Metric.infDist Fweak (gmtSubspace H Ω (extendTuple lamtilde fb) r : Set H) ≤
      ‖Fweak - v₀‖ := by
    simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hv₀_mem
  have hsub_eq : Fweak - v₀ = ((Fn.symm (Qhat (FnPerp h)) - Q h :
      (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H)) : H) := by
    dsimp only [Fweak, Fn, Qhat, FnPerp, v₀]
    rw [hFweak_eq]
    simp only [Submodule.coe_sub]
    abel
  have hnorm_eq : ‖Fweak - v₀‖ =
      ‖(Qhat.comp FnPerp.toLinearIsometry.toContinuousLinearMap -
        Fn.toLinearIsometry.toContinuousLinearMap.comp Q) h‖ := by
    rw [hsub_eq]
    change ‖Fn.symm (Qhat (FnPerp h)) - Q h‖ = _
    rw [← Fn.norm_map, map_sub, Fn.apply_symm_apply]
    rfl
  rw [gmtBridgeDiscrepancy_def]
  calc Metric.infDist Fweak (gmtSubspace H Ω (extendTuple lamtilde fb) r : Set H)
      ≤ ‖Fweak - v₀‖ := hdist_le
    _ = ‖(Qhat.comp FnPerp.toLinearIsometry.toContinuousLinearMap -
          Fn.toLinearIsometry.toContinuousLinearMap.comp Q) h‖ := hnorm_eq
    _ ≤ ‖Qhat.comp FnPerp.toLinearIsometry.toContinuousLinearMap -
          Fn.toLinearIsometry.toContinuousLinearMap.comp Q‖ * ‖h‖ :=
      ContinuousLinearMap.le_opNorm _ h
    _ ≤ ‖Qhat.comp FnPerp.toLinearIsometry.toContinuousLinearMap -
          Fn.toLinearIsometry.toContinuousLinearMap.comp Q‖ * ‖Fweak‖ :=
      mul_le_mul_of_nonneg_left hh_le (norm_nonneg _)

/-- Best approximation attainment for weak ROM projection onto `V_r` (`thm:weakProj`). -/
theorem weakProj_attainment {n r : ℕ} {lam : Fin n → ↥Ω} {lamtilde : Fin r → ↥Ω}
    {lamHat : Fin n → ↥Ωhat} {lamtildeHat : Fin r → ↥Ωhat} {fb : ↥Ω} {fbHat : ↥Ωhat}
    (hli_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec H Ω (concatTuple lam lamtilde fb) k))
    (hliHat_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec Hhat Ωhat (concatTuple lamHat lamtildeHat fbHat) k))
    (hdisj : (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H) ⊓
      (gmtSubspace H Ω (extendTuple lamtilde fb) r : Submodule ℂ H) = ⊥)
    (hdisjHat : (gmtSubspace Hhat Ωhat (extendTuple lamHat fbHat) n : Submodule ℂ Hhat) ⊓
      (gmtSubspace Hhat Ωhat (extendTuple lamtildeHat fbHat) r : Submodule ℂ Hhat) = ⊥)
    {Ghat_r : Hhat} (hGhat_r : Ghat_r ∈
      (gmtSubspace Hhat Ωhat (extendTuple lamtildeHat fbHat) r : Submodule ℂ Hhat)) :
    let Vr := (gmtSubspace H Ω (extendTuple lamtilde fb) r : Submodule ℂ H)
    let _ : CompleteSpace Vr :=
      (gmtSubspace H Ω (extendTuple lamtilde fb) r).isClosed.completeSpace_coe
    let hG_nr := gmtSubspace_extendTuple_le_concatTuple_right lamHat lamtildeHat fbHat fbHat hGhat_r
    let Gweak := weakRom lam lamtilde lamHat lamtildeHat fb fbHat hli_nr hliHat_nr hG_nr
    Metric.infDist Gweak (Vr : Set H) = ‖Gweak - Vr.starProjection Gweak‖ ∧
      ‖Gweak - Vr.starProjection Gweak‖ ≤
        gmtBridgeDiscrepancy lam lamtilde lamHat lamtildeHat fb fbHat
          hli_nr hliHat_nr hdisj hdisjHat * ‖Gweak‖ := by
  intro Vr _ hG_nr Gweak
  have heq : Metric.infDist Gweak (Vr : Set H) = ‖Gweak - Vr.starProjection Gweak‖ := by
    rw [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist Vr Gweak]
  exact ⟨heq, heq ▸ projErr_infDist_le hli_nr hliHat_nr hdisj hdisjHat hGhat_r⟩

/-- Economical direct-projection ROM error bound (`thm:ProjErrEco`):
`‖G - P_{V_r}[G]‖ ≤ morError G Gweak + ‖Qhat ∘ F_n^\perp - F_n ∘ Q‖ * ‖Gweak‖`. -/
theorem projErrEco_le {n r : ℕ} {lam : Fin n → ↥Ω} {lamtilde : Fin r → ↥Ω}
    {lamHat : Fin n → ↥Ωhat} {lamtildeHat : Fin r → ↥Ωhat} {fb : ↥Ω} {fbHat : ↥Ωhat}
    (hli_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec H Ω (concatTuple lam lamtilde fb) k))
    (hliHat_nr : LinearIndependent ℂ (fun k : Fin (n + r) ↦
      gmtInputVec Hhat Ωhat (concatTuple lamHat lamtildeHat fbHat) k))
    (hdisj : (gmtSubspace H Ω (extendTuple lam fb) n : Submodule ℂ H) ⊓
      (gmtSubspace H Ω (extendTuple lamtilde fb) r : Submodule ℂ H) = ⊥)
    (hdisjHat : (gmtSubspace Hhat Ωhat (extendTuple lamHat fbHat) n : Submodule ℂ Hhat) ⊓
      (gmtSubspace Hhat Ωhat (extendTuple lamtildeHat fbHat) r : Submodule ℂ Hhat) = ⊥)
    (G : H) {Ghat_r : Hhat} (hGhat_r : Ghat_r ∈
      (gmtSubspace Hhat Ωhat (extendTuple lamtildeHat fbHat) r : Submodule ℂ Hhat)) :
    let Vr := (gmtSubspace H Ω (extendTuple lamtilde fb) r : Submodule ℂ H)
    let _ : CompleteSpace Vr :=
      (gmtSubspace H Ω (extendTuple lamtilde fb) r).isClosed.completeSpace_coe
    let hG_nr := gmtSubspace_extendTuple_le_concatTuple_right lamHat lamtildeHat fbHat fbHat hGhat_r
    let Gweak := weakRom lam lamtilde lamHat lamtildeHat fb fbHat hli_nr hliHat_nr hG_nr
    morError G (Vr.starProjection G) ≤ morError G Gweak +
      gmtBridgeDiscrepancy lam lamtilde lamHat lamtildeHat fb fbHat
        hli_nr hliHat_nr hdisj hdisjHat * ‖Gweak‖ := by
  intro Vr _ hG_nr Gweak
  have hmin : ‖G - Vr.starProjection G‖ ≤ ‖G - Vr.starProjection Gweak‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, Submodule.dist_starProjection_eq_infDist Vr G]
    exact Metric.infDist_le_dist_of_mem (Submodule.starProjection_apply_mem Vr Gweak)
  have htri : ‖G - Vr.starProjection Gweak‖ ≤
      ‖G - Gweak‖ + ‖Gweak - Vr.starProjection Gweak‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (G - Gweak) (Gweak - Vr.starProjection Gweak)
  have hwp := (weakProj_attainment hli_nr hliHat_nr hdisj hdisjHat hGhat_r).2
  rw [morError_def, morError_def]
  linarith

end ProjectionErrorBounds

end Papers.arxiv_2610_28224
