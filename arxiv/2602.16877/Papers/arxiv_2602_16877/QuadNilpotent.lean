module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmett Lennen, "Dimension bounds for
   relative character varieties on the projective line with three punctures $G=GL(r), O(r),
   Sp(r)$", arXiv:2602.16877, https://arxiv.org/abs/2602.16877. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.BilinearForm.Adjoint
public import Papers.arxiv_2602_16877.EndCentralizer
public import Papers.arxiv_2602_16877.QuadDefs
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Kraft–Procesi Nilpotent Skew-Adjoint Centralizer Dimension

This module proves the Kraft–Procesi centralizer dimension formula for nilpotent skew-adjoint
endomorphisms of a nondegenerate $\varepsilon$-symmetric complex bilinear form
($\varepsilon = \pm 1$), by computing the trace of the adjoint involution $-\mathrm{leftAdjoint}$
on the full endomorphism centralizer via orthogonal block splitting into single cyclic blocks and
paired cyclic blocks.

## Main declarations

* `Papers.arxiv_2602_16877.trace_conj_eq`: invariance of `LinearMap.trace` under conjugation by
  a linear equivalence.
* `Papers.arxiv_2602_16877.trace_pi_eq_sum`: trace on a finite product space equals the sum of
  its diagonal block traces.
* `Papers.arxiv_2602_16877.two_mul_finrank_bilinSkewCentralizer_eq_trace`: reduction of
  $2 \dim \mathfrak{z}_{\mathfrak{g}(B)}(f)$ to the trace of $-\mathrm{leftAdjoint}$ on the full
  endomorphism centralizer.
* `Papers.arxiv_2602_16877.two_mul_finrank_bilinSkewCentralizer_nilpotent`: Kraft–Procesi
  dimension formula for the $B$-skew-adjoint centralizer of a nilpotent $B$-skew-adjoint operator.

## Source correspondence

* `sec/2_minchar.tex` (nilpotent skew-adjoint centralizer dimension underlying the classical
  centralizer / conjugacy-class dimension formula in Simpson's Proposition 2.5)
* Formalized against `arXiv:2602.16877` (2026-02-18).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_16877

section NilpotentKraftProcesi

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Conjugation by a linear equivalence preserves `LinearMap.trace`. -/
theorem trace_conj_eq {A B' : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B'] [Module ℂ B'] [FiniteDimensional ℂ B'] (φ : A ≃ₗ[ℂ] B')
    (f : Module.End ℂ B') : LinearMap.trace ℂ A (φ.symm.conj f) = LinearMap.trace ℂ B' f := by
  change LinearMap.trace ℂ _ ((φ.symm.toLinearMap ∘ₗ f) ∘ₗ φ.toLinearMap) = _
  rw [LinearMap.trace_comp_comm', ← LinearMap.comp_assoc,
    show φ.toLinearMap ∘ₗ φ.symm.toLinearMap = LinearMap.id by ext; simp, LinearMap.id_comp]

/-- Trace on a finite product space is the sum of its diagonal block traces. -/
theorem trace_pi_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    [∀ i, FiniteDimensional ℂ (M i)] (f : Module.End ℂ (∀ i, M i)) :
    LinearMap.trace ℂ (∀ i, M i) f =
      ∑ i : ι, LinearMap.trace ℂ (M i) (LinearMap.proj i ∘ₗ f ∘ₗ LinearMap.single ℂ M i) := by
  let b (i : ι) := Module.finBasis ℂ (M i)
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basis b), Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_eq_matrix_trace ℂ (b i), Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.diag_apply, Pi.basis_apply, Pi.basis_repr, LinearMap.toMatrix_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply]

/-- Whenever `-B.leftAdjoint` stabilizes `Subalgebra.centralizer ℂ {f}`, twice the dimension of
`bilinSkewCentralizer B f` equals `finrank (centralizer ℂ {f})` plus the trace of `-B.leftAdjoint`
on `centralizer ℂ {f}`. -/
theorem two_mul_finrank_bilinSkewCentralizer_eq_trace [FiniteDimensional ℂ V] {ε : ℤˣ}
    (B : LinearMap.BilinForm ℂ V) [B.IsPerfPair]
    (hsym : ∀ x y, B y x = (ε : ℂ) * B x y) (f : Module.End ℂ V)
    (hstab : ∀ X ∈ (Subalgebra.centralizer ℂ {f}).toSubmodule,
      (-B.leftAdjoint) X ∈ (Subalgebra.centralizer ℂ {f}).toSubmodule) :
    2 * (Module.finrank ℂ (bilinSkewCentralizer B f) : ℂ) =
      (Module.finrank ℂ (Subalgebra.centralizer ℂ {f}) : ℂ) +
        LinearMap.trace ℂ _ ((-B.leftAdjoint).restrict hstab) := by
  let τ := (-B.leftAdjoint).restrict hstab
  have hτ2 : τ ^ 2 = 1 := by
    ext X x
    simp only [sq, τ, mul_apply_eq_comp, LinearMap.restrict_apply, LinearMap.neg_apply, map_neg,
      neg_neg, one_apply_eq_self]
    exact congrArg (fun k : Module.End ℂ V => k x)
      (LinearMap.BilinForm.leftAdjoint_leftAdjoint_of_isSymm_or_isSkewSymm
        (bilin_isSymm_or_isSkewSymm_of_epsSymm hsym) X.1)
  have hker : LinearMap.ker (τ - 1) ≃ₗ[ℂ] bilinSkewCentralizer B f :=
    { toFun := fun ⟨⟨X, hX⟩, hk⟩ =>
        ⟨X, (mem_bilinSkewCentralizer_iff B f X).mpr ⟨by
          have hL : B.leftAdjoint X = -X := neg_eq_iff_eq_neg.mp <| by
            simpa [τ] using congrArg Subtype.val (sub_eq_zero.mp (LinearMap.mem_ker.mp hk))
          intro x y; have h1 := LinearMap.BilinForm.eq_leftAdjoint_iff.mp hL.symm x y
          simp only [LinearMap.neg_apply, map_neg] at h1; linear_combination -h1, hX f rfl⟩⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      invFun := fun ⟨X, hX⟩ =>
        ⟨⟨X, fun h hh => by
            rw [Set.mem_singleton_iff] at hh; rw [hh]
            exact ((mem_bilinSkewCentralizer_iff B f X).mp hX).2⟩,
          LinearMap.mem_ker.mpr (Subtype.ext <| by
            change -B.leftAdjoint X - X = 0
            have hL : -X = B.leftAdjoint X :=
              LinearMap.BilinForm.eq_leftAdjoint_iff.mpr fun x y => by
                simp only [LinearMap.neg_apply, map_neg]
                linear_combination -(((mem_bilinSkewCentralizer_iff B f X).mp hX).1 x y)
            rw [← hL, neg_neg, sub_self])⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have htr := two_mul_finrank_ker_sub_one_eq_trace τ hτ2
  rwa [hker.finrank_eq] at htr

/-- Helper: `-B.leftAdjoint` preserves `Subalgebra.centralizer ℂ {N}` when `N` is
$B$-skew-adjoint. -/
private theorem neg_leftAdjoint_mem_centralizer
    {B : LinearMap.BilinForm ℂ V} [B.IsPerfPair] {N X : Module.End ℂ V}
    (hN : N ∈ B.skewAdjointSubmodule) (hX : X ∈ (Subalgebra.centralizer ℂ {N}).toSubmodule) :
    (-B.leftAdjoint) X ∈ (Subalgebra.centralizer ℂ {N}).toSubmodule := by
  have hNadj : B.leftAdjoint N = -N := by
    rw [eq_comm, LinearMap.BilinForm.eq_leftAdjoint_iff]; intro x y
    simp only [LinearMap.neg_apply, map_neg]
    linear_combination -((mem_skewAdjointSubmodule_iff B N).mp hN x y)
  intro f hf; rw [Set.mem_singleton_iff] at hf; rw [hf]
  have h1 := congrArg B.leftAdjoint (hX N rfl)
  rw [B.leftAdjoint_mul, B.leftAdjoint_mul, hNadj] at h1
  simp only [LinearMap.neg_apply, mul_neg, neg_mul] at h1 ⊢; exact h1.symm

/-- Helper: the involution `-B.leftAdjoint` restricted to
`(Subalgebra.centralizer ℂ {N}).toSubmodule`. -/
private noncomputable def negAdjOnCent
    (B : LinearMap.BilinForm ℂ V) [B.IsPerfPair] {N : Module.End ℂ V}
    (hN : N ∈ B.skewAdjointSubmodule) :
    Module.End ℂ (Subalgebra.centralizer ℂ {N}).toSubmodule :=
  (-B.leftAdjoint).restrict (fun _ hX => neg_leftAdjoint_mem_centralizer hN hX)

/-- Helper: trace of `-B.leftAdjoint` on the `+1`-eigenspace `Ep` of conjugation by `J` splits as
the sum of traces on `U` and `W`. -/
private theorem trace_negAdjOnCent_split_Ep [FiniteDimensional ℂ V]
    (B : LinearMap.BilinForm ℂ V) [B.IsPerfPair]
    {N : Module.End ℂ V} (hN : N ∈ B.skewAdjointSubmodule)
    (U W : Submodule ℂ V) (e : (U × W) ≃ₗ[ℂ] V)
    (hB_e : ∀ p q : U × W, B (e p) (e q) = B p.1 q.1 + B p.2 q.2)
    (hU : ∀ x ∈ U, N x ∈ U) [(B.restrict U).IsPerfPair]
    (hW : ∀ x ∈ W, N x ∈ W) [(B.restrict W).IsPerfPair]
    (heN : N = e.conj (LinearMap.prodMap (N.restrict hU) (N.restrict hW)))
    (J : Module.End ℂ V) (hJ_e : ∀ (u : U) (w : W), J (e (u, w)) = e (u, -w))
    (hJ2 : J * J = 1)
    (Ep : Submodule ℂ (Subalgebra.centralizer ℂ {N}).toSubmodule)
    (hEp : ∀ X : (Subalgebra.centralizer ℂ {N}).toSubmodule, X ∈ Ep ↔ J * X.1 * J = X.1)
    (hτp : ∀ X ∈ Ep, negAdjOnCent B hN X ∈ Ep) :
    LinearMap.trace ℂ Ep ((negAdjOnCent B hN).restrict hτp) =
      LinearMap.trace ℂ _ (negAdjOnCent (B.restrict U) (N := N.restrict hU)
          (restrict_mem_skewAdjointSubmodule hN hU)) +
        LinearMap.trace ℂ _ (negAdjOnCent (B.restrict W) (N := N.restrict hW)
          (restrict_mem_skewAdjointSubmodule hN hW)) := by
  let NU : Module.End ℂ U := N.restrict hU; let NW : Module.End ℂ W := N.restrict hW
  let τV := negAdjOnCent B hN
  let τU := negAdjOnCent (B.restrict U) (N := NU) (restrict_mem_skewAdjointSubmodule hN hU)
  let τW := negAdjOnCent (B.restrict W) (N := NW) (restrict_mem_skewAdjointSubmodule hN hW)
  have hNe (u : U) (w : W) : N (e (u, w)) = e (NU u, NW w) := by
    rw [heN, LinearEquiv.conj_apply_apply, e.symm_apply_apply]; rfl
  let ψMap : ((Subalgebra.centralizer ℂ {NU}).toSubmodule ×
      (Subalgebra.centralizer ℂ {NW}).toSubmodule) →ₗ[ℂ] Ep :=
    { toFun := fun ⟨A, D⟩ =>
        ⟨⟨e.conj (LinearMap.prodMap A.1 D.1), fun f hf => by
            rw [Set.mem_singleton_iff] at hf; rw [hf]; refine LinearMap.ext fun x => ?_
            obtain ⟨⟨u, w⟩, rfl⟩ := e.surjective x
            simp only [mul_apply_eq_comp, LinearEquiv.conj_apply_apply, e.symm_apply_apply,
              LinearMap.prodMap_apply, hNe]
            exact congrArg e (Prod.ext (congrArg (fun k : Module.End ℂ U => k u) (A.2 NU rfl))
              (congrArg (fun k : Module.End ℂ W => k w) (D.2 NW rfl)))⟩,
         (hEp _).mpr <| LinearMap.ext fun x => by
           obtain ⟨⟨u, w⟩, rfl⟩ := e.surjective x
           simp only [mul_apply_eq_comp, hJ_e, LinearEquiv.conj_apply_apply, e.symm_apply_apply,
             LinearMap.prodMap_apply, map_neg, neg_neg]⟩
      map_add' := fun _ _ => Subtype.ext <| Subtype.ext <| by
        change e.conj _ = e.conj _ + e.conj _; rw [← map_add]; congr 1
      map_smul' := fun _ _ => Subtype.ext <| Subtype.ext <| by
        change e.conj _ = _ • e.conj _; rw [← map_smul]; congr 1 }
  have hψ_bij : Function.Bijective ψMap := by
    refine ⟨(injective_iff_map_eq_zero ψMap).mpr fun ⟨A, D⟩ h => ?_, fun ⟨X, hX⟩ => ?_⟩
    · have h0 : e.conj (LinearMap.prodMap A.1 D.1) = 0 := congrArg (fun y => y.1.1) h
      refine Prod.ext (Subtype.ext <| LinearMap.ext fun u => ?_)
        (Subtype.ext <| LinearMap.ext fun w => ?_)
      · simpa [LinearEquiv.conj_apply] using
          congrArg (fun k : Module.End ℂ V => (e.symm (k (e (u, 0)))).1) h0
      · simpa [LinearEquiv.conj_apply] using
          congrArg (fun k : Module.End ℂ V => (e.symm (k (e (0, w)))).2) h0
    · let M := e.symm.conj X.1
      have hJX : J * X.1 = X.1 * J := by
        calc J * X.1 = (J * X.1 * J) * J := by rw [mul_assoc, hJ2, mul_one]
          _ = X.1 * J := by rw [(hEp X).mp hX]
      have hM_J_apply (u : U) (w : W) : ((M (u, w)).1, -(M (u, w)).2) = M (u, -w) := by
        have h := congrArg (fun k : Module.End ℂ V => e.symm (k (e (u, w)))) hJX
        simp only [mul_apply_eq_comp, hJ_e] at h
        have hL : e.symm (J (X.1 (e (u, w)))) = ((M (u, w)).1, -(M (u, w)).2) := by
          conv_lhs => rw [← e.apply_symm_apply (X.1 (e (u, w)))]
          change e.symm (J (e ((M (u, w)).1, (M (u, w)).2))) = _
          rw [hJ_e, e.symm_apply_apply]
        exact hL.symm.trans h
      have hM_u (u : U) : (M (u, 0)).2 = 0 := by
        have h1 : -(M (u, 0)).2 = (M (u, 0)).2 := by
          simpa using congrArg Prod.snd (hM_J_apply u 0)
        have h2 : (2 : ℂ) • (M (u, 0)).2 = 0 := by
          rw [two_smul]
          exact (congrArg (· + (M (u, 0)).2) h1.symm).trans (neg_add_cancel _)
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      have hM_w (w : W) : (M (0, w)).1 = 0 := by
        have h1 : (M (0, w)).1 = -(M (0, w)).1 := by
          have h := congrArg Prod.fst (hM_J_apply 0 w)
          rw [show ((0 : U), -w) = -((0 : U), w) by simp, map_neg, Prod.fst_neg] at h
          exact h
        have h2 : (2 : ℂ) • (M (0, w)).1 = 0 := by
          rw [two_smul]
          exact (congrArg (· + (M (0, w)).1) h1).trans (neg_add_cancel _)
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      have hMN_apply (u : U) (w : W) :
          (NU (M (u, w)).1, NW (M (u, w)).2) = M (NU u, NW w) := by
        have h := congrArg (fun k : Module.End ℂ V => e.symm (k (e (u, w)))) (X.2 N rfl)
        simp only [mul_apply_eq_comp, hNe] at h
        have hL : e.symm (N (X.1 (e (u, w)))) = (NU (M (u, w)).1, NW (M (u, w)).2) := by
          conv_lhs => rw [← e.apply_symm_apply (X.1 (e (u, w)))]
          change e.symm (N (e ((M (u, w)).1, (M (u, w)).2))) = _
          rw [hNe, e.symm_apply_apply]
        exact hL.symm.trans h
      refine ⟨(⟨LinearMap.fst ℂ U W ∘ₗ M ∘ₗ LinearMap.inl ℂ U W, fun f hf => by
          rw [Set.mem_singleton_iff] at hf; rw [hf]; refine LinearMap.ext fun u => ?_
          simpa using congrArg Prod.fst (hMN_apply u 0)⟩,
        ⟨LinearMap.snd ℂ U W ∘ₗ M ∘ₗ LinearMap.inr ℂ U W, fun f hf => by
          rw [Set.mem_singleton_iff] at hf; rw [hf]; refine LinearMap.ext fun w => ?_
          simpa using congrArg Prod.snd (hMN_apply 0 w)⟩),
        Subtype.ext <| Subtype.ext <| LinearMap.ext fun x => ?_⟩
      obtain ⟨⟨u, w⟩, rfl⟩ := e.surjective x; apply e.symm.injective
      change e.symm (e (LinearMap.prodMap (LinearMap.fst ℂ U W ∘ₗ M ∘ₗ LinearMap.inl ℂ U W)
        (LinearMap.snd ℂ U W ∘ₗ M ∘ₗ LinearMap.inr ℂ U W) (e.symm (e (u, w))))) = M (u, w)
      rw [e.symm_apply_apply, e.symm_apply_apply]
      change ((M (u, 0)).1, (M (0, w)).2) = M (u, w)
      rw [show (u, w) = (u, 0) + (0, w) by simp, map_add]; ext <;> simp [hM_u, hM_w]
  let ψ := LinearEquiv.ofBijective ψMap hψ_bij
  have hψ_τ : ψ.symm.conj (τV.restrict hτp) = LinearMap.prodMap τU τW :=
    LinearMap.ext fun ⟨A, D⟩ => ψ.injective <| Subtype.ext <| Subtype.ext <| by
      rw [LinearEquiv.conj_apply_apply, ψ.apply_symm_apply]
      change -B.leftAdjoint (e.conj (LinearMap.prodMap A.1 D.1)) =
        e.conj (LinearMap.prodMap (τU A).1 (τW D).1)
      rw [neg_eq_iff_eq_neg, eq_comm, LinearMap.BilinForm.eq_leftAdjoint_iff]; intro x y
      obtain ⟨⟨u₁, w₁⟩, rfl⟩ := e.surjective x; obtain ⟨⟨u₂, w₂⟩, rfl⟩ := e.surjective y
      simp only [LinearMap.neg_apply, LinearMap.BilinForm.neg_left, LinearEquiv.conj_apply_apply,
        e.symm_apply_apply, LinearMap.prodMap_apply, hB_e]
      have h1 : B ((τU A).1 u₁) u₂ = -B u₁ (A.1 u₂) := by
        change (B.restrict U) ((-(B.restrict U).leftAdjoint A.1) u₁) u₂ =
          -(B.restrict U) u₁ (A.1 u₂)
        rw [LinearMap.neg_apply, LinearMap.BilinForm.neg_left,
          LinearMap.BilinForm.apply_leftAdjoint_left]
      have h2 : B ((τW D).1 w₁) w₂ = -B w₁ (D.1 w₂) := by
        change (B.restrict W) ((-(B.restrict W).leftAdjoint D.1) w₁) w₂ =
          -(B.restrict W) w₁ (D.1 w₂)
        rw [LinearMap.neg_apply, LinearMap.BilinForm.neg_left,
          LinearMap.BilinForm.apply_leftAdjoint_left]
      rw [h1, h2]; ring
  rw [← trace_conj_eq ψ (τV.restrict hτp), hψ_τ, LinearMap.trace_prodMap']

/-- Helper: trace of `-B.leftAdjoint` on `Subalgebra.centralizer ℂ {N}` splits additively over a
`B`-orthogonal, `N`-invariant direct sum `V = U ⊕ U^⊥`. -/
private theorem trace_negAdjOnCent_split [FiniteDimensional ℂ V]
    {ε : ℤˣ} (B : LinearMap.BilinForm ℂ V) [B.IsPerfPair]
    (hsym : ∀ x y, B y x = (ε : ℂ) * B x y)
    {N : Module.End ℂ V} (hN : N ∈ B.skewAdjointSubmodule)
    (U : Submodule ℂ V) (hU : ∀ x ∈ U, N x ∈ U) [(B.restrict U).IsPerfPair]
    (hW : ∀ x ∈ B.orthogonal U, N x ∈ B.orthogonal U)
    [(B.restrict (B.orthogonal U)).IsPerfPair] :
    LinearMap.trace ℂ _ (negAdjOnCent B hN) =
      LinearMap.trace ℂ _ (negAdjOnCent (B.restrict U) (N := N.restrict hU)
          (restrict_mem_skewAdjointSubmodule hN hU)) +
        LinearMap.trace ℂ _ (negAdjOnCent (B.restrict (B.orthogonal U)) (N := N.restrict hW)
          (restrict_mem_skewAdjointSubmodule hN hW)) := by
  set W := B.orthogonal U; have hrefl : B.IsRefl := bilin_isRefl_of_epsSymm hsym
  have hBU : (B.restrict U).Nondegenerate :=
    (LinearMap.BilinForm.isPerfPair_iff_nondegenerate (B := B.restrict U)).mp inferInstance
  let e : (U × W) ≃ₗ[ℂ] V :=
    Submodule.prodEquivOfIsCompl U W (B.isCompl_orthogonal_of_restrict_nondegenerate hrefl hBU)
  let NU : Module.End ℂ U := N.restrict hU; let NW : Module.End ℂ W := N.restrict hW
  have hB_UW (u : U) (w : W) : B u w = 0 := w.2 u u.2
  have hB_e (p q : U × W) : B (e p) (e q) = B p.1 q.1 + B p.2 q.2 := by
    change B ((p.1 : V) + (p.2 : V)) ((q.1 : V) + (q.2 : V)) = _
    rw [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right, LinearMap.BilinForm.add_right,
      hB_UW, hrefl _ _ (hB_UW q.1 p.2), add_zero, zero_add]
  have heN : N = e.conj (LinearMap.prodMap NU NW) := LinearMap.ext fun x => by
    obtain ⟨⟨u, w⟩, rfl⟩ := e.surjective x
    change N ((u : V) + (w : V)) = e (LinearMap.prodMap NU NW (e.symm (e (u, w))))
    rw [e.symm_apply_apply, map_add]; rfl
  let J : Module.End ℂ V := e.conj (LinearMap.prodMap (1 : Module.End ℂ U) (-1 : Module.End ℂ W))
  have hJ_e (u : U) (w : W) : J (e (u, w)) = e (u, -w) := by
    change e (LinearMap.prodMap 1 (-1) (e.symm (e (u, w)))) = _; rw [e.symm_apply_apply]; rfl
  have hJ2 : J * J = 1 := LinearMap.ext fun x => by
    obtain ⟨⟨u, w⟩, rfl⟩ := e.surjective x; simp [mul_apply_eq_comp, hJ_e]
  have hJN : N * J = J * N := LinearMap.ext fun x => by
    obtain ⟨⟨u, w⟩, rfl⟩ := e.surjective x
    have hNe (u' : U) (w' : W) : N (e (u', w')) = e (NU u', NW w') := map_add N u'.1 w'.1
    simp [mul_apply_eq_comp, hJ_e, hNe]
  have hJadj : B.leftAdjoint J = J := by
    rw [eq_comm, LinearMap.BilinForm.eq_leftAdjoint_iff]; intro x y
    obtain ⟨⟨u₁, w₁⟩, rfl⟩ := e.surjective x; obtain ⟨⟨u₂, w₂⟩, rfl⟩ := e.surjective y
    rw [hJ_e, hJ_e, hB_e, hB_e]; simp
  let C := (Subalgebra.centralizer ℂ {N}).toSubmodule; let τV := negAdjOnCent B hN
  let σ : Module.End ℂ C :=
    { toFun := fun X => ⟨J * X.1 * J, fun f hf => by
        rw [Set.mem_singleton_iff] at hf; rw [hf]
        calc N * (J * X.1 * J) = (N * J) * X.1 * J := by simp only [mul_assoc]
          _ = J * (N * X.1) * J := by rw [hJN]; simp only [mul_assoc]
          _ = J * X.1 * (N * J) := by rw [X.2 N rfl]; simp only [mul_assoc]
          _ = J * X.1 * J * N := by rw [hJN]; simp only [mul_assoc]⟩
      map_add' := fun _ _ => Subtype.ext (by simp [mul_add, add_mul])
      map_smul' := fun _ _ => Subtype.ext (by simp) }
  have hσ2 : σ * σ = 1 := LinearMap.ext fun X => Subtype.ext <| by
    change J * (J * X.1 * J) * J = X.1
    calc J * (J * X.1 * J) * J = (J * J) * X.1 * (J * J) := by simp only [mul_assoc]
      _ = X.1 := by rw [hJ2, one_mul, mul_one]
  have hτσ : τV * σ = σ * τV := LinearMap.ext fun X => Subtype.ext <| by
    change -B.leftAdjoint (J * X.1 * J) = J * (-B.leftAdjoint X.1) * J
    rw [B.leftAdjoint_mul, B.leftAdjoint_mul, hJadj, mul_neg, neg_mul, mul_assoc]
  let Ep := LinearMap.ker (σ - 1); let Em := LinearMap.ker (σ + 1)
  have hEp (X : C) : X ∈ Ep ↔ σ X = X := by rw [LinearMap.mem_ker]; simp [sub_eq_zero]
  have hEm (X : C) : X ∈ Em ↔ σ X = -X := by rw [LinearMap.mem_ker]; simp [add_eq_zero_iff_eq_neg]
  have hcomplE : IsCompl Ep Em := by
    refine ⟨Submodule.disjoint_def.mpr fun X hp hm => ?_,
      codisjoint_iff.mpr (eq_top_iff.mpr fun X _ => ?_)⟩
    · have h2X : (2 : ℂ) • X = 0 := by
        rw [two_smul]
        calc X + X = σ X + X := by rw [(hEp X).mp hp]
          _ = -X + X := by rw [(hEm X).mp hm]
          _ = 0 := neg_add_cancel X
      exact (smul_eq_zero.mp h2X).resolve_left (by norm_num)
    · have hσX : σ (σ X) = X := congrArg (fun k : Module.End ℂ C => k X) hσ2
      have hsum : (2⁻¹ : ℂ) • (X + σ X) + (2⁻¹ : ℂ) • (X - σ X) = X := by
        rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ X, smul_smul]; norm_num
      exact hsum ▸ Submodule.add_mem_sup
        ((hEp _).mpr (by rw [map_smul, map_add, hσX, add_comm]))
        ((hEm _).mpr (by rw [map_smul, map_sub, hσX, ← smul_neg, neg_sub]))
  have hτp : ∀ X ∈ Ep, τV X ∈ Ep := fun X hX => (hEp _).mpr <| by
    rw [← mul_apply_eq_comp, ← hτσ, mul_apply_eq_comp, (hEp X).mp hX]
  have hτm : ∀ X ∈ Em, τV X ∈ Em := fun X hX => (hEm _).mpr <| by
    rw [← mul_apply_eq_comp, ← hτσ, mul_apply_eq_comp, (hEm X).mp hX, map_neg]
  let eE : (Ep × Em) ≃ₗ[ℂ] C := Submodule.prodEquivOfIsCompl Ep Em hcomplE
  have htr_split : LinearMap.trace ℂ C τV =
      LinearMap.trace ℂ Ep (τV.restrict hτp) + LinearMap.trace ℂ Em (τV.restrict hτm) := by
    rw [← trace_conj_eq eE τV,
      show eE.symm.conj τV = LinearMap.prodMap (τV.restrict hτp) (τV.restrict hτm) from
        LinearMap.ext fun ⟨p, m⟩ => eE.injective <| by
          change eE (eE.symm (τV ((p : C) + (m : C)))) =
            (τV.restrict hτp p : C) + (τV.restrict hτm m : C)
          rw [eE.apply_symm_apply, map_add]; rfl, LinearMap.trace_prodMap']
  have htr_m : LinearMap.trace ℂ Em (τV.restrict hτm) = 0 := by
    let K : Module.End ℂ Em :=
      { toFun := fun ⟨⟨X, hX⟩, hm⟩ =>
          ⟨⟨J * X, fun f hf => by
              rw [Set.mem_singleton_iff] at hf
              rw [hf, ← mul_assoc, hJN, mul_assoc, hX N rfl, mul_assoc]⟩,
           (hEm _).mpr <| Subtype.ext <| by
             have hJem : J * X * J = -X := congrArg Subtype.val ((hEm _).mp hm)
             change J * (J * X) * J = -(J * X); rw [mul_assoc, hJem, mul_neg]⟩
        map_add' := fun _ _ => Subtype.ext (Subtype.ext (mul_add J _ _))
        map_smul' := fun _ _ => Subtype.ext (Subtype.ext (mul_smul_comm _ J _)) }
    have hK2 : K * K = 1 := LinearMap.ext fun ⟨⟨X, _⟩, _⟩ => Subtype.ext <| Subtype.ext <| by
      change J * (J * X) = X; rw [← mul_assoc, hJ2, one_mul]
    have hKτK : K * (τV.restrict hτm) * K = -(τV.restrict hτm) :=
      LinearMap.ext fun ⟨Y, hYm⟩ => Subtype.ext <| Subtype.ext <| by
        have hτY : J * (τV Y).1 * J = -(τV Y).1 := congrArg Subtype.val ((hEm _).mp (hτm Y hYm))
        change J * (-B.leftAdjoint (J * Y.1)) = -(τV Y).1
        rw [B.leftAdjoint_mul, hJadj, ← neg_mul, ← mul_assoc]; exact hτY
    have htrK : LinearMap.trace ℂ Em (K * (τV.restrict hτm) * K) =
        LinearMap.trace ℂ Em (τV.restrict hτm) := by
      rw [show K * τV.restrict hτm * K = (K ∘ₗ τV.restrict hτm) ∘ₗ K from rfl,
        LinearMap.trace_comp_comm', ← LinearMap.comp_assoc,
        show K ∘ₗ K = LinearMap.id from hK2, LinearMap.id_comp]
    rw [hKτK, map_neg] at htrK
    exact (mul_eq_zero.mp (by linear_combination -htrK : (2 : ℂ) * _ = 0)).resolve_left
      (by norm_num)
  rw [htr_split, htr_m, add_zero]
  exact trace_negAdjOnCent_split_Ep B hN U W e hB_e hU hW heN J hJ_e hJ2 Ep
    (fun X => (hEp X).trans ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩) hτp

/-- Helper: trace of `-B.leftAdjoint` on the centralizer of a single cyclic nilpotent block of
size `d > 0` equals `-(d % 2)`. -/
private theorem trace_negAdjOnCent_single_block
    {B : LinearMap.BilinForm ℂ V} [B.IsPerfPair]
    {N : Module.End ℂ V} (hNskew : N ∈ B.skewAdjointSubmodule)
    {d : ℕ} (hd : 0 < d) (b : Module.Basis (Fin d) ℂ V)
    (hb : ∀ k : Fin d, b k = (N ^ (k : ℕ)) (b ⟨0, hd⟩)) :
    LinearMap.trace ℂ _ (negAdjOnCent B hNskew) = -((d % 2 : ℕ) : ℂ) := by
  let τ := negAdjOnCent B hNskew
  have hNadj : B.leftAdjoint N = -N := by
    rw [eq_comm, LinearMap.BilinForm.eq_leftAdjoint_iff]; intro x y
    simp only [LinearMap.neg_apply, map_neg]
    linear_combination -((mem_skewAdjointSubmodule_iff B N).mp hNskew x y)
  have hpow_adj (k : ℕ) : B.leftAdjoint (N ^ k) = (-1 : ℂ) ^ k • (N ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      conv_lhs => rw [pow_succ']
      rw [B.leftAdjoint_mul, hNadj, ih, smul_mul_assoc, mul_neg, smul_neg, ← neg_smul,
        ← pow_succ N k, pow_succ (-1 : ℂ) k, mul_neg, mul_one, neg_smul]
  let v₀ : V := b ⟨0, hd⟩; have hbv₀ (k : Fin d) : (N ^ (k : ℕ)) v₀ = b k := (hb k).symm
  let eC : (Subalgebra.centralizer ℂ {N}).toSubmodule ≃ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun f k => b.repr (f.1 v₀) k
      map_add' := fun _ _ => by ext k; simp
      map_smul' := fun _ _ => by ext k; simp
      invFun := fun a => ⟨∑ k : Fin d, a k • N ^ (k : ℕ), Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ fun f hf => by
          rw [Set.mem_singleton_iff] at hf; rw [hf]
          exact (Commute.pow_right (Commute.refl N) _).eq⟩
      left_inv := fun f => Subtype.ext <| b.ext fun j => by
        have hcomm := (Commute.pow_right (f.2 N rfl).symm j.1).eq
        have hj : f.1 (b j) = (N ^ j.1) (f.1 v₀) := by
          rw [hb j, ← mul_apply_eq_comp, hcomm, mul_apply_eq_comp]
        have hsum_v₀ : (∑ k : Fin d, b.repr (f.1 v₀) k • N ^ (k : ℕ)) v₀ = f.1 v₀ := by
          rw [LinearMap.sum_apply]; simp_rw [LinearMap.smul_apply, hbv₀]; exact b.sum_repr (f.1 v₀)
        have hrhs : (∑ k : Fin d, b.repr (f.1 v₀) k • N ^ (k : ℕ)) (b j) =
            (N ^ j.1) ((∑ k : Fin d, b.repr (f.1 v₀) k • N ^ (k : ℕ)) v₀) := by
          rw [hb j, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [LinearMap.smul_apply, map_smul]; congr 1
          rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_add, ← pow_add, add_comm]
        rw [hrhs, hsum_v₀, ← hj]
      right_inv := fun a => by
        ext k; change b.repr ((∑ j : Fin d, a j • N ^ (j : ℕ)) v₀) k = a k
        rw [LinearMap.sum_apply]; simp_rw [LinearMap.smul_apply, hbv₀]
        rw [map_sum, Finset.sum_apply', Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
            Finsupp.single_eq_of_ne hjk.symm, mul_zero]
        · intro h; exact (h (Finset.mem_univ k)).elim }
  let c := (Pi.basisFun ℂ (Fin d)).map eC.symm
  have hτc (k : Fin d) : τ (c k) = (-1 : ℂ) ^ (k.1 + 1) • c k := by
    have hc_val : (c k).1 = N ^ (k : ℕ) := by
      change (∑ j : Fin d, (Pi.basisFun ℂ (Fin d) k) j • N ^ (j : ℕ)) = N ^ (k : ℕ)
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Pi.basisFun_apply, hjk]
      · intro h; exact (h (Finset.mem_univ k)).elim
    ext1; change -B.leftAdjoint (c k).1 = (-1 : ℂ) ^ (k.1 + 1) • (c k).1
    rw [hc_val, hpow_adj k.1, pow_succ, ← neg_smul]; simp
  change LinearMap.trace ℂ _ τ = _
  rw [LinearMap.trace_eq_matrix_trace ℂ c, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, hτc, map_smul, Module.Basis.repr_self,
    Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  rw [show ∑ k : Fin d, (-1 : ℂ) ^ ((k : ℕ) + 1) = -∑ k ∈ Finset.range d, (-1 : ℂ) ^ k by
      rw [← Finset.sum_range (fun k => (-1 : ℂ) ^ (k + 1)), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring,
    show ∑ k ∈ Finset.range d, (-1 : ℂ) ^ k = ((d % 2 : ℕ) : ℂ) by
      have h := congrArg (Int.cast (R := ℂ)) (sum_range_neg_one_pow_int d); push_cast at h; exact h]

/-- Helper: trace of `-B.leftAdjoint` on the centralizer of a paired cyclic nilpotent block of
size `d + d` with skew-symmetric top pairing `B_d` equals `2 * (d % 2)`. -/
private theorem trace_negAdjOnCent_double_block [FiniteDimensional ℂ V]
    {B : LinearMap.BilinForm ℂ V} [B.IsPerfPair]
    {N : Module.End ℂ V} (hNskew : N ∈ B.skewAdjointSubmodule)
    {d : ℕ} (hd : 0 < d) (hNd : N ^ d = 0)
    (hBd_skew : ∀ x y : V, B y ((N ^ (d - 1)) x) = -B x ((N ^ (d - 1)) y))
    (b : Module.Basis (Fin 2 × Fin d) ℂ V)
    (hb : ∀ (α : Fin 2) (k : Fin d), b (α, k) = (N ^ (k : ℕ)) (b (α, ⟨0, hd⟩)))
    (hc : B (b (0, ⟨0, hd⟩)) ((N ^ (d - 1)) (b (1, ⟨0, hd⟩))) ≠ 0) :
    LinearMap.trace ℂ _ (negAdjOnCent B hNskew) = 2 * ((d % 2 : ℕ) : ℂ) := by
  have hB : B.Nondegenerate :=
    (LinearMap.BilinForm.isPerfPair_iff_nondegenerate (B := B)).mp inferInstance
  let τ := negAdjOnCent B hNskew; let v : Fin 2 → V := fun α => b (α, ⟨0, hd⟩)
  have hBd_self (x : V) : B x ((N ^ (d - 1)) x) = 0 :=
    (mul_eq_zero.mp (by linear_combination hBd_skew x x : (2 : ℂ) * _ = 0)).resolve_left
      (by norm_num)
  have hNpow_b (m : ℕ) (α : Fin 2) (k : Fin d) :
      (N ^ m) (b (α, k)) = if h : k.1 + m < d then b (α, ⟨k.1 + m, h⟩) else 0 := by
    rw [hb α k, ← mul_apply_eq_comp, ← pow_add, add_comm]
    split_ifs with h
    · exact (hb α ⟨k.1 + m, h⟩).symm
    · rw [← Nat.add_sub_of_le (Nat.le_of_not_lt h), pow_add, hNd, zero_mul, LinearMap.zero_apply]
  let mkEnd (a : Fin 2 × Fin 2 × Fin d → ℂ) : Module.End ℂ V :=
    b.constr ℂ fun p => ∑ q : Fin 2 × Fin d, a (p.1, q.1, q.2) • (N ^ p.2.1) (b q)
  have hmkEnd_apply (a : Fin 2 × Fin 2 × Fin d → ℂ) (α : Fin 2) (k : Fin d) :
      mkEnd a (b (α, k)) = ∑ q : Fin 2 × Fin d, a (α, q.1, q.2) • (N ^ k.1) (b q) := by
    change (b.constr ℂ _) (b (α, k)) = _; rw [Module.Basis.constr_basis]
  have hmkEnd_comm (a : Fin 2 × Fin 2 × Fin d → ℂ) :
      mkEnd a ∈ (Subalgebra.centralizer ℂ {N}).toSubmodule := fun f hf => by
    rw [Set.mem_singleton_iff] at hf; rw [hf]; refine b.ext fun ⟨α, k⟩ => ?_
    simp only [mul_apply_eq_comp, hmkEnd_apply, map_sum, map_smul]
    rw [show N (b (α, k)) = if h : k.1 + 1 < d then b (α, ⟨k.1 + 1, h⟩) else 0 by
      simpa using hNpow_b 1 α k]
    split_ifs with hk
    · rw [hmkEnd_apply]; exact Finset.sum_congr rfl fun _ _ => by rw [pow_succ', mul_apply_eq_comp]
    · rw [map_zero]; refine Finset.sum_eq_zero fun ⟨β, m⟩ _ => ?_
      rw [← mul_apply_eq_comp, ← pow_succ', hNpow_b]
      simp only [show ¬ (m.1 + (k.1 + 1) < d) by omega, ↓reduceDIte, smul_zero]
  let eC : (Subalgebra.centralizer ℂ {N}).toSubmodule ≃ₗ[ℂ] (Fin 2 × Fin 2 × Fin d → ℂ) :=
    { toFun := fun f p => b.repr (f.1 (v p.1)) (p.2.1, p.2.2)
      map_add' := fun _ _ => by ext p; simp
      map_smul' := fun _ _ => by ext p; simp
      invFun := fun a => ⟨mkEnd a, hmkEnd_comm a⟩
      left_inv := fun f => Subtype.ext <| b.ext fun ⟨α, k⟩ => by
        let a : Fin 2 × Fin 2 × Fin d → ℂ := fun p => b.repr (f.1 (v p.1)) (p.2.1, p.2.2)
        have hcomm := (Commute.pow_right (f.2 N rfl).symm k.1).eq
        have hfk : f.1 (b (α, k)) = (N ^ k.1) (f.1 (v α)) := by
          rw [hb α k, ← mul_apply_eq_comp, hcomm, mul_apply_eq_comp]
        change mkEnd a (b (α, k)) = f.1 (b (α, k))
        rw [hmkEnd_apply a α k, hfk]
        conv_rhs => rw [← b.sum_repr (f.1 (v α)), map_sum]
        exact Finset.sum_congr rfl fun ⟨β, m⟩ _ => by rw [map_smul]
      right_inv := fun a => by
        ext ⟨α, β, m⟩; change b.repr (mkEnd a (b (α, ⟨0, hd⟩))) (β, m) = a (α, β, m)
        rw [hmkEnd_apply]; simp only [pow_zero, one_apply_eq_self, map_sum, Finset.sum_apply']
        rw [Finset.sum_eq_single (β, m)]
        · simp
        · intro q _ hq; rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
            Finsupp.single_eq_of_ne hq.symm, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim }
  let c := (Pi.basisFun ℂ (Fin 2 × Fin 2 × Fin d)).map eC.symm
  have hdiag (α β : Fin 2) (m : Fin d) :
      c.repr (τ (c (α, β, m))) (α, β, m) = if α = β then 0 else (-1 : ℂ) ^ (m : ℕ) := by
    set f := c (α, β, m); set g := τ f
    have hf_val (α' : Fin 2) (k : Fin d) :
        f.1 (b (α', k)) = if α' = α then (N ^ k.1) (b (β, m)) else 0 := by
      change mkEnd (Pi.basisFun ℂ _ (α, β, m)) (b (α', k)) = _; rw [hmkEnd_apply]
      split_ifs with hα
      · subst hα; rw [Finset.sum_eq_single (β, m)]
        · simp
        · intro ⟨γ, j⟩ _ hne
          rw [Pi.basisFun_apply, Pi.single_eq_of_ne fun h =>
            hne (Prod.ext (congrArg (fun t => t.2.1) h) (congrArg (fun t => t.2.2) h)), zero_smul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · exact Finset.sum_eq_zero fun _ _ => by simp [Pi.basisFun_apply, hα]
    have hNdm_f (x : V) : (N ^ (d - m.1)) (f.1 x) = 0 := by
      rw [← b.sum_repr x, map_sum, map_sum]; refine Finset.sum_eq_zero fun ⟨α', k⟩ _ => ?_
      rw [map_smul, map_smul, hf_val]; split_ifs
      · rw [← mul_apply_eq_comp, ← pow_add, hNpow_b]
        simp only [show ¬ (m.1 + (d - m.1 + k.1) < d) by omega, ↓reduceDIte, smul_zero]
      · simp
    have hNdm_g (x : V) : (N ^ (d - m.1)) (g.1 x) = 0 := hB.1 _ fun y => by
      have hfg : B (g.1 x) ((N ^ (d - m.1)) y) = -B x (f.1 ((N ^ (d - m.1)) y)) := by
        change B ((-B.leftAdjoint f.1) x) _ = _; simp [LinearMap.BilinForm.apply_leftAdjoint_left]
      have hcf : f.1 ((N ^ (d - m.1)) y) = (N ^ (d - m.1)) (f.1 y) :=
        congrArg (fun k : Module.End ℂ V => k y) (Commute.pow_right (f.2 N rfl).symm (d - m.1)).eq
      rw [bilin_pow_left_eq_right hNskew, hfg, hcf, hNdm_f y, LinearMap.BilinForm.zero_right,
        neg_zero, mul_zero]
    have hg_low (γ : Fin 2) (k : Fin d) (hk : k.1 < m.1) : b.repr (g.1 (v α)) (γ, k) = 0 := by
      have h0 := hNdm_g (v α); rw [← b.sum_repr (g.1 (v α)), map_sum] at h0
      have hlt : k.1 + (d - m.1) < d := by omega
      have hcoord := congrArg (fun z => b.repr z (γ, ⟨k.1 + (d - m.1), hlt⟩)) h0
      rw [map_zero, map_sum, Finset.sum_apply', Finsupp.zero_apply,
        Finset.sum_eq_single (γ, k)] at hcoord
      · simpa [hNpow_b, hlt] using hcoord
      · intro ⟨γ', j⟩ _ hne; rw [map_smul, hNpow_b]; split_ifs with hj
        · have hne' : ((γ, ⟨k.1 + (d - m.1), hlt⟩) : Fin 2 × Fin d) ≠
              (γ', ⟨j.1 + (d - m.1), hj⟩) := fun heq =>
            hne (Prod.ext (congrArg Prod.fst heq).symm (Fin.ext (Nat.add_right_cancel
              (congrArg (fun q : Fin 2 × Fin d => q.2.1) heq).symm)))
          rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
            Finsupp.single_eq_of_ne hne', mul_zero]
        · simp
      · intro h; exact (h (Finset.mem_univ (γ, k))).elim
    let β' : Fin 2 := 1 - β; let dm : Fin d := ⟨d - 1 - m.1, by omega⟩
    have hdm : dm.1 = d - 1 - m.1 := rfl; have hβ' : β' ≠ β := by fin_cases β <;> decide
    have hβ'_sym (γ : Fin 2) : γ = β ∨ γ = β' := by fin_cases β <;> fin_cases γ <;> simp [β']
    have hlhs : B (g.1 (v α)) (b (β', dm)) =
        (-1 : ℂ) ^ m.1 * b.repr (g.1 (v α)) (β, m) * B (v β) ((N ^ (d - 1)) (v β')) := by
      conv_lhs => rw [← b.sum_repr (g.1 (v α))]
      rw [LinearMap.BilinForm.sum_left, Finset.sum_eq_single (β, m)]
      · rw [LinearMap.BilinForm.smul_left, hb β m, bilin_pow_left_eq_right hNskew, hb β' dm,
          ← mul_apply_eq_comp, ← pow_add, show m.1 + dm.1 = d - 1 by omega]; ring
      · intro ⟨γ, k⟩ _ hne; rw [LinearMap.BilinForm.smul_left]
        rcases lt_trichotomy k.1 m.1 with hlt | heq | hgt
        · rw [hg_low γ k hlt, zero_mul]
        · have hkm : k = m := Fin.ext heq
          have hγ' : γ = β' := (hβ'_sym γ).resolve_left (fun h => hne (Prod.ext h hkm))
          rw [hkm, hγ', hb β' m, bilin_pow_left_eq_right hNskew, hb β' dm, ← mul_apply_eq_comp,
            ← pow_add, show m.1 + dm.1 = d - 1 by omega, hBd_self, mul_zero, mul_zero]
        · rw [hb γ k, bilin_pow_left_eq_right hNskew, hb β' dm, ← mul_apply_eq_comp, ← pow_add,
            ← Nat.add_sub_of_le (by omega : d ≤ k.1 + dm.1), pow_add, hNd, zero_mul,
            LinearMap.zero_apply, LinearMap.BilinForm.zero_right, mul_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ (β, m))).elim
    have hrhs : B (g.1 (v α)) (b (β', dm)) =
        if α = β then 0 else B (v β) ((N ^ (d - 1)) (v β')) := by
      have hgf : B (g.1 (v α)) (b (β', dm)) = -B (v α) (f.1 (b (β', dm))) := by
        change B ((-B.leftAdjoint f.1) (v α)) _ = _
        simp [LinearMap.BilinForm.apply_leftAdjoint_left]
      rw [hgf, hf_val β' dm]
      by_cases hαβ : α = β
      · simp only [hαβ, ↓reduceIte, hβ', LinearMap.BilinForm.zero_right, neg_zero]
      · have heq : β' = α := ((hβ'_sym α).resolve_left hαβ).symm
        simp only [hαβ, heq, ↓reduceIte]
        rw [hb β m, ← mul_apply_eq_comp, ← pow_add, show dm.1 + m.1 = d - 1 by omega, ← heq,
          hBd_skew (v β) (v β'), neg_neg]
    have hBd_ne : B (v β) ((N ^ (d - 1)) (v β')) ≠ 0 := by
      fin_cases β
      · exact hc
      · change B (v 1) ((N ^ (d - 1)) (v 0)) ≠ 0; rw [hBd_skew]; exact neg_ne_zero.mpr hc
    change b.repr (g.1 (v α)) (β, m) = if α = β then 0 else (-1 : ℂ) ^ (m : ℕ)
    have hcomb := hlhs.symm.trans hrhs
    split_ifs at hcomb ⊢
    · exact (mul_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_right hBd_ne)).resolve_left
        (pow_ne_zero m.1 (by norm_num))
    · have h1 := congrArg ((-1 : ℂ) ^ m.1 * ·)
        (mul_right_cancel₀ hBd_ne (hcomb.trans (one_mul _).symm))
      rwa [← mul_assoc, ← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, one_mul,
        mul_one] at h1
  change LinearMap.trace ℂ _ τ = _
  rw [LinearMap.trace_eq_matrix_trace ℂ c, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, hdiag]; rw [Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide, Finset.sum_const_zero, zero_add, add_zero]
  rw [← two_mul, ← Finset.sum_range (fun k => (-1 : ℂ) ^ k),
    show ∑ k ∈ Finset.range d, (-1 : ℂ) ^ k = ((d % 2 : ℕ) : ℂ) by
      have h := congrArg (Int.cast (R := ℂ)) (sum_range_neg_one_pow_int d); push_cast at h; exact h]

/-- Helper: cyclic `N`-invariance of `span (range vec)` where `vec (ι, k) = (N ^ k.1) (seed ι)`. -/
private theorem span_cyclic_invariant {ι : Type*} {N : Module.End ℂ V} {d : ℕ}
    (hNd : N ^ d = 0) (seed : ι → V) :
    let U := Submodule.span ℂ (Set.range fun p : ι × Fin d => (N ^ p.2.1) (seed p.1))
    ∀ x ∈ U, N x ∈ U := fun x hx =>
  Submodule.span_induction (by
    rintro _ ⟨⟨i, k⟩, rfl⟩
    change N ((N ^ k.1) (seed i)) ∈ _; rw [← mul_apply_eq_comp, ← pow_succ']
    by_cases hk : k.1 + 1 < d
    · exact Submodule.subset_span ⟨(i, ⟨k.1 + 1, hk⟩), rfl⟩
    · rw [← Nat.add_sub_of_le (Nat.le_of_not_lt hk), pow_add, hNd, zero_mul, LinearMap.zero_apply]
      exact Submodule.zero_mem _)
    (by simp) (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c _ _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx

/-- Helper: nondegeneracy of the top pairing `B_d` on `seed : ι → V` yields a basis and
nondegenerate restriction on `span { (N^k) (seed i) }`. -/
private theorem cyclic_span_basis_and_nondegenerate {ι : Type*} [Fintype ι]
    {B : LinearMap.BilinForm ℂ V} (hrefl : B.IsRefl) {N : Module.End ℂ V}
    (hNskew : N ∈ B.skewAdjointSubmodule) {d : ℕ} (hNd : N ^ d = 0) (seed : ι → V)
    (htop : ∀ c : ι → ℂ,
      (∀ j : ι, B (∑ i : ι, c i • seed i) ((N ^ (d - 1)) (seed j)) = 0) → ∀ i, c i = 0) :
    let vec : ι × Fin d → V := fun p => (N ^ p.2.1) (seed p.1)
    let U := Submodule.span ℂ (Set.range vec)
    ∃ bU : Module.Basis (ι × Fin d) ℂ U,
      (∀ p, (bU p : V) = vec p) ∧ (B.restrict U).Nondegenerate :=
  span_basis_and_nondegenerate hrefl (fun p : ι × Fin d => (N ^ p.2.1) (seed p.1)) fun a hpair => by
    have hind : ∀ m : ℕ, (hm : m < d) → ∀ i : ι, a (i, ⟨m, hm⟩) = 0 := fun m => by
      induction m using Nat.strong_induction_on with
      | ind m ihm =>
        intro hm; refine htop (fun i => a (i, ⟨m, hm⟩)) fun j => ?_
        have h0 := hpair (j, ⟨d - 1 - m, by omega⟩)
        rw [LinearMap.BilinForm.sum_left, Fintype.sum_prod_type] at h0
        have hterm (i : ι) : ∑ k : Fin d, B (a (i, k) • (N ^ k.1) (seed i))
              ((N ^ (d - 1 - m)) (seed j)) =
            (-1 : ℂ) ^ m * (a (i, ⟨m, hm⟩) * B (seed i) ((N ^ (d - 1)) (seed j))) := by
          rw [Finset.sum_eq_single ⟨m, hm⟩]
          · rw [LinearMap.BilinForm.smul_left, bilin_pow_left_eq_right hNskew, ← mul_apply_eq_comp,
              ← pow_add, show m + (d - 1 - m) = d - 1 by omega]; ring
          · intro k _ hkm; rw [LinearMap.BilinForm.smul_left]
            rcases lt_trichotomy k.1 m with hlt | heq | hgt
            · rw [ihm k.1 hlt k.2 i, zero_mul]
            · exact (hkm (Fin.ext heq)).elim
            · rw [bilin_pow_left_eq_right hNskew, ← mul_apply_eq_comp, ← pow_add,
                ← Nat.add_sub_of_le (by omega : d ≤ k.1 + (d - 1 - m)), pow_add, hNd, zero_mul,
                LinearMap.zero_apply, LinearMap.BilinForm.zero_right, mul_zero, mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp_rw [hterm, ← Finset.mul_sum] at h0
        have h1 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero m (by norm_num))
        rw [LinearMap.BilinForm.sum_left]; simp_rw [LinearMap.BilinForm.smul_left]; exact h1
    rintro ⟨i, k⟩; exact hind k.1 k.2 i

/-- Helper: Jordan partition of two cyclic nilpotent blocks of size `d > 0` is `{d, d}`. -/
private theorem jordanPartition_double_block [FiniteDimensional ℂ V]
    {N : Module.End ℂ V} {d : ℕ} (hd : 0 < d) (hNd : N ^ d = 0) (hN : IsNilpotent N)
    (b : Module.Basis (Fin 2 × Fin d) ℂ V)
    (hb : ∀ (α : Fin 2) (k : Fin d), b (α, k) = (N ^ (k : ℕ)) (b (α, ⟨0, hd⟩))) :
    (N.jordanPartition hN).parts = {d, d} := by
  let U (α : Fin 2) : Submodule ℂ V := Submodule.span ℂ (Set.range fun k : Fin d => b (α, k))
  have hU_inv (α : Fin 2) : ∀ x ∈ U α, N x ∈ U α := by
    have hr : Set.range (fun k : Fin d => b (α, k)) =
        Set.range (fun p : Unit × Fin d => (N ^ p.2.1) (b (α, ⟨0, hd⟩))) := by
      ext v; simp only [Set.mem_range, Prod.exists]
      exact ⟨fun ⟨k, hk⟩ => ⟨(), k, by rw [← hb, hk]⟩, fun ⟨⟨⟩, k, hk⟩ => ⟨k, by rw [hb, hk]⟩⟩
    simpa [U, hr] using span_cyclic_invariant hNd (fun _ : Unit => b (α, ⟨0, hd⟩))
  have hmem_U (α : Fin 2) (x : V) (hx : x ∈ U α) : ∀ k : Fin d, b.repr x (1 - α, k) = 0 := by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb k => by simp [ha k, hb k])
      (fun c _ _ ha k => by simp [ha k]) hx
    rintro _ ⟨j, rfl⟩ k; rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne]
    intro h; have h0 := congrArg Prod.fst h; fin_cases α <;> simp at h0
  have hcompl : IsCompl (U 0) (U 1) := by
    refine ⟨Submodule.disjoint_def.mpr fun x h0 h1 => ?_,
      codisjoint_iff.mpr (eq_top_iff.mpr fun x _ => ?_)⟩
    · rw [← b.sum_repr x]; refine Finset.sum_eq_zero fun ⟨α, k⟩ _ => ?_
      fin_cases α
      · have h := hmem_U 1 x h1 k; simp only [sub_self] at h; simp [h]
      · have h := hmem_U 0 x h0 k; simp only [sub_zero] at h; simp [h]
    · rw [← b.sum_repr x, Fintype.sum_prod_type, Fin.sum_univ_two]
      exact Submodule.add_mem_sup
        (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
        (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  have hpart (α : Fin 2) : (Module.End.jordanPartition (N.restrict (hU_inv α))
      (isNilpotent_restrict hN (hU_inv α))).parts = {d} := by
    let vα : Fin d → U α := fun k => ⟨b (α, k), Submodule.subset_span ⟨k, rfl⟩⟩
    have hlin : LinearIndependent ℂ vα := LinearIndependent.of_comp (U α).subtype
      (b.linearIndependent.comp (fun k => (α, k)) (fun _ _ h => (Prod.ext_iff.mp h).2))
    have hspan : ⊤ ≤ Submodule.span ℂ (Set.range vα) := fun ⟨x, hx⟩ _ => by
      have hmap : (Submodule.span ℂ (Set.range vα)).map (U α).subtype = U α := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      obtain ⟨⟨y, hy⟩, hmem, hyx⟩ := Submodule.mem_map.mp (hmap.symm ▸ hx)
      exact (Subtype.ext hyx : (⟨y, hy⟩ : U α) = ⟨x, hx⟩) ▸ hmem
    let bα : Module.Basis (Fin d) ℂ (U α) := Module.Basis.mk hlin hspan
    have hbα (k : Fin d) : (bα k : V) = b (α, k) := by simp [bα, vα]
    exact jordanPartition_single_block hd (by ext ⟨x, _⟩; rw [pow_restrict_coe, hNd]; rfl) _ bα
      fun k => Subtype.ext (by rw [hbα k, pow_restrict_coe, hbα ⟨0, hd⟩, hb α k])
  rw [jordanPartition_parts_add_of_isCompl hN hcompl (hU_inv 0) (hU_inv 1), hpart 0, hpart 1]; rfl

/-- Helper: trace of `-B.leftAdjoint` on `Subalgebra.centralizer ℂ {N}` for a nilpotent
$B$-skew-adjoint operator `N` equals `-ε` times the number of odd Jordan block sizes of `N`. -/
private theorem trace_negAdjOnCent_nilpotent
    {n : ℕ} : ∀ {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ε : ℤˣ} (B : LinearMap.BilinForm ℂ V) [B.IsPerfPair]
    (_hsym : ∀ x y, B y x = (ε : ℂ) * B x y)
    {N : Module.End ℂ V} (hNskew : N ∈ B.skewAdjointSubmodule) (hN : IsNilpotent N)
    (_hdim : Module.finrank ℂ V = n),
    LinearMap.trace ℂ _ (negAdjOnCent B hNskew) =
      -(ε : ℂ) * (((N.jordanPartition hN).parts.filter (· % 2 = 1)).card : ℂ) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ ε B _ hsym N hNskew hN hdim
    have hB : B.Nondegenerate :=
      (LinearMap.BilinForm.isPerfPair_iff_nondegenerate (B := B)).mp inferInstance
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have : Subsingleton V := Module.finrank_zero_iff.mp hdim
      have : Subsingleton (Subalgebra.centralizer ℂ {N}).toSubmodule :=
        ⟨fun _ _ => Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩
      have htr : LinearMap.trace ℂ _ (negAdjOnCent B hNskew) = 0 := by
        rw [LinearMap.trace_eq_matrix_trace ℂ (Module.Basis.empty (ι := Empty) _), Matrix.trace]
        simp
      have hparts : (N.jordanPartition hN).parts = 0 :=
        Multiset.eq_zero_of_forall_notMem fun x hx => ((N.jordanPartition hN).parts_pos hx).ne'
          (Nat.eq_zero_of_le_zero (((N.jordanPartition hN).parts_sum.trans hdim) ▸
            Multiset.le_sum_of_mem hx))
      rw [htr, hparts]; simp
    · have : Nontrivial V := Module.finrank_pos_iff.mp (hdim.symm ▸ hn_pos)
      let d : ℕ := Nat.find hN; have hNd : N ^ d = 0 := Nat.find_spec hN
      have hd_pos : 0 < d := by
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0, pow_zero] at hNd; exact one_ne_zero hNd
      have hNd1 : N ^ (d - 1) ≠ 0 := Nat.find_min hN (Nat.sub_lt hd_pos Nat.zero_lt_one)
      have hBd_ne : ∃ x y : V, B x ((N ^ (d - 1)) y) ≠ 0 := by
        have ⟨y, hy⟩ : ∃ y : V, (N ^ (d - 1)) y ≠ 0 := by
          by_contra! hall; exact hNd1 (LinearMap.ext hall)
        by_contra! hall; exact hy (hB.2 _ fun x => hall x y)
      have hrefl : B.IsRefl := bilin_isRefl_of_epsSymm hsym
      have hsign : (ε : ℂ) * (-1 : ℂ) ^ (d - 1) = 1 ∨ (ε : ℂ) * (-1 : ℂ) ^ (d - 1) = -1 := by
        rcases Int.units_eq_one_or ε with rfl | rfl <;>
          rcases Nat.even_or_odd (d - 1) with h | h <;>
          simp [h.neg_one_pow]
      have hsplit_step : ∀ (U : Submodule ℂ V) (hU : ∀ x ∈ U, N x ∈ U)
          [(B.restrict U).IsPerfPair] (_hU_pos : 0 < Module.finrank ℂ U),
          LinearMap.trace ℂ _ (negAdjOnCent (B.restrict U) (N := N.restrict hU)
              (restrict_mem_skewAdjointSubmodule hNskew hU)) =
            -(ε : ℂ) * (((Module.End.jordanPartition (N.restrict hU)
              (isNilpotent_restrict hN hU)).parts.filter (· % 2 = 1)).card : ℂ) →
          LinearMap.trace ℂ _ (negAdjOnCent B hNskew) =
            -(ε : ℂ) * (((N.jordanPartition hN).parts.filter (· % 2 = 1)).card : ℂ) := by
        intro U hU _ hU_pos htrU; set W := B.orthogonal U
        have hW : ∀ x ∈ W, N x ∈ W := fun x hx u hu => by
          have := (mem_skewAdjointSubmodule_iff B N).mp hNskew u x
          linear_combination this - hx (N u) (hU u hu)
        have hcompl : IsCompl U W := B.isCompl_orthogonal_of_restrict_nondegenerate hrefl
          ((LinearMap.BilinForm.isPerfPair_iff_nondegenerate (B := B.restrict U)).mp inferInstance)
        have : (B.restrict W).IsPerfPair :=
          ((B.restrict_nondegenerate_iff_isCompl_orthogonal hrefl).mpr
            (by rw [B.orthogonal_orthogonal hB hrefl U]; exact hcompl.symm)).isPerfPair
        have hdimW : Module.finrank ℂ W < n := by
          have := Submodule.finrank_add_eq_of_isCompl hcompl; omega
        rw [trace_negAdjOnCent_split B hsym hNskew U hU hW, htrU,
          ih (Module.finrank ℂ W) hdimW (B.restrict W) (fun x y => hsym x.1 y.1)
            (N := N.restrict hW) (restrict_mem_skewAdjointSubmodule hNskew hW)
            (isNilpotent_restrict hN hW) rfl,
          jordanPartition_parts_add_of_isCompl hN hcompl hU hW, Multiset.filter_add,
          Multiset.card_add]
        push_cast; ring
      rcases hsign with hpos_sign | hneg_sign
      · have hBd_sym : ∀ x y : V, B y ((N ^ (d - 1)) x) = B x ((N ^ (d - 1)) y) := fun x y => by
          rw [bilin_pow_symm hsym hNskew (d - 1) x y, hpos_sign, one_mul]
        obtain ⟨x₀, y₀, hxy⟩ := hBd_ne
        have ⟨v, hv⟩ : ∃ v : V, B v ((N ^ (d - 1)) v) ≠ 0 := by
          by_contra! hall; have hpol := hall (x₀ + y₀)
          rw [LinearMap.BilinForm.add_left, map_add, LinearMap.BilinForm.add_right,
            LinearMap.BilinForm.add_right, hall x₀, hall y₀, hBd_sym x₀ y₀] at hpol
          exact hxy ((mul_eq_zero.mp (by linear_combination hpol : (2 : ℂ) * _ = 0)).resolve_left
            (by norm_num))
        let U := Submodule.span ℂ (Set.range fun p : Unit × Fin d => (N ^ p.2.1) v)
        have hU_inv : ∀ x ∈ U, N x ∈ U := span_cyclic_invariant hNd (fun _ => v)
        obtain ⟨bU, hbU, hBU⟩ := cyclic_span_basis_and_nondegenerate hrefl hNskew hNd
          (fun _ : Unit => v) fun c hc _ => by
            have h0 := hc (); rw [Fintype.sum_unique, LinearMap.BilinForm.smul_left] at h0
            exact (mul_eq_zero.mp h0).resolve_right hv
        let bU' : Module.Basis (Fin d) ℂ U :=
          bU.reindex ⟨Prod.snd, fun k => ((), k), fun ⟨⟨⟩, _⟩ => rfl, fun _ => rfl⟩
        have hbU' (k : Fin d) : (bU' k : V) = (N ^ k.1) v := by simpa [bU'] using hbU ((), k)
        have : (B.restrict U).IsPerfPair := hBU.isPerfPair
        have hNU_d : (N.restrict hU_inv) ^ d = 0 := by
          ext ⟨x, _⟩; rw [pow_restrict_coe hU_inv d, hNd]; rfl
        have hbU_pow (k : Fin d) : bU' k = (N.restrict hU_inv ^ k.1) (bU' ⟨0, hd_pos⟩) := by
          ext1; rw [hbU' k, pow_restrict_coe hU_inv k.1, hbU' ⟨0, hd_pos⟩]; simp
        refine hsplit_step U hU_inv (by
          rw [Module.finrank_eq_card_basis bU', Fintype.card_fin]
          exact hd_pos) ?_
        rw [trace_negAdjOnCent_single_block (B := B.restrict U) (N := N.restrict hU_inv)
            (restrict_mem_skewAdjointSubmodule hNskew hU_inv) hd_pos bU' hbU_pow,
          jordanPartition_single_block hd_pos hNU_d (isNilpotent_restrict hN hU_inv) bU' hbU_pow,
          Multiset.filter_singleton]
        rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
        · simp [h0]
        · rw [(show Even (d - 1) from ⟨d / 2, by omega⟩).neg_one_pow, mul_one] at hpos_sign
          simp [h1, hpos_sign]
      · have hBd_skew : ∀ x y : V, B y ((N ^ (d - 1)) x) = -B x ((N ^ (d - 1)) y) := fun x y => by
          rw [bilin_pow_symm hsym hNskew (d - 1) x y, hneg_sign]; ring
        have hBd_self (x : V) : B x ((N ^ (d - 1)) x) = 0 :=
          (mul_eq_zero.mp (by linear_combination hBd_skew x x : (2 : ℂ) * _ = 0)).resolve_left
            (by norm_num)
        obtain ⟨v, w, hvw⟩ := hBd_ne; let seed : Fin 2 → V := fun α => if α = 0 then v else w
        let U := Submodule.span ℂ (Set.range fun p : Fin 2 × Fin d => (N ^ p.2.1) (seed p.1))
        have hU_inv : ∀ x ∈ U, N x ∈ U := span_cyclic_invariant hNd seed
        obtain ⟨bU, hbU, hBU⟩ := cyclic_span_basis_and_nondegenerate hrefl hNskew hNd seed
          fun c hc i => by
            fin_cases i
            · have h0 := hc 1
              simp only [Fin.sum_univ_two, LinearMap.BilinForm.add_left,
                LinearMap.BilinForm.smul_left, seed, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
                hBd_self, mul_zero, add_zero] at h0
              exact (mul_eq_zero.mp h0).resolve_right hvw
            · have h0 := hc 0
              simp only [Fin.sum_univ_two, LinearMap.BilinForm.add_left,
                LinearMap.BilinForm.smul_left, seed, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
                hBd_self, mul_zero, zero_add, hBd_skew v w] at h0
              exact (mul_eq_zero.mp h0).resolve_right (neg_ne_zero.mpr hvw)
        have : (B.restrict U).IsPerfPair := hBU.isPerfPair
        have hNU_d : (N.restrict hU_inv) ^ d = 0 := by
          ext ⟨x, _⟩; rw [pow_restrict_coe hU_inv d, hNd]; rfl
        have hbU_pow (α : Fin 2) (k : Fin d) :
            bU (α, k) = (N.restrict hU_inv ^ k.1) (bU (α, ⟨0, hd_pos⟩)) := by
          ext1; rw [hbU (α, k), pow_restrict_coe hU_inv k.1, hbU (α, ⟨0, hd_pos⟩)]; simp
        refine hsplit_step U hU_inv (by
          rw [Module.finrank_eq_card_basis bU, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin]; omega) ?_
        rw [trace_negAdjOnCent_double_block (B := B.restrict U) (N := N.restrict hU_inv)
            (restrict_mem_skewAdjointSubmodule hNskew hU_inv) hd_pos hNU_d (fun x y => by
              change B y.1 ((N.restrict hU_inv ^ (d - 1)) x : V) =
                -B x.1 ((N.restrict hU_inv ^ (d - 1)) y : V)
              rw [pow_restrict_coe hU_inv, pow_restrict_coe hU_inv]; exact hBd_skew x.1 y.1)
            bU hbU_pow (by
              change B (bU (0, ⟨0, hd_pos⟩) : V)
                ((N.restrict hU_inv ^ (d - 1)) (bU (1, ⟨0, hd_pos⟩)) : V) ≠ 0
              rw [pow_restrict_coe hU_inv, hbU, hbU]; simpa [seed] using hvw),
          jordanPartition_double_block hd_pos hNU_d (isNilpotent_restrict hN hU_inv) bU hbU_pow,
          Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton]
        rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
        · simp [h0]
        · rw [(show Even (d - 1) from ⟨d / 2, by omega⟩).neg_one_pow, mul_one] at hneg_sign
          simp [h1, hneg_sign]

/-- **Kraft–Procesi nilpotent skew-adjoint centralizer dimension**: for a nondegenerate
$\varepsilon$-symmetric bilinear form $B$ on $V$ and a nilpotent $B$-skew-adjoint endomorphism
$N$, twice the dimension of the $B$-skew-adjoint centralizer of $N$ equals the sum of squares of
the conjugate Jordan partition parts minus $\varepsilon$ times their alternating sum. -/
theorem two_mul_finrank_bilinSkewCentralizer_nilpotent [FiniteDimensional ℂ V] {ε : ℤˣ}
    (B : LinearMap.BilinForm ℂ V) (hB : B.Nondegenerate)
    (hsym : ∀ x y, B y x = (ε : ℂ) * B x y)
    {N : Module.End ℂ V} (hNskew : N ∈ B.skewAdjointSubmodule) (hN : IsNilpotent N) :
    2 * (Module.finrank ℂ (bilinSkewCentralizer B N) : ℤ) =
      (sumSqParts (N.jordanPartition hN).conjugate : ℤ) -
        (ε : ℤ) * multisetAltSum (N.jordanPartition hN).conjugate.parts := by
  have : B.IsPerfPair := hB.isPerfPair
  have htr_id := two_mul_finrank_bilinSkewCentralizer_eq_trace B hsym N
    (fun _ hX => neg_leftAdjoint_mem_centralizer hNskew hX)
  change 2 * (Module.finrank ℂ (bilinSkewCentralizer B N) : ℂ) =
    (Module.finrank ℂ (Subalgebra.centralizer ℂ {N}) : ℂ) +
      LinearMap.trace ℂ _ (negAdjOnCent B hNskew) at htr_id
  rw [trace_negAdjOnCent_nilpotent B hsym hNskew hN rfl,
    show Module.finrank ℂ (Subalgebra.centralizer ℂ {N}) =
        sumSqParts (N.jordanPartition hN).conjugate by
      rw [sumSqParts_def]
      exact Module.End.finrank_centralizer_eq_sum_sq_conjugate_jordanPartition N hN] at htr_id
  rw [multisetAltSum_conjugate_parts]
  exact Int.cast_injective (α := ℂ) (by push_cast; linear_combination htr_id)

end NilpotentKraftProcesi

end Papers.arxiv_2602_16877
