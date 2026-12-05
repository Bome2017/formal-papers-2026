module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Chakraborty, Varinder Kumar, "Fredholm
   Theory on Twisted Hilbert Scales: A Frame-Theoretic Approach to Half-Integer Fourier Modes",
   arXiv:2601.10753, https://arxiv.org/abs/2601.10753. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10753.CanonicalOperator
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Canonical Unbounded Operators as `LinearPMap`

This module formalizes the Section 4 unbounded operators $A$ and $\widetilde{A}$ from
Chakraborty and Kumar, *Fredholm Theory on Twisted Hilbert Scales: A Frame-Theoretic Approach to
Half-Integer Fourier Modes* (`arXiv:2601.10753v1`) as genuine unbounded
`LinearPMap` operators:

- `seqDiagPMap : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℤ ↦ ℂ) 2` on domain `seqDiagDomain`
  ($= \ell^2_1(\mathbb{Z})$), together with dense domain (`seqDiagPMap_dense`), self-adjointness
  (`seqDiagPMap_isSelfAdjoint`), resolvent formula (`seqDiagPMap_isResolventAt`,
  `seqDiagPMap_mem_resolventSet_iff`, `seqDiagPMap_resolvent_eq`), exact spectrum
  $\{k + \tfrac{1}{2} : k \in \mathbb{Z}\}$ (`seqDiagPMap_spectrum`), compact resolvent
  (`seqDiagPMap_hasCompactResolvent`), and $0 \in \rho(A)$ (`zero_mem_seqDiagPMap_resolventSet`).
- `liftedPMap : TwistedSobolevSpace 0 →ₗ.[ℂ] TwistedSobolevSpace 0` on domain `liftedPMapDomain`
  ($= H^1_{1/2} \subset H^0_{1/2}$), and general-scale `liftedPMapScale (s : ℝ)` on
  `liftedPMapScaleDomain s` ($= H^{s+1}_{1/2} \subset H^s_{1/2}$), with self-adjointness,
  resolvent, spectrum, compact resolvent, orthonormal eigenbases `twistedSobolevZeroBasis` and
  `twistedSobolevBasis`, series expansion `liftedPMap_hasSum`, and unitary conjugate
  `twistedHilbertPMap` on $H_{1/2}$.

## Source correspondence

Corresponds to `Main.tex`:
- Definition 4.1: `seqDiagPMap`, `seqDiagPMap_domain_eq`, `seqDiagPMap_apply`.
- Proposition 4.2: `seqDiagPMap_dense`,
  `seqDiagPMap_isSelfAdjoint`, `seqDiagPMap_mem_resolventSet_iff`, `seqDiagPMap_resolvent_eq`,
  `seqDiagPMap_spectrum`, `seqDiagPMap_hasCompactResolvent`.
- Remark 4.3: `zero_mem_seqDiagPMap_resolventSet`, `zero_mem_liftedPMap_resolventSet`,
  `zero_mem_liftedPMapScale_resolventSet`, `norm_liftedPMapScale_resolvent_zero_le`.
- Definition 4.4 & Remark 4.5: `liftedPMapDomain`, `liftedPMap`, `liftedPMapScaleDomain`,
  `liftedPMapScale`, `twistedSobolevZeroBasis`, `twistedSobolevBasis`, `liftedPMap_hasSum`.
- Proposition 4.6: `liftedPMap_dense`,
  `liftedPMap_isSelfAdjoint`, `liftedPMap_mem_resolventSet_iff`, `liftedPMap_resolvent_eq`,
  `liftedPMap_spectrum`, `liftedPMap_hasCompactResolvent`, `liftedPMapScale_*`,
  `twistedHilbertPMap`.
-/

namespace Papers.arxiv_2601_10753

public section

open scoped ComplexConjugate ENNReal InnerProductSpace
open Filter Topology

/-! ### 1. Unitary Conjugation Transport for Resolvents -/

private lemma isResolventAt_unitaryConj {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H ≃ₗᵢ[ℂ] H') {A : H →ₗ.[ℂ] H} {lam : ℂ} {R : H →L[ℂ] H}
    (hR : LinearPMap.IsResolventAt A lam R) :
    LinearPMap.IsResolventAt (LinearPMap.unitaryConj U A) lam
      ((U.toContinuousLinearEquiv.toContinuousLinearMap).comp
        (R.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)) := by
  let R' : H' →L[ℂ] H' :=
    (U.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (R.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hmem (y : H') : R' y ∈ (LinearPMap.unitaryConj U A).domain := by
    rw [LinearPMap.mem_unitaryConj_domain_iff]
    change U.symm (U (R (U.symm y))) ∈ A.domain
    rw [U.symm_apply_apply]; exact hR.mem_domain (U.symm y)
  refine ⟨hmem, fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [LinearPMap.unitaryConj_apply]
    have hsub : (⟨U.symm (R' y), (LinearPMap.mem_unitaryConj_domain_iff).mp (hmem y)⟩ :
        A.domain) = ⟨R (U.symm y), hR.mem_domain (U.symm y)⟩ :=
      Subtype.ext (U.symm_apply_apply _)
    rw [hsub]
    change lam • U (R (U.symm y)) - U (A ⟨R (U.symm y), hR.mem_domain (U.symm y)⟩) = y
    rw [← U.map_smul, ← U.map_sub, hR.smul_sub_apply (U.symm y), U.apply_symm_apply]
  · rw [LinearPMap.unitaryConj_apply]
    let x₀ : A.domain := ⟨U.symm (x : H'), (LinearPMap.mem_unitaryConj_domain_iff).mp x.2⟩
    have hx : (x : H') = U (x₀ : H) := (U.apply_symm_apply (x : H')).symm
    have harg : lam • (x : H') - U (A x₀) = U (lam • (x₀ : H) - A x₀) := by
      rw [hx, ← U.map_smul, ← U.map_sub]
    rw [harg]
    change U (R (U.symm (U (lam • (x₀ : H) - A x₀)))) = (x : H')
    rw [U.symm_apply_apply, hR.apply_smul_sub x₀, ← hx]

private lemma unitaryConj_symm_unitaryConj {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H ≃ₗᵢ[ℂ] H') (A : H →ₗ.[ℂ] H) :
    LinearPMap.unitaryConj U.symm (LinearPMap.unitaryConj U A) = A := by
  refine LinearPMap.ext ?_ fun x hx hy ↦ ?_
  · ext x; simp [LinearPMap.mem_unitaryConj_domain_iff]
  · rw [LinearPMap.unitaryConj_apply, LinearPMap.unitaryConj_apply]
    have hsub : (⟨U.symm (U.symm.symm x),
        (LinearPMap.mem_unitaryConj_domain_iff).mp
          ((LinearPMap.mem_unitaryConj_domain_iff).mp hx)⟩ : A.domain) = ⟨x, hy⟩ :=
      Subtype.ext (U.symm_apply_apply x)
    rw [hsub]; exact U.symm_apply_apply _

private lemma mem_resolventSet_unitaryConj_iff {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H ≃ₗᵢ[ℂ] H') (A : H →ₗ.[ℂ] H) (lam : ℂ) :
    lam ∈ (LinearPMap.unitaryConj U A).resolventSet ↔ lam ∈ A.resolventSet := by
  constructor
  · intro h
    obtain ⟨S, hS⟩ := LinearPMap.mem_resolventSet_iff.mp h
    have hS' := isResolventAt_unitaryConj U.symm hS
    rw [unitaryConj_symm_unitaryConj] at hS'
    exact hS'.mem_resolventSet
  · intro h
    obtain ⟨R, hR⟩ := LinearPMap.mem_resolventSet_iff.mp h
    exact (isResolventAt_unitaryConj U hR).mem_resolventSet

private lemma hasCompactResolvent_unitaryConj {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H ≃ₗᵢ[ℂ] H') {A : H →ₗ.[ℂ] H} (h : A.HasCompactResolvent) :
    (LinearPMap.unitaryConj U A).HasCompactResolvent := by
  rw [LinearPMap.hasCompactResolvent_def] at h
  rcases h with ⟨lam, hlam, hc⟩
  have hR' := isResolventAt_unitaryConj U (LinearPMap.isResolventAt_resolvent hlam)
  refine LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent hR'.mem_resolventSet ?_
  rw [LinearPMap.resolvent_eq_of_isResolventAt hR']
  exact (hc.comp_clm _).clm_comp _

private lemma hasCompactResolvent_unitaryConj_iff {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H ≃ₗᵢ[ℂ] H') (A : H →ₗ.[ℂ] H) :
    (LinearPMap.unitaryConj U A).HasCompactResolvent ↔ A.HasCompactResolvent :=
  ⟨fun h ↦ unitaryConj_symm_unitaryConj U A ▸ hasCompactResolvent_unitaryConj U.symm h,
   hasCompactResolvent_unitaryConj U⟩

/-! ### 2. The Canonical Diagonal Operator $A$ as a `LinearPMap` (`Definition 4.1`,
  `Proposition 4.2`) -/

private noncomputable def seqDiagInclEquiv : WeightedL2Seq 1 ≃ₗ[ℂ] seqDiagDomain :=
  (LinearEquiv.ofInjective
    (seqDiagInclL2 : WeightedL2Seq 1 →ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)
    seqDiagInclL2_injective).trans
    (LinearEquiv.ofEq _ _ seqDiagDomain_def.symm)

/-- The canonical unbounded diagonal operator $A : \ell^2(\mathbb{Z}) \supset \mathcal{D}(A) \to
\ell^2(\mathbb{Z})$ with domain $\mathcal{D}(A) = \ell^2_1(\mathbb{Z})$ and action
$(Aa)_k = (k + \tfrac{1}{2}) a_k$ (`Definition 4.1`). -/
noncomputable def seqDiagPMap : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  domain := seqDiagDomain
  toFun :=
    (seqDiagOpToL2 : WeightedL2Seq 1 →ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2).comp
      seqDiagInclEquiv.symm.toLinearMap

theorem seqDiagPMap_domain_eq : seqDiagPMap.domain = seqDiagDomain := by rfl

theorem seqDiagPMap_apply (a : WeightedL2Seq 1) (hx : seqDiagInclL2 a ∈ seqDiagPMap.domain) :
    seqDiagPMap ⟨seqDiagInclL2 a, hx⟩ = seqDiagOpToL2 a := by
  have he : seqDiagInclEquiv a = ⟨seqDiagInclL2 a, hx⟩ := Subtype.ext rfl
  change seqDiagOpToL2 (seqDiagInclEquiv.symm ⟨seqDiagInclL2 a, hx⟩) = seqDiagOpToL2 a
  rw [← he, seqDiagInclEquiv.symm_apply_apply]

/-- **Proposition 4.2(1)**: $\mathcal{D}(A) = \ell^2_1(\mathbb{Z})$ is dense in
$\ell^2(\mathbb{Z})$. -/
theorem seqDiagPMap_dense :
    Dense (seqDiagPMap.domain : Set (lp (fun _ : ℤ ↦ ℂ) 2)) := by
  rw [seqDiagPMap_domain_eq, seqDiagDomain_def, LinearMap.coe_range]
  exact seqDiagDomain_dense

private lemma seqDiagPMap_isFormalAdjoint : seqDiagPMap.IsFormalAdjoint seqDiagPMap := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨a, rfl⟩ := (mem_seqDiagDomain_iff x).mp (seqDiagPMap_domain_eq ▸ hx)
  obtain ⟨b, rfl⟩ := (mem_seqDiagDomain_iff y).mp (seqDiagPMap_domain_eq ▸ hy)
  rw [seqDiagPMap_apply a, seqDiagPMap_apply b]
  exact seqDiagOp_symmetric a b

/-- **Proposition 4.2(2)**: $A$ is self-adjoint as an unbounded operator on $\ell^2(\mathbb{Z})$
with domain $\mathcal{D}(A) = \ell^2_1(\mathbb{Z})$. -/
theorem seqDiagPMap_isSelfAdjoint : IsSelfAdjoint seqDiagPMap := by
  have hle : seqDiagPMap ≤ seqDiagPMap.adjoint :=
    seqDiagPMap_isFormalAdjoint.le_adjoint seqDiagPMap_dense
  have hdomeq : seqDiagPMap.domain = seqDiagPMap.adjoint.domain := by
    refine le_antisymm hle.1 fun y hy ↦ ?_
    let z := seqDiagPMap.adjoint ⟨y, hy⟩
    have hadj : ∀ a : WeightedL2Seq 1, ⟪seqDiagOpToL2 a, y⟫_ℂ = ⟪seqDiagInclL2 a, z⟫_ℂ := by
      intro a
      have ha_mem : seqDiagInclL2 a ∈ seqDiagPMap.domain :=
        seqDiagPMap_domain_eq ▸ (mem_seqDiagDomain_iff _).mpr ⟨a, rfl⟩
      have h := LinearPMap.adjoint_isFormalAdjoint seqDiagPMap_dense ⟨y, hy⟩
        ⟨seqDiagInclL2 a, ha_mem⟩
      rw [seqDiagPMap_apply a] at h
      calc ⟪seqDiagOpToL2 a, y⟫_ℂ
          = starRingEnd ℂ ⟪y, seqDiagOpToL2 a⟫_ℂ := (inner_conj_symm _ _).symm
        _ = starRingEnd ℂ ⟪z, seqDiagInclL2 a⟫_ℂ := by rw [← h]
        _ = ⟪seqDiagInclL2 a, z⟫_ℂ := inner_conj_symm _ _
    rcases seqDiagOp_selfAdjoint y z hadj with ⟨a, ha, _⟩
    rw [← ha, seqDiagPMap_domain_eq, mem_seqDiagDomain_iff]
    exact ⟨a, rfl⟩
  rw [LinearPMap.isSelfAdjoint_def]
  exact (LinearPMap.eq_of_le_of_domain_eq hle hdomeq).symm

private lemma seqDiagInclL2_seqResolventToDomain (lam : ℂ)
    (hlam : ∀ k : ℤ, ((k : ℂ) + 1 / 2) ≠ lam) (y : lp (fun _ : ℤ ↦ ℂ) 2) :
    seqDiagInclL2 (seqResolventToDomain lam hlam y) = seqResolvent lam y := by
  ext k; simp [seqDiagInclL2_apply, seqResolventToDomain_apply, seqResolvent_apply]

/-- For every $\lambda \notin \{k + \tfrac{1}{2} : k \in \mathbb{Z}\}$,
$-(A - \lambda)^{-1}$ (`-seqResolvent lam`) is the two-sided inverse of $\lambda I - A$. -/
theorem seqDiagPMap_isResolventAt (lam : ℂ) (hlam : ∀ k : ℤ, ((k : ℂ) + 1 / 2) ≠ lam) :
    LinearPMap.IsResolventAt seqDiagPMap lam (-seqResolvent lam) := by
  have hmem (y : lp (fun _ : ℤ ↦ ℂ) 2) : (-seqResolvent lam) y ∈ seqDiagPMap.domain := by
    rw [seqDiagPMap_domain_eq, mem_seqDiagDomain_iff]
    exact ⟨-seqResolventToDomain lam hlam y,
      (by rw [map_neg, seqDiagInclL2_seqResolventToDomain]; rfl)⟩
  refine ⟨hmem, fun y ↦ ?_, fun x ↦ ?_⟩
  · have hEq : (-seqResolvent lam) y = seqDiagInclL2 (-seqResolventToDomain lam hlam y) := by
      rw [map_neg, seqDiagInclL2_seqResolventToDomain]; rfl
    have hmem' : seqDiagInclL2 (-seqResolventToDomain lam hlam y) ∈ seqDiagPMap.domain := by
      rw [← hEq]; exact hmem y
    have hSub : (⟨(-seqResolvent lam) y, hmem y⟩ : seqDiagPMap.domain) =
        ⟨seqDiagInclL2 (-seqResolventToDomain lam hlam y), hmem'⟩ := Subtype.ext hEq
    rw [hSub, seqDiagPMap_apply, map_neg, hEq, map_neg]
    have hres := seqDiagOp_sub_smul_resolvent lam hlam y
    simp only [sub_apply, smul_apply] at hres
    calc lam • -seqDiagInclL2 (seqResolventToDomain lam hlam y) -
          -seqDiagOpToL2 (seqResolventToDomain lam hlam y)
        = seqDiagOpToL2 (seqResolventToDomain lam hlam y) -
            lam • seqDiagInclL2 (seqResolventToDomain lam hlam y) := by rw [smul_neg]; abel
      _ = y := hres
  · rcases x with ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := (mem_seqDiagDomain_iff x).mp (seqDiagPMap_domain_eq ▸ hx)
    rw [seqDiagPMap_apply a]
    have hres := seqResolvent_sub_smul_diagOp lam hlam a
    have hlhs : lam • seqDiagInclL2 a - seqDiagOpToL2 a =
        -((seqDiagOpToL2 - lam • seqDiagInclL2) a) := by simp only [sub_apply, smul_apply]; abel
    rw [hlhs, neg_apply, map_neg, neg_neg, ← seqDiagInclL2_seqResolventToDomain lam hlam, hres]

/-- Exact characterization of the resolvent set $\rho(A) = \mathbb{C} \setminus
\{k + \tfrac{1}{2} : k \in \mathbb{Z}\}$. -/
theorem seqDiagPMap_mem_resolventSet_iff (lam : ℂ) :
    lam ∈ seqDiagPMap.resolventSet ↔ ∀ k : ℤ, ((k : ℂ) + 1 / 2) ≠ lam := by
  constructor
  · intro h k hEq
    let a : WeightedL2Seq 1 := SequenceSpace.WeightedLp.single 2 k 1
    have ha_mem : seqDiagInclL2 a ∈ seqDiagPMap.domain :=
      seqDiagPMap_domain_eq ▸ (mem_seqDiagDomain_iff _).mpr ⟨a, rfl⟩
    let x : seqDiagPMap.domain := ⟨seqDiagInclL2 a, ha_mem⟩
    have hx : seqDiagPMap x = lam • (x : lp (fun _ : ℤ ↦ ℂ) 2) := by
      rw [seqDiagPMap_apply a]
      ext j
      simp only [x, a, seqDiagOpToL2_apply, seqDiagInclL2_apply,
        SequenceSpace.WeightedLp.single_apply, Pi.single_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul]
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte, mul_one]; exact hEq
      · simp [hjk]
    have hx0 : x = 0 := LinearPMap.eq_zero_of_apply_eq_smul h x hx
    have hk0 : (x : lp (fun _ : ℤ ↦ ℂ) 2) k = 0 := by rw [hx0]; rfl
    have hk1 : (x : lp (fun _ : ℤ ↦ ℂ) 2) k = 1 := by
      simp [x, a, seqDiagInclL2_apply, SequenceSpace.WeightedLp.single_apply]
    exact one_ne_zero (hk1.symm.trans hk0)
  · intro hlam; exact (seqDiagPMap_isResolventAt lam hlam).mem_resolventSet

/-- On $\rho(A)$, the `LinearPMap` resolvent $(\lambda I - A)^{-1}$ equals `-(seqResolvent lam)`. -/
theorem seqDiagPMap_resolvent_eq (lam : ℂ) (hlam : ∀ k : ℤ, ((k : ℂ) + 1 / 2) ≠ lam) :
    seqDiagPMap.resolvent lam = -seqResolvent lam :=
  LinearPMap.resolvent_eq_of_isResolventAt (seqDiagPMap_isResolventAt lam hlam)

/-- **Section 4**: The spectrum of $A$ is $\sigma(A) = \{k + \tfrac{1}{2} : k \in \mathbb{Z}\}$. -/
theorem seqDiagPMap_spectrum :
    seqDiagPMap.spectrum = {z : ℂ | ∃ k : ℤ, z = (k : ℂ) + 1 / 2} := by
  ext z
  simp only [LinearPMap.mem_spectrum_iff, seqDiagPMap_mem_resolventSet_iff, not_forall, not_not,
    Set.mem_ofPred_eq, eq_comm]

/-- **Remark 4.3**: $0 \in \rho(A)$. -/
theorem zero_mem_seqDiagPMap_resolventSet :
    (0 : ℂ) ∈ seqDiagPMap.resolventSet := by
  rw [seqDiagPMap_mem_resolventSet_iff]
  intro k h0
  have hreal : ((k : ℂ) + 1 / 2) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hreal, Complex.ofReal_eq_zero] at h0
  have hk : (2 : ℝ) * (k : ℝ) + 1 = 0 := by linarith
  exact absurd (by exact_mod_cast hk : (2 : ℤ) * k + 1 = 0) (by omega)

/-- **Proposition 4.2(3)**: $A$ has compact resolvent on $\ell^2(\mathbb{Z})$. -/
theorem seqDiagPMap_hasCompactResolvent :
    seqDiagPMap.HasCompactResolvent := by
  refine LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent
    zero_mem_seqDiagPMap_resolventSet ?_
  have h0 : ∀ k : ℤ, ((k : ℂ) + 1 / 2) ≠ 0 :=
    (seqDiagPMap_mem_resolventSet_iff 0).mp zero_mem_seqDiagPMap_resolventSet
  rw [seqDiagPMap_resolvent_eq 0 h0, FunLike.coe_neg]
  exact (isCompactOperator_seqResolvent 0).neg

/-! ### 3. The Lifted Operator $\widetilde{A}$ as a `LinearPMap` (`Definition 4.4`,
  `Proposition 4.6`) -/

/-- The natural domain $\mathcal{D}(\widetilde{A}) = H^1_{1/2} \subset H^0_{1/2}$ of $\widetilde{A}$
(`Remark 4.5`). -/
@[expose] noncomputable def liftedPMapDomain : Submodule ℂ (TwistedSobolevSpace 0) :=
  LinearMap.range
    (twistedScaleEmbed zero_le_one : TwistedSobolevSpace 1 →ₗ[ℂ] TwistedSobolevSpace 0)

/-- The lifted canonical operator $\widetilde{A} : H^0_{1/2} \supset H^1_{1/2} \to H^0_{1/2}$
as an unbounded `LinearPMap` (`Definition 4.4`, `Remark 4.5`). -/
@[expose] noncomputable def liftedPMap :
    TwistedSobolevSpace 0 →ₗ.[ℂ] TwistedSobolevSpace 0 where
  domain := liftedPMapDomain
  toFun :=
    (liftedOpOne : TwistedSobolevSpace 1 →ₗ[ℂ] TwistedSobolevSpace 0).comp
      (LinearEquiv.ofInjective
        (twistedScaleEmbed zero_le_one : TwistedSobolevSpace 1 →ₗ[ℂ] TwistedSobolevSpace 0)
        (twistedScaleEmbed_injective zero_le_one)).symm.toLinearMap

theorem liftedPMap_domain_eq :
    liftedPMap.domain = liftedPMapDomain := by
  rfl

theorem liftedPMap_apply (f : TwistedSobolevSpace 1)
    (hx : twistedScaleEmbed zero_le_one f ∈ liftedPMap.domain) :
    liftedPMap ⟨twistedScaleEmbed zero_le_one f, hx⟩ = liftedOpOne f := by
  let e : TwistedSobolevSpace 1 ≃ₗ[ℂ] liftedPMapDomain :=
    LinearEquiv.ofInjective
      (twistedScaleEmbed zero_le_one : TwistedSobolevSpace 1 →ₗ[ℂ] TwistedSobolevSpace 0)
      (twistedScaleEmbed_injective zero_le_one)
  have he : e f = ⟨twistedScaleEmbed zero_le_one f, hx⟩ := Subtype.ext rfl
  change liftedOpOne (e.symm ⟨twistedScaleEmbed zero_le_one f, hx⟩) = liftedOpOne f
  rw [← he, e.symm_apply_apply]

/-! ### 4. Orthonormal Eigenbasis $\{\psi_k\}$ on $H^0_{1/2}$ and Series Expansion -/

private lemma fourierCoeff_zero {s : ℝ} (k : ℤ) :
    (0 : TwistedSobolevSpace s).fourierCoeff k = 0 := by
  have h := congrArg (fun a : WeightedL2Seq s ↦ a k) (map_zero (twistedScaleFourierMap s))
  simpa only [twistedScaleFourierMap_apply, SequenceSpace.WeightedLp.zero_apply] using h

private lemma fourierCoeff_neg {s : ℝ} (f : TwistedSobolevSpace s) (k : ℤ) :
    (-f).fourierCoeff k = -f.fourierCoeff k := by
  have h := congrArg (fun a : WeightedL2Seq s ↦ a k) (map_neg (twistedScaleFourierMap s) f)
  simpa only [twistedScaleFourierMap_apply, SequenceSpace.WeightedLp.neg_apply] using h

private lemma fourierCoeff_smul {s : ℝ} (c : ℂ) (f : TwistedSobolevSpace s) (k : ℤ) :
    (c • f).fourierCoeff k = c * f.fourierCoeff k := by
  have h := congrArg (fun a : WeightedL2Seq s ↦ a k) (map_smul (twistedScaleFourierMap s) c f)
  simpa only [twistedScaleFourierMap_apply, SequenceSpace.WeightedLp.smul_apply,
    smul_eq_mul] using h

private lemma fourierCoeff_cast {s t : ℝ} (hst : s = t) (f : TwistedSobolevSpace s) (k : ℤ) :
    (hst ▸ f : TwistedSobolevSpace t).fourierCoeff k = f.fourierCoeff k := by
  subst hst
  rfl

/-- The orthonormal eigenbasis $\{\psi_k\}_{k \in \mathbb{Z}}$ realized inside $H^0_{1/2}$. -/
noncomputable def twistedSobolevZeroBasis : HilbertBasis ℤ ℂ (TwistedSobolevSpace 0) :=
  HilbertBasis.mk
    (v := twistedSobolevMode 0)
    (by
      rw [orthonormal_iff_ite]
      intro j k
      rw [twistedSobolevSpace_inner_tsum, tsum_eq_single k]
      · simp only [Real.rpow_zero, Complex.ofReal_one, one_mul,
          twistedSobolevMode_fourierCoeff, mul_ite, mul_one, mul_zero]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [Ne.symm hjk, hjk]
      · intro m hmk; simp [hmk])
    (by
      rw [top_le_iff, ← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
      intro f hf; rw [Submodule.mem_bot]; ext k
      have horth := (Submodule.mem_orthogonal' _ _).mp hf (twistedSobolevMode 0 k)
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩))
      rw [inner_eq_zero_symm, twistedSobolevSpace_inner_tsum, tsum_eq_single k] at horth
      · rw [fourierCoeff_zero]
        simpa [twistedSobolevMode_fourierCoeff] using horth
      · intro m hmk; simp [hmk])

@[simp]
theorem twistedSobolevZeroBasis_apply (k : ℤ) :
    twistedSobolevZeroBasis k = twistedSobolevMode 0 k := by
  simp [twistedSobolevZeroBasis]

private lemma twistedScaleEmbed_twistedSobolevMode_one (k : ℤ) :
    twistedScaleEmbed zero_le_one (twistedSobolevMode 1 k) = twistedSobolevZeroBasis k := by
  ext j; simp

theorem twistedSobolevZeroBasis_mem_domain (k : ℤ) :
    twistedSobolevZeroBasis k ∈ liftedPMap.domain := by
  exact ⟨twistedSobolevMode 1 k, twistedScaleEmbed_twistedSobolevMode_one k⟩

theorem liftedPMap_twistedSobolevZeroBasis (k : ℤ) :
    liftedPMap ⟨twistedSobolevZeroBasis k, twistedSobolevZeroBasis_mem_domain k⟩ =
      ((k : ℂ) + 1 / 2) • twistedSobolevZeroBasis k := by
  have hmem : twistedScaleEmbed zero_le_one (twistedSobolevMode 1 k) ∈ liftedPMap.domain := by
    rw [liftedPMap_domain_eq, liftedPMapDomain, LinearMap.mem_range]
    exact ⟨twistedSobolevMode 1 k, rfl⟩
  have hsub : (⟨twistedSobolevZeroBasis k, twistedSobolevZeroBasis_mem_domain k⟩ :
      liftedPMap.domain) = ⟨twistedScaleEmbed zero_le_one (twistedSobolevMode 1 k), hmem⟩ :=
    Subtype.ext (twistedScaleEmbed_twistedSobolevMode_one k).symm
  rw [hsub, liftedPMap_apply]
  ext j
  simp only [liftedOpOne_fourierCoeff, fourierCoeff_smul, twistedSobolevMode_fourierCoeff,
    twistedSobolevZeroBasis_apply]
  by_cases hjk : j = k <;> simp [hjk]

private lemma inner_twistedSobolevZeroBasis_embed (f : TwistedSobolevSpace 1) (k : ℤ) :
    ⟪twistedSobolevZeroBasis k, twistedScaleEmbed zero_le_one f⟫_ℂ = f.fourierCoeff k := by
  rw [twistedSobolevZeroBasis_apply, twistedSobolevSpace_inner_tsum, tsum_eq_single k]
  · simp [twistedSobolevMode_fourierCoeff]
  · intro m hmk; simp [hmk]

/-- **Definition 4.4**: Explicit eigenmode series expansion
$\widetilde{A} f = \sum_{k \in \mathbb{Z}} (k + \tfrac{1}{2}) \langle f, \psi_k \rangle \psi_k$
for every $f \in H^1_{1/2}$. -/
theorem liftedPMap_hasSum (f : TwistedSobolevSpace 1) :
    HasSum
      (fun k : ℤ ↦
        (((k : ℂ) + 1 / 2) *
          ⟪twistedSobolevZeroBasis k, twistedScaleEmbed zero_le_one f⟫_ℂ) •
          twistedSobolevZeroBasis k)
      (liftedPMap ⟨twistedScaleEmbed zero_le_one f, ⟨f, rfl⟩⟩) := by
  have hmem : twistedScaleEmbed zero_le_one f ∈ liftedPMap.domain := by
    rw [liftedPMap_domain_eq, liftedPMapDomain, LinearMap.mem_range]; exact ⟨f, rfl⟩
  have hsub : (⟨twistedScaleEmbed zero_le_one f, ⟨f, rfl⟩⟩ : liftedPMap.domain) =
      ⟨twistedScaleEmbed zero_le_one f, hmem⟩ := rfl
  rw [hsub, liftedPMap_apply f hmem]
  refine (twistedSobolevZeroBasis.hasSum_repr (liftedOpOne f)).congr_fun fun k ↦ ?_
  rw [HilbertBasis.repr_apply_apply, inner_twistedSobolevZeroBasis_embed,
    twistedSobolevZeroBasis_apply, twistedSobolevSpace_inner_tsum, tsum_eq_single k]
  · simp only [Real.rpow_zero, Complex.ofReal_one, one_mul, twistedSobolevMode_fourierCoeff,
      ↓reduceIte, map_one, liftedOpOne_fourierCoeff]
  · intro m hmk; simp [hmk]

/-! ### 5. General-Scale Lifted Operator $\widetilde{A}_s$ on $H^s_{1/2}$ ($s \in \mathbb{R}$) -/

private noncomputable def l2ToTwistedSobolev (s : ℝ) :
    lp (fun _ : ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] TwistedSobolevSpace s :=
  (weightedL2SeqToL2 s).symm.trans (twistedScaleFourierMap s).symm

@[simp]
private lemma l2ToTwistedSobolev_fourierCoeff (s : ℝ)
    (b : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) :
    (l2ToTwistedSobolev s b).fourierCoeff k = ((twistedWeight s k : ℂ))⁻¹ * b k := by
  simp [l2ToTwistedSobolev]

@[simp]
private lemma l2ToTwistedSobolev_symm_apply (s : ℝ)
    (g : TwistedSobolevSpace s) (k : ℤ) :
    (l2ToTwistedSobolev s).symm g k = (twistedWeight s k : ℂ) * g.fourierCoeff k := by
  simp [l2ToTwistedSobolev]

/-- The natural domain $\mathcal{D}(\widetilde{A}_s) = H^{s+1}_{1/2} \subset H^s_{1/2}$ for
arbitrary $s \in \mathbb{R}$. -/
noncomputable def liftedPMapScaleDomain (s : ℝ) : Submodule ℂ (TwistedSobolevSpace s) :=
  LinearMap.range
    (twistedScaleEmbed (by linarith : s ≤ s + 1) :
      TwistedSobolevSpace (s + 1) →ₗ[ℂ] TwistedSobolevSpace s)

theorem liftedPMapScaleDomain_def (s : ℝ) :
    liftedPMapScaleDomain s =
      LinearMap.range
        (twistedScaleEmbed (by linarith : s ≤ s + 1) :
          TwistedSobolevSpace (s + 1) →ₗ[ℂ] TwistedSobolevSpace s) := by rfl

theorem mem_liftedPMapScaleDomain_iff (s : ℝ) (y : TwistedSobolevSpace s) :
    y ∈ liftedPMapScaleDomain s ↔
      ∃ f : TwistedSobolevSpace (s + 1),
        twistedScaleEmbed (by linarith : s ≤ s + 1) f = y := by
  rw [liftedPMapScaleDomain_def]; exact LinearMap.mem_range

private noncomputable def liftedScaleInclEquiv (s : ℝ) :
    TwistedSobolevSpace (s + 1) ≃ₗ[ℂ] liftedPMapScaleDomain s :=
  LinearEquiv.ofInjective
    (twistedScaleEmbed (by linarith : s ≤ s + 1) :
      TwistedSobolevSpace (s + 1) →ₗ[ℂ] TwistedSobolevSpace s)
    (twistedScaleEmbed_injective _)

/-- The lifted canonical operator $\widetilde{A}_s : H^s_{1/2} \supset H^{s+1}_{1/2} \to
H^s_{1/2}$ as an unbounded `LinearPMap` for arbitrary $s \in \mathbb{R}$. -/
noncomputable def liftedPMapScale (s : ℝ) :
    TwistedSobolevSpace s →ₗ.[ℂ] TwistedSobolevSpace s where
  domain := liftedPMapScaleDomain s
  toFun :=
    (liftedOp s : TwistedSobolevSpace (s + 1) →ₗ[ℂ] TwistedSobolevSpace s).comp
      (liftedScaleInclEquiv s).symm.toLinearMap

theorem liftedPMapScale_domain_eq (s : ℝ) :
    (liftedPMapScale s).domain = liftedPMapScaleDomain s := by rfl

theorem liftedPMapScale_apply (s : ℝ) (f : TwistedSobolevSpace (s + 1))
    (hx : twistedScaleEmbed (by linarith : s ≤ s + 1) f ∈ (liftedPMapScale s).domain) :
    liftedPMapScale s ⟨twistedScaleEmbed (by linarith : s ≤ s + 1) f, hx⟩ = liftedOp s f := by
  have he : liftedScaleInclEquiv s f =
      ⟨twistedScaleEmbed (by linarith : s ≤ s + 1) f, hx⟩ := Subtype.ext rfl
  change liftedOp s ((liftedScaleInclEquiv s).symm
    ⟨twistedScaleEmbed (by linarith : s ≤ s + 1) f, hx⟩) = liftedOp s f
  rw [← he, (liftedScaleInclEquiv s).symm_apply_apply]

theorem liftedPMapScale_zero : liftedPMapScale 0 = liftedPMap := by
  refine LinearPMap.ext ?_ fun x hx hy ↦ ?_
  · ext y
    rw [liftedPMapScale_domain_eq, mem_liftedPMapScaleDomain_iff, liftedPMap_domain_eq,
      liftedPMapDomain, LinearMap.mem_range]
    constructor
    · rintro ⟨f, rfl⟩
      refine ⟨(zero_add (1 : ℝ)) ▸ f, by
        ext k; change (twistedScaleEmbed _ _).fourierCoeff k =
          (twistedScaleEmbed _ _).fourierCoeff k
        rw [twistedScaleEmbed_apply, twistedScaleEmbed_apply, fourierCoeff_cast]⟩
    · rintro ⟨f, rfl⟩
      refine ⟨(zero_add (1 : ℝ)).symm ▸ f, by
        ext k; change (twistedScaleEmbed _ _).fourierCoeff k =
          (twistedScaleEmbed _ _).fourierCoeff k
        rw [twistedScaleEmbed_apply, twistedScaleEmbed_apply, fourierCoeff_cast]⟩
  · obtain ⟨f, hf⟩ :=
      (mem_liftedPMapScaleDomain_iff 0 x).mp (liftedPMapScale_domain_eq 0 ▸ hx)
    have hmem0 : twistedScaleEmbed (by linarith : (0 : ℝ) ≤ 0 + 1) f ∈
        (liftedPMapScale 0).domain :=
      liftedPMapScale_domain_eq 0 ▸ (mem_liftedPMapScaleDomain_iff 0 _).mpr ⟨f, rfl⟩
    have hsub1 : (⟨x, hx⟩ : (liftedPMapScale 0).domain) =
        ⟨twistedScaleEmbed (by linarith : (0 : ℝ) ≤ 0 + 1) f, hmem0⟩ := Subtype.ext hf.symm
    have hf' : twistedScaleEmbed zero_le_one ((zero_add (1 : ℝ)) ▸ f) = x := by
      rw [← hf]; ext k; simp only [twistedScaleEmbed_apply, fourierCoeff_cast]
    have hmem : twistedScaleEmbed zero_le_one ((zero_add (1 : ℝ)) ▸ f) ∈ liftedPMap.domain := by
      rw [liftedPMap_domain_eq, liftedPMapDomain, LinearMap.mem_range]; exact ⟨_, rfl⟩
    have hsub2 : (⟨x, hy⟩ : liftedPMap.domain) =
        ⟨twistedScaleEmbed zero_le_one ((zero_add (1 : ℝ)) ▸ f), hmem⟩ := Subtype.ext hf'.symm
    rw [hsub1, liftedPMapScale_apply 0 f hmem0, hsub2, liftedPMap_apply]
    ext k; simp only [liftedOp_fourierCoeff, liftedOpOne_fourierCoeff, fourierCoeff_cast]

private lemma weightMul_bound (s : ℝ) (k : ℤ) :
    twistedWeight 1 k * ‖(twistedWeight s k : ℂ)‖ ≤ 1 * twistedWeight (s + 1) k := by
  rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (twistedWeight_pos s k).le,
    add_comm s 1, twistedWeight_add]

private lemma weightInvMul_bound (s : ℝ) (k : ℤ) :
    twistedWeight (s + 1) k * ‖((twistedWeight s k : ℂ))⁻¹‖ ≤ 1 * twistedWeight 1 k := by
  rw [one_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (twistedWeight_pos s k).le,
    twistedWeight_add]
  have hw : twistedWeight s k ≠ 0 := (twistedWeight_pos s k).ne'
  rw [mul_assoc, mul_comm (twistedWeight 1 k), ← mul_assoc, mul_inv_cancel₀ hw, one_mul]

private noncomputable def weightedScaleToOne (s : ℝ) :
    WeightedL2Seq (s + 1) →L[ℂ] WeightedL2Seq 1 :=
  weightedDiagCLM (fun k : ℤ ↦ (twistedWeight s k : ℂ)) 1 zero_le_one (weightMul_bound s)

private noncomputable def weightedOneToScale (s : ℝ) :
    WeightedL2Seq 1 →L[ℂ] WeightedL2Seq (s + 1) :=
  weightedDiagCLM (fun k : ℤ ↦ ((twistedWeight s k : ℂ))⁻¹) 1 zero_le_one (weightInvMul_bound s)

private lemma liftedPMapScale_eq_unitaryConj (s : ℝ) :
    liftedPMapScale s = LinearPMap.unitaryConj (l2ToTwistedSobolev s) seqDiagPMap := by
  refine LinearPMap.ext ?_ fun x hx hy ↦ ?_
  · ext y
    rw [LinearPMap.mem_unitaryConj_domain_iff, liftedPMapScale_domain_eq,
      mem_liftedPMapScaleDomain_iff, seqDiagPMap_domain_eq, mem_seqDiagDomain_iff]
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨weightedScaleToOne s f.fourierCoeff, by
        ext k; simp [seqDiagInclL2_apply, weightedScaleToOne]⟩
    · rintro ⟨a, ha⟩
      refine ⟨⟨weightedOneToScale s a⟩, ?_⟩
      have ha' := congrArg (l2ToTwistedSobolev s) ha
      rw [(l2ToTwistedSobolev s).apply_symm_apply] at ha'
      rw [← ha']; ext k; simp [seqDiagInclL2_apply, weightedOneToScale]
  · obtain ⟨f, hf⟩ :=
      (mem_liftedPMapScaleDomain_iff s x).mp (liftedPMapScale_domain_eq s ▸ hx)
    have hmem0 : twistedScaleEmbed (by linarith : s ≤ s + 1) f ∈ (liftedPMapScale s).domain :=
      liftedPMapScale_domain_eq s ▸ (mem_liftedPMapScaleDomain_iff s _).mpr ⟨f, rfl⟩
    have hsub1 : (⟨x, hx⟩ : (liftedPMapScale s).domain) =
        ⟨twistedScaleEmbed (by linarith : s ≤ s + 1) f, hmem0⟩ := Subtype.ext hf.symm
    rw [hsub1, liftedPMapScale_apply s f hmem0, LinearPMap.unitaryConj_apply]
    have hmem : seqDiagInclL2 (weightedScaleToOne s f.fourierCoeff) ∈ seqDiagPMap.domain :=
      seqDiagPMap_domain_eq ▸ (mem_seqDiagDomain_iff _).mpr ⟨_, rfl⟩
    have hsub2 : (⟨(l2ToTwistedSobolev s).symm x,
        (LinearPMap.mem_unitaryConj_domain_iff).mp hy⟩ : seqDiagPMap.domain) =
        ⟨seqDiagInclL2 (weightedScaleToOne s f.fourierCoeff), hmem⟩ := by
      ext k
      change (l2ToTwistedSobolev s).symm x k =
        seqDiagInclL2 (weightedScaleToOne s f.fourierCoeff) k
      rw [← hf]; simp [seqDiagInclL2_apply, weightedScaleToOne]
    rw [hsub2, seqDiagPMap_apply (weightedScaleToOne s f.fourierCoeff) hmem]
    ext k
    have hw : (twistedWeight s k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (twistedWeight_pos s k).ne'
    simp only [l2ToTwistedSobolev_fourierCoeff, seqDiagOpToL2_apply, weightedScaleToOne,
      weightedDiagCLM_apply, liftedOp_fourierCoeff]
    rw [mul_left_comm ((k : ℂ) + 1 / 2), inv_mul_cancel_left₀ hw]

/-- The domain $H^{s+1}_{1/2}$ of $\widetilde{A}_s$ is dense in $H^s_{1/2}$. -/
theorem liftedPMapScale_dense (s : ℝ) :
    Dense ((liftedPMapScale s).domain : Set (TwistedSobolevSpace s)) := by
  rw [liftedPMapScale_eq_unitaryConj]
  exact LinearPMap.dense_unitaryConj_domain (l2ToTwistedSobolev s) seqDiagPMap seqDiagPMap_dense

/-- $\widetilde{A}_s$ is self-adjoint on $H^s_{1/2}$ with domain $H^{s+1}_{1/2}$. -/
theorem liftedPMapScale_isSelfAdjoint (s : ℝ) : IsSelfAdjoint (liftedPMapScale s) := by
  rw [liftedPMapScale_eq_unitaryConj]
  exact LinearPMap.isSelfAdjoint_unitaryConj seqDiagPMap_isSelfAdjoint

/-- The lifted resolvent $(\widetilde{A}_s - \lambda)^{-1}$ on $H^s_{1/2}$. -/
noncomputable def liftedResolventScale (s : ℝ) (lam : ℂ) :
    TwistedSobolevSpace s →L[ℂ] TwistedSobolevSpace s :=
  (l2ToTwistedSobolev s).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((seqResolvent lam).comp
      (l2ToTwistedSobolev s).symm.toContinuousLinearEquiv.toContinuousLinearMap)

@[simp]
theorem liftedResolventScale_fourierCoeff (s : ℝ) (lam : ℂ)
    (g : TwistedSobolevSpace s) (k : ℤ) :
    (liftedResolventScale s lam g).fourierCoeff k =
      ((k : ℂ) + 1 / 2 - lam)⁻¹ * g.fourierCoeff k := by
  have hw : (twistedWeight s k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (twistedWeight_pos s k).ne'
  simp only [liftedResolventScale, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    l2ToTwistedSobolev_fourierCoeff, seqResolvent_apply, l2ToTwistedSobolev_symm_apply]
  rw [mul_left_comm ((k : ℂ) + 1 / 2 - lam)⁻¹, inv_mul_cancel_left₀ hw]

theorem liftedResolventScale_zero (lam : ℂ) :
    liftedResolventScale 0 lam = liftedResolvent lam := by ext g k; simp

private lemma conj_seqResolvent_eq_liftedResolventScale (s : ℝ) (lam : ℂ) :
    (l2ToTwistedSobolev s).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((-seqResolvent lam).comp
          (l2ToTwistedSobolev s).symm.toContinuousLinearEquiv.toContinuousLinearMap) =
      -liftedResolventScale s lam := by
  ext g k
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    l2ToTwistedSobolev_fourierCoeff, lp.coeFn_neg, Pi.neg_apply, seqResolvent_apply,
    l2ToTwistedSobolev_symm_apply, fourierCoeff_neg, liftedResolventScale_fourierCoeff]
  have hw : (twistedWeight s k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (twistedWeight_pos s k).ne'
  rw [mul_neg, mul_left_comm ((k : ℂ) + 1 / 2 - lam)⁻¹, inv_mul_cancel_left₀ hw]

/-- Exact resolvent characterization of $\widetilde{A}_s$ on $H^s_{1/2}$. -/
theorem liftedPMapScale_isResolventAt (s : ℝ) (lam : ℂ)
    (hlam : ∀ k : ℤ, ((k : ℂ) + 1 / 2) ≠ lam) :
    LinearPMap.IsResolventAt (liftedPMapScale s) lam (-liftedResolventScale s lam) := by
  rw [liftedPMapScale_eq_unitaryConj, ← conj_seqResolvent_eq_liftedResolventScale s lam]
  exact isResolventAt_unitaryConj (l2ToTwistedSobolev s) (seqDiagPMap_isResolventAt lam hlam)

/-- Resolvent set characterization $\rho(\widetilde{A}_s) =
\mathbb{C} \setminus \{k + \tfrac{1}{2} : k \in \mathbb{Z}\}$ for arbitrary $s \in \mathbb{R}$. -/
theorem liftedPMapScale_mem_resolventSet_iff (s : ℝ) (lam : ℂ) :
    lam ∈ (liftedPMapScale s).resolventSet ↔ ∀ k : ℤ, ((k : ℂ) + 1 / 2) ≠ lam := by
  rw [liftedPMapScale_eq_unitaryConj, mem_resolventSet_unitaryConj_iff,
    seqDiagPMap_mem_resolventSet_iff]

/-- On $\rho(\widetilde{A}_s)$, `(liftedPMapScale s).resolvent lam` equals
`-liftedResolventScale s lam`. -/
theorem liftedPMapScale_resolvent_eq (s : ℝ) (lam : ℂ)
    (hlam : ∀ k : ℤ, ((k : ℂ) + 1 / 2) ≠ lam) :
    (liftedPMapScale s).resolvent lam = -liftedResolventScale s lam :=
  LinearPMap.resolvent_eq_of_isResolventAt (liftedPMapScale_isResolventAt s lam hlam)

/-- Spectrum of $\widetilde{A}_s$:
$\sigma(\widetilde{A}_s) = \{k + \tfrac{1}{2} : k \in \mathbb{Z}\}$. -/
theorem liftedPMapScale_spectrum (s : ℝ) :
    (liftedPMapScale s).spectrum = {z : ℂ | ∃ k : ℤ, z = (k : ℂ) + 1 / 2} := by
  ext z
  simp only [LinearPMap.mem_spectrum_iff, liftedPMapScale_mem_resolventSet_iff, not_forall,
    not_not, Set.mem_ofPred_eq, eq_comm]

theorem zero_mem_liftedPMapScale_resolventSet (s : ℝ) :
    (0 : ℂ) ∈ (liftedPMapScale s).resolventSet := by
  rw [liftedPMapScale_eq_unitaryConj, mem_resolventSet_unitaryConj_iff]
  exact zero_mem_seqDiagPMap_resolventSet

/-- $\widetilde{A}_s$ has compact resolvent on $H^s_{1/2}$ for every $s \in \mathbb{R}$. -/
theorem liftedPMapScale_hasCompactResolvent (s : ℝ) :
    (liftedPMapScale s).HasCompactResolvent := by
  rw [liftedPMapScale_eq_unitaryConj, hasCompactResolvent_unitaryConj_iff]
  exact seqDiagPMap_hasCompactResolvent

private lemma norm_seqResolvent_zero_apply_le (b : lp (fun _ : ℤ ↦ ℂ) 2) :
    ‖seqResolvent 0 b‖ ≤ 2 * ‖b‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.hasSum_norm hp (seqResolvent 0 b)
  have h2 := (lp.hasSum_norm hp b).mul_left ((2 : ℝ) ^ 2)
  have hts : ∑' k : ℤ, ‖seqResolvent 0 b k‖ ^ (2 : ℝ≥0∞).toReal ≤
      ∑' k : ℤ, (2 : ℝ) ^ 2 * ‖b k‖ ^ (2 : ℝ≥0∞).toReal := by
    refine h1.summable.tsum_le_tsum (fun k ↦ ?_) h2.summable
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, seqResolvent_apply, sub_zero, norm_mul,
      mul_pow]
    have hge : (1 / 2 : ℝ) ≤ |(k : ℝ) + 1 / 2| := by
      rcases le_or_gt (0 : ℤ) k with hk | hk
      · have : (0 : ℝ) ≤ k := by exact_mod_cast hk
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
        rw [abs_of_neg (by linarith)]; linarith
    have hinv : ‖((k : ℂ) + 1 / 2)⁻¹‖ ≤ 2 := by
      have hreal : ((k : ℂ) + 1 / 2) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hreal, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      exact (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hge).trans (by norm_num)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hinv 2) (sq_nonneg _)
  rw [h1.tsum_eq, h2.tsum_eq] at hts
  have hsq : ‖seqResolvent 0 b‖ ^ 2 ≤ (2 * ‖b‖) ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow] using hts
  nlinarith [norm_nonneg (seqResolvent 0 b), norm_nonneg b]

/-- Resolvent norm bound $\|(\widetilde{A}_s)^{-1}\|_{H^s \to H^s} \le 2$ at $\lambda = 0$. -/
theorem norm_liftedPMapScale_resolvent_zero_le (s : ℝ) :
    ‖(liftedPMapScale s).resolvent 0‖ ≤ 2 := by
  have h0 : ∀ k : ℤ, ((k : ℂ) + 1 / 2) ≠ 0 :=
    (liftedPMapScale_mem_resolventSet_iff s 0).mp (zero_mem_liftedPMapScale_resolventSet s)
  rw [liftedPMapScale_resolvent_eq s 0 h0]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun g ↦ ?_
  rw [neg_apply, norm_neg]
  change ‖l2ToTwistedSobolev s (seqResolvent 0 ((l2ToTwistedSobolev s).symm g))‖ ≤ 2 * ‖g‖
  rw [(l2ToTwistedSobolev s).norm_map]
  calc ‖seqResolvent 0 ((l2ToTwistedSobolev s).symm g)‖
      ≤ 2 * ‖(l2ToTwistedSobolev s).symm g‖ := norm_seqResolvent_zero_apply_le _
    _ = 2 * ‖g‖ := by rw [(l2ToTwistedSobolev s).symm.norm_map]

/-- The domain $H^1_{1/2}$ of $\widetilde{A}$ is dense in $H^0_{1/2}$. -/
theorem liftedPMap_dense : Dense (liftedPMap.domain : Set (TwistedSobolevSpace 0)) := by
  rw [← liftedPMapScale_zero]; exact liftedPMapScale_dense 0

/-- **Proposition 4.6(2)**: $\widetilde{A}$ is self-adjoint on $H^0_{1/2}$. -/
theorem liftedPMap_isSelfAdjoint : IsSelfAdjoint liftedPMap := by
  rw [← liftedPMapScale_zero]; exact liftedPMapScale_isSelfAdjoint 0

/-- Exact resolvent characterization of $\widetilde{A}$ on $H^0_{1/2}$. -/
theorem liftedPMap_isResolventAt (lam : ℂ) (hlam : ∀ k : ℤ, ((k : ℂ) + 1 / 2) ≠ lam) :
    LinearPMap.IsResolventAt liftedPMap lam (-liftedResolvent lam) := by
  rw [← liftedPMapScale_zero, ← liftedResolventScale_zero]
  exact liftedPMapScale_isResolventAt 0 lam hlam

/-- Resolvent set characterization
$\rho(\widetilde{A}) = \mathbb{C} \setminus \{k + \tfrac{1}{2}\}$. -/
theorem liftedPMap_mem_resolventSet_iff (lam : ℂ) :
    lam ∈ liftedPMap.resolventSet ↔ ∀ k : ℤ, ((k : ℂ) + 1 / 2) ≠ lam := by
  rw [← liftedPMapScale_zero]; exact liftedPMapScale_mem_resolventSet_iff 0 lam

/-- On $\rho(\widetilde{A})$, `liftedPMap.resolvent lam` equals `-liftedResolvent lam`. -/
theorem liftedPMap_resolvent_eq (lam : ℂ) (hlam : ∀ k : ℤ, ((k : ℂ) + 1 / 2) ≠ lam) :
    liftedPMap.resolvent lam = -liftedResolvent lam := by
  rw [← liftedPMapScale_zero, liftedPMapScale_resolvent_eq 0 lam hlam, liftedResolventScale_zero]

/-- The spectrum of $\widetilde{A}$ is
$\sigma(\widetilde{A}) = \{k + \tfrac{1}{2} : k \in \mathbb{Z}\}$. -/
theorem liftedPMap_spectrum :
    liftedPMap.spectrum = {z : ℂ | ∃ k : ℤ, z = (k : ℂ) + 1 / 2} := by
  rw [← liftedPMapScale_zero]; exact liftedPMapScale_spectrum 0

/-- **Remark 4.3**: $0 \in \rho(\widetilde{A})$. -/
theorem zero_mem_liftedPMap_resolventSet : (0 : ℂ) ∈ liftedPMap.resolventSet := by
  rw [← liftedPMapScale_zero]; exact zero_mem_liftedPMapScale_resolventSet 0

/-- **Proposition 4.6(3)**: $\widetilde{A}$ has compact resolvent on $H^0_{1/2}$. -/
theorem liftedPMap_hasCompactResolvent : liftedPMap.HasCompactResolvent := by
  rw [← liftedPMapScale_zero]; exact liftedPMapScale_hasCompactResolvent 0

/-! ### 6. General-Scale Orthonormal Eigenbasis on $H^s_{1/2}$ and Unitary Conjugate -/

private lemma basisMode_fourierCoeff_of_ne {s : ℝ} {k m : ℤ} (hmk : m ≠ k) :
    ((twistedWeight (-s) k : ℂ) • twistedSobolevMode s k).fourierCoeff m = 0 := by
  rw [fourierCoeff_smul, twistedSobolevMode_fourierCoeff,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hmk), mul_zero]

/-- The orthonormal eigenbasis $\{w_{-s}(k)\psi_k\}_{k \in \mathbb{Z}}$ of $H^s_{1/2}$
for arbitrary $s \in \mathbb{R}$. -/
noncomputable def twistedSobolevBasis (s : ℝ) : HilbertBasis ℤ ℂ (TwistedSobolevSpace s) :=
  HilbertBasis.mk
    (v := fun k : ℤ ↦ (twistedWeight (-s) k : ℂ) • twistedSobolevMode s k)
    (by
      rw [orthonormal_iff_ite]; intro j k
      rw [twistedSobolevSpace_inner_tsum, tsum_eq_single k]
      · simp only [fourierCoeff_smul, twistedSobolevMode_fourierCoeff, mul_ite, mul_one, mul_zero]
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte, Complex.conj_ofReal]
          have hmul : (((1 + ((j : ℝ) + 1 / 2) ^ 2) ^ s : ℝ) : ℂ) =
              ((twistedWeight s j : ℂ) * (twistedWeight s j : ℂ)) := by
            rw [← sq, ← Complex.ofReal_pow, twistedWeight_sq]
          have hwt : twistedWeight s j * twistedWeight (-s) j = 1 := by
            rw [← twistedWeight_add, add_neg_cancel, twistedWeight_zero]
          calc (((1 + ((j : ℝ) + 1 / 2) ^ 2) ^ s : ℝ) : ℂ) *
                ((twistedWeight (-s) j : ℂ) * (twistedWeight (-s) j : ℂ))
              = (((twistedWeight s j * twistedWeight (-s) j : ℝ) : ℂ)) ^ 2 := by
                rw [hmul]; push_cast; ring
            _ = 1 := by rw [hwt]; norm_num
        · simp [Ne.symm hjk, hjk]
      · intro m hmk; rw [basisMode_fourierCoeff_of_ne hmk, mul_zero, mul_zero])
    (by
      rw [top_le_iff, ← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
      intro f hf; rw [Submodule.mem_bot]; ext k
      have horth := (Submodule.mem_orthogonal' _ _).mp hf
        ((twistedWeight (-s) k : ℂ) • twistedSobolevMode s k)
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩))
      rw [inner_eq_zero_symm, twistedSobolevSpace_inner_tsum, tsum_eq_single k] at horth
      · simp only [fourierCoeff_smul, twistedSobolevMode_fourierCoeff, ↓reduceIte, mul_one,
          Complex.conj_ofReal] at horth
        have hcoeff_ne :
            (((1 + ((k : ℝ) + 1 / 2) ^ 2) ^ s : ℝ) : ℂ) * (twistedWeight (-s) k : ℂ) ≠ 0 := by
          refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_)
            (Complex.ofReal_ne_zero.mpr (twistedWeight_pos (-s) k).ne')
          exact (Real.rpow_pos_of_pos (by linarith [sq_nonneg ((k : ℝ) + 1 / 2)]) s).ne'
        rw [← mul_assoc] at horth; rw [fourierCoeff_zero]
        exact (mul_eq_zero.mp horth).resolve_left hcoeff_ne
      · intro m hmk; rw [basisMode_fourierCoeff_of_ne hmk, map_zero, zero_mul, mul_zero])

@[simp]
theorem twistedSobolevBasis_apply (s : ℝ) (k : ℤ) :
    twistedSobolevBasis s k = (twistedWeight (-s) k : ℂ) • twistedSobolevMode s k := by
  simp [twistedSobolevBasis]

theorem twistedSobolevBasis_fourierCoeff (s : ℝ) (k j : ℤ) :
    (twistedSobolevBasis s k).fourierCoeff j =
      if j = k then (twistedWeight (-s) k : ℂ) else 0 := by
  rw [twistedSobolevBasis_apply, fourierCoeff_smul, twistedSobolevMode_fourierCoeff]
  split_ifs <;> simp

private lemma twistedScaleEmbed_basisMode (s : ℝ) (k : ℤ) :
    twistedScaleEmbed (by linarith : s ≤ s + 1)
        ((twistedWeight (-s) k : ℂ) • twistedSobolevMode (s + 1) k) =
      twistedSobolevBasis s k := by
  ext j
  rw [twistedScaleEmbed_apply, fourierCoeff_smul, twistedSobolevMode_fourierCoeff,
    twistedSobolevBasis_apply, fourierCoeff_smul, twistedSobolevMode_fourierCoeff]

theorem twistedSobolevBasis_mem_domain (s : ℝ) (k : ℤ) :
    twistedSobolevBasis s k ∈ (liftedPMapScale s).domain := by
  rw [liftedPMapScale_domain_eq, mem_liftedPMapScaleDomain_iff]
  exact ⟨(twistedWeight (-s) k : ℂ) • twistedSobolevMode (s + 1) k, twistedScaleEmbed_basisMode s k⟩

theorem liftedPMapScale_twistedSobolevBasis (s : ℝ) (k : ℤ) :
    liftedPMapScale s ⟨twistedSobolevBasis s k, twistedSobolevBasis_mem_domain s k⟩ =
      ((k : ℂ) + 1 / 2) • twistedSobolevBasis s k := by
  have hmem : twistedScaleEmbed (by linarith : s ≤ s + 1)
      ((twistedWeight (-s) k : ℂ) • twistedSobolevMode (s + 1) k) ∈ (liftedPMapScale s).domain :=
    liftedPMapScale_domain_eq s ▸ (mem_liftedPMapScaleDomain_iff s _).mpr ⟨_, rfl⟩
  have hsub : (⟨twistedSobolevBasis s k, twistedSobolevBasis_mem_domain s k⟩ :
      (liftedPMapScale s).domain) = ⟨twistedScaleEmbed (by linarith : s ≤ s + 1)
        ((twistedWeight (-s) k : ℂ) • twistedSobolevMode (s + 1) k), hmem⟩ :=
    Subtype.ext (twistedScaleEmbed_basisMode s k).symm
  rw [hsub, liftedPMapScale_apply]; ext j
  simp only [liftedOp_fourierCoeff, fourierCoeff_smul, twistedSobolevMode_fourierCoeff,
    twistedSobolevBasis_apply]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, mul_one]
  · simp [hjk]

noncomputable instance instCompleteSpaceTwistedHilbertSpace :
    CompleteSpace TwistedHilbertSpace :=
  Metric.complete_of_cauchySeq_tendsto fun f hf ↦ by
    have hfc : CauchySeq (fun n ↦ twistedFourierMap (f n)) := by
      rw [Metric.cauchySeq_iff] at hf ⊢; intro ε hε; rcases hf ε hε with ⟨N, hN⟩
      exact ⟨N, fun m hm n hn ↦ by simpa [twistedFourierMap.isometry.dist_eq] using hN m hm n hn⟩
    rcases cauchySeq_tendsto_of_complete hfc with ⟨a, ha⟩
    refine ⟨twistedFourierMap.symm a, ?_⟩
    rw [Metric.tendsto_nhds] at ha ⊢; intro ε hε
    filter_upwards [ha ε hε] with n hn
    simpa [← twistedFourierMap.isometry.dist_eq, twistedFourierMap.apply_symm_apply] using hn

/-- The lifted operator $\widetilde{A}$ transported along `twistedSobolevZeroEquiv` to act
directly as a `LinearPMap` on $H_{1/2} \subset L^2([0,1], dx)$. -/
noncomputable def twistedHilbertPMap : TwistedHilbertSpace →ₗ.[ℂ] TwistedHilbertSpace :=
  LinearPMap.unitaryConj twistedSobolevZeroEquiv liftedPMap

theorem twistedHilbertPMap_isSelfAdjoint : IsSelfAdjoint twistedHilbertPMap :=
  LinearPMap.isSelfAdjoint_unitaryConj liftedPMap_isSelfAdjoint

theorem twistedHilbertPMap_hasCompactResolvent : twistedHilbertPMap.HasCompactResolvent :=
  (hasCompactResolvent_unitaryConj_iff twistedSobolevZeroEquiv liftedPMap).mpr
    liftedPMap_hasCompactResolvent

/-- Resolvent set characterization of $\widetilde{A}$ on $H_{1/2} \subset L^2([0,1], dx)$. -/
theorem twistedHilbertPMap_mem_resolventSet_iff (lam : ℂ) :
    lam ∈ twistedHilbertPMap.resolventSet ↔ ∀ k : ℤ, ((k : ℂ) + 1 / 2) ≠ lam := by
  rw [twistedHilbertPMap, mem_resolventSet_unitaryConj_iff, liftedPMap_mem_resolventSet_iff]

/-- Spectrum of $\widetilde{A}$ on $H_{1/2} \subset L^2([0,1], dx)$. -/
theorem twistedHilbertPMap_spectrum :
    twistedHilbertPMap.spectrum = {z : ℂ | ∃ k : ℤ, z = (k : ℂ) + 1 / 2} := by
  ext z
  simp only [LinearPMap.mem_spectrum_iff, twistedHilbertPMap_mem_resolventSet_iff, not_forall,
    not_not, Set.mem_ofPred_eq, eq_comm]

end

end Papers.arxiv_2601_10753
