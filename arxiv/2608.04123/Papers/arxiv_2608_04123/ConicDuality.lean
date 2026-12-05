module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yiqi Tian and Bo Zeng, "A Primal Perspective on Distributionally Robust Optimization: An
Investigation on Modeling and Solution Strategies", arXiv:2608.04123 (2026-08-04),
https://arxiv.org/abs/2608.04123. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/


public import PaperLib.Optimization.Conic.Duality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2608_04123.MomentRegularity

/-!
# Conic RO and Standard DRO Dual Reformulations

Lean 4 formalization of Section 3.1 (Theorem 1, `\label{linear-robust}`, Appendix A.1
`\label{app:proof-thm32}`) and Section 3.2 (Theorem 2, `\label{linear-dro}`, Appendix A.2
`\label{app:proof-thm34}`) of Yiqi Tian and Bo Zeng, *A Primal Perspective on Distributionally
Robust Optimization: An Investigation on Modeling and Solution Strategies*, `arXiv:2608.04123`.

## Main declarations

In namespace `Papers.«arxiv-2608.04123»`:
- `conicUncertaintySet`, `isClosed_conicUncertaintySet`, `roDualFeasible`,
  `conic_ro_sSup_eq_dual_min`, `linear_robust_row_iff`, `linear_robust_iff`,
  `linear_robust_optVal_eq`, `linear_robust_euclidean_iff`.
- `droDualFeasible`, `isMomentRegular_conic_linear`, `linear_dro_row_iff_of_integrable`,
  `linear_dro_row_iff`, `linear_dro_iff`, `linear_dro_optVal_eq`, `linear_dro_euclidean_iff`,
  `planarBoxMap`, `linear_dro_coupled_witness_finTwo`.

## Source correspondence

- `\label{linear-robust}`, `\label{eq_RO_duality_reform}`, `\label{app:proof-thm32}`:
  `conicUncertaintySet`, `roDualFeasible`, `conic_ro_sSup_eq_dual_min`, `linear_robust_row_iff`,
  `linear_robust_iff`, `linear_robust_optVal_eq`, `linear_robust_euclidean_iff`.
- `\label{linear-dro}`, `\label{eq_DRO_reform}`, `\label{app:proof-thm34}`:
  `droDualFeasible`, `isMomentRegular_conic_linear`, `linear_dro_row_iff_of_integrable`,
  `linear_dro_row_iff`, `linear_dro_iff`, `linear_dro_optVal_eq`, `linear_dro_euclidean_iff`,
  `planarBoxMap`, `linear_dro_coupled_witness_finTwo`.

## Scope notes

- Theorem 2 (`\label{linear-dro}`) explicitly invokes standing Assumption 1(ii)
  (`\label{assumption:regularity}`) as in Appendix A.2 (`linear_dro_row_iff_of_integrable`,
  `linear_dro_row_iff`, `linear_dro_iff`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2608_04123

/-! ### 3. Section 3.1 and Appendix A.1: Conic RO Strong Duality Reformulation (Theorem 1) -/

section ConicRobustOptimization

section ConicDefs
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Conic uncertainty set `{a : E | d - D a ∈ K}` (`\label{linear-robust}`). -/
def conicUncertaintySet (K : ProperCone ℝ F) (D : E →L[ℝ] F) (d : F) : Set E :=
  {a : E | d - D a ∈ K}

/-- Definitional set equality for `Papers.«arxiv-2608.04123».conicUncertaintySet`. -/
lemma conicUncertaintySet_def (K : ProperCone ℝ F) (D : E →L[ℝ] F) (d : F) :
    conicUncertaintySet K D d = {a : E | d - D a ∈ K} := rfl

/-- Membership characterization for `Papers.«arxiv-2608.04123».conicUncertaintySet`. -/
@[simp, grind =] lemma mem_conicUncertaintySet_iff {K : ProperCone ℝ F} {D : E →L[ℝ] F} {d : F}
    {a : E} : a ∈ conicUncertaintySet K D d ↔ d - D a ∈ K := .rfl

/-- Every conic uncertainty set `conicUncertaintySet K D d` is closed. -/
theorem isClosed_conicUncertaintySet (K : ProperCone ℝ F) (D : E →L[ℝ] F) (d : F) :
    IsClosed (conicUncertaintySet K D d) :=
  K.isClosed.preimage (continuous_const.sub D.continuous)
end ConicDefs

section ConicRow
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma conic_weak_duality_pointwise [CompleteSpace F]
    {K : ProperCone ℝ F} {D : E →L[ℝ] F} {d p : F} {x a : E}
    (ha : a ∈ conicUncertaintySet K D d) (hp : p ∈ ProperCone.innerDual (K : Set F))
    (hadj : D.adjoint p = x) : inner ℝ a x ≤ inner ℝ p d := by
  have hnn : 0 ≤ inner ℝ (d - D a) p := hp (mem_conicUncertaintySet_iff.mp ha)
  rw [inner_sub_left, ← D.adjoint_inner_right, hadj, real_inner_comm p d] at hnn; linarith

private lemma exists_dual_certificate_of_forall_inner_le [FiniteDimensional ℝ F]
    {K : ProperCone ℝ F} {D : E →L[ℝ] F} {d : F}
    (hSlater : ∃ a₀ : E, d - D a₀ ∈ interior (K : Set F)) (x : E) {b : ℝ}
    (hle : ∀ a ∈ conicUncertaintySet K D d, inner ℝ a x ≤ b) :
    ∃ p ∈ ProperCone.innerDual (K : Set F), D.adjoint p = x ∧ inner ℝ p d ≤ b := by
  obtain ⟨a₀, ha₀_int⟩ := hSlater
  let H := WithLp 2 (E × F)
  let Kprod : ProperCone ℝ H := (⊤ : ProperCone ℝ E).prodLp K
  let A : H →L[ℝ] F := D.comp (WithLp.fstL 2 ℝ E F) + WithLp.sndL 2 ℝ E F
  let c : H := WithLp.toLp 2 (-x, 0)
  have htop_coe : ((⊤ : ProperCone ℝ E) : Set E) = Set.univ := rfl
  have hz₀_int : WithLp.toLp 2 (a₀, d - D a₀) ∈ interior (Kprod : Set H) :=
    ProperCone.mem_interior_prodLp_iff.mpr ⟨by rw [htop_coe, interior_univ]; trivial, ha₀_int⟩
  have hPSlater : Kprod.HasPrimalSlater A d :=
    ProperCone.hasPrimalSlater_iff.mpr
      ⟨WithLp.toLp 2 (a₀, d - D a₀), hz₀_int, by change D a₀ + (d - D a₀) = d; abel⟩
  have hbound_primal : ((-b : ℝ) : EReal) ≤ Kprod.primalOptVal A d c := by
    refine ProperCone.le_primalOptVal_iff.mpr fun z hz ↦ ?_
    obtain ⟨hzK, hAz⟩ := ProperCone.mem_primalFeasible_iff.mp hz
    have hAz_eq : D z.fst + z.snd = d := hAz
    have ha_mem : z.fst ∈ conicUncertaintySet K D d := by
      rw [mem_conicUncertaintySet_iff, show d - D z.fst = z.snd by rw [← hAz_eq]; abel]
      exact (ProperCone.mem_prodLp_iff.mp hzK).2
    rw [WithLp.prod_inner_apply]
    simpa [c, real_inner_comm] using EReal.coe_le_coe_iff.mpr (neg_le_neg (hle z.fst ha_mem))
  obtain ⟨y, hyOpt, hyVal⟩ := hPSlater.exists_isDualOptimal_of_bot_lt_primalOptVal
    ((EReal.bot_lt_coe (-b)).trans_le hbound_primal)
  have hyFeas : y ∈ Kprod.dualFeasible A c := (ProperCone.isDualOptimal_iff.mp hyOpt).1
  rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_prodLp,
    ProperCone.mem_prodLp_iff] at hyFeas
  obtain ⟨hfst_dual, hsnd_dual⟩ := hyFeas
  have hAadj_eq : A.adjoint y = WithLp.toLp 2 (D.adjoint y, y) := ext_inner_left ℝ fun z ↦ by
    rw [A.adjoint_inner_right, WithLp.prod_inner_apply]
    change inner ℝ (D z.fst + z.snd) y = inner ℝ z.fst (D.adjoint y) + inner ℝ z.snd y
    rw [inner_add_left, ← D.adjoint_inner_right]
  rw [hAadj_eq] at hfst_dual hsnd_dual
  have hfst_zero : -x - D.adjoint y = 0 := by
    have hmem : -x - D.adjoint y ∈ ProperCone.innerDual ((⊤ : ProperCone ℝ E) : Set E) := hfst_dual
    have hle0 : 0 ≤ inner ℝ (-(-x - D.adjoint y)) (-x - D.adjoint y) :=
      hmem (by trivial : -(-x - D.adjoint y) ∈ (⊤ : ProperCone ℝ E))
    rw [inner_neg_left, neg_nonneg] at hle0; exact real_inner_self_nonpos.mp hle0
  have hsnd_eq : (c - WithLp.toLp 2 (D.adjoint y, y)).snd = -y := zero_sub y
  have hp_adj : D.adjoint (-y) = x := by
    rw [map_neg, neg_eq_iff_eq_neg]; exact (sub_eq_zero.mp hfst_zero).symm
  have hle_real : -b ≤ inner ℝ d y := EReal.coe_le_coe_iff.mp (hbound_primal.trans_eq hyVal.symm)
  refine ⟨-y, hsnd_eq ▸ hsnd_dual, hp_adj, ?_⟩
  rw [inner_neg_left, real_inner_comm d y]; linarith

/-- **Strong conic RO duality and dual attainment** (Appendix A.1, `\label{app:proof-thm32}`). -/
theorem conic_ro_sSup_eq_dual_min [FiniteDimensional ℝ F] {K : ProperCone ℝ F} {D : E →L[ℝ] F}
    {d : F} (hSlater : ∃ a₀ : E, d - D a₀ ∈ interior (K : Set F)) {x : E}
    (hbdd : BddAbove ((fun a ↦ inner ℝ a x) '' conicUncertaintySet K D d)) :
    ∃ p ∈ ProperCone.innerDual (K : Set F), D.adjoint p = x ∧
      sSup ((fun a ↦ inner ℝ a x) '' conicUncertaintySet K D d) = inner ℝ p d ∧
      ∀ q ∈ ProperCone.innerDual (K : Set F), D.adjoint q = x → inner ℝ p d ≤ inner ℝ q d := by
  obtain ⟨a₀, ha₀⟩ := hSlater
  have ha₀_mem : a₀ ∈ conicUncertaintySet K D d :=
    mem_conicUncertaintySet_iff.mpr (interior_subset ha₀)
  let val : ℝ := sSup ((fun a ↦ inner ℝ a x) '' conicUncertaintySet K D d)
  obtain ⟨p, hpK, hpadj, hp_le⟩ := exists_dual_certificate_of_forall_inner_le ⟨a₀, ha₀⟩ x
    (fun a ha ↦ le_csSup hbdd ⟨a, ha, rfl⟩)
  have hval_le_q : ∀ q ∈ ProperCone.innerDual (K : Set F), D.adjoint q = x → val ≤ inner ℝ q d :=
    fun q hqK hqadj ↦ csSup_le ⟨_, ⟨a₀, ha₀_mem, rfl⟩⟩
      (forall_mem_image.mpr fun a ha ↦ conic_weak_duality_pointwise ha hqK hqadj)
  have heq : val = inner ℝ p d := le_antisymm (hval_le_q p hpK hpadj) hp_le
  exact ⟨p, hpK, hpadj, heq, fun q hqK hqadj ↦ heq ▸ hval_le_q q hqK hqadj⟩

/-- **Rowwise conic RO equivalence** (`\label{linear-robust}`, `\label{app:proof-thm32}`). -/
theorem linear_robust_row_iff [FiniteDimensional ℝ F] {K : ProperCone ℝ F} {D : E →L[ℝ] F} {d : F}
    (hSlater : ∃ a₀ : E, d - D a₀ ∈ interior (K : Set F)) (x : E) (b : ℝ) :
    (∀ a ∈ conicUncertaintySet K D d, inner ℝ a x ≤ b) ↔
      ∃ p ∈ ProperCone.innerDual (K : Set F), D.adjoint p = x ∧ inner ℝ p d ≤ b :=
  ⟨exists_dual_certificate_of_forall_inner_le hSlater x,
    fun ⟨_, hpK, hpadj, hp_le⟩ _ ha ↦ (conic_weak_duality_pointwise ha hpK hpadj).trans hp_le⟩
end ConicRow

section ConicProgram
variable {E 𝔪 : Type*} {F : 𝔪 → Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [∀ m, NormedAddCommGroup (F m)] [∀ m, InnerProductSpace ℝ (F m)]

/-- Feasible set of the dualized conic RO program (`\eqref{eq_RO_duality_reform}`) in `(x, p)`. -/
def roDualFeasible [∀ m, CompleteSpace (F m)] (𝒳 : Set E) (K : ∀ m, ProperCone ℝ (F m))
    (D : ∀ m, E →L[ℝ] F m) (d : ∀ m, F m) (b : 𝔪 → ℝ) : Set (E × (∀ m, F m)) :=
  {xp | xp.1 ∈ 𝒳 ∧ ∀ m, xp.2 m ∈ ProperCone.innerDual (K m : Set (F m)) ∧
    (D m).adjoint (xp.2 m) = xp.1 ∧ inner ℝ (xp.2 m) (d m) ≤ b m}

/-- Definitional set equality for `Papers.«arxiv-2608.04123».roDualFeasible`. -/
lemma roDualFeasible_def [∀ m, CompleteSpace (F m)] (𝒳 : Set E) (K : ∀ m, ProperCone ℝ (F m))
    (D : ∀ m, E →L[ℝ] F m) (d : ∀ m, F m) (b : 𝔪 → ℝ) :
    roDualFeasible 𝒳 K D d b =
      {xp | xp.1 ∈ 𝒳 ∧ ∀ m, xp.2 m ∈ ProperCone.innerDual (K m : Set (F m)) ∧
        (D m).adjoint (xp.2 m) = xp.1 ∧ inner ℝ (xp.2 m) (d m) ≤ b m} := rfl

/-- Membership characterization for `Papers.«arxiv-2608.04123».roDualFeasible`. -/
@[simp, grind =]
lemma mem_roDualFeasible_iff [∀ m, CompleteSpace (F m)] {𝒳 : Set E}
    {K : ∀ m, ProperCone ℝ (F m)} {D : ∀ m, E →L[ℝ] F m} {d : ∀ m, F m} {b : 𝔪 → ℝ}
    {xp : E × (∀ m, F m)} :
    xp ∈ roDualFeasible 𝒳 K D d b ↔
      xp.1 ∈ 𝒳 ∧ ∀ m, xp.2 m ∈ ProperCone.innerDual (K m : Set (F m)) ∧
        (D m).adjoint (xp.2 m) = xp.1 ∧ inner ℝ (xp.2 m) (d m) ≤ b m := .rfl

/-- **Theorem 1 (Conic RO Feasibility Equivalence, `\label{linear-robust}`)** -/
theorem linear_robust_iff [∀ m, FiniteDimensional ℝ (F m)] {𝒳 : Set E}
    {K : ∀ m, ProperCone ℝ (F m)} {D : ∀ m, E →L[ℝ] F m} {d : ∀ m, F m}
    (hSlater : ∀ m, ∃ a₀ : E, d m - D m a₀ ∈ interior (K m : Set (F m))) (b : 𝔪 → ℝ) (x : E) :
    x ∈ roFeasible 𝒳 (fun m ↦ conicUncertaintySet (K m) (D m) (d m)) (fun _ a x ↦ inner ℝ a x) b ↔
      ∃ p : ∀ m, F m, (x, p) ∈ roDualFeasible 𝒳 K D d b := by
  rw [mem_roFeasible_iff]
  refine ⟨fun ⟨hx, hrows⟩ ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
  · choose p hp using fun m ↦ (linear_robust_row_iff (hSlater m) x (b m)).mp (hrows m)
    exact ⟨p, mem_roDualFeasible_iff.mpr ⟨hx, hp⟩⟩
  · obtain ⟨hx, hrows⟩ := mem_roDualFeasible_iff.mp hp
    exact ⟨hx, fun m ↦ (linear_robust_row_iff (hSlater m) x (b m)).mpr ⟨p m, hrows m⟩⟩

/-- **Theorem 1 (Conic RO Optimal Value Equality, `\label{linear-robust}`)** -/
theorem linear_robust_optVal_eq [∀ m, FiniteDimensional ℝ (F m)] (𝒳 : Set E)
    {K : ∀ m, ProperCone ℝ (F m)} {D : ∀ m, E →L[ℝ] F m} {d : ∀ m, F m}
    (hSlater : ∀ m, ∃ a₀ : E, d m - D m a₀ ∈ interior (K m : Set (F m))) (b : 𝔪 → ℝ) (c : E) :
    roOptVal 𝒳 (fun m ↦ conicUncertaintySet (K m) (D m) (d m)) (fun _ a x ↦ inner ℝ a x) b c =
      sInf ((fun xp : E × (∀ m, F m) ↦ (inner ℝ c xp.1 : EReal)) '' roDualFeasible 𝒳 K D d b) := by
  rw [roOptVal_apply]; congr 1; ext v; simp only [Set.mem_image, Prod.exists]
  exact ⟨fun ⟨x, hx, hv⟩ ↦ let ⟨p, hp⟩ := (linear_robust_iff hSlater b x).mp hx; ⟨x, p, hp, hv⟩,
    fun ⟨x, p, hp, hv⟩ ↦ ⟨x, (linear_robust_iff hSlater b x).mpr ⟨p, hp⟩, hv⟩⟩
end ConicProgram

/-- Euclidean `ℝⁿ` specialization of Theorem 1 (`\label{linear-robust}`). -/
theorem linear_robust_euclidean_iff {n M : ℕ} {F : Fin M → Type*}
    [∀ m, NormedAddCommGroup (F m)] [∀ m, InnerProductSpace ℝ (F m)]
    [∀ m, FiniteDimensional ℝ (F m)] {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {K : ∀ m, ProperCone ℝ (F m)} {D : ∀ m, EuclideanSpace ℝ (Fin n) →L[ℝ] F m} {d : ∀ m, F m}
    (hSlater : ∀ m, ∃ a₀ : EuclideanSpace ℝ (Fin n), d m - D m a₀ ∈ interior (K m : Set (F m)))
    (b : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ roFeasible 𝒳 (fun m ↦ conicUncertaintySet (K m) (D m) (d m))
        (fun _ a x ↦ ∑ i : Fin n, a.ofLp i * x.ofLp i) b ↔
      ∃ p : ∀ m, F m, (x, p) ∈ roDualFeasible 𝒳 K D d b := by
  have hobj : (fun (_ : Fin M) (a y : EuclideanSpace ℝ (Fin n)) ↦
      ∑ i : Fin n, a.ofLp i * y.ofLp i) = fun _ a y ↦ inner ℝ a y := by
    ext _ a y; rw [PiLp.inner_apply]; simp [mul_comm]
  rw [hobj]; exact linear_robust_iff hSlater b x

end ConicRobustOptimization

/-! ### 4. Section 3.2 and Appendix A.2: Bi-Dual Reformulation for Standard DRO (Theorem 2) -/

section StandardDROBiDual

section BiDualProgram
variable {E 𝔪 : Type*} {F ι : 𝔪 → Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [∀ m, NormedAddCommGroup (F m)] [∀ m, InnerProductSpace ℝ (F m)]
  [∀ m, Fintype (ι m)]

/-- Feasible set of the bi-dualized DRO reformulation (`\eqref{eq_DRO_reform}`) in `(x, p, β)`. -/
def droDualFeasible [∀ m, CompleteSpace (F m)] (𝒳 : Set E) (K : ∀ m, ProperCone ℝ (F m))
    (D : ∀ m, E →L[ℝ] F m) (d : ∀ m, F m) (e : ∀ m, ι m → E) (γ : ∀ m, ι m → ℝ) (b : 𝔪 → ℝ) :
    Set (E × (∀ m, F m) × (∀ m, ι m → ℝ)) :=
  {z | z.1 ∈ 𝒳 ∧ ∀ m, (∀ t, 0 ≤ z.2.2 m t) ∧ z.2.1 m ∈ ProperCone.innerDual (K m : Set (F m)) ∧
    (D m).adjoint (z.2.1 m) = z.1 - ∑ t, z.2.2 m t • e m t ∧
    (∑ t, z.2.2 m t * γ m t) + inner ℝ (z.2.1 m) (d m) ≤ b m}

/-- Definitional set equality for `Papers.«arxiv-2608.04123».droDualFeasible`. -/
lemma droDualFeasible_def [∀ m, CompleteSpace (F m)] (𝒳 : Set E) (K : ∀ m, ProperCone ℝ (F m))
    (D : ∀ m, E →L[ℝ] F m) (d : ∀ m, F m) (e : ∀ m, ι m → E) (γ : ∀ m, ι m → ℝ) (b : 𝔪 → ℝ) :
    droDualFeasible 𝒳 K D d e γ b =
      {z | z.1 ∈ 𝒳 ∧ ∀ m, (∀ t, 0 ≤ z.2.2 m t) ∧ z.2.1 m ∈ ProperCone.innerDual (K m : Set (F m)) ∧
        (D m).adjoint (z.2.1 m) = z.1 - ∑ t, z.2.2 m t • e m t ∧
        (∑ t, z.2.2 m t * γ m t) + inner ℝ (z.2.1 m) (d m) ≤ b m} := rfl

/-- Membership characterization for `Papers.«arxiv-2608.04123».droDualFeasible`. -/
@[simp, grind =]
lemma mem_droDualFeasible_iff [∀ m, CompleteSpace (F m)] {𝒳 : Set E}
    {K : ∀ m, ProperCone ℝ (F m)} {D : ∀ m, E →L[ℝ] F m} {d : ∀ m, F m}
    {e : ∀ m, ι m → E} {γ : ∀ m, ι m → ℝ} {b : 𝔪 → ℝ}
    {z : E × (∀ m, F m) × (∀ m, ι m → ℝ)} :
    z ∈ droDualFeasible 𝒳 K D d e γ b ↔
      z.1 ∈ 𝒳 ∧ ∀ m, (∀ t, 0 ≤ z.2.2 m t) ∧ z.2.1 m ∈ ProperCone.innerDual (K m : Set (F m)) ∧
        (D m).adjoint (z.2.1 m) = z.1 - ∑ t, z.2.2 m t • e m t ∧
        (∑ t, z.2.2 m t * γ m t) + inner ℝ (z.2.1 m) (d m) ≤ b m := .rfl
end BiDualProgram

/-- Conic Slater, moment Slater, and controlled growth imply `IsMomentRegular` for linear DRO. -/
theorem isMomentRegular_conic_linear {E F ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fintype ι] {𝒳 : Set E} {K : ProperCone ℝ F} {D : E →L[ℝ] F} {d : F} {e : ι → E}
    {γ : ι → ℝ} (hConicSlater : ∃ a₀ : E, d - D a₀ ∈ interior (K : Set F))
    (hMomSlater : ∃ μ₀ : Measure E, Optimization.IsMomentSlaterPoint
      (conicUncertaintySet K D d) (fun t a ↦ inner ℝ (e t) a) γ μ₀)
    (hGrowth : ∀ x ∈ 𝒳, ∃ (β₀ : ℝ) (β : ι → ℝ), (∀ t, 0 ≤ β t) ∧
      ∀ a ∈ conicUncertaintySet K D d,
        |inner ℝ a x| ≤ β₀ + ∑ t, β t * |inner ℝ (e t) a|) :
    IsMomentRegular 𝒳 (conicUncertaintySet K D d) (fun t a ↦ inner ℝ (e t) a) γ
      (fun a x ↦ inner ℝ a x) := by
  obtain ⟨a₀, ha₀⟩ := hConicSlater
  obtain ⟨μ₀, hμ₀⟩ := hMomSlater
  exact isMomentRegular_iff.mpr ⟨⟨μ₀, hμ₀.mem_momentAmbiguitySet⟩,
    ⟨a₀, mem_conicUncertaintySet_iff.mpr (interior_subset ha₀)⟩,
    isClosed_conicUncertaintySet K D d,
    fun _ _ ↦ (continuous_id.inner continuous_const).continuousOn.upperSemicontinuousOn,
    fun _ ↦ (continuous_const.inner continuous_id).continuousOn.lowerSemicontinuousOn, hGrowth⟩

private lemma inner_sub_sum_smul {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (a x : E) (β : ι → ℝ) (e : ι → E) :
    inner ℝ a (x - ∑ t, β t • e t) = inner ℝ a x - ∑ t, β t * inner ℝ (e t) a := by
  rw [inner_sub_right, inner_sum]; congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by rw [inner_smul_right, real_inner_comm a (e t)]

section BiDualRow
variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [Fintype ι]

/-- **Rowwise Standard DRO Bi-Dual Equivalence (under integrability)** (`\label{linear-dro}`,
`\label{app:proof-thm34}`). -/
theorem linear_dro_row_iff_of_integrable {K : ProperCone ℝ F} {D : E →L[ℝ] F} {d : F}
    {e : ι → E} {γ : ι → ℝ} (hConicSlater : ∃ a₀ : E, d - D a₀ ∈ interior (K : Set F))
    (hMomSlater : ∃ μ₀ : Measure E, Optimization.IsMomentSlaterPoint
      (conicUncertaintySet K D d) (fun t a ↦ inner ℝ (e t) a) γ μ₀)
    {x : E} (hf : ∀ μ ∈ Optimization.momentAmbiguitySet (conicUncertaintySet K D d)
      (fun t a ↦ inner ℝ (e t) a) γ, Integrable (fun a ↦ inner ℝ a x) μ) (b : ℝ) :
    (∀ μ ∈ Optimization.momentAmbiguitySet (conicUncertaintySet K D d)
        (fun t a ↦ inner ℝ (e t) a) γ, ∫ a, inner ℝ a x ∂μ ≤ b) ↔
      ∃ (β : ι → ℝ) (p : F), (∀ t, 0 ≤ β t) ∧ p ∈ ProperCone.innerDual (K : Set F) ∧
        D.adjoint p = x - ∑ t, β t • e t ∧ (∑ t, β t * γ t) + inner ℝ p d ≤ b := by
  obtain ⟨μ₀, hμ₀⟩ := hMomSlater
  refine ⟨fun hrow ↦ ?_, fun ⟨β, p, hβ, hpK, hpadj, hval⟩ μ hμ ↦ ?_⟩
  · have hbdd_P : BddAbove ((fun μ ↦ ∫ a, inner ℝ a x ∂μ) ''
        Optimization.momentAmbiguitySet (conicUncertaintySet K D d)
          (fun t a ↦ inner ℝ (e t) a) γ) := ⟨b, forall_mem_image.mpr hrow⟩
    have hsSup_le : sSup ((fun μ ↦ ∫ a, inner ℝ a x ∂μ) ''
        Optimization.momentAmbiguitySet (conicUncertaintySet K D d)
          (fun t a ↦ inner ℝ (e t) a) γ) ≤ b :=
      csSup_le ⟨_, ⟨μ₀, hμ₀.mem_momentAmbiguitySet, rfl⟩⟩ (forall_mem_image.mpr hrow)
    obtain ⟨β, hβ, hbdd_S, hdual_eq⟩ :=
      Optimization.exists_momentDualObj_eq_sSup_integral_of_slater hμ₀ hf hbdd_P
    let α : ℝ := sSup ((fun a ↦ inner ℝ a x - ∑ t, β t * inner ℝ (e t) a) ''
      conicUncertaintySet K D d)
    obtain ⟨p, hpK, hpadj, hp_le_α⟩ :=
      (linear_robust_row_iff hConicSlater (x - ∑ t, β t • e t) α).mp fun a ha ↦ by
        rw [inner_sub_sum_smul]; exact le_csSup hbdd_S ⟨a, ha, rfl⟩
    have hsum_α_le : (∑ t, β t * γ t) + α ≤ b := by
      have h1 := hdual_eq.trans_le hsSup_le; rwa [Optimization.momentDualObj_apply] at h1
    exact ⟨β, p, hβ, hpK, hpadj, by linarith⟩
  · obtain ⟨a₀, ha₀⟩ := hConicSlater
    have hpoint : ∀ a ∈ conicUncertaintySet K D d,
        inner ℝ a x - ∑ t, β t * inner ℝ (e t) a ≤ inner ℝ p d := fun a ha ↦ by
      rw [← inner_sub_sum_smul]; exact conic_weak_duality_pointwise ha hpK hpadj
    have hbdd_S : BddAbove ((fun a ↦ inner ℝ a x - ∑ t, β t * inner ℝ (e t) a) ''
        conicUncertaintySet K D d) := ⟨inner ℝ p d, forall_mem_image.mpr hpoint⟩
    have hsSup_le : sSup ((fun a ↦ inner ℝ a x - ∑ t, β t * inner ℝ (e t) a) ''
        conicUncertaintySet K D d) ≤ inner ℝ p d :=
      csSup_le ⟨_, ⟨a₀, mem_conicUncertaintySet_iff.mpr (interior_subset ha₀), rfl⟩⟩
        (forall_mem_image.mpr hpoint)
    exact (Optimization.integral_le_momentDualObj hμ (hf μ hμ) hβ hbdd_S).trans
      ((Optimization.momentDualObj_apply _ _ _ _ _).trans_le (by linarith))

/-- **Rowwise Standard DRO Bi-Dual Equivalence (under controlled growth, `\label{linear-dro}`)** -/
theorem linear_dro_row_iff {K : ProperCone ℝ F} {D : E →L[ℝ] F} {d : F} {e : ι → E} {γ : ι → ℝ}
    (hConicSlater : ∃ a₀ : E, d - D a₀ ∈ interior (K : Set F))
    (hMomSlater : ∃ μ₀ : Measure E, Optimization.IsMomentSlaterPoint
      (conicUncertaintySet K D d) (fun t a ↦ inner ℝ (e t) a) γ μ₀)
    {x : E} (hGrowth : ∃ (β₀ : ℝ) (β : ι → ℝ), (∀ t, 0 ≤ β t) ∧
      ∀ a ∈ conicUncertaintySet K D d,
        |inner ℝ a x| ≤ β₀ + ∑ t, β t * |inner ℝ (e t) a|) (b : ℝ) :
    (∀ μ ∈ Optimization.momentAmbiguitySet (conicUncertaintySet K D d)
        (fun t a ↦ inner ℝ (e t) a) γ, ∫ a, inner ℝ a x ∂μ ≤ b) ↔
      ∃ (β : ι → ℝ) (p : F), (∀ t, 0 ≤ β t) ∧ p ∈ ProperCone.innerDual (K : Set F) ∧
        D.adjoint p = x - ∑ t, β t • e t ∧ (∑ t, β t * γ t) + inner ℝ p d ≤ b := by
  obtain ⟨_, _, _, hbound⟩ := hGrowth
  exact linear_dro_row_iff_of_integrable hConicSlater hMomSlater
    (fun _ hμ ↦ Optimization.integrable_of_abs_le_add_sum (isClosed_conicUncertaintySet K D d)
      (continuous_id.inner continuous_const).continuousOn.upperSemicontinuousOn hbound hμ) b
end BiDualRow

section BiDualFull
variable {E 𝔪 : Type*} {F ι : 𝔪 → Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [∀ m, NormedAddCommGroup (F m)]
  [∀ m, InnerProductSpace ℝ (F m)] [∀ m, FiniteDimensional ℝ (F m)] [∀ m, Fintype (ι m)]

/-- **Theorem 2 (Standard DRO Bi-Dual Feasibility Equivalence, `\label{linear-dro}`)** -/
theorem linear_dro_iff {𝒳 : Set E} {K : ∀ m, ProperCone ℝ (F m)} {D : ∀ m, E →L[ℝ] F m}
    {d : ∀ m, F m} {e : ∀ m, ι m → E} {γ : ∀ m, ι m → ℝ}
    (hConicSlater : ∀ m, ∃ a₀ : E, d m - D m a₀ ∈ interior (K m : Set (F m)))
    (hMomSlater : ∀ m, ∃ μ₀ : Measure E, Optimization.IsMomentSlaterPoint
      (conicUncertaintySet (K m) (D m) (d m)) (fun t a ↦ inner ℝ (e m t) a) (γ m) μ₀)
    (hGrowth : ∀ m, ∀ x ∈ 𝒳, ∃ (β₀ : ℝ) (β : ι m → ℝ), (∀ t, 0 ≤ β t) ∧
      ∀ a ∈ conicUncertaintySet (K m) (D m) (d m),
        |inner ℝ a x| ≤ β₀ + ∑ t, β t * |inner ℝ (e m t) a|) (b : 𝔪 → ℝ) (x : E) :
    x ∈ droFeasible 𝒳 (fun m ↦ Optimization.momentAmbiguitySet
          (conicUncertaintySet (K m) (D m) (d m)) (fun t a ↦ inner ℝ (e m t) a) (γ m))
        (fun _ a x ↦ inner ℝ a x) b ↔
      ∃ (p : ∀ m, F m) (β : ∀ m, ι m → ℝ), (x, p, β) ∈ droDualFeasible 𝒳 K D d e γ b := by
  rw [mem_droFeasible_of_isMomentRegular_iff fun m ↦
    isMomentRegular_conic_linear (hConicSlater m) (hMomSlater m) (hGrowth m)]
  refine ⟨fun ⟨hx, hrows⟩ ↦ ?_, fun ⟨p, β, hfeas⟩ ↦ ?_⟩
  · choose β p hcert using fun m ↦
      (linear_dro_row_iff (hConicSlater m) (hMomSlater m) (hGrowth m x hx) (b m)).mp (hrows m)
    exact ⟨p, β, mem_droDualFeasible_iff.mpr ⟨hx, hcert⟩⟩
  · obtain ⟨hx, hcert⟩ := mem_droDualFeasible_iff.mp hfeas
    exact ⟨hx, fun m ↦ (linear_dro_row_iff (hConicSlater m) (hMomSlater m)
      (hGrowth m x hx) (b m)).mpr ⟨β m, p m, hcert m⟩⟩

/-- **Theorem 2 (Standard DRO Optimal Value Equality, `\label{linear-dro}`)** -/
theorem linear_dro_optVal_eq (𝒳 : Set E) {K : ∀ m, ProperCone ℝ (F m)} {D : ∀ m, E →L[ℝ] F m}
    {d : ∀ m, F m} {e : ∀ m, ι m → E} {γ : ∀ m, ι m → ℝ}
    (hConicSlater : ∀ m, ∃ a₀ : E, d m - D m a₀ ∈ interior (K m : Set (F m)))
    (hMomSlater : ∀ m, ∃ μ₀ : Measure E, Optimization.IsMomentSlaterPoint
      (conicUncertaintySet (K m) (D m) (d m)) (fun t a ↦ inner ℝ (e m t) a) (γ m) μ₀)
    (hGrowth : ∀ m, ∀ x ∈ 𝒳, ∃ (β₀ : ℝ) (β : ι m → ℝ), (∀ t, 0 ≤ β t) ∧
      ∀ a ∈ conicUncertaintySet (K m) (D m) (d m),
        |inner ℝ a x| ≤ β₀ + ∑ t, β t * |inner ℝ (e m t) a|) (b : 𝔪 → ℝ) (c : E) :
    droOptVal 𝒳 (fun m ↦ Optimization.momentAmbiguitySet
          (conicUncertaintySet (K m) (D m) (d m)) (fun t a ↦ inner ℝ (e m t) a) (γ m))
        (fun _ a x ↦ inner ℝ a x) b c =
      sInf ((fun z : E × (∀ m, F m) × (∀ m, ι m → ℝ) ↦ (inner ℝ c z.1 : EReal)) ''
        droDualFeasible 𝒳 K D d e γ b) := by
  rw [droOptVal_apply]; congr 1; ext v; simp only [Set.mem_image, Prod.exists]
  exact ⟨fun ⟨x, hx, hv⟩ ↦
      let ⟨p, β, hf⟩ := (linear_dro_iff hConicSlater hMomSlater hGrowth b x).mp hx
      ⟨x, p, β, hf, hv⟩,
    fun ⟨x, p, β, hf, hv⟩ ↦
      ⟨x, (linear_dro_iff hConicSlater hMomSlater hGrowth b x).mpr ⟨p, β, hf⟩, hv⟩⟩
end BiDualFull

/-- Euclidean `ℝⁿ` specialization of Theorem 2 (`\label{linear-dro}`, `\eqref{eq_DRO_reform}`). -/
theorem linear_dro_euclidean_iff {n M : ℕ} {T : Fin M → ℕ} {F : Fin M → Type*}
    [∀ m, NormedAddCommGroup (F m)] [∀ m, InnerProductSpace ℝ (F m)]
    [∀ m, FiniteDimensional ℝ (F m)] {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {K : ∀ m, ProperCone ℝ (F m)} {D : ∀ m, EuclideanSpace ℝ (Fin n) →L[ℝ] F m}
    {d : ∀ m, F m} {e : ∀ m, Fin (T m) → EuclideanSpace ℝ (Fin n)} {γ : ∀ m, Fin (T m) → ℝ}
    (hConicSlater : ∀ m, ∃ a₀ : EuclideanSpace ℝ (Fin n),
      d m - D m a₀ ∈ interior (K m : Set (F m)))
    (hMomSlater : ∀ m, ∃ μ₀ : Measure (EuclideanSpace ℝ (Fin n)),
      Optimization.IsMomentSlaterPoint (conicUncertaintySet (K m) (D m) (d m))
        (fun t a ↦ ∑ i : Fin n, (e m t).ofLp i * a.ofLp i) (γ m) μ₀)
    (hGrowth : ∀ m, ∀ x ∈ 𝒳, ∃ (β₀ : ℝ) (β : Fin (T m) → ℝ), (∀ t, 0 ≤ β t) ∧
      ∀ a ∈ conicUncertaintySet (K m) (D m) (d m),
        |∑ i : Fin n, a.ofLp i * x.ofLp i| ≤
          β₀ + ∑ t : Fin (T m), β t * |∑ i : Fin n, (e m t).ofLp i * a.ofLp i|)
    (b : Fin M → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ droFeasible 𝒳 (fun m ↦ Optimization.momentAmbiguitySet
          (conicUncertaintySet (K m) (D m) (d m))
          (fun t a ↦ ∑ i : Fin n, (e m t).ofLp i * a.ofLp i) (γ m))
        (fun _ a x ↦ ∑ i : Fin n, a.ofLp i * x.ofLp i) b ↔
      ∃ (p : ∀ m, F m) (β : ∀ m, Fin (T m) → ℝ), (x, p, β) ∈ droDualFeasible 𝒳 K D d e γ b := by
  have hmom (m : Fin M) : (fun (t : Fin (T m)) (a : EuclideanSpace ℝ (Fin n)) ↦
      ∑ i : Fin n, (e m t).ofLp i * a.ofLp i) = fun t a ↦ inner ℝ (e m t) a := by
    ext t a; rw [PiLp.inner_apply]; simp [mul_comm]
  have hobj (a y : EuclideanSpace ℝ (Fin n)) :
      (∑ i : Fin n, a.ofLp i * y.ofLp i) = inner ℝ a y := by
    rw [PiLp.inner_apply]; simp [mul_comm]
  simp_rw [hmom] at hMomSlater hGrowth ⊢
  simp_rw [hobj] at hGrowth ⊢
  exact linear_dro_iff hConicSlater hMomSlater hGrowth b x

/-- Continuous linear map `(a₁, a₂) ↦ (-a₁, -a₂, a₁, a₂)` encoding box constraints in `ℝ²`. -/
noncomputable def planarBoxMap : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap (LinearMap.mk
    ⟨fun a : EuclideanSpace ℝ (Fin 2) ↦ !₂[-a.ofLp 0, -a.ofLp 1, a.ofLp 0, a.ofLp 1],
      fun _ _ ↦ by ext i; fin_cases i <;> simp [add_comm]⟩
    fun _ _ ↦ by ext i; fin_cases i <;> simp)

/-- Definitional equation for `Papers.«arxiv-2608.04123».planarBoxMap`. -/
lemma planarBoxMap_def : planarBoxMap = LinearMap.toContinuousLinearMap (LinearMap.mk
    ⟨fun a : EuclideanSpace ℝ (Fin 2) ↦ !₂[-a.ofLp 0, -a.ofLp 1, a.ofLp 0, a.ofLp 1],
      fun _ _ ↦ by ext i; fin_cases i <;> simp [add_comm]⟩
    fun _ _ ↦ by ext i; fin_cases i <;> simp) := rfl

/-- Evaluation of `Papers.«arxiv-2608.04123».planarBoxMap` on `a : EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =] lemma planarBoxMap_apply (a : EuclideanSpace ℝ (Fin 2)) :
    planarBoxMap a = !₂[-a.ofLp 0, -a.ofLp 1, a.ofLp 0, a.ofLp 1] := rfl

/-- Non-degenerate planar witness in `EuclideanSpace ℝ (Fin 2)` jointly instantiating Theorem 2
(`linear_dro_iff`) with strictly coupled dual multipliers `β₀ = 1` and `p₀ = (0, 0, 1, 0)`. -/
theorem linear_dro_coupled_witness_finTwo :
    let K : Fin 1 → ProperCone ℝ (EuclideanSpace ℝ (Fin 4)) :=
      fun _ ↦ ProperCone.nonnegOrthant (Fin 4)
    let D : Fin 1 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      fun _ ↦ planarBoxMap
    let d : Fin 1 → EuclideanSpace ℝ (Fin 4) := fun _ ↦ !₂[0, 0, 2, 2]
    let e : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ !₂[1, 1]
    let γ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 3
    let x : EuclideanSpace ℝ (Fin 2) := !₂[2, 1]
    let p : Fin 1 → EuclideanSpace ℝ (Fin 4) := fun _ ↦ !₂[0, 0, 1, 0]
    let β : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    (d 0 - D 0 !₂[1, 1] ∈ interior (K 0 : Set (EuclideanSpace ℝ (Fin 4)))) ∧
      Optimization.IsMomentSlaterPoint (conicUncertaintySet (K 0) (D 0) (d 0))
        (fun t a ↦ inner ℝ (e 0 t) a) (γ 0) (Measure.dirac !₂[1, 1]) ∧
      IsMomentRegular Set.univ (conicUncertaintySet (K 0) (D 0) (d 0))
        (fun t a ↦ inner ℝ (e 0 t) a) (γ 0) (fun a y ↦ inner ℝ a y) ∧
      (x, p, β) ∈ droDualFeasible Set.univ K D d e γ (fun _ ↦ 5) ∧
      x ∈ droFeasible Set.univ (fun m ↦ Optimization.momentAmbiguitySet
            (conicUncertaintySet (K m) (D m) (d m)) (fun t a ↦ inner ℝ (e m t) a) (γ m))
          (fun _ a y ↦ inner ℝ a y) (fun _ ↦ 5) ∧
      x ∉ droFeasible Set.univ (fun m ↦ Optimization.momentAmbiguitySet
            (conicUncertaintySet (K m) (D m) (d m)) (fun t a ↦ inner ℝ (e m t) a) (γ m))
          (fun _ a y ↦ inner ℝ a y) (fun _ ↦ 4) := by
  intro K D d e γ x p β
  have hslater_conic : d 0 - D 0 !₂[1, 1] ∈ interior (K 0 : Set (EuclideanSpace ℝ (Fin 4))) := by
    rw [ProperCone.mem_interior_nonnegOrthant_iff]; intro i; fin_cases i <;> simp [d, D]
  have ha11_mem : (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) ∈ conicUncertaintySet (K 0) (D 0) (d 0) :=
    mem_conicUncertaintySet_iff.mpr (interior_subset hslater_conic)
  have hslater_mom : Optimization.IsMomentSlaterPoint (conicUncertaintySet (K 0) (D 0) (d 0))
      (fun t a ↦ inner ℝ (e 0 t) a) (γ 0) (Measure.dirac !₂[1, 1]) :=
    Optimization.isMomentSlaterPoint_iff.mpr ⟨inferInstance,
      by rw [Measure.dirac_apply, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ha11_mem)],
      fun _ ↦ integrable_dirac (by simp),
      fun _ ↦ by rw [integral_dirac, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [e, γ]⟩
  have hbox_bounds {a : EuclideanSpace ℝ (Fin 2)}
      (ha : a ∈ conicUncertaintySet (K 0) (D 0) (d 0)) :
      0 ≤ a.ofLp 0 ∧ a.ofLp 0 ≤ 2 ∧ 0 ≤ a.ofLp 1 ∧ a.ofLp 1 ≤ 2 := by
    rw [mem_conicUncertaintySet_iff, ProperCone.mem_nonnegOrthant_iff] at ha
    have h0 := ha 0; have h1 := ha 1; have h2 := ha 2; have h3 := ha 3
    simp only [d, D, planarBoxMap_apply, WithLp.ofLp_sub, Pi.sub_apply] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3; exact ⟨h0, by linarith, h1, by linarith⟩
  have hgrowth : ∀ m : Fin 1, ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      ∃ (β₀ : ℝ) (βg : Fin 1 → ℝ), (∀ t, 0 ≤ βg t) ∧
        ∀ a ∈ conicUncertaintySet (K m) (D m) (d m),
          |inner ℝ a y| ≤ β₀ + ∑ t, βg t * |inner ℝ (e m t) a| := fun m y _ ↦ by
    fin_cases m; refine ⟨2 * (|y.ofLp 0| + |y.ofLp 1|), fun _ ↦ 0, fun _ ↦ le_rfl, fun a ha ↦ ?_⟩
    obtain ⟨ha0_nn, ha0_le, ha1_nn, ha1_le⟩ := hbox_bounds ha
    rw [PiLp.inner_apply, Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton, zero_mul,
      add_zero]
    simp only [RCLike.inner_apply, RCLike.conj_to_real]
    have habs0 : |a.ofLp 0| ≤ 2 := abs_le.mpr ⟨by linarith, ha0_le⟩
    have habs1 : |a.ofLp 1| ≤ 2 := abs_le.mpr ⟨by linarith, ha1_le⟩
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]
      linarith [mul_le_mul_of_nonneg_left habs0 (abs_nonneg (y.ofLp 0)),
        mul_le_mul_of_nonneg_left habs1 (abs_nonneg (y.ofLp 1))])
  have hreg : IsMomentRegular Set.univ (conicUncertaintySet (K 0) (D 0) (d 0))
      (fun t a ↦ inner ℝ (e 0 t) a) (γ 0) (fun a y ↦ inner ℝ a y) :=
    isMomentRegular_conic_linear ⟨!₂[1, 1], hslater_conic⟩ ⟨Measure.dirac !₂[1, 1], hslater_mom⟩
      (hgrowth 0)
  have hdual_mem : (x, p, β) ∈ droDualFeasible Set.univ K D d e γ (fun _ ↦ 5) := by
    rw [mem_droDualFeasible_iff]; refine ⟨trivial, fun m ↦ ?_⟩; fin_cases m
    refine ⟨fun _ ↦ zero_le_one, ?_, ?_, ?_⟩
    · rw [(ProperCone.isSelfDual_nonnegOrthant (Fin 4)).innerDual_eq,
        ProperCone.mem_nonnegOrthant_iff]
      intro i; fin_cases i <;> simp [p]
    · refine ext_inner_left ℝ fun a ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, Fin.sum_univ_four,
        Finset.univ_unique, Finset.sum_singleton, one_smul, PiLp.inner_apply, Fin.sum_univ_two]
      simp [D, p, x, e]; ring
    · rw [Finset.univ_unique, Finset.sum_singleton, PiLp.inner_apply, Fin.sum_univ_four]
      norm_num [β, γ, p, d]
  have hx_feas : x ∈ droFeasible Set.univ (fun m ↦ Optimization.momentAmbiguitySet
        (conicUncertaintySet (K m) (D m) (d m)) (fun t a ↦ inner ℝ (e m t) a) (γ m))
      (fun _ a y ↦ inner ℝ a y) (fun _ ↦ 5) :=
    (linear_dro_iff (fun m ↦ by fin_cases m; exact ⟨!₂[1, 1], hslater_conic⟩)
      (fun m ↦ by fin_cases m; exact ⟨Measure.dirac !₂[1, 1], hslater_mom⟩)
      hgrowth (fun _ ↦ 5) x).mpr ⟨p, β, hdual_mem⟩
  have hx_not_4 : x ∉ droFeasible Set.univ (fun m ↦ Optimization.momentAmbiguitySet
        (conicUncertaintySet (K m) (D m) (d m)) (fun t a ↦ inner ℝ (e m t) a) (γ m))
      (fun _ a y ↦ inner ℝ a y) (fun _ ↦ 4) := by
    intro h4
    have ha21 : (!₂[2, 1] : EuclideanSpace ℝ (Fin 2)) ∈ conicUncertaintySet (K 0) (D 0) (d 0) := by
      rw [mem_conicUncertaintySet_iff, ProperCone.mem_nonnegOrthant_iff]
      intro i; fin_cases i <;> simp [d, D]
    have hdirac21 : Measure.dirac (!₂[2, 1] : EuclideanSpace ℝ (Fin 2)) ∈
        Optimization.momentAmbiguitySet (conicUncertaintySet (K 0) (D 0) (d 0))
          (fun t a ↦ inner ℝ (e 0 t) a) (γ 0) := by
      rw [Optimization.dirac_mem_momentAmbiguitySet_iff]
      exact ⟨ha21, fun _ ↦ by rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [e, γ]⟩
    have hle4 := ((mem_droFeasible_iff.mp h4).2 0 _ hdirac21).2
    rw [integral_dirac, PiLp.inner_apply, Fin.sum_univ_two] at hle4; norm_num [x] at hle4
  exact ⟨hslater_conic, hslater_mom, hreg, hdual_mem, hx_feas, hx_not_4⟩

end StandardDROBiDual

end Papers.arxiv_2608_04123
