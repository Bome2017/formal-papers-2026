module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihály Petreczky, Juan-Pablo Ortega,
   Florian Rossmannek, Bálint Daróczy, "Stability of input-output maps and their minimal
   realizations in state-linear, state-affine, LPV, and linear switched systems",
   arXiv:2607.03849, https://arxiv.org/abs/2607.03849. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03849.GeneratingSeries
public import Papers.arxiv_2607_03849.SASStability

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Realization and Stability Theory for $\psi$-Bounded and Bilinear SASs

Formalizes realization and GUES stability characterizations for $\psi$-bounded and bilinear
state-affine systems, proves unconditionally (without assuming `1 ∈ span ψ`) that every minimal
$\psi$-bounded SAS realization is a minimal SAS realization and hence GUES under `IsUEFWith`,
and exhibits sharp counterexamples when `x₀ ≠ 0`.

## Main declarations

- `Papers.arxiv_2607_03849.realizes_psiBounded_zero_x0_iff`,
  `Papers.arxiv_2607_03849.realizes_psiBounded_iff_of_one_mem_span`: $\psi$-bounded SAS
  realizability equivalences.
- `Papers.arxiv_2607_03849.SAS.IsMinimalPsiBounded`,
  `Papers.arxiv_2607_03849.SAS.IsMinimalPsiBounded.isMinimal`: minimal $\psi$-bounded SAS
  realizations are minimal among all SASs (without `1 ∈ span ψ`).
- `Papers.arxiv_2607_03849.exists_gues_psiBounded_zero_x0_iff`,
  `Papers.arxiv_2607_03849.exists_gues_psiBounded_iff`,
  `Papers.arxiv_2607_03849.isUEF_of_isUF_finiteHankelMatrixRank`,
  `Papers.arxiv_2607_03849.minimal_psiBounded_isGUESWith`: $\psi$-bounded stability theorems.
- `Papers.arxiv_2607_03849.realizes_bilinear_zero_x0_iff`,
  `Papers.arxiv_2607_03849.exists_gues_bilinear_zero_x0_iff`,
  `Papers.arxiv_2607_03849.minimal_bilinear_isGUESWith`,
  `Papers.arxiv_2607_03849.SAS.IsMinimalBilinear`,
  `Papers.arxiv_2607_03849.minimal_isBilinear_isGUESWith`: bilinear specialization.
- `Papers.arxiv_2607_03849.psiBounded_nonzero_x0_not_boundedOfType_counterexample`,
  `Papers.arxiv_2607_03849.minimal_bilinear_nonzero_x0_not_gues_counterexample`: counterexamples
  with `x₀ ≠ 0`.

## Source correspondence

Corresponds to Section 4.1 (`\label{col:sas}` and the $\psi$-bounded / bilinear corollary) of
`arXiv:2607.03849`, together with `\cite[Def 1.15, 2.7]{Son:Real}`.

## Formalization Notes

In `arXiv:2607.03849`, the forward implication of `\label{col:sas}` for $\psi$-bounded SASs
(`L1481`, `L1502-1504`) fails when `S.x₀ ≠ 0` and `1 ∉ span ψ`
(`psiBounded_nonzero_x0_not_boundedOfType_counterexample`); repairs require `S.x₀ = 0` or
`1 ∈ span ψ` (`exists_gues_psiBounded_zero_x0_iff`, `exists_gues_psiBounded_iff`), while
`minimal_psiBounded_isGUESWith` holds unconditionally. For bilinear systems (`L423-424`),
`minimal_bilinear_nonzero_x0_not_gues_counterexample` shows `H [] = 0 ∧ ∀ w, H (0 :: w) = H w`
is needed when `x₀` is unconstrained (`minimal_isBilinear_isGUESWith`).
-/

public section

namespace Papers.arxiv_2607_03849

noncomputable section

open scoped Matrix

/-! ### 1. Canonical $\psi$-Bounded SAS Realizations -/

section BoundedSAS

variable {U : Type*} {n ny : ℕ}

private lemma isBoundedOfType_of_psiBounded_decomp {np : ℕ} {ψ : Fin (np + 1) → U → ℝ}
    {S : SAS U n ny} {H : List U → Fin ny → ℝ} (hpsi : S.IsPsiBounded ψ) (hreal : S.Realizes H)
    {B_q : Fin (np + 1) → (Fin n → ℝ)}
    (hB : ∀ u : U, S.assocSLS.B u = ∑ q : Fin (np + 1), ψ q u • B_q q) :
    IsBoundedOfType ψ H := by
  have ⟨hnp, hli, _⟩ := (SAS.isPsiBounded_def ψ S).mp hpsi
  obtain ⟨A_q, _, hA, _⟩ := hpsi.exists_decomp
  refine (isBoundedOfType_def ψ H).mpr
    ⟨hnp, hli, fun q α ↦ S.C *ᵥ (wordProd A_q α *ᵥ B_q q), fun u w ↦ ?_⟩
  rw [(SLS.realizes_def S.assocSLS (assocΨ H)).mp ((S.realizes_iff_assocSLS H).mp hreal).1 u w]
  rw [SAS.assocSLS_C, SAS.assocSLS_A_eq]
  have hAw : wordProd S.A w = wordProd (fun v ↦ ∑ q, ψ q v • A_q q) w := by
    congr 1; exact funext hA
  rw [hAw, hB u]; simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_; congr 1
  exact (evalGenSeries_wordProd ψ A_q S.C (B_q q) w).symm

private def canonicalPsiBoundedSAS {np : ℕ} (ψ : Fin (np + 1) → U → ℝ)
    (H : List U → Fin ny → ℝ) {m : ℕ} (R : SLS (Fin (np + 1)) m ny (Fin (np + 1))) :
    SAS U m ny where
  A u := ∑ q, ψ q u • R.A q; b u := ∑ q, ψ q u • R.B q; x₀ := 0; C := R.C; d := H []

private lemma canonicalPsiBoundedSAS_isPsiBounded {np : ℕ} (ψ : Fin (np + 1) → U → ℝ)
    (H : List U → Fin ny → ℝ) {m : ℕ} (R : SLS (Fin (np + 1)) m ny (Fin (np + 1)))
    (hnp : 0 < np) (hli : LinearIndependent ℝ ψ) :
    (canonicalPsiBoundedSAS ψ H R).IsPsiBounded ψ :=
  (SAS.isPsiBounded_def ψ _).mpr ⟨hnp, hli, R.A, R.B, fun x u ↦ by
    simp only [canonicalPsiBoundedSAS, Matrix.sum_mulVec, Matrix.smul_mulVec, smul_add,
      Finset.sum_add_distrib]⟩

private lemma canonicalPsiBoundedSAS_realizes {np : ℕ} {ψ : Fin (np + 1) → U → ℝ}
    {H : List U → Fin ny → ℝ} (hbd : IsBoundedOfType ψ H) {m : ℕ}
    {R : SLS (Fin (np + 1)) m ny (Fin (np + 1))} (hR : R.Realizes (genSeries ψ H)) :
    (canonicalPsiBoundedSAS ψ H R).Realizes H := by
  rw [SAS.realizes_iff_assocSLS]; refine ⟨?_, by simp [canonicalPsiBoundedSAS]⟩
  rw [SLS.realizes_def]; intro u w
  rw [genSeries_spec hbd u w, SAS.assocSLS_C, SAS.assocSLS_A_eq, SAS.assocSLS_B]
  simp only [canonicalPsiBoundedSAS, Matrix.mulVec_zero, zero_add, sub_zero, Matrix.mulVec_sum,
    Matrix.mulVec_smul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_; congr 1
  have hRq : genSeries ψ H q = fun α ↦ R.C *ᵥ (wordProd R.A α *ᵥ R.B q) :=
    funext ((SLS.realizes_def R (genSeries ψ H)).mp hR q)
  rw [hRq]; exact evalGenSeries_wordProd ψ R.A R.C (R.B q) w

private lemma exists_minimal_canonicalPsiBoundedSAS {np : ℕ} (ψ : Fin (np + 1) → U → ℝ)
    (H : List U → Fin ny → ℝ) (hbd : IsBoundedOfType ψ H)
    (hfin : Module.Finite ℝ (hankelSpace (assocΨ H))) :
    ∃ (n₀ : ℕ) (R₀ : SLS (Fin (np + 1)) n₀ ny (Fin (np + 1))),
      R₀.IsMinimal (genSeries ψ H) ∧ (canonicalPsiBoundedSAS ψ H R₀).IsPsiBounded ψ ∧
      (canonicalPsiBoundedSAS ψ H R₀).x₀ = 0 ∧ (canonicalPsiBoundedSAS ψ H R₀).IsMinimal H := by
  have hfin_G := (finite_hankelSpace_genSeries_iff hbd).mpr hfin
  let P : ℕ → Prop :=
    fun m ↦ ∃ R : SLS (Fin (np + 1)) m ny (Fin (np + 1)), R.Realizes (genSeries ψ H)
  have hex : ∃ m, P m := (realizes_sls_iff_finite_hankelSpace (genSeries ψ H)).mpr hfin_G
  classical
  let n₀ := Nat.find hex; obtain ⟨R₀, hR₀⟩ := Nat.find_spec hex
  have hR₀_min : R₀.IsMinimal (genSeries ψ H) := ⟨hR₀, fun R' hR' ↦ Nat.find_min' hex ⟨R', hR'⟩⟩
  have hn0_eq : n₀ = hankelRank (assocΨ H) :=
    (minimal_sls_dim_eq_hankelRank R₀ (genSeries ψ H) hR₀_min).trans
      (hankelRank_genSeries_eq_assocΨ hbd)
  obtain ⟨hnp, hli, _⟩ := (isBoundedOfType_def ψ H).mp hbd
  refine ⟨n₀, R₀, hR₀_min, canonicalPsiBoundedSAS_isPsiBounded ψ H R₀ hnp hli, rfl, ?_⟩
  refine (SAS.isMinimal_def _ _).mpr ⟨canonicalPsiBoundedSAS_realizes hbd hR₀, fun S' hS' ↦ ?_⟩
  have hrank_le := hankelRank_le_of_realizes S'.assocSLS (assocΨ H)
    ((S'.realizes_iff_assocSLS H).mp hS').1
  omega

/-- Realization equivalence for zero-initial-state `ψ`-bounded SASs (no `1 ∈ span ψ` needed). -/
theorem realizes_psiBounded_zero_x0_iff {np : ℕ} (ψ : Fin (np + 1) → U → ℝ)
    (H : List U → Fin ny → ℝ) :
    (∃ (n : ℕ) (S : SAS U n ny), S.IsPsiBounded ψ ∧ S.x₀ = 0 ∧ S.Realizes H) ↔
      FiniteHankelMatrixRank ψ H := by
  constructor
  · rintro ⟨n, S, hpsi, hx0, hreal⟩; obtain ⟨_, b_q, _, hb⟩ := hpsi.exists_decomp
    have hbd := isBoundedOfType_of_psiBounded_decomp hpsi hreal (B_q := b_q) fun u ↦ by
      simp [SAS.assocSLS_B, hx0, hb u]
    exact (finiteHankelMatrixRank_iff_finite_hankelSpace hbd).mpr
      ((realizes_sas_iff_finite_hankelSpace H).mp ⟨n, S, hreal⟩)
  · intro hfm
    obtain ⟨hbd, hfin⟩ := (finiteHankelMatrixRank_iff_bounded_and_finite_hankelSpace ψ H).mp hfm
    obtain ⟨n₀, R₀, _, hpsi, hx0, hmin⟩ := exists_minimal_canonicalPsiBoundedSAS ψ H hbd hfin
    obtain ⟨hS₀_real, _⟩ := (SAS.isMinimal_def _ H).mp hmin
    exact ⟨n₀, canonicalPsiBoundedSAS ψ H R₀, hpsi, hx0, hS₀_real⟩

/-- Realization equivalence for general-initial-state `ψ`-bounded SASs when `1 ∈ span ψ`. -/
theorem realizes_psiBounded_iff_of_one_mem_span {np : ℕ} (ψ : Fin (np + 1) → U → ℝ)
    (h1 : (fun _ : U ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range ψ)) (H : List U → Fin ny → ℝ) :
    (∃ (n : ℕ) (S : SAS U n ny), S.IsPsiBounded ψ ∧ S.Realizes H) ↔
      FiniteHankelMatrixRank ψ H := by
  constructor
  · rintro ⟨n, S, hpsi, hreal⟩; obtain ⟨A_q, b_q, hA, hb⟩ := hpsi.exists_decomp
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h1
    have hB : ∀ u : U, S.assocSLS.B u =
        ∑ q : Fin (np + 1), ψ q u • (A_q q *ᵥ S.x₀ + b_q q - c q • S.x₀) := fun u ↦ by
      have hcu : ∑ q : Fin (np + 1), c q * ψ q u = 1 := by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc u
      calc S.assocSLS.B u = S.A u *ᵥ S.x₀ + S.b u - (1 : ℝ) • S.x₀ := by
            rw [SAS.assocSLS_B, one_smul]
        _ = (∑ q, ψ q u • (A_q q *ᵥ S.x₀ + b_q q)) - (∑ q, c q * ψ q u) • S.x₀ := by
            rw [hA u, hb u, Matrix.sum_mulVec, hcu]
            simp [Matrix.smul_mulVec, smul_add, Finset.sum_add_distrib]
        _ = ∑ q, ψ q u • (A_q q *ᵥ S.x₀ + b_q q - c q • S.x₀) := by
            simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
            congr 1; exact Finset.sum_congr rfl fun q _ ↦ by rw [smul_smul, mul_comm]
    have hbd := isBoundedOfType_of_psiBounded_decomp hpsi hreal hB
    exact (finiteHankelMatrixRank_iff_finite_hankelSpace hbd).mpr
      ((realizes_sas_iff_finite_hankelSpace H).mp ⟨n, S, hreal⟩)
  · intro hfm; obtain ⟨n, S, hpsi, _, hreal⟩ := (realizes_psiBounded_zero_x0_iff ψ H).mpr hfm
    exact ⟨n, S, hpsi, hreal⟩

/-! ### 2. Minimality and Stability for $\psi$-Bounded SASs -/

/-- Minimality among `ψ`-bounded SAS realizations of `H`. -/
def SAS.IsMinimalPsiBounded {np : ℕ} (ψ : Fin (np + 1) → U → ℝ)
    (S : SAS U n ny) (H : List U → Fin ny → ℝ) : Prop :=
  S.IsPsiBounded ψ ∧ S.Realizes H ∧
    ∀ {n' : ℕ} (S' : SAS U n' ny), S'.IsPsiBounded ψ → S'.Realizes H → n ≤ n'

/-- Unfolded definition of `SAS.IsMinimalPsiBounded`. -/
theorem SAS.isMinimalPsiBounded_def {np : ℕ} (ψ : Fin (np + 1) → U → ℝ)
    (S : SAS U n ny) (H : List U → Fin ny → ℝ) :
    S.IsMinimalPsiBounded ψ H ↔ S.IsPsiBounded ψ ∧ S.Realizes H ∧
      ∀ {n' : ℕ} (S' : SAS U n' ny), S'.IsPsiBounded ψ → S'.Realizes H → n ≤ n' := Iff.rfl

/-- If `H` is bounded of type `ψ`, any minimal `ψ`-bounded SAS realization is minimal among all
SASs. -/
theorem SAS.IsMinimalPsiBounded.isMinimal_of_isBoundedOfType {np : ℕ}
    {ψ : Fin (np + 1) → U → ℝ} {S : SAS U n ny} {H : List U → Fin ny → ℝ}
    (hmin : S.IsMinimalPsiBounded ψ H) (hbd : IsBoundedOfType ψ H) : S.IsMinimal H := by
  have hfin := (realizes_sas_iff_finite_hankelSpace H).mp ⟨n, S, hmin.2.1⟩
  obtain ⟨n₀, R₀, _, hS₀_psi, _, hS₀_min⟩ := exists_minimal_canonicalPsiBoundedSAS ψ H hbd hfin
  obtain ⟨hS₀_real, hS₀_le⟩ := (SAS.isMinimal_def _ H).mp hS₀_min
  have hn_le : n ≤ n₀ := hmin.2.2 (canonicalPsiBoundedSAS ψ H R₀) hS₀_psi hS₀_real
  exact (SAS.isMinimal_def S H).mpr ⟨hmin.2.1, fun S' hS' ↦ hn_le.trans (hS₀_le S' hS')⟩

private lemma exists_linear_ne_zero_of_ne_zero {W : Type*} [AddCommGroup W] [Module ℝ W]
    {v : W} (hv : v ≠ 0) : ∃ φ : W →ₗ[ℝ] ℝ, φ v ≠ 0 := by
  obtain ⟨C, hC⟩ := (Submodule.span ℝ {v}).exists_isCompl
  have hvC : v ∉ C := fun hvC ↦
    hv (Submodule.disjoint_def.mp hC.disjoint v (Submodule.mem_span_singleton_self v) hvC)
  have hC_lt : C < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hvC (htop.symm ▸ Submodule.mem_top)
  obtain ⟨φ, hφ_ne, hφ_ker⟩ := C.exists_le_ker_of_lt_top hC_lt
  refine ⟨φ, fun h0 ↦ hφ_ne (LinearMap.ext fun w ↦ ?_)⟩
  have hw : w ∈ Submodule.span ℝ {v} ⊔ C := hC.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
  simp [map_add, map_smul, h0, LinearMap.mem_ker.mp (hφ_ker hc)]

/-- Every minimal `ψ`-bounded SAS realization of `H` is minimal among all SAS realizations of
`H` (without assuming `1 ∈ span ψ`). -/
theorem SAS.IsMinimalPsiBounded.isMinimal {np : ℕ} {ψ : Fin (np + 1) → U → ℝ}
    {S : SAS U n ny} {H : List U → Fin ny → ℝ}
    (hmin : S.IsMinimalPsiBounded ψ H) : S.IsMinimal H := by
  obtain ⟨hpsi, hreal, hle⟩ := (SAS.isMinimalPsiBounded_def ψ S H).mp hmin
  by_cases h1 : (fun _ : U ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range ψ)
  · have hfm := (realizes_psiBounded_iff_of_one_mem_span ψ h1 H).mp ⟨n, S, hpsi, hreal⟩
    exact hmin.isMinimal_of_isBoundedOfType ((finiteHankelMatrixRank_def ψ H).mp hfm).1
  obtain ⟨hnp, hli, _⟩ := (SAS.isPsiBounded_def ψ S).mp hpsi
  obtain ⟨A_q, b_q, hA_eq, hb_eq⟩ := hpsi.exists_decomp
  have hdecomp : ∀ (x : Fin n → ℝ) (u : U),
      S.A u *ᵥ x + S.b u = ∑ q : Fin (np + 1), ψ q u • (A_q q *ᵥ x + b_q q) := fun x u ↦ by
    rw [hA_eq u, hb_eq u, Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec, smul_add, Finset.sum_add_distrib]
  let R_lin : Submodule ℝ (Fin n → ℝ) :=
    Submodule.span ℝ {x : Fin n → ℝ | ∃ (u : U) (w : List U), x = wordProd S.A w *ᵥ S.assocSLS.B u}
  let K_obs : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {x : Fin n → ℝ | ∀ w : List U, S.C *ᵥ (wordProd S.A w *ᵥ x) = 0}
      zero_mem' := fun w ↦ by simp
      add_mem' := fun hx hy w ↦ by rw [Matrix.mulVec_add, Matrix.mulVec_add, hx w, hy w, add_zero]
      smul_mem' := fun c _ hx w ↦ by rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hx w, smul_zero] }
  let obs : (Fin n → ℝ) →ₗ[ℝ] (List U → Fin ny → ℝ) :=
    { toFun := fun x w ↦ S.C *ᵥ (wordProd S.A w *ᵥ x)
      map_add' := fun x y ↦ by ext w i; simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by ext w i; simp [Matrix.mulVec_smul] }
  have hBu_mem : ∀ u : U, S.assocSLS.B u ∈ R_lin := fun u ↦
    Submodule.subset_span ⟨u, [], by simp [wordProd_nil]⟩
  have hx0_mem : S.x₀ ∈ R_lin := by
    by_contra hx0_nmem
    let qR := R_lin.mkQ
    have hv_ne : qR S.x₀ ≠ 0 := fun hq ↦ hx0_nmem ((Submodule.Quotient.mk_eq_zero R_lin).mp hq)
    obtain ⟨φ, hφ_x0⟩ := exists_linear_ne_zero_of_ne_zero hv_ne
    have hq_eq : ∀ u : U,
        qR S.x₀ = ∑ q : Fin (np + 1), ψ q u • qR (A_q q *ᵥ S.x₀ + b_q q) := fun u ↦ by
      have hdiff : S.A u *ᵥ S.x₀ + S.b u - S.x₀ ∈ R_lin := by
        simpa [SAS.assocSLS_B] using hBu_mem u
      have hmk : qR (S.A u *ᵥ S.x₀ + S.b u - S.x₀) = 0 :=
        (Submodule.Quotient.mk_eq_zero R_lin).mpr hdiff
      rw [map_sub, sub_eq_zero] at hmk
      rw [← hmk, hdecomp S.x₀ u, map_sum]
      exact Finset.sum_congr rfl fun q _ ↦ map_smul qR _ _
    have h1_eq : (fun _ : U ↦ (1 : ℝ)) =
        ∑ q : Fin (np + 1), (φ (qR (A_q q *ᵥ S.x₀ + b_q q)) / φ (qR S.x₀)) • ψ q := by
      ext u
      have hφu := congrArg φ (hq_eq u)
      rw [map_sum] at hφu; simp_rw [map_smul, smul_eq_mul] at hφu
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hsum_div :
          ∑ q : Fin (np + 1), (φ (qR (A_q q *ᵥ S.x₀ + b_q q)) / φ (qR S.x₀)) * ψ q u =
            (∑ q : Fin (np + 1), ψ q u * φ (qR (A_q q *ᵥ S.x₀ + b_q q))) / φ (qR S.x₀) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hsum_div, ← hφu, div_self hφ_x0]
    exact h1 (h1_eq ▸ Submodule.sum_mem _ fun q _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩))
  have hstep_mem : ∀ u : U, S.A u *ᵥ S.x₀ + S.b u ∈ R_lin := fun u ↦ by
    have hB := hBu_mem u; rw [SAS.assocSLS_B] at hB; simpa using R_lin.add_mem hB hx0_mem
  have hAq_step_mem : ∀ q₀ : Fin (np + 1), A_q q₀ *ᵥ S.x₀ + b_q q₀ ∈ R_lin := fun q₀ ↦ by
    obtain ⟨c, hc⟩ := dual_weights_sum_eq hli (fun u ↦ S.A u *ᵥ S.x₀ + S.b u)
      (fun q ↦ A_q q *ᵥ S.x₀ + b_q q) (hdecomp S.x₀) q₀
    rw [← hc, Finsupp.sum]
    exact Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (hstep_mem u)
  have hSA_R : ∀ u : U, ∀ x ∈ R_lin, S.A u *ᵥ x ∈ R_lin := fun u x hx ↦ by
    have hle_map : R_lin ≤ R_lin.comap (S.A u).mulVecLin := by
      rw [Submodule.span_le]; rintro _ ⟨v, w, rfl⟩
      change S.A u *ᵥ (wordProd S.A w *ᵥ S.assocSLS.B v) ∈ R_lin
      rw [Matrix.mulVec_mulVec, ← wordProd_concat]
      exact Submodule.subset_span ⟨v, w ++ [u], rfl⟩
    exact hle_map hx
  have hAq_R : ∀ q₀ : Fin (np + 1), ∀ x ∈ R_lin, A_q q₀ *ᵥ x ∈ R_lin := fun q₀ x hx ↦ by
    obtain ⟨c, hc⟩ := dual_weights_sum_eq hli S.A A_q hA_eq q₀
    rw [← hc, Finsupp.sum, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun u _ ↦ ?_
    rw [Matrix.smul_mulVec]; exact Submodule.smul_mem _ _ (hSA_R u x hx)
  have hb_mem : ∀ q₀ : Fin (np + 1), b_q q₀ ∈ R_lin := fun q₀ ↦ by
    simpa using R_lin.sub_mem (hAq_step_mem q₀) (hAq_R q₀ S.x₀ hx0_mem)
  have hSA_K : ∀ u : U, ∀ x ∈ K_obs, S.A u *ᵥ x ∈ K_obs := fun u x hx w ↦ by
    have hmw : wordProd S.A w *ᵥ (S.A u *ᵥ x) = wordProd S.A (u :: w) *ᵥ x := by
      rw [Matrix.mulVec_mulVec, ← wordProd_cons]
    change S.C *ᵥ (wordProd S.A w *ᵥ (S.A u *ᵥ x)) = 0
    rw [hmw]; exact hx (u :: w)
  have hAq_K : ∀ q₀ : Fin (np + 1), ∀ x ∈ K_obs, A_q q₀ *ᵥ x ∈ K_obs := fun q₀ x hx ↦ by
    obtain ⟨c, hc⟩ := dual_weights_sum_eq hli S.A A_q hA_eq q₀
    rw [← hc, Finsupp.sum, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun u _ ↦ ?_
    rw [Matrix.smul_mulVec]; exact Submodule.smul_mem _ _ (hSA_K u x hx)
  let K_0 : Submodule ℝ R_lin := K_obs.comap R_lin.subtype
  let Q_sp := R_lin ⧸ K_0
  let obs_R : R_lin →ₗ[ℝ] (List U → Fin ny → ℝ) := obs.comp R_lin.subtype
  have hker_obsR : LinearMap.ker obs_R = K_0 := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, obs_R, K_0,
      Submodule.mem_comap]
    exact ⟨fun h w ↦ congrFun h w, fun h ↦ funext fun w ↦ h w⟩
  have hrange_obsR : LinearMap.range obs_R = hankelSpace (assocΨ H) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    have hreal_sls := ((S.realizes_iff_assocSLS H).mp hreal).1
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]; rintro _ ⟨u, w, rfl⟩
      change obs (wordProd S.A w *ᵥ S.assocSLS.B u) ∈ hankelSpace (assocΨ H)
      have heq : obs (wordProd S.A w *ᵥ S.assocSLS.B u) = shift w (assocΨ H u) := by
        ext w' i
        have hr := congrFun ((SLS.realizes_def S.assocSLS (assocΨ H)).mp hreal_sls u (w ++ w')) i
        rw [SAS.assocSLS_C, SAS.assocSLS_A_eq, wordProd_append, ← Matrix.mulVec_mulVec] at hr
        exact hr.symm
      rw [heq]; exact shift_mem_hankelSpace (assocΨ H) u w
    · rw [hankelSpace_def, Submodule.span_le]; rintro _ ⟨u, w, rfl⟩
      refine ⟨wordProd S.A w *ᵥ S.assocSLS.B u, Submodule.subset_span ⟨u, w, rfl⟩, ?_⟩
      ext w' i
      have hr := congrFun ((SLS.realizes_def S.assocSLS (assocΨ H)).mp hreal_sls u (w ++ w')) i
      rw [SAS.assocSLS_C, SAS.assocSLS_A_eq, wordProd_append, ← Matrix.mulVec_mulVec] at hr
      exact hr.symm
  let e_Q : Q_sp ≃ₗ[ℝ] hankelSpace (assocΨ H) :=
    (Submodule.quotEquivOfEq _ _ hker_obsR.symm).trans
      (obs_R.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange_obsR))
  have hdim_Q : Module.finrank ℝ Q_sp = hankelRank (assocΨ H) := e_Q.finrank_eq
  let m := hankelRank (assocΨ H)
  let e : (Fin m → ℝ) ≃ₗ[ℝ] Q_sp :=
    LinearEquiv.ofFinrankEq (Fin m → ℝ) Q_sp (by rw [Module.finrank_fin_fun, hdim_Q])
  let A_R (q : Fin (np + 1)) : R_lin →ₗ[ℝ] R_lin :=
    { toFun := fun x ↦ ⟨A_q q *ᵥ x.1, hAq_R q x.1 x.2⟩
      map_add' := fun x y ↦ Subtype.ext (by simp [Matrix.mulVec_add])
      map_smul' := fun c x ↦ Subtype.ext (by simp [Matrix.mulVec_smul]) }
  let A_Q (q : Fin (np + 1)) : Q_sp →ₗ[ℝ] Q_sp :=
    K_0.mapQ K_0 (A_R q) fun x hx ↦ hAq_K q x.1 hx
  let C_R : R_lin →ₗ[ℝ] (Fin ny → ℝ) := S.C.mulVecLin.comp R_lin.subtype
  let C_Q : Q_sp →ₗ[ℝ] (Fin ny → ℝ) :=
    K_0.liftQ C_R fun x hx ↦ by simpa [C_R, LinearMap.mem_ker, wordProd_nil] using hx []
  let A_new_q (q : Fin (np + 1)) : Matrix (Fin m) (Fin m) ℝ :=
    LinearMap.toMatrix' (e.symm.toLinearMap.comp ((A_Q q).comp e.toLinearMap))
  let b_new_q (q : Fin (np + 1)) : Fin m → ℝ := e.symm (K_0.mkQ ⟨b_q q, hb_mem q⟩)
  let S_new : SAS U m ny :=
    { A := fun u ↦ ∑ q, ψ q u • A_new_q q
      b := fun u ↦ ∑ q, ψ q u • b_new_q q
      x₀ := e.symm (K_0.mkQ ⟨S.x₀, hx0_mem⟩)
      C := LinearMap.toMatrix' (C_Q.comp e.toLinearMap)
      d := S.d }
  have hS_new_psi : S_new.IsPsiBounded ψ :=
    (SAS.isPsiBounded_def ψ S_new).mpr ⟨hnp, hli, A_new_q, b_new_q, fun x u ↦ by
      simp only [S_new, Matrix.sum_mulVec, Matrix.smul_mulVec, smul_add, Finset.sum_add_distrib]⟩
  have hAQ_apply : ∀ (q : Fin (np + 1)) (x_new : Fin m → ℝ) (x : R_lin),
      e x_new = K_0.mkQ x → e (A_new_q q *ᵥ x_new) = K_0.mkQ (A_R q x) :=
    fun q x_new x hxeq ↦ by
      have hmul : (A_new_q q).mulVecLin =
          e.symm.toLinearMap.comp ((A_Q q).comp e.toLinearMap) := Matrix.toLin'_toMatrix' _
      have h1 := DFunLike.congr_fun hmul x_new
      change A_new_q q *ᵥ x_new = e.symm (A_Q q (e x_new)) at h1
      rw [h1, e.apply_symm_apply, hxeq]; exact Submodule.mapQ_apply _ _ _ _
  have hstep_new : ∀ (u : U) (x_new : Fin m → ℝ) (x : R_lin), e x_new = K_0.mkQ x →
      ∃ hx' : S.toSSR.f x.1 u ∈ R_lin,
        e (S_new.toSSR.f x_new u) = K_0.mkQ ⟨S.toSSR.f x.1 u, hx'⟩ := by
    intro u x_new x hxeq
    have hx' : S.toSSR.f x.1 u ∈ R_lin := by
      rw [SAS.toSSR_f, hdecomp x.1 u]
      exact Submodule.sum_mem _ fun q _ ↦
        Submodule.smul_mem _ _ (R_lin.add_mem (hAq_R q x.1 x.2) (hb_mem q))
    refine ⟨hx', ?_⟩
    rw [SAS.toSSR_f]; dsimp only [S_new]
    rw [Matrix.sum_mulVec]; simp_rw [Matrix.smul_mulVec, ← Finset.sum_add_distrib, ← smul_add]
    rw [map_sum]; simp_rw [map_smul]
    have hq_eq : ∀ q : Fin (np + 1),
        e (A_new_q q *ᵥ x_new + b_new_q q) = K_0.mkQ ⟨A_q q *ᵥ x.1 + b_q q,
          R_lin.add_mem (hAq_R q x.1 x.2) (hb_mem q)⟩ := fun q ↦ by
      rw [map_add, hAQ_apply q x_new x hxeq, show e (b_new_q q) = K_0.mkQ ⟨b_q q, hb_mem q⟩ from
        e.apply_symm_apply _, ← map_add]
      rfl
    simp_rw [hq_eq, ← map_smul, ← map_sum]
    congr 1; apply Subtype.ext
    simp only [Submodule.coe_sum, SetLike.val_smul]
    rw [SAS.toSSR_f, hdecomp x.1 u]
  have hstate_new : ∀ (w : List U) (x_new : Fin m → ℝ) (x : R_lin), e x_new = K_0.mkQ x →
      ∃ hx' : S.toSSR.state x.1 w ∈ R_lin,
        e (S_new.toSSR.state x_new w) = K_0.mkQ ⟨S.toSSR.state x.1 w, hx'⟩ := by
    intro w; induction w with
    | nil => intro x_new x hxeq; exact ⟨x.2, by simpa [SSR.state_nil] using hxeq⟩
    | cons u w ih =>
      intro x_new x hxeq
      obtain ⟨hx1, heq1⟩ := hstep_new u x_new x hxeq
      obtain ⟨hx2, heq2⟩ := ih (S_new.toSSR.f x_new u) ⟨S.toSSR.f x.1 u, hx1⟩ heq1
      exact ⟨hx2, heq2⟩
  have hS_new_real : S_new.Realizes H := (SAS.realizes_def S_new H).mpr fun w ↦ by
    obtain ⟨hxw, hew⟩ := hstate_new w S_new.x₀ ⟨S.x₀, hx0_mem⟩ (e.apply_symm_apply _)
    have hCmul : S_new.C.mulVecLin = C_Q.comp e.toLinearMap := Matrix.toLin'_toMatrix' _
    have hCw : S_new.C *ᵥ S_new.toSSR.state S_new.x₀ w =
        C_Q (e (S_new.toSSR.state S_new.x₀ w)) := DFunLike.congr_fun hCmul _
    have hCw2 : C_Q (K_0.mkQ ⟨S.toSSR.state S.x₀ w, hxw⟩) = S.C *ᵥ S.toSSR.state S.x₀ w :=
      rfl
    rw [hCw, hew, hCw2]
    exact (SAS.realizes_def S H).mp hreal w
  have hn_le : n ≤ m := hle S_new hS_new_psi hS_new_real
  refine (SAS.isMinimal_def S H).mpr ⟨hreal, fun {n'} S' hS' ↦ hn_le.trans ?_⟩
  exact hankelRank_le_of_realizes S'.assocSLS (assocΨ H) ((S'.realizes_iff_assocSLS H).mp hS').1

/-- If `H` is bounded of type `ψ` and UEF with rate `β`, every minimal `ψ`-bounded SAS
realization of `H` is GUES with rate `β`. -/
theorem minimal_psiBounded_isGUESWith_of_isBoundedOfType {np : ℕ}
    (ψ : Fin (np + 1) → U → ℝ) (H : List U → Fin ny → ℝ) (hbd : IsBoundedOfType ψ H)
    {β : ℝ} (huef : IsUEFWith H β) {n : ℕ} (S : SAS U n ny) (hmin : S.IsMinimalPsiBounded ψ H) :
    S.IsGUESWith β :=
  have : Nonempty U := nonempty_of_linearIndependent ((isBoundedOfType_def ψ H).mp hbd).2.1
  minimal_sas_isGUESWith H huef S (hmin.isMinimal_of_isBoundedOfType hbd)

/-- Zero-initial-state `ψ`-bounded GUES realizability equivalence (without `1 ∈ span ψ`). -/
theorem exists_gues_psiBounded_zero_x0_iff {np : ℕ} (ψ : Fin (np + 1) → U → ℝ)
    (H : List U → Fin ny → ℝ) :
    (∃ (n : ℕ) (S : SAS U n ny),
        S.IsPsiBounded ψ ∧ S.x₀ = 0 ∧ S.Realizes H ∧ S.IsGUES) ↔
      IsUF H ∧ FiniteHankelMatrixRank ψ H := by
  constructor
  · rintro ⟨n, S, hpsi, hx0, hreal, hgues⟩
    have : Nonempty U := nonempty_of_linearIndependent ((SAS.isPsiBounded_def ψ S).mp hpsi).2.1
    exact ⟨((exists_gues_sas_iff H).mp ⟨n, S, hreal, hgues⟩).1,
      (realizes_psiBounded_zero_x0_iff ψ H).mp ⟨n, S, hpsi, hx0, hreal⟩⟩
  · rintro ⟨huf, hfm⟩
    obtain ⟨hbd, hfin⟩ := (finiteHankelMatrixRank_iff_bounded_and_finite_hankelSpace ψ H).mp hfm
    have : Nonempty U := nonempty_of_linearIndependent ((isBoundedOfType_def ψ H).mp hbd).2.1
    obtain ⟨β, huef⟩ := (isUEF_def H).mp (isUEF_of_isUF_finite_hankel H hfin huf)
    obtain ⟨n₀, R₀, _, hpsi, hx0, hmin⟩ := exists_minimal_canonicalPsiBoundedSAS ψ H hbd hfin
    obtain ⟨hS₀_real, _⟩ := (SAS.isMinimal_def _ H).mp hmin
    exact ⟨n₀, canonicalPsiBoundedSAS ψ H R₀, hpsi, hx0, hS₀_real,
      (SAS.isGUES_def _).mpr
        ⟨β, (SAS.isGUESWith_def _ β).mp (minimal_sas_isGUESWith H huef _ hmin)⟩⟩

/-- Full `ψ`-bounded GUES realizability equivalence when `1 ∈ span ψ`. -/
theorem exists_gues_psiBounded_iff {np : ℕ} (ψ : Fin (np + 1) → U → ℝ)
    (h1 : (fun _ : U ↦ (1 : ℝ)) ∈ Submodule.span ℝ (Set.range ψ)) (H : List U → Fin ny → ℝ) :
    (∃ (n : ℕ) (S : SAS U n ny), S.IsPsiBounded ψ ∧ S.Realizes H ∧ S.IsGUES) ↔
      IsUF H ∧ FiniteHankelMatrixRank ψ H := by
  constructor
  · rintro ⟨n, S, hpsi, hreal, hgues⟩
    have : Nonempty U := nonempty_of_linearIndependent ((SAS.isPsiBounded_def ψ S).mp hpsi).2.1
    exact ⟨((exists_gues_sas_iff H).mp ⟨n, S, hreal, hgues⟩).1,
      (realizes_psiBounded_iff_of_one_mem_span ψ h1 H).mp ⟨n, S, hpsi, hreal⟩⟩
  · rintro ⟨huf, hfm⟩
    obtain ⟨n, S, hpsi, _, hreal, hgues⟩ :=
      (exists_gues_psiBounded_zero_x0_iff ψ H).mpr ⟨huf, hfm⟩
    exact ⟨n, S, hpsi, hreal, hgues⟩

/-- If `H` has finite Hankel matrix rank with respect to `ψ` and is UF, then `H` is UEF. -/
theorem isUEF_of_isUF_finiteHankelMatrixRank {np : ℕ} (ψ : Fin (np + 1) → U → ℝ)
    (H : List U → Fin ny → ℝ) (hfm : FiniteHankelMatrixRank ψ H) (huf : IsUF H) : IsUEF H :=
  let ⟨hbd, hfin⟩ := (finiteHankelMatrixRank_iff_bounded_and_finite_hankelSpace ψ H).mp hfm
  have : Nonempty U := nonempty_of_linearIndependent ((isBoundedOfType_def ψ H).mp hbd).2.1
  isUEF_of_isUF_finite_hankel H hfin huf

/-- If `H` is UEF with rate `β`, every minimal `ψ`-bounded SAS realization of `H` is GUES with
rate `β` (without requiring `1 ∈ span ψ`). -/
theorem minimal_psiBounded_isGUESWith {np : ℕ} (ψ : Fin (np + 1) → U → ℝ)
    (H : List U → Fin ny → ℝ) {β : ℝ} (huef : IsUEFWith H β) {n : ℕ} (S : SAS U n ny)
    (hmin : S.IsMinimalPsiBounded ψ H) : S.IsGUESWith β :=
  have : Nonempty U := nonempty_of_linearIndependent ((SAS.isPsiBounded_def ψ S).mp hmin.1).2.1
  minimal_sas_isGUESWith H huef S hmin.isMinimal

/-! ### 3. Bilinear Systems Specialization -/

/-- Any bilinear realization of `H` gives `FiniteHankelMatrixRank (bilinearBasis m) H`. -/
theorem finiteHankelMatrixRank_of_isBilinear {m : ℕ} {S : SAS (Fin m → ℝ) n ny}
    {H : List (Fin m → ℝ) → Fin ny → ℝ} (hbil : S.IsBilinear) (hreal : S.Realizes H) :
    FiniteHankelMatrixRank (bilinearBasis m) H :=
  (realizes_psiBounded_iff_of_one_mem_span (bilinearBasis m)
    (bilinearBasis_one_mem_span m) H).mp ⟨n, S, hbil.isPsiBounded, hreal⟩

private lemma exists_minimal_bilinear_zero_x0 {m : ℕ} {H : List (Fin m → ℝ) → Fin ny → ℝ}
    (hm : 0 < m) (hnil : H [] = 0) (hzero_step : ∀ w : List (Fin m → ℝ), H (0 :: w) = H w)
    (hfm : FiniteHankelMatrixRank (bilinearBasis m) H) :
    ∃ (n : ℕ) (S : SAS (Fin m → ℝ) n ny), S.IsBilinear ∧ S.x₀ = 0 ∧ S.IsMinimal H := by
  obtain ⟨hbd, hfin⟩ :=
    (finiteHankelMatrixRank_iff_bounded_and_finite_hankelSpace (bilinearBasis m) H).mp hfm
  obtain ⟨n₀, R₀, hR₀_min, _, hx0, hmin⟩ :=
    exists_minimal_canonicalPsiBoundedSAS (bilinearBasis m) H hbd hfin
  have hR₀_obs := ((isMinimal_sls_iff R₀ (genSeries (bilinearBasis m) H) hR₀_min.1).mp hR₀_min).2
  have hB0 : R₀.B 0 = 0 := by
    refine (SLS.isObservable_iff R₀).mp hR₀_obs (R₀.B 0) fun α ↦ ?_
    rw [← (SLS.realizes_def R₀ (genSeries (bilinearBasis m) H)).mp hR₀_min.1 0 α]
    have heval0 : evalGenSeries (bilinearBasis m) (genSeries (bilinearBasis m) H 0) =
        evalGenSeries (bilinearBasis m) 0 := by
      rw [evalGenSeries_zero]; ext w i
      have hspec := congrFun (genSeries_spec hbd 0 w) i
      have h0 : assocΨ H 0 w = 0 := by rw [assocΨ_apply, hzero_step w, sub_self]
      simp only [h0, Pi.zero_apply, Fin.sum_univ_succ, bilinearBasis_zero, bilinearBasis_succ,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, zero_mul,
        Finset.sum_const_zero, add_zero] at hspec
      exact hspec.symm
    exact congrFun (evalGenSeries_injective ((isBoundedOfType_def _ H).mp hbd).2.1 heval0) α
  exact ⟨n₀, canonicalPsiBoundedSAS (bilinearBasis m) H R₀,
    (SAS.isBilinear_def _).mpr ⟨hm, hnil, R₀.A, R₀.B, hB0, fun x u ↦ by
      simp only [canonicalPsiBoundedSAS, Matrix.sum_mulVec, Matrix.smul_mulVec, smul_add,
        Finset.sum_add_distrib]⟩,
    hx0, hmin⟩

/-- Zero-initial-state bilinear realizability equivalence. -/
theorem realizes_bilinear_zero_x0_iff {m : ℕ} (H : List (Fin m → ℝ) → Fin ny → ℝ) :
    (∃ (n : ℕ) (S : SAS (Fin m → ℝ) n ny), S.IsBilinear ∧ S.x₀ = 0 ∧ S.Realizes H) ↔
      0 < m ∧ H [] = 0 ∧ (∀ w : List (Fin m → ℝ), H (0 :: w) = H w) ∧
        FiniteHankelMatrixRank (bilinearBasis m) H := by
  constructor
  · rintro ⟨n, S, hbil, hx0, hreal⟩
    have ⟨hm, hd0, _, _, hb0, hfg⟩ := (SAS.isBilinear_def S).mp hbil
    have hnil : H [] = 0 := by
      rw [(SAS.realizes_def S H).mp hreal [], SSR.state_nil, hx0, Matrix.mulVec_zero, zero_add, hd0]
    have hzero_step : ∀ w, H (0 :: w) = H w := fun w ↦ by
      have hb_zero : S.b 0 = 0 := by
        simpa [Matrix.mulVec_zero, Fin.sum_univ_succ, bilinearBasis_zero, hb0,
          bilinearBasis_succ] using hfg 0 0
      have hassoc0 : assocΨ H 0 w = 0 := by
        rw [(SLS.realizes_def S.assocSLS (assocΨ H)).mp
          ((S.realizes_iff_assocSLS H).mp hreal).1 0 w, SAS.assocSLS_B]
        simp [hx0, hb_zero]
      exact sub_eq_zero.mp (assocΨ_apply H 0 w ▸ hassoc0)
    exact ⟨hm, hnil, hzero_step, finiteHankelMatrixRank_of_isBilinear hbil hreal⟩
  · rintro ⟨hm, hnil, hzero_step, hfm⟩
    obtain ⟨n₀, S₀, hbil, hx0, hmin⟩ := exists_minimal_bilinear_zero_x0 hm hnil hzero_step hfm
    obtain ⟨hS₀_real, _⟩ := (SAS.isMinimal_def _ H).mp hmin
    exact ⟨n₀, S₀, hbil, hx0, hS₀_real⟩

/-- Zero-initial-state bilinear GUES realizability equivalence. -/
theorem exists_gues_bilinear_zero_x0_iff {m : ℕ} (H : List (Fin m → ℝ) → Fin ny → ℝ) :
    (∃ (n : ℕ) (S : SAS (Fin m → ℝ) n ny),
        S.IsBilinear ∧ S.x₀ = 0 ∧ S.Realizes H ∧ S.IsGUES) ↔
      0 < m ∧ H [] = 0 ∧ (∀ w : List (Fin m → ℝ), H (0 :: w) = H w) ∧
        IsUF H ∧ FiniteHankelMatrixRank (bilinearBasis m) H := by
  constructor
  · rintro ⟨n, S, hbil, hx0, hreal, hgues⟩
    obtain ⟨hm, hnil, hzero, hfm⟩ := (realizes_bilinear_zero_x0_iff H).mp ⟨n, S, hbil, hx0, hreal⟩
    exact ⟨hm, hnil, hzero, ((exists_gues_sas_iff H).mp ⟨n, S, hreal, hgues⟩).1, hfm⟩
  · rintro ⟨hm, hnil, hzero, huf, hfm⟩
    obtain ⟨n₀, S₀, hbil, hx0, hmin⟩ := exists_minimal_bilinear_zero_x0 hm hnil hzero hfm
    obtain ⟨_, hfin⟩ :=
      (finiteHankelMatrixRank_iff_bounded_and_finite_hankelSpace (bilinearBasis m) H).mp hfm
    obtain ⟨β, huef⟩ := (isUEF_def H).mp (isUEF_of_isUF_finite_hankel H hfin huf)
    obtain ⟨hS₀_real, _⟩ := (SAS.isMinimal_def _ H).mp hmin
    exact ⟨n₀, S₀, hbil, hx0, hS₀_real,
      (SAS.isGUES_def _).mpr
        ⟨β, (SAS.isGUESWith_def _ β).mp (minimal_sas_isGUESWith H huef S₀ hmin)⟩⟩

/-- If `H` is UEF with rate `β`, every minimal `bilinearBasis m`-bounded SAS realization of `H`
is GUES with rate `β`. -/
theorem minimal_bilinear_isGUESWith {m : ℕ} (H : List (Fin m → ℝ) → Fin ny → ℝ)
    {β : ℝ} (huef : IsUEFWith H β) {n : ℕ} (S : SAS (Fin m → ℝ) n ny)
    (hmin : S.IsMinimalPsiBounded (bilinearBasis m) H) : S.IsGUESWith β :=
  minimal_psiBounded_isGUESWith (bilinearBasis m) H huef S hmin

/-- Minimality among bilinear realizations of `H`. -/
def SAS.IsMinimalBilinear {m : ℕ} (S : SAS (Fin m → ℝ) n ny)
    (H : List (Fin m → ℝ) → Fin ny → ℝ) : Prop :=
  S.IsBilinear ∧ S.Realizes H ∧
    ∀ {n' : ℕ} (S' : SAS (Fin m → ℝ) n' ny), S'.IsBilinear → S'.Realizes H → n ≤ n'

/-- Unfolded definition of `SAS.IsMinimalBilinear`. -/
theorem SAS.isMinimalBilinear_def {m : ℕ} (S : SAS (Fin m → ℝ) n ny)
    (H : List (Fin m → ℝ) → Fin ny → ℝ) :
    S.IsMinimalBilinear H ↔ S.IsBilinear ∧ S.Realizes H ∧
      ∀ {n' : ℕ} (S' : SAS (Fin m → ℝ) n' ny), S'.IsBilinear → S'.Realizes H → n ≤ n' := Iff.rfl

/-- If `H` is UEF with rate `β`, `H [] = 0`, and `∀ w, H (0 :: w) = H w`, every minimal
bilinear realization of `H` is GUES with rate `β`. -/
theorem minimal_isBilinear_isGUESWith {m : ℕ} (H : List (Fin m → ℝ) → Fin ny → ℝ)
    (hnil : H [] = 0) (hzero_step : ∀ w : List (Fin m → ℝ), H (0 :: w) = H w)
    {β : ℝ} (huef : IsUEFWith H β) {n : ℕ} (S : SAS (Fin m → ℝ) n ny)
    (hmin : S.IsMinimalBilinear H) : S.IsGUESWith β := by
  obtain ⟨hbil, hreal, hle⟩ := (SAS.isMinimalBilinear_def S H).mp hmin
  have hm := ((SAS.isBilinear_def S).mp hbil).1
  have hfm := finiteHankelMatrixRank_of_isBilinear hbil hreal
  obtain ⟨n₀, S₀, hS₀_bil, _, hS₀_min⟩ :=
    exists_minimal_bilinear_zero_x0 hm hnil hzero_step hfm
  obtain ⟨hS₀_real, hS₀_le⟩ := (SAS.isMinimal_def _ H).mp hS₀_min
  have hn_le : n ≤ n₀ := hle S₀ hS₀_bil hS₀_real
  exact minimal_sas_isGUESWith H huef S
    ((SAS.isMinimal_def S H).mpr ⟨hreal, fun S' hS' ↦ hn_le.trans (hS₀_le S' hS')⟩)

/-! ### 4. Counterexamples with Nonzero Initial State -/

/-- Counterexample with `1 ∉ span ψ` and `x₀ ≠ 0`: a minimal `ψ`-bounded SAS realization can be
GUES while `H` fails both `IsBoundedOfType ψ H` and `FiniteHankelMatrixRank ψ H`. -/
theorem psiBounded_nonzero_x0_not_boundedOfType_counterexample :
    ∃ (ψ : Fin 2 → ℝ → ℝ) (S : SAS ℝ 1 1) (H : List ℝ → Fin 1 → ℝ),
      S.IsPsiBounded ψ ∧ S.x₀ ≠ 0 ∧ S.Realizes H ∧ S.IsMinimal H ∧
        S.IsMinimalPsiBounded ψ H ∧ S.IsGUESWith (1 / 2) ∧
        IsUEFWith H (1 / 2) ∧ IsUF H ∧
        ¬ IsBoundedOfType ψ H ∧ ¬ FiniteHankelMatrixRank ψ H := by
  let ψ : Fin 2 → ℝ → ℝ := ![id, fun u ↦ u ^ 2]
  let S : SAS ℝ 1 1 := { A := 0, b := 0, x₀ := fun _ ↦ 1, C := 1, d := 0 }
  let H : List ℝ → Fin 1 → ℝ := fun w ↦ S.C *ᵥ S.toSSR.state S.x₀ w + S.d
  have hli : LinearIndependent ℝ ψ := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h1 := congrFun hc 1; have hneg := congrFun hc (-1)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, id_eq, ψ] at h1 hneg
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    intro i; fin_cases i <;> assumption
  have hpsi : S.IsPsiBounded ψ :=
    (SAS.isPsiBounded_def ψ S).mpr ⟨one_pos, hli, 0, 0, fun x u ↦ by simp [S]⟩
  have hx0_ne : S.x₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; norm_num [S] at h0
  have hreal : S.Realizes H := (SAS.realizes_def S H).mpr fun _ ↦ rfl
  have hnil : H [] = fun _ ↦ 1 := by ext i; simp [H, S]
  have hcons : ∀ (u : ℝ) (w : List ℝ), H (u :: w) = 0 := fun u w ↦ by
    have hstate0 : S.toSSR.state 0 w = 0 := by
      induction w with
      | nil => rfl
      | cons v w ih => simp [SSR.state_cons, SAS.toSSR_f, S, ih]
    have hst : S.toSSR.state S.x₀ (u :: w) = 0 := by
      rw [SSR.state_cons, SAS.toSSR_f]; simpa [S] using hstate0
    ext i; simp [H, hst, S]
  have hmin : S.IsMinimal H := by
    rw [SAS.isMinimal_def]; refine ⟨hreal, fun {n'} S' hS' ↦ ?_⟩
    rw [SAS.realizes_def] at hS'
    rcases Nat.eq_zero_or_pos n' with rfl | hn'
    · have h0 : H [] = H [0] := by
        have hs1 : S'.toSSR.state S'.x₀ [] = 0 := Subsingleton.elim _ _
        have hs2 : S'.toSSR.state S'.x₀ [0] = 0 := Subsingleton.elim _ _
        rw [hS' [], hS' [0], hs1, hs2]
      have hbad := congrFun h0 0; rw [hnil, hcons 0 []] at hbad; norm_num at hbad
    · exact hn'
  have hmin_psi : S.IsMinimalPsiBounded ψ H := by
    obtain ⟨_, hS_le⟩ := (SAS.isMinimal_def S H).mp hmin
    exact (SAS.isMinimalPsiBounded_def ψ S H).mpr ⟨hpsi, hreal, fun S' _ hS' ↦ hS_le S' hS'⟩
  have hgues : S.IsGUESWith (1 / 2) := by
    rw [SAS.isGUESWith_def, SLS.isGUESWith_def]
    refine ⟨by norm_num, by norm_num, ⟨1, zero_le_one, fun u ↦ ?_⟩, 1, le_rfl, fun w ↦ ?_⟩
    · have hBu : S.assocSLS.B u = fun _ ↦ -1 := by ext i; simp [SAS.assocSLS_B, S]
      rw [hBu, euclidNorm_eq_sqrt_sum_sq]; norm_num
    · cases w with
      | nil => simp [wordProd_nil]
      | cons u v =>
        have hAu : S.assocSLS.A u = 0 := by rw [SAS.assocSLS_A]; rfl
        rw [wordProd_cons, hAu, Matrix.mul_zero, l2Norm_zero]; positivity
  have huef : IsUEFWith H (1 / 2) := (isUEFWith_def H (1 / 2)).mpr
    ⟨by norm_num, by norm_num, 1, one_pos, fun v w ↦ by
      cases v with
      | nil =>
        cases w with
        | nil => simp
        | cons u w' =>
          have hlen : ([] : List ℝ).length = 0 := rfl
          rw [List.append_nil, hcons u w', hnil, hlen, pow_zero, mul_one, zero_sub, euclidNorm_neg,
            euclidNorm_eq_sqrt_sum_sq]; norm_num
      | cons u v' =>
        obtain ⟨u', w', hww⟩ : ∃ u' w', w ++ u :: v' = u' :: w' := by
          cases w with
          | nil => exact ⟨u, v', rfl⟩
          | cons a as => exact ⟨a, as ++ u :: v', rfl⟩
        rw [hww, hcons u' w', hcons u v', sub_self, euclidNorm_zero]; positivity⟩
  have hnbd : ¬ IsBoundedOfType ψ H := fun hbd ↦ by
    obtain ⟨_, _, S_q, hS_q⟩ := (isBoundedOfType_def ψ H).mp hbd
    have h0 := congrFun (hS_q 0 []) 0
    rw [assocΨ_apply, hcons 0 [], hnil] at h0
    simp [ψ, evalGenSeries_nil] at h0
  have hnfm : ¬ FiniteHankelMatrixRank ψ H :=
    fun hfm ↦ hnbd ((finiteHankelMatrixRank_def ψ H).mp hfm).1
  exact ⟨ψ, S, H, hpsi, hx0_ne, hreal, hmin, hmin_psi, hgues, huef, huef.isUF, hnbd, hnfm⟩

/-- Counterexample showing `H [] = 0` is essential for `minimal_isBilinear_isGUESWith`:
for `H ≡ 1`, a 1D bilinear realization with `A = 1`, `x₀ = 1` is minimal among bilinear
realizations (since every 0D bilinear system has `H [] = 0`), yet is neither GUES nor minimal
among general SASs. -/
theorem minimal_bilinear_nonzero_x0_not_gues_counterexample :
    ∃ (S : SAS (Fin 1 → ℝ) 1 1) (H : List (Fin 1 → ℝ) → Fin 1 → ℝ),
      S.IsBilinear ∧ S.x₀ ≠ 0 ∧ S.Realizes H ∧ IsUEFWith H (1 / 2) ∧ IsUF H ∧
        FiniteHankelMatrixRank (bilinearBasis 1) H ∧ S.IsMinimalBilinear H ∧
        ¬ S.IsGUES ∧ ¬ S.IsMinimal H := by
  let S : SAS (Fin 1 → ℝ) 1 1 :=
    { A := fun _ ↦ 1, b := 0, x₀ := fun _ ↦ 1, C := 1, d := 0 }
  let H : List (Fin 1 → ℝ) → Fin 1 → ℝ := fun _ _ ↦ 1
  let A_q : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![1, 0]
  have hbil : S.IsBilinear := by
    rw [SAS.isBilinear_def]
    refine ⟨one_pos, rfl, A_q, 0, rfl, fun x u ↦ ?_⟩
    simp [S, A_q, Fin.sum_univ_two, bilinearBasis_zero]
  have hx0_ne : S.x₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; norm_num [S] at h0
  have hreal : S.Realizes H := (SAS.realizes_def S H).mpr fun w ↦ by
    have hst : S.toSSR.state S.x₀ w = S.x₀ := by
      induction w with
      | nil => rfl
      | cons u w ih => simpa [SSR.state_cons, SAS.toSSR_f, S] using ih
    rw [hst]; ext i; simp [H, S]
  have huef : IsUEFWith H (1 / 2) := (isUEFWith_def H (1 / 2)).mpr
    ⟨by norm_num, by norm_num, 1, one_pos, fun v w ↦ by
      have h0 : H (w ++ v) - H v = 0 := by ext i; simp [H]
      rw [h0, euclidNorm_zero]; positivity⟩
  have hfm : FiniteHankelMatrixRank (bilinearBasis 1) H :=
    finiteHankelMatrixRank_of_isBilinear hbil hreal
  have hmin_bil : S.IsMinimalBilinear H := by
    rw [SAS.isMinimalBilinear_def]
    refine ⟨hbil, hreal, fun {n'} S' hS'_bil hS'_real ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n' with rfl | hn'
    · have hd0 : S'.d = 0 := ((SAS.isBilinear_def S').mp hS'_bil).2.1
      have h0 : H [] = 0 := by
        rw [(SAS.realizes_def S' H).mp hS'_real [], SSR.state_nil]
        have hx0' : S'.x₀ = 0 := Subsingleton.elim _ _
        rw [hx0', Matrix.mulVec_zero, zero_add, hd0]
      have hbad := congrFun h0 0; norm_num [H] at hbad
    · exact hn'
  have hngues : ¬ S.IsGUES := by
    rw [SAS.isGUES_def]; rintro ⟨β, hgues⟩
    obtain ⟨hβ0, hβ1, _, Cg, _, hAw⟩ := (SLS.isGUESWith_def S.assocSLS β).mp hgues
    have hprod : ∀ m : ℕ, wordProd S.assocSLS.A (List.replicate m 0) = 1 := fun m ↦ by
      induction m with
      | zero => simp [wordProd_nil]
      | succ m ih =>
        rw [List.replicate_succ, wordProd_cons, SAS.assocSLS_A, ih, Matrix.mul_one]
    have h1_le : ∀ k : ℕ, (1 : ℝ) ≤ Cg * β ^ k := fun k ↦ by
      have hwk := hAw (List.replicate k 0)
      rw [hprod k, l2Norm_one, List.length_replicate] at hwk; exact hwk
    have htend : Filter.Tendsto (fun k : ℕ ↦ Cg * β ^ k) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).const_mul Cg
    have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall h1_le)
    linarith
  have hnmin : ¬ S.IsMinimal H := fun hmin ↦ by
    let S₀ : SAS (Fin 1 → ℝ) 0 1 :=
      { A := 0, b := 0, x₀ := 0, C := 0, d := fun _ ↦ 1 }
    have hS₀_real : S₀.Realizes H := (SAS.realizes_def S₀ H).mpr fun w ↦ by
      have hs0 : S₀.toSSR.state S₀.x₀ w = 0 := Subsingleton.elim _ _
      rw [hs0, Matrix.mulVec_zero, zero_add]
    have hbad := ((SAS.isMinimal_def S H).mp hmin).2 S₀ hS₀_real; omega
  exact ⟨S, H, hbil, hx0_ne, hreal, huef, huef.isUF, hfm, hmin_bil, hngues, hnmin⟩

end BoundedSAS

end

end Papers.arxiv_2607_03849
