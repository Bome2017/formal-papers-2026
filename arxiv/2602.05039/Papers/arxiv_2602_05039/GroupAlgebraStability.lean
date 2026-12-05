module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bachner, "Linear sofic
   representations of amenable algebras", arXiv:2602.05039 (v3),
   https://arxiv.org/abs/2602.05039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.MarkedGroup.Orderable
public import PaperLib.GroupTheory.Sofic.Defs
public import PaperLib.RepresentationTheory.Lie.HarishChandra
public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.ResiduallyFinite
public import Papers.arxiv_2602_05039.AmenableExamples
public import Papers.arxiv_2602_05039.Defs
public import Papers.arxiv_2602_05039.GroupAlgebraSofic
public import Papers.arxiv_2602_05039.LinearSoficApprox
public import Papers.arxiv_2602_05039.MainTheorem
public import Papers.arxiv_2602_05039.SoficGroupApprox
public import Papers.arxiv_2602_05039.WeakStability
public import TauCeti.GroupTheory.Amenable.DiscreteFoelner

import PaperLib.LinearAlgebra.GeneralLinearGroup.Malcev
import PaperLib.NumberTheory.ArithmeticInterpretability.FinitelyGenerated
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak Stability of Amenable Domains and Group Algebras (`thm:weak stability`)

This module formalizes the main theorems of Section 6 (`\label{thm:weak stability}`, lines
825–874) and the introductory weak-stability theorem (lines 150–154) of Benjamin Bachner,
*Linear sofic representations of amenable algebras* (`arXiv:2602.05039v3`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Weak stability from true linear sofic representations (`\label{thm:weak stability}` `(1)`)**:
   - `isWeaklyStable_iff_exists_nonUnitalAlgHom_isLinearSoficApprox`: a finitely generated amenable
     domain `(A, S)` is weakly stable iff it admits a sequence of true representations
     `ψ j : A →ₙₐ[K] M_{m_j}(K)` forming a linear sofic representation.
   - `isWeaklyStable_iff_of_adjoin_eq_top`: independence of weak stability from the finite
     generating set `S`.
   - `isResiduallyFiniteDim_of_isWeaklyStable`: every weakly stable finitely generated amenable
     domain is residually finite dimensional (`Algebra.IsResiduallyFiniteDim K A`).
2. **Weak stability of amenable group algebras (`\label{thm:weak stability}` `(2)`)**:
   - `isWeaklyStable_monoidAlgebra_iff_residuallyFinite`: for any discrete amenable group `Γ`
     whose group algebra `MonoidAlgebra K Γ` is a finitely generated domain, `MonoidAlgebra K Γ`
     is weakly stable iff `Γ` is residually finite.
   - `isWeaklyStable_monoidAlgebra_iff_residuallyFinite_of_fg`: the introductory theorem for
     finitely generated discrete amenable groups `Γ` with `[IsDomain (K[Γ])]`.

## Main declarations

- `Papers.«arxiv-2602.05039».isWeaklyStable_iff_exists_nonUnitalAlgHom_isLinearSoficApprox`,
  `Papers.«arxiv-2602.05039».isWeaklyStable_iff_of_adjoin_eq_top`,
  `Papers.«arxiv-2602.05039».isResiduallyFiniteDim_of_isWeaklyStable`
- `Papers.«arxiv-2602.05039».isWeaklyStable_monoidAlgebra_iff_residuallyFinite`,
  `Papers.«arxiv-2602.05039».isWeaklyStable_monoidAlgebra_iff_residuallyFinite_of_fg`

## Source correspondence

Anchored to
`Linear_sofic_representations_of_amenable_algebras_12.tex`:
- RFD observation (lines 825–829): `isResiduallyFiniteDim_of_isWeaklyStable`.
- Theorem `\label{thm:weak stability}` `(1)` (lines 840–863):
  `isWeaklyStable_iff_exists_nonUnitalAlgHom_isLinearSoficApprox`,
  `isWeaklyStable_iff_of_adjoin_eq_top`.
- Theorem `\label{thm:weak stability}` `(2)` and Introductory Theorem (lines 150–154, 847–874):
  `isWeaklyStable_monoidAlgebra_iff_residuallyFinite`,
  `isWeaklyStable_monoidAlgebra_iff_residuallyFinite_of_fg`.
-/

public section

namespace Papers.arxiv_2602_05039

open Matrix

/-! ### 1. Rank Bounds and Main Weak Stability Characterizations -/

section MainWeakStability

private lemma finrank_iInf_ker_ge {K : Type*} [Field K] {n : ℕ} {A : Type*}
    (W₀ : Finset A) (M : A → Matrix (Fin n) (Fin n) K) :
    n ≤ Module.finrank K ↥(⨅ w ∈ W₀, LinearMap.ker (M w).mulVecLin) +
      ∑ w ∈ W₀, (M w).rank := by
  classical
  induction W₀ using Finset.induction_on with
  | empty =>
    have htop : (⨅ w ∈ (∅ : Finset A), LinearMap.ker (M w).mulVecLin) = ⊤ := by simp
    rw [htop, finrank_top, Module.finrank_fin_fun, Finset.sum_empty, add_zero]
  | @insert a s ha ih =>
    rw [Finset.iInf_insert, Finset.sum_insert ha]
    set Q := ⨅ w ∈ s, LinearMap.ker (M w).mulVecLin
    set P := LinearMap.ker (M a).mulVecLin
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq P Q
    have hsup : Module.finrank K ↥(P ⊔ Q) ≤ n := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (P ⊔ Q)
    have hrn := (M a).mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at hrn
    have hrk : (M a).rank = Module.finrank K ↥(LinearMap.range (M a).mulVecLin) := rfl
    have hP : (M a).rank + Module.finrank K ↥P = n := by rw [hrk]; exact hrn
    have ih' : n ≤ Module.finrank K ↥Q + ∑ w ∈ s, (M w).rank := ih
    change n ≤ Module.finrank K ↥(P ⊓ Q) + ((M a).rank + ∑ w ∈ s, (M w).rank)
    omega

private lemma isLinearSoficApprox_of_tendsto_normRank_sub {K A : Type*} [Field K] [Ring A]
    [Nontrivial A] [Algebra K A] {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤)
    {n : ℕ → ℕ} {φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    {ψ : ∀ k, A →ₙₐ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (hφ : IsLinearSoficApprox K S φ)
    (h1 : Filter.Tendsto (fun k ↦ (φ k 1 - ψ k 1).normRank) Filter.atTop (nhds 0))
    (hgen : ∀ s ∈ S, Filter.Tendsto (fun k ↦ (φ k s - ψ k s).normRank) Filter.atTop (nhds 0)) :
    IsLinearSoficApprox K S (fun k ↦ nonUnitalAlgHomToLinearMap (ψ k)) := by
  have htend_all := tendsto_normRank_sub_zero_of_adjoin hS (hφ.isUnitalAsymptoticHom hS) h1 hgen
  rw [isLinearSoficApprox_iff]
  intro d hd
  let W₀ := wordFinset S d
  have h1W : (1 : A) ∈ W₀ := one_mem_wordFinset S d
  have hW_pos : 0 < W₀.card := wordFinset_card_pos S d
  let η : ℝ := 1 / (2 * (d : ℝ) * (W₀.card : ℝ))
  have hη : 0 < η := by positivity
  have hev_W : ∀ᶠ k in Filter.atTop, ∀ w ∈ W₀, (φ k w - ψ k w).normRank < η :=
    (Filter.eventually_all_finset W₀).mpr fun w _ ↦ (htend_all w).eventually (gt_mem_nhds hη)
  filter_upwards [hev_W, (isLinearSoficApprox_iff K S φ).mp hφ (2 * d) (by omega)] with k hkW hφk
  refine (isDApprox_iff K S d (nonUnitalAlgHomToLinearMap (ψ k))).mpr ⟨hd, ⊤, ?_, ?_, ?_⟩
  · intro x _ y _ u _
    simp only [nonUnitalAlgHomToLinearMap_apply, map_mul]
  · rw [finrank_top, Module.finrank_fin_fun]
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    exact mul_le_of_le_one_left (Nat.cast_nonneg (n k))
      (by linarith [one_div_pos.mpr hd_pos])
  · intro a ha ha0
    rcases Nat.eq_zero_or_pos (n k) with hn0 | hnpos
    · have hφk' : IsDApprox K S (2 * d) (φ k) := hφk
      obtain ⟨_, _, _, _, hrankφ⟩ := (isDApprox_iff K S (2 * d) (φ k)).mp hφk'
      have hr1 := hrankφ 1 (one_mem_wordSubmodule K S (2 * d)) one_ne_zero
      change 1 - 1 / ((2 * d : ℕ) : ℝ) ≤ (φ k 1).normRank at hr1
      have hnr0 : (φ k 1).normRank = 0 := by
        rw [Matrix.normRank_def, show (n k : ℝ) = 0 by exact_mod_cast hn0, div_zero]
      rw [hnr0] at hr1
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have : 1 / ((2 * d : ℕ) : ℝ) ≤ 1 / 2 := by
        push_cast
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hn_real : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hnpos
    let U : Submodule K (Fin (n k) → K) := ⨅ w ∈ W₀, LinearMap.ker (φ k w - ψ k w).mulVecLin
    have hU_dim_nat := finrank_iInf_ker_ge W₀ (fun w ↦ φ k w - ψ k w)
    have hsum_lt :
        (∑ w ∈ W₀, ((φ k w - ψ k w).rank : ℝ)) < (1 / (2 * (d : ℝ))) * (n k : ℝ) := by
      have hterm : ∀ w ∈ W₀, ((φ k w - ψ k w).rank : ℝ) < η * (n k : ℝ) := fun w hw ↦ by
        have hlt := hkW w hw
        rwa [Matrix.normRank_def, div_lt_iff₀ hn_real] at hlt
      have hsum_le : (∑ w ∈ W₀, ((φ k w - ψ k w).rank : ℝ)) < ∑ _w ∈ W₀, η * (n k : ℝ) :=
        Finset.sum_lt_sum_of_nonempty ⟨1, h1W⟩ hterm
      have hrhs : (∑ _w ∈ W₀, η * (n k : ℝ)) = (1 / (2 * (d : ℝ))) * (n k : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        dsimp only [η]
        have hW_ne : (W₀.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW_pos.ne'
        field_simp [hW_ne]
      linarith
    have hU_dim : (1 - 1 / (2 * (d : ℝ))) * (n k : ℝ) ≤ (Module.finrank K ↥U : ℝ) := by
      have hcast : (n k : ℝ) ≤ (Module.finrank K ↥U : ℝ) +
          ∑ w ∈ W₀, ((φ k w - ψ k w).rank : ℝ) := by
        exact_mod_cast hU_dim_nat
      linarith [show (1 - 1 / (2 * (d : ℝ))) * (n k : ℝ) =
        (n k : ℝ) - (1 / (2 * (d : ℝ))) * (n k : ℝ) by ring]
    have hU_agree : ∀ u ∈ U, ψ k a *ᵥ u = φ k a *ᵥ u := by
      intro u hu
      have ha_span : a ∈ Submodule.span K (W₀ : Set A) := by
        rw [← wordSubmodule_def]; exact ha
      refine Submodule.span_induction (p := fun z _ ↦ ψ k z *ᵥ u = φ k z *ᵥ u)
        (fun w hw ↦ ?_)
        (by rw [map_zero, map_zero, Matrix.zero_mulVec])
        (fun x y _ _ hx hy ↦ by
          rw [map_add, map_add, Matrix.add_mulVec, Matrix.add_mulVec, hx, hy])
        (fun c x _ hx ↦ by
          rw [map_smul, map_smul, Matrix.smul_mulVec, Matrix.smul_mulVec, hx])
        ha_span
      have hle : U ≤ LinearMap.ker (φ k w - ψ k w).mulVecLin := iInf₂_le w hw
      have hker : u ∈ LinearMap.ker (φ k w - ψ k w).mulVecLin := hle hu
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero] at hker
      exact hker.symm
    let T_ψ : U →ₗ[K] (Fin (n k) → K) := (ψ k a).mulVecLin.comp U.subtype
    let T_φ : U →ₗ[K] (Fin (n k) → K) := (φ k a).mulVecLin.comp U.subtype
    have hker_eq : LinearMap.ker T_ψ = LinearMap.ker T_φ := by
      ext u
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
        Matrix.mulVecLin_apply, T_ψ, T_φ, hU_agree u.1 u.2]
    have hker_Tφ_le : Module.finrank K ↥(LinearMap.ker T_φ) ≤
        Module.finrank K ↥(LinearMap.ker (φ k a).mulVecLin) := by
      let ι : LinearMap.ker T_φ →ₗ[K] LinearMap.ker (φ k a).mulVecLin :=
        { toFun := fun u ↦ ⟨u.1.1, LinearMap.mem_ker.mp u.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hι : Function.Injective ι := fun u₁ u₂ h ↦
        Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker (φ k a).mulVecLin ↦ z.1) h))
      exact LinearMap.finrank_le_finrank_of_injective hι
    obtain ⟨_, _, _, _, hrankφ⟩ := (isDApprox_iff K S (2 * d) (φ k)).mp hφk
    have ha_2d : a ∈ wordSubmodule K S (2 * d) := wordSubmodule_mono K S (by omega) ha
    have hrk_φ : (1 - 1 / (2 * (d : ℝ))) * (n k : ℝ) ≤ ((φ k a).rank : ℝ) := by
      have h := hrankφ a ha_2d ha0
      change 1 - 1 / ((2 * d : ℕ) : ℝ) ≤ (φ k a).normRank at h
      rw [Matrix.normRank_def, le_div_iff₀ hn_real] at h
      simpa using h
    have hrn_φ := (φ k a).mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at hrn_φ
    have hker_φ_le : (Module.finrank K ↥(LinearMap.ker (φ k a).mulVecLin) : ℝ) ≤
        (1 / (2 * (d : ℝ))) * (n k : ℝ) := by
      have hcast : ((φ k a).rank : ℝ) +
          (Module.finrank K ↥(LinearMap.ker (φ k a).mulVecLin) : ℝ) = (n k : ℝ) := by
        exact_mod_cast hrn_φ
      linarith [show (1 - 1 / (2 * (d : ℝ))) * (n k : ℝ) =
        (n k : ℝ) - (1 / (2 * (d : ℝ))) * (n k : ℝ) by ring]
    have hrn_Tψ := T_ψ.finrank_range_add_finrank_ker
    have hrange_le : Module.finrank K ↥(LinearMap.range T_ψ) ≤ (ψ k a).rank := by
      refine Submodule.finrank_mono ?_
      rintro _ ⟨u, rfl⟩
      exact ⟨u.1, rfl⟩
    have hker_Tψ_le : (Module.finrank K ↥(LinearMap.ker T_ψ) : ℝ) ≤
        (1 / (2 * (d : ℝ))) * (n k : ℝ) :=
      (Nat.cast_le.mpr (hker_eq ▸ hker_Tφ_le)).trans hker_φ_le
    have hrn_Tψ_real : (Module.finrank K ↥(LinearMap.range T_ψ) : ℝ) +
        (Module.finrank K ↥(LinearMap.ker T_ψ) : ℝ) = (Module.finrank K ↥U : ℝ) := by
      exact_mod_cast hrn_Tψ
    have hrange_ge : (1 - 1 / (d : ℝ)) * (n k : ℝ) ≤ ((ψ k a).rank : ℝ) := by
      have hrng_real : (Module.finrank K ↥(LinearMap.range T_ψ) : ℝ) ≤ ((ψ k a).rank : ℝ) :=
        Nat.cast_le.mpr hrange_le
      have hhalf : (1 / (2 * (d : ℝ)) : ℝ) + 1 / (2 * (d : ℝ)) = 1 / (d : ℝ) := by
        have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
        field_simp [hd_ne]; ring
      linarith [show (1 - 1 / (d : ℝ)) * (n k : ℝ) =
        (n k : ℝ) - (1 / (d : ℝ)) * (n k : ℝ) by ring,
        show (1 - 1 / (2 * (d : ℝ))) * (n k : ℝ) =
          (n k : ℝ) - (1 / (2 * (d : ℝ))) * (n k : ℝ) by ring,
        show (1 / (d : ℝ)) * (n k : ℝ) =
          (1 / (2 * (d : ℝ))) * (n k : ℝ) + (1 / (2 * (d : ℝ))) * (n k : ℝ) by
            rw [← add_mul, hhalf]]
    rw [nonUnitalAlgHomToLinearMap_apply, Matrix.normRank_def, le_div_iff₀ hn_real]
    exact hrange_ge

private noncomputable def algHomOfIsDApproxLocal {K A : Type*} [Field K] [Ring A] [Nontrivial A]
    [Algebra K A] {S : Finset A} {d n₀ : ℕ} (hd_n : n₀ < d) (hd_top : wordSubmodule K S d = ⊤)
    {φ₀ : A →ₗ[K] Matrix (Fin n₀) (Fin n₀) K} (hφ₀ : IsDApprox K S d φ₀) :
    A →ₐ[K] Matrix (Fin n₀) (Fin n₀) K := by
  cases n₀ with
  | zero => exact AlgHom.ofLinearMap φ₀ (Subsingleton.elim _ _) fun _ _ ↦ Subsingleton.elim _ _
  | succ m =>
    let n₀ := m + 1
    have hn₀_pos : 0 < n₀ := Nat.succ_pos m
    have hD := (isDApprox_iff K S d φ₀).mp hφ₀
    have hd_pos : 0 < d := hD.1
    let U : Submodule K (Fin n₀ → K) := hD.2.choose
    have hU_spec := hD.2.choose_spec
    have hmul := hU_spec.1
    have hdim := hU_spec.2.1
    have hrank := hU_spec.2.2
    have hdiv_lt : (n₀ : ℝ) / (d : ℝ) < 1 :=
      (div_lt_one (Nat.cast_pos.mpr hd_pos)).mpr (Nat.cast_lt.mpr hd_n)
    have hident : (1 - 1 / (d : ℝ)) * (n₀ : ℝ) = (n₀ : ℝ) - (n₀ : ℝ) / (d : ℝ) := by ring
    have hU_gt : (n₀ : ℝ) - 1 < (Module.finrank K ↥U : ℝ) := by linarith
    have hU_ge : n₀ ≤ Module.finrank K ↥U := by
      by_contra hlt
      have : (Module.finrank K ↥U : ℝ) + 1 ≤ (n₀ : ℝ) :=
        by exact_mod_cast (show Module.finrank K ↥U + 1 ≤ n₀ by omega)
      linarith
    have hU_top : U = ⊤ := Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le U) (by rw [Module.finrank_fin_fun]; exact hU_ge))
    have hφ_mul : ∀ x y : A, φ₀ (x * y) = φ₀ x * φ₀ y := fun x y ↦ by
      ext i j
      have hx : x ∈ wordSubmodule K S d := by rw [hd_top]; trivial
      have hy : y ∈ wordSubmodule K S d := by rw [hd_top]; trivial
      have hu : Pi.single j (1 : K) ∈ U := by rw [hU_top]; trivial
      simpa using congrFun (hmul x hx y hy (Pi.single j 1) hu) i
    have hr1 := hrank 1 (by rw [hd_top]; trivial) one_ne_zero
    rw [Matrix.normRank_def, le_div_iff₀ (Nat.cast_pos.mpr hn₀_pos)] at hr1
    have hrk_gt : (n₀ : ℝ) - 1 < ((φ₀ 1).rank : ℝ) := by linarith
    have hrk_ge : n₀ ≤ (φ₀ 1).rank := by
      by_contra hlt
      have : ((φ₀ 1).rank : ℝ) + 1 ≤ (n₀ : ℝ) :=
        by exact_mod_cast (show (φ₀ 1).rank + 1 ≤ n₀ by omega)
      linarith
    have hrn := (φ₀ 1).mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at hrn
    have hker_bot : LinearMap.ker (φ₀ 1).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp (by
        change (φ₀ 1).rank + Module.finrank K ↥(LinearMap.ker (φ₀ 1).mulVecLin) = n₀ at hrn
        omega)
    have hφ_one : φ₀ 1 = 1 := by
      ext i j
      let u : Fin n₀ → K := Pi.single j 1
      have hdiff : φ₀ 1 *ᵥ u - u ∈ LinearMap.ker (φ₀ 1).mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
          ← hφ_mul 1 1, mul_one, sub_self]
      rw [hker_bot, Submodule.mem_bot] at hdiff
      simpa [u, Matrix.one_apply, Pi.single_apply] using congrFun (sub_eq_zero.mp hdiff) i
    exact AlgHom.ofLinearMap φ₀ hφ_one hφ_mul

private lemma algHomOfIsDApproxLocal_apply {K A : Type*} [Field K] [Ring A] [Nontrivial A]
    [Algebra K A] {S : Finset A} {d n₀ : ℕ} (hd_n : n₀ < d) (hd_top : wordSubmodule K S d = ⊤)
    {φ₀ : A →ₗ[K] Matrix (Fin n₀) (Fin n₀) K} (hφ₀ : IsDApprox K S d φ₀) (a : A) :
    algHomOfIsDApproxLocal hd_n hd_top hφ₀ a = φ₀ a := by
  cases n₀ <;> rfl

private lemma pos_and_finrank_wordSubmodule_le_local {K A : Type*} [Field K] [Ring A] [Nontrivial A]
    [Algebra K A] {S : Finset A} {d n₀ : ℕ} {φ₀ : A →ₗ[K] Matrix (Fin n₀) (Fin n₀) K}
    (hφ₀ : IsDApprox K S d φ₀) (hd : n₀ + 2 ≤ d) :
    0 < n₀ ∧ Module.finrank K ↥(wordSubmodule K S d) ≤ n₀ := by
  obtain ⟨hd_pos, _, _, _, hrank⟩ := (isDApprox_iff K S d φ₀).mp hφ₀
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
  have h1d_le : (1 : ℝ) / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd_ge2
  have hn₀_pos : 0 < n₀ := by
    by_contra hn0
    have hn0_eq : n₀ = 0 := Nat.eq_zero_of_not_pos hn0
    subst hn0_eq
    have hr1 := hrank 1 (one_mem_wordSubmodule K S d) one_ne_zero
    rw [Matrix.normRank_of_zero] at hr1
    linarith
  let v : Fin n₀ → K := Pi.single ⟨0, hn₀_pos⟩ 1
  have hv_ne : v ≠ 0 := fun hv0 ↦ by simpa [v] using congrFun hv0 ⟨0, hn₀_pos⟩
  let f : wordSubmodule K S d →ₗ[K] (Fin n₀ → K) :=
    (evalAtVec φ₀ v).comp (wordSubmodule K S d).subtype
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨a, ha_mem⟩ ha_ker
    by_contra ha_ne
    have ha0 : a ≠ 0 := fun h ↦ ha_ne (Subtype.ext h)
    have hr := hrank a ha_mem ha0
    rw [Matrix.normRank_def, le_div_iff₀ (Nat.cast_pos.mpr hn₀_pos)] at hr
    have hdiv_lt : (n₀ : ℝ) / (d : ℝ) < 1 :=
      (div_lt_one (Nat.cast_pos.mpr hd_pos)).mpr (by exact_mod_cast (show n₀ < d by omega))
    have hident : (1 - 1 / (d : ℝ)) * (n₀ : ℝ) = (n₀ : ℝ) - (n₀ : ℝ) / (d : ℝ) := by ring
    have hrk_gt : (n₀ : ℝ) - 1 < ((φ₀ a).rank : ℝ) := by linarith
    have hrk_ge : n₀ ≤ (φ₀ a).rank := by
      by_contra hlt
      have : ((φ₀ a).rank : ℝ) + 1 ≤ (n₀ : ℝ) :=
        by exact_mod_cast (show (φ₀ a).rank + 1 ≤ n₀ by omega)
      linarith
    have hrn := (φ₀ a).mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at hrn
    have hker_bot : LinearMap.ker (φ₀ a).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp (by
        change (φ₀ a).rank + Module.finrank K ↥(LinearMap.ker (φ₀ a).mulVecLin) = n₀ at hrn
        omega)
    have hv_ker : v ∈ LinearMap.ker (φ₀ a).mulVecLin := by
      simpa [f, LinearMap.mem_ker, evalAtVec_apply] using LinearMap.mem_ker.mp ha_ker
    rw [hker_bot, Submodule.mem_bot] at hv_ker
    exact hv_ne hv_ker
  refine ⟨hn₀_pos, ?_⟩
  simpa using LinearMap.finrank_le_finrank_of_injective hf_inj

/-- **Weak Stability Theorem, Part (1) (`\label{thm:weak stability}` `(1)`, TeX lines 840–863)**:
for a finitely generated amenable `K`-algebra `A` without zero divisors (`Algebra.adjoin K S = ⊤`),
`A` is weakly stable with respect to `S` if and only if there exists a sequence of true
representations `ψ j : A →ₙₐ[K] Matrix (Fin (m j)) (Fin (m j)) K` forming a linear sofic
approximation of `(A, S)`. -/
theorem isWeaklyStable_iff_exists_nonUnitalAlgHom_isLinearSoficApprox
    {K A : Type*} [Field K] [Ring A] [IsDomain A] [Algebra K A]
    {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤) (hA : IsAmenableAlgebra K A) :
    IsWeaklyStable K S ↔
      ∃ (m : ℕ → ℕ) (ψ : ∀ j, A →ₙₐ[K] Matrix (Fin (m j)) (Fin (m j)) K),
        IsLinearSoficApprox K S (fun j ↦ nonUnitalAlgHomToLinearMap (ψ j)) := by
  constructor
  · intro hWS
    by_cases hS0 : ∃ s₀ ∈ S, s₀ ≠ 0
    · obtain ⟨s₀, hs₀S, hs₀_ne⟩ := hS0
      obtain ⟨n, φ, hn_pos, hφ⟩ := exists_isLinearSoficApprox hA S
      obtain ⟨ψ, hψ⟩ := exists_approx_nonUnital_of_isWeaklyStable hWS hφ
      have hs₀_deg : s₀ ∈ wordSubmodule K S 1 := mem_wordSubmodule_of_mem K S hs₀S le_rfl
      have hφ_s₀_1 : Filter.Tendsto (fun k ↦ (φ k s₀).normRank) Filter.atTop (nhds 1) := by
        refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
        obtain ⟨d₀, hd₀⟩ := exists_nat_one_div_lt hε
        let d := d₀ + 1
        obtain ⟨K₀, hK₀⟩ :=
          Filter.eventually_atTop.mp ((isLinearSoficApprox_iff K S φ).mp hφ d (Nat.succ_pos d₀))
        refine ⟨K₀, fun k hk ↦ ?_⟩
        obtain ⟨_, _, _, _, hrank⟩ := (isDApprox_iff K S d (φ k)).mp (hK₀ k hk)
        have hrk := hrank s₀ (wordSubmodule_mono K S (Nat.succ_pos d₀) hs₀_deg) hs₀_ne
        have h1d : (1 : ℝ) / (d : ℝ) < ε := by simpa [d] using hd₀
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith [Matrix.normRank_le_one (φ k s₀)]⟩
      have hψ_s₀_1 : Filter.Tendsto (fun k ↦ (ψ k s₀).normRank) Filter.atTop (nhds 1) := by
        have hclose : Filter.Tendsto (fun k ↦ (ψ k s₀).normRank - (φ k s₀).normRank)
            Filter.atTop (nhds 0) :=
          squeeze_zero_norm (fun k ↦ by
            simpa only [Real.norm_eq_abs, abs_sub_comm] using
              Matrix.abs_normRank_sub_le (φ k s₀) (ψ k s₀)) (hψ s₀ hs₀S)
        simpa using hclose.add hφ_s₀_1
      have hψ_one_1 : Filter.Tendsto (fun k ↦ (ψ k 1 - 1).normRank) Filter.atTop (nhds 0) := by
        have hle_k : ∀ k : ℕ, (ψ k 1 - 1).normRank ≤ 1 - (ψ k s₀).normRank := fun k ↦ by
          have he_idem : IsIdempotentElem (ψ k 1) := by
            change ψ k 1 * ψ k 1 = ψ k 1; rw [← map_mul, one_mul]
          have h1e_idem : IsIdempotentElem (1 - ψ k 1) := by
            change (1 - ψ k 1) * (1 - ψ k 1) = 1 - ψ k 1
            rw [mul_sub, sub_mul, sub_mul, one_mul, one_mul, mul_one, he_idem.eq]
            abel
          have he_orth1 : ψ k 1 * (1 - ψ k 1) = 0 := by
            rw [mul_sub, mul_one, he_idem.eq, sub_self]
          have he_orth2 : (1 - ψ k 1) * ψ k 1 = 0 := by
            rw [sub_mul, one_mul, he_idem.eq, sub_self]
          have hsum := Matrix.normRank_add_eq_of_isIdempotentElem he_idem h1e_idem he_orth1 he_orth2
          rw [add_sub_cancel, Matrix.normRank_one (hn_pos k)] at hsum
          have hmul : (ψ k s₀).normRank ≤ (ψ k 1).normRank := by
            have heq : ψ k s₀ = ψ k 1 * ψ k s₀ := by rw [← map_mul, one_mul]
            conv_lhs => rw [heq]
            exact Matrix.normRank_mul_le_left _ _
          have hneg : (1 - ψ k 1).normRank = (ψ k 1 - 1).normRank := by
            rw [← Matrix.normRank_neg (1 - ψ k 1), neg_sub]
          linarith
        refine squeeze_zero (fun k ↦ Matrix.normRank_nonneg _) hle_k ?_
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hψ_s₀_1
      have h1_diff : Filter.Tendsto (fun k ↦ (φ k 1 - ψ k 1).normRank) Filter.atTop (nhds 0) := by
        have hbound : ∀ k, (φ k 1 - ψ k 1).normRank ≤
            (φ k 1 - 1).normRank + (ψ k 1 - 1).normRank := fun k ↦ by
          have hd : φ k 1 - ψ k 1 = (φ k 1 - 1) - (ψ k 1 - 1) := by abel
          rw [hd]; exact Matrix.normRank_sub_le _ _
        obtain ⟨hunital, _⟩ := (isUnitalAsymptoticHom_iff n φ).mp (hφ.isUnitalAsymptoticHom hS)
        exact squeeze_zero (fun k ↦ Matrix.normRank_nonneg _) hbound
          (by simpa using hunital.add hψ_one_1)
      exact ⟨n, ψ, isLinearSoficApprox_of_tendsto_normRank_sub hS hφ h1_diff hψ⟩
    · push Not at hS0
      have htop_bot : (⊤ : Subalgebra K A) = ⊥ := by
        rw [← hS, eq_bot_iff]
        refine Algebra.adjoin_le fun s hs ↦ ?_
        rw [hS0 s hs]
        exact Subalgebra.zero_mem ⊥
      have hsurj : Function.Surjective (algebraMap K A) := fun a ↦ by
        have ha : a ∈ (⊥ : Subalgebra K A) := by rw [← htop_bot]; trivial
        exact Algebra.mem_bot.mp ha
      let e : K ≃ₐ[K] A := AlgEquiv.ofBijective (Algebra.ofId K A)
        ⟨RingHom.injective (algebraMap K A), hsurj⟩
      let ψ₀ : A →ₐ[K] Matrix (Fin 1) (Fin 1) K :=
        (Algebra.ofId K (Matrix (Fin 1) (Fin 1) K)).comp e.symm.toAlgHom
      refine ⟨fun _ ↦ 1, fun _ ↦ ψ₀.toNonUnitalAlgHom, ?_⟩
      rw [isLinearSoficApprox_iff]
      intro d hd
      refine Filter.Eventually.of_forall fun _ ↦
        (isDApprox_iff K S d (nonUnitalAlgHomToLinearMap ψ₀.toNonUnitalAlgHom)).mpr
          ⟨hd, ⊤, ?_, ?_, ?_⟩
      · intro x _ y _ u _
        simp only [nonUnitalAlgHomToLinearMap_apply]
        change ψ₀ (x * y) *ᵥ u = (ψ₀ x * ψ₀ y) *ᵥ u
        rw [map_mul]
      · rw [finrank_top, Module.finrank_fin_fun]
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
        linarith [one_div_pos.mpr hd_pos]
      · intro a _ ha0
        have hc0 : e.symm a ≠ 0 := fun h0 ↦ ha0 (e.symm.injective (h0.trans (map_zero e.symm).symm))
        have hmat : ψ₀ a = Matrix.scalar (Fin 1) (e.symm a) := rfl
        have hrank1 : (Matrix.scalar (Fin 1) (e.symm a)).rank = 1 := by
          have hle := Matrix.rank_le_card_height (Matrix.scalar (Fin 1) (e.symm a))
          rw [Fintype.card_fin] at hle
          have hpos : 0 < (Matrix.scalar (Fin 1) (e.symm a)).rank := by
            by_contra hr0
            have hr0' : (Matrix.scalar (Fin 1) (e.symm a)).rank = 0 := Nat.eq_zero_of_not_pos hr0
            have hker_top : LinearMap.ker (Matrix.scalar (Fin 1) (e.symm a)).mulVecLin = ⊤ := by
              have hrn := (Matrix.scalar (Fin 1) (e.symm a)).mulVecLin.finrank_range_add_finrank_ker
              rw [Module.finrank_fin_fun] at hrn
              change (Matrix.scalar (Fin 1) (e.symm a)).rank + _ = 1 at hrn
              exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
            have hi : (fun _ : Fin 1 ↦ (1 : K)) ∈
                LinearMap.ker (Matrix.scalar (Fin 1) (e.symm a)).mulVecLin := by
              rw [hker_top]; trivial
            have hmul0 := congrFun (LinearMap.mem_ker.mp hi) 0
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.scalar_apply,
              Matrix.diagonal_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
              ↓reduceIte, mul_one, Finset.sum_singleton] at hmul0
            exact hc0 hmul0
          omega
        rw [nonUnitalAlgHomToLinearMap_apply]
        change 1 - 1 / (d : ℝ) ≤ (ψ₀ a).normRank
        rw [hmat, Matrix.normRank_def, hrank1, Nat.cast_one, div_self one_ne_zero]
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
        linarith [one_div_pos.mpr hd_pos]
  · rintro ⟨m, ψ, hψ⟩
    rw [isWeaklyStable_iff]
    intro ε hε
    obtain ⟨N₀, d_B, hd_B, hlarge⟩ := exists_gl_approx_conj_of_large_dim hS hA hε
    obtain ⟨J, hJ⟩ :=
      Filter.eventually_atTop.mp ((isLinearSoficApprox_iff K S _).mp hψ (2 * d_B) (by omega))
    let j := max (2 * d_B) J
    have hψj : IsDApprox K S (2 * d_B) (nonUnitalAlgHomToLinearMap (ψ j)) :=
      hJ j (le_max_right _ _)
    have hm_pos : 0 < m j := by
      by_contra hm0
      have hm_eq : m j = 0 := Nat.eq_zero_of_not_pos hm0
      obtain ⟨_, _, _, _, hrank⟩ := (isDApprox_iff K S (2 * d_B) _).mp hψj
      have hr1 := hrank 1 (one_mem_wordSubmodule K S (2 * d_B)) one_ne_zero
      rw [nonUnitalAlgHomToLinearMap_apply] at hr1
      rw [Matrix.normRank_def, show (m j : ℝ) = 0 by exact_mod_cast hm_eq, div_zero] at hr1
      have hd1 : (1 : ℝ) ≤ (d_B : ℝ) := by exact_mod_cast hd_B
      have : 1 / ((2 * d_B : ℕ) : ℝ) ≤ 1 / 2 := by
        push_cast
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    let N₁ := max N₀ (j * m j + 1)
    by_cases hFD : FiniteDimensional K A
    · obtain ⟨r₀, hr₀⟩ := exists_le_wordSubmodule_of_finite K hS (⊤ : Submodule K A)
      have hr₀_top : wordSubmodule K S r₀ = ⊤ := top_unique hr₀
      let d := max (max N₁ r₀ + 1) d_B
      refine ⟨d, by omega, fun {n} φ hφ ↦ ?_⟩
      by_cases hsmall : n < N₁
      · have hd_top : wordSubmodule K S d = ⊤ :=
          top_unique (hr₀_top ▸ wordSubmodule_mono K S (by omega))
        let Φ := algHomOfIsDApproxLocal (by omega : n < d) hd_top hφ
        refine ⟨Φ.toNonUnitalAlgHom, fun s _ ↦ ?_⟩
        change (φ s - Φ s).normRank < ε
        rw [algHomOfIsDApproxLocal_apply, sub_self, Matrix.normRank_zero]
        exact hε
      · push Not at hsmall
        have hn_gt : j * m j < n := by omega
        have hc_ge : 2 * d_B ≤ n / m j := by
          have hj_2d : 2 * d_B ≤ j := le_max_left _ _
          by_contra hlt
          have hle : n / m j + 1 ≤ j := by omega
          have hlt_mul : n < (n / m j + 1) * m j := by
            have hdm := Nat.div_add_mod n (m j)
            have hmod := Nat.mod_lt n hm_pos
            nlinarith
          have : (n / m j + 1) * m j ≤ j * m j := Nat.mul_le_mul_right _ hle
          omega
        let c := n / m j
        let r := n % m j
        have hmul_add : c * m j + r = n := by
          have hdm := Nat.div_add_mod n (m j)
          rw [mul_comm c (m j)]
          exact hdm
        let ρ₀ : A →ₙₐ[K] Matrix (Fin n) (Fin n) K :=
          amplifyPadNonUnitalAlgHom c r hmul_add (ψ j)
        have hρ₀ : IsDApprox K S d_B (nonUnitalAlgHomToLinearMap ρ₀) :=
          amplifyPad_isDApprox_of_isDApprox hd_B hm_pos hc_ge (Nat.mod_lt n hm_pos) hmul_add hψj
        have hφ_dB : IsDApprox K S d_B φ := hφ.mono hd_B (le_max_right _ _)
        obtain ⟨M, hM⟩ := hlarge (by omega : N₀ ≤ n) hφ_dB hρ₀
        let conjM : Matrix (Fin n) (Fin n) K →ₙₐ[K] Matrix (Fin n) (Fin n) K :=
          { toFun X := M.1 * X * M⁻¹.1
            map_zero' := by simp
            map_add' X Y := by simp [mul_add, add_mul]
            map_smul' c X := by simp
            map_mul' X Y := by
              have hinv : M⁻¹.1 * M.1 = 1 := by
                rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
              calc M.1 * (X * Y) * M⁻¹.1
                _ = M.1 * X * (M⁻¹.1 * M.1) * Y * M⁻¹.1 := by
                    rw [hinv, mul_one]; simp only [mul_assoc]
                _ = (M.1 * X * M⁻¹.1) * (M.1 * Y * M⁻¹.1) := by simp only [mul_assoc] }
        refine ⟨conjM.comp ρ₀, fun s hs ↦ ?_⟩
        have hMs := hM s hs
        rwa [nonUnitalAlgHomToLinearMap_apply] at hMs
    · have hunbdd : ¬ ∀ r : ℕ, Module.finrank K ↥(wordSubmodule K S r) ≤ N₁ := by
        intro hbound
        apply hFD
        suffices hstab : ∀ m_0 : ℕ,
            (∀ r : ℕ, Module.finrank K ↥(wordSubmodule K S r) ≤ m_0) →
              ∃ r₀ : ℕ, ∀ r : ℕ, wordSubmodule K S r ≤ wordSubmodule K S r₀ by
          obtain ⟨r₀, hr₀⟩ := hstab N₁ hbound
          have htop : wordSubmodule K S r₀ = ⊤ :=
            top_unique ((iSup_wordSubmodule_eq_top K hS) ▸ iSup_le hr₀)
          exact Module.Finite.equiv
            ((LinearEquiv.ofEq ⊤ (wordSubmodule K S r₀) htop.symm).symm.trans Submodule.topEquiv)
        intro m_0
        induction m_0 with
        | zero =>
          intro h0; refine ⟨0, fun r ↦ ?_⟩
          rw [Submodule.finrank_eq_zero.mp (Nat.le_zero.mp (h0 r))]; exact bot_le
        | succ m_0 ih =>
          intro hm_0
          by_cases hle_m : ∀ r : ℕ, Module.finrank K ↥(wordSubmodule K S r) ≤ m_0
          · exact ih hle_m
          · push Not at hle_m
            obtain ⟨r₁, hr₁⟩ := hle_m
            have hr₁_eq : Module.finrank K ↥(wordSubmodule K S r₁) = m_0 + 1 :=
              le_antisymm (hm_0 r₁) hr₁
            refine ⟨r₁, fun r ↦ ?_⟩
            have hsub1 := wordSubmodule_mono K S (le_max_left r₁ r)
            have heq_max := Submodule.eq_of_le_of_finrank_eq hsub1
              (le_antisymm (Submodule.finrank_mono hsub1) (hr₁_eq ▸ hm_0 (max r₁ r)))
            rw [heq_max]; exact wordSubmodule_mono K S (le_max_right r₁ r)
      push Not at hunbdd
      obtain ⟨r_N, hr_N⟩ := hunbdd
      let d := max (max (N₁ + 2) r_N) d_B
      refine ⟨d, by omega, fun {n} φ hφ ↦ ?_⟩
      have hn_gt : N₁ < n := by
        by_contra hle
        have hn_le := (pos_and_finrank_wordSubmodule_le_local hφ (by omega)).2
        have hr_le : Module.finrank K ↥(wordSubmodule K S r_N) ≤
            Module.finrank K ↥(wordSubmodule K S d) :=
          Submodule.finrank_mono (wordSubmodule_mono K S
            ((le_max_right (N₁ + 2) r_N).trans (le_max_left _ d_B)))
        omega
      have hc_ge : 2 * d_B ≤ n / m j := by
        have hj_2d : 2 * d_B ≤ j := le_max_left _ _
        have hn_gt_j : j * m j < n := by omega
        by_contra hlt
        have hle : n / m j + 1 ≤ j := by omega
        have hlt_mul : n < (n / m j + 1) * m j := by
          have hdm := Nat.div_add_mod n (m j)
          have hmod := Nat.mod_lt n hm_pos
          nlinarith
        have : (n / m j + 1) * m j ≤ j * m j := Nat.mul_le_mul_right _ hle
        omega
      let c := n / m j
      let r := n % m j
      have hmul_add : c * m j + r = n := by
        have hdm := Nat.div_add_mod n (m j)
        rw [mul_comm c (m j)]
        exact hdm
      let ρ₀ : A →ₙₐ[K] Matrix (Fin n) (Fin n) K :=
        amplifyPadNonUnitalAlgHom c r hmul_add (ψ j)
      have hρ₀ : IsDApprox K S d_B (nonUnitalAlgHomToLinearMap ρ₀) :=
        amplifyPad_isDApprox_of_isDApprox hd_B hm_pos hc_ge (Nat.mod_lt n hm_pos) hmul_add hψj
      have hφ_dB : IsDApprox K S d_B φ := hφ.mono hd_B (le_max_right _ _)
      obtain ⟨M, hM⟩ := hlarge (by omega : N₀ ≤ n) hφ_dB hρ₀
      let conjM : Matrix (Fin n) (Fin n) K →ₙₐ[K] Matrix (Fin n) (Fin n) K :=
        { toFun X := M.1 * X * M⁻¹.1
          map_zero' := by simp
          map_add' X Y := by simp [mul_add, add_mul]
          map_smul' c X := by simp
          map_mul' X Y := by
            have hinv : M⁻¹.1 * M.1 = 1 := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
            calc M.1 * (X * Y) * M⁻¹.1
              _ = M.1 * X * (M⁻¹.1 * M.1) * Y * M⁻¹.1 := by
                  rw [hinv, mul_one]; simp only [mul_assoc]
              _ = (M.1 * X * M⁻¹.1) * (M.1 * Y * M⁻¹.1) := by simp only [mul_assoc] }
      refine ⟨conjM.comp ρ₀, fun s hs ↦ ?_⟩
      have hMs := hM s hs
      rwa [nonUnitalAlgHomToLinearMap_apply] at hMs

/-- Generating-set independence of weak stability: for a finitely generated amenable domain `A`,
`IsWeaklyStable K S₁ ↔ IsWeaklyStable K S₂` whenever `S₁` and `S₂` both generate `A`. -/
theorem isWeaklyStable_iff_of_adjoin_eq_top {K A : Type*} [Field K] [Ring A] [IsDomain A]
    [Algebra K A] {S₁ S₂ : Finset A} (hS₁ : Algebra.adjoin K (S₁ : Set A) = ⊤)
    (hS₂ : Algebra.adjoin K (S₂ : Set A) = ⊤) (hA : IsAmenableAlgebra K A) :
    IsWeaklyStable K S₁ ↔ IsWeaklyStable K S₂ := by
  rw [isWeaklyStable_iff_exists_nonUnitalAlgHom_isLinearSoficApprox hS₁ hA,
    isWeaklyStable_iff_exists_nonUnitalAlgHom_isLinearSoficApprox hS₂ hA]
  constructor <;> rintro ⟨m, ψ, hψ⟩
  · exact ⟨m, ψ, (isLinearSoficApprox_iff_of_adjoin_eq_top hS₁ hS₂ _).mp hψ⟩
  · exact ⟨m, ψ, (isLinearSoficApprox_iff_of_adjoin_eq_top hS₁ hS₂ _).mpr hψ⟩

/-- **RFD from weak stability (TeX lines 825–829)**: every weakly stable finitely generated
amenable `K`-algebra without zero divisors is residually finite dimensional over `K`
(`Algebra.IsResiduallyFiniteDim K A`). -/
theorem isResiduallyFiniteDim_of_isWeaklyStable {K A : Type*} [Field K] [Ring A] [IsDomain A]
    [Algebra K A] {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤)
    (hA : IsAmenableAlgebra K A) (hWS : IsWeaklyStable K S) :
    Algebra.IsResiduallyFiniteDim K A := by
  rw [isWeaklyStable_iff_exists_nonUnitalAlgHom_isLinearSoficApprox hS hA] at hWS
  obtain ⟨m, ψ, hψ⟩ := hWS
  refine ⟨le_bot_iff.mp fun a ha ↦ (Submodule.mem_bot _).mpr ?_⟩
  by_contra ha0
  obtain ⟨r, hr⟩ := exists_mem_wordSubmodule K hS a
  let d := max r 2
  obtain ⟨k, hk⟩ :=
    Filter.eventually_atTop.mp ((isLinearSoficApprox_iff K S _).mp hψ d (by omega))
  obtain ⟨_, _, _, _, hrank⟩ := (isDApprox_iff K S d _).mp (hk k le_rfl)
  have hrk := hrank a (wordSubmodule_mono K S (le_max_left r 2) hr) ha0
  rw [nonUnitalAlgHomToLinearMap_apply] at hrk
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_max_right r 2
  have hpos : 0 < (ψ k a).normRank := by
    have : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd_ge2
    linarith
  have hψ_ne : ψ k a ≠ 0 := fun h0 ↦ by
    rw [h0, Matrix.normRank_zero] at hpos
    exact lt_irrefl 0 hpos
  let e := ψ k 1
  let W := LinearMap.range e.mulVecLin
  have he_idem : e * e = e := by rw [← map_mul (ψ k) 1 1, one_mul]
  have hmul_e : ∀ x : A, e * ψ k x = ψ k x ∧ ψ k x * e = ψ k x := fun x ↦
    ⟨by rw [← map_mul (ψ k) 1 x, one_mul], by rw [← map_mul (ψ k) x 1, mul_one]⟩
  let act (x : A) : W →ₗ[K] W :=
    { toFun w := ⟨ψ k x *ᵥ w.1, by
        rw [← (hmul_e x).1, ← Matrix.mulVec_mulVec]
        exact ⟨ψ k x *ᵥ w.1, rfl⟩⟩
      map_add' u v := Subtype.ext (Matrix.mulVec_add _ u.1 v.1)
      map_smul' c u := Subtype.ext (Matrix.mulVec_smul _ c u.1) }
  let Φ_lin : A →ₐ[K] (W →ₗ[K] W) :=
    { toFun := act
      map_one' := LinearMap.ext fun w ↦ Subtype.ext <| by
        obtain ⟨v, hv⟩ := w.2
        have hwv : (w : Fin (m k) → K) = e *ᵥ v := hv.symm
        change ψ k 1 *ᵥ (w : Fin (m k) → K) = (w : Fin (m k) → K)
        rw [hwv]
        change e *ᵥ (e *ᵥ v) = e *ᵥ v
        rw [Matrix.mulVec_mulVec, he_idem]
      map_mul' x y := LinearMap.ext fun w ↦ Subtype.ext <| by
        change ψ k (x * y) *ᵥ w.1 = ψ k x *ᵥ (ψ k y *ᵥ w.1)
        rw [map_mul, Matrix.mulVec_mulVec]
      map_zero' := LinearMap.ext fun w ↦ Subtype.ext <| by
        change ψ k 0 *ᵥ w.1 = 0
        rw [map_zero, Matrix.zero_mulVec]
      map_add' x y := LinearMap.ext fun w ↦ Subtype.ext <| by
        change ψ k (x + y) *ᵥ w.1 = ψ k x *ᵥ w.1 + ψ k y *ᵥ w.1
        rw [map_add, Matrix.add_mulVec]
      commutes' c := LinearMap.ext fun w ↦ Subtype.ext <| by
        change ψ k (algebraMap K A c) *ᵥ w.1 = c • w.1
        rw [Algebra.algebraMap_eq_smul_one, map_smul, Matrix.smul_mulVec]
        obtain ⟨v, hv⟩ := w.2
        have hwv : (w : Fin (m k) → K) = e *ᵥ v := hv.symm
        rw [hwv]
        change c • (e *ᵥ (e *ᵥ v)) = c • (e *ᵥ v)
        rw [Matrix.mulVec_mulVec, he_idem] }
  have _ : FiniteDimensional K W := inferInstance
  have _ : FiniteDimensional K (W →ₗ[K] W) := inferInstance
  have ha_ker : a ∈ RingHom.ker Φ_lin :=
    Algebra.mem_cofiniteResidualIdeal.mp ha (RingHom.ker Φ_lin) inferInstance
      (FiniteDimensional.of_injective (Ideal.kerLiftAlg Φ_lin).toLinearMap
        (Ideal.kerLiftAlg_injective Φ_lin))
  have hact0 : Φ_lin a = 0 := RingHom.mem_ker.mp ha_ker
  apply hψ_ne
  ext i j
  let v : Fin (m k) → K := Pi.single j 1
  have hv := congrArg (fun f : W →ₗ[K] W ↦ (f ⟨e *ᵥ v, ⟨v, rfl⟩⟩).1) hact0
  change ψ k a *ᵥ (e *ᵥ v) = 0 at hv
  rw [Matrix.mulVec_mulVec, (hmul_e a).2] at hv
  simpa [v] using congrFun hv i

private lemma group_fg_of_adjoin_monoidAlgebra_eq_top {K Γ : Type*} [Field K] [Group Γ]
    {S : Finset (MonoidAlgebra K Γ)}
    (hS : Algebra.adjoin K (S : Set (MonoidAlgebra K Γ)) = ⊤) :
    Group.FG Γ := by
  classical
  let S₀ : Finset Γ := S.biUnion fun s ↦ s.coeff.support
  let H : Subgroup Γ := Subgroup.closure (S₀ : Set Γ)
  let M_H : Subalgebra K (MonoidAlgebra K Γ) :=
    { carrier := {f : MonoidAlgebra K Γ | ∀ g ∈ f.coeff.support, g ∈ H}
      one_mem' := fun g hg ↦ by
        have hg1 : g = 1 := by
          by_contra hne
          rw [Finsupp.mem_support_iff, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
            Finsupp.single_apply] at hg
          simp [Ne.symm hne] at hg
        subst hg1; exact H.one_mem
      mul_mem' := fun {f₁ f₂} hf₁ hf₂ g hg ↦ by
        rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_mul, Finsupp.sum] at hg
        obtain ⟨p₁, hp₁, hp₁0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
        rw [Finsupp.sum] at hp₁0
        obtain ⟨p₂, hp₂, hp₂0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp₁0
        have hp_eq : p₁ * p₂ = g := by
          by_contra hne
          exact hp₂0 (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
        rw [← hp_eq]
        exact H.mul_mem (hf₁ p₁ hp₁) (hf₂ p₂ hp₂)
      zero_mem' := fun g hg ↦ by simp at hg
      add_mem' := fun {f₁ f₂} hf₁ hf₂ g hg ↦ by
        rw [MonoidAlgebra.coeff_add] at hg
        rcases Finset.mem_union.mp (Finsupp.support_add hg) with h | h
        · exact hf₁ g h
        · exact hf₂ g h
      algebraMap_mem' := fun c g hg ↦ by
        have hg1 : g = 1 := by
          by_contra hne
          rw [Algebra.algebraMap_eq_smul_one, Finsupp.mem_support_iff,
            MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
            Finsupp.single_apply] at hg
          simp [Ne.symm hne] at hg
        subst hg1; exact H.one_mem }
  have hle : Algebra.adjoin K (S : Set (MonoidAlgebra K Γ)) ≤ M_H := by
    refine Algebra.adjoin_le fun s hs g hg ↦ Subgroup.subset_closure ?_
    exact Finset.mem_biUnion.mpr ⟨s, hs, hg⟩
  rw [hS, top_le_iff] at hle
  have hH_top : H = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have hof : MonoidAlgebra.of K Γ g ∈ M_H := by rw [hle]; trivial
    exact hof g (by simp [MonoidAlgebra.of_apply])
  exact Group.fg_iff.mpr ⟨S₀, hH_top, Finset.finite_toSet S₀⟩

private lemma exists_soficApproxSeq_monoidHom_of_residuallyFinite
    {Γ : Type*} [Group Γ] [Countable Γ] [Group.ResiduallyFinite Γ] :
    ∃ (n : ℕ → ℕ) (σ : ∀ k, Γ →* Equiv.Perm (Fin (n k))),
      IsSoficApproxSeq (fun k ↦ ⇑(σ k)) := by
  classical
  have : Nonempty Γ := ⟨1⟩
  obtain ⟨e, he⟩ := exists_surjective_nat Γ
  let F : ℕ → Finset Γ := fun k ↦ (Finset.range (k + 1)).image e
  have hF_mono : Monotone F := fun i j hij ↦
    Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hij 1))
  let idx (k : ℕ) := {g : F k // g.1 ≠ 1}
  have hN_ex : ∀ (k : ℕ) (g : idx k),
      ∃ N : FiniteIndexNormalSubgroup Γ, g.1.1 ∉ N :=
    fun k g ↦ Group.residuallyFinite_iff_exists_finiteIndexNormalSubgroup.mp inferInstance g.1.1 g.2
  let N (k : ℕ) (g : idx k) : FiniteIndexNormalSubgroup Γ := (hN_ex k g).choose
  have hN_notMem (k : ℕ) (g : idx k) : g.1.1 ∉ N k g := (hN_ex k g).choose_spec
  let Q (k : ℕ) := ∀ g : idx k, Γ ⧸ (N k g).toSubgroup
  have (k : ℕ) (g : idx k) : Finite (Γ ⧸ (N k g).toSubgroup) :=
    Subgroup.finite_quotient_of_finiteIndex
  have (k : ℕ) : Finite (Q k) := inferInstance
  let (k : ℕ) : Fintype (Q k) := Fintype.ofFinite (Q k)
  let n (k : ℕ) : ℕ := Fintype.card (Q k)
  have hn_pos (k : ℕ) : 0 < n k := by
    have : Nonempty (Q k) := ⟨1⟩
    exact Fintype.card_pos
  let π (k : ℕ) : Γ →* Q k := MonoidHom.pi fun g ↦ QuotientGroup.mk' (N k g).toSubgroup
  let σ (k : ℕ) : Γ →* Equiv.Perm (Fin (n k)) :=
    let eQ := Fintype.equivFin (Q k)
    { toFun g := eQ.permCongr (Equiv.mulLeft (π k g))
      map_one' := by
        ext i; simp [map_one]
      map_mul' g h := by
        ext i; simp [map_mul] }
  refine ⟨n, σ, IsSoficApproxSeq.of_monoidHom hn_pos σ fun g hg ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := he g
  have hgF : ∀ k ≥ k₀, g ∈ F k := fun k hk ↦
    hF_mono hk (Finset.mem_image.mpr ⟨k₀, Finset.mem_range.mpr (Nat.lt_succ_self k₀), hk₀⟩)
  refine tendsto_nhds_of_eventually_eq (Filter.eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩)
  have hno_fix : ∀ i : Fin (n k), σ k g i ≠ i := by
    intro i hi
    let eQ := Fintype.equivFin (Q k)
    let q := eQ.symm i
    have hmul_eq : π k g * q = q := by
      have hi' := congrArg eQ.symm hi
      simpa [σ, eQ, q, Equiv.permCongr_apply] using hi'
    have hπ1 : π k g = 1 := mul_right_cancel (b := q) (by simpa using hmul_eq)
    let g_idx : idx k := ⟨⟨g, hgF k hk⟩, hg⟩
    have hq1 := congrFun hπ1 g_idx
    change QuotientGroup.mk g = (1 : Γ ⧸ (N k g_idx).toSubgroup) at hq1
    rw [QuotientGroup.eq_one_iff] at hq1
    exact hN_notMem k g_idx hq1
  rw [Equiv.Perm.permTrace_fin_eq_card_fixed_div (hn_pos k)]
  have hempty : (Finset.univ.filter fun i : Fin (n k) ↦ σ k g i = i) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i _ ↦ hno_fix i
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- **Weak Stability Theorem, Part (2) (`\label{thm:weak stability}` `(2)`, TeX lines 847–874)**:
for any field `K` and any discrete amenable group `Γ` whose group algebra `MonoidAlgebra K Γ`
is a finitely generated domain (`Algebra.adjoin K S = ⊤`), `MonoidAlgebra K Γ` is weakly stable
if and only if `Γ` is residually finite. -/
theorem isWeaklyStable_monoidAlgebra_iff_residuallyFinite
    (K : Type*) [Field K] {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    [TauCeti.Amenable Γ] [IsDomain (MonoidAlgebra K Γ)]
    {S : Finset (MonoidAlgebra K Γ)} (hS : Algebra.adjoin K (S : Set (MonoidAlgebra K Γ)) = ⊤) :
    IsWeaklyStable K S ↔ Group.ResiduallyFinite Γ := by
  have hfg : Group.FG Γ := group_fg_of_adjoin_monoidAlgebra_eq_top hS
  have hAmen : IsAmenableAlgebra K (MonoidAlgebra K Γ) :=
    let _ := hfg
    isAmenableAlgebra_monoidAlgebra K Γ
  rw [isWeaklyStable_iff_exists_nonUnitalAlgHom_isLinearSoficApprox hS hAmen]
  constructor
  · rintro ⟨m, ψ, hψ⟩
    refine Group.residuallyFinite_of_forall_exists_finite_monoidHom fun g hg ↦ ?_
    have hof_ne : MonoidAlgebra.of K Γ g - 1 ≠ 0 := by
      intro h0
      have heq := sub_eq_zero.mp h0
      have hcoeff := congrArg (fun f : MonoidAlgebra K Γ ↦ f.coeff g) heq
      simp [MonoidAlgebra.of_apply, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, hg] at hcoeff
    obtain ⟨r, hr⟩ := exists_mem_wordSubmodule K hS (MonoidAlgebra.of K Γ g - 1)
    let d := max r 2
    obtain ⟨k, hk⟩ :=
      Filter.eventually_atTop.mp ((isLinearSoficApprox_iff K S _).mp hψ d (by omega))
    obtain ⟨_, _, _, _, hrank⟩ := (isDApprox_iff K S d _).mp (hk k le_rfl)
    have hrk := hrank (MonoidAlgebra.of K Γ g - 1)
      (wordSubmodule_mono K S (le_max_left r 2) hr) hof_ne
    rw [nonUnitalAlgHomToLinearMap_apply] at hrk
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_max_right r 2
    have hpos : 0 < (ψ k (MonoidAlgebra.of K Γ g - 1)).normRank := by
      have : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd_ge2
      linarith
    have hψ_ne : ψ k (MonoidAlgebra.of K Γ g) ≠ ψ k 1 := by
      intro heq
      have h0 : ψ k (MonoidAlgebra.of K Γ g - 1) = 0 := by rw [map_sub, heq, sub_self]
      rw [h0, Matrix.normRank_zero] at hpos
      exact lt_irrefl 0 hpos
    let ρ := nonUnitalGroupRepToLinearGL (ψ k)
    have hρg : ρ g ≠ 1 := mt (nonUnitalGroupRepToLinearGL_eq_one_iff (ψ k) g).mp hψ_ne
    have hρ_fg : ρ.range.FG :=
      let _ := hfg
      (Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective ρ.rangeRestrict_surjective)
    have hRF_range : Group.ResiduallyFinite ρ.range :=
      let _ := hρ_fg
      LinearMap.GeneralLinearGroup.residuallyFinite_of_fg_subgroup ρ.range
    have hrg : ρ.rangeRestrict g ≠ 1 := fun h1 ↦ hρg (congrArg Subtype.val h1)
    obtain ⟨Q, hGr, hFin, φ, hφ⟩ :=
      Group.residuallyFinite_iff_forall_ne_one.mp hRF_range _ hrg
    exact ⟨Q, hGr, hFin, φ.comp ρ.rangeRestrict, hφ⟩
  · intro hRF
    have : Countable Γ := let _ := hfg; Group.FG.countable Γ
    obtain ⟨n, σ, hσ⟩ := exists_soficApproxSeq_monoidHom_of_residuallyFinite (Γ := Γ)
    refine ⟨n, fun k ↦ (permAlgExtension K (σ k)).toNonUnitalAlgHom, ?_⟩
    have hlin :
        (fun k ↦ nonUnitalAlgHomToLinearMap (permAlgExtension K (σ k)).toNonUnitalAlgHom) =
        (fun k ↦ (permAlgExtension K (σ k)).toLinearMap) := by
      funext k
      refine LinearMap.ext fun a ↦ ?_
      rw [nonUnitalAlgHomToLinearMap_apply]
      rfl
    rw [hlin]
    exact isLinearSoficApprox_permAlgExtension K S σ hσ

/-- **Introductory Theorem (`\label{thm:weak stability}`, TeX lines 150–154)**:
if `Γ` is a finitely generated discrete amenable group and `K` is a field such that
`MonoidAlgebra K Γ` has no zero divisors (which automatically entails `Γ` is torsion-free), then
`MonoidAlgebra K Γ` is weakly stable if and only if `Γ` is residually finite. -/
theorem isWeaklyStable_monoidAlgebra_iff_residuallyFinite_of_fg
    (K : Type*) [Field K] {Γ : Type*} [Group Γ] [Group.FG Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] [TauCeti.Amenable Γ]
    [IsDomain (MonoidAlgebra K Γ)] :
    ∃ (S : Finset (MonoidAlgebra K Γ)), Algebra.adjoin K (S : Set (MonoidAlgebra K Γ)) = ⊤ ∧
      (1 : MonoidAlgebra K Γ) ∈ S ∧
      (IsWeaklyStable K S ↔ Group.ResiduallyFinite Γ) := by
  classical
  obtain ⟨G₀, hG₀_gen, hG₀_fin⟩ := Group.fg_iff.mp ‹Group.FG Γ›
  let G₀_fin : Finset Γ := hG₀_fin.toFinset
  let S : Finset (MonoidAlgebra K Γ) :=
    insert 1 ((G₀_fin ∪ G₀_fin.image (·⁻¹)).image (MonoidAlgebra.of K Γ))
  have h1S : (1 : MonoidAlgebra K Γ) ∈ S := Finset.mem_insert_self 1 _
  have hS : Algebra.adjoin K (S : Set (MonoidAlgebra K Γ)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let A₀ := Algebra.adjoin K (S : Set (MonoidAlgebra K Γ))
    have hof : ∀ g : Γ, MonoidAlgebra.of K Γ g ∈ A₀ := by
      let H : Subgroup Γ :=
        { carrier := {g : Γ | MonoidAlgebra.of K Γ g ∈ A₀ ∧ MonoidAlgebra.of K Γ g⁻¹ ∈ A₀}
          one_mem' := ⟨by rw [map_one]; exact A₀.one_mem,
            by rw [inv_one, map_one]; exact A₀.one_mem⟩
          mul_mem' := fun {a b} ha hb ↦ ⟨by rw [map_mul]; exact A₀.mul_mem ha.1 hb.1,
            by rw [_root_.mul_inv_rev, map_mul]; exact A₀.mul_mem hb.2 ha.2⟩
          inv_mem' := fun {a} ha ↦ ⟨ha.2, by simpa using ha.1⟩ }
      have hle : Subgroup.closure (G₀ : Set Γ) ≤ H := by
        rw [Subgroup.closure_le]
        intro g hg
        have hg_fin : g ∈ G₀_fin := hG₀_fin.mem_toFinset.mpr hg
        refine ⟨Algebra.subset_adjoin ?_, Algebra.subset_adjoin ?_⟩
        · exact Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨g, Finset.mem_union_left _ hg_fin, rfl⟩)
        · exact Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨g⁻¹, Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨g, hg_fin, rfl⟩), rfl⟩)
      rw [hG₀_gen] at hle
      exact fun g ↦ (hle (Subgroup.mem_top g)).1
    rw [← MonoidAlgebra.sum_coeff_single x, Finsupp.sum]
    refine A₀.sum_mem fun g _ ↦ ?_
    have hs : MonoidAlgebra.single g (x.coeff g) = x.coeff g • MonoidAlgebra.of K Γ g := by
      simp [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single]
    rw [hs]
    exact A₀.smul_mem (hof g) (x.coeff g)
  exact ⟨S, hS, h1S, isWeaklyStable_monoidAlgebra_iff_residuallyFinite K hS⟩

end MainWeakStability

end Papers.arxiv_2602_05039
