module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoni López-Martínez, Quentin Menet,
   "Expansive operators on Fréchet spaces without continuous norm", arXiv:2610.19954,
   https://arxiv.org/abs/2610.19954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19954.OmegaNonExistence

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Cofinite Orbit Intersections, Bilateral Shift Example, and Non-Existence of Expansive Operators

This module formalizes the remainder of Section 2 (Theorem 2.6 through Theorem 2.8) of Antoni
López-Martínez and Quentin Menet, *Expansive operators on Fréchet spaces without continuous norm*
(`arXiv:2610.19954`):

- **Theorem 2.6 (`\label{The:intersect-|n|>=L}`)**: `exists_iInf_comap_zpow_ge_ne_bot`, proving that
  for every invertible operator `T : ω ≃L[𝕜] ω` and every closed finite-codimensional subspace
  `E ≤ ω`, there exists `L : ℕ` with `⋂_{|n| ≥ L} T^{-n}(E) ≠ {0}`.
- **Remark 2.7**: `bilateralShiftEquiv`, `bilateralShiftEquiv_zpow_mem_omegaKer_zero`,
  `finiteDimensional_bilateralShiftEquiv_iInf_ge`, and `bilateralShiftEquiv_iInf_eq_bot`,
  exhibiting an explicit invertible bilateral-shift operator on `ω` for which every
  `⋂_{|n| ≥ L} T^{-n}(ker e_0^*)` is finite-dimensional and `⋂_{n ∈ ℤ} T^{-n}(ker e_0^*) = {0}`.
- **Theorem 2.8**: `not_isTwoSidedExpansive_pi_nat`, showing that no continuous linear
  automorphism `T : ω ≃L[𝕜] ω` is metrically expansive with respect to **any** pseudometric
  inducing the canonical topology of `ω`.

## Source correspondence

Corresponds to Section 2 (`\label{The:intersect-|n|>=L}`, Remark 2.7, and Theorem 2.8) of
`2026_10_14_arXiv_Expansivity_on_omega.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2610_19954

open Filter Topology
open scoped NNReal ENat

section Theorem26Helpers

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private lemma cle_zpow_natCast_apply (T : (ℕ → 𝕜) ≃L[𝕜] (ℕ → 𝕜)) (k : ℕ) (x : ℕ → 𝕜) :
    (T ^ (k : ℤ)) x = (((T : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) ^ k) x) := by
  rw [zpow_natCast, Dynamics.cle_pow_apply_eq_clm_pow_apply]

private lemma cle_zpow_neg_natCast_apply (T : (ℕ → 𝕜) ≃L[𝕜] (ℕ → 𝕜)) (k : ℕ) (x : ℕ → 𝕜) :
    (T ^ (-(k : ℤ))) x = (((T.symm : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) ^ k) x) := by
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  change ((T⁻¹ ^ k : (ℕ → 𝕜) ≃L[𝕜] (ℕ → 𝕜)) x) = _
  have hinv : T⁻¹ = T.symm := rfl
  rw [hinv, Dynamics.cle_pow_apply_eq_clm_pow_apply]

private lemma cle_zpow_symm_natCast (T : (ℕ → 𝕜) ≃L[𝕜] (ℕ → 𝕜)) (k : ℕ) (x : ℕ → 𝕜) :
    ((T.symm : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) ^ k) x = (T ^ (-(k : ℤ))) x :=
  (cle_zpow_neg_natCast_apply T k x).symm

end Theorem26Helpers

section Theorem26And28

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private lemma zpow_add_apply_cle (T : (ℕ → 𝕜) ≃L[𝕜] (ℕ → 𝕜)) (a b : ℤ) (x : ℕ → 𝕜) :
    (T ^ (a + b)) x = (T ^ a) ((T ^ b) x) := by
  rw [zpow_add]; rfl

private lemma clm_pow_comp_Tinv_pow (T : (ℕ → 𝕜) ≃L[𝕜] (ℕ → 𝕜)) (m n : ℕ) (x : ℕ → 𝕜) :
    ((T : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) ^ m) (((T.symm : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) ^ n) x) =
      (T ^ ((m : ℤ) + -(n : ℤ))) x := by
  rw [← Dynamics.cle_pow_apply_eq_clm_pow_apply, ← zpow_natCast,
    cle_zpow_symm_natCast, ← zpow_add_apply_cle]

private def blockSup {𝕜 E : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (F : ℕ → Submodule 𝕜 E) (N : ℕ) : ℕ → Submodule 𝕜 E
  | 0 => ⊥
  | L + 1 => blockSup F N L ⊔ F (N + L)

private def iterInvPreimage
    (Tinv : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) (E : Submodule 𝕜 (ℕ → 𝕜)) : ℕ → Submodule 𝕜 (ℕ → 𝕜)
  | 0 => ⊤
  | n + 1 => iterInvPreimage Tinv E n ⊓
      E.comap ((Tinv ^ (n + 1) : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))

private lemma mem_iterInvPreimage_iff {Tinv : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)}
    {E : Submodule 𝕜 (ℕ → 𝕜)} {n : ℕ} {z : ℕ → 𝕜} :
    z ∈ iterInvPreimage Tinv E n ↔ ∀ j < n, (Tinv ^ (j + 1)) z ∈ E := by
  induction n with
  | zero => simp [iterInvPreimage]
  | succ n ih =>
    rw [iterInvPreimage, Submodule.mem_inf, Submodule.mem_comap,
      ContinuousLinearMap.coe_coe, ih]
    refine ⟨fun ⟨h1, h2⟩ j hj ↦ ?_,
      fun h ↦ ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h n (Nat.lt_succ_self n)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact h1 j hlt
    · exact h2

private lemma finiteDimensional_quotient_iterInvPreimage {Tinv : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)}
    {E : Submodule 𝕜 (ℕ → 𝕜)} (hE_cofin : FiniteDimensional 𝕜 ((ℕ → 𝕜) ⧸ E)) (n : ℕ) :
    FiniteDimensional 𝕜 ((ℕ → 𝕜) ⧸ iterInvPreimage Tinv E n) := by
  induction n with
  | zero =>
    change FiniteDimensional 𝕜 ((ℕ → 𝕜) ⧸ (⊤ : Submodule 𝕜 (ℕ → 𝕜)))
    infer_instance
  | succ n ih =>
    rw [iterInvPreimage]
    exact finiteDimensional_quotient_inf ih (finiteDimensional_quotient_comap hE_cofin _)

private lemma blockSup_disjoint_and_finrank (F : ℕ → Submodule 𝕜 (ℕ → 𝕜))
    (Eseq : ℕ → Submodule 𝕜 (ℕ → 𝕜)) (hE_anti : Antitone Eseq)
    (hF_fin : ∀ n : ℕ, FiniteDimensional 𝕜 (F n))
    (hF_le : ∀ n : ℕ, F n ≤ Eseq n)
    (hF_disj : ∀ n : ℕ, Disjoint (F n) (Eseq (n + 1)))
    (hF_pos : ∀ n : ℕ, 0 < Module.finrank 𝕜 (F n)) (N L : ℕ) :
    blockSup F N L ≤ Eseq N ∧
      Disjoint (blockSup F N L) (Eseq (N + L)) ∧
      FiniteDimensional 𝕜 (blockSup F N L) ∧
      L ≤ Module.finrank 𝕜 (blockSup F N L) := by
  induction L with
  | zero =>
    refine ⟨bot_le, disjoint_bot_left, ?_, Nat.zero_le _⟩
    exact inferInstanceAs (FiniteDimensional 𝕜 (⊥ : Submodule 𝕜 (ℕ → 𝕜)))
  | succ L ih =>
    rcases ih with ⟨hle, hdisj, hfin, hfr⟩
    have hFL_le : F (N + L) ≤ Eseq N :=
      (hF_le (N + L)).trans (hE_anti (Nat.le_add_right N L))
    have hdisj_next : Disjoint (blockSup F N L ⊔ F (N + L)) (Eseq (N + (L + 1))) := by
      rw [Submodule.disjoint_def]
      intro z hz_sup hz_E
      rw [Submodule.mem_sup] at hz_sup
      obtain ⟨a, ha, b, hb, rfl⟩ := hz_sup
      have ha_ENL : a ∈ Eseq (N + L) := by
        have hsum : a + b ∈ Eseq (N + L) := hE_anti (by omega) hz_E
        have hb_ENL : b ∈ Eseq (N + L) := hF_le (N + L) hb
        simpa only [add_sub_cancel_right] using (Eseq (N + L)).sub_mem hsum hb_ENL
      have ha0 : a = 0 := Submodule.disjoint_def.mp hdisj a ha ha_ENL
      rw [ha0, zero_add] at hz_E ⊢
      have hz_E' : b ∈ Eseq (N + L + 1) := by rwa [show N + L + 1 = N + (L + 1) by omega]
      exact Submodule.disjoint_def.mp (hF_disj (N + L)) b hb hz_E'
    have hdisj_step : Disjoint (blockSup F N L) (F (N + L)) :=
      hdisj.mono_right (hF_le (N + L))
    have hfin_FL : FiniteDimensional 𝕜 (F (N + L)) := hF_fin (N + L)
    have hfin_next : FiniteDimensional 𝕜 ↥(blockSup F N L ⊔ F (N + L)) :=
      Submodule.finiteDimensional_sup (blockSup F N L) (F (N + L))
    have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq (blockSup F N L) (F (N + L))
    have hinf_bot : blockSup F N L ⊓ F (N + L) = ⊥ := disjoint_iff.mp hdisj_step
    rw [hinf_bot, finrank_bot, add_zero] at hdim_sum
    have hpos_FL : 1 ≤ Module.finrank 𝕜 (F (N + L)) := hF_pos (N + L)
    change blockSup F N L ⊔ F (N + L) ≤ Eseq N ∧
      Disjoint (blockSup F N L ⊔ F (N + L)) (Eseq (N + (L + 1))) ∧
      FiniteDimensional 𝕜 ↥(blockSup F N L ⊔ F (N + L)) ∧
      L + 1 ≤ Module.finrank 𝕜 ↥(blockSup F N L ⊔ F (N + L))
    exact ⟨sup_le hle hFL_le, hdisj_next, hfin_next, by omega⟩

/-- **Theorem 2.6 (`\label{The:intersect-|n|>=L}`)**: for every continuous linear automorphism
`T : ω ≃L[𝕜] ω` and every closed finite-codimensional subspace `E ≤ ω`, there exists `L : ℕ`
such that `⋂_{|n| ≥ L} T^{-n}(E) ≠ {0}`. -/
theorem exists_iInf_comap_zpow_ge_ne_bot (T : (ℕ → 𝕜) ≃L[𝕜] (ℕ → 𝕜))
    {E : Submodule 𝕜 (ℕ → 𝕜)} (hE_closed : IsClosed (E : Set (ℕ → 𝕜)))
    (hE_cofin : FiniteDimensional 𝕜 ((ℕ → 𝕜) ⧸ E)) :
    ∃ L : ℕ, (⨅ (n : ℤ) (_ : L ≤ n.natAbs),
      E.comap (((T ^ n : (ℕ → 𝕜) ≃L[𝕜] (ℕ → 𝕜)) :
        (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))) ≠ ⊥ := by
  classical
  let T_clm : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜) := (T : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜))
  let Tinv_clm : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜) := (T.symm : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜))
  let M : Submodule 𝕜 (ℕ → 𝕜) :=
    ⨅ n : ℕ, E.comap ((T_clm ^ n : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))
  have hM_closed : IsClosed (M : Set (ℕ → 𝕜)) := by
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun n ↦ hE_closed.preimage (T_clm ^ n).continuous
  have hM_pow_T : ∀ x ∈ M, ∀ k : ℕ, (T_clm ^ k) x ∈ M := by
    intro x hx k
    rw [Submodule.mem_iInf] at hx ⊢
    intro j
    rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe]
    have hpow : (T_clm ^ j) ((T_clm ^ k) x) = (T_clm ^ (j + k)) x := by rw [pow_add]; rfl
    rw [hpow]
    exact hx (j + k)
  have hM_T : ∀ x ∈ M, T_clm x ∈ M := fun x hx ↦ by
    simpa only [pow_one] using hM_pow_T x hx 1
  have hM_Tinv_eq :
      (⨅ k : ℕ, M.comap ((Tinv_clm ^ k : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))) =
        ⨅ (n : ℤ), E.comap (((T ^ n : (ℕ → 𝕜) ≃L[𝕜] (ℕ → 𝕜)) :
          (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜)) := by
    ext x
    rw [Submodule.mem_iInf, Submodule.mem_iInf]
    constructor
    · intro hx n
      have hx' : ∀ k j : ℕ, (T_clm ^ j) ((Tinv_clm ^ k) x) ∈ E := fun k j ↦ by
        have h1 := hx k
        rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, Submodule.mem_iInf] at h1
        exact h1 j
      rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe]
      by_cases hn : 0 ≤ n
      · lift n to ℕ using hn
        have h1 := hx' 0 n
        rw [pow_zero, one_apply_eq_self] at h1
        rwa [← cle_zpow_natCast_apply] at h1
      · have hk_nonneg : 0 ≤ -n := by omega
        lift (-n) to ℕ using hk_nonneg with k hk
        have hn_eq : n = -(k : ℤ) := by omega
        rw [hn_eq]
        have h1 := hx' k 0
        rw [pow_zero, one_apply_eq_self] at h1
        change (T ^ (-(k : ℤ))) x ∈ E
        rwa [← cle_zpow_symm_natCast T k x]
    · intro hx k
      rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, Submodule.mem_iInf]
      intro l
      rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, clm_pow_comp_Tinv_pow]
      have hxn := hx ((l : ℤ) + -(k : ℤ))
      rwa [Submodule.mem_comap, ContinuousLinearMap.coe_coe] at hxn
  by_cases hM_cofin : FiniteDimensional 𝕜 ((ℕ → 𝕜) ⧸ M)
  · refine ⟨0, ?_⟩
    have hne := iInf_comap_pow_ne_bot_of_injective Tinv_clm T.symm.injective hM_closed hM_cofin
    rw [hM_Tinv_eq] at hne
    simpa only [Nat.zero_le, iInf_pos] using hne
  · have hstrict : ∀ n : ℕ, iterPreimage T_clm E n ≠ iterPreimage T_clm E (n + 1) := by
      intro n heq
      apply hM_cofin
      rw [show M = iterPreimage T_clm E n from iterPreimage_stabilize_of_eq heq]
      exact finiteDimensional_quotient_iterPreimage hE_cofin n
    obtain ⟨F, N, hF_fin, hF_le, hF_sup, hF_disj, hF_pos, hdecomp⟩ :=
      stabilize_iterPreimage_decomp T.injective hE_closed hE_cofin hstrict
    let N₁ : ℕ := N + 1
    have hN_le_N₁ : N ≤ N₁ := Nat.le_succ N
    have hEN1_le_E : iterPreimage T_clm E N₁ ≤ E := by
      intro z hz
      exact mem_iterPreimage_iff.mp hz 0 (Nat.zero_lt_succ N)
    have hM_le_iter : ∀ n : ℕ, M ≤ iterPreimage T_clm E n := by
      intro n z hz
      rw [mem_iterPreimage_iff]
      intro j _
      rw [Submodule.mem_iInf] at hz
      exact hz j
    have hdecomp_pow : ∀ k : ℕ, ∀ x ∈ iterPreimage T_clm E N₁,
        ∃ y ∈ iterPreimage T_clm E (N₁ + k), ∃ m ∈ M, x = (T_clm ^ k) y + m := by
      intro k
      induction k with
      | zero =>
        intro x hx
        exact ⟨x, hx, 0, Submodule.zero_mem M, by simp⟩
      | succ k ih =>
        intro x hx
        obtain ⟨y₀, hy₀, m₀, hm₀, rfl⟩ := ih x hx
        obtain ⟨y, hy, m₁, hm₁, hy₀_eq⟩ := hdecomp (N₁ + k) (by omega) y₀ hy₀
        refine ⟨y, ?_, (T_clm ^ k) m₁ + m₀,
          M.add_mem (hM_pow_T m₁ hm₁ k) hm₀, ?_⟩
        · rwa [show N₁ + (k + 1) = N₁ + k + 1 by omega]
        · rw [hy₀_eq, map_add, pow_succ]
          change (T_clm ^ k) (T_clm y) + (T_clm ^ k) m₁ + m₀ =
            (T_clm ^ k * T_clm) y + ((T_clm ^ k) m₁ + m₀)
          have hmul : (T_clm ^ k * T_clm) y = (T_clm ^ k) (T_clm y) := rfl
          rw [hmul]
          abel
    let Mseq : ℕ → Submodule 𝕜 (ℕ → 𝕜) := fun n ↦
      M.comap ((Tinv_clm ^ n : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))
    have hMseq_le_M : ∀ n : ℕ, Mseq n ≤ M := by
      intro n z hz
      rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, Submodule.mem_iInf] at hz
      rw [Submodule.mem_iInf]
      intro j
      have h1 := hz (j + n)
      rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, clm_pow_comp_Tinv_pow] at h1
      have hid : ((j + n : ℕ) : ℤ) + -(n : ℤ) = (j : ℤ) := by omega
      rw [hid, cle_zpow_natCast_apply] at h1
      exact h1
    have hMseq_anti : Antitone Mseq := by
      refine antitone_nat_of_succ_le fun n z hz ↦ ?_
      rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe] at hz ⊢
      have hpow : (Tinv_clm ^ n) z = T_clm ((Tinv_clm ^ (n + 1)) z) := by
        calc (Tinv_clm ^ n) z = (T ^ (-(n : ℤ))) z := cle_zpow_symm_natCast T n z
          _ = (T ^ ((1 : ℤ) + -((n + 1 : ℕ) : ℤ))) z := by congr 2; omega
          _ = T_clm ((Tinv_clm ^ (n + 1)) z) := by
              rw [zpow_add_apply_cle, ← cle_zpow_symm_natCast, zpow_one]; rfl
      rw [hpow]
      exact hM_T _ hz
    have hMseq_closed : ∀ n : ℕ, IsClosed (Mseq n : Set (ℕ → 𝕜)) := fun n ↦
      hM_closed.preimage (Tinv_clm ^ n).continuous
    let A : ℕ → Submodule 𝕜 (ℕ → 𝕜) := iterInvPreimage Tinv_clm E
    have hMseq_eq : ∀ n : ℕ, Mseq n = M ⊓ A n := by
      intro n
      ext z
      rw [Submodule.mem_inf, mem_iterInvPreimage_iff]
      constructor
      · intro hz
        refine ⟨hMseq_le_M n hz, fun j hj ↦ ?_⟩
        rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, Submodule.mem_iInf] at hz
        have h1 := hz (n - (j + 1))
        rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, clm_pow_comp_Tinv_pow] at h1
        have hpow_eq : ((n - (j + 1) : ℕ) : ℤ) + -(n : ℤ) = -((j + 1 : ℕ) : ℤ) := by omega
        rw [hpow_eq, ← cle_zpow_symm_natCast] at h1
        exact h1
      · rintro ⟨hzM, hzA⟩
        rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, Submodule.mem_iInf]
        intro l
        rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, clm_pow_comp_Tinv_pow]
        by_cases hln : n ≤ l
        · have hdiff : (l : ℤ) + -(n : ℤ) = ((l - n : ℕ) : ℤ) := by omega
          rw [hdiff, cle_zpow_natCast_apply, Submodule.mem_iInf] at *
          exact hzM (l - n)
        · have hlt : l < n := Nat.lt_of_not_le hln
          let j : ℕ := n - l - 1
          have hj : j < n := by omega
          have hdiff : (l : ℤ) + -(n : ℤ) = -((j + 1 : ℕ) : ℤ) := by omega
          rw [hdiff, ← cle_zpow_symm_natCast]
          exact hzA j hj
    have hMseq_cofin : ∀ n : ℕ,
        FiniteDimensional 𝕜 (M ⧸ (Mseq (n + 1)).comap M.subtype) := by
      intro n
      have hcomap : (Mseq (n + 1)).comap M.subtype = (A (n + 1)).comap M.subtype := by
        rw [hMseq_eq (n + 1)]
        ext ⟨z, hz⟩
        simp [Submodule.mem_comap]
      rw [hcomap]
      exact finiteDimensional_submodule_quotient_comap
        (finiteDimensional_quotient_iterInvPreimage hE_cofin (n + 1))
    obtain ⟨G, hG_fin, hG0, hGn, hG_tend, hG_uniq⟩ :=
      exists_finDim_compl_seq_of_antitone_finiteCodim M hM_closed (fun n ↦ Mseq (n + 1))
        (fun n ↦ hMseq_le_M (n + 1))
        (fun m n hmn ↦ hMseq_anti (Nat.succ_le_succ hmn))
        (fun n ↦ hMseq_closed (n + 1)) hMseq_cofin
    by_cases hM_inter : (⨅ n : ℕ, Mseq (n + 1)) ≠ ⊥
    · refine ⟨0, ?_⟩
      have hM_all : (⨅ n : ℕ, Mseq (n + 1)) =
          ⨅ k : ℕ, M.comap ((Tinv_clm ^ k : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜)) := by
        refine le_antisymm (le_iInf fun k ↦ ?_) (le_iInf fun n ↦ iInf_le _ (n + 1))
        cases k with
        | zero => exact (iInf_le _ 0).trans (hMseq_le_M 1)
        | succ m => exact iInf_le _ m
      rw [hM_all, hM_Tinv_eq] at hM_inter
      simpa only [Nat.zero_le, iInf_pos] using hM_inter
    · push Not at hM_inter
      have hG_le : ∀ n : ℕ, G n ≤ Mseq n := fun n ↦ by
        cases n with
        | zero => exact hG0.1
        | succ m => exact (hGn m).1
      have hG_disj : ∀ n : ℕ, Disjoint (G n) (Mseq (n + 1)) := fun n ↦ by
        cases n with
        | zero => exact hG0.2.2
        | succ m => exact (hGn m).2.2
      have hMseq_val : ∀ k₀ : ℕ, ∃ N_G : ℕ, ∀ n ≥ N_G, ∀ v ∈ Mseq (n + 1),
          (k₀ : ℕ∞) ≤ valVec v := by
        intro k₀
        have hev := (ENat.tendsto_nhds_top_iff_natCast_lt.mp hG_tend) k₀
        rw [Filter.eventually_atTop] at hev
        obtain ⟨N_G, hNG⟩ := hev
        refine ⟨N_G, fun n hn v hv ↦ ?_⟩
        have hvM : v ∈ M := hMseq_le_M (n + 1) hv
        obtain ⟨⟨g, ⟨e, he⟩⟩, hveq_raw, _⟩ := hG_uniq v hvM
        have he_bot : (e : ℕ → 𝕜) ∈ (⊥ : Submodule 𝕜 (ℕ → 𝕜)) := hM_inter ▸ he
        rw [Submodule.mem_bot] at he_bot
        have hveq : v = ∑' (n : ℕ), (g n : ℕ → 𝕜) := by
          have h1 : v = ∑' (n : ℕ), (g n : ℕ → 𝕜) + e := hveq_raw
          rwa [he_bot, add_zero] at h1
        have hg_sum : ∀ m : ℕ, Summable (fun k : ℕ ↦ (g (k + m) : ℕ → 𝕜)) := by
          intro m
          refine summable_of_tendsto_valVec_top ?_
          rw [ENat.tendsto_nhds_top_iff_natCast_lt] at hG_tend ⊢
          intro j
          filter_upwards [(tendsto_add_atTop_nat m).eventually (hG_tend j)] with k hk
          exact lt_of_lt_of_le hk (valSubmodule_le_valVec (g (k + m)).2)
        have hg_sum0 : Summable (fun k : ℕ ↦ (g k : ℕ → 𝕜)) := hg_sum 0
        have htail_mem : ∀ m : ℕ, (∑' k : ℕ, (g (k + m) : ℕ → 𝕜)) ∈ Mseq m := by
          intro m
          refine tsum_mem_of_isClosed (hMseq_closed m) (hg_sum m) fun k ↦ ?_
          exact hMseq_anti (Nat.le_add_left m k) (hG_le (k + m) (g (k + m)).2)
        have hg_zero : ∀ i ≤ n, g i = 0 := by
          intro i
          induction i using Nat.strong_induction_on with
          | _ i ih =>
            intro hi
            have hsplit := (hg_sum0.sum_add_tsum_nat_add (i + 1)).symm
            rw [Finset.sum_range_succ] at hsplit
            have hpref0 : (∑ j ∈ Finset.range i, (g j : ℕ → 𝕜)) = 0 :=
              Finset.sum_eq_zero fun j hj ↦ by
                have hji : j < i := Finset.mem_range.mp hj
                rw [ih j hji (by omega)]
                rfl
            rw [hpref0, zero_add] at hsplit
            have hv_eq : (g i : ℕ → 𝕜) = v - ∑' k : ℕ, (g (k + (i + 1)) : ℕ → 𝕜) := by
              linear_combination -(hveq.trans hsplit)
            have hgi_mem : (g i : ℕ → 𝕜) ∈ Mseq (i + 1) := by
              rw [hv_eq]
              exact (Mseq (i + 1)).sub_mem (hMseq_anti (by omega) hv) (htail_mem (i + 1))
            exact Subtype.ext (Submodule.disjoint_def.mp (hG_disj i) _ (g i).2 hgi_mem)
        have hv_tail : v = ∑' k : ℕ, (g (k + (n + 1)) : ℕ → 𝕜) := by
          have hsplit := (hg_sum0.sum_add_tsum_nat_add (n + 1)).symm
          have hpref0 : (∑ j ∈ Finset.range (n + 1), (g j : ℕ → 𝕜)) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [hg_zero j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
              rfl
          rw [hpref0, zero_add] at hsplit
          exact hveq.trans hsplit
        rw [hv_tail]
        refine le_valVec_tsum (hg_sum (n + 1)) fun k ↦ ?_
        have hlt := hNG (k + (n + 1)) (by omega)
        exact hlt.le.trans (valSubmodule_le_valVec (g (k + (n + 1))).2)
      have hmSeq_summable : ∀ (mSeq : ℕ → (ℕ → 𝕜)), (∀ n : ℕ, mSeq n ∈ M) →
          Summable (fun n : ℕ ↦ (T_clm ^ n) (mSeq n)) := by
        intro mSeq hmSeq
        refine summable_of_tendsto_valVec_top ?_
        rw [ENat.tendsto_nhds_top_iff_natCast_lt]
        intro k₀
        obtain ⟨N_G, hNG⟩ := hMseq_val (k₀ + 1)
        rw [Filter.eventually_atTop]
        refine ⟨N_G + 1, fun n hn ↦ ?_⟩
        cases n with
        | zero => omega
        | succ m =>
          have hmem : (T_clm ^ (m + 1)) (mSeq (m + 1)) ∈ Mseq (m + 1) := by
            rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe]
            have hid : (Tinv_clm ^ (m + 1)) ((T_clm ^ (m + 1)) (mSeq (m + 1))) = mSeq (m + 1) := by
              rw [cle_zpow_symm_natCast, ← Dynamics.cle_pow_apply_eq_clm_pow_apply T (m + 1),
                ← zpow_natCast, ← zpow_add_apply_cle, neg_add_cancel, zpow_zero]
              rfl
            rw [hid]
            exact hmSeq (m + 1)
          have hle := hNG m (by omega) _ hmem
          rw [Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (ENat.natCast_ne_top k₀)] at hle
          exact hle
      have hS_compl : ∀ k : ℕ, IsCompl (prefixSup F k) (iterPreimage T_clm E k) := by
        intro k
        induction k with
        | zero =>
          change IsCompl (⊥ : Submodule 𝕜 (ℕ → 𝕜)) ⊤
          exact isCompl_bot_top
        | succ k ih =>
          change IsCompl (prefixSup F k ⊔ F k) (iterPreimage T_clm E (k + 1))
          constructor
          · rw [disjoint_iff, Submodule.eq_bot_iff]
            intro z ⟨hz_sup, hz_ek1⟩
            rw [SetLike.mem_coe] at hz_sup hz_ek1
            rw [Submodule.mem_sup] at hz_sup
            obtain ⟨a, ha, b, hb, rfl⟩ := hz_sup
            have ha_ek : a ∈ iterPreimage T_clm E k := by
              have hsum_ek : a + b ∈ iterPreimage T_clm E k :=
                antitone_iterPreimage T_clm E (Nat.le_succ k) hz_ek1
              have hb_ek : b ∈ iterPreimage T_clm E k := hF_le k hb
              simpa only [add_sub_cancel_right] using
                (iterPreimage T_clm E k).sub_mem hsum_ek hb_ek
            have ha0 : a = 0 := Submodule.disjoint_def.mp ih.disjoint a ha ha_ek
            rw [ha0, zero_add] at hz_ek1 ⊢
            exact Submodule.disjoint_def.mp (hF_disj k) b hb hz_ek1
          · rw [codisjoint_iff, sup_assoc, hF_sup k]
            exact ih.sup_eq_top
      let S_N : Submodule 𝕜 (ℕ → 𝕜) := prefixSup F N₁
      have : FiniteDimensional 𝕜 S_N := finiteDimensional_prefixSup F hF_fin N₁
      have hcomplN : IsCompl S_N (iterPreimage T_clm E N₁) := hS_compl N₁
      let PN : (ℕ → 𝕜) →ₗ[𝕜] S_N := S_N.projectionOnto (iterPreimage T_clm E N₁) hcomplN
      have hPN_ker : ∀ y : ℕ → 𝕜, PN y = 0 ↔ y ∈ iterPreimage T_clm E N₁ := fun y ↦
        S_N.projectionOnto_apply_eq_zero_iff hcomplN
      let L : ℕ := Module.finrank 𝕜 S_N + 1
      let bSup : Submodule 𝕜 (ℕ → 𝕜) := blockSup F N₁ L
      have hblock_spec := blockSup_disjoint_and_finrank F (iterPreimage T_clm E)
        (antitone_iterPreimage T_clm E) hF_fin hF_le hF_disj hF_pos N₁ L
      have hblock_le : bSup ≤ iterPreimage T_clm E N₁ := hblock_spec.1
      have hblock_disj : Disjoint bSup (iterPreimage T_clm E (N₁ + L)) := hblock_spec.2.1
      have : FiniteDimensional 𝕜 bSup := hblock_spec.2.2.1
      have hblock_fr : Module.finrank 𝕜 S_N < Module.finrank 𝕜 bSup := by
        have hge : L ≤ Module.finrank 𝕜 (blockSup F N₁ L) := hblock_spec.2.2.2
        change L ≤ Module.finrank 𝕜 bSup at hge
        dsimp only [L] at hge
        omega
      let φ : bSup →ₗ[𝕜] S_N :=
        PN.comp (((T_clm ^ L : (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜)).comp
          bSup.subtype)
      have hφ_not_inj : ¬ Function.Injective φ := fun hinj ↦
        absurd (LinearMap.finrank_le_finrank_of_injective hinj) (not_le_of_gt hblock_fr)
      have hker_φ_ne : LinearMap.ker φ ≠ ⊥ := by rwa [ne_eq, LinearMap.ker_eq_bot]
      obtain ⟨zSub, hz_ker, hzSub_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_φ_ne
      let z : ℕ → 𝕜 := zSub.1
      have hz_block : z ∈ bSup := zSub.2
      have hz_ne : z ≠ 0 := Subtype.coe_ne_coe.mpr hzSub_ne
      have hz_EN : z ∈ iterPreimage T_clm E N₁ := hblock_le hz_block
      have hTz_EN : (T_clm ^ L) z ∈ iterPreimage T_clm E N₁ := (hPN_ker _).mp hz_ker
      obtain ⟨y, hy_ENL, mL, hmL, hy_eq⟩ := hdecomp_pow L ((T_clm ^ L) z) hTz_EN
      let x : ℕ → 𝕜 := z - y
      have hx_EN : x ∈ iterPreimage T_clm E N₁ :=
        (iterPreimage T_clm E N₁).sub_mem hz_EN (antitone_iterPreimage T_clm E (by omega) hy_ENL)
      have hTx_M : (T_clm ^ L) x ∈ M := by
        have heq : (T_clm ^ L) x = mL := by
          dsimp only [x]
          rw [map_sub, hy_eq, add_sub_cancel_left]
        exact heq ▸ hmL
      have hx_not_M : x ∉ M := by
        intro hxM
        have hx_ENL : x ∈ iterPreimage T_clm E (N₁ + L) := hM_le_iter (N₁ + L) hxM
        have hz_ENL : z ∈ iterPreimage T_clm E (N₁ + L) := by
          simpa only [x, sub_add_cancel] using (iterPreimage T_clm E (N₁ + L)).add_mem hx_ENL hy_ENL
        exact hz_ne (Submodule.disjoint_def.mp hblock_disj z hz_block hz_ENL)
      let StepInv (k : ℕ) : Type _ :=
        { t : (ℕ → 𝕜) × (ℕ → 𝕜) × (ℕ → 𝕜) //
          t.1 ∈ M ∧ t.2.1 ∈ iterPreimage T_clm E N₁ ∧
          (∀ l ≤ k + 1, (Tinv_clm ^ l) t.2.2 ∈ iterPreimage T_clm E N₁) ∧
          (Tinv_clm ^ (k + 1)) t.2.2 = t.2.1 }
      have hbase_ex : ∃ t : StepInv 0, t.1.2.2 = x - t.1.1 := by
        obtain ⟨y₀, hy₀, m₀, hm₀, hx_eq⟩ := hdecomp N₁ hN_le_N₁ x hx_EN
        let y₀' : ℕ → 𝕜 := y₀
        have hy₀' : y₀' ∈ iterPreimage T_clm E N₁ :=
          antitone_iterPreimage T_clm E (Nat.le_succ N₁) hy₀
        let x₀ : ℕ → 𝕜 := x - m₀
        have hx₀_EN : x₀ ∈ iterPreimage T_clm E N₁ :=
          (iterPreimage T_clm E N₁).sub_mem hx_EN (hM_le_iter N₁ hm₀)
        have hTinv_x₀ : Tinv_clm x₀ = y₀' := by
          have h1 : x₀ = T_clm y₀' := by dsimp only [x₀, y₀']; linear_combination hx_eq
          rw [h1]
          exact T.symm_apply_apply y₀'
        refine ⟨⟨(m₀, y₀', x₀), hm₀, hy₀', fun l hl ↦ ?_, by simpa using hTinv_x₀⟩, rfl⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl with rfl | rfl
        · simpa using hx₀_EN
        · simpa [hTinv_x₀] using hy₀'
      have hstep_ex : ∀ (k : ℕ) (st : StepInv k), ∃ t : StepInv (k + 1),
          t.1.2.2 = st.1.2.2 - (T_clm ^ (k + 1)) t.1.1 := by
        intro k st
        let y_k : ℕ → 𝕜 := st.1.2.1
        let x_k : ℕ → 𝕜 := st.1.2.2
        have hy_k : y_k ∈ iterPreimage T_clm E N₁ := st.2.2.1
        have hinv_k : ∀ l ≤ k + 1, (Tinv_clm ^ l) x_k ∈ iterPreimage T_clm E N₁ := st.2.2.2.1
        have heq_k : (Tinv_clm ^ (k + 1)) x_k = y_k := st.2.2.2.2
        obtain ⟨y', hy', m', hm', hy_eq⟩ := hdecomp N₁ hN_le_N₁ y_k hy_k
        have hy'_EN : y' ∈ iterPreimage T_clm E N₁ :=
          antitone_iterPreimage T_clm E (Nat.le_succ N₁) hy'
        let x' : ℕ → 𝕜 := x_k - (T_clm ^ (k + 1)) m'
        have hTinv_succ : (Tinv_clm ^ (k + 2)) x' = y' := by
          have heq_z : (-((k + 2 : ℕ) : ℤ)) = -1 + -((k + 1 : ℕ) : ℤ) := by omega
          have heq_xk : (T ^ (-((k + 1 : ℕ) : ℤ))) x_k = y_k := by
            rw [← cle_zpow_symm_natCast]
            exact heq_k
          have heq_mk : (T ^ (-((k + 1 : ℕ) : ℤ))) ((T_clm ^ (k + 1)) m') = m' := by
            rw [← cle_zpow_natCast_apply, ← zpow_add_apply_cle, neg_add_cancel, zpow_zero]
            rfl
          calc (Tinv_clm ^ (k + 2)) x'
              = (T ^ (-((k + 2 : ℕ) : ℤ))) (x_k - (T_clm ^ (k + 1)) m') :=
                  cle_zpow_symm_natCast T (k + 2) _
            _ = (T ^ ((-1 : ℤ) + -((k + 1 : ℕ) : ℤ))) (x_k - (T_clm ^ (k + 1)) m') := by
                  rw [heq_z]
            _ = Tinv_clm ((T ^ (-((k + 1 : ℕ) : ℤ))) (x_k - (T_clm ^ (k + 1)) m')) := by
                  rw [zpow_add_apply_cle, zpow_neg_one]; rfl
            _ = Tinv_clm (y_k - m') := by
                  rw [map_sub, heq_xk, heq_mk]
            _ = Tinv_clm (T_clm y') := by
                  rw [hy_eq, add_sub_cancel_right]
            _ = y' := T.symm_apply_apply y'
        refine ⟨⟨(m', y', x'), hm', hy'_EN, fun l hl ↦ ?_, hTinv_succ⟩, rfl⟩
        rcases Nat.lt_or_eq_of_le hl with hlt | rfl
        · have hl_le : l ≤ k + 1 := Nat.lt_succ_iff.mp hlt
          have heq_sub : (Tinv_clm ^ l) x' =
              (Tinv_clm ^ l) x_k - (T_clm ^ (k + 1 - l)) m' := by
            dsimp only [x']
            rw [map_sub]
            congr 1
            rw [cle_zpow_symm_natCast, ← Dynamics.cle_pow_apply_eq_clm_pow_apply T (k + 1),
              ← zpow_natCast, ← zpow_add_apply_cle, ← cle_zpow_natCast_apply]
            congr 2
            omega
          rw [heq_sub]
          exact (iterPreimage T_clm E N₁).sub_mem (hinv_k l hl_le)
            (hM_le_iter N₁ (hM_pow_T m' hm' (k + 1 - l)))
        · simpa [hTinv_succ] using hy'_EN
      let seq : ∀ k : ℕ, StepInv k :=
        Nat.rec hbase_ex.choose fun k prev ↦ (hstep_ex k prev).choose
      let mSeq : ℕ → (ℕ → 𝕜) := fun k ↦ (seq k).1.1
      let xSeq : ℕ → (ℕ → 𝕜) := fun k ↦ (seq k).1.2.2
      have hmSeq_mem : ∀ k : ℕ, mSeq k ∈ M := fun k ↦ (seq k).2.1
      have hxSeq_part : ∀ k : ℕ,
          xSeq k = x - ∑ j ∈ Finset.range (k + 1), (T_clm ^ j) (mSeq j) := by
        intro k
        induction k with
        | zero =>
          simpa [xSeq, mSeq, seq, pow_zero] using hbase_ex.choose_spec
        | succ k ih =>
          have hs := (hstep_ex k (seq k)).choose_spec
          change xSeq (k + 1) = xSeq k - (T_clm ^ (k + 1)) (mSeq (k + 1)) at hs
          rw [hs, ih]
          conv_rhs => rw [Finset.sum_range_succ]
          abel
      have hm_sum : Summable (fun n : ℕ ↦ (T_clm ^ n) (mSeq n)) :=
        hmSeq_summable mSeq hmSeq_mem
      let xStar : ℕ → 𝕜 := x - ∑' n : ℕ, (T_clm ^ n) (mSeq n)
      have hxStar_ne : xStar ≠ 0 := by
        intro hx0
        have hx_eq : x = ∑' n : ℕ, (T_clm ^ n) (mSeq n) := sub_eq_zero.mp hx0
        have hxM : x ∈ M := by
          rw [hx_eq]
          exact tsum_mem_of_isClosed hM_closed hm_sum fun n ↦ hM_pow_T (mSeq n) (hmSeq_mem n) n
        exact hx_not_M hxM
      have hxStar_tend : Tendsto xSeq atTop (𝓝 xStar) := by
        have heq : xSeq = fun k : ℕ ↦ x - ∑ j ∈ Finset.range (k + 1), (T_clm ^ j) (mSeq j) :=
          funext hxSeq_part
        rw [heq]
        exact tendsto_const_nhds.sub (hm_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
      refine ⟨L, ?_⟩
      intro hbot
      have hxStar_mem : xStar ∈ ⨅ (n : ℤ) (_ : L ≤ n.natAbs),
          E.comap (((T ^ n : (ℕ → 𝕜) ≃L[𝕜] (ℕ → 𝕜)) :
            (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜)) := by
        rw [Submodule.mem_iInf]
        intro n
        rw [Submodule.mem_iInf]
        intro hnL
        rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe]
        by_cases hn0 : 0 ≤ n
        · lift n to ℕ using hn0
          have hn_ge : L ≤ n := by simpa using hnL
          have hTL_tsum : (T_clm ^ L) (∑' k : ℕ, (T_clm ^ k) (mSeq k)) =
              ∑' k : ℕ, (T_clm ^ (L + k)) (mSeq k) := by
            have hhs : HasSum (fun k : ℕ ↦ (T_clm ^ L) ((T_clm ^ k) (mSeq k)))
                ((T_clm ^ L) (∑' k : ℕ, (T_clm ^ k) (mSeq k))) :=
              hm_sum.hasSum.map (T_clm ^ L) (T_clm ^ L).continuous
            have heq : (fun k : ℕ ↦ (T_clm ^ L) ((T_clm ^ k) (mSeq k))) =
                fun k : ℕ ↦ (T_clm ^ (L + k)) (mSeq k) := by
              funext k
              change (T_clm ^ L * T_clm ^ k) (mSeq k) = (T_clm ^ (L + k)) (mSeq k)
              rw [← pow_add]
            rw [heq] at hhs
            exact hhs.tsum_eq.symm
          have hTL_xStar_M : (T_clm ^ L) xStar ∈ M := by
            have heq : (T_clm ^ L) xStar =
                (T_clm ^ L) x - ∑' k : ℕ, (T_clm ^ (L + k)) (mSeq k) := by
              dsimp only [xStar]
              rw [map_sub, hTL_tsum]
            rw [heq]
            refine M.sub_mem hTx_M (tsum_mem_of_isClosed hM_closed ?_ fun k ↦
              hM_pow_T (mSeq k) (hmSeq_mem k) (L + k))
            have heq2 : (fun k : ℕ ↦ (T_clm ^ (L + k)) (mSeq k)) =
                fun k : ℕ ↦ (T_clm ^ L) ((T_clm ^ k) (mSeq k)) := by
              funext k
              change (T_clm ^ (L + k)) (mSeq k) = (T_clm ^ L * T_clm ^ k) (mSeq k)
              rw [pow_add]
            rw [heq2]
            exact hm_sum.map (T_clm ^ L) (T_clm ^ L).continuous
          have hn_mem : (T ^ (n : ℤ)) xStar ∈ E := by
            rw [cle_zpow_natCast_apply]
            have hdecomp_n : (T_clm ^ n) xStar = (T_clm ^ (n - L)) ((T_clm ^ L) xStar) := by
              calc (T_clm ^ n) xStar = (T_clm ^ (n - L + L)) xStar := by congr 2; omega
                _ = (T_clm ^ (n - L)) ((T_clm ^ L) xStar) := by
                    change _ = (T_clm ^ (n - L) * T_clm ^ L) xStar
                    rw [← pow_add]
            rw [hdecomp_n, Submodule.mem_iInf] at *
            exact hTL_xStar_M (n - L)
          exact hn_mem
        · have hl_nonneg : 0 ≤ -n := by omega
          lift (-n) to ℕ using hl_nonneg with l hl
          have hn_eq : n = -(l : ℤ) := by omega
          rw [hn_eq]
          change (T ^ (-(l : ℤ))) xStar ∈ E
          rw [cle_zpow_neg_natCast_apply]
          have hlim : Tendsto (fun k : ℕ ↦ (Tinv_clm ^ l) (xSeq k)) atTop
              (𝓝 ((Tinv_clm ^ l) xStar)) :=
            (Tinv_clm ^ l).continuous.continuousAt.tendsto.comp hxStar_tend
          refine hE_closed.mem_of_tendsto hlim ?_
          rw [Filter.eventually_atTop]
          refine ⟨l, fun k hk ↦ ?_⟩
          exact hEN1_le_E ((seq k).2.2.2.1 l (by omega))
      rw [hbot, Submodule.mem_bot] at hxStar_mem
      exact hxStar_ne hxStar_mem

/-- **Theorem 2.8**: there is no metrically two-sided expansive continuous linear automorphism
`T : ω ≃L[𝕜] ω` with respect to **any** pseudometric on `ω` inducing the canonical product
topology `Pi.topologicalSpace`. -/
theorem not_isTwoSidedExpansive_pi_nat (T : (ℕ → 𝕜) ≃L[𝕜] (ℕ → 𝕜))
    (pm : PseudoMetricSpace (ℕ → 𝕜))
    (htop : pm.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace) :
    ¬ @Dynamics.IsTwoSidedExpansive (ℕ → 𝕜) pm
      (cleToHomeomorph T pm.toUniformSpace.toTopologicalSpace htop) := by
  let _ : PseudoMetricSpace (ℕ → 𝕜) := pm
  intro ⟨c, hexp⟩
  obtain ⟨hc, hsep⟩ := Dynamics.isTwoSidedExpansiveWith_iff_exists_gt.mp hexp
  have hball_nhds : Metric.ball (0 : ℕ → 𝕜) c ∈ @nhds (ℕ → 𝕜) Pi.topologicalSpace 0 := by
    rw [← htop]
    exact Metric.ball_mem_nhds 0 hc
  let ms : MetricSpace (ℕ → 𝕜) := frechetMetricSpace (withSeminorms_omegaSeminorm 𝕜)
  have hms_top : ms.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace :=
    frechetMetricSpace_toTopologicalSpace (withSeminorms_omegaSeminorm 𝕜)
  rw [← hms_top, @Metric.mem_nhds_iff (ℕ → 𝕜) ms.toPseudoMetricSpace] at hball_nhds
  obtain ⟨ε, hε, hsub⟩ := hball_nhds
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨L, hne⟩ := exists_iInf_comap_zpow_ge_ne_bot T (isClosed_omegaKer k)
    (finiteDimensional_quotient_omegaKer k)
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hx₀_ge : ∀ n : ℤ, L ≤ n.natAbs → (T ^ n) x₀ ∈ omegaKer 𝕜 k := by
    intro n hn
    rw [Submodule.mem_iInf] at hx₀_mem
    have h1 := hx₀_mem n
    rw [Submodule.mem_iInf] at h1
    exact h1 hn
  let S_icc : Finset ℤ := Finset.Icc (-(L : ℤ)) (L : ℤ)
  let M_fin : ℝ := S_icc.sup' ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    fun n : ℤ ↦ omegaSeminorm 𝕜 k ((T ^ n) x₀)
  have hM_nonneg : 0 ≤ M_fin := by
    have h0 : (0 : ℤ) ∈ S_icc := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact (apply_nonneg _ _).trans (Finset.le_sup' (fun n : ℤ ↦ omegaSeminorm 𝕜 k ((T ^ n) x₀)) h0)
  have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
  obtain ⟨lam, hlam_pos, hlam_lt⟩ :=
    NormedField.exists_norm_lt 𝕜 (div_pos hhalf_pos (by positivity : 0 < M_fin + 1))
  have hlam_ne : lam ≠ 0 := norm_pos_iff.mp hlam_pos
  let x : ℕ → 𝕜 := lam • x₀
  have hx_ne : x ≠ 0 := smul_ne_zero hlam_ne hx₀_ne
  obtain ⟨n, hn⟩ := hsep (y := 0) hx_ne
  have hsem_lt : ∀ m : ℤ, omegaSeminorm 𝕜 k ((T ^ m) x) < (1 / 2 : ℝ) ^ (k + 1) := by
    intro m
    by_cases hmL : L ≤ m.natAbs
    · have hker : (T ^ m) x ∈ omegaKer 𝕜 k := by
        dsimp only [x]; rw [map_smul]
        exact (omegaKer 𝕜 k).smul_mem lam (hx₀_ge m hmL)
      rw [mem_omegaKer_iff_omegaSeminorm_eq_zero.mp hker]
      exact hhalf_pos
    · have hm_mem : m ∈ S_icc := Finset.mem_Icc.mpr (by omega)
      have hle_M : omegaSeminorm 𝕜 k ((T ^ m) x₀) ≤ M_fin :=
        Finset.le_sup' (fun j : ℤ ↦ omegaSeminorm 𝕜 k ((T ^ j) x₀)) hm_mem
      calc omegaSeminorm 𝕜 k ((T ^ m) (lam • x₀))
          = ‖lam‖ * omegaSeminorm 𝕜 k ((T ^ m) x₀) := by rw [map_smul, map_smul_eq_mul]
        _ ≤ ‖lam‖ * M_fin := mul_le_mul_of_nonneg_left hle_M hlam_pos.le
        _ ≤ ‖lam‖ * (M_fin + 1) := mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le
        _ < ((1 / 2 : ℝ) ^ (k + 1) / (M_fin + 1)) * (M_fin + 1) :=
            mul_lt_mul_of_pos_right hlam_lt (by positivity)
        _ = (1 / 2 : ℝ) ^ (k + 1) := div_mul_cancel₀ _ (by positivity)
  have hdist_frechet : ∀ m : ℤ,
      frechetDist (omegaSeminorm 𝕜) ((T ^ m) x) 0 < ε := by
    intro m
    have hm_dist : frechetDist (omegaSeminorm 𝕜) ((T ^ m) x) 0 ≤
        omegaSeminorm 𝕜 k ((T ^ m) x) + (1 / 2 : ℝ) ^ (k + 1) := by
      refine frechetDist_le_of_forall_lt_le (omegaSeminorm 𝕜) ((T ^ m) x) (k + 1)
        (apply_nonneg _ _) fun j hj ↦ ?_
      exact monotone_omegaSeminorm 𝕜 (Nat.lt_succ_iff.mp hj) _
    have hpow_eq : (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k := by
      rw [pow_succ]; ring
    linarith [hsem_lt m]
  have hmem :
      ((cleToHomeomorph T pm.toUniformSpace.toTopologicalSpace htop) ^ n) x ∈
        Metric.ball (0 : ℕ → 𝕜) c := by
    refine hsub ?_
    change frechetDist (omegaSeminorm 𝕜)
      (((cleToHomeomorph T pm.toUniformSpace.toTopologicalSpace htop) ^ n) x) 0 < ε
    rw [cleToHomeomorph_zpow_apply (t' := pm.toUniformSpace.toTopologicalSpace) T htop]
    exact hdist_frechet n
  rw [Metric.mem_ball] at hmem
  have h0 :
      ((cleToHomeomorph T pm.toUniformSpace.toTopologicalSpace htop) ^ n) (0 : ℕ → 𝕜) = 0 := by
    rw [cleToHomeomorph_zpow_apply (t' := pm.toUniformSpace.toTopologicalSpace) T htop, map_zero]
  rw [h0] at hn
  linarith

end Theorem26And28

section Remark27BilateralShift

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]

/-- The 0-indexed index permutation underlying Remark 2.7 (`0 ↦ 2`, `1 ↦ 0`, `2m+2 ↦ 2m+4`,
`2m+3 ↦ 2m+1`). Under 1-indexing this sends `2n ↦ 2(n-1)` (`n ≥ 2`), `2 ↦ 1`, `2n+1 ↦ 2n+3`. -/
def bilateralNatEquiv : ℕ ≃ ℕ where
  toFun n := if n % 2 = 0 then n + 2 else if n = 1 then 0 else n - 2
  invFun n := if n % 2 = 0 then if n = 0 then 1 else n - 2 else n + 2
  left_inv n := by
    dsimp only
    by_cases h0 : n % 2 = 0
    · have hmod : (n + 2) % 2 = 0 := by omega
      simp [h0, hmod]
    · by_cases h1 : n = 1
      · subst h1
        simp
      · have hmod : (n - 2) % 2 = 1 := by omega
        have hne_mod : (n - 2) % 2 ≠ 0 := by omega
        simp only [h0, ↓reduceIte, h1, hne_mod]
        omega
  right_inv n := by
    dsimp only
    by_cases h0 : n % 2 = 0
    · by_cases hn0 : n = 0
      · subst hn0
        simp
      · have hmod : (n - 2) % 2 = 0 := by omega
        simp only [h0, ↓reduceIte, hn0, hmod]
        omega
    · have hmod : (n + 2) % 2 = 1 := by omega
      have hne_mod : (n + 2) % 2 ≠ 0 := by omega
      have hne1 : n + 2 ≠ 1 := by omega
      simp only [h0, ↓reduceIte, hne_mod, hne1]
      omega

/-- The continuous linear automorphism of `ω = ℕ → 𝕜` from Remark 2.7: a bilateral shift along the
canonical basis `e_j ↦ e_{bilateralNatEquiv j}`. -/
def bilateralShiftEquiv : (ℕ → 𝕜) ≃L[𝕜] (ℕ → 𝕜) where
  toFun x j := x (bilateralNatEquiv.symm j)
  invFun x j := x (bilateralNatEquiv j)
  left_inv x := funext fun j ↦ by simp
  right_inv x := funext fun j ↦ by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun j ↦ continuous_apply _
  continuous_invFun := continuous_pi fun j ↦ continuous_apply _

private lemma bilateralShiftEquiv_zpow_apply (n : ℤ) (x : ℕ → 𝕜) (j : ℕ) :
    ((bilateralShiftEquiv 𝕜 ^ n) x) j = x ((bilateralNatEquiv.symm ^ n) j) := by
  induction n using Int.induction_on generalizing x j with
  | zero => simp; rfl
  | succ n ih =>
    rw [zpow_add, zpow_one]
    change ((bilateralShiftEquiv 𝕜 ^ (n : ℤ)) ((bilateralShiftEquiv 𝕜) x)) j = _
    rw [ih, add_comm (n : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.coe_mul, Function.comp_apply]
    rfl
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
    have hinv_nat : (bilateralNatEquiv.symm ^ (-1 : ℤ)) = bilateralNatEquiv := by
      rw [zpow_neg_one]; rfl
    change ((bilateralShiftEquiv 𝕜 ^ (-(n : ℤ))) ((bilateralShiftEquiv 𝕜).symm x)) j = _
    rw [ih, add_comm (-(n : ℤ)) (-1), zpow_add, hinv_nat, Equiv.Perm.coe_mul,
      Function.comp_apply]
    rfl

private lemma bilateralNatEquiv_iterate_zero (l : ℕ) :
    (bilateralNatEquiv^[l]) 0 = 2 * l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih]
    change (if (2 * l) % 2 = 0 then 2 * l + 2 else _) = 2 * (l + 1)
    have hmod : (2 * l) % 2 = 0 := by omega
    simp only [hmod, ↓reduceIte]
    omega

private lemma bilateralNatEquiv_symm_iterate_zero (l : ℕ) :
    (bilateralNatEquiv.symm^[l + 1]) 0 = 2 * l + 1 := by
  induction l with
  | zero =>
    change (if (0 : ℕ) % 2 = 0 then if (0 : ℕ) = 0 then 1 else 0 - 2 else 0 + 2) = 1
    simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih]
    change (if (2 * l + 1) % 2 = 0 then _ else 2 * l + 1 + 2) = 2 * (l + 1) + 1
    have hmod : (2 * l + 1) % 2 ≠ 0 := by omega
    simp only [hmod, ↓reduceIte]
    omega

/-- **Remark 2.7 (kernel identities)**: for `T = bilateralShiftEquiv 𝕜` and `E = omegaKer 𝕜 0`
(the kernel of the first coordinate functional), `(T ^ (-l : ℤ)) x ∈ E` (`x ∈ T^l(E)`) holds iff
`x (2 * l) = 0`, and `(T ^ (l + 1 : ℤ)) x ∈ E` (`x ∈ T^{-(l+1)}(E)`) holds iff
`x (2 * l + 1) = 0`. -/
theorem bilateralShiftEquiv_zpow_mem_omegaKer_zero (x : ℕ → 𝕜) :
    (∀ l : ℕ, ((bilateralShiftEquiv 𝕜 ^ (-(l : ℤ))) x ∈ omegaKer 𝕜 0 ↔ x (2 * l) = 0)) ∧
      (∀ l : ℕ, ((bilateralShiftEquiv 𝕜 ^ ((l + 1 : ℕ) : ℤ)) x ∈ omegaKer 𝕜 0 ↔
        x (2 * l + 1) = 0)) := by
  have helper : ∀ (y : ℕ → 𝕜), y ∈ omegaKer 𝕜 0 ↔ y 0 = 0 := fun y ↦ by
    simp
  constructor
  · intro l
    rw [helper, bilateralShiftEquiv_zpow_apply, ← bilateralNatEquiv_iterate_zero l]
    have hnat : ((bilateralNatEquiv.symm ^ (-(l : ℤ))) : Equiv.Perm ℕ) =
        bilateralNatEquiv ^ l := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      rfl
    rw [hnat]
    rfl
  · intro l
    rw [helper, bilateralShiftEquiv_zpow_apply, ← bilateralNatEquiv_symm_iterate_zero l]
    rw [zpow_natCast]
    rfl

/-- **Remark 2.7 (finite-dimensional cofinite intersections and trivial full intersection)**:
for `T = bilateralShiftEquiv 𝕜` and `E = omegaKer 𝕜 0`, every intersection `⋂_{|n| ≥ L} T^{-n}(E)`
is finite-dimensional (of dimension at most `2 * L`), and `⋂_{n ∈ ℤ} T^{-n}(E) = {0}`. -/
theorem finiteDimensional_bilateralShiftEquiv_iInf_ge (L : ℕ) :
    FiniteDimensional 𝕜
      ↥(⨅ (n : ℤ) (_ : L ≤ n.natAbs),
        (omegaKer 𝕜 0).comap (((bilateralShiftEquiv 𝕜 ^ n : (ℕ → 𝕜) ≃L[𝕜] (ℕ → 𝕜)) :
          (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))) := by
  let S : Submodule 𝕜 (ℕ → 𝕜) :=
    ⨅ (n : ℤ) (_ : L ≤ n.natAbs),
      (omegaKer 𝕜 0).comap (((bilateralShiftEquiv 𝕜 ^ n : (ℕ → 𝕜) ≃L[𝕜] (ℕ → 𝕜)) :
        (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))
  let ψ : S →ₗ[𝕜] (Fin (2 * L) → 𝕜) :=
    { toFun := fun x i ↦ (x : ℕ → 𝕜) (i : ℕ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ⟨x, hx⟩ hx0
    rw [LinearMap.mem_ker] at hx0
    refine Subtype.ext (funext fun j ↦ ?_)
    by_cases hj : j < 2 * L
    · exact congrFun hx0 ⟨j, hj⟩
    · have hge : 2 * L ≤ j := Nat.le_of_not_lt hj
      have hmem : ∀ n : ℤ, L ≤ n.natAbs → (bilateralShiftEquiv 𝕜 ^ n) x ∈ omegaKer 𝕜 0 := by
        intro n hn
        rw [Submodule.mem_iInf] at hx
        have h1 := hx n
        rw [Submodule.mem_iInf] at h1
        exact h1 hn
      rcases Nat.even_or_odd j with ⟨l, rfl⟩ | ⟨l, rfl⟩
      · have heq : l + l = 2 * l := by omega
        rw [heq]
        exact (bilateralShiftEquiv_zpow_mem_omegaKer_zero 𝕜 x).1 l |>.mp
          (hmem (-(l : ℤ)) (by simpa [heq] using (by omega : L ≤ l)))
      · have hnat : ((l + 1 : ℕ) : ℤ).natAbs = l + 1 := Int.natAbs_natCast _
        exact (bilateralShiftEquiv_zpow_mem_omegaKer_zero 𝕜 x).2 l |>.mp
          (hmem ((l + 1 : ℕ) : ℤ) (by rw [hnat]; omega))
  exact FiniteDimensional.of_injective ψ hinj

/-- **Remark 2.7 (`⋂_{n ∈ ℤ} T^{-n}(E) = {0}`)**: for `T = bilateralShiftEquiv 𝕜` and
`E = omegaKer 𝕜 0`, the full bidirectional orbit intersection vanishes. -/
theorem bilateralShiftEquiv_iInf_eq_bot :
    (⨅ (n : ℤ), (omegaKer 𝕜 0).comap (((bilateralShiftEquiv 𝕜 ^ n : (ℕ → 𝕜) ≃L[𝕜] (ℕ → 𝕜)) :
      (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜)) : (ℕ → 𝕜) →ₗ[𝕜] (ℕ → 𝕜))) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [Submodule.mem_iInf] at hx
  refine funext fun j ↦ ?_
  rcases Nat.even_or_odd j with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · have heq : l + l = 2 * l := by omega
    rw [heq]
    exact (bilateralShiftEquiv_zpow_mem_omegaKer_zero 𝕜 x).1 l |>.mp (hx (-(l : ℤ)))
  · exact (bilateralShiftEquiv_zpow_mem_omegaKer_zero 𝕜 x).2 l |>.mp (hx ((l + 1 : ℕ) : ℤ))

end Remark27BilateralShift

end Papers.arxiv_2610_19954
