module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Fransson, A. P. Sowa,
   "Entanglement-Inducing Quantum Markov Processes", arXiv:2609.21438 (v1),
   https://arxiv.org/abs/2609.21438. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21438.SymmetricNorm

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Equality Cases for the Symmetric-Product Norm and Erratum 5

Formalization of the equality-case analysis in Section 5.1 of J. Fransson and A. P. Sowa,
*Entanglement-Inducing Quantum Markov Processes* (`arXiv:2609.21438v1`):
repaired monomial equality characterizations (`‖ψ ⊙ ψ‖² = ‖ψ‖⁴ ↔ ψ = c |n⟩`) on finitely supported
states and on every fixed particle-number subspace $\mathbb{H}_{\mathrm{SP}}^{\odot N}$, together
with the Blaschke inner-function counterexample (Erratum 5) on the full Fock space
$\mathbb{H}^\odot$.
-/

public section

namespace Papers.arxiv_2609_21438

open Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Real Topology

private lemma memℓp_of_summable_norm_sq {x : ℕ+ → ℂ} (hx : Summable fun n : ℕ+ ↦ ‖x n‖ ^ 2) :
    Memℓp x 2 := by
  rw [memℓp_gen_iff (show 0 < (2 : ℝ≥0∞).toReal by norm_num)]; simpa using hx

/-! ### Section 1: Monomial Equality Characterizations -/

/-- **Repaired monomial equality characterization (finite-support states)**:
for finitely supported $\psi \in \mathbb{H}^\odot$, $\|\psi \odot \psi\|^2 = \|\psi\|^4$ iff
$\psi = c |n\rangle$. -/
theorem symProdSqNorm_eq_norm_pow_four_iff_of_finite_support {ψ : FockSpace}
    (hfin : {n : ℕ+ | ψ n ≠ 0}.Finite) :
    (∑' n : ℕ+, ‖dirichletProd ψ ψ n‖ ^ 2) = ‖ψ‖ ^ 4 ↔ ∃ (c : ℂ) (n : ℕ+), ψ = c • ket n := by
  classical
  refine ⟨fun heq ↦ ?_, fun ⟨c, n, h⟩ ↦ h ▸ symProdSqNorm_smul_ket c n⟩
  let S := hfin.toFinset
  by_cases hS : S.card ≤ 1
  · rcases Finset.card_le_one_iff_subset_singleton.mp hS with ⟨n, hn⟩
    refine ⟨ψ n, n, ?_⟩; ext m
    by_cases hmn : m = n
    · subst hmn; simp
    · simp only [lp.coeFn_smul, Pi.smul_apply, ket_apply, hmn, ↓reduceIte, smul_zero]
      by_contra hne; exact hmn (Finset.mem_singleton.mp (hn (hfin.mem_toFinset.mpr hne)))
  · push Not at hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let a := S.max' hne; let c := S.min' hne
    have hca : c < a := lt_of_le_of_ne (Finset.min'_le S a (Finset.max'_mem S hne)) fun hEq ↦ by
      have := Finset.card_le_card (show S ⊆ {a} from fun x hx ↦ Finset.mem_singleton.mpr <|
        le_antisymm (Finset.le_max' S x hx) (hEq ▸ Finset.min'_le S x hx))
      simp at this; omega
    have hsum : Summable fun n : ℕ+ ↦ ‖dirichletProd ψ ψ n‖ ^ 2 :=
      summable_of_ne_finset_zero (s := S.biUnion fun x ↦ S.image fun y ↦ x * y) fun m hm ↦ by
        rw [dirichletProd_eq_tsum_fiber, show (∑' p : MulFiber m, ψ p.1.1 * ψ p.1.2) = 0 from
          (tsum_congr fun p ↦ by
            by_contra hnz
            exact hm <| Finset.mem_biUnion.mpr
              ⟨p.1.1, hfin.mem_toFinset.mpr (left_ne_zero_of_mul hnz),
                Finset.mem_image.mpr
                  ⟨p.1.2, hfin.mem_toFinset.mpr (right_ne_zero_of_mul hnz), p.2⟩⟩).trans
            tsum_zero]
        simp
    have hq : (a : ℚ) / (c : ℚ) ≠ 1 := fun h1 ↦ hca.ne <| PNat.eq <| Nat.cast_injective (R := ℚ) <|
      ((div_eq_one_iff_eq (Nat.cast_ne_zero.mpr c.ne_zero)).mp h1).symm
    have h0 := autoCorr_eq_zero_of_symProdSqNorm_eq ψ hsum heq hq
    rw [autoCorr_eq_tsum, tsum_eq_single (⟨(a, c), rfl⟩ : RatioPair ((a : ℚ) / (c : ℚ)))] at h0
    · exact absurd h0 (mul_ne_zero (star_ne_zero.mpr (hfin.mem_toFinset.mp (Finset.max'_mem S hne)))
        (hfin.mem_toFinset.mp (Finset.min'_mem S hne)))
    · intro ⟨⟨u, v⟩, huv⟩ hne'; by_contra hnz
      have hu : (u : ℕ) ≤ (a : ℕ) := Finset.le_max' S u
        (hfin.mem_toFinset.mpr (star_ne_zero.mp (left_ne_zero_of_mul hnz)))
      have hv : (c : ℕ) ≤ (v : ℕ) := Finset.min'_le S v
        (hfin.mem_toFinset.mpr (right_ne_zero_of_mul hnz))
      have hcross : (u : ℕ) * (c : ℕ) = (a : ℕ) * (v : ℕ) := Nat.cast_injective (R := ℚ) <| by
        field_simp [Nat.cast_ne_zero.mpr c.ne_zero, Nat.cast_ne_zero.mpr v.ne_zero] at huv
        push_cast; linarith
      exact hne' (Subtype.ext (Prod.ext (PNat.eq (by nlinarith [a.pos, c.pos, u.pos, v.pos]))
        (PNat.eq (by nlinarith [a.pos, c.pos, u.pos, v.pos]))))

private noncomputable def truncFock (ψ : FockSpace) (M : ℕ) : FockSpace :=
  ⟨fun n ↦ if (n : ℕ) ≤ M then ψ n else 0,
    memℓp_of_summable_norm_sq <| Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun _ ↦ by split_ifs <;> simp) (fock_summable_norm_sq ψ)⟩

private lemma truncFock_apply (ψ : FockSpace) (M : ℕ) (n : ℕ+) :
    truncFock ψ M n = if (n : ℕ) ≤ M then ψ n else 0 := rfl

private lemma sum_autoCorr_sq_le {N : ℕ} {u v : FockSpace}
    (hu : u ∈ particleSubspace N) (hv : v ∈ particleSubspace N) (Q : Finset ℚ) :
    ∑ q ∈ Q, ‖autoCorr u v q‖ ^ 2 ≤ (Nat.choose (2 * N) N : ℝ) * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have htr_mem : ∀ {ψ}, ψ ∈ particleSubspace N → ∀ K, truncFock ψ K ∈ particleSubspace N :=
    fun h K ↦ (mem_particleSubspace_iff N _).mpr fun n hn ↦ by
      rw [truncFock_apply]; simp [(mem_particleSubspace_iff N _).mp h n hn]
  have htr_l1 : ∀ (ψ : FockSpace) K, Summable fun n : ℕ+ ↦ ‖truncFock ψ K n‖ := fun ψ K ↦
    summable_of_ne_finset_zero (s := pnatIcc K) fun n hn ↦ by
      rw [truncFock_apply]; simp [mem_pnatIcc.not.mp hn]
  have htr_norm : ∀ (ψ : FockSpace) K, ‖truncFock ψ K‖ ^ 2 ≤ ‖ψ‖ ^ 2 := fun ψ K ↦ by
    rw [fock_norm_sq_eq_tsum, fock_norm_sq_eq_tsum]
    exact Summable.tsum_le_tsum (fun n ↦ by
      rw [truncFock_apply]; split_ifs <;> simp)
      (fock_summable_norm_sq _) (fock_summable_norm_sq _)
  have hlim_q : ∀ q, Tendsto (fun K ↦ ‖autoCorr (truncFock u K) (truncFock v K) q‖ ^ 2) atTop
      (𝓝 (‖autoCorr u v q‖ ^ 2)) := fun q ↦ by
    simp_rw [autoCorr_eq_tsum]
    have ht := tendsto_tsum_of_dominated_convergence (summable_autoCorr_norm u v q) (fun p ↦
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max (p.1.1 : ℕ) (p.1.2 : ℕ), fun K hK ↦ by
        have h1 : (p.1.1 : ℕ) ≤ K := le_trans (le_max_left _ _) hK
        have h2 : (p.1.2 : ℕ) ≤ K := le_trans (le_max_right _ _) hK
        change star (u p.1.1) * v p.1.2 = star (truncFock u K p.1.1) * truncFock v K p.1.2
        rw [truncFock_apply, truncFock_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_left_iff.mpr fun h ↦ absurd h2 h]⟩))
      (Eventually.of_forall fun K p ↦ by
        change ‖star (truncFock u K p.1.1) * truncFock v K p.1.2‖ ≤ ‖u p.1.1‖ * ‖v p.1.2‖
        rw [truncFock_apply, truncFock_apply, norm_mul, norm_star]
        have h1 : ‖if (p.1.1 : ℕ) ≤ K then u p.1.1 else 0‖ ≤ ‖u p.1.1‖ := by
          split_ifs <;> simp
        have h2 : ‖if (p.1.2 : ℕ) ≤ K then v p.1.2 else 0‖ ≤ ‖v p.1.2‖ := by
          split_ifs <;> simp
        exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _))
    exact ht.norm.pow 2
  have hlim : Tendsto (fun K ↦ ∑ q ∈ Q, ‖autoCorr (truncFock u K) (truncFock v K) q‖ ^ 2) atTop
      (𝓝 (∑ q ∈ Q, ‖autoCorr u v q‖ ^ 2)) := by
    induction Q using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      simp_rw [Finset.sum_cons]
      exact (hlim_q a).add ih
  refine le_of_tendsto hlim (Eventually.of_forall fun K ↦ ?_)
  obtain ⟨_, hsq, hEq⟩ := autoCorr_identity_l1 (truncFock u K) (truncFock v K)
    (htr_l1 u K) (htr_l1 v K)
  calc ∑ q ∈ Q, ‖autoCorr (truncFock u K) (truncFock v K) q‖ ^ 2
      ≤ ‖symMulFock (htr_mem hu K) (htr_mem hv K)‖ ^ 2 := by
        rw [fock_norm_sq_eq_tsum]
        refine (hsq.sum_le_tsum Q fun _ _ ↦ sq_nonneg _).trans_eq (hEq.symm.trans ?_)
        exact tsum_congr fun n ↦ by rw [symMulFock_apply]
    _ ≤ (Nat.choose (2 * N) N : ℝ) * ‖truncFock u K‖ ^ 2 * ‖truncFock v K‖ ^ 2 :=
        norm_symMulFock_sq_le _ _
    _ ≤ (Nat.choose (2 * N) N : ℝ) * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
        have := mul_le_mul (htr_norm u K) (htr_norm v K) (sq_nonneg _) (sq_nonneg _)
        nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose (2 * N) N)]

private lemma autoCorr_eq_zero_imp_dirichletProd_zero {N : ℕ} {f g : FockSpace}
    (hf : f ∈ particleSubspace N) (hg : g ∈ particleSubspace N)
    (h0 : ∀ q : ℚ, autoCorr f g q = 0) (m : ℕ+) : dirichletProd f g m = 0 := by
  have htr_mem : ∀ {ψ}, ψ ∈ particleSubspace N → ∀ M, truncFock ψ M ∈ particleSubspace N :=
    fun h M ↦ (mem_particleSubspace_iff N _).mpr fun n hn ↦ by
      rw [truncFock_apply]; simp [(mem_particleSubspace_iff N _).mp h n hn]
  have htr_l1 : ∀ (ψ : FockSpace) M, Summable fun n : ℕ+ ↦ ‖truncFock ψ M n‖ := fun ψ M ↦
    summable_of_ne_finset_zero (s := pnatIcc M) fun n hn ↦ by
      rw [truncFock_apply]; simp [mem_pnatIcc.not.mp hn]
  have htr_norm : ∀ (ψ : FockSpace) M, ‖truncFock ψ M‖ ^ 2 ≤ ‖ψ‖ ^ 2 := fun ψ M ↦ by
    rw [fock_norm_sq_eq_tsum, fock_norm_sq_eq_tsum]
    exact Summable.tsum_le_tsum (fun n ↦ by
      rw [truncFock_apply]; split_ifs <;> simp)
      (fock_summable_norm_sq _) (fock_summable_norm_sq _)
  have htr_tail : ∀ ψ : FockSpace, Tendsto (fun M ↦ ‖ψ - truncFock ψ M‖ ^ 2) atTop (𝓝 0) :=
    fun ψ ↦ by
      simp_rw [fock_norm_sq_eq_tsum]
      have hlim := tendsto_tsum_of_dominated_convergence (fock_summable_norm_sq ψ) (fun n ↦
        tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨(n : ℕ), fun M hM ↦ by
          change (0 : ℝ) = ‖(ψ - truncFock ψ M) n‖ ^ 2
          have : (ψ - truncFock ψ M) n = 0 := by
            rw [lp.coeFn_sub, Pi.sub_apply, truncFock_apply]; simp [hM]
          rw [this, norm_zero, zero_pow two_ne_zero]⟩))
        (Eventually.of_forall fun M n ↦ by
          change ‖‖(ψ - truncFock ψ M) n‖ ^ 2‖ ≤ ‖ψ n‖ ^ 2
          rw [lp.coeFn_sub, Pi.sub_apply, truncFock_apply]; split_ifs <;> simp)
      simpa using hlim
  have hM_bound : ∀ M : ℕ, (∑' n : ℕ+, ‖dirichletProd (truncFock f M) (truncFock g M) n‖ ^ 2) ≤
      2 * (Nat.choose (2 * N) N : ℝ) *
        (‖f - truncFock f M‖ ^ 2 * ‖g‖ ^ 2 + ‖f‖ ^ 2 * ‖g - truncFock g M‖ ^ 2) := fun M ↦ by
    obtain ⟨_, hsqM, hEqM⟩ := autoCorr_identity_l1 (truncFock f M) (truncFock g M)
      (htr_l1 f M) (htr_l1 g M)
    rw [hEqM]; refine hsqM.tsum_le_of_sum_le fun Q ↦ ?_
    have hsplit : ∀ q, ‖autoCorr (truncFock f M) (truncFock g M) q‖ ^ 2 ≤
        2 * ‖autoCorr (f - truncFock f M) g q‖ ^ 2 +
          2 * ‖autoCorr (truncFock f M) (g - truncFock g M) q‖ ^ 2 := fun q ↦ by
      have hs : ∀ (u v : FockSpace),
          Summable fun p : RatioPair q ↦ star (u p.1.1) * v p.1.2 :=
        fun u v ↦ Summable.of_norm ((summable_autoCorr_norm u v q).congr fun _ ↦ by simp)
      have hsum3 :
          autoCorr (truncFock f M) (truncFock g M) q +
            (autoCorr (f - truncFock f M) g q +
              autoCorr (truncFock f M) (g - truncFock g M) q) = 0 := by
        let F1 : RatioPair q → ℂ := fun p ↦ star (truncFock f M p.1.1) * truncFock g M p.1.2
        let F2 : RatioPair q → ℂ := fun p ↦ star ((f - truncFock f M) p.1.1) * g p.1.2
        let F3 : RatioPair q → ℂ := fun p ↦ star (truncFock f M p.1.1) * (g - truncFock g M) p.1.2
        have hF2 : F2 = fun p ↦ (star (f p.1.1) - star (truncFock f M p.1.1)) * g p.1.2 := by
          ext p; simp only [F2, lp.coeFn_sub, Pi.sub_apply, star_sub]
        have hF3 : F3 = fun p ↦ star (truncFock f M p.1.1) * (g p.1.2 - truncFock g M p.1.2) := by
          ext p; simp only [F3, lp.coeFn_sub, Pi.sub_apply]
        have hpt : ∀ p, F1 p + (F2 p + F3 p) = star (f p.1.1) * g p.1.2 := fun p ↦ by
          rw [hF2, hF3]; dsimp [F1]; ring
        have hs1 : Summable F1 := hs (truncFock f M) (truncFock g M)
        have hs2 : Summable F2 := hs (f - truncFock f M) g
        have hs3 : Summable F3 := hs (truncFock f M) (g - truncFock g M)
        rw [autoCorr_eq_tsum, autoCorr_eq_tsum, autoCorr_eq_tsum]
        change (∑' p, F1 p) + ((∑' p, F2 p) + (∑' p, F3 p)) = 0
        rw [← hs2.tsum_add hs3, ← hs1.tsum_add (hs2.add hs3), tsum_congr hpt,
          ← autoCorr_eq_tsum, h0 q]
      have heq : autoCorr (truncFock f M) (truncFock g M) q =
          -(autoCorr (f - truncFock f M) g q + autoCorr (truncFock f M) (g - truncFock g M) q) :=
        eq_neg_of_add_eq_zero_left hsum3
      rw [heq, norm_neg]
      nlinarith [norm_add_le (autoCorr (f - truncFock f M) g q)
          (autoCorr (truncFock f M) (g - truncFock g M) q),
        norm_nonneg (autoCorr (f - truncFock f M) g q +
          autoCorr (truncFock f M) (g - truncFock g M) q),
        sq_nonneg (‖autoCorr (f - truncFock f M) g q‖ -
          ‖autoCorr (truncFock f M) (g - truncFock g M) q‖)]
    have h1 := sum_autoCorr_sq_le ((particleSubspace N).sub_mem hf (htr_mem hf M)) hg Q
    have h2 := sum_autoCorr_sq_le (htr_mem hf M) ((particleSubspace N).sub_mem hg (htr_mem hg M)) Q
    have h3 : ‖truncFock f M‖ ^ 2 * ‖g - truncFock g M‖ ^ 2 ≤ ‖f‖ ^ 2 * ‖g - truncFock g M‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (htr_norm f M) (sq_nonneg _)
    have hN0 : (0 : ℝ) ≤ (Nat.choose (2 * N) N : ℝ) := Nat.cast_nonneg _
    calc ∑ q ∈ Q, ‖autoCorr (truncFock f M) (truncFock g M) q‖ ^ 2
        ≤ ∑ q ∈ Q, (2 * ‖autoCorr (f - truncFock f M) g q‖ ^ 2 +
            2 * ‖autoCorr (truncFock f M) (g - truncFock g M) q‖ ^ 2) :=
          Finset.sum_le_sum fun q _ ↦ hsplit q
      _ = 2 * (∑ q ∈ Q, ‖autoCorr (f - truncFock f M) g q‖ ^ 2) +
            2 * (∑ q ∈ Q, ‖autoCorr (truncFock f M) (g - truncFock g M) q‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * ((Nat.choose (2 * N) N : ℝ) * ‖f - truncFock f M‖ ^ 2 * ‖g‖ ^ 2) +
            2 * ((Nat.choose (2 * N) N : ℝ) * ‖truncFock f M‖ ^ 2 * ‖g - truncFock g M‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
            (mul_le_mul_of_nonneg_left h2 (by norm_num))
      _ ≤ 2 * (Nat.choose (2 * N) N : ℝ) *
            (‖f - truncFock f M‖ ^ 2 * ‖g‖ ^ 2 + ‖f‖ ^ 2 * ‖g - truncFock g M‖ ^ 2) := by
          nlinarith
  have hle_zero : ‖dirichletProd f g m‖ ^ 2 ≤ 0 := by
    have hlim0 : Tendsto (fun M ↦ 2 * (Nat.choose (2 * N) N : ℝ) *
        (‖f - truncFock f M‖ ^ 2 * ‖g‖ ^ 2 + ‖f‖ ^ 2 * ‖g - truncFock g M‖ ^ 2)) atTop (𝓝 0) := by
      simpa using (((htr_tail f).mul tendsto_const_nhds).add
        (tendsto_const_nhds.mul (htr_tail g))).const_mul (2 * (Nat.choose (2 * N) N : ℝ))
    refine ge_of_tendsto hlim0 (eventually_atTop.mpr ⟨(m : ℕ), fun M hM ↦ ?_⟩)
    have heq_m : dirichletProd (truncFock f M) (truncFock g M) m = dirichletProd f g m := by
      rw [dirichletProd_eq_tsum_fiber, dirichletProd_eq_tsum_fiber]
      refine tsum_congr fun p ↦ ?_
      have h1 : (p.1.1 : ℕ) ≤ M :=
        (Nat.le_of_dvd m.pos ⟨p.1.2, (congrArg PNat.val p.2).symm⟩).trans hM
      have h2 : (p.1.2 : ℕ) ≤ M :=
        (Nat.le_of_dvd m.pos ⟨p.1.1, by rw [mul_comm]; exact (congrArg PNat.val p.2).symm⟩).trans hM
      rw [truncFock_apply, truncFock_apply]; simp [h1, h2]
    exact (heq_m ▸ (autoCorr_identity_l1 _ _ (htr_l1 f M) (htr_l1 g M)).1.le_tsum m
      fun _ _ ↦ sq_nonneg _).trans (hM_bound M)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle_zero (sq_nonneg _)))

/-- **Repaired monomial equality characterization (fixed particle-number subspaces)**:
for $\psi \in \mathbb{H}_{\mathrm{SP}}^{\odot N}$, $\|\psi \odot \psi\|^2 = \|\psi\|^4$ iff
$\psi = c |n\rangle$. -/
theorem symProdSqNorm_eq_norm_pow_four_iff_of_particleSubspace {N : ℕ} {ψ : FockSpace}
    (hψ : ψ ∈ particleSubspace N) :
    (∑' n : ℕ+, ‖dirichletProd ψ ψ n‖ ^ 2) = ‖ψ‖ ^ 4 ↔ ∃ (c : ℂ) (n : ℕ+), ψ = c • ket n := by
  classical
  refine ⟨fun heq ↦ ?_, fun ⟨c, n, h⟩ ↦ h ▸ symProdSqNorm_smul_ket c n⟩
  by_cases hmon : ∃ n : ℕ+, ∀ m : ℕ+, ψ m ≠ 0 → m = n
  · obtain ⟨n, hn⟩ := hmon; refine ⟨ψ n, n, ?_⟩; ext m
    by_cases hmn : m = n
    · subst hmn; simp
    · simp only [lp.coeFn_smul, Pi.smul_apply, ket_apply, hmn, ↓reduceIte, smul_zero]
      by_contra hne; exact hmn (hn m hne)
  · exfalso
    have htwo : ∃ n₁ n₂ : ℕ+, ψ n₁ ≠ 0 ∧ ψ n₂ ≠ 0 ∧ n₁ ≠ n₂ := by
      by_cases hex1 : ∃ n₁ : ℕ+, ψ n₁ ≠ 0
      · obtain ⟨n₁, hn₁⟩ := hex1; by_contra hno; push Not at hno
        exact hmon ⟨n₁, fun m hm ↦ (hno n₁ m hn₁ hm).symm⟩
      · push Not at hex1; exact False.elim (hmon ⟨1, fun m hm ↦ absurd (hex1 m) hm⟩)
    obtain ⟨n₁, n₂, hn₁, hn₂, hne⟩ := htwo
    obtain ⟨p, hp0⟩ := DFunLike.ne_iff.mp fun hf ↦
      hne (PNat.eq (Nat.factorization_inj n₁.ne_zero n₂.ne_zero hf))
    have hvp_le : ∀ n : ℕ+, ψ n ≠ 0 → (n : ℕ).factorization p ≤ N := fun n hn ↦ by
      have hom : omegaTotal n = N := by
        by_contra hneN; exact hn ((mem_particleSubspace_iff N ψ).mp hψ n hneN)
      rw [← hom, omegaTotal_eq_sum_factorization]
      by_cases hpm : p ∈ (n : ℕ).primeFactors
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hpm
      · rw [Finsupp.notMem_support_iff.mp (Nat.support_factorization (n : ℕ) ▸ hpm)]
        exact Nat.zero_le _
    let K := (Finset.range (N + 1)).filter fun k ↦
      ∃ n : ℕ+, ψ n ≠ 0 ∧ (n : ℕ).factorization p = k
    have hk₁ : (n₁ : ℕ).factorization p ∈ K := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hvp_le n₁ hn₁)), ⟨n₁, hn₁, rfl⟩⟩
    have hk₂ : (n₂ : ℕ).factorization p ∈ K := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hvp_le n₂ hn₂)), ⟨n₂, hn₂, rfl⟩⟩
    have hKne : K.Nonempty := ⟨_, hk₁⟩; let kmin := K.min' hKne; let kmax := K.max' hKne
    have hlt : kmin < kmax := lt_of_le_of_ne (Finset.min'_le K kmax (Finset.max'_mem K hKne))
      fun hEq ↦ by
        have hle1 := Finset.le_max' K _ hk₁; have hge1 : kmax ≤ (n₁ : ℕ).factorization p :=
          hEq ▸ Finset.min'_le K _ hk₁
        have hle2 := Finset.le_max' K _ hk₂; have hge2 : kmax ≤ (n₂ : ℕ).factorization p :=
          hEq ▸ Finset.min'_le K _ hk₂
        exact hp0 (by omega)
    let slice : ℕ → FockSpace := fun k ↦ ⟨fun n ↦ if (n : ℕ).factorization p = k then ψ n else 0,
      memℓp_of_summable_norm_sq <| Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
        (fun _ ↦ by split_ifs <;> simp) (fock_summable_norm_sq ψ)⟩
    have hsl_apply : ∀ k n, slice k n = if (n : ℕ).factorization p = k then ψ n else 0 :=
      fun _ _ ↦ rfl
    have hsl_mem : ∀ k, slice k ∈ particleSubspace N := fun k ↦
      (mem_particleSubspace_iff N _).mpr fun n hn ↦ by
        rw [hsl_apply]; simp [(mem_particleSubspace_iff N ψ).mp hψ n hn]
    have hfg0 : ∀ q : ℚ, autoCorr (slice kmax) (slice kmin) q = 0 := fun q ↦ by
      by_cases hex : ∃ p0 : RatioPair q, (p0.1.1 : ℕ).factorization p = kmax ∧
          (p0.1.2 : ℕ).factorization p = kmin
      · obtain ⟨⟨⟨a₀, c₀⟩, hq₀⟩, ha₀p, hc₀p⟩ := hex
        have hq1 : q ≠ 1 := fun h1 ↦ by
          have hq1' : ((a₀ : ℕ) : ℚ) / ((c₀ : ℕ) : ℚ) = 1 := hq₀.trans h1
          have hPN : a₀ = c₀ := PNat.eq (Nat.cast_injective (R := ℚ)
            ((div_eq_one_iff_eq (Nat.cast_ne_zero.mpr c₀.ne_zero)).mp hq1'))
          have ha_val : (a₀ : ℕ).factorization p = kmax := ha₀p
          have hc_val : (c₀ : ℕ).factorization p = kmin := hc₀p
          rw [hPN] at ha_val
          exact hlt.ne (hc_val.symm.trans ha_val)
        have hsum_dp : Summable fun n : ℕ+ ↦ ‖dirichletProd ψ ψ n‖ ^ 2 :=
          (fock_summable_norm_sq (symMulFock hψ hψ)).congr fun n ↦ by rw [symMulFock_apply]
        have hψ0 := autoCorr_eq_zero_of_symProdSqNorm_eq ψ hsum_dp heq hq1
        rw [autoCorr_eq_tsum] at hψ0 ⊢; refine (tsum_congr fun ⟨⟨a, c⟩, hac⟩ ↦ ?_).trans hψ0
        by_cases hnz : ψ a ≠ 0 ∧ ψ c ≠ 0
        · have haK : (a : ℕ).factorization p ∈ K := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hvp_le a hnz.1)), ⟨a, hnz.1, rfl⟩⟩
          have hcK : (c : ℕ).factorization p ∈ K := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hvp_le c hnz.2)), ⟨c, hnz.2, rfl⟩⟩
          have hcross : (a : ℕ) * (c₀ : ℕ) = (a₀ : ℕ) * (c : ℕ) := Nat.cast_injective (R := ℚ) <| by
            have := hac.trans hq₀.symm
            field_simp [Nat.cast_ne_zero.mpr c.ne_zero, Nat.cast_ne_zero.mpr c₀.ne_zero] at this
            push_cast; linarith
          have hfp := congrArg (fun m : ℕ ↦ m.factorization p) hcross
          simp only [Nat.factorization_mul a.ne_zero c₀.ne_zero,
            Nat.factorization_mul a₀.ne_zero c.ne_zero, Finsupp.coe_add, Pi.add_apply,
            ha₀p, hc₀p] at hfp
          have h1 := Finset.le_max' K _ haK; have h2 := Finset.min'_le K _ hcK
          rw [hsl_apply, hsl_apply]
          simp [show (a : ℕ).factorization p = kmax by omega,
            show (c : ℕ).factorization p = kmin by omega]
        · rw [hsl_apply, hsl_apply]
          rcases not_and_or.mp hnz with h0 | h0
          · have h0' : ψ a = 0 := not_not.mp h0
            simp [h0']
          · have h0' : ψ c = 0 := not_not.mp h0
            simp [h0']
      · rw [autoCorr_eq_tsum]; refine (tsum_congr fun p0 ↦ ?_).trans tsum_zero
        push Not at hex; by_cases h1 : (p0.1.1 : ℕ).factorization p = kmax
        · rw [hsl_apply, hsl_apply]; simp [hex p0 h1]
        · rw [hsl_apply, hsl_apply]; simp [h1]
    obtain ⟨_, ⟨a₁, ha₁, ha₁p⟩⟩ := Finset.mem_filter.mp (Finset.max'_mem K hKne)
    obtain ⟨_, ⟨c₁, hc₁, hc₁p⟩⟩ := Finset.mem_filter.mp (Finset.min'_mem K hKne)
    have hex_f : ∃ n : ℕ, ∃ hn : 0 < n, slice kmax (⟨n, hn⟩ : ℕ+) ≠ 0 :=
      ⟨a₁, a₁.pos, by
        have hp' : slice kmax a₁ ≠ 0 := by
          rw [hsl_apply, ha₁p]; exact fun h ↦ ha₁ (by simpa [kmax] using h)
        exact hp'⟩
    have hex_g : ∃ n : ℕ, ∃ hn : 0 < n, slice kmin (⟨n, hn⟩ : ℕ+) ≠ 0 :=
      ⟨c₁, c₁.pos, by
        have hp' : slice kmin c₁ ≠ 0 := by
          rw [hsl_apply, hc₁p]; exact fun h ↦ hc₁ (by simpa [kmin] using h)
        exact hp'⟩
    let a₀ : ℕ+ := ⟨Nat.find hex_f, (Nat.find_spec hex_f).1⟩
    let c₀ : ℕ+ := ⟨Nat.find hex_g, (Nat.find_spec hex_g).1⟩
    have hprod_ne : dirichletProd (slice kmax) (slice kmin) (a₀ * c₀) ≠ 0 := by
      rw [dirichletProd_eq_tsum_fiber, tsum_eq_single (⟨(a₀, c₀), rfl⟩ : MulFiber (a₀ * c₀))]
      · exact mul_ne_zero (Nat.find_spec hex_f).2 (Nat.find_spec hex_g).2
      · intro ⟨⟨u, v⟩, huv⟩ hne'; by_contra hnz
        have ha_le : (a₀ : ℕ) ≤ (u : ℕ) := Nat.find_min' hex_f ⟨u.pos, left_ne_zero_of_mul hnz⟩
        have hc_le : (c₀ : ℕ) ≤ (v : ℕ) := Nat.find_min' hex_g ⟨v.pos, right_ne_zero_of_mul hnz⟩
        have hmul : (u : ℕ) * (v : ℕ) = (a₀ : ℕ) * (c₀ : ℕ) := congrArg PNat.val huv
        exact hne' (Subtype.ext (Prod.ext (PNat.eq (by nlinarith [a₀.pos, c₀.pos, u.pos, v.pos]))
          (PNat.eq (by nlinarith [a₀.pos, c₀.pos, u.pos, v.pos]))))
    exact hprod_ne (autoCorr_eq_zero_imp_dirichletProd_zero (hsl_mem kmax) (hsl_mem kmin) hfg0 _)

/-! ### Section 2: Erratum 5 — Blaschke Inner-Function Counterexample -/

private noncomputable def blaschkeCoeff : ℕ → ℝ
  | 0 => -(1 / 2)
  | k + 1 => 3 / 2 ^ (k + 2)

private def pow2 (k : ℕ) : ℕ+ := ⟨2 ^ k, pow_pos two_pos k⟩

private lemma pow2_inj : Function.Injective pow2 := fun _ _ h ↦
  Nat.pow_right_injective le_rfl (congrArg PNat.val h)

private noncomputable def blaschkeSeq (n : ℕ+) : ℂ :=
  if (n : ℕ) = 2 ^ Nat.log 2 (n : ℕ) then (blaschkeCoeff (Nat.log 2 (n : ℕ)) : ℂ) else 0

private lemma blaschkeSeq_pow2 (k : ℕ) : blaschkeSeq (pow2 k) = (blaschkeCoeff k : ℂ) := by
  simp [blaschkeSeq, pow2, Nat.log_pow one_lt_two k]

private lemma norm_blaschkeSeq_summable : Summable fun n : ℕ+ ↦ ‖blaschkeSeq n‖ := by
  rw [← pow2_inj.summable_iff fun n hn ↦ by
    simp only [Set.mem_range, not_exists] at hn
    simp [blaschkeSeq, show (n : ℕ) ≠ 2 ^ Nat.log 2 (n : ℕ) from fun h ↦ hn _ (PNat.eq h.symm)]]
  refine (summable_nat_add_iff 1).mp <|
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_left (3 / 4 : ℝ)).congr fun k ↦ ?_
  change (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k = ‖blaschkeSeq (pow2 (k + 1))‖
  rw [blaschkeSeq_pow2, Complex.norm_real,
    Real.norm_of_nonneg (by unfold blaschkeCoeff; positivity), blaschkeCoeff, pow_add]
  rw [show (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ by rw [one_div, inv_pow]]
  have hp2 : (2 : ℝ) ^ (2 : ℕ) = 4 := by norm_num
  rw [hp2]; field_simp

/-- Explicit Blaschke state $\psi_B = -\frac{1}{2}|1\rangle + \sum_{k=1}^\infty
\frac{3}{2^{k+1}}|2^k\rangle \in \mathbb{H}^\odot$ (Erratum 5). -/
noncomputable def blaschkeState : FockSpace :=
  ⟨blaschkeSeq, memℓp_of_summable_norm_sq <| Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun n ↦ by
      have hle : ‖blaschkeSeq n‖ ≤ 1 := by
        dsimp only [blaschkeSeq]; split_ifs
        · rw [Complex.norm_real]; rcases h : Nat.log 2 (n : ℕ) with _ | k
          · simp [blaschkeCoeff]; norm_num
          · rw [Real.norm_of_nonneg (by unfold blaschkeCoeff; positivity), blaschkeCoeff,
              div_le_one (by positivity)]
            have : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
              rw [pow_add]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
            linarith
        · norm_num
      nlinarith [norm_nonneg (blaschkeSeq n)]) norm_blaschkeSeq_summable⟩

private lemma blaschkeState_apply (n : ℕ+) : blaschkeState n = blaschkeSeq n := rfl

/-- The Blaschke state has unit norm: $\|\psi_B\| = 1$. -/
theorem norm_blaschkeState : ‖blaschkeState‖ = 1 := by
  have hsq : ‖blaschkeState‖ ^ 2 = 1 := by
    have hpow_supp : (Function.support fun n : ℕ+ ↦ ‖blaschkeState n‖ ^ 2) ⊆ Set.range pow2 := by
      intro n hn
      have hne : blaschkeState n ≠ 0 := fun h0 ↦ hn (by simp [h0])
      have h' : (n : ℕ) = 2 ^ Nat.log 2 (n : ℕ) := by
        by_contra h; exact hne (by rw [blaschkeState_apply]; simp [blaschkeSeq, h])
      exact ⟨Nat.log 2 (n : ℕ), PNat.eq h'.symm⟩
    rw [fock_norm_sq_eq_tsum, ← pow2_inj.tsum_eq hpow_supp]
    have hgeom : HasSum (fun k : ℕ ↦ ‖blaschkeState (pow2 (k + 1))‖ ^ 2) (3 / 4 : ℝ) := by
      have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).mul_left
        (9 / 16 : ℝ)
      rw [show (9 / 16 : ℝ) * (1 - 1 / 4)⁻¹ = 3 / 4 by norm_num] at h
      exact h.congr_fun fun k ↦ by
        rw [blaschkeState_apply, blaschkeSeq_pow2, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          blaschkeCoeff, div_pow, pow_add, show ((2 : ℝ) ^ k * (2 : ℝ) ^ 2) ^ 2 =
            16 * (4 : ℝ) ^ k by rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num; ring,
          show (1 / 4 : ℝ) ^ k = ((4 : ℝ) ^ k)⁻¹ by rw [one_div, inv_pow]]
        field_simp; ring
    have h0 : ‖blaschkeState (pow2 0)‖ ^ 2 = 1 / 4 := by
      rw [blaschkeState_apply, blaschkeSeq_pow2]; simp [blaschkeCoeff]; norm_num
    have heq0 : (∑' k : ℕ, ‖blaschkeState (pow2 k)‖ ^ 2) =
        ‖blaschkeState (pow2 0)‖ ^ 2 + ∑' k : ℕ, ‖blaschkeState (pow2 (k + 1))‖ ^ 2 :=
      Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mp hgeom.summable)
    rw [heq0, h0, hgeom.tsum_eq]; norm_num
  nlinarith [norm_nonneg blaschkeState]

/-- The Blaschke state satisfies $\|\psi_B \odot \psi_B\|^2 = 1$. -/
theorem symProdSqNorm_blaschkeState :
    (∑' n : ℕ+, ‖dirichletProd blaschkeState blaschkeState n‖ ^ 2) = 1 := by
  obtain ⟨_, _, hEq⟩ := autoCorr_identity_l1 blaschkeState blaschkeState
    norm_blaschkeSeq_summable norm_blaschkeSeq_summable
  have hpow2 : ∀ n : ℕ+, blaschkeState n ≠ 0 → (n : ℕ) = 2 ^ Nat.log 2 (n : ℕ) := fun n hn ↦ by
    by_contra h; exact hn (by rw [blaschkeState_apply]; simp [blaschkeSeq, h])
  have hpos_pow : ∀ m : ℕ, 1 ≤ m → autoCorr blaschkeState blaschkeState ((2 : ℚ) ^ m) = 0 :=
    fun m hm ↦ by
      let emb : ℕ → RatioPair ((2 : ℚ) ^ m) := fun k ↦ ⟨(pow2 (k + m), pow2 k), by
        change ((2 ^ (k + m) : ℕ) : ℚ) / ((2 ^ k : ℕ) : ℚ) = (2 : ℚ) ^ m
        push_cast; rw [pow_add, mul_div_cancel_left₀ _ (by positivity)]⟩
      have hinj : Function.Injective emb := fun _ _ h ↦
        Nat.pow_right_injective le_rfl (congrArg (fun p : RatioPair _ ↦ (p.1.2 : ℕ)) h)
      rw [autoCorr_eq_tsum, ← hinj.tsum_eq fun ⟨⟨a, c⟩, hac⟩ hnz ↦ by
        have ha := hpow2 a (star_ne_zero.mp (left_ne_zero_of_mul hnz))
        have hc := hpow2 c (right_ne_zero_of_mul hnz)
        have hac' : ((a : ℕ) : ℚ) / ((c : ℕ) : ℚ) = (2 : ℚ) ^ m := hac
        have hd : ((a : ℕ) : ℚ) = (2 : ℚ) ^ m * ((c : ℕ) : ℚ) :=
          (div_eq_iff (Nat.cast_ne_zero.mpr c.ne_zero)).mp hac'
        have hnat : (a : ℕ) = (c : ℕ) * 2 ^ m := Nat.cast_injective (R := ℚ) <| by
          rw [hd]; push_cast; ring
        have hcross : 2 ^ Nat.log 2 (a : ℕ) = 2 ^ (Nat.log 2 (c : ℕ) + m) := by
          calc 2 ^ Nat.log 2 (a : ℕ) = (a : ℕ) := ha.symm
            _ = (c : ℕ) * 2 ^ m := hnat
            _ = 2 ^ Nat.log 2 (c : ℕ) * 2 ^ m := congrArg (· * 2 ^ m) hc
            _ = 2 ^ (Nat.log 2 (c : ℕ) + m) := (pow_add 2 _ _).symm
        have hlog : Nat.log 2 (a : ℕ) = Nat.log 2 (c : ℕ) + m :=
          Nat.pow_right_injective le_rfl hcross
        have hfst : (emb (Nat.log 2 (c : ℕ))).1.1 = a :=
          PNat.eq (by change 2 ^ (Nat.log 2 (c : ℕ) + m) = (a : ℕ); rw [← hlog, ← ha])
        have hsnd : (emb (Nat.log 2 (c : ℕ))).1.2 = c :=
          PNat.eq (by change 2 ^ Nat.log 2 (c : ℕ) = (c : ℕ); exact hc.symm)
        exact ⟨Nat.log 2 (c : ℕ), Subtype.ext (Prod.ext hfst hsnd)⟩]
      have hreal : ∀ k : ℕ, star (blaschkeState (emb k).1.1) * blaschkeState (emb k).1.2 =
          ((blaschkeCoeff (k + m) * blaschkeCoeff k : ℝ) : ℂ) := fun k ↦ by
        rw [blaschkeState_apply, blaschkeState_apply]
        change star (blaschkeSeq (pow2 (k + m))) * blaschkeSeq (pow2 k) = _
        rw [blaschkeSeq_pow2, blaschkeSeq_pow2, Complex.star_def, Complex.conj_ofReal,
          Complex.ofReal_mul]
      simp_rw [hreal, ← Complex.ofReal_tsum]; rw [Complex.ofReal_eq_zero]
      have htail : HasSum (fun k : ℕ ↦ blaschkeCoeff (k + 1 + m) * blaschkeCoeff (k + 1))
          (3 / (2 : ℝ) ^ (m + 2)) := by
        have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num)).mul_left (9 / (2 : ℝ) ^ (m + 4))
        rw [show (9 / (2 : ℝ) ^ (m + 4)) * (1 - 1 / 4)⁻¹ = 3 / (2 : ℝ) ^ (m + 2) by
          rw [show (2 : ℝ) ^ (m + 4) = 4 * (2 : ℝ) ^ (m + 2) by ring]; field_simp; ring] at h
        exact h.congr_fun fun k ↦ by
          rw [show k + 1 + m = (k + m) + 1 by omega, blaschkeCoeff, blaschkeCoeff,
            show k + m + 2 = (m + 2) + k by omega, pow_add, pow_add,
            show (2 : ℝ) ^ (m + 4) = 4 * (2 : ℝ) ^ (m + 2) by ring, div_pow, one_pow,
            show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num]; ring
      rcases m with _ | m'; · omega
      have htail' : Summable fun k : ℕ ↦ blaschkeCoeff (k + (m' + 1)) * blaschkeCoeff k :=
        (summable_nat_add_iff 1).mp
          (htail.summable.congr fun k ↦ by
            rw [show k + 1 + (m' + 1) = (k + 1) + (m' + 1) by omega])
      have hsum0 : (∑' k : ℕ, blaschkeCoeff (k + (m' + 1)) * blaschkeCoeff k) =
          blaschkeCoeff (m' + 1) * blaschkeCoeff 0 +
            ∑' k : ℕ, blaschkeCoeff (k + 1 + (m' + 1)) * blaschkeCoeff (k + 1) := by
        simpa [add_assoc, add_left_comm, add_comm] using Summable.tsum_eq_zero_add htail'
      rw [hsum0, htail.tsum_eq]; unfold blaschkeCoeff; rw [pow_succ]; ring
  have hvan : ∀ q : ℚ, q ≠ 1 → autoCorr blaschkeState blaschkeState q = 0 := fun q hq ↦ by
    by_cases hex : ∃ p0 : RatioPair q, blaschkeState p0.1.1 ≠ 0 ∧ blaschkeState p0.1.2 ≠ 0
    · obtain ⟨⟨⟨a, c⟩, hac⟩, ha0, hc0⟩ := hex
      set ea := Nat.log 2 (a : ℕ); set ec := Nat.log 2 (c : ℕ)
      have ha : (a : ℕ) = 2 ^ ea := hpow2 a ha0
      have hc : (c : ℕ) = 2 ^ ec := hpow2 c hc0
      rcases lt_trichotomy ec ea with hlt | heq | hgt
      · have hqpow : q = (2 : ℚ) ^ (ea - ec) := by
          rw [← hac, ha, hc, div_eq_iff (by positivity), Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
            ← pow_add, Nat.sub_add_cancel hlt.le]
        exact hqpow ▸ hpos_pow _ (by omega)
      · exact absurd (by rw [← hac, ha, hc, heq, div_self (by positivity)]) hq
      · let sw : RatioPair q ≃ RatioPair q⁻¹ :=
          { toFun := fun ⟨⟨u, v⟩, h⟩ ↦ ⟨(v, u), by rw [← h, inv_div]⟩
            invFun := fun ⟨⟨u, v⟩, h⟩ ↦ ⟨(v, u), by rw [← inv_inv q, ← h, inv_div]⟩
            left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
        have hconj : autoCorr blaschkeState blaschkeState q =
            star (autoCorr blaschkeState blaschkeState q⁻¹) := by
          rw [autoCorr_eq_tsum, autoCorr_eq_tsum, ← sw.tsum_eq, Complex.star_def, Complex.conj_tsum]
          exact tsum_congr fun _ ↦ by dsimp [sw]; simp [mul_comm]
        have hqpow : q⁻¹ = (2 : ℚ) ^ (ec - ea) := by
          rw [← hac, inv_div, ha, hc, div_eq_iff (by positivity), Nat.cast_pow, Nat.cast_pow,
            Nat.cast_ofNat, ← pow_add, Nat.sub_add_cancel hgt.le]
        rw [hconj, hqpow, hpos_pow _ (by omega), star_zero]
    · rw [autoCorr_eq_tsum]; refine (tsum_congr fun p0 ↦ ?_).trans tsum_zero
      push Not at hex; by_cases h1 : blaschkeState p0.1.1 = 0
      · simp [h1]
      · simp [hex p0 h1]
  rw [hEq, tsum_eq_single (1 : ℚ) (fun q hq ↦ by simp [hvan q hq]), autoCorr_self_one,
    norm_blaschkeState]; norm_num

/-- **Erratum 5**: on the full Fock space $\mathbb{H}^\odot$, equality
$\|\psi \odot \psi\|^2 = \|\psi\|^4$ does NOT force $\psi$ to be a monomial; the Blaschke
state $\psi_B$ achieves equality with $\|\psi_B\| = 1$ yet is not a scalar multiple of any ket. -/
theorem erratum_blaschke_nonmonomial_equality :
    ‖blaschkeState‖ = 1 ∧
      (∑' n : ℕ+, ‖dirichletProd blaschkeState blaschkeState n‖ ^ 2) = ‖blaschkeState‖ ^ 4 ∧
      ∀ (c : ℂ) (n : ℕ+), blaschkeState ≠ c • ket n := by
  refine ⟨norm_blaschkeState, by rw [symProdSqNorm_blaschkeState, norm_blaschkeState]; norm_num,
    fun c n hEq ↦ ?_⟩
  have h1 : blaschkeSeq (pow2 0) = c * ket n (pow2 0) :=
    congrArg (fun ψ : FockSpace ↦ ψ 1) hEq
  have h2 : blaschkeSeq (pow2 1) = c * ket n (pow2 1) :=
    congrArg (fun ψ : FockSpace ↦ ψ (pow2 1)) hEq
  rw [blaschkeSeq_pow2, ket_apply] at h1 h2
  by_cases hn1 : pow2 0 = n
  · subst hn1; simp [pow2, blaschkeCoeff] at h2
  · simp [hn1, blaschkeCoeff] at h1

end Papers.arxiv_2609_21438
