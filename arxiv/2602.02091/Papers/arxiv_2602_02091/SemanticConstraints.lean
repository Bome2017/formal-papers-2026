module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dudenhefner, "Mechanized
   Undecidability of Higher-order beta-Matching (Extended Version)", arXiv:2602.02091,
   https://arxiv.org/abs/2602.02091. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02091.SemanticGadgets

/-!
# Semantic Constraints (`lem:Q_ssts_sem`, `lem:R_ssts_sem`, `lem:ssts_to_constr`)

This module formalizes the core semantic lemmas of Section 3.3 of `arXiv:2602.02091`:
Lemma `lem:Q_ssts_sem` (word rewriting soundness from $\mathcal{Q}_m$), Lemma `lem:R_ssts_sem`
(word expansion and $0$-initialization soundness from $\mathcal{R}_1$), the parametric
completeness builders `buildQ_of_rewrites` and `buildR_of_q`, and the combined characterization
Lemma `lem:ssts_to_constr`.

## Main results

* `Papers.arxiv_2602_02091.q_ssts_sem`: Lemma `lem:Q_ssts_sem`.
* `Papers.arxiv_2602_02091.r_ssts_sem_gen`, `r_ssts_sem`: Lemma `lem:R_ssts_sem`.
* `Papers.arxiv_2602_02091.buildQ_of_rewrites`, `buildR_of_q`: completeness builders typed
  parametrically over arbitrary base type `α : STy`.
* `Papers.arxiv_2602_02091.ssts01_iff_constraints`: Lemma `lem:ssts_to_constr`.
-/

public section

namespace Papers.arxiv_2602_02091

open Cslib Cslib.LambdaCalculus.LocallyNameless
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open Cslib.LambdaCalculus.LocallyNameless.Stlc
open scoped Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

/-! ### Helper Lemmas for `substSG` Evaluation -/

private lemma betaEq_trans_steps_l' {A B C : LTerm} (h1 : BetaSteps A B) (h2 : BetaEq A C) :
    BetaEq B C :=
  Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (betaSteps_to_betaEq h1)) h2

private lemma betaEq_trans_steps_r' {A B C : LTerm} (h1 : BetaEq A B) (h2 : BetaSteps B C) :
    BetaEq A C :=
  Relation.EqvGen.trans _ _ _ h1 (betaSteps_to_betaEq h2)

/-- Symbol produced by `G_{j+1}^t π_⊤`: `1` if `t = j+1`, `0` if `t = j+2`, `•` otherwise. -/
@[expose] def posSym (K j t : ℕ) : ℕ :=
  if t = j + 1 then 1 else if t = j + 2 then 0 else symBullet K

theorem posSym_lt {K : ℕ} (hK : 1 ≤ K) (j t : ℕ) : posSym K j t < K + 5 := by
  have hs := sym_order K
  unfold posSym; split_ifs <;> omega

theorem posSym_zero (K j : ℕ) : posSym K j 0 = symBullet K := by simp [posSym]

theorem posSym_hit_one {K j t : ℕ} (h : t = j + 1) : posSym K j t = 1 := by simp [posSym, h]

theorem posSym_hit_zero {K j t : ℕ} (h : t = j + 2) : posSym K j t = 0 := by
  simp [posSym, h]

theorem posSym_bullet {K j t : ℕ} (h1 : t ≠ j + 1) (h2 : t ≠ j + 2) :
    posSym K j t = symBullet K := by
  simp [posSym, h1, h2]

theorem termGij_app_top_betaSteps {K : ℕ} (hK : 1 ≤ K) (j t : ℕ) :
    BetaSteps (.app (termGij K j t) (pi K (symTop K))) (pi K (posSym K j t)) := by
  have hs := sym_order K
  by_cases h1 : t = j + 1
  · rw [termGij_eq_one h1, posSym_hit_one h1]; exact delta_pi_top_betaSteps (by omega)
  · by_cases h2 : t = j + 2
    · rw [termGij_eq_zero h2, posSym_hit_zero h2]; exact delta_pi_top_betaSteps (by omega)
    · rw [termGij_eq_bullet h1 h2, posSym_bullet h1 h2]; exact delta_pi_top_betaSteps (by omega)

private lemma substSG_eta_p_app_top {R : SSTS} {K m j t : ℕ} (hK : maxSymbol R ≤ K) (hj : j < m) :
    BetaSteps (.app (substSG R K m t (Term.abs (.app (fvar (varP j)) (.bvar 0))))
      (pi K (symTop K))) (pi K (posSym K j t)) := by
  have hK1 : 1 ≤ K := le_trans (maxSymbol_pos R) hK
  have hs := sym_order K
  have hb0 : substSG R K m t (.bvar 0) = .bvar 0 := applyEnv_bvar _ _
  simp only [substSG_abs, substSG_app, substSG_p hK hj, hb0]
  have hδ_lc := termGij_lc hK1 j t
  have h_eta_lc : (Term.abs (.app (termGij K j t) (.bvar 0))).LC :=
    LC.abs ∅ _ fun w _ ↦ by
      simpa [open', openRec_app, openRec_bvar, open_lc 0 (fvar w) _ hδ_lc] using
        LC.app hδ_lc (LC.fvar w)
  have hs1 : BetaStep (.app (Term.abs (.app (termGij K j t) (.bvar 0))) (pi K (symTop K)))
      (.app (termGij K j t) (pi K (symTop K))) := by
    have hb := Xi.base (Beta.beta h_eta_lc (pi_lc (K := K) (i := symTop K) (by omega)))
    simpa [open', openRec_app, openRec_bvar, open_lc 0 _ _ hδ_lc] using hb
  exact Relation.ReflTransGen.head hs1 (termGij_app_top_betaSteps hK1 j t)

private lemma envSG_eq_zero_of_gt {R : SSTS} {K m t : ℕ} (ht : m + 1 < t) :
    envSG R K m t = envSG R K m 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [envSG_succ, envSG_succ,
      termGij_eq_bullet (by omega) (by omega),
      termGij_eq_bullet (by omega) (by omega), ih (by omega)]

private lemma substSG_succ_open {R : SSTS} {K m i : ℕ} (hK : maxSymbol R ≤ K) {B : LTerm}
    (hfresh : varP m ∉ B.fv) :
    substSG R K (m + 1) i (B ^ fvar (varP m)) = (substSG R K m i B) ^ termGij K m i := by
  have hnot_env : ∀ p ∈ envSG R K m i, p.1 ≠ varP m := fun p hp hEq ↦ by
    have h1 := envSG_keys_nodup R K (m + 1) i
    rw [envSG_succ] at h1
    simp only [List.map_cons, List.nodup_cons] at h1
    exact h1.1 (List.mem_map.mpr ⟨p, hp, hEq⟩)
  have hnot_fv : varP m ∉ (substSG R K m i B).fv := by
    have hsub : ∀ env : List (ℕ × LTerm), (∀ p ∈ env, p.2.fv = ∅) →
        (applyEnv env B).fv ⊆ B.fv := by
      intro env; induction env with
      | nil => intro _; exact Finset.Subset.refl _
      | cons p ps ihp =>
        intro hfv z hz
        rcases Finset.mem_union.mp (fv_subst_subset (applyEnv ps B) p.2 p.1 hz) with h1 | h2
        · exact ihp (fun q hq ↦ hfv q (List.mem_cons_of_mem _ hq)) h1
        · rw [hfv p List.mem_cons_self] at h2; exact absurd h2 (Finset.notMem_empty _)
    intro hc
    exact hfresh (hsub (envSG R K m i) (fun p hp ↦ (envSG_rhs_typing hK m i p hp).2) hc)
  rw [substSG_succ, substSG_eq_applyEnv, substSG_eq_applyEnv,
    applyEnv_open_comm (fun p hp ↦ (envSG_rhs_typing hK m i p hp).1),
    applyEnv_fvar_of_not_mem hnot_env,
    ← subst_intro (varP m) (termGij K m i) (applyEnv (envSG R K m i) B) hnot_fv]

/-! ### Lemma `lem:Q_ssts_sem` (`main.tex` L638–644) -/

private lemma q_ssts_sem_step {R : SSTS} {K m k j : ℕ} (hK : maxSymbol R ≤ K) (hk : k < R.length)
    (hj : j < m) {A N : LTerm}
    (hA_lc : ∀ t, (substSG R K m t A).LC)
    (hA_top : ∀ t, BetaSteps (.app (substSG R K m t A) (pi K (symTop K))) (pi K (posSym K j t)))
    (hN_ty : HasType (gammaCtx R.length (kappa K) m) N (kappa K))
    {a : Fin (m + 1) → ℕ} (ha : ∀ i, a i ≤ K)
    (h0 : BetaEq (substSG R K m 0 (.app (.app (fvar (varR k)) A) N)) (pi K 1))
    (hi : ∀ i : Fin (m + 1),
      BetaEq (substSG R K m (i.1 + 1) (.app (.app (fvar (varR k)) A) N)) (pi K (a i)))
    (ih : ∀ {b : Fin (m + 1) → ℕ}, (∀ i, b i ≤ K) →
      HasType (gammaCtx R.length (kappa K) m) N (kappa K) →
      BetaEq (substSG R K m 0 N) (pi K 1) →
      (∀ i : Fin (m + 1), BetaEq (substSG R K m (i.1 + 1) N) (pi K (b i))) →
      SSTSRewrites R (List.ofFn b) (List.replicate (m + 1) 1)) :
    SSTSRewrites R (List.ofFn a) (List.replicate (m + 1) 1) := by
  have hK1 : 1 ≤ K := le_trans (maxSymbol_pos R) hK
  have hs := sym_order K
  have hbd := rule_le_maxSymbol (List.getElem_mem hk)
  have hN_red_all : ∀ t : ℕ, ∃ c < K + 5, BetaSteps (substSG R K m t N) (pi K c) := fun t ↦
    closed_typed_kappa_reduces_pi (substSG_typing hK hN_ty)
  let b0 := Classical.choose (hN_red_all 0)
  have hb0_spec := Classical.choose_spec (hN_red_all 0)
  let b : Fin (m + 1) → ℕ := fun i ↦ Classical.choose (hN_red_all (i.1 + 1))
  have hb_spec : ∀ i : Fin (m + 1),
      b i < K + 5 ∧ BetaSteps (substSG R K m (i.1 + 1) N) (pi K (b i)) :=
    fun i ↦ Classical.choose_spec (hN_red_all (i.1 + 1))
  have heval_all : ∀ t c (hc : c < K + 5), BetaSteps (substSG R K m t N) (pi K c) →
      BetaSteps (substSG R K m t (.app (.app (fvar (varR k)) A) N))
        (pi K (evalGR K R[k] (posSym K j t) c)) := by
    intro t c hc hNc
    simp only [substSG_app, substSG_r hK hk]
    exact termGR_app_betaSteps (by omega) (by omega) (hA_lc t) (substSG_typing hK hN_ty).lc
      (posSym_lt hK1 j t) hc (hA_top t) hNc
  have hb0_eq : b0 = 1 := by
    have hred := heval_all 0 b0 hb0_spec.1 hb0_spec.2
    rw [posSym_zero, evalGR_bullet] at hred
    exact pi_injective hb0_spec.1 (by omega) (betaEq_trans_steps_l' hred h0)
  have heq_pos : ∀ i : Fin (m + 1), evalGR K R[k] (posSym K j (i.1 + 1)) (b i) = a i := by
    intro i
    have hred := heval_all (i.1 + 1) (b i) (hb_spec i).1 (hb_spec i).2
    exact pi_injective (evalGR_lt (by omega) (by omega) (hb_spec i).1)
      (by have := ha i; omega) (betaEq_trans_steps_l' hred (hi i))
  have hsym_j : b ⟨j, by omega⟩ = R[k].c ∧ a ⟨j, by omega⟩ = R[k].a := by
    have h := heq_pos ⟨j, by omega⟩
    rw [posSym_hit_one rfl, evalGR_one] at h
    split_ifs at h with hbc
    · exact ⟨hbc, h.symm⟩
    · have := ha ⟨j, by omega⟩; omega
  have hsym_j1 : b ⟨j + 1, by omega⟩ = R[k].d ∧ a ⟨j + 1, by omega⟩ = R[k].b := by
    have h := heq_pos ⟨j + 1, by omega⟩
    rw [posSym_hit_zero rfl, evalGR_zero] at h
    split_ifs at h with hbd'
    · exact ⟨hbd', h.symm⟩
    · have := ha ⟨j + 1, by omega⟩; omega
  have hsym_other : ∀ i : Fin (m + 1), i.1 ≠ j → i.1 ≠ j + 1 → b i = a i := by
    intro i hne1 hne2
    have h := heq_pos i
    rw [posSym_bullet (by omega) (by omega), evalGR_bullet] at h
    exact h
  have hb_le : ∀ i : Fin (m + 1), b i ≤ K := by
    intro i
    by_cases h1 : i.1 = j
    · have hi' : i = ⟨j, by omega⟩ := Fin.ext h1
      rw [hi', hsym_j.1]; omega
    · by_cases h2 : i.1 = j + 1
      · have hi' : i = ⟨j + 1, by omega⟩ := Fin.ext h2
        rw [hi', hsym_j1.1]; omega
      · rw [hsym_other i h1 h2]; exact ha i
  have hrew := ih hb_le hN_ty (hb0_eq ▸ betaSteps_to_betaEq hb0_spec.2)
    (fun i ↦ betaSteps_to_betaEq (hb_spec i).2)
  have hstep : SSTSStep R (List.ofFn a) (List.ofFn b) := by
    rw [sstsStep_iff_index]
    refine ⟨by simp, R[k], List.getElem_mem hk, j, by simp; omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.getElem?_eq_getElem (by simp; omega)]; simp only [List.getElem_ofFn, hsym_j.2]
    · rw [List.getElem?_eq_getElem (by simp; omega)]; simp only [List.getElem_ofFn, hsym_j1.2]
    · rw [List.getElem?_eq_getElem (by simp; omega)]; simp only [List.getElem_ofFn, hsym_j.1]
    · rw [List.getElem?_eq_getElem (by simp; omega)]; simp only [List.getElem_ofFn, hsym_j1.1]
    · intro i hne1 hne2
      by_cases hlt : i < m + 1
      · rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
        simp only [List.getElem_ofFn, hsym_other ⟨i, hlt⟩ hne1 hne2]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  exact Relation.ReflTransGen.head hstep hrew

/-- Lemma `lem:Q_ssts_sem`: semantic soundness of word rewriting for `M ∈ Q_m`. -/
theorem q_ssts_sem {R : SSTS} {K m : ℕ} (hK : maxSymbol R ≤ K) (_hm : 0 < m)
    {a : Fin (m + 1) → ℕ} (ha : ∀ i, a i ≤ K)
    {M : LTerm} (hQ : InQ R.length m M)
    (hM_ty : HasType (gammaCtx R.length (kappa K) m) M (kappa K))
    (h0 : BetaEq (substSG R K m 0 M) (pi K 1))
    (hi : ∀ i : Fin (m + 1), BetaEq (substSG R K m (i.1 + 1) M) (pi K (a i))) :
    SSTSRewrites R (List.ofFn a) (List.replicate (m + 1) 1) := by
  have hK1 : 1 ≤ K := le_trans (maxSymbol_pos R) hK
  induction hQ generalizing a with
  | z1 =>
    have ha1 : ∀ i : Fin (m + 1), a i = 1 := fun i ↦ by
      have h := hi i
      rw [substSG_z1 hK] at h
      exact (pi_injective (by omega) (by have := ha i; omega) h).symm
    have hEq : List.ofFn a = List.replicate (m + 1) 1 := by
      apply List.ext_getElem
      · simp
      · intro k h1 h2
        have hk : k < m + 1 := by simpa only [List.length_ofFn] using h1
        simp only [List.getElem_ofFn, List.getElem_replicate, ha1 ⟨k, hk⟩]
    rw [hEq]
  | @rule_p k j N hk hj hN ih =>
    obtain ⟨_, hN_ty⟩ := hM_ty.app_inv
    have hN_ty' : HasType (gammaCtx R.length (kappa K) m) N (kappa K) := by
      obtain ⟨σs, hlen, hmem, hargs⟩ := hM_ty.multiApp_fvar_inv (Ns := [fvar (varP j), N])
      have hτ := nodupKeys_eq_of_mem (gammaCtx_wf R.length (kappa K) m) hmem
        (mem_gammaCtx_r hk m _)
      have hσs : σs = [kappa K ⤳ kappa K, kappa K] := arrList_eq_arrow2_self_iff.mp hτ
      subst hσs
      exact hargs 1 (by simp)
    exact q_ssts_sem_step hK hk hj
      (fun t ↦ by rw [substSG_p hK hj]; exact termGij_lc hK1 j t)
      (fun t ↦ by rw [substSG_p hK hj]; exact termGij_app_top_betaSteps hK1 j t)
      hN_ty' ha h0 hi (fun hb_le hty h0' hi' ↦ ih hb_le hty h0' hi')
  | @rule_eta k j N hk hj hN ih =>
    have hN_ty' : HasType (gammaCtx R.length (kappa K) m) N (kappa K) := by
      obtain ⟨σs, hlen, hmem, hargs⟩ :=
        hM_ty.multiApp_fvar_inv (Ns := [Term.abs (.app (fvar (varP j)) (.bvar 0)), N])
      have hτ := nodupKeys_eq_of_mem (gammaCtx_wf R.length (kappa K) m) hmem
        (mem_gammaCtx_r hk m _)
      have hσs : σs = [kappa K ⤳ kappa K, kappa K] := arrList_eq_arrow2_self_iff.mp hτ
      subst hσs
      exact hargs 1 (by simp)
    exact q_ssts_sem_step hK hk hj
      (fun t ↦ by
        have hδ := termGij_lc hK1 j t
        have hb0 : substSG R K m t (.bvar 0) = .bvar 0 := applyEnv_bvar _ _
        simp only [substSG_abs, substSG_app, substSG_p hK hj, hb0]
        exact LC.abs ∅ _ fun w _ ↦ by
          simpa [open', openRec_app, openRec_bvar, open_lc 0 (fvar w) _ hδ] using
            LC.app hδ (LC.fvar w))
      (fun t ↦ substSG_eta_p_app_top hK hj)
      hN_ty' ha h0 hi (fun hb_le hty h0' hi' ↦ ih hb_le hty h0' hi')

/-! ### Lemma `lem:R_ssts_sem` (`main.tex` L670–679) -/

/-- Generalized Lemma `lem:R_ssts_sem` for arbitrary `m' > 0`. -/
theorem r_ssts_sem_gen {R : SSTS} {K m' : ℕ} (hK : maxSymbol R ≤ K) (hm' : 0 < m')
    {M : LTerm} (hR : InR R.length m' M)
    (hM_ty : HasType (gammaCtx R.length (kappa K) m') M (kappa K))
    (h0 : BetaEq (substSG R K m' 0 M) (pi K (symDollar K)))
    (hmid : ∀ i : ℕ, 1 ≤ i → i ≤ m' → BetaEq (substSG R K m' i M) (pi K 0))
    (hlast : BetaEq (substSG R K m' (m' + 1) M) (pi K 1)) :
    ∃ m > 0, ∃ N : LTerm, InQ R.length m N ∧
      HasType (gammaCtx R.length (kappa K) m) N (kappa K) ∧
      BetaEq (substSG R K m 0 N) (pi K 1) ∧
      ∀ i : Fin (m + 1), BetaEq (substSG R K m (i.1 + 1) N) (pi K 0) := by
  have hK1 : 1 ≤ K := le_trans (maxSymbol_pos R) hK
  have hs := sym_order K
  induction hR with
  | @z0 m A N hQ =>
    obtain ⟨σs, _, hmem, hargs⟩ := hM_ty.multiApp_fvar_inv (Ns := [A, N])
    have hτ := nodupKeys_eq_of_mem (gammaCtx_wf R.length (kappa K) m) hmem (mem_gammaCtx_z0 _ m _)
    have hσs : σs = [kappa K ⤳ kappa K, kappa K] := arrList_eq_arrow2_self_iff.mp hτ
    subst hσs
    have hA_ty : HasType (gammaCtx R.length (kappa K) m) A (kappa K ⤳ kappa K) := hargs 0 (by simp)
    have hN_ty : HasType (gammaCtx R.length (kappa K) m) N (kappa K) := hargs 1 (by simp)
    have heval_i : ∀ t : ℕ, ∃ c_h < K + 5, ∃ c_x < K + 5,
        BetaSteps (substSG R K m t N) (pi K c_x) ∧
        BetaSteps (substSG R K m t (.app (.app (fvar varZ0) A) N)) (pi K (evalG0 K c_h c_x)) := by
      intro t
      have hAt := substSG_typing (i := t) hK hA_ty
      have hNt := substSG_typing (i := t) hK hN_ty
      obtain ⟨c_h, hch, hAh⟩ := closed_typed_kappa_reduces_pi
        (Typing.app hAt (pi_typing (i := symTop K) (by omega) List.nodupKeys_nil))
      obtain ⟨c_x, hcx, hNx⟩ := closed_typed_kappa_reduces_pi hNt
      refine ⟨c_h, hch, c_x, hcx, hNx, ?_⟩
      simp only [substSG_app, substSG_z0 hK]
      exact termG0_app_betaSteps hK1 hAt.lc hNt.lc hch hcx hAh hNx
    have hN0 : BetaEq (substSG R K m 0 N) (pi K 1) := by
      obtain ⟨c_h, _, c_x, _, hNx, hred⟩ := heval_i 0
      have hEq := pi_injective (evalG0_lt hK1) (by omega) (betaEq_trans_steps_l' hred h0)
      have hcx1 : c_x = 1 := evalG0_eq_dollar_inv hK1 hEq
      subst hcx1; exact betaSteps_to_betaEq hNx
    have hNi : ∀ i : Fin (m + 1), BetaEq (substSG R K m (i.1 + 1) N) (pi K 0) := by
      intro i
      obtain ⟨c_h, _, c_x, _, hNx, hred⟩ := heval_i (i.1 + 1)
      by_cases hle : i.1 + 1 ≤ m
      · have hEq := pi_injective (evalG0_lt hK1) (by omega)
          (betaEq_trans_steps_l' hred (hmid (i.1 + 1) (by omega) hle))
        have hcx0 : c_x = 0 := evalG0_eq_zero_inv hEq
        subst hcx0; exact betaSteps_to_betaEq hNx
      · have heqm : i.1 + 1 = m + 1 := by omega
        rw [heqm] at hred hNx ⊢
        have hEq := pi_injective (evalG0_lt hK1) (by omega)
          (betaEq_trans_steps_l' hred hlast)
        have hcx0 : c_x = 0 := evalG0_eq_one_inv hK1 hEq
        subst hcx0; exact betaSteps_to_betaEq hNx
    exact ⟨m, hm', N, hQ, hN_ty, hN0, hNi⟩
  | @zStar m A B hfresh hB ih =>
    obtain ⟨σs, _, hmem, hargs⟩ := hM_ty.multiApp_fvar_inv (Ns := [A, B.abs])
    have hτ := nodupKeys_eq_of_mem (gammaCtx_wf R.length (kappa K) m) hmem
      (mem_gammaCtx_zStar _ m _)
    have hσs : σs = [kappa K ⤳ kappa K, (kappa K ⤳ kappa K) ⤳ kappa K] :=
      arrList_eq_arrow2_self_iff.mp hτ
    subst hσs
    have hA_ty : HasType (gammaCtx R.length (kappa K) m) A (kappa K ⤳ kappa K) := hargs 0 (by simp)
    have hB_ty : HasType (gammaCtx R.length (kappa K) m) B.abs ((kappa K ⤳ kappa K) ⤳ kappa K) :=
      hargs 1 (by simp)
    have hBp_ty : HasType (gammaCtx R.length (kappa K) (m + 1)) (B ^ fvar (varP m)) (kappa K) :=
      hB_ty.abs_open_fresh (varP_not_mem_gammaCtx_dom R.length m (kappa K))
    have hbeta_B : ∀ t d (hd : d.LC),
        BetaStep (.app (substSG R K m t B.abs) d) ((substSG R K m t B) ^ d) := fun t d hd ↦ by
      rw [substSG_abs]
      exact Xi.base (Beta.beta (by simpa [substSG_abs] using (substSG_typing (i := t) hK hB_ty).lc)
        hd)
    have heval_i : ∀ t : ℕ, ∃ c_h < K + 5, ∃ c_b < K + 5, ∃ c_0 < K + 5, ∃ c_1 < K + 5,
        BetaSteps (.app (substSG R K m t B.abs) (delta K (symBullet K))) (pi K c_b) ∧
        BetaSteps (.app (substSG R K m t B.abs) (delta K 0)) (pi K c_0) ∧
        BetaSteps (.app (substSG R K m t B.abs) (delta K 1)) (pi K c_1) ∧
        BetaSteps (substSG R K m t (.app (.app (fvar varZStar) A) B.abs))
          (pi K (evalGStar K c_h c_b c_0 c_1)) := by
      intro t
      have hAt := substSG_typing (i := t) hK hA_ty
      have hBt := substSG_typing (i := t) hK hB_ty
      obtain ⟨c_h, hch, hAh⟩ := closed_typed_kappa_reduces_pi
        (Typing.app hAt (pi_typing (i := symTop K) (by omega) List.nodupKeys_nil))
      obtain ⟨c_b, hcb, hBb⟩ := closed_typed_kappa_reduces_pi
        (Typing.app hBt (delta_typing (i := symBullet K) (by omega) List.nodupKeys_nil))
      obtain ⟨c_0, hc0, hB0⟩ := closed_typed_kappa_reduces_pi
        (Typing.app hBt (delta_typing (i := 0) (by omega) List.nodupKeys_nil))
      obtain ⟨c_1, hc1, hB1⟩ := closed_typed_kappa_reduces_pi
        (Typing.app hBt (delta_typing (i := 1) (by omega) List.nodupKeys_nil))
      refine ⟨c_h, hch, c_b, hcb, c_0, hc0, c_1, hc1, hBb, hB0, hB1, ?_⟩
      simp only [substSG_app, substSG_zStar hK]
      exact termGStar_app_betaSteps hK1 hAt.lc hBt.lc hch hcb hc0 hc1 hAh hBb hB0 hB1
    -- At `t = 0`: deduce `B'` at `0` is `π_$` and `B'` at `m + 2` is `π_1`
    obtain ⟨ch0, _, cb0, _, c00, _, c10, _, hBb0, hB00, _, hred0⟩ := heval_i 0
    have hEq0 := pi_injective (evalGStar_lt hK1) (by omega) (betaEq_trans_steps_l' hred0 h0)
    have hcb0_c00 : cb0 = symDollar K ∧ c00 = 1 := evalGStar_eq_dollar_inv hK1 hEq0
    have hBp_0 : BetaEq (substSG R K (m + 1) 0 (B ^ fvar (varP m))) (pi K (symDollar K)) := by
      rw [substSG_succ_open hK hfresh, termGij_eq_bullet (by omega) (by omega)]
      exact hcb0_c00.1 ▸ betaEq_trans_steps_l'
        (Relation.ReflTransGen.single (hbeta_B 0 _ (delta_lc (by omega))))
        (betaSteps_to_betaEq hBb0)
    have hBp_last : BetaEq (substSG R K (m + 1) (m + 1 + 1) (B ^ fvar (varP m))) (pi K 1) := by
      rw [substSG_succ_open hK hfresh, termGij_eq_zero rfl]
      have henv : substSG R K m (m + 1 + 1) B = substSG R K m 0 B := by
        rw [substSG_eq_applyEnv, substSG_eq_applyEnv, envSG_eq_zero_of_gt (by omega)]
      rw [henv]
      exact hcb0_c00.2 ▸ betaEq_trans_steps_l'
        (Relation.ReflTransGen.single (hbeta_B 0 _ (delta_lc (by omega))))
        (betaSteps_to_betaEq hB00)
    -- At `1 ≤ i ≤ m + 1`: deduce `B'` at `i` is `π_0`
    have hBp_mid : ∀ i : ℕ, 1 ≤ i → i ≤ m + 1 →
        BetaEq (substSG R K (m + 1) i (B ^ fvar (varP m))) (pi K 0) := by
      intro i hi1 him
      rw [substSG_succ_open hK hfresh]
      by_cases hle : i ≤ m
      · obtain ⟨chi, _, cbi, _, c0i, _, c1i, _, hBbi, _, _, hredi⟩ := heval_i i
        have hEqi := pi_injective (evalGStar_lt hK1) (by omega)
          (betaEq_trans_steps_l' hredi (hmid i hi1 hle))
        have hcbi0 : cbi = 0 := evalGStar_eq_zero_inv hEqi
        rw [termGij_eq_bullet (by omega) (by omega)]
        exact hcbi0 ▸ betaEq_trans_steps_l'
          (Relation.ReflTransGen.single (hbeta_B i _ (delta_lc (by omega))))
          (betaSteps_to_betaEq hBbi)
      · have heqi : i = m + 1 := by omega
        subst heqi
        obtain ⟨chi, _, cbi, _, c0i, _, c1i, _, _, _, hB1i, hredi⟩ := heval_i (m + 1)
        have hEqi := pi_injective (evalGStar_lt hK1) (by omega)
          (betaEq_trans_steps_l' hredi hlast)
        have hc1i0 : c1i = 0 := evalGStar_eq_one_inv hK1 hEqi
        rw [termGij_eq_one rfl]
        exact hc1i0 ▸ betaEq_trans_steps_l'
          (Relation.ReflTransGen.single (hbeta_B (m + 1) _ (delta_lc (by omega))))
          (betaSteps_to_betaEq hB1i)
    exact ih (Nat.succ_pos m) hBp_ty hBp_0 hBp_mid hBp_last

/-- Lemma `lem:R_ssts_sem`: semantic soundness of word expansion and `0`-initialization for
`M ∈ R_1`. -/
theorem r_ssts_sem {R : SSTS} {K : ℕ} (hK : maxSymbol R ≤ K)
    {M : LTerm} (hR : InR R.length 1 M)
    (hM_ty : HasType (gammaCtx R.length (kappa K) 1) M (kappa K))
    (h0 : BetaEq (substSG R K 1 0 M) (pi K (symDollar K)))
    (h1 : BetaEq (substSG R K 1 1 M) (pi K 0))
    (h2 : BetaEq (substSG R K 1 2 M) (pi K 1)) :
    ∃ m > 0, ∃ N : LTerm, InQ R.length m N ∧
      HasType (gammaCtx R.length (kappa K) m) N (kappa K) ∧
      BetaEq (substSG R K m 0 N) (pi K 1) ∧
      ∀ i : Fin (m + 1), BetaEq (substSG R K m (i.1 + 1) N) (pi K 0) :=
  r_ssts_sem_gen hK Nat.one_pos hR hM_ty h0
    (fun i hi1 him ↦ by
      have hi : i = 1 := by omega
      subst hi
      exact h1) h2

/-! ### Completeness Builders (Parametric over Base Type `α : STy`) -/

private lemma isNormal_fvar (x : ℕ) : IsNormal (fvar x) := fun ⟨_, hs⟩ ↦ by
  cases hs with | base hb => cases hb

private lemma isNormal_app2_fvar {x y : ℕ} {M : LTerm} (hM : IsNormal M) :
    IsNormal (.app (.app (fvar x) (fvar y)) M) := by
  rintro ⟨N, hs⟩
  cases hs with
  | base hb => cases hb
  | appL _ hM' => exact hM ⟨_, hM'⟩
  | appR _ h1 =>
    cases h1 with
    | base hb => cases hb
    | appL _ h2 => exact isNormal_fvar y ⟨_, h2⟩
    | appR _ h2 => exact isNormal_fvar x ⟨_, h2⟩

private lemma isNormal_app2_fvar_abs {x y : ℕ} {M : LTerm} (hM : IsNormal M.abs) :
    IsNormal (.app (.app (fvar x) (fvar y)) M.abs) :=
  isNormal_app2_fvar hM

/-- Completeness builder for `Q_m` (parametric over any base type `α : STy`). -/
theorem buildQ_of_rewrites {R : SSTS} {K m : ℕ} (hK : maxSymbol R ≤ K) (_hm : 0 < m)
    {w : List ℕ} (hlen : w.length = m + 1) (hw : SSTSRewrites R w (List.replicate (m + 1) 1)) :
    ∃ N : LTerm,
      InQ R.length m N ∧
      IsNormal N ∧
      (∀ α : STy, HasType (gammaCtx R.length α m) N α) ∧
      BetaSteps (substSG R K m 0 N) (pi K 1) ∧
      ∀ i : Fin (m + 1), BetaSteps (substSG R K m (i.1 + 1) N) (pi K (w[i.1]'(by omega))) := by
  have hK1 : 1 ≤ K := le_trans (maxSymbol_pos R) hK
  induction hw using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨fvar varZ1, InQ.z1, isNormal_fvar varZ1,
      fun α ↦ Typing.var (gammaCtx_wf R.length α m) (mem_gammaCtx_z1 R.length m α), ?_, ?_⟩
    · rw [substSG_z1 hK]
    · intro i; rw [substSG_z1 hK]; simp only [List.getElem_replicate]; rfl
  | @head u v hstep hrew ih =>
    have hvlen : v.length = m + 1 := hstep.length_eq.symm.trans hlen
    obtain ⟨N', hQ', hnorm', hty', h0', hi'⟩ := ih hvlen
    obtain ⟨_, r, hr_mem, j, hj_lt, huj, huj1, hvj, hvj1, hother⟩ :=
      sstsStep_iff_index.mp hstep
    obtain ⟨k, hk, hr_eq⟩ := List.getElem_of_mem hr_mem
    have hbd := rule_le_maxSymbol hr_mem
    have hjm : j < m := by omega
    let N : LTerm := .app (.app (fvar (varR k)) (fvar (varP j))) N'
    refine ⟨N, InQ.rule_p hk hjm hQ', isNormal_app2_fvar hnorm', fun α ↦ ?_, ?_, ?_⟩
    · exact Typing.app
        (Typing.app (Typing.var (gammaCtx_wf R.length α m) (mem_gammaCtx_r hk m α))
          (Typing.var (gammaCtx_wf R.length α m) (mem_gammaCtx_p hjm α)))
        (hty' α)
    · simp only [N, substSG_app, substSG_r hK hk, substSG_p hK hjm, hr_eq]
      have hred := termGR_app_betaSteps (K := K) (r := r) (by omega) (by omega)
        (termGij_lc hK1 j 0) (substSG_typing hK (hty' (kappa K))).lc
        (posSym_lt hK1 j 0) (by omega) (termGij_app_top_betaSteps hK1 j 0) h0'
      rw [posSym_zero, evalGR_bullet] at hred
      exact hred
    · intro i
      simp only [N, substSG_app, substSG_r hK hk, substSG_p hK hjm, hr_eq]
      have hvi_lt : v[i.1]'(by omega) < K + 5 := by
        have hleK : ∀ {x : ℕ}, x ∈ v → x ≤ K := by
          have hgen : ∀ {w₁ w₂ : List ℕ}, SSTSRewrites R w₁ w₂ →
              (∀ y ∈ w₂, y ≤ K) → ∀ y ∈ w₁, y ≤ K := by
            intro w₁ w₂ hrr
            induction hrr using Relation.ReflTransGen.head_induction_on with
            | refl => exact id
            | head hst _ ihrr =>
              intro hw2 y hy
              have hnext := ihrr hw2
              obtain ⟨s, hs, p, q, rfl, rfl⟩ := hst
              have hsbd := rule_le_maxSymbol hs
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with (hp | rfl | rfl) | hq
              · exact hnext y (by simp [hp])
              · omega
              · omega
              · exact hnext y (by simp [hq])
          exact hgen hrew (fun y hy ↦ by
            rw [List.mem_replicate] at hy; omega)
        have := hleK (List.getElem_mem (l := v) (n := i.1) (by omega)); omega
      have hred := termGR_app_betaSteps (K := K) (r := r) (by omega) (by omega)
        (termGij_lc hK1 j (i.1 + 1)) (substSG_typing hK (hty' (kappa K))).lc
        (posSym_lt hK1 j (i.1 + 1)) hvi_lt (termGij_app_top_betaSteps hK1 j (i.1 + 1)) (hi' i)
      have heval : evalGR K r (posSym K j (i.1 + 1)) (v[i.1]'(by omega)) = u[i.1]'(by omega) := by
        by_cases h1 : i.1 = j
        · have hu := huj; rw [← h1, List.getElem?_eq_getElem (by omega)] at hu
          have hv := hvj; rw [← h1, List.getElem?_eq_getElem (by omega)] at hv
          simp only [Option.some.injEq] at hu hv
          rw [posSym_hit_one (by omega), evalGR_one]
          simp [hv, hu]
        · by_cases h2 : i.1 = j + 1
          · have hu := huj1; rw [← h2, List.getElem?_eq_getElem (by omega)] at hu
            have hv := hvj1; rw [← h2, List.getElem?_eq_getElem (by omega)] at hv
            simp only [Option.some.injEq] at hu hv
            rw [posSym_hit_zero (by omega), evalGR_zero]
            simp [hv, hu]
          · have ho := hother i.1 h1 h2
            rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at ho
            simp only [Option.some.injEq] at ho
            rw [posSym_bullet (by omega) (by omega), evalGR_bullet]
            exact ho.symm
      rwa [heval] at hred

/-- Completeness builder for `R_{m'}` from `N ∈ Q_m` (`1 ≤ m' ≤ m`), parametric over `α : STy`. -/
theorem buildR_of_q {R : SSTS} {K m : ℕ} (hK : maxSymbol R ≤ K) (hm : 0 < m)
    {N : LTerm} (hQ : InQ R.length m N) (hN_norm : IsNormal N)
    (hN_ty : ∀ α : STy, HasType (gammaCtx R.length α m) N α)
    (hN0 : BetaSteps (substSG R K m 0 N) (pi K 1))
    (hNi : ∀ i : Fin (m + 1), BetaSteps (substSG R K m (i.1 + 1) N) (pi K 0)) :
    ∀ d : ℕ, d < m →
      ∃ M : LTerm,
        InR R.length (m - d) M ∧
        IsNormal M ∧
        (∀ α : STy, HasType (gammaCtx R.length α (m - d)) M α) ∧
        BetaSteps (substSG R K (m - d) 0 M) (pi K (symDollar K)) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ m - d → BetaSteps (substSG R K (m - d) i M) (pi K 0)) ∧
        BetaSteps (substSG R K (m - d) (m - d + 1) M) (pi K 1) := by
  have hK1 : 1 ≤ K := le_trans (maxSymbol_pos R) hK
  have hs := sym_order K
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    let M : LTerm := .app (.app (fvar varZ0) (fvar (varP (m - 1)))) N
    refine ⟨M, InR.z0 hQ, isNormal_app2_fvar hN_norm, fun α ↦ ?_, ?_, ?_, ?_⟩
    · exact Typing.app
        (Typing.app (Typing.var (gammaCtx_wf R.length α m) (mem_gammaCtx_z0 R.length m α))
          (Typing.var (gammaCtx_wf R.length α m) (mem_gammaCtx_p (by omega) α)))
        (hN_ty α)
    · simp only [M, substSG_app, substSG_z0 hK, substSG_p hK (show m - 1 < m by omega)]
      have hred := termG0_app_betaSteps hK1 (termGij_lc hK1 (m - 1) 0)
        (substSG_typing hK (hN_ty (kappa K))).lc (posSym_lt hK1 (m - 1) 0) (by omega)
        (termGij_app_top_betaSteps hK1 (m - 1) 0) hN0
      rw [posSym_zero, evalG0_bullet_one] at hred; exact hred
    · intro i hi1 him
      simp only [M, substSG_app, substSG_z0 hK, substSG_p hK (show m - 1 < m by omega)]
      have hNi_eq : BetaSteps (substSG R K m i N) (pi K 0) := by
        have h := hNi ⟨i - 1, by omega⟩
        have heq : (i - 1) + 1 = i := by omega
        simpa only [heq] using h
      have hred := termG0_app_betaSteps hK1 (termGij_lc hK1 (m - 1) i)
        (substSG_typing hK (hN_ty (kappa K))).lc (posSym_lt hK1 (m - 1) i) (by omega)
        (termGij_app_top_betaSteps hK1 (m - 1) i) hNi_eq
      have hev : evalG0 K (posSym K (m - 1) i) 0 = 0 := by
        by_cases h1 : i = m
        · rw [posSym_hit_one (by omega), evalG0_one_zero]
        · rw [posSym_bullet (by omega) (by omega), evalG0_bullet_zero]
      rwa [hev] at hred
    · simp only [M, substSG_app, substSG_z0 hK, substSG_p hK (show m - 1 < m by omega)]
      have hred := termG0_app_betaSteps hK1 (termGij_lc hK1 (m - 1) (m + 1))
        (substSG_typing hK (hN_ty (kappa K))).lc (posSym_lt hK1 (m - 1) (m + 1)) (by omega)
        (termGij_app_top_betaSteps hK1 (m - 1) (m + 1)) (hNi ⟨m, by omega⟩)
      rw [posSym_hit_zero (by omega), evalG0_zero_zero] at hred; exact hred
  | succ d ih =>
    intro hdm
    obtain ⟨M', hR', hnorm', hty', h0', hmid', hlast'⟩ := ih (by omega)
    set k := m - (d + 1)
    have hk1 : 1 ≤ k := by omega
    have hsucc : m - d = k + 1 := by omega
    rw [hsucc] at hR' hty' h0' hmid' hlast'
    let B : LTerm := M' ^* varP k
    have hfresh : varP k ∉ B.fv := by simp [B, close_var_not_fvar]
    have hB_open : B ^ fvar (varP k) = M' := by
      rw [close_open_to_subst _ _ _ (hty' iota).lc (LC.fvar (varP k)), subst_refl]
    have hB_abs_norm : IsNormal B.abs := by
      rintro ⟨T, hs'⟩
      cases hs' with
      | base hb => cases hb
      | abs L hL =>
        obtain ⟨x, hx⟩ := HasFresh.fresh_exists (L ∪ B.fv ∪ M'.fv)
        have hxL : x ∉ L := fun hc ↦ hx (Finset.mem_union_left _ (Finset.mem_union_left _ hc))
        have hxB : x ∉ B.fv := fun hc ↦ hx (Finset.mem_union_left _ (Finset.mem_union_right _ hc))
        have hstep_x := hL x hxL
        have hsub := FullBeta.redex_subst_cong_lc _ _ (fvar (varP k)) x hstep_x (LC.fvar (varP k))
        rw [← subst_intro x (fvar (varP k)) B hxB, hB_open] at hsub
        exact hnorm' ⟨_, hsub⟩
    have hB_ty : ∀ α : STy, HasType (gammaCtx R.length α k) B.abs ((α ⤳ α) ⤳ α) := fun α ↦
      HasType.abs_of_fresh (x := varP k)
        (by
          simp only [Finset.mem_union, not_or]
          exact ⟨varP_not_mem_gammaCtx_dom R.length k α, hfresh⟩)
        (by rw [hB_open]; exact hty' α)
    let M : LTerm := .app (.app (fvar varZStar) (fvar (varP (k - 1)))) B.abs
    have hbeta_B : ∀ t u (hu : u.LC),
        BetaStep (.app (substSG R K k t B.abs) u) ((substSG R K k t B) ^ u) := fun t u hu ↦ by
      rw [substSG_abs]
      exact Xi.base (Beta.beta
        (by simpa [substSG_abs] using (substSG_typing (i := t) hK (hB_ty (kappa K))).lc) hu)
    have hB_app_bullet : ∀ t ≤ k,
        BetaSteps (.app (substSG R K k t B.abs) (delta K (symBullet K)))
          (substSG R K (k + 1) t M') := fun t htk ↦ by
      rw [← hB_open, substSG_succ_open hK hfresh, termGij_eq_bullet (by omega) (by omega)]
      exact Relation.ReflTransGen.single (hbeta_B t _ (delta_lc (by omega)))
    have hB_app_zero : BetaSteps (.app (substSG R K k 0 B.abs) (delta K 0))
        (substSG R K (k + 1) (k + 1 + 1) M') := by
      have henv : substSG R K k (k + 1 + 1) B = substSG R K k 0 B := by
        rw [substSG_eq_applyEnv, substSG_eq_applyEnv, envSG_eq_zero_of_gt (by omega)]
      rw [← hB_open, substSG_succ_open hK hfresh, termGij_eq_zero rfl, henv]
      exact Relation.ReflTransGen.single (hbeta_B 0 _ (delta_lc (by omega)))
    have hB_app_one : BetaSteps (.app (substSG R K k (k + 1) B.abs) (delta K 1))
        (substSG R K (k + 1) (k + 1) M') := by
      rw [← hB_open, substSG_succ_open hK hfresh, termGij_eq_one rfl]
      exact Relation.ReflTransGen.single (hbeta_B (k + 1) _ (delta_lc (by omega)))
    refine ⟨M, InR.zStar hfresh (hB_open.symm ▸ hR'), isNormal_app2_fvar_abs hB_abs_norm,
      fun α ↦ ?_, ?_, ?_, ?_⟩
    · exact Typing.app
        (Typing.app (Typing.var (gammaCtx_wf R.length α k) (mem_gammaCtx_zStar R.length k α))
          (Typing.var (gammaCtx_wf R.length α k) (mem_gammaCtx_p (by omega) α)))
        (hB_ty α)
    · simp only [M, substSG_app, substSG_zStar hK, substSG_p hK (show k - 1 < k by omega)]
      have hB1_any := closed_typed_kappa_reduces_pi
        (Typing.app (substSG_typing (i := 0) hK (hB_ty (kappa K)))
          (delta_typing (i := 1) (by omega) List.nodupKeys_nil))
      obtain ⟨c1, hc1, hB1⟩ := hB1_any
      have hred := termGStar_app_betaSteps hK1 (termGij_lc hK1 (k - 1) 0)
        (substSG_typing (i := 0) hK (hB_ty (kappa K))).lc
        (posSym_lt hK1 (k - 1) 0) (by omega) (by omega) hc1
        (termGij_app_top_betaSteps hK1 (k - 1) 0)
        ((hB_app_bullet 0 (Nat.zero_le k)).trans h0')
        (hB_app_zero.trans hlast') hB1
      rw [posSym_zero, evalGStar_bullet_dollar_one] at hred
      exact hred
    · intro i hi1 hik
      simp only [M, substSG_app, substSG_zStar hK, substSG_p hK (show k - 1 < k by omega)]
      obtain ⟨c0, hc0, hB0⟩ := closed_typed_kappa_reduces_pi
        (Typing.app (substSG_typing (i := i) hK (hB_ty (kappa K)))
          (delta_typing (i := 0) (by omega) List.nodupKeys_nil))
      obtain ⟨c1, hc1, hB1⟩ := closed_typed_kappa_reduces_pi
        (Typing.app (substSG_typing (i := i) hK (hB_ty (kappa K)))
          (delta_typing (i := 1) (by omega) List.nodupKeys_nil))
      have hred := termGStar_app_betaSteps hK1 (termGij_lc hK1 (k - 1) i)
        (substSG_typing (i := i) hK (hB_ty (kappa K))).lc
        (posSym_lt hK1 (k - 1) i) (by omega) hc0 hc1
        (termGij_app_top_betaSteps hK1 (k - 1) i)
        ((hB_app_bullet i hik).trans (hmid' i hi1 (by omega))) hB0 hB1
      have hev : evalGStar K (posSym K (k - 1) i) 0 c0 c1 = 0 := by
        by_cases hik' : i = k
        · rw [posSym_hit_one (by omega), evalGStar_one_zero]
        · rw [posSym_bullet (by omega) (by omega), evalGStar_bullet_zero]
      rwa [hev] at hred
    · simp only [M, substSG_app, substSG_zStar hK, substSG_p hK (show k - 1 < k by omega)]
      obtain ⟨cb, hcb, hBb⟩ := closed_typed_kappa_reduces_pi
        (Typing.app (substSG_typing (i := k + 1) hK (hB_ty (kappa K)))
          (delta_typing (i := symBullet K) (by omega) List.nodupKeys_nil))
      obtain ⟨c0, hc0, hB0⟩ := closed_typed_kappa_reduces_pi
        (Typing.app (substSG_typing (i := k + 1) hK (hB_ty (kappa K)))
          (delta_typing (i := 0) (by omega) List.nodupKeys_nil))
      have hred := termGStar_app_betaSteps hK1 (termGij_lc hK1 (k - 1) (k + 1))
        (substSG_typing (i := k + 1) hK (hB_ty (kappa K))).lc
        (posSym_lt hK1 (k - 1) (k + 1)) hcb hc0 (by omega)
        (termGij_app_top_betaSteps hK1 (k - 1) (k + 1))
        hBb hB0 (hB_app_one.trans (hmid' (k + 1) (by omega) le_rfl))
      rw [posSym_hit_zero (by omega), evalGStar_zero_zero] at hred
      exact hred

/-! ### Lemma `lem:ssts_to_constr` (`main.tex` L718–730) -/

/-- Helper connecting `multiApp (closeList (shapeVars R.length) N) (sgArgs R K (termGij K 0 i))`
to `substSG R K 1 i N`. -/
theorem betaSteps_multiApp_sgArgs {R : SSTS} {K : ℕ} (hK : maxSymbol R ≤ K) (i : ℕ)
    {N : LTerm} (hN_lc : N.LC) :
    BetaSteps (multiApp (closeList (shapeVars R.length) N) (sgArgs R K (termGij K 0 i)))
      (substSG R K 1 i N) := by
  have hK1 : 1 ≤ K := le_trans (maxSymbol_pos R) hK
  have hlen : (shapeVars R.length).length = (sgArgs R K (termGij K 0 i)).length := by simp
  have hvals_lc : ∀ v ∈ sgArgs R K (termGij K 0 i), v.LC := by
    intro v hv
    rw [sgArgs_eq_append] at hv
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ⟨r, hr, rfl⟩ | rfl | rfl | rfl | rfl
    · have hbd := rule_le_maxSymbol hr
      exact (termGR_typing (by omega) (by omega) List.nodupKeys_nil).lc
    · exact (termG0_typing hK1 List.nodupKeys_nil).lc
    · exact pi_lc (by omega)
    · exact (termGStar_typing hK1 List.nodupKeys_nil).lc
    · exact termGij_lc hK1 0 i
  have hvals_fv : ∀ v ∈ sgArgs R K (termGij K 0 i), v.fv = ∅ := by
    intro v hv
    rw [sgArgs_eq_append] at hv
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ⟨r, hr, rfl⟩ | rfl | rfl | rfl | rfl
    · have hbd := rule_le_maxSymbol hr
      exact (termGR_typing (by omega) (by omega) List.nodupKeys_nil).fv_empty
    · exact (termG0_typing hK1 List.nodupKeys_nil).fv_empty
    · exact pi_fv
    · exact (termGStar_typing hK1 List.nodupKeys_nil).fv_empty
    · exact termGij_fv hK1 0 i
  have h1 := betaSteps_multiApp_closeList_applyEnv hlen (shapeVars_nodup R.length) hN_lc hvals_lc
    (fun _ _ v hv hc ↦ by rw [hvals_fv v hv] at hc; exact Finset.notMem_empty _ hc)
  have hzip_perm := shapeVars_zip_sgArgs_perm R K i
  have hnd : (((shapeVars R.length).zip (sgArgs R K (termGij K 0 i))).map Prod.fst).Nodup := by
    rw [List.map_fst_zip hlen.le]; exact shapeVars_nodup R.length
  have hdisj : ∀ p ∈ (shapeVars R.length).zip (sgArgs R K (termGij K 0 i)),
      ∀ q ∈ (shapeVars R.length).zip (sgArgs R K (termGij K 0 i)), p.1 ∉ q.2.fv := fun p hp q hq ↦
    envSG_disj hK 1 i p (hzip_perm.subset hp) q (hzip_perm.subset hq)
  rw [applyEnv_perm hzip_perm hnd hdisj N] at h1
  exact h1

/-- Lemma `lem:ssts_to_constr` (`main.tex` L718–730): `SSTS01 R` holds iff there is a closed normal
form `M : sigmaType R.length (kappa K)` satisfying the 5 syntactic + semantic constraints. -/
theorem ssts01_iff_constraints {R : SSTS} {K : ℕ} (hK : maxSymbol R ≤ K) :
    SSTS01 R ↔
      ∃ M : LTerm,
        IsNormal M ∧
        HasType [] M (sigmaType R.length (kappa K)) ∧
        BetaEq (multiApp M (sfArgs R.length)) (fvar varU) ∧
        BetaEq (multiApp M (shArgs K R.length)) (pi K (symDollar K)) ∧
        BetaEq (multiApp M (sgArgs R K (delta K (symBullet K)))) (pi K (symDollar K)) ∧
        BetaEq (multiApp M (sgArgs R K (delta K 1))) (pi K 0) ∧
        BetaEq (multiApp M (sgArgs R K (delta K 0))) (pi K 1) := by
  have hK1 : 1 ≤ K := le_trans (maxSymbol_pos R) hK
  have hs := sym_order K
  rw [ssts01_iff_exists_pos_succ]
  constructor
  · rintro ⟨m, hm, hrew⟩
    obtain ⟨N, hQ, hN_norm, hN_ty, hN0, hNi⟩ :=
      buildQ_of_rewrites hK hm (by simp) hrew
    have hNi0 : ∀ i : Fin (m + 1), BetaSteps (substSG R K m (i.1 + 1) N) (pi K 0) := fun i ↦ by
      simpa using hNi i
    obtain ⟨M1, hR1, hM1_norm, hM1_ty, hM1_0, hM1_mid, hM1_last⟩ :=
      buildR_of_q hK hm hQ hN_norm hN_ty hN0 hNi0 (m - 1) (by omega)
    have hsub : m - (m - 1) = 1 := by omega
    rw [hsub] at hR1 hM1_ty hM1_0 hM1_mid hM1_last
    let M := closeList (shapeVars R.length) M1
    have hM_ty : HasType [] M (sigmaType R.length (kappa K)) := by
      have hty1 : HasType (gammaCtx R.length (kappa K) 1) M1 (kappa K) := hM1_ty (kappa K)
      have hperm := shapeVars_zip_shapeTypes_perm R.length (kappa K)
      rw [← arrList_shapeTypes]
      exact HasType.closeList_typing (Γ := [])
        (by simp) (shapeVars_nodup R.length)
        (fun _ _ h ↦ by simp [Context.dom] at h) (by simpa using hty1.perm hperm.symm)
    have hM_norm : IsNormal M := IsNormal.closeList_normal (hM1_ty (kappa K)).lc hM1_norm
    obtain ⟨hSF_M1, hSH_M1⟩ := inR_sf_sh hK1 hR1 (hM1_ty (kappa K)).lc
    have hSF_red : BetaSteps (multiApp M (sfArgs R.length)) (substSF R.length 1 M1) := by
      have hzip_sf := shapeVars_zip_sfArgs_perm R.length
      have h1 := betaSteps_multiApp_closeList_applyEnv (xs := shapeVars R.length)
        (vals := sfArgs R.length) (by simp) (shapeVars_nodup R.length)
        (hM1_ty (kappa K)).lc
        (fun v hv ↦ by
          have hv' : ∃ k, (k, v) ∈ envSF R.length 1 := by
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
            have hlen : (shapeVars R.length).length = (sfArgs R.length).length := by simp
            have hmem_z : ((shapeVars R.length)[i]'(hlen ▸ hi), (sfArgs R.length)[i]) ∈
                (shapeVars R.length).zip (sfArgs R.length) := by
              have hget : ((shapeVars R.length).zip (sfArgs R.length))[i]'(by
                  simp only [List.length_zip, hlen, min_self]; exact hi) =
                  ((shapeVars R.length)[i]'(hlen ▸ hi), (sfArgs R.length)[i]) := List.getElem_zip
              rw [← hget]; exact List.getElem_mem _
            exact ⟨_, hzip_sf.subset hmem_z⟩
          obtain ⟨k, hk⟩ := hv'
          exact envSF_rhs_lc R.length 1 (k, v) hk)
        (fun x hx v hv hc ↦ by
          have hv_sub : v.fv ⊆ {varU} := by
            rw [sfArgs_eq_append] at hv
            simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
              or_false] at hv
            rcases hv with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;> simp [termI_fv, fv]
          have hxu := Finset.mem_singleton.mp (hv_sub hc); subst hxu
          rw [shapeVars_eq_append] at hx
          simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
            List.not_mem_nil, or_false] at hx
          rcases hx with ⟨i, _, h⟩ | h | h | h | h <;> simp at h)
      have hnd : (((shapeVars R.length).zip (sfArgs R.length)).map Prod.fst).Nodup := by
        rw [List.map_fst_zip (by simp)]; exact shapeVars_nodup R.length
      have hdisj : ∀ p ∈ (shapeVars R.length).zip (sfArgs R.length),
          ∀ q ∈ (shapeVars R.length).zip (sfArgs R.length), p.1 ∉ q.2.fv := fun p hp q hq ↦
        envSF_disj R.length 1 p (hzip_sf.subset hp) q (hzip_sf.subset hq)
      rwa [applyEnv_perm hzip_sf hnd hdisj M1] at h1
    have hSH_red : BetaSteps (multiApp M (shArgs K R.length)) (substSH K R.length 1 M1) := by
      have hzip_sh := shapeVars_zip_shArgs_perm K R.length
      have h1 := betaSteps_multiApp_closeList_applyEnv (xs := shapeVars R.length)
        (vals := shArgs K R.length) (by simp) (shapeVars_nodup R.length)
        (hM1_ty (kappa K)).lc
        (fun v hv ↦ by
          rw [shArgs_eq_append] at hv
          simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
            or_false] at hv
          rcases hv with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl
          · exact (termHR_typing hK1 List.nodupKeys_nil).lc
          · exact (termH0_typing hK1 List.nodupKeys_nil).lc
          · exact pi_lc (by omega)
          · exact (termHStar_typing List.nodupKeys_nil).lc
          · exact delta_lc (by omega))
        (fun _ _ v hv hc ↦ by
          have hv_empty : v.fv = ∅ := by
            rw [shArgs_eq_append] at hv
            simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
              or_false] at hv
            rcases hv with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl
            · exact (termHR_typing hK1 List.nodupKeys_nil).fv_empty
            · exact (termH0_typing hK1 List.nodupKeys_nil).fv_empty
            · exact pi_fv
            · exact (termHStar_typing List.nodupKeys_nil).fv_empty
            · exact delta_fv (by omega)
          rw [hv_empty] at hc; exact Finset.notMem_empty _ hc)
      have hnd : (((shapeVars R.length).zip (shArgs K R.length)).map Prod.fst).Nodup := by
        rw [List.map_fst_zip (by simp)]; exact shapeVars_nodup R.length
      have hdisj : ∀ p ∈ (shapeVars R.length).zip (shArgs K R.length),
          ∀ q ∈ (shapeVars R.length).zip (shArgs K R.length), p.1 ∉ q.2.fv := fun p hp q hq ↦
        envSH_disj hK1 R.length 1 p (hzip_sh.subset hp) q (hzip_sh.subset hq)
      rwa [applyEnv_perm hzip_sh hnd hdisj M1] at h1
    have htg0 : termGij K 0 0 = delta K (symBullet K) := termGij_eq_bullet (by omega) (by omega)
    have htg1 : termGij K 0 1 = delta K 1 := termGij_eq_one rfl
    have htg2 : termGij K 0 2 = delta K 0 := termGij_eq_zero rfl
    refine ⟨M, hM_norm, hM_ty,
      betaSteps_to_betaEq (hSF_red.trans hSF_M1),
      betaSteps_to_betaEq (hSH_red.trans hSH_M1), ?_, ?_, ?_⟩
    · rw [← htg0]
      exact betaSteps_to_betaEq ((betaSteps_multiApp_sgArgs hK 0 (hM1_ty (kappa K)).lc).trans hM1_0)
    · rw [← htg1]
      exact betaSteps_to_betaEq
        ((betaSteps_multiApp_sgArgs hK 1 (hM1_ty (kappa K)).lc).trans (hM1_mid 1 le_rfl le_rfl))
    · rw [← htg2]
      exact betaSteps_to_betaEq
        ((betaSteps_multiApp_sgArgs hK 2 (hM1_ty (kappa K)).lc).trans hM1_last)
  · rintro ⟨M, hnorm, hty, hSF, hSH, hG0, hG1, hG2⟩
    obtain ⟨N1, rfl, hN1_norm, hN1_ty, hR1⟩ := shape_of_sf_sh hK1 hnorm hty hSF hSH
    have htg0 : termGij K 0 0 = delta K (symBullet K) := termGij_eq_bullet (by omega) (by omega)
    have htg1 : termGij K 0 1 = delta K 1 := termGij_eq_one rfl
    have htg2 : termGij K 0 2 = delta K 0 := termGij_eq_zero rfl
    have hN1_0 : BetaEq (substSG R K 1 0 N1) (pi K (symDollar K)) :=
      betaEq_trans_steps_l' (htg0 ▸ betaSteps_multiApp_sgArgs hK 0 hN1_ty.lc) hG0
    have hN1_1 : BetaEq (substSG R K 1 1 N1) (pi K 0) :=
      betaEq_trans_steps_l' (htg1 ▸ betaSteps_multiApp_sgArgs hK 1 hN1_ty.lc) hG1
    have hN1_2 : BetaEq (substSG R K 1 2 N1) (pi K 1) :=
      betaEq_trans_steps_l' (htg2 ▸ betaSteps_multiApp_sgArgs hK 2 hN1_ty.lc) hG2
    obtain ⟨m, hm, N, hQ, hN_ty, hN0, hNi⟩ := r_ssts_sem hK hR1 hN1_ty hN1_0 hN1_1 hN1_2
    have hrew := q_ssts_sem hK hm (a := fun _ ↦ 0) (fun _ ↦ Nat.zero_le K) hQ hN_ty hN0 hNi
    have hof : List.ofFn (fun _ : Fin (m + 1) ↦ (0 : ℕ)) = List.replicate (m + 1) 0 := by
      apply List.ext_getElem
      · simp
      · intro i _ _; simp only [List.getElem_ofFn, List.getElem_replicate]
    rw [hof] at hrew
    exact ⟨m, hm, hrew⟩

end Papers.arxiv_2602_02091
