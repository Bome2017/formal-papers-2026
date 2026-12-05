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

public import Papers.arxiv_2602_02091.SyntacticEnvs
import Papers.arxiv_2602_02091.TermCoding

/-!
# Syntactic Constraints (`lem:ring2`, `lem:ring1`, and `thm:shape`)

This module formalizes the core theorems of Section 3.2 of `arXiv:2602.02091`: Lemma `lem:ring2`
characterizing $\mathcal{Q}_m$, Lemma `lem:ring1` characterizing $\mathcal{R}_m$, Theorem
`thm:shape` restricting normal-form solutions to $\lambda r_1 \ldots r_L z_0 z_1 z_\star p_1.\, N$
with $N \in \mathcal{R}_1$, and forward evaluation of $S_F, S_H$ on $\mathcal{Q}_m$ and
$\mathcal{R}_m$.

## Main results

* `Papers.arxiv_2602_02091.inQ_of_sf_sh`: Lemma `lem:ring2`.
* `Papers.arxiv_2602_02091.inR_of_sf_sh`: Lemma `lem:ring1`.
* `Papers.arxiv_2602_02091.peel_sigmaType_normal`: normal-form abstraction peeling for
  `sigmaType L α`.
* `Papers.arxiv_2602_02091.shape_of_sf_sh`: Theorem `thm:shape`.
* `Papers.arxiv_2602_02091.inQ_sf_sh`, `inR_sf_sh`: forward evaluation of $S_F, S_H$.
-/

public section

namespace Papers.arxiv_2602_02091

open Cslib Cslib.LambdaCalculus.LocallyNameless
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open Cslib.LambdaCalculus.LocallyNameless.Stlc
open scoped Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

/-! ### Lemmas `lem:ring2` and `lem:ring1` -/

private lemma betaEq_trans_steps_l {A B C : LTerm} (h1 : BetaSteps A B) (h2 : BetaEq A C) :
    BetaEq B C :=
  Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (betaSteps_to_betaEq h1)) h2

private lemma tySize_arrList (σs : List STy) (τ : STy) :
    tySize (arrList σs τ) = (σs.map tySize).sum + σs.length + tySize τ := by
  induction σs with
  | nil => simp
  | cons σ σs ih => simp [ih]; omega

/-- Lemma `lem:ring2`: syntactic characterization of `Q_m`. -/
theorem inQ_of_sf_sh {K L m : ℕ} (hK : 1 ≤ K) {M : LTerm}
    (hnorm : IsNormal M)
    (hty : HasType (gammaCtx L (kappa K) m) M (kappa K))
    (hSF : BetaEq (substSF L m M) (fvar varU))
    (hSH : BetaEq (substSH K L m M) (pi K 1)) :
    InQ L m M := by
  have hs := sym_order K
  suffices ∀ n (M : LTerm), termSize M ≤ n → IsNormal M →
      HasType (gammaCtx L (kappa K) m) M (kappa K) →
      BetaEq (substSF L m M) (fvar varU) →
      BetaEq (substSH K L m M) (pi K 1) →
      InQ L m M from this (termSize M) M le_rfl hnorm hty hSF hSH
  intro n
  induction n with
  | zero => intro M hle; have := termSize_pos M; omega
  | succ n ih =>
    intro M hle hnorm hty hSF hSH
    rcases IsNormal.cases hty.lc hnorm with ⟨B, rfl, _⟩ | ⟨x, Ns, rfl, hNs_norm⟩
    · rw [substSF_abs] at hSF
      exact absurd hSF not_abs_betaEq_fvar
    · obtain ⟨w0, hw0⟩ := HasFresh.fresh_exists (Context.dom (gammaCtx L (kappa K) m))
      have hM_ext : HasType (⟨w0, kappa K⟩ :: gammaCtx L (kappa K) m)
          (multiApp (fvar x) Ns) (kappa K) := by
        have hperm : ((gammaCtx L (kappa K) m ++ [⟨w0, kappa K⟩]) : Ctx).Perm
            (⟨w0, kappa K⟩ :: gammaCtx L (kappa K) m) :=
          List.perm_append_singleton (⟨w0, kappa K⟩ : (_ : ℕ) × STy) _
        have hwf0 : (⟨w0, kappa K⟩ :: gammaCtx L (kappa K) m)✓ :=
          List.nodupKeys_cons.mpr ⟨by simpa [Context.dom] using hw0, gammaCtx_wf L (kappa K) m⟩
        exact (Typing.weaken hty ((List.perm_nodupKeys hperm).mpr hwf0)).perm hperm
      have hxw0 : x ≠ w0 := by
        obtain ⟨_, _, hmem, _⟩ := hty.multiApp_fvar_inv
        intro hEq; subst hEq
        exact hw0 (by
          rw [Context.dom, List.mem_toFinset]
          exact (@List.mem_keys ℕ (fun _ ↦ STy) x _).mpr ⟨_, hmem⟩)
      have hSH_w0 : (substSH K L m (multiApp (fvar x) Ns))[w0 := pi K (symTop K)] =
          substSH K L m (multiApp (fvar x) Ns) :=
        subst_fresh w0 _ _ (by rw [(substSH_typing hK hty).fv_empty]; exact Finset.notMem_empty _)
      have hrange := substSH_head_range hK hw0 hM_ext hxw0
      rw [hSH_w0] at hrange
      obtain ⟨σs, hlen, hmem, hNs_ty⟩ := hty.multiApp_fvar_inv
      rcases hrange with ⟨rfl, _⟩ | ⟨_, hred⟩ | ⟨⟨i, hi, rfl⟩, _⟩ | ⟨_, hred⟩
      · have hτ : arrList σs (kappa K) = kappa K :=
          nodupKeys_eq_of_mem (gammaCtx_wf L (kappa K) m) hmem (mem_gammaCtx_z1 L m _)
        have hσs : σs = [] := arrList_eq_self_iff.mp hτ; subst hσs
        cases Ns with
        | nil => exact InQ.z1
        | cons _ _ => simp at hlen
      · rcases hred with h1 | h1
        · have := pi_injective (by omega) (by omega) (betaEq_trans_steps_l h1 hSH)
          omega
        · have := pi_injective (by omega) (by omega) (betaEq_trans_steps_l h1 hSH)
          omega
      · have hτ : arrList σs (kappa K) = tyR (kappa K) :=
          nodupKeys_eq_of_mem (gammaCtx_wf L (kappa K) m) hmem (mem_gammaCtx_r hi m _)
        have hσs : σs = [kappa K ⤳ kappa K, kappa K] := arrList_eq_arrow2_self_iff.mp hτ
        subst hσs
        rcases Ns with _ | ⟨A, _ | ⟨B, _ | _⟩⟩ <;> simp at hlen
        have hA_norm : IsNormal A := hNs_norm A List.mem_cons_self
        have hB_norm : IsNormal B := hNs_norm B (List.mem_cons_of_mem _ List.mem_cons_self)
        have hA_ty : HasType (gammaCtx L (kappa K) m) A (kappa K ⤳ kappa K) := hNs_ty 0 (by simp)
        have hB_ty : HasType (gammaCtx L (kappa K) m) B (kappa K) := hNs_ty 1 (by simp)
        have hA_sh := substSH_typing hK hA_ty
        have hB_sh := substSH_typing hK hB_ty
        obtain ⟨c₁, hc₁, hAred⟩ := closed_typed_kappa_reduces_pi
          (Typing.app hA_sh (pi_typing (i := symTop K) (by omega) List.nodupKeys_nil))
        obtain ⟨c₂, hc₂, hBred⟩ := closed_typed_kappa_reduces_pi hB_sh
        have hSH' : BetaSteps (substSH K L m (multiApp (fvar (varR i)) [A, B]))
            (if c₁ = symBullet K ∧ c₂ = 1 then pi K 1 else pi K (symBot K)) := by
          simp only [multiApp, substSH_app, substSH_r hK hi]
          exact termHR_app_betaSteps hK hA_sh.lc hB_sh.lc hc₁ hc₂ hAred hBred
        have heq_sh := betaEq_trans_steps_l hSH' hSH
        have hc12 : c₁ = symBullet K ∧ c₂ = 1 := by
          by_contra hnc
          simp only [hnc, ↓reduceIte] at heq_sh
          have := pi_injective (by omega) (by omega) heq_sh
          omega
        rcases hc12 with ⟨rfl, rfl⟩
        have hB_sh_eq : BetaEq (substSH K L m B) (pi K 1) := betaSteps_to_betaEq hBred
        have hA_sh_eq : BetaEq (.app (substSH K L m A) (pi K (symTop K))) (pi K (symBullet K)) :=
          betaSteps_to_betaEq hAred
        have hSF_AB : BetaEq (.app (substSF L m A) (substSF L m B)) (fvar varU) := by
          simp only [multiApp, substSF_app, substSF_r hi] at hSF
          have hs1 : BetaStep (.app (.app termI (substSF L m A)) (substSF L m B))
              (.app (substSF L m A) (substSF L m B)) :=
            Xi.appR (substSF_lc hB_ty.lc) (termI_app_step (substSF_lc hA_ty.lc))
          exact betaEq_trans_steps_l (Relation.ReflTransGen.single hs1) hSF
        have hB_sz : termSize B ≤ n := by
          simp only [multiApp, termSize_app] at hle; have := termSize_pos A; omega
        rcases IsNormal.cases hA_ty.lc hA_norm with ⟨A', rfl, hA'n⟩ | ⟨y, As, rfl, _⟩
        · obtain ⟨w, hw⟩ := HasFresh.fresh_exists
            (Context.dom (gammaCtx L (kappa K) m) ∪ A'.fv ∪ {varU})
          have hwΓ : w ∉ Context.dom (gammaCtx L (kappa K) m) :=
            fun hc ↦ hw (Finset.mem_union_left _ (Finset.mem_union_left _ hc))
          have hwA' : w ∉ A'.fv :=
            fun hc ↦ hw (Finset.mem_union_left _ (Finset.mem_union_right _ hc))
          have hwu : w ≠ varU :=
            fun hc ↦ hw (Finset.mem_union_right _ (Finset.mem_singleton.mpr hc))
          have hA'w_ty : HasType (⟨w, kappa K⟩ :: gammaCtx L (kappa K) m)
              (A' ^ fvar w) (kappa K) := hA_ty.abs_open_fresh hwΓ
          have hA'w_norm : IsNormal (A' ^ fvar w) := hA'n w hwA'
          have hw_not_envF : ∀ p ∈ envSF L m, p.1 ≠ w := fun p hp hEq ↦
            hwΓ (hEq ▸ envSF_fst_mem_gammaCtx_dom L m (kappa K) hp)
          have hw_not_envH : ∀ p ∈ envSH K L m, p.1 ≠ w := by
            intro p hp
            have : p.1 ∈ (envSF L m).map Prod.fst := by
              rw [← envSH_keys_eq_envSF K L m]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
            obtain ⟨q, hq, hEq⟩ := List.mem_map.mp this
            rw [← hEq]; exact hw_not_envF q hq
          have hw_not_sfA' : w ∉ (substSF L m A').fv := fun hc ↦ by
            rcases Finset.mem_union.mp (substSF_fv_subset A' hc) with h1 | h2
            · exact hwA' h1
            · exact hwu (Finset.mem_singleton.mp h2)
          have hw_not_shA' : w ∉ (substSH K L m A').fv := fun hc ↦ by
            have h1 := hA_sh.fv_empty
            rw [substSH_abs, Term.fv] at h1
            rw [h1] at hc; exact Finset.notMem_empty _ hc
          have hSF_sub : BetaEq ((substSF L m (A' ^ fvar w))[w := substSF L m B]) (fvar varU) := by
            have hopen : substSF L m (A' ^ fvar w) = (substSF L m A') ^ fvar w := by
              rw [substSF_eq_applyEnv, substSF_eq_applyEnv,
                applyEnv_open_comm (envSF_rhs_lc L m),
                applyEnv_fvar_of_not_mem hw_not_envF]
            rw [hopen, ← subst_intro w (substSF L m B) (substSF L m A') hw_not_sfA']
            have hbeta : BetaStep (.app (substSF L m A'.abs) (substSF L m B))
                ((substSF L m A') ^ substSF L m B) := by
              rw [substSF_abs]
              exact Xi.base (Beta.beta (by simpa [substSF_abs] using substSF_lc hA_ty.lc)
                (substSF_lc hB_ty.lc))
            exact betaEq_trans_steps_l (Relation.ReflTransGen.single hbeta) hSF_AB
          have hSH_sub : BetaEq ((substSH K L m (A' ^ fvar w))[w := pi K (symTop K)])
              (pi K (symBullet K)) := by
            have hopen : substSH K L m (A' ^ fvar w) = (substSH K L m A') ^ fvar w := by
              rw [substSH_eq_applyEnv, substSH_eq_applyEnv,
                applyEnv_open_comm (envSH_rhs_lc hK L m),
                applyEnv_fvar_of_not_mem hw_not_envH]
            rw [hopen, ← subst_intro w (pi K (symTop K)) (substSH K L m A') hw_not_shA']
            have hbeta : BetaStep (.app (substSH K L m A'.abs) (pi K (symTop K)))
                ((substSH K L m A') ^ pi K (symTop K)) := by
              rw [substSH_abs]
              exact Xi.base (Beta.beta (by simpa [substSH_abs] using hA_sh.lc)
                (pi_lc (K := K) (i := symTop K) (by omega)))
            exact betaEq_trans_steps_l (Relation.ReflTransGen.single hbeta) hA_sh_eq
          rcases IsNormal.cases hA'w_ty.lc hA'w_norm with ⟨D, hD, _⟩ | ⟨y, Ys, hY, hYs_norm⟩
          · rw [hD, substSF_abs, subst_abs] at hSF_sub
            exact absurd hSF_sub not_abs_betaEq_fvar
          · rw [hY] at hA'w_ty hSF_sub hSH_sub
            by_cases hyw : y = w
            · subst hyw
              obtain ⟨τs, hτlen, hy_mem, _⟩ := hA'w_ty.multiApp_fvar_inv
              have hτ : arrList τs (kappa K) = kappa K :=
                nodupKeys_eq_of_mem hA'w_ty.wf hy_mem List.mem_cons_self
              have hτs : τs = [] := arrList_eq_self_iff.mp hτ; subst hτs
              cases Ys with
              | nil =>
                simp only [multiApp, substSH_eq_applyEnv, applyEnv_fvar_of_not_mem hw_not_envH,
                  subst_fvar, ↓reduceIte] at hSH_sub
                have := pi_injective (by omega) (by omega) hSH_sub
                omega
              | cons _ _ => simp at hτlen
            · rcases substSH_head_range hK hwΓ hA'w_ty hyw with
                ⟨_, hred⟩ | ⟨_, hred⟩ | ⟨_, hred⟩ | ⟨⟨j, hj, rfl⟩, _⟩
              · have := pi_injective (by omega) (by omega) (betaEq_trans_steps_l hred hSH_sub)
                omega
              · rcases hred with h1 | h1
                · have := pi_injective (by omega) (by omega) (betaEq_trans_steps_l h1 hSH_sub)
                  omega
                · have := pi_injective (by omega) (by omega) (betaEq_trans_steps_l h1 hSH_sub)
                  omega
              · rcases hred with h1 | h1
                · have := pi_injective (by omega) (by omega) (betaEq_trans_steps_l h1 hSH_sub)
                  omega
                · have := pi_injective (by omega) (by omega) (betaEq_trans_steps_l h1 hSH_sub)
                  omega
              · obtain ⟨τs, hτlen, hy_mem, hYs_ty⟩ := hA'w_ty.multiApp_fvar_inv
                have hτ : arrList τs (kappa K) = tyP (kappa K) :=
                  nodupKeys_eq_of_mem hA'w_ty.wf hy_mem
                    (List.mem_cons_of_mem _ (mem_gammaCtx_p hj _))
                have hτs : τs = [kappa K] := arrList_eq_arrow_self_iff.mp hτ; subst hτs
                rcases Ys with _ | ⟨C, _ | _⟩ <;> simp at hτlen
                have hC_norm : IsNormal C := hYs_norm C List.mem_cons_self
                have hC_ty := hYs_ty 0 (by simp)
                have hC_sh : HasType [] ((substSH K L m C)[w := pi K (symTop K)]) (kappa K) :=
                  Typing.typing_subst_head (substSH_typing_ext hK hwΓ hC_ty)
                    (pi_typing (by omega) List.nodupKeys_nil)
                obtain ⟨c, hc, hCred⟩ := closed_typed_kappa_reduces_pi hC_sh
                have hδred : BetaSteps
                    ((substSH K L m (multiApp (fvar (varP j)) [C]))[w := pi K (symTop K)])
                    (if c = symTop K then pi K (symBullet K) else pi K (symBot K)) := by
                  simp only [multiApp, substSH_app, substSH_p hK hj, subst_app]
                  rw [subst_fresh w (delta K (symBullet K)) _
                      (by rw [delta_fv (by omega)]; exact Finset.notMem_empty _)]
                  exact (betaSteps_app_r (delta_lc (by omega)) hCred).trans
                    (delta_app_pi_gen (by omega) hc)
                have heq_δ := betaEq_trans_steps_l hδred hSH_sub
                have hc_top : c = symTop K := by
                  by_contra hnt
                  simp only [hnt, ↓reduceIte] at heq_δ
                  have := pi_injective (by omega) (by omega) heq_δ
                  omega
                subst hc_top
                have hC_sh_eq : BetaEq ((substSH K L m C)[w := pi K (symTop K)])
                    (pi K (symTop K)) := betaSteps_to_betaEq hCred
                have hC_sf_eq : BetaEq ((substSF L m C)[w := substSF L m B]) (fvar varU) := by
                  simp only [multiApp, substSF_app, substSF_p hj, subst_app] at hSF_sub
                  rw [subst_fresh w termI _
                      (by rw [termI_fv]; exact Finset.notMem_empty _)] at hSF_sub
                  have hlcC : ((substSF L m C)[w := substSF L m B]).LC :=
                    subst_lc (substSF_lc hC_ty.lc) (substSF_lc hB_ty.lc)
                  exact betaEq_trans_steps_l (Relation.ReflTransGen.single (termI_app_step hlcC))
                    hSF_sub
                rcases IsNormal.cases hC_ty.lc hC_norm with ⟨D, rfl, _⟩ | ⟨z, Zs, rfl, _⟩
                · rw [substSF_abs, subst_abs] at hC_sf_eq
                  exact absurd hC_sf_eq not_abs_betaEq_fvar
                · by_cases hzw : z = w
                  · subst hzw
                    obtain ⟨ρs, hρlen, hz_mem, _⟩ := hC_ty.multiApp_fvar_inv
                    have hρ : arrList ρs (kappa K) = kappa K :=
                      nodupKeys_eq_of_mem hC_ty.wf hz_mem List.mem_cons_self
                    have hρs : ρs = [] := arrList_eq_self_iff.mp hρ; subst hρs
                    cases Zs with
                    | nil =>
                      have hA'_eq : A' = .app (fvar (varP j)) (.bvar 0) := by
                        have hcl : A' = (A' ^ fvar z)⟦0 ↜ z⟧ := open_close z A' 0 hwA'
                        rw [hY] at hcl
                        simp only [multiApp, closeRec_app, closeRec_fvar, ↓reduceIte] at hcl
                        have hne : z ≠ varP j := Ne.symm hyw
                        simpa [hne] using hcl
                      subst hA'_eq
                      have hB_sf : BetaEq (substSF L m B) (fvar varU) := by
                        simpa only [multiApp, substSF_eq_applyEnv,
                          applyEnv_fvar_of_not_mem hw_not_envF, subst_fvar,
                          ↓reduceIte] using hC_sf_eq
                      exact InQ.rule_eta hi hj (ih B hB_sz hB_norm hB_ty hB_sf hB_sh_eq)
                    | cons _ _ => simp at hρlen
                  · rcases substSH_head_range hK hwΓ hC_ty hzw with
                      ⟨_, hred⟩ | ⟨_, hred⟩ | ⟨_, hred⟩ | ⟨_, hred⟩
                    · have := pi_injective (by omega) (by omega)
                        (betaEq_trans_steps_l hred hC_sh_eq)
                      omega
                    · rcases hred with h1 | h1
                      · have := pi_injective (by omega) (by omega)
                          (betaEq_trans_steps_l h1 hC_sh_eq)
                        omega
                      · have := pi_injective (by omega) (by omega)
                          (betaEq_trans_steps_l h1 hC_sh_eq)
                        omega
                    · rcases hred with h1 | h1
                      · have := pi_injective (by omega) (by omega)
                          (betaEq_trans_steps_l h1 hC_sh_eq)
                        omega
                      · have := pi_injective (by omega) (by omega)
                          (betaEq_trans_steps_l h1 hC_sh_eq)
                        omega
                    · rcases hred with h1 | h1
                      · have := pi_injective (by omega) (by omega)
                          (betaEq_trans_steps_l h1 hC_sh_eq)
                        omega
                      · have := pi_injective (by omega) (by omega)
                          (betaEq_trans_steps_l h1 hC_sh_eq)
                        omega
        · obtain ⟨τs, hτlen, hy_mem, hAs_ty⟩ := hA_ty.multiApp_fvar_inv
          rcases mem_gammaCtx_cases hy_mem with
            ⟨rfl, hτ⟩ | ⟨rfl, hτ⟩ | ⟨rfl, hτ⟩ | ⟨k, hk, rfl, hτ⟩ | ⟨j, hj, rfl, hτ⟩
          · have hsz := congrArg tySize hτ; rw [tySize_arrList, tyZ1_eq] at hsz
            simp only [tySize_arrow] at hsz; have := tySize_pos (kappa K); omega
          · have hτs : τs = [kappa K ⤳ kappa K] := arrList_eq_arrow_self_iff.mp hτ; subst hτs
            rcases As with _ | ⟨C, _ | _⟩ <;> simp at hτlen
            have hC_sh := substSH_typing hK (hAs_ty 0 (by simp))
            have hred : BetaSteps
                (.app (substSH K L m (multiApp (fvar varZ0) [C])) (pi K (symTop K)))
                (if symTop K = 1 then pi K (symDollar K) else pi K (symBot K)) := by
              simp only [multiApp, substSH_app, substSH_z0 hK]
              exact termH0_app_betaSteps hK hC_sh.lc (pi_lc (by omega))
                (by omega) Relation.ReflTransGen.refl
            have heq := betaEq_trans_steps_l hred hA_sh_eq
            have hne1 : symTop K ≠ 1 := by omega
            simp only [hne1, ↓reduceIte] at heq
            have := pi_injective (by omega) (by omega) heq
            omega
          · rw [tyZStar_eq] at hτ
            cases τs with
            | nil =>
              have hsz := congrArg tySize hτ
              simp only [arrList_nil, tySize_arrow] at hsz
              have := tySize_pos (kappa K); omega
            | cons τ₁ τs =>
              simp only [arrList_cons, Ty.arrow.injEq] at hτ
              cases τs with
              | nil =>
                have hsz := congrArg tySize hτ.2
                simp only [arrList_nil, tySize_arrow] at hsz
                have := tySize_pos (kappa K); omega
              | cons τ₂ τs =>
                simp only [arrList_cons, Ty.arrow.injEq] at hτ
                have hsz := congrArg tySize hτ.2.2; rw [tySize_arrList] at hsz
                simp only [tySize_arrow] at hsz; have := tySize_pos (kappa K); omega
          · have hτs : τs = [kappa K ⤳ kappa K] := arrList_eq_arrow_self_iff.mp hτ; subst hτs
            rcases As with _ | ⟨C, _ | _⟩ <;> simp at hτlen
            have hC_sh := substSH_typing hK (hAs_ty 0 (by simp))
            obtain ⟨c, hc, hCred⟩ := closed_typed_kappa_reduces_pi
              (Typing.app hC_sh (pi_typing (i := symTop K) (by omega) List.nodupKeys_nil))
            have hred : BetaSteps
                (.app (substSH K L m (multiApp (fvar (varR k)) [C])) (pi K (symTop K)))
                (if c = symBullet K ∧ symTop K = 1 then pi K 1 else pi K (symBot K)) := by
              simp only [multiApp, substSH_app, substSH_r hK hk]
              exact termHR_app_betaSteps hK hC_sh.lc (pi_lc (by omega))
                hc (by omega) hCred Relation.ReflTransGen.refl
            have heq := betaEq_trans_steps_l hred hA_sh_eq
            have hne1 : symTop K ≠ 1 := by omega
            simp only [hne1, and_false, ↓reduceIte] at heq
            have := pi_injective (by omega) (by omega) heq
            omega
          · have hτs : τs = [] := arrList_eq_self_iff.mp hτ; subst hτs
            cases As with
            | nil =>
              simp only [multiApp] at hSF_AB ⊢
              rw [substSF_p hj] at hSF_AB
              have hB_sf : BetaEq (substSF L m B) (fvar varU) :=
                betaEq_trans_steps_l (Relation.ReflTransGen.single
                  (termI_app_step (substSF_lc hB_ty.lc))) hSF_AB
              exact InQ.rule_p hi hj (ih B hB_sz hB_norm hB_ty hB_sf hB_sh_eq)
            | cons _ _ => simp at hτlen
      · rcases hred with h1 | h1
        · have := pi_injective (by omega) (by omega) (betaEq_trans_steps_l h1 hSH)
          omega
        · have := pi_injective (by omega) (by omega) (betaEq_trans_steps_l h1 hSH)
          omega

/-- Lemma `lem:ring1`: syntactic characterization of `R_m`. -/
theorem inR_of_sf_sh {K L m : ℕ} (hK : 1 ≤ K) {M : LTerm}
    (hnorm : IsNormal M)
    (hty : HasType (gammaCtx L (kappa K) m) M (kappa K))
    (hSF : BetaEq (substSF L m M) (fvar varU))
    (hSH : BetaEq (substSH K L m M) (pi K (symDollar K))) :
    InR L m M := by
  have hs := sym_order K
  suffices ∀ n (m : ℕ) (M : LTerm), termSize M ≤ n → IsNormal M →
      HasType (gammaCtx L (kappa K) m) M (kappa K) →
      BetaEq (substSF L m M) (fvar varU) →
      BetaEq (substSH K L m M) (pi K (symDollar K)) →
      InR L m M from this (termSize M) m M le_rfl hnorm hty hSF hSH
  intro n
  induction n with
  | zero => intro m M hle; have := termSize_pos M; omega
  | succ n ih =>
    intro m M hle hnorm hty hSF hSH
    rcases IsNormal.cases hty.lc hnorm with ⟨B, rfl, _⟩ | ⟨x, Ns, rfl, hNs_norm⟩
    · rw [substSF_abs] at hSF
      exact absurd hSF not_abs_betaEq_fvar
    · obtain ⟨w0, hw0⟩ := HasFresh.fresh_exists (Context.dom (gammaCtx L (kappa K) m))
      have hM_ext : HasType (⟨w0, kappa K⟩ :: gammaCtx L (kappa K) m)
          (multiApp (fvar x) Ns) (kappa K) := by
        have hperm : ((gammaCtx L (kappa K) m ++ [⟨w0, kappa K⟩]) : Ctx).Perm
            (⟨w0, kappa K⟩ :: gammaCtx L (kappa K) m) :=
          List.perm_append_singleton (⟨w0, kappa K⟩ : (_ : ℕ) × STy) _
        have hwf0 : (⟨w0, kappa K⟩ :: gammaCtx L (kappa K) m)✓ :=
          List.nodupKeys_cons.mpr ⟨by simpa [Context.dom] using hw0, gammaCtx_wf L (kappa K) m⟩
        exact (Typing.weaken hty ((List.perm_nodupKeys hperm).mpr hwf0)).perm hperm
      have hxw0 : x ≠ w0 := by
        obtain ⟨_, _, hmem, _⟩ := hty.multiApp_fvar_inv
        intro hEq; subst hEq
        exact hw0 (by
          rw [Context.dom, List.mem_toFinset]
          exact (@List.mem_keys ℕ (fun _ ↦ STy) x _).mpr ⟨_, hmem⟩)
      have hSH_w0 : (substSH K L m (multiApp (fvar x) Ns))[w0 := pi K (symTop K)] =
          substSH K L m (multiApp (fvar x) Ns) :=
        subst_fresh w0 _ _ (by rw [(substSH_typing hK hty).fv_empty]; exact Finset.notMem_empty _)
      have hrange := substSH_head_range hK hw0 hM_ext hxw0
      rw [hSH_w0] at hrange
      obtain ⟨σs, hlen, hmem, hNs_ty⟩ := hty.multiApp_fvar_inv
      rcases hrange with ⟨_, hred⟩ | ⟨hx0s, _⟩ | ⟨_, hred⟩ | ⟨_, hred⟩
      · have := pi_injective (by omega) (by omega) (betaEq_trans_steps_l hred hSH)
        omega
      · rcases hx0s with rfl | rfl
        · have hτ : arrList σs (kappa K) = tyZ0 (kappa K) :=
            nodupKeys_eq_of_mem (gammaCtx_wf L (kappa K) m) hmem (mem_gammaCtx_z0 L m _)
          have hσs : σs = [kappa K ⤳ kappa K, kappa K] := arrList_eq_arrow2_self_iff.mp hτ
          subst hσs
          rcases Ns with _ | ⟨A, _ | ⟨B, _ | _⟩⟩ <;> simp at hlen
          have hB_norm : IsNormal B := hNs_norm B (List.mem_cons_of_mem _ List.mem_cons_self)
          have hA_ty : HasType (gammaCtx L (kappa K) m) A (kappa K ⤳ kappa K) := hNs_ty 0 (by simp)
          have hB_ty : HasType (gammaCtx L (kappa K) m) B (kappa K) := hNs_ty 1 (by simp)
          have hA_sh := substSH_typing hK hA_ty; have hB_sh := substSH_typing hK hB_ty
          obtain ⟨c, hc, hBred⟩ := closed_typed_kappa_reduces_pi hB_sh
          have hSH' : BetaSteps (substSH K L m (multiApp (fvar varZ0) [A, B]))
              (if c = 1 then pi K (symDollar K) else pi K (symBot K)) := by
            simp only [multiApp, substSH_app, substSH_z0 hK]
            exact termH0_app_betaSteps hK hA_sh.lc hB_sh.lc hc hBred
          have heq := betaEq_trans_steps_l hSH' hSH
          have hc1 : c = 1 := by
            by_contra hnc; simp only [hnc, ↓reduceIte] at heq
            have := pi_injective (by omega) (by omega) heq
            omega
          subst hc1
          have hB_sf : BetaEq (substSF L m B) (fvar varU) := by
            simp only [multiApp, substSF_app, substSF_z0] at hSF
            have h1 : BetaStep (.app (Term.abs termI) (substSF L m A)) termI := by
              have hlc0 : (Term.abs termI).LC := LC.abs ∅ termI fun _ _ ↦ by
                simpa [open'] using termI_lc
              have hb := Xi.base (Beta.beta hlc0 (substSF_lc (L := L) (m := m) hA_ty.lc))
              simpa [open'] using hb
            have h12 : BetaSteps (.app (.app (Term.abs termI) (substSF L m A)) (substSF L m B))
                (substSF L m B) :=
              Relation.ReflTransGen.head (Xi.appR (substSF_lc hB_ty.lc) h1)
                (Relation.ReflTransGen.single (termI_app_step (substSF_lc hB_ty.lc)))
            exact betaEq_trans_steps_l h12 hSF
          exact InR.z0 (inQ_of_sf_sh hK hB_norm hB_ty hB_sf (betaSteps_to_betaEq hBred))
        · have hτ : arrList σs (kappa K) = tyZStar (kappa K) :=
            nodupKeys_eq_of_mem (gammaCtx_wf L (kappa K) m) hmem (mem_gammaCtx_zStar L m _)
          have hσs : σs = [kappa K ⤳ kappa K, (kappa K ⤳ kappa K) ⤳ kappa K] :=
            arrList_eq_arrow2_self_iff.mp hτ
          subst hσs
          rcases Ns with _ | ⟨A, _ | ⟨B, _ | _⟩⟩ <;> simp at hlen
          have hB_norm : IsNormal B := hNs_norm B (List.mem_cons_of_mem _ List.mem_cons_self)
          have hA_ty : HasType (gammaCtx L (kappa K) m) A (kappa K ⤳ kappa K) := hNs_ty 0 (by simp)
          have hB_ty : HasType (gammaCtx L (kappa K) m) B ((kappa K ⤳ kappa K) ⤳ kappa K) :=
            hNs_ty 1 (by simp)
          have hA_sh := substSH_typing hK hA_ty; have hB_sh := substSH_typing hK hB_ty
          rcases IsNormal.cases hB_ty.lc hB_norm with ⟨B', rfl, hB'n⟩ | ⟨y, Ys, rfl, _⟩
          · have hfresh : varP m ∉ B'.fv := fun hc ↦
              varP_not_mem_gammaCtx_dom L m (kappa K) (hB_ty.fv_subset hc)
            have hB'p_ty : HasType (gammaCtx L (kappa K) (m + 1)) (B' ^ fvar (varP m)) (kappa K) :=
              hB_ty.abs_open_fresh (varP_not_mem_gammaCtx_dom L m (kappa K))
            have hB'p_norm : IsNormal (B' ^ fvar (varP m)) := hB'n (varP m) hfresh
            have hB'p_sz : termSize (B' ^ fvar (varP m)) ≤ n := by
              rw [termSize_open_fvar]; simp only [multiApp, termSize_app, termSize_abs] at hle
              have := termSize_pos A; omega
            obtain ⟨c, hc, hBd_red⟩ := closed_typed_kappa_reduces_pi
              (Typing.app hB_sh (delta_typing (i := symBullet K) (by omega) List.nodupKeys_nil))
            have hSH' : BetaSteps (substSH K L m (multiApp (fvar varZStar) [A, B'.abs]))
                (if c = symDollar K then pi K (symDollar K) else pi K (symBot K)) := by
              simp only [multiApp, substSH_app, substSH_zStar hK]
              exact termHStar_app_betaSteps hA_sh.lc hB_sh.lc hc hBd_red
            have heq := betaEq_trans_steps_l hSH' hSH
            have hcd : c = symDollar K := by
              by_contra hnc; simp only [hnc, ↓reduceIte] at heq
              have := pi_injective (by omega) (by omega) heq
              omega
            subst hcd
            have hp_not_envF : ∀ p ∈ envSF L m, p.1 ≠ varP m := fun p hp hEq ↦ by
              have h1 := envSF_keys_nodup L (m + 1)
              rw [envSF_succ] at h1
              simp only [List.map_cons, List.nodup_cons] at h1
              exact h1.1 (List.mem_map.mpr ⟨p, hp, hEq⟩)
            have hp_not_envH : ∀ p ∈ envSH K L m, p.1 ≠ varP m := fun p hp hEq ↦ by
              have h1 := envSH_keys_nodup K L (m + 1)
              rw [envSH_succ] at h1
              simp only [List.map_cons, List.nodup_cons] at h1
              exact h1.1 (List.mem_map.mpr ⟨p, hp, hEq⟩)
            have hp_not_shB' : varP m ∉ (substSH K L m B').fv := fun hmem ↦ by
              have he := hB_sh.fv_empty
              rw [substSH_abs, Term.fv] at he
              rw [he] at hmem; exact Finset.notMem_empty _ hmem
            have hp_not_sfB' : varP m ∉ (substSF L m B').fv := fun hc ↦ by
              rcases Finset.mem_union.mp (substSF_fv_subset B' hc) with hc | hc
              · exact hfresh hc
              · exact varP_ne_varU m (Finset.mem_singleton.mp hc)
            have hB'p_sh : BetaEq (substSH K L (m + 1) (B' ^ fvar (varP m)))
                (pi K (symDollar K)) := by
              have heq_sub : substSH K L (m + 1) (B' ^ fvar (varP m)) =
                  (substSH K L m B') ^ delta K (symBullet K) := by
                rw [substSH_succ, substSH_eq_applyEnv, substSH_eq_applyEnv,
                  applyEnv_open_comm (envSH_rhs_lc hK L m),
                  applyEnv_fvar_of_not_mem hp_not_envH,
                  ← subst_intro (varP m) (delta K (symBullet K)) (applyEnv (envSH K L m) B')
                    hp_not_shB']
              rw [heq_sub]
              have hbeta : BetaStep (.app (substSH K L m B'.abs) (delta K (symBullet K)))
                  ((substSH K L m B') ^ delta K (symBullet K)) := by
                rw [substSH_abs]
                exact Xi.base (Beta.beta (by simpa [substSH_abs] using hB_sh.lc)
                  (delta_lc (K := K) (i := symBullet K) (by omega)))
              exact betaEq_trans_steps_l (Relation.ReflTransGen.single hbeta)
                (betaSteps_to_betaEq hBd_red)
            have hB'p_sf : BetaEq (substSF L (m + 1) (B' ^ fvar (varP m))) (fvar varU) := by
              have heq_sub : substSF L (m + 1) (B' ^ fvar (varP m)) =
                  (substSF L m B') ^ termI := by
                rw [substSF_succ, substSF_eq_applyEnv, substSF_eq_applyEnv,
                  applyEnv_open_comm (envSF_rhs_lc L m),
                  applyEnv_fvar_of_not_mem hp_not_envF,
                  ← subst_intro (varP m) termI (applyEnv (envSF L m) B') hp_not_sfB']
              rw [heq_sub]
              simp only [multiApp, substSF_app, substSF_zStar] at hSF
              have hlc_zStar : (Term.abs (Term.abs (.app (.bvar 0) termI))).LC :=
                LC.abs ∅ _ fun _ _ ↦ LC.abs ∅ _ fun g _ ↦ by
                  simpa [open', openRec_abs, openRec_app, openRec_bvar] using
                    LC.app (LC.fvar g) termI_lc
              have hs1 : BetaStep
                  (.app (Term.abs (Term.abs (.app (.bvar 0) termI))) (substSF L m A))
                  (Term.abs (.app (.bvar 0) termI)) := by
                have hb := Xi.base (Beta.beta hlc_zStar (substSF_lc (L := L) (m := m) hA_ty.lc))
                simpa [open', openRec_abs, openRec_app, openRec_bvar] using hb
              have hlc_g : (Term.abs (.app (.bvar 0) termI)).LC := betaStep_lc_right hs1
              have hs2 : BetaStep (.app (Term.abs (.app (.bvar 0) termI)) (substSF L m B'.abs))
                  (.app (substSF L m B'.abs) termI) := by
                have hb := Xi.base (Beta.beta hlc_g (substSF_lc (L := L) (m := m) hB_ty.lc))
                simpa [open', openRec_app, openRec_bvar] using hb
              have hs3 : BetaStep (.app (substSF L m B'.abs) termI)
                  ((substSF L m B') ^ termI) := by
                rw [substSF_abs]
                exact Xi.base (Beta.beta (by simpa [substSF_abs] using substSF_lc hB_ty.lc)
                  termI_lc)
              have h123 : BetaSteps
                  (.app (.app (Term.abs (Term.abs (.app (.bvar 0) termI))) (substSF L m A))
                    (substSF L m B'.abs))
                  ((substSF L m B') ^ termI) :=
                Relation.ReflTransGen.head (Xi.appR (substSF_lc hB_ty.lc) hs1)
                  (Relation.ReflTransGen.head hs2 (Relation.ReflTransGen.single hs3))
              exact betaEq_trans_steps_l h123 hSF
            exact InR.zStar hfresh (ih (m + 1) (B' ^ fvar (varP m)) hB'p_sz hB'p_norm hB'p_ty
              hB'p_sf hB'p_sh)
          · obtain ⟨τs, _, hy_mem, _⟩ := hB_ty.multiApp_fvar_inv
            have hτ : arrList τs ((kappa K ⤳ kappa K) ⤳ kappa K) = tyZ1 (kappa K) ∨
                arrList τs ((kappa K ⤳ kappa K) ⤳ kappa K) = tyZ0 (kappa K) ∨
                arrList τs ((kappa K ⤳ kappa K) ⤳ kappa K) = tyZStar (kappa K) ∨
                arrList τs ((kappa K ⤳ kappa K) ⤳ kappa K) = tyR (kappa K) ∨
                arrList τs ((kappa K ⤳ kappa K) ⤳ kappa K) = tyP (kappa K) := by
              rcases mem_gammaCtx_cases hy_mem with
                ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
            exact absurd rfl (arrList_ne_tyZStar_arg hτ)
      · rcases hred with h1 | h1
        · have := pi_injective (by omega) (by omega) (betaEq_trans_steps_l h1 hSH)
          omega
        · have := pi_injective (by omega) (by omega) (betaEq_trans_steps_l h1 hSH)
          omega
      · rcases hred with h1 | h1
        · have := pi_injective (by omega) (by omega) (betaEq_trans_steps_l h1 hSH)
          omega
        · have := pi_injective (by omega) (by omega) (betaEq_trans_steps_l h1 hSH)
          omega

/-! ### Peeling `L + 4` Abstractions and Theorem `thm:shape` -/

/-- Any closed normal form of type `sigmaType L α` must begin with `L + 4` abstractions
`closeList (shapeVars L) N` where `N` is normal and typed in `gammaCtx L α 1`. -/
theorem peel_sigmaType_normal {L : ℕ} {α : STy} {M : LTerm}
    (hty : HasType [] M (sigmaType L α)) (hnorm : IsNormal M) :
    ∃ N : LTerm,
      M = closeList (shapeVars L) N ∧
      IsNormal N ∧
      HasType (gammaCtx L α 1) N α := by
  have must_be_abs_of_tySize : ∀ {Γ : Ctx} {T : LTerm} {σ₁ σ₂ : STy},
      HasType Γ T (σ₁ ⤳ σ₂) → IsNormal T →
      (∀ p ∈ Γ, tySize p.2 < tySize (σ₁ ⤳ σ₂)) →
      ∃ B : LTerm, T = B.abs := by
    intro Γ T σ₁ σ₂ hT hTn hlt
    rcases IsNormal.cases hT.lc hTn with ⟨B, rfl, _⟩ | ⟨x, Ns, rfl, _⟩
    · exact ⟨B, rfl⟩
    · obtain ⟨τs, _, hmem, _⟩ := hT.multiApp_fvar_inv
      have h1 := hlt _ hmem
      rw [tySize_arrList] at h1
      omega
  have peel_r : ∀ (k : ℕ), k ≤ L →
      ∀ (Γ : Ctx) (T : LTerm),
        (∀ p ∈ Γ, p.2 = tyR α) →
        (∀ i, k ≤ i → i < L → varR i ∉ Context.dom Γ) →
        HasType Γ T (arrN (L - k) (tyR α) (tyZ0 α ⤳ tyZ1 α ⤳ tyZStar α ⤳ tyP α ⤳ α)) →
        IsNormal T →
        ∃ T' : LTerm,
          T = closeList ((List.range' k (L - k)).map varR) T' ∧
          IsNormal T' ∧
          HasType ((((List.range' k (L - k)).map fun i ↦
              (⟨varR i, tyR α⟩ : (_ : ℕ) × STy)).reverse) ++ Γ)
            T' (tyZ0 α ⤳ tyZ1 α ⤳ tyZStar α ⤳ tyP α ⤳ α) := by
    intro k hk
    generalize hd : L - k = d
    induction d generalizing k with
    | zero =>
      intro Γ T _ _ hT hTn
      exact ⟨T, rfl, hTn, by simpa using hT⟩
    | succ d ih =>
      intro Γ T hΓty hΓfresh hT hTn
      have hkl : k < L := by omega
      have hlt : ∀ p ∈ Γ, tySize p.2 <
          tySize (tyR α ⤳ arrN d (tyR α) (tyZ0 α ⤳ tyZ1 α ⤳ tyZStar α ⤳ tyP α ⤳ α)) := by
        intro p hp
        rw [hΓty p hp]
        simp only [tySize_arrow]
        have := tySize_pos (arrN d (tyR α) (tyZ0 α ⤳ tyZ1 α ⤳ tyZStar α ⤳ tyP α ⤳ α))
        omega
      obtain ⟨B, rfl⟩ := must_be_abs_of_tySize hT hTn hlt
      have hfresh_k : varR k ∉ Context.dom Γ := hΓfresh k le_rfl hkl
      have hB_fv : varR k ∉ B.fv := fun hc ↦ hfresh_k (hT.fv_subset hc)
      have hB_ty : HasType (⟨varR k, tyR α⟩ :: Γ) (B ^ fvar (varR k))
          (arrN d (tyR α) (tyZ0 α ⤳ tyZ1 α ⤳ tyZStar α ⤳ tyP α ⤳ α)) :=
        hT.abs_open_fresh hfresh_k
      have hB_norm : IsNormal (B ^ fvar (varR k)) := hTn.open_abs hB_fv
      obtain ⟨T', hT'_eq, hT'_norm, hT'_ty⟩ :=
        ih (k + 1) (by omega) (by omega) (⟨varR k, tyR α⟩ :: Γ) (B ^ fvar (varR k))
          (fun p hp ↦ by
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · rfl
            · exact hΓty p hp)
          (fun i hik hiL hc ↦ by
            simp only [Context.dom, List.keys_cons, List.toFinset_cons, Finset.mem_insert] at hc
            rcases hc with hEq | hc
            · simp only [varR_eq_iff] at hEq; omega
            · exact hΓfresh i (by omega) hiL hc)
          hB_ty hB_norm
      refine ⟨T', ?_, hT'_norm, ?_⟩
      · have hcl : B = (closeList ((List.range' (k + 1) d).map varR) T') ^* (varR k) := by
          rw [← hT'_eq]; exact open_close (varR k) B 0 hB_fv
        simp only [List.range'_succ, List.map_cons, closeList_cons, hcl]
      · simpa only [List.range'_succ, List.map_cons, List.reverse_cons, List.append_assoc,
          List.singleton_append] using hT'_ty
  obtain ⟨T0, hT0_eq, hT0_norm, hT0_ty⟩ := peel_r 0 (Nat.zero_le L) [] M
    (fun _ h ↦ by cases h) (fun _ _ _ h ↦ by simp [Context.dom] at h)
    (by rw [sigmaType_eq_arrN] at hty; simpa using hty) hnorm
  simp only [Nat.sub_zero, List.append_nil] at hT0_eq hT0_ty
  rw [← List.range_eq_range'] at hT0_eq hT0_ty
  set Γr : Ctx := ((List.range L).map fun i ↦ (⟨varR i, tyR α⟩ : (_ : ℕ) × STy)).reverse
  have hΓr_ty : ∀ p ∈ Γr, p.2 = tyR α := fun p hp ↦ by
    simp only [Γr, List.mem_reverse, List.mem_map, List.mem_range] at hp
    obtain ⟨i, _, rfl⟩ := hp; rfl
  have hnot_Γr : ∀ x, (∀ i < L, varR i ≠ x) → x ∉ Context.dom Γr := fun x hx hc ↦ by
    simp only [Γr, Context.dom, List.mem_toFinset, List.mem_keys, List.mem_reverse, List.mem_map,
      List.mem_range] at hc
    obtain ⟨_, i, hi, hEq⟩ := hc
    exact hx i hi (congrArg Sigma.fst hEq)
  have hz0_fresh : varZ0 ∉ Context.dom Γr := hnot_Γr varZ0 fun i _ ↦ varR_ne_varZ0 i
  obtain ⟨B0, rfl⟩ := must_be_abs_of_tySize hT0_ty hT0_norm (fun p hp ↦ by
    rw [hΓr_ty p hp, tyR_eq, tyZ0_eq, tyZ1_eq, tyZStar_eq, tyP_eq]
    simp only [tySize_arrow]
    have := tySize_pos α; omega)
  have hB0_fv : varZ0 ∉ B0.fv := fun hc ↦ hz0_fresh (hT0_ty.fv_subset hc)
  have hT1_ty := hT0_ty.abs_open_fresh hz0_fresh
  have hT1_norm := hT0_norm.open_abs hB0_fv
  have hz1_fresh : varZ1 ∉ Context.dom (⟨varZ0, tyZ0 α⟩ :: Γr) := by
    simp only [Context.dom, List.keys_cons, List.toFinset_cons, Finset.mem_insert, not_or]
    exact ⟨varZ1_ne_varZ0, hnot_Γr varZ1 fun i _ ↦ varR_ne_varZ1 i⟩
  obtain ⟨B1, hB1⟩ := must_be_abs_of_tySize hT1_ty hT1_norm (fun p hp ↦ by
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · rw [tyZ0_eq, tyZ1_eq, tyZStar_eq, tyP_eq]; simp only [tySize_arrow]
      have := tySize_pos α; omega
    · rw [hΓr_ty p hp, tyR_eq, tyZ1_eq, tyZStar_eq, tyP_eq]; simp only [tySize_arrow]
      have := tySize_pos α; omega)
  rw [hB1] at hT1_ty hT1_norm
  have hB1_fv : varZ1 ∉ B1.fv := fun hc ↦ hz1_fresh (hT1_ty.fv_subset hc)
  have hT2_ty := hT1_ty.abs_open_fresh hz1_fresh
  have hT2_norm := hT1_norm.open_abs hB1_fv
  have hzStar_fresh : varZStar ∉ Context.dom (⟨varZ1, tyZ1 α⟩ :: ⟨varZ0, tyZ0 α⟩ :: Γr) := by
    simp only [Context.dom, List.keys_cons, List.toFinset_cons, Finset.mem_insert, not_or]
    exact ⟨varZStar_ne_varZ1, varZStar_ne_varZ0,
      hnot_Γr varZStar fun i _ ↦ varR_ne_varZStar i⟩
  obtain ⟨B2, hB2⟩ := must_be_abs_of_tySize hT2_ty hT2_norm (fun p hp ↦ by
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · rw [tyZ1_eq, tyZStar_eq, tyP_eq]; simp only [tySize_arrow]
      have := tySize_pos α; omega
    · rw [tyZ0_eq, tyZStar_eq, tyP_eq]; simp only [tySize_arrow]
      have := tySize_pos α; omega
    · rw [hΓr_ty p hp, tyR_eq, tyZStar_eq, tyP_eq]; simp only [tySize_arrow]
      have := tySize_pos α; omega)
  rw [hB2] at hT2_ty hT2_norm
  have hB2_fv : varZStar ∉ B2.fv := fun hc ↦ hzStar_fresh (hT2_ty.fv_subset hc)
  have hT3_ty := hT2_ty.abs_open_fresh hzStar_fresh
  have hT3_norm := hT2_norm.open_abs hB2_fv
  have hp0_fresh :
      varP 0 ∉ Context.dom (⟨varZStar, tyZStar α⟩ :: ⟨varZ1, tyZ1 α⟩ :: ⟨varZ0, tyZ0 α⟩ :: Γr) := by
    simp only [Context.dom, List.keys_cons, List.toFinset_cons, Finset.mem_insert, not_or]
    exact ⟨varP_ne_varZStar 0, varP_ne_varZ1 0, varP_ne_varZ0 0,
      hnot_Γr (varP 0) fun i _ ↦ varR_ne_varP i 0⟩
  obtain ⟨B3, hB3⟩ : ∃ B3 : LTerm, B2 ^ fvar varZStar = B3.abs := by
    rcases IsNormal.cases hT3_ty.lc hT3_norm with ⟨B3, hEq, _⟩ | ⟨x, Ns, hEq, _⟩
    · exact ⟨B3, hEq⟩
    · rw [hEq] at hT3_ty
      obtain ⟨τs, _, hmem, _⟩ := hT3_ty.multiApp_fvar_inv
      have hτ : arrList τs ((α ⤳ α) ⤳ α) = tyZ1 α ∨ arrList τs ((α ⤳ α) ⤳ α) = tyZ0 α ∨
          arrList τs ((α ⤳ α) ⤳ α) = tyZStar α ∨ arrList τs ((α ⤳ α) ⤳ α) = tyR α ∨
          arrList τs ((α ⤳ α) ⤳ α) = tyP α := by
        simp only [List.mem_cons] at hmem
        rcases hmem with h1 | h1 | h1 | hp
        · exact Or.inr (Or.inr (Or.inl (eq_of_heq (Sigma.mk.inj h1).2)))
        · exact Or.inl (eq_of_heq (Sigma.mk.inj h1).2)
        · exact Or.inr (Or.inl (eq_of_heq (Sigma.mk.inj h1).2))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hΓr_ty _ hp))))
      exact absurd rfl (arrList_ne_tyZStar_arg hτ)
  rw [hB3] at hT3_ty hT3_norm
  have hB3_fv : varP 0 ∉ B3.fv := fun hc ↦ hp0_fresh (hT3_ty.fv_subset hc)
  have hN_ty := hT3_ty.abs_open_fresh hp0_fresh
  have hN_norm := hT3_norm.open_abs hB3_fv
  set N := B3 ^ fvar (varP 0)
  have hcl3 : B3.abs = closeList [varP 0] N := by
    rw [closeList_cons, closeList_nil, ← open_close_var (varP 0) B3 hB3_fv]
  have hcl2 : B2.abs = closeList [varZStar, varP 0] N := by
    rw [closeList_cons, ← hcl3, ← hB3, ← open_close_var varZStar B2 hB2_fv]
  have hcl1 : B1.abs = closeList [varZ1, varZStar, varP 0] N := by
    rw [closeList_cons, ← hcl2, ← hB2, ← open_close_var varZ1 B1 hB1_fv]
  have hcl0 : B0.abs = closeList [varZ0, varZ1, varZStar, varP 0] N := by
    rw [closeList_cons, ← hcl1, ← hB1, ← open_close_var varZ0 B0 hB0_fv]
  have hM_eq : M = closeList (shapeVars L) N := by
    rw [hT0_eq, hcl0, ← closeList_append, shapeVars_eq_append]
  have hperm : (⟨varP 0, tyP α⟩ :: ⟨varZStar, tyZStar α⟩ :: ⟨varZ1, tyZ1 α⟩ ::
      ⟨varZ0, tyZ0 α⟩ :: Γr).Perm (gammaCtx L α 1) := by
    rw [gammaCtx_succ, gammaCtx_zero, gammaBase_eq]
    refine List.Perm.cons (⟨varP 0, tyP α⟩ : (_ : ℕ) × STy) ?_
    have h1 : ([⟨varZStar, tyZStar α⟩, ⟨varZ1, tyZ1 α⟩, ⟨varZ0, tyZ0 α⟩] ++ Γr : Ctx).Perm
        (Γr ++ [⟨varZStar, tyZStar α⟩, ⟨varZ1, tyZ1 α⟩, ⟨varZ0, tyZ0 α⟩]) :=
      List.perm_append_comm
    have h2 : Γr.Perm ((List.range L).map fun i ↦ ⟨varR i, tyR α⟩) := List.reverse_perm _
    have h3 : ([⟨varZStar, tyZStar α⟩, ⟨varZ1, tyZ1 α⟩, ⟨varZ0, tyZ0 α⟩] : Ctx).Perm
        [⟨varZ0, tyZ0 α⟩, ⟨varZ1, tyZ1 α⟩, ⟨varZStar, tyZStar α⟩] := by
      refine (List.Perm.swap _ _ _).trans ?_
      refine List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) ?_
      exact List.Perm.swap _ _ _
    exact h1.trans (h2.append h3)
  exact ⟨N, hM_eq, hN_norm, hN_ty.perm hperm⟩

/-- Theorem `thm:shape`: any normal-form solution of type `σ_R` satisfying the `S_F` and `S_H`
constraints has the shape `closeList (shapeVars L) N` with `N ∈ R_1`. -/
theorem shape_of_sf_sh {K L : ℕ} (hK : 1 ≤ K) {M : LTerm}
    (hnorm : IsNormal M)
    (hty : HasType [] M (sigmaType L (kappa K)))
    (hSF : BetaEq (multiApp M (sfArgs L)) (fvar varU))
    (hSH : BetaEq (multiApp M (shArgs K L)) (pi K (symDollar K))) :
    ∃ N : LTerm,
      M = closeList (shapeVars L) N ∧
      IsNormal N ∧
      HasType (gammaCtx L (kappa K) 1) N (kappa K) ∧
      InR L 1 N := by
  have hs := sym_order K
  obtain ⟨N, hM_eq, hN_norm, hN_ty⟩ := peel_sigmaType_normal hty hnorm
  have hzip_sf := shapeVars_zip_sfArgs_perm L
  have hzip_sh := shapeVars_zip_shArgs_perm K L
  have hsf_red : BetaSteps (multiApp M (sfArgs L)) (substSF L 1 N) := by
    rw [hM_eq]
    have h1 := betaSteps_multiApp_closeList_applyEnv (xs := shapeVars L) (vals := sfArgs L)
      (by simp) (shapeVars_nodup L) hN_ty.lc
      (fun v hv ↦ by
        rw [sfArgs_eq_append] at hv
        simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
          or_false] at hv
        rcases hv with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl
        · exact termI_lc
        · exact LC.abs ∅ _ fun _ _ ↦ by simpa [open'] using termI_lc
        · exact LC.fvar varU
        · refine LC.abs ∅ _ fun _ _ ↦ LC.abs ∅ _ fun g _ ↦ ?_
          simpa [open', openRec_abs, openRec_app, openRec_bvar] using
            LC.app (LC.fvar g) termI_lc
        · exact termI_lc)
      (fun x hx v hv hc ↦ by
        have hv_sub : v.fv ⊆ {varU} := by
          rw [sfArgs_eq_append] at hv
          simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
            or_false] at hv
          rcases hv with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;> simp [termI_fv, fv]
        have hxu := Finset.mem_singleton.mp (hv_sub hc)
        subst hxu
        rw [shapeVars_eq_append] at hx
        simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with ⟨i, _, h⟩ | h | h | h | h <;> simp at h)
    have hperm_eq : applyEnv ((shapeVars L).zip (sfArgs L)) N = substSF L 1 N := by
      have hnd : (((shapeVars L).zip (sfArgs L)).map Prod.fst).Nodup := by
        rw [List.map_fst_zip (by simp)]; exact shapeVars_nodup L
      have hdisj : ∀ p ∈ (shapeVars L).zip (sfArgs L), ∀ q ∈ (shapeVars L).zip (sfArgs L),
          p.1 ∉ q.2.fv := fun p hp q hq ↦
        envSF_disj L 1 p (hzip_sf.subset hp) q (hzip_sf.subset hq)
      exact applyEnv_perm hzip_sf hnd hdisj N
    rwa [hperm_eq] at h1
  have hsh_red : BetaSteps (multiApp M (shArgs K L)) (substSH K L 1 N) := by
    rw [hM_eq]
    have h1 := betaSteps_multiApp_closeList_applyEnv (xs := shapeVars L) (vals := shArgs K L)
      (by simp) (shapeVars_nodup L) hN_ty.lc
      (fun v hv ↦ by
        rw [shArgs_eq_append] at hv
        simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
          or_false] at hv
        rcases hv with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl
        · exact (termHR_typing hK List.nodupKeys_nil).lc
        · exact (termH0_typing hK List.nodupKeys_nil).lc
        · exact pi_lc (by omega)
        · exact (termHStar_typing List.nodupKeys_nil).lc
        · exact delta_lc (by omega))
      (fun x _ v hv hc ↦ by
        have hv_empty : v.fv = ∅ := by
          rw [shArgs_eq_append] at hv
          simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
            or_false] at hv
          rcases hv with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl
          · exact (termHR_typing hK List.nodupKeys_nil).fv_empty
          · exact (termH0_typing hK List.nodupKeys_nil).fv_empty
          · exact pi_fv
          · exact (termHStar_typing List.nodupKeys_nil).fv_empty
          · exact delta_fv (by omega)
        rw [hv_empty] at hc; exact Finset.notMem_empty _ hc)
    have hperm_eq : applyEnv ((shapeVars L).zip (shArgs K L)) N = substSH K L 1 N := by
      have hnd : (((shapeVars L).zip (shArgs K L)).map Prod.fst).Nodup := by
        rw [List.map_fst_zip (by simp)]; exact shapeVars_nodup L
      have hdisj : ∀ p ∈ (shapeVars L).zip (shArgs K L), ∀ q ∈ (shapeVars L).zip (shArgs K L),
          p.1 ∉ q.2.fv := fun p hp q hq ↦
        envSH_disj hK L 1 p (hzip_sh.subset hp) q (hzip_sh.subset hq)
      exact applyEnv_perm hzip_sh hnd hdisj N
    rwa [hperm_eq] at h1
  have hN_sf : BetaEq (substSF L 1 N) (fvar varU) := betaEq_trans_steps_l hsf_red hSF
  have hN_sh : BetaEq (substSH K L 1 N) (pi K (symDollar K)) := betaEq_trans_steps_l hsh_red hSH
  exact ⟨N, hM_eq, hN_norm, hN_ty, inR_of_sf_sh hK hN_norm hN_ty hN_sf hN_sh⟩

/-! ### Forward Evaluation of `S_F` and `S_H` on `Q_m` and `R_m` -/

theorem inQ_sf_sh {K L m : ℕ} (hK : 1 ≤ K) {M : LTerm} (hQ : InQ L m M) :
    BetaSteps (substSF L m M) (fvar varU) ∧ BetaSteps (substSH K L m M) (pi K 1) := by
  have hs := sym_order K
  induction hQ with
  | z1 =>
    rw [substSF_z1, substSH_z1 hK]
    exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | @rule_p i j M hi hj hM ih =>
    have hM_lc_F : (substSF L m M).LC := betaSteps_lc_left ih.1 (LC.fvar varU)
    have hM_lc_H : (substSH K L m M).LC := betaSteps_lc_left ih.2 (pi_lc (by omega))
    constructor
    · simp only [substSF_app, substSF_r hi, substSF_p hj]
      have h1 : BetaStep (.app (.app termI termI) (substSF L m M)) (.app termI (substSF L m M)) :=
        Xi.appR hM_lc_F (termI_app_step termI_lc)
      exact Relation.ReflTransGen.head h1
        (Relation.ReflTransGen.head (termI_app_step hM_lc_F) ih.1)
    · simp only [substSH_app, substSH_r hK hi, substSH_p hK hj]
      have h1 := termHR_app_betaSteps (K := K) (c₁ := symBullet K) (c₂ := 1) hK
        (delta_lc (K := K) (i := symBullet K) (by omega)) hM_lc_H
        (by omega) (by omega)
        (delta_pi_top_betaSteps (K := K) (i := symBullet K) (by omega)) ih.2
      simpa using h1
  | @rule_eta i j M hi hj hM ih =>
    have hM_lc_F : (substSF L m M).LC := betaSteps_lc_left ih.1 (LC.fvar varU)
    have hM_lc_H : (substSH K L m M).LC := betaSteps_lc_left ih.2 (pi_lc (by omega))
    constructor
    · simp only [substSF_app, substSF_abs, substSF_r hi, substSF_p hj]
      have hb0 : substSF L m (.bvar 0) = .bvar 0 := applyEnv_bvar _ _
      rw [hb0]
      have h_eta_lc : (Term.abs (.app termI (.bvar 0))).LC :=
        LC.abs ∅ _ fun w _ ↦ by
          simpa [open', openRec_app, openRec_bvar] using LC.app termI_lc (LC.fvar w)
      have h1 : BetaStep (.app (.app termI (Term.abs (.app termI (.bvar 0)))) (substSF L m M))
          (.app (Term.abs (.app termI (.bvar 0))) (substSF L m M)) :=
        Xi.appR hM_lc_F (termI_app_step h_eta_lc)
      have h2 : BetaStep (.app (Term.abs (.app termI (.bvar 0))) (substSF L m M))
          (.app termI (substSF L m M)) := by
        have hb := Xi.base (Beta.beta h_eta_lc hM_lc_F)
        simpa [open', openRec_app, openRec_bvar] using hb
      exact Relation.ReflTransGen.head h1
        (Relation.ReflTransGen.head h2
          (Relation.ReflTransGen.head (termI_app_step hM_lc_F) ih.1))
    · simp only [substSH_app, substSH_abs, substSH_r hK hi, substSH_p hK hj]
      have hb0 : substSH K L m (.bvar 0) = .bvar 0 := applyEnv_bvar _ _
      rw [hb0]
      have hδ_lc := delta_lc (K := K) (i := symBullet K) (by omega)
      have h_eta_lc : (Term.abs (.app (delta K (symBullet K)) (.bvar 0))).LC :=
        LC.abs ∅ _ fun w _ ↦ by
          simpa [open', openRec_app, openRec_bvar, open_lc 0 (fvar w) _ hδ_lc] using
            LC.app hδ_lc (LC.fvar w)
      have hAc : BetaSteps (.app (Term.abs (.app (delta K (symBullet K)) (.bvar 0)))
          (pi K (symTop K))) (pi K (symBullet K)) := by
        have hs1 : BetaStep (.app (Term.abs (.app (delta K (symBullet K)) (.bvar 0)))
            (pi K (symTop K))) (.app (delta K (symBullet K)) (pi K (symTop K))) := by
          have hb := Xi.base (Beta.beta h_eta_lc
            (pi_lc (K := K) (i := symTop K) (by omega)))
          simpa [open', openRec_app, openRec_bvar, open_lc 0 _ _ hδ_lc] using hb
        exact Relation.ReflTransGen.head hs1 (delta_pi_top_betaSteps (by omega))
      have h1 := termHR_app_betaSteps hK h_eta_lc hM_lc_H (by omega) (by omega) hAc ih.2
      simpa using h1

theorem inR_sf_sh {K L m : ℕ} (hK : 1 ≤ K) {M : LTerm} (hR : InR L m M)
    (hLC : M.LC) :
    BetaSteps (substSF L m M) (fvar varU) ∧ BetaSteps (substSH K L m M) (pi K (symDollar K)) := by
  have hs := sym_order K
  induction hR with
  | @z0 m N M hQ =>
    have hN_lc : N.LC := by cases hLC with | app h1 _ => cases h1 with | app _ h => exact h
    obtain ⟨ihF, ihH⟩ := inQ_sf_sh hK hQ
    have hM_lc_F : (substSF L m M).LC := betaSteps_lc_left ihF (LC.fvar varU)
    have hM_lc_H : (substSH K L m M).LC := betaSteps_lc_left ihH (pi_lc (by omega))
    have hN_lc_F : (substSF L m N).LC := substSF_lc hN_lc
    have hN_lc_H : (substSH K L m N).LC := applyEnv_lc hN_lc (envSH_rhs_lc hK L m)
    constructor
    · simp only [substSF_app, substSF_z0]
      have h1 : BetaStep (.app (Term.abs termI) (substSF L m N)) termI := by
        have hb := Xi.base (Beta.beta
          (LC.abs ∅ termI fun _ _ ↦ by simpa [open'] using termI_lc) hN_lc_F)
        simpa [open'] using hb
      exact Relation.ReflTransGen.head (Xi.appR hM_lc_F h1)
        (Relation.ReflTransGen.head (termI_app_step hM_lc_F) ihF)
    · simp only [substSH_app, substSH_z0 hK]
      simpa using termH0_app_betaSteps hK hN_lc_H hM_lc_H (by omega) ihH
  | @zStar m N M hfresh hM ih =>
    have hN_lc : N.LC := by cases hLC with | app h1 _ => cases h1 with | app _ h => exact h
    have hMabs_lc : M.abs.LC := by cases hLC with | app _ h => exact h
    have hMp_lc : (M ^ fvar (varP m)).LC := open_lc_of_abs hMabs_lc (LC.fvar (varP m))
    obtain ⟨ihF, ihH⟩ := ih hMp_lc
    have hN_lc_F : (substSF L m N).LC := substSF_lc hN_lc
    have hN_lc_H : (substSH K L m N).LC := applyEnv_lc hN_lc (envSH_rhs_lc hK L m)
    have hM_lc_F : (substSF L m M.abs).LC := substSF_lc hMabs_lc
    have hM_lc_H : (substSH K L m M.abs).LC := applyEnv_lc hMabs_lc (envSH_rhs_lc hK L m)
    have hp_not_envF : ∀ p ∈ envSF L m, p.1 ≠ varP m := fun p hp hEq ↦ by
      have h1 := envSF_keys_nodup L (m + 1)
      rw [envSF_succ] at h1
      simp only [List.map_cons, List.nodup_cons] at h1
      exact h1.1 (List.mem_map.mpr ⟨p, hp, hEq⟩)
    have hp_not_envH : ∀ p ∈ envSH K L m, p.1 ≠ varP m := fun p hp hEq ↦ by
      have h1 := envSH_keys_nodup K L (m + 1)
      rw [envSH_succ] at h1
      simp only [List.map_cons, List.nodup_cons] at h1
      exact h1.1 (List.mem_map.mpr ⟨p, hp, hEq⟩)
    have hp_not_sfM : varP m ∉ (substSF L m M).fv := fun hc ↦ by
      rcases Finset.mem_union.mp (substSF_fv_subset M hc) with hc | hc
      · exact hfresh hc
      · exact varP_ne_varU m (Finset.mem_singleton.mp hc)
    have hp_not_shM : varP m ∉ (substSH K L m M).fv := fun hc ↦ by
      have hsub : (substSH K L m M).fv ⊆ M.fv := by
        rw [substSH_eq_applyEnv]
        have hgen : ∀ env : List (ℕ × LTerm), (∀ p ∈ env, p.2.fv = ∅) →
            (applyEnv env M).fv ⊆ M.fv := by
          intro env; induction env with
          | nil => intro _; exact Finset.Subset.refl _
          | cons p ps ihp =>
            intro hfv z hz
            rcases Finset.mem_union.mp (fv_subst_subset (applyEnv ps M) p.2 p.1 hz) with h1 | h2
            · exact ihp (fun q hq ↦ hfv q (List.mem_cons_of_mem _ hq)) h1
            · rw [hfv p List.mem_cons_self] at h2; exact absurd h2 (Finset.notMem_empty _)
        exact hgen (envSH K L m) (envSH_rhs_fv hK L m)
      exact hfresh (hsub hc)
    constructor
    · simp only [substSF_app, substSF_zStar]
      have hlc_zStar : (Term.abs (Term.abs (.app (.bvar 0) termI))).LC :=
        LC.abs ∅ _ fun _ _ ↦ LC.abs ∅ _ fun g _ ↦ by
          simpa [open', openRec_abs, openRec_app, openRec_bvar] using
            LC.app (LC.fvar g) termI_lc
      have hs1 : BetaStep (.app (Term.abs (Term.abs (.app (.bvar 0) termI))) (substSF L m N))
          (Term.abs (.app (.bvar 0) termI)) := by
        have hb := Xi.base (Beta.beta hlc_zStar hN_lc_F)
        simpa [open', openRec_abs, openRec_app, openRec_bvar] using hb
      have hlc_g : (Term.abs (.app (.bvar 0) termI)).LC := betaStep_lc_right hs1
      have hs2 : BetaStep (.app (Term.abs (.app (.bvar 0) termI)) (substSF L m M.abs))
          (.app (substSF L m M.abs) termI) := by
        have hb := Xi.base (Beta.beta hlc_g hM_lc_F)
        simpa [open', openRec_app, openRec_bvar] using hb
      have hs3 : BetaStep (.app (substSF L m M.abs) termI) ((substSF L m M) ^ termI) := by
        have hb := Xi.base (Beta.beta (by simpa [substSF_abs] using hM_lc_F) termI_lc)
        simpa only [substSF_abs] using hb
      have heq_sub : (substSF L m M) ^ termI = substSF L (m + 1) (M ^ fvar (varP m)) := by
        rw [substSF_succ, substSF_eq_applyEnv, substSF_eq_applyEnv,
          applyEnv_open_comm (envSF_rhs_lc L m),
          applyEnv_fvar_of_not_mem hp_not_envF,
          ← subst_intro (varP m) termI (applyEnv (envSF L m) M) hp_not_sfM]
      rw [heq_sub] at hs3
      exact Relation.ReflTransGen.head (Xi.appR hM_lc_F hs1)
        (Relation.ReflTransGen.head hs2 (Relation.ReflTransGen.head hs3 ihF))
    · simp only [substSH_app, substSH_zStar hK]
      have hBc : BetaSteps (.app (substSH K L m M.abs) (delta K (symBullet K)))
          (pi K (symDollar K)) := by
        have hs : BetaStep (.app (substSH K L m M.abs) (delta K (symBullet K)))
            ((substSH K L m M) ^ delta K (symBullet K)) := by
          rw [substSH_abs]
          exact Xi.base (Beta.beta (by simpa [substSH_abs] using hM_lc_H)
            (delta_lc (K := K) (i := symBullet K) (by omega)))
        have heq_sub : (substSH K L m M) ^ delta K (symBullet K) =
            substSH K L (m + 1) (M ^ fvar (varP m)) := by
          rw [substSH_succ, substSH_eq_applyEnv, substSH_eq_applyEnv,
            applyEnv_open_comm (envSH_rhs_lc hK L m),
            applyEnv_fvar_of_not_mem hp_not_envH,
            ← subst_intro (varP m) (delta K (symBullet K)) (applyEnv (envSH K L m) M) hp_not_shM]
        rw [heq_sub] at hs
        exact Relation.ReflTransGen.head hs ihH
      simpa using termHStar_app_betaSteps hN_lc_H hM_lc_H (by omega) hBc

end Papers.arxiv_2602_02091
