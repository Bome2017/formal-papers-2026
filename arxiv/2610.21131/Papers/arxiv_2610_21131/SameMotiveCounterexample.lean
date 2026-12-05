module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.SameMotiveReduction
public import Papers.arxiv_2610_21131.DomainAndEval

/-!
# Soundness Counterexample for Same-Motive `Rec-Cong`

This module proves that restricting `Rec-Cong` (`sec_rules.tex:322–329`) to require identical
syntactic motives on both sides refutes NbE soundness on a concrete
closed judgment over `Γ = [Nat]`, under standard Lean axioms.

## Main declarations

* `sameMotive_soundness_counterexample`: refutation of NbE soundness when `Rec-Cong` is
  restricted to identical syntactic motives.

## Source correspondence

* Literal printed `Rec-Cong` rule counterexample: `sec_rules.tex:322–329`.

## Formalization Notes

* In `arXiv:2610.21131v1` (`sec_rules.tex:322–329`, rule `Rec-Cong`), the displayed rule writes a
  single syntactic motive `T` on both sides of the equation, whereas
  `\label{lem:subst-equiv-preserves}` (`sec_props.tex:969, 1003`), `\label{lem:sem-rec-subst}`
  (`sec_comp.tex:4096`), and `\label{lem:fund-sound-rec-helper}` (`sec_sound.tex:3717, 3767`)
  require congruence across judgmentally equal motives `T ≈ T' : Ty_i`. Theorem
  `sameMotive_soundness_counterexample` proves on concrete carriers (`Γ = [Nat]`,
  `t = elim_N(x. (λ y. Nat) x, ze, x y. ze, x_0)`, `T = Nat`) that restricting `Rec-Cong` to
  identical motives refutes `\label{thm:soundness}`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Parallel `η`-Reduction and Combined `β η` Confluence -/

private inductive ParEta : Exp → Exp → Prop where
  | var (x : ℕ) : ParEta (.var x) (.var x)
  | ty (i : ℕ) : ParEta (.ty i) (.ty i)
  | nat : ParEta .nat .nat
  | ze : ParEta .ze .ze
  | pi {S S' T T'} : ParEta S S' → ParEta T T' → ParEta (.pi S T) (.pi S' T')
  | su {t t'} : ParEta t t' → ParEta (.su t) (.su t')
  | elimN {T T' z z' s s' t t'} :
      ParEta T T' → ParEta z z' → ParEta s s' → ParEta t t' →
      ParEta (.elimN T z s t) (.elimN T' z' s' t')
  | lam {t t'} : ParEta t t' → ParEta (.lam t) (.lam t')
  | app {r r' s s'} : ParEta r r' → ParEta s s' → ParEta (.app r s) (.app r' s')
  | eta {f f'} : ParEta f f' → ParEta (.lam (.app (f.wk wkShift) (.var 0))) f'

private theorem ParEta.refl : ∀ e : Exp, ParEta e e
  | .var x => .var x | .ty i => .ty i | .nat => .nat | .ze => .ze
  | .pi S T => .pi (.refl S) (.refl T) | .su t => .su (.refl t) | .lam t => .lam (.refl t)
  | .elimN T z s t => .elimN (.refl T) (.refl z) (.refl s) (.refl t)
  | .app r s => .app (.refl r) (.refl s)

private theorem ParEta.wk {a b : Exp} (h : ParEta a b) (φ : Wk) : ParEta (a.wk φ) (b.wk φ) := by
  induction h generalizing φ with
  | var x => exact .var (φ x) | ty i => exact .ty i | nat => exact .nat | ze => exact .ze
  | pi _ _ ihS ihT => exact .pi (ihS φ) (ihT (wkQ φ))
  | su _ iht => exact .su (iht φ) | lam _ iht => exact .lam (iht (wkQ φ))
  | elimN _ _ _ _ ihT ihz ihs iht =>
    exact .elimN (ihT (wkQ φ)) (ihz φ) (ihs (wkQ (wkQ φ))) (iht φ)
  | app _ _ ihr ihs => exact .app (ihr φ) (ihs φ)
  | @eta f _ _ ihf =>
    have hEq : (f.wk wkShift).wk (wkQ φ) = (f.wk φ).wk wkShift := by
      rw [f.wk_wk, wkComp_shift_wkQ, ← f.wk_wk]
    simpa [hEq] using ParEta.eta (ihf φ)

private theorem parEta_substQ {σ τ : Subst} (h : ∀ x, ParEta (σ x) (τ x)) :
    ∀ x, ParEta (substQ σ x) (substQ τ x)
  | 0 => .var 0 | x + 1 => (h x).wk wkShift

private theorem ParEta.subst {a b : Exp} (h : ParEta a b) {σ τ : Subst}
    (hστ : ∀ x, ParEta (σ x) (τ x)) : ParEta (a.subst σ) (b.subst τ) := by
  induction h generalizing σ τ with
  | var x => exact hστ x | ty i => exact .ty i | nat => exact .nat | ze => exact .ze
  | pi _ _ ihS ihT => exact .pi (ihS hστ) (ihT (parEta_substQ hστ))
  | su _ iht => exact .su (iht hστ) | lam _ iht => exact .lam (iht (parEta_substQ hστ))
  | elimN _ _ _ _ ihT ihz ihs iht =>
    exact .elimN (ihT (parEta_substQ hστ)) (ihz hστ)
      (ihs (parEta_substQ (parEta_substQ hστ))) (iht hστ)
  | app _ _ ihr ihs => exact .app (ihr hστ) (ihs hστ)
  | @eta f _ _ ihf => simpa [f.wk_shift_subst_q σ] using ParEta.eta (ihf hστ)

private theorem ParEta.substSingle_congr {b b' a a' : Exp}
    (hb : ParEta b b') (ha : ParEta a a') :
    ParEta (b.subst (substSingle a)) (b'.subst (substSingle a')) :=
  hb.subst (fun | 0 => ha | x + 1 => .var x)

private theorem ParEta.wk_inv (e : Exp) : ∀ (φ : Wk) {e' : Exp},
    ParEta (e.wk φ) e' → ∃ d : Exp, ParEta e d ∧ e' = d.wk φ := by
  induction hsz : expSize e using Nat.strongRecOn generalizing e with | ind _ ih =>
  subst hsz; intro φ e' h
  cases e with
  | var x => cases h; exact ⟨.var x, .var x, rfl⟩
  | ty i => cases h; exact ⟨.ty i, .ty i, rfl⟩
  | nat => cases h; exact ⟨.nat, .nat, rfl⟩
  | ze => cases h; exact ⟨.ze, .ze, rfl⟩
  | pi S T =>
    cases h with | pi hS hT =>
      rcases ih _ (by simp only [expSize_pi]; omega) S rfl φ hS with ⟨S', hS', rfl⟩
      rcases ih _ (by simp only [expSize_pi]; omega) T rfl (wkQ φ) hT with ⟨T', hT', rfl⟩
      exact ⟨.pi S' T', .pi hS' hT', rfl⟩
  | su t =>
    cases h with | su ht =>
      rcases ih _ (by simp only [expSize_su]; omega) t rfl φ ht with ⟨t', ht', rfl⟩
      exact ⟨.su t', .su ht', rfl⟩
  | elimN T z s t =>
    cases h with | elimN hT hz hs ht =>
      rcases ih _ (by simp only [expSize_elimN]; omega) T rfl (wkQ φ) hT with ⟨T', hT', rfl⟩
      rcases ih _ (by simp only [expSize_elimN]; omega) z rfl φ hz with ⟨z', hz', rfl⟩
      rcases ih _ (by simp only [expSize_elimN]; omega) s rfl (wkQ (wkQ φ)) hs with
        ⟨s', hs', rfl⟩
      rcases ih _ (by simp only [expSize_elimN]; omega) t rfl φ ht with ⟨t', ht', rfl⟩
      exact ⟨.elimN T' z' s' t', .elimN hT' hz' hs' ht', rfl⟩
  | app r s =>
    cases h with | app hr hs =>
      rcases ih _ (by simp only [expSize_app]; omega) r rfl φ hr with ⟨r', hr', rfl⟩
      rcases ih _ (by simp only [expSize_app]; omega) s rfl φ hs with ⟨s', hs', rfl⟩
      exact ⟨.app r' s', .app hr' hs', rfl⟩
  | lam body =>
    generalize hEq : (Exp.lam body).wk φ = ew at h
    cases h with
    | lam hbody =>
      injection hEq with eb; subst eb
      rcases ih _ (by simp only [expSize_lam]; omega) body rfl (wkQ φ) hbody with
        ⟨b', hb', rfl⟩
      exact ⟨.lam b', .lam hb', rfl⟩
    | @eta F _ hF =>
      injection hEq with eb
      cases body with
      | app r s =>
        injection eb with hr_eq hs_eq
        cases s with
        | var y =>
          cases y with
          | zero =>
            have hfv1 : hasFreeVar 0 (r.wk (wkQ φ)) = hasFreeVar 0 r :=
              hasFreeVar_wk_wkQN (e := r) (n := 1) φ Nat.zero_lt_one
            have hfv2 : hasFreeVar 0 (F.wk wkShift) = false :=
              hasFreeVar_wk_wkQN_shiftN_false (e := F) (m := 0) (n := 1)
                (Nat.zero_le 0) Nat.zero_lt_one
            have hfv : hasFreeVar 0 r = false := by rw [← hfv1, hr_eq, hfv2]
            have hr_f : r = (r.wk wkPred).wk wkShift := (wk_wkPred_wkShift hfv).symm
            have hf_eq : (r.wk wkPred).wk φ = F := exp_wk_shift_inj <| by
              rw [(r.wk wkPred).wk_wk, ← wkComp_shift_wkQ, ← (r.wk wkPred).wk_wk, ← hr_f, hr_eq]
            rw [← hf_eq] at hF
            rcases ih _ (by simp only [expSize_lam, expSize_app, expSize_wk]; omega)
                (r.wk wkPred) rfl φ hF with ⟨d, hd, rfl⟩
            exact ⟨d, hr_f ▸ .eta hd, rfl⟩
          | succ _ => nomatch hs_eq
        | _ => nomatch hs_eq
      | _ => nomatch eb
    | _ => nomatch hEq

private theorem ParEta.diamond (m : Exp) : ∀ {n p : Exp},
    ParEta m n → ParEta m p → ∃ q : Exp, ParEta n q ∧ ParEta p q := by
  induction hsz : expSize m using Nat.strongRecOn generalizing m with | ind _ ih =>
  subst hsz; intro n p h1 h2
  cases h1 with
  | var x => cases h2; exact ⟨.var x, .var x, .var x⟩
  | ty i => cases h2; exact ⟨.ty i, .ty i, .ty i⟩
  | nat => cases h2; exact ⟨.nat, .nat, .nat⟩
  | ze => cases h2; exact ⟨.ze, .ze, .ze⟩
  | @pi S _ T _ hS1 hT1 =>
    cases h2 with | pi hS2 hT2 =>
      rcases ih _ (by simp only [expSize_pi]; omega) S rfl hS1 hS2 with ⟨qS, hqS1, hqS2⟩
      rcases ih _ (by simp only [expSize_pi]; omega) T rfl hT1 hT2 with ⟨qT, hqT1, hqT2⟩
      exact ⟨.pi qS qT, .pi hqS1 hqT1, .pi hqS2 hqT2⟩
  | @su t _ ht1 =>
    cases h2 with | su ht2 =>
      rcases ih _ (by simp only [expSize_su]; omega) t rfl ht1 ht2 with ⟨qt, hqt1, hqt2⟩
      exact ⟨.su qt, .su hqt1, .su hqt2⟩
  | @elimN T _ z _ s _ t _ hT1 hz1 hs1 ht1 =>
    cases h2 with | elimN hT2 hz2 hs2 ht2 =>
      rcases ih _ (by simp only [expSize_elimN]; omega) T rfl hT1 hT2 with ⟨qT, hqT1, hqT2⟩
      rcases ih _ (by simp only [expSize_elimN]; omega) z rfl hz1 hz2 with ⟨qz, hqz1, hqz2⟩
      rcases ih _ (by simp only [expSize_elimN]; omega) s rfl hs1 hs2 with ⟨qs, hqs1, hqs2⟩
      rcases ih _ (by simp only [expSize_elimN]; omega) t rfl ht1 ht2 with ⟨qt, hqt1, hqt2⟩
      exact ⟨.elimN qT qz qs qt, .elimN hqT1 hqz1 hqs1 hqt1, .elimN hqT2 hqz2 hqs2 hqt2⟩
  | @app r _ s _ hr1 hs1 =>
    cases h2 with | app hr2 hs2 =>
      rcases ih _ (by simp only [expSize_app]; omega) r rfl hr1 hr2 with ⟨qr, hqr1, hqr2⟩
      rcases ih _ (by simp only [expSize_app]; omega) s rfl hs1 hs2 with ⟨qs, hqs1, hqs2⟩
      exact ⟨.app qr qs, .app hqr1 hqs1, .app hqr2 hqs2⟩
  | @lam body _ hbody1 =>
    generalize hm : Exp.lam body = m₀ at h2
    cases h2 with
    | lam hbody2 =>
      injection hm with eb; subst eb
      rcases ih _ (by simp only [expSize_lam]; omega) body rfl hbody1 hbody2 with
        ⟨qb, hqb1, hqb2⟩
      exact ⟨.lam qb, .lam hqb1, .lam hqb2⟩
    | @eta f _ hf2 =>
      injection hm with eb; subst eb
      cases hbody1 with | app hr1 hs1 =>
        cases hs1
        rcases ParEta.wk_inv f wkShift hr1 with ⟨f₁, hf1, rfl⟩
        rcases ih _ (by simp only [expSize_lam, expSize_app, expSize_wk]; omega) f rfl hf1 hf2 with
          ⟨q, hqf1, hqp⟩
        exact ⟨q, .eta hqf1, hqp⟩
    | _ => nomatch hm
  | @eta f _ hf1 =>
    generalize hm : Exp.lam (.app (f.wk wkShift) (.var 0)) = m₀ at h2
    cases h2 with
    | lam hbody2 =>
      injection hm with eb; rw [← eb] at hbody2
      cases hbody2 with | app hr2 hs2 =>
        cases hs2
        rcases ParEta.wk_inv f wkShift hr2 with ⟨f₂, hf2, rfl⟩
        rcases ih _ (by simp only [expSize_lam, expSize_app, expSize_wk]; omega) f rfl hf1 hf2 with
          ⟨q, hqn, hqf2⟩
        exact ⟨q, hqn, .eta hqf2⟩
    | @eta _ _ hf2 =>
      injection hm with eb; injection eb with hf_eq _
      cases exp_wk_shift_inj hf_eq
      exact ih _ (by simp only [expSize_lam, expSize_app, expSize_wk]; omega) f rfl hf1 hf2
    | _ => nomatch hm

private theorem parEta_parBeta_comm (m : Exp) : ∀ {n p : Exp},
    ParEta m n → ParBeta m p → ∃ q : Exp, ParBeta n q ∧ ParEta p q := by
  induction hsz : expSize m using Nat.strongRecOn generalizing m with | ind _ ih =>
  subst hsz; intro n p he hb
  cases he with
  | var x => cases hb; exact ⟨.var x, .var x, .var x⟩
  | ty i => cases hb; exact ⟨.ty i, .ty i, .ty i⟩
  | nat => cases hb; exact ⟨.nat, .nat, .nat⟩
  | ze => cases hb; exact ⟨.ze, .ze, .ze⟩
  | @pi S _ T _ heS heT =>
    cases hb with | pi hbS hbT =>
      rcases ih _ (by simp only [expSize_pi]; omega) S rfl heS hbS with ⟨qS, hqS1, hqS2⟩
      rcases ih _ (by simp only [expSize_pi]; omega) T rfl heT hbT with ⟨qT, hqT1, hqT2⟩
      exact ⟨.pi qS qT, .pi hqS1 hqT1, .pi hqS2 hqT2⟩
  | @su t _ het =>
    cases hb with | su hbt =>
      rcases ih _ (by simp only [expSize_su]; omega) t rfl het hbt with ⟨qt, hqt1, hqt2⟩
      exact ⟨.su qt, .su hqt1, .su hqt2⟩
  | @elimN T _ z _ s _ t _ heT hez hes het =>
    cases hb with
    | elimN hbT hbz hbs hbt =>
      rcases ih _ (by simp only [expSize_elimN]; omega) T rfl heT hbT with ⟨qT, hqT1, hqT2⟩
      rcases ih _ (by simp only [expSize_elimN]; omega) z rfl hez hbz with ⟨qz, hqz1, hqz2⟩
      rcases ih _ (by simp only [expSize_elimN]; omega) s rfl hes hbs with ⟨qs, hqs1, hqs2⟩
      rcases ih _ (by simp only [expSize_elimN]; omega) t rfl het hbt with ⟨qt, hqt1, hqt2⟩
      exact ⟨.elimN qT qz qs qt, .elimN hqT1 hqz1 hqs1 hqt1, .elimN hqT2 hqz2 hqs2 hqt2⟩
    | nBetaZe hbz =>
      cases het
      rcases ih _ (by simp only [expSize_elimN]; omega) z rfl hez hbz with ⟨qz, hqz1, hqz2⟩
      exact ⟨qz, .nBetaZe hqz1, hqz2⟩
    | @nBetaSu _ _ _ _ _ _ u _ hbT hbz hbs hbu =>
      cases het with | su heu =>
        rcases ih _ (by simp only [expSize_elimN]; omega) T rfl heT hbT with ⟨qT, hqT1, hqT2⟩
        rcases ih _ (by simp only [expSize_elimN]; omega) z rfl hez hbz with ⟨qz, hqz1, hqz2⟩
        rcases ih _ (by simp only [expSize_elimN]; omega) s rfl hes hbs with ⟨qs, hqs1, hqs2⟩
        rcases ih _ (by simp only [expSize_elimN, expSize_su]; omega) u rfl heu hbu with
          ⟨qu, hqu1, hqu2⟩
        exact ⟨qs.subst (substDouble qu (.elimN qT qz qs qu)), .nBetaSu hqT1 hqz1 hqs1 hqu1,
          hqs2.subst (fun | 0 => .elimN hqT2 hqz2 hqs2 hqu2 | 1 => hqu2 | x + 2 => .var x)⟩
  | @lam t _ het =>
    cases hb with | lam hbt =>
      rcases ih _ (by simp only [expSize_lam]; omega) t rfl het hbt with ⟨qt, hqt1, hqt2⟩
      exact ⟨.lam qt, .lam hqt1, .lam hqt2⟩
  | @eta f _ hef =>
    cases hb with | lam hbody =>
      generalize hEq : Exp.app (f.wk wkShift) (.var 0) = ew at hbody
      cases hbody with
      | app hbr hbs =>
        injection hEq with e1 e2; subst e1; rw [← e2] at hbs; cases hbs
        rcases ParBeta.wk_inv f wkShift hbr with ⟨f₁, hbf₁, rfl⟩
        rcases ih _ (by simp only [expSize_lam, expSize_app, expSize_wk]; omega) f rfl hef hbf₁
          with ⟨q, hnq, hf₁q⟩
        exact ⟨q, hnq, .eta hf₁q⟩
      | beta hbb hbs =>
        injection hEq with e1 e2; rw [← e2] at hbs; cases hbs
        cases f with
        | lam b₀ =>
          injection e1 with e1; subst e1
          rcases ParBeta.wk_inv b₀ (wkQ wkShift) hbb with ⟨b₁, hbb₁, rfl⟩
          rw [b₁.wk_wkQ_shift_substSingle_var_zero]
          exact ih _ (by simp only [expSize_lam, expSize_app, expSize_wk]; omega)
            (.lam b₀) rfl hef (.lam hbb₁)
        | _ => nomatch e1
      | _ => nomatch hEq
  | @app r _ a _ her hea =>
    cases hb with
    | app hbr hba =>
      rcases ih _ (by simp only [expSize_app]; omega) r rfl her hbr with ⟨qr, hqr1, hqr2⟩
      rcases ih _ (by simp only [expSize_app]; omega) a rfl hea hba with ⟨qa, hqa1, hqa2⟩
      exact ⟨.app qr qa, .app hqr1 hqa1, .app hqr2 hqa2⟩
    | @beta b _ _ p_a hbb hba =>
      cases her with
      | lam heb =>
        rcases ih _ (by simp only [expSize_app, expSize_lam]; omega) b rfl heb hbb with
          ⟨qb, hqb1, hqb2⟩
        rcases ih _ (by simp only [expSize_app]; omega) a rfl hea hba with ⟨qa, hqa1, hqa2⟩
        exact ⟨qb.subst (substSingle qa), .beta hqb1 hqa1, ParEta.substSingle_congr hqb2 hqa2⟩
      | @eta f _ hef =>
        generalize hEq : Exp.app (f.wk wkShift) (.var 0) = ew at hbb
        cases hbb with
        | app hbf hbs =>
          injection hEq with e1 e2; subst e1; rw [← e2] at hbs; cases hbs
          rcases ParBeta.wk_inv f wkShift hbf with ⟨f₁, hbf₁, rfl⟩
          have hsub : (Exp.app (f₁.wk wkShift) (.var 0)).subst (substSingle p_a) =
              .app f₁ p_a := by rw [Exp.subst_app, wk_shift_substSingle]; rfl
          rw [hsub]
          rcases ih _ (by simp only [expSize_app, expSize_lam, expSize_wk]; omega) f rfl hef hbf₁
            with ⟨qf, hqf1, hqf2⟩
          rcases ih _ (by simp only [expSize_app, expSize_lam, expSize_wk]; omega) a rfl hea hba
            with ⟨qa, hqa1, hqa2⟩
          exact ⟨.app qf qa, .app hqf1 hqa1, .app hqf2 hqa2⟩
        | beta hbc hbs =>
          injection hEq with e1 e2; rw [← e2] at hbs; cases hbs
          cases f with
          | lam c₀ =>
            injection e1 with e1; subst e1
            rcases ParBeta.wk_inv c₀ (wkQ wkShift) hbc with ⟨c₁, hbc₁, rfl⟩
            rw [c₁.wk_wkQ_shift_substSingle_var_zero]
            exact ih _ (by simp only [expSize_app, expSize_lam, expSize_wk]; omega)
              (.app (.lam c₀) a) rfl (.app hef hea) (.beta hbc₁ hba)
          | _ => nomatch e1
        | _ => nomatch hEq

private def ParComp (a b : Exp) : Prop := ∃ m : Exp, ParBeta a m ∧ ParEta m b

private theorem ParComp.diamond {a b c : Exp} (h1 : ParComp a b) (h2 : ParComp a c) :
    ∃ d : Exp, ParComp b d ∧ ParComp c d := by
  rcases h1 with ⟨m₁, hb1, he1⟩; rcases h2 with ⟨m₂, hb2, he2⟩
  rcases hb1.diamond hb2 with ⟨m, hm1, hm2⟩
  rcases parEta_parBeta_comm m₁ he1 hm1 with ⟨n₁, hbn1, hen1⟩
  rcases parEta_parBeta_comm m₂ he2 hm2 with ⟨n₂, hbn2, hen2⟩
  rcases ParEta.diamond m hen1 hen2 with ⟨d, hd1, hd2⟩
  exact ⟨d, ⟨n₁, hbn1, hd1⟩, ⟨n₂, hbn2, hd2⟩⟩

private theorem parComp_strip {a b c : Exp}
    (h1 : ParComp a b) (h2 : Relation.ReflTransGen ParComp a c) :
    ∃ d : Exp, Relation.ReflTransGen ParComp b d ∧ ParComp c d := by
  induction h2 generalizing b with
  | refl => exact ⟨b, .refl, h1⟩
  | tail _ hstep ih =>
    rcases ih h1 with ⟨d₁, hbd₁, hcd₁⟩
    rcases hcd₁.diamond hstep with ⟨d, hd₁d, hstep'⟩
    exact ⟨d, hbd₁.tail hd₁d, hstep'⟩

private theorem parComp_confluent {a b c : Exp}
    (h1 : Relation.ReflTransGen ParComp a b) (h2 : Relation.ReflTransGen ParComp a c) :
    ∃ d : Exp, Relation.ReflTransGen ParComp b d ∧ Relation.ReflTransGen ParComp c d := by
  induction h1 generalizing c with
  | refl => exact ⟨c, h2, .refl⟩
  | tail _ hstep ih =>
    rcases ih h2 with ⟨d₁, hbd₁, hcd₁⟩
    rcases parComp_strip hstep hbd₁ with ⟨d, hstep_d, hd₁d⟩
    exact ⟨d, hstep_d, hcd₁.tail hd₁d⟩

private def JoinComp (a b : Exp) : Prop :=
  ∃ d : Exp, Relation.ReflTransGen ParComp a d ∧ Relation.ReflTransGen ParComp b d

private theorem JoinComp.refl (a : Exp) : JoinComp a a := ⟨a, .refl, .refl⟩
private theorem JoinComp.symm {a b : Exp} : JoinComp a b → JoinComp b a
  | ⟨d, h1, h2⟩ => ⟨d, h2, h1⟩

private theorem JoinComp.trans {a b c : Exp} : JoinComp a b → JoinComp b c → JoinComp a c
  | ⟨_, had₁, hbd₁⟩, ⟨_, hbd₂, hcd₂⟩ =>
    let ⟨d, hd₁d, hd₂d⟩ := parComp_confluent hbd₁ hbd₂
    ⟨d, had₁.trans hd₁d, hcd₂.trans hd₂d⟩

private theorem JoinComp.of_parBeta {a b : Exp} (h : ParBeta a b) : JoinComp a b :=
  ⟨b, .single ⟨b, h, .refl b⟩, .refl⟩

private theorem JoinComp.of_parEta {a b : Exp} (h : ParEta a b) : JoinComp a b :=
  ⟨b, .single ⟨a, .refl a, h⟩, .refl⟩

private theorem rtParComp_map {f : Exp → Exp}
    (hf : ∀ {a b}, ParBeta a b → ParBeta (f a) (f b))
    (hg : ∀ {a b}, ParEta a b → ParEta (f a) (f b))
    {x y : Exp} (h : Relation.ReflTransGen ParComp x y) :
    Relation.ReflTransGen ParComp (f x) (f y) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => rcases hstep with ⟨m, hbm, hem⟩; exact ih.tail ⟨f m, hf hbm, hg hem⟩

private theorem rtParComp_pi {S₁ S₂ T₁ T₂ : Exp}
    (hS : Relation.ReflTransGen ParComp S₁ S₂) (hT : Relation.ReflTransGen ParComp T₁ T₂) :
    Relation.ReflTransGen ParComp (.pi S₁ T₁) (.pi S₂ T₂) :=
  (rtParComp_map (f := (Exp.pi · T₁)) (.pi · (.refl T₁)) (.pi · (.refl T₁)) hS).trans
    (rtParComp_map (f := .pi S₂) (.pi (.refl S₂)) (.pi (.refl S₂)) hT)

private theorem rtParComp_app {r₁ r₂ s₁ s₂ : Exp}
    (hr : Relation.ReflTransGen ParComp r₁ r₂) (hs : Relation.ReflTransGen ParComp s₁ s₂) :
    Relation.ReflTransGen ParComp (.app r₁ s₁) (.app r₂ s₂) :=
  (rtParComp_map (f := (Exp.app · s₁)) (.app · (.refl s₁)) (.app · (.refl s₁)) hr).trans
    (rtParComp_map (f := .app r₂) (.app (.refl r₂)) (.app (.refl r₂)) hs)

private theorem rtParComp_elimN_same (M : Exp) {z₁ z₂ s₁ s₂ t₁ t₂ : Exp}
    (hz : Relation.ReflTransGen ParComp z₁ z₂) (hs : Relation.ReflTransGen ParComp s₁ s₂)
    (ht : Relation.ReflTransGen ParComp t₁ t₂) :
    Relation.ReflTransGen ParComp (.elimN M z₁ s₁ t₁) (.elimN M z₂ s₂ t₂) :=
  ((rtParComp_map (f := (.elimN M · s₁ t₁))
      (.elimN (.refl M) · (.refl s₁) (.refl t₁))
      (.elimN (.refl M) · (.refl s₁) (.refl t₁)) hz).trans
    (rtParComp_map (f := (.elimN M z₂ · t₁))
      (.elimN (.refl M) (.refl z₂) · (.refl t₁))
      (.elimN (.refl M) (.refl z₂) · (.refl t₁)) hs)).trans
    (rtParComp_map (f := .elimN M z₂ s₂)
      (.elimN (.refl M) (.refl z₂) (.refl s₂)) (.elimN (.refl M) (.refl z₂) (.refl s₂)) ht)

private theorem TermEqSameMotive.joinComp {Γ : Ctx} {t t' T : Exp}
    (h : TermEqSameMotive Γ t t' T) : JoinComp (eraseMotives t) (eraseMotives t') := by
  refine @TermEqSameMotive.rec
    (fun _ _ => True) (fun _ _ _ _ => True) (fun _ _ _ _ => True)
    (fun _ t t' _ _ => JoinComp (eraseMotives t) (eraseMotives t'))
    trivial (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ ih => ih.symm) (fun _ _ ih1 ih2 => ih1.trans ih2) (fun _ _ _ _ ih _ => ih)
    (fun _ _ _ => .refl _) (fun _ _ _ => .refl _) (fun _ _ => .refl _)
    (fun _ _ ⟨dS, hS1, hS2⟩ ⟨dT, hT1, hT2⟩ =>
      ⟨.pi dS dT, rtParComp_pi hS1 hT1, rtParComp_pi hS2 hT2⟩)
    (fun _ _ => .refl _)
    (fun _ ⟨dt, ht1, ht2⟩ => ⟨.su dt, rtParComp_map .su .su ht1, rtParComp_map .su .su ht2⟩)
    (fun _ _ _ ⟨dt, ht1, ht2⟩ =>
      ⟨.lam dt, rtParComp_map .lam .lam ht1, rtParComp_map .lam .lam ht2⟩)
    (fun _ _ ⟨dr, hr1, hr2⟩ ⟨ds, hs1, hs2⟩ =>
      ⟨.app dr ds, rtParComp_app hr1 hs1, rtParComp_app hr2 hs2⟩)
    (fun {_ T _ _ _ _ _ _ _} _ _ _ _ _ ⟨dz, hz1, hz2⟩ ⟨ds, hs1, hs2⟩ ⟨dt, ht1, ht2⟩ => by
      simp only [eraseMotives_elimN]
      exact ⟨.elimN (if hasFreeVar 0 T then .var 0 else .nat) dz ds dt,
        rtParComp_elimN_same _ hz1 hs1 ht1, rtParComp_elimN_same _ hz2 hs2 ht2⟩)
    (fun {_ _ _ b a _} _ _ _ _ _ _ _ _ => by
      rw [eraseMotives_subst, eraseSubst_substSingle]
      exact .of_parBeta (.beta (.refl (eraseMotives b)) (.refl (eraseMotives a))))
    (fun {_ _ z _ _} _ _ _ _ _ _ => .of_parBeta (.nBetaZe (.refl (eraseMotives z))))
    (fun {_ _ z s u _} _ _ _ _ _ _ _ _ => by
      rw [eraseMotives_subst, eraseSubst_substDouble]
      exact .of_parBeta (.nBetaSu (.refl _) (.refl (eraseMotives z))
        (.refl (eraseMotives s)) (.refl (eraseMotives u))))
    (fun {_ _ _ f _} _ _ _ _ _ _ => by
      have hEq : eraseMotives (.lam (.app (f.wk wkShift) (.var 0))) =
          .lam (.app ((eraseMotives f).wk wkShift) (.var 0)) := by
        simp [eraseMotives_wk]
      rw [hEq]; exact (JoinComp.of_parEta (.eta (.refl (eraseMotives f)))).symm)
    _ _ _ _ h

private theorem parComp_nf_elimN_var (M : Exp)
    (hM : ∀ u, ParBeta M u → u = M) (hMe : ∀ u, ParEta M u → u = M) :
    ∀ u, Relation.ReflTransGen ParComp (.elimN M .ze .ze (.var 0)) u →
      u = .elimN M .ze .ze (.var 0) := by
  intro u hrt; induction hrt with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih; rcases hstep with ⟨m, hbm, hem⟩
    cases hbm with | elimN hbM hbz hbs hbt =>
      cases hbz; cases hbs; cases hbt; rw [hM _ hbM] at hem
      cases hem with | elimN heM hez hes het => cases hez; cases hes; cases het; rw [hMe _ heM]

/-- Soundness counterexample for same-motive `Rec-Cong`:
there exist a context `Γ`, term `t`, type `T`, and NbE normal form `v` such that
`Γ ⊢ t : T` (in `TypingSameMotive`) and `nbe^T_Γ(t) ↘ v`, yet no `w` satisfies both
`nbe^T_Γ(t) ↘ w` and `Γ ⊢ t ≈ w : T` (in `TermEqSameMotive`). -/
theorem sameMotive_soundness_counterexample :
    ∃ (Γ : Ctx) (t T v : Exp),
      TypingSameMotive Γ t T ∧
      Nbe Γ t T v ∧
      ¬ ∃ w : Exp, Nbe Γ t T w ∧ TermEqSameMotive Γ t w T := by
  let M : Exp := .app (.lam .nat) (.var 0)
  let t : Exp := .elimN M .ze .ze (.var 0)
  let v : Exp := .elimN .nat .ze .ze (.var 0)
  let ρ₀ : Env := fun _ => .ze
  let ρ : Env := envExt ρ₀ (.up .n (.var 0))
  have hEvM : ∀ a : D, Eval M (envExt ρ a) .n := fun a =>
    Eval.app (Eval.lam .nat (envExt ρ a)) (Eval.var 0 (envExt ρ a))
      (EvalApp.lam (Eval.n (envExt (envExt ρ a) a)))
  have hNbe_v : Nbe [.nat] t .nat v :=
    nbe_iff.mpr ⟨ρ, .n, .up .n (.recN M .ze .ze ρ (.var 0)),
      InitEnv.cons InitEnv.nil (Eval.n ρ₀), Eval.n ρ,
      Eval.recN (Eval.var 0 ρ) (EvalRec.ne .ze (Eval.ze ρ) (hEvM (.up .n (.var 0)))),
      ReadNf.nNe .n
        (ReadNe.recN (hEvM (.up .n (.var 1))) (ReadTy.n 2)
          (hEvM .ze) (ReadNf.nZe 1) (Eval.ze _) (hEvM (.su (.up .n (.var 1)))) (ReadNf.nZe 3)
          (ReadNe.var 1 0))⟩
  refine ⟨[.nat], t, .nat, v, ?_, hNbe_v, ?_⟩
  · have hΓ0 : CtxWfSameMotive [] := .emp
    have hΓ1 : CtxWfSameMotive [.nat] := .ext hΓ0 (.nWf hΓ0)
    have hΓ2 : CtxWfSameMotive [.nat, .nat] := .ext hΓ1 (.nWf hΓ1)
    have hBeta : ∀ {Δ : Ctx} {u : Exp}, CtxWfSameMotive Δ → TypingSameMotive Δ u .nat →
        TypingSameMotive Δ (.app (.lam .nat) u) (.ty 0) ∧
        TermEqSameMotive Δ (.app (.lam .nat) u) .nat (.ty 0) := fun {Δ _} hΔ hu =>
      have hΔN : CtxWfSameMotive (.nat :: Δ) := .ext hΔ (.nWf hΔ)
      have hNat1 : TypingSameMotive Δ .nat (.ty 1) :=
        .subsump (.uWf 1 hΔ) (.nWf hΔ) (.subUniv hΔ (Nat.zero_le 1))
      ⟨.lamE hNat1 (.uWf 0 hΔN) (.lamI (.nWf hΔ) (.nWf hΔN)) hu,
        .piBeta hNat1 (.uWf 0 hΔN) (.nWf hΔN) hu⟩
    have hM : TypingSameMotive (.nat :: [.nat]) M (.ty 0) :=
      (hBeta hΓ2 (.var hΓ2 (.here [.nat] .nat))).1
    have hΓM : CtxWfSameMotive (M :: .nat :: [.nat]) := .ext hΓ2 hM
    rcases hBeta hΓ1 (.zeI hΓ1) with ⟨hMze_ty, hMze_eq⟩
    rcases hBeta hΓM (.suI (.var hΓM (.there M (.here [.nat] .nat)))) with ⟨hMsu_ty, hMsu_eq⟩
    have hx0 : TypingSameMotive [.nat] (.var 0) .nat := .var hΓ1 (.here [] .nat)
    exact .subsump (.nWf hΓ1)
      (.nE hM (.subsump hMze_ty (.zeI hΓ1) (.subEq hMze_ty hMze_eq.tmSym))
        (.subsump hMsu_ty (.zeI hΓM) (.subEq hMsu_ty hMsu_eq.tmSym)) hx0)
      (.subEq (.nWf hΓ1) (hBeta hΓ1 hx0).2)
  · rintro ⟨w, hNbe_w, hEq⟩
    cases hNbe_w.det hNbe_v
    rcases hEq.joinComp with ⟨d, hd1, hd2⟩
    have hd1_eq := parComp_nf_elimN_var (.var 0)
      (fun _ h => by cases h; rfl) (fun _ h => by cases h; rfl) d (by simpa [t, M] using hd1)
    have hd2_eq := parComp_nf_elimN_var .nat
      (fun _ h => by cases h; rfl) (fun _ h => by cases h; rfl) d (by simpa [v] using hd2)
    rw [hd1_eq] at hd2_eq; nomatch hd2_eq

end Papers.arxiv_2610_21131
