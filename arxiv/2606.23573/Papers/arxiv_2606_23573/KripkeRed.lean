module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Berardi, Ugo de' Liguoro, Daisuke
   Kimura, Daniel Osorio-Valencia, "An Infinitary Lambda Calculus with Global Trace Condition
   (Extended Abstract)", arXiv:2606.23573, https://arxiv.org/abs/2606.23573. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23573.FinBranching

/-!
# Depth-Indexed Kripke Reducibility Candidates (`CC` and `KripkeRed`)

This module develops the depth-indexed reducibility predicate `CC d t` (no infinite `LevelStep k`
chain after any `DeepRed 0` reduct for `k ≤ d`) and the Kripke logical relation `KripkeRed d A t`
used to prove strong `cond`-convergence of all terms in `GTC` (Theorem 2.1 of `arXiv:2606.23573`).

## Main definitions

- `CC d t`: depth-`d` `cond`-convergence predicate on `Term`.
- `KripkeRed d A t`: Kripke logical relation indexed by `cond`-depth `d` and simple type `A`.

## Main results

- `isCondConvergent_of_forall_cc`: if `∀ d, CC d t`, then every transfinite reduction sequence
  starting at `t` of arbitrary ordinal length `α : Ordinal.{u}` is `cond`-convergent.
- `KripkeRed.finCondBranching`, `KripkeRed.cc`, `KripkeRed.red_closed`, `KripkeRed.var_spine`:
  reducibility candidate properties CR1–CR3.
- `KripkeRed.zero`, `KripkeRed.succ`, `KripkeRed.of_succ`, `KripkeRed.headBeta`,
  `KripkeRed.headCond`: constructor and head-expansion closure lemmas.
-/

namespace Papers.arxiv_2606_23573

public section

universe u

/-! ### `CC d t` and Bridge to Transfinite `cond`-Convergence -/

/-- A term `t` satisfies `CC d t` if every `DeepRed 0`-reduct of `t` is accessible under
`LevelStep k` for all `k ≤ d`. -/
def CC (d : ℕ) (t : Term) : Prop :=
  ∀ k ≤ d, ∀ t', DeepRed 0 t t' → Acc (fun v u => LevelStep k u v) t'

theorem CC.mono {d₁ d₂ : ℕ} {t : Term} (hle : d₁ ≤ d₂) (h : CC d₂ t) : CC d₁ t :=
  fun k hk t' hred => h k (hk.trans hle) t' hred

theorem CC.red_closed {d : ℕ} {t u : Term} (h : CC d t) (hred : DeepRed 0 t u) : CC d u :=
  fun k hk t' hred' => h k hk t' (hred.trans hred')

theorem CC.acc_levelStep {d k : ℕ} {t : Term} (h : CC d t) (hk : k ≤ d) :
    Acc (fun v u => LevelStep k u v) t :=
  h k hk t (DeepRed.refl 0 t)

/-- `Acc (flip (LevelStep k))` is preserved under `DeepRed (k + 1)`. -/
theorem acc_levelStep_of_deepRed_succ {k : ℕ} {t t' : Term}
    (hacc : Acc (fun v u => LevelStep k u v) t) (hred : DeepRed (k + 1) t t') :
    Acc (fun v u => LevelStep k u v) t' :=
  Acc.intro t' (fun _ hv => hacc.inv (hv.comp_deepRed_succ hred))

/-- `Acc (flip (LevelStep 0))` is preserved under `DeepRed 0`. -/
theorem acc_levelStep0_of_deepRed0 {t t' : Term}
    (hacc : Acc (fun v u => LevelStep 0 u v) t) (hred : DeepRed 0 t t') :
    Acc (fun v u => LevelStep 0 u v) t' := by
  obtain ⟨w, hrt, h1⟩ := deepRed0_iff_fin0Red.1 hred
  have hacc_w : Acc (fun v u => LevelStep 0 u v) w := by
    clear h1
    induction hrt with
    | refl => exact hacc
    | tail _ hstep ih => exact ih.inv hstep
  exact acc_levelStep_of_deepRed_succ hacc_w h1

/-- `Acc (flip StepOrSucc)` is preserved under `DeepRed 0`. -/
theorem acc_stepOrSucc_of_deepRed0 {t t' : Term}
    (hacc : Acc (fun v u => StepOrSucc u v) t) (hred : DeepRed 0 t t') :
    Acc (fun v u => StepOrSucc u v) t' := by
  obtain ⟨w, hrt, h1⟩ := deepRed0_iff_fin0Red.1 hred
  have hacc_w : Acc (fun v u => StepOrSucc u v) w := by
    clear h1
    induction hrt with
    | refl => exact hacc
    | tail _ hstep ih => exact ih.inv (Or.inl hstep)
  exact Acc.intro t' (fun v hv => hacc_w.inv (hv.comp_deepRed_one h1))

private lemma acc_no_inf_chain {α : Type*} {r : α → α → Prop} {x : α} (hacc : Acc r x) :
    ∀ f : ℕ → α, f 0 = x → (∀ n, r (f (n + 1)) (f n)) → False := by
  induction hacc with
  | intro y _ ih =>
    intro f hf0 hstep
    have h1 : r (f 1) y := hf0 ▸ hstep 0
    exact ih (f 1) h1 (fun n => f (n + 1)) rfl (fun n => hstep (n + 1))

private lemma exists_bound_of_forall_lt {lam : Ordinal.{u}} (hlim : Order.IsSuccLimit lam)
    {P : Ordinal.{u} → ℕ → Prop} (M : ℕ)
    (h : ∀ j < M, ∃ β < lam, ∀ γ < lam, β ≤ γ → P γ j) :
    ∃ β < lam, ∀ γ < lam, β ≤ γ → ∀ j < M, P γ j := by
  induction M with
  | zero =>
    exact ⟨0, hlim.bot_lt, fun _ _ _ _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ M ih =>
    obtain ⟨β₁, hβ₁, h1⟩ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    obtain ⟨β₂, hβ₂, h2⟩ := h M (Nat.lt_succ_self M)
    refine ⟨max β₁ β₂, max_lt hβ₁ hβ₂, fun γ hγ hle j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
    · exact h1 γ hγ (le_trans (le_max_left _ _) hle) j hlt
    · exact h2 γ hγ (le_trans (le_max_right _ _) hle)

/-- Bridge theorem: if `t` satisfies `CC d t` for all `d : ℕ`, then every transfinite reduction
sequence starting at `t` (of any ordinal length `α : Ordinal.{u}`) is `cond`-convergent. -/
theorem isCondConvergent_of_forall_cc {α : Ordinal.{u}} (R : TransfReduction α)
    (h0 : 0 < α) (hcc : ∀ d : ℕ, CC d (R.term 0 h0)) : IsCondConvergent R := by
  classical
  refine Classical.byContradiction (fun hnot => ?_)
  rw [isCondConvergent_iff] at hnot
  push Not at hnot
  let Bad : Set Ordinal.{u} :=
    { lam | ∃ (hlim : Order.IsSuccLimit lam) (hlam : lam ≤ α) (M : ℕ),
        ∀ β < lam, ∃ γ, ∃ (hγ : γ < lam), β ≤ γ ∧
          (R.term γ (lt_of_lt_of_le hγ hlam)).condDepth
            (R.pos γ (lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit hlim hγ) hlam)) < M }
  have hBad_ne : Bad.Nonempty := by
    obtain ⟨lam, hlim, hlam, M, hM⟩ := hnot
    exact ⟨lam, hlim, hlam, M, hM⟩
  let lam := wellFounded_lt.min Bad hBad_ne
  obtain ⟨hlim, hlam, M, hM⟩ := wellFounded_lt.min_mem Bad hBad_ne
  have hmin : ∀ lam' < lam, ∀ (hlim' : Order.IsSuccLimit lam') (hlam' : lam' ≤ α) (K : ℕ),
      ∃ β < lam', ∀ γ (hγ : γ < lam'), β ≤ γ →
        K ≤ (R.term γ (lt_of_lt_of_le hγ hlam')).condDepth
          (R.pos γ (lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit hlim' hγ) hlam')) := by
    intro lam' hlt hlim' hlam' K
    refine Classical.byContradiction (fun hfail => ?_)
    push Not at hfail
    exact wellFounded_lt.not_lt_min Bad (x := lam') ⟨hlim', hlam', K, hfail⟩ hlt
  have hBadDepth_ex : ∃ d : ℕ,
      ∀ β < lam, ∃ γ, ∃ (hγ : γ < lam), β ≤ γ ∧
        (R.term γ (lt_of_lt_of_le hγ hlam)).condDepth
          (R.pos γ (lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit hlim hγ) hlam)) = d := by
    refine Classical.byContradiction (fun hno => ?_)
    push Not at hno
    have hne_all : ∀ j < M, ∃ β < lam, ∀ γ (hγ : γ < lam), β ≤ γ →
        (R.term γ (lt_of_lt_of_le hγ hlam)).condDepth
          (R.pos γ (lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit hlim hγ) hlam)) ≠ j := by
      intro j _
      obtain ⟨β, hβ, hne⟩ := hno j
      exact ⟨β, hβ, hne⟩
    obtain ⟨β, hβ, hall⟩ := exists_bound_of_forall_lt hlim
      (P := fun γ j => ∀ (hγ : γ < lam),
        (R.term γ (lt_of_lt_of_le hγ hlam)).condDepth
          (R.pos γ (lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit hlim hγ) hlam)) ≠ j)
      M (fun j hj => by
        obtain ⟨β, hβ, hne⟩ := hne_all j hj
        exact ⟨β, hβ, fun γ hγ hle _ => hne γ hγ hle⟩)
    obtain ⟨γ, hγ, hβγ, hltM⟩ := hM β hβ
    exact hall γ hγ hβγ _ hltM hγ rfl
  let d := Nat.find hBadDepth_ex
  have hd_cofinal : ∀ β < lam, ∃ γ, ∃ (hγ : γ < lam), β ≤ γ ∧
      (R.term γ (lt_of_lt_of_le hγ hlam)).condDepth
        (R.pos γ (lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit hlim hγ) hlam)) = d :=
    Nat.find_spec hBadDepth_ex
  have hlt_not : ∀ j < d, ∃ β < lam, ∀ γ (hγ : γ < lam), β ≤ γ →
      (R.term γ (lt_of_lt_of_le hγ hlam)).condDepth
        (R.pos γ (lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit hlim hγ) hlam)) ≠ j := by
    intro j hj
    have hnotj := Nat.find_min hBadDepth_ex hj
    push Not at hnotj
    exact hnotj
  obtain ⟨β₀, hβ₀, hβ₀_ge⟩ := exists_bound_of_forall_lt hlim
    (P := fun γ j => ∀ (hγ : γ < lam),
      (R.term γ (lt_of_lt_of_le hγ hlam)).condDepth
        (R.pos γ (lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit hlim hγ) hlam)) ≠ j)
    d (fun j hj => by
      obtain ⟨β, hβ, hne⟩ := hlt_not j hj
      exact ⟨β, hβ, fun γ hγ hle _ => hne γ hγ hle⟩)
  have hge_d : ∀ γ (hγ : γ < lam), β₀ ≤ γ →
      d ≤ (R.term γ (lt_of_lt_of_le hγ hlam)).condDepth
        (R.pos γ (lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit hlim hγ) hlam)) := by
    intro γ hγ hle
    refine Classical.byContradiction (fun hlt => ?_)
    have hlt' : (R.term γ (lt_of_lt_of_le hγ hlam)).condDepth
        (R.pos γ (lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit hlim hγ) hlam)) < d :=
      Nat.lt_of_not_le hlt
    exact hβ₀_ge γ hγ hle _ hlt' hγ rfl
  let nextSet : Ordinal.{u} → Set Ordinal.{u} := fun ζ =>
    { γ | ∃ hγ : γ < lam, ζ ≤ γ ∧
        (R.term γ (lt_of_lt_of_le hγ hlam)).condDepth
          (R.pos γ (lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit hlim hγ) hlam)) = d }
  have hnext_ne : ∀ ζ < lam, (nextSet ζ).Nonempty := by
    intro ζ hζ
    obtain ⟨γ, hγ, hle, heq⟩ := hd_cofinal ζ hζ
    exact ⟨γ, hγ, hle, heq⟩
  let next : ∀ ζ, ζ < lam → Ordinal.{u} := fun ζ hζ =>
    wellFounded_lt.min (nextSet ζ) (hnext_ne ζ hζ)
  have hnext_spec : ∀ ζ (hζ : ζ < lam),
      ∃ hlt : next ζ hζ < lam, ζ ≤ next ζ hζ ∧
        (R.term (next ζ hζ) (lt_of_lt_of_le hlt hlam)).condDepth
          (R.pos (next ζ hζ) (lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit hlim hlt) hlam)) = d ∧
        (∀ ξ (hξ : ξ < lam), ζ ≤ ξ → ξ < next ζ hζ →
          (R.term ξ (lt_of_lt_of_le hξ hlam)).condDepth
            (R.pos ξ (lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit hlim hξ) hlam)) ≠ d) := by
    intro ζ hζ
    obtain ⟨hlt, hle, heq⟩ := wellFounded_lt.min_mem (nextSet ζ) (hnext_ne ζ hζ)
    refine ⟨hlt, hle, heq, fun ξ hξ hζξ hξlt hEqd => ?_⟩
    exact wellFounded_lt.not_lt_min (nextSet ζ) (x := ξ) ⟨hξ, hζξ, hEqd⟩ hξlt
  let η : ℕ → { γ : Ordinal.{u} // γ < lam } :=
    Nat.rec ⟨next β₀ hβ₀, (hnext_spec β₀ hβ₀).1⟩
      (fun _ prev =>
        let h1 := ord_add_one_lt_of_isSuccLimit hlim prev.2
        ⟨next (prev.1 + 1) h1, (hnext_spec (prev.1 + 1) h1).1⟩)
  have hη_ge : ∀ n, β₀ ≤ (η n).1 := by
    intro n
    induction n with
    | zero => exact (hnext_spec β₀ hβ₀).2.1
    | succ n ihn =>
      have h1 := ord_add_one_lt_of_isSuccLimit hlim (η n).2
      exact le_trans ihn (le_trans ord_lt_add_one.le (hnext_spec ((η n).1 + 1) h1).2.1)
  have hη_cd : ∀ n,
      (R.term (η n).1 (lt_of_lt_of_le (η n).2 hlam)).condDepth
        (R.pos (η n).1 (lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit hlim (η n).2) hlam)) = d := by
    intro n
    cases n with
    | zero => exact (hnext_spec β₀ hβ₀).2.2.1
    | succ n =>
      exact (hnext_spec ((η n).1 + 1) (ord_add_one_lt_of_isSuccLimit hlim (η n).2)).2.2.1
  have hη_succ_le : ∀ n, (η n).1 + 1 ≤ (η (n + 1)).1 := fun n =>
    (hnext_spec ((η n).1 + 1) (ord_add_one_lt_of_isSuccLimit hlim (η n).2)).2.1
  have hη_between : ∀ n ξ (hξ : ξ < lam), (η n).1 + 1 ≤ ξ → ξ < (η (n + 1)).1 →
      d + 1 ≤ (R.term ξ (lt_of_lt_of_le hξ hlam)).condDepth
        (R.pos ξ (lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit hlim hξ) hlam)) := by
    intro n ξ hξ hlo hhi
    have hge := hge_d ξ hξ (le_trans (hη_ge n) (le_trans ord_lt_add_one.le hlo))
    have hne := (hnext_spec ((η n).1 + 1)
      (ord_add_one_lt_of_isSuccLimit hlim (η n).2)).2.2.2 ξ hξ hlo hhi
    omega
  let u : ℕ → Term := fun n =>
    R.term ((η n).1 + 1) (lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit hlim (η n).2) hlam)
  have hu0 : DeepRed 0 (R.term 0 h0) (u 0) := by
    have hlt0 : (η 0).1 + 1 < lam := ord_add_one_lt_of_isSuccLimit hlim (η 0).2
    exact DeepRed.of_transfReduction R (zero_le) (lt_of_lt_of_le hlt0 hlam)
      (fun lam' hlim' hlam' K =>
        hmin lam' (lt_of_le_of_lt hlam' hlt0) hlim' (le_trans (le_trans hlam' hlt0.le) hlam) K)
      (fun _ _ _ _ => Nat.zero_le _)
  have hacc0 : Acc (fun v w => LevelStep d w v) (u 0) := hcc d d le_rfl (u 0) hu0
  have hchain : ∀ n, LevelStep d (u n) (u (n + 1)) := by
    intro n
    have hdeep : DeepRed (d + 1) (u n) (R.term (η (n + 1)).1 (lt_of_lt_of_le (η (n + 1)).2 hlam)) :=
      DeepRed.of_transfReduction R (hη_succ_le n) (lt_of_lt_of_le (η (n + 1)).2 hlam)
        (fun lam' hlim' hlam' K =>
          hmin lam' (lt_of_le_of_lt hlam' (η (n + 1)).2) hlim'
            (le_trans (le_trans hlam' (η (n + 1)).2.le) hlam) K)
        (fun ξ _ hlo hhi =>
          hη_between n ξ (lt_trans hhi (η (n + 1)).2) hlo hhi)
    refine ⟨R.term (η (n + 1)).1 (lt_of_lt_of_le (η (n + 1)).2 hlam),
      R.pos (η (n + 1)).1
        (lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit hlim (η (n + 1)).2) hlam),
      hdeep,
      R.step (η (n + 1)).1
        (lt_of_lt_of_le (ord_add_one_lt_of_isSuccLimit hlim (η (n + 1)).2) hlam),
      hη_cd (n + 1)⟩
  exact acc_no_inf_chain hacc0 u rfl hchain

/-! ### `DeepRed 0` Structural Inversions & Reusable `Acc` Product Combinators -/

theorem DeepRed.inv0_var {x : Var} {u : Term} (h : DeepRed 0 (Term.var x) u) :
    u = Term.var x := by
  obtain ⟨w, hrt, h1⟩ := deepRed0_iff_fin0Red.1 h
  have hw : w = Term.var x := by
    clear h1
    induction hrt with
    | refl => rfl
    | tail _ hstep ih =>
      subst ih
      obtain ⟨t₁, p, ht₁, hred, _⟩ := hstep
      rw [DeepRed.inv_var ht₁] at hred
      exact (not_reducesAt_var x p _ hred).elim
  subst hw
  exact DeepRed.inv_var h1

theorem DeepRed.inv0_zero {u : Term} (h : DeepRed 0 Term.zero u) : u = Term.zero := by
  obtain ⟨w, hrt, h1⟩ := deepRed0_iff_fin0Red.1 h
  have hw : w = Term.zero := by
    clear h1
    induction hrt with
    | refl => rfl
    | tail _ hstep ih =>
      subst ih
      obtain ⟨t₁, p, ht₁, hred, _⟩ := hstep
      rw [DeepRed.inv_zero ht₁] at hred
      exact (not_reducesAt_zero p _ hred).elim
  subst hw
  exact DeepRed.inv_zero h1

theorem DeepRed.inv0_succ {t u : Term} (h : DeepRed 0 (Term.succ t) u) :
    ∃ t', u = Term.succ t' ∧ DeepRed 0 t t' := by
  obtain ⟨w, hrt, h1⟩ := deepRed0_iff_fin0Red.1 h
  have hw : ∃ t₁, w = Term.succ t₁ ∧ DeepRed 0 t t₁ := by
    clear h1
    induction hrt with
    | refl => exact ⟨t, rfl, DeepRed.refl 0 t⟩
    | tail _ hstep ih =>
      obtain ⟨a, rfl, ha⟩ := ih
      obtain ⟨s₁, p, hs₁, hred, _⟩ := hstep
      obtain ⟨a₁, rfl, ha₁⟩ := DeepRed.inv_succ hs₁
      obtain ⟨q, a₂, rfl, hsub, rfl⟩ := reducesAt_succ_iff.1 hred
      exact ⟨a₂, rfl, (ha.trans (ha₁.mono (Nat.zero_le 1))).trans
        (DeepRed.of_reducesAt hsub (Nat.zero_le _))⟩
  obtain ⟨t₁, rfl, ht₁⟩ := hw
  obtain ⟨t', rfl, ht'⟩ := DeepRed.inv_succ h1
  exact ⟨t', rfl, ht₁.trans (ht'.mono (Nat.zero_le 1))⟩

theorem DeepRed.inv0_abs {x : Var} {A : SimpleType} {t u : Term}
    (h : DeepRed 0 (Term.abs x A t) u) :
    ∃ t', u = Term.abs x A t' ∧ DeepRed 0 t t' := by
  obtain ⟨w, hrt, h1⟩ := deepRed0_iff_fin0Red.1 h
  have hw : ∃ t₁, w = Term.abs x A t₁ ∧ DeepRed 0 t t₁ := by
    clear h1
    induction hrt with
    | refl => exact ⟨t, rfl, DeepRed.refl 0 t⟩
    | tail _ hstep ih =>
      obtain ⟨a, rfl, ha⟩ := ih
      obtain ⟨s₁, p, hs₁, hred, _⟩ := hstep
      obtain ⟨a₁, rfl, ha₁⟩ := DeepRed.inv_abs hs₁
      obtain ⟨q, a₂, rfl, hsub, rfl⟩ := reducesAt_abs_iff.1 hred
      exact ⟨a₂, rfl, (ha.trans (ha₁.mono (Nat.zero_le 1))).trans
        (DeepRed.of_reducesAt hsub (Nat.zero_le _))⟩
  obtain ⟨t₁, rfl, ht₁⟩ := hw
  obtain ⟨t', rfl, ht'⟩ := DeepRed.inv_abs h1
  exact ⟨t', rfl, ht₁.trans (ht'.mono (Nat.zero_le 1))⟩

theorem DeepRed.inv0_cond {t s u : Term} (h : DeepRed 0 (Term.cond t s) u) :
    ∃ t' s', u = Term.cond t' s' ∧ DeepRed 0 t t' ∧ DeepRed 0 s s' := by
  obtain ⟨w, hrt, h1⟩ := deepRed0_iff_fin0Red.1 h
  have hw : ∃ t₁ s₁, w = Term.cond t₁ s₁ ∧ DeepRed 0 t t₁ ∧ DeepRed 0 s s₁ := by
    clear h1
    induction hrt with
    | refl => exact ⟨t, s, rfl, DeepRed.refl 0 t, DeepRed.refl 0 s⟩
    | tail _ hstep ih =>
      obtain ⟨a, b, rfl, ha, hb⟩ := ih
      obtain ⟨r₁, p, hr₁, hred, hcd⟩ := hstep
      obtain ⟨a₁, b₁, rfl, ha₁, hb₁⟩ := DeepRed.inv_cond hr₁
      rcases reducesAt_cond_iff.1 hred with ⟨q, a₂, rfl, hsub, rfl⟩ | ⟨q, b₂, rfl, hsub, rfl⟩
      · exact ⟨a₂, b₁, rfl,
          (ha.trans (ha₁.mono (Nat.zero_le 1))).trans (DeepRed.of_reducesAt hsub (Nat.zero_le _)),
          hb.trans hb₁⟩
      · simp only [Term.condDepth_cond_true] at hcd; omega
  obtain ⟨t₁, s₁, rfl, ht₁, hs₁⟩ := hw
  obtain ⟨t', s', rfl, ht', hs'⟩ := DeepRed.inv_cond h1
  exact ⟨t', s', rfl, ht₁.trans (ht'.mono (Nat.zero_le 1)), hs₁.trans hs'⟩

private lemma forall₂_refl {α : Type*} {R : α → α → Prop} (hrefl : ∀ x, R x x) :
    ∀ l : List α, List.Forall₂ R l l
  | [] => .nil
  | x :: xs => .cons (hrefl x) (forall₂_refl hrefl xs)

private lemma forall₂_trans {α : Type*} {R : α → α → Prop}
    (htrans : ∀ {x y z}, R x y → R y z → R x z) {l₁ l₂ l₃ : List α}
    (h₁ : List.Forall₂ R l₁ l₂) (h₂ : List.Forall₂ R l₂ l₃) : List.Forall₂ R l₁ l₃ := by
  induction h₁ generalizing l₃ with
  | nil => cases h₂; exact .nil
  | cons hab _ ih =>
    cases h₂ with
    | cons hbc hrest => exact .cons (htrans hab hbc) (ih hrest)

private lemma forall₂_mono {α : Type*} {R S : α → α → Prop} (hRS : ∀ {x y}, R x y → S x y)
    {l₁ l₂ : List α} (h : List.Forall₂ R l₁ l₂) : List.Forall₂ S l₁ l₂ := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (hRS hab) ih

private lemma forall₂_deepRed_trans {d : ℕ} {l₁ l₂ l₃ : List Term}
    (h₁ : List.Forall₂ (DeepRed d) l₁ l₂) (h₂ : List.Forall₂ (DeepRed d) l₂ l₃) :
    List.Forall₂ (DeepRed d) l₁ l₃ :=
  forall₂_trans (fun ha hb => ha.trans hb) h₁ h₂

private lemma forall₂_deepRed_mono {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) {l₁ l₂ : List Term}
    (h : List.Forall₂ (DeepRed d₂) l₁ l₂) : List.Forall₂ (DeepRed d₁) l₁ l₂ :=
  forall₂_mono (fun ha => ha.mono hle) h

/-- One-step reduction inside a list of arguments `l`: one component steps by `ReducesAt` with
the same `cond`-depth, and all other components stay fixed. -/
private inductive ListReducesAt (k : ℕ) : List Term → List Term → Prop where
  | head {a a' : Term} {rest : List Term} {p : Pos} :
      ReducesAt a p a' → a.condDepth p = k → ListReducesAt k (a :: rest) (a' :: rest)
  | tail {a : Term} {rest rest' : List Term} :
      ListReducesAt k rest rest' → ListReducesAt k (a :: rest) (a :: rest')

private lemma listReducesAt_append_right {k : ℕ} {rest rest' : List Term} (a : Term)
    (h : ListReducesAt k rest rest') : ListReducesAt k (rest ++ [a]) (rest' ++ [a]) := by
  induction h with
  | head hr hcd => simpa only [List.cons_append] using ListReducesAt.head hr hcd
  | tail _ ih => simpa only [List.cons_append] using ListReducesAt.tail ih

private lemma listReducesAt_append_singleton {k : ℕ} {a a' : Term} {p : Pos}
    (hred : ReducesAt a p a') (hcd : a.condDepth p = k) (rest : List Term) :
    ListReducesAt k (rest ++ [a]) (rest ++ [a']) := by
  induction rest with
  | nil => exact ListReducesAt.head hred hcd
  | cons _ _ ih => exact ListReducesAt.tail ih

private lemma listReducesAt_to_forall₂ {k : ℕ} {l l' : List Term} (h : ListReducesAt k l l') :
    List.Forall₂ (DeepRed k) l l' := by
  induction h with
  | head hred hcd =>
    exact .cons (DeepRed.of_reducesAt hred (le_of_eq hcd.symm)) (forall₂_refl (DeepRed.refl k) _)
  | tail _ ih => exact .cons (DeepRed.refl k _) ih

/-- One-step `LevelStep k` on one component of a list, with `DeepRed (k + 1)` on all others. -/
private inductive ListLevelStep (k : ℕ) : List Term → List Term → Prop where
  | head {a a' : Term} {rest rest' : List Term} :
      LevelStep k a a' → List.Forall₂ (DeepRed (k + 1)) rest rest' →
      ListLevelStep k (a :: rest) (a' :: rest')
  | tail {a a' : Term} {rest rest' : List Term} :
      DeepRed (k + 1) a a' → ListLevelStep k rest rest' →
      ListLevelStep k (a :: rest) (a' :: rest')

private lemma listLevelStep_comp_forall₂ {k : ℕ} {l₀ l₁ l₂ : List Term}
    (h01 : List.Forall₂ (DeepRed (k + 1)) l₀ l₁) (h12 : ListLevelStep k l₁ l₂) :
    ListLevelStep k l₀ l₂ := by
  induction h01 generalizing l₂ with
  | nil => cases h12
  | cons ha hrest ih =>
    cases h12 with
    | head hls hrest' =>
      exact .head (hls.comp_deepRed_succ ha)
        (forall₂_trans (fun h1 h2 => h1.trans h2) hrest hrest')
    | tail ha' hls =>
      exact .tail (ha.trans ha') (ih hls)

private lemma listLevelStep_of_forall₂_reducesAt {k : ℕ} {l₀ l₁ l₂ : List Term}
    (h01 : List.Forall₂ (DeepRed (k + 1)) l₀ l₁) (h12 : ListReducesAt k l₁ l₂) :
    ListLevelStep k l₀ l₂ := by
  induction h01 generalizing l₂ with
  | nil => cases h12
  | cons ha hrest ih =>
    cases h12 with
    | head hred hcd => exact .head ⟨_, _, ha, hred, hcd⟩ hrest
    | tail hsub => exact .tail ha (ih hsub)

/-- General two-component `Acc` combinator pairing a list component (`ListLevelStep m₁`) with a
single term component (`LevelStep m₂`). -/
private lemma acc_list_pair_deepRed {m₁ m₂ : ℕ} {P : List Term → Term → Prop}
    {l₀ : List Term} (hL : Acc (fun v u => ListLevelStep m₁ u v) l₀)
    (hstep : ∀ l b,
      (∀ l' b', ListLevelStep m₁ l l' → DeepRed (m₂ + 1) b b' → P l' b') →
      (∀ l' b', List.Forall₂ (DeepRed (m₁ + 1)) l l' → LevelStep m₂ b b' → P l' b') →
      P l b) :
    ∀ {b₀ : Term}, Acc (fun v u => LevelStep m₂ u v) b₀ →
      ∀ l b, List.Forall₂ (DeepRed (m₁ + 1)) l₀ l → DeepRed (m₂ + 1) b₀ b → P l b := by
  induction hL with
  | intro l₀ _ ihL =>
    intro b₀ hB
    induction hB with
    | intro b₀ hB_inv ihB =>
      intro l b hl hb
      refine hstep l b ?_ ?_
      · intro l' b' hll' hbb'
        exact ihL l' (listLevelStep_comp_forall₂ hl hll') (Acc.intro b₀ hB_inv) l' b'
          (forall₂_refl (DeepRed.refl _) l') (hb.trans hbb')
      · intro l' b' hll' hbb'
        exact ihB b' (hbb'.comp_deepRed_succ hb) l' b'
          (forall₂_trans (fun h1 h2 => h1.trans h2) hl hll') (DeepRed.refl _ b')

/-- List accessibility: if every element of `l` is accessible under `LevelStep k`, then `l` is
accessible under `ListLevelStep k`. -/
private lemma acc_listLevelStep {k : ℕ} :
    ∀ {l : List Term}, (∀ a ∈ l, Acc (fun v u => LevelStep k u v) a) →
      Acc (fun v u => ListLevelStep k u v) l
  | [], _ => Acc.intro [] (fun _ h => nomatch h)
  | a :: rest, hall => by
    have ha : Acc (fun v u => LevelStep k u v) a := hall a (List.mem_cons_self)
    have hrest : Acc (fun v u => ListLevelStep k u v) rest :=
      acc_listLevelStep (fun b hb => hall b (List.mem_cons_of_mem a hb))
    have hpair := acc_list_pair_deepRed (m₁ := k) (m₂ := k)
      (P := fun r x => Acc (fun v u => ListLevelStep k u v) (x :: r)) hrest
      (fun r x ih1 ih2 => Acc.intro (x :: r) (fun l' hl' => by
        cases hl' with
        | head hls hr' => exact ih2 _ _ hr' hls
        | tail hx' hls => exact ih1 _ _ hls hx'))
      ha rest a (forall₂_refl (DeepRed.refl _) rest) (DeepRed.refl _ a)
    exact hpair

/-- Inversion of `ReducesAt (Term.applyList t args) p w`: either a root contraction on a prefix
of the spine, a contraction inside `t`, or a contraction inside one of the arguments `args`. -/
private lemma reducesAt_applyList_cases {t w : Term} {args : List Term} {p : Pos}
    (h : ReducesAt (Term.applyList t args) p w) :
    (∃ k, ∃ hk : k < args.length, ∃ w₀ : Term,
      p = List.replicate (args.length - k - 1) false ∧
      RootReduces (Term.app (Term.applyList t (args.take k)) args[k]) w₀ ∧
      w = Term.applyList w₀ (args.drop (k + 1))) ∨
    (∃ q t', p = List.replicate args.length false ++ q ∧ ReducesAt t q t' ∧
      w = Term.applyList t' args ∧ (Term.applyList t args).condDepth p = t.condDepth q) ∨
    (∃ args', ListReducesAt ((Term.applyList t args).condDepth p) args args' ∧
      w = Term.applyList t args') := by
  induction args using List.reverseRecOn generalizing p w with
  | nil =>
    rw [Term.applyList_nil] at h ⊢
    exact Or.inr (Or.inl ⟨p, w, rfl, h, (Term.applyList_nil w).symm, rfl⟩)
  | append_singleton rest a ih =>
    rw [Term.applyList_concat] at h ⊢
    rcases reducesAt_app_iff.1 h with ⟨rfl, hroot⟩ | ⟨q, wL, rfl, hsub, rfl⟩ |
        ⟨q, a', rfl, hsub, rfl⟩
    · left
      refine ⟨rest.length, by simp, w, ?_, ?_, ?_⟩
      · simp
      · simpa [List.take_left] using hroot
      · simp
    · rcases ih hsub with ⟨k, hk, w₀, rfl, hroot, rfl⟩ | ⟨r, t', rfl, ht', rfl, hcd⟩ |
          ⟨rest', hlist, rfl⟩
      · left
        refine ⟨k, by simp; omega, w₀, ?_, ?_, ?_⟩
        · have hsub_eq : (rest ++ [a]).length - k - 1 = (rest.length - k - 1) + 1 := by
            simp; omega
          rw [hsub_eq, List.replicate_succ]
        · have htake : (rest ++ [a]).take k = rest.take k := List.take_append_of_le_length hk.le
          have hget : (rest ++ [a])[k]'(by simp; omega) = rest[k] :=
            List.getElem_append_left hk
          rw [htake, hget]
          exact hroot
        · have hdrop : (rest ++ [a]).drop (k + 1) = rest.drop (k + 1) ++ [a] := by
            rw [List.drop_append_of_le_length (by omega)]
          rw [hdrop, Term.applyList_concat]
      · right; left
        refine ⟨r, t', ?_, ht', (Term.applyList_concat t' rest a).symm, ?_⟩
        · simp only [List.length_append, List.length_singleton, List.replicate_succ,
            List.cons_append]
        · simp only [Term.condDepth_app_false]; exact hcd
      · right; right
        refine ⟨rest' ++ [a], ?_, (Term.applyList_concat t rest' a).symm⟩
        simpa only [Term.condDepth_app_false] using listReducesAt_append_right a hlist
    · right; right
      refine ⟨rest ++ [a'], ?_, (Term.applyList_concat t rest a').symm⟩
      simpa only [Term.condDepth_app_true] using listReducesAt_append_singleton hsub rfl rest

private lemma not_rootReduces_applyList_var {x : Var} {args : List Term} {a w : Term} :
    ¬ RootReduces (Term.app (Term.applyList (Term.var x) args) a) w := by
  intro h
  generalize hEq : Term.app (Term.applyList (Term.var x) args) a = r at h
  rcases h with hbeta | hcond
  · cases hbeta with
    | beta y A b u =>
      have hL := (Term.app_injective hEq).1
      cases args using List.reverseRecOn with
      | nil => rw [Term.applyList_nil] at hL; exact Term.var_ne_abs hL
      | append_singleton rest b' => rw [Term.applyList_concat] at hL; exact Term.abs_ne_app hL.symm
  · cases hcond with
    | zero u f =>
      have hL := (Term.app_injective hEq).1
      cases args using List.reverseRecOn with
      | nil => rw [Term.applyList_nil] at hL; exact Term.var_ne_cond hL
      | append_singleton rest b' => rw [Term.applyList_concat] at hL; exact Term.app_ne_cond hL
    | succ u f v =>
      have hL := (Term.app_injective hEq).1
      cases args using List.reverseRecOn with
      | nil => rw [Term.applyList_nil] at hL; exact Term.var_ne_cond hL
      | append_singleton rest b' => rw [Term.applyList_concat] at hL; exact Term.app_ne_cond hL

private lemma not_rootReduces_app_app {t₁ t₂ s w : Term} :
    ¬ RootReduces (Term.app (Term.app t₁ t₂) s) w := by
  intro h
  generalize hEq : Term.app (Term.app t₁ t₂) s = r at h
  rcases h with hbeta | hcond
  · cases hbeta with
    | beta _ _ _ _ => exact Term.abs_ne_app (Term.app_injective hEq).1.symm
  · cases hcond with
    | zero _ _ => exact Term.app_ne_cond (Term.app_injective hEq).1
    | succ _ _ _ => exact Term.app_ne_cond (Term.app_injective hEq).1

theorem DeepRed.inv0_var_applyList {x : Var} {args : List Term} {u : Term}
    (h : DeepRed 0 (Term.applyList (Term.var x) args) u) :
    ∃ args', u = Term.applyList (Term.var x) args' ∧ List.Forall₂ (DeepRed 0) args args' := by
  obtain ⟨w, hrt, h1⟩ := deepRed0_iff_fin0Red.1 h
  have hw : ∃ as₁, w = Term.applyList (Term.var x) as₁ ∧ List.Forall₂ (DeepRed 0) args as₁ := by
    clear h1
    induction hrt with
    | refl => exact ⟨args, rfl, forall₂_refl (DeepRed.refl 0) args⟩
    | tail _ hstep ih =>
      obtain ⟨as₁, rfl, has₁⟩ := ih
      obtain ⟨r₁, p, hr₁, hred, _⟩ := hstep
      obtain ⟨t₁, as₂, rfl, ht₁, has₂⟩ := DeepRed.inv_applyList hr₁
      have htv := DeepRed.inv_var ht₁
      subst htv
      rcases reducesAt_applyList_cases hred with
          ⟨k, _, _, _, hroot, _⟩ | ⟨q, _, _, hvar, _, _⟩ | ⟨as₃, hlist, rfl⟩
      · exact (not_rootReduces_applyList_var hroot).elim
      · exact (not_reducesAt_var x q _ hvar).elim
      · refine ⟨as₃, rfl, ?_⟩
        exact forall₂_deepRed_trans
          (forall₂_deepRed_trans has₁ (forall₂_deepRed_mono (Nat.zero_le 1) has₂))
          (forall₂_deepRed_mono (Nat.zero_le _) (listReducesAt_to_forall₂ hlist))
  obtain ⟨as₁, rfl, has₁⟩ := hw
  obtain ⟨t', args', rfl, ht', hargs'⟩ := DeepRed.inv_applyList h1
  rw [DeepRed.inv_var ht']
  exact ⟨args', rfl,
    forall₂_deepRed_trans has₁ (forall₂_deepRed_mono (Nat.zero_le 1) hargs')⟩

/-! ### `CC` Projection and Constructor Lemmas -/

private lemma levelStep_appL {k : ℕ} {t u s : Term} (h : LevelStep k t u) :
    LevelStep k (Term.app t s) (Term.app u s) := by
  obtain ⟨t₁, p, h1, hred, hcd⟩ := h
  exact ⟨Term.app t₁ s, false :: p, DeepRed.appL h1, ReducesAt.appL hred, by simpa using hcd⟩

private lemma levelStep_appR {k : ℕ} {t s u : Term} (h : LevelStep k s u) :
    LevelStep k (Term.app t s) (Term.app t u) := by
  obtain ⟨s₁, p, h1, hred, hcd⟩ := h
  exact ⟨Term.app t s₁, true :: p, DeepRed.appR h1, ReducesAt.appR hred, by simpa using hcd⟩

private lemma levelStep_succ {k : ℕ} {t u : Term} (h : LevelStep k t u) :
    LevelStep k (Term.succ t) (Term.succ u) := by
  obtain ⟨t₁, p, h1, hred, hcd⟩ := h
  exact ⟨Term.succ t₁, false :: p, DeepRed.succ h1, ReducesAt.succ hred, by simpa using hcd⟩

private lemma levelStep_subst {k : ℕ} {t u s : Term} {x : Var} (h : LevelStep k t u) :
    LevelStep k (t.subst x s) (u.subst x s) := by
  obtain ⟨t₁, p, h1, hred, hcd⟩ := h
  exact ⟨t₁.subst x s, p, h1.subst x s, hred.subst x s, by rw [hred.condDepth_subst]; exact hcd⟩

private lemma acc_pullback {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} (f : α → β)
    (hf : ∀ {x y}, r x y → s (f x) (f y)) {x : α} (hacc : Acc s (f x)) : Acc r x := by
  generalize hy : f x = y at hacc
  induction hacc generalizing x with
  | intro y _ ih =>
    subst hy
    exact Acc.intro x (fun x' hx' => ih (f x') (hf hx') rfl)

theorem CC.of_app_left {d : ℕ} {t s : Term} (h : CC d (Term.app t s)) : CC d t := by
  intro k hk t' hred
  exact acc_pullback (r := fun v u => LevelStep k u v) (s := fun v u => LevelStep k u v)
    (fun u => Term.app u s) (fun hls => levelStep_appL hls)
    (h k hk (Term.app t' s) (DeepRed.appL hred))

theorem CC.of_app_right {d : ℕ} {t s : Term} (h : CC d (Term.app t s)) : CC d s := by
  intro k hk s' hred
  exact acc_pullback (r := fun v u => LevelStep k u v) (s := fun v u => LevelStep k u v)
    (fun u => Term.app t u) (fun hls => levelStep_appR hls)
    (h k hk (Term.app t s') (DeepRed.appR hred))

theorem CC.of_applyList_left {d : ℕ} {t : Term} {args : List Term}
    (h : CC d (Term.applyList t args)) : CC d t := by
  induction args generalizing t with
  | nil => rwa [Term.applyList_nil] at h
  | cons a rest ih =>
    rw [Term.applyList_cons] at h
    exact (ih h).of_app_left

theorem CC.of_applyList_mem {d : ℕ} {t : Term} {args : List Term}
    (h : CC d (Term.applyList t args)) {a : Term} (ha : a ∈ args) : CC d a := by
  induction args generalizing t with
  | nil => cases ha
  | cons b rest ih =>
    rw [Term.applyList_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact (CC.of_applyList_left h).of_app_right
    · exact ih h ha'

theorem CC.of_succ {d : ℕ} {t : Term} (h : CC d (Term.succ t)) : CC d t := by
  intro k hk t' hred
  exact acc_pullback (r := fun v u => LevelStep k u v) (s := fun v u => LevelStep k u v)
    Term.succ (fun hls => levelStep_succ hls)
    (h k hk (Term.succ t') (DeepRed.succ hred))

theorem CC.of_subst {d : ℕ} {t s : Term} {x : Var} (h : CC d (t.subst x s)) : CC d t := by
  intro k hk t' hred
  exact acc_pullback (r := fun v u => LevelStep k u v) (s := fun v u => LevelStep k u v)
    (fun u => u.subst x s) (fun hls => levelStep_subst hls)
    (h k hk (t'.subst x s) (hred.subst x s))

theorem cc_zero (d : ℕ) : CC d Term.zero := by
  intro k _ t' hred
  rw [DeepRed.inv0_zero hred]
  refine Acc.intro Term.zero (fun v hv => ?_)
  obtain ⟨t₁, p, h1, hred', _⟩ := hv
  rw [DeepRed.inv_zero h1] at hred'
  exact (not_reducesAt_zero p v hred').elim

theorem cc_succ {d : ℕ} {t : Term} (h : CC d t) : CC d (Term.succ t) := by
  intro k hk w hred
  obtain ⟨t', rfl, ht'⟩ := DeepRed.inv0_succ hred
  have hacc := h k hk t' ht'
  clear ht' hred
  induction hacc with
  | intro a _ ih =>
    refine Acc.intro (Term.succ a) (fun v hv => ?_)
    obtain ⟨s₁, p, hs₁, hred', hcd⟩ := hv
    obtain ⟨a₁, rfl, ha₁⟩ := DeepRed.inv_succ hs₁
    obtain ⟨q, a₂, rfl, hsub, rfl⟩ := reducesAt_succ_iff.1 hred'
    rw [Term.condDepth_succ] at hcd
    exact ih a₂ ⟨a₁, q, ha₁, hsub, hcd⟩

theorem cc_var_applyList {d : ℕ} (x : Var) {args : List Term}
    (hargs : ∀ a ∈ args, CC d a) : CC d (Term.applyList (Term.var x) args) := by
  intro k hk w hred
  obtain ⟨as, rfl, has⟩ := DeepRed.inv0_var_applyList hred
  have hacc_as : ∀ a ∈ as, Acc (fun v u => LevelStep k u v) a := by
    have hmem : ∀ {l₁ l₂ : List Term}, List.Forall₂ (DeepRed 0) l₁ l₂ →
        (∀ a ∈ l₁, CC d a) → ∀ b ∈ l₂, Acc (fun v u => LevelStep k u v) b := by
      intro l₁ l₂ hf hl₁
      induction hf with
      | nil => intro _ hb; cases hb
      | cons hab _ ih =>
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb'
        · exact hl₁ _ List.mem_cons_self k hk _ hab
        · exact ih (fun c hc => hl₁ c (List.mem_cons_of_mem _ hc)) b hb'
    exact hmem has hargs
  have hlist_acc := acc_listLevelStep hacc_as
  clear hacc_as has hred
  induction hlist_acc with
  | intro l _ ih =>
    refine Acc.intro (Term.applyList (Term.var x) l) (fun v hv => ?_)
    obtain ⟨r₁, p, hr₁, hred', hcd⟩ := hv
    obtain ⟨t₁, l₁, rfl, ht₁, hl₁⟩ := DeepRed.inv_applyList hr₁
    rw [DeepRed.inv_var ht₁] at hred' hcd
    rcases reducesAt_applyList_cases hred' with
        ⟨_, _, _, _, hroot, _⟩ | ⟨q, _, _, hvar, _, _⟩ | ⟨l₂, hlist, rfl⟩
    · exact (not_rootReduces_applyList_var hroot).elim
    · exact (not_reducesAt_var x q _ hvar).elim
    · rw [hcd] at hlist
      exact ih l₂ (listLevelStep_of_forall₂_reducesAt hl₁ hlist)

/-! ### Kripke Logical Relation `KripkeRed d A t` -/

/-- Kripke logical relation indexed by `cond`-depth `d : ℕ` and simple type `A : SimpleType`. -/
def KripkeRed : ℕ → SimpleType → Term → Prop
  | d, .nat, t => FinCondBranching t ∧ CC d t ∧ Acc (fun v u => StepOrSucc u v) t
  | d, .arrow A B, t => ∀ k ≤ d, ∀ s, KripkeRed k A s → KripkeRed k B (Term.app t s)

namespace KripkeRed

theorem mono {d₁ d₂ : ℕ} {A : SimpleType} {t : Term} (hle : d₁ ≤ d₂) (h : KripkeRed d₂ A t) :
    KripkeRed d₁ A t := by
  cases A with
  | nat => exact ⟨h.1, h.2.1.mono hle, h.2.2⟩
  | arrow B C => exact fun k hk s hs => h k (hk.trans hle) s hs

/-- Characterization of `KripkeRed d A t` via iterated application to `A.argTypes`. -/
theorem iff_applyList {d : ℕ} {A : SimpleType} {t : Term} :
    KripkeRed d A t ↔
      ∀ k ≤ d, ∀ args : List Term,
        List.Forall₂ (KripkeRed k) A.argTypes args →
        KripkeRed k .nat (Term.applyList t args) := by
  induction A generalizing d t with
  | nat =>
    constructor
    · intro h k hk args hargs
      rw [SimpleType.argTypes_nat] at hargs
      cases hargs
      rw [Term.applyList_nil]
      exact h.mono hk
    · intro h
      have h0 := h d le_rfl [] (by rw [SimpleType.argTypes_nat]; exact .nil)
      rwa [Term.applyList_nil] at h0
  | arrow B C ihB ihC =>
    constructor
    · intro h k hk args hargs
      rw [SimpleType.argTypes_arrow] at hargs
      cases hargs with
      | cons ha hrest =>
        rw [Term.applyList_cons]
        exact (ihC.1 (h k hk _ ha)) k le_rfl _ hrest
    · intro h k hk s hs
      rw [ihC]
      intro j hj args hargs
      have hsj : KripkeRed j B s := hs.mono hj
      rw [← Term.applyList_cons]
      exact h j (hj.trans hk) (s :: args) (by rw [SimpleType.argTypes_arrow]; exact .cons hsj hargs)

/-- Reducibility candidate properties CR1 (`FinCondBranching ∧ CC`) and CR3 (`var_spine`), proved
simultaneously by induction on `A : SimpleType`. -/
theorem cr1_cr3 (A : SimpleType) :
    (∀ d t, KripkeRed d A t → FinCondBranching t ∧ CC d t) ∧
    (∀ d x args, (∀ a ∈ args, FinCondBranching a ∧ CC d a) →
      KripkeRed d A (Term.applyList (Term.var x) args)) := by
  induction A with
  | nat =>
    refine ⟨fun d t h => ⟨h.1, h.2.1⟩, fun d x args hargs => ?_⟩
    have hfin : FinCondBranching (Term.applyList (Term.var x) args) :=
      finCondBranching_applyList_iff.2 ⟨finCondBranching_var x, fun a ha => (hargs a ha).1⟩
    have hcc : CC d (Term.applyList (Term.var x) args) :=
      cc_var_applyList x (fun a ha => (hargs a ha).2)
    have hacc : Acc (fun v u => StepOrSucc u v) (Term.applyList (Term.var x) args) := by
      have h0 := hcc 0 (Nat.zero_le d) _ (DeepRed.refl 0 _)
      generalize hw : Term.applyList (Term.var x) args = w at h0 ⊢
      have hred0 : DeepRed 0 (Term.applyList (Term.var x) args) w := hw ▸ DeepRed.refl 0 _
      clear hw
      induction h0 with
      | intro u _ ih =>
        refine Acc.intro u (fun v hv => ?_)
        rcases hv with hls | ⟨t₁, h1, ht₁⟩
        · exact ih v hls (hred0.trans hls.to_deepRed)
        · exfalso
          obtain ⟨as', heq, _⟩ := DeepRed.inv0_var_applyList
            (hred0.trans (h1.mono (Nat.zero_le 1)))
          rw [ht₁] at heq
          cases as' using List.reverseRecOn with
          | nil => rw [Term.applyList_nil] at heq; exact Term.var_ne_succ heq.symm
          | append_singleton rest a =>
            rw [Term.applyList_concat] at heq; exact Term.app_ne_succ heq.symm
    exact ⟨hfin, hcc, hacc⟩
  | arrow B C ihB ihC =>
    refine ⟨fun d t h => ?_, fun d x args hargs => ?_⟩
    · have hv0 : KripkeRed d B (Term.var 0) := by
        simpa [Term.applyList_nil] using ihB.2 d 0 [] (fun _ ha => nomatch ha)
      have happ := ihC.1 d (Term.app t (Term.var 0)) (h d le_rfl (Term.var 0) hv0)
      exact ⟨(finCondBranching_app_iff.1 happ.1).1, happ.2.of_app_left⟩
    · intro k hk s hs
      have hs1 := ihB.1 k s hs
      rw [← Term.applyList_concat]
      refine ihC.2 k x (args ++ [s]) (fun a ha => ?_)
      rcases List.mem_append.1 ha with ha' | ha'
      · exact ⟨(hargs a ha').1, (hargs a ha').2.mono hk⟩
      · simp only [List.mem_singleton] at ha'
        subst ha'; exact hs1

theorem finCondBranching {d : ℕ} {A : SimpleType} {t : Term} (h : KripkeRed d A t) :
    FinCondBranching t :=
  ((cr1_cr3 A).1 d t h).1

theorem cc {d : ℕ} {A : SimpleType} {t : Term} (h : KripkeRed d A t) : CC d t :=
  ((cr1_cr3 A).1 d t h).2

/-- Base-type (`N`) Kripke-reducible terms are accessible under `StepOrSucc`. -/
theorem acc_stepOrSucc {d : ℕ} {t : Term} (h : KripkeRed d .nat t) :
    Acc (fun v u => StepOrSucc u v) t :=
  h.2.2

theorem var_spine {d : ℕ} {A : SimpleType} (x : Var) {args : List Term}
    (hargs : ∀ a ∈ args, FinCondBranching a ∧ CC d a) :
    KripkeRed d A (Term.applyList (Term.var x) args) :=
  (cr1_cr3 A).2 d x args hargs

theorem var (d : ℕ) (A : SimpleType) (x : Var) : KripkeRed d A (Term.var x) := by
  simpa [Term.applyList_nil] using
    var_spine (d := d) (A := A) x (args := []) (fun _ ha => nomatch ha)

/-- CR2: `KripkeRed d A` is closed under `DeepRed 0`. -/
theorem red_closed {d : ℕ} {A : SimpleType} {t u : Term}
    (h : KripkeRed d A t) (hred : DeepRed 0 t u) : KripkeRed d A u := by
  induction A generalizing d t u with
  | nat =>
    exact ⟨hred.finCondBranching h.1, h.2.1.red_closed hred,
      acc_stepOrSucc_of_deepRed0 h.2.2 hred⟩
  | arrow B C _ ihC =>
    intro k hk s hs
    exact ihC (h k hk s hs) (DeepRed.appL hred)

/-- Constructor closure for `0 : N`. -/
theorem zero (d : ℕ) : KripkeRed d .nat Term.zero := by
  refine ⟨finCondBranching_zero, cc_zero d, ?_⟩
  refine Acc.intro Term.zero (fun v hv => ?_)
  rcases hv with ⟨t₁, p, h1, hred, _⟩ | ⟨t₁, h1, ht₁⟩
  · rw [DeepRed.inv_zero h1] at hred
    exact (not_reducesAt_zero p v hred).elim
  · rw [DeepRed.inv_zero h1] at ht₁
    exact (Term.zero_ne_succ ht₁).elim

/-- Constructor closure for `succ(t) : N`. -/
theorem succ {d : ℕ} {t : Term} (h : KripkeRed d .nat t) : KripkeRed d .nat (Term.succ t) := by
  refine ⟨finCondBranching_succ_iff.2 h.1, cc_succ h.2.1, ?_⟩
  have hacc := h.2.2
  clear h
  induction hacc with
  | intro a hinv ih =>
    refine Acc.intro (Term.succ a) (fun v hv => ?_)
    rcases hv with ⟨t₁, p, h1, hred, hcd⟩ | ⟨t₁, h1, ht₁⟩
    · obtain ⟨a₁, rfl, ha₁⟩ := DeepRed.inv_succ h1
      obtain ⟨q, a₂, rfl, hsub, rfl⟩ := reducesAt_succ_iff.1 hred
      rw [Term.condDepth_succ] at hcd
      exact ih a₂ (Or.inl ⟨a₁, q, ha₁, hsub, hcd⟩)
    · obtain ⟨a₁, hEq, ha₁⟩ := DeepRed.inv_succ h1
      rw [hEq] at ht₁
      have heq : a₁ = v := Term.succ_injective ht₁
      subst heq
      exact acc_stepOrSucc_of_deepRed0 (Acc.intro a hinv) (ha₁.mono (Nat.zero_le 1))

/-- Inversion of `KripkeRed d .nat (Term.succ t)`. -/
theorem of_succ {d : ℕ} {t : Term} (h : KripkeRed d .nat (Term.succ t)) : KripkeRed d .nat t :=
  ⟨finCondBranching_succ_iff.1 h.1, h.2.1.of_succ,
    h.2.2.inv (Or.inr ⟨Term.succ t, DeepRed.refl 1 _, rfl⟩)⟩

/-! ### Head `β`-Expansion (`KripkeRed.headBeta`) -/

private lemma reducesAt_headBeta_cases {x : Var} {A : SimpleType} {b v w : Term}
    {as : List Term} {p : Pos}
    (h : ReducesAt (Term.applyList (Term.app (Term.abs x A b) v) as) p w) :
    (p = List.replicate as.length false ∧ w = Term.applyList (b.subst x v) as ∧
      (Term.applyList (Term.app (Term.abs x A b) v) as).condDepth p = 0) ∨
    (∃ q b', ReducesAt b q b' ∧ w = Term.applyList (Term.app (Term.abs x A b') v) as ∧
      (Term.applyList (Term.app (Term.abs x A b) v) as).condDepth p = b.condDepth q) ∨
    (∃ q v', ReducesAt v q v' ∧ w = Term.applyList (Term.app (Term.abs x A b) v') as ∧
      (Term.applyList (Term.app (Term.abs x A b) v) as).condDepth p = v.condDepth q) ∨
    (∃ as', ListReducesAt ((Term.applyList (Term.app (Term.abs x A b) v) as).condDepth p) as as' ∧
      w = Term.applyList (Term.app (Term.abs x A b) v) as') := by
  rcases reducesAt_applyList_cases h with
      ⟨k, hk, w₀, _, hroot, _⟩ | ⟨q, t', rfl, ht', rfl, hcd⟩ | ⟨as', hlist, rfl⟩
  · exfalso
    cases k with
    | zero =>
      simp only [List.take_zero, Term.applyList_nil] at hroot
      exact not_rootReduces_app_app hroot
    | succ k' =>
      cases htk : as.take (k' + 1) using List.reverseRecOn with
      | nil =>
        have hlen := congrArg List.length htk
        simp only [List.length_take, List.length_nil] at hlen
        omega
      | append_singleton init last =>
        rw [htk, Term.applyList_concat] at hroot
        exact not_rootReduces_app_app hroot
  · rcases reducesAt_app_iff.1 ht' with ⟨rfl, hroot⟩ | ⟨r, abs', rfl, habs, rfl⟩ |
        ⟨r, v', rfl, hv', rfl⟩
    · left
      generalize hEq : Term.app (Term.abs x A b) v = r at hroot
      rcases hroot with hbeta | hcond
      · cases hbeta with
        | beta y B b₁ u₁ =>
          rcases Term.app_injective hEq with ⟨habs_eq, rfl⟩
          have hcd0 : (Term.applyList (Term.app (Term.abs x A b) v) as).condDepth
              (List.replicate as.length false ++ []) = 0 := by
            rw [hcd]; simp
          have hsub_eq : b₁.subst y v = b.subst x v := by
            have hln := congrArg (fun z => z.ln.destView) habs_eq
            simp only [Term.ln_abs, LNRowTerm.destView_abs, LNView.abs.injEq] at hln
            apply Term.ext
            have hopen := congrArg (LNRowTerm.openRec 0 v.ln) hln.2
            rw [LNRowTerm.openRec_closeRec b.lc, LNRowTerm.openRec_closeRec b₁.lc] at hopen
            rw [Term.subst_eq_simulSubst, Term.subst_eq_simulSubst, Term.ln_simulSubst,
              Term.ln_simulSubst]
            have hf1 : (fun w => (Function.update Term.var y v w).ln) =
                Function.update LNRowTerm.fvar y v.ln := by
              funext w; by_cases hw : w = y <;> simp [hw]
            have hf2 : (fun w => (Function.update Term.var x v w).ln) =
                Function.update LNRowTerm.fvar x v.ln := by
              funext w; by_cases hw : w = x <;> simp [hw]
            rw [hf1, hf2, ← hopen]
          exact ⟨by simp, by rw [hsub_eq], by rw [← habs_eq]; simpa using hcd0⟩
      · cases hcond with
        | zero => exact (Term.abs_ne_cond (Term.app_injective hEq).1).elim
        | succ => exact (Term.abs_ne_cond (Term.app_injective hEq).1).elim
    · right; left
      obtain ⟨r', b', rfl, hb', rfl⟩ := reducesAt_abs_iff.1 habs
      refine ⟨r', b', hb', rfl, ?_⟩
      rw [hcd, Term.condDepth_app_false, Term.condDepth_abs]
    · right; right; left
      refine ⟨r, v', hv', rfl, ?_⟩
      rw [hcd, Term.condDepth_app_true]
  · exact Or.inr (Or.inr (Or.inr ⟨as', hlist, rfl⟩))

private lemma deepRed0_headBeta_cases {x : Var} {A : SimpleType} {body u w : Term}
    {args : List Term} (hfin : FinCondBranching body)
    (h : DeepRed 0 (Term.applyList (Term.app (Term.abs x A body) u) args) w) :
    (∃ body' u' args',
      w = Term.applyList (Term.app (Term.abs x A body') u') args' ∧
      DeepRed 0 body body' ∧ DeepRed 0 u u' ∧ List.Forall₂ (DeepRed 0) args args') ∨
    DeepRed 0 (Term.applyList (body.subst x u) args) w := by
  obtain ⟨w₁, hrt, h1⟩ := deepRed0_iff_fin0Red.1 h
  have hw₁ :
      (∃ body' u' args',
        w₁ = Term.applyList (Term.app (Term.abs x A body') u') args' ∧
        DeepRed 0 body body' ∧ DeepRed 0 u u' ∧ List.Forall₂ (DeepRed 0) args args') ∨
      DeepRed 0 (Term.applyList (body.subst x u) args) w₁ := by
    clear h1
    induction hrt with
    | refl =>
      exact Or.inl ⟨body, u, args, rfl, DeepRed.refl 0 body, DeepRed.refl 0 u,
        forall₂_refl (DeepRed.refl 0) args⟩
    | tail _ hstep ih =>
      rcases ih with ⟨b, v, as, rfl, hb, hv, has⟩ | hcontr
      · obtain ⟨r₁, p, hr₁, hred, _⟩ := hstep
        obtain ⟨t₁, as₁, rfl, ht₁, has₁⟩ := DeepRed.inv_applyList hr₁
        obtain ⟨abs₁, v₁, rfl, habs₁, hv₁⟩ := DeepRed.inv_app ht₁
        obtain ⟨b₁, rfl, hb₁⟩ := DeepRed.inv_abs habs₁
        have hb0 : DeepRed 0 body b₁ := hb.trans (hb₁.mono (Nat.zero_le 1))
        have hv0 : DeepRed 0 u v₁ := hv.trans (hv₁.mono (Nat.zero_le 1))
        have has0 : List.Forall₂ (DeepRed 0) args as₁ :=
          forall₂_deepRed_trans has (forall₂_deepRed_mono (Nat.zero_le 1) has₁)
        rcases reducesAt_headBeta_cases hred with
            ⟨_, rfl, _⟩ | ⟨q, b₂, hb₂, rfl, _⟩ | ⟨q, v₂, hv₂, rfl, _⟩ | ⟨as₂, hlist, rfl⟩
        · right
          have hsubL : DeepRed 0 (body.subst x u) (b₁.subst x u) := hb0.subst x u
          have hsubR : DeepRed 0 (b₁.subst x u) (b₁.subst x v₁) :=
            DeepRed.subst_right (hb0.finCondBranching hfin) x hv0
          exact DeepRed.applyList (hsubL.trans hsubR) has0
        · exact Or.inl ⟨b₂, v₁, as₁, rfl,
            hb0.trans (DeepRed.of_reducesAt hb₂ (Nat.zero_le _)), hv0, has0⟩
        · exact Or.inl ⟨b₁, v₂, as₁, rfl, hb0,
            hv0.trans (DeepRed.of_reducesAt hv₂ (Nat.zero_le _)), has0⟩
        · exact Or.inl ⟨b₁, v₁, as₂, rfl, hb0, hv0,
            forall₂_deepRed_trans has0
              (forall₂_deepRed_mono (Nat.zero_le _) (listReducesAt_to_forall₂ hlist))⟩
      · exact Or.inr (hcontr.trans hstep.to_deepRed)
  rcases hw₁ with ⟨b, v, as, rfl, hb, hv, has⟩ | hcontr
  · obtain ⟨t₁, as₁, rfl, ht₁, has₁⟩ := DeepRed.inv_applyList h1
    obtain ⟨abs₁, v₁, rfl, habs₁, hv₁⟩ := DeepRed.inv_app ht₁
    obtain ⟨b₁, rfl, hb₁⟩ := DeepRed.inv_abs habs₁
    exact Or.inl ⟨b₁, v₁, as₁, rfl,
      hb.trans (hb₁.mono (Nat.zero_le 1)),
      hv.trans (hv₁.mono (Nat.zero_le 1)),
      forall₂_deepRed_trans has (forall₂_deepRed_mono (Nat.zero_le 1) has₁)⟩
  · exact Or.inr (hcontr.trans (h1.mono (Nat.zero_le 1)))

/-- Head `β`-expansion for `KripkeRed d .nat` along an argument spine `args`. -/
theorem headBeta {d : ℕ} {x : Var} {A : SimpleType} {body u : Term} {args : List Term}
    (hfin_b : FinCondBranching body) (hfin_u : FinCondBranching u) (hcc_u : CC d u)
    (hres : KripkeRed d .nat (Term.applyList (body.subst x u) args)) :
    KripkeRed d .nat (Term.applyList (Term.app (Term.abs x A body) u) args) := by
  have hfin_args : ∀ a ∈ args, FinCondBranching a :=
    (finCondBranching_applyList_iff.1 hres.1).2
  have hfin_lhs : FinCondBranching (Term.applyList (Term.app (Term.abs x A body) u) args) :=
    finCondBranching_applyList_iff.2
      ⟨finCondBranching_app_iff.2 ⟨finCondBranching_abs_iff.2 hfin_b, hfin_u⟩, hfin_args⟩
  have hcc_b : CC d body := (hres.2.1.of_applyList_left).of_subst
  have hcc_args : ∀ a ∈ args, CC d a := fun a ha => hres.2.1.of_applyList_mem ha
  have hcc_lhs : CC d (Term.applyList (Term.app (Term.abs x A body) u) args) := by
    intro k hk w hred
    rcases deepRed0_headBeta_cases hfin_b hred with ⟨b, v, as, rfl, hb, hv, has⟩ | hcontr
    · clear hred
      have hacc_l : Acc (fun y z => ListLevelStep k z y) (b :: v :: as) := by
        refine acc_listLevelStep (fun c hc => ?_)
        rcases List.mem_cons.1 hc with rfl | hc'
        · exact hcc_b k hk c hb
        · rcases List.mem_cons.1 hc' with rfl | hc''
          · exact hcc_u k hk c hv
          · have hmem : ∀ {l₁ l₂ : List Term}, List.Forall₂ (DeepRed 0) l₁ l₂ →
                (∀ a ∈ l₁, CC d a) → ∀ a ∈ l₂, Acc (fun y z => LevelStep k z y) a := by
              intro l₁ l₂ hf hl₁
              induction hf with
              | nil => intro _ ha; cases ha
              | cons hab _ ih =>
                intro a ha
                rcases List.mem_cons.1 ha with rfl | ha'
                · exact hl₁ _ List.mem_cons_self k hk _ hab
                · exact ih (fun e he => hl₁ e (List.mem_cons_of_mem _ he)) a ha'
            exact hmem has hcc_args c hc''
      generalize hl : b :: v :: as = l at hacc_l
      revert b v as hb hv has hl
      induction hacc_l with
      | intro l _ ih =>
        intro b v as hb hv has hl
        subst hl
        refine Acc.intro (Term.applyList (Term.app (Term.abs x A b) v) as) (fun w' hw' => ?_)
        obtain ⟨r₁, p, hr₁, hred', hcd⟩ := hw'
        obtain ⟨t₁, as₁, rfl, ht₁, has₁⟩ := DeepRed.inv_applyList hr₁
        obtain ⟨abs₁, v₁, rfl, habs₁, hv₁⟩ := DeepRed.inv_app ht₁
        obtain ⟨b₁, rfl, hb₁⟩ := DeepRed.inv_abs habs₁
        have hb0 : DeepRed 0 body b₁ := hb.trans (hb₁.mono (Nat.zero_le _))
        have hv0 : DeepRed 0 u v₁ := hv.trans (hv₁.mono (Nat.zero_le _))
        have has0 : List.Forall₂ (DeepRed 0) args as₁ :=
          forall₂_deepRed_trans has (forall₂_deepRed_mono (Nat.zero_le _) has₁)
        rcases reducesAt_headBeta_cases hred' with
            ⟨_, rfl, _⟩ | ⟨q, b₂, hb₂, rfl, hcd_b⟩ | ⟨q, v₂, hv₂, rfl, hcd_v⟩ |
            ⟨as₂, hlist, rfl⟩
        · have hsubL : DeepRed 0 (body.subst x u) (b₁.subst x u) := hb0.subst x u
          have hsubR : DeepRed 0 (b₁.subst x u) (b₁.subst x v₁) :=
            DeepRed.subst_right (hb0.finCondBranching hfin_b) x hv0
          exact hres.2.1 k hk _ (DeepRed.applyList (hsubL.trans hsubR) has0)
        · have hls_b : LevelStep k b b₂ := ⟨b₁, q, hb₁, hb₂, hcd_b.symm.trans hcd⟩
          exact ih (b₂ :: v₁ :: as₁) (.head hls_b (.cons hv₁ has₁)) b₂ v₁ as₁
            (hb0.trans (DeepRed.of_reducesAt hb₂ (Nat.zero_le _))) hv0 has0 rfl
        · have hls_v : LevelStep k v v₂ := ⟨v₁, q, hv₁, hv₂, hcd_v.symm.trans hcd⟩
          exact ih (b₁ :: v₂ :: as₁) (.tail hb₁ (.head hls_v has₁)) b₁ v₂ as₁
            hb0 (hv0.trans (DeepRed.of_reducesAt hv₂ (Nat.zero_le _))) has0 rfl
        · rw [hcd] at hlist
          have hls_as : ListLevelStep k as as₂ := listLevelStep_of_forall₂_reducesAt has₁ hlist
          exact ih (b₁ :: v₁ :: as₂) (.tail hb₁ (.tail hv₁ hls_as)) b₁ v₁ as₂
            hb0 hv0
            (forall₂_deepRed_trans has0
              (forall₂_deepRed_mono (Nat.zero_le _) (listReducesAt_to_forall₂ hlist))) rfl
    · exact hres.2.1 k hk w hcontr
  have hacc_sos : Acc (fun v w => StepOrSucc w v)
      (Term.applyList (Term.app (Term.abs x A body) u) args) := by
    have h0 := hcc_lhs 0 (Nat.zero_le d) _ (DeepRed.refl 0 _)
    generalize hw : Term.applyList (Term.app (Term.abs x A body) u) args = w at h0 ⊢
    have hred0 : DeepRed 0 (Term.applyList (Term.app (Term.abs x A body) u) args) w :=
      hw ▸ DeepRed.refl 0 _
    clear hw
    induction h0 with
    | intro t' _ ih =>
      rcases deepRed0_headBeta_cases hfin_b hred0 with ⟨b, v, as, rfl, _, _, _⟩ | hcontr
      · refine Acc.intro _ (fun w' hw' => ?_)
        rcases hw' with hls | ⟨t₁, h1, ht₁⟩
        · exact ih w' hls (hred0.trans hls.to_deepRed)
        · exfalso
          obtain ⟨t₂, as₂, hEq, ht₂, _⟩ := DeepRed.inv_applyList h1
          rw [ht₁] at hEq
          cases as₂ using List.reverseRecOn with
          | nil =>
            rw [Term.applyList_nil] at hEq
            obtain ⟨_, _, hEq2, _, _⟩ := DeepRed.inv_app ht₂
            rw [← hEq] at hEq2
            exact Term.app_ne_succ hEq2.symm
          | append_singleton rest a =>
            rw [Term.applyList_concat] at hEq
            exact Term.app_ne_succ hEq.symm
      · exact acc_stepOrSucc_of_deepRed0 hres.2.2 hcontr
  exact ⟨hfin_lhs, hcc_lhs, hacc_sos⟩

/-! ### Head `cond`-Expansion (`KripkeRed.headCond`) -/

private lemma reducesAt_headCond_cases {u f a w : Term} {as : List Term} {p : Pos}
    (h : ReducesAt (Term.applyList (Term.app (Term.cond u f) a) as) p w) :
    (a = Term.zero ∧ w = Term.applyList u as ∧
      (Term.applyList (Term.app (Term.cond u f) a) as).condDepth p = 0) ∨
    (∃ a', a = Term.succ a' ∧ w = Term.applyList (Term.app f a') as ∧
      (Term.applyList (Term.app (Term.cond u f) a) as).condDepth p = 0) ∨
    (∃ q u', ReducesAt u q u' ∧ w = Term.applyList (Term.app (Term.cond u' f) a) as ∧
      (Term.applyList (Term.app (Term.cond u f) a) as).condDepth p = u.condDepth q) ∨
    (∃ q f', ReducesAt f q f' ∧ w = Term.applyList (Term.app (Term.cond u f') a) as ∧
      (Term.applyList (Term.app (Term.cond u f) a) as).condDepth p = f.condDepth q + 1) ∨
    (∃ q a', ReducesAt a q a' ∧ w = Term.applyList (Term.app (Term.cond u f) a') as ∧
      (Term.applyList (Term.app (Term.cond u f) a) as).condDepth p = a.condDepth q) ∨
    (∃ as', ListReducesAt ((Term.applyList (Term.app (Term.cond u f) a) as).condDepth p) as as' ∧
      w = Term.applyList (Term.app (Term.cond u f) a) as') := by
  rcases reducesAt_applyList_cases h with
      ⟨k, hk, w₀, _, hroot, _⟩ | ⟨q, t', rfl, ht', rfl, hcd⟩ | ⟨as', hlist, rfl⟩
  · exfalso
    cases k with
    | zero =>
      simp only [List.take_zero, Term.applyList_nil] at hroot
      exact not_rootReduces_app_app hroot
    | succ k' =>
      cases htk : as.take (k' + 1) using List.reverseRecOn with
      | nil =>
        have hlen := congrArg List.length htk
        simp only [List.length_take, List.length_nil] at hlen
        omega
      | append_singleton init last =>
        rw [htk, Term.applyList_concat] at hroot
        exact not_rootReduces_app_app hroot
  · rcases reducesAt_app_iff.1 ht' with ⟨rfl, hroot⟩ | ⟨r, cond', rfl, hcond, rfl⟩ |
        ⟨r, a', rfl, ha', rfl⟩
    · generalize hEq : Term.app (Term.cond u f) a = r at hroot
      rcases hroot with hbeta | hc
      · cases hbeta with
        | beta _ _ _ _ => exact (Term.abs_ne_cond (Term.app_injective hEq).1.symm).elim
      · cases hc with
        | zero u₁ f₁ =>
          rcases Term.app_injective hEq with ⟨hcond_eq, ha_eq⟩
          rcases Term.cond_injective hcond_eq with ⟨rfl, rfl⟩
          exact Or.inl ⟨ha_eq, rfl, by rw [← ha_eq, hcd]; simp⟩
        | succ u₁ f₁ a₁ =>
          rcases Term.app_injective hEq with ⟨hcond_eq, ha_eq⟩
          rcases Term.cond_injective hcond_eq with ⟨rfl, rfl⟩
          exact Or.inr (Or.inl ⟨a₁, ha_eq, rfl, by rw [← ha_eq, hcd]; simp⟩)
    · rcases reducesAt_cond_iff.1 hcond with ⟨r', u', rfl, hu', rfl⟩ | ⟨r', f', rfl, hf', rfl⟩
      · right; right; left
        exact ⟨r', u', hu', rfl, by rw [hcd, Term.condDepth_app_false, Term.condDepth_cond_false]⟩
      · right; right; right; left
        exact ⟨r', f', hf', rfl, by rw [hcd, Term.condDepth_app_false, Term.condDepth_cond_true]⟩
    · right; right; right; right; left
      exact ⟨r, a', ha', rfl, by rw [hcd, Term.condDepth_app_true]⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨as', hlist, rfl⟩))))

private lemma deepRed0_headCond_cases {u f a w : Term} {args : List Term}
    (h : DeepRed 0 (Term.applyList (Term.app (Term.cond u f) a) args) w) :
    (∃ u' f' a' args',
      w = Term.applyList (Term.app (Term.cond u' f') a') args' ∧
      DeepRed 0 u u' ∧ DeepRed 0 f f' ∧ DeepRed 0 a a' ∧ List.Forall₂ (DeepRed 0) args args') ∨
    DeepRed 0 (Term.applyList u args) w ∨
    (∃ a', DeepRed 0 a (Term.succ a') ∧ DeepRed 0 (Term.applyList (Term.app f a') args) w) := by
  obtain ⟨w₁, hrt, h1⟩ := deepRed0_iff_fin0Red.1 h
  have hw₁ :
      (∃ u' f' a' args',
        w₁ = Term.applyList (Term.app (Term.cond u' f') a') args' ∧
        DeepRed 0 u u' ∧ DeepRed 0 f f' ∧ DeepRed 0 a a' ∧ List.Forall₂ (DeepRed 0) args args') ∨
      DeepRed 0 (Term.applyList u args) w₁ ∨
      (∃ a', DeepRed 0 a (Term.succ a') ∧ DeepRed 0 (Term.applyList (Term.app f a') args) w₁) := by
    clear h1
    induction hrt with
    | refl =>
      exact Or.inl ⟨u, f, a, args, rfl, DeepRed.refl 0 u, DeepRed.refl 0 f, DeepRed.refl 0 a,
        forall₂_refl (DeepRed.refl 0) args⟩
    | tail _ hstep ih =>
      rcases ih with ⟨u₁, f₁, a₁, as₁, rfl, hu, hf, ha, has⟩ | hzero | ⟨a', ha', hsucc⟩
      · obtain ⟨r₁, p, hr₁, hred, hcd⟩ := hstep
        obtain ⟨t₁, as₂, rfl, ht₁, has₂⟩ := DeepRed.inv_applyList hr₁
        obtain ⟨cond₁, a₂, rfl, hcond₁, ha₂⟩ := DeepRed.inv_app ht₁
        obtain ⟨u₂, f₂, rfl, hu₂, hf₂⟩ := DeepRed.inv_cond hcond₁
        have hu0 : DeepRed 0 u u₂ := hu.trans (hu₂.mono (Nat.zero_le 1))
        have hf0 : DeepRed 0 f f₂ := hf.trans hf₂
        have ha0 : DeepRed 0 a a₂ := ha.trans (ha₂.mono (Nat.zero_le 1))
        have has0 : List.Forall₂ (DeepRed 0) args as₂ :=
          forall₂_deepRed_trans has (forall₂_deepRed_mono (Nat.zero_le 1) has₂)
        rcases reducesAt_headCond_cases hred with
            ⟨_, rfl, _⟩ | ⟨a', rfl, rfl, _⟩ | ⟨q, u₃, hu₃, rfl, _⟩ |
            ⟨q, f₃, _, _, hcd_f⟩ | ⟨q, a₃, ha₃, rfl, _⟩ | ⟨as₃, hlist, rfl⟩
        · exact Or.inr (Or.inl (DeepRed.applyList hu0 has0))
        · exact Or.inr (Or.inr ⟨a', ha0, DeepRed.applyList (DeepRed.appL hf0) has0⟩)
        · exact Or.inl ⟨u₃, f₂, a₂, as₂, rfl,
            hu0.trans (DeepRed.of_reducesAt hu₃ (Nat.zero_le _)), hf0, ha0, has0⟩
        · omega
        · exact Or.inl ⟨u₂, f₂, a₃, as₂, rfl, hu0, hf0,
            ha0.trans (DeepRed.of_reducesAt ha₃ (Nat.zero_le _)), has0⟩
        · exact Or.inl ⟨u₂, f₂, a₂, as₃, rfl, hu0, hf0, ha0,
            forall₂_deepRed_trans has0
              (forall₂_deepRed_mono (Nat.zero_le _) (listReducesAt_to_forall₂ hlist))⟩
      · exact Or.inr (Or.inl (hzero.trans hstep.to_deepRed))
      · exact Or.inr (Or.inr ⟨a', ha', hsucc.trans hstep.to_deepRed⟩)
  rcases hw₁ with ⟨u₁, f₁, a₁, as₁, rfl, hu, hf, ha, has⟩ | hzero | ⟨a', ha', hsucc⟩
  · obtain ⟨t₁, as₂, rfl, ht₁, has₂⟩ := DeepRed.inv_applyList h1
    obtain ⟨cond₁, a₂, rfl, hcond₁, ha₂⟩ := DeepRed.inv_app ht₁
    obtain ⟨u₂, f₂, rfl, hu₂, hf₂⟩ := DeepRed.inv_cond hcond₁
    exact Or.inl ⟨u₂, f₂, a₂, as₂, rfl,
      hu.trans (hu₂.mono (Nat.zero_le 1)),
      hf.trans hf₂,
      ha.trans (ha₂.mono (Nat.zero_le 1)),
      forall₂_deepRed_trans has (forall₂_deepRed_mono (Nat.zero_le 1) has₂)⟩
  · exact Or.inr (Or.inl (hzero.trans (h1.mono (Nat.zero_le 1))))
  · exact Or.inr (Or.inr ⟨a', ha', hsucc.trans (h1.mono (Nat.zero_le 1))⟩)

/-- Head `cond`-expansion for `KripkeRed d .nat` along an argument spine `args`. -/
theorem headCond {d : ℕ} {u f a : Term} {args : List Term}
    (hfin_f : FinCondBranching f)
    (ha_kr : KripkeRed d .nat a)
    (hcc_f : ∀ k < d, CC k f)
    (hu_kr : KripkeRed d .nat (Term.applyList u args))
    (hsucc_kr : ∀ a', DeepRed 0 a (Term.succ a') →
      KripkeRed d .nat (Term.applyList (Term.app f a') args)) :
    KripkeRed d .nat (Term.applyList (Term.app (Term.cond u f) a) args) := by
  have ⟨hfin_u, hfin_args⟩ := finCondBranching_applyList_iff.1 hu_kr.1
  have hfin_lhs : FinCondBranching (Term.applyList (Term.app (Term.cond u f) a) args) :=
    finCondBranching_applyList_iff.2
      ⟨finCondBranching_app_iff.2 ⟨finCondBranching_cond_iff.2 ⟨hfin_u, hfin_f⟩, ha_kr.1⟩,
       hfin_args⟩
  have hcc_u : CC d u := hu_kr.2.1.of_applyList_left
  have hcc_args : ∀ b ∈ args, CC d b := fun b hb => hu_kr.2.1.of_applyList_mem hb
  have hcc_lhs : CC d (Term.applyList (Term.app (Term.cond u f) a) args) := by
    intro k hk w hred
    rcases deepRed0_headCond_cases hred with
        ⟨u', f', a', as, rfl, hu', hf', ha', has⟩ | hzero | ⟨a', ha', hsucc⟩
    · clear hred
      have hacc_l : Acc (fun y z => ListLevelStep k z y) (u' :: a' :: as) := by
        refine acc_listLevelStep (fun c hc => ?_)
        rcases List.mem_cons.1 hc with rfl | hc'
        · exact hcc_u k hk c hu'
        · rcases List.mem_cons.1 hc' with rfl | hc''
          · exact ha_kr.2.1 k hk c ha'
          · have hmem : ∀ {l₁ l₂ : List Term}, List.Forall₂ (DeepRed 0) l₁ l₂ →
                (∀ b ∈ l₁, CC d b) → ∀ b ∈ l₂, Acc (fun y z => LevelStep k z y) b := by
              intro l₁ l₂ hf hl₁
              induction hf with
              | nil => intro _ hb; cases hb
              | cons hab _ ih =>
                intro b hb
                rcases List.mem_cons.1 hb with rfl | hb'
                · exact hl₁ _ List.mem_cons_self k hk _ hab
                · exact ih (fun e he => hl₁ e (List.mem_cons_of_mem _ he)) b hb'
            exact hmem has hcc_args c hc''
      cases k with
      | zero =>
        generalize hl : u' :: a' :: as = l at hacc_l
        revert u' f' a' as hu' hf' ha' has hl
        induction hacc_l with
        | intro l _ ih =>
          intro u' f' a' as hu' hf' ha' has hl
          subst hl
          refine Acc.intro (Term.applyList (Term.app (Term.cond u' f') a') as) (fun w' hw' => ?_)
          obtain ⟨r₁, p, hr₁, hred', hcd⟩ := hw'
          obtain ⟨t₁, as₁, rfl, ht₁, has₁⟩ := DeepRed.inv_applyList hr₁
          obtain ⟨cond₁, a₁, rfl, hcond₁, ha₁⟩ := DeepRed.inv_app ht₁
          obtain ⟨u₁, f₁, rfl, hu₁, hf₁⟩ := DeepRed.inv_cond hcond₁
          have hu0 : DeepRed 0 u u₁ := hu'.trans (hu₁.mono (Nat.zero_le 1))
          have hf0 : DeepRed 0 f f₁ := hf'.trans hf₁
          have ha0 : DeepRed 0 a a₁ := ha'.trans (ha₁.mono (Nat.zero_le 1))
          have has0 : List.Forall₂ (DeepRed 0) args as₁ :=
            forall₂_deepRed_trans has (forall₂_deepRed_mono (Nat.zero_le 1) has₁)
          rcases reducesAt_headCond_cases hred' with
              ⟨_, rfl, _⟩ | ⟨a'', rfl, rfl, _⟩ | ⟨q, u₂, hu₂, rfl, hcd_u⟩ |
              ⟨q, f₂, _, _, hcd_f⟩ | ⟨q, a₂, ha₂, rfl, hcd_a⟩ | ⟨as₂, hlist, rfl⟩
          · exact hu_kr.2.1 0 hk _ (DeepRed.applyList hu0 has0)
          · exact (hsucc_kr a'' ha0).2.1 0 hk _ (DeepRed.applyList (DeepRed.appL hf0) has0)
          · have hls_u : LevelStep 0 u' u₂ := ⟨u₁, q, hu₁, hu₂, hcd_u.symm.trans hcd⟩
            exact ih (u₂ :: a₁ :: as₁) (.head hls_u (.cons ha₁ has₁)) u₂ f₁ a₁ as₁
              (hu0.trans (DeepRed.of_reducesAt hu₂ (Nat.zero_le _))) hf0 ha0 has0 rfl
          · omega
          · have hls_a : LevelStep 0 a' a₂ := ⟨a₁, q, ha₁, ha₂, hcd_a.symm.trans hcd⟩
            exact ih (u₁ :: a₂ :: as₁) (.tail hu₁ (.head hls_a has₁)) u₁ f₁ a₂ as₁
              hu0 hf0 (ha0.trans (DeepRed.of_reducesAt ha₂ (Nat.zero_le _))) has0 rfl
          · rw [hcd] at hlist
            have hls_as : ListLevelStep 0 as as₂ := listLevelStep_of_forall₂_reducesAt has₁ hlist
            exact ih (u₁ :: a₁ :: as₂) (.tail hu₁ (.tail ha₁ hls_as)) u₁ f₁ a₁ as₂
              hu0 hf0 ha0
              (forall₂_deepRed_trans has0
                (forall₂_deepRed_mono (Nat.zero_le _) (listReducesAt_to_forall₂ hlist))) rfl
      | succ k' =>
        have hacc_f : Acc (fun y z => LevelStep k' z y) f' := hcc_f k' (by omega) k' le_rfl f' hf'
        have hpair := acc_list_pair_deepRed (m₁ := k' + 1) (m₂ := k')
          (P := fun l g =>
            match l with
            | u₁ :: a₁ :: as₁ =>
              Acc (fun y z => LevelStep (k' + 1) z y)
                (Term.applyList (Term.app (Term.cond u₁ g) a₁) as₁)
            | _ => True)
          hacc_l
          (fun l g ih1 ih2 => by
            cases l with
            | nil => trivial
            | cons u₁ rest =>
              cases rest with
              | nil => trivial
              | cons a₁ as₁ =>
                refine Acc.intro _ (fun w' hw' => ?_)
                obtain ⟨r₁, p, hr₁, hred', hcd⟩ := hw'
                obtain ⟨t₁, as₂, rfl, ht₁, has₂⟩ := DeepRed.inv_applyList hr₁
                obtain ⟨cond₁, a₂, rfl, hcond₁, ha₂⟩ := DeepRed.inv_app ht₁
                obtain ⟨u₂, g₂, rfl, hu₂, hg₂⟩ := DeepRed.inv_cond hcond₁
                rcases reducesAt_headCond_cases hred' with
                    ⟨_, _, hcd0⟩ | ⟨_, _, _, hcd0⟩ | ⟨q, u₃, hu₃, rfl, hcd_u⟩ |
                    ⟨q, g₃, hg₃, rfl, hcd_g⟩ | ⟨q, a₃, ha₃, rfl, hcd_a⟩ | ⟨as₃, hlist, rfl⟩
                · omega
                · omega
                · have hls_u : LevelStep (k' + 1) u₁ u₃ := ⟨u₂, q, hu₂, hu₃, hcd_u.symm.trans hcd⟩
                  exact ih1 (u₃ :: a₂ :: as₂) g₂ (.head hls_u (.cons ha₂ has₂)) hg₂
                · have hls_g : LevelStep k' g g₃ :=
                    ⟨g₂, q, hg₂, hg₃, by omega⟩
                  exact ih2 (u₂ :: a₂ :: as₂) g₃ (.cons hu₂ (.cons ha₂ has₂)) hls_g
                · have hls_a : LevelStep (k' + 1) a₁ a₃ := ⟨a₂, q, ha₂, ha₃, hcd_a.symm.trans hcd⟩
                  exact ih1 (u₂ :: a₃ :: as₂) g₂ (.tail hu₂ (.head hls_a has₂)) hg₂
                · rw [hcd] at hlist
                  have hls_as : ListLevelStep (k' + 1) as₁ as₃ :=
                    listLevelStep_of_forall₂_reducesAt has₂ hlist
                  exact ih1 (u₂ :: a₂ :: as₃) g₂ (.tail hu₂ (.tail ha₂ hls_as)) hg₂)
          hacc_f (u' :: a' :: as) f' (forall₂_refl (DeepRed.refl _) _) (DeepRed.refl _ f')
        exact hpair
    · exact hu_kr.2.1 k hk w hzero
    · exact (hsucc_kr a' ha').2.1 k hk w hsucc
  have hacc_sos : Acc (fun v w => StepOrSucc w v)
      (Term.applyList (Term.app (Term.cond u f) a) args) := by
    have h0 := hcc_lhs 0 (Nat.zero_le d) _ (DeepRed.refl 0 _)
    generalize hw : Term.applyList (Term.app (Term.cond u f) a) args = w at h0 ⊢
    have hred0 : DeepRed 0 (Term.applyList (Term.app (Term.cond u f) a) args) w :=
      hw ▸ DeepRed.refl 0 _
    clear hw
    induction h0 with
    | intro t' _ ih =>
      rcases deepRed0_headCond_cases hred0 with
          ⟨u', f', a', as, rfl, _, _, _, _⟩ | hzero | ⟨a', ha', hsucc⟩
      · refine Acc.intro _ (fun w' hw' => ?_)
        rcases hw' with hls | ⟨t₁, h1, ht₁⟩
        · exact ih w' hls (hred0.trans hls.to_deepRed)
        · exfalso
          obtain ⟨t₂, as₂, hEq, ht₂, _⟩ := DeepRed.inv_applyList h1
          rw [ht₁] at hEq
          cases as₂ using List.reverseRecOn with
          | nil =>
            rw [Term.applyList_nil] at hEq
            obtain ⟨_, _, hEq2, _, _⟩ := DeepRed.inv_app ht₂
            rw [← hEq] at hEq2
            exact Term.app_ne_succ hEq2.symm
          | append_singleton rest a₁ =>
            rw [Term.applyList_concat] at hEq
            exact Term.app_ne_succ hEq.symm
      · exact acc_stepOrSucc_of_deepRed0 hu_kr.2.2 hzero
      · exact acc_stepOrSucc_of_deepRed0 (hsucc_kr a' ha').2.2 hsucc
  exact ⟨hfin_lhs, hcc_lhs, hacc_sos⟩

end KripkeRed

end

end Papers.arxiv_2606_23573
