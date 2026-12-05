module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.NbeCompute

/-!
# Soundness and Completeness of Fuel-Bounded NbE (`sec_sem.tex`, `sec_sound.tex`)

This module proves soundness and completeness of the computable fuel-bounded evaluator, readback,
initial environment, and NbE functions defined in `NbeCompute.lean` against the relational
semantics of `DomainAndEval.lean`, and defines `computeNbe`, under standard Lean axioms.

## Main declarations

* `evalFuel_sound`, `evalAppFuel_sound`, `evalRecFuel_sound`, `readNfFuel_sound`,
  `readTyFuel_sound`, `readNeFuel_sound`, `initEnvFuel_sound`, `nbeFuel_sound`: soundness with
  respect to the relational semantics.
* `Eval.exists_fuel`, `EvalApp.exists_fuel`, `EvalRec.exists_fuel`, `ReadNf.exists_fuel`,
  `ReadTy.exists_fuel`, `ReadNe.exists_fuel`, `InitEnv.exists_fuel`, `Nbe.exists_nbeFuel`:
  completeness with respect to the relational semantics.
* `nbe_iff_exists_nbeFuel`: equivalence between relational `Nbe` and fuel termination.
* `computeNbe`: computable normal-form extraction from termination of `Nbe`.

## Source correspondence

* Evaluation, application, and recursion rules: `\label{fig:eval}`,
  `\label{fig:rec}`.
* Readback rules: `\label{fig:readback}`.
* Initial environment and NbE: `\label{def:init-env}`, supporting computable
  decision procedures for `\label{cor:decidability}` (`computeNbe`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Soundness with Respect to Relational Semantics -/

private theorem evalFuel_sound_all :
    ∀ k,
      (∀ {t : Exp} {ρ : Env} {a : D}, evalFuel k t ρ = some a → Eval t ρ a) ∧
      (∀ {f a b : D}, evalAppFuel k f a = some b → EvalApp f a b) ∧
      (∀ {a : D} {T z s : Exp} {ρ : Env} {b : D},
        evalRecFuel k a T z s ρ = some b → EvalRec a T z s ρ b) := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩
  | succ k ih =>
    obtain ⟨ihE, ihA, ihR⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro t ρ a h
      cases t with
      | var x => simp only [evalFuel_succ_var, Option.some.injEq] at h; subst h; exact Eval.var x ρ
      | ty i => simp only [evalFuel_succ_ty, Option.some.injEq] at h; subst h; exact Eval.u i ρ
      | nat => simp only [evalFuel_succ_nat, Option.some.injEq] at h; subst h; exact Eval.n ρ
      | pi S T =>
        simp only [evalFuel_succ_pi, Option.bind_eq_some_iff, Option.some.injEq] at h
        rcases h with ⟨aS, haS, rfl⟩
        exact Eval.pi T (ihE haS)
      | ze => simp only [evalFuel_succ_ze, Option.some.injEq] at h; subst h; exact Eval.ze ρ
      | su s =>
        simp only [evalFuel_succ_su, Option.bind_eq_some_iff, Option.some.injEq] at h
        rcases h with ⟨as, has, rfl⟩
        exact Eval.su (ihE has)
      | lam s => simp only [evalFuel_succ_lam, Option.some.injEq] at h; subst h; exact Eval.lam s ρ
      | app r s =>
        simp only [evalFuel_succ_app, Option.bind_eq_some_iff] at h
        rcases h with ⟨f, hf, a', ha', hab⟩
        exact Eval.app (ihE hf) (ihE ha') (ihA hab)
      | elimN T z s u =>
        simp only [evalFuel_succ_elimN, Option.bind_eq_some_iff] at h
        rcases h with ⟨au, hau, hrec⟩
        exact Eval.recN (ihE hau) (ihR hrec)
    · intro f a b h
      rcases evalAppFuel_succ_eq_some_iff.mp h with
        ⟨t, ρ, rfl, ht⟩ | ⟨A, T, ρ, e, B, rfl, hB, rfl⟩
      · exact EvalApp.lam (ihE ht)
      · exact EvalApp.ne (ihE hB)
    · intro a T z s ρ b h
      rcases evalRecFuel_succ_eq_some_iff.mp h with
        ⟨rfl, hz⟩ | ⟨a', b₀, rfl, hb₀, hs⟩ | ⟨e, az, A, rfl, haz, hA, rfl⟩
      · exact EvalRec.ze T s (ihE hz)
      · exact EvalRec.su (ihR hb₀) (ihE hs)
      · exact EvalRec.ne s (ihE haz) (ihE hA)

/-- Soundness of `evalFuel` with respect to `Eval`. -/
theorem evalFuel_sound {k : ℕ} {t : Exp} {ρ : Env} {a : D}
    (h : evalFuel k t ρ = some a) : Eval t ρ a :=
  (evalFuel_sound_all k).1 h

/-- Soundness of `evalAppFuel` with respect to `EvalApp`. -/
theorem evalAppFuel_sound {k : ℕ} {f a b : D}
    (h : evalAppFuel k f a = some b) : EvalApp f a b :=
  (evalFuel_sound_all k).2.1 h

/-- Soundness of `evalRecFuel` with respect to `EvalRec`. -/
theorem evalRecFuel_sound {k : ℕ} {a : D} {T z s : Exp} {ρ : Env} {b : D}
    (h : evalRecFuel k a T z s ρ = some b) : EvalRec a T z s ρ b :=
  (evalFuel_sound_all k).2.2 h

private theorem readFuel_sound_all :
    ∀ k,
      (∀ {n : ℕ} {d : Df} {w : Exp}, readNfFuel k n d = some w → ReadNf n d w) ∧
      (∀ {n : ℕ} {A : D} {W : Exp}, readTyFuel k n A = some W → ReadTy n A W) ∧
      (∀ {n : ℕ} {e : Dn} {u : Exp}, readNeFuel k n e = some u → ReadNe n e u) := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩
  | succ k ih =>
    obtain ⟨ihNf, ihTy, ihNe⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro n d w h
      rcases readNfFuel_succ_eq_some_iff.mp h with
        ⟨i, A, rfl, hA⟩ | ⟨rfl, rfl⟩ | ⟨a, w₀, rfl, hw₀, rfl⟩ |
        ⟨B, e, rfl, he⟩ | ⟨A, S, ρ, f, b, B, w₀, rfl, hb, hB, hw₀, rfl⟩ |
        ⟨A, e', B, e, rfl, he⟩
      · exact ReadNf.ty i (ihTy hA)
      · exact ReadNf.nZe n
      · exact ReadNf.nSu (ihNf hw₀)
      · exact ReadNf.nNe B (ihNe he)
      · exact ReadNf.pi (evalAppFuel_sound hb) (evalFuel_sound hB) (ihNf hw₀)
      · exact ReadNf.ne A e' B (ihNe he)
    · intro n A W h
      rcases readTyFuel_succ_eq_some_iff.mp h with
        ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨a, T, ρ, WS, B, WT, rfl, hWS, hB, hWT, rfl⟩ |
        ⟨A', e, rfl, he⟩
      · exact ReadTy.n n
      · exact ReadTy.u n i
      · exact ReadTy.pi (ihTy hWS) (evalFuel_sound hB) (ihTy hWT)
      · exact ReadTy.ne A' (ihNe he)
    · intro n e u h
      cases e with
      | var m =>
        simp only [readNeFuel_succ_var, Option.some.injEq] at h
        subst h
        exact ReadNe.var n m
      | app e' d =>
        simp only [readNeFuel_succ_app, Option.bind_eq_some_iff, Option.some.injEq] at h
        rcases h with ⟨u₀, hu₀, w₀, hw₀, rfl⟩
        exact ReadNe.app (ihNe hu₀) (ihNf hw₀)
      | recN T az s ρ e' =>
        simp only [readNeFuel_succ_recN, Option.bind_eq_some_iff, Option.some.injEq] at h
        rcases h with
          ⟨Ax, hAx, WT, hWT, Az, hAz, wz, hwz, bs, hbs, As, hAs, ws, hws, u₀, hu₀, rfl⟩
        exact ReadNe.recN (evalFuel_sound hAx) (ihTy hWT) (evalFuel_sound hAz) (ihNf hwz)
          (evalFuel_sound hbs) (evalFuel_sound hAs) (ihNf hws) (ihNe hu₀)

/-- Soundness of `readNfFuel` with respect to `ReadNf`. -/
theorem readNfFuel_sound {k n : ℕ} {d : Df} {w : Exp}
    (h : readNfFuel k n d = some w) : ReadNf n d w :=
  (readFuel_sound_all k).1 h

/-- Soundness of `readTyFuel` with respect to `ReadTy`. -/
theorem readTyFuel_sound {k n : ℕ} {A : D} {W : Exp}
    (h : readTyFuel k n A = some W) : ReadTy n A W :=
  (readFuel_sound_all k).2.1 h

/-- Soundness of `readNeFuel` with respect to `ReadNe`. -/
theorem readNeFuel_sound {k n : ℕ} {e : Dn} {u : Exp}
    (h : readNeFuel k n e = some u) : ReadNe n e u :=
  (readFuel_sound_all k).2.2 h

/-- Soundness of `initEnvFuel` with respect to `InitEnv`. -/
theorem initEnvFuel_sound {k : ℕ} {Γ : Ctx} {ρ : Env}
    (h : initEnvFuel k Γ = some ρ) : InitEnv Γ ρ := by
  induction Γ generalizing ρ with
  | nil => simp only [initEnvFuel_nil, Option.some.injEq] at h; subst h; exact InitEnv.nil
  | cons T Γ ih =>
    simp only [initEnvFuel_cons, Option.bind_eq_some_iff, Option.some.injEq] at h
    rcases h with ⟨ρ₀, hρ₀, A, hA, rfl⟩
    exact InitEnv.cons (ih hρ₀) (evalFuel_sound hA)

/-- Soundness of `nbeFuel` with respect to `Nbe`. -/
theorem nbeFuel_sound {k : ℕ} {Γ : Ctx} {t T w : Exp}
    (h : nbeFuel k Γ t T = some w) : Nbe Γ t T w := by
  simp only [nbeFuel_def, Option.bind_eq_some_iff] at h
  rcases h with ⟨ρ, hρ, A, hA, a, ha, hw⟩
  exact nbe_iff.mpr ⟨ρ, A, a, initEnvFuel_sound hρ, evalFuel_sound hA, evalFuel_sound ha,
    readNfFuel_sound hw⟩

/-! ## Completeness with Respect to Relational Semantics -/

private theorem eval_complete_mutual :
    (∀ {t : Exp} {ρ : Env} {a : D}, Eval t ρ a → ∃ k, evalFuel k t ρ = some a) ∧
    (∀ {f a b : D}, EvalApp f a b → ∃ k, evalAppFuel k f a = some b) ∧
    (∀ {a : D} {T z s : Exp} {ρ : Env} {b : D},
      EvalRec a T z s ρ b → ∃ k, evalRecFuel k a T z s ρ = some b) := by
  let ME := fun (t : Exp) (ρ : Env) (a : D) (_ : Eval t ρ a) => ∃ k, evalFuel k t ρ = some a
  let MA := fun (f a b : D) (_ : EvalApp f a b) => ∃ k, evalAppFuel k f a = some b
  let MR := fun (a : D) (T z s : Exp) (ρ : Env) (b : D) (_ : EvalRec a T z s ρ b) =>
    ∃ k, evalRecFuel k a T z s ρ = some b
  have sVar : ∀ x ρ, ME (.var x) ρ (ρ x) (.var x ρ) := fun _ _ => ⟨1, rfl⟩
  have sU : ∀ i ρ, ME (.ty i) ρ (.u i) (.u i ρ) := fun _ _ => ⟨1, rfl⟩
  have sN : ∀ ρ, ME .nat ρ .n (.n ρ) := fun _ => ⟨1, rfl⟩
  have sPi : ∀ {S} T {ρ a} (hS : Eval S ρ a),
      ME S ρ a hS → ME (.pi S T) ρ (.pi a T ρ) (.pi T hS) :=
    by intro S T ρ a _ ⟨k, hk⟩; exact ⟨k + 1, by simp [hk]⟩
  have sZe : ∀ ρ, ME .ze ρ .ze (.ze ρ) := fun _ => ⟨1, rfl⟩
  have sSu : ∀ {t ρ a} (ht : Eval t ρ a), ME t ρ a ht → ME (.su t) ρ (.su a) (.su ht) :=
    by intro t ρ a _ ⟨k, hk⟩; exact ⟨k + 1, by simp [hk]⟩
  have sLam : ∀ t ρ, ME (.lam t) ρ (.lam t ρ) (.lam t ρ) := fun _ _ => ⟨1, rfl⟩
  have sApp : ∀ {r s ρ f a b} (hr : Eval r ρ f) (hs : Eval s ρ a) (ha : EvalApp f a b),
      ME r ρ f hr → ME s ρ a hs → MA f a b ha → ME (.app r s) ρ b (.app hr hs ha) := by
    intro r s ρ f a b _ _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ⟨k₃, hk₃⟩
    let k := max (max k₁ k₂) k₃
    exact ⟨k + 1, by simp [evalFuel_mono hk₁ (show k₁ ≤ k by omega),
      evalFuel_mono hk₂ (show k₂ ≤ k by omega), evalAppFuel_mono hk₃ (show k₃ ≤ k by omega)]⟩
  have sRecN : ∀ {T z s t ρ a b} (ht : Eval t ρ a) (hr : EvalRec a T z s ρ b),
      ME t ρ a ht → MR a T z s ρ b hr → ME (.elimN T z s t) ρ b (.recN ht hr) := by
    intro T z s t ρ a b _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    let k := max k₁ k₂
    exact ⟨k + 1, by simp [evalFuel_mono hk₁ (show k₁ ≤ k by omega),
      evalRecFuel_mono hk₂ (show k₂ ≤ k by omega)]⟩
  have sAppLam : ∀ {t ρ a b} (ht : Eval t (envExt ρ a) b),
      ME t (envExt ρ a) b ht → MA (.lam t ρ) a b (.lam ht) :=
    by intro t ρ a b _ ⟨k, hk⟩; exact ⟨k + 1, by simp [hk]⟩
  have sAppNe : ∀ {A T ρ e a B} (hT : Eval T (envExt ρ a) B),
      ME T (envExt ρ a) B hT →
      MA (.up (.pi A T ρ) e) a (.up B (.app e (.down A a))) (.ne hT) :=
    by intro A T ρ e a B _ ⟨k, hk⟩; exact ⟨k + 1, by simp [hk]⟩
  have sRecZe : ∀ T {z} s {ρ b} (hz : Eval z ρ b),
      ME z ρ b hz → MR .ze T z s ρ b (.ze T s hz) :=
    by intro T z s ρ b _ ⟨k, hk⟩; exact ⟨k + 1, by simp [hk]⟩
  have sRecSu : ∀ {a T z s ρ b b'} (hr : EvalRec a T z s ρ b)
      (hs : Eval s (envExt (envExt ρ a) b) b'),
      MR a T z s ρ b hr → ME s (envExt (envExt ρ a) b) b' hs →
      MR (.su a) T z s ρ b' (.su hr hs) := by
    intro a T z s ρ b b' _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    let k := max k₁ k₂
    exact ⟨k + 1, by simp [evalRecFuel_mono hk₁ (show k₁ ≤ k by omega),
      evalFuel_mono hk₂ (show k₂ ≤ k by omega)]⟩
  have sRecNe : ∀ {e T z} s {ρ az A} (hz : Eval z ρ az) (hT : Eval T (envExt ρ (.up .n e)) A),
      ME z ρ az hz → ME T (envExt ρ (.up .n e)) A hT →
      MR (.up .n e) T z s ρ (.up A (.recN T az s ρ e)) (.ne s hz hT) := by
    intro e T z s ρ az A _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    let k := max k₁ k₂
    exact ⟨k + 1, by simp [evalFuel_mono hk₁ (show k₁ ≤ k by omega),
      evalFuel_mono hk₂ (show k₂ ≤ k by omega)]⟩
  exact ⟨fun h => @Eval.rec ME MA MR sVar sU sN sPi sZe sSu sLam sApp sRecN
      sAppLam sAppNe sRecZe sRecSu sRecNe _ _ _ h,
    fun h => @EvalApp.rec ME MA MR sVar sU sN sPi sZe sSu sLam sApp sRecN
      sAppLam sAppNe sRecZe sRecSu sRecNe _ _ _ h,
    fun h => @EvalRec.rec ME MA MR sVar sU sN sPi sZe sSu sLam sApp sRecN
      sAppLam sAppNe sRecZe sRecSu sRecNe _ _ _ _ _ _ h⟩

/-- Completeness of `evalFuel` with respect to `Eval`. -/
theorem Eval.exists_fuel {t : Exp} {ρ : Env} {a : D}
    (h : Eval t ρ a) : ∃ k, evalFuel k t ρ = some a :=
  eval_complete_mutual.1 h

/-- Completeness of `evalAppFuel` with respect to `EvalApp`. -/
theorem EvalApp.exists_fuel {f a b : D}
    (h : EvalApp f a b) : ∃ k, evalAppFuel k f a = some b :=
  eval_complete_mutual.2.1 h

/-- Completeness of `evalRecFuel` with respect to `EvalRec`. -/
theorem EvalRec.exists_fuel {a : D} {T z s : Exp} {ρ : Env} {b : D}
    (h : EvalRec a T z s ρ b) : ∃ k, evalRecFuel k a T z s ρ = some b :=
  eval_complete_mutual.2.2 h

private theorem read_complete_mutual :
    (∀ {n : ℕ} {d : Df} {w : Exp}, ReadNf n d w → ∃ k, readNfFuel k n d = some w) ∧
    (∀ {n : ℕ} {A : D} {W : Exp}, ReadTy n A W → ∃ k, readTyFuel k n A = some W) ∧
    (∀ {n : ℕ} {e : Dn} {u : Exp}, ReadNe n e u → ∃ k, readNeFuel k n e = some u) := by
  let MF := fun (n : ℕ) (d : Df) (w : Exp) (_ : ReadNf n d w) => ∃ k, readNfFuel k n d = some w
  let MT := fun (n : ℕ) (A : D) (W : Exp) (_ : ReadTy n A W) => ∃ k, readTyFuel k n A = some W
  let MN := fun (n : ℕ) (e : Dn) (u : Exp) (_ : ReadNe n e u) => ∃ k, readNeFuel k n e = some u
  have sTy : ∀ {n} i {A W} (hA : ReadTy n A W),
      MT n A W hA → MF n (.down (.u i) A) W (.ty i hA) :=
    by intro n i A W _ ⟨k, hk⟩; exact ⟨k + 1, by simp [hk]⟩
  have sNZe : ∀ n, MF n (.down .n .ze) .ze (.nZe n) := fun _ => ⟨1, rfl⟩
  have sNSu : ∀ {n a w} (ha : ReadNf n (.down .n a) w),
      MF n (.down .n a) w ha → MF n (.down .n (.su a)) (.su w) (.nSu ha) :=
    by intro n a w _ ⟨k, hk⟩; exact ⟨k + 1, by simp [hk]⟩
  have sNNe : ∀ {n} B {e u} (he : ReadNe n e u),
      MN n e u he → MF n (.down .n (.up B e)) u (.nNe B he) :=
    by intro n B e u _ ⟨k, hk⟩; exact ⟨k + 1, by simp [hk]⟩
  have sPi : ∀ {n A T ρ f b B w} (happ : EvalApp f (.up A (.var n)) b)
      (hT : Eval T (envExt ρ (.up A (.var n))) B) (hw : ReadNf (n + 1) (.down B b) w),
      MF (n + 1) (.down B b) w hw → MF n (.down (.pi A T ρ) f) (.lam w) (.pi happ hT hw) := by
    intro n A T ρ f b B w happ hT _ ⟨k₃, hk₃⟩
    obtain ⟨k₁, hk₁⟩ := happ.exists_fuel
    obtain ⟨k₂, hk₂⟩ := hT.exists_fuel
    let k := max (max k₁ k₂) k₃
    exact ⟨k + 1, by simp [evalAppFuel_mono hk₁ (show k₁ ≤ k by omega),
      evalFuel_mono hk₂ (show k₂ ≤ k by omega), readNfFuel_mono hk₃ (show k₃ ≤ k by omega)]⟩
  have sNe : ∀ {n} A e' B {e u} (he : ReadNe n e u),
      MN n e u he → MF n (.down (.up A e') (.up B e)) u (.ne A e' B he) :=
    by intro n A e' B e u _ ⟨k, hk⟩; exact ⟨k + 1, by simp [hk]⟩
  have sRtyN : ∀ n, MT n .n .nat (.n n) := fun _ => ⟨1, rfl⟩
  have sRtyU : ∀ n i, MT n (.u i) (.ty i) (.u n i) := fun _ _ => ⟨1, rfl⟩
  have sRtyPi : ∀ {n a T ρ WS WT B} (ha : ReadTy n a WS)
      (hT : Eval T (envExt ρ (.up a (.var n))) B) (hB : ReadTy (n + 1) B WT),
      MT n a WS ha → MT (n + 1) B WT hB → MT n (.pi a T ρ) (.pi WS WT) (.pi ha hT hB) := by
    intro n a T ρ WS WT B _ hT _ ⟨k₁, hk₁⟩ ⟨k₃, hk₃⟩
    obtain ⟨k₂, hk₂⟩ := hT.exists_fuel
    let k := max (max k₁ k₂) k₃
    exact ⟨k + 1, by simp [readTyFuel_mono hk₁ (show k₁ ≤ k by omega),
      evalFuel_mono hk₂ (show k₂ ≤ k by omega), readTyFuel_mono hk₃ (show k₃ ≤ k by omega)]⟩
  have sRtyNe : ∀ {n} A {e u} (he : ReadNe n e u),
      MN n e u he → MT n (.up A e) u (.ne A he) :=
    by intro n A e u _ ⟨k, hk⟩; exact ⟨k + 1, by simp [hk]⟩
  have sRneVar : ∀ n m, MN n (.var m) (.var (n - m - 1)) (.var n m) := fun _ _ => ⟨1, rfl⟩
  have sRneApp : ∀ {n e d u w} (he : ReadNe n e u) (hd : ReadNf n d w),
      MN n e u he → MF n d w hd → MN n (.app e d) (.app u w) (.app he hd) := by
    intro n e d u w _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    let k := max k₁ k₂
    exact ⟨k + 1, by simp [readNeFuel_mono hk₁ (show k₁ ≤ k by omega),
      readNfFuel_mono hk₂ (show k₂ ≤ k by omega)]⟩
  have sRneRecN : ∀ {n T az s ρ e Ax Az bs As WT wz ws u}
      (hAx : Eval T (envExt ρ (.up .n (.var n))) Ax) (hWT : ReadTy (n + 1) Ax WT)
      (hAz : Eval T (envExt ρ .ze) Az) (hwz : ReadNf n (.down Az az) wz)
      (hbs : Eval s (envExt (envExt ρ (.up .n (.var n))) (.up Ax (.var (n + 1)))) bs)
      (hAs : Eval T (envExt ρ (.su (.up .n (.var n)))) As)
      (hws : ReadNf (n + 2) (.down As bs) ws) (he : ReadNe n e u),
      MT (n + 1) Ax WT hWT → MF n (.down Az az) wz hwz →
      MF (n + 2) (.down As bs) ws hws → MN n e u he →
      MN n (.recN T az s ρ e) (.elimN WT wz ws u) (.recN hAx hWT hAz hwz hbs hAs hws he) := by
    intro n T az s ρ e Ax Az bs As WT wz ws u
      hAx _ hAz _ hbs hAs _ _ ⟨k₂, hk₂⟩ ⟨k₄, hk₄⟩ ⟨k₇, hk₇⟩ ⟨k₈, hk₈⟩
    obtain ⟨k₁, hk₁⟩ := hAx.exists_fuel
    obtain ⟨k₃, hk₃⟩ := hAz.exists_fuel
    obtain ⟨k₅, hk₅⟩ := hbs.exists_fuel
    obtain ⟨k₆, hk₆⟩ := hAs.exists_fuel
    let k := max (max (max k₁ k₂) (max k₃ k₄)) (max (max k₅ k₆) (max k₇ k₈))
    exact ⟨k + 1, by simp [evalFuel_mono hk₁ (show k₁ ≤ k by omega),
      readTyFuel_mono hk₂ (show k₂ ≤ k by omega), evalFuel_mono hk₃ (show k₃ ≤ k by omega),
      readNfFuel_mono hk₄ (show k₄ ≤ k by omega), evalFuel_mono hk₅ (show k₅ ≤ k by omega),
      evalFuel_mono hk₆ (show k₆ ≤ k by omega), readNfFuel_mono hk₇ (show k₇ ≤ k by omega),
      readNeFuel_mono hk₈ (show k₈ ≤ k by omega)]⟩
  exact ⟨fun h => @ReadNf.rec MF MT MN sTy sNZe sNSu sNNe sPi sNe
      sRtyN sRtyU sRtyPi sRtyNe sRneVar sRneApp sRneRecN _ _ _ h,
    fun h => @ReadTy.rec MF MT MN sTy sNZe sNSu sNNe sPi sNe
      sRtyN sRtyU sRtyPi sRtyNe sRneVar sRneApp sRneRecN _ _ _ h,
    fun h => @ReadNe.rec MF MT MN sTy sNZe sNSu sNNe sPi sNe
      sRtyN sRtyU sRtyPi sRtyNe sRneVar sRneApp sRneRecN _ _ _ h⟩

/-- Completeness of `readNfFuel` with respect to `ReadNf`. -/
theorem ReadNf.exists_fuel {n : ℕ} {d : Df} {w : Exp}
    (h : ReadNf n d w) : ∃ k, readNfFuel k n d = some w :=
  read_complete_mutual.1 h

/-- Completeness of `readTyFuel` with respect to `ReadTy`. -/
theorem ReadTy.exists_fuel {n : ℕ} {A : D} {W : Exp}
    (h : ReadTy n A W) : ∃ k, readTyFuel k n A = some W :=
  read_complete_mutual.2.1 h

/-- Completeness of `readNeFuel` with respect to `ReadNe`. -/
theorem ReadNe.exists_fuel {n : ℕ} {e : Dn} {u : Exp}
    (h : ReadNe n e u) : ∃ k, readNeFuel k n e = some u :=
  read_complete_mutual.2.2 h

/-- Completeness of `initEnvFuel` with respect to `InitEnv`. -/
theorem InitEnv.exists_fuel {Γ : Ctx} {ρ : Env}
    (h : InitEnv Γ ρ) : ∃ k, initEnvFuel k Γ = some ρ := by
  induction h with
  | nil => exact ⟨0, rfl⟩
  | cons _ hT ih =>
    obtain ⟨k₁, hk₁⟩ := ih
    obtain ⟨k₂, hk₂⟩ := hT.exists_fuel
    let k := max k₁ k₂
    have h₁ := initEnvFuel_mono hk₁ (show k₁ ≤ k by omega)
    have h₂ := evalFuel_mono hk₂ (show k₂ ≤ k by omega)
    exact ⟨k, by simp [h₁, h₂]⟩

/-- Completeness of `nbeFuel` with respect to `Nbe`. -/
theorem Nbe.exists_nbeFuel {Γ : Ctx} {t T w : Exp}
    (h : Nbe Γ t T w) : ∃ k, nbeFuel k Γ t T = some w := by
  rcases nbe_iff.mp h with ⟨ρ, A, a, hinit, hT, ht, hr⟩
  obtain ⟨k₁, hk₁⟩ := hinit.exists_fuel
  obtain ⟨k₂, hk₂⟩ := hT.exists_fuel
  obtain ⟨k₃, hk₃⟩ := ht.exists_fuel
  obtain ⟨k₄, hk₄⟩ := hr.exists_fuel
  let k := max (max k₁ k₂) (max k₃ k₄)
  have h₁ := initEnvFuel_mono hk₁ (show k₁ ≤ k by omega)
  have h₂ := evalFuel_mono hk₂ (show k₂ ≤ k by omega)
  have h₃ := evalFuel_mono hk₃ (show k₃ ≤ k by omega)
  have h₄ := readNfFuel_mono hk₄ (show k₄ ≤ k by omega)
  exact ⟨k, by simp [nbeFuel_def, h₁, h₂, h₃, h₄]⟩

/-- Equivalence between relational `Nbe` and existence of a fuel bound for `nbeFuel`. -/
theorem nbe_iff_exists_nbeFuel {Γ : Ctx} {t T w : Exp} :
    Nbe Γ t T w ↔ ∃ k, nbeFuel k Γ t T = some w :=
  ⟨Nbe.exists_nbeFuel, fun ⟨_, hk⟩ => nbeFuel_sound hk⟩

/-- Computably extracts the normal form `w` satisfying `Nbe Γ t T w` given an existence witness
`∃ w, Nbe Γ t T w` by searching upwards for the least sufficient fuel bound. -/
def computeNbe (Γ : Ctx) (t T : Exp) (h : ∃ w, Nbe Γ t T w) : { w : Exp // Nbe Γ t T w } :=
  have hfuel : ∃ k, (nbeFuel k Γ t T).isSome = true := by
    rcases h with ⟨w, hw⟩
    obtain ⟨k, hk⟩ := hw.exists_nbeFuel
    exact ⟨k, by simp [hk]⟩
  let k := Nat.find hfuel
  have hk : (nbeFuel k Γ t T).isSome = true := Nat.find_spec hfuel
  match hopt : nbeFuel k Γ t T with
  | some w => ⟨w, nbeFuel_sound hopt⟩
  | none => by simp [hopt] at hk

end Papers.arxiv_2610_21131
