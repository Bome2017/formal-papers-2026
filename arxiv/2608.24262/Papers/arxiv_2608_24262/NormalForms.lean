module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olle Torstensson, "Weighted Alternating
   Tree Automata", arXiv:2608.24262, https://arxiv.org/abs/2608.24262, DOI:
   https://doi.org/10.4204/EPTCS.451.20. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24262.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Basic

/-!
# Normal Forms, Example 3.2, and Two-Mode WATA Equivalence

This module formalizes Section 3 of Olle Torstensson, *Weighted Alternating Tree Automata*
(`arXiv:2608.24262`):

## Main definitions

- `monadicAlphabet`, `monadicTree`: the string alphabet `Σ_m = {γ^(1), α^(0)}` and trees
  `γ^n α` (Example 3.2 / `ex:simple`).
- `exSimpleWATA`: the 1-state WATA over `Σ_m` and `ℕ` recognizing `γ^n α ↦ 2^(2^n)`.

## Main results

- `exSimpleWATA_lang`, `exSimple_not_rec`: Example 3.2 (`ex:simple`), showing `γ^n α ↦ 2^(2^n)`
  is recognized by a `pol-wta` (hence WATA) but not by any WTA over `ℕ`.
- `exists_initialNormalized_wata`: Lemma 3.4 (`lem:normalized`), initial-polynomial
  normalization.
- `exists_degreeAtMostOne_wata`, `exists_normalized_wata`: Lemma 3.5 (`lem:degree1`) and
  full normalization preserving initial-polynomial normalization.
- `twoModeWata_to_wata`, `wata_to_twoModeWata`, `exists_twoModeWata_iff_isRecAlt`:
  Theorem 3.7 (`thm:diff-sem-same-class`), equivalence of WATA and two-mode WATA.
  Note: in the WATA-to-two-mode direction, product states carry child-indexed monomials
  `p_(m_i, σ_i)` for each child `i ∈ [k]` so variables from distinct children remain separate
  when `rk(σ) ≥ 2`.
-/

public section

namespace Papers.arxiv_2608_24262

universe u v q q₁ q₂

/-! ### Example 3.2 (`ex:simple`): `Σ_m = {γ^(1), α^(0)}` and `2^(2^n)` -/

/-- The monadic string alphabet `Σ_m = {γ^(1), α^(0)}` (Example 3.2 / `ex:simple`),
polymorphic in the symbol universe `u`. `ULift.up false` is `α^(0)` and `ULift.up true`
is `γ^(1)`. -/
abbrev monadicAlphabet : RankedAlphabet.{u} where
  Symbol := ULift.{u} Bool
  fintype := inferInstance
  rank s := match s.down with | false => 0 | true => 1
  exists_rank_zero := ⟨ULift.up false, rfl⟩

/-- The nullary symbol `α^(0)` of `monadicAlphabet`. -/
abbrev monadicAlpha : monadicAlphabet.{u}.Symbol := ULift.up false

/-- The unary symbol `γ^(1)` of `monadicAlphabet`. -/
abbrev monadicGamma : monadicAlphabet.{u}.Symbol := ULift.up true

/-- Rank of `α` in `monadicAlphabet`. -/
theorem monadicAlphabet_rank_alpha : monadicAlphabet.{u}.rank monadicAlpha = 0 :=
  rfl

/-- Rank of `γ` in `monadicAlphabet`. -/
theorem monadicAlphabet_rank_gamma : monadicAlphabet.{u}.rank monadicGamma = 1 :=
  rfl

/-- `monadicAlphabet` is a string alphabet (`mxrk = 1` and `|Σ^{(0)}| = 1`). -/
theorem monadicAlphabet_isStringAlphabet : monadicAlphabet.{u}.IsStringAlphabet := by
  rw [RankedAlphabet.isStringAlphabet_iff]
  constructor
  · apply le_antisymm
    · rw [RankedAlphabet.maxRank_le_iff]
      intro s
      cases s with
      | up b => cases b <;> decide
    · exact monadicAlphabet.{u}.rank_le_maxRank monadicGamma
  · have heq : Equiv { s : monadicAlphabet.{u}.Symbol // monadicAlphabet.{u}.rank s = 0 } Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨monadicAlpha, rfl⟩
        left_inv := fun ⟨⟨b⟩, hb⟩ ↦ by
          cases b
          · rfl
          · exact absurd hb (by decide)
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq, Nat.card_unique]

/-- The tree `γ^n α ∈ T_{Σ_m}` (Example 3.2). -/
def monadicTree : ℕ → Tree monadicAlphabet.{u}
  | 0 => .node monadicAlpha Fin.elim0
  | n + 1 => .node monadicGamma (fun _ ↦ monadicTree n)

@[simp]
theorem monadicTree_zero :
    monadicTree.{u} 0 = .node monadicAlpha Fin.elim0 := by
  rfl

@[simp]
theorem monadicTree_succ (n : ℕ) :
    monadicTree.{u} (n + 1) = .node monadicGamma (fun _ ↦ monadicTree n) := by
  rfl

/-- Every tree over `monadicAlphabet` has the form `γ^n α` for a unique `n : ℕ`. -/
theorem monadicTree_bijective : Function.Bijective monadicTree.{u} := by
  constructor
  · intro m n h
    induction m generalizing n with
    | zero =>
      cases n with
      | zero => rfl
      | succ n =>
        simp only [monadicTree_zero, monadicTree_succ] at h
        have hsym := congrArg (fun t : Tree monadicAlphabet.{u} ↦
          match t with | .node σ _ => σ.down) h
        exact absurd hsym Bool.false_ne_true
    | succ m ih =>
      cases n with
      | zero =>
        simp only [monadicTree_zero, monadicTree_succ] at h
        have hsym := congrArg (fun t : Tree monadicAlphabet.{u} ↦
          match t with | .node σ _ => σ.down) h
        exact absurd hsym.symm Bool.false_ne_true
      | succ n =>
        simp only [monadicTree_succ] at h
        injection h with _ hts
        exact congrArg Nat.succ (ih (congrFun hts 0))
  · intro t
    induction t with
    | node σ ts ih =>
      cases σ with
      | up b =>
        cases b
        · refine ⟨0, ?_⟩
          simp only [monadicTree_zero]
          congr 1
          funext i
          exact Fin.elim0 i
        · rcases ih 0 with ⟨n, hn⟩
          refine ⟨n + 1, ?_⟩
          simp only [monadicTree_succ]
          congr 1
          funext i
          have hi : i = 0 := Subsingleton.elim i 0
          rw [hi, hn]

/-- The 1-state WATA `A_m` from Example 3.2 (`ex:simple`) computing `γ^n α ↦ 2^(2^n)` over `ℕ`. -/
noncomputable def exSimpleWATA : WATA monadicAlphabet.{u} Unit ℕ where
  init := MvPolynomial.X ()
  delta _ σ :=
    match σ with
    | ⟨false⟩ => MvPolynomial.C 2
    | ⟨true⟩ => MvPolynomial.X ((), ⟨0, Nat.zero_lt_one⟩) ^ 2

/-- Example 3.2 (`ex:simple`): `L_{A_m}(γ^n α) = 2^(2^n)` for all `n : ℕ`. -/
theorem exSimpleWATA_lang (n : ℕ) :
    exSimpleWATA.{u}.lang (monadicTree n) = 2 ^ (2 ^ n) := by
  have hdelta_alpha : exSimpleWATA.{u}.delta () monadicAlpha = MvPolynomial.C 2 := rfl
  have hdelta_gamma : exSimpleWATA.{u}.delta () monadicGamma =
      MvPolynomial.X ((), ⟨0, Nat.zero_lt_one⟩) ^ 2 := rfl
  have hstate : ∀ m : ℕ, exSimpleWATA.{u}.evalState () (monadicTree m) = 2 ^ (2 ^ m) := by
    intro m
    induction m with
    | zero =>
      rw [monadicTree_zero, WATA.evalState_node, hdelta_alpha]
      simp
    | succ m ih =>
      rw [monadicTree_succ, WATA.evalState_node, hdelta_gamma, map_pow, MvPolynomial.eval_X, ih,
        ← pow_mul, pow_succ, mul_comm]
  rw [WATA.lang_eq]
  have hinit : exSimpleWATA.{u}.init = MvPolynomial.X () := rfl
  rw [hinit, MvPolynomial.eval_X, hstate n]

/-- The WATA in Example 3.2 is a `pol-wta` (Section 4). -/
theorem exSimpleWATA_isPolWTA : exSimpleWATA.{u}.IsPolWTA := by
  rw [WATA.isPolWTA_iff, WATA.isInitialNormalized_iff]
  refine ⟨⟨{()}, by simp [exSimpleWATA]⟩, ?_⟩
  intro _ _ _ _ _ q₁ q₂ _ _
  exact Subsingleton.elim q₁ q₂

/-- Any WTA over `monadicAlphabet` and `ℕ` satisfies an exponential upper bound `L(γ^n α) ≤ B^(n+1)`
(Example 3.2 / `ex:simple`). -/
theorem wta_monadic_nat_exp_bound {Q : Type q} [Fintype Q] [Nonempty Q]
    (B : WTA monadicAlphabet.{u} Q ℕ) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ n : ℕ, B.lang (monadicTree n) ≤ b ^ (n + 1) := by
  let M : ℕ :=
    Finset.univ.sup (fun p : Q × monadicAlphabet.{u}.Symbol ↦
      Finset.univ.sup (fun qs : Fin (monadicAlphabet.{u}.rank p.2) → Q ↦ B.wt p.1 p.2 qs))
  let C : ℕ := (Fintype.card Q + 1) * (M + 1)
  have hC_pos : 1 ≤ C := by
    have : 1 ≤ Fintype.card Q + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have : 1 ≤ M + 1 := Nat.succ_le_succ (Nat.zero_le _)
    exact Nat.mul_pos (by omega) (by omega)
  have hwt_le : ∀ (q : Q) (σ : monadicAlphabet.{u}.Symbol)
      (qs : Fin (monadicAlphabet.{u}.rank σ) → Q), B.wt q σ qs ≤ M := by
    intro q σ qs
    have h1 : B.wt q σ qs ≤
        Finset.univ.sup (fun r : Fin (monadicAlphabet.{u}.rank σ) → Q ↦ B.wt q σ r) :=
      Finset.le_sup (f := fun r ↦ B.wt q σ r) (Finset.mem_univ qs)
    have h2 : Finset.univ.sup (fun r : Fin (monadicAlphabet.{u}.rank σ) → Q ↦ B.wt q σ r) ≤ M :=
      Finset.le_sup (f := fun p : Q × monadicAlphabet.{u}.Symbol ↦
        Finset.univ.sup (fun r : Fin (monadicAlphabet.{u}.rank p.2) → Q ↦ B.wt p.1 p.2 r))
        (Finset.mem_univ (q, σ))
    exact le_trans h1 h2
  have hstate : ∀ (n : ℕ) (q : Q), B.evalState q (monadicTree n) ≤ C ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro q
      rw [monadicTree_zero, WTA.evalState_node]
      calc ∑ qs ∈ B.rules q monadicAlpha,
            B.wt q monadicAlpha qs * ∏ i : Fin 0, B.evalState (qs i) (Fin.elim0 i)
          ≤ ∑ _qs ∈ B.rules q monadicAlpha, M := by
            refine Finset.sum_le_sum fun qs _ ↦ ?_
            simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
            exact hwt_le q monadicAlpha qs
        _ = (B.rules q monadicAlpha).card * M := by simp
        _ ≤ 1 * M := by
            apply Nat.mul_le_mul_right
            have hcard : (B.rules q monadicAlpha).card ≤ Fintype.card (Fin 0 → Q) :=
              Finset.card_le_univ _
            simpa using hcard
        _ ≤ C ^ 1 := by
            simp only [pow_one, one_mul, C]
            exact le_trans (Nat.le_succ M) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    | succ n ih =>
      intro q
      rw [monadicTree_succ, WTA.evalState_node]
      calc ∑ qs ∈ B.rules q monadicGamma,
            B.wt q monadicGamma qs *
              ∏ i : Fin 1, B.evalState (qs i) (monadicTree n)
          ≤ ∑ _qs ∈ B.rules q monadicGamma, M * C ^ (n + 1) := by
            refine Finset.sum_le_sum fun qs _ ↦ ?_
            rw [Fintype.prod_unique]
            exact Nat.mul_le_mul (hwt_le q monadicGamma qs) (ih (qs 0))
        _ = (B.rules q monadicGamma).card * (M * C ^ (n + 1)) := by simp
        _ ≤ Fintype.card Q * (M * C ^ (n + 1)) := by
            apply Nat.mul_le_mul_right
            have hcard : (B.rules q monadicGamma).card ≤ Fintype.card (Fin 1 → Q) :=
              Finset.card_le_univ _
            simpa using hcard
        _ = (Fintype.card Q * M) * C ^ (n + 1) := (mul_assoc _ _ _).symm
        _ ≤ C * C ^ (n + 1) := by
            apply Nat.mul_le_mul_right
            dsimp only [C]
            exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
        _ = C ^ (n + 2) := (pow_succ' C (n + 1)).symm
  refine ⟨C * (Fintype.card Q + 1), ?_, fun n ↦ ?_⟩
  · exact Nat.mul_pos hC_pos (Nat.succ_pos _)
  · rw [WTA.lang_eq]
    calc ∑ q ∈ B.designated, B.evalState q (monadicTree n)
        ≤ ∑ _q ∈ B.designated, C ^ (n + 1) := Finset.sum_le_sum fun q _ ↦ hstate n q
      _ = B.designated.card * C ^ (n + 1) := by simp
      _ ≤ (Fintype.card Q + 1) * C ^ (n + 1) :=
          Nat.mul_le_mul_right _ (le_trans (Finset.card_le_univ _) (Nat.le_succ _))
      _ ≤ (Fintype.card Q + 1) ^ (n + 1) * C ^ (n + 1) := by
          apply Nat.mul_le_mul_right
          exact Nat.le_self_pow (Nat.succ_ne_zero n) _
      _ = (C * (Fintype.card Q + 1)) ^ (n + 1) := by
          rw [← mul_pow, mul_comm]

/-- Example 3.2 (`ex:simple`): `γ^n α ↦ 2^(2^n)` is not WTA-recognizable over `ℕ`. -/
theorem exSimple_not_rec : ¬ IsRec monadicAlphabet.{u} exSimpleWATA.{u}.lang := by
  rw [isRec_iff]
  rintro ⟨Q, hF, hN, B, hlang⟩
  rcases wta_monadic_nat_exp_bound B with ⟨b, hb, hbound⟩
  have hle : ∀ n : ℕ, 2 ^ (2 ^ n) ≤ b ^ (n + 1) := by
    intro n
    have h1 := hbound n
    rw [hlang, exSimpleWATA_lang] at h1
    exact h1
  -- Pick `n` so that `b < 2^n` and `n * (n + 1) < 2^n`, giving `b^(n+1) < 2^(2^n)`.
  let n : ℕ := b + 5
  have hbn : b ≤ 2 ^ n := le_trans (by omega : b ≤ n) (le_of_lt Nat.lt_two_pow_self)
  have hpow : b ^ (n + 1) ≤ (2 ^ n) ^ (n + 1) := Nat.pow_le_pow_left hbn (n + 1)
  have hlin : n * (n + 1) < 2 ^ n := by
    have h5 : ∀ k : ℕ, (k + 5) * (k + 6) < 2 ^ (k + 5) := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
        have hstep : (k + 6) * (k + 7) ≤ 2 * ((k + 5) * (k + 6)) := by
          calc (k + 6) * (k + 7) = (k + 7) * (k + 6) := mul_comm _ _
            _ ≤ (2 * (k + 5)) * (k + 6) := Nat.mul_le_mul_right _ (by omega)
            _ = 2 * ((k + 5) * (k + 6)) := mul_assoc _ _ _
        have hpow' : 2 ^ (k + 6) = 2 * 2 ^ (k + 5) := by rw [pow_succ']
        change (k + 1 + 5) * (k + 1 + 6) < 2 ^ (k + 1 + 5)
        have h1 : k + 1 + 5 = k + 6 := by omega
        have h2 : k + 1 + 6 = k + 7 := by omega
        rw [h1, h2]
        omega
    simpa [n] using h5 b
  have hlt : b ^ (n + 1) < 2 ^ (2 ^ n) := by
    calc b ^ (n + 1) ≤ (2 ^ n) ^ (n + 1) := hpow
      _ = 2 ^ (n * (n + 1)) := by rw [← pow_mul]
      _ < 2 ^ (2 ^ n) := Nat.pow_lt_pow_right (by decide : 1 < 2) hlin
  exact not_lt_of_ge (hle n) hlt

/-! ### Lemma 3.4 (`lem:normalized`): Initial-polynomial normalization -/

private lemma eval_bind₁ {σ τ : Type*} {K : Type v} [CommSemiring K]
    (f : τ → K) (g : σ → MvPolynomial τ K) (p : MvPolynomial σ K) :
    MvPolynomial.eval f (MvPolynomial.bind₁ g p) =
      MvPolynomial.eval (fun x ↦ MvPolynomial.eval f (g x)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X p x ih => simp [ih]

/-- Lemma 3.4 (`lem:normalized`): Every `(S, K)`-WATA has an equivalent initial-polynomial
normalized `(S, K)`-WATA. -/
theorem exists_initialNormalized_wata {S : RankedAlphabet.{u}} {Q : Type q}
    [Fintype Q] [Nonempty Q] {K : Type v} [CommSemiring K] (A : WATA S Q K) :
    ∃ (Q' : Type (max q u)) (_ : Fintype Q') (_ : Nonempty Q') (A' : WATA S Q' K),
      A'.IsInitialNormalized ∧ A'.lang = A.lang := by
  classical
  let A' : WATA S (Q ⊕ S.Symbol) K :=
    { init := ∑ σ : S.Symbol, MvPolynomial.X (.inr σ)
      delta := fun q' σ ↦
        match q' with
        | .inl q => MvPolynomial.rename (fun p ↦ (.inl p.1, p.2)) (A.delta q σ)
        | .inr γ =>
          if γ = σ then
            MvPolynomial.bind₁
              (fun q ↦ MvPolynomial.rename (fun p ↦ (.inl p.1, p.2)) (A.delta q σ)) A.init
          else 0 }
  have hinl : ∀ (t : Tree S) (q : Q), A'.evalState (.inl q) t = A.evalState q t := by
    intro t
    induction t with
    | node σ ts ih =>
      intro q
      rw [WATA.evalState_node, WATA.evalState_node]
      change MvPolynomial.eval
        (fun p : (Q ⊕ S.Symbol) × Fin (S.rank σ) ↦ A'.evalState p.1 (ts p.2))
        (MvPolynomial.rename (fun p ↦ (.inl p.1, p.2)) (A.delta q σ)) = _
      rw [MvPolynomial.eval_rename]
      have hfun : (fun p : (Q ⊕ S.Symbol) × Fin (S.rank σ) ↦ A'.evalState p.1 (ts p.2)) ∘
          (fun p : Q × Fin (S.rank σ) ↦ (.inl p.1, p.2)) =
          (fun p : Q × Fin (S.rank σ) ↦ A.evalState p.1 (ts p.2)) := by
        funext p
        exact ih p.2 p.1
      rw [hfun]
  refine ⟨Q ⊕ S.Symbol, inferInstance, inferInstance, A', ?_, ?_⟩
  · rw [WATA.isInitialNormalized_iff]
    refine ⟨Finset.univ.image Sum.inr, ?_⟩
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
  · funext t
    cases t with
    | node σ ts =>
      rw [WATA.lang_eq, WATA.lang_eq]
      change MvPolynomial.eval (fun q' ↦ A'.evalState q' (.node σ ts))
        (∑ γ : S.Symbol, MvPolynomial.X (.inr γ)) = _
      rw [map_sum]
      simp only [MvPolynomial.eval_X]
      have hterm : ∀ γ : S.Symbol, A'.evalState (.inr γ) (.node σ ts) =
          if γ = σ then MvPolynomial.eval (fun q ↦ A.evalState q (.node σ ts)) A.init
          else 0 := by
        intro γ
        rw [WATA.evalState_node]
        change MvPolynomial.eval
          (fun p : (Q ⊕ S.Symbol) × Fin (S.rank σ) ↦ A'.evalState p.1 (ts p.2))
          (if γ = σ then MvPolynomial.bind₁
            (fun q ↦ MvPolynomial.rename (fun p ↦ (.inl p.1, p.2)) (A.delta q σ)) A.init
            else 0) = _
        split_ifs with hγ
        · rw [eval_bind₁]
          have hfun : (fun q : Q ↦
              MvPolynomial.eval
                (fun p : (Q ⊕ S.Symbol) × Fin (S.rank σ) ↦ A'.evalState p.1 (ts p.2))
                (MvPolynomial.rename (fun p ↦ (.inl p.1, p.2)) (A.delta q σ))) =
              (fun q : Q ↦ A.evalState q (.node σ ts)) := by
            funext q
            rw [MvPolynomial.eval_rename, WATA.evalState_node]
            have hsub : (fun p : (Q ⊕ S.Symbol) × Fin (S.rank σ) ↦ A'.evalState p.1 (ts p.2)) ∘
                (fun p : Q × Fin (S.rank σ) ↦ (.inl p.1, p.2)) =
                (fun p : Q × Fin (S.rank σ) ↦ A.evalState p.1 (ts p.2)) := by
              funext p
              exact hinl (ts p.2) p.1
            rw [hsub]
          rw [hfun]
        · simp
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-! ### Lemma 3.5 (`lem:degree1`): Degree-at-most-1 normalization -/

private lemma finset_card_lt_fin {D m : ℕ} (hm : m ≤ D) :
    (Finset.univ.filter (fun r : Fin D ↦ r.1 < m)).card = m := by
  have heq : Finset.univ.filter (fun r : Fin D ↦ r.1 < m) =
      (Finset.univ : Finset (Fin m)).map
        ⟨fun i : Fin m ↦ ⟨i.1, lt_of_lt_of_le i.2 hm⟩,
          fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hr
      exact ⟨⟨r.1, hr⟩, rfl⟩
    · rintro ⟨i, hi⟩
      rw [← hi]
      exact i.2
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma degreeOf_prod_distinct_X {α ι : Type*} {K : Type v}
    [CommSemiring K] (s : Finset ι) (f : ι → α) (hf : Function.Injective f) (v : α) :
    (∏ i ∈ s, (MvPolynomial.X (f i) : MvPolynomial α K)).degreeOf v ≤ 1 := by
  classical
  cases subsingleton_or_nontrivial K with
  | inl hsub =>
    have h0 : (∏ i ∈ s, (MvPolynomial.X (f i) : MvPolynomial α K)) = 0 := Subsingleton.elim _ _
    simp [h0]
  | inr hnt =>
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, MvPolynomial.degreeOf_one, Nat.zero_le]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      by_cases hv : f a = v
      · have hnotin : ∀ b ∈ s, f b ≠ v := by
          intro b hb hfb
          exact ha (hf (hv.trans hfb.symm) ▸ hb)
        have hdeg0 : (∏ i ∈ s, (MvPolynomial.X (f i) : MvPolynomial α K)).degreeOf v = 0 := by
          clear ih ha
          revert hnotin
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | insert b t hb iht =>
            intro hnotin
            rw [Finset.prod_insert hb]
            have h1 : (MvPolynomial.X (f b) : MvPolynomial α K).degreeOf v = 0 := by
              rw [MvPolynomial.degreeOf_X]
              simp [(hnotin b (Finset.mem_insert_self b t)).symm]
            have h2 : (∏ i ∈ t, (MvPolynomial.X (f i) : MvPolynomial α K)).degreeOf v = 0 :=
              iht (fun c hc ↦ hnotin c (Finset.mem_insert_of_mem hc))
            have hle := MvPolynomial.degreeOf_mul_le v
              (MvPolynomial.X (f b) : MvPolynomial α K)
              (∏ i ∈ t, (MvPolynomial.X (f i) : MvPolynomial α K))
            omega
        have hle := MvPolynomial.degreeOf_mul_le v
          (MvPolynomial.X (f a) : MvPolynomial α K)
          (∏ i ∈ s, (MvPolynomial.X (f i) : MvPolynomial α K))
        have hX : (MvPolynomial.X (f a) : MvPolynomial α K).degreeOf v ≤ 1 := by
          rw [MvPolynomial.degreeOf_X]
          split_ifs <;> omega
        omega
      · have hX : (MvPolynomial.X (f a) : MvPolynomial α K).degreeOf v = 0 := by
          rw [MvPolynomial.degreeOf_X]
          simp [Ne.symm hv]
        have hle := MvPolynomial.degreeOf_mul_le v
          (MvPolynomial.X (f a) : MvPolynomial α K)
          (∏ i ∈ s, (MvPolynomial.X (f i) : MvPolynomial α K))
        omega

private lemma degreeOf_sum_le {α ι : Type*} {K : Type v} [CommSemiring K]
    (s : Finset ι) (f : ι → MvPolynomial α K) (v : α) (n : ℕ)
    (hf : ∀ i ∈ s, (f i).degreeOf v ≤ n) :
    (∑ i ∈ s, f i).degreeOf v ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (MvPolynomial.degreeOf_add_le v _ _)
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Lemma 3.5 (`lem:degree1`): Every `(S, K)`-WATA has an equivalent `(S, K)`-WATA whose
transition polynomials have degree at most `1`, preserving initial-polynomial normalization. -/
theorem exists_degreeAtMostOne_wata {S : RankedAlphabet.{u}} {Q : Type q}
    [Fintype Q] [Nonempty Q] {K : Type v} [CommSemiring K] (A : WATA S Q K) :
    ∃ (Q' : Type q) (_ : Fintype Q') (_ : Nonempty Q') (A' : WATA S Q' K),
      A'.IsDegreeAtMostOne ∧ (A.IsInitialNormalized → A'.IsInitialNormalized) ∧
        A'.lang = A.lang := by
  classical
  let D : ℕ := max 1 (Finset.univ.sup fun q : Q ↦
    Finset.univ.sup fun σ : S.Symbol ↦
      Finset.univ.sup fun v : Q × Fin (S.rank σ) ↦ (A.delta q σ).degreeOf v)
  have hD_pos : 0 < D := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  let d0 : Fin D := ⟨0, hD_pos⟩
  have hD_ge : ∀ (q : Q) (σ : S.Symbol) (v : Q × Fin (S.rank σ)),
      (A.delta q σ).degreeOf v ≤ D := by
    intro q σ v
    refine le_trans ?_ (le_max_right 1 _)
    have h1 : (A.delta q σ).degreeOf v ≤
        Finset.univ.sup (fun w : Q × Fin (S.rank σ) ↦ (A.delta q σ).degreeOf w) :=
      Finset.le_sup (f := fun w ↦ (A.delta q σ).degreeOf w) (Finset.mem_univ v)
    have h2 : Finset.univ.sup (fun w : Q × Fin (S.rank σ) ↦ (A.delta q σ).degreeOf w) ≤
        Finset.univ.sup (fun γ : S.Symbol ↦
          Finset.univ.sup fun w : Q × Fin (S.rank γ) ↦ (A.delta q γ).degreeOf w) :=
      Finset.le_sup (f := fun γ : S.Symbol ↦
        Finset.univ.sup fun w : Q × Fin (S.rank γ) ↦ (A.delta q γ).degreeOf w) (Finset.mem_univ σ)
    have h3 : Finset.univ.sup (fun γ : S.Symbol ↦
          Finset.univ.sup fun w : Q × Fin (S.rank γ) ↦ (A.delta q γ).degreeOf w) ≤
        Finset.univ.sup (fun q' : Q ↦ Finset.univ.sup fun γ : S.Symbol ↦
          Finset.univ.sup fun w : Q × Fin (S.rank γ) ↦ (A.delta q' γ).degreeOf w) :=
      Finset.le_sup (f := fun q' : Q ↦ Finset.univ.sup fun γ : S.Symbol ↦
        Finset.univ.sup fun w : Q × Fin (S.rank γ) ↦ (A.delta q' γ).degreeOf w) (Finset.mem_univ q)
    exact le_trans h1 (le_trans h2 h3)
  have : Nonempty (Q × Fin D) := ⟨(Classical.arbitrary Q, d0)⟩
  let A' : WATA S (Q × Fin D) K :=
    { init := MvPolynomial.rename (fun q ↦ (q, d0)) A.init
      delta := fun qd σ ↦
        ∑ m ∈ (A.delta qd.1 σ).support,
          MvPolynomial.C ((A.delta qd.1 σ).coeff m) *
            ∏ p ∈ (Finset.univ : Finset ((Q × Fin D) × Fin (S.rank σ))).filter
              (fun p ↦ p.1.2.1 < m (p.1.1, p.2)),
              MvPolynomial.X p }
  have hdeg : A'.IsDegreeAtMostOne := by
    rw [WATA.isDegreeAtMostOne_iff]
    intro qd σ v
    refine degreeOf_sum_le _ _ v 1 fun m _ ↦ ?_
    refine le_trans (MvPolynomial.degreeOf_C_mul_le _ v _) ?_
    exact degreeOf_prod_distinct_X _ id Function.injective_id v
  have hinit_pres : A.IsInitialNormalized → A'.IsInitialNormalized := by
    rw [WATA.isInitialNormalized_iff, WATA.isInitialNormalized_iff]
    rintro ⟨Q₀, hQ₀⟩
    refine ⟨Q₀.image (fun q ↦ (q, d0)), ?_⟩
    have hinj : Function.Injective (fun q : Q ↦ (q, d0)) := fun _ _ h ↦ congrArg Prod.fst h
    change MvPolynomial.rename (fun q ↦ (q, d0)) A.init = _
    rw [hQ₀, map_sum, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    simp only [MvPolynomial.rename_X]
  have heval : ∀ (t : Tree S) (q : Q) (d : Fin D), A'.evalState (q, d) t = A.evalState q t := by
    intro t
    induction t with
    | node σ ts ih =>
      intro q d
      rw [WATA.evalState_node, WATA.evalState_node]
      change MvPolynomial.eval
        (fun p : (Q × Fin D) × Fin (S.rank σ) ↦ A'.evalState p.1 (ts p.2))
        (∑ m ∈ (A.delta q σ).support,
          MvPolynomial.C ((A.delta q σ).coeff m) *
            ∏ p ∈ (Finset.univ : Finset ((Q × Fin D) × Fin (S.rank σ))).filter
              (fun p ↦ p.1.2.1 < m (p.1.1, p.2)),
              MvPolynomial.X p) = _
      rw [map_sum, MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [map_mul, MvPolynomial.eval_C, map_prod]
      congr 1
      have hfactor :
          (∏ p ∈ (Finset.univ : Finset ((Q × Fin D) × Fin (S.rank σ))).filter
              (fun p ↦ p.1.2.1 < m (p.1.1, p.2)),
              MvPolynomial.eval
                (fun w : (Q × Fin D) × Fin (S.rank σ) ↦ A'.evalState w.1 (ts w.2))
                (MvPolynomial.X p)) =
          ∏ v : Q × Fin (S.rank σ),
            ∏ _r ∈ (Finset.univ : Finset (Fin D)).filter (fun r ↦ r.1 < m v),
              A.evalState v.1 (ts v.2) := by
        let e : ((Q × Fin D) × Fin (S.rank σ)) ≃ (_v : Q × Fin (S.rank σ)) × Fin D :=
          { toFun := fun p ↦ ⟨(p.1.1, p.2), p.1.2⟩
            invFun := fun w ↦ ((w.1.1, w.2), w.1.2)
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
        trans (∏ w ∈ (Finset.univ : Finset (Q × Fin (S.rank σ))).sigma
            (fun v ↦ (Finset.univ : Finset (Fin D)).filter (fun r ↦ r.1 < m v)),
            A.evalState w.1.1 (ts w.1.2))
        · refine Finset.prod_equiv e (by intro p; simp [e]) fun p _ ↦ ?_
          rw [MvPolynomial.eval_X]
          exact ih p.2 p.1.1 p.1.2
        · exact Finset.prod_sigma _ _ _
      rw [hfactor]
      have hpow :
          (∏ v : Q × Fin (S.rank σ),
            ∏ _r ∈ (Finset.univ : Finset (Fin D)).filter (fun r ↦ r.1 < m v),
              A.evalState v.1 (ts v.2)) =
          ∏ v : Q × Fin (S.rank σ), (A.evalState v.1 (ts v.2)) ^ (m v) := by
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        rw [Finset.prod_const]
        have hmD : m v ≤ D := by
          have h1 : m v ≤ (A.delta q σ).degreeOf v := by
            rw [MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun n : Q × Fin (S.rank σ) →₀ ℕ ↦ n v) hm
          exact le_trans h1 (hD_ge q σ v)
        rw [finset_card_lt_fin hmD]
      rw [hpow]
  refine ⟨Q × Fin D, inferInstance, inferInstance, A', hdeg, hinit_pres, ?_⟩
  funext t
  rw [WATA.lang_eq, WATA.lang_eq]
  change MvPolynomial.eval (fun qd : Q × Fin D ↦ A'.evalState qd t)
    (MvPolynomial.rename (fun q ↦ (q, d0)) A.init) = _
  rw [MvPolynomial.eval_rename]
  have hfun : (fun qd : Q × Fin D ↦ A'.evalState qd t) ∘ (fun q ↦ (q, d0)) =
      (fun q ↦ A.evalState q t) := by
    funext q
    exact heval t q d0
  rw [hfun]

/-- Every `(S, K)`-WATA has an equivalent normalized `(S, K)`-WATA (initial-polynomial
normalized and transition degree at most `1`; Section 3.1). -/
theorem exists_normalized_wata {S : RankedAlphabet.{u}} {Q : Type q}
    [Fintype Q] [Nonempty Q] {K : Type v} [CommSemiring K] (A : WATA S Q K) :
    ∃ (Q' : Type (max q u)) (_ : Fintype Q') (_ : Nonempty Q') (A' : WATA S Q' K),
      A'.IsNormalized ∧ A'.lang = A.lang := by
  rcases exists_initialNormalized_wata A with ⟨Q₁, hF₁, hN₁, A₁, hnorm₁, hlang₁⟩
  rcases exists_degreeAtMostOne_wata A₁ with ⟨Q₂, hF₂, hN₂, A₂, hdeg₂, hpres₂, hlang₂⟩
  exact ⟨Q₂, hF₂, hN₂, A₂, (WATA.isNormalized_iff A₂).mpr ⟨hpres₂ hnorm₁, hdeg₂⟩,
    hlang₂.trans hlang₁⟩

/-! ### Theorem 3.7 (`thm:diff-sem-same-class`): Equivalence with two-mode WATA -/

/-- Theorem 3.7 (`thm:diff-sem-same-class`), first direction: every two-mode `(S, K)`-WATA
has an equivalent `(S, K)`-WATA. -/
theorem twoModeWata_to_wata {S : RankedAlphabet.{u}} {QSum : Type q₁} {QProd : Type q₂}
    [Fintype QSum] [Fintype QProd] {K : Type v} [CommSemiring K]
    (A : TwoModeWATA S QSum QProd K) :
    IsRecAlt S A.lang := by
  classical
  by_cases hne : Nonempty (QSum ⊕ QProd)
  · let A' : WATA S (QSum ⊕ QProd) K :=
      { init := ∑ q : QSum ⊕ QProd, MvPolynomial.C (A.initWeight q) * MvPolynomial.X q
        delta := fun q σ ↦
          match q with
          | .inl _ =>
            ∑ qs ∈ A.rules q σ,
              MvPolynomial.C (A.wt q σ qs) * ∏ i : Fin (S.rank σ), MvPolynomial.X (qs i, i)
          | .inr _ =>
            if (A.rules q σ).Nonempty then
              ∏ qs ∈ A.rules q σ,
                MvPolynomial.C (A.wt q σ qs) * ∏ i : Fin (S.rank σ), MvPolynomial.X (qs i, i)
            else 0 }
    have heval : ∀ (t : Tree S) (q : QSum ⊕ QProd), A'.evalState q t = A.evalState q t := by
      intro t
      induction t with
      | node σ ts ih =>
        intro q
        cases q with
        | inl q =>
          rw [WATA.evalState_node, TwoModeWATA.evalState_inl_node]
          change MvPolynomial.eval
            (fun p : (QSum ⊕ QProd) × Fin (S.rank σ) ↦ A'.evalState p.1 (ts p.2))
            (∑ qs ∈ A.rules (.inl q) σ, MvPolynomial.C (A.wt (.inl q) σ qs) *
              ∏ i : Fin (S.rank σ), MvPolynomial.X (qs i, i)) = _
          simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
          refine Finset.sum_congr rfl fun qs _ ↦ ?_
          congr 1
          exact Finset.prod_congr rfl fun i _ ↦ ih i (qs i)
        | inr q =>
          rw [WATA.evalState_node, TwoModeWATA.evalState_inr_node]
          change MvPolynomial.eval
            (fun p : (QSum ⊕ QProd) × Fin (S.rank σ) ↦ A'.evalState p.1 (ts p.2))
            (if (A.rules (.inr q) σ).Nonempty then
              ∏ qs ∈ A.rules (.inr q) σ, MvPolynomial.C (A.wt (.inr q) σ qs) *
                ∏ i : Fin (S.rank σ), MvPolynomial.X (qs i, i)
            else 0) = _
          split_ifs with hr
          · simp only [map_prod, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
            refine Finset.prod_congr rfl fun qs _ ↦ ?_
            congr 1
            exact Finset.prod_congr rfl fun i _ ↦ ih i (qs i)
          · simp
    have hlang : A'.lang = A.lang := by
      funext t
      rw [WATA.lang_eq, TwoModeWATA.lang_eq]
      change MvPolynomial.eval (fun q ↦ A'.evalState q t)
        (∑ q : QSum ⊕ QProd, MvPolynomial.C (A.initWeight q) * MvPolynomial.X q) = _
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [heval t q]
    rw [← hlang]
    exact A'.isRecAlt_lang
  · let A0 : WATA S Unit K := { init := 0, delta := fun _ _ ↦ 0 }
    have hlang : A0.lang = A.lang := by
      funext t
      rw [WATA.lang_eq, TwoModeWATA.lang_eq]
      have hempty : IsEmpty (QSum ⊕ QProd) := not_nonempty_iff.mp hne
      simp [A0]
    rw [← hlang]
    exact A0.isRecAlt_lang

/-! #### Helper lemmas for the WATA-to-two-mode-WATA construction -/

private lemma degreeOf_bind₁_le_of_deg_one {σ τ : Type*} {K : Type v}
    [CommSemiring K] (p : MvPolynomial σ K) (f : σ → MvPolynomial τ K)
    (hp : ∀ x, p.degreeOf x ≤ 1) (hf : ∀ x y, (f x).degreeOf y ≤ 1)
    (y : τ) (I : Finset σ) (hsupp : ∀ x, (f x).degreeOf y ≠ 0 → x ∈ I) :
    (MvPolynomial.bind₁ f p).degreeOf y ≤ I.card := by
  classical
  have hp_eq : p = ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) *
      ∏ x ∈ m.support, MvPolynomial.X x ^ m x := by
    conv_lhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
  rw [hp_eq, map_sum]
  refine degreeOf_sum_le _ _ y I.card fun m hm ↦ ?_
  rw [map_mul, MvPolynomial.bind₁_C_right, map_prod]
  refine le_trans (MvPolynomial.degreeOf_C_mul_le _ y _) ?_
  have hprod_le : ∀ s : Finset σ,
      (∏ x ∈ s, MvPolynomial.bind₁ f (MvPolynomial.X x ^ m x)).degreeOf y ≤
        (s ∩ I).card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hma : m a ≤ 1 := by
        have h1 : m a ≤ p.degreeOf a := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Finset.le_sup (f := fun n : σ →₀ ℕ ↦ n a) hm
        exact le_trans h1 (hp a)
      have hfa : (MvPolynomial.bind₁ f (MvPolynomial.X a ^ m a)).degreeOf y ≤
          if a ∈ I then 1 else 0 := by
        rw [map_pow, MvPolynomial.bind₁_X_right]
        have hpow_le : ((f a) ^ m a).degreeOf y ≤ m a * (f a).degreeOf y := by
          cases hm0 : m a with
          | zero => simp
          | succ k =>
            have hk : k = 0 := by omega
            subst hk
            simp
        split_ifs with haI
        · exact le_trans hpow_le (le_trans (Nat.mul_le_mul hma (hf a y)) (by decide))
        · have h0 : (f a).degreeOf y = 0 := by
            by_contra hne
            exact haI (hsupp a hne)
          rw [h0, mul_zero] at hpow_le
          exact hpow_le
      have hmul := MvPolynomial.degreeOf_mul_le y
        (MvPolynomial.bind₁ f (MvPolynomial.X a ^ m a))
        (∏ x ∈ s, MvPolynomial.bind₁ f (MvPolynomial.X x ^ m x))
      by_cases haI : a ∈ I
      · have hcard : (insert a s ∩ I).card = (s ∩ I).card + 1 := by
          rw [Finset.insert_inter_of_mem haI, Finset.card_insert_of_notMem]
          intro hmem
          exact ha (Finset.mem_inter.mp hmem).1
        simp only [haI, ↓reduceIte] at hfa
        omega
      · have hcard : (insert a s ∩ I).card = (s ∩ I).card := by
          rw [Finset.insert_inter_of_notMem haI]
        simp only [haI, ↓reduceIte] at hfa
        omega
  exact le_trans (hprod_le m.support) (Finset.card_le_card Finset.inter_subset_right)

/-- Theorem 3.7 (`thm:diff-sem-same-class`), second direction: every `(S, K)`-WATA has an
equivalent two-mode `(S, K)`-WATA. -/
theorem wata_to_twoModeWata {S : RankedAlphabet.{u}} {Q : Type q}
    [Fintype Q] [Nonempty Q] {K : Type v} [CommSemiring K] (A : WATA S Q K) :
    ∃ (QSum : Type (max q u)) (QProd : Type (max q u))
      (_ : Fintype QSum) (_ : Fintype QProd) (B : TwoModeWATA S QSum QProd K),
      B.lang = A.lang := by
  classical
  rcases exists_normalized_wata A with ⟨Q', hF', hN', A', hnorm, hlang⟩
  rw [WATA.isNormalized_iff, WATA.isInitialNormalized_iff, WATA.isDegreeAtMostOne_iff] at hnorm
  rcases hnorm with ⟨⟨Q₀, hinit⟩, hdeg⟩
  let D : ℕ := Fintype.card Q'
  have hD_pos : 0 < D := Fintype.card_pos
  let d0 : Fin D := ⟨0, hD_pos⟩
  let QSum := Q' × Fin D
  let QProd := Option ((σ : S.Symbol) × (Q' × Fin (S.rank σ) → Fin (D + 1)))
  -- For each `q ∈ Q'`, `σ ∈ S`, and child root symbols `σs`, build the child-indexed
  -- two-level polynomial `φ(q, σ, σs)`.
  let phi : (q : Q') → (σ : S.Symbol) → (σs : Fin (S.rank σ) → S.Symbol) →
      MvPolynomial ((i : Fin (S.rank σ)) × (Q' × Fin (S.rank (σs i)))) K :=
    fun q σ σs ↦
      MvPolynomial.bind₁
        (fun p : Q' × Fin (S.rank σ) ↦
          MvPolynomial.rename
            (fun v : Q' × Fin (S.rank (σs p.2)) ↦
              (⟨p.2, v⟩ : (i : Fin (S.rank σ)) × (Q' × Fin (S.rank (σs i)))))
            (A'.delta p.1 (σs p.2)))
        (A'.delta q σ)
  have hphi_deg : ∀ (q : Q') (σ : S.Symbol) (σs : Fin (S.rank σ) → S.Symbol)
      (m : ((i : Fin (S.rank σ)) × (Q' × Fin (S.rank (σs i)))) →₀ ℕ),
      m ∈ (phi q σ σs).support →
      ∀ (i : Fin (S.rank σ)) (v : Q' × Fin (S.rank (σs i))), m ⟨i, v⟩ ≤ D := by
    intro q σ σs m hm i v
    have h1 : m ⟨i, v⟩ ≤ (phi q σ σs).degreeOf ⟨i, v⟩ := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun n ↦ n ⟨i, v⟩) hm
    let I : Finset (Q' × Fin (S.rank σ)) := Finset.univ.image (fun q' : Q' ↦ (q', i))
    have hIcard : I.card ≤ D := by
      calc I.card ≤ (Finset.univ : Finset Q').card := Finset.card_image_le
        _ = D := Finset.card_univ
    have h2 : (phi q σ σs).degreeOf ⟨i, v⟩ ≤ I.card := by
      refine degreeOf_bind₁_le_of_deg_one (A'.delta q σ) _ (hdeg q σ) ?_
        (⟨i, v⟩ : (j : Fin (S.rank σ)) × (Q' × Fin (S.rank (σs j)))) I ?_
      · rintro ⟨q₁, j₁⟩ ⟨j₂, v₂⟩
        by_cases hpi : j₁ = j₂
        · subst hpi
          have hren : ∀ (r : MvPolynomial (Q' × Fin (S.rank (σs j₁))) K),
              (MvPolynomial.rename
                (fun u : Q' × Fin (S.rank (σs j₁)) ↦
                  (⟨j₁, u⟩ : (j : Fin (S.rank σ)) × (Q' × Fin (S.rank (σs j))))) r).degreeOf
                ⟨j₁, v₂⟩ = r.degreeOf v₂ := by
            intro r
            have hinj : Function.Injective
                (fun u : Q' × Fin (S.rank (σs j₁)) ↦
                  (⟨j₁, u⟩ : (j : Fin (S.rank σ)) × (Q' × Fin (S.rank (σs j))))) := by
              intro u₁ u₂ hu
              exact eq_of_heq (Sigma.mk.inj hu).2
            rw [MvPolynomial.degreeOf_rename_of_injective hinj]
          rw [hren]
          exact hdeg q₁ (σs j₁) v₂
        · have hzero : (MvPolynomial.rename
              (fun u : Q' × Fin (S.rank (σs j₁)) ↦
                (⟨j₁, u⟩ : (j : Fin (S.rank σ)) × (Q' × Fin (S.rank (σs j)))))
              (A'.delta q₁ (σs j₁))).degreeOf ⟨j₂, v₂⟩ = 0 := by
            rw [MvPolynomial.degreeOf_eq_sup]
            apply Nat.eq_zero_of_le_zero
            refine Finset.sup_le fun n hn ↦ ?_
            have hn_coeff : (MvPolynomial.rename
              (fun u : Q' × Fin (S.rank (σs j₁)) ↦
                (⟨j₁, u⟩ : (j : Fin (S.rank σ)) × (Q' × Fin (S.rank (σs j)))))
              (A'.delta q₁ (σs j₁))).coeff n ≠ 0 := MvPolynomial.mem_support_iff.mp hn
            by_cases hn0 : n ⟨j₂, v₂⟩ = 0
            · exact le_of_eq hn0
            · exfalso
              rw [MvPolynomial.coeff_rename_eq_zero] at hn_coeff
              · exact hn_coeff rfl
              · intro u hu
                have hval : n ⟨j₂, v₂⟩ = 0 := by
                  rw [← hu]
                  exact Finsupp.mapDomain_of_notMem_range u _ (by
                    rintro ⟨x, hx⟩
                    exact hpi (congrArg Sigma.fst hx))
                exact absurd hval hn0
          rw [hzero]
          exact Nat.zero_le 1
      · intro p hne
        have hp2 : p.2 = i := by
          by_contra hpi
          apply hne
          rw [MvPolynomial.degreeOf_eq_sup]
          apply Nat.eq_zero_of_le_zero
          refine Finset.sup_le fun n hn ↦ ?_
          have hn_coeff : (MvPolynomial.rename
            (fun u : Q' × Fin (S.rank (σs p.2)) ↦
              (⟨p.2, u⟩ : (j : Fin (S.rank σ)) × (Q' × Fin (S.rank (σs j)))))
            (A'.delta p.1 (σs p.2))).coeff n ≠ 0 := MvPolynomial.mem_support_iff.mp hn
          by_cases hn0 : n ⟨i, v⟩ = 0
          · exact le_of_eq hn0
          · exfalso
            rw [MvPolynomial.coeff_rename_eq_zero] at hn_coeff
            · exact hn_coeff rfl
            · intro u hu
              have hval : n ⟨i, v⟩ = 0 := by
                rw [← hu]
                exact Finsupp.mapDomain_of_notMem_range u _ (by
                  rintro ⟨x, hx⟩
                  exact hpi (congrArg Sigma.fst hx))
              exact absurd hval hn0
        rw [Finset.mem_image]
        exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp2.symm⟩
    exact le_trans h1 (le_trans h2 hIcard)
  -- Helper: build the product-state tuple for a monomial of `phi q σ σs`.
  let mkSumTuple : (σ : S.Symbol) → (σs : Fin (S.rank σ) → S.Symbol) →
      (((i : Fin (S.rank σ)) × (Q' × Fin (S.rank (σs i)))) →₀ ℕ) →
      (Fin (S.rank σ) → QSum ⊕ QProd) :=
    fun σ σs m i ↦
      .inr (some ⟨σs i, fun v ↦
        if h : m ⟨i, v⟩ ≤ D then ⟨m ⟨i, v⟩, Nat.lt_succ_of_le h⟩ else ⟨0, Nat.zero_lt_succ D⟩⟩)
  -- Helper: extract the `(σs, m)` uniquely from a tuple of `some` product states.
  let prodRules : (γ : S.Symbol) → (Q' × Fin (S.rank γ) → Fin (D + 1)) →
      Finset (Fin (S.rank γ) → QSum ⊕ QProd) :=
    fun γ exp ↦
      if ∀ v, (exp v).1 = 0 then
        {fun _ ↦ .inr none}
      else
        ((Finset.univ : Finset ((Q' × Fin (S.rank γ)) × Fin D)).filter
          (fun vd ↦ vd.2.1 < (exp vd.1).1)).image
          (fun vd ↦ Function.update (fun _ : Fin (S.rank γ) ↦ .inr none) vd.1.2
            (.inl (vd.1.1, vd.2)))
  let B : TwoModeWATA S QSum QProd K :=
    { rules := fun q σ ↦
        match q with
        | .inl (q', _d) =>
          if h0 : S.rank σ = 0 then
            {fun i ↦ Fin.elim0 (h0 ▸ i)}
          else
            Finset.univ.biUnion fun σs : Fin (S.rank σ) → S.Symbol ↦
              (phi q' σ σs).support.image (mkSumTuple σ σs)
        | .inr none => {fun _ ↦ .inr none}
        | .inr (some ⟨γ, exp⟩) =>
          if h : γ = σ then
            (prodRules γ exp).image (fun qs i ↦ qs (i.cast (congrArg S.rank h.symm)))
          else ∅
      initWeight := fun q ↦
        match q with
        | .inl (q', d) => if q' ∈ Q₀ ∧ d = d0 then 1 else 0
        | .inr _ => 0
      wt := fun q σ qs ↦
        match q with
        | .inl (q', _d) =>
          if _h0 : S.rank σ = 0 then
            MvPolynomial.constantCoeff (A'.delta q' σ)
          else
            ∑ σs : Fin (S.rank σ) → S.Symbol,
              ∑ m ∈ (phi q' σ σs).support.filter (fun m ↦ mkSumTuple σ σs m = qs),
                (phi q' σ σs).coeff m
        | .inr _ => 1 }
  -- Step 1: Pass-through state `inr none` evaluates to `1` on every tree.
  have hpr : ∀ t : Tree S, B.evalState (.inr none) t = 1 := by
    intro t
    induction t with
    | node σ ts ih =>
      rw [TwoModeWATA.evalState_inr_node]
      have hrules : B.rules (.inr none) σ = {fun _ ↦ .inr none} := rfl
      rw [hrules]
      simp only [Finset.singleton_nonempty, ↓reduceIte, Finset.prod_singleton]
      have hwt : B.wt (.inr none) σ (fun _ ↦ .inr none) = 1 := rfl
      rw [hwt, one_mul]
      exact Finset.prod_eq_one fun i _ ↦ ih i
  -- Step 2: Simultaneous induction for claims (i) and (ii) of Theorem 3.7.
  have hmain : ∀ t : Tree S,
      (∀ (γ : S.Symbol) (exp : Q' × Fin (S.rank γ) → Fin (D + 1)),
        B.evalState (.inr (some ⟨γ, exp⟩)) t =
          match t with
          | .node σ ts =>
            if h : γ = σ then
              ∏ v : Q' × Fin (S.rank γ),
                (A'.evalState v.1 (ts (v.2.cast (congrArg S.rank h)))) ^ (exp v).1
            else 0) ∧
      (∀ (q : Q') (d : Fin D), B.evalState (.inl (q, d)) t = A'.evalState q t) := by
    intro t
    induction t with
    | node σ ts ih =>
      have hprod_claim : ∀ (γ : S.Symbol) (exp : Q' × Fin (S.rank γ) → Fin (D + 1)),
          B.evalState (.inr (some ⟨γ, exp⟩)) (.node σ ts) =
            if h : γ = σ then
              ∏ v : Q' × Fin (S.rank γ),
                (A'.evalState v.1 (ts (v.2.cast (congrArg S.rank h)))) ^ (exp v).1
            else 0 := by
        intro γ exp
        rw [TwoModeWATA.evalState_inr_node]
        by_cases hγ : γ = σ
        · subst hγ
          simp only [↓reduceDIte, Fin.cast_refl, id_eq]
          have hrules : B.rules (.inr (some ⟨γ, exp⟩)) γ = prodRules γ exp := by
            change (if h : γ = γ then
              (prodRules γ exp).image (fun qs i ↦ qs (i.cast (congrArg S.rank h.symm)))
              else ∅) = prodRules γ exp
            simp only [↓reduceDIte, Fin.cast_refl, id_eq, Finset.image_id']
          rw [hrules]
          by_cases hzero : ∀ v, (exp v).1 = 0
          · have hpr' : prodRules γ exp = {fun _ ↦ .inr none} := by
              dsimp only [prodRules]
              split_ifs
              rfl
            rw [hpr']
            simp only [Finset.singleton_nonempty, ↓reduceIte, Finset.prod_singleton]
            have hwt : B.wt (.inr (some ⟨γ, exp⟩)) γ (fun _ ↦ .inr none) = 1 := rfl
            rw [hwt, one_mul]
            rw [Finset.prod_eq_one (fun i _ ↦ hpr (ts i))]
            symm
            exact Finset.prod_eq_one fun v _ ↦ by rw [hzero v, pow_zero]
          · have hpr' : prodRules γ exp =
                ((Finset.univ : Finset ((Q' × Fin (S.rank γ)) × Fin D)).filter
                  (fun vd ↦ vd.2.1 < (exp vd.1).1)).image
                  (fun vd ↦ Function.update (fun _ : Fin (S.rank γ) ↦ .inr none) vd.1.2
                    (.inl (vd.1.1, vd.2))) := by
              dsimp only [prodRules]
              split_ifs
              rfl
            rw [hpr']
            have hfilt_ne : ((Finset.univ : Finset ((Q' × Fin (S.rank γ)) × Fin D)).filter
                (fun vd ↦ vd.2.1 < (exp vd.1).1)).Nonempty := by
              push Not at hzero
              rcases hzero with ⟨v, hv⟩
              refine ⟨(v, d0), ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, d0]
              omega
            simp only [hfilt_ne.image _, ↓reduceIte]
            have hinj : Function.Injective (fun vd : (Q' × Fin (S.rank γ)) × Fin D ↦
                Function.update (fun _ : Fin (S.rank γ) ↦ (Sum.inr none : QSum ⊕ QProd))
                  vd.1.2 (.inl (vd.1.1, vd.2))) := by
              intro ⟨⟨q₁, j₁⟩, d₁⟩ ⟨⟨q₂, j₂⟩, d₂⟩ heq
              have hval := congrFun heq j₁
              simp only [Function.update_self] at hval
              by_cases hj : j₁ = j₂
              · subst hj
                simp only [Function.update_self, Sum.inl.injEq] at hval
                rcases hval with ⟨rfl, rfl⟩
                rfl
              · simp only [Function.update_of_ne hj] at hval
                exact absurd hval (by simp)
            rw [Finset.prod_image (fun _ _ _ _ h ↦ hinj h)]
            have hterm : ∀ vd : (Q' × Fin (S.rank γ)) × Fin D,
                B.wt (.inr (some ⟨γ, exp⟩)) γ
                  (Function.update (fun _ ↦ (Sum.inr none : QSum ⊕ QProd)) vd.1.2
                    (Sum.inl (vd.1.1, vd.2))) *
                  ∏ i : Fin (S.rank γ),
                    B.evalState (Function.update (fun _ ↦ (Sum.inr none : QSum ⊕ QProd)) vd.1.2
                      (Sum.inl (vd.1.1, vd.2)) i) (ts i) =
                  A'.evalState vd.1.1 (ts vd.1.2) := by
              intro ⟨⟨q₁, j₁⟩, d₁⟩
              have hwt : B.wt (.inr (some ⟨γ, exp⟩)) γ
                  (Function.update (fun _ ↦ (Sum.inr none : QSum ⊕ QProd)) j₁
                    (Sum.inl (q₁, d₁))) = 1 := rfl
              rw [hwt, one_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁)]
              simp only [Function.update_self]
              have hrest : ∏ i ∈ Finset.univ.erase j₁,
                  B.evalState (Function.update (fun _ ↦ (Sum.inr none : QSum ⊕ QProd)) j₁
                    (Sum.inl (q₁, d₁)) i) (ts i) = 1 := by
                refine Finset.prod_eq_one fun i hi ↦ ?_
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
                exact hpr (ts i)
              rw [hrest, mul_one]
              exact (ih j₁).2 q₁ d₁
            simp only [hterm]
            let e : ((Q' × Fin (S.rank γ)) × Fin D) ≃ (_v : Q' × Fin (S.rank γ)) × Fin D :=
              { toFun := fun vd ↦ ⟨vd.1, vd.2⟩
                invFun := fun w ↦ (w.1, w.2)
                left_inv := fun ⟨_, _⟩ ↦ rfl
                right_inv := fun ⟨_, _⟩ ↦ rfl }
            have hsplit :
                (∏ vd ∈ (Finset.univ : Finset ((Q' × Fin (S.rank γ)) × Fin D)).filter
                  (fun vd ↦ vd.2.1 < (exp vd.1).1), A'.evalState vd.1.1 (ts vd.1.2)) =
                ∏ v : Q' × Fin (S.rank γ),
                  ∏ _r ∈ (Finset.univ : Finset (Fin D)).filter (fun r ↦ r.1 < (exp v).1),
                    A'.evalState v.1 (ts v.2) := by
              trans (∏ w ∈ (Finset.univ : Finset (Q' × Fin (S.rank γ))).sigma
                  (fun v ↦ (Finset.univ : Finset (Fin D)).filter (fun r ↦ r.1 < (exp v).1)),
                  A'.evalState w.1.1 (ts w.1.2))
              · exact Finset.prod_equiv e (by intro vd; simp [e]) (fun _ _ ↦ rfl)
              · exact Finset.prod_sigma _ _ _
            rw [hsplit]
            refine Finset.prod_congr rfl fun v _ ↦ ?_
            rw [Finset.prod_const]
            have hexp_le : (exp v).1 ≤ D := Nat.lt_succ_iff.mp (exp v).2
            rw [finset_card_lt_fin hexp_le]
        · simp only [hγ, ↓reduceDIte]
          have hrules : B.rules (.inr (some ⟨γ, exp⟩)) σ = ∅ := by
            change (if h : γ = σ then _ else ∅) = ∅
            simp only [hγ, ↓reduceDIte]
          rw [hrules]
          simp
      refine ⟨hprod_claim, ?_⟩
      intro q d
      rw [TwoModeWATA.evalState_inl_node, WATA.evalState_node]
      by_cases h0 : S.rank σ = 0
      · have hrules : B.rules (.inl (q, d)) σ = {fun i ↦ Fin.elim0 (h0 ▸ i)} := by
          change (if h : S.rank σ = 0 then {fun i ↦ Fin.elim0 (h ▸ i)} else _) = _
          simp only [h0, ↓reduceDIte]
        rw [hrules, Finset.sum_singleton]
        have hwt : B.wt (.inl (q, d)) σ (fun i ↦ Fin.elim0 (h0 ▸ i)) =
            MvPolynomial.constantCoeff (A'.delta q σ) := by
          change (if _h : S.rank σ = 0 then MvPolynomial.constantCoeff (A'.delta q σ) else _) = _
          simp only [h0, ↓reduceDIte]
        have hprod1 : (∏ i : Fin (S.rank σ), B.evalState (Fin.elim0 (h0 ▸ i)) (ts i)) = 1 := by
          refine Finset.prod_eq_one fun i _ ↦ ?_
          exact Fin.elim0 (h0 ▸ i)
        rw [hwt, hprod1, mul_one]
        have heq_const : ∀ (p : MvPolynomial (Q' × Fin (S.rank σ)) K)
            (f : Q' × Fin (S.rank σ) → K),
            MvPolynomial.eval f p = MvPolynomial.constantCoeff p := by
          intro p f
          have hzero_f : f = 0 := by
            funext v
            exact Fin.elim0 (h0 ▸ v.2)
          rw [hzero_f, MvPolynomial.eval_zero]
        exact (heq_const _ _).symm
      · have hrank_pos : 0 < S.rank σ := Nat.pos_of_ne_zero h0
        let i0 : Fin (S.rank σ) := ⟨0, hrank_pos⟩
        -- Root symbols of the direct subtrees `ts`.
        let rootSym : Tree S → S.Symbol | .node γ _ => γ
        let rootChildren : (t : Tree S) → Fin (S.rank (rootSym t)) → Tree S
          | .node _ cs => cs
        have htree_eq : ∀ t : Tree S, t = .node (rootSym t) (rootChildren t) := by
          intro t; cases t; rfl
        let σs₀ : Fin (S.rank σ) → S.Symbol := fun i ↦ rootSym (ts i)
        -- Key injectivity: for `m₁ ∈ (phi q σ σs₁).support` and `m₂ ∈ (phi q σ σs₂).support`,
        -- `mkSumTuple σ σs₁ m₁ = mkSumTuple σ σs₂ m₂` implies `σs₁ = σs₂` and `m₁ = m₂`.
        have htuple_inj : ∀ (σs₁ σs₂ : Fin (S.rank σ) → S.Symbol)
            (m₁ : ((i : Fin (S.rank σ)) × (Q' × Fin (S.rank (σs₁ i)))) →₀ ℕ)
            (m₂ : ((i : Fin (S.rank σ)) × (Q' × Fin (S.rank (σs₂ i)))) →₀ ℕ),
            m₁ ∈ (phi q σ σs₁).support → m₂ ∈ (phi q σ σs₂).support →
            mkSumTuple σ σs₁ m₁ = mkSumTuple σ σs₂ m₂ →
            (⟨σs₁, m₁⟩ : (σs : Fin (S.rank σ) → S.Symbol) ×
              (((i : Fin (S.rank σ)) × (Q' × Fin (S.rank (σs i)))) →₀ ℕ)) = ⟨σs₂, m₂⟩ := by
          intro σs₁ σs₂ m₁ m₂ hm₁ hm₂ heq
          have hσ : σs₁ = σs₂ := by
            funext i
            have hi := Option.some.inj (Sum.inr.inj (congrFun heq i))
            exact congrArg Sigma.fst hi
          subst hσ
          congr 1
          ext ⟨i, v⟩
          have hi := Option.some.inj (Sum.inr.inj (congrFun heq i))
          have hfn := eq_of_heq (Sigma.mk.inj hi).2
          have hv := congrArg Fin.val (congrFun hfn v)
          have hle₁ := hphi_deg q σ σs₁ m₁ hm₁ i v
          have hle₂ := hphi_deg q σ σs₁ m₂ hm₂ i v
          simpa [hle₁, hle₂] using hv
        have hrules : B.rules (.inl (q, d)) σ =
            Finset.univ.biUnion fun σs : Fin (S.rank σ) → S.Symbol ↦
              (phi q σ σs).support.image (mkSumTuple σ σs) := by
          change (if h : S.rank σ = 0 then _ else _) = _
          simp only [h0, ↓reduceDIte]
        rw [hrules]
        -- Disjointness across distinct `σs`.
        have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (S.rank σ) → S.Symbol)))
            (fun σs ↦ (phi q σ σs).support.image (mkSumTuple σ σs)) := by
          intro σs₁ _ σs₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro qs h1 h2
          rcases Finset.mem_image.mp h1 with ⟨m₁, hm₁, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨m₂, hm₂, hm2eq⟩
          have heq := htuple_inj σs₁ σs₂ m₁ m₂ hm₁ hm₂ hm2eq.symm
          exact hne (congrArg Sigma.fst heq)
        rw [Finset.sum_biUnion hdisj]
        -- Any `σs ≠ σs₀` contributes `0` because at some child `i`, `σs i ≠ rootSym (ts i)`.
        have hother : ∀ σs : Fin (S.rank σ) → S.Symbol, σs ≠ σs₀ →
            ∑ qs ∈ (phi q σ σs).support.image (mkSumTuple σ σs),
              B.wt (.inl (q, d)) σ qs *
                ∏ i : Fin (S.rank σ), B.evalState (qs i) (ts i) = 0 := by
          intro σs hne
          have hex : ∃ i : Fin (S.rank σ), σs i ≠ σs₀ i := by
            by_contra hall
            push Not at hall
            exact hne (funext hall)
          rcases hex with ⟨i, hi⟩
          refine Finset.sum_eq_zero fun qs hqs ↦ ?_
          rcases Finset.mem_image.mp hqs with ⟨m, _, rfl⟩
          have hzero_i : B.evalState (mkSumTuple σ σs m i) (ts i) = 0 := by
            have hcl := (ih i).1 (σs i)
              (fun v ↦ if h : m ⟨i, v⟩ ≤ D then ⟨m ⟨i, v⟩, Nat.lt_succ_of_le h⟩
                else ⟨0, Nat.zero_lt_succ D⟩)
            rw [htree_eq (ts i)] at hcl
            conv_lhs => rw [htree_eq (ts i)]
            change B.evalState (.inr (some ⟨σs i, _⟩))
              (.node (rootSym (ts i)) (rootChildren (ts i))) = 0
            rw [hcl]
            have hi' : σs i ≠ rootSym (ts i) := hi
            simp only [hi', ↓reduceDIte]
          have hprod0 : (∏ j : Fin (S.rank σ), B.evalState (mkSumTuple σ σs m j) (ts j)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) hzero_i
          rw [hprod0, mul_zero]
        rw [Finset.sum_eq_single σs₀ (fun σs _ hne ↦ hother σs hne) (by simp)]
        rw [Finset.sum_image (fun m₁ hm₁ m₂ hm₂ heq ↦
          eq_of_heq (Sigma.mk.inj (htuple_inj σs₀ σs₀ m₁ m₂ hm₁ hm₂ heq)).2)]
        -- Evaluate the weight and child products for each `m ∈ (phi q σ σs₀).support`.
        have hterm_eq : ∀ m ∈ (phi q σ σs₀).support,
            B.wt (.inl (q, d)) σ (mkSumTuple σ σs₀ m) *
              ∏ i : Fin (S.rank σ), B.evalState (mkSumTuple σ σs₀ m i) (ts i) =
            (phi q σ σs₀).coeff m *
              ∏ w : (i : Fin (S.rank σ)) × (Q' × Fin (S.rank (σs₀ i))),
                (A'.evalState w.2.1 (rootChildren (ts w.1) w.2.2)) ^ (m w) := by
          intro m hm
          have hwt_eq : B.wt (.inl (q, d)) σ (mkSumTuple σ σs₀ m) = (phi q σ σs₀).coeff m := by
            have hwt_def : B.wt (.inl (q, d)) σ (mkSumTuple σ σs₀ m) =
                ∑ σs' : Fin (S.rank σ) → S.Symbol,
                  ∑ m' ∈ (phi q σ σs').support.filter
                    (fun m' ↦ mkSumTuple σ σs' m' = mkSumTuple σ σs₀ m),
                    (phi q σ σs').coeff m' := by
              change (if _h : S.rank σ = 0 then _ else _) = _
              simp only [h0, ↓reduceDIte]
            rw [hwt_def, Finset.sum_eq_single σs₀]
            · rw [Finset.sum_eq_single m]
              · intro m' hm' hne
                simp only [Finset.mem_filter] at hm'
                have heq := htuple_inj σs₀ σs₀ m' m hm'.1 hm hm'.2
                exact absurd (eq_of_heq (Sigma.mk.inj heq).2) hne
              · intro hnot
                exfalso
                exact hnot (Finset.mem_filter.mpr ⟨hm, rfl⟩)
            · intro σs' _ hne
              refine Finset.sum_eq_zero fun m' hm' ↦ ?_
              simp only [Finset.mem_filter] at hm'
              have heq := htuple_inj σs' σs₀ m' m hm'.1 hm hm'.2
              exact absurd (congrArg Sigma.fst heq) hne
            · intro hnot
              exact absurd (Finset.mem_univ σs₀) hnot
          rw [hwt_eq]
          congr 1
          have hchild : ∀ i : Fin (S.rank σ),
              B.evalState (mkSumTuple σ σs₀ m i) (ts i) =
              ∏ v : Q' × Fin (S.rank (σs₀ i)),
                (A'.evalState v.1 (rootChildren (ts i) v.2)) ^ (m ⟨i, v⟩) := by
            intro i
            have hcl := (ih i).1 (σs₀ i)
              (fun v ↦ if h : m ⟨i, v⟩ ≤ D then ⟨m ⟨i, v⟩, Nat.lt_succ_of_le h⟩
                else ⟨0, Nat.zero_lt_succ D⟩)
            rw [htree_eq (ts i)] at hcl
            conv_lhs => rw [htree_eq (ts i)]
            change B.evalState (.inr (some ⟨σs₀ i, _⟩))
              (.node (σs₀ i) (rootChildren (ts i))) = _
            rw [hcl]
            dsimp only
            have hself : σs₀ i = rootSym (ts i) := rfl
            simp only [hself, ↓reduceDIte, Fin.cast_refl, id_eq]
            refine Finset.prod_congr rfl fun v _ ↦ ?_
            have hle := hphi_deg q σ σs₀ m hm i v
            simp only [hle, ↓reduceDIte]
          simp only [hchild]
          exact (Fintype.prod_sigma (fun w : (i : Fin (S.rank σ)) × (Q' × Fin (S.rank (σs₀ i))) ↦
            (A'.evalState w.2.1 (rootChildren (ts w.1) w.2.2)) ^ (m w))).symm
        rw [Finset.sum_congr rfl hterm_eq, ← MvPolynomial.eval_eq']
        -- Now evaluate `phi q σ σs₀` via `eval_bind₁` and `eval_rename`!
        dsimp only [phi]
        rw [eval_bind₁]
        have hfun : (fun p : Q' × Fin (S.rank σ) ↦
            MvPolynomial.eval
              (fun w : (i : Fin (S.rank σ)) × (Q' × Fin (S.rank (σs₀ i))) ↦
                A'.evalState w.2.1 (rootChildren (ts w.1) w.2.2))
              (MvPolynomial.rename
                (fun v : Q' × Fin (S.rank (σs₀ p.2)) ↦
                  (⟨p.2, v⟩ : (i : Fin (S.rank σ)) × (Q' × Fin (S.rank (σs₀ i)))))
                (A'.delta p.1 (σs₀ p.2)))) =
            (fun p : Q' × Fin (S.rank σ) ↦ A'.evalState p.1 (ts p.2)) := by
          funext p
          rw [MvPolynomial.eval_rename]
          conv_rhs => rw [htree_eq (ts p.2), WATA.evalState_node]
          rfl
        rw [hfun]
  refine ⟨QSum, QProd, inferInstance, inferInstance, B, ?_⟩
  funext t
  rw [← hlang, TwoModeWATA.lang_eq, WATA.lang_eq, hinit, map_sum]
  simp only [MvPolynomial.eval_X, Fintype.sum_sum_type]
  have hprod0 : ∑ q : QProd, B.initWeight (.inr q) * B.evalState (.inr q) t = 0 := by
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    change (0 : K) * _ = 0
    exact zero_mul _
  rw [hprod0, add_zero]
  have hsum_eq : ∑ qd : QSum, B.initWeight (.inl qd) * B.evalState (.inl qd) t =
      ∑ q ∈ Q₀, A'.evalState q t := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ q : Q',
        ∑ d : Fin D, B.initWeight (.inl (q, d)) * B.evalState (.inl (q, d)) t =
          if q ∈ Q₀ then A'.evalState q t else 0 := by
      intro q
      by_cases hq : q ∈ Q₀
      · simp only [hq, ↓reduceIte]
        rw [Finset.sum_eq_single d0]
        · change (if q ∈ Q₀ ∧ d0 = d0 then (1 : K) else 0) * B.evalState (.inl (q, d0)) t = _
          simp only [hq, and_self, ↓reduceIte, one_mul]
          exact (hmain t).2 q d0
        · intro d _ hd
          change (if q ∈ Q₀ ∧ d = d0 then (1 : K) else 0) * _ = 0
          simp only [hd, and_false, ↓reduceIte, zero_mul]
        · intro h; exact absurd (Finset.mem_univ d0) h
      · simp only [hq, ↓reduceIte]
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        change (if q ∈ Q₀ ∧ d = d0 then (1 : K) else 0) * _ = 0
        simp only [hq, false_and, ↓reduceIte, zero_mul]
    simp only [hinner, Finset.sum_ite_mem, Finset.univ_inter]
  exact hsum_eq

/-- Theorem 3.7 (`thm:diff-sem-same-class`), combined equivalence: a weighted tree language is
recognized by a WATA if and only if it is recognized by a two-mode WATA. -/
theorem exists_twoModeWata_iff_isRecAlt {S : RankedAlphabet.{u}} {K : Type v} [CommSemiring K]
    (L : Tree S → K) :
    (∃ (QSum : Type u) (QProd : Type u) (_ : Fintype QSum) (_ : Fintype QProd)
      (B : TwoModeWATA S QSum QProd K), B.lang = L) ↔ IsRecAlt S L := by
  constructor
  · rintro ⟨QSum, QProd, hF₁, hF₂, B, rfl⟩
    exact twoModeWata_to_wata B
  · rw [isRecAlt_iff]
    rintro ⟨Q, hF, hN, A, rfl⟩
    exact wata_to_twoModeWata A

end Papers.arxiv_2608_24262
